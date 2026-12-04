module

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import PaperLib.NumberTheory.Padics.PrueferDual
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Base-$p$ Digit Generating Products, Prüfer Radial Shells, and Ultrametric Fourier Resummation

For an integer base $p \ge 2$ (and prime $p$ for $p$-adic harmonic analysis), this module develops
four general building blocks connecting base-$p$ digit combinatorics, radial shell decompositions on
the Prüfer dual group $\widehat{\mathbb{Z}}_p$ (`Padic.PrueferDual p`), and $p$-adic digit dilation
on $\mathbb{Z}_p$:

1. **Base-$p$ digit-multiplicative products and generating identities** (`Nat.digitMulProd`,
   `Nat.digitMulProd_mul_add`, `Nat.digitMulProd_add_mul_pow`, `Nat.eq_digitMulProd_of_mul_add`,
   `Nat.prod_sum_pow_mul_eq_sum_digitMulProd`, `Nat.prod_sum_pow_mul_sub_pred_eq_sum_Ico`):
   for weights $w : \mathrm{Fin}\,p \to M$ in a commutative monoid with $w_0 = 1$, the digit-count
   product $\kappa_w(n) = \prod_{j < p} w_j^{\#_{p:j}(n)}$ is uniquely determined by $\kappa_w(0)=1$
   and $\kappa_w(pn + j) = w_j \kappa_w(n)$, satisfies $\kappa_w(m + j p^n) = w_j \kappa_w(m)$ for
   $m < p^n$, and expands $\prod_{m < N} \sum_{j < p} (c_0 w_j) z^{j p^m}$.
2. **Prüfer radial shells and shell Fourier inversion** (`Padic.PrueferDual.levelShell`,
   `Padic.PrueferDual.shellMk`, `Padic.PrueferDual.sum_levelSet_eq_add_sum_levelShell`,
   `Padic.PrueferDual.sum_levelShell_succ_eq`, `Padic.sum_shellMk_fourier_eq`,
   `Padic.sum_fin_fourier_digit_eq`): exact partition of `levelSet p N` into radial shells
   `levelShell p m` ($0 \le m \le N$), shell parameterization $t = (j + p\ell)/p^{n+1}$ ($j \neq 0$,
   $\ell < p^n$), radial-magnitudinal Fourier inversion extracting $c(z \bmod p^n)$ times the
   $n$-th base-$p$ digit character $\psi(j d_n(z)/p)$, and level-$1$ discrete Fourier inversion for
   base-$p$ digits.
3. **Ultrametric translate-span non-density criteria on $\widehat{\mathbb{Z}}_p$**
   (`Padic.prueferCharVal`, `Padic.norm_prueferCharVal_eq_one`,
   `Padic.PrueferDual.prueferTranslate`, `Padic.PrueferDual.IsDenseTranslateSpanInC0`,
   `Padic.PrueferDual.not_isDenseTranslateSpanInC0_of_tendsto_zero`,
   `Padic.PrueferDual.not_isDenseTranslateSpanInC0_of_oscillating_norm_zero`):
   in any ultrametric normed field $K$, both vanishing of the partial Fourier sums at a point
   $z_0 \in \mathbb{Z}_p$ and persistent norm oscillation of $\sum_{t \in \mathrm{levelSet}\,p\,N}
   \hat{\mu}(t)$ prevent the translates of $\hat{\mu}$ from having dense span in
   $c_0(\widehat{\mathbb{Z}}_p, K)$.
4. **$p$-adic digit dilation on $\mathbb{Z}_p$** (`PadicInt.digitDilation`,
   `PadicInt.digit_digitDilation`, `PadicInt.appr_digitDilation_mul`,
   `PadicInt.digitDilation_mul_add_natCast`, `PadicInt.norm_digitDilation_sub_le`,
   `PadicInt.continuous_digitDilation`): the canonical digit-dilation map
   $\phi_d(\sum_{n \ge 0} d_n(x) p^n) = \sum_{n \ge 0} d_n(x) p^{dn}$ ($d \ge 1$) satisfies
   $\phi_d(px + j) = p^d \phi_d(x) + j$ for $0 \le j < p$ and is $1$-Lipschitz on $\mathbb{Z}_p$.

## Main declarations

- `Nat.digitMulProd`, `Nat.sum_count_digits_eq_length`, `Nat.digitMulProd_mul_add`,
  `Nat.digitMulProd_add_mul_pow`, `Nat.eq_digitMulProd_of_mul_add`,
  `Nat.prod_sum_pow_mul_eq_sum_digitMulProd`, `Nat.prod_sum_pow_mul_sub_pred_eq_sum_Ico`.
- `Padic.prueferCharVal`, `Padic.norm_prueferCharVal_eq_one`,
  `Padic.PrueferDual.mem_levelSet_iff_pow_nsmul_eq_zero`, `Padic.PrueferDual.levelSet_mono`,
  `Padic.PrueferDual.levelShell`, `Padic.PrueferDual.shellMk`,
  `Padic.PrueferDual.sum_levelSet_eq_add_sum_levelShell`,
  `Padic.PrueferDual.sum_levelShell_succ_eq`, `Padic.sum_shellMk_fourier_eq`,
  `Padic.sum_fin_fourier_digit_eq`.
- `Padic.PrueferDual.prueferTranslate`, `Padic.PrueferDual.IsDenseTranslateSpanInC0`,
  `Padic.PrueferDual.not_isDenseTranslateSpanInC0_of_tendsto_zero`,
  `Padic.PrueferDual.not_isDenseTranslateSpanInC0_of_oscillating_norm_zero`.
- `PadicInt.digitDilation`, `PadicInt.digitDilation_one`, `PadicInt.digitDilation_zero_right`,
  `PadicInt.digit_digitDilation`, `PadicInt.appr_digitDilation_mul`,
  `PadicInt.digitDilation_mul_add_natCast`, `PadicInt.norm_digitDilation_sub_le`,
  `PadicInt.continuous_digitDilation`.
-/

public section

open Filter Function Set
open scoped BigOperators Topology

/-! ### 1. Base-$p$ Digit-Multiplicative Products and Generating Identities -/

namespace Nat

/-- Product $\prod_{j < p} w_j^{\mathrm{count}_j(\mathrm{digits}_p(n))}$ of base-$p$ digit weights
in a commutative monoid $M$. -/
def digitMulProd (p : ℕ) {M : Type*} [CommMonoid M] (w : Fin p → M) (n : ℕ) : M :=
  ∏ j : Fin p, w j ^ ((Nat.digits p n).count j.1)

theorem digitMulProd_apply (p : ℕ) {M : Type*} [CommMonoid M] (w : Fin p → M) (n : ℕ) :
    digitMulProd p w n = ∏ j : Fin p, w j ^ ((Nat.digits p n).count j.1) := by
  unfold digitMulProd
  rfl

@[simp]
theorem digitMulProd_zero (p : ℕ) {M : Type*} [CommMonoid M] (w : Fin p → M) :
    digitMulProd p w 0 = 1 := by
  simp [digitMulProd]

private lemma sum_count_list_eq_length {p : ℕ} :
    ∀ {l : List ℕ}, (∀ d ∈ l, d < p) → (∑ j : Fin p, l.count j.1) = l.length
  | [], _ => by simp
  | d :: tl, hl => by
    have hd : d < p := hl d List.mem_cons_self
    have htl : ∀ x ∈ tl, x < p := fun x hx ↦ hl x (List.mem_cons_of_mem d hx)
    have hterm : ∀ j : Fin p,
        (d :: tl).count j.1 = tl.count j.1 + if j = ⟨d, hd⟩ then 1 else 0 := by
      intro j
      rw [List.count_cons]
      congr 1
      by_cases h : j = ⟨d, hd⟩
      · subst h; simp
      · have hne : d ≠ j.1 := fun heq ↦ h (Fin.ext heq.symm)
        simp [beq_iff_eq, hne, h]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_count_list_eq_length htl]
    simp

/-- For $p \ge 2$, the counts of all digits $j \in \mathrm{Fin}\,p$ in `Nat.digits p n` sum to the
digit length `(Nat.digits p n).length`. -/
theorem sum_count_digits_eq_length {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∑ j : Fin p, (Nat.digits p n).count j.1) = (Nat.digits p n).length :=
  sum_count_list_eq_length fun _ hd ↦ Nat.digits_lt_base hp hd

/-- Base-$p$ shift recurrence: when $p \ge 2$ and $w_0 = 1$,
`digitMulProd p w (p * k + j) = w j * digitMulProd p w k` for all $k \in \mathbb{N}$ and
$j \in \mathrm{Fin}\,p$. -/
theorem digitMulProd_mul_add {p : ℕ} (hp : 2 ≤ p) {M : Type*} [CommMonoid M]
    {w : Fin p → M} (hw0 : w ⟨0, by omega⟩ = 1) (k : ℕ) (j : Fin p) :
    digitMulProd p w (p * k + j.1) = w j * digitMulProd p w k := by
  by_cases hkz : p * k + j.1 = 0
  · have hk0 : k = 0 := by nlinarith
    have hj0 : j = ⟨0, by omega⟩ := by
      ext
      dsimp only
      omega
    subst hk0
    rw [hj0]
    simp [hw0]
  · have hpos : 0 < p * k + j.1 := Nat.pos_of_ne_zero hkz
    have hmod : (p * k + j.1) % p = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hdiv : (p * k + j.1) / p = k := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.2, zero_add]
    have hdig : Nat.digits p (p * k + j.1) = j.1 :: Nat.digits p k := by
      rw [Nat.digits_of_two_le_of_pos hp hpos, hmod, hdiv]
    unfold digitMulProd
    rw [hdig]
    have hpow : ∀ i : Fin p,
        w i ^ ((j.1 :: Nat.digits p k).count i.1) =
          (if i = j then w j else 1) * w i ^ ((Nat.digits p k).count i.1) := by
      intro i
      rw [List.count_cons]
      by_cases hij : i = j
      · subst hij
        simp [pow_succ, mul_comm]
      · have hne : j.1 ≠ i.1 := fun heq ↦ hij (Fin.ext heq.symm)
        simp [beq_iff_eq, hne, hij]
    simp_rw [hpow]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j (fun _ ↦ w j)]
    simp

/-- Leading-digit recurrence: when $p \ge 2$, $w_0 = 1$, and $m < p^n$, adding $j p^n$ multiplies
`digitMulProd p w m` by $w_j$. -/
theorem digitMulProd_add_mul_pow {p : ℕ} (hp : 2 ≤ p) {M : Type*} [CommMonoid M]
    {w : Fin p → M} (hw0 : w ⟨0, by omega⟩ = 1) {n m : ℕ} (hm : m < p ^ n) (j : Fin p) :
    digitMulProd p w (m + j.1 * p ^ n) = w j * digitMulProd p w m := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simpa using digitMulProd_mul_add hp hw0 0 j
  | succ n ih =>
    have hp_pos : 0 < p := by omega
    have hdiv_lt : m / p < p ^ n := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, mul_comm, ← pow_succ']
      exact hm
    let r : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
    have hdecomp_lhs : m + j.1 * p ^ (n + 1) = p * (m / p + j.1 * p ^ n) + r.1 := by
      have hdm := (Nat.div_add_mod m p).symm
      dsimp [r]
      rw [pow_succ']
      linarith
    have hdecomp_m : m = p * (m / p) + r.1 := (Nat.div_add_mod m p).symm
    rw [hdecomp_lhs, digitMulProd_mul_add hp hw0 _ r, ih hdiv_lt]
    conv_rhs => rw [hdecomp_m, digitMulProd_mul_add hp hw0 (m / p) r]
    rw [← mul_assoc, mul_comm (w r) (w j), mul_assoc]

/-- Uniqueness of `digitMulProd`: any function $f : \mathbb{N} \to M$ satisfying $f(0) = 1$ and
$f(pk + j) = w_j f(k)$ for all $k \in \mathbb{N}$ and $j \in \mathrm{Fin}\,p$ coincides with
`digitMulProd p w`. -/
theorem eq_digitMulProd_of_mul_add {p : ℕ} (hp : 2 ≤ p) {M : Type*} [CommMonoid M]
    {w : Fin p → M} (hw0 : w ⟨0, by omega⟩ = 1) {f : ℕ → M} (hf0 : f 0 = 1)
    (hrec : ∀ (k : ℕ) (j : Fin p), f (p * k + j.1) = w j * f k) (n : ℕ) :
    f n = digitMulProd p w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [hf0]
    · have hp_pos : 0 < p := by omega
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
      let j : Fin p := ⟨n % p, Nat.mod_lt n hp_pos⟩
      have hn_eq : n = p * (n / p) + j.1 := (Nat.div_add_mod n p).symm
      rw [hn_eq, hrec (n / p) j, digitMulProd_mul_add hp hw0 (n / p) j, ih (n / p) hlt]

/-- Base-$p$ digit-count generating product identity: in any commutative semiring $R$, if
$w_0 = 1$, then
$\prod_{m=0}^{N-1} \sum_{j < p} (c_0 w_j) z^{j p^m}
= c_0^N \sum_{k=0}^{p^N - 1} \kappa_w(k) z^k$. -/
theorem prod_sum_pow_mul_eq_sum_digitMulProd {p : ℕ} (hp : 2 ≤ p) {R : Type*} [CommSemiring R]
    (c₀ : R) {w : Fin p → R} (hw0 : w ⟨0, by omega⟩ = 1) (z : R) (N : ℕ) :
    (∏ m ∈ Finset.range N, ∑ j : Fin p, (c₀ * w j) * z ^ (j.1 * p ^ m)) =
      c₀ ^ N * ∑ k ∈ Finset.range (p ^ N), digitMulProd p w k * z ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hpull : (∑ j : Fin p, (c₀ * w j) * z ^ (j.1 * p ^ N)) =
        c₀ * ∑ j : Fin p, w j * z ^ (j.1 * p ^ N) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, pow_succ]
    have hassoc :
        (c₀ ^ N * ∑ k ∈ Finset.range (p ^ N), digitMulProd p w k * z ^ k) *
            (c₀ * ∑ j : Fin p, w j * z ^ (j.1 * p ^ N)) =
          (c₀ ^ N * c₀) *
            ((∑ k ∈ Finset.range (p ^ N), digitMulProd p w k * z ^ k) *
              (∑ j : Fin p, w j * z ^ (j.1 * p ^ N))) := by
      ring
    rw [hassoc]
    congr 1
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun (kj : ℕ × Fin p) _ ↦ kj.1 + kj.2.1 * p ^ N)
      (fun kj hkj ↦ ?_)
      (fun a ha b hb hab ↦ ?_)
      (fun k hk ↦ ?_)
      (fun kj hkj ↦ ?_)
    · rcases Finset.mem_product.mp hkj with ⟨hk, _⟩
      have hk_lt : kj.1 < p ^ N := Finset.mem_range.mp hk
      have hle : kj.2.1 * p ^ N ≤ (p - 1) * p ^ N :=
        Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt kj.2.2)
      refine Finset.mem_range.mpr ?_
      have hp1 : 1 + (p - 1) = p := by omega
      calc kj.1 + kj.2.1 * p ^ N < p ^ N + (p - 1) * p ^ N := Nat.add_lt_add_of_lt_of_le hk_lt hle
        _ = (1 + (p - 1)) * p ^ N := by rw [Nat.add_mul, one_mul]
        _ = p ^ (N + 1) := by rw [hp1, pow_succ']
    · rcases Finset.mem_product.mp ha with ⟨ha1, _⟩
      rcases Finset.mem_product.mp hb with ⟨hb1, _⟩
      have ha_lt : a.1 < p ^ N := Finset.mem_range.mp ha1
      have hb_lt : b.1 < p ^ N := Finset.mem_range.mp hb1
      have hpN_pos : 0 < p ^ N := pow_pos (by omega) N
      have hdiv : a.2.1 = b.2.1 := by
        have h1 : (a.1 + a.2.1 * p ^ N) / p ^ N = a.2.1 := by
          rw [Nat.add_mul_div_right _ _ hpN_pos, Nat.div_eq_of_lt ha_lt, zero_add]
        have h2 : (b.1 + b.2.1 * p ^ N) / p ^ N = b.2.1 := by
          rw [Nat.add_mul_div_right _ _ hpN_pos, Nat.div_eq_of_lt hb_lt, zero_add]
        rw [← h1, ← h2, hab]
      have hfst : a.1 = b.1 := by
        rw [hdiv] at hab
        exact Nat.add_right_cancel hab
      exact Prod.ext hfst (Fin.ext hdiv)
    · have hk_lt : k < p ^ (N + 1) := Finset.mem_range.mp hk
      have hpN_pos : 0 < p ^ N := pow_pos (by omega) N
      have hq_lt : k / p ^ N < p := by
        rw [Nat.div_lt_iff_lt_mul hpN_pos, ← pow_succ']
        exact hk_lt
      refine ⟨(k % p ^ N, ⟨k / p ^ N, hq_lt⟩), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hpN_pos),
          Finset.mem_univ _⟩
      · dsimp only
        rw [mul_comm, Nat.mod_add_div]
    · rcases Finset.mem_product.mp hkj with ⟨hk, _⟩
      have hk_lt : kj.1 < p ^ N := Finset.mem_range.mp hk
      rw [digitMulProd_add_mul_pow hp hw0 hk_lt kj.2, pow_add]
      ring

/-- Shell generating identity: when $c_0 = 1$, subtracting the $(N - 1)$-fold product from the
$N$-fold product isolates the base-$p$ shell $p^{N-1} \le k < p^N$. -/
theorem prod_sum_pow_mul_sub_pred_eq_sum_Ico {p : ℕ} (hp : 2 ≤ p) {R : Type*} [CommRing R]
    {w : Fin p → R} (hw0 : w ⟨0, by omega⟩ = 1) (z : R) (N : ℕ) :
    (∏ m ∈ Finset.range N, ∑ j : Fin p, w j * z ^ (j.1 * p ^ m)) -
        (∏ m ∈ Finset.range (N - 1), ∑ j : Fin p, w j * z ^ (j.1 * p ^ m)) =
      ∑ k ∈ Finset.Ico (p ^ (N - 1)) (p ^ N), digitMulProd p w k * z ^ k := by
  have h1 := prod_sum_pow_mul_eq_sum_digitMulProd hp (1 : R) hw0 z N
  have h2 := prod_sum_pow_mul_eq_sum_digitMulProd hp (1 : R) hw0 z (N - 1)
  simp only [one_mul, one_pow] at h1 h2
  rw [h1, h2]
  have hle : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (by omega) (Nat.sub_le N 1)
  rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]

end Nat

/-! ### 2. Prüfer Radial Shells and Shell Fourier Inversion -/

namespace Padic

/-- Character evaluation $\psi(t) \in R$ associated with an additive-to-units homomorphism
$\psi : \mathrm{PrueferDual}\,p \to+ \mathrm{Additive}\,R^\times$. -/
def prueferCharVal {p : ℕ} {R : Type*} [Semiring R]
    (ψ : PrueferDual p →+ Additive Rˣ) (t : PrueferDual p) : R :=
  ((Additive.toMul (ψ t) : Rˣ) : R)

theorem prueferCharVal_apply {p : ℕ} {R : Type*} [Semiring R]
    (ψ : PrueferDual p →+ Additive Rˣ) (t : PrueferDual p) :
    prueferCharVal ψ t = ((Additive.toMul (ψ t) : Rˣ) : R) := by
  unfold prueferCharVal
  rfl

@[simp]
theorem prueferCharVal_zero {p : ℕ} {R : Type*} [Semiring R]
    (ψ : PrueferDual p →+ Additive Rˣ) :
    prueferCharVal ψ 0 = 1 := by
  simp [prueferCharVal]

theorem prueferCharVal_add {p : ℕ} {R : Type*} [Semiring R]
    (ψ : PrueferDual p →+ Additive Rˣ) (a b : PrueferDual p) :
    prueferCharVal ψ (a + b) = prueferCharVal ψ a * prueferCharVal ψ b := by
  simp [prueferCharVal, toMul_add]

theorem prueferCharVal_nsmul {p : ℕ} {R : Type*} [Semiring R]
    (ψ : PrueferDual p →+ Additive Rˣ) (k : ℕ) (a : PrueferDual p) :
    prueferCharVal ψ (k • a) = (prueferCharVal ψ a) ^ k := by
  simp [prueferCharVal, toMul_nsmul]

theorem prueferCharVal_neg_mul_self {p : ℕ} {R : Type*} [Semiring R]
    (ψ : PrueferDual p →+ Additive Rˣ) (a : PrueferDual p) :
    prueferCharVal ψ (-a) * prueferCharVal ψ a = 1 := by
  rw [← prueferCharVal_add, neg_add_cancel, prueferCharVal_zero]

/-- In any normed field $K$, every Prüfer character value $\psi(t)$ has norm $1$. -/
theorem norm_prueferCharVal_eq_one (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]
    (ψ : PrueferDual p →+ Additive Kˣ) (t : PrueferDual p) :
    ‖prueferCharVal ψ t‖ = 1 := by
  rcases t.exists_mul_pow_den_eq_one with ⟨n, hn⟩
  have hmem : t ∈ PrueferDual.levelSet p n := (PrueferDual.mem_levelSet_iff p n t).mpr hn
  rcases (PrueferDual.mem_levelSet_iff_exists_mkOfNatLt p n t).mp hmem with ⟨k, hk, rfl⟩
  have hpow : (p ^ n) • PrueferDual.mkOfNatLt hp.out.pos n k hk = 0 := by
    rw [PrueferDual.mkOfNatLt_eq_nsmul_levelGen hp.out.pos n k hk,
      nsmul_left_comm, PrueferDual.pow_p_nsmul_levelGen, smul_zero]
  have hval1 : (prueferCharVal ψ (PrueferDual.mkOfNatLt hp.out.pos n k hk)) ^ (p ^ n) = 1 := by
    rw [← prueferCharVal_nsmul, hpow, prueferCharVal_zero]
  have hnorm_pow :
      ‖prueferCharVal ψ (PrueferDual.mkOfNatLt hp.out.pos n k hk)‖ ^ (p ^ n) = 1 := by
    rw [← norm_pow, hval1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (ne_of_gt (pow_pos hp.out.pos n))).mp hnorm_pow

namespace PrueferDual

instance instDecidableEq (p : ℕ) : DecidableEq (PrueferDual p) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨PrueferDual.ext, congrArg PrueferDual.val⟩

theorem sum_levelSet_eq_sum_fin (p : ℕ) [hp : Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : PrueferDual p → M) :
    (∑ t ∈ levelSet p n, g t) =
      ∑ k : Fin (p ^ n), g (mkOfNatLt hp.out.pos n k.1 k.2) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ mkOfNatLt hp.out.pos n k.1 k.2)
    (fun k _ ↦ (mem_levelSet_iff_exists_mkOfNatLt p n _).mpr ⟨k.1, k.2, rfl⟩)
    (fun a _ b _ hab ↦ by
      have hv := congrArg PrueferDual.val hab
      rw [val_mkOfNatLt, val_mkOfNatLt] at hv
      have hp0 : (p : ℚ) ^ n ≠ 0 :=
        pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      exact Fin.ext (by exact_mod_cast (div_left_inj₀ hp0).mp hv))
    (fun t ht ↦ by
      rcases (mem_levelSet_iff_exists_mkOfNatLt p n t).mp ht with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- An element $t \in \mathrm{PrueferDual}\,p$ belongs to `levelSet p n` if and only if
$(p^n) \cdot t = 0$. -/
theorem mem_levelSet_iff_pow_nsmul_eq_zero (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    (t : PrueferDual p) :
    t ∈ levelSet p n ↔ (p ^ n) • t = 0 := by
  constructor
  · intro ht
    rcases (mem_levelSet_iff_exists_mkOfNatLt p n t).mp ht with ⟨k, hk, rfl⟩
    rw [mkOfNatLt_eq_nsmul_levelGen hp.out.pos n k hk, nsmul_left_comm,
      pow_p_nsmul_levelGen, smul_zero]
  · intro h0
    rw [mem_levelSet_iff]
    have hval0 : Int.fract (((p ^ n : ℕ) : ℚ) * t.val) = 0 := by
      simpa [val_nsmul] using congrArg PrueferDual.val h0
    have hfloor : (((p ^ n : ℕ) : ℚ) * t.val) =
        (⌊((p ^ n : ℕ) : ℚ) * t.val⌋ : ℚ) := by
      have := Int.self_sub_floor (((p ^ n : ℕ) : ℚ) * t.val)
      linarith
    have hmul : t.val * (p : ℚ) ^ n = (⌊((p ^ n : ℕ) : ℚ) * t.val⌋ : ℚ) := by
      calc t.val * (p : ℚ) ^ n = ((p ^ n : ℕ) : ℚ) * t.val := by push_cast; ring
        _ = (⌊((p ^ n : ℕ) : ℚ) * t.val⌋ : ℚ) := hfloor
    rw [hmul]
    exact Rat.den_intCast _

theorem zero_mem_levelSet (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (0 : PrueferDual p) ∈ levelSet p n := by
  rw [mem_levelSet_iff_pow_nsmul_eq_zero, smul_zero]

theorem levelSet_zero_eq (p : ℕ) [Fact p.Prime] :
    levelSet p 0 = {0} := by
  ext t
  rw [mem_levelSet_iff_pow_nsmul_eq_zero, pow_zero, one_smul, Finset.mem_singleton]

theorem levelSet_mono (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    levelSet p m ⊆ levelSet p n := by
  intro t ht
  rw [mem_levelSet_iff_pow_nsmul_eq_zero] at ht ⊢
  have hpow : p ^ n = p ^ (n - m) * p ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow, mul_nsmul', ht, smul_zero]

theorem add_mem_levelSet (p : ℕ) [Fact p.Prime] {n : ℕ} {s t : PrueferDual p}
    (hs : s ∈ levelSet p n) (ht : t ∈ levelSet p n) :
    s + t ∈ levelSet p n := by
  rw [mem_levelSet_iff_pow_nsmul_eq_zero] at hs ht ⊢
  rw [nsmul_add, hs, ht, add_zero]

theorem neg_mem_levelSet (p : ℕ) [Fact p.Prime] {n : ℕ} {t : PrueferDual p}
    (ht : t ∈ levelSet p n) :
    -t ∈ levelSet p n := by
  rw [mem_levelSet_iff_pow_nsmul_eq_zero] at ht ⊢
  rw [smul_neg, ht, neg_zero]

theorem sub_mem_levelSet (p : ℕ) [Fact p.Prime] {n : ℕ} {s t : PrueferDual p}
    (hs : s ∈ levelSet p n) (ht : t ∈ levelSet p n) :
    s - t ∈ levelSet p n := by
  rw [sub_eq_add_neg]
  exact add_mem_levelSet p hs (neg_mem_levelSet p ht)

/-- Radial shell `levelShell p m` of elements of exact torsion order $p^m$ in `PrueferDual p`
(`{0}` for $m = 0$, `levelSet p (n + 1) \ levelSet p n` for $m = n + 1$). -/
def levelShell (p : ℕ) [Fact p.Prime] : ℕ → Finset (PrueferDual p)
  | 0 => {0}
  | n + 1 => levelSet p (n + 1) \ levelSet p n

@[simp]
theorem levelShell_zero (p : ℕ) [Fact p.Prime] :
    levelShell p 0 = {0} := by
  unfold levelShell
  rfl

@[simp]
theorem levelShell_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    levelShell p (n + 1) = levelSet p (n + 1) \ levelSet p n := by
  unfold levelShell
  rfl

/-- Partition of a sum over `levelSet p N` into $t = 0$ plus the radial shells `levelShell p (n+1)`
for $0 \le n < N$. -/
theorem sum_levelSet_eq_add_sum_levelShell (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (N : ℕ) (g : PrueferDual p → M) :
    (∑ t ∈ levelSet p N, g t) =
      g 0 + ∑ n ∈ Finset.range N, ∑ t ∈ levelShell p (n + 1), g t := by
  induction N with
  | zero =>
    rw [levelSet_zero_eq]
    simp
  | succ N ih =>
    have hsub : levelSet p N ⊆ levelSet p (N + 1) := levelSet_mono p (Nat.le_succ N)
    rw [← Finset.sum_sdiff hsub (f := g), ih, Finset.sum_range_succ]
    dsimp [levelShell]
    ac_rfl

/-- Shell parameterization $(j + p\ell) / p^{n+1} \in \mathrm{PrueferDual}\,p$ for $j \in
\mathrm{Fin}\,p$ and $\ell \in \mathrm{Fin}\,(p^n)$. -/
def shellMk (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (j : Fin p) (ℓ : Fin (p ^ n)) :
    PrueferDual p :=
  mkOfNatLt hp.out.pos (n + 1) (j.1 + p * ℓ.1) (by
    have hle : p * ℓ.1 ≤ p * (p ^ n - 1) :=
      Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt ℓ.2)
    have hpN : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
    calc j.1 + p * ℓ.1 < p + p * (p ^ n - 1) := Nat.add_lt_add_of_lt_of_le j.2 hle
      _ = p * (1 + (p ^ n - 1)) := by ring
      _ = p * p ^ n := by rw [Nat.add_sub_of_le hpN]
      _ = p ^ (n + 1) := (pow_succ' p n).symm)

theorem val_shellMk (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (j : Fin p) (ℓ : Fin (p ^ n)) :
    (shellMk p n j ℓ).val =
      (j.1 : ℚ) / (p : ℚ) ^ (n + 1) + (ℓ.1 : ℚ) / (p : ℚ) ^ n := by
  dsimp [shellMk]
  rw [val_mkOfNatLt, pow_succ']
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpN0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hp0
  push_cast
  field_simp [hp0, hpN0]

theorem shellMk_mem_levelShell (p : ℕ) [hp : Fact p.Prime] (n : ℕ) {j : Fin p} (hj : j.1 ≠ 0)
    (ℓ : Fin (p ^ n)) :
    shellMk p n j ℓ ∈ levelShell p (n + 1) := by
  rw [levelShell_succ, Finset.mem_sdiff]
  refine ⟨(mem_levelSet_iff_exists_mkOfNatLt p (n + 1) _).mpr ⟨j.1 + p * ℓ.1, _, rfl⟩, ?_⟩
  intro hmem
  have hden := (mem_levelSet_iff p n _).mp hmem
  have hval : (shellMk p n j ℓ).val * (p : ℚ) ^ n = (j.1 : ℚ) / (p : ℚ) + (ℓ.1 : ℚ) := by
    rw [val_shellMk, pow_succ']
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpN0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hp0
    field_simp [hp0, hpN0]
  rw [hval] at hden
  have hfrac_den : ((j.1 : ℚ) / (p : ℚ)).den = 1 := by
    have heq : (j.1 : ℚ) / (p : ℚ) =
        (((j.1 : ℚ) / (p : ℚ) + (ℓ.1 : ℚ)).num - (ℓ.1 : ℤ) : ℤ) := by
      have hnum := (Rat.den_eq_one_iff ((j.1 : ℚ) / (p : ℚ) + (ℓ.1 : ℚ))).mp hden
      push_cast
      linarith
    rw [heq]
    exact Rat.den_intCast _
  have hnum_j := (Rat.den_eq_one_iff ((j.1 : ℚ) / (p : ℚ))).mp hfrac_den
  set qz : ℤ := ((j.1 : ℚ) / (p : ℚ)).num
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
  have hj_pos : (0 : ℚ) < (j.1 : ℚ) / (p : ℚ) :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) hp_pos_q
  have hj_lt1 : (j.1 : ℚ) / (p : ℚ) < 1 :=
    (div_lt_one hp_pos_q).mpr (Nat.cast_lt.mpr j.2)
  have hqz0 : (0 : ℤ) < qz := by exact_mod_cast (hnum_j.symm ▸ hj_pos)
  have hqz1 : qz < 1 := by exact_mod_cast (hnum_j.trans_lt hj_lt1)
  omega

theorem pow_nsmul_shellMk_of_le (p : ℕ) [hp : Fact p.Prime] {k n : ℕ} (hkn : k ≤ n)
    (j : Fin p) (ℓ : Fin (p ^ n)) :
    (p ^ k) • shellMk p n j ℓ =
      mkOfNatLt hp.out.pos (n + 1 - k)
        (j.1 + p * (ℓ.1 % p ^ (n - k))) (by
          have hrem : ℓ.1 % p ^ (n - k) < p ^ (n - k) :=
            Nat.mod_lt _ (pow_pos hp.out.pos (n - k))
          have hle : p * (ℓ.1 % p ^ (n - k)) ≤ p * (p ^ (n - k) - 1) :=
            Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt hrem)
          have hp1 : 1 ≤ p ^ (n - k) := Nat.one_le_pow (n - k) p hp.out.pos
          have hexp : n + 1 - k = (n - k) + 1 := by omega
          rw [hexp, pow_succ']
          calc j.1 + p * (ℓ.1 % p ^ (n - k)) < p + p * (p ^ (n - k) - 1) :=
                Nat.add_lt_add_of_lt_of_le j.2 hle
            _ = p * (1 + (p ^ (n - k) - 1)) := by ring
            _ = p * p ^ (n - k) := by rw [Nat.add_sub_of_le hp1]) := by
  ext
  rw [val_nsmul, val_shellMk, val_mkOfNatLt]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hexp1 : n + 1 - k = (n - k) + 1 := by omega
  have hdiv_mod : (ℓ.1 : ℚ) =
      ((ℓ.1 / p ^ (n - k) : ℕ) : ℚ) * (p : ℚ) ^ (n - k) +
        ((ℓ.1 % p ^ (n - k) : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod ℓ.1 (p ^ (n - k))).symm.trans (by ring)
  have hmul : (((p ^ k : ℕ) : ℚ) *
      ((j.1 : ℚ) / (p : ℚ) ^ (n + 1) + (ℓ.1 : ℚ) / (p : ℚ) ^ n)) =
      ((j.1 + p * (ℓ.1 % p ^ (n - k)) : ℕ) : ℚ) / (p : ℚ) ^ (n + 1 - k) +
        ((ℓ.1 / p ^ (n - k) : ℕ) : ℚ) := by
    have hn_eq : (p : ℚ) ^ n = (p : ℚ) ^ k * (p : ℚ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hn1_eq : (p : ℚ) ^ (n + 1) = (p : ℚ) ^ k * (p : ℚ) ^ (n + 1 - k) := by
      rw [← pow_add, hexp1]; congr 1; omega
    rw [hn_eq, hn1_eq, hdiv_mod, hexp1, pow_succ']
    push_cast
    have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp0
    have hpnk0 : (p : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hp0
    field_simp [hp0, hpk0, hpnk0]
    ring
  have hcast_div :
      (((ℓ.1 / p ^ (n - k) : ℕ) : ℚ)) = (((ℓ.1 / p ^ (n - k) : ℕ) : ℤ) : ℚ) :=
    (Int.cast_natCast _).symm
  rw [hmul, hcast_div, Int.fract_add_intCast]
  refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
  have hp_pos_q : (0 : ℚ) < (p : ℚ) ^ (n + 1 - k) := by positivity
  rw [div_lt_one hp_pos_q]
  exact_mod_cast (by
    have hrem : ℓ.1 % p ^ (n - k) < p ^ (n - k) :=
      Nat.mod_lt _ (pow_pos hp.out.pos (n - k))
    have hle : p * (ℓ.1 % p ^ (n - k)) ≤ p * (p ^ (n - k) - 1) :=
      Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt hrem)
    have hp1 : 1 ≤ p ^ (n - k) := Nat.one_le_pow (n - k) p hp.out.pos
    rw [hexp1, pow_succ']
    calc j.1 + p * (ℓ.1 % p ^ (n - k)) < p + p * (p ^ (n - k) - 1) :=
          Nat.add_lt_add_of_lt_of_le j.2 hle
      _ = p * (1 + (p ^ (n - k) - 1)) := by ring
      _ = p * p ^ (n - k) := by rw [Nat.add_sub_of_le hp1])

theorem pow_nsmul_shellMk_self (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (j : Fin p)
    (ℓ : Fin (p ^ n)) :
    (p ^ n) • shellMk p n j ℓ = mkOfNatLt hp.out.pos 1 j.1 (by simp) := by
  have h := congrArg PrueferDual.val (pow_nsmul_shellMk_of_le p (le_rfl : n ≤ n) j ℓ)
  rw [val_mkOfNatLt] at h
  have hn1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
  ext
  rw [h, val_mkOfNatLt]
  simp only [tsub_self, pow_zero, Nat.mod_one, mul_zero, add_zero, hn1, pow_one]

theorem valuation_and_norm_shellMk (p : ℕ) [hp : Fact p.Prime] (n : ℕ) {j : Fin p} (hj : j.1 ≠ 0)
    (ℓ : Fin (p ^ n)) :
    ((shellMk p n j ℓ).val : ℚ_[p]).valuation = -((n + 1 : ℕ) : ℤ) ∧
      ‖((shellMk p n j ℓ).val : ℚ_[p])‖ = (p : ℝ) ^ (n + 1) := by
  have ht_ne : shellMk p n j ℓ ≠ 0 := by
    intro h0
    have hmem := shellMk_mem_levelShell p n hj ℓ
    rw [h0, levelShell_succ, Finset.mem_sdiff] at hmem
    exact hmem.2 (zero_mem_levelSet p n)
  rcases (existsUnique_reduced_repr p ht_ne).exists with
    ⟨⟨m, k⟩, hm1, _, hk_lt, hcop, hval, hnorm, hv⟩
  dsimp only at hm1 hk_lt hcop hval hnorm hv
  have hm_eq : m = n + 1 := by
    have hmem := shellMk_mem_levelShell p n hj ℓ
    rw [levelShell_succ, Finset.mem_sdiff] at hmem
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_le : m ≤ n := by omega
      have htm : shellMk p n j ℓ ∈ levelSet p m := by
        rw [mem_levelSet_iff_exists_mkOfNatLt]
        refine ⟨k, hk_lt, ?_⟩
        ext
        exact hval.trans (val_mkOfNatLt hp.out.pos m k hk_lt).symm
      exact hmem.2 (levelSet_mono p hm_le htm)
    · have hn1_le : n + 1 ≤ m - 1 := by omega
      have hpow0 : (p ^ (m - 1)) • shellMk p n j ℓ = 0 :=
        (mem_levelSet_iff_pow_nsmul_eq_zero p (m - 1) _).mp (levelSet_mono p hn1_le hmem.1)
      have hden1 : ((shellMk p n j ℓ).val * (p : ℚ) ^ (m - 1)).den = 1 :=
        (mem_levelSet_iff p (m - 1) _).mp
          ((mem_levelSet_iff_pow_nsmul_eq_zero p (m - 1) _).mpr hpow0)
      have hmul : (shellMk p n j ℓ).val * (p : ℚ) ^ (m - 1) = (k : ℚ) / (p : ℚ) := by
        have hm_pow : (p : ℚ) ^ m = (p : ℚ) * (p : ℚ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        rw [hval, hm_pow]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpm0 : (p : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hp0
        field_simp [hp0, hpm0]
      rw [hmul] at hden1
      have hnum := (Rat.den_eq_one_iff ((k : ℚ) / (p : ℚ))).mp hden1
      have hk_eq : (k : ℚ) = (((k : ℚ) / (p : ℚ)).num : ℚ) * (p : ℚ) := by
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        rw [hnum, div_mul_cancel₀ _ hp0]
      have hdvd_z : (p : ℤ) ∣ (k : ℤ) := ⟨((k : ℚ) / (p : ℚ)).num, by
        have : (k : ℤ) = ((k : ℚ) / (p : ℚ)).num * (p : ℤ) := by exact_mod_cast hk_eq
        linarith⟩
      have hdvd_n : p ∣ k := Int.ofNat_dvd.mp hdvd_z
      have hdvd_one : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_n (dvd_refl p)
      exact hp.out.not_dvd_one hdvd_one
  subst hm_eq
  exact ⟨hv, hnorm⟩

/-- Exact parameterization of `levelShell p (n + 1)` by `(j, ℓ)` with `j : Fin p`, `j.1 ≠ 0`, and
`ℓ : Fin (p ^ n)`. -/
theorem sum_levelShell_succ_eq (p : ℕ) [hp : Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : PrueferDual p → M) :
    (∑ t ∈ levelShell p (n + 1), g t) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 ≠ 0),
        ∑ ℓ : Fin (p ^ n), g (shellMk p n j ℓ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (jℓ : Fin p × Fin (p ^ n)) _ ↦ shellMk p n jℓ.1 jℓ.2)
    (fun jℓ hjℓ ↦ ?_)
    (fun a ha b hb hab ↦ ?_)
    (fun t ht ↦ ?_)
    (fun _ _ ↦ rfl)
  · rcases Finset.mem_product.mp hjℓ with ⟨hj, _⟩
    exact shellMk_mem_levelShell p n (Finset.mem_filter.mp hj).2 jℓ.2
  · have hval : (a.1.1 + p * a.2.1 : ℚ) / (p : ℚ) ^ (n + 1) =
        (b.1.1 + p * b.2.1 : ℚ) / (p : ℚ) ^ (n + 1) := by
      simpa [shellMk, val_mkOfNatLt] using congrArg PrueferDual.val hab
    have hp0 : (p : ℚ) ^ (n + 1) ≠ 0 :=
      pow_ne_zero (n + 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hnat : a.1.1 + p * a.2.1 = b.1.1 + p * b.2.1 := by
      exact_mod_cast (div_left_inj₀ hp0).mp hval
    have hj_eq : a.1.1 = b.1.1 := by
      have h1 : (a.1.1 + p * a.2.1) % p = a.1.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.2]
      have h2 : (b.1.1 + p * b.2.1) % p = b.1.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.1.2]
      rw [← h1, ← h2, hnat]
    have hℓ_eq : a.2.1 = b.2.1 := by
      rw [hj_eq] at hnat
      exact Nat.mul_left_cancel hp.out.pos (Nat.add_left_cancel hnat)
    exact Prod.ext (Fin.ext hj_eq) (Fin.ext hℓ_eq)
  · rw [levelShell_succ, Finset.mem_sdiff] at ht
    rcases (mem_levelSet_iff_exists_mkOfNatLt p (n + 1) t).mp ht.1 with ⟨k, hk, rfl⟩
    have hmod_ne : k % p ≠ 0 := by
      intro hmod0
      apply ht.2
      rw [mem_levelSet_iff_exists_mkOfNatLt]
      have hdiv_lt : k / p < p ^ n := by
        rw [Nat.div_lt_iff_lt_mul hp.out.pos, mul_comm, ← pow_succ']
        exact hk
      refine ⟨k / p, hdiv_lt, ?_⟩
      ext
      rw [val_mkOfNatLt, val_mkOfNatLt, pow_succ']
      have hk_eq : (k : ℚ) = (p : ℚ) * ((k / p : ℕ) : ℚ) := by
        have := Nat.div_add_mod k p
        rw [hmod0, add_zero] at this
        exact_mod_cast this.symm
      rw [hk_eq]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hpN0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hp0
      field_simp [hp0, hpN0]
    have hdiv_lt : k / p < p ^ n := by
      rw [Nat.div_lt_iff_lt_mul hp.out.pos, mul_comm, ← pow_succ']
      exact hk
    refine ⟨(⟨k % p, Nat.mod_lt k hp.out.pos⟩, ⟨k / p, hdiv_lt⟩), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod_ne⟩, Finset.mem_univ _⟩
    · ext
      dsimp [shellMk]
      rw [val_mkOfNatLt, val_mkOfNatLt]
      congr 1
      exact_mod_cast (by have := Nat.div_add_mod k p; omega : k % p + p * (k / p) = k)

end PrueferDual

/-- *Prüfer Shell Fourier Inversion Identity*: over any characteristic-zero field $F$ with an
injective character $\psi : \mathrm{PrueferDual}\,p \to+ \mathrm{Additive}\,F^\times$, summing a
level-$n$ trigonometric polynomial $\sum_{m < p^n} c_m \psi(-\{t m\}_p)$ against $\psi(\{t z\}_p)$
along the ray `shellMk p n j ℓ` ($\ell \in \mathrm{Fin}\,(p^n)$) and dividing by $p^n$ evaluates to
$c(z.\mathrm{appr}\,n) \cdot (\psi(1/p))^{j \cdot z.\mathrm{digit}\,n}$. -/
theorem sum_shellMk_fourier_eq (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F] [CharZero F]
    {ψ : PrueferDual p →+ Additive Fˣ} (hψ : Function.Injective ψ) (n : ℕ) (j : Fin p)
    (c : ℕ → F) (z : ℤ_[p]) :
    ((p : F) ^ n)⁻¹ *
      (∑ ℓ : Fin (p ^ n),
        (∑ m ∈ Finset.range (p ^ n),
          c m * prueferCharVal ψ (-fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (m : ℚ_[p])))) *
          prueferCharVal ψ (fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (z : ℚ_[p])))) =
      c (z.appr n) *
        (prueferCharVal ψ (PrueferDual.levelGen p 1)) ^ (j.1 * z.digit n) := by
  have hswap :
      (∑ ℓ : Fin (p ^ n),
        (∑ m ∈ Finset.range (p ^ n),
          c m * prueferCharVal ψ (-fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (m : ℚ_[p])))) *
          prueferCharVal ψ (fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (z : ℚ_[p])))) =
      ∑ m ∈ Finset.range (p ^ n),
        c m *
          prueferCharVal ψ (fractPart p
            (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) * ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) *
          ∑ t ∈ PrueferDual.levelSet p n,
            prueferCharVal ψ (fractPart p
              ((t.val : ℚ_[p]) * ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinner :
        (∑ ℓ : Fin (p ^ n),
          c m * prueferCharVal ψ (-fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (m : ℚ_[p]))) *
            prueferCharVal ψ (fractPart p
              (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (z : ℚ_[p])))) =
        c m *
          prueferCharVal ψ (fractPart p
            (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) * ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) *
          ∑ ℓ : Fin (p ^ n),
            prueferCharVal ψ (fractPart p
              (((PrueferDual.mkOfNatLt hp.out.pos n ℓ.1 ℓ.2).val : ℚ_[p]) *
                ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hcombine :
          prueferCharVal ψ (-fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (m : ℚ_[p]))) *
            prueferCharVal ψ (fractPart p
              (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) * (z : ℚ_[p]))) =
          prueferCharVal ψ (fractPart p
            (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) *
              ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) := by
        rw [← prueferCharVal_add, ← map_neg, ← map_add]
        congr 2
        rw [PadicInt.coe_sub, PadicInt.coe_natCast]
        ring
      have hsplit :
          fractPart p (((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) *
              ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) =
            fractPart p (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) *
              ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) +
            fractPart p (((PrueferDual.mkOfNatLt hp.out.pos n ℓ.1 ℓ.2).val : ℚ_[p]) *
              ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by
        rw [← map_add]
        congr 1
        have hshell_qp :
            ((PrueferDual.shellMk p n j ℓ).val : ℚ_[p]) =
              ((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) +
                ((PrueferDual.mkOfNatLt hp.out.pos n ℓ.1 ℓ.2).val : ℚ_[p]) := by
          rw [PrueferDual.val_shellMk, PrueferDual.val_mkOfNatLt, Rat.cast_add,
            Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast]
        rw [hshell_qp, add_mul]
      rw [mul_assoc (c m), hcombine, hsplit, prueferCharVal_add, ← mul_assoc]
    rw [hinner]
    congr 1
    rw [PrueferDual.sum_levelSet_eq_sum_fin]
  rw [hswap]
  have hmem : z.appr n ∈ Finset.range (p ^ n) := Finset.mem_range.mpr (z.appr_lt n)
  have hsingle :
      (∑ m ∈ Finset.range (p ^ n),
        c m *
          prueferCharVal ψ (fractPart p
            (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) * ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) *
          ∑ t ∈ PrueferDual.levelSet p n,
            prueferCharVal ψ (fractPart p
              ((t.val : ℚ_[p]) * ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p])))) =
      c (z.appr n) *
        prueferCharVal ψ (fractPart p
          (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) *
            ((z - (z.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) *
        (p : F) ^ n := by
    rw [Finset.sum_eq_single (z.appr n)]
    · have hker : PadicInt.toZModPow n (z - (z.appr n : ℤ_[p])) = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
        exact PadicInt.appr_spec n z
      have horth := sum_levelSet_char_eq p hψ n (z - (z.appr n : ℤ_[p]))
      change (∑ t ∈ PrueferDual.levelSet p n,
          prueferCharVal ψ (fractPart p
            ((t.val : ℚ_[p]) * ((z - (z.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])))) = _ at horth
      rw [horth]
      simp only [hker, ↓reduceIte]
    · intro m hm hne
      have hnker : PadicInt.toZModPow n (z - (m : ℤ_[p])) ≠ 0 := by
        intro h0
        have hker_z : PadicInt.toZModPow n (z - (z.appr n : ℤ_[p])) = 0 := by
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
          exact PadicInt.appr_spec n z
        have heq_mod : PadicInt.toZModPow n (m : ℤ_[p]) =
            PadicInt.toZModPow n (z.appr n : ℤ_[p]) := by
          rw [map_sub, sub_eq_zero] at h0 hker_z
          exact h0.symm.trans hker_z
        rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff',
          Nat.mod_eq_of_lt (Finset.mem_range.mp hm), Nat.mod_eq_of_lt (z.appr_lt n)] at heq_mod
        exact hne heq_mod
      have horth := sum_levelSet_char_eq p hψ n (z - (m : ℤ_[p]))
      change (∑ t ∈ PrueferDual.levelSet p n,
          prueferCharVal ψ (fractPart p
            ((t.val : ℚ_[p]) * ((z - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p])))) = _ at horth
      rw [horth]
      simp only [hnker, ↓reduceIte, mul_zero]
    · intro hnot
      exact False.elim (hnot hmem)
  rw [hsingle]
  have hpF_ne : (p : F) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  set fval : F := prueferCharVal ψ (fractPart p
    (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) * ((z - (z.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])))
  have hcancel : ((p : F) ^ n)⁻¹ * (c (z.appr n) * fval * (p : F) ^ n) = c (z.appr n) * fval := by
    calc ((p : F) ^ n)⁻¹ * (c (z.appr n) * fval * (p : F) ^ n)
        = (((p : F) ^ n)⁻¹ * (p : F) ^ n) * (c (z.appr n) * fval) := by ring
      _ = c (z.appr n) * fval := by rw [inv_mul_cancel₀ hpF_ne, one_mul]
  rw [hcancel]
  congr 1
  dsimp only [fval]
  rcases Ideal.mem_span_singleton.mp (PadicInt.appr_spec (n + 1) z) with ⟨w, hw⟩
  have hz_decomp :
      (z - (z.appr n : ℤ_[p]) : ℤ_[p]) =
        (z.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ n + (p : ℤ_[p]) ^ (n + 1) * w := by
    have happr := PadicInt.appr_succ_eq_add_digit_mul_pow z n
    have hcast : (z.appr (n + 1) : ℤ_[p]) =
        (z.appr n : ℤ_[p]) + (z.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
      exact_mod_cast happr
    linear_combination hw + hcast
  have hfract_eq :
      fractPart p (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) *
        ((z - (z.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) =
      (j.1 * z.digit n) • PrueferDual.levelGen p 1 := by
    have hprod :
        (((j.1 : ℚ) / (p : ℚ) ^ (n + 1) : ℚ_[p]) *
          ((z - (z.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) =
        (j.1 * z.digit n) • (((PrueferDual.levelGen p 1).val : ℚ_[p])) +
          (((j.1 : ℤ_[p]) * w : ℤ_[p]) : ℚ_[p]) := by
      have hgen_qp :
          (((PrueferDual.levelGen p 1).val : ℚ_[p])) = (1 : ℚ_[p]) / (p : ℚ_[p]) := by
        have hv1 : (PrueferDual.levelGen p 1).val = 1 / (p : ℚ) := by
          simp [PrueferDual.val_levelGen]
        rw [hv1, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      rw [hz_decomp, hgen_qp, pow_succ, nsmul_eq_mul, Nat.cast_mul]
      repeat rw [PadicInt.coe_add]
      repeat rw [PadicInt.coe_mul]
      repeat rw [PadicInt.coe_pow]
      repeat rw [PadicInt.coe_natCast]
      repeat rw [Rat.cast_natCast]
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hpN0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n hp0
      field_simp [hp0, hpN0]
      ring
    rw [hprod, map_add, fractPart_padicInt, add_zero, map_nsmul, fractPart_coe_prueferDual]
  rw [hfract_eq, prueferCharVal_nsmul]

/-- Discrete level-$1$ character inversion on $\mathrm{Fin}\,p$: for any $B : \mathrm{Fin}\,p \to F$
over a characteristic-zero field $F$, its finite Fourier transform recovers $B(d)$ at every digit
$d \in \mathrm{Fin}\,p$. -/
theorem sum_fin_fourier_digit_eq (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F] [CharZero F]
    {ψ : PrueferDual p →+ Additive Fˣ} (hψ : Function.Injective ψ)
    (B : Fin p → F) (d : Fin p) :
    (∑ j : Fin p,
      ((p : F)⁻¹ * ∑ r : Fin p,
        B r * (prueferCharVal ψ (-PrueferDual.levelGen p 1)) ^ (j.1 * r.1)) *
      (prueferCharVal ψ (PrueferDual.levelGen p 1)) ^ (j.1 * d.1)) = B d := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin p,
      (∑ j : Fin p,
        (p : F)⁻¹ *
          (B r * (prueferCharVal ψ (-PrueferDual.levelGen p 1)) ^ (j.1 * r.1)) *
          (prueferCharVal ψ (PrueferDual.levelGen p 1)) ^ (j.1 * d.1)) =
      if r = d then B d else 0 := by
    intro r
    have hfactor :
        (∑ j : Fin p,
          (p : F)⁻¹ *
            (B r * (prueferCharVal ψ (-PrueferDual.levelGen p 1)) ^ (j.1 * r.1)) *
            (prueferCharVal ψ (PrueferDual.levelGen p 1)) ^ (j.1 * d.1)) =
        B r * ((p : F)⁻¹ * ∑ t ∈ PrueferDual.levelSet p 1,
          prueferCharVal ψ (-fractPart p ((t.val : ℚ_[p]) * (r.1 : ℚ_[p]))) *
            prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (d.1 : ℚ_[p])))) := by
      rw [Finset.mul_sum, Finset.mul_sum, PrueferDual.sum_levelSet_eq_sum_fin]
      refine Finset.sum_bij (fun (j : Fin p) _ ↦ ⟨j.1, by simp⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun k _ ↦ ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _, by ext; simp⟩)
        (fun j _ ↦ ?_)
      have hfr : ∀ k : ℕ,
          fractPart p (((PrueferDual.mkOfNatLt hp.out.pos 1 j.1 (by simp)).val : ℚ_[p]) *
            (k : ℚ_[p])) = (j.1 * k) • PrueferDual.levelGen p 1 := by
        intro k
        have heq :
            ((PrueferDual.mkOfNatLt hp.out.pos 1 j.1 (by simp)).val : ℚ_[p]) *
              (k : ℚ_[p]) =
            (j.1 * k) • ((PrueferDual.levelGen p 1).val : ℚ_[p]) := by
          have hv1 : (PrueferDual.levelGen p 1).val = 1 / (p : ℚ) := by
            simp [PrueferDual.val_levelGen]
          rw [PrueferDual.val_mkOfNatLt, hv1, pow_one, nsmul_eq_mul,
            Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_natCast,
            Nat.cast_mul]
          ring
        rw [heq, map_nsmul, fractPart_coe_prueferDual]
      rw [hfr r.1, hfr d.1, ← smul_neg, prueferCharVal_nsmul, prueferCharVal_nsmul]
      ring
    rw [hfactor]
    have horth := inv_pow_mul_sum_levelSet_char_eq_ite p hψ 1 (r.1 : ℤ_[p]) (d.1 : ℤ_[p])
    rw [pow_one] at horth
    change ((p : F)⁻¹ * ∑ t ∈ PrueferDual.levelSet p 1,
        prueferCharVal ψ (-fractPart p ((t.val : ℚ_[p]) * ((r.1 : ℤ_[p]) : ℚ_[p]))) *
          prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * ((d.1 : ℤ_[p]) : ℚ_[p])))) = _ at horth
    simp only [PadicInt.coe_natCast] at horth
    rw [horth]
    have hmod_iff :
        (PadicInt.toZModPow 1 (d.1 : ℤ_[p]) = PadicInt.toZModPow 1 (r.1 : ℤ_[p])) ↔ r = d := by
      rw [map_natCast, map_natCast, pow_one, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt d.2, Nat.mod_eq_of_lt r.2]
      exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
    by_cases hrd : r = d
    · have hm : PadicInt.toZModPow 1 (d.1 : ℤ_[p]) = PadicInt.toZModPow 1 (r.1 : ℤ_[p]) :=
        hmod_iff.mpr hrd
      simp only [hm, hrd, ↓reduceIte, mul_one]
    · have hm : ¬ (PadicInt.toZModPow 1 (d.1 : ℤ_[p]) = PadicInt.toZModPow 1 (r.1 : ℤ_[p])) :=
        mt hmod_iff.mp hrd
      simp only [hm, hrd, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  simp

/-! ### 3. Ultrametric Translate-Span Non-Density Criteria on `PrueferDual p` -/

namespace PrueferDual

/-- Additive group translation $(\tau_s f)(t) = f(t + s)$ on `PrueferDual p`. -/
def prueferTranslate {p : ℕ} {α : Type*} (s : PrueferDual p) (f : PrueferDual p → α)
    (t : PrueferDual p) : α :=
  f (t + s)

@[simp]
theorem prueferTranslate_apply {p : ℕ} {α : Type*} (s : PrueferDual p) (f : PrueferDual p → α)
    (t : PrueferDual p) :
    prueferTranslate s f t = f (t + s) := by
  unfold prueferTranslate
  rfl

/-- Sup-norm density of the $K$-linear span of group translates $\{\tau_s \hat{\mu} : s \in
\widehat{\mathbb{Z}}_p\}$ in $c_0(\widehat{\mathbb{Z}}_p, K) = \{g : \lim_{|t|_p \to \infty}
\|g(t)\| = 0\}$. -/
def IsDenseTranslateSpanInC0 (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    (muHat : PrueferDual p → K) : Prop :=
  ∀ g : PrueferDual p → K,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : PrueferDual p, t ∉ levelSet p N → ‖g t‖ < ε) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (c : Fin m → K) (s : Fin m → PrueferDual p),
        ∀ t : PrueferDual p, ‖g t - ∑ i : Fin m, c i * prueferTranslate (s i) muHat t‖ < ε

private lemma sum_levelSet_translate_eq (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (ψ : PrueferDual p →+ Additive Kˣ) (muHat : PrueferDual p → K) {N : ℕ}
    {s : PrueferDual p} (hs : s ∈ levelSet p N) (z : ℤ_[p]) :
    (∑ t ∈ levelSet p N,
        prueferTranslate s muHat t *
          prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z : ℚ_[p])))) =
      prueferCharVal ψ (-fractPart p ((s.val : ℚ_[p]) * (z : ℚ_[p]))) *
        ∑ u ∈ levelSet p N,
          muHat u * prueferCharVal ψ (fractPart p ((u.val : ℚ_[p]) * (z : ℚ_[p]))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun t _ ↦ t + s)
    (fun t ht ↦ add_mem_levelSet p ht hs)
    (fun a _ b _ hab ↦ add_right_cancel hab)
    (fun u hu ↦ ⟨u - s, sub_mem_levelSet p hu hs, sub_add_cancel u s⟩)
    (fun t _ ↦ ?_)
  rw [prueferTranslate_apply]
  have hfr_add :
      fractPart p (((t + s).val : ℚ_[p]) * (z : ℚ_[p])) =
        fractPart p ((t.val : ℚ_[p]) * (z : ℚ_[p])) +
          fractPart p ((s.val : ℚ_[p]) * (z : ℚ_[p])) := by
    let c_int : ℤ := ⌊t.val + s.val⌋
    have hcarry : ((t + s).val : ℚ) = t.val + s.val - (c_int : ℚ) := by
      rw [val_add, ← Int.self_sub_floor]
    have hcarry_qp :
        ((t + s).val : ℚ_[p]) =
          (t.val : ℚ_[p]) + (s.val : ℚ_[p]) - (c_int : ℚ_[p]) := by
      rw [hcarry, Rat.cast_sub, Rat.cast_add, Rat.cast_intCast]
    have hcz : (((c_int : ℤ_[p]) * z : ℤ_[p]) : ℚ_[p]) = (c_int : ℚ_[p]) * (z : ℚ_[p]) := rfl
    have hqp :
        ((t + s).val : ℚ_[p]) * (z : ℚ_[p]) =
          (t.val : ℚ_[p]) * (z : ℚ_[p]) + (s.val : ℚ_[p]) * (z : ℚ_[p]) -
            (((c_int : ℤ_[p]) * z : ℤ_[p]) : ℚ_[p]) := by
      rw [hcz, hcarry_qp]
      ring
    rw [hqp, map_sub, fractPart_padicInt, sub_zero, map_add]
  have hfr_diff :
      fractPart p ((t.val : ℚ_[p]) * (z : ℚ_[p])) =
        -fractPart p ((s.val : ℚ_[p]) * (z : ℚ_[p])) +
          fractPart p (((t + s).val : ℚ_[p]) * (z : ℚ_[p])) := by
    rw [hfr_add]
    abel
  rw [hfr_diff, prueferCharVal_add]
  ring

private lemma exists_levelSet_containing_tuple (p : ℕ) [Fact p.Prime] {m : ℕ}
    (s : Fin m → PrueferDual p) :
    ∃ N₀ : ℕ, ∀ i : Fin m, s i ∈ levelSet p N₀ := by
  choose f hf using fun i : Fin m ↦ (s i).exists_mul_pow_den_eq_one
  refine ⟨Finset.univ.sup f, fun i ↦ ?_⟩
  exact levelSet_mono p (Finset.le_sup (Finset.mem_univ i))
    ((mem_levelSet_iff p (f i) (s i)).mpr (hf i))

private lemma ultrametric_sum_norm_lt {ι K : Type*} [NormedField K] [IsUltrametricDist K]
    (I : Finset ι) {ε : ℝ} (hε : 0 < ε) (F : ι → K)
    (hF : ∀ x ∈ I, ‖F x‖ < ε) :
    ‖∑ x ∈ I, F x‖ < ε := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hε
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt : ‖F a‖ < ε := hF a (Finset.mem_insert_self a S)
    have hS_lt : ‖∑ x ∈ S, F x‖ < ε := ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (F a) _) (max_lt ha_lt hS_lt)

/-- *Zero-Limit Obstruction to Translate-Span Density*: in any ultrametric normed field $K$, if
there exists a point $z_0 \in \mathbb{Z}_p$ along which the partial Fourier sums
$\sum_{t \in \mathrm{levelSet}\,p\,N} \hat{\mu}(t)\psi(\{t z_0\}_p)$ converge to $0$ as
$N \to \infty$, then $\mathrm{span}_K\{\tau_s \hat{\mu} : s \in \widehat{\mathbb{Z}}_p\}$ is not
sup-norm dense in $c_0(\widehat{\mathbb{Z}}_p, K)$. -/
theorem not_isDenseTranslateSpanInC0_of_tendsto_zero (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] (ψ : PrueferDual p →+ Additive Kˣ)
    {muHat : PrueferDual p → K} {z₀ : ℤ_[p]}
    (hz₀ : Tendsto
      (fun N : ℕ ↦ ∑ t ∈ levelSet p N,
        muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p]))))
      atTop (𝓝 0)) :
    ¬ IsDenseTranslateSpanInC0 p muHat := by
  classical
  intro hdense
  let δ₀ : PrueferDual p → K := fun t ↦ if t = 0 then 1 else 0
  have hδ₀_c0 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : PrueferDual p, t ∉ levelSet p N → ‖δ₀ t‖ < ε := by
    intro ε hε
    refine ⟨0, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ zero_mem_levelSet p 0)
    simp [δ₀, ht0, hε]
  rcases hdense δ₀ hδ₀_c0 (1 / 2) (by norm_num) with ⟨m, c, s, happrox⟩
  rcases exists_levelSet_containing_tuple p s with ⟨N₀, hsN₀⟩
  let gval : K := ∑ i : Fin m,
    c i * prueferCharVal ψ (-fractPart p (((s i).val : ℚ_[p]) * (z₀ : ℚ_[p])))
  have hineq : ∀ N ≥ N₀,
      ‖(1 : K) - gval * ∑ t ∈ levelSet p N,
          muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p])))‖ < 1 / 2 := by
    intro N hN
    have hident :
        (1 : K) - gval * ∑ t ∈ levelSet p N,
            muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p]))) =
        ∑ t ∈ levelSet p N,
          (δ₀ t - ∑ i : Fin m, c i * prueferTranslate (s i) muHat t) *
            prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p]))) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ t ∈ levelSet p N,
          δ₀ t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p])))) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [δ₀]
        · intro t _ ht; simp [δ₀, ht]
        · intro h0; exact False.elim (h0 (zero_mem_levelSet p N))
      have h2 :
          (∑ t ∈ levelSet p N,
            (∑ i : Fin m, c i * prueferTranslate (s i) muHat t) *
              prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p])))) =
          gval * ∑ t ∈ levelSet p N,
            muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p]))) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsi : s i ∈ levelSet p N := levelSet_mono p hN (hsN₀ i)
        have htr :
            (∑ t ∈ levelSet p N,
              c i * prueferTranslate (s i) muHat t *
                prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p])))) =
            c i * ∑ t ∈ levelSet p N,
              prueferTranslate (s i) muHat t *
                prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p]))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [htr, sum_levelSet_translate_eq p ψ muHat hsi z₀, ← mul_assoc]
      rw [h1, h2]
    rw [hident]
    refine ultrametric_sum_norm_lt (levelSet p N) (by norm_num) _ fun t _ ↦ ?_
    rw [norm_mul, norm_prueferCharVal_eq_one p ψ _, mul_one]
    exact happrox t
  have hprod0 : Tendsto
      (fun N : ℕ ↦ gval * ∑ t ∈ levelSet p N,
        muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p]))))
      atTop (𝓝 0) := by
    simpa using hz₀.const_mul gval
  have hsub1 : Tendsto
      (fun N : ℕ ↦ ‖(1 : K) - gval * ∑ t ∈ levelSet p N,
        muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p])))‖)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : K))).sub hprod0).norm
  rcases (Filter.eventually_atTop.mp
      (hsub1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
    with ⟨N₁, hN₁⟩
  have hlt := hineq (max N₀ N₁) (le_max_left _ _)
  have hgt : (1 / 2 : ℝ) < ‖(1 : K) - gval * ∑ t ∈ levelSet p (max N₀ N₁),
      muHat t * prueferCharVal ψ (fractPart p ((t.val : ℚ_[p]) * (z₀ : ℚ_[p])))‖ :=
    hN₁ (max N₀ N₁) (le_max_right _ _)
  linarith

/-- *Oscillating-Norm Obstruction at Zero to Translate-Span Density*: in any ultrametric normed
field $K$, if for every threshold $N_0$ there exist levels $N_1, N_2 \ge N_0$ with
$\|\sum_{t \in \mathrm{levelSet}\,p\,N_1} \hat{\mu}(t)\| <
\|\sum_{t \in \mathrm{levelSet}\,p\,N_2} \hat{\mu}(t)\|$, then
$\mathrm{span}_K\{\tau_s \hat{\mu} : s \in \widehat{\mathbb{Z}}_p\}$ is not sup-norm dense in
$c_0(\widehat{\mathbb{Z}}_p, K)$. -/
theorem not_isDenseTranslateSpanInC0_of_oscillating_norm_zero (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] {muHat : PrueferDual p → K}
    (hosc : ∀ N₀ : ℕ, ∃ N₁ ≥ N₀, ∃ N₂ ≥ N₀,
      ‖∑ t ∈ levelSet p N₁, muHat t‖ < ‖∑ t ∈ levelSet p N₂, muHat t‖) :
    ¬ IsDenseTranslateSpanInC0 p muHat := by
  classical
  intro hdense
  let δ₀ : PrueferDual p → K := fun t ↦ if t = 0 then 1 else 0
  have hδ₀_c0 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : PrueferDual p, t ∉ levelSet p N → ‖δ₀ t‖ < ε := by
    intro ε hε
    refine ⟨0, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ zero_mem_levelSet p 0)
    simp [δ₀, ht0, hε]
  rcases hdense δ₀ hδ₀_c0 (1 / 2) (by norm_num) with ⟨m, c, s, happrox⟩
  rcases exists_levelSet_containing_tuple p s with ⟨N₀, hsN₀⟩
  let C : K := ∑ i : Fin m, c i
  have hnorm_eq_one : ∀ N ≥ N₀, ‖C * ∑ t ∈ levelSet p N, muHat t‖ = 1 := by
    intro N hN
    have hdiff_lt : ‖(1 : K) - C * ∑ t ∈ levelSet p N, muHat t‖ < 1 / 2 := by
      have hident :
          (1 : K) - C * ∑ t ∈ levelSet p N, muHat t =
            ∑ t ∈ levelSet p N, (δ₀ t - ∑ i : Fin m, c i * prueferTranslate (s i) muHat t) := by
        rw [Finset.sum_sub_distrib]
        have h1 : (∑ t ∈ levelSet p N, δ₀ t) = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp [δ₀]
          · intro t _ ht; simp [δ₀, ht]
          · intro h0; exact False.elim (h0 (zero_mem_levelSet p N))
        have h2 :
            (∑ t ∈ levelSet p N, ∑ i : Fin m, c i * prueferTranslate (s i) muHat t) =
              C * ∑ t ∈ levelSet p N, muHat t := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          have hsi : s i ∈ levelSet p N := levelSet_mono p hN (hsN₀ i)
          exact Finset.sum_bij (fun t _ ↦ t + s i)
            (fun t ht ↦ add_mem_levelSet p ht hsi)
            (fun a _ b _ hab ↦ add_right_cancel hab)
            (fun u hu ↦ ⟨u - s i, sub_mem_levelSet p hu hsi, sub_add_cancel u (s i)⟩)
            (fun _ _ ↦ rfl)
        rw [h1, h2]
      rw [hident]
      exact ultrametric_sum_norm_lt (levelSet p N) (by norm_num) _ fun t _ ↦ happrox t
    let w : K := C * ∑ t ∈ levelSet p N, muHat t
    have hw_lt : ‖(1 : K) - w‖ < 1 / 2 := hdiff_lt
    have hle1 : ‖w‖ ≤ 1 := by
      have hw : w = (1 : K) + -((1 : K) - w) := by ring
      calc ‖w‖ = ‖(1 : K) + -((1 : K) - w)‖ := congrArg norm hw
        _ ≤ max ‖(1 : K)‖ ‖-((1 : K) - w)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = 1 := by
          rw [norm_one, norm_neg]
          exact max_eq_left (le_of_lt (lt_trans hw_lt (by norm_num)))
    have hge1 : 1 ≤ ‖w‖ := by
      have h1 : (1 : K) = ((1 : K) - w) + w := by ring
      have hmax : (1 : ℝ) ≤ max ‖(1 : K) - w‖ ‖w‖ := by
        calc (1 : ℝ) = ‖(1 : K)‖ := norm_one.symm
          _ = ‖((1 : K) - w) + w‖ := congrArg norm h1
          _ ≤ max ‖(1 : K) - w‖ ‖w‖ := IsUltrametricDist.norm_add_le_max _ _
      rcases le_max_iff.mp hmax with hbad | hok
      · linarith
      · exact hok
    exact le_antisymm hle1 hge1
  rcases hosc N₀ with ⟨N₁, hN₁, N₂, hN₂, hstrict⟩
  have h1 := hnorm_eq_one N₁ hN₁
  have h2 := hnorm_eq_one N₂ hN₂
  rw [norm_mul] at h1 h2
  have hC_pos : 0 < ‖C‖ := by
    by_contra hle
    have hC0 : ‖C‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg C)
    rw [hC0, zero_mul] at h1
    norm_num at h1
  have mul_lt := mul_lt_mul_of_pos_left hstrict hC_pos
  linarith

end PrueferDual

end Padic

/-! ### 4. $p$-adic Digit Dilation on $\mathbb{Z}_p$ -/

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

private lemma summable_digitDilation_series (d : ℕ) (hd : 1 ≤ d) (x : ℤ_[p]) :
    Summable (fun n : ℕ ↦ (x.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ (d * n)) := by
  let a : ℕ → ℕ := fun m ↦ if d ∣ m then x.digit (m / d) else 0
  have hsumm : Summable (fun m : ℕ ↦ (a m : ℤ_[p]) * (p : ℤ_[p]) ^ m) := by
    simpa only [mul_comm] using summable_pow_mul (fun m ↦ (a m : ℤ_[p]))
  have hinj : Function.Injective (fun n : ℕ ↦ d * n) :=
    fun n₁ n₂ h ↦ Nat.mul_left_cancel (by omega : 0 < d) h
  refine (hsumm.comp_injective hinj).congr fun n ↦ ?_
  dsimp [a]
  have hdvd : d ∣ d * n := dvd_mul_right d n
  have hdiv : d * n / d = n := Nat.mul_div_cancel_left n (by omega : 0 < d)
  simp only [hdvd, ↓reduceIte, hdiv]

/-- Canonical $p$-adic digit dilation $\phi_d(\sum_{n \ge 0} d_n(x) p^n) = \sum_{n \ge 0} d_n(x)
p^{d n}$ on $\mathbb{Z}_p$. -/
noncomputable def digitDilation (d : ℕ) (x : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, (x.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ (d * n)

@[simp]
theorem digitDilation_one (x : ℤ_[p]) :
    digitDilation 1 x = x := by
  simpa [digitDilation] using tsum_digit_mul_pow x

@[simp]
theorem digitDilation_zero_right (d : ℕ) :
    digitDilation d (0 : ℤ_[p]) = 0 := by
  have hz0 : (0 : ℤ_[p]) = ∑' k : ℕ, ((0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ k := by simp
  have hdig0 : ∀ n : ℕ, (0 : ℤ_[p]).digit n = 0 := fun n ↦ by
    conv_lhs => rw [hz0]
    exact digit_tsum_natCast_mul_pow (fun _ ↦ hp.out.pos) n
  simp [digitDilation, hdig0]

private lemma digitDilation_eq_tsum_sparse {d : ℕ} (hd : 1 ≤ d) (x : ℤ_[p]) :
    digitDilation d x =
      ∑' m : ℕ, ((if d ∣ m then x.digit (m / d) else 0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m := by
  let f : ℕ → ℤ_[p] := fun m ↦
    ((if d ∣ m then x.digit (m / d) else 0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m
  have hinj : Function.Injective (fun n : ℕ ↦ d * n) :=
    fun n₁ n₂ h ↦ Nat.mul_left_cancel (by omega : 0 < d) h
  have hsupp : Function.support f ⊆ Set.range (fun n : ℕ ↦ d * n) := by
    intro m hm
    rw [Function.mem_support] at hm
    by_contra hnr
    have hndvd : ¬ d ∣ m := by
      rintro ⟨n, rfl⟩
      exact hnr ⟨n, rfl⟩
    exact hm (by simp [f, hndvd])
  rw [← hinj.tsum_eq hsupp]
  unfold digitDilation
  refine tsum_congr fun n ↦ ?_
  dsimp [f]
  have hdvd : d ∣ d * n := dvd_mul_right d n
  have hdiv : d * n / d = n := Nat.mul_div_cancel_left n (by omega : 0 < d)
  simp only [hdvd, ↓reduceIte, hdiv]

/-- Canonical base-$p$ digits of `digitDilation d x` ($d \ge 1$): equal to `x.digit (m / d)` when
$d \mid m$ and `0` otherwise. -/
theorem digit_digitDilation {d : ℕ} (hd : 1 ≤ d) (x : ℤ_[p]) (m : ℕ) :
    (digitDilation d x).digit m = if d ∣ m then x.digit (m / d) else 0 := by
  rw [digitDilation_eq_tsum_sparse hd x]
  refine digit_tsum_natCast_mul_pow (fun k ↦ ?_) m
  split_ifs
  · exact x.digit_lt _
  · exact hp.out.pos

/-- Truncation of `digitDilation d x` modulo $p^{d N}$ ($d \ge 1$). -/
theorem appr_digitDilation_mul {d : ℕ} (hd : 1 ≤ d) (x : ℤ_[p]) (N : ℕ) :
    (digitDilation d x).appr (d * N) = ∑ n ∈ Finset.range N, x.digit n * p ^ (d * n) := by
  rw [appr_eq_sum_digit_mul_pow]
  simp_rw [digit_digitDilation hd x]
  symm
  refine Finset.sum_bij_ne_zero (fun n _ _ ↦ d * n)
    (fun n hn _ ↦ Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hn)
      (by omega)))
    (fun a _ _ b _ _ hab ↦ Nat.mul_left_cancel (by omega) hab)
    (fun m hm hne ↦ ?_)
    (fun n _ _ ↦ ?_)
  · have hdvd : d ∣ m := by
      by_contra hndvd
      simp [hndvd] at hne
    rcases hdvd with ⟨n, rfl⟩
    have hn_lt : n < N := Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp hm)
    refine ⟨n, Finset.mem_range.mpr hn_lt, ?_, rfl⟩
    intro h0
    have hdvdn : d ∣ d * n := dvd_mul_right d n
    have hdiv : d * n / d = n := Nat.mul_div_cancel_left n (by omega : 0 < d)
    simp only [hdvdn, ↓reduceIte, hdiv] at hne
    exact hne h0
  · have hdvdn : d ∣ d * n := dvd_mul_right d n
    have hdiv : d * n / d = n := Nat.mul_div_cancel_left n (by omega : 0 < d)
    simp only [hdvdn, ↓reduceIte, hdiv]

/-- Functional equation of $p$-adic digit dilation ($d \ge 1$, $j < p$):
$\phi_d(p x + j) = p^d \phi_d(x) + j$. -/
theorem digitDilation_mul_add_natCast {d : ℕ} (hd : 1 ≤ d) (x : ℤ_[p]) {j : ℕ} (hj : j < p) :
    digitDilation d ((p : ℤ_[p]) * x + (j : ℤ_[p])) =
      (p : ℤ_[p]) ^ d * digitDilation d x + (j : ℤ_[p]) := by
  have hy_eq : (p : ℤ_[p]) * x + (j : ℤ_[p]) =
      ∑' n : ℕ, ((if n = 0 then j else x.digit (n - 1) : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
    let g : ℕ → ℤ_[p] := fun n ↦
      ((if n = 0 then j else x.digit (n - 1) : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n
    have hg_sum : Summable g := by
      simpa only [g, mul_comm] using summable_pow_mul fun n ↦
        ((if n = 0 then j else x.digit (n - 1) : ℕ) : ℤ_[p])
    rw [← hg_sum.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, g, ↓reduceIte, pow_zero, mul_one, Nat.add_sub_cancel,
      Nat.succ_ne_zero]
    have hshift :
        (∑' i : ℕ, (x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ (i + 1)) =
          (p : ℤ_[p]) * x := by
      have hterm :
          (fun i : ℕ ↦ (x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ (i + 1)) =
            fun i : ℕ ↦ (p : ℤ_[p]) * ((x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ i) := by
        ext i
        rw [pow_succ]
        ac_rfl
      rw [hterm, (hasSum_digit_mul_pow x).summable.tsum_mul_left, tsum_digit_mul_pow]
    rw [hshift, add_comm]
  have hy_dig : ∀ n : ℕ,
      ((p : ℤ_[p]) * x + (j : ℤ_[p])).digit n = if n = 0 then j else x.digit (n - 1) := by
    intro n
    rw [hy_eq]
    refine digit_tsum_natCast_mul_pow (fun k ↦ ?_) n
    split_ifs
    · exact hj
    · exact x.digit_lt _
  unfold digitDilation
  have hsum_y := summable_digitDilation_series d hd ((p : ℤ_[p]) * x + (j : ℤ_[p]))
  rw [← hsum_y.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one, hy_dig, ↓reduceIte,
    Nat.succ_ne_zero, Nat.add_sub_cancel]
  have htail :
      (∑' i : ℕ, (x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ (d * (i + 1))) =
        (p : ℤ_[p]) ^ d * ∑' i : ℕ, (x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ (d * i) := by
    have hterm :
        (fun i : ℕ ↦ (x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ (d * (i + 1))) =
          fun i : ℕ ↦ (p : ℤ_[p]) ^ d * ((x.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ (d * i)) := by
      ext i
      rw [mul_add, mul_one, pow_add]
      ac_rfl
    rw [hterm, (summable_digitDilation_series d hd x).tsum_mul_left]
  rw [htail, add_comm]

/-- $p$-adic digit dilation is $1$-Lipschitz on $\mathbb{Z}_p$ for every $d \ge 1$. -/
theorem norm_digitDilation_sub_le {d : ℕ} (hd : 1 ≤ d) (x y : ℤ_[p]) :
    ‖digitDilation d x - digitDilation d y‖ ≤ ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let k : ℕ := (x - y).valuation
    have hnorm_xy : ‖x - y‖ = (p : ℝ) ^ (-(k : ℤ)) := by
      simpa using PadicInt.norm_eq_zpow_neg_valuation hsub_ne
    have hdvd_xy : (p : ℤ_[p]) ^ k ∣ x - y := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, hnorm_xy]
    have hdig_eq : ∀ n < k, x.digit n = y.digit n := by
      intro n hn
      have ha1 : x.appr (n + 1) = y.appr (n + 1) := by
        have hdvd1 : (p : ℤ_[p]) ^ (n + 1) ∣ x - y :=
          dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt hn)) hdvd_xy
        have h1 := congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub (n + 1)).mpr hdvd1)
        simp only [PadicInt.val_toZModPow_eq_appr] at h1
        exact h1.symm
      have ha0 : x.appr n = y.appr n := by
        have hdvd0 : (p : ℤ_[p]) ^ n ∣ x - y :=
          dvd_trans (pow_dvd_pow _ (le_of_lt hn)) hdvd_xy
        have h0 := congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub n).mpr hdvd0)
        simp only [PadicInt.val_toZModPow_eq_appr] at h0
        exact h0.symm
      rw [digit_def, digit_def, ha1, ha0]
    have happr_dil : (digitDilation d x).appr (d * k) = (digitDilation d y).appr (d * k) := by
      rw [appr_digitDilation_mul hd x k, appr_digitDilation_mul hd y k]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [hdig_eq n (Finset.mem_range.mp hn)]
    have hdvd_dil : (p : ℤ_[p]) ^ (d * k) ∣ digitDilation d x - digitDilation d y := by
      rw [← PadicInt.toZModPow_eq_iff_dvd_sub]
      apply ZMod.val_injective
      simpa [PadicInt.val_toZModPow_eq_appr] using happr_dil.symm
    have hnorm_dil :
        ‖digitDilation d x - digitDilation d y‖ ≤ (p : ℝ) ^ (-((d * k : ℕ) : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr hdvd_dil)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    have hk_le : k ≤ d * k := Nat.le_mul_of_pos_left k (by omega)
    rw [hnorm_xy]
    exact hnorm_dil.trans (zpow_le_zpow_right₀ hp1 (by omega))

/-- Continuity of `digitDilation d` on $\mathbb{Z}_p$ for every $d \ge 1$. -/
theorem continuous_digitDilation {d : ℕ} (hd : 1 ≤ d) :
    Continuous (digitDilation (p := p) d) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  simpa [dist_eq_norm] using norm_digitDilation_sub_le hd x y

end PadicInt
