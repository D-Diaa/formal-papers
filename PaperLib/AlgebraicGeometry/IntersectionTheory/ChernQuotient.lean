module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import PaperLib.AlgebraicGeometry.RiemannRoch.AluffiChernCalculus
public import Mathlib.Algebra.DualNumber

/-!
# Twisted Chern Quotients and Projective-Bundle Segre Pushforwards

This module develops (under standard Lean axioms) formal power-series calculus for twisted
vector-bundle Chern series,
line-bundle Chern quotients, rank-two projective-bundle Segre pushforwards on the tautological
subbundle $\mathcal{O}_{\mathbb{P}(E)}(-1)$, and square-zero Calabi–Yau threefold Chern-quotient
expansions over an arbitrary commutative ring $R$, corresponding:

1. **Twisted vector-bundle total Chern series** (`\label{def:it-chern-quotient-series}`,
   `\label{prop:it-twist-and-quotient-expansion}`):
   `twistBundleChernSeries r c α` for $c(L \otimes E)$, its binomial coefficient expansion,
   vanishing above degree $r$, ring-homomorphism functoriality, and the square-zero base expansion
   ($\alpha^2 = 0$), specializing at $r = 3$ with $(c_0, c_1, c_2, c_3) = (1, 0, \beta, \gamma)$ to
   $1 + 3 \alpha X + \beta X^2 + (\alpha \beta + \gamma) X^3$.
2. **Line-bundle Chern-quotient series** (`\label{def:it-chern-quotient-series}`,
   `\label{prop:it-twist-and-quotient-expansion}`):
   `chernQuotientLineSeries cE u` for $c(E) (1 + u X)^{-1}$, denominator clearing, step recurrence,
   functoriality, and the finite degree-$d$ binomial-inverse expansion
   `coeff_chernQuotientLineSeries_add` for $c(E) (1 + (u + v) X)^{-1}$.
3. **Rank-two projective-bundle Segre pushforwards on $\mathcal{O}(-1)$ versus $\mathcal{O}(1)$**
   (`\label{thm:it-rank-two-segre-pushforward}`):
   `splitRankTwoChern`, Segre series factorization into $(1 + x_1 X)^{-1}(1 + x_2 X)^{-1}$,
   `tautologicalSubClass`, Fulton's pushforward sign law
   $\pi_*^\vee(\zeta_c^a) = (-1)^a s_{a - 1}(c)$ ($a \ge 1$), and $(-1)^a$ sign cancellation in
   `relPushforward_coeff_chernQuotientLineSeries_tautologicalSubClass`.
4. **Calabi–Yau threefold square-zero Chern-quotient expansion and cubic-term comparison**
   (`\label{thm:it-cy-threefold-chern-quotient}`):
   closed-form coefficients of `cyThreefoldChernQuotient` through degree $4$ under $\alpha^2 = 0$,
   its degree-$4$ product expansion isolating $\alpha_1 \alpha_2 (\psi_1 \psi_2)$ independently of
   $\beta_1, \beta_2, \gamma_1, \gamma_2$, comparison with `truncatedCYChernQuotient` whose
   $\alpha_1 \alpha_2$ term shifts to $\alpha_1 \alpha_2 (\psi_1 \psi_2 - 2 \beta_1 - 2 \beta_2)$,
   and `[Nontrivial]` separation witnesses over $\mathbb{Z}$ and `DualNumber (DualNumber ℤ)`.

## Main declarations

* `AlgebraicGeometry.twistBundleChernSeries`,
  `AlgebraicGeometry.coeff_twistBundleChernSeries`,
  `AlgebraicGeometry.coeff_twistBundleChernSeries_of_sq_eq_zero`,
  `AlgebraicGeometry.twistBundleChernSeries_three_of_sq_eq_zero`
* `AlgebraicGeometry.chernQuotientLineSeries`,
  `AlgebraicGeometry.chernQuotientLineSeries_mul_one_add`,
  `AlgebraicGeometry.coeff_chernQuotientLineSeries_add`
* `AlgebraicGeometry.splitRankTwoChern`,
  `AlgebraicGeometry.totalSegreSeries_splitRankTwoChern`,
  `AlgebraicGeometry.segreClass_splitRankTwoChern`,
  `AlgebraicGeometry.tautologicalSubClass`,
  `AlgebraicGeometry.relPushforward_tautologicalSubClass_zero`,
  `AlgebraicGeometry.relPushforward_tautologicalSubClass_pow`,
  `AlgebraicGeometry.relPushforward_coeff_chernQuotientLineSeries_tautologicalSubClass`
* `AlgebraicGeometry.cyThreefoldChernQuotient`,
  `AlgebraicGeometry.coeff_mul_cyThreefoldChernQuotient_four`,
  `AlgebraicGeometry.crossDiff_coeff_mul_cyThreefoldChernQuotient_four`,
  `AlgebraicGeometry.truncatedCYChernQuotient`,
  `AlgebraicGeometry.coeff_mul_truncatedCYChernQuotient_four`,
  `AlgebraicGeometry.crossDiff_coeff_mul_truncatedCYChernQuotient_four`,
  `AlgebraicGeometry.coeff_mul_cyThreefoldChernQuotient_sub_truncated_four`
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Twisted Vector-Bundle Total Chern Series -/

section TwistBundleChernSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Formal total Chern power series $c(L \otimes E) = \sum_{k=0}^r c_k X^k (1 + \alpha X)^{r - k}
\in R\llbracket X \rrbracket$ of a rank-$r$ vector bundle with Chern classes $c : \mathbb{N} \to R$
twisted by a line bundle with first Chern class $\alpha \in R$. -/
noncomputable def twistBundleChernSeries (r : ℕ) (c : ℕ → R) (α : R) : PowerSeries R :=
  ∑ k ∈ Finset.range (r + 1),
    PowerSeries.C (c k) * PowerSeries.X ^ k * binomialSeries α (r - k)

/-- Definitional unfolding of `twistBundleChernSeries`. -/
lemma twistBundleChernSeries_def (r : ℕ) (c : ℕ → R) (α : R) :
    twistBundleChernSeries r c α =
      ∑ k ∈ Finset.range (r + 1),
        PowerSeries.C (c k) * PowerSeries.X ^ k * binomialSeries α (r - k) := rfl

/-- General degree-$n$ coefficient of `twistBundleChernSeries r c α`. -/
@[grind =] theorem coeff_twistBundleChernSeries (r : ℕ) (c : ℕ → R) (α : R) (n : ℕ) :
    (twistBundleChernSeries r c α).coeff n =
      ∑ k ∈ Finset.range (r + 1),
        if k ≤ n then c k * ((r - k).choose (n - k) : R) * α ^ (n - k) else 0 := by
  rw [twistBundleChernSeries_def, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hcast : (r : ℤ) - (k : ℤ) = ((r - k : ℕ) : ℤ) := by omega
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [coeff_binomialSeries, hcast, Ring.choose_natCast, zsmul_eq_mul, Int.cast_natCast,
      mul_assoc]
  · rw [mul_zero]

/-- Constant coefficient of `twistBundleChernSeries r c α` equals $c_0$. -/
@[simp, grind =] theorem constantCoeff_twistBundleChernSeries (r : ℕ) (c : ℕ → R) (α : R) :
    PowerSeries.constantCoeff (twistBundleChernSeries r c α) = c 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_twistBundleChernSeries,
    Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hknot : ¬ k ≤ 0 := fun hle ↦ hk0 (Nat.eq_zero_of_le_zero hle)
    simp [hknot]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

/-- Degree-$0$ coefficient of `twistBundleChernSeries r c α` equals $c_0$. -/
@[simp, grind =] lemma coeff_twistBundleChernSeries_zero (r : ℕ) (c : ℕ → R) (α : R) :
    (twistBundleChernSeries r c α).coeff 0 = c 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_twistBundleChernSeries]

/-- For $n \le r$, the degree-$n$ coefficient of `twistBundleChernSeries r c α` is
$\sum_{k=0}^n c_k \binom{r - k}{n - k} \alpha^{n - k}$. -/
theorem coeff_twistBundleChernSeries_of_le {r n : ℕ} (hn : n ≤ r) (c : ℕ → R) (α : R) :
    (twistBundleChernSeries r c α).coeff n =
      ∑ k ∈ Finset.range (n + 1), c k * ((r - k).choose (n - k) : R) * α ^ (n - k) := by
  rw [coeff_twistBundleChernSeries,
    ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hn 1))]
  · exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  · intro k _ hknot
    exact ite_eq_right fun hle ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

/-- Strictly above rank $r$, all coefficients of `twistBundleChernSeries r c α` vanish. -/
@[simp, grind =] theorem coeff_twistBundleChernSeries_of_gt {r n : ℕ} (hn : r < n) (c : ℕ → R)
    (α : R) : (twistBundleChernSeries r c α).coeff n = 0 := by
  rw [coeff_twistBundleChernSeries]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  split_ifs
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
  · rfl

/-- At $\alpha = 0$, `twistBundleChernSeries r c 0` reduces to $\sum_{k=0}^r c_k X^k$. -/
@[simp, grind =] theorem twistBundleChernSeries_zero_alpha (r : ℕ) (c : ℕ → R) :
    twistBundleChernSeries r c 0 =
      ∑ k ∈ Finset.range (r + 1), PowerSeries.C (c k) * PowerSeries.X ^ k := by
  rw [twistBundleChernSeries_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [binomialSeries_zero_left, mul_one]

/-- Ring-homomorphism functoriality of `twistBundleChernSeries` under `PowerSeries.map`. -/
theorem twistBundleChernSeries_map (φ : R →+* S) (r : ℕ) (c : ℕ → R) (α : R) :
    (twistBundleChernSeries r c α).map φ = twistBundleChernSeries r (φ ∘ c) (φ α) := by
  rw [twistBundleChernSeries_def, twistBundleChernSeries_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X, map_binomialSeries,
    Function.comp_apply]

private lemma pow_eq_zero_of_sq_eq_zero {α : R} (hα : α ^ 2 = 0) {m : ℕ} (hm : 2 ≤ m) :
    α ^ m = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, hα, zero_mul]

private lemma coeff_C_mul_X_eq (a : R) (n : ℕ) :
    (PowerSeries.C a * PowerSeries.X).coeff n = if n = 1 then a else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite, mul_one, mul_zero]

private lemma coeff_C_mul_X_pow_eq (a : R) (k n : ℕ) :
    (PowerSeries.C a * PowerSeries.X ^ k).coeff n = if n = k then a else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- Square-zero base expansion of `twistBundleChernSeries` in degrees $1 \le n \le r$: when
$\alpha^2 = 0$, only the $k = n$ and $k = n - 1$ summands survive, giving
$c_n + (r + 1 - n) c_{n - 1} \alpha$. -/
theorem coeff_twistBundleChernSeries_of_sq_eq_zero {r n : ℕ} (hn1 : 1 ≤ n) (hnr : n ≤ r)
    (c : ℕ → R) {α : R} (hα : α ^ 2 = 0) :
    (twistBundleChernSeries r c α).coeff n =
      c n + ((r + 1 - n : ℕ) : R) * c (n - 1) * α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
  rw [Nat.add_comm 1 m] at hnr ⊢
  rw [coeff_twistBundleChernSeries_of_le hnr, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range m,
      c k * ((r - k).choose (m + 1 - k) : R) * α ^ (m + 1 - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      rw [pow_eq_zero_of_sq_eq_zero hα (by omega), mul_zero]
  have hsub1 : m + 1 - m = 1 := by omega
  have hsub2 : r - m = r + 1 - (m + 1) := by omega
  have hsub3 : m + 1 - 1 = m := by omega
  rw [hlow, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
    mul_one, hsub1, pow_one, hsub2, Nat.choose_one_right, hsub3]
  ring

/-- Explicit rank-$3$ square-zero total Chern series: when $\alpha^2 = 0$ and
$(c_0, c_1, c_2, c_3) = (1, 0, \beta, \gamma)$, `twistBundleChernSeries 3 c α` equals
$1 + 3 \alpha X + \beta X^2 + (\alpha \beta + \gamma) X^3$ in $R\llbracket X \rrbracket$. -/
theorem twistBundleChernSeries_three_of_sq_eq_zero {c : ℕ → R} {α β γ : R}
    (hc0 : c 0 = 1) (hc1 : c 1 = 0) (hc2 : c 2 = β) (hc3 : c 3 = γ) (hα : α ^ 2 = 0) :
    twistBundleChernSeries 3 c α =
      1 + PowerSeries.C (3 * α) * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2 +
        PowerSeries.C (α * β + γ) * PowerSeries.X ^ 3 := by
  ext n
  rw [map_add, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_eq, coeff_C_mul_X_pow_eq,
    coeff_C_mul_X_pow_eq]
  rcases n with _ | _ | _ | _ | m
  · simp [hc0]
  · rw [coeff_twistBundleChernSeries_of_sq_eq_zero le_rfl (by decide) c hα]
    simp [hc0, hc1]
  · rw [coeff_twistBundleChernSeries_of_sq_eq_zero (by decide) (by decide) c hα]
    simp [hc1, hc2]
  · rw [coeff_twistBundleChernSeries_of_sq_eq_zero (by decide) le_rfl c hα]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, hc2, hc3]
    norm_num
    ring
  · rw [coeff_twistBundleChernSeries_of_gt (by omega : 3 < m + 4)]
    simp

end TwistBundleChernSeries

/-! ### 2. Line-Bundle Chern-Quotient Series -/

section ChernQuotientLineSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Formal Chern-quotient power series $c_E (1 + u X)^{-1} \in R\llbracket X \rrbracket$ dividing
a formal total Chern series `cE` by a line-bundle factor $1 + u X$. -/
noncomputable def chernQuotientLineSeries (cE : PowerSeries R) (u : R) : PowerSeries R :=
  cE * binomialSeries u (-1)

/-- Definitional unfolding of `chernQuotientLineSeries`. -/
lemma chernQuotientLineSeries_def (cE : PowerSeries R) (u : R) :
    chernQuotientLineSeries cE u = cE * binomialSeries u (-1) := rfl

/-- Constant coefficient of `chernQuotientLineSeries cE u` equals that of `cE`. -/
@[simp, grind =] lemma constantCoeff_chernQuotientLineSeries (cE : PowerSeries R) (u : R) :
    PowerSeries.constantCoeff (chernQuotientLineSeries cE u) = PowerSeries.constantCoeff cE := by
  rw [chernQuotientLineSeries_def, map_mul, constantCoeff_binomialSeries, mul_one]

/-- Degree-$0$ coefficient of `chernQuotientLineSeries cE u` equals `cE.coeff 0`. -/
@[simp, grind =] lemma coeff_chernQuotientLineSeries_zero (cE : PowerSeries R) (u : R) :
    (chernQuotientLineSeries cE u).coeff 0 = cE.coeff 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_chernQuotientLineSeries]

/-- At $u = 0$, `chernQuotientLineSeries cE 0` equals `cE`. -/
@[simp, grind =] theorem chernQuotientLineSeries_zero_right (cE : PowerSeries R) :
    chernQuotientLineSeries cE 0 = cE := by
  rw [chernQuotientLineSeries_def, binomialSeries_zero_left, mul_one]

/-- Additivity of `chernQuotientLineSeries` in the numerator power series. -/
theorem chernQuotientLineSeries_add_left (c₁ c₂ : PowerSeries R) (u : R) :
    chernQuotientLineSeries (c₁ + c₂) u =
      chernQuotientLineSeries c₁ u + chernQuotientLineSeries c₂ u := by
  rw [chernQuotientLineSeries_def, chernQuotientLineSeries_def, chernQuotientLineSeries_def,
    add_mul]

/-- Clearing the denominator $(1 + u X)$ from `chernQuotientLineSeries cE u` recovers `cE`. -/
@[simp, grind =] theorem chernQuotientLineSeries_mul_one_add (cE : PowerSeries R) (u : R) :
    chernQuotientLineSeries cE u * (1 + PowerSeries.C u * PowerSeries.X) = cE := by
  rw [chernQuotientLineSeries_def, ← binomialSeries_one u, mul_assoc,
    mul_comm (binomialSeries u _), binomialSeries_mul_neg, mul_one]

/-- Step recurrence $q_{d + 1} = c_{E, d + 1} - u \, q_d$ for coefficients of
`chernQuotientLineSeries cE u`. -/
theorem coeff_succ_chernQuotientLineSeries (cE : PowerSeries R) (u : R) (d : ℕ) :
    (chernQuotientLineSeries cE u).coeff (d + 1) =
      cE.coeff (d + 1) - u * (chernQuotientLineSeries cE u).coeff d := by
  have h := congr_arg (PowerSeries.coeff (d + 1)) (chernQuotientLineSeries_mul_one_add cE u)
  rw [mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_C_mul,
    mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul] at h
  exact eq_sub_of_add_eq h

/-- Explicit degree-$d$ Cauchy sum $\sum_{k=0}^d c_{E, k} (-u)^{d - k}$ for
`chernQuotientLineSeries cE u`. -/
theorem coeff_chernQuotientLineSeries (cE : PowerSeries R) (u : R) (d : ℕ) :
    (chernQuotientLineSeries cE u).coeff d =
      ∑ k ∈ Finset.range (d + 1), cE.coeff k * (-u) ^ (d - k) := by
  rw [chernQuotientLineSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [binomialSeries_neg_one, PowerSeries.coeff_mk]

/-- Ring-homomorphism functoriality of `chernQuotientLineSeries` under `PowerSeries.map`. -/
theorem chernQuotientLineSeries_map (φ : R →+* S) (cE : PowerSeries R) (u : R) :
    (chernQuotientLineSeries cE u).map φ = chernQuotientLineSeries (cE.map φ) (φ u) := by
  rw [chernQuotientLineSeries_def, chernQuotientLineSeries_def, map_mul, map_binomialSeries]

private lemma binomialSeries_pow_nat (u : R) (z : ℤ) (a : ℕ) :
    binomialSeries u z ^ a = binomialSeries u ((a : ℤ) * z) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, binomialSeries_mul]
    congr 1; push_cast; ring

/-- Finite degree-$d$ binomial-inverse expansion for $c_E (1 + (u + v) X)^{-1}$:
\[
  [X^d]\, c_E (1 + (u + v) X)^{-1}
  = \sum_{a = 0}^d (-1)^a [X^{d - a}]\bigl(c_E (1 + u X)^{-(a + 1)}\bigr) v^a.
\] -/
theorem coeff_chernQuotientLineSeries_add (cE : PowerSeries R) (u v : R) (d : ℕ) :
    (chernQuotientLineSeries cE (u + v)).coeff d =
      ∑ a ∈ Finset.range (d + 1),
        (-1 : R) ^ a * (cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a) * v ^ a := by
  let q : PowerSeries R := PowerSeries.C (-v) * binomialSeries u (-1) * PowerSeries.X
  have hfac : (1 - q) * binomialSeries u 1 = binomialSeries (u + v) 1 := by
    dsimp only [q]
    calc
      (1 - PowerSeries.C (-v) * binomialSeries u (-1) * PowerSeries.X) * binomialSeries u 1
        = binomialSeries u 1 -
            PowerSeries.C (-v) * PowerSeries.X * (binomialSeries u 1 * binomialSeries u (-1)) := by
          ring
      _ = binomialSeries u 1 - PowerSeries.C (-v) * PowerSeries.X := by
          rw [binomialSeries_mul_neg, mul_one]
      _ = binomialSeries (u + v) 1 := by
          rw [binomialSeries_one, binomialSeries_one, map_add, map_neg]; ring
  have hmul : binomialSeries (u + v) 1 *
      (binomialSeries u (-1) * ∑ a ∈ Finset.range (d + 1), q ^ a) = 1 - q ^ (d + 1) := by
    calc
      binomialSeries (u + v) 1 * (binomialSeries u (-1) * ∑ a ∈ Finset.range (d + 1), q ^ a)
        = (1 - q) * (binomialSeries u 1 * binomialSeries u (-1)) *
            ∑ a ∈ Finset.range (d + 1), q ^ a := by rw [← hfac]; ring
      _ = (1 - q) * ∑ a ∈ Finset.range (d + 1), q ^ a := by rw [binomialSeries_mul_neg, mul_one]
      _ = 1 - q ^ (d + 1) := by simpa [mul_comm] using mul_neg_geom_sum q (d + 1)
  have heq := congr_arg (fun z ↦ cE * binomialSeries (u + v) (-1) * z) hmul
  have hleft : cE * binomialSeries (u + v) (-1) *
      (binomialSeries (u + v) 1 * (binomialSeries u (-1) * ∑ a ∈ Finset.range (d + 1), q ^ a)) =
      ∑ a ∈ Finset.range (d + 1), cE * binomialSeries u (-1) * q ^ a := by
    calc
      cE * binomialSeries (u + v) (-1) *
          (binomialSeries (u + v) 1 *
            (binomialSeries u (-1) * ∑ a ∈ Finset.range (d + 1), q ^ a))
        = cE * (binomialSeries (u + v) 1 * binomialSeries (u + v) (-1)) *
            binomialSeries u (-1) * ∑ a ∈ Finset.range (d + 1), q ^ a := by ring
      _ = ∑ a ∈ Finset.range (d + 1), cE * binomialSeries u (-1) * q ^ a := by
            rw [binomialSeries_mul_neg, mul_one, Finset.mul_sum]
  have hright : cE * binomialSeries (u + v) (-1) * (1 - q ^ (d + 1)) =
      chernQuotientLineSeries cE (u + v) - chernQuotientLineSeries cE (u + v) * q ^ (d + 1) := by
    rw [chernQuotientLineSeries_def]; ring
  rw [hleft, hright] at heq
  have hrem : (chernQuotientLineSeries cE (u + v) * q ^ (d + 1)).coeff d = 0 := by
    have hqpow : chernQuotientLineSeries cE (u + v) * q ^ (d + 1) =
        PowerSeries.X ^ (d + 1) * (chernQuotientLineSeries cE (u + v) *
          (PowerSeries.C (-v) * binomialSeries u (-1)) ^ (d + 1)) := by
      dsimp only [q]; rw [mul_pow]; ring
    rw [hqpow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hcd := congr_arg (PowerSeries.coeff d) heq.symm
  rw [map_sub, hrem, sub_zero] at hcd
  rw [hcd, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have had : a ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hterm : cE * binomialSeries u (-1) * q ^ a =
      PowerSeries.C ((-1 : R) ^ a * v ^ a) *
        (PowerSeries.X ^ a * (cE * binomialSeries u (-(a + 1 : ℤ)))) := by
    dsimp only [q]
    have hnegv : (-v) ^ a = (-1 : R) ^ a * v ^ a := by rw [neg_eq_neg_one_mul, mul_pow]
    have hbin : binomialSeries u (-1) * binomialSeries u (-1) ^ a =
        binomialSeries u (-(a + 1 : ℤ)) := by
      rw [binomialSeries_pow_nat, binomialSeries_mul]; congr 1; omega
    rw [mul_pow, mul_pow, ← map_pow, hnegv]
    calc
      cE * binomialSeries u (-1) *
          (PowerSeries.C ((-1 : R) ^ a * v ^ a) * binomialSeries u (-1) ^ a * PowerSeries.X ^ a)
        = PowerSeries.C ((-1 : R) ^ a * v ^ a) *
            (PowerSeries.X ^ a * (cE * (binomialSeries u (-1) * binomialSeries u (-1) ^ a))) := by
          ring
      _ = PowerSeries.C ((-1 : R) ^ a * v ^ a) *
            (PowerSeries.X ^ a * (cE * binomialSeries u (-(a + 1 : ℤ)))) := by rw [hbin]
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left had]
  ring

end ChernQuotientLineSeries

/-! ### 3. Rank-Two Projective Bundle Segre Pushforward on $\mathcal{O}(-1)$ vs $\mathcal{O}(1)$ -/

section RankTwoProjectiveBundle

open ProjectiveBundle

variable {R : Type*} [CommRing R]

/-- Chern tuple $(x_1 + x_2, x_1 x_2) : \mathrm{Fin}\, 2 \to R$ of a split rank-two vector bundle
$L_1 \oplus L_2$ with line-bundle Chern roots $x_1, x_2 \in R$. -/
def splitRankTwoChern (x₁ x₂ : R) : Fin 2 → R :=
  ![x₁ + x₂, x₁ * x₂]

/-- Definitional unfolding of `splitRankTwoChern`. -/
lemma splitRankTwoChern_def (x₁ x₂ : R) :
    splitRankTwoChern x₁ x₂ = ![x₁ + x₂, x₁ * x₂] := rfl

/-- First Chern class $c_1(L_1 \oplus L_2) = x_1 + x_2$ at index $0$. -/
@[simp, grind =] lemma splitRankTwoChern_zero (x₁ x₂ : R) :
    splitRankTwoChern x₁ x₂ 0 = x₁ + x₂ := rfl

/-- Second Chern class $c_2(L_1 \oplus L_2) = x_1 x_2$ at index $1$. -/
@[simp, grind =] lemma splitRankTwoChern_one (x₁ x₂ : R) :
    splitRankTwoChern x₁ x₂ 1 = x₁ * x₂ := rfl

/-- Total Chern series of `splitRankTwoChern x₁ x₂` factors as $(1 + x_1 X)(1 + x_2 X)$. -/
theorem totalChernSeries_splitRankTwoChern (x₁ x₂ : R) :
    totalChernSeries (splitRankTwoChern x₁ x₂) =
      binomialSeries x₁ 1 * binomialSeries x₂ 1 := by
  rw [totalChernSeries_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, splitRankTwoChern_zero,
    splitRankTwoChern_one, binomialSeries_one, binomialSeries_one, map_add, map_mul]
  ring

/-- Total Segre series of `splitRankTwoChern x₁ x₂` factors as
$(1 + x_1 X)^{-1}(1 + x_2 X)^{-1}$. -/
theorem totalSegreSeries_splitRankTwoChern (x₁ x₂ : R) :
    totalSegreSeries (splitRankTwoChern x₁ x₂) =
      binomialSeries x₁ (-1) * binomialSeries x₂ (-1) := by
  have hinv : totalChernSeries (splitRankTwoChern x₁ x₂) *
      (binomialSeries x₁ (-1) * binomialSeries x₂ (-1)) = 1 := by
    rw [totalChernSeries_splitRankTwoChern]
    calc
      binomialSeries x₁ 1 * binomialSeries x₂ 1 *
          (binomialSeries x₁ (-1) * binomialSeries x₂ (-1))
        = (binomialSeries x₁ 1 * binomialSeries x₁ (-1)) *
            (binomialSeries x₂ 1 * binomialSeries x₂ (-1)) := by ring
      _ = 1 := by rw [binomialSeries_mul_neg, binomialSeries_mul_neg, mul_one]
  calc
    totalSegreSeries (splitRankTwoChern x₁ x₂)
      = totalSegreSeries (splitRankTwoChern x₁ x₂) *
          (totalChernSeries (splitRankTwoChern x₁ x₂) *
            (binomialSeries x₁ (-1) * binomialSeries x₂ (-1))) := by rw [hinv, mul_one]
    _ = (totalSegreSeries (splitRankTwoChern x₁ x₂) *
          totalChernSeries (splitRankTwoChern x₁ x₂)) *
          (binomialSeries x₁ (-1) * binomialSeries x₂ (-1)) := by ring
    _ = binomialSeries x₁ (-1) * binomialSeries x₂ (-1) := by
          rw [totalSegreSeries_mul_totalChernSeries, one_mul]

/-- The $k$-th Segre class of `splitRankTwoChern x₁ x₂` equals the degree-$k$ coefficient of
$(1 + x_1 X)^{-1}(1 + x_2 X)^{-1}$. -/
@[simp, grind =] theorem segreClass_splitRankTwoChern (x₁ x₂ : R) (k : ℕ) :
    segreClass (splitRankTwoChern x₁ x₂) k =
      (binomialSeries x₁ (-1) * binomialSeries x₂ (-1)).coeff k := by
  rw [segreClass_def, totalSegreSeries_splitRankTwoChern]

/-- Tautological subbundle first Chern class
$\zeta_c = c_1(\mathcal{O}_{\mathbb{P}(E)}(-1)) = -c_1(\mathcal{O}_{\mathbb{P}(E)}(1))$ in Fulton's
projective-bundle algebra $\mathrm{AdjoinRoot}(P_{c^\vee})$. -/
noncomputable def tautologicalSubClass {r : ℕ} (c : Fin r → R) :
    AdjoinRoot (grothendieckChernPoly (dualChern c)) :=
  -tautologicalClass (dualChern c)

/-- Definitional unfolding of `tautologicalSubClass`. -/
lemma tautologicalSubClass_def {r : ℕ} (c : Fin r → R) :
    tautologicalSubClass c = -tautologicalClass (dualChern c) := rfl

private lemma relPushforward_of_mul {r : ℕ} [NeZero r] (c : Fin r → R) (x : R)
    (z : AdjoinRoot (grothendieckChernPoly c)) :
    relPushforward c (AdjoinRoot.of (grothendieckChernPoly c) x * z) =
      x * relPushforward c z := by
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Rank-two pushforward vanishing in degree $0$: $\pi_*^\vee(\zeta_c^0) = 0$. -/
@[grind =] theorem relPushforward_tautologicalSubClass_zero (c : Fin 2 → R) :
    relPushforward (dualChern c) (tautologicalSubClass c ^ 0) = 0 := by
  rw [pow_zero, relPushforward_one_fin_two]

/-- Fulton's tautological subbundle pushforward sign law in rank $2$: for $a \ge 1$,
$\pi_*^\vee(\zeta_c^a) = (-1)^a s_{a - 1}(c)$. -/
theorem relPushforward_tautologicalSubClass_pow (c : Fin 2 → R) {a : ℕ} (ha : 1 ≤ a) :
    relPushforward (dualChern c) (tautologicalSubClass c ^ a) =
      (-1 : R) ^ a * segreClass c (a - 1) := by
  rw [tautologicalSubClass_def, neg_eq_neg_one_mul, mul_pow]
  have hneg : (-1 : AdjoinRoot (grothendieckChernPoly (dualChern c))) ^ a =
      AdjoinRoot.of (grothendieckChernPoly (dualChern c)) ((-1 : R) ^ a) := by
    rw [map_pow, map_neg, map_one]
  have hexp : a = 2 - 1 + (a - 1) := by omega
  rw [hneg, relPushforward_of_mul]
  conv_lhs => arg 2; arg 2; arg 2; rw [hexp]
  rw [relPushforward_dualChern_pow_eq_segreClass]

/-- At exponent $a = 1$, pushing forward $\zeta_c$ on a rank-two projective bundle yields $-1$. -/
@[simp, grind =] theorem relPushforward_tautologicalSubClass_one (c : Fin 2 → R) :
    relPushforward (dualChern c) (tautologicalSubClass c) = -1 := by
  simpa using relPushforward_tautologicalSubClass_pow c le_rfl

/-- Sign-cancellation theorem for pushing forward $[X^d]\, c_E (1 + (u + \zeta_c) X)^{-1}$ along a
general rank-two projective bundle: $(-1)^a$ from binomial inversion cancels $(-1)^a$ from
$\pi_*^\vee(\zeta_c^a) = (-1)^a s_{a - 1}(c)$. -/
theorem relPushforward_coeff_chernQuotientLineSeries_tautologicalSubClass_fin_two
    (c : Fin 2 → R) (cE : PowerSeries R) (u : R) (d : ℕ) :
    relPushforward (dualChern c)
      ((chernQuotientLineSeries
        (cE.map (AdjoinRoot.of (grothendieckChernPoly (dualChern c))))
        (AdjoinRoot.of (grothendieckChernPoly (dualChern c)) u +
          tautologicalSubClass c)).coeff d) =
      ∑ a ∈ Finset.Icc 1 d,
        (cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a) * segreClass c (a - 1) := by
  set ι := AdjoinRoot.of (grothendieckChernPoly (dualChern c))
  rw [coeff_chernQuotientLineSeries_add, map_sum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d)]
  have hzero : relPushforward (dualChern c)
      ((-1 : AdjoinRoot (grothendieckChernPoly (dualChern c))) ^ 0 *
        (cE.map ι * binomialSeries (ι u) (-((0 : ℕ) + 1 : ℤ))).coeff (d - 0) *
        tautologicalSubClass c ^ 0) = 0 := by
    rw [pow_zero, one_mul, pow_zero, ← map_binomialSeries, ← map_mul (PowerSeries.map ι),
      PowerSeries.coeff_map, relPushforward_of_mul, relPushforward_one_fin_two, mul_zero]
  have hIco : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := rfl
  rw [hzero, zero_add, hIco]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hmap : (-1 : AdjoinRoot (grothendieckChernPoly (dualChern c))) ^ a *
      (cE.map ι * binomialSeries (ι u) (-(a + 1 : ℤ))).coeff (d - a) =
      ι ((-1 : R) ^ a * (cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a)) := by
    rw [← map_binomialSeries, ← map_mul (PowerSeries.map ι), PowerSeries.coeff_map, map_mul ι,
      map_pow, map_neg, map_one]
  rw [hmap, relPushforward_of_mul, relPushforward_tautologicalSubClass_pow c ha1]
  have hsign : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    ((-1 : R) ^ a * (cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a)) *
        ((-1 : R) ^ a * segreClass c (a - 1))
      = ((-1 : R) ^ a * (-1 : R) ^ a) *
          ((cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a) * segreClass c (a - 1)) := by ring
    _ = (cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a) * segreClass c (a - 1) := by
          rw [hsign, one_mul]

/-- Sign-cancellation theorem for Chern-quotient pushforward along $\mathbb{P}(L_1 \oplus L_2)$:
\[
  \pi_*^\vee\Bigl([X^d]\, c_E\bigl(1 + (u + \zeta) X\bigr)^{-1}\Bigr)
  = \sum_{a = 1}^d [X^{d - a}]\bigl(c_E (1 + u X)^{-(a + 1)}\bigr) \cdot
    [X^{a - 1}]\bigl((1 + x_1 X)^{-1}(1 + x_2 X)^{-1}\bigr).
\] -/
theorem relPushforward_coeff_chernQuotientLineSeries_tautologicalSubClass
    (x₁ x₂ u : R) (cE : PowerSeries R) (d : ℕ) :
    relPushforward (dualChern (splitRankTwoChern x₁ x₂))
      ((chernQuotientLineSeries
        (cE.map (AdjoinRoot.of (grothendieckChernPoly (dualChern (splitRankTwoChern x₁ x₂)))))
        (AdjoinRoot.of (grothendieckChernPoly (dualChern (splitRankTwoChern x₁ x₂))) u +
          tautologicalSubClass (splitRankTwoChern x₁ x₂))).coeff d) =
      ∑ a ∈ Finset.Icc 1 d,
        (cE * binomialSeries u (-(a + 1 : ℤ))).coeff (d - a) *
          (binomialSeries x₁ (-1) * binomialSeries x₂ (-1)).coeff (a - 1) := by
  rw [relPushforward_coeff_chernQuotientLineSeries_tautologicalSubClass_fin_two]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [segreClass_splitRankTwoChern]

/-- `[Nontrivial]` separation witness over $\mathbb{Z}$ at $a = 1$: on $\mathbb{P}(\mathcal{O}
\oplus \mathcal{O})$, pushing forward $\zeta^1 = c_1(\mathcal{O}(-1))$ yields $-1$, whereas pushing
forward $\xi^1 = c_1(\mathcal{O}(1))$ yields $+1$, and $-1 \ne 1$. -/
theorem relPushforward_tautologicalSubClass_splitRankTwoChern_zero :
    relPushforward (dualChern (splitRankTwoChern (0 : ℤ) 0))
      (tautologicalSubClass (splitRankTwoChern (0 : ℤ) 0) ^ 1) = -1 ∧
    relPushforward (dualChern (splitRankTwoChern (0 : ℤ) 0))
      (tautologicalClass (dualChern (splitRankTwoChern (0 : ℤ) 0)) ^ 1) = 1 ∧
    relPushforward (dualChern (splitRankTwoChern (0 : ℤ) 0))
      (tautologicalSubClass (splitRankTwoChern (0 : ℤ) 0) ^ 1) ≠
    relPushforward (dualChern (splitRankTwoChern (0 : ℤ) 0))
      (tautologicalClass (dualChern (splitRankTwoChern (0 : ℤ) 0)) ^ 1) := by
  have hsub : relPushforward (dualChern (splitRankTwoChern (0 : ℤ) 0))
      (tautologicalSubClass (splitRankTwoChern (0 : ℤ) 0) ^ 1) = -1 := by
    rw [pow_one, relPushforward_tautologicalSubClass_one]
  have hhyp : relPushforward (dualChern (splitRankTwoChern (0 : ℤ) 0))
      (tautologicalClass (dualChern (splitRankTwoChern (0 : ℤ) 0)) ^ 1) = 1 := by
    rw [pow_one, relPushforward_tautologicalClass_fin_two]
  refine ⟨hsub, hhyp, ?_⟩
  rw [hsub, hhyp]
  decide

end RankTwoProjectiveBundle

/-! ### 4. Calabi–Yau Threefold Square-Zero Chern-Quotient Expansion -/

section CYThreefoldChernQuotient

variable {R : Type*} [CommRing R]

/-- Formal Chern-quotient series $c(L \otimes T_X) (1 + (\alpha - \psi) X)^{-1} \in
R\llbracket X \rrbracket$ of a rank-$3$ bundle with $c_0 = 1$, $c_1 = 0$, $c_2 = \beta$,
$c_3 = \gamma$, twisted by $\alpha$ and divided by $1 + (\alpha - \psi) X$. -/
noncomputable def cyThreefoldChernQuotient (α ψ β γ : R) : PowerSeries R :=
  chernQuotientLineSeries
    (twistBundleChernSeries 3 (fun | 0 => 1 | 1 => 0 | 2 => β | 3 => γ | _ => 0) α) (α - ψ)

/-- Definitional unfolding of `cyThreefoldChernQuotient`. -/
lemma cyThreefoldChernQuotient_def (α ψ β γ : R) :
    cyThreefoldChernQuotient α ψ β γ =
      chernQuotientLineSeries
        (twistBundleChernSeries 3 (fun | 0 => 1 | 1 => 0 | 2 => β | 3 => γ | _ => 0) α)
        (α - ψ) := rfl

/-- Constant coefficient of `cyThreefoldChernQuotient` equals $1$. -/
@[simp, grind =] theorem constantCoeff_cyThreefoldChernQuotient (α ψ β γ : R) :
    PowerSeries.constantCoeff (cyThreefoldChernQuotient α ψ β γ) = 1 := by
  rw [cyThreefoldChernQuotient_def, constantCoeff_chernQuotientLineSeries,
    constantCoeff_twistBundleChernSeries]
  rfl

/-- Degree-$0$ coefficient of `cyThreefoldChernQuotient` equals $1$. -/
@[simp, grind =] theorem coeff_cyThreefoldChernQuotient_zero (α ψ β γ : R) :
    (cyThreefoldChernQuotient α ψ β γ).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_cyThreefoldChernQuotient]

/-- Degree-$1$ coefficient of `cyThreefoldChernQuotient` equals $2 \alpha + \psi$. -/
@[simp, grind =] theorem coeff_cyThreefoldChernQuotient_one (α ψ β γ : R) :
    (cyThreefoldChernQuotient α ψ β γ).coeff 1 = 2 * α + ψ := by
  rw [cyThreefoldChernQuotient_def, coeff_succ_chernQuotientLineSeries,
    coeff_chernQuotientLineSeries_zero, coeff_twistBundleChernSeries_zero,
    coeff_twistBundleChernSeries_of_le (by decide : 1 ≤ 3)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

/-- Quadratically truncated counterpart
$(1 + 3 \alpha X + \beta X^2)(1 + (\alpha - \psi) X)^{-1} \in R\llbracket X \rrbracket$, omitting
the cubic term $(\alpha \beta + \gamma) X^3$ of $c(L \otimes T_X)$. -/
noncomputable def truncatedCYChernQuotient (α ψ β : R) : PowerSeries R :=
  chernQuotientLineSeries
    (1 + PowerSeries.C (3 * α) * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2) (α - ψ)

/-- Definitional unfolding of `truncatedCYChernQuotient`. -/
lemma truncatedCYChernQuotient_def (α ψ β : R) :
    truncatedCYChernQuotient α ψ β =
      chernQuotientLineSeries
        (1 + PowerSeries.C (3 * α) * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2)
        (α - ψ) := rfl

/-- When $\alpha^2 = 0$, `cyThreefoldChernQuotient α ψ β γ` decomposes into
`truncatedCYChernQuotient α ψ β` plus
$(\alpha \beta + \gamma) X^3 (1 + (\alpha - \psi) X)^{-1}$. -/
theorem cyThreefoldChernQuotient_eq_truncatedCYChernQuotient_add {α : R} (hα : α ^ 2 = 0)
    (ψ β γ : R) :
    cyThreefoldChernQuotient α ψ β γ =
      truncatedCYChernQuotient α ψ β +
        chernQuotientLineSeries (PowerSeries.C (α * β + γ) * PowerSeries.X ^ 3) (α - ψ) := by
  rw [cyThreefoldChernQuotient_def,
    twistBundleChernSeries_three_of_sq_eq_zero (β := β) (γ := γ) rfl rfl rfl rfl hα,
    chernQuotientLineSeries_add_left, ← truncatedCYChernQuotient_def]

/-- Under $\alpha^2 = 0$, the degree-$2$ coefficient of `cyThreefoldChernQuotient α ψ β γ` is
$\alpha \psi + \psi^2 + \beta$. -/
theorem coeff_cyThreefoldChernQuotient_two {α : R} (hα : α ^ 2 = 0) (ψ β γ : R) :
    (cyThreefoldChernQuotient α ψ β γ).coeff 2 = α * ψ + ψ ^ 2 + β := by
  have h1 := coeff_cyThreefoldChernQuotient_one α ψ β γ
  rw [cyThreefoldChernQuotient_def] at h1 ⊢
  rw [coeff_succ_chernQuotientLineSeries, h1,
    coeff_twistBundleChernSeries_of_sq_eq_zero (by decide) (by decide) _ hα]
  calc
    (β + ((3 + 1 - 2 : ℕ) : R) * 0 * α) - (α - ψ) * (2 * α + ψ)
      = -2 * α ^ 2 + α * ψ + ψ ^ 2 + β := by ring
    _ = α * ψ + ψ ^ 2 + β := by rw [hα]; ring

/-- Under $\alpha^2 = 0$, the degree-$3$ coefficient of `cyThreefoldChernQuotient α ψ β γ` is
$\psi^3 + \beta \psi + \gamma$, with the linear $\alpha$-term cancelling identically. -/
theorem coeff_cyThreefoldChernQuotient_three {α : R} (hα : α ^ 2 = 0) (ψ β γ : R) :
    (cyThreefoldChernQuotient α ψ β γ).coeff 3 = ψ ^ 3 + β * ψ + γ := by
  have h2 := coeff_cyThreefoldChernQuotient_two hα ψ β γ
  rw [cyThreefoldChernQuotient_def] at h2 ⊢
  rw [coeff_succ_chernQuotientLineSeries, h2,
    coeff_twistBundleChernSeries_of_sq_eq_zero (by decide) le_rfl _ hα]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_one]
  calc
    (γ + 1 * β * α) - (α - ψ) * (α * ψ + ψ ^ 2 + β)
      = -(α ^ 2 * ψ) + ψ ^ 3 + β * ψ + γ := by ring
    _ = ψ ^ 3 + β * ψ + γ := by rw [hα]; ring

/-- Under $\alpha^2 = 0$, the degree-$4$ coefficient of `cyThreefoldChernQuotient α ψ β γ` is
$(\psi - \alpha)(\psi^3 + \beta \psi + \gamma)$. -/
theorem coeff_cyThreefoldChernQuotient_four {α : R} (hα : α ^ 2 = 0) (ψ β γ : R) :
    (cyThreefoldChernQuotient α ψ β γ).coeff 4 = (ψ - α) * (ψ ^ 3 + β * ψ + γ) := by
  have h3 := coeff_cyThreefoldChernQuotient_three hα ψ β γ
  rw [cyThreefoldChernQuotient_def] at h3 ⊢
  rw [coeff_succ_chernQuotientLineSeries, h3,
    coeff_twistBundleChernSeries_of_gt (by decide : 3 < 4)]
  ring

private lemma coeff_mul_four (f g : PowerSeries R) :
    (f * g).coeff 4 =
      f.coeff 0 * g.coeff 4 + f.coeff 1 * g.coeff 3 + f.coeff 2 * g.coeff 2 +
        f.coeff 3 * g.coeff 1 + f.coeff 4 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.reduceSub]

/-- Exact degree-$4$ product expansion for two square-zero Calabi–Yau threefold Chern quotients
($\alpha_1^2 = 0$, $\alpha_2^2 = 0$): the $\alpha_1 \alpha_2$ term equals
$\alpha_1 \alpha_2 (\psi_1 \psi_2)$ with zero $\beta_1, \beta_2, \gamma_1, \gamma_2$ contributions.
-/
theorem coeff_mul_cyThreefoldChernQuotient_four {α₁ α₂ : R} (hα₁ : α₁ ^ 2 = 0)
    (hα₂ : α₂ ^ 2 = 0) (ψ₁ β₁ γ₁ ψ₂ β₂ γ₂ : R) :
    (cyThreefoldChernQuotient α₁ ψ₁ β₁ γ₁ *
        cyThreefoldChernQuotient α₂ ψ₂ β₂ γ₂).coeff 4 =
      α₁ * α₂ * (ψ₁ * ψ₂) +
      α₁ * (2 * (ψ₂ ^ 3 + β₂ * ψ₂ + γ₂) + ψ₁ * (ψ₂ ^ 2 + β₂) -
        (ψ₁ ^ 3 + β₁ * ψ₁ + γ₁)) +
      α₂ * (2 * (ψ₁ ^ 3 + β₁ * ψ₁ + γ₁) + ψ₂ * (ψ₁ ^ 2 + β₁) -
        (ψ₂ ^ 3 + β₂ * ψ₂ + γ₂)) +
      ((ψ₁ + ψ₂) * (ψ₁ ^ 3 + β₁ * ψ₁ + γ₁ + ψ₂ ^ 3 + β₂ * ψ₂ + γ₂) +
        (ψ₁ ^ 2 + β₁) * (ψ₂ ^ 2 + β₂)) := by
  rw [coeff_mul_four,
    coeff_cyThreefoldChernQuotient_zero, coeff_cyThreefoldChernQuotient_zero,
    coeff_cyThreefoldChernQuotient_one, coeff_cyThreefoldChernQuotient_one,
    coeff_cyThreefoldChernQuotient_two hα₁, coeff_cyThreefoldChernQuotient_two hα₂,
    coeff_cyThreefoldChernQuotient_three hα₁, coeff_cyThreefoldChernQuotient_three hα₂,
    coeff_cyThreefoldChernQuotient_four hα₁, coeff_cyThreefoldChernQuotient_four hα₂]
  ring

/-- Cross-difference isolation of the $\alpha_1 \alpha_2$ term in degree $4$ for
`cyThreefoldChernQuotient`: subtracting the $\alpha_1 = 0$ and $\alpha_2 = 0$ specializations
leaves $\alpha_1 \alpha_2 (\psi_1 \psi_2)$. -/
theorem crossDiff_coeff_mul_cyThreefoldChernQuotient_four {α₁ α₂ : R} (hα₁ : α₁ ^ 2 = 0)
    (hα₂ : α₂ ^ 2 = 0) (ψ₁ β₁ γ₁ ψ₂ β₂ γ₂ : R) :
    (cyThreefoldChernQuotient α₁ ψ₁ β₁ γ₁ *
          cyThreefoldChernQuotient α₂ ψ₂ β₂ γ₂).coeff 4 -
      (cyThreefoldChernQuotient α₁ ψ₁ β₁ γ₁ *
          cyThreefoldChernQuotient 0 ψ₂ β₂ γ₂).coeff 4 -
      (cyThreefoldChernQuotient 0 ψ₁ β₁ γ₁ *
          cyThreefoldChernQuotient α₂ ψ₂ β₂ γ₂).coeff 4 +
      (cyThreefoldChernQuotient 0 ψ₁ β₁ γ₁ *
          cyThreefoldChernQuotient 0 ψ₂ β₂ γ₂).coeff 4 =
      α₁ * α₂ * (ψ₁ * ψ₂) := by
  have h0 : (0 : R) ^ 2 = 0 := by ring
  rw [coeff_mul_cyThreefoldChernQuotient_four hα₁ hα₂,
    coeff_mul_cyThreefoldChernQuotient_four hα₁ h0,
    coeff_mul_cyThreefoldChernQuotient_four h0 hα₂,
    coeff_mul_cyThreefoldChernQuotient_four h0 h0]
  ring

/-- Degree-$0$ coefficient of `truncatedCYChernQuotient` equals $1$. -/
@[simp, grind =] theorem coeff_truncatedCYChernQuotient_zero (α ψ β : R) :
    (truncatedCYChernQuotient α ψ β).coeff 0 = 1 := by
  rw [truncatedCYChernQuotient_def, coeff_chernQuotientLineSeries_zero]
  simp

/-- Degree-$1$ coefficient of `truncatedCYChernQuotient` equals $2 \alpha + \psi$. -/
@[simp, grind =] theorem coeff_truncatedCYChernQuotient_one (α ψ β : R) :
    (truncatedCYChernQuotient α ψ β).coeff 1 = 2 * α + ψ := by
  rw [truncatedCYChernQuotient_def, coeff_succ_chernQuotientLineSeries,
    ← truncatedCYChernQuotient_def, coeff_truncatedCYChernQuotient_zero]
  simp only [map_add, PowerSeries.coeff_one, coeff_C_mul_X_eq, coeff_C_mul_X_pow_eq]
  norm_num
  ring

/-- Under $\alpha^2 = 0$, the degree-$2$ coefficient of `truncatedCYChernQuotient α ψ β` agrees
with $\alpha \psi + \psi^2 + \beta$. -/
theorem coeff_truncatedCYChernQuotient_two {α : R} (hα : α ^ 2 = 0) (ψ β : R) :
    (truncatedCYChernQuotient α ψ β).coeff 2 = α * ψ + ψ ^ 2 + β := by
  have h1 := coeff_truncatedCYChernQuotient_one α ψ β
  rw [truncatedCYChernQuotient_def, coeff_succ_chernQuotientLineSeries,
    ← truncatedCYChernQuotient_def, h1]
  simp only [map_add, PowerSeries.coeff_one, coeff_C_mul_X_eq, coeff_C_mul_X_pow_eq]
  norm_num
  calc
    β - (α - ψ) * (2 * α + ψ) = -2 * α ^ 2 + α * ψ + ψ ^ 2 + β := by ring
    _ = α * ψ + ψ ^ 2 + β := by rw [hα]; ring

/-- Under $\alpha^2 = 0$, the degree-$3$ coefficient of `truncatedCYChernQuotient α ψ β` equals
$\psi^3 + \beta \psi - \alpha \beta$, retaining a nonzero $-\alpha \beta$ term. -/
theorem coeff_truncatedCYChernQuotient_three {α : R} (hα : α ^ 2 = 0) (ψ β : R) :
    (truncatedCYChernQuotient α ψ β).coeff 3 = ψ ^ 3 + β * ψ - α * β := by
  have h2 := coeff_truncatedCYChernQuotient_two hα ψ β
  rw [truncatedCYChernQuotient_def, coeff_succ_chernQuotientLineSeries,
    ← truncatedCYChernQuotient_def, h2]
  simp only [map_add, PowerSeries.coeff_one, coeff_C_mul_X_eq, coeff_C_mul_X_pow_eq]
  norm_num
  calc
    -((α - ψ) * (α * ψ + ψ ^ 2 + β)) = -(α ^ 2 * ψ) + ψ ^ 3 + β * ψ - α * β := by ring
    _ = ψ ^ 3 + β * ψ - α * β := by rw [hα]; ring

/-- Under $\alpha^2 = 0$, the degree-$4$ coefficient of `truncatedCYChernQuotient α ψ β` equals
$\psi(\psi^3 + \beta \psi) - \alpha(\psi^3 + 2 \beta \psi)$. -/
theorem coeff_truncatedCYChernQuotient_four {α : R} (hα : α ^ 2 = 0) (ψ β : R) :
    (truncatedCYChernQuotient α ψ β).coeff 4 =
      ψ * (ψ ^ 3 + β * ψ) - α * (ψ ^ 3 + 2 * β * ψ) := by
  have h3 := coeff_truncatedCYChernQuotient_three hα ψ β
  rw [truncatedCYChernQuotient_def, coeff_succ_chernQuotientLineSeries,
    ← truncatedCYChernQuotient_def, h3]
  simp only [map_add, PowerSeries.coeff_one, coeff_C_mul_X_eq, coeff_C_mul_X_pow_eq]
  norm_num
  calc
    -((α - ψ) * (ψ ^ 3 + β * ψ - α * β))
      = α ^ 2 * β + ψ * (ψ ^ 3 + β * ψ) - α * (ψ ^ 3 + 2 * β * ψ) := by ring
    _ = ψ * (ψ ^ 3 + β * ψ) - α * (ψ ^ 3 + 2 * β * ψ) := by rw [hα]; ring

/-- Exact degree-$4$ product expansion for `truncatedCYChernQuotient` under $\alpha_1^2 = 0$ and
$\alpha_2^2 = 0$: omitting the cubic Chern term shifts the $\alpha_1 \alpha_2$ coefficient to
$\alpha_1 \alpha_2 (\psi_1 \psi_2 - 2 \beta_1 - 2 \beta_2)$. -/
theorem coeff_mul_truncatedCYChernQuotient_four {α₁ α₂ : R} (hα₁ : α₁ ^ 2 = 0)
    (hα₂ : α₂ ^ 2 = 0) (ψ₁ β₁ ψ₂ β₂ : R) :
    (truncatedCYChernQuotient α₁ ψ₁ β₁ *
        truncatedCYChernQuotient α₂ ψ₂ β₂).coeff 4 =
      α₁ * α₂ * (ψ₁ * ψ₂ - 2 * β₁ - 2 * β₂) +
      α₁ * (2 * (ψ₂ ^ 3 + β₂ * ψ₂) + ψ₁ * (ψ₂ ^ 2 + β₂) -
        (ψ₁ ^ 3 + 2 * β₁ * ψ₁) - β₁ * ψ₂) +
      α₂ * (2 * (ψ₁ ^ 3 + β₁ * ψ₁) + ψ₂ * (ψ₁ ^ 2 + β₁) -
        (ψ₂ ^ 3 + 2 * β₂ * ψ₂) - β₂ * ψ₁) +
      ((ψ₁ + ψ₂) * (ψ₁ ^ 3 + β₁ * ψ₁ + ψ₂ ^ 3 + β₂ * ψ₂) +
        (ψ₁ ^ 2 + β₁) * (ψ₂ ^ 2 + β₂)) := by
  rw [coeff_mul_four,
    coeff_truncatedCYChernQuotient_zero, coeff_truncatedCYChernQuotient_zero,
    coeff_truncatedCYChernQuotient_one, coeff_truncatedCYChernQuotient_one,
    coeff_truncatedCYChernQuotient_two hα₁, coeff_truncatedCYChernQuotient_two hα₂,
    coeff_truncatedCYChernQuotient_three hα₁, coeff_truncatedCYChernQuotient_three hα₂,
    coeff_truncatedCYChernQuotient_four hα₁, coeff_truncatedCYChernQuotient_four hα₂]
  ring

/-- Cross-difference isolation of the $\alpha_1 \alpha_2$ term in degree $4$ for
`truncatedCYChernQuotient`: subtracting the $\alpha_1 = 0$ and $\alpha_2 = 0$ specializations
yields $\alpha_1 \alpha_2 (\psi_1 \psi_2 - 2 \beta_1 - 2 \beta_2)$. -/
theorem crossDiff_coeff_mul_truncatedCYChernQuotient_four {α₁ α₂ : R} (hα₁ : α₁ ^ 2 = 0)
    (hα₂ : α₂ ^ 2 = 0) (ψ₁ β₁ ψ₂ β₂ : R) :
    (truncatedCYChernQuotient α₁ ψ₁ β₁ *
          truncatedCYChernQuotient α₂ ψ₂ β₂).coeff 4 -
      (truncatedCYChernQuotient α₁ ψ₁ β₁ *
          truncatedCYChernQuotient 0 ψ₂ β₂).coeff 4 -
      (truncatedCYChernQuotient 0 ψ₁ β₁ *
          truncatedCYChernQuotient α₂ ψ₂ β₂).coeff 4 +
      (truncatedCYChernQuotient 0 ψ₁ β₁ *
          truncatedCYChernQuotient 0 ψ₂ β₂).coeff 4 =
      α₁ * α₂ * (ψ₁ * ψ₂ - 2 * β₁ - 2 * β₂) := by
  have h0 : (0 : R) ^ 2 = 0 := by ring
  rw [coeff_mul_truncatedCYChernQuotient_four hα₁ hα₂,
    coeff_mul_truncatedCYChernQuotient_four hα₁ h0,
    coeff_mul_truncatedCYChernQuotient_four h0 hα₂,
    coeff_mul_truncatedCYChernQuotient_four h0 h0]
  ring

/-- Exact discrepancy at $\gamma_1 = \gamma_2 = 0$ between the full rank-$3$ Calabi–Yau product
and the quadratically truncated product in degree $4$. -/
theorem coeff_mul_cyThreefoldChernQuotient_sub_truncated_four {α₁ α₂ : R}
    (hα₁ : α₁ ^ 2 = 0) (hα₂ : α₂ ^ 2 = 0) (ψ₁ β₁ ψ₂ β₂ : R) :
    (cyThreefoldChernQuotient α₁ ψ₁ β₁ 0 *
          cyThreefoldChernQuotient α₂ ψ₂ β₂ 0).coeff 4 -
      (truncatedCYChernQuotient α₁ ψ₁ β₁ *
          truncatedCYChernQuotient α₂ ψ₂ β₂).coeff 4 =
      2 * α₁ * α₂ * (β₁ + β₂) + (α₁ * β₁ + α₂ * β₂) * (ψ₁ + ψ₂) := by
  rw [coeff_mul_cyThreefoldChernQuotient_four hα₁ hα₂,
    coeff_mul_truncatedCYChernQuotient_four hα₁ hα₂]
  ring

/-- Active `[Nontrivial]` square-zero witness over `DualNumber (DualNumber ℤ)`: there exist
square-zero elements $\alpha_1, \alpha_2$ with $\alpha_1 \alpha_2 \ne 0$ for which the degree-$4$
product of `cyThreefoldChernQuotient` vanishes at $(\psi_1, \beta_1, \gamma_1) = (0, 1, 0)$,
$(\psi_2, \beta_2, \gamma_2) = (0, 0, 0)$, whereas `truncatedCYChernQuotient` evaluates to
$-2 \alpha_1 \alpha_2 \ne 0$. -/
theorem exists_sq_eq_zero_cyThreefold_ne_truncated_witness :
    ∃ α₁ α₂ : DualNumber (DualNumber ℤ),
      α₁ ^ 2 = 0 ∧ α₂ ^ 2 = 0 ∧ α₁ * α₂ ≠ 0 ∧
      (cyThreefoldChernQuotient α₁ 0 1 0 * cyThreefoldChernQuotient α₂ 0 0 0).coeff 4 = 0 ∧
      (truncatedCYChernQuotient α₁ 0 1 * truncatedCYChernQuotient α₂ 0 0).coeff 4 ≠ 0 := by
  let α₁ : DualNumber (DualNumber ℤ) := TrivSqZeroExt.inl DualNumber.eps
  let α₂ : DualNumber (DualNumber ℤ) := DualNumber.eps
  have hα₁ : α₁ ^ 2 = 0 := by
    rw [sq, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
  have hα₂ : α₂ ^ 2 = 0 := DualNumber.eps_pow_two
  have hprod_snd : ((α₁ * α₂).snd).snd = 1 := rfl
  have hprod_ne : α₁ * α₂ ≠ 0 := fun h ↦ by
    rw [h] at hprod_snd
    exact one_ne_zero hprod_snd.symm
  have hcy :
      (cyThreefoldChernQuotient α₁ 0 1 0 *
        cyThreefoldChernQuotient α₂ 0 0 0).coeff 4 = 0 := by
    rw [coeff_mul_cyThreefoldChernQuotient_four hα₁ hα₂]
    ring
  have htr :
      (truncatedCYChernQuotient α₁ 0 1 * truncatedCYChernQuotient α₂ 0 0).coeff 4 ≠ 0 := by
    rw [coeff_mul_truncatedCYChernQuotient_four hα₁ hα₂]
    have hval : α₁ * α₂ * (0 * 0 - 2 * 1 - 2 * 0) +
        α₁ * (2 * (0 ^ 3 + 0 * 0) + 0 * (0 ^ 2 + 0) - (0 ^ 3 + 2 * 1 * 0) - 1 * 0) +
        α₂ * (2 * (0 ^ 3 + 1 * 0) + 0 * (0 ^ 2 + 1) - (0 ^ 3 + 2 * 0 * 0) - 0 * 0) +
        ((0 + 0) * (0 ^ 3 + 1 * 0 + 0 ^ 3 + 0 * 0) + (0 ^ 2 + 1) * (0 ^ 2 + 0)) =
        (-2 : DualNumber (DualNumber ℤ)) * (α₁ * α₂) := by ring
    rw [hval]
    intro hzero
    have hsnd : ((((-2 : DualNumber (DualNumber ℤ)) * (α₁ * α₂)).snd).snd) = 0 := by
      rw [hzero]; rfl
    have hcalc : ((((-2 : DualNumber (DualNumber ℤ)) * (α₁ * α₂)).snd).snd) = -2 := rfl
    omega
  exact ⟨α₁, α₂, hα₁, hα₂, hprod_ne, hcy, htr⟩

end CYThreefoldChernQuotient

end AlgebraicGeometry
