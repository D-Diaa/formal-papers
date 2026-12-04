module

public import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Even-Odd Square-Difference Series, Off-Diagonal Fubini, and Partial Fractions

This module establishes absolute Fubini summation-interchange theorems on product and sigma index
types, off-diagonal sector criteria for absolute summability on $\mathbb{N} \times \mathbb{N}$,
Cauchy product formulas for norm-summable and absolutely summable real families (specializing to
products of odd zeta values $\lambda(a)\lambda(b)$), rational partial-fraction and
divided-difference identities over arbitrary fields, and exact evaluations for first-order,
squared, and even-power-weighted inner even-minus-odd square-difference series, following.

## Main declarations

- `Harmonic.summable_abs_sigma_iff_prod`, `Harmonic.summable_right_of_prod_summable_abs`,
  `Harmonic.summable_left_of_prod_summable_abs`, `Harmonic.summable_tsum_snd_of_prod_summable_abs`,
  `Harmonic.summable_tsum_fst_of_prod_summable_abs`, `Harmonic.tsum_comm_of_prod_summable_abs`,
  `Harmonic.tsum_comm_of_summable_abs`: absolute summability slice projections and Fubini
  interchange over product and sigma types.
- `Harmonic.summable_abs_prod_of_diag_and_offDiag`, `Harmonic.summable_abs_prod_of_offDiag_zero`,
  `Harmonic.tsum_comm_of_offDiag_summable_abs`, `Harmonic.hasSum_prod_of_summable_abs`,
  `Harmonic.hasSum_prod_oddZeta`, `Harmonic.tsum_prod_oddZeta`: off-diagonal sector criteria on
  $\mathbb{N} \times \mathbb{N}$ and Cauchy products for absolutely summable series and odd zeta
  values $\lambda(a)\lambda(b)$.
- `Harmonic.one_div_pow_sub_sq_sub_one_div_pow_mul_sub_sq`, `Harmonic.one_div_pow_mul_sub_eq`,
  `Harmonic.one_div_pow_mul_sub_sq_eq`, `Harmonic.div_pow_sub_div_pow_div_sub`: rational
  partial-fraction and divided-difference identities over arbitrary fields.
- `Harmonic.even_sq_sub_odd_sq_ne_zero`,
  `Harmonic.summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq`,
  `Harmonic.hasSum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq`,
  `Harmonic.tsum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq`,
  `Harmonic.hasSum_one_div_even_sq_sub_odd_sq`,
  `Harmonic.tsum_one_div_even_sq_sub_odd_sq`,
  `Harmonic.hasSum_one_div_even_sq_sub_odd_sq_sq`,
  `Harmonic.tsum_one_div_even_sq_sub_odd_sq_sq`,
  `Harmonic.hasSum_one_div_even_pow_mul_even_sq_sub_odd_sq`,
  `Harmonic.tsum_one_div_even_pow_mul_even_sq_sub_odd_sq`: absolute summability and exact sums for
  first-order, squared, and even-power-weighted inner even-odd square-difference series.
-/

@[expose] public section

namespace Harmonic

/-! ### Absolute Fubini Interchange, Off-Diagonal Sector Splitting, and Cauchy Products -/

section AbsoluteFubiniInterchange

/-- Equivalence of absolute summability of $f : \alpha \to \beta \to \mathbb{R}$ over
$\Sigma\,(\_ : \alpha), \beta$ and over $\alpha \times \beta$. -/
theorem summable_abs_sigma_iff_prod {α β : Type*} {f : α → β → ℝ} :
    Summable (fun z : Σ _ : α, β ↦ |f z.1 z.2|) ↔ Summable (fun p : α × β ↦ |f p.1 p.2|) :=
  ⟨fun h ↦ (Equiv.sigmaEquivProd α β).symm.summable_iff.mpr h,
    fun h ↦ (Equiv.sigmaEquivProd α β).summable_iff.mpr h⟩

/-- Row summability $b \mapsto f(a, b)$ for $f : \alpha \to \beta \to \mathbb{R}$ absolutely
summable over $\alpha \times \beta$. -/
theorem summable_right_of_prod_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun p : α × β ↦ |f p.1 p.2|)) (a : α) :
    Summable (f a) :=
  h_abs.of_abs.comp_injective (Prod.mk_right_injective a)

/-- Column summability $a \mapsto f(a, b)$ for $f : \alpha \to \beta \to \mathbb{R}$ absolutely
summable over $\alpha \times \beta$. -/
theorem summable_left_of_prod_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun p : α × β ↦ |f p.1 p.2|)) (b : β) :
    Summable (fun a : α ↦ f a b) :=
  h_abs.of_abs.comp_injective (Prod.mk_left_injective b)

/-- Summability of $a \mapsto \sum_{b \in \beta} f(a, b)$ when $f$ is absolutely summable over
$\alpha \times \beta$. -/
theorem summable_tsum_snd_of_prod_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun p : α × β ↦ |f p.1 p.2|)) :
    Summable (fun a : α ↦ ∑' b : β, f a b) :=
  (h_abs.of_abs.hasSum.prod_fiberwise fun a ↦
    (summable_right_of_prod_summable_abs h_abs a).hasSum).summable

/-- Summability of $b \mapsto \sum_{a \in \alpha} f(a, b)$ when $f$ is absolutely summable over
$\alpha \times \beta$. -/
theorem summable_tsum_fst_of_prod_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun p : α × β ↦ |f p.1 p.2|)) :
    Summable (fun b : β ↦ ∑' a : α, f a b) :=
  summable_tsum_snd_of_prod_summable_abs h_abs.prod_symm

/-- Fubini's theorem for $f : \alpha \to \beta \to \mathbb{R}$ absolutely summable over
$\alpha \times \beta$. -/
theorem tsum_comm_of_prod_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun p : α × β ↦ |f p.1 p.2|)) :
    (∑' a : α, ∑' b : β, f a b) = ∑' b : β, ∑' a : α, f a b :=
  (Summable.tsum_comm' h_abs.of_abs
    (summable_right_of_prod_summable_abs h_abs)
    (summable_left_of_prod_summable_abs h_abs)).symm

/-- Row summability $b \mapsto f(a, b)$ for $f : \alpha \to \beta \to \mathbb{R}$ absolutely
summable over $\Sigma\,(\_ : \alpha), \beta$. -/
theorem summable_right_of_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun z : Σ _ : α, β ↦ |f z.1 z.2|)) (a : α) :
    Summable (f a) :=
  summable_right_of_prod_summable_abs (summable_abs_sigma_iff_prod.mp h_abs) a

/-- Column summability $a \mapsto f(a, b)$ for $f : \alpha \to \beta \to \mathbb{R}$ absolutely
summable over $\Sigma\,(\_ : \alpha), \beta$. -/
theorem summable_left_of_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun z : Σ _ : α, β ↦ |f z.1 z.2|)) (b : β) :
    Summable (fun a : α ↦ f a b) :=
  summable_left_of_prod_summable_abs (summable_abs_sigma_iff_prod.mp h_abs) b

/-- Summability of $a \mapsto \sum_{b \in \beta} f(a, b)$ when $f$ is absolutely summable over
$\Sigma\,(\_ : \alpha), \beta$. -/
theorem summable_tsum_snd_of_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun z : Σ _ : α, β ↦ |f z.1 z.2|)) :
    Summable (fun a : α ↦ ∑' b : β, f a b) :=
  summable_tsum_snd_of_prod_summable_abs (summable_abs_sigma_iff_prod.mp h_abs)

/-- Summability of $b \mapsto \sum_{a \in \alpha} f(a, b)$ when $f$ is absolutely summable over
$\Sigma\,(\_ : \alpha), \beta$. -/
theorem summable_tsum_fst_of_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun z : Σ _ : α, β ↦ |f z.1 z.2|)) :
    Summable (fun b : β ↦ ∑' a : α, f a b) :=
  summable_tsum_fst_of_prod_summable_abs (summable_abs_sigma_iff_prod.mp h_abs)

/-- Fubini's theorem for $f : \alpha \to \beta \to \mathbb{R}$ absolutely summable over
$\Sigma\,(\_ : \alpha), \beta$. -/
theorem tsum_comm_of_summable_abs {α β : Type*} {f : α → β → ℝ}
    (h_abs : Summable (fun z : Σ _ : α, β ↦ |f z.1 z.2|)) :
    (∑' a : α, ∑' b : β, f a b) = ∑' b : β, ∑' a : α, f a b :=
  tsum_comm_of_prod_summable_abs (summable_abs_sigma_iff_prod.mp h_abs)

end AbsoluteFubiniInterchange

section OffDiagonalSectorFubini

private def natProdTriSplitEquiv : (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))) ≃ (ℕ × ℕ) where
  toFun
    | Sum.inl k => (k, k)
    | Sum.inr (Sum.inl p) => (p.1 + p.2 + 1, p.1)
    | Sum.inr (Sum.inr p) => (p.1, p.1 + p.2 + 1)
  invFun z :=
    if z.2 = z.1 then Sum.inl z.1
    else if z.2 < z.1 then Sum.inr (Sum.inl (z.2, z.1 - z.2 - 1))
    else Sum.inr (Sum.inr (z.1, z.2 - z.1 - 1))
  left_inv
    | Sum.inl k => by simp
    | Sum.inr (Sum.inl ⟨i, r⟩) => by
        have hne : i ≠ i + r + 1 := by omega
        have hlt : i < i + r + 1 := by omega
        have hsub : i + r + 1 - i - 1 = r := by omega
        simp [hne, hlt, hsub]
    | Sum.inr (Sum.inr ⟨k, r⟩) => by
        have hne : k + r + 1 ≠ k := by omega
        have hnlt : ¬ (k + r + 1 < k) := by omega
        have hsub : k + r + 1 - k - 1 = r := by omega
        simp [hne, hnlt, hsub]
  right_inv := fun ⟨k, i⟩ ↦ by
    by_cases h1 : i = k
    · subst h1; simp
    · by_cases h2 : i < k
      · simp only [h1, ↓reduceIte, h2]
        exact Prod.ext (by omega) rfl
      · simp only [h1, ↓reduceIte, h2]
        exact Prod.ext rfl (by omega)

/-- Trichotomy sector criterion for absolute summability on $\mathbb{N} \times \mathbb{N}$ from
summability of the diagonal and both strict off-diagonal sectors. -/
theorem summable_abs_prod_of_diag_and_offDiag {f : ℕ → ℕ → ℝ}
    (h_diag : Summable (fun k : ℕ ↦ |f k k|))
    (h_lower : Summable (fun p : ℕ × ℕ ↦ |f (p.1 + p.2 + 1) p.1|))
    (h_upper : Summable (fun p : ℕ × ℕ ↦ |f p.1 (p.1 + p.2 + 1)|)) :
    Summable (fun p : ℕ × ℕ ↦ |f p.1 p.2|) := by
  let g : ℕ × ℕ → ℝ := fun p ↦ |f p.1 p.2|
  rw [← natProdTriSplitEquiv.summable_iff]
  exact Summable.sum (f := g ∘ natProdTriSplitEquiv) h_diag
    (Summable.sum (f := g ∘ natProdTriSplitEquiv ∘ Sum.inr) h_lower h_upper)

/-- Off-diagonal sector criterion for absolute summability on $\mathbb{N} \times \mathbb{N}$ when
$f(k, k) = 0$ for all $k \in \mathbb{N}$. -/
theorem summable_abs_prod_of_offDiag_zero {f : ℕ → ℕ → ℝ} (h_diag : ∀ k : ℕ, f k k = 0)
    (h_lower : Summable (fun p : ℕ × ℕ ↦ |f (p.1 + p.2 + 1) p.1|))
    (h_upper : Summable (fun p : ℕ × ℕ ↦ |f p.1 (p.1 + p.2 + 1)|)) :
    Summable (fun p : ℕ × ℕ ↦ |f p.1 p.2|) :=
  summable_abs_prod_of_diag_and_offDiag
    (summable_zero.congr fun k ↦ by rw [h_diag k, abs_zero]) h_lower h_upper

/-- Off-diagonal Fubini interchange on $\mathbb{N} \times \mathbb{N}$ when $f(k, k) = 0$ for all
$k \in \mathbb{N}$ and both strict off-diagonal sectors are absolutely summable. -/
theorem tsum_comm_of_offDiag_summable_abs {f : ℕ → ℕ → ℝ} (h_diag : ∀ k : ℕ, f k k = 0)
    (h_lower : Summable (fun p : ℕ × ℕ ↦ |f (p.1 + p.2 + 1) p.1|))
    (h_upper : Summable (fun p : ℕ × ℕ ↦ |f p.1 (p.1 + p.2 + 1)|)) :
    (∑' k : ℕ, ∑' i : ℕ, f k i) = ∑' i : ℕ, ∑' k : ℕ, f k i :=
  tsum_comm_of_prod_summable_abs (summable_abs_prod_of_offDiag_zero h_diag h_lower h_upper)

/-- Cauchy product `HasSum` on $\alpha \times \beta$ for two norm-summable real families. -/
theorem hasSum_prod_of_summable_norm {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable (fun i ↦ ‖f i‖)) (hgn : Summable (fun j ↦ ‖g j‖)) :
    HasSum (fun ij : α × β ↦ f ij.1 * g ij.2) (a * b) := by
  have hpn : Summable (fun ij : α × β ↦ ‖f ij.1‖ * ‖g ij.2‖) :=
    Summable.mul_of_nonneg hfn hgn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hp : Summable (fun ij : α × β ↦ f ij.1 * g ij.2) :=
    Summable.of_norm (hpn.congr fun ij ↦ (norm_mul (f ij.1) (g ij.2)).symm)
  rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_of_summable_norm hfn hgn]
  exact hp.hasSum

/-- Cauchy product `HasSum` on $\alpha \times \beta$ for two absolutely summable real families. -/
theorem hasSum_prod_of_summable_abs {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfa : Summable (fun i ↦ |f i|)) (hga : Summable (fun j ↦ |g j|)) :
    HasSum (fun ij : α × β ↦ f ij.1 * g ij.2) (a * b) :=
  hasSum_prod_of_summable_norm hf hg
    (hfa.congr fun i ↦ (Real.norm_eq_abs (f i)).symm)
    (hga.congr fun j ↦ (Real.norm_eq_abs (g j)).symm)

/-- Product odd-zeta series on $\mathbb{N} \times \mathbb{N}$: for $a \ge 2$ and $b \ge 2$,
$\sum_{(i, j) \in \mathbb{N} \times \mathbb{N}} \frac{1}{(2i + 1)^a (2j + 1)^b}$ has sum
$\lambda(a)\lambda(b)$. -/
theorem hasSum_prod_oddZeta {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    HasSum (fun ij : ℕ × ℕ ↦ 1 / ((2 * (ij.1 : ℝ) + 1) ^ a * (2 * (ij.2 : ℝ) + 1) ^ b))
      (oddZeta a * oddZeta b) := by
  have h1 := hasSum_one_div_two_mul_add_one_pow_oddZeta ha
  have h2 := hasSum_one_div_two_mul_add_one_pow_oddZeta hb
  have ha1 : Summable (fun i : ℕ ↦ |1 / (2 * (i : ℝ) + 1) ^ a|) :=
    h1.summable.congr fun i ↦ (abs_of_pos (by positivity)).symm
  have ha2 : Summable (fun j : ℕ ↦ |1 / (2 * (j : ℝ) + 1) ^ b|) :=
    h2.summable.congr fun j ↦ (abs_of_pos (by positivity)).symm
  refine (hasSum_prod_of_summable_abs h1 h2 ha1 ha2).congr_fun fun ij ↦ ?_
  rw [one_div_mul_one_div]

/-- For $a \ge 2$ and $b \ge 2$,
$\sum_{(i, j) \in \mathbb{N} \times \mathbb{N}} \frac{1}{(2i + 1)^a (2j + 1)^b} =
\lambda(a)\lambda(b)$. -/
theorem tsum_prod_oddZeta {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∑' ij : ℕ × ℕ, 1 / ((2 * (ij.1 : ℝ) + 1) ^ a * (2 * (ij.2 : ℝ) + 1) ^ b)) =
      oddZeta a * oddZeta b :=
  (hasSum_prod_oddZeta ha hb).tsum_eq

end OffDiagonalSectorFubini

/-! ### Rational Partial-Fraction and Divided-Difference Identities -/

section RationalPartialFractions

open Finset

variable {K : Type*} [Field K]

/-- Over a field $K$, for $u, v \in K \setminus \{0\}$ with $u^2 - v^2 \neq 0$ and $m \ge 1$,
$\frac{1}{v^{2m-1}(u^2 - v^2)} - \frac{1}{u^{2m-2} v (u^2 - v^2)} =
\sum_{j=1}^{m-1} \frac{1}{u^{2j} v^{2m+1-2j}}$. -/
theorem one_div_pow_sub_sq_sub_one_div_pow_mul_sub_sq {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ^ 2 - v ^ 2 ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    1 / (v ^ (2 * m - 1) * (u ^ 2 - v ^ 2)) - 1 / (u ^ (2 * m - 2) * v * (u ^ 2 - v ^ 2)) =
      ∑ j ∈ Icc 1 (m - 1), 1 / (u ^ (2 * j) * v ^ (2 * m + 1 - 2 * j)) := by
  induction hm with
  | refl =>
    have hIcc : Icc (1 : ℕ) (1 - 1) = ∅ := by decide
    rw [hIcc, sum_empty]; norm_num
  | @step n hn ih =>
    have hn1 : 1 ≤ n := hn
    have hsub1 : 2 * (n + 1) - 1 = (2 * n - 1) + 2 := by omega
    have hsub2 : 2 * (n + 1) - 2 = 2 * n := by omega
    have hIcc : Icc 1 (n + 1 - 1) = insert n (Icc 1 (n - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    have hshift : (∑ x ∈ Icc 1 (n - 1),
        1 / (u ^ (2 * x) * v ^ (2 * (n + 1) + 1 - 2 * x))) =
        1 / v ^ 2 * ∑ j ∈ Icc 1 (n - 1),
          1 / (u ^ (2 * j) * v ^ (2 * n + 1 - 2 * j)) := by
      rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_Icc] at hj
      have hexp : 2 * (n + 1) + 1 - 2 * j = (2 * n + 1 - 2 * j) + 2 := by omega
      rw [hexp, pow_add]; ring
    rw [hshift, ← ih]
    have htop : 2 * (n + 1) + 1 - 2 * n = 3 := by omega
    rw [hsub1, hsub2, htop, pow_add v (2 * n - 1) 2]
    have hu_pow : u ^ (2 * n) = u ^ (2 * n - 2) * u ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hu_pow]
    field_simp
    ring

/-- Over a field $K$, for $w, a \in K \setminus \{0\}$ with $w - a \neq 0$ and $r \in \mathbb{N}$,
$\frac{1}{w^r (w - a)} = \frac{1}{a^r (w - a)} - \sum_{p=1}^r \frac{1}{a^{r+1-p} w^p}$. -/
theorem one_div_pow_mul_sub_eq {w a : K} (hw : w ≠ 0) (ha : a ≠ 0) (hwa : w - a ≠ 0) (r : ℕ) :
    1 / (w ^ r * (w - a)) =
      1 / (a ^ r * (w - a)) - ∑ p ∈ Icc 1 r, 1 / (a ^ (r + 1 - p) * w ^ p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 1 / (w ^ (r + 1) * (w - a)) =
        1 / a * (1 / (w ^ r * (w - a))) - 1 / (a * w ^ (r + 1)) := by
      have hwr : w ^ r ≠ 0 := pow_ne_zero r hw
      have hwr1 : w ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hw
      rw [one_div_mul_one_div,
        div_sub_div _ _ (mul_ne_zero ha (mul_ne_zero hwr hwa)) (mul_ne_zero ha hwr1),
        div_eq_div_iff (mul_ne_zero hwr1 hwa)
          (mul_ne_zero (mul_ne_zero ha (mul_ne_zero hwr hwa)) (mul_ne_zero ha hwr1)),
        pow_succ]
      ring
    rw [hstep, ih, mul_sub, mul_sum, sum_Icc_succ_top (Nat.succ_pos r)]
    have hhead : 1 / a * (1 / (a ^ r * (w - a))) = 1 / (a ^ (r + 1) * (w - a)) := by
      rw [one_div_mul_one_div, ← mul_assoc, ← pow_succ']
    have hsum : (∑ p ∈ Icc 1 r, 1 / a * (1 / (a ^ (r + 1 - p) * w ^ p))) =
        ∑ p ∈ Icc 1 r, 1 / (a ^ (r + 1 + 1 - p) * w ^ p) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mem_Icc] at hp
      have hexp : r + 1 + 1 - p = (r + 1 - p) + 1 := by omega
      rw [one_div_mul_one_div, ← mul_assoc, hexp, pow_succ']
    have htop : 1 / (a ^ (r + 1 + 1 - (r + 1)) * w ^ (r + 1)) = 1 / (a * w ^ (r + 1)) := by
      have hexp : r + 1 + 1 - (r + 1) = 1 := by omega
      rw [hexp, pow_one]
    rw [hhead, hsum, htop]; ring

/-- Over a field $K$, for $w, a \in K \setminus \{0\}$ with $w - a \neq 0$ and $r \in \mathbb{N}$,
$\frac{1}{w^r (w - a)^2} = \frac{1}{a^r (w - a)^2} - \frac{r}{a^{r+1}(w - a)} +
\sum_{p=1}^r \frac{r + 1 - p}{a^{r+2-p} w^p}$. -/
theorem one_div_pow_mul_sub_sq_eq {w a : K} (hw : w ≠ 0) (ha : a ≠ 0) (hwa : w - a ≠ 0) (r : ℕ) :
    1 / (w ^ r * (w - a) ^ 2) =
      1 / (a ^ r * (w - a) ^ 2) - (r : K) / (a ^ (r + 1) * (w - a)) +
        ∑ p ∈ Icc 1 r, ((r + 1 - p : ℕ) : K) / (a ^ (r + 2 - p) * w ^ p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hwr : w ^ r ≠ 0 := pow_ne_zero r hw
    have hwr1 : w ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hw
    have hstep : 1 / (w ^ (r + 1) * (w - a) ^ 2) =
        1 / a * (1 / (w ^ r * (w - a) ^ 2)) - 1 / a * (1 / (w ^ (r + 1) * (w - a))) := by
      rw [← mul_sub, one_div_mul_eq_div,
        div_sub_div _ _ (mul_ne_zero hwr (pow_ne_zero 2 hwa)) (mul_ne_zero hwr1 hwa),
        div_div,
        div_eq_div_iff (mul_ne_zero hwr1 (pow_ne_zero 2 hwa))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hwr (pow_ne_zero 2 hwa)) (mul_ne_zero hwr1 hwa))
            ha),
        pow_succ]
      ring
    rw [hstep, ih, one_div_pow_mul_sub_eq hw ha hwa (r + 1)]
    have h1 : 1 / a * (1 / (a ^ r * (w - a) ^ 2)) = 1 / (a ^ (r + 1) * (w - a) ^ 2) := by
      rw [one_div_mul_one_div, ← mul_assoc, ← pow_succ']
    have hmul_a1 : a ^ (r + 1) * (w - a) * a = a ^ (r + 2) * (w - a) := by rw [pow_succ]; ring
    have hmul_a2 : a * (a ^ (r + 1) * (w - a)) = a ^ (r + 2) * (w - a) := by rw [pow_succ']; ring
    have h2 : 1 / a * ((r : K) / (a ^ (r + 1) * (w - a))) +
        1 / a * (1 / (a ^ (r + 1) * (w - a))) =
        ((r + 1 : ℕ) : K) / (a ^ (r + 2) * (w - a)) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, one_div_mul_eq_div, div_div,
        one_div_mul_one_div, hmul_a1, hmul_a2]
    have hsum1 : (∑ p ∈ Icc 1 (r + 1), 1 / (a ^ (r + 1 + 1 - p) * w ^ p)) =
        (∑ p ∈ Icc 1 r, 1 / (a ^ (r + 2 - p) * w ^ p)) + 1 / (a * w ^ (r + 1)) := by
      rw [sum_Icc_succ_top (Nat.succ_pos r)]
      have hexp : r + 1 + 1 - (r + 1) = 1 := by omega
      rw [hexp, pow_one]
    have hsum_comb : 1 / a * (∑ p ∈ Icc 1 r, ((r + 1 - p : ℕ) : K) / (a ^ (r + 2 - p) * w ^ p)) +
        1 / a * ((∑ p ∈ Icc 1 r, 1 / (a ^ (r + 2 - p) * w ^ p)) + 1 / (a * w ^ (r + 1))) =
        ∑ p ∈ Icc 1 (r + 1), ((r + 1 + 1 - p : ℕ) : K) / (a ^ (r + 1 + 2 - p) * w ^ p) := by
      rw [mul_add, mul_sum, mul_sum, sum_Icc_succ_top (Nat.succ_pos r), ← add_assoc,
        ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun p hp ↦ ?_
        rw [mem_Icc] at hp
        have hc1 : ((r + 1 + 1 - p : ℕ) : K) = ((r + 1 - p : ℕ) : K) + 1 := by
          have heq_sub : r + 1 + 1 - p = (r + 1 - p) + 1 := by omega
          rw [heq_sub, Nat.cast_add, Nat.cast_one]
        have hexp : r + 1 + 2 - p = (r + 2 - p) + 1 := by omega
        rw [hc1, hexp, pow_succ', add_div, one_div_mul_eq_div, div_div, one_div_mul_one_div]
        ring
      · have htop1 : r + 1 + 1 - (r + 1) = 1 := by omega
        have htop2 : r + 1 + 2 - (r + 1) = 2 := by omega
        rw [htop1, htop2, Nat.cast_one, one_div_mul_one_div, sq, mul_assoc]
    rw [hsum1, ← h1, ← h2, ← hsum_comb]
    ring

/-- Over a field $K$, for $a, b \in K \setminus \{0\}$ with $a - b \neq 0$ and $s \in \mathbb{N}$,
$\frac{a^{-s} - b^{-s}}{a - b} = -\sum_{q=1}^s \frac{1}{a^q b^{s + 1 - q}}$. -/
theorem div_pow_sub_div_pow_div_sub {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (s : ℕ) :
    (1 / a ^ s - 1 / b ^ s) / (a - b) =
      -(∑ q ∈ Icc 1 s, 1 / (a ^ q * b ^ (s + 1 - q))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos s)]
    have hsplit : (1 / a ^ (s + 1) - 1 / b ^ (s + 1)) / (a - b) =
        1 / b * ((1 / a ^ s - 1 / b ^ s) / (a - b)) - 1 / (a ^ (s + 1) * b) := by
      have has1 : a ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) ha
      have hbs1 : b ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hb
      have has : a ^ s ≠ 0 := pow_ne_zero s ha
      have hbs : b ^ s ≠ 0 := pow_ne_zero s hb
      rw [div_sub_div _ _ has1 hbs1, div_div, div_sub_div _ _ has hbs, div_div,
        one_div_mul_eq_div, div_div,
        div_sub_div _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero has hbs) hab) hb)
          (mul_ne_zero has1 hb),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero has1 hbs1) hab)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero has hbs) hab) hb)
            (mul_ne_zero has1 hb)),
        pow_succ a s, pow_succ b s]
      ring
    rw [hsplit, ih, mul_neg, mul_sum]
    have hsum : (∑ q ∈ Icc 1 s, 1 / b * (1 / (a ^ q * b ^ (s + 1 - q)))) =
        ∑ q ∈ Icc 1 s, 1 / (a ^ q * b ^ (s + 1 + 1 - q)) := by
      refine sum_congr rfl fun q hq ↦ ?_
      rw [mem_Icc] at hq
      have hexp : s + 1 + 1 - q = (s + 1 - q) + 1 := by omega
      rw [one_div_mul_one_div, hexp, pow_succ]; ring
    have htop : s + 1 + 1 - (s + 1) = 1 := by omega
    rw [hsum, htop, pow_one]; ring

end RationalPartialFractions

/-! ### First-Order and Higher Linear Inner Even-Odd Square-Difference Series -/

section InnerSquareDifferenceSeries

open Filter Finset
open scoped Topology

private lemma sum_range_sub_self (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range n, g (n - 1 - k) = ∑ k ∈ range n, g k :=
  sum_bij (fun k _ ↦ n - 1 - k)
    (fun k hk ↦ by rw [mem_range] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [mem_range] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨n - 1 - j, mem_range.mpr (by rw [mem_range] at hj; omega),
      by rw [mem_range] at hj; omega⟩)
    fun _ _ ↦ rfl

/-- By parity, $(2(k + 1))^2 - (2i + 1)^2 \neq 0$ for all $k, i \in \mathbb{N}$. -/
theorem even_sq_sub_odd_sq_ne_zero (k i : ℕ) :
    (2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2 ≠ 0 := by
  intro h0
  have hfac : (2 * (k : ℝ) - 2 * (i : ℝ) + 1) * (2 * (k : ℝ) + 2 * (i : ℝ) + 3) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0' | h0'
  · have heq : ((2 * k + 1 : ℕ) : ℝ) = ((2 * i : ℕ) : ℝ) := by push_cast; linarith
    have hnat : 2 * k + 1 = 2 * i := Nat.cast_injective heq
    omega
  · have hpos : (0 : ℝ) < 2 * (k : ℝ) + 2 * (i : ℝ) + 3 := by positivity
    linarith

private def sigmaSplitEquiv : ((Σ _ : ℕ, ℕ) ⊕ (Σ _ : ℕ, ℕ)) ≃ (Σ _ : ℕ, ℕ) where
  toFun
    | Sum.inl ⟨i, r⟩ => ⟨i + r, i⟩
    | Sum.inr ⟨k, r⟩ => ⟨k, k + r + 1⟩
  invFun z := if z.2 ≤ z.1 then Sum.inl ⟨z.2, z.1 - z.2⟩ else Sum.inr ⟨z.1, z.2 - z.1 - 1⟩
  left_inv
    | Sum.inl ⟨i, r⟩ => by
        dsimp
        rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right i r)).elim]
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left i r)))
    | Sum.inr ⟨k, r⟩ => by
        dsimp
        have hnot : ¬ k + r + 1 ≤ k := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        have hr : k + r + 1 - k - 1 = r := by omega
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hr))
  right_inv := fun ⟨k, i⟩ ↦ by
    dsimp
    by_cases h : i ≤ k
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
      dsimp
      have hk : i + (k - i) = k := by omega
      exact Sigma.ext hk (heq_of_eq rfl)
    · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
      dsimp
      have hi : k + (i - k - 1) + 1 = i := by omega
      exact Sigma.ext rfl (heq_of_eq hi)

private lemma summable_sigma_one_div_mul_add :
    Summable (fun p : Σ _ : ℕ, ℕ ↦
      1 / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * (((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1)))) := by
  have hrow_hasSum : ∀ i : ℕ, HasSum (fun r : ℕ ↦
      1 / (((i : ℝ) + 1) * ((r : ℝ) + 1) * (((i : ℝ) + 1) + ((r : ℝ) + 1))))
      (genHarmonic (i + 1) 1 / ((i : ℝ) + 1) ^ 2) := fun i ↦ by
    have h := (hasSum_one_div_nat_add_one_mul_add (m := i + 1) (by omega)).mul_left
      (1 / ((i : ℝ) + 1))
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have hi_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    have hval : 1 / ((i : ℝ) + 1) * (genHarmonic (i + 1) 1 / ((i + 1 : ℕ) : ℝ)) =
        genHarmonic (i + 1) 1 / ((i : ℝ) + 1) ^ 2 := by
      rw [hcast]; field_simp
    rw [hval] at h
    refine h.congr_fun fun r ↦ ?_
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hri1 : (r : ℝ) + ((i : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hri2 : (i : ℝ) + 1 + ((r : ℝ) + 1) ≠ 0 := by positivity
    rw [hcast]; field_simp [hi_ne, hr1, hri1, hri2]; ring
  exact (summable_sigma_of_nonneg (β := fun _ : ℕ ↦ ℕ) (fun p ↦ by positivity)).mpr
    ⟨fun i ↦ (hrow_hasSum i).summable,
     (summable_genHarmonic_div_pow (m := 2) (s := 1) le_rfl zero_lt_one).congr
       fun i ↦ ((hrow_hasSum i).tsum_eq).symm⟩

private lemma one_div_sector_majorant_le {a r c v : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 3 ≤ c) (hv : a + 1 ≤ v) :
    1 / (v ^ s * ((2 * r + 1) * (4 * a + 2 * r + c))) ≤
      1 / ((a + 1) * (r + 1) * ((a + 1) + (r + 1))) := by
  have hv1 : 1 ≤ v := by linarith
  have hv_pow : v ≤ v ^ s := le_self_pow₀ hv1 (by omega)
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h2 : (r + 1) * ((a + 1) + (r + 1)) ≤ (2 * r + 1) * (4 * a + 2 * r + c) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h3 : (a + 1) * (r + 1) * ((a + 1) + (r + 1)) ≤
      v * ((2 * r + 1) * (4 * a + 2 * r + c)) := by
    rw [mul_assoc]; exact mul_le_mul hv h2 (by positivity) (by linarith)
  exact h3.trans (mul_le_mul_of_nonneg_right hv_pow (by nlinarith))

/-- For $s \ge 1$, $(k, i) \mapsto \bigl((2i + 1)^s ((2(k + 1))^2 - (2i + 1)^2)\bigr)^{-1}$ is
absolutely summable on $\Sigma\,(\_ : \mathbb{N}), \mathbb{N}$. -/
theorem summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq {s : ℕ} (hs : 1 ≤ s) :
    Summable (fun z : Σ _ : ℕ, ℕ ↦
      |1 / ((2 * (z.2 : ℝ) + 1) ^ s *
        ((2 * ((z.1 : ℝ) + 1)) ^ 2 - (2 * (z.2 : ℝ) + 1) ^ 2))|) := by
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun z ↦
    |1 / ((2 * (z.2 : ℝ) + 1) ^ s * ((2 * ((z.1 : ℝ) + 1)) ^ 2 - (2 * (z.2 : ℝ) + 1) ^ 2))|
  rw [← sigmaSplitEquiv.summable_iff]
  refine Summable.sum (g ∘ sigmaSplitEquiv) ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ⟨i, r⟩ ↦ ?_)
      summable_sigma_one_div_mul_add
    dsimp [g, sigmaSplitEquiv]
    have hdiff : (2 * (((i + r : ℕ) : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2 =
        (2 * (r : ℝ) + 1) * (4 * (i : ℝ) + 2 * (r : ℝ) + 3) := by push_cast; ring
    have hd_pos : 0 < (2 * (i : ℝ) + 1) ^ s *
        ((2 * (r : ℝ) + 1) * (4 * (i : ℝ) + 2 * (r : ℝ) + 3)) := by positivity
    rw [hdiff, abs_of_pos (one_div_pos.mpr hd_pos)]
    exact one_div_sector_majorant_le hs (Nat.cast_nonneg i) (Nat.cast_nonneg r) le_rfl
      (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ⟨k, r⟩ ↦ ?_)
      summable_sigma_one_div_mul_add
    dsimp [g, sigmaSplitEquiv]
    have hneg : (2 * ((k : ℝ) + 1)) ^ 2 - (2 * ((k + r + 1 : ℕ) : ℝ) + 1) ^ 2 =
        -((2 * (r : ℝ) + 1) * (4 * (k : ℝ) + 2 * (r : ℝ) + 5)) := by push_cast; ring
    have hd_pos : 0 < (2 * ((k + r + 1 : ℕ) : ℝ) + 1) ^ s *
        ((2 * (r : ℝ) + 1) * (4 * (k : ℝ) + 2 * (r : ℝ) + 5)) := by positivity
    rw [hneg, mul_neg, div_neg, abs_neg, abs_of_pos (one_div_pos.mpr hd_pos)]
    exact one_div_sector_majorant_le hs (Nat.cast_nonneg k) (Nat.cast_nonneg r) (by norm_num)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r])

/-- For $k \in \mathbb{N}$,
$\sum_{i=0}^\infty \frac{1}{(2i + 1)\bigl((2(k + 1))^2 - (2i + 1)^2\bigr)}$ has sum
$\frac{h_{k+1,1}}{(2(k + 1))^2}$. -/
theorem hasSum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq (k : ℕ) :
    HasSum (fun i : ℕ ↦
      1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)))
      (oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ 2) := by
  let f : ℕ → ℝ := fun i ↦ 1 / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) - 2 * ((k : ℝ) + 1) + 1))
  have hf_shift : ∀ i : ℕ, f (i + (k + 1)) =
      1 / ((2 * (i : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * (i : ℝ) + 1)) := fun i ↦ by
    dsimp [f]; congr 1; push_cast; ring
  have htail : HasSum (fun i : ℕ ↦ f (i + (k + 1)))
      (oddHarmonic (k + 1) 1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
    refine (hasSum_one_div_two_mul_add_one_mul_add (m := k + 1) (by omega)).congr_fun fun i ↦ ?_
    rw [hf_shift]; ring
  have hf_sum : HasSum f (oddHarmonic (k + 1) 1 / (2 * ((k + 1 : ℕ) : ℝ)) +
      ∑ i ∈ range (k + 1), f i) := (hasSum_nat_add_iff (k + 1)).mp htail
  have hfin : ∑ i ∈ range (k + 1), f i = -oddHarmonic (k + 1) 1 / ((k : ℝ) + 1) := by
    have hrev : ∑ i ∈ range (k + 1), f i = ∑ i ∈ range (k + 1), f (k - i) := by
      simpa only [Nat.add_sub_cancel] using (sum_range_sub_self (k + 1) f).symm
    have hdouble : 2 * ∑ i ∈ range (k + 1), f i =
        ∑ i ∈ range (k + 1), (f i + f (k - i)) := by
      rw [sum_add_distrib, ← hrev, two_mul]
    have hpair : ∀ i ∈ range (k + 1), f i + f (k - i) =
        -1 / ((k : ℝ) + 1) *
          (1 / (2 * (i : ℝ) + 1) + 1 / (2 * ((k - i : ℕ) : ℝ) + 1)) := by
      intro i hi
      rw [mem_range] at hi
      dsimp [f]
      have hsub_cast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      have hd1 : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : 2 * ((k - i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hd3 : 2 * (i : ℝ) - 2 * ((k : ℝ) + 1) + 1 = -(2 * ((k - i : ℕ) : ℝ) + 1) := by
        rw [hsub_cast]; ring
      have hd4 : 2 * ((k - i : ℕ) : ℝ) - 2 * ((k : ℝ) + 1) + 1 = -(2 * (i : ℝ) + 1) := by
        rw [hsub_cast]; ring
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [hd3, hd4]
      field_simp
      rw [hsub_cast]; ring
    have hon1 : oddHarmonic (k + 1) 1 = ∑ x ∈ range (k + 1), 1 / (2 * (x : ℝ) + 1) := by
      simpa [Nat.cast_one, pow_one, one_div] using oddHarmonic_natCast_eq_sum_range (k + 1) 1
    have hsum_odd : ∑ i ∈ range (k + 1), (1 / (2 * ((k - i : ℕ) : ℝ) + 1)) =
        oddHarmonic (k + 1) 1 := by
      rw [hon1]
      simpa only [Nat.add_sub_cancel] using
        sum_range_sub_self (k + 1) (fun x ↦ 1 / (2 * (x : ℝ) + 1))
    have hsum_id : ∑ i ∈ range (k + 1), (f i + f (k - i)) =
        -1 / ((k : ℝ) + 1) * (2 * oddHarmonic (k + 1) 1) := by
      rw [sum_congr rfl hpair, ← mul_sum, sum_add_distrib, hsum_odd, ← hon1, two_mul]
    rw [hsum_id] at hdouble
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hrhs : -1 / ((k : ℝ) + 1) * (2 * oddHarmonic (k + 1) 1) =
        2 * (-oddHarmonic (k + 1) 1 / ((k : ℝ) + 1)) := by field_simp
    linarith
  rw [hfin] at hf_sum
  have hcomb := ((hasSum_one_div_two_mul_add_one_mul_add (m := k + 1) (by omega)).sub
    hf_sum).mul_left (1 / (4 * ((k : ℝ) + 1)))
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hval : 1 / (4 * ((k : ℝ) + 1)) *
      (oddHarmonic (k + 1) 1 / (2 * ((k + 1 : ℕ) : ℝ)) -
        (oddHarmonic (k + 1) 1 / (2 * ((k + 1 : ℕ) : ℝ)) +
          -oddHarmonic (k + 1) 1 / ((k : ℝ) + 1))) =
      oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ 2 := by
    rw [hcast]; field_simp; ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun i ↦ ?_
  dsimp [f]
  have hi1 : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
  have hi2 : 2 * (i : ℝ) + 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
  have hi3 : 2 * (i : ℝ) - 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by
    intro h0
    have heq : ((2 * i + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
    have hnat : 2 * i + 1 = 2 * (k + 1) := Nat.cast_injective heq
    omega
  have hfac : (2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2 =
      -(2 * (i : ℝ) - 2 * ((k : ℝ) + 1) + 1) * (2 * (i : ℝ) + 2 * ((k : ℝ) + 1) + 1) := by ring
  rw [hcast, hfac, div_sub_div _ _ (mul_ne_zero hi1 hi2) (mul_ne_zero hi1 hi3), div_mul_div_comm]
  have hneg_ne : -(2 * (i : ℝ) - 2 * ((k : ℝ) + 1) + 1) ≠ 0 := neg_ne_zero.mpr hi3
  rw [div_eq_div_iff
    (mul_ne_zero hi1 (mul_ne_zero hneg_ne hi2))
    (mul_ne_zero (by positivity : 4 * ((k : ℝ) + 1) ≠ 0)
      (mul_ne_zero (mul_ne_zero hi1 hi2) (mul_ne_zero hi1 hi3)))]
  ring

/-- For $k \in \mathbb{N}$,
$\sum_{i=0}^\infty \frac{1}{(2i + 1)\bigl((2(k + 1))^2 - (2i + 1)^2\bigr)} =
\frac{h_{k+1,1}}{(2(k + 1))^2}$. -/
theorem tsum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq (k : ℕ) :
    (∑' i : ℕ, 1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))) =
      oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ 2 :=
  (hasSum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq k).tsum_eq

/-- For $i \in \mathbb{N}$, $\sum_{k=0}^\infty \frac{1}{(2(k + 1))^2 - (2i + 1)^2}$ has sum
$\frac{1}{2(2i + 1)^2}$. -/
theorem hasSum_one_div_even_sq_sub_odd_sq (i : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))
      (1 / (2 * (2 * (i : ℝ) + 1) ^ 2)) := by
  let a : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) - 2 * (i : ℝ) + 1)
  have ha_diff : ∀ k : ℕ, a k - a (k + 1 + 2 * i) =
      2 * (2 * (i : ℝ) + 1) *
        (1 / ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)) := fun k ↦ by
    dsimp [a]
    have hd1 : 2 * (k : ℝ) - 2 * (i : ℝ) + 1 ≠ 0 := by
      intro h0
      have heq : ((2 * k + 1 : ℕ) : ℝ) = ((2 * i : ℕ) : ℝ) := by push_cast; linarith
      have hnat : 2 * k + 1 = 2 * i := Nat.cast_injective heq
      omega
    have hcast : 2 * ((k + 1 + 2 * i : ℕ) : ℝ) - 2 * (i : ℝ) + 1 =
        2 * (k : ℝ) + 2 * (i : ℝ) + 3 := by push_cast; ring
    have hd2 : 2 * (k : ℝ) + 2 * (i : ℝ) + 3 ≠ 0 := by positivity
    have hfac : (2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2 =
        (2 * (k : ℝ) - 2 * (i : ℝ) + 1) * (2 * (k : ℝ) + 2 * (i : ℝ) + 3) := by ring
    rw [hcast, hfac, div_sub_div _ _ hd1 hd2, mul_one_div]
    congr 1; ring
  have htelesc : ∀ N : ℕ, ∑ k ∈ range N, (a k - a (k + 1 + 2 * i)) =
      (∑ k ∈ range (2 * i + 1), a k) - ∑ k ∈ range (2 * i + 1), a (N + k) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      have h1 : ∑ k ∈ range (2 * i + 1), a (N + k) =
          a N + ∑ k ∈ range (2 * i), a (N + 1 + k) := by
        rw [sum_range_succ' (fun k ↦ a (N + k))]
        simp only [add_zero]
        rw [add_comm (a N)]; congr 1
        exact sum_congr rfl fun k _ ↦ by congr 1; omega
      have h2 : ∑ k ∈ range (2 * i + 1), a (N + 1 + k) =
          (∑ k ∈ range (2 * i), a (N + 1 + k)) + a (N + 1 + 2 * i) :=
        sum_range_succ (fun k ↦ a (N + 1 + k)) (2 * i)
      linarith
  have hinit : ∑ k ∈ range (2 * i + 1), a k = 1 / (2 * (i : ℝ) + 1) := by
    have hsplit : ∑ k ∈ range (2 * i + 1), a k =
        (∑ k ∈ range (2 * i), a k) + a (2 * i) := sum_range_succ a (2 * i)
    have hzero : ∑ k ∈ range (2 * i), a k = 0 := by
      have hrev : ∑ k ∈ range (2 * i), a k = ∑ k ∈ range (2 * i), a (2 * i - 1 - k) :=
        (sum_range_sub_self (2 * i) a).symm
      have hanti : ∀ k ∈ range (2 * i), a k + a (2 * i - 1 - k) = 0 := fun k hk ↦ by
        rw [mem_range] at hk; dsimp [a]
        have hcast : ((2 * i - 1 - k : ℕ) : ℝ) = 2 * (i : ℝ) - 1 - (k : ℝ) := by
          have h1 : 1 + k ≤ 2 * i := by omega
          have h2 : 2 * i - 1 - k = 2 * i - (1 + k) := by omega
          rw [h2, Nat.cast_sub h1]; push_cast; ring
        have hd : 2 * ((2 * i - 1 - k : ℕ) : ℝ) - 2 * (i : ℝ) + 1 =
            -(2 * (k : ℝ) - 2 * (i : ℝ) + 1) := by rw [hcast]; ring
        rw [hd, div_neg, add_neg_cancel]
      have h2 : 2 * ∑ k ∈ range (2 * i), a k = 0 := by
        calc 2 * ∑ k ∈ range (2 * i), a k =
            ∑ k ∈ range (2 * i), (a k + a (2 * i - 1 - k)) := by
              rw [sum_add_distrib, ← hrev, two_mul]
          _ = 0 := sum_eq_zero hanti
      linarith
    rw [hsplit, hzero, zero_add]; dsimp [a]
    congr 1; push_cast; ring
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have hlin : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) - 2 * (i : ℝ) + 1) atTop atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
          tendsto_const_nhds)
        tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp hlin).congr fun k ↦ by dsimp [a]; rw [one_div]
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (2 * i + 1), a (N + k)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range (2 * i + 1)) fun k _ ↦
      ha_tendsto.comp (tendsto_add_atTop_nat k)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖a k - a (k + 1 + 2 * i)‖) := by
    let g_abs : (Σ _ : ℕ, ℕ) → ℝ := fun z ↦
      |1 / ((2 * (z.2 : ℝ) + 1) ^ 1 * ((2 * ((z.1 : ℝ) + 1)) ^ 2 - (2 * (z.2 : ℝ) + 1) ^ 2))|
    have hcol : Summable (fun k : ℕ ↦ g_abs ⟨k, i⟩) :=
      (summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq le_rfl).comp_injective
        fun k₁ k₂ h ↦ (Sigma.mk.inj_iff.mp h).1
    refine (hcol.mul_left (2 * (2 * (i : ℝ) + 1) ^ 2)).congr fun k ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp [g_abs]
    rw [ha_diff k, pow_one, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * (2 * (i : ℝ) + 1))]
    have hi_pos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    have hfactor : 1 / ((2 * (i : ℝ) + 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)) =
        (1 / (2 * (i : ℝ) + 1)) * (1 / ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)) :=
      (one_div_mul_one_div _ _).symm
    rw [hfactor, abs_mul, abs_of_pos (one_div_pos.mpr hi_pos)]
    field_simp
  have hlim_diff : HasSum (fun k : ℕ ↦ a k - a (k + 1 + 2 * i)) (1 / (2 * (i : ℝ) + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
    simp_rw [htelesc, hinit]
    simpa only [sub_zero] using tendsto_const_nhds.sub htail_zero
  have hmul := hlim_diff.mul_left (1 / (2 * (2 * (i : ℝ) + 1)))
  have hi_ne : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
  have hval : 1 / (2 * (2 * (i : ℝ) + 1)) * (1 / (2 * (i : ℝ) + 1)) =
      1 / (2 * (2 * (i : ℝ) + 1) ^ 2) := by field_simp
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [ha_diff k]; field_simp

/-- For $i \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{1}{(2(k + 1))^2 - (2i + 1)^2} = \frac{1}{2(2i + 1)^2}$. -/
theorem tsum_one_div_even_sq_sub_odd_sq (i : ℕ) :
    (∑' k : ℕ, 1 / ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)) =
      1 / (2 * (2 * (i : ℝ) + 1) ^ 2) :=
  (hasSum_one_div_even_sq_sub_odd_sq i).tsum_eq

/-- For $i \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{1}{\bigl((2(k + 1))^2 - (2i + 1)^2\bigr)^2}$ has sum
$\frac{3}{8} \frac{\mathrm{Re}\,\zeta(2)}{(2i + 1)^2} - \frac{1}{2(2i + 1)^4}$. -/
theorem hasSum_one_div_even_sq_sub_odd_sq_sq (i : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) ^ 2)
      (3 / 8 * (riemannZeta 2).re / (2 * (i : ℝ) + 1) ^ 2 -
        1 / (2 * (2 * (i : ℝ) + 1) ^ 4)) := by
  let u : ℝ := 2 * (i : ℝ) + 1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hv_sum : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) - 2 * (i : ℝ) + 1) ^ 2)
      (oddZeta 2 + oddHarmonic i 2) := by
    let g : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) - 2 * (i : ℝ) + 1) ^ 2
    have htail : HasSum (fun r : ℕ ↦ g (r + i)) (oddZeta 2) := by
      refine (hasSum_one_div_two_mul_add_one_pow_oddZeta (n := 2) le_rfl).congr_fun fun r ↦ ?_
      dsimp [g]; congr 2; push_cast; ring
    have hg := (hasSum_nat_add_iff i).mp htail
    have hfin : ∑ k ∈ range i, g k = oddHarmonic i 2 := by
      rw [oddHarmonic_eq_sum_range i 2,
        ← sum_range_sub_self i (fun j ↦ (2 * (j : ℝ) + 1) ^ (-2 : ℝ))]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk
      dsimp [g]
      have hc : 2 * ((i - 1 - k : ℕ) : ℝ) + 1 = -(2 * (k : ℝ) - 2 * (i : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hpos : 0 < 2 * ((i - 1 - k : ℕ) : ℝ) + 1 := by positivity
      rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, ← one_div, hc, neg_sq]
    rwa [hfin] at hg
  have hw_sum : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 2 * (i : ℝ) + 3) ^ 2)
      (oddZeta 2 - oddHarmonic (i + 1) 2) := by
    refine (hasSum_one_div_two_mul_add_pow (n := 2) le_rfl (i + 1)).congr_fun ?_ |>.trans_eq ?_
    · intro k; congr 2; push_cast; ring
    · rw [oddZeta_def]; norm_num
  have hsq := ((hv_sum.add hw_sum).mul_left (1 / (4 * u ^ 2))).sub
    ((hasSum_one_div_even_sq_sub_odd_sq i).mul_left (1 / (2 * u ^ 2)))
  have hval : 1 / (4 * u ^ 2) *
        (oddZeta 2 + oddHarmonic i 2 + (oddZeta 2 - oddHarmonic (i + 1) 2)) -
      1 / (2 * u ^ 2) * (1 / (2 * (2 * (i : ℝ) + 1) ^ 2)) =
      3 / 8 * (riemannZeta 2).re / (2 * (i : ℝ) + 1) ^ 2 -
        1 / (2 * (2 * (i : ℝ) + 1) ^ 4) := by
    have hsucc : oddHarmonic (i + 1) 2 = oddHarmonic i 2 + 1 / u ^ 2 := by
      rw [oddHarmonic_succ, Real.rpow_neg (by positivity), Real.rpow_ofNat, ← one_div]
    rw [hsucc, oddZeta_two]
    dsimp [u] at hu_ne ⊢
    field_simp [hu_ne]; ring
  rw [hval] at hsq
  refine hsq.congr_fun fun k ↦ ?_
  have hprod_ne := even_sq_sub_odd_sq_ne_zero k i
  have hfac : (2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2 =
      (2 * (k : ℝ) - 2 * (i : ℝ) + 1) * (2 * (k : ℝ) + 2 * (i : ℝ) + 3) := by ring
  rw [hfac] at hprod_ne
  have hv_ne : 2 * (k : ℝ) - 2 * (i : ℝ) + 1 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hw_ne : 2 * (k : ℝ) + 2 * (i : ℝ) + 3 ≠ 0 := right_ne_zero_of_mul hprod_ne
  dsimp [u] at hu_ne ⊢
  have hu2_ne : 4 * (2 * (i : ℝ) + 1) ^ 2 ≠ 0 := mul_ne_zero four_ne_zero (pow_ne_zero 2 hu_ne)
  have hu2_ne' : 2 * (2 * (i : ℝ) + 1) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hu_ne)
  rw [hfac, div_add_div _ _ (pow_ne_zero 2 hv_ne) (pow_ne_zero 2 hw_ne),
    one_div_mul_eq_div, one_div_mul_eq_div, div_div, div_div,
    div_sub_div _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv_ne) (pow_ne_zero 2 hw_ne)) hu2_ne)
      (mul_ne_zero hprod_ne hu2_ne'),
    div_eq_div_iff (pow_ne_zero 2 hprod_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv_ne) (pow_ne_zero 2 hw_ne)) hu2_ne)
        (mul_ne_zero hprod_ne hu2_ne'))]
  ring

/-- For $i \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{1}{\bigl((2(k + 1))^2 - (2i + 1)^2\bigr)^2} =
\frac{3}{8} \frac{\mathrm{Re}\,\zeta(2)}{(2i + 1)^2} - \frac{1}{2(2i + 1)^4}$. -/
theorem tsum_one_div_even_sq_sub_odd_sq_sq (i : ℕ) :
    (∑' k : ℕ, 1 / ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2) ^ 2) =
      3 / 8 * (riemannZeta 2).re / (2 * (i : ℝ) + 1) ^ 2 -
        1 / (2 * (2 * (i : ℝ) + 1) ^ 4) :=
  (hasSum_one_div_even_sq_sub_odd_sq_sq i).tsum_eq

/-- For $r, i \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{1}{(2(k + 1))^{2r} \bigl((2(k + 1))^2 - (2i + 1)^2\bigr)}$ has sum
$\frac{1}{2(2i + 1)^{2r+2}} -
\sum_{p=1}^r \frac{\mathrm{Re}\,\zeta(2p)}{2^{2p}(2i + 1)^{2(r + 1 - p)}}$. -/
theorem hasSum_one_div_even_pow_mul_even_sq_sub_odd_sq (r i : ℕ) :
    HasSum (fun k : ℕ ↦
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)))
      (1 / (2 * (2 * (i : ℝ) + 1) ^ (2 * r + 2)) -
        ∑ p ∈ Icc 1 r,
          (riemannZeta (((2 * p : ℕ) : ℂ))).re /
            ((2 : ℝ) ^ (2 * p) * (2 * (i : ℝ) + 1) ^ (2 * (r + 1 - p)))) := by
  let u : ℝ := 2 * (i : ℝ) + 1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h1 := (hasSum_one_div_even_sq_sub_odd_sq i).mul_left (1 / u ^ (2 * r))
  have h2 : HasSum (fun k : ℕ ↦ ∑ p ∈ Icc 1 r,
        1 / ((u ^ 2) ^ (r + 1 - p) * ((2 * ((k : ℝ) + 1)) ^ 2) ^ p))
      (∑ p ∈ Icc 1 r,
        (riemannZeta (((2 * p : ℕ) : ℂ))).re /
          ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 1 - p)))) := by
    refine hasSum_sum fun p hp ↦ ?_
    rw [mem_Icc] at hp
    have hz := (hasSum_one_div_nat_add_one_pow (n := 2 * p) (by omega)).mul_left
      (1 / ((2 : ℝ) ^ (2 * p) * u ^ (2 * (r + 1 - p))))
    refine hz.congr_fun ?_ |>.trans_eq (by ring_nf)
    intro k
    have hexp1 : (u ^ 2) ^ (r + 1 - p) = u ^ (2 * (r + 1 - p)) := by rw [← pow_mul]
    have hexp2 : ((2 * ((k : ℝ) + 1)) ^ 2) ^ p =
        (2 : ℝ) ^ (2 * p) * ((k : ℝ) + 1) ^ (2 * p) := by
      rw [← pow_mul, mul_pow]
    rw [hexp1, hexp2, one_div_mul_one_div]; ring
  have hcomb := h1.sub h2
  have hhead : 1 / u ^ (2 * r) * (1 / (2 * (2 * (i : ℝ) + 1) ^ 2)) =
      1 / (2 * (2 * (i : ℝ) + 1) ^ (2 * r + 2)) := by
    dsimp [u]; rw [one_div_mul_one_div, pow_add]; ring
  rw [hhead] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hw_ne : (2 * ((k : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
  have ha_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
  have hwa_ne : (2 * ((k : ℝ) + 1)) ^ 2 - u ^ 2 ≠ 0 := even_sq_sub_odd_sq_ne_zero k i
  have hpfd := one_div_pow_mul_sub_eq hw_ne ha_ne hwa_ne r
  have hpow_w : ((2 * ((k : ℝ) + 1)) ^ 2) ^ r = (2 * ((k : ℝ) + 1)) ^ (2 * r) := by
    rw [← pow_mul]
  have hpow_u : (u ^ 2) ^ r = u ^ (2 * r) := by rw [← pow_mul]
  rw [hpow_w, hpow_u] at hpfd
  dsimp [u] at hpfd ⊢
  rw [hpfd, one_div_mul_one_div]

/-- For $r, i \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{1}{(2(k + 1))^{2r} \bigl((2(k + 1))^2 - (2i + 1)^2\bigr)} =
\frac{1}{2(2i + 1)^{2r+2}} -
\sum_{p=1}^r \frac{\mathrm{Re}\,\zeta(2p)}{2^{2p}(2i + 1)^{2(r + 1 - p)}}$. -/
theorem tsum_one_div_even_pow_mul_even_sq_sub_odd_sq (r i : ℕ) :
    (∑' k : ℕ,
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * r) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))) =
      1 / (2 * (2 * (i : ℝ) + 1) ^ (2 * r + 2)) -
        ∑ p ∈ Icc 1 r,
          (riemannZeta (((2 * p : ℕ) : ℂ))).re /
            ((2 : ℝ) ^ (2 * p) * (2 * (i : ℝ) + 1) ^ (2 * (r + 1 - p))) :=
  (hasSum_one_div_even_pow_mul_even_sq_sub_odd_sq r i).tsum_eq

end InnerSquareDifferenceSeries

end Harmonic
