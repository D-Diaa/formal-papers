module

public import PaperLib.NumberTheory.LehmerSequence.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scaling Reduction from Binary Recurrences to Lehmer Sequences

This module develops finite-set least common multiples of integer-valued families and establishes
the scaling reduction from non-degenerate integer homogeneous binary recurrence sequences
$(u_k)_{k \ge 0}$ with nonzero parameters $(a_1, a_2, u_1)$ to integer Lehmer sequences
$(\widetilde{u}_k)_{k \ge 0}$ with coprime parameters $(a_1^2 / b, -a_2 / b)$ where
$b = \gcd(a_1^2, a_2)$. Specifically, it proves that the scaled characteristic roots
$(\alpha / \sqrt{b}, \beta / \sqrt{b})$ form a Lehmer pair with strict dominant modulus
$|\alpha / \sqrt{b}| > 1$, derives exact odd- and even-index scaling formulas expressing $u_k$ in
terms of $\widetilde{u}_k$, and establishes a uniform linear logarithmic comparison between
$\mathrm{lcm}(u_a : a \in A)$ and $\mathrm{lcm}(\widetilde{u}_a : a \in A)$ across all finite
subsets $A \subseteq \{1, \dots, n\}$.

## Main declarations

* `intFinsetLcm`: least common multiple in $\mathbb{N}$ of an integer-valued family over a finite
  index set, with $\mathrm{lcm}(\varnothing) = 1$.
* `binaryRecGcd_pos`: positivity $\gcd(a_1^2, a_2) \ge 1$ whenever $a_1 \ne 0$.
* `lehmerSeqComplex_comm`: symmetry of `lehmerSeqComplex` under swapping its two complex root
  arguments.
* `isLehmerPair_div_sqrt_gcd`, `one_lt_norm_div_sqrt_binaryRecGcd`: Lehmer pair property and strict
  dominant modulus bound $|\alpha / \sqrt{b}| > 1$ for scaled roots
  $(\alpha / \sqrt{b}, \beta / \sqrt{b})$ and integer parameters $(a_1^2 / b, -a_2 / b)$ where
  $b = \gcd(a_1^2, a_2)$.
* `homBinaryRec_eq_lehmerSeqInt_of_odd`, `homBinaryRec_eq_lehmerSeqInt_of_even`: odd- and
  even-index scaling identities relating `homBinaryRec` and `lehmerSeqInt`.
* `intFinsetLcm_homBinaryRec_pos`, `intFinsetLcm_lehmerSeqInt_pos`,
  `exists_abs_log_intFinsetLcm_homBinaryRec_sub_le`: positivity and uniform $O(n)$ logarithmic LCM
  comparison across finite subsets $A \subseteq \{1, \dots, n\}$.
-/

@[expose] public section

section IntFinsetLcm

/-- The least common multiple in $\mathbb{N}$ of an integer-valued family $f : \iota \to \mathbb{Z}$
indexed by a finite set $A$, defined as $\mathrm{lcm}_{a \in A} |f(a)|$ with the convention
$\mathrm{lcm}(\varnothing) = 1$. -/
def intFinsetLcm {ι : Type*} (A : Finset ι) (f : ι → ℤ) : ℕ :=
  A.lcm fun a ↦ (f a).natAbs

/-- Definitional unfolding of `intFinsetLcm` in terms of `Finset.lcm` and `Int.natAbs`. -/
lemma intFinsetLcm_def {ι : Type*} (A : Finset ι) (f : ι → ℤ) :
    intFinsetLcm A f = A.lcm fun a ↦ (f a).natAbs :=
  rfl

/-- Empty-set convention $\mathrm{lcm}(\varnothing) = 1$ for `intFinsetLcm`. -/
@[simp, grind =]
theorem intFinsetLcm_empty {ι : Type*} (f : ι → ℤ) :
    intFinsetLcm (∅ : Finset ι) f = 1 :=
  Finset.lcm_empty

/-- Singleton evaluation $\mathrm{lcm}(\{a\}) = |f(a)|$ for `intFinsetLcm`. -/
@[simp, grind =]
theorem intFinsetLcm_singleton {ι : Type*} (a : ι) (f : ι → ℤ) :
    intFinsetLcm ({a} : Finset ι) f = (f a).natAbs := by
  simp only [intFinsetLcm_def, Finset.lcm_singleton, normalize_eq]

/-- Insertion law for `intFinsetLcm` on a finite set with decidable equality. -/
@[simp, grind =]
theorem intFinsetLcm_insert {ι : Type*} [DecidableEq ι] (a : ι) (A : Finset ι) (f : ι → ℤ) :
    intFinsetLcm (insert a A) f = Nat.lcm (f a).natAbs (intFinsetLcm A f) := by
  rw [intFinsetLcm_def, Finset.lcm_insert, lcm_eq_nat_lcm, ← intFinsetLcm_def]

/-- Every member's absolute value $|f(a)|$ divides $\mathrm{lcm}_{a \in A} |f(a)|$ in
$\mathbb{N}$. -/
theorem natAbs_dvd_intFinsetLcm {ι : Type*} {A : Finset ι} {f : ι → ℤ} {a : ι} (ha : a ∈ A) :
    (f a).natAbs ∣ intFinsetLcm A f :=
  Finset.dvd_lcm ha

/-- Every member $f(a)$ divides $(\mathrm{lcm}_{a \in A} |f(a)| : \mathbb{Z})$ in $\mathbb{Z}$. -/
theorem dvd_intFinsetLcm_cast {ι : Type*} {A : Finset ι} {f : ι → ℤ} {a : ι} (ha : a ∈ A) :
    f a ∣ (intFinsetLcm A f : ℤ) :=
  dvd_trans (Int.dvd_natAbs.mpr dvd_rfl)
    (Int.natCast_dvd_natCast.mpr (natAbs_dvd_intFinsetLcm ha))

/-- Universal divisibility property of `intFinsetLcm`: $\mathrm{lcm}_{a \in A} |f(a)|$ divides
$m \in \mathbb{N}$ whenever $|f(a)| \mid m$ for all $a \in A$. -/
theorem intFinsetLcm_dvd {ι : Type*} {A : Finset ι} {f : ι → ℤ} {m : ℕ}
    (h : ∀ a ∈ A, (f a).natAbs ∣ m) : intFinsetLcm A f ∣ m :=
  Finset.lcm_dvd h

/-- Subset divisibility monotonicity for `intFinsetLcm`: if $A \subseteq B$, then
$\mathrm{lcm}_{a \in A} |f(a)| \mid \mathrm{lcm}_{b \in B} |f(b)|$. -/
theorem intFinsetLcm_dvd_of_subset {ι : Type*} {A B : Finset ι} (hAB : A ⊆ B) (f : ι → ℤ) :
    intFinsetLcm A f ∣ intFinsetLcm B f :=
  intFinsetLcm_dvd fun _ ha ↦ natAbs_dvd_intFinsetLcm (hAB ha)

/-- If $f(a) \ne 0$ for every $a \in A$, then $\mathrm{lcm}_{a \in A} |f(a)| \ge 1$. -/
theorem intFinsetLcm_pos {ι : Type*} {A : Finset ι} {f : ι → ℤ}
    (hf : ∀ a ∈ A, f a ≠ 0) : 1 ≤ intFinsetLcm A f := by
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rw [intFinsetLcm_def, Finset.lcm_ne_zero_iff]
  intro a ha
  exact Int.natAbs_ne_zero.mpr (hf a ha)

end IntFinsetLcm

section ScalingReduction

/-- For integers $a_1, a_2$ with $a_1 \ne 0$, the scaling greatest common divisor
$b = \gcd(a_1^2, a_2)$ satisfies $b \ge 1$. -/
theorem binaryRecGcd_pos {a₁ : ℤ} (ha₁ : a₁ ≠ 0) (a₂ : ℤ) :
    1 ≤ Int.gcd (a₁ ^ 2) a₂ :=
  Nat.one_le_iff_ne_zero.mpr (Int.gcd_ne_zero_left (pow_ne_zero 2 ha₁))

private lemma sqrt_binaryRecGcd_ne_zero {a₁ : ℤ} (ha₁ : a₁ ≠ 0) (a₂ : ℤ) :
    (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (binaryRecGcd_pos ha₁ a₂))).ne'

private lemma sq_sqrt_binaryRecGcd (a₁ a₂ : ℤ) :
    (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ) ^ 2 = (Int.gcd (a₁ ^ 2) a₂ : ℂ) := by
  norm_cast
  exact Real.sq_sqrt (Nat.cast_nonneg _)

private lemma scaled_charRoots_sub_ne_zero {a₁ a₂ : ℤ} {α β : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hprod : α * β = -(a₂ : ℂ)) (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) :
    α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ) -
        β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ) ≠ 0 := by
  rw [← sub_div]
  refine div_ne_zero (sub_ne_zero.mpr ?_) (sqrt_binaryRecGcd_ne_zero ha₁ a₂)
  exact charRoots_ne_of_not_pow_eq_one
    (hprod.symm ▸ neg_ne_zero.mpr (Int.cast_ne_zero.mpr ha₂)) hnotroot

/-- Symmetry of `lehmerSeqComplex` under swapping its two complex root arguments. -/
theorem lehmerSeqComplex_comm (ζ η : ℂ) (k : ℕ) :
    lehmerSeqComplex ζ η k = lehmerSeqComplex η ζ k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [lehmerSeqComplex_of_even ζ η hk, lehmerSeqComplex_of_even η ζ hk,
      show ζ ^ k - η ^ k = -(η ^ k - ζ ^ k) by ring,
      show ζ ^ 2 - η ^ 2 = -(η ^ 2 - ζ ^ 2) by ring, neg_div_neg_eq]
  · rw [lehmerSeqComplex_of_odd ζ η hk, lehmerSeqComplex_of_odd η ζ hk,
      show ζ ^ k - η ^ k = -(η ^ k - ζ ^ k) by ring,
      show ζ - η = -(η - ζ) by ring, neg_div_neg_eq]

/-- For nonzero integers $a_1, a_2$ and complex roots $\alpha, \beta$ satisfying
$\alpha + \beta = a_1$, $\alpha \beta = -a_2$, $|\beta| \le |\alpha|$, and
$(\alpha / \beta)^m \ne 1$ for all $m \ge 1$, the scaled roots
$(\alpha / \sqrt{b}, \beta / \sqrt{b})$ and integer parameters $(a_1^2 / b, -a_2 / b)$ with
$b = \gcd(a_1^2, a_2)$ form a Lehmer pair. -/
theorem isLehmerPair_div_sqrt_gcd {a₁ a₂ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnorm : ‖β‖ ≤ ‖α‖) (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) :
    IsLehmerPair
      (α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))
      (β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))
      (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
      (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) := by
  set b : ℕ := Int.gcd (a₁ ^ 2) a₂
  have hb_pos : 0 < b := binaryRecGcd_pos ha₁ a₂
  have hsqrt_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb_pos)
  have hsqrt_ne : (Real.sqrt (b : ℝ) : ℂ) ≠ 0 := sqrt_binaryRecGcd_ne_zero ha₁ a₂
  have hsqrt_sq : (Real.sqrt (b : ℝ) : ℂ) ^ 2 = (b : ℂ) := sq_sqrt_binaryRecGcd a₁ a₂
  have hdvd1 : (b : ℤ) ∣ a₁ ^ 2 := Int.gcd_dvd_left (a₁ ^ 2) a₂
  have hdvd2 : (b : ℤ) ∣ -a₂ := (Int.gcd_dvd_right (a₁ ^ 2) a₂).neg_right
  have hc1_mul : (a₁ ^ 2 / (b : ℤ)) * (b : ℤ) = a₁ ^ 2 := Int.ediv_mul_cancel hdvd1
  have hc2_mul : (-a₂ / (b : ℤ)) * (b : ℤ) = -a₂ := Int.ediv_mul_cancel hdvd2
  rw [isLehmerPair_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← add_div, div_pow, hsum, hsqrt_sq, div_eq_iff (Nat.cast_ne_zero.mpr hb_pos.ne')]
    exact_mod_cast hc1_mul.symm
  · rw [div_mul_div_comm, ← sq, hsqrt_sq, hprod, div_eq_iff (Nat.cast_ne_zero.mpr hb_pos.ne')]
    exact_mod_cast hc2_mul.symm
  · intro hc10
    rw [hc10, zero_mul] at hc1_mul
    exact pow_ne_zero 2 ha₁ hc1_mul.symm
  · intro hc20
    rw [hc20, zero_mul] at hc2_mul
    exact neg_ne_zero.mpr ha₂ hc2_mul.symm
  · have hgcd_neg : Int.gcd (a₁ ^ 2) (-a₂) = b := Int.gcd_neg
    have hpos_neg : 0 < Int.gcd (a₁ ^ 2) (-a₂) := hgcd_neg.symm ▸ hb_pos
    have hcop := Int.gcd_ediv_gcd_ediv_gcd hpos_neg
    rw [hgcd_neg] at hcop
    rwa [Nat.Coprime, ← Int.gcd_def]
  · rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
    exact div_le_div_of_nonneg_right hnorm hsqrt_pos.le
  · intro m hm
    rw [div_div_div_cancel_right₀ hsqrt_ne]
    exact hnotroot m hm

private lemma exists_isLehmerPair_div_sqrt_gcd {a₁ a₂ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) :
    ∃ ζ η : ℂ,
      IsLehmerPair ζ η
        (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
        (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) ∧
      ((ζ = α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ) ∧
          η = β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ)) ∨
        (ζ = β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ) ∧
          η = α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))) := by
  rcases le_total ‖β‖ ‖α‖ with hnorm | hnorm
  · exact ⟨_, _, isLehmerPair_div_sqrt_gcd ha₁ ha₂ hsum hprod hnorm hnotroot, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨_, _, isLehmerPair_div_sqrt_gcd ha₁ ha₂ (by rw [add_comm, hsum])
      (by rw [mul_comm, hprod]) hnorm fun m hm hpow ↦ hnotroot m hm ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [← inv_div β α, inv_pow, hpow, inv_one]

private lemma cast_scaled_lehmerSeqInt {a₁ a₂ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) (k : ℕ) :
    (lehmerSeqInt (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
        (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) k : ℂ) =
      lehmerSeqComplex
        (α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))
        (β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ)) k := by
  obtain ⟨ζ, η, hLP, hcases⟩ :=
    exists_isLehmerPair_div_sqrt_gcd ha₁ ha₂ hsum hprod hnotroot
  have : IsLehmerPair ζ η
      (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) := hLP
  rcases hcases with ⟨rfl, rfl⟩ | ⟨hζ, hη⟩
  · exact IsLehmerPair.cast_lehmerSeqInt _ _ _ _ k
  · rw [IsLehmerPair.cast_lehmerSeqInt ζ η _ _ k, hζ, hη, lehmerSeqComplex_comm]

/-- Strict dominant scaled root bound $|\alpha / \sqrt{\gcd(a_1^2, a_2)}| > 1$ for nonzero
integers $a_1, a_2$ and complex roots $\alpha, \beta$ satisfying $\alpha + \beta = a_1$,
$\alpha \beta = -a_2$, $|\beta| \le |\alpha|$, and $(\alpha / \beta)^m \ne 1$ for all
$m \ge 1$. -/
theorem one_lt_norm_div_sqrt_binaryRecGcd {a₁ a₂ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnorm : ‖β‖ ≤ ‖α‖) (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) :
    1 < ‖α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ)‖ := by
  have : IsLehmerPair
      (α / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))
      (β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))
      (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
      (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) :=
    isLehmerPair_div_sqrt_gcd ha₁ ha₂ hsum hprod hnorm hnotroot
  exact IsLehmerPair.one_lt_norm_zeta
    (β / (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ))
    (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
    (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ))

/-- Odd-index scaling relation $u_k = b^{(k - 1) / 2} u_1 \widetilde{u}_k$ for odd $k$, where
$b = \gcd(a_1^2, a_2)$, $a_1, a_2 \in \mathbb{Z}$ are nonzero, $u_1 \in \mathbb{Z}$, and
$\alpha, \beta \in \mathbb{C}$ satisfy $\alpha + \beta = a_1$, $\alpha \beta = -a_2$, and
$(\alpha / \beta)^m \ne 1$ for all $m \ge 1$. -/
theorem homBinaryRec_eq_lehmerSeqInt_of_odd {a₁ a₂ u₁ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) {k : ℕ} (hk : Odd k) :
    homBinaryRec a₁ a₂ u₁ k =
      (Int.gcd (a₁ ^ 2) a₂ : ℤ) ^ ((k - 1) / 2) * u₁ *
        lehmerSeqInt (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
          (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) k := by
  obtain ⟨r, rfl⟩ := hk
  rw [show (2 * r + 1 - 1) / 2 = r by omega]
  set s : ℂ := (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ)
  set ζ : ℂ := α / s
  set η : ℂ := β / s
  have hs_ne : s ≠ 0 := sqrt_binaryRecGcd_ne_zero ha₁ a₂
  have hs_sq : s ^ 2 = (Int.gcd (a₁ ^ 2) a₂ : ℂ) := sq_sqrt_binaryRecGcd a₁ a₂
  have hα : α = s * ζ := (mul_div_cancel₀ α hs_ne).symm
  have hβ : β = s * η := (mul_div_cancel₀ β hs_ne).symm
  have hsub : ζ - η ≠ 0 := scaled_charRoots_sub_ne_zero ha₁ ha₂ hprod hnotroot
  have hcast :
      (lehmerSeqInt (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
          (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) (2 * r + 1) : ℂ) =
        lehmerSeqComplex ζ η (2 * r + 1) :=
    cast_scaled_lehmerSeqInt ha₁ ha₂ hsum hprod hnotroot (2 * r + 1)
  apply Int.cast_injective (α := ℂ)
  have hmap := homBinaryRec_map (Int.castRingHom ℂ) a₁ a₂ u₁ (2 * r + 1)
  simp only [eq_intCast] at hmap
  rw [hmap, homBinaryRec_binet hsum hprod (Int.cast_ne_zero.mpr ha₂) hnotroot (2 * r + 1),
    hα, hβ]
  push_cast
  rw [hcast, lehmerSeqComplex_of_odd ζ η ⟨r, rfl⟩, ← hs_sq]
  generalize ζ = Z, η = E at hsub ⊢
  field_simp [hs_ne, hsub]
  ring

/-- Even-index scaling relation $u_k = a_1 b^{k / 2 - 1} u_1 \widetilde{u}_k$ for even $k \ge 1$,
where $b = \gcd(a_1^2, a_2)$, $a_1, a_2 \in \mathbb{Z}$ are nonzero, $u_1 \in \mathbb{Z}$, and
$\alpha, \beta \in \mathbb{C}$ satisfy $\alpha + \beta = a_1$, $\alpha \beta = -a_2$, and
$(\alpha / \beta)^m \ne 1$ for all $m \ge 1$. -/
theorem homBinaryRec_eq_lehmerSeqInt_of_even {a₁ a₂ u₁ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1)
    {k : ℕ} (hk_pos : 1 ≤ k) (hk : Even k) :
    homBinaryRec a₁ a₂ u₁ k =
      a₁ * (Int.gcd (a₁ ^ 2) a₂ : ℤ) ^ (k / 2 - 1) * u₁ *
        lehmerSeqInt (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
          (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) k := by
  obtain ⟨r, hr⟩ := hk
  have hr_pos : 1 ≤ r := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
  have hk_eq : k = 2 * (m + 1) := by omega
  subst hk_eq
  rw [show 2 * (m + 1) / 2 - 1 = m by omega]
  set s : ℂ := (Real.sqrt (Int.gcd (a₁ ^ 2) a₂ : ℝ) : ℂ)
  set ζ : ℂ := α / s
  set η : ℂ := β / s
  have hs_ne : s ≠ 0 := sqrt_binaryRecGcd_ne_zero ha₁ a₂
  have hs_sq : s ^ 2 = (Int.gcd (a₁ ^ 2) a₂ : ℂ) := sq_sqrt_binaryRecGcd a₁ a₂
  have hα : α = s * ζ := (mul_div_cancel₀ α hs_ne).symm
  have hβ : β = s * η := (mul_div_cancel₀ β hs_ne).symm
  have hsub : ζ - η ≠ 0 := scaled_charRoots_sub_ne_zero ha₁ ha₂ hprod hnotroot
  have hadd : ζ + η ≠ 0 := by
    dsimp [ζ, η]
    rw [← add_div, hsum]
    exact div_ne_zero (Int.cast_ne_zero.mpr ha₁) hs_ne
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := by
    rw [show ζ ^ 2 - η ^ 2 = (ζ - η) * (ζ + η) by ring]
    exact mul_ne_zero hsub hadd
  have ha₁_eq : (a₁ : ℂ) = s * (ζ + η) := by
    dsimp [ζ, η]
    rw [← add_div, hsum, mul_div_cancel₀ _ hs_ne]
  have hcast :
      (lehmerSeqInt (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
          (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ)) (2 * (m + 1)) : ℂ) =
        lehmerSeqComplex ζ η (2 * (m + 1)) :=
    cast_scaled_lehmerSeqInt ha₁ ha₂ hsum hprod hnotroot (2 * (m + 1))
  apply Int.cast_injective (α := ℂ)
  have hmap := homBinaryRec_map (Int.castRingHom ℂ) a₁ a₂ u₁ (2 * (m + 1))
  simp only [eq_intCast] at hmap
  rw [hmap, homBinaryRec_binet hsum hprod (Int.cast_ne_zero.mpr ha₂) hnotroot (2 * (m + 1)),
    hα, hβ]
  push_cast
  rw [hcast, lehmerSeqComplex_of_even ζ η (even_two_mul (m + 1)), ha₁_eq, ← hs_sq]
  generalize ζ = Z, η = E at hsub hadd hsq ⊢
  field_simp [hs_ne, hsub, hadd, hsq]
  ring

end ScalingReduction

section ScalingLcmBound

/-- Positivity $\mathrm{lcm}(u_a : a \in A) \ge 1$ for any finite subset
$A \subseteq \{1, \dots, n\}$ when $a_2, u_1 \in \mathbb{Z}$ are nonzero and the complex
characteristic roots $\alpha, \beta$ satisfy $\alpha + \beta = a_1$, $\alpha \beta = -a_2$, and
$(\alpha / \beta)^m \ne 1$ for all $m \ge 1$. -/
theorem intFinsetLcm_homBinaryRec_pos {a₁ a₂ u₁ : ℤ} {α β : ℂ}
    (ha₂ : a₂ ≠ 0) (hu₁ : u₁ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) :
    1 ≤ intFinsetLcm A (homBinaryRec a₁ a₂ u₁) :=
  intFinsetLcm_pos fun _ ha ↦
    homBinaryRec_int_ne_zero ha₂ hu₁ hsum hprod hnotroot (Finset.mem_Icc.mp (hA ha)).1

/-- Positivity $\mathrm{lcm}(\widetilde{u}_a : a \in A) \ge 1$ for any finite subset
$A \subseteq \{1, \dots, n\}$ and Lehmer pair $(\zeta, \eta, c_1, c_2)$. -/
theorem intFinsetLcm_lehmerSeqInt_pos (ζ η : ℂ) {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    1 ≤ intFinsetLcm A (lehmerSeqInt c₁ c₂) :=
  intFinsetLcm_pos fun _ ha ↦
    IsLehmerPair.lehmerSeqInt_ne_zero ζ η (Finset.mem_Icc.mp (hA ha)).1

/-- Uniform linear logarithmic LCM comparison between an integer homogeneous binary recurrence
$(u_k)$ with nonzero parameters $(a_1, a_2, u_1)$ (whose complex characteristic roots
$\alpha, \beta$ satisfy $\alpha + \beta = a_1$, $\alpha \beta = -a_2$, and
$(\alpha / \beta)^m \ne 1$ for all $m \ge 1$) and its scaled integer Lehmer sequence
$(\widetilde{u}_k)$ with parameters $(a_1^2 / b, -a_2 / b)$, $b = \gcd(a_1^2, a_2)$: there exists
$C > 0$ such that
$|\log \mathrm{lcm}(u_a : a \in A) - \log \mathrm{lcm}(\widetilde{u}_a : a \in A)| \le C n$
for all $n \ge 0$ and $A \subseteq \{1, \dots, n\}$. -/
theorem exists_abs_log_intFinsetLcm_homBinaryRec_sub_le {a₁ a₂ u₁ : ℤ} {α β : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 n →
      |Real.log (intFinsetLcm A (homBinaryRec a₁ a₂ u₁) : ℝ) -
        Real.log (intFinsetLcm A (lehmerSeqInt
          (a₁ ^ 2 / (Int.gcd (a₁ ^ 2) a₂ : ℤ))
          (-a₂ / (Int.gcd (a₁ ^ 2) a₂ : ℤ))) : ℝ)| ≤ C * (n : ℝ) := by
  set b : ℕ := Int.gcd (a₁ ^ 2) a₂
  set c₁ : ℤ := a₁ ^ 2 / (b : ℤ)
  set c₂ : ℤ := -a₂ / (b : ℤ)
  obtain ⟨ζ, η, hLP, -⟩ := exists_isLehmerPair_div_sqrt_gcd ha₁ ha₂ hsum hprod hnotroot
  have : IsLehmerPair ζ η c₁ c₂ := hLP
  have hb_pos : 1 ≤ b := binaryRecGcd_pos ha₁ a₂
  have hK_pos : 1 ≤ a₁.natAbs * u₁.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr ha₁) (Int.natAbs_pos.mpr hu₁)
  let C : ℝ := Real.log ((a₁.natAbs * u₁.natAbs : ℕ) : ℝ) + Real.log (b : ℝ) + 1
  have hlogK_nonneg : 0 ≤ Real.log ((a₁.natAbs * u₁.natAbs : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hK_pos)
  have hlogb_nonneg : 0 ≤ Real.log (b : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hb_pos)
  refine ⟨C, by dsimp [C]; linarith, fun n A hA ↦ ?_⟩
  by_cases hA_empty : A = ∅
  · subst hA_empty
    rw [intFinsetLcm_empty, intFinsetLcm_empty, Nat.cast_one, Real.log_one, sub_self, abs_zero]
    have hC_nonneg : 0 ≤ C := by dsimp [C]; linarith
    positivity
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp (hA ha₀)).2.trans' (Finset.mem_Icc.mp (hA ha₀)).1
    set L := intFinsetLcm A (homBinaryRec a₁ a₂ u₁)
    set L' := intFinsetLcm A (lehmerSeqInt c₁ c₂)
    have hL_pos : 0 < L := intFinsetLcm_homBinaryRec_pos ha₂ hu₁ hsum hprod hnotroot hA
    have hL'_pos : 0 < L' := intFinsetLcm_lehmerSeqInt_pos ζ η hA
    have hL'_dvd_L : L' ∣ L := by
      refine intFinsetLcm_dvd fun a ha ↦ ?_
      have ha_bounds := Finset.mem_Icc.mp (hA ha)
      have hdvd_int : lehmerSeqInt c₁ c₂ a ∣ homBinaryRec a₁ a₂ u₁ a := by
        rcases Nat.even_or_odd a with he | ho
        · rw [homBinaryRec_eq_lehmerSeqInt_of_even ha₁ ha₂ hsum hprod hnotroot ha_bounds.1 he]
          exact dvd_mul_left _ _
        · rw [homBinaryRec_eq_lehmerSeqInt_of_odd ha₁ ha₂ hsum hprod hnotroot ho]
          exact dvd_mul_left _ _
      exact (Int.natAbs_dvd_natAbs.mpr hdvd_int).trans (natAbs_dvd_intFinsetLcm ha)
    have hL_dvd_bound : L ∣ (a₁.natAbs * u₁.natAbs * b ^ n) * L' := by
      refine intFinsetLcm_dvd fun a ha ↦ ?_
      have ha_bounds := Finset.mem_Icc.mp (hA ha)
      have hu'_dvd : (lehmerSeqInt c₁ c₂ a).natAbs ∣ L' := natAbs_dvd_intFinsetLcm ha
      rcases Nat.even_or_odd a with he | ho
      · rw [homBinaryRec_eq_lehmerSeqInt_of_even ha₁ ha₂ hsum hprod hnotroot ha_bounds.1 he,
          Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpow_dvd : b ^ (a / 2 - 1) ∣ b ^ n := Nat.pow_dvd_pow b (by omega)
        have hcoeff_dvd : a₁.natAbs * b ^ (a / 2 - 1) * u₁.natAbs ∣
            a₁.natAbs * u₁.natAbs * b ^ n := by
          rw [mul_right_comm a₁.natAbs (b ^ (a / 2 - 1)) u₁.natAbs]
          exact Nat.mul_dvd_mul_left (a₁.natAbs * u₁.natAbs) hpow_dvd
        exact Nat.mul_dvd_mul hcoeff_dvd hu'_dvd
      · rw [homBinaryRec_eq_lehmerSeqInt_of_odd ha₁ ha₂ hsum hprod hnotroot ho,
          Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpow_dvd : b ^ ((a - 1) / 2) ∣ b ^ n := Nat.pow_dvd_pow b (by omega)
        have hcoeff_dvd : b ^ ((a - 1) / 2) * u₁.natAbs ∣ a₁.natAbs * u₁.natAbs * b ^ n := by
          refine dvd_trans (Nat.mul_dvd_mul hpow_dvd (dvd_refl u₁.natAbs)) ?_
          exact ⟨a₁.natAbs, by ring⟩
        exact Nat.mul_dvd_mul hcoeff_dvd hu'_dvd
    have hL'_le_L : (L' : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hL_pos hL'_dvd_L
    have hM_pos : 0 < (a₁.natAbs * u₁.natAbs * b ^ n) * L' :=
      Nat.mul_pos (Nat.mul_pos hK_pos (Nat.pow_pos hb_pos)) hL'_pos
    have hL_le_M : (L : ℝ) ≤ ((a₁.natAbs * u₁.natAbs : ℕ) : ℝ) * (b : ℝ) ^ n * (L' : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hM_pos hL_dvd_bound
    have hlog_ge : Real.log (L' : ℝ) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hL'_pos) hL'_le_L
    have hlog_le : Real.log (L : ℝ) ≤
        Real.log ((a₁.natAbs * u₁.natAbs : ℕ) : ℝ) + (n : ℝ) * Real.log (b : ℝ) +
          Real.log (L' : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hL_pos) hL_le_M
      have hK_rpos : (0 : ℝ) < ((a₁.natAbs * u₁.natAbs : ℕ) : ℝ) := by exact_mod_cast hK_pos
      have hb_rpos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb_pos) n
      have hL'_rpos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'_pos
      rw [Real.log_mul (mul_ne_zero hK_rpos.ne' hb_rpos.ne') hL'_rpos.ne',
        Real.log_mul hK_rpos.ne' hb_rpos.ne', Real.log_pow] at h1
      exact h1
    rw [abs_of_nonneg (sub_nonneg.mpr hlog_ge)]
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    dsimp [C]
    nlinarith

end ScalingLcmBound
