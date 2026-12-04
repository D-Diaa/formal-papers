module

public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Shtarkov Minimax Redundancy and Normalized Maximum Likelihood

Shtarkov's minimax redundancy theorem, the normalized maximum likelihood (NML) universal coding
distribution, Kraft-sum optimality and uniqueness of the NML code length, expected log-ratio
decomposition in terms of Kullback–Leibler divergence, and the min-entropy characterization on
finite alphabets.

## Main declarations

- `InformationTheory.shtarkovSum`, `InformationTheory.minimaxRedundancy`,
  `InformationTheory.nmlWeight`, `InformationTheory.nmlPMF`.
- `InformationTheory.shtarkovSum_def`, `InformationTheory.shtarkovSum_nonneg`,
  `InformationTheory.shtarkovSum_pos`, `InformationTheory.minimaxRedundancy_def`,
  `InformationTheory.nmlWeight_def`, `InformationTheory.nmlWeight_apply`,
  `InformationTheory.nmlWeight_nonneg`, `InformationTheory.nmlWeight_pos`,
  `InformationTheory.nmlWeight_le_one`, `InformationTheory.sum_nmlWeight`,
  `InformationTheory.nmlWeight_eq_exp_neg_minimaxRedundancy_mul`,
  `InformationTheory.nmlPMF_apply`, `InformationTheory.toReal_nmlPMF_apply`,
  `InformationTheory.support_nmlPMF`.
- `InformationTheory.minimaxRedundancy_le_max_redundancy`,
  `InformationTheory.nml_achieves_minimaxRedundancy`,
  `InformationTheory.nml_unique_minimaxRedundancy`.
- `InformationTheory.discreteKLDiv_eq_zero_iff_of_sum_eq_one`,
  `InformationTheory.expected_log_ratio_eq_minimaxRedundancy_sub_klDiv`,
  `InformationTheory.expected_log_ratio_le_minimaxRedundancy`,
  `InformationTheory.expected_log_ratio_eq_minimaxRedundancy_iff`,
  `InformationTheory.minimaxRedundancy_eq_neg_log_sup_nmlWeight`,
  `InformationTheory.exists_bool_minimaxRedundancy_eq_log_two`.
-/

public section

open scoped BigOperators ENNReal

namespace InformationTheory

section DefinitionsAndBasicAPI

variable {X : Type*}

/-- Shtarkov normalizing sum $C(\hat{p}) = \sum_{x \in X} \hat{p}(x)$ of a non-negative
likelihood envelope $\hat{p} : X \to \mathbb{R}$ on a finite sample space $X$. -/
@[expose]
noncomputable def shtarkovSum [Fintype X] (pHat : X → ℝ) : ℝ :=
  ∑ x, pHat x

/-- Definitional unfolding of `shtarkovSum`. -/
theorem shtarkovSum_def [Fintype X] (pHat : X → ℝ) :
    shtarkovSum pHat = ∑ x, pHat x := rfl

/-- The Shtarkov sum of a non-negative function is non-negative. -/
theorem shtarkovSum_nonneg [Fintype X] {pHat : X → ℝ} (hp : ∀ x, 0 ≤ pHat x) :
    0 ≤ shtarkovSum pHat :=
  Finset.sum_nonneg fun x _ ↦ hp x

/-- The Shtarkov sum of a non-negative function with at least one strictly positive value is
strictly positive. -/
theorem shtarkovSum_pos [Fintype X] {pHat : X → ℝ} (hp : ∀ x, 0 ≤ pHat x)
    (hpos : ∃ x, 0 < pHat x) : 0 < shtarkovSum pHat := by
  obtain ⟨x₀, hx₀⟩ := hpos
  exact lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun x _ ↦ hp x) (Finset.mem_univ x₀))

/-- Shtarkov minimax redundancy $R^*(\hat{p}) = \log \sum_{x \in X} \hat{p}(x)$ on a finite
sample space $X$. -/
@[expose]
noncomputable def minimaxRedundancy [Fintype X] (pHat : X → ℝ) : ℝ :=
  Real.log (shtarkovSum pHat)

/-- Definitional unfolding of `minimaxRedundancy`. -/
theorem minimaxRedundancy_def [Fintype X] (pHat : X → ℝ) :
    minimaxRedundancy pHat = Real.log (shtarkovSum pHat) := rfl

/-- Normalized maximum likelihood (NML) probability weight
$q_{\mathrm{NML}}(x) = \hat{p}(x) / \sum_{y \in X} \hat{p}(y)$ on a finite sample space $X$. -/
@[expose]
noncomputable def nmlWeight [Fintype X] (pHat : X → ℝ) (x : X) : ℝ :=
  pHat x / shtarkovSum pHat

/-- Function-level definitional unfolding of `nmlWeight`. -/
theorem nmlWeight_def [Fintype X] (pHat : X → ℝ) :
    nmlWeight pHat = fun x ↦ pHat x / shtarkovSum pHat := rfl

/-- Pointwise evaluation of `nmlWeight`. -/
@[simp, grind =]
theorem nmlWeight_apply [Fintype X] (pHat : X → ℝ) (x : X) :
    nmlWeight pHat x = pHat x / shtarkovSum pHat := rfl

/-- Every NML weight of a non-negative likelihood envelope is non-negative. -/
theorem nmlWeight_nonneg [Fintype X] {pHat : X → ℝ} (hp : ∀ x, 0 ≤ pHat x) (x : X) :
    0 ≤ nmlWeight pHat x :=
  div_nonneg (hp x) (shtarkovSum_nonneg hp)

/-- At any point where `0 < pHat x`, the NML weight of a non-negative envelope is strictly
positive. -/
theorem nmlWeight_pos [Fintype X] {pHat : X → ℝ} (hp : ∀ x, 0 ≤ pHat x) {x : X}
    (hx : 0 < pHat x) : 0 < nmlWeight pHat x :=
  div_pos hx (shtarkovSum_pos hp ⟨x, hx⟩)

/-- Every NML weight of a non-negative likelihood envelope is at most `1`. -/
theorem nmlWeight_le_one [Fintype X] {pHat : X → ℝ} (hp : ∀ x, 0 ≤ pHat x) (x : X) :
    nmlWeight pHat x ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (fun y _ ↦ hp y) (Finset.mem_univ x))
    (shtarkovSum_nonneg hp)

/-- The NML weights sum to `1` whenever the Shtarkov sum is nonzero. -/
theorem sum_nmlWeight [Fintype X] {pHat : X → ℝ} (hsum : shtarkovSum pHat ≠ 0) :
    ∑ x, nmlWeight pHat x = 1 := by
  simp_rw [nmlWeight_apply, ← Finset.sum_div, ← shtarkovSum_def]
  exact div_self hsum

/-- Exponential-redundancy factorization $q_{\mathrm{NML}}(x) = e^{-R^*(\hat{p})} \hat{p}(x)$
whenever $C(\hat{p}) > 0$. -/
theorem nmlWeight_eq_exp_neg_minimaxRedundancy_mul [Fintype X] {pHat : X → ℝ}
    (hsum : 0 < shtarkovSum pHat) (x : X) :
    nmlWeight pHat x = Real.exp (-minimaxRedundancy pHat) * pHat x := by
  rw [nmlWeight_apply, minimaxRedundancy_def, Real.exp_neg, Real.exp_log hsum, inv_mul_eq_div]

/-- Normalized maximum likelihood probability mass function on a finite sample space `X` for a
non-negative likelihood envelope `pHat` with `0 < shtarkovSum pHat`. -/
@[expose]
noncomputable def nmlPMF [Fintype X] (pHat : X → ℝ) (hp : ∀ x, 0 ≤ pHat x)
    (hsum : 0 < shtarkovSum pHat) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (nmlWeight pHat x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ nmlWeight_nonneg hp x,
      sum_nmlWeight hsum.ne', ENNReal.ofReal_one])

/-- Pointwise evaluation of `nmlPMF`. -/
@[simp, grind =]
theorem nmlPMF_apply [Fintype X] (pHat : X → ℝ) (hp : ∀ x, 0 ≤ pHat x)
    (hsum : 0 < shtarkovSum pHat) (x : X) :
    nmlPMF pHat hp hsum x = ENNReal.ofReal (nmlWeight pHat x) := rfl

/-- Real-valued probability mass of `nmlPMF` at `x`. -/
theorem toReal_nmlPMF_apply [Fintype X] (pHat : X → ℝ) (hp : ∀ x, 0 ≤ pHat x)
    (hsum : 0 < shtarkovSum pHat) (x : X) :
    (nmlPMF pHat hp hsum x).toReal = nmlWeight pHat x :=
  ENNReal.toReal_ofReal (nmlWeight_nonneg hp x)

/-- The support of `nmlPMF pHat hp hsum` is `{x | 0 < pHat x}`. -/
@[simp]
theorem support_nmlPMF [Fintype X] (pHat : X → ℝ) (hp : ∀ x, 0 ≤ pHat x)
    (hsum : 0 < shtarkovSum pHat) :
    (nmlPMF pHat hp hsum).support = {x | 0 < pHat x} := by
  ext x
  simp only [PMF.mem_support_iff, nmlPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    Set.mem_ofPred_eq]
  exact ⟨fun hw ↦ by
      by_contra hle
      have hx0 : pHat x = 0 := le_antisymm (not_lt.1 hle) (hp x)
      simp [hx0] at hw,
    fun hx ↦ nmlWeight_pos hp hx⟩

end DefinitionsAndBasicAPI

section ShtarkovMinimax

variable {X : Type*}

/-- **Shtarkov minimax lower bound**: for any Kraft-valid code length function
$E : X \to \mathbb{R}$ satisfying $\sum_{x \in X} e^{-E(x)} \le 1$ and any non-negative
likelihood envelope $\hat{p}$ with $C(\hat{p}) > 0$, there exists $x \in X$ with $\hat{p}(x) > 0$
whose pointwise redundancy $E(x) + \log \hat{p}(x)$ is at least the Shtarkov minimax redundancy
$R^*(\hat{p})$. -/
theorem minimaxRedundancy_le_max_redundancy [Fintype X] [Nonempty X]
    {pHat E : X → ℝ} (hp : ∀ x, 0 ≤ pHat x) (hsum : 0 < shtarkovSum pHat)
    (hkraft : ∑ x, Real.exp (-E x) ≤ 1) :
    ∃ x : X, 0 < pHat x ∧ minimaxRedundancy pHat ≤ E x + Real.log (pHat x) := by
  by_contra hnot
  push Not at hnot
  have hlt : ∀ x ∈ Finset.univ, nmlWeight pHat x < Real.exp (-E x) := fun x _ ↦ by
    rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
    · rw [nmlWeight_apply, ← hx0, zero_div]
      exact Real.exp_pos (-E x)
    · have hred := hnot x hx_pos
      rw [nmlWeight_eq_exp_neg_minimaxRedundancy_mul hsum x]
      have hexp_lt :
          Real.exp (-minimaxRedundancy pHat) < Real.exp (-(E x + Real.log (pHat x))) :=
        Real.exp_lt_exp.2 (neg_lt_neg hred)
      calc Real.exp (-minimaxRedundancy pHat) * pHat x
          < Real.exp (-(E x + Real.log (pHat x))) * pHat x :=
            mul_lt_mul_of_pos_right hexp_lt hx_pos
        _ = Real.exp (-E x) := by
            rw [neg_add, Real.exp_add, mul_assoc, Real.exp_neg (Real.log (pHat x)),
              Real.exp_log hx_pos, inv_mul_cancel₀ hx_pos.ne', mul_one]
  have hsum_lt : ∑ x, nmlWeight pHat x < ∑ x, Real.exp (-E x) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
  rw [sum_nmlWeight hsum.ne'] at hsum_lt
  linarith

/-- **NML minimax achievability and equalizer property**: when $\hat{p}(x) > 0$ for every
$x \in X$ on a nonempty finite space $X$, the NML code length $E_{\mathrm{NML}}(x) =
-\log q_{\mathrm{NML}}(x)$ has Kraft sum equal to $1$ and constant pointwise redundancy
$E_{\mathrm{NML}}(x) + \log \hat{p}(x) = R^*(\hat{p})$ for all $x \in X$. -/
theorem nml_achieves_minimaxRedundancy [Fintype X] [Nonempty X]
    {pHat : X → ℝ} (hp : ∀ x, 0 < pHat x) :
    (∑ x, Real.exp (-(-Real.log (nmlWeight pHat x)))) = 1 ∧
      ∀ x : X, -Real.log (nmlWeight pHat x) + Real.log (pHat x) = minimaxRedundancy pHat := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hp_nn : ∀ x, 0 ≤ pHat x := fun x ↦ (hp x).le
  have hsum : 0 < shtarkovSum pHat := shtarkovSum_pos hp_nn ⟨x₀, hp x₀⟩
  have hw_pos : ∀ x, 0 < nmlWeight pHat x := fun x ↦ nmlWeight_pos hp_nn (hp x)
  refine ⟨?_, fun x ↦ ?_⟩
  · simp_rw [neg_neg, fun x ↦ Real.exp_log (hw_pos x)]
    exact sum_nmlWeight hsum.ne'
  · rw [nmlWeight_apply, Real.log_div (hp x).ne' hsum.ne', minimaxRedundancy_def]
    ring

/-- **Uniqueness of the NML minimax code length**: when $\hat{p}(x) > 0$ for all $x \in X$, any
Kraft-valid code length $E : X \to \mathbb{R}$ ($\sum_x e^{-E(x)} \le 1$) whose pointwise
redundancy $E(x) + \log \hat{p}(x)$ never exceeds $R^*(\hat{p})$ must equal
$-\log q_{\mathrm{NML}}(x)$ everywhere. -/
theorem nml_unique_minimaxRedundancy [Fintype X]
    {pHat E : X → ℝ} (hp : ∀ x, 0 < pHat x)
    (hkraft : ∑ x, Real.exp (-E x) ≤ 1)
    (hmax : ∀ x, E x + Real.log (pHat x) ≤ minimaxRedundancy pHat) :
    ∀ x, E x = -Real.log (nmlWeight pHat x) := by
  intro x
  have hp_nn : ∀ y, 0 ≤ pHat y := fun y ↦ (hp y).le
  have hsum : 0 < shtarkovSum pHat := shtarkovSum_pos hp_nn ⟨x, hp x⟩
  have hle : ∀ y ∈ Finset.univ, nmlWeight pHat y ≤ Real.exp (-E y) := fun y _ ↦ by
    rw [nmlWeight_eq_exp_neg_minimaxRedundancy_mul hsum y]
    have hexp_le :
        Real.exp (-minimaxRedundancy pHat) ≤ Real.exp (-(E y + Real.log (pHat y))) :=
      Real.exp_le_exp.2 (neg_le_neg (hmax y))
    calc Real.exp (-minimaxRedundancy pHat) * pHat y
        ≤ Real.exp (-(E y + Real.log (pHat y))) * pHat y :=
          mul_le_mul_of_nonneg_right hexp_le (hp y).le
      _ = Real.exp (-E y) := by
          rw [neg_add, Real.exp_add, mul_assoc, Real.exp_neg (Real.log (pHat y)),
            Real.exp_log (hp y), inv_mul_cancel₀ (hp y).ne', mul_one]
  have hsum_eq : ∑ y, nmlWeight pHat y = ∑ y, Real.exp (-E y) :=
    le_antisymm (Finset.sum_le_sum hle) (hkraft.trans_eq (sum_nmlWeight hsum.ne').symm)
  have hpoint := (Finset.sum_eq_sum_iff_of_le hle).1 hsum_eq x (Finset.mem_univ x)
  have hlog := congrArg Real.log hpoint
  rw [Real.log_exp] at hlog
  linarith

end ShtarkovMinimax

section ExpectedRedundancyAndMinEntropy

variable {X : Type*}

private lemma nonempty_of_sum_eq_one [Fintype X] {p : X → ℝ} (hp₁ : ∑ x, p x = 1) :
    Nonempty X := by
  by_contra hemp
  have : IsEmpty X := not_nonempty_iff.1 hemp
  simp at hp₁

private lemma discreteKL_summand_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) :
    u * Real.log (u / v) - (u - v) = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; by_cases hu0 : u = 0 <;> simp [hu0]⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_mul, zero_sub, neg_eq_zero] at h
    exact h.symm
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu_pos.ne'))
    have hlog_eq : Real.log (v / u) = v / u - 1 := by
      rw [Real.log_div hv_pos.ne' hu_pos.ne']
      have h1 : u * Real.log (u / v) = u - v := sub_eq_zero.1 h
      have h2 : Real.log (u / v) = 1 - v / u := by
        calc Real.log (u / v) = (u * Real.log (u / v)) / u := by field_simp [hu_pos.ne']
          _ = (u - v) / u := by rw [h1]
          _ = 1 - v / u := by field_simp [hu_pos.ne']
      rw [Real.log_div hu_pos.ne' hv_pos.ne'] at h2
      linarith
    have hvu1 : v / u = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (div_pos hv_pos hu_pos) hne).ne hlog_eq
    exact (div_eq_one_iff_eq hu_pos.ne').1 hvu1 |>.symm

private lemma discreteKL_summand_nonneg' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) :
    0 ≤ u * Real.log (u / v) - (u - v) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [hv]
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu_pos.ne'))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [Real.log_div hu_pos.ne' hv_pos.ne']
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

/-- **Equality in Gibbs' inequality on the simplex**: for probability distributions $p, q$ on a
finite space $X$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, $D(p \Vert q) = 0$ if and
only if $p = q$. -/
theorem discreteKLDiv_eq_zero_iff_of_sum_eq_one [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ funext fun x ↦ ?_, fun h ↦ by subst h; exact discreteKLDiv_self p⟩
  have hsum0 : ∑ y : X, (p y * Real.log (p y / q y) - (p y - q y)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hkl, hp₁, hq₁,
      sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    discreteKL_summand_nonneg' (hp₀ y) (hq₀ y) (hsupp y)).1 hsum0
  exact (discreteKL_summand_eq_zero_iff (hp₀ x) (hq₀ x) (hsupp x)).1 (hall x (Finset.mem_univ x))

/-- **Expected log-ratio KL decomposition**: for any probability distribution $p$ on a finite
sample space $X$ and any strictly positive likelihood envelope $\hat{p} : X \to \mathbb{R}$,
$\sum_{x \in X} p(x) \log(\hat{p}(x) / p(x)) = R^*(\hat{p}) - D(p \Vert q_{\mathrm{NML}})$. -/
theorem expected_log_ratio_eq_minimaxRedundancy_sub_klDiv [Fintype X]
    {p pHat : X → ℝ} (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hpHat : ∀ x, 0 < pHat x) :
    ∑ x, p x * Real.log (pHat x / p x) =
      minimaxRedundancy pHat - discreteKLDiv p (nmlWeight pHat) := by
  obtain ⟨x₀⟩ := nonempty_of_sum_eq_one hp₁
  have hsum : 0 < shtarkovSum pHat := shtarkovSum_pos (fun x ↦ (hpHat x).le) ⟨x₀, hpHat x₀⟩
  rw [discreteKLDiv_eq_sum]
  have hadd : (∑ x, p x * Real.log (pHat x / p x)) +
      (∑ x, p x * Real.log (p x / nmlWeight pHat x)) = minimaxRedundancy pHat := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ x : X,
        p x * Real.log (pHat x / p x) + p x * Real.log (p x / nmlWeight pHat x) =
          p x * minimaxRedundancy pHat := fun x ↦ by
      rcases eq_or_lt_of_le (hp₀ x) with hx0 | hx_pos
      · simp [← hx0]
      · have hw_pos : 0 < nmlWeight pHat x := nmlWeight_pos (fun y ↦ (hpHat y).le) (hpHat x)
        rw [Real.log_div (hpHat x).ne' hx_pos.ne', Real.log_div hx_pos.ne' hw_pos.ne',
          nmlWeight_apply, Real.log_div (hpHat x).ne' hsum.ne', minimaxRedundancy_def]
        ring
    simp_rw [hterm, ← Finset.sum_mul, hp₁, one_mul]
  linarith

/-- **Expected log-ratio upper bound**: for any probability distribution $p$ on a finite sample
space $X$ and any strictly positive likelihood envelope $\hat{p} : X \to \mathbb{R}$,
$\sum_{x \in X} p(x) \log(\hat{p}(x) / p(x)) \le R^*(\hat{p})$. -/
theorem expected_log_ratio_le_minimaxRedundancy [Fintype X]
    {p pHat : X → ℝ} (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hpHat : ∀ x, 0 < pHat x) :
    ∑ x, p x * Real.log (pHat x / p x) ≤ minimaxRedundancy pHat := by
  obtain ⟨x₀⟩ := nonempty_of_sum_eq_one hp₁
  have hsum : 0 < shtarkovSum pHat := shtarkovSum_pos (fun x ↦ (hpHat x).le) ⟨x₀, hpHat x₀⟩
  have hw_nn : ∀ x, 0 ≤ nmlWeight pHat x := fun x ↦ nmlWeight_nonneg (fun y ↦ (hpHat y).le) x
  have hkl_nn : 0 ≤ discreteKLDiv p (nmlWeight pHat) :=
    discreteKLDiv_nonneg hp₀ hw_nn hp₁ (sum_nmlWeight hsum.ne') fun x hw0 ↦
      absurd hw0 (nmlWeight_pos (fun y ↦ (hpHat y).le) (hpHat x)).ne'
  rw [expected_log_ratio_eq_minimaxRedundancy_sub_klDiv hp₀ hp₁ hpHat]
  linarith

/-- **Achievability characterization for expected log-ratio**: for a probability distribution $p$
and strictly positive likelihood envelope $\hat{p}$ on a finite space $X$,
$\sum_{x \in X} p(x) \log(\hat{p}(x) / p(x)) = R^*(\hat{p})$ if and only if
$p = q_{\mathrm{NML}}$. -/
theorem expected_log_ratio_eq_minimaxRedundancy_iff [Fintype X]
    {p pHat : X → ℝ} (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hpHat : ∀ x, 0 < pHat x) :
    ∑ x, p x * Real.log (pHat x / p x) = minimaxRedundancy pHat ↔
      p = nmlWeight pHat := by
  obtain ⟨x₀⟩ := nonempty_of_sum_eq_one hp₁
  have hsum : 0 < shtarkovSum pHat := shtarkovSum_pos (fun x ↦ (hpHat x).le) ⟨x₀, hpHat x₀⟩
  have hw_nn : ∀ x, 0 ≤ nmlWeight pHat x := fun x ↦ nmlWeight_nonneg (fun y ↦ (hpHat y).le) x
  rw [expected_log_ratio_eq_minimaxRedundancy_sub_klDiv hp₀ hp₁ hpHat, sub_eq_self]
  exact discreteKLDiv_eq_zero_iff_of_sum_eq_one hp₀ hw_nn hp₁ (sum_nmlWeight hsum.ne') fun x hw0 ↦
    absurd hw0 (nmlWeight_pos (fun y ↦ (hpHat y).le) (hpHat x)).ne'

/-- **Min-entropy property of Shtarkov redundancy**: when $0 \le \hat{p}(x) \le 1$ for all
$x \in X$ and $\hat{p}(x_0) = 1$ for at least one $x_0 \in X$, the minimax redundancy equals the
Rényi min-entropy $-\log \max_{x \in X} q_{\mathrm{NML}}(x)$ of the NML distribution. -/
theorem minimaxRedundancy_eq_neg_log_sup_nmlWeight [Fintype X] [Nonempty X]
    {pHat : X → ℝ} (hp : ∀ x, 0 ≤ pHat x) (hp1 : ∀ x, pHat x ≤ 1)
    (hattain : ∃ x₀, pHat x₀ = 1) :
    minimaxRedundancy pHat =
      -Real.log (Finset.univ.sup' Finset.univ_nonempty (nmlWeight pHat)) := by
  obtain ⟨x₀, hx₀⟩ := hattain
  have hsum : 0 < shtarkovSum pHat := shtarkovSum_pos hp ⟨x₀, by linarith⟩
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (nmlWeight pHat) =
      (shtarkovSum pHat)⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty (nmlWeight pHat) fun x _ ↦ ?_
      rw [nmlWeight_apply, ← one_div]
      exact div_le_div_of_nonneg_right (hp1 x) hsum.le
    · calc (shtarkovSum pHat)⁻¹ = nmlWeight pHat x₀ := by
            rw [nmlWeight_apply, hx₀, one_div]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (nmlWeight pHat) :=
            Finset.le_sup' (nmlWeight pHat) (Finset.mem_univ x₀)
  rw [hsup_eq, Real.log_inv, neg_neg, minimaxRedundancy_def]

end ExpectedRedundancyAndMinEntropy

section Witnesses

/-- On `Bool`, the constant-`1` likelihood envelope (corresponding to the full simplex of
distributions on `Bool`) has Shtarkov sum `2` and minimax redundancy `Real.log 2 > 0`. -/
theorem exists_bool_minimaxRedundancy_eq_log_two :
    ∃ (pHat : Bool → ℝ), (∀ x, 0 < pHat x) ∧ 0 < minimaxRedundancy pHat ∧
      minimaxRedundancy pHat = Real.log 2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · rw [minimaxRedundancy_def, shtarkovSum_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    exact Real.log_pos (by norm_num)
  · rw [minimaxRedundancy_def, shtarkovSum_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

end Witnesses

end InformationTheory

end
