module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.BigOperators

/-!
# Large Deviations of Orbital Cylinder Frequencies on Countable-Alphabet Shifts

This module develops periodic orbital empirical frequencies of finite-length cylinder sets on
one-sided infinite sequence spaces $\alpha^{\mathbb{N}}$ over an arbitrary (possibly countable or
uncountable) alphabet $\alpha$, weighted by the product Bernoulli distribution induced by a
probability mass function $p \in \mathcal{P}(\alpha)$ (`PMF α`):

1. **Shift, periodic extensions, cylinders, and finite-word product weights**:
   `ProbabilityTheory.shift`, `ProbabilityTheory.periodicSeq`, `ProbabilityTheory.cylinder`,
   `ProbabilityTheory.prodWeightENN`, `ProbabilityTheory.prodWeight`, normalization
   `HasSum (prodWeight p) 1`, and disjoint-block factorization.
2. **Orbital empirical cylinder frequency**: `ProbabilityTheory.periodicCylinderFreq`, the
   empirical frequency $\frac{1}{n} \sum_{j=0}^{n-1} \mathbf{1}_{[u]}(\sigma^j(s_\infty))$ along
   the periodic extension $s_\infty$ of a finite word $s \in \alpha^n$, together with bounds in
   $[0, 1]$ and residue-index characterization.
3. **Exponential large deviation inequality under standard Lean axioms**:
   `ProbabilityTheory.exists_exp_bound_periodicCylinderFreq` and
   `ProbabilityTheory.exists_exp_bound_periodicCylinderFreq_subset`, proving that for every
   cylinder $[u]$ of length $k$ and every $\varepsilon > 0$, there exist $C > 0$ and $\eta > 0$
   such that the Bernoulli-weighted mass of words $s \in \alpha^n$ (or in any subset
   $\Lambda \subseteq \alpha^n$) whose periodic orbital frequency differs from $p^{\otimes k}([u])$
   by more than $\varepsilon$ is bounded above by $C e^{-\eta n}$ for all $n \ge 1$. The proof
   splits the orbit into non-wrapping residue classes modulo $k$ and applies Hoeffding's
   exponential moment bound to each disjoint block family.
4. **Concrete `[Nontrivial]` witnesses**: fair Bernoulli walk on `Bool` with explicit length-1 and
   length-2 cylinders exhibiting exact frequencies and large-deviation separation.

## Main declarations

- `ProbabilityTheory.shift`, `ProbabilityTheory.shift_def`, `ProbabilityTheory.shift_apply`,
  `ProbabilityTheory.shift_iterate_apply`.
- `ProbabilityTheory.periodicSeq`, `ProbabilityTheory.periodicSeq_def`,
  `ProbabilityTheory.periodicSeq_apply`, `ProbabilityTheory.shift_iterate_periodicSeq`.
- `ProbabilityTheory.cylinder`, `ProbabilityTheory.cylinder_def`,
  `ProbabilityTheory.mem_cylinder_iff`, `ProbabilityTheory.mem_cylinder_shift_periodicSeq_iff`.
- `ProbabilityTheory.prodWeightENN`, `ProbabilityTheory.prodWeight`,
  `ProbabilityTheory.prodWeight_def`, `ProbabilityTheory.prodWeight_nonneg`,
  `ProbabilityTheory.prodWeight_le_one`, `ProbabilityTheory.hasSum_prodWeightENN`,
  `ProbabilityTheory.hasSum_prodWeight`, `ProbabilityTheory.tsum_prodWeight_eq_one`,
  `ProbabilityTheory.summable_prodWeight`.
- `ProbabilityTheory.periodicCylinderFreq`, `ProbabilityTheory.periodicCylinderFreq_def`,
  `ProbabilityTheory.periodicCylinderFreq_nonneg`,
  `ProbabilityTheory.periodicCylinderFreq_le_one`.
- `ProbabilityTheory.bernoulliHoeffding_mgf_le`,
  `ProbabilityTheory.exists_exp_bound_periodicCylinderFreq`,
  `ProbabilityTheory.exists_exp_bound_periodicCylinderFreq_subset`.
- `ProbabilityTheory.fairBoolPMF`,
  `ProbabilityTheory.periodicCylinderFreq_fairBool_const_true`,
  `ProbabilityTheory.periodicCylinderFreq_fairBool_alt`.
-/

@[expose] public section

noncomputable section

open Finset Function Set
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Shift, Periodic Sequences, Cylinders, and Word Weights -/

section ShiftAndCylinders

variable {α : Type*}

/-- One-sided left shift `σ : (ℕ → α) → (ℕ → α)` defined by `(σ x) i = x (i + 1)`. -/
def shift (x : ℕ → α) : ℕ → α := fun i ↦ x (i + 1)

/-- Definitional unfolding of `ProbabilityTheory.shift`. -/
theorem shift_def (x : ℕ → α) : shift x = fun i ↦ x (i + 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.shift`. -/
@[simp, grind =]
theorem shift_apply (x : ℕ → α) (i : ℕ) : shift x i = x (i + 1) := rfl

/-- Iterated left shift evaluation: `(shift^[j] x) i = x (j + i)`. -/
@[simp, grind =]
theorem shift_iterate_apply (x : ℕ → α) (j i : ℕ) : (shift^[j] x) i = x (j + i) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply]
    congr 1; omega

/-- One-sided periodic infinite concatenation $s_\infty \in \alpha^{\mathbb{N}}$ of a nonempty
finite word $s : \mathrm{Fin}\ n \to \alpha$. -/
def periodicSeq {n : ℕ} (hn : 0 < n) (s : Fin n → α) : ℕ → α :=
  fun i ↦ s ⟨i % n, Nat.mod_lt i hn⟩

/-- Definitional unfolding of `ProbabilityTheory.periodicSeq`. -/
theorem periodicSeq_def {n : ℕ} (hn : 0 < n) (s : Fin n → α) :
    periodicSeq hn s = fun i ↦ s ⟨i % n, Nat.mod_lt i hn⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.periodicSeq`. -/
@[simp, grind =]
theorem periodicSeq_apply {n : ℕ} (hn : 0 < n) (s : Fin n → α) (i : ℕ) :
    periodicSeq hn s i = s ⟨i % n, Nat.mod_lt i hn⟩ := rfl

/-- Shifted evaluation of a periodic infinite word. -/
theorem shift_iterate_periodicSeq {n : ℕ} (hn : 0 < n) (s : Fin n → α) (j i : ℕ) :
    (shift^[j] (periodicSeq hn s)) i = s ⟨(j + i) % n, Nat.mod_lt _ hn⟩ := by
  rw [shift_iterate_apply, periodicSeq_apply]

/-- Cylinder set `[u] = {x : ℕ → α | ∀ i : Fin k, x i = u i}` determined by a finite word
`u : Fin k → α`. -/
def cylinder {k : ℕ} (u : Fin k → α) : Set (ℕ → α) :=
  {x : ℕ → α | ∀ i : Fin k, x i = u i}

/-- Definitional unfolding of `ProbabilityTheory.cylinder`. -/
theorem cylinder_def {k : ℕ} (u : Fin k → α) :
    cylinder u = {x : ℕ → α | ∀ i : Fin k, x i = u i} := rfl

/-- Membership characterization for `ProbabilityTheory.cylinder`. -/
@[simp, grind =]
theorem mem_cylinder_iff {k : ℕ} {u : Fin k → α} {x : ℕ → α} :
    x ∈ cylinder u ↔ ∀ i : Fin k, x i = u i := Iff.rfl

/-- Empty-length cylinder equals `Set.univ`. -/
@[simp]
theorem cylinder_zero (u : Fin 0 → α) : cylinder u = Set.univ := by
  ext x; simp

/-- Membership of a shifted periodic word in a cylinder set. -/
theorem mem_cylinder_shift_periodicSeq_iff {n k : ℕ} (hn : 0 < n) (s : Fin n → α)
    (u : Fin k → α) (j : ℕ) :
    (shift^[j] (periodicSeq hn s)) ∈ cylinder u ↔
      ∀ i : Fin k, s ⟨(j + i.1) % n, Nat.mod_lt _ hn⟩ = u i := by
  simp only [mem_cylinder_iff, shift_iterate_periodicSeq]

/-- Non-wrapping cylinder criterion: if `j + k ≤ n`, then `(shift^[j] (periodicSeq hn s)) ∈
cylinder u` depends only on the contiguous slice `i ↦ s ⟨j + i.1, ...⟩`. -/
theorem mem_cylinder_shift_periodicSeq_iff_of_add_le {n k : ℕ} (hn : 0 < n) (s : Fin n → α)
    (u : Fin k → α) {j : ℕ} (hj : j + k ≤ n) :
    (shift^[j] (periodicSeq hn s)) ∈ cylinder u ↔
      ∀ i : Fin k, s ⟨j + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 j) hj⟩ = u i := by
  rw [mem_cylinder_shift_periodicSeq_iff]
  refine forall_congr' fun i ↦ ?_
  have hlt : j + i.1 < n := lt_of_lt_of_le (Nat.add_lt_add_left i.2 j) hj
  simp [Nat.mod_eq_of_lt hlt]

end ShiftAndCylinders

section WordWeights

variable {α : Type*} (p : PMF α)

/-- Extended nonnegative Bernoulli product weight
$\prod_{i=0}^{n-1} p(s_i) \in \overline{\mathbb{R}}_{\ge 0}$ of a word $s : \mathrm{Fin}\ n \to
\alpha$. -/
def prodWeightENN {n : ℕ} (s : Fin n → α) : ℝ≥0∞ :=
  ∏ i : Fin n, p (s i)

/-- Real Bernoulli product weight $\prod_{i=0}^{n-1} p(s_i) \in \mathbb{R}$ of a word
$s : \mathrm{Fin}\ n \to \alpha$. -/
def prodWeight {n : ℕ} (s : Fin n → α) : ℝ :=
  ∏ i : Fin n, (p (s i)).toReal

/-- Definitional unfolding of `ProbabilityTheory.prodWeightENN`. -/
theorem prodWeightENN_def {n : ℕ} (s : Fin n → α) :
    prodWeightENN p s = ∏ i : Fin n, p (s i) := rfl

/-- Definitional unfolding of `ProbabilityTheory.prodWeight`. -/
theorem prodWeight_def {n : ℕ} (s : Fin n → α) :
    prodWeight p s = ∏ i : Fin n, (p (s i)).toReal := rfl

/-- `prodWeight` equals `(prodWeightENN).toReal`. -/
theorem prodWeight_eq_toReal_prodWeightENN {n : ℕ} (s : Fin n → α) :
    prodWeight p s = (prodWeightENN p s).toReal := by
  rw [prodWeight_def, prodWeightENN_def, ENNReal.toReal_prod]

/-- `prodWeight` is nonnegative. -/
theorem prodWeight_nonneg {n : ℕ} (s : Fin n → α) : 0 ≤ prodWeight p s :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `prodWeight` is at most `1`. -/
theorem prodWeight_le_one {n : ℕ} (s : Fin n → α) : prodWeight p s ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ ?_
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one (s i))

/-- `prodWeightENN` at length `0` equals `1`. -/
@[simp]
theorem prodWeightENN_zero (s : Fin 0 → α) : prodWeightENN p s = 1 := by
  simp [prodWeightENN_def]

/-- `prodWeight` at length `0` equals `1`. -/
@[simp]
theorem prodWeight_zero (s : Fin 0 → α) : prodWeight p s = 1 := by
  simp [prodWeight_def]

/-- Product weights `prodWeightENN p (n := n)` sum to `1` over `Fin n → α`. -/
theorem hasSum_prodWeightENN (n : ℕ) : HasSum (prodWeightENN p (n := n)) 1 := by
  induction n with
  | zero =>
    have h1 : prodWeightENN p (n := 0) default = 1 := prodWeightENN_zero p default
    exact h1 ▸ hasSum_unique (prodWeightENN p (n := 0))
  | succ n ih =>
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun s ↦ (s 0, Fin.tail s)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun s ↦ Fin.cons_self_tail s
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.hasSum_iff]
    have hmul : (prodWeightENN p (n := n + 1) ∘ e.symm) =
        fun q : α × (Fin n → α) ↦ p q.1 * prodWeightENN p q.2 := by
      funext ⟨a, t⟩
      simp [e, prodWeightENN_def, Fin.prod_univ_succ]
      rfl
    rw [hmul, CompleteLattice.summable.hasSum_iff, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih.tsum_eq, mul_one, p.tsum_coe]

/-- Real product weights `prodWeight p (n := n)` sum to `1` over `Fin n → α`. -/
theorem hasSum_prodWeight (n : ℕ) : HasSum (prodWeight p (n := n)) 1 := by
  have hne : ∑' s : Fin n → α, prodWeightENN p s ≠ ∞ := by
    rw [(hasSum_prodWeightENN p n).tsum_eq]
    exact ENNReal.one_ne_top
  have hsum : HasSum (fun s : Fin n → α ↦ (prodWeightENN p s).toReal)
      (∑' s : Fin n → α, (prodWeightENN p s).toReal) := ENNReal.hasSum_toReal hne
  have heq_fun : (fun s : Fin n → α ↦ (prodWeightENN p s).toReal) = prodWeight p :=
    funext fun s ↦ (prodWeight_eq_toReal_prodWeightENN p s).symm
  have heq_val : ∑' s : Fin n → α, (prodWeightENN p s).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun s ↦ by
      rw [prodWeightENN_def]; exact ENNReal.prod_ne_top fun i _ ↦ p.apply_ne_top (s i),
      (hasSum_prodWeightENN p n).tsum_eq, ENNReal.toReal_one]
  rw [heq_val] at hsum
  simpa only [heq_fun] using hsum

/-- Summability of `prodWeight p` over `Fin n → α`. -/
theorem summable_prodWeight (n : ℕ) : Summable (prodWeight p (n := n)) :=
  (hasSum_prodWeight p n).summable

/-- Total sum of `prodWeight p` over `Fin n → α` equals `1`. -/
@[simp]
theorem tsum_prodWeight_eq_one (n : ℕ) : ∑' s : Fin n → α, prodWeight p s = 1 :=
  (hasSum_prodWeight p n).tsum_eq

end WordWeights

section OrbitalFrequency

variable {α : Type*}

/-- The orbital empirical frequency of a cylinder set `[u]` along the periodic sequence
`periodicSeq hn s`:
$\frac{1}{n} \sum_{j=0}^{n-1} \mathbf{1}_{[u]}(\sigma^j(s_\infty))$. -/
def periodicCylinderFreq {n k : ℕ} (hn : 0 < n) (u : Fin k → α) (s : Fin n → α) : ℝ := by
  classical
  exact (n : ℝ)⁻¹ * ∑ j : Fin n, if (shift^[j.1] (periodicSeq hn s)) ∈ cylinder u then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.periodicCylinderFreq`. -/
theorem periodicCylinderFreq_def {n k : ℕ} (hn : 0 < n) (u : Fin k → α) (s : Fin n → α) :
    periodicCylinderFreq hn u s =
      (n : ℝ)⁻¹ * ∑ j : Fin n, Set.indicator (cylinder u) (fun _ ↦ (1 : ℝ))
        (shift^[j.1] (periodicSeq hn s)) := rfl

/-- Pointwise indicator-sum formula for `periodicCylinderFreq`. -/
theorem periodicCylinderFreq_eq_inv_mul_sum {n k : ℕ} (hn : 0 < n) (u : Fin k → α) (s : Fin n → α) :
    periodicCylinderFreq hn u s =
      (n : ℝ)⁻¹ * ∑ j : Fin n, Set.indicator (cylinder u) (fun _ ↦ (1 : ℝ))
        (shift^[j.1] (periodicSeq hn s)) := rfl

/-- `periodicCylinderFreq` is nonnegative. -/
theorem periodicCylinderFreq_nonneg {n k : ℕ} (hn : 0 < n) (u : Fin k → α) (s : Fin n → α) :
    0 ≤ periodicCylinderFreq hn u s := by
  classical
  rw [periodicCylinderFreq_eq_inv_mul_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ zero_le_one) _)

/-- `periodicCylinderFreq` is at most `1`. -/
theorem periodicCylinderFreq_le_one {n k : ℕ} (hn : 0 < n) (u : Fin k → α) (s : Fin n → α) :
    periodicCylinderFreq hn u s ≤ 1 := by
  rw [periodicCylinderFreq_eq_inv_mul_sum]
  have hsum : ∑ j : Fin n, Set.indicator (cylinder u) (fun _ ↦ (1 : ℝ))
      (shift^[j.1] (periodicSeq hn s)) ≤ n := by
    calc ∑ j : Fin n, Set.indicator (cylinder u) (fun _ ↦ (1 : ℝ))
          (shift^[j.1] (periodicSeq hn s))
        ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          by_cases h : shift^[j.1] (periodicSeq hn s) ∈ cylinder u <;> simp [h]
      _ = n := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [inv_mul_le_one₀ hn_pos]
  exact hsum

/-- For a length-`0` cylinder, `periodicCylinderFreq hn u s = 1`. -/
@[simp]
theorem periodicCylinderFreq_zero {n : ℕ} (hn : 0 < n) (u : Fin 0 → α) (s : Fin n → α) :
    periodicCylinderFreq hn u s = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [periodicCylinderFreq_eq_inv_mul_sum, hn0]

end OrbitalFrequency

section HoeffdingAndLargeDeviations

/-- **Bernoulli Hoeffding Lemma**: for `q ∈ [0, 1]` and any `t : ℝ`,
$q e^{t(1 - q)} + (1 - q) e^{-t q} \le e^{t^2 / 8}$. -/
theorem bernoulliHoeffding_mgf_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-(t * q)) ≤ Real.exp (t ^ 2 / 8) := by
  let φ : ℝ → ℝ := fun s ↦ q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (-(s * q))
  have hφ_pos (s : ℝ) : 0 < φ s := by
    have ha : 0 ≤ q * Real.exp (s * (1 - q)) := mul_nonneg hq0 (Real.exp_pos _).le
    have hb : 0 ≤ (1 - q) * Real.exp (-(s * q)) :=
      mul_nonneg (sub_nonneg.mpr hq1) (Real.exp_pos _).le
    by_cases hq_pos : q = 0
    · subst hq_pos; simp [φ]
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne hq0 (Ne.symm hq_pos)) (Real.exp_pos _)) hb
  let φ' : ℝ → ℝ := fun s ↦ (1 - q) * q * (Real.exp (s * (1 - q)) - Real.exp (-(s * q)))
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ q * Real.exp (x * (1 - q)))
        (q * (Real.exp (s * (1 - q)) * (1 - q))) s := by
      simpa [id] using ((hasDerivAt_id s).mul_const (1 - q)).exp.const_mul q
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - q) * Real.exp (-(x * q)))
        ((1 - q) * (Real.exp (-(s * q)) * (-q))) s := by
      simpa [id] using (((hasDerivAt_id s).mul_const q).neg).exp.const_mul (1 - q)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [φ']; ring
  have hφ'_deriv (s : ℝ) :
      HasDerivAt φ'
        ((1 - q) * q * ((1 - q) * Real.exp (s * (1 - q)) +
          q * Real.exp (-(s * q)))) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x * (1 - q)))
        (Real.exp (s * (1 - q)) * (1 - q)) s := by
      simpa [id] using ((hasDerivAt_id s).mul_const (1 - q)).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x * q)))
        (Real.exp (-(s * q)) * (-q)) s := by
      simpa [id] using (((hasDerivAt_id s).mul_const q).neg).exp
    refine ((h1.sub h2).const_mul ((1 - q) * q)).congr_deriv ?_
    ring
  let g : ℝ → ℝ := fun s ↦ Real.log (φ s)
  let g' : ℝ → ℝ := fun s ↦ φ' s / φ s
  have hg_deriv (s : ℝ) : HasDerivAt g (g' s) s := (hφ_deriv s).log (hφ_pos s).ne'
  have hg'_deriv (s : ℝ) :
      HasDerivAt g'
        (((1 - q) * q * ((1 - q) * Real.exp (s * (1 - q)) +
            q * Real.exp (-(s * q))) * φ s - φ' s * φ' s) / φ s ^ 2) s :=
    (hφ'_deriv s).div (hφ_deriv s) (hφ_pos s).ne'
  have hg''_le (s : ℝ) :
      ((1 - q) * q * ((1 - q) * Real.exp (s * (1 - q)) +
          q * Real.exp (-(s * q))) * φ s - φ' s * φ' s) / φ s ^ 2 ≤ 1 / 4 := by
    have hid :
        (1 - q) * q * ((1 - q) * Real.exp (s * (1 - q)) +
            q * Real.exp (-(s * q))) * φ s - φ' s * φ' s =
          q * (1 - q) * (Real.exp (s * (1 - q)) * Real.exp (-(s * q))) := by
      dsimp only [φ, φ']; ring
    rw [hid, div_le_iff₀ (sq_pos_of_pos (hφ_pos s))]
    have h4 : q * (1 - q) * (Real.exp (s * (1 - q)) * Real.exp (-(s * q))) =
        (q * Real.exp (s * (1 - q))) * ((1 - q) * Real.exp (-(s * q))) := by ring
    rw [h4]
    have hsq : 0 ≤ (q * Real.exp (s * (1 - q)) - (1 - q) * Real.exp (-(s * q))) ^ 2 := sq_nonneg _
    change (q * Real.exp (s * (1 - q))) * ((1 - q) * Real.exp (-(s * q))) ≤
      1 / 4 * (q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (-(s * q))) ^ 2
    linarith
  have hg0 : g 0 = 0 := by simp [g, φ]
  have hg'0 : g' 0 = 0 := by simp [g', φ']
  have hderiv_g' (s : ℝ) : deriv g' s ≤ 1 / 4 := by
    rw [(hg'_deriv s).deriv]; exact hg''_le s
  have hdiff_g' : Differentiable ℝ g' := fun s ↦ (hg'_deriv s).differentiableAt
  have hbound_pos (s : ℝ) (hs : 0 ≤ s) : g s ≤ s ^ 2 / 8 := by
    have hg'_bound : ∀ x ∈ Set.Icc 0 s, g' x ≤ x / 4 := by
      intro x hx
      have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 x)
        (hdiff_g'.continuous.continuousOn) (hdiff_g'.differentiableOn)
        (fun y _ ↦ hderiv_g' y) 0 (left_mem_Icc.mpr hx.1) x (right_mem_Icc.mpr hx.1) hx.1
      rw [hg'0, sub_zero, sub_zero] at hmvt
      linarith
    let u : ℝ → ℝ := fun x ↦ g x - x ^ 2 / 8
    have hu_anti : ∀ x ∈ interior (Set.Icc 0 s), deriv u x ≤ 0 := by
      intro x hx
      have hx' : x ∈ Set.Icc 0 s := interior_subset hx
      have hdu : HasDerivAt u (g' x - x / 4) x := by
        refine (hg_deriv x).sub ?_
        simpa [pow_two] using ((hasDerivAt_pow 2 x).div_const 8).congr_deriv (by ring)
      rw [hdu.deriv]
      linarith [hg'_bound x hx']
    have hu_diff : Differentiable ℝ u := fun x ↦
      ((hg_deriv x).differentiableAt).sub ((differentiableAt_pow 2).div_const 8)
    have hmvt2 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 s)
      (hu_diff.continuous.continuousOn) (hu_diff.differentiableOn) hu_anti
      0 (left_mem_Icc.mpr hs) s (right_mem_Icc.mpr hs) hs
    simp only [u, hg0, zero_pow two_ne_zero, zero_div, sub_zero, zero_mul] at hmvt2
    linarith
  have hbound_neg (s : ℝ) (hs : s ≤ 0) : g s ≤ s ^ 2 / 8 := by
    have hg'_bound : ∀ x ∈ Set.Icc s 0, x / 4 ≤ g' x := by
      intro x hx
      have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x 0)
        (hdiff_g'.continuous.continuousOn) (hdiff_g'.differentiableOn)
        (fun y _ ↦ hderiv_g' y) x (left_mem_Icc.mpr hx.2) 0 (right_mem_Icc.mpr hx.2) hx.2
      rw [hg'0, zero_sub, zero_sub] at hmvt
      linarith
    let u : ℝ → ℝ := fun x ↦ g x - x ^ 2 / 8
    have hu_mono : ∀ x ∈ interior (Set.Icc s 0), 0 ≤ deriv u x := by
      intro x hx
      have hx' : x ∈ Set.Icc s 0 := interior_subset hx
      have hdu : HasDerivAt u (g' x - x / 4) x := by
        refine (hg_deriv x).sub ?_
        simpa [pow_two] using ((hasDerivAt_pow 2 x).div_const 8).congr_deriv (by ring)
      rw [hdu.deriv]
      linarith [hg'_bound x hx']
    have hu_diff : Differentiable ℝ u := fun x ↦
      ((hg_deriv x).differentiableAt).sub ((differentiableAt_pow 2).div_const 8)
    have hmvt2 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc s 0)
      (hu_diff.continuous.continuousOn) (hu_diff.differentiableOn) hu_mono
      s (left_mem_Icc.mpr hs) 0 (right_mem_Icc.mpr hs) hs
    simp only [u, hg0, zero_pow two_ne_zero, zero_div, sub_zero, zero_mul] at hmvt2
    linarith
  have hlog : g t ≤ t ^ 2 / 8 := by
    rcases le_total 0 t with ht | ht
    · exact hbound_pos t ht
    · exact hbound_neg t ht
  rw [← Real.exp_le_exp, Real.exp_log (hφ_pos t)] at hlog
  exact hlog

/-- Product-of-`tsum` identity and summability for a finite family of nonnegative summable
real functions. -/
private lemma hasProd_tsum_pi {m : ℕ} {β : Type*}
    (f : Fin m → β → ℝ) (hf_nn : ∀ i b, 0 ≤ f i b) (hf_sum : ∀ i, Summable (f i)) :
    Summable (fun x : Fin m → β ↦ ∏ i : Fin m, f i (x i)) ∧
      (∑' x : Fin m → β, ∏ i : Fin m, f i (x i)) = ∏ i : Fin m, ∑' b : β, f i b := by
  induction m with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp [tsum_fintype]
  | succ m ih =>
    let e : (Fin (m + 1) → β) ≃ β × (Fin m → β) :=
      { toFun := fun x ↦ (x 0, Fin.tail x)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun _ ↦ rfl }
    have hsplit : (fun q : β × (Fin m → β) ↦ ∏ i : Fin (m + 1), f i (e.symm q i)) =
        fun q ↦ f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j) := by
      funext ⟨b, t⟩
      have h0 : e.symm (b, t) 0 = b := rfl
      have hsucc (j : Fin m) : e.symm (b, t) j.succ = t j := rfl
      rw [Fin.prod_univ_succ]
      simp_rw [h0, hsucc]
    obtain ⟨hs_tail, htsum_tail⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf_nn j.succ)
      (fun j ↦ hf_sum j.succ)
    have hnorm0 : Summable (fun b : β ↦ ‖f 0 b‖) := by
      simpa [Real.norm_of_nonneg (hf_nn 0 _)] using hf_sum 0
    have hnorm_tail : Summable (fun t : Fin m → β ↦ ‖∏ j : Fin m, f j.succ (t j)‖) := by
      refine hs_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hf_nn j.succ (t j))]
    have hs_prod :
        Summable (fun q : β × (Fin m → β) ↦ f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j)) :=
      summable_mul_of_summable_norm hnorm0 hnorm_tail
    have hs_full : Summable (fun x : Fin (m + 1) → β ↦ ∏ i : Fin (m + 1), f i (x i)) := by
      rw [← e.symm.summable_iff]
      change Summable (fun q : β × (Fin m → β) ↦ ∏ i : Fin (m + 1), f i (e.symm q i))
      rw [hsplit]
      exact hs_prod
    refine ⟨hs_full, ?_⟩
    rw [← Equiv.tsum_eq e.symm]
    change (∑' q : β × (Fin m → β), ∏ i : Fin (m + 1), f i (e.symm q i)) = _
    rw [hsplit, ← (hf_sum 0).tsum_mul_tsum hs_tail hs_prod, htsum_tail, Fin.prod_univ_succ]

/-- Product-of-`tsum` identity over a finite type `ι`. -/
private lemma hasSum_prodWeight_fintype {α : Type*} (p : PMF α) (ι : Type*) [Fintype ι] :
    HasSum (fun s : (ι → α) ↦ ∏ i : ι, (p (s i)).toReal) 1 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 : HasSum (prodWeight p (n := Fintype.card ι)) 1 := hasSum_prodWeight p (Fintype.card ι)
  let eqv : (ι → α) ≃ (Fin (Fintype.card ι) → α) := Equiv.piCongrLeft' (fun _ ↦ α) e
  have h2 : HasSum (prodWeight p (n := Fintype.card ι) ∘ eqv) 1 := eqv.hasSum_iff.mpr h1
  refine h2.congr_fun fun w ↦ ?_
  change (∏ i : ι, (p (w i)).toReal) = ∏ i : Fin (Fintype.card ι), (p (w (e.symm i))).toReal
  exact (Fintype.prod_equiv e.symm (fun i ↦ (p (w (e.symm i))).toReal)
    (fun i ↦ (p (w i)).toReal) fun _ ↦ rfl).symm

private lemma block_coord_lt_add {n k r m : ℕ} (_hrm : r + m * k ≤ n) (i : Fin m) (l : Fin k) :
    r + i.1 * k + l.1 < r + m * k := by
  have hi : i.1 + 1 ≤ m := i.2
  have h1 : i.1 * k + l.1 < m * k := by
    calc i.1 * k + l.1 < i.1 * k + k := Nat.add_lt_add_left l.2 _
      _ = (i.1 + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hi
  omega

private lemma block_coord_lt {n k r m : ℕ} (hrm : r + m * k ≤ n) (i : Fin m) (l : Fin k) :
    r + i.1 * k + l.1 < n :=
  lt_of_lt_of_le (block_coord_lt_add hrm i l) hrm

/-- Block coordinate equivalence `(Fin n → α) ≃ ((Fin m → (Fin k → α)) × (R → α))`. -/
private def blockSplitEquiv (α : Type*) {n k r m : ℕ} (hk : 0 < k) (hrm : r + m * k ≤ n) :
    (Fin n → α) ≃
      ((Fin m → (Fin k → α)) ×
        ({x : Fin n // ¬ (r ≤ x.1 ∧ x.1 < r + m * k)} → α)) where
  toFun s := (fun i l ↦ s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩, fun j ↦ s j.1)
  invFun q x :=
    if hx : r ≤ x.1 ∧ x.1 < r + m * k then
      q.1 ⟨(x.1 - r) / k, (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩
          ⟨(x.1 - r) % k, Nat.mod_lt _ hk⟩
    else q.2 ⟨x, hx⟩
  left_inv s := by
    funext x
    by_cases hx : r ≤ x.1 ∧ x.1 < r + m * k
    · dsimp only
      rw [dite_eq_left hx]
      congr 1
      ext
      change r + (x.1 - r) / k * k + (x.1 - r) % k = x.1
      have hdm := Nat.div_add_mod (x.1 - r) k
      rw [mul_comm] at hdm
      omega
    · dsimp only
      rw [dite_eq_right hx]
  right_inv q := by
    rcases q with ⟨blk, rst⟩
    ext
    · rename_i i l
      have hlt : r + i.1 * k + l.1 < r + m * k := block_coord_lt_add hrm i l
      have hx : r ≤ r + i.1 * k + l.1 ∧ r + i.1 * k + l.1 < r + m * k := ⟨by omega, hlt⟩
      dsimp only
      rw [dite_eq_left hx]
      have hsub : r + i.1 * k + l.1 - r = i.1 * k + l.1 := by omega
      have hi : (i.1 * k + l.1) / k = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt l.2, Nat.zero_add]
      have hl : (i.1 * k + l.1) % k = l.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
      have heq1 : (⟨(r + i.1 * k + l.1 - r) / k,
          (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩ : Fin m) = i := Fin.ext (by simp [hsub, hi])
      have heq2 : (⟨(r + i.1 * k + l.1 - r) % k, Nat.mod_lt _ hk⟩ : Fin k) = l :=
        Fin.ext (by simp [hsub, hl])
      rw [heq1, heq2]
    · rename_i j
      dsimp only
      rw [dite_eq_right j.2]

/-- Product weight decomposition under `blockSplitEquiv`. -/
private lemma prodWeight_blockSplitEquiv {α : Type*} (p : PMF α) {n k r m : ℕ}
    (hk : 0 < k) (hrm : r + m * k ≤ n) (s : Fin n → α) :
    prodWeight p s =
      (∏ i : Fin m, prodWeight p ((blockSplitEquiv α hk hrm s).1 i)) *
        ∏ j : {x : Fin n // ¬ (r ≤ x.1 ∧ x.1 < r + m * k)},
          (p ((blockSplitEquiv α hk hrm s).2 j)).toReal := by
  let P : Fin n → Prop := fun x ↦ r ≤ x.1 ∧ x.1 < r + m * k
  let B : Finset (Fin n) := Finset.univ.filter P
  let R : Finset (Fin n) := Finset.univ.filter (fun x ↦ ¬ P x)
  have hdisj : Disjoint B R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : B ∪ R = Finset.univ := Finset.filter_union_filter_not_eq P Finset.univ
  have hB_prod : (∏ x ∈ B, (p (s x)).toReal) =
      ∏ i : Fin m, prodWeight p ((blockSplitEquiv α hk hrm s).1 i) := by
    let φ : Fin m × Fin k ↪ Fin n :=
      { toFun := fun ⟨i, l⟩ ↦ ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩
        inj' := fun ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ h ↦ by
          simp only [Fin.mk.injEq] at h
          have hmul : i₁.1 * k + l₁.1 = i₂.1 * k + l₂.1 := by omega
          have hi : i₁.1 = i₂.1 := by
            have hdiv1 : (i₁.1 * k + l₁.1) / k = i₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt l₁.2, Nat.zero_add]
            have hdiv2 : (i₂.1 * k + l₂.1) / k = i₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt l₂.2, Nat.zero_add]
            rw [← hdiv1, hmul, hdiv2]
          have hl : l₁.1 = l₂.1 := by rw [hi] at hmul; omega
          exact Prod.ext (Fin.ext hi) (Fin.ext hl) }
    have hB_eq : B = Finset.univ.map φ := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, P]
      constructor
      · rintro ⟨hx1, hx2⟩
        have hdiv_lt : (x.1 - r) / k < m := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
        refine ⟨(⟨(x.1 - r) / k, hdiv_lt⟩, ⟨(x.1 - r) % k, Nat.mod_lt _ hk⟩), Fin.ext ?_⟩
        change r + (x.1 - r) / k * k + (x.1 - r) % k = x.1
        have hdm := Nat.div_add_mod (x.1 - r) k
        rw [mul_comm] at hdm
        omega
      · rintro ⟨⟨i, l⟩, rfl⟩
        exact ⟨by change r ≤ r + i.1 * k + l.1; omega, block_coord_lt_add hrm i l⟩
    rw [hB_eq, Finset.prod_map]
    change (∏ q : Fin m × Fin k, (p (s (φ q))).toReal) =
      ∏ i : Fin m, ∏ l : Fin k, (p (s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩)).toReal
    exact Fintype.prod_prod_type (fun q : Fin m × Fin k ↦ (p (s (φ q))).toReal)
  have hR_prod : (∏ x ∈ R, (p (s x)).toReal) =
      ∏ j : {x : Fin n // ¬ P x}, (p ((blockSplitEquiv α hk hrm s).2 j)).toReal := by
    let eR : {x : Fin n // ¬ P x} ≃ R :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.prod_attach R (fun x ↦ (p (s x)).toReal)]
    exact (Fintype.prod_equiv eR (fun j ↦ (p ((blockSplitEquiv α hk hrm s).2 j)).toReal)
      (fun x ↦ (p (s x.1)).toReal) fun _ ↦ rfl).symm
  rw [prodWeight_def]
  calc ∏ x : Fin n, (p (s x)).toReal
      = ∏ x ∈ B ∪ R, (p (s x)).toReal := by rw [hunion]
    _ = (∏ x ∈ B, (p (s x)).toReal) * (∏ x ∈ R, (p (s x)).toReal) := Finset.prod_union hdisj
    _ = _ := by rw [hB_prod, hR_prod]

private def singleBlockMGF {α : Type*} [DecidableEq α] (p : PMF α) {k : ℕ}
    (u : Fin k → α) (t : ℝ) (w : Fin k → α) : ℝ :=
  prodWeight p w * Real.exp (t * ((if w = u then (1 : ℝ) else 0) - prodWeight p u))

private lemma singleBlockMGF_nonneg {α : Type*} [DecidableEq α] (p : PMF α) {k : ℕ}
    (u : Fin k → α) (t : ℝ) (w : Fin k → α) : 0 ≤ singleBlockMGF p u t w :=
  mul_nonneg (prodWeight_nonneg p w) (Real.exp_pos _).le

private lemma summable_singleBlockMGF {α : Type*} [DecidableEq α] (p : PMF α) {k : ℕ}
    (u : Fin k → α) (t : ℝ) : Summable (singleBlockMGF p u t) := by
  set q : ℝ := prodWeight p u
  refine Summable.of_nonneg_of_le (singleBlockMGF_nonneg p u t) (fun w ↦ ?_)
    ((summable_prodWeight p k).mul_right (max (Real.exp (t * (1 - q))) (Real.exp (-(t * q)))))
  dsimp only [singleBlockMGF]
  refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg p w)
  by_cases hw : w = u
  · subst hw; simp [q]
  · simp [hw, q]

private lemma tsum_singleBlockMGF {α : Type*} [DecidableEq α] (p : PMF α) {k : ℕ}
    (u : Fin k → α) (t : ℝ) :
    (∑' w : Fin k → α, singleBlockMGF p u t w) =
      prodWeight p u * Real.exp (t * (1 - prodWeight p u)) +
        (1 - prodWeight p u) * Real.exp (-(t * prodWeight p u)) := by
  set q : ℝ := prodWeight p u
  have hsplit (w : Fin k → α) :
      singleBlockMGF p u t w =
        Set.indicator {u} (fun _ ↦ q * Real.exp (t * (1 - q))) w +
          Set.indicator ({u}ᶜ) (fun w ↦ prodWeight p w * Real.exp (-(t * q))) w := by
    by_cases hw : w = u
    · subst hw; simp [singleBlockMGF, q]
    · simp [singleBlockMGF, hw, q]
  have hs1 : Summable (Set.indicator {u} (fun _ : Fin k → α ↦ q * Real.exp (t * (1 - q)))) :=
    summable_of_ne_finset_zero (s := {u}) fun w hw ↦ by
      simp only [Finset.mem_singleton] at hw
      simp [hw]
  have hs2 : Summable (Set.indicator ({u}ᶜ)
      (fun w : Fin k → α ↦ prodWeight p w * Real.exp (-(t * q)))) :=
    ((summable_prodWeight p k).mul_right (Real.exp (-(t * q)))).indicator _
  have h1 : (∑' w : Fin k → α, Set.indicator {u} (fun _ ↦ q * Real.exp (t * (1 - q))) w) =
      q * Real.exp (t * (1 - q)) := by
    rw [tsum_eq_single u (fun w hw ↦ by simp [hw])]
    simp
  have h2 : (∑' w : Fin k → α,
      Set.indicator ({u}ᶜ) (fun w ↦ prodWeight p w * Real.exp (-(t * q))) w) =
      (1 - q) * Real.exp (-(t * q)) := by
    have hcomp : (fun w : Fin k → α ↦
        Set.indicator ({u}ᶜ) (fun w ↦ prodWeight p w * Real.exp (-(t * q))) w) =
        fun w ↦ Set.indicator ({u}ᶜ) (prodWeight p) w * Real.exp (-(t * q)) := by
      funext w; by_cases hw : w = u <;> simp [hw]
    rw [hcomp, tsum_mul_right]
    congr 1
    have hadd : (∑' w : Fin k → α, Set.indicator ({u}ᶜ) (prodWeight p) w) +
        (∑' w : Fin k → α, Set.indicator {u} (prodWeight p) w) = 1 := by
      rw [← Summable.tsum_add ((summable_prodWeight p k).indicator _)
        ((summable_prodWeight p k).indicator _)]
      have htot : (fun w : Fin k → α ↦
          Set.indicator ({u}ᶜ) (prodWeight p) w + Set.indicator {u} (prodWeight p) w) =
          prodWeight p := funext fun w ↦ by by_cases hw : w = u <;> simp [hw]
      rw [htot, tsum_prodWeight_eq_one]
    have hsing : (∑' w : Fin k → α, Set.indicator {u} (prodWeight p) w) = q := by
      rw [tsum_eq_single u (fun w hw ↦ by simp [hw])]
      simp [q]
    linarith
  simp_rw [hsplit]
  rw [hs1.tsum_add hs2, h1, h2]

/-- MGF factorization for `m` disjoint blocks of length `k` inside `Fin n → α`. -/
private lemma block_mgf_bound {α : Type*} [DecidableEq α] (p : PMF α) {n k r m : ℕ}
    (hk : 0 < k) (hrm : r + m * k ≤ n) (u : Fin k → α) (t : ℝ) :
    Summable (fun s : Fin n → α ↦ prodWeight p s *
      Real.exp (t * ∑ i : Fin m,
        ((if ∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l
          then (1 : ℝ) else 0) - prodWeight p u))) ∧
    (∑' s : Fin n → α, prodWeight p s *
      Real.exp (t * ∑ i : Fin m,
        ((if ∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l
          then (1 : ℝ) else 0) - prodWeight p u))) ≤
      Real.exp ((m : ℝ) * t ^ 2 / 8) := by
  set q : ℝ := prodWeight p u
  have hq0 : 0 ≤ q := prodWeight_nonneg p u
  have hq1 : q ≤ 1 := prodWeight_le_one p u
  let RSub := {x : Fin n // ¬ (r ≤ x.1 ∧ x.1 < r + m * k)}
  let e := blockSplitEquiv α hk hrm
  let fRst : (RSub → α) → ℝ := fun z ↦ ∏ j : RSub, (p (z j)).toReal
  let gPair : (Fin m → Fin k → α) × (RSub → α) → ℝ :=
    fun pair ↦ (∏ i : Fin m, singleBlockMGF p u t (pair.1 i)) * fRst pair.2
  obtain ⟨hs_blk, htsum_blk⟩ := hasProd_tsum_pi
    (fun _ : Fin m ↦ singleBlockMGF p u t)
    (fun _ w ↦ singleBlockMGF_nonneg p u t w)
    (fun _ ↦ summable_singleBlockMGF p u t)
  have hs_rst : HasSum fRst 1 := hasSum_prodWeight_fintype p RSub
  have hnorm_blk : Summable (fun blk : Fin m → Fin k → α ↦
      ‖∏ i : Fin m, singleBlockMGF p u t (blk i)‖) := by
    refine hs_blk.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun blk ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ singleBlockMGF_nonneg p u t (blk i))]
  have hnorm_rst : Summable (fun z : RSub → α ↦ ‖fRst z‖) := by
    refine hs_rst.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
  have hs_pair : Summable gPair := summable_mul_of_summable_norm hnorm_blk hnorm_rst
  have heq_coord (s : Fin n → α) :
      prodWeight p s * Real.exp (t * ∑ i : Fin m,
        ((if ∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l
          then (1 : ℝ) else 0) - q)) = gPair (e s) := by
    have heq_cond (i : Fin m) :
        (∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l) ↔ (e s).1 i = u :=
      funext_iff.symm
    simp_rw [heq_cond]
    rw [prodWeight_blockSplitEquiv p hk hrm s, Finset.mul_sum, Real.exp_sum]
    simp only [gPair, singleBlockMGF, fRst, Finset.prod_mul_distrib, q]
    ring
  have hs_comp : Summable (gPair ∘ e) := e.summable_iff.mpr hs_pair
  refine ⟨hs_comp.congr fun s ↦ (heq_coord s).symm, ?_⟩
  have htsum_eq :
      (∑' s : Fin n → α, prodWeight p s * Real.exp (t * ∑ i : Fin m,
        ((if ∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l
          then (1 : ℝ) else 0) - q))) = ∑' pair, gPair pair := by
    calc (∑' s : Fin n → α, _) = ∑' s : Fin n → α, gPair (e s) := tsum_congr heq_coord
      _ = ∑' pair, gPair pair := Equiv.tsum_eq e gPair
  rw [htsum_eq]
  change (∑' pair : (Fin m → Fin k → α) × (RSub → α),
    (∏ i : Fin m, singleBlockMGF p u t (pair.1 i)) * fRst pair.2) ≤ _
  rw [← hs_blk.tsum_mul_tsum hs_rst.summable hs_pair, hs_rst.tsum_eq, mul_one, htsum_blk]
  simp_rw [tsum_singleBlockMGF]
  rw [Finset.prod_const, Finset.card_fin]
  calc (q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-(t * q))) ^ m
      ≤ (Real.exp (t ^ 2 / 8)) ^ m :=
        pow_le_pow_left₀ (add_nonneg (mul_nonneg hq0 (Real.exp_pos _).le)
          (mul_nonneg (sub_nonneg.mpr hq1) (Real.exp_pos _).le))
          (bernoulliHoeffding_mgf_le hq0 hq1 t) m
    _ = Real.exp ((m : ℝ) * t ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Given `n, k, r, m` with `r + m * k ≤ n` and `k, m ≥ 1`, the Bernoulli weight of the event that
the empirical frequency of `u` over the `m` disjoint blocks `[r + i*k, r + i*k + k)` deviates
from `prodWeight p u` by more than `δ` is at most `2 * Real.exp (-2 * m * δ ^ 2)`. -/
private lemma tsum_prodWeight_residue_dev_le {α : Type*} [DecidableEq α] (p : PMF α) {n k r m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hrm : r + m * k ≤ n) (u : Fin k → α) {δ : ℝ} (hδ : 0 < δ) :
    (∑' s : Fin n → α,
      Set.indicator
        {s : Fin n → α | δ < |(m : ℝ)⁻¹ * ∑ i : Fin m,
          ((if ∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l
            then (1 : ℝ) else 0) - prodWeight p u)|}
        (prodWeight p) s) ≤
      2 * Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
  let S : (Fin n → α) → ℝ := fun s ↦ ∑ i : Fin m,
    ((if ∀ l : Fin k, s ⟨r + i.1 * k + l.1, block_coord_lt hrm i l⟩ = u l
      then (1 : ℝ) else 0) - prodWeight p u)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hupper :
      (∑' s : Fin n → α, Set.indicator {s | δ < (m : ℝ)⁻¹ * S s} (prodWeight p) s) ≤
        Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
    have ht := block_mgf_bound p hk hrm u (4 * δ)
    have hpt (s : Fin n → α) :
        Set.indicator {s | δ < (m : ℝ)⁻¹ * S s} (prodWeight p) s ≤
          Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
            (prodWeight p s * Real.exp ((4 * δ) * S s)) := by
      by_cases hs : δ < (m : ℝ)⁻¹ * S s
      · rw [Set.indicator_of_mem hs]
        have hS_gt : (m : ℝ) * δ < S s := by rwa [lt_inv_mul_iff₀ hm_pos] at hs
        have h1 : (4 * δ) * ((m : ℝ) * δ) ≤ (4 * δ) * S s :=
          mul_le_mul_of_nonneg_left hS_gt.le (by positivity)
        calc prodWeight p s
            = Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
                (prodWeight p s * Real.exp ((4 * δ) * ((m : ℝ) * δ))) := by
              rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
                (prodWeight p s * Real.exp ((4 * δ) * S s)) := by
              gcongr; exact prodWeight_nonneg p s
      · rw [Set.indicator_of_notMem hs]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (prodWeight_nonneg p s) (Real.exp_pos _).le)
    calc (∑' s : Fin n → α, Set.indicator {s | δ < (m : ℝ)⁻¹ * S s} (prodWeight p) s)
        ≤ ∑' s : Fin n → α, Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
            (prodWeight p s * Real.exp ((4 * δ) * S s)) :=
          Summable.tsum_le_tsum hpt ((summable_prodWeight p n).indicator _) (ht.1.mul_left _)
      _ = Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
            ∑' s : Fin n → α, prodWeight p s * Real.exp ((4 * δ) * S s) := tsum_mul_left
      _ ≤ Real.exp (-((4 * δ) * ((m : ℝ) * δ))) * Real.exp ((m : ℝ) * (4 * δ) ^ 2 / 8) := by
          gcongr; exact ht.2
      _ = Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
  have hlower :
      (∑' s : Fin n → α, Set.indicator {s | (m : ℝ)⁻¹ * S s < -δ} (prodWeight p) s) ≤
        Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
    have ht := block_mgf_bound p hk hrm u (-(4 * δ))
    have hpt (s : Fin n → α) :
        Set.indicator {s | (m : ℝ)⁻¹ * S s < -δ} (prodWeight p) s ≤
          Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
            (prodWeight p s * Real.exp (-(4 * δ) * S s)) := by
      by_cases hs : (m : ℝ)⁻¹ * S s < -δ
      · rw [Set.indicator_of_mem hs]
        have hS_lt : S s < -((m : ℝ) * δ) := by
          rw [inv_mul_lt_iff₀ hm_pos] at hs
          linarith
        have h1 : (4 * δ) * ((m : ℝ) * δ) ≤ -(4 * δ) * S s := by nlinarith
        calc prodWeight p s
            = Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
                (prodWeight p s * Real.exp ((4 * δ) * ((m : ℝ) * δ))) := by
              rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
                (prodWeight p s * Real.exp (-(4 * δ) * S s)) := by
              gcongr; exact prodWeight_nonneg p s
      · rw [Set.indicator_of_notMem hs]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (prodWeight_nonneg p s) (Real.exp_pos _).le)
    calc (∑' s : Fin n → α, Set.indicator {s | (m : ℝ)⁻¹ * S s < -δ} (prodWeight p) s)
        ≤ ∑' s : Fin n → α, Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
            (prodWeight p s * Real.exp (-(4 * δ) * S s)) :=
          Summable.tsum_le_tsum hpt ((summable_prodWeight p n).indicator _) (ht.1.mul_left _)
      _ = Real.exp (-((4 * δ) * ((m : ℝ) * δ))) *
            ∑' s : Fin n → α, prodWeight p s * Real.exp (-(4 * δ) * S s) := tsum_mul_left
      _ ≤ Real.exp (-((4 * δ) * ((m : ℝ) * δ))) * Real.exp ((m : ℝ) * (-(4 * δ)) ^ 2 / 8) := by
          gcongr; exact ht.2
      _ = Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
  have hsum_both :
      (∑' s : Fin n → α, Set.indicator {s | δ < |(m : ℝ)⁻¹ * S s|} (prodWeight p) s) ≤
        (∑' s : Fin n → α, Set.indicator {s | δ < (m : ℝ)⁻¹ * S s} (prodWeight p) s) +
          (∑' s : Fin n → α, Set.indicator {s | (m : ℝ)⁻¹ * S s < -δ} (prodWeight p) s) := by
    rw [← Summable.tsum_add ((summable_prodWeight p n).indicator _)
      ((summable_prodWeight p n).indicator _)]
    refine Summable.tsum_le_tsum (fun s ↦ ?_) ((summable_prodWeight p n).indicator _)
      (((summable_prodWeight p n).indicator _).add ((summable_prodWeight p n).indicator _))
    by_cases hpos : δ < (m : ℝ)⁻¹ * S s
    · have h1 : δ < |(m : ℝ)⁻¹ * S s| := lt_of_lt_of_le hpos (le_abs_self _)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hpos]
      have hnn : 0 ≤ Set.indicator {s | (m : ℝ)⁻¹ * S s < -δ} (prodWeight p) s :=
        Set.indicator_nonneg (fun _ _ ↦ prodWeight_nonneg p _) s
      linarith
    · by_cases hneg : (m : ℝ)⁻¹ * S s < -δ
      · have h1 : δ < |(m : ℝ)⁻¹ * S s| := lt_of_lt_of_le (by linarith) (neg_le_abs _)
        rw [Set.indicator_of_mem h1, add_comm, Set.indicator_of_mem hneg]
        have hnn : 0 ≤ Set.indicator {s | δ < (m : ℝ)⁻¹ * S s} (prodWeight p) s :=
          Set.indicator_nonneg (fun _ _ ↦ prodWeight_nonneg p _) s
        linarith
      · have hnot : ¬ (δ < |(m : ℝ)⁻¹ * S s|) := by
          rw [not_lt, abs_le]; constructor <;> linarith
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpos,
          Set.indicator_of_notMem hneg, add_zero]
  linarith [hsum_both, hupper, hlower]

/-- **Periodic Orbital Cylinder Large Deviation Bound**: for every probability mass function
`p : PMF α`, finite cylinder `[u]` of length `k`, and tolerance `ε > 0`, there exist constants
`C > 0` and `η > 0` such that for all `n ≥ 1`,
$$\sum_{\substack{s \in \alpha^n \\ |F_n(u; s) - p^{\otimes k}([u])| > \varepsilon}}
  \prod_{i=0}^{n-1} p(s_i) \le C e^{-\eta n}.$$ -/
theorem exists_exp_bound_periodicCylinderFreq {α : Type*} (p : PMF α) {k : ℕ} (u : Fin k → α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ η > 0, ∀ (n : ℕ) (hn : 0 < n),
      (∑' s : Fin n → α,
        Set.indicator {s : Fin n → α | ε < |periodicCylinderFreq hn u s - prodWeight p u|}
          (prodWeight p) s) ≤ C * Real.exp (-η * n) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have hempty : {s : Fin n → α | ε < |periodicCylinderFreq hn u s - prodWeight p u|} = ∅ := by
      ext s
      simp [hε.not_gt]
    rw [hempty]
    simp only [Set.indicator_empty, tsum_zero]
    positivity
  · set q : ℝ := prodWeight p u
    have hq0 : 0 ≤ q := prodWeight_nonneg p u
    have hq1 : q ≤ 1 := prodWeight_le_one p u
    set η : ℝ := ε ^ 2 / (6 * (k : ℝ))
    have hη : 0 < η := by positivity
    set N₀ : ℕ := max (2 * k) (Nat.ceil (4 * (k : ℝ) / ε) + 1)
    set C : ℝ := max (2 * (k : ℝ)) (Real.exp (η * (N₀ : ℝ)))
    have hC : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    refine ⟨C, hC, η, hη, fun n hn ↦ ?_⟩
    by_cases hn_big : N₀ ≤ n
    · -- Large `n`: partition `{0, ..., m*k - 1}` into `k` disjoint residue classes of `m` blocks
      have hn_ge2k : 2 * k ≤ n := le_trans (le_max_left _ _) hn_big
      have hn_ge_eps : 4 * (k : ℝ) / ε ≤ (n : ℝ) := by
        have h1 : Nat.ceil (4 * (k : ℝ) / ε) ≤ n := by
          have : Nat.ceil (4 * (k : ℝ) / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn_big
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      set m : ℕ := n / k - 1
      have hdiv_ge2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
      have hm_pos : 0 < m := by omega
      have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hmk_le : (m + 1) * k ≤ n := by
        have : m + 1 = n / k := by omega
        rw [this]
        exact Nat.div_mul_le_self n k
      have hrm (r : Fin k) : r.1 + m * k ≤ n := by
        have hr : r.1 + 1 ≤ k := r.2
        nlinarith
      -- Residue-class deviation sets
      let E : Fin k → Set (Fin n → α) := fun r ↦
        {s : Fin n → α | ε / 2 < |(m : ℝ)⁻¹ * ∑ i : Fin m,
          ((if ∀ l : Fin k, s ⟨r.1 + i.1 * k + l.1, block_coord_lt (hrm r) i l⟩ = u l
            then (1 : ℝ) else 0) - q)|}
      have hcover :
          {s : Fin n → α | ε < |periodicCylinderFreq hn u s - q|} ⊆ ⋃ r : Fin k, E r := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        -- Express `periodicCylinderFreq hn u s - q` as `(1/n) ∑_{j < n} (I_j - q)`
        let I : Fin n → ℝ := fun j ↦
          Set.indicator (cylinder u) (fun _ ↦ (1 : ℝ)) (shift^[j.1] (periodicSeq hn s))
        have hI_bound (j : Fin n) : |I j - q| ≤ 1 := by
          dsimp only [I]
          by_cases hj : shift^[j.1] (periodicSeq hn s) ∈ cylinder u
          · rw [Set.indicator_of_mem hj, abs_le]; constructor <;> linarith
          · rw [Set.indicator_of_notMem hj, abs_le]; constructor <;> linarith
        have hdiff_eq : periodicCylinderFreq hn u s - q = (n : ℝ)⁻¹ * ∑ j : Fin n, (I j - q) := by
          rw [periodicCylinderFreq_eq_inv_mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
        -- Split `Fin n` into `A = {j | j < m * k}` and `B = {j | m * k ≤ j}`
        let A : Finset (Fin n) := Finset.univ.filter fun j ↦ j.1 < m * k
        let B : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ (j.1 < m * k)
        have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hAB_union : A ∪ B = Finset.univ :=
          Finset.filter_union_filter_not_eq (fun j : Fin n ↦ j.1 < m * k) Finset.univ
        have hsum_split : ∑ j : Fin n, (I j - q) =
            (∑ j ∈ A, (I j - q)) + ∑ j ∈ B, (I j - q) := by
          rw [← Finset.sum_union hAB_disj, hAB_union]
        -- Bound the tail sum over `B`
        have hcard_B : B.card ≤ 2 * k := by
          have hcard_A : A.card = m * k := by
            let φA : Fin (m * k) ↪ Fin n :=
              ⟨fun t ↦ ⟨t.1, lt_of_lt_of_le t.2 (by nlinarith)⟩,
                fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
            have hA_eq : A = Finset.univ.map φA := by
              ext j
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
              · rintro ⟨t, rfl⟩; exact t.2
            rw [hA_eq, Finset.card_map, Finset.card_fin]
          have htot : A.card + B.card = n := by
            rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_fin]
          have hn_lt : n < (m + 2) * k := by
            have : m + 2 = n / k + 1 := by omega
            rw [this, Nat.add_one_mul]
            have := Nat.div_add_mod n k
            have hmod := Nat.mod_lt n hk
            rw [mul_comm] at this
            omega
          have hmul_eq : (m + 2) * k = m * k + 2 * k := by ring
          omega
        have htail_le : |(n : ℝ)⁻¹ * ∑ j ∈ B, (I j - q)| ≤ ε / 2 := by
          have hB_abs : |∑ j ∈ B, (I j - q)| ≤ 2 * (k : ℝ) := by
            calc |∑ j ∈ B, (I j - q)| ≤ ∑ j ∈ B, |I j - q| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ ∈ B, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hI_bound j
              _ = (B.card : ℝ) := by simp
              _ ≤ 2 * (k : ℝ) := by exact_mod_cast hcard_B
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          have h2k_div : (n : ℝ)⁻¹ * (2 * (k : ℝ)) ≤ ε / 2 := by
            rw [inv_mul_le_iff₀ hn_pos]
            have h4 : 4 * (k : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge_eps
            linarith
          exact le_trans (mul_le_mul_of_nonneg_left hB_abs (inv_pos.mpr hn_pos).le) h2k_div
        -- Rewrite the main sum over `A` as a double sum over `r : Fin k` and `i : Fin m`
        let ψ : Fin k × Fin m ↪ Fin n :=
          { toFun := fun ⟨r, i⟩ ↦ ⟨r.1 + i.1 * k, by nlinarith [r.2, i.2]⟩
            inj' := fun ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ h ↦ by
              simp only [Fin.mk.injEq] at h
              have hr : r₁.1 = r₂.1 := by
                have h1 : (r₁.1 + i₁.1 * k) % k = r₁.1 := by
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.2]
                have h2 : (r₂.1 + i₂.1 * k) % k = r₂.1 := by
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂.2]
                rw [← h1, h, h2]
              have hi : i₁.1 = i₂.1 := by
                have hmul : i₁.1 * k = i₂.1 * k := by omega
                exact Nat.eq_of_mul_eq_mul_right hk hmul
              exact Prod.ext (Fin.ext hr) (Fin.ext hi) }
        have hA_eq_map : A = Finset.univ.map ψ := by
          ext j
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hj
            have hi_lt : j.1 / k < m := (Nat.div_lt_iff_lt_mul hk).mpr hj
            refine ⟨(⟨j.1 % k, Nat.mod_lt _ hk⟩, ⟨j.1 / k, hi_lt⟩), Fin.ext ?_⟩
            change j.1 % k + j.1 / k * k = j.1
            have := Nat.div_add_mod j.1 k
            rw [mul_comm] at this
            omega
          · rintro ⟨⟨r, i⟩, rfl⟩
            change r.1 + i.1 * k < m * k
            have hi1 : i.1 + 1 ≤ m := i.2
            have hr1 : r.1 < k := r.2
            nlinarith
        have hI_nonwrap (r : Fin k) (i : Fin m) :
            I (ψ (r, i)) =
              if ∀ l : Fin k, s ⟨r.1 + i.1 * k + l.1, block_coord_lt (hrm r) i l⟩ = u l
              then (1 : ℝ) else 0 := by
          have hval : (ψ (r, i)).1 = r.1 + i.1 * k := rfl
          dsimp only [I]
          rw [hval]
          have hadd_le : r.1 + i.1 * k + k ≤ n := by nlinarith [r.2, i.2]
          have hiff := mem_cylinder_shift_periodicSeq_iff_of_add_le hn s u hadd_le
          by_cases hcond : ∀ l : Fin k, s ⟨r.1 + i.1 * k + l.1, block_coord_lt (hrm r) i l⟩ = u l
          · have hmem : shift^[r.1 + i.1 * k] (periodicSeq hn s) ∈ cylinder u := hiff.mpr hcond
            rw [Set.indicator_of_mem hmem, ite_eq_left hcond]
          · have hnmem : shift^[r.1 + i.1 * k] (periodicSeq hn s) ∉ cylinder u :=
              fun h ↦ hcond (hiff.mp h)
            rw [Set.indicator_of_notMem hnmem, ite_eq_right hcond]
        have hA_sum :
            ∑ j ∈ A, (I j - q) = ∑ r : Fin k, ∑ i : Fin m,
              ((if ∀ l : Fin k, s ⟨r.1 + i.1 * k + l.1, block_coord_lt (hrm r) i l⟩ = u l
                then (1 : ℝ) else 0) - q) := by
          rw [hA_eq_map, Finset.sum_map]
          change (∑ p : Fin k × Fin m, (I (ψ p) - q)) = _
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hI_nonwrap r i]
        -- Triangle inequality + pigeonhole over `r : Fin k`
        have hmain_gt : ε / 2 < |(n : ℝ)⁻¹ * ∑ j ∈ A, (I j - q)| := by
          have htri : |periodicCylinderFreq hn u s - q| ≤
              |(n : ℝ)⁻¹ * ∑ j ∈ A, (I j - q)| + |(n : ℝ)⁻¹ * ∑ j ∈ B, (I j - q)| := by
            rw [hdiff_eq, hsum_split, mul_add]
            exact abs_add_le _ _
          linarith
        have hmk_le_n : ((m : ℝ) * (k : ℝ)) ≤ (n : ℝ) := by
          have : m * k ≤ n := by nlinarith
          exact_mod_cast this
        by_contra hnone
        simp only [Set.mem_iUnion, not_exists] at hnone
        have havg_le : |(n : ℝ)⁻¹ * ∑ j ∈ A, (I j - q)| ≤ ε / 2 := by
          rw [hA_sum, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          have hle_sum :
              |∑ r : Fin k, ∑ i : Fin m,
                ((if ∀ l : Fin k, s ⟨r.1 + i.1 * k + l.1, block_coord_lt (hrm r) i l⟩ = u l
                  then (1 : ℝ) else 0) - q)| ≤
                ∑ r : Fin k, (m : ℝ) * (ε / 2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            have hnotr := hnone r
            simp only [E, Set.mem_ofPred_eq, not_lt] at hnotr
            rw [abs_mul, abs_of_pos (inv_pos.mpr hm_real), inv_mul_le_iff₀ hm_real] at hnotr
            exact hnotr
          have hconst : ∑ _ : Fin k, (m : ℝ) * (ε / 2) = ((m : ℝ) * (k : ℝ)) * (ε / 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          calc (n : ℝ)⁻¹ * |∑ r : Fin k, _|
              ≤ (n : ℝ)⁻¹ * (((m : ℝ) * (k : ℝ)) * (ε / 2)) := by
                gcongr; exact hle_sum.trans_eq hconst
            _ = (((m : ℝ) * (k : ℝ)) / (n : ℝ)) * (ε / 2) := by ring
            _ ≤ 1 * (ε / 2) := by
                gcongr
                exact (div_le_one hn_pos).mpr hmk_le_n
            _ = ε / 2 := one_mul _
        linarith
      -- Union bound over `r : Fin k` using `tsum_prodWeight_residue_dev_le`
      have h_union :
          (∑' s : Fin n → α,
            Set.indicator {s : Fin n → α | ε < |periodicCylinderFreq hn u s - q|}
              (prodWeight p) s) ≤
            ∑ r : Fin k, ∑' s : Fin n → α, Set.indicator (E r) (prodWeight p) s := by
        rw [← Summable.tsum_finsetSum fun r _ ↦ (summable_prodWeight p n).indicator (E r)]
        refine Summable.tsum_le_tsum (fun s ↦ ?_) ((summable_prodWeight p n).indicator _)
          (summable_sum fun r _ ↦ (summable_prodWeight p n).indicator (E r))
        by_cases hs : s ∈ {s : Fin n → α | ε < |periodicCylinderFreq hn u s - q|}
        · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcover hs)
          rw [Set.indicator_of_mem hs]
          calc prodWeight p s = Set.indicator (E r) (prodWeight p) s :=
                (Set.indicator_of_mem hr _).symm
            _ ≤ ∑ r' : Fin k, Set.indicator (E r') (prodWeight p) s :=
                Finset.single_le_sum (fun r' _ ↦
                  Set.indicator_nonneg (fun _ _ ↦ prodWeight_nonneg p _) _) (Finset.mem_univ r)
        · rw [Set.indicator_of_notMem hs]
          exact Finset.sum_nonneg fun r' _ ↦
            Set.indicator_nonneg (fun _ _ ↦ prodWeight_nonneg p _) _
      have hterm (r : Fin k) :
          (∑' s : Fin n → α, Set.indicator (E r) (prodWeight p) s) ≤
            2 * Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2) :=
        tsum_prodWeight_residue_dev_le p hk hm_pos (hrm r) u (half_pos hε)
      have hn_le_3mk : (n : ℝ) ≤ 3 * (m : ℝ) * (k : ℝ) := by
        have h1 : n < (m + 2) * k := by
          have : m + 2 = n / k + 1 := by omega
          rw [this, Nat.add_one_mul]
          have := Nat.div_add_mod n k
          have hmod := Nat.mod_lt n hk
          rw [mul_comm] at this
          omega
        have h2 : m + 2 ≤ 3 * m := by omega
        have h3 : n ≤ 3 * m * k := le_trans h1.le (Nat.mul_le_mul_right k h2)
        exact_mod_cast h3
      have hexp_le : -2 * (m : ℝ) * (ε / 2) ^ 2 ≤ -η * (n : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        dsimp only [η]
        have hdiv : (n : ℝ) / (3 * (k : ℝ)) ≤ (m : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hmul : ε ^ 2 / 2 * ((n : ℝ) / (3 * (k : ℝ))) ≤ ε ^ 2 / 2 * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        have hsimp1 : ε ^ 2 / 2 * ((n : ℝ) / (3 * (k : ℝ))) = ε ^ 2 / (6 * (k : ℝ)) * (n : ℝ) := by
          field_simp; ring
        linarith
      calc (∑' s : Fin n → α, Set.indicator _ (prodWeight p) s)
          ≤ ∑ r : Fin k, ∑' s : Fin n → α, Set.indicator (E r) (prodWeight p) s := h_union
        _ ≤ ∑ _ : Fin k, (2 * Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2)) :=
            Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (2 * (k : ℝ)) * Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ C * Real.exp (-η * (n : ℝ)) := by
            refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_le)
              (Real.exp_pos _).le hC.le
    · -- Small `n < N₀`: absorbed into `C ≥ exp(η * N₀)`
      push Not at hn_big
      have hle1 : (∑' s : Fin n → α,
          Set.indicator {s : Fin n → α | ε < |periodicCylinderFreq hn u s - q|}
            (prodWeight p) s) ≤ 1 := by
        calc (∑' s : Fin n → α, Set.indicator _ (prodWeight p) s)
            ≤ ∑' s : Fin n → α, prodWeight p s :=
              Summable.tsum_le_tsum
                (fun s ↦ Set.indicator_le_self' (fun _ _ ↦ prodWeight_nonneg p _) s)
                ((summable_prodWeight p n).indicator _) (summable_prodWeight p n)
          _ = 1 := tsum_prodWeight_eq_one p n
      have hn_le_N0 : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hn_big.le
      calc (∑' s : Fin n → α, Set.indicator _ (prodWeight p) s)
          ≤ 1 := hle1
        _ = Real.exp (η * (n : ℝ)) * Real.exp (-η * (n : ℝ)) := by
            rw [← Real.exp_add]; simp
        _ ≤ Real.exp (η * (N₀ : ℝ)) * Real.exp (-η * (n : ℝ)) := by
            gcongr
        _ ≤ C * Real.exp (-η * (n : ℝ)) := by
            gcongr; exact le_max_right _ _

/-- Subset version of `exists_exp_bound_periodicCylinderFreq`: restricting the sum to any subset
`Λ n ⊆ (Fin n → α)` (such as the closed-loop words `{s | s_1 ⋯ s_n = 1}` in a group random walk)
preserves the same exponential bound. -/
theorem exists_exp_bound_periodicCylinderFreq_subset {α : Type*} (p : PMF α) {k : ℕ}
    (u : Fin k → α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ η > 0, ∀ (n : ℕ) (hn : 0 < n) (Λ : Set (Fin n → α)),
      (∑' s : Fin n → α,
        Set.indicator
          (Λ ∩ {s : Fin n → α | ε < |periodicCylinderFreq hn u s - prodWeight p u|})
          (prodWeight p) s) ≤ C * Real.exp (-η * n) := by
  obtain ⟨C, hC, η, hη, hbound⟩ := exists_exp_bound_periodicCylinderFreq p u hε
  refine ⟨C, hC, η, hη, fun n hn Λ ↦ ?_⟩
  refine le_trans ?_ (hbound n hn)
  exact Summable.tsum_le_tsum
    (fun s ↦ Set.indicator_le_indicator_of_subset Set.inter_subset_right
      (fun _ ↦ prodWeight_nonneg p _) s)
    ((summable_prodWeight p n).indicator _) ((summable_prodWeight p n).indicator _)

end HoeffdingAndLargeDeviations

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Bool` -/

section Witnesses

/-- Fair Bernoulli probability mass function on `Bool`, assigning mass `1 / 2` to both `true`
and `false`. -/
def fairBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional unfolding of `ProbabilityTheory.fairBoolPMF`. -/
theorem fairBoolPMF_def :
    fairBoolPMF = PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := rfl

/-- Evaluation of `fairBoolPMF` at any Boolean letter gives `1 / 2` in `ℝ`. -/
@[simp]
theorem toReal_fairBoolPMF_apply (b : Bool) : (fairBoolPMF b).toReal = (1 / 2 : ℝ) := by
  simp [fairBoolPMF_def]

/-- For the length-1 cylinder `[true]` and the constant `true` word of length `n ≥ 1`, the
periodic orbital frequency is `1`, while its `fairBoolPMF` weight is `1 / 2`. -/
theorem periodicCylinderFreq_fairBool_const_true {n : ℕ} (hn : 0 < n) :
    periodicCylinderFreq hn (fun _ : Fin 1 ↦ true) (fun _ : Fin n ↦ true) = 1 ∧
      prodWeight fairBoolPMF (fun _ : Fin 1 ↦ true) = (1 / 2 : ℝ) := by
  constructor
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [periodicCylinderFreq_eq_inv_mul_sum]
    have hmem (j : Fin n) : shift^[j.1] (periodicSeq hn (fun _ : Fin n ↦ true)) ∈
        cylinder (fun _ : Fin 1 ↦ true) := fun _ ↦ by simp
    have hsum : (∑ j : Fin n, Set.indicator (cylinder (fun _ : Fin 1 ↦ true)) (fun _ ↦ (1 : ℝ))
        (shift^[j.1] (periodicSeq hn (fun _ : Fin n ↦ true)))) = n := by
      simp [hmem]
    rw [hsum, inv_mul_cancel₀ hn0]
  · simp [prodWeight_def]

/-- For the length-2 cylinder `[true, false]` and the alternating word `![true, false]` of
length `2`, the periodic orbital frequency equals `1 / 2`, whereas its `fairBoolPMF` product
weight is `1 / 4`. -/
theorem periodicCylinderFreq_fairBool_alt :
    periodicCylinderFreq (by decide : 0 < 2) ![true, false] ![true, false] = (1 / 2 : ℝ) ∧
      prodWeight fairBoolPMF ![true, false] = (1 / 4 : ℝ) := by
  constructor
  · rw [periodicCylinderFreq_eq_inv_mul_sum, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have h0 : shift^[0] (periodicSeq (by decide : 0 < 2) ![true, false]) ∈
        cylinder ![true, false] := by
      intro i; fin_cases i <;> decide
    have h1 : shift^[1] (periodicSeq (by decide : 0 < 2) ![true, false]) ∉
        cylinder ![true, false] := by
      intro h
      have := h 0
      simp at this
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1]
    norm_num
  · rw [prodWeight_def, Fin.prod_univ_two]
    norm_num

end Witnesses

end ProbabilityTheory
