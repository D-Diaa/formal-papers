module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Stochastic Online Vector Balancing, Arrival Filtrations, and Prefix Crossings

This module develops the deterministic prefix-sum combinatorics and measure-theoretic stochastic
foundations of online vector balancing over $\mathbb{R}^n$: prefix inner products and supports,
unit-step upward crossings, arrival filtrations, stochastic online sign algorithms, future-block
independence, horizon tail restriction, causal Borel policies, and optimal expected online
discrepancy.

## Main definitions

* `PaperLib.Discrepancy.prefixInner`, `PaperLib.Discrepancy.prefixSupport`:
  truncated prefix inner products and truncated prefix supports.
* `PaperLib.Discrepancy.onlineFiltration`, `PaperLib.Discrepancy.IsOnlineAlgorithm`:
  arrival filtrations and adapted stochastic online sign-balancing algorithms.
* `PaperLib.Discrepancy.onlinePrefixDiscrepancy`, `PaperLib.Discrepancy.terminalDiscrepancy`,
  `PaperLib.Discrepancy.optimalExpectedOnlineDiscrepancy`:
  online prefix discrepancy, terminal discrepancy, and optimal expected online discrepancy.
* `PaperLib.Discrepancy.diagonalStepMeasure`:
  uniform two-point benchmark arrival law on $\mathbb{R}^2$.

## Main results

* `PaperLib.Discrepancy.abs_prefixInner_sub_le_two_mul_card`:
  binary sign-difference support bound for prefix inner products.
* `PaperLib.Discrepancy.ceil_add_floor_le_ceil`,
  `PaperLib.Discrepancy.natCeil_add_natFloor_le_natCeil`,
  `PaperLib.Discrepancy.exists_strictMono_upward_steps`:
  ceiling-floor subadditivity and unit-step upward crossings for integer walks.
* `PaperLib.Discrepancy.IsOnlineAlgorithm.map_future`,
  `PaperLib.Discrepancy.IsOnlineAlgorithm.indep_future`,
  `PaperLib.Discrepancy.IsOnlineAlgorithm.dropPrefix`,
  `PaperLib.Discrepancy.IsOnlineAlgorithm.ofCausalPolicy`:
  future-block distribution, future independence, horizon tail restriction, and causal Borel
  policy realization.
* `PaperLib.Discrepancy.terminalDiscrepancy_le_onlinePrefixDiscrepancy`,
  `PaperLib.Discrepancy.onlinePrefixDiscrepancy_le_iff`,
  `PaperLib.Discrepancy.Measurable.onlinePrefixDiscrepancy`,
  `PaperLib.Discrepancy.IsOnlineAlgorithm.integrable_onlinePrefixDiscrepancy`:
  discrepancy ordering, prefix-inner characterization, measurability, and integrability.
* `PaperLib.Discrepancy.optimalExpectedOnlineDiscrepancy_le_integral`,
  `PaperLib.Discrepancy.mul_le_optimalExpectedOnlineDiscrepancy`,
  `PaperLib.Discrepancy.one_le_optimalExpectedOnlineDiscrepancy_diagonalStepMeasure`,
  `PaperLib.Discrepancy.optimalExpectedOnlineDiscrepancy_diagonalStepMeasure_le_two`:
  witness upper bounds, Markov lower bounds, and the $\mathbb{R}^2$ two-step benchmark.

## References

* Bansal, N., Jiang, H., Singla, S., and Sinha, M. (2020), *Online vector balancing and geometric
  discrepancy*, Proceedings of the 52nd Annual ACM SIGACT Symposium on Theory of Computing
  (STOC 2020), pp. 1139--1152, DOI `10.1145/3357713.3384280`.
* Spencer, J. (1985), *Six standard deviations suffice*, Transactions of the American Mathematical
  Society 289 (2), pp. 679--706, DOI `10.1090/s0002-9947-1985-0784009-0`.
* Lovett, S. and Meka, R. (2015), *Constructive discrepancy minimization by walking on the edges*,
  SIAM Journal on Computing 44 (5), pp. 1573--1582, DOI `10.1137/130929400`.
* Matoušek, J. (1999), *Geometric Discrepancy*, Algorithms and Combinatorics, Springer,
  DOI `10.1007/978-3-642-03942-3`.
* Chazelle, B. (2000), *The Discrepancy Method*, Cambridge University Press,
  DOI `10.1017/cbo9780511626371`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open Discrepancy
open scoped ENNReal NNReal

namespace PaperLib.Discrepancy

/-! ### Section 1: Prefix Inner Products, Supports, and Discrete Upward Crossings -/

section PrefixCombinatorics

variable {T : ℕ}

/-- Prefix inner product $\langle x, y \rangle_{[k]} = \sum_{j < \min(k, T)} x_j y_j$ of two real
vectors $x, y : \mathrm{Fin}\,T \to \mathbb{R}$ truncated at step count $k$. -/
noncomputable def prefixInner (x y : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k), x j * y j

lemma prefixInner_def (x y : Fin T → ℝ) (k : ℕ) :
    prefixInner x y k =
      ∑ j ∈ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k), x j * y j := by rfl

@[simp, grind =] lemma prefixInner_zero (x y : Fin T → ℝ) : prefixInner x y 0 = 0 := by
  simp [prefixInner_def]

/-- When $k \ge T$, `PaperLib.Discrepancy.prefixInner` sums over all coordinates of
$\mathrm{Fin}\,T$. -/
lemma prefixInner_of_ge (x y : Fin T → ℝ) {k : ℕ} (hk : T ≤ k) :
    prefixInner x y k = ∑ j : Fin T, x j * y j := by
  rw [prefixInner_def, Finset.filter_eq_self.mpr fun j _ ↦ j.isLt.trans_le hk]

@[simp] lemma prefixInner_self (x y : Fin T → ℝ) :
    prefixInner x y T = ∑ j : Fin T, x j * y j := prefixInner_of_ge x y le_rfl

/-- At step $t + 1$ for $t \in \mathrm{Fin}\,T$, `PaperLib.Discrepancy.prefixInner` equals the sum
over `Finset.Iic t`. -/
lemma prefixInner_eq_sum_Iic (x y : Fin T → ℝ) (t : Fin T) :
    prefixInner x y (t.1 + 1) = ∑ s ∈ Finset.Iic t, x s * y s := by
  rw [prefixInner_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
    Nat.lt_succ_iff]

/-- One-step recurrence $\langle x, y \rangle_{[k+1]} = \langle x, y \rangle_{[k]} + x_k y_k$ for
$k < T$. -/
lemma prefixInner_succ (x y : Fin T → ℝ) {k : ℕ} (hk : k < T) :
    prefixInner x y (k + 1) = prefixInner x y k + x ⟨k, hk⟩ * y ⟨k, hk⟩ := by
  rw [prefixInner_def, prefixInner_def]
  have hfilter : (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

/-- Right additivity of `PaperLib.Discrepancy.prefixInner`. -/
lemma prefixInner_add_right (x y z : Fin T → ℝ) (k : ℕ) :
    prefixInner x (y + z) k = prefixInner x y k + prefixInner x z k := by
  simp only [prefixInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right subtraction identity for `PaperLib.Discrepancy.prefixInner`. -/
lemma prefixInner_sub_right (x y z : Fin T → ℝ) (k : ℕ) :
    prefixInner x (y - z) k = prefixInner x y k - prefixInner x z k := by
  simp only [prefixInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Right negation identity for `PaperLib.Discrepancy.prefixInner`. -/
@[simp] lemma prefixInner_neg_right (x y : Fin T → ℝ) (k : ℕ) :
    prefixInner x (-y) k = -prefixInner x y k := by
  simp only [prefixInner_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- For a binary vector $x \in \{0, 1\}^T$ and two hypercube sign vectors
$\sigma_1, \sigma_2 \in \{-1, 1\}^T$, the prefix inner product with $\sigma_1 - \sigma_2$ is bounded
in absolute value by twice the number of active prefix coordinates where $\sigma_1$ and $\sigma_2$
disagree. -/
theorem abs_prefixInner_sub_le_two_mul_card {x σ₁ σ₂ : Fin T → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) (hσ₁ : IsSignVector σ₁) (hσ₂ : IsSignVector σ₂) (k : ℕ) :
    |prefixInner x (fun j ↦ σ₁ j - σ₂ j) k| ≤
      2 * (#((Finset.univ : Finset (Fin T)).filter
        (fun j ↦ j.1 < k ∧ x j ≠ 0 ∧ σ₁ j ≠ σ₂ j)) : ℝ) := by
  let D := (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k ∧ x j ≠ 0 ∧ σ₁ j ≠ σ₂ j)
  have hsub : D ⊆ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k) :=
    fun j hj ↦ by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1
  have hsum : prefixInner x (fun j ↦ σ₁ j - σ₂ j) k = ∑ j ∈ D, x j * (σ₁ j - σ₂ j) := by
    rw [prefixInner_def, ← Finset.sum_subset hsub]
    intro j hj hjD
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj hjD
    by_cases hxj : x j = 0
    · simp [hxj]
    · simp [show σ₁ j = σ₂ j from by_contra fun hne ↦ hjD ⟨hj, hxj, hne⟩]
  rw [hsum]
  calc |∑ j ∈ D, x j * (σ₁ j - σ₂ j)|
    _ ≤ ∑ j ∈ D, |x j * (σ₁ j - σ₂ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ D, (2 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
      have hxj : x j ≠ 0 := by simp only [D, Finset.mem_filter] at hj; exact hj.2.2.1
      rw [(hx j).resolve_left hxj, one_mul]
      rcases isSignVector_iff.mp hσ₁ j with h1 | h1 <;>
        rcases isSignVector_iff.mp hσ₂ j with h2 | h2 <;> norm_num [h1, h2]
    _ = 2 * (#D : ℝ) := by simp [mul_comm]

/-- Prefix support $\mathrm{supp}_{[k]}(x) = \{j \in \mathrm{Fin}\,T \mid j < k \wedge x_j \ne 0\}$
of a vector $x : \mathrm{Fin}\,T \to \mathbb{R}$ truncated at step count $k$. -/
noncomputable def prefixSupport (x : Fin T → ℝ) (k : ℕ) : Finset (Fin T) :=
  (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k ∧ x j ≠ 0)

lemma prefixSupport_def (x : Fin T → ℝ) (k : ℕ) :
    prefixSupport x k =
      (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k ∧ x j ≠ 0) := by rfl

@[simp, grind =] lemma mem_prefixSupport {x : Fin T → ℝ} {k : ℕ} {j : Fin T} :
    j ∈ prefixSupport x k ↔ j.1 < k ∧ x j ≠ 0 := by simp [prefixSupport_def]

@[simp, grind =] lemma prefixSupport_zero (x : Fin T → ℝ) : prefixSupport x 0 = ∅ := by ext j; simp

/-- Monotonicity of `PaperLib.Discrepancy.prefixSupport` in the truncation horizon $k$. -/
lemma prefixSupport_mono (x : Fin T → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixSupport x k₁ ⊆ prefixSupport x k₂ :=
  fun _ hj ↦ mem_prefixSupport.mpr ⟨(mem_prefixSupport.mp hj).1.trans_le hk,
    (mem_prefixSupport.mp hj).2⟩

/-- Universal real ceiling-floor inequality $\lceil x \rceil + \lfloor y \rfloor \le
\lceil x + y \rceil$. -/
theorem ceil_add_floor_le_ceil (x y : ℝ) : ⌈x⌉ + ⌊y⌋ ≤ ⌈x + y⌉ := by
  have hx : x ≤ ((⌈x + y⌉ - ⌊y⌋ : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le y, Int.le_ceil (x + y)]
  linarith [Int.ceil_le.mpr hx]

/-- Nonnegative real ceiling-floor inequality $\lceil x \rceil_+ + \lfloor y \rfloor_+ \le
\lceil x + y \rceil_+$ in $\mathbb{N}$. -/
theorem natCeil_add_natFloor_le_natCeil {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌈x⌉₊ + ⌊y⌋₊ ≤ ⌈x + y⌉₊ := by
  have hz : ((⌈x⌉₊ + ⌊y⌋₊ : ℕ) : ℤ) ≤ (⌈x + y⌉₊ : ℤ) := by
    rw [Nat.cast_add, Int.natCast_ceil_eq_ceil hx, Int.natCast_floor_eq_floor hy,
      Int.natCast_ceil_eq_ceil (add_nonneg hx hy)]
    exact ceil_add_floor_le_ceil x y
  exact Nat.cast_le.mp hz

/-- Discrete unit-step upward-crossing lemma: if an integer walk $(S_t)_{t \ge 0}$ starts at
$S_0 = 0$, moves by steps $|S_{t+1} - S_t| \le 1$ for $t < s$, and reaches $|S_s| \ge B$ where
$0 \le A$ and $\lceil A \rceil_+ + m \le \lceil B \rceil_+$, then there exist $m$ strictly
increasing indices $j_0 < \dots < j_{m-1} < s$ at which $|S_{j_\ell}| \ge A$ and
$|S_{j_\ell + 1}| = |S_{j_\ell}| + 1$. -/
theorem exists_strictMono_upward_steps {S : ℕ → ℤ} {s m : ℕ} {A B : ℝ}
    (hS0 : S 0 = 0) (hstep : ∀ j < s, |S (j + 1) - S j| ≤ 1)
    (hA : 0 ≤ A) (hm : ⌈A⌉₊ + m ≤ ⌈B⌉₊) (hBs : B ≤ |(S s : ℝ)|) :
    ∃ j : Fin m → ℕ, StrictMono j ∧ (∀ ℓ, j ℓ < s) ∧
      ∀ ℓ, A ≤ |(S (j ℓ) : ℝ)| ∧ |(S (j ℓ + 1) : ℝ)| = |(S (j ℓ) : ℝ)| + 1 := by
  have habs_cast : ∀ t : ℕ, |(S t : ℝ)| = ((S t).natAbs : ℝ) := fun t ↦ by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hBs_nat : ⌈B⌉₊ ≤ (S s).natAbs := Nat.ceil_le.mpr (by rwa [← habs_cast s])
  let E : Fin m → Finset ℕ := fun ℓ ↦
    (Finset.range (s + 1)).filter (fun t ↦ (S t).natAbs ≤ ⌈A⌉₊ + ℓ.1)
  have hE_ne : ∀ ℓ : Fin m, (E ℓ).Nonempty := fun ℓ ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos s), by simp [hS0]⟩⟩
  let j : Fin m → ℕ := fun ℓ ↦ (E ℓ).max' (hE_ne ℓ)
  have hj_mem : ∀ ℓ : Fin m, j ℓ ∈ E ℓ := fun ℓ ↦ Finset.max'_mem (E ℓ) (hE_ne ℓ)
  have hj_lt : ∀ ℓ : Fin m, j ℓ < s := fun ℓ ↦ by
    have hmem := Finset.mem_filter.mp (hj_mem ℓ)
    rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)).eq_or_lt with h_eq | hlt
    · have h1 : (S s).natAbs ≤ ⌈A⌉₊ + ℓ.1 := h_eq ▸ hmem.2
      omega
    · exact hlt
  have hj_vals : ∀ ℓ : Fin m,
      (S (j ℓ)).natAbs = ⌈A⌉₊ + ℓ.1 ∧ (S (j ℓ + 1)).natAbs = ⌈A⌉₊ + ℓ.1 + 1 := fun ℓ ↦ by
    have hle : (S (j ℓ)).natAbs ≤ ⌈A⌉₊ + ℓ.1 := (Finset.mem_filter.mp (hj_mem ℓ)).2
    have hgt : ¬ (S (j ℓ + 1)).natAbs ≤ ⌈A⌉₊ + ℓ.1 := fun hle' ↦ by
      have hmax : j ℓ + 1 ≤ j ℓ := Finset.le_max' (E ℓ) (j ℓ + 1)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.add_lt_add_right (hj_lt ℓ) 1), hle'⟩)
      omega
    have hst_nat : ((S (j ℓ + 1) - S (j ℓ)).natAbs : ℤ) ≤ 1 := by
      simpa [Nat.cast_natAbs] using hstep (j ℓ) (hj_lt ℓ)
    omega
  refine ⟨j, fun ℓ₁ ℓ₂ h12 ↦ ?_, hj_lt, fun ℓ ↦ ⟨?_, ?_⟩⟩
  · have hmem₂ : j ℓ₁ + 1 ∈ E ℓ₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.add_lt_add_right (hj_lt ℓ₁) 1),
        by rw [(hj_vals ℓ₁).2]; have : ℓ₁.1 < ℓ₂.1 := h12; omega⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (j ℓ₁))
      (Finset.le_max' (E ℓ₂) (j ℓ₁ + 1) hmem₂)
  · have hA_le : A ≤ (⌈A⌉₊ : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_ceil_eq_ceil hA]; exact Int.le_ceil A
    rw [habs_cast, (hj_vals ℓ).1, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) ℓ.1]
  · rw [habs_cast, habs_cast, (hj_vals ℓ).1, (hj_vals ℓ).2, Nat.cast_add, Nat.cast_one]

end PrefixCombinatorics

/-! ### Section 2: Arrival Filtrations and Stochastic Online Algorithms -/

section OnlineAlgorithms

private lemma measurable_pi_of_eval {α ι β : Type*} (m : MeasurableSpace α)
    [MeasurableSpace β] {f : α → ι → β} (hf : ∀ i, Measurable[m] (fun a ↦ f a i)) :
    Measurable[m] f :=
  @Measurable.of_eval α ι (fun _ ↦ β) m _ f hf

section Filtration

variable {T n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]

/-- Arrival filtration $\mathcal{F}_k = \sigma(\xi; X_s : s < k)$ generated by the auxiliary random
seed $\xi$ and all arrivals $X_s$ prior to index $k$. -/
@[instance_reducible]
def onlineFiltration (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap ξ inferInstance ⊔
    ⨆ (s : Fin T) (_ : s.1 < k), MeasurableSpace.comap (X s) inferInstance

lemma onlineFiltration_def (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ) (k : ℕ) :
    onlineFiltration ξ X k =
      MeasurableSpace.comap ξ inferInstance ⊔
        ⨆ (s : Fin T) (_ : s.1 < k), MeasurableSpace.comap (X s) inferInstance := by rfl

lemma onlineFiltration_zero (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ) :
    onlineFiltration ξ X 0 = MeasurableSpace.comap ξ inferInstance := by
  rw [onlineFiltration_def]
  exact sup_eq_left.mpr (iSup₂_le fun s hs ↦ absurd hs (Nat.not_lt_zero s.1))

/-- Monotonicity of `PaperLib.Discrepancy.onlineFiltration` in the time index $k$. -/
lemma onlineFiltration_mono (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    onlineFiltration ξ X k₁ ≤ onlineFiltration ξ X k₂ := by
  rw [onlineFiltration_def, onlineFiltration_def]
  refine sup_le_sup_left ?_ _
  exact iSup₂_le fun s hs ↦ le_iSup₂_of_le s (hs.trans_le hk) le_rfl

/-- The auxiliary seed $\xi$ is measurable with respect to `onlineFiltration ξ X k` for all $k$. -/
lemma measurable_aux_onlineFiltration (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ) (k : ℕ) :
    Measurable[onlineFiltration ξ X k] ξ := by
  refine Measurable.of_comap_le ?_; rw [onlineFiltration_def]; exact le_sup_left

/-- Every arrival $X_s$ with $s < k$ is measurable with respect to `onlineFiltration ξ X k`. -/
lemma measurable_arrival_onlineFiltration (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ)
    {s : Fin T} {k : ℕ} (hs : s.1 < k) :
    Measurable[onlineFiltration ξ X k] (X s) := by
  refine Measurable.of_comap_le ?_
  rw [onlineFiltration_def]; exact le_sup_of_le_right (le_iSup₂_of_le s hs le_rfl)

/-- `onlineFiltration ξ X k` coincides with the pullback $\sigma$-algebra of the bundled history map
$\omega \mapsto (\xi(\omega), (X_s(\omega))_{s < k})$. -/
lemma onlineFiltration_eq_comap (ξ : Ω → Ξ) (X : Fin T → Ω → Fin n → ℝ) (k : ℕ) :
    onlineFiltration ξ X k =
      MeasurableSpace.comap
        (fun ω ↦ (ξ ω, fun s : {s : Fin T // s.1 < k} ↦ X s.1 ω)) inferInstance := by
  let hist : Ω → Ξ × ({s : Fin T // s.1 < k} → Fin n → ℝ) := fun ω ↦ (ξ ω, fun s ↦ X s.1 ω)
  have hhist : Measurable[MeasurableSpace.comap hist inferInstance] hist :=
    Measurable.of_comap_le le_rfl
  refine le_antisymm ?_ ?_
  · rw [onlineFiltration_def]
    refine sup_le (measurable_fst.comp hhist).comap_le (iSup₂_le fun s hs ↦ ?_)
    exact (((measurable_pi_apply (⟨s, hs⟩ : {r : Fin T // r.1 < k})).comp
      measurable_snd).comp hhist).comap_le
  · exact ((measurable_aux_onlineFiltration ξ X k).prodMk
      (measurable_pi_of_eval (onlineFiltration ξ X k)
        fun s ↦ measurable_arrival_onlineFiltration ξ X s.2)).comap_le

end Filtration

/-- When $\xi$ and every $X_s$ are measurable on $(\Omega, \mathcal{F})$, every filtration level
`onlineFiltration ξ X k` is a sub-$\sigma$-algebra of $\mathcal{F}$. -/
lemma onlineFiltration_le {T n : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ξ : Ω → Ξ} {X : Fin T → Ω → Fin n → ℝ}
    (hξ : Measurable ξ) (hX : ∀ s, Measurable (X s)) (k : ℕ) :
    onlineFiltration ξ X k ≤ mΩ := by
  rw [onlineFiltration_def]; exact sup_le hξ.comap_le (iSup₂_le fun s _ ↦ (hX s).comap_le)

/-- Predicate stating that $(\Omega, P, \xi, X, \sigma)$ is a stochastic online sign-balancing
algorithm for arrival measure $\mu$ on $\mathbb{R}^n$ at horizon $T$: $P$ is a probability measure,
$\xi$ and $X_t$ are measurable, $X = (X_0, \dots, X_{T-1})$ has i.i.d.\ law $\mu^{\otimes T}$
independent of $\xi$, $\sigma(\omega) \in \{-1, 1\}^T$ everywhere, and each $\sigma_t$ is
$\mathcal{F}_{t+1}$-measurable. -/
def IsOnlineAlgorithm {n T : ℕ} (μ : Measure (Fin n → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Ξ : Type*} [MeasurableSpace Ξ] (ξ : Ω → Ξ)
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable ξ ∧ (∀ t, Measurable (X t)) ∧
    Measure.map (fun ω t ↦ X t ω) P = Measure.pi (fun _ : Fin T ↦ μ) ∧
    ProbabilityTheory.IndepFun ξ (fun ω t ↦ X t ω) P ∧
    (∀ ω, IsSignVector (fun t ↦ σ t ω)) ∧
    ∀ t : Fin T, Measurable[onlineFiltration ξ X (t.1 + 1)] (σ t)

lemma isOnlineAlgorithm_def {n T : ℕ} (μ : Measure (Fin n → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Ξ : Type*} [MeasurableSpace Ξ] (ξ : Ω → Ξ)
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) :
    IsOnlineAlgorithm μ P ξ X σ =
      (IsProbabilityMeasure P ∧ Measurable ξ ∧ (∀ t, Measurable (X t)) ∧
        Measure.map (fun ω t ↦ X t ω) P = Measure.pi (fun _ : Fin T ↦ μ) ∧
        ProbabilityTheory.IndepFun ξ (fun ω t ↦ X t ω) P ∧
        (∀ ω, IsSignVector (fun t ↦ σ t ω)) ∧
        ∀ t : Fin T, Measurable[onlineFiltration ξ X (t.1 + 1)] (σ t)) := by rfl

@[grind =] lemma isOnlineAlgorithm_iff {n T : ℕ} {μ : Measure (Fin n → ℝ)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Ω → Ξ}
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ} :
    IsOnlineAlgorithm μ P ξ X σ ↔
      IsProbabilityMeasure P ∧ Measurable ξ ∧ (∀ t, Measurable (X t)) ∧
        Measure.map (fun ω t ↦ X t ω) P = Measure.pi (fun _ : Fin T ↦ μ) ∧
        ProbabilityTheory.IndepFun ξ (fun ω t ↦ X t ω) P ∧
        (∀ ω, IsSignVector (fun t ↦ σ t ω)) ∧
        ∀ t : Fin T, Measurable[onlineFiltration ξ X (t.1 + 1)] (σ t) := by exact Iff.rfl

section Projections

variable {n T : ℕ} {μ : Measure (Fin n → ℝ)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Ω → Ξ} {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}

lemma IsOnlineAlgorithm.isProb (h : IsOnlineAlgorithm μ P ξ X σ) : IsProbabilityMeasure P := h.1

lemma IsOnlineAlgorithm.measurable_aux (h : IsOnlineAlgorithm μ P ξ X σ) : Measurable ξ := h.2.1

lemma IsOnlineAlgorithm.measurable_arrival (h : IsOnlineAlgorithm μ P ξ X σ) (t : Fin T) :
    Measurable (X t) := h.2.2.1 t

lemma IsOnlineAlgorithm.measurable_arrivals (h : IsOnlineAlgorithm μ P ξ X σ) :
    Measurable (fun ω t ↦ X t ω) := Measurable.of_eval h.measurable_arrival

lemma IsOnlineAlgorithm.map_arrivals (h : IsOnlineAlgorithm μ P ξ X σ) :
    Measure.map (fun ω t ↦ X t ω) P = Measure.pi (fun _ : Fin T ↦ μ) := h.2.2.2.1

lemma IsOnlineAlgorithm.indepFun_aux (h : IsOnlineAlgorithm μ P ξ X σ) :
    ProbabilityTheory.IndepFun ξ (fun ω t ↦ X t ω) P := h.2.2.2.2.1

lemma IsOnlineAlgorithm.isSignVector (h : IsOnlineAlgorithm μ P ξ X σ) (ω : Ω) :
    IsSignVector (fun t ↦ σ t ω) := h.2.2.2.2.2.1 ω

lemma IsOnlineAlgorithm.measurable_sign_onlineFiltration (h : IsOnlineAlgorithm μ P ξ X σ)
    (t : Fin T) : Measurable[onlineFiltration ξ X (t.1 + 1)] (σ t) := h.2.2.2.2.2.2 t

/-- Every sign coordinate $\sigma_t$ of a stochastic online algorithm is measurable on the ambient
sample space $(\Omega, \mathcal{F})$. -/
lemma IsOnlineAlgorithm.measurable_sign (h : IsOnlineAlgorithm μ P ξ X σ) (t : Fin T) :
    Measurable (σ t) :=
  (h.measurable_sign_onlineFiltration t).mono
    (onlineFiltration_le h.measurable_aux h.measurable_arrival (t.1 + 1)) le_rfl

/-- Under `[IsProbabilityMeasure μ]`, each single arrival $X_t$ has marginal law $\mu$. -/
lemma IsOnlineAlgorithm.map_arrival [IsProbabilityMeasure μ] (h : IsOnlineAlgorithm μ P ξ X σ)
    (t : Fin T) : Measure.map (X t) P = μ := by
  have heval : X t = Function.eval t ∘ fun ω s ↦ X s ω := rfl
  rw [heval, ← Measure.map_map (measurable_pi_apply t) h.measurable_arrivals, h.map_arrivals]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin T ↦ μ) t).map_eq

private noncomputable def splitArrivalsMap (n T k : ℕ) :
    (Fin T → Fin n → ℝ) →
      ({s : Fin T // s.1 < k} → Fin n → ℝ) × ({s : Fin T // k ≤ s.1} → Fin n → ℝ) :=
  Prod.map id
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : {s : Fin T // k ≤ s.1} ↦ Fin n → ℝ)
        (Equiv.subtypeEquivRight fun _ : Fin T ↦ not_lt)) ∘
    ⇑(MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin T ↦ Fin n → ℝ) (fun s : Fin T ↦ s.1 < k))

private lemma measurePreserving_splitArrivalsMap [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (splitArrivalsMap n T k)
      (Measure.pi (fun _ : Fin T ↦ μ))
      ((Measure.pi (fun _ : {s : Fin T // s.1 < k} ↦ μ)).prod
        (Measure.pi (fun _ : {s : Fin T // k ≤ s.1} ↦ μ))) := by
  refine ((MeasurePreserving.id _).prod
    (measurePreserving_piCongrLeft (fun _ : {s : Fin T // k ≤ s.1} ↦ μ)
      (Equiv.subtypeEquivRight fun _ : Fin T ↦ not_lt))).comp ?_
  exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ μ) (fun s : Fin T ↦ s.1 < k)

private lemma splitArrivalsMap_fst (k : ℕ) (x : Fin T → Fin n → ℝ) :
    (splitArrivalsMap n T k x).1 = fun s : {s : Fin T // s.1 < k} ↦ x s.1 := rfl

private lemma splitArrivalsMap_snd (k : ℕ) (x : Fin T → Fin n → ℝ) :
    (splitArrivalsMap n T k x).2 = fun s : {s : Fin T // k ≤ s.1} ↦ x s.1 := by
  ext s i
  let e : {r : Fin T // ¬ r.1 < k} ≃ {r : Fin T // k ≤ r.1} :=
    Equiv.subtypeEquivRight fun _ ↦ not_lt
  have hs : s = e ⟨s.1, not_lt.mpr s.2⟩ := rfl
  change MeasurableEquiv.piCongrLeft (fun _ : {r : Fin T // k ≤ r.1} ↦ Fin n → ℝ) e
    (fun r : {r : Fin T // ¬ r.1 < k} ↦ x r.1) s i = x s.1 i
  rw [hs, MeasurableEquiv.piCongrLeft_apply_apply]; rfl

/-- Future-block distribution: for any cutoff $k \in \mathbb{N}$ and probability measure $\mu$, the
future arrival tuple $(X_s)_{k \le s < T}$ has i.i.d.\ law $\mu^{\otimes \{s : k \le s\}}$. -/
theorem IsOnlineAlgorithm.map_future [IsProbabilityMeasure μ] (h : IsOnlineAlgorithm μ P ξ X σ)
    (k : ℕ) :
    Measure.map (fun ω (s : {s : Fin T // k ≤ s.1}) ↦ X s.1 ω) P =
      Measure.pi (fun _ : {s : Fin T // k ≤ s.1} ↦ μ) := by
  have hmp := measurePreserving_splitArrivalsMap (n := n) (T := T) (μ := μ) k
  have hcomp : (fun ω (s : {s : Fin T // k ≤ s.1}) ↦ X s.1 ω) =
      (Prod.snd ∘ splitArrivalsMap n T k) ∘ (fun ω t ↦ X t ω) := by
    ext ω s i
    exact (congr_fun (congr_fun (splitArrivalsMap_snd k (fun t ↦ X t ω)) s) i).symm
  rw [hcomp, ← Measure.map_map (measurable_snd.comp hmp.measurable) h.measurable_arrivals,
    h.map_arrivals, ← Measure.map_map measurable_snd hmp.measurable, hmp.map_eq,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Future-block independence: for any cutoff $k \in \mathbb{N}$ and probability measure $\mu$, the
$\sigma$-algebra generated by the future arrivals $(X_s)_{k \le s < T}$ is independent of the
past arrival filtration `onlineFiltration ξ X k` under $P$. -/
theorem IsOnlineAlgorithm.indep_future [IsProbabilityMeasure μ] (h : IsOnlineAlgorithm μ P ξ X σ)
    (k : ℕ) :
    ProbabilityTheory.Indep (onlineFiltration ξ X k)
      (MeasurableSpace.comap
        (fun ω (s : {s : Fin T // k ≤ s.1}) ↦ X s.1 ω) inferInstance) P := by
  have : IsProbabilityMeasure P := h.isProb
  let ν : Measure Ξ := Measure.map ξ P
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff h.measurable_aux.aemeasurable).mpr h.isProb
  let μ_past : Measure ({s : Fin T // s.1 < k} → Fin n → ℝ) := Measure.pi fun _ ↦ μ
  let μ_fut : Measure ({s : Fin T // k ≤ s.1} → Fin n → ℝ) := Measure.pi fun _ ↦ μ
  let U : Ω → Ξ × ({s : Fin T // s.1 < k} → Fin n → ℝ) := fun ω ↦ (ξ ω, fun s ↦ X s.1 ω)
  let F : Ω → {s : Fin T // k ≤ s.1} → Fin n → ℝ := fun ω s ↦ X s.1 ω
  have hU_meas : Measurable U :=
    h.measurable_aux.prodMk (Measurable.of_eval fun s ↦ h.measurable_arrival s.1)
  have hF_meas : Measurable F := Measurable.of_eval fun s ↦ h.measurable_arrival s.1
  let Φ : Ξ × (Fin T → Fin n → ℝ) →
      (Ξ × ({s : Fin T // s.1 < k} → Fin n → ℝ)) × ({s : Fin T // k ≤ s.1} → Fin n → ℝ) :=
    ⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (splitArrivalsMap n T k)
  have hΦ_mp : MeasurePreserving Φ (ν.prod (Measure.pi fun _ : Fin T ↦ μ))
      ((ν.prod μ_past).prod μ_fut) :=
    ((MeasureTheory.measurePreserving_prodAssoc ν μ_past μ_fut).symm).comp
      ((MeasurePreserving.id ν).prod (measurePreserving_splitArrivalsMap (μ := μ) k))
  have hjoint_eq : (fun ω ↦ (U ω, F ω)) = Φ ∘ (fun ω ↦ (ξ ω, fun t ↦ X t ω)) := by
    ext ω : 1
    exact Prod.ext (Prod.ext rfl (splitArrivalsMap_fst k (fun t ↦ X t ω)).symm)
      (splitArrivalsMap_snd k (fun t ↦ X t ω)).symm
  have hmap_joint : Measure.map (fun ω ↦ (U ω, F ω)) P = (ν.prod μ_past).prod μ_fut := by
    rw [hjoint_eq, ← Measure.map_map hΦ_mp.measurable
      (h.measurable_aux.prodMk h.measurable_arrivals),
      h.indepFun_aux.map_prod_eq_prod_map_map h.measurable_aux.aemeasurable
        h.measurable_arrivals.aemeasurable, h.map_arrivals]
    exact hΦ_mp.map_eq
  have hmap_U : Measure.map U P = ν.prod μ_past := by
    have hU_fst : U = Prod.fst ∘ fun ω ↦ (U ω, F ω) := rfl
    rw [hU_fst, ← Measure.map_map measurable_fst (hU_meas.prodMk hF_meas), hmap_joint,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hindUF : IndepFun U F P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hF_meas.aemeasurable,
      hmap_joint, hmap_U, h.map_future k]
  rw [onlineFiltration_eq_comap]
  exact (IndepFun_iff_Indep U F P).mp hindUF

/-- Horizon tail restriction: for $k + m = T$ and `[IsProbabilityMeasure μ]`, bundling the seed
$\xi$ with the first $k$ arrivals $(X_0, \dots, X_{k-1})$ turns the remaining $m$ arrivals and
signs $(X_{k+j}, \sigma_{k+j})_{j < m}$ into a stochastic online algorithm for $(\mu, m)$. -/
theorem IsOnlineAlgorithm.dropPrefix [IsProbabilityMeasure μ] (h : IsOnlineAlgorithm μ P ξ X σ)
    {k m : ℕ} (hk : k + m = T) :
    IsOnlineAlgorithm μ P
      (fun ω ↦ (ξ ω, fun j : Fin k ↦ X ⟨j.1, by omega⟩ ω))
      (fun (j : Fin m) ω ↦ X ⟨k + j.1, by omega⟩ ω)
      (fun (j : Fin m) ω ↦ σ ⟨k + j.1, by omega⟩ ω) := by
  have : IsProbabilityMeasure P := h.isProb
  let ξ' : Ω → Ξ × (Fin k → Fin n → ℝ) := fun ω ↦ (ξ ω, fun j ↦ X ⟨j.1, by omega⟩ ω)
  let X' : Fin m → Ω → Fin n → ℝ := fun j ω ↦ X ⟨k + j.1, by omega⟩ ω
  let e_fut : {s : Fin T // k ≤ s.1} ≃ Fin m :=
    { toFun := fun s ↦ ⟨s.1.1 - k, by have := s.1.isLt; have := s.2; omega⟩
      invFun := fun j ↦ ⟨⟨k + j.1, by have := j.isLt; omega⟩, Nat.le_add_right k j.1⟩
      left_inv := fun s ↦ by ext; dsimp; have := s.2; omega
      right_inv := fun j ↦ by ext; dsimp; omega }
  have hX'_eq : (fun ω (j : Fin m) ↦ X' j ω) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ Fin n → ℝ) e_fut) ∘
        (fun ω (s : {s : Fin T // k ≤ s.1}) ↦ X s.1 ω) := by
    ext ω j i
    have hj : j = e_fut (e_fut.symm j) := (e_fut.right_inv j).symm
    conv_rhs => rw [Function.comp_apply, hj, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  refine ⟨h.isProb,
    h.measurable_aux.prodMk (Measurable.of_eval fun j ↦ h.measurable_arrival _),
    fun j ↦ h.measurable_arrival _, ?_, ?_,
    fun ω j ↦ h.isSignVector ω ⟨k + j.1, by omega⟩, fun j ↦ ?_⟩
  · rw [hX'_eq,
      ← Measure.map_map (MeasurableEquiv.piCongrLeft _ e_fut).measurable
        (Measurable.of_eval fun s ↦ h.measurable_arrival s.1), h.map_future k]
    exact (measurePreserving_piCongrLeft (fun _ : Fin m ↦ μ) e_fut).map_eq
  · rw [IndepFun_iff_Indep]
    have hle_left : MeasurableSpace.comap ξ' inferInstance ≤ onlineFiltration ξ X k :=
      ((measurable_aux_onlineFiltration ξ X k).prodMk
        (measurable_pi_of_eval (onlineFiltration ξ X k) fun j : Fin k ↦
          measurable_arrival_onlineFiltration ξ X j.isLt)).comap_le
    have hle_right : MeasurableSpace.comap (fun ω j ↦ X' j ω) inferInstance ≤
        MeasurableSpace.comap
          (fun ω (s : {s : Fin T // k ≤ s.1}) ↦ X s.1 ω) inferInstance := by
      rw [hX'_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (MeasurableEquiv.piCongrLeft _ e_fut).measurable.comap_le
    exact indep_of_indep_of_le (h.indep_future k) hle_left hle_right
  · have hfil : onlineFiltration ξ X (k + j.1 + 1) ≤ onlineFiltration ξ' X' (j.1 + 1) := by
      rw [onlineFiltration_def]
      refine sup_le
        (measurable_fst.comp (measurable_aux_onlineFiltration ξ' X' (j.1 + 1))).comap_le
        (iSup₂_le fun s hs ↦ ?_)
      by_cases hsk : s.1 < k
      · have hs_eq : X s = (Function.eval (⟨s.1, hsk⟩ : Fin k) ∘ Prod.snd) ∘ ξ' := rfl
        rw [hs_eq]
        exact (((measurable_pi_apply _).comp measurable_snd).comp
          (measurable_aux_onlineFiltration ξ' X' (j.1 + 1))).comap_le
      · let r : Fin m := ⟨s.1 - k, by omega⟩
        have hs_eq : X s = X' r := by congr 1; ext; dsimp [r]; omega
        rw [hs_eq]
        exact (measurable_arrival_onlineFiltration ξ' X' (by dsimp [r]; omega)).comap_le
    exact (h.measurable_sign_onlineFiltration ⟨k + j.1, by omega⟩).mono hfil le_rfl

end Projections

/-- Causal Borel policy constructor: on the canonical product probability space
$\Omega = (\mathbb{R}^n)^T \times \Xi$ with measure $\mu^{\otimes T} \otimes \nu$, projections
$\xi = \mathrm{pr}_2$ and $X_t(\omega) = \omega_1(t)$, any sign process $\sigma_t(\omega) =
g_t(\omega_2, (\omega_1(0), \dots, \omega_1(t)))$ defined via Borel-measurable maps $g_t$ is a
stochastic online algorithm for $(\mu, T)$. -/
theorem IsOnlineAlgorithm.ofCausalPolicy {n T : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {σ : Fin T → (Fin T → Fin n → ℝ) × Ξ → ℝ}
    (hσ_sign : ∀ ω, IsSignVector (fun t ↦ σ t ω))
    (hσ_causal : ∀ t : Fin T, ∃ g : Ξ × (Fin (t.1 + 1) → Fin n → ℝ) → ℝ,
      Measurable g ∧ ∀ ω : (Fin T → Fin n → ℝ) × Ξ,
        σ t ω = g (ω.2, fun j ↦ ω.1 ⟨j.1, by omega⟩)) :
    IsOnlineAlgorithm μ ((Measure.pi (fun _ : Fin T ↦ μ)).prod ν)
      Prod.snd (fun t ω ↦ ω.1 t) σ := by
  let Ω := (Fin T → Fin n → ℝ) × Ξ
  let X₀ : Fin T → Ω → Fin n → ℝ := fun s ω ↦ ω.1 s
  have hmap_fst : Measure.map (fun ω : Ω ↦ fun t ↦ ω.1 t)
      ((Measure.pi (fun _ : Fin T ↦ μ)).prod ν) = Measure.pi (fun _ : Fin T ↦ μ) := by
    change Measure.map Prod.fst ((Measure.pi (fun _ : Fin T ↦ μ)).prod ν) = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨inferInstance, measurable_snd,
    fun t ↦ (measurable_pi_apply t).comp measurable_fst, hmap_fst,
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm,
    hσ_sign, fun t ↦ ?_⟩
  obtain ⟨g, hg_meas, hg_eq⟩ := hσ_causal t
  have hσ_eq : σ t = fun ω : Ω ↦ g (ω.2, fun j : Fin (t.1 + 1) ↦ ω.1 ⟨j.1, by omega⟩) :=
    funext hg_eq
  rw [hσ_eq]
  exact hg_meas.comp ((measurable_aux_onlineFiltration Prod.snd X₀ (t.1 + 1)).prodMk
    (measurable_pi_of_eval (onlineFiltration Prod.snd X₀ (t.1 + 1)) fun j : Fin (t.1 + 1) ↦
      measurable_arrival_onlineFiltration Prod.snd X₀ j.isLt))

end OnlineAlgorithms

/-! ### Section 3: Online Prefix Discrepancy and Optimal Expected Discrepancy -/

section DiscrepancyFunctionals

section SamplePath

variable {n T : ℕ} {Ω : Type*}

/-- Online prefix discrepancy $\max_{t \in \mathrm{Fin}\,T} \lVert \sum_{s \le t} \sigma_s(\omega)
X_s(\omega) \rVert_\infty$ at sample point $\omega$ (equal to $0$ when $T = 0$). -/
noncomputable def onlinePrefixDiscrepancy
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) : ℝ :=
  (((Finset.univ : Finset (Fin T)).sup
    (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ)

lemma onlinePrefixDiscrepancy_def (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) :
    onlinePrefixDiscrepancy X σ = fun ω ↦ (((Finset.univ : Finset (Fin T)).sup
      (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ) := by rfl

lemma onlinePrefixDiscrepancy_apply (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) :
    onlinePrefixDiscrepancy X σ ω = (((Finset.univ : Finset (Fin T)).sup
      (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ) := by rfl

@[simp, grind =] lemma onlinePrefixDiscrepancy_zero
    (X : Fin 0 → Ω → Fin n → ℝ) (σ : Fin 0 → Ω → ℝ) (ω : Ω) :
    onlinePrefixDiscrepancy X σ ω = 0 := by simp [onlinePrefixDiscrepancy_apply]

/-- Nonnegativity of `PaperLib.Discrepancy.onlinePrefixDiscrepancy`. -/
lemma onlinePrefixDiscrepancy_nonneg (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) :
    0 ≤ onlinePrefixDiscrepancy X σ ω := by
  rw [onlinePrefixDiscrepancy_apply]; exact NNReal.coe_nonneg _

/-- Terminal discrepancy $\lVert \sum_{s \in \mathrm{Fin}\,T} \sigma_s(\omega) X_s(\omega)
\rVert_\infty$ at sample point $\omega$. -/
noncomputable def terminalDiscrepancy
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) : ℝ :=
  ‖∑ s : Fin T, σ s ω • X s ω‖

lemma terminalDiscrepancy_def (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) :
    terminalDiscrepancy X σ = fun ω ↦ ‖∑ s : Fin T, σ s ω • X s ω‖ := by rfl

lemma terminalDiscrepancy_apply (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) :
    terminalDiscrepancy X σ ω = ‖∑ s : Fin T, σ s ω • X s ω‖ := by rfl

@[simp, grind =] lemma terminalDiscrepancy_zero
    (X : Fin 0 → Ω → Fin n → ℝ) (σ : Fin 0 → Ω → ℝ) (ω : Ω) :
    terminalDiscrepancy X σ ω = 0 := by simp [terminalDiscrepancy_apply]

/-- Nonnegativity of `PaperLib.Discrepancy.terminalDiscrepancy`. -/
lemma terminalDiscrepancy_nonneg (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) :
    0 ≤ terminalDiscrepancy X σ ω := by rw [terminalDiscrepancy_apply]; exact norm_nonneg _

/-- Every partial signed sum $\sum_{s \le t} \sigma_s(\omega) X_s(\omega)$ has supremum norm bounded
by `onlinePrefixDiscrepancy X σ ω`. -/
lemma norm_prefixSum_le_onlinePrefixDiscrepancy
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) (t : Fin T) :
    ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖ ≤ onlinePrefixDiscrepancy X σ ω := by
  rw [onlinePrefixDiscrepancy_apply, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun r ↦ ‖∑ s ∈ Finset.Iic r, σ s ω • X s ω‖₊)
    (Finset.mem_univ t)

/-- For $T \ge 1$, terminal discrepancy is bounded above by online prefix discrepancy. -/
theorem terminalDiscrepancy_le_onlinePrefixDiscrepancy [NeZero T]
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ) (ω : Ω) :
    terminalDiscrepancy X σ ω ≤ onlinePrefixDiscrepancy X σ ω := by
  let t_top : Fin T := ⟨T - 1, Nat.sub_lt (NeZero.pos T) zero_lt_one⟩
  have hIic : Finset.Iic t_top = Finset.univ := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, t_top]
    exact Nat.le_sub_one_of_lt s.isLt
  rw [terminalDiscrepancy_apply, ← hIic]
  exact norm_prefixSum_le_onlinePrefixDiscrepancy X σ ω t_top

/-- Characterization of `onlinePrefixDiscrepancy X σ ω ≤ C` (for $C \ge 0$) in terms of all
row-wise prefix inner products. -/
theorem onlinePrefixDiscrepancy_le_iff
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ} {ω : Ω} {C : ℝ} (hC : 0 ≤ C) :
    onlinePrefixDiscrepancy X σ ω ≤ C ↔
      ∀ t : Fin T, ∀ i : Fin n,
        |prefixInner (fun s ↦ X s ω i) (fun s ↦ σ s ω) (t.1 + 1)| ≤ C := by
  rw [onlinePrefixDiscrepancy_apply]
  have hsup : (((Finset.univ : Finset (Fin T)).sup
        (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ) ≤ C ↔
      ∀ t : Fin T, ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖ ≤ C := by
    lift C to ℝ≥0 using hC; norm_cast; simp [Finset.sup_le_iff, ← NNReal.coe_le_coe]
  rw [hsup]
  refine forall_congr' fun t ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hC]
  refine forall_congr' fun i ↦ ?_
  rw [prefixInner_eq_sum_Iic, Real.norm_eq_abs]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Lower bound on `onlinePrefixDiscrepancy X σ ω` from any prefix time $t$ and row $i$. -/
lemma le_onlinePrefixDiscrepancy_of_prefixInner
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ} {ω : Ω} {t : Fin T} {i : Fin n} {M : ℝ}
    (h : M ≤ |prefixInner (fun s ↦ X s ω i) (fun s ↦ σ s ω) (t.1 + 1)|) :
    M ≤ onlinePrefixDiscrepancy X σ ω :=
  h.trans
    (((onlinePrefixDiscrepancy_le_iff (onlinePrefixDiscrepancy_nonneg X σ ω)).mp le_rfl) t i)

/-- Lower bound on `terminalDiscrepancy X σ ω` from the full-horizon inner product of row $i$. -/
lemma le_terminalDiscrepancy_of_prefixInner
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ} {ω : Ω} {i : Fin n} {M : ℝ}
    (h : M ≤ |prefixInner (fun s ↦ X s ω i) (fun s ↦ σ s ω) T|) :
    M ≤ terminalDiscrepancy X σ ω := by
  refine h.trans ?_
  rw [prefixInner_self, terminalDiscrepancy_apply]
  simpa only [Real.norm_eq_abs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    norm_le_pi_norm (∑ s : Fin T, σ s ω • X s ω) i

/-- Triangle-inequality bound `onlinePrefixDiscrepancy X σ ω ≤ ∑ s, ‖X s ω‖` when
$\sigma(\omega)$ is a sign vector. -/
lemma onlinePrefixDiscrepancy_le_sum_norm
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ} {ω : Ω}
    (hσ : IsSignVector (fun s ↦ σ s ω)) :
    onlinePrefixDiscrepancy X σ ω ≤ ∑ s : Fin T, ‖X s ω‖ := by
  rw [onlinePrefixDiscrepancy_le_iff (Finset.sum_nonneg fun s _ ↦ norm_nonneg (X s ω))]
  intro t i; rw [prefixInner_eq_sum_Iic]
  calc |∑ s ∈ Finset.Iic t, X s ω i * σ s ω|
    _ ≤ ∑ s ∈ Finset.Iic t, |X s ω i * σ s ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ Finset.Iic t, |X s ω i| :=
      Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, hσ.abs_eq_one s, mul_one]
    _ ≤ ∑ s ∈ Finset.Iic t, ‖X s ω‖ := Finset.sum_le_sum fun s _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (X s ω) i
    _ ≤ ∑ s : Fin T, ‖X s ω‖ := Finset.sum_le_univ_sum_of_nonneg fun s ↦ norm_nonneg (X s ω)

end SamplePath

/-- Borel measurability of `PaperLib.Discrepancy.onlinePrefixDiscrepancy`. -/
theorem Measurable.onlinePrefixDiscrepancy {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (hσ : ∀ s, Measurable (σ s)) :
    Measurable (PaperLib.Discrepancy.onlinePrefixDiscrepancy X σ) := by
  rw [onlinePrefixDiscrepancy_def]
  have hterm : ∀ t : Fin T,
      Measurable (fun ω ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) := fun t ↦
    continuous_nnNorm.measurable.comp
      (Finset.measurable_sum (Finset.Iic t) fun s _ ↦ (hσ s).smul (hX s))
  suffices hsup : ∀ S : Finset (Fin T),
      Measurable
        (fun ω ↦ ((S.sup (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ)) from
    hsup Finset.univ
  intro S; classical
  induction S using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a S _ ih =>
    have heq : (fun ω ↦ (((insert a S).sup
          (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ)) =
        fun ω ↦ max ((‖∑ s ∈ Finset.Iic a, σ s ω • X s ω‖₊ : ℝ≥0) : ℝ)
          ((S.sup (fun t ↦ ‖∑ s ∈ Finset.Iic t, σ s ω • X s ω‖₊) : ℝ≥0) : ℝ) := by
      ext ω; rw [Finset.sup_insert]; rfl
    rw [heq]; exact (NNReal.continuous_coe.measurable.comp (hterm a)).max ih

/-- Borel measurability of `PaperLib.Discrepancy.terminalDiscrepancy`. -/
theorem Measurable.terminalDiscrepancy {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (hσ : ∀ s, Measurable (σ s)) :
    Measurable (PaperLib.Discrepancy.terminalDiscrepancy X σ) := by
  rw [terminalDiscrepancy_def]
  exact continuous_norm.measurable.comp
    (Finset.measurable_sum Finset.univ fun s _ ↦ (hσ s).smul (hX s))

private lemma integrable_sum_univ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : ι, f i ω) P := by
  suffices hS : ∀ S : Finset ι, Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P from hS Finset.univ
  intro S; classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simpa only [Finset.sum_insert ha] using (hf a).fun_add ih

/-- Integrability of `PaperLib.Discrepancy.onlinePrefixDiscrepancy` when each arrival norm is
integrable and $\sigma(\omega)$ is a sign vector. -/
theorem integrable_onlinePrefixDiscrepancy {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (hσ : ∀ s, Measurable (σ s))
    (hsign : ∀ ω, IsSignVector (fun s ↦ σ s ω))
    (hint : ∀ s, Integrable (fun ω ↦ ‖X s ω‖) P) :
    Integrable (onlinePrefixDiscrepancy X σ) P := by
  refine (integrable_sum_univ hint).mono'
    (Measurable.onlinePrefixDiscrepancy hX hσ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (onlinePrefixDiscrepancy_nonneg X σ ω)]
  exact onlinePrefixDiscrepancy_le_sum_norm (hsign ω)

/-- Integrability of `PaperLib.Discrepancy.onlinePrefixDiscrepancy` on a finite measure space when
arrivals are uniformly norm-bounded. -/
theorem integrable_onlinePrefixDiscrepancy_of_norm_le {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (hσ : ∀ s, Measurable (σ s))
    (hsign : ∀ ω, IsSignVector (fun s ↦ σ s ω)) {B : ℝ} (hB : ∀ s ω, ‖X s ω‖ ≤ B) :
    Integrable (onlinePrefixDiscrepancy X σ) P :=
  integrable_onlinePrefixDiscrepancy hX hσ hsign fun s ↦
    (integrable_const B).mono' (continuous_norm.measurable.comp (hX s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB s ω)

/-- For any stochastic online algorithm for $(\mu, T)$ where $\mu$ is a probability measure with
integrable norm, `onlinePrefixDiscrepancy X σ` is integrable under $P$. -/
theorem IsOnlineAlgorithm.integrable_onlinePrefixDiscrepancy {n T : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Ω → Ξ}
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}
    (h : IsOnlineAlgorithm μ P ξ X σ) (hμ : Integrable (fun x : Fin n → ℝ ↦ ‖x‖) μ) :
    Integrable (onlinePrefixDiscrepancy X σ) P := by
  refine PaperLib.Discrepancy.integrable_onlinePrefixDiscrepancy h.measurable_arrival
    h.measurable_sign h.isSignVector fun s ↦ ?_
  have hmap := h.map_arrival s
  rw [← hmap] at hμ
  exact
    (integrable_map_measure hμ.aestronglyMeasurable (h.measurable_arrival s).aemeasurable).mp hμ

/-- Optimal expected online prefix discrepancy $\mathrm{ondisc}(\mu, T)$, defined as the infimum
of $\mathbb{E}_P[\mathrm{disc}_{\mathrm{pre}}(X, \sigma)]$ over all integrable `Type 0` stochastic
online algorithms for $(\mu, T)$. -/
noncomputable def optimalExpectedOnlineDiscrepancy {n : ℕ}
    (μ : Measure (Fin n → ℝ)) (T : ℕ) : ℝ :=
  sInf {E : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (Ξ : Type) (mΞ : MeasurableSpace Ξ) (ξ : Ω → Ξ)
    (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ),
    @IsOnlineAlgorithm n T μ Ω mΩ P Ξ mΞ ξ X σ ∧
    @Integrable ℝ _ _ Ω mΩ (onlinePrefixDiscrepancy X σ) P ∧
    E = @integral Ω ℝ _ _ mΩ P (onlinePrefixDiscrepancy X σ)}

lemma optimalExpectedOnlineDiscrepancy_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (T : ℕ) :
    optimalExpectedOnlineDiscrepancy μ T =
      sInf {E : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
        (Ξ : Type) (mΞ : MeasurableSpace Ξ) (ξ : Ω → Ξ)
        (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ),
        @IsOnlineAlgorithm n T μ Ω mΩ P Ξ mΞ ξ X σ ∧
        @Integrable ℝ _ _ Ω mΩ (onlinePrefixDiscrepancy X σ) P ∧
        E = @integral Ω ℝ _ _ mΩ P (onlinePrefixDiscrepancy X σ)} := by rfl

/-- `PaperLib.Discrepancy.optimalExpectedOnlineDiscrepancy` is always nonnegative. -/
theorem optimalExpectedOnlineDiscrepancy_nonneg {n : ℕ} (μ : Measure (Fin n → ℝ)) (T : ℕ) :
    0 ≤ optimalExpectedOnlineDiscrepancy μ T := by
  rw [optimalExpectedOnlineDiscrepancy_def]
  refine Real.sInf_nonneg ?_
  rintro E ⟨Ω, mΩ, P, _, _, _, X, σ, _, _, rfl⟩
  let _ : MeasurableSpace Ω := mΩ
  exact integral_nonneg fun ω ↦ onlinePrefixDiscrepancy_nonneg X σ ω

/-- Witness upper bound: any integrable `Type 0` stochastic online algorithm upper-bounds
`optimalExpectedOnlineDiscrepancy μ T` by its expected online prefix discrepancy. -/
theorem optimalExpectedOnlineDiscrepancy_le_integral {n T : ℕ} {μ : Measure (Fin n → ℝ)}
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [mΞ : MeasurableSpace Ξ] {ξ : Ω → Ξ}
    {X : Fin T → Ω → Fin n → ℝ} {σ : Fin T → Ω → ℝ}
    (halg : IsOnlineAlgorithm μ P ξ X σ)
    (hint : Integrable (onlinePrefixDiscrepancy X σ) P) :
    optimalExpectedOnlineDiscrepancy μ T ≤ ∫ ω, onlinePrefixDiscrepancy X σ ω ∂P := by
  rw [optimalExpectedOnlineDiscrepancy_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Ω, mΩ, P, Ξ, mΞ, ξ, X, σ, halg, hint, rfl⟩
  rintro E ⟨Ω', mΩ', P', _, _, _, X', σ', _, _, rfl⟩
  let _ : MeasurableSpace Ω' := mΩ'
  exact integral_nonneg fun ω ↦ onlinePrefixDiscrepancy_nonneg X' σ' ω

/-- Markov lower bound for `PaperLib.Discrepancy.optimalExpectedOnlineDiscrepancy`: if $\mu$ is a
probability measure with integrable norm, $0 \le M$, and every `Type 0` stochastic online algorithm
satisfies $p \le P(\mathrm{disc}_{\mathrm{pre}}(X, \sigma) \ge M)$, then
$p M \le \mathrm{ondisc}(\mu, T)$. -/
theorem mul_le_optimalExpectedOnlineDiscrepancy {n T : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : Fin n → ℝ ↦ ‖x‖) μ)
    {M p : ℝ} (hM : 0 ≤ M)
    (hlow : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (Ξ : Type) [MeasurableSpace Ξ] (ξ : Ω → Ξ)
      (X : Fin T → Ω → Fin n → ℝ) (σ : Fin T → Ω → ℝ),
      IsOnlineAlgorithm μ P ξ X σ →
        p ≤ P.real {ω | M ≤ onlinePrefixDiscrepancy X σ ω}) :
    p * M ≤ optimalExpectedOnlineDiscrepancy μ T := by
  rw [optimalExpectedOnlineDiscrepancy_def]
  let Ω₀ : Type := (Fin T → Fin n → ℝ) × Unit
  let P₀ : Measure Ω₀ := (Measure.pi (fun _ : Fin T ↦ μ)).prod (Measure.dirac ())
  have halg₀ : IsOnlineAlgorithm μ P₀ Prod.snd (fun t ω ↦ ω.1 t) (fun _ _ ↦ 1) :=
    IsOnlineAlgorithm.ofCausalPolicy μ (Measure.dirac ())
      (fun _ ↦ isSignVector_const_one (Fin T))
      (fun _ ↦ ⟨fun _ ↦ 1, measurable_const, fun _ ↦ rfl⟩)
  have hint₀ : Integrable (onlinePrefixDiscrepancy (fun t (ω : Ω₀) ↦ ω.1 t) (fun _ _ ↦ 1)) P₀ :=
    halg₀.integrable_onlinePrefixDiscrepancy hμ
  refine le_csInf
    ⟨∫ ω, onlinePrefixDiscrepancy (fun t (ω : Ω₀) ↦ ω.1 t) (fun _ _ ↦ 1) ω ∂P₀,
      Ω₀, inferInstance, P₀, Unit, inferInstance, Prod.snd, _, _, halg₀, hint₀, rfl⟩ ?_
  rintro E ⟨Ω, mΩ, P, Ξ, mΞ, ξ, X, σ, halg, hint, rfl⟩
  let _ : MeasurableSpace Ω := mΩ
  let _ : MeasurableSpace Ξ := mΞ
  have hp_le : p * M ≤ M * P.real {ω | M ≤ onlinePrefixDiscrepancy X σ ω} := by
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_right (hlow Ω P Ξ ξ X σ halg) hM
  exact hp_le.trans (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ onlinePrefixDiscrepancy_nonneg X σ ω) hint M)

end DiscrepancyFunctionals

/-! ### Section 4: Concrete Two-Dimensional Two-Step Benchmark (`Fin 2 → ℝ`, `T = 2`) -/

section Benchmark

private def diagVecPos : Fin 2 → ℝ := fun _ ↦ 1

private def diagVecNeg : Fin 2 → ℝ := ![1, -1]

private lemma norm_diagVecPos : ‖diagVecPos‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num [diagVecPos])
    (by simpa [diagVecPos] using norm_le_pi_norm diagVecPos 0)

private lemma norm_diagVecNeg : ‖diagVecNeg‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num [diagVecNeg])
    (by simpa [diagVecNeg] using norm_le_pi_norm diagVecNeg 0)

/-- Uniform two-point probability measure $\frac{1}{2}\delta_{(1, 1)} + \frac{1}{2}\delta_{(1, -1)}$
on $\mathbb{R}^2$, serving as a concrete non-trivial benchmark on `Fin 2 → ℝ`. -/
noncomputable def diagonalStepMeasure : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac ![1, -1]

lemma diagonalStepMeasure_def :
    diagonalStepMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac ![1, -1] := by
  rfl

/-- `PaperLib.Discrepancy.diagonalStepMeasure` is a probability measure on `Fin 2 → ℝ`. -/
instance instIsProbabilityMeasureDiagonalStepMeasure :
    IsProbabilityMeasure diagonalStepMeasure where
  measure_univ := by
    rw [diagonalStepMeasure_def]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private lemma ae_norm_eq_one_diagonalStepMeasure :
    ∀ᵐ x : Fin 2 → ℝ ∂diagonalStepMeasure, ‖x‖ = 1 := by
  rw [Filter.Eventually, mem_ae_iff]
  have hsub : {x : Fin 2 → ℝ | ‖x‖ ≠ 1} ⊆ {diagVecPos, diagVecNeg}ᶜ := fun x hx hmem ↦ by
    rcases hmem with rfl | rfl
    · exact hx norm_diagVecPos
    · exact hx norm_diagVecNeg
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet ({diagVecPos, diagVecNeg}ᶜ : Set (Fin 2 → ℝ)) :=
    ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
  rw [diagonalStepMeasure_def]
  change (1 / 2 : ℝ≥0∞) * Measure.dirac diagVecPos {diagVecPos, diagVecNeg}ᶜ +
      (1 / 2 : ℝ≥0∞) * Measure.dirac diagVecNeg {diagVecPos, diagVecNeg}ᶜ = 0
  simp [Measure.dirac_apply' _ hmeas]

private lemma integrable_norm_diagonalStepMeasure :
    Integrable (fun x : Fin 2 → ℝ ↦ ‖x‖) diagonalStepMeasure := by
  refine (integrable_const (1 : ℝ)).mono' continuous_norm.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_norm_eq_one_diagonalStepMeasure] with x hx
  simp [hx]

/-- Concrete stochastic lower bound on `Fin 2 → ℝ` at horizon $T = 2$: under
`PaperLib.Discrepancy.diagonalStepMeasure`, optimal expected online discrepancy is at least $1$. -/
theorem one_le_optimalExpectedOnlineDiscrepancy_diagonalStepMeasure :
    1 ≤ optimalExpectedOnlineDiscrepancy diagonalStepMeasure 2 := by
  have h := mul_le_optimalExpectedOnlineDiscrepancy (T := 2) integrable_norm_diagonalStepMeasure
    (M := 1) (p := 1) zero_le_one ?_
  · linarith
  · intro Ω mΩ P Ξ mΞ ξ X σ halg
    have hprobP : IsProbabilityMeasure P := halg.isProb
    have hae_norm : ∀ᵐ ω ∂P, ‖X 0 ω‖ = 1 := by
      have hae_μ := ae_norm_eq_one_diagonalStepMeasure
      rw [← halg.map_arrival 0] at hae_μ
      exact ae_of_ae_map (halg.measurable_arrival 0).aemeasurable hae_μ
    have hae_one : ∀ᵐ ω ∂P, 1 ≤ onlinePrefixDiscrepancy X σ ω := by
      filter_upwards [hae_norm] with ω hω
      have hIic0 : (Finset.Iic (0 : Fin 2)) = {0} := by ext s; fin_cases s <;> simp
      have h0 : ‖∑ s ∈ Finset.Iic (0 : Fin 2), σ s ω • X s ω‖ = 1 := by
        rw [hIic0, Finset.sum_singleton, norm_smul, Real.norm_eq_abs,
          (halg.isSignVector ω).abs_eq_one 0, hω, one_mul]
      exact h0 ▸ norm_prefixSum_le_onlinePrefixDiscrepancy X σ ω 0
    have h0c : P {ω | 1 ≤ onlinePrefixDiscrepancy X σ ω}ᶜ = 0 := ae_iff.mp hae_one
    have h1le : 1 ≤ P {ω | 1 ≤ onlinePrefixDiscrepancy X σ ω} := by
      simpa [measure_univ, h0c] using
        measure_univ_le_add_compl (μ := P) {ω | 1 ≤ onlinePrefixDiscrepancy X σ ω}
    have hmeas1 : P {ω | 1 ≤ onlinePrefixDiscrepancy X σ ω} = 1 := le_antisymm prob_le_one h1le
    rw [measureReal_def, hmeas1]; norm_num

/-- Concrete upper bound on `Fin 2 → ℝ` at horizon $T = 2$: under
`PaperLib.Discrepancy.diagonalStepMeasure`, optimal expected online discrepancy is at most $2$. -/
theorem optimalExpectedOnlineDiscrepancy_diagonalStepMeasure_le_two :
    optimalExpectedOnlineDiscrepancy diagonalStepMeasure 2 ≤ 2 := by
  let Ω₀ : Type := (Fin 2 → Fin 2 → ℝ) × Unit
  let P₀ : Measure Ω₀ :=
    (Measure.pi (fun _ : Fin 2 ↦ diagonalStepMeasure)).prod (Measure.dirac ())
  have halg₀ : IsOnlineAlgorithm diagonalStepMeasure P₀ Prod.snd (fun t ω ↦ ω.1 t)
      (fun _ _ ↦ 1) :=
    IsOnlineAlgorithm.ofCausalPolicy diagonalStepMeasure (Measure.dirac ())
      (fun _ ↦ isSignVector_const_one (Fin 2))
      (fun _ ↦ ⟨fun _ ↦ 1, measurable_const, fun _ ↦ rfl⟩)
  have hint₀ : Integrable
      (onlinePrefixDiscrepancy (fun t (ω : Ω₀) ↦ ω.1 t) (fun _ _ ↦ 1)) P₀ :=
    halg₀.integrable_onlinePrefixDiscrepancy integrable_norm_diagonalStepMeasure
  refine (optimalExpectedOnlineDiscrepancy_le_integral halg₀ hint₀).trans ?_
  have hae_each : ∀ s : Fin 2, ∀ᵐ ω : Ω₀ ∂P₀, ‖ω.1 s‖ = 1 := fun s ↦ by
    have hae_μ := ae_norm_eq_one_diagonalStepMeasure
    rw [← halg₀.map_arrival s] at hae_μ
    exact ae_of_ae_map (halg₀.measurable_arrival s).aemeasurable hae_μ
  have hae_le : ∀ᵐ ω : Ω₀ ∂P₀,
      onlinePrefixDiscrepancy (fun t (ω' : Ω₀) ↦ ω'.1 t) (fun _ _ ↦ 1) ω ≤ 2 := by
    filter_upwards [hae_each 0, hae_each 1] with ω h0 h1
    calc onlinePrefixDiscrepancy (fun t (ω' : Ω₀) ↦ ω'.1 t) (fun _ _ ↦ 1) ω
      _ ≤ ∑ s : Fin 2, ‖ω.1 s‖ :=
        onlinePrefixDiscrepancy_le_sum_norm (isSignVector_const_one (Fin 2))
      _ = ‖ω.1 0‖ + ‖ω.1 1‖ := Fin.sum_univ_two _
      _ ≤ 2 := by linarith
  calc ∫ ω, onlinePrefixDiscrepancy (fun t (ω' : Ω₀) ↦ ω'.1 t) (fun _ _ ↦ 1) ω ∂P₀
    _ ≤ ∫ _ : Ω₀, (2 : ℝ) ∂P₀ := integral_mono_ae hint₀ (integrable_const 2) hae_le
    _ = 2 := by simp

end Benchmark

end PaperLib.Discrepancy
