module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.Variation

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Discrete Marcinkiewicz Multiplier Theorem on `Fin d → ZMod (2 * L)`

Proves the multi-dimensional discrete Marcinkiewicz multiplier theorem on
$(\mathbb{Z}/(2L)\mathbb{Z})^d$ for all $d \in \mathbb{N}$, $L \ge 1$, and $1 < p < \infty$,
together with the sharp $p = 2$ theorem with constant $1$:

1. **Multi-dimensional Abel summation by parts (`AbelSummation`)**:
   On any integer box $\prod_i [l_i, r_i]$, decomposes a symbol $a(\nu)$ into a signed sum over
   $\alpha \in \{\mathrm{false}, \mathrm{true}\}^d$ and $\mu \in \mathrm{abelBox}(\alpha, l, r)$
   of mixed forward differences $\Delta^\alpha a(\mu)$ weighted by box-tail indicators
   $\mathbf{1}_{\forall i,\, \nu_i \le \mu_i}$ (`ZMod.abel_summation_box`), and bounds the total
   weight by `ZMod.iterSumOrSupLocal` (`ZMod.sum_abelBox_le_iterSumOrSupLocal`).
2. **Blockwise vector-valued bound (`BlockwiseBound`)**:
   Expands each dyadic block projection $P_k(T_a u)$ as a finite linear combination of rectangular
   interval projections applied to $P_k u$ (`ZMod.piSharpDyadicProj_piMultiplier_eq`), then uses
   weighted Cauchy–Schwarz and `ZMod.rectProj_vector_lp_bound` on the finite sigma type
   $\Sigma k,\, \mathrm{abelBox}(\alpha, l_k, r_k)$ plus Minkowski's inequality over
   $\alpha \in \{\mathrm{false}, \mathrm{true}\}^d$ to obtain `ZMod.piMultiplier_block_lp_bound`
   with constant $(2 \cdot \mathrm{intervalProjConst}(p))^d \cdot \mathrm{dyadicLocalVar}(d, L, a)$.
3. **Discrete Marcinkiewicz multiplier theorems (`MarcinkiewiczMultiplier`)**:
   Combining `ZMod.piSharpLittlewoodPaley_lower_bound`, `ZMod.piMultiplier_block_lp_bound`, and
   `ZMod.piSharpLittlewoodPaley_upper_bound` yields:
   * `ZMod.discrete_marcinkiewicz_multiplier_local` (using `ZMod.dyadicLocalVar`),
   * `ZMod.discrete_marcinkiewicz_multiplier` (using `ZMod.dyadicVar`),
   * `ZMod.discrete_marcinkiewicz_multiplier_zmod` (for symbols on `Fin d → ZMod (2 * L)`),
   * `ZMod.discrete_marcinkiewicz_multiplier_two_local`,
     `ZMod.discrete_marcinkiewicz_multiplier_two`, and
     `ZMod.discrete_marcinkiewicz_multiplier_two_zmod` (exact constant $1$ at $p = 2$).

## Main declarations

* `ZMod.abelSet`, `ZMod.abelSign`, `ZMod.abelBox`.
* `ZMod.abel_summation_1D`, `ZMod.abel_summation_box`.
* `ZMod.sum_abelBox_le_iterSumOrSupLocal`, `ZMod.sum_norm_mixedFwdDiff_abelBox_le`.
* `ZMod.piSharpDyadicProj_piMultiplier_eq`, `ZMod.piMultiplier_block_lp_bound`.
* `ZMod.marcinkiewiczMultiplierConst`, `ZMod.discrete_marcinkiewicz_multiplier_local`,
  `ZMod.discrete_marcinkiewicz_multiplier`, `ZMod.discrete_marcinkiewicz_multiplier_zmod`,
  `ZMod.discrete_marcinkiewicz_multiplier_two_local`,
  `ZMod.discrete_marcinkiewicz_multiplier_two`,
  `ZMod.discrete_marcinkiewicz_multiplier_two_zmod`.
-/

public section

open scoped BigOperators ComplexConjugate ZMod

namespace ZMod

/-! ### 1. Multi-Dimensional Abel Summation by Parts -/

section AbelSummation

/-- One-dimensional index set for Abel summation on `[l, r]`:
`Finset.Ico l r` for `b = true` (differenced coordinate) and `{r}` for `b = false` (endpoint). -/
def abelSet (b : Bool) (l r : ℤ) : Finset ℤ :=
  if b then Finset.Ico l r else {r}

theorem abelSet_def (b : Bool) (l r : ℤ) :
    abelSet b l r = if b then Finset.Ico l r else {r} := by rfl

@[simp]
theorem abelSet_true (l r : ℤ) : abelSet true l r = Finset.Ico l r := by simp [abelSet_def]

@[simp]
theorem abelSet_false (l r : ℤ) : abelSet false l r = {r} := by simp [abelSet_def]

theorem abelSet_subset_Icc {b : Bool} {l r : ℤ} (hlr : l ≤ r) :
    abelSet b l r ⊆ Finset.Icc l r := by
  cases b
  · intro x hx
    simp only [abelSet_false, Finset.mem_singleton] at hx
    subst hx; exact Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩
  · intro x hx
    simp only [abelSet_true, Finset.mem_Ico] at hx
    exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.le⟩

/-- Sign factor for Abel summation: `-1` for a differenced coordinate (`true`), `1` for an
endpoint (`false`). -/
def abelSign (b : Bool) : ℂ :=
  if b then -1 else 1

theorem abelSign_def (b : Bool) : abelSign b = if b then -1 else 1 := by rfl

@[simp]
theorem abelSign_true : abelSign true = -1 := by simp [abelSign_def]

@[simp]
theorem abelSign_false : abelSign false = 1 := by simp [abelSign_def]

@[simp]
theorem norm_abelSign (b : Bool) : ‖abelSign b‖ = 1 := by
  cases b <;> simp

/-- Product index set `∏ i, abelSet (α i) (l i) (r i)` for multi-dimensional Abel summation. -/
def abelBox {d : ℕ} (α : Fin d → Bool) (l r : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ abelSet (α i) (l i) (r i)

theorem abelBox_def {d : ℕ} (α : Fin d → Bool) (l r : Fin d → ℤ) :
    abelBox α l r = Fintype.piFinset fun i ↦ abelSet (α i) (l i) (r i) := by rfl

theorem mem_abelBox_iff {d : ℕ} {α : Fin d → Bool} {l r μ : Fin d → ℤ} :
    μ ∈ abelBox α l r ↔ ∀ i : Fin d, μ i ∈ abelSet (α i) (l i) (r i) := by
  rw [abelBox_def, Fintype.mem_piFinset]

theorem mem_Icc_of_mem_abelBox {d : ℕ} {α : Fin d → Bool} {l r μ : Fin d → ℤ}
    (hlr : ∀ i : Fin d, l i ≤ r i) (hμ : μ ∈ abelBox α l r) (i : Fin d) :
    μ i ∈ Finset.Icc (l i) (r i) :=
  abelSet_subset_Icc (hlr i) ((mem_abelBox_iff.mp hμ) i)

private lemma sum_Ico_fwdDiff (f : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) :
    ∑ μ ∈ Finset.Ico a b, (f (μ + 1) - f μ) = f b - f a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (n : ℤ) := by omega
  subst hb
  clear hab hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : a ≤ a + (n : ℤ) := by omega
    have hsplit : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + (n : ℤ)) (Finset.Ico a (a + (n : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have hnot : a + (n : ℤ) ∉ Finset.Ico a (a + (n : ℤ)) := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have heq : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
    rw [heq]; ring

/-- One-dimensional Abel summation by parts on `[l, r]`:
$f(\nu) = f(r) - \sum_{\mu = l}^{r - 1} (f(\mu + 1) - f(\mu)) \cdot \mathbf{1}_{\nu \le \mu}$. -/
theorem abel_summation_1D {l r ν : ℤ} (hlν : l ≤ ν) (hνr : ν ≤ r) (f : ℤ → ℂ) :
    f ν = f r - ∑ μ ∈ Finset.Ico l r, (f (μ + 1) - f μ) * (if ν ≤ μ then (1 : ℂ) else 0) := by
  have hsub : Finset.Ico ν r ⊆ Finset.Ico l r := by
    intro μ hμ; simp only [Finset.mem_Ico] at hμ ⊢; omega
  have h1 : ∑ μ ∈ Finset.Ico ν r, (f (μ + 1) - f μ) =
      ∑ μ ∈ Finset.Ico ν r, (f (μ + 1) - f μ) * (if ν ≤ μ then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun μ hμ ↦ by
      have h : ν ≤ μ := (Finset.mem_Ico.mp hμ).1
      simp [h]
  have h2 : ∑ μ ∈ Finset.Ico ν r, (f (μ + 1) - f μ) * (if ν ≤ μ then (1 : ℂ) else 0) =
      ∑ μ ∈ Finset.Ico l r, (f (μ + 1) - f μ) * (if ν ≤ μ then (1 : ℂ) else 0) := by
    refine Finset.sum_subset hsub fun μ hμ hnot ↦ ?_
    simp only [Finset.mem_Ico] at hμ hnot
    have hlt : ¬ ν ≤ μ := by omega
    simp [hlt]
  have hclean : ∑ μ ∈ Finset.Ico l r, (f (μ + 1) - f μ) * (if ν ≤ μ then (1 : ℂ) else 0) =
      f r - f ν := by
    rw [← h2, ← h1, sum_Ico_fwdDiff f hνr]
  rw [hclean]; ring

private lemma abel_summation_1D_bool {l r ν : ℤ} (hlν : l ≤ ν) (hνr : ν ≤ r) (f : ℤ → ℂ) :
    f ν = ∑ b : Bool, ∑ μ ∈ abelSet b l r,
      abelSign b * (if b then f (μ + 1) - f μ else f μ) *
        (if ν ≤ μ then (1 : ℂ) else 0) := by
  rw [Fintype.sum_bool]
  simp only [abelSet_true, abelSet_false, abelSign_true, abelSign_false, ↓reduceIte,
    Bool.false_eq_true, one_mul, Finset.sum_singleton, hνr, mul_one, neg_mul,
    Finset.sum_neg_distrib]
  have h := abel_summation_1D hlν hνr f
  linear_combination h

private lemma sum_abelBox_cons {d : ℕ} (α : Fin (d + 1) → Bool) (l r : Fin (d + 1) → ℤ)
    (F : (Fin (d + 1) → ℤ) → ℂ) :
    ∑ μ ∈ abelBox α l r, F μ =
      ∑ μ₀ ∈ abelSet (α 0) (l 0) (r 0),
        ∑ μ' ∈ abelBox (fun i ↦ α i.succ) (fun i ↦ l i.succ) (fun i ↦ r i.succ),
          F (Fin.cons μ₀ μ') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun μ _ ↦ (μ 0, Fin.tail μ)) ?_ ?_ ?_ ?_
  · intro μ hμ
    rw [mem_abelBox_iff] at hμ
    exact Finset.mem_product.mpr ⟨hμ 0, mem_abelBox_iff.mpr fun i ↦ hμ i.succ⟩
  · intro μ₁ _ μ₂ _ heq
    have h0 : μ₁ 0 = μ₂ 0 := congrArg Prod.fst heq
    have ht : Fin.tail μ₁ = Fin.tail μ₂ := congrArg Prod.snd heq
    rw [← Fin.cons_self_tail μ₁, ← Fin.cons_self_tail μ₂, h0, ht]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp0, hp'⟩
    refine ⟨Fin.cons p.1 p.2, mem_abelBox_iff.mpr ?_, by ext <;> simp⟩
    intro i; refine Fin.cases hp0 (fun j ↦ (mem_abelBox_iff.mp hp') j) i
  · intro μ _; simp [Fin.cons_self_tail]

/-- **Multi-dimensional Abel summation by parts** on an integer box $\prod_i [l_i, r_i]$:
for any $\nu$ with $l_i \le \nu_i \le r_i$ for all $i$,
$$
  a(\nu) = \sum_{\alpha \in \{\mathrm{false}, \mathrm{true}\}^d}
    \sum_{\mu \in \mathrm{abelBox}(\alpha, l, r)}
    \Bigl(\prod_{i=1}^d \mathrm{abelSign}(\alpha_i)\Bigr) \,
    (\Delta^\alpha a)(\mu) \cdot \mathbf{1}_{\forall i,\, \nu_i \le \mu_i}.
$$ -/
theorem abel_summation_box {d : ℕ} {l r ν : Fin d → ℤ}
    (hlν : ∀ i : Fin d, l i ≤ ν i) (hνr : ∀ i : Fin d, ν i ≤ r i)
    (a : (Fin d → ℤ) → ℂ) :
    a ν = ∑ α : Fin d → Bool, ∑ μ ∈ abelBox α l r,
      (∏ i : Fin d, abelSign (α i)) * mixedFwdDiff α a μ *
        (if ∀ i : Fin d, ν i ≤ μ i then (1 : ℂ) else 0) := by
  induction d with
  | zero =>
    have hα : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    have hbox : abelBox (Fin.elim0 : Fin 0 → Bool) l r = {Fin.elim0} := by
      ext μ; simp only [mem_abelBox_iff, Finset.mem_singleton, IsEmpty.forall_iff, true_iff]
      exact Subsingleton.elim _ _
    rw [hα, Finset.sum_singleton, hbox, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, IsEmpty.forall_iff, ↓reduceIte,
      mul_one, mixedFwdDiff_zero]
    exact congrArg a (Subsingleton.elim ν Fin.elim0)
  | succ d ih =>
    have hsplit : ∀ (F : (Fin (d + 1) → Bool) → ℂ),
        ∑ α : Fin (d + 1) → Bool, F α =
          ∑ b : Bool, ∑ α' : Fin d → Bool, F (Fin.cons b α') := fun F ↦ by
      have heq : ∑ α : Fin (d + 1) → Bool, F α =
          ∑ p : Bool × (Fin d → Bool), F (Fin.cons p.1 p.2) :=
        Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).symm
          F (fun p ↦ F (Fin.cons p.1 p.2)) fun α ↦ by
            change F α = F (Fin.cons (α 0) (Fin.tail α)); rw [Fin.cons_self_tail]
      rw [heq, Fintype.sum_prod_type]
    have h1d := abel_summation_1D_bool (hlν 0) (hνr 0) (fun t ↦ a (Fin.cons t (Fin.tail ν)))
    have hνeq : a (Fin.cons (ν 0) (Fin.tail ν)) = a ν := by rw [Fin.cons_self_tail]
    rw [hνeq] at h1d
    rw [h1d, hsplit]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hbox_step : ∀ α' : Fin d → Bool,
        ∑ μ ∈ abelBox (Fin.cons b α' : Fin (d + 1) → Bool) l r,
          (∏ i : Fin (d + 1), abelSign ((Fin.cons b α' : Fin (d + 1) → Bool) i)) *
            mixedFwdDiff (Fin.cons b α' : Fin (d + 1) → Bool) a μ *
            (if ∀ i : Fin (d + 1), ν i ≤ μ i then (1 : ℂ) else 0) =
        ∑ μ₀ ∈ abelSet b (l 0) (r 0),
          abelSign b * (if ν 0 ≤ μ₀ then (1 : ℂ) else 0) *
            ∑ μ' ∈ abelBox α' (fun i ↦ l i.succ) (fun i ↦ r i.succ),
              (∏ i : Fin d, abelSign (α' i)) *
                mixedFwdDiff α'
                  (fun z' ↦ if b then a (Fin.cons (μ₀ + 1) z') - a (Fin.cons μ₀ z')
                    else a (Fin.cons μ₀ z')) μ' *
                (if ∀ i : Fin d, (Fin.tail ν) i ≤ μ' i then (1 : ℂ) else 0) := fun α' ↦ by
      rw [sum_abelBox_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ' _ ↦ ?_
      have hprod : ∏ i : Fin (d + 1), abelSign ((Fin.cons b α' : Fin (d + 1) → Bool) i) =
          abelSign b * ∏ i : Fin d, abelSign (α' i) := by
        rw [Fin.prod_univ_succ]; simp
      have hdiff : mixedFwdDiff (Fin.cons b α' : Fin (d + 1) → Bool) a (Fin.cons μ₀ μ') =
          mixedFwdDiff α' (fun z' ↦ if b then a (Fin.cons (μ₀ + 1) z') - a (Fin.cons μ₀ z')
            else a (Fin.cons μ₀ z')) μ' := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact mixedFwdDiff_cons_false (Fin.cons false α') rfl a μ₀ μ'
        · simp only [↓reduceIte]
          exact mixedFwdDiff_cons_true (Fin.cons true α') rfl a μ₀ μ'
      have hind : (if ∀ i : Fin (d + 1), ν i ≤ (Fin.cons μ₀ μ' : Fin (d + 1) → ℤ) i then (1 : ℂ)
            else 0) =
          (if ν 0 ≤ μ₀ then (1 : ℂ) else 0) *
            (if ∀ i : Fin d, (Fin.tail ν) i ≤ μ' i then (1 : ℂ) else 0) := by
        have hiff : (∀ i : Fin (d + 1), ν i ≤ (Fin.cons μ₀ μ' : Fin (d + 1) → ℤ) i) ↔
            ν 0 ≤ μ₀ ∧ ∀ i : Fin d, (Fin.tail ν) i ≤ μ' i := by
          rw [Fin.forall_fin_succ]; simp [Fin.tail]
        by_cases h0 : ν 0 ≤ μ₀ <;> by_cases ht : ∀ i : Fin d, (Fin.tail ν) i ≤ μ' i <;>
          simp [hiff, h0, ht]
      rw [hprod, hdiff, hind]; ring
    simp_rw [hbox_step]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
    rw [← Finset.mul_sum]
    have hih := ih (l := fun i ↦ l i.succ) (r := fun i ↦ r i.succ) (ν := Fin.tail ν)
      (fun i ↦ hlν i.succ) (fun i ↦ hνr i.succ)
      (fun z' ↦ if b then a (Fin.cons (μ₀ + 1) z') - a (Fin.cons μ₀ z') else a (Fin.cons μ₀ z'))
    change abelSign b * (if b then a (Fin.cons (μ₀ + 1) (Fin.tail ν)) -
        a (Fin.cons μ₀ (Fin.tail ν)) else a (Fin.cons μ₀ (Fin.tail ν))) *
        (if ν 0 ≤ μ₀ then (1 : ℂ) else 0) = _
    rw [hih]; ring

private lemma sum_abelBox_cons_real {d : ℕ} (α : Fin (d + 1) → Bool) (l r : Fin (d + 1) → ℤ)
    (F : (Fin (d + 1) → ℤ) → ℝ) :
    ∑ μ ∈ abelBox α l r, F μ =
      ∑ μ₀ ∈ abelSet (α 0) (l 0) (r 0),
        ∑ μ' ∈ abelBox (fun i ↦ α i.succ) (fun i ↦ l i.succ) (fun i ↦ r i.succ),
          F (Fin.cons μ₀ μ') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun μ _ ↦ (μ 0, Fin.tail μ)) ?_ ?_ ?_ ?_
  · intro μ hμ
    rw [mem_abelBox_iff] at hμ
    exact Finset.mem_product.mpr ⟨hμ 0, mem_abelBox_iff.mpr fun i ↦ hμ i.succ⟩
  · intro μ₁ _ μ₂ _ heq
    have h0 : μ₁ 0 = μ₂ 0 := congrArg Prod.fst heq
    have ht : Fin.tail μ₁ = Fin.tail μ₂ := congrArg Prod.snd heq
    rw [← Fin.cons_self_tail μ₁, ← Fin.cons_self_tail μ₂, h0, ht]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp0, hp'⟩
    refine ⟨Fin.cons p.1 p.2, mem_abelBox_iff.mpr ?_, by ext <;> simp⟩
    intro i; refine Fin.cases hp0 (fun j ↦ (mem_abelBox_iff.mp hp') j) i
  · intro μ _; simp [Fin.cons_self_tail]

/-- The sum of a nonnegative function over `abelBox α l r` is bounded by `iterSumOrSupLocal` on
the box `A i = Finset.Icc (l i) (r i)`. -/
theorem sum_abelBox_le_iterSumOrSupLocal {d : ℕ} (α : Fin d → Bool) (l r : Fin d → ℤ)
    (hlr : ∀ i : Fin d, l i ≤ r i) (A : Fin d → Finset ℤ)
    (hA : ∀ i : Fin d, A i = Finset.Icc (l i) (r i)) (g : (Fin d → ℤ) → ℝ) :
    ∑ μ ∈ abelBox α l r, g μ ≤ iterSumOrSupLocal α A g := by
  induction d with
  | zero =>
    have hbox : abelBox α l r = {Fin.elim0} := by
      ext μ; simp only [mem_abelBox_iff, Finset.mem_singleton, IsEmpty.forall_iff, true_iff]
      exact Subsingleton.elim _ _
    rw [hbox, Finset.sum_singleton, iterSumOrSupLocal_zero]
  | succ d ih =>
    rw [sum_abelBox_cons_real, iterSumOrSupLocal_succ, sumOrSupLocal_def]
    cases hb : α 0
    · simp only [Bool.false_eq_true, ↓reduceIte, abelSet_false, Finset.sum_singleton]
      have hr : r 0 ∈ A 0 := by rw [hA 0]; exact Finset.mem_Icc.mpr ⟨hlr 0, le_rfl⟩
      have hne : (A 0).Nonempty := ⟨r 0, hr⟩
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      refine (ih (fun i ↦ α i.succ) (fun i ↦ l i.succ) (fun i ↦ r i.succ)
        (fun i ↦ hlr i.succ) (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
        (fun μ' ↦ g (Fin.cons (r 0) μ'))).trans ?_
      exact Finset.le_sup' (fun ν₀ ↦ iterSumOrSupLocal (fun i ↦ α i.succ) (fun i ↦ A i.succ)
        (fun μ' ↦ g (Fin.cons ν₀ μ'))) hr
    · simp only [↓reduceIte, abelSet_true]
      have herase : eraseMax (A 0) = Finset.Ico (l 0) (r 0) := by
        rw [hA 0, eraseMax_Icc (hlr 0)]
      rw [herase]
      refine Finset.sum_le_sum fun μ₀ _ ↦
        ih (fun i ↦ α i.succ) (fun i ↦ l i.succ) (fun i ↦ r i.succ)
          (fun i ↦ hlr i.succ) (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
          (fun μ' ↦ g (Fin.cons μ₀ μ'))

/-- On any active dyadic block `k`, the `ℓ¹` sum of `‖mixedFwdDiff α a μ‖` over the Abel box
is bounded by `dyadicBlockLocalVar d L a k ≤ dyadicLocalVar d L a`. -/
theorem sum_norm_mixedFwdDiff_abelBox_le {d L : ℕ} (hL : 1 ≤ L) (a : (Fin d → ℤ) → ℂ)
    (α : Fin d → Bool) {k : Fin d → ℤ} (hk : k ∈ activeDyadicTuples d L) :
    let hne : ∀ i : Fin d, (dyadicBlock L (k i)).Nonempty := fun i ↦
      (mem_activeDyadicIndices_iff L (k i)).mp ((mem_activeDyadicTuples_iff d L k).mp hk i)
    ∑ μ ∈ abelBox α (fun i ↦ (dyadicBlock L (k i)).min' (hne i))
        (fun i ↦ (dyadicBlock L (k i)).max' (hne i)),
      ‖mixedFwdDiff α a μ‖ ≤ dyadicBlockLocalVar d L a k := by
  intro hne
  have hlr : ∀ i : Fin d, (dyadicBlock L (k i)).min' (hne i) ≤
      (dyadicBlock L (k i)).max' (hne i) := fun i ↦
    Finset.min'_le _ _ (Finset.max'_mem _ (hne i))
  have h1 := sum_abelBox_le_iterSumOrSupLocal α
    (fun i ↦ (dyadicBlock L (k i)).min' (hne i))
    (fun i ↦ (dyadicBlock L (k i)).max' (hne i)) hlr
    (fun i ↦ dyadicBlock L (k i)) (fun i ↦ dyadicBlock_eq_Icc_min_max hL (hne i))
    (fun μ ↦ ‖mixedFwdDiff α a μ‖)
  rw [dyadicBlockLocalVar_def]
  exact h1.trans (Finset.le_sup' (f := fun β ↦ iterSumOrSupLocal β
    (fun i ↦ dyadicBlock L (k i)) (fun μ ↦ ‖mixedFwdDiff β a μ‖)) (Finset.mem_univ α))

end AbelSummation

/-! ### 2. Blockwise Multiplier Expansion and Vector-Valued $L^p(\ell^2)$ Bound -/

section BlockwiseBound

private lemma piDFT_sum {N d : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ZMod N) → ℂ) :
    piDFT (∑ i ∈ s, f i) = ∑ i ∈ s, piDFT (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, piDFT_add, ih]

private lemma piDFT_injective {N d : ℕ} [NeZero N] :
    Function.Injective (piDFT (ι := Fin d) (N := N)) := fun f g h ↦ by
  have := congrArg piIDFT h
  simpa only [piIDFT_piDFT] using this

/-- Exact blockwise Abel expansion of the multiplier `piMultiplier (2 * L) (aMod L a)`
projected onto an active dyadic block `k`. Holds for **arbitrary** `a : (Fin d → ℤ) → ℂ`
(no periodicity hypothesis needed). -/
theorem piSharpDyadicProj_piMultiplier_eq {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * L)) → ℂ)
    {k : Fin d → ℤ} (hk : k ∈ activeDyadicTuples d L) :
    let hne : ∀ i : Fin d, (dyadicBlock L (k i)).Nonempty := fun i ↦
      (mem_activeDyadicIndices_iff L (k i)).mp ((mem_activeDyadicTuples_iff d L k).mp hk i)
    piSharpDyadicProj L k (piMultiplier (2 * L) (aMod L a) u) =
      ∑ α : Fin d → Bool,
        ∑ μ ∈ abelBox α (fun i ↦ (dyadicBlock L (k i)).min' (hne i))
            (fun i ↦ (dyadicBlock L (k i)).max' (hne i)),
          ((∏ i : Fin d, abelSign (α i)) * mixedFwdDiff α a μ) •
            rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k i))
              (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k u) := by
  intro hne
  apply piDFT_injective
  ext m
  rw [piDFT_piSharpDyadicProj hL k, piDFT_piMultiplier, piDFT_sum, Finset.sum_apply]
  have hrhs : ∀ α : Fin d → Bool,
      piDFT (∑ μ ∈ abelBox α (fun i ↦ (dyadicBlock L (k i)).min' (hne i))
            (fun i ↦ (dyadicBlock L (k i)).max' (hne i)),
          ((∏ i : Fin d, abelSign (α i)) * mixedFwdDiff α a μ) •
            rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k i))
              (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k u)) m =
      ∑ μ ∈ abelBox α (fun i ↦ (dyadicBlock L (k i)).min' (hne i))
          (fun i ↦ (dyadicBlock L (k i)).max' (hne i)),
        ((∏ i : Fin d, abelSign (α i)) * mixedFwdDiff α a μ) *
          (if ∀ i : Fin d, dyadicBlockLo L (k i) ≤ (m i).val ∧
              (m i).val ≤ (μ i : ZMod (2 * L)).val
            then if ∀ i : Fin d, symmRep L (m i) ∈ dyadicBlock L (k i) then piDFT u m else 0
            else 0) := fun α ↦ by
    rw [piDFT_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [piDFT_smul, Pi.smul_apply, smul_eq_mul, piDFT_rectIntervalProj,
      piDFT_piSharpDyadicProj hL k]
  simp_rw [hrhs]
  by_cases hm : ∀ i : Fin d, symmRep L (m i) ∈ dyadicBlock L (k i)
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, aMod_apply]
    have hki : ∀ i : Fin d, k i ∈ activeDyadicIndices L := fun i ↦
      (mem_activeDyadicTuples_iff d L k).mp hk i
    have hlo : ∀ i : Fin d, (dyadicBlock L (k i)).min' (hne i) ≤ symmRep L (m i) := fun i ↦
      Finset.min'_le _ _ (hm i)
    have hhi : ∀ i : Fin d, symmRep L (m i) ≤ (dyadicBlock L (k i)).max' (hne i) := fun i ↦
      Finset.le_max' _ _ (hm i)
    have hlr : ∀ i : Fin d, (dyadicBlock L (k i)).min' (hne i) ≤
        (dyadicBlock L (k i)).max' (hne i) := fun i ↦
      Finset.min'_le _ _ (Finset.max'_mem _ (hne i))
    rw [abel_summation_box hlo hhi a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμ_mem : ∀ i : Fin d, μ i ∈ dyadicBlock L (k i) := fun i ↦ by
      rw [dyadicBlock_eq_Icc_min_max hL (hne i)]
      exact mem_Icc_of_mem_abelBox hlr hμ i
    have hiff : (∀ i : Fin d, dyadicBlockLo L (k i) ≤ (m i).val ∧
          (m i).val ≤ (μ i : ZMod (2 * L)).val) ↔
        ∀ i : Fin d, symmRep L (m i) ≤ μ i := by
      refine forall_congr' fun i ↦ ?_
      have hm_lo : dyadicBlockLo L (k i) ≤ (m i).val :=
        ((mem_dyadicBlock_iff_val_mem_Icc hL (hki i) (m i)).mp (hm i)).1
      have hcast : (symmRep L (m i) : ZMod (2 * L)) = m i := intCast_symmRep L (m i)
      have hord := val_le_val_iff_of_mem_dyadicBlock (hm i) (hμ_mem i)
      rw [hcast] at hord
      exact ⟨fun h ↦ hord.mp h.2, fun h ↦ ⟨hm_lo, hord.mpr h⟩⟩
    by_cases hcond : ∀ i : Fin d, symmRep L (m i) ≤ μ i
    · have hcond' : ∀ i : Fin d, dyadicBlockLo L (k i) ≤ (m i).val ∧
          (m i).val ≤ (μ i : ZMod (2 * L)).val := hiff.mpr hcond
      simp only [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hcond').elim, mul_one]
    · have hcond' : ¬ ∀ i : Fin d, dyadicBlockLo L (k i) ≤ (m i).val ∧
          (m i).val ≤ (μ i : ZMod (2 * L)).val := fun h ↦ hcond (hiff.mp h)
      simp only [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hcond' h).elim, mul_zero, zero_mul]
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ite_self, mul_zero,
      Finset.sum_const_zero]

private lemma rpow_lp_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) {p : ℝ} (hp : 1 ≤ p)
    (f : ι → κ → ℝ) (hf : ∀ i ∈ s, ∀ x ∈ t, 0 ≤ f i x) :
    (∑ x ∈ t, (∑ i ∈ s, f i x) ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (∑ x ∈ t, (f i x) ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp0.ne', Finset.sum_const_zero]
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne']
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : ∀ x ∈ t, 0 ≤ f a x := hf a (Finset.mem_insert_self a s')
    have hfs : ∀ x ∈ t, 0 ≤ ∑ i ∈ s', f i x := fun x hx ↦
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) x hx
    have hadd := Real.Lp_add_le_of_nonneg (s := t) hp hfa hfs
    exact hadd.trans (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma sqrt_sum_sq_sum_le {ι κ : Type*} [Fintype κ] (s : Finset ι)
    (g : ι → κ → ℂ) :
    Real.sqrt (∑ k : κ, ‖∑ i ∈ s, g i k‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∑ k : κ, ‖g i k‖ ^ 2) := by
  classical
  let v : ι → PiLp 2 (fun _ : κ ↦ ℂ) := fun i ↦ WithLp.toLp 2 (g i)
  have hval_sum : ∀ (t : Finset ι) (k : κ), (∑ i ∈ t, v i) k = ∑ i ∈ t, g i k := by
    intro t k
    induction t using Finset.induction with
    | empty => simp
    | insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  have h1 : ‖∑ i ∈ s, v i‖ = Real.sqrt (∑ k : κ, ‖∑ i ∈ s, g i k‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hval_sum s k]
  have h2 : ∀ i ∈ s, ‖v i‖ = Real.sqrt (∑ k : κ, ‖g i k‖ ^ 2) := fun i _ ↦ by
    rw [PiLp.norm_eq_of_L2]
  rw [← h1]
  exact (norm_sum_le s v).trans_eq (Finset.sum_congr rfl h2)

/-- **Blockwise vector-valued $L^p(\ell^2)$ multiplier bound**:
for all $d \in \mathbb{N}$, $L \ge 1$, $1 < p < \infty$, $a : (\mathrm{Fin}\, d \to \mathbb{Z}) \to
\mathbb{C}$, and $u : (\mathrm{Fin}\, d \to \mathrm{ZMod}(2L)) \to \mathbb{C}$,
$$
  \Bigl(\sum_x \Bigl(\sum_{k \in A_L^d} \|P_k(T_a u)(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}
  \le \bigl(2 \cdot \mathrm{intervalProjConst}(p)\bigr)^d \cdot \mathrm{dyadicLocalVar}(d, L, a)
    \cdot \Bigl(\sum_x \Bigl(\sum_{k \in A_L^d} \|P_k u(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}.
$$ -/
theorem piMultiplier_block_lp_bound {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {p : ℝ} (hp : 1 < p) (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
        ‖piSharpDyadicProj L k (piMultiplier (2 * L) (aMod L a) u) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      (2 * intervalProjConst p) ^ d * dyadicLocalVar d L a *
        (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
          ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hM : 0 ≤ dyadicLocalVar d L a := dyadicLocalVar_nonneg d L a
  set M : ℝ := dyadicLocalVar d L a
  let K := {k : Fin d → ℤ // k ∈ activeDyadicTuples d L}
  let hne : ∀ k : K, ∀ i : Fin d, (dyadicBlock L (k.1 i)).Nonempty := fun k i ↦
    (mem_activeDyadicIndices_iff L (k.1 i)).mp ((mem_activeDyadicTuples_iff d L k.1).mp k.2 i)
  let box : (Fin d → Bool) → K → Finset (Fin d → ℤ) := fun α k ↦
    abelBox α (fun i ↦ (dyadicBlock L (k.1 i)).min' (hne k i))
      (fun i ↦ (dyadicBlock L (k.1 i)).max' (hne k i))
  let Tα : (Fin d → Bool) → K → (Fin d → ZMod (2 * L)) → ℂ := fun α k x ↦
    ∑ μ ∈ box α k, ((∏ i : Fin d, abelSign (α i)) * mixedFwdDiff α a μ) *
      rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k.1 i))
        (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k.1 u) x
  have hdecomp : ∀ (k : K) (x : Fin d → ZMod (2 * L)),
      piSharpDyadicProj L k.1 (piMultiplier (2 * L) (aMod L a) u) x =
        ∑ α : Fin d → Bool, Tα α k x := fun k x ↦ by
    have h := congrFun (piSharpDyadicProj_piMultiplier_eq hL a u k.2) x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  -- Step 1: Bound each fixed α using Cauchy–Schwarz + rectProj_vector_lp_bound on a sigma type
  have hα_bound : ∀ α : Fin d → Bool,
      (∑ x : Fin d → ZMod (2 * L),
          (Real.sqrt (∑ k : K, ‖Tα α k x‖ ^ 2)) ^ p) ^ (1 / p) ≤
        (intervalProjConst p) ^ d * M *
          (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
            ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
    intro α
    let σ := Σ k : K, {μ : Fin d → ℤ // μ ∈ box α k}
    let aLo : σ → Fin d → ℕ := fun s i ↦ dyadicBlockLo L (s.1.1 i)
    let bHi : σ → Fin d → ℕ := fun s i ↦ (s.2.1 i : ZMod (2 * L)).val
    let w : (Fin d → ℤ) → ℝ := fun μ ↦ ‖mixedFwdDiff α a μ‖
    let fSig : σ → (Fin d → ZMod (2 * L)) → ℂ := fun s ↦
      ((Real.sqrt (w s.2.1) : ℝ) : ℂ) • piSharpDyadicProj L s.1.1 u
    have hab : ∀ (s : σ) (i : Fin d), aLo s i ≤ bHi s i ∧ bHi s i < 2 * L := fun s i ↦ by
      have hlr : ∀ j : Fin d, (dyadicBlock L (s.1.1 j)).min' (hne s.1 j) ≤
          (dyadicBlock L (s.1.1 j)).max' (hne s.1 j) := fun j ↦
        Finset.min'_le _ _ (Finset.max'_mem _ (hne s.1 j))
      have hμ_mem : s.2.1 i ∈ dyadicBlock L (s.1.1 i) := by
        rw [dyadicBlock_eq_Icc_min_max hL (hne s.1 i)]
        exact mem_Icc_of_mem_abelBox hlr s.2.2 i
      have hki : s.1.1 i ∈ activeDyadicIndices L :=
        (mem_activeDyadicTuples_iff d L s.1.1).mp s.1.2 i
      have hrep : symmRep L (s.2.1 i : ZMod (2 * L)) = s.2.1 i :=
        symmRep_intCast (dyadicBlock_subset_symmInterval L (s.1.1 i) hμ_mem)
      have hval := (mem_dyadicBlock_iff_val_mem_Icc hL hki (s.2.1 i : ZMod (2 * L))).mp
        (by rw [hrep]; exact hμ_mem)
      have hlt : bHi s i < 2 * L := ZMod.val_lt _
      exact ⟨hval.1, hlt⟩
    have hw_sum : ∀ k : K, ∑ μ ∈ box α k, w μ ≤ M := fun k ↦
      (sum_norm_mixedFwdDiff_abelBox_le hL a α k.2).trans
        (dyadicBlockLocalVar_le_dyadicLocalVar d L a k.1)
    have hpt_sq : ∀ x : Fin d → ZMod (2 * L),
        ∑ k : K, ‖Tα α k x‖ ^ 2 ≤
          M * ∑ s : σ, ‖rectIntervalProj (2 * L) (aLo s) (bHi s) (fSig s) x‖ ^ 2 := fun x ↦ by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hnorm_le : ‖Tα α k x‖ ≤ ∑ μ ∈ box α k,
          Real.sqrt (w μ) * (Real.sqrt (w μ) *
            ‖rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k.1 i))
              (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k.1 u) x‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_prod]
        simp only [norm_abelSign, Finset.prod_const_one, one_mul]
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (box α k) (fun μ ↦ Real.sqrt (w μ))
        (fun μ ↦ Real.sqrt (w μ) *
          ‖rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k.1 i))
            (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k.1 u) x‖)
      have hsq : ‖Tα α k x‖ ^ 2 ≤ (∑ μ ∈ box α k, Real.sqrt (w μ) ^ 2) *
          ∑ μ ∈ box α k, (Real.sqrt (w μ) *
            ‖rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k.1 i))
              (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k.1 u) x‖) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
      have hw_sq : ∑ μ ∈ box α k, Real.sqrt (w μ) ^ 2 = ∑ μ ∈ box α k, w μ :=
        Finset.sum_congr rfl fun μ _ ↦ Real.sq_sqrt (norm_nonneg _)
      have hrhs_eq : ∑ μ ∈ box α k, (Real.sqrt (w μ) *
            ‖rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k.1 i))
              (fun i ↦ (μ i : ZMod (2 * L)).val) (piSharpDyadicProj L k.1 u) x‖) ^ 2 =
          ∑ μ : {μ : Fin d → ℤ // μ ∈ box α k},
            ‖rectIntervalProj (2 * L) (aLo ⟨k, μ⟩) (bHi ⟨k, μ⟩) (fSig ⟨k, μ⟩) x‖ ^ 2 := by
        rw [← Finset.sum_coe_sort (box α k)]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hsmul : rectIntervalProj (2 * L) (aLo ⟨k, μ⟩) (bHi ⟨k, μ⟩) (fSig ⟨k, μ⟩) x =
            ((Real.sqrt (w μ.1) : ℝ) : ℂ) •
              rectIntervalProj (2 * L) (aLo ⟨k, μ⟩) (bHi ⟨k, μ⟩) (piSharpDyadicProj L k.1 u) x :=
          rectIntervalProj_smul (2 * L) (aLo ⟨k, μ⟩) (bHi ⟨k, μ⟩)
            ((Real.sqrt (w μ.1) : ℝ) : ℂ) (piSharpDyadicProj L k.1 u) x
        rw [hsmul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [hw_sq, hrhs_eq] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (hw_sum k)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hinput_sq : ∀ x : Fin d → ZMod (2 * L),
        ∑ s : σ, ‖fSig s x‖ ^ 2 ≤
          M * ∑ k ∈ activeDyadicTuples d L, ‖piSharpDyadicProj L k u x‖ ^ 2 := fun x ↦ by
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (activeDyadicTuples d L), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hterm : ∑ μ : {μ : Fin d → ℤ // μ ∈ box α k}, ‖fSig ⟨k, μ⟩ x‖ ^ 2 =
          (∑ μ ∈ box α k, w μ) * ‖piSharpDyadicProj L k.1 u x‖ ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_coe_sort (box α k)]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp only [fSig, Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        rw [Real.sq_sqrt (norm_nonneg (mixedFwdDiff α a μ.1))]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hw_sum k) (sq_nonneg _)
    have hrect := rectProj_vector_lp_bound (N := 2 * L) hp aLo bHi hab fSig
    have hpow_pull : ∀ (c : ℝ) (hc : 0 ≤ c) (F : (Fin d → ZMod (2 * L)) → ℝ),
        (∀ x, 0 ≤ F x) →
        (∑ x : Fin d → ZMod (2 * L), (c * F x) ^ (p / 2)) ^ (1 / p) =
          c ^ (1 / 2 : ℝ) * (∑ x : Fin d → ZMod (2 * L), (F x) ^ (p / 2)) ^ (1 / p) := by
      intro c hc F hF
      have hterm : ∀ x, (c * F x) ^ (p / 2) = c ^ (p / 2) * (F x) ^ (p / 2) := fun x ↦
        Real.mul_rpow hc (hF x)
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg hc _)
        (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hF x) _),
        ← Real.rpow_mul hc]
      congr 2; field_simp
    have hstep1 : (∑ x : Fin d → ZMod (2 * L),
          (Real.sqrt (∑ k : K, ‖Tα α k x‖ ^ 2)) ^ p) ^ (1 / p) ≤
        M ^ (1 / 2 : ℝ) * (∑ x : Fin d → ZMod (2 * L), (∑ s : σ,
          ‖rectIntervalProj (2 * L) (aLo s) (bHi s) (fSig s) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
      rw [← hpow_pull M hM _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Finset.sum_le_sum fun x _ ↦ ?_) (one_div_nonneg.mpr hp0.le)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_div_mul_eq_div]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hpt_sq x)
        (by linarith)
    have hstep2 : (∑ x : Fin d → ZMod (2 * L), (∑ s : σ, ‖fSig s x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
        M ^ (1 / 2 : ℝ) * (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
          ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
      rw [← hpow_pull M hM _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
        (Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (hinput_sq x) (by linarith)) (one_div_nonneg.mpr hp0.le)
    have hM_mul : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hM]
    calc (∑ x : Fin d → ZMod (2 * L), (Real.sqrt (∑ k : K, ‖Tα α k x‖ ^ 2)) ^ p) ^ (1 / p)
      _ ≤ M ^ (1 / 2 : ℝ) * (∑ x : Fin d → ZMod (2 * L), (∑ s : σ,
            ‖rectIntervalProj (2 * L) (aLo s) (bHi s) (fSig s) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) :=
          hstep1
      _ ≤ M ^ (1 / 2 : ℝ) * ((intervalProjConst p) ^ d *
            (∑ x : Fin d → ZMod (2 * L), (∑ s : σ, ‖fSig s x‖ ^ 2) ^ (p / 2)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hrect (Real.rpow_nonneg hM _)
      _ ≤ M ^ (1 / 2 : ℝ) * ((intervalProjConst p) ^ d * (M ^ (1 / 2 : ℝ) *
            (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstep2 (pow_nonneg (intervalProjConst_pos hp).le d))
            (Real.rpow_nonneg hM _)
      _ = (intervalProjConst p) ^ d * M *
            (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
          set X := (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p)
          calc M ^ (1 / 2 : ℝ) * ((intervalProjConst p) ^ d * (M ^ (1 / 2 : ℝ) * X))
            _ = (intervalProjConst p) ^ d * (M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * X := by ring
            _ = (intervalProjConst p) ^ d * M * X := by rw [hM_mul]
  -- Step 2: Combine over α : Fin d → Bool using Minkowski in L^p(ℓ²)
  have hlhs_le : (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
        ‖piSharpDyadicProj L k (piMultiplier (2 * L) (aMod L a) u) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      (∑ x : Fin d → ZMod (2 * L), (∑ α : Fin d → Bool,
        Real.sqrt (∑ k : K, ‖Tα α k x‖ ^ 2)) ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      (Finset.sum_le_sum fun x _ ↦ ?_) (one_div_nonneg.mpr hp0.le)
    rw [← Finset.sum_coe_sort (activeDyadicTuples d L)]
    have hsq_eq : (∑ k : K,
        ‖piSharpDyadicProj L k.1 (piMultiplier (2 * L) (aMod L a) u) x‖ ^ 2) ^ (p / 2) =
        (Real.sqrt (∑ k : K, ‖∑ α : Fin d → Bool, Tα α k x‖ ^ 2)) ^ p := by
      simp_rw [hdecomp]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_div_mul_eq_div]
    rw [hsq_eq]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (sqrt_sum_sq_sum_le Finset.univ fun α k ↦ Tα α k x) hp0.le
  have hmink := rpow_lp_sum_le (Finset.univ : Finset (Fin d → Bool)) Finset.univ hp.le
    (fun α x ↦ Real.sqrt (∑ k : K, ‖Tα α k x‖ ^ 2)) fun _ _ _ _ ↦ Real.sqrt_nonneg _
  refine (hlhs_le.trans hmink).trans ?_
  refine (Finset.sum_le_sum fun α _ ↦ hα_bound α).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1; congr 1
  push_cast; rw [mul_pow]

end BlockwiseBound

/-! ### 3. Discrete Marcinkiewicz Multiplier Theorems -/

section MarcinkiewiczMultiplier

/-- Explicit dimension- and $p$-dependent constant in the discrete Marcinkiewicz multiplier theorem:
$$
  \mathrm{marcinkiewiczMultiplierConst}(d, p)
  := \bigl(\mathrm{sharpLPLowerConst}(p) \cdot \mathrm{sharpLPUpperConst}(p)
    \cdot (2 \cdot \mathrm{intervalProjConst}(p))\bigr)^d.
$$
Independent of the grid size $L \ge 1$. -/
noncomputable def marcinkiewiczMultiplierConst (d : ℕ) (p : ℝ) : ℝ :=
  (sharpLPLowerConst p * sharpLPUpperConst p * (2 * intervalProjConst p)) ^ d

theorem marcinkiewiczMultiplierConst_def (d : ℕ) (p : ℝ) :
    marcinkiewiczMultiplierConst d p =
      (sharpLPLowerConst p * sharpLPUpperConst p * (2 * intervalProjConst p)) ^ d := by rfl

@[simp]
theorem marcinkiewiczMultiplierConst_zero (p : ℝ) :
    marcinkiewiczMultiplierConst 0 p = 1 := by
  simp [marcinkiewiczMultiplierConst_def]

theorem marcinkiewiczMultiplierConst_pos (d : ℕ) {p : ℝ} (hp : 1 < p) :
    0 < marcinkiewiczMultiplierConst d p := by
  rw [marcinkiewiczMultiplierConst_def]
  exact pow_pos (mul_pos (mul_pos (sharpLPLowerConst_pos hp) (sharpLPUpperConst_pos hp))
    (mul_pos two_pos (intervalProjConst_pos hp))) d

/-- **Discrete Marcinkiewicz multiplier theorem (local variation form)**:
for all $d \in \mathbb{N}$, $L \ge 1$, $1 < p < \infty$, $a : (\mathrm{Fin}\, d \to \mathbb{Z}) \to
\mathbb{C}$, and $u : (\mathrm{Fin}\, d \to \mathrm{ZMod}(2L)) \to \mathbb{C}$,
$$
  \|T_{\tilde a} u\|_{\ell^p}
  \le \mathrm{marcinkiewiczMultiplierConst}(d, p) \cdot \mathrm{dyadicLocalVar}(d, L, a)
    \cdot \|u\|_{\ell^p}.
$$ -/
theorem discrete_marcinkiewicz_multiplier_local {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {p : ℝ} (hp : 1 < p) (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) (aMod L a) u x‖ ^ p) ^ (1 / p) ≤
      marcinkiewiczMultiplierConst d p * dyadicLocalVar d L a *
        (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ p) ^ (1 / p) := by
  have hlo := piSharpLittlewoodPaley_lower_bound hL hp (piMultiplier (2 * L) (aMod L a) u)
  have hblk := piMultiplier_block_lp_bound hL hp a u
  have hup := piSharpLittlewoodPaley_upper_bound hL hp u
  have hC1 : 0 ≤ (sharpLPLowerConst p) ^ d := pow_nonneg (sharpLPLowerConst_pos hp).le d
  have hC2 : 0 ≤ (2 * intervalProjConst p) ^ d * dyadicLocalVar d L a :=
    mul_nonneg (pow_nonneg (mul_nonneg two_pos.le (intervalProjConst_pos hp).le) d)
      (dyadicLocalVar_nonneg d L a)
  calc (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) (aMod L a) u x‖ ^ p) ^ (1 / p)
    _ ≤ (sharpLPLowerConst p) ^ d *
          (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
            ‖piSharpDyadicProj L k (piMultiplier (2 * L) (aMod L a) u) x‖ ^ 2) ^ (p / 2)) ^
            (1 / p) := hlo
    _ ≤ (sharpLPLowerConst p) ^ d * ((2 * intervalProjConst p) ^ d * dyadicLocalVar d L a *
          (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
            ‖piSharpDyadicProj L k u x‖ ^ 2) ^ (p / 2)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hblk hC1
    _ ≤ (sharpLPLowerConst p) ^ d * ((2 * intervalProjConst p) ^ d * dyadicLocalVar d L a *
          ((sharpLPUpperConst p) ^ d *
            (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ p) ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hC2) hC1
    _ = marcinkiewiczMultiplierConst d p * dyadicLocalVar d L a *
          (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ p) ^ (1 / p) := by
        rw [marcinkiewiczMultiplierConst_def, mul_pow, mul_pow]; ring

/-- **Discrete Marcinkiewicz multiplier theorem (total variation form)**:
for all $d \in \mathbb{N}$, $L \ge 1$, $1 < p < \infty$, $a : (\mathrm{Fin}\, d \to \mathbb{Z}) \to
\mathbb{C}$, and $u : (\mathrm{Fin}\, d \to \mathrm{ZMod}(2L)) \to \mathbb{C}$,
$$
  \|T_{\tilde a} u\|_{\ell^p}
  \le \mathrm{marcinkiewiczMultiplierConst}(d, p) \cdot \mathrm{dyadicVar}(d, L, a)
    \cdot \|u\|_{\ell^p}.
$$ -/
theorem discrete_marcinkiewicz_multiplier {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {p : ℝ} (hp : 1 < p) (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) (aMod L a) u x‖ ^ p) ^ (1 / p) ≤
      marcinkiewiczMultiplierConst d p * dyadicVar d L a *
        (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ p) ^ (1 / p) := by
  refine (discrete_marcinkiewicz_multiplier_local hL hp a u).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dyadicLocalVar_le_dyadicVar d L a)
      (marcinkiewiczMultiplierConst_pos d hp).le)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)

/-- **Discrete Marcinkiewicz multiplier theorem for symbols on `Fin d → ZMod (2 * L)`**:
lifts `m` periodically to `Fin d → ℤ` via `ZMod.liftPeriodic`. -/
theorem discrete_marcinkiewicz_multiplier_zmod {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {p : ℝ} (hp : 1 < p) (m u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) m u x‖ ^ p) ^ (1 / p) ≤
      marcinkiewiczMultiplierConst d p * dyadicVar d L (liftPeriodic L m) *
        (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ p) ^ (1 / p) := by
  have h := discrete_marcinkiewicz_multiplier hL hp (liftPeriodic L m) u
  simpa only [aMod_liftPeriodic L m] using h

/-- **Sharp $p = 2$ discrete Marcinkiewicz multiplier theorem (local variation form)** with
dimension-independent constant $1$. -/
theorem discrete_marcinkiewicz_multiplier_two_local {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) (aMod L a) u x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      dyadicLocalVar d L a *
        (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) :=
  piMultiplier_p2_bound (dyadicLocalVar_nonneg d L a) (aMod L a) u fun m ↦ by
    rw [aMod_apply]
    exact norm_le_dyadicLocalVar a fun i ↦ symmRep_mem_symmInterval hL (m i)

/-- **Sharp $p = 2$ discrete Marcinkiewicz multiplier theorem (total variation form)** with
dimension-independent constant $1$. -/
theorem discrete_marcinkiewicz_multiplier_two {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) (aMod L a) u x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      dyadicVar d L a *
        (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) :=
  (discrete_marcinkiewicz_multiplier_two_local hL a u).trans <|
    mul_le_mul_of_nonneg_right (dyadicLocalVar_le_dyadicVar d L a)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

/-- **Sharp $p = 2$ discrete Marcinkiewicz multiplier theorem for symbols on
`Fin d → ZMod (2 * L)`** with dimension-independent constant $1$. -/
theorem discrete_marcinkiewicz_multiplier_two_zmod {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    (m u : (Fin d → ZMod (2 * L)) → ℂ) :
    (∑ x : Fin d → ZMod (2 * L), ‖piMultiplier (2 * L) m u x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      dyadicVar d L (liftPeriodic L m) *
        (∑ x : Fin d → ZMod (2 * L), ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have h := discrete_marcinkiewicz_multiplier_two hL (liftPeriodic L m) u
  simpa only [aMod_liftPeriodic L m] using h

end MarcinkiewiczMultiplier

end ZMod
