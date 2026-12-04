module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.ZetaValues

/-!
# Preissmann's Identity and the Montgomery–Vaughan Hilbert Inequality

Formalizes the finite-sum Hilbert kernel, real and complex Hilbert operators, $\delta$-well-spaced
real sequences, the Basel row-square bound ($\pi^2 / (3\delta^2)$), Preissmann's exact $L^2$
partial-fractions identity, and the sharp Montgomery–Vaughan Hilbert inequalities ($\pi / \delta$).

## Main declarations

- `AnalyticNumberTheory.hilbertKernel`, `AnalyticNumberTheory.hilbertOp`,
  `AnalyticNumberTheory.hilbertComplexOp`: Hilbert kernel and real/complex operators.
- `AnalyticNumberTheory.hilbertRowSum`, `AnalyticNumberTheory.hilbertRowSqSum`,
  `AnalyticNumberTheory.IsWellSpaced`, `AnalyticNumberTheory.exists_isWellSpaced_fin_two`,
  `AnalyticNumberTheory.exists_not_isWellSpaced`: row sums and $\delta$-well-spacing.
- `AnalyticNumberTheory.hilbertRowSqSum_le`: Basel row-square bound $\pi^2 / (3\delta^2)$.
- `AnalyticNumberTheory.preissmann_identity`,
  `AnalyticNumberTheory.sum_hilbertOp_sq_sub_two_mul_le`: Preissmann's identity and corollary.
- `AnalyticNumberTheory.sum_hilbertOp_sq_le`,
  `AnalyticNumberTheory.sum_norm_hilbertComplexOp_sq_le`,
  `AnalyticNumberTheory.abs_sum_hilbert_le`, `AnalyticNumberTheory.norm_sum_hilbert_complex_le`,
  `AnalyticNumberTheory.norm_sum_hilbert_complex_conj_le`: sharp $\pi / \delta$ Hilbert bounds.
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Kernel and Operators -/

/-- The Hilbert kernel $(f(m) - f(n))^{-1}$ for $m \ne n$, guarded to $0$ on $m = n$. -/
noncomputable def hilbertKernel {ι : Type*} (f : ι → ℝ) (m n : ι) : ℝ := by
  classical exact if m = n then 0 else (f m - f n)⁻¹

/-- Definitional expansion of `AnalyticNumberTheory.hilbertKernel`. -/
theorem hilbertKernel_def {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (m n : ι) :
    hilbertKernel f m n = if m = n then 0 else (f m - f n)⁻¹ := by
  classical by_cases h : m = n <;> simp [hilbertKernel, h]

/-- On the diagonal $m = m$, `AnalyticNumberTheory.hilbertKernel` vanishes. -/
@[simp, grind =]
theorem hilbertKernel_self {ι : Type*} (f : ι → ℝ) (m : ι) : hilbertKernel f m m = 0 := by
  classical simp [hilbertKernel]

/-- Off the diagonal $m \ne n$, `AnalyticNumberTheory.hilbertKernel f m n = (f m - f n)⁻¹`. -/
theorem hilbertKernel_of_ne {ι : Type*} (f : ι → ℝ) {m n : ι} (h : m ≠ n) :
    hilbertKernel f m n = (f m - f n)⁻¹ := by
  classical simp [hilbertKernel, h]

/-- Skew-symmetry $K_f(n, m) = -K_f(m, n)$ of `AnalyticNumberTheory.hilbertKernel`. -/
theorem hilbertKernel_swap {ι : Type*} (f : ι → ℝ) (m n : ι) :
    hilbertKernel f n m = -hilbertKernel f m n := by
  by_cases h : m = n
  · subst h; simp
  · rw [hilbertKernel_of_ne f (Ne.symm h), hilbertKernel_of_ne f h, ← neg_sub, inv_neg]

/-- Negating the frequency sequence negates `AnalyticNumberTheory.hilbertKernel`. -/
theorem hilbertKernel_neg {ι : Type*} (f : ι → ℝ) (m n : ι) :
    hilbertKernel (-f) m n = -hilbertKernel f m n := by
  by_cases h : m = n
  · subst h; simp
  · simp only [hilbertKernel_of_ne _ h, Pi.neg_apply, ← inv_neg]; congr 1; ring

/-- The real Hilbert operator $(T_f u)_m = \sum_n K_f(m, n)\,u_n$. -/
noncomputable def hilbertOp {ι : Type*} [Fintype ι] (f u : ι → ℝ) (m : ι) : ℝ :=
  ∑ n : ι, hilbertKernel f m n * u n

/-- Definitional equality for `AnalyticNumberTheory.hilbertOp`. -/
theorem hilbertOp_def {ι : Type*} [Fintype ι] (f u : ι → ℝ) (m : ι) :
    hilbertOp f u m = ∑ n : ι, hilbertKernel f m n * u n := rfl

/-- Expression of `AnalyticNumberTheory.hilbertOp` as a sum over indices $n \ne m$. -/
theorem hilbertOp_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (f u : ι → ℝ) (m : ι) :
    hilbertOp f u m = ∑ n ∈ Finset.univ.erase m, (f m - f n)⁻¹ * u n := by
  rw [hilbertOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [hilbertKernel_self, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun _ hn ↦ by
    rw [hilbertKernel_of_ne f (Finset.ne_of_mem_erase hn).symm]

/-- At the zero sequence, `AnalyticNumberTheory.hilbertOp` vanishes. -/
@[simp, grind =]
theorem hilbertOp_zero {ι : Type*} [Fintype ι] (f : ι → ℝ) (m : ι) :
    hilbertOp f 0 m = 0 := by simp [hilbertOp_def]

/-- Additivity of `AnalyticNumberTheory.hilbertOp`. -/
theorem hilbertOp_add {ι : Type*} [Fintype ι] (f u v : ι → ℝ) (m : ι) :
    hilbertOp f (u + v) m = hilbertOp f u m + hilbertOp f v m := by
  simp only [hilbertOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `AnalyticNumberTheory.hilbertOp`. -/
theorem hilbertOp_smul {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (u : ι → ℝ) (m : ι) :
    hilbertOp f (c • u) m = c * hilbertOp f u m := by
  simp only [hilbertOp_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- The complex Hilbert operator $(T_f z)_m = \sum_n K_f(m, n)\,z_n$. -/
noncomputable def hilbertComplexOp {ι : Type*} [Fintype ι] (f : ι → ℝ) (z : ι → ℂ) (m : ι) : ℂ :=
  ∑ n : ι, (hilbertKernel f m n : ℂ) * z n

/-- Definitional equality for `AnalyticNumberTheory.hilbertComplexOp`. -/
theorem hilbertComplexOp_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (z : ι → ℂ) (m : ι) :
    hilbertComplexOp f z m = ∑ n : ι, (hilbertKernel f m n : ℂ) * z n := rfl

/-- At the zero sequence, `AnalyticNumberTheory.hilbertComplexOp` vanishes. -/
@[simp, grind =]
theorem hilbertComplexOp_zero {ι : Type*} [Fintype ι] (f : ι → ℝ) (m : ι) :
    hilbertComplexOp f 0 m = 0 := by simp [hilbertComplexOp_def]

/-- Additivity of `AnalyticNumberTheory.hilbertComplexOp`. -/
theorem hilbertComplexOp_add {ι : Type*} [Fintype ι] (f : ι → ℝ) (z w : ι → ℂ) (m : ι) :
    hilbertComplexOp f (z + w) m = hilbertComplexOp f z m + hilbertComplexOp f w m := by
  simp only [hilbertComplexOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `AnalyticNumberTheory.hilbertComplexOp`. -/
theorem hilbertComplexOp_smul {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℂ) (z : ι → ℂ) (m : ι) :
    hilbertComplexOp f (c • z) m = c * hilbertComplexOp f z m := by
  simp only [hilbertComplexOp_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Real part of `AnalyticNumberTheory.hilbertComplexOp` in terms of `hilbertOp`. -/
theorem re_hilbertComplexOp {ι : Type*} [Fintype ι] (f : ι → ℝ) (z : ι → ℂ) (m : ι) :
    (hilbertComplexOp f z m).re = hilbertOp f (fun n ↦ (z n).re) m := by
  simp [hilbertComplexOp_def, hilbertOp_def]

/-- Imaginary part of `AnalyticNumberTheory.hilbertComplexOp` in terms of `hilbertOp`. -/
theorem im_hilbertComplexOp {ι : Type*} [Fintype ι] (f : ι → ℝ) (z : ι → ℂ) (m : ι) :
    (hilbertComplexOp f z m).im = hilbertOp f (fun n ↦ (z n).im) m := by
  simp [hilbertComplexOp_def, hilbertOp_def]

/-! ### Row Sums and Well-Spacing -/

/-- The column/row sum $\sum_m K_f(m, n)$ of `AnalyticNumberTheory.hilbertKernel`. -/
noncomputable def hilbertRowSum {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) : ℝ :=
  ∑ m : ι, hilbertKernel f m n

/-- Definitional equality for `AnalyticNumberTheory.hilbertRowSum`. -/
theorem hilbertRowSum_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) :
    hilbertRowSum f n = ∑ m : ι, hilbertKernel f m n := rfl

/-- The row square sum $\sum_m K_f(m, n)^2$ of `AnalyticNumberTheory.hilbertKernel`. -/
noncomputable def hilbertRowSqSum {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) : ℝ :=
  ∑ m : ι, hilbertKernel f m n ^ 2

/-- Definitional equality for `AnalyticNumberTheory.hilbertRowSqSum`. -/
theorem hilbertRowSqSum_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) :
    hilbertRowSqSum f n = ∑ m : ι, hilbertKernel f m n ^ 2 := rfl

/-- Nonnegativity of `AnalyticNumberTheory.hilbertRowSqSum`. -/
theorem hilbertRowSqSum_nonneg {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) :
    0 ≤ hilbertRowSqSum f n := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Negating the frequency sequence leaves `AnalyticNumberTheory.hilbertRowSqSum` unchanged. -/
theorem hilbertRowSqSum_neg {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) :
    hilbertRowSqSum (-f) n = hilbertRowSqSum f n := by
  simp only [hilbertRowSqSum_def, hilbertKernel_neg, neg_sq]

/-- A real sequence $f : \iota \to \mathbb{R}$ is $\delta$-well-spaced if $\delta > 0$ and
$|f(m) - f(n)| \ge \delta$ for all distinct indices $m \ne n$. -/
def IsWellSpaced {ι : Type*} (f : ι → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ Pairwise fun m n ↦ δ ≤ |f m - f n|

/-- Definitional equality for `AnalyticNumberTheory.IsWellSpaced`. -/
theorem isWellSpaced_def {ι : Type*} (f : ι → ℝ) (δ : ℝ) :
    IsWellSpaced f δ = (0 < δ ∧ Pairwise fun m n ↦ δ ≤ |f m - f n|) := rfl

/-- Explicit pairwise characterization of `AnalyticNumberTheory.IsWellSpaced`. -/
@[simp, grind =]
theorem isWellSpaced_iff {ι : Type*} {f : ι → ℝ} {δ : ℝ} :
    IsWellSpaced f δ ↔ 0 < δ ∧ ∀ ⦃m n : ι⦄, m ≠ n → δ ≤ |f m - f n| := Iff.rfl

/-- Positivity of $\delta$ in `AnalyticNumberTheory.IsWellSpaced`. -/
theorem IsWellSpaced.pos {ι : Type*} {f : ι → ℝ} {δ : ℝ} (h : IsWellSpaced f δ) : 0 < δ := h.1

/-- Pairwise separation $|f(m) - f(n)| \ge \delta$ for $m \ne n$ under `IsWellSpaced`. -/
theorem IsWellSpaced.le_abs_sub {ι : Type*} {f : ι → ℝ} {δ : ℝ} (h : IsWellSpaced f δ)
    {m n : ι} (hmn : m ≠ n) : δ ≤ |f m - f n| := h.2 hmn

/-- A $\delta$-well-spaced sequence is injective. -/
theorem IsWellSpaced.injective {ι : Type*} {f : ι → ℝ} {δ : ℝ} (h : IsWellSpaced f δ) :
    Function.Injective f := fun _ _ hmn ↦ by_contra fun hne ↦ by
  have hle := h.le_abs_sub hne; rw [hmn, sub_self, abs_zero] at hle; linarith [h.pos]

/-- Negating a $\delta$-well-spaced sequence preserves `AnalyticNumberTheory.IsWellSpaced`. -/
theorem IsWellSpaced.neg {ι : Type*} {f : ι → ℝ} {δ : ℝ} (h : IsWellSpaced f δ) :
    IsWellSpaced (-f) δ := ⟨h.pos, fun _ _ hmn ↦ by
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h.le_abs_sub hmn⟩

/-- Precomposition with an injective map preserves `AnalyticNumberTheory.IsWellSpaced`. -/
theorem IsWellSpaced.comp_injective {ι κ : Type*} {f : ι → ℝ} {δ : ℝ}
    (h : IsWellSpaced f δ) {g : κ → ι} (hg : Function.Injective g) :
    IsWellSpaced (f ∘ g) δ := ⟨h.pos, fun _ _ hmn ↦ h.le_abs_sub (hg.ne hmn)⟩

/-- Non-vacuity witness: the natural embedding `Fin 2 → ℝ` is $1$-well-spaced. -/
theorem exists_isWellSpaced_fin_two : ∃ f : Fin 2 → ℝ, IsWellSpaced f 1 := by
  refine ⟨fun i ↦ (i : ℝ), one_pos, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Non-tautology witness: on any nontrivial type, the zero sequence is not $1$-well-spaced. -/
theorem exists_not_isWellSpaced {ι : Type*} [Nontrivial ι] : ∃ f : ι → ℝ, ¬ IsWellSpaced f 1 := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  obtain ⟨_, _, hmn⟩ := exists_pair_ne ι
  have hle := h.le_abs_sub hmn; simp at hle; norm_num at hle

/-! ### Basel Row-Square Bound and Preissmann's Identity -/

private lemma sum_filter_gt_hilbertKernel_sq_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (n : ι) :
    ∑ m ∈ Finset.univ.filter (fun m ↦ f n < f m), hilbertKernel f m n ^ 2 ≤
      Real.pi ^ 2 / (6 * δ ^ 2) := by
  classical
  set S : Finset ι := Finset.univ.filter (fun m ↦ f n < f m)
  set T : Finset ℝ := S.image f
  set g : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  have hS_eq : ∑ m ∈ S, hilbertKernel f m n ^ 2 = ∑ i : Fin T.card, (g i - f n)⁻¹ ^ 2 := calc
    ∑ m ∈ S, hilbertKernel f m n ^ 2 = ∑ m ∈ S, (f m - f n)⁻¹ ^ 2 :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hlt : f n < f m := (Finset.mem_filter.mp hm).2
        rw [hilbertKernel_of_ne f fun heq ↦ by subst heq; exact lt_irrefl _ hlt]
    _ = ∑ x ∈ T, (x - f n)⁻¹ ^ 2 :=
      (Finset.sum_image (f := fun x ↦ (x - f n)⁻¹ ^ 2) fun _ _ _ _ h ↦ hf.injective h).symm
    _ = ∑ i : Fin T.card, (g i - f n)⁻¹ ^ 2 := by
      conv_lhs => rw [← Finset.image_orderEmbOfFin_univ T rfl]
      exact Finset.sum_image fun _ _ _ _ h ↦ g.injective h
  have hgap : ∀ (j : ℕ) (hj : j < T.card), ((j + 1 : ℕ) : ℝ) * δ ≤ g ⟨j, hj⟩ - f n := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨m, hmS, hfm⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨0, hj⟩)
      have hlt : f n < f m := (Finset.mem_filter.mp hmS).2
      have hle := hf.le_abs_sub (m := m) (n := n) fun heq ↦ by subst heq; exact lt_irrefl _ hlt
      rw [abs_of_pos (sub_pos.mpr hlt), hfm] at hle; simpa using hle
    | succ j ih =>
      intro hj
      have hj0 : j < T.card := Nat.lt_of_succ_lt hj
      obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨j, hj0⟩)
      obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨j + 1, hj⟩)
      have hlt : g ⟨j, hj0⟩ < g ⟨j + 1, hj⟩ := g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hle := hf.le_abs_sub (m := m₂) (n := m₁) fun heq ↦ by
        rw [← hm₁, ← hm₂, heq] at hlt; exact lt_irrefl _ hlt
      rw [abs_of_pos (hm₁ ▸ hm₂ ▸ sub_pos.mpr hlt), hm₁, hm₂] at hle
      have hstep := ih hj0; push_cast at hstep ⊢; linarith
  have hsum_le : ∑ i : Fin T.card, (g i - f n)⁻¹ ^ 2 ≤
      (∑ i : Fin T.card, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ 2) / δ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) * δ :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hf.pos
    calc (g i - f n)⁻¹ ^ 2 = ((g i - f n) ^ 2)⁻¹ := by rw [inv_pow]
      _ ≤ ((((i.val + 1 : ℕ) : ℝ) * δ) ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos hi 2) (pow_le_pow_left₀ hi.le (hgap i.val i.isLt) 2)
      _ = (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ 2 / δ ^ 2 := by ring
  have hzeta : ∑ i : Fin T.card, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2),
      ← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)
        fun _ _ _ _ h ↦ Nat.succ.inj h]
    exact sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_zeta_two
  rw [hS_eq]
  exact hsum_le.trans ((div_le_div_of_nonneg_right hzeta (sq_nonneg δ)).trans_eq (by ring))

/-- **Basel row-square bound**: for any $\delta$-well-spaced sequence $f : \iota \to \mathbb{R}$,
each row square sum $\sum_m K_f(m, n)^2$ is at most $\pi^2 / (3\delta^2)$. -/
theorem hilbertRowSqSum_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (n : ι) :
    hilbertRowSqSum f n ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  have hsplit : hilbertRowSqSum f n =
      ∑ m ∈ Finset.univ.filter (fun m ↦ f n < f m), hilbertKernel f m n ^ 2 +
        ∑ m ∈ Finset.univ.filter (fun m ↦ (-f) n < (-f) m), hilbertKernel (-f) m n ^ 2 := by
    rw [hilbertRowSqSum_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hilbertKernel_neg, neg_sq, Pi.neg_apply, neg_lt_neg_iff]
    rcases lt_trichotomy (f n) (f m) with h | h | h
    · simp [h, h.not_gt]
    · obtain rfl := hf.injective h.symm; simp
    · simp [h, h.not_gt]
  calc hilbertRowSqSum f n = _ := hsplit
    _ ≤ Real.pi ^ 2 / (6 * δ ^ 2) + Real.pi ^ 2 / (6 * δ ^ 2) := add_le_add
        (sum_filter_gt_hilbertKernel_sq_le hf n) (sum_filter_gt_hilbertKernel_sq_le hf.neg n)
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := by ring

private lemma hilbertKernel_sq_swap {ι : Type*} (f : ι → ℝ) (m n : ι) :
    hilbertKernel f m n ^ 2 = hilbertKernel f n m ^ 2 := by rw [hilbertKernel_swap, neg_sq]

private lemma hilbertKernel_mul_hilbertKernel {ι : Type*} {f : ι → ℝ} (hf : Function.Injective f)
    (m n k : ι) :
    hilbertKernel f m n * hilbertKernel f m k =
      (by classical exact if n = k then hilbertKernel f m n ^ 2 else 0) +
        hilbertKernel f n k * (hilbertKernel f m n - hilbertKernel f m k) +
        (by classical exact if m = n then hilbertKernel f n k ^ 2 else 0) +
        (by classical exact if m = k then hilbertKernel f n k ^ 2 else 0) := by
  classical
  by_cases hnk : n = k
  · subst hnk; simp [sq]
  · simp only [hnk, ↓reduceIte, zero_add]
    by_cases hmn : m = n
    · subst hmn; simp [hnk, sq]
    · by_cases hmk : m = k
      · subst hmk
        simp only [hmn, ↓reduceIte, hilbertKernel_self, sub_zero, mul_zero, add_zero]
        rw [hilbertKernel_swap f m n]; ring
      · simp only [hmn, ↓reduceIte, hmk, add_zero]
        rw [hilbertKernel_of_ne f hmn, hilbertKernel_of_ne f hmk, hilbertKernel_of_ne f hnk]
        have hne {a b : ι} (hab : a ≠ b) : f a - f b ≠ 0 := sub_ne_zero.mpr (hf.ne hab)
        field_simp [hne hmn, hne hmk, hne hnk]; ring

/-- **Preissmann's finite-sum identity**: for any injective sequence $f : \iota \to \mathbb{R}$
and any vector $u : \iota \to \mathbb{R}$,
$\sum_m (T_f u)_m^2 = 2 \sum_n (\sum_m K_f(m, n))\,u_n\,(T_f u)_n +
3 \sum_n (\sum_m K_f(m, n)^2)\,u_n^2 - \sum_{n, k} K_f(n, k)^2\,(u_n - u_k)^2$. -/
theorem preissmann_identity {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : Function.Injective f) (u : ι → ℝ) :
    ∑ m : ι, hilbertOp f u m ^ 2 =
      2 * ∑ n : ι, hilbertRowSum f n * u n * hilbertOp f u n +
        3 * ∑ n : ι, hilbertRowSqSum f n * u n ^ 2 -
          ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * (u n - u k) ^ 2 := by
  classical
  have hlhs : ∑ m : ι, hilbertOp f u m ^ 2 =
      ∑ m : ι, ∑ n : ι, ∑ k : ι, (hilbertKernel f m n * hilbertKernel f m k) * (u n * u k) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [hilbertOp_def, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if n = k then hilbertKernel f m n ^ 2 else 0) * (u n * u k) =
      ∑ n : ι, hilbertRowSqSum f n * u n ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      hilbertRowSqSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (hilbertKernel f n k * (hilbertKernel f m n - hilbertKernel f m k)) * (u n * u k) =
      2 * ∑ n : ι, hilbertRowSum f n * u n * hilbertOp f u n := by
    have hsplit : ∀ m n k : ι,
        (hilbertKernel f n k * (hilbertKernel f m n - hilbertKernel f m k)) * (u n * u k) =
          hilbertKernel f m n * (hilbertKernel f n k * u k * u n) -
            hilbertKernel f m k * (hilbertKernel f n k * u n * u k) := fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have ha : ∑ m : ι, ∑ n : ι, ∑ k : ι, hilbertKernel f m n * (hilbertKernel f n k * u k * u n) =
        ∑ n : ι, hilbertRowSum f n * u n * hilbertOp f u n := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hilbertRowSum_def, ← hilbertOp_def]; ring
    have hb : ∑ m : ι, ∑ n : ι, ∑ k : ι, hilbertKernel f m k * (hilbertKernel f n k * u n * u k) =
        -(∑ k : ι, hilbertRowSum f k * u k * hilbertOp f u k) := by
      have heq : ∀ m n k : ι, hilbertKernel f m k * (hilbertKernel f n k * u n * u k) =
          -(u k * (hilbertKernel f m k * (hilbertKernel f k n * u n))) := fun m n k ↦ by
        rw [hilbertKernel_swap f n k]; ring
      simp_rw [heq, Finset.sum_neg_distrib]; congr 1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hilbertRowSum_def, ← hilbertOp_def]; ring
    rw [ha, hb]; ring
  have h3 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if m = n then hilbertKernel f n k ^ 2 else 0) * (u n * u k) =
      ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * (u n * u k) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (by simp)
  have h4 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if m = k then hilbertKernel f n k ^ 2 else 0) * (u n * u k) =
      ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * (u n * u k) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (by simp)
  have hdiff : ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * (u n - u k) ^ 2 =
      2 * ∑ n : ι, hilbertRowSqSum f n * u n ^ 2 -
        2 * ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * (u n * u k) := by
    have hs : ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * u n ^ 2 =
        ∑ n : ι, hilbertRowSqSum f n * u n ^ 2 := Finset.sum_congr rfl fun n _ ↦ by
      simp_rw [← Finset.sum_mul, hilbertRowSqSum_def, hilbertKernel_sq_swap f n]
    have hexp : ∀ n k : ι, hilbertKernel f n k ^ 2 * (u n - u k) ^ 2 =
        hilbertKernel f n k ^ 2 * u n ^ 2 + hilbertKernel f k n ^ 2 * u k ^ 2 -
          2 * (hilbertKernel f n k ^ 2 * (u n * u k)) := fun n k ↦ by
      rw [hilbertKernel_sq_swap f n k]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs, Finset.sum_comm, hs]; ring
  simp_rw [hlhs, hilbertKernel_mul_hilbertKernel hf, add_mul, Finset.sum_add_distrib,
    h1, h2, h3, h4]
  linarith

/-- Dropping the nonpositive remainder term in `AnalyticNumberTheory.preissmann_identity` gives
$\sum_m (T_f u)_m^2 - 2\sum_n (\sum_m K_f(m, n))\,u_n\,(T_f u)_n \le
3 \sum_n (\sum_m K_f(m, n)^2)\,u_n^2$. -/
theorem sum_hilbertOp_sq_sub_two_mul_le {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : Function.Injective f) (u : ι → ℝ) :
    ∑ m : ι, hilbertOp f u m ^ 2 - 2 * ∑ n : ι, hilbertRowSum f n * u n * hilbertOp f u n ≤
      3 * ∑ n : ι, hilbertRowSqSum f n * u n ^ 2 := by
  have hrem : 0 ≤ ∑ n : ι, ∑ k : ι, hilbertKernel f n k ^ 2 * (u n - u k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [preissmann_identity hf u]

/-! ### Montgomery–Vaughan Hilbert Inequalities -/

private lemma exists_max_hilbertOp_unit_sphere {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) :
    ∃ u : ι → ℝ, (∑ n : ι, u n ^ 2 = 1) ∧
      ∀ v : ι → ℝ, (∑ m : ι, hilbertOp f v m ^ 2) ≤
        (∑ m : ι, hilbertOp f u m ^ 2) * (∑ n : ι, v n ^ 2) := by
  classical
  set S : Set (ι → ℝ) := {v : ι → ℝ | ∑ n : ι, v n ^ 2 = 1}
  set Q : (ι → ℝ) → ℝ := fun v ↦ ∑ m : ι, hilbertOp f v m ^ 2
  set N : (ι → ℝ) → ℝ := fun v ↦ ∑ n : ι, v n ^ 2
  have hS_sub : S ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : v i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hv
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
    (isClosed_singleton.preimage (show Continuous N by dsimp [N]; fun_prop)) hS_sub
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨u, huS, hu_max⟩ := hS_compact.exists_isMaxOn
    ⟨fun i ↦ if i = i₀ then 1 else 0, by simp [S]⟩
    (show Continuous Q by simp only [Q, hilbertOp_def]; fun_prop).continuousOn
  refine ⟨u, huS, fun v ↦ ?_⟩
  by_cases hNv : N v = 0
  · simp [hilbertOp_def, (Finset.sum_sq_eq_zero_iff Finset.univ v).mp hNv]
  · have hNv_pos : 0 < N v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hNv)
    set c : ℝ := (Real.sqrt (N v))⁻¹
    have hc2 : c ^ 2 = (N v)⁻¹ := by simp [c, Real.sq_sqrt hNv_pos.le]
    have hQv' : Q (c • v) ≤ Q u := hu_max (by
      change ∑ n : ι, (c * v n) ^ 2 = 1
      simp_rw [mul_pow, ← Finset.mul_sum]; change c ^ 2 * N v = 1; rw [hc2, inv_mul_cancel₀ hNv])
    rw [show Q (c • v) = c ^ 2 * Q v by simp_rw [Q, hilbertOp_smul, mul_pow, ← Finset.mul_sum],
      hc2, inv_mul_eq_div, div_le_iff₀ hNv_pos] at hQv'
    exact hQv'

private lemma hilbertOp_comp_hilbertOp_eq_neg_mul {ι : Type*} [Fintype ι] (f : ι → ℝ)
    {u : ι → ℝ} {μSq : ℝ}
    (hu_eq : ∑ m : ι, hilbertOp f u m ^ 2 = μSq * ∑ n : ι, u n ^ 2)
    (hmax : ∀ v : ι → ℝ, (∑ m : ι, hilbertOp f v m ^ 2) ≤ μSq * ∑ n : ι, v n ^ 2) :
    ∀ n : ι, hilbertOp f (hilbertOp f u) n = -(μSq * u n) := by
  have hquad : ∀ w : ι → ℝ,
      ∑ m : ι, hilbertOp f u m * hilbertOp f w m - μSq * ∑ n : ι, u n * w n = 0 := fun w ↦ by
    set a : ℝ := ∑ m : ι, hilbertOp f u m * hilbertOp f w m - μSq * ∑ n : ι, u n * w n
    set b : ℝ := μSq * (∑ n : ι, w n ^ 2) - ∑ m : ι, hilbertOp f w m ^ 2
    have hineq : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b := fun t ↦ by
      have hsq (x y : ℝ) : (x + t * y) ^ 2 = x ^ 2 + 2 * t * (x * y) + t ^ 2 * y ^ 2 := by ring
      have hpert := hmax (u + t • w)
      have hQ : ∑ m, hilbertOp f (u + t • w) m ^ 2 = (∑ m, hilbertOp f u m ^ 2) +
          2 * t * (∑ m, hilbertOp f u m * hilbertOp f w m) + t ^ 2 * ∑ m, hilbertOp f w m ^ 2 := by
        simp_rw [hilbertOp_add, hilbertOp_smul, hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hN : ∑ n, (u + t • w) n ^ 2 =
          (∑ n, u n ^ 2) + 2 * t * (∑ n, u n * w n) + t ^ 2 * ∑ n, w n ^ 2 := by
        simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [hQ, hN, hu_eq] at hpert; dsimp [a, b]; linarith
    by_contra ha0
    have hb1 : 0 < b + 1 := by linarith [sub_nonneg.mpr (hmax w)]
    have hmul := mul_le_mul_of_nonneg_right (hineq (a / (b + 1))) (sq_nonneg (b + 1))
    field_simp [hb1.ne'] at hmul; nlinarith [sq_pos_of_ne_zero ha0, sub_nonneg.mpr (hmax w)]
  have hadj : ∀ w : ι → ℝ, ∑ m : ι, hilbertOp f u m * hilbertOp f w m =
      -(∑ n : ι, hilbertOp f (hilbertOp f u) n * w n) := fun w ↦ calc
    ∑ m, hilbertOp f u m * hilbertOp f w m
        = ∑ m, ∑ n, hilbertOp f u m * (hilbertKernel f m n * w n) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hilbertOp_def (u := w), Finset.mul_sum]
    _ = ∑ n, ∑ m, -(hilbertKernel f n m * hilbertOp f u m * w n) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [hilbertKernel_swap f _ _]; ring
    _ = -(∑ n, hilbertOp f (hilbertOp f u) n * w n) := by
        simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hilbertOp_def]
  set w₀ : ι → ℝ := fun n ↦ -(hilbertOp f (hilbertOp f u) n + μSq * u n)
  have hw₀ := hquad w₀
  have hcomb : -(∑ n, hilbertOp f (hilbertOp f u) n * w₀ n) - μSq * ∑ n, u n * w₀ n =
      ∑ n, w₀ n ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [w₀]; ring
  rw [hadj w₀, hcomb] at hw₀
  intro n
  have hn := (Finset.sum_sq_eq_zero_iff Finset.univ w₀).mp hw₀ n (Finset.mem_univ n)
  dsimp [w₀] at hn; linarith

/-- **Montgomery–Vaughan Hilbert inequality ($L^2$ operator form)**: for any
$\delta$-well-spaced sequence $f : \iota \to \mathbb{R}$ and any $u : \iota \to \mathbb{R}$,
$\sum_m (T_f u)_m^2 \le (\pi^2 / \delta^2) \sum_n u_n^2$. -/
theorem sum_hilbertOp_sq_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (u : ι → ℝ) :
    ∑ m : ι, hilbertOp f u m ^ 2 ≤ (Real.pi ^ 2 / δ ^ 2) * ∑ n : ι, u n ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · obtain ⟨u₀, hu₀_norm, hu₀_max⟩ := exists_max_hilbertOp_unit_sphere f
    let μSq : ℝ := ∑ m : ι, hilbertOp f u₀ m ^ 2
    have hμSq_nn : 0 ≤ μSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have heig := hilbertOp_comp_hilbertOp_eq_neg_mul f
      (show ∑ m, hilbertOp f u₀ m ^ 2 = μSq * ∑ n, u₀ n ^ 2 by rw [hu₀_norm, mul_one]) hu₀_max
    let v₀ : ι → ℝ := hilbertOp f u₀
    have hTv₀_norm : ∑ m : ι, hilbertOp f v₀ m ^ 2 = μSq ^ 2 := by
      simp_rw [v₀, heig, neg_sq, mul_pow, ← Finset.mul_sum, hu₀_norm, mul_one]
    let C : ℝ := ∑ n : ι, hilbertRowSum f n * u₀ n * v₀ n
    have hC_v₀ : ∑ n : ι, hilbertRowSum f n * v₀ n * hilbertOp f v₀ n = -μSq * C := by
      dsimp only [C, v₀]; simp_rw [heig]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hrow : ∀ w : ι → ℝ, 3 * ∑ n, hilbertRowSqSum f n * w n ^ 2 ≤
        (Real.pi ^ 2 / δ ^ 2) * ∑ n, w n ^ 2 := fun w ↦ calc
      3 * ∑ n, hilbertRowSqSum f n * w n ^ 2
          ≤ 3 * ∑ n, (Real.pi ^ 2 / (3 * δ ^ 2)) * w n ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
              mul_le_mul_of_nonneg_right (hilbertRowSqSum_le hf n) (sq_nonneg _)) (by norm_num)
      _ = (Real.pi ^ 2 / δ ^ 2) * ∑ n, w n ^ 2 := by rw [← Finset.mul_sum]; ring
    have hu_preiss : μSq - 2 * C ≤ Real.pi ^ 2 / δ ^ 2 :=
      (sum_hilbertOp_sq_sub_two_mul_le hf.injective u₀).trans (by simpa [hu₀_norm] using hrow u₀)
    have hv_preiss := sum_hilbertOp_sq_sub_two_mul_le hf.injective v₀
    rw [hTv₀_norm, hC_v₀] at hv_preiss
    have hμSq_le : μSq ≤ Real.pi ^ 2 / δ ^ 2 := by
      by_cases h0 : μSq = 0
      · rw [h0]; positivity
      · have := mul_le_mul_of_nonneg_left hu_preiss hμSq_nn
        nlinarith [lt_of_le_of_ne hμSq_nn (Ne.symm h0), hrow v₀]
    exact (hu₀_max u).trans (mul_le_mul_of_nonneg_right hμSq_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Montgomery–Vaughan Hilbert inequality (complex $L^2$ operator form)**: for any
$\delta$-well-spaced sequence $f : \iota \to \mathbb{R}$ and any $z : \iota \to \mathbb{C}$,
$\sum_m \|(T_f z)_m\|^2 \le (\pi^2 / \delta^2) \sum_n \|z_n\|^2$. -/
theorem sum_norm_hilbertComplexOp_sq_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (z : ι → ℂ) :
    ∑ m : ι, ‖hilbertComplexOp f z m‖ ^ 2 ≤ (Real.pi ^ 2 / δ ^ 2) * ∑ n : ι, ‖z n‖ ^ 2 := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← sq, re_hilbertComplexOp, im_hilbertComplexOp,
    Finset.sum_add_distrib, mul_add]
  exact add_le_add (sum_hilbertOp_sq_le hf _) (sum_hilbertOp_sq_le hf _)

/-- **Montgomery–Vaughan Hilbert inequality (complex bilinear form)**: for any
$\delta$-well-spaced sequence $f : \iota \to \mathbb{R}$ and $x, y : \iota \to \mathbb{C}$,
$\|\sum_{m, n} x_m y_n K_f(m, n)\| \le (\pi / \delta) (\sum_m \|x_m\|^2)^{1/2}
(\sum_n \|y_n\|^2)^{1/2}$. -/
theorem norm_sum_hilbert_complex_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (x y : ι → ℂ) :
    ‖∑ m : ι, ∑ n : ι, x m * y n * (hilbertKernel f m n : ℂ)‖ ≤
      (Real.pi / δ) * (∑ m : ι, ‖x m‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ n : ι, ‖y n‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hsum_eq : ∑ m : ι, ∑ n : ι, x m * y n * (hilbertKernel f m n : ℂ) =
      ∑ m : ι, x m * hilbertComplexOp f y m := Finset.sum_congr rfl fun m _ ↦ by
    rw [hilbertComplexOp_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htri : ‖∑ m, x m * hilbertComplexOp f y m‖ ≤ ∑ m, ‖x m‖ * ‖hilbertComplexOp f y m‖ :=
    (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  have hAx : 0 ≤ ∑ m : ι, ‖x m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBy : 0 ≤ ∑ n : ι, ‖y n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : (∑ m, ‖x m‖ * ‖hilbertComplexOp f y m‖) ^ 2 ≤
      ((Real.pi / δ) * Real.sqrt (∑ m, ‖x m‖ ^ 2) * Real.sqrt (∑ n, ‖y n‖ ^ 2)) ^ 2 := calc
    (∑ m, ‖x m‖ * ‖hilbertComplexOp f y m‖) ^ 2
        ≤ (∑ m, ‖x m‖ ^ 2) * ∑ m, ‖hilbertComplexOp f y m‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ (∑ m, ‖x m‖ ^ 2) * ((Real.pi ^ 2 / δ ^ 2) * ∑ n, ‖y n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_norm_hilbertComplexOp_sq_le hf y) hAx
    _ = ((Real.pi / δ) * Real.sqrt (∑ m, ‖x m‖ ^ 2) * Real.sqrt (∑ n, ‖y n‖ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hAx, Real.sq_sqrt hBy, div_pow]; ring
  have hpi : 0 ≤ Real.pi / δ := div_nonneg Real.pi_pos.le hf.pos.le
  rw [hsum_eq]; simp only [← Real.sqrt_eq_rpow]
  exact htri.trans ((Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Montgomery–Vaughan Hilbert inequality (complex sesquilinear form)**: for any
$\delta$-well-spaced sequence $f : \iota \to \mathbb{R}$ and $x, y : \iota \to \mathbb{C}$,
$\|\sum_{m, n} x_m \overline{y_n} K_f(m, n)\| \le (\pi / \delta) (\sum_m \|x_m\|^2)^{1/2}
(\sum_n \|y_n\|^2)^{1/2}$. -/
theorem norm_sum_hilbert_complex_conj_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (x y : ι → ℂ) :
    ‖∑ m : ι, ∑ n : ι, x m * star (y n) * (hilbertKernel f m n : ℂ)‖ ≤
      (Real.pi / δ) * (∑ m : ι, ‖x m‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ n : ι, ‖y n‖ ^ 2) ^ (1 / 2 : ℝ) := by
  simpa only [norm_star] using norm_sum_hilbert_complex_le hf x (fun n ↦ star (y n))

/-- **Montgomery–Vaughan Hilbert inequality (real bilinear form)**: for any $\delta$-well-spaced
sequence $f : \iota \to \mathbb{R}$ and $x, y : \iota \to \mathbb{R}$,
$\lvert \sum_{m, n} x_m y_n K_f(m, n) \rvert \le (\pi / \delta) (\sum_m x_m^2)^{1/2}
(\sum_n y_n^2)^{1/2}$. -/
theorem abs_sum_hilbert_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (x y : ι → ℝ) :
    |∑ m : ι, ∑ n : ι, x m * y n * hilbertKernel f m n| ≤
      (Real.pi / δ) * (∑ m : ι, x m ^ 2) ^ (1 / 2 : ℝ) *
        (∑ n : ι, y n ^ 2) ^ (1 / 2 : ℝ) := by
  have h := norm_sum_hilbert_complex_le hf (fun m ↦ (x m : ℂ)) (fun n ↦ (y n : ℂ))
  rw [show (∑ m, ∑ n, (x m : ℂ) * (y n : ℂ) * (hilbertKernel f m n : ℂ)) =
    ((∑ m, ∑ n, x m * y n * hilbertKernel f m n : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

end AnalyticNumberTheory
