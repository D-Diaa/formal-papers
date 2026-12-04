module

public import PaperLib.LinearAlgebra.TensorProduct.TensorRing.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Rank-One Tensor Extremization via Bilinear 4-Corner Dynamic Programming

This module develops exact global minimum and maximum characterization for order-`d` rank-one
tensors `outerProd u` over finite product grids `(k : Fin d) → Fin (n k)` inside
`namespace PaperLib.Matrix`: mode-wise separable extremality for nonnegative factors, exact
4-corner bilinear min/max identities on `ℝ` for factors of arbitrary sign and zero entries,
linear-time prefix dynamic programming `rankOnePrefixExtrema` and witness-tracking
`rankOneExtremaWithWitness` with full optimality proofs, and a concrete 3-mode mixed-sign and
zero witness on `![3, 2, 2]`.

## Main declarations

* `PaperLib.Matrix.rankOne_nonneg_isLeast`, `PaperLib.Matrix.rankOne_nonneg_isGreatest`: global
  minimum and maximum of a nonnegative rank-one tensor `outerProd u` equal the product of the
  mode-wise minima and maxima.
* `PaperLib.Matrix.inf_four_le_mul`, `PaperLib.Matrix.mul_le_sup_four`,
  `PaperLib.Matrix.min_mul_eq_inf_four`, `PaperLib.Matrix.max_mul_eq_sup_four`,
  `PaperLib.Matrix.isLeast_mul_Icc_inf_four`, `PaperLib.Matrix.isGreatest_mul_Icc_sup_four`:
  exact 4-corner bilinear min/max bounds and identities on `ℝ` for arbitrary signs and zeros.
* `PaperLib.Matrix.rankOnePrefixProd`, `PaperLib.Matrix.rankOnePrefixExtrema`,
  `PaperLib.Matrix.rankOnePrefixExtrema_spec`, `PaperLib.Matrix.rankOneExtremaWithWitness`,
  `PaperLib.Matrix.rankOneExtremaWithWitness_spec`: linear-time prefix dynamic programming and
  witness-tracking extremization for general mixed-sign rank-one tensors.
* `PaperLib.Matrix.mixedSignFactors3Witness`, `PaperLib.Matrix.mixedSignTensor3Witness`,
  `PaperLib.Matrix.isLeast_mixedSignTensor3Witness`,
  `PaperLib.Matrix.isGreatest_mixedSignTensor3Witness`: concrete `3 × 2 × 2` mixed-sign + zero
  rank-one witness with exact global minimum `-12` and maximum `18` (strictly sharper than
  mode-wise naive extrema `-6` and `6`).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Nonnegative rank-one extremality -/

section NonnegRankOne

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ihs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ihs hfs (hfa.trans hfga)

/-- Global minimum of a nonnegative rank-one tensor `outerProd u` over `[∀ k, Nonempty (Fin (n k))]`
equals the product of the mode-wise minima `Finset.univ.inf' Finset.univ_nonempty (u k)`. -/
theorem rankOne_nonneg_isLeast {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) (hu : ∀ k i, 0 ≤ u k i) :
    IsLeast (Set.range (outerProd u))
      (∏ k : Fin d, Finset.univ.inf' Finset.univ_nonempty (u k)) := by
  have hmem : ∀ k : Fin d, ∃ i : Fin (n k),
      Finset.univ.inf' Finset.univ_nonempty (u k) = u k i :=
    fun k ↦ let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (u k); ⟨i, hi⟩
  choose Imin hImin using hmem
  refine ⟨⟨Imin, ?_⟩, ?_⟩
  · rw [outerProd_apply]
    exact Finset.prod_congr rfl fun k _ ↦ (hImin k).symm
  · rintro _ ⟨I, rfl⟩
    rw [outerProd_apply]
    refine prod_le_prod_nonneg (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · exact Finset.le_inf' Finset.univ_nonempty (u k) fun i _ ↦ hu k i
    · exact Finset.inf'_le (u k) (Finset.mem_univ (I k))

/-- Global maximum of a nonnegative rank-one tensor `outerProd u` over `[∀ k, Nonempty (Fin (n k))]`
equals the product of the mode-wise maxima `Finset.univ.sup' Finset.univ_nonempty (u k)`. -/
theorem rankOne_nonneg_isGreatest {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) (hu : ∀ k i, 0 ≤ u k i) :
    IsGreatest (Set.range (outerProd u))
      (∏ k : Fin d, Finset.univ.sup' Finset.univ_nonempty (u k)) := by
  have hmem : ∀ k : Fin d, ∃ i : Fin (n k),
      Finset.univ.sup' Finset.univ_nonempty (u k) = u k i :=
    fun k ↦ let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (u k); ⟨i, hi⟩
  choose Imax hImax using hmem
  refine ⟨⟨Imax, ?_⟩, ?_⟩
  · rw [outerProd_apply]
    exact Finset.prod_congr rfl fun k _ ↦ (hImax k).symm
  · rintro _ ⟨I, rfl⟩
    rw [outerProd_apply]
    exact prod_le_prod_nonneg (fun k _ ↦ hu k (I k))
      (fun k _ ↦ Finset.le_sup' (u k) (Finset.mem_univ (I k)))

end NonnegRankOne

/-! ### 2. Exact 4-corner bilinear min/max identities on `ℝ` -/

section FourCornerBilinear

private lemma min_mul_le_mul_of_mem_Icc (x : ℝ) {a₂ y b₂ : ℝ} (hay : a₂ ≤ y) (hyb : y ≤ b₂) :
    min (x * a₂) (x * b₂) ≤ x * y := by
  rcases le_total 0 x with hx | hx
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hay hx)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyb hx)

private lemma mul_le_max_mul_of_mem_Icc (x : ℝ) {a₂ y b₂ : ℝ} (hay : a₂ ≤ y) (hyb : y ≤ b₂) :
    x * y ≤ max (x * a₂) (x * b₂) := by
  rcases le_total 0 x with hx | hx
  · exact (mul_le_mul_of_nonneg_left hyb hx).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hay hx).trans (le_max_left _ _)

private lemma min_mul_right_le_of_mem_Icc {a₁ x b₁ : ℝ} (hax : a₁ ≤ x) (hxb : x ≤ b₁) (c : ℝ) :
    min (a₁ * c) (b₁ * c) ≤ x * c := by
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hax hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxb hc)

private lemma mul_right_le_max_mul_of_mem_Icc {a₁ x b₁ : ℝ} (hax : a₁ ≤ x) (hxb : x ≤ b₁) (c : ℝ) :
    x * c ≤ max (a₁ * c) (b₁ * c) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_right hxb hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hax hc).trans (le_max_left _ _)

/-- Lower 4-corner bilinear bound: for `a₁ ≤ x ≤ b₁` and `a₂ ≤ y ≤ b₂` in `ℝ` of arbitrary signs,
`min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)) ≤ x * y`. -/
theorem inf_four_le_mul {a₁ x b₁ a₂ y b₂ : ℝ}
    (hax : a₁ ≤ x) (hxb : x ≤ b₁) (hay : a₂ ≤ y) (hyb : y ≤ b₂) :
    min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)) ≤ x * y := by
  refine le_trans (le_min ?_ ?_) (min_mul_le_mul_of_mem_Icc x hay hyb)
  · refine le_trans (le_min ?_ ?_) (min_mul_right_le_of_mem_Icc hax hxb a₂)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
  · refine le_trans (le_min ?_ ?_) (min_mul_right_le_of_mem_Icc hax hxb b₂)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Upper 4-corner bilinear bound: for `a₁ ≤ x ≤ b₁` and `a₂ ≤ y ≤ b₂` in `ℝ` of arbitrary signs,
`x * y ≤ max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂))`. -/
theorem mul_le_sup_four {a₁ x b₁ a₂ y b₂ : ℝ}
    (hax : a₁ ≤ x) (hxb : x ≤ b₁) (hay : a₂ ≤ y) (hyb : y ≤ b₂) :
    x * y ≤ max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂)) := by
  refine le_trans (mul_le_max_mul_of_mem_Icc x hay hyb) (max_le ?_ ?_)
  · refine le_trans (mul_right_le_max_mul_of_mem_Icc hax hxb a₂) (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · refine le_trans (mul_right_le_max_mul_of_mem_Icc hax hxb b₂) (max_le ?_ ?_)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Exact 4-corner bilinear minimum identity**: the minimum of `f x * g y` over `(x, y) ∈ s ×ˢ t`
for nonempty finsets `s, t` and real-valued functions `f, g` of arbitrary signs equals the minimum
of the four corner products `min f * min g`, `min f * max g`, `max f * min g`, `max f * max g`. -/
theorem min_mul_eq_inf_four {α β : Type*} {s : Finset α} {t : Finset β}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → ℝ) (g : β → ℝ) :
    (s ×ˢ t).inf' (hs.product ht) (fun p ↦ f p.1 * g p.2) =
      min (min (s.inf' hs f * t.inf' ht g) (s.inf' hs f * t.sup' ht g))
        (min (s.sup' hs f * t.inf' ht g) (s.sup' hs f * t.sup' ht g)) := by
  apply le_antisymm
  · obtain ⟨xMin, hxMin, hfMin⟩ := Finset.exists_mem_eq_inf' hs f
    obtain ⟨xMax, hxMax, hfMax⟩ := Finset.exists_mem_eq_sup' hs f
    obtain ⟨yMin, hyMin, hgMin⟩ := Finset.exists_mem_eq_inf' ht g
    obtain ⟨yMax, hyMax, hgMax⟩ := Finset.exists_mem_eq_sup' ht g
    rw [hfMin, hfMax, hgMin, hgMax]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact Finset.inf'_le (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMin hyMin)
    · exact Finset.inf'_le (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMin hyMax)
    · exact Finset.inf'_le (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMax hyMin)
    · exact Finset.inf'_le (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMax hyMax)
  · refine Finset.le_inf' (hs.product ht) (fun p : α × β ↦ f p.1 * g p.2) fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact inf_four_le_mul (Finset.inf'_le f hp1) (Finset.le_sup' f hp1)
      (Finset.inf'_le g hp2) (Finset.le_sup' g hp2)

/-- **Exact 4-corner bilinear maximum identity**: the maximum of `f x * g y` over `(x, y) ∈ s ×ˢ t`
for nonempty finsets `s, t` and real-valued functions `f, g` of arbitrary signs equals the maximum
of the four corner products `min f * min g`, `min f * max g`, `max f * min g`, `max f * max g`. -/
theorem max_mul_eq_sup_four {α β : Type*} {s : Finset α} {t : Finset β}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → ℝ) (g : β → ℝ) :
    (s ×ˢ t).sup' (hs.product ht) (fun p ↦ f p.1 * g p.2) =
      max (max (s.inf' hs f * t.inf' ht g) (s.inf' hs f * t.sup' ht g))
        (max (s.sup' hs f * t.inf' ht g) (s.sup' hs f * t.sup' ht g)) := by
  apply le_antisymm
  · refine Finset.sup'_le (hs.product ht) (fun p : α × β ↦ f p.1 * g p.2) fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact mul_le_sup_four (Finset.inf'_le f hp1) (Finset.le_sup' f hp1)
      (Finset.inf'_le g hp2) (Finset.le_sup' g hp2)
  · obtain ⟨xMin, hxMin, hfMin⟩ := Finset.exists_mem_eq_inf' hs f
    obtain ⟨xMax, hxMax, hfMax⟩ := Finset.exists_mem_eq_sup' hs f
    obtain ⟨yMin, hyMin, hgMin⟩ := Finset.exists_mem_eq_inf' ht g
    obtain ⟨yMax, hyMax, hgMax⟩ := Finset.exists_mem_eq_sup' ht g
    rw [hfMin, hfMax, hgMin, hgMax]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact Finset.le_sup' (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMin hyMin)
    · exact Finset.le_sup' (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMin hyMax)
    · exact Finset.le_sup' (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMax hyMin)
    · exact Finset.le_sup' (fun p : α × β ↦ f p.1 * g p.2) (Finset.mk_mem_product hxMax hyMax)

/-- Interval 4-corner bilinear minimum characterization on `Set.Icc a₁ b₁ × Set.Icc a₂ b₂`. -/
theorem isLeast_mul_Icc_inf_four {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    IsLeast {z : ℝ | ∃ x ∈ Set.Icc a₁ b₁, ∃ y ∈ Set.Icc a₂ b₂, z = x * y}
      (min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂))) := by
  refine ⟨?_, ?_⟩
  · have hmem : ∀ u v : ℝ, u ∈ Set.Icc a₁ b₁ → v ∈ Set.Icc a₂ b₂ →
        u * v ∈ {z : ℝ | ∃ x ∈ Set.Icc a₁ b₁, ∃ y ∈ Set.Icc a₂ b₂, z = x * y} :=
      fun u v hu hv ↦ ⟨u, hu, v, hv, rfl⟩
    have ha₁ : a₁ ∈ Set.Icc a₁ b₁ := ⟨le_rfl, h₁⟩
    have hb₁ : b₁ ∈ Set.Icc a₁ b₁ := ⟨h₁, le_rfl⟩
    have ha₂ : a₂ ∈ Set.Icc a₂ b₂ := ⟨le_rfl, h₂⟩
    have hb₂ : b₂ ∈ Set.Icc a₂ b₂ := ⟨h₂, le_rfl⟩
    rcases min_cases (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      rcases min_cases (a₁ * a₂) (a₁ * b₂) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h']; exact hmem a₁ a₂ ha₁ ha₂
      · rw [h']; exact hmem a₁ b₂ ha₁ hb₂
    · rw [h]
      rcases min_cases (b₁ * a₂) (b₁ * b₂) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h']; exact hmem b₁ a₂ hb₁ ha₂
      · rw [h']; exact hmem b₁ b₂ hb₁ hb₂
  · rintro z ⟨x, ⟨hax, hxb⟩, y, ⟨hay, hyb⟩, rfl⟩
    exact inf_four_le_mul hax hxb hay hyb

/-- Interval 4-corner bilinear maximum characterization on `Set.Icc a₁ b₁ × Set.Icc a₂ b₂`. -/
theorem isGreatest_mul_Icc_sup_four {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    IsGreatest {z : ℝ | ∃ x ∈ Set.Icc a₁ b₁, ∃ y ∈ Set.Icc a₂ b₂, z = x * y}
      (max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂))) := by
  refine ⟨?_, ?_⟩
  · have hmem : ∀ u v : ℝ, u ∈ Set.Icc a₁ b₁ → v ∈ Set.Icc a₂ b₂ →
        u * v ∈ {z : ℝ | ∃ x ∈ Set.Icc a₁ b₁, ∃ y ∈ Set.Icc a₂ b₂, z = x * y} :=
      fun u v hu hv ↦ ⟨u, hu, v, hv, rfl⟩
    have ha₁ : a₁ ∈ Set.Icc a₁ b₁ := ⟨le_rfl, h₁⟩
    have hb₁ : b₁ ∈ Set.Icc a₁ b₁ := ⟨h₁, le_rfl⟩
    have ha₂ : a₂ ∈ Set.Icc a₂ b₂ := ⟨le_rfl, h₂⟩
    have hb₂ : b₂ ∈ Set.Icc a₂ b₂ := ⟨h₂, le_rfl⟩
    rcases max_cases (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      rcases max_cases (a₁ * a₂) (a₁ * b₂) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h']; exact hmem a₁ a₂ ha₁ ha₂
      · rw [h']; exact hmem a₁ b₂ ha₁ hb₂
    · rw [h]
      rcases max_cases (b₁ * a₂) (b₁ * b₂) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h']; exact hmem b₁ a₂ hb₁ ha₂
      · rw [h']; exact hmem b₁ b₂ hb₁ hb₂
  · rintro z ⟨x, ⟨hax, hxb⟩, y, ⟨hay, hyb⟩, rfl⟩
    exact mul_le_sup_four hax hxb hay hyb

end FourCornerBilinear

/-! ### 3. Linear-time prefix DP and witness-tracking extremization -/

section PrefixDP

private noncomputable def finMinIdxAux {m : ℕ} (f : Fin m → ℝ) : (k : ℕ) → k < m → Fin m
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
      let best := finMinIdxAux f k (Nat.lt_of_succ_lt hk)
      if f ⟨k + 1, hk⟩ ≤ f best then ⟨k + 1, hk⟩ else best

private lemma finMinIdxAux_le {m : ℕ} (f : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k < m) (j : Fin m), j.1 ≤ k → f (finMinIdxAux f k hk) ≤ f j := by
  intro k; induction k with
  | zero =>
    intro hk j hj
    have hjeq : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hjeq; exact le_rfl
  | succ k ih =>
    intro hk j hj
    dsimp only [finMinIdxAux]
    split_ifs with hcmp
    · rcases Nat.eq_or_lt_of_le hj with hjk | hjk
      · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext hjk
        subst hjeq; exact le_rfl
      · exact hcmp.trans (ih (Nat.lt_of_succ_lt hk) j (Nat.lt_succ_iff.mp hjk))
    · rcases Nat.eq_or_lt_of_le hj with hjk | hjk
      · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext hjk
        subst hjeq; exact le_of_not_ge hcmp
      · exact ih (Nat.lt_of_succ_lt hk) j (Nat.lt_succ_iff.mp hjk)

private noncomputable def finMinIdx {m : ℕ} [h : Nonempty (Fin m)] (f : Fin m → ℝ) : Fin m :=
  finMinIdxAux f (m - 1) (Nat.sub_lt h.some.pos zero_lt_one)

private lemma finMinIdx_le {m : ℕ} [h : Nonempty (Fin m)] (f : Fin m → ℝ) (j : Fin m) :
    f (finMinIdx f) ≤ f j :=
  finMinIdxAux_le f (m - 1) (Nat.sub_lt h.some.pos zero_lt_one) j (Nat.le_sub_one_of_lt j.2)

private lemma apply_finMinIdx_eq_inf' {m : ℕ} [Nonempty (Fin m)] (f : Fin m → ℝ) :
    f (finMinIdx f) = Finset.univ.inf' Finset.univ_nonempty f :=
  le_antisymm
    (Finset.le_inf' Finset.univ_nonempty f fun j _ ↦ finMinIdx_le f j)
    (Finset.inf'_le f (Finset.mem_univ (finMinIdx f)))

private noncomputable def finMaxIdxAux {m : ℕ} (f : Fin m → ℝ) : (k : ℕ) → k < m → Fin m
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
      let best := finMaxIdxAux f k (Nat.lt_of_succ_lt hk)
      if f best ≤ f ⟨k + 1, hk⟩ then ⟨k + 1, hk⟩ else best

private lemma le_finMaxIdxAux {m : ℕ} (f : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k < m) (j : Fin m), j.1 ≤ k → f j ≤ f (finMaxIdxAux f k hk) := by
  intro k; induction k with
  | zero =>
    intro hk j hj
    have hjeq : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hjeq; exact le_rfl
  | succ k ih =>
    intro hk j hj
    dsimp only [finMaxIdxAux]
    split_ifs with hcmp
    · rcases Nat.eq_or_lt_of_le hj with hjk | hjk
      · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext hjk
        subst hjeq; exact le_rfl
      · exact (ih (Nat.lt_of_succ_lt hk) j (Nat.lt_succ_iff.mp hjk)).trans hcmp
    · rcases Nat.eq_or_lt_of_le hj with hjk | hjk
      · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext hjk
        subst hjeq; exact le_of_not_ge hcmp
      · exact ih (Nat.lt_of_succ_lt hk) j (Nat.lt_succ_iff.mp hjk)

private noncomputable def finMaxIdx {m : ℕ} [h : Nonempty (Fin m)] (f : Fin m → ℝ) : Fin m :=
  finMaxIdxAux f (m - 1) (Nat.sub_lt h.some.pos zero_lt_one)

private lemma le_finMaxIdx {m : ℕ} [h : Nonempty (Fin m)] (f : Fin m → ℝ) (j : Fin m) :
    f j ≤ f (finMaxIdx f) :=
  le_finMaxIdxAux f (m - 1) (Nat.sub_lt h.some.pos zero_lt_one) j (Nat.le_sub_one_of_lt j.2)

private lemma apply_finMaxIdx_eq_sup' {m : ℕ} [Nonempty (Fin m)] (f : Fin m → ℝ) :
    f (finMaxIdx f) = Finset.univ.sup' Finset.univ_nonempty f :=
  le_antisymm
    (Finset.le_sup' f (Finset.mem_univ (finMaxIdx f)))
    (Finset.sup'_le Finset.univ_nonempty f fun j _ ↦ le_finMaxIdx f j)

private noncomputable def pickMinPair {α : Type*} (a b : ℝ × α) : ℝ × α :=
  if a.1 ≤ b.1 then a else b

private noncomputable def pickMaxPair {α : Type*} (a b : ℝ × α) : ℝ × α :=
  if b.1 ≤ a.1 then a else b

private lemma pickMinPair_fst {α : Type*} (a b : ℝ × α) :
    (pickMinPair a b).1 = min a.1 b.1 := by
  by_cases h : a.1 ≤ b.1
  · simp [pickMinPair, h]
  · simp [pickMinPair, h, le_of_not_ge h]

private lemma pickMaxPair_fst {α : Type*} (a b : ℝ × α) :
    (pickMaxPair a b).1 = max a.1 b.1 := by
  by_cases h : b.1 ≤ a.1
  · simp [pickMaxPair, h]
  · simp [pickMaxPair, h, le_of_not_ge h]

private lemma pickMinPair_prop {α : Type*} {P : ℝ → α → Prop} {a b : ℝ × α}
    (ha : P a.1 a.2) (hb : P b.1 b.2) : P (pickMinPair a b).1 (pickMinPair a b).2 := by
  dsimp only [pickMinPair]; split_ifs <;> assumption

private lemma pickMaxPair_prop {α : Type*} {P : ℝ → α → Prop} {a b : ℝ × α}
    (ha : P a.1 a.2) (hb : P b.1 b.2) : P (pickMaxPair a b).1 (pickMaxPair a b).2 := by
  dsimp only [pickMaxPair]; split_ifs <;> assumption

private lemma fin_dep_val_eq_dp {α : Type*} {m : α → ℕ} {a b : α} (f : (x : α) → Fin (m x))
    (h : a = b) : (f a : ℕ) = f b := by subst h; rfl

/-- Partial product `∏ j : Fin m, u (Fin.castLE hm j) (I j)` of the first `m ≤ d` mode factors
at prefix multi-index `I : TTPrefixIdx n m hm`. -/
@[expose] def rankOnePrefixProd {d : ℕ} {n : Fin d → ℕ} (u : (k : Fin d) → Fin (n k) → ℝ)
    (m : ℕ) (hm : m ≤ d) (I : TTPrefixIdx n m hm) : ℝ :=
  ∏ j : Fin m, u (Fin.castLE hm j) (I j)

/-- Definitional expansion of `PaperLib.Matrix.rankOnePrefixProd`. -/
theorem rankOnePrefixProd_def {d : ℕ} {n : Fin d → ℕ} (u : (k : Fin d) → Fin (n k) → ℝ)
    (m : ℕ) (hm : m ≤ d) (I : TTPrefixIdx n m hm) :
    rankOnePrefixProd u m hm I = ∏ j : Fin m, u (Fin.castLE hm j) (I j) := rfl

/-- Evaluation of `PaperLib.Matrix.rankOnePrefixProd` at `m = 0` equals `1`. -/
@[simp, grind =] theorem rankOnePrefixProd_zero {d : ℕ} {n : Fin d → ℕ}
    (u : (k : Fin d) → Fin (n k) → ℝ) (h₀ : 0 ≤ d) (I : TTPrefixIdx n 0 h₀) :
    rankOnePrefixProd u 0 h₀ I = 1 := by
  simp [rankOnePrefixProd]

/-- Canonical equivalence identifying full-length prefix multi-indices `TTPrefixIdx n d le_rfl`
with `(k : Fin d) → Fin (n k)`. -/
@[expose] def ttPrefixFullEquiv {d : ℕ} (n : Fin d → ℕ) :
    TTPrefixIdx n d le_rfl ≃ ((k : Fin d) → Fin (n k)) where
  toFun I k := Fin.cast (congrArg n (Fin.ext rfl)) (I k)
  invFun I k := Fin.cast (congrArg n (Fin.ext rfl)) (I k)
  left_inv _ := funext fun _ ↦ Fin.ext rfl
  right_inv _ := funext fun _ ↦ Fin.ext rfl

private lemma apply_eq_of_eq_dep {d : ℕ} {n : Fin d → ℕ}
    (u : (k : Fin d) → Fin (n k) → ℝ) {k₁ k₂ : Fin d} (hk : k₁ = k₂)
    (i₁ : Fin (n k₁)) (i₂ : Fin (n k₂)) (hi : (i₁ : ℕ) = (i₂ : ℕ)) :
    u k₁ i₁ = u k₂ i₂ := by
  subst hk
  congr 1
  exact Fin.ext hi

/-- At full order `m = d`, `PaperLib.Matrix.rankOnePrefixProd u d le_rfl` coincides with
`Matrix.outerProd u` under `PaperLib.Matrix.ttPrefixFullEquiv`. -/
@[simp, grind =] theorem rankOnePrefixProd_full {d : ℕ} {n : Fin d → ℕ}
    (u : (k : Fin d) → Fin (n k) → ℝ) (I : TTPrefixIdx n d le_rfl) :
    rankOnePrefixProd u d le_rfl I = outerProd u (ttPrefixFullEquiv n I) := by
  rw [rankOnePrefixProd_def, outerProd_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact apply_eq_of_eq_dep u (Fin.ext rfl) (I j) (ttPrefixFullEquiv n I j) rfl

/-- Appending a mode-`m` index `i : Fin (n ⟨m, hm⟩)` onto a length-`m` prefix multi-index
`I : TTPrefixIdx n m (Nat.le_of_succ_le hm)` to form a length-`(m + 1)` prefix multi-index. -/
@[expose] def ttPrefixSnoc {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (hm : m + 1 ≤ d)
    (I : TTPrefixIdx n m (Nat.le_of_succ_le hm)) (i : Fin (n ⟨m, hm⟩)) :
    TTPrefixIdx n (m + 1) hm :=
  fun j ↦ if hj : j.1 < m then Fin.cast (congrArg n (Fin.ext rfl)) (I ⟨j.1, hj⟩)
    else Fin.cast (congrArg n (Fin.ext (show m = (Fin.castLE hm j).1 by
      rw [Fin.val_castLE]; have := j.2; omega))) i

/-- Definitional expansion of `PaperLib.Matrix.ttPrefixSnoc`. -/
theorem ttPrefixSnoc_def {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (hm : m + 1 ≤ d)
    (I : TTPrefixIdx n m (Nat.le_of_succ_le hm)) (i : Fin (n ⟨m, hm⟩)) :
    ttPrefixSnoc hm I i = fun j ↦
      if hj : j.1 < m then Fin.cast (congrArg n (Fin.ext rfl)) (I ⟨j.1, hj⟩)
      else Fin.cast (congrArg n (Fin.ext (show m = (Fin.castLE hm j).1 by
        rw [Fin.val_castLE]; have := j.2; omega))) i :=
  rfl

/-- Prefix product step equation on `PaperLib.Matrix.ttPrefixSnoc`:
`rankOnePrefixProd u (m + 1) hm (ttPrefixSnoc hm I i) = rankOnePrefixProd u m _ I * u ⟨m, hm⟩ i`. -/
@[simp, grind =] theorem rankOnePrefixProd_snoc {d : ℕ} {n : Fin d → ℕ}
    (u : (k : Fin d) → Fin (n k) → ℝ) {m : ℕ} (hm : m + 1 ≤ d)
    (I : TTPrefixIdx n m (Nat.le_of_succ_le hm)) (i : Fin (n ⟨m, hm⟩)) :
    rankOnePrefixProd u (m + 1) hm (ttPrefixSnoc hm I i) =
      rankOnePrefixProd u m (Nat.le_of_succ_le hm) I * u ⟨m, hm⟩ i := by
  rw [rankOnePrefixProd_def, Fin.prod_univ_castSucc, rankOnePrefixProd_def]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j.castSucc : Fin (m + 1)).1 < m := j.2
    change u (Fin.castLE hm j.castSucc) (ttPrefixSnoc hm I i j.castSucc) =
      u (Fin.castLE (Nat.le_of_succ_le hm) j) (I j)
    rw [ttPrefixSnoc_def]
    dsimp only
    rw [dite_eq_left hj]
    rfl
  · have hnot : ¬ ((Fin.last m : Fin (m + 1)).1 < m) := lt_irrefl m
    change u (Fin.castLE hm (Fin.last m)) (ttPrefixSnoc hm I i (Fin.last m)) = u ⟨m, hm⟩ i
    rw [ttPrefixSnoc_def]
    dsimp only
    rw [dite_eq_right hnot]
    rfl

private def ttPrefixSplitEquiv {d : ℕ} (n : Fin d → ℕ) {m : ℕ} (hm : m + 1 ≤ d) :
    TTPrefixIdx n (m + 1) hm ≃ TTPrefixIdx n m (Nat.le_of_succ_le hm) × Fin (n ⟨m, hm⟩) where
  toFun I := (fun j ↦ Fin.cast (congrArg n (Fin.ext rfl)) (I j.castSucc),
    Fin.cast (congrArg n (Fin.ext rfl)) (I (Fin.last m)))
  invFun p := ttPrefixSnoc hm p.1 p.2
  left_inv I := funext fun j ↦ by
    by_cases hj : j.1 < m
    · simp only [ttPrefixSnoc, hj, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
      exact fin_dep_val_eq_dp I (Fin.ext rfl)
    · simp only [ttPrefixSnoc, hj, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
      exact fin_dep_val_eq_dp I (Fin.ext (by have := j.2; dsimp; omega))
  right_inv p := Prod.ext
    (funext fun j ↦ by apply Fin.ext; simp [ttPrefixSnoc, j.2])
    (by apply Fin.ext; simp [ttPrefixSnoc])

/-- Linear-time 4-corner bilinear dynamic programming computing `(min, max)` of the prefix product
`∏ j < m, u j (I j)` over all prefix multi-indices `I : TTPrefixIdx n m hm` (`m ≤ d`). -/
@[expose] noncomputable def rankOnePrefixExtrema {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ) :
    (m : ℕ) → m ≤ d → ℝ × ℝ
  | 0, _ => (1, 1)
  | m + 1, hm =>
      let prev := rankOnePrefixExtrema u m (Nat.le_of_succ_le hm)
      let lo := Finset.univ.inf' Finset.univ_nonempty (u ⟨m, hm⟩)
      let hi := Finset.univ.sup' Finset.univ_nonempty (u ⟨m, hm⟩)
      (min (min (prev.1 * lo) (prev.1 * hi)) (min (prev.2 * lo) (prev.2 * hi)),
       max (max (prev.1 * lo) (prev.1 * hi)) (max (prev.2 * lo) (prev.2 * hi)))

/-- Definitional expansion of `PaperLib.Matrix.rankOnePrefixExtrema`. -/
theorem rankOnePrefixExtrema_def {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) (m : ℕ) (hm : m ≤ d) :
    rankOnePrefixExtrema u m hm = match m, hm with
      | 0, _ => (1, 1)
      | m + 1, hm =>
          let prev := rankOnePrefixExtrema u m (Nat.le_of_succ_le hm)
          let lo := Finset.univ.inf' Finset.univ_nonempty (u ⟨m, hm⟩)
          let hi := Finset.univ.sup' Finset.univ_nonempty (u ⟨m, hm⟩)
          (min (min (prev.1 * lo) (prev.1 * hi)) (min (prev.2 * lo) (prev.2 * hi)),
           max (max (prev.1 * lo) (prev.1 * hi)) (max (prev.2 * lo) (prev.2 * hi))) := by
  cases m <;> rfl

/-- Base case `m = 0` of `PaperLib.Matrix.rankOnePrefixExtrema`. -/
@[simp, grind =] theorem rankOnePrefixExtrema_zero {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ) (h₀ : 0 ≤ d) :
    rankOnePrefixExtrema u 0 h₀ = (1, 1) := rfl

/-- Step equation `m + 1` of `PaperLib.Matrix.rankOnePrefixExtrema`. -/
@[simp, grind =] theorem rankOnePrefixExtrema_succ {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ)
    (m : ℕ) (hm : m + 1 ≤ d) :
    rankOnePrefixExtrema u (m + 1) hm =
      let prev := rankOnePrefixExtrema u m (Nat.le_of_succ_le hm)
      let lo := Finset.univ.inf' Finset.univ_nonempty (u ⟨m, hm⟩)
      let hi := Finset.univ.sup' Finset.univ_nonempty (u ⟨m, hm⟩)
      (min (min (prev.1 * lo) (prev.1 * hi)) (min (prev.2 * lo) (prev.2 * hi)),
       max (max (prev.1 * lo) (prev.1 * hi)) (max (prev.2 * lo) (prev.2 * hi))) := rfl

private lemma rankOnePrefixExtrema_eq_inf'_sup' {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ d),
      (rankOnePrefixExtrema u m hm).1 =
        Finset.univ.inf' Finset.univ_nonempty (rankOnePrefixProd u m hm) ∧
      (rankOnePrefixExtrema u m hm).2 =
        Finset.univ.sup' Finset.univ_nonempty (rankOnePrefixProd u m hm) := by
  intro m; induction m with
  | zero =>
    intro h₀
    have hconst : rankOnePrefixProd u 0 h₀ = fun _ ↦ 1 :=
      funext fun I ↦ rankOnePrefixProd_zero u h₀ I
    rw [hconst, rankOnePrefixExtrema_zero]
    exact ⟨(Finset.inf'_const Finset.univ_nonempty (1 : ℝ)).symm,
      (Finset.sup'_const Finset.univ_nonempty (1 : ℝ)).symm⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihMin, ihMax⟩ := ih (Nat.le_of_succ_le hm)
    rw [rankOnePrefixExtrema_succ]
    dsimp only
    rw [ihMin, ihMax, ← min_mul_eq_inf_four Finset.univ_nonempty Finset.univ_nonempty,
      ← max_mul_eq_sup_four Finset.univ_nonempty Finset.univ_nonempty]
    let e := ttPrefixSplitEquiv n hm
    have hprod : (Finset.univ : Finset (TTPrefixIdx n m (Nat.le_of_succ_le hm))) ×ˢ
        (Finset.univ : Finset (Fin (n ⟨m, hm⟩))) = Finset.univ := Finset.univ_product_univ
    have hinf : (Finset.univ : Finset (TTPrefixIdx n (m + 1) hm)).inf' Finset.univ_nonempty
        (rankOnePrefixProd u (m + 1) hm) =
        ((Finset.univ : Finset (TTPrefixIdx n m (Nat.le_of_succ_le hm))) ×ˢ
          (Finset.univ : Finset (Fin (n ⟨m, hm⟩)))).inf'
          (Finset.univ_nonempty.product Finset.univ_nonempty)
          (fun p ↦ rankOnePrefixProd u m (Nat.le_of_succ_le hm) p.1 * u ⟨m, hm⟩ p.2) := by
      apply le_antisymm
      · refine Finset.le_inf' (Finset.univ_nonempty.product Finset.univ_nonempty) _ fun p _ ↦ ?_
        rw [← rankOnePrefixProd_snoc u hm p.1 p.2]
        exact Finset.inf'_le (rankOnePrefixProd u (m + 1) hm) (Finset.mem_univ _)
      · refine Finset.le_inf' Finset.univ_nonempty _ fun I _ ↦ ?_
        have hI : I = ttPrefixSnoc hm (e I).1 (e I).2 :=
          ((ttPrefixSplitEquiv n hm).left_inv I).symm
        rw [hI, rankOnePrefixProd_snoc]
        exact Finset.inf'_le (fun p ↦ rankOnePrefixProd u m (Nat.le_of_succ_le hm) p.1 *
          u ⟨m, hm⟩ p.2) (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _))
    have hsup : (Finset.univ : Finset (TTPrefixIdx n (m + 1) hm)).sup' Finset.univ_nonempty
        (rankOnePrefixProd u (m + 1) hm) =
        ((Finset.univ : Finset (TTPrefixIdx n m (Nat.le_of_succ_le hm))) ×ˢ
          (Finset.univ : Finset (Fin (n ⟨m, hm⟩)))).sup'
          (Finset.univ_nonempty.product Finset.univ_nonempty)
          (fun p ↦ rankOnePrefixProd u m (Nat.le_of_succ_le hm) p.1 * u ⟨m, hm⟩ p.2) := by
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun I _ ↦ ?_
        have hI : I = ttPrefixSnoc hm (e I).1 (e I).2 :=
          ((ttPrefixSplitEquiv n hm).left_inv I).symm
        rw [hI, rankOnePrefixProd_snoc]
        exact Finset.le_sup' (fun p ↦ rankOnePrefixProd u m (Nat.le_of_succ_le hm) p.1 *
          u ⟨m, hm⟩ p.2) (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _))
      · refine Finset.sup'_le (Finset.univ_nonempty.product Finset.univ_nonempty) _ fun p _ ↦ ?_
        rw [← rankOnePrefixProd_snoc u hm p.1 p.2]
        exact Finset.le_sup' (rankOnePrefixProd u (m + 1) hm) (Finset.mem_univ _)
    exact ⟨hinf.symm, hsup.symm⟩

/-- **Optimality of `PaperLib.Matrix.rankOnePrefixExtrema`**: for every prefix `m ≤ d`, the pair
`(minVal, maxVal) = rankOnePrefixExtrema u m hm` gives the exact global minimum (`IsLeast`) and
maximum (`IsGreatest`) of `rankOnePrefixProd u m hm` over `TTPrefixIdx n m hm`. -/
theorem rankOnePrefixExtrema_spec {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) (m : ℕ) (hm : m ≤ d) :
    IsLeast (Set.range (rankOnePrefixProd u m hm)) (rankOnePrefixExtrema u m hm).1 ∧
    IsGreatest (Set.range (rankOnePrefixProd u m hm)) (rankOnePrefixExtrema u m hm).2 := by
  obtain ⟨hmin, hmax⟩ := rankOnePrefixExtrema_eq_inf'_sup' u m hm
  rw [hmin, hmax]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨I, -, hI⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (rankOnePrefixProd u m hm)
    exact ⟨I, hI.symm⟩
  · rintro _ ⟨I, rfl⟩
    exact Finset.inf'_le (rankOnePrefixProd u m hm) (Finset.mem_univ I)
  · obtain ⟨I, -, hI⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rankOnePrefixProd u m hm)
    exact ⟨I, hI.symm⟩
  · rintro _ ⟨I, rfl⟩
    exact Finset.le_sup' (rankOnePrefixProd u m hm) (Finset.mem_univ I)

/-- Witness-tracking linear-time 4-corner dynamic programming returning
`((minVal, minWitness), (maxVal, maxWitness))` for prefix `m ≤ d` of a mixed-sign rank-one
tensor `outerProd u`. -/
noncomputable def rankOneExtremaWithWitness {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) :
    (m : ℕ) → (hm : m ≤ d) → (ℝ × TTPrefixIdx n m hm) × (ℝ × TTPrefixIdx n m hm)
  | 0, _ => ((1, fun j ↦ Fin.elim0 j), (1, fun j ↦ Fin.elim0 j))
  | m + 1, hm =>
      let prev := rankOneExtremaWithWitness u m (Nat.le_of_succ_le hm)
      let iLo := finMinIdx (u ⟨m, hm⟩)
      let iHi := finMaxIdx (u ⟨m, hm⟩)
      let lo := u ⟨m, hm⟩ iLo
      let hi := u ⟨m, hm⟩ iHi
      let c₁ := (prev.1.1 * lo, ttPrefixSnoc hm prev.1.2 iLo)
      let c₂ := (prev.1.1 * hi, ttPrefixSnoc hm prev.1.2 iHi)
      let c₃ := (prev.2.1 * lo, ttPrefixSnoc hm prev.2.2 iLo)
      let c₄ := (prev.2.1 * hi, ttPrefixSnoc hm prev.2.2 iHi)
      (pickMinPair (pickMinPair c₁ c₂) (pickMinPair c₃ c₄),
       pickMaxPair (pickMaxPair c₁ c₂) (pickMaxPair c₃ c₄))

private lemma rankOneExtremaWithWitness_def {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) (m : ℕ) (hm : m ≤ d) :
    rankOneExtremaWithWitness u m hm = match m, hm with
      | 0, _ => ((1, fun j ↦ Fin.elim0 j), (1, fun j ↦ Fin.elim0 j))
      | m + 1, hm =>
          let prev := rankOneExtremaWithWitness u m (Nat.le_of_succ_le hm)
          let iLo := finMinIdx (u ⟨m, hm⟩)
          let iHi := finMaxIdx (u ⟨m, hm⟩)
          let lo := u ⟨m, hm⟩ iLo
          let hi := u ⟨m, hm⟩ iHi
          let c₁ := (prev.1.1 * lo, ttPrefixSnoc hm prev.1.2 iLo)
          let c₂ := (prev.1.1 * hi, ttPrefixSnoc hm prev.1.2 iHi)
          let c₃ := (prev.2.1 * lo, ttPrefixSnoc hm prev.2.2 iLo)
          let c₄ := (prev.2.1 * hi, ttPrefixSnoc hm prev.2.2 iHi)
          (pickMinPair (pickMinPair c₁ c₂) (pickMinPair c₃ c₄),
           pickMaxPair (pickMaxPair c₁ c₂) (pickMaxPair c₃ c₄)) := by
  cases m <;> rfl

/-- Base case `m = 0` of `PaperLib.Matrix.rankOneExtremaWithWitness`. -/
@[simp, grind =] theorem rankOneExtremaWithWitness_zero {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ) (h₀ : 0 ≤ d) :
    rankOneExtremaWithWitness u 0 h₀ =
      ((1, fun j ↦ Fin.elim0 j), (1, fun j ↦ Fin.elim0 j)) := by
  rw [rankOneExtremaWithWitness_def]

private lemma rankOneExtremaWithWitness_succ {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ)
    (m : ℕ) (hm : m + 1 ≤ d) :
    rankOneExtremaWithWitness u (m + 1) hm =
      let prev := rankOneExtremaWithWitness u m (Nat.le_of_succ_le hm)
      let iLo := finMinIdx (u ⟨m, hm⟩)
      let iHi := finMaxIdx (u ⟨m, hm⟩)
      let lo := u ⟨m, hm⟩ iLo
      let hi := u ⟨m, hm⟩ iHi
      let c₁ := (prev.1.1 * lo, ttPrefixSnoc hm prev.1.2 iLo)
      let c₂ := (prev.1.1 * hi, ttPrefixSnoc hm prev.1.2 iHi)
      let c₃ := (prev.2.1 * lo, ttPrefixSnoc hm prev.2.2 iLo)
      let c₄ := (prev.2.1 * hi, ttPrefixSnoc hm prev.2.2 iHi)
      (pickMinPair (pickMinPair c₁ c₂) (pickMinPair c₃ c₄),
       pickMaxPair (pickMaxPair c₁ c₂) (pickMaxPair c₃ c₄)) := by
  rw [rankOneExtremaWithWitness_def]

private lemma rankOneExtremaWithWitness_aux {d : ℕ} {n : Fin d → ℕ}
    [∀ k, Nonempty (Fin (n k))] (u : (k : Fin d) → Fin (n k) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ d),
      (rankOneExtremaWithWitness u m hm).1.1 = (rankOnePrefixExtrema u m hm).1 ∧
      (rankOneExtremaWithWitness u m hm).2.1 = (rankOnePrefixExtrema u m hm).2 ∧
      rankOnePrefixProd u m hm (rankOneExtremaWithWitness u m hm).1.2 =
        (rankOneExtremaWithWitness u m hm).1.1 ∧
      rankOnePrefixProd u m hm (rankOneExtremaWithWitness u m hm).2.2 =
        (rankOneExtremaWithWitness u m hm).2.1 := by
  intro m; induction m with
  | zero =>
    intro h₀
    simp [rankOneExtremaWithWitness_zero, rankOnePrefixExtrema_zero]
  | succ m ih =>
    intro hm
    obtain ⟨ihMinVal, ihMaxVal, ihMinWit, ihMaxWit⟩ := ih (Nat.le_of_succ_le hm)
    rw [rankOneExtremaWithWitness_succ, rankOnePrefixExtrema_succ]
    dsimp only
    let prev := rankOneExtremaWithWitness u m (Nat.le_of_succ_le hm)
    let iLo := finMinIdx (u ⟨m, hm⟩)
    let iHi := finMaxIdx (u ⟨m, hm⟩)
    let lo := u ⟨m, hm⟩ iLo
    let hi := u ⟨m, hm⟩ iHi
    have hlo : lo = Finset.univ.inf' Finset.univ_nonempty (u ⟨m, hm⟩) :=
      apply_finMinIdx_eq_inf' (u ⟨m, hm⟩)
    have hhi : hi = Finset.univ.sup' Finset.univ_nonempty (u ⟨m, hm⟩) :=
      apply_finMaxIdx_eq_sup' (u ⟨m, hm⟩)
    have hc₁ : rankOnePrefixProd u (m + 1) hm (ttPrefixSnoc hm prev.1.2 iLo) = prev.1.1 * lo := by
      rw [rankOnePrefixProd_snoc, ihMinWit]
    have hc₂ : rankOnePrefixProd u (m + 1) hm (ttPrefixSnoc hm prev.1.2 iHi) = prev.1.1 * hi := by
      rw [rankOnePrefixProd_snoc, ihMinWit]
    have hc₃ : rankOnePrefixProd u (m + 1) hm (ttPrefixSnoc hm prev.2.2 iLo) = prev.2.1 * lo := by
      rw [rankOnePrefixProd_snoc, ihMaxWit]
    have hc₄ : rankOnePrefixProd u (m + 1) hm (ttPrefixSnoc hm prev.2.2 iHi) = prev.2.1 * hi := by
      rw [rankOnePrefixProd_snoc, ihMaxWit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pickMinPair_fst]
      rw [ihMinVal, ihMaxVal, apply_finMinIdx_eq_inf' (u ⟨m, hm⟩),
        apply_finMaxIdx_eq_sup' (u ⟨m, hm⟩)]
    · simp only [pickMaxPair_fst]
      rw [ihMinVal, ihMaxVal, apply_finMinIdx_eq_inf' (u ⟨m, hm⟩),
        apply_finMaxIdx_eq_sup' (u ⟨m, hm⟩)]
    · exact pickMinPair_prop (P := fun val wit ↦ rankOnePrefixProd u (m + 1) hm wit = val)
        (pickMinPair_prop (P := fun val wit ↦ rankOnePrefixProd u (m + 1) hm wit = val) hc₁ hc₂)
        (pickMinPair_prop (P := fun val wit ↦ rankOnePrefixProd u (m + 1) hm wit = val) hc₃ hc₄)
    · exact pickMaxPair_prop (P := fun val wit ↦ rankOnePrefixProd u (m + 1) hm wit = val)
        (pickMaxPair_prop (P := fun val wit ↦ rankOnePrefixProd u (m + 1) hm wit = val) hc₁ hc₂)
        (pickMaxPair_prop (P := fun val wit ↦ rankOnePrefixProd u (m + 1) hm wit = val) hc₃ hc₄)

/-- **Optimality and witness correctness of `PaperLib.Matrix.rankOneExtremaWithWitness`**: for
every prefix `m ≤ d`, `rankOneExtremaWithWitness u m hm` matches `rankOnePrefixExtrema u m hm`,
achieves both extremal values at its returned multi-indices, and yields global `IsLeast` and
`IsGreatest` extrema of `rankOnePrefixProd u m hm`. -/
theorem rankOneExtremaWithWitness_spec {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) (m : ℕ) (hm : m ≤ d) :
    (rankOneExtremaWithWitness u m hm).1.1 = (rankOnePrefixExtrema u m hm).1 ∧
    (rankOneExtremaWithWitness u m hm).2.1 = (rankOnePrefixExtrema u m hm).2 ∧
    rankOnePrefixProd u m hm (rankOneExtremaWithWitness u m hm).1.2 =
      (rankOneExtremaWithWitness u m hm).1.1 ∧
    rankOnePrefixProd u m hm (rankOneExtremaWithWitness u m hm).2.2 =
      (rankOneExtremaWithWitness u m hm).2.1 ∧
    IsLeast (Set.range (rankOnePrefixProd u m hm)) (rankOneExtremaWithWitness u m hm).1.1 ∧
    IsGreatest (Set.range (rankOnePrefixProd u m hm)) (rankOneExtremaWithWitness u m hm).2.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := rankOneExtremaWithWitness_aux u m hm
  obtain ⟨hleast, hgreat⟩ := rankOnePrefixExtrema_spec u m hm
  rw [← h1] at hleast
  rw [← h2] at hgreat
  exact ⟨h1, h2, h3, h4, hleast, hgreat⟩

/-- Full-order (`m = d`) witness extremality for `outerProd u`. -/
theorem rankOneExtremaWithWitness_full_spec {d : ℕ} {n : Fin d → ℕ} [∀ k, Nonempty (Fin (n k))]
    (u : (k : Fin d) → Fin (n k) → ℝ) :
    outerProd u (ttPrefixFullEquiv n (rankOneExtremaWithWitness u d le_rfl).1.2) =
      (rankOneExtremaWithWitness u d le_rfl).1.1 ∧
    outerProd u (ttPrefixFullEquiv n (rankOneExtremaWithWitness u d le_rfl).2.2) =
      (rankOneExtremaWithWitness u d le_rfl).2.1 ∧
    IsLeast (Set.range (outerProd u)) (rankOneExtremaWithWitness u d le_rfl).1.1 ∧
    IsGreatest (Set.range (outerProd u)) (rankOneExtremaWithWitness u d le_rfl).2.1 := by
  obtain ⟨-, -, h3, h4, hleast, hgreat⟩ := rankOneExtremaWithWitness_spec u d le_rfl
  have hrange : Set.range (rankOnePrefixProd u d le_rfl) = Set.range (outerProd u) := by
    ext x
    simp only [Set.mem_range, rankOnePrefixProd_full]
    exact (ttPrefixFullEquiv n).exists_congr_left
  rw [hrange] at hleast hgreat
  exact ⟨(rankOnePrefixProd_full u _).symm.trans h3,
    (rankOnePrefixProd_full u _).symm.trans h4, hleast, hgreat⟩

end PrefixDP

/-! ### 4. Concrete 3-mode mixed-sign and zero witness (`![3, 2, 2]`) -/

section MixedSignWitness

/-- Factor vectors `u₀ = [-1, 0, 3]`, `u₁ = [-2, 1]`, `u₂ = [-3, 2]` on `![3, 2, 2]` combining
negative, zero, and positive entries so naive mode-wise bounds `(-6, 6)` fail while the 4-corner DP
finds exact global extrema `(-12, 18)`. -/
@[expose] def mixedSignFactors3Witness : (k : Fin 3) → Fin (![3, 2, 2] k) → ℝ
  | ⟨0, _⟩ => ![-1, 0, 3]
  | ⟨1, _⟩ => ![-2, 1]
  | ⟨2, _⟩ => ![-3, 2]

/-- Concrete `3 × 2 × 2` real rank-one tensor `outerProd mixedSignFactors3Witness`. -/
@[expose] def mixedSignTensor3Witness : ((k : Fin 3) → Fin (![3, 2, 2] k)) → ℝ :=
  outerProd mixedSignFactors3Witness

/-- Definitional expansion of `PaperLib.Matrix.mixedSignTensor3Witness`. -/
theorem mixedSignTensor3Witness_def :
    mixedSignTensor3Witness = outerProd mixedSignFactors3Witness := rfl

/-- Coordinate evaluation of `PaperLib.Matrix.mixedSignTensor3Witness`. -/
@[simp, grind =] theorem mixedSignTensor3Witness_apply
    (I : (k : Fin 3) → Fin (![3, 2, 2] k)) :
    mixedSignTensor3Witness I =
      mixedSignFactors3Witness 0 (I 0) * mixedSignFactors3Witness 1 (I 1) *
        mixedSignFactors3Witness 2 (I 2) := by
  simp [mixedSignTensor3Witness, outerProd_apply, Fin.prod_univ_three]

/-- Exact global minimum `-12` of `PaperLib.Matrix.mixedSignTensor3Witness` over `![3, 2, 2]`,
achieved at multi-index `(2, 0, 1)` (`3 * (-2) * 2 = -12`). -/
theorem isLeast_mixedSignTensor3Witness :
    IsLeast (Set.range mixedSignTensor3Witness) (-12) := by
  let Imin : (k : Fin 3) → Fin (![3, 2, 2] k)
    | ⟨0, _⟩ => ⟨2, Nat.lt_succ_self 2⟩
    | ⟨1, _⟩ => ⟨0, Nat.zero_lt_two⟩
    | ⟨2, _⟩ => ⟨1, Nat.one_lt_two⟩
  refine ⟨⟨Imin, ?_⟩, ?_⟩
  · simp [mixedSignTensor3Witness_apply, mixedSignFactors3Witness, Imin]
    norm_num
  · rintro _ ⟨I, rfl⟩
    rw [mixedSignTensor3Witness_apply]
    have hlt0 : (I 0 : ℕ) < 3 := (I 0).2
    have hlt1 : (I 1 : ℕ) < 2 := (I 1).2
    have hlt2 : (I 2 : ℕ) < 2 := (I 2).2
    have h0 : (I 0 : ℕ) = 0 ∨ (I 0 : ℕ) = 1 ∨ (I 0 : ℕ) = 2 := by omega
    have h1 : (I 1 : ℕ) = 0 ∨ (I 1 : ℕ) = 1 := by omega
    have h2 : (I 2 : ℕ) = 0 ∨ (I 2 : ℕ) = 1 := by omega
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals
      rw [show I 0 = ⟨_, by omega⟩ from Fin.ext h0,
          show I 1 = ⟨_, by omega⟩ from Fin.ext h1,
          show I 2 = ⟨_, by omega⟩ from Fin.ext h2]
      simp [mixedSignFactors3Witness]
    all_goals norm_num

/-- Exact global maximum `18` of `PaperLib.Matrix.mixedSignTensor3Witness` over `![3, 2, 2]`,
achieved at multi-index `(2, 0, 0)` (`3 * (-2) * (-3) = 18`). -/
theorem isGreatest_mixedSignTensor3Witness :
    IsGreatest (Set.range mixedSignTensor3Witness) 18 := by
  let Imax : (k : Fin 3) → Fin (![3, 2, 2] k)
    | ⟨0, _⟩ => ⟨2, Nat.lt_succ_self 2⟩
    | ⟨1, _⟩ => ⟨0, Nat.zero_lt_two⟩
    | ⟨2, _⟩ => ⟨0, Nat.zero_lt_two⟩
  refine ⟨⟨Imax, ?_⟩, ?_⟩
  · simp [mixedSignTensor3Witness_apply, mixedSignFactors3Witness, Imax]
    norm_num
  · rintro _ ⟨I, rfl⟩
    rw [mixedSignTensor3Witness_apply]
    have hlt0 : (I 0 : ℕ) < 3 := (I 0).2
    have hlt1 : (I 1 : ℕ) < 2 := (I 1).2
    have hlt2 : (I 2 : ℕ) < 2 := (I 2).2
    have h0 : (I 0 : ℕ) = 0 ∨ (I 0 : ℕ) = 1 ∨ (I 0 : ℕ) = 2 := by omega
    have h1 : (I 1 : ℕ) = 0 ∨ (I 1 : ℕ) = 1 := by omega
    have h2 : (I 2 : ℕ) = 0 ∨ (I 2 : ℕ) = 1 := by omega
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals
      rw [show I 0 = ⟨_, by omega⟩ from Fin.ext h0,
          show I 1 = ⟨_, by omega⟩ from Fin.ext h1,
          show I 2 = ⟨_, by omega⟩ from Fin.ext h2]
      simp [mixedSignFactors3Witness]
    all_goals norm_num

/-- `PaperLib.Matrix.rankOnePrefixExtrema` on `PaperLib.Matrix.mixedSignFactors3Witness` returns
`(-12, 18)`. -/
theorem rankOnePrefixExtrema_mixedSignFactors3Witness :
    let _ : ∀ k : Fin 3, Nonempty (Fin (![3, 2, 2] k)) := fun k ↦
      ⟨⟨0, by fin_cases k <;> decide⟩⟩
    rankOnePrefixExtrema mixedSignFactors3Witness 3 le_rfl = (-12, 18) := by
  let _ : ∀ k : Fin 3, Nonempty (Fin (![3, 2, 2] k)) := fun k ↦
    ⟨⟨0, by fin_cases k <;> decide⟩⟩
  obtain ⟨hleast, hgreat⟩ := rankOnePrefixExtrema_spec mixedSignFactors3Witness 3 le_rfl
  have hrange : Set.range (rankOnePrefixProd mixedSignFactors3Witness 3 le_rfl) =
      Set.range mixedSignTensor3Witness := by
    ext x
    simp only [Set.mem_range, rankOnePrefixProd_full, mixedSignTensor3Witness_def]
    exact (ttPrefixFullEquiv ![3, 2, 2]).exists_congr_left
  rw [hrange] at hleast hgreat
  have hmin : (rankOnePrefixExtrema mixedSignFactors3Witness 3 le_rfl).1 = -12 :=
    hleast.unique isLeast_mixedSignTensor3Witness
  have hmax : (rankOnePrefixExtrema mixedSignFactors3Witness 3 le_rfl).2 = 18 :=
    hgreat.unique isGreatest_mixedSignTensor3Witness
  exact Prod.ext hmin hmax

end MixedSignWitness

end PaperLib.Matrix
