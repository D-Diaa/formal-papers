/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.IntrinsicMetric

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Countable.Defs

/-!
# Finite Metric Balls, Cut-Off Sequences, and $\chi$-Completeness on Weighted Graphs

This module develops finite metric balls, finitely supported cut-off sequences, and
$\chi$-completeness on locally summable weighted graphs $(X, b)$ equipped with a vertex measure
$m : X \to \mathbb{R}$, following Lenz, Schmidt, and Wirth:

1. **Finite metric balls and unit truncation** (`WeightedGraph.HasFiniteBalls`,
   `WeightedGraph.hasFiniteBalls_iff_exists_basepoint`, `WeightedGraph.unitTrunc`,
   `WeightedGraph.unitTruncFinsupp`).
2. **Cut-off sequences and $\chi$-completeness** (`WeightedGraph.IsCutoffSeq`,
   `WeightedGraph.IsChiComplete`, `WeightedGraph.IsCutoffSeq.unitTrunc`).
3. **Symmetry-preserving Lenz–Schmidt–Wirth theorem**
   (`WeightedGraph.exists_isIntrinsic_hasFiniteBalls_of_isCutoffSeq_invariant`,
   `WeightedGraph.exists_isCutoffSeq_of_isIntrinsic_hasFiniteBalls_invariant`,
   `WeightedGraph.isChiComplete_iff_exists_isIntrinsic_hasFiniteBalls`,
   `WeightedGraph.exists_isIntrinsicMetric_hasFiniteBalls_iff_exists_isIntrinsic_hasFiniteBalls`).
4. **Concrete half-line witnesses on $\mathbb{N}$**
   (`WeightedGraph.isChiComplete_simpleGraphWeight_natRayGraph`,
   `WeightedGraph.fastRayWeight`, `WeightedGraph.not_isChiComplete_fastRayWeight`).

## Main declarations

- `WeightedGraph.HasFiniteBalls`, `WeightedGraph.HasFiniteBalls.of_finite`,
  `WeightedGraph.HasFiniteBalls.mono`, `WeightedGraph.hasFiniteBalls_iff_exists_basepoint`.
- `WeightedGraph.unitTrunc`, `WeightedGraph.unitTruncFinsupp`, `WeightedGraph.IsCutoffSeq`,
  `WeightedGraph.IsChiComplete`, `WeightedGraph.IsCutoffSeq.unitTrunc`.
- `WeightedGraph.exists_isIntrinsic_hasFiniteBalls_of_isCutoffSeq_invariant`,
  `WeightedGraph.exists_isCutoffSeq_of_isIntrinsic_hasFiniteBalls_invariant`,
  `WeightedGraph.isChiComplete_iff_exists_isIntrinsic_hasFiniteBalls`,
  `WeightedGraph.exists_isIntrinsicMetric_hasFiniteBalls_iff_exists_isIntrinsic_hasFiniteBalls`.
- `WeightedGraph.isChiComplete_simpleGraphWeight_natRayGraph`, `WeightedGraph.fastRayWeight`,
  `WeightedGraph.isGraphWeight_fastRayWeight`, `WeightedGraph.isLocallyFiniteWeight_fastRayWeight`,
  `WeightedGraph.not_isChiComplete_fastRayWeight`.

## References

- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
- D. Lenz, M. Schmidt, and M. Wirth, *Uniqueness of form extensions and domination of semigroups on
  graphs*, J. Funct. Anal. 280 (2021), 108848.
-/

@[expose] public section

namespace WeightedGraph

/-! ### Finite Metric Balls, Cut-Off Sequences, and Lenz–Schmidt–Wirth -/

section ChiCompleteness

variable {X : Type*}

/-- A pseudometric $\sigma : X \to X \to \mathbb{R}$ has finite balls if every closed ball
$\{y \in X \mid \sigma(x, y) \le R\}$ is finite. -/
def HasFiniteBalls (σ : X → X → ℝ) : Prop :=
  ∀ (x : X) (R : ℝ), {y : X | σ x y ≤ R}.Finite

lemma hasFiniteBalls_def (σ : X → X → ℝ) :
    HasFiniteBalls σ = ∀ (x : X) (R : ℝ), {y : X | σ x y ≤ R}.Finite := rfl

@[simp, grind =]
lemma hasFiniteBalls_iff (σ : X → X → ℝ) :
    HasFiniteBalls σ ↔ ∀ (x : X) (R : ℝ), {y : X | σ x y ≤ R}.Finite := Iff.rfl

/-- Every function on a finite vertex type has finite balls. -/
theorem HasFiniteBalls.of_finite [Finite X] (σ : X → X → ℝ) : HasFiniteBalls σ :=
  fun _ _ ↦ Set.toFinite _

/-- If $\rho \le \sigma$ pointwise and $\rho$ has finite balls, then $\sigma$ has finite balls. -/
theorem HasFiniteBalls.mono {ρ σ : X → X → ℝ} (hρ : HasFiniteBalls ρ)
    (hle : ∀ x y, ρ x y ≤ σ x y) : HasFiniteBalls σ :=
  fun x R ↦ (hρ x R).subset fun y hy ↦ (hle x y).trans hy

/-- On a nonempty vertex set, a graph pseudometric has finite balls if and only if all closed balls
centered at a single basepoint $x_0 \in X$ are finite. -/
theorem hasFiniteBalls_iff_exists_basepoint [Nonempty X] {σ : X → X → ℝ}
    (hσ : IsGraphPseudoMetric σ) :
    HasFiniteBalls σ ↔ ∃ x₀ : X, ∀ R : ℝ, {y : X | σ x₀ y ≤ R}.Finite := by
  refine ⟨fun h ↦ let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, h x₀⟩, ?_⟩
  rintro ⟨x₀, hfin⟩ x R
  refine (hfin (σ x₀ x + R)).subset fun y hy ↦ ?_
  exact (hσ.triangle x₀ x y).trans (add_le_add le_rfl hy)

/-- Unit interval truncation $T(t) = \max(\min(t, 1), 0)$. -/
def unitTrunc (t : ℝ) : ℝ := max (min t 1) 0

lemma unitTrunc_def (t : ℝ) : unitTrunc t = max (min t 1) 0 := rfl

@[simp, grind =]
lemma unitTrunc_zero : unitTrunc 0 = 0 := by simp [unitTrunc_def]

@[simp, grind =]
lemma unitTrunc_one : unitTrunc 1 = 1 := by simp [unitTrunc_def]

lemma unitTrunc_nonneg (t : ℝ) : 0 ≤ unitTrunc t := le_max_right _ _

lemma unitTrunc_le_one (t : ℝ) : unitTrunc t ≤ 1 :=
  max_le (min_le_right t 1) zero_le_one

lemma unitTrunc_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitTrunc t = 0 :=
  max_eq_right ((min_le_left t 1).trans ht)

lemma unitTrunc_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitTrunc t = 1 := by
  rw [unitTrunc_def, min_eq_right ht, max_eq_left zero_le_one]

lemma abs_unitTrunc_sub_le (s t : ℝ) : |unitTrunc s - unitTrunc t| ≤ |s - t| := by
  rw [unitTrunc_def, unitTrunc_def, abs_le]
  have h1 : ∀ a b : ℝ, max (min a 1) 0 - max (min b 1) 0 ≤ |a - b| := fun a b ↦ by
    have hle : a - b ≤ |a - b| := le_abs_self (a - b)
    simp only [max_le_iff, sub_le_iff_le_add]
    refine ⟨?_, ?_⟩
    · by_cases hb1 : b ≤ 1
      · by_cases hb0 : 0 ≤ b
        · have hmb : max (min b 1) 0 = b := by
            rw [min_eq_left hb1, max_eq_left hb0]
          rw [hmb]
          exact (min_le_left a 1).trans (by linarith)
        · push Not at hb0
          have hmb : max (min b 1) 0 = 0 := by
            rw [min_eq_left hb1, max_eq_right hb0.le]
          rw [hmb]
          exact (min_le_left a 1).trans (by linarith [abs_nonneg (a - b)])
      · push Not at hb1
        have hmb : max (min b 1) 0 = 1 := by
          rw [min_eq_right hb1.le, max_eq_left zero_le_one]
        rw [hmb]
        exact (min_le_right a 1).trans (by linarith [abs_nonneg (a - b)])
    · linarith [abs_nonneg (a - b), le_max_right (min b 1) 0]
  exact ⟨by have := h1 t s; rw [abs_sub_comm] at this; linarith, h1 s t⟩

lemma continuous_unitTrunc : Continuous unitTrunc :=
  (continuous_id.min continuous_const).max continuous_const

/-- Pointwise unit truncation on finitely supported functions $X \to_0 \mathbb{R}$. -/
noncomputable def unitTruncFinsupp (φ : X →₀ ℝ) : X →₀ ℝ :=
  φ.mapRange unitTrunc unitTrunc_zero

lemma unitTruncFinsupp_def (φ : X →₀ ℝ) :
    unitTruncFinsupp φ = φ.mapRange unitTrunc unitTrunc_zero := rfl

@[simp, grind =]
lemma unitTruncFinsupp_apply (φ : X →₀ ℝ) (x : X) :
    unitTruncFinsupp φ x = unitTrunc (φ x) := rfl

lemma unitTruncFinsupp_nonneg (φ : X →₀ ℝ) (x : X) : 0 ≤ unitTruncFinsupp φ x :=
  unitTrunc_nonneg (φ x)

lemma unitTruncFinsupp_le_one (φ : X →₀ ℝ) (x : X) : unitTruncFinsupp φ x ≤ 1 :=
  unitTrunc_le_one (φ x)

/-- A sequence $\chi : \mathbb{N} \to X \to_0 \mathbb{R}$ is a cut-off sequence for $(b, m)$ if
$\chi_n(x) \to 1$ as $n \to \infty$ for every $x \in X$ and the discrete gradient norms
$|\nabla_{b, m} \chi_n|$ are uniformly bounded across $n$ and $X$. -/
def IsCutoffSeq (b : X → X → ℝ) (m : X → ℝ) (χ : ℕ → X →₀ ℝ) : Prop :=
  (∀ x, Filter.Tendsto (fun n ↦ χ n x) Filter.atTop (nhds 1)) ∧
    ∃ C : ℝ, ∀ n, HasIntrinsicGradLe b m (χ n) C

lemma isCutoffSeq_def (b : X → X → ℝ) (m : X → ℝ) (χ : ℕ → X →₀ ℝ) :
    IsCutoffSeq b m χ =
      ((∀ x, Filter.Tendsto (fun n ↦ χ n x) Filter.atTop (nhds 1)) ∧
        ∃ C : ℝ, ∀ n, HasIntrinsicGradLe b m (χ n) C) := rfl

@[simp, grind =]
lemma isCutoffSeq_iff (b : X → X → ℝ) (m : X → ℝ) (χ : ℕ → X →₀ ℝ) :
    IsCutoffSeq b m χ ↔
      (∀ x, Filter.Tendsto (fun n ↦ χ n x) Filter.atTop (nhds 1)) ∧
        ∃ C : ℝ, ∀ n, HasIntrinsicGradLe b m (χ n) C := Iff.rfl

lemma IsCutoffSeq.tendsto {b : X → X → ℝ} {m : X → ℝ} {χ : ℕ → X →₀ ℝ}
    (hχ : IsCutoffSeq b m χ) (x : X) :
    Filter.Tendsto (fun n ↦ χ n x) Filter.atTop (nhds 1) := hχ.1 x

lemma IsCutoffSeq.exists_hasIntrinsicGradLe {b : X → X → ℝ} {m : X → ℝ} {χ : ℕ → X →₀ ℝ}
    (hχ : IsCutoffSeq b m χ) :
    ∃ C : ℝ, ∀ n, HasIntrinsicGradLe b m (χ n) C := hχ.2

/-- A weighted graph $(X, b, m)$ is $\chi$-complete if it admits a cut-off sequence in $C_c(X)$. -/
def IsChiComplete (b : X → X → ℝ) (m : X → ℝ) : Prop :=
  ∃ χ : ℕ → X →₀ ℝ, IsCutoffSeq b m χ

lemma isChiComplete_def (b : X → X → ℝ) (m : X → ℝ) :
    IsChiComplete b m = ∃ χ : ℕ → X →₀ ℝ, IsCutoffSeq b m χ := rfl

@[simp, grind =]
lemma isChiComplete_iff (b : X → X → ℝ) (m : X → ℝ) :
    IsChiComplete b m ↔ ∃ χ : ℕ → X →₀ ℝ, IsCutoffSeq b m χ := Iff.rfl

/-- Composing a cut-off sequence with `unitTruncFinsupp` yields a $[0, 1]$-valued cut-off
sequence. -/
theorem IsCutoffSeq.unitTrunc {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    {χ : ℕ → X →₀ ℝ} (hχ : IsCutoffSeq b m χ) :
    IsCutoffSeq b m (fun n ↦ unitTruncFinsupp (χ n)) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hcont := (continuous_unitTrunc.tendsto 1).comp (hχ.tendsto x)
    simpa [Function.comp_def] using hcont
  · obtain ⟨C, hC⟩ := hχ.exists_hasIntrinsicGradLe
    refine ⟨C, fun n ↦ ?_⟩
    have heq : (unitTruncFinsupp (χ n) : X → ℝ) = WeightedGraph.unitTrunc ∘ (χ n : X → ℝ) := rfl
    rw [heq]
    exact hasIntrinsicGradLe_comp_one_lipschitz hb (hC n) abs_unitTrunc_sub_le

private lemma sqrt_finset_sum_sq_add_le {ι : Type*} (s : Finset ι) (a c : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + c i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, c i ^ 2) := by
  let A : ℝ := ∑ i ∈ s, a i ^ 2
  let C : ℝ := ∑ i ∈ s, c i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_sq : (∑ i ∈ s, a i * c i) ^ 2 ≤ A * C :=
    Finset.sum_mul_sq_le_sq_mul_sq s a c
  have hcs : ∑ i ∈ s, a i * c i ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs_sq)
  refine Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) |>.mpr ?_
  have hexp : ∑ i ∈ s, (a i + c i) ^ 2 = A + 2 * (∑ i ∈ s, a i * c i) + C := by
    dsimp only [A, C]
    calc ∑ i ∈ s, (a i + c i) ^ 2
        = ∑ i ∈ s, (a i ^ 2 + 2 * (a i * c i) + c i ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = A + 2 * (∑ i ∈ s, a i * c i) + C := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]
  linarith

/-- **Symmetry-Preserving Lenz–Schmidt–Wirth Construction** (cut-off sequence $\implies$
finite-ball intrinsic pseudometric): on a nonempty countable locally finite weighted graph
$(X, b, m)$, any $\mathcal{R}$-invariant cut-off sequence induces an $\mathcal{R}$-invariant
intrinsic pseudometric with finite balls via disjoint-gradient telescoping averages. -/
theorem exists_isIntrinsic_hasFiniteBalls_of_isCutoffSeq_invariant
    [Nonempty X] [Countable X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hlf : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (R : X → X → Prop) {χ : ℕ → X →₀ ℝ} (hχ : IsCutoffSeq b m χ)
    (hinv : ∀ n x y, R x y → χ n x = χ n y) :
    ∃ σ : X → X → ℝ,
      IsIntrinsic b m σ ∧ HasFiniteBalls σ ∧ ∀ z x y, R x y → σ z x = σ z y := by
  classical
  obtain ⟨enumX, henum⟩ := exists_surjective_nat X
  let o : X := enumX 0
  let K : ℕ → Finset X := fun k ↦ (Finset.range (k + 1)).image enumX
  have hK_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → K k₁ ⊆ K k₂ := fun hle ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hle 1))
  have ho_mem : ∀ k : ℕ, o ∈ K k := fun k ↦
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩
  obtain ⟨C₀, hC₀⟩ := hχ.exists_hasIntrinsicGradLe
  let C : ℝ := max (2 * |C₀|) 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  let u : ℕ → X →₀ ℝ := fun n ↦ (2 • χ n).mapRange unitTrunc unitTrunc_zero
  have hu_apply : ∀ n x, u n x = unitTrunc (2 * χ n x) := fun n x ↦ by
    simp [u]
  have hu_grad : ∀ n, HasIntrinsicGradLe b m (u n) C := fun n ↦ by
    have h2 : HasIntrinsicGradLe b m ((2 : ℝ) • (χ n : X → ℝ)) (2 * |C₀|) := by
      have hle : |C₀| ≥ C₀ := le_abs_self C₀
      simpa using hasIntrinsicGradLe_smul (2 : ℝ) ((hC₀ n).mono hle)
    have hcomp := hasIntrinsicGradLe_comp_one_lipschitz hb h2 abs_unitTrunc_sub_le
    have heq : (u n : X → ℝ) = unitTrunc ∘ ((2 : ℝ) • (χ n : X → ℝ)) := by
      ext x; simp [hu_apply]
    rw [heq]
    exact hcomp.mono (le_max_left _ _)
  have hu_ev : ∀ x : X, ∀ᶠ n in Filter.atTop, u n x = 1 := fun x ↦ by
    filter_upwards [(tendsto_order.mp (hχ.tendsto x)).1 (1 / 2) (by norm_num)] with n hn
    rw [hu_apply]
    exact unitTrunc_of_one_le (by linarith)
  have hu_finset : ∀ S : Finset X, ∃ n : ℕ, ∀ x ∈ S, u n x = 1 := fun S ↦
    (Filter.eventually_all_finset S |>.mpr fun x _ ↦ hu_ev x).exists
  let nhd : X → Finset X := fun x ↦ insert x (hlf x).toFinset
  let nhdFinset : Finset X → Finset X := fun S ↦ S.biUnion nhd
  let chooseIdx : Finset X → ℕ := fun S ↦ (hu_finset S).choose
  have chooseIdx_spec : ∀ (S : Finset X) (x : X), x ∈ S → u (chooseIdx S) x = 1 :=
    fun S x hx ↦ (hu_finset S).choose_spec x hx
  let suppAcc : ℕ → Finset X := fun k ↦
    Nat.rec ∅ (fun j acc ↦ acc ∪ (u (chooseIdx (K j ∪ nhdFinset acc))).support) k
  let g : ℕ → X →₀ ℝ := fun k ↦ u (chooseIdx (K k ∪ nhdFinset (suppAcc k)))
  have hsupp_step : ∀ k : ℕ, suppAcc (k + 1) = suppAcc k ∪ (g k).support := fun _ ↦ rfl
  have hsupp_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → suppAcc k₁ ⊆ suppAcc k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih => exact ih.trans Finset.subset_union_left
  have hg_supp_sub : ∀ {i k : ℕ}, i < k → (g i).support ⊆ suppAcc k := fun {i k} hik ↦
    Finset.subset_union_right.trans (hsupp_mono hik)
  have hg_one_K : ∀ k x, x ∈ K k → g k x = 1 := fun k x hx ↦
    chooseIdx_spec _ x (Finset.mem_union_left _ hx)
  have hg_one_nhd : ∀ k x, x ∈ nhdFinset (suppAcc k) → g k x = 1 := fun k x hx ↦
    chooseIdx_spec _ x (Finset.mem_union_right _ hx)
  have hg_grad_zero_of_mem : ∀ k x, x ∈ suppAcc k → intrinsicGradNorm b m (g k) x = 0 := by
    intro k x hx
    have hx1 : g k x = 1 := hg_one_nhd k x
      (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_insert_self _ _⟩)
    have hsq0 : intrinsicGradSq b m (g k) x = 0 := by
      rw [intrinsicGradSq_of_locallyFinite hlf, Finset.sum_eq_zero, mul_zero]
      intro y hy
      have hy_mem : y ∈ nhdFinset (suppAcc k) :=
        Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_insert_of_mem hy⟩
      rw [hx1, hg_one_nhd k y hy_mem, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [intrinsicGradNorm_def, hsq0, Real.sqrt_zero]
  have hg_disjoint_grad : ∀ (x : X) {k₁ k₃ : ℕ}, k₁ + 2 ≤ k₃ →
      intrinsicGradNorm b m (g k₁) x ≠ 0 → intrinsicGradNorm b m (g k₃) x = 0 := by
    intro x k₁ k₃ hk hne
    have hsq_ne : intrinsicGradSq b m (g k₁) x ≠ 0 := fun h0 ↦
      hne (by rw [intrinsicGradNorm_def, h0, Real.sqrt_zero])
    rw [intrinsicGradSq_of_locallyFinite hlf] at hsq_ne
    have hsum_ne : ∑ y ∈ (hlf x).toFinset, b x y * (g k₁ x - g k₁ y) ^ 2 ≠ 0 :=
      fun h0 ↦ hsq_ne (by rw [h0, mul_zero])
    obtain ⟨y, hy_fin, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hb_ne : b x y ≠ 0 := left_ne_zero_of_mul hy_ne
    have hdiff_ne : g k₁ x - g k₁ y ≠ 0 := fun h0 ↦ hy_ne (by rw [h0, sq, mul_zero, mul_zero])
    by_cases hgx : g k₁ x ≠ 0
    · have hx_supp : x ∈ suppAcc k₃ :=
        hg_supp_sub (by omega : k₁ < k₃) (Finsupp.mem_support_iff.mpr hgx)
      exact hg_grad_zero_of_mem k₃ x hx_supp
    · push Not at hgx
      have hgy : g k₁ y ≠ 0 := fun hy0 ↦ hdiff_ne (by rw [hgx, hy0, sub_self])
      have hy_acc : y ∈ suppAcc (k₁ + 1) :=
        hg_supp_sub (Nat.lt_succ_self k₁) (Finsupp.mem_support_iff.mpr hgy)
      have hbyx : b y x ≠ 0 := hb.symm x y ▸ hb_ne
      have hx_nhd : x ∈ nhdFinset (suppAcc (k₁ + 1)) :=
        Finset.mem_biUnion.mpr ⟨y, hy_acc,
          Finset.mem_insert_of_mem ((hlf y).mem_toFinset.mpr hbyx)⟩
      have hx_one : g (k₁ + 1) x = 1 := hg_one_nhd (k₁ + 1) x hx_nhd
      have hx_supp : x ∈ suppAcc k₃ :=
        hg_supp_sub (by omega : k₁ + 1 < k₃)
          (Finsupp.mem_support_iff.mpr (hx_one ▸ one_ne_zero))
      exact hg_grad_zero_of_mem k₃ x hx_supp
  have hg_sum_grad_le : ∀ (S : Finset ℕ) (x : X),
      ∑ k ∈ S, intrinsicGradNorm b m (g k) x ≤ 2 * C := by
    intro S x
    let A : Finset ℕ := S.filter fun k ↦ intrinsicGradNorm b m (g k) x ≠ 0
    have hsum_eq : ∑ k ∈ S, intrinsicGradNorm b m (g k) x =
        ∑ k ∈ A, intrinsicGradNorm b m (g k) x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ intrinsicGradNorm b m (g k) x ≠ 0)]
      have h0 : ∑ k ∈ S.filter (fun k ↦ ¬intrinsicGradNorm b m (g k) x ≠ 0),
          intrinsicGradNorm b m (g k) x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simpa using (Finset.mem_filter.mp hk).2
      linarith
    rw [hsum_eq]
    by_cases hAne : A.Nonempty
    · let k₀ : ℕ := A.min' hAne
      have hk₀_mem : k₀ ∈ A := A.min'_mem hAne
      have hk₀_ne : intrinsicGradNorm b m (g k₀) x ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
      have hA_sub : A ⊆ {k₀, k₀ + 1} := fun k hk ↦ by
        have hle : k₀ ≤ k := A.min'_le k hk
        have hkne : intrinsicGradNorm b m (g k) x ≠ 0 := (Finset.mem_filter.mp hk).2
        have hlt : k < k₀ + 2 := by
          by_contra! hge
          exact hkne (hg_disjoint_grad x hge hk₀_ne)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard : A.card ≤ 2 :=
        (Finset.card_le_card hA_sub).trans (Finset.card_insert_le _ _)
      calc ∑ k ∈ A, intrinsicGradNorm b m (g k) x
          ≤ ∑ _k ∈ A, C := Finset.sum_le_sum fun k _ ↦ (hu_grad _).norm_le x
        _ = (A.card : ℝ) * C := by simp
        _ ≤ 2 * C := by
            have hc2 : (A.card : ℝ) ≤ 2 := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hc2 hC_pos.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.sum_empty]
      positivity
  let φ : ℕ → X →₀ ℝ := fun N ↦
    ((1 : ℝ) / (N + 1 : ℝ)) • ∑ k ∈ Finset.Ico N (2 * N + 1), g k
  have hφ_apply : ∀ N x,
      φ N x = (1 / (N + 1 : ℝ)) * ∑ k ∈ Finset.Ico N (2 * N + 1), g k x := fun N x ↦ by
    simp [φ]
  have hφ_one : ∀ N x, x ∈ K N → φ N x = 1 := fun N x hx ↦ by
    rw [hφ_apply]
    have hsum1 : ∑ k ∈ Finset.Ico N (2 * N + 1), g k x = (N + 1 : ℝ) := by
      have heq : ∀ k ∈ Finset.Ico N (2 * N + 1), g k x = 1 := fun k hk ↦
        hg_one_K k x (hK_mono (Finset.mem_Ico.mp hk).1 hx)
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Ico,
        show 2 * N + 1 - N = N + 1 by omega]
      simp
    rw [hsum1, one_div_mul_cancel (by positivity)]
  have hφ_grad : ∀ N x, intrinsicGradNorm b m (φ N) x ≤ 2 * C / (N + 1 : ℝ) := fun N x ↦ by
    have hfun : (φ N : X → ℝ) =
        ((1 : ℝ) / (N + 1 : ℝ)) • ∑ k ∈ Finset.Ico N (2 * N + 1), (g k : X → ℝ) := by
      ext z; simp [hφ_apply, Finset.sum_apply]
    rw [hfun, intrinsicGradNorm_smul, abs_of_pos (by positivity : 0 < (1 : ℝ) / (N + 1 : ℝ)),
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      ((intrinsicGradNorm_finset_sum_le hb m _ _ fun k _ ↦ (hu_grad _).summable x).trans
        (hg_sum_grad_le _ x)) (by positivity)
  let Nseq : ℕ → ℕ := fun j ↦ max j ⌈2 * C * (2 : ℝ) ^ (j + 1)⌉₊
  let φTilde : ℕ → X →₀ ℝ := fun j ↦ φ (Nseq j)
  have hφTilde_one : ∀ {j M : ℕ} {x : X}, x ∈ K M → M ≤ j → φTilde j x = 1 :=
    fun hx hMj ↦ hφ_one (Nseq _) _ (hK_mono (hMj.trans (le_max_left _ _)) hx)
  have hφTilde_grad_sq : ∀ j x, intrinsicGradSq b m (φTilde j) x ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    intro j x
    have hN_ge : 2 * C * (2 : ℝ) ^ (j + 1) ≤ (Nseq j : ℝ) + 1 := by
      have hceil : 2 * C * (2 : ℝ) ^ (j + 1) ≤ (⌈2 * C * (2 : ℝ) ^ (j + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hmax : (⌈2 * C * (2 : ℝ) ^ (j + 1)⌉₊ : ℝ) ≤ (Nseq j : ℝ) :=
        Nat.cast_le.mpr (le_max_right j _)
      linarith
    have hnorm_le : intrinsicGradNorm b m (φTilde j) x ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      refine (hφ_grad (Nseq j) x).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < (Nseq j : ℝ) + 1), one_div, inv_pow]
      have hpow_pos : 0 < ((2 : ℝ) ^ (j + 1)) := by positivity
      calc 2 * C = (2 * C * (2 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ (j + 1))⁻¹ := by field_simp
        _ ≤ ((Nseq j : ℝ) + 1) * ((2 : ℝ) ^ (j + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hN_ge (by positivity)
        _ = ((2 : ℝ) ^ (j + 1))⁻¹ * ((Nseq j : ℝ) + 1) := mul_comm _ _
    have hsq : intrinsicGradSq b m (φTilde j) x ≤ ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 :=
      (Real.sqrt_le_left (by positivity)).mp hnorm_le
    have hpow_le_one : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    exact hsq.trans (by nlinarith [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ (j + 1))])
  have hexists_K : ∀ x y z : X, ∃ M : ℕ, x ∈ K M ∧ y ∈ K M ∧ z ∈ K M := fun x y z ↦ by
    obtain ⟨ix, rfl⟩ := henum x
    obtain ⟨iy, rfl⟩ := henum y
    obtain ⟨iz, rfl⟩ := henum z
    let M := max (max ix iy) iz
    refine ⟨M, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨ix, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr ⟨iy, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr ⟨iz, Finset.mem_range.mpr (by omega), rfl⟩
  have htsum_eq_range : ∀ {M : ℕ} {x y : X}, x ∈ K M → y ∈ K M →
      (∑' j, (φTilde j x - φTilde j y) ^ 2) =
        ∑ j ∈ Finset.range M, (φTilde j x - φTilde j y) ^ 2 := by
    intro M x y hx hy
    refine tsum_eq_sum fun j hj ↦ ?_
    have hMj : M ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
    rw [hφTilde_one hx hMj, hφTilde_one hy hMj, sub_self, zero_pow two_ne_zero]
  have hsum_pair : ∀ x y : X, Summable (fun j ↦ (φTilde j x - φTilde j y) ^ 2) := fun x y ↦ by
    obtain ⟨M, hx, hy, _⟩ := hexists_K x y y
    refine summable_of_ne_finset_zero (s := Finset.range M) fun j hj ↦ ?_
    have hMj : M ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
    rw [hφTilde_one hx hMj, hφTilde_one hy hMj, sub_self, zero_pow two_ne_zero]
  let σ : X → X → ℝ := fun x y ↦ Real.sqrt (∑' j, (φTilde j x - φTilde j y) ^ 2)
  have hσ_sq : ∀ x y : X, σ x y ^ 2 = ∑' j, (φTilde j x - φTilde j y) ^ 2 := fun x y ↦
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hσ_pseudo : IsGraphPseudoMetric σ := by
    refine ⟨fun x ↦ by simp [σ], fun x y ↦ Real.sqrt_nonneg _, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · dsimp only [σ]
      congr 1; exact tsum_congr fun j ↦ by ring
    · obtain ⟨M, hx, hy, hz⟩ := hexists_K x y z
      dsimp only [σ]
      rw [htsum_eq_range hx hz, htsum_eq_range hx hy, htsum_eq_range hy hz]
      have h := sqrt_finset_sum_sq_add_le (Finset.range M)
        (fun j ↦ φTilde j x - φTilde j y) (fun j ↦ φTilde j y - φTilde j z)
      simpa [sub_add_sub_cancel] using h
  have hσ_int : IsIntrinsic b m σ := by
    have hsum_edge : ∀ x, Summable (fun y ↦ b x y * σ x y ^ 2) := fun x ↦
      summable_of_ne_finset_zero (s := (hlf x).toFinset) fun y hy ↦ by
        have h0 : b x y = 0 := by by_contra hne; exact hy ((hlf x).mem_toFinset.mpr hne)
        rw [h0, zero_mul]
    refine ⟨hσ_pseudo, hsum_edge, fun x ↦ ?_⟩
    have htsum_fin : (∑' y, b x y * σ x y ^ 2) =
        ∑ y ∈ (hlf x).toFinset, b x y * σ x y ^ 2 :=
      tsum_eq_sum fun y hy ↦ by
        have h0 : b x y = 0 := by by_contra hne; exact hy ((hlf x).mem_toFinset.mpr hne)
        rw [h0, zero_mul]
    rw [htsum_fin]
    have hswap : (1 / m x) * (∑ y ∈ (hlf x).toFinset, b x y * σ x y ^ 2) =
        ∑' j, intrinsicGradSq b m (φTilde j) x := by
      have hterm_eq : ∑ y ∈ (hlf x).toFinset, b x y * σ x y ^ 2 =
          ∑' j, ∑ y ∈ (hlf x).toFinset, b x y * (φTilde j x - φTilde j y) ^ 2 := by
        have hcongr : ∑ y ∈ (hlf x).toFinset, b x y * σ x y ^ 2 =
            ∑ y ∈ (hlf x).toFinset, ∑' j, b x y * (φTilde j x - φTilde j y) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hσ_sq, tsum_mul_left]
        rw [hcongr, ← Summable.tsum_finsetSum fun y _ ↦ (hsum_pair x y).mul_left (b x y)]
      rw [hterm_eq, ← tsum_mul_left]
      congr 1; ext j
      exact (intrinsicGradSq_of_locallyFinite hlf m (φTilde j) x).symm
    have hsum_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) :=
      summable_geometric_two.comp_injective Nat.succ_injective
    have hsum_grad : Summable (fun j ↦ intrinsicGradSq b m (φTilde j) x) :=
      Summable.of_nonneg_of_le (fun j ↦ intrinsicGradSq_nonneg hb (φTilde j) (hm x).le)
        (fun j ↦ hφTilde_grad_sq j x) hsum_geom
    have hgeom_eq : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
      have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) =
          fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
        ext j; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_two]
      norm_num
    rw [hswap, ← hgeom_eq]
    exact hsum_grad.tsum_le_tsum (fun j ↦ hφTilde_grad_sq j x) hsum_geom
  have hσ_balls : HasFiniteBalls σ := by
    rw [hasFiniteBalls_iff_exists_basepoint hσ_pseudo]
    refine ⟨o, fun rad ↦ ?_⟩
    let J : ℕ := ⌈max rad 0⌉₊ ^ 2 + 1
    let F : Finset X := (Finset.range J).biUnion fun j ↦ (φTilde j).support
    refine F.finite_toSet.subset fun y hy ↦ ?_
    rw [Set.mem_ofPred_eq] at hy
    have hrad0 : 0 ≤ rad := (hσ_pseudo.nonneg o y).trans hy
    by_contra hyF
    rw [Finset.mem_coe, Finset.mem_biUnion] at hyF
    push Not at hyF
    have hterm1 : ∀ j ∈ Finset.range J, (φTilde j o - φTilde j y) ^ 2 = 1 := fun j hj ↦ by
      have hy0 : φTilde j y = 0 :=
        Finsupp.notMem_support_iff.mp (hyF j hj)
      have ho1 : φTilde j o = 1 := hφTilde_one (ho_mem 0) (Nat.zero_le j)
      rw [ho1, hy0, sub_zero, one_pow]
    have hJ_le : (J : ℝ) ≤ σ o y ^ 2 := by
      rw [hσ_sq]
      calc (J : ℝ) = ∑ j ∈ Finset.range J, (1 : ℝ) := by simp
        _ = ∑ j ∈ Finset.range J, (φTilde j o - φTilde j y) ^ 2 :=
            (Finset.sum_congr rfl hterm1).symm
        _ ≤ ∑' j, (φTilde j o - φTilde j y) ^ 2 :=
            (hsum_pair o y).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hsq_rad : σ o y ^ 2 ≤ rad ^ 2 :=
      pow_le_pow_left₀ (hσ_pseudo.nonneg o y) hy 2
    have hrad_ceil : rad ≤ (⌈max rad 0⌉₊ : ℝ) :=
      (le_max_left rad 0).trans (Nat.le_ceil _)
    have hrad_sq : rad ^ 2 < (J : ℝ) := by
      have hceil_sq : rad ^ 2 ≤ (⌈max rad 0⌉₊ : ℝ) ^ 2 :=
        pow_le_pow_left₀ hrad0 hrad_ceil 2
      have hJ_cast : (J : ℝ) = (⌈max rad 0⌉₊ : ℝ) ^ 2 + 1 := by exact_mod_cast rfl
      linarith
    linarith
  have hσ_inv : ∀ z x y, R x y → σ z x = σ z y := fun z x y hR ↦ by
    have hu_eq : ∀ n, u n x = u n y := fun n ↦ by
      rw [hu_apply, hu_apply, hinv n x y hR]
    have hg_eq : ∀ k, g k x = g k y := fun k ↦ hu_eq _
    have hφ_eq : ∀ N, φ N x = φ N y := fun N ↦ by
      simp [hφ_apply, hg_eq]
    have hφT_eq : ∀ j, φTilde j x = φTilde j y := fun j ↦ hφ_eq (Nseq j)
    dsimp only [σ]
    congr 1; exact tsum_congr fun j ↦ by rw [hφT_eq j]
  exact ⟨σ, hσ_int, hσ_balls, hσ_inv⟩

/-- **Symmetry-Preserving Converse Lenz–Schmidt–Wirth Construction** (finite-ball intrinsic
pseudometric $\implies$ cut-off sequence): for any $(b, m)$, basepoint $o \in X$, and intrinsic
pseudometric $\sigma$ with finite balls, $\chi_n(x) = T(1 - \sigma(o, x)/(n + 1))$ defines a
$[0, 1]$-valued $\mathcal{R}$-invariant cut-off sequence with gradient bound $1 / (n + 1)$. -/
theorem exists_isCutoffSeq_of_isIntrinsic_hasFiniteBalls_invariant
    {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (R : X → X → Prop) (o : X) {σ : X → X → ℝ}
    (hσ : IsIntrinsic b m σ) (hfin : HasFiniteBalls σ)
    (hinv : ∀ x y, R x y → σ o x = σ o y) :
    ∃ χ : ℕ → X →₀ ℝ,
      IsCutoffSeq b m χ ∧
        (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
        (∀ n, HasIntrinsicGradLe b m (χ n) (1 / (n + 1 : ℝ))) ∧
        ∀ n x y, R x y → χ n x = χ n y := by
  classical
  let raw : ℕ → X → ℝ := fun n x ↦ unitTrunc (1 - σ o x / (n + 1 : ℝ))
  have hraw_supp : ∀ n x, raw n x ≠ 0 → x ∈ (hfin o (n + 1 : ℝ)).toFinset := by
    intro n x hne
    rw [(hfin o (n + 1 : ℝ)).mem_toFinset, Set.mem_ofPred_eq]
    by_contra! hgt
    have hle0 : 1 - σ o x / (n + 1 : ℝ) ≤ 0 := by
      have hdiv : 1 < σ o x / (n + 1 : ℝ) := (one_lt_div (by positivity)).mpr hgt
      linarith
    exact hne (unitTrunc_of_nonpos hle0)
  let χ : ℕ → X →₀ ℝ := fun n ↦
    Finsupp.onFinset (hfin o (n + 1 : ℝ)).toFinset (raw n) (hraw_supp n)
  have hχ_apply : ∀ n x, χ n x = unitTrunc (1 - σ o x / (n + 1 : ℝ)) := fun _ _ ↦ rfl
  have hgrad : ∀ n, HasIntrinsicGradLe b m (χ n) (1 / (n + 1 : ℝ)) := fun n ↦ by
    refine hasIntrinsicGradLe_of_lipschitz hb hm hσ (by positivity) fun x y ↦ ?_
    rw [hχ_apply, hχ_apply]
    calc |unitTrunc (1 - σ o x / (n + 1 : ℝ)) - unitTrunc (1 - σ o y / (n + 1 : ℝ))|
        ≤ |(1 - σ o x / (n + 1 : ℝ)) - (1 - σ o y / (n + 1 : ℝ))| :=
          abs_unitTrunc_sub_le _ _
      _ = |σ o y - σ o x| / (n + 1 : ℝ) := by
          rw [show (1 - σ o x / (n + 1 : ℝ)) - (1 - σ o y / (n + 1 : ℝ)) =
            (σ o y - σ o x) / (n + 1 : ℝ) by ring,
            abs_div, abs_of_pos (by positivity : 0 < (n + 1 : ℝ))]
      _ ≤ σ x y / (n + 1 : ℝ) := by
          rw [abs_sub_comm]
          exact div_le_div_of_nonneg_right (hσ.toIsGraphPseudoMetric.abs_sub_le_right o x y)
            (by positivity)
      _ = (1 / (n + 1 : ℝ)) * σ x y := by ring
  have htend : ∀ x, Filter.Tendsto (fun n ↦ χ n x) Filter.atTop (nhds 1) := fun x ↦ by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ σ o x / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - σ o x / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    have hcomp := (continuous_unitTrunc.tendsto 1).comp h1
    simpa [Function.comp_def, hχ_apply] using hcomp
  refine ⟨χ, ⟨htend, 1, fun n ↦ (hgrad n).mono ?_⟩,
    fun n x ↦ ⟨unitTrunc_nonneg _, unitTrunc_le_one _⟩,
    hgrad, fun n x y hR ↦ by simp [hχ_apply, hinv x y hR]⟩
  exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)

/-- **Lenz–Schmidt–Wirth Theorem**: a nonempty countable locally finite weighted graph $(X, b, m)$
is $\chi$-complete if and only if it admits an intrinsic pseudometric with finite balls. -/
theorem isChiComplete_iff_exists_isIntrinsic_hasFiniteBalls
    [Nonempty X] [Countable X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hlf : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsChiComplete b m ↔ ∃ σ : X → X → ℝ, IsIntrinsic b m σ ∧ HasFiniteBalls σ := by
  refine ⟨fun ⟨χ, hχ⟩ ↦ ?_, fun ⟨σ, hσ, hfin⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, hfin, _⟩ := exists_isIntrinsic_hasFiniteBalls_of_isCutoffSeq_invariant
      hb hlf hm (fun _ _ ↦ False) hχ (fun _ _ _ h ↦ h.elim)
    exact ⟨σ, hσ, hfin⟩
  · obtain ⟨o⟩ := ‹Nonempty X›
    obtain ⟨χ, hχ, _, _, _⟩ := exists_isCutoffSeq_of_isIntrinsic_hasFiniteBalls_invariant
      hb hm (fun _ _ ↦ False) o hσ hfin (fun _ _ h ↦ h.elim)
    exact ⟨χ, hχ⟩

private lemma exists_bounded_isIntrinsicMetric_of_countable [Countable X]
    {b : X → X → ℝ} (hb : IsGraphWeight b) (hlf : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    ∃ τ : X → X → ℝ, IsIntrinsicMetric b m τ := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat X
  let M : X → ℝ := fun z ↦
    (insert z (hlf z).toFinset).inf' (Finset.insert_nonempty _ _) m
  have hM_pos : ∀ z : X, 0 < M z := fun z ↦
    (Finset.lt_inf'_iff _).mpr fun x _ ↦ hm x
  have hM_le_self : ∀ z : X, M z ≤ m z := fun z ↦
    Finset.inf'_le m (Finset.mem_insert_self _ _)
  have hM_le_adj : ∀ {x z : X}, b x z ≠ 0 → M z ≤ m x := fun {x z} hne ↦ by
    have hzx : b z x ≠ 0 := hb.symm x z ▸ hne
    exact Finset.inf'_le m (Finset.mem_insert_of_mem ((hlf z).mem_toFinset.mpr hzx))
  let c : X → ℝ := fun z ↦
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (enc z + 1) *
      Real.sqrt (M z / (weightedDegree b z + 1))
  have hc_pos : ∀ z : X, 0 < c z := fun z ↦ by
    have hdeg : 0 < weightedDegree b z + 1 :=
      add_pos_of_nonneg_of_pos (weightedDegree_nonneg hb z) one_pos
    exact mul_pos (mul_pos (by norm_num) (by positivity))
      (Real.sqrt_pos.mpr (div_pos (hM_pos z) hdeg))
  have hc_sq : ∀ z : X, c z ^ 2 =
      (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (enc z + 1) * (M z / (weightedDegree b z + 1)) := fun z ↦ by
    have hdeg : 0 ≤ weightedDegree b z + 1 :=
      add_nonneg (weightedDegree_nonneg hb z) zero_le_one
    dsimp only [c]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (hM_pos z).le hdeg),
      ← pow_mul, mul_comm (enc z + 1) 2, pow_mul]
    norm_num
  let τ : X → X → ℝ := fun x y ↦ if x = y then 0 else c x + c y
  have hτ_metric : IsGraphMetric τ := by
    refine ⟨⟨fun x ↦ by simp [τ], fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y h0 ↦ ?_⟩
    · dsimp only [τ]; split_ifs <;> linarith [hc_pos x, hc_pos y]
    · dsimp only [τ]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx, add_comm]
    · dsimp only [τ]
      by_cases hxz : x = z
      · subst hxz
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          simp only [↓reduceIte, hxy, hyx]
          linarith [hc_pos x, hc_pos y]
      · by_cases hxy : x = y
        · subst hxy; simp [hxz]
        · by_cases hyz : y = z
          · subst hyz; simp [hxz]
          · simp only [hxz, hxy, hyz, ↓reduceIte]; linarith [hc_pos y]
    · by_contra hne
      have hpos : 0 < τ x y := by
        dsimp only [τ]
        rw [ite_eq_right fun h ↦ absurd h hne]
        linarith [hc_pos x, hc_pos y]
      linarith
  have hsum_τ : ∀ x : X, Summable (fun y ↦ b x y * τ x y ^ 2) := fun x ↦
    summable_of_ne_finset_zero (s := (hlf x).toFinset) fun y hy ↦ by
      have h0 : b x y = 0 := by by_contra hne; exact hy ((hlf x).mem_toFinset.mpr hne)
      rw [h0, zero_mul]
  refine ⟨τ, ⟨hτ_metric.toIsGraphPseudoMetric, hsum_τ, fun x ↦ ?_⟩,
    fun _ _ h ↦ hτ_metric.eq_of_eq_zero h⟩
  have hterm_bound : ∀ y : X, (1 / m x) * (b x y * τ x y ^ 2) ≤
      (1 / 8 : ℝ) * ((b x y / (weightedDegree b x + 1)) + (1 / 4 : ℝ) ^ (enc y + 1)) := by
    intro y
    rcases eq_or_lt_of_le (hb.nonneg x y) with h0 | hpos
    · rw [← h0, zero_mul, mul_zero, zero_div, zero_add]
      positivity
    · have hne : x ≠ y := fun hxy ↦ by subst hxy; rw [hb.diag] at hpos; exact lt_irrefl 0 hpos
      have hτ_eq : τ x y = c x + c y := by
        dsimp only [τ]; exact ite_eq_right fun h ↦ absurd h hne
      have hsq_le : τ x y ^ 2 ≤ 2 * c x ^ 2 + 2 * c y ^ 2 := by
        rw [hτ_eq]; nlinarith [sq_nonneg (c x - c y)]
      have h1 : (1 / m x) * (b x y * (2 * c x ^ 2)) ≤
          (1 / 8 : ℝ) * (b x y / (weightedDegree b x + 1)) := by
        rw [hc_sq x]
        have hpow_le : (1 / 4 : ℝ) ^ (enc x + 1) ≤ 1 :=
          pow_le_one₀ (by positivity) (by norm_num)
        have hMx : M x / m x ≤ 1 := (div_le_one (hm x)).mpr (hM_le_self x)
        have hfac : (M x / m x) * (1 / 4 : ℝ) ^ (enc x + 1) ≤ 1 := by
          have hmul := mul_le_mul hMx hpow_le (by positivity) zero_le_one
          linarith
        have hpos_deg : 0 ≤ b x y / (weightedDegree b x + 1) :=
          div_nonneg hpos.le (add_nonneg (weightedDegree_nonneg hb x) zero_le_one)
        calc (1 / m x) * (b x y * (2 * ((1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (enc x + 1) *
              (M x / (weightedDegree b x + 1)))))
            = (1 / 8 : ℝ) * (b x y / (weightedDegree b x + 1)) *
                ((M x / m x) * (1 / 4 : ℝ) ^ (enc x + 1)) := by ring
          _ ≤ (1 / 8 : ℝ) * (b x y / (weightedDegree b x + 1)) * 1 :=
              mul_le_mul_of_nonneg_left hfac (mul_nonneg (by norm_num) hpos_deg)
          _ = (1 / 8 : ℝ) * (b x y / (weightedDegree b x + 1)) := mul_one _
      have h2 : (1 / m x) * (b x y * (2 * c y ^ 2)) ≤
          (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (enc y + 1) := by
        rw [hc_sq y]
        have hMy : M y / m x ≤ 1 := (div_le_one (hm x)).mpr (hM_le_adj hpos.ne')
        have hb_le_deg : b x y ≤ weightedDegree b y := by
          rw [hb.symm x y, weightedDegree_def]
          exact (hb.summable y).le_tsum x fun z _ ↦ hb.nonneg y z
        have hdeg_pos : 0 < weightedDegree b y + 1 :=
          add_pos_of_nonneg_of_pos (weightedDegree_nonneg hb y) one_pos
        have hrat : b x y / (weightedDegree b y + 1) ≤ 1 :=
          (div_le_one hdeg_pos).mpr (by linarith)
        have hfac : (M y / m x) * (b x y / (weightedDegree b y + 1)) ≤ 1 := by
          have hmul := mul_le_mul hMy hrat (div_nonneg hpos.le hdeg_pos.le) zero_le_one
          linarith
        calc (1 / m x) * (b x y * (2 * ((1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (enc y + 1) *
              (M y / (weightedDegree b y + 1)))))
            = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (enc y + 1) *
                ((M y / m x) * (b x y / (weightedDegree b y + 1))) := by ring
          _ ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (enc y + 1) * 1 :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (enc y + 1) := mul_one _
      calc (1 / m x) * (b x y * τ x y ^ 2)
          ≤ (1 / m x) * (b x y * (2 * c x ^ 2 + 2 * c y ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hpos.le)
              (one_div_nonneg.mpr (hm x).le)
        _ = (1 / m x) * (b x y * (2 * c x ^ 2)) + (1 / m x) * (b x y * (2 * c y ^ 2)) := by ring
        _ ≤ (1 / 8 : ℝ) * ((b x y / (weightedDegree b x + 1)) + (1 / 4 : ℝ) ^ (enc y + 1)) := by
            linarith
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective Nat.succ_injective
  have hsum_enc : Summable (fun y : X ↦ (1 / 4 : ℝ) ^ (enc y + 1)) :=
    hsum_geom.comp_injective henc
  have hsum_rhs : Summable (fun y : X ↦
      (1 / 8 : ℝ) * ((b x y / (weightedDegree b x + 1)) + (1 / 4 : ℝ) ^ (enc y + 1))) :=
    (((hb.summable x).div_const (weightedDegree b x + 1)).add hsum_enc).mul_left (1 / 8 : ℝ)
  rw [← tsum_mul_left]
  refine (((hsum_τ x).mul_left (1 / m x)).tsum_le_tsum hterm_bound hsum_rhs).trans ?_
  rw [tsum_mul_left,
    Summable.tsum_add ((hb.summable x).div_const (weightedDegree b x + 1)) hsum_enc,
    tsum_div_const, ← weightedDegree_def]
  have hdeg_pos : 0 < weightedDegree b x + 1 :=
    add_pos_of_nonneg_of_pos (weightedDegree_nonneg hb x) one_pos
  have hdeg_le1 : weightedDegree b x / (weightedDegree b x + 1) ≤ 1 :=
    (div_le_one hdeg_pos).mpr (by linarith)
  have henc_le : (∑' y : X, (1 / 4 : ℝ) ^ (enc y + 1)) ≤ 1 := by
    have hcomp_le : (∑' y : X, (1 / 4 : ℝ) ^ (enc y + 1)) ≤
        ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
      hsum_enc.tsum_le_tsum_of_inj enc henc (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_geom
    have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
      have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        ext k; rw [pow_succ']
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    linarith
  linarith

/-- On a countable locally finite weighted graph $(X, b, m)$, an intrinsic metric with finite
balls exists if and only if an intrinsic pseudometric with finite balls exists. -/
theorem exists_isIntrinsicMetric_hasFiniteBalls_iff_exists_isIntrinsic_hasFiniteBalls
    [Countable X] {b : X → X → ℝ} (hb : IsGraphWeight b) (hlf : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    (∃ σ : X → X → ℝ, IsIntrinsicMetric b m σ ∧ HasFiniteBalls σ) ↔
      ∃ σ : X → X → ℝ, IsIntrinsic b m σ ∧ HasFiniteBalls σ := by
  refine ⟨fun ⟨σ, hσ, hfin⟩ ↦ ⟨σ, hσ.toIsIntrinsic, hfin⟩, fun ⟨σ, hσ, hfin⟩ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := exists_bounded_isIntrinsicMetric_of_countable hb hlf hm
  let σ' : X → X → ℝ := (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • τ
  have hσ'_int : IsIntrinsic b m σ' :=
    convex_setOf_isIntrinsic hb hm hσ hτ.toIsIntrinsic (by norm_num) (by norm_num) (by norm_num)
  have hσ'_sep : ∀ x y, σ' x y = 0 → x = y := fun x y h0 ↦ by
    simp only [σ', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hτ0 : τ x y = 0 := by
      linarith [hσ.toIsGraphPseudoMetric.nonneg x y,
        hτ.toIsIntrinsic.toIsGraphPseudoMetric.nonneg x y]
    exact hτ.eq_of_eq_zero hτ0
  have hσ'_balls : HasFiniteBalls σ' := fun x R ↦
    (hfin x (2 * R)).subset fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, σ', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
      linarith [hτ.toIsIntrinsic.toIsGraphPseudoMetric.nonneg x y]
  exact ⟨σ', ⟨hσ'_int, hσ'_sep⟩, hσ'_balls⟩

end ChiCompleteness

/-! ### Concrete Half-Line Witnesses on $\mathbb{N}$ -/

section NatRayWitnesses

/-- Positive witness for `IsChiComplete`: the half-line graph `SimpleGraph.natRayGraph` on
$\mathbb{N}$ with unit edge weight and unit vertex measure is $\chi$-complete. -/
theorem isChiComplete_simpleGraphWeight_natRayGraph :
    IsChiComplete (simpleGraphWeight SimpleGraph.natRayGraph) (fun _ ↦ 1) := by
  let b : ℕ → ℕ → ℝ := simpleGraphWeight SimpleGraph.natRayGraph
  have hb : IsGraphWeight b := isGraphWeight_simpleGraphWeight SimpleGraph.natRayGraph
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / Real.sqrt 2
  have hf_grad : HasIntrinsicGradLe b (fun _ ↦ 1) f 1 := by
    rw [hasIntrinsicGradLe_iff_sq_le f zero_le_one, one_pow]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · refine summable_of_ne_finset_zero (s := SimpleGraph.natRayGraph.neighborFinset k)
        fun y hy ↦ ?_
      have hnot : ¬SimpleGraph.natRayGraph.Adj k y :=
        fun h ↦ hy ((SimpleGraph.natRayGraph.mem_neighborFinset k y).mpr h)
      simp [b, simpleGraphWeight_of_not_adj hnot]
    · rw [intrinsicGradSq_def, one_div_one, one_mul,
        tsum_eq_sum (s := SimpleGraph.natRayGraph.neighborFinset k) fun y hy ↦ ?_]
      swap
      · have hnot : ¬SimpleGraph.natRayGraph.Adj k y :=
          fun h ↦ hy ((SimpleGraph.natRayGraph.mem_neighborFinset k y).mpr h)
        simp [b, simpleGraphWeight_of_not_adj hnot]
      have hterm : ∀ y ∈ SimpleGraph.natRayGraph.neighborFinset k,
          b k y * (f k - f y) ^ 2 ≤ 1 / 2 := by
        intro y hy
        have hadj : SimpleGraph.natRayGraph.Adj k y :=
          (SimpleGraph.natRayGraph.mem_neighborFinset k y).mp hy
        have hb1 : b k y = 1 := simpleGraphWeight_of_adj hadj
        have hdiff : (f k - f y) ^ 2 = 1 / 2 := by
          dsimp only [f]
          rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rcases (SimpleGraph.natRayGraph_adj k y).mp hadj with rfl | rfl
          · push_cast; ring
          · push_cast; ring
        rw [hb1, hdiff, one_mul]
      have hcard : (SimpleGraph.natRayGraph.neighborFinset k).card ≤ 2 := by
        rw [SimpleGraph.natRayGraph_neighborFinset]
        split_ifs
        · simp
        · exact Finset.card_insert_le _ _
      calc ∑ y ∈ SimpleGraph.natRayGraph.neighborFinset k, b k y * (f k - f y) ^ 2
          ≤ ∑ _y ∈ SimpleGraph.natRayGraph.neighborFinset k, (1 / 2 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((SimpleGraph.natRayGraph.neighborFinset k).card : ℝ) * (1 / 2) := by simp
        _ ≤ 1 := by
            have hc : ((SimpleGraph.natRayGraph.neighborFinset k).card : ℝ) ≤ 2 := by
              exact_mod_cast hcard
            linarith
  have hσ_int : IsIntrinsic b (fun _ ↦ 1) (distOfFun f) :=
    (isIntrinsic_distOfFun_iff b (fun _ ↦ 1) f).mpr hf_grad
  have hσ_balls : HasFiniteBalls (distOfFun f) := by
    rw [hasFiniteBalls_iff_exists_basepoint (isGraphPseudoMetric_distOfFun f)]
    refine ⟨0, fun R ↦ ?_⟩
    let N : ℕ := ⌈Real.sqrt 2 * max R 0⌉₊ + 1
    refine (Finset.range N).finite_toSet.subset fun y hy ↦ ?_
    rw [Set.mem_ofPred_eq, distOfFun_apply] at hy
    dsimp only [f] at hy
    rw [Finset.mem_coe, Finset.mem_range]
    have hy_le : (y : ℝ) / Real.sqrt 2 ≤ max R 0 := by
      have h0 : |((0 : ℕ) : ℝ) / Real.sqrt 2 - (y : ℝ) / Real.sqrt 2| = (y : ℝ) / Real.sqrt 2 := by
        rw [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      rw [h0] at hy
      exact hy.trans (le_max_left R 0)
    have hy_mul : (y : ℝ) ≤ Real.sqrt 2 * max R 0 := by
      have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hy_le
      linarith
    have hy_ceil : y ≤ ⌈Real.sqrt 2 * max R 0⌉₊ := by
      exact_mod_cast hy_mul.trans (Nat.le_ceil _)
    omega
  obtain ⟨χ, hχ, _, _, _⟩ := exists_isCutoffSeq_of_isIntrinsic_hasFiniteBalls_invariant
    hb (fun _ ↦ one_pos) (fun _ _ ↦ False) 0 hσ_int hσ_balls (fun _ _ h ↦ h.elim)
  exact ⟨χ, hχ⟩

/-- Rapidly growing nearest-neighbor edge weight
$b(j, k) = 4^{\max(j, k) + 1} \mathbf{1}_{|j - k| = 1}$ on $\mathbb{N}$. -/
noncomputable def fastRayWeight (j k : ℕ) : ℝ :=
  if j + 1 = k ∨ k + 1 = j then (4 : ℝ) ^ (max j k + 1) else 0

lemma fastRayWeight_def (j k : ℕ) :
    fastRayWeight j k = if j + 1 = k ∨ k + 1 = j then (4 : ℝ) ^ (max j k + 1) else 0 := rfl

@[simp, grind =]
lemma fastRayWeight_apply (j k : ℕ) :
    fastRayWeight j k = if j + 1 = k ∨ k + 1 = j then (4 : ℝ) ^ (max j k + 1) else 0 := rfl

/-- `fastRayWeight` is a locally summable graph weight on $\mathbb{N}$. -/
theorem isGraphWeight_fastRayWeight : IsGraphWeight fastRayWeight := by
  refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [fastRayWeight_apply]; split_ifs <;> positivity
  · rw [fastRayWeight_apply, fastRayWeight_apply, max_comm]
    by_cases h : j + 1 = k ∨ k + 1 = j
    · have h' : k + 1 = j ∨ j + 1 = k := h.symm
      simp [h, h']
    · have h' : ¬(k + 1 = j ∨ j + 1 = k) := fun hk ↦ h hk.symm
      rw [ite_eq_right fun hp ↦ absurd hp h, ite_eq_right fun hp ↦ absurd hp h']
  · simp [fastRayWeight_apply]
  · refine summable_of_ne_finset_zero (s := {j - 1, j + 1}) fun k hk ↦ ?_
    have hnot : ¬(j + 1 = k ∨ k + 1 = j) := by
      rintro (h | h) <;> apply hk <;> simp <;> omega
    simp [fastRayWeight_apply, hnot]

/-- `fastRayWeight` is a locally finite graph weight on $\mathbb{N}$. -/
theorem isLocallyFiniteWeight_fastRayWeight : IsLocallyFiniteWeight fastRayWeight := fun j ↦ by
  refine ({j - 1, j + 1} : Finset ℕ).finite_toSet.subset fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq, fastRayWeight_apply] at hk
  have hor : j + 1 = k ∨ k + 1 = j := by
    by_contra hnot
    exact hk (ite_eq_right fun hp ↦ absurd hp hnot)
  rcases hor with rfl | rfl <;> simp

/-- Negative witness for `IsChiComplete`: $(\mathbb{N}, \text{`fastRayWeight`}, 1)$ is not
$\chi$-complete because every intrinsic pseudometric has unit-bounded diameter. -/
theorem not_isChiComplete_fastRayWeight : ¬IsChiComplete fastRayWeight (fun _ ↦ 1) := by
  rw [isChiComplete_iff_exists_isIntrinsic_hasFiniteBalls isGraphWeight_fastRayWeight
    isLocallyFiniteWeight_fastRayWeight (fun _ ↦ one_pos)]
  rintro ⟨σ, hσ, hfin⟩
  have hstep : ∀ k : ℕ, σ k (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hb_eq : fastRayWeight k (k + 1) = (4 : ℝ) ^ (k + 2) := by
      simp [fastRayWeight_apply]
    have hpos : 0 < fastRayWeight k (k + 1) := by rw [hb_eq]; positivity
    have hle := le_universalEdgeBound_of_isIntrinsic isGraphWeight_fastRayWeight
      (fun _ ↦ one_pos) hσ hpos
    rw [universalEdgeBound_apply, Real.sqrt_one, hb_eq,
      show (4 : ℝ) ^ (k + 2) = ((2 : ℝ) ^ (k + 2)) ^ 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (k + 2), pow_mul],
      Real.sqrt_sq (by positivity), ← one_div_pow] at hle
    exact hle
  have h0n : ∀ n : ℕ, σ 0 n ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) := by
    intro n
    induction n with
    | zero => simp [hσ.toIsGraphPseudoMetric.diag 0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (hσ.toIsGraphPseudoMetric.triangle 0 n (n + 1)).trans (add_le_add ih (hstep n))
  have hsum_le1 : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := fun n ↦ by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
      summable_geometric_two.comp_injective (fun _ _ h ↦ by omega)
    have htsum : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 := by
      have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) =
          fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        ext k; rw [pow_add]; ring
      rw [heq, tsum_mul_left, tsum_geometric_two]
      norm_num
    exact (hgeom.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity).trans
      (by linarith)
  have huniv : {y : ℕ | σ 0 y ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ (h0n n).trans (hsum_le1 n)
  have hfin_univ : (Set.univ : Set ℕ).Finite := huniv ▸ hfin 0 1
  exact Set.infinite_univ hfin_univ

end NatRayWitnesses

end WeightedGraph
