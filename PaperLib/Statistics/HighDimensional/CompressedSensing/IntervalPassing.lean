module

public import PaperLib.InformationTheory.Coding.TannerGraph.Regular
public import PaperLib.Optimization.Nonconvex.SparseRecovery.Basic
public import PaperLib.Statistics.HighDimensional.BasisPursuit

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Interval Passing Algorithm for Compressed Sensing over Tanner Graphs

Finite-dimensional theory of the Flooding Interval Passing Algorithm (FIPA) over nonnegative
measurement matrices $A \in \mathbb{R}_{\ge 0}^{C \times V}$ and their bipartite Tanner graphs,
proved under standard Lean axioms:

1. **$\ell_0$ minimizers, support bridges, and neighborhood measurement identities**: equivalence
   between `Matrix.sparseSupport` cardinality and `PaperLib.Matrix.l0Card`, sparsity
   characterization, binary $\ell_1$/$\ell_0$ coincidence, `PaperLib.Matrix.IsL0Minimizer`,
   unique-constrained-minimum and Basis Pursuit bridges, and expansion of `(A *ᵥ x) c` over
   `PaperLib.Matrix.tannerChkNeighbors A c`.
2. **Single-step interval passing operators**: `PaperLib.Matrix.ipaVCLower`,
   `PaperLib.Matrix.ipaVCUpper`, `PaperLib.Matrix.ipaCVRawLower`, `PaperLib.Matrix.ipaCVLower`,
   and `PaperLib.Matrix.ipaCVUpper`, with nonnegativity, signal-bracket soundness, monotonicity,
   and antitonicity estimates.
3. **Flooding Interval Passing Algorithm (FIPA)**: iterative message updates
   (`PaperLib.Matrix.fipaMuCV`, `PaperLib.Matrix.fipaMCV`, `PaperLib.Matrix.fipaMuVC`,
   `PaperLib.Matrix.fipaMVC`, `PaperLib.Matrix.fipaRawMuCV`), recovery
   (`PaperLib.Matrix.FIPARecoversVN`), reconstruction (`PaperLib.Matrix.fipaEstimate`), soundness,
   monotonicity, and the exact per-edge stopping criterion
   (`PaperLib.Matrix.fipaMuVC_div_eq_fipaMCV_iff_recovers`).

## Main declarations

* `PaperLib.Matrix.card_sparseSupport_eq_l0Card`, `PaperLib.Matrix.isSparseVec_iff_l0Card_le`,
  `PaperLib.Matrix.vecL1Norm_eq_l0Card_of_binary`, `PaperLib.Matrix.IsL0Minimizer`,
  `PaperLib.Matrix.isL0Minimizer_def`, `PaperLib.Matrix.isL0Minimizer_iff`,
  `PaperLib.Matrix.IsUniqueConstrainedMin.isL0Minimizer`,
  `PaperLib.Matrix.IsBasisPursuitMinimizer.l0Card_le_of_binary`,
  `PaperLib.Matrix.mulVec_eq_sum_tannerChkNeighbors`,
  `PaperLib.Matrix.mulVec_eq_add_sum_erase_tannerChkNeighbors`.
* `PaperLib.Matrix.ipaVCLower`, `PaperLib.Matrix.ipaVCUpper`, `PaperLib.Matrix.ipaCVRawLower`,
  `PaperLib.Matrix.ipaCVLower`, `PaperLib.Matrix.ipaCVUpper`, and single-step
  soundness/monotonicity lemmas.
* `PaperLib.Matrix.fipaMuCV`, `PaperLib.Matrix.fipaMCV`, `PaperLib.Matrix.fipaMuVC`,
  `PaperLib.Matrix.fipaMVC`, `PaperLib.Matrix.fipaRawMuCV`, `PaperLib.Matrix.FIPARecoversVN`,
  `PaperLib.Matrix.fipaEstimate`, soundness, iteration monotonicity, and
  `PaperLib.Matrix.fipaMuVC_div_eq_fipaMCV_iff_recovers`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section L0AndNeighborhoodBridges

variable {C V : Type*}

/-- Cardinality of `Matrix.sparseSupport x` equals `PaperLib.Matrix.l0Card x`. -/
theorem card_sparseSupport_eq_l0Card [Fintype V] (x : V → ℝ) :
    (sparseSupport x).card = l0Card x := by
  classical rw [l0Card_def]; exact congrArg Finset.card (by ext v; simp)

/-- A finite-dimensional real vector is `s`-sparse if and only if `l0Card x ≤ s`. -/
theorem isSparseVec_iff_l0Card_le [Fintype V] {s : ℕ} {x : V → ℝ} :
    IsSparseVec s x ↔ l0Card x ≤ s := by
  rw [isSparseVec_iff_card_sparseSupport_le, card_sparseSupport_eq_l0Card]

/-- For a binary vector `x : V → {0, 1}`, the $\ell_1$ norm equals the $\ell_0$ support size. -/
theorem vecL1Norm_eq_l0Card_of_binary [Fintype V] {x : V → ℝ} (hx : ∀ v, x v = 0 ∨ x v = 1) :
    vecL1Norm x = (l0Card x : ℝ) := by
  classical
  have hsupp : sparseSupport x = Finset.univ.filter fun v ↦ x v ≠ 0 := by ext v; simp
  rw [vecL1Norm_def, ← card_sparseSupport_eq_l0Card, hsupp, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases hx v with h | h <;> simp [h]

/-- A vector `x : V → ℝ` is an **$\ell_0$-minimizer** for `(A, y)` if `A *ᵥ x = y` and `l0Card x`
is minimal among all feasible vectors `z : V → ℝ` satisfying `A *ᵥ z = y`. -/
def IsL0Minimizer [Fintype V] (A : Matrix C V ℝ) (y : C → ℝ) (x : V → ℝ) : Prop :=
  A *ᵥ x = y ∧ ∀ z : V → ℝ, A *ᵥ z = y → l0Card x ≤ l0Card z

/-- Definitional unfolding of `PaperLib.Matrix.IsL0Minimizer`. -/
theorem isL0Minimizer_def [Fintype V] (A : Matrix C V ℝ) (y : C → ℝ) (x : V → ℝ) :
    IsL0Minimizer A y x =
      (A *ᵥ x = y ∧ ∀ z : V → ℝ, A *ᵥ z = y → l0Card x ≤ l0Card z) := by rfl

/-- Logical equivalence unfolding `PaperLib.Matrix.IsL0Minimizer`. -/
@[grind =] theorem isL0Minimizer_iff [Fintype V] {A : Matrix C V ℝ} {y : C → ℝ}
    {x : V → ℝ} :
    IsL0Minimizer A y x ↔ A *ᵥ x = y ∧ ∀ z : V → ℝ, A *ᵥ z = y → l0Card x ≤ l0Card z := by
  rw [isL0Minimizer_def]

/-- Every unique constrained minimizer of `(l0Card · : (V → ℝ) → ℝ)` is an $\ell_0$-minimizer for
`(A, A *ᵥ x)`. -/
theorem IsUniqueConstrainedMin.isL0Minimizer [Fintype V] {A : Matrix C V ℝ} {x : V → ℝ}
    (h : IsUniqueConstrainedMin A (fun z ↦ (l0Card z : ℝ)) x) : IsL0Minimizer A (A *ᵥ x) x := by
  refine ⟨rfl, fun z hz ↦ ?_⟩
  by_cases hzx : z = x
  · subst hzx; exact le_rfl
  · exact Nat.cast_le.mp ((isUniqueConstrainedMin_iff.mp h z hz hzx).le)

/-- Every binary Basis Pursuit minimizer has $\ell_0$-support size at most that of any feasible
binary vector. -/
theorem IsBasisPursuitMinimizer.l0Card_le_of_binary [Fintype V] {A : Matrix C V ℝ} {y : C → ℝ}
    {x z : V → ℝ} (hbp : IsBasisPursuitMinimizer A y x)
    (hx : ∀ v, x v = 0 ∨ x v = 1) (hz_bin : ∀ v, z v = 0 ∨ z v = 1) (hz : A *ᵥ z = y) :
    l0Card x ≤ l0Card z := by
  have hle : vecL1Norm x ≤ vecL1Norm z := (isBasisPursuitMinimizer_iff.mp hbp).2 z hz
  rw [vecL1Norm_eq_l0Card_of_binary hx, vecL1Norm_eq_l0Card_of_binary hz_bin] at hle
  exact Nat.cast_le.mp hle

/-- Expansion of `(A *ᵥ x) c` over the check neighborhood `tannerChkNeighbors A c`. -/
theorem mulVec_eq_sum_tannerChkNeighbors {R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    (A : Matrix C V R) (x : V → R) (c : C) :
    (A *ᵥ x) c = ∑ v ∈ tannerChkNeighbors A c, A c v * x v := by
  classical
  rw [mulVec, dotProduct]
  have hsupp : tannerChkNeighbors A c = Finset.univ.filter fun v ↦ A c v ≠ 0 := by ext v; simp
  rw [hsupp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

/-- Split expansion of `(A *ᵥ x) c` separating out a neighbor `v ∈ tannerChkNeighbors A c`. -/
theorem mulVec_eq_add_sum_erase_tannerChkNeighbors {R : Type*} [Fintype V] [DecidableEq V]
    [NonUnitalNonAssocSemiring R] (A : Matrix C V R) (x : V → R) {c : C} {v : V}
    (hv : v ∈ tannerChkNeighbors A c) :
    (A *ᵥ x) c = A c v * x v + ∑ v' ∈ (tannerChkNeighbors A c).erase v, A c v' * x v' := by
  rw [mulVec_eq_sum_tannerChkNeighbors, ← Finset.add_sum_erase _ _ hv]

end L0AndNeighborhoodBridges

section IPAOperators

variable {C V : Type*}

/-- Single-step variable-to-check lower bound message operator $\mu_{v \to c}$ in interval
passing, taking the maximum incoming lower bound scaled by `A c v` (and `0` if isolated). -/
noncomputable def ipaVCLower [Fintype C] (A : Matrix C V ℝ) (mu : C → V → ℝ) (v : V) (c : C) :
    ℝ :=
  (if h : (tannerVarNeighbors A v).Nonempty then
    (tannerVarNeighbors A v).sup' h (fun c' ↦ mu c' v) else 0) * A c v

/-- Definitional expansion of `PaperLib.Matrix.ipaVCLower`. -/
theorem ipaVCLower_def [Fintype C] (A : Matrix C V ℝ) (mu : C → V → ℝ) (v : V) (c : C) :
    ipaVCLower A mu v c =
      (if h : (tannerVarNeighbors A v).Nonempty then
        (tannerVarNeighbors A v).sup' h (fun c' ↦ mu c' v) else 0) * A c v := by rfl

/-- Evaluation of `PaperLib.Matrix.ipaVCLower` when `tannerVarNeighbors A v` is nonempty. -/
theorem ipaVCLower_of_nonempty [Fintype C] (A : Matrix C V ℝ) (mu : C → V → ℝ) {v : V}
    (h : (tannerVarNeighbors A v).Nonempty) (c : C) :
    ipaVCLower A mu v c = (tannerVarNeighbors A v).sup' h (fun c' ↦ mu c' v) * A c v := by
  rw [ipaVCLower_def]; split_ifs; rfl

/-- Evaluation of `PaperLib.Matrix.ipaVCLower` when `tannerVarNeighbors A v` is empty. -/
theorem ipaVCLower_of_empty [Fintype C] (A : Matrix C V ℝ) (mu : C → V → ℝ) {v : V}
    (h : ¬ (tannerVarNeighbors A v).Nonempty) (c : C) : ipaVCLower A mu v c = 0 := by
  rw [ipaVCLower_def]; split_ifs; exact zero_mul _

/-- Single-step variable-to-check upper bound message operator $M_{v \to c}$ in interval
passing, taking the minimum incoming upper bound scaled by `A c v` (and `0` if isolated). -/
noncomputable def ipaVCUpper [Fintype C] (A : Matrix C V ℝ) (m : C → V → ℝ) (v : V) (c : C) :
    ℝ :=
  (if h : (tannerVarNeighbors A v).Nonempty then
    (tannerVarNeighbors A v).inf' h (fun c' ↦ m c' v) else 0) * A c v

/-- Definitional expansion of `PaperLib.Matrix.ipaVCUpper`. -/
theorem ipaVCUpper_def [Fintype C] (A : Matrix C V ℝ) (m : C → V → ℝ) (v : V) (c : C) :
    ipaVCUpper A m v c =
      (if h : (tannerVarNeighbors A v).Nonempty then
        (tannerVarNeighbors A v).inf' h (fun c' ↦ m c' v) else 0) * A c v := by rfl

/-- Evaluation of `PaperLib.Matrix.ipaVCUpper` when `tannerVarNeighbors A v` is nonempty. -/
theorem ipaVCUpper_of_nonempty [Fintype C] (A : Matrix C V ℝ) (m : C → V → ℝ) {v : V}
    (h : (tannerVarNeighbors A v).Nonempty) (c : C) :
    ipaVCUpper A m v c = (tannerVarNeighbors A v).inf' h (fun c' ↦ m c' v) * A c v := by
  rw [ipaVCUpper_def]; split_ifs; rfl

/-- Evaluation of `PaperLib.Matrix.ipaVCUpper` when `tannerVarNeighbors A v` is empty. -/
theorem ipaVCUpper_of_empty [Fintype C] (A : Matrix C V ℝ) (m : C → V → ℝ) {v : V}
    (h : ¬ (tannerVarNeighbors A v).Nonempty) (c : C) : ipaVCUpper A m v c = 0 := by
  rw [ipaVCUpper_def]; split_ifs; exact zero_mul _

/-- Unclipped single-step check-to-variable lower bound message operator. -/
noncomputable def ipaCVRawLower [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (m : C → V → ℝ) (c : C) (v : V) : ℝ :=
  (y c - ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCUpper A m v' c) / A c v

/-- Definitional expansion of `PaperLib.Matrix.ipaCVRawLower`. -/
theorem ipaCVRawLower_def [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (m : C → V → ℝ) (c : C) (v : V) : ipaCVRawLower A y m c v =
      (y c - ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCUpper A m v' c) / A c v := by rfl

/-- Nonnegatively clipped single-step check-to-variable lower bound message operator. -/
noncomputable def ipaCVLower [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (m : C → V → ℝ) (c : C) (v : V) : ℝ :=
  max 0 (ipaCVRawLower A y m c v)

/-- Definitional expansion of `PaperLib.Matrix.ipaCVLower`. -/
theorem ipaCVLower_def [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (m : C → V → ℝ) (c : C) (v : V) :
    ipaCVLower A y m c v = max 0 (ipaCVRawLower A y m c v) := by rfl

/-- Single-step check-to-variable upper bound message operator. -/
noncomputable def ipaCVUpper [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (mu : C → V → ℝ) (c : C) (v : V) : ℝ :=
  (y c - ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCLower A mu v' c) / A c v

/-- Definitional expansion of `PaperLib.Matrix.ipaCVUpper`. -/
theorem ipaCVUpper_def [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (mu : C → V → ℝ) (c : C) (v : V) : ipaCVUpper A y mu c v =
      (y c - ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCLower A mu v' c) / A c v := by rfl

/-- Nonnegativity of `PaperLib.Matrix.ipaVCLower` for nonnegative `A` and `mu`. -/
theorem ipaVCLower_nonneg [Fintype C] {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {mu : C → V → ℝ} (hmu : ∀ c v, 0 ≤ mu c v) (v : V) (c : C) : 0 ≤ ipaVCLower A mu v c := by
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [ipaVCLower_of_nonempty A mu h c]; obtain ⟨c', hc'⟩ := h
    exact mul_nonneg (le_trans (hmu c' v) (Finset.le_sup' (fun c'' ↦ mu c'' v) hc')) (hA c v)
  · rw [ipaVCLower_of_empty A mu h c]

/-- Upper soundness of `PaperLib.Matrix.ipaVCLower` against `A c v * x v`. -/
theorem ipaVCLower_le_mul_signal [Fintype C] {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {mu : C → V → ℝ} (hmu : ∀ c' v', mu c' v' ≤ x v')
    (v : V) (c : C) : ipaVCLower A mu v c ≤ A c v * x v := by
  rw [mul_comm (A c v) (x v)]
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [ipaVCLower_of_nonempty A mu h c]
    exact mul_le_mul_of_nonneg_right (Finset.sup'_le h _ fun c' _ ↦ hmu c' v) (hA c v)
  · rw [ipaVCLower_of_empty A mu h c]; exact mul_nonneg (hx v) (hA c v)

/-- Lower soundness of `PaperLib.Matrix.ipaVCUpper` against `A c v * x v` at non-isolated nodes.
-/
theorem mul_signal_le_ipaVCUpper [Fintype C] {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {x : V → ℝ} {m : C → V → ℝ} (hm : ∀ c' v', c' ∈ tannerVarNeighbors A v' → x v' ≤ m c' v')
    {v : V} (h : (tannerVarNeighbors A v).Nonempty) (c : C) :
    A c v * x v ≤ ipaVCUpper A m v c := by
  rw [ipaVCUpper_of_nonempty A m h c, mul_comm (A c v) (x v)]
  exact mul_le_mul_of_nonneg_right (Finset.le_inf' h _ fun c' hc' ↦ hm c' v hc') (hA c v)

/-- Pointwise monotonicity of `PaperLib.Matrix.ipaVCLower` in `mu`. -/
theorem ipaVCLower_mono [Fintype C] {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {mu₁ mu₂ : C → V → ℝ} (hmu : ∀ c' v', mu₁ c' v' ≤ mu₂ c' v') (v : V) (c : C) :
    ipaVCLower A mu₁ v c ≤ ipaVCLower A mu₂ v c := by
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [ipaVCLower_of_nonempty A mu₁ h c, ipaVCLower_of_nonempty A mu₂ h c]
    exact mul_le_mul_of_nonneg_right (Finset.sup'_le h _ fun c' hc' ↦
      le_trans (hmu c' v) (Finset.le_sup' (fun c'' ↦ mu₂ c'' v) hc')) (hA c v)
  · rw [ipaVCLower_of_empty A mu₁ h c, ipaVCLower_of_empty A mu₂ h c]

/-- Pointwise monotonicity of `PaperLib.Matrix.ipaVCUpper` in `m`. -/
theorem ipaVCUpper_mono [Fintype C] {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {m₁ m₂ : C → V → ℝ} (hm : ∀ c' v', m₁ c' v' ≤ m₂ c' v') (v : V) (c : C) :
    ipaVCUpper A m₁ v c ≤ ipaVCUpper A m₂ v c := by
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [ipaVCUpper_of_nonempty A m₁ h c, ipaVCUpper_of_nonempty A m₂ h c]
    exact mul_le_mul_of_nonneg_right (Finset.le_inf' h _ fun c' hc' ↦
      le_trans (Finset.inf'_le (fun c'' ↦ m₁ c'' v) hc') (hm c' v)) (hA c v)
  · rw [ipaVCUpper_of_empty A m₁ h c, ipaVCUpper_of_empty A m₂ h c]

/-- Nonnegativity of `PaperLib.Matrix.ipaCVLower` by clipping. -/
theorem ipaCVLower_nonneg [Fintype C] [Fintype V] [DecidableEq V] (A : Matrix C V ℝ)
    (y : C → ℝ) (m : C → V → ℝ) (c : C) (v : V) : 0 ≤ ipaCVLower A y m c v := by
  rw [ipaCVLower_def]; exact le_max_left 0 _

/-- Soundness of `PaperLib.Matrix.ipaCVLower` against the true signal `x v`. -/
theorem ipaCVLower_le_signal [Fintype C] [Fintype V] [DecidableEq V] {A : Matrix C V ℝ}
    (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {m : C → V → ℝ}
    (hm : ∀ c' v', c' ∈ tannerVarNeighbors A v' → x v' ≤ m c' v') (c : C) (v : V) :
    ipaCVLower A (A *ᵥ x) m c v ≤ x v := by
  rw [ipaCVLower_def, ipaCVRawLower_def]; refine max_le (hx v) ?_
  by_cases h0 : A c v = 0
  · simp [h0, hx v]
  · have hv : v ∈ tannerChkNeighbors A c := (mem_tannerChkNeighbors_iff A c v).mpr h0
    have hpos : 0 < A c v := lt_of_le_of_ne (hA c v) (Ne.symm h0)
    rw [mulVec_eq_add_sum_erase_tannerChkNeighbors A x hv]
    have hsum : ∑ v' ∈ (tannerChkNeighbors A c).erase v, A c v' * x v' ≤
        ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCUpper A m v' c :=
      Finset.sum_le_sum fun v' hv' ↦ mul_signal_le_ipaVCUpper hA hm
        ⟨c, (mem_tannerVarNeighbors_iff_mem_tannerChkNeighbors A c v').mpr
          (Finset.mem_of_mem_erase hv')⟩ c
    rw [div_le_iff₀ hpos, mul_comm (x v) (A c v)]; linarith

/-- Soundness of `PaperLib.Matrix.ipaCVUpper` against the true signal `x v` on Tanner graph edges.
-/
theorem signal_le_ipaCVUpper [Fintype C] [Fintype V] [DecidableEq V] {A : Matrix C V ℝ}
    (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {mu : C → V → ℝ}
    (hmu : ∀ c' v', mu c' v' ≤ x v') {c : C} {v : V} (hc : c ∈ tannerVarNeighbors A v) :
    x v ≤ ipaCVUpper A (A *ᵥ x) mu c v := by
  rw [ipaCVUpper_def]
  have hv : v ∈ tannerChkNeighbors A c :=
    (mem_tannerVarNeighbors_iff_mem_tannerChkNeighbors A c v).mp hc
  have hpos : 0 < A c v :=
    lt_of_le_of_ne (hA c v) (Ne.symm ((mem_tannerVarNeighbors_iff A v c).mp hc))
  rw [mulVec_eq_add_sum_erase_tannerChkNeighbors A x hv]
  have hsum : ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCLower A mu v' c ≤
      ∑ v' ∈ (tannerChkNeighbors A c).erase v, A c v' * x v' :=
    Finset.sum_le_sum fun v' _ ↦ ipaVCLower_le_mul_signal hA hx hmu v' c
  rw [le_div_iff₀ hpos, mul_comm (x v) (A c v)]; linarith

/-- Antitonicity of `PaperLib.Matrix.ipaCVLower` in the incoming upper-bound table `m`. -/
theorem ipaCVLower_anti [Fintype C] [Fintype V] [DecidableEq V] {A : Matrix C V ℝ}
    (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ) {m₁ m₂ : C → V → ℝ}
    (hm : ∀ c' v', m₂ c' v' ≤ m₁ c' v') (c : C) (v : V) :
    ipaCVLower A y m₁ c v ≤ ipaCVLower A y m₂ c v := by
  rw [ipaCVLower_def, ipaCVLower_def, ipaCVRawLower_def, ipaCVRawLower_def]
  refine max_le_max_left 0 (div_le_div_of_nonneg_right ?_ (hA c v))
  have hsum : ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCUpper A m₂ v' c ≤
      ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCUpper A m₁ v' c :=
    Finset.sum_le_sum fun v' _ ↦ ipaVCUpper_mono hA hm v' c
  linarith

/-- Antitonicity of `PaperLib.Matrix.ipaCVUpper` in the incoming lower-bound table `mu`. -/
theorem ipaCVUpper_anti [Fintype C] [Fintype V] [DecidableEq V] {A : Matrix C V ℝ}
    (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ) {mu₁ mu₂ : C → V → ℝ}
    (hmu : ∀ c' v', mu₁ c' v' ≤ mu₂ c' v') (c : C) (v : V) :
    ipaCVUpper A y mu₂ c v ≤ ipaCVUpper A y mu₁ c v := by
  rw [ipaCVUpper_def, ipaCVUpper_def]
  refine div_le_div_of_nonneg_right ?_ (hA c v)
  have hsum : ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCLower A mu₁ v' c ≤
      ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCLower A mu₂ v' c :=
    Finset.sum_le_sum fun v' _ ↦ ipaVCLower_mono hA hmu v' c
  linarith

/-- For nonnegative incoming lower bounds `mu`, `ipaCVUpper A y mu c v ≤ y c / A c v`. -/
theorem ipaCVUpper_le_div_of_nonneg [Fintype C] [Fintype V] [DecidableEq V] {A : Matrix C V ℝ}
    (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ) {mu : C → V → ℝ} (hmu : ∀ c' v', 0 ≤ mu c' v')
    (c : C) (v : V) : ipaCVUpper A y mu c v ≤ y c / A c v := by
  rw [ipaCVUpper_def]; refine div_le_div_of_nonneg_right ?_ (hA c v)
  have hsum : 0 ≤ ∑ v' ∈ (tannerChkNeighbors A c).erase v, ipaVCLower A mu v' c :=
    Finset.sum_nonneg fun v' _ ↦ ipaVCLower_nonneg hA hmu v' c
  linarith

end IPAOperators

section FIPA

variable {C V : Type*} [Fintype C] [Fintype V] [DecidableEq V]

private noncomputable def fipaCVPair (A : Matrix C V ℝ) (y : C → ℝ) :
    ℕ → (C → V → ℝ) × (C → V → ℝ)
  | 0 => (fun _ _ ↦ 0, fun c v ↦ y c / A c v)
  | ℓ + 1 => let prev := fipaCVPair A y ℓ; (ipaCVLower A y prev.2, ipaCVUpper A y prev.1)

/-- Check-to-variable message lower bound $\mu_{c \to v}^{(\ell)}$ in FIPA. -/
noncomputable def fipaMuCV (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) : ℝ :=
  (fipaCVPair A y ℓ).1 c v

/-- Check-to-variable message upper bound $M_{c \to v}^{(\ell)}$ in FIPA. -/
noncomputable def fipaMCV (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) : ℝ :=
  (fipaCVPair A y ℓ).2 c v

/-- Variable-to-check message lower bound $\mu_{v \to c}^{(\ell)}$ in FIPA. -/
noncomputable def fipaMuVC (A : Matrix C V ℝ) (y : C → ℝ) : ℕ → V → C → ℝ
  | 0, _, _ => 0
  | ℓ + 1, v, c => ipaVCLower A (fipaMuCV A y ℓ) v c

/-- Variable-to-check message upper bound $M_{v \to c}^{(\ell)}$ in FIPA. -/
noncomputable def fipaMVC (A : Matrix C V ℝ) (y : C → ℝ) : ℕ → V → C → ℝ
  | 0, _, _ => 0
  | ℓ + 1, v, c => ipaVCUpper A (fipaMCV A y ℓ) v c

/-- Unclipped check-to-variable message lower bound formula in FIPA. -/
noncomputable def fipaRawMuCV (A : Matrix C V ℝ) (y : C → ℝ) : ℕ → C → V → ℝ
  | 0, _, _ => 0
  | ℓ + 1, c, v => ipaCVRawLower A y (fipaMCV A y ℓ) c v

/-- Initial check-to-variable lower bound in FIPA vanishes. -/
@[simp] theorem fipaMuCV_zero (A : Matrix C V ℝ) (y : C → ℝ) (c : C) (v : V) :
    fipaMuCV A y 0 c v = 0 := by rfl

/-- Initial check-to-variable upper bound in FIPA equals `y c / A c v`. -/
@[simp] theorem fipaMCV_zero (A : Matrix C V ℝ) (y : C → ℝ) (c : C) (v : V) :
    fipaMCV A y 0 c v = y c / A c v := by rfl

/-- Initial variable-to-check lower bound in FIPA vanishes. -/
@[simp] theorem fipaMuVC_zero (A : Matrix C V ℝ) (y : C → ℝ) (v : V) (c : C) :
    fipaMuVC A y 0 v c = 0 := by rfl

/-- Initial variable-to-check upper bound in FIPA vanishes. -/
@[simp] theorem fipaMVC_zero (A : Matrix C V ℝ) (y : C → ℝ) (v : V) (c : C) :
    fipaMVC A y 0 v c = 0 := by rfl

/-- Initial unclipped check-to-variable lower bound in FIPA vanishes. -/
@[simp] theorem fipaRawMuCV_zero (A : Matrix C V ℝ) (y : C → ℝ) (c : C) (v : V) :
    fipaRawMuCV A y 0 c v = 0 := by rfl

/-- Step relation expressing `fipaMuVC` at iteration `ℓ + 1` via `ipaVCLower`. -/
theorem fipaMuVC_succ_eq_ipaVCLower (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (v : V) (c : C) :
    fipaMuVC A y (ℓ + 1) v c = ipaVCLower A (fipaMuCV A y ℓ) v c := by rfl

/-- Step relation expressing `fipaMVC` at iteration `ℓ + 1` via `ipaVCUpper`. -/
theorem fipaMVC_succ_eq_ipaVCUpper (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (v : V) (c : C) :
    fipaMVC A y (ℓ + 1) v c = ipaVCUpper A (fipaMCV A y ℓ) v c := by rfl

/-- Step relation expressing `fipaRawMuCV` at iteration `ℓ + 1` via `ipaCVRawLower`. -/
theorem fipaRawMuCV_succ_eq_ipaCVRawLower (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C)
    (v : V) : fipaRawMuCV A y (ℓ + 1) c v = ipaCVRawLower A y (fipaMCV A y ℓ) c v := by rfl

/-- Step relation expressing `fipaMuCV` at iteration `ℓ + 1` via `ipaCVLower`. -/
theorem fipaMuCV_succ_eq_ipaCVLower (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) :
    fipaMuCV A y (ℓ + 1) c v = ipaCVLower A y (fipaMCV A y ℓ) c v := by rfl

/-- Step relation expressing `fipaMCV` at iteration `ℓ + 1` via `ipaCVUpper`. -/
theorem fipaMCV_succ_eq_ipaCVUpper (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) :
    fipaMCV A y (ℓ + 1) c v = ipaCVUpper A y (fipaMuCV A y ℓ) c v := by rfl

/-- Expanded recurrence for `fipaMuVC` at iteration `ℓ + 1`. -/
@[simp] theorem fipaMuVC_succ (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (v : V) (c : C) :
    fipaMuVC A y (ℓ + 1) v c = (if h : (tannerVarNeighbors A v).Nonempty then
      (tannerVarNeighbors A v).sup' h (fun c' ↦ fipaMuCV A y ℓ c' v) else 0) * A c v := by
  rw [fipaMuVC_succ_eq_ipaVCLower, ipaVCLower_def]

/-- Expanded recurrence for `fipaMuVC` when `tannerVarNeighbors A v` is nonempty. -/
theorem fipaMuVC_succ_of_nonempty (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) {v : V}
    (h : (tannerVarNeighbors A v).Nonempty) (c : C) :
    fipaMuVC A y (ℓ + 1) v c =
      (tannerVarNeighbors A v).sup' h (fun c' ↦ fipaMuCV A y ℓ c' v) * A c v := by simp [h]

/-- Expanded recurrence for `fipaMVC` at iteration `ℓ + 1`. -/
@[simp] theorem fipaMVC_succ (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (v : V) (c : C) :
    fipaMVC A y (ℓ + 1) v c = (if h : (tannerVarNeighbors A v).Nonempty then
      (tannerVarNeighbors A v).inf' h (fun c' ↦ fipaMCV A y ℓ c' v) else 0) * A c v := by
  rw [fipaMVC_succ_eq_ipaVCUpper, ipaVCUpper_def]

/-- Expanded recurrence for `fipaMVC` when `tannerVarNeighbors A v` is nonempty. -/
theorem fipaMVC_succ_of_nonempty (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) {v : V}
    (h : (tannerVarNeighbors A v).Nonempty) (c : C) :
    fipaMVC A y (ℓ + 1) v c =
      (tannerVarNeighbors A v).inf' h (fun c' ↦ fipaMCV A y ℓ c' v) * A c v := by simp [h]

/-- Expanded recurrence for `fipaRawMuCV` at iteration `ℓ + 1`. -/
@[simp] theorem fipaRawMuCV_succ (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) :
    fipaRawMuCV A y (ℓ + 1) c v =
      (y c - ∑ v' ∈ (tannerChkNeighbors A c).erase v, fipaMVC A y (ℓ + 1) v' c) / A c v := by
  rw [fipaRawMuCV_succ_eq_ipaCVRawLower, ipaCVRawLower_def]
  simp only [fipaMVC_succ_eq_ipaVCUpper]

/-- Expanded recurrence for `fipaMuCV` at iteration `ℓ + 1`. -/
@[simp] theorem fipaMuCV_succ (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) :
    fipaMuCV A y (ℓ + 1) c v = max 0 (fipaRawMuCV A y (ℓ + 1) c v) := by
  rw [fipaMuCV_succ_eq_ipaCVLower, ipaCVLower_def, fipaRawMuCV_succ_eq_ipaCVRawLower]

/-- When the unclipped check-to-variable lower bound is nonnegative, `fipaMuCV` agrees with
`fipaRawMuCV`. -/
theorem fipaMuCV_succ_eq_raw_of_le (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V)
    (h : 0 ≤ fipaRawMuCV A y (ℓ + 1) c v) :
    fipaMuCV A y (ℓ + 1) c v = fipaRawMuCV A y (ℓ + 1) c v := by
  rw [fipaMuCV_succ]; exact max_eq_right h

/-- Expanded recurrence for `fipaMCV` at iteration `ℓ + 1`. -/
@[simp] theorem fipaMCV_succ (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) :
    fipaMCV A y (ℓ + 1) c v =
      (y c - ∑ v' ∈ (tannerChkNeighbors A c).erase v, fipaMuVC A y (ℓ + 1) v' c) / A c v := by
  rw [fipaMCV_succ_eq_ipaCVUpper, ipaCVUpper_def]; simp only [fipaMuVC_succ_eq_ipaVCLower]

/-- At iteration `1`, every FIPA variable-to-check lower bound vanishes. -/
theorem fipaMuVC_one (A : Matrix C V ℝ) (y : C → ℝ) (v : V) (c : C) :
    fipaMuVC A y 1 v c = 0 := by
  simp only [fipaMuVC_succ, fipaMuCV_zero]
  split_ifs with h
  · have hsup : (tannerVarNeighbors A v).sup' h (fun _ ↦ (0 : ℝ)) = 0 :=
      le_antisymm (Finset.sup'_le h _ fun _ _ ↦ le_rfl)
        (by obtain ⟨c', hc'⟩ := h; exact Finset.le_sup' (fun _ ↦ (0 : ℝ)) hc')
    rw [hsup, zero_mul]
  · exact zero_mul (A c v)

/-- At iteration `1`, every FIPA check-to-variable upper bound equals `y c / A c v`. -/
theorem fipaMCV_one (A : Matrix C V ℝ) (y : C → ℝ) (c : C) (v : V) :
    fipaMCV A y 1 c v = y c / A c v := by simp [fipaMCV_succ]

/-- On a binary matrix, `fipaMCV A y 1 c v = y c` for `c ∈ tannerVarNeighbors A v`. -/
theorem fipaMCV_one_of_binary {A : Matrix C V ℝ} (hA : ∀ c v, A c v = 0 ∨ A c v = 1)
    (y : C → ℝ) {c : C} {v : V} (hc : c ∈ tannerVarNeighbors A v) :
    fipaMCV A y 1 c v = y c := by
  have hne : A c v ≠ 0 := (mem_tannerVarNeighbors_iff A v c).mp hc
  rw [fipaMCV_one, (hA c v).elim (fun h ↦ False.elim (hne h)) id, div_one]

/-- FIPA recovers variable node `v` at iteration `ℓ` if some incident check node
`c ∈ tannerVarNeighbors A v` exhibits matching `A c v * x v` and `x v` bounds. -/
def FIPARecoversVN (A : Matrix C V ℝ) (y : C → ℝ) (x : V → ℝ) (ℓ : ℕ) (v : V) : Prop :=
  ∃ c ∈ tannerVarNeighbors A v, fipaMuVC A y ℓ v c = A c v * x v ∧ fipaMCV A y ℓ c v = x v

/-- Definitional expansion of `PaperLib.Matrix.FIPARecoversVN`. -/
theorem fipaRecoversVN_def (A : Matrix C V ℝ) (y : C → ℝ) (x : V → ℝ) (ℓ : ℕ) (v : V) :
    FIPARecoversVN A y x ℓ v = (∃ c ∈ tannerVarNeighbors A v,
      fipaMuVC A y ℓ v c = A c v * x v ∧ fipaMCV A y ℓ c v = x v) := by rfl

/-- Logical equivalence unfolding `PaperLib.Matrix.FIPARecoversVN`. -/
@[grind =] theorem fipaRecoversVN_iff {A : Matrix C V ℝ} {y : C → ℝ} {x : V → ℝ}
    {ℓ : ℕ} {v : V} : FIPARecoversVN A y x ℓ v ↔ ∃ c ∈ tannerVarNeighbors A v,
      fipaMuVC A y ℓ v c = A c v * x v ∧ fipaMCV A y ℓ c v = x v := by rw [fipaRecoversVN_def]

/-- Characterization of `PaperLib.Matrix.FIPARecoversVN` for binary measurement matrices. -/
theorem fipaRecoversVN_iff_binary {A : Matrix C V ℝ} (hA : ∀ c v, A c v = 0 ∨ A c v = 1)
    (y : C → ℝ) (x : V → ℝ) (ℓ : ℕ) (v : V) : FIPARecoversVN A y x ℓ v ↔
      ∃ c ∈ tannerVarNeighbors A v, fipaMuVC A y ℓ v c = x v ∧ fipaMCV A y ℓ c v = x v := by
  rw [fipaRecoversVN_iff]; refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  have hne : A c v ≠ 0 := (mem_tannerVarNeighbors_iff A v c).mp hc
  rw [(hA c v).elim (fun h ↦ False.elim (hne h)) id, one_mul]

/-- FIPA reconstructed signal estimate $\hat{x}^{(\ell)}(v)$ over incident check nodes (and `0`
if `v` is isolated). -/
noncomputable def fipaEstimate (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (v : V) : ℝ :=
  if h : (tannerVarNeighbors A v).Nonempty then
    (tannerVarNeighbors A v).sup' h (fun c ↦ fipaMuVC A y ℓ v c / A c v) else 0

/-- Definitional expansion of `PaperLib.Matrix.fipaEstimate`. -/
theorem fipaEstimate_def (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (v : V) :
    fipaEstimate A y ℓ v = if h : (tannerVarNeighbors A v).Nonempty then
      (tannerVarNeighbors A v).sup' h (fun c ↦ fipaMuVC A y ℓ v c / A c v) else 0 := by rfl

/-- Evaluation of `PaperLib.Matrix.fipaEstimate` when `tannerVarNeighbors A v` is nonempty. -/
theorem fipaEstimate_of_nonempty (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) {v : V}
    (h : (tannerVarNeighbors A v).Nonempty) : fipaEstimate A y ℓ v =
      (tannerVarNeighbors A v).sup' h (fun c ↦ fipaMuVC A y ℓ v c / A c v) := by
  rw [fipaEstimate_def]; split_ifs; rfl

/-- Evaluation of `PaperLib.Matrix.fipaEstimate` when `tannerVarNeighbors A v` is empty. -/
theorem fipaEstimate_of_empty (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) {v : V}
    (h : ¬ (tannerVarNeighbors A v).Nonempty) : fipaEstimate A y ℓ v = 0 := by
  rw [fipaEstimate_def]; split_ifs; rfl

/-- Nonnegativity of `PaperLib.Matrix.fipaMuCV` at every iteration. -/
theorem fipaMuCV_nonneg (A : Matrix C V ℝ) (y : C → ℝ) (ℓ : ℕ) (c : C) (v : V) :
    0 ≤ fipaMuCV A y ℓ c v := by
  cases ℓ with
  | zero => exact le_rfl
  | succ ℓ => rw [fipaMuCV_succ_eq_ipaCVLower]; exact ipaCVLower_nonneg A y _ c v

/-- Nonnegativity of `PaperLib.Matrix.fipaMuVC` when `A` has nonnegative entries. -/
theorem fipaMuVC_nonneg {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ) (ℓ : ℕ)
    (v : V) (c : C) : 0 ≤ fipaMuVC A y ℓ v c := by
  cases ℓ with
  | zero => exact le_rfl
  | succ ℓ =>
    rw [fipaMuVC_succ_eq_ipaVCLower]; exact ipaVCLower_nonneg hA (fipaMuCV_nonneg A y ℓ) v c

private theorem fipa_soundness_aux {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) : (∀ c v, fipaMuCV A (A *ᵥ x) ℓ c v ≤ x v) ∧
      (∀ c v, c ∈ tannerVarNeighbors A v → x v ≤ fipaMCV A (A *ᵥ x) ℓ c v) := by
  induction ℓ with
  | zero =>
    refine ⟨fun _ v ↦ hx v, fun c v hc ↦ ?_⟩
    rw [fipaMCV_zero]
    have hv : v ∈ tannerChkNeighbors A c :=
      (mem_tannerVarNeighbors_iff_mem_tannerChkNeighbors A c v).mp hc
    have hpos : 0 < A c v :=
      lt_of_le_of_ne (hA c v) (Ne.symm ((mem_tannerVarNeighbors_iff A v c).mp hc))
    rw [mulVec_eq_add_sum_erase_tannerChkNeighbors A x hv, le_div_iff₀ hpos,
      mul_comm (x v) (A c v)]
    have hsum : 0 ≤ ∑ v' ∈ (tannerChkNeighbors A c).erase v, A c v' * x v' :=
      Finset.sum_nonneg fun v' _ ↦ mul_nonneg (hA c v') (hx v')
    linarith
  | succ ℓ ih =>
    refine ⟨fun c v ↦ ?_, fun c v hc ↦ ?_⟩
    · rw [fipaMuCV_succ_eq_ipaCVLower]; exact ipaCVLower_le_signal hA hx ih.2 c v
    · rw [fipaMCV_succ_eq_ipaCVUpper]; exact signal_le_ipaCVUpper hA hx ih.1 hc

/-- Lower-bound soundness of `PaperLib.Matrix.fipaMuCV` for nonnegative `A` and `x`. -/
theorem fipaMuCV_le_signal {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) (c : C) (v : V) :
    fipaMuCV A (A *ᵥ x) ℓ c v ≤ x v := (fipa_soundness_aux hA hx ℓ).1 c v

/-- Upper-bound soundness of `PaperLib.Matrix.fipaMCV` on Tanner graph edges. -/
theorem signal_le_fipaMCV {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) {c : C} {v : V} (hc : c ∈ tannerVarNeighbors A v) :
    x v ≤ fipaMCV A (A *ᵥ x) ℓ c v := (fipa_soundness_aux hA hx ℓ).2 c v hc

/-- Lower-bound soundness of `PaperLib.Matrix.fipaMuVC` against `A c v * x v`. -/
theorem fipaMuVC_le_mul_signal {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) (v : V) (c : C) :
    fipaMuVC A (A *ᵥ x) ℓ v c ≤ A c v * x v := by
  cases ℓ with
  | zero => exact mul_nonneg (hA c v) (hx v)
  | succ ℓ =>
    rw [fipaMuVC_succ_eq_ipaVCLower]
    exact ipaVCLower_le_mul_signal hA hx (fipaMuCV_le_signal hA hx ℓ) v c

/-- Upper-bound soundness of `PaperLib.Matrix.fipaMVC` against `A c v * x v` at non-isolated
nodes. -/
theorem mul_signal_le_fipaMVC {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) {v : V} (h : (tannerVarNeighbors A v).Nonempty) (c : C) :
    A c v * x v ≤ fipaMVC A (A *ᵥ x) (ℓ + 1) v c := by
  rw [fipaMVC_succ_eq_ipaVCUpper]
  exact mul_signal_le_ipaVCUpper hA (fun _ _ hc ↦ signal_le_fipaMCV hA hx ℓ hc) h c

/-- Nonnegativity of `PaperLib.Matrix.fipaEstimate` for nonnegative measurement matrices. -/
theorem fipaEstimate_nonneg {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    (ℓ : ℕ) (v : V) : 0 ≤ fipaEstimate A y ℓ v := by
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [fipaEstimate_of_nonempty A y ℓ h]; obtain ⟨c, hc⟩ := h
    exact le_trans (div_nonneg (fipaMuVC_nonneg hA y ℓ v c) (hA c v))
      (Finset.le_sup' (fun c' ↦ fipaMuVC A y ℓ v c' / A c' v) hc)
  · rw [fipaEstimate_of_empty A y ℓ h]

/-- Soundness of `PaperLib.Matrix.fipaEstimate`: the estimate never exceeds the true signal
`x v`. -/
theorem fipaEstimate_le_signal {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) (v : V) : fipaEstimate A (A *ᵥ x) ℓ v ≤ x v := by
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [fipaEstimate_of_nonempty A (A *ᵥ x) ℓ h]
    refine Finset.sup'_le h _ fun c hc ↦ ?_
    have hpos : 0 < A c v :=
      lt_of_le_of_ne (hA c v) (Ne.symm ((mem_tannerVarNeighbors_iff A v c).mp hc))
    rw [div_le_iff₀ hpos, mul_comm (x v) (A c v)]; exact fipaMuVC_le_mul_signal hA hx ℓ v c
  · rw [fipaEstimate_of_empty A (A *ᵥ x) ℓ h]; exact hx v

/-- Exact reconstruction of `x v` by `PaperLib.Matrix.fipaEstimate` whenever `FIPARecoversVN`
holds. -/
theorem fipaEstimate_eq_signal_of_fipaRecoversVN {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {ℓ : ℕ} {v : V}
    (hrec : FIPARecoversVN A (A *ᵥ x) x ℓ v) : fipaEstimate A (A *ᵥ x) ℓ v = x v := by
  obtain ⟨c, hc, hmu, _⟩ := (fipaRecoversVN_iff).mp hrec
  refine le_antisymm (fipaEstimate_le_signal hA hx ℓ v) ?_
  rw [fipaEstimate_of_nonempty A (A *ᵥ x) ℓ ⟨c, hc⟩]
  have hne : A c v ≠ 0 := (mem_tannerVarNeighbors_iff A v c).mp hc
  have hdiv : fipaMuVC A (A *ᵥ x) ℓ v c / A c v = x v := by
    rw [hmu, mul_div_cancel_left₀ (x v) hne]
  rw [← hdiv]; exact Finset.le_sup' (fun c' ↦ fipaMuVC A (A *ᵥ x) ℓ v c' / A c' v) hc

private theorem fipa_mono_iter_aux {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    (ℓ : ℕ) : (∀ c v, fipaMuCV A y ℓ c v ≤ fipaMuCV A y (ℓ + 1) c v) ∧
      (∀ c v, fipaMCV A y (ℓ + 1) c v ≤ fipaMCV A y ℓ c v) := by
  induction ℓ with
  | zero =>
    refine ⟨fun c v ↦ fipaMuCV_nonneg A y 1 c v, fun c v ↦ ?_⟩
    rw [fipaMCV_succ_eq_ipaCVUpper, fipaMCV_zero]
    exact ipaCVUpper_le_div_of_nonneg hA y (fipaMuCV_nonneg A y 0) c v
  | succ ℓ ih =>
    refine ⟨fun c v ↦ ?_, fun c v ↦ ?_⟩
    · rw [fipaMuCV_succ_eq_ipaCVLower, fipaMuCV_succ_eq_ipaCVLower]
      exact ipaCVLower_anti hA y ih.2 c v
    · rw [fipaMCV_succ_eq_ipaCVUpper, fipaMCV_succ_eq_ipaCVUpper]
      exact ipaCVUpper_anti hA y ih.1 c v

/-- Monotonicity of `PaperLib.Matrix.fipaMuCV` in the iteration counter `ℓ`. -/
theorem fipaMuCV_mono_iter {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    (ℓ : ℕ) (c : C) (v : V) : fipaMuCV A y ℓ c v ≤ fipaMuCV A y (ℓ + 1) c v :=
  (fipa_mono_iter_aux hA y ℓ).1 c v

/-- Antitonicity of `PaperLib.Matrix.fipaMCV` in the iteration counter `ℓ`. -/
theorem fipaMCV_anti_iter {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    (ℓ : ℕ) (c : C) (v : V) : fipaMCV A y (ℓ + 1) c v ≤ fipaMCV A y ℓ c v :=
  (fipa_mono_iter_aux hA y ℓ).2 c v

/-- Monotonicity of `PaperLib.Matrix.fipaMuVC` in the iteration counter `ℓ`. -/
theorem fipaMuVC_mono_iter {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    (ℓ : ℕ) (v : V) (c : C) : fipaMuVC A y ℓ v c ≤ fipaMuVC A y (ℓ + 1) v c := by
  cases ℓ with
  | zero => exact fipaMuVC_nonneg hA y 1 v c
  | succ ℓ =>
    rw [fipaMuVC_succ_eq_ipaVCLower, fipaMuVC_succ_eq_ipaVCLower]
    exact ipaVCLower_mono hA (fipaMuCV_mono_iter hA y ℓ) v c

/-- Antitonicity of `PaperLib.Matrix.fipaMVC` in the iteration counter `ℓ ≥ 1`. -/
theorem fipaMVC_anti_iter {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : V) (c : C) :
    fipaMVC A y (ℓ + 1) v c ≤ fipaMVC A y ℓ v c := by
  rcases ℓ with _ | k
  · omega
  · rw [fipaMVC_succ_eq_ipaVCUpper, fipaMVC_succ_eq_ipaVCUpper]
    exact ipaVCUpper_mono hA (fipaMCV_anti_iter hA y k) v c

/-- Monotonicity of `PaperLib.Matrix.fipaEstimate` in the iteration counter `ℓ`. -/
theorem fipaEstimate_mono_iter {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) (y : C → ℝ)
    (ℓ : ℕ) (v : V) : fipaEstimate A y ℓ v ≤ fipaEstimate A y (ℓ + 1) v := by
  by_cases h : (tannerVarNeighbors A v).Nonempty
  · rw [fipaEstimate_of_nonempty A y ℓ h, fipaEstimate_of_nonempty A y (ℓ + 1) h]
    exact Finset.sup'_le h _ fun c hc ↦ le_trans
      (div_le_div_of_nonneg_right (fipaMuVC_mono_iter hA y ℓ v c) (hA c v))
      (Finset.le_sup' (fun c' ↦ fipaMuVC A y (ℓ + 1) v c' / A c' v) hc)
  · rw [fipaEstimate_of_empty A y ℓ h, fipaEstimate_of_empty A y (ℓ + 1) h]

/-- Persistence of FIPA variable-node recovery across single iteration steps. -/
theorem fipaRecoversVN_mono_iter {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {ℓ : ℕ} {v : V} (hrec : FIPARecoversVN A (A *ᵥ x) x ℓ v) :
    FIPARecoversVN A (A *ᵥ x) x (ℓ + 1) v := by
  obtain ⟨c, hc, hmu, hm⟩ := (fipaRecoversVN_iff).mp hrec
  refine (fipaRecoversVN_iff).mpr ⟨c, hc, ?_, ?_⟩
  · exact le_antisymm (fipaMuVC_le_mul_signal hA hx (ℓ + 1) v c)
      (hmu ▸ fipaMuVC_mono_iter hA (A *ᵥ x) ℓ v c)
  · exact le_antisymm (hm ▸ fipaMCV_anti_iter hA (A *ᵥ x) ℓ c v)
      (signal_le_fipaMCV hA hx (ℓ + 1) hc)

/-- Persistence of FIPA variable-node recovery across arbitrary iteration advances `ℓ₁ ≤ ℓ₂`. -/
theorem fipaRecoversVN_le {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) {v : V}
    (hrec : FIPARecoversVN A (A *ᵥ x) x ℓ₁ v) : FIPARecoversVN A (A *ᵥ x) x ℓ₂ v := by
  induction hℓ with
  | refl => exact hrec
  | step _ ih => exact fipaRecoversVN_mono_iter hA hx ih

/-- Normalized variable-to-check lower bound never exceeds the check-to-variable upper bound on
any Tanner graph edge. -/
theorem fipaMuVC_div_le_fipaMCV {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) {c : C} {v : V} (hc : c ∈ tannerVarNeighbors A v) :
    fipaMuVC A (A *ᵥ x) ℓ v c / A c v ≤ fipaMCV A (A *ᵥ x) ℓ c v := by
  have hpos : 0 < A c v :=
    lt_of_le_of_ne (hA c v) (Ne.symm ((mem_tannerVarNeighbors_iff A v c).mp hc))
  have hlo : fipaMuVC A (A *ᵥ x) ℓ v c / A c v ≤ x v := by
    rw [div_le_iff₀ hpos, mul_comm (x v) (A c v)]; exact fipaMuVC_le_mul_signal hA hx ℓ v c
  exact le_trans hlo (signal_le_fipaMCV hA hx ℓ hc)

/-- Exact per-edge FIPA stopping criterion: equality of `fipaMuVC / A c v` and `fipaMCV` at an
incident edge is equivalent to exact recovery of `A c v * x v` and `x v` along that edge. -/
theorem fipaMuVC_div_eq_fipaMCV_iff_recovers {A : Matrix C V ℝ} (hA : ∀ c v, 0 ≤ A c v)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (ℓ : ℕ) {c : C} {v : V}
    (hc : c ∈ tannerVarNeighbors A v) :
    fipaMuVC A (A *ᵥ x) ℓ v c / A c v = fipaMCV A (A *ᵥ x) ℓ c v ↔
      fipaMuVC A (A *ᵥ x) ℓ v c = A c v * x v ∧ fipaMCV A (A *ᵥ x) ℓ c v = x v := by
  have hpos : 0 < A c v :=
    lt_of_le_of_ne (hA c v) (Ne.symm ((mem_tannerVarNeighbors_iff A v c).mp hc))
  constructor
  · intro heq
    have hlo : fipaMuVC A (A *ᵥ x) ℓ v c / A c v ≤ x v := by
      rw [div_le_iff₀ hpos, mul_comm (x v) (A c v)]; exact fipaMuVC_le_mul_signal hA hx ℓ v c
    have hmu_div : fipaMuVC A (A *ᵥ x) ℓ v c / A c v = x v :=
      le_antisymm hlo (heq.symm ▸ signal_le_fipaMCV hA hx ℓ hc)
    have hmu : fipaMuVC A (A *ᵥ x) ℓ v c = A c v * x v := by
      rw [mul_comm, ← hmu_div, div_mul_cancel₀ _ hpos.ne']
    exact ⟨hmu, heq.symm.trans hmu_div⟩
  · rintro ⟨hmu, hm⟩; rw [hmu, hm, mul_div_cancel_left₀ (x v) hpos.ne']

end FIPA

section Witnesses

private def witnessChainTwoByTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then 0 else 1

private def witnessSignalTwo : Fin 2 → ℝ := ![1, 0]

private def witnessAllOnesTwoByThree : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1

private def witnessSignalThree : Fin 3 → ℝ := ![1, 1, 0]

private lemma witnessChainTwoByTwo_nonneg (c v : Fin 2) : 0 ≤ witnessChainTwoByTwo c v := by
  fin_cases c <;> fin_cases v <;> simp [witnessChainTwoByTwo]

private lemma witnessSignalTwo_nonneg (v : Fin 2) : 0 ≤ witnessSignalTwo v := by
  fin_cases v <;> simp [witnessSignalTwo]

private lemma witnessChainTwoByTwo_mulVec (c : Fin 2) :
    (witnessChainTwoByTwo *ᵥ witnessSignalTwo) c = 1 := by
  fin_cases c <;>
    simp [witnessChainTwoByTwo, witnessSignalTwo, mulVec, dotProduct, Fin.sum_univ_two]

private lemma witnessChainTwoByTwo_var0 :
    tannerVarNeighbors witnessChainTwoByTwo 0 = Finset.univ := by
  ext c; fin_cases c <;> simp [witnessChainTwoByTwo]

private lemma witnessChainTwoByTwo_chk0 :
    tannerChkNeighbors witnessChainTwoByTwo 0 = {0} := by
  ext v; fin_cases v <;> simp [witnessChainTwoByTwo]

private lemma witnessChainTwoByTwo_chk1 :
    tannerChkNeighbors witnessChainTwoByTwo 1 = Finset.univ := by
  ext v; fin_cases v <;> simp [witnessChainTwoByTwo]

private lemma witnessChainTwoByTwo_fipaMuCV_one_0_0 :
    fipaMuCV witnessChainTwoByTwo (witnessChainTwoByTwo *ᵥ witnessSignalTwo) 1 0 0 = 1 := by
  rw [fipaMuCV_succ, fipaRawMuCV_succ]
  have herase : (tannerChkNeighbors witnessChainTwoByTwo 0).erase 0 = ∅ := by
    rw [witnessChainTwoByTwo_chk0, Finset.erase_singleton]
  rw [herase, Finset.sum_empty, sub_zero, witnessChainTwoByTwo_mulVec]
  simp [witnessChainTwoByTwo]

private lemma witnessAllOnesTwoByThree_var (v : Fin 3) :
    tannerVarNeighbors witnessAllOnesTwoByThree v = Finset.univ := by
  ext c; simp [witnessAllOnesTwoByThree]

private lemma witnessAllOnesTwoByThree_chk (c : Fin 2) :
    tannerChkNeighbors witnessAllOnesTwoByThree c = Finset.univ := by
  ext v; simp [witnessAllOnesTwoByThree]

private lemma witnessAllOnesTwoByThree_mulVec (c : Fin 2) :
    (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) c = 2 := by
  fin_cases c <;>
    simp [witnessAllOnesTwoByThree, witnessSignalThree, mulVec, dotProduct, Fin.sum_univ_three]
  all_goals norm_num

private lemma witnessAllOnesTwoByThree_fixed (ℓ : ℕ) :
    (∀ c v, fipaMuCV witnessAllOnesTwoByThree
        (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) ℓ c v = 0) ∧
      (∀ c v, fipaMCV witnessAllOnesTwoByThree
        (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) ℓ c v = 2) := by
  induction ℓ with
  | zero =>
    refine ⟨fun _ _ ↦ rfl, fun c v ↦ ?_⟩
    rw [fipaMCV_zero, witnessAllOnesTwoByThree_mulVec]; simp [witnessAllOnesTwoByThree]
  | succ ℓ ih =>
    have hne : ∀ v', (tannerVarNeighbors witnessAllOnesTwoByThree v').Nonempty := fun v' ↦ by
      rw [witnessAllOnesTwoByThree_var]; exact ⟨0, Finset.mem_univ 0⟩
    have hmem : ∀ v', (0 : Fin 2) ∈ tannerVarNeighbors witnessAllOnesTwoByThree v' := fun v' ↦ by
      rw [witnessAllOnesTwoByThree_var]; exact Finset.mem_univ 0
    have hMVC : ∀ v' c, fipaMVC witnessAllOnesTwoByThree
        (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) (ℓ + 1) v' c = 2 := by
      intro v' c; rw [fipaMVC_succ_of_nonempty _ _ _ (hne v')]
      have hinf : (tannerVarNeighbors witnessAllOnesTwoByThree v').inf' (hne v')
          (fun c' ↦ fipaMCV witnessAllOnesTwoByThree
            (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) ℓ c' v') = 2 :=
        le_antisymm ((Finset.inf'_le _ (hmem v')).trans_eq (ih.2 0 v'))
          (Finset.le_inf' (hne v') _ fun c' _ ↦ (ih.2 c' v').ge)
      rw [hinf]; simp [witnessAllOnesTwoByThree]
    have hMuVC : ∀ v' c, fipaMuVC witnessAllOnesTwoByThree
        (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) (ℓ + 1) v' c = 0 := by
      intro v' c; rw [fipaMuVC_succ_of_nonempty _ _ _ (hne v')]
      have hsup : (tannerVarNeighbors witnessAllOnesTwoByThree v').sup' (hne v')
          (fun c' ↦ fipaMuCV witnessAllOnesTwoByThree
            (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) ℓ c' v') = 0 :=
        le_antisymm (Finset.sup'_le (hne v') _ fun c' _ ↦ (ih.1 c' v').le)
          ((ih.1 0 v').symm.le.trans (Finset.le_sup' (fun c' ↦ fipaMuCV witnessAllOnesTwoByThree
            (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) ℓ c' v') (hmem v')))
      rw [hsup, zero_mul]
    refine ⟨fun c v ↦ ?_, fun c v ↦ ?_⟩
    · rw [fipaMuCV_succ, fipaRawMuCV_succ]
      have hsum : ∑ v' ∈ (tannerChkNeighbors witnessAllOnesTwoByThree c).erase v,
          fipaMVC witnessAllOnesTwoByThree
            (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) (ℓ + 1) v' c = 4 := by
        rw [witnessAllOnesTwoByThree_chk]; simp_rw [hMVC]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; norm_num
      rw [hsum, witnessAllOnesTwoByThree_mulVec]; norm_num [witnessAllOnesTwoByThree]
    · rw [fipaMCV_succ]
      have hsum : ∑ v' ∈ (tannerChkNeighbors witnessAllOnesTwoByThree c).erase v,
          fipaMuVC witnessAllOnesTwoByThree
            (witnessAllOnesTwoByThree *ᵥ witnessSignalThree) (ℓ + 1) v' c = 0 :=
        Finset.sum_eq_zero fun v' _ ↦ hMuVC v' c
      rw [hsum, witnessAllOnesTwoByThree_mulVec]; simp [witnessAllOnesTwoByThree]

/-- Concrete recovery and stopping-set witnesses for FIPA:
(1) On the $2 \times 2$ lower-triangular binary matrix $H_1$ and `1`-sparse binary signal
`x₁ = ![1, 0]` (an $\ell_0$-minimizer for `(H₁, H₁ *ᵥ x₁)`), FIPA fails to recover variable `0` at
iteration `1` and recovers every variable with exact `fipaEstimate` at iteration `2`;
(2) On the $2 \times 3$ all-ones matrix $H_2$ and `2`-sparse binary signal `x₂ = ![1, 1, 0]`, FIPA
fails to recover any variable node at every iteration `ℓ`. -/
private theorem exists_fipa_recovery_and_stopping_witness :
    ∃ (H₁ : Matrix (Fin 2) (Fin 2) ℝ) (x₁ : Fin 2 → ℝ)
      (H₂ : Matrix (Fin 2) (Fin 3) ℝ) (x₂ : Fin 3 → ℝ),
      (∀ c v, H₁ c v = 0 ∨ H₁ c v = 1) ∧ (∀ v, x₁ v = 0 ∨ x₁ v = 1) ∧
      IsL0Minimizer H₁ (H₁ *ᵥ x₁) x₁ ∧ IsSparseVec 1 x₁ ∧
      ¬ FIPARecoversVN H₁ (H₁ *ᵥ x₁) x₁ 1 0 ∧
      (∀ v, FIPARecoversVN H₁ (H₁ *ᵥ x₁) x₁ 2 v ∧ fipaEstimate H₁ (H₁ *ᵥ x₁) 2 v = x₁ v) ∧
      (∀ c v, H₂ c v = 0 ∨ H₂ c v = 1) ∧ (∀ v, x₂ v = 0 ∨ x₂ v = 1) ∧
      IsSparseVec 2 x₂ ∧ (∀ ℓ v, ¬ FIPARecoversVN H₂ (H₂ *ᵥ x₂) x₂ ℓ v) := by
  refine ⟨witnessChainTwoByTwo, witnessSignalTwo,
    witnessAllOnesTwoByThree, witnessSignalThree, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c v; fin_cases c <;> fin_cases v <;> simp [witnessChainTwoByTwo]
  · intro v; fin_cases v <;> simp [witnessSignalTwo]
  · refine ⟨rfl, fun z hz ↦ ?_⟩
    have hz0 : z 0 = 1 := by
      have h0 := congrFun hz 0; rw [witnessChainTwoByTwo_mulVec 0] at h0
      simpa [witnessChainTwoByTwo, mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hz1 : z 1 = 0 := by
      have h1 := congrFun hz 1; rw [witnessChainTwoByTwo_mulVec 1] at h1
      have h1' : z 0 + z 1 = 1 := by
        simpa [witnessChainTwoByTwo, mulVec, dotProduct, Fin.sum_univ_two] using h1
      linarith
    have hzx : z = witnessSignalTwo := by ext v; fin_cases v <;> simp [witnessSignalTwo, hz0, hz1]
    rw [hzx]
  · refine isSparseVec_iff.mpr ⟨{0}, by simp, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd (Finset.mem_singleton_self 0) hj
    · simp [witnessSignalTwo]
  · intro hrec; obtain ⟨c, _, hmu, _⟩ := (fipaRecoversVN_iff).mp hrec
    rw [fipaMuVC_one] at hmu
    have hc1 : witnessChainTwoByTwo c 0 = 1 := by fin_cases c <;> simp [witnessChainTwoByTwo]
    simp [hc1, witnessSignalTwo] at hmu
  · intro v
    have hne0 : (tannerVarNeighbors witnessChainTwoByTwo 0).Nonempty := by
      rw [witnessChainTwoByTwo_var0]; exact ⟨0, Finset.mem_univ 0⟩
    have hc0 : (0 : Fin 2) ∈ tannerVarNeighbors witnessChainTwoByTwo 0 := by
      rw [witnessChainTwoByTwo_var0]; exact Finset.mem_univ 0
    have h10 : witnessChainTwoByTwo 1 0 = 1 := by simp [witnessChainTwoByTwo]
    have h00 : witnessChainTwoByTwo 0 0 = 1 := by simp [witnessChainTwoByTwo]
    have h11 : witnessChainTwoByTwo 1 1 = 1 := by simp [witnessChainTwoByTwo]
    have hx0 : witnessSignalTwo 0 = 1 := rfl
    have hx1 : witnessSignalTwo 1 = 0 := rfl
    have hmu2_01 : fipaMuVC witnessChainTwoByTwo
        (witnessChainTwoByTwo *ᵥ witnessSignalTwo) 2 0 1 = 1 := by
      refine le_antisymm ?_ ?_
      · have hle := fipaMuVC_le_mul_signal
          witnessChainTwoByTwo_nonneg witnessSignalTwo_nonneg 2 0 1
        rwa [h10, hx0, mul_one] at hle
      · rw [fipaMuVC_succ_of_nonempty _ _ _ hne0, h10, mul_one]
        exact witnessChainTwoByTwo_fipaMuCV_one_0_0.symm.le.trans (Finset.le_sup' (fun c' ↦
          fipaMuCV witnessChainTwoByTwo (witnessChainTwoByTwo *ᵥ witnessSignalTwo) 1 c' 0) hc0)
    have hrec_v : FIPARecoversVN witnessChainTwoByTwo
        (witnessChainTwoByTwo *ᵥ witnessSignalTwo) witnessSignalTwo 2 v := by
      fin_cases v <;> dsimp
      · refine (fipaRecoversVN_iff).mpr ⟨0, hc0, ?_, ?_⟩
        · refine le_antisymm (fipaMuVC_le_mul_signal
              witnessChainTwoByTwo_nonneg witnessSignalTwo_nonneg 2 0 0) ?_
          rw [fipaMuVC_succ_of_nonempty _ _ _ hne0, h00, mul_one, hx0, mul_one]
          exact witnessChainTwoByTwo_fipaMuCV_one_0_0.symm.le.trans (Finset.le_sup' (fun c' ↦
            fipaMuCV witnessChainTwoByTwo (witnessChainTwoByTwo *ᵥ witnessSignalTwo) 1 c' 0) hc0)
        · rw [fipaMCV_succ]
          have herase : (tannerChkNeighbors witnessChainTwoByTwo 0).erase 0 = ∅ := by
            rw [witnessChainTwoByTwo_chk0, Finset.erase_singleton]
          rw [herase, Finset.sum_empty, sub_zero, witnessChainTwoByTwo_mulVec, h00, hx0, div_one]
      · refine (fipaRecoversVN_iff).mpr ⟨1, by simp [witnessChainTwoByTwo], ?_, ?_⟩
        · refine le_antisymm (fipaMuVC_le_mul_signal
              witnessChainTwoByTwo_nonneg witnessSignalTwo_nonneg 2 1 1) ?_
          rw [h11, hx1, mul_zero]; exact fipaMuVC_nonneg witnessChainTwoByTwo_nonneg _ 2 1 1
        · rw [fipaMCV_succ]
          have herase : (tannerChkNeighbors witnessChainTwoByTwo 1).erase 1 = {0} := by
            rw [witnessChainTwoByTwo_chk1]; ext u; fin_cases u <;> simp
          rw [herase, Finset.sum_singleton, witnessChainTwoByTwo_mulVec 1, hmu2_01,
            h11, hx1, sub_self, zero_div]
    exact ⟨hrec_v, fipaEstimate_eq_signal_of_fipaRecoversVN
      witnessChainTwoByTwo_nonneg witnessSignalTwo_nonneg hrec_v⟩
  · intro _ _; exact Or.inr rfl
  · intro v; fin_cases v <;> simp [witnessSignalThree]
  · refine isSparseVec_iff.mpr ⟨{0, 1}, by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hj
    · exact absurd (by simp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hj
    · simp [witnessSignalThree]
  · intro ℓ v hrec
    obtain ⟨c, _, _, hm⟩ := (fipaRecoversVN_iff).mp hrec
    rw [(witnessAllOnesTwoByThree_fixed ℓ).2 c v] at hm
    fin_cases v <;> norm_num [witnessSignalThree] at hm

end Witnesses

end PaperLib.Matrix
