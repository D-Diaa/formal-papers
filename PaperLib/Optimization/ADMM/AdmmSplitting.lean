/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Quadratic-Composite Variable Splitting, Augmented Lagrangian Saddle Points, and ADMM Convergence

Variable splitting, Augmented Lagrangian saddle points, KKT equivalences, Fenchel–Rockafellar
multiplier existence, and ADMM convergence for
$\min_{x \in \mathbb{R}^N} \{\frac{\mu}{2}\|A x - b\|_2^2 + G(L x)\}$
($A \in \mathbb{R}^{n \times N}$, $L \in \mathbb{R}^{M \times N}$, $b \in \mathbb{R}^n$,
$G \colon \mathbb{R}^M \to \overline{\mathbb{R}}$, $\mu, \beta > 0$) on plain triples
`(N → ℝ) × (M → ℝ) × (M → ℝ)` reusing `TauCeti.subdifferential`, `TauCeti.proximalMap`,
`Matrix.vecL2NormSq`, and `TauCeti.HasFenchelQualification.subdifferential_add_comp_eq`.

## Main declarations

* **Splitting & Augmented Lagrangian**: `dotPairing`, `admmCompositeObj`, `admmSplitObj`,
  `IsSplitConstrainedMin`, `isSplitConstrainedMin_iff`, `augLagrangian`, `IsAugLagSaddlePoint`.
* **Saddle points, KKT & existence**: `IsAugLagSaddlePoint.eq_mulVec`,
  `IsAugLagSaddlePoint.augLagrangian_eq_admmCompositeObj`,
  `IsAugLagSaddlePoint.isSplitConstrainedMin`, `IsAugLagSaddlePoint.admmCompositeObj_le`,
  `IsAugLagSaddlePoint.normal_eq`, `IsAugLagSaddlePoint.mem_subdifferential`,
  `isAugLagSaddlePoint_of_kkt`, `isAugLagSaddlePoint_iff_kkt`,
  `exists_isAugLagSaddlePoint_of_bounded_nhds`, `exists_isAugLagSaddlePoint`.
* **ADMM & fixed points**: `admmAuxV`, `admmAuxQ`, `admmXNormal`, `admmXNormal_isHermitian`,
  `admmXNormal_posDef`, `admmStepX`, `admmStepT`, `admmStepLam`, `admmStep`,
  `admmXNormal_mulVec_admmStepX`, `augLagrangian_eq_x_quad_add`,
  `isMin_augLagrangian_x_iff_eq_admmStepX`, `augLagrangian_eq_t_prox_add`,
  `isMin_augLagrangian_t_iff_eq_admmStepT`, `admmStepLam_mem_subdifferential`,
  `admmStep_normal_residual_eq`, `admmStep_eq_self_iff_isAugLagSaddlePoint`,
  `admmCompositeObj_le_of_admmStep_eq_self`.
* **Fejér convergence & witnesses**: `admmLyapunov`, `admmLyapunov_nonneg`,
  `admmLyapunov_eq_zero_iff`, `admmLyapunov_admmStep_add_le`,
  `admmLyapunov_admmStep_add_residuals_le`, `antitone_admmLyapunov_iterate`,
  `sum_admmStep_residuals_le`, `summable_admmStep_residuals`, `summable_admmStep_residuals_succ`,
  `tendsto_admmStep_primal_residual_zero`, `tendsto_admmStep_dual_step_zero`,
  `tendsto_admmStep_fidelity_diff_zero`, `exists_isSplitConstrainedMin_fin2`,
  `exists_not_isSplitConstrainedMin_fin2`, `exists_isAugLagSaddlePoint_fin2`,
  `exists_not_isAugLagSaddlePoint_fin2`.
-/

@[expose] public section
noncomputable section

open Filter Matrix Set Topology
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def vecL2NormSq_eq_zero_iff vecL2NormSq_neg
  vecL2NormSq_nonneg vecL2NormSq_smul vecL2NormSq_zero)
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### Private algebraic and Euclidean helpers -/

section PrivateHelpers
private lemma vecL2NormSq_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2NormSq v = dotProduct v v := by simp only [vecL2NormSq_def, dotProduct, sq]

private lemma vecL2NormSq_add {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2NormSq (u + v) = vecL2NormSq u + 2 * dotProduct u v + vecL2NormSq v := by
  simp only [vecL2NormSq_def, Pi.add_apply, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecL2NormSq_sub {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2NormSq (u - v) = vecL2NormSq u - 2 * dotProduct u v + vecL2NormSq v := by
  simpa only [← sub_eq_add_neg, dotProduct_neg, vecL2NormSq_neg, mul_neg, sub_eq_add_neg] using
    vecL2NormSq_add u (-v)

private lemma dot_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (u : m → ℝ) (v : n → ℝ) : dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_mulVec]

private lemma vecL2NormSq_mulVec_add_smul_sub {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x d : n → ℝ) (b : m → ℝ) (ε : ℝ) :
    vecL2NormSq (A *ᵥ (x + ε • d) - b) = vecL2NormSq (A *ᵥ x - b) +
      2 * ε * dotProduct (Aᵀ *ᵥ (A *ᵥ x - b)) d + ε ^ 2 * vecL2NormSq (A *ᵥ d) := by
  rw [show A *ᵥ (x + ε • d) - b = (A *ᵥ x - b) + ε • (A *ᵥ d) by
      rw [mulVec_add, mulVec_smul, sub_add_eq_add_sub],
    vecL2NormSq_add, dotProduct_smul, smul_eq_mul, vecL2NormSq_smul, ← dot_transpose_mulVec]; ring

private lemma complete_square_dot {M : Type*} [Fintype M] {β : ℝ} (hβ : β ≠ 0) (u lam : M → ℝ) :
    -dotProduct lam u + (β / 2) * vecL2NormSq u =
      (β / 2) * vecL2NormSq (u - β⁻¹ • lam) - (1 / (2 * β)) * vecL2NormSq lam := by
  simp only [vecL2NormSq_def, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hβ]; ring

private lemma eq_zero_of_quad_le {n N M : Type*} [Fintype n] [Fintype N] [Fintype M]
    {A : Matrix n N ℝ} {L : Matrix M N ℝ} {b : n → ℝ} {μ : ℝ} {x : N → ℝ} {lam : M → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, (μ / 2) * vecL2NormSq (A *ᵥ x - b) ≤
      (μ / 2) * vecL2NormSq (A *ᵥ (x + ε • (μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam)) - b) +
      ε * dotProduct (Lᵀ *ᵥ lam) (μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam) + ε ^ 2 * c) :
    μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam = 0 := by
  let g := μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam
  suffices h0 : dotProduct g g = 0 from vecL2NormSq_eq_zero_iff.mp ((vecL2NormSq_eq_dot g).trans h0)
  have hq : ∀ ε : ℝ, 0 ≤ ε * dotProduct g g + ε ^ 2 * ((μ / 2) * vecL2NormSq (A *ᵥ g) + c) :=
    fun ε ↦ by
      have hε := h ε; rw [vecL2NormSq_mulVec_add_smul_sub] at hε
      have : dotProduct g g = μ * dotProduct (Aᵀ *ᵥ (A *ᵥ x - b)) g + dotProduct (Lᵀ *ᵥ lam) g :=
        by dsimp only [g]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [this]; linarith
  by_contra ha; set a := dotProduct g g; set d := (μ / 2) * vecL2NormSq (A *ᵥ g) + c
  let t : ℝ := |a| / (2 * (|d| + 1)); have ht : 0 < t := div_pos (abs_pos.mpr ha) (by positivity)
  have h1 := nonneg_of_mul_nonneg_right (show 0 ≤ t * (a + t * d) by linear_combination hq t) ht
  have h2 := nonneg_of_mul_nonneg_right (show 0 ≤ t * (-a + t * d) by linear_combination hq (-t)) ht
  have habs : |a| ≤ t * |d| :=
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans (mul_le_mul_of_nonneg_left (le_abs_self d) ht.le)
  have : 2 * (|d| + 1) * (t * |d|) = |a| * |d| := by dsimp only [t]; field_simp
  nlinarith [abs_pos.mpr ha, abs_nonneg d]

private lemma inner_toLp_eq_dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫ = dotProduct u v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma sum_range_le_div_of_step {f V : ℕ → ℝ} {c v0 : ℝ} (hc : 0 < c) (hV0 : V 0 ≤ v0)
    (hVK : ∀ k, 0 ≤ V k) (hstep : ∀ k, V (k + 1) + c * f k ≤ V k) (K : ℕ) :
    ∑ k ∈ Finset.range K, f k ≤ v0 / c := by
  have htel : ∑ k ∈ Finset.range K, c * f k ≤ V 0 - V K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ]; linarith only [ih, hstep K]
  rw [← Finset.mul_sum] at htel; rw [le_div_iff₀ hc, mul_comm]; linarith only [htel, hV0, hVK K]

private lemma sum_iterate_shift_le_div {S : Type*} (T : S → S) (V : S → ℝ) (f : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (hVnn : ∀ s, 0 ≤ V s) (s₀ : S) (h01 : V (T s₀) ≤ V s₀)
    (hstep : ∀ k, V (T^[k + 2] s₀) + c * f k ≤ V (T^[k + 1] s₀)) (K : ℕ) :
    ∑ k ∈ Finset.range K, f k ≤ V s₀ / c :=
  sum_range_le_div_of_step (V := fun k ↦ V (T^[k + 1] s₀)) hc
    (by simpa only [Nat.zero_add, Function.iterate_one] using h01) (fun _ ↦ hVnn _) hstep K

private lemma isProper_euclidLift {M : Type*} {G : (M → ℝ) → EReal} (hG : TauCeti.IsProper G) :
    TauCeti.IsProper (fun z : EuclideanSpace ℝ M ↦ G z.ofLp) :=
  TauCeti.isProper_iff.mpr ⟨fun z ↦ hG.ne_bot z.ofLp,
    let ⟨t₀, ht₀⟩ := hG.exists_ne_top; ⟨WithLp.toLp 2 t₀, ht₀⟩⟩

private lemma convex_epigraph_euclidLift {M : Type*} {G : (M → ℝ) → EReal}
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) :
    Convex ℝ {p : EuclideanSpace ℝ M × ℝ | G p.1.ofLp ≤ p.2} :=
  fun p hp q hq _ _ ha hc hac ↦ hconv (x := (p.1.ofLp, p.2)) (y := (q.1.ofLp, q.2)) hp hq ha hc hac

private lemma lsc_euclidLift {M : Type*} [Finite M] {G : (M → ℝ) → EReal}
    (hlsc : LowerSemicontinuous G) : LowerSemicontinuous (fun z : EuclideanSpace ℝ M ↦ G z.ofLp) :=
  by have := Fintype.ofFinite M; exact hlsc.comp (PiLp.continuous_ofLp 2 (fun _ : M ↦ ℝ))
end PrivateHelpers

/-! ### Canonical dot-product bilinear pairing -/

section DotPairing
variable (M : Type*) [Fintype M]
/-- Canonical Euclidean bilinear pairing `(u, v) ↦ dotProduct u v` on `M → ℝ`. -/
def dotPairing : (M → ℝ) →ₗ[ℝ] (M → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dotProduct (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _)

theorem dotPairing_def : ∀ u v : M → ℝ, dotPairing M u v = dotProduct u v := fun _ _ ↦ rfl

@[simp, grind =] theorem dotPairing_apply (u v : M → ℝ) : dotPairing M u v = dotProduct u v := rfl

/-- Symmetry of `Optimization.dotPairing`. -/
theorem dotPairing_comm (u v : M → ℝ) : dotPairing M u v = dotPairing M v u := dotProduct_comm u v

private lemma dot_sub_nonneg_of_mem_subdiff {G : (M → ℝ) → EReal} {t₁ t₂ lam₁ lam₂ : M → ℝ}
    (h₁ : lam₁ ∈ TauCeti.subdifferential (dotPairing M) G t₁)
    (h₂ : lam₂ ∈ TauCeti.subdifferential (dotPairing M) G t₂) :
    0 ≤ dotProduct (lam₁ - lam₂) (t₁ - t₂) := by
  have hm := TauCeti.apply_le_apply_of_mem_subdifferential (dotPairing M) h₂ h₁
  simp only [dotPairing_apply] at hm; rw [dotProduct_comm, dotProduct_sub]; linarith
end DotPairing

/-! ### 1. Variable splitting and Augmented Lagrangian -/

section VariableSplitting
variable {n N M : Type*} [Fintype n] [Fintype N]
  (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ) (G : (M → ℝ) → EReal) (μ : ℝ)
/-- Unconstrained composite objective $\frac{\mu}{2}\|A x - b\|_2^2 + G(L x)$. -/
def admmCompositeObj (x : N → ℝ) : EReal :=
  (((μ / 2) * vecL2NormSq (A *ᵥ x - b) : ℝ) : EReal) + G (L *ᵥ x)

theorem admmCompositeObj_def (x : N → ℝ) : admmCompositeObj A L b G μ x =
    (((μ / 2) * vecL2NormSq (A *ᵥ x - b) : ℝ) : EReal) + G (L *ᵥ x) := rfl

/-- Variable-splitting objective $\frac{\mu}{2}\|A x - b\|_2^2 + G(t)$. -/
def admmSplitObj (x : N → ℝ) (t : M → ℝ) : EReal :=
  (((μ / 2) * vecL2NormSq (A *ᵥ x - b) : ℝ) : EReal) + G t

theorem admmSplitObj_def (x : N → ℝ) (t : M → ℝ) : admmSplitObj A b G μ x t =
    (((μ / 2) * vecL2NormSq (A *ᵥ x - b) : ℝ) : EReal) + G t := rfl

/-- Evaluating `admmSplitObj` along `t = L *ᵥ x` recovers `admmCompositeObj`. -/
@[simp, grind =] theorem admmSplitObj_mulVec (x : N → ℝ) :
    admmSplitObj A b G μ x (L *ᵥ x) = admmCompositeObj A L b G μ x := rfl

/-- Constrained optimality for $\min \{\frac{\mu}{2}\|A x - b\|_2^2 + G(t)\}$ s.t. $t = L x$. -/
def IsSplitConstrainedMin (x : N → ℝ) (t : M → ℝ) : Prop :=
  t = L *ᵥ x ∧ ∀ x' t', t' = L *ᵥ x' → admmSplitObj A b G μ x t ≤ admmSplitObj A b G μ x' t'

theorem isSplitConstrainedMin_def (x : N → ℝ) (t : M → ℝ) : IsSplitConstrainedMin A L b G μ x t ↔
    t = L *ᵥ x ∧ ∀ x' t', t' = L *ᵥ x' → admmSplitObj A b G μ x t ≤ admmSplitObj A b G μ x' t' :=
  Iff.rfl

/-- Exact equivalence between variable-splitting optimality and composite optimality. -/
@[simp, grind =] theorem isSplitConstrainedMin_iff (x : N → ℝ) (t : M → ℝ) :
    IsSplitConstrainedMin A L b G μ x t ↔
      t = L *ᵥ x ∧ ∀ x', admmCompositeObj A L b G μ x ≤ admmCompositeObj A L b G μ x' :=
  ⟨fun h ↦ ⟨h.1, fun x' ↦ by simpa only [h.1, admmSplitObj_mulVec] using h.2 x' (L *ᵥ x') rfl⟩,
    fun ⟨ht, h⟩ ↦ ⟨ht, fun x' t' ht' ↦ by
      rw [ht, ht', admmSplitObj_mulVec, admmSplitObj_mulVec]; exact h x'⟩⟩

theorem IsSplitConstrainedMin.eq_mulVec {A : Matrix n N ℝ} {L : Matrix M N ℝ} {b : n → ℝ}
    {G : (M → ℝ) → EReal} {μ : ℝ} {x : N → ℝ} {t : M → ℝ}
    (h : IsSplitConstrainedMin A L b G μ x t) : t = L *ᵥ x := h.1

theorem IsSplitConstrainedMin.le_splitObj {A : Matrix n N ℝ} {L : Matrix M N ℝ} {b : n → ℝ}
    {G : (M → ℝ) → EReal} {μ : ℝ} {x : N → ℝ} {t : M → ℝ}
    (h : IsSplitConstrainedMin A L b G μ x t) {x' : N → ℝ} {t' : M → ℝ} (ht' : t' = L *ᵥ x') :
    admmSplitObj A b G μ x t ≤ admmSplitObj A b G μ x' t' := h.2 x' t' ht'
variable [Fintype M] (β : ℝ)
/-- Augmented Lagrangian $\frac{\mu}{2}\|A x - b\|_2^2 - \langle \lambda, t - L x \rangle +
\frac{\beta}{2}\|t - L x\|_2^2 + G(t)$. -/
def augLagrangian (x : N → ℝ) (t lam : M → ℝ) : EReal :=
  (((μ / 2) * vecL2NormSq (A *ᵥ x - b) - dotProduct lam (t - L *ᵥ x) +
      (β / 2) * vecL2NormSq (t - L *ᵥ x) : ℝ) : EReal) + G t

theorem augLagrangian_def (x : N → ℝ) (t lam : M → ℝ) : augLagrangian A L b G μ β x t lam =
    (((μ / 2) * vecL2NormSq (A *ᵥ x - b) - dotProduct lam (t - L *ᵥ x) +
      (β / 2) * vecL2NormSq (t - L *ᵥ x) : ℝ) : EReal) + G t := rfl

theorem augLagrangian_ne_top_iff (x : N → ℝ) (t lam : M → ℝ) :
    augLagrangian A L b G μ β x t lam ≠ ⊤ ↔ G t ≠ ⊤ := by
  rw [augLagrangian_def]; induction G t using EReal.rec <;> simp [← EReal.coe_add]

theorem augLagrangian_ne_bot_iff (x : N → ℝ) (t lam : M → ℝ) :
    augLagrangian A L b G μ β x t lam ≠ ⊥ ↔ G t ≠ ⊥ := by
  rw [augLagrangian_def]; induction G t using EReal.rec <;> simp [← EReal.coe_add]

/-- Along `t = L *ᵥ x`, `augLagrangian` equals `admmSplitObj`. -/
theorem augLagrangian_of_eq_mulVec {x : N → ℝ} {t : M → ℝ} (ht : t = L *ᵥ x) (lam : M → ℝ) :
    augLagrangian A L b G μ β x t lam = admmSplitObj A b G μ x t := by
  rw [augLagrangian_def, ht, sub_self, dotProduct_zero, vecL2NormSq_zero, mul_zero, sub_zero,
    add_zero, admmSplitObj_def]

/-- Evaluating `augLagrangian` at `t = L *ᵥ x` recovers `admmCompositeObj`. -/
@[simp, grind =] theorem augLagrangian_mulVec (x : N → ℝ) (lam : M → ℝ) :
    augLagrangian A L b G μ β x (L *ᵥ x) lam = admmCompositeObj A L b G μ x := by
  rw [augLagrangian_of_eq_mulVec A L b G μ β rfl lam, admmSplitObj_mulVec]

/-- Saddle-point predicate for `augLagrangian`: finite value, dual maximality, primal minimality. -/
def IsAugLagSaddlePoint (x : N → ℝ) (t lam : M → ℝ) : Prop :=
  augLagrangian A L b G μ β x t lam ≠ ⊥ ∧ augLagrangian A L b G μ β x t lam ≠ ⊤ ∧
    (∀ lam', augLagrangian A L b G μ β x t lam' ≤ augLagrangian A L b G μ β x t lam) ∧
    (∀ x' t', augLagrangian A L b G μ β x t lam ≤ augLagrangian A L b G μ β x' t' lam)

theorem isAugLagSaddlePoint_def (x : N → ℝ) (t lam : M → ℝ) :
    IsAugLagSaddlePoint A L b G μ β x t lam ↔
      augLagrangian A L b G μ β x t lam ≠ ⊥ ∧ augLagrangian A L b G μ β x t lam ≠ ⊤ ∧
        (∀ lam', augLagrangian A L b G μ β x t lam' ≤ augLagrangian A L b G μ β x t lam) ∧
        (∀ x' t', augLagrangian A L b G μ β x t lam ≤ augLagrangian A L b G μ β x' t' lam) :=
  Iff.rfl

theorem isAugLagSaddlePoint_iff (x : N → ℝ) (t lam : M → ℝ) :
    IsAugLagSaddlePoint A L b G μ β x t lam ↔ G t ≠ ⊥ ∧ G t ≠ ⊤ ∧
      (∀ lam', augLagrangian A L b G μ β x t lam' ≤ augLagrangian A L b G μ β x t lam) ∧
      (∀ x' t', augLagrangian A L b G μ β x t lam ≤ augLagrangian A L b G μ β x' t' lam) := by
  rw [isAugLagSaddlePoint_def, augLagrangian_ne_bot_iff, augLagrangian_ne_top_iff]
end VariableSplitting

/-! ### 2. Saddle-point properties, KKT equivalence, and existence via Fenchel–Rockafellar -/

section SaddlePointTheory
variable {n N M : Type*} [Fintype n] [Fintype N] [Fintype M]
  {A : Matrix n N ℝ} {L : Matrix M N ℝ} {b : n → ℝ} {G : (M → ℝ) → EReal} {μ β : ℝ}
section Projections
variable {x : N → ℝ} {t lam : M → ℝ}
theorem IsAugLagSaddlePoint.apply_ne_bot (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    G t ≠ ⊥ := (augLagrangian_ne_bot_iff A L b G μ β x t lam).mp h.1

theorem IsAugLagSaddlePoint.apply_ne_top (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    G t ≠ ⊤ := (augLagrangian_ne_top_iff A L b G μ β x t lam).mp h.2.1

theorem IsAugLagSaddlePoint.dual_le (h : IsAugLagSaddlePoint A L b G μ β x t lam) (lam' : M → ℝ) :
    augLagrangian A L b G μ β x t lam' ≤ augLagrangian A L b G μ β x t lam := h.2.2.1 lam'

theorem IsAugLagSaddlePoint.le_primal (h : IsAugLagSaddlePoint A L b G μ β x t lam) (x' : N → ℝ)
    (t' : M → ℝ) : augLagrangian A L b G μ β x t lam ≤ augLagrangian A L b G μ β x' t' lam :=
  h.2.2.2 x' t'

/-- Dual maximality at any Augmented Lagrangian saddle point forces feasibility `t = L *ᵥ x`. -/
theorem IsAugLagSaddlePoint.eq_mulVec (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    t = L *ᵥ x := by
  let r := t - L *ᵥ x; have hle := h.dual_le (lam - r)
  rw [augLagrangian_def, augLagrangian_def, (EReal.coe_toReal h.apply_ne_top h.apply_ne_bot).symm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    show dotProduct (lam - r) (t - L *ᵥ x) = dotProduct lam (t - L *ᵥ x) - vecL2NormSq r by
      rw [sub_dotProduct, vecL2NormSq_eq_dot]] at hle
  exact sub_eq_zero.mp (vecL2NormSq_eq_zero_iff.mp
    (le_antisymm (by linarith) (vecL2NormSq_nonneg r)))

/-- At any saddle point, `augLagrangian` equals `admmCompositeObj`. -/
theorem IsAugLagSaddlePoint.augLagrangian_eq_admmCompositeObj
    (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    augLagrangian A L b G μ β x t lam = admmCompositeObj A L b G μ x := by
  rw [h.eq_mulVec, augLagrangian_mulVec]

/-- Every saddle point yields a constrained global minimizer of the variable-splitting problem. -/
theorem IsAugLagSaddlePoint.isSplitConstrainedMin (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    IsSplitConstrainedMin A L b G μ x t :=
  ⟨h.eq_mulVec, fun x' t' ht' ↦ by
    rw [← augLagrangian_of_eq_mulVec A L b G μ β h.eq_mulVec lam,
      ← augLagrangian_of_eq_mulVec A L b G μ β ht' lam]; exact h.le_primal x' t'⟩

/-- At any saddle point `(x, t, lam)`, `x` globally minimizes `admmCompositeObj`. -/
theorem IsAugLagSaddlePoint.admmCompositeObj_le (h : IsAugLagSaddlePoint A L b G μ β x t lam)
    (x' : N → ℝ) : admmCompositeObj A L b G μ x ≤ admmCompositeObj A L b G μ x' :=
  ((isSplitConstrainedMin_iff A L b G μ x t).mp h.isSplitConstrainedMin).2 x'

/-- First-order normal equation at any saddle point: $\mu A^\top (A x - b) + L^\top \lambda = 0$. -/
theorem IsAugLagSaddlePoint.normal_eq (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam = 0 := by
  let g := μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam
  refine eq_zero_of_quad_le (c := (β / 2) * vecL2NormSq (L *ᵥ g)) fun ε ↦ ?_
  have hle := h.le_primal (x + ε • g) t
  rw [augLagrangian_def, augLagrangian_def, (EReal.coe_toReal h.apply_ne_top h.apply_ne_bot).symm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_eq_zero.mpr h.eq_mulVec,
    dotProduct_zero, vecL2NormSq_zero, show t - L *ᵥ (x + ε • g) = -(ε • (L *ᵥ g)) by
      rw [mulVec_add, mulVec_smul, h.eq_mulVec, sub_add_eq_sub_sub, sub_self, zero_sub],
    vecL2NormSq_neg, vecL2NormSq_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    ← dot_transpose_mulVec L] at hle
  linarith

/-- Subgradient inclusion $\lambda \in \partial G(t)$ at any saddle point. -/
theorem IsAugLagSaddlePoint.mem_subdifferential (hbot : ∀ z, G z ≠ ⊥)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2})
    (h : IsAugLagSaddlePoint A L b G μ β x t lam) :
    lam ∈ TauCeti.subdifferential (dotPairing M) G t := by
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (dotPairing M) hbot h.apply_ne_top]
  intro y hy_top; rw [dotPairing_apply, dotProduct_comm]
  set g₀ := (G t).toReal; set gy := (G y).toReal
  have hg₀ : G t = (g₀ : EReal) := (EReal.coe_toReal h.apply_ne_top h.apply_ne_bot).symm
  have hgy : G y = (gy : EReal) := (EReal.coe_toReal hy_top (hbot y)).symm
  by_contra! hlt
  let δ := g₀ + dotProduct lam (y - t) - gy; let C := (|β| / 2) * vecL2NormSq (y - t) + 1
  have hC : 0 < C := by dsimp only [C]; nlinarith [abs_nonneg β, vecL2NormSq_nonneg (y - t)]
  let θ := min (1 / 2) (δ / (2 * C)); let tθ := (1 - θ) • t + θ • y
  have hθ : 0 < θ := lt_min (by positivity) (div_pos (sub_pos.mpr hlt) (by positivity))
  have hj : G tθ ≤ (((1 - θ) * g₀ + θ * gy : ℝ) : EReal) := by
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      hconv (show (t, g₀) ∈ _ by simp [hg₀]) (show (y, gy) ∈ _ by simp [hgy])
        (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))) hθ.le (sub_add_cancel 1 θ)
  have hle : augLagrangian A L b G μ β x t lam ≤ (((μ / 2) * vecL2NormSq (A *ᵥ x - b) -
      dotProduct lam (tθ - L *ᵥ x) + (β / 2) * vecL2NormSq (tθ - L *ᵥ x) : ℝ) : EReal) +
      (((1 - θ) * g₀ + θ * gy : ℝ) : EReal) :=
    (h.le_primal x tθ).trans (by rw [augLagrangian_def]; exact add_le_add le_rfl hj)
  rw [augLagrangian_def, hg₀, sub_eq_zero.mpr h.eq_mulVec, dotProduct_zero, vecL2NormSq_zero,
    show tθ - L *ᵥ x = θ • (y - t) by
      dsimp only [tθ]; rw [← h.eq_mulVec, sub_smul, one_smul, smul_sub]; abel,
    dotProduct_smul, smul_eq_mul, vecL2NormSq_smul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have hβC : (β / 2) * vecL2NormSq (y - t) ≤ C := by
    dsimp only [C]; nlinarith [le_abs_self β, vecL2NormSq_nonneg (y - t)]
  have hδ_le := le_of_mul_le_mul_left (show θ * δ ≤ θ * (θ * C) by
    dsimp only [δ]; nlinarith [sq_nonneg θ]) hθ
  have hθC : θ * C ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
  linarith

/-- Sufficiency of the KKT conditions for `IsAugLagSaddlePoint` when `0 ≤ μ` and `0 ≤ β`. -/
theorem isAugLagSaddlePoint_of_kkt (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hfeas : t = L *ᵥ x)
    (hnorm : μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam = 0)
    (hsub : lam ∈ TauCeti.subdifferential (dotPairing M) G t) :
    IsAugLagSaddlePoint A L b G μ β x t lam := by
  have ht_bot := TauCeti.ne_bot_of_mem_subdifferential (dotPairing M) hsub
  have ht_top := TauCeti.ne_top_of_mem_subdifferential (dotPairing M) hsub
  have hg₀ : G t = ((G t).toReal : EReal) := (EReal.coe_toReal ht_top ht_bot).symm
  rw [isAugLagSaddlePoint_iff]
  refine ⟨ht_bot, ht_top, fun lam' ↦ by rw [augLagrangian_of_eq_mulVec A L b G μ β hfeas lam',
      augLagrangian_of_eq_mulVec A L b G μ β hfeas lam], fun x' t' ↦ ?_⟩
  rw [augLagrangian_of_eq_mulVec A L b G μ β hfeas lam, admmSplitObj_def, augLagrangian_def]
  induction hgt' : G t' using EReal.rec with
  | bot => exact (TauCeti.apply_ne_bot_of_mem_subdifferential (dotPairing M) hsub t' hgt').elim
  | top => rw [EReal.coe_add_top]; exact le_top
  | coe gt' =>
    have hsub_t' := TauCeti.add_le_of_mem_subdifferential (dotPairing M) hsub t'
    rw [hg₀, hgt', dotPairing_apply, dotProduct_comm, ← EReal.coe_add, EReal.coe_le_coe_iff]
      at hsub_t'
    rw [hg₀, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hfid := vecL2NormSq_mulVec_add_smul_sub A x (x' - x) b 1
    simp only [one_smul, add_sub_cancel, one_pow, one_mul, mul_one] at hfid
    have hlin_x := congr_arg (fun v ↦ dotProduct v (x' - x)) hnorm
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, dot_transpose_mulVec L,
      mulVec_sub L, ← hfeas] at hlin_x
    have hlin_c : dotProduct lam (t' - t) - dotProduct lam (t' - L *ᵥ x') -
        dotProduct lam (L *ᵥ x' - t) = 0 := by
      rw [← dotProduct_sub, ← dotProduct_sub,
        show t' - t - (t' - L *ᵥ x') - (L *ᵥ x' - t) = 0 by abel, dotProduct_zero]
    rw [hfid]; nlinarith [div_nonneg hμ zero_le_two, div_nonneg hβ zero_le_two,
      vecL2NormSq_nonneg (A *ᵥ (x' - x)), vecL2NormSq_nonneg (t' - L *ᵥ x')]
end Projections
/-- **KKT equivalence theorem**: for `G` avoiding `⊥` with convex epigraph, `0 ≤ μ`, `0 ≤ β`. -/
theorem isAugLagSaddlePoint_iff_kkt (hbot : ∀ z, G z ≠ ⊥)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (x : N → ℝ) (t lam : M → ℝ) :
    IsAugLagSaddlePoint A L b G μ β x t lam ↔
      t = L *ᵥ x ∧ μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ lam = 0 ∧
        lam ∈ TauCeti.subdifferential (dotPairing M) G t :=
  ⟨fun h ↦ ⟨h.eq_mulVec, h.normal_eq, h.mem_subdifferential hbot hconv⟩,
    fun ⟨hfeas, hnorm, hsub⟩ ↦ isAugLagSaddlePoint_of_kkt hμ hβ hfeas hnorm hsub⟩

/-- **Saddle-point existence under Rockafellar's continuity qualification**. -/
theorem exists_isAugLagSaddlePoint_of_bounded_nhds (hbot : ∀ y, G y ≠ ⊥)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2})
    (hqual : ∃ (x₀ : N → ℝ) (U : Set (M → ℝ)) (B : ℝ),
      U ∈ 𝓝 (L *ᵥ x₀) ∧ ∀ y ∈ U, G y ≤ (B : EReal))
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) {xStar : N → ℝ}
    (hmin : ∀ x, admmCompositeObj A L b G μ xStar ≤ admmCompositeObj A L b G μ x) :
    ∃ lamStar : M → ℝ, IsAugLagSaddlePoint A L b G μ β xStar (L *ᵥ xStar) lamStar := by
  classical
  let f : (N → ℝ) → EReal := fun x ↦ (((μ / 2) * vecL2NormSq (A *ᵥ x - b) : ℝ) : EReal)
  let Lclm : (N → ℝ) →L[ℝ] (M → ℝ) := ⟨mulVecLin L, (mulVecLin L).continuous_of_finiteDimensional⟩
  have hLclm : ∀ x, Lclm x = L *ᵥ x := fun _ ↦ rfl
  obtain ⟨x₀, U, B, hU, hGB⟩ := hqual
  have hfq : TauCeti.HasFenchelQualification f G Lclm := TauCeti.hasFenchelQualification_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, hbot, x₀, U, B, hU, EReal.coe_ne_top _, hGB⟩
  have hf_conv : Convex ℝ {p : (N → ℝ) × ℝ | f p.1 ≤ p.2} := fun p hp q hq a c ha hc hac ↦ by
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff] at hp hq ⊢
    change (μ / 2) * vecL2NormSq (A *ᵥ (a • p.1 + c • q.1) - b) ≤ a * p.2 + c * q.2
    have hsq : vecL2NormSq (A *ᵥ (a • p.1 + c • q.1) - b) ≤
        a * vecL2NormSq (A *ᵥ p.1 - b) + c * vecL2NormSq (A *ᵥ q.1 - b) := by
      simp only [vecL2NormSq_def, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set u := (A *ᵥ p.1) i - b i; set v := (A *ᵥ q.1) i - b i
      rw [show a * (A *ᵥ p.1) i + c * (A *ᵥ q.1) i - b i = a * u + c * v by
        linear_combination b i * hac]
      nlinarith [sq_nonneg (u - v), mul_nonneg ha hc,
        show a * u ^ 2 + c * v ^ 2 - (a * u + c * v) ^ 2 = a * c * (u - v) ^ 2 by
          linear_combination -(a * u ^ 2 + c * v ^ 2) * hac]
    have := mul_le_mul_of_nonneg_left hsq (div_nonneg hμ zero_le_two)
    nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hc]
  have hcomp_prop : TauCeti.IsProper (fun x ↦ f x + G (Lclm x)) := TauCeti.isProper_iff.mpr
    ⟨fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hbot _⟩, x₀, EReal.add_ne_top
      (EReal.coe_ne_top _) (ne_top_of_le_ne_top (EReal.coe_ne_top B) (hGB _ (mem_of_mem_nhds hU)))⟩
  have hzero : (0 : StrongDual ℝ (N → ℝ)) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (fun x ↦ f x + G (Lclm x)) xStar :=
    (TauCeti.zero_mem_subdifferential_iff_forall_le TauCeti.strongDualPairing hcomp_prop xStar).mpr
      fun x ↦ by simpa only [admmCompositeObj_def, f, hLclm] using hmin x
  rw [hfq.subdifferential_add_comp_eq hf_conv hconv xStar] at hzero
  obtain ⟨xDual, hxDual, yDual, hyDual, hsum⟩ := hzero
  let lamStar : M → ℝ := fun i ↦ yDual (Pi.single i 1)
  have hyDual_eq : ∀ w : M → ℝ, yDual w = dotProduct lamStar w := fun w ↦ by
    conv_lhs => rw [show w = ∑ i : M, w i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; dsimp only [lamStar]; ring
  have hsub_lam : lamStar ∈ TauCeti.subdifferential (dotPairing M) G (L *ᵥ xStar) := by
    rw [TauCeti.mem_subdifferential_iff] at hyDual ⊢
    exact ⟨hyDual.1, hyDual.2.1, fun t' ↦ by
      simpa only [dotPairing_apply, TauCeti.strongDualPairing_apply, hyDual_eq, dotProduct_comm,
        hLclm] using hyDual.2.2 t'⟩
  have hnorm : μ • (Aᵀ *ᵥ (A *ᵥ xStar - b)) + Lᵀ *ᵥ lamStar = 0 := by
    refine eq_zero_of_quad_le (c := 0) fun ε ↦ ?_
    let g := μ • (Aᵀ *ᵥ (A *ᵥ xStar - b)) + Lᵀ *ᵥ lamStar
    have hle := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hxDual
      (xStar + ε • g)
    simp only [f, TauCeti.strongDualPairing_apply, add_sub_cancel_left, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have h0 := congr_arg (fun ℓ : StrongDual ℝ (N → ℝ) ↦ ℓ (ε • g)) hsum
    change 0 = xDual (ε • g) + yDual (L *ᵥ (ε • g)) at h0
    rw [hyDual_eq, mulVec_smul, dotProduct_smul, smul_eq_mul, ← dot_transpose_mulVec] at h0
    linarith
  exact ⟨lamStar, isAugLagSaddlePoint_of_kkt hμ hβ rfl hnorm hsub_lam⟩

/-- **Saddle-point existence for finite-valued convex `G`**. -/
theorem exists_isAugLagSaddlePoint (hbot : ∀ z, G z ≠ ⊥) (htop : ∀ z, G z ≠ ⊤)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    {xStar : N → ℝ} (hmin : ∀ x, admmCompositeObj A L b G μ xStar ≤ admmCompositeObj A L b G μ x) :
    ∃ lamStar : M → ℝ, IsAugLagSaddlePoint A L b G μ β xStar (L *ᵥ xStar) lamStar := by
  let g : (M → ℝ) → ℝ := fun z ↦ (G z).toReal
  have hg_coe : ∀ z, G z = (g z : EReal) := fun z ↦ (EReal.coe_toReal (htop z) (hbot z)).symm
  have hg_conv : ConvexOn ℝ univ g := ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ by
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hg_coe,
      EReal.coe_le_coe_iff] using
      hconv (show (u, g u) ∈ _ by simp [hg_coe]) (show (v, g v) ∈ _ by simp [hg_coe]) ha hc hac⟩
  refine exists_isAugLagSaddlePoint_of_bounded_nhds hbot hconv
    ⟨0, {y | g y < g 0 + 1}, g 0 + 1, ?_, fun y hy ↦ by
      rw [hg_coe y, EReal.coe_le_coe_iff]; exact le_of_lt hy⟩ hμ hβ hmin
  rw [mulVec_zero]
  exact (isOpen_lt hg_conv.locallyLipschitz.continuous continuous_const).mem_nhds (by simp)
end SaddlePointTheory

/-! ### 3. ADMM subproblems, iteration operator, and fixed-point optimality -/

section AdmmAuxDefs
/-- Auxiliary vector $v(t, \lambda) = t - \beta^{-1} \lambda$ for the ADMM $x$-subproblem. -/
def admmAuxV {M : Type*} (β : ℝ) (t lam : M → ℝ) : M → ℝ := t - β⁻¹ • lam

theorem admmAuxV_def {M : Type*} (β : ℝ) (t lam : M → ℝ) : admmAuxV β t lam = t - β⁻¹ • lam := rfl

@[simp, grind =] theorem admmAuxV_apply {M : Type*} (β : ℝ) (t lam : M → ℝ) (i : M) :
    admmAuxV β t lam i = t i - β⁻¹ * lam i := rfl
section AuxQ
variable {N M : Type*} [Fintype N] (L : Matrix M N ℝ) (β : ℝ)
/-- Auxiliary proximal query $q(x, \lambda) = L x + \beta^{-1} \lambda$. -/
def admmAuxQ (x : N → ℝ) (lam : M → ℝ) : M → ℝ := L *ᵥ x + β⁻¹ • lam

theorem admmAuxQ_def (x : N → ℝ) (lam : M → ℝ) : admmAuxQ L β x lam = L *ᵥ x + β⁻¹ • lam := rfl

@[simp, grind =] theorem admmAuxQ_apply (x : N → ℝ) (lam : M → ℝ) (i : M) :
    admmAuxQ L β x lam i = (L *ᵥ x) i + β⁻¹ * lam i := rfl

/-- ADMM dual multiplier update $\lambda' = \lambda - \beta (t' - L x')$. -/
def admmStepLam (x' : N → ℝ) (t' lam : M → ℝ) : M → ℝ := lam - β • (t' - L *ᵥ x')

theorem admmStepLam_def (x' : N → ℝ) (t' lam : M → ℝ) :
    admmStepLam L β x' t' lam = lam - β • (t' - L *ᵥ x') := rfl

@[simp, grind =] theorem admmStepLam_apply (x' : N → ℝ) (t' lam : M → ℝ) (i : M) :
    admmStepLam L β x' t' lam i = lam i - β * (t' i - (L *ᵥ x') i) := rfl
end AuxQ
section XNormal
variable {n N M : Type*} [Fintype n] [Fintype M] (A : Matrix n N ℝ) (L : Matrix M N ℝ) (μ β : ℝ)
/-- Normal-equation matrix $\mu A^\top A + \beta L^\top L$ for the ADMM $x$-subproblem. -/
def admmXNormal : Matrix N N ℝ := μ • (Aᵀ * A) + β • (Lᵀ * L)

theorem admmXNormal_def : admmXNormal A L μ β = μ • (Aᵀ * A) + β • (Lᵀ * L) := rfl

/-- `admmXNormal A L μ β` is symmetric (`IsHermitian` over `ℝ`). -/
theorem admmXNormal_isHermitian : (admmXNormal A L μ β).IsHermitian := by
  rw [admmXNormal_def, IsHermitian, conjTranspose_add, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_smul, transpose_mul,
    transpose_mul, transpose_transpose, transpose_transpose]
end XNormal
end AdmmAuxDefs

section AdmmIteration
variable {n N M : Type*} [Fintype n] [Fintype N] [Fintype M]
private lemma dot_admmXNormal_mulVec (A : Matrix n N ℝ) (L : Matrix M N ℝ) (μ β : ℝ) (x : N → ℝ) :
    dotProduct x (admmXNormal A L μ β *ᵥ x) =
      μ * vecL2NormSq (A *ᵥ x) + β * vecL2NormSq (L *ᵥ x) := by
  rw [admmXNormal_def, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_comm x, dot_transpose_mulVec, vecL2NormSq_eq_dot, dotProduct_comm x,
    dot_transpose_mulVec, vecL2NormSq_eq_dot]

/-- `admmXNormal A L μ β` is positive definite when `0 < μ`, `0 < β`, $\ker A \cap \ker L = 0$. -/
theorem admmXNormal_posDef {A : Matrix n N ℝ} {L : Matrix M N ℝ}
    (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    (admmXNormal A L μ β).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨admmXNormal_isHermitian A L μ β, fun x hx ↦ ?_⟩
  rw [star_trivial, dot_admmXNormal_mulVec]
  by_cases hA : A *ᵥ x = 0
  · rw [hA, vecL2NormSq_zero, mul_zero, zero_add]
    exact mul_pos hβ (lt_of_le_of_ne (vecL2NormSq_nonneg _)
      (Ne.symm (mt vecL2NormSq_eq_zero_iff.mp fun hL ↦ hx (hker x hA hL))))
  · linarith [mul_pos hμ (lt_of_le_of_ne (vecL2NormSq_nonneg _)
      (Ne.symm (mt vecL2NormSq_eq_zero_iff.mp hA))), mul_nonneg hβ.le (vecL2NormSq_nonneg (L *ᵥ x))]

/-- Closed-form ADMM $x$-update solving $(\mu A^\top A + \beta L^\top L) x' = \mu A^\top b +
\beta L^\top (t - \beta^{-1} \lambda)$. -/
def admmStepX (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ) (μ β : ℝ)
    (t lam : M → ℝ) : N → ℝ := by
  classical exact (admmXNormal A L μ β)⁻¹ *ᵥ (μ • (Aᵀ *ᵥ b) + β • (Lᵀ *ᵥ admmAuxV β t lam))

theorem admmStepX_def [DecidableEq N] (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ)
    (μ β : ℝ) (t lam : M → ℝ) : admmStepX A L b μ β t lam =
      (admmXNormal A L μ β)⁻¹ *ᵥ (μ • (Aᵀ *ᵥ b) + β • (Lᵀ *ᵥ admmAuxV β t lam)) := by
  unfold admmStepX; congr!

/-- `admmStepX` satisfies the normal equation whenever $\ker A \cap \ker L = 0$, `0 < μ, β`. -/
theorem admmXNormal_mulVec_admmStepX {A : Matrix n N ℝ} {L : Matrix M N ℝ}
    (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) (b : n → ℝ)
    {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (t lam : M → ℝ) :
    admmXNormal A L μ β *ᵥ admmStepX A L b μ β t lam =
      μ • (Aᵀ *ᵥ b) + β • (Lᵀ *ᵥ admmAuxV β t lam) := by
  classical
  have hu := (isUnit_iff_isUnit_det _).mp (admmXNormal_posDef hker hμ hβ).isUnit
  rw [admmStepX_def, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

/-- Completion-of-squares identity for the ADMM $x$-subproblem (`β ≠ 0`). -/
theorem augLagrangian_eq_x_quad_add (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ)
    (G : (M → ℝ) → EReal) (μ : ℝ) {β : ℝ} (hβ : β ≠ 0) (x : N → ℝ) (t lam : M → ℝ) :
    augLagrangian A L b G μ β x t lam = (((μ / 2) * vecL2NormSq (A *ᵥ x - b) +
      (β / 2) * vecL2NormSq (L *ᵥ x - admmAuxV β t lam) -
      (1 / (2 * β)) * vecL2NormSq lam : ℝ) : EReal) + G t := by
  rw [augLagrangian_def]; congr 2; have hcs := complete_square_dot hβ (t - L *ᵥ x) lam
  rw [show t - L *ᵥ x - β⁻¹ • lam = -(L *ᵥ x - admmAuxV β t lam) by rw [admmAuxV_def]; abel,
    vecL2NormSq_neg] at hcs; linarith

/-- Exact optimality characterization for the ADMM $x$-subproblem. -/
theorem isMin_augLagrangian_x_iff_eq_admmStepX {A : Matrix n N ℝ} {L : Matrix M N ℝ}
    (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) (b : n → ℝ) {G : (M → ℝ) → EReal}
    {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) {t : M → ℝ} (ht_bot : G t ≠ ⊥) (ht_top : G t ≠ ⊤)
    (lam : M → ℝ) (x' : N → ℝ) :
    (∀ x, augLagrangian A L b G μ β x' t lam ≤ augLagrangian A L b G μ β x t lam) ↔
      x' = admmStepX A L b μ β t lam := by
  let xStar := admmStepX A L b μ β t lam; let v := admmAuxV β t lam
  have hgt : G t = ((G t).toReal : EReal) := (EReal.coe_toReal ht_top ht_bot).symm
  have hpos := admmXNormal_posDef hker hμ hβ
  have hquad : ∀ x : N → ℝ, ((μ / 2) * vecL2NormSq (A *ᵥ x - b) +
      (β / 2) * vecL2NormSq (L *ᵥ x - v)) - ((μ / 2) * vecL2NormSq (A *ᵥ xStar - b) +
        (β / 2) * vecL2NormSq (L *ᵥ xStar - v)) =
      (1 / 2) * dotProduct (x - xStar) (admmXNormal A L μ β *ᵥ (x - xStar)) := fun x ↦ by
    have hA := vecL2NormSq_mulVec_add_smul_sub A xStar (x - xStar) b 1
    have hL := vecL2NormSq_mulVec_add_smul_sub L xStar (x - xStar) v 1
    simp only [one_smul, add_sub_cancel, one_pow, one_mul, mul_one] at hA hL
    have hnorm := admmXNormal_mulVec_admmStepX hker b hμ hβ t lam
    rw [admmXNormal_def, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      at hnorm
    have hdot0 := congr_arg (fun w ↦ dotProduct w (x - xStar))
      (show μ • (Aᵀ *ᵥ (A *ᵥ xStar - b)) + β • (Lᵀ *ᵥ (L *ᵥ xStar - v)) = 0 by
        ext i; have hi := congr_fun hnorm i; simp only [Pi.add_apply, Pi.smul_apply, mulVec_sub,
          Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hdot0
    rw [hA, hL, dot_admmXNormal_mulVec]; linarith
  have hle_iff : ∀ u w : N → ℝ,
      augLagrangian A L b G μ β u t lam ≤ augLagrangian A L b G μ β w t lam ↔
        dotProduct (u - xStar) (admmXNormal A L μ β *ᵥ (u - xStar)) ≤
          dotProduct (w - xStar) (admmXNormal A L μ β *ᵥ (w - xStar)) := fun u w ↦ by
    rw [augLagrangian_eq_x_quad_add A L b G μ hβ.ne', augLagrangian_eq_x_quad_add A L b G μ hβ.ne',
      hgt, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hu := hquad u; have hw := hquad w; dsimp only [v] at hu hw
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun hmin ↦ ?_, fun heq x ↦ ?_⟩
  · have hle := (hle_iff x' xStar).mp (hmin xStar)
    simp only [sub_self, zero_dotProduct] at hle; by_contra hne
    have := hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne); simp only [star_trivial] at this
    linarith
  · rw [heq, hle_iff, sub_self, zero_dotProduct]
    by_cases hx : x = xStar
    · simp [hx]
    · simpa only [star_trivial] using (hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hx)).le

/-- ADMM $t$-update via `TauCeti.proximalMap` at step `Real.toNNReal β⁻¹`. -/
def admmStepT (L : Matrix M N ℝ) (G : (M → ℝ) → EReal) (β : ℝ) (x' : N → ℝ) (lam : M → ℝ) :
    M → ℝ := (TauCeti.proximalMap (fun z : EuclideanSpace ℝ M ↦ G z.ofLp)
      (Real.toNNReal β⁻¹) (WithLp.toLp 2 (admmAuxQ L β x' lam))).ofLp

theorem admmStepT_def (L : Matrix M N ℝ) (G : (M → ℝ) → EReal) (β : ℝ) (x' : N → ℝ) (lam : M → ℝ) :
    admmStepT L G β x' lam = (TauCeti.proximalMap (fun z : EuclideanSpace ℝ M ↦ G z.ofLp)
      (Real.toNNReal β⁻¹) (WithLp.toLp 2 (admmAuxQ L β x' lam))).ofLp := rfl

/-- Completion-of-squares identity for the ADMM $t$-subproblem (`β ≠ 0`). -/
theorem augLagrangian_eq_t_prox_add (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ)
    (G : (M → ℝ) → EReal) (μ : ℝ) {β : ℝ} (hβ : β ≠ 0) (x' : N → ℝ) (t lam : M → ℝ) :
    augLagrangian A L b G μ β x' t lam =
      (G t + (((β / 2) * vecL2NormSq (t - admmAuxQ L β x' lam) : ℝ) : EReal)) +
        (((μ / 2) * vecL2NormSq (A *ᵥ x' - b) - (1 / (2 * β)) * vecL2NormSq lam : ℝ) : EReal) := by
  rw [augLagrangian_def]; have hcs := complete_square_dot hβ (t - L *ᵥ x') lam
  rw [show t - L *ᵥ x' - β⁻¹ • lam = t - admmAuxQ L β x' lam by rw [admmAuxQ_def]; abel] at hcs
  have hadd : ∀ (a c : ℝ) (z : EReal), (((a + c : ℝ) : EReal) + z) = (z + a) + c := fun a c z ↦ by
    induction z using EReal.rec with
    | bot | top => simp
    | coe s => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  rw [show (μ / 2) * vecL2NormSq (A *ᵥ x' - b) - dotProduct lam (t - L *ᵥ x') +
      (β / 2) * vecL2NormSq (t - L *ᵥ x') = (β / 2) * vecL2NormSq (t - admmAuxQ L β x' lam) +
      ((μ / 2) * vecL2NormSq (A *ᵥ x' - b) - (1 / (2 * β)) * vecL2NormSq lam) by linarith, hadd]

/-- `admmStepT` lies in the effective domain of `G`. -/
theorem admmStepT_ne_top (L : Matrix M N ℝ) {G : (M → ℝ) → EReal} (hprop : TauCeti.IsProper G)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) (hlsc : LowerSemicontinuous G)
    {β : ℝ} (hβ : 0 < β) (x' : N → ℝ) (lam : M → ℝ) : G (admmStepT L G β x' lam) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top (isProper_euclidLift hprop) (convex_epigraph_euclidLift hconv)
    (lsc_euclidLift hlsc) (Real.toNNReal_pos.mpr (inv_pos.mpr hβ))
    (WithLp.toLp 2 (admmAuxQ L β x' lam))

/-- Exact global optimality characterization for the ADMM $t$-subproblem. -/
theorem isMin_augLagrangian_t_iff_eq_admmStepT (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ)
    {G : (M → ℝ) → EReal} (hprop : TauCeti.IsProper G)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) (hlsc : LowerSemicontinuous G)
    (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x' : N → ℝ) (lam t' : M → ℝ) :
    (∀ t, augLagrangian A L b G μ β x' t' lam ≤ augLagrangian A L b G μ β x' t lam) ↔
      t' = admmStepT L G β x' lam := by
  let τ : ℝ≥0 := Real.toNNReal β⁻¹; let q := admmAuxQ L β x' lam
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hβ)
  let c := (μ / 2) * vecL2NormSq (A *ᵥ x' - b) - (1 / (2 * β)) * vecL2NormSq lam
  have hshift : ∀ t, (augLagrangian A L b G μ β x' t' lam ≤ augLagrangian A L b G μ β x' t lam) ↔
      G t' + (((β / 2) * vecL2NormSq (t' - q) : ℝ) : EReal) ≤
        G t + (((β / 2) * vecL2NormSq (t - q) : ℝ) : EReal) := fun t ↦ by
    rw [augLagrangian_eq_t_prox_add A L b G μ hβ.ne', augLagrangian_eq_t_prox_add A L b G μ hβ.ne']
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
    have hc : ∀ z : EReal, z + (c : EReal) + ((-c : ℝ) : EReal) = z := fun z ↦ by
      induction z using EReal.rec with
      | bot | top => simp
      | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    have h' := add_le_add h (le_refl ((-c : ℝ) : EReal)); rwa [hc, hc] at h'
  have hcoef : ∀ t, (β / 2) * vecL2NormSq (t - q) =
      ‖(WithLp.toLp 2 q : EuclideanSpace ℝ M) - WithLp.toLp 2 t‖ ^ 2 / (2 * (τ : ℝ)) := fun t ↦ by
    have hn : ‖(WithLp.toLp 2 (q - t) : EuclideanSpace ℝ M)‖ ^ 2 = vecL2NormSq (q - t) := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dot, vecL2NormSq_eq_dot]
    change _ = ‖(WithLp.toLp 2 (q - t) : EuclideanSpace ℝ M)‖ ^ 2 / _
    rw [hn, ← vecL2NormSq_neg (q - t), neg_sub, Real.coe_toNNReal β⁻¹ (inv_nonneg.mpr hβ.le)]
    field_simp [hβ.ne']
  rw [forall_congr' hshift, show (∀ t, G t' + (((β / 2) * vecL2NormSq (t' - q) : ℝ) : EReal) ≤
      G t + (((β / 2) * vecL2NormSq (t - q) : ℝ) : EReal)) ↔ WithLp.toLp 2 t' ∈
      TauCeti.moreauYosidaResolvent (fun z : EuclideanSpace ℝ M ↦ G z.ofLp) τ (WithLp.toLp 2 q) by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    exact ⟨fun h z ↦ by simpa only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
        ← hcoef] using h z.ofLp, fun h t ↦ by
      simpa only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← hcoef] using
        h (WithLp.toLp 2 t)⟩,
    ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_euclidLift hprop)
      (convex_epigraph_euclidLift hconv) (lsc_euclidLift hlsc) hτ]
  exact ⟨fun heq ↦ by rw [admmStepT_def, ← heq], fun heq ↦ by rw [heq, admmStepT_def]⟩

/-- After every $t$- and $\lambda$-update with `0 < β`, the multiplier lies in `∂G(t')`. -/
theorem admmStepLam_mem_subdifferential (L : Matrix M N ℝ) {G : (M → ℝ) → EReal}
    (hprop : TauCeti.IsProper G) (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous G) {β : ℝ} (hβ : 0 < β) (x' : N → ℝ) (lam : M → ℝ) :
    admmStepLam L β x' (admmStepT L G β x' lam) lam ∈
      TauCeti.subdifferential (dotPairing M) G (admmStepT L G β x' lam) := by
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_euclidLift hprop)
    (convex_epigraph_euclidLift hconv) (lsc_euclidLift hlsc)
    (Real.toNNReal_pos.mpr (inv_pos.mpr hβ)) (WithLp.toLp 2 (admmAuxQ L β x' lam))
  set p := TauCeti.proximalMap (fun z : EuclideanSpace ℝ M ↦ G z.ofLp)
    (Real.toNNReal β⁻¹) (WithLp.toLp 2 (admmAuxQ L β x' lam))
  have hvec : ((Real.toNNReal β⁻¹ : ℝ≥0) : ℝ)⁻¹ •
      ((WithLp.toLp 2 (admmAuxQ L β x' lam) : EuclideanSpace ℝ M) - p) =
      WithLp.toLp 2 (admmStepLam L β x' p.ofLp lam) := by
    ext i; simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      admmAuxQ_apply, admmStepLam_apply, smul_eq_mul,
      Real.coe_toNNReal β⁻¹ (inv_nonneg.mpr hβ.le), inv_inv]; field_simp [hβ.ne']; ring
  rw [hvec] at hsub; rw [TauCeti.mem_subdifferential_iff] at hsub ⊢
  refine ⟨hsub.1, hsub.2.1, fun t' ↦ ?_⟩
  have ht' := hsub.2.2 (WithLp.toLp 2 t')
  rwa [innerₗ_apply_apply, show (WithLp.toLp 2 t' : EuclideanSpace ℝ M) - p =
    WithLp.toLp 2 (t' - p.ofLp) from rfl, inner_toLp_eq_dot] at ht'
section StepOp
variable (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ) (G : (M → ℝ) → EReal) (μ β : ℝ)
  (s : (N → ℝ) × (M → ℝ) × (M → ℝ))
/-- Single ADMM iteration operator on plain primal–dual triples `(N → ℝ) × (M → ℝ) × (M → ℝ)`. -/
def admmStep : (N → ℝ) × (M → ℝ) × (M → ℝ) :=
  let x' := admmStepX A L b μ β s.2.1 s.2.2; let t' := admmStepT L G β x' s.2.2
  (x', t', admmStepLam L β x' t' s.2.2)

theorem admmStep_def : admmStep A L b G μ β s =
    (admmStepX A L b μ β s.2.1 s.2.2, admmStepT L G β (admmStepX A L b μ β s.2.1 s.2.2) s.2.2,
      admmStepLam L β (admmStepX A L b μ β s.2.1 s.2.2)
        (admmStepT L G β (admmStepX A L b μ β s.2.1 s.2.2) s.2.2) s.2.2) := rfl

@[simp, grind =] theorem admmStep_fst :
    (admmStep A L b G μ β s).1 = admmStepX A L b μ β s.2.1 s.2.2 := rfl

theorem admmStep_snd_fst :
    (admmStep A L b G μ β s).2.1 = admmStepT L G β (admmStep A L b G μ β s).1 s.2.2 := rfl

theorem admmStep_snd_snd : (admmStep A L b G μ β s).2.2 =
    admmStepLam L β (admmStep A L b G μ β s).1 (admmStep A L b G μ β s).2.1 s.2.2 := rfl
end StepOp
/-- The updated multiplier produced by `admmStep` always lies in `∂G(t')`. -/
theorem admmStep_lam_mem_subdifferential (A : Matrix n N ℝ) (L : Matrix M N ℝ) (b : n → ℝ)
    {G : (M → ℝ) → EReal} (hprop : TauCeti.IsProper G)
    (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) (hlsc : LowerSemicontinuous G)
    (μ : ℝ) {β : ℝ} (hβ : 0 < β) (s : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    (admmStep A L b G μ β s).2.2 ∈
      TauCeti.subdifferential (dotPairing M) G (admmStep A L b G μ β s).2.1 :=
  admmStepLam_mem_subdifferential L hprop hconv hlsc hβ _ _

/-- Post-step normal-equation residual:
$\mu A^\top (A x' - b) + L^\top \lambda' = \beta L^\top (t - t')$. -/
theorem admmStep_normal_residual_eq {A : Matrix n N ℝ} {L : Matrix M N ℝ}
    (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) (b : n → ℝ) (G : (M → ℝ) → EReal)
    {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (s : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    μ • (Aᵀ *ᵥ (A *ᵥ (admmStep A L b G μ β s).1 - b)) + Lᵀ *ᵥ (admmStep A L b G μ β s).2.2 =
      β • (Lᵀ *ᵥ (s.2.1 - (admmStep A L b G μ β s).2.1)) := by
  have hsol := admmXNormal_mulVec_admmStepX hker b hμ hβ s.2.1 s.2.2
  rw [admmXNormal_def, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    admmAuxV_def, mulVec_sub, mulVec_smul] at hsol
  rw [admmStep_snd_snd, admmStepLam_def]; ext i; have hi := congr_fun hsol i
  simp only [admmStep_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, mulVec_sub, mulVec_smul,
    smul_eq_mul] at hi ⊢
  rw [mul_sub, show β * (β⁻¹ * (Lᵀ *ᵥ s.2.2) i) = (Lᵀ *ᵥ s.2.2) i by field_simp [hβ.ne']] at hi
  linarith
section FixedPoint
variable {A : Matrix n N ℝ} {L : Matrix M N ℝ}
  (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) {G : (M → ℝ) → EReal}
  (hprop : TauCeti.IsProper G) (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous G) {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
include hker hprop hconv hlsc hμ hβ
/-- **ADMM fixed-point equivalence**: `admmStep` fixes `s` iff `s` is a saddle point. -/
theorem admmStep_eq_self_iff_isAugLagSaddlePoint (b : n → ℝ) (s : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    admmStep A L b G μ β s = s ↔ IsAugLagSaddlePoint A L b G μ β s.1 s.2.1 s.2.2 := by
  refine ⟨fun hfp ↦ ?_, fun hsp ↦ ?_⟩
  · have hx : (admmStep A L b G μ β s).1 = s.1 := congr_arg Prod.fst hfp
    have ht : (admmStep A L b G μ β s).2.1 = s.2.1 := congr_arg (fun p ↦ p.2.1) hfp
    have hlam : (admmStep A L b G μ β s).2.2 = s.2.2 := congr_arg (fun p ↦ p.2.2) hfp
    have hfeas : s.2.1 = L *ᵥ s.1 := by
      have hl := admmStep_snd_snd A L b G μ β s; rw [hx, ht, hlam, admmStepLam_def] at hl
      ext i; have hi := congr_fun hl i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hβ.ne')
    have hsub := admmStep_lam_mem_subdifferential A L b hprop hconv hlsc μ hβ s
    rw [ht, hlam] at hsub
    have hnorm := admmStep_normal_residual_eq hker b G hμ hβ s
    rw [hx, ht, hlam, sub_self, mulVec_zero, smul_zero] at hnorm
    exact isAugLagSaddlePoint_of_kkt hμ.le hβ.le hfeas hnorm hsub
  · have hx : (admmStep A L b G μ β s).1 = s.1 := (admmStep_fst A L b G μ β s).trans
      ((isMin_augLagrangian_x_iff_eq_admmStepX hker b hμ hβ hsp.apply_ne_bot hsp.apply_ne_top
        s.2.2 s.1).mp (fun x ↦ hsp.le_primal x s.2.1)).symm
    have ht : (admmStep A L b G μ β s).2.1 = s.2.1 := by
      rw [admmStep_snd_fst, hx]; exact ((isMin_augLagrangian_t_iff_eq_admmStepT A L b hprop hconv
        hlsc μ hβ s.1 s.2.2 s.2.1).mp (fun t ↦ hsp.le_primal s.1 t)).symm
    have hlam : (admmStep A L b G μ β s).2.2 = s.2.2 := by
      rw [admmStep_snd_snd, hx, ht, admmStepLam_def, hsp.eq_mulVec, sub_self, smul_zero, sub_zero]
    exact Prod.ext hx (Prod.ext ht hlam)

/-- Any fixed point of `admmStep` yields a global minimizer of `admmCompositeObj`. -/
theorem admmCompositeObj_le_of_admmStep_eq_self {b : n → ℝ} {s : (N → ℝ) × (M → ℝ) × (M → ℝ)}
    (hfp : admmStep A L b G μ β s = s) (x : N → ℝ) :
    admmCompositeObj A L b G μ s.1 ≤ admmCompositeObj A L b G μ x :=
  ((admmStep_eq_self_iff_isAugLagSaddlePoint hker hprop hconv hlsc hμ hβ b s).mp
    hfp).admmCompositeObj_le x
end FixedPoint
end AdmmIteration

/-! ### 4. Fejér / Lyapunov monotonicity and residual convergence -/

section LyapunovDefs
variable {M : Type*} [Fintype M]
/-- Scaled ADMM Lyapunov energy $\beta^{-1}\|\lambda - \lambda^*\|_2^2 + \beta\|t - t^*\|_2^2$. -/
def admmLyapunov (β : ℝ) (tStar lamStar t lam : M → ℝ) : ℝ :=
  β⁻¹ * vecL2NormSq (lam - lamStar) + β * vecL2NormSq (t - tStar)

theorem admmLyapunov_def (β : ℝ) (tStar lamStar t lam : M → ℝ) :
    admmLyapunov β tStar lamStar t lam =
      β⁻¹ * vecL2NormSq (lam - lamStar) + β * vecL2NormSq (t - tStar) := rfl

/-- Nonnegativity of `admmLyapunov` when `0 ≤ β`. -/
theorem admmLyapunov_nonneg {β : ℝ} (hβ : 0 ≤ β) (tStar lamStar t lam : M → ℝ) :
    0 ≤ admmLyapunov β tStar lamStar t lam :=
  add_nonneg (mul_nonneg (inv_nonneg.mpr hβ) (vecL2NormSq_nonneg _))
    (mul_nonneg hβ (vecL2NormSq_nonneg _))

/-- Positive-definiteness of `admmLyapunov` when `0 < β`. -/
theorem admmLyapunov_eq_zero_iff {β : ℝ} (hβ : 0 < β) (tStar lamStar t lam : M → ℝ) :
    admmLyapunov β tStar lamStar t lam = 0 ↔ t = tStar ∧ lam = lamStar := by
  rw [admmLyapunov_def, add_eq_zero_iff_of_nonneg
    (mul_nonneg (inv_nonneg.mpr hβ.le) (vecL2NormSq_nonneg _))
    (mul_nonneg hβ.le (vecL2NormSq_nonneg _))]
  simp [hβ.ne', sub_eq_zero, and_comm]
end LyapunovDefs

section FejerConvergence
variable {n N M : Type*} [Fintype n] [Fintype N] [Fintype M]
  {A : Matrix n N ℝ} {L : Matrix M N ℝ} {b : n → ℝ} {G : (M → ℝ) → EReal}
  {μ β : ℝ} {xStar : N → ℝ} {tStar lamStar : M → ℝ}
  (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) (hprop : TauCeti.IsProper G)
  (hconv : Convex ℝ {p : (M → ℝ) × ℝ | G p.1 ≤ p.2}) (hlsc : LowerSemicontinuous G)
  (hμ : 0 < μ) (hβ : 0 < β) (hsp : IsAugLagSaddlePoint A L b G μ β xStar tStar lamStar)
include hker hprop hconv hlsc hμ hβ hsp
private lemma admmLyapunov_diff_ineq (s : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    admmLyapunov β tStar lamStar (admmStep A L b G μ β s).2.1 (admmStep A L b G μ β s).2.2 +
      2 * μ * vecL2NormSq (A *ᵥ ((admmStep A L b G μ β s).1 - xStar)) +
      β * vecL2NormSq ((admmStep A L b G μ β s).2.1 - L *ᵥ (admmStep A L b G μ β s).1) +
      β * vecL2NormSq ((admmStep A L b G μ β s).2.1 - s.2.1) +
      2 * β * dotProduct ((admmStep A L b G μ β s).2.1 - s.2.1)
        (L *ᵥ (admmStep A L b G μ β s).1 - (admmStep A L b G μ β s).2.1) ≤
      admmLyapunov β tStar lamStar s.2.1 s.2.2 := by
  set s' := admmStep A L b G μ β s; let r' := L *ᵥ s'.1 - s'.2.1
  have hmono := dot_sub_nonneg_of_mem_subdiff M
    (admmStep_lam_mem_subdifferential A L b hprop hconv hlsc μ hβ s)
    (hsp.mem_subdifferential hprop.ne_bot hconv)
  have hx_inner : μ * vecL2NormSq (A *ᵥ (s'.1 - xStar)) +
      dotProduct (s'.2.2 - lamStar) (L *ᵥ s'.1 - tStar) =
      -β * dotProduct (s'.2.1 - s.2.1) (L *ᵥ s'.1 - tStar) := by
    have hd := congr_arg (fun v ↦ dotProduct v (s'.1 - xStar))
      (@sub_zero (N → ℝ) _ _ ▸
        congr_arg₂ (· - ·) (admmStep_normal_residual_eq hker b G hμ hβ s) hsp.normal_eq)
    rw [show (μ • (Aᵀ *ᵥ (A *ᵥ s'.1 - b)) + Lᵀ *ᵥ s'.2.2) -
        (μ • (Aᵀ *ᵥ (A *ᵥ xStar - b)) + Lᵀ *ᵥ lamStar) =
        μ • (Aᵀ *ᵥ (A *ᵥ (s'.1 - xStar))) + Lᵀ *ᵥ (s'.2.2 - lamStar) by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, mulVec_sub, smul_eq_mul]; ring,
      add_dotProduct, smul_dotProduct, smul_eq_mul, dot_transpose_mulVec A, ← vecL2NormSq_eq_dot,
      dot_transpose_mulVec L, mulVec_sub L, smul_dotProduct, smul_eq_mul, dot_transpose_mulVec L,
      mulVec_sub L, ← hsp.eq_mulVec, show s.2.1 - s'.2.1 = -(s'.2.1 - s.2.1) by abel,
      neg_dotProduct] at hd
    linarith only [hd]
  have hlam_sq : β⁻¹ * vecL2NormSq (s.2.2 - lamStar) = β⁻¹ * vecL2NormSq (s'.2.2 - lamStar) -
      2 * dotProduct (s'.2.2 - lamStar) r' + β * vecL2NormSq r' := by
    rw [show s.2.2 - lamStar = (s'.2.2 - lamStar) - β • r' by
        ext i; dsimp only [s', r']; rw [admmStep_snd_snd, admmStepLam_def]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      vecL2NormSq_sub, dotProduct_smul, smul_eq_mul, vecL2NormSq_smul]; field_simp [hβ.ne']
  have ht_sq : β * vecL2NormSq (s.2.1 - tStar) = β * vecL2NormSq (s'.2.1 - tStar) -
      2 * β * dotProduct (s'.2.1 - tStar) (s'.2.1 - s.2.1) + β * vecL2NormSq (s'.2.1 - s.2.1) := by
    rw [show s.2.1 - tStar = (s'.2.1 - tStar) - (s'.2.1 - s.2.1) by abel, vecL2NormSq_sub]; ring
  have hr_split : dotProduct (s'.2.2 - lamStar) r' =
      dotProduct (s'.2.2 - lamStar) (L *ᵥ s'.1 - tStar) -
      dotProduct (s'.2.2 - lamStar) (s'.2.1 - tStar) := by
    rw [← dotProduct_sub]; congr 1; dsimp only [r']; abel
  have ht_cross : β * dotProduct (s'.2.1 - s.2.1) (L *ᵥ s'.1 - tStar) -
      β * dotProduct (s'.2.1 - tStar) (s'.2.1 - s.2.1) = β * dotProduct (s'.2.1 - s.2.1) r' := by
    rw [← mul_sub, dotProduct_comm (s'.2.1 - tStar), ← dotProduct_sub]; congr 2; dsimp only [r']
    abel
  rw [admmLyapunov_def, admmLyapunov_def, show vecL2NormSq (s'.2.1 - L *ᵥ s'.1) = vecL2NormSq r' by
    rw [← vecL2NormSq_neg (s'.2.1 - L *ᵥ s'.1), neg_sub], hlam_sq, ht_sq]
  linarith only [hmono, hx_inner, hr_split, ht_cross]

/-- One-step ADMM Fejér monotonicity inequality valid from any initial primal–dual triple. -/
theorem admmLyapunov_admmStep_add_le (s : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    admmLyapunov β tStar lamStar (admmStep A L b G μ β s).2.1 (admmStep A L b G μ β s).2.2 +
      2 * μ * vecL2NormSq (A *ᵥ ((admmStep A L b G μ β s).1 - xStar)) +
      β * vecL2NormSq (L *ᵥ (admmStep A L b G μ β s).1 - s.2.1) ≤
      admmLyapunov β tStar lamStar s.2.1 s.2.2 := by
  have hbase := admmLyapunov_diff_ineq hker hprop hconv hlsc hμ hβ hsp s
  set s' := admmStep A L b G μ β s
  have hβcomb : β * vecL2NormSq (L *ᵥ s'.1 - s.2.1) = β * vecL2NormSq (s'.2.1 - L *ᵥ s'.1) +
      β * vecL2NormSq (s'.2.1 - s.2.1) + 2 * β * dotProduct (s'.2.1 - s.2.1) (L *ᵥ s'.1 - s'.2.1) :=
    by rw [show L *ᵥ s'.1 - s.2.1 = (s'.2.1 - s.2.1) + (L *ᵥ s'.1 - s'.2.1) by abel,
         vecL2NormSq_add, ← vecL2NormSq_neg (L *ᵥ s'.1 - s'.2.1), neg_sub]; ring
  linarith only [hbase, hβcomb]

private lemma admmLyapunov_step_le (s : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    admmLyapunov β tStar lamStar (admmStep A L b G μ β s).2.1 (admmStep A L b G μ β s).2.2 ≤
      admmLyapunov β tStar lamStar s.2.1 s.2.2 := by
  linarith only [admmLyapunov_admmStep_add_le hker hprop hconv hlsc hμ hβ hsp s,
    mul_nonneg (show 0 ≤ 2 * μ by positivity)
      (vecL2NormSq_nonneg (A *ᵥ ((admmStep A L b G μ β s).1 - xStar))),
    mul_nonneg hβ.le (vecL2NormSq_nonneg (L *ᵥ (admmStep A L b G μ β s).1 - s.2.1))]

/-- **Fundamental ADMM Fejér contraction inequality** when `s.2.2 ∈ ∂G(s.2.1)`. -/
theorem admmLyapunov_admmStep_add_residuals_le {s : (N → ℝ) × (M → ℝ) × (M → ℝ)}
    (hsub : s.2.2 ∈ TauCeti.subdifferential (dotPairing M) G s.2.1) :
    admmLyapunov β tStar lamStar (admmStep A L b G μ β s).2.1 (admmStep A L b G μ β s).2.2 +
      2 * μ * vecL2NormSq (A *ᵥ ((admmStep A L b G μ β s).1 - xStar)) +
      β * vecL2NormSq ((admmStep A L b G μ β s).2.1 - L *ᵥ (admmStep A L b G μ β s).1) +
      β * vecL2NormSq ((admmStep A L b G μ β s).2.1 - s.2.1) ≤
      admmLyapunov β tStar lamStar s.2.1 s.2.2 := by
  have hbase := admmLyapunov_diff_ineq hker hprop hconv hlsc hμ hβ hsp s
  have hmono := dot_sub_nonneg_of_mem_subdiff M
    (admmStep_lam_mem_subdifferential A L b hprop hconv hlsc μ hβ s) hsub
  rw [show (admmStep A L b G μ β s).2.2 - s.2.2 =
      β • (L *ᵥ (admmStep A L b G μ β s).1 - (admmStep A L b G μ β s).2.1) by
      rw [admmStep_snd_snd, admmStepLam_def]; ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
    smul_dotProduct, smul_eq_mul, dotProduct_comm] at hmono
  linarith only [hbase, hmono]

/-- Monotonicity (`Antitone`) of the ADMM Lyapunov energy along iterates. -/
theorem antitone_admmLyapunov_iterate (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    Antitone (fun k : ℕ ↦ admmLyapunov β tStar lamStar
      ((admmStep A L b G μ β)^[k] s₀).2.1 ((admmStep A L b G μ β)^[k] s₀).2.2) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact admmLyapunov_step_le hker hprop hconv hlsc hμ hβ hsp _

/-- Telescoping partial-sum bound for squared primal and dual residuals over horizon `K`. -/
theorem sum_admmStep_residuals_le (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (vecL2NormSq (((admmStep A L b G μ β)^[k + 2] s₀).2.1 -
          L *ᵥ ((admmStep A L b G μ β)^[k + 2] s₀).1) +
        vecL2NormSq (((admmStep A L b G μ β)^[k + 2] s₀).2.1 -
          ((admmStep A L b G μ β)^[k + 1] s₀).2.1))) ≤
      admmLyapunov β tStar lamStar s₀.2.1 s₀.2.2 / β := by
  refine sum_iterate_shift_le_div (admmStep A L b G μ β)
    (fun s ↦ admmLyapunov β tStar lamStar s.2.1 s.2.2) _ hβ
    (fun _ ↦ admmLyapunov_nonneg hβ.le tStar lamStar _ _) s₀
    (admmLyapunov_step_le hker hprop hconv hlsc hμ hβ hsp s₀) (fun k ↦ ?_) K
  have hsub : ((admmStep A L b G μ β)^[k + 1] s₀).2.2 ∈
      TauCeti.subdifferential (dotPairing M) G ((admmStep A L b G μ β)^[k + 1] s₀).2.1 := by
    rw [Function.iterate_succ_apply']
    exact admmStep_lam_mem_subdifferential A L b hprop hconv hlsc μ hβ _
  have hs := admmLyapunov_admmStep_add_residuals_le hker hprop hconv hlsc hμ hβ hsp hsub
  rw [← Function.iterate_succ_apply' (admmStep A L b G μ β) (k + 1) s₀] at hs
  rw [mul_add]; linarith only [hs, mul_nonneg (show 0 ≤ 2 * μ by positivity)
    (vecL2NormSq_nonneg (A *ᵥ (((admmStep A L b G μ β)^[k + 2] s₀).1 - xStar)))]

/-- Summability of shifted squared primal and dual residuals from step `k + 2`. -/
theorem summable_admmStep_residuals (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    Summable (fun k : ℕ ↦ vecL2NormSq (((admmStep A L b G μ β)^[k + 2] s₀).2.1 -
      L *ᵥ ((admmStep A L b G μ β)^[k + 2] s₀).1) + vecL2NormSq
      (((admmStep A L b G μ β)^[k + 2] s₀).2.1 - ((admmStep A L b G μ β)^[k + 1] s₀).2.1)) :=
  summable_of_sum_range_le (fun _ ↦ add_nonneg (vecL2NormSq_nonneg _) (vecL2NormSq_nonneg _))
    (sum_admmStep_residuals_le hker hprop hconv hlsc hμ hβ hsp s₀)

/-- Summability of squared primal and dual residuals indexed from step `k + 1`. -/
theorem summable_admmStep_residuals_succ (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    Summable (fun k : ℕ ↦ vecL2NormSq (((admmStep A L b G μ β)^[k + 1] s₀).2.1 -
      L *ᵥ ((admmStep A L b G μ β)^[k + 1] s₀).1) + vecL2NormSq
      (((admmStep A L b G μ β)^[k + 1] s₀).2.1 - ((admmStep A L b G μ β)^[k] s₀).2.1)) :=
  (summable_nat_add_iff 1).mp (summable_admmStep_residuals hker hprop hconv hlsc hμ hβ hsp s₀)

/-- Convergence of squared primal feasibility residual $\|t^{(k+1)} - L x^{(k+1)}\|_2^2 \to 0$. -/
theorem tendsto_admmStep_primal_residual_zero (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    Tendsto (fun k : ℕ ↦ vecL2NormSq (((admmStep A L b G μ β)^[k + 1] s₀).2.1 -
      L *ᵥ ((admmStep A L b G μ β)^[k + 1] s₀).1)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ vecL2NormSq_nonneg _)
    (fun _ ↦ le_add_of_nonneg_right (vecL2NormSq_nonneg _))
    (summable_admmStep_residuals_succ hker hprop hconv hlsc hμ hβ hsp s₀).tendsto_atTop_zero

/-- Convergence of squared dual step residual $\|t^{(k+1)} - t^{(k)}\|_2^2 \to 0$. -/
theorem tendsto_admmStep_dual_step_zero (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    Tendsto (fun k : ℕ ↦ vecL2NormSq (((admmStep A L b G μ β)^[k + 1] s₀).2.1 -
      ((admmStep A L b G μ β)^[k] s₀).2.1)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ vecL2NormSq_nonneg _)
    (fun _ ↦ le_add_of_nonneg_left (vecL2NormSq_nonneg _))
    (summable_admmStep_residuals_succ hker hprop hconv hlsc hμ hβ hsp s₀).tendsto_atTop_zero

/-- Convergence of squared fidelity discrepancy $\|A (x^{(k+1)} - x^*)\|_2^2 \to 0$. -/
theorem tendsto_admmStep_fidelity_diff_zero (s₀ : (N → ℝ) × (M → ℝ) × (M → ℝ)) :
    Tendsto (fun k : ℕ ↦ vecL2NormSq (A *ᵥ (((admmStep A L b G μ β)^[k + 1] s₀).1 - xStar)))
      atTop (𝓝 0) := by
  refine (summable_of_sum_range_le (c := admmLyapunov β tStar lamStar s₀.2.1 s₀.2.2 / (2 * μ))
    (fun _ ↦ vecL2NormSq_nonneg _) fun K ↦ sum_range_le_div_of_step
      (V := fun k ↦ admmLyapunov β tStar lamStar
        ((admmStep A L b G μ β)^[k] s₀).2.1 ((admmStep A L b G μ β)^[k] s₀).2.2)
      (by positivity : 0 < 2 * μ) le_rfl (fun _ ↦ admmLyapunov_nonneg hβ.le tStar lamStar _ _)
      (fun k ↦ ?_) K).tendsto_atTop_zero
  have hs := admmLyapunov_admmStep_add_le hker hprop hconv hlsc hμ hβ hsp
    ((admmStep A L b G μ β)^[k] s₀)
  rw [← Function.iterate_succ_apply' (admmStep A L b G μ β) k s₀] at hs
  linarith only [hs, mul_nonneg hβ.le (vecL2NormSq_nonneg
    (L *ᵥ ((admmStep A L b G μ β)^[k + 1] s₀).1 - ((admmStep A L b G μ β)^[k] s₀).2.1))]
end FejerConvergence

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses
/-- Non-degenerate positive witness for `Optimization.IsSplitConstrainedMin` on `Fin 2`. -/
theorem exists_isSplitConstrainedMin_fin2 :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → EReal)
      (μ : ℝ) (xStar tStar : Fin 2 → ℝ),
      0 < μ ∧ xStar ≠ 0 ∧ tStar ≠ 0 ∧ IsSplitConstrainedMin A L b G μ xStar tStar := by
  have h1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
  refine ⟨1, 1, ![2, 0], fun t ↦ ((vecL2NormSq t : ℝ) : EReal), 2, ![1, 0], ![1, 0],
    zero_lt_two, h1, h1, (isSplitConstrainedMin_iff _ _ _ _ _ _ _).mpr ⟨by simp, fun x ↦ ?_⟩⟩
  rw [admmCompositeObj_def, admmCompositeObj_def, one_mulVec, one_mulVec, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [vecL2NormSq_def, Fin.sum_univ_two, Pi.sub_apply, cons_val_zero, cons_val_one]
  nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]

/-- Negative non-tautology witness for `Optimization.IsSplitConstrainedMin` on `Fin 2`. -/
theorem exists_not_isSplitConstrainedMin_fin2 :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → EReal)
      (μ : ℝ) (xStar tStar : Fin 2 → ℝ), 0 < μ ∧ ¬ IsSplitConstrainedMin A L b G μ xStar tStar :=
  ⟨1, 1, 0, fun t ↦ ((vecL2NormSq t : ℝ) : EReal), 1, ![1, 0], 0,
    zero_lt_one, fun h ↦ by have := congr_fun h.eq_mulVec 0; simp at this⟩

/-- Non-degenerate positive witness for `Optimization.IsAugLagSaddlePoint` on `Fin 2`. -/
theorem exists_isAugLagSaddlePoint_fin2 :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → EReal)
      (μ β : ℝ) (xStar tStar lamStar : Fin 2 → ℝ), 0 < μ ∧ 0 < β ∧ xStar ≠ 0 ∧ tStar ≠ 0 ∧
        lamStar ≠ 0 ∧ IsAugLagSaddlePoint A L b G μ β xStar tStar lamStar := by
  have h1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
  have h2 : (![2, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
  refine ⟨1, 1, ![2, 0], fun t ↦ ((vecL2NormSq t : ℝ) : EReal), 2, 1,
    ![1, 0], ![1, 0], ![2, 0], zero_lt_two, zero_lt_one, h1, h1, h2, ?_⟩
  apply isAugLagSaddlePoint_of_kkt zero_le_two zero_le_one (by simp)
  · ext i; fin_cases i <;> simp; norm_num
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro t'
    simp only [dotPairing_apply, vecL2NormSq_def, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      cons_val_zero, cons_val_one]; nlinarith [sq_nonneg (t' 0 - 1), sq_nonneg (t' 1)]

/-- Negative non-tautology witness for `Optimization.IsAugLagSaddlePoint` on `Fin 2`. -/
theorem exists_not_isAugLagSaddlePoint_fin2 :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → EReal)
      (μ β : ℝ) (xStar tStar lamStar : Fin 2 → ℝ),
      0 < μ ∧ 0 < β ∧ ¬ IsAugLagSaddlePoint A L b G μ β xStar tStar lamStar :=
  ⟨1, 1, 0, fun t ↦ ((vecL2NormSq t : ℝ) : EReal), 1, 1, ![1, 0], 0, 0,
    zero_lt_one, zero_lt_one, fun h ↦ by have := congr_fun h.eq_mulVec 0; simp at this⟩
end Witnesses

end Optimization
