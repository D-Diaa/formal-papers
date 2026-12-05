module

public import PaperLib.Probability.SingularSPDE.Sewing.Basic

import PaperLib.Probability.SingularSPDE.Sewing.Additivity
import Mathlib.Algebra.BigOperators.Field

/-!
# Hairer's Regularity Structures, Analytical Models, and Metric Reconstruction

This module formalizes finite graded regularity structures on dependent Banach product spaces
$\prod_{a \in I} T_a$, strictly lower-triangular structure operators and their explicit finite
Neumann group inverses, algebraic and analytical models over pseudometric spaces, $\gamma$-modelled
distributions, the canonical one-dimensional polynomial Taylor regularity structure, and Hairer's
increment-based metric reconstruction theorem on compact intervals together with its sharpness
below exponent $1$.

## Main declarations

* `ProbabilityTheory.gradedProj`, `ProbabilityTheory.gradedSingle`,
  `ProbabilityTheory.IsStrictlyLowerTriangular`,
  `ProbabilityTheory.isStrictlyLowerTriangular_iff_gradedSingle`: homogeneous coordinate
  projections, inclusions, and strict lower-triangularity on $\prod_{a \in I} T_a$.
* `ProbabilityTheory.IsAlgebraicModelOn`, `ProbabilityTheory.IsAnalyticalModelOn`,
  `ProbabilityTheory.HasModelledBoundOn`, `ProbabilityTheory.IsModelledDistributionOn`,
  `ProbabilityTheory.IsTruncatedAtOn`: algebraic models, analytical scaling models, and
  $\gamma$-modelled distributions over subsets of pseudometric spaces.
* `ProbabilityTheory.isStrictlyLowerTriangular_id`,
  `ProbabilityTheory.IsStrictlyLowerTriangular.comp`,
  `ProbabilityTheory.IsStrictlyLowerTriangular.sub_id_pow_card_eq_zero`,
  `ProbabilityTheory.triangularInv`,
  `ProbabilityTheory.IsStrictlyLowerTriangular.comp_triangularInv`,
  `ProbabilityTheory.IsStrictlyLowerTriangular.triangularInv_comp`,
  `ProbabilityTheory.IsStrictlyLowerTriangular.triangularInv`,
  `ProbabilityTheory.IsAlgebraicModelOn.transport_inv_eq`: unipotent group closure, nilpotency of
  $\Gamma - \mathrm{id}$, and explicit finite Neumann inversion.
* `ProbabilityTheory.polyIntDeg`, `ProbabilityTheory.polyTaylorTransport`,
  `ProbabilityTheory.polyTaylorIncrement`, `ProbabilityTheory.polyTaylorTransport_comp`,
  `ProbabilityTheory.polyTaylorIncrement_sub_eq`,
  `ProbabilityTheory.isAnalyticalModelOn_polyTaylor`: the one-dimensional polynomial Taylor model.
* `ProbabilityTheory.modelLocalGerm`, `ProbabilityTheory.reconstructMap`,
  `ProbabilityTheory.sewingCoboundary_modelLocalGerm`,
  `ProbabilityTheory.hasSewingBoundOn_modelLocalGerm`,
  `ProbabilityTheory.isAdditiveOn_reconstructMap`, `ProbabilityTheory.norm_reconstructMap_sub_le`,
  `ProbabilityTheory.eq_reconstructMap_of_isAdditiveOn_of_sub_bound`,
  `ProbabilityTheory.existsUnique_reconstruct_on_Icc`, `ProbabilityTheory.reconstructMap_add`,
  `ProbabilityTheory.reconstructMap_smul`,
  `ProbabilityTheory.exists_ne_additive_reconstruction_of_le_one`: Hairer's metric reconstruction
  theorem for $\gamma > 1$ and sharp non-uniqueness for $0 < \gamma \le 1$.

## References

* M. Gubinelli, "Controlling rough paths", *J. Funct. Anal.* 216(1) (2004), 86–140.
* M. Hairer, "A theory of regularity structures", *Invent. Math.* 198(2) (2014), 269–504.
* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020.
-/

public section

open Finset Filter ContinuousLinearMap
open scoped Topology

namespace ProbabilityTheory

/-! ### Graded model spaces and strictly lower-triangular structure operators -/

section GradedProjections
variable {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
/-- Homogeneous coordinate projection $Q_b \colon \prod_{a \in I} T_a \to T_b$. -/
@[expose] def gradedProj (b : I) : (∀ a, T a) →L[ℝ] T b := ContinuousLinearMap.proj b

/-- Definitional unfolding of `gradedProj`. -/
lemma gradedProj_def (b : I) : gradedProj (T := T) b = ContinuousLinearMap.proj b := by rfl

/-- Evaluation of `gradedProj b` at $\tau$ extracts coordinate $\tau_b$. -/
@[simp, grind =] theorem gradedProj_apply (b : I) (τ : ∀ a, T a) :
    gradedProj b τ = τ b := by rfl

/-- Canonical coordinate inclusion $\iota_a \colon T_a \to \prod_{b \in I} T_b$. -/
def gradedSingle [DecidableEq I] (a : I) : T a →L[ℝ] (∀ b, T b) := ContinuousLinearMap.single ℝ T a

/-- Definitional unfolding of `gradedSingle`. -/
lemma gradedSingle_def [DecidableEq I] (a : I) :
    gradedSingle (T := T) a = ContinuousLinearMap.single ℝ T a := by rfl

/-- Evaluation of `gradedSingle a v` as `Pi.single a v`. -/
@[simp, grind =] theorem gradedSingle_apply [DecidableEq I] (a : I) (v : T a) :
    gradedSingle a v = Pi.single a v := by rfl

/-- Diagonal coordinate of `gradedSingle a v` equals $v$. -/
@[grind =] theorem gradedSingle_apply_same [DecidableEq I] (a : I) (v : T a) :
    gradedSingle a v a = v := Pi.single_eq_same a v

/-- Off-diagonal coordinate ($b \ne a$) of `gradedSingle a v` vanishes. -/
@[grind =] theorem gradedSingle_apply_of_ne [DecidableEq I] {a b : I} (v : T a) (h : b ≠ a) :
    gradedSingle a v b = 0 := Pi.single_eq_of_ne h v

/-- Composing `gradedProj a` with `gradedSingle a` is the identity on $T_a$. -/
@[simp, grind =] theorem gradedProj_comp_gradedSingle_same [DecidableEq I] (a : I) :
    (gradedProj (T := T) a).comp (gradedSingle a) = ContinuousLinearMap.id ℝ (T a) := by ext; simp

/-- Composing `gradedProj b` with `gradedSingle a` vanishes for $b \ne a$. -/
theorem gradedProj_comp_gradedSingle_of_ne [DecidableEq I] {a b : I} (h : b ≠ a) :
    (gradedProj (T := T) b).comp (gradedSingle a) = 0 := by ext; simp [Pi.single_eq_of_ne h]

/-- Homogeneous resolution of the identity $\sum_{a \in I} \iota_a(Q_a \tau) = \tau$. -/
theorem sum_gradedSingle_gradedProj [Fintype I] [DecidableEq I] (τ : ∀ a, T a) :
    ∑ a : I, gradedSingle a (gradedProj a τ) = τ := by ext b; simp [Finset.sum_apply]

/-- Expanding a continuous linear map out of $\prod_{a \in I} T_a$ across coordinates. -/
theorem sum_map_gradedSingle_gradedProj [Fintype I] [DecidableEq I]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (∀ a, T a) →L[ℝ] E) (τ : ∀ a, T a) :
    ∑ a : I, L (gradedSingle a (gradedProj a τ)) = L τ := by
  rw [← map_sum, sum_gradedSingle_gradedProj]

/-- Hairer's **strict lower-triangularity property** with respect to $\mathrm{deg}$. -/
@[expose] def IsStrictlyLowerTriangular (deg : I → ℝ) (Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)) : Prop :=
  ∀ (τ : ∀ a, T a) (b : I), (∀ a : I, deg b < deg a → τ a = 0) → Γ τ b = τ b

/-- Definitional unfolding of `IsStrictlyLowerTriangular`. -/
lemma isStrictlyLowerTriangular_def (deg : I → ℝ) (Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)) :
    IsStrictlyLowerTriangular deg Γ =
      ∀ (τ : ∀ a, T a) (b : I), (∀ a : I, deg b < deg a → τ a = 0) → Γ τ b = τ b := rfl

/-- Characterization of `IsStrictlyLowerTriangular` by invariance of top-degree coordinates. -/
@[simp, grind =] theorem isStrictlyLowerTriangular_iff {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} : IsStrictlyLowerTriangular deg Γ ↔
      ∀ (τ : ∀ a, T a) (b : I), (∀ a : I, deg b < deg a → τ a = 0) → Γ τ b = τ b := Iff.rfl

/-- $(\Gamma \tau)_b$ depends only on $\tau_b$ and coordinates of higher homogeneity. -/
theorem IsStrictlyLowerTriangular.congr_apply {deg : I → ℝ} {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)}
    (hΓ : IsStrictlyLowerTriangular deg Γ) {τ₁ τ₂ : ∀ a, T a} {b : I} (hb : τ₁ b = τ₂ b)
    (hgt : ∀ a : I, deg b < deg a → τ₁ a = τ₂ a) : Γ τ₁ b = Γ τ₂ b := by
  have hdiff := hΓ (τ₁ - τ₂) b fun a hba ↦ sub_eq_zero.mpr (hgt a hba)
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hb, sub_self] at hdiff; exact sub_eq_zero.mp hdiff

/-- If $\tau_a = 0$ for all $\mathrm{deg}(a) \ge \mathrm{deg}(b)$, then $(\Gamma \tau)_b = 0$. -/
theorem IsStrictlyLowerTriangular.apply_eq_zero {deg : I → ℝ} {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)}
    (hΓ : IsStrictlyLowerTriangular deg Γ) {τ : ∀ a, T a} {b : I}
    (hge : ∀ a : I, deg b ≤ deg a → τ a = 0) : Γ τ b = 0 := by
  rw [hΓ τ b fun a hlt ↦ hge a hlt.le, hge b le_rfl]

/-- Diagonal block identity $(\Gamma(\iota_b v))_b = v$ for a strictly lower-triangular operator. -/
theorem IsStrictlyLowerTriangular.gradedSingle_same [DecidableEq I] {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) (b : I) (v : T b) :
    Γ (gradedSingle b v) b = v := by
  rw [hΓ (gradedSingle b v) b fun a hba ↦ gradedSingle_apply_of_ne v (fun h ↦ hba.ne (h ▸ rfl))]
  exact gradedSingle_apply_same b v

/-- Off-diagonal block vanishing $(\Gamma(\iota_a v))_b = 0$ when $a \ne b$ and
$\mathrm{deg}(a) \le \mathrm{deg}(b)$. -/
theorem IsStrictlyLowerTriangular.gradedSingle_of_le_of_ne [DecidableEq I] {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ)
    {a b : I} (hdeg : deg a ≤ deg b) (hne : a ≠ b) (v : T a) : Γ (gradedSingle a v) b = 0 := by
  rw [hΓ (gradedSingle a v) b fun c hbc ↦
    gradedSingle_apply_of_ne v (fun hca ↦ (not_lt_of_ge hdeg) (hca ▸ hbc))]
  exact gradedSingle_apply_of_ne v hne.symm

/-- **Matrix-block characterization of strict lower-triangularity** on a finite graded space. -/
theorem isStrictlyLowerTriangular_iff_gradedSingle [Finite I] [DecidableEq I] {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} :
    IsStrictlyLowerTriangular deg Γ ↔ (∀ (b : I) (v : T b), Γ (gradedSingle b v) b = v) ∧
      (∀ (a b : I) (v : T a), deg a ≤ deg b → a ≠ b → Γ (gradedSingle a v) b = 0) := by
  cases nonempty_fintype I
  refine ⟨fun hΓ ↦ ⟨hΓ.gradedSingle_same, fun a b v hle hne ↦
    hΓ.gradedSingle_of_le_of_ne hle hne v⟩, fun ⟨hdiag, hoff⟩ τ b hτ ↦ ?_⟩
  conv_lhs => rw [← sum_gradedSingle_gradedProj τ, map_sum]
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · exact hdiag b (τ b)
  · exact fun a _ hab ↦ (lt_or_ge (deg b) (deg a)).elim
      (fun hgt ↦ by simp [gradedProj_apply, hτ a hgt]) (fun hle ↦ hoff a b (τ a) hle hab)
  · exact fun hb ↦ absurd (mem_univ b) hb

/-- The identity operator on $\prod_{a \in I} T_a$ is strictly lower-triangular. -/
theorem isStrictlyLowerTriangular_id (deg : I → ℝ) :
    IsStrictlyLowerTriangular (T := T) deg (ContinuousLinearMap.id ℝ (∀ a, T a)) := fun _ _ _ ↦ rfl

/-- Composition of strictly lower-triangular operators is strictly lower-triangular. -/
theorem IsStrictlyLowerTriangular.comp {deg : I → ℝ} {Γ₁ Γ₂ : (∀ a, T a) →L[ℝ] (∀ a, T a)}
    (hΓ₁ : IsStrictlyLowerTriangular deg Γ₁) (hΓ₂ : IsStrictlyLowerTriangular deg Γ₂) :
    IsStrictlyLowerTriangular deg (Γ₁.comp Γ₂) := fun τ b hτ ↦ by
  rw [comp_apply, hΓ₁ (Γ₂ τ) b fun a hba ↦ ?_, hΓ₂ τ b hτ]
  rw [hΓ₂ τ a fun c hac ↦ hτ c (hba.trans hac), hτ a hba]

private lemma strict_sub_id_vanish {deg : I → ℝ} {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)}
    (hΓ : IsStrictlyLowerTriangular deg Γ) (τ : ∀ a, T a) (b : I)
    (hτ : ∀ a : I, deg b < deg a → τ a = 0) :
    (Γ - ContinuousLinearMap.id ℝ (∀ a, T a)) τ b = 0 := by simp [sub_apply, hΓ τ b hτ]

private lemma pow_sub_id_vanish_of_vanish_gt {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) :
    ∀ {k : ℕ}, 0 < k → ∀ (τ : ∀ a, T a) (b : I), (∀ a : I, deg b < deg a → τ a = 0) →
      (((Γ - ContinuousLinearMap.id ℝ (∀ a, T a)) ^ k) τ) b = 0
  | 0, hk, _, _, _ => absurd hk (lt_irrefl 0)
  | 1, _, τ, b, hτ => by rw [pow_one]; exact strict_sub_id_vanish hΓ τ b hτ
  | k + 2, _, τ, b, hτ => by
    rw [pow_succ']; exact strict_sub_id_vanish hΓ _ b fun a hba ↦
      pow_sub_id_vanish_of_vanish_gt hΓ (Nat.succ_pos k) τ a fun c hac ↦ hτ c (hba.trans hac)

section FiniteNeumann
variable [Fintype I]
private lemma pow_sub_id_vanish_of_card_lt {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) :
    ∀ (r : ℕ) (τ : ∀ a, T a) (b : I), (univ.filter (fun a : I ↦ deg b < deg a)).card < r →
      (((Γ - ContinuousLinearMap.id ℝ (∀ a, T a)) ^ r) τ) b = 0
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | r + 1, τ, b, hr => by
    rw [pow_succ']
    refine strict_sub_id_vanish hΓ _ b fun a hba ↦ pow_sub_id_vanish_of_card_lt hΓ r τ a ?_
    have hsub : univ.filter (fun c : I ↦ deg a < deg c) ⊂
        univ.filter (fun c : I ↦ deg b < deg c) :=
      Finset.ssubset_iff_of_subset
        (fun c hc ↦ mem_filter.mpr ⟨mem_univ c, hba.trans (mem_filter.mp hc).2⟩) |>.mpr
        ⟨a, mem_filter.mpr ⟨mem_univ a, hba⟩, by simp⟩
    have hlt := Finset.card_lt_card hsub; omega

/-- **Unipotent nilpotency**: $(\Gamma - \mathrm{id})^{|I|} = 0$ on a finite graded space. -/
theorem IsStrictlyLowerTriangular.sub_id_pow_card_eq_zero {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) :
    (Γ - ContinuousLinearMap.id ℝ (∀ a, T a)) ^ Fintype.card I = 0 := by
  ext τ b; simp only [zero_apply, Pi.zero_apply]
  apply pow_sub_id_vanish_of_card_lt hΓ (Fintype.card I) τ b
  simpa using Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (subset_univ _) |>.mpr ⟨b, mem_univ b, by simp⟩)

/-- Explicit finite Neumann inverse
$\Gamma^{-1} = \sum_{k=0}^{|I| - 1} (-1)^k (\Gamma - \mathrm{id})^k$. -/
noncomputable def triangularInv (Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)) : (∀ a, T a) →L[ℝ] (∀ a, T a) :=
  ∑ k ∈ range (Fintype.card I), (-1 : ℝ) ^ k • (Γ - ContinuousLinearMap.id ℝ (∀ a, T a)) ^ k

/-- Definitional unfolding of `triangularInv`. -/
lemma triangularInv_def (Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)) :
    triangularInv Γ = ∑ k ∈ range (Fintype.card I),
      (-1 : ℝ) ^ k • (Γ - ContinuousLinearMap.id ℝ (∀ a, T a)) ^ k := by rfl

/-- The finite Neumann inverse of the identity operator is the identity. -/
@[simp, grind =] theorem triangularInv_id :
    triangularInv (ContinuousLinearMap.id ℝ (∀ a, T a)) = ContinuousLinearMap.id ℝ (∀ a, T a) := by
  ext τ b; rw [triangularInv_def, sub_self, sum_apply, Finset.sum_apply]
  by_cases hcard : Fintype.card I = 0
  · exact IsEmpty.elim (Fintype.card_eq_zero_iff.mp hcard) b
  · rw [Finset.sum_eq_single 0]
    · simp [one_def]
    · intro k _ hk0; simp [zero_pow hk0]
    · exact fun h0 ↦ absurd (mem_range.mpr (Nat.pos_of_ne_zero hcard)) h0

private lemma one_add_mul_neumann_sum {M : Type*} [Ring M] [Module ℝ M]
    [SMulCommClass ℝ M M] [IsScalarTower ℝ M M] (N : M) :
    ∀ m : ℕ, (1 + N) * (∑ k ∈ range m, (-1 : ℝ) ^ k • N ^ k) = 1 - (-1 : ℝ) ^ m • N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, mul_add, one_add_mul_neumann_sum N m, mul_smul_comm, add_mul, one_mul,
      ← pow_succ', pow_succ (-1 : ℝ) m, mul_neg_one, neg_smul, smul_add]; abel

private lemma neumann_sum_mul_one_add {M : Type*} [Ring M] [Module ℝ M]
    [SMulCommClass ℝ M M] [IsScalarTower ℝ M M] (N : M) :
    ∀ m : ℕ, (∑ k ∈ range m, (-1 : ℝ) ^ k • N ^ k) * (1 + N) = 1 - (-1 : ℝ) ^ m • N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, add_mul, neumann_sum_mul_one_add N m, smul_mul_assoc, mul_add, mul_one,
      ← pow_succ, pow_succ (-1 : ℝ) m, mul_neg_one, neg_smul, smul_add]; abel

/-- Right inverse law $\Gamma \circ \Gamma^{-1} = \mathrm{id}$. -/
theorem IsStrictlyLowerTriangular.comp_triangularInv {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) :
    Γ.comp (triangularInv Γ) = ContinuousLinearMap.id ℝ (∀ a, T a) := by
  let N := Γ - ContinuousLinearMap.id ℝ (∀ a, T a)
  have hΓ_eq : Γ = 1 + N := by ext; simp [N, one_def]
  change Γ * triangularInv Γ = 1
  rw [triangularInv_def, show Γ - ContinuousLinearMap.id ℝ (∀ a, T a) = N from rfl,
    hΓ_eq, one_add_mul_neumann_sum N (Fintype.card I), hΓ.sub_id_pow_card_eq_zero, smul_zero,
    sub_zero]

/-- Left inverse law $\Gamma^{-1} \circ \Gamma = \mathrm{id}$. -/
theorem IsStrictlyLowerTriangular.triangularInv_comp {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) :
    (triangularInv Γ).comp Γ = ContinuousLinearMap.id ℝ (∀ a, T a) := by
  let N := Γ - ContinuousLinearMap.id ℝ (∀ a, T a)
  have hΓ_eq : Γ = 1 + N := by ext; simp [N, one_def]
  change triangularInv Γ * Γ = 1
  rw [triangularInv_def, show Γ - ContinuousLinearMap.id ℝ (∀ a, T a) = N from rfl,
    hΓ_eq, neumann_sum_mul_one_add N (Fintype.card I), hΓ.sub_id_pow_card_eq_zero, smul_zero,
    sub_zero]

/-- `triangularInv Γ` remains strictly lower-triangular whenever $\Gamma$ is. -/
theorem IsStrictlyLowerTriangular.triangularInv {deg : I → ℝ}
    {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)} (hΓ : IsStrictlyLowerTriangular deg Γ) :
    IsStrictlyLowerTriangular deg (ProbabilityTheory.triangularInv Γ) := fun τ b hτ ↦ by
  rw [triangularInv_def, sum_apply, Finset.sum_apply]
  by_cases hcard : Fintype.card I = 0
  · exact IsEmpty.elim (Fintype.card_eq_zero_iff.mp hcard) b
  · rw [Finset.sum_eq_single 0]
    · simp [one_def]
    · exact fun k _ hk0 ↦ by rw [smul_apply, Pi.smul_apply,
        pow_sub_id_vanish_of_vanish_gt hΓ (Nat.pos_of_ne_zero hk0) τ b hτ, smul_zero]
    · exact fun h0 ↦ absurd (mem_range.mpr (Nat.pos_of_ne_zero hcard)) h0

end FiniteNeumann
end GradedProjections

/-! ### Algebraic models, analytical scaling models, and $\gamma$-modelled distributions -/

section AlgebraicModels
variable {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {X : Type*} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Algebraic pre-model** $(P, \Gamma)$ on $S \subseteq X$: Chen's transport law, strict
lower-triangularity, diagonal vanishing $P_x(x) = 0$, and algebraic recentering. -/
@[expose] def IsAlgebraicModelOn (deg : I → ℝ) (S : Set X) (P : X → X → ((∀ a, T a) →L[ℝ] E))
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) : Prop :=
  (∀ x ∈ S, Γ x x = ContinuousLinearMap.id ℝ (∀ a, T a)) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (Γ x y).comp (Γ y z) = Γ x z) ∧
  (∀ x ∈ S, ∀ y ∈ S, IsStrictlyLowerTriangular deg (Γ x y)) ∧ (∀ x ∈ S, P x x = 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ τ, P x z (Γ x y τ) - P x y (Γ x y τ) = P y z τ - P y y τ)

/-- Definitional unfolding of `IsAlgebraicModelOn`. -/
lemma isAlgebraicModelOn_def (deg : I → ℝ) (S : Set X)
    (P : X → X → ((∀ a, T a) →L[ℝ] E)) (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) :
    IsAlgebraicModelOn deg S P Γ = ((∀ x ∈ S, Γ x x = ContinuousLinearMap.id ℝ (∀ a, T a)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (Γ x y).comp (Γ y z) = Γ x z) ∧
      (∀ x ∈ S, ∀ y ∈ S, IsStrictlyLowerTriangular deg (Γ x y)) ∧ (∀ x ∈ S, P x x = 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ τ, P x z (Γ x y τ) - P x y (Γ x y τ) = P y z τ - P y y τ)) :=
  rfl

/-- Characterization of `IsAlgebraicModelOn` by transport cocycle, lower-triangularity, diagonal
vanishing, and recentering. -/
@[simp, grind =] theorem isAlgebraicModelOn_iff {deg : I → ℝ} {S : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)} {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} :
    IsAlgebraicModelOn deg S P Γ ↔ (∀ x ∈ S, Γ x x = ContinuousLinearMap.id ℝ (∀ a, T a)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (Γ x y).comp (Γ y z) = Γ x z) ∧
      (∀ x ∈ S, ∀ y ∈ S, IsStrictlyLowerTriangular deg (Γ x y)) ∧ (∀ x ∈ S, P x x = 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ τ, P x z (Γ x y τ) - P x y (Γ x y τ) = P y z τ - P y y τ) :=
  Iff.rfl

/-- Subset monotonicity of `IsAlgebraicModelOn`. -/
theorem IsAlgebraicModelOn.mono {deg : I → ℝ} {S U : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)} {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (h : IsAlgebraicModelOn deg U P Γ) (hSU : S ⊆ U) : IsAlgebraicModelOn deg S P Γ :=
  ⟨fun x hx ↦ h.1 x (hSU hx), fun x hx y hy z hz ↦ h.2.1 x (hSU hx) y (hSU hy) z (hSU hz),
   fun x hx y hy ↦ h.2.2.1 x (hSU hx) y (hSU hy), fun x hx ↦ h.2.2.2.1 x (hSU hx),
   fun x hx y hy z hz ↦ h.2.2.2.2 x (hSU hx) y (hSU hy) z (hSU hz)⟩

/-- Recentering identity with $P_y(y)(\tau) = 0$ simplified away. -/
theorem IsAlgebraicModelOn.recenter_eq {deg : I → ℝ} {S : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)} {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (h : IsAlgebraicModelOn deg S P Γ)
    {x y z : X} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (τ : ∀ a, T a) :
    P x z (Γ x y τ) - P x y (Γ x y τ) = P y z τ := by
  rw [h.2.2.2.2 x hx y hy z hz τ, h.2.2.2.1 y hy, zero_apply, sub_zero]

/-- In any algebraic model over a finite graded space, $\Gamma_{y, x} = \Gamma_{x, y}^{-1}$. -/
theorem IsAlgebraicModelOn.transport_inv_eq [Fintype I] {deg : I → ℝ} {S : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)} {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (h : IsAlgebraicModelOn deg S P Γ) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Γ y x = triangularInv (Γ x y) := by
  have hcomp : (Γ x y).comp (Γ y x) = ContinuousLinearMap.id ℝ (∀ a, T a) := by
    rw [h.2.1 x hx y hy x hx, h.1 x hx]
  calc Γ y x = ((triangularInv (Γ x y)).comp (Γ x y)).comp (Γ y x) := by
        rw [(h.2.2.1 x hx y hy).triangularInv_comp]; rfl
    _ = (triangularInv (Γ x y)).comp ((Γ x y).comp (Γ y x)) := by rw [comp_assoc]
    _ = triangularInv (Γ x y) := by rw [hcomp]; rfl

end AlgebraicModels

section AnalyticalModelsAndDistributions
variable {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {X : Type*} [PseudoMetricSpace X] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Analytical model** $(P, \Gamma)$ on $S \subseteq X$ with constants $C_P, C_\Gamma \ge 0$. -/
@[expose] def IsAnalyticalModelOn (deg : I → ℝ) (S : Set X) (P : X → X → ((∀ a, T a) →L[ℝ] E))
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (CP CΓ : ℝ) : Prop :=
  IsAlgebraicModelOn deg S P Γ ∧ 0 ≤ CP ∧ 0 ≤ CΓ ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ a (τ : ∀ c, T c),
    (∀ c, c ≠ a → τ c = 0) → ‖P x y τ‖ ≤ CP * ‖τ a‖ * dist x y ^ deg a) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ a b, deg b < deg a → ∀ τ : ∀ c, T c,
    (∀ c, c ≠ a → τ c = 0) → ‖Γ x y τ b‖ ≤ CΓ * ‖τ a‖ * dist x y ^ (deg a - deg b))

/-- Definitional unfolding of `IsAnalyticalModelOn`. -/
lemma isAnalyticalModelOn_def (deg : I → ℝ) (S : Set X) (P : X → X → ((∀ a, T a) →L[ℝ] E))
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (CP CΓ : ℝ) :
    IsAnalyticalModelOn deg S P Γ CP CΓ = (IsAlgebraicModelOn deg S P Γ ∧ 0 ≤ CP ∧ 0 ≤ CΓ ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ a (τ : ∀ c, T c),
        (∀ c, c ≠ a → τ c = 0) → ‖P x y τ‖ ≤ CP * ‖τ a‖ * dist x y ^ deg a) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ a b, deg b < deg a → ∀ τ : ∀ c, T c,
        (∀ c, c ≠ a → τ c = 0) → ‖Γ x y τ b‖ ≤ CΓ * ‖τ a‖ * dist x y ^ (deg a - deg b))) := rfl

/-- Characterization of `IsAnalyticalModelOn` by algebraic model laws and analytic bounds. -/
@[simp, grind =] theorem isAnalyticalModelOn_iff {deg : I → ℝ} {S : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {CP CΓ : ℝ} :
    IsAnalyticalModelOn deg S P Γ CP CΓ ↔ IsAlgebraicModelOn deg S P Γ ∧ 0 ≤ CP ∧ 0 ≤ CΓ ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ a (τ : ∀ c, T c),
        (∀ c, c ≠ a → τ c = 0) → ‖P x y τ‖ ≤ CP * ‖τ a‖ * dist x y ^ deg a) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ a b, deg b < deg a → ∀ τ : ∀ c, T c,
        (∀ c, c ≠ a → τ c = 0) → ‖Γ x y τ b‖ ≤ CΓ * ‖τ a‖ * dist x y ^ (deg a - deg b)) := Iff.rfl

/-- Subset monotonicity of `IsAnalyticalModelOn`. -/
theorem IsAnalyticalModelOn.mono {deg : I → ℝ} {S U : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {CP CΓ : ℝ}
    (h : IsAnalyticalModelOn deg U P Γ CP CΓ) (hSU : S ⊆ U) : IsAnalyticalModelOn deg S P Γ CP CΓ :=
  ⟨h.1.mono hSU, h.2.1, h.2.2.1, fun x hx y hy ↦ h.2.2.2.1 x (hSU hx) y (hSU hy),
   fun x hx y hy ↦ h.2.2.2.2 x (hSU hx) y (hSU hy)⟩

/-- Coordinate-inclusion evaluation bound
$\|P_x(y)(\iota_a v)\| \le C_P \|v\| d(x, y)^{\mathrm{deg}(a)}$. -/
theorem IsAnalyticalModelOn.norm_eval_gradedSingle_le [DecidableEq I] {deg : I → ℝ} {S : Set X}
    {P : X → X → ((∀ a, T a) →L[ℝ] E)}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {CP CΓ : ℝ}
    (h : IsAnalyticalModelOn deg S P Γ CP CΓ)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (a : I) (v : T a) :
    ‖P x y (gradedSingle a v)‖ ≤ CP * ‖v‖ * dist x y ^ deg a := by
  simpa only [gradedSingle_apply_same] using
    h.2.2.2.1 x hx y hy a (gradedSingle a v) (fun c hca ↦ gradedSingle_apply_of_ne v hca)

/-- Coordinate-inclusion transport bound for $\mathrm{deg}(b) < \mathrm{deg}(a)$. -/
theorem IsAnalyticalModelOn.norm_transport_gradedSingle_le [DecidableEq I] {deg : I → ℝ}
    {S : Set X} {P : X → X → ((∀ a, T a) →L[ℝ] E)}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {CP CΓ : ℝ}
    (h : IsAnalyticalModelOn deg S P Γ CP CΓ)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {a b : I} (hba : deg b < deg a) (v : T a) :
    ‖Γ x y (gradedSingle a v) b‖ ≤ CΓ * ‖v‖ * dist x y ^ (deg a - deg b) := by
  simpa only [gradedSingle_apply_same] using
    h.2.2.2.2 x hx y hy a b hba (gradedSingle a v) (fun c hca ↦ gradedSingle_apply_of_ne v hca)

/-- Quantitative $\gamma$-modelled distribution bound on $S \subseteq X$ with constant $C_f$. -/
@[expose] def HasModelledBoundOn (deg : I → ℝ) (S : Set X)
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ Cf : ℝ) (f : X → ∀ a, T a) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ b : I, deg b < γ → ‖f y b - Γ y x (f x) b‖ ≤ Cf * dist x y ^ (γ - deg b)

/-- Definitional unfolding of `HasModelledBoundOn`. -/
lemma hasModelledBoundOn_def (deg : I → ℝ) (S : Set X)
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ Cf : ℝ) (f : X → ∀ a, T a) :
    HasModelledBoundOn deg S Γ γ Cf f = ∀ x ∈ S, ∀ y ∈ S, ∀ b : I, deg b < γ →
      ‖f y b - Γ y x (f x) b‖ ≤ Cf * dist x y ^ (γ - deg b) := rfl

/-- Characterization of `HasModelledBoundOn` by the $\gamma$-transport difference bound on $S$. -/
@[simp, grind =] theorem hasModelledBoundOn_iff {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ Cf : ℝ} {f : X → ∀ a, T a} :
    HasModelledBoundOn deg S Γ γ Cf f ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ b : I, deg b < γ →
      ‖f y b - Γ y x (f x) b‖ ≤ Cf * dist x y ^ (γ - deg b) := Iff.rfl

/-- The zero section satisfies `HasModelledBoundOn` for every $C_f \ge 0$. -/
theorem hasModelledBoundOn_zero {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ Cf : ℝ} (hCf : 0 ≤ Cf) :
    HasModelledBoundOn deg S Γ γ Cf (0 : X → ∀ a, T a) := fun _ _ _ _ _ _ ↦ by
  simp only [Pi.zero_apply, map_zero, sub_self, norm_zero]
  exact mul_nonneg hCf (Real.rpow_nonneg dist_nonneg _)

/-- Closure of `HasModelledBoundOn` under addition. -/
theorem HasModelledBoundOn.add {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ Cf Cg : ℝ} {f g : X → ∀ a, T a}
    (hf : HasModelledBoundOn deg S Γ γ Cf f) (hg : HasModelledBoundOn deg S Γ γ Cg g) :
    HasModelledBoundOn deg S Γ γ (Cf + Cg) (f + g) := fun x hx y hy b hb ↦ by
  have hdecomp : (f + g) y b - Γ y x ((f + g) x) b =
      (f y b - Γ y x (f x) b) + (g y b - Γ y x (g x) b) := by
    simp only [Pi.add_apply, map_add]; abel
  rw [hdecomp, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf x hx y hy b hb) (hg x hx y hy b hb))

/-- Closure of `HasModelledBoundOn` under real scalar multiplication. -/
theorem HasModelledBoundOn.smul {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ Cf : ℝ} (c : ℝ) {f : X → ∀ a, T a}
    (hf : HasModelledBoundOn deg S Γ γ Cf f) :
    HasModelledBoundOn deg S Γ γ (|c| * Cf) (c • f) := fun x hx y hy b hb ↦ by
  have hdecomp : (c • f) y b - Γ y x ((c • f) x) b = c • (f y b - Γ y x (f x) b) := by
    simp only [Pi.smul_apply, map_smul, smul_sub]
  rw [hdecomp, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x hx y hy b hb) (abs_nonneg c)

/-- Closure of `HasModelledBoundOn` under subtraction. -/
theorem HasModelledBoundOn.sub {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ Cf Cg : ℝ} {f g : X → ∀ a, T a}
    (hf : HasModelledBoundOn deg S Γ γ Cf f) (hg : HasModelledBoundOn deg S Γ γ Cg g) :
    HasModelledBoundOn deg S Γ γ (Cf + Cg) (f - g) := by
  rw [sub_eq_add_neg]; simpa using hf.add (hg.smul (-1 : ℝ))

/-- Membership in Hairer's space $\mathcal{D}^\gamma(\Gamma)$ on $S \subseteq X$. -/
@[expose] def IsModelledDistributionOn (deg : I → ℝ) (S : Set X)
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ : ℝ) (f : X → ∀ a, T a) : Prop :=
  ∃ Cf : ℝ, 0 ≤ Cf ∧ HasModelledBoundOn deg S Γ γ Cf f

/-- Definitional unfolding of `IsModelledDistributionOn`. -/
lemma isModelledDistributionOn_def (deg : I → ℝ) (S : Set X)
    (Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ : ℝ) (f : X → ∀ a, T a) :
    IsModelledDistributionOn deg S Γ γ f = ∃ Cf, 0 ≤ Cf ∧ HasModelledBoundOn deg S Γ γ Cf f := rfl

/-- Characterization of `IsModelledDistributionOn` by existence of a modelled bound constant. -/
@[simp, grind =] theorem isModelledDistributionOn_iff {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ : ℝ} {f : X → ∀ a, T a} :
    IsModelledDistributionOn deg S Γ γ f ↔ ∃ Cf, 0 ≤ Cf ∧ HasModelledBoundOn deg S Γ γ Cf f :=
  Iff.rfl

/-- Addition closure of $\mathcal{D}^\gamma(\Gamma)$ on $S$. -/
theorem IsModelledDistributionOn.add {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ : ℝ} {f g : X → ∀ a, T a}
    (hf : IsModelledDistributionOn deg S Γ γ f) (hg : IsModelledDistributionOn deg S Γ γ g) :
    IsModelledDistributionOn deg S Γ γ (f + g) := by
  obtain ⟨Cf, hCf, hfb⟩ := hf; obtain ⟨Cg, hCg, hgb⟩ := hg
  exact ⟨Cf + Cg, add_nonneg hCf hCg, hfb.add hgb⟩

/-- Scalar-multiplication closure of $\mathcal{D}^\gamma(\Gamma)$ on $S$. -/
theorem IsModelledDistributionOn.smul {deg : I → ℝ} {S : Set X}
    {Γ : X → X → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {γ : ℝ} (c : ℝ) {f : X → ∀ a, T a}
    (hf : IsModelledDistributionOn deg S Γ γ f) :
    IsModelledDistributionOn deg S Γ γ (c • f) := by
  obtain ⟨Cf, hCf, hfb⟩ := hf; exact ⟨|c| * Cf, mul_nonneg (abs_nonneg c) hCf, hfb.smul c⟩

end AnalyticalModelsAndDistributions

section TruncatedSections
variable {I : Type*} {T : I → Type*} {X : Type*}
/-- Order-$\gamma$ truncation: $f(x)_a = 0$ for all $x \in S$ and $\mathrm{deg}(a) \ge \gamma$. -/
@[expose] def IsTruncatedAtOn [∀ a, Zero (T a)] (deg : I → ℝ) (S : Set X) (γ : ℝ)
    (f : X → ∀ a, T a) : Prop := ∀ x ∈ S, ∀ a : I, γ ≤ deg a → f x a = 0

/-- Definitional unfolding of `IsTruncatedAtOn`. -/
lemma isTruncatedAtOn_def [∀ a, Zero (T a)] (deg : I → ℝ) (S : Set X) (γ : ℝ)
    (f : X → ∀ a, T a) : IsTruncatedAtOn deg S γ f = ∀ x ∈ S, ∀ a : I, γ ≤ deg a → f x a = 0 := rfl

/-- Characterization of `IsTruncatedAtOn` by vanishing of coordinates with degree $\ge \gamma$. -/
@[simp, grind =] theorem isTruncatedAtOn_iff [∀ a, Zero (T a)] {deg : I → ℝ} {S : Set X} {γ : ℝ}
    {f : X → ∀ a, T a} : IsTruncatedAtOn deg S γ f ↔ ∀ x ∈ S, ∀ a : I, γ ≤ deg a → f x a = 0 :=
  Iff.rfl

/-- Addition closure of `IsTruncatedAtOn`. -/
theorem IsTruncatedAtOn.add [∀ a, AddZeroClass (T a)] {deg : I → ℝ} {S : Set X} {γ : ℝ}
    {f g : X → ∀ a, T a} (hf : IsTruncatedAtOn deg S γ f) (hg : IsTruncatedAtOn deg S γ g) :
    IsTruncatedAtOn deg S γ (f + g) := fun x hx a ha ↦ by simp [hf x hx a ha, hg x hx a ha]

/-- Scalar-multiplication closure of `IsTruncatedAtOn`. -/
theorem IsTruncatedAtOn.smul [∀ a, Zero (T a)] [∀ a, SMulZeroClass ℝ (T a)] {deg : I → ℝ}
    {S : Set X} {γ : ℝ} (c : ℝ) {f : X → ∀ a, T a} (hf : IsTruncatedAtOn deg S γ f) :
    IsTruncatedAtOn deg S γ (c • f) := fun x hx a ha ↦ by simp [hf x hx a ha]

/-- Subtraction closure of `IsTruncatedAtOn`. -/
theorem IsTruncatedAtOn.sub [∀ a, AddGroup (T a)] {deg : I → ℝ} {S : Set X} {γ : ℝ}
    {f g : X → ∀ a, T a} (hf : IsTruncatedAtOn deg S γ f) (hg : IsTruncatedAtOn deg S γ g) :
    IsTruncatedAtOn deg S γ (f - g) := fun x hx a ha ↦ by simp [hf x hx a ha, hg x hx a ha]

end TruncatedSections

/-! ### Canonical one-dimensional polynomial Taylor regularity structure -/

section PolynomialTaylorModel

/-- Integrated polynomial homogeneity $\mathrm{deg}^{\mathrm{int}}(k) = k + 1$ on `Fin (N + 1)`. -/
def polyIntDeg {N : ℕ} (k : Fin (N + 1)) : ℝ := (k.1 : ℝ) + 1

/-- Definitional unfolding of `polyIntDeg`. -/
lemma polyIntDeg_def {N : ℕ} (k : Fin (N + 1)) : polyIntDeg k = (k.1 : ℝ) + 1 := by rfl

/-- Evaluation of `polyIntDeg k` as $(k : \mathbb{R}) + 1$. -/
@[simp, grind =] theorem polyIntDeg_apply {N : ℕ} (k : Fin (N + 1)) :
    polyIntDeg k = (k.1 : ℝ) + 1 := by rfl

/-- Strictly positive homogeneities $\mathrm{deg}^{\mathrm{int}}(k) > 0$. -/
theorem polyIntDeg_pos {N : ℕ} (k : Fin (N + 1)) : 0 < polyIntDeg k := by
  rw [polyIntDeg_apply]; positivity

/-- Binomial Taylor transport operator
$(\Gamma^{\mathrm{poly}}_{x, y} \tau)_k = \sum_{m = k}^N \binom{m}{k} (x - y)^{m - k} \tau_m$. -/
noncomputable def polyTaylorTransport (N : ℕ) (x y : ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ ∑ m ∈ univ.filter (k ≤ ·),
    ((m.1.choose k.1 : ℝ) * (x - y) ^ (m.1 - k.1)) • ContinuousLinearMap.proj m

/-- Definitional unfolding of `polyTaylorTransport`. -/
lemma polyTaylorTransport_def (N : ℕ) (x y : ℝ) :
    polyTaylorTransport N x y = ContinuousLinearMap.pi fun k ↦ ∑ m ∈ univ.filter (k ≤ ·),
      ((m.1.choose k.1 : ℝ) * (x - y) ^ (m.1 - k.1)) • ContinuousLinearMap.proj m := by rfl

/-- Coordinate evaluation of `polyTaylorTransport N x y τ` at index $k$. -/
@[simp, grind =] theorem polyTaylorTransport_apply (N : ℕ) (x y : ℝ) (τ : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : polyTaylorTransport N x y τ k =
      ∑ m ∈ univ.filter (k ≤ ·), (m.1.choose k.1 : ℝ) * (x - y) ^ (m.1 - k.1) * τ m := by
  simp only [polyTaylorTransport, pi_apply, sum_apply, smul_apply, proj_apply, smul_eq_mul]

/-- Integrated polynomial increment functional
$\Pi^{\mathrm{poly}}_x(\tau)(z) = \sum_{k=0}^N \tau_k \frac{(z - x)^{k + 1}}{k + 1}$. -/
noncomputable def polyTaylorIncrement (N : ℕ) (x z : ℝ) : (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin (N + 1), ((z - x) ^ (k.1 + 1) / ((k.1 : ℝ) + 1)) • ContinuousLinearMap.proj k

/-- Definitional unfolding of `polyTaylorIncrement`. -/
lemma polyTaylorIncrement_def (N : ℕ) (x z : ℝ) :
    polyTaylorIncrement N x z =
      ∑ k : Fin (N + 1), ((z - x) ^ (k.1 + 1) / ((k.1 : ℝ) + 1)) •
        ContinuousLinearMap.proj k := by rfl

/-- Evaluation of `polyTaylorIncrement N x z` at $\tau$. -/
@[simp, grind =] theorem polyTaylorIncrement_apply (N : ℕ) (x z : ℝ) (τ : Fin (N + 1) → ℝ) :
    polyTaylorIncrement N x z τ =
      ∑ k : Fin (N + 1), τ k * (z - x) ^ (k.1 + 1) / ((k.1 : ℝ) + 1) := by
  simp only [polyTaylorIncrement, sum_apply, smul_apply, proj_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Identity property $\Gamma^{\mathrm{poly}}_{x, x} = \mathrm{id}$. -/
@[simp, grind =] theorem polyTaylorTransport_self (N : ℕ) (x : ℝ) :
    polyTaylorTransport N x x = ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ) := by
  ext τ k; simp only [polyTaylorTransport_apply, sub_self, id_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m hm hmk
    have hkm : k.1 < m.1 := lt_of_le_of_ne (mem_filter.mp hm).2 (Fin.val_ne_of_ne hmk.symm)
    simp [zero_pow (Nat.sub_ne_zero_of_lt hkm)]
  · exact fun hk ↦ absurd (mem_filter.mpr ⟨mem_univ k, le_rfl⟩) hk

/-- Diagonal vanishing $\Pi^{\mathrm{poly}}_x(\cdot)(x) = 0$. -/
@[simp, grind =] theorem polyTaylorIncrement_self (N : ℕ) (x : ℝ) :
    polyTaylorIncrement N x x = 0 := by ext τ; simp [polyTaylorIncrement_apply]

/-- Strict lower-triangularity of `polyTaylorTransport N x y` with respect to `polyIntDeg`. -/
theorem isStrictlyLowerTriangular_polyTaylorTransport (N : ℕ) (x y : ℝ) :
    IsStrictlyLowerTriangular polyIntDeg (polyTaylorTransport N x y) := fun τ k hτ ↦ by
  rw [polyTaylorTransport_apply, Finset.sum_eq_single k]
  · simp
  · intro m hm hmk
    have hkm : k.1 < m.1 := lt_of_le_of_ne (mem_filter.mp hm).2 (Fin.val_ne_of_ne hmk.symm)
    have hdeg : polyIntDeg k < polyIntDeg m := by
      simp only [polyIntDeg_apply]; linarith [Nat.cast_lt (α := ℝ).mpr hkm]
    simp [hτ m hdeg]
  · exact fun hk ↦ absurd (mem_filter.mpr ⟨mem_univ k, le_rfl⟩) hk

private lemma sum_filter_le_flip {N : ℕ} (F : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∑ k : Fin (N + 1), ∑ m ∈ univ.filter (k ≤ ·), F k m) =
      ∑ m : Fin (N + 1), ∑ k ∈ univ.filter (· ≤ m), F k m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) ?_
    (fun ⟨_, _⟩ _ ↦ rfl)
  · rintro ⟨k, m⟩ hp; simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢; exact hp
  · rintro ⟨m, k⟩ hp; simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    exact ⟨⟨k, m⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩, rfl⟩

private lemma choose_mul_choose_eq (m l k : ℕ) (hkl : k ≤ l) :
    (l.choose k : ℝ) * (m.choose l : ℝ) = (m.choose k : ℝ) * ((m - k).choose (l - k) : ℝ) := by
  have hr : (m.choose l : ℝ) * (l.choose k : ℝ) =
      (m.choose k : ℝ) * ((m - k).choose (l - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := m) (k := l) (s := k) hkl
  linarith

/-- **Chen's multiplicative transport identity** for `polyTaylorTransport`. -/
theorem polyTaylorTransport_comp (N : ℕ) (x y z : ℝ) :
    (polyTaylorTransport N x y).comp (polyTaylorTransport N y z) = polyTaylorTransport N x z := by
  ext τ k; simp only [comp_apply, polyTaylorTransport_apply]
  have hswap : ∑ l ∈ univ.filter (k ≤ ·), (l.1.choose k.1 : ℝ) * (x - y) ^ (l.1 - k.1) *
          ∑ m ∈ univ.filter (l ≤ ·), (m.1.choose l.1 : ℝ) * (y - z) ^ (m.1 - l.1) * τ m =
      ∑ m ∈ univ.filter (k ≤ ·), ∑ l ∈ univ.filter (fun l : Fin (N + 1) ↦ k ≤ l ∧ l ≤ m),
        (l.1.choose k.1 : ℝ) * (m.1.choose l.1 : ℝ) *
          (x - y) ^ (l.1 - k.1) * (y - z) ^ (m.1 - l.1) * τ m := by
    trans ∑ l ∈ univ.filter (k ≤ ·), ∑ m ∈ univ.filter (l ≤ ·),
        (l.1.choose k.1 : ℝ) * (m.1.choose l.1 : ℝ) *
          (x - y) ^ (l.1 - k.1) * (y - z) ^ (m.1 - l.1) * τ m
    · refine sum_congr rfl fun l _ ↦ ?_; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    · rw [sum_sigma', sum_sigma']
      refine sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) ?_
        (fun ⟨_, _⟩ _ ↦ rfl)
      · rintro ⟨l, m⟩ hp; simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.trans hp.2, hp.1, hp.2⟩
      · rintro ⟨m, l⟩ hp; simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
        exact ⟨⟨l, m⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.2.1⟩,
          mem_filter.mpr ⟨mem_univ _, hp.2.2⟩⟩, rfl⟩
  rw [hswap]; refine sum_congr rfl fun m hm ↦ ?_
  have hkm : k.1 ≤ m.1 := (mem_filter.mp hm).2
  have hbij : ∑ l ∈ univ.filter (fun l : Fin (N + 1) ↦ k ≤ l ∧ l ≤ m),
        (l.1.choose k.1 : ℝ) * (m.1.choose l.1 : ℝ) *
          (x - y) ^ (l.1 - k.1) * (y - z) ^ (m.1 - l.1) * τ m =
      (m.1.choose k.1 : ℝ) * τ m * ∑ j ∈ range (m.1 - k.1 + 1),
        (x - y) ^ j * (y - z) ^ (m.1 - k.1 - j) * ((m.1 - k.1).choose j : ℝ) := by
    rw [mul_sum]
    refine sum_bij (fun l _ ↦ l.1 - k.1)
      (fun l hl ↦ by have := (mem_filter.mp hl).2.2; exact mem_range.mpr (by omega))
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        have := (mem_filter.mp hl₁).2.1; have := (mem_filter.mp hl₂).2.1; ext; omega)
      (fun j hj ↦ by
        have := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact ⟨⟨k.1 + j, by omega⟩,
          by simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega, by simp⟩)
      fun l hl ↦ by
        have hkl := (mem_filter.mp hl).2.1; have := (mem_filter.mp hl).2.2
        rw [choose_mul_choose_eq m.1 l.1 k.1 hkl,
          show m.1 - k.1 - (l.1 - k.1) = m.1 - l.1 by omega]; ring
  rw [hbij, ← add_pow (x - y) (y - z) (m.1 - k.1), show x - y + (y - z) = x - z by ring]; ring

private lemma polyTaylor_binom_recenter_term (m : ℕ) (x y z : ℝ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (x - y) ^ (m - k) *
        (((z - x) ^ (k + 1) - (y - x) ^ (k + 1)) / ((k : ℝ) + 1)) =
      (z - y) ^ (m + 1) / ((m : ℝ) + 1) := by
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hterm : ∀ k ∈ range (m + 1), (m.choose k : ℝ) * (x - y) ^ (m - k) *
        (((z - x) ^ (k + 1) - (y - x) ^ (k + 1)) / ((k : ℝ) + 1)) =
      (((z - x) ^ (k + 1) - (y - x) ^ (k + 1)) * (x - y) ^ (m + 1 - (k + 1)) *
        ((m + 1).choose (k + 1) : ℝ)) / ((m : ℝ) + 1) := fun k _ ↦ by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.succ_sub_succ_eq_sub m k, ← mul_div_assoc, div_eq_div_iff hk1_ne hm1_ne]
    have hreal : ((m : ℝ) + 1) * (m.choose k : ℝ) =
        ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    linear_combination ((x - y) ^ (m - k) * ((z - x) ^ (k + 1) - (y - x) ^ (k + 1))) * hreal
  rw [sum_congr rfl hterm, ← sum_div]
  have hsplit : ∑ x_1 ∈ range (m + 1),
      ((z - x) ^ (x_1 + 1) - (y - x) ^ (x_1 + 1)) * (x - y) ^ (m + 1 - (x_1 + 1)) *
        ((m + 1).choose (x_1 + 1) : ℝ) =
      (∑ j ∈ range (m + 1),
        (z - x) ^ (j + 1) * (x - y) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℝ)) -
      ∑ j ∈ range (m + 1),
        (y - x) ^ (j + 1) * (x - y) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℝ) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hpow1 := add_pow (z - x) (x - y) (m + 1)
  rw [show z - x + (x - y) = z - y by ring, sum_range_succ' _ (m + 1)] at hpow1
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hpow1
  have hpow2 := add_pow (y - x) (x - y) (m + 1)
  rw [show y - x + (x - y) = 0 by ring, zero_pow (Nat.succ_ne_zero m),
    sum_range_succ' _ (m + 1)] at hpow2
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hpow2
  congr 1; linarith

/-- **Exact polynomial Taylor recentering identity**:
$\Pi^{\mathrm{poly}}_x(\Gamma^{\mathrm{poly}}_{x, y} \tau)(z) -
\Pi^{\mathrm{poly}}_x(\Gamma^{\mathrm{poly}}_{x, y} \tau)(y) = \Pi^{\mathrm{poly}}_y(\tau)(z)$. -/
theorem polyTaylorIncrement_sub_eq (N : ℕ) (x y z : ℝ) (τ : Fin (N + 1) → ℝ) :
    polyTaylorIncrement N x z (polyTaylorTransport N x y τ) -
      polyTaylorIncrement N x y (polyTaylorTransport N x y τ) = polyTaylorIncrement N y z τ := by
  simp only [polyTaylorIncrement_apply, polyTaylorTransport_apply, ← sum_sub_distrib]
  have h1 : ∑ k : Fin (N + 1),
        ((∑ m ∈ univ.filter (k ≤ ·), (m.1.choose k.1 : ℝ) * (x - y) ^ (m.1 - k.1) * τ m) *
          (z - x) ^ (k.1 + 1) / ((k.1 : ℝ) + 1) -
        (∑ m ∈ univ.filter (k ≤ ·), (m.1.choose k.1 : ℝ) * (x - y) ^ (m.1 - k.1) * τ m) *
          (y - x) ^ (k.1 + 1) / ((k.1 : ℝ) + 1)) =
      ∑ k : Fin (N + 1), ∑ m ∈ univ.filter (k ≤ ·), τ m * ((m.1.choose k.1 : ℝ) *
        (x - y) ^ (m.1 - k.1) *
          (((z - x) ^ (k.1 + 1) - (y - x) ^ (k.1 + 1)) / ((k.1 : ℝ) + 1))) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sub_div, ← mul_sub, sum_mul, sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_filter_le_flip]; refine sum_congr rfl fun m _ ↦ ?_
  rw [← mul_sum]
  have hmN : m.1 ≤ N := Nat.lt_succ_iff.mp m.2
  have hbij : ∑ k ∈ univ.filter (· ≤ m), (m.1.choose k.1 : ℝ) * (x - y) ^ (m.1 - k.1) *
          (((z - x) ^ (k.1 + 1) - (y - x) ^ (k.1 + 1)) / ((k.1 : ℝ) + 1)) =
      ∑ k ∈ range (m.1 + 1), (m.1.choose k : ℝ) * (x - y) ^ (m.1 - k) *
        (((z - x) ^ (k + 1) - (y - x) ^ (k + 1)) / ((k : ℝ) + 1)) :=
    sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ by have := (mem_filter.mp hk).2; exact mem_range.mpr (by omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by have := mem_range.mp hj; omega⟩,
        mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp (mem_range.mp hj)⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, polyTaylor_binom_recenter_term, mul_div_assoc]

private lemma norm_polyTaylorIncrement_single_le {N : ℕ} (x y : ℝ) (k : Fin (N + 1))
    (τ : Fin (N + 1) → ℝ) (hτ : ∀ c : Fin (N + 1), c ≠ k → τ c = 0) :
    ‖polyTaylorIncrement N x y τ‖ ≤ 1 * ‖τ k‖ * dist x y ^ polyIntDeg k := by
  rw [polyTaylorIncrement_apply, Finset.sum_eq_single k]
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + 1), Real.norm_eq_abs, Real.dist_eq,
      abs_sub_comm x y, polyIntDeg_apply,
      show (k.1 : ℝ) + 1 = ((k.1 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_mul]
    exact div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
      (by exact_mod_cast Nat.succ_pos k.1)
  · intro c _ hck; simp [hτ c hck]
  · exact fun hk ↦ absurd (mem_univ k) hk

private lemma norm_polyTaylorTransport_single_le {N : ℕ} (x y : ℝ) (a b : Fin (N + 1))
    (hba : polyIntDeg b < polyIntDeg a) (τ : Fin (N + 1) → ℝ)
    (hτ : ∀ c : Fin (N + 1), c ≠ a → τ c = 0) :
    ‖polyTaylorTransport N x y τ b‖ ≤
      (2 : ℝ) ^ N * ‖τ a‖ * dist x y ^ (polyIntDeg a - polyIntDeg b) := by
  have hlt : b.1 < a.1 := by
    simp only [polyIntDeg_apply] at hba; exact_mod_cast (by linarith : (b.1 : ℝ) < (a.1 : ℝ))
  rw [polyTaylorTransport_apply, Finset.sum_eq_single a]
  · have hchoose_le : (a.1.choose b.1 : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow a.1 b.1).trans
        (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp a.2))
    have hexp : polyIntDeg a - polyIntDeg b = ((a.1 - b.1 : ℕ) : ℝ) := by
      simp only [polyIntDeg_apply, Nat.cast_sub hlt.le]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, Real.dist_eq, hexp, Real.rpow_natCast]
    nlinarith [mul_le_mul_of_nonneg_right hchoose_le
      (mul_nonneg (abs_nonneg (τ a)) (pow_nonneg (abs_nonneg (x - y)) (a.1 - b.1)))]
  · intro m _ hma; simp [hτ m hma]
  · exact fun ha ↦ absurd (mem_filter.mpr ⟨mem_univ a, Fin.le_def.mpr hlt.le⟩) ha

/-- **Analytical model property of the one-dimensional polynomial Taylor model**:
$(\Pi^{\mathrm{poly}}, \Gamma^{\mathrm{poly}})$ forms an analytical model with constants
$C_\Pi = 1$ and $C_\Gamma = 2^N$ on any subset $S \subseteq \mathbb{R}$. -/
theorem isAnalyticalModelOn_polyTaylor (N : ℕ) (S : Set ℝ) :
    IsAnalyticalModelOn (T := fun _ : Fin (N + 1) ↦ ℝ) polyIntDeg S
      (polyTaylorIncrement N) (polyTaylorTransport N) 1 ((2 : ℝ) ^ N) := by
  refine ⟨⟨fun x _ ↦ polyTaylorTransport_self N x,
    fun x _ y _ z _ ↦ polyTaylorTransport_comp N x y z,
    fun x _ y _ ↦ isStrictlyLowerTriangular_polyTaylorTransport N x y,
    fun x _ ↦ polyTaylorIncrement_self N x, fun x _ y _ z _ τ ↦ ?_⟩, zero_le_one, by positivity,
    fun x _ y _ k τ hτ ↦ norm_polyTaylorIncrement_single_le x y k τ hτ,
    fun x _ y _ a b hba τ hτ ↦ norm_polyTaylorTransport_single_le x y a b hba τ hτ⟩
  rw [polyTaylorIncrement_self N y, zero_apply, sub_zero]
  exact polyTaylorIncrement_sub_eq N x y z τ

end PolynomialTaylorModel

/-! ### Hairer's metric reconstruction theorem and $\gamma \le 1$ non-uniqueness -/

section MetricReconstruction
variable {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Two-point local increment germ $A_f(s, t) = P_s(t)(f(s))$ of $P$ and $f$. -/
def modelLocalGerm (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (f : ℝ → ∀ a, T a) (s t : ℝ) : E :=
  P s t (f s)

/-- Definitional unfolding of `modelLocalGerm`. -/
lemma modelLocalGerm_def (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (f : ℝ → ∀ a, T a) :
    modelLocalGerm P f = fun s t ↦ P s t (f s) := by rfl

/-- Evaluation of `modelLocalGerm` at `(s, t)`. -/
@[simp, grind =] theorem modelLocalGerm_apply (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E))
    (f : ℝ → ∀ a, T a) (s t : ℝ) : modelLocalGerm P f s t = P s t (f s) := by rfl

/-- The local increment germ of the zero modelled distribution is zero. -/
@[simp, grind =] theorem modelLocalGerm_zero (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) :
    modelLocalGerm P (0 : ℝ → ∀ a, T a) = 0 := by ext s t; simp

/-- Additivity of `modelLocalGerm` in $f$. -/
theorem modelLocalGerm_add (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (f g : ℝ → ∀ a, T a) :
    modelLocalGerm P (f + g) = modelLocalGerm P f + modelLocalGerm P g := by ext s t; simp [map_add]

/-- Subtraction linearity of `modelLocalGerm` in $f$. -/
theorem modelLocalGerm_sub (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (f g : ℝ → ∀ a, T a) :
    modelLocalGerm P (f - g) = modelLocalGerm P f - modelLocalGerm P g := by ext s t; simp [map_sub]

/-- Scalar-multiplication linearity of `modelLocalGerm` in $f$. -/
theorem modelLocalGerm_smul (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (c : ℝ) (f : ℝ → ∀ a, T a) :
    modelLocalGerm P (c • f) = c • modelLocalGerm P f := by ext s t; simp [map_smul]

/-- **Hairer's increment reconstruction operator** $\mathcal{R}f(s, t) = \mathcal{I}(A_f)(s, t)$. -/
noncomputable def reconstructMap (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E))
    (f : ℝ → ∀ a, T a) (s t : ℝ) : E := sewingMap (modelLocalGerm P f) s t

/-- Definitional unfolding of `reconstructMap`. -/
lemma reconstructMap_def (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (f : ℝ → ∀ a, T a) (s t : ℝ) :
    reconstructMap P f s t = sewingMap (modelLocalGerm P f) s t := by rfl

/-- Reconstruction of the zero modelled distribution vanishes identically. -/
@[simp, grind =] theorem reconstructMap_zero (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (s t : ℝ) :
    reconstructMap P (0 : ℝ → ∀ a, T a) s t = 0 := by
  rw [reconstructMap_def, modelLocalGerm_zero, sewingMap_zero]

/-- **Exact algebraic coboundary identity**:
$(\delta_2 A_f)(s, u, t) = P_u(t)(\Gamma_{u, s} f(s) - f(u))$ for $s, u, t \in S$. -/
theorem sewingCoboundary_modelLocalGerm {deg : I → ℝ} {S : Set ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)} {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (hmod : IsAlgebraicModelOn deg S P Γ) (f : ℝ → ∀ a, T a)
    {s u t : ℝ} (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) :
    sewingCoboundary (modelLocalGerm P f) s u t = P u t (Γ u s (f s) - f u) := by
  have hcomp : Γ s u (Γ u s (f s)) = f s := by
    have hc := DFunLike.congr_fun (hmod.2.1 s hs u hu s hs) (f s)
    rwa [comp_apply, hmod.1 s hs, id_apply] at hc
  have hrec := hmod.recenter_eq hs hu ht (Γ u s (f s))
  rw [hcomp] at hrec
  rw [sewingCoboundary_apply, modelLocalGerm_apply, modelLocalGerm_apply, modelLocalGerm_apply,
    hrec, ← map_sub]

/-- **Sewing coboundary estimate for truncated $\gamma$-modelled distributions**:
$\|(\delta_2 A_f)(s, u, t)\|_E \le C_P C_f |I_{< \gamma}| (t - s)^\gamma$ on $[a_0, b_0]$. -/
theorem hasSewingBoundOn_modelLocalGerm [Fintype I] {deg : I → ℝ} {a b CP CΓ γ Cf : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hCf : 0 ≤ Cf) (hf : HasModelledBoundOn deg (Set.Icc a b) Γ γ Cf f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f) :
    HasSewingBoundOn (modelLocalGerm P f) a b
      (CP * Cf * ((univ.filter fun b : I ↦ deg b < γ).card : ℝ)) γ := by
  classical
  obtain ⟨halg, hCP, _, hP_bound, _⟩ := hmod
  refine hasSewingBoundOn_iff.mpr fun s u t hs hsu hut ht ↦ ?_
  have hs_mem : s ∈ Set.Icc a b := ⟨hs, hsu.trans (hut.trans ht)⟩
  have hu_mem : u ∈ Set.Icc a b := ⟨hs.trans hsu, hut.trans ht⟩
  have ht_mem : t ∈ Set.Icc a b := ⟨hs.trans (hsu.trans hut), ht⟩
  rw [sewingCoboundary_modelLocalGerm halg f hs_mem hu_mem ht_mem]
  set Δ : ∀ a, T a := Γ u s (f s) - f u
  have hΔ_vanish : ∀ b : I, γ ≤ deg b → Δ b = 0 := fun b hb ↦ by
    have hΓ0 := (halg.2.2.1 u hu_mem s hs_mem).apply_eq_zero fun a hba ↦
      htrunc s hs_mem a (hb.trans hba)
    simp [Δ, hΓ0, htrunc u hu_mem b hb]
  have hΔ_sum : Δ = ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ), gradedSingle b (Δ b) := by
    conv_lhs => rw [← sum_gradedSingle_gradedProj Δ]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b : I ↦ deg b < γ)]
    have hrest : ∑ b ∈ univ.filter (fun b : I ↦ ¬ deg b < γ),
        gradedSingle b (gradedProj b Δ) = 0 := Finset.sum_eq_zero fun b hb ↦ by
      simp [gradedProj_apply, hΔ_vanish b (not_lt.mp (mem_filter.mp hb).2)]
    rw [hrest, add_zero]; rfl
  rw [hΔ_sum, map_sum]
  calc ‖∑ b ∈ univ.filter (fun b : I ↦ deg b < γ), P u t (gradedSingle b (Δ b))‖
      ≤ ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ), ‖P u t (gradedSingle b (Δ b))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _b ∈ univ.filter (fun b : I ↦ deg b < γ), CP * Cf * (t - s) ^ γ :=
        Finset.sum_le_sum fun b hb ↦ by
          have hb_lt : deg b < γ := (mem_filter.mp hb).2
          have hγ_pos : 0 < γ := (hdeg b).trans hb_lt
          have h1 := hP_bound u hu_mem t ht_mem b (gradedSingle b (Δ b))
            (fun c hcb ↦ gradedSingle_apply_of_ne (Δ b) hcb)
          rw [gradedSingle_apply_same] at h1
          have h2 : ‖Δ b‖ ≤ Cf * dist s u ^ (γ - deg b) := by
            rw [show ‖Δ b‖ = ‖f u b - Γ u s (f s) b‖ from norm_sub_rev _ _]
            exact hf s hs_mem u hu_mem b hb_lt
          have hdist_su : dist s u ≤ t - s := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
          have hdist_ut : dist u t ≤ t - s := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
          have hrpow_su := Real.rpow_le_rpow dist_nonneg hdist_su (by linarith : 0 ≤ γ - deg b)
          have hrpow_ut := Real.rpow_le_rpow dist_nonneg hdist_ut (hdeg b).le
          have hrpow_prod : (t - s) ^ (γ - deg b) * (t - s) ^ deg b = (t - s) ^ γ :=
            (hsu.trans hut).eq_or_lt.elim
              (fun h ↦ by subst h; simp [Real.zero_rpow (by linarith : γ - deg b ≠ 0),
                Real.zero_rpow (hdeg b).ne', Real.zero_rpow hγ_pos.ne'])
              (fun hst_lt ↦ by rw [← Real.rpow_add (sub_pos.mpr hst_lt)]; congr 1; ring)
          calc ‖P u t (gradedSingle b (Δ b))‖ ≤ CP * ‖Δ b‖ * dist u t ^ deg b := h1
            _ ≤ CP * (Cf * (t - s) ^ (γ - deg b)) * (t - s) ^ deg b :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (h2.trans (mul_le_mul_of_nonneg_left hrpow_su hCf)) hCP) hrpow_ut
                  (Real.rpow_nonneg dist_nonneg _)
                  (mul_nonneg hCP (mul_nonneg hCf (Real.rpow_nonneg (by linarith) _)))
            _ = CP * Cf * (t - s) ^ γ := by rw [← hrpow_prod]; ring
    _ = CP * Cf * ((univ.filter fun b : I ↦ deg b < γ).card : ℝ) * (t - s) ^ γ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

section CompleteReconstruction
variable [CompleteSpace E]
/-- **Quantitative metric reconstruction bound**: for $\gamma > 1$,
$\|\mathcal{R}f(s, t) - P_s(t)(f(s))\|_E \le
\frac{C_P C_f |I_{< \gamma}|}{1 - 2^{1 - \gamma}} (t - s)^\gamma$ on $a_0 \le s \le t \le b_0$. -/
theorem norm_reconstructMap_sub_le [Fintype I] {deg : I → ℝ} {a b CP CΓ γ Cf : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hCf : 0 ≤ Cf) (hf : HasModelledBoundOn deg (Set.Icc a b) Γ γ Cf f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖reconstructMap P f s t - P s t (f s)‖ ≤
      (CP * Cf * ((univ.filter fun b : I ↦ deg b < γ).card : ℝ)) /
        (1 - (2 : ℝ) ^ (1 - γ)) * (t - s) ^ γ := by
  rw [reconstructMap_def, ← modelLocalGerm_apply]
  exact norm_sewingMap_sub_le (hasSewingBoundOn_modelLocalGerm hdeg hmod hCf hf htrunc)
    hγ hs hst ht

section FiniteCompleteReconstruction
variable [Finite I]
/-- **Ordered Chasles additivity `IsAdditiveOn (reconstructMap P f) (Set.Icc a b)`**. -/
theorem isAdditiveOn_reconstructMap {deg : I → ℝ} {a b CP CΓ γ : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f) :
    IsAdditiveOn (reconstructMap P f) (Set.Icc a b) := by
  cases nonempty_fintype I; obtain ⟨Cf, hCf, hfb⟩ := hf
  exact isAdditiveOn_sewingMap (hasSewingBoundOn_modelLocalGerm hdeg hmod hCf hfb htrunc) hγ

/-- **Chasles additivity of `reconstructMap` across ordered triples** in $[a_0, b_0]$. -/
theorem reconstructMap_add_adjacent {deg : I → ℝ} {a b CP CΓ γ : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f)
    {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    reconstructMap P f s t = reconstructMap P f s u + reconstructMap P f u t :=
  isAdditiveOn_reconstructMap hdeg hγ hmod hf htrunc ⟨hs, hsu.trans (hut.trans ht)⟩
    ⟨hs.trans hsu, hut.trans ht⟩ ⟨hs.trans (hsu.trans hut), ht⟩ hsu hut

/-- **Uniqueness in Hairer's metric reconstruction theorem** ($\gamma, \theta' > 1$). -/
theorem eq_reconstructMap_of_isAdditiveOn_of_sub_bound {deg : I → ℝ}
    {a b CP CΓ γ C' θ' : ℝ} {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f : ℝ → ∀ a, T a} {J : ℝ → ℝ → E}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f)
    (hJ : IsAdditiveOn J (Set.Icc a b)) (hθ' : 1 < θ')
    (hJb : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b →
      ‖J s t - P s t (f s)‖ ≤ C' * (t - s) ^ θ')
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : J s t = reconstructMap P f s t := by
  cases nonempty_fintype I; obtain ⟨Cf, hCf, hfb⟩ := hf
  exact eq_sewingMap_of_isAdditiveOn_of_sub_bound
    (hasSewingBoundOn_modelLocalGerm hdeg hmod hCf hfb htrunc) hγ hJ hθ' hJb hs hst ht

/-- **Hairer's Metric Reconstruction Theorem (existence and uniqueness)** on $[a_0, b_0]$. -/
theorem existsUnique_reconstruct_on_Icc {deg : I → ℝ} {a b CP CΓ γ : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f) :
    ∃! J : ℝ → ℝ → E,
      (∀ s t, ¬ (a ≤ s ∧ s ≤ t ∧ t ≤ b) → J s t = 0) ∧ IsAdditiveOn J (Set.Icc a b) ∧
      ∃ C ≥ 0, ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖J s t - P s t (f s)‖ ≤ C * (t - s) ^ γ := by
  cases nonempty_fintype I; obtain ⟨Cf, hCf, hfb⟩ := hf
  exact existsUnique_isAdditiveOn_and_sub_bound
    (hasSewingBoundOn_modelLocalGerm hdeg hmod hCf hfb htrunc) hγ

/-- Additivity of `reconstructMap P` on truncated $\gamma$-modelled distributions ($\gamma > 1$). -/
theorem reconstructMap_add {deg : I → ℝ} {a b CP CΓ γ : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f g : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc_f : IsTruncatedAtOn deg (Set.Icc a b) γ f)
    (hg : IsModelledDistributionOn deg (Set.Icc a b) Γ γ g)
    (htrunc_g : IsTruncatedAtOn deg (Set.Icc a b) γ g)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    reconstructMap P (f + g) s t = reconstructMap P f s t + reconstructMap P g s t := by
  cases nonempty_fintype I; obtain ⟨Cf, hCf, hfb⟩ := hf; obtain ⟨Cg, hCg, hgb⟩ := hg
  rw [reconstructMap_def, modelLocalGerm_add]
  exact sewingMap_add (hasSewingBoundOn_modelLocalGerm hdeg hmod hCf hfb htrunc_f) hγ
    (hasSewingBoundOn_modelLocalGerm hdeg hmod hCg hgb htrunc_g) hγ hs hst ht

/-- Scalar-multiplication linearity of `reconstructMap P` ($\gamma > 1$). -/
theorem reconstructMap_smul {deg : I → ℝ} {a b CP CΓ γ : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} (c : ℝ) {f : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc : IsTruncatedAtOn deg (Set.Icc a b) γ f)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    reconstructMap P (c • f) s t = c • reconstructMap P f s t := by
  cases nonempty_fintype I; obtain ⟨Cf, hCf, hfb⟩ := hf
  rw [reconstructMap_def, modelLocalGerm_smul]
  exact sewingMap_smul c (hasSewingBoundOn_modelLocalGerm hdeg hmod hCf hfb htrunc) hγ hs hst ht

/-- Subtraction linearity of `reconstructMap P` on truncated $\gamma$-modelled distributions. -/
theorem reconstructMap_sub {deg : I → ℝ} {a b CP CΓ γ : ℝ}
    {P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)}
    {Γ : ℝ → ℝ → ((∀ a, T a) →L[ℝ] (∀ a, T a))} {f g : ℝ → ∀ a, T a}
    (hdeg : ∀ a : I, 0 < deg a) (hγ : 1 < γ)
    (hmod : IsAnalyticalModelOn deg (Set.Icc a b) P Γ CP CΓ)
    (hf : IsModelledDistributionOn deg (Set.Icc a b) Γ γ f)
    (htrunc_f : IsTruncatedAtOn deg (Set.Icc a b) γ f)
    (hg : IsModelledDistributionOn deg (Set.Icc a b) Γ γ g)
    (htrunc_g : IsTruncatedAtOn deg (Set.Icc a b) γ g)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    reconstructMap P (f - g) s t = reconstructMap P f s t - reconstructMap P g s t := by
  have hsub : f - g = f + (-1 : ℝ) • g := by ext x a; simp [sub_eq_add_neg]
  rw [hsub, reconstructMap_add hdeg hγ hmod hf htrunc_f (hg.smul (-1)) (htrunc_g.smul (-1))
    hs hst ht, reconstructMap_smul (-1) hdeg hγ hmod hg htrunc_g hs hst ht, neg_one_smul,
    sub_eq_add_neg]

end FiniteCompleteReconstruction
end CompleteReconstruction

/-- **Sharp failure of reconstruction uniqueness at $0 < \gamma \le 1$**: on any nondegenerate
interval $[a_0, b_0]$ ($a_0 < b_0$) and `[Nontrivial E]`, adding a nonzero linear drift
$(t - s) \cdot v_0$ preserves Chasles additivity and order-$\gamma$ approximation while changing
$J(a_0, b_0)$. -/
theorem exists_ne_additive_reconstruction_of_le_one [Nontrivial E]
    {a b γ C : ℝ} (hab : a < b) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (P : ℝ → ℝ → ((∀ a, T a) →L[ℝ] E)) (f : ℝ → ∀ a, T a)
    {J : ℝ → ℝ → E} (hJ : IsAdditiveOn J (Set.Icc a b))
    (hJb : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖J s t - P s t (f s)‖ ≤ C * (t - s) ^ γ) :
    ∃ v : E, v ≠ 0 ∧ ∃ J' : ℝ → ℝ → E,
      (∀ s t, J' s t = J s t + (t - s) • v) ∧ IsAdditiveOn J' (Set.Icc a b) ∧
      J' a b ≠ J a b ∧ ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b →
        ‖J' s t - P s t (f s)‖ ≤ (C + ‖v‖ * (b - a) ^ (1 - γ)) * (t - s) ^ γ := by
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
  refine ⟨v, hv_ne, fun s t ↦ J s t + (t - s) • v, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · refine isAdditiveOn_iff.mpr fun s u t hs hu ht hsu hut ↦ ?_
    rw [hJ hs hu ht hsu hut, show t - s = (u - s) + (t - u) by ring, add_smul]; abel
  · exact fun h_eq ↦ (smul_eq_zero.mp (add_eq_left.mp h_eq)).elim (sub_ne_zero.mpr hab.ne') hv_ne
  · intro s t hs hst ht
    have hdecomp : J s t + (t - s) • v - P s t (f s) =
        (J s t - P s t (f s)) + (t - s) • v := by abel
    have hdrift : ‖(t - s) • v‖ ≤ ‖v‖ * (b - a) ^ (1 - γ) * (t - s) ^ γ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]
      rcases hst.eq_or_lt with rfl | hst_lt
      · simp [Real.zero_rpow hγ.ne']
      · have hts_pos : 0 < t - s := sub_pos.mpr hst_lt
        have hrpow := Real.rpow_le_rpow hts_pos.le (by linarith : t - s ≤ b - a)
          (sub_nonneg.mpr hγ1)
        have hsplit : t - s = (t - s) ^ (1 - γ) * (t - s) ^ γ := by
          rw [← Real.rpow_add hts_pos, show 1 - γ + γ = 1 by ring, Real.rpow_one]
        calc (t - s) * ‖v‖ = ‖v‖ * ((t - s) ^ (1 - γ) * (t - s) ^ γ) := by rw [← hsplit]; ring
          _ ≤ ‖v‖ * ((b - a) ^ (1 - γ) * (t - s) ^ γ) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hts_pos.le γ)) (norm_nonneg v)
          _ = ‖v‖ * (b - a) ^ (1 - γ) * (t - s) ^ γ := by ring
    calc ‖(J s t + (t - s) • v) - P s t (f s)‖
        ≤ ‖J s t - P s t (f s)‖ + ‖(t - s) • v‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ C * (t - s) ^ γ + ‖v‖ * (b - a) ^ (1 - γ) * (t - s) ^ γ :=
          add_le_add (hJb hs hst ht) hdrift
      _ = (C + ‖v‖ * (b - a) ^ (1 - γ)) * (t - s) ^ γ := by ring

end MetricReconstruction

/-! ### Non-vacuity and non-tautology witnesses on nontrivial graded spaces -/

section NonVacuityWitnesses

/-- Positive non-identity `[Nontrivial]` witness for `IsStrictlyLowerTriangular` on `Fin 2 → ℝ`. -/
theorem exists_isStrictlyLowerTriangular_ne_id :
    ∃ Γ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsStrictlyLowerTriangular polyIntDeg Γ ∧ Γ ≠ ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  refine ⟨polyTaylorTransport 1 1 0, isStrictlyLowerTriangular_polyTaylorTransport 1 1 0, ?_⟩
  intro h_eq
  have hval := congrFun (DFunLike.congr_fun h_eq (fun k : Fin 2 ↦ if k = 1 then 1 else 0)) 0
  simp only [polyTaylorTransport_apply, id_apply,
    show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at hval
  rw [Finset.sum_eq_single (1 : Fin 2)] at hval
  · norm_num at hval
  · intro m _ hm1; simp [hm1]
  · exact fun h1 ↦ absurd (mem_filter.mpr ⟨mem_univ _, Fin.zero_le _⟩) h1

/-- Negative `[Nontrivial]` witness for `IsStrictlyLowerTriangular` on `Fin 2 → E`. -/
theorem exists_not_isStrictlyLowerTriangular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ Γ : (Fin 2 → E) →L[ℝ] (Fin 2 → E), ¬ IsStrictlyLowerTriangular polyIntDeg Γ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨0, fun hΓ ↦ hv ?_⟩
  have h := hΓ (fun k ↦ if k = 1 then v else 0) 1 fun a hlt ↦ by
    simp only [polyIntDeg_apply, Fin.val_one, Nat.cast_one] at hlt
    linarith [show (a.1 : ℝ) ≤ 1 by exact_mod_cast Nat.lt_succ_iff.mp a.2]
  simpa using h.symm

/-- Positive `[Nontrivial]` witness for `IsAnalyticalModelOn` on `[0, 1]` with `Fin 2 → ℝ`. -/
theorem exists_isAnalyticalModelOn_nontrivial :
    ∃ (P : ℝ → ℝ → ((Fin 2 → ℝ) →L[ℝ] ℝ)) (Γ : ℝ → ℝ → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))),
      IsAnalyticalModelOn (T := fun _ : Fin 2 ↦ ℝ) polyIntDeg (Set.Icc 0 1) P Γ 1 2 ∧
      P 0 1 (fun _ ↦ 1) ≠ 0 :=
  ⟨polyTaylorIncrement 1, polyTaylorTransport 1,
    by simpa using isAnalyticalModelOn_polyTaylor 1 (Set.Icc 0 1),
    by simp [polyTaylorIncrement_apply, Fin.sum_univ_two]; norm_num⟩

/-- Negative `[Nontrivial]` witness for `IsAnalyticalModelOn` on `[0, 1]`. -/
theorem exists_not_isAnalyticalModelOn_nontrivial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (P : ℝ → ℝ → ((Fin 2 → ℝ) →L[ℝ] E)) (Γ : ℝ → ℝ → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))),
      ¬ IsAnalyticalModelOn (T := fun _ : Fin 2 ↦ ℝ) polyIntDeg (Set.Icc 0 1) P Γ 1 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let L : (Fin 2 → ℝ) →L[ℝ] E := (ContinuousLinearMap.proj (0 : Fin 2)).smulRight v
  refine ⟨fun _ _ ↦ L, polyTaylorTransport 1, fun hmod ↦ hv ?_⟩
  simpa [L] using DFunLike.congr_fun (hmod.1.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩) (fun _ ↦ 1)

/-- Positive `[Nontrivial]` witness for `IsModelledDistributionOn` and `IsTruncatedAtOn` on
`[0, 1]` at $\gamma = \frac{3}{2} > 1$. -/
theorem exists_isModelledDistributionOn_nontrivial :
    ∃ f : ℝ → Fin 2 → ℝ,
      IsModelledDistributionOn polyIntDeg (Set.Icc 0 1) (polyTaylorTransport 1) (3 / 2) f ∧
      IsTruncatedAtOn polyIntDeg (Set.Icc 0 1) (3 / 2) f ∧ f 0 0 ≠ 0 := by
  let f : ℝ → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 else 0
  refine ⟨f, ⟨0, le_rfl, fun x _ y _ b _ ↦ ?_⟩, fun x _ a ha ↦ ?_, by simp [f]⟩
  · have htrans : polyTaylorTransport 1 y x (f x) b = f y b := by
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
      · rw [polyTaylorTransport_apply, Finset.sum_eq_single (0 : Fin 2)]
        · simp [f]
        · intro m _ hm0; simp [f, hm0]
        · exact fun h0 ↦ absurd (mem_filter.mpr ⟨mem_univ _, le_rfl⟩) h0
      · rw [polyTaylorTransport_apply, show f y 1 = 0 by simp [f]]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm1 : m = 1 := le_antisymm (Fin.le_last m) (mem_filter.mp hm).2
        subst hm1; simp [f]
    simp [htrans]
  · fin_cases a
    · simp [polyIntDeg_apply] at ha; linarith
    · simp [f]

/-- Negative `[Nontrivial]` witness for `IsModelledDistributionOn` on `[0, 1]` at
$\gamma = \frac{3}{2}$: a jump at $x = 0$ violates the $\frac{1}{2}$-Hölder bound. -/
theorem exists_not_isModelledDistributionOn_nontrivial :
    ∃ f : ℝ → Fin 2 → ℝ,
      ¬ IsModelledDistributionOn polyIntDeg (Set.Icc 0 1) (polyTaylorTransport 1) (3 / 2) f := by
  let f : ℝ → Fin 2 → ℝ := fun x k ↦ if x = 0 ∧ k = 0 then 1 else 0
  refine ⟨f, fun ⟨Cf, hCf, hfb⟩ ↦ ?_⟩
  set δ : ℝ := min 1 ((Cf + 1) ^ (-2 : ℝ))
  have hCf1_pos : 0 < Cf + 1 := by linarith
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hCf1_pos _)
  have hb := hfb 0 ⟨le_rfl, zero_le_one⟩ δ ⟨hδ_pos.le, min_le_left _ _⟩ 0
    (by simp [polyIntDeg_apply]; norm_num)
  have hfδ0 : f δ 0 = 0 := by simp [f, hδ_pos.ne']
  have htrans0 : polyTaylorTransport 1 δ 0 (f 0) 0 = 1 := by
    rw [polyTaylorTransport_apply, Finset.sum_eq_single (0 : Fin 2)]
    · simp [f]
    · intro m _ hm0; simp [f, hm0]
    · exact fun h0 ↦ absurd (mem_filter.mpr ⟨mem_univ _, le_rfl⟩) h0
  rw [hfδ0, htrans0, zero_sub, norm_neg, Real.norm_eq_abs, abs_one, Real.dist_eq, zero_sub,
    abs_neg, abs_of_pos hδ_pos, polyIntDeg_apply, Fin.val_zero, Nat.cast_zero, zero_add,
    show (3 : ℝ) / 2 - 1 = 1 / 2 by ring] at hb
  have hδ_rpow : δ ^ ((1 : ℝ) / 2) ≤ (Cf + 1)⁻¹ :=
    calc δ ^ ((1 : ℝ) / 2)
        ≤ ((Cf + 1) ^ (-2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by norm_num)
      _ = (Cf + 1) ^ ((-2 : ℝ) * ((1 : ℝ) / 2)) := (Real.rpow_mul hCf1_pos.le _ _).symm
      _ = (Cf + 1) ^ (-1 : ℝ) := by norm_num
      _ = (Cf + 1)⁻¹ := Real.rpow_neg_one (Cf + 1)
  have hprod : Cf * δ ^ ((1 : ℝ) / 2) < 1 :=
    calc Cf * δ ^ ((1 : ℝ) / 2) ≤ Cf * (Cf + 1)⁻¹ := mul_le_mul_of_nonneg_left hδ_rpow hCf
      _ < (Cf + 1) * (Cf + 1)⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hCf1_pos)
      _ = 1 := mul_inv_cancel₀ hCf1_pos.ne'
  linarith

end NonVacuityWitnesses

end ProbabilityTheory
