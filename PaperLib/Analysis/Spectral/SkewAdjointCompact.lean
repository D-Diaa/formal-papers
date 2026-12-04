/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.Matrix.YoulaZuminoForm
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Spectral Decomposition and Optimal Truncation of Compact Skew-Adjoint Operators

Real spectral decomposition for compact skew-adjoint operators `T : H →L[ℝ] H` (`T.adjoint = -T`)
on a real Hilbert space `H`, giving countable and antitone `2`-plane expansions, Parseval and
Hilbert–Schmidt identities, `(T.singularValue n : ℝ) = ω (n / 2)`, and best even-rank truncation.

## Main declarations

- `IsCompactOperator.neg_comp_self`, `IsCompactOperator.adjoint_comp_self`,
  `ContinuousLinearMap.adjoint_eq_neg_iff_inner`, `adjoint_eq_neg_iff_inner_self`,
  `inner_self_eq_zero_of_adjoint_eq_neg`, `adjoint_comp_self_eq_neg_comp_self`,
  `isSelfAdjoint_neg_comp_self`, `isPositive_neg_comp_self`, `inner_neg_comp_self_eq_norm_sq`,
  `ker_neg_comp_self_of_adjoint_eq_neg`, `comp_neg_comp_self`,
  `comp_adjoint_comp_self_of_adjoint_eq_neg`, `finiteDimensional_eigenspace_neg_comp_self`,
  `eigenspace_neg_comp_self_eq_bot_of_neg`, `exists_orthonormal_pairs_on_eigenspace_of_pos`,
  `ContinuousLinearMap.finiteDimensional_range_iff_of_pairs`,
  `IsCompactOperator.exists_orthonormal_pairs_of_adjoint_eq_neg`,
  `ContinuousLinearMap.exists_antitone_pairs_of_adjoint_eq_neg`, `hilbertSchmidtEnergy_eq_of_pairs`,
  `hilbertSchmidtEnergy_lt_top_iff_of_pairs`, `sq_hilbertSchmidtNorm_eq_of_pairs`,
  `singularValue_eq_of_antitone_pairs`, `exists_evenRankTrunc_bestApprox_of_pairs`,
  `exists_evenRankTrunc_bestApprox_of_adjoint_eq_neg`, `planarQuarterTurn`,
  `planarQuarterTurn_def`, `planarQuarterTurn_apply_zero`, `planarQuarterTurn_apply_one`,
  `planarQuarterTurn_adjoint`, `isCompactOperator_planarQuarterTurn`,
  `planarQuarterTurn_singularValue`, `sq_hilbertSchmidtNorm_planarQuarterTurn`,
  `even_finrank_range_of_adjoint_eq_neg`, `exists_odd_rank_not_adjoint_eq_neg`,
  `exists_infinite_rank_hilbertSchmidt_skew`.
-/

public section
noncomputable section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp
universe u v

/-! ### 1. Skew-Adjoint Operators and the Negative Square -/

section CompactSquare
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `T` is compact, then `-(T ∘L T)` is compact. -/
theorem IsCompactOperator.neg_comp_self {T : H →L[ℝ] H} (hTc : IsCompactOperator T) :
    IsCompactOperator (-(T ∘L T)) := (hTc.clm_comp T).neg

/-- If `T` is compact on a Hilbert space, then `T.adjoint ∘L T` is compact. -/
theorem IsCompactOperator.adjoint_comp_self [CompleteSpace H] {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) : IsCompactOperator (T.adjoint ∘L T) := hTc.clm_comp T.adjoint
end CompactSquare

namespace ContinuousLinearMap
section Basic
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `T.adjoint = -T` iff `⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ` for all `x, y : H`. -/
theorem adjoint_eq_neg_iff_inner (T : H →L[ℝ] H) :
    T.adjoint = -T ↔ ∀ x y : H, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ := by
  rw [eq_comm, eq_adjoint_iff]; simp [neg_eq_iff_eq_neg]

/-- `T.adjoint = -T` iff `⟪T x, x⟫_ℝ = 0` for all `x : H`. -/
theorem adjoint_eq_neg_iff_inner_self (T : H →L[ℝ] H) :
    T.adjoint = -T ↔ ∀ x : H, ⟪T x, x⟫_ℝ = 0 := by
  rw [adjoint_eq_neg_iff_inner]
  refine ⟨fun h x ↦ by linarith [h x x, real_inner_comm (T x) x], fun h x y ↦ ?_⟩
  have hxy := h (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h x, h y, real_inner_comm x] at hxy
  linarith

/-- Every skew-adjoint bounded operator satisfies `⟪T x, x⟫_ℝ = 0`. -/
theorem inner_self_eq_zero_of_adjoint_eq_neg {T : H →L[ℝ] H} (hT : T.adjoint = -T) (x : H) :
    ⟪T x, x⟫_ℝ = 0 := (adjoint_eq_neg_iff_inner_self T).mp hT x

/-- When `T.adjoint = -T`, `T.adjoint ∘L T = -(T ∘L T)`. -/
theorem adjoint_comp_self_eq_neg_comp_self {T : H →L[ℝ] H} (hT : T.adjoint = -T) :
    T.adjoint ∘L T = -(T ∘L T) := by rw [hT, neg_comp]

/-- When `T.adjoint = -T`, `-(T ∘L T)` is self-adjoint. -/
theorem isSelfAdjoint_neg_comp_self {T : H →L[ℝ] H} (hT : T.adjoint = -T) :
    IsSelfAdjoint (-(T ∘L T)) :=
  adjoint_comp_self_eq_neg_comp_self hT ▸ (isPositive_adjoint_comp_self T).isSelfAdjoint

/-- When `T.adjoint = -T`, `-(T ∘L T)` is positive. -/
theorem isPositive_neg_comp_self {T : H →L[ℝ] H} (hT : T.adjoint = -T) :
    (-(T ∘L T)).IsPositive := adjoint_comp_self_eq_neg_comp_self hT ▸ isPositive_adjoint_comp_self T

/-- When `T.adjoint = -T`, `⟪(-(T ∘L T)) x, x⟫_ℝ = ‖T x‖ ^ 2`. -/
theorem inner_neg_comp_self_eq_norm_sq {T : H →L[ℝ] H} (hT : T.adjoint = -T) (x : H) :
    ⟪(-(T ∘L T)) x, x⟫_ℝ = ‖T x‖ ^ 2 := by
  rw [← adjoint_comp_self_eq_neg_comp_self hT]
  simpa using (apply_norm_sq_eq_inner_adjoint_left T x).symm

/-- When `T.adjoint = -T`, `-(T ∘L T)` and `T` share the same kernel. -/
theorem ker_neg_comp_self_of_adjoint_eq_neg {T : H →L[ℝ] H} (hT : T.adjoint = -T) :
    LinearMap.ker (-(T ∘L T) : H →ₗ[ℝ] H) = LinearMap.ker (T : H →ₗ[ℝ] H) := by
  rw [show (-(T ∘L T) : H →ₗ[ℝ] H) = ((T.adjoint ∘L T : H →L[ℝ] H) : H →ₗ[ℝ] H) from by
    ext x; simp [adjoint_comp_self_eq_neg_comp_self hT]]
  exact ker_adjoint_comp_self T

omit [CompleteSpace H] in
/-- Any endomorphism `T` commutes with `-(T ∘L T)`. -/
theorem comp_neg_comp_self (T : H →L[ℝ] H) : T ∘L (-(T ∘L T)) = (-(T ∘L T)) ∘L T := by ext x; simp

/-- When `T.adjoint = -T`, `T` commutes with `T.adjoint ∘L T`. -/
theorem comp_adjoint_comp_self_of_adjoint_eq_neg {T : H →L[ℝ] H} (hT : T.adjoint = -T) :
    T ∘L (T.adjoint ∘L T) = (T.adjoint ∘L T) ∘L T := by
  rw [adjoint_comp_self_eq_neg_comp_self hT, comp_neg_comp_self]

/-- Every nonzero eigenspace of `-(T ∘L T)` for compact `T` is finite-dimensional. -/
theorem finiteDimensional_eigenspace_neg_comp_self {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ) :=
  finite_dimensional_eigenspace hTc.neg_comp_self μ hμ

/-- Negative eigenspaces of `-(T ∘L T)` are trivial when `T.adjoint = -T`. -/
theorem eigenspace_neg_comp_self_eq_bot_of_neg {T : H →L[ℝ] H} (hT : T.adjoint = -T)
    {μ : ℝ} (hμ : μ < 0) : Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ by
    have h1 := inner_neg_comp_self_eq_norm_sq hT x
    have h2 : ⟪(-(T ∘L T)) x, x⟫_ℝ = μ * ‖x‖ ^ 2 := by
      simpa [real_inner_smul_left, real_inner_self_eq_norm_sq] using
        congrArg (⟪·, x⟫_ℝ) (Module.End.mem_eigenspace_iff.mp hx)
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖T x‖, sq_nonneg ‖x‖]))

/-- Each positive eigenspace `E_μ` (`0 < μ`) of `-(T ∘L T)` splits into orthonormal 2-planes. -/
theorem exists_orthonormal_pairs_on_eigenspace_of_pos {T : H →L[ℝ] H} (hT : T.adjoint = -T)
    (hTc : IsCompactOperator T) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (m : ℕ) (q₁ q₂ : Fin m → H),
      (∀ i, q₁ i ∈ Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ ∧
        q₂ i ∈ Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ) ∧
      Orthonormal ℝ (Sum.elim q₁ q₂) ∧ (∀ i, T (q₁ i) = -(√μ) • q₂ i ∧ T (q₂ i) = (√μ) • q₁ i) ∧
      Submodule.span ℝ (Set.range (Sum.elim q₁ q₂)) =
        Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ ∧
      Module.finrank ℝ (Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ) = 2 * m := by
  let V := Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) μ
  have : FiniteDimensional ℝ V := finiteDimensional_eigenspace_neg_comp_self hTc hμ.ne'
  let T_V : V →ₗ[ℝ] V := (T : H →ₗ[ℝ] H).restrict fun _ hx ↦
    LinearMap.mem_eigenspace_neg_comp_self_map hx
  have hVtop : Module.End.eigenspace (-(T_V ∘ₗ T_V)) μ = ⊤ := eq_top_iff.mpr fun x _ ↦
    Module.End.mem_eigenspace_iff.mpr (Subtype.ext (by
      change -T (T x.1) = μ • x.1; simpa using Module.End.mem_eigenspace_iff.mp x.2))
  obtain ⟨m, q₁', q₂', _, horth', hTV_pairs, _, hrank'⟩ :=
    LinearMap.exists_orthonormal_pairs_on_eigenspace_of_pos (T := T_V)
      (fun x y ↦ (adjoint_eq_neg_iff_inner T).mp hT x.1 y.1) hμ
  have hdim_V : Module.finrank ℝ V = 2 * m := by rw [← hrank', hVtop, finrank_top]
  have horthH : Orthonormal ℝ (Sum.elim (fun i ↦ (q₁' i : H)) (fun i ↦ (q₂' i : H))) := by
    rw [orthonormal_iff_ite] at horth' ⊢; rintro (i | i) (j | j)
    exacts [by simpa using horth' (.inl i) (.inl j), by simpa using horth' (.inl i) (.inr j),
      by simpa using horth' (.inr i) (.inl j), by simpa using horth' (.inr i) (.inr j)]
  refine ⟨m, fun i ↦ (q₁' i : H), fun i ↦ (q₂' i : H), fun i ↦ ⟨(q₁' i).2, (q₂' i).2⟩, horthH,
    fun i ↦ ⟨congrArg Subtype.val (hTV_pairs i).1, congrArg Subtype.val (hTV_pairs i).2⟩,
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr <| by
      rintro _ ⟨i | i, rfl⟩ <;> [exact (q₁' i).2; exact (q₂' i).2]) (by
      rw [finrank_span_eq_card horthH.linearIndependent, Fintype.card_sum, Fintype.card_fin,
        hdim_V, two_mul]), hdim_V⟩

end Basic
end ContinuousLinearMap

/-! ### 2. Infinite-Dimensional Two-Plane Spectral Decomposition -/

section CountableDecomposition
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def natEquivSum : ℕ ⊕ ℕ ≃ ℕ :=
  ⟨Sum.elim (2 * ·) (2 * · + 1), fun m ↦ if m % 2 = 0 then .inl (m / 2) else .inr (m / 2),
   fun x ↦ by rcases x with k | k <;> simp [Nat.mul_mod_right]; omega,
   fun m ↦ by by_cases hm : m % 2 = 0 <;> simp [hm] <;> omega⟩

private lemma summable_comp_div_two {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun m : ℕ ↦ f (m / 2)) :=
  natEquivSum.summable_iff.mp <| Summable.sum (f := (fun m : ℕ ↦ f (m / 2)) ∘ natEquivSum)
    (by simpa [Function.comp_def, natEquivSum] using hf)
    (by simpa [Function.comp_def, natEquivSum, show ∀ k, (2 * k + 1) / 2 = k by omega] using hf)

private lemma rankTwoDiff_adjoint (u v : H) :
    (rankOne ℝ u v - rankOne ℝ v u).adjoint = -(rankOne ℝ u v - rankOne ℝ v u) := by
  rw [map_sub, adjoint_rankOne, adjoint_rankOne, neg_sub]

private lemma tsum_ofReal_sq_ne_top_iff {ι : Type*} (ω : ι → ℝ) :
    (∑' i, ENNReal.ofReal (ω i ^ 2)) ≠ ⊤ ↔ Summable (fun i ↦ ω i ^ 2) := by
  simp_rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; simp

private lemma hasSum_pair_of_injective {ι w α : Type*} [AddCommGroup α] [UniformSpace α]
    [IsUniformAddGroup α] [T2Space α] [CompleteSpace α] {f : ι ⊕ ι → w}
    (hf : Function.Injective f) (g : w → α) {L : α} (hs : ∀ a ∉ Set.range f, g a = 0)
    (hg : HasSum g L) : HasSum (fun i : ι ↦ g (f (.inl i)) + g (f (.inr i))) L := by
  have hg' := (hf.hasSum_iff fun a ha ↦ hs a (by simpa using ha)).mpr hg
  have hl := (hg'.summable.comp_injective Sum.inl_injective).hasSum
  have hr := (hg'.summable.comp_injective Sum.inr_injective).hasSum
  exact (hl.sum hr).unique hg' ▸ hl.add hr

private lemma hilbertBasis_of_orthonormal_pairs {ι : Type*} {T : H →L[ℝ] H}
    {q₁ q₂ : ι → H} (horth : Orthonormal ℝ (Sum.elim q₁ q₂))
    (hTq : ∀ i, ∃ ω : ℝ, T (q₁ i) = -ω • q₂ i ∧ T (q₂ i) = ω • q₁ i)
    (hker : ∀ x : H, (∀ i, ⟪q₁ i, x⟫_ℝ = 0 ∧ ⟪q₂ i, x⟫_ℝ = 0) → T x = 0) :
    ∃ (w : Set H) (b : HilbertBasis w ℝ H) (f : ι ⊕ ι → w),
      Function.Injective f ∧ (∀ i, b (f (.inl i)) = q₁ i ∧ b (f (.inr i)) = q₂ i) ∧
      (∀ a ∉ Set.range f, T (b a) = 0) ∧ (Pairwise fun a₁ a₂ ↦ ⟪T (b a₁), T (b a₂)⟫_ℝ = 0) := by
  classical
  obtain ⟨w, b, hsw, hb⟩ := horth.toSubtypeRange.exists_hilbertBasis_extension
  let f : ι ⊕ ι → w := fun x ↦ ⟨Sum.elim q₁ q₂ x, hsw ⟨x, rfl⟩⟩
  have hba (a : w) : b a = a.1 := congrFun hb a
  have hTout (a : w) (ha : a ∉ Set.range f) : T (b a) = 0 := hker _ fun i ↦ by
    have hq (x : ι ⊕ ι) : ⟪Sum.elim q₁ q₂ x, b a⟫_ℝ = 0 := by
      simpa [hba, f, show f x ≠ a from fun h ↦ ha ⟨x, h⟩] using
        orthonormal_iff_ite.mp b.orthonormal (f x) a
    exact ⟨hq (.inl i), hq (.inr i)⟩
  refine ⟨w, b, f, fun _ _ h ↦ horth.linearIndependent.injective (congrArg Subtype.val h),
    fun i ↦ ⟨hba _, hba _⟩, hTout, fun a₁ a₂ hne ↦ ?_⟩
  by_cases ha₁ : a₁ ∈ Set.range f; swap; · simp [hTout a₁ ha₁]
  by_cases ha₂ : a₂ ∈ Set.range f; swap; · simp [hTout a₂ ha₂]
  obtain ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩ := And.intro ha₁ ha₂
  have hsw_eq (x : ι ⊕ ι) : ∃ c : ℝ, T (b (f x)) = c • Sum.elim q₁ q₂ x.swap := by
    rcases x with i | i <;> obtain ⟨ω, h1, h2⟩ := hTq i <;>
      [exact ⟨-ω, by rw [hba]; exact h1⟩; exact ⟨ω, by rw [hba]; exact h2⟩]
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := And.intro (hsw_eq x₁) (hsw_eq x₂)
  rw [hc₁, hc₂, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth x₁.swap x₂.swap,
    ite_eq_right fun h ↦ hne (congrArg f (by simpa using congrArg Sum.swap h)), mul_zero, mul_zero]

private lemma spectral_expansions_of_pairs {ι ι' : Type*} {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) {q₁ q₂ : ι → H} (horth : Orthonormal ℝ (Sum.elim q₁ q₂))
    {ω : ι → ℝ} (hω0 : ∀ i, 0 ≤ ω i)
    (hTq : ∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i)
    (hker : ∀ x : H, (∀ i, ⟪q₁ i, x⟫_ℝ = 0 ∧ ⟪q₂ i, x⟫_ℝ = 0) → T x = 0)
    (b' : HilbertBasis ι' ℝ H) :
    HasSum (fun i ↦ ω i • (rankOne ℝ (q₁ i) (q₂ i) - rankOne ℝ (q₂ i) (q₁ i))) T ∧
    (∀ x : H, HasSum (fun i ↦ ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) (T x)) ∧
    (∀ x : H, HasSum (fun i ↦ ω i ^ 2 * (⟪q₁ i, x⟫_ℝ ^ 2 + ⟪q₂ i, x⟫_ℝ ^ 2)) (‖T x‖ ^ 2)) ∧
    T.hilbertSchmidtEnergy b' = ∑' i, 2 * ENNReal.ofReal (ω i ^ 2) := by
  classical
  obtain ⟨w, b, f, hf, hbe, hTout, hTorth⟩ :=
    hilbertBasis_of_orthonormal_pairs horth (fun i ↦ ⟨ω i, hTq i⟩) hker
  have hq₁ (i : ι) : ‖q₁ i‖ = 1 := horth.norm_eq_one (.inl i)
  have hq₂ (i : ι) : ‖q₂ i‖ = 1 := horth.norm_eq_one (.inr i)
  have hrank : HasSum (fun i ↦ ω i • (rankOne ℝ (q₁ i) (q₂ i) - rankOne ℝ (q₂ i) (q₁ i))) T :=
    (hasSum_pair_of_injective hf (fun a ↦ rankOne ℝ (T (b a)) (b a))
      (fun a ha ↦ by simp [hTout a ha]) (b.hasSum_rankOne hTc hTorth)).congr_fun fun i ↦ by
        rw [(hbe i).1, (hbe i).2, (hTq i).1, (hTq i).2]; ext z; simp [rankOne_apply]; module
  refine ⟨hrank, fun x ↦ by
      simpa [rankOne_apply] using (ContinuousLinearMap.apply ℝ H x).hasSum hrank,
    fun x ↦ (hasSum_pair_of_injective hf (fun a ↦ ‖⟪b a, x⟫_ℝ‖ ^ 2 * ‖T (b a)‖ ^ 2)
      (fun a ha ↦ by simp [hTout a ha])
      (b.hasSum_norm_sq_inner_mul_norm_sq_apply hTorth x)).congr_fun fun i ↦ ?_, ?_⟩
  · simp only [(hbe i).1, (hbe i).2, (hTq i).1, (hTq i).2, norm_smul, norm_neg, Real.norm_eq_abs,
      sq_abs, abs_of_nonneg (hω0 i), hq₁ i, hq₂ i, mul_one]; ring
  · rw [T.hilbertSchmidtEnergy_indep b' b, T.hilbertSchmidtEnergy_def,
      ← ((hf.hasSum_iff fun a ha ↦ by simp [hTout a (by simpa using ha)]).mpr
        CompleteLattice.summable.hasSum).tsum_eq,
      CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    have hn (s : ι ⊕ ι) : ‖T (b (f s))‖ₑ ^ 2 = ENNReal.ofReal (ω (Sum.elim id id s) ^ 2) := by
      rcases s with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, (hbe i).1, (hbe i).2,
        (hTq i).1, (hTq i).2, ← ofReal_norm, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (hω0 i), hq₁ i, hq₂ i, mul_one, ← ENNReal.ofReal_pow (hω0 i)]
    simp_rw [Function.comp_def, hn]
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq,
      ← CompleteLattice.summable.tsum_add CompleteLattice.summable, two_mul]

omit [CompleteSpace H] in
/-- Given orthonormal pair decomposition `(q₁, q₂, ω)` of `T`, `T` has finite-dimensional range
iff `ι` is finite. -/
theorem ContinuousLinearMap.finiteDimensional_range_iff_of_pairs {ι : Type*} {T : H →L[ℝ] H}
    {q₁ q₂ : ι → H} (horth : Orthonormal ℝ (Sum.elim q₁ q₂))
    {ω : ι → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hTq : ∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i)
    (happly : ∀ x : H, HasSum (fun i ↦ ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) (T x)) :
    FiniteDimensional ℝ (LinearMap.range (T : H →ₗ[ℝ] H)) ↔ Finite ι := by
  refine ⟨fun _ ↦ (LinearIndependent.of_comp (v := fun i ↦ (⟨q₁ i, ⟨(ω i)⁻¹ • q₂ i, by
      simp [(hTq i).2, (hω_pos i).ne']⟩⟩ : LinearMap.range (T : H →ₗ[ℝ] H)))
      (LinearMap.range (T : H →ₗ[ℝ] H)).subtype
      (horth.comp Sum.inl Sum.inl_injective).linearIndependent).finite, fun _ ↦ ?_⟩
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (Sum.elim q₁ q₂))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hle : LinearMap.range (T : H →ₗ[ℝ] H) ≤ Submodule.span ℝ (Set.range (Sum.elim q₁ q₂)) := by
    rintro _ ⟨x, rfl⟩; change T x ∈ _; rw [(happly x).unique (hasSum_fintype _)]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
  exact Submodule.finiteDimensional_of_le hle

omit [CompleteSpace H] in
private lemma orthonormal_sigma_pairs {ι : Type*} {S : H →ₗ[ℝ] H} (hS : S.IsSymmetric)
    {P : ι → ℝ} (hP : Function.Injective P) {m : ι → ℕ} {q₁ q₂ : ∀ i, Fin (m i) → H}
    (hmem : ∀ i j, q₁ i j ∈ Module.End.eigenspace S (P i) ∧
      q₂ i j ∈ Module.End.eigenspace S (P i))
    (horth : ∀ i, Orthonormal ℝ (Sum.elim (q₁ i) (q₂ i))) :
    Orthonormal ℝ (Sum.elim (fun p : Σ i, Fin (m i) ↦ q₁ p.1 p.2)
      (fun p : Σ i, Fin (m i) ↦ q₂ p.1 p.2)) := by
  classical
  let g : (Σ i, Fin (m i)) ⊕ (Σ i, Fin (m i)) → Σ i, Fin (m i) ⊕ Fin (m i) :=
    Sum.elim (fun p ↦ ⟨p.1, .inl p.2⟩) (fun p ↦ ⟨p.1, .inr p.2⟩)
  have hg : Function.Injective g := fun x y h ↦ by
    rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;> cases h <;> rfl
  have hw : Orthonormal ℝ fun p : Σ i, Fin (m i) ⊕ Fin (m i) ↦ Sum.elim (q₁ p.1) (q₂ p.1) p.2 := by
    rw [orthonormal_iff_ite]; rintro ⟨μ₁, x₁⟩ ⟨μ₂, x₂⟩
    by_cases hμ : μ₁ = μ₂
    · subst hμ; simpa using orthonormal_iff_ite.mp (horth μ₁) x₁ x₂
    · rw [ite_eq_right fun h ↦ hμ (by cases h; rfl)]
      refine hS.orthogonalFamily_eigenspaces (hP.ne hμ) ⟨_, ?_⟩ ⟨_, ?_⟩
      · cases x₁ with | inl i => exact (hmem _ i).1 | inr i => exact (hmem _ i).2
      · cases x₂ with | inl j => exact (hmem _ j).1 | inr j => exact (hmem _ j).2
  convert hw.comp g hg; ext (⟨a, i⟩ | ⟨a, i⟩) <;> rfl

/-- **Real spectral decomposition of a compact skew-adjoint operator**: countable orthonormal
`2`-plane decomposition with positive frequencies tending to `0` along `cofinite`. -/
theorem IsCompactOperator.exists_orthonormal_pairs_of_adjoint_eq_neg {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hT : T.adjoint = -T) :
    ∃ (ι : Type u) (q₁ q₂ : ι → H) (ω : ι → ℝ),
      Countable ι ∧ Orthonormal ℝ (Sum.elim q₁ q₂) ∧ (∀ i, 0 < ω i) ∧
      Tendsto ω cofinite (𝓝 0) ∧ (∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i) ∧
      HasSum (fun i ↦ ω i • (rankOne ℝ (q₁ i) (q₂ i) - rankOne ℝ (q₂ i) (q₁ i))) T ∧
      (∀ x : H, HasSum (fun i ↦ ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) (T x)) ∧
      (∀ x : H, HasSum (fun i ↦ ω i ^ 2 * (⟪q₁ i, x⟫_ℝ ^ 2 + ⟪q₂ i, x⟫_ℝ ^ 2)) (‖T x‖ ^ 2)) ∧
      (FiniteDimensional ℝ (LinearMap.range (T : H →ₗ[ℝ] H)) ↔ Finite ι) := by
  classical
  let S : H →L[ℝ] H := -(T ∘L T)
  have hS_symm : (S : H →ₗ[ℝ] H).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_neg_comp_self hT).isSymmetric
  have hpos (μ : {μ : ℝ // 0 < μ}) :=
    ContinuousLinearMap.exists_orthonormal_pairs_on_eigenspace_of_pos hT hTc μ.2
  let ι₀ := Σ μ : {μ : ℝ // 0 < μ}, Fin (hpos μ).choose
  let q₁₀ : ι₀ → H := fun p ↦ (hpos p.1).choose_spec.choose p.2
  let q₂₀ : ι₀ → H := fun p ↦ (hpos p.1).choose_spec.choose_spec.choose p.2
  let ω₀ : ι₀ → ℝ := fun p ↦ √p.1.1
  have hspec (μ : {μ : ℝ // 0 < μ}) := (hpos μ).choose_spec.choose_spec.choose_spec
  have horth₀ : Orthonormal ℝ (Sum.elim q₁₀ q₂₀) := orthonormal_sigma_pairs hS_symm
    Subtype.coe_injective (fun μ j ↦ (hspec μ).1 j) fun μ ↦ (hspec μ).2.1
  have hω₀_pos (p : ι₀) : 0 < ω₀ p := Real.sqrt_pos.mpr p.1.2
  have hfin_ge {ε : ℝ} (hε : 0 < ε) : {p : ι₀ | ε ≤ ω₀ p}.Finite := by
    refine ((horth₀.comp Sum.inl Sum.inl_injective).finite_setOf_le_norm_apply hTc.neg_comp_self
      (sq_pos_of_pos hε)).subset fun p hp ↦ ?_
    have heig : S (q₁₀ p) = p.1.1 • q₁₀ p := Module.End.mem_eigenspace_iff.mp ((hspec p.1).1 p.2).1
    have hnq : ‖q₁₀ p‖ = 1 := horth₀.norm_eq_one (.inl p)
    rw [Set.mem_ofPred_eq] at hp ⊢; dsimp
    rw [heig, norm_smul, Real.norm_eq_abs, abs_of_pos p.1.2, hnq, mul_one, ← Real.sq_sqrt p.1.2.le]
    exact pow_le_pow_left₀ hε.le hp 2
  have hcount₀ : Countable ι₀ := Set.countable_univ_iff.mp ((Set.countable_iUnion fun n : ℕ ↦
    (hfin_ge (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).countable).mono fun p _ ↦
      let ⟨n, hn⟩ := exists_nat_one_div_lt (hω₀_pos p); Set.mem_iUnion.mpr ⟨n, hn.le⟩)
  have htend₀ : Tendsto ω₀ cofinite (𝓝 0) :=
    tendsto_order.2 ⟨fun _ ha ↦ Eventually.of_forall fun p ↦ ha.trans (hω₀_pos p),
      fun _ hε ↦ eventually_cofinite.2 (by simpa only [not_lt] using hfin_ge hε)⟩
  obtain ⟨sS, bS, ν, hbS, heig⟩ :=
    S.exists_hilbertBasis_forall_hasEigenvector hTc.neg_comp_self hS_symm
  have hker₀ (x : H) (hx : ∀ p : ι₀, ⟪q₁₀ p, x⟫_ℝ = 0 ∧ ⟪q₂₀ p, x⟫_ℝ = 0) : T x = 0 := by
    have hzero (v : sS) : bS.repr (S x) v = 0 := by
      have hv : S (bS v) = ν v • bS v := by
        simpa [congrFun hbS v] using Module.End.mem_eigenspace_iff.mp (heig v).1
      rw [bS.repr_apply_apply, show ⟪bS v, S x⟫_ℝ = ⟪S (bS v), x⟫_ℝ from (hS_symm (bS v) x).symm,
        hv, inner_smul_left, congrFun hbS v]
      have hv_eig : v.1 ∈ Module.End.eigenspace (-(T ∘L T) : H →ₗ[ℝ] H) (ν v) :=
        Module.End.mem_eigenspace_iff.mpr (by simpa [S, congrFun hbS v] using hv)
      rcases lt_trichotomy (ν v) 0 with hlt | heq | hgt
      · rw [ContinuousLinearMap.eigenspace_neg_comp_self_eq_bot_of_neg hT hlt] at hv_eig
        exact absurd (by simpa using hv_eig) (heig v).2
      · simp [heq]
      · have hle : Submodule.span ℝ (Set.range (Sum.elim (fun j ↦ q₁₀ ⟨⟨ν v, hgt⟩, j⟩)
            (fun j ↦ q₂₀ ⟨⟨ν v, hgt⟩, j⟩))) ≤ LinearMap.ker (innerSL ℝ x : H →ₗ[ℝ] ℝ) :=
          Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ by
            rcases j with j | j
            · change ⟪x, q₁₀ ⟨⟨ν v, hgt⟩, j⟩⟫_ℝ = 0; rw [real_inner_comm]; exact (hx _).1
            · change ⟪x, q₂₀ ⟨⟨ν v, hgt⟩, j⟩⟫_ℝ = 0; rw [real_inner_comm]; exact (hx _).2)
        have hvx : ⟪x, v.1⟫_ℝ = 0 := hle ((hspec ⟨ν v, hgt⟩).2.2.2.1.symm ▸ hv_eig)
        rw [real_inner_comm] at hvx; simp [hvx]
    have hSx : S x = 0 := bS.repr.injective (by ext v; simp [hzero v])
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [← ContinuousLinearMap.inner_neg_comp_self_eq_norm_sq hT x,
        show -(T ∘L T) = S from rfl, hSx, inner_zero_left]))
  let ι := ULift.{u} ι₀; let e : ι ≃ ι₀ := Equiv.ulift
  have horth : Orthonormal ℝ (Sum.elim (q₁₀ ∘ e) (q₂₀ ∘ e)) := by
    convert horth₀.comp (Sum.map e e) (Sum.map_injective.mpr ⟨e.injective, e.injective⟩)
    ext (i | i) <;> rfl
  have hTq (i : ι) := (hspec (e i).1).2.2.1 (e i).2
  obtain ⟨hrank, happly, hparseval, _⟩ := spectral_expansions_of_pairs hTc horth
    (fun i ↦ (hω₀_pos (e i)).le) hTq (fun x hx ↦ hker₀ x fun p ↦ hx (e.symm p)) bS
  exact ⟨ι, q₁₀ ∘ e, q₂₀ ∘ e, ω₀ ∘ e, e.countable_iff.mpr hcount₀, horth,
    fun i ↦ hω₀_pos (e i), htend₀.comp e.injective.tendsto_cofinite, hTq, hrank, happly, hparseval,
    ContinuousLinearMap.finiteDimensional_range_iff_of_pairs horth (fun i ↦ hω₀_pos (e i)) hTq
      happly⟩

private noncomputable def greedySeqPref {ι : Type*} (next : ∀ n, (Fin n → ι) → ι) :
    (n : ℕ) → Fin n → ι
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (greedySeqPref next n) (next n (greedySeqPref next n))

private lemma exists_antitone_equiv_nat {ι : Type*} [Infinite ι]
    {ω : ι → ℝ} (hω_pos : ∀ i, 0 < ω i) (htend : Tendsto ω cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (ω ∘ e) := by
  classical
  have hfin (r : ℝ) (hr : 0 < r) : {i : ι | r ≤ ω i}.Finite := by
    simpa only [eventually_cofinite, not_lt] using htend.eventually_lt_const hr
  have step (n : ℕ) (f : Fin n → ι) :
      ∃ m : ι, (∀ k : Fin n, m ≠ f k) ∧ ∀ x : ι, (∀ k : Fin n, x ≠ f k) → ω x ≤ ω m := by
    obtain ⟨i₀, hi₀⟩ := (Set.infinite_univ.sdiff (Set.finite_range f)).nonempty
    have hF := (hfin (ω i₀) (hω_pos i₀)).inter_of_left {x : ι | ∀ k : Fin n, x ≠ f k}
    obtain ⟨m, hm, hmax⟩ := hF.toFinset.exists_max_image ω ⟨i₀, hF.mem_toFinset.mpr
      ⟨show ω i₀ ≤ ω i₀ from le_rfl, fun k hk ↦ hi₀.2 ⟨k, hk.symm⟩⟩⟩
    exact ⟨m, (hF.mem_toFinset.mp hm).2, fun x hx ↦ if hx0 : ω i₀ ≤ ω x then
      hmax x (hF.mem_toFinset.mpr ⟨hx0, hx⟩)
      else (not_le.mp hx0).le.trans (hF.mem_toFinset.mp hm).1⟩
  let next (n : ℕ) (f : Fin n → ι) : ι := (step n f).choose
  let seq (n : ℕ) : ι := next n (greedySeqPref next n)
  have hpref (n : ℕ) (k : Fin n) : greedySeqPref next n k = seq k.1 := by
    induction n with
    | zero => exact Fin.elim0 k
    | succ n ih => induction k using Fin.lastCases with
      | last => rw [greedySeqPref, Fin.snoc_last]
      | cast j => rw [greedySeqPref, Fin.snoc_castSucc]; exact ih j
  have seq_ne (n : ℕ) (k : Fin n) : seq n ≠ seq k.1 :=
    hpref n k ▸ (step n (greedySeqPref next n)).choose_spec.1 k
  have seq_max (n : ℕ) (x : ι) (hx : ∀ k : Fin n, x ≠ seq k.1) : ω x ≤ ω (seq n) :=
    (step n (greedySeqPref next n)).choose_spec.2 x fun k ↦ hpref n k ▸ hx k
  have hinj : Function.Injective seq := fun m n hmn ↦
    (lt_trichotomy m n).elim (fun h ↦ absurd hmn.symm (seq_ne n ⟨m, h⟩))
      (·.elim id fun h ↦ absurd hmn (seq_ne m ⟨n, h⟩))
  refine ⟨Equiv.ofBijective seq ⟨hinj, fun x ↦ by_contra fun hx ↦
    (Set.infinite_range_of_injective hinj).not_finite ((hfin (ω x) (hω_pos x)).subset <|
      Set.range_subset_iff.mpr fun n ↦ seq_max n x fun k hk ↦ hx ⟨k.1, hk.symm⟩)⟩,
    fun m n hmn ↦ by induction hmn with | refl => exact le_rfl | @step k _ ih =>
      exact ih.trans' (seq_max k (seq (k + 1)) fun j ↦ seq_ne _ ⟨j.1, by omega⟩)⟩

end CountableDecomposition

namespace ContinuousLinearMap
section OrderedDecomposition
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasSum_of_equiv_lt {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {N : ℕ∞} (e : {n : ℕ // (n : ℕ∞) < N} ≃ ι) {f : ℕ → α}
    (hf0 : ∀ n : ℕ, ¬ (n : ℕ∞) < N → f n = 0) {g : ι → α} {a : α} (hg : HasSum g a)
    (heq : ∀ i : {n : ℕ // (n : ℕ∞) < N}, f i.1 = g (e i)) : HasSum f a := by
  rw [← Subtype.coe_injective.hasSum_iff fun n hn ↦ hf0 n fun h ↦ hn ⟨⟨n, h⟩, rfl⟩]
  exact (e.hasSum_iff.mpr hg).congr_fun heq

/-- **Decreasing `ℕ`-indexed spectral decomposition of a compact skew-adjoint operator**. -/
theorem exists_antitone_pairs_of_adjoint_eq_neg {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hT : T.adjoint = -T) :
    ∃ (N : ℕ∞) (ω : ℕ → ℝ) (q₁ q₂ : ℕ → H),
      (∀ n, 0 ≤ ω n) ∧ Antitone ω ∧ Tendsto ω atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < ω n ↔ (n : ℕ∞) < N) ∧ (∀ n : ℕ, N ≤ n → q₁ n = 0 ∧ q₂ n = 0) ∧
      Orthonormal ℝ (Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ q₁ i.1)
        (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ q₂ i.1)) ∧
      (∀ n, T (q₁ n) = -(ω n) • q₂ n ∧ T (q₂ n) = (ω n) • q₁ n) ∧
      HasSum (fun n ↦ ω n • (rankOne ℝ (q₁ n) (q₂ n) - rankOne ℝ (q₂ n) (q₁ n))) T ∧
      (∀ x : H, HasSum (fun n ↦ ω n • (⟪q₂ n, x⟫_ℝ • q₁ n - ⟪q₁ n, x⟫_ℝ • q₂ n)) (T x)) ∧
      (∀ x : H, HasSum (fun n ↦ ω n ^ 2 * (⟪q₁ n, x⟫_ℝ ^ 2 + ⟪q₂ n, x⟫_ℝ ^ 2)) (‖T x‖ ^ 2)) ∧
      (FiniteDimensional ℝ (LinearMap.range (T : H →ₗ[ℝ] H)) ↔ N ≠ ⊤) := by
  obtain ⟨ι, q₁₀, q₂₀, ω₀, _, horth₀, hω₀_pos, htend₀, hTq₀, hrank₀, happly₀, hparseval₀,
    hfin_iff⟩ := hTc.exists_orthonormal_pairs_of_adjoint_eq_neg hT
  obtain ⟨N, e, hanti, htend, hfinN⟩ : ∃ (N : ℕ∞) (e : {n : ℕ // (n : ℕ∞) < N} ≃ ι),
      Antitone (fun i ↦ ω₀ (e i)) ∧
      Tendsto (fun n : ℕ ↦ if h : (n : ℕ∞) < N then ω₀ (e ⟨n, h⟩) else 0) atTop (𝓝 0) ∧
      (FiniteDimensional ℝ (LinearMap.range (T : H →ₗ[ℝ] H)) ↔ N ≠ ⊤) := by
    rcases finite_or_infinite ι with hfin | hinf
    · let k := Nat.card ι
      let e₀ : Fin k ≃ ι := (Finite.equivFinOfCardEq (rfl : Nat.card ι = k)).symm
      let eFin : Fin k ≃ ι := (Tuple.sortDesc (ω₀ ∘ e₀) : Fin k ≃ Fin k).trans e₀
      refine ⟨k, ⟨fun i ↦ eFin ⟨i.1, Nat.cast_lt.mp i.2⟩,
        fun a ↦ ⟨(eFin.symm a).1, Nat.cast_lt.mpr (eFin.symm a).2⟩,
        fun _ ↦ Subtype.ext (by simp), fun _ ↦ by simp⟩,
        fun _ _ hab ↦ Tuple.antitone_sortDesc (ω₀ ∘ e₀) (Fin.mk_le_mk.mpr hab),
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ by
          simp [show ¬ (n : ℕ∞) < k from not_lt.mpr (Nat.cast_le.mpr hn)]⟩),
        by simp [hfin_iff, hfin]⟩
    · obtain ⟨eℕ, hω_anti⟩ := exists_antitone_equiv_nat hω₀_pos htend₀
      refine ⟨⊤, (Equiv.subtypeUnivEquiv fun _ ↦ WithTop.coe_lt_top _).trans eℕ,
        fun _ _ hab ↦ hω_anti hab,
        (htend₀.comp (eℕ.injective.tendsto_cofinite.comp (by
          rw [Nat.cofinite_eq_atTop]; exact tendsto_id))).congr (fun n ↦ by
          split_ifs with h; exacts [rfl, absurd (WithTop.coe_lt_top n) h]),
        by simp [hfin_iff, not_finite_iff_infinite.mpr hinf]⟩
  let ω : ℕ → ℝ := fun n ↦ if h : (n : ℕ∞) < N then ω₀ (e ⟨n, h⟩) else 0
  let q₁ : ℕ → H := fun n ↦ if h : (n : ℕ∞) < N then q₁₀ (e ⟨n, h⟩) else 0
  let q₂ : ℕ → H := fun n ↦ if h : (n : ℕ∞) < N then q₂₀ (e ⟨n, h⟩) else 0
  refine ⟨N, ω, q₁, q₂, fun n ↦ by dsimp [ω]; split_ifs; exacts [(hω₀_pos _).le, le_rfl],
    fun m n hmn ↦ by
      dsimp only [ω]; split_ifs with hm hn hn
      exacts [hanti (Subtype.mk_le_mk.mpr hmn),
        absurd (lt_of_le_of_lt (Nat.cast_le.mpr hmn) hm) hn, (hω₀_pos _).le, le_rfl],
    htend, fun n ↦ by dsimp [ω]; split_ifs with h <;> simp [h, hω₀_pos],
    fun n hn ↦ by simp [q₁, q₂, not_lt.mpr hn], ?_,
    fun n ↦ by dsimp [ω, q₁, q₂]; split_ifs; exacts [hTq₀ _, by simp],
    hasSum_of_equiv_lt e (fun n hn ↦ by simp [ω, hn]) hrank₀ fun i ↦ by simp [ω, q₁, q₂, i.2],
    fun x ↦ hasSum_of_equiv_lt e (fun n hn ↦ by simp [ω, hn]) (happly₀ x)
      fun i ↦ by simp [ω, q₁, q₂, i.2],
    fun x ↦ hasSum_of_equiv_lt e (fun n hn ↦ by simp [ω, hn]) (hparseval₀ x)
      fun i ↦ by simp [ω, q₁, q₂, i.2], hfinN⟩
  convert horth₀.comp (Sum.map e e) (Sum.map_injective.mpr ⟨e.injective, e.injective⟩)
  ext (i | i) <;> simp [q₁, q₂, i.2]

/-- **Hilbert–Schmidt energy from orthonormal pairs**. -/
theorem hilbertSchmidtEnergy_eq_of_pairs {ι ι' : Type*} {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) {q₁ q₂ : ι → H} (horth : Orthonormal ℝ (Sum.elim q₁ q₂))
    {ω : ι → ℝ} (hω_nonneg : ∀ i, 0 ≤ ω i)
    (hTq : ∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i)
    (happly : ∀ x : H, HasSum (fun i ↦ ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) (T x))
    (b : HilbertBasis ι' ℝ H) :
    T.hilbertSchmidtEnergy b = ∑' i, 2 * ENNReal.ofReal (ω i ^ 2) :=
  (spectral_expansions_of_pairs hTc horth hω_nonneg hTq (fun x hx ↦ (happly x).unique (by
    convert hasSum_zero with i; simp [(hx i).1, (hx i).2])) b).2.2.2

/-- **Hilbert–Schmidt criterion**: `T.hilbertSchmidtEnergy b < ⊤` iff
`Summable (fun i ↦ ω i ^ 2)`. -/
theorem hilbertSchmidtEnergy_lt_top_iff_of_pairs {ι ι' : Type*} {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) {q₁ q₂ : ι → H} (horth : Orthonormal ℝ (Sum.elim q₁ q₂))
    {ω : ι → ℝ} (hω_nonneg : ∀ i, 0 ≤ ω i)
    (hTq : ∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i)
    (happly : ∀ x : H, HasSum (fun i ↦ ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) (T x))
    (b : HilbertBasis ι' ℝ H) :
    T.hilbertSchmidtEnergy b < ⊤ ↔ Summable (fun i ↦ ω i ^ 2) := by
  rw [hilbertSchmidtEnergy_eq_of_pairs hTc horth hω_nonneg hTq happly b, lt_top_iff_ne_top,
    ENNReal.tsum_mul_left]
  exact ⟨fun h ↦ (tsum_ofReal_sq_ne_top_iff ω).mp (fun ht ↦ h (by simp [ht])),
    fun h ↦ ENNReal.mul_ne_top (by simp) ((tsum_ofReal_sq_ne_top_iff ω).mpr h)⟩

/-- **Hilbert–Schmidt norm formula**: `T.hilbertSchmidtNorm ^ 2 = 2 * ∑' i, ω i ^ 2`. -/
theorem sq_hilbertSchmidtNorm_eq_of_pairs {ι : Type*} {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) {q₁ q₂ : ι → H} (horth : Orthonormal ℝ (Sum.elim q₁ q₂))
    {ω : ι → ℝ} (hω_nonneg : ∀ i, 0 ≤ ω i)
    (hTq : ∀ i, T (q₁ i) = -(ω i) • q₂ i ∧ T (q₂ i) = (ω i) • q₁ i)
    (happly : ∀ x : H, HasSum (fun i ↦ ω i • (⟪q₂ i, x⟫_ℝ • q₁ i - ⟪q₁ i, x⟫_ℝ • q₂ i)) (T x)) :
    T.hilbertSchmidtNorm ^ 2 = 2 * ∑' i, ω i ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [T.sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_eq_of_pairs hTc horth hω_nonneg hTq happly b,
    ENNReal.tsum_mul_left]
  by_cases hsum : Summable fun i ↦ ω i ^ 2
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  · rw [not_ne_iff.mp fun hne ↦ hsum ((tsum_ofReal_sq_ne_top_iff ω).mp hne), ENNReal.mul_top
      (by simp), ENNReal.toReal_top, tsum_eq_zero_of_not_summable hsum, mul_zero]

/-- **Singular values of a compact skew-adjoint decomposition**:
`(T.singularValue n : ℝ) = ω (n / 2)`. -/
theorem singularValue_eq_of_antitone_pairs {T : H →L[ℝ] H}
    {N : ℕ∞} {ω : ℕ → ℝ} (hω_nonneg : ∀ n, 0 ≤ ω n) (hanti : Antitone ω)
    (hpos_iff : ∀ n : ℕ, 0 < ω n ↔ (n : ℕ∞) < N) {q₁ q₂ : ℕ → H}
    (horth : Orthonormal ℝ (Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ q₁ i.1)
      (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ q₂ i.1)))
    (hTq : ∀ n, T (q₁ n) = -(ω n) • q₂ n ∧ T (q₂ n) = (ω n) • q₁ n)
    (happly : ∀ x : H, HasSum (fun n ↦ ω n • (⟪q₂ n, x⟫_ℝ • q₁ n - ⟪q₁ n, x⟫_ℝ • q₂ n)) (T x))
    (n : ℕ) : (T.singularValue n : ℝ) = ω (n / 2) := by
  classical
  let I := {k : ℕ // (k : ℕ∞) < N}
  obtain ⟨w, b, e, he_inj, hbe, hTout, hTorth⟩ := hilbertBasis_of_orthonormal_pairs horth
    (fun i ↦ ⟨ω i.1, hTq i.1⟩) fun x hx ↦ (happly x).unique (hasSum_zero.congr_fun fun k ↦ by
      by_cases hk : (k : ℕ∞) < N
      · simp [(hx ⟨k, hk⟩).1, (hx ⟨k, hk⟩).2]
      · simp [le_antisymm (not_lt.mp fun h ↦ hk ((hpos_iff k).mp h)) (hω_nonneg k)])
  let J := {m : ℕ // ((m / 2 : ℕ) : ℕ∞) < N}
  let g : J → I ⊕ I := fun m ↦ if m.1 % 2 = 0 then .inl ⟨m.1 / 2, m.2⟩ else .inr ⟨m.1 / 2, m.2⟩
  let f : J → w := fun m ↦ e (g m)
  have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
    have hg := he_inj hab
    have hdiv : a.1 / 2 = b.1 / 2 ∧ a.1 % 2 = b.1 % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb <;>
        simp only [g, ha, hb, ↓reduceIte, one_ne_zero] at hg
      · exact ⟨congrArg Subtype.val (Sum.inl.inj hg), ha.trans hb.symm⟩
      · exact absurd hg Sum.inl_ne_inr
      · exact absurd hg Sum.inr_ne_inl
      · exact ⟨congrArg Subtype.val (Sum.inr.inj hg), ha.trans hb.symm⟩
    omega
  have hq₁ (i : I) : ‖q₁ i.1‖ = 1 := horth.norm_eq_one (.inl i)
  have hq₂ (i : I) : ‖q₂ i.1‖ = 1 := horth.norm_eq_one (.inr i)
  have hf_norm (m : J) : ‖T (b (f m))‖ = ω (m.1 / 2) := by
    dsimp [f, g]; split_ifs <;> simp [(hbe _).1, (hbe _).2, (hTq _).1, (hTq _).2, norm_smul,
      abs_of_nonneg (hω_nonneg _), hq₁ ⟨m.1 / 2, m.2⟩, hq₂ ⟨m.1 / 2, m.2⟩]
  refine le_antisymm (NNReal.coe_le_coe.mpr <|
    b.singularValue_le_of_pairwise_inner_eq_zero hTorth (c := ⟨ω (n / 2), hω_nonneg _⟩)
      (s := ((Finset.range n).subtype fun m ↦ ((m / 2 : ℕ) : ℕ∞) < N).image f)
      (Finset.card_image_le.trans (by
        rw [Finset.card_subtype]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)))
      fun a ha ↦ ?_) ?_
  · change ‖T (b a)‖ ≤ ω (n / 2)
    by_cases has : a ∈ Set.range e
    · obtain ⟨m, hm⟩ : ∃ m : J, f m = a := by
        obtain ⟨k | k, rfl⟩ := has
        · exact ⟨⟨2 * k.1, by simpa using k.2⟩, by simp [f, g, Nat.mul_mod_right]⟩
        · exact ⟨⟨2 * k.1 + 1, by simpa [show (2 * k.1 + 1) / 2 = k.1 by omega] using k.2⟩,
            by simp [f, g, show (2 * k.1 + 1) % 2 = 1 by omega,
              show (2 * k.1 + 1) / 2 = k.1 by omega]⟩
      rw [← hm, hf_norm]; exact hanti (Nat.div_le_div_right (not_lt.mp fun hlt ↦ ha
        (Finset.mem_image.mpr ⟨m, Finset.mem_subtype.mpr (Finset.mem_range.mpr hlt), hm⟩)))
    · rw [hTout a has, norm_zero]; exact hω_nonneg _
  · by_cases hω0 : 0 < ω (n / 2)
    · have hmN : ∀ m ∈ Finset.range (n + 1), ((m / 2 : ℕ) : ℕ∞) < N := fun m hm ↦ lt_of_le_of_lt
        (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
        ((hpos_iff (n / 2)).mp hω0)
      refine b.le_singularValue_of_pairwise_inner_eq_zero hTorth (s :=
        ((Finset.range (n + 1)).subtype fun m ↦ ((m / 2 : ℕ) : ℕ∞) < N).image f) (by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_subtype,
            Finset.filter_true_of_mem fun m hm ↦ hmN m hm, Finset.card_range]; omega) fun a ha ↦ ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha; rw [hf_norm]
      exact hanti (Nat.div_le_div_right (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_subtype.mp hm))))
    · rw [le_antisymm (not_lt.mp hω0) (hω_nonneg _)]; exact NNReal.coe_nonneg _

end OrderedDecomposition

/-! ### 3. Best Even-Rank Approximations in Operator and Hilbert–Schmidt Norms -/

section BestEvenRank
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma rank_rankOne_le_one (u v : H) :
    ((rankOne ℝ u v : H →L[ℝ] H) : H →ₗ[ℝ] H).rank ≤ 1 := by
  refine (Submodule.rank_mono ?_).trans (by simpa using rank_span_le ({u} : Set H))
  rintro _ ⟨_, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))

omit [CompleteSpace H] in
private lemma rank_sub_le (A B : H →L[ℝ] H) :
    ((A - B : H →L[ℝ] H) : H →ₗ[ℝ] H).rank ≤ A.rank + B.rank := by
  rw [toLinearMap_sub, sub_eq_add_neg]
  exact (LinearMap.rank_add_le _ _).trans_eq (by
    change _ + Module.rank ℝ (LinearMap.range (-(B : H →ₗ[ℝ] H))) = _; rw [LinearMap.range_neg])

omit [CompleteSpace H] in
private lemma rank_rankTwoDiff_le_two (u v : H) :
    ((rankOne ℝ u v - rankOne ℝ v u : H →L[ℝ] H) : H →ₗ[ℝ] H).rank ≤ 2 :=
  (rank_sub_le _ _).trans
    ((add_le_add (rank_rankOne_le_one u v) (rank_rankOne_le_one v u)).trans_eq one_add_one_eq_two)

omit [CompleteSpace H] in
private lemma hsEnergy_ne_top_of_rank_le {F : H →L[ℝ] H} {k : ℕ} (hk : F.rank ≤ k)
    {ι' : Type*} (b : HilbertBasis ι' ℝ H) : F.hilbertSchmidtEnergy b ≠ ⊤ :=
  (F.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mpr
    (summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ by
      rw [F.singularValue_eq_zero_of_rank_le (hk.trans (Nat.cast_le.mpr
        (not_lt.mp (Finset.mem_range.not.mp hn))))]; simp)

omit [CompleteSpace H] in
private lemma isLeast_hsEnergy_of_singularValue_shift {T T_r : H →L[ℝ] H}
    {r : ℕ} (hsv : ∀ n : ℕ, (T - T_r).singularValue n = T.singularValue (2 * r + n))
    {ι' : Type*} (b : HilbertBasis ι' ℝ H) {R : H →L[ℝ] H} (hR : R.rank ≤ (2 * r : ℕ)) :
    (T - T_r).hilbertSchmidtEnergy b ≤ (T - R).hilbertSchmidtEnergy b := by
  rw [← (T - T_r).tsum_singularValue_sq_eq_hilbertSchmidtEnergy b,
    ← (T - R).tsum_singularValue_sq_eq_hilbertSchmidtEnergy b]
  refine tsum_le_tsum fun n ↦ ?_
  have hadd := (T - R).singularValue_add_index_le R n (2 * r)
  rw [sub_add_cancel, singularValue_eq_zero_of_rank_le hR, add_zero, add_comm n (2 * r)] at hadd
  rw [hsv n]; gcongr

omit [CompleteSpace H] in
private lemma hsEnergy_tail_of_singularValue {T T_r : H →L[ℝ] H} {ω : ℕ → ℝ} {r : ℕ}
    (hsv : ∀ n : ℕ, ((T - T_r).singularValue n : ℝ) = ω (r + n / 2))
    {ι' : Type*} (b : HilbertBasis ι' ℝ H) :
    (T - T_r).hilbertSchmidtEnergy b = ∑' k : ℕ, 2 * ENNReal.ofReal (ω (r + k) ^ 2) := by
  rw [← (T - T_r).tsum_singularValue_sq_eq_hilbertSchmidtEnergy b, ← natEquivSum.tsum_eq,
    CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  have hterm (m : ℕ) : ((T - T_r).singularValue m : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (ω (r + m / 2) ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow NNReal.zero_le_coe, hsv m]
  simp only [natEquivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hterm,
    show ∀ k : ℕ, (2 * k) / 2 = k by omega, show ∀ k : ℕ, (2 * k + 1) / 2 = k by omega]
  rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]; simp_rw [← two_mul]

/-- **Best even-rank truncation from an antitone `2`-plane decomposition**. -/
theorem exists_evenRankTrunc_bestApprox_of_pairs {T : H →L[ℝ] H}
    (_hTc : IsCompactOperator T) {N : ℕ∞} {ω : ℕ → ℝ} (hω_nonneg : ∀ n, 0 ≤ ω n)
    (hanti : Antitone ω) (hpos_iff : ∀ n : ℕ, 0 < ω n ↔ (n : ℕ∞) < N)
    {q₁ q₂ : ℕ → H} (hzero : ∀ n : ℕ, N ≤ n → q₁ n = 0 ∧ q₂ n = 0)
    (horth : Orthonormal ℝ (Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ q₁ i.1)
      (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ q₂ i.1)))
    (hTq : ∀ n, T (q₁ n) = -(ω n) • q₂ n ∧ T (q₂ n) = (ω n) • q₁ n)
    (happly : ∀ x : H, HasSum (fun n ↦ ω n • (⟪q₂ n, x⟫_ℝ • q₁ n - ⟪q₁ n, x⟫_ℝ • q₂ n)) (T x))
    (r : ℕ) :
    let T_r := ∑ n ∈ Finset.range r, ω n • (rankOne ℝ (q₁ n) (q₂ n) - rankOne ℝ (q₂ n) (q₁ n))
    T_r.adjoint = -T_r ∧ T_r.rank ≤ (2 * r : ℕ) ∧ ‖T - T_r‖ = ω r ∧
      IsLeast ((fun R : H →L[ℝ] H ↦ ‖T - R‖) '' {R | R.rank ≤ (2 * r : ℕ)}) ‖T - T_r‖ ∧
      (∀ {ι' : Type*} (b : HilbertBasis ι' ℝ H),
        (T - T_r).hilbertSchmidtEnergy b = ∑' k : ℕ, 2 * ENNReal.ofReal (ω (r + k) ^ 2) ∧
        IsLeast ((fun R : H →L[ℝ] H ↦ (T - R).hilbertSchmidtEnergy b) ''
          {R | R.rank ≤ (2 * r : ℕ)}) ((T - T_r).hilbertSchmidtEnergy b)) ∧
      (Summable (fun n ↦ ω n ^ 2) →
        (T - T_r).hilbertSchmidtNorm ^ 2 = 2 * ∑' k : ℕ, ω (r + k) ^ 2 ∧
        IsLeast ((fun R : H →L[ℝ] H ↦ (T - R).hilbertSchmidtNorm) ''
          {R | R.rank ≤ (2 * r : ℕ)}) (T - T_r).hilbertSchmidtNorm) := by
  intro T_r
  have hTr_adj : T_r.adjoint = -T_r := by
    dsimp only [T_r]; rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, rankTwoDiff_adjoint, smul_neg]
  have hTr_rank : T_r.rank ≤ (2 * r : ℕ) := by
    have hrank : ∀ k : ℕ, ((∑ n ∈ Finset.range k, ω n • (rankOne ℝ (q₁ n) (q₂ n) -
        rankOne ℝ (q₂ n) (q₁ n)) : H →L[ℝ] H) : H →ₗ[ℝ] H).rank ≤ (2 * k : ℕ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, toLinearMap_add, mul_add, mul_one, Nat.cast_add]
        refine (LinearMap.rank_add_le _ _).trans (add_le_add ih ?_)
        rw [toLinearMap_smul]
        refine (Submodule.rank_mono fun _ hy ↦ ?_).trans (rank_rankTwoDiff_le_two (q₁ k) (q₂ k))
        rcases hy with ⟨x, rfl⟩; exact Submodule.smul_mem _ _ ⟨x, rfl⟩
    exact hrank r
  have hTr_tail (k : ℕ) : T_r (q₁ (r + k)) = 0 ∧ T_r (q₂ (r + k)) = 0 := by
    by_cases hm : ((r + k : ℕ) : ℕ∞) < N; swap
    · obtain ⟨h1, h2⟩ := hzero (r + k) (not_lt.mp hm); simp [h1, h2]
    have hor := orthonormal_iff_ite.mp horth
    have h0 (n : ℕ) (hn : n ∈ Finset.range r) :
        ⟪q₁ n, q₁ (r + k)⟫_ℝ = 0 ∧ ⟪q₂ n, q₁ (r + k)⟫_ℝ = 0 ∧
        ⟪q₁ n, q₂ (r + k)⟫_ℝ = 0 ∧ ⟪q₂ n, q₂ (r + k)⟫_ℝ = 0 := by
      have hnN : (n : ℕ∞) < N :=
        (Nat.cast_lt.mpr (by have := Finset.mem_range.mp hn; omega)).trans hm
      have hne : n ≠ r + k := by have := Finset.mem_range.mp hn; omega
      exact ⟨by simpa [Subtype.ext_iff, hne] using hor (.inl ⟨n, hnN⟩) (.inl ⟨r + k, hm⟩),
        by simpa using hor (.inr ⟨n, hnN⟩) (.inl ⟨r + k, hm⟩),
        by simpa using hor (.inl ⟨n, hnN⟩) (.inr ⟨r + k, hm⟩),
        by simpa [Subtype.ext_iff, hne] using hor (.inr ⟨n, hnN⟩) (.inr ⟨r + k, hm⟩)⟩
    dsimp only [T_r]; simp only [sum_apply, smul_apply, sub_apply, rankOne_apply]
    exact ⟨Finset.sum_eq_zero fun n hn ↦ by simp [(h0 n hn).1, (h0 n hn).2.1],
      Finset.sum_eq_zero fun n hn ↦ by simp [(h0 n hn).2.2.1, (h0 n hn).2.2.2]⟩
  have hNt_iff (k : ℕ) : 0 < ω (r + k) ↔ (k : ℕ∞) < N - r := by
    rw [hpos_iff (r + k)]; cases N with
    | top => simp
    | coe M => simp only [← ENat.natCast_sub, Nat.cast_lt]; omega
  let e_tail : {k : ℕ // (k : ℕ∞) < N - r} ↪ {n : ℕ // (n : ℕ∞) < N} :=
    ⟨fun k ↦ ⟨r + k.1, (hpos_iff (r + k.1)).mp ((hNt_iff k.1).mpr k.2)⟩,
     fun _ _ h ↦ Subtype.ext (by have := Subtype.ext_iff.mp h; dsimp at this; omega)⟩
  have horth_tail : Orthonormal ℝ (Sum.elim (fun k : {k : ℕ // (k : ℕ∞) < N - r} ↦ q₁ (r + k.1))
      (fun k : {k : ℕ // (k : ℕ∞) < N - r} ↦ q₂ (r + k.1))) := by
    convert horth.comp (Sum.map e_tail e_tail)
      (Sum.map_injective.mpr ⟨e_tail.injective, e_tail.injective⟩)
    ext (k | k) <;> rfl
  have hdiff_q (k : ℕ) : (T - T_r) (q₁ (r + k)) = -(ω (r + k)) • q₂ (r + k) ∧
      (T - T_r) (q₂ (r + k)) = (ω (r + k)) • q₁ (r + k) := by
    simp [(hTq (r + k)).1, (hTq (r + k)).2, (hTr_tail k).1, (hTr_tail k).2]
  have hdiff_apply (x : H) : HasSum (fun k ↦ ω (r + k) •
      (⟪q₂ (r + k), x⟫_ℝ • q₁ (r + k) - ⟪q₁ (r + k), x⟫_ℝ • q₂ (r + k))) ((T - T_r) x) := by
    have hhead : T_r x = ∑ n ∈ Finset.range r, ω n • (⟪q₂ n, x⟫_ℝ • q₁ n - ⟪q₁ n, x⟫_ℝ • q₂ n) := by
      dsimp only [T_r]; simp only [sum_apply, smul_apply, sub_apply, rankOne_apply]
    simpa [sub_apply, hhead, Nat.add_comm] using (hasSum_nat_add_iff' r).mpr (happly x)
  have hsv_T (n : ℕ) : (T.singularValue n : ℝ) = ω (n / 2) :=
    singularValue_eq_of_antitone_pairs hω_nonneg hanti hpos_iff horth hTq happly n
  have hsv_diff_real (n : ℕ) : ((T - T_r).singularValue n : ℝ) = ω (r + n / 2) :=
    singularValue_eq_of_antitone_pairs (fun k ↦ hω_nonneg (r + k))
      (fun _ _ hij ↦ hanti (Nat.add_le_add_left hij r)) hNt_iff horth_tail hdiff_q hdiff_apply n
  have hsv_diff (n : ℕ) : (T - T_r).singularValue n = T.singularValue (2 * r + n) := by
    rw [← NNReal.coe_inj, hsv_diff_real n, hsv_T (2 * r + n),
      show (2 * r + n) / 2 = r + n / 2 by omega]
  have hnorm_diff : ‖T - T_r‖ = ω r := by
    rw [← coe_nnNorm, ← singularValue_zero (T - T_r), hsv_diff 0, add_zero, hsv_T (2 * r)]; simp
  refine ⟨hTr_adj, hTr_rank, hnorm_diff, ⟨⟨T_r, hTr_rank, rfl⟩, fun _ ⟨R, hR, hr⟩ ↦ by
      rw [← hr]; dsimp only; rw [← coe_nnNorm, ← coe_nnNorm, NNReal.coe_le_coe,
        ← singularValue_zero (T - T_r), hsv_diff 0, add_zero]
      exact T.singularValue_le_nnnorm_sub hR⟩,
    fun b ↦ ⟨hsEnergy_tail_of_singularValue hsv_diff_real b, ⟨T_r, hTr_rank, rfl⟩,
      fun _ ⟨R, hR, hr⟩ ↦ hr ▸ isLeast_hsEnergy_of_singularValue_shift hsv_diff b hR⟩,
    fun hsum ↦ ?_⟩
  have hsum_tail : Summable fun k : ℕ ↦ ω (r + k) ^ 2 := hsum.comp_injective (add_right_injective r)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hsq : (T - T_r).hilbertSchmidtNorm ^ 2 = 2 * ∑' k : ℕ, ω (r + k) ^ 2 := by
    rw [(T - T_r).sq_hilbertSchmidtNorm b, hsEnergy_tail_of_singularValue hsv_diff_real b,
      ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_tail,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hsq, ⟨T_r, hTr_rank, rfl⟩, fun _ ⟨R, hR, hr⟩ ↦ ?_⟩
  rw [← hr]; dsimp only; have hle := isLeast_hsEnergy_of_singularValue_shift hsv_diff b hR
  by_cases hR_top : (T - R).hilbertSchmidtEnergy b = ⊤
  · exfalso
    have h1 : (T - T_r).hilbertSchmidtEnergy b ≠ ⊤ := by
      rw [hsEnergy_tail_of_singularValue hsv_diff_real b, ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (by simp) ((tsum_ofReal_sq_ne_top_iff _).mpr hsum_tail)
    have h2 : (T_r - R).hilbertSchmidtEnergy b ≠ ⊤ :=
      hsEnergy_ne_top_of_rank_le (k := 2 * r + 2 * r)
        ((rank_sub_le T_r R).trans (by rw [Nat.cast_add]; exact add_le_add hTr_rank hR)) b
    have hadd := (T - T_r).rpow_hilbertSchmidtEnergy_add_le (T_r - R) b
    rw [show (T - T_r) + (T_r - R) = T - R by abel, hR_top,
      ENNReal.top_rpow_of_pos (by positivity)] at hadd
    exact absurd (lt_of_le_of_lt hadd (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) h1,
       ENNReal.rpow_lt_top_of_nonneg (by positivity) h2⟩)) (lt_irrefl ⊤)
  · rw [← pow_le_pow_iff_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
        two_ne_zero, (T - T_r).sq_hilbertSchmidtNorm b, (T - R).sq_hilbertSchmidtNorm b]
    exact ENNReal.toReal_mono hR_top hle

/-- **Global best even-rank approximation for compact skew-adjoint operators**. -/
theorem exists_evenRankTrunc_bestApprox_of_adjoint_eq_neg {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hT : T.adjoint = -T) (r : ℕ) :
    ∃ T_r : H →L[ℝ] H,
      T_r.adjoint = -T_r ∧ T_r.rank ≤ (2 * r : ℕ) ∧
      IsLeast ((fun R : H →L[ℝ] H ↦ ‖T - R‖) '' {R | R.rank ≤ (2 * r : ℕ)}) ‖T - T_r‖ ∧
      (∀ {ι' : Type*} (b : HilbertBasis ι' ℝ H),
        IsLeast ((fun R : H →L[ℝ] H ↦ (T - R).hilbertSchmidtEnergy b) ''
          {R | R.rank ≤ (2 * r : ℕ)}) ((T - T_r).hilbertSchmidtEnergy b)) ∧
      ((∃ (ι' : Type v) (b : HilbertBasis ι' ℝ H), T.hilbertSchmidtEnergy b < ⊤) →
        IsLeast ((fun R : H →L[ℝ] H ↦ (T - R).hilbertSchmidtNorm) ''
          {R | R.rank ≤ (2 * r : ℕ)}) (T - T_r).hilbertSchmidtNorm) := by
  obtain ⟨N, ω, q₁, q₂, hω_nonneg, hanti, _, hpos_iff, hzero, horth, hTq, _, happly, _, _⟩ :=
    exists_antitone_pairs_of_adjoint_eq_neg hTc hT
  obtain ⟨hTr_adj, hTr_rank, _, hleast_op, hhs_energy, hhs_norm⟩ :=
    exists_evenRankTrunc_bestApprox_of_pairs hTc hω_nonneg hanti hpos_iff hzero horth hTq happly r
  refine ⟨_, hTr_adj, hTr_rank, hleast_op, fun b ↦ (hhs_energy b).2, fun ⟨ι', b, hb⟩ ↦ ?_⟩
  have h0 := (exists_evenRankTrunc_bestApprox_of_pairs hTc hω_nonneg hanti hpos_iff hzero horth
    hTq happly 0).2.2.2.2.1 b
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] at h0
  rw [h0.1, lt_top_iff_ne_top, ENNReal.tsum_mul_left] at hb
  exact (hhs_norm ((tsum_ofReal_sq_ne_top_iff ω).mp fun ht ↦ hb (by simp [ht]))).2

end BestEvenRank

/-! ### 4. Base Cases, Witnesses, and Odd-Rank Obstructions -/

section Witnesses

/-- Counterclockwise quarter-turn rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarQuarterTurn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Definitional coordinate expansion of `ContinuousLinearMap.planarQuarterTurn`. -/
theorem planarQuarterTurn_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurn x = !₂[-x 1, x 0] := by rfl

/-- The `0`-th coordinate of `planarQuarterTurn x` is `-x 1`. -/
@[simp, grind =] theorem planarQuarterTurn_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurn x 0 = -x 1 := by rfl

/-- The `1`-st coordinate of `planarQuarterTurn x` is `x 0`. -/
@[simp, grind =] theorem planarQuarterTurn_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurn x 1 = x 0 := by rfl

/-- `ContinuousLinearMap.planarQuarterTurn` is skew-adjoint. -/
theorem planarQuarterTurn_adjoint : planarQuarterTurn.adjoint = -planarQuarterTurn := by
  rw [adjoint_eq_neg_iff_inner]
  intro x y; rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarQuarterTurn_apply_zero,
    planarQuarterTurn_apply_one]; ring

/-- `ContinuousLinearMap.planarQuarterTurn` is compact. -/
theorem isCompactOperator_planarQuarterTurn : IsCompactOperator planarQuarterTurn :=
  isCompactOperator_of_locallyCompactSpace_dom planarQuarterTurn

/-- Exact singular values of `ContinuousLinearMap.planarQuarterTurn`: `(1, 1, 0, 0, ...)`. -/
theorem planarQuarterTurn_singularValue :
    planarQuarterTurn.singularValue 0 = 1 ∧ planarQuarterTurn.singularValue 1 = 1 ∧
      ∀ n : ℕ, 2 ≤ n → planarQuarterTurn.singularValue n = 0 := by
  let ob := EuclideanSpace.basisFun (Fin 2) ℝ
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := ob.toHilbertBasis
  have hbe (i : Fin 2) : b i = EuclideanSpace.single i 1 := by
    rw [show b i = ob i from congrFun ob.coe_toHilbertBasis i, EuclideanSpace.basisFun_apply]
  have hQb0 : planarQuarterTurn (b 0) = b 1 := by ext k; fin_cases k <;> simp [hbe]
  have hQb1 : planarQuarterTurn (b 1) = -b 0 := by ext k; fin_cases k <;> simp [hbe]
  have horth : Pairwise fun i j ↦ ⟪planarQuarterTurn (b i), planarQuarterTurn (b j)⟫_ℝ = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp
    · exact absurd rfl hij
    · rw [hQb0, hQb1, inner_neg_right, orthonormal_iff_ite.mp b.orthonormal 1 0]; simp
    · rw [hQb0, hQb1, inner_neg_left, orthonormal_iff_ite.mp b.orthonormal 0 1]; simp
    · exact absurd rfl hij
  have hnorm (i : Fin 2) : ‖planarQuarterTurn (b i)‖ = 1 := by
    fin_cases i <;> simp [hQb0, hQb1, b.orthonormal.norm_eq_one]
  have h0 : planarQuarterTurn.singularValue 0 = 1 := le_antisymm
    (b.singularValue_le_of_pairwise_inner_eq_zero horth (s := ∅) (by simp) fun i _ ↦ by
      simp [hnorm i])
    (b.le_singularValue_of_pairwise_inner_eq_zero horth (s := Finset.univ) (by simp) fun i _ ↦ by
      simp [hnorm i])
  refine ⟨h0, le_antisymm ((antitone_singularValue _ zero_le_one).trans_eq h0)
    (b.le_singularValue_of_pairwise_inner_eq_zero horth (s := Finset.univ) (by simp) fun i _ ↦ by
      simp [hnorm i]), fun n hn ↦ planarQuarterTurn.singularValue_eq_zero_of_rank_domain_le (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn)⟩

/-- The squared Hilbert–Schmidt norm of `ContinuousLinearMap.planarQuarterTurn` is `2`. -/
theorem sq_hilbertSchmidtNorm_planarQuarterTurn :
    planarQuarterTurn.hilbertSchmidtNorm ^ 2 = 2 := by
  rw [planarQuarterTurn.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq,
    tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun n hn ↦ by
      simp [planarQuarterTurn_singularValue.2.2 n (by simp at hn; omega)]]
  simp [planarQuarterTurn_singularValue.1, planarQuarterTurn_singularValue.2.1]; norm_num

/-- Any skew-adjoint operator with finite-dimensional range has even rank. -/
theorem even_finrank_range_of_adjoint_eq_neg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : T.adjoint = -T)
    (hfd : FiniteDimensional ℝ (LinearMap.range (T : H →ₗ[ℝ] H))) :
    Even (Module.finrank ℝ (LinearMap.range (T : H →ₗ[ℝ] H))) := by
  have hTc : IsCompactOperator T :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfd)
  obtain ⟨ι, q₁, q₂, ω, _, horth, hω_pos, _, hTq, _, happly, _, hfin_iff⟩ :=
    hTc.exists_orthonormal_pairs_of_adjoint_eq_neg hT
  have : Finite ι := hfin_iff.mp hfd; have := Fintype.ofFinite ι
  have hrng : LinearMap.range (T : H →ₗ[ℝ] H) = Submodule.span ℝ (Set.range (Sum.elim q₁ q₂)) := by
    refine le_antisymm (fun _ hy ↦ ?_)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ?_))
    · rcases hy with ⟨x, rfl⟩; change T x ∈ _; rw [(happly x).unique (hasSum_fintype _)]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
    · rcases x with i | i
      · exact ⟨(ω i)⁻¹ • q₂ i, by simp [(hTq i).2, (hω_pos i).ne']⟩
      · exact ⟨-(ω i)⁻¹ • q₁ i, by simp [(hTq i).1, (hω_pos i).ne']⟩
  rw [hrng, finrank_span_eq_card horth.linearIndependent, Fintype.card_sum]
  exact ⟨Fintype.card ι, by ring⟩

/-- **Sharpness witness**: `rankOne ℝ !₂[1, 0] !₂[1, 0]` has rank `1` and fails skew-adjointness. -/
theorem exists_odd_rank_not_adjoint_eq_neg :
    ∃ R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      R.rank = 1 ∧ R.adjoint ≠ -R := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let R := rankOne ℝ e₀ e₀
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hne : e₀ ∈ LinearMap.range (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨e₀, by change R e₀ = e₀; rw [rankOne_apply, he₀, one_smul]⟩
  have : Nontrivial (LinearMap.range (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))) := ⟨⟨⟨e₀, hne⟩, 0, fun h ↦ by
    have := congr_fun (congrArg (WithLp.ofLp ∘ Subtype.val) h) 0; simp [e₀] at this⟩⟩
  refine ⟨R, le_antisymm (rank_rankOne_le_one e₀ e₀) (Cardinal.one_le_iff_pos.mpr rank_pos),
    fun h ↦ ?_⟩
  have h0 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    ⟪A e₀, e₀⟫_ℝ) h
  simp only [R, adjoint_rankOne, neg_apply, inner_neg_left, rankOne_apply, he₀, one_smul] at h0
  norm_num at h0

private def swapPair (m : ℕ) : ℕ := if m % 2 = 0 then m + 1 else m - 1

private lemma swapPair_invol (m : ℕ) : swapPair (swapPair m) = m := by
  dsimp [swapPair]; split_ifs <;> omega

private def swapPairEquiv : Equiv.Perm ℕ := ⟨swapPair, swapPair, swapPair_invol, swapPair_invol⟩

/-- **Infinite-dimensional Hilbert–Schmidt skew-adjoint witness** on `ℓ²(ℕ, ℝ)`. -/
theorem exists_infinite_rank_hilbertSchmidt_skew :
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      T.adjoint = -T ∧ IsCompactOperator T ∧ T.hilbertSchmidtEnergy b < ⊤ ∧
      ¬ FiniteDimensional ℝ (LinearMap.range (T : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ∀ n : ℕ, (T.singularValue n : ℝ) = ((n / 2 : ℕ) + 1 : ℝ)⁻¹ := by
  let l2 := lp (fun _ : ℕ ↦ ℝ) 2
  let w : ℕ → ℝ := fun m ↦
    if m % 2 = 0 then -(((m / 2 : ℕ) + 1 : ℝ)⁻¹) else (((m / 2 : ℕ) + 1 : ℝ)⁻¹)
  have hw_sq (m : ℕ) : w m ^ 2 ≤ 1 := by
    rw [show w m ^ 2 = (((m / 2 : ℕ) + 1 : ℝ)⁻¹) ^ 2 by dsimp [w]; split_ifs <;> ring]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m / 2 + 1)))
  have hw_symm (m : ℕ) : w (swapPair m) = -w m := by
    dsimp [w, swapPair]; split_ifs with h1 h2 h2 <;> try omega
    · simp [show (m + 1) / 2 = m / 2 by omega]
    · simp [show (m - 1) / 2 = m / 2 by omega]
  have hmem (x : l2) : (fun m ↦ w m * x (swapPair m)) ∈ l2 := by
    change Memℓp (fun m ↦ w m * x (swapPair m)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine (swapPairEquiv.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp x.2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    simp only [Equiv.coe_fn_mk, swapPairEquiv, Function.comp_apply, Real.norm_eq_abs, abs_mul,
      ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa [sq_abs] using hw_sq m)
  let L : l2 →ₗ[ℝ] l2 :=
    { toFun := fun x ↦ ⟨fun m ↦ w m * x (swapPair m), hmem x⟩
      map_add' := fun x y ↦ by ext m; change w m * (x _ + y _) = w m * x _ + w m * y _; ring
      map_smul' := fun c x ↦ by ext m; change w m * (c * x _) = c * (w m * x _); ring }
  let T : l2 →L[ℝ] l2 := L.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine hasSum_le (fun m ↦ ?_) (lp.summable_inner (L x) (L x)).hasSum <| by
      rw [← swapPairEquiv.tsum_eq (fun m ↦ ⟪x m, x m⟫_ℝ)]
      exact (swapPairEquiv.summable_iff.mpr (lp.summable_inner x x)).hasSum
    simp only [RCLike.inner_apply, conj_trivial, Equiv.coe_fn_mk, swapPairEquiv]
    have h1 : w m * w m ≤ 1 := by simpa [sq] using hw_sq m
    change (w m * x _) * (w m * x _) ≤ x _ * x _; nlinarith [sq_nonneg (x (swapPair m))]
  have hT_coe (x : l2) (m : ℕ) : (T x) m = w m * x (swapPair m) := rfl
  have hT_adj : T.adjoint = -T := by
    rw [adjoint_eq_neg_iff_inner]; intro x y; dsimp only [l2] at x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; simp_rw [RCLike.inner_apply, conj_trivial, hT_coe]
    rw [← swapPairEquiv.tsum_eq (fun m ↦ y m * (w m * x (swapPair m))), ← tsum_neg]
    exact tsum_congr fun m ↦ by
      simp only [Equiv.coe_fn_mk, swapPairEquiv, swapPair_invol, hw_symm m]; ring
  let b : HilbertBasis ℕ ℝ l2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ l2)
  have hb_eq (m k : ℕ) : (b m) k = if k = m then 1 else 0 := by
    rw [show b m = lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) from b.repr_self m,
      lp.coeFn_single, Pi.single_apply]
  have hT_b (m : ℕ) : T (b m) = w (swapPair m) • b (swapPair m) := by
    ext k; rw [hT_coe, show ∀ c : ℝ, ∀ v : l2, (c • v) k = c * v k from fun _ _ ↦ rfl,
      hb_eq, hb_eq]
    by_cases hk : k = swapPair m
    · subst hk; simp [swapPair_invol]
    · simp [hk, show swapPair k ≠ m from fun h ↦ hk (by rw [← h, swapPair_invol])]
  have hT_orth : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_ℝ = 0 := by
    intro i j hij; rw [hT_b i, hT_b j, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal (swapPair i) (swapPair j)]
    simp [show swapPair i ≠ swapPair j from swapPairEquiv.injective.ne hij]
  have hT_norm_b (m : ℕ) : ‖T (b m)‖ = ((m / 2 : ℕ) + 1 : ℝ)⁻¹ := by
    rw [hT_b m, norm_smul, b.orthonormal.norm_eq_one _, mul_one, Real.norm_eq_abs,
      hw_symm m, abs_neg]
    dsimp only [w]; split_ifs <;> simp [abs_neg, abs_of_pos (by positivity :
      (0 : ℝ) < ((m / 2 : ℕ) + 1 : ℝ)⁻¹)]
  have hanti : Antitone fun m : ℕ ↦ ((m / 2 : ℕ) + 1 : ℝ)⁻¹ :=
    fun _ _ hab ↦ inv_anti₀ (by positivity) (by norm_cast; omega)
  have hsv (n : ℕ) : (T.singularValue n : ℝ) = ((n / 2 : ℕ) + 1 : ℝ)⁻¹ := le_antisymm
    (NNReal.coe_le_coe.mpr <| b.singularValue_le_of_pairwise_inner_eq_zero hT_orth
      (c := ⟨((n / 2 : ℕ) + 1 : ℝ)⁻¹, by positivity⟩) (s := Finset.range n)
      (Finset.card_range n).le fun m hm ↦ by
        change ‖T (b m)‖ ≤ _; rw [hT_norm_b]; exact hanti (not_lt.mp (Finset.mem_range.not.mp hm)))
    (b.le_singularValue_of_pairwise_inner_eq_zero hT_orth (s := Finset.range (n + 1))
      (by rw [Finset.card_range]; omega) fun m hm ↦ by
        rw [hT_norm_b]; exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  have hT_comp : IsCompactOperator T := isCompactOperator_of_tendsto_singularValue <| by
    rw [← NNReal.tendsto_coe]; simp_rw [hsv]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun C ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt C
    exact ⟨2 * k, fun n hn ↦ hk.le.trans (by exact_mod_cast (by omega : k ≤ n / 2 + 1))⟩
  have hHS_lt : T.hilbertSchmidtEnergy b < ⊤ := by
    rw [← T.tsum_singularValue_sq_eq_hilbertSchmidtEnergy b, lt_top_iff_ne_top]
    simp_rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow NNReal.zero_le_coe, hsv]
    refine (tsum_ofReal_sq_ne_top_iff _).mpr (summable_comp_div_two
      (f := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) ?_)
    simpa [Function.comp_def, inv_pow] using
      (by simp [Real.summable_nat_pow_inv] : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹).comp_injective
        Nat.succ_injective
  have hnot_fd : ¬ FiniteDimensional ℝ (LinearMap.range (T : l2 →ₗ[ℝ] l2)) := fun _ ↦ by
    have h0 := T.singularValue_eq_zero_of_rank_le (n := Module.finrank ℝ (LinearMap.range
      (T : l2 →ₗ[ℝ] l2))) (Module.finrank_eq_rank (R := ℝ) (M := LinearMap.range
      (T : l2 →ₗ[ℝ] l2))).ge
    have hpos := hsv (Module.finrank ℝ (LinearMap.range (T : l2 →ₗ[ℝ] l2)))
    rw [h0] at hpos; exact absurd hpos.symm (ne_of_gt (by positivity))
  exact ⟨T, b, hT_adj, hT_comp, hHS_lt, hnot_fd, hsv⟩

end Witnesses
end ContinuousLinearMap
