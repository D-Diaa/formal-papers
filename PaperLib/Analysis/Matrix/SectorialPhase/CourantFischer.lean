/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SectorialPhase.Decomp
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Sectorial Phase Courant–Fischer Variational Formulas and Compression Interlacing

Subspace and unit-sphere variational characterizations, rectangular polar factorization, and
Cauchy-type compression interlacing inequalities for the ordered congruence phases of sectorial
complex matrices:

1. **Courant–Fischer maximin/minimax and sphere/quadratic-form extrema**:
   `Matrix.sectorialPhaseIn_eq_sSup_sInf`, `Matrix.sectorialPhaseIn_eq_sInf_sSup`,
   `Matrix.sectorialPhase_eq_sSup_sInf`, `Matrix.sectorialPhase_eq_sInf_sSup`, unit-sphere
   attainment `Matrix.exists_norm_eq_one_halfPlaneAngle_eq_sectorialPhase`, and extremal phase
   representations `Matrix.maxPhase_eq_sSup_sphere`, `Matrix.minPhase_eq_sInf_sphere`,
   `Matrix.maxPhase_eq_sSup_dotProduct`, and `Matrix.minPhase_eq_sInf_dotProduct`.
2. **Full-column-rank Gram positivity and rectangular polar factorization**:
   `Matrix.posDef_conjTranspose_mul_self_of_rank_eq`,
   `Matrix.exists_isometry_mul_sqrt_conjTranspose_mul_self` ($C = U \sqrt{C^H C}$ with
   $U^H U = I$ and $\sqrt{C^H C}$ positive definite),
   `Matrix.exists_isometry_mul_isUnit_of_rank_eq`, and full-column-rank sectoriality preservation
   `Matrix.IsSectorial.conjTranspose_mul_mul_of_rank_eq`.
3. **Cauchy-type isometric and congruence compression phase interlacing**:
   `Matrix.sectorialPhaseIn_compression_interlacing` and
   `Matrix.sectorialPhaseIn_congruence_interlacing` on any open half-plane, together with
   canonical-branch alignment (`Matrix.sectorialPhase_isometry_eq_sectorialPhaseIn`,
   `Matrix.sectorialPhase_congruence_eq_sectorialPhaseIn`) and canonical phase interlacing
   (`Matrix.sectorialPhase_compression_interlacing`,
   `Matrix.sectorialPhase_compression_interlacing_of_phaseCenter_mem_Icc`,
   `Matrix.sectorialPhase_congruence_interlacing`,
   `Matrix.sectorialPhase_congruence_interlacing_of_phaseCenter_mem_Icc`).

## Main declarations

- `Matrix.sectorialPhaseIn_eq_sSup_sInf`, `Matrix.sectorialPhaseIn_eq_sInf_sSup`,
  `Matrix.sectorialPhase_eq_sSup_sInf`, `Matrix.sectorialPhase_eq_sInf_sSup`,
  `Matrix.exists_norm_eq_one_halfPlaneAngle_eq_sectorialPhase`,
  `Matrix.maxPhase_eq_sSup_sphere`, `Matrix.minPhase_eq_sInf_sphere`,
  `Matrix.maxPhase_eq_sSup_dotProduct`, `Matrix.minPhase_eq_sInf_dotProduct`.
- `Matrix.posDef_conjTranspose_mul_self_of_rank_eq`,
  `Matrix.exists_isometry_mul_sqrt_conjTranspose_mul_self`,
  `Matrix.exists_isometry_mul_isUnit_of_rank_eq`,
  `Matrix.IsSectorial.conjTranspose_mul_mul_of_rank_eq`.
- `Matrix.sectorialPhaseIn_compression_interlacing`,
  `Matrix.sectorialPhase_isometry_eq_sectorialPhaseIn`,
  `Matrix.sectorialPhase_compression_interlacing`,
  `Matrix.sectorialPhase_compression_interlacing_of_phaseCenter_mem_Icc`,
  `Matrix.sectorialPhaseIn_congruence_interlacing`,
  `Matrix.sectorialPhase_congruence_eq_sectorialPhaseIn`,
  `Matrix.sectorialPhase_congruence_interlacing`,
  `Matrix.sectorialPhase_congruence_interlacing_of_phaseCenter_mem_Icc`.
-/

public section

noncomputable section

open Complex Matrix Set
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Subspace and Sphere Courant–Fischer Variational Characterizations -/

section CourantFischer

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma halfPlaneAngle_dotProduct_decomp {c : ℝ} {A Q : Matrix n n ℂ}
    {φ : Fin (Fintype.card n) → ℝ} (hQ : IsUnit Q)
    (hφ_mem : ∀ k, φ k ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hA : A = Qᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * φ (Fintype.equivFin n a))) * Q)
    {v : n → ℂ} (hv : v ≠ 0) {α β : ℝ}
    (hα : α ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hβ : β ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hsupp : ∀ a : n, (Q *ᵥ v) a ≠ 0 →
      α ≤ φ (Fintype.equivFin n a) ∧ φ (Fintype.equivFin n a) ≤ β) :
    α ≤ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ≤ β := by
  have hQv : Q *ᵥ v ≠ 0 := fun h ↦
    hv (sectorial_mulVec_injective_of_isUnit hQ (by simpa using h))
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hQv
  rw [sectorial_dotProduct_conjTranspose_diagonal_mul hA v]
  exact (halfPlaneAngle_weighted_sum_bounds Finset.univ
    (fun a ↦ Complex.normSq ((Q *ᵥ v) a)) (fun a ↦ φ (Fintype.equivFin n a)) c α β
    (fun a _ ↦ Complex.normSq_nonneg _) ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
    (fun a _ ↦ hφ_mem (Fintype.equivFin n a)) hα hβ
    (fun a _ ha ↦ hsupp a (fun h0 ↦ ha (by simp [h0])))).2

private lemma halfPlaneAngle_dotProduct_global_bounds {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) [Nonempty n] (v : n → ℂ) (hv : v ≠ 0) :
    sectorialPhaseIn c A ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ∧
    halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ≤ sectorialPhaseIn c A ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨Q, hQ, hA⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc
  have hφ_mem := sectorialPhaseIn_mem_Ioo hc
  exact halfPlaneAngle_dotProduct_decomp hQ hφ_mem hA hv
    (hφ_mem ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hφ_mem ⟨0, Fintype.card_pos⟩) fun a _ ↦
      ⟨sectorialPhaseIn_antitone c A (by
        rw [Fin.le_def]
        change (Fintype.equivFin n a).1 ≤ Fintype.card n - 1
        exact Nat.le_sub_one_of_lt (Fintype.equivFin n a).2),
        sectorialPhaseIn_antitone c A (Fin.zero_le _)⟩

private lemma exists_dual_basis_of_isUnit {Q : Matrix n n ℂ} (hQ : IsUnit Q) :
    ∃ q : Fin (Fintype.card n) → (n → ℂ), LinearIndependent ℂ q ∧
      ∀ k : Fin (Fintype.card n), Q *ᵥ q k = Pi.single ((Fintype.equivFin n).symm k) 1 := by
  let e := Fintype.equivFin n
  let q : Fin (Fintype.card n) → (n → ℂ) := fun k ↦ Q⁻¹ *ᵥ Pi.single (e.symm k) 1
  have hQq : ∀ k, Q *ᵥ q k = Pi.single (e.symm k) 1 := fun k ↦ by
    rw [mulVec_mulVec, mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ), one_mulVec]
  refine ⟨q, Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_, hQq⟩
  have h0 : Q *ᵥ (∑ j, g j • q j) = 0 := by rw [hg, mulVec_zero]
  simp_rw [mulVec_sum, mulVec_smul, hQq] at h0
  simpa [Finset.sum_apply, Pi.single_apply, e.symm.injective.eq_iff] using
    congrFun h0 (e.symm k)

private lemma mulVec_eq_zero_of_mem_span_finset {Q : Matrix n n ℂ}
    {q : Fin (Fintype.card n) → (n → ℂ)}
    (hQq : ∀ k : Fin (Fintype.card n), Q *ᵥ q k = Pi.single ((Fintype.equivFin n).symm k) 1)
    {s : Finset (Fin (Fintype.card n))} {v : n → ℂ}
    (hv : v ∈ Submodule.span ℂ (Set.range (q ∘ Subtype.val : s → _)))
    {a : n} (ha : Fintype.equivFin n a ∉ s) : (Q *ᵥ v) a = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simp [mulVec_add, hx, hy])
    (fun r x _ hx ↦ by simp [mulVec_smul, hx]) hv
  rintro _ ⟨k, rfl⟩
  dsimp only [Function.comp_apply]
  rw [hQq, Pi.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (by rw [h, Equiv.apply_symm_apply]; exact k.2) ha

private lemma courant_fischer_dual_spans {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (i : Fin (Fintype.card n)) :
    ∃ M₀ W : Submodule ℂ (n → ℂ),
      Module.finrank ℂ M₀ = i.1 + 1 ∧ Module.finrank ℂ W = Fintype.card n - i.1 ∧
      (∃ v ∈ M₀, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = sectorialPhaseIn c A i) ∧
      (∃ v ∈ W, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = sectorialPhaseIn c A i) ∧
      (∀ v ∈ M₀, v ≠ 0 → sectorialPhaseIn c A i ≤ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v)) ∧
      (∀ v ∈ W, v ≠ 0 → halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ≤ sectorialPhaseIn c A i) := by
  have : Nonempty n := ⟨(Fintype.equivFin n).symm i⟩
  obtain ⟨Q, hQ, hA⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc
  obtain ⟨q, hq_li, hQq⟩ := exists_dual_basis_of_isUnit hQ
  set φ := sectorialPhaseIn c A
  have hφ_mem := sectorialPhaseIn_mem_Ioo hc
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let M₀ : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range (q ∘ Subtype.val : Finset.Iic i → _))
  let W : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range (q ∘ Subtype.val : Finset.Ici i → _))
  have hqi_val : halfPlaneAngle c (star (q i) ⬝ᵥ A *ᵥ q i) = φ i := by
    have h := halfPlaneAngle_dotProduct_decomp hQ hφ_mem hA (hq_li.ne_zero i)
      (hφ_mem i) (hφ_mem i) fun a ha ↦ by
        rw [hQq i, Pi.single_apply] at ha
        have heq : (Fintype.equivFin n).symm i = a := by
          by_contra hne; exact ha (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        rw [← heq, Equiv.apply_symm_apply]; exact ⟨le_rfl, le_rfl⟩
    exact le_antisymm h.2 h.1
  refine ⟨M₀, W, ?_, ?_,
    ⟨q i, Submodule.subset_span ⟨⟨i, Finset.mem_Iic.mpr le_rfl⟩, rfl⟩,
      hq_li.ne_zero i, hqi_val⟩,
    ⟨q i, Submodule.subset_span ⟨⟨i, Finset.mem_Ici.mpr le_rfl⟩, rfl⟩,
      hq_li.ne_zero i, hqi_val⟩,
    fun v hvM hv0 ↦ ?_, fun v hvW hv0 ↦ ?_⟩
  · dsimp only [M₀]
    rw [finrank_span_eq_card (hq_li.comp Subtype.val Subtype.val_injective),
      Fintype.card_coe, Fin.card_Iic]
  · dsimp only [W]
    rw [finrank_span_eq_card (hq_li.comp Subtype.val Subtype.val_injective),
      Fintype.card_coe, Fin.card_Ici]
  · exact (halfPlaneAngle_dotProduct_decomp hQ hφ_mem hA hv0 (hφ_mem i) (hφ_mem i₀) fun a ha ↦
      ⟨sectorialPhaseIn_antitone c A (Finset.mem_Iic.mp (by
        by_contra hnot; exact ha (mulVec_eq_zero_of_mem_span_finset hQq hvM hnot))),
        sectorialPhaseIn_antitone c A (Fin.zero_le _)⟩).1
  · exact (halfPlaneAngle_dotProduct_decomp hQ hφ_mem hA hv0 (hφ_mem i₁) (hφ_mem i) fun a ha ↦
      ⟨sectorialPhaseIn_antitone c A (by
        rw [Fin.le_def]
        change (Fintype.equivFin n a).1 ≤ Fintype.card n - 1
        exact Nat.le_sub_one_of_lt (Fintype.equivFin n a).2),
        sectorialPhaseIn_antitone c A (Finset.mem_Ici.mp (by
          by_contra hnot; exact ha (mulVec_eq_zero_of_mem_span_finset hQq hvW hnot)))⟩).2

private lemma bddAbove_subspace_sInf {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) [Nonempty n] (P : Submodule ℂ (n → ℂ) → Prop)
    (hP_ne : ∀ M, P M → M ≠ ⊥) :
    BddAbove {r : ℝ | ∃ M : Submodule ℂ (n → ℂ), P M ∧
      sInf {θ : ℝ | ∃ v ∈ M, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} := by
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨sectorialPhaseIn c A i₀, fun r ⟨M, hPM, hEq⟩ ↦ ?_⟩
  subst hEq
  obtain ⟨v, hvM, hv0⟩ := (Submodule.ne_bot_iff M).mp (hP_ne M hPM)
  have hmem : halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ∈
      {θ : ℝ | ∃ w ∈ M, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} := ⟨v, hvM, hv0, rfl⟩
  have hbdd : BddBelow {θ : ℝ | ∃ w ∈ M, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} :=
    ⟨sectorialPhaseIn c A i₁, fun _ ⟨w, _, hw0, h⟩ ↦
      h ▸ (halfPlaneAngle_dotProduct_global_bounds hc w hw0).1⟩
  exact (csInf_le hbdd hmem).trans (halfPlaneAngle_dotProduct_global_bounds hc v hv0).2

private lemma bddBelow_subspace_sSup {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) [Nonempty n] (P : Submodule ℂ (n → ℂ) → Prop)
    (hP_ne : ∀ N, P N → N ≠ ⊥) :
    BddBelow {r : ℝ | ∃ N : Submodule ℂ (n → ℂ), P N ∧
      sSup {θ : ℝ | ∃ v ∈ N, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} := by
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨sectorialPhaseIn c A i₁, fun r ⟨N, hPN, hEq⟩ ↦ ?_⟩
  subst hEq
  obtain ⟨v, hvN, hv0⟩ := (Submodule.ne_bot_iff N).mp (hP_ne N hPN)
  have hmem : halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ∈
      {θ : ℝ | ∃ w ∈ N, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} := ⟨v, hvN, hv0, rfl⟩
  have hbdd : BddAbove {θ : ℝ | ∃ w ∈ N, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} :=
    ⟨sectorialPhaseIn c A i₀, fun _ ⟨w, _, hw0, h⟩ ↦
      h ▸ (halfPlaneAngle_dotProduct_global_bounds hc w hw0).2⟩
  exact (halfPlaneAngle_dotProduct_global_bounds hc v hv0).1.trans (le_csSup hbdd hmem)

/-- **Complex subspace Courant–Fischer maximin identity** for `Matrix.sectorialPhaseIn`. -/
theorem sectorialPhaseIn_eq_sSup_sInf {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A)
    (i : Fin (Fintype.card n)) :
    sectorialPhaseIn c A i =
      sSup {r : ℝ | ∃ M : Submodule ℂ (n → ℂ), Module.finrank ℂ M = i.1 + 1 ∧
        sInf {θ : ℝ | ∃ v ∈ M, v ≠ 0 ∧
          halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} := by
  have : Nonempty n := ⟨(Fintype.equivFin n).symm i⟩
  obtain ⟨M₀, W, hM₀_dim, hW_dim, ⟨v₀, hv₀M, hv₀0, hv₀_val⟩, _, hM₀_low, hW_high⟩ :=
    courant_fischer_dual_spans hc i
  let i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hM₀_sInf : sInf {θ : ℝ | ∃ v ∈ M₀, v ≠ 0 ∧
      halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = sectorialPhaseIn c A i := by
    have hmem₀ : sectorialPhaseIn c A i ∈
        {θ : ℝ | ∃ v ∈ M₀, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} :=
      ⟨v₀, hv₀M, hv₀0, hv₀_val⟩
    refine le_antisymm
      (csInf_le ⟨sectorialPhaseIn c A i₁, fun _ ⟨v, _, hv0, h⟩ ↦
        h ▸ (halfPlaneAngle_dotProduct_global_bounds hc v hv0).1⟩ hmem₀)
      (le_csInf ⟨_, hmem₀⟩ fun _ ⟨v, hvM, hv0, h⟩ ↦ h ▸ hM₀_low v hvM hv0)
  have hupper : ∀ r ∈ {r : ℝ | ∃ M : Submodule ℂ (n → ℂ), Module.finrank ℂ M = i.1 + 1 ∧
      sInf {θ : ℝ | ∃ v ∈ M, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r},
      r ≤ sectorialPhaseIn c A i := by
    rintro r ⟨M, hM_dim, rfl⟩
    obtain ⟨v, hv_inf, hv0⟩ := (Submodule.ne_bot_iff (M ⊓ W)).mp
      (Submodule.inf_ne_bot_of_finrank_lt (E := n → ℂ)
        (by rw [Module.finrank_pi, hM_dim, hW_dim]; have := i.2; omega))
    obtain ⟨hvM, hvW⟩ := Submodule.mem_inf.mp hv_inf
    have hmem : halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ∈
        {θ : ℝ | ∃ w ∈ M, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} :=
      ⟨v, hvM, hv0, rfl⟩
    have hbdd : BddBelow {θ : ℝ | ∃ w ∈ M, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} :=
      ⟨sectorialPhaseIn c A i₁, fun _ ⟨w, _, hw0, h⟩ ↦
        h ▸ (halfPlaneAngle_dotProduct_global_bounds hc w hw0).1⟩
    exact (csInf_le hbdd hmem).trans (hW_high v hvW hv0)
  have hmemM₀ : sectorialPhaseIn c A i ∈
      {r : ℝ | ∃ M : Submodule ℂ (n → ℂ), Module.finrank ℂ M = i.1 + 1 ∧
        sInf {θ : ℝ | ∃ v ∈ M, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} :=
    ⟨M₀, hM₀_dim, hM₀_sInf⟩
  exact le_antisymm (le_csSup ⟨_, hupper⟩ hmemM₀) (csSup_le ⟨_, hmemM₀⟩ hupper)

/-- **Complex subspace Courant–Fischer minimax identity** for `Matrix.sectorialPhaseIn`. -/
theorem sectorialPhaseIn_eq_sInf_sSup {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A)
    (i : Fin (Fintype.card n)) :
    sectorialPhaseIn c A i =
      sInf {r : ℝ | ∃ N : Submodule ℂ (n → ℂ),
        Module.finrank ℂ N = Fintype.card n - i.1 ∧
        sSup {θ : ℝ | ∃ v ∈ N, v ≠ 0 ∧
          halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} := by
  have : Nonempty n := ⟨(Fintype.equivFin n).symm i⟩
  obtain ⟨M₀, W, hM₀_dim, hW_dim, _, ⟨v₀, hv₀W, hv₀0, hv₀_val⟩, hM₀_low, hW_high⟩ :=
    courant_fischer_dual_spans hc i
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  have hW_sSup : sSup {θ : ℝ | ∃ v ∈ W, v ≠ 0 ∧
      halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = sectorialPhaseIn c A i := by
    have hmem₀ : sectorialPhaseIn c A i ∈
        {θ : ℝ | ∃ v ∈ W, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} :=
      ⟨v₀, hv₀W, hv₀0, hv₀_val⟩
    refine le_antisymm
      (csSup_le ⟨_, hmem₀⟩ fun _ ⟨v, hvW, hv0, h⟩ ↦ h ▸ hW_high v hvW hv0)
      (le_csSup ⟨sectorialPhaseIn c A i₀, fun _ ⟨v, _, hv0, h⟩ ↦
        h ▸ (halfPlaneAngle_dotProduct_global_bounds hc v hv0).2⟩ hmem₀)
  have hlower : ∀ r ∈ {r : ℝ | ∃ N : Submodule ℂ (n → ℂ),
      Module.finrank ℂ N = Fintype.card n - i.1 ∧
      sSup {θ : ℝ | ∃ v ∈ N, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r},
      sectorialPhaseIn c A i ≤ r := by
    rintro r ⟨N, hN_dim, rfl⟩
    obtain ⟨v, hv_inf, hv0⟩ := (Submodule.ne_bot_iff (N ⊓ M₀)).mp
      (Submodule.inf_ne_bot_of_finrank_lt (E := n → ℂ)
        (by rw [Module.finrank_pi, hN_dim, hM₀_dim]; have := i.2; omega))
    obtain ⟨hvN, hvM₀⟩ := Submodule.mem_inf.mp hv_inf
    have hmem : halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) ∈
        {θ : ℝ | ∃ w ∈ N, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} :=
      ⟨v, hvN, hv0, rfl⟩
    have hbdd : BddAbove {θ : ℝ | ∃ w ∈ N, w ≠ 0 ∧ halfPlaneAngle c (star w ⬝ᵥ A *ᵥ w) = θ} :=
      ⟨sectorialPhaseIn c A i₀, fun _ ⟨w, _, hw0, h⟩ ↦
        h ▸ (halfPlaneAngle_dotProduct_global_bounds hc w hw0).2⟩
    exact (hM₀_low v hvM₀ hv0).trans (le_csSup hbdd hmem)
  have hmemW : sectorialPhaseIn c A i ∈
      {r : ℝ | ∃ N : Submodule ℂ (n → ℂ), Module.finrank ℂ N = Fintype.card n - i.1 ∧
        sSup {θ : ℝ | ∃ v ∈ N, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} :=
    ⟨W, hW_dim, hW_sSup⟩
  exact le_antisymm (le_csInf ⟨_, hmemW⟩ hlower) (csInf_le ⟨_, hlower⟩ hmemW)

/-- **Complex subspace Courant–Fischer maximin identity** for `Matrix.sectorialPhase`. -/
theorem sectorialPhase_eq_sSup_sInf {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (i : Fin (Fintype.card n)) :
    sectorialPhase A i =
      sSup {r : ℝ | ∃ M : Submodule ℂ (n → ℂ), Module.finrank ℂ M = i.1 + 1 ∧
        sInf {θ : ℝ | ∃ v ∈ M, v ≠ 0 ∧
          halfPlaneAngle (phaseCenter A) (star v ⬝ᵥ A *ᵥ v) = θ} = r} := by
  rw [sectorialPhase_def]
  exact sectorialPhaseIn_eq_sSup_sInf hA.isInHalfPlane_phaseCenter i

/-- **Complex subspace Courant–Fischer minimax identity** for `Matrix.sectorialPhase`. -/
theorem sectorialPhase_eq_sInf_sSup {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (i : Fin (Fintype.card n)) :
    sectorialPhase A i =
      sInf {r : ℝ | ∃ N : Submodule ℂ (n → ℂ),
        Module.finrank ℂ N = Fintype.card n - i.1 ∧
        sSup {θ : ℝ | ∃ v ∈ N, v ≠ 0 ∧
          halfPlaneAngle (phaseCenter A) (star v ⬝ᵥ A *ᵥ v) = θ} = r} := by
  rw [sectorialPhase_def]
  exact sectorialPhaseIn_eq_sInf_sSup hA.isInHalfPlane_phaseCenter i

/-- Every canonical congruence phase `sectorialPhase A i` of a sectorial matrix is attained on
the Euclidean unit sphere as `halfPlaneAngle (phaseCenter A) ⟪u, A.toEuclideanLin u⟫_ℂ`. -/
theorem exists_norm_eq_one_halfPlaneAngle_eq_sectorialPhase {A : Matrix n n ℂ}
    (hA : A.IsSectorial) (i : Fin (Fintype.card n)) :
    ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪u, A.toEuclideanLin u⟫_ℂ = sectorialPhase A i := by
  obtain ⟨_, _, _, _, ⟨v, _, hv0, hv_val⟩, _⟩ :=
    courant_fischer_dual_spans hA.isInHalfPlane_phaseCenter i
  obtain ⟨u, hu, hquad⟩ := sectorial_normalize_dotProduct A hv0
  have hnx : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)
  refine ⟨u, hu, ?_⟩
  rw [sectorialPhase_def, ← hv_val, hquad,
    halfPlaneAngle_real_mul (phaseCenter A) (sq_pos_of_pos hnx)]

private lemma sphere_halfPlaneAngle_set_eq_dotProduct (c : ℝ) (A : Matrix n n ℂ) :
    {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle c ⟪x, A.toEuclideanLin x⟫_ℂ = θ} =
    {θ : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧
      halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} := by
  ext θ
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
      have : x = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hx; norm_num at hx
    exact ⟨x.ofLp, hx0, (congrArg (halfPlaneAngle c) (sectorial_inner_eq_dotProduct A x x)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hquad⟩ := sectorial_normalize_dotProduct A hv
    have hnx : 0 < ‖WithLp.toLp 2 v‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    exact ⟨u, hu, by rw [hquad, halfPlaneAngle_real_mul c (sq_pos_of_pos hnx)]⟩

/-- On nonempty `n`, `maxPhase A` is the supremum of `halfPlaneAngle (phaseCenter A) ⟪x, A x⟫_ℂ`
over the Euclidean unit sphere `‖x‖ = 1`. -/
theorem maxPhase_eq_sSup_sphere [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsSectorial) :
    maxPhase A = sSup {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪x, A.toEuclideanLin x⟫_ℂ = θ} := by
  rw [maxPhase_eq_sectorialPhase_zero]
  set i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  obtain ⟨u, hu, hu_val⟩ := exists_norm_eq_one_halfPlaneAngle_eq_sectorialPhase hA i₀
  have hmem : sectorialPhase A i₀ ∈ {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪x, A.toEuclideanLin x⟫_ℂ = θ} := ⟨u, hu, hu_val⟩
  have hupper : ∀ θ ∈ {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪x, A.toEuclideanLin x⟫_ℂ = θ},
      θ ≤ sectorialPhase A i₀ := by
    rintro θ ⟨x, hx, rfl⟩
    have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
      have : x = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hx; norm_num at hx
    rw [sectorial_inner_eq_dotProduct, sectorialPhase_def]
    exact (halfPlaneAngle_dotProduct_global_bounds hA.isInHalfPlane_phaseCenter x.ofLp hx0).2
  exact le_antisymm (le_csSup ⟨_, hupper⟩ hmem) (csSup_le ⟨_, hmem⟩ hupper)

/-- On nonempty `n`, `minPhase A` is the infimum of `halfPlaneAngle (phaseCenter A) ⟪x, A x⟫_ℂ`
over the Euclidean unit sphere `‖x‖ = 1`. -/
theorem minPhase_eq_sInf_sphere [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsSectorial) :
    minPhase A = sInf {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪x, A.toEuclideanLin x⟫_ℂ = θ} := by
  rw [minPhase_eq_sectorialPhase_last]
  set i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨u, hu, hu_val⟩ := exists_norm_eq_one_halfPlaneAngle_eq_sectorialPhase hA i₁
  have hmem : sectorialPhase A i₁ ∈ {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪x, A.toEuclideanLin x⟫_ℂ = θ} := ⟨u, hu, hu_val⟩
  have hlower : ∀ θ ∈ {θ : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      halfPlaneAngle (phaseCenter A) ⟪x, A.toEuclideanLin x⟫_ℂ = θ},
      sectorialPhase A i₁ ≤ θ := by
    rintro θ ⟨x, hx, rfl⟩
    have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
      have : x = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hx; norm_num at hx
    rw [sectorial_inner_eq_dotProduct, sectorialPhase_def]
    exact (halfPlaneAngle_dotProduct_global_bounds hA.isInHalfPlane_phaseCenter x.ofLp hx0).1
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlower) (csInf_le ⟨_, hlower⟩ hmem)

/-- On nonempty `n`, `maxPhase A` is the supremum of
`halfPlaneAngle (phaseCenter A) (star v ⬝ᵥ A *ᵥ v)` over all nonzero vectors `v : n → ℂ`. -/
theorem maxPhase_eq_sSup_dotProduct [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsSectorial) :
    maxPhase A = sSup {θ : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧
      halfPlaneAngle (phaseCenter A) (star v ⬝ᵥ A *ᵥ v) = θ} := by
  rw [maxPhase_eq_sSup_sphere hA, sphere_halfPlaneAngle_set_eq_dotProduct]

/-- On nonempty `n`, `minPhase A` is the infimum of
`halfPlaneAngle (phaseCenter A) (star v ⬝ᵥ A *ᵥ v)` over all nonzero vectors `v : n → ℂ`. -/
theorem minPhase_eq_sInf_dotProduct [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsSectorial) :
    minPhase A = sInf {θ : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧
      halfPlaneAngle (phaseCenter A) (star v ⬝ᵥ A *ᵥ v) = θ} := by
  rw [minPhase_eq_sInf_sphere hA, sphere_halfPlaneAngle_set_eq_dotProduct]

end CourantFischer

/-! ### 2. Full-Column-Rank Gram Positivity and Rectangular Polar Decomposition -/

section PolarDecomposition

/-- If `C : Matrix n m ℂ` has full column rank `C.rank = Fintype.card m`, then its Gram matrix
`Cᴴ * C` is positive definite. -/
theorem posDef_conjTranspose_mul_self_of_rank_eq {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) : (Cᴴ * C).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_conjTranspose_mul_self C, fun v hv ↦ ?_⟩
  have hCv : C *ᵥ v ≠ 0 := fun h ↦
    hv (sectorial_mulVec_injective_of_rank_eq hC (by simpa using h))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hCv
  have hquad : star v ⬝ᵥ (Cᴴ * C) *ᵥ v =
      ∑ i : n, ((Complex.normSq ((C *ᵥ v) i) : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj]
  rw [hquad, Complex.pos_iff]
  refine ⟨?_, by simp⟩
  have hre : (∑ i : n, ((Complex.normSq ((C *ᵥ v) i) : ℝ) : ℂ)).re =
      ∑ i : n, Complex.normSq ((C *ᵥ v) i) := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hre]
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩

/-- **Rectangular polar decomposition**: every full-column-rank matrix `C : Matrix n m ℂ`
(`C.rank = Fintype.card m`) factors as `C = U * CFC.sqrt (Cᴴ * C)` with `Uᴴ * U = 1` and
`(CFC.sqrt (Cᴴ * C)).PosDef`. -/
theorem exists_isometry_mul_sqrt_conjTranspose_mul_self {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) :
    ∃ U : Matrix n m ℂ,
      Uᴴ * U = 1 ∧ (CFC.sqrt (Cᴴ * C)).PosDef ∧ C = U * CFC.sqrt (Cᴴ * C) := by
  have hG : (Cᴴ * C).PosDef := posDef_conjTranspose_mul_self_of_rank_eq hC
  let P : Matrix m m ℂ := CFC.sqrt (Cᴴ * C)
  have hP_unit : IsUnit P := hG.isStrictlyPositive.isUnit_cfcSqrt (Cᴴ * C)
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Cᴴ * C))
  have hP_sq : P * P = Cᴴ * C := CFC.sqrt_mul_sqrt_self (Cᴴ * C) hG.posSemidef.nonneg
  let Q : Matrix m m ℂ := CFC.sqrt P
  have hQ_herm : Q.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hQ_sq : Q * Q = P := CFC.sqrt_mul_sqrt_self P (CFC.sqrt_nonneg (Cᴴ * C))
  have hP_pd : P.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hP_psd.isHermitian, fun v hv ↦ lt_of_le_of_ne (hP_psd.dotProduct_mulVec_nonneg v)
      fun h0 ↦ hv ?_⟩
    have hQv_zero : Q *ᵥ v = 0 := by
      have hdot : star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 := calc
        star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ Qᴴ *ᵥ (Q *ᵥ v) := by
          symm; rw [dotProduct_mulVec, vecMul_conjTranspose, star_star]
        _ = star v ⬝ᵥ P *ᵥ v := by rw [hQ_herm.eq, mulVec_mulVec, hQ_sq]
        _ = 0 := h0.symm
      ext i
      have hre : (star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)).re =
          ∑ j : m, Complex.normSq ((Q *ᵥ v) j) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re]
      rw [hdot, Complex.zero_re] at hre
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Complex.normSq_nonneg _)).mp hre.symm i (Finset.mem_univ i))
    have hPv : P *ᵥ v = 0 := by rw [← hQ_sq, ← mulVec_mulVec, hQv_zero, mulVec_zero]
    exact sectorial_mulVec_injective_of_isUnit hP_unit (by simpa using hPv)
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP_unit
  have hP_inv_herm : P⁻¹.IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hP_pd.isHermitian.eq]
  let U : Matrix n m ℂ := C * P⁻¹
  refine ⟨U, ?_, hP_pd, ?_⟩
  · calc Uᴴ * U = (P⁻¹)ᴴ * (Cᴴ * C) * P⁻¹ := by
          simp only [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = P⁻¹ * (P * P) * P⁻¹ := by rw [hP_inv_herm.eq, hP_sq]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul P hP_det, mul_nonsing_inv P hP_det, Matrix.one_mul]
  · dsimp only [U]; rw [Matrix.mul_assoc, nonsing_inv_mul P hP_det, Matrix.mul_one]

/-- Every full-column-rank matrix `C : Matrix n m ℂ` (`C.rank = Fintype.card m`) factors as
`C = U * P` with `Uᴴ * U = 1` and `IsUnit P`. -/
theorem exists_isometry_mul_isUnit_of_rank_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) :
    ∃ (U : Matrix n m ℂ) (P : Matrix m m ℂ), Uᴴ * U = 1 ∧ IsUnit P ∧ C = U * P := by
  obtain ⟨U, hU, hP, hCU⟩ := exists_isometry_mul_sqrt_conjTranspose_mul_self hC
  exact ⟨U, CFC.sqrt (Cᴴ * C), hU, hP.isUnit, hCU⟩

/-- Full-column-rank congruence compression (`C.rank = Fintype.card m`) preserves sectoriality. -/
theorem IsSectorial.conjTranspose_mul_mul_of_rank_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsSectorial) {C : Matrix n m ℂ}
    (hC : C.rank = Fintype.card m) : (Cᴴ * A * C).IsSectorial :=
  (hA.isInHalfPlane_phaseCenter.conjTranspose_mul_mul_of_rank_eq hC).isSectorial

end PolarDecomposition

/-! ### 3. Isometric and Full-Column-Rank Compression Phase Interlacing -/

section Interlacing

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_submodule_finrank_eq {m : Type*} [Fintype m]
    {d : ℕ} (hd : d ≤ Fintype.card m) :
    ∃ M : Submodule ℂ (m → ℂ), Module.finrank ℂ M = d := by
  classical
  refine ⟨Submodule.span ℂ (Set.range (fun k : Fin d ↦
    Pi.single ((Fintype.equivFin m).symm ⟨k.1, by omega⟩) (1 : ℂ))), ?_⟩
  rw [finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
    have hk := congrFun hg ((Fintype.equivFin m).symm ⟨k.1, by omega⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Pi.zero_apply, (Fintype.equivFin m).symm.injective.eq_iff,
      Fin.mk.injEq] at hk
    have hsum : (∑ x : Fin d, if k.1 = x.1 then g x else 0) =
        ∑ x : Fin d, if x = k then g x else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        by_cases hxk : x = k
        · subst hxk; simp
        · have hne : k.1 ≠ x.1 := fun h ↦ hxk (Fin.ext h.symm)
          simp [hxk, hne]
    rw [hsum, Finset.sum_ite_eq' Finset.univ k] at hk
    simpa using hk), Fintype.card_fin]

/-- **Half-plane branch isometric-compression phase interlacing**: for `Uᴴ * U = 1`,
`sectorialPhaseIn c A (i + card n - card m) ≤ sectorialPhaseIn c (Uᴴ * A * U) i ≤
sectorialPhaseIn c A i`. -/
theorem sectorialPhaseIn_compression_interlacing {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A) {U : Matrix n m ℂ} (hU : Uᴴ * U = 1)
    (i : Fin (Fintype.card m)) :
    sectorialPhaseIn c A ⟨i.1 + Fintype.card n - Fintype.card m, by
        have := i.2; have := card_le_of_conjTranspose_mul_self_eq_one hU; omega⟩ ≤
      sectorialPhaseIn c (Uᴴ * A * U) i ∧
    sectorialPhaseIn c (Uᴴ * A * U) i ≤
      sectorialPhaseIn c A (Fin.castLE (card_le_of_conjTranspose_mul_self_eq_one hU) i) := by
  have hcard := card_le_of_conjTranspose_mul_self_eq_one hU
  have hinj := sectorial_mulVec_injective_of_isometry hU
  have hcB : IsInHalfPlane c (Uᴴ * A * U) := hc.conjTranspose_mul_mul_of_isometry hU
  have : Nonempty m := ⟨(Fintype.equivFin m).symm i⟩
  have : Nonempty n := ⟨(Fintype.equivFin n).symm (Fin.castLE hcard i)⟩
  have hquad : ∀ y : m → ℂ,
      star (U *ᵥ y) ⬝ᵥ A *ᵥ (U *ᵥ y) = star y ⬝ᵥ (Uᴴ * A * U) *ᵥ y := fun y ↦ by
    symm
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]
  have hset_eq : ∀ M : Submodule ℂ (m → ℂ),
      {θ : ℝ | ∃ v ∈ M.map U.mulVecLin, v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} =
      {θ : ℝ | ∃ y ∈ M, y ≠ 0 ∧ halfPlaneAngle c (star y ⬝ᵥ (Uᴴ * A * U) *ᵥ y) = θ} :=
    fun M ↦ by
      ext θ; constructor
      · rintro ⟨v, hvM, hv0, rfl⟩
        obtain ⟨y, hyM, rfl⟩ := Submodule.mem_map.mp hvM
        exact ⟨y, hyM, fun hy0 ↦ hv0 (by simp [hy0]),
          by simp only [mulVecLin_apply, hquad y]⟩
      · rintro ⟨y, hyM, hy0, rfl⟩
        exact ⟨U *ᵥ y, Submodule.mem_map_of_mem hyM,
          fun h ↦ hy0 (hinj (by simpa using h)), by rw [hquad y]⟩
  have hlower : sectorialPhaseIn c A ⟨i.1 + Fintype.card n - Fintype.card m, by
      have := i.2; omega⟩ ≤ sectorialPhaseIn c (Uᴴ * A * U) i := by
    let j : Fin (Fintype.card n) := ⟨i.1 + Fintype.card n - Fintype.card m, by have := i.2; omega⟩
    rw [sectorialPhaseIn_eq_sInf_sSup hcB i, sectorialPhaseIn_eq_sInf_sSup hc j]
    obtain ⟨N₀, hN₀⟩ := exists_submodule_finrank_eq
      (by omega : Fintype.card m - i.1 ≤ Fintype.card m)
    have hmemN₀ : sSup {θ : ℝ | ∃ v ∈ N₀, v ≠ 0 ∧
        halfPlaneAngle c (star v ⬝ᵥ (Uᴴ * A * U) *ᵥ v) = θ} ∈
        {r : ℝ | ∃ N : Submodule ℂ (m → ℂ), Module.finrank ℂ N = Fintype.card m - i.1 ∧
          sSup {θ : ℝ | ∃ v ∈ N, v ≠ 0 ∧
            halfPlaneAngle c (star v ⬝ᵥ (Uᴴ * A * U) *ᵥ v) = θ} = r} := ⟨N₀, hN₀, rfl⟩
    refine le_csInf ⟨_, hmemN₀⟩ fun r ⟨N, hN_dim, hEq⟩ ↦ ?_
    rw [← hEq, ← hset_eq N]
    have hmemMap : sSup {θ : ℝ | ∃ v ∈ N.map U.mulVecLin, v ≠ 0 ∧
        halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} ∈
        {r : ℝ | ∃ N' : Submodule ℂ (n → ℂ), Module.finrank ℂ N' = Fintype.card n - j.1 ∧
          sSup {θ : ℝ | ∃ v ∈ N', v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} :=
      ⟨N.map U.mulVecLin, by
        rw [← (Submodule.equivMapOfInjective U.mulVecLin hinj N).finrank_eq, hN_dim]
        dsimp only [j]; omega, rfl⟩
    exact csInf_le (bddBelow_subspace_sSup hc
      (fun N' ↦ Module.finrank ℂ N' = Fintype.card n - j.1)
      fun N' h ↦ fun hbot ↦ by rw [hbot, finrank_bot] at h; dsimp only [j] at h; have := i.2; omega)
      hmemMap
  have hupper : sectorialPhaseIn c (Uᴴ * A * U) i ≤
      sectorialPhaseIn c A (Fin.castLE hcard i) := by
    rw [sectorialPhaseIn_eq_sSup_sInf hcB i,
      sectorialPhaseIn_eq_sSup_sInf hc (Fin.castLE hcard i)]
    obtain ⟨M₀, hM₀⟩ := exists_submodule_finrank_eq (by omega : i.1 + 1 ≤ Fintype.card m)
    have hmemM₀ : sInf {θ : ℝ | ∃ v ∈ M₀, v ≠ 0 ∧
        halfPlaneAngle c (star v ⬝ᵥ (Uᴴ * A * U) *ᵥ v) = θ} ∈
        {r : ℝ | ∃ M : Submodule ℂ (m → ℂ), Module.finrank ℂ M = i.1 + 1 ∧
          sInf {θ : ℝ | ∃ v ∈ M, v ≠ 0 ∧
            halfPlaneAngle c (star v ⬝ᵥ (Uᴴ * A * U) *ᵥ v) = θ} = r} := ⟨M₀, hM₀, rfl⟩
    refine csSup_le ⟨_, hmemM₀⟩ fun r ⟨M, hM_dim, hEq⟩ ↦ ?_
    rw [← hEq, ← hset_eq M]
    have hmemMap : sInf {θ : ℝ | ∃ v ∈ M.map U.mulVecLin, v ≠ 0 ∧
        halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} ∈
        {r : ℝ | ∃ M' : Submodule ℂ (n → ℂ),
          Module.finrank ℂ M' = (Fin.castLE hcard i).1 + 1 ∧
          sInf {θ : ℝ | ∃ v ∈ M', v ≠ 0 ∧ halfPlaneAngle c (star v ⬝ᵥ A *ᵥ v) = θ} = r} :=
      ⟨M.map U.mulVecLin, by
        rw [← (Submodule.equivMapOfInjective U.mulVecLin hinj M).finrank_eq, hM_dim]; rfl, rfl⟩
    exact le_csSup (bddAbove_subspace_sInf hc
      (fun M' ↦ Module.finrank ℂ M' = (Fin.castLE hcard i).1 + 1)
      fun M' h ↦ fun hbot ↦ by rw [hbot, finrank_bot] at h; omega)
      hmemMap
  exact ⟨hlower, hupper⟩

private lemma sectorialPhase_eq_sectorialPhaseIn_of_bounds {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hcB : IsInHalfPlane (phaseCenter A) B)
    (hbounds : ∀ i, minPhase A ≤ sectorialPhaseIn (phaseCenter A) B i ∧
      sectorialPhaseIn (phaseCenter A) B i ≤ maxPhase A) :
    sectorialPhase B = sectorialPhaseIn (phaseCenter A) B := by
  rcases isEmpty_or_nonempty m with hm | hm
  · ext i; exact Fin.elim0 (Fin.cast Fintype.card_eq_zero i)
  · obtain ⟨Q, hQ, hBQ⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hcB
    let i₀ : Fin (Fintype.card m) := ⟨0, Fintype.card_pos⟩
    let i₁ : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    exact sectorialPhase_eq_of_decomp hQ (sectorialPhaseIn_antitone (phaseCenter A) B)
      (fun _ ↦ by linarith [(hbounds i₀).2, (hbounds i₁).1, maxPhase_sub_minPhase_lt_pi A])
      (fun _ ↦ ⟨by linarith [(hbounds i₀).1, (hbounds i₁).1, hbranch.1],
        by linarith [(hbounds i₀).2, (hbounds i₁).2, hbranch.2]⟩) hBQ

/-- When `-π < minPhase A` and `maxPhase A ≤ π`, the canonical phases of an isometric compression
`Uᴴ * A * U` (`Uᴴ * U = 1`) agree with `sectorialPhaseIn (phaseCenter A) (Uᴴ * A * U)`. -/
theorem sectorialPhase_isometry_eq_sectorialPhaseIn {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) :
    sectorialPhase (Uᴴ * A * U) = sectorialPhaseIn (phaseCenter A) (Uᴴ * A * U) := by
  have hcA := hA.isInHalfPlane_phaseCenter
  refine sectorialPhase_eq_sectorialPhaseIn_of_bounds hbranch
    (hcA.conjTranspose_mul_mul_of_isometry hU) fun k ↦ ?_
  have hk := sectorialPhaseIn_compression_interlacing hcA hU k
  have : Nonempty n := ⟨(Fintype.equivFin n).symm
    (Fin.castLE (card_le_of_conjTranspose_mul_self_eq_one hU) k)⟩
  rw [minPhase_eq_sectorialPhase_last, maxPhase_eq_sectorialPhase_zero, sectorialPhase_def]
  refine ⟨le_trans (sectorialPhaseIn_antitone (phaseCenter A) A (by
    rw [Fin.le_def]; change k.1 + Fintype.card n - Fintype.card m ≤ Fintype.card n - 1
    have := k.2; omega)) hk.1,
    hk.2.trans (sectorialPhaseIn_antitone (phaseCenter A) A (Fin.zero_le _))⟩

/-- **Isometric compression canonical-phase interlacing**: when `-π < minPhase A`,
`maxPhase A ≤ π`, and `Uᴴ * U = 1`,
`sectorialPhase A (i + card n - card m) ≤ sectorialPhase (Uᴴ * A * U) i ≤ sectorialPhase A i`. -/
theorem sectorialPhase_compression_interlacing {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) (i : Fin (Fintype.card m)) :
    sectorialPhase A ⟨i.1 + Fintype.card n - Fintype.card m, by
        have := i.2; have := card_le_of_conjTranspose_mul_self_eq_one hU; omega⟩ ≤
      sectorialPhase (Uᴴ * A * U) i ∧
    sectorialPhase (Uᴴ * A * U) i ≤
      sectorialPhase A (Fin.castLE (card_le_of_conjTranspose_mul_self_eq_one hU) i) := by
  rw [sectorialPhase_isometry_eq_sectorialPhaseIn hA hbranch hU, sectorialPhase_def]
  exact sectorialPhaseIn_compression_interlacing hA.isInHalfPlane_phaseCenter hU i

/-- Isometric compression canonical-phase interlacing when `phaseCenter A ∈ [-π/2, π/2]`. -/
theorem sectorialPhase_compression_interlacing_of_phaseCenter_mem_Icc {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hcenter : phaseCenter A ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) (i : Fin (Fintype.card m)) :
    sectorialPhase A ⟨i.1 + Fintype.card n - Fintype.card m, by
        have := i.2; have := card_le_of_conjTranspose_mul_self_eq_one hU; omega⟩ ≤
      sectorialPhase (Uᴴ * A * U) i ∧
    sectorialPhase (Uᴴ * A * U) i ≤
      sectorialPhase A (Fin.castLE (card_le_of_conjTranspose_mul_self_eq_one hU) i) :=
  sectorialPhase_compression_interlacing hA
    ⟨by linarith [hcenter.1, phaseCenter_eq_midpoint A, maxPhase_sub_minPhase_lt_pi A],
      by linarith [hcenter.2, phaseCenter_eq_midpoint A, maxPhase_sub_minPhase_lt_pi A]⟩ hU i

/-- **Half-plane branch congruence-compression phase interlacing**: for full-column-rank
`C : Matrix n m ℂ` (`C.rank = Fintype.card m`),
`sectorialPhaseIn c A (i + card n - card m) ≤ sectorialPhaseIn c (Cᴴ * A * C) i ≤
sectorialPhaseIn c A i`. -/
theorem sectorialPhaseIn_congruence_interlacing {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ}
    {A : Matrix n n ℂ} (hc : IsInHalfPlane c A) {C : Matrix n m ℂ}
    (hC : C.rank = Fintype.card m) (i : Fin (Fintype.card m)) :
    sectorialPhaseIn c A ⟨i.1 + Fintype.card n - Fintype.card m, by
        have := i.2; have := card_le_of_rank_eq hC; omega⟩ ≤
      sectorialPhaseIn c (Cᴴ * A * C) i ∧
    sectorialPhaseIn c (Cᴴ * A * C) i ≤
      sectorialPhaseIn c A (Fin.castLE (card_le_of_rank_eq hC) i) := by
  obtain ⟨U, P, hU, hP, hCU⟩ := exists_isometry_mul_isUnit_of_rank_eq hC
  have hfac : Cᴴ * A * C = Pᴴ * (Uᴴ * A * U) * P := by
    conv_lhs => rw [hCU, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfac, sectorialPhaseIn_conjTranspose_mul_mul c (Uᴴ * A * U) hP]
  exact sectorialPhaseIn_compression_interlacing hc hU i

/-- When `-π < minPhase A` and `maxPhase A ≤ π`, the canonical phases of any full-column-rank
congruence compression `Cᴴ * A * C` (`C.rank = Fintype.card m`) agree with
`sectorialPhaseIn (phaseCenter A) (Cᴴ * A * C)`. -/
theorem sectorialPhase_congruence_eq_sectorialPhaseIn {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) :
    sectorialPhase (Cᴴ * A * C) = sectorialPhaseIn (phaseCenter A) (Cᴴ * A * C) := by
  obtain ⟨U, P, hU, hP, hCU⟩ := exists_isometry_mul_isUnit_of_rank_eq hC
  have hfac : Cᴴ * A * C = Pᴴ * (Uᴴ * A * U) * P := by
    conv_lhs => rw [hCU, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfac, sectorialPhase_conjTranspose_mul_mul (Uᴴ * A * U) hP,
    sectorialPhaseIn_conjTranspose_mul_mul (phaseCenter A) (Uᴴ * A * U) hP]
  exact sectorialPhase_isometry_eq_sectorialPhaseIn hA hbranch hU

/-- **Full-column-rank congruence-compression canonical-phase interlacing**: when
`-π < minPhase A`, `maxPhase A ≤ π`, and `C.rank = Fintype.card m`,
`sectorialPhase A (i + card n - card m) ≤ sectorialPhase (Cᴴ * A * C) i ≤ sectorialPhase A i`. -/
theorem sectorialPhase_congruence_interlacing {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) (i : Fin (Fintype.card m)) :
    sectorialPhase A ⟨i.1 + Fintype.card n - Fintype.card m, by
        have := i.2; have := card_le_of_rank_eq hC; omega⟩ ≤
      sectorialPhase (Cᴴ * A * C) i ∧
    sectorialPhase (Cᴴ * A * C) i ≤
      sectorialPhase A (Fin.castLE (card_le_of_rank_eq hC) i) := by
  rw [sectorialPhase_congruence_eq_sectorialPhaseIn hA hbranch hC, sectorialPhase_def]
  exact sectorialPhaseIn_congruence_interlacing hA.isInHalfPlane_phaseCenter hC i

/-- Congruence-compression canonical-phase interlacing when `phaseCenter A ∈ [-π/2, π/2]`. -/
theorem sectorialPhase_congruence_interlacing_of_phaseCenter_mem_Icc {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hcenter : phaseCenter A ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) (i : Fin (Fintype.card m)) :
    sectorialPhase A ⟨i.1 + Fintype.card n - Fintype.card m, by
        have := i.2; have := card_le_of_rank_eq hC; omega⟩ ≤
      sectorialPhase (Cᴴ * A * C) i ∧
    sectorialPhase (Cᴴ * A * C) i ≤
      sectorialPhase A (Fin.castLE (card_le_of_rank_eq hC) i) :=
  sectorialPhase_congruence_interlacing hA
    ⟨by linarith [hcenter.1, phaseCenter_eq_midpoint A, maxPhase_sub_minPhase_lt_pi A],
      by linarith [hcenter.2, phaseCenter_eq_midpoint A, maxPhase_sub_minPhase_lt_pi A]⟩ hC i

end Interlacing

end Matrix
