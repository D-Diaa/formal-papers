module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import PaperLib.Analysis.Fourier.BoundaryWavelet.DyadicReindex
public import PaperLib.Analysis.Fourier.BoundaryWavelet.OrthogonalSplineBlock
import PaperLib.Analysis.Fourier.BoundaryWavelet.DetailDilation
import PaperLib.Analysis.Fourier.BoundaryWavelet.DetailPrototypes
import PaperLib.Analysis.Fourier.BoundaryWavelet.DyadicCellDilation
import PaperLib.Analysis.Fourier.BoundaryWavelet.SplineMultiresolution

/-!
# Smooth Boundary-Adapted Hermite Multiwavelet Basis on `[0, 1]`

This module assembles the `C^m([0, 1])` boundary-adapted orthogonal Hermite multiwavelet
multiresolution basis from an `OrthogonalSplineSeed m` and packages the resulting
`MultiresolutionLevelBasis m` and dyadically re-indexed `BoundaryWaveletMRA m`.

## Main results

- `PaperLib.MeasureTheory.hermiteMultiwaveletLevelBasis`: constructs a `MultiresolutionLevelBasis m`
  from
  any `OrthogonalSplineSeed m`, with branching factor `2 ^ S.refinementExp`, base rank
  `Module.finrank ℝ S.bubbleSubmodule + (m + 1)`, and extra coarse dimension `m + 1`.
- `PaperLib.MeasureTheory.exists_hermiteMultiwaveletLevelBasis`: unconditional existence of a
  `MultiresolutionLevelBasis m` for every smoothness order `m : ℕ`.
- `PaperLib.MeasureTheory.exists_hermiteBoundaryWaveletMRA`: unconditional existence of a smooth
  `BoundaryWaveletMRA m` on `[0, 1]` for every smoothness order `m : ℕ`.

All results depend only on standard Lean axioms.
-/

public section

noncomputable section

open scoped InnerProductSpace

open MeasureTheory

namespace PaperLib.MeasureTheory

section Assembly

variable {m : ℕ} (S : OrthogonalSplineSeed m)

private abbrev dimBubble (S : OrthogonalSplineSeed m) : ℕ :=
  Module.finrank ℝ S.bubbleSubmodule

private abbrev dimInt (S : OrthogonalSplineSeed m) : ℕ :=
  (2 ^ S.refinementExp - 1) * dimBubble S + (2 ^ S.refinementExp - 3) * (m + 1)

private abbrev baseRankVal (S : OrthogonalSplineSeed m) : ℕ :=
  dimBubble S + (m + 1)

private abbrev DetailTag (S : OrthogonalSplineSeed m) (n : ℕ) : Type :=
  (Fin (m + 1) ⊕ Fin (m + 1)) ⊕
    ((Fin (2 ^ (S.refinementExp * n) - 1) × Fin (2 * (m + 1))) ⊕
      (Fin (2 ^ (S.refinementExp * n)) × Fin (dimInt S)))

private lemma four_le_two_pow_refinementExp : 4 ≤ 2 ^ S.refinementExp :=
  (show 4 = 2 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) S.two_le_refinementExp)

private lemma card_detailTag (n : ℕ) :
    Fintype.card (DetailTag S n) =
      baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n := by
  have hM4 : 4 ≤ 2 ^ S.refinementExp := four_le_two_pow_refinementExp S
  have hN1 : 1 ≤ 2 ^ (S.refinementExp * n) := Nat.one_le_pow _ _ (by norm_num)
  have hpow : (2 ^ S.refinementExp) ^ n = 2 ^ (S.refinementExp * n) := (pow_mul 2 _ _).symm
  simp only [DetailTag, baseRankVal, dimInt, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    hpow]
  set M := 2 ^ S.refinementExp
  set N := 2 ^ (S.refinementExp * n)
  set B := dimBubble S
  have h1 : (m + 1) + (m + 1) + (N - 1) * (2 * (m + 1)) = N * (2 * (m + 1)) := by
    have hsplit : 1 + (N - 1) = N := by omega
    calc
      (m + 1) + (m + 1) + (N - 1) * (2 * (m + 1))
          = (1 + (N - 1)) * (2 * (m + 1)) := by ring
      _ = N * (2 * (m + 1)) := by rw [hsplit]
  have h2 : 2 + (M - 3) = M - 1 := by omega
  calc
    (m + 1) + (m + 1) + ((N - 1) * (2 * (m + 1)) + N * ((M - 1) * B + (M - 3) * (m + 1)))
        = ((m + 1) + (m + 1) + (N - 1) * (2 * (m + 1))) +
            N * ((M - 1) * B + (M - 3) * (m + 1)) := by ring
    _ = N * (2 * (m + 1)) + N * ((M - 1) * B + (M - 3) * (m + 1)) := by rw [h1]
    _ = N * ((M - 1) * B + (2 + (M - 3)) * (m + 1)) := by ring
    _ = N * ((M - 1) * B + (M - 1) * (m + 1)) := by rw [h2]
    _ = (B + (m + 1)) * (M - 1) * N := by ring

private def detailIndexEquiv (n : ℕ) :
    Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n) ≃
      DetailTag S n :=
  (Fintype.equivFinOfCardEq (card_detailTag S n)).symm

private def detailTagFun (n : ℕ) : DetailTag S n → C(Set.Icc (0 : ℝ) 1, ℝ)
  | Sum.inl (Sum.inl i) =>
      S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
        (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num)))
  | Sum.inl (Sum.inr i) =>
      S.cellDilate n
        ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
        (S.protoRight i) (Or.inr (S.protoRight_apply_of_le_half i (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))))
  | Sum.inr (Sum.inl (k, i)) =>
      S.midKnotDilate n (k.1 + 1) (Nat.succ_pos k.1)
        (by have := k.2; omega)
        (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i)
  | Sum.inr (Sum.inr (k, i)) =>
      S.cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i)) (Or.inr (S.protoInt_one i))

private def detailFun (n : ℕ)
    (l : Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  detailTagFun S n (detailIndexEquiv S n l)

private lemma contDiffOn_detailTagFun (n : ℕ) (t : DetailTag S n) :
    ContDiffOn ℝ m
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then detailTagFun S n t ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1) := by
  rcases t with (i | i) | (⟨k, i⟩ | ⟨k, i⟩)
  · rcases S.protoLeft_exists_contDiff_ext i with ⟨g, hg, hgeq, hg0⟩
    exact S.contDiffOn_cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
      (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num))) hg hgeq (Or.inl rfl)
      (Or.inr fun x hx ↦ hg0 x (by linarith))
  · rcases S.protoRight_exists_contDiff_ext i with ⟨g, hg, hgeq, hg0⟩
    exact S.contDiffOn_cellDilate n
      ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
      (S.protoRight i) (Or.inr (S.protoRight_apply_of_le_half i (by norm_num)))
      (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)))) hg hgeq
      (Or.inr fun x hx ↦ hg0 x (by linarith))
      (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))))
  · rcases S.protoMid_exists_contDiff_ext i with ⟨g, hg, hgeq, hg0, hg1⟩
    exact S.contDiffOn_midKnotDilate n (k.1 + 1) (Nat.succ_pos k.1)
      (by have := k.2; omega) (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i)
      hg hgeq hg0 hg1
  · rcases S.protoInt_exists_contDiff_ext i with ⟨g, hg, hgeq, hg0, hg1⟩
    exact S.contDiffOn_cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i))
      (Or.inr (S.protoInt_one i)) hg hgeq (Or.inr hg0) (Or.inr hg1)

private lemma detailTagFun_mem_mraSubmodule_succ (n : ℕ) (t : DetailTag S n) :
    (detailTagFun S n t).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule (n + 1) := by
  rcases t with (i | i) | (⟨k, i⟩ | ⟨k, i⟩)
  · exact S.cellDilate_protoLeft_mem_mraSubmodule_succ n i
  · exact S.cellDilate_protoRight_mem_mraSubmodule_succ n i
  · exact S.midKnotDilate_protoMid_mem_mraSubmodule_succ n (k.1 + 1) (Nat.succ_pos k.1)
      (by have := k.2; omega) i
  · exact S.cellDilate_protoInt_mem_mraSubmodule_succ n k i

private lemma detailTagFun_orth_mraSubmodule (n : ℕ) (t : DetailTag S n) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(detailTagFun S n t).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  rcases t with (i | i) | (⟨k, i⟩ | ⟨k, i⟩)
  · exact S.cellDilate_protoLeft_orth_mraSubmodule n i
  · exact S.cellDilate_protoRight_orth_mraSubmodule n i
  · exact S.midKnotDilate_protoMid_orth_mraSubmodule n (k.1 + 1) (Nat.succ_pos k.1)
      (by have := k.2; omega) i
  · exact S.cellDilate_protoInt_orth_mraSubmodule n k i

private lemma detailFun_mem_mraSubmodule_succ (n : ℕ)
    (l : Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n)) :
    (detailFun S n l).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule (n + 1) :=
  detailTagFun_mem_mraSubmodule_succ S n (detailIndexEquiv S n l)

private lemma detailFun_orth_mraSubmodule (n : ℕ)
    (l : Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n)) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(detailFun S n l).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  detailTagFun_orth_mraSubmodule S n (detailIndexEquiv S n l)

private lemma orthonormal_detailTagFun (n : ℕ) :
    Orthonormal ℝ (fun t : DetailTag S n ↦ (detailTagFun S n t).toLp 2 unitIccComapMeasure ℝ) := by
  rw [orthonormal_iff_ite]
  intro t₁ t₂
  rcases t₁ with (i₁ | i₁) | (⟨k₁, i₁⟩ | ⟨k₁, i₁⟩) <;>
    rcases t₂ with (i₂ | i₂) | (⟨k₂, i₂⟩ | ⟨k₂, i₂⟩)
  · simp only [detailTagFun, S.inner_cellDilate_same, Sum.inl.injEq]
    exact orthonormal_iff_ite.mp S.orthonormal_protoLeft i₁ i₂
  · simp only [detailTagFun, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    exact S.inner_cellDilate_protoLeft_protoRight_eq_zero n i₁ i₂
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    exact S.inner_cellDilate_protoLeft_midKnotDilate_protoMid_eq_zero n (k₂.1 + 1)
      (Nat.succ_pos k₂.1) (by have := k₂.2; omega) i₁ i₂
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact S.inner_cellDilate_protoInt_protoLeft_eq_zero n k₂ i₂ i₁
  · simp only [detailTagFun, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact S.inner_cellDilate_protoLeft_protoRight_eq_zero n i₂ i₁
  · simp only [detailTagFun, S.inner_cellDilate_same, Sum.inl.injEq, Sum.inr.injEq]
    exact orthonormal_iff_ite.mp S.orthonormal_protoRight i₁ i₂
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    exact S.inner_cellDilate_protoRight_midKnotDilate_protoMid_eq_zero n (k₂.1 + 1)
      (Nat.succ_pos k₂.1) (by have := k₂.2; omega) i₁ i₂
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact S.inner_cellDilate_protoInt_protoRight_eq_zero n k₂ i₂ i₁
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact S.inner_cellDilate_protoLeft_midKnotDilate_protoMid_eq_zero n (k₁.1 + 1)
      (Nat.succ_pos k₁.1) (by have := k₁.2; omega) i₂ i₁
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact S.inner_cellDilate_protoRight_midKnotDilate_protoMid_eq_zero n (k₁.1 + 1)
      (Nat.succ_pos k₁.1) (by have := k₁.2; omega) i₂ i₁
  · by_cases hk : k₁ = k₂
    · subst hk
      simp only [detailTagFun, S.inner_midKnotDilate_same, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq, true_and]
      exact orthonormal_iff_ite.mp S.orthonormal_protoMid i₁ i₂
    · have hkval : k₁.1 + 1 ≠ k₂.1 + 1 := by
        intro h; exact hk (Fin.ext (Nat.succ.inj h))
      have hne : (Sum.inr (Sum.inl (k₁, i₁)) : DetailTag S n) ≠ Sum.inr (Sum.inl (k₂, i₂)) := by
        intro h; exact hk (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact S.inner_midKnotDilate_disjoint n (Nat.succ_pos k₁.1) (by have := k₁.2; omega)
        (Nat.succ_pos k₂.1) (by have := k₂.2; omega) hkval (S.protoMid i₁) (S.protoMid i₂)
        (S.protoMid_zero i₁) (S.protoMid_one i₁) (S.protoMid_zero i₂) (S.protoMid_one i₂)
  · simp only [detailTagFun, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact S.inner_cellDilate_protoInt_midKnotDilate_protoMid_eq_zero n k₂ (k₁.1 + 1)
      (Nat.succ_pos k₁.1) (by have := k₁.2; omega) i₂ i₁
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    exact S.inner_cellDilate_protoInt_protoLeft_eq_zero n k₁ i₁ i₂
  · simp only [detailTagFun, reduceCtorEq, ↓reduceIte]
    exact S.inner_cellDilate_protoInt_protoRight_eq_zero n k₁ i₁ i₂
  · simp only [detailTagFun, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    exact S.inner_cellDilate_protoInt_midKnotDilate_protoMid_eq_zero n k₁ (k₂.1 + 1)
      (Nat.succ_pos k₂.1) (by have := k₂.2; omega) i₁ i₂
  · by_cases hk : k₁ = k₂
    · subst hk
      simp only [detailTagFun, S.inner_cellDilate_same, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact orthonormal_iff_ite.mp S.orthonormal_protoInt i₁ i₂
    · have hne : (Sum.inr (Sum.inr (k₁, i₁)) : DetailTag S n) ≠ Sum.inr (Sum.inr (k₂, i₂)) := by
        intro h; exact hk (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact S.inner_cellDilate_disjoint n hk (S.protoInt i₁) (S.protoInt i₂)
        (Or.inr (S.protoInt_zero i₁)) (Or.inr (S.protoInt_one i₁))
        (Or.inr (S.protoInt_zero i₂)) (Or.inr (S.protoInt_one i₂))

private lemma orthonormal_detailFun (n : ℕ) :
    Orthonormal ℝ (fun l ↦ (detailFun S n l).toLp 2 unitIccComapMeasure ℝ) :=
  (orthonormal_detailTagFun S n).comp (detailIndexEquiv S n) (detailIndexEquiv S n).injective

private def combinedLp :
    Fin (baseRankVal S + (m + 1)) ⊕
        (Σ n : ℕ, Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n)) →
      Lp ℝ 2 unitIccComapMeasure
  | Sum.inl k => (S.coarseBasis k).toLp 2 unitIccComapMeasure ℝ
  | Sum.inr ⟨n, l⟩ => (detailFun S n l).toLp 2 unitIccComapMeasure ℝ

private lemma orthonormal_combinedLp : Orthonormal ℝ (combinedLp S) := by
  rw [orthonormal_iff_ite]
  intro a b
  rcases a with k₁ | ⟨n₁, l₁⟩ <;> rcases b with k₂ | ⟨n₂, l₂⟩
  · simp only [combinedLp, Sum.inl.injEq]
    exact orthonormal_iff_ite.mp S.orthonormal_coarseBasis k₁ k₂
  · simp only [combinedLp, reduceCtorEq, ↓reduceIte]
    have hmem0 : (S.coarseBasis k₁).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule 0 := by
      rw [← S.span_coarseBasis]; exact Submodule.subset_span ⟨k₁, rfl⟩
    rw [real_inner_comm]
    exact detailFun_orth_mraSubmodule S n₂ l₂ _ (S.mraSubmodule_mono (Nat.zero_le n₂) hmem0)
  · simp only [combinedLp, reduceCtorEq, ↓reduceIte]
    have hmem0 : (S.coarseBasis k₂).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule 0 := by
      rw [← S.span_coarseBasis]; exact Submodule.subset_span ⟨k₂, rfl⟩
    exact detailFun_orth_mraSubmodule S n₁ l₁ _ (S.mraSubmodule_mono (Nat.zero_le n₁) hmem0)
  · rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · simp only [combinedLp, Sum.inr.injEq, Sigma.mk.injEq, Nat.ne_of_lt hlt, false_and, ↓reduceIte]
      rw [real_inner_comm]
      exact detailFun_orth_mraSubmodule S n₂ l₂ _
        (S.mraSubmodule_mono (Nat.succ_le_of_lt hlt) (detailFun_mem_mraSubmodule_succ S n₁ l₁))
    · simp only [combinedLp, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact orthonormal_iff_ite.mp (orthonormal_detailFun S n₁) l₁ l₂
    · simp only [combinedLp, Sum.inr.injEq, Sigma.mk.injEq, Nat.ne_of_gt hgt, false_and, ↓reduceIte]
      exact detailFun_orth_mraSubmodule S n₁ l₁ _
        (S.mraSubmodule_mono (Nat.succ_le_of_lt hgt) (detailFun_mem_mraSubmodule_succ S n₂ l₂))

private lemma mraSubmodule_sup_span_detailFun (n : ℕ) :
    S.mraSubmodule n ⊔
        Submodule.span ℝ (Set.range fun l ↦ (detailFun S n l).toLp 2 unitIccComapMeasure ℝ) =
      S.mraSubmodule (n + 1) := by
  set V := S.mraSubmodule n
  set W := Submodule.span ℝ (Set.range fun l ↦ (detailFun S n l).toLp 2 unitIccComapMeasure ℝ)
  set V' := S.mraSubmodule (n + 1)
  have : FiniteDimensional ℝ V := S.finiteDimensional_mraSubmodule n
  have : FiniteDimensional ℝ V' := S.finiteDimensional_mraSubmodule (n + 1)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hle : V ⊔ W ≤ V' := by
    refine sup_le (S.mraSubmodule_mono (Nat.le_succ n)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact detailFun_mem_mraSubmodule_succ S n l
  have hinf : V ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨huV, huW⟩
    have horth : ∀ w ∈ W, ⟪w, u⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, u⟫_ℝ = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨l, rfl⟩; exact detailFun_orth_mraSubmodule S n l u huV
      · exact inner_zero_left u
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.mp (horth u huW)
  have hfinW : Module.finrank ℝ W =
      baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n := by
    rw [finrank_span_eq_card (orthonormal_detailFun S n).linearIndependent, Fintype.card_fin]
  have hfinSup : Module.finrank ℝ ↥(V ⊔ W) = Module.finrank ℝ V' := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hinf, finrank_bot, add_zero] at hadd
    rw [hadd, S.finrank_mraSubmodule n, hfinW, S.finrank_mraSubmodule (n + 1)]
    have hM1 : 1 ≤ 2 ^ S.refinementExp := Nat.one_le_pow _ _ (by norm_num)
    have hsucc := cumDim_succ (R := baseRankVal S) (E := m + 1) hM1 n
    simpa [cumDim_def, baseRankVal, dimBubble] using hsucc.symm
  exact Submodule.eq_of_le_of_finrank_eq hle hfinSup

private lemma mraSubmodule_le_span_combinedLp (n : ℕ) :
    S.mraSubmodule n ≤ Submodule.span ℝ (Set.range (combinedLp S)) := by
  induction n with
  | zero =>
    rw [← S.span_coarseBasis, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl k, rfl⟩
  | succ n ih =>
    rw [← mraSubmodule_sup_span_detailFun S n]
    refine sup_le ih ?_
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr ⟨n, l⟩, rfl⟩

private lemma orthogonal_span_combinedLp_eq_bot :
    (Submodule.span ℝ (Set.range (combinedLp S)))ᗮ = ⊥ := by
  have hle : (⨆ n : ℕ, S.mraSubmodule n) ≤ Submodule.span ℝ (Set.range (combinedLp S)) :=
    iSup_le (mraSubmodule_le_span_combinedLp S)
  have htop : (Submodule.span ℝ (Set.range (combinedLp S))).topologicalClosure = ⊤ := by
    refine top_unique ?_
    rw [← S.dense_iSup_mraSubmodule]
    exact Submodule.topologicalClosure_mono hle
  rw [eq_bot_iff]
  intro v hv
  have hcl : v ∈ (Submodule.span ℝ (Set.range (combinedLp S))).topologicalClosure := by
    rw [htop]; trivial
  have hzero : ⟪v, v⟫_ℝ = 0 := by
    have hclosed : IsClosed {u : Lp ℝ 2 unitIccComapMeasure | ⟪u, v⟫_ℝ = 0} :=
      isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hsub : (Submodule.span ℝ (Set.range (combinedLp S)) : Set (Lp ℝ 2 unitIccComapMeasure)) ⊆
        {u : Lp ℝ 2 unitIccComapMeasure | ⟪u, v⟫_ℝ = 0} := fun u hu ↦
      Submodule.inner_right_of_mem_orthogonal hu hv
    exact closure_minimal hsub hclosed hcl
  exact inner_self_eq_zero.mp hzero

private def upperConstVal : ℝ :=
  1 + (∑ i : Fin (m + 1), ‖S.protoLeft i‖) + (∑ i : Fin (m + 1), ‖S.protoRight i‖) +
    (∑ i : Fin (2 * (m + 1)), ‖S.protoMid i‖) + (∑ i : Fin (dimInt S), ‖S.protoInt i‖)

private lemma one_le_upperConstVal : (1 : ℝ) ≤ upperConstVal S := by
  unfold upperConstVal
  have h1 : 0 ≤ ∑ i : Fin (m + 1), ‖S.protoLeft i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∑ i : Fin (m + 1), ‖S.protoRight i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h3 : 0 ≤ ∑ i : Fin (2 * (m + 1)), ‖S.protoMid i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h4 : 0 ≤ ∑ i : Fin (dimInt S), ‖S.protoInt i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

private lemma norm_detailTagFun_bounds (n : ℕ) (t : DetailTag S n) :
    1 * ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) ≤ ‖detailTagFun S n t‖ ∧
      ‖detailTagFun S n t‖ ≤
        upperConstVal S * ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) := by
  have hscale : 0 ≤ ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) :=
    Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  have hsumL : 0 ≤ ∑ i : Fin (m + 1), ‖S.protoLeft i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsumR : 0 ≤ ∑ i : Fin (m + 1), ‖S.protoRight i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsumM : 0 ≤ ∑ i : Fin (2 * (m + 1)), ‖S.protoMid i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsumI : 0 ≤ ∑ i : Fin (dimInt S), ‖S.protoInt i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases t with (i | i) | (⟨k, i⟩ | ⟨k, i⟩)
  · have hlo : (1 : ℝ) ≤ ‖S.protoLeft i‖ :=
      le_of_eq_of_le (S.orthonormal_protoLeft.1 i).symm
        (norm_toLp_unitIccComapMeasure_le_norm (S.protoLeft i))
    have hhi : ‖S.protoLeft i‖ ≤ upperConstVal S := by
      have hle := Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ ‖S.protoLeft j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      unfold upperConstVal; linarith
    simp only [detailTagFun, S.norm_cellDilate]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlo : (1 : ℝ) ≤ ‖S.protoRight i‖ :=
      le_of_eq_of_le (S.orthonormal_protoRight.1 i).symm
        (norm_toLp_unitIccComapMeasure_le_norm (S.protoRight i))
    have hhi : ‖S.protoRight i‖ ≤ upperConstVal S := by
      have hle := Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ ‖S.protoRight j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      unfold upperConstVal; linarith
    simp only [detailTagFun, S.norm_cellDilate]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlo : (1 : ℝ) ≤ ‖S.protoMid i‖ :=
      le_of_eq_of_le (S.orthonormal_protoMid.1 i).symm
        (norm_toLp_unitIccComapMeasure_le_norm (S.protoMid i))
    have hhi : ‖S.protoMid i‖ ≤ upperConstVal S := by
      have hle := Finset.single_le_sum (f := fun j : Fin (2 * (m + 1)) ↦ ‖S.protoMid j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      unfold upperConstVal; linarith
    simp only [detailTagFun, S.norm_midKnotDilate]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlo : (1 : ℝ) ≤ ‖S.protoInt i‖ :=
      le_of_eq_of_le (S.orthonormal_protoInt.1 i).symm
        (norm_toLp_unitIccComapMeasure_le_norm (S.protoInt i))
    have hhi : ‖S.protoInt i‖ ≤ upperConstVal S := by
      have hle := Finset.single_le_sum (f := fun j : Fin (dimInt S) ↦ ‖S.protoInt j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      unfold upperConstVal; linarith
    simp only [detailTagFun, S.norm_cellDilate]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma vanishing_moment_detailFun (n : ℕ)
    (l : Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n))
    (d : ℕ) (hd : d ≤ m) :
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ d * detailFun S n l x ∂unitIccComapMeasure = 0 := by
  let p : Polynomial ℝ := Polynomial.X ^ d
  have hp : p.natDegree ≤ 2 * m + 1 := by
    calc
      p.natDegree ≤ d := Polynomial.natDegree_X_pow_le d
      _ ≤ 2 * m + 1 := by omega
  let f_p : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ), p.continuous.comp continuous_subtype_val⟩
  have hf_mem : f_p.toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule n :=
    S.poly_mem_mraSubmodule n hp
  have horth : ⟪f_p.toLp 2 unitIccComapMeasure ℝ,
      (detailFun S n l).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact detailFun_orth_mraSubmodule S n l _ hf_mem
  rw [inner_toLp_unitIccComapMeasure] at horth
  simpa [f_p, p] using horth

private lemma card_finset_fin_le_two {N : ℕ} {s : Finset (Fin N)}
    (h : ∀ a ∈ s, ∀ b ∈ s, b.1 ≤ a.1 + 1) : s.card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · set m₀ := s.min' hs
    have hm₀ : m₀ ∈ s := Finset.min'_mem s hs
    have hsub : s.image Fin.val ⊆ {m₀.1, m₀.1 + 1} := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      have h1 : m₀.1 ≤ k.1 := Finset.min'_le s k hk
      have h2 : k.1 ≤ m₀.1 + 1 := h m₀ hm₀ k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc
      s.card = (s.image Fin.val).card := (Finset.card_image_of_injective s Fin.val_injective).symm
      _ ≤ ({m₀.1, m₀.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

private lemma ncard_support_detailFun_le (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    {l : Fin (baseRankVal S * (2 ^ S.refinementExp - 1) * (2 ^ S.refinementExp) ^ n) |
      detailFun S n l x ≠ 0}.ncard ≤ 6 * (m + 1) + 2 * dimInt S := by
  classical
  have hncard : {l | detailFun S n l x ≠ 0}.ncard =
      ∑ t : DetailTag S n, if detailTagFun S n t x ≠ 0 then 1 else 0 := by
    have hset : {l | detailFun S n l x ≠ 0} =
        ↑(Finset.univ.filter fun l ↦ detailFun S n l x ≠ 0) := by
      ext l; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    exact Fintype.sum_equiv (detailIndexEquiv S n) _ _ fun _ ↦ rfl
  rw [hncard]
  simp only [DetailTag, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL : (∑ i : Fin (m + 1),
      if detailTagFun S n (Sum.inl (Sum.inl i)) x ≠ 0 then 1 else 0) ≤ m + 1 := by
    calc
      (∑ i : Fin (m + 1), if detailTagFun S n (Sum.inl (Sum.inl i)) x ≠ 0 then 1 else 0)
          ≤ ∑ _i : Fin (m + 1), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = m + 1 := by simp
  have hR : (∑ i : Fin (m + 1),
      if detailTagFun S n (Sum.inl (Sum.inr i)) x ≠ 0 then 1 else 0) ≤ m + 1 := by
    calc
      (∑ i : Fin (m + 1), if detailTagFun S n (Sum.inl (Sum.inr i)) x ≠ 0 then 1 else 0)
          ≤ ∑ _i : Fin (m + 1), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = m + 1 := by simp
  have hMid : (∑ k : Fin (2 ^ (S.refinementExp * n) - 1), ∑ i : Fin (2 * (m + 1)),
      if detailTagFun S n (Sum.inr (Sum.inl (k, i))) x ≠ 0 then 1 else 0) ≤
      2 * (2 * (m + 1)) := by
    let Smid : Finset (Fin (2 ^ (S.refinementExp * n) - 1)) :=
      Finset.univ.filter fun k ↦ (x : ℝ) ∈
        Set.Icc ((((k.1 + 1 : ℕ) : ℝ) - 1 / 2) * S.dyadicStep n)
          ((((k.1 + 1 : ℕ) : ℝ) + 1 / 2) * S.dyadicStep n)
    have hSmid : Smid.card ≤ 2 := by
      refine card_finset_fin_le_two fun k₁ hk₁ k₂ hk₂ ↦ ?_
      simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hk₁ hk₂
      by_contra hlt
      push Not at hlt
      have hcast : (k₁.1 : ℝ) + 2 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have hpos : 0 < S.dyadicStep n := S.dyadicStep_pos n
      have hgap : ((((k₁.1 + 1 : ℕ) : ℝ) + 1 / 2) * S.dyadicStep n) <
          ((((k₂.1 + 1 : ℕ) : ℝ) - 1 / 2) * S.dyadicStep n) := by
        apply mul_lt_mul_of_pos_right _ hpos
        push_cast; linarith
      linarith [hk₁.2, hk₂.1]
    have hbound : ∀ k : Fin (2 ^ (S.refinementExp * n) - 1),
        (∑ i : Fin (2 * (m + 1)),
          if detailTagFun S n (Sum.inr (Sum.inl (k, i))) x ≠ 0 then 1 else 0) ≤
          if k ∈ Smid then 2 * (m + 1) else 0 := by
      intro k
      by_cases hk : k ∈ Smid
      · simp only [hk, ↓reduceIte]
        calc
          (∑ i : Fin (2 * (m + 1)),
              if detailTagFun S n (Sum.inr (Sum.inl (k, i))) x ≠ 0 then 1 else 0)
              ≤ ∑ _i : Fin (2 * (m + 1)), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
          _ = 2 * (m + 1) := by simp
      · simp only [hk, ↓reduceIte]
        have hx : (x : ℝ) ∉ Set.Icc ((((k.1 + 1 : ℕ) : ℝ) - 1 / 2) * S.dyadicStep n)
            ((((k.1 + 1 : ℕ) : ℝ) + 1 / 2) * S.dyadicStep n) := by
          simpa [Smid] using hk
        refine Nat.le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
        have hzero : detailTagFun S n (Sum.inr (Sum.inl (k, i))) x = 0 :=
          S.midKnotDilate_apply_of_not_mem n (k.1 + 1) (Nat.succ_pos k.1)
            (by have := k.2; omega) (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i) x hx
        simp [hzero]
    calc
      (∑ k : Fin (2 ^ (S.refinementExp * n) - 1), ∑ i : Fin (2 * (m + 1)),
          if detailTagFun S n (Sum.inr (Sum.inl (k, i))) x ≠ 0 then 1 else 0)
          ≤ ∑ k : Fin (2 ^ (S.refinementExp * n) - 1),
              if k ∈ Smid then 2 * (m + 1) else 0 := Finset.sum_le_sum fun k _ ↦ hbound k
      _ = Smid.card * (2 * (m + 1)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (2 * (m + 1)) := Nat.mul_le_mul_right _ hSmid
  have hInt : (∑ k : Fin (2 ^ (S.refinementExp * n)), ∑ i : Fin (dimInt S),
      if detailTagFun S n (Sum.inr (Sum.inr (k, i))) x ≠ 0 then 1 else 0) ≤
      2 * dimInt S := by
    let Sint : Finset (Fin (2 ^ (S.refinementExp * n))) :=
      Finset.univ.filter fun k ↦ (x : ℝ) ∈
        Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)
    have hSint : Sint.card ≤ 2 := by
      refine card_finset_fin_le_two fun k₁ hk₁ k₂ hk₂ ↦ ?_
      simp only [Sint, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hk₁ hk₂
      by_contra hlt
      push Not at hlt
      have hcast : (k₁.1 : ℝ) + 2 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have hpos : 0 < S.dyadicStep n := S.dyadicStep_pos n
      have hgap : (((k₁.1 : ℝ) + 1) * S.dyadicStep n) < ((k₂.1 : ℝ) * S.dyadicStep n) :=
        mul_lt_mul_of_pos_right (by linarith) hpos
      linarith [hk₁.2, hk₂.1]
    have hbound : ∀ k : Fin (2 ^ (S.refinementExp * n)),
        (∑ i : Fin (dimInt S),
          if detailTagFun S n (Sum.inr (Sum.inr (k, i))) x ≠ 0 then 1 else 0) ≤
          if k ∈ Sint then dimInt S else 0 := by
      intro k
      by_cases hk : k ∈ Sint
      · simp only [hk, ↓reduceIte]
        calc
          (∑ i : Fin (dimInt S),
              if detailTagFun S n (Sum.inr (Sum.inr (k, i))) x ≠ 0 then 1 else 0)
              ≤ ∑ _i : Fin (dimInt S), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
          _ = dimInt S := by simp
      · simp only [hk, ↓reduceIte]
        have hx : (x : ℝ) ∉ Set.Icc ((k.1 : ℝ) * S.dyadicStep n)
            (((k.1 : ℝ) + 1) * S.dyadicStep n) := by
          simpa [Sint] using hk
        refine Nat.le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
        have hzero : detailTagFun S n (Sum.inr (Sum.inr (k, i))) x = 0 :=
          S.cellDilate_apply_of_not_mem n k (S.protoInt i)
            (Or.inr (S.protoInt_zero i)) (Or.inr (S.protoInt_one i)) x hx
        simp [hzero]
    calc
      (∑ k : Fin (2 ^ (S.refinementExp * n)), ∑ i : Fin (dimInt S),
          if detailTagFun S n (Sum.inr (Sum.inr (k, i))) x ≠ 0 then 1 else 0)
          ≤ ∑ k : Fin (2 ^ (S.refinementExp * n)),
              if k ∈ Sint then dimInt S else 0 := Finset.sum_le_sum fun k _ ↦ hbound k
      _ = Sint.card * dimInt S := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * dimInt S := Nat.mul_le_mul_right _ hSint
  omega

/-- Construct a `MultiresolutionLevelBasis m` from an orthogonal Hermite spline seed `S`. -/
def hermiteMultiwaveletLevelBasis : MultiresolutionLevelBasis m where
  refinementExp := S.refinementExp
  two_le_refinementExp := S.two_le_refinementExp
  baseRank := baseRankVal S
  one_le_baseRank := by dsimp only [baseRankVal]; omega
  extraDim := m + 1
  extraDim_le_baseRank := Nat.le_add_left (m + 1) (dimBubble S)
  coarse := S.coarseBasis
  detail := detailFun S
  lowerConst := 1
  upperConst := upperConstVal S
  lowerConst_pos := one_pos
  lowerConst_le_upperConst := one_le_upperConstVal S
  levelOverlap := 6 * (m + 1) + 2 * dimInt S
  one_le_levelOverlap := by omega
  contDiffOn_coarse := S.contDiffOn_coarseBasis
  contDiffOn_detail := fun n l ↦ contDiffOn_detailTagFun S n (detailIndexEquiv S n l)
  hilbertBasis :=
    HilbertBasis.mkOfOrthogonalEqBot (orthonormal_combinedLp S)
      (orthogonal_span_combinedLp_eq_bot S)
  hilbertBasis_inl := fun k ↦ by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl
  hilbertBasis_inr := fun n l ↦ by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl
  vanishing_moment := vanishing_moment_detailFun S
  norm_lower := fun n l ↦ (norm_detailTagFun_bounds S n (detailIndexEquiv S n l)).1
  norm_upper := fun n l ↦ (norm_detailTagFun_bounds S n (detailIndexEquiv S n l)).2
  ncard_support_le := ncard_support_detailFun_le S

/-- Refinement exponent of `hermiteMultiwaveletLevelBasis S`. -/
@[simp]
theorem refinementExp_hermiteMultiwaveletLevelBasis :
    (hermiteMultiwaveletLevelBasis S).refinementExp = S.refinementExp := by rfl

/-- Base rank of `hermiteMultiwaveletLevelBasis S`. -/
@[simp]
theorem baseRank_hermiteMultiwaveletLevelBasis :
    (hermiteMultiwaveletLevelBasis S).baseRank = Module.finrank ℝ S.bubbleSubmodule + (m + 1) := by
  rfl

/-- Extra boundary dimension of `hermiteMultiwaveletLevelBasis S`. -/
@[simp]
theorem extraDim_hermiteMultiwaveletLevelBasis :
    (hermiteMultiwaveletLevelBasis S).extraDim = m + 1 := by rfl

/-- Lower uniform-norm scaling constant of `hermiteMultiwaveletLevelBasis S`. -/
@[simp]
theorem lowerConst_hermiteMultiwaveletLevelBasis :
    (hermiteMultiwaveletLevelBasis S).lowerConst = 1 := by rfl

/-- Per-level pointwise support overlap bound of `hermiteMultiwaveletLevelBasis S`. -/
@[simp]
theorem levelOverlap_hermiteMultiwaveletLevelBasis :
    (hermiteMultiwaveletLevelBasis S).levelOverlap =
      6 * (m + 1) +
        2 * ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
          (2 ^ S.refinementExp - 3) * (m + 1)) := by rfl

end Assembly

/-- For every smoothness order `m : ℕ`, there exists a `C^m([0, 1])` boundary-adapted
multiresolution level basis of `L^2([0, 1])`. -/
theorem exists_hermiteMultiwaveletLevelBasis (m : ℕ) :
    Nonempty (MultiresolutionLevelBasis m) :=
  let ⟨S⟩ := exists_orthogonalSplineSeed m
  ⟨hermiteMultiwaveletLevelBasis S⟩

/-- For every smoothness order `m : ℕ`, there exists a `C^m([0, 1])` boundary-adapted
dyadic multiresolution wavelet basis `BoundaryWaveletMRA m` on `[0, 1]`. -/
theorem exists_hermiteBoundaryWaveletMRA (m : ℕ) :
    Nonempty (BoundaryWaveletMRA m) :=
  let ⟨L⟩ := exists_hermiteMultiwaveletLevelBasis m
  ⟨boundaryWaveletMRAOfMultiresolutionLevels L⟩

end PaperLib.MeasureTheory
