/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SectorialPhase.CourantFischer

/-!
# Sectorial Phase-Sum Extrema and `Fin 2` Sharpness Examples

Ky Fan-type top-$k$ supremum and bottom-$k$ infimum formulas (with isometric attainment) for sums
of ordered congruence phases over full-column-rank compressions $C^H A C$ and isometric
compressions $U^H A U$, together with concrete `Fin 2` counterexamples and branch-cut sharpness
examples:

1. **Monotonic-index isometric realization and half-plane phase-sum extrema**:
   `Matrix.exists_isometry_sectorialPhaseIn_eq_of_mono_emb`, top-$|m|$ and bottom-$|m|$
   attainment (`Matrix.exists_isometry_sum_sectorialPhaseIn_eq_top`,
   `Matrix.exists_isometry_sum_sectorialPhaseIn_eq_bot`), and `sSup`/`sInf` phase-sum formulas
   over both `C.rank = Fintype.card m` and `Uᴴ * U = 1`
   (`Matrix.sSup_sum_sectorialPhaseIn_of_rank_eq`,
   `Matrix.sSup_sum_sectorialPhaseIn_of_isometry`,
   `Matrix.sInf_sum_sectorialPhaseIn_of_rank_eq`,
   `Matrix.sInf_sum_sectorialPhaseIn_of_isometry`).
2. **Canonical phase-sum extrema and `Fin k` specializations**:
   canonical-branch isometric realization `Matrix.exists_isometry_sectorialPhase_eq_of_mono_emb`,
   top-$|m|$ and bottom-$|m|$ attainment and `sSup`/`sInf` formulas over full-column-rank
   matrices and isometries (`Matrix.exists_isometry_sum_sectorialPhase_eq_top`,
   `Matrix.exists_isometry_sum_sectorialPhase_eq_bot`,
   `Matrix.sSup_sum_sectorialPhase_of_rank_eq`, `Matrix.sSup_sum_sectorialPhase_of_isometry`,
   `Matrix.sInf_sum_sectorialPhase_of_rank_eq`, `Matrix.sInf_sum_sectorialPhase_of_isometry`),
   and `Fin k` specializations (`Matrix.sSup_sum_sectorialPhaseIn_fin_eq`,
   `Matrix.sInf_sum_sectorialPhaseIn_fin_eq`, `Matrix.sSup_sum_sectorialPhase_fin_eq`,
   `Matrix.sSup_sum_sectorialPhase_fin_of_isometry`, `Matrix.sInf_sum_sectorialPhase_fin_eq`,
   `Matrix.sInf_sum_sectorialPhase_fin_of_isometry`,
   `Matrix.exists_isometry_sum_sectorialPhase_fin_eq_top`,
   `Matrix.exists_isometry_sum_sectorialPhase_fin_eq_bot`).
3. **Concrete `Fin 2` counterexamples and sharpness examples**:
   non-normal sectorial matrix with strict compression phase interlacing
   (`Matrix.sectorialPhase_nonNormal_fin_two_witness`), invertible unit-modulus diagonal matrix
   failing sectoriality (`Matrix.not_isSectorial_unitary_diag_fin_two_witness`), and principal
   branch-cut compression sharpness (`Matrix.branch_cut_compression_sharpness_fin_two_witness`).

## Main declarations

- `Matrix.exists_isometry_sectorialPhaseIn_eq_of_mono_emb`,
  `Matrix.exists_isometry_sum_sectorialPhaseIn_eq_top`,
  `Matrix.exists_isometry_sum_sectorialPhaseIn_eq_bot`,
  `Matrix.sSup_sum_sectorialPhaseIn_of_rank_eq`,
  `Matrix.sSup_sum_sectorialPhaseIn_of_isometry`,
  `Matrix.sInf_sum_sectorialPhaseIn_of_rank_eq`,
  `Matrix.sInf_sum_sectorialPhaseIn_of_isometry`.
- `Matrix.exists_isometry_sectorialPhase_eq_of_mono_emb`,
  `Matrix.exists_isometry_sum_sectorialPhase_eq_top`,
  `Matrix.exists_isometry_sum_sectorialPhase_eq_bot`,
  `Matrix.sSup_sum_sectorialPhase_of_rank_eq`,
  `Matrix.sSup_sum_sectorialPhase_of_isometry`,
  `Matrix.sInf_sum_sectorialPhase_of_rank_eq`,
  `Matrix.sInf_sum_sectorialPhase_of_isometry`,
  `Matrix.sSup_sum_sectorialPhaseIn_fin_eq`, `Matrix.sInf_sum_sectorialPhaseIn_fin_eq`,
  `Matrix.sSup_sum_sectorialPhase_fin_eq`, `Matrix.sSup_sum_sectorialPhase_fin_of_isometry`,
  `Matrix.sInf_sum_sectorialPhase_fin_eq`, `Matrix.sInf_sum_sectorialPhase_fin_of_isometry`,
  `Matrix.exists_isometry_sum_sectorialPhase_fin_eq_top`,
  `Matrix.exists_isometry_sum_sectorialPhase_fin_eq_bot`.
- `Matrix.sectorialPhase_nonNormal_fin_two_witness`,
  `Matrix.not_isSectorial_unitary_diag_fin_two_witness`,
  `Matrix.branch_cut_compression_sharpness_fin_two_witness`.
-/

public section

noncomputable section

open Complex Matrix Set

namespace Matrix

/-! ### 1. Monotonic-Index Isometric Realization and Half-Plane Phase-Sum Extrema -/

section HalfPlanePhaseExtrema

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def botEmb {N k : ℕ} (hk : k ≤ N) : Fin k ↪ Fin N :=
  ⟨fun i ↦ ⟨i.1 + (N - k), by omega⟩, fun i j h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma botEmb_mono {N k : ℕ} (hk : k ≤ N) : Monotone (botEmb hk) :=
  fun _ _ hij ↦ Fin.le_def.mpr (Nat.add_le_add_right hij _)

omit [DecidableEq n] in
private lemma rank_sectorialPhaseIn_set_eq_isometry (c : ℝ) (A : Matrix n n ℂ)
    (F : (Fin (Fintype.card m) → ℝ) → ℝ) :
    {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      F (sectorialPhaseIn c (Cᴴ * A * C)) = r} =
    {r : ℝ | ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧
      F (sectorialPhaseIn c (Uᴴ * A * U)) = r} := by
  ext r
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨U, P, hU, hP, hCU⟩ := exists_isometry_mul_isUnit_of_rank_eq hC
    have hfac : Cᴴ * A * C = Pᴴ * (Uᴴ * A * U) * P := by
      conv_lhs => rw [hCU, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    exact ⟨U, hU, by rw [hfac, sectorialPhaseIn_conjTranspose_mul_mul c (Uᴴ * A * U) hP]⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, sectorial_rank_eq_card_of_mulVec_injective
      (sectorial_mulVec_injective_of_isometry hU), rfl⟩

omit [DecidableEq n] in
private lemma rank_sectorialPhase_set_eq_isometry (A : Matrix n n ℂ)
    (F : (Fin (Fintype.card m) → ℝ) → ℝ) :
    {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      F (sectorialPhase (Cᴴ * A * C)) = r} =
    {r : ℝ | ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧
      F (sectorialPhase (Uᴴ * A * U)) = r} := by
  ext r
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨U, P, hU, hP, hCU⟩ := exists_isometry_mul_isUnit_of_rank_eq hC
    have hfac : Cᴴ * A * C = Pᴴ * (Uᴴ * A * U) * P := by
      conv_lhs => rw [hCU, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    exact ⟨U, hU, by rw [hfac, sectorialPhase_conjTranspose_mul_mul (Uᴴ * A * U) hP]⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, sectorial_rank_eq_card_of_mulVec_injective
      (sectorial_mulVec_injective_of_isometry hU), rfl⟩

/-- Given `IsInHalfPlane c A` and any monotone index embedding
`f : Fin (Fintype.card m) ↪ Fin (Fintype.card n)`, there exists an isometry `U : Matrix n m ℂ`
(`Uᴴ * U = 1`, `U.rank = Fintype.card m`) whose compression phases realize
`sectorialPhaseIn c A ∘ f`. -/
theorem exists_isometry_sectorialPhaseIn_eq_of_mono_emb {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (f : Fin (Fintype.card m) ↪ Fin (Fintype.card n))
    (hf_mono : Monotone f) :
    ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧ U.rank = Fintype.card m ∧
      ∀ i : Fin (Fintype.card m),
        sectorialPhaseIn c (Uᴴ * A * U) i = sectorialPhaseIn c A (f i) := by
  obtain ⟨Q, hQ, hAQ⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc
  let eN := Fintype.equivFin n
  let eM := Fintype.equivFin m
  let gEmb : m ↪ n := eM.toEmbedding.trans (f.trans eN.symm.toEmbedding)
  let J : Matrix n m ℂ := Matrix.of fun a b ↦ if a = gEmb b then 1 else 0
  have hJ_quad : ∀ g : n → ℂ, Jᴴ * diagonal g * J = diagonal (fun b : m ↦ g (gEmb b)) :=
    sectorial_embMatrix_conjTranspose_diagonal_mul gEmb
  have hJhJ : Jᴴ * J = 1 := by simpa [J, diagonal_one] using hJ_quad (fun _ ↦ 1)
  let X : Matrix n m ℂ := Q⁻¹ * J
  have hX_rank : X.rank = Fintype.card m := by
    refine sectorial_rank_eq_card_of_mulVec_injective ?_
    rw [mulVecLin_mul]
    exact (sectorial_mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr hQ)).comp
      (sectorial_mulVec_injective_of_isometry hJhJ)
  have hXAX : Xᴴ * A * X = 1ᴴ * diagonal (fun b : m ↦
      Complex.exp (Complex.I * sectorialPhaseIn c A (f (eM b)))) * 1 := by
    have hmid_eq : (Q⁻¹)ᴴ * A * Q⁻¹ =
        diagonal (fun a ↦ Complex.exp (Complex.I * sectorialPhaseIn c A (eN a))) := by
      conv_lhs => rw [hAQ]
      exact sectorial_conjTranspose_mul_mul_inv_eq hQ
    calc Xᴴ * A * X = Jᴴ * ((Q⁻¹)ᴴ * A * Q⁻¹) * J := by
          simp only [X, conjTranspose_mul, Matrix.mul_assoc]
      _ = diagonal (fun b : m ↦ Complex.exp (Complex.I * sectorialPhaseIn c A (f (eM b)))) := by
          rw [hmid_eq, hJ_quad]; simp [gEmb, eN]
      _ = 1ᴴ * diagonal (fun b : m ↦
          Complex.exp (Complex.I * sectorialPhaseIn c A (f (eM b)))) * 1 := by
          rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hX_phase : sectorialPhaseIn c (Xᴴ * A * X) = fun i ↦ sectorialPhaseIn c A (f i) :=
    sectorialPhaseIn_eq_of_decomp (hc.conjTranspose_mul_mul_of_rank_eq hX_rank)
      (fun _ _ hij ↦ sectorialPhaseIn_antitone c A (hf_mono hij))
      (fun i ↦ sectorialPhaseIn_mem_Ioo hc (f i)) isUnit_one hXAX
  obtain ⟨U, P, hU, hP, hXU⟩ := exists_isometry_mul_isUnit_of_rank_eq hX_rank
  have hU_rank : U.rank = Fintype.card m :=
    sectorial_rank_eq_card_of_mulVec_injective (sectorial_mulVec_injective_of_isometry hU)
  have hU_phase : sectorialPhaseIn c (Uᴴ * A * U) = sectorialPhaseIn c (Xᴴ * A * X) := by
    have h1 : Xᴴ * A * X = Pᴴ * (Uᴴ * A * U) * P := by
      conv_lhs => rw [hXU, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, sectorialPhaseIn_conjTranspose_mul_mul c (Uᴴ * A * U) hP]
  exact ⟨U, hU, hU_rank, fun i ↦ by rw [hU_phase, hX_phase]⟩

/-- Isometric attainment of the top-$|m|$ half-plane phase sum. -/
theorem exists_isometry_sum_sectorialPhaseIn_eq_top {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hm : Fintype.card m ≤ Fintype.card n) :
    ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧ U.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Uᴴ * A * U) i) =
        ∑ i : Fin (Fintype.card m), sectorialPhaseIn c A (Fin.castLE hm i) := by
  obtain ⟨U, hU, hUrk, hUph⟩ :=
    exists_isometry_sectorialPhaseIn_eq_of_mono_emb hc (Fin.castLEEmb hm) (fun _ _ h ↦ h)
  exact ⟨U, hU, hUrk, Finset.sum_congr rfl fun i _ ↦ hUph i⟩

/-- Isometric attainment of the bottom-$|m|$ half-plane phase sum. -/
theorem exists_isometry_sum_sectorialPhaseIn_eq_bot {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hm : Fintype.card m ≤ Fintype.card n) :
    ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧ U.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Uᴴ * A * U) i) =
        ∑ i : Fin (Fintype.card m),
          sectorialPhaseIn c A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
  obtain ⟨U, hU, hUrk, hUph⟩ :=
    exists_isometry_sectorialPhaseIn_eq_of_mono_emb hc (botEmb hm) (botEmb_mono hm)
  exact ⟨U, hU, hUrk, Finset.sum_congr rfl fun i _ ↦ hUph i⟩

/-- **Top-$|m|$ half-plane phase-sum supremum** over full-column-rank matrices
`C : Matrix n m ℂ` (`C.rank = Fintype.card m`). -/
theorem sSup_sum_sectorialPhaseIn_of_rank_eq {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hm : Fintype.card m ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Cᴴ * A * C) i) = r} =
      ∑ i : Fin (Fintype.card m), sectorialPhaseIn c A (Fin.castLE hm i) := by
  obtain ⟨U, _, hUrk, hUsum⟩ := exists_isometry_sum_sectorialPhaseIn_eq_top hc hm
  have hmem : (∑ i : Fin (Fintype.card m), sectorialPhaseIn c A (Fin.castLE hm i)) ∈
      {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
        (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Cᴴ * A * C) i) = r} :=
    ⟨U, hUrk, hUsum⟩
  have hupper : ∀ r ∈ {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Cᴴ * A * C) i) = r},
      r ≤ ∑ i : Fin (Fintype.card m), sectorialPhaseIn c A (Fin.castLE hm i) := by
    rintro r ⟨C, hC, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦ (sectorialPhaseIn_congruence_interlacing hc hC i).2
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- **Top-$|m|$ half-plane phase-sum supremum** over isometries `U : Matrix n m ℂ`
(`Uᴴ * U = 1`). -/
theorem sSup_sum_sectorialPhaseIn_of_isometry {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hm : Fintype.card m ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Uᴴ * A * U) i) = r} =
      ∑ i : Fin (Fintype.card m), sectorialPhaseIn c A (Fin.castLE hm i) := by
  rw [← rank_sectorialPhaseIn_set_eq_isometry c A (fun φ ↦ ∑ i, φ i)]
  exact sSup_sum_sectorialPhaseIn_of_rank_eq hc hm

/-- **Bottom-$|m|$ half-plane phase-sum infimum** over full-column-rank matrices
`C : Matrix n m ℂ` (`C.rank = Fintype.card m`). -/
theorem sInf_sum_sectorialPhaseIn_of_rank_eq {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hm : Fintype.card m ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Cᴴ * A * C) i) = r} =
      ∑ i : Fin (Fintype.card m),
        sectorialPhaseIn c A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
  obtain ⟨U, _, hUrk, hUsum⟩ := exists_isometry_sum_sectorialPhaseIn_eq_bot hc hm
  have hmem :
      (∑ i : Fin (Fintype.card m),
        sectorialPhaseIn c A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩) ∈
      {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
        (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Cᴴ * A * C) i) = r} :=
    ⟨U, hUrk, hUsum⟩
  have hlower : ∀ r ∈ {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Cᴴ * A * C) i) = r},
      (∑ i : Fin (Fintype.card m),
        sectorialPhaseIn c A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩) ≤ r := by
    rintro r ⟨C, hC, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlow := (sectorialPhaseIn_congruence_interlacing hc hC i).1
    have hidx : (⟨i.1 + Fintype.card n - Fintype.card m,
        by have := i.2; omega⟩ : Fin (Fintype.card n)) =
        ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
      ext; exact Nat.add_sub_assoc hm i.1
    rwa [hidx] at hlow
  exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

/-- **Bottom-$|m|$ half-plane phase-sum infimum** over isometries `U : Matrix n m ℂ`
(`Uᴴ * U = 1`). -/
theorem sInf_sum_sectorialPhaseIn_of_isometry {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hm : Fintype.card m ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin (Fintype.card m), sectorialPhaseIn c (Uᴴ * A * U) i) = r} =
      ∑ i : Fin (Fintype.card m),
        sectorialPhaseIn c A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
  rw [← rank_sectorialPhaseIn_set_eq_isometry c A (fun φ ↦ ∑ i, φ i)]
  exact sInf_sum_sectorialPhaseIn_of_rank_eq hc hm

end HalfPlanePhaseExtrema

/-! ### 2. Canonical Phase-Sum Extrema and `Fin k` Specializations -/

section CanonicalPhaseExtrema

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma rank_sectorialPhase_set_eq_in {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (F : (Fin (Fintype.card m) → ℝ) → ℝ) :
    {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      F (sectorialPhase (Cᴴ * A * C)) = r} =
    {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      F (sectorialPhaseIn (phaseCenter A) (Cᴴ * A * C)) = r} := by
  ext r
  constructor <;> rintro ⟨C, hC, rfl⟩ <;>
    exact ⟨C, hC, by rw [sectorialPhase_congruence_eq_sectorialPhaseIn hA hbranch hC]⟩

/-- When `-π < minPhase A` and `maxPhase A ≤ π`, any monotone index embedding
`f : Fin (Fintype.card m) ↪ Fin (Fintype.card n)` is realized on canonical phases by an isometry
`U : Matrix n m ℂ` (`Uᴴ * U = 1`, `U.rank = Fintype.card m`). -/
theorem exists_isometry_sectorialPhase_eq_of_mono_emb {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (f : Fin (Fintype.card m) ↪ Fin (Fintype.card n)) (hf_mono : Monotone f) :
    ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧ U.rank = Fintype.card m ∧
      ∀ i : Fin (Fintype.card m),
        sectorialPhase (Uᴴ * A * U) i = sectorialPhase A (f i) := by
  obtain ⟨U, hU, hUrk, hUph⟩ :=
    exists_isometry_sectorialPhaseIn_eq_of_mono_emb hA.isInHalfPlane_phaseCenter f hf_mono
  refine ⟨U, hU, hUrk, fun i ↦ ?_⟩
  rw [sectorialPhase_isometry_eq_sectorialPhaseIn hA hbranch hU, sectorialPhase_def]
  exact hUph i

/-- Isometric attainment of the top-$|m|$ canonical phase sum. -/
theorem exists_isometry_sum_sectorialPhase_eq_top {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hm : Fintype.card m ≤ Fintype.card n) :
    ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧ U.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhase (Uᴴ * A * U) i) =
        ∑ i : Fin (Fintype.card m), sectorialPhase A (Fin.castLE hm i) := by
  obtain ⟨U, hU, hUrk, hUph⟩ :=
    exists_isometry_sectorialPhase_eq_of_mono_emb hA hbranch (Fin.castLEEmb hm) (fun _ _ h ↦ h)
  exact ⟨U, hU, hUrk, Finset.sum_congr rfl fun i _ ↦ hUph i⟩

/-- Isometric attainment of the bottom-$|m|$ canonical phase sum. -/
theorem exists_isometry_sum_sectorialPhase_eq_bot {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hm : Fintype.card m ≤ Fintype.card n) :
    ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧ U.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhase (Uᴴ * A * U) i) =
        ∑ i : Fin (Fintype.card m),
          sectorialPhase A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
  obtain ⟨U, hU, hUrk, hUph⟩ :=
    exists_isometry_sectorialPhase_eq_of_mono_emb hA hbranch (botEmb hm) (botEmb_mono hm)
  exact ⟨U, hU, hUrk, Finset.sum_congr rfl fun i _ ↦ hUph i⟩

/-- **Top-$|m|$ canonical phase-sum supremum** over full-column-rank matrices
`C : Matrix n m ℂ` (`C.rank = Fintype.card m`). -/
theorem sSup_sum_sectorialPhase_of_rank_eq {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hm : Fintype.card m ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhase (Cᴴ * A * C) i) = r} =
      ∑ i : Fin (Fintype.card m), sectorialPhase A (Fin.castLE hm i) := by
  rw [rank_sectorialPhase_set_eq_in hA hbranch (fun φ ↦ ∑ i, φ i), sectorialPhase_def]
  exact sSup_sum_sectorialPhaseIn_of_rank_eq hA.isInHalfPlane_phaseCenter hm

/-- **Top-$|m|$ canonical phase-sum supremum** over isometries `U : Matrix n m ℂ` (`Uᴴ * U = 1`). -/
theorem sSup_sum_sectorialPhase_of_isometry {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hm : Fintype.card m ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin (Fintype.card m), sectorialPhase (Uᴴ * A * U) i) = r} =
      ∑ i : Fin (Fintype.card m), sectorialPhase A (Fin.castLE hm i) := by
  rw [← rank_sectorialPhase_set_eq_isometry A (fun φ ↦ ∑ i, φ i)]
  exact sSup_sum_sectorialPhase_of_rank_eq hA hbranch hm

/-- **Bottom-$|m|$ canonical phase-sum infimum** over full-column-rank matrices
`C : Matrix n m ℂ` (`C.rank = Fintype.card m`). -/
theorem sInf_sum_sectorialPhase_of_rank_eq {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hm : Fintype.card m ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ C : Matrix n m ℂ, C.rank = Fintype.card m ∧
      (∑ i : Fin (Fintype.card m), sectorialPhase (Cᴴ * A * C) i) = r} =
      ∑ i : Fin (Fintype.card m),
        sectorialPhase A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
  rw [rank_sectorialPhase_set_eq_in hA hbranch (fun φ ↦ ∑ i, φ i), sectorialPhase_def]
  exact sInf_sum_sectorialPhaseIn_of_rank_eq hA.isInHalfPlane_phaseCenter hm

/-- **Bottom-$|m|$ canonical phase-sum infimum** over isometries `U : Matrix n m ℂ`
(`Uᴴ * U = 1`). -/
theorem sInf_sum_sectorialPhase_of_isometry {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    (hm : Fintype.card m ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ U : Matrix n m ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin (Fintype.card m), sectorialPhase (Uᴴ * A * U) i) = r} =
      ∑ i : Fin (Fintype.card m),
        sectorialPhase A ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ := by
  rw [← rank_sectorialPhase_set_eq_isometry A (fun φ ↦ ∑ i, φ i)]
  exact sInf_sum_sectorialPhase_of_rank_eq hA hbranch hm

private lemma sum_fin_card_eq {k : ℕ} (g : Fin (Fintype.card (Fin k)) → ℝ) :
    (∑ i : Fin (Fintype.card (Fin k)), g i) =
      ∑ i : Fin k, g (Fin.cast (Fintype.card_fin k).symm i) :=
  ((finCongr (Fintype.card_fin k)).symm.sum_comp g).symm

/-- `Fin k` specialization of `Matrix.sSup_sum_sectorialPhaseIn_of_rank_eq`. -/
theorem sSup_sum_sectorialPhaseIn_fin_eq {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhaseIn c (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      ∑ i : Fin k, sectorialPhaseIn c A (Fin.castLE hk i) := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  have hset : {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhaseIn c (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = Fintype.card (Fin k) ∧
        (∑ i : Fin (Fintype.card (Fin k)), sectorialPhaseIn c (Cᴴ * A * C) i) = r} := by
    ext r; simp only [mem_ofPred_eq, Fintype.card_fin, sum_fin_card_eq]
  rw [hset, sSup_sum_sectorialPhaseIn_of_rank_eq hc hm, sum_fin_card_eq]; rfl

/-- `Fin k` specialization of `Matrix.sInf_sum_sectorialPhaseIn_of_rank_eq`. -/
theorem sInf_sum_sectorialPhaseIn_fin_eq {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhaseIn c (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      ∑ i : Fin k, sectorialPhaseIn c A ⟨i.1 + (Fintype.card n - k), by omega⟩ := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  have hset : {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhaseIn c (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = Fintype.card (Fin k) ∧
        (∑ i : Fin (Fintype.card (Fin k)), sectorialPhaseIn c (Cᴴ * A * C) i) = r} := by
    ext r; simp only [mem_ofPred_eq, Fintype.card_fin, sum_fin_card_eq]
  rw [hset, sInf_sum_sectorialPhaseIn_of_rank_eq hc hm, sum_fin_card_eq]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (sectorialPhaseIn c A) ?_
  ext; simp [Fintype.card_fin]

/-- `Fin k` specialization of `Matrix.sSup_sum_sectorialPhase_of_rank_eq`. -/
theorem sSup_sum_sectorialPhase_fin_eq {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhase (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      ∑ i : Fin k, sectorialPhase A (Fin.castLE hk i) := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  have hset : {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhase (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = Fintype.card (Fin k) ∧
        (∑ i : Fin (Fintype.card (Fin k)), sectorialPhase (Cᴴ * A * C) i) = r} := by
    ext r; simp only [mem_ofPred_eq, Fintype.card_fin, sum_fin_card_eq]
  rw [hset, sSup_sum_sectorialPhase_of_rank_eq hA hbranch hm, sum_fin_card_eq]; rfl

/-- `Fin k` specialization of `Matrix.sSup_sum_sectorialPhase_of_isometry`. -/
theorem sSup_sum_sectorialPhase_fin_of_isometry {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    sSup {r : ℝ | ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin k, sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      ∑ i : Fin k, sectorialPhase A (Fin.castLE hk i) := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  have hset : {r : ℝ | ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin k, sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      {r : ℝ | ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧
        (∑ i : Fin (Fintype.card (Fin k)), sectorialPhase (Uᴴ * A * U) i) = r} := by
    ext r; simp only [mem_ofPred_eq, sum_fin_card_eq]
  rw [hset, sSup_sum_sectorialPhase_of_isometry hA hbranch hm, sum_fin_card_eq]; rfl

/-- `Fin k` specialization of `Matrix.sInf_sum_sectorialPhase_of_rank_eq`. -/
theorem sInf_sum_sectorialPhase_fin_eq {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhase (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      ∑ i : Fin k, sectorialPhase A ⟨i.1 + (Fintype.card n - k), by omega⟩ := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  have hset : {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = k ∧
      (∑ i : Fin k, sectorialPhase (Cᴴ * A * C) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      {r : ℝ | ∃ C : Matrix n (Fin k) ℂ, C.rank = Fintype.card (Fin k) ∧
        (∑ i : Fin (Fintype.card (Fin k)), sectorialPhase (Cᴴ * A * C) i) = r} := by
    ext r; simp only [mem_ofPred_eq, Fintype.card_fin, sum_fin_card_eq]
  rw [hset, sInf_sum_sectorialPhase_of_rank_eq hA hbranch hm, sum_fin_card_eq]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (sectorialPhase A) ?_
  ext; simp [Fintype.card_fin]

/-- `Fin k` specialization of `Matrix.sInf_sum_sectorialPhase_of_isometry`. -/
theorem sInf_sum_sectorialPhase_fin_of_isometry {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    sInf {r : ℝ | ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin k, sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      ∑ i : Fin k, sectorialPhase A ⟨i.1 + (Fintype.card n - k), by omega⟩ := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  have hset : {r : ℝ | ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧
      (∑ i : Fin k, sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin k).symm i)) = r} =
      {r : ℝ | ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧
        (∑ i : Fin (Fintype.card (Fin k)), sectorialPhase (Uᴴ * A * U) i) = r} := by
    ext r; simp only [mem_ofPred_eq, sum_fin_card_eq]
  rw [hset, sInf_sum_sectorialPhase_of_isometry hA hbranch hm, sum_fin_card_eq]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (sectorialPhase A) ?_
  ext; simp [Fintype.card_fin]

/-- `Fin k` specialization of `Matrix.exists_isometry_sum_sectorialPhase_eq_top`. -/
theorem exists_isometry_sum_sectorialPhase_fin_eq_top {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧ U.rank = k ∧
      (∑ i : Fin k, sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin k).symm i)) =
        ∑ i : Fin k, sectorialPhase A (Fin.castLE hk i) := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  obtain ⟨U, hU, hUrk, hUsum⟩ := exists_isometry_sum_sectorialPhase_eq_top hA hbranch hm
  refine ⟨U, hU, hUrk.trans (Fintype.card_fin k), ?_⟩
  rw [← sum_fin_card_eq, hUsum, sum_fin_card_eq]; rfl

/-- `Fin k` specialization of `Matrix.exists_isometry_sum_sectorialPhase_eq_bot`. -/
theorem exists_isometry_sum_sectorialPhase_fin_eq_bot {A : Matrix n n ℂ} (hA : A.IsSectorial)
    (hbranch : -Real.pi < minPhase A ∧ maxPhase A ≤ Real.pi)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    ∃ U : Matrix n (Fin k) ℂ, Uᴴ * U = 1 ∧ U.rank = k ∧
      (∑ i : Fin k, sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin k).symm i)) =
        ∑ i : Fin k, sectorialPhase A ⟨i.1 + (Fintype.card n - k), by omega⟩ := by
  have hm : Fintype.card (Fin k) ≤ Fintype.card n := (Fintype.card_fin k).trans_le hk
  obtain ⟨U, hU, hUrk, hUsum⟩ := exists_isometry_sum_sectorialPhase_eq_bot hA hbranch hm
  refine ⟨U, hU, hUrk.trans (Fintype.card_fin k), ?_⟩
  rw [← sum_fin_card_eq, hUsum, sum_fin_card_eq]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (sectorialPhase A) ?_
  ext; simp [Fintype.card_fin]

end CanonicalPhaseExtrema

/-! ### 3. Concrete `Fin 2` Counterexamples and Branch-Cut Sharpness -/

section FinTwoExamples

private lemma fin2_cast_zero :
    (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 2))) =
      Fin.cast (Fintype.card_fin 2).symm 0 := by
  ext; simp

private lemma fin2_cast_last :
    (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 2))) =
      Fin.cast (Fintype.card_fin 2).symm 1 := by
  ext; simp [Fintype.card_fin]

/-- **Non-normal `Fin 2` sectorial matrix with strict compression interlacing**:
`A = Matrix.of ![![1, 1], ![1, 1 + I]]` is sectorial and non-normal with canonical phases
`![π / 2, 0]`, `phaseCenter A = π / 4`, and compression phase `π / 4` along
`U = Matrix.of ![![0], ![1]]`. -/
theorem sectorialPhase_nonNormal_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1 + Complex.I]]
    let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    A.IsSectorial ∧ ¬ IsStarNormal A ∧
      (∀ i : Fin 2, sectorialPhase A (Fin.cast (Fintype.card_fin 2).symm i) =
        (![Real.pi / 2, 0] : Fin 2 → ℝ) i) ∧
      phaseCenter A = Real.pi / 4 ∧
      Uᴴ * U = 1 ∧
      sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin 1).symm 0) = Real.pi / 4 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1 + Complex.I]]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
  let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
  have hQ : IsUnit Q := (isUnit_iff_isUnit_det Q).mpr (by rw [Matrix.det_fin_two]; norm_num [Q])
  let φ : Fin 2 → ℝ := ![Real.pi / 2, 0]
  have hφ_anti : Antitone φ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [φ, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij ⊢
    · exact le_rfl
    · positivity
    · exact absurd hij (by decide)
    · exact le_rfl
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  obtain ⟨P, hP, hP_diag⟩ := sectorial_exists_permMatrix_of_perm τ
  have hA_eq : A = (P * Q)ᴴ * diagonal (fun i ↦ Complex.exp (Complex.I * φ i)) * (P * Q) := by
    have hpi : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    have h1 : A = Qᴴ * diagonal (fun i ↦ Complex.exp (Complex.I * φ (τ i))) * Q := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Q, φ, τ, Matrix.mul_apply, conjTranspose_apply, diagonal_apply, hpi]
    rw [h1, hP_diag (fun i ↦ Complex.exp (Complex.I * φ (τ i)))]
    have hτ2 : (fun i ↦ Complex.exp (Complex.I * φ (τ (τ i)))) =
        fun i ↦ Complex.exp (Complex.I * φ i) := funext fun i ↦ by simp [τ]
    rw [hτ2, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hsec : ∀ i : Fin 2, sectorialPhase A (Fin.cast (Fintype.card_fin 2).symm i) = φ i :=
    sectorialPhase_eq_of_decomp_fin (hP.mul hQ) hφ_anti
      (fun hk ↦ by
        have h0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
        have h1 : (⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 2) = 1 := rfl
        rw [h0, h1]; simp [φ]; linarith [Real.pi_pos])
      (fun hk ↦ by
        have h0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
        have h1 : (⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 2) = 1 := rfl
        rw [h0, h1]; simp [φ]; constructor <;> linarith [Real.pi_pos]) hA_eq
  have hA_sec : A.IsSectorial :=
    (sectorial_isInHalfPlane_of_decomp (hP.mul hQ) (c := Real.pi / 4) (θ := φ)
      (fun i ↦ by fin_cases i <;> simp [φ] <;> constructor <;> linarith [Real.pi_pos])
      hA_eq).isSectorial
  have hnot_norm : ¬ IsStarNormal A := fun h ↦ by
    have hcomm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) h.star_comm_self
    simp [A, Matrix.mul_apply] at hcomm; norm_num at hcomm
  have hcenter : phaseCenter A = Real.pi / 4 := by
    rw [phaseCenter_eq_midpoint, maxPhase_eq_sectorialPhase_zero,
      minPhase_eq_sectorialPhase_last, fin2_cast_zero, fin2_cast_last, hsec 0, hsec 1]
    simp [φ]; ring
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply, conjTranspose_apply]
  have hUAU_sec :
      sectorialPhase (Uᴴ * A * U) (Fin.cast (Fintype.card_fin 1).symm 0) = Real.pi / 4 := by
    let R : Matrix (Fin 1) (Fin 1) ℂ := diagonal ![(Real.sqrt (Real.sqrt 2) : ℂ)]
    have hR : IsUnit R := (sectorial_isUnit_diagonal_iff _).mpr fun i ↦ by
      fin_cases i; exact Ne.isUnit (Complex.ofReal_ne_zero.mpr (by positivity))
    let ψ : Fin 1 → ℝ := fun _ ↦ Real.pi / 4
    have hUAU' : Uᴴ * A * U = Rᴴ * diagonal (fun j : Fin 1 ↦
        Complex.exp (Complex.I * ψ j)) * R := by
      ext i j; fin_cases i; fin_cases j
      simp only [U, A, R, ψ, of_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
        Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hexp : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
          ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt 2) = Real.sqrt 2 :=
        Real.mul_self_sqrt (Real.sqrt_nonneg 2)
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [hexp]; apply Complex.ext <;> simp <;> nlinarith
    exact sectorialPhase_eq_of_decomp_fin hR (fun _ _ _ ↦ le_rfl)
      (fun _ ↦ by simp [ψ, Real.pi_pos])
      (fun _ ↦ by simp [ψ]; constructor <;> linarith [Real.pi_pos]) hUAU' 0
  exact ⟨hA_sec, hnot_norm, hsec, hcenter, hU, hUAU_sec⟩

/-- **Invertible unit-modulus diagonal matrix that is not sectorial**:
`B = diagonal ![(1 : ℂ), -1]` is invertible with unit-modulus diagonal entries, yet
`¬ B.IsSectorial`. -/
theorem not_isSectorial_unitary_diag_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), -1]
    IsUnit B ∧ (∀ i, ‖B i i‖ = 1) ∧ ¬ B.IsSectorial := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), -1]
  refine ⟨(sectorial_isUnit_diagonal_iff _).mpr fun i ↦ by fin_cases i <;> simp,
    fun i ↦ by fin_cases i <;> simp, fun hB ↦ ?_⟩
  have h0 : star ![1, (1 : ℂ)] ⬝ᵥ B *ᵥ ![1, (1 : ℂ)] = 0 := by
    simp [B, dotProduct, mulVec_diagonal]
  exact isSectorial_iff_forall_dotProduct_ne_zero.mp hB ![1, 1]
    (fun h ↦ by have := congrFun h 0; simp at this) h0

/-- **Branch-cut compression sharpness on `Fin 2`**: when `W(C)` crosses `(-∞, 0)`,
`sectorialPhaseIn (phaseCenter C) (Uᴴ * C * U)` equals `5π/4 ∈ [3π/4, 5π/4]`, whereas
`sectorialPhase (Uᴴ * C * U)` wraps to `-3π/4 < 3π/4`. -/
theorem branch_cut_compression_sharpness_fin_two_witness :
    let φ : Fin 2 → ℝ := ![5 * Real.pi / 4, 3 * Real.pi / 4]
    let C : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ Complex.exp (Complex.I * φ i)
    let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    C.IsSectorial ∧ phaseCenter C = Real.pi ∧
      sectorialPhaseIn (phaseCenter C) (Uᴴ * C * U) (Fin.cast (Fintype.card_fin 1).symm 0) =
        5 * Real.pi / 4 ∧
      sectorialPhase (Uᴴ * C * U) (Fin.cast (Fintype.card_fin 1).symm 0) <
        sectorialPhase C (Fin.cast (Fintype.card_fin 2).symm 1) := by
  let φ : Fin 2 → ℝ := ![5 * Real.pi / 4, 3 * Real.pi / 4]
  let C : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ Complex.exp (Complex.I * φ i)
  let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  have hφ_anti : Antitone φ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [φ, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij ⊢
    · exact le_rfl
    · linarith [Real.pi_pos]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hsec : ∀ i : Fin 2, sectorialPhase C (Fin.cast (Fintype.card_fin 2).symm i) = φ i :=
    sectorialPhase_diagonal_exp hφ_anti
      (fun hk ↦ by
        have h0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
        have h1 : (⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 2) = 1 := rfl
        rw [h0, h1]; simp [φ]; linarith [Real.pi_pos])
      (fun hk ↦ by
        have h0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
        have h1 : (⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 2) = 1 := rfl
        rw [h0, h1]; simp [φ]; constructor <;> linarith [Real.pi_pos])
  have hcenter : phaseCenter C = Real.pi := by
    rw [phaseCenter_eq_midpoint, maxPhase_eq_sectorialPhase_zero,
      minPhase_eq_sectorialPhase_last, fin2_cast_zero, fin2_cast_last, hsec 0, hsec 1]
    simp [φ]; ring
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply, conjTranspose_apply]
  have hC_sec : C.IsSectorial := (sectorial_isInHalfPlane_of_decomp isUnit_one
    (c := Real.pi) (θ := φ)
    (fun i ↦ by fin_cases i <;> simp [φ] <;> constructor <;> linarith [Real.pi_pos])
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one])).isSectorial
  let ψPos : Fin 1 → ℝ := fun _ ↦ 5 * Real.pi / 4
  have hUCU_eq : Uᴴ * C * U =
      diagonal fun j : Fin 1 ↦ Complex.exp (Complex.I * ψPos j) := by
    ext i j; fin_cases i; fin_cases j
    simp [U, C, φ, ψPos, Matrix.mul_apply, conjTranspose_apply, diagonal_apply]
  have hin_fn := sectorialPhaseIn_eq_of_decomp_fin (c := phaseCenter C) (B := Uᴴ * C * U)
    (Q := (1 : Matrix (Fin 1) (Fin 1) ℂ)) (φ := ψPos)
    (hC_sec.isInHalfPlane_phaseCenter.conjTranspose_mul_mul_of_isometry hU)
    (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ by rw [hcenter]; simp only [ψPos]; constructor <;> linarith [Real.pi_pos])
    isUnit_one (by rw [hUCU_eq, conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  let ψNeg : Fin 1 → ℝ := fun _ ↦ -3 * Real.pi / 4
  have hprin_fn :
      sectorialPhase (Uᴴ * C * U) (Fin.cast (Fintype.card_fin 1).symm 0) = -3 * Real.pi / 4 := by
    have hUCU_neg : Uᴴ * C * U = 1ᴴ * diagonal (fun j : Fin 1 ↦
        Complex.exp (Complex.I * ψNeg j)) * 1 := by
      rw [hUCU_eq, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      congr 1; funext _
      simp only [ψPos, ψNeg]
      have h2pi : Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-3 * Real.pi / 4 : ℝ) : ℂ) +
            2 * Real.pi * Complex.I) := by
        congr 1; push_cast; ring
      rw [h2pi, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact sectorialPhase_eq_of_decomp_fin (φ := ψNeg) isUnit_one (fun _ _ _ ↦ le_rfl)
      (fun _ ↦ by simp [ψNeg, Real.pi_pos])
      (fun _ ↦ by simp [ψNeg]; constructor <;> linarith [Real.pi_pos]) hUCU_neg 0
  refine ⟨hC_sec, hcenter, hin_fn 0, ?_⟩
  rw [hprin_fn, hsec 1]; simp [φ]; linarith [Real.pi_pos]

end FinTwoExamples

end Matrix
