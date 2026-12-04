module

public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.CanonicalSystemMonodromy

/-!
# Piecewise Rank-One Canonical Systems and Two-Step Hamiltonians

This module computes the Picard–Volterra monodromy for constant and piecewise constant rank-one
orthogonal projection Hamiltonians, defines ordered left products of linear singular factors along
a finite partition, and establishes the canonical Hamiltonian, trace-normalization, and transfer
matrix properties of two-step rank-one switching Hamiltonians under standard Lean axioms.

## Main definitions

* `PaperLib.CanonicalSystem.orderedLinearSingularProduct`: ordered left-multiplication cocycle
  product of linear singular factors along a partition.
* `PaperLib.CanonicalSystem.twoStepRankOneHamiltonian`: two-step piecewise constant rank-one
  projection Hamiltonian switching at `c`.

## Main results

* `PaperLib.CanonicalSystem.transferMatrix_const_isRankOneProj`: closed-form linear transfer
  matrix `I₂ + (x - a) z J P` for a constant rank-one orthogonal projection `P`.
* `PaperLib.CanonicalSystem.transferMatrix_twoPiece_isRankOneProj`: two-piece transfer matrix
  factorization across `[a, c]` and `[c, b]`.
* `PaperLib.CanonicalSystem.isTransferMatrixFun_orderedLinearSingularProduct`: transfer-matrix
  class membership for ordered linear singular products.
* `PaperLib.CanonicalSystem.transferMatrix_piecewise_isRankOneProj`: transfer matrix formula for
  piecewise constant rank-one projection Hamiltonians.
* `PaperLib.CanonicalSystem.isCanonicalHamiltonianOn_twoStepRankOneHamiltonian`,
  `PaperLib.CanonicalSystem.isTraceNormalizedOn_twoStepRankOneHamiltonian`,
  `PaperLib.CanonicalSystem.transferMatrix_twoStepRankOneHamiltonian`,
  `PaperLib.CanonicalSystem.isTransferMatrixFun_twoStepRankOneHamiltonian`: canonical Hamiltonian,
  trace-normalization, and transfer-matrix characterization of `twoStepRankOneHamiltonian`.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, Englewood Cliffs, NJ, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70,
  De Gruyter, Berlin, 2018.
-/

open Filter Matrix MeasureTheory Set
open CanonicalSystem

namespace PaperLib.CanonicalSystem

public section

/-- First Picard–Volterra iterate of a constant matrix Hamiltonian `fun _ ↦ P`. -/
theorem picardVolterraTerm_const_isRankOneProj_one (P : Matrix (Fin 2) (Fin 2) ℝ) (a t : ℝ) :
    picardVolterraTerm (fun _ ↦ P) a 1 t = (t - a) • (symplecticJReal * P) := by
  simp [picardVolterraTerm_const]

/-- Higher Picard–Volterra iterates (`n + 2`) vanish for a constant rank-one projection `P`. -/
theorem picardVolterraTerm_const_isRankOneProj_add_two {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (a : ℝ) (n : ℕ) (t : ℝ) :
    picardVolterraTerm (fun _ ↦ P) a (n + 2) t = 0 := by
  rw [picardVolterraTerm_const]
  have hsq : (symplecticJReal * P) ^ (n + 2) = 0 := by
    rw [pow_add, pow_two, symplecticJReal_mul_sq_of_isRankOneProj hP, mul_zero]
  rw [hsq, smul_zero]

/-- Transfer matrix for a constant rank-one orthogonal projection `P` equals
`linearSingularFactor (x - a) P z`. -/
theorem transferMatrix_const_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P)
    (a x : ℝ) (z : ℂ) :
    transferMatrix (fun _ ↦ P) a x z = linearSingularFactor (x - a) P z := by
  rw [transferMatrix_def, linearSingularFactor_def]
  have hzero : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      z ^ n • liftRealMatrix (picardVolterraTerm (fun _ ↦ P) a n x) = 0 := by
    intro n hn
    rcases n with _ | _ | k
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · simp [picardVolterraTerm_const_isRankOneProj_add_two hP]
  rw [tsum_eq_sum hzero, Finset.sum_pair zero_ne_one]
  simp [picardVolterraTerm_const_isRankOneProj_one, smul_smul, mul_comm z]

/-- Transfer matrix factorization for a canonical Hamiltonian matching rank-one projections `P₁`
almost everywhere on `[a, c]` and `P₂` almost everywhere on `[c, b]`. -/
theorem transferMatrix_twoPiece_isRankOneProj {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hP₁ : IsRankOneProj P₁) (hP₂ : IsRankOneProj P₂)
    (hH : IsCanonicalHamiltonianOn H a b)
    (h₁ : ∀ᵐ s ∂volume.restrict (Icc a c), H s = P₁)
    (h₂ : ∀ᵐ s ∂volume.restrict (Icc c b), H s = P₂) (z : ℂ) :
    transferMatrix H a b z =
      linearSingularFactor (b - c) P₂ z * linearSingularFactor (c - a) P₁ z := by
  rw [transferMatrix_cocycle hH hac hcb le_rfl z,
    transferMatrix_congr_ae h₂ (right_mem_Icc.mpr hcb) z,
    transferMatrix_congr_ae h₁ (right_mem_Icc.mpr hac) z,
    transferMatrix_const_isRankOneProj hP₂,
    transferMatrix_const_isRankOneProj hP₁]

/-- Ordered left-multiplication cocycle product of linear singular factors along a partition. -/
noncomputable def orderedLinearSingularProduct (n : ℕ) (t : ℕ → ℝ)
    (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  match n with
  | 0 => 1
  | k + 1 =>
    linearSingularFactor (t (k + 1) - t k) (P k) z * orderedLinearSingularProduct k t P z

/-- Zeroth ordered linear singular product equals `1`. -/
@[simp, grind =]
theorem orderedLinearSingularProduct_zero (t : ℕ → ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℂ) : orderedLinearSingularProduct 0 t P z = 1 := by rfl

/-- Recursive left-multiplication step for `orderedLinearSingularProduct`. -/
theorem orderedLinearSingularProduct_succ (n : ℕ) (t : ℕ → ℝ)
    (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    orderedLinearSingularProduct (n + 1) t P z =
      linearSingularFactor (t (n + 1) - t n) (P n) z * orderedLinearSingularProduct n t P z := by
  rfl

/-- An ordered linear singular product along nondecreasing nodes and rank-one projections is a
transfer matrix function. -/
theorem isTransferMatrixFun_orderedLinearSingularProduct (n : ℕ) (t : ℕ → ℝ)
    (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (ht : ∀ k < n, t k ≤ t (k + 1)) (hP : ∀ k < n, IsRankOneProj (P k)) :
    IsTransferMatrixFun (fun z ↦ orderedLinearSingularProduct n t P z) := by
  induction n with
  | zero => exact isTransferMatrixFun_one
  | succ n ih =>
    have hstep : IsTransferMatrixFun (linearSingularFactor (t (n + 1) - t n) (P n)) :=
      (isTransferMatrixFun_linearSingularFactor_iff (hP n (Nat.lt_succ_self n))).mpr
        (sub_nonneg.mpr (ht n (Nat.lt_succ_self n)))
    exact hstep.mul (ih (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)))

private lemma step_le_of_adj_le {t : ℕ → ℝ} {n : ℕ} (ht : ∀ k < n, t k ≤ t (k + 1)) :
    t 0 ≤ t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih fun k hk ↦ ht k (Nat.lt_succ_of_lt hk)).trans (ht n (Nat.lt_succ_self n))

/-- Transfer matrix of a canonical Hamiltonian agreeing almost everywhere with rank-one
orthogonal projections `P k` on `[t k, t (k + 1)]` equals `orderedLinearSingularProduct`. -/
theorem transferMatrix_piecewise_isRankOneProj {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (n : ℕ) (t : ℕ → ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (ht : ∀ k < n, t k ≤ t (k + 1)) (hP : ∀ k < n, IsRankOneProj (P k))
    (hH : IsCanonicalHamiltonianOn H (t 0) (t n))
    (hae : ∀ k < n, ∀ᵐ s ∂volume.restrict (Icc (t k) (t (k + 1))), H s = P k) (z : ℂ) :
    transferMatrix H (t 0) (t n) z = orderedLinearSingularProduct n t P z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0n : t 0 ≤ t n := step_le_of_adj_le fun k hk ↦ ht k (Nat.lt_succ_of_lt hk)
    have hnn : t n ≤ t (n + 1) := ht n (Nat.lt_succ_self n)
    rw [orderedLinearSingularProduct_succ, transferMatrix_cocycle hH h0n hnn le_rfl z,
      transferMatrix_congr_ae (hae n (Nat.lt_succ_self n)) (right_mem_Icc.mpr hnn) z,
      transferMatrix_const_isRankOneProj (hP n (Nat.lt_succ_self n))]
    congr 1
    exact ih (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk))
      (hH.mono le_rfl h0n hnn) (fun k hk ↦ hae k (Nat.lt_succ_of_lt hk))

/-- Two-step piecewise constant rank-one projection Hamiltonian switching at `c`. -/
noncomputable def twoStepRankOneHamiltonian (c : ℝ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if s ≤ c then P₁ else P₂

/-- Definitional formula for `twoStepRankOneHamiltonian`. -/
theorem twoStepRankOneHamiltonian_def (c : ℝ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    twoStepRankOneHamiltonian c P₁ P₂ s = if s ≤ c then P₁ else P₂ := by rfl

private lemma ae_twoStepRankOneHamiltonian_left (a c : ℝ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc a c), twoStepRankOneHamiltonian c P₁ P₂ s = P₁ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp [twoStepRankOneHamiltonian_def, hs.2]

private lemma ae_twoStepRankOneHamiltonian_right (c b : ℝ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc c b), twoStepRankOneHamiltonian c P₁ P₂ s = P₂ := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton c)
  simp only [Set.mem_ofPred_eq, not_imp, mem_Icc, twoStepRankOneHamiltonian_def,
    mem_singleton_iff] at hs ⊢
  by_contra hne
  exact hs.2 (by simp [not_le.mpr (lt_of_le_of_ne hs.1.1 (Ne.symm hne))])

/-- The two-step switching Hamiltonian `twoStepRankOneHamiltonian c P₁ P₂` is a canonical
Hamiltonian on `[a, b]` when `a ≤ c ≤ b` and `P₁`, `P₂` are rank-one projections. -/
theorem isCanonicalHamiltonianOn_twoStepRankOneHamiltonian {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hP₁ : IsRankOneProj P₁) (hP₂ : IsRankOneProj P₂) :
    IsCanonicalHamiltonianOn (twoStepRankOneHamiltonian c P₁ P₂) a b := by
  have hP₁_psd := (isCanonicalHamiltonianOn_of_isRankOneProj (a := 0) (b := 0)
    le_rfl hP₁).posSemidef (left_mem_Icc.mpr le_rfl)
  have hP₂_psd := (isCanonicalHamiltonianOn_of_isRankOneProj (a := 0) (b := 0)
    le_rfl hP₂).posSemidef (left_mem_Icc.mpr le_rfl)
  have hae1 := (ae_twoStepRankOneHamiltonian_left a c P₁ P₂).mono fun _ h ↦ h.symm
  have h1 : IsCanonicalHamiltonianOn (twoStepRankOneHamiltonian c P₁ P₂) a c :=
    (isCanonicalHamiltonianOn_of_isRankOneProj hac hP₁).congr_ae
      ((aestronglyMeasurable_const (b := P₁)).congr hae1) hae1
      fun _ hs ↦ by simpa [twoStepRankOneHamiltonian_def, hs.2] using hP₁_psd
  have hae2 := (ae_twoStepRankOneHamiltonian_right c b P₁ P₂).mono fun _ h ↦ h.symm
  have h2 : IsCanonicalHamiltonianOn (twoStepRankOneHamiltonian c P₁ P₂) c b :=
    (isCanonicalHamiltonianOn_of_isRankOneProj hcb hP₂).congr_ae
      ((aestronglyMeasurable_const (b := P₂)).congr hae2) hae2 fun s _ ↦ by
        dsimp only [twoStepRankOneHamiltonian]; split_ifs <;> assumption
  exact h1.trans h2

/-- The two-step switching Hamiltonian `twoStepRankOneHamiltonian c P₁ P₂` is trace-normalized
on `[a, b]` for rank-one orthogonal projections `P₁`, `P₂`. -/
theorem isTraceNormalizedOn_twoStepRankOneHamiltonian {a c b : ℝ}
    {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} (hP₁ : IsRankOneProj P₁) (hP₂ : IsRankOneProj P₂) :
    IsTraceNormalizedOn (twoStepRankOneHamiltonian c P₁ P₂) a b := by
  rw [isTraceNormalizedOn_iff]
  refine Eventually.of_forall fun s ↦ ?_
  dsimp only [twoStepRankOneHamiltonian]; split_ifs
  · exact ((isRankOneProj_iff P₁).mp hP₁).2.2
  · exact ((isRankOneProj_iff P₂).mp hP₂).2.2

/-- Transfer matrix of `twoStepRankOneHamiltonian c P₁ P₂` on `[a, b]` equals the ordered
product `linearSingularFactor (b - c) P₂ z * linearSingularFactor (c - a) P₁ z`. -/
theorem transferMatrix_twoStepRankOneHamiltonian {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} (hP₁ : IsRankOneProj P₁) (hP₂ : IsRankOneProj P₂)
    (z : ℂ) :
    transferMatrix (twoStepRankOneHamiltonian c P₁ P₂) a b z =
      linearSingularFactor (b - c) P₂ z * linearSingularFactor (c - a) P₁ z :=
  transferMatrix_twoPiece_isRankOneProj hac hcb hP₁ hP₂
    (isCanonicalHamiltonianOn_twoStepRankOneHamiltonian hac hcb hP₁ hP₂)
    (ae_twoStepRankOneHamiltonian_left a c P₁ P₂)
    (ae_twoStepRankOneHamiltonian_right c b P₁ P₂) z

/-- Transfer matrix of `twoStepRankOneHamiltonian c P₁ P₂` on `[a, b]` belongs to
`IsTransferMatrixFun`. -/
theorem isTransferMatrixFun_twoStepRankOneHamiltonian {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} (hP₁ : IsRankOneProj P₁) (hP₂ : IsRankOneProj P₂) :
    IsTransferMatrixFun (fun z ↦ transferMatrix (twoStepRankOneHamiltonian c P₁ P₂) a b z) :=
  isTransferMatrixFun_transferMatrix
    (isCanonicalHamiltonianOn_twoStepRankOneHamiltonian hac hcb hP₁ hP₂)
    (right_mem_Icc.mpr (hac.trans hcb))

end

end PaperLib.CanonicalSystem
