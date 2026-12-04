module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.Projection
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-`r` SVD Existence and `Fin 2` Examples for Generalized Balanced Truncation

Unconditional existence of positive-singular-value orthogonal decompositions and
`NumericalAnalysis.GenBalancedTruncation` realizations from a rank lower bound
$r \le \mathrm{rank}(L^{\mathsf{T}} M R)$, together with concrete $N = 2$, $r = 1$ examples and
factor-swap sharpness counterexamples:

1. **Unconditional rank-`r` SVD existence via `Matrix.exists_orthogonal_tall_svd`**:
   `NumericalAnalysis.exists_orthogonal_svd_pos_of_rank_le` and
   `NumericalAnalysis.exists_genBalancedTruncation_of_rank_le`.
2. **Concrete `Fin 2` examples and sharpness counterexamples**:
   - `NumericalAnalysis.btBalanced_witness_fin_two`: explicit $N = 2$, $r = 1$ unit-mass balanced
     realization with $M_{\mathrm{red}} = I_1$, $K_{\mathrm{red}} = \mathrm{diag}(1/2)$,
     $P_{\mathrm{red}} = Q_{\mathrm{red}} = \mathrm{diag}(4)$, exact reduced Lyapunov balancing,
     and unconditional Crank–Nicolson nonsingularity `IsUnit (1 + c • K_red)` for all $c \ge 0$.
   - `NumericalAnalysis.btBalanced_general_mass_witness_fin_two`: explicit $N = 2$, $r = 1$
     non-identity mass example with $M = \mathrm{diag}(2, 1)$ and $M_{\mathrm{red}} = I_1$.
   - `NumericalAnalysis.btBalanced_swap_sharpness_witness_fin_two`: sharpness counterexample showing
     that swapping $(U_1, L)$ with $(V_1, R)$ breaks Gramian balancing
     ($P_{\mathrm{red}}' = \mathrm{diag}(64) \ne \mathrm{diag}(1/4) = Q_{\mathrm{red}}'$) and both
     reduced Lyapunov equations.

## Main declarations

- `NumericalAnalysis.exists_orthogonal_svd_pos_of_rank_le`,
  `NumericalAnalysis.exists_genBalancedTruncation_of_rank_le`.
- `NumericalAnalysis.btBalanced_witness_fin_two`,
  `NumericalAnalysis.btBalanced_general_mass_witness_fin_two`,
  `NumericalAnalysis.btBalanced_swap_sharpness_witness_fin_two`.
-/

@[expose] public section

namespace NumericalAnalysis

open Matrix

/-! ### 1. Unconditional Rank-`r` SVD Existence via `Matrix.exists_orthogonal_tall_svd` -/

section RankExistence

private def basisOuter {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (v : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then v else 0

private lemma mul_sum_basisOuter_mul_transpose {kL kR m : ℕ}
    (U : Matrix (Fin kL) (Fin kL) ℝ) (V : Matrix (Fin kR) (Fin kR) ℝ)
    (fL : Fin m → Fin kL) (fR : Fin m → Fin kR) (d : Fin m → ℝ) :
    U * (∑ p : Fin m, basisOuter (fL p) (fR p) (d p)) * Vᵀ =
      U.submatrix id fL * diagonal d * (V.submatrix id fR)ᵀ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, basisOuter, of_apply, mul_ite, mul_zero,
    transpose_apply, submatrix_apply, id_eq, diagonal_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (fR p)]
  · rw [Finset.sum_eq_single (fL p), Finset.sum_eq_single p]
    · simp [mul_assoc]
    · intro q _ hq
      simp [hq]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
    · intro i _ hi
      simp [hi]
    · intro hi
      exact absurd (Finset.mem_univ (fL p)) hi
  · intro j _ hj
    simp [hj]
  · intro hj
    exact absurd (Finset.mem_univ (fR p)) hj

private def orthogonalGroupReindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (Q : orthogonalGroup α ℝ) :
    orthogonalGroup β ℝ :=
  ⟨(Q : Matrix α α ℝ).submatrix e.symm e.symm, (mem_orthogonalGroup_iff _ _).mpr <| by
    have hQ : (Q : Matrix α α ℝ) * (Q : Matrix α α ℝ)ᵀ = 1 :=
      (mem_orthogonalGroup_iff _ _).mp Q.property
    rw [transpose_submatrix, submatrix_mul_equiv, hQ]
    ext i j
    simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]⟩

private def orthogonalGroupPermCols {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (Q : orthogonalGroup α ℝ) : orthogonalGroup α ℝ :=
  ⟨(Q : Matrix α α ℝ).submatrix id π, (mem_orthogonalGroup_iff' _ _).mpr <| by
    have hQ : (Q : Matrix α α ℝ)ᵀ * (Q : Matrix α α ℝ) = 1 :=
      (mem_orthogonalGroup_iff' _ _).mp Q.property
    ext i j
    have hij := congrArg (fun X : Matrix α α ℝ ↦ X (π i) (π j)) hQ
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply, π.apply_eq_iff_eq] using hij⟩

private def extendFinPerm {kMin k : ℕ} (hk : kMin ≤ k) (π : Equiv.Perm (Fin kMin)) :
    Equiv.Perm (Fin k) where
  toFun x := if hx : (x : ℕ) < kMin then Fin.castLE hk (π ⟨x, hx⟩) else x
  invFun x := if hx : (x : ℕ) < kMin then Fin.castLE hk (π.symm ⟨x, hx⟩) else x
  left_inv x := by
    by_cases hx : (x : ℕ) < kMin
    · have hlt : ((Fin.castLE hk (π ⟨x, hx⟩) : Fin k) : ℕ) < kMin := (π ⟨x, hx⟩).isLt
      simp only [hx, ↓reduceDIte, hlt]
      ext
      simp
    · simp only [hx, ↓reduceDIte]
  right_inv x := by
    by_cases hx : (x : ℕ) < kMin
    · have hlt : ((Fin.castLE hk (π.symm ⟨x, hx⟩) : Fin k) : ℕ) < kMin :=
        (π.symm ⟨x, hx⟩).isLt
      simp only [hx, ↓reduceDIte, hlt]
      ext
      simp
    · simp only [hx, ↓reduceDIte]

private lemma exists_perm_image_subset_of_card_le {k : ℕ}
    (s t : Finset (Fin k)) (hst : s.card ≤ t.card) :
    ∃ π : Equiv.Perm (Fin k), ∀ x ∈ s, π x ∈ t := by
  classical
  let es : Fin s.card ≃ s :=
    (Fin.castOrderIso (Fintype.card_coe s).symm).toEquiv.trans (Fintype.equivFin s).symm
  let et : Fin t.card ≃ t :=
    (Fin.castOrderIso (Fintype.card_coe t).symm).toEquiv.trans (Fintype.equivFin t).symm
  let f : s → Fin k := fun x ↦ (et (Fin.castLE hst (es.symm x))).1
  have hf_inj : Function.Injective f := fun x y hxy ↦
    es.symm.injective (Fin.castLE_injective hst (et.injective (Subtype.ext hxy)))
  let u : Finset (Fin k) := Finset.univ.image f
  have hu_card : u.card = s.card := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_coe]
  have hu_mem : ∀ b ∈ u, ∃! x : s, f x = b := fun b hb ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x, rfl, fun y hy ↦ hf_inj hy⟩
  have hcomp_card :
      Fintype.card ↑(Finset.univ \ s) = Fintype.card ↑(Finset.univ \ u) := by
    simp [hu_card]
  let g : ↑(Finset.univ \ s) ≃ ↑(Finset.univ \ u) := Fintype.equivOfCardEq hcomp_card
  have hf_mem_u : ∀ x : s, f x ∈ u := fun x ↦ Finset.mem_image_of_mem f (Finset.mem_univ x)
  refine ⟨{
    toFun := fun a ↦
      if ha : a ∈ s then f ⟨a, ha⟩
      else (g ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1
    invFun := fun b ↦
      if hb : b ∈ u then (Classical.choose (hu_mem b hb)).1
      else (g.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).1
    left_inv := fun a ↦ by
      by_cases ha : a ∈ s
      · have hfa : f ⟨a, ha⟩ ∈ u := hf_mem_u ⟨a, ha⟩
        simp only [ha, ↓reduceDIte, hfa]
        exact congrArg Subtype.val
          (hf_inj (Classical.choose_spec (hu_mem (f ⟨a, ha⟩) hfa)).1)
      · have hga : (g ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 ∉ u :=
          (Finset.mem_sdiff.mp
            (g ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).2).2
        simp only [ha, ↓reduceDIte, hga]
        exact congrArg Subtype.val (g.symm_apply_apply _)
    right_inv := fun b ↦ by
      by_cases hb : b ∈ u
      · have hx_mem : (Classical.choose (hu_mem b hb)).1 ∈ s :=
          (Classical.choose (hu_mem b hb)).2
        simp only [hb, ↓reduceDIte]
        split_ifs with h
        · exact (Classical.choose_spec (hu_mem b hb)).1
        · exact absurd hx_mem h
      · have hgb : (g.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).1 ∉ s :=
          (Finset.mem_sdiff.mp
            (g.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).2).2
        simp only [hb, ↓reduceDIte, hgb]
        exact congrArg Subtype.val (g.apply_symm_apply _)
  }, fun x hx ↦ by
    simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact (et (Fin.castLE hst (es.symm ⟨x, hx⟩))).2⟩

private lemma exists_orthogonal_svd_of_le {kL kR : ℕ}
    (A : Matrix (Fin kL) (Fin kR) ℝ) (hLR : kR ≤ kL) :
    ∃ (U : orthogonalGroup (Fin kL) ℝ) (V : orthogonalGroup (Fin kR) ℝ) (σ : Fin kR → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      A = (U : Matrix (Fin kL) (Fin kL) ℝ) *
        (∑ k : Fin kR, basisOuter (Fin.castLE hLR k) k (σ k)) *
        (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ := by
  let eL : Fin kR ⊕ Fin (kL - kR) ≃ Fin kL :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLR))
  obtain ⟨W, V, σ, hσ, hWVA⟩ := exists_orthogonal_tall_svd (A.submatrix eL id)
  let U : orthogonalGroup (Fin kL) ℝ := orthogonalGroupReindex eL W
  refine ⟨U, V, σ, hσ, ?_⟩
  have hA_sub : A = (A.submatrix eL id).submatrix eL.symm id := by ext i j; simp
  rw [hA_sub, hWVA]
  have hS :
      (fromRows (diagonal σ) (0 : Matrix (Fin (kL - kR)) (Fin kR) ℝ)).submatrix eL.symm id =
        ∑ k : Fin kR, basisOuter (Fin.castLE hLR k) k (σ k) := by
    ext i j
    obtain ⟨x, rfl⟩ := eL.surjective i
    rw [submatrix_apply, id_eq, eL.symm_apply_apply, Matrix.sum_apply]
    rcases x with i₀ | j₀
    · simp only [fromRows_apply_inl, diagonal_apply, basisOuter, of_apply]
      rw [Finset.sum_eq_single i₀]
      · have heq : eL (Sum.inl i₀) = Fin.castLE hLR i₀ := by ext; simp [eL]
        rw [heq]
        by_cases hij : j = i₀
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro k _ hk
        have hne : eL (Sum.inl i₀) ≠ Fin.castLE hLR k := fun h ↦
          hk (Fin.ext (by simpa [eL] using congrArg Fin.val h.symm))
        simp [hne]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    · simp only [fromRows_apply_inr]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hne : eL (Sum.inr j₀) ≠ Fin.castLE hLR k := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [eL] at hv
        omega
      simp [basisOuter, hne]
  have hmul :
      ((W : Matrix (Fin kR ⊕ Fin (kL - kR)) (Fin kR ⊕ Fin (kL - kR)) ℝ) *
        fromRows (diagonal σ) (0 : Matrix (Fin (kL - kR)) (Fin kR) ℝ) *
        (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ).submatrix eL.symm id =
      ((W : Matrix (Fin kR ⊕ Fin (kL - kR)) (Fin kR ⊕ Fin (kL - kR)) ℝ).submatrix
        eL.symm eL.symm) *
        ((fromRows (diagonal σ) (0 : Matrix (Fin (kL - kR)) (Fin kR) ℝ)).submatrix
          eL.symm id) *
        (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ := by
    ext i j
    simp only [submatrix_apply, id_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    congr 1
    exact (Equiv.sum_comp eL.symm fun k ↦
      (W : Matrix (Fin kR ⊕ Fin (kL - kR)) (Fin kR ⊕ Fin (kL - kR)) ℝ) (eL.symm i) k *
        (fromRows (diagonal σ) (0 : Matrix (Fin (kL - kR)) (Fin kR) ℝ)) k j₁).symm
  rw [hmul, hS]
  rfl

private lemma exists_orthogonal_svd_min_of_tall {kL kR : ℕ} (A : Matrix (Fin kL) (Fin kR) ℝ) :
    ∃ (U : orthogonalGroup (Fin kL) ℝ) (V : orthogonalGroup (Fin kR) ℝ)
      (σ : Fin (min kL kR) → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      A = (U : Matrix (Fin kL) (Fin kL) ℝ) *
        (∑ k : Fin (min kL kR),
          basisOuter (Fin.castLE (min_le_left kL kR) k)
            (Fin.castLE (min_le_right kL kR) k) (σ k)) *
        (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ := by
  rcases le_total kR kL with hLR | hRL
  · have hmin : min kL kR = kR := min_eq_right hLR
    obtain ⟨U, V, σ₀, hσ₀, hA⟩ := exists_orthogonal_svd_of_le A hLR
    let σ : Fin (min kL kR) → ℝ := fun k ↦ σ₀ (Fin.castOrderIso hmin k)
    refine ⟨U, V, σ, fun k ↦ hσ₀ _, ?_⟩
    rw [hA]
    congr 2
    rw [← (Fin.castOrderIso hmin).symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hL : Fin.castLE (min_le_left kL kR) ((Fin.castOrderIso hmin).symm.toEquiv k) =
        Fin.castLE hLR k := by ext; rfl
    have hR : Fin.castLE (min_le_right kL kR) ((Fin.castOrderIso hmin).symm.toEquiv k) = k := by
      ext; rfl
    rw [hL, hR]
    simp [σ]
  · have hmin : min kL kR = kL := min_eq_left hRL
    obtain ⟨V, U, σ₀, hσ₀, hAT⟩ := exists_orthogonal_svd_of_le Aᵀ hRL
    let σ : Fin (min kL kR) → ℝ := fun k ↦ σ₀ (Fin.castOrderIso hmin k)
    refine ⟨U, V, σ, fun k ↦ hσ₀ _, ?_⟩
    have hA : A = (Aᵀ)ᵀ := (transpose_transpose A).symm
    rw [hA, hAT]
    simp only [transpose_mul, transpose_transpose, transpose_sum, Matrix.mul_assoc]
    congr 2
    rw [← (Fin.castOrderIso hmin).symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hL : Fin.castLE (min_le_left kL kR) ((Fin.castOrderIso hmin).symm.toEquiv k) = k := by
      ext; rfl
    have hR : Fin.castLE (min_le_right kL kR) ((Fin.castOrderIso hmin).symm.toEquiv k) =
        Fin.castLE hRL k := by ext; rfl
    rw [hL, hR]
    ext i j
    simp [basisOuter, σ, and_comm]

/-- **Rank-`r` positive-singular-value orthogonal SVD theorem**: for ANY `M, R, L` such that
`Lᵀ * M * R` has rank at least `r`, `Matrix.exists_orthogonal_tall_svd` produces orthogonal matrices
`U : orthogonalGroup (Fin kL) ℝ` and `V : orthogonalGroup (Fin kR) ℝ` and singular values
`σ : Fin (min kL kR) → ℝ` with `∀ i : Fin r, 0 < σ ⟨i, _⟩`, together with the truncated orthogonal
blocks `(U₁, V₁, σ₁)` and orthogonal remainder `(U₂, V₂, σ₂)` satisfying
`Lᵀ * M * R = U₁ * diagonal σ₁ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ`, `U₁ᵀ * U₁ = 1`, `V₁ᵀ * V₁ = 1`,
`U₁ᵀ * U₂ = 0`, `V₁ᵀ * V₂ = 0`, and `∀ i : Fin r, 0 < σ₁ i`. -/
theorem exists_orthogonal_svd_pos_of_rank_le {N kL kR r : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (hr : r ≤ (Lᵀ * M * R).rank) :
    ∃ (hrMin : r ≤ min kL kR)
      (_ : orthogonalGroup (Fin kL) ℝ) (_ : orthogonalGroup (Fin kR) ℝ)
      (σ : Fin (min kL kR) → ℝ)
      (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ₁ : Fin r → ℝ)
      (U₂ : Matrix (Fin kL) (Fin (min kL kR - r)) ℝ)
      (V₂ : Matrix (Fin kR) (Fin (min kL kR - r)) ℝ)
      (σ₂ : Fin (min kL kR - r) → ℝ),
      (∀ i : Fin r, 0 < σ ⟨i, Nat.lt_of_lt_of_le i.isLt hrMin⟩) ∧
      (∀ i : Fin r, 0 < σ₁ i) ∧
      U₁ᵀ * U₁ = 1 ∧ V₁ᵀ * V₁ = 1 ∧ U₁ᵀ * U₂ = 0 ∧ V₁ᵀ * V₂ = 0 ∧
      Lᵀ * M * R = U₁ * diagonal σ₁ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ := by
  classical
  set A : Matrix (Fin kL) (Fin kR) ℝ := Lᵀ * M * R
  have hrL : r ≤ kL := hr.trans (by simpa using A.rank_le_card_height)
  have hrR : r ≤ kR := hr.trans (by simpa using A.rank_le_card_width)
  have hrMin : r ≤ min kL kR := le_min hrL hrR
  obtain ⟨U₀, V₀, σ₀, hσ₀, hA₀⟩ := exists_orthogonal_svd_min_of_tall A
  let posSet : Finset (Fin (min kL kR)) := Finset.univ.filter fun i ↦ 0 < σ₀ i
  let S₀ : Matrix (Fin kL) (Fin kR) ℝ :=
    ∑ k : Fin (min kL kR),
      basisOuter (Fin.castLE (min_le_left kL kR) k)
        (Fin.castLE (min_le_right kL kR) k) (σ₀ k)
  have hS₀_rank : S₀.rank ≤ posSet.card := by
    rw [rank_le_iff_exists_eq_mul]
    let ePos : Fin posSet.card ≃ posSet :=
      (Fin.castOrderIso (Fintype.card_coe posSet).symm).toEquiv.trans
        (Fintype.equivFin posSet).symm
    let L_S : Matrix (Fin kL) (Fin posSet.card) ℝ :=
      Matrix.of fun i p ↦ if i = Fin.castLE (min_le_left kL kR) (ePos p).1 then σ₀ (ePos p).1 else 0
    let R_S : Matrix (Fin posSet.card) (Fin kR) ℝ :=
      Matrix.of fun p j ↦ if j = Fin.castLE (min_le_right kL kR) (ePos p).1 then 1 else 0
    refine ⟨L_S, R_S, ?_⟩
    have hS₀_pos :
        S₀ = ∑ k ∈ posSet, basisOuter (Fin.castLE (min_le_left kL kR) k)
          (Fin.castLE (min_le_right kL kR) k) (σ₀ k) := by
      dsimp only [S₀]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ 0 < σ₀ k)]
      have hzero :
          (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ 0 < σ₀ k),
            basisOuter (Fin.castLE (min_le_left kL kR) k)
              (Fin.castLE (min_le_right kL kR) k) (σ₀ k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hσk : σ₀ k = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hk).2) (hσ₀ k)
        ext i j
        simp [basisOuter, hσk]
      rw [hzero, add_zero]
    rw [hS₀_pos, ← Finset.sum_coe_sort posSet, ← ePos.sum_comp]
    ext i j
    rw [Matrix.sum_apply]
    simp only [basisOuter, of_apply, Matrix.mul_apply, L_S, R_S, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hi : i = Fin.castLE (min_le_left kL kR) (ePos p).1 <;>
      by_cases hj : j = Fin.castLE (min_le_right kL kR) (ePos p).1 <;>
      simp [hi, hj]
  have hA_rank : A.rank ≤ S₀.rank := by
    calc A.rank
        = ((U₀ : Matrix (Fin kL) (Fin kL) ℝ) * S₀ *
            (V₀ : Matrix (Fin kR) (Fin kR) ℝ)ᵀ).rank := by rw [hA₀]
      _ ≤ ((U₀ : Matrix (Fin kL) (Fin kL) ℝ) * S₀).rank := rank_mul_le_left _ _
      _ ≤ S₀.rank := rank_mul_le_right _ _
  have hcard : r ≤ posSet.card := hr.trans (hA_rank.trans hS₀_rank)
  let prefixSet : Finset (Fin (min kL kR)) := Finset.univ.image (Fin.castLE hrMin)
  have hprefix_card : prefixSet.card = r := by
    rw [Finset.card_image_of_injective Finset.univ (Fin.castLE_injective hrMin),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨π, hπ⟩ := exists_perm_image_subset_of_card_le prefixSet posSet (hprefix_card ▸ hcard)
  let πL : Equiv.Perm (Fin kL) := extendFinPerm (min_le_left kL kR) π
  let πR : Equiv.Perm (Fin kR) := extendFinPerm (min_le_right kL kR) π
  let U : orthogonalGroup (Fin kL) ℝ := orthogonalGroupPermCols πL U₀
  let V : orthogonalGroup (Fin kR) ℝ := orthogonalGroupPermCols πR V₀
  let σ : Fin (min kL kR) → ℝ := σ₀ ∘ π
  have hσ_pos : ∀ i : Fin r, 0 < σ ⟨i, Nat.lt_of_lt_of_le i.isLt hrMin⟩ := fun i ↦ by
    have hmem : Fin.castLE hrMin i ∈ prefixSet :=
      Finset.mem_image_of_mem (Fin.castLE hrMin) (Finset.mem_univ i)
    exact (Finset.mem_filter.mp (hπ _ hmem)).2
  let idx₁L : Fin r → Fin kL := Fin.castLE hrL
  let idx₁R : Fin r → Fin kR := Fin.castLE hrR
  let idx₂L : Fin (min kL kR - r) → Fin kL := fun j ↦ ⟨r + j, by omega⟩
  let idx₂R : Fin (min kL kR - r) → Fin kR := fun j ↦ ⟨r + j, by omega⟩
  let U₁ : Matrix (Fin kL) (Fin r) ℝ := (U : Matrix (Fin kL) (Fin kL) ℝ).submatrix id idx₁L
  let V₁ : Matrix (Fin kR) (Fin r) ℝ := (V : Matrix (Fin kR) (Fin kR) ℝ).submatrix id idx₁R
  let σ₁ : Fin r → ℝ := fun i ↦ σ ⟨i, Nat.lt_of_lt_of_le i.isLt hrMin⟩
  let U₂ : Matrix (Fin kL) (Fin (min kL kR - r)) ℝ :=
    (U : Matrix (Fin kL) (Fin kL) ℝ).submatrix id idx₂L
  let V₂ : Matrix (Fin kR) (Fin (min kL kR - r)) ℝ :=
    (V : Matrix (Fin kR) (Fin kR) ℝ).submatrix id idx₂R
  let σ₂ : Fin (min kL kR - r) → ℝ := fun j ↦ σ ⟨r + j, by omega⟩
  have hUU : (U : Matrix (Fin kL) (Fin kL) ℝ)ᵀ * (U : Matrix (Fin kL) (Fin kL) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp U.property
  have hVV : (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ * (V : Matrix (Fin kR) (Fin kR) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp V.property
  have hU₁ : U₁ᵀ * U₁ = 1 := by
    ext i j
    have h := congrArg (fun X : Matrix (Fin kL) (Fin kL) ℝ ↦ X (idx₁L i) (idx₁L j)) hUU
    simpa [Matrix.mul_apply, transpose_apply, U₁, idx₁L, Matrix.one_apply, Fin.ext_iff] using h
  have hV₁ : V₁ᵀ * V₁ = 1 := by
    ext i j
    have h := congrArg (fun X : Matrix (Fin kR) (Fin kR) ℝ ↦ X (idx₁R i) (idx₁R j)) hVV
    simpa [Matrix.mul_apply, transpose_apply, V₁, idx₁R, Matrix.one_apply, Fin.ext_iff] using h
  have hU₁₂ : U₁ᵀ * U₂ = 0 := by
    ext i j
    have hne : idx₁L i ≠ idx₂L j := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [idx₁L, idx₂L] at hv
      omega
    have h := congrArg (fun X : Matrix (Fin kL) (Fin kL) ℝ ↦ X (idx₁L i) (idx₂L j)) hUU
    simpa [Matrix.mul_apply, transpose_apply, U₁, U₂, Matrix.one_apply, hne] using h
  have hV₁₂ : V₁ᵀ * V₂ = 0 := by
    ext i j
    have hne : idx₁R i ≠ idx₂R j := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [idx₁R, idx₂R] at hv
      omega
    have h := congrArg (fun X : Matrix (Fin kR) (Fin kR) ℝ ↦ X (idx₁R i) (idx₂R j)) hVV
    simpa [Matrix.mul_apply, transpose_apply, V₁, V₂, Matrix.one_apply, hne] using h
  let S : Matrix (Fin kL) (Fin kR) ℝ :=
    ∑ k : Fin (min kL kR),
      basisOuter (Fin.castLE (min_le_left kL kR) k)
        (Fin.castLE (min_le_right kL kR) k) (σ k)
  have hperm_svd :
      A = (U : Matrix (Fin kL) (Fin kL) ℝ) * S * (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ := by
    rw [hA₀]
    have hS₀_perm :
        S₀ = ∑ k : Fin (min kL kR),
          basisOuter (Fin.castLE (min_le_left kL kR) (π k))
            (Fin.castLE (min_le_right kL kR) (π k)) (σ k) := by
      simpa [S₀, σ] using (Equiv.sum_comp π (fun k ↦
        basisOuter (Fin.castLE (min_le_left kL kR) k)
          (Fin.castLE (min_le_right kL kR) k) (σ₀ k))).symm
    change (U₀ : Matrix (Fin kL) (Fin kL) ℝ) * S₀ * (V₀ : Matrix (Fin kR) (Fin kR) ℝ)ᵀ =
      (U : Matrix (Fin kL) (Fin kL) ℝ) * S * (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ
    rw [hS₀_perm]
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext x y
    simp only [U, V, orthogonalGroupPermCols, Matrix.mul_apply, transpose_apply, submatrix_apply,
      id_eq, basisOuter, of_apply, mul_ite, mul_zero]
    have hπL : πL (Fin.castLE (min_le_left kL kR) k) =
        Fin.castLE (min_le_left kL kR) (π k) := by
      have hk : ((Fin.castLE (min_le_left kL kR) k : Fin kL) : ℕ) < min kL kR := k.isLt
      ext
      simp only [πL, extendFinPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
      rfl
    have hπR : πR (Fin.castLE (min_le_right kL kR) k) =
        Fin.castLE (min_le_right kL kR) (π k) := by
      have hk : ((Fin.castLE (min_le_right kL kR) k : Fin kR) : ℕ) < min kL kR := k.isLt
      ext
      simp only [πR, extendFinPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
      rfl
    rw [Finset.sum_eq_single (Fin.castLE (min_le_right kL kR) (π k)),
      Finset.sum_eq_single (Fin.castLE (min_le_left kL kR) (π k)),
      Finset.sum_eq_single (Fin.castLE (min_le_right kL kR) k),
      Finset.sum_eq_single (Fin.castLE (min_le_left kL kR) k)]
    · simp [hπL, hπR]
    · intro i _ hi
      simp [hi]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
    · intro j _ hj
      simp [hj]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
    · intro i _ hi
      simp [hi]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
    · intro j _ hj
      simp [hj]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  let eRem : Fin r ⊕ Fin (min kL kR - r) ≃ Fin (min kL kR) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrMin))
  have hS_split :
      S = (∑ p : Fin r, basisOuter (idx₁L p) (idx₁R p) (σ₁ p)) +
        (∑ q : Fin (min kL kR - r), basisOuter (idx₂L q) (idx₂R q) (σ₂ q)) := by
    dsimp only [S]
    rw [← eRem.sum_comp, Fintype.sum_sum_type]
    rfl
  have hsplit :
      (U : Matrix (Fin kL) (Fin kL) ℝ) * S * (V : Matrix (Fin kR) (Fin kR) ℝ)ᵀ =
        U₁ * diagonal σ₁ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ := by
    rw [hS_split, Matrix.mul_add, Matrix.add_mul]
    rw [mul_sum_basisOuter_mul_transpose (U : Matrix (Fin kL) (Fin kL) ℝ)
      (V : Matrix (Fin kR) (Fin kR) ℝ) idx₁L idx₁R σ₁]
    rw [mul_sum_basisOuter_mul_transpose (U : Matrix (Fin kL) (Fin kL) ℝ)
      (V : Matrix (Fin kR) (Fin kR) ℝ) idx₂L idx₂R σ₂]
  exact ⟨hrMin, U, V, σ, U₁, V₁, σ₁, U₂, V₂, σ₂, hσ_pos, hσ_pos, hU₁, hV₁, hU₁₂, hV₁₂,
    hperm_svd.trans hsplit⟩

/-- **Existence of bundled `GenBalancedTruncation` from rank `≥ r`**: for ANY generalized LTI
system `(M, K, Φ, C)` with symmetric `M` and Gramian factors `R, L` satisfying
`r ≤ (Lᵀ * M * R).rank`, `Matrix.exists_orthogonal_tall_svd` produces a valid
`GenBalancedTruncation N l p r` with all `r` retained Hankel singular values strictly positive. -/
theorem exists_genBalancedTruncation_of_rank_le {N l p kL kR r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ)
    (hM : Mᵀ = M)
    (hP : IsGenControllabilityGramian M K Φ (R * Rᵀ))
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hr : r ≤ (Lᵀ * M * R).rank) :
    ∃ bt : GenBalancedTruncation N l p r,
      bt.M = M ∧ bt.K = K ∧ bt.Φ = Φ ∧ bt.C = C ∧
      bt.R * bt.Rᵀ = R * Rᵀ ∧ bt.L * bt.Lᵀ = L * Lᵀ := by
  obtain ⟨_, _, _, _, U₁, V₁, σ₁, U₂, V₂, σ₂, _, hσ₁, hU₁, hV₁, hU₁₂, hV₁₂, hSVD⟩ :=
    exists_orthogonal_svd_pos_of_rank_le M R L hr
  exact ⟨{
    kL := kL
    kR := kR
    kRem := min kL kR - r
    M := M
    K := K
    Φ := Φ
    C := C
    R := R
    L := L
    U₁ := U₁
    V₁ := V₁
    σ := σ₁
    U₂ := U₂
    V₂ := V₂
    σ₂ := σ₂
    symm_M := hM
    controllability_gramian := hP
    observability_gramian := hQ
    svd_eq := hSVD
    transpose_mul_U₁ := hU₁
    transpose_mul_V₁ := hV₁
    transpose_mul_U₁_U₂ := hU₁₂
    transpose_mul_V₁_V₂ := hV₁₂
    σ_pos := hσ₁
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RankExistence

/-! ### 2. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma sqrt_cons_four :
    Real.sqrt ((![4] : Fin 1 → ℝ) ⟨0, Nat.zero_lt_one⟩) = 2 := by
  rw [show ((![4] : Fin 1 → ℝ) ⟨0, Nat.zero_lt_one⟩) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma fin2_diag_svd (d₀ d₁ : ℝ) :
    diagonal ![d₀, d₁] =
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) * diagonal ![d₀] *
        (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ +
      (Matrix.of ![![(0 : ℝ)], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) * diagonal ![d₁] *
        (Matrix.of ![![(0 : ℝ)], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct]

private lemma fin2_basis_orth :
    (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) = 1 ∧
      (Matrix.of ![![(0 : ℝ)], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) = 1 ∧
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i; fin_cases j;
     simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply, Matrix.zero_apply,
       Fin.sum_univ_two, cons_val_zero, cons_val_one];
     norm_num)

/-- **Concrete `Fin 2` non-vacuity witness (`N = 2`, `r = 1`)**: for `M = 1`,
`K = diagonal ![1 / 2, 25 / 2]`, `Φ = diagonal ![4, 10]`, `C = diagonal ![1, 5]`,
`R = diagonal ![4, 2]`, and `L = 1`, the Hankel singular values are `4` and `2`, and rank-1
generalized balanced truncation produces `M_red = 1`, `K_red = diagonal ![1 / 2]`,
`P_red = Q_red = diagonal ![4]`, exact reduced Lyapunov balancing, and unconditional
Crank–Nicolson nonsingularity `IsUnit (1 + c • K_red)` for all `c ≥ 0`. -/
theorem btBalanced_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1;
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 25 / 2];
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10];
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5];
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2];
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1;
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]];
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]];
    let σ : Fin 1 → ℝ := ![4];
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let M_red := btReducedMass T₁ M T₂;
    let K_red := btReducedStiffness T₁ K T₂;
    let Φ_red := btReducedInput T₁ M Φ;
    let C_red := btReducedOutput C T₂;
    let P_red := T₁ * M * (R * Rᵀ) * Mᵀ * T₁ᵀ;
    let Q_red := T₂ᵀ * Mᵀ * (L * Lᵀ) * M * T₂;
    IsGenControllabilityGramian M K Φ (R * Rᵀ) ∧
      IsGenObservabilityGramian M K C (L * Lᵀ) ∧
      M_red = 1 ∧
      K_red = diagonal ![1 / 2] ∧
      P_red = diagonal ![4] ∧
      Q_red = diagonal ![4] ∧
      -K_red * diagonal σ - diagonal σ * K_redᵀ + Φ_red * Φ_redᵀ = 0 ∧
      -K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0 ∧
      (∀ c : ℝ, 0 ≤ c → IsUnit (1 + c • K_red)) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 25 / 2]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10]
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ : Fin 1 → ℝ := ![4]
  let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let σ₂ : Fin 1 → ℝ := ![2]
  have hP : IsGenControllabilityGramian M K Φ (R * Rᵀ) := by
    rw [isGenControllabilityGramian_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, Φ, R] <;> norm_num
  have hQ : IsGenObservabilityGramian M K C (L * Lᵀ) := by
    rw [isGenObservabilityGramian_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, C, L] <;> norm_num
  have hLMR : Lᵀ * M * R = diagonal ![4, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, L, R]
  have hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ :=
    hLMR.trans (fin2_diag_svd 4 2)
  have hU₁ : U₁ᵀ * U₁ = 1 := fin2_basis_orth.1
  have hV₁ : V₁ᵀ * V₁ = 1 := fin2_basis_orth.1
  have hU₁₂ : U₁ᵀ * U₂ = 0 := fin2_basis_orth.2.2
  have hV₁₂ : V₁ᵀ * V₂ = 0 := fin2_basis_orth.2.2
  have hσ : ∀ i : Fin 1, 0 < σ i := fun i ↦ by fin_cases i; norm_num [σ]
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  have hT₁ : T₁ = Matrix.of ![![1 / 2, 0]] := by
    ext i j; fin_cases i; fin_cases j <;>
      simp only [T₁, btProjLeft_def, L, U₁, σ, Matrix.mul_apply, diagonal_apply, transpose_apply,
        Matrix.one_apply, of_apply, Fin.sum_univ_two, Fin.sum_univ_one, cons_val_zero,
        cons_val_one] <;>
      rw [sqrt_cons_four] <;>
      norm_num
  have hT₂ : T₂ = Matrix.of ![![2], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [T₂, btProjRight_def, R, V₁, σ, Matrix.mul_apply, diagonal_apply, of_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, cons_val_zero, cons_val_one] <;>
      rw [sqrt_four] <;>
      norm_num
  have hMred : btReducedMass T₁ M T₂ = 1 :=
    btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  have hKred : btReducedStiffness T₁ K T₂ = diagonal ![1 / 2] := by
    ext i j; fin_cases i; fin_cases j
    simp only [btReducedStiffness_def, hT₁, hT₂, K, Matrix.mul_apply, diagonal_apply, of_apply,
      Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hPred : T₁ * M * (R * Rᵀ) * Mᵀ * T₁ᵀ = diagonal ![4] := by
    ext i j; fin_cases i; fin_cases j
    simp only [hT₁, M, R, Matrix.mul_apply, diagonal_apply, transpose_apply, Matrix.one_apply,
      of_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hQred : T₂ᵀ * Mᵀ * (L * Lᵀ) * M * T₂ = diagonal ![4] := by
    ext i j; fin_cases i; fin_cases j
    simp only [hT₂, M, L, Matrix.mul_apply, transpose_apply, Matrix.one_apply, of_apply,
      Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  refine ⟨hP, hQ, hMred, hKred, hPred, hQred,
    isGenControllabilityGramian_btReduced M K Φ R L U₁ V₁ σ U₂ V₂ σ₂ hP hSVD hU₁ hU₁₂ hσ,
    isGenObservabilityGramian_btReduced M K C R L U₁ V₁ σ U₂ V₂ σ₂ hQ hSVD hV₁ hV₁₂ hσ,
    fun c hc ↦ isUnit_one_add_smul_btReducedStiffness M K C R L U₁ V₁ σ U₂ V₂ σ₂
      hQ hSVD hV₁ hV₁₂ hσ hc⟩

/-- **Sharpness witness on `Fin 2` (swapping `(U₁, L)` with `(V₁, R)` breaks balancing)**:
on the exact `Fin 2` system of `btBalanced_witness_fin_two`, swapping `(U₁, L)` with `(V₁, R)` in
the projection formulas produces swapped projectors `T₁' = btProjLeft R V₁ σ` and
`T₂' = btProjRight L U₁ σ` for which `P_red' = diagonal ![64] ≠ diagonal ![1 / 4] = Q_red'`,
and both reduced Lyapunov equations fail for `diagonal σ = diagonal ![4]`. -/
theorem btBalanced_swap_sharpness_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1;
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 25 / 2];
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10];
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5];
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2];
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1;
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]];
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]];
    let σ : Fin 1 → ℝ := ![4];
    let T₁' := btProjLeft R V₁ σ;
    let T₂' := btProjRight L U₁ σ;
    let K_red' := btReducedStiffness T₁' K T₂';
    let Φ_red' := btReducedInput T₁' M Φ;
    let C_red' := btReducedOutput C T₂';
    let P_red' := T₁' * M * (R * Rᵀ) * Mᵀ * T₁'ᵀ;
    let Q_red' := T₂'ᵀ * Mᵀ * (L * Lᵀ) * M * T₂';
    P_red' = diagonal ![64] ∧
      Q_red' = diagonal ![1 / 4] ∧
      P_red' ≠ Q_red' ∧
      -K_red' * diagonal σ - diagonal σ * K_red'ᵀ + Φ_red' * Φ_red'ᵀ ≠ 0 ∧
      -K_red'ᵀ * diagonal σ - diagonal σ * K_red' + C_red'ᵀ * C_red' ≠ 0 := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 25 / 2]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10]
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ : Fin 1 → ℝ := ![4]
  set T₁' := btProjLeft R V₁ σ
  set T₂' := btProjRight L U₁ σ
  have hT₁' : T₁' = Matrix.of ![![2, 0]] := by
    ext i j; fin_cases i; fin_cases j <;>
      simp only [T₁', btProjLeft_def, R, V₁, σ, Matrix.mul_apply, diagonal_apply, transpose_apply,
        of_apply, Fin.sum_univ_two, Fin.sum_univ_one, cons_val_zero, cons_val_one] <;>
      rw [sqrt_cons_four] <;>
      norm_num
  have hT₂' : T₂' = Matrix.of ![![1 / 2], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [T₂', btProjRight_def, L, U₁, σ, Matrix.mul_apply, diagonal_apply, Matrix.one_apply,
        of_apply, Fin.sum_univ_two, Fin.sum_univ_one, cons_val_zero, cons_val_one] <;>
      rw [sqrt_four] <;>
      norm_num
  have hPred' : T₁' * M * (R * Rᵀ) * Mᵀ * T₁'ᵀ = diagonal ![64] := by
    ext i j; fin_cases i; fin_cases j
    simp only [hT₁', M, R, Matrix.mul_apply, diagonal_apply, transpose_apply, Matrix.one_apply,
      of_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hQred' : T₂'ᵀ * Mᵀ * (L * Lᵀ) * M * T₂' = diagonal ![1 / 4] := by
    ext i j; fin_cases i; fin_cases j
    simp only [hT₂', M, L, Matrix.mul_apply, transpose_apply, Matrix.one_apply, of_apply,
      Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hPQ_ne : T₁' * M * (R * Rᵀ) * Mᵀ * T₁'ᵀ ≠ T₂'ᵀ * Mᵀ * (L * Lᵀ) * M * T₂' := by
    rw [hPred', hQred']
    intro h
    have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) h
    norm_num at h00
  have hKred' : btReducedStiffness T₁' K T₂' = diagonal ![1 / 2] := by
    ext i j; fin_cases i; fin_cases j
    simp only [btReducedStiffness_def, hT₁', hT₂', K, Matrix.mul_apply, diagonal_apply, of_apply,
      Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hΦred' : btReducedInput T₁' M Φ * (btReducedInput T₁' M Φ)ᵀ = diagonal ![64] := by
    ext i j; fin_cases i; fin_cases j
    simp only [btReducedInput_def, hT₁', M, Φ, Matrix.mul_apply, diagonal_apply, transpose_apply,
      Matrix.one_apply, of_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hCred' : (btReducedOutput C T₂')ᵀ * btReducedOutput C T₂' = diagonal ![1 / 4] := by
    ext i j; fin_cases i; fin_cases j
    simp only [btReducedOutput_def, hT₂', C, Matrix.mul_apply, diagonal_apply, transpose_apply,
      of_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hctrl_ne :
      -(btReducedStiffness T₁' K T₂') * diagonal σ -
        diagonal σ * (btReducedStiffness T₁' K T₂')ᵀ +
        (btReducedInput T₁' M Φ) * (btReducedInput T₁' M Φ)ᵀ ≠ 0 := by
    rw [hKred', hΦred']
    intro h
    have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) h
    simp [σ] at h00
    norm_num at h00
  have hobs_ne :
      -(btReducedStiffness T₁' K T₂')ᵀ * diagonal σ -
        diagonal σ * (btReducedStiffness T₁' K T₂') +
        (btReducedOutput C T₂')ᵀ * (btReducedOutput C T₂') ≠ 0 := by
    rw [hKred', hCred']
    intro h
    have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) h
    simp [σ] at h00
    norm_num at h00
  exact ⟨hPred', hQred', hPQ_ne, hctrl_ne, hobs_ne⟩

/-- **Non-identity mass matrix witness on `Fin 2` (`M = diagonal ![2, 1]`, `N = 2`, `r = 1`)**:
verifies generalized balanced truncation with nontrivial mass matrix `M = diagonal ![2, 1]`,
`M_red = 1`, `K_red = diagonal ![1 / 2]`, exact generalized Lyapunov balancing with `diagonal ![4]`,
and unconditional Crank–Nicolson invertibility. -/
theorem btBalanced_general_mass_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1];
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 25 / 2];
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10];
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5];
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2];
    let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1];
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]];
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]];
    let σ : Fin 1 → ℝ := ![4];
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let M_red := btReducedMass T₁ M T₂;
    let K_red := btReducedStiffness T₁ K T₂;
    let Φ_red := btReducedInput T₁ M Φ;
    let C_red := btReducedOutput C T₂;
    IsGenControllabilityGramian M K Φ (R * Rᵀ) ∧
      IsGenObservabilityGramian M K C (L * Lᵀ) ∧
      M_red = 1 ∧
      K_red = diagonal ![1 / 2] ∧
      -K_red * diagonal σ - diagonal σ * K_redᵀ + Φ_red * Φ_redᵀ = 0 ∧
      -K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0 ∧
      (∀ c : ℝ, 0 ≤ c → IsUnit (M_red + c • K_red)) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 25 / 2]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10]
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ : Fin 1 → ℝ := ![4]
  let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let σ₂ : Fin 1 → ℝ := ![2]
  have hP : IsGenControllabilityGramian M K Φ (R * Rᵀ) := by
    rw [isGenControllabilityGramian_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, Φ, R] <;> norm_num
  have hQ : IsGenObservabilityGramian M K C (L * Lᵀ) := by
    rw [isGenObservabilityGramian_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, C, L] <;> norm_num
  have hLMR : Lᵀ * M * R = diagonal ![4, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, L, R]
  have hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ :=
    hLMR.trans (fin2_diag_svd 4 2)
  have hU₁ : U₁ᵀ * U₁ = 1 := fin2_basis_orth.1
  have hV₁ : V₁ᵀ * V₁ = 1 := fin2_basis_orth.1
  have hU₁₂ : U₁ᵀ * U₂ = 0 := fin2_basis_orth.2.2
  have hV₁₂ : V₁ᵀ * V₂ = 0 := fin2_basis_orth.2.2
  have hσ : ∀ i : Fin 1, 0 < σ i := fun i ↦ by fin_cases i; norm_num [σ]
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  have hT₁ : T₁ = Matrix.of ![![1 / 4, 0]] := by
    ext i j; fin_cases i; fin_cases j <;>
      simp only [T₁, btProjLeft_def, L, U₁, σ, Matrix.mul_apply, diagonal_apply, transpose_apply,
        of_apply, Fin.sum_univ_two, Fin.sum_univ_one, cons_val_zero, cons_val_one] <;>
      rw [sqrt_cons_four] <;>
      norm_num
  have hT₂ : T₂ = Matrix.of ![![2], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [T₂, btProjRight_def, R, V₁, σ, Matrix.mul_apply, diagonal_apply, of_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, cons_val_zero, cons_val_one] <;>
      rw [sqrt_four] <;>
      norm_num
  have hMred : btReducedMass T₁ M T₂ = 1 :=
    btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  have hKred : btReducedStiffness T₁ K T₂ = diagonal ![1 / 2] := by
    ext i j; fin_cases i; fin_cases j
    simp only [btReducedStiffness_def, hT₁, hT₂, K, Matrix.mul_apply, diagonal_apply, of_apply,
      Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  refine ⟨hP, hQ, hMred, hKred,
    isGenControllabilityGramian_btReduced M K Φ R L U₁ V₁ σ U₂ V₂ σ₂ hP hSVD hU₁ hU₁₂ hσ,
    isGenObservabilityGramian_btReduced M K C R L U₁ V₁ σ U₂ V₂ σ₂ hQ hSVD hV₁ hV₁₂ hσ,
    fun c hc ↦ isUnit_btReducedMass_add_smul_btReducedStiffness M K C R L U₁ V₁ σ U₂ V₂ σ₂
      hQ hSVD hU₁ hV₁ hU₁₂ hV₁₂ hσ hc⟩

end Witnesses

end NumericalAnalysis
