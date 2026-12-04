module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Multilinear Rank, CP Rank, and Exact Multilinear-Rank Tucker Core Bounds

Multilinear unfolding ranks, coordinate canonical polyadic (CP) tensor rank, equivalence with
`PiTensorProduct.tensorRank`, mode-rank lower bounds, exact multilinear-rank Tucker core
decomposition with left inverses, and the complementary multilinear-rank product upper bound over
arbitrary fields.

## Main declarations

* `LinearAlgebra.Tensor.MultilinearRank.multilinearRank`,
  `LinearAlgebra.Tensor.MultilinearRank.cpRank`,
  `LinearAlgebra.Tensor.MultilinearRank.cpRank_eq_piTensorProduct_tensorRank`: unfolding rank, CP
  rank, and equivalence with `PiTensorProduct.tensorRank`.
* `LinearAlgebra.Tensor.MultilinearRank.modeRank_le_cpRank`,
  `LinearAlgebra.Tensor.MultilinearRank.exists_exactMultilinearRank_tucker_leftInv`,
  `LinearAlgebra.Tensor.MultilinearRank.exists_exactMultilinearRank_tucker`,
  `LinearAlgebra.Tensor.MultilinearRank.cpRank_le_prod_multilinearRank_compl`: mode-rank lower
  bound, exact Tucker core of shape `fun j ↦ multilinearRank A j`, and complementary product
  upper bound.
-/

public section

namespace LinearAlgebra.Tensor.MultilinearRank

/-! ### 1. Multilinear rank and canonical polyadic (CP) rank -/

section MultilinearAndCPRank

/-- The mode-`k` multilinear rank (unfolding rank) of a `d`-way coordinate tensor `A`, defined as
the matrix rank of `Matrix.modeUnfold k A`. -/
@[expose] noncomputable def multilinearRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) : ℕ :=
    (Matrix.modeUnfold k A).rank

/-- Definitional expansion of `multilinearRank`. -/
theorem multilinearRank_def {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) : multilinearRank A k
    = (Matrix.modeUnfold k A).rank := rfl

private lemma modeUnfold_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R] (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → R) : Matrix.modeUnfold k A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hval : Matrix.modeUnfold k A (i k) (fun j : {j : Fin d // j ≠ k} ↦ i j.1) = 0 := by
    rw [h]; rfl
  have hidx : (fun j : Fin d ↦ if hjk : j = k then hjk ▸ i k else i j) = i := funext fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; exact dite_eq_left rfl
    · exact dite_eq_right hjk
  simpa [Matrix.modeUnfold_apply, hidx] using hval

private lemma matrix_rank_eq_zero_iff {m n K : Type*} [Field K] [Fintype n] (M : Matrix m n K) :
    M.rank = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩; rw [Matrix.rank_eq_finrank_span_cols] at h
  have : FiniteDimensional K (Submodule.span K (Set.range M.col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range M.col)
  have hbot : Submodule.span K (Set.range M.col) = ⊥ := Submodule.finrank_eq_zero.mp h; ext i j
  have hj : M.col j ∈ (⊥ : Submodule K (m → K)) := hbot ▸ Submodule.subset_span ⟨j, rfl⟩
  exact congr_fun ((Submodule.mem_bot K).mp hj) i

/-- The mode-`k` multilinear rank of the zero tensor is `0`. -/
@[simp, grind =] theorem multilinearRank_zero {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [Nontrivial K] (k : Fin d) : multilinearRank (0 : ((j : Fin d) → Fin (n j)) → K) k =
    0 := by rw [multilinearRank_def]; exact Matrix.rank_zero

/-- Over a field `K`, `multilinearRank A k = 0` holds if and only if `A = 0`. -/
@[simp, grind =] theorem multilinearRank_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank A k = 0 ↔ A = 0 := by
  rw [multilinearRank_def, matrix_rank_eq_zero_iff, modeUnfold_eq_zero_iff]

/-- Each mode-`k` multilinear rank is bounded above by the corresponding mode dimension `n k`. -/
theorem multilinearRank_le_dim {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank A k
    ≤ n k := by
  rw [multilinearRank_def]
  simpa only [Fintype.card_fin] using (Matrix.modeUnfold k A).rank_le_card_height

/-- Each mode-`k` multilinear rank is bounded above by the product of the complementary mode
dimensions. -/
theorem multilinearRank_le_prod_compl {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank A k
    ≤ ∏ j : {j : Fin d // j ≠ k}, n j.1 := by
  rw [multilinearRank_def]
  simpa only [Fintype.card_pi, Fintype.card_fin] using (Matrix.modeUnfold k A).rank_le_card_width

/-- Scalar multiplication does not increase `multilinearRank` over a field `K`. -/
theorem multilinearRank_smul_le {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] (c : K)
    (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank (c • A) k ≤ multilinearRank
    A k := by
  rw [multilinearRank_def, multilinearRank_def]
  change (c • Matrix.modeUnfold k A).rank ≤ (Matrix.modeUnfold k A).rank
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have : FiniteDimensional K (Submodule.span K (Set.range (Matrix.modeUnfold k A).col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
    hj ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩))

/-- Over a field `K`, nonzero scalar multiplication preserves `multilinearRank`. -/
theorem multilinearRank_smul {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank (c • A) k = multilinearRank
    A k := by
  rw [multilinearRank_def, multilinearRank_def]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

/-- Subadditivity of `multilinearRank` over a field `K`. -/
theorem multilinearRank_add_le {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (A B : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank (A + B) k ≤
    multilinearRank A k + multilinearRank B k := by
  simp only [multilinearRank_def, Matrix.rank_eq_finrank_span_cols]
  let SA := Submodule.span K (Set.range (Matrix.modeUnfold k A).col)
  let SB := Submodule.span K (Set.range (Matrix.modeUnfold k B).col)
  have : FiniteDimensional K SA := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K SB := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K ↥(SA ⊔ SB) := Submodule.finiteDimensional_sup SA SB
  have hle : Submodule.span K (Set.range (Matrix.modeUnfold k (A + B)).col) ≤ SA ⊔ SB :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  have hmono := Submodule.finrank_mono hle
  change Module.finrank K ↥(Submodule.span K (Set.range (Matrix.modeUnfold k (A + B)).col)) ≤
    Module.finrank K ↥SA + Module.finrank K ↥SB
  omega

/-- Every rank-one outer product has mode-`k` multilinear rank at most `1`. -/
theorem multilinearRank_outerProd_le_one {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (u : (j : Fin d) → Fin (n j) → K) (k : Fin d) : multilinearRank
    (Matrix.outerProd u) k ≤ 1 := by
  rw [multilinearRank_def, Matrix.modeUnfold_outerProd]; exact Matrix.rank_vecMulVec_le _ _

/-- Over a field `K`, every nonzero rank-one outer product has mode-`k` multilinear rank `1`. -/
theorem multilinearRank_outerProd_eq_one {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    {u : (j : Fin d) → Fin (n j) → K} (hu : Matrix.outerProd u ≠ 0) (k : Fin d) : multilinearRank
    (Matrix.outerProd u) k = 1 := by
  have hle := multilinearRank_outerProd_le_one u k
  have hne := mt (multilinearRank_eq_zero_iff (Matrix.outerProd u) k).mp hu; omega

/-- Exact value of `multilinearRank (Matrix.outerProd u) k` over a field `K`. -/
theorem multilinearRank_outerProd {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (u : (j : Fin d) → Fin (n j) → K) (k : Fin d) : multilinearRank (Matrix.outerProd u) k = @ite
    ℕ (Matrix.outerProd u = 0) (Classical.propDecidable _) 0 1 := by
  by_cases h : Matrix.outerProd u = 0 <;> simp [h, multilinearRank_outerProd_eq_one]

/-- The canonical polyadic (CP) rank of a coordinate tensor `A`, delegating to `Matrix.cpRank`. -/
@[expose] noncomputable def cpRank {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) : ℕ := Matrix.cpRank A

/-- Definitional expansion of `cpRank`. -/
theorem cpRank_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) : cpRank A = Matrix.cpRank A := rfl

/-- The CP rank of the zero tensor is `0`. -/
@[simp, grind =] theorem cpRank_zero {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R] : cpRank
    (0 : ((k : Fin d) → Fin (n k)) → R) = 0 := Matrix.cpRank_zero

/-- A coordinate tensor has CP rank `0` if and only if it is the zero tensor. -/
@[simp, grind =] theorem cpRank_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) : cpRank A = 0 ↔ A = 0 := Matrix.cpRank_eq_zero_iff

/-- The CP rank of any coordinate tensor is bounded above by the product of its mode dimensions.
-/
theorem cpRank_le_dim {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) : cpRank A ≤ ∏ k : Fin d, n k := Matrix.cpRank_le_prod A

/-- Scalar multiplication does not increase CP rank. -/
theorem cpRank_smul_le {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R] (c : R)
    (A : ((k : Fin d) → Fin (n k)) → R) : cpRank (c • A) ≤ cpRank A := Matrix.cpRank_smul_le c A

/-- Over a field `K`, nonzero scalar multiplication preserves CP rank. -/
theorem cpRank_smul {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (A : ((k : Fin d) → Fin (n k)) → K) : cpRank (c • A) = cpRank A := Matrix.cpRank_smul_eq hc A

/-- Subadditivity of CP rank. -/
theorem cpRank_add_le {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A B : ((k : Fin d) → Fin (n k)) → R) : cpRank (A + B) ≤ cpRank A + cpRank B :=
    Matrix.cpRank_add_le A B

/-- Every rank-one outer product has CP rank at most `1`. -/
theorem cpRank_outerProd_le_one {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (k : Fin d) → Fin (n k) → R) : cpRank (Matrix.outerProd u) ≤ 1 :=
    Matrix.cpRank_outerProd_le_one u

/-- Every nonzero rank-one outer product has CP rank `1`. -/
theorem cpRank_outerProd_eq_one {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {u : (k : Fin d) → Fin (n k) → R} (hu : Matrix.outerProd u ≠ 0) : cpRank (Matrix.outerProd u)
    = 1 := Matrix.cpRank_outerProd_eq_one hu

/-- Exact value of `cpRank (Matrix.outerProd u)`. -/
theorem cpRank_outerProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (k : Fin d) → Fin (n k) → R) : cpRank (Matrix.outerProd u) = @ite ℕ
    (Matrix.outerProd u = 0) (Classical.propDecidable _) 0 1 := by
  by_cases h : Matrix.outerProd u = 0 <;> simp [h, cpRank_outerProd_eq_one]

private lemma outerProd_eq_coordSegreMap {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (k : Fin d) → Fin (n k) → R) : Matrix.outerProd u = PiTensorProduct.coordSegreMap R
    (fun k ↦ Fin (n k)) u := by
  ext p; rw [Matrix.outerProd_apply, PiTensorProduct.coordSegreMap_apply]

/-- For positive tensor order `0 < d`, coordinate `cpRank` coincides with
`PiTensorProduct.tensorRank` across `(PiTensorProduct.piFunEquiv _).symm`. -/
theorem cpRank_eq_piTensorProduct_tensorRank {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ} {K : Type*}
    [CommSemiring K] (A : ((k : Fin d) → Fin (n k)) → K) : cpRank A = PiTensorProduct.tensorRank K
    (fun k : Fin d ↦ Fin (n k) → K) ((PiTensorProduct.piFunEquiv (R :=
    K) (fun k : Fin d ↦ Fin (n k))).symm A) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; have hiff : ∀ r : ℕ, Matrix.IsCPDecomp A r ↔
      PiTensorProduct.HasTensorRankAtMost K (fun k : Fin d ↦ Fin (n k) → K) r
        ((PiTensorProduct.piFunEquiv (R := K) (fun k : Fin d ↦ Fin (n k))).symm A) := fun r ↦ by
    rw [Matrix.isCPDecomp_iff_unweighted hd, PiTensorProduct.hasTensorRankAtMost_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
    · rw [hu, map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [outerProd_eq_coordSegreMap, PiTensorProduct.piFunEquiv_symm_coordSegreMap]
    · have h1 := congrArg (PiTensorProduct.piFunEquiv (R := K) (fun k : Fin d ↦ Fin (n k))) hu
      rw [LinearEquiv.apply_symm_apply, map_sum] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun a _ ↦ by
        rw [PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap, outerProd_eq_coordSegreMap])
  rw [cpRank_def]
  exact le_antisymm (by rw [Matrix.cpRank_le_iff, hiff, ← PiTensorProduct.tensorRank_le_iff])
    (by rw [PiTensorProduct.tensorRank_le_iff, ← hiff, ← Matrix.cpRank_le_iff])

end MultilinearAndCPRank

/-! ### 2. Rank inequalities and exact Tucker core decomposition over arbitrary fields -/

section TuckerCoreBounds

/-- Every mode-`k` multilinear rank is bounded above by the CP rank. -/
theorem modeRank_le_cpRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : multilinearRank A k
    ≤ cpRank A := Matrix.rank_modeUnfold_le_cpRank k A

private lemma multilinearContract_prefix_eq_of_forall_modeEndo {d : ℕ} {n : Fin d → ℕ}
    {K : Type*} [CommRing K] (Q : (j : Fin d) → Matrix (Fin (n j)) (Fin (n j)) K)
    (A : ((j : Fin d) → Fin (n j)) → K) (hQ : ∀ j : Fin d, Matrix.modeEndo j (Q j) A = A) :
    ∀ s : ℕ, s ≤ d → Matrix.multilinearContract (fun j : Fin d ↦ if j.1 < s then Q j else 1) A = A
  | 0, _ => by
    have h1 : (fun j : Fin d ↦ if j.1 < 0 then Q j else 1) = fun _ ↦ 1 := funext fun j ↦ by simp
    rw [h1, Matrix.multilinearContract_one]
  | s + 1, hs => by
    have hprev := multilinearContract_prefix_eq_of_forall_modeEndo Q A hQ s (Nat.le_of_succ_le hs)
    let k : Fin d := ⟨s, hs⟩
    let R_s : (j : Fin d) → Matrix (Fin (n j)) (Fin (n j)) K := fun j ↦ if j.1 < s then Q j else 1
    have hfac : (fun j : Fin d ↦ if j.1 < s + 1 then Q j else 1) =
        fun j ↦ R_s j * Matrix.singleModeEndo (Θ := fun j ↦ Fin (n j)) k (Q k) j := by
      funext j; by_cases hj : j = k
      · subst hj; simp [R_s, k]
      · have hne : j.1 ≠ s := fun h ↦ hj (Fin.ext h)
        have hlt_iff : j.1 < s + 1 ↔ j.1 < s := by omega
        simp [R_s, Matrix.singleModeEndo_ne (Θ := fun j ↦ Fin (n j)) k (Q k) hj, hlt_iff]
    rw [hfac, ← Matrix.multilinearContract_multilinearContract, ← Matrix.modeEndo_def, hQ k]
    exact hprev

/-- **Exact multilinear-rank Tucker decomposition with left inverses**: over any field `K`, every
coordinate tensor `A` admits factor matrices `P j` of exact rank `multilinearRank A j`, left
inverses `L j` with `L j * P j = 1`, and core `G = Matrix.multilinearContract L A` of shape `fun j
↦ multilinearRank A j` satisfying `A = Matrix.multilinearContract P G`. -/
theorem exists_exactMultilinearRank_tucker_leftInv {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (A : ((j : Fin d) → Fin (n j)) → K) : ∃
    (P : (j : Fin d) → Matrix (Fin (n j)) (Fin (multilinearRank A j)) K)
    (L : (j : Fin d) → Matrix (Fin (multilinearRank A j)) (Fin (n j)) K)
    (G : ((j : Fin d) → Fin (multilinearRank A j)) → K), A = Matrix.multilinearContract P G ∧ G =
    Matrix.multilinearContract L A ∧ (∀ j : Fin d, L j * P j = 1) ∧
    (∀ j : Fin d, (P j).rank = multilinearRank A j) := by classical
  let S := fun j : Fin d ↦ Submodule.span K (Set.range (Matrix.modeUnfold j A).col)
  have hfin : ∀ j : Fin d, Module.finrank K (S j) = multilinearRank A j :=
    fun j ↦ (Matrix.rank_eq_finrank_span_cols (Matrix.modeUnfold j A)).symm
  let b := fun j : Fin d ↦ (Module.finBasis K (S j)).reindex (finCongr (hfin j))
  let P : (j : Fin d) → Matrix (Fin (n j)) (Fin (multilinearRank A j)) K :=
    fun j ↦ Matrix.of fun i s ↦ (b j s : Fin (n j) → K) i
  choose E hE_eq using fun j : Fin d ↦ LinearMap.exists_extend (b j).equivFun.toLinearMap
  let L : (j : Fin d) → Matrix (Fin (multilinearRank A j)) (Fin (n j)) K :=
    fun j ↦ LinearMap.toMatrix' (E j)
  have hE_sub : ∀ (j : Fin d) (v : S j), E j (v : Fin (n j) → K) = (b j).repr v :=
    fun j v ↦ by simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hE_eq j) v
  have hPL_mem : ∀ (j : Fin d) (v : Fin (n j) → K), v ∈ S j → Matrix.mulVec (P j * L j) v = v :=
    fun j v hv ↦ by
      rw [← Matrix.mulVec_mulVec]; ext i
      have hLv : Matrix.mulVec (L j) v = (b j).repr ⟨v, hv⟩ := by
        simpa [L, LinearMap.toMatrix'_mulVec] using hE_sub j ⟨v, hv⟩
      have hrepr := congr_fun (congrArg Subtype.val ((b j).sum_repr ⟨v, hv⟩)) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hrepr
      rw [Matrix.mulVec, dotProduct, hLv]; simpa [P, mul_comm] using hrepr
  have hmodeEndo : ∀ j : Fin d, Matrix.modeEndo j (P j * L j) A = A := fun j ↦ by
    ext i; rw [Matrix.modeEndo_apply]
    let rest : (t : {t : Fin d // t ≠ j}) → Fin (n t) := fun t ↦ i t.1
    let v : Fin (n j) → K := (Matrix.modeUnfold j A).col rest
    have hv_eq : ∀ a : Fin (n j), v a = A (Function.update i j a) :=
      fun a ↦ by simp only [v, Matrix.col_apply, Matrix.modeUnfold_apply]; congr 1
    have hmul := congr_fun (hPL_mem j v (Submodule.subset_span ⟨rest, rfl⟩)) (i j)
    rw [Matrix.mulVec, dotProduct] at hmul; simp_rw [hv_eq,
      Function.update_eq_self] at hmul; exact hmul
  have hLP : ∀ j : Fin d, L j * P j = 1 := fun j ↦ by
    ext s t; have hmul : (L j * P j) s t = Matrix.mulVec (L j) (b j t : Fin (n j) → K) s := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
    rw [hmul, LinearMap.toMatrix'_mulVec, hE_sub j (b j t)]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hPrank : ∀ j : Fin d, (P j).rank = multilinearRank A j := fun j ↦ by
    refine le_antisymm (by simpa using (P j).rank_le_card_width) ?_
    have h1 := congrArg Matrix.rank (hLP j); rw [Matrix.rank_one, Fintype.card_fin] at h1
    have := Matrix.rank_mul_le_right (L j) (P j); omega
  refine ⟨P, L, Matrix.multilinearContract L A, ?_, rfl, hLP, hPrank⟩
  have hfull := multilinearContract_prefix_eq_of_forall_modeEndo (fun j ↦ P j * L j) A
    hmodeEndo d le_rfl
  rw [show (fun j : Fin d ↦ if j.1 < d then P j * L j else 1) = fun j ↦ P j * L j from
    funext fun j ↦ by simp [j.isLt]] at hfull
  exact ((Matrix.multilinearContract_multilinearContract P L A).trans hfull).symm

/-- **Exact multilinear-rank Tucker core decomposition**: over any field `K`, every coordinate
tensor `A` admits a Tucker contraction `A = Matrix.multilinearContract P G` whose core `G` has
exact shape `fun j ↦ multilinearRank A j`. -/
theorem exists_exactMultilinearRank_tucker {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (A : ((j : Fin d) → Fin (n j)) → K) : ∃
    (P : (j : Fin d) → Matrix (Fin (n j)) (Fin (multilinearRank A j)) K)
    (G : ((j : Fin d) → Fin (multilinearRank A j)) → K), A = Matrix.multilinearContract P G := by
  obtain ⟨P, _, G, hA, -⟩ := exists_exactMultilinearRank_tucker_leftInv A; exact ⟨P, G, hA⟩

/-- **Complementary multilinear-rank product upper bound**: over any field `K`, for any mode `k :
Fin d`, `cpRank A` is bounded above by the product of the multilinear ranks of all complementary
modes `j ≠ k`. -/
theorem cpRank_le_prod_multilinearRank_compl {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (A : ((j : Fin d) → Fin (n j)) → K) (k : Fin d) : cpRank A ≤ ∏ j : {j : Fin d // j ≠ k},
    multilinearRank A j.1 := by classical
  obtain ⟨P, G, hA⟩ := exists_exactMultilinearRank_tucker A
  let r := fun j : Fin d ↦ multilinearRank A j
  let IdxCompl := (j : {j : Fin d // j ≠ k}) → Fin (r j.1)
  let R_terms := ∏ j : {j : Fin d // j ≠ k}, r j.1
  let e : Fin R_terms ≃ IdxCompl := (Fintype.equivFinOfCardEq (by simp [R_terms, IdxCompl])).symm
  let splitEquiv : ((j : Fin d) → Fin (r j)) ≃ Fin (r k) × IdxCompl :=
    { toFun := fun idx ↦ (idx k, fun j ↦ idx j.1),
      invFun := fun p j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩,
      left_inv := fun idx ↦ funext fun j ↦ by
        by_cases h : j = k
        · subst h; exact dite_eq_left rfl
        · exact dite_eq_right h
      right_inv := fun ⟨a, c⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  let u : Fin R_terms → (j : Fin d) → Fin (n j) → K := fun t j i ↦
    if h : j = k then ∑ a : Fin (r k), P k (h ▸ i) a * G (splitEquiv.symm (a, e t))
    else P j i ((e t) ⟨j, h⟩)
  refine Matrix.cpRank_le_of_isCPDecomp ⟨fun _ ↦ 1, u, ?_⟩; conv_lhs => rw [hA]
  ext ω; simp only [Finset.sum_apply, one_smul, Matrix.outerProd_apply,
    Matrix.multilinearContract_apply]
  rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hsub : ∀ f : Fin d →
    K, (∏ j ∈ Finset.univ.erase k, f j) = ∏ j : {j : Fin d // j ≠ k}, f j.1 :=
    fun f ↦ Finset.prod_subtype (Finset.univ.erase k)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j))) f
  have hrest : (∏ j ∈ Finset.univ.erase k, u t j (ω j)) =
      ∏ j : {j : Fin d // j ≠ k}, P j.1 (ω j.1) ((e t) j) :=
    (hsub _).trans (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [u, hj])
  rw [show u t k (ω k) = ∑ a : Fin (r k), P k (ω k) a * G (splitEquiv.symm (a, e t)) by simp [u],
    hrest, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprod : (∏ j : Fin d, P j (ω j) (splitEquiv.symm (a, e t) j)) =
      P k (ω k) a * ∏ j : {j : Fin d // j ≠ k}, P j.1 (ω j.1) ((e t) j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hsub]; congr 1
    · simp [splitEquiv]
    · exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [splitEquiv, hj]
  rw [hprod]; ring

end TuckerCoreBounds

end LinearAlgebra.Tensor.MultilinearRank
