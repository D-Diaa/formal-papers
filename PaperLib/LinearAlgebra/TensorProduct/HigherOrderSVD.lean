module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Mathlib.Data.Fintype.EquivFin

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Multilinear Rank, Higher-Order SVD, and Sequentially Truncated HOSVD

This module develops mode-`k` unfolding injectivity, algebraic laws, and Frobenius norm isometry,
the multilinear rank tuple `Matrix.multilinearRank` and its exact orthogonal Tucker
characterization, leading left singular factor extraction from `Matrix.FullSVD` and general
column-indexed matrices, and both the truncated HOSVD (`Matrix.truncatedHOSVD`) and Sequentially
Truncated HOSVD (`Matrix.seqTruncatedHOSVD`) with unconditional `√d` quasi-optimality in the
Frobenius norm.

## Mathematical background and literature

* L. R. Tucker, "Some mathematical notes on three-mode factor analysis", *Psychometrika* 31
  (1966), 279–311.
* L. De Lathauwer, B. De Moor, and J. Vandewalle, "A multilinear singular value decomposition",
  *SIAM J. Matrix Anal. Appl.* 21 (2000), no. 4, 1253–1278.
* T. G. Kolda and B. W. Bader, "Tensor decompositions and applications", *SIAM Rev.* 51 (2009),
  no. 3, 455–500.
* N. Vannieuwenhoven, R. Vandebril, and K. Meerbergen, "A new truncation strategy for the
  higher-order singular value decomposition", *SIAM J. Sci. Comput.* 34 (2012), no. 2,
  A1027–A1052.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2014.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Mode-`k` unfolding calculus and Frobenius isometry -/

section ModeUnfoldEquiv

/-- Mode-`k` unfolding is injective for every mode `k : Fin d`. -/
theorem modeUnfold_injective {R : Type*} {d : ℕ} {n : Fin d → ℕ} (k : Fin d) :
    Function.Injective (modeUnfold (R := R) (n := n) k) := fun _ _ h ↦ funext fun idx ↦ by
  simpa only [modeUnfold_apply, show (fun j ↦ if hj : j = k then hj ▸ idx k else idx j) = idx
    from funext fun j ↦ by split_ifs with hj <;> [subst hj; skip] <;> rfl] using
      congr_arg (fun M ↦ M (idx k) (fun j ↦ idx j.1)) h

@[simp, grind =]
theorem modeUnfold_zero {R : Type*} [Zero R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d) :
    modeUnfold k (0 : ((j : Fin d) → Fin (n j)) → R) = 0 := by ext i rest; simp [modeUnfold_apply]

@[simp, grind =]
theorem modeUnfold_eq_zero_iff {R : Type*} [Zero R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    {A : ((j : Fin d) → Fin (n j)) → R} : modeUnfold k A = 0 ↔ A = 0 :=
  ⟨fun h ↦ modeUnfold_injective k (h.trans (modeUnfold_zero k).symm), (· ▸ modeUnfold_zero k)⟩

/-- Mode-`k` unfolding commutes with entrywise tensor addition. -/
theorem modeUnfold_add {R : Type*} [Add R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A B : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (A + B) = modeUnfold k A + modeUnfold k B := by ext i rest; simp [modeUnfold_apply]

/-- Mode-`k` unfolding commutes with entrywise tensor subtraction. -/
theorem modeUnfold_sub {R : Type*} [Sub R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A B : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (A - B) = modeUnfold k A - modeUnfold k B := by ext i rest; simp [modeUnfold_apply]

/-- Mode-`k` unfolding commutes with scalar multiplication. -/
theorem modeUnfold_smul {S R : Type*} [SMul S R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (c : S)
    (A : ((j : Fin d) → Fin (n j)) → R) : modeUnfold k (c • A) = c • modeUnfold k A := by
  ext i rest; simp [modeUnfold_apply]

/-- Mode-`k` unfolding converts single-mode action `modeEndo k P` into left multiplication
by `P`. -/
theorem modeUnfold_modeEndo {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (P : Matrix (Fin (n k)) (Fin (n k)) R) (X : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (modeEndo k P X) = P * modeUnfold k X := by
  rw [modeEndo_def, modeUnfold_multilinearContract, singleModeEndo_same,
    show (fun j : {j : Fin d // j ≠ k} ↦
      singleModeEndo (Θ := fun d' ↦ Fin (n d')) k P j.1) = fun _ ↦ 1 from
        funext fun j ↦ singleModeEndo_ne (Θ := fun d' ↦ Fin (n d')) k P j.2,
    modeKronOp_one, transpose_one, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm isometry of mode-`k` unfolding. -/
theorem frobeniusNorm_modeUnfold_sq {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → ℝ) : ‖modeUnfold k A‖ ^ 2 = frobeniusNorm A ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, sq_frobeniusNorm,
    frobeniusInner_def, ← Fintype.sum_prod_type
      (f := fun p : Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ↦
        modeUnfold k A p.1 p.2 * modeUnfold k A p.1 p.2)]
  symm; let e := Equiv.piSplitAt k (fun j ↦ Fin (n j))
  refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
  rw [show modeUnfold k A (e idx).1 (e idx).2 = A idx by
    rw [modeUnfold_apply]; congr 1; funext j; split_ifs with hj <;> [subst hj; skip] <;> simp [e]]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm isometry of mode-`k` unfolding: `‖modeUnfold k A‖_F = frobeniusNorm A`. -/
theorem frobeniusNorm_modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → ℝ) : ‖modeUnfold k A‖ = frobeniusNorm A :=
  (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg A)).mp (frobeniusNorm_modeUnfold_sq k A)

end ModeUnfoldEquiv

/-! ### 2. Multilinear rank and exact orthogonal Tucker characterization -/

section MultilinearRank

/-- The multilinear (Tucker) rank tuple `k ↦ (modeUnfold k A).rank` of a `d`-way tensor `A`. -/
noncomputable def multilinearRank {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) : Fin d → ℕ := fun k ↦ (modeUnfold k A).rank

/-- Definitional expansion of `Matrix.multilinearRank`. -/
theorem multilinearRank_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) :
    multilinearRank A = fun k ↦ (modeUnfold k A).rank := by rfl

@[simp, grind =]
theorem multilinearRank_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) :
    multilinearRank A k = (modeUnfold k A).rank := by rfl

@[simp, grind =]
theorem multilinearRank_zero {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] : multilinearRank (0 : ((k : Fin d) → Fin (n k)) → K) = 0 := by
  funext k; rw [multilinearRank_apply, modeUnfold_zero, Matrix.rank_zero]; rfl

/-- Over a field `K` and for positive tensor order `0 < d`, `multilinearRank A = 0 ↔ A = 0`. -/
@[simp, grind =]
theorem multilinearRank_eq_zero_iff {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ} {K : Type*} [Field K]
    {A : ((k : Fin d) → Fin (n k)) → K} : multilinearRank A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, (· ▸ multilinearRank_zero)⟩
  let k₀ : Fin d := ⟨0, hd⟩
  have hrk : (modeUnfold k₀ A).rank = 0 := (multilinearRank_apply A k₀).symm.trans (congr_fun h k₀)
  have hbot : LinearMap.range (modeUnfold k₀ A).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk
  refine (modeUnfold_eq_zero_iff k₀).mp ?_; ext i rest; classical
  have hmem : (modeUnfold k₀ A).mulVecLin (Pi.single rest 1) ∈
      LinearMap.range (modeUnfold k₀ A).mulVecLin := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hmem; simpa [mulVec_single] using congr_fun hmem i

/-- Mode-`k` multilinear rank is bounded above by the ambient mode dimension `n k`. -/
theorem multilinearRank_le_dim {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank A k ≤ n k := by
  rw [multilinearRank_apply]; simpa using (modeUnfold k A).rank_le_card_height

/-- Mode-`k` multilinear rank is bounded above by the canonical polyadic rank `cpRank A`. -/
theorem multilinearRank_le_cpRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank A k ≤ cpRank A := rank_modeUnfold_le_cpRank k A

/-- Nonzero scalar multiplication over a field preserves `Matrix.multilinearRank`. -/
theorem multilinearRank_smul_eq {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] {a : K}
    (ha : a ≠ 0) (A : ((k : Fin d) → Fin (n k)) → K) :
    multilinearRank (a • A) = multilinearRank A := by
  funext k; rw [multilinearRank_apply, multilinearRank_apply, modeUnfold_smul]
  exact rank_smul_of_mem_nonZeroDivisors (modeUnfold k A) (mem_nonZeroDivisors_of_ne_zero ha)

/-- Mode-`k` multilinear rank of `multilinearContract U G` is bounded by `(U k).rank`. -/
theorem multilinearRank_multilinearContract_le_left {d : ℕ} {m r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K]
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (r j)) K)
    (G : ((j : Fin d) → Fin (r j)) → K) (k : Fin d) :
    multilinearRank (multilinearContract U G) k ≤ (U k).rank := by
  rw [multilinearRank_apply, modeUnfold_multilinearContract]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

/-- Mode-`k` multilinear rank of `multilinearContract U G` is bounded by `multilinearRank G k`. -/
theorem multilinearRank_multilinearContract_le_right {d : ℕ} {m r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K]
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (r j)) K)
    (G : ((j : Fin d) → Fin (r j)) → K) (k : Fin d) :
    multilinearRank (multilinearContract U G) k ≤ multilinearRank G k := by
  rw [multilinearRank_apply, multilinearRank_apply, modeUnfold_multilinearContract]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- All-mode multilinear contraction bounds mode-`k` multilinear rank by both the `k`-th factor
rank `(U k).rank` and the core multilinear rank `multilinearRank G k`. -/
theorem multilinearRank_multilinearContract_le {d : ℕ} {m r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K]
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (r j)) K)
    (G : ((j : Fin d) → Fin (r j)) → K) :
    (∀ k, multilinearRank (multilinearContract U G) k ≤ (U k).rank) ∧
      (∀ k, multilinearRank (multilinearContract U G) k ≤ multilinearRank G k) :=
  ⟨multilinearRank_multilinearContract_le_left U G,
    multilinearRank_multilinearContract_le_right U G⟩

/-- The evaluation of a Tucker decomposition of core shape `r` has mode-`k` multilinear rank at
most `r k` in every mode `k`. -/
theorem multilinearRank_tuckerDecomp_eval_le {d : ℕ} {n r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K] (T : TuckerDecomp d n r K) (k : Fin d) :
    multilinearRank T.eval k ≤ r k := by
  rw [TuckerDecomp.eval_def]
  exact (multilinearRank_multilinearContract_le_left T.factors T.core k).trans
    (T.factors k).rank_le_width

private lemma isOrthonormalCols_submatrix {m n p : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) {f : Fin p → Fin n} (hf : Function.Injective f) :
    (Q.submatrix id f).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext i j
  have hij : (Qᵀ * Q) (f i) (f j) = (1 : Matrix (Fin n) (Fin n) ℝ) (f i) (f j) := by
    rw [isOrthonormalCols_iff.mp hQ]
  simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using hij

/-- Any real `m × r₀` matrix `Q₀` with orthonormal columns extends for `r₀ ≤ r ≤ m` to a real
`m × r` orthonormal-column matrix `Q` via an isometric column embedding `Q₀ = Q * E`. -/
theorem exists_orthonormalCols_extension {m r₀ r : ℕ} (hr₀ : r₀ ≤ r) (hr : r ≤ m)
    {Q₀ : Matrix (Fin m) (Fin r₀) ℝ} (hQ₀ : Q₀.IsOrthonormalCols) :
    ∃ (Q : Matrix (Fin m) (Fin r) ℝ) (E : Matrix (Fin r) (Fin r₀) ℝ),
      Q.IsOrthonormalCols ∧ E.IsOrthonormalCols ∧ Q₀ = Q * E := by
  obtain ⟨Q_full, R_full, hQ_full, hR_full, hQR⟩ := exists_real_qr Q₀
  let Q := Q_full.submatrix id (Fin.castLE hr)
  let E := R_full.submatrix (Fin.castLE hr) id
  have hQ : Q.IsOrthonormalCols := isOrthonormalCols_submatrix
    (isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ_full))
    (Fin.castLE_injective hr)
  have hQE : Q₀ = Q * E := by
    rw [hQR]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hr hab]; rfl
    · intro l _ hl
      have hge : r ≤ l.1 := Nat.le_of_not_lt fun hlt ↦
        hl (Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [isUpperTrapezoidal_iff.mp hR_full l j (lt_of_lt_of_le j.isLt (hr₀.trans hge)), mul_zero]
  have hE : E.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, ← hQ.transpose_mul_self_mul E, ← hQE]
    exact isOrthonormalCols_iff.mp hQ₀
  exact ⟨Q, E, hQ, hE, hQE⟩

private lemma multilinearContract_prefixProjMatrix_succ {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) {s : ℕ} (hs : s < d)
    (X : ((k : Fin d) → Fin (n k)) → ℝ) :
    multilinearContract (prefixProjMatrix U (s + 1)) X =
      modeEndo ⟨s, hs⟩ (U ⟨s, hs⟩ * (U ⟨s, hs⟩)ᵀ)
        (multilinearContract (prefixProjMatrix U s) X) := by
  rw [modeEndo_def, multilinearContract_multilinearContract]; congr 1; funext k
  by_cases hk : k = ⟨s, hs⟩
  · subst hk; simp
  · rw [singleModeEndo_ne _ _ hk, Matrix.one_mul]
    by_cases hlt : k.1 < s
    · rw [prefixProjMatrix_of_lt U hlt, prefixProjMatrix_of_lt U (Nat.lt_succ_of_lt hlt)]
    · rw [prefixProjMatrix_of_le U (Nat.le_of_not_lt hlt), prefixProjMatrix_of_le U
        (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun h ↦ hk (Fin.ext h.symm))))]

private lemma prefixProjMatrix_zero {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) : prefixProjMatrix U 0 = fun _ ↦ 1 :=
  funext fun k ↦ prefixProjMatrix_of_le U (Nat.zero_le k.1)

/-- Every real `d`-way tensor `A` admits an exact orthogonal Tucker decomposition whose core shape
equals `multilinearRank A`. -/
theorem exists_orthogonal_tuckerDecomp_multilinearRank {d : ℕ} {n : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    ∃ T : TuckerDecomp d n (multilinearRank A) ℝ, T.IsOrthogonal ∧ T.eval = A := by
  have hmode : ∀ k : Fin d, ∃ Qk : Matrix (Fin (n k)) (Fin (multilinearRank A k)) ℝ,
      Qk.IsOrthonormalCols ∧ modeEndo k (Qk * Qkᵀ) A = A := fun k ↦ by
    let e := Fintype.equivFin ((j : {j : Fin d // j ≠ k}) → Fin (n j))
    let M := (modeUnfold k A).submatrix (Equiv.refl (Fin (n k))) e.symm
    have hrk : M.rank = multilinearRank A k := by
      simpa [M, multilinearRank_apply] using
        Matrix.rank_submatrix (modeUnfold k A) (Equiv.refl (Fin (n k))) e.symm
    obtain ⟨Q₀, R₀, hQ₀, hM⟩ := exists_real_colSpace_factor M
    let Qk := Q₀.submatrix id (Fin.cast hrk.symm)
    have hQk : Qk.IsOrthonormalCols :=
      isOrthonormalCols_submatrix hQ₀ fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
    have hunf : modeUnfold k A = Qk * R₀.submatrix (Fin.cast hrk.symm) e := by
      ext i rest
      have h1 : modeUnfold k A i rest = M i (e rest) := by simp [M]
      rw [h1, congrFun (congrFun hM i) (e rest), Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv (finCongr hrk) _ _ fun l ↦ by simp [Qk, finCongr]
    refine ⟨Qk, hQk, modeUnfold_injective k ?_⟩
    rw [modeUnfold_modeEndo, hunf, Matrix.mul_assoc, ← Matrix.mul_assoc Qkᵀ Qk,
      isOrthonormalCols_iff.mp hQk, Matrix.one_mul]
  choose Q hQ hproj using hmode
  have hall : ∀ (s : ℕ), s ≤ d → multilinearContract (prefixProjMatrix Q s) A = A := by
    intro s hs; induction s with
    | zero => rw [prefixProjMatrix_zero, multilinearContract_one]
    | succ s ih =>
      have hlt : s < d := Nat.lt_of_succ_le hs
      rw [multilinearContract_prefixProjMatrix_succ Q hlt A, ih hlt.le, hproj ⟨s, hlt⟩]
  refine ⟨⟨multilinearContract (fun k ↦ (Q k)ᵀ) A, Q⟩, TuckerDecomp.isOrthogonal_iff.mpr hQ, ?_⟩
  rw [TuckerDecomp.eval_def, multilinearContract_multilinearContract,
    show (fun k ↦ Q k * (Q k)ᵀ) = prefixProjMatrix Q d from
      funext fun k ↦ (prefixProjMatrix_of_lt Q k.isLt).symm]
  exact hall d le_rfl

/-- For any target tuple `r` with `r k ≤ n k`, a real tensor `A` satisfies `multilinearRank A ≤ r`
if and only if `A` admits an exact orthogonal Tucker decomposition of core shape `r`. -/
theorem multilinearRank_le_iff_exists_orthogonal_tuckerDecomp {d : ℕ} {n r : Fin d → ℕ}
    (hr : ∀ k, r k ≤ n k) (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    multilinearRank A ≤ r ↔ ∃ T : TuckerDecomp d n r ℝ, T.IsOrthogonal ∧ T.eval = A := by
  refine ⟨fun hle ↦ ?_, fun ⟨T, _, hT⟩ k ↦ hT ▸ multilinearRank_tuckerDecomp_eval_le T k⟩
  obtain ⟨T₀, hT₀_orth, hT₀_eval⟩ := exists_orthogonal_tuckerDecomp_multilinearRank A
  have hext : ∀ k : Fin d, ∃ (Qk : Matrix (Fin (n k)) (Fin (r k)) ℝ)
      (Ek : Matrix (Fin (r k)) (Fin (multilinearRank A k)) ℝ),
      Qk.IsOrthonormalCols ∧ Ek.IsOrthonormalCols ∧ T₀.factors k = Qk * Ek :=
    fun k ↦ exists_orthonormalCols_extension (hle k) (hr k)
      (TuckerDecomp.isOrthogonal_iff.mp hT₀_orth k)
  choose Q E hQ _ hfac using hext
  exact ⟨T₀.recompress Q E, T₀.isOrthogonal_recompress Q E hQ,
    (T₀.eval_recompress Q E hfac).trans hT₀_eval⟩

end MultilinearRank

/-! ### 3. Leading left singular vectors from `FullSVD` and column-indexed matrices -/

section LeadingLeftSingular

/-- The `m × r` matrix of the first `r` columns of the left orthogonal factor `D.U` of a full real
singular value decomposition `D : FullSVD m p`. -/
def FullSVD.leadingLeftCols {m p r : ℕ} (D : FullSVD m p) (hr : r ≤ m) :
    Matrix (Fin m) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `Matrix.FullSVD.leadingLeftCols`. -/
theorem FullSVD.leadingLeftCols_def {m p r : ℕ} (D : FullSVD m p) (hr : r ≤ m) :
    D.leadingLeftCols hr = D.U.submatrix id (Fin.castLE hr) := by rfl

@[simp, grind =]
theorem FullSVD.leadingLeftCols_apply {m p r : ℕ} (D : FullSVD m p) (hr : r ≤ m)
    (i : Fin m) (j : Fin r) : D.leadingLeftCols hr i j = D.U i (Fin.castLE hr j) := by rfl

/-- The leading `r` left singular vectors of a full SVD have orthonormal columns. -/
theorem FullSVD.IsFullSVD.isOrthonormalCols_leadingLeftCols {m p r : ℕ} {D : FullSVD m p}
    {M : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ m) :
    (D.leadingLeftCols hr).IsOrthonormalCols :=
  isOrthonormalCols_submatrix
    (isOrthonormalCols_iff.mpr
      ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp ((FullSVD.isFullSVD_iff D M).mp hD).1))
    (Fin.castLE_injective hr)

private lemma leadingLeftCols_proj_mul_U {m p r : ℕ} {D : FullSVD m p}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hr : r ≤ m) :
    D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * D.U =
      D.U * Matrix.diagonal (fun l : Fin m ↦ if l.1 < r then (1 : ℝ) else 0) := by
  have hUU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  ext i l; rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hsum :
      (∑ a : Fin m, (D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ) i a * D.U a l) =
        ∑ t : Fin r, D.U i (Fin.castLE hr t) * (D.Uᵀ * D.U) (Fin.castLE hr t) l := by
    simp_rw [Matrix.mul_apply, FullSVD.leadingLeftCols_apply, transpose_apply, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum ..).symm
  rw [hsum, hUU]; simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castLE]
  by_cases hl : l.1 < r
  · rw [Finset.sum_eq_single ⟨l.1, hl⟩]
    · simp [hl]
    · intro t _ ht; simp [show t.1 ≠ l.1 from fun h ↦ ht (Fin.ext h)]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  · rw [Finset.sum_eq_zero]
    · simp [hl]
    · intro t _; simp [ne_of_lt (lt_of_lt_of_le t.isLt (Nat.le_of_not_lt hl))]

private def fullSVDTruncate {m p : ℕ} (D : FullSVD m p) (r : ℕ) : FullSVD m p where
  U := D.U; s k := if (k : ℕ) < r then D.s k else 0; V := D.V

private lemma leadingLeftCols_proj_eq_fullSVDTruncate_eval {m p r : ℕ} {D : FullSVD m p}
    {M : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ m) :
    D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M = (fullSVDTruncate D r).eval := by
  obtain ⟨hU, _, _, _, hM⟩ := (FullSVD.isFullSVD_iff D M).mp hD
  rw [hM, FullSVD.eval_def, FullSVD.eval_def]
  calc D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ)
      = (D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal (fun l : Fin m ↦ if l.1 < r then (1 : ℝ) else 0) *
          D.sigmaMatrix) * D.Vᵀ := by
        rw [leadingLeftCols_proj_mul_U hU hr, Matrix.mul_assoc D.U]
    _ = (fullSVDTruncate D r).U * (fullSVDTruncate D r).sigmaMatrix *
          (fullSVDTruncate D r).Vᵀ := by
        congr 2; ext i j
        rw [Matrix.diagonal_mul, FullSVD.sigmaMatrix_apply, FullSVD.sigmaMatrix_apply]
        dsimp [fullSVDTruncate]; split_ifs <;> ring

private lemma isFullSVD_fullSVDTruncate {m p r : ℕ} {D : FullSVD m p}
    {M : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ m) :
    (fullSVDTruncate D r).IsFullSVD (D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M) := by
  obtain ⟨hU, hV, hs_nonneg, hs_anti, _⟩ := (FullSVD.isFullSVD_iff D M).mp hD
  rw [FullSVD.isFullSVD_iff]
  refine ⟨hU, hV, fun k ↦ ?_, fun i j hij ↦ ?_,
    leadingLeftCols_proj_eq_fullSVDTruncate_eval hD hr⟩
  · dsimp [fullSVDTruncate]; split_ifs; exacts [hs_nonneg k, le_rfl]
  · dsimp [fullSVDTruncate]; by_cases hj : (j : ℕ) < r
    · have hi : (i : ℕ) < r := lt_of_le_of_lt hij hj
      simp only [hi, hj, ↓reduceIte]; exact hs_anti hij
    · simp only [hj, ↓reduceIte]; split_ifs; exacts [hs_nonneg i, le_rfl]

/-- Orthogonal projection onto the leading `r` left singular vectors of `M` produces a matrix of
exact rank `min M.rank r`. -/
theorem FullSVD.IsFullSVD.rank_leadingLeftCols_proj {m p r : ℕ} {D : FullSVD m p}
    {M : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ m) :
    (D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M).rank = min M.rank r := by
  rw [← (isFullSVD_fullSVDTruncate hD hr).toOrderedThinSVD.card_pos_eq_rank]
  have hD_pos : ∀ i : Fin (min m p), 0 < D.s i ↔ (i : ℕ) < M.rank := fun i ↦ by
    simpa [FullSVD.toThin_s] using hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank i
  have hfilter :
      (Finset.univ.filter fun i : Fin (min m p) ↦ 0 < (fullSVDTruncate D r).toThin.s i) =
        Finset.univ.filter fun i : Fin (min m p) ↦ (i : ℕ) < min M.rank r := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_min]
    have hsi : (fullSVDTruncate D r).toThin.s i = if (i : ℕ) < r then D.s i else 0 := rfl
    change 0 < (fullSVDTruncate D r).toThin.s i ↔ _; rw [hsi]
    by_cases hi : (i : ℕ) < r
    · simp [hi, hD_pos i]
    · simp [hi]
  have hmin_le : min M.rank r ≤ min m p :=
    (Nat.min_le_left M.rank r).trans (le_min (by simpa using M.rank_le_card_height) M.rank_le_width)
  have himg : (Finset.univ.filter fun i : Fin (min m p) ↦ (i : ℕ) < min M.rank r) =
      Finset.univ.image (Fin.castLE hmin_le) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hfilter, himg, Finset.card_image_of_injective _ (Fin.castLE_injective hmin_le),
    Finset.card_fin]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius residual of projecting `M` onto its leading `r` left singular vectors
coincides with the squared Frobenius residual of `M.truncatedSVD r`. -/
theorem FullSVD.IsFullSVD.frobenius_sub_leadingLeftCols_proj_sq {m p r : ℕ} {D : FullSVD m p}
    {M : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ m) :
    ‖M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M‖ ^ 2 =
      ‖M - M.truncatedSVD r‖ ^ 2 := by
  obtain ⟨_, _, hs_nonneg, _, hM⟩ := (FullSVD.isFullSVD_iff D M).mp hD
  obtain ⟨hU_cols, hV_cols, _, _⟩ := (CompactSVD.isCompactSVD_iff D.toThin M).mp
    ((CompactSVD.isOrderedThinSVD_iff D.toThin M).mp hD.toOrderedThinSVD).1
  let D_tail : CompactSVD m p (min m p) :=
    ⟨D.toThin.U, fun k ↦ if r ≤ (k : ℕ) then D.s k else 0, D.toThin.V⟩
  have htail_eval : M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M = D_tail.eval := by
    rw [leadingLeftCols_proj_eq_fullSVDTruncate_eval hD hr, hM, ← D.toThin_eval,
      ← (fullSVDTruncate D r).toThin_eval, CompactSVD.eval_eq_sum_vecMulVec,
      CompactSVD.eval_eq_sum_vecMulVec, CompactSVD.eval_eq_sum_vecMulVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [FullSVD.toThin_U, FullSVD.toThin_V, FullSVD.toThin_s, D_tail, fullSVDTruncate,
      ← sub_smul]
    congr 1; by_cases hk : (k : ℕ) < r <;> simp [hk, Nat.not_le_of_lt, Nat.le_of_not_lt]
  have htail_svd :
      D_tail.IsCompactSVD (M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M) := by
    rw [CompactSVD.isCompactSVD_def]
    refine ⟨isOrthonormalCols_iff.mpr hU_cols, isOrthonormalCols_iff.mpr hV_cols, fun k ↦ ?_,
      htail_eval⟩
    dsimp [D_tail]; split_ifs; exacts [hs_nonneg k, le_rfl]
  have hnorm_entries :
      ‖M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin p,
          (M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M) i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  have hsum_tail :
      (∑ k : Fin (min m p), D_tail.s k ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (min m p) ↦ r ≤ (k : ℕ)),
          ((toEuclideanLin M).singularValues k) ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [D_tail]; split_ifs; exacts [congrArg (· ^ 2) (hD.singularValues_eq k), by simp]
  rw [hnorm_entries, ← htail_svd.sum_sq_eq_sum_sq_entries, M.frobenius_norm_sub_truncatedSVD_sq r,
    hsum_tail]
  have hcard : min (Fintype.card (Fin p)) (Fintype.card (Fin m)) = min m p := by simp [Nat.min_comm]
  exact Finset.sum_bij (fun k _ ↦ Fin.cast hcard.symm k) (fun _ hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ Fin.cast_injective hcard.symm h)
    (fun j hj ↦ ⟨Fin.cast hcard j, by simpa using hj, by simp⟩) (fun _ _ ↦ rfl)

open scoped Matrix.Norms.Frobenius in
/-- Eckart–Young–Mirsky Frobenius optimality of leading left singular projection. -/
theorem FullSVD.IsFullSVD.frobenius_sub_leadingLeftCols_proj_le_of_rank_le {m p r : ℕ}
    {D : FullSVD m p} {M B : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ m)
    (hB : B.rank ≤ r) :
    ‖M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M‖ ≤ ‖M - B‖ := by
  have h_eq :
      ‖M - D.leadingLeftCols hr * (D.leadingLeftCols hr)ᵀ * M‖ = ‖M - M.truncatedSVD r‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hD.frobenius_sub_leadingLeftCols_proj_sq hr)
  exact h_eq ▸ PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le M hB

/-- Left contraction `(D.leadingLeftCols _)ᵀ * M` for `r ≤ min m p` equals the `r × r` leading
singular diagonal matrix times the transpose of the leading `r` right singular columns. -/
theorem FullSVD.IsFullSVD.leadingLeftCols_transpose_mul {m p r : ℕ} {D : FullSVD m p}
    {M : Matrix (Fin m) (Fin p) ℝ} (hD : D.IsFullSVD M) (hr : r ≤ min m p) :
    (D.leadingLeftCols (hr.trans (Nat.min_le_left m p)))ᵀ * M =
      Matrix.diagonal (fun i : Fin r ↦ D.s (Fin.castLE hr i)) *
        (D.V.submatrix id (Fin.castLE (hr.trans (Nat.min_le_right m p))))ᵀ := by
  let hm : r ≤ m := hr.trans (Nat.min_le_left m p)
  let hp : r ≤ p := hr.trans (Nat.min_le_right m p)
  obtain ⟨hU, _, _, _, hM⟩ := (FullSVD.isFullSVD_iff D M).mp hD
  have h_left : (D.leadingLeftCols hm)ᵀ * D.U =
      Matrix.of fun (i : Fin r) (k : Fin m) ↦ if (i : ℕ) = (k : ℕ) then (1 : ℝ) else 0 := by
    ext i k
    have hik : (D.Uᵀ * D.U) (Fin.castLE hm i) k =
        (1 : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE hm i) k := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU]
    simpa only [FullSVD.leadingLeftCols_apply, Matrix.mul_apply, transpose_apply, of_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using hik
  rw [hM, FullSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_left]
  ext i q; rw [Matrix.diagonal_mul, Matrix.mul_apply]
  have h_mid : ∀ j : Fin p,
      ((Matrix.of fun (i' : Fin r) (k : Fin m) ↦ if (i' : ℕ) = (k : ℕ) then (1 : ℝ) else 0) *
        D.sigmaMatrix) i j = if (i : ℕ) = (j : ℕ) then D.s (Fin.castLE hr i) else 0 := fun j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hm i)]
    · simp only [of_apply, Fin.val_castLE, ↓reduceIte, one_mul, FullSVD.sigmaMatrix_apply]
      split_ifs <;> rfl
    · intro k _ hk; simp [show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h.symm)]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  simp_rw [h_mid]; rw [Finset.sum_eq_single (Fin.castLE hp i)]
  · simp
  · intro j _ hj; simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- Leading `r` left singular vectors of a real matrix `M : Matrix (Fin m) P ℝ` over an arbitrary
finite column index type `P`, obtained from `canonicalFullSVD` after `Fintype.equivFin P`. -/
noncomputable def leadingLeftSingularMatrix {m r : ℕ} {P : Type*} [Fintype P]
    (M : Matrix (Fin m) P ℝ) (hr : r ≤ m) : Matrix (Fin m) (Fin r) ℝ :=
  (canonicalFullSVD (M.submatrix id (Fintype.equivFin P).symm)).leadingLeftCols hr

/-- Definitional expansion of `Matrix.leadingLeftSingularMatrix`. -/
theorem leadingLeftSingularMatrix_def {m r : ℕ} {P : Type*} [Fintype P]
    (M : Matrix (Fin m) P ℝ) (hr : r ≤ m) :
    leadingLeftSingularMatrix M hr =
      (canonicalFullSVD (M.submatrix id (Fintype.equivFin P).symm)).leadingLeftCols hr := by rfl

/-- `Matrix.leadingLeftSingularMatrix M hr` has orthonormal columns. -/
theorem isOrthonormalCols_leadingLeftSingularMatrix {m r : ℕ} {P : Type*} [Fintype P]
    (M : Matrix (Fin m) P ℝ) (hr : r ≤ m) : (leadingLeftSingularMatrix M hr).IsOrthonormalCols :=
  (isFullSVD_canonicalFullSVD _).isOrthonormalCols_leadingLeftCols hr

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_submatrix_id_equiv {m : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (X : Matrix (Fin m) P ℝ) (e : Q ≃ P) : ‖X.submatrix id e‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma mul_submatrix_id_right {m k : ℕ} {P Q : Type*} (L : Matrix (Fin m) (Fin k) ℝ)
    (M : Matrix (Fin k) P ℝ) (e : Q → P) : (L * M).submatrix id e = L * M.submatrix id e := by
  ext i q; simp [Matrix.mul_apply]

/-- Projecting `M : Matrix (Fin m) P ℝ` onto `leadingLeftSingularMatrix M hr` yields a matrix of
exact rank `min M.rank r`. -/
theorem rank_leadingLeftSingularMatrix_proj {m r : ℕ} {P : Type*} [Fintype P]
    (M : Matrix (Fin m) P ℝ) (hr : r ≤ m) :
    (leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ * M).rank =
      min M.rank r := by
  let e := Fintype.equivFin P; let U := leadingLeftSingularMatrix M hr
  rw [← Matrix.rank_submatrix (U * Uᵀ * M) (Equiv.refl (Fin m)) e.symm,
    ← Matrix.rank_submatrix M (Equiv.refl (Fin m)) e.symm]
  change ((U * Uᵀ * M).submatrix id e.symm).rank = min (M.submatrix id e.symm).rank r
  rw [mul_submatrix_id_right (U * Uᵀ) M e.symm]
  exact (isFullSVD_canonicalFullSVD (M.submatrix id e.symm)).rank_leadingLeftCols_proj hr

open scoped Matrix.Norms.Frobenius in
/-- Eckart–Young–Mirsky Frobenius optimality of `leadingLeftSingularMatrix` over an arbitrary
finite column index type `P`. -/
theorem frobenius_sub_leadingLeftSingularMatrix_proj_le_of_rank_le {m r : ℕ} {P : Type*}
    [Fintype P] (M : Matrix (Fin m) P ℝ) (hr : r ≤ m) {B : Matrix (Fin m) P ℝ}
    (hB : B.rank ≤ r) :
    ‖M - leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ * M‖ ≤ ‖M - B‖ := by
  let e := Fintype.equivFin P
  have hB' : (B.submatrix id e.symm).rank ≤ r :=
    (Matrix.rank_submatrix B (Equiv.refl (Fin m)) e.symm).le.trans hB
  have h_opt := (isFullSVD_canonicalFullSVD
    (M.submatrix id e.symm)).frobenius_sub_leadingLeftCols_proj_le_of_rank_le hr hB'
  have hL :
      ‖M.submatrix id e.symm - (canonicalFullSVD (M.submatrix id e.symm)).leadingLeftCols hr *
          ((canonicalFullSVD (M.submatrix id e.symm)).leadingLeftCols hr)ᵀ *
            M.submatrix id e.symm‖ =
        ‖M - leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ * M‖ := by
    rw [← leadingLeftSingularMatrix_def, ← mul_submatrix_id_right
      (leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ) M e.symm]
    exact frobenius_submatrix_id_equiv
      (M - leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ * M) e.symm
  have hR : ‖M.submatrix id e.symm - B.submatrix id e.symm‖ = ‖M - B‖ :=
    frobenius_submatrix_id_equiv (M - B) e.symm
  rwa [hL, hR] at h_opt

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius residual of projecting `M : Matrix (Fin m) P ℝ` onto
`leadingLeftSingularMatrix M hr` equals `‖M - M.truncatedSVD r‖ ^ 2`. -/
theorem frobenius_sub_leadingLeftSingularMatrix_proj_sq {m r : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P] (M : Matrix (Fin m) P ℝ) (hr : r ≤ m) :
    ‖M - leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ * M‖ ^ 2 =
      ‖M - M.truncatedSVD r‖ ^ 2 := by
  rw [show ‖M - leadingLeftSingularMatrix M hr * (leadingLeftSingularMatrix M hr)ᵀ * M‖ =
      ‖M - M.truncatedSVD r‖ from le_antisymm
    (frobenius_sub_leadingLeftSingularMatrix_proj_le_of_rank_le M hr (M.rank_truncatedSVD_le r))
    (PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le M
      ((rank_leadingLeftSingularMatrix_proj M hr).trans_le (Nat.min_le_right M.rank r)))]

end LeadingLeftSingular

/-! ### 4. Truncated HOSVD, Sequentially Truncated HOSVD, and `√d`-quasi-optimality -/

section TruncatedHOSVD

private lemma sq_frobeniusNorm_multilinearContract_prefixProjMatrix_le {d : ℕ} {n r : Fin d → ℕ}
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU : ∀ k, (U k).IsOrthonormalCols) {s : ℕ} (hs : s ≤ d)
    (Z : ((k : Fin d) → Fin (n k)) → ℝ) :
    frobeniusNorm (multilinearContract (prefixProjMatrix U s) Z) ^ 2 ≤ frobeniusNorm Z ^ 2 := by
  induction s with
  | zero => rw [prefixProjMatrix_zero, multilinearContract_one]
  | succ s ih =>
    have hlt : s < d := Nat.lt_of_succ_le hs
    rw [multilinearContract_prefixProjMatrix_succ U hlt Z]
    exact (sq_frobeniusNorm_modeEndo_le ⟨s, hlt⟩ (hU ⟨s, hlt⟩) _).trans (ih hlt.le)

private lemma modeEndo_multilinearContract_prefixProjMatrix_comm {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (k : Fin d)
    (P : Matrix (Fin (n k)) (Fin (n k)) ℝ) (Z : ((j : Fin d) → Fin (n j)) → ℝ) :
    modeEndo k P (multilinearContract (prefixProjMatrix U k.1) Z) =
      multilinearContract (prefixProjMatrix U k.1) (modeEndo k P Z) := by
  rw [modeEndo_def, modeEndo_def, multilinearContract_multilinearContract,
    multilinearContract_multilinearContract]
  congr 1; funext j; by_cases hj : j = k
  · subst hj; simp
  · rw [singleModeEndo_ne _ _ hj, Matrix.one_mul, Matrix.mul_one]

/-- The **Truncated Higher-Order Singular Value Decomposition** of a real `d`-way tensor `A` at
target multilinear rank `r`, extracting `leadingLeftSingularMatrix (modeUnfold k A) (hr k)`
independently in every mode `k : Fin d`. -/
noncomputable def truncatedHOSVD {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) : TuckerDecomp d n r ℝ where
  core := multilinearContract (fun k ↦ (leadingLeftSingularMatrix (modeUnfold k A) (hr k))ᵀ) A
  factors k := leadingLeftSingularMatrix (modeUnfold k A) (hr k)

/-- Definitional expansion of `Matrix.truncatedHOSVD`. -/
theorem truncatedHOSVD_def {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    truncatedHOSVD A hr =
      ⟨multilinearContract (fun k ↦ (leadingLeftSingularMatrix (modeUnfold k A) (hr k))ᵀ) A,
        fun k ↦ leadingLeftSingularMatrix (modeUnfold k A) (hr k)⟩ := by rfl

@[simp, grind =]
theorem truncatedHOSVD_core {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (truncatedHOSVD A hr).core =
      multilinearContract (fun k ↦ (leadingLeftSingularMatrix (modeUnfold k A) (hr k))ᵀ) A := by rfl

@[simp, grind =]
theorem truncatedHOSVD_factors {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) (k : Fin d) :
    (truncatedHOSVD A hr).factors k = leadingLeftSingularMatrix (modeUnfold k A) (hr k) := by rfl

/-- `Matrix.truncatedHOSVD A hr` is an orthogonal Tucker decomposition. -/
theorem isOrthogonal_truncatedHOSVD {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (truncatedHOSVD A hr).IsOrthogonal :=
  TuckerDecomp.isOrthogonal_iff.mpr fun k ↦
    isOrthonormalCols_leadingLeftSingularMatrix (modeUnfold k A) (hr k)

/-- Evaluating `Matrix.truncatedHOSVD A hr` applies the simultaneous orthogonal mode projectors
`U k * (U k)ᵀ` to `A`. -/
theorem truncatedHOSVD_eval_eq_proj {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (truncatedHOSVD A hr).eval =
      multilinearContract
        (fun k ↦ (truncatedHOSVD A hr).factors k * ((truncatedHOSVD A hr).factors k)ᵀ) A := by
  rw [TuckerDecomp.eval_def, truncatedHOSVD_core, multilinearContract_multilinearContract]; rfl

private lemma hosvd_quasiOpt_of_modeBound {d : ℕ} {n r : Fin d → ℕ}
    (A B : ((k : Fin d) → Fin (n k)) → ℝ)
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU : ∀ k, (U k).IsOrthonormalCols)
    (hterm : ∀ k : Fin d,
      frobeniusNorm (multilinearContract (prefixProjMatrix U k.1) A -
        modeEndo k (U k * (U k)ᵀ) (multilinearContract (prefixProjMatrix U k.1) A)) ^ 2 ≤
          frobeniusNorm (A - B) ^ 2) :
    frobeniusNorm (A - multilinearContract (fun k ↦ U k * (U k)ᵀ) A) ≤
      Real.sqrt d * frobeniusNorm (A - B) := by
  refine (pow_le_pow_iff_left₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg d) (frobeniusNorm_nonneg _)) two_ne_zero).mp ?_
  rw [sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU A, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp)

/-- **`√d`-quasi-optimality of Truncated HOSVD**: for every tensor `B` with `multilinearRank B ≤ r`,
`frobeniusNorm (A - (truncatedHOSVD A hr).eval) ≤ √d * frobeniusNorm (A - B)`. -/
theorem frobeniusNorm_sub_truncatedHOSVD_le {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k)
    {B : ((k : Fin d) → Fin (n k)) → ℝ} (hB : multilinearRank B ≤ r) :
    frobeniusNorm (A - (truncatedHOSVD A hr).eval) ≤ Real.sqrt d * frobeniusNorm (A - B) := by
  let U := (truncatedHOSVD A hr).factors
  have hU := TuckerDecomp.isOrthogonal_iff.mp (isOrthogonal_truncatedHOSVD A hr)
  rw [truncatedHOSVD_eval_eq_proj]
  refine hosvd_quasiOpt_of_modeBound A B hU fun k ↦ ?_
  rw [modeEndo_multilinearContract_prefixProjMatrix_comm U k (U k * (U k)ᵀ) A,
    ← multilinearContract_sub]
  refine (sq_frobeniusNorm_multilinearContract_prefixProjMatrix_le hU k.isLt.le _).trans
    (pow_le_pow_left₀ (frobeniusNorm_nonneg _) ?_ 2)
  open scoped Matrix.Norms.Frobenius in
  rw [← frobeniusNorm_modeUnfold k (A - modeEndo k (U k * (U k)ᵀ) A),
    ← frobeniusNorm_modeUnfold k (A - B), modeUnfold_sub, modeUnfold_modeEndo, modeUnfold_sub]
  exact frobenius_sub_leadingLeftSingularMatrix_proj_le_of_rank_le (modeUnfold k A) (hr k) (hB k)

private noncomputable def seqHOSVDStage {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    ℕ → ((k : Fin d) → Fin (n k)) → ℝ
  | 0 => A
  | s + 1 =>
    if hs : s < d then
      let Us := leadingLeftSingularMatrix (modeUnfold ⟨s, hs⟩ (seqHOSVDStage A hr s)) (hr ⟨s, hs⟩)
      modeEndo ⟨s, hs⟩ (Us * Usᵀ) (seqHOSVDStage A hr s)
    else seqHOSVDStage A hr s

private noncomputable def seqHOSVDFactors {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  leadingLeftSingularMatrix (modeUnfold k (seqHOSVDStage A hr k.1)) (hr k)

private lemma seqHOSVDStage_eq_prefixProjMatrix {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) {s : ℕ} (hs : s ≤ d) :
    seqHOSVDStage A hr s = multilinearContract (prefixProjMatrix (seqHOSVDFactors A hr) s) A := by
  induction s with
  | zero => rw [prefixProjMatrix_zero, multilinearContract_one]; rfl
  | succ s ih =>
    have hlt : s < d := Nat.lt_of_succ_le hs
    rw [multilinearContract_prefixProjMatrix_succ (seqHOSVDFactors A hr) hlt A, ← ih hlt.le]
    simp [seqHOSVDStage, hlt, seqHOSVDFactors]

/-- The **Sequentially Truncated Higher-Order Singular Value Decomposition** (ST-HOSVD) of a real
`d`-way tensor `A` at target multilinear rank `r`, extracting each mode-`k` factor from the mode-`k`
unfolding of the tensor already projected on modes `j < k`. -/
noncomputable def seqTruncatedHOSVD {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) : TuckerDecomp d n r ℝ where
  core := multilinearContract (fun k ↦ (seqHOSVDFactors A hr k)ᵀ) A
  factors := seqHOSVDFactors A hr

@[simp, grind =]
theorem seqTruncatedHOSVD_core {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (seqTruncatedHOSVD A hr).core =
      multilinearContract (fun k ↦ ((seqTruncatedHOSVD A hr).factors k)ᵀ) A := by rfl

/-- Recursive mode-by-mode characterization of the factors of `Matrix.seqTruncatedHOSVD`. -/
theorem seqTruncatedHOSVD_factors {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) (k : Fin d) :
    (seqTruncatedHOSVD A hr).factors k =
      leadingLeftSingularMatrix
        (modeUnfold k (multilinearContract
          (prefixProjMatrix (seqTruncatedHOSVD A hr).factors k.1) A)) (hr k) := by
  change seqHOSVDFactors A hr k = _
  dsimp [seqHOSVDFactors]; rw [seqHOSVDStage_eq_prefixProjMatrix A hr k.isLt.le]; rfl

/-- Public defining characterization of `Matrix.seqTruncatedHOSVD`. -/
theorem seqTruncatedHOSVD_def {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (seqTruncatedHOSVD A hr).core =
        multilinearContract (fun k ↦ ((seqTruncatedHOSVD A hr).factors k)ᵀ) A ∧
      ∀ k : Fin d, (seqTruncatedHOSVD A hr).factors k =
        leadingLeftSingularMatrix
          (modeUnfold k (multilinearContract
            (prefixProjMatrix (seqTruncatedHOSVD A hr).factors k.1) A)) (hr k) :=
  ⟨seqTruncatedHOSVD_core A hr, seqTruncatedHOSVD_factors A hr⟩

/-- `Matrix.seqTruncatedHOSVD A hr` is an orthogonal Tucker decomposition. -/
theorem isOrthogonal_seqTruncatedHOSVD {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (seqTruncatedHOSVD A hr).IsOrthogonal :=
  TuckerDecomp.isOrthogonal_iff.mpr fun k ↦ isOrthonormalCols_leadingLeftSingularMatrix _ (hr k)

/-- Evaluating `Matrix.seqTruncatedHOSVD A hr` applies the simultaneous orthogonal mode projectors
`U k * (U k)ᵀ` of the sequential factors `U` to `A`. -/
theorem seqTruncatedHOSVD_eval_eq_proj {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k) :
    (seqTruncatedHOSVD A hr).eval =
      multilinearContract
        (fun k ↦ (seqTruncatedHOSVD A hr).factors k * ((seqTruncatedHOSVD A hr).factors k)ᵀ) A := by
  rw [TuckerDecomp.eval_def, seqTruncatedHOSVD_core, multilinearContract_multilinearContract]

/-- **`√d`-quasi-optimality of Sequentially Truncated HOSVD**: for every tensor `B` with
`multilinearRank B ≤ r`,
`frobeniusNorm (A - (seqTruncatedHOSVD A hr).eval) ≤ √d * frobeniusNorm (A - B)`. -/
theorem frobeniusNorm_sub_seqTruncatedHOSVD_le {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) (hr : ∀ k, r k ≤ n k)
    {B : ((k : Fin d) → Fin (n k)) → ℝ} (hB : multilinearRank B ≤ r) :
    frobeniusNorm (A - (seqTruncatedHOSVD A hr).eval) ≤ Real.sqrt d * frobeniusNorm (A - B) := by
  let U := (seqTruncatedHOSVD A hr).factors
  have hU := TuckerDecomp.isOrthogonal_iff.mp (isOrthogonal_seqTruncatedHOSVD A hr)
  rw [seqTruncatedHOSVD_eval_eq_proj]
  refine hosvd_quasiOpt_of_modeBound A B hU fun k ↦ ?_
  let Yk := multilinearContract (prefixProjMatrix U k.1) A
  let Bk := multilinearContract (prefixProjMatrix U k.1) B
  have h_step : frobeniusNorm (Yk - modeEndo k (U k * (U k)ᵀ) Yk) ≤ frobeniusNorm (Yk - Bk) := by
    have hUk : U k = leadingLeftSingularMatrix (modeUnfold k Yk) (hr k) :=
      seqTruncatedHOSVD_factors A hr k
    open scoped Matrix.Norms.Frobenius in
    rw [← frobeniusNorm_modeUnfold k (Yk - modeEndo k (U k * (U k)ᵀ) Yk),
      ← frobeniusNorm_modeUnfold k (Yk - Bk), modeUnfold_sub, modeUnfold_modeEndo, modeUnfold_sub,
      show U k = leadingLeftSingularMatrix (modeUnfold k Yk) (hr k) from hUk]
    exact frobenius_sub_leadingLeftSingularMatrix_proj_le_of_rank_le (modeUnfold k Yk) (hr k)
      ((multilinearRank_multilinearContract_le_right (prefixProjMatrix U k.1) B k).trans (hB k))
  refine (pow_le_pow_left₀ (frobeniusNorm_nonneg _) h_step 2).trans ?_
  change frobeniusNorm (multilinearContract (prefixProjMatrix U k.1) A -
    multilinearContract (prefixProjMatrix U k.1) B) ^ 2 ≤ _
  rw [← multilinearContract_sub]
  exact sq_frobeniusNorm_multilinearContract_prefixProjMatrix_le hU k.isLt.le (A - B)

end TruncatedHOSVD

/-! ### 5. Concrete `2 × 2` multilinear rank and HOSVD examples -/

section Witnesses

private noncomputable def finTwoTwoEquiv : ((k : Fin 2) → Fin (![2, 2] k)) ≃ Fin 2 × Fin 2 where
  toFun i := (i 0, i 1)
  invFun p k := match k with | 0 => p.1 | 1 => p.2
  left_inv i := by funext k; fin_cases k <;> rfl
  right_inv _ := rfl

private lemma finTwoTwoEquiv_symm_zero (a b : Fin 2) : finTwoTwoEquiv.symm (a, b) 0 = a := rfl

private lemma finTwoTwoEquiv_symm_one (a b : Fin 2) : finTwoTwoEquiv.symm (a, b) 1 = b := rfl

private lemma sq_frobeniusNorm_finTwoTwo (X : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) :
    frobeniusNorm X ^ 2 =
      X (finTwoTwoEquiv.symm (0, 0)) ^ 2 + X (finTwoTwoEquiv.symm (0, 1)) ^ 2 +
      X (finTwoTwoEquiv.symm (1, 0)) ^ 2 + X (finTwoTwoEquiv.symm (1, 1)) ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_def, ← finTwoTwoEquiv.symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private lemma finTwoTwo_modeEndo_zero (P : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ((j : Fin 2) → Fin (![2, 2] j)) → ℝ) (a b : Fin 2) :
    modeEndo (0 : Fin 2) (show Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ from P) X
        (finTwoTwoEquiv.symm (a, b)) =
      P a 0 * X (finTwoTwoEquiv.symm (0, b)) + P a 1 * X (finTwoTwoEquiv.symm (1, b)) := by
  rw [modeEndo_apply]
  have hs : ∀ s : Fin 2,
      P a s * X (Function.update (finTwoTwoEquiv.symm (a, b)) 0 (s : Fin (![2, 2] 0))) =
        P a s * X (finTwoTwoEquiv.symm (s, b)) := fun s ↦ by
    congr 1; exact congr_arg X (funext fun j ↦ by fin_cases j <;> rfl)
  change ∑ s : Fin 2,
      P a s * X (Function.update (finTwoTwoEquiv.symm (a, b)) 0 (s : Fin (![2, 2] 0))) = _
  simp_rw [hs]; exact Fin.sum_univ_two _

private lemma finTwoTwo_modeEndo_one (P : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ((j : Fin 2) → Fin (![2, 2] j)) → ℝ) (a b : Fin 2) :
    modeEndo (1 : Fin 2) (show Matrix (Fin (![2, 2] 1)) (Fin (![2, 2] 1)) ℝ from P) X
        (finTwoTwoEquiv.symm (a, b)) =
      P b 0 * X (finTwoTwoEquiv.symm (a, 0)) + P b 1 * X (finTwoTwoEquiv.symm (a, 1)) := by
  rw [modeEndo_apply]
  have hs : ∀ s : Fin 2,
      P b s * X (Function.update (finTwoTwoEquiv.symm (a, b)) 1 (s : Fin (![2, 2] 1))) =
        P b s * X (finTwoTwoEquiv.symm (a, s)) := fun s ↦ by
    congr 1; exact congr_arg X (funext fun j ↦ by fin_cases j <;> rfl)
  change ∑ s : Fin 2,
      P b s * X (Function.update (finTwoTwoEquiv.symm (a, b)) 1 (s : Fin (![2, 2] 1))) = _
  simp_rw [hs]; exact Fin.sum_univ_two _

private lemma finTwo_col0_norm_sq {U₀ : Matrix (Fin 2) (Fin 1) ℝ} (hU₀ : U₀.IsOrthonormalCols) :
    U₀ 0 0 * U₀ 0 0 + U₀ 1 0 * U₀ 1 0 = 1 := by
  have h00 : (U₀ᵀ * U₀) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    rw [isOrthonormalCols_iff.mp hU₀]
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00

private lemma finTwoModeUnfoldRank_eq_two (k : Fin 2) (A : ((j : Fin 2) → Fin (![2, 2] j)) → ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ∀ a b : Fin 2, ∑ s : Fin 2,
      A (finTwoTwoEquiv.symm (if k = 0 then (a, s) else (s, a))) * P s b =
        if a = b then 1 else 0) : multilinearRank A k = 2 := by
  refine le_antisymm ((multilinearRank_le_dim A k).trans_eq (by fin_cases k <;> rfl)) ?_
  have hk2 : (![2, 2] k) = 2 := by fin_cases k <;> rfl
  let eCol : ((j : {j : Fin 2 // j ≠ k}) → Fin (![2, 2] j)) ≃ Fin 2 :=
    { toFun := fun r ↦ if hk : k = 0 then r ⟨1, by simp [hk]⟩ else r ⟨0, fun h ↦ hk h.symm⟩
      invFun := fun b j ↦
        Fin.cast (by obtain ⟨j, _⟩ := j; fin_cases j <;> rfl) b
      left_inv := fun r ↦ funext fun ⟨j, hj⟩ ↦ by
        fin_cases k <;> fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun b ↦ by dsimp only; fin_cases k <;> simp }
  let M : Matrix (Fin 2) (Fin 2) ℝ := (modeUnfold k A).submatrix (finCongr hk2.symm) eCol.symm
  have hMP : M * P = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hm : ∀ s : Fin 2,
        M a s = A (finTwoTwoEquiv.symm (if k = 0 then (a, s) else (s, a))) := fun s ↦ by
      refine (rfl : M a s = modeUnfold k A (finCongr hk2.symm a) (eCol.symm s)).trans
        ((modeUnfold_apply k A _ _).trans (congrArg A (funext fun j ↦ ?_)))
      fin_cases k <;> fin_cases j <;> rfl
    simpa [hm] using hP a b
  rw [multilinearRank_apply, ← Matrix.rank_submatrix (modeUnfold k A) (finCongr hk2.symm) eCol.symm]
  calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
    _ = (M * P).rank := by rw [hMP]
    _ ≤ M.rank := rank_mul_le_left M P

/-- The `2 × 2` identity tensor `idTensorFinTwo` has multilinear rank `![2, 2]`. -/
theorem multilinearRank_idTensorFinTwo : multilinearRank idTensorFinTwo = ![2, 2] := by
  funext k; fin_cases k <;>
    exact finTwoModeUnfoldRank_eq_two _ idTensorFinTwo 1 fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        simp [idTensorFinTwo_apply, Matrix.one_apply, finTwoTwoEquiv_symm_zero,
          finTwoTwoEquiv_symm_one]

private lemma modeEndo_zero_rank_one_idTensorFinTwo (U₀ : Matrix (Fin 2) (Fin 1) ℝ) :
    modeEndo (0 : Fin 2) (show Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ from U₀ * U₀ᵀ)
        idTensorFinTwo =
      outerProd (fun k : Fin 2 ↦ fun a : Fin (![2, 2] k) ↦
        U₀ (Fin.cast (by fin_cases k <;> rfl) a) 0) := by
  funext idx; rw [← finTwoTwoEquiv.symm_apply_apply idx]
  rcases finTwoTwoEquiv idx with ⟨a, b⟩
  rw [finTwoTwo_modeEndo_zero (U₀ * U₀ᵀ) idTensorFinTwo a b, outerProd_apply, Fin.prod_univ_two]
  have hU : ∀ x y : Fin 2, (U₀ * U₀ᵀ) x y = U₀ x 0 * U₀ y 0 := fun x y ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_one, transpose_apply]
  fin_cases a <;> fin_cases b <;> simp [hU, idTensorFinTwo_apply, finTwoTwoEquiv_symm_zero,
    finTwoTwoEquiv_symm_one]

private lemma sq_frobeniusNorm_idTensorFinTwo_sub_prefix0
    (U : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ)
    (hU0 : (U 0).IsOrthonormalCols) :
    frobeniusNorm (multilinearContract (prefixProjMatrix U (0 : Fin 2).1) idTensorFinTwo -
      modeEndo 0 (U 0 * (U 0)ᵀ)
        (multilinearContract (prefixProjMatrix U (0 : Fin 2).1) idTensorFinTwo)) ^ 2 = 1 := by
  let U0 : Matrix (Fin 2) (Fin 1) ℝ := U 0
  change frobeniusNorm (multilinearContract (prefixProjMatrix U 0) idTensorFinTwo -
    modeEndo (0 : Fin 2) (U 0 * (U 0)ᵀ)
      (multilinearContract (prefixProjMatrix U 0) idTensorFinTwo)) ^ 2 = 1
  rw [prefixProjMatrix_zero, multilinearContract_one]
  change frobeniusNorm (idTensorFinTwo -
    modeEndo (0 : Fin 2) (show Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ from U0 * U0ᵀ)
      idTensorFinTwo) ^ 2 = 1
  rw [modeEndo_zero_rank_one_idTensorFinTwo U0, sq_frobeniusNorm_finTwoTwo]
  simp only [Pi.sub_apply, idTensorFinTwo_apply, outerProd_apply, Fin.prod_univ_two]
  change (1 - U0 0 0 * U0 0 0) ^ 2 + (0 - U0 0 0 * U0 1 0) ^ 2 +
      (0 - U0 1 0 * U0 0 0) ^ 2 + (1 - U0 1 0 * U0 1 0) ^ 2 = 1
  nlinarith [finTwo_col0_norm_sq hU0, sq_nonneg (U0 0 0), sq_nonneg (U0 1 0)]

private lemma rank_one_vec_finTwo :
    ∀ k : Fin 2, (![1, 1] : Fin 2 → ℕ) k ≤ (![2, 2] : Fin 2 → ℕ) k
  | 0 => by decide
  | 1 => by decide

/-- Sequentially truncated HOSVD of `idTensorFinTwo` at rank `![1, 1]` achieves exact Frobenius
approximation error `1`. -/
theorem frobeniusNorm_sub_seqTruncatedHOSVD_idTensorFinTwo :
    frobeniusNorm (idTensorFinTwo -
      (seqTruncatedHOSVD idTensorFinTwo (r := ![1, 1])
        (by intro k; fin_cases k <;> decide)).eval) = 1 := by
  let U := (seqTruncatedHOSVD idTensorFinTwo rank_one_vec_finTwo).factors
  have hU := TuckerDecomp.isOrthogonal_iff.mp
    (isOrthogonal_seqTruncatedHOSVD idTensorFinTwo rank_one_vec_finTwo)
  rw [show seqTruncatedHOSVD idTensorFinTwo (r := ![1, 1]) (by intro k; fin_cases k <;> decide) =
    seqTruncatedHOSVD idTensorFinTwo rank_one_vec_finTwo from rfl]
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one).mp ?_
  rw [seqTruncatedHOSVD_eval_eq_proj,
    sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU idTensorFinTwo, Fin.sum_univ_two]
  let U0 : Matrix (Fin 2) (Fin 1) ℝ := U 0
  let w : (k : Fin 2) → Fin (![2, 2] k) → ℝ :=
    fun k a ↦ U0 (Fin.cast (by fin_cases k <;> rfl) a) 0
  have hY1 : multilinearContract (prefixProjMatrix U (1 : Fin 2).1) idTensorFinTwo =
      outerProd w := by
    have hstep := multilinearContract_prefixProjMatrix_succ U (by decide : 0 < 2) idTensorFinTwo
    rw [prefixProjMatrix_zero, multilinearContract_one] at hstep
    exact hstep.trans (modeEndo_zero_rank_one_idTensorFinTwo U0)
  have hterm1 :
      frobeniusNorm (multilinearContract (prefixProjMatrix U (1 : Fin 2).1) idTensorFinTwo -
        modeEndo 1 (U 1 * (U 1)ᵀ)
          (multilinearContract (prefixProjMatrix U (1 : Fin 2).1) idTensorFinTwo)) ^ 2 = 0 := by
    rw [hY1]
    have hU1 : U 1 = leadingLeftSingularMatrix (modeUnfold 1 (outerProd w))
        (rank_one_vec_finTwo 1) := by
      have hf := seqTruncatedHOSVD_factors idTensorFinTwo rank_one_vec_finTwo 1; rwa [hY1] at hf
    open scoped Matrix.Norms.Frobenius in
    rw [← frobeniusNorm_modeUnfold_sq 1, modeUnfold_sub, modeUnfold_modeEndo, hU1,
      frobenius_sub_leadingLeftSingularMatrix_proj_sq,
      PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le
        ((multilinearRank_le_cpRank (outerProd w) 1).trans
          ((cpRank_outerProd_le_one w).trans (by decide))),
      sub_self, norm_zero, zero_pow two_ne_zero]
  rw [sq_frobeniusNorm_idTensorFinTwo_sub_prefix0 U (hU 0), hterm1, one_pow, add_zero]

/-- On `idTensorFinTwo`, standard `truncatedHOSVD` at rank `![1, 1]` has Frobenius error bounded
between `1` and `√2`. -/
theorem frobeniusNorm_sub_truncatedHOSVD_idTensorFinTwo_bounds :
    1 ≤ frobeniusNorm (idTensorFinTwo -
          (truncatedHOSVD idTensorFinTwo (r := ![1, 1])
            (by intro k; fin_cases k <;> decide)).eval) ∧
      frobeniusNorm (idTensorFinTwo -
          (truncatedHOSVD idTensorFinTwo (r := ![1, 1])
            (by intro k; fin_cases k <;> decide)).eval) ≤ Real.sqrt 2 := by
  let U := (truncatedHOSVD idTensorFinTwo rank_one_vec_finTwo).factors
  have hU := TuckerDecomp.isOrthogonal_iff.mp
    (isOrthogonal_truncatedHOSVD idTensorFinTwo rank_one_vec_finTwo)
  rw [show truncatedHOSVD idTensorFinTwo (r := ![1, 1]) (by intro k; fin_cases k <;> decide) =
    truncatedHOSVD idTensorFinTwo rank_one_vec_finTwo from rfl]
  constructor
  · refine (pow_le_pow_iff_left₀ zero_le_one (frobeniusNorm_nonneg _) two_ne_zero).mp ?_
    rw [truncatedHOSVD_eval_eq_proj,
      sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU idTensorFinTwo, Fin.sum_univ_two,
      sq_frobeniusNorm_idTensorFinTwo_sub_prefix0 U (hU 0), one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · let e₀ : (k : Fin 2) → Fin (![2, 2] k) → ℝ := fun _ a ↦ if (a : ℕ) = 0 then 1 else 0
    have hB_rk : multilinearRank (outerProd e₀) ≤ ![1, 1] := fun k ↦
      (multilinearRank_le_cpRank (outerProd e₀) k).trans
        ((cpRank_outerProd_le_one e₀).trans (by fin_cases k <;> decide))
    have hB_err : frobeniusNorm (idTensorFinTwo - outerProd e₀) = 1 := by
      refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, sq_frobeniusNorm_finTwoTwo]
      simp only [Pi.sub_apply, idTensorFinTwo_apply, outerProd_apply, Fin.prod_univ_two, e₀,
        finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]; norm_num
    simpa [hB_err] using
      frobeniusNorm_sub_truncatedHOSVD_le idTensorFinTwo rank_one_vec_finTwo hB_rk

/-- The concrete `2 × 2` diagonal tensor with entries `2` at `(0, 0)`, `1` at `(1, 1)`, and `0`
off the diagonal, exhibiting a strict singular-value gap `2 > 1` in both modes. -/
def diagTensorFinTwo : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ :=
  fun i ↦ if (i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 0 then 2
    else if (i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 1 then 1 else 0

/-- Definitional expansion of `Matrix.diagTensorFinTwo`. -/
theorem diagTensorFinTwo_def :
    diagTensorFinTwo = fun i : (k : Fin 2) → Fin (![2, 2] k) ↦
      if (i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 0 then (2 : ℝ)
      else if (i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem diagTensorFinTwo_apply (i : (k : Fin 2) → Fin (![2, 2] k)) :
    diagTensorFinTwo i =
      if (i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 0 then 2
      else if (i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 1 then 1 else 0 := by rfl

/-- `Matrix.diagTensorFinTwo` has full multilinear rank `![2, 2]`. -/
theorem multilinearRank_diagTensorFinTwo : multilinearRank diagTensorFinTwo = ![2, 2] := by
  funext k; fin_cases k <;>
    exact finTwoModeUnfoldRank_eq_two _ diagTensorFinTwo (Matrix.diagonal ![1 / 2, 1])
      fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          norm_num [Fin.sum_univ_two, diagTensorFinTwo_apply, Matrix.diagonal_apply,
            finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]

private lemma diagTensorFinTwo_proj_eq_diag_of_norm (Uk : Matrix (Fin 2) (Fin 1) ℝ)
    (hUk : Uk.IsOrthonormalCols) (hsq : 1 + 3 * Uk 1 0 ^ 2 ≤ 1) :
    Uk * Ukᵀ = Matrix.diagonal ![1, 0] := by
  have h1 : Uk 1 0 = 0 := by nlinarith [sq_nonneg (Uk 1 0)]
  have h0 : Uk 0 0 * Uk 0 0 = 1 := by nlinarith [finTwo_col0_norm_sq hUk]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, h1, h0]

/-- Truncated HOSVD of `Matrix.diagTensorFinTwo` at rank `![1, 1]` uniquely recovers the dominant
`(0, 0)` mode of weight `2` and achieves exact Frobenius error `1`. -/
theorem frobeniusNorm_sub_truncatedHOSVD_diagTensorFinTwo :
    frobeniusNorm (diagTensorFinTwo -
      (truncatedHOSVD diagTensorFinTwo (r := ![1, 1])
        (by intro k; fin_cases k <;> decide)).eval) = 1 := by
  let U := (truncatedHOSVD diagTensorFinTwo rank_one_vec_finTwo).factors
  have hU := TuckerDecomp.isOrthogonal_iff.mp
    (isOrthogonal_truncatedHOSVD diagTensorFinTwo rank_one_vec_finTwo)
  rw [show truncatedHOSVD diagTensorFinTwo (r := ![1, 1]) (by intro k; fin_cases k <;> decide) =
    truncatedHOSVD diagTensorFinTwo rank_one_vec_finTwo from rfl]
  let topTensor : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ :=
    outerProd fun k a ↦ if k = 0 then (if (a : ℕ) = 0 then 2 else 0)
      else (if (a : ℕ) = 0 then 1 else 0)
  have htop_err : frobeniusNorm (diagTensorFinTwo - topTensor) ^ 2 = 1 := by
    rw [sq_frobeniusNorm_finTwoTwo]
    simp only [Pi.sub_apply, diagTensorFinTwo_apply, topTensor, outerProd_apply, Fin.prod_univ_two,
      finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]; norm_num
  have h_le : ∀ k : Fin 2,
      frobeniusNorm (diagTensorFinTwo - modeEndo k (U k * (U k)ᵀ) diagTensorFinTwo) ^ 2 ≤ 1 :=
    fun k ↦ by
      rw [← htop_err]; refine pow_le_pow_left₀ (frobeniusNorm_nonneg _) ?_ 2
      open scoped Matrix.Norms.Frobenius in
      rw [← frobeniusNorm_modeUnfold k, ← frobeniusNorm_modeUnfold k (diagTensorFinTwo - topTensor),
        modeUnfold_sub, modeUnfold_modeEndo, modeUnfold_sub]
      exact frobenius_sub_leadingLeftSingularMatrix_proj_le_of_rank_le
        (modeUnfold k diagTensorFinTwo) (rank_one_vec_finTwo k)
        ((multilinearRank_le_cpRank topTensor k).trans
          ((cpRank_outerProd_le_one _).trans (by fin_cases k <;> decide)))
  let U0 : Matrix (Fin 2) (Fin 1) ℝ := U 0; let U1 : Matrix (Fin 2) (Fin 1) ℝ := U 1
  have hU0_sq :
      frobeniusNorm (diagTensorFinTwo - modeEndo (0 : Fin 2)
          (show Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ from U0 * U0ᵀ)
            diagTensorFinTwo) ^ 2 = 1 + 3 * U0 1 0 ^ 2 := by
    rw [sq_frobeniusNorm_finTwoTwo]; simp only [Pi.sub_apply]
    rw [finTwoTwo_modeEndo_zero (U0 * U0ᵀ) diagTensorFinTwo 0 0,
      finTwoTwo_modeEndo_zero (U0 * U0ᵀ) diagTensorFinTwo 0 1,
      finTwoTwo_modeEndo_zero (U0 * U0ᵀ) diagTensorFinTwo 1 0,
      finTwoTwo_modeEndo_zero (U0 * U0ᵀ) diagTensorFinTwo 1 1]
    simp only [diagTensorFinTwo_apply, finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]
    norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    nlinarith [finTwo_col0_norm_sq (hU 0), sq_nonneg (U0 0 0 ^ 2 - 1)]
  have hU1_sq :
      frobeniusNorm (diagTensorFinTwo - modeEndo (1 : Fin 2)
          (show Matrix (Fin (![2, 2] 1)) (Fin (![2, 2] 1)) ℝ from U1 * U1ᵀ)
            diagTensorFinTwo) ^ 2 = 1 + 3 * U1 1 0 ^ 2 := by
    rw [sq_frobeniusNorm_finTwoTwo]; simp only [Pi.sub_apply]
    rw [finTwoTwo_modeEndo_one (U1 * U1ᵀ) diagTensorFinTwo 0 0,
      finTwoTwo_modeEndo_one (U1 * U1ᵀ) diagTensorFinTwo 0 1,
      finTwoTwo_modeEndo_one (U1 * U1ᵀ) diagTensorFinTwo 1 0,
      finTwoTwo_modeEndo_one (U1 * U1ᵀ) diagTensorFinTwo 1 1]
    simp only [diagTensorFinTwo_apply, finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]
    norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    nlinarith [finTwo_col0_norm_sq (hU 1), sq_nonneg (U1 0 0 ^ 2 - 1)]
  have hP0 := diagTensorFinTwo_proj_eq_diag_of_norm U0 (hU 0) (hU0_sq ▸ h_le 0)
  have hP1 := diagTensorFinTwo_proj_eq_diag_of_norm U1 (hU 1) (hU1_sq ▸ h_le 1)
  have heval : ∀ a b : Fin 2,
      (truncatedHOSVD diagTensorFinTwo rank_one_vec_finTwo).eval (finTwoTwoEquiv.symm (a, b)) =
        if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then 2 else 0 := fun a b ↦ by
    rw [truncatedHOSVD_eval_eq_proj, multilinearContract_apply, ← finTwoTwoEquiv.symm.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hprod : ∀ x y : Fin 2,
        (∏ k : Fin 2, (U k * (U k)ᵀ) (finTwoTwoEquiv.symm (a, b) k)
          (finTwoTwoEquiv.symm (x, y) k)) =
          (U0 * U0ᵀ) a x * (U1 * U1ᵀ) b y := fun x y ↦ by rw [Fin.prod_univ_two]; rfl
    change ((∏ k : Fin 2, (U k * (U k)ᵀ) (finTwoTwoEquiv.symm (a, b) k)
          (finTwoTwoEquiv.symm (0, 0) k)) * diagTensorFinTwo (finTwoTwoEquiv.symm (0, 0)) +
        (∏ k : Fin 2, (U k * (U k)ᵀ) (finTwoTwoEquiv.symm (a, b) k)
          (finTwoTwoEquiv.symm (0, 1) k)) * diagTensorFinTwo (finTwoTwoEquiv.symm (0, 1))) +
        ((∏ k : Fin 2, (U k * (U k)ᵀ) (finTwoTwoEquiv.symm (a, b) k)
          (finTwoTwoEquiv.symm (1, 0) k)) * diagTensorFinTwo (finTwoTwoEquiv.symm (1, 0)) +
        (∏ k : Fin 2, (U k * (U k)ᵀ) (finTwoTwoEquiv.symm (a, b) k)
          (finTwoTwoEquiv.symm (1, 1) k)) * diagTensorFinTwo (finTwoTwoEquiv.symm (1, 1))) = _
    rw [hprod 0 0, hprod 0 1, hprod 1 0, hprod 1 1, hP0, hP1]
    simp only [diagTensorFinTwo_apply, finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply]
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, sq_frobeniusNorm_finTwoTwo]; simp only [Pi.sub_apply]
  rw [heval 0 0, heval 0 1, heval 1 0, heval 1 1]
  simp only [diagTensorFinTwo_apply, finTwoTwoEquiv_symm_zero, finTwoTwoEquiv_symm_one]; norm_num

end Witnesses

end Matrix
