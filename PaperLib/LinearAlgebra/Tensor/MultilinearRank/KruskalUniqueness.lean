module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import PaperLib.LinearAlgebra.Tensor.MultilinearRank.CpRankBounds
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Column Kruskal Rank and Kruskal's 3-Way CP Uniqueness Theorem

Column Kruskal rank of factor matrices, the 2-way rank-support bound and binary tensor linear
independence criterion, Kruskal's Permutation Lemma, permutation alignment by backward induction,
Kruskal's 1977 3-way CP uniqueness theorem over arbitrary fields (`2 * R + 2 ≤ k_A + k_B + k_C`),
rank-one uniqueness, coordinate factor-matrix uniqueness, the bridge to
`PiTensorProduct.IsUniqueTensorRankDecomp`, and concrete rational non-vacuity and sharpness
witnesses.

## Main declarations

* `LinearAlgebra.Tensor.MultilinearRank.colKruskalRank`: column Kruskal rank of factor matrices.
* `LinearAlgebra.Tensor.MultilinearRank.rank_support_bound_tmulDualEval`,
  `LinearAlgebra.Tensor.MultilinearRank.linearIndependent_tmul_of_kruskalRank`,
  `LinearAlgebra.Tensor.MultilinearRank.kruskal_permutation_lemma`,
  `LinearAlgebra.Tensor.MultilinearRank.perm_eq_refl_of_support_invariant`,
  `LinearAlgebra.Tensor.MultilinearRank.kruskalRank_svec_uniqueness`,
  `LinearAlgebra.Tensor.MultilinearRank.rankOne_svec_uniqueness`,
  `LinearAlgebra.Tensor.MultilinearRank.kruskalRank_svec_uniqueness_coord`,
  `LinearAlgebra.Tensor.MultilinearRank.isUniqueTensorRankDecomp_of_kruskal`: Kruskal's 1977
  uniqueness theorem over arbitrary fields (`2 * R + 2 ≤ k_A + k_B + k_C`), `R = 1` uniqueness,
  coordinate factor-matrix uniqueness, and `PiTensorProduct.IsUniqueTensorRankDecomp` bridge.
* `LinearAlgebra.Tensor.MultilinearRank.exists_kruskal_uniqueness_fin_two_witness`,
  `LinearAlgebra.Tensor.MultilinearRank.exists_kruskal_nonunique_sharpness_witness`: rational
  non-vacuity (`R = 2, k_A = k_B = k_C = 2`) and sharpness (`k_A + k_B + k_C = 2 * R + 1`)
  witnesses.
-/

public section

open scoped TensorProduct

namespace LinearAlgebra.Tensor.MultilinearRank

private lemma outerProd_eq_coordSegreMap {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (k : Fin d) → Fin (n k) → R) : Matrix.outerProd u = PiTensorProduct.coordSegreMap R
    (fun k ↦ Fin (n k)) u := by
  ext p; rw [Matrix.outerProd_apply, PiTensorProduct.coordSegreMap_apply]

/-! ### 3. Column Kruskal rank of factor matrices -/

section ColKruskalRank

/-- The column Kruskal rank (`k`-rank) of a factor matrix `M : Matrix (Fin m) (Fin R) K` over a
division ring `K`, defined as `Module.kruskalRank K (fun j i ↦ M i j)`. -/
@[expose] noncomputable def colKruskalRank {m R : ℕ} {K : Type*} [DivisionRing K]
    (M : Matrix (Fin m) (Fin R) K) : ℕ := Module.kruskalRank K (fun j i ↦ M i j)

/-- Definitional expansion of `colKruskalRank`. -/
theorem colKruskalRank_def {m R : ℕ} {K : Type*} [DivisionRing K] (M : Matrix (Fin m) (Fin R) K) :
    colKruskalRank M = Module.kruskalRank K (fun j i ↦ M i j) := rfl

/-- `colKruskalRank M` equals `Module.kruskalRank K M.col`. -/
theorem colKruskalRank_eq_kruskalRank_col {m R : ℕ} {K : Type*} [DivisionRing K]
    (M : Matrix (Fin m) (Fin R) K) : colKruskalRank M = Module.kruskalRank K M.col := rfl

/-- The column Kruskal rank of `M : Matrix (Fin m) (Fin R) K` is at most the column count `R`. -/
theorem colKruskalRank_le_cols {m R : ℕ} {K : Type*} [DivisionRing K]
    (M : Matrix (Fin m) (Fin R) K) : colKruskalRank M ≤ R := by
  rw [colKruskalRank_eq_kruskalRank_col]
  simpa only [Fintype.card_fin] using Module.kruskalRank_le_card (K := K) M.col

/-- Over a field `K`, the column Kruskal rank of `M : Matrix (Fin m) (Fin R) K` is at most the row
dimension `m`. -/
theorem colKruskalRank_le_rows {m R : ℕ} {K : Type*} [Field K] (M : Matrix (Fin m) (Fin R) K) :
    colKruskalRank M ≤ m := Module.kruskalRank_le_fin_dim (K := K) M.col

/-- Over a field `K`, the column Kruskal rank of `M` is bounded above by the matrix rank `M.rank`.
-/
theorem colKruskalRank_le_rank {m R : ℕ} {K : Type*} [Field K] (M : Matrix (Fin m) (Fin R) K) :
    colKruskalRank M ≤ M.rank := by
  rw [colKruskalRank_eq_kruskalRank_col, Matrix.rank_eq_finrank_span_cols]
  exact Module.kruskalRank_le_finrank_span M.col

/-- Characterization of `k ≤ colKruskalRank M` via linear independence of all `k`-column subsets.
-/
theorem le_colKruskalRank_iff {m R : ℕ} {K : Type*} [DivisionRing K]
    {M : Matrix (Fin m) (Fin R) K} {k : ℕ} : k ≤ colKruskalRank M ↔ k ≤ R ∧ ∀ S : Finset (Fin R),
    S.card = k → LinearIndepOn K M.col (S : Set (Fin R)) := by
  rw [colKruskalRank_eq_kruskalRank_col]
  simpa only [Fintype.card_fin] using (Module.le_kruskalRank_iff (K := K) (u := M.col) (k := k))

/-- Any set of at most `colKruskalRank M` columns of `M` is `K`-linearly independent. -/
theorem linearIndepOn_col_of_card_le_colKruskalRank {m R : ℕ} {K : Type*} [DivisionRing K]
    {M : Matrix (Fin m) (Fin R) K} {S : Finset (Fin R)} (hS : S.card ≤ colKruskalRank M) :
    LinearIndepOn K M.col (S : Set (Fin R)) := Module.linearIndepOn_of_card_le_kruskalRank hS

/-- Full column Kruskal rank `colKruskalRank M = R` holds if and only if the columns of `M` are
`K`-linearly independent. -/
theorem colKruskalRank_eq_cols_iff {m R : ℕ} {K : Type*} [DivisionRing K]
    (M : Matrix (Fin m) (Fin R) K) : colKruskalRank M = R ↔ LinearIndependent K M.col := by
  rw [colKruskalRank_eq_kruskalRank_col]; simpa only [Fintype.card_fin] using
    (Module.kruskalRank_eq_card_iff_linearIndependent (K := K) (u := M.col))

/-- Over a field `K`, `colKruskalRank M = R` holds if and only if `M.rank = R`. -/
theorem colKruskalRank_eq_cols_iff_rank {m R : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin R) K) : colKruskalRank M = R ↔ M.rank = R := by
  rw [colKruskalRank_eq_cols_iff, Matrix.rank_eq_finrank_span_cols,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, eq_comm]

/-- For `0 < R`, `1 ≤ colKruskalRank M` holds if and only if every column of `M` is nonzero. -/
theorem one_le_colKruskalRank_iff {m R : ℕ} {K : Type*} [DivisionRing K] [NeZero R]
    (M : Matrix (Fin m) (Fin R) K) : 1 ≤ colKruskalRank M ↔ ∀ j : Fin R, M.col j ≠ 0 :=
    Module.one_le_kruskalRank_iff

/-- For `2 ≤ R`, `2 ≤ colKruskalRank M` holds if and only if every column of `M` is nonzero and no
two distinct columns are collinear. -/
theorem two_le_colKruskalRank_iff {m R : ℕ} {K : Type*} [DivisionRing K] (hR : 2 ≤ R)
    (M : Matrix (Fin m) (Fin R) K) : 2 ≤ colKruskalRank M ↔ (∀ j : Fin R, M.col j ≠ 0) ∧ ∀ i j :
    Fin R, i ≠ j → M.col i ∉ Submodule.span K {M.col j} :=
    Module.two_le_kruskalRank_iff (by simpa only [Fintype.card_fin] using hR)

/-- Right multiplication by a nonsingular diagonal matrix preserves `colKruskalRank`. -/
theorem colKruskalRank_mul_diagonal {m R : ℕ} {K : Type*} [Field K] (M : Matrix (Fin m) (Fin R) K)
    (d : Fin R → Kˣ) : colKruskalRank (M * Matrix.diagonal (fun j ↦ (d j : K))) = colKruskalRank M
    := by
  have hcol : (M * Matrix.diagonal (fun j ↦ (d j : K))).col =
      fun j ↦ (d j : K) • M.col j := by ext j i; simp [Matrix.mul_diagonal, mul_comm]
  rw [colKruskalRank_eq_kruskalRank_col, hcol, Module.kruskalRank_smul_units,
    colKruskalRank_eq_kruskalRank_col]

/-- Column permutation preserves `colKruskalRank`. -/
theorem colKruskalRank_submatrix_equiv {m R R' : ℕ} {K : Type*} [DivisionRing K]
    (M : Matrix (Fin m) (Fin R) K) (σ : Fin R' ≃ Fin R) : colKruskalRank (M.submatrix id σ) =
    colKruskalRank M := by
  have hcol : (M.submatrix id σ).col = M.col ∘ σ := by ext j i; rfl
  rw [colKruskalRank_eq_kruskalRank_col, hcol, Module.kruskalRank_comp_equiv,
    colKruskalRank_eq_kruskalRank_col]

end ColKruskalRank

/-! ### 4. Kruskal's 3-way uniqueness theorem (1977) over arbitrary fields -/

section KruskalUniqueness

/-! #### 4a. Rank-support lemma and binary tensor independence -/

/-- Evaluation of a 2-way tensor `Z : V ⊗[K] W` as a linear map `Module.Dual K V →ₗ[K] W`. -/
@[expose] def tmulDualEval (K V W : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (Z : V ⊗[K] W) : Module.Dual K V →ₗ[K] W where
  toFun φ := TensorProduct.lid K W (TensorProduct.map φ LinearMap.id Z)
  map_add' _ _ := by simp [TensorProduct.map_add_left]
  map_smul' _ _ := by simp [TensorProduct.map_smul_left]

/-- Definitional expansion of `tmulDualEval`. -/
theorem tmulDualEval_def (K V W : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (Z : V ⊗[K] W) (φ : Module.Dual K V) : tmulDualEval K V W Z φ =
    TensorProduct.lid K W (TensorProduct.map φ LinearMap.id Z) := rfl

/-- Evaluation of `tmulDualEval` on an elementary tensor `v ⊗ₜ[K] w`. -/
@[simp, grind =]
theorem tmulDualEval_tmul {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (v : V) (w : W) (φ : Module.Dual K V) : tmulDualEval K V W
    (v ⊗ₜ[K] w) φ = φ v • w := by simp [tmulDualEval_def]

/-- `tmulDualEval` vanishes on `0`. -/
@[simp, grind =]
theorem tmulDualEval_zero {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] : tmulDualEval K V W (0 : V ⊗[K] W) = 0 := by
  ext φ; simp [tmulDualEval_def]

/-- `tmulDualEval` is additive in the tensor argument. -/
theorem tmulDualEval_add {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (Z₁ Z₂ : V ⊗[K] W) : tmulDualEval K V W (Z₁ + Z₂) =
    tmulDualEval K V W Z₁ + tmulDualEval K V W Z₂ := by ext φ; simp [tmulDualEval_def]

/-- `tmulDualEval` commutes with scalar multiplication in the tensor argument. -/
theorem tmulDualEval_smul {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (c : K) (Z : V ⊗[K] W) : tmulDualEval K V W (c • Z) = c •
    tmulDualEval K V W Z := by ext φ; simp [tmulDualEval_def]

/-- `tmulDualEval` commutes with finite sums in the tensor argument. -/
theorem tmulDualEval_sum {K V W ι : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (s : Finset ι) (Z : ι → V ⊗[K] W) : tmulDualEval K V W
    (∑ i ∈ s, Z i) = ∑ i ∈ s, tmulDualEval K V W (Z i) := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, tmulDualEval_add, ih, Finset.sum_insert ha]

/-- **Sylvester span-rank inequality via rank-nullity on `Module.Dual K V →ₗ[K] (S → K) →ₗ[K]
W`**: for `B : Fin R → V`, `C : Fin R → W`, and `x : Fin R → K` with support `S = {i | x i ≠ 0}`,
`finrank K (span K (B '' S)) + finrank K (span K (C '' S)) ≤ S.card + finrank K (range
(tmulDualEval K V W (∑ i, x i • (B i ⊗ₜ[K] C i))))`. -/
theorem finrank_span_add_finrank_span_le_card_add_finrank_range_tmulDualEval
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {R : ℕ} (B : Fin R → V) (C : Fin R → W) (x : Fin R → K)
    [DecidablePred fun i : Fin R ↦ x i ≠ 0] :
    let S : Finset (Fin R) := Finset.univ.filter fun i ↦ x i ≠ 0
    Module.finrank K (Submodule.span K (B '' (S : Set (Fin R)))) +
      Module.finrank K (Submodule.span K (C '' (S : Set (Fin R)))) ≤
      S.card + Module.finrank K
        (LinearMap.range (tmulDualEval K V W (∑ i : Fin R, x i • (B i ⊗ₜ[K] C i)))) := by
  classical
  intro S; let g : Module.Dual K V →ₗ[K] (S → K) :=
    { toFun := fun ψ i ↦ x i.1 * ψ (B i.1), map_add' := fun _ _ ↦ by ext i; simp [mul_add],
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }
  let f : (S → K) →ₗ[K] W :=
    { toFun := fun u ↦ ∑ i : S, u i • C i.1,
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hcomp : f.comp g = tmulDualEval K V W (∑ i : Fin R, x i • (B i ⊗ₜ[K] C i)) := by
    ext ψ; rw [LinearMap.comp_apply, tmulDualEval_sum, LinearMap.sum_apply]
    change ∑ i : S, (x i.1 * ψ (B i.1)) • C i.1 = _
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun i ↦ (x i * ψ (B i)) • C i)]
    simp_rw [tmulDualEval_smul, LinearMap.smul_apply, tmulDualEval_tmul, mul_smul]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      simp [not_not.mp fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)]
  have hf_range : LinearMap.range f = Submodule.span K (C '' (S : Set (Fin R))) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, rfl⟩
      change ∑ i : S, u i • C i.1 ∈ Submodule.span K (C '' (S : Set (Fin R)))
      exact Submodule.sum_mem _ fun (i : S) _ ↦
        Submodule.smul_mem _ (u i) (Submodule.subset_span ⟨i.1, Finset.mem_coe.mpr i.2, rfl⟩)
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨Pi.single (⟨i, Finset.mem_coe.mp hi⟩ : S) 1, by simp [f, Pi.single_apply]⟩
  let V_S := Submodule.span K (B '' (S : Set (Fin R)))
  have : FiniteDimensional K V_S :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image B)
  let g_S : Module.Dual K V_S →ₗ[K] (S → K) :=
    { toFun := fun ψ i ↦ x i.1 * ψ ⟨B i.1, Submodule.subset_span (Set.mem_image_of_mem B i.2)⟩,
      map_add' := fun _ _ ↦ by ext i; simp [mul_add],
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }
  have hgS_inj : Function.Injective g_S := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro ψ hψ; ext ⟨v, hv⟩
    simp only [LinearMap.zero_apply]
    refine Submodule.span_induction (fun _ ⟨i, hi, hix⟩ ↦ ?_) (map_zero ψ)
      (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ ↦ (map_add ψ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).trans (by rw [ih₁, ih₂,
        add_zero]))
      (fun c u hu ih ↦ (map_smul ψ c ⟨u, hu⟩).trans (by rw [ih, smul_zero])) hv
    subst hix; have hiS : i ∈ S := Finset.mem_coe.mp hi
    exact (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hψ) ⟨i, hiS⟩)).resolve_left
      (Finset.mem_filter.mp hiS).2
  have hgS_le_g : LinearMap.range g_S ≤ LinearMap.range g := by
    rintro _ ⟨ψ, rfl⟩; obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := V_S) ψ
    refine ⟨φ, funext fun i ↦ ?_⟩
    have hφ_sub : φ (B i.1) = ψ ⟨B i.1, Submodule.subset_span (Set.mem_image_of_mem B i.2)⟩ := by
      simpa using LinearMap.congr_fun hφ ⟨B i.1, Submodule.subset_span (Set.mem_image_of_mem B i.2)⟩
    simp only [g, g_S, LinearMap.coe_mk, AddHom.coe_mk, hφ_sub]
  have : FiniteDimensional K (LinearMap.range g) :=
    Submodule.finiteDimensional_of_le (le_top : LinearMap.range g ≤ ⊤)
  have hdim_V : Module.finrank K V_S ≤ Module.finrank K (LinearMap.range g) :=
    (Subspace.dual_finrank_eq).symm.trans_le
      (((LinearEquiv.ofInjective g_S hgS_inj).finrank_eq).trans_le
        (Submodule.finrank_mono hgS_le_g))
  let f' := f.comp (LinearMap.range g).subtype
  have hrange_f' : LinearMap.range f' = LinearMap.range (f.comp g) := by
    ext w; simp only [LinearMap.mem_range, f', LinearMap.comp_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨⟨u, ψ, hψ⟩, hw⟩ ↦ ⟨ψ, hψ.symm ▸ hw⟩, fun ⟨ψ, hψ⟩ ↦ ⟨⟨g ψ, ψ, rfl⟩, hψ⟩⟩
  have hker_f' : Module.finrank K (LinearMap.ker f') ≤ Module.finrank K (LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_injective (f :=
      { toFun := fun u ↦ ⟨u.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp u.2)⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
      fun u₁ u₂ hu ↦ Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ (z : S → K)) hu))
  have hrn_f' := LinearMap.finrank_range_add_finrank_ker f'
  have hrn_f := LinearMap.finrank_range_add_finrank_ker f; rw [hrange_f', hcomp] at hrn_f'
  rw [hf_range, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn_f
  change Module.finrank K V_S + Module.finrank K (Submodule.span K (C '' (S : Set (Fin R)))) ≤ _
  omega

/-- **Rank-support lemma for 2-way sums**: for `B : Fin R → V`, `C : Fin R → W`, and `x : Fin R →
K` with support cardinality `m = (Finset.univ.filter fun i ↦ x i ≠ 0).card`, `min m (kruskalRank K
B) + min m (kruskalRank K C) ≤ m + finrank K (range (tmulDualEval ...))`. -/
theorem rank_support_bound_tmulDualEval {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {R : ℕ} (B : Fin R → V) (C : Fin R → W) (x : Fin R → K)
    [DecidablePred fun i : Fin R ↦ x i ≠ 0] :
    let m : ℕ := (Finset.univ.filter fun i ↦ x i ≠ 0).card
    min m (Module.kruskalRank K B) + min m (Module.kruskalRank K C) ≤ m + Module.finrank K
        (LinearMap.range (tmulDualEval K V W (∑ i : Fin R, x i • (B i ⊗ₜ[K] C i)))) := by
  intro m; let S : Finset (Fin R) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hB := Module.min_kruskalRank_card_le_finrank_span (K := K) B S
  have hC := Module.min_kruskalRank_card_le_finrank_span (K := K) C S
  have hsylv := finrank_span_add_finrank_span_le_card_add_finrank_range_tmulDualEval B C x
  change Module.finrank K (Submodule.span K (B '' (S : Set (Fin R)))) +
      Module.finrank K (Submodule.span K (C '' (S : Set (Fin R)))) ≤
    m + Module.finrank K
      (LinearMap.range (tmulDualEval K V W (∑ i : Fin R, x i • (B i ⊗ₜ[K] C i)))) at hsylv
  have hm : m = S.card := rfl; rw [hm]; omega

/-- Subtracted form of the 2-way rank-support bound (`min m k_B + min m k_C - m ≤ rank`). -/
theorem sub_le_finrank_range_tmulDualEval {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {R : ℕ} (B : Fin R → V) (C : Fin R → W) (x : Fin R → K)
    [DecidablePred fun i : Fin R ↦ x i ≠ 0] :
    let m : ℕ := (Finset.univ.filter fun i ↦ x i ≠ 0).card
    min m (Module.kruskalRank K B) + min m (Module.kruskalRank K C) - m ≤ Module.finrank K
        (LinearMap.range (tmulDualEval K V W (∑ i : Fin R, x i • (B i ⊗ₜ[K] C i)))) := by
  have h := rank_support_bound_tmulDualEval B C x; dsimp only at h ⊢; omega

/-- **Kruskal's binary linear independence criterion**: over any field `K`, if `R + 1 ≤
Module.kruskalRank K B + Module.kruskalRank K C` (in particular whenever `R + 2 ≤
Module.kruskalRank K B + Module.kruskalRank K C`), then the rank-one tensors `fun i ↦ B i ⊗ₜ[K] C
i` are `K`-linearly independent. -/
theorem linearIndependent_tmul_of_kruskalRank {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {R : ℕ} (B : Fin R → V) (C : Fin R → W)
    (hkr : R + 1 ≤ Module.kruskalRank K B + Module.kruskalRank K C) : LinearIndependent K
    (fun i : Fin R ↦ B i ⊗ₜ[K] C i) := by classical
  rw [Fintype.linearIndependent_iff]; intro x hx i₀; by_contra hxi₀
  let S : Finset (Fin R) := Finset.univ.filter fun i ↦ x i ≠ 0; have hm_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hxi₀⟩⟩
  have hm_le : S.card ≤ R := by simpa using Finset.card_le_univ S
  have hkB_le : Module.kruskalRank K B ≤ R := by simpa using Module.kruskalRank_le_card (K := K) B
  have hkC_le : Module.kruskalRank K C ≤ R := by simpa using Module.kruskalRank_le_card (K := K) C
  have hbound := rank_support_bound_tmulDualEval B C x
  rw [hx, tmulDualEval_zero, LinearMap.range_zero, finrank_bot] at hbound
  change min S.card (Module.kruskalRank K B) + min S.card (Module.kruskalRank K C) ≤
    S.card + 0 at hbound
  omega

/-- Contraction of a 3-way tensor `T : U ⊗[K] (V ⊗[K] W)` in the first slot against `x :
Module.Dual K U`, producing a 2-way tensor in `V ⊗[K] W`. -/
@[expose] def modeZeroContract3 (K U V W : Type*) [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (T : U ⊗[K] (V ⊗[K] W)) :
    Module.Dual K U →ₗ[K] (V ⊗[K] W) := tmulDualEval K U (V ⊗[K] W) T

/-- Evaluation of `modeZeroContract3` on a rank-one 3-way tensor `u ⊗ₜ[K] (v ⊗ₜ[K] w)`. -/
@[simp, grind =] theorem modeZeroContract3_tmul {K U V W : Type*} [CommSemiring K]
    [AddCommMonoid U] [Module K U] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (u : U) (v : V) (w : W) (x : Module.Dual K U) : modeZeroContract3 K U V W
    (u ⊗ₜ[K] (v ⊗ₜ[K] w)) x = x u • (v ⊗ₜ[K] w) := tmulDualEval_tmul u (v ⊗ₜ[K] w) x

/-- `modeZeroContract3` on a finite sum of rank-one tensors. -/
theorem modeZeroContract3_sum {K U V W ι : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (s : Finset ι) (A : ι → U)
    (B : ι → V) (C : ι → W) (x : Module.Dual K U) : modeZeroContract3 K U V W
    (∑ i ∈ s, A i ⊗ₜ[K] (B i ⊗ₜ[K] C i)) x = ∑ i ∈ s, x (A i) • (B i ⊗ₜ[K] C i) := by
  rw [modeZeroContract3, tmulDualEval_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ tmulDualEval_tmul (A i) (B i ⊗ₜ[K] C i) x

private lemma finrank_range_tmulDualEval_sum_le {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {R' : ℕ} (B' : Fin R' → V) (C' : Fin R' → W)
    (y : Fin R' → K) [DecidablePred fun j : Fin R' ↦ y j ≠ 0] : Module.finrank K
    (LinearMap.range (tmulDualEval K V W (∑ j : Fin R', y j • (B' j ⊗ₜ[K] C' j)))) ≤
    (Finset.univ.filter fun j : Fin R' ↦ y j ≠ 0).card := by classical
  let S' : Finset (Fin R') := Finset.univ.filter fun j ↦ y j ≠ 0
  have hle : LinearMap.range (tmulDualEval K V W (∑ j : Fin R', y j • (B' j ⊗ₜ[K] C' j))) ≤
      Submodule.span K (C' '' (S' : Set (Fin R'))) := by
    rintro _ ⟨ψ, rfl⟩; rw [tmulDualEval_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [tmulDualEval_smul, LinearMap.smul_apply, tmulDualEval_tmul]; by_cases hj : y j = 0
    · simp [hj]
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩))
  have : FiniteDimensional K (Submodule.span K (C' '' (S' : Set (Fin R')))) :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S').image C')
  rw [← Finset.coe_image] at hle; exact (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card _).trans Finset.card_image_le)

/-- **Kruskal support inequality for 3-way tensor equality**: if `∑ i : Fin R, A i ⊗ₜ[K] (B i
⊗ₜ[K] C i) = ∑ j : Fin R', A' j ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)` and `2 * R + 2 ≤ kruskalRank K A +
kruskalRank K B + kruskalRank K C`, then for every dual functional `x : Module.Dual K U` with
support weight `w(x ∘ A') ≤ R - kruskalRank K A + 1`, we have `w(x ∘ A) ≤ w(x ∘ A')`. -/
theorem support_card_le_of_kruskal {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {R R' : ℕ} {A : Fin R → U}
    {B : Fin R → V} {C : Fin R → W} {A' : Fin R' → U} {B' : Fin R' → V} {C' : Fin R' → W} (heq : ∑
    i : Fin R, A i ⊗ₜ[K] (B i ⊗ₜ[K] C i) = ∑ j : Fin R', A' j ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)) (hkr : 2 *
    R + 2 ≤ Module.kruskalRank K A + Module.kruskalRank K B + Module.kruskalRank K C)
    (x : Module.Dual K U) [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0]
    [DecidablePred fun j : Fin R' ↦ x (A' j) ≠ 0] (hx : (Finset.univ.filter fun j : Fin R' ↦ x (A'
    j) ≠ 0).card ≤ R - Module.kruskalRank K A + 1) :
    (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card ≤
    (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card := by
  have hcon : ∑ i : Fin R, x (A i) • (B i ⊗ₜ[K] C i) =
      ∑ j : Fin R', x (A' j) • (B' j ⊗ₜ[K] C' j) := by
    simpa only [modeZeroContract3_sum] using congrArg (fun T ↦ modeZeroContract3 K U V W T x) heq
  have hlb := rank_support_bound_tmulDualEval B C (fun i ↦ x (A i))
  have hub := finrank_range_tmulDualEval_sum_le B' C' (fun j ↦ x (A' j)); rw [← hcon] at hub
  have hkA_le : Module.kruskalRank K A ≤ R := by simpa using Module.kruskalRank_le_card (K := K) A
  have hkB_le : Module.kruskalRank K B ≤ R := by simpa using Module.kruskalRank_le_card (K := K) B
  have hkC_le : Module.kruskalRank K C ≤ R := by simpa using Module.kruskalRank_le_card (K := K) C
  have hm_le : (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card ≤ R := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0)
  dsimp only at hlb; omega

private lemma exists_dual_eq_zero_on_and_ne_zero {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] {E : Submodule K U} {u : U} (hu : u ∉ E) : ∃ x : Module.Dual K U,
    (∀ v ∈ E, x v = 0) ∧ x u ≠ 0 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K
    ((Submodule.Quotient.mk_eq_zero E).not.mpr hu)
  exact ⟨g.comp E.mkQ, fun v hv ↦ by simp [(Submodule.Quotient.mk_eq_zero E).mpr hv], by simp [hg]⟩

/-- From the Kruskal support inequality `w(x ∘ A') ≤ R - k_A + 1 → w(x ∘ A) ≤ w(x ∘ A')`, we
deduce `Submodule.span K (Set.range A) ≤ Submodule.span K (Set.range A')`. -/
theorem span_le_span_of_support_le {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {R R' : ℕ} {A : Fin R → U} {A' : Fin R' → U} (bound : ℕ) (hbound : 0 ≤ bound) (hsupp : ∀ x :
    Module.Dual K U, ∀ [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0] [DecidablePred fun j : Fin R' ↦
    x (A' j) ≠ 0], (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card ≤ bound →
    (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card ≤ (Finset.univ.filter fun j : Fin R' ↦ x
    (A' j) ≠ 0).card) : Submodule.span K (Set.range A) ≤ Submodule.span K (Set.range A') :=
    by classical
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; by_contra hi
  obtain ⟨x, hxE, hxi⟩ := exists_dual_eq_zero_on_and_ne_zero hi
  have hx0 : (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦
      not_not.mpr (hxE (A' j) (Submodule.subset_span ⟨j, rfl⟩)))
  have hle := hsupp x (hx0 ▸ hbound); rw [hx0, Nat.le_zero, Finset.card_eq_zero] at hle
  exact (Finset.filter_eq_empty_iff.mp hle) (Finset.mem_univ i) hxi

/-! #### 4b. Kruskal's Permutation Lemma and permutation alignment by backward induction -/

private lemma exists_dual_ker_inf_eq_of_lt_finrank {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] {E B : Submodule K U} [FiniteDimensional K B] (hEB : E ≤ B)
    (hdim : Module.finrank K E + 1 = Module.finrank K B) : ∃ x : Module.Dual K U, E =
    LinearMap.ker x ⊓ B := by
  obtain ⟨u, huB, huE⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hEB fun h ↦ by subst h; omega)
  obtain ⟨x, hxE, hxu⟩ := exists_dual_eq_zero_on_and_ne_zero huE
  have hle : E ≤ LinearMap.ker x ⊓ B := fun v hv ↦ ⟨LinearMap.mem_ker.mpr (hxE v hv), hEB hv⟩
  have hker_dim := Module.Dual.finrank_ker_inf_add_one
    (fun h : B ≤ LinearMap.ker x ↦ hxu (LinearMap.mem_ker.mp (h huB)))
  have : FiniteDimensional K ↥(LinearMap.ker x ⊓ B) :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  exact ⟨x, Submodule.eq_of_le_of_finrank_eq hle (by omega)⟩

private lemma finrank_sup_span_singleton_of_notMem {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] {E : Submodule K U} [FiniteDimensional K E] {u : U} (huE : u ∉ E) :
    Module.finrank K ↥(E ⊔ Submodule.span K {u}) = Module.finrank K E + 1 := by
  have hu0 : u ≠ 0 := fun h ↦ huE (h ▸ E.zero_mem)
  have hinf : E ⊓ Submodule.span K {u} = ⊥ := eq_bot_iff.mpr fun v ⟨hvE, hvu⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hvu with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (huE ((E.smul_mem_iff hc).mp hvE))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq E (Submodule.span K {u})
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton (K := K) hu0] at hsup

private lemma exists_two_step_spans {K U : Type*} [Field K] [AddCommGroup U] [Module K U] {R : ℕ}
    (A : Fin R → U) (E : Submodule K U) (hEA : E ≤ Submodule.span K (Set.range A)) (hdim :
    Module.finrank K E + 2 ≤ Module.finrank K (Submodule.span K (Set.range A))) : ∃ j₁ j₂ : Fin R,
    A j₁ ∉ E ∧ A j₂ ∉ E ∧ E ⊔ Submodule.span K {A j₁} ≠ E ⊔ Submodule.span K {A j₂} ∧
    (E ⊔ Submodule.span K {A j₁}) ⊓ (E ⊔ Submodule.span K {A j₂}) = E := by
  let A_span := Submodule.span K (Set.range A)
  have : FiniteDimensional K A_span := FiniteDimensional.span_of_finite K (Set.finite_range A)
  have hFD : ∀ G : Submodule K U, G ≤ A_span → FiniteDimensional K G := fun G hG ↦
    FiniteDimensional.of_injective (Submodule.inclusion hG) (Submodule.inclusion_injective hG)
  have hex : ∀ G : Submodule K U, G ≤ A_span → Module.finrank K G < Module.finrank K A_span →
      ∃ j : Fin R, A j ∉ G := fun G hGA hG ↦ by
    by_contra! hall
    have : FiniteDimensional K G := hFD G hGA
    have hle : A_span ≤ G := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j)
    have := Submodule.finrank_mono hle; omega
  have : FiniteDimensional K E := hFD E hEA
  obtain ⟨j₁, hj₁⟩ := hex E hEA (by dsimp only [A_span]; omega)
  let F₁ := E ⊔ Submodule.span K {A j₁}
  have hF₁_dim : Module.finrank K F₁ = Module.finrank K E + 1 :=
    finrank_sup_span_singleton_of_notMem hj₁
  have hF₁_le : F₁ ≤ A_span :=
    sup_le hEA (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j₁,
      rfl⟩)))
  have : FiniteDimensional K F₁ := hFD F₁ hF₁_le
  obtain ⟨j₂, hj₂F₁⟩ := hex F₁ hF₁_le (by dsimp only [A_span]; omega)
  have hj₂E : A j₂ ∉ E := fun h ↦ hj₂F₁ ((le_sup_left : E ≤ F₁) h)
  let F₂ := E ⊔ Submodule.span K {A j₂}
  have hF₂_dim : Module.finrank K F₂ = Module.finrank K E + 1 :=
    finrank_sup_span_singleton_of_notMem hj₂E
  have : FiniteDimensional K F₂ := hFD F₂
    (sup_le hEA (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j₂,
      rfl⟩))))
  have hne : F₁ ≠ F₂ :=
    fun h ↦ hj₂F₁ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (A j₂)))
  have hlt : F₁ ⊓ F₂ < F₁ :=
    lt_of_le_of_ne inf_le_left fun h ↦
      hne (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by omega))
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hE_le : E ≤ F₁ ⊓ F₂ := le_inf le_sup_left le_sup_left; have := Submodule.finrank_mono hE_le
  exact ⟨j₁, j₂, hj₁, hj₂E, hne, (Submodule.eq_of_le_of_finrank_eq hE_le (by omega)).symm⟩

private lemma finrank_span_sub_le_card_filter_mem {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] {R : ℕ} (A : Fin R → U) (S : Finset (Fin R))
    [DecidablePred fun i : Fin R ↦ A i ∈ Submodule.span K (A '' ↑S)] : Module.finrank K
    (Submodule.span K (A '' ↑S)) ≤
    (Finset.univ.filter fun i : Fin R ↦ A i ∈ Submodule.span K (A '' ↑S)).card := by classical
  have h1 : Module.finrank K (Submodule.span K (A '' ↑S)) ≤ S.card := by
    rw [← Finset.coe_image]; exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  exact h1.trans (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Submodule.subset_span ⟨i, hi, rfl⟩⟩)

private lemma kruskal_perm_out_le_bwd {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {R R' : ℕ} {A : Fin R → U} {A' : Fin R' → U}
    (hAA' : Submodule.span K (Set.range A) ≤ Submodule.span K (Set.range A')) (hsupp : ∀ x :
    Module.Dual K U, ∀ [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0] [DecidablePred fun j : Fin R' ↦
    x (A' j) ≠ 0], (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card ≤ R' - Module.finrank K
    (Submodule.span K (Set.range A')) + 1 → (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card
    ≤ (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card) : ∀ (k : ℕ) (E : Submodule K U),
    (∃ S : Finset (Fin R'), E = Submodule.span K (A' '' ↑S)) → Module.finrank K
    (Submodule.span K (Set.range A')) - Module.finrank K E = k → ∀
    [DecidablePred fun i : Fin R ↦ A i ∉ E] [DecidablePred fun j : Fin R' ↦ A' j ∉ E],
    (Finset.univ.filter fun i : Fin R ↦ A i ∉ E).card ≤
    (Finset.univ.filter fun j : Fin R' ↦ A' j ∉ E).card := by classical
  let A_span := Submodule.span K (Set.range A'); let d' := Module.finrank K A_span
  have : FiniteDimensional K A_span := FiniteDimensional.span_of_finite K (Set.finite_range A')
  let out {m : ℕ} (M : Fin m → U) (E : Submodule K U) :=
    (Finset.univ.filter fun i : Fin m ↦ M i ∉ E).card
  let IsSpan (E : Submodule K U) := ∃ S : Finset (Fin R'), E = Submodule.span K (A' '' ↑S)
  have hSpan_le : ∀ {E}, IsSpan E → E ≤ A_span :=
    fun ⟨_, h⟩ ↦ h ▸ Submodule.span_mono (Set.image_subset_range A' _)
  suffices hmain : ∀ k E, IsSpan E → d' - Module.finrank K E = k → out A E ≤ out A' E by
    intro k E hE hk d1 d2; convert hmain k E hE hk
  intro k; induction k with
  | zero =>
    intro E hE hk; have hEA := hSpan_le hE
    have heqE := Submodule.eq_of_le_of_finrank_eq hEA (by have := Submodule.finrank_mono hEA; omega)
    have ha0 : out A E = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦
      not_not.mpr (heqE ▸ hAA' (Submodule.subset_span ⟨i, rfl⟩)))
    omega
  | succ k ih =>
    intro E hE hk; have hEA := hSpan_le hE; have : FiniteDimensional K E :=
      FiniteDimensional.of_injective (Submodule.inclusion hEA) (Submodule.inclusion_injective hEA)
    have hdimE_lt : Module.finrank K E < d' := by have := Submodule.finrank_mono hEA; omega
    by_cases hk0 : k = 0
    · subst hk0; obtain ⟨x, hxE⟩ := exists_dual_ker_inf_eq_of_lt_finrank hEA (by omega)
      have hker_card : ∀ {m : ℕ} (M : Fin m → U), Submodule.span K (Set.range M) ≤ A_span →
          out M E = (Finset.univ.filter fun i : Fin m ↦ x (M i) ≠ 0).card := fun M hMA ↦
        congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
          have hi : M i ∈ A_span := hMA (Submodule.subset_span ⟨i, rfl⟩); simp [hxE, hi])
      have ha_eq := hker_card A hAA'; have ha'_eq := hker_card A' le_rfl; rcases hE with ⟨S, hES⟩
      have hdim_le_in : Module.finrank K E ≤ (Finset.univ.filter fun j : Fin R' ↦ A' j ∈ E).card :=
        hES ▸ finrank_span_sub_le_card_filter_mem A' S
      have ha'_part : (Finset.univ.filter fun j : Fin R' ↦ A' j ∈ E).card + out A' E = R' := by
        simpa [out] using
          Finset.card_filter_add_card_filter_not (fun j : Fin R' ↦ A' j ∈ E) (s := Finset.univ)
      rw [ha_eq, ha'_eq]; exact hsupp x (by rw [← ha'_eq]; change _ ≤ R' - d' + 1; omega)
    · obtain ⟨j₁, j₂, hj₁, hj₂, hne12, _⟩ :=
        exists_two_step_spans A' E hEA (by change Module.finrank K E + 2 ≤ d'; omega)
      let J_out := Finset.univ.filter fun j : Fin R' ↦ A' j ∉ E
      let F_of (j : Fin R') := E ⊔ Submodule.span K {A' j}; let ℱ := J_out.image F_of
      have hF_span : ∀ F ∈ ℱ, IsSpan F ∧ Module.finrank K F = Module.finrank K E + 1 ∧ E ≤ F := by
        intro F hF; rcases Finset.mem_image.mp hF with ⟨j, hj, rfl⟩; rcases hE with ⟨S, hES⟩
        refine ⟨⟨insert j S, ?_⟩, finrank_sup_span_singleton_of_notMem (Finset.mem_filter.mp hj).2,
          le_sup_left⟩
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hES, sup_comm]
      have hcard_ℱ : 2 ≤ ℱ.card := by
        refine (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card fun F hF ↦ ?_)
        rcases Finset.mem_insert.mp hF with rfl | hF2
        · exact Finset.mem_image_of_mem F_of (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩)
        · rw [Finset.mem_singleton.mp hF2]
          exact Finset.mem_image_of_mem F_of (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩)
      have huniq_F : ∀ {v : U}, v ∉ E → (ℱ.filter fun F ↦ v ∈ F).card ≤ 1 := by
        intro v hvE; rw [Finset.card_le_one_iff]; intro F₁ F₂ hF₁ hF₂
        have h1 := hF_span F₁ (Finset.mem_filter.mp hF₁).1
        have h2 := hF_span F₂ (Finset.mem_filter.mp hF₂).1
        have hEv_dim := finrank_sup_span_singleton_of_notMem hvE
        have hsup_eq : ∀ F, IsSpan F → Module.finrank K F = Module.finrank K E + 1 → E ≤ F →
            v ∈ F → E ⊔ Submodule.span K {v} = F := fun F hFs hFd hEF hvF ↦ by
          have : FiniteDimensional K F :=
            FiniteDimensional.of_injective (Submodule.inclusion (hSpan_le hFs))
              (Submodule.inclusion_injective _)
          exact Submodule.eq_of_le_of_finrank_eq
            (sup_le hEF (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvF)))
            (hEv_dim.trans hFd.symm)
        exact (hsup_eq F₁ h1.1 h1.2.1 h1.2.2 (Finset.mem_filter.mp hF₁).2).symm.trans
          (hsup_eq F₂ h2.1 h2.2.1 h2.2.2 (Finset.mem_filter.mp hF₂).2)
      have hswap : ∀ {m : ℕ} (M : Fin m → U),
          ∑ F ∈ ℱ, out M F = ∑ i : Fin m, (ℱ.filter fun F ↦ M i ∉ F).card := fun M ↦ by
        simp only [out, Finset.card_filter]; exact Finset.sum_comm
      have hsum_outA : (ℱ.card - 1) * out A E ≤ ∑ F ∈ ℱ, out A F := by
        let A_out := Finset.univ.filter fun i : Fin R ↦ A i ∉ E
        rw [hswap A]; refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ A_out))
        change (ℱ.card - 1) * A_out.card ≤ _
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have hpart := Finset.card_filter_add_card_filter_not (fun F ↦ A i ∈ F) (s := ℱ)
        have := huniq_F (Finset.mem_filter.mp hi).2; omega
      have hsum_outA' : ∑ F ∈ ℱ, out A' F = (ℱ.card - 1) * out A' E := by
        have hsplit : ∑ j : Fin R', (ℱ.filter fun F ↦ A' j ∉ F).card =
            ∑ j ∈ J_out, (ℱ.filter fun F ↦ A' j ∉ F).card := by
          refine (Finset.sum_subset (Finset.subset_univ J_out) fun j _ hj ↦ ?_).symm
          have hjE : A' j ∈ E :=
            not_not.mp fun hnot ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun F hF ↦
            not_not.mpr ((hF_span F hF).2.2 hjE))
        have hconst : ∀ j ∈ J_out, (ℱ.filter fun F ↦ A' j ∉ F).card = ℱ.card - 1 := fun j hj ↦ by
          have hge1 : 1 ≤ (ℱ.filter fun F ↦ A' j ∈ F).card :=
            Finset.card_pos.mpr ⟨F_of j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem F_of hj,
              Submodule.mem_sup_right (Submodule.mem_span_singleton_self (A' j))⟩⟩
          have hle1 := huniq_F (Finset.mem_filter.mp hj).2
          have hpart := Finset.card_filter_add_card_filter_not (fun F ↦ A' j ∈ F) (s := ℱ); omega
        rw [hswap A', hsplit, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_ih : ∑ F ∈ ℱ, out A F ≤ ∑ F ∈ ℱ, out A' F :=
        Finset.sum_le_sum fun F hF ↦ ih F (hF_span F hF).1 (by have := (hF_span F hF).2.1; omega)
      exact Nat.le_of_mul_le_mul_left (hsum_outA.trans (hsum_ih.trans_eq hsum_outA')) (by omega)

/-- **Kruskal's Permutation Lemma** over any field `K`: given `R' ≤ R`, nonzero vector families `A
: Fin R → U` and `A' : Fin R' → U` with `span(A) ≤ span(A')`, and `w(x ∘ A') ≤ R' - d' + 1 → w(x ∘
A) ≤ w(x ∘ A')` (where `d' = dim span(A')`), we deduce `R' = R` and a bijection `σ : Fin R' ≃ Fin
R` with nonzero units `α : Fin R' → Kˣ` such that `A' j = (α j : K) • A (σ j)` for every `j : Fin
R'`. -/
theorem kruskal_permutation_lemma {K U : Type*} [Field K] [AddCommGroup U] [Module K U] {R R' : ℕ}
    (hR' : R' ≤ R) {A : Fin R → U} {A' : Fin R' → U} (hA : ∀ i, A i ≠ 0) (hA' : ∀ j, A' j ≠ 0)
    (hAA' : Submodule.span K (Set.range A) ≤ Submodule.span K (Set.range A')) (hsupp : ∀ x :
    Module.Dual K U, ∀ [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0] [DecidablePred fun j : Fin R' ↦
    x (A' j) ≠ 0], (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card ≤ R' - Module.finrank K
    (Submodule.span K (Set.range A')) + 1 → (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card
    ≤ (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card) : R' = R ∧ ∃ (σ : Fin R' ≃ Fin R)
    (α : Fin R' → Kˣ), ∀ j : Fin R', A' j = (α j : K) • A (σ j) := by classical
  have hOut_le := kruskal_perm_out_le_bwd hAA' hsupp
  have hbot_ineq := hOut_le _ ⊥ ⟨∅, by simp⟩ rfl
  have hbot_card : ∀ {m : ℕ} (M : Fin m → U), (∀ i, M i ≠ 0) →
      (Finset.univ.filter fun i : Fin m ↦ M i ∉ (⊥ : Submodule K U)).card = m := fun M hM ↦ by
    rw [Finset.filter_eq_self.mpr fun i _ ↦ by rw [Submodule.mem_bot]; exact hM i,
      Finset.card_univ, Fintype.card_fin]
  have haOut_bot := hbot_card A hA; have ha'Out_bot := hbot_card A' hA'
  obtain rfl : R' = R := by omega
  refine ⟨rfl, ?_⟩
  let ℒ : Finset (Submodule K U) := Finset.univ.image fun j : Fin R' ↦ Submodule.span K {A' j}
  let inM (M : Fin R' → U) (L : Submodule K U) := (Finset.univ.filter fun i : Fin R' ↦ M i ∈ L).card
  have hinA'_le_inA : ∀ L ∈ ℒ, inM A' L ≤ inM A L := fun L hL ↦ by
    rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
    have hout := hOut_le _ (Submodule.span K {A' j}) ⟨{j}, by simp⟩ rfl
    have ha_p := Finset.card_filter_add_card_filter_not
      (fun i ↦ A i ∈ Submodule.span K {A' j}) (s := Finset.univ)
    have ha'_p := Finset.card_filter_add_card_filter_not
      (fun j' ↦ A' j' ∈ Submodule.span K {A' j}) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at ha_p ha'_p; dsimp only [inM]; omega
  have hspan_eq_of_mem : ∀ {u : U} {L : Submodule K U}, u ≠ 0 → L ∈ ℒ → u ∈ L →
      Submodule.span K {u} = L := fun {u L} hu0 hL huL ↦ by
    rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
    have hdim := finrank_span_singleton (K := K) (hA' j)
    have : FiniteDimensional K (Submodule.span K {A' j}) :=
      FiniteDimensional.of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL))
      ((finrank_span_singleton (K := K) hu0).trans hdim.symm)
  have huniq_L : ∀ {u : U}, u ≠ 0 → (ℒ.filter fun L ↦ u ∈ L).card ≤ 1 := by
    intro u hu0; rw [Finset.card_le_one_iff]; intro L₁ L₂ hL₁ hL₂
    exact (hspan_eq_of_mem hu0 (Finset.mem_filter.mp hL₁).1 (Finset.mem_filter.mp hL₁).2).symm.trans
      (hspan_eq_of_mem hu0 (Finset.mem_filter.mp hL₂).1 (Finset.mem_filter.mp hL₂).2)
  have hswap : ∀ M : Fin R' → U, ∑ L ∈ ℒ, inM M L = ∑ i : Fin R', (ℒ.filter fun L ↦ M i ∈ L).card :=
    fun M ↦ by simp only [inM, Finset.card_filter]; exact Finset.sum_comm
  have hsum_inA' : ∑ L ∈ ℒ, inM A' L = R' := by
    have h1 : ∀ j : Fin R', (ℒ.filter fun L ↦ A' j ∈ L).card = 1 := fun j ↦
      le_antisymm (huniq_L (hA' j)) (Finset.card_pos.mpr ⟨Submodule.span K {A' j},
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
          Submodule.mem_span_singleton_self (A' j)⟩⟩)
    simp [hswap A', h1]
  have hsum_inA_le : ∑ L ∈ ℒ, inM A L ≤ R' :=
    (hswap A).symm ▸ (Finset.sum_le_sum fun i _ ↦ huniq_L (hA i)).trans (by simp)
  have hsum_eq : ∑ L ∈ ℒ, inM A' L = ∑ L ∈ ℒ, inM A L :=
    le_antisymm (Finset.sum_le_sum hinA'_le_inA) (hsum_inA_le.trans_eq hsum_inA'.symm)
  have ha_in_ℒ : ∀ i : Fin R', Submodule.span K {A i} ∈ ℒ := fun i ↦ by
    have hc1 := (Finset.sum_eq_sum_iff_of_le (fun i' _ ↦ huniq_L (hA i'))).mp
      (by simpa [hswap A] using hsum_eq.symm.trans hsum_inA') i (Finset.mem_univ i)
    obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hc1
    rcases Finset.mem_filter.mp (hL ▸ Finset.mem_singleton_self L) with ⟨hL_in, hai_in⟩
    rwa [hspan_eq_of_mem (hA i) hL_in hai_in]
  have hcard_fiber : ∀ L : Submodule K U,
      Fintype.card {j : Fin R' // Submodule.span K {A' j} = L} =
        Fintype.card {i : Fin R' // Submodule.span K {A i} = L} := fun L ↦ by
    by_cases hL : L ∈ ℒ
    · have ha'_iff : ∀ j : Fin R', Submodule.span K {A' j} = L ↔ A' j ∈ L :=
        fun j ↦ ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (hA' j) hL⟩
      have ha_iff : ∀ i : Fin R', Submodule.span K {A i} = L ↔ A i ∈ L :=
        fun i ↦ ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (hA i) hL⟩
      simpa only [inM, Fintype.card_subtype, ha'_iff, ha_iff] using
        (Finset.sum_eq_sum_iff_of_le hinA'_le_inA).mp hsum_eq L hL
    · have : IsEmpty {j : Fin R' // Submodule.span K {A' j} = L} :=
        ⟨fun ⟨j, hj⟩ ↦ hL (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      have : IsEmpty {i : Fin R' // Submodule.span K {A i} = L} :=
        ⟨fun ⟨i, hi⟩ ↦ hL (hi ▸ ha_in_ℒ i)⟩
      simp
  let ef (L : Submodule K U) := Fintype.equivOfCardEq (hcard_fiber L)
  let σ : Fin R' ≃ Fin R' := Equiv.ofFiberEquiv ef
  have hmem_span : ∀ j : Fin R', A' j ∈ Submodule.span K {A (σ j)} :=
    fun j ↦ (Equiv.ofFiberEquiv_map ef j).symm ▸ Submodule.mem_span_singleton_self (A' j)
  choose c hc using fun j ↦ Submodule.mem_span_singleton.mp (hmem_span j)
  exact ⟨σ, fun j ↦ Units.mk0 (c j) (fun h0 ↦ hA' j (by rw [← hc j, h0, zero_smul])),
    fun j ↦ (hc j).symm⟩

/-! #### 4c. Alignment of the three mode permutations and main uniqueness theorems -/

private lemma two_le_kruskal_modes {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {R : ℕ} {A : Fin R → U}
    {B : Fin R → V} {C : Fin R → W} (hkr : 2 * R + 2 ≤ Module.kruskalRank K A + Module.kruskalRank
    K B + Module.kruskalRank K C) : 2 ≤ R ∧ 2 ≤ Module.kruskalRank K A ∧ 2 ≤ Module.kruskalRank K
    B ∧ 2 ≤ Module.kruskalRank K C ∧ (∀ i, A i ≠ 0) ∧ (∀ i, B i ≠ 0) ∧ (∀ i, C i ≠ 0) := by
  have hkA : Module.kruskalRank K A ≤ R := by simpa using Module.kruskalRank_le_card (K := K) A
  have hkB : Module.kruskalRank K B ≤ R := by simpa using Module.kruskalRank_le_card (K := K) B
  have hkC : Module.kruskalRank K C ≤ R := by simpa using Module.kruskalRank_le_card (K := K) C
  have hR2 : 2 ≤ R := by omega
  have : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩; exact ⟨hR2, by omega, by omega, by omega,
    (Module.one_le_kruskalRank_iff (K := K)).mp (by omega),
    (Module.one_le_kruskalRank_iff (K := K)).mp (by omega),
    (Module.one_le_kruskalRank_iff (K := K)).mp (by omega)⟩

private lemma range_tmulDualEval_finset_sum {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {ι : Type*} (S : Finset ι) (u : ι → V) (v : ι → W)
    (c : ι → K) (hu : LinearIndepOn K u (S : Set ι)) (hc : ∀ i ∈ S, c i ≠ 0) : LinearMap.range
    (tmulDualEval K V W (∑ i ∈ S, c i • (u i ⊗ₜ[K] v i))) = Submodule.span K (v '' (S : Set ι)) :=
    by classical
  let Z := ∑ i ∈ S, c i • (u i ⊗ₜ[K] v i); refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨φ, rfl⟩; change tmulDualEval K V W Z φ ∈ Submodule.span K (v '' (S : Set ι))
    simp only [Z, tmulDualEval_sum, LinearMap.sum_apply, tmulDualEval_smul, LinearMap.smul_apply,
      tmulDualEval_tmul, smul_smul]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩; obtain ⟨ψ, hψ⟩ := hu.linearIndependent.exists_dual_forall_apply_eq_ite
    have hi' : i ∈ (S : Set ι) := Finset.mem_coe.mpr hi; refine ⟨(c i)⁻¹ • ψ ⟨i, hi'⟩, ?_⟩
    change tmulDualEval K V W Z ((c i)⁻¹ • ψ ⟨i, hi'⟩) = v i
    simp only [Z, tmulDualEval_sum, LinearMap.sum_apply, tmulDualEval_smul, LinearMap.smul_apply,
      tmulDualEval_tmul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have hself : ψ ⟨i, hi'⟩ (u i) = 1 := by simpa using hψ ⟨i, hi'⟩ ⟨i, hi'⟩
      rw [hself, mul_one, smul_smul, mul_inv_cancel₀ (hc i hi), one_smul]
    · intro j hj hji; have hj' : j ∈ (S : Set ι) := Finset.mem_coe.mpr hj
      have hne : (⟨i, hi'⟩ : ↥(S : Set ι)) ≠ ⟨j, hj'⟩ := fun h ↦ hji (congrArg Subtype.val h).symm
      have h0 : ψ ⟨i, hi'⟩ (u j) = 0 := by simpa [hne] using hψ ⟨i, hi'⟩ ⟨j, hj'⟩
      simp [h0]
    · intro hnot; exact absurd hi hnot

private lemma perm_comp_linearIndepOn {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {R : ℕ} (u : Fin R → U) (S : Finset (Fin R)) (τ : Equiv.Perm (Fin R))
    (h : LinearIndepOn K u ((S.image τ : Finset (Fin R)) : Set (Fin R))) : LinearIndepOn K
    (fun i ↦ u (τ i)) (S : Set (Fin R)) :=
  h.linearIndependent.comp (fun i : ↥(S : Set (Fin R)) ↦
    ⟨τ i.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem τ i.2)⟩)
    fun _ _ hxy ↦ Subtype.ext (τ.injective (congrArg Subtype.val hxy))

private lemma perm_image_eq_of_span_eq {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {R : ℕ} (S : Finset (Fin R)) (F : Fin R → M) (τ : Equiv.Perm (Fin R))
    (hSF : S.card + 1 ≤ Module.kruskalRank K F) (hliF : LinearIndepOn K F (S : Set (Fin R)))
    (hspanF : Submodule.span K ((fun i ↦ F (τ i)) '' (S : Set (Fin R))) =
      Submodule.span K (F '' (S : Set (Fin R)))) : S.image τ = S := by classical
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_)
    (by rw [Finset.card_image_of_injective S τ.injective])
  rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
  have hmem : F (τ i) ∈ Submodule.span K (F '' (S : Set (Fin R))) :=
    hspanF ▸ Submodule.subset_span ⟨i, hi, rfl⟩
  have hli_ins := Module.linearIndepOn_of_card_le_kruskalRank (K := K) (u := F)
    ((Finset.card_insert_le (τ i) S).trans hSF)
  exact (hliF.mem_span_iff).mp hmem (by simpa [Finset.coe_insert] using hli_ins)

/-- **Support invariance for aligned mode permutations**: if `∑ i, A i ⊗ₜ (B i ⊗ₜ C i) = ∑ i, (c i
: K) • (A i ⊗ₜ (B (τ_B i) ⊗ₜ C (τ_C i)))` with `2 * R + 2 ≤ k_A + k_B + k_C`, then for every dual
functional `x : Module.Dual K U` with `w(x ∘ A) ≤ R - k_A + 1`, both `τ_B` and `τ_C` preserve the
support `S = {i | x (A i) ≠ 0}`: `S.image τ_B = S` and `S.image τ_C = S`. -/
theorem perm_image_support_eq_of_kruskal {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {R : ℕ} {A : Fin R → U}
    {B : Fin R → V} {C : Fin R → W} {τ_B τ_C : Equiv.Perm (Fin R)} {c : Fin R → Kˣ} (hkr : 2 * R +
    2 ≤ Module.kruskalRank K A + Module.kruskalRank K B + Module.kruskalRank K C) (heq : ∑ i : Fin
    R, A i ⊗ₜ[K] (B i ⊗ₜ[K] C i) = ∑ i : Fin R, (c i : K) • (A i ⊗ₜ[K] (B (τ_B i) ⊗ₜ[K] C (τ_C
    i)))) (x : Module.Dual K U) [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0] (hx :
    (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card ≤ R - Module.kruskalRank K A + 1) :
    (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).image τ_B = Finset.univ.filter
    (fun i : Fin R ↦ x (A i) ≠ 0) ∧ (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).image τ_C =
    Finset.univ.filter (fun i : Fin R ↦ x (A i) ≠ 0) := by classical
  let S : Finset (Fin R) := Finset.univ.filter fun i ↦ x (A i) ≠ 0
  have hkA_le : Module.kruskalRank K A ≤ R := by simpa using Module.kruskalRank_le_card (K := K) A
  have hkB_le : Module.kruskalRank K B ≤ R := by simpa using Module.kruskalRank_le_card (K := K) B
  have hkC_le : Module.kruskalRank K C ≤ R := by simpa using Module.kruskalRank_le_card (K := K) C
  have hScard : S.card ≤ R - Module.kruskalRank K A + 1 := hx
  have hS_B : S.card + 1 ≤ Module.kruskalRank K B := by omega
  have hS_C : S.card + 1 ≤ Module.kruskalRank K C := by omega
  have hcard_le : S.card ≤ R := by simpa using Finset.card_le_univ S
  have hsum_filt : ∀ (g : Fin R → V ⊗[K] W),
      ∑ i : Fin R, x (A i) • g i = ∑ i ∈ S, x (A i) • g i := fun g ↦
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      simp [not_not.mp fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)]).symm
  have hcon : ∑ i ∈ S, x (A i) • (B i ⊗ₜ[K] C i) =
      ∑ i ∈ S, ((c i : K) * x (A i)) • (B (τ_B i) ⊗ₜ[K] C (τ_C i)) := by
    have h0 := congrArg (fun T ↦ modeZeroContract3 K U V W T x) heq
    simp only [modeZeroContract3, tmulDualEval_sum, LinearMap.sum_apply, tmulDualEval_smul,
      LinearMap.smul_apply, tmulDualEval_tmul] at h0
    have hrhs : ∑ i : Fin R, (c i : K) • (x (A i) • (B (τ_B i) ⊗ₜ[K] C (τ_C i))) =
        ∑ i ∈ S, ((c i : K) * x (A i)) • (B (τ_B i) ⊗ₜ[K] C (τ_C i)) := by
      simp_rw [smul_smul, mul_comm (c _ : K) _, ← smul_smul]; exact hsum_filt _
    exact (hsum_filt _).symm.trans (h0.trans hrhs)
  have hxc : ∀ i ∈ S, x (A i) ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hxc' : ∀ i ∈ S, (c i : K) * x (A i) ≠ 0 := fun i hi ↦ mul_ne_zero (c i).ne_zero (hxc i hi)
  have hliB : LinearIndepOn K B (S : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by omega)
  have hliB_perm := perm_comp_linearIndepOn B S τ_B
    (Module.linearIndepOn_of_card_le_kruskalRank (K := K) (u := B)
      (Finset.card_image_le.trans (by omega)))
  have hliC : LinearIndepOn K C (S : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by omega)
  have hliC_perm := perm_comp_linearIndepOn C S τ_C
    (Module.linearIndepOn_of_card_le_kruskalRank (K := K) (u := C)
      (Finset.card_image_le.trans (by omega)))
  have hspanC : Submodule.span K ((fun i ↦ C (τ_C i)) '' (S : Set (Fin R))) =
      Submodule.span K (C '' (S : Set (Fin R))) := by
    rw [← range_tmulDualEval_finset_sum S _ _ _ hliB_perm hxc',
      ← range_tmulDualEval_finset_sum S B C _ hliB hxc, hcon]
  have hcon_comm : ∑ i ∈ S, x (A i) • (C i ⊗ₜ[K] B i) =
      ∑ i ∈ S, ((c i : K) * x (A i)) • (C (τ_C i) ⊗ₜ[K] B (τ_B i)) := by
    simpa only [map_sum, map_smul,
      TensorProduct.comm_tmul] using congrArg (TensorProduct.comm K V W) hcon
  have hspanB : Submodule.span K ((fun i ↦ B (τ_B i)) '' (S : Set (Fin R))) =
      Submodule.span K (B '' (S : Set (Fin R))) := by
    rw [← range_tmulDualEval_finset_sum S _ _ _ hliC_perm hxc',
      ← range_tmulDualEval_finset_sum S C B _ hliC hxc, hcon_comm]
  exact ⟨by convert perm_image_eq_of_span_eq S B τ_B hS_B hliB hspanB,
    by convert perm_image_eq_of_span_eq S C τ_C hS_C hliC hspanC⟩

/-- **Permutation alignment by backward induction inside `span(A)`**: if `2 ≤ kruskalRank K A` and
`τ : Equiv.Perm (Fin R)` fixes `supp(x ∘ A)` for every `x : Module.Dual K U` with `w(x ∘ A) ≤ R -
finrank K (span(A)) + 1`, then `τ = Equiv.refl _`. -/
theorem perm_eq_refl_of_support_invariant {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {R : ℕ} {A : Fin R → U} (h2A : 2 ≤ Module.kruskalRank K A) (τ : Equiv.Perm (Fin R)) (hinv : ∀
    x : Module.Dual K U, ∀ [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0], (Finset.univ.filter fun i
    : Fin R ↦ x (A i) ≠ 0).card ≤ R - Module.finrank K (Submodule.span K (Set.range A)) + 1 →
    (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).image τ = Finset.univ.filter (fun i : Fin R ↦
    x (A i) ≠ 0)) : τ = Equiv.refl _ := by classical
  have hR2 : 2 ≤ R := by
    have hle : Module.kruskalRank K A ≤ R := by simpa using Module.kruskalRank_le_card (K := K) A
    omega
  let A_span := Submodule.span K (Set.range A); let dA := Module.finrank K A_span
  have hdA : Module.finrank K (Submodule.span K (Set.range A)) = dA := rfl
  have : FiniteDimensional K A_span := FiniteDimensional.span_of_finite K (Set.finite_range A)
  let IsSpan (E : Submodule K U) : Prop := ∃ S : Finset (Fin R), E = Submodule.span K (A '' ↑S)
  have hSpan_le : ∀ {E : Submodule K U}, IsSpan E → E ≤ A_span := by
    rintro E ⟨S, rfl⟩; exact Submodule.span_mono (Set.image_subset_range A _)
  have hmem_iff : ∀ (k : ℕ) (E : Submodule K U), IsSpan E →
      dA - Module.finrank K E = k → ∀ i : Fin R, A i ∈ E ↔ A (τ i) ∈ E := by
    intro k; induction k with
    | zero =>
      intro E hE hk i; have hEA := hSpan_le hE; have heqE : E = A_span :=
        Submodule.eq_of_le_of_finrank_eq hEA (by have := Submodule.finrank_mono hEA; omega)
      have ha1 : A i ∈ A_span := Submodule.subset_span ⟨i, rfl⟩
      have ha2 : A (τ i) ∈ A_span := Submodule.subset_span ⟨τ i, rfl⟩; simp only [heqE, ha1, ha2]
    | succ k ih =>
      intro E hE hk; have hEA := hSpan_le hE; have : FiniteDimensional K E :=
        FiniteDimensional.of_injective (Submodule.inclusion hEA) (Submodule.inclusion_injective hEA)
      have hdimE_lt : Module.finrank K E < dA := by have := Submodule.finrank_mono hEA; omega
      by_cases hk0 : k = 0
      · subst hk0; obtain ⟨x, hxE⟩ := exists_dual_ker_inf_eq_of_lt_finrank hEA (by omega)
        rcases hE with ⟨S, hES⟩
        have hdim_le_in :
            Module.finrank K E ≤ (Finset.univ.filter fun i : Fin R ↦ A i ∈ E).card := by
          subst hES; exact finrank_span_sub_le_card_filter_mem A S
        have hpart := Finset.card_filter_add_card_filter_not (fun i : Fin R ↦ A i ∈ E)
          (s := Finset.univ)
        simp only [Finset.card_univ, Fintype.card_fin] at hpart
        have hsupp_eq : (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0) =
            Finset.univ.filter fun i : Fin R ↦ A i ∉ E :=
          Finset.filter_congr fun i _ ↦ by
            have hai : A i ∈ A_span := Submodule.subset_span ⟨i, rfl⟩; simp [hxE, hai]
        have himg := hinv x (by rw [hsupp_eq, hdA]; omega); intro i
        have hmem_supp : i ∈ Finset.univ.filter (fun i : Fin R ↦ x (A i) ≠ 0) ↔
            τ i ∈ Finset.univ.filter (fun i : Fin R ↦ x (A i) ≠ 0) :=
          ⟨fun hi ↦ himg ▸ Finset.mem_image_of_mem τ hi, fun hti ↦ by
            rcases Finset.mem_image.mp (himg ▸ hti) with ⟨j, hj, hj_eq⟩
            rwa [← τ.injective hj_eq]⟩
        exact not_iff_not.mp (by simpa [hsupp_eq] using hmem_supp)
      · obtain ⟨j₁, j₂, hj₁, hj₂, _, hinf_eq⟩ :=
          exists_two_step_spans A E hEA (by rw [hdA]; omega)
        let F₁ := E ⊔ Submodule.span K {A j₁}; let F₂ := E ⊔ Submodule.span K {A j₂}
        rcases hE with ⟨S, hES⟩
        have hsup_span : ∀ j, IsSpan (E ⊔ Submodule.span K {A j}) := fun j ↦ ⟨insert j S, by
          rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hES, sup_comm]⟩
        have ih₁ := ih F₁ (hsup_span j₁) (by rw [finrank_sup_span_singleton_of_notMem hj₁]; omega)
        have ih₂ := ih F₂ (hsup_span j₂) (by rw [finrank_sup_span_singleton_of_notMem hj₂]; omega)
        intro i; have hiff : ∀ u : U, u ∈ E ↔ u ∈ F₁ ∧ u ∈ F₂ :=
          fun u ↦ by rw [← Submodule.mem_inf, hinf_eq]
        rw [hiff (A i), hiff (A (τ i)), ih₁ i, ih₂ i]
  apply Equiv.ext; intro i
  have hmem := (hmem_iff (dA - Module.finrank K (Submodule.span K {A i}))
    (Submodule.span K {A i}) ⟨{i}, by simp⟩ rfl i).mp (Submodule.mem_span_singleton_self (A i))
  have h2 := (Module.two_le_kruskalRank_iff (by simpa using hR2)).mp h2A
  by_contra hne; exact h2.2 (τ i) i hne hmem

private lemma mode_perm_of_kruskal {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {R' : ℕ} {A : Fin R' → U}
    {B : Fin R' → V} {C : Fin R' → W} {A' : Fin R' → U} {B' : Fin R' → V} {C' : Fin R' → W}
    (hAnz : ∀ i, A i ≠ 0) (hA'nz : ∀ j, A' j ≠ 0) (hkr : 2 * R' + 2 ≤ Module.kruskalRank K A +
    Module.kruskalRank K B + Module.kruskalRank K C) (heq : ∑ i : Fin R', A i ⊗ₜ[K] (B i ⊗ₜ[K] C
    i) = ∑ j : Fin R', A' j ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)) : ∃ (σ : Fin R' ≃ Fin R') (α : Fin R' → Kˣ),
    ∀ j : Fin R', A' j = (α j : K) • A (σ j) := by
  have hsupp : ∀ x : Module.Dual K U, ∀ [DecidablePred fun i : Fin R' ↦ x (A i) ≠ 0]
      [DecidablePred fun j : Fin R' ↦ x (A' j) ≠ 0],
      (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card ≤ R' - Module.kruskalRank K A + 1 →
      (Finset.univ.filter fun i : Fin R' ↦ x (A i) ≠ 0).card ≤
        (Finset.univ.filter fun j : Fin R' ↦ x (A' j) ≠ 0).card :=
    fun x ↦ support_card_le_of_kruskal heq hkr x
  have hAA' := span_le_span_of_support_le (R' - Module.kruskalRank K A + 1) (Nat.zero_le _) hsupp
  have hkA_le_dA' :
      Module.kruskalRank K A ≤ Module.finrank K (Submodule.span K (Set.range A')) := by
    have : FiniteDimensional K (Submodule.span K (Set.range A')) :=
      FiniteDimensional.span_of_finite K (Set.finite_range A')
    exact (Module.kruskalRank_le_finrank_span A).trans (Submodule.finrank_mono hAA')
  exact (kruskal_permutation_lemma le_rfl hAnz hA'nz hAA' fun x _ _ hx ↦
    hsupp x (hx.trans (by omega))).2

/-- **Kruskal's 3-way uniqueness theorem (1977)** over arbitrary fields `K`: if `∑ i : Fin R, A i
⊗ₜ[K] (B i ⊗ₜ[K] C i) = ∑ j : Fin R', A' j ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)` with `R' ≤ R` and `2 * R + 2 ≤
kruskalRank K A + kruskalRank K B + kruskalRank K C`, then `R' = R` and there exist a permutation
`σ : Fin R' ≃ Fin R` and nonzero units `α β γ : Fin R' → Kˣ` with `α j * β j * γ j = 1`, `A' j =
(α j : K) • A (σ j)`, `B' j = (β j : K) • B (σ j)`, and `C' j = (γ j : K) • C (σ j)` for every `j
: Fin R'`. -/
theorem kruskalRank_svec_uniqueness {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {R R' : ℕ} (hR' : R' ≤ R)
    (A : Fin R → U) (B : Fin R → V) (C : Fin R → W) (A' : Fin R' → U) (B' : Fin R' → V)
    (C' : Fin R' → W) (hkr : 2 * R + 2 ≤ Module.kruskalRank K A + Module.kruskalRank K B +
    Module.kruskalRank K C) (heq : ∑ i : Fin R, A i ⊗ₜ[K] (B i ⊗ₜ[K] C i) = ∑ j : Fin R', A' j
    ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)) : R' = R ∧ ∃ (σ : Fin R' ≃ Fin R) (α β γ : Fin R' → Kˣ),
    (∀ j, α j * β j * γ j = 1) ∧ (∀ j, A' j = (α j : K) • A (σ j)) ∧
    (∀ j, B' j = (β j : K) • B (σ j)) ∧ (∀ j, C' j = (γ j : K) • C (σ j)) := by classical
  obtain ⟨hR2, h2A, h2B, h2C, hAnz, hBnz, hCnz⟩ := two_le_kruskal_modes hkr
  let S_nz := Finset.univ.filter fun j : Fin R' ↦ A' j ≠ 0 ∧ B' j ≠ 0 ∧ C' j ≠ 0
  let r := S_nz.card
  let e_nz : Fin r ≃ S_nz := (Fintype.equivFinOfCardEq (Fintype.card_coe S_nz)).symm
  let A'' := fun t : Fin r ↦ A' (e_nz t).1; let B'' := fun t : Fin r ↦ B' (e_nz t).1
  let C'' := fun t : Fin r ↦ C' (e_nz t).1
  have hr_le_R' : r ≤ R' := by simpa [r] using Finset.card_le_univ S_nz
  have hr_le_R : r ≤ R := hr_le_R'.trans hR'
  have hA''_nz : ∀ t, A'' t ≠ 0 := fun t ↦ (Finset.mem_filter.mp (e_nz t).2).2.1
  have heq'' : ∑ i : Fin R, A i ⊗ₜ[K] (B i ⊗ₜ[K] C i) =
      ∑ t : Fin r, A'' t ⊗ₜ[K] (B'' t ⊗ₜ[K] C'' t) := by
    rw [heq, ← Finset.sum_subset (Finset.subset_univ S_nz) fun j _ hj ↦ ?_,
      ← Finset.sum_coe_sort S_nz (fun j ↦ A' j ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)), ← e_nz.sum_comp]
    by_cases h1 : A' j = 0
    · simp [h1]
    · by_cases h2 : B' j = 0
      · simp [h2]
      · simp [not_not.mp fun h3 ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1, h2, h3⟩)]
  have hsupp_A : ∀ x : Module.Dual K U, ∀ [DecidablePred fun i : Fin R ↦ x (A i) ≠ 0]
      [DecidablePred fun t : Fin r ↦ x (A'' t) ≠ 0],
      (Finset.univ.filter fun t : Fin r ↦ x (A'' t) ≠ 0).card ≤ R - Module.kruskalRank K A + 1 →
      (Finset.univ.filter fun i : Fin R ↦ x (A i) ≠ 0).card ≤
        (Finset.univ.filter fun t : Fin r ↦ x (A'' t) ≠ 0).card :=
    fun x ↦ support_card_le_of_kruskal heq'' hkr x
  have hAA'' := span_le_span_of_support_le (R - Module.kruskalRank K A + 1) (Nat.zero_le _) hsupp_A
  have hkA_le_dA'' :
      Module.kruskalRank K A ≤ Module.finrank K (Submodule.span K (Set.range A'')) := by
    have : FiniteDimensional K (Submodule.span K (Set.range A'')) :=
      FiniteDimensional.span_of_finite K (Set.finite_range A'')
    exact (Module.kruskalRank_le_finrank_span A).trans (Submodule.finrank_mono hAA'')
  have hr_eq : r = R := (kruskal_permutation_lemma hr_le_R hAnz hA''_nz hAA'' fun x _ _ hx ↦
    hsupp_A x (hx.trans (by omega))).1
  have hR'_eq : R' = R := by omega
  subst hR'_eq
  have hS_univ : S_nz = Finset.univ := Finset.eq_univ_of_card S_nz (by simpa [r] using hr_eq)
  have hS_nz : ∀ j : Fin R', A' j ≠ 0 ∧ B' j ≠ 0 ∧ C' j ≠ 0 := fun j ↦
    (Finset.mem_filter.mp (show j ∈ S_nz from hS_univ ▸ Finset.mem_univ j)).2
  obtain ⟨σ_A, α, hα⟩ := mode_perm_of_kruskal hAnz (fun j ↦ (hS_nz j).1) hkr heq
  let swap01 := (TensorProduct.assoc K U V W).symm ≪≫ₗ
    (TensorProduct.comm K U V).rTensor W ≪≫ₗ TensorProduct.assoc K V U W
  have heqB : ∑ i : Fin R', B i ⊗ₜ[K] (A i ⊗ₜ[K] C i) =
    ∑ j : Fin R', B' j ⊗ₜ[K] (A' j ⊗ₜ[K] C' j) := by
    simpa only [map_sum, swap01, LinearEquiv.trans_apply, TensorProduct.assoc_symm_tmul,
      LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul] using
      congrArg swap01 heq
  obtain ⟨σ_B, β, hβ⟩ := mode_perm_of_kruskal hBnz (fun j ↦ (hS_nz j).2.1) (by omega) heqB
  let swap02 := (TensorProduct.comm K V W).lTensor U ≪≫ₗ ((TensorProduct.assoc K U W V).symm ≪≫ₗ
    (TensorProduct.comm K U W).rTensor V ≪≫ₗ TensorProduct.assoc K W U V) ≪≫ₗ
    (TensorProduct.comm K U V).lTensor W
  have heqC : ∑ i : Fin R', C i ⊗ₜ[K] (B i ⊗ₜ[K] A i) =
    ∑ j : Fin R', C' j ⊗ₜ[K] (B' j ⊗ₜ[K] A' j) := by
    simpa only [map_sum, swap02, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
      TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearEquiv.rTensor_tmul,
      TensorProduct.assoc_tmul] using congrArg swap02 heq
  obtain ⟨σ_C, γ, hγ⟩ := mode_perm_of_kruskal hCnz (fun j ↦ (hS_nz j).2.2) (by omega) heqC
  let τ_B := σ_A.symm.trans σ_B; let τ_C := σ_A.symm.trans σ_C
  let c : Fin R' → Kˣ := fun i ↦ α (σ_A.symm i) * β (σ_A.symm i) * γ (σ_A.symm i)
  have smul3 : ∀ (a b d : K) (u : U) (v : V) (w : W),
      (a • u) ⊗ₜ[K] ((b • v) ⊗ₜ[K] (d • w)) = (a * b * d) • (u ⊗ₜ[K] (v ⊗ₜ[K] w)) :=
    fun a b d u v w ↦ by
      have h1 : (b • v) ⊗ₜ[K] (d • w) = (b * d) • (v ⊗ₜ[K] w) :=
        ((TensorProduct.smul_tmul' (R := K) b v (d • w)).trans
          (congrArg (b • ·) (TensorProduct.tmul_smul (R := K) d v w))).trans (smul_smul b d _)
      calc (a • u) ⊗ₜ[K] ((b • v) ⊗ₜ[K] (d • w))
          = (a • u) ⊗ₜ[K] ((b * d) • (v ⊗ₜ[K] w)) := by rw [h1]
        _ = a • (u ⊗ₜ[K] ((b * d) • (v ⊗ₜ[K] w))) := TensorProduct.smul_tmul' a u _
        _ = a • ((b * d) • (u ⊗ₜ[K] (v ⊗ₜ[K] w))) := by rw [TensorProduct.tmul_smul]
        _ = (a * b * d) • (u ⊗ₜ[K] (v ⊗ₜ[K] w)) := by rw [smul_smul, mul_assoc]
  have heq_aligned : ∑ i : Fin R', A i ⊗ₜ[K] (B i ⊗ₜ[K] C i) =
      ∑ i : Fin R', (c i : K) • (A i ⊗ₜ[K] (B (τ_B i) ⊗ₜ[K] C (τ_C i))) := by
    rw [heq, ← σ_A.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hα (σ_A.symm i), hβ (σ_A.symm i), hγ (σ_A.symm i), σ_A.apply_symm_apply, smul3]; rfl
  have hkA_le_dA := Module.kruskalRank_le_finrank_span (K := K) A
  have hinv_BC : ∀ x : Module.Dual K U, ∀ [DecidablePred fun i : Fin R' ↦ x (A i) ≠ 0],
      (Finset.univ.filter fun i : Fin R' ↦ x (A i) ≠ 0).card ≤
        R' - Module.finrank K (Submodule.span K (Set.range A)) + 1 →
      (Finset.univ.filter fun i : Fin R' ↦ x (A i) ≠ 0).image τ_B =
          Finset.univ.filter (fun i : Fin R' ↦ x (A i) ≠ 0) ∧
        (Finset.univ.filter fun i : Fin R' ↦ x (A i) ≠ 0).image τ_C =
          Finset.univ.filter (fun i : Fin R' ↦ x (A i) ≠ 0) :=
    fun x _ hx ↦ perm_image_support_eq_of_kruskal hkr heq_aligned x (hx.trans (by omega))
  have hτ_B := perm_eq_refl_of_support_invariant h2A τ_B fun x _ hx ↦ (hinv_BC x hx).1
  have hτ_C := perm_eq_refl_of_support_invariant h2A τ_C fun x _ hx ↦ (hinv_BC x hx).2
  have hσ_B : σ_B = σ_A := Equiv.ext fun j ↦ by
    simpa [τ_B] using congrArg σ_A (congrFun (congrArg DFunLike.coe hτ_B) (σ_A j))
  have hσ_C : σ_C = σ_A := Equiv.ext fun j ↦ by
    simpa [τ_C] using congrArg σ_A (congrFun (congrArg DFunLike.coe hτ_C) (σ_A j))
  have hβ' : ∀ j : Fin R', B' j = (β j : K) • B (σ_A j) := fun j ↦ by simpa [hσ_B] using hβ j
  have hγ' : ∀ j : Fin R', C' j = (γ j : K) • C (σ_A j) := fun j ↦ by simpa [hσ_C] using hγ j
  have hc_one : ∀ j : Fin R', α j * β j * γ j = 1 := fun j ↦ by
    have heq_sub : ∑ i : Fin R', (1 - (c i : K)) • (A i ⊗ₜ[K] (B i ⊗ₜ[K] C i)) = 0 := by
      simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib, sub_eq_zero]
      simpa [hτ_B, hτ_C] using heq_aligned
    let i₀ := σ_A j; obtain ⟨x, hx⟩ := Module.Projective.exists_dual_eq_one K (hAnz i₀)
    have hcon := congrArg (fun T ↦ modeZeroContract3 K U V W T x) heq_sub
    simp only [modeZeroContract3, tmulDualEval_zero, LinearMap.zero_apply, tmulDualEval_sum,
      LinearMap.sum_apply, tmulDualEval_smul, LinearMap.smul_apply, tmulDualEval_tmul,
        smul_smul] at hcon
    have hkA_le : Module.kruskalRank K A ≤ R' := by
      simpa using Module.kruskalRank_le_card (K := K) A
    have hkB_le : Module.kruskalRank K B ≤ R' := by
      simpa using Module.kruskalRank_le_card (K := K) B
    have hkC_le : Module.kruskalRank K C ≤ R' := by
      simpa using Module.kruskalRank_le_card (K := K) C
    have hliBC := linearIndependent_tmul_of_kruskalRank (K := K) B C (by omega)
    have hcoeff := (Fintype.linearIndependent_iff.mp hliBC)
      (fun i ↦ x (A i) * (1 - (c i : K))) (by simpa [mul_comm] using hcon) i₀
    rw [hx, one_mul, sub_eq_zero] at hcoeff
    ext; have hc_eq : (c i₀ : K) = (α j : K) * (β j : K) * (γ j : K) := by simp [c, i₀]
    simpa [hc_eq] using hcoeff.symm
  exact ⟨rfl, σ_A, α, β, γ, hc_one, hα, hβ', hγ'⟩

/-- **Rank-one (`R = 1`) 3-way tensor decomposition uniqueness** over any field `K`. -/
theorem rankOne_svec_uniqueness {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {R' : ℕ} (hR' : R' ≤ 1)
    (A : Fin 1 → U) (B : Fin 1 → V) (C : Fin 1 → W) (A' : Fin R' → U) (B' : Fin R' → V)
    (C' : Fin R' → W) (hAnz : A 0 ≠ 0) (hBnz : B 0 ≠ 0) (hCnz : C 0 ≠ 0) (heq : ∑ i : Fin 1, A i
    ⊗ₜ[K] (B i ⊗ₜ[K] C i) = ∑ j : Fin R', A' j ⊗ₜ[K] (B' j ⊗ₜ[K] C' j)) : R' = 1 ∧ ∃
    (σ : Fin R' ≃ Fin 1) (α β γ : Fin R' → Kˣ), (∀ j, α j * β j * γ j = 1) ∧
    (∀ j, A' j = (α j : K) • A (σ j)) ∧ (∀ j, B' j = (β j : K) • B (σ j)) ∧
    (∀ j, C' j = (γ j : K) • C (σ j)) := by
  obtain ⟨φA, hφA⟩ := Module.Projective.exists_dual_eq_one K hAnz
  obtain ⟨φB, hφB⟩ := Module.Projective.exists_dual_eq_one K hBnz
  obtain ⟨φC, hφC⟩ := Module.Projective.exists_dual_eq_one K hCnz
  let φBC : (V ⊗[K] W) →ₗ[K] K := TensorProduct.lift
    { toFun := fun v ↦ φB v • φC, map_add' := fun _ _ ↦ by ext; simp [add_smul],
      map_smul' := fun _ _ ↦ by ext; simp [smul_eq_mul, mul_assoc] }
  let scalarEval : (U ⊗[K] (V ⊗[K] W)) →ₗ[K] K := TensorProduct.lift
    { toFun := fun u ↦ φA u • φBC, map_add' := fun _ _ ↦ by ext; simp [add_smul],
      map_smul' := fun _ _ ↦ by ext; simp [smul_eq_mul, mul_assoc] }
  have hscalar_tmul : ∀ u v w, scalarEval (u ⊗ₜ[K] (v ⊗ₜ[K] w)) = φA u * φB v * φC w :=
    fun u v w ↦ by simp [scalarEval, φBC, mul_assoc]
  have heval1 := congrArg scalarEval heq
  simp only [Fin.sum_univ_one, map_sum, hscalar_tmul, hφA, hφB, hφC, mul_one] at heval1
  have hR'ne0 : R' ≠ 0 := by intro h0; subst h0; simp at heval1
  obtain rfl : R' = 1 := by omega
  simp only [Fin.sum_univ_one] at heval1 heq
  have ha0 : φA (A' 0) ≠ 0 := fun h ↦ by simp [h] at heval1
  have hb0 : φB (B' 0) ≠ 0 := fun h ↦ by simp [h] at heval1
  have hc0 : φC (C' 0) ≠ 0 := fun h ↦ by simp [h] at heval1
  let evalA : (U ⊗[K] (V ⊗[K] W)) →ₗ[K] U := TensorProduct.lift
    { toFun := fun u ↦ φBC.smulRight u, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun c u ↦ by ext z; dsimp; exact smul_comm _ c u }
  let evalB : (U ⊗[K] (V ⊗[K] W)) →ₗ[K] V := TensorProduct.lift
    { toFun := fun u ↦ φA u • TensorProduct.lift
        { toFun := fun v ↦ φC.smulRight v, map_add' := fun _ _ ↦ by ext; simp,
          map_smul' := fun c v ↦ by ext w; dsimp; exact smul_comm _ c v },
      map_add' := fun _ _ ↦ by ext; simp [add_smul], map_smul' :=
        fun _ _ ↦ by ext; simp [smul_smul] }
  let evalC : (U ⊗[K] (V ⊗[K] W)) →ₗ[K] W := TensorProduct.lift
    { toFun := fun u ↦ φA u • TensorProduct.lift
        { toFun := fun v ↦ φB v • LinearMap.id, map_add' := fun _ _ ↦ by ext; simp [add_smul],
          map_smul' := fun _ _ ↦ by ext; simp [smul_smul] },
      map_add' := fun _ _ ↦ by ext; simp [add_smul], map_smul' :=
        fun _ _ ↦ by ext; simp [smul_smul] }
  have hA_eq := congrArg evalA heq; have hB_eq := congrArg evalB heq; have hC_eq :=
    congrArg evalC heq
  simp only [evalA, evalB, evalC, φBC, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, hφA, hφB,
    hφC, one_smul, smul_smul] at hA_eq hB_eq hC_eq
  let α₀ := Units.mk0 (φA (A' 0)) ha0; let β₀ := Units.mk0 (φB (B' 0)) hb0
  let γ₀ := Units.mk0 (φC (C' 0)) hc0; have hA0 : A' 0 = (α₀ : K) • A 0 := by
    have hmul := congrArg ((φA (A' 0)) • ·) hA_eq
    rw [smul_smul, ← mul_assoc, ← heval1, one_smul] at hmul; exact hmul.symm
  have hB0 : B' 0 = (β₀ : K) • B 0 := by
    have hmul := congrArg ((φB (B' 0)) • ·) hB_eq
    rw [smul_smul, show φB (B' 0) * (φA (A' 0) * φC (C' 0)) = φA (A' 0) * φB (B' 0) * φC (C' 0)
      from by ring, ← heval1, one_smul] at hmul; exact hmul.symm
  have hC0 : C' 0 = (γ₀ : K) • C 0 := by
    have hmul := congrArg ((φC (C' 0)) • ·) hC_eq
    rw [smul_smul, show φC (C' 0) * (φA (A' 0) * φB (B' 0)) = φA (A' 0) * φB (B' 0) * φC (C' 0)
      from by ring, ← heval1, one_smul] at hmul; exact hmul.symm
  refine ⟨rfl, Equiv.refl _, fun _ ↦ α₀, fun _ ↦ β₀, fun _ ↦ γ₀, fun _ ↦ Units.ext heval1.symm,
    fun j ↦ by fin_cases j; exact hA0, fun j ↦ by fin_cases j; exact hB0,
    fun j ↦ by fin_cases j; exact hC0⟩

/-- Dependent 3-mode column family `(k : Fin 3) → Fin (![n₀, n₁, n₂] k) → K` extracted from the
`i`-th columns of three factor matrices `A, B, C`. -/
@[expose] def modeTriple {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K)
    (i : R) : (k : Fin 3) → Fin (![n₀, n₁, n₂] k) → K
  | 0 => A.col i
  | 1 => B.col i
  | 2 => C.col i

/-- Definitional expansion of `modeTriple`. -/
theorem modeTriple_def {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (i : R) :
    modeTriple A B C i = fun k : Fin 3 ↦ match k with
      | 0 => A.col i | 1 => B.col i | 2 => C.col i := rfl

@[simp, grind =] theorem modeTriple_zero {n₀ n₁ n₂ : ℕ} {R K : Type*} (A : Matrix (Fin n₀) R K)
    (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (i : R) : modeTriple A B C i 0 = A.col i
    := rfl

@[simp, grind =] theorem modeTriple_one {n₀ n₁ n₂ : ℕ} {R K : Type*} (A : Matrix (Fin n₀) R K)
    (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (i : R) : modeTriple A B C i 1 = B.col i
    := rfl

@[simp, grind =] theorem modeTriple_two {n₀ n₁ n₂ : ℕ} {R K : Type*} (A : Matrix (Fin n₀) R K)
    (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (i : R) : modeTriple A B C i 2 = C.col i
    := rfl

private lemma outerProd_modeTriple_apply {n₀ n₁ n₂ : ℕ} {R K : Type*} [CommSemiring K]
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (i : R)
    (p : (k : Fin 3) → Fin (![n₀, n₁, n₂] k)) : Matrix.outerProd (modeTriple A B C i) p = A (p 0)
    i * B (p 1) i * C (p 2) i := by
  simp only [Matrix.outerProd_apply, Fin.prod_univ_three, modeTriple_zero, modeTriple_one,
    modeTriple_two, mul_assoc]; rfl

private noncomputable def piFin3EquivNested (K : Type*) [CommSemiring K] (V : Fin 3 → Type*)
    [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)] : (⨂[K] j : Fin 3, V j) ≃ₗ[K] V 0 ⊗[K]
    (V 1 ⊗[K] V 2) :=
  (PiTensorProduct.finConsEquiv K V).symm ≪≫ₗ
    LinearEquiv.lTensor (V 0) (PiTensorProduct.finTwoEquiv K (fun i : Fin 2 ↦ V i.succ))

private lemma piFin3EquivNested_tprod {K : Type*} [CommSemiring K] {V : Fin 3 → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)] (v : ∀ j : Fin 3, V j) : piFin3EquivNested K
    V (⨂ₜ[K] j, v j) = v 0 ⊗ₜ[K] (v 1 ⊗ₜ[K] v 2) := by
  rw [piFin3EquivNested, LinearEquiv.trans_apply, PiTensorProduct.finConsEquiv_symm_tprod,
    LinearEquiv.lTensor_tmul, PiTensorProduct.finTwoEquiv_tprod]
  rfl

private lemma nested_tmul_eq_of_outerProd_eq {n₀ n₁ n₂ R R' : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K) (A' : Matrix (Fin n₀) (Fin R') K)
    (B' : Matrix (Fin n₁) (Fin R') K) (C' : Matrix (Fin n₂) (Fin R') K) (heq : ∑ i : Fin R,
    Matrix.outerProd (modeTriple A B C i) = ∑ j : Fin R', Matrix.outerProd (modeTriple A' B' C'
    j)) : ∑ i : Fin R, A.col i ⊗ₜ[K] (B.col i ⊗ₜ[K] C.col i) = ∑ j : Fin R', A'.col j ⊗ₜ[K]
    (B'.col j ⊗ₜ[K] C'.col j) := by
  let V : Fin 3 → Type _ := fun k ↦ Fin (![n₀, n₁, n₂] k) → K
  have hpi : ∑ i : Fin R, (⨂ₜ[K] k : Fin 3, modeTriple A B C i k) =
      ∑ j : Fin R', (⨂ₜ[K] k : Fin 3, modeTriple A' B' C' j k) := by
    apply (PiTensorProduct.piFunEquiv (R := K) (fun k : Fin 3 ↦ Fin (![n₀, n₁, n₂] k))).injective
    simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
      ← outerProd_eq_coordSegreMap]
    exact heq
  have hc := congrArg (piFin3EquivNested K V) hpi
  simp only [map_sum, piFin3EquivNested_tprod, modeTriple_zero, modeTriple_one, modeTriple_two]
    at hc
  exact hc

/-- **Kruskal's 3-way uniqueness theorem for coordinate tensors**: given factor matrices `A, B, C`
with `R` columns, `A', B', C'` with `R' ≤ R` columns, and `2 * R + 2 ≤ colKruskalRank A +
colKruskalRank B + colKruskalRank C` such that the coordinate CP sums agree, we obtain `R' = R`,
`cpRank T = R`, and a unique column permutation `σ : Fin R' ≃ Fin R` and unit scalings `α, β, γ :
Fin R' → Kˣ` with `α j * β j * γ j = 1`. -/
theorem kruskalRank_svec_uniqueness_coord {n₀ n₁ n₂ R R' : ℕ} {K : Type*} [Field K] (hR' : R' ≤ R)
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K) (A' : Matrix (Fin n₀) (Fin R') K)
    (B' : Matrix (Fin n₁) (Fin R') K) (C' : Matrix (Fin n₂) (Fin R') K)
    (hkr : 2 * R + 2 ≤ colKruskalRank A + colKruskalRank B + colKruskalRank C) (heq : ∑ i : Fin R,
    Matrix.outerProd (modeTriple A B C i) = ∑ j : Fin R', Matrix.outerProd (modeTriple A' B' C'
    j)) : R' = R ∧ cpRank (∑ i : Fin R, Matrix.outerProd (modeTriple A B C i)) = R ∧ ∃
    (σ : Fin R' ≃ Fin R) (α β γ : Fin R' → Kˣ), (∀ j, α j * β j * γ j = 1) ∧
    (∀ j, A'.col j = (α j : K) • A.col (σ j)) ∧ (∀ j, B'.col j = (β j : K) • B.col (σ j)) ∧
    (∀ j, C'.col j = (γ j : K) • C.col (σ j)) := by
  obtain ⟨hReq, σ, α, β, γ, hprod, hA, hB, hC⟩ := kruskalRank_svec_uniqueness hR'
    A.col B.col C.col A'.col B'.col C'.col hkr (nested_tmul_eq_of_outerProd_eq A B C A' B' C' heq)
  have hcp : cpRank (∑ i : Fin R, Matrix.outerProd (modeTriple A B C i)) = R := by
    refine le_antisymm (Matrix.cpRank_le_of_isCPDecomp ⟨fun _ ↦ 1, modeTriple A B C, by simp⟩) ?_
    rw [cpRank_def, Matrix.le_cpRank_iff]; intro m hm
    rcases (Matrix.isCPDecomp_iff_unweighted (by decide)).mp hm with ⟨u, hu⟩
    by_cases hmR : m ≤ R
    · let A'' := Matrix.of fun row (j : Fin m) ↦ u j 0 row
      let B'' := Matrix.of fun row (j : Fin m) ↦ u j 1 row
      let C'' := Matrix.of fun row (j : Fin m) ↦ u j 2 row
      have hu_eq : ∑ i : Fin R, Matrix.outerProd (modeTriple A B C i) =
          ∑ j : Fin m, Matrix.outerProd (modeTriple A'' B'' C'' j) :=
        hu.trans (Finset.sum_congr rfl fun j _ ↦ congrArg Matrix.outerProd
          (funext fun k ↦ by fin_cases k <;> ext row <;> rfl))
      obtain ⟨hm_eq, _⟩ := kruskalRank_svec_uniqueness hmR A.col B.col C.col
        A''.col B''.col C''.col hkr (nested_tmul_eq_of_outerProd_eq A B C A'' B'' C'' hu_eq)
      omega
    · omega
  exact ⟨hReq, hcp, σ, α, β, γ, hprod, hA, hB, hC⟩

/-- Entrywise variant of `kruskalRank_svec_uniqueness_coord`. -/
theorem kruskalRank_svec_uniqueness_coord_entries {n₀ n₁ n₂ R R' : ℕ} {K : Type*} [Field K]
    (hR' : R' ≤ R) (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K) (A' : Matrix (Fin n₀) (Fin R') K)
    (B' : Matrix (Fin n₁) (Fin R') K) (C' : Matrix (Fin n₂) (Fin R') K)
    (hkr : 2 * R + 2 ≤ colKruskalRank A + colKruskalRank B + colKruskalRank C) (heq : ∀ i₀ i₁ i₂,
    ∑ i : Fin R, A i₀ i * B i₁ i * C i₂ i = ∑ j : Fin R', A' i₀ j * B' i₁ j * C' i₂ j) : R' = R ∧
    ∃ (σ : Fin R' ≃ Fin R) (α β γ : Fin R' → Kˣ), (∀ j, α j * β j * γ j = 1) ∧
    (∀ j, A'.col j = (α j : K) • A.col (σ j)) ∧ (∀ j, B'.col j = (β j : K) • B.col (σ j)) ∧
    (∀ j, C'.col j = (γ j : K) • C.col (σ j)) := by
  have heq' : ∑ i : Fin R, Matrix.outerProd (modeTriple A B C i) =
      ∑ j : Fin R', Matrix.outerProd (modeTriple A' B' C' j) := by
    ext p; simp only [Finset.sum_apply, outerProd_modeTriple_apply]; exact heq (p 0) (p 1) (p 2)
  have hres := kruskalRank_svec_uniqueness_coord hR' A B C A' B' C' hkr heq'
  exact ⟨hres.1, hres.2.2⟩

private lemma isUniqueTensorRankDecomp_of_nested {K : Type*} [Field K] {V : Fin 3 → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] {R : ℕ} {x : Fin R → ∀ j : Fin 3, V j}
    (hx_nz : ∀ i : Fin R, x i ∈ PiTensorProduct.NonzeroFactors V) (huniq_nested : ∀ (r : ℕ), r ≤ R
    → ∀ y : Fin r → ∀ j : Fin 3, V j, ∑ i : Fin R, x i 0 ⊗ₜ[K] (x i 1 ⊗ₜ[K] x i 2) = ∑ b : Fin r,
    y b 0 ⊗ₜ[K] (y b 1 ⊗ₜ[K] y b 2) → ∃ (σ : Fin r ≃ Fin R) (α β γ : Fin r → Kˣ), (∀ b, α b * β b
    * γ b = 1) ∧ (∀ b, y b 0 = (α b : K) • x (σ b) 0) ∧ (∀ b, y b 1 = (β b : K) • x (σ b) 1) ∧ (∀
    b, y b 2 = (γ b : K) • x (σ b) 2)) : PiTensorProduct.IsUniqueTensorRankDecomp K
    (fun i ↦ ⨂ₜ[K] j, x i j) := by classical
  refine ⟨fun i ↦ ⟨x i, hx_nz i, rfl⟩, fun r y_ten hr hy_mem hsum ↦ ?_⟩
  choose y _ hy_eq using fun b ↦ PiTensorProduct.mem_puncturedSegreCone_iff.mp (hy_mem b)
  have hsum_y : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ i : Fin R, (⨂ₜ[K] j, x i j) :=
    (Finset.sum_congr rfl fun b _ ↦ hy_eq b).trans hsum
  have hsum_nested : ∑ i : Fin R, x i 0 ⊗ₜ[K] (x i 1 ⊗ₜ[K] x i 2) =
      ∑ b : Fin r, y b 0 ⊗ₜ[K] (y b 1 ⊗ₜ[K] y b 2) := by
    simpa only [map_sum, piFin3EquivNested_tprod] using congrArg (piFin3EquivNested K V) hsum_y.symm
  obtain ⟨σ, α, β, γ, hprod, h0, h1, h2⟩ := huniq_nested r (by simpa using hr) y hsum_nested
  refine ⟨σ, fun b ↦ ?_⟩; rw [← hy_eq b]; let μ : Fin 3 → K := ![(α b : K), (β b : K), (γ b : K)]
  have hμ_prod : ∏ j : Fin 3, μ j = 1 := by
    simpa [μ, Fin.prod_univ_three, ← mul_assoc] using congrArg (Units.val : Kˣ → K) (hprod b)
  exact PiTensorProduct.SegreScaleEquiv.tprod_eq ⟨μ, hμ_prod, fun j ↦ by
    fin_cases j
    · exact h0 b
    · exact h1 b
    · exact h2 b⟩

/-- **Bridge to `PiTensorProduct.IsUniqueTensorRankDecomp`**: under Kruskal's condition `2 * R + 2
≤ kruskalRank K (x · 0) + kruskalRank K (x · 1) + kruskalRank K (x · 2)`, the family `i ↦ ⨂ₜ[K] j,
x i j` is a unique tensor rank decomposition of its sum. -/
theorem isUniqueTensorRankDecomp_of_kruskal {K : Type*} [Field K] {V : Fin 3 → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] {R : ℕ} {x : Fin R → ∀ j : Fin 3, V j} (hkr :
    2 * R + 2 ≤ Module.kruskalRank K (fun i ↦ x i 0) + Module.kruskalRank K (fun i ↦ x i 1) +
    Module.kruskalRank K (fun i ↦ x i 2)) : PiTensorProduct.IsUniqueTensorRankDecomp K
    (fun i ↦ ⨂ₜ[K] j, x i j) := by
  have htwo := two_le_kruskal_modes hkr
  refine isUniqueTensorRankDecomp_of_nested (fun i j ↦ ?_) fun r hr y hsum ↦
    (kruskalRank_svec_uniqueness hr (fun i ↦ x i 0) (fun i ↦ x i 1) (fun i ↦ x i 2)
      (fun b ↦ y b 0) (fun b ↦ y b 1) (fun b ↦ y b 2) hkr hsum).2
  fin_cases j
  · exact htwo.2.2.2.2.1 i
  · exact htwo.2.2.2.2.2.1 i
  · exact htwo.2.2.2.2.2.2 i

/-- **Rank-one uniqueness on `PiTensorProduct`**: for `R = 1`, any `x : Fin 1 → ∀ j : Fin 3, V j`
with nonzero factors `x 0 ∈ NonzeroFactors V` is a unique tensor rank decomposition. -/
theorem isUniqueTensorRankDecomp_of_rankOne {K : Type*} [Field K] {V : Fin 3 → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] {x : Fin 1 → ∀ j : Fin 3, V j}
    (hx_nz : x 0 ∈ PiTensorProduct.NonzeroFactors V) : PiTensorProduct.IsUniqueTensorRankDecomp K
    (fun i ↦ ⨂ₜ[K] j, x i j) :=
  isUniqueTensorRankDecomp_of_nested (fun i ↦ by fin_cases i; exact hx_nz) fun r hr y hsum ↦
    (rankOne_svec_uniqueness hr (fun i ↦ x i 0) (fun i ↦ x i 1) (fun i ↦ x i 2)
      (fun b ↦ y b 0) (fun b ↦ y b 1) (fun b ↦ y b 2)
      (hx_nz 0) (hx_nz 1) (hx_nz 2) hsum).2

end KruskalUniqueness

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private def fin2Cast (k : Fin 3) (i : Fin 2) : Fin (![2, 2, 2] k) :=
    Fin.cast (by fin_cases k <;> rfl) i

private def fin2UnCast (k : Fin 3) (i : Fin (![2, 2, 2] k)) : Fin 2 :=
    Fin.cast (by fin_cases k <;> rfl) i

private lemma fin2_outerProd_sum_eq (A B C : Matrix (Fin 2) (Fin 2) ℚ)
    (p : (k : Fin 3) → Fin (![2, 2, 2] k)) : (∑ i : Fin 2, Matrix.outerProd (modeTriple A B C i))
    p = (A (fin2UnCast 0 (p 0)) 0 * B (fin2UnCast 1 (p 1)) 0 * C (fin2UnCast 2 (p 2)) 0) +
    (A (fin2UnCast 0 (p 0)) 1 * B (fin2UnCast 1 (p 1)) 1 * C (fin2UnCast 2 (p 2)) 1) := by
  rw [Finset.sum_apply, Fin.sum_univ_two, outerProd_modeTriple_apply, outerProd_modeTriple_apply]
  rfl

private lemma colKruskalRank_fin_two_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℚ}
    (hdet : M.det ≠ 0) : colKruskalRank M = 2 := by
  rw [colKruskalRank_eq_cols_iff_rank]; exact Matrix.rank_of_det_ne_zero hdet

private lemma det2_eq_zero_left {a b c d x y : ℚ} (hdet : a * d - b * c ≠ 0)
    (h0 : x * a + y * b = 0) (h1 : x * c + y * d = 0) : x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by
    calc (a * d - b * c) * x = d * (x * a + y * b) - b * (x * c + y * d) := by ring
      _ = 0 := by rw [h0, h1, mul_zero, mul_zero, sub_zero]
  have hy : (a * d - b * c) * y = 0 := by
    calc (a * d - b * c) * y = a * (x * c + y * d) - c * (x * a + y * b) := by ring
      _ = 0 := by rw [h0, h1, mul_zero, mul_zero, sub_zero]
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private lemma modeUnfold_rank_ge_two_fin2 (T : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℚ) (k : Fin 3)
    (c₀ c₁ : (j : {j : Fin 3 // j ≠ k}) → Fin 2) (i0 i1 : Fin 2) (hdet : (Matrix.modeUnfold k T
    (fin2Cast k i0) (fun j ↦ fin2Cast j.1 (c₀ j)) * Matrix.modeUnfold k T (fin2Cast k i1) (fun j ↦
    fin2Cast j.1 (c₁ j)) - Matrix.modeUnfold k T (fin2Cast k i0) (fun j ↦ fin2Cast j.1 (c₁ j)) *
    Matrix.modeUnfold k T (fin2Cast k i1) (fun j ↦ fin2Cast j.1 (c₀ j))) ≠ 0) : 2 ≤
    multilinearRank T k := by
  rw [multilinearRank_def, Matrix.rank_eq_finrank_span_cols]
  let d₀ : (j : {j : Fin 3 // j ≠ k}) → Fin (![2, 2, 2] j.1) := fun j ↦ fin2Cast j.1 (c₀ j)
  let d₁ : (j : {j : Fin 3 // j ≠ k}) → Fin (![2, 2, 2] j.1) := fun j ↦ fin2Cast j.1 (c₁ j)
  let cols : Fin 2 → (Fin (![2, 2, 2] k) → ℚ) :=
    fun t ↦ (Matrix.modeUnfold k T).col (if t = 0 then d₀ else d₁)
  have hli : LinearIndependent ℚ cols := by
    rw [Fintype.linearIndependent_iff]; intro g hg; have h0 := congrFun hg (fin2Cast k i0)
    have h1 := congrFun hg (fin2Cast k i1)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      cols, Matrix.col_apply, ↓reduceIte, Fin.isValue, one_ne_zero] at h0 h1
    obtain ⟨hg0, hg1⟩ := det2_eq_zero_left hdet h0 h1; intro t; fin_cases t <;> simp [hg0, hg1]
  have hsub : Submodule.span ℚ (Set.range cols) ≤
      Submodule.span ℚ (Set.range (Matrix.modeUnfold k T).col) :=
    Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨if t = 0 then d₀ else d₁, rfl⟩)
  have hfin := finrank_span_eq_card hli; rw [Fintype.card_fin] at hfin
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range (Matrix.modeUnfold k T).col)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  exact hfin.symm.trans_le (Submodule.finrank_mono hsub)

private lemma modeTriple_mem_nonzeroFactors {n₀ n₁ n₂ : ℕ} {R K : Type*} [Zero K]
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) {i : R}
    (hA : A.col i ≠ 0) (hB : B.col i ≠ 0) (hC : C.col i ≠ 0) :
    modeTriple A B C i ∈ PiTensorProduct.NonzeroFactors (fun k : Fin 3 ↦ Fin (![n₀, n₁, n₂] k) → K)
  | ⟨0, _⟩ => hA
  | ⟨1, _⟩ => hB
  | ⟨2, _⟩ => hC

/-- **Positive non-vacuity witness at `R = 2, k_A = k_B = k_C = 2`**: over `ℚ`, `2 × 2` factor
matrices `(A, B, C)` with `colKruskalRank = 2` on all modes give `cpRank T = 2`, `multilinearRank
T k = 2`, and a unique tensor-rank decomposition. -/
theorem exists_kruskal_uniqueness_fin_two_witness : ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ),
    colKruskalRank A = 2 ∧ colKruskalRank B = 2 ∧ colKruskalRank C = 2 ∧ cpRank
    (∑ i : Fin 2, Matrix.outerProd (modeTriple A B C i)) = 2 ∧ (∀ k : Fin 3, multilinearRank (∑ i
    : Fin 2, Matrix.outerProd (modeTriple A B C i)) k = 2) ∧
    PiTensorProduct.IsUniqueTensorRankDecomp ℚ
    (fun i : Fin 2 ↦ ⨂ₜ[ℚ] k : Fin 3, modeTriple A B C i k) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := 1
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 1]]
  let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]
  have hA : colKruskalRank A = 2 := colKruskalRank_fin_two_of_det_ne_zero (by simp [A])
  have hB : colKruskalRank B = 2 :=
    colKruskalRank_fin_two_of_det_ne_zero (by norm_num [B, Matrix.det_fin_two])
  have hC : colKruskalRank C = 2 :=
    colKruskalRank_fin_two_of_det_ne_zero (by norm_num [C, Matrix.det_fin_two])
  have hkr : 2 * 2 + 2 ≤ colKruskalRank A + colKruskalRank B + colKruskalRank C := by omega
  let T := ∑ i : Fin 2, Matrix.outerProd (modeTriple A B C i)
  have hcp : cpRank T = 2 := (kruskalRank_svec_uniqueness_coord le_rfl A B C A B C hkr rfl).2.1
  have hmr : ∀ k : Fin 3, multilinearRank T k = 2 := fun k ↦ by
    have hle := multilinearRank_le_dim T k; have hge : 2 ≤ multilinearRank T k := by
      refine modeUnfold_rank_ge_two_fin2 T k (fun _ ↦ 0) (fun _ ↦ 1) 0 1 ?_
      fin_cases k <;>
        · simp only [T, Matrix.modeUnfold_apply, fin2_outerProd_sum_eq]
          norm_num [fin2Cast, fin2UnCast, A, B, C]
    fin_cases k <;> exact le_antisymm hle hge
  exact ⟨A, B, C, hA, hB, hC, hcp, hmr, isUniqueTensorRankDecomp_of_kruskal hkr⟩

/-- **Sharpness witness at `k_A + k_B + k_C = 2 * R + 1`**: for `R = 2`, there exist `2 × 2`
factor matrices `(A, B, C)` over `ℚ` with `colKruskalRank A = 2`, `colKruskalRank B = 2`,
`colKruskalRank C = 1` (so `colKruskalRank A + colKruskalRank B + colKruskalRank C = 5 = 2 * 2 +
1`), whose tensor `T` has `cpRank T = 2` yet admits an essentially distinct rank-2 decomposition
`(A', B', C')` violating both `PiTensorProduct.IsUniqueTensorRankDecomp` and permutation-scaling
equivalence. -/
theorem exists_kruskal_nonunique_sharpness_witness : ∃
    (A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℚ), colKruskalRank A = 2 ∧ colKruskalRank B = 2 ∧
    colKruskalRank C = 1 ∧ colKruskalRank A + colKruskalRank B + colKruskalRank C = 2 * 2 + 1 ∧
    cpRank (∑ i : Fin 2, Matrix.outerProd (modeTriple A B C i)) = 2 ∧
    (∑ j : Fin 2, Matrix.outerProd (modeTriple A' B' C' j)) =
    (∑ i : Fin 2, Matrix.outerProd (modeTriple A B C i)) ∧ ¬
    PiTensorProduct.IsUniqueTensorRankDecomp ℚ
    (fun i : Fin 2 ↦ ⨂ₜ[ℚ] k : Fin 3, modeTriple A B C i k) ∧ ¬ ∃ (σ : Fin 2 ≃ Fin 2)
    (α β γ : Fin 2 → ℚˣ), (∀ j, α j * β j * γ j = 1) ∧ (∀ j, A'.col j = (α j : ℚ) • A.col (σ j)) ∧
    (∀ j, B'.col j = (β j : ℚ) • B.col (σ j)) ∧ (∀ j, C'.col j = (γ j : ℚ) • C.col (σ j)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := 1; let B : Matrix (Fin 2) (Fin 2) ℚ := 1
  let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0]]
  let A' : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]
  let B' : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, -1], ![0, 1]]; let C' := C
  have hA : colKruskalRank A = 2 := colKruskalRank_fin_two_of_det_ne_zero (by simp [A])
  have hB : colKruskalRank B = 2 := colKruskalRank_fin_two_of_det_ne_zero (by simp [B])
  have hC : colKruskalRank C = 1 := by
    refine le_antisymm ((colKruskalRank_le_rank C).trans ?_) ((one_le_colKruskalRank_iff C).mpr
      fun j h0 ↦ by have h00 := congrFun h0 0; fin_cases j <;> simp [C] at h00)
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle : Submodule.span ℚ (Set.range C.col) ≤ Submodule.span ℚ {![(1 : ℚ), 0]} := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
      have hcol : C.col j = ![(1 : ℚ), 0] := by ext i; fin_cases i <;> fin_cases j <;> simp [C]
      rw [hcol]; exact Submodule.mem_span_singleton_self _
    have : FiniteDimensional ℚ (Submodule.span ℚ {![(1 : ℚ), 0]}) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton (by decide)).le
  let T := ∑ i : Fin 2, Matrix.outerProd (modeTriple A B C i); have hcp : cpRank T = 2 := by
    refine le_antisymm (Matrix.cpRank_le_of_isCPDecomp ⟨fun _ ↦ 1, modeTriple A B C,
      by simp [T]⟩) ?_
    refine (modeUnfold_rank_ge_two_fin2 T 0 (fun _ ↦ 0) (fun j ↦ if j.1 = 1 then 1 else 0) 0 1
      ?_).trans (modeRank_le_cpRank T 0)
    simp only [T, Matrix.modeUnfold_apply, fin2_outerProd_sum_eq]
    norm_num [fin2Cast, fin2UnCast, A, B, C]
  have heq : (∑ j : Fin 2, Matrix.outerProd (modeTriple A' B' C' j)) = T := by
    ext p; dsimp only [T]; rw [fin2_outerProd_sum_eq A' B' C' p, fin2_outerProd_sum_eq A B C p]
    rcases Fin.exists_fin_two.mp ⟨fin2UnCast 0 (p 0), rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨fin2UnCast 1 (p 1), rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨fin2UnCast 2 (p 2), rfl⟩ with h2 | h2
    all_goals rw [h0, h1, h2]; norm_num [A, B, C, A', B', C']
  have hnot_equiv : ¬ ∃ (σ : Fin 2 ≃ Fin 2) (α β γ : Fin 2 → ℚˣ), (∀ j, α j * β j * γ j = 1) ∧
      (∀ j, A'.col j = (α j : ℚ) • A.col (σ j)) ∧ (∀ j, B'.col j = (β j : ℚ) • B.col (σ j)) ∧
      (∀ j, C'.col j = (γ j : ℚ) • C.col (σ j)) := by
    rintro ⟨σ, α, _, _, _, hAeq, _, _⟩
    have e0 := congrFun (hAeq 0) 0; have e1 := congrFun (hAeq 0) 1
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ | hσ <;> simp [A', A, hσ] at e0 e1
  have hnot_uniq : ¬ PiTensorProduct.IsUniqueTensorRankDecomp ℚ
      (fun i : Fin 2 ↦ ⨂ₜ[ℚ] k : Fin 3, modeTriple A B C i k) := by
    intro huniq; have hsum_t : ∑ j : Fin 2, (⨂ₜ[ℚ] k : Fin 3, modeTriple A' B' C' j k) =
        ∑ i : Fin 2, (⨂ₜ[ℚ] k : Fin 3, modeTriple A B C i k) := by
      apply (PiTensorProduct.piFunEquiv (R := ℚ) (fun k : Fin 3 ↦ Fin (![2, 2, 2] k))).injective
      simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
        ← outerProd_eq_coordSegreMap]
      exact heq
    have hy_mem : ∀ j : Fin 2, (⨂ₜ[ℚ] k : Fin 3, modeTriple A' B' C' j k) ∈
        PiTensorProduct.puncturedSegreCone ℚ (fun k : Fin 3 ↦ Fin (![2, 2, 2] k) → ℚ) := fun j ↦
      ⟨modeTriple A' B' C' j, modeTriple_mem_nonzeroFactors A' B' C'
        (fun h ↦ by have := congrFun h 1; fin_cases j <;> norm_num [A'] at this)
        (fun h ↦ by have := congrFun h 0; fin_cases j <;> norm_num [B'] at this)
        (fun h ↦ by have := congrFun h 0; fin_cases j <;> norm_num [C', C] at this), rfl⟩
    obtain ⟨σ, hσ⟩ :=
      huniq.2 2 (fun j ↦ ⨂ₜ[ℚ] k : Fin 3, modeTriple A' B' C' j k) (by simp) hy_mem hsum_t
    have hAnz' : modeTriple A B C (σ 0) ∈
        PiTensorProduct.NonzeroFactors (fun k : Fin 3 ↦ Fin (![2, 2, 2] k) → ℚ) :=
      modeTriple_mem_nonzeroFactors A B C (fun h ↦ by have := congrFun h (σ 0); simp [A] at this)
        (fun h ↦ by have := congrFun h (σ 0); simp [B] at this)
        (fun h ↦ by
          have h0 := congrFun h 0
          rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hs | hs <;> simp [C, hs] at h0)
    obtain ⟨μ, _, hμ⟩ :=
      ((PiTensorProduct.tprod_eq_tprod_iff_segreScaleEquiv hAnz').mp (hσ 0).symm).symm
    have hA0 := congrFun (hμ 0) (0 : Fin 2); have hA1 := congrFun (hμ 0) (1 : Fin 2)
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hs | hs
    · simp only [modeTriple_zero, hs] at hA1
      change A' 1 0 = μ 0 * A 1 0 at hA1
      norm_num [A', A] at hA1
    · simp only [modeTriple_zero, hs] at hA0
      change A' 0 0 = μ 0 * A 0 1 at hA0
      norm_num [A', A] at hA0
  exact ⟨A, B, C, A', B', C', hA, hB, hC, by omega, hcp, heq, hnot_uniq, hnot_equiv⟩

end Witnesses

end LinearAlgebra.Tensor.MultilinearRank
