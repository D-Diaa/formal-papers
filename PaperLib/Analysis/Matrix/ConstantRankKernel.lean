module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Local Continuous and Smooth Kernel Frames for Constant-Rank Matrix Functions

This module develops entrywise $C^m$ calculus for matrix determinants, adjugates, inverses, and
matrix multiplication, together with local continuous and $C^m$-smooth full-column-rank kernel
frames for matrix-valued functions of constant rank over a field.

Given an open domain $U \subseteq X$ and a matrix-valued map $E : U \to \mathbb{K}^{\ell \times n}$
of constant rank $r$, every point $x \in U$ admits an open neighborhood $V \subseteq U$ and a map
$J : V \to \mathbb{K}^{n \times (n - r)}$ of the same regularity (`ContinuousOn` or entrywise
`ContDiffOn`) satisfying $\mathrm{im} J(y) = \ker E(y)$ and $\mathrm{rank} J(y) = n - r$
for every $y \in V$. The construction extracts an invertible $r \times r$ minor of $E(x)$ and sets
$J(y)$ to the block column-kernel frame $[-E_{11}(y)^{-1} E_{12}(y);\, I_{n-r}]$ up to the fixed
column permutation.

## Main declarations

- **Entrywise matrix continuity and $C^m$ calculus (`Matrix`)**: `Matrix.continuousOn_det`,
  `Matrix.contDiffOn_transpose`, `Matrix.contDiffOn_submatrix`, `Matrix.contDiffOn_mul`,
  `Matrix.contDiffOn_mulVec`, `Matrix.contDiffOn_det`, `Matrix.contDiffOn_adjugate`,
  `Matrix.contDiffOn_inv`.
- **Constant-rank kernel frames (`Matrix`)**: `Matrix.exists_continuousOn_kernelFrame`,
  `Matrix.exists_continuousOn_kernelFrame_fin`, `Matrix.exists_contDiffOn_kernelFrame`,
  `Matrix.exists_contDiffOn_kernelFrame_fin`.
- **Positive and sharpness witnesses (`Matrix`)**:
  `Matrix.exists_contDiffOn_kernelFrame_poly_witness`,
  `Matrix.not_exists_kernelFrame_zero_id_finTwo`.
-/

public section

open Set
open scoped ContDiff

namespace Matrix

/-! ### Entrywise Continuity and $C^m$ Calculus for Matrix Operations -/

section MatrixCalculus

private lemma continuousOn_matrix' {X m n α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {f : X → Matrix m n α} {s : Set X} (h : ∀ i j, ContinuousOn (fun x ↦ f x i j) s) :
    ContinuousOn f s :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (h i j))

private lemma continuousOn_finset_sum' {X R ι : Type*} [TopologicalSpace X] [AddCommMonoid R]
    [TopologicalSpace R] [ContinuousAdd R] {s : Set X} (t : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) : ContinuousOn (fun y ↦ ∑ i ∈ t, f i y) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a t, f i y) =
        fun y ↦ f a y + ∑ i ∈ t, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_prod' {X R ι : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] {s : Set X} (t : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) : ContinuousOn (fun y ↦ ∏ i ∈ t, f i y) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert a t, f i y) =
        fun y ↦ f a y * ∏ i ∈ t, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a continuous matrix-valued map on `s` is continuous on `s`. -/
theorem continuousOn_det {X R n : Type*} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Fintype n] [DecidableEq n] {s : Set X} {A : X → Matrix n n R}
    (hA : ContinuousOn A s) : ContinuousOn (fun y ↦ (A y).det) s := by
  have hfun : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : n, A y (σ i) i :=
    funext fun y ↦ Matrix.det_apply' (A y)
  rw [hfun]
  refine continuousOn_finset_sum' Finset.univ fun σ _ ↦ ?_
  refine ContinuousOn.mul continuousOn_const ?_
  exact continuousOn_finset_prod' Finset.univ fun i _ ↦
    (continuous_apply_apply (σ i) i).comp_continuousOn hA

variable {X 𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Entrywise `ContDiffOn` is preserved by matrix transposition. -/
theorem contDiffOn_transpose {m : ℕ∞ω} {ℓ ι : Type*} {s : Set X} {A : X → Matrix ℓ ι 𝕜}
    (hA : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ A y i j) s) (j : ι) (i : ℓ) :
    ContDiffOn 𝕜 m (fun y ↦ (A y)ᵀ j i) s :=
  hA i j

/-- Entrywise `ContDiffOn` is preserved by reindexing rows and columns via `Matrix.submatrix`. -/
theorem contDiffOn_submatrix {m : ℕ∞ω} {ℓ ι ℓ' ι' : Type*} {s : Set X} {A : X → Matrix ℓ ι 𝕜}
    (hA : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ A y i j) s) (f : ℓ' → ℓ) (g : ι' → ι)
    (i : ℓ') (j : ι') :
    ContDiffOn 𝕜 m (fun y ↦ (A y).submatrix f g i j) s :=
  hA (f i) (g j)

/-- Entrywise `ContDiffOn` is preserved by matrix multiplication. -/
theorem contDiffOn_mul {m : ℕ∞ω} {ℓ p ι : Type*} [Fintype p] {s : Set X}
    {A : X → Matrix ℓ p 𝕜} {B : X → Matrix p ι 𝕜}
    (hA : ∀ i k, ContDiffOn 𝕜 m (fun y ↦ A y i k) s)
    (hB : ∀ k j, ContDiffOn 𝕜 m (fun y ↦ B y k j) s) (i : ℓ) (j : ι) :
    ContDiffOn 𝕜 m (fun y ↦ (A y * B y) i j) s := by
  have hfun : (fun y ↦ (A y * B y) i j) = fun y ↦ ∑ k : p, A y i k * B y k j :=
    funext fun y ↦ Matrix.mul_apply
  rw [hfun]
  exact ContDiffOn.sum fun k _ ↦ (hA i k).mul (hB k j)

/-- Entrywise `ContDiffOn` of `A` and `ContDiffOn` of `v` imply `ContDiffOn` of `y ↦ A y *ᵥ v y`.
-/
theorem contDiffOn_mulVec {m : ℕ∞ω} {ℓ ι : Type*} [Fintype ℓ] [Fintype ι] {s : Set X}
    {A : X → Matrix ℓ ι 𝕜} {v : X → ι → 𝕜}
    (hA : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ A y i j) s) (hv : ContDiffOn 𝕜 m v s) :
    ContDiffOn 𝕜 m (fun y ↦ A y *ᵥ v y) s := by
  rw [contDiffOn_pi]
  intro i
  have hfun : (fun y ↦ (A y *ᵥ v y) i) = fun y ↦ ∑ j : ι, A y i j * v y j :=
    funext fun y ↦ rfl
  rw [hfun]
  exact ContDiffOn.sum fun j _ ↦ (hA i j).mul ((contDiffOn_pi.mp hv) j)

private lemma contDiffOn_finset_prod' {m : ℕ∞ω} {ι : Type*} {s : Set X} (t : Finset ι)
    {f : ι → X → 𝕜} (hf : ∀ i ∈ t, ContDiffOn 𝕜 m (f i) s) :
    ContDiffOn 𝕜 m (fun y ↦ ∏ i ∈ t, f i y) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a t ha ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert a t, f i y) =
        fun y ↦ f a y * ∏ i ∈ t, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of an entrywise `ContDiffOn` matrix-valued map is `ContDiffOn`. -/
theorem contDiffOn_det {m : ℕ∞ω} {n : Type*} [Fintype n] [DecidableEq n] {s : Set X}
    {A : X → Matrix n n 𝕜} (hA : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ A y i j) s) :
    ContDiffOn 𝕜 m (fun y ↦ (A y).det) s := by
  have hfun : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : n, A y (σ i) i :=
    funext fun y ↦ Matrix.det_apply' (A y)
  rw [hfun]
  refine ContDiffOn.sum fun σ _ ↦ ?_
  refine ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_finset_prod' Finset.univ fun i _ ↦ hA (σ i) i

/-- Every entry of the adjugate of an entrywise `ContDiffOn` matrix-valued map is `ContDiffOn`. -/
theorem contDiffOn_adjugate {m : ℕ∞ω} {n : Type*} [Fintype n] [DecidableEq n] {s : Set X}
    {A : X → Matrix n n 𝕜} (hA : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ A y i j) s) (i j : n) :
    ContDiffOn 𝕜 m (fun y ↦ (A y).adjugate i j) s := by
  have hfun : (fun y ↦ (A y).adjugate i j) =
      fun y ↦ ((A y).updateRow j (Pi.single i (1 : 𝕜))).det :=
    funext fun y ↦ Matrix.adjugate_apply (A y) i j
  rw [hfun]
  refine contDiffOn_det (A := fun y ↦ (A y).updateRow j (Pi.single i (1 : 𝕜))) fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hr]
    exact hA r c

/-- Every entry of the inverse of an entrywise `ContDiffOn` pointwise invertible matrix-valued
map is `ContDiffOn`. -/
theorem contDiffOn_inv {m : ℕ∞ω} {n : Type*} [Fintype n] [DecidableEq n] {s : Set X}
    {A : X → Matrix n n 𝕜} (hA : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ A y i j) s)
    (hdet : ∀ y ∈ s, (A y).det ≠ 0) (i j : n) :
    ContDiffOn 𝕜 m (fun y ↦ (A y)⁻¹ i j) s := by
  have hfun : (fun y ↦ (A y)⁻¹ i j) =
      fun y ↦ ((A y).det)⁻¹ * (A y).adjugate i j := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  exact ((contDiffOn_det hA).inv hdet).mul (contDiffOn_adjugate hA i j)

end MatrixCalculus

/-! ### Algebraic Block Construction of Constant-Rank Kernel Frames -/

section KernelFrameAlgebra

private noncomputable def kernelPermEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (κ : Fin r ↪ ι) : Fin r ⊕ Fin (Fintype.card ι - r) ≃ ι :=
  let s : Finset ι := Finset.univ.map κ
  have hs_card : s.card = r := by simp [s]
  have hsc_card : Fintype.card {i : ι // i ∈ sᶜ} = Fintype.card ι - r := by
    rw [Fintype.card_coe, Finset.card_compl, hs_card]
  let e₁ : Fin r ≃ {i : ι // i ∈ s} :=
    Equiv.ofBijective (fun k ↦ ⟨κ k, Finset.mem_map_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun a b h ↦ κ.injective (congrArg Subtype.val h),
       fun ⟨i, hi⟩ ↦ by
         obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hi
         exact ⟨k, Subtype.ext hk⟩⟩
  let e₂ : Fin (Fintype.card ι - r) ≃ {i : ι // i ∈ sᶜ} :=
    (Fintype.equivFinOfCardEq hsc_card).symm
  let hcompl : ({i : ι // i ∉ s}) ≃ {i : ι // i ∈ sᶜ} :=
    Equiv.subtypeEquivRight fun i ↦ (Finset.mem_compl).symm
  (e₁.sumCongr (e₂.trans hcompl.symm)).trans (Equiv.sumCompl (· ∈ s))

private lemma kernelPermEquiv_inl {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (κ : Fin r ↪ ι) (k : Fin r) : kernelPermEquiv κ (Sum.inl k) = κ k := rfl

private noncomputable def kernelFrame {𝕜 ℓ ι : Type*} [Field 𝕜] [Fintype ι]
    [DecidableEq ι] {r : ℕ} (ρ : Fin r ↪ ℓ) (κ : Fin r ↪ ι)
    (A : Matrix ℓ ι 𝕜) : Matrix ι (Fin (Fintype.card ι - r)) 𝕜 :=
  let σ := kernelPermEquiv κ
  let A₁₁ : Matrix (Fin r) (Fin r) 𝕜 := A.submatrix ρ κ
  let A₁₂ : Matrix (Fin r) (Fin (Fintype.card ι - r)) 𝕜 := A.submatrix ρ (fun j ↦ σ (Sum.inr j))
  let B : Matrix (Fin r ⊕ Fin (Fintype.card ι - r)) (Fin (Fintype.card ι - r)) 𝕜 :=
    Matrix.fromRows (-(A₁₁⁻¹ * A₁₂)) 1
  B.submatrix σ.symm id

private lemma kernelFrame_apply {𝕜 ℓ ι : Type*} [Field 𝕜] [Fintype ι]
    [DecidableEq ι] {r : ℕ} (ρ : Fin r ↪ ℓ) (κ : Fin r ↪ ι)
    (A : Matrix ℓ ι 𝕜) (i : ι) (j : Fin (Fintype.card ι - r)) :
    kernelFrame ρ κ A i j =
      Matrix.fromRows
        (-((A.submatrix ρ κ)⁻¹ * A.submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c))))
        (1 : Matrix (Fin (Fintype.card ι - r)) (Fin (Fintype.card ι - r)) 𝕜)
        ((kernelPermEquiv κ).symm i) j := rfl

private lemma submatrix_mul_kernelFrame_eq_zero {𝕜 ℓ ι : Type*} [Field 𝕜] [Fintype ι]
    [DecidableEq ι] {r : ℕ} (ρ : Fin r ↪ ℓ) (κ : Fin r ↪ ι)
    {A : Matrix ℓ ι 𝕜} (hdet : (A.submatrix ρ κ).det ≠ 0) :
    A.submatrix ρ id * kernelFrame ρ κ A = 0 := by
  let A₁₁ : Matrix (Fin r) (Fin r) 𝕜 := A.submatrix ρ κ
  let A₁₂ : Matrix (Fin r) (Fin (Fintype.card ι - r)) 𝕜 :=
    A.submatrix ρ (fun j ↦ kernelPermEquiv κ (Sum.inr j))
  have hinv : A₁₁ * A₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁₁ (isUnit_iff_ne_zero.mpr hdet)
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsub : (∑ u : ι, A.submatrix ρ id i u * kernelFrame ρ κ A u j) =
      ∑ u : ι, A (ρ i) u * kernelFrame ρ κ A u j := rfl
  rw [hsub]
  have hsplit : (∑ u : ι, A (ρ i) u * kernelFrame ρ κ A u j) =
      ∑ s : Fin r ⊕ Fin (Fintype.card ι - r),
        A (ρ i) (kernelPermEquiv κ s) * kernelFrame ρ κ A (kernelPermEquiv κ s) j :=
    (Equiv.sum_comp (kernelPermEquiv κ) fun u ↦ A (ρ i) u * kernelFrame ρ κ A u j).symm
  rw [hsplit, Fintype.sum_sum_type]
  simp only [kernelFrame_apply, Equiv.symm_apply_apply, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  simp only [kernelPermEquiv_inl, Matrix.neg_apply, Matrix.one_apply]
  have h1 : (∑ k : Fin r, A (ρ i) (κ k) * -((A₁₁⁻¹ * A₁₂) k j)) =
      -((A₁₁ * (A₁₁⁻¹ * A₁₂)) i j) := by
    simp only [mul_neg, Finset.sum_neg_distrib, A₁₁, Matrix.submatrix_apply, Matrix.mul_apply]
  have h2 : (∑ c : Fin (Fintype.card ι - r),
      A (ρ i) (kernelPermEquiv κ (Sum.inr c)) * (if c = j then (1 : 𝕜) else 0)) = A₁₂ i j := by
    simp [A₁₂]
  rw [h1, h2, ← Matrix.mul_assoc, hinv, Matrix.one_mul, neg_add_cancel]

private lemma mulVec_kernelFrame_injective {𝕜 ℓ ι : Type*} [Field 𝕜] [Fintype ι]
    [DecidableEq ι] {r : ℕ} (ρ : Fin r ↪ ℓ) (κ : Fin r ↪ ι)
    (A : Matrix ℓ ι 𝕜) : Function.Injective (kernelFrame ρ κ A).mulVec := by
  intro v w hvw
  ext j
  have hrow := congrFun hvw (kernelPermEquiv κ (Sum.inr j))
  simp only [Matrix.mulVec, dotProduct, kernelFrame_apply, Equiv.symm_apply_apply,
    Matrix.fromRows_apply_inr, Matrix.one_apply] at hrow
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
    hrow

private lemma rank_kernelFrame {𝕜 ℓ ι : Type*} [Field 𝕜] [Fintype ι]
    [DecidableEq ι] {r : ℕ} (ρ : Fin r ↪ ℓ) (κ : Fin r ↪ ι)
    (A : Matrix ℓ ι 𝕜) : (kernelFrame ρ κ A).rank = Fintype.card ι - r := by
  have h := (kernelFrame ρ κ A).rank_eq_card_iff_mulVec_injective.mpr
    (mulVec_kernelFrame_injective ρ κ A)
  simpa only [Fintype.card_fin] using h

private lemma range_mulVecLin_kernelFrame_eq_ker {𝕜 ℓ ι : Type*} [Field 𝕜] [Finite ℓ] [Fintype ι]
    [DecidableEq ι] {r : ℕ} (ρ : Fin r ↪ ℓ) (κ : Fin r ↪ ι)
    {A : Matrix ℓ ι 𝕜} (hrank : A.rank = r) (hdet : (A.submatrix ρ κ).det ≠ 0) :
    LinearMap.range (kernelFrame ρ κ A).mulVecLin = LinearMap.ker A.mulVecLin := by
  have : Fintype ℓ := Fintype.ofFinite ℓ
  let Asub : Matrix (Fin r) ι 𝕜 := A.submatrix ρ id
  have hr_le : r ≤ Asub.rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨Function.Embedding.refl _, κ,
       by simpa only [Asub, Matrix.submatrix_submatrix, Function.Embedding.coe_refl,
         Function.comp_id, Function.id_comp] using hdet⟩
  have hr_ge : Asub.rank ≤ r := by simpa using Asub.rank_le_card_height
  have hAsub_rank : Asub.rank = r := le_antisymm hr_ge hr_le
  have hfin_A : Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = Fintype.card ι - r := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    have hrA : Module.finrank 𝕜 (LinearMap.range A.mulVecLin) = r := by
      simpa only [Matrix.rank] using hrank
    rw [hrA, Module.finrank_fintype_fun_eq_card] at h
    omega
  have hfin_Asub : Module.finrank 𝕜 (LinearMap.ker Asub.mulVecLin) = Fintype.card ι - r := by
    have h := Asub.mulVecLin.finrank_range_add_finrank_ker
    have hrA : Module.finrank 𝕜 (LinearMap.range Asub.mulVecLin) = r := by
      simpa only [Matrix.rank] using hAsub_rank
    rw [hrA, Module.finrank_fintype_fun_eq_card] at h
    omega
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker Asub.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext i
    exact congrFun hv (ρ i)
  have hker_eq : LinearMap.ker A.mulVecLin = LinearMap.ker Asub.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hker_le (by rw [hfin_A, hfin_Asub])
  have hle : LinearMap.range (kernelFrame ρ κ A).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rw [hker_eq]
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, submatrix_mul_kernelFrame_eq_zero ρ κ hdet, Matrix.zero_mulVec]
  have hfin_J : Module.finrank 𝕜 (LinearMap.range (kernelFrame ρ κ A).mulVecLin) =
      Fintype.card ι - r := by
    simpa only [Matrix.rank] using rank_kernelFrame ρ κ A
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_J, hfin_A])

end KernelFrameAlgebra

/-! ### Continuous and $C^m$-Smooth Constant-Rank Kernel Frame Theorems -/

section KernelFrameTheorems

/-- **Local continuous kernel frame (constant-rank matrix functions).** Let $U \subseteq X$ be
open and $E : U \to \mathbb{K}^{\ell \times \iota}$ be continuous on $U$ with constant rank $r$.
Then every $x \in U$ has an open neighborhood $V \subseteq U$ on which a continuous frame
$J : V \to \mathbb{K}^{\iota \times (|\iota| - r)}$ satisfies
$\mathrm{im} J(y) = \ker E(y)$ and $\mathrm{rank} J(y) = |\iota| - r$ for all
$y \in V$. -/
theorem exists_continuousOn_kernelFrame {X 𝕜 ℓ ι : Type*} [TopologicalSpace X]
    [Field 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    [Finite ℓ] [Fintype ι] {U : Set X} (hU : IsOpen U) {E : X → Matrix ℓ ι 𝕜}
    (hE : ContinuousOn E U) {r : ℕ} (hrank : ∀ y ∈ U, (E y).rank = r)
    {x : X} (hx : x ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ J : X → Matrix ι (Fin (Fintype.card ι - r)) 𝕜,
        ContinuousOn J V ∧
        ∀ y ∈ V, LinearMap.range (J y).mulVecLin = LinearMap.ker (E y).mulVecLin ∧
          (J y).rank = Fintype.card ι - r := by
  classical
  have : Fintype ℓ := Fintype.ofFinite ℓ
  have hr_le : r ≤ (E x).rank := (hrank x hx).ge
  obtain ⟨ρ, κ, hdet_x⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hr_le
  let E₁₁ : X → Matrix (Fin r) (Fin r) 𝕜 := fun y ↦ (E y).submatrix ρ κ
  have hE₁₁_cont : ContinuousOn E₁₁ U :=
    continuousOn_matrix' fun i j ↦ (continuous_apply_apply (ρ i) (κ j)).comp_continuousOn hE
  have hdet_cont : ContinuousOn (fun y ↦ (E₁₁ y).det) U := continuousOn_det hE₁₁_cont
  let V : Set X := U ∩ (fun y ↦ (E₁₁ y).det) ⁻¹' {c : 𝕜 | c ≠ 0}
  have hV_open : IsOpen V := hdet_cont.isOpen_inter_preimage hU isOpen_ne
  have hxV : x ∈ V := ⟨hx, hdet_x⟩
  let J : X → Matrix ι (Fin (Fintype.card ι - r)) 𝕜 := fun y ↦ kernelFrame ρ κ (E y)
  refine ⟨V, inter_subset_left, hV_open, hxV, J, ?_, fun y hy ↦ ?_⟩
  · have hE₁₁_inv : ContinuousOn (fun y ↦ (E₁₁ y)⁻¹) V := by
      intro y hy
      have hcontAt : ContinuousAt E₁₁ y :=
        (hE₁₁_cont.mono inter_subset_left).continuousAt (hV_open.mem_nhds hy)
      exact (ContinuousAt.matrix_inv hcontAt hy.2).continuousWithinAt
    have hE₁₂_cont : ContinuousOn
        (fun y ↦ (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c))) V :=
      continuousOn_matrix' fun i j ↦
        (continuous_apply_apply (ρ i) (kernelPermEquiv κ (Sum.inr j))).comp_continuousOn
          (hE.mono inter_subset_left)
    have htop_cont : ContinuousOn
        (fun y ↦ -((E₁₁ y)⁻¹ * (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c)))) V := by
      refine ContinuousOn.neg (continuousOn_matrix' fun i j ↦ ?_)
      have hmul : (fun y ↦ ((E₁₁ y)⁻¹ *
          (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c))) i j) =
          fun y ↦ ∑ c : Fin r, (E₁₁ y)⁻¹ i c *
            (E y).submatrix ρ (fun d ↦ kernelPermEquiv κ (Sum.inr d)) c j :=
        funext fun y ↦ Matrix.mul_apply
      rw [hmul]
      exact continuousOn_finset_sum' Finset.univ fun c _ ↦
        ((continuous_apply_apply i c).comp_continuousOn hE₁₁_inv).mul
          ((continuous_apply_apply c j).comp_continuousOn hE₁₂_cont)
    refine continuousOn_matrix' fun i j ↦ ?_
    rcases hσ : (kernelPermEquiv κ).symm i with k | l
    · have hfun : (fun y ↦ J y i j) =
          fun y ↦ (-((E₁₁ y)⁻¹ *
            (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c)))) k j := by
        funext y
        dsimp only [J]
        rw [kernelFrame_apply, hσ, Matrix.fromRows_apply_inl]
      rw [hfun]
      exact (continuous_apply_apply k j).comp_continuousOn htop_cont
    · have hfun : (fun y ↦ J y i j) =
          fun _ ↦ (1 : Matrix (Fin (Fintype.card ι - r)) (Fin (Fintype.card ι - r)) 𝕜) l j := by
        funext y
        dsimp only [J]
        rw [kernelFrame_apply, hσ, Matrix.fromRows_apply_inr]
      rw [hfun]
      exact continuousOn_const
  · exact ⟨range_mulVecLin_kernelFrame_eq_ker ρ κ (hrank y hy.1) hy.2,
      rank_kernelFrame ρ κ (E y)⟩

/-- Finite-coordinate `Fin n` specialization of `Matrix.exists_continuousOn_kernelFrame` with
target matrix dimension `Fin n × Fin (n - r)`. -/
theorem exists_continuousOn_kernelFrame_fin {X 𝕜 : Type*} [TopologicalSpace X]
    [Field 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    {ℓ n : ℕ} {U : Set X} (hU : IsOpen U) {E : X → Matrix (Fin ℓ) (Fin n) 𝕜}
    (hE : ContinuousOn E U) {r : ℕ} (hrank : ∀ y ∈ U, (E y).rank = r)
    {x : X} (hx : x ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ J : X → Matrix (Fin n) (Fin (n - r)) 𝕜,
        ContinuousOn J V ∧
        ∀ y ∈ V, LinearMap.range (J y).mulVecLin = LinearMap.ker (E y).mulVecLin ∧
          (J y).rank = n - r := by
  obtain ⟨V, hVU, hV_open, hxV, J, hJ_cont, hJ_spec⟩ :=
    exists_continuousOn_kernelFrame hU hE hrank hx
  let e : Fin (Fintype.card (Fin n) - r) ≃ Fin (n - r) :=
    (Fin.castOrderIso (by simp)).toEquiv
  let J' : X → Matrix (Fin n) (Fin (n - r)) 𝕜 := fun y ↦ (J y).submatrix id e.symm
  refine ⟨V, hVU, hV_open, hxV, J', ?_, fun y hy ↦ ?_⟩
  · exact continuousOn_matrix' fun i j ↦
      (continuous_apply_apply i (e.symm j)).comp_continuousOn hJ_cont
  · obtain ⟨hrange, hrk⟩ := hJ_spec y hy
    have hrange' : LinearMap.range (J' y).mulVecLin = LinearMap.range (J y).mulVecLin := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨w ∘ e, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w ∘ e.symm, ?_⟩⟩
      · rw [← hw]
        ext i
        dsimp only [J', Matrix.submatrix_apply, id_eq, Function.comp_apply]
        simp only [Matrix.mulVec, dotProduct]
        exact (Equiv.sum_comp e.symm fun k ↦ J y i k * w (e k)).symm
      · rw [← hw]
        ext i
        dsimp only [J', Matrix.submatrix_apply, id_eq, Function.comp_apply]
        simp only [Matrix.mulVec, dotProduct]
        exact Equiv.sum_comp e.symm fun k ↦ J y i k * w k
    have hrk' : (J' y).rank = n - r := by
      rw [Matrix.rank, hrange', ← Matrix.rank, hrk, Fintype.card_fin]
    exact ⟨hrange'.trans hrange, hrk'⟩

/-- **Local $C^m$-smooth kernel frame (constant-rank matrix functions).** Let $U \subseteq X$ be
open in a normed `𝕜`-space and $E : U \to \mathbb{K}^{\ell \times \iota}$ have entrywise
`ContDiffOn 𝕜 m` regularity and constant rank $r$ on $U$. Then every $x \in U$ has an open
neighborhood $V \subseteq U$ on which an entrywise `ContDiffOn 𝕜 m` frame
$J : V \to \mathbb{K}^{\iota \times (|\iota| - r)}$ satisfies
$\mathrm{im} J(y) = \ker E(y)$ and $\mathrm{rank} J(y) = |\iota| - r$ for all
$y \in V$. -/
theorem exists_contDiffOn_kernelFrame {X 𝕜 ℓ ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Finite ℓ] [Fintype ι]
    {U : Set X} (hU : IsOpen U) {E : X → Matrix ℓ ι 𝕜} {m : ℕ∞ω}
    (hE : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ E y i j) U)
    {r : ℕ} (hrank : ∀ y ∈ U, (E y).rank = r) {x : X} (hx : x ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ J : X → Matrix ι (Fin (Fintype.card ι - r)) 𝕜,
        (∀ i j, ContDiffOn 𝕜 m (fun y ↦ J y i j) V) ∧
        ∀ y ∈ V, LinearMap.range (J y).mulVecLin = LinearMap.ker (E y).mulVecLin ∧
          (J y).rank = Fintype.card ι - r := by
  classical
  have : Fintype ℓ := Fintype.ofFinite ℓ
  have hr_le : r ≤ (E x).rank := (hrank x hx).ge
  obtain ⟨ρ, κ, hdet_x⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hr_le
  let E₁₁ : X → Matrix (Fin r) (Fin r) 𝕜 := fun y ↦ (E y).submatrix ρ κ
  have hE₁₁_cd : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ E₁₁ y i j) U := fun i j ↦ hE (ρ i) (κ j)
  have hdet_cont : ContinuousOn (fun y ↦ (E₁₁ y).det) U := (contDiffOn_det hE₁₁_cd).continuousOn
  let V : Set X := U ∩ (fun y ↦ (E₁₁ y).det) ⁻¹' {c : 𝕜 | c ≠ 0}
  have hV_open : IsOpen V := hdet_cont.isOpen_inter_preimage hU isOpen_ne
  have hxV : x ∈ V := ⟨hx, hdet_x⟩
  let J : X → Matrix ι (Fin (Fintype.card ι - r)) 𝕜 := fun y ↦ kernelFrame ρ κ (E y)
  refine ⟨V, inter_subset_left, hV_open, hxV, J, ?_, fun y hy ↦ ?_⟩
  · have hE₁₁_cdV : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ E₁₁ y i j) V :=
      fun i j ↦ (hE₁₁_cd i j).mono inter_subset_left
    have hE₁₁_inv : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ (E₁₁ y)⁻¹ i j) V :=
      contDiffOn_inv hE₁₁_cdV fun y hy ↦ hy.2
    have hE₁₂_cdV : ∀ i j, ContDiffOn 𝕜 m
        (fun y ↦ (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c)) i j) V :=
      fun i j ↦ (hE (ρ i) (kernelPermEquiv κ (Sum.inr j))).mono inter_subset_left
    have htop_cd : ∀ k j, ContDiffOn 𝕜 m
        (fun y ↦ (-((E₁₁ y)⁻¹ *
          (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c)))) k j) V :=
      fun k j ↦ (contDiffOn_mul hE₁₁_inv hE₁₂_cdV k j).neg
    intro i j
    rcases hσ : (kernelPermEquiv κ).symm i with k | l
    · have hfun : (fun y ↦ J y i j) =
          fun y ↦ (-((E₁₁ y)⁻¹ *
            (E y).submatrix ρ (fun c ↦ kernelPermEquiv κ (Sum.inr c)))) k j := by
        funext y
        dsimp only [J]
        rw [kernelFrame_apply, hσ, Matrix.fromRows_apply_inl]
      rw [hfun]
      exact htop_cd k j
    · have hfun : (fun y ↦ J y i j) =
          fun _ ↦ (1 : Matrix (Fin (Fintype.card ι - r)) (Fin (Fintype.card ι - r)) 𝕜) l j := by
        funext y
        dsimp only [J]
        rw [kernelFrame_apply, hσ, Matrix.fromRows_apply_inr]
      rw [hfun]
      exact contDiffOn_const
  · exact ⟨range_mulVecLin_kernelFrame_eq_ker ρ κ (hrank y hy.1) hy.2,
      rank_kernelFrame ρ κ (E y)⟩

/-- Finite-coordinate `Fin n` specialization of `Matrix.exists_contDiffOn_kernelFrame` with
target matrix dimension `Fin n × Fin (n - r)`. -/
theorem exists_contDiffOn_kernelFrame_fin {X 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ℓ n : ℕ} {U : Set X} (hU : IsOpen U)
    {E : X → Matrix (Fin ℓ) (Fin n) 𝕜} {m : ℕ∞ω}
    (hE : ∀ i j, ContDiffOn 𝕜 m (fun y ↦ E y i j) U)
    {r : ℕ} (hrank : ∀ y ∈ U, (E y).rank = r) {x : X} (hx : x ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ J : X → Matrix (Fin n) (Fin (n - r)) 𝕜,
        (∀ i j, ContDiffOn 𝕜 m (fun y ↦ J y i j) V) ∧
        ∀ y ∈ V, LinearMap.range (J y).mulVecLin = LinearMap.ker (E y).mulVecLin ∧
          (J y).rank = n - r := by
  obtain ⟨V, hVU, hV_open, hxV, J, hJ_cd, hJ_spec⟩ :=
    exists_contDiffOn_kernelFrame hU hE hrank hx
  let e : Fin (Fintype.card (Fin n) - r) ≃ Fin (n - r) :=
    (Fin.castOrderIso (by simp)).toEquiv
  let J' : X → Matrix (Fin n) (Fin (n - r)) 𝕜 := fun y ↦ (J y).submatrix id e.symm
  refine ⟨V, hVU, hV_open, hxV, J', fun i j ↦ hJ_cd i (e.symm j), fun y hy ↦ ?_⟩
  obtain ⟨hrange, hrk⟩ := hJ_spec y hy
  have hrange' : LinearMap.range (J' y).mulVecLin = LinearMap.range (J y).mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w ∘ e, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w ∘ e.symm, ?_⟩⟩
    · rw [← hw]
      ext i
      dsimp only [J', Matrix.submatrix_apply, id_eq, Function.comp_apply]
      simp only [Matrix.mulVec, dotProduct]
      exact (Equiv.sum_comp e.symm fun k ↦ J y i k * w (e k)).symm
    · rw [← hw]
      ext i
      dsimp only [J', Matrix.submatrix_apply, id_eq, Function.comp_apply]
      simp only [Matrix.mulVec, dotProduct]
      exact Equiv.sum_comp e.symm fun k ↦ J y i k * w k
  have hrk' : (J' y).rank = n - r := by
    rw [Matrix.rank, hrange', ← Matrix.rank, hrk, Fintype.card_fin]
  exact ⟨hrange'.trans hrange, hrk'⟩

end KernelFrameTheorems

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `x ↦ !![(1 : ℝ), x, x ^ 2]` has constant rank `1` on `ℝ`, is analytic
(`ContDiffOn ℝ ω`), and admits a local analytic `Fin 3 × Fin 2` kernel frame around any point. -/
theorem exists_contDiffOn_kernelFrame_poly_witness (x : ℝ) :
    let E : ℝ → Matrix (Fin 1) (Fin 3) ℝ := fun t ↦ !![1, t, t ^ 2]
    (∀ i j, ContDiffOn ℝ ω (fun t ↦ E t i j) Set.univ) ∧
    (∀ t : ℝ, (E t).rank = 1) ∧
    ∃ V ⊆ (Set.univ : Set ℝ), IsOpen V ∧ x ∈ V ∧
      ∃ J : ℝ → Matrix (Fin 3) (Fin 2) ℝ,
        (∀ i j, ContDiffOn ℝ ω (fun t ↦ J t i j) V) ∧
        ∀ y ∈ V, LinearMap.range (J y).mulVecLin = LinearMap.ker (E y).mulVecLin ∧
          (J y).rank = 2 := by
  intro E
  have hE_cd : ∀ i j, ContDiffOn ℝ ω (fun t ↦ E t i j) Set.univ := by
    intro i j
    fin_cases i; fin_cases j
    · exact contDiffOn_const
    · exact contDiffOn_id
    · exact contDiffOn_id.pow 2
  have hrank : ∀ t : ℝ, (E t).rank = 1 := by
    intro t
    refine le_antisymm ?_ ?_
    · simpa using (E t).rank_le_card_height
    · refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
         ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      rw [Matrix.det_unique]
      exact one_ne_zero
  exact ⟨hE_cd, hrank, exists_contDiffOn_kernelFrame_fin isOpen_univ hE_cd (fun y _ ↦ hrank y)
    (Set.mem_univ x)⟩

/-- Sharpness witness: for `E(x) = !![(0 : ℝ), x]`, the rank drops at `x = 0` (`rank (E 0) = 0`,
`rank (E x) = 1` for `x ≠ 0`), so on no neighborhood `V` of `0` can any family `J : V → ℝ^{2 × k}`
have `im J(y) = ker E(y)` and `rank J(y) = k` simultaneously for all `y ∈ V`. -/
theorem not_exists_kernelFrame_zero_id_finTwo (k : ℕ) :
    let E : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t ↦ !![0, t]
    ¬ ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ J : ℝ → Matrix (Fin 2) (Fin k) ℝ,
        ∀ y ∈ V, LinearMap.range (J y).mulVecLin = LinearMap.ker (E y).mulVecLin ∧
          (J y).rank = k := by
  intro E ⟨V, hV_open, h0V, J, hJ⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  have hhalf : r / 2 ∈ V := hr_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr_pos).le]
    linarith)
  have hker0 : Module.finrank ℝ (LinearMap.ker (E 0).mulVecLin) = 2 := by
    have hE0 : E 0 = 0 := by ext i j; fin_cases i; fin_cases j <;> simp [E]
    rw [hE0, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  have hker1 : Module.finrank ℝ (LinearMap.ker (E (r / 2)).mulVecLin) = 1 := by
    have h := (E (r / 2)).mulVecLin.finrank_range_add_finrank_ker
    have hrk : (E (r / 2)).rank = 1 := by
      refine le_antisymm (by simpa using (E (r / 2)).rank_le_card_height) ?_
      refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
         ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      rw [Matrix.det_unique]
      exact (half_pos hr_pos).ne'
    have hrk' : Module.finrank ℝ (LinearMap.range (E (r / 2)).mulVecLin) = 1 := by
      simpa only [Matrix.rank] using hrk
    rw [hrk', Module.finrank_fin_fun] at h
    omega
  obtain ⟨hrange0, hrk0⟩ := hJ 0 h0V
  obtain ⟨hrange1, hrk1⟩ := hJ (r / 2) hhalf
  have hk2 : k = 2 := by
    rw [← hrk0, Matrix.rank, hrange0, hker0]
  have hk1 : k = 1 := by
    rw [← hrk1, Matrix.rank, hrange1, hker1]
  omega

end Witnesses

end Matrix
