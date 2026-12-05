module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Matching
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Paired Chain Complexes, Dual-Basis Coboundary Matrices, and Collapse Shears

Algebraic discrete Morse reduction foundations on paired chain complexes over a field `F`:
paired chain complexes `(C_•, ∂_•, ⟨·, ·⟩_•)`, finite linearly independent graded frames and frame
restrictions, algebraic incidence `frameIncidence` / `framePrec` and dual-basis coboundary matrices
`coboundaryMatrix` (together with the Riesz equivalence `rieszDualEquiv` and representation of
`(∂_{k+1})^*`), elementary collapse shear transformations `collapseStep` preserving linear
independence and degreewise spans, and sequential stage reductions `reduceStage` /
`reduceAlongList` along ordered pair lists.

## Main declarations

- `DiscreteMorse.PairedChainComplex`, `DiscreteMorse.GradedFrame`, `DiscreteMorse.restrictFrame`,
  `DiscreteMorse.frameIncidence`, `DiscreteMorse.framePrec`, `DiscreteMorse.coboundaryMatrix`,
  `DiscreteMorse.rieszDualEquiv`, `DiscreteMorse.coboundaryMatrix_eq_toMatrix_dualMap_of_riesz`,
  `DiscreteMorse.coboundaryMatrix_eq_toMatrix_dualMap`,
  `DiscreteMorse.coboundaryMatrix_mul_coboundaryMatrix_eq_zero`.
- `DiscreteMorse.collapseStep`, `DiscreteMorse.span_collapseStep_eq`,
  `DiscreteMorse.frameIncidence_collapseStep_of_mem`,
  `DiscreteMorse.frameIncidence_collapseStep_of_notMem`,
  `DiscreteMorse.frameIncidence_collapseStep_self_of_notMem`,
  `DiscreteMorse.collapseStep_eq_self_of_isFree`.
- `DiscreteMorse.listDownSet`, `DiscreteMorse.listUpSet`, `DiscreteMorse.reduceStage`,
  `DiscreteMorse.reduceAlongList`, `DiscreteMorse.span_reduceAlongList_eq`,
  `DiscreteMorse.reduceAlongList_elem_of_ne`, `DiscreteMorse.reduceAlongList_elem_of_mem`,
  `DiscreteMorse.frameIncidence_reduceAlongList_of_mem`,
  `DiscreteMorse.isHomogeneousMatching_reduceAlongList`,
  `DiscreteMorse.frameIncidence_reduceAlongList_eq_zero_of_notMem`.
-/

@[expose] public section

namespace DiscreteMorse

/-! ### 1. Paired chain complexes, graded frames, coboundary matrices, and dual bases -/

/-- A `ℕ`-graded chain complex of `F`-vector spaces `(space k, d k)` satisfying
`d k ∘ d (k + 1) = 0`, equipped in each degree `k` with a bilinear pairing. -/
structure PairedChainComplex (F : Type*) [Field F] where
  /-- Chain space `C_k` in degree `k`. -/
  space : ℕ → Type*
  /-- Additive commutative group structure on each chain space `space k`. -/
  [addCommGroup : ∀ k, AddCommGroup (space k)]
  /-- `F`-vector space structure on each chain space `space k`. -/
  [module : ∀ k, Module F (space k)]
  /-- Boundary linear map `∂_{k+1} : C_{k+1} →ₗ[F] C_k`. -/
  d : ∀ k, space (k + 1) →ₗ[F] space k
  /-- Chain complex identity `∂_k ∘ ∂_{k+1} = 0`. -/
  d_comp : ∀ k, (d k).comp (d (k + 1)) = 0
  /-- Degreewise bilinear pairing `⟨·, ·⟩_k : C_k →ₗ[F] C_k →ₗ[F] F`. -/
  pairing : ∀ k, space k →ₗ[F] space k →ₗ[F] F

/-- Automatic `AddCommGroup` instance on `P.space k` in scope `DiscreteMorse`. -/
scoped instance instAddCommGroupSpace {F : Type*} [Field F] (P : PairedChainComplex F) (k : ℕ) :
    AddCommGroup (P.space k) := P.addCommGroup k

/-- Automatic `Module F` instance on `P.space k` in scope `DiscreteMorse`. -/
scoped instance instModuleSpace {F : Type*} [Field F] (P : PairedChainComplex F) (k : ℕ) :
    Module F (P.space k) := P.module k

@[simp] theorem PairedChainComplex.d_d_apply {F : Type*} [Field F] (P : PairedChainComplex F)
    (k : ℕ) (x : P.space (k + 2)) : P.d k (P.d (k + 1) x) = 0 := by
  simpa using LinearMap.congr_fun (P.d_comp k) x

/-- A finite linearly independent graded frame in a `PairedChainComplex`. -/
structure GradedFrame {F : Type*} [Field F] (P : PairedChainComplex F) where
  /-- Finite index type `I_k` in degree `k`. -/
  idx : ℕ → Type*
  /-- Finiteness of each index type `idx k`. -/
  [fintypeIdx : ∀ k, Fintype (idx k)]
  /-- Frame vectors `elem k : I_k → C_k` in degree `k`. -/
  elem : ∀ k, idx k → P.space k
  /-- Linear independence of `elem k` over `F` in every degree `k`. -/
  linearIndependent : ∀ k, LinearIndependent F (elem k)

/-- Automatic `Fintype` instance on `B.idx k` in scope `DiscreteMorse`. -/
scoped instance instFintypeIdx {F : Type*} [Field F] {P : PairedChainComplex F}
    (B : GradedFrame P) (k : ℕ) : Fintype (B.idx k) := B.fintypeIdx k

section FrameAPI

variable {F : Type*} [Field F] {P : PairedChainComplex F}

/-- Each frame map `B.elem k` is injective. -/
theorem GradedFrame.elem_injective (B : GradedFrame P) (k : ℕ) :
    Function.Injective (B.elem k) := (B.linearIndependent k).injective

/-- Every frame vector `B.elem k i` is nonzero. -/
theorem GradedFrame.elem_ne_zero (B : GradedFrame P) (k : ℕ) (i : B.idx k) :
    B.elem k i ≠ 0 := (B.linearIndependent k).ne_zero i

/-- Restriction of a `GradedFrame` `B` to finite index subsets `S k : Finset (B.idx k)`. -/
def restrictFrame (B : GradedFrame P) (S : ∀ k, Finset (B.idx k)) : GradedFrame P where
  idx k := S k
  fintypeIdx k := Finset.fintypeCoeSort (S k)
  elem k i := B.elem k i.1
  linearIndependent k := (B.linearIndependent k).comp Subtype.val Subtype.val_injective

@[simp] theorem restrictFrame_idx (B : GradedFrame P) (S : ∀ k, Finset (B.idx k)) (k : ℕ) :
    (restrictFrame B S).idx k = (S k : Type _) := by rfl

@[simp, grind =] theorem restrictFrame_elem (B : GradedFrame P) (S : ∀ k, Finset (B.idx k))
    (k : ℕ) (i : S k) : (restrictFrame B S).elem k i = B.elem k i.1 := by rfl

/-- Algebraic incidence pairing `⟨B_k(σ), ∂_{k+1} B_{k+1}(τ)⟩`. -/
def frameIncidence (B : GradedFrame P) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1)) : F :=
  P.pairing k (B.elem k σ) (P.d k (B.elem (k + 1) τ))

theorem frameIncidence_def (B : GradedFrame P) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1)) :
    frameIncidence B k σ τ = P.pairing k (B.elem k σ) (P.d k (B.elem (k + 1) τ)) := by rfl

@[simp, grind =] theorem frameIncidence_restrictFrame (B : GradedFrame P)
    (S : ∀ k, Finset (B.idx k)) (k : ℕ) (σ : S k) (τ : S (k + 1)) :
    frameIncidence (restrictFrame B S) k σ τ = frameIncidence B k σ.1 τ.1 := by rfl

/-- Algebraic incidence relation `σ ≺_B τ` (`frameIncidence B k σ τ ≠ 0`). -/
def framePrec (B : GradedFrame P) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1)) : Prop :=
  frameIncidence B k σ τ ≠ 0

theorem framePrec_def (B : GradedFrame P) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1)) :
    framePrec B k σ τ ↔ frameIncidence B k σ τ ≠ 0 := by rfl

@[simp, grind =] theorem framePrec_iff {B : GradedFrame P} {k : ℕ} {σ : B.idx k}
    {τ : B.idx (k + 1)} : framePrec B k σ τ ↔ frameIncidence B k σ τ ≠ 0 := by rfl

@[simp, grind =] theorem framePrec_restrictFrame (B : GradedFrame P)
    (S : ∀ k, Finset (B.idx k)) (k : ℕ) (σ : S k) (τ : S (k + 1)) :
    framePrec (restrictFrame B S) k σ τ ↔ framePrec B k σ.1 τ.1 := by rfl

/-- Dual-basis coboundary matrix `𝔻_k(B) ∈ F^{I_{k+1} × I_k}`. -/
def coboundaryMatrix (B : GradedFrame P) (k : ℕ) : Matrix (B.idx (k + 1)) (B.idx k) F :=
  Matrix.of fun i j ↦ frameIncidence B k j i

theorem coboundaryMatrix_def (B : GradedFrame P) (k : ℕ) :
    coboundaryMatrix B k = Matrix.of fun i j ↦ frameIncidence B k j i := by rfl

@[simp, grind =] theorem coboundaryMatrix_apply (B : GradedFrame P) (k : ℕ)
    (i : B.idx (k + 1)) (j : B.idx k) :
    coboundaryMatrix B k i j = frameIncidence B k j i := by rfl

@[simp] theorem coboundaryMatrix_restrictFrame_apply (B : GradedFrame P)
    (S : ∀ k, Finset (B.idx k)) (k : ℕ) (i : S (k + 1)) (j : S k) :
    coboundaryMatrix (restrictFrame B S) k i j = coboundaryMatrix B k i.1 j.1 := by rfl

/-- Riesz equivalence `V ≃ₗ[F] Module.Dual F V` for an orthonormal basis `b` on `φ`. -/
noncomputable def rieszDualEquiv {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι] (φ : V →ₗ[F] V →ₗ[F] F) (b : Module.Basis ι F V)
    (hortho : ∀ i j : ι, φ (b i) (b j) = if i = j then 1 else 0) : V ≃ₗ[F] Module.Dual F V :=
  have hφ : φ = b.toDual := b.ext fun i ↦ b.ext fun j ↦ by
    rw [hortho i j, Module.Basis.toDual_apply, eq_comm]
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := φ.map_smul
    invFun := b.toDualEquiv.symm
    left_inv := fun x ↦ by subst hφ; exact b.toDualEquiv.left_inv x
    right_inv := fun f ↦ by subst hφ; exact b.toDualEquiv.right_inv f }

@[simp] theorem rieszDualEquiv_apply {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι] (φ : V →ₗ[F] V →ₗ[F] F) (b : Module.Basis ι F V)
    (hortho : ∀ i j : ι, φ (b i) (b j) = if i = j then 1 else 0) (x : V) :
    rieszDualEquiv φ b hortho x = φ x := by rfl

@[simp] theorem map_rieszDualEquiv {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι] (φ : V →ₗ[F] V →ₗ[F] F) (b : Module.Basis ι F V)
    (hortho : ∀ i j : ι, φ (b i) (b j) = if i = j then 1 else 0) :
    b.map (rieszDualEquiv φ b hortho) = b.dualBasis := by
  ext i x; change φ (b i) x = b.toDualEquiv (b i) x
  have hφ : φ (b i) = b.toDual (b i) := b.ext fun j ↦ by
    rw [hortho i j, Module.Basis.toDual_apply, eq_comm]
  rw [Module.Basis.toDualEquiv_apply, hφ]

/-- Matrix representation of `(P.d k).dualMap` from Riesz images to the dual basis. -/
theorem coboundaryMatrix_eq_toMatrix_dualMap_of_riesz (B : GradedFrame P) (k : ℕ)
    [DecidableEq (B.idx k)] [DecidableEq (B.idx (k + 1))]
    (rieszBasis : Module.Basis (B.idx k) F (Module.Dual F (P.space k)))
    (hriesz : ∀ j : B.idx k, rieszBasis j = P.pairing k (B.elem k j))
    (b₁ : Module.Basis (B.idx (k + 1)) F (P.space (k + 1)))
    (hb₁ : ∀ i : B.idx (k + 1), b₁ i = B.elem (k + 1) i) :
    coboundaryMatrix B k = LinearMap.toMatrix rieszBasis b₁.dualBasis (P.d k).dualMap := by
  ext i j
  rw [LinearMap.toMatrix_apply, b₁.dualBasis_repr, LinearMap.dualMap_apply, hriesz j, hb₁ i,
    coboundaryMatrix_apply, frameIncidence_def]

/-- When `basis` represents `B.elem` and `basis k` is orthonormal for `P.pairing k`,
`coboundaryMatrix B k` equals the matrix of `(P.d k).dualMap` from
`(basis k).map (rieszDualEquiv ...)` (and `(basis k).dualBasis`) to
`(basis (k + 1)).dualBasis`. -/
theorem coboundaryMatrix_eq_toMatrix_dualMap (B : GradedFrame P) (k : ℕ)
    [DecidableEq (B.idx k)] [DecidableEq (B.idx (k + 1))]
    (basis : ∀ m, Module.Basis (B.idx m) F (P.space m))
    (hbasis : ∀ m (i : B.idx m), basis m i = B.elem m i)
    (hortho : ∀ i j : B.idx k, P.pairing k (B.elem k i) (B.elem k j) = if i = j then 1 else 0) :
    let hortho' : ∀ i j : B.idx k, P.pairing k (basis k i) (basis k j) = if i = j then 1 else 0 :=
      fun i j ↦ by rw [hbasis k i, hbasis k j, hortho i j]
    let rieszBasis := (basis k).map (rieszDualEquiv (P.pairing k) (basis k) hortho')
    (∀ j : B.idx k, rieszBasis j = P.pairing k (B.elem k j)) ∧
      coboundaryMatrix B k =
        LinearMap.toMatrix rieszBasis (basis (k + 1)).dualBasis (P.d k).dualMap ∧
      coboundaryMatrix B k =
        LinearMap.toMatrix (basis k).dualBasis (basis (k + 1)).dualBasis (P.d k).dualMap := by
  intro hortho' rieszBasis
  have hr : ∀ j : B.idx k, rieszBasis j = P.pairing k (B.elem k j) := fun j ↦ by
    rw [Module.Basis.map_apply, rieszDualEquiv_apply, hbasis k j]
  have hmat := coboundaryMatrix_eq_toMatrix_dualMap_of_riesz B k rieszBasis hr
    (basis (k + 1)) (hbasis (k + 1))
  refine ⟨hr, hmat, ?_⟩
  rw [← map_rieszDualEquiv (P.pairing k) (basis k) hortho']; exact hmat

/-- Cochain square-zero law `𝔻_{k+1}(B) * 𝔻_k(B) = 0` for an orthonormal `(k + 1)`-basis. -/
theorem coboundaryMatrix_mul_coboundaryMatrix_eq_zero (B : GradedFrame P) (k : ℕ)
    [DecidableEq (B.idx (k + 1))]
    (b₁ : Module.Basis (B.idx (k + 1)) F (P.space (k + 1)))
    (hb₁ : ∀ i : B.idx (k + 1), b₁ i = B.elem (k + 1) i)
    (hortho₁ : ∀ i j : B.idx (k + 1),
      P.pairing (k + 1) (B.elem (k + 1) i) (B.elem (k + 1) j) = if i = j then 1 else 0) :
    coboundaryMatrix B (k + 1) * coboundaryMatrix B k = 0 := by
  ext r c
  simp only [Matrix.mul_apply, coboundaryMatrix_apply, frameIncidence_def, Matrix.zero_apply]
  have hdecomp : P.d (k + 1) (B.elem (k + 2) r) =
      ∑ m : B.idx (k + 1), P.pairing (k + 1) (B.elem (k + 1) m)
        (P.d (k + 1) (B.elem (k + 2) r)) • B.elem (k + 1) m := by
    have hrepr := (b₁.sum_repr (P.d (k + 1) (B.elem (k + 2) r))).symm
    have hcoord : ∀ m : B.idx (k + 1), b₁.repr (P.d (k + 1) (B.elem (k + 2) r)) m =
        P.pairing (k + 1) (B.elem (k + 1) m) (P.d (k + 1) (B.elem (k + 2) r)) := fun m ↦ by
      have hφ : P.pairing (k + 1) (b₁ m) = b₁.dualBasis m := b₁.ext fun j ↦ by
        rw [hb₁ m, hb₁ j, hortho₁ m j, ← hb₁ j, b₁.dualBasis_apply_self]; simp [eq_comm]
      have hdb := b₁.dualBasis_apply m (P.d (k + 1) (B.elem (k + 2) r))
      rw [← hφ, hb₁ m] at hdb
      exact hdb.symm
    simpa [hb₁, hcoord] using hrepr
  have hzero : P.pairing k (B.elem k c) (P.d k (P.d (k + 1) (B.elem (k + 2) r))) = 0 := by simp
  rw [hdecomp, map_sum, map_sum] at hzero
  simpa [map_smul, smul_eq_mul, mul_comm] using hzero

end FrameAPI

/-! ### 2. Elementary collapse shear transformations -/

section CollapseStep

variable {F : Type*} [Field F] {C : PairedChainComplex F}

/-- Raw shear family `elem ·_P (σ, τ)` used by `collapseStep` and `incrementalCollapse`. -/
noncomputable def rawShear {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) (m : ℕ) : idx m → C.space m :=
  if h : m = k + 1 then
    h.symm.rec (motive := fun n _ ↦ idx n → C.space n) fun i ↦
      @ite _ (i ∈ P) (Classical.propDecidable _) (elem (k + 1) i)
        (elem (k + 1) i -
          (C.pairing k (elem k σ) (C.d k (elem (k + 1) i)) /
            C.pairing k (elem k σ) (C.d k (elem (k + 1) τ))) • elem (k + 1) τ)
  else elem m

@[simp] theorem rawShear_of_ne {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) {m : ℕ} (hm : m ≠ k + 1) :
    rawShear elem k σ τ P m = elem m := dite_eq_right hm

@[simp] theorem rawShear_succ {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) (i : idx (k + 1)) :
    rawShear elem k σ τ P (k + 1) i =
      @ite _ (i ∈ P) (Classical.propDecidable _) (elem (k + 1) i)
        (elem (k + 1) i -
          (C.pairing k (elem k σ) (C.d k (elem (k + 1) i)) /
            C.pairing k (elem k σ) (C.d k (elem (k + 1) τ))) • elem (k + 1) τ) := by
  simp [rawShear]

theorem rawShear_linearIndependent {idx : ℕ → Type*} [∀ m, Finite (idx m)]
    {elem : ∀ m, idx m → C.space m} (hli : ∀ m, LinearIndependent F (elem m))
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) (hτ : τ ∈ P) (m : ℕ) :
    LinearIndependent F (rawShear elem k σ τ P m) := by
  by_cases hm : m = k + 1
  · subst hm; classical
    let _ : Fintype (idx (k + 1)) := Fintype.ofFinite _
    have hli' := Fintype.linearIndependent_iff.mp (hli (k + 1))
    rw [Fintype.linearIndependent_iff]; intro g hg
    let coeff : idx (k + 1) → F := fun j ↦
      if j ∈ P then 0 else C.pairing k (elem k σ) (C.d k (elem (k + 1) j)) /
        C.pairing k (elem k σ) (C.d k (elem (k + 1) τ))
    have hτ_coeff : coeff τ = 0 := ite_eq_left hτ
    have hshear_eq : ∀ j : idx (k + 1),
        rawShear elem k σ τ P (k + 1) j = elem (k + 1) j - coeff j • elem (k + 1) τ := fun j ↦ by
      rw [rawShear_succ]; dsimp [coeff]; split_ifs with hj <;> simp
    have hsum : ∑ j : idx (k + 1),
        (g j - if j = τ then ∑ r : idx (k + 1), g r * coeff r else 0) • elem (k + 1) j = 0 := by
      have hg' : ∑ j : idx (k + 1), g j • (elem (k + 1) j - coeff j • elem (k + 1) τ) = 0 := by
        simpa only [hshear_eq] using hg
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul] at hg'
      simpa only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using hg'
    have hzero_ne : ∀ j : idx (k + 1), j ≠ τ → g j = 0 := fun j hj ↦ by
      simpa [hj] using hli' _ hsum j
    have hsum_coeff : ∑ r : idx (k + 1), g r * coeff r = 0 := Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : r = τ
      · rw [hr, hτ_coeff, mul_zero]
      · rw [hzero_ne r hr, zero_mul]
    intro i; by_cases hi : i = τ
    · simpa [hi, hsum_coeff] using hli' _ hsum i
    · exact hzero_ne i hi
  · rw [rawShear_of_ne elem k σ τ P hm]; exact hli m

theorem rawShear_span_eq {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) (hτ : τ ∈ P) (m : ℕ) :
    Submodule.span F (Set.range (rawShear elem k σ τ P m)) =
      Submodule.span F (Set.range (elem m)) := by
  by_cases hm : m = k + 1
  · subst hm
    have hτ_fix : rawShear elem k σ τ P (k + 1) τ = elem (k + 1) τ := by
      rw [rawShear_succ]; exact ite_eq_left hτ
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; rw [rawShear_succ]; split_ifs
      · exact Submodule.subset_span ⟨i, rfl⟩
      · exact sub_mem (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ P
      · have hfix : rawShear elem k σ τ P (k + 1) i = elem (k + 1) i := by
          rw [rawShear_succ]; exact ite_eq_left hi
        exact hfix ▸ Submodule.subset_span ⟨i, rfl⟩
      · have hsh : rawShear elem k σ τ P (k + 1) i = elem (k + 1) i -
            (C.pairing k (elem k σ) (C.d k (elem (k + 1) i)) /
              C.pairing k (elem k σ) (C.d k (elem (k + 1) τ))) • elem (k + 1) τ := by
          rw [rawShear_succ]; exact ite_eq_right hi
        rw [show elem (k + 1) i = rawShear elem k σ τ P (k + 1) i +
            (C.pairing k (elem k σ) (C.d k (elem (k + 1) i)) /
              C.pairing k (elem k σ) (C.d k (elem (k + 1) τ))) •
              rawShear elem k σ τ P (k + 1) τ by rw [hsh, hτ_fix, sub_add_cancel]]
        exact add_mem (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩))
  · rw [rawShear_of_ne elem k σ τ P hm]

/-- Elementary collapse shear transformation `B ·_P (σ, τ)` of a graded frame `B` along an
incident pair `(σ, τ)` relative to `P ⊆ B.idx (k + 1)` containing `τ`. -/
noncomputable def collapseStep (B : GradedFrame C) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1))
    (P : Set (B.idx (k + 1))) (hτ : τ ∈ P) (hinc : frameIncidence B k σ τ ≠ 0) : GradedFrame C where
  idx := B.idx
  fintypeIdx := B.fintypeIdx
  elem := rawShear B.elem k σ τ P
  linearIndependent :=
    let _ := hinc
    rawShear_linearIndependent B.linearIndependent k σ τ P hτ

@[simp] theorem collapseStep_idx (B : GradedFrame C) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1))
    (P : Set (B.idx (k + 1))) (hτ : τ ∈ P) (hinc : frameIncidence B k σ τ ≠ 0) :
    (collapseStep B k σ τ P hτ hinc).idx = B.idx := by rfl

@[simp] theorem collapseStep_elem_of_ne (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) {m : ℕ} (hm : m ≠ k + 1) :
    (collapseStep B k σ τ P hτ hinc).elem m = B.elem m :=
  rawShear_of_ne B.elem k σ τ P hm

/-- `collapseStep` at degree `k` leaves the degree-`k` frame vectors unchanged. -/
theorem collapseStep_elem_self_deg (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) :
    (collapseStep B k σ τ P hτ hinc).elem k = B.elem k :=
  collapseStep_elem_of_ne B k σ τ P hτ hinc (Nat.ne_of_lt (Nat.lt_succ_self k))

@[simp] theorem collapseStep_elem_succ_of_mem (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) {i : B.idx (k + 1)} (hi : i ∈ P) :
    (collapseStep B k σ τ P hτ hinc).elem (k + 1) i = B.elem (k + 1) i := by
  change rawShear B.elem k σ τ P (k + 1) i = B.elem (k + 1) i
  rw [rawShear_succ]; exact ite_eq_left hi

@[simp] theorem collapseStep_elem_succ_of_notMem (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) {i : B.idx (k + 1)} (hi : i ∉ P) :
    (collapseStep B k σ τ P hτ hinc).elem (k + 1) i =
      B.elem (k + 1) i - (frameIncidence B k σ i / frameIncidence B k σ τ) • B.elem (k + 1) τ := by
  change rawShear B.elem k σ τ P (k + 1) i = _
  rw [rawShear_succ]; exact ite_eq_right hi

/-- `collapseStep` preserves the `F`-linear span of `B.elem m` in every degree `m`. -/
theorem span_collapseStep_eq (B : GradedFrame C) (k : ℕ) (σ : B.idx k) (τ : B.idx (k + 1))
    (P : Set (B.idx (k + 1))) (hτ : τ ∈ P) (hinc : frameIncidence B k σ τ ≠ 0) (m : ℕ) :
    Submodule.span F (Set.range ((collapseStep B k σ τ P hτ hinc).elem m)) =
      Submodule.span F (Set.range (B.elem m)) :=
  rawShear_span_eq B.elem k σ τ P hτ m

@[simp] theorem frameIncidence_collapseStep_of_mem (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) (σ' : B.idx k) {i : B.idx (k + 1)} (hi : i ∈ P) :
    frameIncidence (collapseStep B k σ τ P hτ hinc) k σ' i = frameIncidence B k σ' i := by
  change C.pairing k ((collapseStep B k σ τ P hτ hinc).elem k σ')
    (C.d k ((collapseStep B k σ τ P hτ hinc).elem (k + 1) i)) = frameIncidence B k σ' i
  rw [collapseStep_elem_self_deg, collapseStep_elem_succ_of_mem _ _ _ _ _ _ _ hi,
    frameIncidence_def]

theorem frameIncidence_collapseStep_of_notMem (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) (σ' : B.idx k) {i : B.idx (k + 1)} (hi : i ∉ P) :
    frameIncidence (collapseStep B k σ τ P hτ hinc) k σ' i =
      frameIncidence B k σ' i -
        (frameIncidence B k σ i / frameIncidence B k σ τ) * frameIncidence B k σ' τ := by
  change C.pairing k ((collapseStep B k σ τ P hτ hinc).elem k σ')
    (C.d k ((collapseStep B k σ τ P hτ hinc).elem (k + 1) i)) = _
  rw [collapseStep_elem_self_deg, collapseStep_elem_succ_of_notMem _ _ _ _ _ _ _ hi,
    map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
  rfl

/-- After collapsing `(σ, τ)` relative to `P`, `frameIncidence` between `σ` and every `i ∉ P`
vanishes. -/
@[simp] theorem frameIncidence_collapseStep_self_of_notMem (B : GradedFrame C) (k : ℕ)
    (σ : B.idx k) (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) {i : B.idx (k + 1)} (hi : i ∉ P) :
    frameIncidence (collapseStep B k σ τ P hτ hinc) k σ i = 0 := by
  rw [frameIncidence_collapseStep_of_notMem B k σ τ P hτ hinc σ hi, div_mul_cancel₀ _ hinc,
    sub_self]

theorem not_framePrec_collapseStep_self_of_notMem (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (P : Set (B.idx (k + 1))) (hτ : τ ∈ P)
    (hinc : frameIncidence B k σ τ ≠ 0) {i : B.idx (k + 1)} (hi : i ∉ P) :
    ¬ framePrec (collapseStep B k σ τ P hτ hinc) k σ i := by
  change ¬ frameIncidence (collapseStep B k σ τ P hτ hinc) k σ i ≠ 0
  rw [not_not]
  exact frameIncidence_collapseStep_self_of_notMem B k σ τ P hτ hinc hi

/-- When `σ` is free in `B` (`degree = 1`) and `P = {τ}`, `collapseStep` acts as the identity. -/
theorem collapseStep_eq_self_of_isFree (B : GradedFrame C) (k : ℕ) (σ : B.idx k)
    (τ : B.idx (k + 1)) (hinc : frameIncidence B k σ τ ≠ 0)
    (hfree : IsFree (framePrec B k) Finset.univ σ) :
    collapseStep B k σ τ {τ} (Set.mem_singleton τ) hinc = B := by
  obtain ⟨y, ⟨_, hy⟩, huniq⟩ := isFree_iff_existsUnique.mp hfree
  have hτy : τ = y := huniq τ ⟨Finset.mem_univ τ, hinc⟩
  have helem : (collapseStep B k σ τ {τ} (Set.mem_singleton τ) hinc).elem = B.elem := by
    funext m i
    by_cases hm : m = k + 1
    · subst hm
      by_cases hi : i ∈ ({τ} : Set (B.idx (k + 1)))
      · exact collapseStep_elem_succ_of_mem B k σ τ {τ} (Set.mem_singleton τ) hinc hi
      · rw [collapseStep_elem_succ_of_notMem B k σ τ {τ} (Set.mem_singleton τ) hinc hi]
        have hne : i ≠ τ := fun h ↦ hi (Set.mem_singleton_iff.mpr h)
        have hzero : frameIncidence B k σ i = 0 := by
          by_contra hnz; exact hne ((huniq i ⟨Finset.mem_univ i, hnz⟩).trans hτy.symm)
        simp [hzero]
    · rw [collapseStep_elem_of_ne B k σ τ {τ} (Set.mem_singleton τ) hinc hm]
  cases B; dsimp [collapseStep] at helem ⊢; congr

end CollapseStep

/-! ### 3. List down/up sets and sequential basis reduction -/

section StageReduction

variable {F : Type*} [Field F] {C : PairedChainComplex F}

/-- Set of first coordinates `{σ | ∃ p ∈ L, p.1 = σ}` of a pair list `L`. -/
def listDownSet {α γ : Type*} (L : List (α × γ)) : Set α := {σ | ∃ p ∈ L, p.1 = σ}

@[simp, grind =] theorem mem_listDownSet_iff {α γ : Type*} {L : List (α × γ)} {σ : α} :
    σ ∈ listDownSet L ↔ ∃ p ∈ L, p.1 = σ := by rfl

/-- Set of second coordinates `{τ | ∃ p ∈ L, p.2 = τ}` of a pair list `L`. -/
def listUpSet {α γ : Type*} (L : List (α × γ)) : Set γ := {τ | ∃ p ∈ L, p.2 = τ}

@[simp, grind =] theorem mem_listUpSet_iff {α γ : Type*} {L : List (α × γ)} {τ : γ} :
    τ ∈ listUpSet L ↔ ∃ p ∈ L, p.2 = τ := by rfl

/-- Raw sequential stage reduction used to define `reduceStage`. -/
noncomputable def rawReduceStage {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P : Set (idx (k + 1))) (steps : List (idx k × idx (k + 1))) :
    ∀ m, idx m → C.space m :=
  steps.foldl (fun e p ↦ rawShear e k p.1 p.2 P) elem

theorem rawReduceStage_linearIndependent {idx : ℕ → Type*} [∀ m, Finite (idx m)]
    {elem : ∀ m, idx m → C.space m} (hli : ∀ m, LinearIndependent F (elem m))
    (k : ℕ) (P : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))), (∀ p ∈ steps, p.2 ∈ P) →
      ∀ m, LinearIndependent F (rawReduceStage elem k P steps m)
  | [], _ => hli
  | p :: rest, hP => rawReduceStage_linearIndependent
      (rawShear_linearIndependent hli k p.1 p.2 P (hP p List.mem_cons_self))
      k P rest (fun q hq ↦ hP q (List.mem_cons_of_mem p hq))

theorem rawReduceStage_span_eq {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))), (∀ p ∈ steps, p.2 ∈ P) →
      ∀ m, Submodule.span F (Set.range (rawReduceStage elem k P steps m)) =
        Submodule.span F (Set.range (elem m))
  | [], _, _ => rfl
  | p :: rest, hP, m => by
    rw [rawReduceStage, List.foldl_cons, ← rawReduceStage,
      rawReduceStage_span_eq _ k P rest (fun q hq ↦ hP q (List.mem_cons_of_mem p hq)) m,
      rawShear_span_eq elem k p.1 p.2 P (hP p List.mem_cons_self) m]

theorem rawReduceStage_of_ne {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))) {m : ℕ}, m ≠ k + 1 →
      rawReduceStage elem k P steps m = elem m
  | [], _, _ => rfl
  | p :: rest, _, hm => by
    rw [rawReduceStage, List.foldl_cons, ← rawReduceStage,
      rawReduceStage_of_ne _ k P rest hm, rawShear_of_ne elem k p.1 p.2 P hm]

theorem rawReduceStage_succ_of_mem {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))) {i : idx (k + 1)}, i ∈ P →
      rawReduceStage elem k P steps (k + 1) i = elem (k + 1) i
  | [], _, _ => rfl
  | p :: rest, i, hi => by
    rw [rawReduceStage, List.foldl_cons, ← rawReduceStage,
      rawReduceStage_succ_of_mem _ k P rest hi, rawShear_succ]
    exact ite_eq_left hi

/-- Sequential basis reduction of `B` along `steps` holding `P ⊆ B.idx (k + 1)` invariant. -/
noncomputable def reduceStage (B : GradedFrame C) (k : ℕ) (P : Set (B.idx (k + 1)))
    (steps : List (B.idx k × B.idx (k + 1))) (hP : ∀ p ∈ steps, p.2 ∈ P)
    (hinc : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0) : GradedFrame C where
  idx := B.idx
  fintypeIdx := B.fintypeIdx
  elem := rawReduceStage B.elem k P steps
  linearIndependent :=
    let _ := hinc
    rawReduceStage_linearIndependent B.linearIndependent k P steps hP

@[simp] theorem reduceStage_idx (B : GradedFrame C) (k : ℕ) (P : Set (B.idx (k + 1)))
    (steps : List (B.idx k × B.idx (k + 1))) (hP : ∀ p ∈ steps, p.2 ∈ P)
    (hinc : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0) :
    (reduceStage B k P steps hP hinc).idx = B.idx := by rfl

theorem reduceStage_elem_of_ne (B : GradedFrame C) (k : ℕ) (P : Set (B.idx (k + 1)))
    (steps : List (B.idx k × B.idx (k + 1))) (hP : ∀ p ∈ steps, p.2 ∈ P)
    (hinc : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0) {m : ℕ} (hm : m ≠ k + 1) :
    (reduceStage B k P steps hP hinc).elem m = B.elem m :=
  rawReduceStage_of_ne B.elem k P steps hm

theorem reduceStage_elem_of_mem (B : GradedFrame C) (k : ℕ) (P : Set (B.idx (k + 1)))
    (steps : List (B.idx k × B.idx (k + 1))) (hP : ∀ p ∈ steps, p.2 ∈ P)
    (hinc : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0) {i : B.idx (k + 1)} (hi : i ∈ P) :
    (reduceStage B k P steps hP hinc).elem (k + 1) i = B.elem (k + 1) i :=
  rawReduceStage_succ_of_mem B.elem k P steps hi

theorem frameIncidence_reduceStage_of_mem (B : GradedFrame C) (k : ℕ) (P : Set (B.idx (k + 1)))
    (steps : List (B.idx k × B.idx (k + 1))) (hP : ∀ p ∈ steps, p.2 ∈ P)
    (hinc : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0) (σ : B.idx k) {i : B.idx (k + 1)}
    (hi : i ∈ P) :
    frameIncidence (reduceStage B k P steps hP hinc) k σ i = frameIncidence B k σ i := by
  change C.pairing k ((reduceStage B k P steps hP hinc).elem k σ)
    (C.d k ((reduceStage B k P steps hP hinc).elem (k + 1) i)) = frameIncidence B k σ i
  rw [reduceStage_elem_of_ne B k P steps hP hinc (Nat.ne_of_lt (Nat.lt_succ_self k)),
    reduceStage_elem_of_mem B k P steps hP hinc hi, frameIncidence_def]

theorem reduceStage_concat (B : GradedFrame C) (k : ℕ) (P : Set (B.idx (k + 1)))
    (steps : List (B.idx k × B.idx (k + 1))) (q : B.idx k × B.idx (k + 1))
    (hP : ∀ p ∈ steps ++ [q], p.2 ∈ P)
    (hinc : ∀ p ∈ steps ++ [q], frameIncidence B k p.1 p.2 ≠ 0) :
    let hP₁ : ∀ p ∈ steps, p.2 ∈ P := fun p hp ↦ hP p (List.mem_append_left [q] hp)
    let hinc₁ : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0 :=
      fun p hp ↦ hinc p (List.mem_append_left [q] hp)
    let B₁ := reduceStage B k P steps hP₁ hinc₁
    have hqP : q.2 ∈ P := hP q (List.mem_append_right steps (List.mem_singleton.mpr rfl))
    have hqinc : frameIncidence B₁ k q.1 q.2 ≠ 0 := by
      rw [frameIncidence_reduceStage_of_mem B k P steps hP₁ hinc₁ q.1 hqP]
      exact hinc q (List.mem_append_right steps (List.mem_singleton.mpr rfl))
    (reduceStage B k P (steps ++ [q]) hP hinc).elem =
      (collapseStep B₁ k q.1 q.2 P hqP hqinc).elem := by
  intro hP₁ hinc₁ B₁ hqP hqinc
  change rawReduceStage B.elem k P (steps ++ [q]) = rawShear B₁.elem k q.1 q.2 P
  simp [rawReduceStage, B₁, reduceStage]

theorem frameIncidence_reduceStage_eq_zero_of_notMem (B : GradedFrame C) (k : ℕ)
    (P : Set (B.idx (k + 1))) (steps : List (B.idx k × B.idx (k + 1)))
    (hP : ∀ p ∈ steps, p.2 ∈ P) (hinc : ∀ p ∈ steps, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : steps.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    ∀ p ∈ steps, ∀ ρ : B.idx (k + 1), ρ ∉ P →
      frameIncidence (reduceStage B k P steps hP hinc) k p.1 ρ = 0 := by
  induction steps using List.reverseRecOn with
  | nil => intro _ hp; exact False.elim (List.not_mem_nil hp)
  | append_singleton init q ih =>
    have hP₁ : ∀ p ∈ init, p.2 ∈ P := fun p hp ↦ hP p (List.mem_append_left [q] hp)
    have hinc₁ : ∀ p ∈ init, frameIncidence B k p.1 p.2 ≠ 0 :=
      fun p hp ↦ hinc p (List.mem_append_left [q] hp)
    obtain ⟨hpw₁, _, hcross⟩ := List.pairwise_append.mp hpw
    let B₁ := reduceStage B k P init hP₁ hinc₁
    have hqP : q.2 ∈ P := hP q (List.mem_append_right init (List.mem_singleton.mpr rfl))
    have hqinc : frameIncidence B₁ k q.1 q.2 ≠ 0 := by
      rw [frameIncidence_reduceStage_of_mem B k P init hP₁ hinc₁ q.1 hqP]
      exact hinc q (List.mem_append_right init (List.mem_singleton.mpr rfl))
    have hcon := reduceStage_concat B k P init q hP hinc
    intro p hp ρ hρ
    change C.pairing k ((reduceStage B k P (init ++ [q]) hP hinc).elem k p.1)
      (C.d k ((reduceStage B k P (init ++ [q]) hP hinc).elem (k + 1) ρ)) = 0
    rw [hcon]
    change frameIncidence (collapseStep B₁ k q.1 q.2 P hqP hqinc) k p.1 ρ = 0
    rcases List.mem_append.mp hp with hp_init | hp_q
    · rw [frameIncidence_collapseStep_of_notMem B₁ k q.1 q.2 P hqP hqinc p.1 hρ,
        ih hP₁ hinc₁ hpw₁ p hp_init ρ hρ,
        frameIncidence_reduceStage_of_mem B k P init hP₁ hinc₁ p.1 hqP]
      have hnot := hcross p hp_init q (List.mem_singleton.mpr rfl)
      rw [framePrec_iff, not_not] at hnot; simp [hnot]
    · obtain rfl : p = q := List.mem_singleton.mp hp_q
      exact frameIncidence_collapseStep_self_of_notMem B₁ k p.1 p.2 P hqP hqinc hρ

/-- Sequential basis reduction `B · L` along `L` holding `listUpSet L` fixed. -/
noncomputable def reduceAlongList (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0) :
    GradedFrame C :=
  reduceStage B k (listUpSet L) L (fun p hp ↦ mem_listUpSet_iff.mpr ⟨p, hp, rfl⟩) hinc

theorem reduceAlongList_def (B : GradedFrame C) (k : ℕ) (L : List (B.idx k × B.idx (k + 1)))
    (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0) :
    reduceAlongList B k L hinc =
      reduceStage B k (listUpSet L) L (fun p hp ↦ mem_listUpSet_iff.mpr ⟨p, hp, rfl⟩) hinc :=
  by rfl

@[simp] theorem reduceAlongList_idx (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0) :
    (reduceAlongList B k L hinc).idx = B.idx := by rfl

/-- `reduceAlongList` preserves the `F`-linear span of `B.elem m` in every degree `m`. -/
theorem span_reduceAlongList_eq (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (m : ℕ) :
    Submodule.span F (Set.range ((reduceAlongList B k L hinc).elem m)) =
      Submodule.span F (Set.range (B.elem m)) :=
  rawReduceStage_span_eq B.elem k (listUpSet L) L
    (fun p hp ↦ mem_listUpSet_iff.mpr ⟨p, hp, rfl⟩) m

/-- `reduceAlongList` leaves `B.elem m` unchanged for every `m ≠ k + 1` (notably `m = k`). -/
@[simp] theorem reduceAlongList_elem_of_ne (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    {m : ℕ} (hm : m ≠ k + 1) : (reduceAlongList B k L hinc).elem m = B.elem m :=
  reduceStage_elem_of_ne B k (listUpSet L) L
    (fun p hp ↦ mem_listUpSet_iff.mpr ⟨p, hp, rfl⟩) hinc hm

/-- `reduceAlongList` at degree `k` leaves the degree-`k` frame vectors unchanged. -/
theorem reduceAlongList_elem_self_deg (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0) :
    (reduceAlongList B k L hinc).elem k = B.elem k :=
  reduceAlongList_elem_of_ne B k L hinc (Nat.ne_of_lt (Nat.lt_succ_self k))

/-- `reduceAlongList` leaves every upward-matched element `τ ∈ listUpSet L` unchanged. -/
theorem reduceAlongList_elem_of_mem (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    {τ : B.idx (k + 1)} (hτ : τ ∈ listUpSet L) :
    (reduceAlongList B k L hinc).elem (k + 1) τ = B.elem (k + 1) τ :=
  reduceStage_elem_of_mem B k (listUpSet L) L
    (fun p hp ↦ mem_listUpSet_iff.mpr ⟨p, hp, rfl⟩) hinc hτ

@[simp] theorem frameIncidence_reduceAlongList_of_mem (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (σ : B.idx k) {τ : B.idx (k + 1)} (hτ : τ ∈ listUpSet L) :
    frameIncidence (reduceAlongList B k L hinc) k σ τ = frameIncidence B k σ τ :=
  frameIncidence_reduceStage_of_mem B k (listUpSet L) L
    (fun p hp ↦ mem_listUpSet_iff.mpr ⟨p, hp, rfl⟩) hinc σ hτ

/-- `reduceAlongList` preserves homogeneous matchings, topological orderings, and acyclicity. -/
theorem isHomogeneousMatching_reduceAlongList {B : GradedFrame C} {k : ℕ}
    {M : Finset (B.idx k × B.idx (k + 1))} {L : List (B.idx k × B.idx (k + 1))}
    (hLM : ∀ p, p ∈ L ↔ p ∈ M) (hM : IsHomogeneousMatching (fun m ↦ framePrec B m) k M)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    let hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0 :=
      fun p hp ↦ framePrec_iff.mp (hM.rel ((hLM p).mp hp))
    let B' := reduceAlongList B k L hinc
    IsHomogeneousMatching (fun m ↦ framePrec B' m) k M ∧
      L.Pairwise (fun p q ↦ ¬ framePrec B' k p.1 q.2) ∧
      IsAcyclic (framePrec B' k) M := by
  intro hinc B'
  have hpw' : L.Pairwise (fun p q ↦ ¬ framePrec B' k p.1 q.2) := by
    rw [List.pairwise_iff_getElem] at hpw ⊢
    intro i j hi hj hij
    have hτ : L[j].2 ∈ listUpSet L := ⟨L[j], List.getElem_mem hj, rfl⟩
    change ¬ frameIncidence B' k L[i].1 L[j].2 ≠ 0
    rw [not_not, frameIncidence_reduceAlongList_of_mem B k L hinc L[i].1 hτ]
    simpa [framePrec_iff] using hpw i j hi hj hij
  obtain ⟨hM_rel, hM_fst, hM_snd⟩ := isHomogeneousMatching_iff.mp hM
  refine ⟨isHomogeneousMatching_iff.mpr ⟨fun p hp ↦ ?_, hM_fst, hM_snd⟩, hpw',
    isAcyclic_of_exists_list hLM hpw'⟩
  have hτ : p.2 ∈ listUpSet L := ⟨p, (hLM p).mpr hp, rfl⟩
  change frameIncidence B' k p.1 p.2 ≠ 0
  rw [frameIncidence_reduceAlongList_of_mem B k L hinc p.1 hτ]
  exact framePrec_iff.mp (hM_rel p hp)

/-- Matched-to-critical vanishing theorem: in `B' = reduceAlongList B k L hinc`,
`frameIncidence B' k p.1 ρ = 0` for every matched `p ∈ L` and critical `ρ ∉ listUpSet L`. -/
theorem frameIncidence_reduceAlongList_eq_zero_of_notMem {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    {p : B.idx k × B.idx (k + 1)} (hp : p ∈ L) {ρ : B.idx (k + 1)} (hρ : ρ ∉ listUpSet L) :
    frameIncidence (reduceAlongList B k L hinc) k p.1 ρ = 0 :=
  frameIncidence_reduceStage_eq_zero_of_notMem B k (listUpSet L) L
    (fun q hq ↦ mem_listUpSet_iff.mpr ⟨q, hq, rfl⟩) hinc hpw p hp ρ hρ

@[simp] theorem reduceAlongList_singleton_elem (B : GradedFrame C) (k : ℕ)
    (p : B.idx k × B.idx (k + 1)) (hinc : ∀ q ∈ [p], frameIncidence B k q.1 q.2 ≠ 0) :
    (reduceAlongList B k [p] hinc).elem =
      (collapseStep B k p.1 p.2 (listUpSet [p]) ⟨p, List.mem_singleton_self p, rfl⟩
        (hinc p (List.mem_singleton_self p))).elem := by
  change rawReduceStage B.elem k (listUpSet [p]) [p] = rawShear B.elem k p.1 p.2 (listUpSet [p])
  simp [rawReduceStage]

end StageReduction

end DiscreteMorse
