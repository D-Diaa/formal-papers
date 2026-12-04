module

public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import PaperLib.LinearAlgebra.TensorProduct.OverlappedTraceNorm
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# Tucker Manifold Tangent Space and Orthogonal Projection

This module develops the tangent space geometry and orthogonal projection of fixed multilinear-rank
Tucker tensor decompositions inside `namespace Matrix`: single-mode core-preserving factor
replacement (`Matrix.singleModeCoreReplace`, `Matrix.singleModeTangentMap`), the horizontal gauge
orthogonality submodule (`Matrix.orthoFactorSubmodule`), the core and modewise tangent subspaces
(`Matrix.tuckerCoreSubspace`, `Matrix.tuckerModeTangentSubspace`, `Matrix.tuckerTangentSubspace`),
the `2r` unfolding rank bound (`Matrix.rank_modeUnfold_mem_tuckerTangentSubspace_le`), pairwise
Frobenius orthogonality and Pythagorean identities, the Euclidean orthogonal projection
(`Matrix.tuckerTangentProj`) with variational optimality and the closed-form Koch–Lubich projection
formula when mode unfoldings of the core have invertible Gram matrices, and concrete `Fin 2 × Fin 2`
positive and negative witnesses.

## Main declarations

* `Matrix.singleModeCoreReplace`, `Matrix.singleModeTangentMap`,
  `Matrix.modeUnfold_singleModeCoreReplace_self`, `Matrix.modeUnfold_singleModeCoreReplace_ne`:
  linear single-mode factor perturbation map with mode-$k$ unfolding factorizations.
* `Matrix.orthoFactorSubmodule`, `Matrix.tuckerCoreSubspace`, `Matrix.tuckerModeTangentSubspace`,
  `Matrix.tuckerTangentSubspace`, `Matrix.mem_tuckerTangentSubspace_iff`: horizontal gauge
  orthogonality submodule and canonical decomposition of the Tucker tangent space.
* `Matrix.rank_modeUnfold_mem_tuckerTangentSubspace_le`: universal `2 * r k` mode-unfolding rank
  bound for tangent vectors over commutative semirings satisfying `StrongRankCondition`.
* `Matrix.frobeniusInner_multilinearContract_singleModeCoreReplace_eq_zero`,
  `Matrix.frobeniusInner_singleModeCoreReplace_eq_zero_of_ne`,
  `Matrix.sq_frobeniusNorm_mem_tuckerTangentSubspace`: pairwise Frobenius orthogonality and
  Pythagorean norm identity across core and mode-tangent components.
* `Matrix.tuckerTangentProj`, `Matrix.frobeniusNorm_sub_tuckerTangentProj_le`,
  `Matrix.tuckerTangentProj_eq_sum_of_gram_invertible`: orthogonal projection onto the Tucker
  tangent space, best-approximation optimality, and closed-form projection under invertible core
  Gram matrices.
* `Matrix.exists_tuckerCoreSubspace_lt_tuckerTangentSubspace_fin_two`,
  `Matrix.exists_not_mem_tuckerTangentSubspace_fin_two`: concrete `2 × 2` strict containment and
  projection-residual improvement witnesses.
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Single-mode tangent replacement and unfolding factorizations -/

section SingleModeReplacement

section CommSemiring
variable {d : ℕ} {n r : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- Single-mode tangent replacement: evaluates the multilinear contraction of `T.core` against
mode factors `T.factors` with mode `k` replaced by `W`. -/
def singleModeCoreReplace (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) : ((j : Fin d) → Fin (n j)) → R :=
  multilinearContract (Function.update T.factors k W) T.core

/-- Definitional expansion of `Matrix.singleModeCoreReplace`. -/
theorem singleModeCoreReplace_def (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeCoreReplace T k W = multilinearContract (Function.update T.factors k W) T.core := by
  rfl

/-- Coordinate evaluation of `Matrix.singleModeCoreReplace`. -/
@[simp, grind =]
theorem singleModeCoreReplace_apply (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) (i : (j : Fin d) → Fin (n j)) :
    singleModeCoreReplace T k W i =
      ∑ idx : (j : Fin d) → Fin (r j),
        (∏ j : Fin d, Function.update T.factors k W j (i j) (idx j)) * T.core idx := by
  rw [singleModeCoreReplace_def, multilinearContract_apply]

private lemma prod_update_factors_eq (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) (i : (j : Fin d) → Fin (n j))
    (idx : (j : Fin d) → Fin (r j)) :
    (∏ j : Fin d, Function.update T.factors k W j (i j) (idx j)) =
      W (i k) (idx k) * ∏ j ∈ Finset.univ.erase k, T.factors j (i j) (idx j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  exact congrArg (W (i k) (idx k) * ·)
    (Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Replacing mode `k` factor by `0` gives the zero tensor. -/
@[simp, grind =]
theorem singleModeCoreReplace_zero (T : TuckerDecomp d n r R) (k : Fin d) :
    singleModeCoreReplace T k 0 = 0 := by
  ext i; simp [singleModeCoreReplace_apply, prod_update_factors_eq]

/-- `Matrix.singleModeCoreReplace` is additive in the mode-`k` replacement matrix. -/
theorem singleModeCoreReplace_add (T : TuckerDecomp d n r R) (k : Fin d)
    (W₁ W₂ : Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeCoreReplace T k (W₁ + W₂) =
      singleModeCoreReplace T k W₁ + singleModeCoreReplace T k W₂ := by
  ext i
  simp only [singleModeCoreReplace_apply, prod_update_factors_eq, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib, Pi.add_apply]

/-- `Matrix.singleModeCoreReplace` commutes with scalar multiplication on the replacement matrix. -/
theorem singleModeCoreReplace_smul (T : TuckerDecomp d n r R) (k : Fin d) (c : R)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeCoreReplace T k (c • W) = c • singleModeCoreReplace T k W := by
  ext i
  simp only [singleModeCoreReplace_apply, prod_update_factors_eq, Matrix.smul_apply, smul_eq_mul,
    Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Replacing mode `k` by `T.factors k` recovers `T.eval`. -/
@[simp, grind =]
theorem singleModeCoreReplace_factors_self (T : TuckerDecomp d n r R) (k : Fin d) :
    singleModeCoreReplace T k (T.factors k) = T.eval := by
  rw [singleModeCoreReplace_def, Function.update_eq_self, TuckerDecomp.eval_def]

/-- Bundled `R`-linear map sending a mode-`k` replacement matrix `W` to
`singleModeCoreReplace T k W`. -/
def singleModeTangentMap (T : TuckerDecomp d n r R) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) R →ₗ[R] (((j : Fin d) → Fin (n j)) → R) where
  toFun := singleModeCoreReplace T k
  map_add' := singleModeCoreReplace_add T k
  map_smul' := singleModeCoreReplace_smul T k

/-- Definitional expansion of `Matrix.singleModeTangentMap`. -/
theorem singleModeTangentMap_def (T : TuckerDecomp d n r R) (k : Fin d) :
    singleModeTangentMap T k =
      { toFun := singleModeCoreReplace T k, map_add' := singleModeCoreReplace_add T k,
        map_smul' := singleModeCoreReplace_smul T k } := by rfl

/-- Evaluation of `Matrix.singleModeTangentMap`. -/
@[simp, grind =]
theorem singleModeTangentMap_apply (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeTangentMap T k W = singleModeCoreReplace T k W := by rfl

/-- `Matrix.singleModeCoreReplace` commutes with finite sums in the replacement matrix. -/
theorem singleModeCoreReplace_sum {α : Type*} (s : Finset α) (T : TuckerDecomp d n r R)
    (k : Fin d) (W : α → Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeCoreReplace T k (∑ a ∈ s, W a) = ∑ a ∈ s, singleModeCoreReplace T k (W a) :=
  map_sum (singleModeTangentMap T k) W s

/-- Mode-`k` unfolding of `singleModeCoreReplace T k W` replaces the left factor `T.factors k` by
`W` while keeping the complementary Kronecker factor `modeKronOp (fun j ↦ T.factors j.1)`. -/
theorem modeUnfold_singleModeCoreReplace_self (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) :
    modeUnfold k (singleModeCoreReplace T k W) =
      W * modeUnfold k T.core *
        (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1))ᵀ := by
  rw [singleModeCoreReplace_def, modeUnfold_multilinearContract, Function.update_self,
    show (fun j : {j : Fin d // j ≠ k} ↦ Function.update T.factors k W j.1) =
      fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1 from
        funext fun j ↦ Function.update_of_ne j.2 W T.factors]

/-- Mode-`k` unfolding of `singleModeCoreReplace T j W` for `j ≠ k` retains `T.factors k` as its
left matrix factor. -/
theorem modeUnfold_singleModeCoreReplace_ne (T : TuckerDecomp d n r R) {j k : Fin d}
    (hjk : j ≠ k) (W : Matrix (Fin (n j)) (Fin (r j)) R) :
    modeUnfold k (singleModeCoreReplace T j W) =
      T.factors k * modeUnfold k T.core *
        (modeKronOp (fun m : {m : Fin d // m ≠ k} ↦
          Function.update T.factors j W m.1))ᵀ := by
  rw [singleModeCoreReplace_def, modeUnfold_multilinearContract, Function.update_of_ne hjk.symm]

end CommSemiring

section CommRing
variable {d : ℕ} {n r : Fin d → ℕ} {R : Type*} [CommRing R]

/-- `Matrix.singleModeCoreReplace` commutes with negation in the replacement matrix. -/
@[simp, grind =]
theorem singleModeCoreReplace_neg (T : TuckerDecomp d n r R) (k : Fin d)
    (W : Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeCoreReplace T k (-W) = -singleModeCoreReplace T k W :=
  map_neg (singleModeTangentMap T k) W

/-- `Matrix.singleModeCoreReplace` commutes with subtraction in the replacement matrix. -/
theorem singleModeCoreReplace_sub (T : TuckerDecomp d n r R) (k : Fin d)
    (W₁ W₂ : Matrix (Fin (n k)) (Fin (r k)) R) :
    singleModeCoreReplace T k (W₁ - W₂) =
      singleModeCoreReplace T k W₁ - singleModeCoreReplace T k W₂ :=
  map_sub (singleModeTangentMap T k) W₁ W₂

end CommRing

end SingleModeReplacement

/-! ### 2. Orthogonal-factor submodule and Tucker tangent subspace -/

section TangentSubspace

section OrthoFactor
variable {ι κ R : Type*} [Fintype ι] [CommSemiring R]

/-- Horizontal gauge submodule `{ W : Matrix ι κ R | Wᵀ * U = 0 }` of matrices whose columns are
orthogonal to the columns of `U`. -/
def orthoFactorSubmodule (U : Matrix ι κ R) : Submodule R (Matrix ι κ R) where
  carrier := { W | Wᵀ * U = 0 }
  zero_mem' := by simp
  add_mem' {W₁ W₂} h₁ h₂ := by
    change W₁ᵀ * U = 0 at h₁; change W₂ᵀ * U = 0 at h₂; change (W₁ + W₂)ᵀ * U = 0
    rw [Matrix.transpose_add, Matrix.add_mul, h₁, h₂, add_zero]
  smul_mem' c {W} h := by
    change Wᵀ * U = 0 at h; change (c • W)ᵀ * U = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, h, smul_zero]

/-- Definitional expansion of `Matrix.orthoFactorSubmodule`. -/
theorem orthoFactorSubmodule_def (U : Matrix ι κ R) :
    orthoFactorSubmodule U =
      { carrier := { W | Wᵀ * U = 0 }
        zero_mem' := by simp
        add_mem' := fun {W₁ W₂} h₁ h₂ ↦ by
          change W₁ᵀ * U = 0 at h₁; change W₂ᵀ * U = 0 at h₂; change (W₁ + W₂)ᵀ * U = 0
          rw [Matrix.transpose_add, Matrix.add_mul, h₁, h₂, add_zero]
        smul_mem' := fun c {W} h ↦ by
          change Wᵀ * U = 0 at h; change (c • W)ᵀ * U = 0
          rw [Matrix.transpose_smul, Matrix.smul_mul, h, smul_zero] } := by ext W; rfl

/-- Membership characterization for `Matrix.orthoFactorSubmodule`: `W ∈ orthoFactorSubmodule U` if
and only if `Wᵀ * U = 0`. -/
@[simp, grind =]
theorem mem_orthoFactorSubmodule_iff {U W : Matrix ι κ R} :
    W ∈ orthoFactorSubmodule U ↔ Wᵀ * U = 0 := by rfl

end OrthoFactor

section Subspaces
variable {d : ℕ} {n r : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- Core variation subspace `LinearMap.range (multilinearContractLinearMap T.factors)` inside the
Tucker tangent space at `T`. -/
def tuckerCoreSubspace (T : TuckerDecomp d n r R) :
    Submodule R (((j : Fin d) → Fin (n j)) → R) :=
  LinearMap.range (multilinearContractLinearMap T.factors)

/-- Definitional expansion of `Matrix.tuckerCoreSubspace`. -/
theorem tuckerCoreSubspace_def (T : TuckerDecomp d n r R) :
    tuckerCoreSubspace T = LinearMap.range (multilinearContractLinearMap T.factors) := by rfl

/-- Every core contraction `multilinearContract T.factors D` belongs to `tuckerCoreSubspace T`. -/
theorem multilinearContract_mem_tuckerCoreSubspace (T : TuckerDecomp d n r R)
    (D : ((j : Fin d) → Fin (r j)) → R) :
    multilinearContract T.factors D ∈ tuckerCoreSubspace T := by
  rw [tuckerCoreSubspace_def]; exact ⟨D, multilinearContractLinearMap_apply T.factors D⟩

/-- Membership characterization for `Matrix.tuckerCoreSubspace`. -/
theorem mem_tuckerCoreSubspace_iff (T : TuckerDecomp d n r R)
    {X : ((j : Fin d) → Fin (n j)) → R} :
    X ∈ tuckerCoreSubspace T ↔
      ∃ D : ((j : Fin d) → Fin (r j)) → R, X = multilinearContract T.factors D := by
  rw [tuckerCoreSubspace_def, LinearMap.mem_range]
  exact ⟨fun ⟨D, hD⟩ ↦ ⟨D, hD.symm.trans (multilinearContractLinearMap_apply T.factors D)⟩,
    fun ⟨D, hD⟩ ↦ ⟨D, (multilinearContractLinearMap_apply T.factors D).trans hD.symm⟩⟩

/-- Mode-`k` horizontal factor-variation subspace `(orthoFactorSubmodule (T.factors k)).map
(singleModeTangentMap T k)`. -/
def tuckerModeTangentSubspace (T : TuckerDecomp d n r R) (k : Fin d) :
    Submodule R (((j : Fin d) → Fin (n j)) → R) :=
  (orthoFactorSubmodule (T.factors k)).map (singleModeTangentMap T k)

/-- Definitional expansion of `Matrix.tuckerModeTangentSubspace`. -/
theorem tuckerModeTangentSubspace_def (T : TuckerDecomp d n r R) (k : Fin d) :
    tuckerModeTangentSubspace T k =
      (orthoFactorSubmodule (T.factors k)).map (singleModeTangentMap T k) := by rfl

/-- Any mode-`k` replacement `singleModeCoreReplace T k W` with `Wᵀ * T.factors k = 0` belongs to
`tuckerModeTangentSubspace T k`. -/
theorem singleModeCoreReplace_mem_tuckerModeTangentSubspace (T : TuckerDecomp d n r R) {k : Fin d}
    {W : Matrix (Fin (n k)) (Fin (r k)) R} (hW : Wᵀ * T.factors k = 0) :
    singleModeCoreReplace T k W ∈ tuckerModeTangentSubspace T k := by
  rw [tuckerModeTangentSubspace_def]
  exact ⟨W, mem_orthoFactorSubmodule_iff.mpr hW, singleModeTangentMap_apply T k W⟩

/-- Membership characterization for `Matrix.tuckerModeTangentSubspace`. -/
theorem mem_tuckerModeTangentSubspace_iff (T : TuckerDecomp d n r R) (k : Fin d)
    {X : ((j : Fin d) → Fin (n j)) → R} :
    X ∈ tuckerModeTangentSubspace T k ↔
      ∃ W : Matrix (Fin (n k)) (Fin (r k)) R,
        Wᵀ * T.factors k = 0 ∧ X = singleModeCoreReplace T k W := by
  rw [tuckerModeTangentSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨W, hW, h⟩ ↦ ⟨W, mem_orthoFactorSubmodule_iff.mp hW,
      h.symm.trans (singleModeTangentMap_apply T k W)⟩,
    fun ⟨W, hW, h⟩ ↦ ⟨W, mem_orthoFactorSubmodule_iff.mpr hW,
      (singleModeTangentMap_apply T k W).trans h.symm⟩⟩

/-- Tangent space to the Tucker manifold at `T`, defined as the internal sum of the core subspace
and all modewise horizontal tangent subspaces. -/
def tuckerTangentSubspace (T : TuckerDecomp d n r R) :
    Submodule R (((j : Fin d) → Fin (n j)) → R) :=
  tuckerCoreSubspace T ⊔ ⨆ k : Fin d, tuckerModeTangentSubspace T k

/-- Definitional expansion of `Matrix.tuckerTangentSubspace`. -/
theorem tuckerTangentSubspace_def (T : TuckerDecomp d n r R) :
    tuckerTangentSubspace T =
      tuckerCoreSubspace T ⊔ ⨆ k : Fin d, tuckerModeTangentSubspace T k := by rfl

/-- The core subspace is contained in `Matrix.tuckerTangentSubspace`. -/
theorem tuckerCoreSubspace_le_tuckerTangentSubspace (T : TuckerDecomp d n r R) :
    tuckerCoreSubspace T ≤ tuckerTangentSubspace T := by
  rw [tuckerTangentSubspace_def]; exact le_sup_left

/-- Every mode-`k` tangent subspace is contained in `Matrix.tuckerTangentSubspace`. -/
theorem tuckerModeTangentSubspace_le_tuckerTangentSubspace (T : TuckerDecomp d n r R) (k : Fin d) :
    tuckerModeTangentSubspace T k ≤ tuckerTangentSubspace T := by
  rw [tuckerTangentSubspace_def]
  exact (le_iSup (tuckerModeTangentSubspace T) k).trans le_sup_right

/-- The base point `T.eval` belongs to `Matrix.tuckerTangentSubspace T`. -/
theorem eval_mem_tuckerTangentSubspace (T : TuckerDecomp d n r R) :
    T.eval ∈ tuckerTangentSubspace T := by
  rw [TuckerDecomp.eval_def]
  exact tuckerCoreSubspace_le_tuckerTangentSubspace T
    (multilinearContract_mem_tuckerCoreSubspace T T.core)

/-- Full canonical parameterization of elements of `Matrix.tuckerTangentSubspace T` as sums
`multilinearContract T.factors D + ∑ k, singleModeCoreReplace T k (W k)` with `(W k)ᵀ * T.factors k
= 0` for every mode `k`. -/
theorem mem_tuckerTangentSubspace_iff (T : TuckerDecomp d n r R)
    {X : ((j : Fin d) → Fin (n j)) → R} :
    X ∈ tuckerTangentSubspace T ↔
      ∃ (D : ((j : Fin d) → Fin (r j)) → R)
        (W : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) R),
        (∀ k : Fin d, (W k)ᵀ * T.factors k = 0) ∧
          X = multilinearContract T.factors D + ∑ k : Fin d, singleModeCoreReplace T k (W k) := by
  constructor
  · intro hX
    rw [tuckerTangentSubspace_def, Submodule.mem_sup] at hX
    rcases hX with ⟨x, hx, y, hy, rfl⟩
    obtain ⟨D, rfl⟩ := (mem_tuckerCoreSubspace_iff T).mp hx
    let S : Submodule R (((j : Fin d) → Fin (n j)) → R) :=
      { carrier := { z | ∃ W : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) R,
            (∀ k : Fin d, (W k)ᵀ * T.factors k = 0) ∧
              z = ∑ k : Fin d, singleModeCoreReplace T k (W k) }
        zero_mem' := ⟨0, fun k ↦ by simp, by simp⟩
        add_mem' := fun {a b} ⟨W₁, hW₁, ha⟩ ⟨W₂, hW₂, hb⟩ ↦
          ⟨W₁ + W₂, fun k ↦ by simp [Matrix.add_mul, hW₁ k, hW₂ k], by
            simp only [ha, hb, Pi.add_apply, singleModeCoreReplace_add, Finset.sum_add_distrib]⟩
        smul_mem' := fun c {a} ⟨W, hW, ha⟩ ↦
          ⟨c • W, fun k ↦ by simp [Matrix.smul_mul, hW k], by
            simp only [ha, Pi.smul_apply, singleModeCoreReplace_smul, Finset.smul_sum]⟩ }
    have hsup : (⨆ k : Fin d, tuckerModeTangentSubspace T k) ≤ S := by
      refine iSup_le fun k z hz ↦ ?_
      obtain ⟨W₀, hW₀, rfl⟩ := (mem_tuckerModeTangentSubspace_iff T k).mp hz
      let W : (j : Fin d) → Matrix (Fin (n j)) (Fin (r j)) R :=
        fun j ↦ if h : j = k then h ▸ W₀ else 0
      refine ⟨W, fun j ↦ ?_, ?_⟩
      · by_cases hj : j = k
        · subst hj; simpa [W] using hW₀
        · simp [W, hj]
      · rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [W, hj])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [W]
    obtain ⟨W, hW, rfl⟩ := hsup hy
    exact ⟨D, W, hW, rfl⟩
  · rintro ⟨D, W, hW, rfl⟩
    refine Submodule.add_mem _ (tuckerCoreSubspace_le_tuckerTangentSubspace T
      (multilinearContract_mem_tuckerCoreSubspace T D)) ?_
    exact Submodule.sum_mem _ fun k _ ↦ tuckerModeTangentSubspace_le_tuckerTangentSubspace T k
      (singleModeCoreReplace_mem_tuckerModeTangentSubspace T (hW k))

end Subspaces

end TangentSubspace

/-! ### 3. Mode-unfolding rank bound (`≤ 2 * r k`) -/

section RankBound

private lemma modeUnfold_add {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Add R] (k : Fin d)
    (A B : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (A + B) = modeUnfold k A + modeUnfold k B := by ext i rest; simp

private lemma modeUnfold_sub {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Sub R] (k : Fin d)
    (A B : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (A - B) = modeUnfold k A - modeUnfold k B := by ext i rest; simp

private lemma modeUnfold_sum {α : Type*} {d : ℕ} {n : Fin d → ℕ} {R : Type*} [AddCommMonoid R]
    (s : Finset α) (k : Fin d) (A : α → ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (∑ a ∈ s, A a) = ∑ a ∈ s, modeUnfold k (A a) := by
  ext i rest; simp only [modeUnfold_apply, Matrix.sum_apply, Finset.sum_apply]

private lemma rank_mul_add_mul_le {m r₀ : ℕ} {β R : Type*} [Fintype β] [CommSemiring R]
    [StrongRankCondition R] (F₁ F₂ : Matrix (Fin m) (Fin r₀) R)
    (M₁ M₂ : Matrix (Fin r₀) β R) :
    (F₁ * M₁ + F₂ * M₂).rank ≤ 2 * r₀ := by
  let L : Matrix (Fin m) (Fin (r₀ + r₀)) R := concatCols F₁ F₂
  let B : Matrix (Fin (r₀ + r₀)) β R := Matrix.of fun t c ↦
    if h : t.1 < r₀ then M₁ ⟨t.1, h⟩ c else M₂ ⟨t.1 - r₀, by have := t.2; omega⟩ c
  have hfac : F₁ * M₁ + F₂ * M₂ = L * B := by
    ext i c
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [L, B, t.isLt]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        dsimp only [L, B]; rw [concatCols_apply_ge F₁ F₂ i (Nat.le_add_right r₀ t.1)]; simp
  rw [hfac]
  exact (Matrix.rank_mul_le_left L B).trans
    (by simpa only [Fintype.card_fin, two_mul] using L.rank_le_card_width)

/-- **Tangent-vector unfolding rank bound**: every element `X ∈ tuckerTangentSubspace T` has
mode-`k` unfolding matrix rank at most `2 * r k` over any commutative semiring satisfying
`StrongRankCondition`. -/
theorem rank_modeUnfold_mem_tuckerTangentSubspace_le {d : ℕ} {n r : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StrongRankCondition R] {T : TuckerDecomp d n r R}
    {X : ((j : Fin d) → Fin (n j)) → R} (hX : X ∈ tuckerTangentSubspace T) (k : Fin d) :
    (modeUnfold k X).rank ≤ 2 * r k := by
  obtain ⟨D, W, _, rfl⟩ := (mem_tuckerTangentSubspace_iff T).mp hX
  let K_D := modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1)
  let M_core : Matrix (Fin (r k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R :=
    modeUnfold k D * K_Dᵀ
  let M_mode : Fin d → Matrix (Fin (r k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R :=
    fun j ↦ modeUnfold k T.core *
      (modeKronOp (fun m : {m : Fin d // m ≠ k} ↦ Function.update T.factors j (W j) m.1))ᵀ
  let M₁ := M_core + ∑ j ∈ Finset.univ.erase k, M_mode j
  let M₂ := modeUnfold k T.core * K_Dᵀ
  have hunf : modeUnfold k (multilinearContract T.factors D +
        ∑ j : Fin d, singleModeCoreReplace T j (W j)) = T.factors k * M₁ + W k * M₂ := by
    rw [modeUnfold_add, modeUnfold_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← add_assoc, add_right_comm, modeUnfold_multilinearContract,
      modeUnfold_singleModeCoreReplace_self, Matrix.mul_assoc, Matrix.mul_assoc (W k)]
    congr 1; rw [Matrix.mul_add, Matrix.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [modeUnfold_singleModeCoreReplace_ne T (Finset.ne_of_mem_erase hj), Matrix.mul_assoc]
  rw [hunf]; exact rank_mul_add_mul_le (T.factors k) (W k) M₁ M₂

end RankBound

/-! ### 4. Pairwise Frobenius orthogonality and Pythagorean identity -/

section Orthogonality

private lemma frobeniusInner_eq_trace_transpose_mul_modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A B : ((j : Fin d) → Fin (n j)) → ℝ) :
    frobeniusInner A B = ((modeUnfold k A)ᵀ * modeUnfold k B).trace := by
  rw [← frobeniusInner_modeUnfold k A B, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Every core-variation tensor `multilinearContract T.factors D` is Frobenius-orthogonal to
`singleModeCoreReplace T k W` whenever `Wᵀ * T.factors k = 0`. -/
theorem frobeniusInner_multilinearContract_singleModeCoreReplace_eq_zero {d : ℕ} {n r : Fin d → ℕ}
    (T : TuckerDecomp d n r ℝ) (D : ((j : Fin d) → Fin (r j)) → ℝ) {k : Fin d}
    {W : Matrix (Fin (n k)) (Fin (r k)) ℝ} (hW : Wᵀ * T.factors k = 0) :
    frobeniusInner (multilinearContract T.factors D) (singleModeCoreReplace T k W) = 0 := by
  have hTW : (T.factors k)ᵀ * W = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg transpose hW
  rw [frobeniusInner_eq_trace_transpose_mul_modeUnfold k, modeUnfold_multilinearContract,
    modeUnfold_singleModeCoreReplace_self]
  set M_A := modeUnfold k D * (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1))ᵀ
  set M_B := modeUnfold k T.core * (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1))ᵀ
  have hprod : (T.factors k * M_A)ᵀ * (W * M_B) = 0 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (T.factors k)ᵀ, hTW]
    simp
  rw [Matrix.mul_assoc (T.factors k), Matrix.mul_assoc W, hprod, Matrix.trace_zero]

/-- Single-mode tangent replacements on distinct modes `j ≠ k` are Frobenius-orthogonal whenever
`Wjᵀ * T.factors j = 0`. -/
theorem frobeniusInner_singleModeCoreReplace_eq_zero_of_ne {d : ℕ} {n r : Fin d → ℕ}
    (T : TuckerDecomp d n r ℝ) {j k : Fin d} (hjk : j ≠ k)
    {Wj : Matrix (Fin (n j)) (Fin (r j)) ℝ} (Wk : Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (hWj : Wjᵀ * T.factors j = 0) :
    frobeniusInner (singleModeCoreReplace T j Wj) (singleModeCoreReplace T k Wk) = 0 := by
  rw [frobeniusInner_eq_trace_transpose_mul_modeUnfold j, modeUnfold_singleModeCoreReplace_self,
    modeUnfold_singleModeCoreReplace_ne T hjk.symm]
  set M₁ := modeUnfold j T.core * (modeKronOp (fun m : {m : Fin d // m ≠ j} ↦ T.factors m.1))ᵀ
  set M₂ := modeUnfold j T.core *
    (modeKronOp (fun m : {m : Fin d // m ≠ j} ↦ Function.update T.factors k Wk m.1))ᵀ
  have hprod : (Wj * M₁)ᵀ * (T.factors j * M₂) = 0 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wjᵀ, hWj]; simp
  rw [Matrix.mul_assoc Wj, Matrix.mul_assoc (T.factors j), hprod, Matrix.trace_zero]

/-- **Tangent-space Pythagorean norm identity**: when `T.IsOrthogonal` and
`∀ k, (W k)ᵀ * T.factors k = 0`, the squared Frobenius norm splits orthogonally across the core
variation and all `d` mode-tangent variations. -/
theorem sq_frobeniusNorm_mem_tuckerTangentSubspace {d : ℕ} {n r : Fin d → ℕ}
    {T : TuckerDecomp d n r ℝ} (hT : T.IsOrthogonal) (D : ((j : Fin d) → Fin (r j)) → ℝ)
    {W : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hW : ∀ k : Fin d, (W k)ᵀ * T.factors k = 0) :
    frobeniusNorm
        (multilinearContract T.factors D + ∑ k : Fin d, singleModeCoreReplace T k (W k)) ^ 2 =
      frobeniusNorm D ^ 2 + ∑ k : Fin d, frobeniusNorm (singleModeCoreReplace T k (W k)) ^ 2 := by
  let X₀ := multilinearContract T.factors D
  let S := ∑ k : Fin d, singleModeCoreReplace T k (W k)
  have hcross : frobeniusInner X₀ S = 0 := by
    rw [frobeniusInner_sum_right]
    exact Finset.sum_eq_zero fun k _ ↦
      frobeniusInner_multilinearContract_singleModeCoreReplace_eq_zero T D (hW k)
  have hsplit : frobeniusNorm (X₀ + S) ^ 2 = frobeniusNorm X₀ ^ 2 + frobeniusNorm S ^ 2 := by
    rw [sq_frobeniusNorm, frobeniusInner_add_left, frobeniusInner_add_right,
      frobeniusInner_add_right, hcross, frobeniusInner_comm S X₀, hcross, ← sq_frobeniusNorm,
      ← sq_frobeniusNorm]; ring
  have hcore : frobeniusNorm X₀ ^ 2 = frobeniusNorm D ^ 2 := by
    rw [frobeniusNorm_multilinearContract_of_isOrthonormalCols hT D]
  have horth : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise fun j k ↦
      frobeniusInner (singleModeCoreReplace T j (W j)) (singleModeCoreReplace T k (W k)) = 0 :=
    fun j _ k _ hjk ↦ frobeniusInner_singleModeCoreReplace_eq_zero_of_ne T hjk (W k) (hW j)
  have hsum := sq_frobeniusNorm_sum_of_pairwise_orthogonal Finset.univ
    (fun k ↦ singleModeCoreReplace T k (W k)) horth
  simpa only [X₀, S, hcore, hsum] using hsplit

end Orthogonality

/-! ### 5. Orthogonal projection onto the Tucker tangent space -/

section TangentProjection
variable {d : ℕ} {n r : Fin d → ℕ}

private noncomputable def tuckerTangentEuclideanSubspace (T : TuckerDecomp d n r ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ((j : Fin d) → Fin (n j))) :=
  (tuckerTangentSubspace T).map tensorEuclideanEquiv.toLinearMap

private lemma mem_tuckerTangentEuclideanSubspace_iff (T : TuckerDecomp d n r ℝ)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    tensorEuclideanEquiv X ∈ tuckerTangentEuclideanSubspace T ↔ X ∈ tuckerTangentSubspace T := by
  rw [tuckerTangentEuclideanSubspace, Submodule.mem_map]
  exact ⟨fun ⟨Y, hY, hYX⟩ ↦ tensorEuclideanEquiv.injective hYX ▸ hY, fun hX ↦ ⟨X, hX, rfl⟩⟩

/-- Orthogonal projection of a real `d`-way tensor onto `Matrix.tuckerTangentSubspace T` with
respect to the Frobenius inner product, implemented via `Submodule.starProjection` across
`Matrix.tensorEuclideanEquiv`. -/
noncomputable def tuckerTangentProj (T : TuckerDecomp d n r ℝ) :
    (((j : Fin d) → Fin (n j)) → ℝ) →ₗ[ℝ] (((j : Fin d) → Fin (n j)) → ℝ) :=
  tensorEuclideanEquiv.symm.toLinearMap.comp
    (((tuckerTangentSubspace T).map
        tensorEuclideanEquiv.toLinearMap).starProjection.toLinearMap.comp
      tensorEuclideanEquiv.toLinearMap)

/-- Definitional expansion of `Matrix.tuckerTangentProj`. -/
theorem tuckerTangentProj_def (T : TuckerDecomp d n r ℝ) :
    tuckerTangentProj T =
      tensorEuclideanEquiv.symm.toLinearMap.comp
        (((tuckerTangentSubspace T).map
            tensorEuclideanEquiv.toLinearMap).starProjection.toLinearMap.comp
          tensorEuclideanEquiv.toLinearMap) := by rfl

/-- Evaluation of `Matrix.tuckerTangentProj T` on a tensor `Y`. -/
theorem tuckerTangentProj_apply (T : TuckerDecomp d n r ℝ) (Y : ((j : Fin d) → Fin (n j)) → ℝ) :
    tuckerTangentProj T Y =
      tensorEuclideanEquiv.symm
        (((tuckerTangentSubspace T).map tensorEuclideanEquiv.toLinearMap).starProjection
          (tensorEuclideanEquiv Y)) := by rfl

/-- `Matrix.tuckerTangentProj T Y` always lies in `Matrix.tuckerTangentSubspace T`. -/
theorem tuckerTangentProj_mem (T : TuckerDecomp d n r ℝ) (Y : ((j : Fin d) → Fin (n j)) → ℝ) :
    tuckerTangentProj T Y ∈ tuckerTangentSubspace T := by
  rw [← mem_tuckerTangentEuclideanSubspace_iff, tuckerTangentProj_apply,
    LinearEquiv.apply_symm_apply]
  exact ((tuckerTangentSubspace T).map
    tensorEuclideanEquiv.toLinearMap).starProjection_apply_mem (tensorEuclideanEquiv Y)

/-- Every mode-`k` unfolding of `Matrix.tuckerTangentProj T Y` has matrix rank at most `2 * r k`. -/
theorem rank_modeUnfold_tuckerTangentProj_le (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) (k : Fin d) :
    (modeUnfold k (tuckerTangentProj T Y)).rank ≤ 2 * r k :=
  rank_modeUnfold_mem_tuckerTangentSubspace_le (tuckerTangentProj_mem T Y) k

/-- Residual orthogonality of `Matrix.tuckerTangentProj`: `Y - tuckerTangentProj T Y` is
Frobenius-orthogonal to every element of `Matrix.tuckerTangentSubspace T`. -/
theorem frobeniusInner_sub_tuckerTangentProj_eq_zero (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) {X : ((j : Fin d) → Fin (n j)) → ℝ}
    (hX : X ∈ tuckerTangentSubspace T) :
    frobeniusInner (Y - tuckerTangentProj T Y) X = 0 := by
  rw [frobeniusInner_eq_inner, map_sub, tuckerTangentProj_apply, LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_inner_eq_zero (tensorEuclideanEquiv Y) (tensorEuclideanEquiv X)
    ((mem_tuckerTangentEuclideanSubspace_iff T X).mpr hX)

/-- Self-adjointness of `Matrix.tuckerTangentProj` with respect to `Matrix.frobeniusInner`. -/
theorem frobeniusInner_tuckerTangentProj_left (T : TuckerDecomp d n r ℝ)
    (Y X : ((j : Fin d) → Fin (n j)) → ℝ) :
    frobeniusInner (tuckerTangentProj T Y) X = frobeniusInner Y (tuckerTangentProj T X) := by
  rw [frobeniusInner_eq_inner, frobeniusInner_eq_inner, tuckerTangentProj_apply,
    tuckerTangentProj_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact ((tuckerTangentSubspace T).map
    tensorEuclideanEquiv.toLinearMap).starProjection_isSymmetric
    (tensorEuclideanEquiv Y) (tensorEuclideanEquiv X)

/-- Fixed-point characterization of `Matrix.tuckerTangentProj`: `tuckerTangentProj T X = X` if and
only if `X ∈ tuckerTangentSubspace T`. -/
theorem tuckerTangentProj_eq_self_iff (T : TuckerDecomp d n r ℝ)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    tuckerTangentProj T X = X ↔ X ∈ tuckerTangentSubspace T := by
  rw [← tensorEuclideanEquiv.injective.eq_iff, tuckerTangentProj_apply,
    LinearEquiv.apply_symm_apply, Submodule.starProjection_eq_self_iff]
  exact mem_tuckerTangentEuclideanSubspace_iff T X

/-- Idempotence of `Matrix.tuckerTangentProj`. -/
@[simp, grind =]
theorem tuckerTangentProj_idempotent (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) :
    tuckerTangentProj T (tuckerTangentProj T Y) = tuckerTangentProj T Y :=
  (tuckerTangentProj_eq_self_iff T (tuckerTangentProj T Y)).mpr (tuckerTangentProj_mem T Y)

/-- Nonexpansiveness of `Matrix.tuckerTangentProj` in the Frobenius norm. -/
theorem frobeniusNorm_tuckerTangentProj_le (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) :
    frobeniusNorm (tuckerTangentProj T Y) ≤ frobeniusNorm Y := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, tuckerTangentProj_apply,
    LinearEquiv.apply_symm_apply]
  exact ((tuckerTangentSubspace T).map
    tensorEuclideanEquiv.toLinearMap).norm_starProjection_apply_le (tensorEuclideanEquiv Y)

/-- Pythagorean decomposition of the approximation error against any `X ∈ tuckerTangentSubspace T`.
-/
theorem sq_frobeniusNorm_sub_tuckerTangentProj_add (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) {X : ((j : Fin d) → Fin (n j)) → ℝ}
    (hX : X ∈ tuckerTangentSubspace T) :
    frobeniusNorm (Y - X) ^ 2 =
      frobeniusNorm (Y - tuckerTangentProj T Y) ^ 2 +
        frobeniusNorm (tuckerTangentProj T Y - X) ^ 2 := by
  let P := tuckerTangentProj T Y
  have horth : frobeniusInner (Y - P) (P - X) = 0 := frobeniusInner_sub_tuckerTangentProj_eq_zero
    T Y (Submodule.sub_mem _ (tuckerTangentProj_mem T Y) hX)
  have hsplit : Y - X = (Y - P) + (P - X) := by abel
  calc frobeniusNorm (Y - X) ^ 2
      = frobeniusInner ((Y - P) + (P - X)) ((Y - P) + (P - X)) := by rw [← hsplit, sq_frobeniusNorm]
    _ = frobeniusInner (Y - P) (Y - P) + 2 * frobeniusInner (Y - P) (P - X) +
          frobeniusInner (P - X) (P - X) := by
        rw [frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right,
          frobeniusInner_comm (P - X) (Y - P)]; ring
    _ = frobeniusNorm (Y - P) ^ 2 + frobeniusNorm (P - X) ^ 2 := by
        rw [horth, ← sq_frobeniusNorm, ← sq_frobeniusNorm]; ring

/-- **Best-approximation optimality**: `tuckerTangentProj T Y` minimizes `frobeniusNorm (Y - X)`
over all `X ∈ tuckerTangentSubspace T`. -/
theorem frobeniusNorm_sub_tuckerTangentProj_le (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) {X : ((j : Fin d) → Fin (n j)) → ℝ}
    (hX : X ∈ tuckerTangentSubspace T) :
    frobeniusNorm (Y - tuckerTangentProj T Y) ≤ frobeniusNorm (Y - X) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [sq_frobeniusNorm_sub_tuckerTangentProj_add T Y hX]
  linarith [sq_nonneg (frobeniusNorm (tuckerTangentProj T Y - X))]

/-- Squared Frobenius norm of `tuckerTangentProj T Y` equals `frobeniusInner Y (tuckerTangentProj T
Y)`. -/
theorem sq_frobeniusNorm_tuckerTangentProj_eq_frobeniusInner (T : TuckerDecomp d n r ℝ)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) :
    frobeniusNorm (tuckerTangentProj T Y) ^ 2 = frobeniusInner Y (tuckerTangentProj T Y) := by
  have horth := frobeniusInner_sub_tuckerTangentProj_eq_zero T Y (tuckerTangentProj_mem T Y)
  rw [frobeniusInner_sub_left, ← sq_frobeniusNorm] at horth
  linarith

/-- Uniqueness characterization of `Matrix.tuckerTangentProj`: any tangent element `P` whose
residual `Y - P` is Frobenius-orthogonal to `Matrix.tuckerTangentSubspace T` equals
`tuckerTangentProj T Y`. -/
theorem tuckerTangentProj_eq_of_mem_of_frobeniusInner_sub_eq_zero (T : TuckerDecomp d n r ℝ)
    (Y P : ((j : Fin d) → Fin (n j)) → ℝ) (hP : P ∈ tuckerTangentSubspace T)
    (horth : ∀ X ∈ tuckerTangentSubspace T, frobeniusInner (Y - P) X = 0) :
    tuckerTangentProj T Y = P := by
  let Q := tuckerTangentProj T Y
  have hPQ : P - Q ∈ tuckerTangentSubspace T := Submodule.sub_mem _ hP (tuckerTangentProj_mem T Y)
  have hzero : frobeniusInner (P - Q) (P - Q) = 0 := by
    calc frobeniusInner (P - Q) (P - Q)
        = frobeniusInner ((Y - Q) - (Y - P)) (P - Q) := by congr 1; abel
      _ = frobeniusInner (Y - Q) (P - Q) - frobeniusInner (Y - P) (P - Q) :=
          frobeniusInner_sub_left _ _ _
      _ = 0 := by
          rw [frobeniusInner_sub_tuckerTangentProj_eq_zero T Y hPQ, horth (P - Q) hPQ, sub_zero]
  exact (sub_eq_zero.mp ((frobeniusInner_self_eq_zero (P - Q)).mp hzero)).symm

/-- **Closed-form Koch–Lubich projection formula**: when `T.IsOrthogonal` and every mode-`k` core
Gram matrix `modeUnfold k T.core * (modeUnfold k T.core)ᵀ` has a right inverse `S_inv k`, the
orthogonal projection `tuckerTangentProj T Y` is given explicitly by projecting `Y` onto the core
subspace plus summing the horizontal mode-tangent replacements
`singleModeCoreReplace T k (W_opt k)`. -/
theorem tuckerTangentProj_eq_sum_of_gram_invertible {T : TuckerDecomp d n r ℝ}
    (hT : T.IsOrthogonal) (S_inv : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (hS : ∀ k : Fin d, (modeUnfold k T.core * (modeUnfold k T.core)ᵀ) * S_inv k = 1)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) :
    let K : (k : Fin d) →
        Matrix ((j : {j : Fin d // j ≠ k}) → Fin (n j))
          ((j : {j : Fin d // j ≠ k}) → Fin (r j)) ℝ :=
      fun k ↦ modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1)
    let W_opt : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ :=
      fun k ↦ (1 - T.factors k * (T.factors k)ᵀ) * modeUnfold k Y * K k *
        (modeUnfold k T.core)ᵀ * S_inv k
    tuckerTangentProj T Y =
      multilinearContract (fun k ↦ T.factors k * (T.factors k)ᵀ) Y +
        ∑ k : Fin d, singleModeCoreReplace T k (W_opt k) := by
  intro K W_opt
  let D_opt := multilinearContract (fun k ↦ (T.factors k)ᵀ) Y
  let P_core := multilinearContract (fun k ↦ T.factors k * (T.factors k)ᵀ) Y
  have hP_core_eq : P_core = multilinearContract T.factors D_opt := by
    dsimp only [P_core, D_opt]; rw [multilinearContract_multilinearContract]
  have hW_orth : ∀ k : Fin d, (W_opt k)ᵀ * T.factors k = 0 := fun k ↦ by
    let U := T.factors k
    have hproj_U : (1 - U * Uᵀ) * U = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, isOrthonormalCols_iff.mp (hT k),
        Matrix.mul_one, sub_self]
    have hproj_symm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [show W_opt k = (1 - U * Uᵀ) * (modeUnfold k Y * K k * (modeUnfold k T.core)ᵀ * S_inv k) by
        simp only [W_opt, U, Matrix.mul_assoc],
      Matrix.transpose_mul, hproj_symm, Matrix.mul_assoc, hproj_U, Matrix.mul_zero]
  let P := P_core + ∑ k : Fin d, singleModeCoreReplace T k (W_opt k)
  have hP_mem : P ∈ tuckerTangentSubspace T := by
    rw [mem_tuckerTangentSubspace_iff]
    exact ⟨D_opt, W_opt, hW_orth, by dsimp only [P]; rw [hP_core_eq]⟩
  refine tuckerTangentProj_eq_of_mem_of_frobeniusInner_sub_eq_zero T Y P hP_mem fun X hX ↦ ?_
  obtain ⟨D, Z, hZ, rfl⟩ := (mem_tuckerTangentSubspace_iff T).mp hX
  rw [frobeniusInner_add_right, frobeniusInner_sum_right]
  have hcore_orth : frobeniusInner (Y - P) (multilinearContract T.factors D) = 0 := by
    have hP_sum : frobeniusInner (∑ k : Fin d, singleModeCoreReplace T k (W_opt k))
        (multilinearContract T.factors D) = 0 := by
      rw [frobeniusInner_sum_left]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [frobeniusInner_comm]
        exact frobeniusInner_multilinearContract_singleModeCoreReplace_eq_zero T D (hW_orth k)
    have hYP_core : frobeniusInner (Y - P_core) (multilinearContract T.factors D) = 0 := by
      rw [frobeniusInner_comm, frobeniusInner_multilinearContract_left, multilinearContract_sub,
        hP_core_eq, multilinearContract_multilinearContract,
        show (fun k ↦ (T.factors k)ᵀ * T.factors k) = fun _ ↦ 1 from
          funext fun k ↦ isOrthonormalCols_iff.mp (hT k), multilinearContract_one]
      simp only [D_opt, sub_self, frobeniusInner_zero_right]
    rw [show Y - P = (Y - P_core) - ∑ k : Fin d, singleModeCoreReplace T k (W_opt k) by
        dsimp only [P]; abel, frobeniusInner_sub_left, hYP_core, hP_sum, sub_zero]
  have hmode_orth : ∀ k : Fin d,
      frobeniusInner (Y - P) (singleModeCoreReplace T k (Z k)) = 0 := fun k ↦ by
    let V := singleModeCoreReplace T k (Z k)
    let V_opt := singleModeCoreReplace T k (W_opt k)
    have hPcore_V : frobeniusInner P_core V = 0 := by
      rw [hP_core_eq]
      exact frobeniusInner_multilinearContract_singleModeCoreReplace_eq_zero T D_opt (hZ k)
    have hother_V : frobeniusInner
        (∑ j ∈ Finset.univ.erase k, singleModeCoreReplace T j (W_opt j)) V = 0 := by
      rw [frobeniusInner_sum_left]
      exact Finset.sum_eq_zero fun j hj ↦ frobeniusInner_singleModeCoreReplace_eq_zero_of_ne T
        (Finset.ne_of_mem_erase hj) (Z k) (hW_orth j)
    have hred : frobeniusInner (Y - P) V = frobeniusInner (Y - V_opt) V := by
      rw [show Y - P = (Y - V_opt) - P_core -
            ∑ j ∈ Finset.univ.erase k, singleModeCoreReplace T j (W_opt j) by
          dsimp only [P, V_opt]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; abel,
        frobeniusInner_sub_left, frobeniusInner_sub_left, hPcore_V, hother_V, sub_zero, sub_zero]
    rw [hred, frobeniusInner_comm, frobeniusInner_eq_trace_transpose_mul_modeUnfold k,
      modeUnfold_sub, modeUnfold_singleModeCoreReplace_self, modeUnfold_singleModeCoreReplace_self]
    let C := modeUnfold k T.core
    have hK_orth : (K k)ᵀ * K k = 1 :=
      isOrthonormalCols_iff.mp (IsOrthonormalCols.modeKronOp fun j ↦ hT j.1)
    have hS_left : S_inv k * (C * Cᵀ) = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp (hS k)
    have hZ_cancel : (Z k)ᵀ * (1 - T.factors k * (T.factors k)ᵀ) = (Z k)ᵀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hZ k, Matrix.zero_mul, sub_zero]
    have hZW : (Z k)ᵀ * W_opt k = (Z k)ᵀ * modeUnfold k Y * K k * Cᵀ * S_inv k := by
      dsimp only [W_opt, C]; simp only [← Matrix.mul_assoc]; rw [hZ_cancel]
    have hmat_zero : (Z k)ᵀ * (modeUnfold k Y - W_opt k * C * (K k)ᵀ) * (K k * Cᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (K k)ᵀ, hK_orth, Matrix.one_mul, ← Matrix.mul_assoc (Z k)ᵀ (W_opt k),
        hZW]
      simp only [Matrix.mul_assoc]
      rw [hS_left, Matrix.mul_one, sub_self]
    rw [show (Z k * C * (K k)ᵀ)ᵀ = K k * Cᵀ * (Z k)ᵀ by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      show (K k * Cᵀ * (Z k)ᵀ) * (modeUnfold k Y - W_opt k * C * (K k)ᵀ) =
        (K k * Cᵀ) * ((Z k)ᵀ * (modeUnfold k Y - W_opt k * C * (K k)ᵀ)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, hmat_zero, Matrix.trace_zero]
  rw [hcore_orth, Finset.sum_eq_zero fun k _ ↦ hmode_orth k, add_zero]

end TangentProjection

/-! ### 6. Concrete `Fin 2 × Fin 2` positive and negative witnesses -/

section Witnesses

private lemma fin_two_witness_isOrthogonal :
    let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    TuckerDecomp.IsOrthogonal (⟨fun _ ↦ 1, fun _ ↦ e₀⟩ :
      TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ) := fun _ ↦ by
  rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Concrete `2 × 2` rank-`(1, 1)` orthogonal Tucker decomposition whose tangent space strictly
contains its core subspace (`tuckerCoreSubspace T < tuckerTangentSubspace T`). -/
theorem exists_tuckerCoreSubspace_lt_tuckerTangentSubspace_fin_two :
    ∃ T : TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ,
      T.IsOrthogonal ∧ T.eval ≠ 0 ∧ tuckerCoreSubspace T < tuckerTangentSubspace T := by
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let e₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let T : TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ := ⟨fun _ ↦ 1, fun _ ↦ e₀⟩
  have hEval : T.eval ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 (fun _ ↦ 0); simp [T, e₀, TuckerDecomp.eval_apply] at h00
  have hW₀ : e₁ᵀ * T.factors 0 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [T, e₀, e₁, Matrix.mul_apply]
  have hX_mem : singleModeCoreReplace T 0 e₁ ∈ tuckerTangentSubspace T :=
    tuckerModeTangentSubspace_le_tuckerTangentSubspace T 0
      (singleModeCoreReplace_mem_tuckerModeTangentSubspace T hW₀)
  have hX_not : singleModeCoreReplace T 0 e₁ ∉ tuckerCoreSubspace T := fun hmem ↦ by
    obtain ⟨D, hD⟩ := (mem_tuckerCoreSubspace_iff T).mp hmem
    have hval := congr_fun hD (fun k ↦ match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0)
    simp [T, e₀, e₁, multilinearContract_apply, Fin.prod_univ_two] at hval
  exact ⟨T, fin_two_witness_isOrthogonal, hEval,
    lt_of_le_of_ne (tuckerCoreSubspace_le_tuckerTangentSubspace T) fun heq ↦
      hX_not (heq ▸ hX_mem)⟩

/-- Concrete `2 × 2` negative-membership and projection-improvement witness: for a nontrivial
rank-`(1, 1)` orthogonal Tucker decomposition `T`, the all-ones tensor `Y = outerProd 1` does not
lie in `tuckerTangentSubspace T`, has nonzero orthogonal projection `tuckerTangentProj T Y`, and
satisfies `frobeniusNorm (Y - tuckerTangentProj T Y) < frobeniusNorm Y`. -/
theorem exists_not_mem_tuckerTangentSubspace_fin_two :
    ∃ (T : TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ) (Y : ((k : Fin 2) → Fin 2) → ℝ),
      T.IsOrthogonal ∧ Y ∉ tuckerTangentSubspace T ∧ tuckerTangentProj T Y ≠ 0 ∧
        frobeniusNorm (Y - tuckerTangentProj T Y) < frobeniusNorm Y := by
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let T : TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ := ⟨fun _ ↦ 1, fun _ ↦ e₀⟩
  let Y : ((k : Fin 2) → Fin 2) → ℝ := outerProd (1 : (k : Fin 2) → Fin 2 → ℝ)
  have hsum0 : ∀ f : ((k : Fin 2) → Fin 1) → ℝ, (∑ idx, f idx) = f 0 :=
    fun f ↦ Fintype.sum_subsingleton f 0
  have hY_not : Y ∉ tuckerTangentSubspace T := fun hmem ↦ by
    obtain ⟨D, W, _, hD⟩ := (mem_tuckerTangentSubspace_iff T).mp hmem
    have hval := congr_fun hD (fun _ ↦ (1 : Fin 2))
    simp only [Y, outerProd_one, Pi.one_apply, Pi.add_apply, Fin.sum_univ_two,
      multilinearContract_apply, singleModeCoreReplace_apply, Fin.prod_univ_two, hsum0,
      Pi.zero_apply] at hval
    have h01 : T.factors 0 1 0 = 0 := by simp [T, e₀]
    have h11 : T.factors 1 1 0 = 0 := by simp [T, e₀]
    rw [h01, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h11,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), h01] at hval
    norm_num at hval
  have hnorm_Y : frobeniusNorm Y = 2 := by
    rw [frobeniusNorm_def, frobeniusInner_def, show (∑ i : (k : Fin 2) → Fin 2, Y i * Y i) = 4 by
        simp [Y, outerProd_one, Fintype.card_pi],
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_YE₀ : frobeniusNorm (Y - T.eval) = Real.sqrt 3 := by
    have heval : ∀ i : (k : Fin 2) → Fin 2, T.eval i = if i 0 = 0 ∧ i 1 = 0 then 1 else 0 :=
      fun i ↦ by
        simp only [T, TuckerDecomp.eval_apply, Fin.prod_univ_two, hsum0, Pi.zero_apply, mul_one]
        by_cases h0 : i 0 = 0 <;> by_cases h1 : i 1 = 0 <;> simp [e₀, h0, h1]
    let e : ((k : Fin 2) → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun i ↦ (i 0, i 1)
        invFun := fun p k ↦ match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
        left_inv := fun i ↦ funext fun k ↦ by fin_cases k <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    rw [frobeniusNorm_def, frobeniusInner_def, Fintype.sum_equiv e _
        (fun p : Fin 2 × Fin 2 ↦ ((1 : ℝ) - if p.1 = 0 ∧ p.2 = 0 then 1 else 0) ^ 2)
        fun i ↦ by rw [Pi.sub_apply, heval i]; simp [Y, e, sq],
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hnorm_lt : frobeniusNorm (Y - tuckerTangentProj T Y) < frobeniusNorm Y := by
    refine (frobeniusNorm_sub_tuckerTangentProj_le T Y (eval_mem_tuckerTangentSubspace T)).trans_lt
      ?_
    rw [hnorm_YE₀, hnorm_Y, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hproj_ne : tuckerTangentProj T Y ≠ 0 := fun h0 ↦ by
    rw [h0, sub_zero] at hnorm_lt; exact lt_irrefl _ hnorm_lt
  exact ⟨T, Y, fin_two_witness_isOrthogonal, hY_not, hproj_ne, hnorm_lt⟩

end Witnesses

end Matrix
