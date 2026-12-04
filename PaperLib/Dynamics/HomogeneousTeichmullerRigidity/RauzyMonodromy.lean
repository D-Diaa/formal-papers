module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzySymplectic
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVolume
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticProximality

/-!
# Zariski Density of the Rauzy–Veech Symplectic Monodromy

Proves the Avila–Viana / Rauzy–Veech symplectic monodromy theorem: for any irreducible IET
permutation pair `π` on a finite alphabet `𝒜` (`2 ≤ |𝒜|`) with `dim H_π = 2g` and any unbordered
loop `γ₀` at `π`, the first-return symplectic semigroup `S_{γ₀} ⊆ Sp(2g, ℝ)` is Zariski-dense
in `Sp(2g, ℝ)`.

## Strategy

1. **Path and loop symplectic maps**: Every Rauzy path `γ` induces a symplectic isomorphism
   `Dynamics.rvPathEquiv hπ hm γ : ietSymplecticSpace π ≃ₗ[ℝ] ietSymplecticSpace (fvPathPerm γ π)`
   via `(rvPathMatReal γ π)ᵀ`, agreeing with `Dynamics.rauzyVeechReturnEnd` at every return time.
2. **Simple cycle transvections**: Repeating `false` (`topRightLabel π`) or `true`
   (`botRightLabel π`) around a simple cycle acts on `ietSymplecticSpace π` as the symplectic
   transvection `T_{±1, Ω^π e_α}`. Conjugating along a minimal-length path bringing any `α : 𝒜`
   to a right end produces `T_{±1, Ω^π e_α}` in the loop group for all `α : 𝒜`.
3. **Crossing-graph connectivity**: Irreducibility of `π` implies that `{Ω^π e_α | α : 𝒜}`
   spans `ietSymplecticSpace π` and has a connected non-orthogonality graph, yielding Zariski
   density of the full loop group via `Dynamics.isZariskiDenseInSp_of_transvections`.
4. **First-return subsemigroup**: Unborderedness of `γ₀` decomposes every loop with prefix
   `γ₀` into first-return words, so `S_{γ₀}` generates the full loop group and is Zariski-dense
   in `Sp(2g, ℝ)` by `Dynamics.isZariskiDenseInSp_of_subsemigroup`.

## Main declarations

- `Dynamics.rvPathMap`, `Dynamics.rvPathEquiv`, `Dynamics.rvLoopEnd`,
  `Dynamics.rvLoopEnd_eq_rauzyVeechReturnEnd`: path/loop symplectic maps.
- `Dynamics.sympCoordMat`, `Dynamics.rvLoopMatSp`: `Sp(2g, ℝ)` matrix representation in a
  symplectic basis.
- `Dynamics.rvFirstReturnWords`, `Dynamics.rvFirstReturnSemigroup`,
  `Dynamics.isZariskiDenseInSp_rvFirstReturnSemigroup`: Zariski density of the first-return
  symplectic semigroup in `Sp(2g, ℝ)`.
-/

@[expose] public section

noncomputable section

open scoped Dynamics Matrix InnerProductSpace

namespace Dynamics

/-! ### 1. Symplectic path maps, loop endomorphisms, and `Sp(2g, ℝ)` coordinates -/

section PathSymplectic

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

omit [Nonempty 𝒜] in
private lemma map_intCast_mul_mat' (M N : Matrix 𝒜 𝒜 ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) =
      M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma rvPathMatReal_congruence {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    (rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *
        rvPathMatReal γ π =
      (ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ) := by
  have hcong := transpose_rvPathMat_mul_ietIntersectionMatrix hπ hm γ
  have htr : (fvPathMat γ π)ᵀ.map (Int.cast : ℤ → ℝ) = (rvPathMatReal γ π)ᵀ := by
    ext i j; rfl
  rw [← htr, rvPathMatReal_def, ← map_intCast_mul_mat', ← map_intCast_mul_mat', hcong]

private lemma rvPathMatReal_comm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    (rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) =
      (ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ) *
        rvPathMatRealInv γ π := by
  classical
  have hcong := rvPathMatReal_congruence hπ hm γ
  have hinv := rvPathMatReal_mul_inv hπ hm γ
  calc (rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)
      = (rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) * 1 :=
        (Matrix.mul_one _).symm
    _ = (rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *
          (rvPathMatReal γ π * rvPathMatRealInv γ π) := by rw [hinv]
    _ = ((rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *
          rvPathMatReal γ π) * rvPathMatRealInv γ π := by simp only [Matrix.mul_assoc]
    _ = (ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ) *
          rvPathMatRealInv γ π := by rw [hcong]

private lemma rvPathMatRealInv_comm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    (rvPathMatRealInv γ π)ᵀ *
        (ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ) =
      (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) * rvPathMatReal γ π := by
  classical
  have hcong := rvPathMatReal_congruence hπ hm γ
  have hinvT : (rvPathMatRealInv γ π)ᵀ * (rvPathMatReal γ π)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, rvPathMatReal_mul_inv hπ hm γ, Matrix.transpose_one]
  calc (rvPathMatRealInv γ π)ᵀ *
          (ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ)
      = (rvPathMatRealInv γ π)ᵀ *
          ((rvPathMatReal γ π)ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *
            rvPathMatReal γ π) := by rw [← hcong]
    _ = ((rvPathMatRealInv γ π)ᵀ * (rvPathMatReal γ π)ᵀ) *
          ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) * rvPathMatReal γ π) := by
        simp only [Matrix.mul_assoc]
    _ = (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) * rvPathMatReal γ π := by
        rw [hinvT, Matrix.one_mul]

/-- Linear map on canonical symplectic spaces induced by `(rvPathMatReal γ π)ᵀ`. -/
def rvPathMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    ietSymplecticSpace π →ₗ[ℝ] ietSymplecticSpace (fvPathPerm γ π) :=
  LinearMap.restrict (rvPathMatReal γ π)ᵀ.mulVecLin
    (p := ietSymplecticSpace π) (q := ietSymplecticSpace (fvPathPerm γ π)) fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_ietSymplecticSpace_iff.mp hu
      refine ⟨rvPathMatRealInv γ π *ᵥ x, ?_⟩
      change (ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ) *ᵥ
          (rvPathMatRealInv γ π *ᵥ x) =
        (rvPathMatReal γ π)ᵀ *ᵥ
          ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rvPathMatReal_comm hπ hm γ]

@[simp, grind =] lemma rvPathMap_apply {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (u : ietSymplecticSpace π) :
    ((rvPathMap hπ hm γ u : ietSymplecticSpace (fvPathPerm γ π)) : 𝒜 → ℝ) =
      (rvPathMatReal γ π)ᵀ *ᵥ (u : 𝒜 → ℝ) := rfl

/-- Inverse linear map on canonical symplectic spaces induced by `(rvPathMatRealInv γ π)ᵀ`. -/
def rvPathInvMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    ietSymplecticSpace (fvPathPerm γ π) →ₗ[ℝ] ietSymplecticSpace π :=
  LinearMap.restrict (rvPathMatRealInv γ π)ᵀ.mulVecLin
    (p := ietSymplecticSpace (fvPathPerm γ π)) (q := ietSymplecticSpace π) fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_ietSymplecticSpace_iff.mp hu
      refine ⟨rvPathMatReal γ π *ᵥ x, ?_⟩
      change (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ
          (rvPathMatReal γ π *ᵥ x) =
        (rvPathMatRealInv γ π)ᵀ *ᵥ
          ((ietIntersectionMatrix (fvPathPerm γ π)).map (Int.cast : ℤ → ℝ) *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rvPathMatRealInv_comm hπ hm γ]

@[simp, grind =] lemma rvPathInvMap_apply {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (u : ietSymplecticSpace (fvPathPerm γ π)) :
    ((rvPathInvMap hπ hm γ u : ietSymplecticSpace π) : 𝒜 → ℝ) =
      (rvPathMatRealInv γ π)ᵀ *ᵥ (u : 𝒜 → ℝ) := rfl

/-- Symplectic linear isomorphism induced by any Rauzy path `γ`. -/
def rvPathEquiv {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    ietSymplecticSpace π ≃ₗ[ℝ] ietSymplecticSpace (fvPathPerm γ π) :=
  LinearEquiv.ofLinearMap (rvPathMap hπ hm γ) (rvPathInvMap hπ hm γ)
    (by
      classical
      ext u α
      change ((rvPathMatReal γ π)ᵀ *ᵥ
          ((rvPathMatRealInv γ π)ᵀ *ᵥ (u : 𝒜 → ℝ))) α = (u : 𝒜 → ℝ) α
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, rvPathMatRealInv_mul hπ hm γ,
        Matrix.transpose_one, Matrix.one_mulVec])
    (by
      classical
      ext u α
      change ((rvPathMatRealInv γ π)ᵀ *ᵥ
          ((rvPathMatReal γ π)ᵀ *ᵥ (u : 𝒜 → ℝ))) α = (u : 𝒜 → ℝ) α
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, rvPathMatReal_mul_inv hπ hm γ,
        Matrix.transpose_one, Matrix.one_mulVec])

@[simp] lemma rvPathEquiv_toLinearMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    (rvPathEquiv hπ hm γ).toLinearMap = rvPathMap hπ hm γ := rfl

/-- Every Rauzy path map preserves the canonical symplectic form. -/
theorem ietSymplecticForm_rvPathMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (u v : ietSymplecticSpace π) :
    ietSymplecticForm (fvPathPerm γ π) (rvPathMap hπ hm γ u) (rvPathMap hπ hm γ v) =
      ietSymplecticForm π u v := by
  classical
  obtain ⟨x, hx⟩ := mem_ietSymplecticSpace_iff.mp u.2
  have hpre : ietIntersectionMatrixReal (fvPathPerm γ π) (rvPathMatRealInv γ π *ᵥ x) =
      (rvPathMap hπ hm γ u : 𝒜 → ℝ) := by
    rw [rvPathMap_apply, ← hx, ietIntersectionMatrixReal_apply,
      ietIntersectionMatrixReal_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      rvPathMatReal_comm hπ hm γ]
  rw [ietSymplecticForm_apply_eq (fvPathPerm γ π) hpre, ietSymplecticForm_apply_eq π hx,
    rvPathMap_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, rvPathMatReal_mul_inv hπ hm γ, Matrix.one_mulVec]

/-- Symplectic endomorphism of `ietSymplecticSpace π` induced by a Rauzy loop `γ`
(`fvPathPerm γ π = π`). -/
def rvLoopEnd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ : List Bool} (hloop : fvPathPerm γ π = π) :
    Module.End ℝ (ietSymplecticSpace π) :=
  LinearMap.restrict (rvPathMatReal γ π)ᵀ.mulVecLin
    (p := ietSymplecticSpace π) (q := ietSymplecticSpace π) fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_ietSymplecticSpace_iff.mp hu
      have hcomm := rvPathMatReal_comm hπ hm γ
      rw [hloop] at hcomm
      refine ⟨rvPathMatRealInv γ π *ᵥ x, ?_⟩
      change (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ
          (rvPathMatRealInv γ π *ᵥ x) =
        (rvPathMatReal γ π)ᵀ *ᵥ
          ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]

@[simp, grind =] lemma rvLoopEnd_apply {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ : List Bool} (hloop : fvPathPerm γ π = π)
    (u : ietSymplecticSpace π) :
    ((rvLoopEnd hπ hm hloop u : ietSymplecticSpace π) : 𝒜 → ℝ) =
      (rvPathMatReal γ π)ᵀ *ᵥ (u : 𝒜 → ℝ) := rfl

/-- Every Rauzy loop endomorphism preserves `Dynamics.ietSymplecticForm π`. -/
theorem ietSymplecticForm_rvLoopEnd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ : List Bool} (hloop : fvPathPerm γ π = π)
    (u v : ietSymplecticSpace π) :
    ietSymplecticForm π (rvLoopEnd hπ hm hloop u) (rvLoopEnd hπ hm hloop v) =
      ietSymplecticForm π u v := by
  classical
  have hcomm := rvPathMatReal_comm hπ hm γ
  rw [hloop] at hcomm
  obtain ⟨x, hx⟩ := mem_ietSymplecticSpace_iff.mp u.2
  have hpre : ietIntersectionMatrixReal π (rvPathMatRealInv γ π *ᵥ x) =
      (rvLoopEnd hπ hm hloop u : 𝒜 → ℝ) := by
    rw [rvLoopEnd_apply, ← hx, ietIntersectionMatrixReal_apply,
      ietIntersectionMatrixReal_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
  rw [ietSymplecticForm_apply_eq π hpre, ietSymplecticForm_apply_eq π hx,
    rvLoopEnd_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, rvPathMatReal_mul_inv hπ hm γ, Matrix.one_mulVec]

lemma rvLoopEnd_nil {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    rvLoopEnd hπ hm (fvPathPerm_nil π) = LinearMap.id := by
  classical
  ext u α
  have h1 : rvPathMatReal ([] : List Bool) π = 1 := by
    ext i j; simp [rvPathMatReal_def, fvPathMat_nil, Matrix.one_apply]
  rw [rvLoopEnd_apply, h1, Matrix.transpose_one, Matrix.one_mulVec]; rfl

lemma rvLoopEnd_append {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₁ γ₂ : List Bool}
    (h₁ : fvPathPerm γ₁ π = π) (h₂ : fvPathPerm γ₂ π = π) :
    rvLoopEnd hπ hm (γ := γ₁ ++ γ₂) (by rw [fvPathPerm_append, h₁, h₂]) =
      (rvLoopEnd hπ hm h₂).comp (rvLoopEnd hπ hm h₁) := by
  ext u α
  simp only [LinearMap.comp_apply, rvLoopEnd_apply]
  rw [rvPathMatReal_append, h₁, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Agreement of `rvLoopEnd` on the orbit word with `rauzyVeechReturnEnd` at every return time. -/
theorem rvLoopEnd_eq_rauzyVeechReturnEnd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hret : rauzyVeechPermIter n π ℓ = π) :
    rvLoopEnd hπ hm (γ := rvOrbitWord π ℓ n)
        ((rvOrbitWord_perm_mat hinf n).1.trans hret) =
      rauzyVeechReturnEnd hπ hm hinf hret := by
  ext u α
  rw [rvLoopEnd_apply, rauzyVeechReturnEnd_apply, rvPathMatReal_def,
    (rvOrbitWord_perm_mat hinf n).2]

/-- Matrix of a linear endomorphism `T` of `ietSymplecticSpace π` in coordinates given by a
symplectic equivalence `e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)`. -/
def sympCoordMat {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (T : Module.End ℝ (ietSymplecticSpace π)) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  Matrix.of fun i j ↦ e (T (e.symm (Pi.single j 1))) i

omit [Nonempty 𝒜] in
lemma sympCoordMat_def {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (T : Module.End ℝ (ietSymplecticSpace π)) :
    sympCoordMat e T = Matrix.of fun i j ↦ e (T (e.symm (Pi.single j 1))) i := rfl

omit [Nonempty 𝒜] in
lemma sympCoordMat_mulVec {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (T : Module.End ℝ (ietSymplecticSpace π)) (x : Fin (2 * g) → ℝ) :
    sympCoordMat e T *ᵥ x = e (T (e.symm x)) := by
  have hx : x = ∑ j : Fin (2 * g), x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hx]
  simp only [Matrix.mulVec, dotProduct, sympCoordMat, Matrix.of_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [Nonempty 𝒜] in
lemma sympCoordMat_mulVec_apply {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (T : Module.End ℝ (ietSymplecticSpace π)) (u : ietSymplecticSpace π) :
    sympCoordMat e T *ᵥ e u = e (T u) := by
  rw [sympCoordMat_mulVec, e.symm_apply_apply]

omit [Nonempty 𝒜] in
lemma sympCoordMat_id {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) :
    sympCoordMat e LinearMap.id = 1 := by
  ext i j
  simp [sympCoordMat, Matrix.one_apply, Pi.single_apply]

omit [Nonempty 𝒜] in
lemma sympCoordMat_comp {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (T₂ T₁ : Module.End ℝ (ietSymplecticSpace π)) :
    sympCoordMat e (T₂.comp T₁) = sympCoordMat e T₂ * sympCoordMat e T₁ := by
  ext i j
  have h1 : (sympCoordMat e (T₂.comp T₁) *ᵥ Pi.single j 1) i =
      ((sympCoordMat e T₂ * sympCoordMat e T₁) *ᵥ Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec, sympCoordMat_mulVec, sympCoordMat_mulVec,
      sympCoordMat_mulVec, LinearMap.comp_apply, e.symm_apply_apply]
  simpa [Matrix.mulVec_single_one] using h1

omit [Nonempty 𝒜] in
lemma isSympMat_sympCoordMat {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {T : Module.End ℝ (ietSymplecticSpace π)}
    (hT : ∀ u v, ietSymplecticForm π (T u) (T v) = ietSymplecticForm π u v) :
    IsSympMat g (sympCoordMat e T) := by
  rw [isSympMat_iff_preserves_stdSympForm]
  intro x y
  rw [sympCoordMat_mulVec, sympCoordMat_mulVec, he, hT, ← he, e.apply_symm_apply,
    e.apply_symm_apply]

omit [Nonempty 𝒜] in
lemma sympCoordMat_transvection {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    (t : ℝ) (v : ietSymplecticSpace π) :
    sympCoordMat e (sympTransvection (ietSymplecticForm π) t v) =
      stdTransvectionMat g t (e v) := by
  ext i j
  have h1 : (sympCoordMat e (sympTransvection (ietSymplecticForm π) t v) *ᵥ
      Pi.single j 1) i = (stdTransvectionMat g t (e v) *ᵥ Pi.single j 1) i := by
    rw [sympCoordMat_mulVec, stdTransvectionMat_mulVec, sympTransvection_apply,
      sympTransvection_apply, map_add, map_smul, e.apply_symm_apply, ← he, e.apply_symm_apply]
  simpa [Matrix.mulVec_single_one] using h1

/-- Symplectic matrix in `Sp(2g, ℝ)` attached to a Rauzy loop `γ` at `π`. -/
def rvLoopMatSp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ : List Bool} (hloop : fvPathPerm γ π = π) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  sympCoordMat e (rvLoopEnd hπ hm hloop)

lemma rvLoopMatSp_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ : List Bool} (hloop : fvPathPerm γ π = π) :
    rvLoopMatSp hπ hm e hloop = sympCoordMat e (rvLoopEnd hπ hm hloop) := rfl

lemma isSympMat_rvLoopMatSp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ : List Bool} (hloop : fvPathPerm γ π = π) :
    IsSympMat g (rvLoopMatSp hπ hm e hloop) :=
  isSympMat_sympCoordMat e he (ietSymplecticForm_rvLoopEnd hπ hm hloop)

lemma rvLoopMatSp_nil {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) :
    rvLoopMatSp hπ hm e (fvPathPerm_nil π) = 1 := by
  rw [rvLoopMatSp_def, rvLoopEnd_nil, sympCoordMat_id]

lemma rvLoopMatSp_append {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₁ γ₂ : List Bool} (h₁ : fvPathPerm γ₁ π = π) (h₂ : fvPathPerm γ₂ π = π) :
    rvLoopMatSp hπ hm e (γ := γ₁ ++ γ₂) (by rw [fvPathPerm_append, h₁, h₂]) =
      rvLoopMatSp hπ hm e h₂ * rvLoopMatSp hπ hm e h₁ := by
  rw [rvLoopMatSp_def, rvLoopEnd_append, sympCoordMat_comp]; rfl

end PathSymplectic

/-! ### 2. Simple cycle transvections and conjugation along minimal paths -/

section CycleTransvections

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Canonical symplectic generator `Ω^π e_α ∈ ietSymplecticSpace π` for `α : 𝒜`. -/
def ietSympGen [DecidableEq 𝒜] (π : PermPair 𝒜) (α : 𝒜) : ietSymplecticSpace π :=
  ⟨ietIntersectionMatrixReal π (Pi.single α 1), ⟨Pi.single α 1, rfl⟩⟩

omit [Nonempty 𝒜] in
lemma ietSympGen_val [DecidableEq 𝒜] (π : PermPair 𝒜) (α β : 𝒜) :
    ((ietSympGen π α : ietSymplecticSpace π) : 𝒜 → ℝ) β =
      ((ietIntersectionMatrix π β α : ℤ) : ℝ) := by
  change ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single α 1) β = _
  simp

omit [Nonempty 𝒜] in
lemma ietSymplecticForm_ietSympGen_left [DecidableEq 𝒜] (π : PermPair 𝒜) (α : 𝒜)
    (u : ietSymplecticSpace π) :
    ietSymplecticForm π (ietSympGen π α) u = (u : 𝒜 → ℝ) α := by
  rw [ietSymplecticForm_apply_eq π (x := Pi.single α 1) rfl u]
  simp [dotProduct, Pi.single_apply]

omit [Nonempty 𝒜] in
lemma ietSymplecticForm_ietSympGen_pair [DecidableEq 𝒜] (π : PermPair 𝒜) (α β : 𝒜) :
    ietSymplecticForm π (ietSympGen π α) (ietSympGen π β) =
      ((ietIntersectionMatrix π α β : ℤ) : ℝ) := by
  rw [ietSymplecticForm_ietSympGen_left, ietSympGen_val]

/-- The simple Type-0 cycle at `π` acts as the transvection `T_{1, Ω^π e_{topRightLabel π}}`. -/
theorem rvLoopEnd_replicate_false [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    rvLoopEnd hπ hm (rvPathPerm_replicate_false π) =
      sympTransvection (ietSymplecticForm π) 1 (ietSympGen π (topRightLabel π)) := by
  set a := topRightLabel π
  set r := Fintype.card 𝒜 - 1 - (π.bot a : ℕ)
  have hmat := rvPathMat_replicate_false hπ hm
  ext u j
  rw [rvLoopEnd_apply, sympTransvection_apply]
  have hB : (rvPathMatReal (List.replicate r false) π)ᵀ *ᵥ (u : 𝒜 → ℝ) =
      fun k ↦ (u : 𝒜 → ℝ) k +
        (if (π.bot a : ℕ) < (π.bot k : ℕ) then (1 : ℝ) else 0) * (u : 𝒜 → ℝ) a := by
    ext k
    rw [rvPathMatReal_def, hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Int.cast_add, Int.cast_ite,
      Int.cast_one, Int.cast_zero]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 :
        ∑ x : 𝒜, (if x = k then (1 : ℝ) else 0) * (u : 𝒜 → ℝ) x = (u : 𝒜 → ℝ) k := by
      rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp
    have h2 : ∑ x : 𝒜,
        (if x = a ∧ (π.bot a : ℕ) < (π.bot k : ℕ) then (1 : ℝ) else 0) *
          (u : 𝒜 → ℝ) x =
        (if (π.bot a : ℕ) < (π.bot k : ℕ) then (1 : ℝ) else 0) * (u : 𝒜 → ℝ) a := by
      rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [hxa])
        (fun h ↦ (h (Finset.mem_univ a)).elim)]
      by_cases hlt : (π.bot a : ℕ) < (π.bot k : ℕ) <;> simp [hlt]
    rw [h1, h2]
  have hv_a : ((ietSympGen π a : ietSymplecticSpace π) : 𝒜 → ℝ) j =
      if (π.bot a : ℕ) < (π.bot j : ℕ) then (1 : ℝ) else 0 := by
    rw [ietSympGen_val, ietIntersectionMatrix_apply]
    have htop_max : ¬ π.top a < π.top j := by
      rw [Fin.lt_def, coe_top_topRightLabel]
      have := (π.top j).isLt; omega
    have htop_lt : (π.bot a : ℕ) < (π.bot j : ℕ) → π.top j < π.top a := by
      intro hlt
      have hja : j ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hlt
      rw [Fin.lt_def, coe_top_topRightLabel]
      have hne : (π.top j : ℕ) ≠ (π.top a : ℕ) :=
        fun h ↦ hja (π.top.injective (Fin.ext h))
      rw [coe_top_topRightLabel] at hne
      have := (π.top j).isLt; omega
    by_cases hlt : (π.bot a : ℕ) < (π.bot j : ℕ)
    · have hlt' : π.bot a < π.bot j := hlt
      simp [htop_max, htop_lt hlt, hlt']
    · have hlt' : ¬ π.bot a < π.bot j := hlt
      simp [htop_max, hlt']
  have hL := congrFun hB j
  change ((rvPathMatReal (List.replicate r false) π)ᵀ *ᵥ (u : 𝒜 → ℝ)) j =
    (u : 𝒜 → ℝ) j + (1 * ietSymplecticForm π (ietSympGen π a) u) *
      ((ietSympGen π a : ietSymplecticSpace π) : 𝒜 → ℝ) j
  rw [hL, ietSymplecticForm_ietSympGen_left, hv_a, one_mul, mul_comm]

/-- The simple Type-1 cycle at `π` acts as the transvection
`T_{-1, Ω^π e_{botRightLabel π}}`. -/
theorem rvLoopEnd_replicate_true [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    rvLoopEnd hπ hm (rvPathPerm_replicate_true π) =
      sympTransvection (ietSymplecticForm π) (-1) (ietSympGen π (botRightLabel π)) := by
  set b := botRightLabel π
  set s := Fintype.card 𝒜 - 1 - (π.top b : ℕ)
  have hsw_mat : fvPathMat (List.replicate s true) π =
      fvPathMat (List.replicate s false) π.swap := by
    have hmap : (List.replicate s false).map (!·) = List.replicate s true := by simp
    have h := rvPathMat_swap (List.replicate s false) π.swap
    rwa [PermPair.swap_swap, hmap] at h
  have hmat_apply : ∀ i j : 𝒜, fvPathMat (List.replicate s true) π i j =
      (1 : Matrix 𝒜 𝒜 ℤ) i j +
        if i = b ∧ (π.top b : ℕ) < (π.top j : ℕ) then 1 else 0 := by
    intro i j
    have hs_eq : s = Fintype.card 𝒜 - 1 - (π.swap.bot (topRightLabel π.swap) : ℕ) := by
      simp [s, b, PermPair.swap_bot, topRightLabel_swap]
    rw [hsw_mat, hs_eq, rvPathMat_replicate_false hπ.swap hm]
    simp [b, PermPair.swap_bot, topRightLabel_swap]
  ext u j
  rw [rvLoopEnd_apply, sympTransvection_apply]
  have hB : (rvPathMatReal (List.replicate s true) π)ᵀ *ᵥ (u : 𝒜 → ℝ) =
      fun k ↦ (u : 𝒜 → ℝ) k +
        (if (π.top b : ℕ) < (π.top k : ℕ) then (1 : ℝ) else 0) * (u : 𝒜 → ℝ) b := by
    ext k
    rw [rvPathMatReal_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      hmat_apply, Matrix.one_apply, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 :
        ∑ x : 𝒜, (if x = k then (1 : ℝ) else 0) * (u : 𝒜 → ℝ) x = (u : 𝒜 → ℝ) k := by
      rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp
    have h2 : ∑ x : 𝒜,
        (if x = b ∧ (π.top b : ℕ) < (π.top k : ℕ) then (1 : ℝ) else 0) *
          (u : 𝒜 → ℝ) x =
        (if (π.top b : ℕ) < (π.top k : ℕ) then (1 : ℝ) else 0) * (u : 𝒜 → ℝ) b := by
      rw [Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb])
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
      by_cases hlt : (π.top b : ℕ) < (π.top k : ℕ) <;> simp [hlt]
    rw [h1, h2]
  have hv_b : ((ietSympGen π b : ietSymplecticSpace π) : 𝒜 → ℝ) j =
      -(if (π.top b : ℕ) < (π.top j : ℕ) then (1 : ℝ) else 0) := by
    rw [ietSympGen_val, ietIntersectionMatrix_apply]
    have hbot_max : ¬ π.bot b < π.bot j := by
      rw [Fin.lt_def, coe_bot_botRightLabel]
      have := (π.bot j).isLt; omega
    have hbot_lt : (π.top b : ℕ) < (π.top j : ℕ) → π.bot j < π.bot b := by
      intro hlt
      have hjb : j ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt
      rw [Fin.lt_def, coe_bot_botRightLabel]
      have hne : (π.bot j : ℕ) ≠ (π.bot b : ℕ) :=
        fun h ↦ hjb (π.bot.injective (Fin.ext h))
      rw [coe_bot_botRightLabel] at hne
      have := (π.bot j).isLt; omega
    by_cases hlt : (π.top b : ℕ) < (π.top j : ℕ)
    · have hlt' : π.top b < π.top j := hlt
      simp [hbot_max, hbot_lt hlt, hlt']
    · have hlt' : ¬ π.top b < π.top j := hlt
      simp [hbot_max, hlt']
  have hL := congrFun hB j
  change ((rvPathMatReal (List.replicate s true) π)ᵀ *ᵥ (u : 𝒜 → ℝ)) j =
    (u : 𝒜 → ℝ) j + ((-1) * ietSymplecticForm π (ietSympGen π b) u) *
      ((ietSympGen π b : ietSymplecticSpace π) : 𝒜 → ℝ) j
  rw [hL, ietSymplecticForm_ietSympGen_left, hv_b]
  ring

private lemma rvPathMat_mulVec_single_of_not_rightEnd [DecidableEq 𝒜]
    {π : PermPair 𝒜} (α : 𝒜) :
    ∀ (η : List Bool),
      (∀ k < η.length,
        α ≠ topRightLabel (fvPathPerm (η.take k) π) ∧
        α ≠ botRightLabel (fvPathPerm (η.take k) π)) →
      rvPathMatReal η π *ᵥ Pi.single α 1 = Pi.single α 1 := by
  intro η
  induction η generalizing π with
  | nil =>
    intro _
    have h1 : rvPathMatReal ([] : List Bool) π = 1 := by
      ext i j; simp [rvPathMatReal_def, fvPathMat_nil, Matrix.one_apply]
    rw [h1, Matrix.one_mulVec]
  | cons t η ih =>
    intro hnot
    have h0 := hnot 0 (by simp)
    simp only [List.take_zero, fvPathPerm_nil] at h0
    have hstep_single : (fvStepMat t π).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single α 1 =
        Pi.single α 1 := by
      ext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, fvStepMat_def,
        elemAddMat_apply]
      have hne_loser : α ≠ fvStepLoser t π := by
        cases t
        · simpa [rvStepLoser_def] using h0.2
        · simpa [rvStepLoser_def] using h0.1
      simp [Pi.single_apply, hne_loser]
    have htail : ∀ k < η.length,
        α ≠ topRightLabel (fvPathPerm (η.take k) (fvStepPerm t π)) ∧
        α ≠ botRightLabel (fvPathPerm (η.take k) (fvStepPerm t π)) := fun k hk ↦ by
      have hk' := hnot (k + 1) (by simp; omega)
      simpa [List.take_succ_cons, fvPathPerm_cons] using hk'
    have hcons : rvPathMatReal (t :: η) π =
        (fvStepMat t π).map (Int.cast : ℤ → ℝ) * rvPathMatReal η (fvStepPerm t π) := by
      rw [rvPathMatReal_def, fvPathMat_cons, map_intCast_mul_mat']; rfl
    rw [hcons, ← Matrix.mulVec_mulVec, ih htail, hstep_single]

/-- Every label `α : 𝒜` admits a Rauzy path `η` reaching a right end while transporting
`ietSympGen π α` to `ietSympGen (fvPathPerm η π) α`. -/
theorem exists_minimal_rvPath_rightEnd [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (α : 𝒜) :
    ∃ η : List Bool,
      (α = topRightLabel (fvPathPerm η π) ∨ α = botRightLabel (fvPathPerm η π)) ∧
      rvPathMap hπ hm η (ietSympGen π α) = ietSympGen (fvPathPerm η π) α := by
  classical
  have hex_len : ∃ n : ℕ, ∃ η : List Bool, η.length = n ∧
      (α = topRightLabel (fvPathPerm η π) ∨ α = botRightLabel (fvPathPerm η π)) := by
    obtain ⟨η, hη⟩ := exists_rvPath_rightEnd hπ hm α
    exact ⟨η.length, η, rfl, hη⟩
  let n₀ := Nat.find hex_len
  obtain ⟨η, hη_len, hη_end⟩ := Nat.find_spec hex_len
  have hnot : ∀ k < η.length,
      α ≠ topRightLabel (fvPathPerm (η.take k) π) ∧
      α ≠ botRightLabel (fvPathPerm (η.take k) π) := fun k hk ↦ by
    have hklt : k < n₀ := by omega
    have hmin := Nat.find_min hex_len hklt
    push Not at hmin
    have hlen_take : (η.take k).length = k := by simp [hk.le]
    exact hmin (η.take k) hlen_take
  have hfix := rvPathMat_mulVec_single_of_not_rightEnd α η hnot
  refine ⟨η, hη_end, ?_⟩
  ext β
  rw [rvPathMap_apply]
  change ((rvPathMatReal η π)ᵀ *ᵥ
      ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single α 1)) β =
    ((ietIntersectionMatrix (fvPathPerm η π)).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single α 1) β
  conv_lhs => rw [← hfix]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rvPathMatReal_congruence hπ hm η]

end CycleTransvections

/-! ### 3. Spanning, crossing connectivity, and Zariski density of monodromy -/

section MonodromyDensity

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

omit [Nonempty 𝒜] in
/-- The canonical vectors `{Ω^π e_α | α : 𝒜}` span `ietSymplecticSpace π`. -/
lemma span_ietSympGen [DecidableEq 𝒜] (π : PermPair 𝒜) :
    Submodule.span ℝ (Set.range (ietSympGen π)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨x, hx⟩ := mem_ietSymplecticSpace_iff.mp u.2
  have hu : u = ∑ α : 𝒜, x α • ietSympGen π α := by
    ext β
    rw [← hx, ietIntersectionMatrixReal_apply]
    have hx_sum : x = ∑ α : 𝒜, x α • Pi.single α (1 : ℝ) := by
      ext γ; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Submodule.coe_sum,
      SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, ietSympGen,
      ietIntersectionMatrixReal_apply]
  rw [hu]
  exact Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Crossing relation on labels: `α` and `β` cross iff `Ω^π_{α, β} ≠ 0`. -/
private def LabelsCross (π : PermPair 𝒜) (α β : 𝒜) : Prop :=
  ietIntersectionMatrix π α β ≠ 0

omit [Nonempty 𝒜] in
private lemma labelsCross_iff (π : PermPair 𝒜) (α β : 𝒜) :
    LabelsCross π α β ↔
      (π.top α < π.top β ∧ π.bot β < π.bot α) ∨
      (π.top β < π.top α ∧ π.bot α < π.bot β) := by
  unfold LabelsCross
  rw [ietIntersectionMatrix_apply]
  constructor
  · intro hne
    by_contra h
    push Not at h
    have h1 : ¬ (π.top α < π.top β ∧ π.bot β < π.bot α) :=
      fun hc ↦ (h.1 hc.1).not_gt hc.2
    have h2 : ¬ (π.top β < π.top α ∧ π.bot α < π.bot β) :=
      fun hc ↦ (h.2 hc.1).not_gt hc.2
    simp [h1, h2] at hne
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hnot : ¬ (π.top β < π.top α ∧ π.bot α < π.bot β) :=
        fun hc ↦ lt_asymm h1 hc.1
      simp [h1, h2, hnot]
    · have hnot : ¬ (π.top α < π.top β ∧ π.bot β < π.bot α) :=
        fun hc ↦ lt_asymm h1 hc.1
      simp [h1, h2, hnot]

omit [Nonempty 𝒜] in
private lemma labelsCross_symm (π : PermPair 𝒜) {α β : 𝒜} (h : LabelsCross π α β) :
    LabelsCross π β α := by
  rw [labelsCross_iff] at h ⊢; exact h.symm

omit [Nonempty 𝒜] in
private lemma not_labelsCross_bot_lt {π : PermPair 𝒜} {α β : 𝒜}
    (hnc : ¬ LabelsCross π α β) (htop : π.top α < π.top β) : π.bot α < π.bot β := by
  by_contra hge
  push Not at hge
  have hne : α ≠ β := fun h ↦ by subst h; exact lt_irrefl _ htop
  have hlt : π.bot β < π.bot α := lt_of_le_of_ne hge (fun h ↦ hne (π.bot.injective h).symm)
  exact hnc ((labelsCross_iff π α β).mpr (Or.inl ⟨htop, hlt⟩))

/-- The crossing graph on `𝒜` is connected whenever `π` is irreducible. -/
private lemma exists_crossing_chain {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (α β : 𝒜) :
    ∃ l : List 𝒜,
      (∀ i (hi : i + 1 < l.length), LabelsCross π l[i] l[i + 1]) ∧
      l.head? = some α ∧ l.getLast? = some β := by
  classical
  let α₀ : 𝒜 := π.top.symm ⟨0, Fintype.card_pos⟩
  let Reach : 𝒜 → Prop := fun γ ↦ ∃ l : List 𝒜,
    (∀ i (hi : i + 1 < l.length), LabelsCross π l[i] l[i + 1]) ∧
    l.head? = some α₀ ∧ l.getLast? = some γ
  have hα₀_reach : Reach α₀ := ⟨[α₀], fun i hi ↦ by simp at hi, rfl, rfl⟩
  have hstep : ∀ {x y : 𝒜}, Reach x → LabelsCross π x y → Reach y := by
    intro x y ⟨l, hchain, hhd, hlast⟩ hxy
    refine ⟨l ++ [y], fun i hi ↦ ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < l.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hchain i hlt
      · have hi_eq : i + 1 = l.length := by omega
        have hl_ne : l ≠ [] := fun h ↦ by rw [h] at hhd; simp at hhd
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast_eq : l[i] = x := by
          have := List.getLast?_eq_some_getLast hl_ne
          rw [hlast] at this
          have hx := Option.some.inj this
          have : l[i] = l.getLast hl_ne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [this, ← hx]
        have hy_eq : ([y])[i + 1 - l.length]'(by simp; omega) = y := by simp
        rw [hlast_eq, hy_eq]
        exact hxy
    · cases l with
      | nil => simp at hhd
      | cons a t => simpa using hhd
    · simp
  have hall_reach : ∀ γ : 𝒜, Reach γ := by
    by_contra hnot
    push Not at hnot
    let C : Finset 𝒜 := Finset.univ.filter fun γ ↦ Reach γ
    have hC_pos : 1 ≤ C.card := Finset.one_le_card.mpr
      ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀_reach⟩⟩
    obtain ⟨δ, hδ_not⟩ := hnot
    have hδ_notC : δ ∉ C := fun h ↦ hδ_not (Finset.mem_filter.mp h).2
    have hC_lt : C.card < Fintype.card 𝒜 := by
      have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦
        hδ_notC (h ▸ Finset.mem_univ δ)
      simpa [Finset.card_univ] using Finset.card_lt_card hss
    have htop_lt : ∀ x ∈ C, ∀ y ∉ C, π.top x < π.top y := by
      intro x hx y hy
      by_contra hge
      push Not at hge
      have hxy_ne : x ≠ y := fun h ↦ hy (h ▸ hx)
      have hyx : π.top y < π.top x :=
        lt_of_le_of_ne hge (fun h ↦ hxy_ne (π.top.injective h).symm)
      obtain ⟨l, hchain, hhd, hlast⟩ := (Finset.mem_filter.mp hx).2
      have hreach_l : ∀ i (hi : i < l.length), Reach l[i] := by
        intro i hi
        induction i with
        | zero =>
          have h0 : l[0] = α₀ := by
            cases l with
            | nil => simp at hi
            | cons a t => simpa using Option.some.inj hhd
          rw [h0]; exact hα₀_reach
        | succ k ih =>
          exact hstep (ih (by omega)) (hchain k hi)
      have hstay : ∀ i (hi : i < l.length), π.top l[i] < π.top y := by
        intro i hi
        induction i with
        | zero =>
          have h0 : l[0] = α₀ := by
            cases l with
            | nil => simp at hi
            | cons a t => simpa using Option.some.inj hhd
          rw [h0]
          have hne0 : y ≠ α₀ := fun h ↦ hy (h ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hα₀_reach⟩)
          have h0val : (π.top α₀ : ℕ) = 0 := by simp [α₀]
          have hy_ne0 : (π.top y : ℕ) ≠ 0 :=
            fun h ↦ hne0 (π.top.injective (Fin.ext (by omega)))
          rw [Fin.lt_def, h0val]; omega
        | succ k ih =>
          have hprev_lt : π.top l[k] < π.top y := ih (by omega)
          have hk_C : l[k] ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_l k (by omega)⟩
          have hk1_C : l[k + 1] ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_l (k + 1) hi⟩
          have hnc_k : ¬ LabelsCross π l[k] y := fun hc ↦
            hy (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hstep (Finset.mem_filter.mp hk_C).2 hc⟩)
          have hbot_k : π.bot l[k] < π.bot y := not_labelsCross_bot_lt hnc_k hprev_lt
          by_contra hge1
          push Not at hge1
          have hne1 : l[k + 1] ≠ y := fun h ↦ hy (h ▸ hk1_C)
          have htop_y1 : π.top y < π.top l[k + 1] :=
            lt_of_le_of_ne hge1 (fun h ↦ hne1 (π.top.injective h).symm)
          have hnc_1 : ¬ LabelsCross π y l[k + 1] := fun hc ↦
            hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hstep (Finset.mem_filter.mp hk1_C).2 (labelsCross_symm π hc)⟩)
          have hbot_y1 : π.bot y < π.bot l[k + 1] := not_labelsCross_bot_lt hnc_1 htop_y1
          have hcross := (labelsCross_iff π l[k] l[k + 1]).mp (hchain k hi)
          have htop_ord : π.top l[k] < π.top l[k + 1] := lt_trans hprev_lt htop_y1
          have hbot_ord : π.bot l[k] < π.bot l[k + 1] := lt_trans hbot_k hbot_y1
          rcases hcross with ⟨_, hbad⟩ | ⟨hbad, _⟩
          · exact lt_asymm hbot_ord hbad
          · exact lt_asymm htop_ord hbad
      have hl_ne : l ≠ [] := fun h ↦ by rw [h] at hhd; simp at hhd
      have hx_last : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one) =
          x := by
        have := List.getLast?_eq_some_getLast hl_ne
        rw [hlast] at this
        have hx' := Option.some.inj this
        rw [← List.getLast_eq_getElem hl_ne, ← hx']
      have hbad := hstay (l.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one)
      rw [hx_last] at hbad
      exact lt_asymm hyx hbad
    have hbot_lt : ∀ x ∈ C, ∀ y ∉ C, π.bot x < π.bot y := fun x hx y hy ↦ by
      have hnc : ¬ LabelsCross π x y := fun hc ↦
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep (Finset.mem_filter.mp hx).2 hc⟩)
      exact not_labelsCross_bot_lt hnc (htop_lt x hx y hy)
    have hfin_card : ∀ (m : Fin (Fintype.card 𝒜)),
        (Finset.univ.filter fun j : Fin (Fintype.card 𝒜) ↦ (j : ℕ) < (m : ℕ)).card =
          (m : ℕ) := by
      intro m
      let f : Fin (m : ℕ) → Fin (Fintype.card 𝒜) := fun k ↦ ⟨k.1, lt_trans k.2 m.2⟩
      have hfinj : Function.Injective f := fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin (Fintype.card 𝒜) → ℕ) hab)
      have himg : (Finset.univ.filter fun j : Fin (Fintype.card 𝒜) ↦ (j : ℕ) < (m : ℕ)) =
          Finset.image f Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
      rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hset_eq : ∀ (σ : 𝒜 ≃ Fin (Fintype.card 𝒜)),
        (∀ x ∈ C, ∀ y ∉ C, σ x < σ y) →
        {γ : 𝒜 | (σ γ : ℕ) < C.card} = (C : Set 𝒜) := by
      intro σ hlt
      ext γ
      simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · intro hγ
        by_contra hnotC
        have hsub : C ⊆ Finset.univ.filter fun x ↦ (σ x : ℕ) < (σ γ : ℕ) := fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt x hx γ hnotC⟩
        have hcard_flt : (Finset.univ.filter fun x ↦ (σ x : ℕ) < (σ γ : ℕ)).card =
            (σ γ : ℕ) := by
          have heq : (Finset.univ.filter fun x ↦ (σ x : ℕ) < (σ γ : ℕ)) =
              Finset.image σ.symm (Finset.univ.filter fun j : Fin (Fintype.card 𝒜) ↦
                (j : ℕ) < (σ γ : ℕ)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hx ↦ ⟨σ x, hx, σ.symm_apply_apply x⟩,
              fun ⟨j, hj, hjeq⟩ ↦ by subst hjeq; simpa using hj⟩
          rw [heq, Finset.card_image_of_injective _ σ.symm.injective, hfin_card (σ γ)]
        have hle := Finset.card_le_card hsub
        rw [hcard_flt] at hle
        omega
      · intro hγC
        have hsub : (Finset.univ.filter fun x ↦ (σ x : ℕ) ≤ (σ γ : ℕ)) ⊆ C := by
          intro x hx
          by_contra hxC
          have := hlt γ hγC x hxC
          have hle := (Finset.mem_filter.mp hx).2
          rw [Fin.lt_def] at this; omega
        have hcard_flt : (Finset.univ.filter fun x ↦ (σ x : ℕ) ≤ (σ γ : ℕ)).card =
            (σ γ : ℕ) + 1 := by
          have heq : (Finset.univ.filter fun x ↦ (σ x : ℕ) ≤ (σ γ : ℕ)) =
              Finset.image σ.symm (Finset.univ.filter fun j : Fin (Fintype.card 𝒜) ↦
                (j : ℕ) ≤ (σ γ : ℕ)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hx ↦ ⟨σ x, hx, σ.symm_apply_apply x⟩,
              fun ⟨j, hj, hjeq⟩ ↦ by subst hjeq; simpa using hj⟩
          rw [heq, Finset.card_image_of_injective _ σ.symm.injective]
          have hle_eq : (Finset.univ.filter fun j : Fin (Fintype.card 𝒜) ↦
              (j : ℕ) ≤ (σ γ : ℕ)) =
              insert (σ γ) (Finset.univ.filter fun j : Fin (Fintype.card 𝒜) ↦
                (j : ℕ) < (σ γ : ℕ)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; rcases eq_or_lt_of_le h with h1 | h2
              · exact Or.inl (Fin.ext h1)
              · exact Or.inr h2
            · rintro (rfl | h)
              · exact le_rfl
              · exact h.le
          rw [hle_eq, Finset.card_insert_of_notMem (by simp), hfin_card (σ γ)]
        have hle := Finset.card_le_card hsub
        rw [hcard_flt] at hle
        omega
    exact isIrreduciblePermPair_iff.mp hπ C.card hC_pos hC_lt
      ((hset_eq π.top htop_lt).trans (hset_eq π.bot hbot_lt).symm)
  obtain ⟨l₁, hc₁, hhd₁, hlast₁⟩ := hall_reach α
  obtain ⟨l₂, hc₂, hhd₂, hlast₂⟩ := hall_reach β
  have hl₁_ne : l₁ ≠ [] := fun h ↦ by rw [h] at hhd₁; simp at hhd₁
  have hl₂_ne : l₂ ≠ [] := fun h ↦ by rw [h] at hhd₂; simp at hhd₂
  let r₁ := l₁.reverse
  have hr₁_ne : r₁ ≠ [] := by simp [r₁, hl₁_ne]
  have hr₁_hd : r₁.head? = some α := by rw [List.head?_reverse]; exact hlast₁
  have hr₁_last : r₁.getLast? = some α₀ := by rw [List.getLast?_reverse]; exact hhd₁
  have hr₁_chain : ∀ i (hi : i + 1 < r₁.length), LabelsCross π r₁[i] r₁[i + 1] := by
    intro i hi
    simp only [r₁, List.length_reverse] at hi
    simp only [r₁, List.getElem_reverse]
    have hidx : l₁[l₁.length - 1 - (i + 1) + 1]'(by omega) =
        l₁[l₁.length - 1 - i]'(by omega) := by congr 1; omega
    have hcross := hc₁ (l₁.length - 1 - (i + 1)) (by omega)
    rw [hidx] at hcross
    exact labelsCross_symm π hcross
  cases h₂eq : l₂ with
  | nil => exact (hl₂_ne h₂eq).elim
  | cons a t =>
    rw [h₂eq] at hhd₂ hlast₂ hc₂
    have ha_eq : a = α₀ := Option.some.inj hhd₂
    subst ha_eq
    refine ⟨r₁ ++ t, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [List.length_append] at hi
      by_cases h1 : i + 1 < r₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hr₁_chain i h1
      · by_cases h2 : i + 1 = r₁.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast_eq : r₁[i] = α₀ := by
            have := List.getLast?_eq_some_getLast hr₁_ne
            rw [hr₁_last] at this
            have h := Option.some.inj this
            rw [h, List.getLast_eq_getElem]; congr 1; omega
          have ht0 : t[i + 1 - r₁.length]'(by omega) = (α₀ :: t)[1]'(by simp; omega) := by
            simp [h2]
          rw [hlast_eq, ht0]
          exact hc₂ 0 (by simp; omega)
        · have hge : r₁.length ≤ i := by omega
          rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
          have hc := hc₂ (i - r₁.length + 1) (by simp; omega)
          have hidx1 : (α₀ :: t)[i - r₁.length + 1]'(by simp; omega) =
              t[i - r₁.length]'(by omega) := rfl
          have hidx2 : (α₀ :: t)[i - r₁.length + 1 + 1]'(by simp; omega) =
              t[i + 1 - r₁.length]'(by omega) := by
            simp only [List.getElem_cons_succ]; congr 1; omega
          rwa [hidx1, hidx2] at hc
    · cases hr : r₁ with
      | nil => exact (hr₁_ne hr).elim
      | cons x xs => rw [hr] at hr₁_hd; simpa using hr₁_hd
    · cases t with
      | nil =>
        simp only [List.append_nil]
        have hβ : β = α₀ := (Option.some.inj (by simpa using hlast₂)).symm
        rw [hβ]; exact hr₁_last
      | cons b bs =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]
        simpa using hlast₂

/-- The non-orthogonality graph on `{Ω^π e_α | α : 𝒜}` is connected. -/
lemma isSympConnected_ietSympGen [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) :
    IsSympConnected (ietSymplecticForm π) (Set.range (ietSympGen π)) := by
  rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
  obtain ⟨l, hchain, hhd, hlast⟩ := exists_crossing_chain hπ α β
  refine ⟨l.map (ietSympGen π), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨γ, rfl⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    rw [ietSymplecticForm_ietSympGen_pair]
    exact_mod_cast hchain i hi
  · rw [List.head?_map, hhd]; rfl
  · rw [List.getLast?_map, hlast]; rfl

/-- Subgroup of `Sp(2g, ℝ)` generated by a subset `S ⊆ Sp(2g, ℝ)` using `sympMatInv`. -/
def spGeneratedGroup {g : ℕ} (S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) :
    Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :=
  {A | ∃ l : List (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ),
    (∀ M ∈ l, M ∈ S ∨ ∃ B ∈ S, M = sympMatInv B) ∧ A = l.prod}

private lemma sympMatInv_one (g : ℕ) :
    sympMatInv (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) = 1 := by
  rw [sympMatInv_def, Matrix.transpose_one, Matrix.mul_one, stdSympMat_mul_self, neg_neg]

private lemma sympMatInv_mul_eq {g : ℕ} (A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    sympMatInv (A * B) = sympMatInv B * sympMatInv A := by
  rw [sympMatInv_def, sympMatInv_def, sympMatInv_def, Matrix.transpose_mul]
  calc -(stdSympMat g * (Bᵀ * Aᵀ) * stdSympMat g)
      = -(stdSympMat g * Bᵀ * (-stdSympMat g * stdSympMat g) * Aᵀ * stdSympMat g) := by
        rw [Matrix.neg_mul, stdSympMat_mul_self, neg_neg, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = -(stdSympMat g * Bᵀ * stdSympMat g) * -(stdSympMat g * Aᵀ * stdSympMat g) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma sympMatInv_sympMatInv {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    sympMatInv (sympMatInv A) = A := by
  rw [sympMatInv_def, sympMatInv_def, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, stdSympMat_transpose]
  have h1 : (-(stdSympMat g) * (A * -(stdSympMat g))) =
      stdSympMat g * A * stdSympMat g := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [h1, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  calc stdSympMat g * (stdSympMat g * A * stdSympMat g) * stdSympMat g
      = (stdSympMat g * stdSympMat g) * A * (stdSympMat g * stdSympMat g) := by
        simp only [Matrix.mul_assoc]
    _ = A := by
        rw [stdSympMat_mul_self, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
          Matrix.mul_one, neg_neg]

private lemma spGeneratedGroup_isSymp {g : ℕ} {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hS : ∀ A ∈ S, IsSympMat g A) {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : A ∈ spGeneratedGroup S) : IsSympMat g A := by
  obtain ⟨l, hl, rfl⟩ := hA
  induction l with
  | nil => exact isSympMat_one g
  | cons M t ih =>
    rw [List.prod_cons]
    refine isSympMat_mul ?_ (ih fun N hN ↦ hl N (List.mem_cons_of_mem M hN))
    rcases hl M List.mem_cons_self with hM | ⟨B, hB, rfl⟩
    · exact hS M hM
    · exact isSympMat_sympMatInv (hS B hB)

private lemma spGeneratedGroup_one {g : ℕ} (S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) :
    1 ∈ spGeneratedGroup S := ⟨[], by simp, rfl⟩

private lemma spGeneratedGroup_mem {g : ℕ} {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : A ∈ S) : A ∈ spGeneratedGroup S :=
  ⟨[A], fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact Or.inl hA, by simp⟩

private lemma spGeneratedGroup_mul {g : ℕ} {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    {A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : A ∈ spGeneratedGroup S) (hB : B ∈ spGeneratedGroup S) :
    A * B ∈ spGeneratedGroup S := by
  obtain ⟨l₁, hl₁, rfl⟩ := hA
  obtain ⟨l₂, hl₂, rfl⟩ := hB
  exact ⟨l₁ ++ l₂, fun M hM ↦ (List.mem_append.mp hM).elim (hl₁ M) (hl₂ M),
    (List.prod_append).symm⟩

private lemma spGeneratedGroup_inv {g : ℕ} {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : A ∈ spGeneratedGroup S) :
    sympMatInv A ∈ spGeneratedGroup S := by
  obtain ⟨l, hl, rfl⟩ := hA
  induction l with
  | nil => rw [List.prod_nil, sympMatInv_one]; exact spGeneratedGroup_one S
  | cons M t ih =>
    rw [List.prod_cons, sympMatInv_mul_eq]
    refine spGeneratedGroup_mul (ih fun N hN ↦ hl N (List.mem_cons_of_mem M hN)) ?_
    rcases hl M List.mem_cons_self with hM | ⟨B, hB, rfl⟩
    · exact ⟨[sympMatInv M], fun N hN ↦ by
        rw [List.mem_singleton.mp hN]; exact Or.inr ⟨M, hM, rfl⟩, by simp⟩
    · rw [sympMatInv_sympMatInv]; exact spGeneratedGroup_mem hB

private lemma spGeneratedGroup_subset {g : ℕ} {S Z : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hSZ : S ⊆ Z) (h1 : 1 ∈ Z) (hmul : ∀ A ∈ Z, ∀ B ∈ Z, A * B ∈ Z)
    (hinv : ∀ A ∈ S, sympMatInv A ∈ Z) : spGeneratedGroup S ⊆ Z := by
  rintro A ⟨l, hl, rfl⟩
  induction l with
  | nil => exact h1
  | cons M t ih =>
    rw [List.prod_cons]
    refine hmul M ?_ t.prod (ih fun N hN ↦ hl N (List.mem_cons_of_mem M hN))
    rcases hl M List.mem_cons_self with hM | ⟨B, hB, rfl⟩
    · exact hSZ hM
    · exact hinv B hB

/-- Semigroup of all Rauzy loop matrices in `Sp(2g, ℝ)` based at `π`. -/
def rvLoopSemigroup {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) :
    Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :=
  {A | ∃ (γ : List Bool) (hloop : fvPathPerm γ π = π), A = rvLoopMatSp hπ hm e hloop}

/-- The full Rauzy–Veech loop group based at `π` is Zariski-dense in `Sp(2g, ℝ)`. -/
theorem isZariskiDenseInSp_rvLoopGroup {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) :
    IsZariskiDenseInSp g (spGeneratedGroup (rvLoopSemigroup hπ hm e)) := by
  classical
  let S := rvLoopSemigroup hπ hm e
  let G := spGeneratedGroup S
  have hS_symp : ∀ A ∈ S, IsSympMat g A := by
    rintro A ⟨γ, hloop, rfl⟩
    exact isSympMat_rvLoopMatSp hπ hm e he hloop
  let X : Set (Fin (2 * g) → ℝ) := e '' Set.range (ietSympGen π)
  have hX_span : Submodule.span ℝ X = ⊤ := by
    have h1 : Submodule.span ℝ (e '' Set.range (ietSympGen π)) =
        Submodule.map e.toLinearMap (Submodule.span ℝ (Set.range (ietSympGen π))) :=
      (LinearMap.map_span e.toLinearMap _).symm
    rw [h1, span_ietSympGen π, Submodule.map_top, LinearEquiv.range]
  have hX_conn : IsSympConnected (stdSympForm g) X := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨l, hl_mem, hl_chain, hl_hd, hl_last⟩ := isSympConnected_ietSympGen hπ u hu v hv
    refine ⟨l.map e, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact ⟨w, hl_mem w hw, rfl⟩
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map, he]
      exact hl_chain i hi
    · rw [List.head?_map, hl_hd]; rfl
    · rw [List.getLast?_map, hl_last]; rfl
  have hG_trans :
      ∀ x ∈ X, stdTransvectionMat g 1 x ∈ G ∨ stdTransvectionMat g (-1) x ∈ G := by
    rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
    obtain ⟨η, hη_end, hη_gen⟩ := exists_minimal_rvPath_rightEnd hπ hm α
    obtain ⟨η', hη'_ret⟩ := exists_rvReturnPath hπ hm η
    set π' := fvPathPerm η π
    have hπ' : IsIrreduciblePermPair π' := isIrred_fvPathPerm hπ hm η
    have hloop₁ : fvPathPerm (η ++ η') π = π := hη'_ret
    have hconj : ∀ (γc : List Bool) (hγc : fvPathPerm γc π' = π') (t : ℝ),
        rvLoopEnd hπ' hm hγc = sympTransvection (ietSymplecticForm π') t (ietSympGen π' α) →
        stdTransvectionMat g t (e (ietSympGen π α)) ∈ G := by
      intro γc hγc t hTc
      have hloop₂ : fvPathPerm (η ++ γc ++ η') π = π := by
        rw [fvPathPerm_append, fvPathPerm_append, hγc]
        simpa [fvPathPerm_append] using hη'_ret
      let M₁ := rvLoopMatSp hπ hm e hloop₁
      let M₂ := rvLoopMatSp hπ hm e hloop₂
      have hM₁_mem : M₁ ∈ S := ⟨η ++ η', hloop₁, rfl⟩
      have hM₂_mem : M₂ ∈ S := ⟨η ++ γc ++ η', hloop₂, rfl⟩
      have hprod_mem : sympMatInv M₁ * M₂ ∈ G :=
        spGeneratedGroup_mul (spGeneratedGroup_inv (spGeneratedGroup_mem hM₁_mem))
          (spGeneratedGroup_mem hM₂_mem)
      have hprod_eq : sympMatInv M₁ * M₂ = stdTransvectionMat g t (e (ietSympGen π α)) := by
        have hM₁_symp : IsSympMat g M₁ := hS_symp M₁ hM₁_mem
        rw [← sympCoordMat_transvection e he t (ietSympGen π α)]
        have hmul : M₁ * sympCoordMat e
            (sympTransvection (ietSymplecticForm π) t (ietSympGen π α)) = M₂ := by
          dsimp only [M₁, M₂]
          rw [rvLoopMatSp_def, rvLoopMatSp_def, ← sympCoordMat_comp]
          congr 1
          ext u β
          simp only [LinearMap.comp_apply, rvLoopEnd_apply]
          have hmat₁ : (rvPathMatReal (η ++ η') π)ᵀ =
              (rvPathMatReal η' π')ᵀ * (rvPathMatReal η π)ᵀ := by
            rw [rvPathMatReal_append, Matrix.transpose_mul]
          have hmat₂ : (rvPathMatReal (η ++ γc ++ η') π)ᵀ =
              (rvPathMatReal η' π')ᵀ * (rvPathMatReal γc π')ᵀ *
                (rvPathMatReal η π)ᵀ := by
            rw [rvPathMatReal_append, rvPathMatReal_append, fvPathPerm_append, hγc,
              Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
          have hconj_v :
              rvPathMap hπ hm η (sympTransvection (ietSymplecticForm π) t (ietSympGen π α) u) =
              sympTransvection (ietSymplecticForm π') t (ietSympGen π' α)
                (rvPathMap hπ hm η u) := by
            simp only [sympTransvection_apply, map_add, map_smul, hη_gen]
            rw [← ietSymplecticForm_rvPathMap hπ hm η (ietSympGen π α) u, hη_gen]
          have hconj_val := congrArg (fun w : ietSymplecticSpace π' ↦ (w : 𝒜 → ℝ)) hconj_v
          rw [rvPathMap_apply, ← hTc, rvLoopEnd_apply, rvPathMap_apply] at hconj_val
          rw [hmat₁, hmat₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hconj_val]
        calc sympMatInv M₁ * M₂
            = sympMatInv M₁ * (M₁ * sympCoordMat e
                (sympTransvection (ietSymplecticForm π) t (ietSympGen π α))) := by rw [← hmul]
          _ = (sympMatInv M₁ * M₁) * sympCoordMat e
                (sympTransvection (ietSymplecticForm π) t (ietSympGen π α)) :=
              (Matrix.mul_assoc _ _ _).symm
          _ = sympCoordMat e (sympTransvection (ietSymplecticForm π) t (ietSympGen π α)) := by
              rw [sympMatInv_mul hM₁_symp, Matrix.one_mul]
      rwa [← hprod_eq]
    rcases hη_end with htop | hbot
    · left
      exact hconj _ (rvPathPerm_replicate_false π') 1 (by
        rw [rvLoopEnd_replicate_false hπ' hm, ← htop])
    · right
      exact hconj _ (rvPathPerm_replicate_true π') (-1) (by
        rw [rvLoopEnd_replicate_true hπ' hm, ← hbot])
  exact isZariskiDenseInSp_of_transvections (fun A hA ↦ spGeneratedGroup_isSymp hS_symp hA)
    (spGeneratedGroup_one S) (fun A hA B hB ↦ spGeneratedGroup_mul hA hB)
    (fun A hA ↦ spGeneratedGroup_inv hA) hX_span hX_conn hG_trans

/-- Nonempty concatenations of first-return words to `(π, γ₀)`. -/
def rvFirstReturnWords (π : PermPair 𝒜) (γ₀ : List Bool) : Set (List Bool) :=
  {w | ∃ l : List (List Bool),
    l ≠ [] ∧ (∀ η ∈ l, IsFirstReturnWord π γ₀ η) ∧ w = l.flatten}

lemma rvFirstReturnWords_loop {π : PermPair 𝒜} {γ₀ w : List Bool}
    (hw : w ∈ rvFirstReturnWords π γ₀) : fvPathPerm w π = π := by
  obtain ⟨l, -, hl, rfl⟩ := hw
  induction l with
  | nil => rfl
  | cons η t ih =>
    rw [List.flatten_cons, fvPathPerm_append, (hl η List.mem_cons_self).2.1]
    exact ih fun η' hη' ↦ hl η' (List.mem_cons_of_mem η hη')

lemma rvFirstReturnWords_append {π : PermPair 𝒜} {γ₀ w₁ w₂ : List Bool}
    (hw₁ : w₁ ∈ rvFirstReturnWords π γ₀) (hw₂ : w₂ ∈ rvFirstReturnWords π γ₀) :
    w₁ ++ w₂ ∈ rvFirstReturnWords π γ₀ := by
  obtain ⟨l₁, hl₁_ne, hl₁, rfl⟩ := hw₁
  obtain ⟨l₂, -, hl₂, rfl⟩ := hw₂
  refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁_ne l₂, ?_,
    (List.flatten_append).symm⟩
  intro η hη
  exact (List.mem_append.mp hη).elim (hl₁ η) (hl₂ η)

/-- Every Rauzy loop at `π` starting with an unbordered loop `γ₀` decomposes as a nonempty
concatenation of first-return words to `(π, γ₀)`. -/
theorem mem_rvFirstReturnWords_of_prefix_loop {π : PermPair 𝒜} {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) :
    ∀ w : List Bool,
      γ₀ <+: w → fvPathPerm w π = π → w ∈ rvFirstReturnWords π γ₀ := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro hpref hloop
    by_cases hfr : IsFirstReturnWord π γ₀ w
    · exact ⟨[w], List.cons_ne_nil _ _,
        fun η hη ↦ by rwa [List.mem_singleton.mp hη], by simp⟩
    · rw [isFirstReturnWord_iff] at hfr
      have hnot : ¬ ∀ k : ℕ, 1 ≤ k → k < w.length →
          ¬ (fvPathPerm (w.take k) π = π ∧ ((w ++ γ₀).drop k).take γ₀.length = γ₀) :=
        fun h ↦ hfr ⟨hpref, hloop, h⟩
      push Not at hnot
      obtain ⟨k, hk1, hklt, hkperm, hkdrop⟩ := hnot
      have hge_len : γ₀.length ≤ k := by
        by_contra hlt_len
        push Not at hlt_len
        obtain ⟨t, rfl⟩ := hpref
        have htake := congrArg (List.take (γ₀.length - k)) hkdrop
        rw [List.take_take, min_eq_left (by omega)] at htake
        have h1 : (((γ₀ ++ t ++ γ₀).drop k).take (γ₀.length - k)) = γ₀.drop k := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp)]
          simp
        rw [h1] at htake
        exact hunb.2 k hk1 hlt_len htake
      have hk_add : k + γ₀.length ≤ w.length := by
        by_contra hgt_len
        push Not at hgt_len
        let r := w.length - k
        have hr1 : 1 ≤ r := by omega
        have hrlt : r < γ₀.length := by omega
        have hdrop_eq : (w ++ γ₀).drop k = w.drop k ++ γ₀ :=
          List.drop_append_of_le_length hklt.le
        rw [hdrop_eq] at hkdrop
        have htake_eq : (w.drop k ++ γ₀).take γ₀.length =
            w.drop k ++ γ₀.take (γ₀.length - r) := by
          rw [List.take_append]
          have hlen_dk : (w.drop k).length = r := by simp [r]
          rw [List.take_of_length_le (by omega), hlen_dk]
        rw [htake_eq] at hkdrop
        have hdrop_r := congrArg (List.drop r) hkdrop
        have hleft : (w.drop k ++ γ₀.take (γ₀.length - r)).drop r =
            γ₀.take (γ₀.length - r) := by
          have hlen_dk : (w.drop k).length = r := by simp [r]
          rw [List.drop_append_of_le_length hlen_dk.ge, ← hlen_dk, List.drop_length,
            List.nil_append]
        rw [hleft] at hdrop_r
        exact hunb.2 r hr1 hrlt hdrop_r.symm
      let u := w.take k
      let v := w.drop k
      have huv : u ++ v = w := List.take_append_drop k w
      have hu_len : u.length < n := by simp [u, hlen.symm, hklt.le, hklt]
      have hv_len : v.length < n := by simp [v, hlen.symm]; omega
      have hu_pref : γ₀ <+: u := by
        obtain ⟨t, rfl⟩ := hpref
        refine ⟨t.take (k - γ₀.length), ?_⟩
        dsimp only [u]
        rw [List.take_append, List.take_of_length_le hge_len]
      have hv_pref : γ₀ <+: v := by
        have h1 : ((w ++ γ₀).drop k).take γ₀.length = v.take γ₀.length := by
          rw [List.drop_append_of_le_length hklt.le,
            List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        rw [h1] at hkdrop
        refine ⟨v.drop γ₀.length, ?_⟩
        conv_lhs => arg 1; rw [← hkdrop]
        exact List.take_append_drop γ₀.length v
      have hv_loop : fvPathPerm v π = π := by
        have h1 : fvPathPerm (u ++ v) π = π := by rw [huv, hloop]
        rwa [fvPathPerm_append, hkperm] at h1
      have hu_mem := ih u.length hu_len u rfl hu_pref hkperm
      have hv_mem := ih v.length hv_len v rfl hv_pref hv_loop
      rw [← huv]
      exact rvFirstReturnWords_append hu_mem hv_mem

/-- First-return symplectic semigroup in `Sp(2g, ℝ)` generated by all first-return words to
`(π, γ₀)`. -/
def rvFirstReturnSemigroup {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) (γ₀ : List Bool) :
    Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :=
  {A | ∃ (w : List Bool) (hw : w ∈ rvFirstReturnWords π γ₀),
    A = rvLoopMatSp hπ hm e (rvFirstReturnWords_loop hw)}

lemma isSympMat_of_mem_rvFirstReturnSemigroup {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    (γ₀ : List Bool) {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : A ∈ rvFirstReturnSemigroup hπ hm e γ₀) : IsSympMat g A := by
  obtain ⟨w, hw, rfl⟩ := hA
  exact isSympMat_rvLoopMatSp hπ hm e he (rvFirstReturnWords_loop hw)

lemma rvFirstReturnSemigroup_mul {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) (γ₀ : List Bool)
    {A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : A ∈ rvFirstReturnSemigroup hπ hm e γ₀)
    (hB : B ∈ rvFirstReturnSemigroup hπ hm e γ₀) :
    A * B ∈ rvFirstReturnSemigroup hπ hm e γ₀ := by
  obtain ⟨w₁, hw₁, rfl⟩ := hA
  obtain ⟨w₂, hw₂, rfl⟩ := hB
  refine ⟨w₂ ++ w₁, rvFirstReturnWords_append hw₂ hw₁, ?_⟩
  exact (rvLoopMatSp_append hπ hm e (rvFirstReturnWords_loop hw₂)
    (rvFirstReturnWords_loop hw₁)).symm

/-- **Zariski Density of the First-Return Rauzy–Veech Symplectic Semigroup**: for any irreducible
permutation pair `π` (`2 ≤ |𝒜|`) and any unbordered loop `γ₀` at `π`, the first-return
symplectic semigroup `rvFirstReturnSemigroup hπ hm e γ₀` is Zariski-dense in `Sp(2g, ℝ)`. -/
theorem isZariskiDenseInSp_rvFirstReturnSemigroup {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) (hγ₀_loop : fvPathPerm γ₀ π = π) :
    IsZariskiDenseInSp g (rvFirstReturnSemigroup hπ hm e γ₀) := by
  let S₀ := rvFirstReturnSemigroup hπ hm e γ₀
  have hγ₀_fr : γ₀ ∈ rvFirstReturnWords π γ₀ :=
    ⟨[γ₀], List.cons_ne_nil _ _, fun η hη ↦ by
      rw [List.mem_singleton.mp hη]; exact isFirstReturnWord_self hunb hγ₀_loop, by simp⟩
  have hM₀_mem : rvLoopMatSp hπ hm e hγ₀_loop ∈ S₀ := ⟨γ₀, hγ₀_fr, rfl⟩
  have hS₀_symp : ∀ A ∈ S₀, IsSympMat g A := fun _ hA ↦
    isSympMat_of_mem_rvFirstReturnSemigroup hπ hm e he γ₀ hA
  refine isZariskiDenseInSp_of_subsemigroup ⟨_, hM₀_mem⟩ hS₀_symp
    (fun A hA B hB ↦ rvFirstReturnSemigroup_mul hπ hm e γ₀ hA hB)
    (isZariskiDenseInSp_rvLoopGroup hπ hm e he) ?_
  intro Z hS₀Z h1Z hmulZ hinvS₀Z
  have hloop_sub : rvLoopSemigroup hπ hm e ⊆ Z := by
    rintro _ ⟨γ, hloop, rfl⟩
    have hpref : γ₀ <+: γ₀ ++ γ := List.prefix_append γ₀ γ
    have hloop_app : fvPathPerm (γ₀ ++ γ) π = π := by
      rw [fvPathPerm_append, hγ₀_loop, hloop]
    have hmem_fr := mem_rvFirstReturnWords_of_prefix_loop hunb (γ₀ ++ γ) hpref hloop_app
    have hprod_S₀ : rvLoopMatSp hπ hm e hloop * rvLoopMatSp hπ hm e hγ₀_loop ∈ S₀ :=
      ⟨γ₀ ++ γ, hmem_fr, (rvLoopMatSp_append hπ hm e hγ₀_loop hloop).symm⟩
    have hM₀_symp : IsSympMat g (rvLoopMatSp hπ hm e hγ₀_loop) :=
      isSympMat_rvLoopMatSp hπ hm e he hγ₀_loop
    have heq : (rvLoopMatSp hπ hm e hloop * rvLoopMatSp hπ hm e hγ₀_loop) *
        sympMatInv (rvLoopMatSp hπ hm e hγ₀_loop) = rvLoopMatSp hπ hm e hloop := by
      rw [Matrix.mul_assoc, mul_sympMatInv hM₀_symp, Matrix.mul_one]
    rw [← heq]
    exact hmulZ _ (hS₀Z hprod_S₀) _ (hinvS₀Z _ hM₀_mem)
  have hloop_inv : ∀ A ∈ rvLoopSemigroup hπ hm e, sympMatInv A ∈ Z := by
    rintro _ ⟨γ, hloop, rfl⟩
    have hpref : γ₀ <+: γ₀ ++ γ := List.prefix_append γ₀ γ
    have hloop_app : fvPathPerm (γ₀ ++ γ) π = π := by
      rw [fvPathPerm_append, hγ₀_loop, hloop]
    have hmem_fr := mem_rvFirstReturnWords_of_prefix_loop hunb (γ₀ ++ γ) hpref hloop_app
    have hprod_S₀ : rvLoopMatSp hπ hm e hloop * rvLoopMatSp hπ hm e hγ₀_loop ∈ S₀ :=
      ⟨γ₀ ++ γ, hmem_fr, (rvLoopMatSp_append hπ hm e hγ₀_loop hloop).symm⟩
    have hM₀_symp : IsSympMat g (rvLoopMatSp hπ hm e hγ₀_loop) :=
      isSympMat_rvLoopMatSp hπ hm e he hγ₀_loop
    have heq : rvLoopMatSp hπ hm e hγ₀_loop *
        sympMatInv (rvLoopMatSp hπ hm e hloop * rvLoopMatSp hπ hm e hγ₀_loop) =
        sympMatInv (rvLoopMatSp hπ hm e hloop) := by
      rw [sympMatInv_mul_eq, ← Matrix.mul_assoc, mul_sympMatInv hM₀_symp, Matrix.one_mul]
    rw [← heq]
    exact hmulZ _ (hS₀Z hM₀_mem) _ (hinvS₀Z _ hprod_S₀)
  exact spGeneratedGroup_subset hloop_sub h1Z hmulZ hloop_inv

/-- Strong irreducibility and strict proximality of the first-return Rauzy–Veech symplectic
semigroup on every fundamental representation `wedgeFund g k hkg` (`1 ≤ k ≤ g`). -/
theorem stronglyIrreducible_and_proximal_rvFirstReturnSemigroup {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) (hγ₀_loop : fvPathPerm γ₀ π = π) :
    let S := rvFirstReturnSemigroup hπ hm e γ₀
    (∀ (s : Finset (Submodule ℝ (wedgeFund g k hkg))),
      (∀ U ∈ s, U ≠ ⊤) →
      (∀ A (hA : A ∈ S), ∀ U ∈ s,
        Submodule.map
          (wedgeFundCLM hkg A
            (isSympMat_of_mem_rvFirstReturnSemigroup hπ hm e he γ₀ hA)).toLinearMap U ∈ s) →
      ∀ U ∈ s, U = ⊥) ∧
    (∃ (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hAS : A ∈ S)
      (μ : ℝ) (u w : wedgeFund g k hkg),
      0 < μ ∧ ‖u‖ = 1 ∧ ⟪w, u⟫_ℝ = 1 ∧
      wedgeFundCLM hkg A
        (isSympMat_of_mem_rvFirstReturnSemigroup hπ hm e he γ₀ hAS) u = μ • u ∧
      (wedgeFundCLM hkg A
        (isSympMat_of_mem_rvFirstReturnSemigroup hπ hm e he γ₀ hAS)).adjoint w = μ • w ∧
      (∀ x : wedgeFund g k hkg, ⟪w, x⟫_ℝ = 0 →
        ‖wedgeFundCLM hkg A
          (isSympMat_of_mem_rvFirstReturnSemigroup hπ hm e he γ₀ hAS) x‖ ≤
          (1 / 2) * μ * ‖x‖)) := by
  have hdense := isZariskiDenseInSp_rvFirstReturnSemigroup hπ hm e he hunb hγ₀_loop
  have hmul : ∀ A ∈ rvFirstReturnSemigroup hπ hm e γ₀,
      ∀ B ∈ rvFirstReturnSemigroup hπ hm e γ₀,
      A * B ∈ rvFirstReturnSemigroup hπ hm e γ₀ :=
    fun A hA B hB ↦ rvFirstReturnSemigroup_mul hπ hm e γ₀ hA hB
  refine ⟨fun s hs_top hs_inv U hU ↦ ?_, exists_strictlyProximal_wedgeFund hk1 hkg hdense hmul⟩
  classical
  let eqv := s.equivFin
  let V : Fin s.card → Submodule ℝ (wedgeFund g k hkg) := fun j ↦ (eqv.symm j).1
  have hV_top : ∀ j, V j ≠ ⊤ := fun j ↦ hs_top (eqv.symm j).1 (eqv.symm j).2
  have hV_inv : ∀ A (hAS : A ∈ rvFirstReturnSemigroup hπ hm e γ₀) (j : Fin s.card),
      ∀ v ∈ V j, ∃ j', wedgeFundOp hkg A (hdense.1 A hAS) v ∈ V j' := by
    intro A hAS j v hv
    have hmem : Submodule.map
        (wedgeFundCLM hkg A
          (isSympMat_of_mem_rvFirstReturnSemigroup hπ hm e he γ₀ hAS)).toLinearMap
        (V j) ∈ s := hs_inv A hAS (V j) (eqv.symm j).2
    refine ⟨eqv ⟨_, hmem⟩, ?_⟩
    simp only [V, Equiv.symm_apply_apply]
    exact ⟨v, hv, rfl⟩
  have hbot := stronglyIrreducible_wedgeFund hk1 hkg hdense V hV_top hV_inv (eqv ⟨U, hU⟩)
  simpa [V] using hbot

/-- Transposing a Zariski-dense subset of `Sp(2g, ℝ)` yields a Zariski-dense subset of
`Sp(2g, ℝ)`. -/
theorem isZariskiDenseInSp_transpose {g : ℕ}
    {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hdense : IsZariskiDenseInSp g S) :
    IsZariskiDenseInSp g (Matrix.transpose '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hAS, rfl⟩
    exact isSympMat_transpose (hdense.1 A hAS)
  · intro P hP A hA
    let Q : SympPoly g := MvPolynomial.rename Prod.swap P
    have heval : ∀ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ, evalMat Q M = evalMat P Mᵀ := by
      intro M
      simp only [Q, evalMat_def, MvPolynomial.eval_rename]
      rfl
    have hQ_S : ∀ B ∈ S, evalMat Q B = 0 := fun B hB ↦ by
      rw [heval B]; exact hP Bᵀ ⟨B, hB, rfl⟩
    have hQ_At := hdense.2 Q hQ_S Aᵀ (isSympMat_transpose hA)
    rw [heval Aᵀ, Matrix.transpose_transpose] at hQ_At
    exact hQ_At

end MonodromyDensity

end Dynamics
