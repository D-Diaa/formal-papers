module

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.Splitting
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Explicit Four-Dimensional Double-Form and Curvature-Structure Witnesses

In real dimension four (`EuclideanSpace ℝ (Fin 4)`), this module constructs explicit concrete
witnesses in `DoubleForm ℝ (EuclideanSpace ℝ (Fin 4)) 2 2` illustrating the theory of curvature
structures, self-dual/anti-self-dual splittings, and quadratic wedge-square identities:

* `DifferentialGeometry.DoubleForm.stdCurvatureWitness4`: the standard diagonal curvature
  structure `∑ s, b.exteriorPower 2 s ⊗ₜ[ℝ] b.exteriorPower 2 s` induced by the standard
  orthonormal basis `b := EuclideanSpace.basisFun (Fin 4) ℝ`, satisfying
  `R₀(u, w) = ⟪u 0, w 0⟫ * ⟪u 1, w 1⟫ - ⟪u 0, w 1⟫ * ⟪u 1, w 0⟫`, `⋆R₀ = R₀`, `(R₀)⁺₋ = 0`,
  `‖R₀‖² = 6`, `vol(R₀ ∧ R₀) = 6`, and `R₀² ≠ 0`.
* `DifferentialGeometry.DoubleForm.nonSymmWitness4`: a pure tensor `(e₀ ∧ e₁) ⊗ (e₂ ∧ e₃)` that is
  not a curvature structure (`¬ nonSymmWitness4.IsCurvatureStructure`).
* `DifferentialGeometry.DoubleForm.antiSelfDualCurvatureWitness4`: the curvature structure
  `(e₀ ∧ e₁) ⊗ (e₀ ∧ e₁) - (e₂ ∧ e₃) ⊗ (e₂ ∧ e₃)`, satisfying `‖R₁‖² = 2`, `⋆R₁ = -R₁`,
  `(R₁)⁺₊ = 0`, `(R₁)⁻⁻ = 0`, `(R₁)⁺₋ ≠ 0`, and `vol(R₁ ∧ R₁) = -2`.
-/

public section

noncomputable section

open Module exteriorPower
open scoped TensorProduct RealInnerProductSpace

namespace DifferentialGeometry

namespace DoubleForm

/-! ### 1. Private Basis-Evaluation Helpers -/

section PrivateHelpers

private lemma inner_basisFun_eq_ite (i j : Fin 4) :
    ⟪EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ j⟫ =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal i j

private lemma inner_ιMulti_two_basisFun (i j k l : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ⟪ιMulti ℝ 2 ![b i, b j], ιMulti ℝ 2 ![b k, b l]⟫ =
      (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  intro b
  rw [exteriorPower.inner_ιMulti_two, inner_basisFun_eq_ite, inner_basisFun_eq_ite,
    inner_basisFun_eq_ite, inner_basisFun_eq_ite]

private lemma inner_ιMulti_two_zero_one_self :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ⟪ιMulti ℝ 2 ![b 0, b 1], ιMulti ℝ 2 ![b 0, b 1]⟫ = 1 := by
  dsimp only; rw [inner_ιMulti_two_basisFun]; norm_num

private lemma inner_ιMulti_two_two_three_self :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ⟪ιMulti ℝ 2 ![b 2, b 3], ιMulti ℝ 2 ![b 2, b 3]⟫ = 1 := by
  dsimp only; rw [inner_ιMulti_two_basisFun]; norm_num

private lemma inner_ιMulti_two_zero_one_two_three :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ⟪ιMulti ℝ 2 ![b 0, b 1], ιMulti ℝ 2 ![b 2, b 3]⟫ = 0 := by
  dsimp only; rw [inner_ιMulti_two_basisFun]; norm_num

end PrivateHelpers

/-! ### 2. The Standard Self-Dual Curvature Witness in Dimension Four -/

/-- The standard diagonal `(2, 2)`-curvature structure on `EuclideanSpace ℝ (Fin 4)`, given by
`∑ s, b.exteriorPower 2 s ⊗ₜ[ℝ] b.exteriorPower 2 s` for `b := EuclideanSpace.basisFun (Fin 4) ℝ`.
-/
def stdCurvatureWitness4 : DoubleForm ℝ (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  ∑ s : Set.powersetCard (Fin 4) 2,
    (b.exteriorPower 2 s : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ⊗ₜ[ℝ]
      (b.exteriorPower 2 s : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))

/-- Definitional unfolding of `DoubleForm.stdCurvatureWitness4`. -/
theorem stdCurvatureWitness4_def :
    stdCurvatureWitness4 =
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      ∑ s : Set.powersetCard (Fin 4) 2,
        (b.exteriorPower 2 s : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ⊗ₜ[ℝ]
          (b.exteriorPower 2 s : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) := by rfl

/-- `DoubleForm.stdCurvatureWitness4` is a curvature structure. -/
@[simp]
theorem stdCurvatureWitness4_isCurvatureStructure :
    stdCurvatureWitness4.IsCurvatureStructure := by
  rw [isCurvatureStructure_iff, stdCurvatureWitness4_def]
  dsimp only
  change (transpose ℝ (EuclideanSpace ℝ (Fin 4)) 2 2).toLinearMap _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ transpose_tmul _ _

/-- Pointwise inner-product evaluation of `DoubleForm.stdCurvatureWitness4`:
`R₀(u, w) = ⟪u 0, w 0⟫ * ⟪u 1, w 1⟫ - ⟪u 0, w 1⟫ * ⟪u 1, w 0⟫`. -/
@[simp]
theorem stdCurvatureWitness4_eval (u w : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    stdCurvatureWitness4.eval u w =
      ⟪u 0, w 0⟫ * ⟪u 1, w 1⟫ - ⟪u 0, w 1⟫ * ⟪u 1, w 0⟫ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let B := b.exteriorPower 2
  have hsum : stdCurvatureWitness4.eval u w =
      ∑ s : Set.powersetCard (Fin 4) 2, ⟪ιMulti ℝ 2 u, B s⟫ * ⟪B s, ιMulti ℝ 2 w⟫ := by
    rw [stdCurvatureWitness4_def]
    dsimp only
    rw [BiForm.eval_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [BiForm.eval_tmul, real_inner_comm (B s) (ιMulti ℝ 2 u)]
  rw [hsum, B.sum_inner_mul_inner (ιMulti ℝ 2 u) (ιMulti ℝ 2 w)]
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hu, hw, exteriorPower.inner_ιMulti_two]
  rfl

/-- `DoubleForm.stdCurvatureWitness4` is nonzero. -/
theorem stdCurvatureWitness4_ne_zero : stdCurvatureWitness4 ≠ 0 := by
  intro h
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have h1 : stdCurvatureWitness4.eval ![b 0, b 1] ![b 0, b 1] = 1 := by
    rw [stdCurvatureWitness4_eval]
    dsimp [b]
    rw [inner_basisFun_eq_ite, inner_basisFun_eq_ite,
      inner_basisFun_eq_ite, inner_basisFun_eq_ite]
    norm_num
  rw [h, BiForm.eval_zero] at h1
  norm_num at h1

/-- Squared norm `⟪R₀, R₀⟫ = 6` of `DoubleForm.stdCurvatureWitness4`. -/
theorem inner_self_stdCurvatureWitness4 :
    ⟪stdCurvatureWitness4, stdCurvatureWitness4⟫ = 6 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let B := b.exteriorPower 2
  rw [stdCurvatureWitness4_def]
  dsimp only
  change ⟪∑ s : Set.powersetCard (Fin 4) 2, B s ⊗ₜ[ℝ] B s,
    ∑ t : Set.powersetCard (Fin 4) 2, B t ⊗ₜ[ℝ] B t⟫ = 6
  rw [sum_inner (𝕜 := ℝ)]
  simp_rw [inner_sum (𝕜 := ℝ), TensorProduct.inner_tmul, B.inner_eq_ite]
  have hterm : ∀ s : Set.powersetCard (Fin 4) 2,
      ∑ t : Set.powersetCard (Fin 4) 2,
        (if s = t then (1 : ℝ) else 0) * (if s = t then 1 else 0) = 1 := by
    intro s
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts.symm]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Set.powersetCard.card, Nat.card_fin, nsmul_eq_mul, mul_one]
  rw [show Nat.choose 4 2 = 6 by decide]
  norm_num

/-- `DoubleForm.stdCurvatureWitness4` is self-dual under `DoubleForm.hodgeStar`. -/
@[simp]
theorem hodgeStar_stdCurvatureWitness4
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    DoubleForm.hodgeStar h22 h22 stdCurvatureWitness4 = stdCurvatureWitness4 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) := b.toBasis.orientation
  have hcard : 2 + 2 = Fintype.card (Fin 4) := by decide
  rw [DoubleForm.hodgeStar_eq_biForm_hodgeStar o h22 h22, stdCurvatureWitness4_def]
  dsimp only
  change (BiForm.hodgeStar o o h22 h22).toLinearMap _ = _
  rw [map_sum]
  have hterm : ∀ s : Set.powersetCard (Fin 4) 2,
      (BiForm.hodgeStar o o h22 h22).toLinearMap
          (b.exteriorPower 2 s ⊗ₜ[ℝ] b.exteriorPower 2 s) =
        b.exteriorPower 2 (Set.powersetCard.compl hcard s) ⊗ₜ[ℝ]
          b.exteriorPower 2 (Set.powersetCard.compl hcard s) := by
    intro s
    rw [LinearEquiv.coe_toLinearMap, BiForm.hodgeStar_tmul, ← OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.toBasis_exteriorPower, o.hodgeStar_basis b rfl h22 s]
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
    rcases Int.units_eq_one_or (Set.powersetCard.sign s) with hs | hs <;>
      · rw [hs]; norm_num
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
  exact (Set.powersetCard.compl hcard).sum_comp
    (fun s ↦ b.exteriorPower 2 s ⊗ₜ[ℝ] b.exteriorPower 2 s)

/-- The mixed splitting component `(R₀)⁺₋` of `DoubleForm.stdCurvatureWitness4` vanishes for every
orientation on `EuclideanSpace ℝ (Fin 4)`. -/
@[simp]
theorem posNegPart_stdCurvatureWitness4 {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    BiForm.posNegPart o o h22 h22 stdCurvatureWitness4 = 0 :=
  (posNegPart_eq_zero_iff_hodgeStar_eq_self_of_isCurvatureStructure o h22 even_two
    stdCurvatureWitness4_isCurvatureStructure).mpr (hodgeStar_stdCurvatureWitness4 h22)

/-- The wedge square of `DoubleForm.stdCurvatureWitness4` has oriented volume `6`. -/
@[simp]
theorem volumeEquiv_wedge_stdCurvatureWitness4 {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    BiForm.volumeEquiv o o
        (BiForm.ofEq h22 h22
          (BiForm.wedge ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2 2 2 2
            stdCurvatureWitness4 stdCurvatureWitness4)) =
      6 := by
  rw [volumeEquiv_wedge_self_of_isCurvatureStructure o h22 even_two
      stdCurvatureWitness4_isCurvatureStructure,
    posNegPart_stdCurvatureWitness4 o h22, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
    ← real_inner_self_eq_norm_sq, inner_self_stdCurvatureWitness4]

/-- The second wedge power `BiForm.wedgePow stdCurvatureWitness4 2` is nonzero. -/
theorem wedgePow_stdCurvatureWitness4_two_ne_zero :
    BiForm.wedgePow stdCurvatureWitness4 2 ≠ 0 := by
  intro h
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  have h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hpow :
      BiForm.wedge ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2 2 2 2
          stdCurvatureWitness4 stdCurvatureWitness4 =
        BiForm.ofEq (by norm_num) (by norm_num) (BiForm.wedgePow stdCurvatureWitness4 2) := by
    calc
      BiForm.wedge ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2 2 2 2
          stdCurvatureWitness4 stdCurvatureWitness4
        = BiForm.wedge ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2 2 2 2
            (BiForm.ofEq (Nat.mul_one 2) (Nat.mul_one 2)
              (BiForm.wedgePow stdCurvatureWitness4 1))
            stdCurvatureWitness4 := by rw [BiForm.wedgePow_one]
      _ = BiForm.ofEq (by norm_num) (by norm_num)
            (BiForm.wedge ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
              (2 * 1) (2 * 1) 2 2 (BiForm.wedgePow stdCurvatureWitness4 1)
              stdCurvatureWitness4) := by
            rw [BiForm.wedge_ofEq_left (Nat.mul_one 2) (Nat.mul_one 2)]
      _ = BiForm.ofEq (by norm_num) (by norm_num) (BiForm.wedgePow stdCurvatureWitness4 2) := by
            rw [← BiForm.wedgePow_succ]
  have hvol := volumeEquiv_wedge_stdCurvatureWitness4 o h22
  rw [hpow, h, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero] at hvol
  norm_num at hvol

/-! ### 3. Non-Symmetric Double Form Witness in Dimension Four -/

/-- A non-symmetric `(2, 2)`-double form `(e₀ ∧ e₁) ⊗ (e₂ ∧ e₃)` on `EuclideanSpace ℝ (Fin 4)`. -/
def nonSymmWitness4 : DoubleForm ℝ (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  ιMulti ℝ 2 ![b 0, b 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 2, b 3]

/-- Definitional unfolding of `DoubleForm.nonSymmWitness4`. -/
theorem nonSymmWitness4_def :
    nonSymmWitness4 =
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      ιMulti ℝ 2 ![b 0, b 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 2, b 3] := by rfl

/-- `DoubleForm.nonSymmWitness4` is not a curvature structure. -/
@[simp]
theorem not_isCurvatureStructure_nonSymmWitness4 :
    ¬ nonSymmWitness4.IsCurvatureStructure := by
  intro h
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hev := (isCurvatureStructure_iff_eval nonSymmWitness4).mp h ![b 0, b 1] ![b 2, b 3]
  have hlhs : nonSymmWitness4.eval ![b 0, b 1] ![b 2, b 3] = 1 := by
    rw [nonSymmWitness4_def]
    dsimp only
    rw [BiForm.eval_tmul, inner_ιMulti_two_zero_one_self, inner_ιMulti_two_two_three_self,
      mul_one]
  have hrhs : nonSymmWitness4.eval ![b 2, b 3] ![b 0, b 1] = 0 := by
    rw [nonSymmWitness4_def]
    dsimp only
    rw [BiForm.eval_tmul, inner_ιMulti_two_zero_one_two_three, zero_mul]
  rw [hlhs, hrhs] at hev
  norm_num at hev

/-! ### 4. Anti-Self-Dual Curvature Witness in Dimension Four -/

/-- The anti-self-dual curvature structure `(e₀ ∧ e₁) ⊗ (e₀ ∧ e₁) - (e₂ ∧ e₃) ⊗ (e₂ ∧ e₃)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def antiSelfDualCurvatureWitness4 : DoubleForm ℝ (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  ιMulti ℝ 2 ![b 0, b 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 0, b 1] -
    ιMulti ℝ 2 ![b 2, b 3] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 2, b 3]

/-- Definitional unfolding of `DoubleForm.antiSelfDualCurvatureWitness4`. -/
theorem antiSelfDualCurvatureWitness4_def :
    antiSelfDualCurvatureWitness4 =
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      ιMulti ℝ 2 ![b 0, b 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 0, b 1] -
        ιMulti ℝ 2 ![b 2, b 3] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 2, b 3] := by rfl

/-- `DoubleForm.antiSelfDualCurvatureWitness4` is a curvature structure. -/
@[simp]
theorem antiSelfDualCurvatureWitness4_isCurvatureStructure :
    antiSelfDualCurvatureWitness4.IsCurvatureStructure := by
  rw [isCurvatureStructure_iff, antiSelfDualCurvatureWitness4_def]
  dsimp only
  change (transpose ℝ (EuclideanSpace ℝ (Fin 4)) 2 2).toLinearMap _ = _
  rw [map_sub, LinearEquiv.coe_coe, transpose_tmul, transpose_tmul]

/-- Squared norm `⟪R₁, R₁⟫ = 2` of `DoubleForm.antiSelfDualCurvatureWitness4`. -/
theorem inner_self_antiSelfDualCurvatureWitness4 :
    ⟪antiSelfDualCurvatureWitness4, antiSelfDualCurvatureWitness4⟫ = 2 := by
  rw [antiSelfDualCurvatureWitness4_def]
  dsimp only
  rw [TensorProduct.inner_def]
  simp only [map_sub, LinearMap.sub_apply, ← TensorProduct.inner_def, TensorProduct.inner_tmul]
  rw [inner_ιMulti_two_zero_one_self, inner_ιMulti_two_two_three_self,
    inner_ιMulti_two_zero_one_two_three,
    real_inner_comm (ιMulti ℝ 2 ![_, _]) (ιMulti ℝ 2 ![_, _]),
    inner_ιMulti_two_zero_one_two_three]
  norm_num

/-- `DoubleForm.antiSelfDualCurvatureWitness4` is nonzero. -/
theorem antiSelfDualCurvatureWitness4_ne_zero : antiSelfDualCurvatureWitness4 ≠ 0 := by
  intro h
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have h1 : antiSelfDualCurvatureWitness4.eval ![b 0, b 1] ![b 0, b 1] = 1 := by
    rw [antiSelfDualCurvatureWitness4_def]
    dsimp only [b]
    rw [BiForm.eval_sub, BiForm.eval_tmul, BiForm.eval_tmul, inner_ιMulti_two_zero_one_self,
      real_inner_comm (ιMulti ℝ 2 ![_, _]) (ιMulti ℝ 2 ![_, _]),
      inner_ιMulti_two_zero_one_two_three, mul_one, mul_zero, sub_zero]
  rw [h, BiForm.eval_zero] at h1
  norm_num at h1

/-- `DoubleForm.antiSelfDualCurvatureWitness4` is anti-self-dual under `DoubleForm.hodgeStar`. -/
@[simp]
theorem hodgeStar_antiSelfDualCurvatureWitness4
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    DoubleForm.hodgeStar h22 h22 antiSelfDualCurvatureWitness4 =
      -antiSelfDualCurvatureWitness4 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) := b.toBasis.orientation
  have h01 : o.hodgeStar h22 (ιMulti ℝ 2 ![b 0, b 1]) = ιMulti ℝ 2 ![b 2, b 3] :=
    o.hodgeStar_ιMulti_zero_one h22 rfl
  have h23 : o.hodgeStar h22 (ιMulti ℝ 2 ![b 2, b 3]) = ιMulti ℝ 2 ![b 0, b 1] := by
    rw [← h01, o.hodgeStar_hodgeStar_of_even even_two]
  rw [DoubleForm.hodgeStar_eq_biForm_hodgeStar o h22 h22, antiSelfDualCurvatureWitness4_def]
  change (BiForm.hodgeStar o o h22 h22).toLinearMap
      (ιMulti ℝ 2 ![b 0, b 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 0, b 1] -
        ιMulti ℝ 2 ![b 2, b 3] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 2, b 3]) =
    -(ιMulti ℝ 2 ![b 0, b 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 0, b 1] -
        ιMulti ℝ 2 ![b 2, b 3] ⊗ₜ[ℝ] ιMulti ℝ 2 ![b 2, b 3])
  rw [map_sub, LinearEquiv.coe_coe, BiForm.hodgeStar_tmul, BiForm.hodgeStar_tmul, h01, h23,
    ← neg_sub]

/-- The `(+, +)` splitting component `(R₁)⁺₊` of `DoubleForm.antiSelfDualCurvatureWitness4`
vanishes for every orientation on `EuclideanSpace ℝ (Fin 4)`. -/
@[simp]
theorem posPosPart_antiSelfDualCurvatureWitness4 {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    BiForm.posPosPart o o h22 h22 antiSelfDualCurvatureWitness4 = 0 := by
  have hstar : BiForm.hodgeStar o o h22 h22 antiSelfDualCurvatureWitness4 =
      -antiSelfDualCurvatureWitness4 := by
    rw [← DoubleForm.hodgeStar_eq_biForm_hodgeStar o h22 h22,
      hodgeStar_antiSelfDualCurvatureWitness4 h22]
  exact ((BiForm.hodgeStar_eq_neg_iff o o h22 h22 even_two even_two
    antiSelfDualCurvatureWitness4).mp hstar).1

/-- The `(-, -)` splitting component `(R₁)⁻₋` of `DoubleForm.antiSelfDualCurvatureWitness4`
vanishes for every orientation on `EuclideanSpace ℝ (Fin 4)`. -/
@[simp]
theorem negNegPart_antiSelfDualCurvatureWitness4 {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    BiForm.negNegPart o o h22 h22 antiSelfDualCurvatureWitness4 = 0 := by
  have hstar : BiForm.hodgeStar o o h22 h22 antiSelfDualCurvatureWitness4 =
      -antiSelfDualCurvatureWitness4 := by
    rw [← DoubleForm.hodgeStar_eq_biForm_hodgeStar o h22 h22,
      hodgeStar_antiSelfDualCurvatureWitness4 h22]
  exact ((BiForm.hodgeStar_eq_neg_iff o o h22 h22 even_two even_two
    antiSelfDualCurvatureWitness4).mp hstar).2

private lemma norm_sq_posNegPart_antiSelfDualCurvatureWitness4 {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    ‖BiForm.posNegPart o o h22 h22 antiSelfDualCurvatureWitness4‖ ^ 2 = 1 := by
  have h4 :=
    BiForm.norm_sq_eq_four_way o o h22 h22 even_two even_two antiSelfDualCurvatureWitness4
  rw [posPosPart_antiSelfDualCurvatureWitness4 o h22,
    negNegPart_antiSelfDualCurvatureWitness4 o h22,
    ← norm_posNegPart_eq_negPosPart_of_isCurvatureStructure o h22
      antiSelfDualCurvatureWitness4_isCurvatureStructure,
    ← real_inner_self_eq_norm_sq, inner_self_antiSelfDualCurvatureWitness4, norm_zero,
    zero_pow two_ne_zero, zero_add, add_zero] at h4
  linarith

/-- The mixed splitting component `(R₁)⁺₋` of `DoubleForm.antiSelfDualCurvatureWitness4` is
nonzero for every orientation on `EuclideanSpace ℝ (Fin 4)`. -/
theorem posNegPart_antiSelfDualCurvatureWitness4_ne_zero {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    BiForm.posNegPart o o h22 h22 antiSelfDualCurvatureWitness4 ≠ 0 := by
  intro h
  have h1 := norm_sq_posNegPart_antiSelfDualCurvatureWitness4 o h22
  rw [h, norm_zero, sq, mul_zero] at h1
  norm_num at h1

/-- The wedge square of `DoubleForm.antiSelfDualCurvatureWitness4` has oriented volume `-2`. -/
@[simp]
theorem volumeEquiv_wedge_antiSelfDualCurvatureWitness4 {m : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin m))
    (h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    BiForm.volumeEquiv o o
        (BiForm.ofEq h22 h22
          (BiForm.wedge ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2 2 2 2
            antiSelfDualCurvatureWitness4 antiSelfDualCurvatureWitness4)) =
      -2 := by
  rw [volumeEquiv_wedge_self_of_isCurvatureStructure o h22 even_two
      antiSelfDualCurvatureWitness4_isCurvatureStructure,
    norm_sq_posNegPart_antiSelfDualCurvatureWitness4 o h22, ← real_inner_self_eq_norm_sq,
    inner_self_antiSelfDualCurvatureWitness4]
  norm_num

end DoubleForm

end DifferentialGeometry
