module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Cohomology
public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Manifold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bott Gauge-Torus Unipotency, Zero-Twist Splitting, and Hirzebruch Parity Classification

This module bridges the gauge-torus quotient geometry of `GeneralizedBottManifold`
(`PaperLib.AlgebraicTopology.ToricTopology.BottTower.Manifold`) with the graded Borel–Hirzebruch
cohomology ring `GeneralizedBottTower.BottCohomologyRing`
(`PaperLib.AlgebraicTopology.ToricTopology.BottTower.Cohomology`) under standard Lean axioms.

1. **Effective gauge weights, unipotent exponent matrices, and gauge-torus automorphisms**:
   we define the combined diagonal-plus-twisting gauge weights `effGaugeWeight`, show that every
   coordinate-selection exponent matrix `effExponentUpperMatrix` is upper-triangular unipotent with
   determinant $1$ (`effExponent_upperTriangular_unipotent_simp`), and invert the stage-wise gauge
   action to construct continuous group automorphisms `effGaugeTorusEquiv` of `BottGaugeTorus h`.
2. **Zero-twist splitting of sphere quotients and graded cohomology rings**:
   we characterize trivial towers by vanishing of `effExponent`, prove exact orbit splitting
   `zeroTwist_orbitRel_iff` onto $\prod_i \mathbb{C}P^{n_i}$, construct the canonical weakly
   equivariant biholomorphism `zeroTwistBottWeakEquivariantDiffeomorph`, and establish
   `zeroTwistBottTower_prodSphere_isGradedRingEquiv` pairing geometric splitting with graded
   cohomology isomorphisms onto both the trivial tower and the pure-power quotient
   $R[X_0, \dots, X_{h-1}] / (X_0^{n_0 + 1}, \dots, X_{h-1}^{n_{h-1} + 1})$.
3. **Hirzebruch two-stage Bott towers and parity cohomology classification**:
   we specialize to the Hirzebruch surfaces $F_a = \mathbb{P}(\underline{\mathbb{C}} \oplus
   \mathcal{O}(-a)) \to \mathbb{C}P^1$ (`hirzebruchTower a`), establish their cohomology relations,
   nilradical characterization, shift isomorphisms, and rational triviality, and prove that any
   (even ungraded) ring isomorphism $H^*(F_a; \mathbb{Z}) \simeq H^*(F_b; \mathbb{Z})$ forces
   $a \equiv b \pmod{2}$, giving `hirzebruchTwoStage_parityCohomology_iso_iff` and
   `isZTrivial_hirzebruchTower_iff`.
4. **Concrete sharpness witnesses**:
   `hirzebruchSurface_bottStageTwo_witness` separates $F_0$, $F_1$, and $F_2$ across tower
   triviality, integral cohomology triviality, and rational cohomology triviality.

## Main declarations

- `AlgebraicTopology.BottTowerFibrationInterop.effGaugeWeight`,
  `AlgebraicTopology.BottTowerFibrationInterop.effExponentUpperMatrix`,
  `AlgebraicTopology.BottTowerFibrationInterop.effExponent_upperTriangular_unipotent_simp`,
  `AlgebraicTopology.BottTowerFibrationInterop.effGaugeTorusHom`,
  `AlgebraicTopology.BottTowerFibrationInterop.effGaugeTorusEquiv`: effective gauge weights,
  unipotent upper-triangular determinant identity, and continuous gauge-torus automorphisms.
- `AlgebraicTopology.BottTowerFibrationInterop.zeroTwist_orbitRel_iff`,
  `AlgebraicTopology.BottTowerFibrationInterop.zeroTwistBottWeakEquivariantDiffeomorph`,
  `AlgebraicTopology.BottTowerFibrationInterop.zeroTwistBottTower_prodSphere_isGradedRingEquiv`,
  `zeroTwistBottTower_prodSphere_isGradedRingEquiv_of_effExponent`: zero-twist geometric and graded
  cohomology ring splitting.
- `AlgebraicTopology.BottTowerFibrationInterop.hirzebruchTower`,
  `AlgebraicTopology.BottTowerFibrationInterop.hirzebruchShiftAlgEquiv`,
  `AlgebraicTopology.BottTowerFibrationInterop.hirzebruchRatTrivialAlgEquiv`,
  `AlgebraicTopology.BottTowerFibrationInterop.modTwo_of_hirzebruchRingEquiv`,
  `AlgebraicTopology.BottTowerFibrationInterop.hirzebruchTwoStage_parityCohomology_iso_iff`,
  `AlgebraicTopology.BottTowerFibrationInterop.isZTrivial_hirzebruchTower_iff`:
  Hirzebruch two-stage Bott tower cohomology and parity classification.
- `AlgebraicTopology.BottTowerFibrationInterop.hirzebruchSurface_bottStageTwo_witness`:
  concrete non-vacuity and sharpness witness separating $F_0$, $F_1$, and $F_2$.
-/

public section

open PaperLib.AlgebraicTopology Metric Set Topology
open scoped ContDiff Manifold

namespace AlgebraicTopology.BottTowerFibrationInterop

/-! ### Section 1: Effective Gauge Weights, Unipotency, and Gauge-Torus Automorphisms -/

section GaugeWeightsAndUnipotency

variable {h : ℕ}

/-- Combined effective gauge weight on homogeneous coordinate `(i, j)` with respect to the
$k$-th factor of `BottGaugeTorus h`: equal to $\delta_{k, i} + \widetilde{a}^i_{j, k}$. -/
def effGaugeWeight (B : GeneralizedBottTower h) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) (k : Fin h) : ℤ :=
  (if k = i then 1 else 0) + B.effExponent i j k

/-- Definitional unfolding of `effGaugeWeight`. -/
theorem effGaugeWeight_def (B : GeneralizedBottTower h) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) (k : Fin h) :
    effGaugeWeight B i j k = (if k = i then 1 else 0) + B.effExponent i j k := by
  rfl

/-- On the diagonal $k = i$, the effective gauge weight is always $1$. -/
@[simp]
theorem effGaugeWeight_self (B : GeneralizedBottTower h) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) : effGaugeWeight B i j i = 1 := by
  simp [effGaugeWeight_def, B.effExponent_eq_zero_of_ge i j i le_rfl]

/-- On the $0$-th homogeneous coordinate, `effGaugeWeight` reduces to the Kronecker delta. -/
@[simp]
theorem effGaugeWeight_zero (B : GeneralizedBottTower h) (i k : Fin h) :
    effGaugeWeight B i 0 k = if k = i then 1 else 0 := by
  rw [effGaugeWeight_def, B.effExponent_zero, add_zero]

/-- On a successor homogeneous coordinate `r.succ`, `effGaugeWeight` equals
$\delta_{k, i} + a^i_{r, k}$. -/
@[simp]
theorem effGaugeWeight_succ (B : GeneralizedBottTower h) (i : Fin h)
    (r : Fin (B.fiberDim i)) (k : Fin h) :
    effGaugeWeight B i r.succ k = (if k = i then 1 else 0) + B.exponent i r k := by
  rw [effGaugeWeight_def, B.effExponent_succ]

/-- Strictly above the stage index ($i < k$), `effGaugeWeight` vanishes. -/
theorem effGaugeWeight_eq_zero_of_lt (B : GeneralizedBottTower h) {i k : Fin h}
    (j : Fin (B.fiberDim i + 1)) (hik : i < k) : effGaugeWeight B i j k = 0 := by
  simp [effGaugeWeight_def, ne_of_gt hik, B.effExponent_eq_zero_of_ge i j k (le_of_lt hik)]

/-- On successor coordinates `r.succ`, `effGaugeWeight` coincides with `associatedMatrixEntry`. -/
theorem effGaugeWeight_eq_associatedMatrixEntry (B : GeneralizedBottTower h) (i : Fin h)
    (r : Fin (B.fiberDim i)) (k : Fin h) :
    effGaugeWeight B i r.succ k = B.associatedMatrixEntry i r k := by
  by_cases hki : k = i
  · subst hki; rw [effGaugeWeight_self, B.associatedMatrixEntry_self]
  · simp [effGaugeWeight_succ, hki, B.associatedMatrixEntry_of_ne r hki]

/-- The circle multiplier `gaugeFactor` factors as a product of integer powers over
`effGaugeWeight`. -/
theorem gaugeFactor_eq_prod_zpow_effGaugeWeight (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    B.gaugeFactor c i j = ∏ k : Fin h, c k ^ effGaugeWeight B i j k := by
  rw [B.gaugeFactor_def]
  have hprod : ∏ k : Fin h, c k ^ (if k = i then (1 : ℤ) else 0) = c i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [← hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [effGaugeWeight_def, zpow_add]

/-- The upper-triangular unipotent integer matrix $I_h + (\widetilde{a}^i_{j_i, k})_{k, i}$
encoding the gauge-torus exponents at a section of homogeneous coordinates `j`. -/
def effExponentUpperMatrix (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : Matrix (Fin h) (Fin h) ℤ :=
  1 + Matrix.of fun k i ↦ B.effExponent i (j i) k

/-- Definitional unfolding of `effExponentUpperMatrix`. -/
theorem effExponentUpperMatrix_def (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    effExponentUpperMatrix B j = 1 + Matrix.of fun k i ↦ B.effExponent i (j i) k := by
  rfl

/-- Entrywise formula for `effExponentUpperMatrix`. -/
@[simp]
theorem effExponentUpperMatrix_apply (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (k i : Fin h) :
    effExponentUpperMatrix B j k i = (if k = i then 1 else 0) + B.effExponent i (j i) k := by
  simp [effExponentUpperMatrix_def, Matrix.one_apply]

/-- Entrywise identification of `effExponentUpperMatrix` with transposed `effGaugeWeight`. -/
theorem effExponentUpperMatrix_eq_effGaugeWeight (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (k i : Fin h) :
    effExponentUpperMatrix B j k i = effGaugeWeight B i (j i) k := by
  rw [effExponentUpperMatrix_apply, effGaugeWeight_def]

/-- Every diagonal entry of `effExponentUpperMatrix` equals $1$. -/
theorem effExponentUpperMatrix_diag (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (i : Fin h) :
    effExponentUpperMatrix B j i i = 1 := by
  rw [effExponentUpperMatrix_eq_effGaugeWeight, effGaugeWeight_self]

/-- Strictly below the diagonal ($k < i$), `effExponentUpperMatrix B j i k` vanishes. -/
theorem effExponentUpperMatrix_of_lt (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) {i k : Fin h} (hki : k < i) :
    effExponentUpperMatrix B j i k = 0 := by
  rw [effExponentUpperMatrix_eq_effGaugeWeight]
  exact effGaugeWeight_eq_zero_of_lt B (j k) hki

/-- `effExponentUpperMatrix B j` is upper-triangular with respect to the identity block order. -/
theorem blockTriangular_effExponentUpperMatrix (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    (effExponentUpperMatrix B j).BlockTriangular id :=
  fun _ _ hlt ↦ effExponentUpperMatrix_of_lt B j hlt

/-- Every effective-exponent unipotent matrix $I_h + (\widetilde{a}^i_{j_i, k})_{k, i}$ has
determinant $1$. -/
@[simp]
theorem effExponent_upperTriangular_unipotent_simp {h : ℕ} (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    (1 + Matrix.of fun k i : Fin h ↦ B.effExponent i (j i) k).det = 1 := by
  change (effExponentUpperMatrix B j).det = 1
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_effExponentUpperMatrix B j)]
  exact Finset.prod_eq_one fun i _ ↦ effExponentUpperMatrix_diag B j i

/-- The matrix `effExponentUpperMatrix B j` is a unit in `Matrix (Fin h) (Fin h) ℤ`. -/
theorem isUnit_effExponentUpperMatrix (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : IsUnit (effExponentUpperMatrix B j) := by
  rw [Matrix.isUnit_iff_isUnit_det, effExponentUpperMatrix_def,
    effExponent_upperTriangular_unipotent_simp]
  exact isUnit_one

/-- The untransposed effective gauge-weight matrix `(effGaugeWeight B i (j i) k)_{i, k}` also has
determinant $1$. -/
theorem det_effGaugeWeightMatrix (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    (Matrix.of fun i k : Fin h ↦ effGaugeWeight B i (j i) k).det = 1 := by
  have htr : (Matrix.of fun i k : Fin h ↦ effGaugeWeight B i (j i) k) =
      (effExponentUpperMatrix B j).transpose := by
    ext i k; rw [Matrix.of_apply, Matrix.transpose_apply, effExponentUpperMatrix_eq_effGaugeWeight]
  rw [htr, Matrix.det_transpose, effExponentUpperMatrix_def,
    effExponent_upperTriangular_unipotent_simp]

private lemma prod_circle_effExponent_eq_prod_lt (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (m : ℕ) (hm : m < h) (j : Fin (B.fiberDim ⟨m, hm⟩ + 1)) :
    ∏ k : Fin h, c k ^ B.effExponent ⟨m, hm⟩ j k =
      ∏ k : Fin m, c ⟨k.val, lt_trans k.isLt hm⟩ ^
        B.effExponent ⟨m, hm⟩ j ⟨k.val, lt_trans k.isLt hm⟩ := by
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun k : Fin h ↦ k.val < m)]
  have hge : ∏ k ∈ Finset.univ.filter (fun k : Fin h ↦ ¬ k.val < m),
      c k ^ B.effExponent ⟨m, hm⟩ j k = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      rw [B.effExponent_eq_zero_of_ge ⟨m, hm⟩ j k (not_lt.mp (Finset.mem_filter.mp hk).2),
        zpow_zero]
  rw [hge, mul_one]; symm
  exact Finset.prod_bij (fun (k : Fin m) _ ↦ ⟨k.val, lt_trans k.isLt hm⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Continuous group endomorphism of `BottGaugeTorus h` sending `c` to the stage-wise gauge
multipliers `fun i ↦ B.gaugeFactor c i (j i)`. -/
noncomputable def effGaugeTorusHom (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : BottGaugeTorus h →ₜ* BottGaugeTorus h where
  toFun c i := B.gaugeFactor c i (j i)
  map_one' := funext fun i ↦ B.gaugeFactor_one i (j i)
  map_mul' c₁ c₂ := funext fun i ↦ B.gaugeFactor_mul c₁ c₂ i (j i)
  continuous_toFun := continuous_pi fun i ↦ by
    have heq : (fun c : BottGaugeTorus h ↦ B.gaugeFactor c i (j i)) =
        fun c ↦ c i * ∏ k : Fin h, c k ^ B.effExponent i (j i) k :=
      funext fun c ↦ B.gaugeFactor_def c i (j i)
    rw [heq]
    exact (continuous_apply i).mul
      (continuous_finsetProd _ fun k _ ↦ (continuous_zpow _).comp (continuous_apply k))

/-- Evaluation of `effGaugeTorusHom`. -/
@[simp]
theorem effGaugeTorusHom_apply (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (c : BottGaugeTorus h) (i : Fin h) :
    effGaugeTorusHom B j c i = B.gaugeFactor c i (j i) := by
  rfl

private noncomputable def effGaugeTorusInvAux (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (y : BottGaugeTorus h) : (m : ℕ) → m < h → Circle
  | m, hm =>
      y ⟨m, hm⟩ *
        (∏ k : Fin m, effGaugeTorusInvAux B j y k.val (lt_trans k.isLt hm) ^
          B.effExponent ⟨m, hm⟩ (j ⟨m, hm⟩) ⟨k.val, lt_trans k.isLt hm⟩)⁻¹

private noncomputable def effGaugeTorusInv (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (y : BottGaugeTorus h) (i : Fin h) : Circle :=
  effGaugeTorusInvAux B j y i.val i.isLt

private lemma effGaugeTorusInv_unfold (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (y : BottGaugeTorus h) (i : Fin h) :
    effGaugeTorusInv B j y i =
      y i * (∏ k : Fin h, effGaugeTorusInv B j y k ^ B.effExponent i (j i) k)⁻¹ := by
  rcases i with ⟨m, hm⟩
  rw [effGaugeTorusInv, effGaugeTorusInvAux,
    prod_circle_effExponent_eq_prod_lt B (effGaugeTorusInv B j y) m hm]
  rfl

private lemma effGaugeTorusInv_left (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (c : BottGaugeTorus h) :
    effGaugeTorusInv B j (effGaugeTorusHom B j c) = c := by
  have haux : ∀ (m : ℕ) (hm : m < h),
      effGaugeTorusInv B j (effGaugeTorusHom B j c) ⟨m, hm⟩ = c ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin h := ⟨m, hm⟩
      rw [effGaugeTorusInv_unfold, effGaugeTorusHom_apply, B.gaugeFactor_def,
        prod_circle_effExponent_eq_prod_lt B c m hm,
        prod_circle_effExponent_eq_prod_lt B (effGaugeTorusInv B j (effGaugeTorusHom B j c)) m hm]
      have hprod : ∏ k : Fin m,
          effGaugeTorusInv B j (effGaugeTorusHom B j c) ⟨k.val, lt_trans k.isLt hm⟩ ^
            B.effExponent i (j i) ⟨k.val, lt_trans k.isLt hm⟩ =
          ∏ k : Fin m, c ⟨k.val, lt_trans k.isLt hm⟩ ^
            B.effExponent i (j i) ⟨k.val, lt_trans k.isLt hm⟩ :=
        Finset.prod_congr rfl fun k _ ↦ by rw [ih k.val k.isLt (lt_trans k.isLt hm)]
      rw [hprod, mul_inv_cancel_right]
  exact funext fun i ↦ haux i.val i.isLt

private lemma effGaugeTorusInv_right (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (y : BottGaugeTorus h) :
    effGaugeTorusHom B j (effGaugeTorusInv B j y) = y := by
  funext i
  rw [effGaugeTorusHom_apply, B.gaugeFactor_def, effGaugeTorusInv_unfold, inv_mul_cancel_right]

private lemma continuous_effGaugeTorusInv (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : Continuous (effGaugeTorusInv B j) := by
  refine continuous_pi fun i ↦ ?_
  have haux : ∀ (m : ℕ) (hm : m < h),
      Continuous fun y : BottGaugeTorus h ↦ effGaugeTorusInv B j y ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have heq : (fun y : BottGaugeTorus h ↦ effGaugeTorusInv B j y ⟨m, hm⟩) =
          fun y ↦ y ⟨m, hm⟩ * (∏ k : Fin m,
            effGaugeTorusInv B j y ⟨k.val, lt_trans k.isLt hm⟩ ^
              B.effExponent ⟨m, hm⟩ (j ⟨m, hm⟩) ⟨k.val, lt_trans k.isLt hm⟩)⁻¹ :=
        funext fun y ↦ by
          rw [effGaugeTorusInv_unfold, prod_circle_effExponent_eq_prod_lt B _ m hm]
      rw [heq]
      exact (continuous_apply (⟨m, hm⟩ : Fin h)).mul
        ((continuous_finsetProd (Finset.univ : Finset (Fin m)) fun k _ ↦
          (continuous_zpow _).comp (ih k.val k.isLt (lt_trans k.isLt hm))).inv)
  exact haux i.val i.isLt

/-- Lower-triangular inversion promotes `effGaugeTorusHom B j` to a continuous group automorphism
`BottGaugeTorus h ≃ₜ* BottGaugeTorus h`. -/
noncomputable def effGaugeTorusEquiv (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : BottGaugeTorus h ≃ₜ* BottGaugeTorus h where
  toFun := effGaugeTorusHom B j
  invFun := effGaugeTorusInv B j
  left_inv := effGaugeTorusInv_left B j
  right_inv := effGaugeTorusInv_right B j
  map_mul' := (effGaugeTorusHom B j).map_mul'
  continuous_toFun := (effGaugeTorusHom B j).continuous_toFun
  continuous_invFun := continuous_effGaugeTorusInv B j

/-- Evaluation of `effGaugeTorusEquiv` at a stage index. -/
@[simp]
theorem effGaugeTorusEquiv_apply (B : GeneralizedBottTower h)
    (j : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (c : BottGaugeTorus h) (i : Fin h) :
    effGaugeTorusEquiv B j c i = B.gaugeFactor c i (j i) := by
  rfl

/-- At the zero coordinate section `fun _ ↦ 0`, `effGaugeTorusEquiv` is the identity
automorphism. -/
@[simp]
theorem effGaugeTorusEquiv_zero (B : GeneralizedBottTower h) :
    effGaugeTorusEquiv B (fun _ ↦ 0) = ContinuousMulEquiv.refl (BottGaugeTorus h) := by
  ext c i; simp [effGaugeTorusEquiv_apply]

end GaugeWeightsAndUnipotency

/-! ### Section 2: Zero-Twist Splitting of Sphere Quotients and Graded Cohomology Rings -/

section ZeroTwistSplitting

variable {h : ℕ}

/-- A generalized Bott tower is trivial if and only if all effective exponents vanish. -/
theorem isTrivialTower_iff_effExponent_eq_zero (B : GeneralizedBottTower h) :
    B.IsTrivialTower ↔
      ∀ (i : Fin h) (j : Fin (B.fiberDim i + 1)) (k : Fin h), B.effExponent i j k = 0 :=
  ⟨fun hB i j k ↦ Fin.cases (B.effExponent_zero i k)
    (fun r ↦ by rw [B.effExponent_succ]; exact hB i r k) j,
    fun heff i r k ↦ by simpa [B.effExponent_succ] using heff i r.succ k⟩

/-- On a trivial tower, `gaugeFactor c i j` depends only on `c i`. -/
theorem gaugeFactor_eq_of_isTrivialTower {B : GeneralizedBottTower h} (hB : B.IsTrivialTower)
    (c : BottGaugeTorus h) (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    B.gaugeFactor c i j = c i := by
  have heff := (isTrivialTower_iff_effExponent_eq_zero B).mp hB
  simp [B.gaugeFactor_def, heff]

/-- On a trivial tower, the algebraic normalizing gauge `gaugeCoeff` is simply `(w i (k i))⁻¹`. -/
theorem gaugeCoeff_eq_of_isTrivialTower {B : GeneralizedBottTower h} (hB : B.IsTrivialTower)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h) :
    GeneralizedBottManifold.gaugeCoeff B k w i = (w i (k i))⁻¹ := by
  have heff := (isTrivialTower_iff_effExponent_eq_zero B).mp hB
  rw [GeneralizedBottManifold.gaugeCoeff_unfold]; simp [heff]

/-- On a trivial tower, `torusActionRaw` decouples stagewise into scalar multiplication by `g i`. -/
theorem torusActionRaw_eq_of_isTrivialTower {B : GeneralizedBottTower h} (hB : B.IsTrivialTower)
    (g : Fin h → ℂ) (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) :
    GeneralizedBottManifold.torusActionRaw B g w i j = g i * w i j := by
  have heff := (isTrivialTower_iff_effExponent_eq_zero B).mp hB
  simp [GeneralizedBottManifold.torusActionRaw_def, heff]

/-- Orbit-relation splitting on a trivial tower: two sphere-product points have the same image in
`GeneralizedBottManifold B` if and only if each stage projects to the same point in
`TauCeti.ComplexProjectiveSpace (B.fiberDim i)`. -/
theorem zeroTwist_orbitRel_iff {B : GeneralizedBottTower h} (hB : B.IsTrivialTower)
    (v w : BottSphereSpace B) :
    GeneralizedBottManifold.mk v = GeneralizedBottManifold.mk w ↔
      ∀ i : Fin h,
        TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i) =
          TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (w i) := by
  constructor
  · intro hmk i
    obtain ⟨c, hc⟩ := (GeneralizedBottManifold.mk_eq_mk_iff v w).mp hmk
    refine (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff (B.fiberDim i) (v i) (w i)).mpr
      ⟨⟨(c i : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (c i))⟩, Subtype.ext ?_⟩
    ext j
    have hci := congr_arg (fun u : BottSphereSpace B ↦ (u i).1 j) hc
    rwa [gaugeSmul_apply, gaugeFactor_eq_of_isTrivialTower hB c i j] at hci
  · intro hproj
    have hspec : ∀ i : Fin h, ∃ c : Circle,
        (⟨(c : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe c)⟩ : sphere (0 : ℂ) 1) • w i =
          v i := fun i ↦ by
      obtain ⟨u, hu⟩ :=
        (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff (B.fiberDim i) (v i) (w i)).mp (hproj i)
      exact ⟨⟨u.1, u.2⟩, hu⟩
    choose c hc using hspec
    refine (GeneralizedBottManifold.mk_eq_mk_iff v w).mpr ⟨c, funext fun i ↦ ?_⟩
    rw [← hc i]; apply Subtype.ext; ext j
    rw [gaugeSmul_apply, gaugeFactor_eq_of_isTrivialTower hB c i j]; rfl

private noncomputable def zeroTwistToProd (B : GeneralizedBottTower h) (hB : B.IsTrivialTower) :
    GeneralizedBottManifold B → ∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i) :=
  GeneralizedBottManifold.lift
    (fun v i ↦ TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i))
    fun c v ↦ funext fun i ↦
      ((zeroTwist_orbitRel_iff hB (c • v) v).mp (GeneralizedBottManifold.mk_smul c v)) i

private lemma zeroTwistToProd_mk (B : GeneralizedBottTower h) (hB : B.IsTrivialTower)
    (v : BottSphereSpace B) (i : Fin h) :
    zeroTwistToProd B hB (GeneralizedBottManifold.mk v) i =
      TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i) :=
  congr_fun (GeneralizedBottManifold.lift_mk _ _ v) i

private noncomputable def zeroTwistEquiv (B : GeneralizedBottTower h) (hB : B.IsTrivialTower) :
    GeneralizedBottManifold B ≃ ∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i) where
  toFun := zeroTwistToProd B hB
  invFun q := GeneralizedBottManifold.mk fun i ↦
    (TauCeti.ComplexProjectiveSpace.mk_surjective (B.fiberDim i) (q i)).choose
  left_inv p := by
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      refine (zeroTwist_orbitRel_iff hB _ v).mpr fun i ↦ ?_
      rw [(TauCeti.ComplexProjectiveSpace.mk_surjective (B.fiberDim i)
        (zeroTwistToProd B hB (GeneralizedBottManifold.mk v) i)).choose_spec,
        zeroTwistToProd_mk]
  right_inv q := funext fun i ↦ by
    rw [zeroTwistToProd_mk]
    exact (TauCeti.ComplexProjectiveSpace.mk_surjective (B.fiberDim i) (q i)).choose_spec

private lemma zeroTwistEquiv_mk (B : GeneralizedBottTower h) (hB : B.IsTrivialTower)
    (v : BottSphereSpace B) (i : Fin h) :
    zeroTwistEquiv B hB (GeneralizedBottManifold.mk v) i =
      TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i) :=
  zeroTwistToProd_mk B hB v i

private lemma zeroTwistEquiv_chart (B : GeneralizedBottTower h) (hB : B.IsTrivialTower)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (p : GeneralizedBottManifold B)
    (hp : p ∈ GeneralizedBottManifold.bottAffineOpen B k) (i : Fin h) :
    zeroTwistEquiv B hB p i ∈ TauCeti.ComplexProjectiveSpace.affineOpen (k i) ∧
      TauCeti.ComplexProjectiveSpace.affineChart (k i) (zeroTwistEquiv B hB p i) =
        GeneralizedBottManifold.bottAffineChart B k p i := by
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    have hv := (GeneralizedBottManifold.mk_mem_bottAffineOpen_iff k v).mp hp
    rw [zeroTwistEquiv_mk]
    refine ⟨(TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff (k i) (v i)).mpr (hv i), ?_⟩
    ext j
    rw [GeneralizedBottManifold.bottAffineChart_apply_mk k hv,
      TauCeti.ComplexProjectiveSpace.affineChart_apply, TauCeti.ComplexProjectiveSpace.ratio_mk,
      GeneralizedBottManifold.bottAffineCoordRaw_def, torusActionRaw_eq_of_isTrivialTower hB,
      gaugeCoeff_eq_of_isTrivialTower hB, div_eq_inv_mul]

/-- Canonical weakly equivariant biholomorphism splitting any trivial generalized Bott manifold
onto the product $\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}$. -/
noncomputable def zeroTwistBottWeakEquivariantDiffeomorph (B : GeneralizedBottTower h)
    (hB : B.IsTrivialTower) :
    WeakEquivariantDiffeomorph (BottTorus B) (∀ i : Fin h, ProjectiveTorus (B.fiberDim i))
      𝓘(ℂ, BottModelSpace B)
      (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (B.fiberDim i) → ℂ))
      (GeneralizedBottManifold B)
      (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i)) := by
  let e := zeroTwistEquiv B hB
  have hto_diff : ContMDiff 𝓘(ℂ, BottModelSpace B)
      (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (B.fiberDim i) → ℂ)) ∞ e := by
    rw [contMDiff_pi_iff]; intro i p
    obtain ⟨k, hk⟩ := GeneralizedBottManifold.exists_mem_bottAffineOpen p
    have hU := (GeneralizedBottManifold.isOpen_bottAffineOpen k).mem_nhds hk
    have heq : EqOn (fun q ↦ e q i)
        ((TauCeti.ComplexProjectiveSpace.affineChart (k i)).symm ∘
          (fun z : BottModelSpace B ↦ z i) ∘
          GeneralizedBottManifold.bottAffineChart B k)
        (GeneralizedBottManifold.bottAffineOpen B k) := fun q hq ↦ by
      obtain ⟨hmem, hch⟩ := zeroTwistEquiv_chart B hB k q hq i
      rw [← TauCeti.ComplexProjectiveSpace.affineChart_source (k i)] at hmem
      change e q i = (TauCeti.ComplexProjectiveSpace.affineChart (k i)).symm
        (GeneralizedBottManifold.bottAffineChart B k q i)
      rw [← hch, (TauCeti.ComplexProjectiveSpace.affineChart (k i)).left_inv hmem]
    have hcomp :=
      (TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm (k i) ∞).comp_contMDiffOn <|
        (contDiff_apply ℂ _ i).contMDiff.comp_contMDiffOn
          (GeneralizedBottManifold.contMDiffOn_bottAffineChart k ∞)
    exact (hcomp.congr heq).contMDiffAt hU
  have hinv_diff : ContMDiff
      (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (B.fiberDim i) → ℂ))
      𝓘(ℂ, BottModelSpace B) ∞ e.symm := by
    intro q
    choose k hk using fun i ↦ TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (q i)
    let V : Set (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i)) :=
      Set.univ.pi fun i ↦ TauCeti.ComplexProjectiveSpace.affineOpen (k i)
    have hV : V ∈ 𝓝 q := (isOpen_set_pi finite_univ fun i _ ↦
      TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (k i)).mem_nhds fun i _ ↦ hk i
    let toChart : (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i)) →
        BottModelSpace B := fun y i ↦ TauCeti.ComplexProjectiveSpace.affineChart (k i) (y i)
    have heq : EqOn e.symm ((GeneralizedBottManifold.bottAffineChart B k).symm ∘ toChart) V :=
      fun y hy ↦ by
        let z : BottModelSpace B := toChart y
        apply e.injective; rw [Equiv.apply_symm_apply]; ext i
        have hz : z ∈ (GeneralizedBottManifold.bottAffineChart B k).target := by
          rw [GeneralizedBottManifold.bottAffineChart_target]; exact mem_univ z
        have hsrc : (GeneralizedBottManifold.bottAffineChart B k).symm z ∈
            GeneralizedBottManifold.bottAffineOpen B k := by
          rw [← GeneralizedBottManifold.bottAffineChart_source k]
          exact (GeneralizedBottManifold.bottAffineChart B k).map_target hz
        obtain ⟨hmem, hch⟩ := zeroTwistEquiv_chart B hB k _ hsrc i
        rw [(GeneralizedBottManifold.bottAffineChart B k).right_inv hz] at hch
        have hmem' : e ((GeneralizedBottManifold.bottAffineChart B k).symm z) i ∈
            (TauCeti.ComplexProjectiveSpace.affineChart (k i)).source := by
          rwa [TauCeti.ComplexProjectiveSpace.affineChart_source]
        have hy' : y i ∈ (TauCeti.ComplexProjectiveSpace.affineChart (k i)).source := by
          rw [TauCeti.ComplexProjectiveSpace.affineChart_source]; exact hy i (mem_univ i)
        have hleft₁ := (TauCeti.ComplexProjectiveSpace.affineChart (k i)).left_inv hmem'
        have hleft₂ := (TauCeti.ComplexProjectiveSpace.affineChart (k i)).left_inv hy'
        change y i = e ((GeneralizedBottManifold.bottAffineChart B k).symm z) i
        rw [← hleft₁, hch, hleft₂]
    have hcomp : ContMDiffOn
        (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (B.fiberDim i) → ℂ))
        𝓘(ℂ, BottModelSpace B) ∞
        ((GeneralizedBottManifold.bottAffineChart B k).symm ∘ toChart) V :=
      (GeneralizedBottManifold.contMDiff_bottAffineChart_symm k ∞).comp_contMDiffOn <|
        contMDiffOn_pi_module_iff.mpr fun i ↦
          (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart (k i) ∞).comp
            (contMDiff_apply (Ii := fun j ↦ 𝓘(ℂ, Fin (B.fiberDim j) → ℂ)) (i := i)).contMDiffOn
            fun y hy ↦ hy i (mem_univ i)
    exact (hcomp.congr heq).contMDiffAt hV
  exact
    { toDiffeomorph := ⟨e, hto_diff, hinv_diff⟩
      groupEquiv := ContinuousMulEquiv.refl _
      map_smul' := fun u p ↦ by
        induction p using GeneralizedBottManifold.inductionOn with
        | h v =>
          ext i
          change e (u • GeneralizedBottManifold.mk v) i =
            u i • e (GeneralizedBottManifold.mk v) i
          rw [bottTorus_smul_mk, zeroTwistEquiv_mk, zeroTwistEquiv_mk]
          exact (projectiveTorus_smul_mk (n := B.fiberDim i) (u i) (v i)).symm }

/-- Pointwise quotient formula for `zeroTwistBottWeakEquivariantDiffeomorph`. -/
@[simp]
theorem zeroTwistBottWeakEquivariantDiffeomorph_mk (B : GeneralizedBottTower h)
    (hB : B.IsTrivialTower) (v : BottSphereSpace B) (i : Fin h) :
    zeroTwistBottWeakEquivariantDiffeomorph B hB (GeneralizedBottManifold.mk v) i =
      TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i) :=
  zeroTwistEquiv_mk B hB v i

/-- For the trivial generalized Bott tower, the cohomology ideal is generated by the pure powers
$X_i^{n_i + 1}$. -/
theorem bottCohomologyIdeal_trivial_eq_span_pow (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i)
    (R : Type*) [CommRing R] :
    (GeneralizedBottTower.trivialGeneralizedBottTower n hn).bottCohomologyIdeal R =
      Ideal.span (Set.range fun i : Fin h ↦
        (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (n i + 1)) := by
  rw [GeneralizedBottTower.bottCohomologyIdeal_def]
  congr 1; ext p; simp [GeneralizedBottTower.stageRelationPoly_trivialGeneralizedBottTower]

/-- For any trivial generalized Bott tower, the cohomology ideal equals the pure-power ideal
$(X_0^{n_0 + 1}, \dots, X_{h-1}^{n_{h-1} + 1})$. -/
theorem bottCohomologyIdeal_eq_span_pow_of_isTrivialTower {B : GeneralizedBottTower h}
    (hB : B.IsTrivialTower) (R : Type*) [CommRing R] :
    B.bottCohomologyIdeal R =
      Ideal.span (Set.range fun i : Fin h ↦
        (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (B.fiberDim i + 1)) := by
  have htriv := B.eq_trivialGeneralizedBottTower_of_isTrivialTower hB
  conv_lhs => rw [htriv]
  exact bottCohomologyIdeal_trivial_eq_span_pow B.fiberDim B.fiberDim_pos R

/-- Zero-twist geometric and graded cohomology ring splitting theorem: any trivial generalized Bott
tower splits weakly equivariantly and biholomorphically onto $\prod_i \mathbb{C}P^{n_i}$, and over
every commutative ring $R$ its cohomology ring is graded-ring and $R$-algebra isomorphic both to the
canonical trivial tower cohomology ring and to the pure-power quotient
$R[X_0, \dots, X_{h-1}] / (X_0^{n_0 + 1}, \dots, X_{h-1}^{n_{h-1} + 1})$. -/
theorem zeroTwistBottTower_prodSphere_isGradedRingEquiv (B : GeneralizedBottTower h)
    (hB : B.IsTrivialTower) (R : Type*) [CommRing R] :
    (∃ Φ : WeakEquivariantDiffeomorph (BottTorus B)
        (∀ i : Fin h, ProjectiveTorus (B.fiberDim i))
        𝓘(ℂ, BottModelSpace B)
        (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (B.fiberDim i) → ℂ))
        (GeneralizedBottManifold B)
        (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i)),
      ∀ (v : BottSphereSpace B) (i : Fin h),
        Φ (GeneralizedBottManifold.mk v) i =
          TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i)) ∧
    (∃ e : B.BottCohomologyRing R ≃ₐ[R]
        (GeneralizedBottTower.trivialGeneralizedBottTower B.fiberDim
          B.fiberDim_pos).BottCohomologyRing R,
      IsGradedRingEquiv
        (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
        (fun d ↦ ((GeneralizedBottTower.trivialGeneralizedBottTower B.fiberDim
          B.fiberDim_pos).bottHomogeneousSubmodule R d : Set _))
        e.toRingEquiv) ∧
    (∃ e : B.BottCohomologyRing R ≃ₐ[R]
        MvPolynomial (Fin h) R ⧸
          Ideal.span (Set.range fun i : Fin h ↦
            (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (B.fiberDim i + 1)),
      IsGradedRingEquiv
        (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
        (fun d ↦ (((MvPolynomial.homogeneousSubmodule (Fin h) R d).map
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range fun i : Fin h ↦
            (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (B.fiberDim i + 1)))).toLinearMap) :
          Set _))
        e.toRingEquiv) := by
  refine ⟨⟨zeroTwistBottWeakEquivariantDiffeomorph B hB,
      zeroTwistBottWeakEquivariantDiffeomorph_mk B hB⟩, ?_, ?_⟩
  · rcases B with ⟨fd, hpos, exp, hexp⟩
    obtain rfl : exp = fun _ _ _ ↦ 0 := funext fun i ↦ funext fun r ↦ funext fun k ↦ hB i r k
    exact ⟨AlgEquiv.refl, IsGradedRingEquiv.refl _⟩
  · let I := Ideal.span (Set.range fun i : Fin h ↦
      (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (B.fiberDim i + 1))
    have hI : B.bottCohomologyIdeal R = I := bottCohomologyIdeal_eq_span_pow_of_isTrivialTower hB R
    let e : B.BottCohomologyRing R ≃ₐ[R] MvPolynomial (Fin h) R ⧸ I :=
      Ideal.quotientEquivAlgOfEq R hI
    refine ⟨e, fun d x ↦ ?_⟩
    obtain ⟨p, rfl⟩ := B.bottCohomologyMk_surjective R x
    have he_mk : ∀ q : MvPolynomial (Fin h) R,
        e (B.bottCohomologyMk R q) = Ideal.Quotient.mkₐ R I q := fun _ ↦ rfl
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨q, hq, hqe⟩
      have hdiff : q - p ∈ B.bottCohomologyIdeal R := by
        rw [hI]; exact Ideal.Quotient.eq.mp (by simpa [he_mk] using hqe)
      exact GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mpr
        ⟨q, hq, Ideal.Quotient.eq.mpr hdiff⟩
    · obtain ⟨q, hq, hqm⟩ := GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mp hx
      refine ⟨q, hq, ?_⟩
      change Ideal.Quotient.mkₐ R I q = e (B.bottCohomologyMk R p)
      rw [← he_mk q, hqm]

/-- Effective-exponent version of `zeroTwistBottTower_prodSphere_isGradedRingEquiv`. -/
theorem zeroTwistBottTower_prodSphere_isGradedRingEquiv_of_effExponent
    (B : GeneralizedBottTower h)
    (heff : ∀ (i : Fin h) (j : Fin (B.fiberDim i + 1)) (k : Fin h), B.effExponent i j k = 0)
    (R : Type*) [CommRing R] :
    (∃ Φ : WeakEquivariantDiffeomorph (BottTorus B)
        (∀ i : Fin h, ProjectiveTorus (B.fiberDim i))
        𝓘(ℂ, BottModelSpace B)
        (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (B.fiberDim i) → ℂ))
        (GeneralizedBottManifold B)
        (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (B.fiberDim i)),
      ∀ (v : BottSphereSpace B) (i : Fin h),
        Φ (GeneralizedBottManifold.mk v) i =
          TauCeti.ComplexProjectiveSpace.mk (B.fiberDim i) (v i)) ∧
    (∃ e : B.BottCohomologyRing R ≃ₐ[R]
        (GeneralizedBottTower.trivialGeneralizedBottTower B.fiberDim
          B.fiberDim_pos).BottCohomologyRing R,
      IsGradedRingEquiv
        (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
        (fun d ↦ ((GeneralizedBottTower.trivialGeneralizedBottTower B.fiberDim
          B.fiberDim_pos).bottHomogeneousSubmodule R d : Set _))
        e.toRingEquiv) ∧
    (∃ e : B.BottCohomologyRing R ≃ₐ[R]
        MvPolynomial (Fin h) R ⧸
          Ideal.span (Set.range fun i : Fin h ↦
            (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (B.fiberDim i + 1)),
      IsGradedRingEquiv
        (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
        (fun d ↦ (((MvPolynomial.homogeneousSubmodule (Fin h) R d).map
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range fun i : Fin h ↦
            (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (B.fiberDim i + 1)))).toLinearMap) :
          Set _))
        e.toRingEquiv) :=
  zeroTwistBottTower_prodSphere_isGradedRingEquiv B
    ((isTrivialTower_iff_effExponent_eq_zero B).mpr heff) R

end ZeroTwistSplitting

/-! ### Section 3: Hirzebruch Two-Stage Bott Towers and Parity Cohomology Classification -/

section HirzebruchParityClassification

/-- The $2$-stage Hirzebruch Bott tower $F_a = \mathbb{P}(\underline{\mathbb{C}} \oplus
\mathcal{O}(-a)) \to \mathbb{C}P^1$ with integer twisting parameter $a \in \mathbb{Z}$. -/
def hirzebruchTower (a : ℤ) : GeneralizedBottTower 2 :=
  GeneralizedBottTower.twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)

/-- Definitional unfolding of `hirzebruchTower`. -/
theorem hirzebruchTower_def (a : ℤ) :
    hirzebruchTower a =
      GeneralizedBottTower.twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a) := by
  rfl

/-- Every stage of `hirzebruchTower a` has projective fiber dimension $1$. -/
@[simp]
theorem hirzebruchTower_fiberDim (a : ℤ) (i : Fin 2) : (hirzebruchTower a).fiberDim i = 1 := by
  fin_cases i <;> rfl

/-- Every Hirzebruch tower is a classical Bott tower. -/
@[simp]
theorem isBottTower_hirzebruchTower (a : ℤ) : (hirzebruchTower a).IsBottTower :=
  fun i ↦ hirzebruchTower_fiberDim a i

/-- Every Hirzebruch tower is upper-decoupled from stage $1$. -/
@[simp]
theorem isUpperDecoupled_hirzebruchTower (a : ℤ) : (hirzebruchTower a).IsUpperDecoupled 1 := by
  intro i r k hi hk
  fin_cases i
  · exact absurd hi (by decide)
  · fin_cases k
    · exact absurd hk (by decide)
    · rfl

/-- `hirzebruchTower a` is a trivial tower if and only if $a = 0$. -/
@[simp]
theorem isTrivialTower_hirzebruchTower_iff (a : ℤ) : (hirzebruchTower a).IsTrivialTower ↔
    a = 0 := by
  constructor
  · intro htriv
    exact htriv 1 ⟨0, Nat.one_pos⟩ 0
  · rintro rfl i r k
    fin_cases i
    · rfl
    · fin_cases k <;> rfl

private lemma hirzebruchTower_stageRelationPoly_zero (a : ℤ) (R : Type*) [CommRing R] :
    (hirzebruchTower a).stageRelationPoly R 0 =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2 := by
  rw [GeneralizedBottTower.stageRelationPoly_def,
    Finset.prod_eq_single (⟨0, (hirzebruchTower a).fiberDim_pos 0⟩)]
  · have hroot : (hirzebruchTower a).lineBundleRootPoly R 0
        ⟨0, (hirzebruchTower a).fiberDim_pos 0⟩ = 0 := by
      rw [GeneralizedBottTower.lineBundleRootPoly_def, Fin.sum_univ_two]
      have h0 : (hirzebruchTower a).exponent 0 ⟨0, (hirzebruchTower a).fiberDim_pos 0⟩ 0 = 0 := rfl
      have h1 : (hirzebruchTower a).exponent 0 ⟨0, (hirzebruchTower a).fiberDim_pos 0⟩ 1 = 0 := rfl
      simp [h0, h1]
    rw [hroot, add_zero, sq]
  · intro r _ hr
    have hlt : r.val < 1 := r.isLt
    exact absurd (Fin.ext (by change r.val = 0; omega)) hr
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma hirzebruchTower_stageRelationPoly_one (a : ℤ) (R : Type*) [CommRing R] :
    (hirzebruchTower a).stageRelationPoly R 1 =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ 2 +
        (a : R) • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) * MvPolynomial.X 1) := by
  rw [GeneralizedBottTower.stageRelationPoly_def,
    Finset.prod_eq_single (⟨0, (hirzebruchTower a).fiberDim_pos 1⟩)]
  · have hroot : (hirzebruchTower a).lineBundleRootPoly R 1
        ⟨0, (hirzebruchTower a).fiberDim_pos 1⟩ =
        (a : R) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) := by
      rw [GeneralizedBottTower.lineBundleRootPoly_def, Fin.sum_univ_two]
      have h0 : (hirzebruchTower a).exponent 1 ⟨0, (hirzebruchTower a).fiberDim_pos 1⟩ 0 = a := rfl
      have h1 : (hirzebruchTower a).exponent 1 ⟨0, (hirzebruchTower a).fiberDim_pos 1⟩ 1 = 0 := rfl
      simp [h0, h1]
    rw [hroot, mul_add, ← sq, mul_smul_comm, mul_comm (MvPolynomial.X 1)]
  · intro r _ hr
    have hlt : r.val < 1 := r.isLt
    exact absurd (Fin.ext (by change r.val = 0; omega)) hr
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- In $H^*(F_a; R)$, the base generator satisfies $x_0^2 = 0$. -/
@[simp]
theorem hirzebruchTower_gen_zero_sq (a : ℤ) (R : Type*) [CommRing R] :
    (hirzebruchTower a).bottCohomologyGen R 0 ^ 2 = 0 := by
  have hrel := (hirzebruchTower a).bottCohomologyMk_stageRelationPoly R 0
  rw [hirzebruchTower_stageRelationPoly_zero, map_pow] at hrel; exact hrel

/-- In $H^*(F_a; R)$, the fiber generator satisfies $x_1^2 = -a \cdot x_0 x_1$. -/
theorem hirzebruchTower_gen_one_sq (a : ℤ) (R : Type*) [CommRing R] :
    (hirzebruchTower a).bottCohomologyGen R 1 ^ 2 =
      -((a : R) • ((hirzebruchTower a).bottCohomologyGen R 0 *
        (hirzebruchTower a).bottCohomologyGen R 1)) := by
  have hrel := (hirzebruchTower a).bottCohomologyMk_stageRelationPoly R 1
  rw [hirzebruchTower_stageRelationPoly_one, map_add, map_pow, map_smul, map_mul] at hrel
  exact eq_neg_of_add_eq_zero_left hrel

private lemma hirzebruchTower_gen_zero_mul_gen_one_sq (a : ℤ) (R : Type*) [CommRing R] :
    (hirzebruchTower a).bottCohomologyGen R 0 * (hirzebruchTower a).bottCohomologyGen R 1 ^ 2 =
      0 := by
  rw [hirzebruchTower_gen_one_sq, mul_neg, mul_smul_comm, ← mul_assoc, ← sq,
    hirzebruchTower_gen_zero_sq, zero_mul, smul_zero, neg_zero]

/-- In $H^*(F_a; R)$, the fiber generator satisfies $x_1^3 = 0$. -/
@[simp]
theorem hirzebruchTower_gen_one_cube (a : ℤ) (R : Type*) [CommRing R] :
    (hirzebruchTower a).bottCohomologyGen R 1 ^ 3 = 0 := by
  let x₀ := (hirzebruchTower a).bottCohomologyGen R 0
  let x₁ := (hirzebruchTower a).bottCohomologyGen R 1
  have h1 : x₁ ^ 2 = -((a : R) • (x₀ * x₁)) := hirzebruchTower_gen_one_sq a R
  have h01 : x₀ * x₁ ^ 2 = 0 := hirzebruchTower_gen_zero_mul_gen_one_sq a R
  calc x₁ ^ 3 = x₁ * x₁ ^ 2 := by ring
    _ = x₁ * (-((a : R) • (x₀ * x₁))) := by rw [h1]
    _ = -((a : R) • (x₀ * x₁ ^ 2)) := by simp only [Algebra.smul_def]; ring
    _ = 0 := by rw [h01, smul_zero, neg_zero]

private lemma hirzebruch_mul_nilpotent (a : ℤ) (R : Type*) [CommRing R] (p q u r s v : R) :
    (p • (hirzebruchTower a).bottCohomologyGen R 0 +
        q • (hirzebruchTower a).bottCohomologyGen R 1 +
        u • ((hirzebruchTower a).bottCohomologyGen R 0 *
          (hirzebruchTower a).bottCohomologyGen R 1)) *
      (r • (hirzebruchTower a).bottCohomologyGen R 0 +
        s • (hirzebruchTower a).bottCohomologyGen R 1 +
        v • ((hirzebruchTower a).bottCohomologyGen R 0 *
          (hirzebruchTower a).bottCohomologyGen R 1)) =
      (p * s + q * r - (a : R) * q * s) •
        ((hirzebruchTower a).bottCohomologyGen R 0 * (hirzebruchTower a).bottCohomologyGen R 1)
          := by
  let x₀ := (hirzebruchTower a).bottCohomologyGen R 0
  let x₁ := (hirzebruchTower a).bottCohomologyGen R 1
  have h0 : x₀ ^ 2 = 0 := hirzebruchTower_gen_zero_sq a R
  have h1 : x₁ ^ 2 = -((a : R) • (x₀ * x₁)) := hirzebruchTower_gen_one_sq a R
  have hx0 : x₀ * (x₀ * x₁) = 0 := by rw [← mul_assoc, ← sq, h0, zero_mul]
  have hx1 : x₁ * (x₀ * x₁) = 0 := by
    rw [mul_left_comm, ← sq, hirzebruchTower_gen_zero_mul_gen_one_sq]
  have htop : (x₀ * x₁) * (x₀ * x₁) = 0 := by
    calc (x₀ * x₁) * (x₀ * x₁) = x₀ ^ 2 * x₁ ^ 2 := by ring
      _ = 0 := by rw [h0, zero_mul]
  change (p • x₀ + q • x₁ + u • (x₀ * x₁)) * (r • x₀ + s • x₁ + v • (x₀ * x₁)) =
    (p * s + q * r - (a : R) * q * s) • (x₀ * x₁)
  calc (p • x₀ + q • x₁ + u • (x₀ * x₁)) * (r • x₀ + s • x₁ + v • (x₀ * x₁))
      = (p * r) • x₀ ^ 2 + (q * s) • x₁ ^ 2 + (p * s + q * r) • (x₀ * x₁) +
          (p * v + u * r) • (x₀ * (x₀ * x₁)) + (q * v + u * s) • (x₁ * (x₀ * x₁)) +
          (u * v) • ((x₀ * x₁) * (x₀ * x₁)) := by
          simp only [Algebra.smul_def, map_add, map_mul]; ring
    _ = (q * s) • (-((a : R) • (x₀ * x₁))) + (p * s + q * r) • (x₀ * x₁) := by
          rw [h0, h1, hx0, hx1, htop, smul_zero, smul_zero, smul_zero, smul_zero, zero_add,
            add_zero, add_zero, add_zero]
    _ = (p * s + q * r - (a : R) * q * s) • (x₀ * x₁) := by
          rw [smul_neg, smul_smul, add_comm, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring

/-- Quadratic expansion in $H^*(F_a; R)$: $(p x_0 + q x_1)^2 = (2 p q - a q^2) x_0 x_1$. -/
theorem hirzebruchTower_quad_formula (a : ℤ) (R : Type*) [CommRing R] (p q : R) :
    (p • (hirzebruchTower a).bottCohomologyGen R 0 +
        q • (hirzebruchTower a).bottCohomologyGen R 1) ^ 2 =
      (2 * p * q - (a : R) * q ^ 2) •
        ((hirzebruchTower a).bottCohomologyGen R 0 *
          (hirzebruchTower a).bottCohomologyGen R 1) := by
  have hmul := hirzebruch_mul_nilpotent a R p q 0 p q 0
  simp only [zero_smul, add_zero, ← sq] at hmul
  rw [hmul]; congr 1; ring

private def hirzIdx (a : ℤ) (b₀ b₁ : Fin 2) : (hirzebruchTower a).BottMonomialIndex :=
  fun i ↦ match i with
    | ⟨0, _⟩ => ⟨b₀.val, b₀.isLt⟩
    | ⟨1, _⟩ => ⟨b₁.val, b₁.isLt⟩

private noncomputable def hirzCoord (a : ℤ) (R : Type*) [CommRing R] (b₀ b₁ : Fin 2) :
    (hirzebruchTower a).BottCohomologyRing R →ₗ[R] R :=
  ((hirzebruchTower a).bottMonomialBasis R).coord (hirzIdx a b₀ b₁)

private lemma hirzIdx_injective (a : ℤ) {b₀ b₁ c₀ c₁ : Fin 2}
    (heq : hirzIdx a b₀ b₁ = hirzIdx a c₀ c₁) : b₀ = c₀ ∧ b₁ = c₁ := by
  have h0 := congr_arg (fun f : (hirzebruchTower a).BottMonomialIndex ↦ (f 0).val) heq
  have h1 := congr_arg (fun f : (hirzebruchTower a).BottMonomialIndex ↦ (f 1).val) heq
  exact ⟨Fin.ext h0, Fin.ext h1⟩

private lemma hirzMonomial_eq (a : ℤ) (R : Type*) [CommRing R] (b₀ b₁ : Fin 2) :
    (hirzebruchTower a).bottMonomial R (hirzIdx a b₀ b₁) =
      (hirzebruchTower a).bottCohomologyGen R 0 ^ b₀.val *
        (hirzebruchTower a).bottCohomologyGen R 1 ^ b₁.val := by
  rw [GeneralizedBottTower.bottMonomial_def, Fin.prod_univ_two]; rfl

private lemma hirzCoord_monomial (a : ℤ) (R : Type*) [CommRing R] (b₀ b₁ c₀ c₁ : Fin 2) :
    hirzCoord a R b₀ b₁
      ((hirzebruchTower a).bottCohomologyGen R 0 ^ c₀.val *
        (hirzebruchTower a).bottCohomologyGen R 1 ^ c₁.val) =
      if c₀ = b₀ ∧ c₁ = b₁ then 1 else 0 := by
  rw [← hirzMonomial_eq, ← GeneralizedBottTower.bottMonomialBasis_apply, hirzCoord,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : c₀ = b₀ ∧ c₁ = b₁
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : hirzIdx a c₀ c₁ ≠ hirzIdx a b₀ b₁ := fun heq ↦ h (hirzIdx_injective a heq)
    simp [h, hne]

private lemma hirz_expand (a : ℤ) (R : Type*) [CommRing R]
    (z : (hirzebruchTower a).BottCohomologyRing R) :
    z = (hirzebruchTower a).bottAugmentation R z • 1 +
        hirzCoord a R 1 0 z • (hirzebruchTower a).bottCohomologyGen R 0 +
        hirzCoord a R 0 1 z • (hirzebruchTower a).bottCohomologyGen R 1 +
        hirzCoord a R 1 1 z •
          ((hirzebruchTower a).bottCohomologyGen R 0 *
            (hirzebruchTower a).bottCohomologyGen R 1) := by
  let b := (hirzebruchTower a).bottMonomialBasis R
  let eEquiv : Fin 2 × Fin 2 ≃ (hirzebruchTower a).BottMonomialIndex :=
    { toFun := fun p ↦ hirzIdx a p.1 p.2
      invFun := fun e ↦ (⟨(e 0).val, (e 0).isLt⟩, ⟨(e 1).val, (e 1).isLt⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun e ↦ funext fun i ↦ by fin_cases i <;> rfl }
  have hsum : z = ∑ p : Fin 2 × Fin 2, b.repr z (eEquiv p) • b (eEquiv p) := by
    rw [Equiv.sum_comp eEquiv (fun e ↦ b.repr z e • b e), b.sum_repr z]
  have hexp : z = hirzCoord a R 0 0 z • 1 +
      hirzCoord a R 1 0 z • (hirzebruchTower a).bottCohomologyGen R 0 +
      hirzCoord a R 0 1 z • (hirzebruchTower a).bottCohomologyGen R 1 +
      hirzCoord a R 1 1 z • ((hirzebruchTower a).bottCohomologyGen R 0 *
        (hirzebruchTower a).bottCohomologyGen R 1) := by
    conv_lhs => rw [hsum]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [eEquiv, Equiv.coe_fn_mk, b, GeneralizedBottTower.bottMonomialBasis_apply,
      hirzMonomial_eq, hirzCoord, Module.Basis.coord_apply, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, mul_one, one_mul]
    abel
  have haug : (hirzebruchTower a).bottAugmentation R z = hirzCoord a R 0 0 z := by
    conv_lhs => rw [hexp]
    simp [GeneralizedBottTower.bottAugmentation_gen]
  rwa [← haug] at hexp

/-- Over a reduced commutative ring $R$, an element of $H^*(F_a; R)$ is nilpotent if and only if
its augmentation vanishes. -/
theorem hirzebruchTower_nilpotent_iff_bottAugmentation_eq_zero (a : ℤ) (R : Type*)
    [CommRing R] [IsReduced R] (z : (hirzebruchTower a).BottCohomologyRing R) :
    IsNilpotent z ↔ (hirzebruchTower a).bottAugmentation R z = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    refine IsReduced.eq_zero _ ⟨n, ?_⟩
    rw [← map_pow, hn, map_zero]
  · intro haug
    refine ⟨3, ?_⟩
    have hexp := hirz_expand a R z
    rw [haug, zero_smul, zero_add] at hexp
    have hsq : z ^ 2 = (2 * hirzCoord a R 1 0 z * hirzCoord a R 0 1 z -
        (a : R) * hirzCoord a R 0 1 z ^ 2) •
        ((hirzebruchTower a).bottCohomologyGen R 0 * (hirzebruchTower a).bottCohomologyGen R 1)
          := by
      conv_lhs => rw [sq, hexp]
      rw [hirzebruch_mul_nilpotent]; congr 1; ring
    calc z ^ 3 = z * z ^ 2 := by ring
      _ = ((hirzCoord a R 1 0 z • (hirzebruchTower a).bottCohomologyGen R 0 +
            hirzCoord a R 0 1 z • (hirzebruchTower a).bottCohomologyGen R 1 +
            hirzCoord a R 1 1 z • ((hirzebruchTower a).bottCohomologyGen R 0 *
              (hirzebruchTower a).bottCohomologyGen R 1)) *
          ((0 : R) • (hirzebruchTower a).bottCohomologyGen R 0 +
            (0 : R) • (hirzebruchTower a).bottCohomologyGen R 1 +
            (2 * hirzCoord a R 1 0 z * hirzCoord a R 0 1 z -
              (a : R) * hirzCoord a R 0 1 z ^ 2) •
              ((hirzebruchTower a).bottCohomologyGen R 0 *
                (hirzebruchTower a).bottCohomologyGen R 1))) := by
            rw [← hexp, hsq]; simp
      _ = 0 := by rw [hirzebruch_mul_nilpotent]; simp

private lemma isHomogeneous_aeval_linear {h : ℕ} {R : Type*} [CommRing R]
    {f : Fin h → MvPolynomial (Fin h) R} (hf : ∀ i : Fin h, (f i).IsHomogeneous 1)
    {d : ℕ} {p : MvPolynomial (Fin h) R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hsum : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : (∏ i ∈ m.support, f i ^ m i).IsHomogeneous (∑ i ∈ m.support, m i) :=
    MvPolynomial.IsHomogeneous.prod m.support (fun i ↦ f i ^ m i) (fun i ↦ m i) fun i _ ↦ by
      simpa using (hf i).pow (m i)
  rwa [hsum] at hprod

private noncomputable def hirzLinearPoly {R : Type*} [CommRing R] (c : R) :
    Fin 2 → MvPolynomial (Fin 2) R :=
  fun i ↦ if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + c • MvPolynomial.X 0

private lemma isHomogeneous_hirzLinearPoly {R : Type*} [CommRing R] (c : R) (i : Fin 2) :
    (hirzLinearPoly c i).IsHomogeneous 1 := by
  fin_cases i
  · simpa [hirzLinearPoly] using MvPolynomial.isHomogeneous_X R (0 : Fin 2)
  · change (MvPolynomial.X 1 + c • MvPolynomial.X 0 : MvPolynomial (Fin 2) R).IsHomogeneous 1
    refine (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).add ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).C_mul _

private noncomputable def hirzLinearHom {R : Type*} [CommRing R] (a b : ℤ) (c : R)
    (hc : 2 * c + (a : R) = (b : R)) :
    (hirzebruchTower a).BottCohomologyRing R →ₐ[R] (hirzebruchTower b).BottCohomologyRing R :=
  (hirzebruchTower a).bottCohomologyLift R
    (((hirzebruchTower b).bottCohomologyMk R).comp (MvPolynomial.aeval (hirzLinearPoly c)))
    fun i ↦ by
      fin_cases i
      · change (hirzebruchTower b).bottCohomologyMk R
          (MvPolynomial.aeval (hirzLinearPoly c) ((hirzebruchTower a).stageRelationPoly R 0)) = 0
        rw [hirzebruchTower_stageRelationPoly_zero, map_pow, map_pow, MvPolynomial.aeval_X]
        change (hirzebruchTower b).bottCohomologyGen R 0 ^ 2 = 0
        exact hirzebruchTower_gen_zero_sq b R
      · change (hirzebruchTower b).bottCohomologyMk R
          (MvPolynomial.aeval (hirzLinearPoly c) ((hirzebruchTower a).stageRelationPoly R 1)) = 0
        rw [hirzebruchTower_stageRelationPoly_one, map_add, map_pow, map_smul, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_add, map_pow, map_smul, map_mul]
        let y₀ := (hirzebruchTower b).bottCohomologyGen R 0
        let y₁ := (hirzebruchTower b).bottCohomologyGen R 1
        have h0 : y₀ ^ 2 = 0 := hirzebruchTower_gen_zero_sq b R
        have h1 : y₁ ^ 2 = -((b : R) • (y₀ * y₁)) := hirzebruchTower_gen_one_sq b R
        have hlin0 : (hirzebruchTower b).bottCohomologyMk R (hirzLinearPoly c 0) = y₀ := rfl
        have hlin1 : (hirzebruchTower b).bottCohomologyMk R (hirzLinearPoly c 1) =
            y₁ + c • y₀ := by
          change (hirzebruchTower b).bottCohomologyMk R
            (MvPolynomial.X 1 + c • MvPolynomial.X 0) = _
          rw [map_add, map_smul]; rfl
        rw [hlin0, hlin1]
        calc (y₁ + c • y₀) ^ 2 + (a : R) • (y₀ * (y₁ + c • y₀))
            = y₁ ^ 2 + (2 * c + (a : R)) • (y₀ * y₁) + (c ^ 2 + (a : R) * c) • y₀ ^ 2 := by
                simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_ofNat]; ring
          _ = 0 := by rw [h1, hc, h0, smul_zero, add_zero, neg_add_cancel]

private lemma hirzLinearHom_gen_zero {R : Type*} [CommRing R] (a b : ℤ) (c : R)
    (hc : 2 * c + (a : R) = (b : R)) :
    hirzLinearHom a b c hc ((hirzebruchTower a).bottCohomologyGen R 0) =
      (hirzebruchTower b).bottCohomologyGen R 0 := by
  rw [GeneralizedBottTower.bottCohomologyGen_def, hirzLinearHom,
    GeneralizedBottTower.bottCohomologyLift_mk, AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

private lemma hirzLinearHom_gen_one {R : Type*} [CommRing R] (a b : ℤ) (c : R)
    (hc : 2 * c + (a : R) = (b : R)) :
    hirzLinearHom a b c hc ((hirzebruchTower a).bottCohomologyGen R 1) =
      (hirzebruchTower b).bottCohomologyGen R 1 +
        c • (hirzebruchTower b).bottCohomologyGen R 0 := by
  rw [GeneralizedBottTower.bottCohomologyGen_def, hirzLinearHom,
    GeneralizedBottTower.bottCohomologyLift_mk, AlgHom.comp_apply, MvPolynomial.aeval_X]
  change (hirzebruchTower b).bottCohomologyMk R (MvPolynomial.X 1 + c • MvPolynomial.X 0) = _
  rw [map_add, map_smul]; rfl

private noncomputable def hirzLinearEquiv {R : Type*} [CommRing R] (a b : ℤ) (c : R)
    (hc : 2 * c + (a : R) = (b : R)) :
    (hirzebruchTower a).BottCohomologyRing R ≃ₐ[R] (hirzebruchTower b).BottCohomologyRing R := by
  have hc' : 2 * (-c) + (b : R) = (a : R) := by rw [← hc]; ring
  refine AlgEquiv.ofAlgHom (hirzLinearHom a b c hc) (hirzLinearHom b a (-c) hc')
    (GeneralizedBottTower.bottCohomologyAlgHom_ext fun i ↦ ?_)
    (GeneralizedBottTower.bottCohomologyAlgHom_ext fun i ↦ ?_)
  · fin_cases i
    · change hirzLinearHom a b c hc (hirzLinearHom b a (-c) hc'
        ((hirzebruchTower b).bottCohomologyGen R 0)) = (hirzebruchTower b).bottCohomologyGen R 0
      rw [hirzLinearHom_gen_zero, hirzLinearHom_gen_zero]
    · change hirzLinearHom a b c hc (hirzLinearHom b a (-c) hc'
        ((hirzebruchTower b).bottCohomologyGen R 1)) = (hirzebruchTower b).bottCohomologyGen R 1
      rw [hirzLinearHom_gen_one, map_add, map_smul, hirzLinearHom_gen_one, hirzLinearHom_gen_zero,
        neg_smul]
      abel
  · fin_cases i
    · change hirzLinearHom b a (-c) hc' (hirzLinearHom a b c hc
        ((hirzebruchTower a).bottCohomologyGen R 0)) = (hirzebruchTower a).bottCohomologyGen R 0
      rw [hirzLinearHom_gen_zero, hirzLinearHom_gen_zero]
    · change hirzLinearHom b a (-c) hc' (hirzLinearHom a b c hc
        ((hirzebruchTower a).bottCohomologyGen R 1)) = (hirzebruchTower a).bottCohomologyGen R 1
      rw [hirzLinearHom_gen_one, map_add, map_smul, hirzLinearHom_gen_one, hirzLinearHom_gen_zero,
        neg_smul]
      abel

private lemma isGradedRingEquiv_hirzLinearEquiv {R : Type*} [CommRing R] (a b : ℤ) (c : R)
    (hc : 2 * c + (a : R) = (b : R)) :
    IsGradedRingEquiv
      (fun d ↦ ((hirzebruchTower a).bottHomogeneousSubmodule R d : Set _))
      (fun d ↦ ((hirzebruchTower b).bottHomogeneousSubmodule R d : Set _))
      (hirzLinearEquiv a b c hc).toRingEquiv := by
  refine isGradedRingEquiv_iff.mpr ⟨fun d x hx ↦ ?_, fun d y hy ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mp hx
    exact GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mpr
      ⟨MvPolynomial.aeval (hirzLinearPoly c) p,
        isHomogeneous_aeval_linear (isHomogeneous_hirzLinearPoly c) hp, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mp hy
    exact GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mpr
      ⟨MvPolynomial.aeval (hirzLinearPoly (-c)) q,
        isHomogeneous_aeval_linear (isHomogeneous_hirzLinearPoly (-c)) hq, rfl⟩

private lemma int_shift_cast {R : Type*} [CommRing R] {a b k : ℤ} (hk : 2 * k + a = b) :
    2 * (k : R) + (a : R) = (b : R) := by
  have h := congr_arg (Int.cast : ℤ → R) hk
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h

/-- Whenever $2k + a = b$, sending $x_0 \mapsto y_0$ and $x_1 \mapsto y_1 + k y_0$ induces an
$R$-algebra isomorphism $H^*(F_a; R) \simeq_R H^*(F_b; R)$. -/
noncomputable def hirzebruchShiftAlgEquiv (a b k : ℤ) (hk : 2 * k + a = b)
    (R : Type*) [CommRing R] :
    (hirzebruchTower a).BottCohomologyRing R ≃ₐ[R] (hirzebruchTower b).BottCohomologyRing R :=
  hirzLinearEquiv a b (k : R) (int_shift_cast hk)

/-- `hirzebruchShiftAlgEquiv` is a graded ring isomorphism. -/
theorem isGradedRingEquiv_hirzebruchShiftAlgEquiv (a b k : ℤ) (hk : 2 * k + a = b)
    (R : Type*) [CommRing R] :
    IsGradedRingEquiv
      (fun d ↦ ((hirzebruchTower a).bottHomogeneousSubmodule R d : Set _))
      (fun d ↦ ((hirzebruchTower b).bottHomogeneousSubmodule R d : Set _))
      (hirzebruchShiftAlgEquiv a b k hk R).toRingEquiv :=
  isGradedRingEquiv_hirzLinearEquiv a b (k : R) (int_shift_cast hk)

private lemma hirzebruchTower_zero_eq_trivial (a : ℤ) :
    hirzebruchTower 0 =
      GeneralizedBottTower.trivialGeneralizedBottTower (hirzebruchTower a).fiberDim
        (hirzebruchTower a).fiberDim_pos :=
  (hirzebruchTower 0).eq_trivialGeneralizedBottTower_of_isTrivialTower
    ((isTrivialTower_hirzebruchTower_iff 0).mpr rfl)

/-- Explicit rational cohomology equivalence $H^*(F_a; \mathbb{Q}) \simeq_{\mathbb{Q}}
H^*(F_0; \mathbb{Q})$ sending $x_0 \mapsto y_0$ and $x_1 \mapsto y_1 - \frac{a}{2} y_0$. -/
noncomputable def hirzebruchRatTrivialAlgEquiv (a : ℤ) :
    (hirzebruchTower a).BottCohomologyRing ℚ ≃ₐ[ℚ] (hirzebruchTower 0).BottCohomologyRing ℚ :=
  hirzLinearEquiv a 0 (-(a : ℚ) / 2) (by push_cast; ring)

/-- Every Hirzebruch Bott tower $F_a$ is $\mathbb{Q}$-trivial. -/
theorem isQTrivial_hirzebruchTower (a : ℤ) : (hirzebruchTower a).IsQTrivial := by
  rw [GeneralizedBottTower.isQTrivial_def, GeneralizedBottTower.isRingTrivial_def,
    ← hirzebruchTower_zero_eq_trivial a]
  exact ⟨(hirzebruchRatTrivialAlgEquiv a).toRingEquiv,
    isGradedRingEquiv_hirzLinearEquiv a 0 (-(a : ℚ) / 2) (by push_cast; ring)⟩

private lemma zmod2_hirzebruch_parity :
    ∀ a b p q r s : ZMod 2,
      b * q ^ 2 = 0 →
      a * (p * s + q * r - b * q * s) - b * s ^ 2 = 0 →
      p * s - q * r = 1 →
      a = b := by
  decide

private lemma zmod2_eq_one_of_isUnit : ∀ z : ZMod 2, IsUnit z → z = 1 := by decide

private lemma hirz_expand_of_aug_zero (a : ℤ) (R : Type*) [CommRing R]
    {z : (hirzebruchTower a).BottCohomologyRing R}
    (haug : (hirzebruchTower a).bottAugmentation R z = 0) :
    z = hirzCoord a R 1 0 z • (hirzebruchTower a).bottCohomologyGen R 0 +
        hirzCoord a R 0 1 z • (hirzebruchTower a).bottCohomologyGen R 1 +
        hirzCoord a R 1 1 z • ((hirzebruchTower a).bottCohomologyGen R 0 *
          (hirzebruchTower a).bottCohomologyGen R 1) := by
  have h := hirz_expand a R z
  rw [haug, zero_smul, zero_add] at h
  exact h

/-- Any (not necessarily graded) ring isomorphism $H^*(F_a; \mathbb{Z}) \simeq+* H^*(F_b;
\mathbb{Z})$ forces $a \equiv b \pmod{2}$. -/
theorem modTwo_of_hirzebruchRingEquiv {a b : ℤ}
    (Φ : (hirzebruchTower a).BottCohomologyRing ℤ ≃+* (hirzebruchTower b).BottCohomologyRing ℤ) :
    a ≡ b [ZMOD 2] := by
  let x₀ := (hirzebruchTower a).bottCohomologyGen ℤ 0
  let x₁ := (hirzebruchTower a).bottCohomologyGen ℤ 1
  let y₀ := (hirzebruchTower b).bottCohomologyGen ℤ 0
  let y₁ := (hirzebruchTower b).bottCohomologyGen ℤ 1
  have haug_fx0 : (hirzebruchTower b).bottAugmentation ℤ (Φ x₀) = 0 :=
    (hirzebruchTower_nilpotent_iff_bottAugmentation_eq_zero b ℤ (Φ x₀)).mp
      ⟨2, by rw [← map_pow, hirzebruchTower_gen_zero_sq, map_zero]⟩
  have haug_fx1 : (hirzebruchTower b).bottAugmentation ℤ (Φ x₁) = 0 :=
    (hirzebruchTower_nilpotent_iff_bottAugmentation_eq_zero b ℤ (Φ x₁)).mp
      ⟨3, by rw [← map_pow, hirzebruchTower_gen_one_cube, map_zero]⟩
  have haug_gy0 : (hirzebruchTower a).bottAugmentation ℤ (Φ.symm y₀) = 0 :=
    (hirzebruchTower_nilpotent_iff_bottAugmentation_eq_zero a ℤ (Φ.symm y₀)).mp
      ⟨2, by rw [← map_pow, hirzebruchTower_gen_zero_sq, map_zero]⟩
  have haug_gy1 : (hirzebruchTower a).bottAugmentation ℤ (Φ.symm y₁) = 0 :=
    (hirzebruchTower_nilpotent_iff_bottAugmentation_eq_zero a ℤ (Φ.symm y₁)).mp
      ⟨3, by rw [← map_pow, hirzebruchTower_gen_one_cube, map_zero]⟩
  let p := hirzCoord b ℤ 1 0 (Φ x₀)
  let q := hirzCoord b ℤ 0 1 (Φ x₀)
  let u := hirzCoord b ℤ 1 1 (Φ x₀)
  let r := hirzCoord b ℤ 1 0 (Φ x₁)
  let s := hirzCoord b ℤ 0 1 (Φ x₁)
  let v := hirzCoord b ℤ 1 1 (Φ x₁)
  have hfx0 : Φ x₀ = p • y₀ + q • y₁ + u • (y₀ * y₁) := hirz_expand_of_aug_zero b ℤ haug_fx0
  have hfx1 : Φ x₁ = r • y₀ + s • y₁ + v • (y₀ * y₁) := hirz_expand_of_aug_zero b ℤ haug_fx1
  have hprod : Φ (x₀ * x₁) = (p * s + q * r - b * q * s) • (y₀ * y₁) := by
    rw [map_mul, hfx0, hfx1]
    exact hirzebruch_mul_nilpotent b ℤ p q u r s v
  have hsq0 : Φ x₀ ^ 2 = (2 * p * q - b * q ^ 2) • (y₀ * y₁) := by
    rw [sq, hfx0]
    have hm := hirzebruch_mul_nilpotent b ℤ p q u p q u
    change (p • y₀ + q • y₁ + u • (y₀ * y₁)) * (p • y₀ + q • y₁ + u • (y₀ * y₁)) =
      (p * q + q * p - b * q * q) • (y₀ * y₁) at hm
    rw [hm]; congr 1; ring
  have hsq1 : Φ x₁ ^ 2 = (2 * r * s - b * s ^ 2) • (y₀ * y₁) := by
    rw [sq, hfx1]
    have hm := hirzebruch_mul_nilpotent b ℤ r s v r s v
    change (r • y₀ + s • y₁ + v • (y₀ * y₁)) * (r • y₀ + s • y₁ + v • (y₀ * y₁)) =
      (r * s + s * r - b * s * s) • (y₀ * y₁) at hm
    rw [hm]; congr 1; ring
  have htop1 : hirzCoord b ℤ 1 1 (y₀ * y₁) = 1 := by
    simpa [y₀, y₁] using hirzCoord_monomial b ℤ 1 1 1 1
  have heq1 : 2 * p * q - b * q ^ 2 = 0 := by
    have h0 : Φ x₀ ^ 2 = 0 := by rw [← map_pow, hirzebruchTower_gen_zero_sq, map_zero]
    rw [hsq0] at h0
    have hc := congr_arg (hirzCoord b ℤ 1 1) h0
    rw [map_zsmul, htop1, zsmul_eq_mul, mul_one, map_zero] at hc
    exact hc
  have heq2 : (2 * r * s - b * s ^ 2) + a * (p * s + q * r - b * q * s) = 0 := by
    have hx' : x₁ ^ 2 + a • (x₀ * x₁) = 0 := by
      have hx : x₁ ^ 2 = -(a • (x₀ * x₁)) := hirzebruchTower_gen_one_sq a ℤ
      rw [hx, neg_add_cancel]
    have hrel : Φ x₁ ^ 2 + a • Φ (x₀ * x₁) = 0 := by
      have hmap := congr_arg Φ hx'
      rwa [map_add, map_pow, map_zsmul, map_zero] at hmap
    rw [hsq1, hprod, smul_smul, ← add_smul] at hrel
    have hc := congr_arg (hirzCoord b ℤ 1 1) hrel
    rw [map_zsmul, htop1, zsmul_eq_mul, mul_one, map_zero] at hc
    exact hc
  let cB : Fin 2 → (hirzebruchTower b).BottCohomologyRing ℤ →ₗ[ℤ] ℤ :=
    fun i ↦ if i = 0 then hirzCoord b ℤ 1 0 else hirzCoord b ℤ 0 1
  let cA : Fin 2 → (hirzebruchTower a).BottCohomologyRing ℤ →ₗ[ℤ] ℤ :=
    fun i ↦ if i = 0 then hirzCoord a ℤ 1 0 else hirzCoord a ℤ 0 1
  have hcB_gen : ∀ i j : Fin 2, cB i ((hirzebruchTower b).bottCohomologyGen ℤ j) =
      if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · have h := hirzCoord_monomial b ℤ 1 0 1 0
      simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one, and_self, ↓reduceIte] at h
      exact h
    · have h := hirzCoord_monomial b ℤ 1 0 0 1
      simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, one_mul, Fin.reduceEq, and_false,
        ↓reduceIte] at h
      exact h
    · have h := hirzCoord_monomial b ℤ 0 1 1 0
      simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one, Fin.reduceEq, and_false,
        ↓reduceIte] at h
      exact h
    · have h := hirzCoord_monomial b ℤ 0 1 0 1
      simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, one_mul, and_self, ↓reduceIte] at h
      exact h
  have hcB_top : ∀ i : Fin 2, cB i (y₀ * y₁) = 0 := fun i ↦ by
    fin_cases i
    · have h := hirzCoord_monomial b ℤ 1 0 1 1
      simp only [Fin.val_one, pow_one, Fin.reduceEq, and_false, ↓reduceIte] at h
      exact h
    · have h := hirzCoord_monomial b ℤ 0 1 1 1
      simp only [Fin.val_one, pow_one, Fin.reduceEq, false_and, ↓reduceIte] at h
      exact h
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    cB i (Φ ((hirzebruchTower a).bottCohomologyGen ℤ j))
  let N : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    cA i (Φ.symm ((hirzebruchTower b).bottCohomologyGen ℤ j))
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    have haug_j : (hirzebruchTower a).bottAugmentation ℤ
        (Φ.symm ((hirzebruchTower b).bottCohomologyGen ℤ j)) = 0 := by
      fin_cases j
      · exact haug_gy0
      · exact haug_gy1
    have hgy : Φ.symm ((hirzebruchTower b).bottCohomologyGen ℤ j) =
        N 0 j • x₀ + N 1 j • x₁ +
          hirzCoord a ℤ 1 1 (Φ.symm ((hirzebruchTower b).bottCohomologyGen ℤ j)) • (x₀ * x₁) :=
      hirz_expand_of_aug_zero a ℤ haug_j
    have happ : (hirzebruchTower b).bottCohomologyGen ℤ j =
        N 0 j • Φ x₀ + N 1 j • Φ x₁ +
          hirzCoord a ℤ 1 1 (Φ.symm ((hirzebruchTower b).bottCohomologyGen ℤ j)) • Φ (x₀ * x₁) := by
      have h := congr_arg Φ hgy
      rwa [RingEquiv.apply_symm_apply, map_add, map_add, map_zsmul, map_zsmul, map_zsmul] at h
    have hcoord := congr_arg (cB i) happ
    rw [hcB_gen, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hprod, map_zsmul, hcB_top,
      zsmul_zero, zsmul_zero, add_zero] at hcoord
    change M i 0 * N 0 j + M i 1 * N 1 j = if i = j then 1 else 0
    rw [hcoord]; simp only [M, Matrix.of_apply, x₀, x₁, zsmul_eq_mul, Int.cast_id]; ring
  have hdet_mul : (p * s - q * r) * N.det = 1 := by
    have hdm : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    have hMd : M.det = p * s - q * r := by
      rw [Matrix.det_fin_two]
      change p * s - r * q = p * s - q * r
      ring
    rwa [hMd] at hdm
  have hdet_z2 : (p : ZMod 2) * (s : ZMod 2) - (q : ZMod 2) * (r : ZMod 2) = 1 := by
    have hcast := congr_arg (Int.cast : ℤ → ZMod 2) hdet_mul
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one] at hcast
    exact zmod2_eq_one_of_isUnit _ (isUnit_iff_exists_inv.mpr ⟨_, hcast⟩)
  have h1_z2 : (b : ZMod 2) * (q : ZMod 2) ^ 2 = 0 := by
    have hc := congr_arg (Int.cast : ℤ → ZMod 2) heq1
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, h2,
      zero_mul, zero_sub, neg_eq_zero] at hc
    exact hc
  have h2_z2 : (a : ZMod 2) * ((p : ZMod 2) * (s : ZMod 2) + (q : ZMod 2) * (r : ZMod 2) -
      (b : ZMod 2) * (q : ZMod 2) * (s : ZMod 2)) - (b : ZMod 2) * (s : ZMod 2) ^ 2 = 0 := by
    have hc := congr_arg (Int.cast : ℤ → ZMod 2) heq2
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_zero, h2, zero_mul, zero_sub] at hc
    linear_combination hc
  exact (ZMod.intCast_eq_intCast_iff a b 2).mp
    (zmod2_hirzebruch_parity a b p q r s h1_z2 h2_z2 hdet_z2)

/-- Ungraded integral cohomology ring classification of Hirzebruch surfaces:
$H^*(F_a; \mathbb{Z}) \simeq+* H^*(F_b; \mathbb{Z})$ if and only if $a \equiv b \pmod{2}$. -/
theorem hirzebruchTwoStage_ringEquiv_iff (a b : ℤ) :
    Nonempty ((hirzebruchTower a).BottCohomologyRing ℤ ≃+*
      (hirzebruchTower b).BottCohomologyRing ℤ) ↔ a ≡ b [ZMOD 2] := by
  refine ⟨fun ⟨Φ⟩ ↦ modTwo_of_hirzebruchRingEquiv Φ, fun hmod ↦ ?_⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  exact ⟨(hirzebruchShiftAlgEquiv a b k (by linarith) ℤ).toRingEquiv⟩

/-- Graded integral cohomology ring classification of Hirzebruch surfaces:
there is a graded ring isomorphism $H^*(F_a; \mathbb{Z}) \simeq+* H^*(F_b; \mathbb{Z})$ if and
only if $a \equiv b \pmod{2}$. -/
theorem hirzebruchTwoStage_parityCohomology_iso_iff (a b : ℤ) :
    (∃ Φ : (hirzebruchTower a).BottCohomologyRing ℤ ≃+* (hirzebruchTower b).BottCohomologyRing ℤ,
      IsGradedRingEquiv
        (fun d ↦ ((hirzebruchTower a).bottHomogeneousSubmodule ℤ d : Set _))
        (fun d ↦ ((hirzebruchTower b).bottHomogeneousSubmodule ℤ d : Set _)) Φ) ↔
      a ≡ b [ZMOD 2] := by
  refine ⟨fun ⟨Φ, _⟩ ↦ modTwo_of_hirzebruchRingEquiv Φ, fun hmod ↦ ?_⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  exact ⟨(hirzebruchShiftAlgEquiv a b k (by linarith) ℤ).toRingEquiv,
    isGradedRingEquiv_hirzebruchShiftAlgEquiv a b k (by linarith) ℤ⟩

/-- A Hirzebruch Bott tower $F_a$ is $\mathbb{Z}$-trivial if and only if $a$ is even. -/
theorem isZTrivial_hirzebruchTower_iff (a : ℤ) : (hirzebruchTower a).IsZTrivial ↔ Even a := by
  rw [GeneralizedBottTower.isZTrivial_def, GeneralizedBottTower.isRingTrivial_def,
    ← hirzebruchTower_zero_eq_trivial a, hirzebruchTwoStage_parityCohomology_iso_iff]
  refine ⟨fun hmod ↦ ?_, fun ⟨k, hk⟩ ↦ Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  exact ⟨k, by linarith⟩

end HirzebruchParityClassification

/-! ### Section 4: Concrete $F_0$ vs $F_1$ (and $F_2$) Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete non-vacuity and sharpness witness on Hirzebruch two-stage Bott towers separating
$F_0$, $F_1$, and $F_2$:
1. $F_0$ is trivial and $\mathbb{Z}$-trivial;
2. $F_1$ is a nontrivial Bott tower, is not $\mathbb{Z}$-trivial, admits no integral cohomology ring
   isomorphism (graded or ungraded) with $F_0$, yet is $\mathbb{Q}$-trivial;
3. $F_2$ is $\mathbb{Z}$-trivial while not a trivial tower;
4. the effective-exponent matrix on $F_1$ at the successor section is upper-triangular unipotent
   with determinant $1$ and nonzero off-diagonal entry $1$. -/
theorem hirzebruchSurface_bottStageTwo_witness :
    (hirzebruchTower 0).IsTrivialTower ∧
    (hirzebruchTower 0).IsZTrivial ∧
    (hirzebruchTower 1).IsBottTower ∧
    ¬ (hirzebruchTower 1).IsTrivialTower ∧
    ¬ (hirzebruchTower 1).IsZTrivial ∧
    IsEmpty ((hirzebruchTower 1).BottCohomologyRing ℤ ≃+*
      (hirzebruchTower 0).BottCohomologyRing ℤ) ∧
    (hirzebruchTower 1).IsQTrivial ∧
    ¬ (hirzebruchTower 2).IsTrivialTower ∧
    (hirzebruchTower 2).IsZTrivial ∧
    (effExponentUpperMatrix (hirzebruchTower 1)
      (fun i ↦ ⟨1, by rw [hirzebruchTower_fiberDim]; decide⟩)).det = 1 ∧
    effExponentUpperMatrix (hirzebruchTower 1)
      (fun i ↦ ⟨1, by rw [hirzebruchTower_fiberDim]; decide⟩) 0 1 = 1 := by
  refine ⟨(isTrivialTower_hirzebruchTower_iff 0).mpr rfl,
    (isZTrivial_hirzebruchTower_iff 0).mpr ⟨0, rfl⟩,
    isBottTower_hirzebruchTower 1,
    fun h ↦ by simpa using (isTrivialTower_hirzebruchTower_iff 1).mp h,
    fun h ↦ by obtain ⟨k, hk⟩ := (isZTrivial_hirzebruchTower_iff 1).mp h; omega,
    ⟨fun Φ ↦ by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (modTwo_of_hirzebruchRingEquiv Φ)
      omega⟩,
    isQTrivial_hirzebruchTower 1,
    fun h ↦ by simpa using (isTrivialTower_hirzebruchTower_iff 2).mp h,
    (isZTrivial_hirzebruchTower_iff 2).mpr ⟨1, rfl⟩,
    by rw [effExponentUpperMatrix_def, effExponent_upperTriangular_unipotent_simp],
    ?_⟩
  rw [effExponentUpperMatrix_apply]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
  have h1 : (⟨1, by rw [hirzebruchTower_fiberDim]; decide⟩ :
      Fin ((hirzebruchTower 1).fiberDim 1 + 1)) =
      (⟨0, (hirzebruchTower 1).fiberDim_pos 1⟩ : Fin ((hirzebruchTower 1).fiberDim 1)).succ := rfl
  rw [h1, GeneralizedBottTower.effExponent_succ]
  rfl

end ConcreteWitnesses

end AlgebraicTopology.BottTowerFibrationInterop
