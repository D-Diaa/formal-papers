module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

/-!
# Affine-Quadratic Invariants, Implicit Midpoint, and Symplectic DISRK Composition

Exact affine-quadratic increment identities for arbitrary and symplectic Runge–Kutta methods,
characterization and conservation/equivariance/time-symmetry of the implicit midpoint step,
diagonally implicit symplectic Runge–Kutta (DISRK) composition tableaus, Yoshida's fourth-order
symmetric composition weights, and non-vacuity and sharpness witnesses.

## Main declarations

- `ButcherTableau.affineQuadratic_stageOut_sub`,
  `ButcherTableau.IsSymplecticTableau.bilin_add_linear_stageOut`,
  `ButcherTableau.IsSymplecticTableau.affineQuadratic_stageOut`,
  `ButcherTableau.IsSymplecticTableau.affineQuadratic_rkStep`,
  `ButcherTableau.IsSymplecticTableau.matrixQuadratic_stageOut`,
  `NumericalAnalysis.hasFDerivAt_affineQuadratic`, `NumericalAnalysis.fderiv_affineQuadratic_apply`,
  `NumericalAnalysis.fderiv_affineQuadratic_eq_zero_iff`,
  `ButcherTableau.IsSymplecticTableau.affineQuadratic_stageOut_of_fderiv`.
- `NumericalAnalysis.IsMidpointStep`, `NumericalAnalysis.isMidpointStep_zero`,
  `NumericalAnalysis.isMidpointStep_iff_div`, `NumericalAnalysis.isMidpointStep_swap_iff`,
  `NumericalAnalysis.isMidpointStep_iff_implicitMidpointTableau`,
  `NumericalAnalysis.IsMidpointStep.eq_rkStep`, `ButcherTableau.IsStageSolution.map_affine`,
  `ButcherTableau.stageOut_map_affine`, `NumericalAnalysis.IsMidpointStep.map_affine`,
  `NumericalAnalysis.IsMidpointStep.affineQuadratic`,
  `NumericalAnalysis.IsMidpointStep.matrixQuadratic`.
- `ButcherTableau.disrkComposition`, `ButcherTableau.disrkComposition_isDiagonallyImplicit`,
  `ButcherTableau.disrkComposition_isNodeConsistent`,
  `ButcherTableau.disrkComposition_isSymplecticTableau`,
  `ButcherTableau.disrkComposition_isOrderOne`, `NumericalAnalysis.IsMidpointComposition`,
  `NumericalAnalysis.isMidpointComposition_zero`, `NumericalAnalysis.isMidpointComposition_one`,
  `NumericalAnalysis.isMidpointComposition_iff_disrkComposition`,
  `NumericalAnalysis.IsMidpointComposition.affineQuadratic`,
  `NumericalAnalysis.IsMidpointComposition.matrixQuadratic`,
  `NumericalAnalysis.isMidpointComposition_swap_iff`.
- `NumericalAnalysis.yoshidaFourthWeights`, `NumericalAnalysis.yoshidaFourthWeights_two_eq_zero`,
  `NumericalAnalysis.sum_yoshidaFourthWeights`, `NumericalAnalysis.sum_yoshidaFourthWeights_cube`,
  `NumericalAnalysis.disrkComposition_yoshidaFourthWeights_isSymplecticTableau`,
  `NumericalAnalysis.harmonicOscillator2D_midpoint_energy`,
  `NumericalAnalysis.harmonicOscillator2D_yoshida_energy`,
  `NumericalAnalysis.bilinearConstraint3D_midpoint_invariant`,
  `NumericalAnalysis.bilinearConstraint3D_yoshida_invariant`,
  `NumericalAnalysis.forwardEuler_harmonicOscillator2D_energy_ne`,
  `NumericalAnalysis.backwardEuler_harmonicOscillator2D_energy_ne`,
  `NumericalAnalysis.exists_quadraticInvariant_witnesses`.
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### 1. Affine-Quadratic Invariants for Runge–Kutta Methods -/

namespace ButcherTableau
section AffineQuadratic
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Exact Affine-Quadratic Increment Identity for Runge–Kutta Stage Readouts**: for any
`s`-stage tableau `T`, arbitrary bilinear form `B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ`, linear functional
`ℓ : E →ₗ[ℝ] ℝ`, `c : ℝ`, and stage solution `Y`, computes `(B y₁ y₁ + ℓ y₁ + c) -
(B y₀ y₀ + ℓ y₀ + c)` via stage tangency and the Burrage–Butcher matrix. -/
theorem affineQuadratic_stageOut_sub (T : ButcherTableau s) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolution f h y₀ Y) :
    let y₁ := T.stageOut f h y₀ Y
    (B y₁ y₁ + ℓ y₁ + c) - (B y₀ y₀ + ℓ y₀ + c) =
      h * ∑ i : Fin s, T.weights i * (B (Y i) (f (Y i)) + B (f (Y i)) (Y i) + ℓ (f (Y i))) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
          T.burrageButcherMatrix i j * B (f (Y i)) (f (Y j)) := by
  let F : Fin s → E := fun i ↦ f (Y i)
  have hy0 : ∀ i : Fin s, y₀ = Y i - h • ∑ j : Fin s, T.matrix i j • F j := fun i ↦ by
    have hi := isStageSolution_iff_forall.mp hY i; dsimp only [F]; rw [← hi]; abel
  have hB_exp : B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) - B y₀ y₀ =
      h * ∑ i : Fin s, T.weights i * B y₀ (F i) + h * ∑ i : Fin s, T.weights i * B (F i) y₀ +
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (F j) := by
    rw [stageOut_apply]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, smul_eq_mul, F]
    have hq : (∑ i : Fin s, T.weights i * (B y₀ (f (Y i)) +
          h * ∑ j : Fin s, T.weights j * B (f (Y j)) (f (Y i)))) =
        (∑ i : Fin s, T.weights i * B y₀ (f (Y i))) +
          h * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (f (Y i)) (f (Y j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (T.weights _) h,
        mul_assoc, ← Finset.mul_sum]
      congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq]; ring
  have hl_exp : ℓ (T.stageOut f h y₀ Y) - ℓ y₀ = h * ∑ i : Fin s, T.weights i * ℓ (F i) := by
    rw [stageOut_apply, map_add, add_sub_cancel_left, map_smul, map_sum, smul_eq_mul]
    simp_rw [map_smul, smul_eq_mul]; rfl
  have hcross1 : h * ∑ i : Fin s, T.weights i * B y₀ (F i) =
      h * ∑ i : Fin s, T.weights i * B (Y i) (F i) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * B (F i) (F j) := by
    have ht : ∀ i : Fin s, T.weights i * B y₀ (F i) = T.weights i * B (Y i) (F i) -
        h * ∑ j : Fin s, T.weights i * T.matrix i j * B (F j) (F i) := fun i ↦ by
      nth_rw 1 [hy0 i]; simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
        map_sum, LinearMap.sum_apply, smul_eq_mul, mul_sub]
      congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]; ring
  have hcross2 : h * ∑ i : Fin s, T.weights i * B (F i) y₀ =
      h * ∑ i : Fin s, T.weights i * B (F i) (Y i) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (F i) (F j) := by
    have ht : ∀ i : Fin s, T.weights i * B (F i) y₀ = T.weights i * B (F i) (Y i) -
        h * ∑ j : Fin s, T.weights i * T.matrix i j * B (F i) (F j) := fun i ↦ by
      nth_rw 1 [hy0 i]; simp only [map_sub, map_smul, map_sum, smul_eq_mul, mul_sub]
      congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hlin : (∑ i : Fin s, T.weights i * B (Y i) (F i)) +
        (∑ i : Fin s, T.weights i * B (F i) (Y i)) + (∑ i : Fin s, T.weights i * ℓ (F i)) =
      ∑ i : Fin s, T.weights i * (B (Y i) (F i) + B (F i) (Y i) + ℓ (F i)) := by
    simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad :
      (∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * B (F i) (F j)) +
        (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (F i) (F j)) -
        (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (F j)) =
      ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * B (F i) (F j) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, burrageButcherMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only; linear_combination hB_exp + hl_exp + hcross1 + hcross2 + h * hlin - h ^ 2 * hquad

/-- **Conservation of General Bilinear-Affine Invariants** at stagewise tangency. -/
theorem IsSymplecticTableau.bilin_add_linear_stageOut {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hstag : ∀ i : Fin s, B (Y i) (f (Y i)) + B (f (Y i)) (Y i) + ℓ (f (Y i)) = 0)
    (hY : T.IsStageSolution f h y₀ Y) :
    B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) + ℓ (T.stageOut f h y₀ Y) + c =
      B y₀ y₀ + ℓ y₀ + c := by
  have hid := T.affineQuadratic_stageOut_sub B ℓ c hY
  have hm0 := isSymplecticTableau_iff_forall.mp hT
  have h1 : (∑ i : Fin s, T.weights i *
      (B (Y i) (f (Y i)) + B (f (Y i)) (Y i) + ℓ (f (Y i)))) = 0 := by simp [hstag]
  have h2 : (∑ i : Fin s, ∑ j : Fin s,
      T.burrageButcherMatrix i j * B (f (Y i)) (f (Y j))) = 0 := by simp [hm0]
  dsimp only at hid; rw [h1, h2, mul_zero, mul_zero, sub_self, sub_eq_zero] at hid; exact hid

/-- Global tangency version of `IsSymplecticTableau.bilin_add_linear_stageOut`. -/
theorem IsSymplecticTableau.bilin_add_linear_stageOut_of_forall {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    {f : E → E} (hf : ∀ y : E, B y (f y) + B (f y) y + ℓ (f y) = 0)
    {h : ℝ} {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) :
    B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) + ℓ (T.stageOut f h y₀ Y) + c =
      B y₀ y₀ + ℓ y₀ + c := hT.bilin_add_linear_stageOut B ℓ c (fun i ↦ hf (Y i)) hY

/-- **Conservation of Symmetric Affine-Quadratic Invariants** at stagewise tangency. -/
theorem IsSymplecticTableau.affineQuadratic_stageOut {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hstag : ∀ i : Fin s, 2 * B (Y i) (f (Y i)) + ℓ (f (Y i)) = 0)
    (hY : T.IsStageSolution f h y₀ Y) :
    B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) + ℓ (T.stageOut f h y₀ Y) + c =
      B y₀ y₀ + ℓ y₀ + c :=
  hT.bilin_add_linear_stageOut B ℓ c
    (fun i ↦ by rw [hB_symm (f (Y i)) (Y i), ← two_mul]; exact hstag i) hY

/-- Global tangency version of `IsSymplecticTableau.affineQuadratic_stageOut`. -/
theorem IsSymplecticTableau.affineQuadratic_stageOut_of_forall {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) {f : E → E} (hf : ∀ y : E, 2 * B y (f y) + ℓ (f y) = 0)
    {h : ℝ} {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) :
    B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) + ℓ (T.stageOut f h y₀ Y) + c =
      B y₀ y₀ + ℓ y₀ + c := hT.affineQuadratic_stageOut B hB_symm ℓ c (fun i ↦ hf (Y i)) hY
end AffineQuadratic

section BanachRKStep
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- **Affine-Quadratic Conservation for Contraction Runge–Kutta Steps** `T.rkStep`. -/
theorem IsSymplecticTableau.affineQuadratic_rkStep {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) {f : E → E} {L θ h : ℝ}
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hfQ : ∀ y : E, 2 * B y (f y) + ℓ (f y) = 0) (y₀ : E) :
    let y₁ := T.rkStep hf_lip hL hθ hh y₀
    B y₁ y₁ + ℓ y₁ + c = B y₀ y₀ + ℓ y₀ + c := by
  dsimp only; rw [rkStep_def]
  exact hT.affineQuadratic_stageOut_of_forall B hB_symm ℓ c hfQ
    (T.isStageSolution_stages hf_lip hL hθ hh y₀)

/-- Multi-step conservation of affine-quadratic invariants along iterates `(T.rkStep ...)^[k]`. -/
theorem IsSymplecticTableau.affineQuadratic_rkStep_iterate {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) {f : E → E} {L θ h : ℝ}
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hfQ : ∀ y : E, 2 * B y (f y) + ℓ (f y) = 0)
    (y₀ : E) (k : ℕ) :
    let yk := (T.rkStep hf_lip hL hθ hh)^[k] y₀
    B yk yk + ℓ yk + c = B y₀ y₀ + ℓ y₀ + c := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢; rw [Function.iterate_succ_apply']
    exact (hT.affineQuadratic_rkStep B hB_symm ℓ c hf_lip hL hθ hh hfQ _).trans ih
end BanachRKStep

section MatrixQuadratic
private def matrixBilin {n : Type*} [Fintype n] (C : Matrix n n ℝ) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ dotProduct u (C *ᵥ v)
      map_add' := fun v w ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r v ↦ by rw [Matrix.mulVec_smul, dotProduct_smul]; rfl }
  map_add' u₁ u₂ := by ext v; simp [add_dotProduct]
  map_smul' r u := by ext v; simp [smul_dotProduct]

private def dotLinear {n : Type*} [Fintype n] (d : n → ℝ) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct d v
  map_add' v w := dotProduct_add d v w
  map_smul' r v := by rw [dotProduct_smul]; rfl

private lemma matrixBilin_tangency {n : Type*} [Fintype n] (C : Matrix n n ℝ) (d : n → ℝ)
    (y z : n → ℝ) :
    matrixBilin C y z + matrixBilin C z y + dotLinear d z = dotProduct ((C + Cᵀ) *ᵥ y + d) z := by
  change dotProduct y (C *ᵥ z) + dotProduct z (C *ᵥ y) + dotProduct d z =
    dotProduct ((C + Cᵀ) *ᵥ y + d) z
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm z (C *ᵥ y),
    Matrix.add_mulVec, add_dotProduct, add_dotProduct]; ring

/-- **Coordinate Matrix Affine-Quadratic Conservation for Symplectic RK Methods** on `n → ℝ`. -/
theorem IsSymplecticTableau.matrixQuadratic_stageOut {s : ℕ} {n : Type*} [Fintype n]
    {T : ButcherTableau s} (hT : T.IsSymplecticTableau) (C : Matrix n n ℝ) (d : n → ℝ) (c : ℝ)
    {f : (n → ℝ) → (n → ℝ)} (hfQ : ∀ y : n → ℝ, dotProduct ((C + Cᵀ) *ᵥ y + d) (f y) = 0)
    {h : ℝ} {y₀ : n → ℝ} {Y : Fin s → (n → ℝ)} (hY : T.IsStageSolution f h y₀ Y) :
    let y₁ := T.stageOut f h y₀ Y
    dotProduct y₁ (C *ᵥ y₁) + dotProduct d y₁ + c =
      dotProduct y₀ (C *ᵥ y₀) + dotProduct d y₀ + c :=
  hT.bilin_add_linear_stageOut_of_forall (matrixBilin C) (dotLinear d) c
    (fun y ↦ by rw [matrixBilin_tangency]; exact hfQ y) hY

/-- Symmetric-matrix specialization (`Cᵀ = C`) of `matrixQuadratic_stageOut`. -/
theorem IsSymplecticTableau.matrixQuadratic_stageOut_of_symmetric {s : ℕ} {n : Type*} [Fintype n]
    {T : ButcherTableau s} (hT : T.IsSymplecticTableau) {C : Matrix n n ℝ} (hC : Cᵀ = C)
    (d : n → ℝ) (c : ℝ) {f : (n → ℝ) → (n → ℝ)}
    (hfQ : ∀ y : n → ℝ, dotProduct (2 • (C *ᵥ y) + d) (f y) = 0)
    {h : ℝ} {y₀ : n → ℝ} {Y : Fin s → (n → ℝ)} (hY : T.IsStageSolution f h y₀ Y) :
    let y₁ := T.stageOut f h y₀ Y
    dotProduct y₁ (C *ᵥ y₁) + dotProduct d y₁ + c =
      dotProduct y₀ (C *ᵥ y₀) + dotProduct d y₀ + c := by
  refine hT.matrixQuadratic_stageOut C d c (fun y ↦ ?_) hY
  rw [hC, Matrix.add_mulVec, ← two_smul ℕ (C *ᵥ y)]; exact hfQ y
end MatrixQuadratic
end ButcherTableau

namespace NumericalAnalysis
section FDerivAffineQuadratic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Fréchet derivative of a continuous affine-quadratic functional `x ↦ B x x + ℓ x + c`. -/
theorem hasFDerivAt_affineQuadratic (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (y : E) :
    HasFDerivAt (fun x ↦ B x x + ℓ x + c) (B y + B.flip y + ℓ) y := by
  have hB : HasFDerivAt (fun x ↦ B x x) (B y + B.flip y) y := by
    refine (B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.flip_apply]
  exact (hB.fun_add ℓ.hasFDerivAt).add_const c

/-- Symmetric continuous-bilinear specialization of `hasFDerivAt_affineQuadratic`. -/
theorem hasFDerivAt_affineQuadratic_of_symm (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (y : E) :
    HasFDerivAt (fun x ↦ B x x + ℓ x + c) ((2 : ℝ) • B y + ℓ) y := by
  have hflip : B.flip y = B y := by ext v; exact hB v y
  simpa [hflip, two_smul] using hasFDerivAt_affineQuadratic B ℓ c y

/-- Pointwise directional evaluation of `fderiv ℝ (fun x ↦ B x x + ℓ x + c) y v`. -/
theorem fderiv_affineQuadratic_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (y v : E) :
    fderiv ℝ (fun x ↦ B x x + ℓ x + c) y v = B y v + B v y + ℓ v := by
  rw [(hasFDerivAt_affineQuadratic B ℓ c y).fderiv]; simp [ContinuousLinearMap.flip_apply]

/-- Equivalence between `fderiv ℝ (fun x ↦ B x x + ℓ x + c) y (f y) = 0` and
`2 * B y (f y) + ℓ (f y) = 0` for symmetric `B`. -/
theorem fderiv_affineQuadratic_eq_zero_iff (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (f : E → E) (y : E) :
    fderiv ℝ (fun x ↦ B x x + ℓ x + c) y (f y) = 0 ↔ 2 * B y (f y) + ℓ (f y) = 0 := by
  rw [fderiv_affineQuadratic_apply, hB (f y) y, ← two_mul]
end FDerivAffineQuadratic
end NumericalAnalysis

namespace ButcherTableau
/-- **Fréchet-Derivative Criterion for Affine-Quadratic Conservation**: symplectic `T` conserves
`B x x + ℓ x + c` whenever `∀ y, fderiv ℝ (fun x ↦ B x x + ℓ x + c) y (f y) = 0`. -/
theorem IsSymplecticTableau.affineQuadratic_stageOut_of_fderiv {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    {f : E → E} (hf : ∀ y : E, fderiv ℝ (fun x ↦ B x x + ℓ x + c) y (f y) = 0)
    {h : ℝ} {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) :
    let y₁ := T.stageOut f h y₀ Y
    B y₁ y₁ + ℓ y₁ + c = B y₀ y₀ + ℓ y₀ + c := by
  let B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (B u).toLinearMap
      map_add' := fun u v ↦ by ext w; simp
      map_smul' := fun r u ↦ by ext w; simp }
  refine hT.bilin_add_linear_stageOut_of_forall B' ℓ.toLinearMap c (fun y ↦ ?_) hY
  change B y (f y) + B (f y) y + ℓ (f y) = 0
  rw [← NumericalAnalysis.fderiv_affineQuadratic_apply B ℓ c y (f y)]; exact hf y
end ButcherTableau

/-! ### 2. Implicit Midpoint Step: Characterization, Time-Symmetry, and Equivariance -/

namespace NumericalAnalysis
section ImplicitMidpointStep
section Monoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- **Implicit Midpoint Step Relation**: `x' = x + h • f ((1 / 2 : ℝ) • (x + x'))`. -/
def IsMidpointStep (f : E → E) (h : ℝ) (x x' : E) : Prop :=
  x' = x + h • f ((1 / 2 : ℝ) • (x + x'))

lemma isMidpointStep_def (f : E → E) (h : ℝ) (x x' : E) :
    IsMidpointStep f h x x' = (x' = x + h • f ((1 / 2 : ℝ) • (x + x'))) := rfl

@[simp, grind =] lemma isMidpointStep_iff {f : E → E} {h : ℝ} {x x' : E} :
    IsMidpointStep f h x x' ↔ x' = x + h • f ((1 / 2 : ℝ) • (x + x')) := Iff.rfl

/-- At zero step size `h = 0`, `IsMidpointStep f 0 x x'` holds if and only if `x' = x`. -/
theorem isMidpointStep_zero (f : E → E) (x x' : E) : IsMidpointStep f 0 x x' ↔ x' = x := by simp

private lemma half_smul_add_add_smul {x : E} {h : ℝ} (v : E) :
    (1 / 2 : ℝ) • (x + (x + h • v)) = x + (h / 2) • v := by
  rw [← add_assoc, ← two_smul ℝ x, smul_add, smul_smul, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, show (1 / 2 : ℝ) * h = h / 2 by ring]

/-- **Equivalence with the 1-Stage Implicit Midpoint Tableau**. -/
theorem isMidpointStep_iff_implicitMidpointTableau {f : E → E} {h : ℝ} {x x' : E} :
    IsMidpointStep f h x x' ↔
      ∃ Y : Fin 1 → E, implicitMidpointTableau.IsStageSolution f h x Y ∧
        x' = implicitMidpointTableau.stageOut f h x Y := by
  constructor
  · intro hstep; rw [isMidpointStep_iff] at hstep
    let Y : Fin 1 → E := fun _ ↦ (1 / 2 : ℝ) • (x + x')
    refine ⟨Y, ?_, ?_⟩
    · rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_one]
      simp only [implicitMidpointTableau_matrix_apply, smul_smul, Y]
      rw [show h * (1 / 2 : ℝ) = h / 2 by ring,
        ← half_smul_add_add_smul (f ((1 / 2 : ℝ) • (x + x'))), ← hstep]
    · rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]
      simpa [implicitMidpointTableau_weights_apply, Y] using hstep
  · rintro ⟨Y, hY_sol, rfl⟩
    have hY0 : x + (h / 2) • f (Y 0) = Y 0 := by
      have h0 := (ButcherTableau.isStageSolution_iff_forall.mp hY_sol) 0
      rw [Fin.sum_univ_one] at h0
      simpa [implicitMidpointTableau_matrix_apply, smul_smul, div_eq_mul_inv] using h0
    have hout : implicitMidpointTableau.stageOut f h x Y = x + h • f (Y 0) := by
      rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]; simp
    rw [isMidpointStep_iff, hout, half_smul_add_add_smul, hY0]

/-- **Affine Equivariance of Implicit Midpoint Steps**. -/
theorem IsMidpointStep.map_affine {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {f : E → E} {g : F → F} (A : E →ₗ[ℝ] F) (b : F)
    (hfg : ∀ z : E, g (A z + b) = A (f z)) {h : ℝ} {x x' : E}
    (hstep : IsMidpointStep f h x x') : IsMidpointStep g h (A x + b) (A x' + b) := by
  rw [isMidpointStep_iff] at hstep ⊢
  have hmid : (1 / 2 : ℝ) • (A x + b + (A x' + b)) = A ((1 / 2 : ℝ) • (x + x')) + b := by
    have hsum : A x + b + (A x' + b) = A (x + x') + (2 : ℝ) • b := by
      rw [map_add, two_smul]; abel
    rw [hsum, smul_add, map_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  rw [hmid, hfg]; conv_lhs => rw [hstep]
  rw [map_add, map_smul, add_right_comm]
end Monoid

section Group
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Difference-quotient characterization of `IsMidpointStep` for nonzero step sizes `h ≠ 0`. -/
theorem isMidpointStep_iff_div {f : E → E} {h : ℝ} (hh : h ≠ 0) {x x' : E} :
    IsMidpointStep f h x x' ↔ h⁻¹ • (x' - x) = f ((1 / 2 : ℝ) • (x + x')) := by
  rw [isMidpointStep_iff]; constructor
  · intro hx'; conv_lhs => rw [hx']
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]
  · intro hdiv
    have hmul : h • (h⁻¹ • (x' - x)) = h • f ((1 / 2 : ℝ) • (x + x')) := congrArg (h • ·) hdiv
    rw [smul_smul, mul_inv_cancel₀ hh, one_smul] at hmul; rw [← hmul]; abel

private lemma isMidpointStep_swap_mp {f : E → E} {h : ℝ} {x x' : E}
    (hstep : IsMidpointStep f h x x') : IsMidpointStep f (-h) x' x := by
  rw [isMidpointStep_iff, add_comm x' x, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  exact isMidpointStep_iff.mp hstep

/-- **Time-Symmetry of the Implicit Midpoint Step**:
`IsMidpointStep f h x x' ↔ IsMidpointStep f (-h) x' x`. -/
theorem isMidpointStep_swap_iff {f : E → E} {h : ℝ} {x x' : E} :
    IsMidpointStep f h x x' ↔ IsMidpointStep f (-h) x' x :=
  ⟨isMidpointStep_swap_mp, fun hneg ↦ by simpa using isMidpointStep_swap_mp hneg⟩

/-- **General Bilinear-Affine Conservation for Implicit Midpoint**. -/
theorem IsMidpointStep.bilin_add_linear {f : E → E} {h : ℝ} {x x' : E}
    (hstep : IsMidpointStep f h x x') (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hfQ : ∀ y : E, B y (f y) + B (f y) y + ℓ (f y) = 0) :
    B x' x' + ℓ x' + c = B x x + ℓ x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointStep_iff_implicitMidpointTableau.mp hstep
  exact implicitMidpointTableau_isSymplecticTableau.bilin_add_linear_stageOut_of_forall B ℓ c hfQ hY

/-- **Affine-Quadratic Conservation for Implicit Midpoint** (symmetric `B`). -/
theorem IsMidpointStep.affineQuadratic {f : E → E} {h : ℝ} {x x' : E}
    (hstep : IsMidpointStep f h x x') (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v : E, B u v = B v u) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hfQ : ∀ y : E, 2 * B y (f y) + ℓ (f y) = 0) :
    B x' x' + ℓ x' + c = B x x + ℓ x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointStep_iff_implicitMidpointTableau.mp hstep
  exact implicitMidpointTableau_isSymplecticTableau.affineQuadratic_stageOut_of_forall
    B hB_symm ℓ c hfQ hY

/-- **Matrix Affine-Quadratic Conservation for Implicit Midpoint** on `n → ℝ`. -/
theorem IsMidpointStep.matrixQuadratic {n : Type*} [Fintype n] {f : (n → ℝ) → (n → ℝ)}
    {h : ℝ} {x x' : n → ℝ} (hstep : IsMidpointStep f h x x') (C : Matrix n n ℝ)
    (d : n → ℝ) (c : ℝ) (hfQ : ∀ y : n → ℝ, dotProduct ((C + Cᵀ) *ᵥ y + d) (f y) = 0) :
    dotProduct x' (C *ᵥ x') + dotProduct d x' + c =
      dotProduct x (C *ᵥ x) + dotProduct d x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointStep_iff_implicitMidpointTableau.mp hstep
  exact implicitMidpointTableau_isSymplecticTableau.matrixQuadratic_stageOut C d c hfQ hY

/-- Symmetric-matrix specialization (`Cᵀ = C`) of `IsMidpointStep.matrixQuadratic`. -/
theorem IsMidpointStep.matrixQuadratic_of_symmetric {n : Type*} [Fintype n]
    {f : (n → ℝ) → (n → ℝ)} {h : ℝ} {x x' : n → ℝ} (hstep : IsMidpointStep f h x x')
    {C : Matrix n n ℝ} (hC : Cᵀ = C) (d : n → ℝ) (c : ℝ)
    (hfQ : ∀ y : n → ℝ, dotProduct (2 • (C *ᵥ y) + d) (f y) = 0) :
    dotProduct x' (C *ᵥ x') + dotProduct d x' + c =
      dotProduct x (C *ᵥ x) + dotProduct d x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointStep_iff_implicitMidpointTableau.mp hstep
  exact implicitMidpointTableau_isSymplecticTableau.matrixQuadratic_stageOut_of_symmetric
    hC d c hfQ hY
end Group

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Under a contraction bound, any `IsMidpointStep` solution coincides with `rkStep`. -/
theorem IsMidpointStep.eq_rkStep {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ) {x x' : E}
    (hstep : IsMidpointStep f h x x') : x' = implicitMidpointTableau.rkStep hf hL hθ hh x := by
  obtain ⟨Y, hY_sol, rfl⟩ := isMidpointStep_iff_implicitMidpointTableau.mp hstep
  rw [ButcherTableau.rkStep_def,
    implicitMidpointTableau.eq_stages_of_isStageSolution hf hL hθ hh hY_sol]

/-- The Banach contraction step `implicitMidpointTableau.rkStep` satisfies `IsMidpointStep`. -/
theorem rkStep_isMidpointStep {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ) (x : E) :
    IsMidpointStep f h x (implicitMidpointTableau.rkStep hf hL hθ hh x) := by
  rw [isMidpointStep_iff_implicitMidpointTableau]
  exact ⟨implicitMidpointTableau.stages hf hL hθ hh x,
    implicitMidpointTableau.isStageSolution_stages hf hL hθ hh x,
    congrFun (implicitMidpointTableau.rkStep_def hf hL hθ hh) x⟩

/-- Existence and uniqueness of `x'` solving `IsMidpointStep f h x x'` under Banach contraction. -/
theorem existsUnique_isMidpointStep {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ) (x : E) :
    ∃! x' : E, IsMidpointStep f h x x' :=
  ⟨implicitMidpointTableau.rkStep hf hL hθ hh x, rkStep_isMidpointStep hf hL hθ hh x,
    fun _ hx' ↦ hx'.eq_rkStep hf hL hθ hh⟩
end Banach
end ImplicitMidpointStep
end NumericalAnalysis

namespace ButcherTableau
section AffineEquivariance
variable {s : ℕ} {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
/-- **Affine Equivariance of Runge–Kutta Stage Solutions**. -/
theorem IsStageSolution.map_affine {T : ButcherTableau s} {f : E → E} {g : F → F}
    (A : E →ₗ[ℝ] F) (b : F) (hfg : ∀ z : E, g (A z + b) = A (f z))
    {h : ℝ} {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) :
    T.IsStageSolution g h (A y₀ + b) (fun i ↦ A (Y i) + b) := by
  rw [isStageSolution_iff_forall] at hY ⊢; intro i; simp_rw [hfg]
  have hlin : (A y₀ + b) + h • ∑ j : Fin s, T.matrix i j • A (f (Y j)) =
      A (y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j)) + b := by
    simp only [map_add, map_smul, map_sum]; abel
  rw [hlin, hY i]

/-- **Affine Equivariance of Runge–Kutta Stage Readout**. -/
theorem stageOut_map_affine (T : ButcherTableau s) {f : E → E} {g : F → F}
    (A : E →ₗ[ℝ] F) (b : F) (hfg : ∀ z : E, g (A z + b) = A (f z))
    (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.stageOut g h (A y₀ + b) (fun i ↦ A (Y i) + b) = A (T.stageOut f h y₀ Y) + b := by
  simp only [stageOut_apply, hfg, map_add, map_smul, map_sum]; abel
end AffineEquivariance

/-! ### 3. Symplectic DISRK Composition Tableaus and Midpoint Composition -/

section DISRKComposition
/-- **Diagonally Implicit Symplectic Runge–Kutta (DISRK) Composition Tableau** associated with
weights `b : Fin s → ℝ`: `a_{ij} = b_j` (`j < i`), `a_{ii} = b_i / 2`, `a_{ij} = 0` (`i < j`). -/
noncomputable def disrkComposition {s : ℕ} (b : Fin s → ℝ) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ if j < i then b j else if i = j then b j / 2 else 0
  weights := b
  nodes i := (∑ j ∈ Finset.univ.filter (· < i), b j) + b i / 2

lemma disrkComposition_def {s : ℕ} (b : Fin s → ℝ) :
    disrkComposition b =
      ⟨Matrix.of fun i j ↦ if j < i then b j else if i = j then b j / 2 else 0,
        b, fun i ↦ (∑ j ∈ Finset.univ.filter (· < i), b j) + b i / 2⟩ := rfl

@[simp, grind =] lemma disrkComposition_matrix_apply {s : ℕ} (b : Fin s → ℝ) (i j : Fin s) :
    (disrkComposition b).matrix i j =
      if j < i then b j else if i = j then b j / 2 else 0 := rfl

@[simp, grind =] lemma disrkComposition_weights_apply {s : ℕ} (b : Fin s → ℝ) (i : Fin s) :
    (disrkComposition b).weights i = b i := rfl

@[simp, grind =] lemma disrkComposition_nodes_apply {s : ℕ} (b : Fin s → ℝ) (i : Fin s) :
    (disrkComposition b).nodes i = (∑ j ∈ Finset.univ.filter (· < i), b j) + b i / 2 := rfl

/-- Every DISRK composition tableau is diagonally implicit. -/
theorem disrkComposition_isDiagonallyImplicit {s : ℕ} (b : Fin s → ℝ) :
    (disrkComposition b).IsDiagonallyImplicit := by
  rw [isDiagonallyImplicit_iff]; intro i j hij; simp [not_lt.mpr hij.le, hij.ne]

/-- Every DISRK composition tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem disrkComposition_isNodeConsistent {s : ℕ} (b : Fin s → ℝ) :
    (disrkComposition b).IsNodeConsistent := by
  rw [isNodeConsistent_iff]; intro i
  have hsplit : (∑ j : Fin s, (disrkComposition b).matrix i j) =
      (∑ j : Fin s, if j < i then b j else 0) + (∑ j : Fin s, if j = i then b j / 2 else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp
    · simp [not_lt.mpr hgt.le, hgt.ne, hgt.ne']
  rw [hsplit, ← Finset.sum_filter, Finset.sum_ite_eq']; simp

/-- Every DISRK composition tableau `disrkComposition b` is symplectic (`M_T = 0`). -/
theorem disrkComposition_isSymplecticTableau {s : ℕ} (b : Fin s → ℝ) :
    (disrkComposition b).IsSymplecticTableau := by
  rw [isSymplecticTableau_iff_forall]; intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le, hij.ne]; ring
  · simp; ring
  · simp [hji, not_lt.mpr hji.le, hji.ne]

/-- A DISRK composition tableau satisfies order-1 consistency whenever `∑ i, b i = 1`. -/
theorem disrkComposition_isOrderOne {s : ℕ} {b : Fin s → ℝ} (hb : (∑ i : Fin s, b i) = 1) :
    (disrkComposition b).IsOrderOne := by simpa [isOrderOne_iff] using hb

/-- A DISRK composition tableau satisfies order-2 consistency whenever `∑ i, b i = 1`. -/
theorem disrkComposition_isOrderTwo {s : ℕ} {b : Fin s → ℝ} (hb : (∑ i : Fin s, b i) = 1) :
    (disrkComposition b).IsOrderTwo := by
  refine ⟨disrkComposition_isOrderOne hb, ?_⟩
  have hprod : (∑ i : Fin s, b i) ^ 2 = ∑ i : Fin s, ∑ j : Fin s, b i * b j := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have h1 : (∑ i : Fin s, ∑ j : Fin s, if j < i then b i * b j else 0) =
      ∑ i : Fin s, b i * (∑ j ∈ Finset.univ.filter (· < i), b j) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.sum_filter]
  have h3 : (∑ i : Fin s, ∑ j : Fin s, if i < j then b i * b j else 0) =
      ∑ i : Fin s, b i * (∑ j ∈ Finset.univ.filter (· < i), b j) := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hpart : ∀ i j : Fin s, b i * b j = (if j < i then b i * b j else 0) +
      (if i = j then b i * b j else 0) + (if i < j then b i * b j else 0) := fun i j ↦ by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have hsq : (∑ i : Fin s, b i) ^ 2 =
      2 * (∑ i : Fin s, b i * (∑ j ∈ Finset.univ.filter (· < i), b j)) +
        ∑ i : Fin s, b i ^ 2 := by
    rw [hprod, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpart i j]
    simp only [Finset.sum_add_distrib, h1, h3]
    have h2 : (∑ i : Fin s, ∑ j : Fin s, if i = j then b i * b j else 0) =
        ∑ i : Fin s, b i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    rw [h2]; ring
  rw [hb, one_pow] at hsq
  have hsum : (∑ i : Fin s, (disrkComposition b).weights i * (disrkComposition b).nodes i) =
      (∑ i : Fin s, b i * (∑ j ∈ Finset.univ.filter (· < i), b j)) +
        (∑ i : Fin s, b i ^ 2) / 2 := by
    have hsum1 : (∑ i : Fin s, (disrkComposition b).weights i * (disrkComposition b).nodes i) =
        ∑ i : Fin s, (b i * (∑ j ∈ Finset.univ.filter (· < i), b j) + b i ^ 2 / 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [disrkComposition_weights_apply, disrkComposition_nodes_apply]; ring
    rw [hsum1, Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum]; linarith
end DISRKComposition
end ButcherTableau

namespace NumericalAnalysis
section MidpointComposition
section Monoid
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- **Sequential Implicit Midpoint Composition Relation**: existence of `Z : Fin (s + 1) → E`
from `x` to `x'` advancing by `IsMidpointStep f (b i * h) (Z i.castSucc) (Z i.succ)`. -/
def IsMidpointComposition (f : E → E) (b : Fin s → ℝ) (h : ℝ) (x x' : E) : Prop :=
  ∃ Z : Fin (s + 1) → E, Z 0 = x ∧ Z (Fin.last s) = x' ∧
    ∀ i : Fin s, IsMidpointStep f (b i * h) (Z i.castSucc) (Z i.succ)

lemma isMidpointComposition_def (f : E → E) (b : Fin s → ℝ) (h : ℝ) (x x' : E) :
    IsMidpointComposition f b h x x' =
      (∃ Z : Fin (s + 1) → E, Z 0 = x ∧ Z (Fin.last s) = x' ∧
        ∀ i : Fin s, IsMidpointStep f (b i * h) (Z i.castSucc) (Z i.succ)) := rfl

@[simp, grind =] lemma isMidpointComposition_iff {f : E → E} {b : Fin s → ℝ} {h : ℝ} {x x' : E} :
    IsMidpointComposition f b h x x' ↔
      ∃ Z : Fin (s + 1) → E, Z 0 = x ∧ Z (Fin.last s) = x' ∧
        ∀ i : Fin s, IsMidpointStep f (b i * h) (Z i.castSucc) (Z i.succ) := Iff.rfl

/-- A 0-stage midpoint composition reduces to equality `x' = x`. -/
theorem isMidpointComposition_zero (f : E → E) (b : Fin 0 → ℝ) (h : ℝ) (x x' : E) :
    IsMidpointComposition f b h x x' ↔ x' = x := by
  rw [isMidpointComposition_iff]
  refine ⟨fun ⟨Z, h0, hlast, _⟩ ↦ ?_, fun hx ↦ ⟨fun _ ↦ x, rfl, hx.symm, fun i ↦ Fin.elim0 i⟩⟩
  have h0' : (0 : Fin 1) = Fin.last 0 := rfl; rw [← h0', h0] at hlast; exact hlast.symm

/-- A 1-stage midpoint composition reduces to a single implicit midpoint step of size `b 0 * h`. -/
theorem isMidpointComposition_one (f : E → E) (b : Fin 1 → ℝ) (h : ℝ) (x x' : E) :
    IsMidpointComposition f b h x x' ↔ IsMidpointStep f (b 0 * h) x x' := by
  rw [isMidpointComposition_iff]; constructor
  · rintro ⟨Z, h0, hlast, hstep⟩; have hz0 := hstep 0
    have h00 : (0 : Fin 1).castSucc = 0 := rfl; have h01 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h00, h01, h0, hlast] at hz0; exact hz0
  · intro hstep; refine ⟨fun k ↦ if k = 0 then x else x', rfl, rfl, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]; exact hstep

/-- At step size `h = 0`, any midpoint composition reduces to `x' = x`. -/
theorem isMidpointComposition_step_zero (f : E → E) (b : Fin s → ℝ) (x x' : E) :
    IsMidpointComposition f b 0 x x' ↔ x' = x := by
  rw [isMidpointComposition_iff]; constructor
  · rintro ⟨Z, h0, hlast, hstep⟩
    have hconst : ∀ k : ℕ, ∀ hk : k ≤ s, Z ⟨k, Nat.lt_succ_of_le hk⟩ = x := by
      intro k; induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk; have hstepk := hstep ⟨k, hk⟩
        rw [mul_zero, isMidpointStep_zero] at hstepk; exact hstepk.trans (ih (Nat.le_of_lt hk))
    have hlast_eq : Fin.last s = ⟨s, Nat.lt_succ_self s⟩ := rfl
    rw [hlast_eq, hconst s le_rfl] at hlast; exact hlast.symm
  · intro hx; refine ⟨fun _ ↦ x, rfl, hx.symm, fun i ↦ ?_⟩; rw [mul_zero, isMidpointStep_zero]

private lemma disrkComposition_matrix_smul_sum (b : Fin s → ℝ) (v : Fin s → E) (i : Fin s) :
    (∑ j : Fin s, (ButcherTableau.disrkComposition b).matrix i j • v j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1), b j • v j) + (b i / 2) • v i := by
  have hterm : ∀ j : Fin s, (ButcherTableau.disrkComposition b).matrix i j • v j =
      (if j.1 < i.1 then b j • v j else 0) + (if j = i then (b j / 2) • v j else 0) := fun j ↦ by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, hlt.ne, Fin.lt_def.mp hlt]
    · simp
    · simp [not_lt.mpr hgt.le, hgt.ne, hgt.ne', not_lt.mpr (Fin.lt_def.mp hgt).le]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_ite_eq']; simp

/-- **Equivalence of Sequential Midpoint Composition and `disrkComposition b`**. -/
theorem isMidpointComposition_iff_disrkComposition {f : E → E} {b : Fin s → ℝ} {h : ℝ} {x x' : E} :
    IsMidpointComposition f b h x x' ↔
      ∃ Y : Fin s → E, (ButcherTableau.disrkComposition b).IsStageSolution f h x Y ∧
        x' = (ButcherTableau.disrkComposition b).stageOut f h x Y := by
  constructor
  · rintro ⟨Z, hZ0, hZlast, hstep⟩
    let Y : Fin s → E := fun i ↦ (1 / 2 : ℝ) • (Z i.castSucc + Z i.succ)
    have hZ_eq : ∀ k : ℕ, ∀ hk : k ≤ s, Z ⟨k, Nat.lt_succ_of_le hk⟩ =
        x + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < k), b j • f (Y j) := by
      intro k; induction k with
      | zero => intro _; simp [hZ0]
      | succ k ih =>
        intro hk; let i : Fin s := ⟨k, hk⟩
        have hstep_i : Z i.succ = Z i.castSucc + (b i * h) • f (Y i) :=
          isMidpointStep_iff.mp (hstep i)
        have hfilter : Finset.univ.filter (fun j : Fin s ↦ j.1 < k + 1) =
            insert i (Finset.univ.filter (fun j : Fin s ↦ j.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i]; omega
        rw [show Z ⟨k + 1, Nat.lt_succ_of_le hk⟩ = Z i.succ from rfl, hstep_i,
          show Z i.castSucc = Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ from rfl,
          ih (Nat.le_of_lt hk), hfilter, Finset.sum_insert (by simp [i]), smul_add, ← add_assoc,
          mul_comm (b i) h, ← smul_smul, add_right_comm]
    refine ⟨Y, ?_, ?_⟩
    · rw [ButcherTableau.isStageSolution_iff_forall]; intro i
      have hstep_i : Z i.succ = Z i.castSucc + (b i * h) • f (Y i) :=
        isMidpointStep_iff.mp (hstep i)
      have hmid_eq : Z i.castSucc + h • ((b i / 2) • f (Y i)) = Y i := by
        calc Z i.castSucc + h • ((b i / 2) • f (Y i))
            = (1 / 2 : ℝ) • ((2 : ℝ) • Z i.castSucc + (b i * h) • f (Y i)) := by
              rw [smul_add, smul_smul, smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
                one_smul, show h * (b i / 2) = (1 / 2) * (b i * h) by ring]
          _ = Y i := by rw [two_smul ℝ, add_assoc, ← hstep_i]
      have hZ_cast : Z i.castSucc =
          x + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1), b j • f (Y j) :=
        hZ_eq i.1 i.isLt.le
      rw [disrkComposition_matrix_smul_sum, smul_add, ← add_assoc, ← hZ_cast, hmid_eq]
    · have hl := hZ_eq s le_rfl
      rw [show Finset.univ.filter (fun j : Fin s ↦ j.1 < s) = Finset.univ by ext j; simp] at hl
      rw [← hZlast, show Z (Fin.last s) = Z ⟨s, Nat.lt_succ_self s⟩ from rfl, hl,
        ButcherTableau.stageOut_apply]; simp
  · rintro ⟨Y, hY_sol, rfl⟩
    let Z : Fin (s + 1) → E := fun k ↦
      x + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < k.1), b j • f (Y j)
    refine ⟨Z, by simp [Z], ?_, fun i ↦ ?_⟩
    · have hfin : Finset.univ.filter (fun j : Fin s ↦ j.1 < (Fin.last s).1) = Finset.univ := by
        ext j; simp
      dsimp only [Z]; rw [hfin]; simp [ButcherTableau.stageOut_apply]
    · rw [isMidpointStep_iff]
      have hfilter : Finset.univ.filter (fun j : Fin s ↦ j.1 < i.succ.1) =
          insert i (Finset.univ.filter (fun j : Fin s ↦ j.1 < i.castSucc.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
      have hZ_step : Z i.succ = Z i.castSucc + (b i * h) • f (Y i) := by
        dsimp only [Z]; rw [hfilter, Finset.sum_insert (by simp [Fin.val_castSucc]), smul_add,
          ← add_assoc, mul_comm (b i) h, ← smul_smul, add_right_comm]
      have hmid_eq : (1 / 2 : ℝ) • (Z i.castSucc + Z i.succ) = Y i := by
        have hstage := (ButcherTableau.isStageSolution_iff_forall.mp hY_sol) i
        rw [disrkComposition_matrix_smul_sum, smul_add, ← add_assoc] at hstage
        rw [hZ_step, ← add_assoc, ← two_smul ℝ (Z i.castSucc), smul_add, smul_smul, smul_smul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
          show (1 / 2 : ℝ) * (b i * h) = h * (b i / 2) by ring, ← smul_smul]; exact hstage
      rw [hmid_eq]; exact hZ_step

/-- **Affine Equivariance of Implicit Midpoint Composition**. -/
theorem IsMidpointComposition.map_affine {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {f : E → E} {g : F → F} (A : E →ₗ[ℝ] F) (bF : F)
    (hfg : ∀ z : E, g (A z + bF) = A (f z)) {b : Fin s → ℝ} {h : ℝ} {x x' : E}
    (hcomp : IsMidpointComposition f b h x x') :
    IsMidpointComposition g b h (A x + bF) (A x' + bF) := by
  obtain ⟨Z, h0, hlast, hstep⟩ := isMidpointComposition_iff.mp hcomp
  exact ⟨fun k ↦ A (Z k) + bF, by dsimp only; rw [h0], by dsimp only; rw [hlast],
    fun i ↦ (hstep i).map_affine A bF hfg⟩
end Monoid

section Group
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **General Bilinear-Affine Conservation for Sequential Midpoint Composition**. -/
theorem IsMidpointComposition.bilin_add_linear {f : E → E} {b : Fin s → ℝ} {h : ℝ} {x x' : E}
    (hcomp : IsMidpointComposition f b h x x') (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (hfQ : ∀ y : E, B y (f y) + B (f y) y + ℓ (f y) = 0) :
    B x' x' + ℓ x' + c = B x x + ℓ x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointComposition_iff_disrkComposition.mp hcomp
  exact (ButcherTableau.disrkComposition_isSymplecticTableau
    b).bilin_add_linear_stageOut_of_forall B ℓ c hfQ hY

/-- **Affine-Quadratic Conservation for Sequential Midpoint Composition**. -/
theorem IsMidpointComposition.affineQuadratic {f : E → E} {b : Fin s → ℝ} {h : ℝ} {x x' : E}
    (hcomp : IsMidpointComposition f b h x x') (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v : E, B u v = B v u) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hfQ : ∀ y : E, 2 * B y (f y) + ℓ (f y) = 0) : B x' x' + ℓ x' + c = B x x + ℓ x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointComposition_iff_disrkComposition.mp hcomp
  exact (ButcherTableau.disrkComposition_isSymplecticTableau
    b).affineQuadratic_stageOut_of_forall B hB_symm ℓ c hfQ hY

/-- **Matrix Affine-Quadratic Conservation for Sequential Midpoint Composition** on `n → ℝ`. -/
theorem IsMidpointComposition.matrixQuadratic {n : Type*} [Fintype n]
    {f : (n → ℝ) → (n → ℝ)} {b : Fin s → ℝ} {h : ℝ} {x x' : n → ℝ}
    (hcomp : IsMidpointComposition f b h x x') (C : Matrix n n ℝ) (d : n → ℝ) (c : ℝ)
    (hfQ : ∀ y : n → ℝ, dotProduct ((C + Cᵀ) *ᵥ y + d) (f y) = 0) :
    dotProduct x' (C *ᵥ x') + dotProduct d x' + c = dotProduct x (C *ᵥ x) + dotProduct d x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointComposition_iff_disrkComposition.mp hcomp
  exact (ButcherTableau.disrkComposition_isSymplecticTableau b).matrixQuadratic_stageOut
    C d c hfQ hY

/-- Symmetric-matrix specialization (`Cᵀ = C`) of `IsMidpointComposition.matrixQuadratic`. -/
theorem IsMidpointComposition.matrixQuadratic_of_symmetric {n : Type*} [Fintype n]
    {f : (n → ℝ) → (n → ℝ)} {b : Fin s → ℝ} {h : ℝ} {x x' : n → ℝ}
    (hcomp : IsMidpointComposition f b h x x') {C : Matrix n n ℝ} (hC : Cᵀ = C)
    (d : n → ℝ) (c : ℝ) (hfQ : ∀ y : n → ℝ, dotProduct (2 • (C *ᵥ y) + d) (f y) = 0) :
    dotProduct x' (C *ᵥ x') + dotProduct d x' + c = dotProduct x (C *ᵥ x) + dotProduct d x + c := by
  obtain ⟨Y, hY, rfl⟩ := isMidpointComposition_iff_disrkComposition.mp hcomp
  exact (ButcherTableau.disrkComposition_isSymplecticTableau
    b).matrixQuadratic_stageOut_of_symmetric hC d c hfQ hY

private lemma isMidpointComposition_swap_mp {f : E → E} {b : Fin s → ℝ}
    (hb : ∀ i : Fin s, b i.rev = b i) {h : ℝ} {x x' : E}
    (hcomp : IsMidpointComposition f b h x x') : IsMidpointComposition f b (-h) x' x := by
  obtain ⟨Z, h0, hlast, hstep⟩ := isMidpointComposition_iff.mp hcomp
  refine ⟨fun k ↦ Z k.rev, by simpa using hlast, by simpa using h0, fun i ↦ ?_⟩
  have hcast : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.rev]; omega
  have hsucc : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.rev]
  dsimp only; rw [hcast, hsucc, mul_neg, ← hb i, ← isMidpointStep_swap_iff]; exact hstep i.rev

/-- **Time-Symmetry of Palindromic Midpoint Compositions**: if `∀ i : Fin s, b i.rev = b i`,
then `IsMidpointComposition f b h x x' ↔ IsMidpointComposition f b (-h) x' x`. -/
theorem isMidpointComposition_swap_iff {f : E → E} {b : Fin s → ℝ}
    (hb : ∀ i : Fin s, b i.rev = b i) {h : ℝ} {x x' : E} :
    IsMidpointComposition f b h x x' ↔ IsMidpointComposition f b (-h) x' x :=
  ⟨isMidpointComposition_swap_mp hb, fun hneg ↦ by
    simpa [neg_neg] using isMidpointComposition_swap_mp hb hneg⟩
end Group
end MidpointComposition

/-! ### 4. Yoshida Fourth-Order Weights and Non-Vacuity / Sharpness Witnesses -/

section YoshidaWeights
/-- **Yoshida's Fourth-Order Composition Weights** `(b₀, b₁, b₂) : Fin 3 → ℝ` with
`b₀ = (2^(1/3) + 2^(-1/3) + 2) / 3`, `b₁ = 1 - 2 * b₀`, and `b₂ = b₀`. -/
noncomputable def yoshidaFourthWeights : Fin 3 → ℝ :=
  let b₀ := ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(1 : ℝ) / 3) + 2) / 3
  fun i ↦ match i.1 with | 0 => b₀ | 1 => 1 - 2 * b₀ | _ => b₀

lemma yoshidaFourthWeights_def : yoshidaFourthWeights =
    let b₀ := ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(1 : ℝ) / 3) + 2) / 3
    fun i : Fin 3 ↦ match i.1 with | 0 => b₀ | 1 => 1 - 2 * b₀ | _ => b₀ := rfl

lemma yoshidaFourthWeights_apply (i : Fin 3) : yoshidaFourthWeights i =
    let b₀ := ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(1 : ℝ) / 3) + 2) / 3
    match i.1 with | 0 => b₀ | 1 => 1 - 2 * b₀ | _ => b₀ := rfl

@[simp, grind =] lemma yoshidaFourthWeights_zero : yoshidaFourthWeights 0 =
    ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(1 : ℝ) / 3) + 2) / 3 := rfl

@[simp, grind =] lemma yoshidaFourthWeights_one : yoshidaFourthWeights 1 =
    1 - 2 * (((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(1 : ℝ) / 3) + 2) / 3) := rfl

@[simp, grind =] lemma yoshidaFourthWeights_two : yoshidaFourthWeights 2 =
    ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(1 : ℝ) / 3) + 2) / 3 := rfl

/-- Symmetry of Yoshida's weights: `yoshidaFourthWeights 2 = yoshidaFourthWeights 0`. -/
theorem yoshidaFourthWeights_two_eq_zero : yoshidaFourthWeights 2 = yoshidaFourthWeights 0 := rfl

/-- Palindromic symmetry `yoshidaFourthWeights i.rev = yoshidaFourthWeights i`. -/
theorem yoshidaFourthWeights_rev (i : Fin 3) :
    yoshidaFourthWeights i.rev = yoshidaFourthWeights i := by fin_cases i <;> rfl

/-- First-order consistency of Yoshida's weights: `∑ i, yoshidaFourthWeights i = 1`. -/
theorem sum_yoshidaFourthWeights : (∑ i : Fin 3, yoshidaFourthWeights i) = 1 := by
  rw [Fin.sum_univ_three]; simp; ring

/-- Cubic order condition: `∑ i, (yoshidaFourthWeights i) ^ 3 = 0`. -/
theorem sum_yoshidaFourthWeights_cube : (∑ i : Fin 3, yoshidaFourthWeights i ^ 3) = 0 := by
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hr3 : r ^ 3 = 2 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hrinv : (2 : ℝ) ^ (-(1 : ℝ) / 3) = r⁻¹ := by
    dsimp only [r]; rw [neg_div, Real.rpow_neg (by norm_num)]
  let b₀ : ℝ := yoshidaFourthWeights 0
  have hmul : (2 - r) * b₀ = 1 := by
    have hb0 : b₀ = (r + r⁻¹ + 2) / 3 := by dsimp only [b₀]; rw [yoshidaFourthWeights_zero, hrinv]
    have h2 : r⁻¹ * 2 = r ^ 2 := by rw [← hr3]; field_simp [hr_ne]
    rw [hb0]; linear_combination (1 / 3 : ℝ) * h2 - (1 / 3 : ℝ) * (mul_inv_cancel₀ hr_ne)
  have h2r_ne : 2 - r ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hscaled : (2 - r) ^ 3 * (∑ i : Fin 3, yoshidaFourthWeights i ^ 3) = 0 := by
    rw [Fin.sum_univ_three]
    have h1_scaled : (2 - r) * (1 - 2 * b₀) = -r := by linear_combination -2 * hmul
    change (2 - r) ^ 3 * (b₀ ^ 3 + (1 - 2 * b₀) ^ 3 + b₀ ^ 3) = 0
    calc (2 - r) ^ 3 * (b₀ ^ 3 + (1 - 2 * b₀) ^ 3 + b₀ ^ 3)
        = 2 * ((2 - r) * b₀) ^ 3 + ((2 - r) * (1 - 2 * b₀)) ^ 3 := by ring
      _ = 2 * 1 ^ 3 + (-r) ^ 3 := by rw [hmul, h1_scaled]
      _ = 0 := by rw [← hr3]; ring
  exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 3 h2r_ne)

/-- The 3-stage DISRK composition tableau with Yoshida's fourth-order weights is symplectic. -/
theorem disrkComposition_yoshidaFourthWeights_isSymplecticTableau :
    (ButcherTableau.disrkComposition yoshidaFourthWeights).IsSymplecticTableau :=
  ButcherTableau.disrkComposition_isSymplecticTableau yoshidaFourthWeights

/-- Time-symmetry of Yoshida's fourth-order sequential implicit midpoint composition. -/
theorem isMidpointComposition_yoshidaFourthWeights_swap_iff {E : Type*} [AddCommGroup E]
    [Module ℝ E] {f : E → E} {h : ℝ} {x x' : E} :
    IsMidpointComposition f yoshidaFourthWeights h x x' ↔
      IsMidpointComposition f yoshidaFourthWeights (-h) x' x :=
  isMidpointComposition_swap_iff yoshidaFourthWeights_rev
end YoshidaWeights

section Witnesses
private lemma isMidpointComposition_yoshida_of_step {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (step : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hstep : ∀ τ x, IsMidpointStep f τ x (step τ x))
    (h : ℝ) (x : Fin d → ℝ) :
    ∃ x' : Fin d → ℝ, IsMidpointComposition f yoshidaFourthWeights h x x' := by
  let z1 := step (yoshidaFourthWeights 0 * h) x; let z2 := step (yoshidaFourthWeights 1 * h) z1
  let z3 := step (yoshidaFourthWeights 2 * h) z2
  refine ⟨z3, ![x, z1, z2, z3], rfl, rfl, fun i ↦ ?_⟩
  fin_cases i <;> [exact hstep _ x; exact hstep _ z1; exact hstep _ z2]

/-- Planar harmonic oscillator vector field `f(x₀, x₁) = (-x₁, x₀)` on `Fin 2 → ℝ`. -/
def harmonicOscillator2D (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

private lemma harmonicOscillator2D_tangency (y : Fin 2 → ℝ) :
    dotProduct (((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ y + 0) (harmonicOscillator2D y) = 0 := by
  simp only [Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply, add_zero, harmonicOscillator2D,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private noncomputable def harmonicOscillator2DMidpointExact (τ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let d := 1 + τ ^ 2 / 4
  ![((1 - τ ^ 2 / 4) * x 0 - τ * x 1) / d, (τ * x 0 + (1 - τ ^ 2 / 4) * x 1) / d]

private lemma isMidpointStep_harmonicOscillator2DMidpointExact (τ : ℝ) (x : Fin 2 → ℝ) :
    IsMidpointStep harmonicOscillator2D τ x (harmonicOscillator2DMidpointExact τ x) := by
  have hd_ne : 1 + τ ^ 2 / 4 ≠ 0 := ne_of_gt (by positivity)
  rw [isMidpointStep_iff]; refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
  · simp only [harmonicOscillator2DMidpointExact, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      harmonicOscillator2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd_ne]; ring

/-- **Positive Witness (2D Harmonic Oscillator, Midpoint)**: conserves `x₀^2 + x₁^2`. -/
theorem harmonicOscillator2D_midpoint_energy {h : ℝ} {x x' : Fin 2 → ℝ}
    (hstep : IsMidpointStep harmonicOscillator2D h x x') :
    x' 0 ^ 2 + x' 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simpa [dotProduct, Fin.sum_univ_two, Matrix.one_mulVec, sq] using
    hstep.matrixQuadratic (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 harmonicOscillator2D_tangency

/-- Non-vacuity witness: `harmonicOscillator2D` admits an explicit midpoint step for all `τ, x`. -/
theorem harmonicOscillator2D_midpoint_exists (τ : ℝ) (x : Fin 2 → ℝ) :
    ∃ x' : Fin 2 → ℝ, IsMidpointStep harmonicOscillator2D τ x x' :=
  ⟨harmonicOscillator2DMidpointExact τ x, isMidpointStep_harmonicOscillator2DMidpointExact τ x⟩

/-- **Positive Witness (2D Harmonic Oscillator, Yoshida-4)**: conserves `x₀^2 + x₁^2`. -/
theorem harmonicOscillator2D_yoshida_energy {h : ℝ} {x x' : Fin 2 → ℝ}
    (hcomp : IsMidpointComposition harmonicOscillator2D yoshidaFourthWeights h x x') :
    x' 0 ^ 2 + x' 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simpa [dotProduct, Fin.sum_univ_two, Matrix.one_mulVec, sq] using
    hcomp.matrixQuadratic (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 harmonicOscillator2D_tangency

/-- Non-vacuity witness: `harmonicOscillator2D` admits a Yoshida-4 midpoint composition step. -/
theorem harmonicOscillator2D_yoshida_exists (h : ℝ) (x : Fin 2 → ℝ) :
    ∃ x' : Fin 2 → ℝ, IsMidpointComposition harmonicOscillator2D yoshidaFourthWeights h x x' :=
  isMidpointComposition_yoshida_of_step harmonicOscillator2DMidpointExact
    isMidpointStep_harmonicOscillator2DMidpointExact h x

/-- Negative non-tautology witness for `IsMidpointStep` on `Fin 2 → ℝ`. -/
theorem not_isMidpointStep_harmonicOscillator2D_forwardEuler :
    ¬ IsMidpointStep harmonicOscillator2D 1 ![1, 0] ![1, 1] := fun hstep ↦ by
  have he := harmonicOscillator2D_midpoint_energy hstep; norm_num at he

/-- Negative non-tautology witness for `IsMidpointComposition` on `Fin 2 → ℝ`. -/
theorem not_isMidpointComposition_yoshida_forwardEuler :
    ¬ IsMidpointComposition harmonicOscillator2D yoshidaFourthWeights 1 ![1, 0] ![1, 1] :=
  fun hcomp ↦ by have he := harmonicOscillator2D_yoshida_energy hcomp; norm_num at he

/-- Nonlinear 3D vector field `f(x₀, x₁, x₂) = (-x₁, x₀, x₀^2 - x₁^2)` on `Fin 3 → ℝ` with
inhomogeneous bilinear-linear invariant `x₀ * x₁ - x₂`. -/
def bilinearConstraint3D (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 1, x 0, x 0 ^ 2 - x 1 ^ 2]

private noncomputable def bilinearConstraintMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0

private def bilinearConstraintLinear : Fin 3 → ℝ := ![0, 0, -1]

private lemma bilinearConstraint3D_tangency (y : Fin 3 → ℝ) :
    dotProduct ((bilinearConstraintMatrix + bilinearConstraintMatrixᵀ) *ᵥ y +
      bilinearConstraintLinear) (bilinearConstraint3D y) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Matrix.mulVec, Matrix.add_apply,
    Matrix.transpose_apply, bilinearConstraintMatrix, Matrix.of_apply, bilinearConstraintLinear,
    bilinearConstraint3D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num; ring

private lemma bilinearConstraint3D_quad_eval (x : Fin 3 → ℝ) :
    dotProduct x (bilinearConstraintMatrix *ᵥ x) + dotProduct bilinearConstraintLinear x + 0 =
      x 0 * x 1 - x 2 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec, bilinearConstraintMatrix,
    Matrix.of_apply, bilinearConstraintLinear]; norm_num; ring

private noncomputable def bilinearConstraint3DMidpointExact (τ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let xy' := harmonicOscillator2DMidpointExact τ ![x 0, x 1]
  ![xy' 0, xy' 1, x 2 + τ * (((1 / 2 : ℝ) * (x 0 + xy' 0)) ^ 2 -
    ((1 / 2 : ℝ) * (x 1 + xy' 1)) ^ 2)]

private lemma isMidpointStep_bilinearConstraint3DMidpointExact (τ : ℝ) (x : Fin 3 → ℝ) :
    IsMidpointStep bilinearConstraint3D τ x (bilinearConstraint3DMidpointExact τ x) := by
  have h2 := isMidpointStep_iff.mp (isMidpointStep_harmonicOscillator2DMidpointExact τ ![x 0, x 1])
  have h20 := congrFun h2 0; have h21 := congrFun h2 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, harmonicOscillator2D, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h20 h21
  rw [isMidpointStep_iff]
  exact funext (Fin.forall_fin_succ.mpr ⟨h20, Fin.forall_fin_two.mpr ⟨h21, rfl⟩⟩)

/-- **Positive Witness (3D Inhomogeneous Invariant, Midpoint)**: conserves `x₀ * x₁ - x₂`. -/
theorem bilinearConstraint3D_midpoint_invariant {h : ℝ} {x x' : Fin 3 → ℝ}
    (hstep : IsMidpointStep bilinearConstraint3D h x x') :
    x' 0 * x' 1 - x' 2 = x 0 * x 1 - x 2 := by
  have hm := hstep.matrixQuadratic bilinearConstraintMatrix bilinearConstraintLinear 0
    bilinearConstraint3D_tangency
  rwa [bilinearConstraint3D_quad_eval, bilinearConstraint3D_quad_eval] at hm

/-- Non-vacuity witness: `bilinearConstraint3D` admits an explicit midpoint step for all `τ, x`. -/
theorem bilinearConstraint3D_midpoint_exists (τ : ℝ) (x : Fin 3 → ℝ) :
    ∃ x' : Fin 3 → ℝ, IsMidpointStep bilinearConstraint3D τ x x' :=
  ⟨bilinearConstraint3DMidpointExact τ x, isMidpointStep_bilinearConstraint3DMidpointExact τ x⟩

/-- **Positive Witness (3D Inhomogeneous Invariant, Yoshida-4)**: conserves `x₀ * x₁ - x₂`. -/
theorem bilinearConstraint3D_yoshida_invariant {h : ℝ} {x x' : Fin 3 → ℝ}
    (hcomp : IsMidpointComposition bilinearConstraint3D yoshidaFourthWeights h x x') :
    x' 0 * x' 1 - x' 2 = x 0 * x 1 - x 2 := by
  have hm := hcomp.matrixQuadratic bilinearConstraintMatrix bilinearConstraintLinear 0
    bilinearConstraint3D_tangency
  rwa [bilinearConstraint3D_quad_eval, bilinearConstraint3D_quad_eval] at hm

/-- Non-vacuity witness: `bilinearConstraint3D` admits a Yoshida-4 midpoint composition step. -/
theorem bilinearConstraint3D_yoshida_exists (h : ℝ) (x : Fin 3 → ℝ) :
    ∃ x' : Fin 3 → ℝ, IsMidpointComposition bilinearConstraint3D yoshidaFourthWeights h x x' :=
  isMidpointComposition_yoshida_of_step bilinearConstraint3DMidpointExact
    isMidpointStep_bilinearConstraint3DMidpointExact h x

/-- **Negative Sharpness Witness (`forwardEulerTableau`)**: on `harmonicOscillator2D` at `h = 1`
from `y₀ = ![1, 0]`, Forward Euler admits a stage solution failing to conserve `x₀^2 + x₁^2`. -/
theorem forwardEuler_harmonicOscillator2D_energy_ne :
    let y₀ : Fin 2 → ℝ := ![1, 0]
    (∃ Y : Fin 1 → Fin 2 → ℝ, forwardEulerTableau.IsStageSolution harmonicOscillator2D 1 y₀ Y) ∧
      ∀ Y : Fin 1 → Fin 2 → ℝ,
        forwardEulerTableau.IsStageSolution harmonicOscillator2D 1 y₀ Y →
          let y₁ := forwardEulerTableau.stageOut harmonicOscillator2D 1 y₀ Y
          y₁ 0 ^ 2 + y₁ 1 ^ 2 ≠ y₀ 0 ^ 2 + y₀ 1 ^ 2 := by
  intro y₀; refine ⟨⟨fun _ ↦ y₀, by rw [ButcherTableau.isStageSolution_iff_forall]; simp⟩, ?_⟩
  intro Y hY
  have hY0 : Y 0 = y₀ := by
    simpa [Fin.sum_univ_one] using ((ButcherTableau.isStageSolution_iff_forall.mp hY) 0).symm
  dsimp only; rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]
  simp only [forwardEulerTableau_weights_apply, one_smul, hY0, Pi.add_apply, harmonicOscillator2D,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num [y₀]

/-- **Negative Sharpness Witness (`backwardEulerTableau`)**: on `harmonicOscillator2D` at `h = 1`
from `y₀ = ![1, 0]`, Backward Euler admits a stage solution failing to conserve `x₀^2 + x₁^2`. -/
theorem backwardEuler_harmonicOscillator2D_energy_ne :
    let y₀ : Fin 2 → ℝ := ![1, 0]
    (∃ Y : Fin 1 → Fin 2 → ℝ, backwardEulerTableau.IsStageSolution harmonicOscillator2D 1 y₀ Y) ∧
      ∀ Y : Fin 1 → Fin 2 → ℝ,
        backwardEulerTableau.IsStageSolution harmonicOscillator2D 1 y₀ Y →
          let y₁ := backwardEulerTableau.stageOut harmonicOscillator2D 1 y₀ Y
          y₁ 0 ^ 2 + y₁ 1 ^ 2 ≠ y₀ 0 ^ 2 + y₀ 1 ^ 2 := by
  intro y₀; let Ywit : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  have hYwit : backwardEulerTableau.IsStageSolution harmonicOscillator2D 1 y₀ Ywit := by
    rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_one]; ext r
    fin_cases r <;> simp [Ywit, y₀, harmonicOscillator2D]; norm_num
  refine ⟨⟨Ywit, hYwit⟩, fun Y hY ↦ ?_⟩
  have h0 := (ButcherTableau.isStageSolution_iff_forall.mp hY) 0
  rw [Fin.sum_univ_one] at h0; simp only [backwardEulerTableau_matrix_apply, one_smul] at h0
  have h00 := congrFun h0 0; have h01 := congrFun h0 1
  simp only [Pi.add_apply, harmonicOscillator2D, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, y₀] at h00 h01
  have hY00 : Y 0 0 = 1 / 2 := by linarith
  have hY01 : Y 0 1 = 1 / 2 := by linarith
  dsimp only; rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]
  simp only [backwardEulerTableau_weights_apply, one_smul, Pi.add_apply, harmonicOscillator2D,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hY00, hY01, y₀]; norm_num

/-- Combined non-vacuity and sharpness witness summary for affine-quadratic conservation across
symplectic midpoint/Yoshida-4 composition versus non-symplectic Forward/Backward Euler. -/
theorem exists_quadraticInvariant_witnesses :
    (∃ x' : Fin 2 → ℝ, IsMidpointStep harmonicOscillator2D 1 ![1, 0] x' ∧
      x' 0 ^ 2 + x' 1 ^ 2 = (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2) ∧
    (∃ x' : Fin 2 → ℝ, IsMidpointComposition harmonicOscillator2D yoshidaFourthWeights 1 ![1, 0] x'
      ∧ x' 0 ^ 2 + x' 1 ^ 2 = (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2) ∧
    (∃ x' : Fin 3 → ℝ,
      IsMidpointComposition bilinearConstraint3D yoshidaFourthWeights 1 ![1, 1, 1] x' ∧
      x' 0 * x' 1 - x' 2 = (![1, 1, 1] : Fin 3 → ℝ) 0 * (![1, 1, 1] : Fin 3 → ℝ) 1 -
        (![1, 1, 1] : Fin 3 → ℝ) 2) ∧
    (∃ T : ButcherTableau 1, ∃ Y : Fin 1 → Fin 2 → ℝ,
      T.IsStageSolution harmonicOscillator2D 1 ![1, 0] Y ∧
      let y₁ := T.stageOut harmonicOscillator2D 1 ![1, 0] Y
      y₁ 0 ^ 2 + y₁ 1 ^ 2 ≠ (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2) := by
  obtain ⟨x0, hx0⟩ := harmonicOscillator2D_midpoint_exists 1 ![1, 0]
  obtain ⟨x1, hx1⟩ := harmonicOscillator2D_yoshida_exists 1 ![1, 0]
  obtain ⟨x2, hx2⟩ := bilinearConstraint3D_yoshida_exists 1 ![1, 1, 1]
  obtain ⟨⟨Yfe, hYfe⟩, hfe_ne⟩ := forwardEuler_harmonicOscillator2D_energy_ne
  exact ⟨⟨x0, hx0, harmonicOscillator2D_midpoint_energy hx0⟩, ⟨x1, hx1,
    harmonicOscillator2D_yoshida_energy hx1⟩, ⟨x2, hx2, bilinearConstraint3D_yoshida_invariant hx2⟩,
    ⟨forwardEulerTableau, Yfe, hYfe, hfe_ne Yfe hYfe⟩⟩
end Witnesses
end NumericalAnalysis
