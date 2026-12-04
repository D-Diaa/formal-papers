module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Semidefinite Duality Specializations and Non-Slater Conic Duality Pathologies

This module bridges Lorentz second-order cone programming into semidefinite programming via the
continuous Schur-complement arrow embedding, specializes conic Karush–Kuhn–Tucker optimality to
matrix-product complementary slackness on `ProperCone.psdCone`, and constructs sharp
finite-dimensional counterexamples demonstrating the necessity of every Slater hypothesis in conic
duality:

1. **Continuous arrow embedding and semidefinite KKT complementary slackness**: squared Frobenius
   norm identity `Matrix.norm_arrowSymmCLM_sq`, exact cone and topological-interior preimage
   identities `ProperCone.psdCone_comap_arrowSymmCLM`,
   `ProperCone.preimage_arrowSymmCLM_psdCone`, and
   `ProperCone.preimage_arrowSymmCLM_interior_psdCone`, and matrix-product complementary slackness
   `ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff`.
2. **Non-closed Lorentz cone image and unattained zero-gap infimum**: explicit continuous linear
   map `ProperCone.socpNonclosedMap` whose image of `ProperCone.secondOrderCone (ℝ²)` fails to be
   closed (`ProperCone.not_isClosed_image_socpNonclosedMap`), paired with the single-constraint
   program `(ProperCone.socpUnattainedOp, 1, ProperCone.socpUnattainedCost)` satisfying primal
   Slater and zero duality gap (`p* = d* = 0`) while failing dual Slater and having strictly
   unattained primal infimum (`ProperCone.not_exists_isPrimalOptimal_socpUnattained`).
3. **Strictly positive finite conic duality gap in semidefinite programming**: explicit `3 × 3`
   semidefinite program `(ProperCone.sdpGapOp, ProperCone.sdpGapRhs, ProperCone.sdpGapCost)` on
   `ProperCone.psdCone (Fin 3)` where both primal and dual feasible sets are nonempty and attain
   finite optima while both Slater conditions fail and `d* = 0 < 1 = p*`
   (`ProperCone.dualOptVal_lt_primalOptVal_sdpGap`).

## Main declarations

- `Matrix.norm_arrowSymmCLM_sq`, `ProperCone.psdCone_comap_arrowSymmCLM`,
  `ProperCone.preimage_arrowSymmCLM_psdCone`,
  `ProperCone.preimage_arrowSymmCLM_interior_psdCone`,
  `ProperCone.mem_dualFeasible_psdCone_iff`,
  `ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff`.
- `ProperCone.socpNonclosedMap`, `ProperCone.mem_closure_image_socpNonclosedMap`,
  `ProperCone.not_mem_image_socpNonclosedMap`, `ProperCone.not_isClosed_image_socpNonclosedMap`,
  `ProperCone.socpUnattainedOp`, `ProperCone.socpUnattainedCost`,
  `ProperCone.hasPrimalSlater_and_zero_gap_and_unattained_socp`.
- `ProperCone.sdpGapOp`, `ProperCone.sdpGapRhs`, `ProperCone.sdpGapCost`,
  `ProperCone.toMatrix_sdpGapCost_sub_adjoint`, `ProperCone.primalOptVal_sdpGap`,
  `ProperCone.dualOptVal_sdpGap`, `ProperCone.dualOptVal_lt_primalOptVal_sdpGap`,
  `ProperCone.sdpGap_strict_duality_gap`.
-/

@[expose] public section

/-! ### Continuous arrow embedding and semidefinite complementary slackness -/

namespace Matrix

/-- Exact squared Frobenius norm identity for the continuous arrow embedding
`Matrix.arrowSymmCLM n`:
`‖Matrix.arrowSymmCLM n z‖ ^ 2 = ((Fintype.card n : ℝ) + 1) * z.fst ^ 2 + 2 * ‖z.snd‖ ^ 2`. -/
theorem norm_arrowSymmCLM_sq {n : Type*} [Fintype n]
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ n)) :
    ‖arrowSymmCLM n z‖ ^ 2 = ((Fintype.card n : ℝ) + 1) * z.fst ^ 2 + 2 * ‖z.snd‖ ^ 2 := by
  rw [arrowSymmCLM_apply, norm_arrowSymm_sq]

end Matrix

namespace ProperCone

section ArrowBridge
variable {n : Type*} [Fintype n]

/-- `Matrix.arrowSymmCLM n` maps `z` into `ProperCone.psdCone (Unit ⊕ n)` if and only if `z`
belongs to `ProperCone.secondOrderCone (EuclideanSpace ℝ n)`. -/
theorem arrowSymmCLM_mem_psdCone_iff {z : WithLp 2 (ℝ × EuclideanSpace ℝ n)} :
    Matrix.arrowSymmCLM n z ∈ psdCone (Unit ⊕ n) ↔
      z ∈ secondOrderCone (EuclideanSpace ℝ n) := by
  rw [Matrix.arrowSymmCLM_apply, Matrix.arrowSymm_mem_psdCone_iff, mem_secondOrderCone_iff]

/-- `Matrix.arrowSymmCLM n` maps `z` into `interior (ProperCone.psdCone (Unit ⊕ n))` if and only
if `z` belongs to `interior (ProperCone.secondOrderCone (EuclideanSpace ℝ n))`. -/
theorem arrowSymmCLM_mem_interior_psdCone_iff {z : WithLp 2 (ℝ × EuclideanSpace ℝ n)} :
    Matrix.arrowSymmCLM n z ∈ interior (psdCone (Unit ⊕ n) : Set _) ↔
      z ∈ interior (secondOrderCone (EuclideanSpace ℝ n) : Set _) := by
  rw [Matrix.arrowSymmCLM_apply, Matrix.arrowSymm_mem_interior_psdCone_iff,
    mem_interior_secondOrderCone_iff]

end ArrowBridge

section ArrowBridgePreimage
variable (n : Type*) [Fintype n]

/-- Exact proper-cone pullback identity: pulling `ProperCone.psdCone (Unit ⊕ n)` back along
`Matrix.arrowSymmCLM n` recovers `ProperCone.secondOrderCone (EuclideanSpace ℝ n)`. -/
theorem psdCone_comap_arrowSymmCLM :
    (psdCone (Unit ⊕ n)).comap (Matrix.arrowSymmCLM n) =
      secondOrderCone (EuclideanSpace ℝ n) := by
  ext z
  exact arrowSymmCLM_mem_psdCone_iff

/-- Set-theoretic preimage of `ProperCone.psdCone (Unit ⊕ n)` under `Matrix.arrowSymmCLM n` equals
`ProperCone.secondOrderCone (EuclideanSpace ℝ n)`. -/
theorem preimage_arrowSymmCLM_psdCone :
    Matrix.arrowSymmCLM n ⁻¹' (psdCone (Unit ⊕ n) : Set _) =
      (secondOrderCone (EuclideanSpace ℝ n) : Set _) := by
  ext z
  exact arrowSymmCLM_mem_psdCone_iff

/-- Exact interior preimage identity: the preimage of `interior (ProperCone.psdCone (Unit ⊕ n))`
under `Matrix.arrowSymmCLM n` equals
`interior (ProperCone.secondOrderCone (EuclideanSpace ℝ n))`. -/
theorem preimage_arrowSymmCLM_interior_psdCone :
    Matrix.arrowSymmCLM n ⁻¹' interior (psdCone (Unit ⊕ n) : Set _) =
      interior (secondOrderCone (EuclideanSpace ℝ n) : Set _) := by
  ext z
  exact arrowSymmCLM_mem_interior_psdCone_iff

end ArrowBridgePreimage

section SemidefinitePrimalSlater
variable {n : Type*} [Fintype n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Primal Slater strict feasibility on `ProperCone.psdCone n` is equivalent to the existence of a
positive definite symmetric matrix `X` satisfying `A X = b`. -/
theorem hasPrimalSlater_psdCone_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} :
    (psdCone n).HasPrimalSlater A b ↔
      ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b := by
  simp only [hasPrimalSlater_iff, mem_interior_psdCone_iff]

end SemidefinitePrimalSlater

section SemidefiniteKKT
variable {n : Type*} [Fintype n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- By Fejér self-duality, dual feasibility `y ∈ (psdCone n).dualFeasible A C` is equivalent to
positive semidefiniteness of the dual slack matrix `(C - A.adjoint y).toMatrix`. -/
theorem mem_dualFeasible_psdCone_iff {A : Matrix.SymmFrobenius n →L[ℝ] F}
    {C : Matrix.SymmFrobenius n} {y : F} :
    y ∈ (psdCone n).dualFeasible A C ↔ (C - A.adjoint y).toMatrix.PosSemidef := by
  rw [mem_dualFeasible_iff, innerDual_psdCone, mem_psdCone_iff]

/-- Dual Slater strict feasibility on `ProperCone.psdCone n` is equivalent to the existence of
`y : F` with positive definite dual slack `(C - A.adjoint y).toMatrix`. -/
theorem hasDualSlater_psdCone_iff {A : Matrix.SymmFrobenius n →L[ℝ] F}
    {C : Matrix.SymmFrobenius n} :
    (psdCone n).HasDualSlater A C ↔ ∃ y : F, (C - A.adjoint y).toMatrix.PosDef := by
  rw [hasDualSlater_iff, innerDual_psdCone]
  simp only [mem_interior_psdCone_iff]

/-- **Semidefinite KKT complementary slackness theorem**: on `ProperCone.psdCone n`, a pair
`(X, y)` is primal–dual optimal with zero duality gap if and only if `X` is positive semidefinite
with `A X = b`, the dual slack `C - A.adjoint y` is positive semidefinite, and the matrix product
`X.toMatrix * (C - A.adjoint y).toMatrix` vanishes. -/
theorem psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n} {y : F} :
    ((psdCone n).IsPrimalOptimal A b C X ∧ (psdCone n).IsDualOptimal A b C y ∧
        (psdCone n).primalOptVal A b C = (psdCone n).dualOptVal A b C) ↔
      (X.toMatrix.PosSemidef ∧ A X = b ∧ (C - A.adjoint y).toMatrix.PosSemidef ∧
        X.toMatrix * (C - A.adjoint y).toMatrix = 0) := by
  rw [isPrimalOptimal_and_isDualOptimal_and_eq_iff, mem_primalFeasible_iff, mem_psdCone_iff,
    mem_dualFeasible_psdCone_iff]
  refine ⟨fun ⟨⟨hX, hAX⟩, hS, hinner⟩ ↦ ⟨hX, hAX, hS, ?_⟩,
    fun ⟨hX, hAX, hS, hmul⟩ ↦ ⟨⟨hX, hAX⟩, hS, ?_⟩⟩
  · exact (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (mem_psdCone_iff.mpr hX) (mem_psdCone_iff.mpr hS)).mp hinner
  · exact (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (mem_psdCone_iff.mpr hX) (mem_psdCone_iff.mpr hS)).mpr hmul

end SemidefiniteKKT

/-! ### Non-closed Lorentz cone image and unattained zero-gap infimum -/

section SocpPathology

/-- Continuous linear map `L : ℝ ⊕₂ ℝ² →L[ℝ] ℝ²` sending `(t, (x₀, x₁))` to `(x₀, t - x₁)`, whose
image of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` fails to be closed in `ℝ²`. -/
noncomputable def socpNonclosedMap :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z.snd.ofLp 0, z.fst - z.snd.ofLp 1]
  map_add' z₁ z₂ := by
    ext i
    fin_cases i
    · simp
    · simp only [WithLp.add_snd, WithLp.ofLp_add, Pi.add_apply, Fin.mk_one, WithLp.add_fst,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  map_smul' r z := by
    ext i
    fin_cases i
    · simp
    · simp only [WithLp.smul_snd, WithLp.ofLp_smul, Pi.smul_apply, Fin.mk_one, smul_eq_mul,
        WithLp.smul_fst, Matrix.cons_val_one, Matrix.cons_val_fin_one, RingHom.id_apply]
      ring
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop

/-- Definitional function equality for `ProperCone.socpNonclosedMap`. -/
lemma socpNonclosedMap_def :
    ⇑socpNonclosedMap = fun z ↦ !₂[z.snd.ofLp 0, z.fst - z.snd.ofLp 1] := rfl

/-- Explicit vector formula for `ProperCone.socpNonclosedMap`. -/
theorem socpNonclosedMap_apply (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    socpNonclosedMap z = !₂[z.snd.ofLp 0, z.fst - z.snd.ofLp 1] := rfl

/-- Coordinate `0` of `ProperCone.socpNonclosedMap z` equals `z.snd.ofLp 0`. -/
@[simp, grind =] lemma socpNonclosedMap_ofLp_zero
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (socpNonclosedMap z).ofLp 0 = z.snd.ofLp 0 := rfl

/-- Coordinate `1` of `ProperCone.socpNonclosedMap z` equals `z.fst - z.snd.ofLp 1`. -/
@[simp, grind =] lemma socpNonclosedMap_ofLp_one
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (socpNonclosedMap z).ofLp 1 = z.fst - z.snd.ofLp 1 := by
  simp [socpNonclosedMap_apply]

private noncomputable def lorentzHyperbolaWitness (δ : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ((δ⁻¹ + δ) / 2, !₂[1, (δ⁻¹ - δ) / 2])

private lemma lorentzHyperbolaWitness_mem {δ : ℝ} (hδ : 0 < δ) :
    lorentzHyperbolaWitness δ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_secondOrderCone_iff]
  have ht : 0 ≤ (δ⁻¹ + δ) / 2 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) ht).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [lorentzHyperbolaWitness, WithLp.toLp_snd, Fin.sum_univ_two,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  change (1 : ℝ) ^ 2 + ((δ⁻¹ - δ) / 2) ^ 2 ≤ ((δ⁻¹ + δ) / 2) ^ 2
  have hmul : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  calc (1 : ℝ) ^ 2 + ((δ⁻¹ - δ) / 2) ^ 2
      = δ⁻¹ * δ + ((δ⁻¹ - δ) / 2) ^ 2 := by rw [hmul, one_pow]
    _ ≤ ((δ⁻¹ + δ) / 2) ^ 2 := le_of_eq (by ring)

/-- The point `(1, 0)` belongs to the closure of the image of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` under `ProperCone.socpNonclosedMap`. -/
theorem mem_closure_image_socpNonclosedMap :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      closure (socpNonclosedMap '' (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  refine ⟨socpNonclosedMap (lorentzHyperbolaWitness δ),
    ⟨lorentzHyperbolaWitness δ, lorentzHyperbolaWitness_mem hδ, rfl⟩, ?_⟩
  have hdiff : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) -
      socpNonclosedMap (lorentzHyperbolaWitness δ) = !₂[0, -δ] := by
    ext i
    fin_cases i
    · simp [lorentzHyperbolaWitness]
    · simp only [WithLp.ofLp_sub, Pi.sub_apply, Fin.mk_one, WithLp.ofLp_toLp,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, socpNonclosedMap_ofLp_one,
        lorentzHyperbolaWitness, WithLp.toLp_fst, WithLp.toLp_snd]
      ring
  have hnorm : ‖(!₂[0, -δ] : EuclideanSpace ℝ (Fin 2))‖ = δ := by
    have hsq : ‖(!₂[0, -δ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp hsq
  rw [dist_eq_norm, hdiff, hnorm]
  dsimp [δ]
  linarith

/-- The boundary limit `(1, 0)` is omitted from the image of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` under `ProperCone.socpNonclosedMap`. -/
theorem not_mem_image_socpNonclosedMap :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      socpNonclosedMap '' (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  rintro ⟨z, hz, hLz⟩
  have hx0 : z.snd.ofLp 0 = 1 := by
    simpa only [socpNonclosedMap_ofLp_zero, WithLp.ofLp_toLp, Matrix.cons_val_zero] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hLz
  have htx1 : z.fst - z.snd.ofLp 1 = 0 := by
    simpa only [socpNonclosedMap_ofLp_one, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hLz
  have hsq : ‖z.snd‖ ^ 2 ≤ z.fst ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (mem_secondOrderCone_iff.mp hz) 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs, hx0] at hsq
  have hfst : z.fst = z.snd.ofLp 1 := sub_eq_zero.mp htx1
  rw [hfst] at hsq
  linarith

/-- The linear image of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` under
`ProperCone.socpNonclosedMap` is not closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isClosed_image_socpNonclosedMap :
    ¬ IsClosed (socpNonclosedMap '' (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _)) :=
  fun hclosed ↦ not_mem_image_socpNonclosedMap
    (hclosed.closure_subset mem_closure_image_socpNonclosedMap)

/-- Single-constraint operator `A : ℝ ⊕₂ ℝ² →L[ℝ] ℝ` given by `A(t, (x₀, x₁)) = x₀` for the
unattained second-order cone program. -/
noncomputable def socpUnattainedOp :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ where
  toFun z := z.snd.ofLp 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Definitional function equality for `ProperCone.socpUnattainedOp`. -/
lemma socpUnattainedOp_def :
    ⇑socpUnattainedOp = fun z ↦ z.snd.ofLp 0 := rfl

/-- Evaluation formula `socpUnattainedOp z = z.snd.ofLp 0`. -/
@[simp, grind =] lemma socpUnattainedOp_apply (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    socpUnattainedOp z = z.snd.ofLp 0 := rfl

/-- Hilbert adjoint of `ProperCone.socpUnattainedOp`: `A*(y) = (0, (y, 0))`. -/
@[simp, grind =] theorem adjoint_socpUnattainedOp_apply (y : ℝ) :
    socpUnattainedOp.adjoint y = WithLp.toLp 2 (0, !₂[y, 0]) := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Cost vector `c = (1, (0, -1))` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` pairing as
`⟨c, (t, (x₀, x₁))⟩ = t - x₁`. -/
noncomputable def socpUnattainedCost : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (1, !₂[0, -1])

/-- Definitional formula for `ProperCone.socpUnattainedCost`. -/
lemma socpUnattainedCost_def :
    socpUnattainedCost = WithLp.toLp 2 (1, !₂[0, -1]) := rfl

/-- First coordinate of `ProperCone.socpUnattainedCost` equals `1`. -/
@[simp, grind =] lemma socpUnattainedCost_fst : socpUnattainedCost.fst = 1 := rfl

/-- Second coordinate of `ProperCone.socpUnattainedCost` equals `!₂[0, -1]`. -/
@[simp, grind =] lemma socpUnattainedCost_snd :
    socpUnattainedCost.snd = !₂[0, -1] := rfl

/-- Left inner product with `ProperCone.socpUnattainedCost` evaluates to `z.fst - z.snd.ofLp 1`. -/
@[grind =] theorem inner_socpUnattainedCost_left
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    inner ℝ socpUnattainedCost z = z.fst - z.snd.ofLp 1 := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, socpUnattainedCost_fst, socpUnattainedCost_snd,
    RCLike.inner_apply, RCLike.conj_to_real, mul_one, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
  ring

/-- Right inner product with `ProperCone.socpUnattainedCost` evaluates to `z.fst - z.snd.ofLp 1`. -/
@[grind =] theorem inner_socpUnattainedCost_right
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    inner ℝ z socpUnattainedCost = z.fst - z.snd.ofLp 1 := by
  rw [real_inner_comm, inner_socpUnattainedCost_left]

/-- Primal Slater strict feasibility holds for `(secondOrderCone (ℝ²), socpUnattainedOp, 1)`. -/
theorem hasPrimalSlater_socpUnattained :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).HasPrimalSlater socpUnattainedOp 1 :=
  ⟨WithLp.toLp 2 (2, !₂[1, 0]), mem_interior_secondOrderCone_fin_two, rfl⟩

/-- The dual feasible set of `(secondOrderCone (ℝ²), socpUnattainedOp, socpUnattainedCost)` is the
singleton `{0}`. -/
theorem dualFeasible_socpUnattained :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).dualFeasible
      socpUnattainedOp socpUnattainedCost = {0} := by
  ext y
  rw [mem_dualFeasible_iff, innerDual_secondOrderCone, mem_secondOrderCone_iff,
    adjoint_socpUnattainedOp_apply, Set.mem_singleton_iff]
  have hfst : (socpUnattainedCost - WithLp.toLp 2 (0, !₂[y, 0])).fst = 1 := by simp
  have hsnd : ‖(socpUnattainedCost - WithLp.toLp 2 (0, !₂[y, 0])).snd‖ ^ 2 = y ^ 2 + 1 := by
    rw [WithLp.sub_snd, socpUnattainedCost_snd, WithLp.toLp_snd, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfst, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, hsnd]
  exact ⟨fun h ↦ by nlinarith [sq_nonneg y], fun hy ↦ by rw [hy]; norm_num⟩

/-- Dual Slater strict feasibility fails for
`(secondOrderCone (ℝ²), socpUnattainedOp, socpUnattainedCost)`. -/
theorem not_hasDualSlater_socpUnattained :
    ¬ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).HasDualSlater
      socpUnattainedOp socpUnattainedCost := by
  rintro ⟨y, hy⟩
  have hy0 : y = 0 := by
    have hmem : y ∈ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).dualFeasible
        socpUnattainedOp socpUnattainedCost :=
      mem_dualFeasible_iff.mpr (interior_subset hy)
    rwa [dualFeasible_socpUnattained, Set.mem_singleton_iff] at hmem
  rw [hy0, map_zero, sub_zero, innerDual_secondOrderCone, mem_interior_secondOrderCone_iff,
    socpUnattainedCost_fst, socpUnattainedCost_snd] at hy
  have hlt : ‖(!₂[0, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hlt
  norm_num at hlt

/-- `y = 0` is dual optimal for
`(secondOrderCone (ℝ²), socpUnattainedOp, 1, socpUnattainedCost)`. -/
theorem isDualOptimal_socpUnattained_zero :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).IsDualOptimal
      socpUnattainedOp 1 socpUnattainedCost 0 := by
  rw [isDualOptimal_iff, dualFeasible_socpUnattained]
  exact ⟨Set.mem_singleton 0, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩

/-- The dual optimal value of `(secondOrderCone (ℝ²), socpUnattainedOp, 1, socpUnattainedCost)` is
`0`. -/
theorem dualOptVal_socpUnattained :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).dualOptVal
      socpUnattainedOp 1 socpUnattainedCost = 0 := by
  rw [(isDualOptimal_iff_dualOptVal_eq.mp isDualOptimal_socpUnattained_zero).2,
    inner_zero_right, EReal.coe_zero]

/-- By primal Slater strong duality, the primal optimal value of
`(secondOrderCone (ℝ²), socpUnattainedOp, 1, socpUnattainedCost)` is `0`. -/
theorem primalOptVal_socpUnattained :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).primalOptVal
      socpUnattainedOp 1 socpUnattainedCost = 0 := by
  rw [← hasPrimalSlater_socpUnattained.dualOptVal_eq_primalOptVal, dualOptVal_socpUnattained]

/-- Every primal feasible vector `z` of `(secondOrderCone (ℝ²), socpUnattainedOp, 1)` has strictly
positive objective value `0 < inner ℝ socpUnattainedCost z`. -/
theorem inner_socpUnattainedCost_pos_of_mem_primalFeasible
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hz : z ∈ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).primalFeasible socpUnattainedOp 1) :
    0 < inner ℝ socpUnattainedCost z := by
  obtain ⟨hzK, hx0⟩ := mem_primalFeasible_iff.mp hz
  rw [socpUnattainedOp_apply] at hx0
  have hfst_nn : 0 ≤ z.fst := fst_nonneg_of_mem_secondOrderCone hzK
  have hsq : ‖z.snd‖ ^ 2 ≤ z.fst ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (mem_secondOrderCone_iff.mp hzK) 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs, hx0] at hsq
  rw [inner_socpUnattainedCost_left]
  nlinarith [sq_nonneg (z.fst - z.snd.ofLp 1)]

/-- No primal feasible vector attains the primal infimum `0` of
`(secondOrderCone (ℝ²), socpUnattainedOp, 1, socpUnattainedCost)`. -/
theorem not_exists_isPrimalOptimal_socpUnattained :
    ¬ ∃ z, (secondOrderCone (EuclideanSpace ℝ (Fin 2))).IsPrimalOptimal
      socpUnattainedOp 1 socpUnattainedCost z := by
  rintro ⟨z, hzOpt⟩
  obtain ⟨hz_feas, hp⟩ := isPrimalOptimal_iff_primalOptVal_eq.mp hzOpt
  rw [primalOptVal_socpUnattained] at hp
  have h0 : inner ℝ socpUnattainedCost z = 0 :=
    EReal.coe_eq_coe_iff.mp (hp.symm.trans EReal.coe_zero.symm)
  linarith [inner_socpUnattainedCost_pos_of_mem_primalFeasible hz_feas]

/-- **Sharpness of dual Slater for primal attainment**: on `ProperCone.secondOrderCone (ℝ²)`,
primal Slater holds with zero duality gap `p* = d* = 0` and dual attainment at `0`, yet dual
Slater fails and the primal infimum is strictly unattained. -/
theorem hasPrimalSlater_and_zero_gap_and_unattained_socp :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).HasPrimalSlater socpUnattainedOp 1 ∧
      (secondOrderCone (EuclideanSpace ℝ (Fin 2))).dualFeasible
        socpUnattainedOp socpUnattainedCost = {0} ∧
      ¬ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).HasDualSlater
        socpUnattainedOp socpUnattainedCost ∧
      (secondOrderCone (EuclideanSpace ℝ (Fin 2))).primalOptVal
        socpUnattainedOp 1 socpUnattainedCost = 0 ∧
      (secondOrderCone (EuclideanSpace ℝ (Fin 2))).dualOptVal
        socpUnattainedOp 1 socpUnattainedCost = 0 ∧
      (secondOrderCone (EuclideanSpace ℝ (Fin 2))).IsDualOptimal
        socpUnattainedOp 1 socpUnattainedCost 0 ∧
      (∀ z ∈ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).primalFeasible socpUnattainedOp 1,
        0 < inner ℝ socpUnattainedCost z) ∧
      ¬ ∃ z, (secondOrderCone (EuclideanSpace ℝ (Fin 2))).IsPrimalOptimal
        socpUnattainedOp 1 socpUnattainedCost z :=
  ⟨hasPrimalSlater_socpUnattained, dualFeasible_socpUnattained, not_hasDualSlater_socpUnattained,
    primalOptVal_socpUnattained, dualOptVal_socpUnattained, isDualOptimal_socpUnattained_zero,
    fun _ hz ↦ inner_socpUnattainedCost_pos_of_mem_primalFeasible hz,
    not_exists_isPrimalOptimal_socpUnattained⟩

end SocpPathology

/-! ### Strictly positive finite conic duality gap in semidefinite programming -/

section SdpGap

/-- Continuous linear operator `A : 𝕊³ →L[ℝ] ℝ²` sending `X` to `(X₀₀, X₁₁ + 2 X₀₂)` for the
finite-duality-gap semidefinite program on `ProperCone.psdCone (Fin 3)`. -/
noncomputable def sdpGapOp :
    Matrix.SymmFrobenius (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun X := !₂[inner ℝ (Matrix.SymmFrobenius.symmSingle 0 0) X,
    inner ℝ (Matrix.SymmFrobenius.symmSingle 1 1 + Matrix.SymmFrobenius.symmSingle 0 2) X]
  map_add' X₁ X₂ := by ext i; fin_cases i <;> simp [inner_add_right]
  map_smul' r X := by ext i; fin_cases i <;> simp [inner_smul_right]
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop

/-- Definitional formula for `ProperCone.sdpGapOp`. -/
lemma sdpGapOp_def (X : Matrix.SymmFrobenius (Fin 3)) :
    sdpGapOp X = !₂[inner ℝ (Matrix.SymmFrobenius.symmSingle 0 0) X,
      inner ℝ (Matrix.SymmFrobenius.symmSingle 1 1 + Matrix.SymmFrobenius.symmSingle 0 2) X] := rfl

/-- Coordinate `0` of `ProperCone.sdpGapOp X` equals `X.toMatrix 0 0`. -/
@[simp, grind =] theorem sdpGapOp_ofLp_zero (X : Matrix.SymmFrobenius (Fin 3)) :
    (sdpGapOp X).ofLp 0 = X.toMatrix 0 0 := by
  simp [sdpGapOp_def]

/-- Coordinate `1` of `ProperCone.sdpGapOp X` equals `X.toMatrix 1 1 + 2 * X.toMatrix 0 2`. -/
@[simp, grind =] theorem sdpGapOp_ofLp_one (X : Matrix.SymmFrobenius (Fin 3)) :
    (sdpGapOp X).ofLp 1 = X.toMatrix 1 1 + 2 * X.toMatrix 0 2 := by
  rw [sdpGapOp_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_add_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 3) ≠ 2)]

/-- Explicit vector formula `sdpGapOp X = !₂[X₀₀, X₁₁ + 2 X₀₂]`. -/
theorem sdpGapOp_apply (X : Matrix.SymmFrobenius (Fin 3)) :
    sdpGapOp X = !₂[X.toMatrix 0 0, X.toMatrix 1 1 + 2 * X.toMatrix 0 2] := by
  ext i
  fin_cases i <;> simp

/-- Hilbert adjoint of `ProperCone.sdpGapOp`:
`A*(y) = y₀ E₀₀ + y₁ (E₁₁ + (E₀₂ + E₂₀))` in `Matrix.SymmFrobenius (Fin 3)`. -/
theorem adjoint_sdpGapOp_apply (y : EuclideanSpace ℝ (Fin 2)) :
    sdpGapOp.adjoint y =
      y.ofLp 0 • Matrix.SymmFrobenius.symmSingle 0 0 +
        y.ofLp 1 • (Matrix.SymmFrobenius.symmSingle 1 1 + Matrix.SymmFrobenius.symmSingle 0 2) := by
  apply ext_inner_left ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two,
    inner_add_right, inner_smul_right, inner_smul_right, inner_add_right]
  simp only [sdpGapOp_ofLp_zero, sdpGapOp_ofLp_one, RCLike.inner_apply, RCLike.conj_to_real,
    Matrix.SymmFrobenius.inner_symmSingle_self_right,
    Matrix.SymmFrobenius.inner_symmSingle_right_of_ne (by decide : (0 : Fin 3) ≠ 2)]

/-- Right-hand side vector `b = (0, 1)` in `EuclideanSpace ℝ (Fin 2)` for the semidefinite duality
gap program. -/
noncomputable def sdpGapRhs : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Definitional formula for `ProperCone.sdpGapRhs`. -/
lemma sdpGapRhs_def : sdpGapRhs = !₂[0, 1] := rfl

/-- Coordinate `0` of `ProperCone.sdpGapRhs` equals `0`. -/
@[simp, grind =] lemma sdpGapRhs_ofLp_zero : sdpGapRhs.ofLp 0 = 0 := rfl

/-- Coordinate `1` of `ProperCone.sdpGapRhs` equals `1`. -/
@[simp, grind =] lemma sdpGapRhs_ofLp_one : sdpGapRhs.ofLp 1 = 1 := by
  simp [sdpGapRhs_def]

/-- Cost matrix `C = E₁₁` (`Matrix.SymmFrobenius.symmSingle 1 1`) in `Matrix.SymmFrobenius (Fin 3)`
for the semidefinite duality gap program. -/
noncomputable def sdpGapCost : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.symmSingle 1 1

/-- Definitional formula for `ProperCone.sdpGapCost`. -/
lemma sdpGapCost_def : sdpGapCost = Matrix.SymmFrobenius.symmSingle 1 1 := rfl

/-- Left Frobenius inner product against `ProperCone.sdpGapCost` extracts `X.toMatrix 1 1`. -/
@[simp, grind =] theorem inner_sdpGapCost_left (X : Matrix.SymmFrobenius (Fin 3)) :
    inner ℝ sdpGapCost X = X.toMatrix 1 1 := by
  rw [sdpGapCost_def, Matrix.SymmFrobenius.inner_symmSingle_self_left]

/-- Right Frobenius inner product against `ProperCone.sdpGapCost` extracts `X.toMatrix 1 1`. -/
@[simp, grind =] theorem inner_sdpGapCost_right (X : Matrix.SymmFrobenius (Fin 3)) :
    inner ℝ X sdpGapCost = X.toMatrix 1 1 := by
  rw [sdpGapCost_def, Matrix.SymmFrobenius.inner_symmSingle_self_right]

/-- Entry `(i, j)` of `ProperCone.sdpGapCost.toMatrix` is `1` at `(1, 1)` and `0` elsewhere. -/
@[simp, grind =] lemma toMatrix_sdpGapCost_apply (i j : Fin 3) :
    sdpGapCost.toMatrix i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [sdpGapCost_def, Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Entry `(i, j)` of `(ProperCone.sdpGapOp.adjoint y).toMatrix`. -/
@[simp, grind =] lemma toMatrix_adjoint_sdpGapOp_apply (y : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 3) :
    (sdpGapOp.adjoint y).toMatrix i j =
      match i, j with
      | 0, 0 => y.ofLp 0
      | 0, 2 => y.ofLp 1
      | 1, 1 => y.ofLp 1
      | 2, 0 => y.ofLp 1
      | _, _ => 0 := by
  rw [adjoint_sdpGapOp_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

/-- Explicit `3 × 3` dual slack matrix `(sdpGapCost - sdpGapOp.adjoint y).toMatrix` with rows
`(-y₀, 0, -y₁)`, `(0, 1 - y₁, 0)`, and `(-y₁, 0, 0)`. -/
theorem toMatrix_sdpGapCost_sub_adjoint (y : EuclideanSpace ℝ (Fin 2)) :
    (sdpGapCost - sdpGapOp.adjoint y).toMatrix =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => -y.ofLp 0
        | 0, 2 => -y.ofLp 1
        | 1, 1 => 1 - y.ofLp 1
        | 2, 0 => -y.ofLp 1
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma dotProduct_toMatrix_sdpGapSlack_mulVec (y : EuclideanSpace ℝ (Fin 2))
    (v : Fin 3 → ℝ) :
    v ⬝ᵥ (sdpGapCost - sdpGapOp.adjoint y).toMatrix.mulVec v =
      -y.ofLp 0 * v 0 ^ 2 - 2 * y.ofLp 1 * v 0 * v 2 + (1 - y.ofLp 1) * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, map_sub, Matrix.sub_apply,
    toMatrix_sdpGapCost_apply, toMatrix_adjoint_sdpGapOp_apply]
  norm_num
  ring

/-- `ProperCone.sdpGapCost` (`E₁₁`) is primal feasible for
`(psdCone (Fin 3), sdpGapOp, sdpGapRhs)`. -/
theorem sdpGapCost_mem_primalFeasible :
    sdpGapCost ∈ (psdCone (Fin 3)).primalFeasible sdpGapOp sdpGapRhs := by
  refine ⟨?_, ?_⟩
  · rw [sdpGapCost_def]
    exact symmSingle_self_mem_psdCone 1
  · ext i
    fin_cases i <;> simp

/-- Every primal feasible matrix `X ∈ (psdCone (Fin 3)).primalFeasible sdpGapOp sdpGapRhs`
satisfies `X.toMatrix 0 2 = 0` and `X.toMatrix 1 1 = 1`. -/
theorem toMatrix_apply_of_mem_primalFeasible_sdpGap {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ (psdCone (Fin 3)).primalFeasible sdpGapOp sdpGapRhs) :
    X.toMatrix 0 2 = 0 ∧ X.toMatrix 1 1 = 1 := by
  obtain ⟨hXpsd, hAX⟩ := mem_primalFeasible_iff.mp hX
  rw [mem_psdCone_iff] at hXpsd
  have h00 : X.toMatrix 0 0 = 0 := by
    simpa only [sdpGapOp_ofLp_zero, sdpGapRhs_ofLp_zero] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hAX
  have h11_02 : X.toMatrix 1 1 + 2 * X.toMatrix 0 2 = 1 := by
    simpa only [sdpGapOp_ofLp_one, sdpGapRhs_ofLp_one] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hAX
  have h02 : X.toMatrix 0 2 = 0 := by
    by_contra hne
    let α : ℝ := -(X.toMatrix 2 2 + 1) / (2 * X.toMatrix 0 2)
    let v : Fin 3 → ℝ := ![α, 0, 1]
    have hnn := hXpsd.dotProduct_mulVec_nonneg v
    have hq : star v ⬝ᵥ X.toMatrix.mulVec v = 2 * α * X.toMatrix 0 2 + X.toMatrix 2 2 := by
      simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, h00, X.toMatrix_apply_comm 2 0]
      ring
    have hmul : 2 * α * X.toMatrix 0 2 = -(X.toMatrix 2 2 + 1) := by
      have h2ne : 2 * X.toMatrix 0 2 ≠ 0 := mul_ne_zero two_ne_zero hne
      dsimp [α]; field_simp
    linarith
  exact ⟨h02, by linarith⟩

/-- `ProperCone.sdpGapCost` (`E₁₁`) is primal optimal for
`(psdCone (Fin 3), sdpGapOp, sdpGapRhs, sdpGapCost)`. -/
theorem isPrimalOptimal_sdpGapCost :
    (psdCone (Fin 3)).IsPrimalOptimal sdpGapOp sdpGapRhs sdpGapCost sdpGapCost := by
  refine ⟨sdpGapCost_mem_primalFeasible, fun X hX ↦ ?_⟩
  rw [inner_sdpGapCost_left, inner_sdpGapCost_left,
    (toMatrix_apply_of_mem_primalFeasible_sdpGap hX).2]
  simp

/-- The primal optimal value of `(psdCone (Fin 3), sdpGapOp, sdpGapRhs, sdpGapCost)` equals `1`. -/
theorem primalOptVal_sdpGap :
    (psdCone (Fin 3)).primalOptVal sdpGapOp sdpGapRhs sdpGapCost = 1 := by
  rw [(isPrimalOptimal_iff_primalOptVal_eq.mp isPrimalOptimal_sdpGapCost).2,
    inner_sdpGapCost_left]
  simp

/-- Exact characterization of dual feasibility for `(psdCone (Fin 3), sdpGapOp, sdpGapCost)`:
`y ∈ dualFeasible ↔ y₀ ≤ 0 ∧ y₁ = 0`. -/
theorem mem_dualFeasible_sdpGap_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ (psdCone (Fin 3)).dualFeasible sdpGapOp sdpGapCost ↔
      y.ofLp 0 ≤ 0 ∧ y.ofLp 1 = 0 := by
  rw [mem_dualFeasible_iff, innerDual_psdCone, mem_psdCone_iff]
  refine ⟨fun hS ↦ ?_, fun ⟨hy0, hy1⟩ ↦ ?_⟩
  · have hy0 : y.ofLp 0 ≤ 0 := by
      have h0 := hS.dotProduct_mulVec_nonneg (![1, 0, 0] : Fin 3 → ℝ)
      rw [star_trivial, dotProduct_toMatrix_sdpGapSlack_mulVec] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h0
      linarith
    have hy1 : y.ofLp 1 = 0 := by
      by_contra hne
      let β : ℝ := (-y.ofLp 0 + 1) / (2 * y.ofLp 1)
      have hb := hS.dotProduct_mulVec_nonneg (![1, 0, β] : Fin 3 → ℝ)
      rw [star_trivial, dotProduct_toMatrix_sdpGapSlack_mulVec] at hb
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hb
      have hmul : 2 * y.ofLp 1 * 1 * β = -y.ofLp 0 + 1 := by
        have h2ne : 2 * y.ofLp 1 ≠ 0 := mul_ne_zero two_ne_zero hne
        dsimp [β]; field_simp
      linarith
    exact ⟨hy0, hy1⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (sdpGapCost - sdpGapOp.adjoint y).isHermitian_toMatrix fun v ↦ ?_
    rw [star_trivial, dotProduct_toMatrix_sdpGapSlack_mulVec, hy1]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- `0 : EuclideanSpace ℝ (Fin 2)` belongs to the dual feasible set of
`(psdCone (Fin 3), sdpGapOp, sdpGapCost)`. -/
theorem zero_mem_dualFeasible_sdpGap :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (psdCone (Fin 3)).dualFeasible sdpGapOp sdpGapCost := by
  rw [mem_dualFeasible_sdpGap_iff]
  simp

/-- `0 : EuclideanSpace ℝ (Fin 2)` is dual optimal for
`(psdCone (Fin 3), sdpGapOp, sdpGapRhs, sdpGapCost)`. -/
theorem isDualOptimal_sdpGap_zero :
    (psdCone (Fin 3)).IsDualOptimal sdpGapOp sdpGapRhs sdpGapCost 0 := by
  refine ⟨zero_mem_dualFeasible_sdpGap, fun y hy ↦ ?_⟩
  obtain ⟨_, hy1⟩ := mem_dualFeasible_sdpGap_iff.mp hy
  rw [inner_zero_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp [hy1]

/-- The dual optimal value of `(psdCone (Fin 3), sdpGapOp, sdpGapRhs, sdpGapCost)` equals `0`. -/
theorem dualOptVal_sdpGap :
    (psdCone (Fin 3)).dualOptVal sdpGapOp sdpGapRhs sdpGapCost = 0 := by
  rw [(isDualOptimal_iff_dualOptVal_eq.mp isDualOptimal_sdpGap_zero).2,
    inner_zero_right, EReal.coe_zero]

/-- Strictly positive finite conic duality gap `d* = 0 < 1 = p*` on `ProperCone.psdCone (Fin 3)`. -/
theorem dualOptVal_lt_primalOptVal_sdpGap :
    (psdCone (Fin 3)).dualOptVal sdpGapOp sdpGapRhs sdpGapCost <
      (psdCone (Fin 3)).primalOptVal sdpGapOp sdpGapRhs sdpGapCost := by
  rw [dualOptVal_sdpGap, primalOptVal_sdpGap]
  exact zero_lt_one

/-- Nonemptiness of the primal feasible set of `(psdCone (Fin 3), sdpGapOp, sdpGapRhs)`. -/
theorem primalFeasible_sdpGap_nonempty :
    ((psdCone (Fin 3)).primalFeasible sdpGapOp sdpGapRhs).Nonempty :=
  ⟨sdpGapCost, sdpGapCost_mem_primalFeasible⟩

/-- Nonemptiness of the dual feasible set of `(psdCone (Fin 3), sdpGapOp, sdpGapCost)`. -/
theorem dualFeasible_sdpGap_nonempty :
    ((psdCone (Fin 3)).dualFeasible sdpGapOp sdpGapCost).Nonempty :=
  ⟨0, zero_mem_dualFeasible_sdpGap⟩

/-- Primal Slater strict feasibility fails for `(psdCone (Fin 3), sdpGapOp, sdpGapRhs)`. -/
theorem not_hasPrimalSlater_sdpGap :
    ¬ (psdCone (Fin 3)).HasPrimalSlater sdpGapOp sdpGapRhs := by
  rintro ⟨X, hXint, hAX⟩
  rw [mem_interior_psdCone_iff] at hXint
  have h00 : X.toMatrix 0 0 = 0 := by
    simpa only [sdpGapOp_ofLp_zero, sdpGapRhs_ofLp_zero] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hAX
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have he₀ : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := hXint.dotProduct_mulVec_pos he₀
  have hq : star e₀ ⬝ᵥ X.toMatrix.mulVec e₀ = 0 := by
    simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h00]
  linarith

/-- Dual Slater strict feasibility fails for `(psdCone (Fin 3), sdpGapOp, sdpGapCost)`. -/
theorem not_hasDualSlater_sdpGap :
    ¬ (psdCone (Fin 3)).HasDualSlater sdpGapOp sdpGapCost := by
  rintro ⟨y, hy⟩
  rw [innerDual_psdCone, mem_interior_psdCone_iff] at hy
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have he₂ : e₂ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 2)
  have hpos := hy.dotProduct_mulVec_pos he₂
  rw [star_trivial, dotProduct_toMatrix_sdpGapSlack_mulVec] at hpos
  simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hpos
  norm_num at hpos

/-- **Strictly positive finite conic duality gap in semidefinite programming**: on
`ProperCone.psdCone (Fin 3)`, both primal and dual feasible sets are nonempty and attain finite
optima (`X* = E₁₁` with `p* = 1`, `y* = 0` with `d* = 0`), while both Slater conditions fail and
`d* < p*`. -/
theorem sdpGap_strict_duality_gap :
    ((psdCone (Fin 3)).primalFeasible sdpGapOp sdpGapRhs).Nonempty ∧
      ((psdCone (Fin 3)).dualFeasible sdpGapOp sdpGapCost).Nonempty ∧
      ¬ (psdCone (Fin 3)).HasPrimalSlater sdpGapOp sdpGapRhs ∧
      ¬ (psdCone (Fin 3)).HasDualSlater sdpGapOp sdpGapCost ∧
      (∀ X ∈ (psdCone (Fin 3)).primalFeasible sdpGapOp sdpGapRhs,
        X.toMatrix 0 2 = 0 ∧ X.toMatrix 1 1 = 1) ∧
      (psdCone (Fin 3)).IsPrimalOptimal sdpGapOp sdpGapRhs sdpGapCost sdpGapCost ∧
      (psdCone (Fin 3)).primalOptVal sdpGapOp sdpGapRhs sdpGapCost = 1 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        y ∈ (psdCone (Fin 3)).dualFeasible sdpGapOp sdpGapCost ↔
          y.ofLp 0 ≤ 0 ∧ y.ofLp 1 = 0) ∧
      (psdCone (Fin 3)).IsDualOptimal sdpGapOp sdpGapRhs sdpGapCost 0 ∧
      (psdCone (Fin 3)).dualOptVal sdpGapOp sdpGapRhs sdpGapCost = 0 ∧
      (psdCone (Fin 3)).dualOptVal sdpGapOp sdpGapRhs sdpGapCost <
        (psdCone (Fin 3)).primalOptVal sdpGapOp sdpGapRhs sdpGapCost :=
  ⟨primalFeasible_sdpGap_nonempty, dualFeasible_sdpGap_nonempty, not_hasPrimalSlater_sdpGap,
    not_hasDualSlater_sdpGap, fun _ hX ↦ toMatrix_apply_of_mem_primalFeasible_sdpGap hX,
    isPrimalOptimal_sdpGapCost, primalOptVal_sdpGap, fun _ ↦ mem_dualFeasible_sdpGap_iff,
    isDualOptimal_sdpGap_zero, dualOptVal_sdpGap, dualOptVal_lt_primalOptVal_sdpGap⟩

end SdpGap

end ProperCone
