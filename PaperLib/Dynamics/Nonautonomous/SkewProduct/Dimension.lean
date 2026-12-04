module

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Nonautonomous.SkewProduct.Basic
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Trajectory Embeddings and Box-Counting Dimension of Echo-State Images

This module establishes the metric and Minkowski--Bouligand (upper box-counting) dimension theory
of discrete skew-product trajectory spaces and echo-state images in Lean with standard axioms:

1. **Bi-Lipschitz trajectory embeddings**: for a `C`-bi-Lipschitz bijection `φ : α ≃ α` on a
   bounded pseudometric space `α` and an admissible weight `w` satisfying `w k * C ^ k ≤ B`,
   `PaperLib.Dynamics.SkewProduct.trajMap` embeds `α` bi-Lipschitzly onto
   `PaperLib.Dynamics.SkewProduct.trajSpace w φ ⊆ WeightedSeq w α`, preserving
   `Metric.upperBoxDim`, `Metric.HasFiniteUpperBoxDim`, `Metric.eUpperBoxDim`
   (`PaperLib.Dynamics.SkewProduct.eUpperBoxDim_trajSpace_eq`),
   and `Metric.realUpperBoxDim` (`PaperLib.Dynamics.SkewProduct.realUpperBoxDim_trajSpace_eq`).
2. **Backward-Lipschitz and Hölder dimension upper bounds**: quantitative upper bounds on
   `Metric.realUpperBoxDim (H '' 𝒱)` and `Metric.eUpperBoxDim (H '' 𝒱)` in three regimes:
   - uniform backward Lipschitzness (`M = 1`): `H` is `C₀`-Lipschitz on `𝒱` and
     `realUpperBoxDim (H '' 𝒱) ≤ realUpperBoxDim 𝒱`
     (`PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_le_of_unif`);
   - contraction-dominated backward expansion (`μ * M < 1`): `H` is `(C₁ / (1 - μ * M))`-Lipschitz
     on `𝒱` via geometric series and `realUpperBoxDim (H '' 𝒱) ≤ realUpperBoxDim 𝒱`
     (`PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_le_of_mul_lt_one`);
   - general exponential backward expansion (`M ≥ 1`, `0 < μ < 1`): `H` is `α`-Hölder on `𝒱` with
     `α = (-Real.log μ) / (Real.log M - Real.log μ)` and
     `realUpperBoxDim (H '' 𝒱) ≤ (1 + Real.log M / (-Real.log μ)) * realUpperBoxDim 𝒱`
     (`PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_le`).
3. **Positive-dimensional witness and sharpness counterexample**:
   - on `U = [0, 1]` with `φ = id` and `g(u, x) = (u + x) / 2`, both the trajectory space and its
     echo-state image have upper box-counting dimension `1`
     (`PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_trajSpace_unitInterval`);
   - on `U = [0, 1]` with `w_n = 1024^{-(n+1)}` (`M = 1024 > 1`) and `𝒱 = {0, 1}^ℤ`, one has
     `realUpperBoxDim 𝒱 ≤ 1 / 5` while `realUpperBoxDim (H '' 𝒱) = 1 > 1 / 5`
     (`PaperLib.Dynamics.SkewProduct.realUpperBoxDim_binarySubshift_lt_echoStateImage`), proving
     sharpness of the backward-Lipschitz uniformity hypothesis even under smoothness, shift
     invariance, and the echo-state property.

## Main declarations

- `PaperLib.Dynamics.SkewProduct.trajMap`, `PaperLib.Dynamics.SkewProduct.trajSpace`,
  `PaperLib.Dynamics.SkewProduct.biLipschitzWith_trajMap`,
  `PaperLib.Dynamics.SkewProduct.upperBoxDim_trajSpace_eq`,
  `PaperLib.Dynamics.SkewProduct.eUpperBoxDim_trajSpace_eq`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_trajSpace_eq`.
- `PaperLib.Dynamics.SkewProduct.lipschitzOn_of_unif_backward_lipschitz`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_le_of_unif`,
  `PaperLib.Dynamics.SkewProduct.lipschitzOn_of_contraction_mul_lt_one`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_le_of_mul_lt_one`,
  `PaperLib.Dynamics.SkewProduct.exists_holder_of_backward_lipschitz`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_le`.
- `PaperLib.Dynamics.SkewProduct.unitAffineStep`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_trajSpace_unitInterval`,
  `PaperLib.Dynamics.SkewProduct.binarySeqSet`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_binarySeqSet_le`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_echoStateImage_binarySeqSet`,
  `PaperLib.Dynamics.SkewProduct.realUpperBoxDim_binarySubshift_lt_echoStateImage`.

## References

- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs **176**, American Mathematical Society, Providence, RI, 2011,
  doi:10.1090/surv/176, ISBN 978-0-8218-6840-9.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, Cambridge, 1995,
  doi:10.1017/cbo9780511623813, ISBN 0-521-46576-1.
- L. Grigoryeva and J.-P. Ortega, *Echo state networks are universal*, Neural Networks (2018),
  doi:10.1016/j.neunet.2018.08.025.
-/

public section

open Bornology Filter Function Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Dynamics.SkewProduct

/-! ### Bi-Infinite Trajectory Map and Trajectory Space -/

section TrajectorySpace

variable {w : ℕ → ℝ} {α : Type*}

/-- Bi-infinite trajectory map sending `u : α` to `fun n : ℤ ↦ (φ ^ n) u` in `WeightedSeq w α`. -/
@[expose] def trajMap (w : ℕ → ℝ) (φ : α ≃ α) (u : α) : WeightedSeq w α :=
  ⟨fun n : ℤ ↦ (φ ^ n) u⟩

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.trajMap`. -/
lemma trajMap_def (w : ℕ → ℝ) (φ : α ≃ α) (u : α) :
    trajMap w φ u = ⟨fun n : ℤ ↦ (φ ^ n) u⟩ := rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.SkewProduct.trajMap`. -/
@[simp, grind =]
lemma trajMap_apply (w : ℕ → ℝ) (φ : α ≃ α) (u : α) (n : ℤ) :
    trajMap w φ u n = (φ ^ n) u := rfl

/-- Bi-infinite trajectory space `range (trajMap w φ)` inside `WeightedSeq w α`. -/
@[expose] def trajSpace (w : ℕ → ℝ) (φ : α ≃ α) : Set (WeightedSeq w α) :=
  range (trajMap w φ)

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.trajSpace`. -/
lemma trajSpace_def (w : ℕ → ℝ) (φ : α ≃ α) :
    trajSpace w φ = range (trajMap w φ) := rfl

/-- Membership characterization for `PaperLib.Dynamics.SkewProduct.trajSpace`. -/
@[grind =]
lemma mem_trajSpace_iff {φ : α ≃ α} {ω : WeightedSeq w α} :
    ω ∈ trajSpace w φ ↔ ∃ u : α, trajMap w φ u = ω := Iff.rfl

/-- Shift equivariance `weightedShift (trajMap w φ u) = trajMap w φ (φ u)`. -/
@[simp, grind =]
theorem weightedShift_trajMap [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (φ : α ≃ α) (u : α) :
    weightedShift (trajMap w φ u) = trajMap w φ (φ u) := by
  ext n
  change weightedShift (trajMap w φ u) n = trajMap w φ (φ u) n
  simp [zpow_add_one]

/-- Inverse-shift equivariance `weightedShift.symm (trajMap w φ u) = trajMap w φ (φ.symm u)`. -/
@[simp, grind =]
theorem weightedShift_symm_trajMap [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (φ : α ≃ α) (u : α) :
    weightedShift.symm (trajMap w φ u) = trajMap w φ (φ.symm u) := by
  ext n
  change weightedShift.symm (trajMap w φ u) n = trajMap w φ (φ.symm u) n
  simp [sub_eq_add_neg, zpow_add]

/-- Forward and backward shift invariance of `trajSpace w φ`. -/
theorem weightedShift_image_trajSpace [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (φ : α ≃ α) :
    weightedShift '' trajSpace w φ = trajSpace w φ := by
  ext ω
  simp only [mem_image, mem_trajSpace_iff]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨trajMap w φ (φ.symm u), ⟨φ.symm u, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨φ u, (weightedShift_trajMap φ u).symm⟩
  · rw [weightedShift_trajMap, φ.apply_symm_apply, hu]

private lemma dist_perm_zpow_le [PseudoMetricSpace α] (φ : α ≃ α) {C : ℝ} (hC0 : 0 ≤ C)
    (hfwd : ∀ u v : α, dist (φ u) (φ v) ≤ C * dist u v)
    (hbwd : ∀ u v : α, dist (φ.symm u) (φ.symm v) ≤ C * dist u v)
    (n : ℤ) (u v : α) :
    dist ((φ ^ n) u) ((φ ^ n) v) ≤ C ^ n.natAbs * dist u v := by
  have hpos : ∀ k : ℕ, ∀ u v : α, dist ((φ ^ (k : ℤ)) u) ((φ ^ (k : ℤ)) v) ≤ C ^ k * dist u v := by
    intro k
    induction k with
    | zero => intro u v; simp
    | succ k ih =>
      intro u v
      have hz : ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) := by omega
      rw [hz, zpow_add, Equiv.Perm.mul_apply, zpow_one, pow_succ']
      calc dist (φ ((φ ^ (k : ℤ)) u)) (φ ((φ ^ (k : ℤ)) v))
        _ ≤ C * dist ((φ ^ (k : ℤ)) u) ((φ ^ (k : ℤ)) v) := hfwd _ _
        _ ≤ C * (C ^ k * dist u v) := mul_le_mul_of_nonneg_left (ih u v) hC0
        _ = C * C ^ k * dist u v := (mul_assoc _ _ _).symm
  have hneg : ∀ k : ℕ, ∀ u v : α,
      dist ((φ ^ (-(k : ℤ))) u) ((φ ^ (-(k : ℤ))) v) ≤ C ^ k * dist u v := by
    intro k
    induction k with
    | zero => intro u v; simp
    | succ k ih =>
      intro u v
      have hz : -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) := by omega
      rw [hz, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, Equiv.Perm.inv_def, pow_succ']
      calc dist (φ.symm ((φ ^ (-(k : ℤ))) u)) (φ.symm ((φ ^ (-(k : ℤ))) v))
        _ ≤ C * dist ((φ ^ (-(k : ℤ))) u) ((φ ^ (-(k : ℤ))) v) := hbwd _ _
        _ ≤ C * (C ^ k * dist u v) := mul_le_mul_of_nonneg_left (ih u v) hC0
        _ = C * C ^ k * dist u v := (mul_assoc _ _ _).symm
  cases n with
  | ofNat k => simpa using hpos k u v
  | negSucc k =>
    have hns : (Int.negSucc k).natAbs = k + 1 := rfl
    rw [hns]
    exact hneg (k + 1) u v

/-- Global `((w 0)⁻¹, B)`-bi-Lipschitzness of `trajMap w φ : α → WeightedSeq w α` when `φ` and
`φ.symm` are `C`-Lipschitz and `w k * C ^ k ≤ B`. -/
theorem biLipschitzWith_trajMap [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (φ : α ≃ α) {C B : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B)
    (hfwd : ∀ u v : α, dist (φ u) (φ v) ≤ C * dist u v)
    (hbwd : ∀ u v : α, dist (φ.symm u) (φ.symm v) ≤ C * dist u v)
    (hwC : ∀ k : ℕ, w k * C ^ k ≤ B) :
    BiLipschitzWith ⟨(w 0)⁻¹, inv_nonneg.mpr (IsSeqWeight.nonneg 0)⟩ ⟨B, hB0⟩
      (trajMap w φ) := by
  refine ⟨AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_,
    LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · have h0 := mul_dist_apply_le_dist (trajMap w φ u) (trajMap w φ v) 0
    simp only [Int.natAbs_zero, trajMap_apply, zpow_zero, Equiv.Perm.one_apply] at h0
    exact (le_inv_mul_iff₀ (IsSeqWeight.pos 0)).mpr h0
  · refine dist_weightedSeq_le_iff.mpr fun n ↦ ?_
    calc w n.natAbs * dist (trajMap w φ u n) (trajMap w φ v n)
      _ = w n.natAbs * dist ((φ ^ n) u) ((φ ^ n) v) := rfl
      _ ≤ w n.natAbs * (C ^ n.natAbs * dist u v) :=
          mul_le_mul_of_nonneg_left (dist_perm_zpow_le φ hC0 hfwd hbwd n u v)
            (IsSeqWeight.nonneg n.natAbs)
      _ = (w n.natAbs * C ^ n.natAbs) * dist u v := (mul_assoc _ _ _).symm
      _ ≤ B * dist u v := mul_le_mul_of_nonneg_right (hwC n.natAbs) dist_nonneg

/-- Exact `Metric.upperBoxDim` equality between `trajSpace w φ` and `univ : Set α`. -/
theorem upperBoxDim_trajSpace_eq [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (φ : α ≃ α) {C B : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B)
    (hfwd : ∀ u v : α, dist (φ u) (φ v) ≤ C * dist u v)
    (hbwd : ∀ u v : α, dist (φ.symm u) (φ.symm v) ≤ C * dist u v)
    (hwC : ∀ k : ℕ, w k * C ^ k ≤ B) :
    Metric.upperBoxDim (trajSpace w φ) = Metric.upperBoxDim (univ : Set α) := by
  have hbi :=
    (biLipschitzWith_trajMap (w := w) φ hC0 hB0 hfwd hbwd hwC).biLipschitzOnWith (s := univ)
  simpa [trajSpace, image_univ] using hbi.upperBoxDim_image

/-- Exact `Metric.eUpperBoxDim` equality between `trajSpace w φ` and `univ : Set α` on any compact
(or totally bounded) metric space `α`. -/
theorem eUpperBoxDim_trajSpace_eq [PseudoMetricSpace α] [CompactSpace α] [IsSeqWeight w]
    (φ : α ≃ α) {C B : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B)
    (hfwd : ∀ u v : α, dist (φ u) (φ v) ≤ C * dist u v)
    (hbwd : ∀ u v : α, dist (φ.symm u) (φ.symm v) ≤ C * dist u v)
    (hwC : ∀ k : ℕ, w k * C ^ k ≤ B) :
    Metric.eUpperBoxDim (trajSpace w φ) = Metric.eUpperBoxDim (univ : Set α) := by
  have hbi :=
    (biLipschitzWith_trajMap (w := w) φ hC0 hB0 hfwd hbwd hwC).biLipschitzOnWith (s := univ)
  simpa [trajSpace, image_univ] using hbi.eUpperBoxDim_image isCompact_univ.totallyBounded

/-- Exact `Metric.realUpperBoxDim` equality between `trajSpace w φ` and `univ : Set α` on any
compact metric space `α`. -/
theorem realUpperBoxDim_trajSpace_eq [PseudoMetricSpace α] [CompactSpace α] [IsSeqWeight w]
    (φ : α ≃ α) {C B : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B)
    (hfwd : ∀ u v : α, dist (φ u) (φ v) ≤ C * dist u v)
    (hbwd : ∀ u v : α, dist (φ.symm u) (φ.symm v) ≤ C * dist u v)
    (hwC : ∀ k : ℕ, w k * C ^ k ≤ B) :
    Metric.realUpperBoxDim (trajSpace w φ) = Metric.realUpperBoxDim (univ : Set α) := by
  have hbi :=
    (biLipschitzWith_trajMap (w := w) φ hC0 hB0 hfwd hbwd hwC).biLipschitzOnWith (s := univ)
  simpa [trajSpace, image_univ] using hbi.realUpperBoxDim_image isCompact_univ.totallyBounded

/-- Geometric weight helper: for `C ≥ 1`, `geomWeight ((C + 1)⁻¹)` satisfies `IsSeqWeight` and
`geomWeight ((C + 1)⁻¹) k * C ^ k ≤ 1`. -/
theorem geomWeight_inv_add_one_mul_pow_le {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    geomWeight (C + 1)⁻¹ k * C ^ k ≤ 1 := by
  have hC1 : 0 < C + 1 := by linarith
  rw [geomWeight_apply, pow_succ', inv_pow]
  have hle : C ^ k ≤ (C + 1) ^ k := pow_le_pow_left₀ hC (by linarith) k
  calc (C + 1)⁻¹ * ((C + 1) ^ k)⁻¹ * C ^ k
    _ ≤ (C + 1)⁻¹ * ((C + 1) ^ k)⁻¹ * (C + 1) ^ k := by gcongr
    _ = (C + 1)⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_pos hC1 k).ne', mul_one]
    _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)

end TrajectorySpace

/-! ### Backward-Lipschitz and Hölder Box-Counting Dimension Bounds -/

section EchoStateDimensionBounds

variable {Ω F : Type*} [PseudoMetricSpace Ω] [PseudoMetricSpace F]

private lemma dist_echoState_step_bound {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F}
    {𝒱 : Set Ω} {H : Ω → F} {D μ C_n : ℝ} {n : ℕ}
    (hD : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, dist (H ω₁) (H ω₂) ≤ D)
    (hμ0 : 0 ≤ μ)
    (hinv : ∀ ω ∈ 𝒱, (θ ^ (-(n : ℤ))) ω ∈ 𝒱)
    (hH : ∀ ω ∈ 𝒱, H ω = Φ n ((θ ^ (-(n : ℤ))) ω) (H ((θ ^ (-(n : ℤ))) ω)))
    (hcontr : ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω) x) (Φ n ((θ ^ (-(n : ℤ))) ω) y) ≤ μ ^ n * dist x y)
    (hbwd : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω₁) x) (Φ n ((θ ^ (-(n : ℤ))) ω₂) x) ≤ C_n * dist ω₁ ω₂)
    {ω₁ ω₂ : Ω} (hω₁ : ω₁ ∈ 𝒱) (hω₂ : ω₂ ∈ 𝒱) :
    dist (H ω₁) (H ω₂) ≤ μ ^ n * D + C_n * dist ω₁ ω₂ := by
  let ω₁' := (θ ^ (-(n : ℤ))) ω₁
  let ω₂' := (θ ^ (-(n : ℤ))) ω₂
  rw [hH ω₁ hω₁, hH ω₂ hω₂]
  calc dist (Φ n ω₁' (H ω₁')) (Φ n ω₂' (H ω₂'))
    _ ≤ dist (Φ n ω₁' (H ω₁')) (Φ n ω₁' (H ω₂')) +
          dist (Φ n ω₁' (H ω₂')) (Φ n ω₂' (H ω₂')) :=
        dist_triangle _ (Φ n ω₁' (H ω₂')) _
    _ ≤ μ ^ n * dist (H ω₁') (H ω₂') + C_n * dist ω₁ ω₂ :=
        add_le_add (hcontr ω₁ hω₁ _ _) (hbwd ω₁ hω₁ ω₂ hω₂ _)
    _ ≤ μ ^ n * D + C_n * dist ω₁ ω₂ := by
        gcongr
        exact hD ω₁' (hinv ω₁ hω₁) ω₂' (hinv ω₂ hω₂)

/-- **Uniform backward-Lipschitz regime (`M = 1`)**: if `H '' 𝒱` is bounded, `Φ n ((θ ^ (-n)) ω)`
is `μ ^ n`-contracting in `x` (`0 ≤ μ < 1`) and uniformly `C₀`-Lipschitz in `ω ∈ 𝒱`, then `H` is
`C₀`-Lipschitz on `𝒱`. -/
theorem lipschitzOn_of_unif_backward_lipschitz
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {𝒱 : Set Ω} {H : Ω → F}
    (hbdd : IsBounded (H '' 𝒱)) {μ C₀ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hinv : ∀ (n : ℕ), ∀ ω ∈ 𝒱, (θ ^ (-(n : ℤ))) ω ∈ 𝒱)
    (hH : ∀ (n : ℕ), ∀ ω ∈ 𝒱, H ω = Φ n ((θ ^ (-(n : ℤ))) ω) (H ((θ ^ (-(n : ℤ))) ω)))
    (hcontr : ∀ (n : ℕ), ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω) x) (Φ n ((θ ^ (-(n : ℤ))) ω) y) ≤ μ ^ n * dist x y)
    (hbwd : ∀ (n : ℕ), ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω₁) x) (Φ n ((θ ^ (-(n : ℤ))) ω₂) x) ≤ C₀ * dist ω₁ ω₂)
    {ω₁ ω₂ : Ω} (hω₁ : ω₁ ∈ 𝒱) (hω₂ : ω₂ ∈ 𝒱) :
    dist (H ω₁) (H ω₂) ≤ C₀ * dist ω₁ ω₂ := by
  have hD : ∀ a ∈ 𝒱, ∀ b ∈ 𝒱, dist (H a) (H b) ≤ Metric.diam (H '' 𝒱) := fun a ha b hb ↦
    Metric.dist_le_diam_of_mem hbdd ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hle : ∀ n : ℕ, dist (H ω₁) (H ω₂) ≤ μ ^ n * Metric.diam (H '' 𝒱) + C₀ * dist ω₁ ω₂ :=
    fun n ↦ dist_echoState_step_bound hD hμ0 (hinv n) (hH n) (hcontr n) (hbwd n) hω₁ hω₂
  have htend : Tendsto (fun n : ℕ ↦ μ ^ n * Metric.diam (H '' 𝒱) + C₀ * dist ω₁ ω₂)
      atTop (𝓝 (C₀ * dist ω₁ ω₂)) := by
    have h0 : Tendsto (fun n : ℕ ↦ μ ^ n * Metric.diam (H '' 𝒱)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const (Metric.diam (H '' 𝒱))
    simpa using h0.add_const (C₀ * dist ω₁ ω₂)
  exact ge_of_tendsto htend (Eventually.of_forall hle)

/-- **Uniform backward-Lipschitz box-counting dimension bound (`M = 1`)**: under uniform backward
Lipschitzness (`C₀ ≥ 0`) and `μ`-contraction (`0 ≤ μ < 1`), `realUpperBoxDim (H '' 𝒱) ≤
realUpperBoxDim 𝒱`. -/
theorem realUpperBoxDim_echoStateImage_le_of_unif
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {𝒱 : Set Ω} {H : Ω → F}
    (hbdd : IsBounded (H '' 𝒱)) {μ C₀ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hC₀ : 0 ≤ C₀)
    (hinv : ∀ (n : ℕ), ∀ ω ∈ 𝒱, (θ ^ (-(n : ℤ))) ω ∈ 𝒱)
    (hH : ∀ (n : ℕ), ∀ ω ∈ 𝒱, H ω = Φ n ((θ ^ (-(n : ℤ))) ω) (H ((θ ^ (-(n : ℤ))) ω)))
    (hcontr : ∀ (n : ℕ), ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω) x) (Φ n ((θ ^ (-(n : ℤ))) ω) y) ≤ μ ^ n * dist x y)
    (hbwd : ∀ (n : ℕ), ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω₁) x) (Φ n ((θ ^ (-(n : ℤ))) ω₂) x) ≤ C₀ * dist ω₁ ω₂)
    (h𝒱 : Metric.HasFiniteUpperBoxDim 𝒱) :
    Metric.realUpperBoxDim (H '' 𝒱) ≤ Metric.realUpperBoxDim 𝒱 := by
  have hlip : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, dist (H ω₁) (H ω₂) ≤ C₀ * dist ω₁ ω₂ ^ (1 : ℝ) := by
    intro ω₁ hω₁ ω₂ hω₂
    rw [Real.rpow_one]
    exact lipschitzOn_of_unif_backward_lipschitz hbdd hμ0 hμ1 hinv hH hcontr hbwd hω₁ hω₂
  simpa using Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow hC₀ zero_lt_one hlip h𝒱

/-- **Contraction-dominated backward expansion (`μ * M < 1`)**: when one-step contraction `μ`
dominates the backward shift Lipschitz constant `M` (`μ * M < 1`), geometric series summation makes
`H` `(C₁ / (1 - μ * M))`-Lipschitz on `𝒱`. -/
theorem lipschitzOn_of_contraction_mul_lt_one
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {𝒱 : Set Ω} {H : Ω → F}
    (hbdd : IsBounded (H '' 𝒱)) {μ M C₁ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (_hM0 : 0 ≤ M) (hμM : μ * M < 1) (hC₁ : 0 ≤ C₁)
    (hinv : ∀ ω ∈ 𝒱, θ.symm ω ∈ 𝒱)
    (hH : ∀ ω ∈ 𝒱, H ω = Φ 1 (θ.symm ω) (H (θ.symm ω)))
    (hcontr : ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ 1 (θ.symm ω) x) (Φ 1 (θ.symm ω) y) ≤ μ * dist x y)
    (hbwd : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ 1 (θ.symm ω₁) x) (Φ 1 (θ.symm ω₂) x) ≤ C₁ * dist ω₁ ω₂)
    (hθ_lip : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, dist (θ.symm ω₁) (θ.symm ω₂) ≤ M * dist ω₁ ω₂)
    {ω₁ ω₂ : Ω} (hω₁ : ω₁ ∈ 𝒱) (hω₂ : ω₂ ∈ 𝒱) :
    dist (H ω₁) (H ω₂) ≤ (C₁ / (1 - μ * M)) * dist ω₁ ω₂ := by
  let D : ℝ := Metric.diam (H '' 𝒱)
  have hD : ∀ a ∈ 𝒱, ∀ b ∈ 𝒱, dist (H a) (H b) ≤ D := fun a ha b hb ↦
    Metric.dist_le_diam_of_mem hbdd ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have h1_sub_pos : 0 < 1 - μ * M := sub_pos.mpr hμM
  have hstep : ∀ a ∈ 𝒱, ∀ b ∈ 𝒱,
      dist (H a) (H b) ≤ μ * dist (H (θ.symm a)) (H (θ.symm b)) + C₁ * dist a b := by
    intro a ha b hb
    rw [hH a ha, hH b hb]
    calc dist (Φ 1 (θ.symm a) (H (θ.symm a))) (Φ 1 (θ.symm b) (H (θ.symm b)))
      _ ≤ dist (Φ 1 (θ.symm a) (H (θ.symm a))) (Φ 1 (θ.symm a) (H (θ.symm b))) +
            dist (Φ 1 (θ.symm a) (H (θ.symm b))) (Φ 1 (θ.symm b) (H (θ.symm b))) :=
          dist_triangle _ _ _
      _ ≤ μ * dist (H (θ.symm a)) (H (θ.symm b)) + C₁ * dist a b :=
          add_le_add (hcontr a ha _ _) (hbwd a ha b hb _)
  have hiter : ∀ (n : ℕ), ∀ a ∈ 𝒱, ∀ b ∈ 𝒱,
      dist (H a) (H b) ≤ μ ^ n * D + (C₁ / (1 - μ * M)) * dist a b := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb
      rw [pow_zero, one_mul]
      exact (hD a ha b hb).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hC₁ h1_sub_pos.le) dist_nonneg))
    | succ n ih =>
      intro a ha b hb
      have ha' := hinv a ha
      have hb' := hinv b hb
      calc dist (H a) (H b)
        _ ≤ μ * dist (H (θ.symm a)) (H (θ.symm b)) + C₁ * dist a b := hstep a ha b hb
        _ ≤ μ * (μ ^ n * D + (C₁ / (1 - μ * M)) * dist (θ.symm a) (θ.symm b)) +
              C₁ * dist a b := by
            gcongr
            exact ih (θ.symm a) ha' (θ.symm b) hb'
        _ ≤ μ * (μ ^ n * D + (C₁ / (1 - μ * M)) * (M * dist a b)) + C₁ * dist a b := by
            gcongr
            exact hθ_lip a ha b hb
        _ = μ ^ (n + 1) * D + (C₁ * ((μ * M) / (1 - μ * M) + 1)) * dist a b := by
            rw [pow_succ']
            ring
        _ = μ ^ (n + 1) * D + (C₁ / (1 - μ * M)) * dist a b := by
            have hfrac : (μ * M) / (1 - μ * M) + 1 = 1 / (1 - μ * M) := by
              field_simp [h1_sub_pos.ne']
              ring
            rw [hfrac]
            ring
  have htend : Tendsto (fun n : ℕ ↦ μ ^ n * D + (C₁ / (1 - μ * M)) * dist ω₁ ω₂)
      atTop (𝓝 ((C₁ / (1 - μ * M)) * dist ω₁ ω₂)) := by
    have h0 : Tendsto (fun n : ℕ ↦ μ ^ n * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const D
    simpa using h0.add_const ((C₁ / (1 - μ * M)) * dist ω₁ ω₂)
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hiter n ω₁ hω₁ ω₂ hω₂)

/-- **Contraction-dominated box-counting dimension bound (`μ * M < 1`)**: when `μ * M < 1`,
`realUpperBoxDim (H '' 𝒱) ≤ realUpperBoxDim 𝒱`. -/
theorem realUpperBoxDim_echoStateImage_le_of_mul_lt_one
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {𝒱 : Set Ω} {H : Ω → F}
    (hbdd : IsBounded (H '' 𝒱)) {μ M C₁ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hM0 : 0 ≤ M) (hμM : μ * M < 1) (hC₁ : 0 ≤ C₁)
    (hinv : ∀ ω ∈ 𝒱, θ.symm ω ∈ 𝒱)
    (hH : ∀ ω ∈ 𝒱, H ω = Φ 1 (θ.symm ω) (H (θ.symm ω)))
    (hcontr : ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ 1 (θ.symm ω) x) (Φ 1 (θ.symm ω) y) ≤ μ * dist x y)
    (hbwd : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ 1 (θ.symm ω₁) x) (Φ 1 (θ.symm ω₂) x) ≤ C₁ * dist ω₁ ω₂)
    (hθ_lip : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, dist (θ.symm ω₁) (θ.symm ω₂) ≤ M * dist ω₁ ω₂)
    (h𝒱 : Metric.HasFiniteUpperBoxDim 𝒱) :
    Metric.realUpperBoxDim (H '' 𝒱) ≤ Metric.realUpperBoxDim 𝒱 := by
  have hL : 0 ≤ C₁ / (1 - μ * M) := div_nonneg hC₁ (sub_pos.mpr hμM).le
  have hlip : ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱,
      dist (H ω₁) (H ω₂) ≤ (C₁ / (1 - μ * M)) * dist ω₁ ω₂ ^ (1 : ℝ) := by
    intro ω₁ hω₁ ω₂ hω₂
    rw [Real.rpow_one]
    exact lipschitzOn_of_contraction_mul_lt_one hbdd hμ0 hμ1 hM0 hμM hC₁
      hinv hH hcontr hbwd hθ_lip hω₁ hω₂
  simpa using Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow hL zero_lt_one hlip h𝒱

/-- **General exponential backward-Lipschitz Hölder estimate (`M ≥ 1`, `0 < μ < 1`)**: under
`n`-step contraction `μ ^ n` and backward Lipschitz growth `C₀ * M ^ n`, `H` is `α`-Hölder on `𝒱`
with exponent `α = (-Real.log μ) / (Real.log M - Real.log μ) ∈ (0, 1]`. -/
theorem exists_holder_of_backward_lipschitz
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {𝒱 : Set Ω} {H : Ω → F}
    (hbdd : IsBounded (H '' 𝒱)) {μ M C₀ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM1 : 1 ≤ M) (hC₀ : 0 ≤ C₀)
    (hinv : ∀ (n : ℕ), ∀ ω ∈ 𝒱, (θ ^ (-(n : ℤ))) ω ∈ 𝒱)
    (hH : ∀ (n : ℕ), ∀ ω ∈ 𝒱, H ω = Φ n ((θ ^ (-(n : ℤ))) ω) (H ((θ ^ (-(n : ℤ))) ω)))
    (hcontr : ∀ (n : ℕ), ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω) x) (Φ n ((θ ^ (-(n : ℤ))) ω) y) ≤ μ ^ n * dist x y)
    (hbwd : ∀ (n : ℕ), ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω₁) x) (Φ n ((θ ^ (-(n : ℤ))) ω₂) x) ≤
        C₀ * M ^ n * dist ω₁ ω₂) :
    ∃ L ≥ 0, ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱,
      dist (H ω₁) (H ω₂) ≤ L * dist ω₁ ω₂ ^ ((-Real.log μ) / (Real.log M - Real.log μ)) := by
  set α : ℝ := (-Real.log μ) / (Real.log M - Real.log μ)
  have hnlog_μ : 0 < -Real.log μ := neg_pos.mpr (Real.log_neg hμ0 hμ1)
  have hlog_M : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hdenom_pos : 0 < Real.log M - Real.log μ := by linarith
  have hα_pos : 0 < α := div_pos hnlog_μ hdenom_pos
  rcases eq_or_lt_of_le hM1 with rfl | hM_gt
  · have hα1 : α = 1 := by
      simp [α, Real.log_one, div_self hnlog_μ.ne']
    refine ⟨C₀, hC₀, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
    rw [hα1, Real.rpow_one]
    exact lipschitzOn_of_unif_backward_lipschitz hbdd hμ0.le hμ1 hinv hH hcontr
      (fun n a ha b hb x ↦ by simpa using hbwd n a ha b hb x) hω₁ hω₂
  · let D' : ℝ := max (Metric.diam (H '' 𝒱)) 1
    let C' : ℝ := max C₀ 1
    have hD'_pos : 0 < D' := zero_lt_one.trans_le (le_max_right _ _)
    have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
    have hD_le : ∀ a ∈ 𝒱, ∀ b ∈ 𝒱, dist (H a) (H b) ≤ D' := fun a ha b hb ↦
      (Metric.dist_le_diam_of_mem hbdd ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩).trans (le_max_left _ _)
    let L : ℝ := (μ⁻¹ + 1) * D' * (C' / D') ^ α
    have hL_nonneg : 0 ≤ L := by positivity
    refine ⟨L, hL_nonneg, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
    have hstep_n : ∀ n : ℕ, dist (H ω₁) (H ω₂) ≤ μ ^ n * D' + C' * M ^ n * dist ω₁ ω₂ :=
      fun n ↦ dist_echoState_step_bound hD_le hμ0.le (hinv n) (hH n) (hcontr n)
        (fun a ha b hb x ↦ (hbwd n a ha b hb x).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
              (pow_nonneg (zero_le_one.trans hM_gt.le) n))
            dist_nonneg)) hω₁ hω₂
    set d : ℝ := dist ω₁ ω₂
    have hd_nonneg : 0 ≤ d := dist_nonneg
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have hle0 : ∀ n : ℕ, dist (H ω₁) (H ω₂) ≤ μ ^ n * D' := fun n ↦ by
        simpa [← hd0] using hstep_n n
      have htend0 : Tendsto (fun n : ℕ ↦ μ ^ n * D') atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).mul_const D'
      have hH0 : dist (H ω₁) (H ω₂) ≤ 0 := ge_of_tendsto htend0 (Eventually.of_forall hle0)
      rw [← hd0, Real.zero_rpow hα_pos.ne', mul_zero]
      exact hH0
    · by_cases hd_big : D' / C' ≤ d
      · have h1 : 1 ≤ (C' / D') * d := by
          have h : D' ≤ d * C' := (div_le_iff₀ hC'_pos).mp hd_big
          have h' : 1 ≤ (C' * d) / D' := (le_div_iff₀ hD'_pos).mpr (by linarith [mul_comm d C'])
          simpa [div_mul_eq_mul_div] using h'
        have hrpow : 1 ≤ ((C' / D') * d) ^ α := Real.one_le_rpow h1 hα_pos.le
        have hmul_rpow : ((C' / D') * d) ^ α = (C' / D') ^ α * d ^ α :=
          Real.mul_rpow (div_nonneg hC'_pos.le hD'_pos.le) hd_pos.le
        have hinv_ge : 1 ≤ μ⁻¹ + 1 := by
          have : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
          linarith
        calc dist (H ω₁) (H ω₂)
          _ ≤ D' := hD_le ω₁ hω₁ ω₂ hω₂
          _ ≤ D' * ((C' / D') * d) ^ α := le_mul_of_one_le_right hD'_pos.le hrpow
          _ = 1 * (D' * (C' / D') ^ α * d ^ α) := by rw [hmul_rpow]; ring
          _ ≤ (μ⁻¹ + 1) * (D' * (C' / D') ^ α * d ^ α) :=
              mul_le_mul_of_nonneg_right hinv_ge (by positivity)
          _ = L * d ^ α := by dsimp [L]; ring
      · push Not at hd_big
        have hratio_gt : 1 < D' / (C' * d) := by
          rw [one_lt_div (mul_pos hC'_pos hd_pos), mul_comm C' d]
          exact (lt_div_iff₀ hC'_pos).mp hd_big
        let t : ℝ := Real.log (D' / (C' * d)) / (Real.log M - Real.log μ)
        have ht_pos : 0 < t := div_pos (Real.log_pos hratio_gt) hdenom_pos
        let n : ℕ := ⌊t⌋₊
        have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht_pos.le
        have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
        have hμ_pow : μ ^ n ≤ μ⁻¹ * μ ^ t := by
          have h1 : μ ^ ((n : ℝ) + 1) ≤ μ ^ t :=
            Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le ht_lt.le
          have h2 : μ ^ ((n : ℝ) + 1) = μ ^ n * μ := by
            rw [Real.rpow_add hμ0, Real.rpow_natCast, Real.rpow_one]
          rw [h2] at h1
          exact (le_inv_mul_iff₀ hμ0).mpr (by linarith)
        have hM_pow : M ^ n ≤ M ^ t := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hM_gt.le hn_le
        have hμ_t : μ ^ t = ((C' / D') * d) ^ α := by
          have hpos_cd : 0 < (C' / D') * d := by positivity
          rw [Real.rpow_def_of_pos hμ0, Real.rpow_def_of_pos hpos_cd]
          congr 1
          have hlog_inv : Real.log ((C' / D') * d) = -Real.log (D' / (C' * d)) := by
            have heq : (C' / D') * d = (D' / (C' * d))⁻¹ := by
              field_simp [hC'_pos.ne', hD'_pos.ne', hd_pos.ne']
            rw [heq, Real.log_inv]
          rw [hlog_inv]
          dsimp [t, α]
          ring
        have hM_t : C' * M ^ t * d = D' * μ ^ t := by
          have hR_pos : 0 < M / μ := div_pos (zero_lt_one.trans hM_gt) hμ0
          have hRt : (M / μ) ^ t = D' / (C' * d) := by
            rw [Real.rpow_def_of_pos hR_pos, Real.log_div (zero_lt_one.trans hM_gt).ne' hμ0.ne']
            dsimp [t]
            rw [mul_div_cancel₀ _ hdenom_pos.ne',
              Real.exp_log (div_pos hD'_pos (mul_pos hC'_pos hd_pos))]
          have hdiv_rpow : (M / μ) ^ t = M ^ t / μ ^ t :=
            Real.div_rpow (zero_lt_one.trans hM_gt).le hμ0.le t
          rw [hdiv_rpow] at hRt
          have hμt_pos : 0 < μ ^ t := Real.rpow_pos_of_pos hμ0 t
          have h1 := (div_eq_div_iff hμt_pos.ne' (mul_pos hC'_pos hd_pos).ne').mp hRt
          linarith
        have hmul_rpow : ((C' / D') * d) ^ α = (C' / D') ^ α * d ^ α :=
          Real.mul_rpow (div_nonneg hC'_pos.le hD'_pos.le) hd_pos.le
        calc dist (H ω₁) (H ω₂)
          _ ≤ μ ^ n * D' + C' * M ^ n * d := hstep_n n
          _ ≤ (μ⁻¹ * μ ^ t) * D' + C' * M ^ t * d := by gcongr
          _ = (μ⁻¹ * μ ^ t) * D' + D' * μ ^ t := by rw [hM_t]
          _ = (μ⁻¹ + 1) * D' * μ ^ t := by ring
          _ = L * d ^ α := by rw [hμ_t, hmul_rpow]; dsimp [L]; ring

/-- **General echo-state upper box-counting dimension bound (`M ≥ 1`, `0 < μ < 1`)**:
`realUpperBoxDim (H '' 𝒱) ≤ (1 + Real.log M / (-Real.log μ)) * realUpperBoxDim 𝒱` and
`HasFiniteUpperBoxDim (H '' 𝒱)` whenever `HasFiniteUpperBoxDim 𝒱`. -/
theorem realUpperBoxDim_echoStateImage_le
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {𝒱 : Set Ω} {H : Ω → F}
    (hbdd : IsBounded (H '' 𝒱)) {μ M C₀ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM1 : 1 ≤ M) (hC₀ : 0 ≤ C₀)
    (hinv : ∀ (n : ℕ), ∀ ω ∈ 𝒱, (θ ^ (-(n : ℤ))) ω ∈ 𝒱)
    (hH : ∀ (n : ℕ), ∀ ω ∈ 𝒱, H ω = Φ n ((θ ^ (-(n : ℤ))) ω) (H ((θ ^ (-(n : ℤ))) ω)))
    (hcontr : ∀ (n : ℕ), ∀ ω ∈ 𝒱, ∀ x y : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω) x) (Φ n ((θ ^ (-(n : ℤ))) ω) y) ≤ μ ^ n * dist x y)
    (hbwd : ∀ (n : ℕ), ∀ ω₁ ∈ 𝒱, ∀ ω₂ ∈ 𝒱, ∀ x : F,
      dist (Φ n ((θ ^ (-(n : ℤ))) ω₁) x) (Φ n ((θ ^ (-(n : ℤ))) ω₂) x) ≤
        C₀ * M ^ n * dist ω₁ ω₂)
    (h𝒱 : Metric.HasFiniteUpperBoxDim 𝒱) :
    Metric.HasFiniteUpperBoxDim (H '' 𝒱) ∧
      Metric.realUpperBoxDim (H '' 𝒱) ≤
        (1 + Real.log M / (-Real.log μ)) * Metric.realUpperBoxDim 𝒱 := by
  obtain ⟨L, hL0, hholder⟩ :=
    exists_holder_of_backward_lipschitz hbdd hμ0 hμ1 hM1 hC₀ hinv hH hcontr hbwd
  set α : ℝ := (-Real.log μ) / (Real.log M - Real.log μ)
  have hnlog_μ : 0 < -Real.log μ := neg_pos.mpr (Real.log_neg hμ0 hμ1)
  have hdenom_pos : 0 < Real.log M - Real.log μ := by linarith [Real.log_nonneg hM1]
  have hα_pos : 0 < α := div_pos hnlog_μ hdenom_pos
  have hα_inv : α⁻¹ = 1 + Real.log M / (-Real.log μ) := by
    dsimp [α]
    rw [inv_div]
    have hlog_ne : Real.log μ ≠ 0 := (Real.log_neg hμ0 hμ1).ne
    field_simp [hnlog_μ.ne', hlog_ne]
    ring
  refine ⟨h𝒱.image_of_dist_le_mul_rpow hL0 hα_pos hholder, ?_⟩
  rw [← hα_inv]
  exact Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow hL0 hα_pos hholder h𝒱

end EchoStateDimensionBounds

/-! ### Positive-Dimensional Trajectory Witness and Non-Uniform Sharpness Counterexample -/

section WitnessesAndSharpness

/-- Compact unit interval `Icc (0 : ℝ) 1` used as canonical `1`-dimensional state and input
space. -/
abbrev UnitIntervalSub := Icc (0 : ℝ) 1

/-- Smooth `1/2`-contracting affine reservoir map `g(u, x) = (u + x) / 2` on `[0, 1]`. -/
@[expose] noncomputable def unitAffineStep (u x : UnitIntervalSub) : UnitIntervalSub :=
  ⟨(u.1 + x.1) / 2, ⟨by linarith [u.2.1, x.2.1], by linarith [u.2.2, x.2.2]⟩⟩

/-- Pointwise real value of `PaperLib.Dynamics.SkewProduct.unitAffineStep`. -/
@[simp, grind =]
lemma coe_unitAffineStep (u x : UnitIntervalSub) :
    (unitAffineStep u x : ℝ) = (u.1 + x.1) / 2 := rfl

/-- Joint continuity of `uncurry unitAffineStep`. -/
theorem continuous_uncurry_unitAffineStep :
    Continuous (uncurry unitAffineStep) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).div_const 2

/-- Uniform `1 / 2`-contraction of `unitAffineStep` in its state argument. -/
theorem dist_unitAffineStep_le (u x y : UnitIntervalSub) :
    dist (unitAffineStep u x) (unitAffineStep u y) ≤ (1 / 2 : ℝ≥0) * dist x y := by
  change |(u.1 + x.1) / 2 - (u.1 + y.1) / 2| ≤ (1 / 2 : ℝ) * |x.1 - y.1|
  have h : (u.1 + x.1) / 2 - (u.1 + y.1) / 2 = (1 / 2 : ℝ) * (x.1 - y.1) := by ring
  rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma realUpperBoxDim_univ_unitIntervalSub :
    Metric.realUpperBoxDim (univ : Set UnitIntervalSub) = 1 := by
  have hiso : Isometry (Subtype.val : UnitIntervalSub → ℝ) := fun _ _ ↦ rfl
  have hbi : BiLipschitzOnWith 1 1 (Subtype.val : UnitIntervalSub → ℝ) univ :=
    hiso.biLipschitzOnWith
  have himg : (Subtype.val : UnitIntervalSub → ℝ) '' univ = Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [← hbi.realUpperBoxDim_image isCompact_univ.totallyBounded, himg]
  exact Metric.realUpperBoxDim_Icc zero_lt_one

/-- Canonical continuous echo-state map on `WeightedSeq w UnitIntervalSub` associated to
`unitAffineStep` and readout `π₀ ω = ω 0`. -/
@[expose] noncomputable def unitAffineEchoStateMap (w : ℕ → ℝ) [IsSeqWeight w] :
    C(WeightedSeq w UnitIntervalSub, UnitIntervalSub) :=
  echoStateMap (weightedShift (w := w) (α := UnitIntervalSub))
    (continuous_cocycleStep_one weightedShift (continuous_eval_weightedSeq 0)
      continuous_uncurry_unitAffineStep)
    (μ := (1 / 2 : ℝ≥0)) (by norm_num)
    (fun ω x y ↦ dist_unitAffineStep_le (ω 1) x y)

/-- Pointwise fixed-point recurrence for `PaperLib.Dynamics.SkewProduct.unitAffineEchoStateMap`. -/
theorem coe_unitAffineEchoStateMap_apply {w : ℕ → ℝ} [IsSeqWeight w]
    (ω : WeightedSeq w UnitIntervalSub) :
    (unitAffineEchoStateMap w ω : ℝ) =
      ((ω 1 : ℝ) + (unitAffineEchoStateMap w (weightedShift.symm ω) : ℝ)) / 2 := by
  have h := echoStateMap_apply (weightedShift (w := w) (α := UnitIntervalSub))
    (continuous_cocycleStep_one weightedShift (continuous_eval_weightedSeq 0)
      continuous_uncurry_unitAffineStep)
    (μ := (1 / 2 : ℝ≥0)) (by norm_num)
    (fun ω x y ↦ dist_unitAffineStep_le (ω 1) x y) ω
  have hval := congrArg Subtype.val h
  simpa [unitAffineEchoStateMap] using hval

/-- **Concrete positive-dimensional witness**: on `U = [0, 1]` with `φ = id`, dyadic weight
`geomWeight (1 / 2)`, and `g(u, x) = (u + x) / 2`, both `trajSpace` and its echo-state image have
upper box-counting dimension equal to `1`. -/
theorem realUpperBoxDim_echoStateImage_trajSpace_unitInterval :
    Metric.realUpperBoxDim (trajSpace (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub)) = 1 ∧
      Metric.realUpperBoxDim
        (unitAffineEchoStateMap (geomWeight (1 / 2)) ''
          trajSpace (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub)) = 1 := by
  have htraj_dim :
      Metric.realUpperBoxDim (trajSpace (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub)) = 1 := by
    have heq := realUpperBoxDim_trajSpace_eq (w := geomWeight (1 / 2))
      (Equiv.refl UnitIntervalSub) (C := 1) (B := 1) zero_le_one zero_le_one
      (fun u v ↦ by simp) (fun u v ↦ by simp)
      (fun k ↦ by
        rw [geomWeight_apply, one_pow, mul_one]
        exact pow_le_one₀ (by norm_num) (by norm_num))
    rw [heq, realUpperBoxDim_univ_unitIntervalSub]
  have himg_eq :
      unitAffineEchoStateMap (geomWeight (1 / 2)) ''
        trajSpace (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub) = univ := by
    ext y
    simp only [mem_image, mem_trajSpace_iff, mem_univ, iff_true]
    refine ⟨trajMap (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub) y, ⟨y, rfl⟩, ?_⟩
    have hsymm : weightedShift.symm
        (trajMap (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub) y) =
        trajMap (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub) y :=
      weightedShift_symm_trajMap (Equiv.refl UnitIntervalSub) y
    have hfp := coe_unitAffineEchoStateMap_apply
      (trajMap (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub) y)
    rw [hsymm] at hfp
    have hy1 : (trajMap (geomWeight (1 / 2)) (Equiv.refl UnitIntervalSub) y 1 : ℝ) = y.1 := rfl
    rw [hy1] at hfp
    ext
    linarith
  exact ⟨htraj_dim, by rw [himg_eq, realUpperBoxDim_univ_unitIntervalSub]⟩

/-- Weight `w_n = 1024^{-(n+1)}` (`M = 1024 > 1`) for the sharpness counterexample. -/
@[expose] noncomputable def weight1024 : ℕ → ℝ := geomWeight (1 / 1024)

@[expose] instance instIsSeqWeight1024 : IsSeqWeight weight1024 :=
  isSeqWeight_geomWeight (by norm_num) (by norm_num)

/-- Shift-invariant binary sequence subset `𝒱 = {0, 1}^ℤ` inside
`WeightedSeq weight1024 UnitIntervalSub`. -/
@[expose] def binarySeqSet : Set (WeightedSeq weight1024 UnitIntervalSub) :=
  {ω | ∀ n : ℤ, (ω n : ℝ) = 0 ∨ (ω n : ℝ) = 1}

/-- Shift invariance of `PaperLib.Dynamics.SkewProduct.binarySeqSet`. -/
theorem weightedShift_image_binarySeqSet :
    weightedShift '' binarySeqSet = binarySeqSet := by
  ext ω
  simp only [mem_image, binarySeqSet, mem_ofPred_eq]
  refine ⟨fun ⟨_, hu, hω⟩ n ↦ hω ▸ hu (n + 1), fun hω ↦ ⟨weightedShift.symm ω, fun n ↦ hω (n - 1),
    weightedShift.apply_symm_apply ω⟩⟩

/-- Under `w_n = 1024^{-(n+1)}`, the binary subshift `binarySeqSet = {0, 1}^ℤ` has finite upper
box-counting dimension at most `1 / 5`. -/
theorem realUpperBoxDim_binarySeqSet_le :
    Metric.HasFiniteUpperBoxDim binarySeqSet ∧
      Metric.realUpperBoxDim binarySeqSet ≤ 1 / 5 := by
  have hcov : ∀ r, 0 < r → r < 1 →
      ∃ m : ℕ, Metric.HasDiamCover r binarySeqSet m ∧ (m : ℝ) ≤ 2 * r ^ (-(1 / 5 : ℝ)) := by
    intro r hr0 hr1
    have hlog1024_pos : 0 < Real.log 1024 := Real.log_pos (by norm_num)
    have hnlog_r_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    let t : ℝ := -Real.log r / Real.log 1024
    have ht_pos : 0 < t := div_pos hnlog_r_pos hlog1024_pos
    let K : ℕ := ⌊t⌋₊
    have hK_le : (K : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have ht_lt : t < (K : ℝ) + 1 := Nat.lt_floor_add_one t
    let e : (Fin (2 * K + 1) → Bool) ≃ Fin (2 ^ (2 * K + 1)) :=
      Fintype.equivFinOfCardEq (by simp)
    let Ucov : Fin (2 ^ (2 * K + 1)) → Set (WeightedSeq weight1024 UnitIntervalSub) :=
      fun j ↦ {ω ∈ binarySeqSet | ∀ i : Fin (2 * K + 1),
        (ω ((i.1 : ℤ) - (K : ℤ)) : ℝ) = if e.symm j i then 1 else 0}
    refine ⟨2 ^ (2 * K + 1), ⟨Ucov, ?_, ?_⟩, ?_⟩
    · intro ω hω
      let p : Fin (2 * K + 1) → Bool := fun i ↦ decide ((ω ((i.1 : ℤ) - (K : ℤ)) : ℝ) = 1)
      refine mem_iUnion.mpr ⟨e p, hω, fun i ↦ ?_⟩
      simp only [Equiv.symm_apply_apply, p]
      rcases hω ((i.1 : ℤ) - (K : ℤ)) with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro j
      refine ⟨BoundedSpace.bounded_univ.subset (subset_univ _),
        Metric.diam_le_of_forall_dist_le hr0.le ?_⟩
      intro ω₁ hω₁ ω₂ hω₂
      refine dist_weightedSeq_le_iff.mpr fun n ↦ ?_
      by_cases hn_in : -(K : ℤ) ≤ n ∧ n ≤ (K : ℤ)
      · let i : Fin (2 * K + 1) := ⟨(n + K).toNat, by omega⟩
        have hnk_nonneg : 0 ≤ n + (K : ℤ) := by omega
        have hi_eq : (i.1 : ℤ) - (K : ℤ) = n := by
          change ((n + (K : ℤ)).toNat : ℤ) - (K : ℤ) = n
          rw [Int.toNat_of_nonneg hnk_nonneg]
          omega
        have heq_coord : ω₁ n = ω₂ n := by
          ext
          rw [← hi_eq, hω₁.2 i, hω₂.2 i]
        simp [heq_coord, hr0.le]
      · have hK1_le : K + 1 ≤ n.natAbs := by omega
        have hd_le1 : dist (ω₁ n) (ω₂ n) ≤ 1 := by
          change |(ω₁ n : ℝ) - (ω₂ n : ℝ)| ≤ 1
          rw [abs_le]
          constructor <;> linarith [(ω₁ n).2.1, (ω₁ n).2.2, (ω₂ n).2.1, (ω₂ n).2.2]
        have hw_le : weight1024 n.natAbs ≤ (1 / 1024 : ℝ) ^ (K + 1) := by
          calc weight1024 n.natAbs
            _ ≤ weight1024 (K + 1) := IsSeqWeight.antitone hK1_le
            _ = (1 / 1024 : ℝ) ^ (K + 2) := rfl
            _ = (1 / 1024 : ℝ) ^ (K + 1) * (1 / 1024 : ℝ) := by rw [pow_succ]
            _ ≤ (1 / 1024 : ℝ) ^ (K + 1) * 1 :=
                mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
            _ = (1 / 1024 : ℝ) ^ (K + 1) := mul_one _
        have hpow_lt_r : (1 / 1024 : ℝ) ^ (K + 1) < r := by
          have hlog_lt : Real.log ((1 / 1024 : ℝ) ^ (K + 1)) < Real.log r := by
            rw [Real.log_pow, one_div, Real.log_inv]
            have hmul := (div_lt_iff₀ hlog1024_pos).mp ht_lt
            push_cast
            linarith
          exact (Real.log_lt_log_iff (by positivity) hr0).mp hlog_lt
        calc weight1024 n.natAbs * dist (ω₁ n) (ω₂ n)
          _ ≤ (1 / 1024 : ℝ) ^ (K + 1) * 1 :=
              mul_le_mul hw_le hd_le1 dist_nonneg (by positivity)
          _ ≤ r := by linarith
    · have hcard : ((2 ^ (2 * K + 1) : ℕ) : ℝ) = 2 * (4 : ℝ) ^ K := by
        push_cast
        rw [pow_add, pow_one, mul_comm _ 2, pow_mul]
        norm_num
      rw [hcard]
      have h4K : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ t := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
      have h4t : (4 : ℝ) ^ t = r ^ (-(1 / 5 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hr0]
        congr 1
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4, Real.log_pow]; norm_num
        have hlog1024 : Real.log 1024 = 10 * Real.log 2 := by
          have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
          rw [h1024, Real.log_pow]; norm_num
        have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        dsimp [t]
        rw [hlog4, hlog1024]
        field_simp [hlog2_ne]
        ring
      linarith
  exact ⟨Metric.hasFiniteUpperBoxDim_of_hasDiamCover_rpow two_pos (by norm_num) zero_lt_one hcov,
    Metric.realUpperBoxDim_le_of_hasDiamCover_rpow two_pos (by norm_num) zero_lt_one hcov⟩

/-- Finite-horizon dyadic expansion identity for `unitAffineEchoStateMap w`. -/
private lemma coe_unitAffineEchoStateMap_sum_range {w : ℕ → ℝ} [IsSeqWeight w]
    (ω : WeightedSeq w UnitIntervalSub) (N : ℕ) :
    (unitAffineEchoStateMap w ω : ℝ) =
      (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (ω (1 - (k : ℤ)) : ℝ)) +
        (1 / 2 : ℝ) ^ N * (unitAffineEchoStateMap w ((weightedShift ^ (-(N : ℤ))) ω) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    set ωN := (weightedShift ^ (-(N : ℤ))) ω
    have hfp := coe_unitAffineEchoStateMap_apply ωN
    have hωN1 : (ωN 1 : ℝ) = (ω (1 - (N : ℤ)) : ℝ) := by
      simp only [ωN, weightedShift_zpow_apply]
      congr 2
    have hshift : weightedShift.symm ωN = (weightedShift ^ (-((N + 1 : ℕ) : ℤ))) ω := by
      have hexp : -((N + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(N : ℤ) := by omega
      rw [hexp, zpow_add, Homeomorph.mul_apply, zpow_neg_one]
      rfl
    rw [hωN1, hshift] at hfp
    rw [hfp, pow_succ]
    ring

private noncomputable def dyadicRem (y : ℝ) : ℕ → ℝ
  | 0 => y
  | k + 1 =>
    let r := dyadicRem y k
    2 * r - @ite ℝ ((1 / 2 : ℝ) ≤ r) (Classical.propDecidable _) 1 0

private noncomputable def dyadicBit (y : ℝ) (k : ℕ) : ℝ :=
  @ite ℝ ((1 / 2 : ℝ) ≤ dyadicRem y k) (Classical.propDecidable _) 1 0

private lemma dyadicRem_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ dyadicRem y k ∧ dyadicRem y k ≤ 1 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    dsimp [dyadicRem]
    split_ifs <;> constructor <;> linarith [ih.1, ih.2]

private lemma dyadicBit_zero_or_one (y : ℝ) (k : ℕ) : dyadicBit y k = 0 ∨ dyadicBit y k = 1 := by
  dsimp [dyadicBit]
  split_ifs <;> simp

private lemma dyadic_telescope (y : ℝ) (N : ℕ) :
    y = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * dyadicBit y k) +
      (1 / 2 : ℝ) ^ N * dyadicRem y N := by
  induction N with
  | zero => simp [dyadicRem]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : dyadicRem y (N + 1) = 2 * dyadicRem y N - dyadicBit y N := rfl
    rw [hstep]
    linear_combination ih

/-- Surjectivity of `unitAffineEchoStateMap weight1024` from `binarySeqSet` onto `[0, 1]`, yielding
`realUpperBoxDim (H '' binarySeqSet) = 1`. -/
theorem realUpperBoxDim_echoStateImage_binarySeqSet :
    unitAffineEchoStateMap weight1024 '' binarySeqSet = univ ∧
      Metric.realUpperBoxDim (unitAffineEchoStateMap weight1024 '' binarySeqSet) = 1 := by
  classical
  have hsurj : unitAffineEchoStateMap weight1024 '' binarySeqSet = univ := by
    ext y
    simp only [mem_image, mem_univ, iff_true]
    have hbit_mem : ∀ k : ℕ, dyadicBit y.1 k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
      rcases dyadicBit_zero_or_one y.1 k with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    let ω : WeightedSeq weight1024 UnitIntervalSub :=
      ⟨fun m : ℤ ↦
        if m ≤ 1 then ⟨dyadicBit y.1 (1 - m).toNat, hbit_mem (1 - m).toNat⟩
        else ⟨0, by simp⟩⟩
    have hω_bin : ω ∈ binarySeqSet := fun m ↦ by
      simp only [ω, WeightedSeq.mk_apply]
      split_ifs
      · exact dyadicBit_zero_or_one y.1 _
      · left; rfl
    refine ⟨ω, hω_bin, ?_⟩
    have hdiff_le : ∀ N : ℕ,
        |(unitAffineEchoStateMap weight1024 ω : ℝ) - y.1| ≤ (1 / 2 : ℝ) ^ N := by
      intro N
      have hH_sum := coe_unitAffineEchoStateMap_sum_range ω N
      have hsum_eq :
          (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (ω (1 - (k : ℤ)) : ℝ)) =
          ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * dyadicBit y.1 k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        have hm_le : (1 : ℤ) - (k : ℤ) ≤ 1 := by omega
        simp [ω, hm_le]
      rw [hsum_eq] at hH_sum
      set hN : ℝ := (unitAffineEchoStateMap weight1024 ((weightedShift ^ (-(N : ℤ))) ω) : ℝ)
      have hhN_mem : 0 ≤ hN ∧ hN ≤ 1 :=
        (unitAffineEchoStateMap weight1024 ((weightedShift ^ (-(N : ℤ))) ω)).2
      have hsub : (unitAffineEchoStateMap weight1024 ω : ℝ) - y.1 =
          (1 / 2 : ℝ) ^ N * (hN - dyadicRem y.1 N) := by
        linarith [hH_sum, dyadic_telescope y.1 N]
      rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) N)]
      have habs_le : |hN - dyadicRem y.1 N| ≤ 1 := by
        rw [abs_le]
        have hr := dyadicRem_mem y.2 N
        constructor <;> linarith [hhN_mem.1, hhN_mem.2, hr.1, hr.2]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) N) habs_le
    have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : |(unitAffineEchoStateMap weight1024 ω : ℝ) - y.1| ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hdiff_le)
    ext
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  exact ⟨hsurj, by rw [hsurj, realUpperBoxDim_univ_unitIntervalSub]⟩

/-- **Sharpness counterexample**: under `w_n = 1024^{-(n+1)}` (`M = 1024 > 1`) and smooth
contraction `g(u, x) = (u + x) / 2` (`μ = 1 / 2`), the compact shift-invariant set
`binarySeqSet = {0, 1}^ℤ` satisfies `realUpperBoxDim binarySeqSet ≤ 1 / 5 < 1 =
realUpperBoxDim (H '' binarySeqSet)`. -/
theorem realUpperBoxDim_binarySubshift_lt_echoStateImage :
    Metric.realUpperBoxDim binarySeqSet ≤ 1 / 5 ∧
      Metric.realUpperBoxDim (unitAffineEchoStateMap weight1024 '' binarySeqSet) = 1 ∧
      Metric.realUpperBoxDim binarySeqSet <
        Metric.realUpperBoxDim (unitAffineEchoStateMap weight1024 '' binarySeqSet) := by
  have hle := realUpperBoxDim_binarySeqSet_le.2
  have heq := realUpperBoxDim_echoStateImage_binarySeqSet.2
  exact ⟨hle, heq, by linarith⟩

end WitnessesAndSharpness

end PaperLib.Dynamics.SkewProduct
