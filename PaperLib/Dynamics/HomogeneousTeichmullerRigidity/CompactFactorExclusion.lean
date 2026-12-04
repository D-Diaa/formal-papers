module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Geometry.Lie.Subgroup.Units

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.ContinuousFunctor
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
import TauCeti.Geometry.Lie.Subgroup.Countable.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded

/-!
# Triviality of Projectively Precompact Representations Without Compact Factors

Proves that any continuous homomorphism `ρ₀ : G →ₜ* GL (Fin d) ℝ` (`0 < d`) from a closed
connected real semisimple subgroup `G ≤ GL (Fin N) ℝ` with no infinite compact normal subgroups
whose projective image is precompact is identically trivial (`∀ g : G, ρ₀ g = 1`).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator NNReal

namespace Dynamics

section CompactFactorExclusion

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

local instance finiteDimensional_glLieAlgebra (N : ℕ) :
    FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (GL (Fin N) ℝ)) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- The `unitsLieAlgebraEquiv` map sends the Lie bracket on `Lie(GL_N ℝ)` to the matrix
commutator. -/
private lemma unitsLieAlgebraEquiv_bracket {N : ℕ}
    (X Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (GL (Fin N) ℝ)) :
    unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ) ⁅X, Y⁆ =
      unitsLieAlgebraEquiv X * unitsLieAlgebraEquiv Y -
        unitsLieAlgebraEquiv Y * unitsLieAlgebraEquiv X := by
  rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)).map_lie X Y,
    TauCeti.Lie.unitsLieAlgebraLieEquiv_apply, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
  exact LieRing.of_associative_ring_bracket _ _

/-- If a matrix unit `u` equals `exp A`, then its inverse `u⁻¹` equals `exp (-A)`. -/
private lemma matrix_inv_eq_exp_neg {N : ℕ} {u : GL (Fin N) ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hu : (u : Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp A) :
    ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp (-A) := by
  have hmul : NormedSpace.exp (-A) * (u : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    rw [hu, ← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  calc ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
      = 1 * ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := (one_mul _).symm
    _ = (NormedSpace.exp (-A) * (u : Matrix (Fin N) (Fin N) ℝ)) *
          ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by rw [hmul]
    _ = NormedSpace.exp (-A) *
          ((u : Matrix (Fin N) (Fin N) ℝ) *
            ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) := mul_assoc _ _ _
    _ = NormedSpace.exp (-A) * 1 := by rw [u.mul_inv]
    _ = NormedSpace.exp (-A) := mul_one _

/-- A closed set of determinant-one norm-bounded real matrices inside `GL (Fin k) ℝ` is compact. -/
private theorem isCompact_gl_of_isClosed_det_one_bounded {k : ℕ} {S : Set (GL (Fin k) ℝ)}
    (hS_closed : IsClosed S) {R : ℝ}
    (hS_bound : ∀ u ∈ S,
      (u : Matrix (Fin k) (Fin k) ℝ).det = 1 ∧ ‖(u : Matrix (Fin k) (Fin k) ℝ)‖ ≤ R) :
    IsCompact S := by
  let T : Set (Matrix (Fin k) (Fin k) ℝ) := {A | A.det = 1 ∧ ‖A‖ ≤ R}
  have hdet_cont : Continuous fun A : Matrix (Fin k) (Fin k) ℝ ↦ A.det :=
    Continuous.matrix_det continuous_id
  have hnorm_cont : Continuous fun A : Matrix (Fin k) (Fin k) ℝ ↦ ‖A‖ := continuous_norm
  have hT_closed : IsClosed T :=
    (isClosed_eq hdet_cont continuous_const).inter (isClosed_le hnorm_cont continuous_const)
  have hT_sub : T ⊆ Metric.closedBall (0 : Matrix (Fin k) (Fin k) ℝ) R := fun A hA ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA.2
  have hT_comp : IsCompact T := (isCompact_closedBall 0 R).of_isClosed_subset hT_closed hT_sub
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT_comp
  let Φ : T → GL (Fin k) ℝ := fun A ↦
    ⟨A.1, A.1.adjugate,
      by rw [Matrix.mul_adjugate, A.2.1, one_smul],
      by rw [Matrix.adjugate_mul, A.2.1, one_smul]⟩
  have hΦ_cont : Continuous Φ := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine continuous_subtype_val.prodMk ?_
    exact MulOpposite.continuous_op.comp continuous_subtype_val.matrix_adjugate
  have hS_sub : S ⊆ Set.range Φ := fun u hu ↦
    ⟨⟨(u : Matrix (Fin k) (Fin k) ℝ), hS_bound u hu⟩, Units.ext rfl⟩
  exact (isCompact_range hΦ_cont).of_isClosed_subset hS_closed hS_sub

/-- Every continuous finite-dimensional representation of a preconnected real Lie group with
perfect Lie algebra lands in determinant-one matrices. -/
private theorem det_eq_one_of_derivedSeries_top {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [PreconnectedSpace G] {k : ℕ}
    (hperf : LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) 1 = ⊤)
    (ψ : G →ₜ* GL (Fin k) ℝ) :
    ∀ g : G, (ψ g : Matrix (Fin k) (Fin k) ℝ).det = 1 := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let dψ : LeftInvariantDerivation 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ Matrix (Fin k) (Fin k) ℝ :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin k) (Fin k) ℝ)).toLieHom.comp
      (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℝ)) ψ)
  have htrace_zero (X : LeftInvariantDerivation 𝓘(ℝ, E) G) : (dψ X).trace = 0 := by
    have hspan : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) 1).toSubmodule =
        Submodule.span ℝ {b | ∃ Y Z : LeftInvariantDerivation 𝓘(ℝ, E) G, ⁅Y, Z⁆ = b} := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule]
      exact LieAlgebra.coe_derivedSeries_one_eq ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)
    have hX : X ∈ Submodule.span ℝ {b | ∃ Y Z : LeftInvariantDerivation 𝓘(ℝ, E) G, ⁅Y, Z⁆ = b} := by
      rw [← hspan]
      exact hperf ▸ LieSubmodule.mem_top X
    induction hX using Submodule.closure_induction with
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul_mem t u hu =>
      obtain ⟨Y, Z, rfl⟩ := hu
      have hcomm : dψ ⁅Y, Z⁆ = dψ Y * dψ Z - dψ Z * dψ Y := by
        rw [LieHom.map_lie]
        exact LieRing.of_associative_ring_bracket (dψ Y) (dψ Z)
      rw [map_smul, Matrix.trace_smul, hcomm, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self,
        smul_zero]
  let Sdet : Subgroup G :=
    { carrier := {g : G | (ψ g : Matrix (Fin k) (Fin k) ℝ).det = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (ψ (a * b) : Matrix (Fin k) (Fin k) ℝ).det = 1
        rw [map_mul, Units.val_mul, Matrix.det_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change (ψ a⁻¹ : Matrix (Fin k) (Fin k) ℝ).det = 1
        have h1 : (ψ a⁻¹ : Matrix (Fin k) (Fin k) ℝ).det *
            (ψ a : Matrix (Fin k) (Fin k) ℝ).det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
            Units.val_one, Matrix.det_one]
        rw [ha, mul_one] at h1
        exact h1 }
  have hrange : Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G)) ⊆ (Sdet : Set G) := by
    rintro _ ⟨X, rfl⟩
    change (ψ (lieExp (I := 𝓘(ℝ, E)) X) : Matrix (Fin k) (Fin k) ℝ).det = 1
    have hmap := ContinuousMonoidHom.map_lieExp (I := 𝓘(ℝ, E))
      (I' := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℝ)) ψ X
    rw [hmap, lieExp_eq_expUnit, TauCeti.expUnit_coe]
    refine Matrix.det_exp_eq_one_of_mem_sl _ (LieAlgebra.SpecialLinear.mem_sl_iff.mpr ?_)
    simpa [dψ, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply] using htrace_zero X
  have htop : (⊤ : Subgroup G) ≤ Sdet := by
    rw [← TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, E)) (G := G)]
    exact (Subgroup.closure_le Sdet).mpr hrange
  intro g
  exact htop (Subgroup.mem_top g)

/-- If a matrix `X` preserves a finite-dimensional real subspace `W ≤ Fin N → ℝ`, then
`NormedSpace.exp X` also preserves `W`. -/
private theorem exp_mulVec_mem_of_mulVec_mem {N : ℕ} (W : Submodule ℝ (Fin N → ℝ))
    {X : Matrix (Fin N) (Fin N) ℝ} (hX : ∀ w ∈ W, X.mulVec w ∈ W)
    {v : Fin N → ℝ} (hv : v ∈ W) :
    (NormedSpace.exp X).mulVec v ∈ W := by
  have hpow : ∀ n : ℕ, (X ^ n).mulVec v ∈ W := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hX _ ih
  let ev : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
    ((LinearMap.mk₂ ℝ (fun (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) ↦ A.mulVec w)
      (fun A B w ↦ Matrix.add_mulVec A B w) (fun c A w ↦ Matrix.smul_mulVec c A w)
      (fun A w₁ w₂ ↦ Matrix.mulVec_add A w₁ w₂)
      (fun c A w ↦ Matrix.mulVec_smul A c w)).flip v).toContinuousLinearMap
  have hhasSum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (X ^ n)).mulVec v)
      ((NormedSpace.exp X).mulVec v) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).map ev ev.continuous
    simpa only [Function.comp_def, ev, LinearMap.coe_toContinuousLinearMap',
      LinearMap.flip_apply, LinearMap.mk₂_apply] using h
  have hW_closed : IsClosed (W : Set (Fin N → ℝ)) := Submodule.isClosed_of_finiteDimensional W
  refine hW_closed.mem_of_tendsto hhasSum.tendsto_sum_nat ?_
  filter_upwards with m
  refine W.sum_mem fun n _ ↦ ?_
  rw [Matrix.smul_mulVec]
  exact W.smul_mem _ (hpow n)

/-- If `x` maps a finite-dimensional real subspace `W ≤ Matrix (Fin N) (Fin N) ℝ` into itself under
the commutator `y ↦ x * y - y * x`, then conjugation by `exp x` preserves `W`. -/
private theorem exp_conj_mem_of_commutator_mem {N : ℕ}
    (W : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ))
    {x : Matrix (Fin N) (Fin N) ℝ} (hx : ∀ y ∈ W, x * y - y * x ∈ W)
    {y : Matrix (Fin N) (Fin N) ℝ} (hy : y ∈ W) :
    NormedSpace.exp x * y * NormedSpace.exp (-x) ∈ W := by
  let T : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    TauCeti.Lie.continuousCommutator ℝ x
  have hpow : ∀ n : ℕ, ((T ^ n) y) ∈ W := by
    intro n
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      simpa [T, TauCeti.Lie.continuousCommutator_apply] using hx _ ih
  let ev : (Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ) →L[ℝ]
      Matrix (Fin N) (Fin N) ℝ :=
    ContinuousLinearMap.apply ℝ (Matrix (Fin N) (Fin N) ℝ) y
  have hhasSum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (T ^ n)) y)
      ((NormedSpace.exp T) y) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map ev ev.continuous
  rw [← TauCeti.Lie.exp_continuousCommutator_apply x y]
  have hW_closed : IsClosed (W : Set (Matrix (Fin N) (Fin N) ℝ)) :=
    Submodule.isClosed_of_finiteDimensional W
  refine hW_closed.mem_of_tendsto hhasSum.tendsto_sum_nat ?_
  filter_upwards with m
  refine W.sum_mem fun n _ ↦ ?_
  rw [smul_apply]
  exact W.smul_mem _ (hpow n)

/-- Projective precompactness plus determinant one implies the closure of `range ρ₀` is compact. -/
private theorem isCompact_closure_range_of_det_one_precompact {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (hd : 0 < d) (ρ₀ : G →ₜ* GL (Fin d) ℝ)
    (hρ₀_det : ∀ g : G, (ρ₀ g : Matrix (Fin d) (Fin d) ℝ).det = 1)
    (hpre : ∀ (g : ℕ → G) (c : ℕ → ℝ), (∀ n, 0 < c n) →
      ∀ (B : Matrix (Fin d) (Fin d) ℝ), B ≠ 0 →
      Filter.Tendsto (fun n ↦ c n • ((ρ₀ (g n) : Matrix (Fin d) (Fin d) ℝ))) Filter.atTop (𝓝 B) →
      IsUnit B) :
    IsCompact ((MonoidHom.range ρ₀.toMonoidHom).topologicalClosure : Set (GL (Fin d) ℝ)) := by
  classical
  have hρ₀_bdd : ∃ R : ℝ, ∀ g : G, ‖(ρ₀ g : Matrix (Fin d) (Fin d) ℝ)‖ ≤ R := by
    by_contra hnot
    push Not at hnot
    let u : ℕ → G := fun n ↦ Classical.choose (hnot (n + 1 : ℝ))
    have hu : ∀ n : ℕ, (n + 1 : ℝ) < ‖(ρ₀ (u n) : Matrix (Fin d) (Fin d) ℝ)‖ :=
      fun n ↦ Classical.choose_spec (hnot (n + 1 : ℝ))
    have hu_pos : ∀ n : ℕ, 0 < ‖(ρ₀ (u n) : Matrix (Fin d) (Fin d) ℝ)‖ := fun n ↦ by
      linarith [hu n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    let c : ℕ → ℝ := fun n ↦ ‖(ρ₀ (u n) : Matrix (Fin d) (Fin d) ℝ)‖⁻¹
    have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ inv_pos.mpr (hu_pos n)
    have hnorm1 : ∀ n : ℕ,
        c n • (ρ₀ (u n) : Matrix (Fin d) (Fin d) ℝ) ∈
          Metric.sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (hc_pos n).le,
        inv_mul_cancel₀ (hu_pos n).ne']
    obtain ⟨B, hB_sph, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1).tendsto_subseq hnorm1
    have hB_norm : ‖B‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hB_sph
    have hB_ne : B ≠ 0 := by intro h0; rw [h0, norm_zero] at hB_norm; norm_num at hB_norm
    have hB_unit : IsUnit B :=
      hpre (u ∘ φ) (c ∘ φ) (fun n ↦ hc_pos (φ n)) B hB_ne hφ_lim
    have hdet_lim : Filter.Tendsto
        (fun n ↦ (c (φ n) • (ρ₀ (u (φ n)) : Matrix (Fin d) (Fin d) ℝ)).det)
        Filter.atTop (𝓝 B.det) :=
      ((Continuous.matrix_det (continuous_id : Continuous (id : Matrix (Fin d) (Fin d) ℝ →
        Matrix (Fin d) (Fin d) ℝ))).continuousAt.tendsto).comp hφ_lim
    have hdet_eq : (fun n ↦ (c (φ n) • (ρ₀ (u (φ n)) : Matrix (Fin d) (Fin d) ℝ)).det) =
        fun n ↦ (c (φ n)) ^ d := by
      ext n
      rw [Matrix.det_smul, Fintype.card_fin, hρ₀_det (u (φ n)), mul_one]
    have hc_lim0 : Filter.Tendsto (fun n ↦ c (φ n)) Filter.atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ((φ n : ℝ) + 1)⁻¹)
        (fun n ↦ (hc_pos (φ n)).le) (fun n ↦ ?_) ?_
      · exact inv_anti₀ (by positivity) (hu (φ n)).le
      · have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h1.comp hφ_mono.tendsto_atTop
    have hpow_lim0 : Filter.Tendsto (fun n ↦ (c (φ n)) ^ d) Filter.atTop (𝓝 0) := by
      simpa [zero_pow hd.ne'] using hc_lim0.pow d
    rw [hdet_eq] at hdet_lim
    have hB_det0 : B.det = 0 := tendsto_nhds_unique hdet_lim hpow_lim0
    have hB_det_ne : B.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit |>.ne_zero
    exact hB_det_ne hB_det0
  obtain ⟨Rρ, hRρ⟩ := hρ₀_bdd
  let K : Subgroup (GL (Fin d) ℝ) := (MonoidHom.range ρ₀.toMonoidHom).topologicalClosure
  have hK_closed : IsClosed (K : Set (GL (Fin d) ℝ)) :=
    (MonoidHom.range ρ₀.toMonoidHom).isClosed_topologicalClosure
  have hK_bound : ∀ k ∈ (K : Set (GL (Fin d) ℝ)),
      (k : Matrix (Fin d) (Fin d) ℝ).det = 1 ∧ ‖(k : Matrix (Fin d) (Fin d) ℝ)‖ ≤ Rρ := by
    have hval : Continuous (fun u : GL (Fin d) ℝ ↦ (u : Matrix (Fin d) (Fin d) ℝ)) :=
      Units.continuous_val
    have hcl : IsClosed {u : GL (Fin d) ℝ |
        (u : Matrix (Fin d) (Fin d) ℝ).det = 1 ∧ ‖(u : Matrix (Fin d) (Fin d) ℝ)‖ ≤ Rρ} :=
      (isClosed_eq hval.matrix_det continuous_const).inter
        (isClosed_le hval.norm continuous_const)
    have hsub : (MonoidHom.range ρ₀.toMonoidHom : Set (GL (Fin d) ℝ)) ⊆
        {u : GL (Fin d) ℝ |
          (u : Matrix (Fin d) (Fin d) ℝ).det = 1 ∧ ‖(u : Matrix (Fin d) (Fin d) ℝ)‖ ≤ Rρ} := by
      rintro _ ⟨g, rfl⟩
      exact ⟨hρ₀_det g, hRρ g⟩
    exact closure_minimal hsub hcl
  exact isCompact_gl_of_isClosed_det_one_bounded hK_closed hK_bound

private theorem nonempty_embeddedLieSubgroupData {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ))) :
    Nonempty (TauCeti.Lie.EmbeddedLieSubgroupData (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
      (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).toSubmodule) :=
  ⟨TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
    (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) hG_closed⟩

/-- The adjoint action `Ad` of a closed connected subgroup `G ≤ GL (Fin N) ℝ` on its Lie algebra
`𝔤` preserves every ideal `I : LieIdeal ℝ 𝔤`. -/
private theorem ad_preserves_ideal_of_connected {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (I : LieIdeal ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (g : G)
    (X : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G)
    (hX : X ∈ I) :
    (⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g.1 X.1,
      TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer g.2) X.2⟩ :
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G) ∈ I := by
  let _ : ConnectedSpace G := isConnected_iff_connectedSpace.mp hG_conn
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  obtain ⟨dG⟩ := nonempty_embeddedLieSubgroupData hG_closed
  let _ : ChartedSpace 𝔤.toSubmodule G := dG.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔤.toSubmodule) ∞ G := dG.lieGroup
  let _ : FiniteDimensional ℝ 𝔤.toSubmodule := inferInstance
  let eG : LeftInvariantDerivation 𝓘(ℝ, 𝔤.toSubmodule) G ≃ₗ⁅ℝ⁆ 𝔤 :=
    dG.lieEquivLieSubalgebraOfSubgroup
  let eU := unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  let Ad_G (h : G) (W : 𝔤) : 𝔤 :=
    ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) h.1 W.1,
      TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer h.2) W.2⟩
  have hAd_mat (h : G) (W : 𝔤) :
      eU (Ad_G h W).1 =
        ((h : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * eU W.1 *
          (((h : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) :=
    TauCeti.Lie.unitsLieAlgebraEquiv_Ad (h : GL (Fin N) ℝ) W.1
  let I_mat : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
    I.toSubmodule.map (eU.toLinearMap.comp 𝔤.toSubmodule.subtype)
  have hcomm_mem (Z : 𝔤) (y : Matrix (Fin N) (Fin N) ℝ) (hy : y ∈ I_mat) :
      eU Z.1 * y - y * eU Z.1 ∈ I_mat := by
    obtain ⟨W, hW, rfl⟩ := hy
    refine ⟨⁅Z, W⁆, LieSubmodule.lie_mem I hW, ?_⟩
    exact unitsLieAlgebraEquiv_bracket Z.1 W.1
  let S_I : Subgroup G :=
    { carrier := {h : G | (∀ W ∈ I, Ad_G h W ∈ I) ∧ (∀ W ∈ I, Ad_G h⁻¹ W ∈ I)}
      one_mem' := by
        have h1 (W : 𝔤) : Ad_G 1 W = W := Subtype.ext <| eU.injective <| by
          rw [hAd_mat]; simp
        exact ⟨fun W hW ↦ by rwa [h1], fun W hW ↦ by rw [inv_one, h1]; exact hW⟩
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul (x y : G) (W : 𝔤) : Ad_G (x * y) W = Ad_G x (Ad_G y W) :=
          Subtype.ext <| eU.injective <| by
            rw [hAd_mat, hAd_mat, hAd_mat]
            simp only [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, mul_assoc]
        refine ⟨fun W hW ↦ ?_, fun W hW ↦ ?_⟩
        · rw [hmul]; exact ha.1 _ (hb.1 _ hW)
        · rw [mul_inv_rev, hmul]; exact hb.2 _ (ha.2 _ hW)
      inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
  have hstep_exp (h : G) (A : Matrix (Fin N) (Fin N) ℝ)
      (hA : ((h : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp A)
      (hcommA : ∀ y ∈ I_mat, A * y - y * A ∈ I_mat) :
      ∀ W ∈ I, Ad_G h W ∈ I := by
    intro W hW
    have hneg : (((h : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        NormedSpace.exp (-A) := matrix_inv_eq_exp_neg hA
    have hmem_mat : eU (Ad_G h W).1 ∈ I_mat := by
      rw [hAd_mat, hA, hneg]
      exact exp_conj_mem_of_commutator_mem I_mat hcommA ⟨W, hW, rfl⟩
    obtain ⟨W', hW', hW'eq⟩ := hmem_mat
    have hEq : W' = Ad_G h W := Subtype.ext (eU.injective hW'eq)
    exact hEq ▸ hW'
  have hrange : Set.range (lieExp (I := 𝓘(ℝ, 𝔤.toSubmodule)) (G := G)) ⊆ (S_I : Set G) := by
    rintro _ ⟨Z, rfl⟩
    have hcoe1 :
        (((lieExp (I := 𝓘(ℝ, 𝔤.toSubmodule)) Z : G) : GL (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp (eU (eG Z).1) := by
      have h := dG.coe_lieExp_smul Z 1
      rw [dG.subtypeVal_apply, one_smul, one_smul] at h
      rw [h, ← dG.lieEquivLieSubalgebraOfSubgroup_apply Z]
    have hcoe_inv :
        ((((lieExp (I := 𝓘(ℝ, 𝔤.toSubmodule)) Z)⁻¹ : G) : GL (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp (-(eU (eG Z).1)) := by
      rw [Subgroup.coe_inv]
      exact matrix_inv_eq_exp_neg hcoe1
    refine ⟨hstep_exp _ _ hcoe1 (hcomm_mem (eG Z)), hstep_exp _ _ hcoe_inv fun y hy ↦ ?_⟩
    have h := hcomm_mem (-(eG Z)) y hy
    simpa [map_neg, neg_mul, mul_neg] using h
  have htop : (⊤ : Subgroup G) ≤ S_I := by
    rw [← TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, 𝔤.toSubmodule)) (G := G)]
    exact (Subgroup.closure_le S_I).mpr hrange
  exact (htop (Subgroup.mem_top g)).1 X hX

/-- A nonzero non-injective linear endomorphism of an irreducible Lie module cannot intertwine the
Lie action with any map `τ : L → L`. -/
private lemma false_of_intertwining_singular {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule.IsIrreducible R L M]
    (L_B : M →ₗ[R] M) (τ : L → L) (hinter : ∀ X v, L_B ⁅X, v⁆ = ⁅τ X, L_B v⁆)
    (hL_ne0 : L_B ≠ 0) (hL_not_inj : ¬ Function.Injective L_B) : False := by
  let kerB : LieSubmodule R L M :=
    { LinearMap.ker L_B with
      lie_mem := fun {X v} hv ↦ by
        change L_B ⁅X, v⁆ = 0
        rw [hinter X v, show L_B v = 0 from hv, lie_zero] }
  rcases IsSimpleOrder.eq_bot_or_eq_top kerB with hbot | htop
  · apply hL_not_inj
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv_mem : v ∈ kerB := hv
    rw [hbot, LieSubmodule.mem_bot] at hv_mem
    exact hv_mem
  · apply hL_ne0
    ext v
    have hv_mem : v ∈ kerB := by rw [htop]; exact LieSubmodule.mem_top v
    exact hv_mem

/-- Matrix-norm boundedness on an irreducible `𝔤`-summand `V_i` given a determinant-one
representation `mat_i` in a basis `bi`. -/
private theorem ad_bounded_irreducible_mat_bdd {N di : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    (K₀ : Subgroup G)
    (𝔤 : LieSubalgebra ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (GL (Fin N) ℝ)))
    [LieRingModule 𝔤 (Fin N → ℝ)]
    (hbr : ∀ (X : 𝔤) (v : Fin N → ℝ), ⁅X, v⁆ = (unitsLieAlgebraEquiv X.1).mulVec v)
    (Ad_CLM : G → 𝔤 →L[ℝ] 𝔤)
    (hAd_mat : ∀ (k : G) (X : 𝔤),
      unitsLieAlgebraEquiv (Ad_CLM k X).1 =
        ((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * unitsLieAlgebraEquiv X.1 *
          (((k : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ))
    {M_ad : ℝ} (hAd_norm : ∀ k ∈ K₀, ‖Ad_CLM k‖ ≤ M_ad)
    (V_i : LieSubmodule ℝ 𝔤 (Fin N → ℝ)) [LieModule.IsIrreducible ℝ 𝔤 V_i]
    (hdi_pos : 0 < di) (bi : Module.Basis (Fin di) ℝ V_i)
    (act_i : G → V_i →ₗ[ℝ] V_i)
    (hact_val : ∀ (g : G) (v : V_i),
      (act_i g v).1 = ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1)
    (mat_i : G → Matrix (Fin di) (Fin di) ℝ)
    (hmat_repr : ∀ (g : G) (v : V_i), (mat_i g).mulVec (bi.equivFun v) = bi.equivFun (act_i g v))
    (hρ_i_det : ∀ g : G, (mat_i g).det = 1) :
    ∃ R_i : ℝ, ∀ k ∈ K₀, ‖mat_i k‖ ≤ R_i := by
  let eU := unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  let eB : V_i ≃L[ℝ] (Fin di → ℝ) := bi.equivFun.toContinuousLinearEquiv
  by_contra hnot
  push Not at hnot
  let ks : ℕ → K₀ := fun n ↦
    let h := hnot (n + 1 : ℝ)
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hks : ∀ n : ℕ, (n + 1 : ℝ) < ‖mat_i (ks n).1‖ := fun n ↦
    (Classical.choose_spec (hnot (n + 1 : ℝ))).2
  have hks_pos : ∀ n : ℕ, 0 < ‖mat_i (ks n).1‖ := fun n ↦ by
    linarith [hks n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let c : ℕ → ℝ := fun n ↦ ‖mat_i (ks n).1‖⁻¹
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ inv_pos.mpr (hks_pos n)
  let seq : ℕ → Matrix (Fin di) (Fin di) ℝ × (𝔤 →L[ℝ] 𝔤) :=
    fun n ↦ (c n • mat_i (ks n).1, Ad_CLM (ks n).1)
  have hseq_mem : ∀ n : ℕ, seq n ∈
      Metric.sphere (0 : Matrix (Fin di) (Fin di) ℝ) 1 ×ˢ
        Metric.closedBall (0 : 𝔤 →L[ℝ] 𝔤) M_ad := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (hc_pos n).le, inv_mul_cancel₀ (hks_pos n).ne']
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hAd_norm (ks n).1 (ks n).2
  have hcomp_prod : IsCompact
      (Metric.sphere (0 : Matrix (Fin di) (Fin di) ℝ) 1 ×ˢ
        Metric.closedBall (0 : 𝔤 →L[ℝ] 𝔤) M_ad) :=
    (isCompact_sphere 0 1).prod (isCompact_closedBall 0 M_ad)
  obtain ⟨⟨B, τ⟩, ⟨hB_sph, _⟩, ψ, hψ_mono, hψ_lim⟩ := hcomp_prod.tendsto_subseq hseq_mem
  have hB_lim : Filter.Tendsto (fun n ↦ c (ψ n) • mat_i (ks (ψ n)).1) Filter.atTop (𝓝 B) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hτ_lim : Filter.Tendsto (fun n ↦ Ad_CLM (ks (ψ n)).1) Filter.atTop (𝓝 τ) :=
    continuous_snd.continuousAt.tendsto.comp hψ_lim
  have hB_norm : ‖B‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hB_sph
  have hB_ne : B ≠ 0 := by intro h0; rw [h0, norm_zero] at hB_norm; norm_num at hB_norm
  have hc_lim0 : Filter.Tendsto (fun n ↦ c (ψ n)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ ((ψ n : ℝ) + 1)⁻¹)
      (fun n ↦ (hc_pos (ψ n)).le) (fun n ↦ ?_) ?_
    · exact inv_anti₀ (by positivity) (hks (ψ n)).le
    · exact (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
        hψ_mono.tendsto_atTop
  have hB_det0 : B.det = 0 := by
    have h1 : Filter.Tendsto (fun n ↦ (c (ψ n) • mat_i (ks (ψ n)).1).det)
        Filter.atTop (𝓝 B.det) :=
      (Continuous.matrix_det (continuous_id : Continuous (id : Matrix (Fin di) (Fin di) ℝ →
        Matrix (Fin di) (Fin di) ℝ))).continuousAt.tendsto.comp hB_lim
    have h2 : (fun n ↦ (c (ψ n) • mat_i (ks (ψ n)).1).det) = fun n ↦ (c (ψ n)) ^ di := by
      ext n; rw [Matrix.det_smul, Fintype.card_fin, hρ_i_det, mul_one]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (by simpa [zero_pow hdi_pos.ne'] using hc_lim0.pow di)
  let L_B : V_i →ₗ[ℝ] V_i :=
    bi.equivFun.symm.toLinearMap.comp (B.mulVecLin.comp bi.equivFun.toLinearMap)
  have hL_B_lim (v : V_i) :
      Filter.Tendsto (fun n ↦ c (ψ n) • act_i (ks (ψ n)).1 v) Filter.atTop (𝓝 (L_B v)) := by
    let ev_v : Matrix (Fin di) (Fin di) ℝ →ₗ[ℝ] (Fin di → ℝ) :=
      (LinearMap.mk₂ ℝ (fun (A : Matrix (Fin di) (Fin di) ℝ) (w : Fin di → ℝ) ↦ A.mulVec w)
        (fun A₁ A₂ w ↦ Matrix.add_mulVec A₁ A₂ w) (fun s A w ↦ Matrix.smul_mulVec s A w)
        (fun A w₁ w₂ ↦ Matrix.mulVec_add A w₁ w₂)
        (fun s A w ↦ Matrix.mulVec_smul A s w)).flip (eB v)
    have hmul_lim : Filter.Tendsto (fun n ↦ (c (ψ n) • mat_i (ks (ψ n)).1).mulVec (eB v))
        Filter.atTop (𝓝 (B.mulVec (eB v))) :=
      ev_v.continuous_of_finiteDimensional.continuousAt.tendsto.comp hB_lim
    have hlim : Filter.Tendsto
        (fun n ↦ eB.symm ((c (ψ n) • mat_i (ks (ψ n)).1).mulVec (eB v)))
        Filter.atTop (𝓝 (L_B v)) :=
      eB.symm.continuous.continuousAt.tendsto.comp hmul_lim
    have heq : (fun n ↦ eB.symm ((c (ψ n) • mat_i (ks (ψ n)).1).mulVec (eB v))) =
        fun n ↦ c (ψ n) • act_i (ks (ψ n)).1 v := by
      funext n
      rw [Matrix.smul_mulVec, map_smul]
      congr 1
      apply eB.injective
      rw [eB.apply_symm_apply]
      exact hmat_repr (ks (ψ n)).1 v
    rwa [heq] at hlim
  have hinter (X : 𝔤) (v : V_i) : L_B ⁅X, v⁆ = ⁅τ X, L_B v⁆ := by
    have hlhs : Filter.Tendsto (fun n ↦ c (ψ n) • act_i (ks (ψ n)).1 ⁅X, v⁆)
        Filter.atTop (𝓝 (L_B ⁅X, v⁆)) := hL_B_lim ⁅X, v⁆
    have hseq_eq (n : ℕ) :
        c (ψ n) • act_i (ks (ψ n)).1 ⁅X, v⁆ =
          ⁅Ad_CLM (ks (ψ n)).1 X, c (ψ n) • act_i (ks (ψ n)).1 v⁆ := by
      apply Subtype.ext
      change c (ψ n) • (act_i (ks (ψ n)).1 ⁅X, v⁆).1 =
        (⁅Ad_CLM (ks (ψ n)).1 X, c (ψ n) • act_i (ks (ψ n)).1 v⁆ : Fin N → ℝ)
      rw [hact_val, LieSubmodule.coe_bracket, hbr X v.1, hbr (Ad_CLM (ks (ψ n)).1 X)]
      change c (ψ n) • ((ks (ψ n)).1.1 : Matrix (Fin N) (Fin N) ℝ).mulVec
          ((eU X.1).mulVec v.1) =
        (eU (Ad_CLM (ks (ψ n)).1 X).1).mulVec (c (ψ n) • (act_i (ks (ψ n)).1 v).1)
      rw [hact_val, hAd_mat, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      have hcancel :
          ((ks (ψ n)).1.1 : Matrix (Fin N) (Fin N) ℝ) * eU X.1 *
            (((ks (ψ n)).1.1⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
            ((ks (ψ n)).1.1 : Matrix (Fin N) (Fin N) ℝ) =
          ((ks (ψ n)).1.1 : Matrix (Fin N) (Fin N) ℝ) * eU X.1 := by
        rw [mul_assoc, mul_assoc]
        have h1 : (((ks (ψ n)).1.1⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
            ((ks (ψ n)).1.1 : Matrix (Fin N) (Fin N) ℝ) = 1 :=
          (ks (ψ n)).1.1.inv_mul
        rw [h1, mul_one]
      rw [hcancel]
    have hbr_cont : Continuous (fun p : 𝔤 × V_i ↦ ⁅p.1, p.2⁆) := by
      refine Continuous.subtype_mk ?_ _
      have hfun_eq : (fun p : 𝔤 × V_i ↦ (⁅p.1, p.2⁆ : Fin N → ℝ)) =
          fun p ↦ (eU p.1.1).mulVec p.2.1 :=
        funext fun p ↦ hbr p.1 p.2.1
      rw [hfun_eq, continuous_pi_iff]; intro j
      have heU_cont : Continuous (fun Z : 𝔤 ↦ eU Z.1) :=
        (eU.toLinearMap.comp 𝔤.toSubmodule.subtype).continuous_of_finiteDimensional
      have hval_v : Continuous (fun w : V_i ↦ w.1) := continuous_subtype_val
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun l _ ↦
        ((continuous_apply_apply j l).comp (heU_cont.comp continuous_fst)).mul
          ((continuous_apply l).comp (hval_v.comp continuous_snd))
    have hτX : Filter.Tendsto (fun n ↦ Ad_CLM (ks (ψ n)).1 X) Filter.atTop (𝓝 (τ X)) :=
      (ContinuousLinearMap.apply ℝ 𝔤 X).continuous.continuousAt.tendsto.comp hτ_lim
    have hrhs : Filter.Tendsto
        (fun n ↦ ⁅Ad_CLM (ks (ψ n)).1 X, c (ψ n) • act_i (ks (ψ n)).1 v⁆)
        Filter.atTop (𝓝 ⁅τ X, L_B v⁆) :=
      hbr_cont.continuousAt.tendsto.comp (hτX.prodMk_nhds (hL_B_lim v))
    exact tendsto_nhds_unique hlhs (by simpa only [← hseq_eq] using hrhs)
  have hL_ne0 : L_B ≠ 0 := by
    intro h0
    apply hB_ne
    ext p q
    have hv0 : L_B (bi.equivFun.symm (Pi.single q (1 : ℝ))) = 0 := by rw [h0]; rfl
    have hmv : B.mulVec (Pi.single q (1 : ℝ)) = 0 := by
      have h1 := congrArg bi.equivFun hv0
      change bi.equivFun (bi.equivFun.symm (B.mulVec (bi.equivFun
        (bi.equivFun.symm (Pi.single q (1 : ℝ)))))) = bi.equivFun 0 at h1
      rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_zero] at h1
    simpa [Matrix.mulVec_single] using congrFun hmv p
  have hL_not_inj : ¬ Function.Injective L_B := by
    intro hinj
    have hB_inj : Function.Injective B.mulVecLin := by
      intro x y hxy
      have h1 : L_B (bi.equivFun.symm x) = L_B (bi.equivFun.symm y) := by
        change bi.equivFun.symm (B.mulVec (bi.equivFun (bi.equivFun.symm x))) =
          bi.equivFun.symm (B.mulVec (bi.equivFun (bi.equivFun.symm y)))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact congrArg bi.equivFun.symm hxy
      exact bi.equivFun.symm.injective (hinj h1)
    have hdet_ne : B.det ≠ 0 := by
      intro hd0
      obtain ⟨z, hz_ne, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      exact hz_ne (hB_inj (by simpa using hz0))
    exact hdet_ne hB_det0
  exact false_of_intertwining_singular L_B τ hinter hL_ne0 hL_not_inj

/-- Helper for `isCompact_of_ad_bounded`: on each irreducible `𝔤`-summand `V_i ≤ Fin N → ℝ` that is
`G`-invariant, uniform boundedness of `Ad(K₀)` forces the `K₀`-action on `V_i` to be bounded. -/
private theorem ad_bounded_irreducible_bdd {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [PreconnectedSpace G]
    (hperf_G : LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) 1 = ⊤)
    (K₀ : Subgroup G)
    (𝔤 : LieSubalgebra ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (GL (Fin N) ℝ)))
    [LieRingModule 𝔤 (Fin N → ℝ)]
    (hbr : ∀ (X : 𝔤) (v : Fin N → ℝ), ⁅X, v⁆ = (unitsLieAlgebraEquiv X.1).mulVec v)
    (Ad_CLM : G → 𝔤 →L[ℝ] 𝔤)
    (hAd_mat : ∀ (k : G) (X : 𝔤),
      unitsLieAlgebraEquiv (Ad_CLM k X).1 =
        ((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * unitsLieAlgebraEquiv X.1 *
          (((k : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ))
    {M_ad : ℝ} (hAd_norm : ∀ k ∈ K₀, ‖Ad_CLM k‖ ≤ M_ad)
    (V_i : LieSubmodule ℝ 𝔤 (Fin N → ℝ)) [LieModule.IsIrreducible ℝ 𝔤 V_i]
    (hV_G_inv : ∀ (g : G) (v : Fin N → ℝ), v ∈ V_i →
      ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v ∈ V_i) :
    ∃ C_i : ℝ, ∀ k ∈ K₀, ∀ v : V_i,
      ‖((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1‖ ≤ C_i * ‖v.1‖ := by
  classical
  let _ : Nontrivial V_i := LieModule.nontrivial_of_isIrreducible ℝ 𝔤 V_i
  let di : ℕ := Module.finrank ℝ V_i
  have hdi_pos : 0 < di := Module.finrank_pos
  let bi : Module.Basis (Fin di) ℝ V_i := Module.finBasis ℝ V_i
  let eB : V_i ≃L[ℝ] (Fin di → ℝ) := bi.equivFun.toContinuousLinearEquiv
  let act_i (g : G) : V_i →ₗ[ℝ] V_i :=
    { toFun := fun v ↦ ⟨((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1,
        hV_G_inv g v.1 v.2⟩
      map_add' := fun u w ↦ Subtype.ext (Matrix.mulVec_add _ u.1 w.1)
      map_smul' := fun c u ↦ Subtype.ext (Matrix.mulVec_smul _ c u.1) }
  have hact_mul (g₁ g₂ : G) : act_i (g₁ * g₂) = (act_i g₁).comp (act_i g₂) :=
    LinearMap.ext fun v ↦ Subtype.ext <| by
      change (((g₁ * g₂ : G) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1 =
        ((g₁ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec
          (((g₂ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1)
      rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hact_one : act_i 1 = LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext <| by
      change (((1 : G) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1 = v.1
      rw [Subgroup.coe_one, Units.val_one, Matrix.one_mulVec]
  let mat_i (g : G) : Matrix (Fin di) (Fin di) ℝ := LinearMap.toMatrix bi bi (act_i g)
  have hmat_mul (g₁ g₂ : G) : mat_i (g₁ * g₂) = mat_i g₁ * mat_i g₂ := by
    change LinearMap.toMatrix bi bi (act_i (g₁ * g₂)) = _
    rw [hact_mul, LinearMap.toMatrix_comp bi bi bi]
  have hmat_one : mat_i 1 = 1 := by simp [mat_i, hact_one]
  have hmat_cont : Continuous mat_i := by
    refine continuous_matrix fun p q ↦ ?_
    have hfun : (fun g : G ↦ mat_i g p q) = fun g ↦ bi.coord p (act_i g (bi q)) :=
      funext fun g ↦ by simp [mat_i, LinearMap.toMatrix_apply]
    rw [hfun]
    have hact_q : Continuous fun g : G ↦ act_i g (bi q) := by
      refine Continuous.subtype_mk ?_ _
      rw [continuous_pi_iff]; intro j
      have hval : Continuous (fun g : G ↦ ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) :=
        (Units.continuous_val : Continuous (fun u : GL (Fin N) ℝ ↦
          (u : Matrix (Fin N) (Fin N) ℝ))).comp continuous_subtype_val
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun l _ ↦
        ((continuous_apply_apply j l).comp hval).mul continuous_const
    exact (bi.coord p).continuous_of_finiteDimensional.comp hact_q
  let ρ_i : G →ₜ* GL (Fin di) ℝ :=
    { toFun := fun g ↦
        ⟨mat_i g, mat_i g⁻¹,
          by rw [← hmat_mul, mul_inv_cancel, hmat_one],
          by rw [← hmat_mul, inv_mul_cancel, hmat_one]⟩
      map_one' := Units.ext hmat_one
      map_mul' := fun g₁ g₂ ↦ Units.ext (hmat_mul g₁ g₂)
      continuous_toFun := by
        rw [Units.isEmbedding_embedProduct.continuous_iff]
        exact hmat_cont.prodMk
          (MulOpposite.continuous_op.comp (hmat_cont.comp continuous_inv)) }
  have hρ_i_det : ∀ g : G, (mat_i g).det = 1 := fun g ↦
    det_eq_one_of_derivedSeries_top hperf_G ρ_i g
  have hmat_repr (g : G) (v : V_i) :
      (mat_i g).mulVec (bi.equivFun v) = bi.equivFun (act_i g v) := by
    have := LinearMap.toMatrix_mulVec_repr bi bi (act_i g) v
    simpa [mat_i, Module.Basis.equivFun_apply] using this
  obtain ⟨R_i, hR_i⟩ := ad_bounded_irreducible_mat_bdd K₀ 𝔤 hbr Ad_CLM hAd_mat hAd_norm V_i hdi_pos
    bi act_i (fun _ _ ↦ rfl) mat_i hmat_repr hρ_i_det
  refine ⟨‖eB.symm.toContinuousLinearMap‖ * R_i * ‖eB.toContinuousLinearMap‖, fun k hk v ↦ ?_⟩
  have hact_eq : (act_i k v).1 = ((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1 := rfl
  rw [← hact_eq]
  have hrepr : act_i k v = eB.symm ((mat_i k).mulVec (eB v)) := by
    apply eB.injective
    rw [eB.apply_symm_apply]
    exact (hmat_repr k v).symm
  have hnorm_v : ‖act_i k v‖ = ‖(act_i k v).1‖ := rfl
  have hv_eq : ‖v‖ = ‖v.1‖ := rfl
  rw [← hnorm_v, hrepr]
  calc ‖eB.symm ((mat_i k).mulVec (eB v))‖
      ≤ ‖eB.symm.toContinuousLinearMap‖ * ‖(mat_i k).mulVec (eB v)‖ :=
        eB.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖eB.symm.toContinuousLinearMap‖ * (‖mat_i k‖ * ‖eB v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)
    _ ≤ ‖eB.symm.toContinuousLinearMap‖ * (R_i * (‖eB.toContinuousLinearMap‖ * ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (hR_i k hk) (eB.toContinuousLinearMap.le_opNorm v) (norm_nonneg _)
          ((norm_nonneg _).trans (hR_i k hk))
    _ = ‖eB.symm.toContinuousLinearMap‖ * R_i * ‖eB.toContinuousLinearMap‖ * ‖v.1‖ := by
        rw [hv_eq]; ring

private theorem derivedSeries_one_eq_top_of_embeddedLieSubgroup {N : ℕ}
    (G : Subgroup (GL (Fin N) ℝ))
    (dG : TauCeti.Lie.EmbeddedLieSubgroupData (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
      (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).toSubmodule)
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G)) :
    let _ : ChartedSpace (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).toSubmodule G := dG.chartedSpace
    let _ : LieGroup 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).toSubmodule) ∞ G := dG.lieGroup
    LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation
      𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).toSubmodule) G) 1 = ⊤ := by
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  let _ : ChartedSpace 𝔤.toSubmodule G := dG.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔤.toSubmodule) ∞ G := dG.lieGroup
  let _ : FiniteDimensional ℝ 𝔤.toSubmodule := inferInstance
  have _ : LieAlgebra.IsSemisimple ℝ 𝔤 := hss
  have _ : LieAlgebra.HasTrivialRadical ℝ 𝔤 := LieAlgebra.IsSemisimple.instHasTrivialRadical
  have _ : LieAlgebra.IsKilling ℝ 𝔤 := LieAlgebra.HasTrivialRadical.instIsKilling ℝ 𝔤
  have _ : LieAlgebra.IsKilling ℝ (LeftInvariantDerivation 𝓘(ℝ, 𝔤.toSubmodule) G) :=
    dG.lieEquivLieSubalgebraOfSubgroup.symm.isKilling
  exact TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ _

/-- A closed subgroup `K₀ ≤ G` of a closed connected semisimple subgroup `G ≤ GL (Fin N) ℝ` whose
adjoint action `Ad(K₀)` on `Lie(G)` is uniformly bounded is compact in `G`. -/
private theorem isCompact_of_ad_bounded {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (K₀ : Subgroup G) (hK₀_closed : IsClosed (K₀ : Set G)) {C_ad : ℝ}
    (hAd_bdd : ∀ k ∈ K₀, ∀ X : TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G,
      ‖(⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) k.1 X.1,
        TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer k.2) X.2⟩ :
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G)‖ ≤
        C_ad * ‖X‖) :
    IsCompact (K₀ : Set G) := by
  classical
  let _ : ConnectedSpace G := isConnected_iff_connectedSpace.mp hG_conn
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  obtain ⟨dG⟩ := nonempty_embeddedLieSubgroupData hG_closed
  let _ : ChartedSpace 𝔤.toSubmodule G := dG.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔤.toSubmodule) ∞ G := dG.lieGroup
  let _ : FiniteDimensional ℝ 𝔤.toSubmodule := inferInstance
  let eG : LeftInvariantDerivation 𝓘(ℝ, 𝔤.toSubmodule) G ≃ₗ⁅ℝ⁆ 𝔤 :=
    dG.lieEquivLieSubalgebraOfSubgroup
  have _ : LieAlgebra.IsSemisimple ℝ 𝔤 := hss
  have _ : LieAlgebra.HasTrivialRadical ℝ 𝔤 := LieAlgebra.IsSemisimple.instHasTrivialRadical
  have _ : LieAlgebra.IsKilling ℝ 𝔤 := LieAlgebra.HasTrivialRadical.instIsKilling ℝ 𝔤
  have hperf_G :
      LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation 𝓘(ℝ, 𝔤.toSubmodule) G) 1 = ⊤ :=
    derivedSeries_one_eq_top_of_embeddedLieSubgroup G dG hss
  let incG : G →ₜ* GL (Fin N) ℝ :=
    { toMonoidHom := G.subtype
      continuous_toFun := continuous_subtype_val }
  have hG_det : ∀ g : G, ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).det = 1 :=
    det_eq_one_of_derivedSeries_top hperf_G incG
  let eU := unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  let Ad_CLM (k : G) : 𝔤 →L[ℝ] 𝔤 :=
    ({ toFun := fun X ↦ ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) k.1 X.1,
          TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer k.2) X.2⟩
       map_add' := fun X Y ↦ Subtype.ext (map_add _ X.1 Y.1)
       map_smul' := fun c X ↦ Subtype.ext (map_smul _ c X.1) } : 𝔤 →ₗ[ℝ] 𝔤).toContinuousLinearMap
  have hAd_mat (k : G) (X : 𝔤) :
      eU (Ad_CLM k X).1 =
        ((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * eU X.1 *
          (((k : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) :=
    TauCeti.Lie.unitsLieAlgebraEquiv_Ad (k : GL (Fin N) ℝ) X.1
  have hAd_norm (k : G) (hk : k ∈ K₀) : ‖Ad_CLM k‖ ≤ max C_ad 0 :=
    ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun X ↦
      (hAd_bdd k hk X).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg X))
  -- Equip `Fin N → ℝ` with its natural `𝔤`-module structure and decompose into irreducibles.
  let _ : LieRingModule 𝔤 (Fin N → ℝ) :=
    { bracket := fun X v ↦ (eU X.1).mulVec v
      add_lie := fun X Y v ↦ by
        change (eU (X + Y).1).mulVec v = _
        rw [show (X + Y).1 = X.1 + Y.1 from rfl, map_add, Matrix.add_mulVec]
      lie_add := fun X v w ↦ Matrix.mulVec_add _ v w
      leibniz_lie := fun X Y v ↦ by
        change (eU X.1).mulVec ((eU Y.1).mulVec v) =
          (eU ⁅X, Y⁆.1).mulVec v + (eU Y.1).mulVec ((eU X.1).mulVec v)
        have hbr : eU ⁅X, Y⁆.1 = eU X.1 * eU Y.1 - eU Y.1 * eU X.1 :=
          unitsLieAlgebraEquiv_bracket X.1 Y.1
        rw [hbr, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          sub_add_cancel] }
  let _ : LieModule ℝ 𝔤 (Fin N → ℝ) :=
    { smul_lie := fun c X v ↦ by
        change (eU (c • X).1).mulVec v = c • (eU X.1).mulVec v
        rw [show (c • X).1 = c • X.1 from rfl, map_smul, Matrix.smul_mulVec]
      lie_smul := fun c X v ↦ Matrix.mulVec_smul _ c v }
  obtain ⟨r, V, hV_int, hV_irred⟩ :=
    TauCeti.exists_isInternal_isIrreducible_of_isKilling ℝ 𝔤 (Fin N → ℝ)
  have hV_G_inv (i : Fin r) (g : G) (v : Fin N → ℝ) (hv : v ∈ V i) :
      ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v ∈ V i := by
    let S_V : Subgroup G :=
      { carrier := {h : G |
          (∀ w ∈ (V i).toSubmodule,
            ((h : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec w ∈ (V i).toSubmodule) ∧
          (∀ w ∈ (V i).toSubmodule,
            ((h⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec w ∈ (V i).toSubmodule)}
        one_mem' := ⟨fun w hw ↦ by simpa using hw, fun w hw ↦ by simpa using hw⟩
        mul_mem' := fun {a b} ha hb ↦ by
          refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
          · simpa [← Matrix.mulVec_mulVec] using ha.1 _ (hb.1 _ hw)
          · simpa [mul_inv_rev, ← Matrix.mulVec_mulVec] using hb.2 _ (ha.2 _ hw)
        inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
    have hrange : Set.range (lieExp (I := 𝓘(ℝ, 𝔤.toSubmodule)) (G := G)) ⊆ (S_V : Set G) := by
      rintro _ ⟨Z, rfl⟩
      have hcoe1 :
          (((lieExp (I := 𝓘(ℝ, 𝔤.toSubmodule)) Z : G) : GL (Fin N) ℝ) :
            Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp (eU (eG Z).1) := by
        have h := dG.coe_lieExp_smul Z 1
        rw [dG.subtypeVal_apply, one_smul, one_smul] at h
        rw [h, ← dG.lieEquivLieSubalgebraOfSubgroup_apply Z]
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · rw [hcoe1]
        refine exp_mulVec_mem_of_mulVec_mem (V i).toSubmodule (fun u hu ↦ ?_) hw
        exact LieSubmodule.lie_mem (V i) hu
      · rw [matrix_inv_eq_exp_neg hcoe1]
        refine exp_mulVec_mem_of_mulVec_mem (V i).toSubmodule (fun u hu ↦ ?_) hw
        have hlie : ⁅-(eG Z), u⁆ ∈ V i := LieSubmodule.lie_mem (V i) hu
        change (eU (-(eG Z)).1).mulVec u ∈ (V i).toSubmodule at hlie
        rwa [show (-(eG Z)).1 = -(eG Z).1 from rfl, map_neg] at hlie
    have htop : (⊤ : Subgroup G) ≤ S_V := by
      rw [← TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, 𝔤.toSubmodule)) (G := G)]
      exact (Subgroup.closure_le S_V).mpr hrange
    exact (htop (Subgroup.mem_top g)).1 v hv
  have hV_K₀_bdd (i : Fin r) :
      ∃ C_i : ℝ, ∀ k ∈ K₀, ∀ v : V i,
        ‖((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1‖ ≤ C_i * ‖v.1‖ := by
    let _ : LieModule.IsIrreducible ℝ 𝔤 (V i) := hV_irred i
    exact ad_bounded_irreducible_bdd hperf_G K₀ 𝔤 (fun _ _ ↦ rfl) Ad_CLM hAd_mat hAd_norm
      (V i) (hV_G_inv i)
  let C_fam : Fin r → ℝ := fun i ↦ Classical.choose (hV_K₀_bdd i)
  have hC_fam (i : Fin r) : ∀ k ∈ K₀, ∀ v : V i,
      ‖((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).mulVec v.1‖ ≤ C_fam i * ‖v.1‖ :=
    Classical.choose_spec (hV_K₀_bdd i)
  have hK₀_mat_bdd : ∃ R₀ : ℝ, ∀ k ∈ K₀,
      ‖((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)‖ ≤ R₀ := by
    have hdecomp_std (j : Fin N) :
        ∃ f : (i : Fin r) → V i, ∑ i : Fin r, (f i).1 = Pi.single j (1 : ℝ) := by
      obtain ⟨x, hx⟩ := hV_int.2 (Pi.single j (1 : ℝ))
      refine ⟨fun i ↦ x i, ?_⟩
      have hx_sum : ∑ i : Fin r, DirectSum.of (fun i ↦ (V i).toSubmodule) i (x i) = x := by
        apply DFinsupp.ext; intro i
        rw [DFinsupp.finsetSum_apply]
        refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (by simp)).trans ?_
        · exact DirectSum.of_eq_of_ne _ _ _ hki.symm
        · exact DirectSum.of_eq_same _ _
      calc ∑ i : Fin r, (x i).1
          = ∑ i : Fin r, DirectSum.coeAddMonoidHom (fun i ↦ (V i).toSubmodule)
              (DirectSum.of (fun i ↦ (V i).toSubmodule) i (x i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (DirectSum.coeAddMonoidHom_of (fun i ↦ (V i).toSubmodule) i (x i)).symm
        _ = DirectSum.coeAddMonoidHom (fun i ↦ (V i).toSubmodule)
              (∑ i : Fin r, DirectSum.of (fun i ↦ (V i).toSubmodule) i (x i)) :=
            (map_sum _ _ _).symm
        _ = Pi.single j (1 : ℝ) := by rw [hx_sum]; exact hx
    let fstd : Fin N → (i : Fin r) → V i := fun j ↦ Classical.choose (hdecomp_std j)
    have hfstd (j : Fin N) : ∑ i : Fin r, (fstd j i).1 = Pi.single j (1 : ℝ) :=
      Classical.choose_spec (hdecomp_std j)
    let R₀ : ℝ := ∑ j : Fin N, ∑ i : Fin r, |C_fam i| * ‖(fstd j i).1‖
    have hR₀_nn : 0 ≤ R₀ := Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    refine ⟨R₀, fun k hk ↦ ?_⟩
    let A : Matrix (Fin N) (Fin N) ℝ := (k : GL (Fin N) ℝ)
    let fA : Fin N → Fin N → ℝ := A
    change ‖A‖ ≤ R₀
    rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal R₀ hR₀_nn]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal R₀ hR₀_nn]
    change ∑ j : Fin N, ‖fA a j‖ ≤ R₀
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol : fA a j = (A.mulVec (Pi.single j 1)) a := by simp [fA, Matrix.mulVec_single]
    rw [hcol, ← hfstd j, Matrix.mulVec_sum, Finset.sum_apply]
    calc ‖∑ i : Fin r, (A.mulVec (fstd j i).1) a‖
        ≤ ∑ i : Fin r, ‖(A.mulVec (fstd j i).1) a‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin r, ‖A.mulVec (fstd j i).1‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm _ a
      _ ≤ ∑ i : Fin r, |C_fam i| * ‖(fstd j i).1‖ :=
          Finset.sum_le_sum fun i _ ↦
            (hC_fam i k hk (fstd j i)).trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨R₀, hR₀⟩ := hK₀_mat_bdd
  have hK₀_img_closed : IsClosed ((fun k : G ↦ (k : GL (Fin N) ℝ)) '' (K₀ : Set G)) :=
    hG_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hK₀_closed
  have hK₀_img_comp : IsCompact ((fun k : G ↦ (k : GL (Fin N) ℝ)) '' (K₀ : Set G)) := by
    refine isCompact_gl_of_isClosed_det_one_bounded (R := R₀) hK₀_img_closed ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨hG_det k, hR₀ k hk⟩
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr hK₀_img_comp

/-- On a nontrivial finite-dimensional real normed space `E` equipped with a positive-definite
bilinear form `B`, every map `f : E → E` preserving `X ↦ B X X` has `‖f X‖ ≤ C * ‖X‖` for a uniform
constant `C ≥ 0` depending only on `E` and `B`. -/
private theorem exists_norm_bound_of_bilinForm_posDef {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (B : LinearMap.BilinForm ℝ E) (hB_pos : ∀ X : E, X ≠ 0 → 0 < B X X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → E), (∀ X, B (f X) (f X) = B X X) → ∀ X : E, ‖f X‖ ≤ C * ‖X‖ := by
  let bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let Q : E → ℝ := fun X ↦ B X X
  have hQ_cont : Continuous Q := by
    have hQ_eq : Q = fun X ↦ ∑ i, ∑ j,
        bE.coord i X * bE.coord j X * B (bE j) (bE i) := by
      ext X
      simp only [Q]
      conv_lhs => rw [← bE.sum_repr X]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change bE.repr X i * (bE.repr X j * B (bE j) (bE i)) =
        bE.repr X i * bE.repr X j * B (bE j) (bE i)
      ring
    rw [hQ_eq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((bE.coord i).continuous_of_finiteDimensional.mul
      (bE.coord j).continuous_of_finiteDimensional).mul continuous_const
  have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨X₀, hX₀⟩ := exists_ne (0 : E)
    refine ⟨‖X₀‖⁻¹ • X₀, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg X₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX₀)]
  have hsph_comp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨Xmin, hXmin_sph, hXmin⟩ := hsph_comp.exists_isMinOn hsph_ne hQ_cont.continuousOn
  obtain ⟨Xmax, _, hXmax⟩ := hsph_comp.exists_isMaxOn hsph_ne hQ_cont.continuousOn
  have hXmin_norm : ‖Xmin‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hXmin_sph
  have hXmin_ne : Xmin ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hXmin_norm; norm_num at hXmin_norm
  have hm_pos : 0 < Q Xmin := hB_pos Xmin hXmin_ne
  have hQ_bounds : ∀ X : E, Q Xmin * ‖X‖ ^ 2 ≤ Q X ∧ Q X ≤ Q Xmax * ‖X‖ ^ 2 := by
    intro X
    by_cases hX0 : X = 0
    · subst hX0; simp [Q]
    · have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
      let u : E := ‖X‖⁻¹ • X
      have hu_sph : u ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      have hQu : Q u = ‖X‖⁻¹ ^ 2 * Q X := by
        simp only [Q, u, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      have hlo : Q Xmin ≤ ‖X‖⁻¹ ^ 2 * Q X := hQu ▸ hXmin hu_sph
      have hhi : ‖X‖⁻¹ ^ 2 * Q X ≤ Q Xmax := hQu ▸ hXmax hu_sph
      have hsq : 0 < ‖X‖ ^ 2 := sq_pos_of_pos hn
      have hcancel : ‖X‖⁻¹ ^ 2 * Q X * ‖X‖ ^ 2 = Q X := by
        have h1 : ‖X‖⁻¹ ^ 2 * ‖X‖ ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hn.ne', one_pow]
        calc ‖X‖⁻¹ ^ 2 * Q X * ‖X‖ ^ 2 = (‖X‖⁻¹ ^ 2 * ‖X‖ ^ 2) * Q X := by ring
          _ = Q X := by rw [h1, one_mul]
      exact ⟨hcancel ▸ mul_le_mul_of_nonneg_right hlo hsq.le,
        hcancel ▸ mul_le_mul_of_nonneg_right hhi hsq.le⟩
  have hM_nonneg : 0 ≤ Q Xmax := by
    have h1 := (hQ_bounds Xmin).1
    have h2 := (hQ_bounds Xmin).2
    rw [hXmin_norm, one_pow, mul_one] at h1 h2
    linarith
  refine ⟨Real.sqrt (Q Xmax / Q Xmin), Real.sqrt_nonneg _, fun f hf X ↦ ?_⟩
  have hQ_eq : Q (f X) = Q X := hf X
  have hsq : Q Xmin * ‖f X‖ ^ 2 ≤ Q Xmax * ‖X‖ ^ 2 :=
    (hQ_bounds (f X)).1.trans (hQ_eq ▸ (hQ_bounds X).2)
  have hsq' : ‖f X‖ ^ 2 ≤ (Q Xmax / Q Xmin) * ‖X‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; linarith
  have hrt := Real.sqrt_le_sqrt hsq'
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hM_nonneg hm_pos.le),
    Real.sqrt_sq (norm_nonneg _)] at hrt
  exact hrt

/-- If two real matrices `A, B` commute, then `exp A * B * exp (-A) = B`. -/
private lemma exp_conj_eq_self_of_commute {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hAB : Commute A B) :
    NormedSpace.exp A * B * NormedSpace.exp (-A) = B := by
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) * B) (NormedSpace.exp A * B) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_right B
  have h2 : HasSum (fun n : ℕ ↦ B * ((n.factorial : ℝ)⁻¹ • A ^ n)) (B * NormedSpace.exp A) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_left B
  have hterm : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) * B) =
      fun n : ℕ ↦ B * ((n.factorial : ℝ)⁻¹ • A ^ n) := funext fun n ↦ by
    rw [smul_mul_assoc, mul_smul_comm, (hAB.pow_left n).eq]
  have hcomm : NormedSpace.exp A * B = B * NormedSpace.exp A := h1.unique (hterm ▸ h2)
  calc NormedSpace.exp A * B * NormedSpace.exp (-A)
      = B * NormedSpace.exp A * NormedSpace.exp (-A) := by rw [hcomm]
    _ = B * (NormedSpace.exp A * NormedSpace.exp (-A)) := mul_assoc _ _ _
    _ = B * NormedSpace.exp (A + -A) := by
        rw [NormedSpace.exp_add_of_commute (Commute.neg_right rfl)]
    _ = B := by rw [add_neg_cancel, NormedSpace.exp_zero, mul_one]

/-- Adjoint automorphism of `Lie(G)` induced by `g : G`. -/
private noncomputable def adLieEquiv {N : ℕ} (G : Subgroup (GL (Fin N) ℝ)) (g : G) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G ≃ₗ⁅ℝ⁆
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G where
  toFun X := ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g.1 X.1,
    TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer g.2) X.2⟩
  invFun X := ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g⁻¹.1 X.1,
    TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer g⁻¹.2) X.2⟩
  left_inv X := Subtype.ext <|
    (unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)).injective <| by
      change unitsLieAlgebraEquiv (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g⁻¹.1
        (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g.1 X.1)) =
        unitsLieAlgebraEquiv X.1
      rw [TauCeti.Lie.unitsLieAlgebraEquiv_Ad, TauCeti.Lie.unitsLieAlgebraEquiv_Ad,
        Subgroup.coe_inv, inv_inv, ← mul_assoc, ← mul_assoc, g.1.inv_mul, one_mul,
        mul_assoc, g.1.inv_mul, mul_one]
  right_inv X := Subtype.ext <|
    (unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)).injective <| by
      change unitsLieAlgebraEquiv (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g.1
        (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g⁻¹.1 X.1)) =
        unitsLieAlgebraEquiv X.1
      rw [TauCeti.Lie.unitsLieAlgebraEquiv_Ad, TauCeti.Lie.unitsLieAlgebraEquiv_Ad,
        Subgroup.coe_inv, inv_inv, ← mul_assoc, ← mul_assoc, g.1.mul_inv, one_mul,
        mul_assoc, g.1.mul_inv, mul_one]
  map_add' X Y := Subtype.ext (map_add _ X.1 Y.1)
  map_smul' c X := Subtype.ext (map_smul _ c X.1)
  map_lie' {X Y} := Subtype.ext (LieHom.map_lie _ X.1 Y.1)

private theorem adLieEquiv_apply {N : ℕ} (G : Subgroup (GL (Fin N) ℝ)) (g : G)
    (X : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G) :
    adLieEquiv G g X = ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) g.1 X.1,
      TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer g.2) X.2⟩ := rfl

/-- Subgroup of `G` whose adjoint action fixes an ideal `𝔟 ◁ Lie(G)` pointwise. -/
private noncomputable def adFixSubgroup {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (𝔟 : LieIdeal ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G)) :
    Subgroup G where
  carrier := {k : G | ∀ Y ∈ 𝔟, adLieEquiv G k Y = Y}
  one_mem' Y _ := Subtype.ext <|
    (unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)).injective <| by
      change unitsLieAlgebraEquiv
        (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (1 : GL (Fin N) ℝ) Y.1) = _
      rw [TauCeti.Lie.unitsLieAlgebraEquiv_Ad]
      simp only [inv_one, Units.val_one, one_mul, mul_one]
  mul_mem' {a b} ha hb Y hY := by
    have hmul : adLieEquiv G (a * b) Y = adLieEquiv G a (adLieEquiv G b Y) :=
      Subtype.ext <| (unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)).injective <| by
        change unitsLieAlgebraEquiv (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
          (a * b : G).1 Y.1) = unitsLieAlgebraEquiv
            (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) a.1 (adLieEquiv G b Y).1)
        rw [TauCeti.Lie.unitsLieAlgebraEquiv_Ad, TauCeti.Lie.unitsLieAlgebraEquiv_Ad,
          show (adLieEquiv G b Y).1 =
            TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) b.1 Y.1 from rfl,
          TauCeti.Lie.unitsLieAlgebraEquiv_Ad]
        simp only [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, mul_assoc]
    rw [hmul, hb Y hY, ha Y hY]
  inv_mem' {a} ha Y hY := by
    have h1 := congrArg (adLieEquiv G a⁻¹) (ha Y hY)
    exact h1.symm.trans ((adLieEquiv G a).symm_apply_apply Y)

/-- `adFixSubgroup G 𝔟` is closed, normal in `G`, and infinite whenever `𝔟` has a nontrivial
complementary ideal `𝔞`. -/
private theorem adFixSubgroup_props {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (𝔞 𝔟 : LieIdeal ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (hcompl : IsCompl 𝔞 𝔟) [Nontrivial 𝔞] :
    (adFixSubgroup G 𝔟).Normal ∧ IsClosed (adFixSubgroup G 𝔟 : Set G) ∧
      ¬ (adFixSubgroup G 𝔟 : Set G).Finite := by
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  let eU := unitsLieAlgebraEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  have hAd_mat (g : G) (X : 𝔤) :
      eU (adLieEquiv G g X).1 =
        ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * eU X.1 *
          (((g : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) :=
    TauCeti.Lie.unitsLieAlgebraEquiv_Ad (g : GL (Fin N) ℝ) X.1
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun k hk g ↦ ?_⟩
    intro Y hY
    have hgY : adLieEquiv G g⁻¹ Y ∈ 𝔟 :=
      ad_preserves_ideal_of_connected G hG_closed hG_conn 𝔟 g⁻¹ Y hY
    have hmul3 : adLieEquiv G (g * k * g⁻¹) Y =
        adLieEquiv G g (adLieEquiv G k (adLieEquiv G g⁻¹ Y)) :=
      Subtype.ext <| eU.injective <| by
        rw [hAd_mat, hAd_mat, hAd_mat, hAd_mat]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv,
          Units.val_mul, mul_assoc]
    rw [hmul3, hk _ hgY]
    exact (adLieEquiv G g).apply_symm_apply Y
  · have hset : (adFixSubgroup G 𝔟 : Set G) =
        ⋂ Y : 𝔟, {k : G | eU (adLieEquiv G k Y.1).1 = eU Y.1.1} := by
      ext k
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h Y ↦ congrArg (fun Z : 𝔤 ↦ eU Z.1) (h Y.1 Y.2),
        fun h Y hY ↦ Subtype.ext (eU.injective (h ⟨Y, hY⟩))⟩
    rw [hset]
    refine isClosed_iInter fun Y ↦ isClosed_eq ?_ continuous_const
    have hval : Continuous (fun k : G ↦ ((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) :=
      (Units.continuous_val : Continuous (fun u : GL (Fin N) ℝ ↦
        (u : Matrix (Fin N) (Fin N) ℝ))).comp continuous_subtype_val
    have hfun : (fun k : G ↦ eU (adLieEquiv G k Y.1).1) =
        fun (k : G) ↦ ((k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * eU Y.1.1 *
          (((k : GL (Fin N) ℝ)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) :=
      funext fun k ↦ hAd_mat k Y.1
    rw [hfun]
    exact (hval.mul continuous_const).mul
      ((Units.continuous_val : Continuous (fun u : GL (Fin N) ℝ ↦
        (u : Matrix (Fin N) (Fin N) ℝ))).comp (continuous_inv.comp continuous_subtype_val))
  · intro hfin
    obtain ⟨X₀, hX₀_ne⟩ := exists_ne (0 : 𝔞)
    have hX₀_𝔤_ne : (X₀ : 𝔤) ≠ 0 := fun h0 ↦ hX₀_ne (Subtype.ext h0)
    have hX₀_amb_ne : ((X₀ : 𝔤) : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (GL (Fin N) ℝ)) ≠ 0 := fun h0 ↦ hX₀_𝔤_ne (Subtype.ext h0)
    have hcomm0 : ∀ Y ∈ 𝔟, eU (X₀ : 𝔤).1 * eU Y.1 - eU Y.1 * eU (X₀ : 𝔤).1 = 0 := by
      intro Y hY
      have hbr_a : ⁅(X₀ : 𝔤), Y⁆ ∈ 𝔞 := by
        rw [← neg_neg ⁅(X₀ : 𝔤), Y⁆, lie_skew]
        exact neg_mem (LieSubmodule.lie_mem 𝔞 X₀.2)
      have hbr : ⁅(X₀ : 𝔤), Y⁆ ∈ 𝔞 ⊓ 𝔟 := ⟨hbr_a, LieSubmodule.lie_mem 𝔟 hY⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbr
      have hbr_amb : ⁅(X₀ : 𝔤).1, Y.1⁆ = 0 := congrArg Subtype.val hbr
      rw [← unitsLieAlgebraEquiv_bracket (X₀ : 𝔤).1 Y.1, hbr_amb, map_zero]
    have hline : ∀ t : ℝ,
        lieExp (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (t • (X₀ : 𝔤).1) ∈
          (adFixSubgroup G 𝔟).map G.subtype := by
      intro t
      have hmemG : lieExp (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (t • (X₀ : 𝔤).1) ∈ G :=
        TauCeti.Lie.lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hG_closed (X₀ : 𝔤).2 t
      refine ⟨⟨_, hmemG⟩, ?_, rfl⟩
      intro Y hY
      apply Subtype.ext; apply eU.injective
      rw [hAd_mat]
      have hpos : ((lieExp (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (t • (X₀ : 𝔤).1) :
          GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
          NormedSpace.exp (t • eU (X₀ : 𝔤).1) := by
        rw [lieExp_eq_expUnit, TauCeti.expUnit_coe, map_smul]
      have hneg : (((lieExp (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (t • (X₀ : 𝔤).1))⁻¹ :
          GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
          NormedSpace.exp (-(t • eU (X₀ : 𝔤).1)) := by
        rw [← lieExp_neg, lieExp_eq_expUnit, TauCeti.expUnit_coe, map_neg, map_smul]
      rw [hpos, hneg]
      refine exp_conj_eq_self_of_commute ?_
      change (t • eU (X₀ : 𝔤).1) * eU Y.1 = eU Y.1 * (t • eU (X₀ : 𝔤).1)
      rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.mp (hcomm0 Y hY)]
    have hmem_lie : (X₀ : 𝔤).1 ∈ TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) ((adFixSubgroup G 𝔟).map G.subtype) :=
      TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall hline
    have hfin_map : (((adFixSubgroup G 𝔟).map G.subtype : Subgroup (GL (Fin N) ℝ)) :
        Set (GL (Fin N) ℝ)).Finite := by
      simpa [Subgroup.coe_map] using hfin.image (fun g : G ↦ (g : GL (Fin N) ℝ))
    have hbot := TauCeti.Lie.lieSubalgebraOfSubgroup_eq_bot_of_countable
      (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) hfin_map.countable
    rw [hbot, LieSubalgebra.mem_bot] at hmem_lie
    exact hX₀_amb_ne hmem_lie

/-- Continuous linear projections associated with complementary submodules of a finite-dimensional
real normed space. -/
private theorem exists_proj_of_isCompl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : Submodule ℝ E) (hAB : IsCompl A B) :
    ∃ pA pB : E →L[ℝ] E, (∀ x, pA x ∈ A) ∧ (∀ x, pB x ∈ B) ∧ ∀ x, x = pA x + pB x := by
  let e := Submodule.prodEquivOfIsCompl A B hAB
  let pA : E →L[ℝ] E := (A.subtype.comp ((LinearMap.fst ℝ A B).comp e.symm.toLinearMap))
    |>.toContinuousLinearMap
  let pB : E →L[ℝ] E := (B.subtype.comp ((LinearMap.snd ℝ A B).comp e.symm.toLinearMap))
    |>.toContinuousLinearMap
  refine ⟨pA, pB, fun x ↦ (e.symm x).1.2, fun x ↦ (e.symm x).2.2, fun x ↦ ?_⟩
  exact (e.apply_symm_apply x).symm

/-- Uniform norm bound on `adLieEquiv G k` restricted to a nontrivial ideal `𝔞 ◁ Lie(G)` whose
Killing form is negative-definite. -/
private theorem adLieEquiv_norm_le_on_ideal {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (𝔞 : LieIdeal ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    [Nontrivial 𝔞]
    (hkill_neg : ∀ X : 𝔞, X ≠ 0 → killingForm ℝ 𝔞 X X < 0) :
    ∃ C𝔞 : ℝ, 0 ≤ C𝔞 ∧ ∀ (k : G) (X : 𝔞), ‖adLieEquiv G k X.1‖ ≤ C𝔞 * ‖X.1‖ := by
  have _ : FiniteDimensional ℝ 𝔞 := FiniteDimensional.finiteDimensional_submodule 𝔞.toSubmodule
  obtain ⟨C𝔞, hC𝔞_nn, hC𝔞⟩ := exists_norm_bound_of_bilinForm_posDef
    (-killingForm ℝ 𝔞) (fun X hX ↦ by simpa using neg_pos.mpr (hkill_neg X hX))
  refine ⟨C𝔞, hC𝔞_nn, fun k X ↦ ?_⟩
  let Ad𝔞 : 𝔞 ≃ₗ⁅ℝ⁆ 𝔞 :=
    { toFun := fun Z ↦
        ⟨adLieEquiv G k Z.1, ad_preserves_ideal_of_connected G hG_closed hG_conn 𝔞 k Z.1 Z.2⟩
      invFun := fun Z ↦
        ⟨adLieEquiv G k⁻¹ Z.1,
          ad_preserves_ideal_of_connected G hG_closed hG_conn 𝔞 k⁻¹ Z.1 Z.2⟩
      left_inv := fun Z ↦ Subtype.ext ((adLieEquiv G k).symm_apply_apply Z.1)
      right_inv := fun Z ↦ Subtype.ext ((adLieEquiv G k).apply_symm_apply Z.1)
      map_add' := fun Z₁ Z₂ ↦ Subtype.ext (map_add (adLieEquiv G k) Z₁.1 Z₂.1)
      map_smul' := fun c Z ↦ Subtype.ext (map_smul (adLieEquiv G k) c Z.1)
      map_lie' := fun {Z₁ Z₂} ↦ Subtype.ext ((adLieEquiv G k).map_lie Z₁.1 Z₂.1) }
  have hpres : ∀ Z : 𝔞, (-killingForm ℝ 𝔞) (Ad𝔞 Z) (Ad𝔞 Z) = (-killingForm ℝ 𝔞) Z Z := fun Z ↦ by
    simp only [LinearMap.neg_apply, LieAlgebra.killingForm_of_equiv_apply]
  exact hC𝔞 Ad𝔞 hpres X

/-- Uniform norm bound for a family of linear maps on `E = A ⊕ B` that are uniformly bounded on `A`
and fix `B` pointwise. -/
private theorem norm_bound_family_of_compl {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : Submodule ℝ E) (hAB : IsCompl A B)
    (T : ι → E →ₗ[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i, ∀ x ∈ A, ‖T i x‖ ≤ C * ‖x‖) (hB : ∀ i, ∀ x ∈ B, T i x = x) :
    ∃ C_ad : ℝ, ∀ i x, ‖T i x‖ ≤ C_ad * ‖x‖ := by
  obtain ⟨pA, pB, hpA, hpB, hdecomp⟩ := exists_proj_of_isCompl A B hAB
  refine ⟨C * ‖pA‖ + ‖pB‖, fun i x ↦ ?_⟩
  have hstep : T i x = T i (pA x) + pB x := by
    rw [← hB i (pB x) (hpB x), ← map_add, ← hdecomp x]
  rw [hstep]
  calc ‖T i (pA x) + pB x‖
      ≤ ‖T i (pA x)‖ + ‖pB x‖ := norm_add_le _ _
    _ ≤ C * ‖pA x‖ + ‖pB x‖ := add_le_add (hA i (pA x) (hpA x)) le_rfl
    _ ≤ C * (‖pA‖ * ‖x‖) + ‖pB‖ * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (pA.le_opNorm x) hC) (pB.le_opNorm x)
    _ = (C * ‖pA‖ + ‖pB‖) * ‖x‖ := by ring

/-- Uniform operator-norm bound on `Ad(k)` for `k ∈ adFixSubgroup G 𝔟` when `𝔞` complements `𝔟`
and has negative-definite Killing form. -/
private theorem adFixSubgroup_ad_bounded {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (𝔞 𝔟 : LieIdeal ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (hcompl : IsCompl 𝔞 𝔟) [Nontrivial 𝔞]
    (hkill_neg : ∀ X : 𝔞, X ≠ 0 → killingForm ℝ 𝔞 X X < 0) :
    ∃ C_ad : ℝ, ∀ k ∈ adFixSubgroup G 𝔟,
      ∀ X : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G,
        ‖(⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) k.1 X.1,
          TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer k.2) X.2⟩ :
          TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G)‖ ≤
          C_ad * ‖X‖ := by
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  have _ : FiniteDimensional ℝ 𝔤.toSubmodule := inferInstance
  obtain ⟨C𝔞, hC𝔞_nn, hAd_𝔞_le⟩ :=
    adLieEquiv_norm_le_on_ideal G hG_closed hG_conn 𝔞 hkill_neg
  let toG : 𝔤.toSubmodule → 𝔤 := fun X ↦ ⟨X.1, X.2⟩
  let A : Submodule ℝ 𝔤.toSubmodule :=
    { carrier := {X | toG X ∈ 𝔞}
      zero_mem' := 𝔞.zero_mem
      add_mem' := fun hx hy ↦ 𝔞.add_mem hx hy
      smul_mem' := fun c _ hx ↦ 𝔞.smul_mem c hx }
  let B : Submodule ℝ 𝔤.toSubmodule :=
    { carrier := {X | toG X ∈ 𝔟}
      zero_mem' := 𝔟.zero_mem
      add_mem' := fun hx hy ↦ 𝔟.add_mem hx hy
      smul_mem' := fun c _ hx ↦ 𝔟.smul_mem c hx }
  have hAB : IsCompl A B := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro X ⟨hXA, hXB⟩
      have h0 : toG X ∈ 𝔞 ⊓ 𝔟 := ⟨hXA, hXB⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at h0
      exact Subtype.ext (congrArg Subtype.val h0)
    · rw [codisjoint_iff, eq_top_iff]
      intro X _
      have hmem : toG X ∈ 𝔞 ⊔ 𝔟 := by rw [hcompl.sup_eq_top]; trivial
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hmem
      obtain ⟨y, hy, z, hz, hyz⟩ := hmem
      exact Submodule.mem_sup.mpr ⟨⟨y.1, y.2⟩, hy, ⟨z.1, z.2⟩, hz,
        Subtype.ext (congrArg Subtype.val hyz)⟩
  let T (k : adFixSubgroup G 𝔟) : 𝔤.toSubmodule →ₗ[ℝ] 𝔤.toSubmodule :=
    { toFun := fun X ↦ ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) k.1.1 X.1,
        TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer k.1.2) X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add _ X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul _ c X.1) }
  have hTA : ∀ k : adFixSubgroup G 𝔟, ∀ X ∈ A, ‖T k X‖ ≤ C𝔞 * ‖X‖ := fun k X hX ↦
    hAd_𝔞_le k.1 ⟨toG X, hX⟩
  have hTB : ∀ k : adFixSubgroup G 𝔟, ∀ X ∈ B, T k X = X := fun k X hX ↦
    Subtype.ext (congrArg Subtype.val (k.2 (toG X) hX))
  obtain ⟨C_ad, hC_ad⟩ := norm_bound_family_of_compl A B hAB T hC𝔞_nn hTA hTB
  exact ⟨C_ad, fun k hk X ↦ hC_ad ⟨k, hk⟩ ⟨X.1, X.2⟩⟩

/-- If a simple ideal `𝔞 ◁ Lie(G)` has negative-definite Killing form, then `G` admits an infinite
compact normal subgroup. -/
private theorem exists_infinite_compact_normal_of_negDef_ideal {N : ℕ}
    (G : Subgroup (GL (Fin N) ℝ)) (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (𝔞 : LieIdeal ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (h𝔞_atom : IsAtom 𝔞)
    (hkill_neg : ∀ X : 𝔞, X ≠ 0 → killingForm ℝ 𝔞 X X < 0) :
    ∃ K₀ : Subgroup G, K₀.Normal ∧ IsCompact (K₀ : Set G) ∧ ¬ (K₀ : Set G).Finite := by
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  have _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule 𝔤.toSubmodule
  have _ : LieAlgebra.IsSemisimple ℝ 𝔤 := hss
  have _ : LieAlgebra.HasTrivialRadical ℝ 𝔤 := LieAlgebra.IsSemisimple.instHasTrivialRadical
  have _ : LieAlgebra.IsKilling ℝ 𝔤 := LieAlgebra.HasTrivialRadical.instIsKilling ℝ 𝔤
  have _ : LieAlgebra.IsSimple ℝ 𝔞 := LieAlgebra.IsSemisimple.isSimple_of_isAtom 𝔞 h𝔞_atom
  have _ : Nontrivial 𝔞 := LieAlgebra.IsSimple.nontrivial ℝ 𝔞
  let 𝔟 : LieIdeal ℝ 𝔤 := 𝔞.killingCompl
  have hcompl : IsCompl 𝔞 𝔟 := 𝔞.isCompl_killingCompl
  obtain ⟨hK₀_norm, hK₀_closed, hK₀_inf⟩ := adFixSubgroup_props G hG_closed hG_conn 𝔞 𝔟 hcompl
  obtain ⟨C_ad, hAd_bdd⟩ := adFixSubgroup_ad_bounded G hG_closed hG_conn 𝔞 𝔟 hcompl hkill_neg
  exact ⟨adFixSubgroup G 𝔟, hK₀_norm,
    isCompact_of_ad_bounded G hG_closed hG_conn hss (adFixSubgroup G 𝔟) hK₀_closed hAd_bdd,
    hK₀_inf⟩

/-- Any continuous homomorphism from a closed connected semisimple subgroup `G ≤ GL (Fin N) ℝ`
with no infinite compact normal subgroups into a compact real Lie group `K` is trivial. -/
private theorem trivial_of_hom_to_compact {N : ℕ}
    (G : Subgroup (GL (Fin N) ℝ)) (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (hnc : ∀ K : Subgroup G, K.Normal → IsCompact (K : Set G) → (K : Set G).Finite)
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
    [ChartedSpace E_G G] [LieGroup 𝓘(ℝ, E_G) ∞ G] [ConnectedSpace G]
    (eG : LeftInvariantDerivation 𝓘(ℝ, E_G) G ≃ₗ⁅ℝ⁆
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G)
    {E_K K : Type*} [NormedAddCommGroup E_K] [NormedSpace ℝ E_K] [FiniteDimensional ℝ E_K]
    [TopologicalSpace K] [CompactSpace K] [ChartedSpace E_K K] [Group K]
    [LieGroup 𝓘(ℝ, E_K) ∞ K]
    (ρ₀_K : G →ₜ* K) :
    ∀ g : G, ρ₀_K g = 1 := by
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  have _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule 𝔤.toSubmodule
  have _ : LieAlgebra.IsSemisimple ℝ 𝔤 := hss
  let dρ : LeftInvariantDerivation 𝓘(ℝ, E_G) G →ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E_K) K :=
    ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_K)) ρ₀_K
  let φ : 𝔤 →ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E_K) K := dρ.comp eG.symm.toLieHom
  by_cases hφ0 : φ = 0
  · let triv : G →ₜ* K :=
      { toFun := fun _ ↦ 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ (mul_one 1).symm
        continuous_toFun := continuous_const }
    have hdρ0 : dρ = 0 := LieHom.ext fun X ↦ by
      have := congrArg (fun g : 𝔤 →ₗ⁅ℝ⁆ _ ↦ g (eG X)) hφ0
      simpa [φ] using this
    have htriv0 : ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_K)) triv = 0 :=
      LieHom.ext fun X ↦ by
        let _ : T2Space G := (𝓘(ℝ, E_G)).t2Space_of_lieGroup ∞
        let _ : T2Space K := (𝓘(ℝ, E_K)).t2Space_of_lieGroup ∞
        apply oneParameterSubgroup_injective (I := 𝓘(ℝ, E_K)) (G := K)
        refine ContinuousMonoidHom.ext fun t ↦ ?_
        have h1 : oneParameterSubgroup
            (ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_K)) triv X) t = 1 := by
          rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, ← map_smul,
            ← ContinuousMonoidHom.map_lieExp (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_K)) triv]
          rfl
        have h2 : oneParameterSubgroup (0 : LeftInvariantDerivation 𝓘(ℝ, E_K) K) t = 1 := by
          rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, smul_zero, lieExp_zero]
        exact h1.trans h2.symm
    have heq : ρ₀_K = triv :=
      ContinuousMonoidHom.lieMap_injective (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_K))
        (hdρ0.trans htriv0.symm)
    intro g
    exact DFunLike.congr_fun heq g
  · exfalso
    have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦ hφ0 <| LieHom.ext fun X ↦
      LieHom.mem_ker.mp (htop ▸ LieSubmodule.mem_top X)
    have hex_atom : ∃ 𝔞 : LieIdeal ℝ 𝔤, IsAtom 𝔞 ∧ ¬ (𝔞 ≤ φ.ker) := by
      by_contra hall
      push Not at hall
      apply hker_ne_top
      rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := 𝔤)]
      exact sSup_le hall
    obtain ⟨𝔞, h𝔞_atom, h𝔞_not_le⟩ := hex_atom
    have _ : FiniteDimensional ℝ 𝔞 := FiniteDimensional.finiteDimensional_submodule 𝔞.toSubmodule
    have _ : LieAlgebra.IsSimple ℝ 𝔞 := LieAlgebra.IsSemisimple.isSimple_of_isAtom 𝔞 h𝔞_atom
    let f : 𝔞 →ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E_K) K := φ.comp 𝔞.incl
    have hf_ne0 : f ≠ 0 := fun h0 ↦ h𝔞_not_le fun x hx ↦ by
      have := congrArg (fun g : 𝔞 →ₗ⁅ℝ⁆ _ ↦ g ⟨x, hx⟩) h0
      simpa [f, LieHom.mem_ker] using this
    have hf_ker_bot : f.ker = ⊥ := by
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top f.ker with hbot | htop
      · exact hbot
      · exfalso; exact hf_ne0 <| LieHom.ext fun x ↦
          LieHom.mem_ker.mp (htop ▸ LieSubmodule.mem_top x)
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have hmem : x - y ∈ f.ker := by rw [LieHom.mem_ker, map_sub, hxy, sub_self]
      rw [hf_ker_bot, LieSubmodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    obtain ⟨B_K, hinv_K, hsymm_K, hpos_K, _⟩ :=
      TauCeti.Lie.exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace
        (I := 𝓘(ℝ, E_K)) (G := K)
    let B𝔞 : LinearMap.BilinForm ℝ 𝔞 := B_K.compl₁₂ f.toLinearMap f.toLinearMap
    have hsymm𝔞 : B𝔞.IsSymm := hsymm_K.compl₁₂ f.toLinearMap
    have hpos𝔞 : B𝔞.toQuadraticMap.PosDef :=
      B_K.posDef_toQuadraticMap_compl₁₂ hpos_K f.toLinearMap hf_inj
    have hinv𝔞 : B𝔞.lieInvariant 𝔞 := hinv_K.compl₁₂ f
    have hkill_neg : ∀ X : 𝔞, X ≠ 0 → killingForm ℝ 𝔞 X X < 0 := fun X hX ↦ by
      refine B𝔞.killingForm_self_neg_of_posDef_of_notMem_center hsymm𝔞 hpos𝔞 hinv𝔞 X ?_
      rw [LieAlgebra.center_eq_bot ℝ 𝔞, LieSubmodule.mem_bot]
      exact hX
    obtain ⟨K₀, hK₀_norm, hK₀_comp, hK₀_inf⟩ :=
      exists_infinite_compact_normal_of_negDef_ideal G hG_closed hG_conn hss 𝔞 h𝔞_atom hkill_neg
    exact hK₀_inf (hnc K₀ hK₀_norm hK₀_comp)

/-- **Compact-factor exclusion**: if `G ≤ GL (Fin N) ℝ` is closed, connected, has semisimple Lie
algebra, and has no infinite compact normal subgroups, then any continuous homomorphism
`ρ₀ : G →ₜ* GL (Fin d) ℝ` (`0 < d`) whose projective image is precompact is trivial. -/
theorem trivial_of_projectivelyPrecompact {N d : ℕ}
    (G : Subgroup (GL (Fin N) ℝ)) (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (hnc : ∀ K : Subgroup G, K.Normal → IsCompact (K : Set G) → (K : Set G).Finite)
    (hd : 0 < d) (ρ₀ : G →ₜ* GL (Fin d) ℝ)
    (hpre : ∀ (g : ℕ → G) (c : ℕ → ℝ), (∀ n, 0 < c n) →
      ∀ (B : Matrix (Fin d) (Fin d) ℝ), B ≠ 0 →
      Filter.Tendsto (fun n ↦ c n • ((ρ₀ (g n) : Matrix (Fin d) (Fin d) ℝ))) Filter.atTop (𝓝 B) →
      IsUnit B) :
    ∀ g : G, ρ₀ g = 1 := by
  let _ : ConnectedSpace G := isConnected_iff_connectedSpace.mp hG_conn
  let 𝔤 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G
  have _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule 𝔤.toSubmodule
  obtain ⟨dG⟩ := nonempty_embeddedLieSubgroupData hG_closed
  let _ : ChartedSpace 𝔤.toSubmodule G := dG.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔤.toSubmodule) ∞ G := dG.lieGroup
  let _ : FiniteDimensional ℝ 𝔤.toSubmodule := inferInstance
  have hperf_G :
      LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation 𝓘(ℝ, 𝔤.toSubmodule) G) 1 = ⊤ :=
    derivedSeries_one_eq_top_of_embeddedLieSubgroup G dG hss
  have hρ₀_det : ∀ g : G, (ρ₀ g : Matrix (Fin d) (Fin d) ℝ).det = 1 :=
    det_eq_one_of_derivedSeries_top hperf_G ρ₀
  let K : Subgroup (GL (Fin d) ℝ) := (MonoidHom.range ρ₀.toMonoidHom).topologicalClosure
  have hK_closed : IsClosed (K : Set (GL (Fin d) ℝ)) :=
    (MonoidHom.range ρ₀.toMonoidHom).isClosed_topologicalClosure
  have hK_comp : IsCompact (K : Set (GL (Fin d) ℝ)) :=
    isCompact_closure_range_of_det_one_precompact hd ρ₀ hρ₀_det hpre
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let ρ₀_K : G →ₜ* K :=
    { toFun := fun g ↦ ⟨ρ₀ g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (map_one ρ₀)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul ρ₀ g₁ g₂)
      continuous_toFun := ρ₀.continuous.subtype_mk _ }
  let 𝔨 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) K
  obtain ⟨dK⟩ : Nonempty (TauCeti.Lie.EmbeddedLieSubgroupData
      (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) K 𝔨.toSubmodule) :=
    ⟨TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
      (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) hK_closed⟩
  let _ : ChartedSpace 𝔨.toSubmodule K := dK.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔨.toSubmodule) ∞ K := dK.lieGroup
  let _ : FiniteDimensional ℝ 𝔨.toSubmodule := inferInstance
  intro g
  exact congrArg Subtype.val
    (trivial_of_hom_to_compact (E_K := 𝔨.toSubmodule) G hG_closed hG_conn hss hnc
      dG.lieEquivLieSubalgebraOfSubgroup ρ₀_K g)

end CompactFactorExclusion

end Dynamics
