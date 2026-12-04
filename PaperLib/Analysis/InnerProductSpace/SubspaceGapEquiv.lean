module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.TangentDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Equivalence Between Subspace Semigap and Directed Projection Gap

This module bridges `Manifold.subspaceSemigap` (defined as the unit-sphere infimal distance
`sSup_{a ∈ P, ‖a‖ = 1} Metric.infDist a Q` in a real normed space) and
`Submodule.directedProjectionGap` (`‖Qᗮ.starProjection ∘L P.starProjection‖` in an inner product
space).

1. **Gap equivalence**: When `P` and `Q` admit orthogonal projections in a real inner product space,
   `Manifold.subspaceSemigap P Q = Submodule.directedProjectionGap P Q`
   (`Manifold.subspaceSemigap_eq_directedProjectionGap`), yielding the finite-dimensional form and
   identifying `max (subspaceSemigap P Q) (subspaceSemigap Q P)` with `Submodule.projectionGap P Q`
   (`Manifold.max_subspaceSemigap_eq_projectionGap`).
2. **Transferred properties**: Characterization of vanishing semigap (`P ≤ Q`), vanishing with
   `Q = ⊤`, orthogonal-complement reversal (`subspaceSemigap Qᗮ Pᗮ = subspaceSemigap P Q`),
   dimension monotonicity and equal-dimension symmetry, equality with `Submodule.projectionGap` at
   equal finite dimension, and the `subspaceSemigap P Q < 1` orthogonality-disjointness criterion.
3. **Euclidean witnesses**: Asymmetry on a coordinate line against `⊤` (`0` vs `1`) and nontrivial
   symmetry in `(0, 1)` between the coordinate line `span {(1, 0)}` and the diagonal line
   `span {(1, 1)}` in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Manifold.subspaceSemigap_eq_directedProjectionGap`,
  `Manifold.subspaceSemigap_eq_directedProjectionGap_of_finiteDimensional`,
  `Manifold.max_subspaceSemigap_eq_projectionGap`,
  `Manifold.subspaceSemigap_eq_sup_norm_starProjection_orthogonal`.
- `Manifold.subspaceSemigap_eq_zero_iff`, `Manifold.subspaceSemigap_top_right`,
  `Manifold.subspaceSemigap_orthogonal`, `Manifold.subspaceSemigap_le_of_finrank_le`,
  `Manifold.subspaceSemigap_symm_of_finrank_eq`,
  `Manifold.subspaceSemigap_eq_projectionGap_of_finrank_eq`,
  `Manifold.disjoint_orthogonal_of_subspaceSemigap_lt_one`,
  `Manifold.subspaceSemigap_lt_one_iff`.
- `Manifold.subspaceSemigap_coordLine_top`, `Manifold.subspaceSemigap_top_coordLine`,
  `Manifold.subspaceSemigap_coordLine_diag_symm`,
  `Manifold.subspaceSemigap_coordLine_diag_pos_lt_one`.
-/

public section

open scoped RealInnerProductSpace

namespace Manifold

/-! ### Equivalence with directed and symmetric projection gaps -/

section GapEquivalence

/-- In a real inner product space, when subspaces `P` and `Q` admit orthogonal projections, the
subspace semigap `Manifold.subspaceSemigap P Q` equals `Submodule.directedProjectionGap P Q`. -/
theorem subspaceSemigap_eq_directedProjectionGap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P Q : Submodule ℝ E)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] :
    subspaceSemigap P Q = Submodule.directedProjectionGap P Q := by
  refine le_antisymm ?_ ?_
  · refine (subspaceSemigap_le_iff (Submodule.directedProjectionGap_nonneg P Q)).2 ?_
    intro a haP ha1
    rw [← norm_sub_starProjection_eq_infDist Q a, ← Q.starProjection_orthogonal_val a]
    have hle := (Submodule.directedProjectionGap_le_iff P Q
      (Submodule.directedProjectionGap_nonneg P Q)).1 le_rfl a haP
    simpa [ha1] using hle
  · refine (Submodule.directedProjectionGap_le_iff P Q (subspaceSemigap_nonneg P Q)).2 ?_
    intro u huP
    rw [Q.starProjection_orthogonal_val u, norm_sub_starProjection_eq_infDist Q u]
    exact infDist_le_subspaceSemigap_mul_norm P Q huP

/-- Finite-dimensional specialization of `Manifold.subspaceSemigap_eq_directedProjectionGap`. -/
theorem subspaceSemigap_eq_directedProjectionGap_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P Q : Submodule ℝ E) :
    subspaceSemigap P Q = Submodule.directedProjectionGap P Q :=
  subspaceSemigap_eq_directedProjectionGap P Q

/-- The maximum of the two directed subspace semigaps between `P` and `Q` equals the symmetric
projection gap `Submodule.projectionGap P Q`. -/
theorem max_subspaceSemigap_eq_projectionGap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P Q : Submodule ℝ E)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] :
    max (subspaceSemigap P Q) (subspaceSemigap Q P) = Submodule.projectionGap P Q := by
  rw [subspaceSemigap_eq_directedProjectionGap P Q,
    subspaceSemigap_eq_directedProjectionGap Q P,
    ← Submodule.projectionGap_eq_max]

/-- Expresses `Manifold.subspaceSemigap P Q` directly as the unit-sphere supremum of the
orthogonal-complement projection norm `‖Qᗮ.starProjection v‖`. -/
theorem subspaceSemigap_eq_sup_norm_starProjection_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P Q : Submodule ℝ E) [Q.HasOrthogonalProjection] :
    subspaceSemigap P Q =
      sSup ((fun v : E ↦ ‖Qᗮ.starProjection v‖) '' ((P : Set E) ∩ Metric.sphere 0 1)) := by
  rw [subspaceSemigap_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩
  · rw [← norm_sub_starProjection_eq_infDist Q a, Q.starProjection_orthogonal_val a]
  · rw [Q.starProjection_orthogonal_val a, norm_sub_starProjection_eq_infDist Q a]

end GapEquivalence

/-! ### Vanishing, orthogonal complements, and dimension comparisons -/

section TransferredProperties

/-- In a real inner product space, when `Q` admits an orthogonal projection, the subspace semigap
from `P` to `Q` vanishes if and only if `P ≤ Q`. -/
theorem subspaceSemigap_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : Submodule ℝ E} [Q.HasOrthogonalProjection] :
    subspaceSemigap P Q = 0 ↔ P ≤ Q := by
  constructor
  · intro h a haP
    have hnorm : ‖a - Q.starProjection a‖ ≤ 0 := by
      simpa [h] using norm_sub_starProjection_le_subspaceSemigap_mul_norm P Q haP
    have heq : a = Q.starProjection a := sub_eq_zero.1 (norm_le_zero_iff.1 hnorm)
    rw [heq]
    exact Q.starProjection_apply_mem a
  · intro hPQ
    exact le_antisymm
      ((subspaceSemigap_mono_left hPQ).trans_eq (subspaceSemigap_self Q))
      (subspaceSemigap_nonneg P Q)

/-- The subspace semigap from any subspace `P` to the whole space `⊤` is `0`. -/
theorem subspaceSemigap_top_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) :
    subspaceSemigap P ⊤ = 0 := by
  refine le_antisymm ?_ (subspaceSemigap_nonneg P ⊤)
  refine (subspaceSemigap_le_iff le_rfl).2 fun a _ _ ↦ ?_
  rw [Metric.infDist_zero_of_mem trivial]

/-- Passing to orthogonal complements reverses the arguments of `Manifold.subspaceSemigap`. -/
theorem subspaceSemigap_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] :
    subspaceSemigap Qᗮ Pᗮ = subspaceSemigap P Q := by
  rw [subspaceSemigap_eq_directedProjectionGap Qᗮ Pᗮ,
    subspaceSemigap_eq_directedProjectionGap P Q,
    Submodule.directedProjectionGap_orthogonal]

/-- If `Q` is finite-dimensional with `Module.finrank ℝ Q ≤ Module.finrank ℝ P` and `P` admits an
orthogonal projection, then `subspaceSemigap Q P ≤ subspaceSemigap P Q`. -/
theorem subspaceSemigap_le_of_finrank_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P Q : Submodule ℝ E}
    [P.HasOrthogonalProjection] [FiniteDimensional ℝ Q]
    (h : Module.finrank ℝ Q ≤ Module.finrank ℝ P) :
    subspaceSemigap Q P ≤ subspaceSemigap P Q := by
  rw [subspaceSemigap_eq_directedProjectionGap Q P,
    subspaceSemigap_eq_directedProjectionGap P Q]
  exact Submodule.directedProjectionGap_le_directedProjectionGap_of_finrank_le P Q h

/-- For finite-dimensional subspaces of equal dimension, `Manifold.subspaceSemigap` is symmetric. -/
theorem subspaceSemigap_symm_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P Q : Submodule ℝ E}
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (h : Module.finrank ℝ P = Module.finrank ℝ Q) :
    subspaceSemigap P Q = subspaceSemigap Q P := by
  rw [subspaceSemigap_eq_directedProjectionGap P Q,
    subspaceSemigap_eq_directedProjectionGap Q P]
  exact Submodule.directedProjectionGap_comm_of_finrank_eq P Q h

/-- For finite-dimensional subspaces of equal dimension, `Manifold.subspaceSemigap P Q` equals the
symmetric projection gap `Submodule.projectionGap P Q`. -/
theorem subspaceSemigap_eq_projectionGap_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P Q : Submodule ℝ E}
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (h : Module.finrank ℝ P = Module.finrank ℝ Q) :
    subspaceSemigap P Q = Submodule.projectionGap P Q := by
  rw [subspaceSemigap_eq_directedProjectionGap P Q,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq P Q h]

/-- If `subspaceSemigap P Q < 1`, then no nonzero vector of `P` is orthogonal to `Q`. -/
theorem disjoint_orthogonal_of_subspaceSemigap_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P Q : Submodule ℝ E} (h : subspaceSemigap P Q < 1) :
    Disjoint P Qᗮ := by
  refine Submodule.disjoint_def.2 fun x hxP hxQ ↦ ?_
  have hle : Metric.infDist x (Q : Set E) ≤ subspaceSemigap P Q * ‖x‖ :=
    infDist_le_subspaceSemigap_mul_norm P Q hxP
  have hge : ‖x‖ ≤ Metric.infDist x (Q : Set E) := by
    refine (Metric.le_infDist ⟨0, Q.zero_mem⟩).2 fun y hyQ ↦ ?_
    rw [dist_eq_norm]
    have hinner : ⟪x, y⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hyQ hxQ
    have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, hinner]
      nlinarith [sq_nonneg ‖y‖]
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  exact norm_eq_zero.1 <| le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x)

/-- In a finite-dimensional real inner product space, `subspaceSemigap P Q < 1` if and only if
`Disjoint P Qᗮ`. -/
theorem subspaceSemigap_lt_one_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} :
    subspaceSemigap P Q < 1 ↔ Disjoint P Qᗮ := by
  refine ⟨disjoint_orthogonal_of_subspaceSemigap_lt_one, fun hdisj ↦ ?_⟩
  refine subspaceSemigap_lt_of_forall_unit_lt zero_lt_one fun a haP ha1 ↦ ?_
  have hle : Metric.infDist a (Q : Set E) ≤ 1 := by
    simpa [dist_zero_right, ha1] using Metric.infDist_le_dist_of_mem (x := a) Q.zero_mem
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have horth : ‖Qᗮ.starProjection a‖ = 1 := by
    rw [Q.starProjection_orthogonal_val a, norm_sub_starProjection_eq_infDist Q a, heq]
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection a Q
  rw [ha1, horth, one_pow] at hpyth
  have hproj0 : Q.starProjection a = 0 := by
    have : ‖Q.starProjection a‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 this)
  have haQorth : a ∈ Qᗮ := by
    have haeq : a = Qᗮ.starProjection a := by
      rw [Q.starProjection_orthogonal_val a, hproj0, sub_zero]
    rw [haeq]
    exact Qᗮ.starProjection_apply_mem a
  have ha0 : a = 0 := (Submodule.disjoint_def.1 hdisj) a haP haQorth
  rw [ha0, norm_zero] at ha1
  norm_num at ha1

end TransferredProperties

/-! ### Asymmetry and nontrivial symmetry witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Asymmetry witness (forward direction): the semigap from a coordinate line in
`EuclideanSpace ℝ (Fin 2)` to `⊤` is `0`. -/
theorem subspaceSemigap_coordLine_top :
    subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) ⊤ = 0 :=
  subspaceSemigap_top_right _

/-- Asymmetry witness (reverse direction): the semigap from `⊤` to a coordinate line in
`EuclideanSpace ℝ (Fin 2)` is `1`. -/
theorem subspaceSemigap_top_coordLine :
    subspaceSemigap ⊤
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  refine le_antisymm (subspaceSemigap_le_one ⊤ L₀) ?_
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hle : Metric.infDist e₁ (L₀ : Set (EuclideanSpace ℝ (Fin 2))) ≤ subspaceSemigap ⊤ L₀ := by
    simpa [he₁_norm] using infDist_le_subspaceSemigap_mul_norm ⊤ L₀ (trivial : e₁ ∈ ⊤)
  have h1 : 1 ≤ Metric.infDist e₁ (L₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (Metric.le_infDist ⟨0, L₀.zero_mem⟩).2 fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [dist_eq_norm]
    have hinner : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hsq : 1 ≤ ‖e₁ - c • e₀‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hinner, he₁_norm, he₀_norm]
      nlinarith [sq_nonneg (|c|)]
    nlinarith [norm_nonneg (e₁ - c • e₀)]
  exact h1.trans hle

/-- Nontrivial equal-dimension symmetry witness: `span {(1, 0)}` and `span {(1, 1)}` in
`EuclideanSpace ℝ (Fin 2)` have equal subspace semigaps in both directions. -/
theorem subspaceSemigap_coordLine_diag_symm :
    subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ
        {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}) =
    subspaceSemigap
      (Submodule.span ℝ
        {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let v₂ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hv₁ : v₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [v₁] at h0
  have hv₂ : v₂ ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [v₂] at h0
  refine subspaceSemigap_symm_of_finrank_eq ?_
  rw [finrank_span_singleton hv₁, finrank_span_singleton hv₂]

/-- Nontriviality and strict sharpness witness: the subspace semigap between `span {(1, 0)}` and
`span {(1, 1)}` in `EuclideanSpace ℝ (Fin 2)` lies strictly between `0` and `1`. -/
theorem subspaceSemigap_coordLine_diag_pos_lt_one :
    0 < subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ
        {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}) ∧
    subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ
        {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}) < 1 := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let v₂ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₁}
  let L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₂}
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (subspaceSemigap_nonneg L₁ L₂) fun h0 ↦ ?_
    have hle : L₁ ≤ L₂ := (subspaceSemigap_eq_zero_iff.1 h0.symm)
    have hv₁_mem : v₁ ∈ L₂ := hle (Submodule.subset_span (Set.mem_singleton v₁))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv₁_mem
    have hcoord1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hc
    simp [v₁, v₂] at hcoord1
    have hcoord0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hc
    simp [v₁, v₂, hcoord1] at hcoord0
  · refine subspaceSemigap_lt_one_iff.2 (Submodule.disjoint_def.2 fun x hx₁ hx₂ ↦ ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hinner : ⟪c • v₁, v₂⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton v₂)) hx₂
    have hv₁₂ : ⟪v₁, v₂⟫ = 1 := by
      simp [v₁, v₂, PiLp.inner_apply]
    rw [real_inner_smul_left, hv₁₂, mul_one] at hinner
    simp [hinner]

end Witnesses

end Manifold
