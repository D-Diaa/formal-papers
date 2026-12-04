module

public import PaperLib.Analysis.PDE.StabilityMultiSolitons.ConstrainedCoercivity

/-!
# Isometric Operator Partitions and Localized Multi-Soliton Coercivity

Around a well-separated multi-soliton superposition, the global linearized energy operator `L`
is approximated locally near each solitary-wave center by a single-soliton operator `L_loc i`.
To combine single-soliton constrained coercivity estimates on `ker (Λ i)` into a global lower bound
on the joint orthogonality subspace `⨅ i, ker (Λ i)`, this module develops Hilbert-space isometric
operator partitions and localized orthogonality-defect decoupling:

1. For a finite index type `ι` and a real seminormed space `H`, a family of continuous linear
   operators `Φ : ι → H →L[ℝ] H` is an isometric operator partition
   (`PaperLib.ContinuousLinearMap.IsOperatorPartition Φ`) if `∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2` for
   every `u : H`. Every component `Φ i` is norm-contractive (`‖Φ i u‖ ≤ ‖u‖` and `‖Φ i‖ ≤ 1`),
   and over a singleton index type `[Unique ι]` the identity operator forms an isometric operator
   partition.
2. Given an isometric operator partition `Φ` on a real inner product space `H`, an operator IMS
   localization lower bound `(∑ i, ⟪L_loc i (Φ i u), Φ i u⟫_ℝ) - δ_loc * ‖u‖ ^ 2 ≤ ⟪L u, u⟫_ℝ`,
   single-soliton coercivity `(L_loc i).LowerFormBoundOn (ker (Λ i)) c` (`0 < c`) with continuous
   linear right inverses `R i` (`(Λ i).comp (R i) = id`), and a tail orthogonality-defect bound
   `∑ i, orthogonalityDefectConst (L_loc i) (R i) c * ‖(Λ i).comp (Φ i - id)‖ ^ 2 ≤ δ_tail`,
   the global operator `L` satisfies `L.LowerFormBoundOn (⨅ i, ker (Λ i)) (c / 2 - δ_loc - δ_tail)`
   (`PaperLib.ContinuousLinearMap.lowerFormBoundOn_iInf_ker_of_isOperatorPartition`).
3. On the nontrivial Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the coordinate orthogonal
   projections `PaperLib.ContinuousLinearMap.euclideanCoordProj` form an isometric operator
   partition, whereas the constant two-component identity family does not.

## Main definitions

* `PaperLib.ContinuousLinearMap.IsOperatorPartition`: finite operator family satisfying
  `∀ u, ∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2`.
* `PaperLib.ContinuousLinearMap.euclideanCoordProj`: coordinate orthogonal projections on
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.ContinuousLinearMap.IsOperatorPartition.sum_norm_sq`: squared-norm partition identity
  `∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2`.
* `PaperLib.ContinuousLinearMap.IsOperatorPartition.norm_apply_le`: pointwise contractivity
  `‖Φ i u‖ ≤ ‖u‖`.
* `PaperLib.ContinuousLinearMap.IsOperatorPartition.opNorm_le_one`: operator-norm bound
  `‖Φ i‖ ≤ 1`.
* `PaperLib.ContinuousLinearMap.isOperatorPartition_unique_id`: singleton identity partition
  witness.
* `PaperLib.ContinuousLinearMap.inner_apply_self_ge_of_isOperatorPartition`: pointwise
  multi-soliton quadratic-form lower bound under joint orthogonality `∀ i, Λ i u = 0`.
* `PaperLib.ContinuousLinearMap.lowerFormBoundOn_iInf_ker_of_isOperatorPartition`: global
  constrained coercivity `L.LowerFormBoundOn (⨅ i, ker (Λ i)) (c / 2 - δ_loc - δ_tail)` via
  localized orthogonality defects.
* `PaperLib.ContinuousLinearMap.isOperatorPartition_euclideanCoordProj`,
  `PaperLib.ContinuousLinearMap.not_isOperatorPartition_const_id_fin_two`,
  `PaperLib.ContinuousLinearMap.exists_isOperatorPartition_euclidean_two`,
  `PaperLib.ContinuousLinearMap.exists_not_isOperatorPartition_euclidean_two`: domain-authentic
  positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* H. L. Cycon, R. G. Froese, W. Kirsch, B. Simon, *Schrödinger Operators*, Springer,
  Berlin–Heidelberg, 1987. ISBN: 9783540167587, DOI: 10.1007/978-3-540-77522-5
* R. Côte, Y. Martel, F. Merle, *Construction of multi-soliton solutions for the
  $L^2$-supercritical gKdV and NLS equations*, Rev. Mat. Iberoam. 27 (2011), no. 1, 273–302.
  DOI: 10.4171/rmi/636
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics, vol. 10,
  American Mathematical Society, 2003. ISBN: 9780821833995, DOI: 10.1090/cln/010
* F. Linares, G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, New York,
  2014. ISBN: 9781493921805, DOI: 10.1007/978-1-4939-2181-2

## Tags

isometric operator partition, IMS localization, multi-soliton stability, constrained coercivity,
orthogonality defect, quadratic form
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Isometric operator partitions -/

section OperatorPartition

variable {ι H : Type*} [Fintype ι] [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A finite family of continuous linear operators `Φ : ι → H →L[ℝ] H` on a real seminormed space
`H` is an isometric operator partition if `∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2` for every `u : H`. -/
def IsOperatorPartition (Φ : ι → H →L[ℝ] H) : Prop :=
  ∀ u : H, ∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsOperatorPartition`. -/
theorem isOperatorPartition_def (Φ : ι → H →L[ℝ] H) :
    IsOperatorPartition Φ = ∀ u : H, ∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2 := by
  rfl

/-- Squared-norm preservation characterization of
`PaperLib.ContinuousLinearMap.IsOperatorPartition`. -/
@[grind =]
theorem isOperatorPartition_iff {Φ : ι → H →L[ℝ] H} :
    IsOperatorPartition Φ ↔ ∀ u : H, ∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2 := by
  exact Iff.rfl

/-- An isometric operator partition `Φ` preserves squared norms in the `ℓ²` sum over `ι`. -/
theorem IsOperatorPartition.sum_norm_sq {Φ : ι → H →L[ℝ] H}
    (hΦ : IsOperatorPartition Φ) (u : H) :
    ∑ i, ‖Φ i u‖ ^ 2 = ‖u‖ ^ 2 :=
  hΦ u

/-- Each component `Φ i` of an isometric operator partition is norm-contractive on vectors:
`‖Φ i u‖ ≤ ‖u‖`. -/
theorem IsOperatorPartition.norm_apply_le {Φ : ι → H →L[ℝ] H}
    (hΦ : IsOperatorPartition Φ) (i : ι) (u : H) :
    ‖Φ i u‖ ≤ ‖u‖ := by
  have hsq : ‖Φ i u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← hΦ.sum_norm_sq u]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Φ j u‖) (Finset.mem_univ i)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by linarith)

/-- Each component `Φ i` of an isometric operator partition has operator norm at most `1`. -/
theorem IsOperatorPartition.opNorm_le_one {Φ : ι → H →L[ℝ] H}
    (hΦ : IsOperatorPartition Φ) (i : ι) :
    ‖Φ i‖ ≤ 1 :=
  (Φ i).opNorm_le_bound zero_le_one fun u ↦ by
    simpa only [one_mul] using hΦ.norm_apply_le i u

/-- Over a singleton index type `[Unique ι]`, the constant identity family
`fun _ ↦ ContinuousLinearMap.id ℝ H` is an isometric operator partition. -/
theorem isOperatorPartition_unique_id [Unique ι] :
    IsOperatorPartition (fun _ : ι ↦ _root_.ContinuousLinearMap.id ℝ H) := by
  intro u
  simp

end OperatorPartition

/-! ### Multi-soliton linearized coercivity via localized orthogonality defects -/

section MultiSolitonCoercivity

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

/-- **Pointwise Multi-Soliton Linearized Coercivity via Localized Orthogonality Defects.**
Let `Φ : ι → H →L[ℝ] H` be an isometric operator partition on a real inner product space `H`,
let `L : H →L[ℝ] H` satisfy the operator IMS localization lower bound
`(∑ i, ⟪L_loc i (Φ i v), Φ i v⟫_ℝ) - δ_loc * ‖v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ` across `H`, and for each
`i : ι` let `L_loc i` have lower quadratic-form bound `c > 0` on `ker (Λ i)` where `Λ i` admits a
continuous linear right inverse `R i`. If the localized tail orthogonality-defect sum satisfies
`∑ i, orthogonalityDefectConst (L_loc i) (R i) c * ‖(Λ i).comp (Φ i - id)‖ ^ 2 ≤ δ_tail`, then
every vector `u : H` satisfying `∀ i, Λ i u = 0` obeys
`(c / 2 - δ_loc - δ_tail) * ‖u‖ ^ 2 ≤ ⟪L u, u⟫_ℝ`. -/
theorem inner_apply_self_ge_of_isOperatorPartition
    {L : H →L[ℝ] H} {L_loc Φ : ι → H →L[ℝ] H}
    {Λ : ∀ i, H →L[ℝ] F i} {R : ∀ i, F i →L[ℝ] H}
    {c δ_loc δ_tail : ℝ}
    (hΦ : IsOperatorPartition Φ)
    (hR : ∀ i, (Λ i).comp (R i) = _root_.ContinuousLinearMap.id ℝ (F i))
    (hc : 0 < c)
    (hloc : ∀ v : H, (∑ i, ⟪L_loc i (Φ i v), Φ i v⟫_ℝ) - δ_loc * ‖v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ)
    (hcoer : ∀ i, (L_loc i).LowerFormBoundOn (LinearMap.ker (Λ i : H →ₗ[ℝ] F i)) c)
    (htail :
      ∑ i, orthogonalityDefectConst (L_loc i) (R i) c *
        ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ δ_tail)
    {u : H} (hu : ∀ i, Λ i u = 0) :
    (c / 2 - δ_loc - δ_tail) * ‖u‖ ^ 2 ≤ ⟪L u, u⟫_ℝ := by
  have h_each : ∀ i,
      (c / 2) * ‖Φ i u‖ ^ 2 -
        orthogonalityDefectConst (L_loc i) (R i) c *
          ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2 * ‖u‖ ^ 2 ≤
        ⟪L_loc i (Φ i u), Φ i u⟫_ℝ := by
    intro i
    have hg := inner_apply_self_ge_of_lowerFormBoundOn_ker (hR i) hc (hcoer i) (Φ i u)
    have hΛ_eq : Λ i (Φ i u) = ((Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)) u := by
      simp [comp_apply, sub_apply, hu i]
    have hnorm_le :
        ‖Λ i (Φ i u)‖ ≤ ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ * ‖u‖ := by
      rw [hΛ_eq]
      exact ((Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)).le_opNorm u
    have hsq_le : ‖Λ i (Φ i u)‖ ^ 2 ≤
        ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg (Λ i (Φ i u))) hnorm_le 2
      linarith [h1,
        show (‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ * ‖u‖) ^ 2 =
          ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2 * ‖u‖ ^ 2 by ring]
    have hD_nonneg : 0 ≤ orthogonalityDefectConst (L_loc i) (R i) c :=
      orthogonalityDefectConst_nonneg (L_loc i) (R i) hc
    have hpen :
        orthogonalityDefectConst (L_loc i) (R i) c * ‖Λ i (Φ i u)‖ ^ 2 ≤
          orthogonalityDefectConst (L_loc i) (R i) c *
            ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq_le hD_nonneg
    linarith
  have h_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h_each i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hΦ.sum_norm_sq u] at h_sum
  have htail_u :
      (∑ i, orthogonalityDefectConst (L_loc i) (R i) c *
        ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2) * ‖u‖ ^ 2 ≤
        δ_tail * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right htail (sq_nonneg ‖u‖)
  have hloc_u := hloc u
  linarith

/-- **Multi-Soliton Linearized Coercivity on Joint Orthogonality Kernels.**
Let `Φ : ι → H →L[ℝ] H` be an isometric operator partition on a real inner product space `H`,
let `L : H →L[ℝ] H` satisfy `(∑ i, ⟪L_loc i (Φ i u), Φ i u⟫_ℝ) - δ_loc * ‖u‖ ^ 2 ≤ ⟪L u, u⟫_ℝ` for
all `u : H`, and for each `i : ι` let `L_loc i` have lower quadratic-form bound `c > 0` on
`ker (Λ i)` where `Λ i` admits a continuous linear right inverse `R i`. If
`∑ i, orthogonalityDefectConst (L_loc i) (R i) c * ‖(Λ i).comp (Φ i - id)‖ ^ 2 ≤ δ_tail`, then `L`
has lower quadratic-form bound `c / 2 - δ_loc - δ_tail` on the joint kernel `⨅ i, ker (Λ i)`. -/
theorem lowerFormBoundOn_iInf_ker_of_isOperatorPartition
    {L : H →L[ℝ] H} {L_loc Φ : ι → H →L[ℝ] H}
    {Λ : ∀ i, H →L[ℝ] F i} {R : ∀ i, F i →L[ℝ] H}
    {c δ_loc δ_tail : ℝ}
    (hΦ : IsOperatorPartition Φ)
    (hR : ∀ i, (Λ i).comp (R i) = _root_.ContinuousLinearMap.id ℝ (F i))
    (hc : 0 < c)
    (hloc : ∀ u : H, (∑ i, ⟪L_loc i (Φ i u), Φ i u⟫_ℝ) - δ_loc * ‖u‖ ^ 2 ≤ ⟪L u, u⟫_ℝ)
    (hcoer : ∀ i, (L_loc i).LowerFormBoundOn (LinearMap.ker (Λ i : H →ₗ[ℝ] F i)) c)
    (htail :
      ∑ i, orthogonalityDefectConst (L_loc i) (R i) c *
        ‖(Λ i).comp (Φ i - _root_.ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ δ_tail) :
    L.LowerFormBoundOn (⨅ i, LinearMap.ker (Λ i : H →ₗ[ℝ] F i)) (c / 2 - δ_loc - δ_tail) := by
  rw [lowerFormBoundOn_iff]
  intro u hu
  simp only [RCLike.re_to_real]
  exact inner_apply_self_ge_of_isOperatorPartition hΦ hR hc hloc hcoer htail fun i ↦
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu i)

end MultiSolitonCoercivity

/-! ### Domain-authentic planar witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanWitnesses

/-- The `i`-th coordinate orthogonal projection operator on `EuclideanSpace ℝ (Fin 2)`, defined as
`(EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)`. -/
noncomputable def euclideanCoordProj (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.euclideanCoordProj`. -/
theorem euclideanCoordProj_def (i : Fin 2) :
    euclideanCoordProj i = (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1) := by
  rfl

/-- Applying `PaperLib.ContinuousLinearMap.euclideanCoordProj i` scales the `i`-th basis vector
by `x i`. -/
@[simp, grind =]
theorem euclideanCoordProj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanCoordProj i x = x i • EuclideanSpace.single i (1 : ℝ) := by
  simp [euclideanCoordProj_def]

/-- Diagonal coordinate evaluation of `PaperLib.ContinuousLinearMap.euclideanCoordProj` recovers
`x i`. -/
theorem euclideanCoordProj_apply_same (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanCoordProj i x i = x i := by
  simp [euclideanCoordProj_def]

/-- Off-diagonal coordinate evaluation of `PaperLib.ContinuousLinearMap.euclideanCoordProj`
vanishes. -/
theorem euclideanCoordProj_apply_of_ne {i j : Fin 2} (x : EuclideanSpace ℝ (Fin 2)) (h : j ≠ i) :
    euclideanCoordProj i x j = 0 := by
  simp [euclideanCoordProj_def, h]

/-- Action of `PaperLib.ContinuousLinearMap.euclideanCoordProj 0` on explicit planar vectors
`WithLp.toLp 2 ![x₀, x₁]`. -/
theorem euclideanCoordProj_zero_toLp (x₀ x₁ : ℝ) :
    euclideanCoordProj 0 (WithLp.toLp 2 ![x₀, x₁]) = WithLp.toLp 2 ![x₀, 0] := by
  ext j
  fin_cases j <;> simp

/-- Action of `PaperLib.ContinuousLinearMap.euclideanCoordProj 1` on explicit planar vectors
`WithLp.toLp 2 ![x₀, x₁]`. -/
theorem euclideanCoordProj_one_toLp (x₀ x₁ : ℝ) :
    euclideanCoordProj 1 (WithLp.toLp 2 ![x₀, x₁]) = WithLp.toLp 2 ![0, x₁] := by
  ext j
  fin_cases j <;> simp

/-- Squared norm of `PaperLib.ContinuousLinearMap.euclideanCoordProj i x` equals `(x i) ^ 2`. -/
theorem norm_sq_euclideanCoordProj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanCoordProj i x‖ ^ 2 = (x i) ^ 2 := by
  rw [euclideanCoordProj_apply, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
    Real.norm_eq_abs, abs_one, mul_one, sq_abs]

/-- The coordinate projections `euclideanCoordProj` on `EuclideanSpace ℝ (Fin 2)` form an isometric
operator partition. -/
theorem isOperatorPartition_euclideanCoordProj :
    IsOperatorPartition euclideanCoordProj := by
  intro x
  rw [Fin.sum_univ_two, norm_sq_euclideanCoordProj_apply, norm_sq_euclideanCoordProj_apply,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The constant two-component identity family on `EuclideanSpace ℝ (Fin 2)` is not an isometric
operator partition. -/
theorem not_isOperatorPartition_const_id_fin_two :
    ¬ IsOperatorPartition
      (fun _ : Fin 2 ↦ _root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h1 := h (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  simp [PiLp.norm_single] at h1

/-- Nontrivial positive witness: there exists a `Fin 2`-indexed isometric operator partition on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isOperatorPartition_euclidean_two :
    ∃ Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsOperatorPartition Φ :=
  ⟨euclideanCoordProj, isOperatorPartition_euclideanCoordProj⟩

/-- Nontrivial negative witness: there exists a `Fin 2`-indexed continuous linear operator family
on `EuclideanSpace ℝ (Fin 2)` that is not an isometric operator partition. -/
theorem exists_not_isOperatorPartition_euclidean_two :
    ∃ Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ¬ IsOperatorPartition Φ :=
  ⟨fun _ ↦ _root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
    not_isOperatorPartition_const_id_fin_two⟩

end EuclideanWitnesses

end PaperLib.ContinuousLinearMap
