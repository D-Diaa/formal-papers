module

public import PaperLib.Analysis.InnerProductSpace.UncurlingMetric
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Trace Uncurling Metric and Matrix-Algebra Bridge

This file constructs the canonical trace uncurling metric on finite-dimensional unital associative
real inner-product algebras, proves the Euler homogeneous function theorem for locally homogeneous
mappings on real normed spaces, and establishes potential existence and path-integral recovery for
matrix uncurling metrics on `Fin n → ℝ`.

## Main Definitions
* `InnerProductSpace.uncurlingMetricSubmodule`: The linear subspace of `A →L[ℝ] A` formed by all
  uncurling metrics on a complete real normed unital associative inner-product algebra `A`.
* `InnerProductSpace.traceUncurlingMetric`: The canonical continuous linear operator on a
  finite-dimensional real normed unital associative inner-product algebra `A` defined via Riesz
  representation by
  `⟪traceUncurlingMetric A x, y⟫_ℝ = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (x * y))`.

## Main Results
* `InnerProductSpace.isNormalizedUncurlingMetric_traceUncurlingMetric`: On any finite-dimensional
  real normed unital associative inner-product algebra `A`, `traceUncurlingMetric A` is a
  normalized uncurling metric with normalization constant `Module.finrank ℝ A`.
* `InnerProductSpace.traceUncurlingMetric_ne_zero`,
  `InnerProductSpace.one_le_finrank_uncurlingMetricSubmodule`, and
  `InnerProductSpace.exists_unitalNorm_of_finiteDimensional`: Non-triviality of the trace uncurling
  metric and existence of an incomplete unital norm on an open convex unit ball around `1 : A`
  whenever `Nontrivial A`.
* `InnerProductSpace.fderiv_eq_smul_of_locallyHomogeneous`: Euler's homogeneous function theorem
  `f' s = k • f s` for maps satisfying `f (α • s) = (α ^ k) • f s` near `α = 1`.
* `InnerProductSpace.exists_logPotential_of_isMatrixUncurlingMetric` and
  `InnerProductSpace.exp_pathIntegral_of_isNormalizedMatrixUncurlingMetric`: Potential existence
  and exponential path-integral recovery for matrix uncurling metrics on `Fin n → ℝ`.

## Formalization notes

None.
-/

open scoped Topology Matrix

public section

namespace InnerProductSpace

/-! ### Linear Subspace of Uncurling Metrics -/

/-- The `ℝ`-linear subspace of `A →L[ℝ] A` consisting of all uncurling metrics on `A`. -/
def uncurlingMetricSubmodule (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [CompleteSpace A] : Submodule ℝ (A →L[ℝ] A) where
  carrier := {L : A →L[ℝ] A | IsUncurlingMetric L}
  zero_mem' := by
    refine ⟨fun u v ↦ by simp, {s : A | IsUnit s}, Units.isOpen.mem_nhds isUnit_one,
      fun _ hs ↦ hs, fun s _ ↦ ?_⟩
    have hzero : (fun t : A ↦ (0 : A →L[ℝ] A) (Ring.inverse t)) = fun _ ↦ 0 := rfl
    rw [hzero]
    refine ⟨differentiableAt_const _, fun u v ↦ ?_⟩
    simp
  add_mem' hL₁ hL₂ := hL₁.add hL₂
  smul_mem' a _ hL := hL.smul a

/-- Membership characterization for `uncurlingMetricSubmodule`. -/
@[simp]
theorem mem_uncurlingMetricSubmodule_iff {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    [CompleteSpace A] (L : A →L[ℝ] A) :
    L ∈ uncurlingMetricSubmodule A ↔ IsUncurlingMetric L :=
  Iff.rfl

/-! ### Canonical Trace Uncurling Metric on Finite-Dimensional Algebras -/

private lemma mulLeft_add_eq (A : Type*) [Ring A] [Module ℝ A]
    [SMulCommClass ℝ A A] (a b : A) :
    LinearMap.mulLeft ℝ (a + b) = LinearMap.mulLeft ℝ a + LinearMap.mulLeft ℝ b := by
  ext z
  simp [add_mul]

private lemma mulLeft_smul_eq (A : Type*) [Ring A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (r : ℝ) (a : A) :
    LinearMap.mulLeft ℝ (r • a) = r • LinearMap.mulLeft ℝ a := by
  ext z
  simp [smul_mul_assoc]

private noncomputable def traceRightLinearMap (A : Type*) [Ring A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (x : A) : A →ₗ[ℝ] ℝ :=
  { toFun := fun y ↦ LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (x * y))
    map_add' := fun y₁ y₂ ↦ by
      rw [mul_add, mulLeft_add_eq, map_add]
    map_smul' := fun r y ↦ by
      rw [mul_smul_comm, mulLeft_smul_eq, map_smul, RingHom.id_apply] }

private noncomputable def traceRightCLM (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] (x : A) : A →L[ℝ] ℝ :=
  (traceRightLinearMap A x).toContinuousLinearMap

private lemma traceRightCLM_apply (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] (x y : A) :
    traceRightCLM A x y = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (x * y)) :=
  rfl

private noncomputable def traceBilinearCLM (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] :
    A →L[ℝ] (A →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := traceRightCLM A
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [add_apply, traceRightCLM_apply, add_mul, mulLeft_add_eq, map_add]
      map_smul' := fun r x ↦ by
        ext y
        simp only [smul_apply, RingHom.id_apply, traceRightCLM_apply, smul_mul_assoc,
          mulLeft_smul_eq, map_smul] }

/-- The canonical trace uncurling metric on a finite-dimensional real normed unital associative
inner-product algebra `A`, defined via Riesz representation by
`⟪traceUncurlingMetric A x, y⟫_ℝ = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (x * y))`. -/
noncomputable def traceUncurlingMetric (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] : A →L[ℝ] A :=
  ((InnerProductSpace.toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (traceBilinearCLM A)

/-- Inner-product characterization of `traceUncurlingMetric A`: for all `x, y : A`,
`⟪traceUncurlingMetric A x, y⟫_ℝ = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (x * y))`. -/
@[simp]
theorem traceUncurlingMetric_apply (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] (x y : A) :
    ⟪traceUncurlingMetric A x, y⟫_ℝ = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (x * y)) := by
  change ⟪(InnerProductSpace.toDual ℝ A).symm (traceBilinearCLM A x), y⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Symmetry of `traceUncurlingMetric A` as an `ℝ`-linear endomorphism of `A`. -/
theorem isSymmetric_traceUncurlingMetric (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] :
    (traceUncurlingMetric A : A →ₗ[ℝ] A).IsSymmetric := by
  intro u v
  change ⟪traceUncurlingMetric A u, v⟫_ℝ = ⟪u, traceUncurlingMetric A v⟫_ℝ
  rw [traceUncurlingMetric_apply, real_inner_comm, traceUncurlingMetric_apply,
    LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℝ (LinearMap.mulLeft ℝ u) (LinearMap.mulLeft ℝ v)

private lemma trace_mulLeft_inv_mul_inv_comm (A : Type*) [Ring A] [Module ℝ A]
    [SMulCommClass ℝ A A] (s u v : A) :
    LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (s * u * s * v)) =
      LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (s * v * s * u)) := by
  have hL : LinearMap.mulLeft ℝ (s * u * s * v) =
      LinearMap.mulLeft ℝ (s * u) * LinearMap.mulLeft ℝ (s * v) := by
    rw [mul_assoc (s * u) s v]
    exact LinearMap.mulLeft_mul ℝ A (s * u) (s * v)
  have hR : LinearMap.mulLeft ℝ (s * v * s * u) =
      LinearMap.mulLeft ℝ (s * v) * LinearMap.mulLeft ℝ (s * u) := by
    rw [mul_assoc (s * v) s u]
    exact LinearMap.mulLeft_mul ℝ A (s * v) (s * u)
  rw [hL, hR]
  exact LinearMap.trace_mul_comm ℝ (LinearMap.mulLeft ℝ (s * u)) (LinearMap.mulLeft ℝ (s * v))

/-- On any finite-dimensional real normed unital associative inner-product algebra `A`,
`traceUncurlingMetric A` is a normalized uncurling metric with normalization constant
`Module.finrank ℝ A`. -/
theorem isNormalizedUncurlingMetric_traceUncurlingMetric (A : Type*) [NormedRing A]
    [InnerProductSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [FiniteDimensional ℝ A] :
    IsNormalizedUncurlingMetric (traceUncurlingMetric A) (Module.finrank ℝ A) := by
  let _ : Algebra ℝ A := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let _ : NormedAlgebra ℝ A := { norm_smul_le := fun r x ↦ (norm_smul r x).le }
  let U : Set A := {s : A | IsUnit s}
  have hU_nhds : U ∈ 𝓝 (1 : A) := Units.isOpen.mem_nhds isUnit_one
  refine ⟨⟨isSymmetric_traceUncurlingMetric A, U, hU_nhds, fun _ hs ↦ hs, fun s hs ↦ ?_⟩,
    U, hU_nhds, fun s hs ↦ ?_⟩
  · obtain ⟨us, rfl⟩ := hs
    have hinv : HasFDerivAt (fun t : A ↦ Ring.inverse t)
        (-ContinuousLinearMap.mulLeftRight ℝ A (us⁻¹ : Aˣ) (us⁻¹ : Aˣ)) (us : A) := by
      simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) us
    have hcomp : HasFDerivAt (fun t : A ↦ traceUncurlingMetric A (Ring.inverse t))
        ((traceUncurlingMetric A).comp
          (-ContinuousLinearMap.mulLeftRight ℝ A (us⁻¹ : Aˣ) (us⁻¹ : Aˣ))) (us : A) :=
      (traceUncurlingMetric A).hasFDerivAt.comp (us : A) hinv
    refine ⟨hcomp.differentiableAt, fun u v ↦ ?_⟩
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      map_neg, inner_neg_left, inner_neg_right, traceUncurlingMetric_apply]
    rw [real_inner_comm, traceUncurlingMetric_apply]
    exact congrArg Neg.neg (trace_mulLeft_inv_mul_inv_comm A (us⁻¹ : Aˣ) u v)
  · obtain ⟨us, rfl⟩ := hs
    rw [real_inner_comm, traceUncurlingMetric_apply, Ring.inverse_unit, Units.inv_mul,
      LinearMap.mulLeft_one, LinearMap.trace_id]

/-- On a nontrivial finite-dimensional real normed unital associative inner-product algebra `A`,
`traceUncurlingMetric A` is nonzero. -/
theorem traceUncurlingMetric_ne_zero (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] [Nontrivial A] :
    traceUncurlingMetric A ≠ 0 := by
  intro hzero
  have h1 := (isNormalizedUncurlingMetric_traceUncurlingMetric A).inner_one
  rw [hzero, zero_apply, inner_zero_right] at h1
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne' h1.symm

/-- On a nontrivial finite-dimensional real normed unital associative inner-product algebra `A`,
the subspace of uncurling metrics has dimension at least `1`. -/
theorem one_le_finrank_uncurlingMetricSubmodule (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] [Nontrivial A] :
    1 ≤ Module.finrank ℝ (uncurlingMetricSubmodule A) := by
  have hmem : traceUncurlingMetric A ∈ uncurlingMetricSubmodule A :=
    (isNormalizedUncurlingMetric_traceUncurlingMetric A).1
  have hne : (⟨traceUncurlingMetric A, hmem⟩ : uncurlingMetricSubmodule A) ≠ 0 := by
    intro h0
    exact traceUncurlingMetric_ne_zero A (congrArg Subtype.val h0)
  have : Nontrivial (uncurlingMetricSubmodule A) := ⟨⟨⟨traceUncurlingMetric A, hmem⟩, 0, hne⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

/-- Every nontrivial finite-dimensional real normed unital associative inner-product algebra `A`
admits an open convex neighborhood `V` of `1 : A` and an incomplete unital norm `u : A → ℝ`
normalized at `1` (`u 1 = 1`), strictly positive everywhere, and locally homogeneous of degree `1`
along rays inside `V`. -/
theorem exists_unitalNorm_of_finiteDimensional (A : Type*) [NormedRing A] [InnerProductSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A] [Nontrivial A] :
    ∃ (V : Set A) (u : A → ℝ),
      IsOpen V ∧ Convex ℝ V ∧ (1 : A) ∈ V ∧
      u 1 = 1 ∧ (∀ s : A, 0 < u s) ∧
      ∀ {s : A} {α : ℝ}, 0 < α →
        (∀ t ∈ Set.Icc (min 1 α) (max 1 α), t • s ∈ V) → u (α • s) = α * u s := by
  obtain ⟨hunc, U, hU, hnorm⟩ := isNormalizedUncurlingMetric_traceUncurlingMetric A
  obtain ⟨_, U₁, hU₁, _, hdiff₁⟩ := hunc
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hU₁)
  let V : Set A := Metric.ball (1 : A) r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_conv : Convex ℝ V := convex_ball (1 : A) r
  have h1V : (1 : A) ∈ V := Metric.mem_ball_self hr_pos
  have hV_sub : V ⊆ U ∩ U₁ := hball
  obtain ⟨φ, hφ1, hφ⟩ := exists_logPotential_of_isUncurlingMetric (traceUncurlingMetric A)
    hV_open hV_conv
    (fun s hs ↦ (hdiff₁ s (hV_sub hs).2).1)
    (fun s hs ↦ (hdiff₁ s (hV_sub hs).2).2)
  let c : ℝ := Module.finrank ℝ A
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  refine ⟨V, unitalNorm φ c, hV_open, hV_conv, h1V, unitalNorm_one hφ1 c, unitalNorm_pos φ c,
    fun hα hseg ↦ unitalNorm_smul_eq hc hφ (fun x hx ↦ hnorm x (hV_sub hx).1) hα hseg⟩

/-! ### Euler Homogeneous Function Theorem -/

/-- Euler's homogeneous function theorem: if `f : E → F` is Fréchet differentiable at `s` with
derivative `f'` and satisfies `f (α • s) = (α ^ k) • f s` for `α` in a neighborhood of `1 : ℝ`,
then `f' s = k • f s`. -/
theorem fderiv_eq_smul_of_locallyHomogeneous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {s : E} {k : ℝ}
    (hf : HasFDerivAt f f' s)
    (hhom : ∀ᶠ α in 𝓝 (1 : ℝ), f (α • s) = (α ^ k) • f s) :
    f' s = k • f s := by
  have hline : HasDerivAt (fun α : ℝ ↦ α • s) s 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const s
  have hf' : HasFDerivAt f f' ((1 : ℝ) • s) := by rwa [one_smul]
  have hd1 : HasDerivAt (fun α : ℝ ↦ f (α • s)) (f' s) 1 :=
    hf'.comp_hasDerivAt (1 : ℝ) hline
  have hpow : HasDerivAt (fun α : ℝ ↦ α ^ k) k 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
  have hd2 : HasDerivAt (fun α : ℝ ↦ (α ^ k) • f s) (k • f s) 1 :=
    hpow.smul_const (f s)
  have hd1' : HasDerivAt (fun α : ℝ ↦ f (α • s)) (k • f s) 1 :=
    hd2.congr_of_eventuallyEq hhom
  exact hd1.unique hd1'

/-! ### Matrix Uncurling Metric Bridge on `Fin n → ℝ` -/

private noncomputable def dotProductCLM {n : ℕ} (w : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ w ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ dotProduct_add w u₁ u₂
      map_smul' := fun r u ↦ by simp [dotProduct_smul] }

private noncomputable def dotProductFormCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := dotProductCLM
      map_add' := fun w₁ w₂ ↦ by
        ext u
        simp [dotProductCLM, add_dotProduct]
      map_smul' := fun r w ↦ by
        ext u
        simp [dotProductCLM, smul_dotProduct] }

private lemma continuousOn_finset_sum_univ {n : ℕ} {g : Fin n → ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i : Fin n, ContinuousOn (g i) s) :
    ContinuousOn (fun t ↦ ∑ i : Fin n, g i t) s := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a S ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a S, g i t) = fun t ↦ g a t + ∑ i ∈ S, g i t := by
      ext t
      exact Finset.sum_insert ha
    rw [heq]
    exact (hg a).add ih

private lemma exists_matrixBridgePotential {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {V : Set (Fin n → ℝ)}
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    (hV_ne : ∀ s ∈ V, ∀ i, s i ≠ 0)
    (hM_symm : ∀ s ∈ V, ∀ u v : Fin n → ℝ,
      (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s u) ⬝ᵥ v =
        u ⬝ᵥ (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s v)) :
    ∃ φ : (Fin n → ℝ) → ℝ, φ 1 = 0 ∧
      ∀ s ∈ V, HasFDerivAt φ (dotProductCLM (M.mulVec s⁻¹)) s := by
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun t ↦ M.mulVec t⁻¹
  let ω : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun s ↦ dotProductCLM (g s)
  have hg_diff : ∀ s ∈ V, DifferentiableAt ℝ g s := fun s hs ↦
    M.mulVecLin.toContinuousLinearMap.differentiableAt.comp s
      (hasFDerivAt_pi_inv (hV_ne s hs)).differentiableAt
  have hω_diff : DifferentiableOn ℝ ω V := fun s hs ↦
    ((dotProductFormCLM n).differentiableAt.comp s (hg_diff s hs)).differentiableWithinAt
  have hω_symm : ∀ a ∈ V, ∀ x y : Fin n → ℝ, fderiv ℝ ω a x y = fderiv ℝ ω a y x := by
    intro a ha x y
    have hd : fderiv ℝ ω a = (dotProductFormCLM n).comp (fderiv ℝ g a) :=
      (dotProductFormCLM n).hasFDerivAt.comp a (hg_diff a ha).hasFDerivAt |>.fderiv
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply]
    exact (hM_symm a ha x y).trans (dotProduct_comm x _)
  obtain ⟨φ₀, hφ₀⟩ :=
    hV_conv.exists_forall_hasFDerivAt_of_fderiv_symmetric hV_open hω_diff hω_symm
  refine ⟨fun s ↦ φ₀ s - φ₀ 1, sub_self _, fun s hs ↦ ?_⟩
  exact (hφ₀ s hs).sub_const (φ₀ 1)

/-- Existence of a local logarithmic potential on any open convex neighborhood `V` of `1` in the
invertible locus of `Fin n → ℝ` for a symmetric matrix `M` whose pullback along coordinatewise
inversion has symmetric Jacobian on `V`. -/
theorem exists_logPotential_of_isMatrixUncurlingMetric {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {V : Set (Fin n → ℝ)}
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    (hV_ne : ∀ s ∈ V, ∀ i, s i ≠ 0)
    (hM_symm : ∀ s ∈ V, ∀ u v : Fin n → ℝ,
      (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s u) ⬝ᵥ v =
        u ⬝ᵥ (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s v)) :
    ∃ φ : (Fin n → ℝ) → ℝ, φ 1 = 0 ∧
      ∀ s ∈ V, ∀ u : Fin n → ℝ, fderiv ℝ φ s u = M.mulVec s⁻¹ ⬝ᵥ u := by
  obtain ⟨φ, hφ1, hφ⟩ :=
    exists_matrixBridgePotential M hV_open hV_conv hV_ne hM_symm
  refine ⟨φ, hφ1, fun s hs u ↦ ?_⟩
  rw [(hφ s hs).fderiv]
  rfl

/-- Exponential path-integral recovery for a normalized matrix uncurling metric `M` on `Fin n → ℝ`
along any `C¹` curve `γ` in an open convex unit neighborhood `V` joining `1` to `s`. -/
theorem exp_pathIntegral_of_isNormalizedMatrixUncurlingMetric {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) {V : Set (Fin n → ℝ)}
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    (hV_ne : ∀ s ∈ V, ∀ i, s i ≠ 0)
    (hM_symm : ∀ s ∈ V, ∀ u v : Fin n → ℝ,
      (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s u) ⬝ᵥ v =
        u ⬝ᵥ (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s v))
    {s : Fin n → ℝ} {γ : ℝ → Fin n → ℝ} (hγ_diff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = s)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ V) :
    ∃ φ : (Fin n → ℝ) → ℝ, φ 1 = 0 ∧
      Real.exp (c⁻¹ * ∫ t in (0 : ℝ)..1, M.mulVec (γ t)⁻¹ ⬝ᵥ deriv γ t) =
        unitalNorm φ c s := by
  obtain ⟨φ, hφ1, hφ_fderiv⟩ :=
    exists_matrixBridgePotential M hV_open hV_conv hV_ne hM_symm
  refine ⟨φ, hφ1, ?_⟩
  have hcont : ContinuousOn (φ ∘ γ) (Set.Icc 0 1) := by
    intro t ht
    exact (hφ_fderiv (γ t) (hγ_mem t ht)).continuousAt.continuousWithinAt.comp
      (hγ_diff.continuousOn t ht) (Set.mapsTo_univ _ _)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (φ ∘ γ) (M.mulVec (γ t)⁻¹ ⬝ᵥ deriv γ t) t := by
    intro t ht
    have hγ_at : DifferentiableAt ℝ γ t :=
      (hγ_diff.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    exact (hφ_fderiv (γ t) (hγ_mem t (Set.Ioo_subset_Icc_self ht))).comp_hasDerivAt t
      hγ_at.hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ M.mulVec (γ t)⁻¹ ⬝ᵥ deriv γ t)
      MeasureTheory.volume 0 1 := by
    have hinv_cont : ContinuousOn (fun t ↦ (γ t)⁻¹) (Set.Icc 0 1) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      exact ((continuous_apply i).comp_continuousOn hγ_diff.continuousOn).inv₀
        fun t ht ↦ hV_ne (γ t) (hγ_mem t ht) i
    have hM_cont : ContinuousOn (fun t ↦ M.mulVec (γ t)⁻¹) (Set.Icc 0 1) :=
      M.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hinv_cont
    have hd_cont : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) := by
      have hfderiv := hγ_diff.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      exact (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (1 : ℝ)).continuous.comp_continuousOn hfderiv
    have hg_cont : ContinuousOn
        (fun t ↦ M.mulVec (γ t)⁻¹ ⬝ᵥ derivWithin γ (Set.Icc 0 1) t) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_finset_sum_univ fun i ↦ ?_
      exact ((continuous_apply i).comp_continuousOn hM_cont).mul
        ((continuous_apply i).comp_continuousOn hd_cont)
    refine hg_cont.intervalIntegrable.congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, Filter.EventuallyEq,
      ← MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  rw [hftc, Function.comp_apply, Function.comp_apply, hγ0, hγ1, hφ1, sub_zero, unitalNorm_apply,
    div_eq_inv_mul]

end InnerProductSpace
