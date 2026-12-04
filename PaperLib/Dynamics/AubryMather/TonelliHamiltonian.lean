module

public import PaperLib.Dynamics.AubryMather.Legendre
public import PaperLib.Dynamics.AubryMather.Torus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Periodic `C²` Tonelli Hamiltonians, Lagrangians, and Tonelli's Existence Theorem

Periodic `C²` Tonelli Hamiltonian and Lagrangian theory on `EuclideanSpace ℝ (Fin d)`, variational
minimal action `ℰ_τ(x, y)` over absolutely continuous curves, and Tonelli's existence theorem.

## Main declarations

- `Dynamics.IsTonelliHamiltonian`, `Dynamics.IsTonelliLagrangian`: periodic `C²`, locally uniformly
  convex, uniformly superlinear Hamiltonians and Lagrangians, strip `C²` bounds, affine minorants,
  tilting, fiberwise convexity, and Legendre–Fenchel correspondence.
- `Dynamics.IsAdmissibleActionCurve`, `Dynamics.admissibleActionValueSet`, `Dynamics.minimalAction`,
  `Dynamics.tiltedMinimalAction`: admissible AC curves, minimal action, segment bound, shift
  invariance, and tilting identity.
- `Dynamics.IsTonelliLagrangian.exists_isAdmissibleActionCurve_eq_minimalAction`: Tonelli's
  existence theorem for absolutely continuous action minimizers.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal RealInnerProductSpace

/-! ### Periodic `C²` Tonelli Hamiltonians and Lagrangians -/

section TonelliPredicates

variable {d : ℕ}

/-- A periodic `C²` **Tonelli Hamiltonian** on `EuclideanSpace ℝ (Fin d)`: `C²` smooth,
`ℤ^d`-periodic in position, uniformly convex on momentum balls, and uniformly superlinear. -/
def IsTonelliHamiltonian (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 H ∧ IsPhaseLatticePeriodic H ∧
    (∀ R : ℝ, 0 < R → ∃ α : ℝ, 0 < α ∧ ∀ x p h, ‖p‖ ≤ R →
      α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun p' ↦ H (x, p')) p ![h, h]) ∧
    (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x p, R ≤ ‖p‖ → M * ‖p‖ ≤ H (x, p))

lemma isTonelliHamiltonian_def (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTonelliHamiltonian H = (ContDiff ℝ 2 H ∧ IsPhaseLatticePeriodic H ∧
      (∀ R : ℝ, 0 < R → ∃ α : ℝ, 0 < α ∧ ∀ x p h, ‖p‖ ≤ R →
        α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun p' ↦ H (x, p')) p ![h, h]) ∧
      (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x p, R ≤ ‖p‖ → M * ‖p‖ ≤ H (x, p))) := rfl

@[simp, grind =]
lemma isTonelliHamiltonian_iff {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTonelliHamiltonian H ↔ ContDiff ℝ 2 H ∧ IsPhaseLatticePeriodic H ∧
      (∀ R : ℝ, 0 < R → ∃ α : ℝ, 0 < α ∧ ∀ x p h, ‖p‖ ≤ R →
        α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun p' ↦ H (x, p')) p ![h, h]) ∧
      (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x p, R ≤ ‖p‖ → M * ‖p‖ ≤ H (x, p)) := Iff.rfl

section HamiltonianAPI

variable {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}

lemma IsTonelliHamiltonian.contDiff (hH : IsTonelliHamiltonian H) : ContDiff ℝ 2 H := hH.1

lemma IsTonelliHamiltonian.isPhaseLatticePeriodic (hH : IsTonelliHamiltonian H) :
    IsPhaseLatticePeriodic H := hH.2.1

lemma IsTonelliHamiltonian.uniform_convex_on_ball (hH : IsTonelliHamiltonian H) {R : ℝ}
    (hR : 0 < R) : ∃ α : ℝ, 0 < α ∧ ∀ x p h, ‖p‖ ≤ R →
      α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun p' ↦ H (x, p')) p ![h, h] := hH.2.2.1 R hR

lemma IsTonelliHamiltonian.uniform_superlinear (hH : IsTonelliHamiltonian H) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x p, R ≤ ‖p‖ → M * ‖p‖ ≤ H (x, p) := hH.2.2.2 M

/-- Each fiber `p ↦ H (x, p)` of a Tonelli Hamiltonian is locally uniformly convex. -/
theorem IsTonelliHamiltonian.isLocallyUniformlyConvex_fiber (hH : IsTonelliHamiltonian H)
    (x : EuclideanSpace ℝ (Fin d)) : IsLocallyUniformlyConvex (fun p ↦ H (x, p)) :=
  ⟨hH.contDiff.comp (contDiff_const.prodMk contDiff_id), fun _ hR ↦
    let ⟨α, hα, hb⟩ := hH.uniform_convex_on_ball hR; ⟨α, hα, fun p h hp ↦ hb x p h hp⟩⟩

/-- Each fiber `p ↦ H (x, p)` of a Tonelli Hamiltonian is superlinear. -/
theorem IsTonelliHamiltonian.isSuperlinear_fiber (hH : IsTonelliHamiltonian H)
    (x : EuclideanSpace ℝ (Fin d)) : IsSuperlinear (fun p ↦ H (x, p)) := fun M ↦
  let ⟨R, hR, ht⟩ := hH.uniform_superlinear M; ⟨R, hR, fun p hp ↦ ht x p hp⟩

/-- Uniform global affine minorant of any slope `M` for a Tonelli Hamiltonian. -/
theorem IsTonelliHamiltonian.exists_linear_lower_bound (hH : IsTonelliHamiltonian H) (M : ℝ) :
    ∃ C : ℝ, ∀ x p, M * ‖p‖ - C ≤ H (x, p) := by
  obtain ⟨R, hR, htail⟩ := hH.uniform_superlinear M
  obtain ⟨B, _, hb⟩ := hH.isPhaseLatticePeriodic.exists_bound_on_ball hH.contDiff.continuous hR.le
  refine ⟨max 0 (|M| * R + B), fun x p ↦ ?_⟩
  by_cases hp : ‖p‖ ≤ R
  · have hHp : |H (x, p)| ≤ B := by simpa only [Real.norm_eq_abs] using hb x p hp
    have := (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg p)).trans
      (mul_le_mul_of_nonneg_left hp (abs_nonneg M))
    linarith [neg_abs_le (H (x, p)), le_max_right (0 : ℝ) (|M| * R + B)]
  · linarith [htail x p (le_of_not_ge hp), le_max_left (0 : ℝ) (|M| * R + B)]

private lemma isPhaseLatticePeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → F}
    (hf : IsPhaseLatticePeriodic f) (hfd : Differentiable ℝ f) :
    IsPhaseLatticePeriodic (fderiv ℝ f) := fun x p k ↦ by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f (z + (intLatticeVec k, 0))) = f := funext fun ⟨q, v⟩ ↦ by
    simpa only [Prod.mk_add_mk, add_zero, ← intShift_def] using hf q v k
  have h1 : HasFDerivAt (fun z ↦ f (z + (intLatticeVec k, 0)))
      (fderiv ℝ f (intShift k x, p)) (x, p) := by
    have hc := (hfd ((x, p) + (intLatticeVec k, 0))).hasFDerivAt.comp (x, p)
      ((hasFDerivAt_id (x, p)).add_const (intLatticeVec k, 0))
    rwa [ContinuousLinearMap.comp_id, show (x, p) + (intLatticeVec k, 0) = (intShift k x, p) from
      Prod.ext rfl (add_zero p)] at hc
  rw [heq] at h1; exact h1.fderiv.symm

/-- Uniform `C²` bounds for a Tonelli Hamiltonian on every closed momentum strip `‖p‖ ≤ R`. -/
theorem IsTonelliHamiltonian.exists_c2_bounds_on_ball (hH : IsTonelliHamiltonian H) {R : ℝ}
    (hR : 0 ≤ R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x p, ‖p‖ ≤ R →
      |H (x, p)| ≤ B ∧ ‖fderiv ℝ H (x, p)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 H (x, p)‖ ≤ B := by
  have hper1 := isPhaseLatticePeriodic_fderiv hH.isPhaseLatticePeriodic
    (hH.contDiff.differentiable (by norm_num))
  have hper2 : IsPhaseLatticePeriodic (iteratedFDeriv ℝ 2 H) := fun x p k ↦ by
    ext m; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, isPhaseLatticePeriodic_fderiv
      hper1 ((hH.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x p k]
  obtain ⟨B₀, hB₀, hb₀⟩ := hH.isPhaseLatticePeriodic.exists_bound_on_ball hH.contDiff.continuous hR
  obtain ⟨B₁, _, hb₁⟩ := hper1.exists_bound_on_ball (hH.contDiff.continuous_fderiv (by norm_num)) hR
  obtain ⟨B₂, _, hb₂⟩ :=
    hper2.exists_bound_on_ball (hH.contDiff.continuous_iteratedFDeriv (m := 2) le_rfl) hR
  exact ⟨max B₀ (max B₁ B₂), le_trans hB₀ (le_max_left _ _), fun x p hp ↦
    ⟨le_trans (by simpa only [Real.norm_eq_abs] using hb₀ x p hp) (le_max_left _ _),
     (hb₁ x p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hb₂ x p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Shifting momentum by a constant cohomology class `P` preserves `IsTonelliHamiltonian`. -/
theorem IsTonelliHamiltonian.tilt (hH : IsTonelliHamiltonian H) (P : EuclideanSpace ℝ (Fin d)) :
    IsTonelliHamiltonian (fun xp ↦ H (xp.1, P + xp.2)) := by
  refine ⟨hH.contDiff.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)),
    fun x p k ↦ hH.isPhaseLatticePeriodic x (P + p) k, fun R hR ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨α, hα, hb⟩ := hH.uniform_convex_on_ball (by linarith [norm_nonneg P] : 0 < R + ‖P‖)
    refine ⟨α, hα, fun x p h hp ↦ ?_⟩
    have hf_cd : ContDiff ℝ 2 (fun p' ↦ H (x, p')) :=
      hH.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hsh : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (g : EuclideanSpace ℝ (Fin d) → F), Differentiable ℝ g →
        ∀ q, fderiv ℝ (fun p' ↦ g (P + p')) q = fderiv ℝ g (P + q) := fun g hg q ↦
      (show HasFDerivAt (fun p' ↦ g (P + p')) (fderiv ℝ g (P + q)) q by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
          (hg (P + q)).hasFDerivAt.comp q ((hasFDerivAt_id q).const_add P)).fderiv
    rw [iteratedFDeriv_two_apply,
      show fderiv ℝ (fun p' ↦ H (x, P + p')) = fun q ↦ fderiv ℝ (fun p' ↦ H (x, p')) (P + q) from
        funext fun q ↦ hsh _ (hf_cd.differentiable (by norm_num)) q,
      hsh _ ((hf_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero),
      ← iteratedFDeriv_two_apply]
    exact hb x (P + p) h ((norm_add_le P p).trans (by linarith))
  · set M' : ℝ := max M 0 + 1; obtain ⟨C, hC⟩ := hH.exists_linear_lower_bound M'
    refine ⟨max 1 (M' * ‖P‖ + C), lt_of_lt_of_le one_pos (le_max_left _ _), fun x p hp ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (show ‖p‖ - ‖P‖ ≤ ‖P + p‖ by
      have := norm_sub_le (P + p) P; rw [add_sub_cancel_left] at this; linarith)
      (by linarith [le_max_right M 0] : 0 ≤ M')
    nlinarith [hC x (P + p), le_trans (le_max_right 1 (M' * ‖P‖ + C)) hp,
      le_max_left M 0, norm_nonneg p]

end HamiltonianAPI

/-- Positive witness: `(x, p) ↦ (1 / 2) ‖p‖²` is a Tonelli Hamiltonian. -/
theorem isTonelliHamiltonian_half_norm_sq : IsTonelliHamiltonian
    (fun xp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2) :=
  ⟨(contDiff_const.mul (contDiff_norm_sq ℝ)).comp contDiff_snd, fun _ _ _ ↦ rfl,
    fun _ hR ↦ let ⟨α, hα, hb⟩ := (isLocallyUniformlyConvex_half_norm_sq
      (E := EuclideanSpace ℝ (Fin d))).exists_hessian_bound hR; ⟨α, hα, fun _ p h hp ↦ hb p h hp⟩,
    fun M ↦ let ⟨R, hR, ht⟩ := isSuperlinear_half_norm_sq (E := EuclideanSpace ℝ (Fin d)) M
      ⟨R, hR, fun _ p hp ↦ ht p hp⟩⟩

/-- Negative witness: for `d ≠ 0`, the zero Hamiltonian is not a Tonelli Hamiltonian. -/
theorem not_isTonelliHamiltonian_zero [NeZero d] : ¬ IsTonelliHamiltonian
    (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := fun hH ↦
  not_isLocallyUniformlyConvex_zero (E := EuclideanSpace ℝ (Fin d))
    (hH.isLocallyUniformlyConvex_fiber 0)

/-- A periodic `C²` **Tonelli Lagrangian** on `EuclideanSpace ℝ (Fin d)`. -/
def IsTonelliLagrangian (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsTonelliHamiltonian L

lemma isTonelliLagrangian_def (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTonelliLagrangian L = IsTonelliHamiltonian L := rfl

@[simp, grind =]
lemma isTonelliLagrangian_iff {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTonelliLagrangian L ↔ ContDiff ℝ 2 L ∧ IsPhaseLatticePeriodic L ∧
      (∀ R : ℝ, 0 < R → ∃ α : ℝ, 0 < α ∧ ∀ x v h, ‖v‖ ≤ R →
        α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v' ↦ L (x, v')) v ![h, h]) ∧
      (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x v, R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v)) := Iff.rfl

/-- Symmetry bridge between `Dynamics.IsTonelliLagrangian` and `Dynamics.IsTonelliHamiltonian`. -/
theorem isTonelliLagrangian_iff_isTonelliHamiltonian
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTonelliLagrangian L ↔ IsTonelliHamiltonian L := Iff.rfl

section LagrangianAPI

variable {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}

lemma IsTonelliLagrangian.contDiff (hL : IsTonelliLagrangian L) : ContDiff ℝ 2 L := hL.1

lemma IsTonelliLagrangian.isPhaseLatticePeriodic (hL : IsTonelliLagrangian L) :
    IsPhaseLatticePeriodic L := hL.2.1

lemma IsTonelliLagrangian.uniform_convex_on_ball (hL : IsTonelliLagrangian L) {R : ℝ}
    (hR : 0 < R) : ∃ α : ℝ, 0 < α ∧ ∀ x v h, ‖v‖ ≤ R →
      α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v' ↦ L (x, v')) v ![h, h] := hL.2.2.1 R hR

lemma IsTonelliLagrangian.uniform_superlinear (hL : IsTonelliLagrangian L) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x v, R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v) := hL.2.2.2 M

theorem IsTonelliLagrangian.isLocallyUniformlyConvex_fiber (hL : IsTonelliLagrangian L)
    (x : EuclideanSpace ℝ (Fin d)) : IsLocallyUniformlyConvex (fun v ↦ L (x, v)) :=
  IsTonelliHamiltonian.isLocallyUniformlyConvex_fiber hL x

theorem IsTonelliLagrangian.isSuperlinear_fiber (hL : IsTonelliLagrangian L)
    (x : EuclideanSpace ℝ (Fin d)) : IsSuperlinear (fun v ↦ L (x, v)) :=
  IsTonelliHamiltonian.isSuperlinear_fiber hL x

theorem IsTonelliLagrangian.exists_linear_lower_bound (hL : IsTonelliLagrangian L) (M : ℝ) :
    ∃ C : ℝ, ∀ x v, M * ‖v‖ - C ≤ L (x, v) :=
  IsTonelliHamiltonian.exists_linear_lower_bound hL M

theorem IsTonelliLagrangian.exists_c2_bounds_on_ball (hL : IsTonelliLagrangian L) {R : ℝ}
    (hR : 0 ≤ R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x v, ‖v‖ ≤ R →
      |L (x, v)| ≤ B ∧ ‖fderiv ℝ L (x, v)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 L (x, v)‖ ≤ B :=
  IsTonelliHamiltonian.exists_c2_bounds_on_ball hL hR

/-- Every periodic `C²` Tonelli Lagrangian is globally bounded below on phase space. -/
theorem IsTonelliLagrangian.exists_lower_bound (hL : IsTonelliLagrangian L) :
    ∃ m₀ : ℝ, ∀ x v, m₀ ≤ L (x, v) :=
  let ⟨C, hC⟩ := hL.exists_linear_lower_bound 0
  ⟨-C, fun x v ↦ by simpa only [zero_mul, zero_sub] using hC x v⟩

/-- Every fiber `v ↦ L (x, v)` of a Tonelli Lagrangian is convex on `Set.univ`. -/
theorem IsTonelliLagrangian.convexOn_fiber (hL : IsTonelliLagrangian L)
    (x : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (fun v ↦ L (x, v)) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  have hf := hL.isLocallyUniformlyConvex_fiber x; set w := a • v₁ + b • v₂
  have hin : a * ⟪gradient (fun v ↦ L (x, v)) w, v₁ - w⟫_ℝ +
      b * ⟪gradient (fun v ↦ L (x, v)) w, v₂ - w⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right,
      show a • (v₁ - w) + b • (v₂ - w) = 0 by ext i; simp only [w, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]; rw [show a = 1 - b by linarith]; ring,
      inner_zero_right]
  have h1 := mul_le_mul_of_nonneg_left (hf.add_inner_gradient_le w v₁) ha
  have h2 := mul_le_mul_of_nonneg_left (hf.add_inner_gradient_le w v₂) hb
  rw [mul_add] at h1 h2; simp only [smul_eq_mul]
  linarith [show a * L (x, w) + b * L (x, w) = L (x, w) by rw [← add_mul, hab, one_mul]]

end LagrangianAPI

/-- Positive witness: `(x, v) ↦ (1 / 2) ‖v‖²` is a Tonelli Lagrangian. -/
theorem isTonelliLagrangian_half_norm_sq : IsTonelliLagrangian
    (fun xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) :=
  isTonelliHamiltonian_half_norm_sq

/-- Negative witness: for `d ≠ 0`, the zero Lagrangian is not a Tonelli Lagrangian. -/
theorem not_isTonelliLagrangian_zero [NeZero d] : ¬ IsTonelliLagrangian
    (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
  not_isTonelliHamiltonian_zero

private lemma norm_fderiv_gradient_slice_le
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (x p u : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (fun p' ↦ H (x, p'))) p u‖ ≤ ‖iteratedFDeriv ℝ 2 H (x, p)‖ * ‖u‖ := by
  set z := fderiv ℝ (gradient (fun p' ↦ H (x, p'))) p u
  have hf_cd : ContDiff ℝ 2 (fun p' ↦ H (x, p')) :=
    hH_cd.comp (contDiff_const.prodMk contDiff_id)
  have hslice : iteratedFDeriv ℝ 2 (fun p' ↦ H (x, p')) p ![u, z] =
      iteratedFDeriv ℝ 2 H (x, p) ![(0, u), (0, z)] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    let Φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := (compL ℝ _ _ ℝ).flip (inr ℝ _ _)
    have hfd : fderiv ℝ (fun p' ↦ H (x, p')) = fun q ↦ Φ (fderiv ℝ H (x, q)) := funext fun q ↦
      TauCeti.fderiv_slice_right (hH_cd.differentiable (by norm_num) (x, q))
    have hc : HasFDerivAt (fun q ↦ Φ (fderiv ℝ H (x, q))) _ p := Φ.hasFDerivAt.comp p
      (((hH_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, p)).hasFDerivAt
        |>.comp p ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)))
    rw [hfd, hc.fderiv]; simp [Φ]
  have hle : ‖z‖ ^ 2 ≤ ‖iteratedFDeriv ℝ 2 H (x, p)‖ * ‖u‖ * ‖z‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_fderiv_gradient_eq_iteratedFDeriv hf_cd, hslice]
    have hnorm := (iteratedFDeriv ℝ 2 H (x, p)).le_opNorm ![(0, u), (0, z)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      ← mul_assoc] at hnorm
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm)
  by_cases hz : ‖z‖ = 0
  · rw [hz]; positivity
  · nlinarith [lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)]

section LegendreBridge

variable {H L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Legendre–Fenchel correspondence (Hamiltonian → Lagrangian).** The Fenchel Lagrangian of a
periodic `C²` Tonelli Hamiltonian is a periodic `C²` Tonelli Lagrangian. -/
theorem IsTonelliHamiltonian.isTonelliLagrangian_fenchelLagrangian
    (hH : IsTonelliHamiltonian H) : IsTonelliLagrangian (fenchelLagrangian H) := by
  have hfib := fun x ↦ And.intro (hH.isLocallyUniformlyConvex_fiber x) (hH.isSuperlinear_fiber x)
  have hsh : ∀ x k, (fun p ↦ H (intShift k x, p)) = fun p ↦ H (x, p) := fun x k ↦
    funext fun p ↦ hH.isPhaseLatticePeriodic x p k
  refine ⟨contDiff_fenchelLagrangian hH.contDiff hfib,
    fun x v k ↦ by simp only [fenchelLagrangian_apply, hsh x k], fun R hR ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨R₁, _, hmom⟩ := (show IsPhaseLatticePeriodic (legendreMomentum H) from fun x v k ↦ by
      simp only [legendreMomentum_apply, hsh x k]).exists_bound_on_ball
        (contDiff_legendreMomentum hH.contDiff hfib).continuous hR.le
    set R' := max R₁ 1; have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨α, hα, hHc⟩ := hH.uniform_convex_on_ball hR'
    obtain ⟨B, _, hH2⟩ := hH.exists_c2_bounds_on_ball hR'.le
    set M := max B 1; have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨α / M ^ 2, div_pos hα (sq_pos_of_pos hM), fun x v h hv ↦ ?_⟩
    set f := fun p ↦ H (x, p); set p := legendreInv f v; set u := fderiv ℝ (legendreInv f) v h
    have hp : ‖p‖ ≤ R' := (hmom x v hv).trans (le_max_left _ _)
    have hAu : fderiv ℝ (gradient f) p u = h := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ T h)
          (fderiv_gradient_comp_fderiv_legendreInv (hfib x).1 (hfib x).2 v)
    have hnh : ‖h‖ ≤ M * ‖u‖ := hAu ▸ (norm_fderiv_gradient_slice_le hH.contDiff x p u).trans
      (mul_le_mul_of_nonneg_right ((hH2 x p hp).2.2.trans (le_max_left B 1)) (norm_nonneg u))
    have hsq : ‖h‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg h) hnh; nlinarith
    have hhess : iteratedFDeriv ℝ 2 (fun v' ↦ fenchelLagrangian H (x, v')) v ![h, h] =
        iteratedFDeriv ℝ 2 f p ![u, u] := by
      change iteratedFDeriv ℝ 2 (fenchelDual f) v ![h, h] = _
      rw [← inner_fderiv_gradient_eq_iteratedFDeriv (contDiff_fenchelDual (hfib x).1 (hfib x).2),
        ← inner_fderiv_gradient_eq_iteratedFDeriv (hfib x).1.contDiff,
        gradient_fenchelDual (hfib x).1 (hfib x).2]
      change ⟪u, h⟫_ℝ = ⟪fderiv ℝ (gradient f) p u, u⟫_ℝ; rw [hAu, real_inner_comm]
    rw [hhess]
    exact (show α / M ^ 2 * ‖h‖ ^ 2 ≤ α * ‖u‖ ^ 2 by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM)]; nlinarith [hα]).trans (hHc x p u hp)
  · set r := max M 0 + 1; have hr : 0 < r := by linarith [le_max_right M 0]
    obtain ⟨B, _, hb⟩ := hH.isPhaseLatticePeriodic.exists_bound_on_ball hH.contDiff.continuous hr.le
    refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), fun x v hv ↦ ?_⟩
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hv
    set p := (r / ‖v‖) • v
    have hp : ‖p‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    have hHp : H (x, p) ≤ B :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb x p hp.le)
    have hfy := inner_le_add_fenchelDual (hfib x).1 (hfib x).2 p v
    rw [show ⟪p, v⟫_ℝ = r * ‖v‖ by
      rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp; field_simp [hv_pos.ne']] at hfy
    change M * ‖v‖ ≤ fenchelDual (fun p ↦ H (x, p)) v
    nlinarith [le_max_left M 0, le_trans (le_max_right 1 B) hv]

/-- **Legendre–Fenchel correspondence (Lagrangian → Hamiltonian).** -/
theorem IsTonelliLagrangian.isTonelliHamiltonian_fenchelLagrangian
    (hL : IsTonelliLagrangian L) : IsTonelliHamiltonian (fenchelLagrangian L) :=
  IsTonelliHamiltonian.isTonelliLagrangian_fenchelLagrangian hL

/-- Exact biconjugacy for a periodic `C²` Tonelli Hamiltonian. -/
theorem IsTonelliHamiltonian.fenchelLagrangian_fenchelLagrangian
    (hH : IsTonelliHamiltonian H) : fenchelLagrangian (fenchelLagrangian H) = H :=
  funext fun ⟨x, p⟩ ↦
    fenchelDual_fenchelLagrangian (hH.isLocallyUniformlyConvex_fiber x) (hH.isSuperlinear_fiber x) p

/-- Exact biconjugacy for a periodic `C²` Tonelli Lagrangian. -/
theorem IsTonelliLagrangian.fenchelLagrangian_fenchelLagrangian
    (hL : IsTonelliLagrangian L) : fenchelLagrangian (fenchelLagrangian L) = L :=
  IsTonelliHamiltonian.fenchelLagrangian_fenchelLagrangian hL

end LegendreBridge

end TonelliPredicates

/-! ### Admissible absolutely continuous curves and minimal action -/

section MinimalAction

variable {d : ℕ}

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin d)` is **admissible** for `L` on `[0, τ]` connecting `x`
to `y` if it is absolutely continuous on `[0, τ]`, satisfies `γ 0 = x` and `γ τ = y`, and has
interval-integrable action `t ↦ L (γ t, deriv γ t)` on `0..τ`. -/
def IsAdmissibleActionCurve
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧ γ τ = y ∧
    IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ

section MinimalActionDefs

variable (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
  (τ : ℝ) (x y : EuclideanSpace ℝ (Fin d))

lemma isAdmissibleActionCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleActionCurve L τ x y γ = (AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧
      γ τ = y ∧ IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ) := rfl

/-- Set of action values `∫_0^τ L(γ t, deriv γ t) dt` achieved by admissible curves. -/
noncomputable def admissibleActionValueSet : Set ℝ :=
  (fun γ ↦ ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) '' {γ | IsAdmissibleActionCurve L τ x y γ}

lemma admissibleActionValueSet_def :
    admissibleActionValueSet L τ x y = (fun γ ↦ ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) ''
      {γ | IsAdmissibleActionCurve L τ x y γ} := rfl

/-- Variational **minimal action** `ℰ_τ(x, y) = inf { ∫_0^τ L(γ, γ') }` over admissible curves. -/
noncomputable def minimalAction : ℝ := sInf (admissibleActionValueSet L τ x y)

lemma minimalAction_def : minimalAction L τ x y = sInf (admissibleActionValueSet L τ x y) := rfl

@[simp, grind =]
lemma minimalAction_apply : minimalAction L τ x y = sInf (admissibleActionValueSet L τ x y) := rfl

/-- **Tilted minimal action** `ℰ_τ(x, y) - ⟪P, y - x⟫` for cohomology class `P`. -/
noncomputable def tiltedMinimalAction (P : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := minimalAction L τ x y - ⟪P, y - x⟫_ℝ

lemma tiltedMinimalAction_def (P : EuclideanSpace ℝ (Fin d)) :
    tiltedMinimalAction L P τ x y = minimalAction L τ x y - ⟪P, y - x⟫_ℝ := rfl

@[simp, grind =]
lemma tiltedMinimalAction_apply (P : EuclideanSpace ℝ (Fin d)) :
    tiltedMinimalAction L P τ x y = minimalAction L τ x y - ⟪P, y - x⟫_ℝ := rfl

lemma tiltedMinimalAction_zero : tiltedMinimalAction L 0 τ x y = minimalAction L τ x y := by
  simp [tiltedMinimalAction_apply]

end MinimalActionDefs

@[simp, grind =]
lemma isAdmissibleActionCurve_iff {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : ℝ} {x y : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsAdmissibleActionCurve L τ x y γ ↔ AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧
      γ τ = y ∧ IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ := Iff.rfl

@[simp, grind =]
lemma mem_admissibleActionValueSet_iff {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : ℝ} {x y : EuclideanSpace ℝ (Fin d)} {a : ℝ} :
    a ∈ admissibleActionValueSet L τ x y ↔
      ∃ γ, IsAdmissibleActionCurve L τ x y γ ∧ (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = a :=
  Iff.rfl

private lemma inner_deriv_intervalIntegrable_and_integral
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (c : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun t ↦ ⟪c, deriv γ t⟫_ℝ) volume a b ∧
      (∫ t in a..b, ⟪c, deriv γ t⟫_ℝ) = ⟪c, γ b - γ a⟫_ℝ := by
  have hdi := hγ.intervalIntegrable_deriv_of_finiteDimensional
  set φ := toDual ℝ (EuclideanSpace ℝ (Fin d)) c
  have hc := φ.intervalIntegral_comp_comm hdi
  rw [hγ.integral_deriv_eq_sub_of_finiteDimensional] at hc
  exact ⟨⟨φ.integrable_comp hdi.1, φ.integrable_comp hdi.2⟩, by simpa [φ] using hc⟩

private lemma deriv_segment (τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s : ℝ ↦ x + (s / τ) • (y - x)) t = τ⁻¹ • (y - x) := by
  rw [show (fun s : ℝ ↦ x + (s / τ) • (y - x)) = fun s ↦ x + s • (τ⁻¹ • (y - x)) from
    funext fun s ↦ by simp only [div_eq_mul_inv, mul_smul]]
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (τ⁻¹ • (y - x))).const_add x).deriv

section MinimalActionBounds

variable {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}

/-- The straight-line segment connecting `x` to `y` in time `τ > 0` is admissible. -/
theorem IsTonelliLagrangian.isAdmissibleActionCurve_segment (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleActionCurve L τ x y (fun t ↦ x + (t / τ) • (y - x)) := by
  set v := τ⁻¹ • (y - x)
  have hlip : LipschitzWith ‖v‖₊ (fun t : ℝ ↦ x + t • v) :=
    LipschitzWith.of_dist_le_mul fun t s ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        ← Real.dist_eq, mul_comm]; rfl
  refine ⟨(show (fun t : ℝ ↦ x + (t / τ) • (y - x)) = fun t ↦ x + t • v from
      funext fun t ↦ by simp only [v, div_eq_mul_inv, mul_smul]) ▸
      hlip.lipschitzOnWith.absolutelyContinuousOnInterval,
    by simp, by simp [div_self hτ.ne'], ?_⟩
  simp_rw [deriv_segment]
  exact (hL.contDiff.continuous.comp ((continuous_const.add ((continuous_id.div_const τ).smul
    continuous_const)).prodMk continuous_const)).intervalIntegrable 0 τ

/-- The admissible action value set is nonempty whenever `τ > 0`. -/
theorem IsTonelliLagrangian.nonempty_admissibleActionValueSet (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin d)) :
    (admissibleActionValueSet L τ x y).Nonempty :=
  ⟨_, _, hL.isAdmissibleActionCurve_segment hτ x y, rfl⟩

/-- The admissible action value set is bounded below whenever `τ > 0`. -/
theorem IsTonelliLagrangian.bddBelow_admissibleActionValueSet (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin d)) :
    BddBelow (admissibleActionValueSet L τ x y) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  refine ⟨τ * m₀, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const hγ.2.2.2
      fun t _ ↦ hm₀ (γ t) (deriv γ t)

/-- Every admissible curve has action at least `minimalAction L τ x y`. -/
theorem IsTonelliLagrangian.minimalAction_le_integral_of_isAdmissibleActionCurve
    (hL : IsTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ)
    {x y : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsAdmissibleActionCurve L τ x y γ) :
    minimalAction L τ x y ≤ ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t) :=
  csInf_le (hL.bddBelow_admissibleActionValueSet hτ x y) ⟨γ, hγ, rfl⟩

/-- **Segment upper bound**: `ℰ_τ(x, y)` is at most `τ` times the supremum of `L(q, v)` over
`‖v‖ ≤ ‖y - x‖ / τ`. -/
theorem IsTonelliLagrangian.minimalAction_le_segment (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin d)) :
    minimalAction L τ x y ≤ τ * sSup (L '' (Set.univ ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖y - x‖ / τ))) := by
  set S := L '' (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖y - x‖ / τ))
  have hbdd : BddAbove S := by
    obtain ⟨B, _, hB⟩ := hL.isPhaseLatticePeriodic.exists_bound_on_ball hL.contDiff.continuous
      (div_nonneg (norm_nonneg (y - x)) hτ.le)
    refine ⟨B, ?_⟩; rintro _ ⟨⟨q, v⟩, ⟨_, hv⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB q v hv)
  have hγ := hL.isAdmissibleActionCurve_segment hτ x y
  have hv_norm : ‖τ⁻¹ • (y - x)‖ = ‖y - x‖ / τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), div_eq_inv_mul]
  exact (hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ hγ).trans <|
    (intervalIntegral.integral_mono_on hτ.le hγ.2.2.2 intervalIntegrable_const fun t _ ↦ by
      rw [deriv_segment]; exact le_csSup hbdd ⟨(_, _), ⟨mem_univ _, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv_norm.le⟩, rfl⟩).trans
      (by simp)

/-- Simultaneous integer lattice translation preserves `Dynamics.minimalAction`. -/
theorem IsTonelliLagrangian.minimalAction_intShift (hL : IsTonelliLagrangian L) (τ : ℝ)
    (k : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    minimalAction L τ (intShift k x) (intShift k y) = minimalAction L τ x y := by
  have hsh : ∀ (m : Fin d → ℤ) (a b : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleActionCurve L τ a b γ →
        IsAdmissibleActionCurve L τ (intShift m a) (intShift m b) (fun t ↦ intShift m (γ t)) ∧
        (∫ t in (0 : ℝ)..τ, L (intShift m (γ t), deriv (fun s ↦ intShift m (γ s)) t)) =
          ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t) := fun m a b γ hγ ↦ by
    have hf : (fun t ↦ L (intShift m (γ t), deriv (fun s ↦ intShift m (γ s)) t)) =
        fun t ↦ L (γ t, deriv γ t) := funext fun t ↦ by
      rw [show deriv (fun s ↦ intShift m (γ s)) t = deriv γ t from deriv_add_const _]
      exact hL.isPhaseLatticePeriodic (γ t) (deriv γ t) m
    exact ⟨⟨(isometry_intShift m).lipschitzWith.comp_absolutelyContinuousOnInterval hγ.1,
      congrArg (intShift m) hγ.2.1, congrArg (intShift m) hγ.2.2.1, hf ▸ hγ.2.2.2⟩, by rw [hf]⟩
  rw [minimalAction_apply, minimalAction_apply, show admissibleActionValueSet L τ (intShift k x)
      (intShift k y) = admissibleActionValueSet L τ x y from Set.ext fun a ↦ ⟨by
    rintro ⟨γ, hγ, rfl⟩; obtain ⟨hγ', heq⟩ := hsh (-k) _ _ γ hγ
    rw [intShift_neg_cancel, intShift_neg_cancel] at hγ'; exact ⟨_, hγ', heq⟩, by
    rintro ⟨γ, hγ, rfl⟩; obtain ⟨hγ', heq⟩ := hsh k _ _ γ hγ; exact ⟨_, hγ', heq⟩⟩]

/-- Subtracting the exact 1-form `⟪P, v⟫` tilts `Dynamics.minimalAction` by `-⟪P, y - x⟫`. -/
theorem IsTonelliLagrangian.minimalAction_tilt (hL : IsTonelliLagrangian L)
    (P : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin d)) :
    minimalAction (fun xv ↦ L xv - ⟪P, xv.2⟫_ℝ) τ x y = tiltedMinimalAction L P τ x y := by
  have hset : admissibleActionValueSet (fun xv ↦ L xv - ⟪P, xv.2⟫_ℝ) τ x y =
      (fun a ↦ a - ⟪P, y - x⟫_ℝ) '' admissibleActionValueSet L τ x y := Set.ext fun a ↦ ⟨by
    rintro ⟨γ, hγ, rfl⟩; obtain ⟨hP, heq⟩ := inner_deriv_intervalIntegrable_and_integral hγ.1 P
    rw [hγ.2.1, hγ.2.2.1] at heq
    have hLi : IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ := by
      simpa only [sub_add_cancel] using hγ.2.2.2.add hP
    exact ⟨_, ⟨γ, ⟨hγ.1, hγ.2.1, hγ.2.2.1, hLi⟩, rfl⟩,
      by dsimp only; rw [intervalIntegral.integral_sub hLi hP, heq]⟩, by
    rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    obtain ⟨hP, heq⟩ := inner_deriv_intervalIntegrable_and_integral hγ.1 P
    rw [hγ.2.1, hγ.2.2.1] at heq
    exact ⟨γ, ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.sub hP⟩,
      by dsimp only; rw [intervalIntegral.integral_sub hγ.2.2.2 hP, heq]⟩⟩
  have hne := hL.nonempty_admissibleActionValueSet hτ x y
  have hbdd := hL.bddBelow_admissibleActionValueSet hτ x y
  have hbdd' : BddBelow ((fun a ↦ a - ⟪P, y - x⟫_ℝ) '' admissibleActionValueSet L τ x y) :=
    let ⟨m, hm⟩ := hbdd; ⟨m - ⟪P, y - x⟫_ℝ, by rintro _ ⟨a, ha, rfl⟩; linarith [hm ha]⟩
  rw [minimalAction_apply, tiltedMinimalAction_apply, minimalAction_apply, hset]
  exact le_antisymm
    (le_sub_iff_add_le.mpr <| le_csInf hne fun a ha ↦ by linarith [csInf_le hbdd' ⟨a, ha, rfl⟩])
    (le_csInf (hne.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ by linarith [csInf_le hbdd ha])

end MinimalActionBounds

/-- Positive witness: the constant curve `0` is admissible for `(1 / 2) ‖v‖²` on `[0, 1]`. -/
theorem isAdmissibleActionCurve_const_zero : IsAdmissibleActionCurve
    (fun xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2)
    1 0 0 (fun _ ↦ 0) := by
  simpa using isTonelliLagrangian_half_norm_sq.isAdmissibleActionCurve_segment one_pos
    (0 : EuclideanSpace ℝ (Fin d)) 0

/-- Negative witness: for `d ≠ 0`, the constant curve `0` fails admissibility for right endpoint
`EuclideanSpace.single 0 1`. -/
theorem not_isAdmissibleActionCurve_const_single [NeZero d] : ¬ IsAdmissibleActionCurve
    (fun xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2)
    1 0 (EuclideanSpace.single 0 1) (fun _ ↦ 0) := fun h ↦ by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h.2.2.1; simp at h1

end MinimalAction

/-! ### Tonelli's existence theorem for absolutely continuous minimizers -/

section TonelliExistence

section PrivateHelpers

local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} {L : 𝔼 d × 𝔼 d → ℝ} {τ : ℝ} {x y : 𝔼 d}

private lemma mul_norm_sub_le_action_subinterval (hτ : 0 < τ) {η : ℝ → 𝔼 d}
    (hη : IsAdmissibleActionCurve L τ x y η) {M C : ℝ} (m₀ : ℝ) (hM : 0 < M)
    (hC : ∀ q v, M * ‖v‖ - C ≤ L (q, v)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) τ)
    (hb : b ∈ Icc (0 : ℝ) τ) (hab : a ≤ b) :
    M * ‖η b - η a‖ ≤
      (∫ t in Ioc a b, (L (η t, deriv η t) - m₀)) + (max (C + m₀) 0 + 1) * (b - a) := by
  have hηs := hη.1.mono (by rw [uIcc_of_le hab, uIcc_of_le hτ.le]; exact Icc_subset_Icc ha.1 hb.2)
  have hLi : IntegrableOn (fun t ↦ L (η t, deriv η t) - m₀) (Ioc a b) volume :=
    (hη.2.2.2.sub intervalIntegrable_const).1.mono_set (Ioc_subset_Ioc ha.1 hb.2)
  have hKi : IntegrableOn (fun _ : ℝ ↦ max (C + m₀) 0 + 1) (Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono : (∫ t in Ioc a b, M * ‖deriv η t‖) ≤
      ∫ t in Ioc a b, ((L (η t, deriv η t) - m₀) + (max (C + m₀) 0 + 1)) :=
    integral_mono (hηs.integrableOn_deriv_Ioc.norm.const_mul M) (hLi.add hKi)
      fun t ↦ by linarith [hC (η t) (deriv η t), le_max_left (C + m₀) 0]
  rw [integral_const_mul, integral_add hLi hKi, setIntegral_const, Measure.real_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
    mul_comm (b - a)] at hmono
  exact (mul_le_mul_of_nonneg_left (by
    rw [← hηs.integral_deriv_eq_sub_of_finiteDimensional, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.norm_integral_le_integral_norm hab) hM.le).trans hmono

private lemma exists_equi_ac_and_ball_of_action_le (hL : IsTonelliLagrangian L) (hτ : 0 < τ)
    (A : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ η, IsAdmissibleActionCurve L τ x y η →
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) ≤ A →
      ∀ E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 τ,
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < δ →
        (∑ i ∈ Finset.range E.1, dist (η (E.2 i).1) (η (E.2 i).2)) ≤ ε / 2) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ η, IsAdmissibleActionCurve L τ x y η →
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) ≤ A →
      ∀ t ∈ Icc (0 : ℝ) τ, η t ∈ Metric.closedBall x R) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  set D := max (A - τ * m₀) 0 + 1; have hD : 0 < D := by linarith [le_max_right (A - τ * m₀) 0]
  have htot : ∀ η, IsAdmissibleActionCurve L τ x y η →
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) ≤ A →
      (∫ t in Ioc 0 τ, (L (η t, deriv η t) - m₀)) ≤ D := fun η hη hηA ↦ by
    have : (∫ t in Ioc 0 τ, (L (η t, deriv η t) - m₀)) =
        (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) - τ * m₀ := by
      rw [← intervalIntegral.integral_of_le hτ.le,
        intervalIntegral.integral_sub hη.2.2.2 intervalIntegrable_const]; simp
    linarith [le_max_left (A - τ * m₀) 0]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · set M := 4 * D / ε
    have hM : 0 < M := by positivity
    obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound M
    set K := max (C + m₀) 0 + 1; have hK : 0 < K := by linarith [le_max_right (C + m₀) 0]
    refine ⟨D / K, div_pos hD hK, fun η hη hηA E hE hlen ↦ ?_⟩
    have hLi := (hη.2.2.2.sub (intervalIntegrable_const (c := m₀))).1
    have hsum := Finset.sum_le_sum (s := Finset.range E.1) fun i hi ↦
        show M * dist (η (E.2 i).1) (η (E.2 i).2) ≤
          (∫ t in uIoc (E.2 i).1 (E.2 i).2, (L (η t, deriv η t) - m₀)) +
            K * dist (E.2 i).1 (E.2 i).2 by
      have h1 : (E.2 i).1 ∈ Icc 0 τ := uIcc_of_le hτ.le ▸ (hE.1 i hi).1
      have h2 : (E.2 i).2 ∈ Icc 0 τ := uIcc_of_le hτ.le ▸ (hE.1 i hi).2
      rw [show dist (η (E.2 i).1) (η (E.2 i).2) =
          ‖η (max (E.2 i).1 (E.2 i).2) - η (min (E.2 i).1 (E.2 i).2)‖ by
        rcases le_total (E.2 i).1 (E.2 i).2 with h | h <;> simp [h, dist_eq_norm, norm_sub_rev],
        Real.dist_eq, ← max_sub_min_eq_abs', uIoc]
      exact mul_norm_sub_le_action_subinterval hτ hη m₀ hM hC
        ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2⟩
        ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩ min_le_max
    have hunion := (integral_biUnion_finset (Finset.range E.1) (fun _ _ ↦ measurableSet_uIoc) hE.2
      fun i hi ↦ hLi.mono_set (by
        have h := AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hE
          (Finset.mem_range.mp hi); rwa [uIoc_of_le hτ.le] at h)).symm
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hunion] at hsum
    have hleD := (setIntegral_mono_set hLi
      (Eventually.of_forall fun t ↦ sub_nonneg.mpr (hm₀ (η t) (deriv η t)))
      (show (⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2) ⊆ Ioc 0 τ by
        simpa only [uIoc_of_le hτ.le] using
          AbsolutelyContinuousOnInterval.biUnion_uIoc_subset_of_mem_disjWithin hE).eventuallySubset)
      |>.trans (htot η hη hηA)
    have hKle : K * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 ≤ D := by
      have := mul_le_mul_of_nonneg_left hlen.le hK.le; rwa [mul_div_cancel₀ D hK.ne'] at this
    rw [← show 2 * D / M = ε / 2 by dsimp only [M]; field_simp [hD.ne', hε.ne']; ring,
      le_div_iff₀ hM, mul_comm]; linarith
  · obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound 1
    set K := max (C + m₀) 0 + 1; have hK : 0 < K := by linarith [le_max_right (C + m₀) 0]
    refine ⟨D + K * τ, by positivity, fun η hη hηA t ht ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← hη.2.1]
    have h1 := mul_norm_sub_le_action_subinterval hτ hη m₀ one_pos hC
      (left_mem_Icc.mpr hτ.le) ht ht.1
    have h2 := (setIntegral_mono_set (hη.2.2.2.sub (intervalIntegrable_const (c := m₀))).1
      (Eventually.of_forall fun s ↦ sub_nonneg.mpr (hm₀ (η s) (deriv η s)))
      (Ioc_subset_Ioc_right ht.2).eventuallySubset).trans (htot η hη hηA)
    linarith [mul_le_mul_of_nonneg_left ht.2 hK.le]

private lemma exists_ac_subseq_of_action_le (hL : IsTonelliLagrangian L) (hτ : 0 < τ) {A : ℝ}
    {γ_seq : ℕ → ℝ → 𝔼 d} (hγ_seq : ∀ n, IsAdmissibleActionCurve L τ x y (γ_seq n))
    (hγ_leA : ∀ n, (∫ t in (0 : ℝ)..τ, L (γ_seq n t, deriv (γ_seq n) t)) ≤ A) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → 𝔼 d), StrictMono φ ∧ AbsolutelyContinuousOnInterval γ 0 τ ∧
      γ 0 = x ∧ γ τ = y ∧ TendstoUniformlyOn (fun n ↦ γ_seq (φ n)) γ atTop (Icc 0 τ) := by
  obtain ⟨hequi, R, _, hball⟩ := exists_equi_ac_and_ball_of_action_le hL hτ A
  let I : Type := Icc (0 : ℝ) τ
  let F : ℕ → (I →ᵇ 𝔼 d) := fun n ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun t : I ↦ γ_seq n t.1, (hγ_seq n).1.continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ by rw [uIcc_of_le hτ.le]; exact t.2⟩
    (2 * R) fun s t ↦ (dist_triangle_right (γ_seq n s.1) (γ_seq n t.1) x).trans (by
      linarith [Metric.mem_closedBall.mp (hball _ (hγ_seq n) (hγ_leA n) s.1 s.2),
        Metric.mem_closedBall.mp (hball _ (hγ_seq n) (hγ_leA n) t.1 t.2)])
  have hF_eq : Equicontinuous ((↑) : range F → I → 𝔼 d) := fun t₀ ↦ by
    rw [Metric.equicontinuousAt_iff_right]; intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hequi ε hε
    rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun t ht ⟨u, hu⟩ ↦ ?_⟩; obtain ⟨n, rfl⟩ := hu
    let E : ℕ × (ℕ → ℝ × ℝ) := (1, fun _ ↦ (t₀.1, t.1))
    have hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 τ :=
      ⟨fun i hi ↦ by simp only [E, Finset.mem_range, Nat.lt_one_iff] at hi ⊢; subst hi
                     rw [uIcc_of_le hτ.le]; exact ⟨t₀.2, t.2⟩,
       fun i hi j hj hij ↦ by simp only [E, Finset.coe_range, mem_Iio, Nat.lt_one_iff] at hi hj
                              exact (hij (hi.trans hj.symm)).elim⟩
    have hle := hδ_ac _ (hγ_seq n) (hγ_leA n) E hE (by
      simpa only [E, Finset.range_one, Finset.sum_singleton, dist_comm, ← Subtype.dist_eq] using ht)
    simp only [E, Finset.range_one, Finset.sum_singleton] at hle
    exact lt_of_le_of_lt hle (by linarith)
  obtain ⟨G, -, φ, hφ_mono, hφ_lim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall x R) (isCompact_closedBall x R) (range F)
    (fun _ t ⟨n, hn⟩ ↦ hn ▸ hball _ (hγ_seq n) (hγ_leA n) t.1 t.2) hF_eq).isSeqCompact
    (fun n ↦ subset_closure (mem_range_self n))
  let γ : ℝ → 𝔼 d := fun t ↦ G ⟨max 0 (min τ t), le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
  have hγ_unif : TendstoUniformlyOn (fun n ↦ γ_seq (φ n)) γ atTop (Icc 0 τ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim) ε hε)
    exact eventually_atTop.mpr ⟨N, fun n hn t ht ↦ by
      rw [show γ t = G ⟨t, ht⟩ by dsimp only [γ]; congr 1; ext; simp [ht.1, ht.2]]; exact hN n hn _⟩
  have hpt : ∀ t ∈ Icc 0 τ, ∀ c, (∀ n, γ_seq (φ n) t = c) → γ t = c := fun t ht c hc ↦
    tendsto_nhds_unique (by simpa only [show (fun n ↦ γ_seq (φ n) t) = fun _ ↦ c from funext hc]
      using hγ_unif.tendsto_at ht) tendsto_const_nhds
  refine ⟨φ, γ, hφ_mono, ?_, hpt 0 (left_mem_Icc.mpr hτ.le) x fun n ↦ (hγ_seq (φ n)).2.1,
    hpt τ (right_mem_Icc.mpr hτ.le) y fun n ↦ (hγ_seq (φ n)).2.2.1, hγ_unif⟩
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hequi ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  linarith [le_of_tendsto (tendsto_finsetSum (Finset.range E.1) fun i hi ↦
    (hγ_unif.tendsto_at (uIcc_of_le hτ.le ▸ (hE.1 i hi).1)).dist
      (hγ_unif.tendsto_at (uIcc_of_le hτ.le ▸ (hE.1 i hi).2)))
    (Eventually.of_forall fun n ↦ hδ_ac _ (hγ_seq (φ n)) (hγ_leA (φ n)) E hE hlen)]

private lemma integral_supporting_le_of_continuous (hL : IsTonelliLagrangian L) (hτ : 0 < τ)
    {γ_seq : ℕ → ℝ → 𝔼 d} {γ : ℝ → 𝔼 d} (hγ_seq : ∀ n, IsAdmissibleActionCurve L τ x y (γ_seq n))
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 τ)
    (hγ_unif : TendstoUniformlyOn γ_seq γ atTop (Icc 0 τ))
    (hact_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..τ, L (γ_seq n s, deriv (γ_seq n) s))
      atTop (𝓝 (minimalAction L τ x y))) {q : ℝ → 𝔼 d} (hq : Continuous q) :
    ∫ s in (0 : ℝ)..τ, (⟪q s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, q s)) ≤
      minimalAction L τ x y := by
  set H := fenchelLagrangian L; have hH := hL.isTonelliHamiltonian_fenchelLagrangian
  obtain ⟨s₀, _, hs₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hτ.le⟩ hq.norm.continuousOn
  obtain ⟨B, _, hB⟩ := hH.exists_c2_bounds_on_ball (norm_nonneg (q s₀))
  have hγ_di := hγ_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hγ_c : ContinuousOn γ (Icc 0 τ) := uIcc_of_le hτ.le ▸ hγ_ac.continuousOn
  have hint_in : IntervalIntegrable (fun s ↦ ⟪q s, deriv γ s⟫_ℝ) volume 0 τ :=
    ⟨(hγ_ac.integrableOn_deriv_Ioc.norm.const_mul ‖q s₀‖).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hq.aestronglyMeasurable.prodMk hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable))
      (by rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall fun s hs ↦
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (hs₀ (Ioc_subset_Icc_self hs)) (norm_nonneg _))), by simp [Ioc_eq_empty_of_le hτ.le]⟩
  have hint_H : IntervalIntegrable (fun s ↦ H (γ s, q s)) volume 0 τ :=
    (hH.contDiff.continuous.comp_continuousOn
      (hγ_ac.continuousOn.prodMk hq.continuousOn)).intervalIntegrable
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set S_n := (∫ s in (0 : ℝ)..τ, ‖deriv γ s‖) + τ + 1
  have hS : 0 < S_n := by
    have : 0 ≤ ∫ s in (0 : ℝ)..τ, ‖deriv γ s‖ :=
      intervalIntegral.integral_nonneg hτ.le fun _ _ ↦ norm_nonneg _
    linarith
  set η := ε / S_n; have hη : 0 < η := div_pos hε hS
  obtain ⟨δ₁, hδ₁, hq_δ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq.continuousOn) η hη
  obtain ⟨δ₂, hδ₂, hH_δ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous <|
      hH.contDiff.continuous.comp_continuousOn ((hγ_c.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (hq.continuousOn.comp continuousOn_snd mapsTo_snd_prod))) η hη
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm⟩ := exists_nat_gt (τ / δ); have hm_r : (0 : ℝ) < m := (div_pos hτ hδ).trans hm
  have hstep : τ / m < δ := (div_lt_iff₀ hm_r).mpr (by rwa [div_lt_iff₀ hδ, mul_comm] at hm)
  set t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ / m
  have ht0 : t 0 = 0 := by simp [t]
  have htm : t m = τ := by simp [t, mul_div_cancel_left₀ τ hm_r.ne']
  have ht_mono : ∀ k < m, t k ≤ t (k + 1) := fun k _ ↦ by dsimp only [t]; gcongr; simp
  have ht_mem : ∀ k ≤ m, t k ∈ Icc (0 : ℝ) τ := fun k hk ↦ ⟨by dsimp only [t]; positivity, by
    dsimp only [t]; rw [div_le_iff₀ hm_r]; nlinarith [show (k : ℝ) ≤ m from Nat.cast_le.mpr hk]⟩
  have hsub_k : ∀ k < m, uIcc (t k) (t (k + 1)) ⊆ uIcc 0 τ := fun k hkm ↦ by
    rw [uIcc_of_le (ht_mono k hkm), uIcc_of_le hτ.le]
    exact Icc_subset_Icc (ht_mem k hkm.le).1 (ht_mem (k + 1) hkm).2
  let G_step : (ℝ → 𝔼 d) → ℕ → ℝ := fun η k ↦
    ⟪q (t k), η (t (k + 1)) - η (t k)⟫_ℝ - ∫ s in (t k)..(t (k + 1)), H (η s, q (t k))
  have hG_eq : ∀ {η : ℝ → 𝔼 d} {k}, k < m → AbsolutelyContinuousOnInterval η 0 τ →
      IntervalIntegrable (fun s ↦ ⟪q (t k), deriv η s⟫_ℝ - H (η s, q (t k)))
        volume (t k) (t (k + 1)) ∧
      G_step η k = ∫ s in (t k)..(t (k + 1)), (⟪q (t k), deriv η s⟫_ℝ - H (η s, q (t k))) := by
    intro η k hkm hη_ac; have hac := hη_ac.mono (hsub_k k hkm)
    obtain ⟨hin, heq⟩ := inner_deriv_intervalIntegrable_and_integral hac (q (t k))
    have hHi : IntervalIntegrable (fun s ↦ H (η s, q (t k))) volume (t k) (t (k + 1)) :=
      (hH.contDiff.continuous.comp_continuousOn
        (hac.continuousOn.prodMk continuousOn_const)).intervalIntegrable
    exact ⟨hin.sub hHi, by dsimp only [G_step]; rw [← heq, intervalIntegral.integral_sub hin hHi]⟩
  have hgrid : (∑ k ∈ Finset.range m, G_step γ k) ≤ minimalAction L τ x y := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum (f := fun k n ↦ G_step (γ_seq n) k)
      (Finset.range m) fun k hk ↦ ?_) hact_lim (Eventually.of_forall fun n ↦ ?_)
    · have hkm := Finset.mem_range.mp hk
      refine (tendsto_const_nhds.inner ((hγ_unif.tendsto_at (ht_mem (k + 1) hkm)).sub
        (hγ_unif.tendsto_at (ht_mem k hkm.le)))).sub
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
          (Eventually.of_forall fun n ↦ ((hH.contDiff.continuous.comp_continuousOn
            (((hγ_seq n).1.mono (hsub_k k hkm)).continuousOn.prodMk continuousOn_const)).mono
              uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun s _ ↦ by
            simpa only [Real.norm_eq_abs] using
              (hB (γ_seq n s) (q (t k)) (hs₀ (ht_mem k hkm.le))).1)
          intervalIntegrable_const (Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le (ht_mono k hkm)] at hs
            exact (hH.contDiff.continuous.tendsto (γ s, q (t k))).comp ((hγ_unif.tendsto_at
              ⟨le_trans (ht_mem k hkm.le).1 hs.1.le, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩)
                |>.prodMk_nhds tendsto_const_nhds)))
    · have hsum := Finset.sum_le_sum (s := Finset.range m) fun k hk ↦
          show G_step (γ_seq n) k ≤ ∫ s in (t k)..(t (k + 1)), L (γ_seq n s, deriv (γ_seq n) s) by
        have hkm := Finset.mem_range.mp hk; obtain ⟨hGi, hGe⟩ := hG_eq hkm (hγ_seq n).1; rw [hGe]
        refine intervalIntegral.integral_mono_on (ht_mono k hkm) hGi
          ((hγ_seq n).2.2.2.mono_set (hsub_k k hkm)) fun s _ ↦ ?_
        have h := inner_le_add_fenchelDual (hL.isLocallyUniformlyConvex_fiber (γ_seq n s))
          (hL.isSuperlinear_fiber (γ_seq n s)) (deriv (γ_seq n) s) (q (t k))
        rw [real_inner_comm] at h
        change ⟪q (t k), deriv (γ_seq n) s⟫_ℝ -
          fenchelDual (fun v' ↦ L (γ_seq n s, v')) (q (t k)) ≤ L (γ_seq n s, deriv (γ_seq n) s)
        linarith
      rwa [intervalIntegral.sum_integral_adjacent_intervals
        (fun k hkm ↦ (hγ_seq n).2.2.2.mono_set (hsub_k k hkm)), ht0, htm] at hsum
  have hsum := Finset.sum_le_sum (s := Finset.range m) fun k hk ↦
      show (∫ s in (t k)..(t (k + 1)), (⟪q s, deriv γ s⟫_ℝ - H (γ s, q s))) ≤
        G_step γ k + ∫ s in (t k)..(t (k + 1)), (η * ‖deriv γ s‖ + η) by
    have hkm := Finset.mem_range.mp hk; obtain ⟨hGi, hGe⟩ := hG_eq hkm hγ_ac
    have hdi := ((hγ_di.norm.const_mul η).add
      (intervalIntegrable_const (c := η))).mono_set (hsub_k k hkm)
    rw [hGe, ← intervalIntegral.integral_add hGi hdi]
    refine intervalIntegral.integral_mono_on (ht_mono k hkm)
      ((hint_in.sub hint_H).mono_set (hsub_k k hkm)) (hGi.add hdi) fun s hs ↦ ?_
    have hsm : s ∈ Icc 0 τ :=
      ⟨le_trans (ht_mem k hkm.le).1 hs.1, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
    have hdst : dist s (t k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : t (k + 1) - t k = τ / m := by dsimp only [t]; push_cast; ring
      linarith [hs.2]
    have hqc : ‖q s - q (t k)‖ ≤ η := by simpa only [dist_eq_norm] using
      (hq_δ s hsm (t k) (ht_mem k hkm.le) (lt_of_lt_of_le hdst (min_le_left _ _))).le
    have hHc : |H (γ s, q (t k)) - H (γ s, q s)| ≤ η := by
      simpa only [Real.dist_eq, Function.comp_apply] using
        (hH_δ (s, t k) ⟨hsm, ht_mem k hkm.le⟩ (s, s) ⟨hsm, hsm⟩
          (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
              exact lt_of_lt_of_le hdst (min_le_right _ _))).le
    have hind : ⟪q s, deriv γ s⟫_ℝ - ⟪q (t k), deriv γ s⟫_ℝ ≤ η * ‖deriv γ s‖ := by
      rw [← inner_sub_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hqc (norm_nonneg _))
    linarith [le_abs_self (H (γ s, q (t k)) - H (γ s, q s))]
  rw [Finset.sum_add_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hkm ↦ (hint_in.sub hint_H).mono_set (hsub_k k hkm)),
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hkm ↦ ((hγ_di.norm.const_mul η).add intervalIntegrable_const).mono_set (hsub_k k hkm)),
    ht0, htm, intervalIntegral.integral_add (hγ_di.norm.const_mul η) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hsum
  have h1 := mul_le_mul_of_nonneg_left
    (show (∫ s in (0 : ℝ)..τ, ‖deriv γ s‖) + τ ≤ S_n by dsimp only [S_n]; linarith) hη.le
  rw [div_mul_cancel₀ ε hS.ne'] at h1; linarith

private lemma integral_truncated_gradient_le (hL : IsTonelliLagrangian L) (hτ : 0 < τ)
    {γ : ℝ → 𝔼 d} (hγ_ac : AbsolutelyContinuousOnInterval γ 0 τ)
    (hcont_bound : ∀ q : ℝ → 𝔼 d, Continuous q →
      ∫ s in (0 : ℝ)..τ, (⟪q s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, q s)) ≤
        minimalAction L τ x y) {R : ℝ} (hR : 0 ≤ R) :
    let pR := fun s ↦ if ‖deriv γ s‖ ≤ R then gradient (fun v ↦ L (γ s, v)) (deriv γ s) else 0
    IntegrableOn (fun s ↦ ⟪pR s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, pR s)) (Ioc 0 τ) volume ∧
      (∫ s in Ioc 0 τ, (⟪pR s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, pR s))) ≤
        minimalAction L τ x y := by
  intro pR; set H := fenchelLagrangian L; have hH := hL.isTonelliHamiltonian_fenchelLagrangian
  set μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  set G : 𝔼 d × 𝔼 d → 𝔼 d := fun xv ↦ gradient (fun v' ↦ L (xv.1, v')) xv.2
  have hG_c : Continuous G := continuous_snd.comp (contDiff_fiberGradientMap hL.contDiff).continuous
  obtain ⟨M₀, _, hM₀⟩ := (show IsPhaseLatticePeriodic G from fun q v k ↦ by
    simp only [G, show (fun v' ↦ L (intShift k q, v')) = fun v' ↦ L (q, v') from
      funext fun v' ↦ hL.isPhaseLatticePeriodic q v' k]).exists_bound_on_ball hG_c hR
  set MR := max M₀ 1; have hMR : 0 < MR := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpR_bdd : ∀ s, ‖pR s‖ ≤ MR := fun s ↦ by
    dsimp only [pR]; split_ifs with hs
    · exact (hM₀ (γ s) (deriv γ s) hs).trans (le_max_left _ _)
    · rw [norm_zero]; exact hMR.le
  have hγ_c : ContinuousOn γ (Ioc 0 τ) :=
    hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hτ.le).symm.subset)
  have hpR_m : AEStronglyMeasurable pR μ := ((hG_c.measurable.indicator
    (isClosed_le continuous_snd.norm continuous_const).measurableSet).comp_aemeasurable
      ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk
        hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  have hpR_int : Integrable pR μ := Integrable.of_bound hpR_m MR (Eventually.of_forall hpR_bdd)
  choose g hg_err hg_int using fun k : ℕ ↦
    hpR_int.exists_boundedContinuous_lintegral_sub_le (ε := ((k : ℝ≥0∞) + 1)⁻¹)
      (ENNReal.inv_ne_zero.mpr (by simp))
  have hg_eLp : Tendsto (fun k ↦ eLpNorm (fun s ↦ g k s - pR s) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ ↦ zero_le) fun k ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm (show AEStronglyMeasurable (fun s ↦ g k s - pR s) μ from
          ((hg_int k).sub hpR_int).aestronglyMeasurable)]
        simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
          show (fun s ↦ ‖g k s - pR s‖ₑ) = fun s ↦ ‖pR s - g k s‖ₑ from
            funext fun s ↦ by rw [← eNorm_neg, neg_sub]] using hg_err k
  obtain ⟨ψ, _, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg_eLp).exists_seq_tendsto_ae
  let cl : 𝔼 d → 𝔼 d := fun v ↦ (MR / max MR ‖v‖) • v
  have hcl_c : Continuous cl := (continuous_const.div (continuous_const.max continuous_norm)
    fun v ↦ (lt_of_lt_of_le hMR (le_max_left MR ‖v‖)).ne').smul continuous_id
  have hcl_n : ∀ v, ‖cl v‖ ≤ MR := fun v ↦ by
    have hd : 0 < max MR ‖v‖ := lt_of_lt_of_le hMR (le_max_left MR ‖v‖)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hMR.le hd.le),
      div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_max_right MR ‖v‖) hMR.le
  let q : ℕ → ℝ → 𝔼 d := fun k s ↦ cl (g (ψ k) s)
  have hq_c : ∀ k, Continuous (q k) := fun k ↦ hcl_c.comp (g (ψ k)).continuous
  let Φ : (ℝ → 𝔼 d) → ℝ → ℝ := fun v s ↦ ⟪v s, deriv γ s⟫_ℝ - H (γ s, v s)
  obtain ⟨BH, _, hH2⟩ := hH.exists_c2_bounds_on_ball hMR.le
  let bnd := fun s ↦ MR * ‖deriv γ s‖ + BH
  have hbnd_i : Integrable bnd μ := (hγ_ac.integrableOn_deriv_Ioc.norm.const_mul MR).add
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hnb : ∀ v : ℝ → 𝔼 d, (∀ s, ‖v s‖ ≤ MR) → ∀ s, ‖Φ v s‖ ≤ bnd s :=
    fun v hv s ↦ (norm_sub_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv s) (norm_nonneg _)))
      (by simpa only [Real.norm_eq_abs] using (hH2 (γ s) (v s) (hv s)).1))
  have hpm : ∀ v : ℝ → 𝔼 d, AEStronglyMeasurable v μ → AEStronglyMeasurable (Φ v) μ := fun v hv ↦
    (continuous_inner.comp_aestronglyMeasurable
      (hv.prodMk hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable)).sub
        (hH.contDiff.continuous.comp_aestronglyMeasurable
          ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk hv))
  have hlim := tendsto_integral_of_dominated_convergence bnd
    (fun k ↦ hpm (q k) (hq_c k).aestronglyMeasurable) hbnd_i
    (fun k ↦ Eventually.of_forall (hnb (q k) fun s ↦ hcl_n (g (ψ k) s)))
    (by filter_upwards [hψ_ae] with s hs
        have hq_s : Tendsto (fun k ↦ q k s) atTop (𝓝 (pR s)) :=
          (show cl (pR s) = pR s by
            simp only [cl, max_eq_left (hpR_bdd s), div_self hMR.ne', one_smul]) ▸
            (hcl_c.tendsto (pR s)).comp hs
        exact (hq_s.inner tendsto_const_nhds).sub ((hH.contDiff.continuous.tendsto (γ s, pR s)).comp
          (tendsto_const_nhds.prodMk_nhds hq_s)))
  exact ⟨hbnd_i.mono' (hpm pR hpR_m) (Eventually.of_forall (hnb pR hpR_bdd)),
    le_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      simpa only [μ, ← intervalIntegral.integral_of_le hτ.le] using hcont_bound (q k) (hq_c k))⟩

end PrivateHelpers

variable {d : ℕ}

/-- **Tonelli's existence theorem.** For any periodic `C²` Tonelli Lagrangian `L`, duration `τ > 0`,
and endpoints `x, y : EuclideanSpace ℝ (Fin d)`, there exists an admissible absolutely continuous
curve `γ` connecting `x` to `y` in time `τ` attaining `minimalAction L τ x y`. -/
theorem IsTonelliLagrangian.exists_isAdmissibleActionCurve_eq_minimalAction
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), IsAdmissibleActionCurve L τ x y γ ∧
      (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y := by
  have hne := hL.nonempty_admissibleActionValueSet hτ x y
  have hex : ∀ n : ℕ, ∃ η, IsAdmissibleActionCurve L τ x y η ∧
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) < minimalAction L τ x y + 1 / ((n : ℝ) + 1) :=
    fun n ↦
      let ⟨_, ⟨η, hη, rfl⟩, ha⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (by positivity))
      ⟨η, hη, ha⟩
  choose γ_seq hγ_seq hγ_lt using hex
  have hact_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..τ, L (γ_seq n t, deriv (γ_seq n) t))
      atTop (𝓝 (minimalAction L τ x y)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ (hγ_seq n))
      (fun n ↦ (hγ_lt n).le)
  obtain ⟨φ, γ, hφ_mono, hγ_ac, hγ0, hγτ, hγ_unif⟩ := exists_ac_subseq_of_action_le hL hτ hγ_seq
    (A := minimalAction L τ x y + 1) fun n ↦ by
      linarith [hγ_lt n,
        show (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
  have hcont_bound : ∀ q : ℝ → EuclideanSpace ℝ (Fin d), Continuous q →
      ∫ s in (0 : ℝ)..τ, (⟪q s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, q s)) ≤
        minimalAction L τ x y :=
    fun q hq ↦ integral_supporting_le_of_continuous hL hτ (fun n ↦ hγ_seq (φ n)) hγ_ac hγ_unif
      (hact_lim.comp hφ_mono.tendsto_atTop) hq
  set H := fenchelLagrangian L; have hH := hL.isTonelliHamiltonian_fenchelLagrangian
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨B₀, _, hB₀⟩ := hH.exists_c2_bounds_on_ball le_rfl
  set c₀ := min m₀ (-B₀); set μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  have hc₀_i : Integrable (fun _ : ℝ ↦ c₀) μ := integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsub_eq : ∀ f : ℝ → ℝ, Integrable f μ →
      (∫ s, (f s - c₀) ∂μ) = (∫ s, f s ∂μ) - τ * c₀ := fun f hf ↦ by
    rw [integral_sub hf hc₀_i, setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.le), sub_zero, smul_eq_mul]
  let pN : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n s ↦
    if ‖deriv γ s‖ ≤ (n : ℝ) then gradient (fun v ↦ L (γ s, v)) (deriv γ s) else 0
  let gN : ℕ → ℝ → ℝ := fun n s ↦ ⟪pN n s, deriv γ s⟫_ℝ - H (γ s, pN n s) - c₀
  have hopt : ∀ s, ⟪gradient (fun v ↦ L (γ s, v)) (deriv γ s), deriv γ s⟫_ℝ -
      H (γ s, gradient (fun v ↦ L (γ s, v)) (deriv γ s)) = L (γ s, deriv γ s) := fun s ↦ by
    have heq := (inner_eq_add_fenchelDual_iff (hL.isLocallyUniformlyConvex_fiber (γ s))
      (hL.isSuperlinear_fiber (γ s)) (deriv γ s)
      (gradient (fun v ↦ L (γ s, v)) (deriv γ s))).mpr rfl
    rw [real_inner_comm] at heq; change ⟪gradient (fun v ↦ L (γ s, v)) (deriv γ s), deriv γ s⟫_ℝ -
      fenchelDual (fun v ↦ L (γ s, v)) (gradient (fun v ↦ L (γ s, v)) (deriv γ s)) = _; linarith
  have hgN_nn : ∀ n s, 0 ≤ gN n s := fun n s ↦ by
    dsimp only [gN, pN]; split_ifs with hs
    · rw [hopt s]; linarith [hm₀ (γ s) (deriv γ s), min_le_left m₀ (-B₀)]
    · rw [inner_zero_left, zero_sub]
      linarith [le_abs_self (H (γ s, 0)), (hB₀ (γ s) 0 (by simp)).1, min_le_right m₀ (-B₀)]
  have hgN_lim : ∀ s, Tendsto (fun n ↦ ENNReal.ofReal (gN n s)) atTop
      (𝓝 (ENNReal.ofReal (L (γ s, deriv γ s) - c₀))) := fun s ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop ⌈‖deriv γ s‖⌉₊] with n hn
    simp only [gN, pN, (Nat.le_ceil _).trans (Nat.cast_le.mpr hn), ↓reduceIte, hopt s]
  have hgN_le : ∀ n : ℕ, Integrable (gN n) μ ∧
      (∫⁻ s, ENNReal.ofReal (gN n s) ∂μ) ≤
        ENNReal.ofReal (minimalAction L τ x y - τ * c₀) := fun n ↦ by
    obtain ⟨hint, hle⟩ := integral_truncated_gradient_le hL hτ hγ_ac hcont_bound (Nat.cast_nonneg n)
    have hint' : Integrable (gN n) μ := hint.sub hc₀_i
    refine ⟨hint', ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall (hgN_nn n))]
    exact ENNReal.ofReal_le_ofReal (by rw [hsub_eq _ hint]; linarith)
  have hfatou : ∫⁻ s, ENNReal.ofReal (L (γ s, deriv γ s) - c₀) ∂μ ≤
      ENNReal.ofReal (minimalAction L τ x y - τ * c₀) := by
    calc ∫⁻ s, ENNReal.ofReal (L (γ s, deriv γ s) - c₀) ∂μ
        = ∫⁻ s, liminf (fun n ↦ ENNReal.ofReal (gN n s)) atTop ∂μ := by
            simp_rw [(hgN_lim _).liminf_eq]
      _ ≤ liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (gN n s) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hgN_le n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (minimalAction L τ x y - τ * c₀) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ (hgN_le n).2).frequently
  have hL_nn : ∀ s, 0 ≤ L (γ s, deriv γ s) - c₀ := fun s ↦ by
    linarith [hm₀ (γ s) (deriv γ s), min_le_left m₀ (-B₀)]
  have hL_sub_i : Integrable (fun s ↦ L (γ s, deriv γ s) - c₀) μ :=
    ⟨(hL.contDiff.continuous.comp_aestronglyMeasurable
      (((hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans
        (uIcc_of_le hτ.le).symm.subset)).aestronglyMeasurable measurableSet_Ioc).prodMk
          hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable)).sub aestronglyMeasurable_const, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL_nn)]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top⟩
  have hL_i : IntegrableOn (fun s ↦ L (γ s, deriv γ s)) (Ioc 0 τ) volume :=
    (hL_sub_i.add hc₀_i).congr (Eventually.of_forall fun s ↦ sub_add_cancel _ _)
  have hγ_adm : IsAdmissibleActionCurve L τ x y γ :=
    ⟨hγ_ac, hγ0, hγτ, ⟨hL_i, by simp [Ioc_eq_empty_of_le hτ.le]⟩⟩
  have hmin_ge : 0 ≤ minimalAction L τ x y - τ * c₀ := sub_nonneg.mpr <| le_csInf hne (by
    rintro _ ⟨η, hη, rfl⟩; simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const hη.2.2.2
        fun s _ ↦ (min_le_left m₀ (-B₀)).trans (hm₀ (η s) (deriv η s)))
  have hact_le : (∫ s in (0 : ℝ)..τ, L (γ s, deriv γ s)) ≤ minimalAction L τ x y := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL_sub_i (Eventually.of_forall hL_nn),
      ENNReal.ofReal_le_ofReal_iff hmin_ge, hsub_eq _ hL_i,
      ← intervalIntegral.integral_of_le hτ.le] at hfatou; linarith
  exact ⟨γ, hγ_adm, le_antisymm hact_le
    (hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ hγ_adm)⟩

end TonelliExistence

end Dynamics
