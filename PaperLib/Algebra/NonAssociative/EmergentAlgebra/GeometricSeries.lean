module

public import PaperLib.Algebra.NonAssociative.EmergentAlgebra.ConicalGroup
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Non-Commutative Geometric Series and Upper-Unitriangular Groups

This file develops the non-commutative geometric series in linear emergent algebras and applies it
both unconditionally to real normed vector spaces and to real upper-unitriangular matrix groups
`TauCeti.upperUnitriangularGroup (Fin n) ℝ`.

## Main declarations

### Part 1: Abstract Non-Commutative Geometric Series
- `PaperLib.EmergentAlgebra.geomPartialSum`, `PaperLib.EmergentAlgebra.geomPartialSum_zero`,
  `PaperLib.EmergentAlgebra.geomPartialSum_succ`, `PaperLib.EmergentAlgebra.geomPartialSum_def`:
  inductive
  geometric partial sums `S₀ = x`, `S_{n+1} = limSum abs e x (dil ε e Sₙ)`.
- `PaperLib.EmergentAlgebra.geomPartialSum_eq_dil_pow`: closed form `Sₙ = dil (ε ^ n) S x` when
  `dil ε S e = x` in a linear Hausdorff emergent algebra.
- `PaperLib.EmergentAlgebra.tendsto_geomPartialSum`,
  `PaperLib.EmergentAlgebra.dil_eq_unique_of_tendsto_pow`:
  convergence `Sₙ → S` and uniqueness of solutions to `dil ε S e = x` whenever `ε ^ n → abs`.

### Part 2: Real Normed Vector Space Geometric Series
- `PaperLib.EmergentAlgebra.normedSpaceDilationOps`,
  `PaperLib.EmergentAlgebra.normedSpaceDilationOps_dil`,
  `PaperLib.EmergentAlgebra.normedSpaceDilationOps_invDil`: affine dilation operations on a real
  vector
  space over `{a : ℝ // 0 < a}`.
- `PaperLib.EmergentAlgebra.isPreEmergentAlgebra_normedSpace`,
  `PaperLib.EmergentAlgebra.isShuffle_normedSpace`,
  `PaperLib.EmergentAlgebra.isLinear_normedSpace`,
  `PaperLib.EmergentAlgebra.isEmergentAlgebra_normedSpace`,
  `PaperLib.EmergentAlgebra.limSum_normedSpace`: verification that every real normed vector space is
  a
  linear emergent algebra over `posRealAbs` with `limSum posRealAbs e u v = u + v - e`.
- `PaperLib.EmergentAlgebra.existsUnique_dil_eq_normedSpace`,
  `PaperLib.EmergentAlgebra.tendsto_geomPartialSum_normedSpace`: unconditional existence,
  uniqueness, and
  convergence of the affine geometric series.

### Part 3: Upper-Unitriangular Matrix Groups
- `PaperLib.EmergentAlgebra.diagPowerGL`, `PaperLib.EmergentAlgebra.diagPowerGL_apply`,
  `PaperLib.EmergentAlgebra.diagPowerGL_inv_apply`, `PaperLib.EmergentAlgebra.diagPowerGL_mul`,
  `PaperLib.EmergentAlgebra.diagPowerGL_one`, `PaperLib.EmergentAlgebra.diagPowerGL_inv`: diagonal
  scaling group
  `a ↦ diag(1, a, ..., a^{n-1})` in `GL (Fin n) ℝ`.
- `PaperLib.EmergentAlgebra.upperUnitriangularMulDistribMulAction`,
  `PaperLib.EmergentAlgebra.upperUnitriangular_coe_smul`,
  `PaperLib.EmergentAlgebra.upperUnitriangular_smul_apply`,
  `PaperLib.EmergentAlgebra.upperUnitriangularContinuousConstSMul`,
  `PaperLib.EmergentAlgebra.isConicalGroup_upperUnitriangular`,
  `PaperLib.EmergentAlgebra.isEmergentAlgebra_upperUnitriangular`: conical group and linear emergent
  algebra
  structure on `TauCeti.upperUnitriangularGroup (Fin n) ℝ`.
- `PaperLib.EmergentAlgebra.upperUnitriangular_dil_coe`,
  `PaperLib.EmergentAlgebra.upperUnitriangular_dil_eq_commutator`,
  `PaperLib.EmergentAlgebra.upperUnitriangular_geomPartialSum_coe`,
  `PaperLib.EmergentAlgebra.upperUnitriangular_geomPartialSum_eq_prod`,
  `PaperLib.EmergentAlgebra.existsUnique_upperUnitriangular_commutator`,
  `PaperLib.EmergentAlgebra.tendsto_upperUnitriangular_geomPartialSum`: commutator form, telescoping
  partial
  sum formula, unique solvability by superdiagonal recursion, and convergence in `GL (Fin n) ℝ`.
- `PaperLib.EmergentAlgebra.upperUnitriangular_two_sol_entry`,
  `PaperLib.EmergentAlgebra.upperUnitriangular_two_geomPartialSum_entry`: `n = 2` reduction
  recovering the
  classical scalar geometric series.
-/

public section

open Filter
open scoped Topology Uniformity commutatorElement

namespace PaperLib.EmergentAlgebra

open scoped IsAbsoluteFilter

/-! ### Part 1: Abstract Non-Commutative Geometric Series -/

section AbstractGeometricSeries

/-- The non-commutative geometric partial sums `Sₙ` of an emergent algebra over `(Γ, abs)`,
defined inductively by `S₀ = x` and `Sₙ₊₁ = limSum abs e x (dil ε e Sₙ)`. -/
noncomputable def geomPartialSum {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) {X : Type*}
    [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (ε : Γ) (e x : X) : ℕ → X :=
  Nat.rec x (fun _ s ↦ limSum abs e x (DilationOps.dil ε e s))

/-- Base step of `PaperLib.EmergentAlgebra.geomPartialSum`: `geomPartialSum abs ε e x 0 = x`. -/
@[simp]
theorem geomPartialSum_zero {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) {X : Type*}
    [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (ε : Γ) (e x : X) : geomPartialSum abs ε e x 0 = x := by
  rfl

/-- Inductive step of `PaperLib.EmergentAlgebra.geomPartialSum`:
`geomPartialSum abs ε e x (n + 1)` equals
`limSum abs e x (DilationOps.dil ε e (geomPartialSum abs ε e x n))`. -/
@[simp]
theorem geomPartialSum_succ {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) {X : Type*}
    [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (ε : Γ) (e x : X) (n : ℕ) :
    geomPartialSum abs ε e x (n + 1) =
      limSum abs e x (DilationOps.dil ε e (geomPartialSum abs ε e x n)) := by
  rfl

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.geomPartialSum`. -/
theorem geomPartialSum_def {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) {X : Type*}
    [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (ε : Γ) (e x : X) (n : ℕ) :
    geomPartialSum abs ε e x n =
      Nat.rec x (fun _ s ↦ limSum abs e x (DilationOps.dil ε e s)) n := by
  rfl

/-- In a Hausdorff linear emergent algebra, if `DilationOps.dil ε S e = x`, then the `n`-th
geometric partial sum equals `DilationOps.dil (ε ^ n) S x`. -/
theorem geomPartialSum_eq_dil_pow {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hlin : IsLinear Γ X) {ε : Γ} {e x S : X} (hS : DilationOps.dil ε S e = x) (n : ℕ) :
    geomPartialSum abs ε e x n = DilationOps.dil (ε ^ n) S x := by
  induction n with
  | zero =>
      rw [geomPartialSum_zero, pow_zero, dil_one]
  | succ n ih =>
      rw [geomPartialSum_succ, ih]
      nth_rw 1 [← hS]
      rw [← approxSum_eq_limSum_dil_of_isLinear hlin e ε S
        (DilationOps.dil ε e (DilationOps.dil (ε ^ n) S x))]
      rw [approxSum_dil_of_isLinear hlin ε e S (DilationOps.dil (ε ^ n) S x)]
      rw [dil_dil, pow_succ']

/-- In a Hausdorff linear emergent algebra, if `DilationOps.dil ε S e = x` and `ε ^ n → abs`
as `n → ∞`, then `geomPartialSum abs ε e x n → S` as `n → ∞`. -/
theorem tendsto_geomPartialSum {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hlin : IsLinear Γ X) {ε : Γ} {e x S : X} (hS : DilationOps.dil ε S e = x)
    (hpow : Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop abs) :
    Filter.Tendsto (geomPartialSum abs ε e x) Filter.atTop (𝓝 S) := by
  have hfun : geomPartialSum abs ε e x = fun n : ℕ ↦ DilationOps.dil (ε ^ n) S x := by
    funext n
    exact geomPartialSum_eq_dil_pow hlin hS n
  rw [hfun]
  exact (tendsto_dil_prod_nhds (abs := abs) S x).comp (hpow.prodMk tendsto_const_nhds)

/-- In a Hausdorff linear emergent algebra, if `ε ^ n → abs` as `n → ∞`, then any solution `S` to
`DilationOps.dil ε S e = x` is unique. -/
theorem dil_eq_unique_of_tendsto_pow {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hlin : IsLinear Γ X) {ε : Γ} {e x S₁ S₂ : X}
    (hpow : Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop abs)
    (h₁ : DilationOps.dil ε S₁ e = x) (h₂ : DilationOps.dil ε S₂ e = x) :
    S₁ = S₂ :=
  tendsto_nhds_unique (tendsto_geomPartialSum hlin h₁ hpow) (tendsto_geomPartialSum hlin h₂ hpow)

end AbstractGeometricSeries

/-! ### Part 2: Unconditional Real Normed Vector Space Geometric Series -/

section NormedSpaceGeometricSeries

/-- Affine dilation operations on a real vector space `E` over `{a : ℝ // 0 < a}` given by
`dil a x y = x + (a : ℝ) • (y - x)` and `invDil a x y = x + (a : ℝ)⁻¹ • (y - x)`. Defined
explicitly (not as a global `instance`) to avoid overlapping `DilationOps` synthesis. -/
@[expose, instance_reducible]
noncomputable def normedSpaceDilationOps (E : Type*) [AddCommGroup E] [Module ℝ E] :
    DilationOps {a : ℝ // 0 < a} E where
  dil a x y := x + (a : ℝ) • (y - x)
  invDil a x y := x + (a : ℝ)⁻¹ • (y - x)

/-- Evaluation of forward dilation in `PaperLib.EmergentAlgebra.normedSpaceDilationOps`. -/
@[simp]
theorem normedSpaceDilationOps_dil {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : {r : ℝ // 0 < r}) (x y : E) :
    @DilationOps.dil {r : ℝ // 0 < r} E (normedSpaceDilationOps E) a x y =
      x + (a : ℝ) • (y - x) := by
  rfl

/-- Evaluation of inverse dilation in `PaperLib.EmergentAlgebra.normedSpaceDilationOps`. -/
@[simp]
theorem normedSpaceDilationOps_invDil {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : {r : ℝ // 0 < r}) (x y : E) :
    @DilationOps.invDil {r : ℝ // 0 < r} E (normedSpaceDilationOps E) a x y =
      x + (a : ℝ)⁻¹ • (y - x) := by
  rfl

/-- Any real vector space `E` forms a pre-emergent algebra under `normedSpaceDilationOps E`. -/
theorem isPreEmergentAlgebra_normedSpace {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @IsPreEmergentAlgebra {a : ℝ // 0 < a} E _ (normedSpaceDilationOps E) :=
  @IsPreEmergentAlgebra.of_act {a : ℝ // 0 < a} E _ (normedSpaceDilationOps E)
    (fun a x ↦ by
      simp only [normedSpaceDilationOps_dil, sub_self, smul_zero, add_zero])
    (fun a b x y ↦ by
      simp only [normedSpaceDilationOps_dil, add_sub_cancel_left, smul_smul]
      rfl)
    (fun x y ↦ by
      simp only [normedSpaceDilationOps_dil]
      have hone : ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 := rfl
      rw [hone, one_smul, add_sub_cancel])
    (fun _ _ _ ↦ rfl)

/-- The affine dilation system `normedSpaceDilationOps E` satisfies mediality (`IsShuffle`). -/
theorem isShuffle_normedSpace {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @IsShuffle {a : ℝ // 0 < a} E (normedSpaceDilationOps E) := by
  intro a b x y u v
  simp only [normedSpaceDilationOps_dil, smul_add, smul_sub, smul_smul]
  rw [mul_comm (b : ℝ) (a : ℝ)]
  abel

/-- The affine dilation system `normedSpaceDilationOps E` satisfies left-distributivity
(`IsLinear`). -/
theorem isLinear_normedSpace {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @IsLinear {a : ℝ // 0 < a} E (normedSpaceDilationOps E) :=
  let _ : DilationOps {a : ℝ // 0 < a} E := normedSpaceDilationOps E
  let _ : IsPreEmergentAlgebra {a : ℝ // 0 < a} E := isPreEmergentAlgebra_normedSpace
  IsShuffle.isLinear isShuffle_normedSpace

private theorem tendstoLocallyUniformly_normedSpace_smul_err
    {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : α → E) (hh : Continuous h) :
    TendstoLocallyUniformly (fun (a : {r : ℝ // 0 < r}) (x : α) ↦ (a : ℝ) • h x)
      (fun _ ↦ (0 : E)) posRealAbs := by
  intro u hu x₀
  obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  have ht : {x : α | ‖h x‖ < ‖h x₀‖ + 1} ∈ 𝓝 x₀ :=
    hh.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one ‖h x₀‖))
  refine ⟨{x : α | ‖h x‖ < ‖h x₀‖ + 1}, ht, ?_⟩
  let M : ℝ := ‖h x₀‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine (eventually_lt_posRealAbs (div_pos hε hM)).mono fun a ha y hy ↦ hball ?_
  change dist (0 : E) ((a : ℝ) • h y) < ε
  rw [dist_zero_left, norm_smul, Real.norm_of_nonneg a.2.le]
  calc
    (a : ℝ) * ‖h y‖ < (ε / M) * M :=
      mul_lt_mul' ha.le hy (norm_nonneg (h y)) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ ε hM.ne'

private theorem normedSpace_approxDiff_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : {r : ℝ // 0 < r}) (x y z : E) :
    @approxDiff {r : ℝ // 0 < r} E (normedSpaceDilationOps E) a x y z =
      (x + z - y) + (a : ℝ) • (y - x) := by
  let _ : DilationOps {r : ℝ // 0 < r} E := normedSpaceDilationOps E
  rw [approxDiff_def, normedSpaceDilationOps_invDil, normedSpaceDilationOps_dil,
    normedSpaceDilationOps_dil]
  have hsub : (x + (a : ℝ) • (z - x)) - (x + (a : ℝ) • (y - x)) = (a : ℝ) • (z - y) := by
    simp only [smul_sub]
    abel
  rw [hsub, inv_smul_smul₀ a.2.ne']
  abel

private theorem normedSpace_approxSum_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : {r : ℝ // 0 < r}) (x y z : E) :
    @approxSum {r : ℝ // 0 < r} E (normedSpaceDilationOps E) a x y z =
      (y + z - x) + (a : ℝ) • (x - y) := by
  let _ : DilationOps {r : ℝ // 0 < r} E := normedSpaceDilationOps E
  rw [approxSum_def, normedSpaceDilationOps_invDil, normedSpaceDilationOps_dil,
    normedSpaceDilationOps_dil]
  have hsub :
      ((x + (a : ℝ) • (y - x)) + (a : ℝ) • (z - (x + (a : ℝ) • (y - x)))) - x =
        (a : ℝ) • ((y - x) + (z - x - (a : ℝ) • (y - x))) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hsub, inv_smul_smul₀ a.2.ne']
  simp only [smul_sub]
  abel

private theorem tendstoLocallyUniformly_approxSum_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TendstoLocallyUniformly
      (fun a (p : E × E × E) ↦
        @approxSum {r : ℝ // 0 < r} E (normedSpaceDilationOps E) a p.1 p.2.1 p.2.2)
      (fun p : E × E × E ↦ p.2.1 + p.2.2 - p.1) posRealAbs := by
  have h := tendstoLocallyUniformly_normedSpace_smul_err
    (fun p : E × E × E ↦ p.1 - p.2.1) (by fun_prop)
  rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
  intro p u hu
  obtain ⟨v, hv, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  have hev : ∀ᶠ q : {r : ℝ // 0 < r} × (E × E × E) in posRealAbs ×ˢ 𝓝 p,
      dist (0 : E) ((q.1 : ℝ) • (q.2.1 - q.2.2.1)) < v :=
    (h p).eventually (Metric.uniformity_basis_dist.mem_of_mem hv)
  rw [Filter.mem_map]
  refine hev.mono fun q hq ↦ hsub ?_
  change dist (q.2.2.1 + q.2.2.2 - q.2.1)
    (@approxSum {r : ℝ // 0 < r} E (normedSpaceDilationOps E) q.1 q.2.1 q.2.2.1 q.2.2.2) < v
  rw [normedSpace_approxSum_eq, dist_self_add_right]
  simpa only [dist_zero_left] using hq

/-- Every real normed vector space `E` forms an emergent algebra over `posRealAbs` under
`normedSpaceDilationOps E`. -/
theorem isEmergentAlgebra_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    @IsEmergentAlgebra {a : ℝ // 0 < a} _ posRealAbs E _ (normedSpaceDilationOps E) := by
  let _ : DilationOps {a : ℝ // 0 < a} E := normedSpaceDilationOps E
  refine
    { toIsPreEmergentAlgebra := isPreEmergentAlgebra_normedSpace
      continuous_dil := fun a ↦ by
        change Continuous (fun p : E × E ↦ p.1 + (a : ℝ) • (p.2 - p.1))
        fun_prop
      tendstoLocallyUniformly_dil := by
        have h := tendstoLocallyUniformly_normedSpace_smul_err
          (fun p : E × E ↦ p.2 - p.1) (by fun_prop)
        rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
        intro p u hu
        obtain ⟨v, hv, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
        have hev : ∀ᶠ q : {r : ℝ // 0 < r} × (E × E) in posRealAbs ×ˢ 𝓝 p,
            dist (0 : E) ((q.1 : ℝ) • (q.2.2 - q.2.1)) < v :=
          (h p).eventually (Metric.uniformity_basis_dist.mem_of_mem hv)
        rw [Filter.mem_map]
        refine hev.mono fun q hq ↦ hsub ?_
        change dist q.2.1 (q.2.1 + (q.1 : ℝ) • (q.2.2 - q.2.1)) < v
        rw [dist_self_add_right]
        simpa only [dist_zero_left] using hq
      exists_tendstoLocallyUniformly_approxDiff := by
        refine ⟨fun p : E × E × E ↦ p.1 + p.2.2 - p.2.1, ?_⟩
        have h := tendstoLocallyUniformly_normedSpace_smul_err
          (fun p : E × E × E ↦ p.2.1 - p.1) (by fun_prop)
        rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
        intro p u hu
        obtain ⟨v, hv, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
        have hev : ∀ᶠ q : {r : ℝ // 0 < r} × (E × E × E) in posRealAbs ×ˢ 𝓝 p,
            dist (0 : E) ((q.1 : ℝ) • (q.2.2.1 - q.2.1)) < v :=
          (h p).eventually (Metric.uniformity_basis_dist.mem_of_mem hv)
        rw [Filter.mem_map]
        refine hev.mono fun q hq ↦ hsub ?_
        change dist (q.2.1 + q.2.2.2 - q.2.2.1)
          (approxDiff q.1 q.2.1 q.2.2.1 q.2.2.2) < v
        rw [normedSpace_approxDiff_eq, dist_self_add_right]
        simpa only [dist_zero_left] using hq
      exists_tendstoLocallyUniformly_approxSum :=
        ⟨fun p : E × E × E ↦ p.2.1 + p.2.2 - p.1,
          tendstoLocallyUniformly_approxSum_normedSpace⟩ }

/-- Explicit formula for `limSum` in a real normed vector space:
`limSum posRealAbs e u v = u + v - e`. -/
theorem limSum_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e u v : E) :
    @limSum {a : ℝ // 0 < a} _ posRealAbs E _ (normedSpaceDilationOps E)
      isEmergentAlgebra_normedSpace e u v = u + v - e :=
  let _ : DilationOps {a : ℝ // 0 < a} E := normedSpaceDilationOps E
  let _ : IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs E := isEmergentAlgebra_normedSpace
  limSum_eq_of_tendstoLocallyUniformly (abs := posRealAbs)
    tendstoLocallyUniformly_approxSum_normedSpace e u v

private theorem dil_normedSpace_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ε : {a : ℝ // 0 < a}} (hε : (ε : ℝ) ≠ 1) (e x S : E) :
    @DilationOps.dil _ E (normedSpaceDilationOps E) ε S e = x ↔
      S = e + (1 - (ε : ℝ))⁻¹ • (x - e) := by
  have hne : 1 - (ε : ℝ) ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [normedSpaceDilationOps_dil]
  have hrewrite : S + (ε : ℝ) • (e - S) = x ↔ (1 - (ε : ℝ)) • (S - e) = x - e := by
    have heq : (1 - (ε : ℝ)) • (S - e) = (S + (ε : ℝ) • (e - S)) - e := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [heq, sub_left_inj]
  rw [hrewrite]
  constructor
  · intro h
    have h1 := congrArg ((1 - (ε : ℝ))⁻¹ • ·) h
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
    exact eq_add_of_sub_eq' h1
  · intro h
    rw [h, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- For any positive scalar `ε ≠ 1` and points `e, x` in a real vector space `E`, there is a
unique solution `S` to `dil ε S e = x`, namely `S = e + (1 - ε)⁻¹ • (x - e)`. -/
theorem existsUnique_dil_eq_normedSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ε : {a : ℝ // 0 < a}} (hε : (ε : ℝ) ≠ 1) (e x : E) :
    ∃! S : E, @DilationOps.dil _ E (normedSpaceDilationOps E) ε S e = x :=
  ⟨e + (1 - (ε : ℝ))⁻¹ • (x - e), (dil_normedSpace_eq_iff hε e x _).mpr rfl,
    fun S hS ↦ (dil_normedSpace_eq_iff hε e x S).mp hS⟩

/-- Unconditional convergence of the affine geometric partial sums in any real normed vector space
`E` for `0 < ε < 1`. -/
theorem tendsto_geomPartialSum_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : {a : ℝ // 0 < a}} (hε : (ε : ℝ) < 1) (e x : E) :
    Filter.Tendsto
        (@geomPartialSum {a : ℝ // 0 < a} _ posRealAbs E _ (normedSpaceDilationOps E)
          isEmergentAlgebra_normedSpace ε e x)
        Filter.atTop (𝓝 (e + (1 - (ε : ℝ))⁻¹ • (x - e))) := by
  let _ : DilationOps {a : ℝ // 0 < a} E := normedSpaceDilationOps E
  let _ : IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs E := isEmergentAlgebra_normedSpace
  have hsol : DilationOps.dil ε (e + (1 - (ε : ℝ))⁻¹ • (x - e)) e = x :=
    (dil_normedSpace_eq_iff hε.ne e x _).mpr rfl
  exact tendsto_geomPartialSum isLinear_normedSpace hsol (tendsto_pow_posRealAbs_of_lt_one hε)

end NormedSpaceGeometricSeries

/-! ### Part 3: Upper-Unitriangular Matrix Groups -/

section UpperUnitriangularGeometricSeries

/-- The diagonal scaling matrix `diag(1, a, ..., a^{n-1})` in `GL (Fin n) ℝ` for `a > 0`. -/
noncomputable def diagPowerGL (n : ℕ) (a : {r : ℝ // 0 < r}) : GL (Fin n) ℝ where
  val := Matrix.diagonal fun i : Fin n ↦ (a : ℝ) ^ (i : ℕ)
  inv := Matrix.diagonal fun i : Fin n ↦ (a : ℝ)⁻¹ ^ (i : ℕ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp_rw [← mul_pow, mul_inv_cancel₀ a.2.ne', one_pow, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp_rw [← mul_pow, inv_mul_cancel₀ a.2.ne', one_pow, Matrix.diagonal_one]

/-- Entrywise evaluation of `PaperLib.EmergentAlgebra.diagPowerGL`. -/
@[simp]
theorem diagPowerGL_apply (n : ℕ) (a : {r : ℝ // 0 < r}) (i j : Fin n) :
    diagPowerGL n a i j = if i = j then (a : ℝ) ^ (i : ℕ) else 0 := by
  rfl

/-- Entrywise evaluation of `(diagPowerGL n a)⁻¹`. -/
@[simp]
theorem diagPowerGL_inv_apply (n : ℕ) (a : {r : ℝ // 0 < r}) (i j : Fin n) :
    (diagPowerGL n a)⁻¹ i j = if i = j then (a : ℝ)⁻¹ ^ (i : ℕ) else 0 := by
  rfl

/-- `diagPowerGL n` preserves multiplication of positive real scalars. -/
@[simp]
theorem diagPowerGL_mul (n : ℕ) (a b : {r : ℝ // 0 < r}) :
    diagPowerGL n (a * b) = diagPowerGL n a * diagPowerGL n b := by
  ext i j
  change Matrix.diagonal (fun k : Fin n ↦ ((a * b : {r : ℝ // 0 < r}) : ℝ) ^ (k : ℕ)) i j =
    (Matrix.diagonal (fun k : Fin n ↦ (a : ℝ) ^ (k : ℕ)) *
      Matrix.diagonal (fun k : Fin n ↦ (b : ℝ) ^ (k : ℕ))) i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h
  · have hmul : ((a * b : {r : ℝ // 0 < r}) : ℝ) = (a : ℝ) * (b : ℝ) := rfl
    rw [hmul, mul_pow]
  · rfl

/-- `diagPowerGL n 1 = 1`. -/
@[simp]
theorem diagPowerGL_one (n : ℕ) : diagPowerGL n 1 = 1 := by
  ext i j
  change Matrix.diagonal (fun k : Fin n ↦ ((1 : {r : ℝ // 0 < r}) : ℝ) ^ (k : ℕ)) i j =
    (1 : Matrix (Fin n) (Fin n) ℝ) i j
  have hone : ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 := rfl
  simp only [hone, one_pow, Matrix.diagonal_one]

/-- `diagPowerGL n` sends `a⁻¹` to `(diagPowerGL n a)⁻¹`. -/
@[simp]
theorem diagPowerGL_inv (n : ℕ) (a : {r : ℝ // 0 < r}) :
    diagPowerGL n a⁻¹ = (diagPowerGL n a)⁻¹ := by
  ext i j
  change Matrix.diagonal (fun k : Fin n ↦ ((a⁻¹ : {r : ℝ // 0 < r}) : ℝ) ^ (k : ℕ)) i j =
    Matrix.diagonal (fun k : Fin n ↦ (a : ℝ)⁻¹ ^ (k : ℕ)) i j
  rfl

/-- `diagPowerGL n` preserves natural powers. -/
@[simp]
theorem diagPowerGL_pow (n : ℕ) (a : {r : ℝ // 0 < r}) (m : ℕ) :
    diagPowerGL n (a ^ m) = (diagPowerGL n a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, diagPowerGL_mul, ih, pow_succ]

private theorem diagPowerGL_conj_apply (n : ℕ) (a : {r : ℝ // 0 < r}) (g : GL (Fin n) ℝ)
    (i j : Fin n) :
    (((diagPowerGL n a)⁻¹ * g * diagPowerGL n a : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      (a : ℝ)⁻¹ ^ (i : ℕ) * ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j *
        (a : ℝ) ^ (j : ℕ) := by
  have h1 : (((diagPowerGL n a)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun k : Fin n ↦ (a : ℝ)⁻¹ ^ (k : ℕ)) := rfl
  have h2 : ((diagPowerGL n a : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun k : Fin n ↦ (a : ℝ) ^ (k : ℕ)) := rfl
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, h1, h2]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem diagPowerGL_conj_mem_upperUnitriangularGroup (n : ℕ) (a : {r : ℝ // 0 < r})
    (g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    (diagPowerGL n a)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n a ∈
      TauCeti.upperUnitriangularGroup (Fin n) ℝ := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hg := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [diagPowerGL_conj_apply, hg.isUpperTriangular hij, mul_zero, zero_mul]
  · rw [diagPowerGL_conj_apply, hg.apply_diag i, mul_one, ← mul_pow, inv_mul_cancel₀ a.2.ne',
      one_pow]

/-- Group-automorphism action of `{r : ℝ // 0 < r}` on `TauCeti.upperUnitriangularGroup (Fin n) ℝ`
given by conjugation by `diagPowerGL n a`: `a • g = (diagPowerGL n a)⁻¹ * g * diagPowerGL n a`.
Defined explicitly (not as a global `instance`) to avoid polluting global `SMul`. -/
@[expose, instance_reducible]
noncomputable def upperUnitriangularMulDistribMulAction (n : ℕ) :
    MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) where
  smul a g :=
    ⟨(diagPowerGL n a)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n a,
      by exact diagPowerGL_conj_mem_upperUnitriangularGroup n a g⟩
  one_smul g := by
    apply Subtype.ext
    change (diagPowerGL n 1)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n 1 = (g : GL (Fin n) ℝ)
    rw [diagPowerGL_one, inv_one, one_mul, mul_one]
  mul_smul a b g := by
    apply Subtype.ext
    change (diagPowerGL n (a * b))⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n (a * b) =
      (diagPowerGL n a)⁻¹ *
        ((diagPowerGL n b)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n b) * diagPowerGL n a
    rw [mul_comm a b, diagPowerGL_mul, mul_inv_rev]
    simp only [mul_assoc]
  smul_one a := by
    apply Subtype.ext
    change (diagPowerGL n a)⁻¹ * (1 : GL (Fin n) ℝ) * diagPowerGL n a = 1
    rw [mul_one, inv_mul_cancel]
  smul_mul a g h := by
    apply Subtype.ext
    change (diagPowerGL n a)⁻¹ * ((g : GL (Fin n) ℝ) * (h : GL (Fin n) ℝ)) * diagPowerGL n a =
      ((diagPowerGL n a)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n a) *
        ((diagPowerGL n a)⁻¹ * (h : GL (Fin n) ℝ) * diagPowerGL n a)
    simp only [mul_assoc, mul_inv_cancel_left]

/-- Coercion of `a • g` in `TauCeti.upperUnitriangularGroup (Fin n) ℝ` to `GL (Fin n) ℝ`. -/
theorem upperUnitriangular_coe_smul (n : ℕ) (a : {r : ℝ // 0 < r})
    (g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    ((@HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        a g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) =
      (diagPowerGL n a)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n a := by
  rfl

private theorem upperUnitriangular_smul_apply_eq (n : ℕ) (a : {r : ℝ // 0 < r})
    (g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (i j : Fin n) :
    (((@HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        a g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i j =
      (a : ℝ)⁻¹ ^ (i : ℕ) * ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j *
        (a : ℝ) ^ (j : ℕ) := by
  rw [upperUnitriangular_coe_smul]
  exact diagPowerGL_conj_apply n a (g : GL (Fin n) ℝ) i j

/-- Entrywise formula for `a • g` on and above the diagonal (`i ≤ j`): the `(i, j)` entry is
scaled by `(a : ℝ) ^ ((j : ℕ) - (i : ℕ))`. -/
theorem upperUnitriangular_smul_apply {n : ℕ} (a : {r : ℝ // 0 < r})
    (g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) {i j : Fin n} (hij : i ≤ j) :
    (((@HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        a g : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i j =
      (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) * ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [upperUnitriangular_smul_apply_eq]
  have hle : (i : ℕ) ≤ (j : ℕ) := hij
  have hpow : (a : ℝ)⁻¹ ^ (i : ℕ) * (a : ℝ) ^ (j : ℕ) = (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) := by
    rw [inv_pow, mul_comm, ← pow_sub₀ (a : ℝ) a.2.ne' hle]
  calc
    (a : ℝ)⁻¹ ^ (i : ℕ) * ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j *
        (a : ℝ) ^ (j : ℕ)
      = ((a : ℝ)⁻¹ ^ (i : ℕ) * (a : ℝ) ^ (j : ℕ)) *
          ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j := by ring
    _ = (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) * ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j := by
      rw [hpow]

/-- Continuity of `g ↦ a • g` on `TauCeti.upperUnitriangularGroup (Fin n) ℝ` for each fixed scalar
`a : {r : ℝ // 0 < r}`. -/
theorem upperUnitriangularContinuousConstSMul (n : ℕ) :
    @ContinuousConstSMul {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) _
      (upperUnitriangularMulDistribMulAction n).toSMul :=
  let _ : SMul {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    (upperUnitriangularMulDistribMulAction n).toSMul
  { continuous_const_smul := fun a ↦ by
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun g : TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
        (diagPowerGL n a)⁻¹ * (g : GL (Fin n) ℝ) * diagPowerGL n a)
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const }

private theorem tendsto_upperUnitriangular_smul_matrix_one (n : ℕ)
    (y₀ : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    Filter.Tendsto
        (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
          (((@HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
              q.1 q.2 : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ))
        (posRealAbs ×ˢ 𝓝 y₀) (𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · have heq :
        (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
          (((q.1 • q.2 : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) i j) =
          fun q ↦ (q.1 : ℝ) ^ ((j : ℕ) - (i : ℕ)) *
            ((q.2 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j := by
      funext q
      exact upperUnitriangular_smul_apply q.1 q.2 hij.le
    rw [heq, Matrix.one_apply_ne hij.ne]
    have hd : (j : ℕ) - (i : ℕ) ≠ 0 := by
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    have hpow :
        Filter.Tendsto
          (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
            (q.1 : ℝ) ^ ((j : ℕ) - (i : ℕ)))
          (posRealAbs ×ˢ 𝓝 y₀) (𝓝 (0 : ℝ)) := by
      have h0 :
          Filter.Tendsto
            (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
              (q.1 : ℝ) ^ ((j : ℕ) - (i : ℕ)))
            (posRealAbs ×ˢ 𝓝 y₀) (𝓝 ((0 : ℝ) ^ ((j : ℕ) - (i : ℕ)))) :=
        (tendsto_coe_posRealAbs_nhds.comp Filter.tendsto_fst).pow ((j : ℕ) - (i : ℕ))
      rw [zero_pow hd] at h0
      exact h0
    have hentry :
        Filter.Tendsto
          (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
            ((q.2 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j)
          (posRealAbs ×ˢ 𝓝 y₀)
          (𝓝 (((y₀ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      have hcont_mat :
          Continuous (fun g : TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
            ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :=
        Units.continuous_val.comp continuous_subtype_val
      exact (hcont_mat.matrix_elem i j).continuousAt.tendsto.comp Filter.tendsto_snd
    have hmul := hpow.mul hentry
    rw [zero_mul] at hmul
    exact hmul
  · have heq :
        (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
          (((q.1 • q.2 : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) i i) =
          fun _ ↦ (1 : ℝ) := by
      funext q
      exact TauCeti.UpperUnitriangularGroup.apply_diag (q.1 • q.2) i
    rw [heq, Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · have heq :
        (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
          (((q.1 • q.2 : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) i j) =
          fun _ ↦ (0 : ℝ) := by
      funext q
      exact (TauCeti.UpperUnitriangularGroup.isUpperTriangular (q.1 • q.2)) hji
    rw [heq, Matrix.one_apply_ne hji.ne']
    exact tendsto_const_nhds

/-- `TauCeti.upperUnitriangularGroup (Fin n) ℝ` is a conical group over
`({r : ℝ // 0 < r}, posRealAbs)` under conjugation by `diagPowerGL n a`. -/
theorem isConicalGroup_upperUnitriangular (n : ℕ) :
    @IsConicalGroup {r : ℝ // 0 < r} _ posRealAbs
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ) _ _ _
      (upperUnitriangularMulDistribMulAction n)
      (upperUnitriangularContinuousConstSMul n) := by
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  let _ : ContinuousConstSMul {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularContinuousConstSMul n
  refine { tendsto_smul_nhds_one := fun x₀ ↦ ?_ }
  refine (Topology.IsInducing.subtypeVal (t :=
    (TauCeti.upperUnitriangularGroup (Fin n) ℝ : Set (GL (Fin n) ℝ)))).tendsto_nhds_iff.mpr ?_
  refine (Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) ℝ)).tendsto_nhds_iff.mpr ?_
  have h1 := tendsto_upperUnitriangular_smul_matrix_one n x₀
  have hinv_tendsto :
      Filter.Tendsto
        (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦ (q.1, q.2⁻¹))
        (posRealAbs ×ˢ 𝓝 x₀) (posRealAbs ×ˢ 𝓝 x₀⁻¹) :=
    Filter.tendsto_fst.prodMk (continuous_inv.continuousAt.tendsto.comp Filter.tendsto_snd)
  have h2_op := MulOpposite.continuous_op.continuousAt.tendsto.comp
    ((tendsto_upperUnitriangular_smul_matrix_one n x₀⁻¹).comp hinv_tendsto)
  have hinv_eq :
      (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
        MulOpposite.op
          ((((@HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
              q.1 q.2⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ))) =
        fun q ↦ MulOpposite.op
          ((((q.1 • q.2 : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
              GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := by
    funext q
    change MulOpposite.op (((q.1 • q.2⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
        GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = _
    congr 2
    rw [smul_inv', Subgroup.coe_inv]
  have h2 :
      Filter.Tendsto
        (fun q : {r : ℝ // 0 < r} × TauCeti.upperUnitriangularGroup (Fin n) ℝ ↦
          MulOpposite.op
            ((((q.1 • q.2 : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
                GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ))
        (posRealAbs ×ˢ 𝓝 x₀) (𝓝 (MulOpposite.op (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    rw [← hinv_eq]
    exact h2_op
  simp only [Units.embedProduct_apply, OneMemClass.coe_one, inv_one,
    Matrix.GeneralLinearGroup.coe_one]
  exact h1.prodMk_nhds h2

/-- `TauCeti.upperUnitriangularGroup (Fin n) ℝ`, equipped with its canonical left uniformity and
`conicalDilationOps`, forms a linear emergent algebra over `({r : ℝ // 0 < r}, posRealAbs)`. -/
theorem isEmergentAlgebra_upperUnitriangular (n : ℕ) :
    @IsEmergentAlgebra {r : ℝ // 0 < r} _ posRealAbs
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ)
      (IsTopologicalGroup.leftUniformSpace _)
      (@conicalDilationOps {r : ℝ // 0 < r}
        (TauCeti.upperUnitriangularGroup (Fin n) ℝ) _ _
        (upperUnitriangularMulDistribMulAction n).toSMul) :=
  @isEmergentAlgebra_conical_leftUniform {r : ℝ // 0 < r} _ posRealAbs
    (TauCeti.upperUnitriangularGroup (Fin n) ℝ) _ _ _
    (upperUnitriangularMulDistribMulAction n)
    (upperUnitriangularContinuousConstSMul n)
    (isConicalGroup_upperUnitriangular n)

/-- Explicit `GL (Fin n) ℝ` formula for the conical dilation on
`TauCeti.upperUnitriangularGroup (Fin n) ℝ`:
`dil a x y = x * (diagPowerGL n a)⁻¹ * x⁻¹ * y * diagPowerGL n a`. -/
theorem upperUnitriangular_dil_coe {n : ℕ} (a : {r : ℝ // 0 < r})
    (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    ((@DilationOps.dil {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        a x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) =
      (x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹ * (x : GL (Fin n) ℝ)⁻¹ * (y : GL (Fin n) ℝ) *
        diagPowerGL n a := by
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  rw [conicalDilationOps_dil, Subgroup.coe_mul, upperUnitriangular_coe_smul, Subgroup.coe_mul,
    Subgroup.coe_inv]
  simp only [mul_assoc]

/-- Commutator form of the conical dilation on `TauCeti.upperUnitriangularGroup (Fin n) ℝ`:
`dil a x y = ⁅x, (diagPowerGL n a)⁻¹⁆ * (diagPowerGL n a)⁻¹ * y * diagPowerGL n a`. -/
theorem upperUnitriangular_dil_eq_commutator {n : ℕ} (a : {r : ℝ // 0 < r})
    (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    ((@DilationOps.dil {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        a x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) =
      ⁅(x : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ * (diagPowerGL n a)⁻¹ * (y : GL (Fin n) ℝ) *
        diagPowerGL n a := by
  rw [upperUnitriangular_dil_coe, commutatorElement_def, inv_inv]
  simp only [mul_assoc, mul_inv_cancel_left]

private theorem upperUnitriangular_dil_one_eq_iff {n : ℕ} (a : {r : ℝ // 0 < r})
    (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    @DilationOps.dil {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        a y 1 = x ↔
      ⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ) := by
  rw [Subtype.ext_iff, upperUnitriangular_dil_eq_commutator]
  simp only [OneMemClass.coe_one, mul_one, mul_assoc, inv_mul_cancel, mul_one]

private theorem upperUnitriangular_commutator_eq_iff {n : ℕ} (a : {r : ℝ // 0 < r})
    (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    ⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ) ↔
      y = x * @HSMul.hSMul _ _ _
        (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul) a y := by
  rw [Subtype.ext_iff, Subgroup.coe_mul, upperUnitriangular_coe_smul, commutatorElement_def,
    inv_inv]
  constructor
  · intro h
    calc
      (y : GL (Fin n) ℝ)
        = (y : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹ * (y : GL (Fin n) ℝ)⁻¹ * diagPowerGL n a *
            ((diagPowerGL n a)⁻¹ * (y : GL (Fin n) ℝ) * diagPowerGL n a) := by
          simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      _ = (x : GL (Fin n) ℝ) * ((diagPowerGL n a)⁻¹ * (y : GL (Fin n) ℝ) * diagPowerGL n a) := by
          rw [h]
  · intro h
    have hmul := congrArg (· * ((diagPowerGL n a)⁻¹ * (y : GL (Fin n) ℝ)⁻¹ * diagPowerGL n a)) h
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      hmul

private theorem upperUnitriangular_limSum_one {n : ℕ}
    (x z : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    @limSum {r : ℝ // 0 < r} _ posRealAbs (TauCeti.upperUnitriangularGroup (Fin n) ℝ)
        (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        (isEmergentAlgebra_upperUnitriangular n) 1 x z = x * z := by
  let _ : UniformSpace (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    IsTopologicalGroup.leftUniformSpace _
  let _ : IsLeftUniformGroup (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    isLeftUniformGroup_leftUniformSpace _
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  let _ : ContinuousConstSMul {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularContinuousConstSMul n
  let _ : IsConicalGroup {r : ℝ // 0 < r} posRealAbs
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    isConicalGroup_upperUnitriangular n
  rw [limSum_conical (abs := posRealAbs) 1 x z, inv_one, mul_one]

private theorem upperUnitriangular_geomPartialSum_zero {n : ℕ} (a : {r : ℝ // 0 < r})
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    @geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        (isEmergentAlgebra_upperUnitriangular n) a 1 x 0 = x := by
  rfl

private theorem upperUnitriangular_geomPartialSum_succ {n : ℕ} (a : {r : ℝ // 0 < r})
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (m : ℕ) :
    @geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        (isEmergentAlgebra_upperUnitriangular n) a 1 x (m + 1) =
      x * @HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul) a
        (@geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
          (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
          (isEmergentAlgebra_upperUnitriangular n) a 1 x m) := by
  let _ : UniformSpace (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    IsTopologicalGroup.leftUniformSpace _
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  let _ : DilationOps {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    conicalDilationOps _ _
  let _ : IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    isEmergentAlgebra_upperUnitriangular n
  rw [geomPartialSum_succ, upperUnitriangular_limSum_one, conicalDilationOps_dil, inv_one,
    one_mul, one_mul]

private theorem upperUnitriangular_tendsto_geomPartialSum_aux {n : ℕ} {a : {r : ℝ // 0 < r}}
    (ha : (a : ℝ) < 1) {x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ}
    (hy : ⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ)) :
    Filter.Tendsto
      (@geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        (isEmergentAlgebra_upperUnitriangular n) a 1 x)
      Filter.atTop (𝓝 y) := by
  let _ : UniformSpace (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    IsTopologicalGroup.leftUniformSpace _
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  let _ : ContinuousConstSMul {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularContinuousConstSMul n
  let _ : IsConicalGroup {r : ℝ // 0 < r} posRealAbs
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    isConicalGroup_upperUnitriangular n
  let _ : DilationOps {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    conicalDilationOps _ _
  let _ : IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    isEmergentAlgebra_upperUnitriangular n
  have hdil : DilationOps.dil a y 1 = x := (upperUnitriangular_dil_one_eq_iff a x y).mpr hy
  exact tendsto_geomPartialSum isLinear_conical hdil (tendsto_pow_posRealAbs_of_lt_one ha)

/-- Telescoping matrix product formula for the `m`-th geometric partial sum in
`TauCeti.upperUnitriangularGroup (Fin n) ℝ`. -/
theorem upperUnitriangular_geomPartialSum_coe {n : ℕ} (a : {r : ℝ // 0 < r})
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (m : ℕ) :
    ((@geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        (isEmergentAlgebra_upperUnitriangular n) a 1 x m :
          TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) =
      ((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ m * (x : GL (Fin n) ℝ) *
        (diagPowerGL n a) ^ m := by
  induction m with
  | zero =>
      rw [upperUnitriangular_geomPartialSum_zero, pow_zero, pow_zero, one_mul, mul_one]
  | succ m ih =>
      rw [upperUnitriangular_geomPartialSum_succ, Subgroup.coe_mul, upperUnitriangular_coe_smul,
        ih]
      calc
        (x : GL (Fin n) ℝ) * ((diagPowerGL n a)⁻¹ *
            (((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ m * (x : GL (Fin n) ℝ) *
              (diagPowerGL n a) ^ m) * diagPowerGL n a)
          = ((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) *
              ((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ m * (x : GL (Fin n) ℝ) *
              ((diagPowerGL n a) ^ m * diagPowerGL n a) := by
            simp only [mul_assoc]
        _ = ((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ (m + 1) * (x : GL (Fin n) ℝ) *
              (diagPowerGL n a) ^ (m + 1) := by
            rw [← pow_succ', ← pow_succ]

/-- Iterated product formula for the `m`-th geometric partial sum in
`TauCeti.upperUnitriangularGroup (Fin n) ℝ`:
`Sₘ = ∏ k ∈ [0, ..., m], (a ^ k) • x` (as an ordered list product). -/
theorem upperUnitriangular_geomPartialSum_eq_prod {n : ℕ} (a : {r : ℝ // 0 < r})
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (m : ℕ) :
    @geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
        (isEmergentAlgebra_upperUnitriangular n) a 1 x m =
      ((List.range (m + 1)).map fun k ↦
        @HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
          (a ^ k) x).prod := by
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  induction m with
  | zero =>
      rw [upperUnitriangular_geomPartialSum_zero]
      simp
  | succ m ih =>
      rw [upperUnitriangular_geomPartialSum_succ, ih]
      let actHom :
          TauCeti.upperUnitriangularGroup (Fin n) ℝ →*
            TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
        { toFun := (a • ·)
          map_one' := smul_one a
          map_mul' := smul_mul' a }
      have hact :
          a • ((List.range (m + 1)).map fun k ↦ (a ^ k) • x).prod =
            ((List.range (m + 1)).map fun k ↦ (a ^ (k + 1)) • x).prod := by
        change actHom ((List.range (m + 1)).map fun k ↦ (a ^ k) • x).prod = _
        rw [map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun k _ ↦ ?_
        change a • ((a ^ k) • x) = (a ^ (k + 1)) • x
        rw [smul_smul, pow_succ']
      nth_rw 2 [List.range_succ_eq_map]
      rw [hact, List.map_cons, List.prod_cons, List.map_map, pow_zero, one_smul]
      rfl

private noncomputable def solveUpperEntry {n : ℕ} (a : {r : ℝ // 0 < r})
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if _ : i < j then
    (1 - (a : ℝ) ^ ((j : ℕ) - (i : ℕ)))⁻¹ *
      (X i j + ∑ k : Fin n, if _ : i < k then if _ : k < j then
        X i k * ((a : ℝ) ^ ((j : ℕ) - (k : ℕ)) * solveUpperEntry a X k j)
      else 0 else 0)
  else if i = j then 1 else 0
termination_by (j : ℕ) - (i : ℕ)
decreasing_by
  have _h1 : (i : ℕ) < (k : ℕ) := ‹i < k›
  have _h2 : (k : ℕ) < (j : ℕ) := ‹k < j›
  omega

private theorem solveUpperEntry_of_lt {n : ℕ} (a : {r : ℝ // 0 < r})
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i < j) :
    solveUpperEntry a X i j =
      (1 - (a : ℝ) ^ ((j : ℕ) - (i : ℕ)))⁻¹ *
        (X i j + ∑ k : Fin n, if _ : i < k then if _ : k < j then
          X i k * ((a : ℝ) ^ ((j : ℕ) - (k : ℕ)) * solveUpperEntry a X k j)
        else 0 else 0) := by
  rw [solveUpperEntry, dite_eq_left hij]

private theorem solveUpperEntry_isUpperUnitriangular {n : ℕ} (a : {r : ℝ // 0 < r})
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (solveUpperEntry a X)).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · change solveUpperEntry a X i j = 0
    rw [solveUpperEntry]
    split_ifs with h1 h2
    · exact absurd (lt_trans h1 hij) (lt_irrefl i)
    · exact absurd h2 hij.ne'
    · rfl
  · change solveUpperEntry a X i i = 1
    rw [solveUpperEntry]
    split_ifs with h1 h2
    · exact absurd h1 (lt_irrefl i)
    · rfl
    · exact absurd rfl h2

/-- For every `a : {r : ℝ // 0 < r}` with `(a : ℝ) < 1` and every
`x : TauCeti.upperUnitriangularGroup (Fin n) ℝ`, there exists a unique
`y : TauCeti.upperUnitriangularGroup (Fin n) ℝ` solving
`⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ)` (equivalently `dil a y 1 = x`). -/
theorem existsUnique_upperUnitriangular_commutator {n : ℕ} {a : {r : ℝ // 0 < r}}
    (ha : (a : ℝ) < 1) (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    ∃! y : TauCeti.upperUnitriangularGroup (Fin n) ℝ,
      ⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ) := by
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
    upperUnitriangularMulDistribMulAction n
  let X : Matrix (Fin n) (Fin n) ℝ := (x : GL (Fin n) ℝ)
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of (solveUpperEntry a X)
  have hY : Y.IsUpperUnitriangular := solveUpperEntry_isUpperUnitriangular a X
  let y : TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
    ⟨hY.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hY⟩
  have hy_mat : ((y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Y := hY.coe_toGL
  have hy_eq : y = x * a • y := by
    ext i j hij
    rw [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    have hsplit :
        (∑ k : Fin n,
          ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k *
            (((a • y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) k j) =
          (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) * Y i j + X i j +
            ∑ k : Fin n, if _ : i < k then if _ : k < j then
              X i k * ((a : ℝ) ^ ((j : ℕ) - (k : ℕ)) * solveUpperEntry a X k j)
            else 0 else 0 := by
      have hi_term :
          ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i i *
            (((a • y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) i j =
            (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) * Y i j := by
        rw [TauCeti.UpperUnitriangularGroup.apply_diag x i, one_mul,
          upperUnitriangular_smul_apply a y hij.le, hy_mat]
      have hj_term :
          ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j *
            (((a • y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) j j = X i j := by
        rw [TauCeti.UpperUnitriangularGroup.apply_diag (a • y) j, mul_one]
      have hterm : ∀ k ∈ (Finset.univ.erase i).erase j,
          ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k *
            (((a • y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) k j =
            if _ : i < k then if _ : k < j then
              X i k * ((a : ℝ) ^ ((j : ℕ) - (k : ℕ)) * solveUpperEntry a X k j)
            else 0 else 0 := by
        intro k hk
        have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki_ne : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        split_ifs with hik hkj
        · rw [upperUnitriangular_smul_apply a y hkj.le, hy_mat]
          rfl
        · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hkj) hkj_ne.symm
          rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular (a • y)) hjk, mul_zero]
        · have hki : k < i := lt_of_le_of_ne (not_lt.mp hik) hki_ne
          rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular x) hki, zero_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_term]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem, hj_term, ← add_assoc]
      congr 1
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj_mem]
      simp
    rw [hsplit, hy_mat]
    change solveUpperEntry a X i j =
      (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) * solveUpperEntry a X i j + X i j +
        ∑ k : Fin n, if _ : i < k then if _ : k < j then
          X i k * ((a : ℝ) ^ ((j : ℕ) - (k : ℕ)) * solveUpperEntry a X k j)
        else 0 else 0
    have hpow_ne : 1 - (a : ℝ) ^ ((j : ℕ) - (i : ℕ)) ≠ 0 := by
      have hd : (j : ℕ) - (i : ℕ) ≠ 0 := by
        have : (i : ℕ) < (j : ℕ) := hij
        omega
      exact sub_ne_zero.mpr (pow_lt_one₀ a.2.le ha hd).ne'
    have hunfold := solveUpperEntry_of_lt a X hij
    have hmul := congrArg ((1 - (a : ℝ) ^ ((j : ℕ) - (i : ℕ))) * ·) hunfold
    rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul, sub_mul, one_mul] at hmul
    linarith
  have hy_comm : ⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ) :=
    (upperUnitriangular_commutator_eq_iff a x y).mpr hy_eq
  refine ⟨y, hy_comm, fun y' hy' ↦ ?_⟩
  exact tendsto_nhds_unique (upperUnitriangular_tendsto_geomPartialSum_aux ha hy')
    (upperUnitriangular_tendsto_geomPartialSum_aux ha hy_comm)

/-- For `0 < a < 1`, any solution `y` to `⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = x` is the
limit of both `geomPartialSum` in `TauCeti.upperUnitriangularGroup (Fin n) ℝ` and the telescoping
product
`((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ m * (x : GL (Fin n) ℝ) * (diagPowerGL n a) ^ m`
in `GL (Fin n) ℝ`. -/
theorem tendsto_upperUnitriangular_geomPartialSum {n : ℕ} {a : {r : ℝ // 0 < r}}
    (ha : (a : ℝ) < 1) (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (hy : ⁅(y : GL (Fin n) ℝ), (diagPowerGL n a)⁻¹⁆ = (x : GL (Fin n) ℝ)) :
    Filter.Tendsto
        (@geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
          (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
          (isEmergentAlgebra_upperUnitriangular n) a 1 x)
        Filter.atTop (𝓝 y) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ ((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ m * (x : GL (Fin n) ℝ) *
          (diagPowerGL n a) ^ m)
        Filter.atTop (𝓝 (y : GL (Fin n) ℝ)) := by
  have hlim := upperUnitriangular_tendsto_geomPartialSum_aux ha hy
  refine ⟨hlim, ?_⟩
  have hcoe :
      (fun m : ℕ ↦ ((x : GL (Fin n) ℝ) * (diagPowerGL n a)⁻¹) ^ m * (x : GL (Fin n) ℝ) *
        (diagPowerGL n a) ^ m) =
        fun m : ℕ ↦
          ((@geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
            (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction n).toSMul)
            (isEmergentAlgebra_upperUnitriangular n) a 1 x m :
              TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) := by
    funext m
    exact (upperUnitriangular_geomPartialSum_coe a x m).symm
  rw [hcoe]
  exact (continuous_subtype_val.tendsto y).comp hlim

private theorem upperUnitriangular_two_mul_smul_entry (a : {r : ℝ // 0 < r})
    (x g : TauCeti.upperUnitriangularGroup (Fin 2) ℝ) :
    ((x * @HSMul.hSMul _ _ _ (@instHSMul _ _ (upperUnitriangularMulDistribMulAction 2).toSMul)
        a g : TauCeti.upperUnitriangularGroup (Fin 2) ℝ) : GL (Fin 2) ℝ) 0 1 =
      (a : ℝ) * (g : GL (Fin 2) ℝ) 0 1 + (x : GL (Fin 2) ℝ) 0 1 := by
  let _ : MulDistribMulAction {r : ℝ // 0 < r} (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) :=
    upperUnitriangularMulDistribMulAction 2
  change (((x * a • g : TauCeti.upperUnitriangularGroup (Fin 2) ℝ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
  rw [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [TauCeti.UpperUnitriangularGroup.apply_diag x 0,
    TauCeti.UpperUnitriangularGroup.apply_diag (a • g) 1,
    upperUnitriangular_smul_apply a g (by decide : (0 : Fin 2) ≤ 1)]
  change 1 * ((a : ℝ) ^ (1 - 0) * (g : GL (Fin 2) ℝ) 0 1) + (x : GL (Fin 2) ℝ) 0 1 * 1 =
    (a : ℝ) * (g : GL (Fin 2) ℝ) 0 1 + (x : GL (Fin 2) ℝ) 0 1
  simp

/-- For `n = 2`, the unique solution `y` to `⁅(y : GL (Fin 2) ℝ), (diagPowerGL 2 a)⁻¹⁆ = x`
has `(0, 1)` entry `(1 - (a : ℝ))⁻¹ * (x : GL (Fin 2) ℝ) 0 1`. -/
theorem upperUnitriangular_two_sol_entry {a : {r : ℝ // 0 < r}} (ha : (a : ℝ) ≠ 1)
    (x y : TauCeti.upperUnitriangularGroup (Fin 2) ℝ)
    (hy : ⁅(y : GL (Fin 2) ℝ), (diagPowerGL 2 a)⁻¹⁆ = (x : GL (Fin 2) ℝ)) :
    (y : GL (Fin 2) ℝ) 0 1 = (1 - (a : ℝ))⁻¹ * (x : GL (Fin 2) ℝ) 0 1 := by
  have hy_eq := (upperUnitriangular_commutator_eq_iff a x y).mp hy
  have hentry := congrArg (fun g : TauCeti.upperUnitriangularGroup (Fin 2) ℝ ↦
    (g : GL (Fin 2) ℝ) 0 1) hy_eq
  rw [upperUnitriangular_two_mul_smul_entry] at hentry
  have h1a : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha.symm
  have hmul : (1 - (a : ℝ)) * (y : GL (Fin 2) ℝ) 0 1 = (x : GL (Fin 2) ℝ) 0 1 := by linarith
  calc
    (y : GL (Fin 2) ℝ) 0 1
      = (1 - (a : ℝ))⁻¹ * ((1 - (a : ℝ)) * (y : GL (Fin 2) ℝ) 0 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1a, one_mul]
    _ = (1 - (a : ℝ))⁻¹ * (x : GL (Fin 2) ℝ) 0 1 := by rw [hmul]

/-- For `n = 2`, the `(0, 1)` entry of the `m`-th geometric partial sum equals the classical
scalar geometric partial sum
`(∑ k ∈ Finset.range (m + 1), (a : ℝ) ^ k) * (x : GL (Fin 2) ℝ) 0 1`. -/
theorem upperUnitriangular_two_geomPartialSum_entry (a : {r : ℝ // 0 < r})
    (x : TauCeti.upperUnitriangularGroup (Fin 2) ℝ) (m : ℕ) :
    ((@geomPartialSum _ _ posRealAbs _ (IsTopologicalGroup.leftUniformSpace _)
        (@conicalDilationOps _ _ _ _ (upperUnitriangularMulDistribMulAction 2).toSMul)
        (isEmergentAlgebra_upperUnitriangular 2) a 1 x m :
          TauCeti.upperUnitriangularGroup (Fin 2) ℝ) : GL (Fin 2) ℝ) 0 1 =
      (∑ k ∈ Finset.range (m + 1), (a : ℝ) ^ k) * (x : GL (Fin 2) ℝ) 0 1 := by
  induction m with
  | zero =>
      rw [upperUnitriangular_geomPartialSum_zero]
      simp
  | succ m ih =>
      rw [upperUnitriangular_geomPartialSum_succ, upperUnitriangular_two_mul_smul_entry, ih]
      rw [Finset.sum_range_succ' (fun k ↦ (a : ℝ) ^ k) (m + 1), pow_zero]
      simp_rw [pow_succ', ← Finset.mul_sum]
      ring

end UpperUnitriangularGeometricSeries

end PaperLib.EmergentAlgebra
