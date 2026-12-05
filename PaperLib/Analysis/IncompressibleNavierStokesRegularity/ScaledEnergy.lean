module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.BallSobolev
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling

/-!
# Leray–Hopf Suitability, Seregin–Zhou Scaled Energy Bounds, and Invading Stokes Compactness

Canonical PDE regularity statements and unconditional analytic corollaries for three-dimensional
incompressible Navier–Stokes solutions:

1. **Leray & CKN statement predicates and eliminators**: `LerayGlobalWeakExistence`,
   `CKNLerayHopfL4Suitable` (with `MemLp` quartic specialization), and
   `CKNSlabSmoothOfRegularPoints`.
2. **Local $L^4$ Gagliardo–Nirenberg property & Seregin–Zhou scaled energy**:
   `HasLocalL4GagliardoBoundOn` with non-vacuity and non-tautology witnesses, translation and
   positive parabolic scaling invariances, unconditional realization from uniform-in-time spatial
   $L^3(\mathbb{R}^3)$ bounds (`hasLocalL4GagliardoBoundOn_of_ae_l3_bound`), and
   `SereginZhouScaledEnergyBound` with rescaling to arbitrary reference radii, interior slab
   bounds, and uniform origin-neighborhood bounds on $B_{1/2}(0) \times [-1/4, 0]$.
3. **ESS invading-slab compactness & strong $L^3$ upgrade**: `ESSInvadingStokesCompactness`,
   unconditional slice $L^1(B_a)$ convergence from uniform-in-time $L^{9/8}(B_a)$ convergence, and
   combined extraction with strong $L^3(Q_a)$ and coordinatewise cube-integral convergence.

## Main declarations
* `LerayGlobalWeakExistenceAt`, `LerayGlobalWeakExistence`,
  `LerayGlobalWeakExistence.exists_solution`, `CKNLerayHopfL4SuitableAt`,
  `CKNLerayHopfL4Suitable`, `CKNLerayHopfL4Suitable.exists_pressure`,
  `CKNLerayHopfL4Suitable.exists_pressure_of_memLp_four`, `CKNSlabSmoothOfRegularPointsAt`,
  `CKNSlabSmoothOfRegularPoints`, `CKNSlabSmoothOfRegularPoints.isSmoothOnSlab`
* `HasLocalL4GagliardoBoundOn`, `exists_nontrivial_hasLocalL4GagliardoBoundOn`,
  `exists_not_hasLocalL4GagliardoBoundOn`, `HasLocalL4GagliardoBoundOn.translate`,
  `HasLocalL4GagliardoBoundOn.rescale`, `hasLocalL4GagliardoBoundOn_of_ae_l3_bound`
* `SereginZhouScaledEnergyClause`, `SereginZhouScaledEnergyBound`,
  `SereginZhouScaledEnergyBound.apply_ref_radius`, `SereginZhouScaledEnergyBound.slab_bound`,
  `SereginZhouScaledEnergyBound.unit_slab_origin_nhd`
* `ESSInvadingStokesCompactnessClause`, `ESSInvadingStokesCompactness`,
  `tendsto_setIntegral_ball_norm_sub_of_uniform_l98`,
  `ESSInvadingStokesCompactness.extract_with_strong_l3`
-/

@[expose] public section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### Shared private measure and functional helpers -/

private lemma qmp_restrict_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) {c : ℝ≥0∞} (hmap : Measure.map e μ = c • ν)
    {S : Set α} {T : Set β} (hT : MeasurableSet T) (hpre : e ⁻¹' T = S) :
    QuasiMeasurePreserving e (μ.restrict S) (ν.restrict T) :=
  ⟨e.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hνE ↦ by
    rw [Measure.restrict_apply hE] at hνE
    rw [Measure.map_apply e.measurable hE, Measure.restrict_apply (e.measurable hE), ← hpre,
      ← preimage_inter, ← Measure.map_apply e.measurable (hE.inter hT), hmap, smul_apply,
      smul_eq_mul, hνE, mul_zero]⟩

private lemma integrable_of_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E} {g : α → β}
    (hf : Integrable f ν) (hg : MeasurePreserving g μ ν) : Integrable (f ∘ g) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hg)

private lemma integrable_of_qmp_smul {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E} (e : α ≃ᵐ β) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hmap : Measure.map e μ = c • ν) {S : Set α} {T : Set β}
    (hT : MeasurableSet T) (hpre : e ⁻¹' T = S) (hf : Integrable f (ν.restrict T)) :
    Integrable (f ∘ e) (μ.restrict S) := by
  have heq : Measure.map e (μ.restrict S) = c • (ν.restrict T) := Measure.ext fun A hA ↦ by
    rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA), ← hpre,
      ← preimage_inter, ← Measure.map_apply e.measurable (hA.inter hT), hmap, smul_apply,
      smul_apply, Measure.restrict_apply hA]
  have hf_smul : Integrable f (c • (ν.restrict T)) := hf.smul_measure hc
  rw [← heq] at hf_smul
  exact (integrable_map_measure hf_smul.aestronglyMeasurable e.measurable.aemeasurable).mp hf_smul

private lemma integrableOn_norm_pow_three_of_ten_div_three {z₀ : Spacetime3} {a : ℝ}
    {f : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict (parabolicCyl z₀ a)))
    (hf_103 : IntegrableOn (fun z ↦ ‖f z‖ ^ (10 / 3 : ℝ)) (parabolicCyl z₀ a) volume) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 3) (parabolicCyl z₀ a) volume := by
  have : IsFiniteMeasure (volume.restrict (parabolicCyl z₀ a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_parabolicCyl_lt_top _ _⟩
  have hm103 : MemLp f (ENNReal.ofReal (10 / 3)) (volume.restrict (parabolicCyl z₀ a)) :=
    (integrable_norm_rpow_iff hf_m (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hf_103)
  have hm3 := hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))
  simpa [IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_ofNat]
    using hm3.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top

private lemma scaledL3VelC_nonneg_aux (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ scaledL3VelC u z₀ r := by
  rw [scaledL3VelC_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)

private lemma scaledPressureD_nonneg_aux (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ scaledPressureD π z₀ r := by
  rw [scaledPressureD_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (setIntegral_nonneg
    (measurableSet_parabolicCyl _ _) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

private lemma scaledDirichletE_nonneg_aux (u : Spacetime3 → Vec3) (z₀ : Spacetime3) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ scaledDirichletE u z₀ r := by
  rw [scaledDirichletE_apply]
  exact mul_nonneg (inv_nonneg.mpr hr)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sliceDirichletIntegral_nonneg _ _)

/-! ### Leray global weak existence and Caffarelli–Kohn–Nirenberg suitability statements -/

section LerayAndCKNSuitability

/-- Solvability of the Leray–Hopf global weak Cauchy problem on $\mathbb{R}^3 \times (0, T)$ for a
solenoidal initial datum $u_0 \in L^2(\mathbb{R}^3)$. -/
def LerayGlobalWeakExistenceAt (T : ℝ) (u₀ : Vec3 → Vec3) : Prop :=
  MemLp u₀ 2 volume → IsDistributionalDivFreeOn Set.univ u₀ →
    ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u

lemma lerayGlobalWeakExistenceAt_def (T : ℝ) (u₀ : Vec3 → Vec3) :
    LerayGlobalWeakExistenceAt T u₀ = (MemLp u₀ 2 volume → IsDistributionalDivFreeOn Set.univ u₀ →
      ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u) := rfl

@[grind =] lemma lerayGlobalWeakExistenceAt_iff {T : ℝ} {u₀ : Vec3 → Vec3} :
    LerayGlobalWeakExistenceAt T u₀ ↔ (MemLp u₀ 2 volume → IsDistributionalDivFreeOn Set.univ u₀ →
      ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u) := Iff.rfl

/-- Canonical Leray global weak existence statement on $\mathbb{R}^3 \times (0, T)$: for every
$T > 0$ and divergence-free initial velocity $u_0 \in L^2(\mathbb{R}^3)$, there exists a
Leray–Hopf weak solution $u$ on $\mathbb{R}^3 \times (0, T)$ with initial velocity $u_0$. -/
def LerayGlobalWeakExistence : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ u₀ : Vec3 → Vec3, LerayGlobalWeakExistenceAt T u₀

lemma lerayGlobalWeakExistence_def : LerayGlobalWeakExistence =
    (∀ (T : ℝ), 0 < T → ∀ u₀ : Vec3 → Vec3, LerayGlobalWeakExistenceAt T u₀) := rfl

@[simp, grind =] lemma lerayGlobalWeakExistence_iff : LerayGlobalWeakExistence ↔
    ∀ (T : ℝ), 0 < T → ∀ u₀ : Vec3 → Vec3, LerayGlobalWeakExistenceAt T u₀ := Iff.rfl

/-- Direct global Leray–Hopf weak solution extraction under `LerayGlobalWeakExistence`. -/
theorem LerayGlobalWeakExistence.exists_solution (hL : LerayGlobalWeakExistence)
    {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3} (hu₀_lp : MemLp u₀ 2 volume)
    (hu₀_div : IsDistributionalDivFreeOn Set.univ u₀) :
    ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u :=
  (lerayGlobalWeakExistenceAt_iff.mp (lerayGlobalWeakExistence_iff.mp hL T hT u₀)) hu₀_lp hu₀_div

/-- Pointwise $L^4_{t,x}$ pressure-reconstruction and suitability clause for a Leray–Hopf weak
solution $u$ on $\mathbb{R}^3 \times (0, T)$. -/
def CKNLerayHopfL4SuitableAt (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3) : Prop :=
  IsLerayHopfWeakSolution T u₀ u →
    IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (Set.univ ×ˢ Set.Ioo 0 T) volume →
    ∃ π : Spacetime3 → ℝ, IsSuitableWeakSolutionOn Set.univ 0 T u π

lemma cknLerayHopfL4SuitableAt_def (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3) :
    CKNLerayHopfL4SuitableAt T u₀ u = (IsLerayHopfWeakSolution T u₀ u →
      IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (Set.univ ×ˢ Set.Ioo 0 T) volume →
      ∃ π : Spacetime3 → ℝ, IsSuitableWeakSolutionOn Set.univ 0 T u π) := rfl

@[grind =] lemma cknLerayHopfL4SuitableAt_iff {T : ℝ} {u₀ : Vec3 → Vec3} {u : Spacetime3 → Vec3} :
    CKNLerayHopfL4SuitableAt T u₀ u ↔ (IsLerayHopfWeakSolution T u₀ u →
      IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (Set.univ ×ˢ Set.Ioo 0 T) volume →
      ∃ π : Spacetime3 → ℝ, IsSuitableWeakSolutionOn Set.univ 0 T u π) := Iff.rfl

/-- Canonical Caffarelli–Kohn–Nirenberg quartic suitability statement: every Leray–Hopf weak
solution $u$ on $\mathbb{R}^3 \times (0, T)$ satisfying $\|u\|^4 \in L^1(\mathbb{R}^3 \times
(0, T))$ admits a pressure $\pi$ such that $(u, \pi)$ is a suitable weak solution on
$\mathbb{R}^3 \times (0, T)$. -/
def CKNLerayHopfL4Suitable : Prop :=
  ∀ (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3), CKNLerayHopfL4SuitableAt T u₀ u

lemma cknLerayHopfL4Suitable_def : CKNLerayHopfL4Suitable =
    (∀ (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3), CKNLerayHopfL4SuitableAt T u₀ u) := rfl

@[simp, grind =] lemma cknLerayHopfL4Suitable_iff : CKNLerayHopfL4Suitable ↔
    ∀ (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3), CKNLerayHopfL4SuitableAt T u₀ u := Iff.rfl

/-- Pressure extraction from `CKNLerayHopfL4Suitable`. -/
theorem CKNLerayHopfL4Suitable.exists_pressure (hCKN : CKNLerayHopfL4Suitable)
    {T : ℝ} {u₀ : Vec3 → Vec3} {u : Spacetime3 → Vec3} (hu : IsLerayHopfWeakSolution T u₀ u)
    (hl4 : IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (Set.univ ×ˢ Set.Ioo 0 T) volume) :
    ∃ π : Spacetime3 → ℝ, IsSuitableWeakSolutionOn Set.univ 0 T u π :=
  (cknLerayHopfL4SuitableAt_iff.mp (cknLerayHopfL4Suitable_iff.mp hCKN T u₀ u)) hu hl4

/-- Specialization of `CKNLerayHopfL4Suitable` to `MemLp u 4` on $\mathbb{R}^3 \times (0, T)$. -/
theorem CKNLerayHopfL4Suitable.exists_pressure_of_memLp_four (hCKN : CKNLerayHopfL4Suitable)
    {T : ℝ} {u₀ : Vec3 → Vec3} {u : Spacetime3 → Vec3} (hu : IsLerayHopfWeakSolution T u₀ u)
    (hl4 : MemLp u 4 (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) :
    ∃ π : Spacetime3 → ℝ, IsSuitableWeakSolutionOn Set.univ 0 T u π := by
  have hint := hl4.integrable_norm_rpow (by norm_num) (by norm_num)
  exact hCKN.exists_pressure hu (by simpa [IntegrableOn, Real.rpow_ofNat] using hint)

/-- Whole-space slab smoothness upgrade clause for a global suitable weak solution $(u, \pi)$ on
$\mathbb{R}^3 \times (0, T)$ whose points in $\mathbb{R}^3 \times (0, T]$ are all regular. -/
def CKNSlabSmoothOfRegularPointsAt (T : ℝ) (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ) : Prop :=
  IsSuitableWeakSolutionOn Set.univ 0 T u π →
    (∀ z₀ ∈ closedTopSlab T, IsRegularPointAt u z₀) → IsSmoothOnSlab u T

lemma cknSlabSmoothOfRegularPointsAt_def (T : ℝ) (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ) :
    CKNSlabSmoothOfRegularPointsAt T u π = (IsSuitableWeakSolutionOn Set.univ 0 T u π →
      (∀ z₀ ∈ closedTopSlab T, IsRegularPointAt u z₀) → IsSmoothOnSlab u T) := rfl

@[grind =] lemma cknSlabSmoothOfRegularPointsAt_iff {T : ℝ} {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} : CKNSlabSmoothOfRegularPointsAt T u π ↔
      (IsSuitableWeakSolutionOn Set.univ 0 T u π →
        (∀ z₀ ∈ closedTopSlab T, IsRegularPointAt u z₀) → IsSmoothOnSlab u T) := Iff.rfl

/-- Canonical whole-space Caffarelli–Kohn–Nirenberg slab smoothness upgrade statement: for every
$T > 0$ and every global suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (0, T)$, if
every point $z_0 \in \mathbb{R}^3 \times (0, T]$ is a regular point of $u$, then $u$ is jointly
space-time smooth on $\mathbb{R}^3 \times (0, T]$. -/
def CKNSlabSmoothOfRegularPoints : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
    CKNSlabSmoothOfRegularPointsAt T u π

lemma cknSlabSmoothOfRegularPoints_def : CKNSlabSmoothOfRegularPoints =
    (∀ (T : ℝ), 0 < T → ∀ (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
      CKNSlabSmoothOfRegularPointsAt T u π) := rfl

@[simp, grind =] lemma cknSlabSmoothOfRegularPoints_iff : CKNSlabSmoothOfRegularPoints ↔
    ∀ (T : ℝ), 0 < T → ∀ (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
      CKNSlabSmoothOfRegularPointsAt T u π := Iff.rfl

/-- Direct elimination of `CKNSlabSmoothOfRegularPoints` yielding `IsSmoothOnSlab u T`. -/
theorem CKNSlabSmoothOfRegularPoints.isSmoothOnSlab (hCKN : CKNSlabSmoothOfRegularPoints)
    {T : ℝ} (hT : 0 < T) {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T u π)
    (hreg : ∀ z₀ ∈ closedTopSlab T, IsRegularPointAt u z₀) : IsSmoothOnSlab u T :=
  (cknSlabSmoothOfRegularPointsAt_iff.mp (cknSlabSmoothOfRegularPoints_iff.mp hCKN T hT u π))
    hsw hreg

end LerayAndCKNSuitability

/-! ### Local quartic Gagliardo–Nirenberg property and Seregin–Zhou scaled energy bounds -/

section SereginZhouScaledEnergy

open scoped Pointwise

/-- Dimensionless scale-invariant local $L^4$ Gagliardo–Nirenberg property on a slab
$\mathbb{R}^3 \times (t_1, t_2)$ with constant $B \ge 0$: for a.e. $t \in (t_1, t_2)$, on every
concentric ball pair $B(x_0, r) \subseteq B(x_0, 2r)$ ($r > 0$),
$\int_{B(x_0, r)} \|u(x, t)\|^4\,dx \le B^2 (r^{-1} \|u(\cdot, t)\|_{L^2(B(x_0, 2r))} +
\|\nabla u(\cdot, t)\|_{L^2(B(x_0, 2r))})^2$. -/
def HasLocalL4GagliardoBoundOn (t₁ t₂ B : ℝ) (u : Spacetime3 → Vec3) : Prop :=
  0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂), ∀ (x₀ : Vec3) {r : ℝ}, 0 < r →
    ∀ G : Vec3 → VelGrad3, HasWeakVelGradOn (euclidBall x₀ (2 * r)) (fun x ↦ u (x, t)) G →
      IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) (euclidBall x₀ (2 * r)) volume →
      IntegrableOn (fun x ↦ velGradNormSq (G x)) (euclidBall x₀ (2 * r)) volume →
      IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 4) (euclidBall x₀ r) volume ∧
        (∫ x in euclidBall x₀ r, ‖u (x, t)‖ ^ 4) ≤ B ^ 2 * (r⁻¹ *
          √(∫ x in euclidBall x₀ (2 * r), ‖u (x, t)‖ ^ 2) +
            √(∫ x in euclidBall x₀ (2 * r), velGradNormSq (G x))) ^ 2

lemma hasLocalL4GagliardoBoundOn_def (t₁ t₂ B : ℝ) (u : Spacetime3 → Vec3) :
    HasLocalL4GagliardoBoundOn t₁ t₂ B u = (0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
      ∀ (x₀ : Vec3) {r : ℝ}, 0 < r → ∀ G : Vec3 → VelGrad3,
        HasWeakVelGradOn (euclidBall x₀ (2 * r)) (fun x ↦ u (x, t)) G →
        IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) (euclidBall x₀ (2 * r)) volume →
        IntegrableOn (fun x ↦ velGradNormSq (G x)) (euclidBall x₀ (2 * r)) volume →
        IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 4) (euclidBall x₀ r) volume ∧
          (∫ x in euclidBall x₀ r, ‖u (x, t)‖ ^ 4) ≤ B ^ 2 * (r⁻¹ *
            √(∫ x in euclidBall x₀ (2 * r), ‖u (x, t)‖ ^ 2) +
              √(∫ x in euclidBall x₀ (2 * r), velGradNormSq (G x))) ^ 2) := rfl

@[simp, grind =] lemma hasLocalL4GagliardoBoundOn_iff {t₁ t₂ B : ℝ} {u : Spacetime3 → Vec3} :
    HasLocalL4GagliardoBoundOn t₁ t₂ B u ↔ 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
      ∀ (x₀ : Vec3) {r : ℝ}, 0 < r → ∀ G : Vec3 → VelGrad3,
        HasWeakVelGradOn (euclidBall x₀ (2 * r)) (fun x ↦ u (x, t)) G →
        IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) (euclidBall x₀ (2 * r)) volume →
        IntegrableOn (fun x ↦ velGradNormSq (G x)) (euclidBall x₀ (2 * r)) volume →
        IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 4) (euclidBall x₀ r) volume ∧
          (∫ x in euclidBall x₀ r, ‖u (x, t)‖ ^ 4) ≤ B ^ 2 * (r⁻¹ *
            √(∫ x in euclidBall x₀ (2 * r), ‖u (x, t)‖ ^ 2) +
              √(∫ x in euclidBall x₀ (2 * r), velGradNormSq (G x))) ^ 2 := Iff.rfl

/-- Unconditional realization of `HasLocalL4GagliardoBoundOn` from an almost-everywhere spatial
$L^3(\mathbb{R}^3)$ bound $\|u(\cdot, t)\|_{L^3(\mathbb{R}^3)} \le M_3$ ($M_3 \ge 0$), with
dimensionless constant $B = \sqrt{C_{\mathrm{S}}} M_3$. -/
theorem hasLocalL4GagliardoBoundOn_of_ae_l3_bound {t₁ t₂ M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    {u : Spacetime3 → Vec3}
    (hl3 : ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
      MemLp (fun x ↦ u (x, t)) 3 volume ∧ (∫ x, ‖u (x, t)‖ ^ 3) ≤ M₃ ^ 3) :
    HasLocalL4GagliardoBoundOn t₁ t₂ (√ballH1L6Const * M₃) u := by
  refine hasLocalL4GagliardoBoundOn_iff.mpr
    ⟨mul_nonneg (Real.sqrt_nonneg _) hM₃, hl3.mono fun t ⟨hu3_lp, hu3_le⟩ x₀ {r} hr G hw hu2 hG2 ↦
      ?_⟩
  have hu2_lp : MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (ball x₀ (2 * r))) := by
    rw [← euclidBall_def]
    exact (memLp_two_iff_integrable_sq_norm hu3_lp.aestronglyMeasurable.restrict).mpr hu2
  have hG_lp : ∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict (ball x₀ (2 * r))) := by
    rw [← euclidBall_def]; exact memLp_velGrad_of_hasWeakVelGradOn hw hG2
  choose w_sob hw_val hw_grad using exists_w1p_of_hasWeakVelGradOn isOpen_ball
    (by rwa [← euclidBall_def] : HasWeakVelGradOn (ball x₀ (2 * r)) (fun x ↦ u (x, t)) G)
    hu2_lp hG_lp
  have hu3_int : Integrable (fun x ↦ ‖u (x, t)‖ ^ 3) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hu3_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  obtain ⟨hu4_int, hu4_le⟩ :=
    setIntegral_ball_norm_pow_four_le_of_w1p_coords hr w_sob hw_val hw_grad hu3_int.integrableOn
  refine ⟨by rwa [euclidBall_def], ?_⟩
  have hI3_rpow : (∫ x in ball x₀ r, ‖u (x, t)‖ ^ 3) ^ (2 / 3 : ℝ) ≤ M₃ ^ 2 := by
    refine (Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
      ((setIntegral_le_integral hu3_int
        (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)).trans hu3_le)
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast M₃ 3, ← Real.rpow_mul hM₃]; norm_num
  have hconst_le : ballH1L6Const * (∫ x in ball x₀ r, ‖u (x, t)‖ ^ 3) ^ (2 / 3 : ℝ) ≤
      (√ballH1L6Const * M₃) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ballH1L6Const_pos.le]
    exact mul_le_mul_of_nonneg_left hI3_rpow ballH1L6Const_pos.le
  simp only [euclidBall_def, velGradNormSq_apply]
  exact hu4_le.trans (mul_le_mul_of_nonneg_right hconst_le (sq_nonneg _))

/-- Nontriviality witness for `HasLocalL4GagliardoBoundOn` on $(0, 1)$: there exist $B > 0$ and a
smooth compactly supported spatial bump velocity $u(x, t) = \eta(x) e_0$ satisfying
`HasLocalL4GagliardoBoundOn 0 1 B u` and not almost everywhere zero on $\mathbb{R}^3 \times
(0, 1)$. -/
theorem exists_nontrivial_hasLocalL4GagliardoBoundOn :
    ∃ (B : ℝ) (u : Spacetime3 → Vec3),
      0 < B ∧ HasLocalL4GagliardoBoundOn 0 1 B u ∧
      ¬ (u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioo 0 1)] 0) := by
  let η : ContDiffBump (0 : Vec3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u : Spacetime3 → Vec3 := fun z ↦ η z.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu0_lp : MemLp (fun x : Vec3 ↦ u (x, 0)) 3 volume :=
    (η.continuous.smul continuous_const).memLp_of_hasCompactSupport η.hasCompactSupport.smul_right
  let I₃ : ℝ := ∫ x, ‖u (x, 0)‖ ^ 3
  have hI₃_nn : 0 ≤ I₃ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  let M₃ : ℝ := I₃ ^ (1 / 3 : ℝ) + 1
  have hM₃_pos : 0 < M₃ := by dsimp [M₃]; positivity
  have hI₃_le : I₃ ≤ M₃ ^ 3 := by
    have hrpow : (I₃ ^ (1 / 3 : ℝ)) ^ 3 = I₃ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hI₃_nn]; norm_num
    rw [← hrpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hI₃_nn _) (by dsimp [M₃]; linarith) 3
  refine ⟨√ballH1L6Const * M₃, u, mul_pos (Real.sqrt_pos.mpr ballH1L6Const_pos) hM₃_pos,
    hasLocalL4GagliardoBoundOn_of_ae_l3_bound hM₃_pos.le
      (Eventually.of_forall fun _ ↦ ⟨hu0_lp, hI₃_le⟩), fun hae ↦ ?_⟩
  have hz : ((0 : Vec3), (1 / 2 : ℝ)) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 :=
    ⟨mem_univ _, by norm_num, by norm_num⟩
  have h0 := congr_arg (fun v : Vec3 ↦ v 0)
    (Measure.eqOn_open_of_ae_eq hae (isOpen_univ.prod isOpen_Ioo)
      ((η.continuous.comp continuous_fst).smul continuous_const).continuousOn continuousOn_const hz)
  have hη0 : η (0 : Vec3) = 1 := η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  simp [u, hη0] at h0

/-- Non-tautology witness for `HasLocalL4GagliardoBoundOn`: at $B = 0$, the constant unit field
$u(x, t) = e_0$ fails `HasLocalL4GagliardoBoundOn 0 1 0 u`. -/
theorem exists_not_hasLocalL4GagliardoBoundOn :
    ∃ (B : ℝ) (u : Spacetime3 → Vec3), ¬ HasLocalL4GagliardoBoundOn 0 1 B u := by
  let u : Spacetime3 → Vec3 := fun _ ↦ EuclideanSpace.single 0 1
  refine ⟨0, u, fun h ↦ ?_⟩
  obtain ⟨_, hae⟩ := hasLocalL4GagliardoBoundOn_iff.mp h
  have hvol : 0 < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
  have : Filter.NeBot (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    ae_neBot.mpr fun h0 ↦ hvol.ne' (by simpa using congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) h0)
  obtain ⟨t, ht⟩ := hae.exists
  have hw0 : HasWeakVelGradOn (euclidBall 0 (2 * 1)) (fun x ↦ u (x, t)) 0 :=
    (hasWeakVelGradOn_of_contDiffOn (isOpen_euclidBall 0 (2 * 1))
      (contDiff_const (c := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiffOn).congr_ae
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ext i j; simp [gradient])
  have hu2 : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) (euclidBall 0 (2 * 1)) volume := by
    rw [show (fun x : Vec3 ↦ ‖u (x, t)‖ ^ 2) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [u, PiLp.norm_single], euclidBall_def]
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  have hG2 : IntegrableOn (fun x ↦ velGradNormSq ((0 : Vec3 → VelGrad3) x))
      (euclidBall 0 (2 * 1)) volume := by simp [velGradNormSq_apply]
  have hle := (ht 0 zero_lt_one 0 hw0 hu2 hG2).2
  have hu4 : (∫ x in euclidBall 0 1, ‖u (x, t)‖ ^ 4) = volume.real (Metric.ball (0 : Vec3) 1) := by
    rw [show (fun x : Vec3 ↦ ‖u (x, t)‖ ^ 4) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [u, PiLp.norm_single], setIntegral_const, smul_eq_mul, mul_one,
      euclidBall_def]
  have hpos : 0 < volume.real (Metric.ball (0 : Vec3) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  rw [hu4, sq, zero_mul, zero_mul] at hle; linarith

private lemma measurePreserving_ball_translate (z₁ x₀ : Vec3) (ρ : ℝ) :
    MeasurePreserving ((Homeomorph.addRight z₁).toMeasurableEquiv : Vec3 ≃ᵐ Vec3)
      (volume.restrict (euclidBall x₀ ρ)) (volume.restrict (euclidBall (x₀ + z₁) ρ)) := by
  let ex := (Homeomorph.addRight z₁).toMeasurableEquiv
  have hmap : Measure.map ex volume = volume := map_add_right_eq_self volume z₁
  have hpre : ex ⁻¹' euclidBall (x₀ + z₁) ρ = euclidBall x₀ ρ := by ext x; simp [ex, euclidBall_def]
  have hm_b : MeasurableSet (euclidBall (x₀ + z₁) ρ) := (isOpen_euclidBall _ _).measurableSet
  refine ⟨ex.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply ex.measurable hE, Measure.restrict_apply (ex.measurable hE), ← hpre,
    ← preimage_inter, ← Measure.map_apply ex.measurable (hE.inter hm_b), hmap,
    Measure.restrict_apply hE]

/-- Translation invariance of `HasLocalL4GagliardoBoundOn` with unchanged constant $B$. -/
theorem HasLocalL4GagliardoBoundOn.translate {t₁ t₂ B : ℝ} {u : Spacetime3 → Vec3}
    (h : HasLocalL4GagliardoBoundOn t₁ t₂ B u) (z₀ : Spacetime3) :
    HasLocalL4GagliardoBoundOn (t₁ - z₀.2) (t₂ - z₀.2) B
      (fun z ↦ u (translateSpacetime z₀ z)) := by
  obtain ⟨hB_nn, hae⟩ := hasLocalL4GagliardoBoundOn_iff.mp h
  let et := (Homeomorph.addRight z₀.2).toMeasurableEquiv
  have hqm : QuasiMeasurePreserving et
      (volume.restrict (Set.Ioo (t₁ - z₀.2) (t₂ - z₀.2))) (volume.restrict (Set.Ioo t₁ t₂)) :=
    qmp_restrict_preimage et (by rw [one_smul]; exact map_add_right_eq_self volume z₀.2)
      measurableSet_Ioo (by
        ext t; change t + z₀.2 ∈ Set.Ioo t₁ t₂ ↔ t ∈ Set.Ioo (t₁ - z₀.2) (t₂ - z₀.2)
        simp only [Set.mem_Ioo]; exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩)
  refine hasLocalL4GagliardoBoundOn_iff.mpr
    ⟨hB_nn, (hqm.ae hae).mono fun t ht x₀ r hr G hw hu2 hG2 ↦ ?_⟩
  let ex := (Homeomorph.addRight (-z₀.1)).toMeasurableEquiv
  have hmp_ball : MeasurePreserving ex (volume.restrict (euclidBall (x₀ + z₀.1) (2 * r)))
      (volume.restrict (euclidBall x₀ (2 * r))) := by
    have h0 : x₀ + z₀.1 + -z₀.1 = x₀ := by abel
    simpa only [h0] using measurePreserving_ball_translate (-z₀.1) (x₀ + z₀.1) (2 * r)
  let G' : Vec3 → VelGrad3 := fun y ↦ G (y - z₀.1)
  have hw' : HasWeakVelGradOn (euclidBall (x₀ + z₀.1) (2 * r)) (fun y ↦ u (y, t + z₀.2)) G' := by
    have hpre : (fun x : Vec3 ↦ x + z₀.1) ⁻¹' euclidBall (x₀ + z₀.1) (2 * r) =
        euclidBall x₀ (2 * r) := by ext x; simp [euclidBall_def]
    exact (hasWeakVelGradOn_comp_translate (isOpen_euclidBall _ _) z₀.1 (hpre.symm ▸ hw)).congr_ae
      (Eventually.of_forall fun y ↦ by simp [translateSpacetime_def]) EventuallyEq.rfl
  have hu2' : IntegrableOn (fun y ↦ ‖u (y, t + z₀.2)‖ ^ 2)
      (euclidBall (x₀ + z₀.1) (2 * r)) volume :=
    (integrable_of_mp hu2 hmp_ball).congr (Eventually.of_forall fun y ↦ by
      change ‖u (translateSpacetime z₀ (y + -z₀.1, t))‖ ^ 2 = _
      rw [translateSpacetime_def, neg_add_cancel_right])
  have hG2' : IntegrableOn (fun y ↦ velGradNormSq (G' y))
      (euclidBall (x₀ + z₀.1) (2 * r)) volume :=
    (integrable_of_mp (f := fun x ↦ velGradNormSq (G x)) hG2 hmp_ball).congr
      (Eventually.of_forall fun y ↦ by dsimp [ex, G']; rw [sub_eq_add_neg])
  obtain ⟨hu4', hbound'⟩ := ht (x₀ + z₀.1) hr G' hw' hu2' hG2'
  let ex_fwd := (Homeomorph.addRight z₀.1).toMeasurableEquiv
  have hmap_fwd : Measure.map ex_fwd volume = volume := map_add_right_eq_self volume z₀.1
  have hint_tr : ∀ (ρ : ℝ) (f : Vec3 → ℝ),
      (∫ x in euclidBall x₀ ρ, f (x + z₀.1)) = ∫ y in euclidBall (x₀ + z₀.1) ρ, f y :=
    fun ρ f ↦ by
      have hpre : ex_fwd ⁻¹' euclidBall (x₀ + z₀.1) ρ = euclidBall x₀ ρ := by
        ext x; simp [ex_fwd, euclidBall_def]
      have h1 := setIntegral_map_equiv (μ := volume) ex_fwd f (euclidBall (x₀ + z₀.1) ρ)
      rw [hmap_fwd, hpre] at h1; exact h1.symm
  refine ⟨(integrable_of_mp (f := fun y ↦ ‖u (y, t + z₀.2)‖ ^ 4) hu4'
    (measurePreserving_ball_translate z₀.1 x₀ r)).congr
    (Eventually.of_forall fun x ↦ by simp [translateSpacetime_def]), ?_⟩
  simp_rw [translateSpacetime_def]
  rw [hint_tr r (fun y ↦ ‖u (y, t + z₀.2)‖ ^ 4), hint_tr (2 * r) (fun y ↦ ‖u (y, t + z₀.2)‖ ^ 2),
    show (fun x ↦ velGradNormSq (G x)) = fun x ↦ velGradNormSq (G' (x + z₀.1)) from
      funext fun x ↦ by dsimp [G']; rw [add_sub_cancel_right],
    hint_tr (2 * r) (fun y ↦ velGradNormSq (G' y))]
  exact hbound'

private lemma preimage_smul_ball_eq {lam : ℝ} (hlam : 0 < lam) (x₀ : Vec3) (ρ : ℝ) :
    ((Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv : Vec3 ≃ᵐ Vec3) ⁻¹'
      euclidBall (lam • x₀) (lam * ρ) = euclidBall x₀ ρ := by
  ext x
  simp only [mem_preimage, Homeomorph.toMeasurableEquiv_coe, Homeomorph.smul_apply,
    Units.smul_mk0, mem_euclidBall_iff, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hlam.le]
  exact ⟨fun h1 ↦ lt_of_mul_lt_mul_left h1 hlam.le, fun h1 ↦ mul_lt_mul_of_pos_left h1 hlam⟩

private lemma setIntegral_comp_smul_ball {x₀ : Vec3} {ρ lam : ℝ} (hlam : 0 < lam) (f : Vec3 → ℝ) :
    (∫ x in euclidBall x₀ ρ, f (lam • x)) =
      (lam ^ 3)⁻¹ * ∫ y in euclidBall (lam • x₀) (lam * ρ), f y := by
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
  have he := setIntegral_map_equiv (μ := volume) ex f (euclidBall (lam • x₀) (lam * ρ))
  rw [map_smul_vec3_volume hlam, preimage_smul_ball_eq hlam x₀ ρ, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at he
  exact he.symm

private lemma integrable_comp_smul_ball {E : Type*} [NormedAddCommGroup E] {x₀ : Vec3}
    {lam ρ : ℝ} (hlam : 0 < lam) {f : Vec3 → E}
    (hf : Integrable f (volume.restrict (euclidBall (lam • x₀) (lam * ρ)))) :
    Integrable (fun x ↦ f (lam • x)) (volume.restrict (euclidBall x₀ ρ)) :=
  integrable_of_qmp_smul ((Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv)
    ENNReal.ofReal_ne_top (map_smul_vec3_volume hlam) (isOpen_euclidBall _ _).measurableSet
    (preimage_smul_ball_eq hlam x₀ ρ) hf

private lemma integrable_comp_inv_smul_ball {E : Type*} [NormedAddCommGroup E] {x₀ : Vec3}
    {lam ρ : ℝ} (hlam : 0 < lam) {f : Vec3 → E}
    (hf : Integrable f (volume.restrict (euclidBall x₀ ρ))) :
    Integrable (fun y ↦ f (lam⁻¹ • y)) (volume.restrict (euclidBall (lam • x₀) (lam * ρ))) :=
  integrable_comp_smul_ball (inv_pos.mpr hlam)
    (by rwa [inv_smul_smul₀ hlam.ne' x₀, inv_mul_cancel_left₀ hlam.ne' ρ])

private lemma hasWeakVelGradOn_inv_scale_ball {x₀ : Vec3} {r lam t : ℝ} (hlam : 0 < lam)
    {u : Spacetime3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn (euclidBall x₀ (2 * r)) (fun x ↦ rescaleVel lam u (x, t)) G) :
    HasWeakVelGradOn (euclidBall (lam • x₀) (2 * (lam * r))) (fun y ↦ u (y, lam ^ 2 * t))
      (fun y i j ↦ (lam⁻¹) ^ 2 * G (lam⁻¹ • y) i j) := by
  rw [show 2 * (lam * r) = lam * (2 * r) by ring]
  have hpre : (fun x : Vec3 ↦ (lam⁻¹)⁻¹ • x) ⁻¹' euclidBall (lam • x₀) (lam * (2 * r)) =
      euclidBall x₀ (2 * r) := by
    ext x; simpa only [mem_preimage, inv_inv, Homeomorph.toMeasurableEquiv_coe,
      Homeomorph.smul_apply, Units.smul_mk0] using
      Set.ext_iff.mp (preimage_smul_ball_eq hlam x₀ (2 * r)) x
  exact (hasWeakVelGradOn_comp_scale (isOpen_euclidBall _ _) (inv_pos.mpr hlam)
    (hpre.symm ▸ hw)).congr_ae (Eventually.of_forall fun y ↦ by
      simp [rescaleVel_apply, parabolicPointScale_def, smul_inv_smul₀ hlam.ne',
        inv_smul_smul₀ hlam.ne']) EventuallyEq.rfl

private lemma l4_gagliardo_rhs_scale (B r lam Iu IG : ℝ) (hlam : 0 < lam) (hr : 0 < r) :
    B ^ 2 * (r⁻¹ * √(lam⁻¹ * Iu) + √(lam * IG)) ^ 2 =
      lam * (B ^ 2 * ((lam * r)⁻¹ * √Iu + √IG) ^ 2) := by
  rw [Real.sqrt_mul (inv_nonneg.mpr hlam.le), Real.sqrt_mul hlam.le, Real.sqrt_inv]
  have hfactor : r⁻¹ * ((√lam)⁻¹ * √Iu) + √lam * √IG = √lam * ((lam * r)⁻¹ * √Iu + √IG) := by
    have hsq_l : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
    field_simp [hlam.ne', hr.ne', (Real.sqrt_pos.mpr hlam).ne']; rw [hsq_l]; ring
  rw [hfactor, mul_pow, Real.sq_sqrt hlam.le]; ring

/-- Parabolic Navier–Stokes rescaling invariance of `HasLocalL4GagliardoBoundOn` ($\lambda > 0$)
with unchanged dimensionless constant $B$. -/
theorem HasLocalL4GagliardoBoundOn.rescale {t₁ t₂ B lam : ℝ} (hlam : 0 < lam)
    {u : Spacetime3 → Vec3} (h : HasLocalL4GagliardoBoundOn t₁ t₂ B u) :
    HasLocalL4GagliardoBoundOn ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂) B (rescaleVel lam u) := by
  obtain ⟨hB_nn, hae⟩ := hasLocalL4GagliardoBoundOn_iff.mp h
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (lam ^ 2) hlam2.ne').toMeasurableEquiv
  have hqm_t : QuasiMeasurePreserving et
      (volume.restrict (Set.Ioo ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂)))
      (volume.restrict (Set.Ioo t₁ t₂)) :=
    qmp_restrict_preimage et (map_mul_real_volume hlam2) measurableSet_Ioo (by
      ext t; change lam ^ 2 * t ∈ Set.Ioo t₁ t₂ ↔ _
      simp only [Set.mem_Ioo, inv_mul_lt_iff₀ hlam2, lt_inv_mul_iff₀ hlam2])
  refine hasLocalL4GagliardoBoundOn_iff.mpr
    ⟨hB_nn, (hqm_t.ae hae).mono fun t ht x₀ r hr G hw hu2 hG2 ↦ ?_⟩
  let G' : Vec3 → VelGrad3 := fun y i j ↦ (lam⁻¹) ^ 2 * G (lam⁻¹ • y) i j
  have h2r : 2 * (lam * r) = lam * (2 * r) := by ring
  have hu2' : IntegrableOn (fun y ↦ ‖u (y, lam ^ 2 * t)‖ ^ 2)
      (euclidBall (lam • x₀) (2 * (lam * r))) volume := by
    rw [h2r]; refine ((integrable_comp_inv_smul_ball hlam
      (f := fun x ↦ ‖rescaleVel lam u (x, t)‖ ^ 2) hu2).const_mul ((lam ^ 2)⁻¹)).congr
      (Eventually.of_forall fun y ↦ ?_)
    change (lam ^ 2)⁻¹ * ‖rescaleVel lam u (lam⁻¹ • y, t)‖ ^ 2 = ‖u (y, lam ^ 2 * t)‖ ^ 2
    rw [rescaleVel_apply, parabolicPointScale_def, smul_inv_smul₀ hlam.ne', norm_smul,
      Real.norm_of_nonneg hlam.le, mul_pow, inv_mul_cancel_left₀ hlam2.ne']
  have hG2' : IntegrableOn (fun y ↦ velGradNormSq (G' y))
      (euclidBall (lam • x₀) (2 * (lam * r))) volume := by
    rw [h2r]; refine ((integrable_comp_inv_smul_ball hlam
      (f := fun x ↦ velGradNormSq (G x)) hG2).const_mul ((lam ^ 4)⁻¹)).congr
      (Eventually.of_forall fun y ↦ ?_)
    change (lam ^ 4)⁻¹ * velGradNormSq (G (lam⁻¹ • y)) = velGradNormSq (G' y)
    rw [velGradNormSq_apply, velGradNormSq_apply]
    dsimp [G']; simp only [mul_pow, ← Finset.mul_sum]; field_simp [hlam.ne']
  obtain ⟨hu4', hbound'⟩ :=
    ht (lam • x₀) (mul_pos hlam hr) G' (hasWeakVelGradOn_inv_scale_ball hlam hw) hu2' hG2'
  have het_t : et t = lam ^ 2 * t := rfl
  rw [het_t] at hu4' hbound'
  refine ⟨((integrable_comp_smul_ball hlam (f := fun y ↦ ‖u (y, lam ^ 2 * t)‖ ^ 4) hu4').const_mul
    (lam ^ 4)).congr (Eventually.of_forall fun x ↦ by
      change lam ^ 4 * ‖u (lam • x, lam ^ 2 * t)‖ ^ 4 = ‖rescaleVel lam u (x, t)‖ ^ 4
      simp [rescaleVel_apply, parabolicPointScale_def, norm_smul,
        Real.norm_of_nonneg hlam.le, mul_pow]), ?_⟩
  have hint_pow : ∀ (p : ℕ) (ρ : ℝ), (∫ x in euclidBall x₀ ρ, ‖rescaleVel lam u (x, t)‖ ^ p) =
      lam ^ p * (lam ^ 3)⁻¹ * ∫ y in euclidBall (lam • x₀) (lam * ρ), ‖u (y, lam ^ 2 * t)‖ ^ p :=
    fun p ρ ↦ by
      rw [show (fun x ↦ ‖rescaleVel lam u (x, t)‖ ^ p) =
          fun x ↦ lam ^ p * ‖u (lam • x, lam ^ 2 * t)‖ ^ p from funext fun _ ↦ by
            simp [rescaleVel_apply, parabolicPointScale_def, norm_smul,
              Real.norm_of_nonneg hlam.le, mul_pow],
        integral_const_mul, setIntegral_comp_smul_ball hlam fun y ↦ ‖u (y, lam ^ 2 * t)‖ ^ p,
        ← mul_assoc]
  have hint2_G : (∫ x in euclidBall x₀ (2 * r), velGradNormSq (G x)) =
      lam * ∫ y in euclidBall (lam • x₀) (2 * (lam * r)), velGradNormSq (G' y) := by
    rw [h2r, show (fun x ↦ velGradNormSq (G x)) = fun x ↦ lam ^ 4 * velGradNormSq (G' (lam • x))
      from funext fun x ↦ by
        rw [velGradNormSq_apply, velGradNormSq_apply]; dsimp [G']
        simp only [inv_smul_smul₀ hlam.ne', mul_pow, ← Finset.mul_sum]; field_simp [hlam.ne'],
      integral_const_mul, setIntegral_comp_smul_ball hlam fun y ↦ velGradNormSq (G' y)]
    field_simp [hlam.ne']
  rw [show (∫ x in euclidBall x₀ r, ‖rescaleVel lam u (x, t)‖ ^ 4) =
      lam * ∫ y in euclidBall (lam • x₀) (lam * r), ‖u (y, lam ^ 2 * t)‖ ^ 4 by
      rw [hint_pow 4 r]; field_simp [hlam.ne'],
    show (∫ x in euclidBall x₀ (2 * r), ‖rescaleVel lam u (x, t)‖ ^ 2) =
      lam⁻¹ * ∫ y in euclidBall (lam • x₀) (2 * (lam * r)), ‖u (y, lam ^ 2 * t)‖ ^ 2 by
      rw [h2r, hint_pow 2 (2 * r)]; field_simp [hlam.ne'],
    hint2_G, l4_gagliardo_rhs_scale B r lam _ _ hlam hr]
  exact mul_le_mul_of_nonneg_left hbound' hlam.le

/-- Quantitative local scaled-energy conclusion of Seregin and Zhou for a given bound $M_0$ and
constant $c$. -/
def SereginZhouScaledEnergyClause (M₀ c : ℝ) : Prop :=
  ∀ (t₁ t₂ B : ℝ) (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
    IsSuitableWeakSolutionOn Set.univ t₁ t₂ u π → HasLocalL4GagliardoBoundOn t₁ t₂ B u →
    ∀ z₀ : Spacetime3, t₁ ≤ z₀.2 - 1 → z₀.2 ≤ t₂ →
      scaledL3VelC u z₀ 1 + scaledPressureD π z₀ 1 ≤ M₀ →
      ∀ {r₀ r : ℝ}, 0 < r₀ → r₀ ≤ 1 / 2 → 0 < r → r < r₀ →
        HasSliceL2BoundOn u z₀ r ∧ scaledEnergyA u z₀ r + scaledL3VelC u z₀ r +
          scaledPressureD π z₀ r + scaledDirichletE u z₀ r ≤ c * (r₀ ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6)

lemma sereginZhouScaledEnergyClause_def (M₀ c : ℝ) : SereginZhouScaledEnergyClause M₀ c =
    (∀ (t₁ t₂ B : ℝ) (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
      IsSuitableWeakSolutionOn Set.univ t₁ t₂ u π → HasLocalL4GagliardoBoundOn t₁ t₂ B u →
      ∀ z₀ : Spacetime3, t₁ ≤ z₀.2 - 1 → z₀.2 ≤ t₂ →
        scaledL3VelC u z₀ 1 + scaledPressureD π z₀ 1 ≤ M₀ →
        ∀ {r₀ r : ℝ}, 0 < r₀ → r₀ ≤ 1 / 2 → 0 < r → r < r₀ →
          HasSliceL2BoundOn u z₀ r ∧ scaledEnergyA u z₀ r + scaledL3VelC u z₀ r +
            scaledPressureD π z₀ r + scaledDirichletE u z₀ r ≤
              c * (r₀ ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6)) := rfl

@[grind =] lemma sereginZhouScaledEnergyClause_iff {M₀ c : ℝ} :
    SereginZhouScaledEnergyClause M₀ c ↔
      ∀ (t₁ t₂ B : ℝ) (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
        IsSuitableWeakSolutionOn Set.univ t₁ t₂ u π → HasLocalL4GagliardoBoundOn t₁ t₂ B u →
        ∀ z₀ : Spacetime3, t₁ ≤ z₀.2 - 1 → z₀.2 ≤ t₂ →
          scaledL3VelC u z₀ 1 + scaledPressureD π z₀ 1 ≤ M₀ →
          ∀ {r₀ r : ℝ}, 0 < r₀ → r₀ ≤ 1 / 2 → 0 < r → r < r₀ →
            HasSliceL2BoundOn u z₀ r ∧ scaledEnergyA u z₀ r + scaledL3VelC u z₀ r +
              scaledPressureD π z₀ r + scaledDirichletE u z₀ r ≤
                c * (r₀ ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6) := Iff.rfl

/-- Canonical Seregin–Zhou local scaled energy bound at unit reference cylinder scale:
for every $M_0 \ge 0$, there exists $c > 0$ such that for any suitable weak solution $(u, \pi)$ on
$\mathbb{R}^3 \times (t_1, t_2)$ satisfying `HasLocalL4GagliardoBoundOn t₁ t₂ B u`, any
$z_0 = (x_0, t_0)$ with $t_1 \le t_0 - 1$, $t_0 \le t_2$, and $C(u; z_0, 1) + D(\pi; z_0, 1)
\le M_0$, and any $0 < r < r_0 \le 1/2$, one has `HasSliceL2BoundOn u z₀ r` and
$A(u; z_0, r) + C(u; z_0, r) + D(\pi; z_0, r) + E(u; z_0, r) \le c (r_0^{1/2} + B^2 + B^6)$. -/
def SereginZhouScaledEnergyBound : Prop :=
  ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ c : ℝ, 0 < c ∧ SereginZhouScaledEnergyClause M₀ c

lemma sereginZhouScaledEnergyBound_def : SereginZhouScaledEnergyBound =
    (∀ M₀ : ℝ, 0 ≤ M₀ → ∃ c : ℝ, 0 < c ∧ SereginZhouScaledEnergyClause M₀ c) := rfl

@[simp, grind =] lemma sereginZhouScaledEnergyBound_iff : SereginZhouScaledEnergyBound ↔
    ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ c : ℝ, 0 < c ∧ SereginZhouScaledEnergyClause M₀ c := Iff.rfl

/-- Unconditional rescaling of `SereginZhouScaledEnergyBound` to any reference radius
$\rho_0 > 0$ with $t_1 \le t_0 - \rho_0^2$, $t_0 \le t_2$, and $0 < r < r_0 \le \rho_0 / 2$. -/
theorem SereginZhouScaledEnergyBound.apply_ref_radius (hSZ : SereginZhouScaledEnergyBound)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (t₁ t₂ B : ℝ) (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ),
        IsSuitableWeakSolutionOn Set.univ t₁ t₂ u π → HasLocalL4GagliardoBoundOn t₁ t₂ B u →
        ∀ (z₀ : Spacetime3) {ρ₀ : ℝ}, 0 < ρ₀ → t₁ ≤ z₀.2 - ρ₀ ^ 2 → z₀.2 ≤ t₂ →
          scaledL3VelC u z₀ ρ₀ + scaledPressureD π z₀ ρ₀ ≤ M₀ →
          ∀ {r₀ r : ℝ}, 0 < r₀ → r₀ ≤ ρ₀ / 2 → 0 < r → r < r₀ →
            HasSliceL2BoundOn u z₀ r ∧ scaledEnergyA u z₀ r + scaledL3VelC u z₀ r +
              scaledPressureD π z₀ r + scaledDirichletE u z₀ r ≤
                c * ((r₀ / ρ₀) ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6) := by
  obtain ⟨c, hc_pos, hc⟩ := sereginZhouScaledEnergyBound_iff.mp hSZ M₀ hM₀
  refine ⟨c, hc_pos, fun t₁ t₂ B u π hsw hB z₀ {ρ₀} hρ₀ ht₁ ht₂ hCD {r₀ r} hr₀ hr₀_le hr hrr₀ ↦ ?_⟩
  have hρ₀2 : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀
  have hsw_sc : IsSuitableWeakSolutionOn Set.univ ((ρ₀ ^ 2)⁻¹ * t₁) ((ρ₀ ^ 2)⁻¹ * t₂)
      (rescaleVel ρ₀ u) (rescalePress ρ₀ π) := by simpa using hsw.rescale hρ₀
  let w₀ : Spacetime3 := parabolicPointScale ρ₀⁻¹ z₀
  have hw₀_scale : parabolicPointScale ρ₀ w₀ = z₀ := by
    ext <;> simp [w₀, parabolicPointScale_def, hρ₀.ne']
  have hw₀_t1 : (ρ₀ ^ 2)⁻¹ * t₁ ≤ w₀.2 - 1 := by
    rw [snd_parabolicPointScale, inv_pow]
    have hm := mul_le_mul_of_nonneg_left ht₁ (inv_pos.mpr hρ₀2).le
    have hrhs : (ρ₀ ^ 2)⁻¹ * (z₀.2 - ρ₀ ^ 2) = (ρ₀ ^ 2)⁻¹ * z₀.2 - 1 := by field_simp [hρ₀2.ne']
    linarith
  have hw₀_t2 : w₀.2 ≤ (ρ₀ ^ 2)⁻¹ * t₂ := by
    rw [snd_parabolicPointScale, inv_pow]
    exact mul_le_mul_of_nonneg_left ht₂ (inv_pos.mpr hρ₀2).le
  have hCD_sc : scaledL3VelC (rescaleVel ρ₀ u) w₀ 1 +
      scaledPressureD (rescalePress ρ₀ π) w₀ 1 ≤ M₀ := by
    rw [scaledL3VelC_rescaleVel hρ₀, scaledPressureD_rescalePress hρ₀, hw₀_scale, mul_one]
    exact hCD
  have hres := sereginZhouScaledEnergyClause_iff.mp hc
    ((ρ₀ ^ 2)⁻¹ * t₁) ((ρ₀ ^ 2)⁻¹ * t₂) B (rescaleVel ρ₀ u) (rescalePress ρ₀ π)
    hsw_sc (hB.rescale hρ₀) w₀ hw₀_t1 hw₀_t2 hCD_sc (r₀ := r₀ / ρ₀) (r := r / ρ₀)
    (div_pos hr₀ hρ₀) (by rw [div_le_iff₀ hρ₀]; linarith)
    (div_pos hr hρ₀) (div_lt_div_of_pos_right hrr₀ hρ₀)
  rwa [hasSliceL2BoundOn_rescaleVel_iff hρ₀, scaledEnergyA_rescaleVel hρ₀,
    scaledL3VelC_rescaleVel hρ₀, scaledPressureD_rescalePress hρ₀,
    scaledDirichletE_rescaleVel hρ₀, hw₀_scale, mul_div_cancel₀ r hρ₀.ne'] at hres

/-- Slab specialization of `SereginZhouScaledEnergyBound` on $\mathbb{R}^3 \times (0, T)$: for any
$z_0 = (x_0, t_0) \in \mathbb{R}^3 \times (0, T]$, setting $\rho_0 = \min(1, \sqrt{t_0}) > 0$ gives
a uniform bound for all $0 < r < r_0 \le \frac{1}{2}\min(1, t_0)$ controlled by
$C(u; z_0, \rho_0) + D(\pi; z_0, \rho_0)$ and $B$. -/
theorem SereginZhouScaledEnergyBound.slab_bound (hSZ : SereginZhouScaledEnergyBound)
    {T B : ℝ} {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T u π)
    (hB : HasLocalL4GagliardoBoundOn 0 T B u)
    {z₀ : Spacetime3} (ht₀_pos : 0 < z₀.2) (ht₀_le : z₀.2 ≤ T) :
    let ρ₀ := min 1 (√z₀.2)
    ∃ c : ℝ, 0 < c ∧
      ∀ {r₀ r : ℝ}, 0 < r₀ → r₀ ≤ min 1 z₀.2 / 2 → 0 < r → r < r₀ →
        HasSliceL2BoundOn u z₀ r ∧ scaledEnergyA u z₀ r + scaledL3VelC u z₀ r +
          scaledPressureD π z₀ r + scaledDirichletE u z₀ r ≤
            c * ((r₀ / ρ₀) ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6) := by
  intro ρ₀
  have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr ht₀_pos)
  obtain ⟨c, hc_pos, hc_ref⟩ := hSZ.apply_ref_radius
    (le_max_right (scaledL3VelC u z₀ ρ₀ + scaledPressureD π z₀ ρ₀) 0)
  refine ⟨c, hc_pos, fun {r₀ r} hr₀ hr₀_le hr hrr₀ ↦ ?_⟩
  have ht1_cond : 0 ≤ z₀.2 - ρ₀ ^ 2 := by
    have hsq : ρ₀ ^ 2 ≤ z₀.2 :=
      (pow_le_pow_left₀ hρ₀_pos.le (min_le_right 1 _) 2).trans_eq (Real.sq_sqrt ht₀_pos.le)
    linarith
  have hmin_le : min 1 z₀.2 ≤ ρ₀ := by
    rcases le_total 1 z₀.2 with h1 | h1
    · rw [min_eq_left h1]; exact le_min le_rfl (Real.one_le_sqrt.mpr h1)
    · rw [min_eq_right h1]
      refine le_min h1 ?_
      calc z₀.2 = √z₀.2 * √z₀.2 := (Real.mul_self_sqrt ht₀_pos.le).symm
        _ ≤ 1 * √z₀.2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg _)
        _ = √z₀.2 := one_mul _
  exact hc_ref 0 T B u π hsw hB z₀ hρ₀_pos ht1_cond ht₀_le (le_max_left _ 0) hr₀
    (hr₀_le.trans (div_le_div_of_nonneg_right hmin_le zero_le_two)) hr hrr₀

/-- Uniform origin-neighborhood scaled energy bound on $\mathbb{R}^3 \times (-1, 0)$: for any
suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (-1, 0)$ satisfying
`HasLocalL4GagliardoBoundOn (-1) 0 B u`, there exists $C_0 > 0$ such that for all
$z_0 \in B_{1/2}(0) \times [-1/4, 0]$ and all $0 < r < 1/4$, `HasSliceL2BoundOn u z₀ r` and
$A(u; z_0, r) + C(u; z_0, r) + D(\pi; z_0, r) + E(u; z_0, r) \le C_0$. -/
theorem SereginZhouScaledEnergyBound.unit_slab_origin_nhd (hSZ : SereginZhouScaledEnergyBound)
    {B : ℝ} {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ z₀ : Spacetime3, z₀.1 ∈ unitBall (1 / 2) → -(1 / 4 : ℝ) ≤ z₀.2 → z₀.2 ≤ 0 →
        ∀ r : ℝ, 0 < r → r < 1 / 4 →
          HasSliceL2BoundOn u z₀ r ∧ scaledEnergyA u z₀ r + scaledL3VelC u z₀ r +
            scaledPressureD π z₀ r + scaledDirichletE u z₀ r ≤ C₀ := by
  let M₀ : ℝ := 4 * (scaledL3VelCOrigin u 1 + scaledPressureDOrigin π 1)
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (by norm_num) (add_nonneg
    (by rw [scaledL3VelCOrigin_apply]; exact scaledL3VelC_nonneg_aux u (0, 0) 1)
    (by rw [scaledPressureDOrigin_apply]; exact scaledPressureD_nonneg_aux π (0, 0) 1))
  obtain ⟨c, hc_pos, hc_ref⟩ := hSZ.apply_ref_radius hM₀_nn
  let C₀ : ℝ := c * (((1 / 4 : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6)
  refine ⟨C₀, by dsimp [C₀]; positivity, fun z₀ hx₀ ht_low ht_high r hr hr4 ↦ ?_⟩
  have hsub : parabolicCyl z₀ (1 / 2) ⊆ unitParabolicCyl 1 :=
    parabolicCyl_subset_unitParabolicCyl_one hx₀ ht_low ht_high (by norm_num) le_rfl
  obtain ⟨_, _, hu_m, _, hπ_int, _, _, _, E₀, G, hE₀, hslice, _, hG_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hQ1_sub : unitParabolicCyl 1 ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 := fun z hz ↦ by
    rw [mem_unitParabolicCyl_iff] at hz; exact ⟨mem_univ _, by linarith [hz.2.1], hz.2.2⟩
  have hI : Set.Ioo ((0 : ℝ) - 1 ^ 2) 0 = Set.Ioo (-1 : ℝ) 0 := by norm_num
  have hbdd_Q1 : HasSliceL2BoundOn u (0, 0) 1 := hasSliceL2BoundOn_iff.mpr ⟨E₀, hE₀, by
    rw [hI]; exact hslice.mono fun t ⟨hlp, hle, _⟩ ↦
      ⟨hlp.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl),
        (setIntegral_mono_set hlp.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (subset_univ _).eventuallySubset).trans hle⟩⟩
  have hu_m_Q1 : AEStronglyMeasurable u (volume.restrict (parabolicCyl (0, 0) 1)) := by
    rw [← unitParabolicCyl_def]; exact hu_m.mono_measure (Measure.restrict_mono hQ1_sub le_rfl)
  have hu_3_Q1 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl 1) volume := by
    rw [unitParabolicCyl_def]
    exact integrableOn_norm_pow_three_of_ten_div_three hu_m_Q1
      (integrableOn_parabolicCyl_norm_rpow_ten_div_three zero_lt_one hu_m_Q1 hbdd_Q1
        (by rw [← unitParabolicCyl_def]; exact hG_int.mono_set hQ1_sub)
        (by rw [hI]; exact hslice.mono fun t ⟨_, _, hw⟩ ↦ hw.mono (subset_univ _)))
  have hC_le : scaledL3VelC u z₀ (1 / 2) ≤ 4 * scaledL3VelCOrigin u 1 := by
    rw [scaledL3VelC_apply, scaledL3VelCOrigin_apply, scaledL3VelC_apply, ← unitParabolicCyl_def]
    linarith [setIntegral_mono_set hu_3_Q1
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3) hsub.eventuallySubset]
  have hD_le : scaledPressureD π z₀ (1 / 2) ≤ 4 * scaledPressureDOrigin π 1 := by
    rw [scaledPressureD_apply, scaledPressureDOrigin_apply, scaledPressureD_apply,
      ← unitParabolicCyl_def]
    linarith [setIntegral_mono_set (hπ_int.mono_set hQ1_sub)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset]
  exact hc_ref (-1) 0 B u π hsw hB z₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num; linarith)
    ht_high (by dsimp only [M₀]; linarith [hC_le, hD_le])
    (r₀ := 1 / 4) (by norm_num) (by norm_num) hr hr4

end SereginZhouScaledEnergy

/-! ### Invading-slab Stokes compactness and strong $L^3$ extraction -/

section ESSInvadingCompactness

/-- Invading-slab compactness clause for a sequence $(T_k, u_k, \pi_k)$ of locally suitable weak
solutions on $\mathbb{R}^3 \times (-T_k, 0)$. -/
def ESSInvadingStokesCompactnessClause (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3)
    (π : ℕ → Spacetime3 → ℝ) : Prop :=
  (∀ k, 0 < T k) → Tendsto T atTop atTop →
  (∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k)) →
  (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
      scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) →
  ∃ (φ : ℕ → ℕ) (v : Spacetime3 → Vec3) (π' : Spacetime3 → ℝ),
    StrictMono φ ∧ IsAncientSuitableWeakSolution v π' ∧
    (∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (-(a ^ 2)) 0,
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume ∧
        (∫ x in unitBall a, ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) < ε) ∧
    (∀ a : ℝ, 0 < a → ∀ ψ : Spacetime3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ unitParabolicCyl a →
      Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, π (φ k) z * ψ z) atTop
        (𝓝 (∫ z in unitParabolicCyl a, π' z * ψ z))) ∧
    (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∀ M : ℝ, 0 ≤ M →
      (∀ᶠ k in atTop, HasSliceL2BoundOn (u (φ k)) z₀ a ∧ scaledEnergyA (u (φ k)) z₀ a +
        scaledL3VelC (u (φ k)) z₀ a + scaledPressureD (π (φ k)) z₀ a +
          scaledDirichletE (u (φ k)) z₀ a ≤ M) →
      HasSliceL2BoundOn v z₀ a ∧ scaledEnergyA v z₀ a + scaledL3VelC v z₀ a +
        scaledPressureD π' z₀ a + scaledDirichletE v z₀ a ≤ M)

lemma essInvadingStokesCompactnessClause_def (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3)
    (π : ℕ → Spacetime3 → ℝ) : ESSInvadingStokesCompactnessClause T u π =
      ((∀ k, 0 < T k) → Tendsto T atTop atTop →
      (∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k)) →
      (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
        ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
          scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) →
      ∃ (φ : ℕ → ℕ) (v : Spacetime3 → Vec3) (π' : Spacetime3 → ℝ),
        StrictMono φ ∧ IsAncientSuitableWeakSolution v π' ∧
        (∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (-(a ^ 2)) 0,
          IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume ∧
            (∫ x in unitBall a, ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) < ε) ∧
        (∀ a : ℝ, 0 < a → ∀ ψ : Spacetime3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ unitParabolicCyl a →
          Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, π (φ k) z * ψ z) atTop
            (𝓝 (∫ z in unitParabolicCyl a, π' z * ψ z))) ∧
        (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∀ M : ℝ, 0 ≤ M →
          (∀ᶠ k in atTop, HasSliceL2BoundOn (u (φ k)) z₀ a ∧ scaledEnergyA (u (φ k)) z₀ a +
            scaledL3VelC (u (φ k)) z₀ a + scaledPressureD (π (φ k)) z₀ a +
              scaledDirichletE (u (φ k)) z₀ a ≤ M) →
          HasSliceL2BoundOn v z₀ a ∧ scaledEnergyA v z₀ a + scaledL3VelC v z₀ a +
            scaledPressureD π' z₀ a + scaledDirichletE v z₀ a ≤ M)) := rfl

@[grind =] lemma essInvadingStokesCompactnessClause_iff {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3}
    {π : ℕ → Spacetime3 → ℝ} : ESSInvadingStokesCompactnessClause T u π ↔
      ((∀ k, 0 < T k) → Tendsto T atTop atTop →
      (∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k)) →
      (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
        ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
          scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) →
      ∃ (φ : ℕ → ℕ) (v : Spacetime3 → Vec3) (π' : Spacetime3 → ℝ),
        StrictMono φ ∧ IsAncientSuitableWeakSolution v π' ∧
        (∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (-(a ^ 2)) 0,
          IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume ∧
            (∫ x in unitBall a, ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) < ε) ∧
        (∀ a : ℝ, 0 < a → ∀ ψ : Spacetime3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ unitParabolicCyl a →
          Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, π (φ k) z * ψ z) atTop
            (𝓝 (∫ z in unitParabolicCyl a, π' z * ψ z))) ∧
        (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∀ M : ℝ, 0 ≤ M →
          (∀ᶠ k in atTop, HasSliceL2BoundOn (u (φ k)) z₀ a ∧ scaledEnergyA (u (φ k)) z₀ a +
            scaledL3VelC (u (φ k)) z₀ a + scaledPressureD (π (φ k)) z₀ a +
              scaledDirichletE (u (φ k)) z₀ a ≤ M) →
          HasSliceL2BoundOn v z₀ a ∧ scaledEnergyA v z₀ a + scaledL3VelC v z₀ a +
            scaledPressureD π' z₀ a + scaledDirichletE v z₀ a ≤ M)) := Iff.rfl

/-- Canonical Escauriaza–Seregin–Šverák invading-slab compactness statement for suitable weak
solutions: given $T_k > 0$ with $T_k \to +\infty$ and locally suitable weak solutions
$(u_k, \pi_k)$ on $\mathbb{R}^3 \times (-T_k, 0)$ whose local scaled functionals $A, C, D, E$ are
eventually bounded at every backward parabolic cylinder $Q(z_0, a)$ ($z_0.2 \le 0$, $a > 0$), there
exist a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and an ancient
suitable weak solution $(v, \pi')$ on $\mathbb{R}^3 \times (-\infty, 0]$ such that $u_{\varphi(k)}
\to v$ uniformly on $[-a^2, 0]$ in $L^{9/8}(B_a)$, $\pi_{\varphi(k)} \rightharpoonup \pi'$
distributionally on $Q_a$, and every eventual upper bound on $A + C + D + E$ transfers to
$(v, \pi')$. -/
def ESSInvadingStokesCompactness : Prop :=
  ∀ (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3) (π : ℕ → Spacetime3 → ℝ),
    ESSInvadingStokesCompactnessClause T u π

lemma essInvadingStokesCompactness_def : ESSInvadingStokesCompactness =
    (∀ (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3) (π : ℕ → Spacetime3 → ℝ),
      ESSInvadingStokesCompactnessClause T u π) := rfl

@[simp, grind =] lemma essInvadingStokesCompactness_iff : ESSInvadingStokesCompactness ↔
    ∀ (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3) (π : ℕ → Spacetime3 → ℝ),
      ESSInvadingStokesCompactnessClause T u π := Iff.rfl

/-- Unconditional slice $L^1(B_a)$ convergence at every $t \in [-a^2, 0]$ (including $t = 0$) from
uniform-in-$t$ $L^{9/8}(B_a)$ convergence via Hölder's inequality on balls. -/
theorem tendsto_setIntegral_ball_norm_sub_of_uniform_l98
    {w : ℕ → Spacetime3 → Vec3} {v : Spacetime3 → Vec3} {a t : ℝ}
    (ha : 0 < a) (ht : t ∈ Set.Icc (-(a ^ 2)) 0)
    (hl98 : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ s ∈ Set.Icc (-(a ^ 2)) 0,
      IntegrableOn (fun x ↦ ‖w k (x, s) - v (x, s)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume ∧
        (∫ x in unitBall a, ‖w k (x, s) - v (x, s)‖ ^ (9 / 8 : ℝ)) < ε) :
    Tendsto (fun k ↦ ∫ x in unitBall a, ‖w k (x, t) - v (x, t)‖) atTop (𝓝 0) := by
  let C_b : ℝ := volume.real (Metric.ball (0 : Vec3) a) ^ (1 - 1 / (9 / 8 : ℝ))
  have hm_uB : MeasurableSet (unitBall a) := by
    rw [unitBall_def]; exact (isOpen_euclidBall _ _).measurableSet
  have hl98_t : Tendsto (fun k ↦ ∫ x in unitBall a, ‖w k (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ))
      atTop (𝓝 0) := Metric.tendsto_nhds.mpr fun ε hε ↦ (hl98 ε hε).mono fun k hk ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hm_uB
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]; exact (hk t ht).2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    setIntegral_nonneg hm_uB fun _ _ ↦ norm_nonneg _) ?_ (by
    rw [show (0 : ℝ) = C_b * (0 : ℝ) ^ (1 / (9 / 8 : ℝ)) by norm_num]
    exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / (9 / 8))).continuousAt
      |>.tendsto.comp hl98_t).const_mul C_b)
  refine (hl98 1 zero_lt_one).mono fun k hk ↦ ?_
  let g : Vec3 → Vec3 := fun x ↦ ‖w k (x, t) - v (x, t)‖ • EuclideanSpace.single (0 : Fin 3) 1
  have hg_norm : ∀ x, ‖g x‖ = ‖w k (x, t) - v (x, t)‖ := fun _ ↦ by
    simp [g, norm_smul, PiLp.norm_single]
  have hint_98 : IntegrableOn (fun x ↦ ‖g x‖ ^ (9 / 8 : ℝ)) (Metric.ball (0 : Vec3) a) volume := by
    simpa only [unitBall_def, euclidBall_def, hg_norm] using (hk t ht).1
  have hg_m : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : Vec3) a)) :=
    (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 9)).comp_aestronglyMeasurable
      hint_98.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ by
        dsimp [Function.comp_def]; rw [hg_norm, ← Real.rpow_mul (norm_nonneg _)]; norm_num)).smul
      aestronglyMeasurable_const
  simpa only [unitBall_def, euclidBall_def, hg_norm, C_b, Function.comp_apply] using
    (setIntegral_ball_norm_le_rpow ha (by norm_num : (1 : ℝ) ≤ 9 / 8) hg_m hint_98).2

private lemma strong_l3_and_coord_tendsto_of_invading
    {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    {φ : ℕ → ℕ} {v : Spacetime3 → Vec3} {π' : Spacetime3 → ℝ} {M a : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hT_top : Tendsto T atTop atTop) (hφ_mono : StrictMono φ)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hv_anc : IsAncientSuitableWeakSolution v π') (hv_bdd : HasSliceL2BoundOn v (0, 0) a)
    (hbdd_sub : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (φ k)) (0, 0) a ∧
      scaledEnergyA (u (φ k)) (0, 0) a + scaledL3VelC (u (φ k)) (0, 0) a +
        scaledPressureD (π (φ k)) (0, 0) a + scaledDirichletE (u (φ k)) (0, 0) a ≤ M)
    (hl98_a : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (-(a ^ 2)) 0,
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume ∧
        (∫ x in unitBall a, ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) < ε) :
    Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, ‖u (φ k) z - v z‖ ^ 3) atTop (𝓝 0) ∧
      ∀ i : Fin 3, Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, |u (φ k) z i| ^ 3) atTop
        (𝓝 (∫ z in unitParabolicCyl a, |v z i| ^ 3)) := by
  classical
  obtain ⟨_, _, hv_m, _, _, _, _, _, _, Gv, _, hv_slice, _, hGv_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp
      (isAncientSuitableWeakSolution_iff.mp hv_anc (a ^ 2) (sq_pos_of_pos ha) a ha)
  have hQ_eq : unitBall a ×ˢ Set.Ioo (-(a ^ 2)) 0 = parabolicCyl (0, 0) a := by
    rw [parabolicCyl_def, unitBall_def, euclidBall_def]; simp
  have hI_eq : Set.Ioo ((0 : ℝ) - a ^ 2) 0 = Set.Ioo (-(a ^ 2)) 0 := by ring_nf
  have hv_103 : IntegrableOn (fun z ↦ ‖v z‖ ^ (10 / 3 : ℝ)) (parabolicCyl (0, 0) a) volume :=
    integrableOn_parabolicCyl_norm_rpow_ten_div_three ha (hQ_eq ▸ hv_m) hv_bdd (hQ_eq ▸ hGv_int)
      (by rw [hI_eq]; exact hv_slice.mono fun t ht ↦ by rw [← unitBall_def]; exact ht.2.2)
  have hT_ev : ∀ᶠ n in atTop, a ^ 2 < T n :=
    (tendsto_atTop.mp hT_top (a ^ 2 + 1)).mono fun _ hn ↦ by linarith
  have hTk_gt : ∀ᶠ k in atTop, a ^ 2 < T (φ k) := hφ_mono.tendsto_atTop.eventually hT_ev
  let w : ℕ → Spacetime3 → Vec3 := fun k ↦ if a ^ 2 < T (φ k) then u (φ k) else v
  have hw_ev_eq : ∀ᶠ k in atTop, w k = u (φ k) := hTk_gt.mono fun k hk ↦ by simp [w, hk]
  have hsw_restrict : ∀ k, a ^ 2 < T (φ k) →
      IsSuitableWeakSolutionOn (unitBall a) (-(a ^ 2)) 0 (u (φ k)) (π (φ k)) := fun k hk ↦
    ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (φ k))).2 a ha).mono
      (by rw [unitBall_def]; exact isOpen_euclidBall _ _) Subset.rfl
      (by nlinarith [sq_pos_of_pos ha]) (by linarith) le_rfl
  have hw_meas : ∀ k, AEStronglyMeasurable (w k) (volume.restrict (parabolicCyl (0, 0) a)) := by
    intro k; dsimp [w]; split_ifs with hk
    · exact hQ_eq ▸ (isSuitableWeakSolutionOn_iff.mp (hsw_restrict k hk)).2.2.1
    · exact hQ_eq ▸ hv_m
  let K₁₀ : ℝ := ballH1L6Const * (a ^ (5 / 3 : ℝ)) * (M ^ (2 / 3 : ℝ)) * (M + M)
  have hw_103 : ∀ᶠ k in atTop,
      IntegrableOn (fun z ↦ ‖w k z‖ ^ (10 / 3 : ℝ)) (parabolicCyl (0, 0) a) volume ∧
        (∫ z in parabolicCyl (0, 0) a, ‖w k z‖ ^ (10 / 3 : ℝ)) ≤ K₁₀ := by
    refine (hTk_gt.and hbdd_sub).mono fun k ⟨hkT, ⟨hbddA_k, hsum_k⟩⟩ ↦ ?_
    rw [show w k = u (φ k) by simp [w, hkT]]
    obtain ⟨_, _, huk_m, _, _, _, _, _, _, Gk, _, huk_slice, _, hGk_int, _, _⟩ :=
      isSuitableWeakSolutionOn_iff.mp (hsw_restrict k hkT)
    have hwk_grad : ∀ᵐ t ∂volume.restrict (Set.Ioo ((0 : ℝ) - a ^ 2) 0),
        HasWeakVelGradOn (euclidBall 0 a) (fun x ↦ u (φ k) (x, t)) (fun x ↦ Gk (x, t)) := by
      rw [hI_eq]; exact huk_slice.mono fun t ht ↦ by rw [← unitBall_def]; exact ht.2.2
    refine ⟨integrableOn_parabolicCyl_norm_rpow_ten_div_three ha (hQ_eq ▸ huk_m) hbddA_k
      (hQ_eq ▸ hGk_int) hwk_grad, ?_⟩
    have hA_nn := scaledEnergyA_nonneg (u (φ k)) (0, 0) ha.le
    have hC_nn := scaledL3VelC_nonneg_aux (u (φ k)) (0, 0) a
    have hD_nn := scaledPressureD_nonneg_aux (π (φ k)) (0, 0) a
    have hE_nn := scaledDirichletE_nonneg_aux (u (φ k)) (0, 0) ha.le
    exact (setIntegral_parabolicCyl_norm_rpow_ten_div_three_le ha (hQ_eq ▸ huk_m) hbddA_k
      (hQ_eq ▸ hGk_int) hwk_grad).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn (by linarith) (by norm_num))
        (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg ha.le _)))
      (add_le_add (by linarith) (by linarith)) (add_nonneg hE_nn hA_nn)
      (mul_nonneg (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg hM _)))
  have hl3_w := tendsto_setIntegral_parabolicCyl_norm_pow_three_of_uniform_l98 ha hw_meas
    (hQ_eq ▸ hv_m) hw_103 hv_103 fun ε hε ↦
      ((hl98_a ε hε).and hw_ev_eq).mono fun k ⟨hk, hweq⟩ t ht ↦ by
        rw [hweq, ← unitBall_def]; exact hk t ⟨by linarith [ht.1], ht.2.le⟩
  rw [unitParabolicCyl_def]
  exact ⟨hl3_w.congr' (hw_ev_eq.mono fun k hweq ↦ by rw [hweq]), fun i ↦
    (tendsto_setIntegral_parabolicCyl_abs_coord_pow_three hw_meas (hQ_eq ▸ hv_m)
      (hw_103.mono fun k hk ↦ integrableOn_norm_pow_three_of_ten_div_three (hw_meas k) hk.1)
      (integrableOn_norm_pow_three_of_ten_div_three (hQ_eq ▸ hv_m) hv_103) hl3_w i).congr'
      (hw_ev_eq.mono fun k hweq ↦ by rw [hweq])⟩

/-- Combined invading-slab extraction with unconditionally proved strong $L^3(Q_a)$, coordinatewise
cube-integral convergence, and terminal-slice $L^1(B_a)$ convergence under a uniform scaled-energy
bound $M \ge 0$. -/
theorem ESSInvadingStokesCompactness.extract_with_strong_l3
    (hESS : ESSInvadingStokesCompactness)
    {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ} {M : ℝ}
    (hT_pos : ∀ k, 0 < T k) (hT_top : Tendsto T atTop atTop) (hM : 0 ≤ M)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
      HasSliceL2BoundOn (u k) z₀ a ∧
        scaledEnergyA (u k) z₀ a + scaledL3VelC (u k) z₀ a +
          scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : Spacetime3 → Vec3) (π' : Spacetime3 → ℝ),
      StrictMono φ ∧ IsAncientSuitableWeakSolution v π' ∧
      (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a →
        HasSliceL2BoundOn v z₀ a ∧
          scaledEnergyA v z₀ a + scaledL3VelC v z₀ a +
            scaledPressureD π' z₀ a + scaledDirichletE v z₀ a ≤ M) ∧
      (∀ a : ℝ, 0 < a →
        Tendsto (fun k ↦ ∫ x in unitBall a, ‖u (φ k) (x, 0) - v (x, 0)‖) atTop (𝓝 0)) ∧
      (∀ a : ℝ, 0 < a →
        Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, ‖u (φ k) z - v z‖ ^ 3) atTop (𝓝 0)) ∧
      (∀ a : ℝ, 0 < a → ∀ i : Fin 3,
        Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, |u (φ k) z i| ^ 3) atTop
          (𝓝 (∫ z in unitParabolicCyl a, |v z i| ^ 3))) := by
  obtain ⟨φ, v, π', hφ_mono, hv_anc, hl98, _, hlsc⟩ :=
    essInvadingStokesCompactnessClause_iff.mp (essInvadingStokesCompactness_iff.mp hESS T u π)
      hT_pos hT_top hsw fun z₀ hz₀ a ha ↦ ⟨M, hM, hbdd z₀ hz₀ a ha⟩
  have hv_bdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a →
      HasSliceL2BoundOn v z₀ a ∧
        scaledEnergyA v z₀ a + scaledL3VelC v z₀ a +
          scaledPressureD π' z₀ a + scaledDirichletE v z₀ a ≤ M :=
    fun z₀ hz₀ a ha ↦ hlsc z₀ hz₀ a ha M hM (hφ_mono.tendsto_atTop.eventually (hbdd z₀ hz₀ a ha))
  have hstrong := fun a ha ↦ strong_l3_and_coord_tendsto_of_invading ha hM hT_top hφ_mono hsw
    hv_anc (hv_bdd (0, 0) le_rfl a ha).1
    (hφ_mono.tendsto_atTop.eventually (hbdd (0, 0) le_rfl a ha)) (hl98 a ha)
  exact ⟨φ, v, π', hφ_mono, hv_anc, hv_bdd,
    fun a ha ↦ tendsto_setIntegral_ball_norm_sub_of_uniform_l98 ha
      ⟨by nlinarith [sq_pos_of_pos ha], le_rfl⟩ (hl98 a ha),
    fun a ha ↦ (hstrong a ha).1, fun a ha i ↦ (hstrong a ha).2 i⟩

end ESSInvadingCompactness

end IncompressibleNavierStokes
