module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Complex.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Impedance Maxwell Hilbert Space

Complex Hilbert energy space for the time-harmonic Maxwell system with impedance boundary
conditions on bounded three-dimensional Gauss--Green domains, including pointwise tangential
trace algebra, tangential boundary $L^2$ space, component projections, closed curl-free subspace,
and explicit unit-ball non-vacuity witnesses.

## Main declarations

* `MeasureTheory.tangentialProj3C`, `MeasureTheory.twistedTangential3C`: pointwise tangential
  projection $\Pi_T v = n \times (v \times n)$ and twisted trace $\gamma_T v = v \times n$ on
  $\mathbb{C}^3$ with unit-normal linearity, orthogonality, idempotence, and isometry laws.
* `MeasureTheory.tangentialBoundaryL2Submodule`,
  `MeasureTheory.isClosed_tangentialBoundaryL2Submodule`,
  `MeasureTheory.instCompleteSpaceTangentialBoundaryL2Submodule`:
  closed tangential boundary Hilbert subspace $\mathbf{L}^2_T(\partial\Omega)$.
* `MeasureTheory.ImpedanceMaxwellAmbient`, `MeasureTheory.impedanceMaxwellSubmodule`,
  `MeasureTheory.isClosed_impedanceMaxwellSubmodule`,
  `MeasureTheory.completeSpace_impedanceMaxwellSubmodule`,
  `MeasureTheory.impedanceMaxwellFieldCLM`, `MeasureTheory.impedanceMaxwellCurlCLM`,
  `MeasureTheory.impedanceMaxwellTraceCLM`, `MeasureTheory.norm_sq_impedanceMaxwell`,
  `MeasureTheory.impedanceMaxwellCurlFreeSubmodule`,
  `MeasureTheory.isClosed_impedanceMaxwellCurlFreeSubmodule`:
  ambient $\ell^2$-product space, graph space $\mathbf{X}_{\mathrm{imp}}(\Omega, D)$,
  closedness, completeness, component projections, and closed curl-free subspace.
* `MeasureTheory.exists_nonzero_curlFree_mem_impedanceMaxwellSubmodule_ball3`,
  `MeasureTheory.not_mem_impedanceMaxwellSubmodule_zero_const_e0_ball3`:
  positive and negative separation witnesses on the unit $3$-ball under standard Lean axioms.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Pointwise Tangential Trace Algebra on `Vec3C` -/

section PointwiseTangentialAlgebra

/-- Pointwise tangential projection $\Pi_T v = n \times (v \times n)$ on $\mathbb{C}^3$ for a
real vector $n \in \mathbb{R}^3$. -/
def tangentialProj3C (n : Euclid3) (v : Vec3C) : Vec3C :=
  crossVec3C (realToVec3C n) (crossVec3C v (realToVec3C n))

/-- Function-level unfolding of `tangentialProj3C`. -/
lemma tangentialProj3C_def (n : Euclid3) :
    tangentialProj3C n = fun v ↦ crossVec3C (realToVec3C n) (crossVec3C v (realToVec3C n)) := by
  rfl

/-- Pointwise evaluation of `tangentialProj3C`. -/
@[simp, grind =] lemma tangentialProj3C_apply (n : Euclid3) (v : Vec3C) :
    tangentialProj3C n v = crossVec3C (realToVec3C n) (crossVec3C v (realToVec3C n)) := by rfl

/-- Pointwise twisted tangential trace $\gamma_T v = v \times n$ on $\mathbb{C}^3$ for a real
vector $n \in \mathbb{R}^3$. -/
def twistedTangential3C (n : Euclid3) (v : Vec3C) : Vec3C :=
  crossVec3C v (realToVec3C n)

/-- Function-level unfolding of `twistedTangential3C`. -/
lemma twistedTangential3C_def (n : Euclid3) :
    twistedTangential3C n = fun v ↦ crossVec3C v (realToVec3C n) := by rfl

/-- Pointwise evaluation of `twistedTangential3C`. -/
@[simp, grind =] lemma twistedTangential3C_apply (n : Euclid3) (v : Vec3C) :
    twistedTangential3C n v = crossVec3C v (realToVec3C n) := by rfl

private lemma realToVec3C_sq_sum_eq_one {n : Euclid3} (hn : ‖n‖ = 1) :
    (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
  have hreal : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = (1 : ℝ) := by
    have hsq : ‖n‖ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    rw [← hsq, hn, one_pow]
  exact_mod_cast hreal

/-- The twisted tangential trace vanishes at zero. -/
lemma twistedTangential3C_zero (n : Euclid3) : twistedTangential3C n 0 = 0 := by
  rw [twistedTangential3C_apply, crossVec3C_zero_left]

/-- Additivity of the twisted tangential trace. -/
lemma twistedTangential3C_add (n : Euclid3) (u v : Vec3C) :
    twistedTangential3C n (u + v) = twistedTangential3C n u + twistedTangential3C n v := by
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, twistedTangential3C_apply,
      PiLp.add_apply, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two] <;> ring

/-- Complex scalar homogeneity of the twisted tangential trace. -/
lemma twistedTangential3C_smul (n : Euclid3) (c : ℂ) (v : Vec3C) :
    twistedTangential3C n (c • v) = c • twistedTangential3C n v := by
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, twistedTangential3C_apply,
      PiLp.smul_apply, smul_eq_mul, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two] <;> ring

/-- The tangential projection vanishes at zero. -/
lemma tangentialProj3C_zero (n : Euclid3) : tangentialProj3C n 0 = 0 := by
  rw [tangentialProj3C_apply, crossVec3C_zero_left, crossVec3C_zero_right]

/-- Additivity of the tangential projection. -/
lemma tangentialProj3C_add (n : Euclid3) (u v : Vec3C) :
    tangentialProj3C n (u + v) = tangentialProj3C n u + tangentialProj3C n v := by
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tangentialProj3C_apply,
      PiLp.add_apply, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two] <;> ring

/-- Complex scalar homogeneity of the tangential projection. -/
lemma tangentialProj3C_smul (n : Euclid3) (c : ℂ) (v : Vec3C) :
    tangentialProj3C n (c • v) = c • tangentialProj3C n v := by
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tangentialProj3C_apply,
      PiLp.smul_apply, smul_eq_mul, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two] <;> ring

/-- The twisted tangential trace is orthogonal to the normal vector. -/
theorem inner_realToVec3C_twistedTangential3C (n : Euclid3) (v : Vec3C) :
    ⟪realToVec3C n, twistedTangential3C n v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [twistedTangential3C_apply, realToVec3C_apply, RCLike.inner_apply,
    Complex.conj_ofReal, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two]
  ring

/-- The tangential projection is orthogonal to the normal vector. -/
theorem inner_realToVec3C_tangentialProj3C (n : Euclid3) (v : Vec3C) :
    ⟪realToVec3C n, tangentialProj3C n v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [tangentialProj3C_apply, realToVec3C_apply, RCLike.inner_apply,
    Complex.conj_ofReal, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two]
  ring

/-- For a unit real normal $n$, the tangential projection equals the orthogonal projection
$v - \langle n, v \rangle_{\mathbb{C}} n$. -/
theorem tangentialProj3C_eq_sub_inner {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    tangentialProj3C n v = v - ⟪realToVec3C n, v⟫_ℂ • realToVec3C n := by
  have h1 := realToVec3C_sq_sum_eq_one hn
  ext j
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tangentialProj3C_apply,
      realToVec3C_apply, RCLike.inner_apply, Complex.conj_ofReal, crossVec3C_apply_zero,
      crossVec3C_apply_one, crossVec3C_apply_two]
  · linear_combination v 0 * h1
  · linear_combination v 1 * h1
  · linear_combination v 2 * h1

/-- Idempotence of the tangential projection for a unit normal. -/
theorem tangentialProj3C_idem {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    tangentialProj3C n (tangentialProj3C n v) = tangentialProj3C n v := by
  rw [tangentialProj3C_eq_sub_inner hn, inner_realToVec3C_tangentialProj3C, zero_smul, sub_zero]

/-- Composing the twisted tangential trace with the tangential projection leaves the twisted
tangential trace unchanged for a unit normal. -/
theorem twistedTangential3C_tangentialProj3C {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    twistedTangential3C n (tangentialProj3C n v) = twistedTangential3C n v := by
  rw [tangentialProj3C_eq_sub_inner hn, sub_eq_add_neg, ← neg_smul, twistedTangential3C_add,
    twistedTangential3C_smul, twistedTangential3C_apply n (realToVec3C n), crossVec3C_self,
    smul_zero, add_zero]

/-- For a unit normal, the tangential projection and twisted tangential trace preserve inner
products identically. -/
theorem inner_tangentialProj3C_eq_inner_twisted {n : Euclid3} (hn : ‖n‖ = 1) (u v : Vec3C) :
    ⟪tangentialProj3C n u, tangentialProj3C n v⟫_ℂ =
      ⟪twistedTangential3C n u, twistedTangential3C n v⟫_ℂ := by
  have h1 := realToVec3C_sq_sum_eq_one hn
  rw [tangentialProj3C_eq_sub_inner hn u, tangentialProj3C_eq_sub_inner hn v,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, twistedTangential3C_apply,
    PiLp.inner_apply, Fin.sum_univ_three, realToVec3C_apply, RCLike.inner_apply,
    Complex.conj_ofReal, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
    map_sub, map_add, map_mul]
  linear_combination
    (-(starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1 + starRingEnd ℂ (u 2) * v 2) +
      (starRingEnd ℂ (u 0) * (n 0 : ℂ) + starRingEnd ℂ (u 1) * (n 1 : ℂ) +
        starRingEnd ℂ (u 2) * (n 2 : ℂ)) *
        ((n 0 : ℂ) * v 0 + (n 1 : ℂ) * v 1 + (n 2 : ℂ) * v 2)) * h1

/-- For a unit normal, the tangential projection and twisted tangential trace have equal norm. -/
theorem norm_tangentialProj3C_eq_norm_twisted {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    ‖tangentialProj3C n v‖ = ‖twistedTangential3C n v‖ := by
  have hsq : ‖tangentialProj3C n v‖ ^ 2 = ‖twistedTangential3C n v‖ ^ 2 := by
    have h := congrArg Complex.re (inner_tangentialProj3C_eq_inner_twisted hn v v)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    simpa [RCLike.ofReal_real_eq_id, ← Complex.ofReal_pow] using h
  nlinarith [norm_nonneg (tangentialProj3C n v), norm_nonneg (twistedTangential3C n v)]

/-- For a unit normal, the tangential projection is non-expansive: $\|\Pi_T v\| \le \|v\|$. -/
theorem norm_tangentialProj3C_le {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    ‖tangentialProj3C n v‖ ≤ ‖v‖ := by
  rw [norm_tangentialProj3C_eq_norm_twisted hn, twistedTangential3C_apply]
  calc ‖crossVec3C v (realToVec3C n)‖
    _ ≤ ‖v‖ * ‖realToVec3C n‖ := norm_crossVec3C_le v (realToVec3C n)
    _ = ‖v‖ := by rw [norm_realToVec3C, hn, mul_one]

end PointwiseTangentialAlgebra

/-! ### 2. Tangential Boundary $L^2$ Hilbert Space -/

section TangentialBoundaryL2

/-- The $\mathbb{C}$-linear subspace $\mathbf{L}^2_T(\partial\Omega)$ of boundary $L^2$ vector
fields almost everywhere orthogonal to `D.outwardNormal`. -/
def tangentialBoundaryL2Submodule (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    Submodule ℂ (Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) where
  carrier := {v | ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
    ⟪realToVec3C (D.outwardNormal x), v x⟫_ℂ = 0}
  zero_mem' := by
    change ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω), _
    filter_upwards [Lp.coeFn_zero Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))] with x hx
    rw [hx, Pi.zero_apply, inner_zero_right]
  add_mem' {u v} hu hv := by
    change ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω), _
    filter_upwards [Lp.coeFn_add u v, hu, hv] with x hadd h1 h2
    rw [hadd, Pi.add_apply, inner_add_right, h1, h2, add_zero]
  smul_mem' c {u} hu := by
    change ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω), _
    filter_upwards [Lp.coeFn_smul c u, hu] with x hsmul h1
    rw [hsmul, Pi.smul_apply, inner_smul_right, h1, mul_zero]

/-- Carrier-set unfolding of `tangentialBoundaryL2Submodule`. -/
lemma tangentialBoundaryL2Submodule_def (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    (tangentialBoundaryL2Submodule Ω D :
        Set (Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))) =
      {v | ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
        ⟪realToVec3C (D.outwardNormal x), v x⟫_ℂ = 0} := by rfl

/-- Membership characterization for `tangentialBoundaryL2Submodule`. -/
@[simp, grind =] lemma mem_tangentialBoundaryL2Submodule_iff {Ω : Set Euclid3}
    {D : GaussGreenBundle 3} {v : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))} :
    v ∈ tangentialBoundaryL2Submodule Ω D ↔
      ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
        ⟪realToVec3C (D.outwardNormal x), v x⟫_ℂ = 0 := by rfl

/-- Norm-closedness of the tangential boundary $L^2$ subspace. -/
theorem isClosed_tangentialBoundaryL2Submodule (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    IsClosed (tangentialBoundaryL2Submodule Ω D :
      Set (Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦ ?_
  obtain ⟨φ, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
      ∀ k, ⟪realToVec3C (D.outwardNormal x), u (φ k) x⟫_ℂ = 0 :=
    ae_all_iff.mpr fun k ↦ mem_tangentialBoundaryL2Submodule_iff.mp (hu (φ k))
  rw [SetLike.mem_coe, mem_tangentialBoundaryL2Submodule_iff]
  filter_upwards [hae, hall] with x hx_lim hx_zero
  have hzero : Tendsto (fun k ↦ ⟪realToVec3C (D.outwardNormal x), u (φ k) x⟫_ℂ) atTop (𝓝 0) := by
    simp [hx_zero]
  exact tendsto_nhds_unique
    ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hx_lim) hzero

/-- Hilbert completeness of the tangential boundary $L^2$ space. -/
instance instCompleteSpaceTangentialBoundaryL2Submodule (Ω : Set Euclid3)
    (D : GaussGreenBundle 3) : CompleteSpace (tangentialBoundaryL2Submodule Ω D) :=
  (isClosed_tangentialBoundaryL2Submodule Ω D).completeSpace_coe

end TangentialBoundaryL2

/-! ### 3. Impedance Maxwell Hilbert Space and Component Accessors -/

section ImpedanceMaxwellSpace

/-- Ambient $\ell^2$-product Hilbert space
$(L^2(\Omega; \mathbb{C}^3) \oplus_2 L^2(\Omega; \mathbb{C}^3)) \oplus_2
L^2(\partial\Omega, \sigma_D; \mathbb{C}^3)$ carrying field, curl, and tangential trace triples
$(u, \nabla \times u, u_T)$. -/
abbrev ImpedanceMaxwellAmbient (Ω : Set Euclid3) (D : GaussGreenBundle 3) : Type :=
  WithLp 2 (WithLp 2 (Lp Vec3C 2 (volume.restrict Ω) × Lp Vec3C 2 (volume.restrict Ω)) ×
    Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))

private lemma continuous_crossVec3C : Continuous (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) := by
  change Continuous fun p : Vec3C × Vec3C ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ crossVec3C p.1 p.2 j)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hc1 (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.1 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have hc2 (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases j
  · exact ((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))
  · exact ((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))
  · exact ((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))

private lemma measurable_realToVec3C_normal {D : GaussGreenBundle 3}
    (hmeas : Measurable D.outwardNormal) :
    Measurable fun x ↦ realToVec3C (D.outwardNormal x) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ j))).measurable.comp hmeas

private lemma exists_bound_frontier_of_isBounded {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {Φ : Euclid3 → Vec3C} (hΦ : Continuous Φ) :
    ∃ C : ℝ, ∀ x ∈ frontier Ω, ‖Φ x‖ ≤ C := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hfr : frontier Ω ⊆ closedBall (0 : Euclid3) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hΦ.continuousOn
  exact ⟨C, fun x hx ↦ hC x (hfr hx)⟩

private lemma integrableOn_inner_frontier_of_isBounded {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {σ : Measure Euclid3} {g Φ : Euclid3 → Vec3C}
    (hg : IntegrableOn g (frontier Ω) σ) (hΦ : Continuous Φ) :
    IntegrableOn (fun x ↦ ⟪g x, Φ x⟫_ℂ) (frontier Ω) σ := by
  obtain ⟨C, hC⟩ := exists_bound_frontier_of_isBounded hbdd hΦ
  refine Integrable.mono' (hg.norm.const_mul (max C 0))
    (hg.aestronglyMeasurable.inner hΦ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  calc ‖⟪g x, Φ x⟫_ℂ‖
    _ ≤ ‖g x‖ * ‖Φ x‖ := norm_inner_le_norm _ _
    _ ≤ ‖g x‖ * max C 0 := by gcongr; exact (hC x hx).trans (le_max_left C 0)
    _ = max C 0 * ‖g x‖ := mul_comm _ _

private lemma memLp_frontier_of_continuous_on_bounded {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {Φ : Euclid3 → Vec3C} (hΦ : Continuous Φ) :
    MemLp Φ 2 (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, _⟩
  obtain ⟨C, hC⟩ := exists_bound_frontier_of_isBounded hbdd hΦ
  exact MemLp.of_bound hΦ.aestronglyMeasurable C
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono hC)

private lemma memLp_twistedTangential3C_normal {Ω : Set Euclid3} {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (v : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) :
    MemLp (fun x ↦ twistedTangential3C (D.outwardNormal x) (v x)) 2
      (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, hmeas_ν, hunit_ν, _⟩
  have hν_m := (measurable_realToVec3C_normal hmeas_ν).aestronglyMeasurable
    (μ := D.boundaryMeasure.restrict (frontier Ω))
  have hmeas_tw : AEStronglyMeasurable
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (v x))
      (D.boundaryMeasure.restrict (frontier Ω)) := by
    simpa only [twistedTangential3C_apply] using
      continuous_crossVec3C.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable v).prodMk hν_m)
  refine (Lp.memLp v).mono hmeas_tw ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  rw [twistedTangential3C_apply]
  exact (norm_crossVec3C_le _ _).trans_eq (by rw [norm_realToVec3C, hunit_ν x hx, mul_one])

private def twistedTraceL2CLM {Ω : Set Euclid3} {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) :
    Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) →L[ℂ]
      Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_twistedTangential3C_normal hGG v).toLp _
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(memLp_twistedTangential3C_normal hGG (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_twistedTangential3C_normal hGG u).toLp _)
            ((memLp_twistedTangential3C_normal hGG v).toLp _),
          (memLp_twistedTangential3C_normal hGG u).coeFn_toLp,
          (memLp_twistedTangential3C_normal hGG v).coeFn_toLp, Lp.coeFn_add u v] with
          x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, twistedTangential3C_add]
      map_smul' := fun c v ↦ by
        ext1
        filter_upwards [(memLp_twistedTangential3C_normal hGG (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_twistedTangential3C_normal hGG v).toLp _),
          (memLp_twistedTangential3C_normal hGG v).coeFn_toLp, Lp.coeFn_smul c v] with
          x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply,
          twistedTangential3C_smul] }
    1 (fun v ↦ by
      rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, _, hunit_ν, _⟩
      rw [one_mul]; change ‖(memLp_twistedTangential3C_normal hGG v).toLp _‖ ≤ ‖v‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_ae (memLp_twistedTangential3C_normal hGG v).aestronglyMeasurable ?_)
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [twistedTangential3C_apply]
      exact (norm_crossVec3C_le _ _).trans_eq (by rw [norm_realToVec3C, hunit_ν x hx, mul_one]))

private lemma hasWeakCurlOn_of_L2 {Ω : Set Euclid3} (u w : Lp Vec3C 2 (volume.restrict Ω))
    (h : ∀ Φ : Euclid3 → Vec3C, (hΦ : IsSmoothCompactVec3TestOn Ω Φ) →
      ⟪u, (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ).toLp _⟫_ℂ =
        ⟪w, (memLp_of_isSmoothCompactVec3TestOn hΦ).toLp _⟫_ℂ) :
    HasWeakCurlOn Ω (u : Euclid3 → Vec3C) (w : Euclid3 → Vec3C) := by
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ ?_⟩
  rw [← L2.inner_toLp _ (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ),
    ← L2.inner_toLp _ (memLp_of_isSmoothCompactVec3TestOn hΦ)]
  exact h Φ hΦ

private lemma integral_inner_congr_ae {μ : Measure Euclid3} {f g Ψ : Euclid3 → Vec3C}
    (h : f =ᵐ[μ] g) : ∫ x, ⟪f x, Ψ x⟫_ℂ ∂μ = ∫ x, ⟪g x, Ψ x⟫_ℂ ∂μ :=
  integral_congr_ae (h.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

/-- The complex Hilbert impedance Maxwell submodule $\mathbf{X}_{\mathrm{imp}}(\Omega, D)$
consisting of triples $(u, w, u_T)$ in `ImpedanceMaxwellAmbient Ω D` with
$u_T \in \mathbf{L}^2_T(\partial\Omega)$ and distributional tangential trace
$u \times \nu_D = u_T \times \nu_D$ on $\partial\Omega$. -/
def impedanceMaxwellSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) : Submodule ℂ (ImpedanceMaxwellAmbient Ω D) where
  carrier := {T | T.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
    HasTangentialTraceOn Ω D.boundaryMeasure (T.ofLp.1.ofLp.1 : Euclid3 → Vec3C)
      (T.ofLp.1.ofLp.2 : Euclid3 → Vec3C)
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x))}
  zero_mem' := by
    refine ⟨(tangentialBoundaryL2Submodule Ω D).zero_mem, ?_⟩
    have h0u : (0 : ImpedanceMaxwellAmbient Ω D).ofLp.1.ofLp.1 = 0 := rfl
    have h0w : (0 : ImpedanceMaxwellAmbient Ω D).ofLp.1.ofLp.2 = 0 := rfl
    have h0t : (0 : ImpedanceMaxwellAmbient Ω D).ofLp.2 = 0 := rfl
    have hlam0 : (fun x ↦ twistedTangential3C (D.outwardNormal x)
        ((0 : ImpedanceMaxwellAmbient Ω D).ofLp.2 x)) =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        0 := by
      filter_upwards [Lp.coeFn_zero Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))] with x hx
      change twistedTangential3C (D.outwardNormal x) ((0 : ImpedanceMaxwellAmbient Ω D).ofLp.2 x) =
        0
      rw [h0t, hx, Pi.zero_apply, twistedTangential3C_zero]
    refine ⟨Lp.memLp _, Lp.memLp _, hasWeakCurlOn_of_L2 _ _ (fun _ _ ↦ by rw [h0u, h0w]; simp),
      integrableOn_zero.congr hlam0.symm, fun Φ hΦ ↦ ?_⟩
    have hmΦ := memLp_two_of_continuous_on_bounded hbdd hΦ.continuous
    have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ, h0u, h0w, inner_zero_left, inner_zero_left,
      sub_self]
    exact (integral_eq_zero_of_ae (hlam0.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, Pi.zero_apply, inner_zero_left, Pi.zero_apply])).symm
  add_mem' {P Q} hP hQ := by
    refine ⟨(tangentialBoundaryL2Submodule Ω D).add_mem hP.1 hQ.1, ?_⟩
    have hlam_ae : (fun x ↦ twistedTangential3C (D.outwardNormal x) ((P + Q).ofLp.2 x))
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (P.ofLp.2 x) +
          twistedTangential3C (D.outwardNormal x) (Q.ofLp.2 x)) := by
      filter_upwards [Lp.coeFn_add P.ofLp.2 Q.ofLp.2] with x hx
      change twistedTangential3C (D.outwardNormal x) ((P.ofLp.2 + Q.ofLp.2) x) = _
      rw [hx, Pi.add_apply, twistedTangential3C_add]
    have hcurl_add := hasWeakCurlOn_of_L2 (P + Q).ofLp.1.ofLp.1 (P + Q).ofLp.1.ofLp.2 fun Φ hΦ ↦ by
      have h1 := hP.2.2.2.1.2.2 Φ hΦ; have h2 := hQ.2.2.2.1.2.2 Φ hΦ
      rw [← L2.inner_toLp _ (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ),
        ← L2.inner_toLp _ (memLp_of_isSmoothCompactVec3TestOn hΦ)] at h1 h2
      change ⟪P.ofLp.1.ofLp.1 + Q.ofLp.1.ofLp.1, _⟫_ℂ = ⟪P.ofLp.1.ofLp.2 + Q.ofLp.1.ofLp.2, _⟫_ℂ
      rw [inner_add_left, inner_add_left, h1, h2]
    refine ⟨Lp.memLp _, Lp.memLp _, hcurl_add, (hP.2.2.2.2.1.add hQ.2.2.2.2.1).congr hlam_ae.symm,
      fun Φ hΦ ↦ ?_⟩
    have hmΦ := memLp_two_of_continuous_on_bounded hbdd hΦ.continuous
    have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous
    have h1 := hP.2.2.2.2.2 Φ hΦ; have h2 := hQ.2.2.2.2.2 Φ hΦ
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ] at h1 h2 ⊢
    rw [integral_inner_congr_ae hlam_ae]; simp_rw [inner_add_left]
    rw [integral_add (integrableOn_inner_frontier_of_isBounded hbdd hP.2.2.2.2.1 hΦ.continuous)
      (integrableOn_inner_frontier_of_isBounded hbdd hQ.2.2.2.2.1 hΦ.continuous), ← h1, ← h2]
    change ⟪P.ofLp.1.ofLp.1 + Q.ofLp.1.ofLp.1, _⟫_ℂ - ⟪P.ofLp.1.ofLp.2 + Q.ofLp.1.ofLp.2, _⟫_ℂ = _
    rw [inner_add_left, inner_add_left]; ring
  smul_mem' c {P} hP := by
    refine ⟨(tangentialBoundaryL2Submodule Ω D).smul_mem c hP.1, ?_⟩
    have hlam_ae : (fun x ↦ twistedTangential3C (D.outwardNormal x) ((c • P).ofLp.2 x))
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        (fun x ↦ c • twistedTangential3C (D.outwardNormal x) (P.ofLp.2 x)) := by
      filter_upwards [Lp.coeFn_smul c P.ofLp.2] with x hx
      change twistedTangential3C (D.outwardNormal x) ((c • P.ofLp.2) x) = _
      rw [hx, Pi.smul_apply, twistedTangential3C_smul]
    have hcurl_smul := hasWeakCurlOn_of_L2 (c • P).ofLp.1.ofLp.1 (c • P).ofLp.1.ofLp.2
      fun Φ hΦ ↦ by
        have h1 := hP.2.2.2.1.2.2 Φ hΦ
        rw [← L2.inner_toLp _ (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ),
          ← L2.inner_toLp _ (memLp_of_isSmoothCompactVec3TestOn hΦ)] at h1
        change ⟪c • P.ofLp.1.ofLp.1, _⟫_ℂ = ⟪c • P.ofLp.1.ofLp.2, _⟫_ℂ
        rw [inner_smul_left, inner_smul_left, h1]
    refine ⟨Lp.memLp _, Lp.memLp _, hcurl_smul, (hP.2.2.2.2.1.smul c).congr hlam_ae.symm,
      fun Φ hΦ ↦ ?_⟩
    have hmΦ := memLp_two_of_continuous_on_bounded hbdd hΦ.continuous
    have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous
    have h1 := hP.2.2.2.2.2 Φ hΦ
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ] at h1 ⊢
    rw [integral_inner_congr_ae hlam_ae]; simp_rw [inner_smul_left]
    rw [integral_const_mul, ← h1]
    change ⟪c • P.ofLp.1.ofLp.1, _⟫_ℂ - ⟪c • P.ofLp.1.ofLp.2, _⟫_ℂ = _
    rw [inner_smul_left, inner_smul_left]; ring

/-- Carrier-set unfolding of `impedanceMaxwellSubmodule`. -/
lemma impedanceMaxwellSubmodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    (impedanceMaxwellSubmodule hbdd D : Set (ImpedanceMaxwellAmbient Ω D)) =
      {T | T.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
        HasTangentialTraceOn Ω D.boundaryMeasure (T.ofLp.1.ofLp.1 : Euclid3 → Vec3C)
          (T.ofLp.1.ofLp.2 : Euclid3 → Vec3C)
          (fun x ↦ twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x))} := by rfl

/-- Membership characterization for `impedanceMaxwellSubmodule`. -/
@[simp, grind =] lemma mem_impedanceMaxwellSubmodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3} {T : ImpedanceMaxwellAmbient Ω D} :
    T ∈ impedanceMaxwellSubmodule hbdd D ↔
      T.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
        HasTangentialTraceOn Ω D.boundaryMeasure (T.ofLp.1.ofLp.1 : Euclid3 → Vec3C)
          (T.ofLp.1.ofLp.2 : Euclid3 → Vec3C)
          (fun x ↦ twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x)) := by rfl

/-- Norm-closedness of `impedanceMaxwellSubmodule` on any bounded Gauss--Green domain. -/
theorem isClosed_impedanceMaxwellSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    IsClosed (impedanceMaxwellSubmodule hbdd D : Set (ImpedanceMaxwellAmbient Ω D)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, _⟩
  have heq : (impedanceMaxwellSubmodule hbdd D : Set (ImpedanceMaxwellAmbient Ω D)) =
      {T : ImpedanceMaxwellAmbient Ω D | T.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D} ∩
      (⋂ Φ : {Φ : Euclid3 → Vec3C // IsSmoothCompactVec3TestOn Ω Φ},
        {T : ImpedanceMaxwellAmbient Ω D |
          ∫ x in Ω, ⟪T.ofLp.1.ofLp.1 x, classicalCurlVec3C Φ.1 x⟫_ℂ =
            ∫ x in Ω, ⟪T.ofLp.1.ofLp.2 x, Φ.1 x⟫_ℂ}) ∩
      (⋂ Φ : {Φ : Euclid3 → Vec3C // ContDiff ℝ ∞ Φ},
        {T : ImpedanceMaxwellAmbient Ω D |
          (∫ x in Ω, ⟪T.ofLp.1.ofLp.1 x, classicalCurlVec3C Φ.1 x⟫_ℂ) -
              (∫ x in Ω, ⟪T.ofLp.1.ofLp.2 x, Φ.1 x⟫_ℂ) =
            ∫ x in frontier Ω,
              ⟪twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x), Φ.1 x⟫_ℂ
              ∂D.boundaryMeasure}) := by
    ext T
    simp only [SetLike.mem_coe, mem_impedanceMaxwellSubmodule_iff, mem_inter_iff, mem_iInter,
      mem_ofPred_eq, hasTangentialTraceOn_iff, hasWeakCurlOn_iff]
    refine ⟨fun ⟨ht, _, _, hw, _, htr⟩ ↦ ⟨⟨ht, fun Φ ↦ hw.2.2 Φ.1 Φ.2⟩, fun Φ ↦ htr Φ.1 Φ.2⟩,
      fun ⟨⟨ht, hw⟩, htr⟩ ↦ ⟨ht, Lp.memLp _, Lp.memLp _,
        ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two,
          fun Φ hΦ ↦ hw ⟨Φ, hΦ⟩⟩,
        (memLp_twistedTangential3C_normal hGG T.ofLp.2).integrable one_le_two,
        fun Φ hΦ ↦ htr ⟨Φ, hΦ⟩⟩⟩
  rw [heq]
  have hc_outer : Continuous (fun T : ImpedanceMaxwellAmbient Ω D ↦ T.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous
  have hc_inner : Continuous (fun T : ImpedanceMaxwellAmbient Ω D ↦ T.ofLp.1.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.comp hc_outer.fst
  refine IsClosed.inter (IsClosed.inter
    ((isClosed_tangentialBoundaryL2Submodule Ω D).preimage hc_outer.snd)
    (isClosed_iInter fun Φ ↦ ?_)) (isClosed_iInter fun Φ ↦ ?_)
  · have hmΦ := memLp_of_isSmoothCompactVec3TestOn Φ.2
    have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn Φ.2
    simp_rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ]
    exact isClosed_eq (hc_inner.fst.inner continuous_const) (hc_inner.snd.inner continuous_const)
  · have hmΦ := memLp_two_of_continuous_on_bounded hbdd Φ.2.continuous
    have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C Φ.2).continuous
    have hmΦ_bd := memLp_frontier_of_continuous_on_bounded hbdd hGG Φ.2.continuous
    have h2 (T : ImpedanceMaxwellAmbient Ω D) :
        ∫ x in frontier Ω,
            ⟪twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x), Φ.1 x⟫_ℂ ∂D.boundaryMeasure =
          ⟪twistedTraceL2CLM hGG T.ofLp.2, hmΦ_bd.toLp Φ.1⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_twistedTangential3C_normal hGG T.ofLp.2).coeFn_toLp,
        hmΦ_bd.coeFn_toLp] with x h1x h2x
      change ⟪twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x), Φ.1 x⟫_ℂ =
        ⟪((memLp_twistedTangential3C_normal hGG T.ofLp.2).toLp _) x, (hmΦ_bd.toLp Φ.1) x⟫_ℂ
      rw [h1x, h2x]
    simp_rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ, h2]
    exact isClosed_eq ((hc_inner.fst.inner continuous_const).sub
        (hc_inner.snd.inner continuous_const))
      (((twistedTraceL2CLM hGG).continuous.comp hc_outer.snd).inner continuous_const)

/-- Hilbert completeness of `impedanceMaxwellSubmodule` on a bounded Gauss--Green domain. -/
theorem completeSpace_impedanceMaxwellSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    CompleteSpace (impedanceMaxwellSubmodule hbdd D) :=
  (isClosed_impedanceMaxwellSubmodule hbdd hGG).completeSpace_coe

private def ambientPairCLM (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    ImpedanceMaxwellAmbient Ω D →L[ℂ]
      Lp Vec3C 2 (volume.restrict Ω) × Lp Vec3C 2 (volume.restrict Ω) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℂ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)

/-- Continuous $\mathbb{C}$-linear field projection $(u, \nabla \times u, u_T) \mapsto u$. -/
def impedanceMaxwellFieldCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    impedanceMaxwellSubmodule hbdd D →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((ContinuousLinearMap.fst ℂ _ _).comp (ambientPairCLM Ω D)).comp
    (impedanceMaxwellSubmodule hbdd D).subtypeL

/-- Function-level unfolding of `impedanceMaxwellFieldCLM`. -/
lemma impedanceMaxwellFieldCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    (impedanceMaxwellFieldCLM hbdd D :
        impedanceMaxwellSubmodule hbdd D → Lp Vec3C 2 (volume.restrict Ω)) =
      fun u ↦ u.1.ofLp.1.ofLp.1 := by rfl

/-- Pointwise evaluation of `impedanceMaxwellFieldCLM`. -/
@[simp, grind =] lemma impedanceMaxwellFieldCLM_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellFieldCLM hbdd D u = u.1.ofLp.1.ofLp.1 := by rfl

/-- Continuous $\mathbb{C}$-linear curl projection
$(u, \nabla \times u, u_T) \mapsto \nabla \times u$. -/
def impedanceMaxwellCurlCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    impedanceMaxwellSubmodule hbdd D →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((ContinuousLinearMap.snd ℂ _ _).comp (ambientPairCLM Ω D)).comp
    (impedanceMaxwellSubmodule hbdd D).subtypeL

/-- Function-level unfolding of `impedanceMaxwellCurlCLM`. -/
lemma impedanceMaxwellCurlCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    (impedanceMaxwellCurlCLM hbdd D :
        impedanceMaxwellSubmodule hbdd D → Lp Vec3C 2 (volume.restrict Ω)) =
      fun u ↦ u.1.ofLp.1.ofLp.2 := by rfl

/-- Pointwise evaluation of `impedanceMaxwellCurlCLM`. -/
@[simp, grind =] lemma impedanceMaxwellCurlCLM_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellCurlCLM hbdd D u = u.1.ofLp.1.ofLp.2 := by rfl

/-- Continuous $\mathbb{C}$-linear tangential boundary trace projection
$(u, \nabla \times u, u_T) \mapsto u_T$. -/
def impedanceMaxwellTraceCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    impedanceMaxwellSubmodule hbdd D →L[ℂ]
      Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
  ((ContinuousLinearMap.snd ℂ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap).comp
    (impedanceMaxwellSubmodule hbdd D).subtypeL

/-- Function-level unfolding of `impedanceMaxwellTraceCLM`. -/
lemma impedanceMaxwellTraceCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    (impedanceMaxwellTraceCLM hbdd D :
        impedanceMaxwellSubmodule hbdd D →
          Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) =
      fun u ↦ u.1.ofLp.2 := by rfl

/-- Pointwise evaluation of `impedanceMaxwellTraceCLM`. -/
@[simp, grind =] lemma impedanceMaxwellTraceCLM_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellTraceCLM hbdd D u = u.1.ofLp.2 := by rfl

/-- Squared Hilbert norm decomposition in `impedanceMaxwellSubmodule`. -/
theorem norm_sq_impedanceMaxwell {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (u : impedanceMaxwellSubmodule hbdd D) :
    ‖u‖ ^ 2 = ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
      ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 + ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 := by
  change ‖(u : ImpedanceMaxwellAmbient Ω D)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp

/-- Closed curl-free subspace of `impedanceMaxwellSubmodule` (kernel of the curl map). -/
def impedanceMaxwellCurlFreeSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) : Submodule ℂ (impedanceMaxwellSubmodule hbdd D) :=
  LinearMap.ker (impedanceMaxwellCurlCLM hbdd D).toLinearMap

/-- Unfolding of `impedanceMaxwellCurlFreeSubmodule`. -/
lemma impedanceMaxwellCurlFreeSubmodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) :
    impedanceMaxwellCurlFreeSubmodule hbdd D =
      LinearMap.ker (impedanceMaxwellCurlCLM hbdd D).toLinearMap := by rfl

/-- Membership characterization for `impedanceMaxwellCurlFreeSubmodule`. -/
@[simp, grind =] lemma mem_impedanceMaxwellCurlFreeSubmodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {u : impedanceMaxwellSubmodule hbdd D} :
    u ∈ impedanceMaxwellCurlFreeSubmodule hbdd D ↔ impedanceMaxwellCurlCLM hbdd D u = 0 := by rfl

/-- Norm-closedness of the curl-free subspace `impedanceMaxwellCurlFreeSubmodule`. -/
theorem isClosed_impedanceMaxwellCurlFreeSubmodule {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) :
    IsClosed (impedanceMaxwellCurlFreeSubmodule hbdd D :
      Set (impedanceMaxwellSubmodule hbdd D)) :=
  (impedanceMaxwellCurlCLM hbdd D).isClosed_ker

end ImpedanceMaxwellSpace

/-! ### 4. Positive and Negative Witnesses on the Unit $3$-Ball -/

section BallWitnesses

private lemma memLp_tangentialProj3C_const_e0_ball3 :
    let D := ballGaussGreenBundle3 0 1
    MemLp (fun x ↦ tangentialProj3C (D.outwardNormal x) (EuclideanSpace.single 0 1)) 2
      (D.boundaryMeasure.restrict (frontier (ball (0 : Euclid3) 1))) := by
  intro D
  have hGG := isGaussGreenBoundaryDomain_ball3 (0 : Euclid3) zero_lt_one
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  have hcont : Continuous (fun w : Vec3C ↦
      crossVec3C w (crossVec3C (EuclideanSpace.single 0 1) w)) :=
    continuous_crossVec3C.comp
      (continuous_id.prodMk (continuous_crossVec3C.comp (continuous_const.prodMk continuous_id)))
  refine MemLp.of_bound (hcont.measurable.comp
    (measurable_realToVec3C_normal hmeas_ν)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  calc ‖tangentialProj3C (D.outwardNormal x) (EuclideanSpace.single 0 1)‖
    _ ≤ ‖(EuclideanSpace.single 0 (1 : ℂ) : Vec3C)‖ := norm_tangentialProj3C_le (hunit_ν x hx) _
    _ = 1 := by simp [PiLp.norm_single]

/-- Non-vacuity positive witness on the unit $3$-ball: the constant field $u \equiv e_0$ with
zero curl and tangential projection trace $u_T = \Pi_T e_0$ defines a nonzero curl-free element
of `impedanceMaxwellSubmodule` on $B(0, 1)$. -/
theorem exists_nonzero_curlFree_mem_impedanceMaxwellSubmodule_ball3 :
    ∃ u : impedanceMaxwellSubmodule (Ω := ball (0 : Euclid3) 1) isBounded_ball
        (ballGaussGreenBundle3 0 1),
      impedanceMaxwellFieldCLM isBounded_ball (ballGaussGreenBundle3 0 1) u ≠ 0 ∧
      impedanceMaxwellCurlCLM isBounded_ball (ballGaussGreenBundle3 0 1) u = 0 := by
  let Ω : Set Euclid3 := ball (0 : Euclid3) 1
  let D : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
  have hGG := isGaussGreenBoundaryDomain_ball3 (0 : Euclid3) zero_lt_one
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, _, hunit_ν, _⟩
  let u₀ : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
  let uT₀ : Euclid3 → Vec3C := fun x ↦ tangentialProj3C (D.outwardNormal x) (u₀ x)
  have hu₀_lp : MemLp u₀ 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded isBounded_ball continuous_const
  have huT₀_lp : MemLp uT₀ 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
    memLp_tangentialProj3C_const_e0_ball3
  have hcurl0 : classicalCurlVec3C u₀ = 0 := by
    ext x j; fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, u₀, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, partialDerivComplex_apply]
  have htr₀ : HasTangentialTraceOn Ω D.boundaryMeasure u₀ 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (u₀ x)) := by
    have h := hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball hGG (u := u₀)
      contDiff_const
    rwa [hcurl0] at h
  let T : ImpedanceMaxwellAmbient Ω D :=
    WithLp.toLp 2 (WithLp.toLp 2 (hu₀_lp.toLp u₀, 0), huT₀_lp.toLp uT₀)
  have hT_tan : T.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D := by
    rw [mem_tangentialBoundaryL2Submodule_iff]
    filter_upwards [huT₀_lp.coeFn_toLp] with x hx
    change ⟪realToVec3C (D.outwardNormal x), (huT₀_lp.toLp uT₀) x⟫_ℂ = 0
    rw [hx, inner_realToVec3C_tangentialProj3C]
  have hT_lam_ae : (fun x ↦ twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x))
      =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (u₀ x)) := by
    filter_upwards [huT₀_lp.coeFn_toLp, ae_restrict_mem isClosed_frontier.measurableSet] with
      x hx hxf
    change twistedTangential3C (D.outwardNormal x) ((huT₀_lp.toLp uT₀) x) = _
    rw [hx]; exact twistedTangential3C_tangentialProj3C (hunit_ν x hxf) (u₀ x)
  have hT_u_ae : (T.ofLp.1.ofLp.1 : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] u₀ := hu₀_lp.coeFn_toLp
  have hT_w_ae : (T.ofLp.1.ofLp.2 : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 :=
    Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)
  have hT_tr : HasTangentialTraceOn Ω D.boundaryMeasure (T.ofLp.1.ofLp.1 : Euclid3 → Vec3C)
      (T.ofLp.1.ofLp.2 : Euclid3 → Vec3C)
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (T.ofLp.2 x)) := by
    refine ⟨Lp.memLp _, Lp.memLp _,
      ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ by
        rw [integral_inner_congr_ae hT_u_ae, integral_inner_congr_ae hT_w_ae]
        exact htr₀.2.2.1.2.2 Φ hΦ⟩,
      htr₀.2.2.2.1.congr hT_lam_ae.symm, fun Φ hΦ ↦ by
        rw [integral_inner_congr_ae hT_u_ae, integral_inner_congr_ae hT_w_ae,
          integral_inner_congr_ae hT_lam_ae]
        exact htr₀.2.2.2.2 Φ hΦ⟩
  refine ⟨⟨T, hT_tan, hT_tr⟩, ?_, rfl⟩
  intro hzero
  have h0 : (hu₀_lp.toLp u₀ : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 := by
    have : hu₀_lp.toLp u₀ = 0 := hzero
    rw [this]; exact Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)
  have heq := Measure.eqOn_open_of_ae_eq (hT_u_ae.symm.trans h0) isOpen_ball continuousOn_const
    continuousOn_const (mem_ball_self zero_lt_one)
  have h00 := congrArg (fun v : Vec3C ↦ v 0) heq
  simp [u₀] at h00

/-- Negative separation witness on the unit $3$-ball: the triple $(0, e_0, 0)$ does not belong
to `impedanceMaxwellSubmodule` because the zero field does not have weak curl $e_0$. -/
theorem not_mem_impedanceMaxwellSubmodule_zero_const_e0_ball3 :
    let Ω : Set Euclid3 := ball (0 : Euclid3) 1
    let D : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
    let w₀ : Lp Vec3C 2 (volume.restrict Ω) :=
      (memLp_two_of_continuous_on_bounded isBounded_ball
        (f := fun _ : Euclid3 ↦ (EuclideanSpace.single 0 1 : Vec3C)) continuous_const).toLp _
    (WithLp.toLp 2 (WithLp.toLp 2 (0, w₀), 0) : ImpedanceMaxwellAmbient Ω D) ∉
      impedanceMaxwellSubmodule isBounded_ball D := by
  intro Ω D w₀ hmem
  have hwcurl := (mem_impedanceMaxwellSubmodule_iff.mp hmem).2.2.2.1
  have hu0 : ((0 : Lp Vec3C 2 (volume.restrict Ω)) : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 :=
    Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)
  have hw0 : (w₀ : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω]
      (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 1 : Vec3C)) :=
    (memLp_two_of_continuous_on_bounded isBounded_ball
      (f := fun _ : Euclid3 ↦ (EuclideanSpace.single 0 1 : Vec3C)) continuous_const).coeFn_toLp
  refine not_hasWeakCurlOn_zero_const_e0 (Ω := ball (0 : Euclid3) 1) isOpen_ball
    (nonempty_ball.mpr zero_lt_one) ?_
  rw [hasWeakCurlOn_iff]
  refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const _, fun Φ hΦ ↦ ?_⟩
  have h := hwcurl.2.2 Φ hΦ
  change ∫ x in Ω, ⟪((0 : Lp Vec3C 2 (volume.restrict Ω)) : Euclid3 → Vec3C) x,
      classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w₀ x, Φ x⟫_ℂ at h
  rwa [integral_inner_congr_ae hu0, integral_inner_congr_ae hw0] at h

end BallWitnesses

end MeasureTheory
