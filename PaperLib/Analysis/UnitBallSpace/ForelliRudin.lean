module

public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
public import PaperLib.Analysis.UnitBallSpace.Automorphism
public import PaperLib.Analysis.UnitBallSpace.WeightedMeasure

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Forelli--Rudin Kernel and Integral Estimates on the Unit Ball

Constructs the complex power kernel $K_{a,\gamma}(z) = (1 - \langle a, z \rangle)^{-\gamma}$
(`Complex.unitBallCauchyKernel`) on the open complex Euclidean unit ball
$\mathbb{B}_n \subset \mathbb{C}^n$ (`Complex.unitBall n`), establishes its norm identity,
holomorphicity, first and second radial derivatives, and uniform convergence to zero on compact
subsets of $\mathbb{B}_n$ as $\|a_i\| \to 1^-$, and proves the classical Forelli--Rudin
asymptotic integral bounds on the unit sphere $\mathbb{S}_n$ and unit ball $\mathbb{B}_n$.

## Main declarations

* `Complex.unitBallCauchyKernel`, `Complex.unitBallCauchyKernel_def`,
  `Complex.unitBallCauchyKernel_apply`, `Complex.unitBallCauchyKernel_zero_left`,
  `Complex.unitBallCauchyKernel_zero_right`: complex power kernel
  $(1 - \langle a, z \rangle)^{-\gamma}$ and basic evaluations.
* `Complex.norm_unitBallCauchyKernel`, `Complex.differentiableOn_unitBallCauchyKernel`,
  `Complex.radialDeriv_unitBallCauchyKernel`,
  `Complex.iterate_two_radialDeriv_unitBallCauchyKernel`,
  `Complex.radialDeriv_unitBallCauchyKernel_self`,
  `Complex.iterate_two_radialDeriv_unitBallCauchyKernel_self`: norm formula, holomorphicity on
  $\mathbb{B}_n$, and first and second radial derivatives.
* `Complex.tendsto_norm_unitBallCauchyKernel_zero_uniformlyOn`: uniform convergence of
  $(1 - \|a_i\|^2)^\delta K_{a_i,\gamma}$ to $0$ on compact subsets of $\mathbb{B}_n$ as
  $\|a_i\| \to 1^-$.
* `Complex.integrable_norm_one_sub_inner_rpow_sphere`, `Complex.forelliRudin_sphere_integral_le`,
  `Complex.forelliRudin_ball_integral_le`: sphere integrability and the Forelli--Rudin integral
  estimates on $\mathbb{S}_n$ and $\mathbb{B}_n$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Pointwise

namespace Complex

open PaperLib.Complex

/-! ### Complex Power Kernel and Radial Derivatives -/

section CauchyKernel

variable {n : ℕ}

/-- Complex power kernel $K_{a,\gamma}(z) = (1 - \langle a, z \rangle)^{-\gamma}$ on
`EuclideanSpace ℂ (Fin n)`. -/
@[expose] noncomputable def unitBallCauchyKernel
    (a : EuclideanSpace ℂ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (1 - inner ℂ a z) ^ (-(γ : ℂ))

/-- Definitional unfolding of `Complex.unitBallCauchyKernel`. -/
theorem unitBallCauchyKernel_def (a : EuclideanSpace ℂ (Fin n)) (γ : ℝ) :
    unitBallCauchyKernel a γ = fun z ↦ (1 - inner ℂ a z) ^ (-(γ : ℂ)) := by
  ext z; rfl

/-- Pointwise evaluation of `Complex.unitBallCauchyKernel`. -/
@[simp, grind =]
theorem unitBallCauchyKernel_apply
    (a : EuclideanSpace ℂ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    unitBallCauchyKernel a γ z = (1 - inner ℂ a z) ^ (-(γ : ℂ)) :=
  rfl

/-- At $a = 0$, `Complex.unitBallCauchyKernel 0 γ z = 1`. -/
theorem unitBallCauchyKernel_zero_left (γ : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    unitBallCauchyKernel 0 γ z = 1 := by
  simp [unitBallCauchyKernel]

/-- At $z = 0$, `Complex.unitBallCauchyKernel a γ 0 = 1`. -/
theorem unitBallCauchyKernel_zero_right (a : EuclideanSpace ℂ (Fin n)) (γ : ℝ) :
    unitBallCauchyKernel a γ 0 = 1 := by
  simp [unitBallCauchyKernel]

private lemma re_one_sub_inner_pos {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    0 < (1 - inner ℂ a z).re := by
  rw [mem_unitBall_iff] at ha hz
  have hlt : ‖inner ℂ a z‖ < 1 :=
    (norm_inner_le_norm a z).trans_lt (by nlinarith [norm_nonneg a, norm_nonneg z])
  have hre : (inner ℂ a z).re ≤ ‖inner ℂ a z‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma one_sub_inner_mem_slitPlane {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    1 - inner ℂ a z ∈ Complex.slitPlane :=
  Complex.slitPlane_eq_union ▸ Or.inl (re_one_sub_inner_pos ha hz)

/-- Norm identity `‖(1 - ⟪a, z⟫_ℂ) ^ (-γ)‖ = ‖1 - ⟪a, z⟫_ℂ‖ ^ (-γ)` on `unitBall n`.
The ball membership hypotheses are retained for API uniformity with the kernel calculus lemmas on
`unitBall n`, even though `Complex.norm_cpow_real` holds unconditionally. -/
theorem norm_unitBallCauchyKernel {a z : EuclideanSpace ℂ (Fin n)}
    (_ha : a ∈ unitBall n) (_hz : z ∈ unitBall n) (γ : ℝ) :
    ‖unitBallCauchyKernel a γ z‖ = ‖1 - inner ℂ a z‖ ^ (-γ) := by
  rw [unitBallCauchyKernel_apply, show -(γ : ℂ) = ((-γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real]

/-- For $a \in \mathbb{B}_n$ and $\gamma \in \mathbb{R}$, `unitBallCauchyKernel a γ` is
holomorphic on `unitBall n`. -/
theorem differentiableOn_unitBallCauchyKernel {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (γ : ℝ) :
    DifferentiableOn ℂ (unitBallCauchyKernel a γ) (unitBall n) := by
  intro z hz
  have hlin : DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 - inner ℂ a w) z :=
    (differentiableAt_const (1 : ℂ)).sub (innerSL ℂ a).differentiableAt
  exact (hlin.cpow_const (one_sub_inner_mem_slitPlane ha hz)).differentiableWithinAt

private lemma hasFDerivAt_unitBallCauchyKernel {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) (γ : ℝ) :
    HasFDerivAt (unitBallCauchyKernel a γ)
      ((-(γ : ℂ) * (1 - inner ℂ a z) ^ (-(γ : ℂ) - 1)) • (-(innerSL ℂ a))) z := by
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 - inner ℂ a w)
      (-(innerSL ℂ a)) z := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ))
        (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) z :=
      hasFDerivAt_const (1 : ℂ) z
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a w) (innerSL ℂ a) z :=
      (innerSL ℂ a).hasFDerivAt
    simpa only [zero_sub] using h1.fun_sub h2
  have hcpow : HasDerivAt (fun u : ℂ ↦ u ^ (-(γ : ℂ)))
      (-(γ : ℂ) * (1 - inner ℂ a z) ^ (-(γ : ℂ) - 1)) (1 - inner ℂ a z) := by
    simpa using (hasDerivAt_id (1 - inner ℂ a z)).cpow_const
      (c := -(γ : ℂ)) (one_sub_inner_mem_slitPlane ha hz)
  exact hcpow.comp_hasFDerivAt z hlin

/-- First radial derivative of `unitBallCauchyKernel a γ`:
`R (K_{a,γ})(z) = γ * ⟪a, z⟫_ℂ * K_{a,γ+1}(z)`. -/
theorem radialDeriv_unitBallCauchyKernel {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) (γ : ℝ) :
    radialDeriv (unitBallCauchyKernel a γ) z =
      (γ : ℂ) * inner ℂ a z * unitBallCauchyKernel a (γ + 1) z := by
  rw [radialDeriv_apply, (hasFDerivAt_unitBallCauchyKernel ha hz γ).fderiv]
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, unitBallCauchyKernel_apply]
  have hexp : -(γ : ℂ) - 1 = -((γ + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp]; ring

/-- Second radial derivative of `unitBallCauchyKernel a γ` on `unitBall n`. -/
theorem iterate_two_radialDeriv_unitBallCauchyKernel {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) (γ : ℝ) :
    (radialDeriv^[2] (unitBallCauchyKernel a γ)) z =
      (γ : ℂ) * inner ℂ a z * unitBallCauchyKernel a (γ + 1) z +
        (γ : ℂ) * ((γ : ℂ) + 1) * (inner ℂ a z) ^ 2 * unitBallCauchyKernel a (γ + 2) z := by
  change radialDeriv (radialDeriv (unitBallCauchyKernel a γ)) z = _
  have hcongr : Set.EqOn (radialDeriv (unitBallCauchyKernel a γ))
      (fun w ↦ ((γ : ℂ) * inner ℂ a w) * unitBallCauchyKernel a (γ + 1) w) (unitBall n) :=
    fun w hw ↦ radialDeriv_unitBallCauchyKernel ha hw γ
  rw [radialDeriv_congr (isOpen_unitBall n) hcongr hz]
  have hf1 : DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ (γ : ℂ) * inner ℂ a w) z :=
    (differentiableAt_const _).mul (innerSL ℂ a).differentiableAt
  have hf2 : DifferentiableAt ℂ (unitBallCauchyKernel a (γ + 1)) z :=
    (differentiableOn_unitBallCauchyKernel ha (γ + 1) z hz).differentiableAt
      ((isOpen_unitBall n).mem_nhds hz)
  rw [radialDeriv_mul hf1 hf2, radialDeriv_const_mul,
    radialDeriv_unitBallCauchyKernel ha hz (γ + 1)]
  have hf_in : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a w) (innerSL ℂ a) z :=
    (innerSL ℂ a).hasFDerivAt
  have hr_inner : radialDeriv (fun w : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a w) z =
      inner ℂ a z := by
    rw [radialDeriv_apply, hf_in.fderiv, innerSL_apply_apply]
  rw [hr_inner, show γ + 1 + 1 = γ + 2 by ring]; push_cast; ring

/-- First radial derivative of `unitBallCauchyKernel a γ` evaluated at $z = a$. -/
theorem radialDeriv_unitBallCauchyKernel_self {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (γ : ℝ) :
    radialDeriv (unitBallCauchyKernel a γ) a =
      (γ : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) * unitBallCauchyKernel a (γ + 1) a := by
  rw [radialDeriv_unitBallCauchyKernel ha ha γ, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Second radial derivative of `unitBallCauchyKernel a γ` evaluated at $z = a$. -/
theorem iterate_two_radialDeriv_unitBallCauchyKernel_self {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (γ : ℝ) :
    (radialDeriv^[2] (unitBallCauchyKernel a γ)) a =
      (γ : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) * unitBallCauchyKernel a (γ + 1) a +
        (γ : ℂ) * ((γ : ℂ) + 1) * ((‖a‖ ^ 4 : ℝ) : ℂ) * unitBallCauchyKernel a (γ + 2) a := by
  rw [iterate_two_radialDeriv_unitBallCauchyKernel ha ha γ, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow, Complex.ofReal_pow, ← pow_mul]
  simp only [add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm]
  norm_num

/-- As $\|a_i\| \to 1^-$ in $\mathbb{B}_n$, $(1 - \|a_i\|^2)^\delta K_{a_i,\gamma}$ converges
uniformly to $0$ on every compact subset $K \subseteq \mathbb{B}_n$ for $\delta, \gamma > 0$. -/
theorem tendsto_norm_unitBallCauchyKernel_zero_uniformlyOn
    {ι : Type*} {l : Filter ι} {a : ι → EuclideanSpace ℂ (Fin n)}
    (ha_mem : ∀ i, a i ∈ unitBall n)
    (ha_lim : Tendsto (fun i ↦ ‖a i‖) l (𝓝 1))
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ unitBall n)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    TendstoUniformlyOn
      (fun i (z : EuclideanSpace ℂ (Fin n)) ↦
        (1 - ‖a i‖ ^ 2) ^ δ • unitBallCauchyKernel (a i) γ z)
      0 l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ h ↦ False.elim h
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  set r : ℝ := ‖z₀‖
  have hr_nonneg : 0 ≤ r := norm_nonneg z₀
  have hr_lt : r < 1 := mem_unitBall_iff.mp (hK_sub hz₀K)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  set M : ℝ := (1 - r) ^ (-γ)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos h1r_pos _
  have hlim_pow : Tendsto (fun i ↦ (1 - ‖a i‖ ^ 2) ^ δ) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ 1 - ‖a i‖ ^ 2) l (𝓝 (1 - 1 ^ 2)) :=
      tendsto_const_nhds.sub (ha_lim.pow 2)
    rw [one_pow, sub_self] at h1
    rw [(Real.zero_rpow hδ.ne').symm]
    exact h1.rpow_const (Or.inr hδ.le)
  have hev : ∀ᶠ i in l, (1 - ‖a i‖ ^ 2) ^ δ < ε / M :=
    (tendsto_order.mp hlim_pow).2 (ε / M) (div_pos hε hM_pos)
  filter_upwards [hev] with i hi z hzK
  rw [Pi.zero_apply, dist_zero_left]
  have hai_lt : ‖a i‖ < 1 := mem_unitBall_iff.mp (ha_mem i)
  have h1ai_pos : 0 < 1 - ‖a i‖ ^ 2 := by nlinarith [norm_nonneg (a i)]
  have hz_le : ‖z‖ ≤ r := hz₀_max hzK
  have hinner_le : ‖inner ℂ (a i) z‖ ≤ r :=
    (norm_inner_le_norm (a i) z).trans (by nlinarith [norm_nonneg (a i), norm_nonneg z])
  have h1sub_ge : 1 - r ≤ ‖1 - inner ℂ (a i) z‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖inner ℂ (a i) z‖ ≤ ‖1 - inner ℂ (a i) z‖ := norm_sub_norm_le _ _
    rw [norm_one] at htri; linarith
  have hker_le : ‖unitBallCauchyKernel (a i) γ z‖ ≤ M := by
    rw [norm_unitBallCauchyKernel (ha_mem i) (hK_sub hzK) γ]
    exact Real.rpow_le_rpow_of_nonpos h1r_pos h1sub_ge (neg_nonpos.mpr hγ.le)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1ai_pos.le δ)]
  calc
    (1 - ‖a i‖ ^ 2) ^ δ * ‖unitBallCauchyKernel (a i) γ z‖
      ≤ (1 - ‖a i‖ ^ 2) ^ δ * M :=
        mul_le_mul_of_nonneg_left hker_le (Real.rpow_nonneg h1ai_pos.le δ)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hi hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

end CauchyKernel

/-! ### Forelli--Rudin Sphere and Ball Integral Estimates -/

section ForelliRudinIntegrals

private lemma ofReal_smul_eq {n : ℕ} (r : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n))]

private lemma inner_euclideanSpace_single_one_left {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (EuclideanSpace.single i (1 : ℂ)) z = z.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single i] <;>
    simp +contextual

/-- For $a \in \mathbb{B}_n$ and any $s \in \mathbb{R}$,
$\zeta \mapsto \|1 - \langle a, \zeta \rangle\|^s$ is integrable on the unit sphere with
respect to `uniformSphereMeasure`. -/
theorem integrable_norm_one_sub_inner_rpow_sphere {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ unitBall n) (s : ℝ) :
    Integrable
      (fun ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖1 - inner ℂ a (ζ : EuclideanSpace ℂ (Fin n))‖ ^ s)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  rw [unitBall_def] at ha
  have hcont : Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - inner ℂ a (ζ : EuclideanSpace ℂ (Fin n))‖ ^ s) := by
    refine Continuous.rpow_const ?_ (fun ζ ↦ Or.inl ?_)
    · exact (continuous_const.sub ((innerSL ℂ a).continuous.comp continuous_subtype_val)).norm
    · exact norm_ne_zero_iff.mpr
        (one_sub_inner_ne_zero_of_mem_ball_closedBall ha (sphere_subset_closedBall ζ.2))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_one_sub_smul_ge_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 / 2 : ℝ) * ‖1 - w‖ ≤ ‖1 - (r : ℂ) * w‖ := by
  have h1 : 1 - r ≤ ‖1 - (r : ℂ) * w‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖(r : ℂ) * w‖ ≤ ‖1 - (r : ℂ) * w‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0] at htri; nlinarith
  have h2 : ‖1 - w‖ ≤ ‖1 - (r : ℂ) * w‖ + (1 - r) := by
    have hdecomp : 1 - w = (1 - (r : ℂ) * w) - ((1 - r : ℝ) : ℂ) * w := by push_cast; ring
    calc
      ‖1 - w‖ = ‖(1 - (r : ℂ) * w) - ((1 - r : ℝ) : ℂ) * w‖ := by rw [hdecomp]
      _ ≤ ‖1 - (r : ℂ) * w‖ + ‖((1 - r : ℝ) : ℂ) * w‖ := norm_sub_le _ _
      _ = ‖1 - (r : ℂ) * w‖ + (1 - r) * ‖w‖ := by
          rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hr1)]
      _ ≤ ‖1 - (r : ℂ) * w‖ + (1 - r) := by nlinarith [sub_nonneg.mpr hr1]
  linarith

private lemma exists_unitary_apply_eq_norm_smul {n : ℕ} [NeZero n]
    (a : EuclideanSpace ℂ (Fin n)) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      U a = (‖a‖ : ℂ) • EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1 := by
  let E := EuclideanSpace ℂ (Fin n)
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e₀ : E := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSpace_single_one i₀
  by_cases ha0 : a = 0
  · refine ⟨LinearIsometryEquiv.refl ℂ E, ?_⟩; simp [ha0]
  · have hanorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    let u : E := (‖a‖⁻¹ : ℂ) • a
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hanorm]
    let S : Submodule ℂ E := ℂ ∙ u
    let L0 : S →ₗᵢ[ℂ] E :=
      { toLinearMap :=
          { toFun := fun x ↦ (inner ℂ u (x : E)) • e₀
            map_add' := fun x y ↦ by simp [inner_add_right, add_smul]
            map_smul' := fun c x ↦ by simp [inner_smul_right, mul_smul] }
        norm_map' := fun x ↦ by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
          have hxu : (x : E) = c • u := hc.symm
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hxu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
          simp [hxu, norm_smul, he₀, hu] }
    let U : E ≃ₗᵢ[ℂ] E := L0.extend.toLinearIsometryEquiv rfl
    refine ⟨U, ?_⟩
    have hUu : U u = e₀ := by
      change L0.extend (⟨u, Submodule.mem_span_singleton_self u⟩ : S) = e₀
      rw [LinearIsometry.extend_apply]; simp [L0, inner_self_eq_norm_sq_to_K, hu]
    have hau : a = (‖a‖ : ℂ) • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hanorm)]
    conv_lhs => rw [hau]
    rw [U.map_smul, hUu]

private noncomputable def splitEuclideanComplex (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin m)) where
  toFun z := WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin m ↦ z i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 (fun i : Fin m ↦ p.ofLp.2 i))
  map_add' _ _ := WithLp.ofLp_injective 2 (by ext <;> rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (by ext <;> rfl)
  left_inv z := by ext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv _ := WithLp.ofLp_injective 2 (by ext i <;> simp)
  norm_map' z := by
    change ‖WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin m ↦ z i.succ))‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin m ↦ z i.succ))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]; rfl
    nlinarith [norm_nonneg z,
      norm_nonneg (WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin m ↦ z i.succ)))]

private lemma finrank_real_euclideanComplex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have h := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h; exact h.symm

private lemma lintegral_ball_one_sub_coord_zero_lt_top {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
        ENNReal.ofReal (‖1 - z 0‖ ^ (-((m + 1 : ℕ) - c + 1))) ∂volume < ⊤ := by
  let s : ℝ := (m + 1 : ℕ) - c
  let φ : EuclideanSpace ℂ (Fin (m + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin m) :=
    (splitEuclideanComplex m).toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin m))).symm
  have hφ_mp : MeasurePreserving φ volume volume :=
    (splitEuclideanComplex m).measurePreserving.trans
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ (EuclideanSpace ℂ (Fin m)))
  have hnorm_symm : ∀ (z₀ : ℂ) (w : EuclideanSpace ℂ (Fin m)),
      ‖φ.symm (z₀, w)‖ ^ 2 = ‖z₀‖ ^ 2 + ‖w‖ ^ 2 := fun z₀ w ↦ by
    have h1 : ‖φ.symm (z₀, w)‖ = ‖WithLp.toLp 2 (z₀, w)‖ := by simp [φ]
    rw [h1, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hcoord : ∀ (z₀ : ℂ) (w : EuclideanSpace ℂ (Fin m)),
      (φ.symm (z₀, w)).ofLp 0 = z₀ := fun z₀ w ↦ by
    rfl
  let F : EuclideanSpace ℂ (Fin (m + 1)) → ℝ≥0∞ :=
    (ball 0 1).indicator (fun z ↦ ENNReal.ofReal (‖1 - z.ofLp 0‖ ^ (-(s + 1))))
  have hF_meas : Measurable F :=
    ((continuous_const.sub
      (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℂ) 0)).norm.measurable.pow_const
        _).ennreal_ofReal.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    ← hφ_mp.symm.lintegral_comp_emb φ.symm.measurableEmbedding]
  change ∫⁻ p : ℂ × EuclideanSpace ℂ (Fin m), (F ∘ φ.symm) p ∂(volume.prod volume) < ⊤
  rw [lintegral_prod _ (hF_meas.comp φ.symm.measurable).aemeasurable]
  let Vm : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℂ (Fin m)) 1)
  have hVm_lt : Vm < ⊤ := by
    dsimp only [Vm]; rw [volume_euclideanComplex_ball_eq]; exact ENNReal.ofReal_lt_top
  have hinner : ∀ z₀ : ℂ, ∫⁻ w : EuclideanSpace ℂ (Fin m), (F ∘ φ.symm) (z₀, w) ∂volume =
      (ball (0 : ℂ) 1).indicator
        (fun z₀ ↦ ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ m * ‖1 - z₀‖ ^ (-(s + 1))) * Vm) z₀ := by
    intro z₀; by_cases hz₀ : z₀ ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz₀]
      have h1z : 0 < 1 - ‖z₀‖ ^ 2 := by
        have := mem_ball_zero_iff.mp hz₀; nlinarith [norm_nonneg z₀]
      let ρ : ℝ := Real.sqrt (1 - ‖z₀‖ ^ 2)
      have hρ0 : 0 < ρ := Real.sqrt_pos.mpr h1z
      have hρ2 : ρ ^ 2 = 1 - ‖z₀‖ ^ 2 := Real.sq_sqrt h1z.le
      have hscale : ∫⁻ w, (F ∘ φ.symm) (z₀, w) ∂volume =
          ENNReal.ofReal (ρ ^ (2 * m)) * ∫⁻ u, (F ∘ φ.symm) (z₀, ρ • u) ∂volume := by
        have hsmul :=
          Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℂ (Fin m))) hρ0.ne'
        rw [finrank_real_euclideanComplex m, abs_of_pos (inv_pos.mpr (pow_pos hρ0 _))] at hsmul
        rw [show (∫⁻ u, (F ∘ φ.symm) (z₀, ρ • u) ∂volume) =
            ∫⁻ w, (F ∘ φ.symm) (z₀, w) ∂Measure.map (ρ • ·) volume from
            (lintegral_map (hF_meas.comp (φ.symm.measurable.comp measurable_prodMk_left))
              (measurable_const_smul ρ)).symm,
          hsmul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hρ0.le _), mul_inv_cancel₀ (pow_ne_zero _ hρ0.ne'),
          ENNReal.ofReal_one, one_mul]
      rw [hscale]
      have hpt : ∀ u : EuclideanSpace ℂ (Fin m), (F ∘ φ.symm) (z₀, ρ • u) =
          ENNReal.ofReal (‖1 - z₀‖ ^ (-(s + 1))) *
            (ball (0 : EuclideanSpace ℂ (Fin m)) 1).indicator (fun _ ↦ 1) u := by
        intro u
        have hsub_u : 1 - ‖φ.symm (z₀, ρ • u)‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
          rw [hnorm_symm, norm_smul, Real.norm_of_nonneg hρ0.le, mul_pow, hρ2]; ring
        have hmem : φ.symm (z₀, ρ • u) ∈ ball 0 1 ↔ u ∈ ball 0 1 := by
          simp only [mem_ball_zero_iff]; constructor <;> intro h
          · have : 0 < (1 - ‖z₀‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
              rw [← hsub_u]; nlinarith [norm_nonneg (φ.symm (z₀, ρ • u))]
            have : 0 < 1 - ‖u‖ ^ 2 := pos_of_mul_pos_right this h1z.le
            nlinarith [norm_nonneg u]
          · have : 0 < 1 - ‖φ.symm (z₀, ρ • u)‖ ^ 2 := by
              rw [hsub_u]; exact mul_pos h1z (by nlinarith [norm_nonneg u])
            nlinarith [norm_nonneg (φ.symm (z₀, ρ • u))]
        by_cases hu : u ∈ ball 0 1
        · dsimp only [F, Function.comp_apply]
          rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, hcoord, mul_one]
        · dsimp only [F, Function.comp_apply]
          rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu, mul_zero]
      simp_rw [hpt]
      rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball, setLIntegral_one, ← mul_assoc, pow_mul, hρ2,
        ← ENNReal.ofReal_mul (pow_nonneg h1z.le _)]
    · rw [indicator_of_notMem hz₀]
      have hzero : ∀ w, (F ∘ φ.symm) (z₀, w) = 0 := fun w ↦ by
        dsimp [F]; refine indicator_of_notMem (fun hm ↦ hz₀ ?_) _
        rw [mem_ball_zero_iff] at hm ⊢
        have : ‖z₀‖ ^ 2 + ‖w‖ ^ 2 < 1 := by
          rw [← hnorm_symm]; nlinarith [norm_nonneg (φ.symm (z₀, w))]
        nlinarith [norm_nonneg z₀, sq_nonneg ‖w‖]
      simp_rw [hzero]; simp
  simp_rw [hinner]
  have hma : Measurable (fun z₀ : ℂ ↦
      ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ m * ‖1 - z₀‖ ^ (-(s + 1)))) :=
    (((continuous_const.sub (continuous_norm.pow 2)).pow m).measurable.mul
      ((continuous_const.sub continuous_id).norm.measurable.pow_const _)).ennreal_ofReal
  rw [lintegral_indicator measurableSet_ball, lintegral_mul_const _ hma]
  refine ENNReal.mul_lt_top ?_ hVm_lt
  have hdom : ∀ z₀ ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ m * ‖1 - z₀‖ ^ (-(s + 1))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ m) * ENNReal.ofReal (‖1 - z₀‖ ^ (c - 2)) := by
    intro z₀ hz₀
    rw [mem_ball_zero_iff] at hz₀
    have h1z_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have h1sub_pos : 0 < ‖1 - z₀‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖z₀‖ ≤ ‖1 - z₀‖ := norm_sub_norm_le _ _
      rw [norm_one] at htri; linarith
    have h1z_le : 1 - ‖z₀‖ ^ 2 ≤ 2 * ‖1 - z₀‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖z₀‖ ≤ ‖1 - z₀‖ := norm_sub_norm_le _ _
      rw [norm_one] at htri
      have hfac : 1 - ‖z₀‖ ^ 2 = (1 + ‖z₀‖) * (1 - ‖z₀‖) := by ring
      nlinarith [norm_nonneg z₀]
    have hpow_le : (1 - ‖z₀‖ ^ 2) ^ m ≤ (2 : ℝ) ^ m * ‖1 - z₀‖ ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h1z_pos.le h1z_le m
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (1 - ‖z₀‖ ^ 2) ^ m * ‖1 - z₀‖ ^ (-(s + 1))
        ≤ ((2 : ℝ) ^ m * ‖1 - z₀‖ ^ m) * ‖1 - z₀‖ ^ (-(s + 1)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg h1sub_pos.le _)
      _ = (2 : ℝ) ^ m * (‖1 - z₀‖ ^ (m : ℝ) * ‖1 - z₀‖ ^ (-(s + 1))) := by
          rw [Real.rpow_natCast]; ring
      _ = (2 : ℝ) ^ m * ‖1 - z₀‖ ^ ((m : ℝ) + -(s + 1)) := by
          rw [← Real.rpow_add h1sub_pos]
      _ = (2 : ℝ) ^ m * ‖1 - z₀‖ ^ (c - 2) := by
          congr 2; dsimp [s]; push_cast; ring
  have h1d_int : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (c - 2)) (ball (0 : ℂ) 2) volume := by
    have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure ℂ))
      (f := fun y : ℝ ↦ y ^ (c - 2)) (c := (0 : ℂ)) (r := 2)
    simp only [sub_zero] at hiff
    rw [hiff, Complex.finrank_real_complex]
    have hint_r : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1)) (Ioo (0 : ℝ) 2) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr (by linarith)
    refine hint_r.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hy0 : 0 < y := hy.1
    simp only [Nat.reduceSubDiff, pow_one, smul_eq_mul]
    calc
      y ^ (c - 1) = y ^ (1 + (c - 2)) := by congr 1; ring
      _ = y ^ (1 : ℝ) * y ^ (c - 2) := Real.rpow_add hy0 1 (c - 2)
      _ = y * y ^ (c - 2) := by rw [Real.rpow_one]
  have hshift_lt : ∫⁻ z₀ in ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - z₀‖ ^ (c - 2)) ∂volume < ⊤ := by
    have hmap : ∫⁻ z₀ in ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - z₀‖ ^ (c - 2)) ∂volume ≤
        ∫⁻ w in ball (0 : ℂ) 2, ENNReal.ofReal (‖w‖ ^ (c - 2)) ∂volume := by
      have hemb : MeasurableEmbedding (fun z₀ : ℂ ↦ (1 : ℂ) - z₀) :=
        (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding
      have hmp : MeasurePreserving (fun z₀ : ℂ ↦ (1 : ℂ) - z₀) volume volume :=
        Measure.measurePreserving_sub_left volume (1 : ℂ)
      rw [← lintegral_indicator measurableSet_ball, ← hmp.lintegral_comp_emb hemb,
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun z₀ ↦ ?_
      by_cases h1z : (1 : ℂ) - z₀ ∈ ball (0 : ℂ) 1
      · have hw_mem : z₀ ∈ ball (0 : ℂ) 2 := by
          rw [mem_ball_zero_iff] at h1z ⊢
          calc
            ‖z₀‖ = ‖(1 : ℂ) - ((1 : ℂ) - z₀)‖ := by ring_nf
            _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - z₀‖ := norm_sub_le _ _
            _ < 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
        rw [indicator_of_mem h1z, indicator_of_mem hw_mem, sub_sub_cancel]
      · rw [indicator_of_notMem h1z]; exact zero_le
    refine lt_of_le_of_lt hmap ?_
    have hfin := h1d_int.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    simpa [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hfin
  calc
    ∫⁻ z₀ in ball (0 : ℂ) 1,
        ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ m * ‖1 - z₀‖ ^ (-(s + 1))) ∂volume
      ≤ ∫⁻ z₀ in ball (0 : ℂ) 1,
          ENNReal.ofReal ((2 : ℝ) ^ m) * ENNReal.ofReal (‖1 - z₀‖ ^ (c - 2)) ∂volume :=
        setLIntegral_mono' measurableSet_ball hdom
    _ = ENNReal.ofReal ((2 : ℝ) ^ m) *
          ∫⁻ z₀ in ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - z₀‖ ^ (c - 2)) ∂volume :=
        lintegral_const_mul _ ((continuous_const.sub continuous_id).norm.measurable.pow_const
          _).ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hshift_lt

private lemma uniformSphereMeasure_singleton_eq_zero {n : ℕ} [NeZero n]
    (e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
      ({e₀} : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)) = 0 := by
  let E := EuclideanSpace ℂ (Fin n)
  have : Nontrivial E := ⟨⟨(e₀ : E), 0, by
    intro h0; have := congrArg norm h0; rw [mem_sphere_zero_iff_norm.mp e₀.2, norm_zero] at this
    norm_num at this⟩⟩
  rw [TauCeti.Probability.uniformSphereMeasure_apply, ENNReal.div_eq_zero_iff]
  left
  rw [Measure.toSphere_apply' volume (measurableSet_singleton e₀)]
  simp only [Set.image_singleton]
  change (Module.finrank ℝ E : ℝ≥0∞) * volume ((Ioo (0 : ℝ) 1) • ({(e₀ : E)} : Set E)) = 0
  rw [mul_eq_zero]
  right
  let S : Submodule ℝ E := Submodule.span ℝ {(e₀ : E)}
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hfin1 : Module.finrank ℝ S = 1 := finrank_span_singleton (by
      intro h0; have := congrArg norm h0; rw [mem_sphere_zero_iff_norm.mp e₀.2, norm_zero] at this
      norm_num at this)
    have hfinE : Module.finrank ℝ S = 2 * n := by
      rw [htop, finrank_top, finrank_real_euclideanComplex]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  have hsub : (Ioo (0 : ℝ) 1) • ({(e₀ : E)} : Set E) ⊆ (S : Set E) := by
    rintro x hx
    rcases Set.mem_smul.mp hx with ⟨t, _, y, hy, rfl⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact Submodule.smul_mem S t (Submodule.subset_span (Set.mem_singleton _))
  exact measure_mono_null hsub (Measure.addHaar_submodule volume S hS_ne_top)

private lemma lintegral_sphere_one_sub_coord_zero_lt_top {n : ℕ} [NeZero n] {c : ℝ}
    (hc : 0 < c) (hcn : c < (n : ℝ)) :
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (‖1 - (η : EuclideanSpace ℂ (Fin n)).ofLp i₀‖ ^ (c - (n : ℝ)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) < ⊤ := by
  intro i₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let E := EuclideanSpace ℂ (Fin (m + 1))
  let s : ℝ := (m + 1 : ℕ) - c
  have hs_pos : 0 < s := by dsimp [s]; push_cast at hcn ⊢; linarith
  let c₀ : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) * (5 / 4 : ℝ) ^ (-(s + 1))
  have hc₀_pos : 0 < c₀ := by positivity
  have hray : ∀ η : Metric.sphere (0 : E) 1, (η : E).ofLp i₀ ≠ 1 →
      ENNReal.ofReal (‖1 - (η : E).ofLp i₀‖ ^ (-s)) ≤
        ENNReal.ofReal c₀⁻¹ *
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) := by
    intro η hne1
    let w : ℂ := (η : E).ofLp i₀
    have hw_le : ‖w‖ ≤ 1 :=
      (PiLp.norm_apply_le (η : E) i₀).trans (mem_sphere_zero_iff_norm.mp η.2).le
    set d : ℝ := ‖1 - w‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne1))
    have hd_le : d ≤ 2 := (norm_sub_le (1 : ℂ) w).trans (by rw [norm_one]; linarith)
    let Iw : Set ℝ := Ioo (1 - d / 4) 1
    have hIw_sub : Iw ⊆ Ioo (0 : ℝ) 1 := by
      intro t ht
      have ht' : 1 - d / 4 < t ∧ t < 1 := mem_Ioo.mp ht
      exact ⟨by linarith, ht'.2⟩
    have hpt : ∀ t ∈ Iw,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m + 1) * ((5 / 4 : ℝ) * d) ^ (-(s + 1))) ≤
          ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) := by
      intro t ht
      have ht' : 1 - d / 4 < t ∧ t < 1 := mem_Ioo.mp ht
      apply ENNReal.ofReal_le_ofReal
      have ht_pos : 0 < t := by linarith [ht'.1]
      have hpow_ge : (1 / 2 : ℝ) ^ (2 * m + 1) ≤ t ^ (2 * m + 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [ht'.1]) _
      have h1tw_pos : 0 < ‖1 - (t • (η : E)).ofLp i₀‖ := by
        have htri : ‖(1 : ℂ)‖ - ‖(t • (η : E)).ofLp i₀‖ ≤ ‖1 - (t • (η : E)).ofLp i₀‖ :=
          norm_sub_norm_le _ _
        have hnorm_t : ‖(t • (η : E)).ofLp i₀‖ ≤ t := by
          rw [PiLp.smul_apply, Complex.real_smul, norm_mul, Complex.norm_of_nonneg ht_pos.le]
          nlinarith
        rw [norm_one] at htri; linarith [ht'.2]
      have h1tw_le : ‖1 - (t • (η : E)).ofLp i₀‖ ≤ (5 / 4 : ℝ) * d := by
        have hdecomp : 1 - (t • (η : E)).ofLp i₀ = (1 - w) + ((1 - t : ℝ) : ℂ) * w := by
          rw [PiLp.smul_apply, Complex.real_smul]; dsimp [w]; push_cast; ring
        calc
          ‖1 - (t • (η : E)).ofLp i₀‖ = ‖(1 - w) + ((1 - t : ℝ) : ℂ) * w‖ := by rw [hdecomp]
          _ ≤ ‖1 - w‖ + ‖((1 - t : ℝ) : ℂ) * w‖ :=
              norm_add_le (1 - w) (((1 - t : ℝ) : ℂ) * w)
          _ = d + (1 - t) * ‖w‖ := by
              rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht'.2.le)]
          _ ≤ d + (d / 4) * 1 := by nlinarith [ht'.1, sub_nonneg.mpr ht'.2.le]
          _ = (5 / 4 : ℝ) * d := by ring
      exact mul_le_mul hpow_ge (Real.rpow_le_rpow_of_nonpos h1tw_pos h1tw_le (by linarith))
        (by positivity) (by positivity)
    have hlow : ENNReal.ofReal (d / 4) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m + 1) * ((5 / 4 : ℝ) * d) ^ (-(s + 1))) ≤
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) := by
      calc
        ENNReal.ofReal (d / 4) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m + 1) * ((5 / 4 : ℝ) * d) ^ (-(s + 1)))
          = ∫⁻ _ in Iw,
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m + 1) * ((5 / 4 : ℝ) * d) ^ (-(s + 1))) := by
            rw [setLIntegral_const, Real.volume_Ioo,
              show 1 - (1 - d / 4) = d / 4 by ring, mul_comm]
        _ ≤ ∫⁻ t in Iw,
              ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) :=
            setLIntegral_mono' measurableSet_Ioo hpt
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) :=
            lintegral_mono_set hIw_sub
    have hcalc : (d / 4) * ((1 / 2 : ℝ) ^ (2 * m + 1) * ((5 / 4 : ℝ) * d) ^ (-(s + 1))) =
        c₀ * d ^ (-s) := by
      rw [Real.mul_rpow (by norm_num) hd_pos.le]
      have hd_pow : d * d ^ (-(s + 1)) = d ^ (-s) := by
        calc
          d * d ^ (-(s + 1)) = d ^ (1 : ℝ) * d ^ (-(s + 1)) := by rw [Real.rpow_one]
          _ = d ^ (1 + -(s + 1)) := (Real.rpow_add hd_pos _ _).symm
          _ = d ^ (-s) := by congr 1; ring
      calc
        (d / 4) * ((1 / 2 : ℝ) ^ (2 * m + 1) * ((5 / 4 : ℝ) ^ (-(s + 1)) * d ^ (-(s + 1))))
          = c₀ * (d * d ^ (-(s + 1))) := by dsimp [c₀]; ring
        _ = c₀ * d ^ (-s) := by rw [hd_pow]
    rw [← ENNReal.ofReal_mul (by positivity), hcalc, ENNReal.ofReal_mul hc₀_pos.le] at hlow
    calc
      ENNReal.ofReal (d ^ (-s)) = (ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal c₀) *
          ENNReal.ofReal (d ^ (-s)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀_pos.le),
          inv_mul_cancel₀ hc₀_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * ENNReal.ofReal (d ^ (-s))) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal c₀⁻¹ *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) :=
        mul_le_mul_right hlow (ENNReal.ofReal c₀⁻¹)
  let e₀ : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single i₀ 1, mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one i₀)⟩
  have hne_of_ne : ∀ η : Metric.sphere (0 : E) 1, η ≠ e₀ → (η : E).ofLp i₀ ≠ 1 := by
    intro η hne h1
    apply hne; apply Subtype.ext; ext j
    by_cases hj : j = i₀
    · subst hj; simpa [e₀] using h1
    · have hsum := EuclideanSpace.norm_sq_eq (η : E)
      rw [mem_sphere_zero_iff_norm.mp η.2, one_pow] at hsum
      have hsplit : ∑ i : Fin (m + 1), ‖(η : E).ofLp i‖ ^ 2 =
          ‖(η : E).ofLp i₀‖ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, ‖(η : E).ofLp i‖ ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      rw [hsplit, h1, norm_one, one_pow] at hsum
      have hrest : ∑ i ∈ Finset.univ.erase i₀, ‖(η : E).ofLp i‖ ^ 2 = 0 := by linarith
      have hj_sq : ‖(η : E).ofLp j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      simpa [e₀, hj] using norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
  have hae : ∀ᵐ η : Metric.sphere (0 : E) 1 ∂TauCeti.Probability.uniformSphereMeasure E,
      ENNReal.ofReal (‖1 - (η : E).ofLp i₀‖ ^ (c - ((m + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal c₀⁻¹ *
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))) := by
    rw [ae_iff]
    refine measure_mono_null (fun η hη ↦ ?_) (uniformSphereMeasure_singleton_eq_zero e₀)
    rw [Set.mem_ofPred_eq] at hη; rw [Set.mem_singleton_iff]
    by_contra hne; apply hη
    have hexp : c - ((m + 1 : ℕ) : ℝ) = -s := by dsimp [s]; ring
    rw [hexp]; exact hray η (hne_of_ne η hne)
  have hmono := lintegral_mono_ae hae
  rw [lintegral_const_mul' (μ := TauCeti.Probability.uniformSphereMeasure E)
    (ENNReal.ofReal c₀⁻¹) _ ENNReal.ofReal_ne_top] at hmono
  have hball_rel :
      (∫⁻ η : Metric.sphere (0 : E) 1,
          (∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1))))
          ∂TauCeti.Probability.uniformSphereMeasure E) =
        ((volume : Measure E).toSphere univ)⁻¹ *
          ∫⁻ z in ball (0 : E) 1,
            ENNReal.ofReal (‖1 - z.ofLp i₀‖ ^ (-((m + 1 : ℕ) - c + 1))) ∂volume := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul]
    congr 1
    let Fb : E → ℝ≥0∞ :=
      (ball (0 : E) 1).indicator (fun z ↦ ENNReal.ofReal (‖1 - z.ofLp i₀‖ ^ (-(s + 1))))
    have hFb_meas : Measurable Fb :=
      ((continuous_const.sub
        (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℂ) i₀)).norm.measurable.pow_const
          _).ennreal_ofReal.indicator measurableSet_ball
    have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E))
      hFb_meas
    rw [lintegral_indicator measurableSet_ball, finrank_real_euclideanComplex (m + 1),
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hpolar
    rw [show (-((m + 1 : ℕ) - c + 1) : ℝ) = -(s + 1) from rfl, hpolar]
    refine lintegral_congr fun η ↦ ?_
    have hL : (∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1)))) =
        ∫⁻ t, (Ioo (0 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (2 * m + 1) * ‖1 - (t • (η : E)).ofLp i₀‖ ^ (-(s + 1)))) t :=
      (lintegral_indicator measurableSet_Ioo _).symm
    have hR : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * m + 1)) * Fb (t • (η : E))) =
        ∫⁻ t, (Ioi (0 : ℝ)).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (2 * m + 1)) * Fb (t • (η : E))) t :=
      (lintegral_indicator measurableSet_Ioi _).symm
    rw [hL, hR]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht0 : 0 < t
    · by_cases ht1 : t < 1
      · have hmem_ball : t • (η : E) ∈ ball (0 : E) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le,
            mem_sphere_zero_iff_norm.mp η.2, mul_one]; exact ht1
        rw [indicator_of_mem (mem_Ioo.mpr ⟨ht0, ht1⟩), indicator_of_mem (mem_Ioi.mpr ht0)]
        dsimp only [Fb]; rw [indicator_of_mem hmem_ball, ← ENNReal.ofReal_mul (pow_nonneg ht0.le _)]
      · have hnot_ball : t • (η : E) ∉ ball (0 : E) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le,
            mem_sphere_zero_iff_norm.mp η.2, mul_one]; exact ht1
        rw [indicator_of_notMem (fun h : t ∈ Ioo 0 1 ↦ ht1 (mem_Ioo.mp h).2),
          indicator_of_mem (mem_Ioi.mpr ht0)]
        dsimp only [Fb]; rw [indicator_of_notMem hnot_ball, mul_zero]
    · rw [indicator_of_notMem (fun h : t ∈ Ioo 0 1 ↦ ht0 (mem_Ioo.mp h).1),
        indicator_of_notMem (fun h : t ∈ Ioi 0 ↦ ht0 (mem_Ioi.mp h))]
  have hnorm_lt : ((volume : Measure E).toSphere univ)⁻¹ < ⊤ := by
    have hp : TauCeti.Probability.uniformSphereMeasure E univ = 1 := measure_univ
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul] at hp
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.top_mul] at hp
    · exact ENNReal.top_ne_one hp
    · intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp
  refine lt_of_le_of_lt hmono ?_; rw [hball_rel]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hnorm_lt (lintegral_ball_one_sub_coord_zero_lt_top hc))

private lemma one_sub_inner_unitBallMobius_sphere {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ unitBall n)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    1 - inner ℂ a (unitBallMobius a (η : EuclideanSpace ℂ (Fin n))) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - inner ℂ a (η : EuclideanSpace ℂ (Fin n))) := by
  rw [unitBall_def] at ha
  have hη : (η : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall 0 1 := sphere_subset_closedBall η.2
  have hw : unitBallMobius a (η : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall 0 1 :=
    mapsTo_closedBall_unitBallMobius ha hη
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall 0 1 :=
    mem_closedBall_self zero_le_one
  have hid := one_sub_inner_unitBallMobius ha hw h0
  rw [unitBallMobius_zero_right, unitBallMobius_unitBallMobius_closedBall ha hη] at hid
  simp only [inner_zero_left, sub_zero, mul_one] at hid
  have hd_mob : 1 - inner ℂ a (unitBallMobius a (η : EuclideanSpace ℂ (Fin n))) ≠ 0 :=
    one_sub_inner_ne_zero_of_mem_ball_closedBall ha hw
  have hd_eta : 1 - inner ℂ a (η : EuclideanSpace ℂ (Fin n)) ≠ 0 :=
    one_sub_inner_ne_zero_of_mem_ball_closedBall ha hη
  rw [eq_div_iff hd_eta]
  have hid' : (1 - inner ℂ a (η : EuclideanSpace ℂ (Fin n))) *
      (1 - inner ℂ a (unitBallMobius a (η : EuclideanSpace ℂ (Fin n)))) =
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [hid, mul_comm]; exact mul_div_cancel₀ _ hd_mob
  simpa [mul_comm] using hid'

/-- **Forelli--Rudin sphere integral estimate**: for $c > 0$, there exists $C > 0$ (depending
only on $n$ and $c$) such that for all $a \in \mathbb{B}_n$,
$$\int_{\mathbb{S}_n} \|1 - \langle a, \zeta \rangle\|^{-n - c} \, \mathrm{d}\sigma(\zeta)
  \le C (1 - \|a\|^2)^{-c}.$$ -/
theorem forelliRudin_sphere_integral_le {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {a : EuclideanSpace ℂ (Fin n)}, a ∈ unitBall n →
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ‖1 - inner ℂ a (ζ : EuclideanSpace ℂ (Fin n))‖ ^ (-(n : ℝ) - c)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ≤
        C * (1 - ‖a‖ ^ 2) ^ (-c) := by
  let E := EuclideanSpace ℂ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have hchange : ∀ {a : E} (ha : a ∈ unitBall n),
      (∫ ζ : Metric.sphere (0 : E) 1,
          ‖1 - inner ℂ a (ζ : E)‖ ^ (-(n : ℝ) - c) ∂σ) =
        (1 - ‖a‖ ^ 2) ^ (-c) *
          ∫ η : Metric.sphere (0 : E) 1,
            ‖1 - inner ℂ a (η : E)‖ ^ (c - (n : ℝ)) ∂σ := by
    intro a ha
    have ha_ball : a ∈ Metric.ball (0 : E) 1 := by rwa [unitBall_def] at ha
    have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
    have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    rw [integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel ha_ball
      (fun ζ : Metric.sphere (0 : E) 1 ↦ ‖1 - inner ℂ a (ζ : E)‖ ^ (-(n : ℝ) - c)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hη_closed : (η : E) ∈ Metric.closedBall 0 1 := sphere_subset_closedBall η.2
    have h1η_pos : 0 < ‖1 - inner ℂ a (η : E)‖ :=
      norm_pos_iff.mpr (one_sub_inner_ne_zero_of_mem_ball_closedBall ha_ball hη_closed)
    have hnorm_symm : ‖1 - inner ℂ (η : E) a‖ = ‖1 - inner ℂ a (η : E)‖ := by
      have hconj : starRingEnd ℂ (1 - inner ℂ a (η : E)) = 1 - inner ℂ (η : E) a := by
        simp [inner_conj_symm]
      rw [← hconj, Complex.norm_conj]
    dsimp only
    rw [coe_unitBallMobiusSphere, one_sub_inner_unitBallMobius_sphere ha η, norm_div,
      Complex.norm_of_nonneg h1a_pos.le, Real.div_rpow h1a_pos.le h1η_pos.le,
      poissonSzegoKernel_def, hnorm_symm, div_pow,
      ← Real.rpow_natCast (1 - ‖a‖ ^ 2) n,
      ← Real.rpow_natCast (‖1 - inner ℂ a (η : E)‖ ^ 2) n,
      ← Real.rpow_natCast ‖1 - inner ℂ a (η : E)‖ 2,
      ← Real.rpow_mul h1η_pos.le]
    have hnum : (1 - ‖a‖ ^ 2) ^ (-(n : ℝ) - c) * (1 - ‖a‖ ^ 2) ^ (n : ℝ) =
        (1 - ‖a‖ ^ 2) ^ (-c) := by
      rw [← Real.rpow_add h1a_pos]; congr 1; ring
    have hden : (‖1 - inner ℂ a (η : E)‖ ^ (-(n : ℝ) - c) *
        ‖1 - inner ℂ a (η : E)‖ ^ ((2 : ℝ) * (n : ℝ)))⁻¹ =
          ‖1 - inner ℂ a (η : E)‖ ^ (c - (n : ℝ)) := by
      rw [← Real.rpow_add h1η_pos, ← Real.rpow_neg h1η_pos.le]; congr 1; ring
    calc
      (1 - ‖a‖ ^ 2) ^ (-(n : ℝ) - c) / ‖1 - inner ℂ a (η : E)‖ ^ (-(n : ℝ) - c) *
          ((1 - ‖a‖ ^ 2) ^ (n : ℝ) / ‖1 - inner ℂ a (η : E)‖ ^ ((2 : ℝ) * (n : ℝ)))
        = ((1 - ‖a‖ ^ 2) ^ (-(n : ℝ) - c) * (1 - ‖a‖ ^ 2) ^ (n : ℝ)) *
            (‖1 - inner ℂ a (η : E)‖ ^ (-(n : ℝ) - c) *
              ‖1 - inner ℂ a (η : E)‖ ^ ((2 : ℝ) * (n : ℝ)))⁻¹ := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (1 - ‖a‖ ^ 2) ^ (-c) * ‖1 - inner ℂ a (η : E)‖ ^ (c - (n : ℝ)) := by rw [hnum, hden]
  by_cases hcn : (n : ℝ) ≤ c
  · refine ⟨(2 : ℝ) ^ (c - (n : ℝ)), by positivity, fun {a} ha ↦ ?_⟩
    rw [hchange ha, mul_comm]
    have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
    have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1a_pos.le _)
    have hpt : ∀ η : Metric.sphere (0 : E) 1,
        ‖1 - inner ℂ a (η : E)‖ ^ (c - (n : ℝ)) ≤ (2 : ℝ) ^ (c - (n : ℝ)) := by
      intro η
      have hle2 : ‖1 - inner ℂ a (η : E)‖ ≤ 2 := by
        calc
          ‖1 - inner ℂ a (η : E)‖ ≤ ‖(1 : ℂ)‖ + ‖inner ℂ a (η : E)‖ := norm_sub_le _ _
          _ ≤ 1 + ‖a‖ * ‖(η : E)‖ := by rw [norm_one]; gcongr; exact norm_inner_le_norm _ _
          _ ≤ 2 := by rw [mem_sphere_zero_iff_norm.mp η.2]; nlinarith [norm_nonneg a]
      exact Real.rpow_le_rpow (norm_nonneg _) hle2 (sub_nonneg.mpr hcn)
    calc
      ∫ η : Metric.sphere (0 : E) 1, ‖1 - inner ℂ a (η : E)‖ ^ (c - (n : ℝ)) ∂σ
        ≤ ∫ _ : Metric.sphere (0 : E) 1, (2 : ℝ) ^ (c - (n : ℝ)) ∂σ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (integrable_const _) (ae_of_all _ hpt)
      _ = (2 : ℝ) ^ (c - (n : ℝ)) := by simp [σ]
  · push Not at hcn
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let e₀ : E := EuclideanSpace.single i₀ 1
    let s : ℝ := (n : ℝ) - c
    have hs_pos : 0 < s := sub_pos.mpr hcn
    have hlt_top : ∫⁻ η : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (‖1 - (η : E).ofLp i₀‖ ^ (c - (n : ℝ))) ∂σ < ⊤ :=
      lintegral_sphere_one_sub_coord_zero_lt_top (n := n) hc hcn
    have hint_e₀ : Integrable
        (fun η : Metric.sphere (0 : E) 1 ↦ ‖1 - (η : E).ofLp i₀‖ ^ (c - (n : ℝ))) σ := by
      refine ⟨?_, ?_⟩
      · exact (((continuous_const.sub
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) i₀).comp
            continuous_subtype_val)).norm).measurable.pow_const _).aestronglyMeasurable
      · rw [hasFiniteIntegral_iff_eNorm]
        simpa [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hlt_top
    let I₀ : ℝ := ∫ η : Metric.sphere (0 : E) 1, ‖1 - (η : E).ofLp i₀‖ ^ (c - (n : ℝ)) ∂σ
    let e₀_sph : Metric.sphere (0 : E) 1 :=
      ⟨e₀, mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one i₀)⟩
    have hae_ne : ∀ᵐ η : Metric.sphere (0 : E) 1 ∂σ, (η : E).ofLp i₀ ≠ 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun η hη ↦ ?_) (uniformSphereMeasure_singleton_eq_zero e₀_sph)
      rw [Set.mem_ofPred_eq, Classical.not_not] at hη
      rw [Set.mem_singleton_iff]
      apply Subtype.ext; ext j
      by_cases hj : j = i₀
      · subst hj; simpa [e₀_sph, e₀] using hη
      · have hsum := EuclideanSpace.norm_sq_eq (η : E)
        rw [mem_sphere_zero_iff_norm.mp η.2, one_pow] at hsum
        have hsplit : ∑ i : Fin n, ‖(η : E).ofLp i‖ ^ 2 =
            ‖(η : E).ofLp i₀‖ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, ‖(η : E).ofLp i‖ ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        rw [hsplit, hη, norm_one, one_pow] at hsum
        have hrest : ∑ i ∈ Finset.univ.erase i₀, ‖(η : E).ofLp i‖ ^ 2 = 0 := by linarith
        have hj_sq : ‖(η : E).ofLp j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        simpa [e₀_sph, e₀, hj] using norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
    have hI₀_pos : 0 < I₀ := by
      have ha_e₀ : (1 / 2 : ℝ) • e₀ ∈ unitBall n := by
        rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
          norm_euclideanSpace_single_one]; norm_num
      have hint_half := integrable_norm_one_sub_inner_rpow_sphere ha_e₀ (c - (n : ℝ))
      have hpos_half : 0 < ∫ ζ : Metric.sphere (0 : E) 1,
          ‖1 - inner ℂ ((1 / 2 : ℝ) • e₀) (ζ : E)‖ ^ (c - (n : ℝ)) ∂σ := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_half]
        have hsupp : Function.support (fun ζ : Metric.sphere (0 : E) 1 ↦
            ‖1 - inner ℂ ((1 / 2 : ℝ) • e₀) (ζ : E)‖ ^ (c - (n : ℝ))) = Set.univ := by
          ext ζ; simp only [Function.mem_support, Set.mem_univ, iff_true]
          refine (Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) _).ne'
          rw [unitBall_def] at ha_e₀
          exact one_sub_inner_ne_zero_of_mem_ball_closedBall ha_e₀ (sphere_subset_closedBall ζ.2)
        rw [hsupp, measure_univ]; exact zero_lt_one
      have hle_I₀ : ∫ ζ : Metric.sphere (0 : E) 1,
            ‖1 - inner ℂ ((1 / 2 : ℝ) • e₀) (ζ : E)‖ ^ (c - (n : ℝ)) ∂σ ≤
          (2 : ℝ) ^ s * I₀ := by
        rw [← integral_const_mul]
        refine integral_mono_ae hint_half (hint_e₀.const_mul _) ?_
        filter_upwards [hae_ne] with η hη1
        have hinner_eq : inner ℂ ((1 / 2 : ℝ) • e₀) (η : E) =
            ((1 / 2 : ℝ) : ℂ) * (η : E).ofLp i₀ := by
          rw [← ofReal_smul_eq, inner_smul_left, Complex.conj_ofReal]
          exact congrArg (((1 / 2 : ℝ) : ℂ) * ·) (inner_euclideanSpace_single_one_left i₀ (η : E))
        rw [hinner_eq]
        have hw_le : ‖(η : E).ofLp i₀‖ ≤ 1 :=
          (PiLp.norm_apply_le (η : E) i₀).trans (mem_sphere_zero_iff_norm.mp η.2).le
        have h1w_pos : 0 < ‖1 - (η : E).ofLp i₀‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hη1))
        have hge := norm_one_sub_smul_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hw_le
        have hexp : c - (n : ℝ) = -s := by dsimp [s]; ring
        rw [hexp]
        calc
          ‖1 - ((1 / 2 : ℝ) : ℂ) * (η : E).ofLp i₀‖ ^ (-s)
            ≤ ((1 / 2 : ℝ) * ‖1 - (η : E).ofLp i₀‖) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr hs_pos.le)
          _ = (1 / 2 : ℝ) ^ (-s) * ‖1 - (η : E).ofLp i₀‖ ^ (-s) :=
              Real.mul_rpow (by norm_num) h1w_pos.le
          _ = (2 : ℝ) ^ s * ‖1 - (η : E).ofLp i₀‖ ^ (-s) := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      have h2s : 0 < (2 : ℝ) ^ s := by positivity
      nlinarith
    refine ⟨(2 : ℝ) ^ s * I₀, mul_pos (by positivity) hI₀_pos, fun {a} ha ↦ ?_⟩
    rw [hchange ha, mul_comm]
    have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
    have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1a_pos.le _)
    obtain ⟨U, hU⟩ := exists_unitary_apply_eq_norm_smul a
    let UR : E ≃ₗᵢ[ℝ] E :=
      { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ, norm_map' := U.norm_map }
    have hUR : ∀ x ∈ Metric.sphere (0 : E) 1, UR x ∈ Metric.sphere (0 : E) 1 :=
      fun x hx ↦ by simpa using hx
    have hUR_symm : ∀ x ∈ Metric.sphere (0 : E) 1,
        UR.symm x ∈ Metric.sphere (0 : E) 1 := fun x hx ↦ by simpa using hx
    let eU_symm : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
      { toFun := Subtype.map UR.symm hUR_symm
        invFun := Subtype.map UR hUR
        left_inv := fun x ↦ Subtype.ext (UR.apply_symm_apply x)
        right_inv := fun x ↦ Subtype.ext (UR.symm_apply_apply x)
        measurable_toFun := UR.symm.continuous.measurable.subtype_map hUR_symm
        measurable_invFun := UR.continuous.measurable.subtype_map hUR }
    have hrot : (∫ η : Metric.sphere (0 : E) 1, ‖1 - inner ℂ a (η : E)‖ ^ (c - (n : ℝ)) ∂σ) =
        ∫ η : Metric.sphere (0 : E) 1,
          ‖1 - (‖a‖ : ℂ) * (η : E).ofLp i₀‖ ^ (c - (n : ℝ)) ∂σ := by
      have hmap : σ.map eU_symm = σ := UR.symm.map_uniformSphereMeasure
      conv_lhs => rw [← hmap]
      rw [eU_symm.measurableEmbedding.integral_map]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      have hUe : U (eU_symm η : E) = (η : E) := UR.apply_symm_apply (η : E)
      have hinner_U : inner ℂ a (eU_symm η : E) = (‖a‖ : ℂ) * (η : E).ofLp i₀ := by
        rw [← U.inner_map_map a (eU_symm η : E), hU, hUe, inner_smul_left, Complex.conj_ofReal]
        exact congrArg ((‖a‖ : ℂ) * ·) (inner_euclideanSpace_single_one_left i₀ (η : E))
      dsimp only; rw [hinner_U]
    rw [hrot, ← integral_const_mul]
    have hint_a : Integrable (fun η : Metric.sphere (0 : E) 1 ↦
        ‖1 - (‖a‖ : ℂ) * (η : E).ofLp i₀‖ ^ (c - (n : ℝ))) σ := by
      have ha_e₀ : (‖a‖ : ℝ) • e₀ ∈ unitBall n := by
        rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg (norm_nonneg a),
          norm_euclideanSpace_single_one, mul_one]
        exact ha_lt
      have h0 := integrable_norm_one_sub_inner_rpow_sphere ha_e₀ (c - (n : ℝ))
      refine h0.congr (ae_of_all _ fun η ↦ ?_)
      dsimp only [e₀]
      rw [← ofReal_smul_eq, inner_smul_left, Complex.conj_ofReal,
        inner_euclideanSpace_single_one_left]
    refine integral_mono_ae hint_a (hint_e₀.const_mul _) ?_
    filter_upwards [hae_ne] with η hη1
    have hw_le : ‖(η : E).ofLp i₀‖ ≤ 1 :=
      (PiLp.norm_apply_le (η : E) i₀).trans (mem_sphere_zero_iff_norm.mp η.2).le
    have h1w_pos : 0 < ‖1 - (η : E).ofLp i₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hη1))
    have hge := norm_one_sub_smul_ge_half (norm_nonneg a) ha_lt.le hw_le
    have hexp : c - (n : ℝ) = -s := by dsimp [s]; ring
    rw [hexp]
    calc
      ‖1 - (‖a‖ : ℂ) * (η : E).ofLp i₀‖ ^ (-s)
        ≤ ((1 / 2 : ℝ) * ‖1 - (η : E).ofLp i₀‖) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr hs_pos.le)
      _ = (1 / 2 : ℝ) ^ (-s) * ‖1 - (η : E).ofLp i₀‖ ^ (-s) :=
          Real.mul_rpow (by norm_num) h1w_pos.le
      _ = (2 : ℝ) ^ s * ‖1 - (η : E).ofLp i₀‖ ^ (-s) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- **Forelli--Rudin ball integral estimate**: for $t > -1$ and $c > 0$, there exists $C > 0$
(depending only on $n$, $t$, and $c$) such that for all $a \in \mathbb{B}_n$,
$$\int_{\mathbb{B}_n} (1 - \|z\|^2)^t \|1 - \langle a, z \rangle\|^{-n - 1 - t - c} \,
    \mathrm{d}v(z) \le C (1 - \|a\|^2)^{-c}.$$ -/
theorem forelliRudin_ball_integral_le {n : ℕ} [NeZero n] {t c : ℝ}
    (ht : -1 < t) (hc : 0 < c) :
    ∃ C > 0, ∀ {a : EuclideanSpace ℂ (Fin n)}, a ∈ unitBall n →
      ∫ z, (1 - ‖z‖ ^ 2) ^ t *
          ‖1 - inner ℂ a z‖ ^ (-(n : ℝ) - 1 - t - c)
          ∂normalizedBallVolume n ≤
        C * (1 - ‖a‖ ^ 2) ^ (-c) := by
  let E := EuclideanSpace ℂ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have htc_pos : 0 < 1 + t + c := by linarith
  obtain ⟨C₁, hC₁_pos, hsph⟩ := forelliRudin_sphere_integral_le (n := n) htc_pos
  have hint_v :
      IntegrableOn (fun v : ℝ ↦ v ^ t * (v + 1) ^ (-(1 + t + c))) (Ioi (0 : ℝ)) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have h01 : IntegrableOn (fun v : ℝ ↦ v ^ t) (Ioo (0 : ℝ) 1) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ht
      refine h01.mono' ?_ ?_
      · exact (measurable_id.pow_const t |>.mul
          ((measurable_id.add measurable_const).pow_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _)
          (Real.rpow_nonneg (by linarith [hv.1]) _))]
        have hvp : (v + 1) ^ (-(1 + t + c)) ≤ 1 := by
          calc
            (v + 1) ^ (-(1 + t + c)) ≤ (1 : ℝ) ^ (-(1 + t + c)) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hv.1]) (by linarith)
            _ = 1 := Real.one_rpow _
        exact mul_le_of_le_one_right (Real.rpow_nonneg hv.1.le _) hvp
    · have h1inf : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 + c))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine h1inf.mono' ?_ ?_
      · exact (measurable_id.pow_const t |>.mul
          ((measurable_id.add measurable_const).pow_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv0 : 0 < v := zero_lt_one.trans hv
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _)
          (Real.rpow_nonneg (by linarith [show (0 : ℝ) < v from hv0]) _))]
        have hvp : (v + 1) ^ (-(1 + t + c)) ≤ v ^ (-(1 + t + c)) :=
          Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by linarith)
        calc
          v ^ t * (v + 1) ^ (-(1 + t + c)) ≤ v ^ t * v ^ (-(1 + t + c)) :=
            mul_le_mul_of_nonneg_left hvp (Real.rpow_nonneg hv0.le _)
          _ = v ^ (t + -(1 + t + c)) := (Real.rpow_add hv0 _ _).symm
          _ = v ^ (-(1 + c)) := by congr 1; ring
  let I_v : ℝ := ∫ v in Ioi (0 : ℝ), v ^ t * (v + 1) ^ (-(1 + t + c))
  have hIv_pos : 0 < I_v := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
        mul_nonneg (Real.rpow_nonneg hv.le _)
          (Real.rpow_nonneg (by linarith [show (0 : ℝ) < v from hv]) _)) hint_v]
    have hsupp :
        Function.support (fun v : ℝ ↦ v ^ t * (v + 1) ^ (-(1 + t + c))) ∩ Ioi 0 = Ioi 0 := by
      ext v; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]; constructor
      · rintro ⟨_, hv⟩; exact hv
      · intro hv
        exact ⟨(mul_pos (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos (by linarith) _)).ne', hv⟩
    rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  let V_ball : ℝ := (volume (ball (0 : E) 1)).toReal
  let S_vol : ℝ := ((volume : Measure E).toSphere univ).toReal
  have hV_pos : 0 < V_ball := by
    dsimp only [V_ball]
    rw [volume_euclideanComplex_ball_eq, ENNReal.toReal_ofReal (by positivity)]; positivity
  have hS_pos : 0 < S_vol := by
    dsimp only [S_vol]
    have hp : σ univ = 1 := measure_univ
    dsimp only [σ] at hp
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul] at hp
    have hne0 : (volume : Measure E).toSphere univ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp
    have hnetop : (volume : Measure E).toSphere univ ≠ ⊤ := by
      intro htop; rw [htop] at hp; simp at hp
    exact ENNReal.toReal_pos hne0 hnetop
  let C : ℝ := V_ball⁻¹ * (S_vol * C₁ * (2 : ℝ) ^ (1 + t + c) * I_v)
  refine ⟨C, by positivity, fun {a} ha ↦ ?_⟩
  have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [normalizedBallVolume_def, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change V_ball⁻¹ * ∫ z in ball (0 : E) 1,
      (1 - ‖z‖ ^ 2) ^ t * ‖1 - inner ℂ a z‖ ^ (-(n : ℝ) - 1 - t - c) ≤
    V_ball⁻¹ * (S_vol * C₁ * (2 : ℝ) ^ (1 + t + c) * I_v) * (1 - ‖a‖ ^ 2) ^ (-c)
  rw [mul_assoc (V_ball⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
  have hint_ball : IntegrableOn
      (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ t * ‖1 - inner ℂ a z‖ ^ (-(n : ℝ) - 1 - t - c))
      (ball (0 : E) 1) volume := by
    have hbd : ∀ z ∈ ball (0 : E) 1,
        ‖1 - inner ℂ a z‖ ^ (-(n : ℝ) - 1 - t - c) ≤ (1 - ‖a‖) ^ (-(n : ℝ) - 1 - t - c) := by
      intro z hz; rw [mem_ball_zero_iff] at hz
      have h1a_gt : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
      have hge : 1 - ‖a‖ ≤ ‖1 - inner ℂ a z‖ := by
        have htri : ‖(1 : ℂ)‖ - ‖inner ℂ a z‖ ≤ ‖1 - inner ℂ a z‖ := norm_sub_norm_le _ _
        have hin : ‖inner ℂ a z‖ ≤ ‖a‖ :=
          (norm_inner_le_norm a z).trans (by nlinarith [norm_nonneg a, norm_nonneg z])
        rw [norm_one] at htri; linarith
      exact Real.rpow_le_rpow_of_nonpos h1a_gt hge (by linarith)
    have hweighted : IntegrableOn
        (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ t * (1 - ‖a‖) ^ (-(n : ℝ) - 1 - t - c))
        (ball (0 : E) 1) volume := by
      have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure E))
        (f := fun y : ℝ ↦ (1 - y ^ 2) ^ t * (1 - ‖a‖) ^ (-(n : ℝ) - 1 - t - c))
        (c := (0 : E)) (r := 1)
      simp only [sub_zero] at hiff
      rw [hiff, finrank_real_euclideanComplex n]
      have h01 : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ t) (Ioo (0 : ℝ) 1) volume := by
        have hcomp : MeasurePreserving (fun y : ℝ ↦ 1 - y) volume volume :=
          Measure.measurePreserving_sub_left volume (1 : ℝ)
        have hbase : IntegrableOn (fun u : ℝ ↦ u ^ t) (Ioo (0 : ℝ) 1) volume :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ht
        have hemb : MeasurableEmbedding (fun y : ℝ ↦ 1 - y) :=
          (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have hpre : (fun y : ℝ ↦ 1 - y) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
          ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith
        have hind := (hcomp.integrable_comp_emb hemb).mpr
          ((integrable_indicator_iff measurableSet_Ioo).mpr hbase)
        refine hind.congr (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Ioo 0 1
        · have hy' : 1 - y ∈ Ioo 0 1 := by rw [← hpre] at hy; exact hy
          simp [indicator_of_mem hy, indicator_of_mem hy']
        · have hy' : 1 - y ∉ Ioo 0 1 := by rw [← hpre] at hy; exact hy
          simp [indicator_of_notMem hy, indicator_of_notMem hy']
      let M₀ : ℝ := max 1 (2 ^ t) * (1 - ‖a‖) ^ (-(n : ℝ) - 1 - t - c)
      refine (h01.const_mul M₀).mono' ?_ ?_
      · exact (((measurable_id.pow_const _).mul
          (((measurable_const.sub (measurable_id.pow_const 2)).pow_const t).mul
            measurable_const))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hy0 : 0 < y := hy.1; have hy1 : y < 1 := hy.2
        have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
        have h1y2_pos : 0 < 1 - y ^ 2 := by nlinarith
        rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        have hy_pow : y ^ (2 * n - 1) ≤ 1 := pow_le_one₀ hy0.le hy1.le
        have h1y2_pow : (1 - y ^ 2) ^ t ≤ (max 1 (2 ^ t)) * (1 - y) ^ t := by
          have hfac : 1 - y ^ 2 = (1 + y) * (1 - y) := by ring
          rw [hfac, Real.mul_rpow (by linarith) h1y_pos.le]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1y_pos.le _)
          by_cases ht0 : 0 ≤ t
          · exact le_trans (Real.rpow_le_rpow (by linarith) (by linarith) ht0) (le_max_right _ _)
          · push Not at ht0
            have hle1 : (1 + y) ^ t ≤ 1 := by
              calc
                (1 + y) ^ t ≤ (1 : ℝ) ^ t :=
                  Real.rpow_le_rpow_of_nonpos zero_lt_one
                    (by linarith [show (0 : ℝ) < y from hy0]) ht0.le
                _ = 1 := Real.one_rpow _
            exact hle1.trans (le_max_left _ _)
        calc
          y ^ (2 * n - 1) * ((1 - y ^ 2) ^ t * (1 - ‖a‖) ^ (-(n : ℝ) - 1 - t - c))
            ≤ 1 * ((max 1 (2 ^ t) * (1 - y) ^ t) * (1 - ‖a‖) ^ (-(n : ℝ) - 1 - t - c)) := by
              gcongr
          _ = M₀ * (1 - y) ^ t := by dsimp [M₀]; ring
    refine hweighted.mono' ?_ ?_
    · exact (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const t).mul
        ((continuous_const.sub (innerSL ℂ a).continuous).norm.measurable.pow_const
          _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
        rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1z_pos.le _) (Real.rpow_nonneg
        (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left (hbd z hz) (Real.rpow_nonneg h1z_pos.le _)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_real_euclideanComplex n]
  let A : ℝ := 1 - ‖a‖ ^ 2
  have hA_pos : 0 < A := h1a_pos
  have himg_mul : (fun v : ℝ ↦ A * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩; exact mul_pos hA_pos hv
    · intro hu; refine ⟨A⁻¹ * u, mul_pos (inv_pos.mpr hA_pos) hu, ?_⟩
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul]
  have hint_u :
      IntegrableOn (fun u : ℝ ↦ u ^ t * (u + A) ^ (-(1 + t + c))) (Ioi (0 : ℝ)) volume := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      (fun v _ ↦ (hasDerivAt_id v |>.const_mul A |>.hasDerivWithinAt))
      (fun x _ y _ hxy ↦ mul_left_cancel₀ hA_pos.ne' hxy)
      (fun u : ℝ ↦ u ^ t * (u + A) ^ (-(1 + t + c)))
    simp only [id_eq] at hiff
    rw [himg_mul] at hiff; rw [hiff]
    refine IntegrableOn.congr_fun (hint_v.const_mul (A ^ (-c)))
      (fun v hv ↦ ?_) measurableSet_Ioi
    have hv0 : 0 < v := hv; have hv1_pos : 0 < v + 1 := by linarith
    simp only [mul_one, smul_eq_mul, abs_of_pos hA_pos]
    rw [Real.mul_rpow hA_pos.le hv0.le, show A * v + A = A * (v + 1) by ring,
      Real.mul_rpow hA_pos.le hv1_pos.le]
    have hApow : A ^ t * A ^ (-(1 + t + c)) = A ^ (-1 - c) := by
      rw [← Real.rpow_add hA_pos]; congr 1; ring
    have hApow2 : A * A ^ (-1 - c) = A ^ (-c) := by
      have h1 : A ^ (1 : ℝ) * A ^ (-1 - c) = A ^ (-c) := by
        rw [← Real.rpow_add hA_pos]; congr 1; ring
      rwa [Real.rpow_one] at h1
    calc
      A ^ (-c) * (v ^ t * (v + 1) ^ (-(1 + t + c)))
        = (A * A ^ (-1 - c)) * (v ^ t * (v + 1) ^ (-(1 + t + c))) := by rw [← hApow2]
      _ = (A * (A ^ t * A ^ (-(1 + t + c)))) * (v ^ t * (v + 1) ^ (-(1 + t + c))) := by
          rw [hApow]
      _ = A * (A ^ t * v ^ t * (A ^ (-(1 + t + c)) * (v + 1) ^ (-(1 + t + c)))) := by ring
  have himg_sub : (fun r : ℝ ↦ 1 - r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      refine ⟨Real.sqrt (1 - u), ⟨Real.sqrt_pos.mpr h1u, ?_⟩, ?_⟩
      · calc
          Real.sqrt (1 - u) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1u.le (sub_lt_self 1 hu0)
          _ = 1 := Real.sqrt_one
      · dsimp only; rw [Real.sq_sqrt h1u.le]; ring
  have hint_r_dom : IntegrableOn
      (fun r : ℝ ↦ (2 * r) * ((1 - r ^ 2) ^ t * ((1 - r ^ 2) + A) ^ (-(1 + t + c))))
      (Ioo (0 : ℝ) 1) volume := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
      (fun r _ ↦ ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by
        dsimp at hxy
        exact (sq_eq_sq₀ hx.1.le hy.1.le).mp (by linarith))
      (fun u : ℝ ↦ u ^ t * (u + A) ^ (-(1 + t + c)))
    simp only [Pi.sub_apply] at hiff
    rw [himg_sub] at hiff
    have h01 := hiff.mp (hint_u.mono_set Ioo_subset_Ioi_self)
    refine h01.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, zero_sub, smul_eq_mul, abs_neg,
      abs_of_pos (by linarith [hr.1] : 0 < 2 * r)]
  let K_const : ℝ := S_vol * C₁ * (2 : ℝ) ^ (1 + t + c)
  have hK_nonneg : 0 ≤ K_const := by positivity
  have hpt_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (2 * n - 1) •
        (∫ ζ : Metric.sphere (0 : E) 1,
          (1 - ‖r • (ζ : E)‖ ^ 2) ^ t * ‖1 - inner ℂ a (r • (ζ : E))‖ ^ (-(n : ℝ) - 1 - t - c)
          ∂(volume : Measure E).toSphere) ≤
        K_const * ((2 * r) * ((1 - r ^ 2) ^ t * ((1 - r ^ 2) + A) ^ (-(1 + t + c)))) := by
    intro r hr
    have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hra_mem : r • a ∈ unitBall n := by
      rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg a]
    have hsph_eq : (∫ ζ : Metric.sphere (0 : E) 1,
          (1 - ‖r • (ζ : E)‖ ^ 2) ^ t * ‖1 - inner ℂ a (r • (ζ : E))‖ ^ (-(n : ℝ) - 1 - t - c)
          ∂(volume : Measure E).toSphere) =
        (1 - r ^ 2) ^ t * (S_vol *
          ∫ ζ : Metric.sphere (0 : E) 1,
            ‖1 - inner ℂ (r • a) (ζ : E)‖ ^ (-(n : ℝ) - (1 + t + c)) ∂σ) := by
      have hmeas_eq : (volume : Measure E).toSphere = ((volume : Measure E).toSphere univ) • σ := by
        dsimp only [σ]
        rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
          ENNReal.mul_inv_cancel (by
            have hp : TauCeti.Probability.uniformSphereMeasure E univ = 1 := measure_univ
            rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul] at hp
            intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp) (by
            have hp : TauCeti.Probability.uniformSphereMeasure E univ = 1 := measure_univ
            rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul] at hp
            have hne0 : (volume : Measure E).toSphere univ ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp
            intro htop; rw [htop, ENNReal.inv_top, zero_mul] at hp; exact zero_ne_one hp),
          one_smul]
      rw [hmeas_eq, integral_smul_measure, smul_eq_mul]
      dsimp only [S_vol]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      have hnorm_rz : ‖r • (ζ : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp ζ.2, mul_one]
      have hinner_rz : inner ℂ a (r • (ζ : E)) = inner ℂ (r • a) (ζ : E) := by
        rw [← ofReal_smul_eq, ← ofReal_smul_eq, inner_smul_right, inner_smul_left,
          Complex.conj_ofReal]
      dsimp only
      rw [hnorm_rz, hinner_rz, show -(n : ℝ) - 1 - t - c = -(n : ℝ) - (1 + t + c) by ring]
      exact mul_left_comm _ _ _
    have hsph_bd : (∫ ζ : Metric.sphere (0 : E) 1,
          ‖1 - inner ℂ (r • a) (ζ : E)‖ ^ (-(n : ℝ) - (1 + t + c)) ∂σ) ≤
        C₁ * (1 - ‖r • a‖ ^ 2) ^ (-(1 + t + c)) := hsph hra_mem
    have hden_ge : (1 / 2 : ℝ) * ((1 - r ^ 2) + A) ≤ 1 - ‖r • a‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]; dsimp [A]
      nlinarith [sq_nonneg r, sq_nonneg ‖a‖]
    have hden_pow : (1 - ‖r • a‖ ^ 2) ^ (-(1 + t + c)) ≤
        (2 : ℝ) ^ (1 + t + c) * ((1 - r ^ 2) + A) ^ (-(1 + t + c)) := by
      calc
        (1 - ‖r • a‖ ^ 2) ^ (-(1 + t + c))
          ≤ ((1 / 2 : ℝ) * ((1 - r ^ 2) + A)) ^ (-(1 + t + c)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hden_ge (by linarith)
        _ = (1 / 2 : ℝ) ^ (-(1 + t + c)) * ((1 - r ^ 2) + A) ^ (-(1 + t + c)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (1 + t + c) * ((1 - r ^ 2) + A) ^ (-(1 + t + c)) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    have hr_pow_le : r ^ (2 * n - 1) ≤ 2 * r := by
      have hn1 : 1 ≤ 2 * n - 1 := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
      calc
        r ^ (2 * n - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hn1
        _ = r := pow_one r
        _ ≤ 2 * r := by linarith
    rw [smul_eq_mul, hsph_eq]
    calc
      r ^ (2 * n - 1) * ((1 - r ^ 2) ^ t * (S_vol *
          ∫ ζ : Metric.sphere (0 : E) 1,
            ‖1 - inner ℂ (r • a) (ζ : E)‖ ^ (-(n : ℝ) - (1 + t + c)) ∂σ))
        ≤ (2 * r) * ((1 - r ^ 2) ^ t * (S_vol *
            (C₁ * ((2 : ℝ) ^ (1 + t + c) * ((1 - r ^ 2) + A) ^ (-(1 + t + c)))))) := by
          have hsph_bd' : (∫ ζ : Metric.sphere (0 : E) 1,
              ‖1 - inner ℂ (r • a) (ζ : E)‖ ^ (-(n : ℝ) - (1 + t + c)) ∂σ) ≤
            C₁ * ((2 : ℝ) ^ (1 + t + c) * ((1 - r ^ 2) + A) ^ (-(1 + t + c))) :=
            hsph_bd.trans (mul_le_mul_of_nonneg_left hden_pow hC₁_pos.le)
          gcongr
      _ = K_const * ((2 * r) * ((1 - r ^ 2) ^ t * ((1 - r ^ 2) + A) ^ (-(1 + t + c)))) := by
          dsimp [K_const]; ring
  have hint_r_lhs : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * n - 1) •
        ∫ ζ : Metric.sphere (0 : E) 1,
          (1 - ‖r • (ζ : E)‖ ^ 2) ^ t * ‖1 - inner ℂ a (r • (ζ : E))‖ ^ (-(n : ℝ) - 1 - t - c)
          ∂(volume : Measure E).toSphere)
      (Ioo (0 : ℝ) 1) volume := by
    refine (hint_r_dom.const_mul K_const).mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun r : ℝ ↦ r ^ (2 * n - 1) •
            ∫ ζ : Metric.sphere (0 : E) 1,
              (1 - ‖r • (ζ : E)‖ ^ 2) ^ t * ‖1 - inner ℂ a (r • (ζ : E))‖ ^ (-(n : ℝ) - 1 - t - c)
              ∂(volume : Measure E).toSphere)
          (Ioo (0 : ℝ) 1) := by
        intro r₀ hr₀
        obtain ⟨R, hr₀R, hR1⟩ := exists_between hr₀.2
        have hf_cont : ContinuousOn
            (fun w : E ↦ (1 - ‖w‖ ^ 2) ^ t * ‖1 - inner ℂ a w‖ ^ (-(n : ℝ) - 1 - t - c))
            (closedBall (0 : E) R) := by
          intro w hw; rw [mem_closedBall_zero_iff] at hw
          have h1w : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
          have h1aw : ‖1 - inner ℂ a w‖ ≠ 0 := norm_ne_zero_iff.mpr
            (one_sub_inner_ne_zero_of_mem_ball_closedBall (by rwa [unitBall_def] at ha)
              (mem_closedBall_zero_iff.mpr (hw.trans hR1.le)))
          exact ((continuous_const.sub (continuous_norm.pow 2)).continuousAt.rpow_const
            (Or.inl h1w)).mul
            (((continuous_const.sub (innerSL ℂ a).continuous).norm).continuousAt.rpow_const
              (Or.inl h1aw)) |>.continuousWithinAt
        have hs_cont := ContinuousOn.integral_toSphere_smul (μ := (volume : Measure E)) hf_cont
        have hmul_cont := (continuous_pow (2 * n - 1)).continuousOn.smul hs_cont
        exact (hmul_cont r₀ ⟨hr₀.1.le, hr₀R.le⟩).mono_of_mem_nhdsWithin
          (nhdsWithin_le_nhds (Icc_mem_nhds hr₀.1 hr₀R))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2
      rw [Real.norm_of_nonneg (smul_nonneg (pow_nonneg hr0.le _)
        (integral_nonneg fun ζ ↦ mul_nonneg (Real.rpow_nonneg (by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp ζ.2, mul_one]
            nlinarith) _)
          (Real.rpow_nonneg (norm_nonneg _) _)))]
      exact hpt_r r hr
  have hsub_u :
      (∫ r in Ioo (0 : ℝ) 1,
          (2 * r) * ((1 - r ^ 2) ^ t * ((1 - r ^ 2) + A) ^ (-(1 + t + c)))) =
        ∫ u in Ioo (0 : ℝ) 1, u ^ t * (u + A) ^ (-(1 + t + c)) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
      (fun r _ ↦ ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by
        dsimp at hxy
        exact (sq_eq_sq₀ hx.1.le hy.1.le).mp (by linarith))
      (fun u : ℝ ↦ u ^ t * (u + A) ^ (-(1 + t + c)))
    simp only [Pi.sub_apply] at hch
    rw [himg_sub] at hch; rw [hch]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, zero_sub, smul_eq_mul, abs_neg,
      abs_of_pos (by linarith [hr.1] : 0 < 2 * r)]
  have hresc_u :
      (∫ u in Ioi (0 : ℝ), u ^ t * (u + A) ^ (-(1 + t + c))) =
        I_v * A ^ (-c) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      (fun v _ ↦ (hasDerivAt_id v |>.const_mul A |>.hasDerivWithinAt))
      (fun x _ y _ hxy ↦ mul_left_cancel₀ hA_pos.ne' hxy)
      (fun u : ℝ ↦ u ^ t * (u + A) ^ (-(1 + t + c)))
    simp only [id_eq] at hch
    rw [himg_mul] at hch; rw [hch]; dsimp only [I_v]
    rw [mul_comm _ (A ^ (-c)), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv; have hv1_pos : 0 < v + 1 := by linarith
    simp only [mul_one, smul_eq_mul, abs_of_pos hA_pos]
    rw [Real.mul_rpow hA_pos.le hv0.le, show A * v + A = A * (v + 1) by ring,
      Real.mul_rpow hA_pos.le hv1_pos.le]
    have hApow : A ^ t * A ^ (-(1 + t + c)) = A ^ (-1 - c) := by
      rw [← Real.rpow_add hA_pos]; congr 1; ring
    have hApow2 : A ^ (-1 - c) * A = A ^ (-c) := by
      have h1 : A ^ (-1 - c) * A ^ (1 : ℝ) = A ^ (-c) := by
        rw [← Real.rpow_add hA_pos]; congr 1; ring
      rwa [Real.rpow_one] at h1
    calc
      A * ((A ^ t * v ^ t) * (A ^ (-(1 + t + c)) * (v + 1) ^ (-(1 + t + c))))
        = (A ^ t * A ^ (-(1 + t + c))) * A * (v ^ t * (v + 1) ^ (-(1 + t + c))) := by ring
      _ = (A ^ (-1 - c) * A) * (v ^ t * (v + 1) ^ (-(1 + t + c))) := by rw [hApow]
      _ = A ^ (-c) * (v ^ t * (v + 1) ^ (-(1 + t + c))) := by rw [hApow2]
  calc
    (∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n - 1) •
        ∫ ζ : Metric.sphere (0 : E) 1,
          (1 - ‖r • (ζ : E)‖ ^ 2) ^ t * ‖1 - inner ℂ a (r • (ζ : E))‖ ^ (-(n : ℝ) - 1 - t - c)
          ∂(volume : Measure E).toSphere)
      ≤ ∫ r in Ioo (0 : ℝ) 1,
          K_const * ((2 * r) * ((1 - r ^ 2) ^ t * ((1 - r ^ 2) + A) ^ (-(1 + t + c)))) :=
        setIntegral_mono_on hint_r_lhs (hint_r_dom.const_mul K_const) measurableSet_Ioo hpt_r
    _ = K_const * ∫ r in Ioo (0 : ℝ) 1,
          (2 * r) * ((1 - r ^ 2) ^ t * ((1 - r ^ 2) + A) ^ (-(1 + t + c))) :=
        integral_const_mul _ _
    _ = K_const * ∫ u in Ioo (0 : ℝ) 1, u ^ t * (u + A) ^ (-(1 + t + c)) := by rw [hsub_u]
    _ ≤ K_const * ∫ u in Ioi (0 : ℝ), u ^ t * (u + A) ^ (-(1 + t + c)) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint_u
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
              mul_nonneg (Real.rpow_nonneg hu.le _)
                (Real.rpow_nonneg (by linarith [show (0 : ℝ) < u from hu]) _))
            Ioo_subset_Ioi_self.eventuallySubset)
          hK_nonneg
    _ = K_const * (I_v * A ^ (-c)) := by rw [hresc_u]
    _ = (S_vol * C₁ * (2 : ℝ) ^ (1 + t + c) * I_v) * (1 - ‖a‖ ^ 2) ^ (-c) := by
        dsimp only [K_const, A]; ring

end ForelliRudinIntegrals

/-! ### Concrete Witness on $\mathbb{B}_2$ -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)`: for $a = (1/2, 0)$ and $z = (0, 1/2)$ in
$\mathbb{B}_2$, we have $K_{a,2}(z) = 1$, $R(K_{a,2})(a) = 32/27$, and the Forelli--Rudin sphere
integral estimate holds at $a$ with $c = 1$. -/
theorem forelliRudin_fin2_witness :
    let a : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1 / 2, 0]
    let z : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1 / 2]
    a ∈ unitBall 2 ∧ z ∈ unitBall 2 ∧
      unitBallCauchyKernel a 2 z = 1 ∧
      radialDeriv (unitBallCauchyKernel a 2) a = (32 / 27 : ℂ) ∧
      ∃ C > 0,
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
            ‖1 - inner ℂ a (ζ : EuclideanSpace ℂ (Fin 2))‖ ^ (-(2 : ℝ) - 1)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) ≤
          C * (1 - ‖a‖ ^ 2) ^ (-1 : ℝ) := by
  let a : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1 / 2, 0]
  let z : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1 / 2]
  have ha_norm : ‖a‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [a, Fin.sum_univ_two]; norm_num
  have hz_norm : ‖z‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [z, Fin.sum_univ_two]; norm_num
  have ha_mem : a ∈ unitBall 2 := by
    rw [mem_unitBall_iff]; nlinarith [norm_nonneg a]
  have hz_mem : z ∈ unitBall 2 := by
    rw [mem_unitBall_iff]; nlinarith [norm_nonneg z]
  have hinner_az : inner ℂ a z = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [a, z, dotProduct, Fin.sum_univ_two]
  have hker_az : unitBallCauchyKernel a 2 z = 1 := by
    rw [unitBallCauchyKernel_apply, hinner_az, sub_zero, Complex.one_cpow]
  have hrad_aa : radialDeriv (unitBallCauchyKernel a 2) a = (32 / 27 : ℂ) := by
    have h1aa : 1 - inner ℂ a a = (3 / 4 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      have h : (1 : ℝ) - ‖a‖ ^ 2 = 3 / 4 := by linarith
      simpa using congrArg ((↑) : ℝ → ℂ) h
    rw [radialDeriv_unitBallCauchyKernel_self ha_mem 2, unitBallCauchyKernel_apply, h1aa]
    simp only [ha_norm]
    have hexp : -((2 + 1 : ℝ) : ℂ) = ((-3 : ℤ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.cpow_intCast]
    norm_num
  obtain ⟨C, hC_pos, hC⟩ := forelliRudin_sphere_integral_le (n := 2) (c := 1) zero_lt_one
  exact ⟨ha_mem, hz_mem, hker_az, hrad_aa, C, hC_pos, hC ha_mem⟩

end Witnesses

end Complex
