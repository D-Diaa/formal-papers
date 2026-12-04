module

public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandraBergman
public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import PaperLib.Geometry.Complex.KobayashiMetric
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bergman Projections, Cauchy–Szegő Kernels, Invariant Metrics, and Bounded Symmetric Domains

Building on `PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel`,
`PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure`,
`PaperLib.Geometry.Complex.CaratheodoryMetric`, and
`PaperLib.Geometry.Complex.KobayashiMetric`, this module establishes under standard Lean axioms:

1. **Orthogonal Bergman projection and integral reproducing formula**:
   `PaperLib.Complex.bergmanProjection`, self-adjointness, idempotence, norm bound, and the kernel
   integral evaluation `PaperLib.Complex.bergmanEvalCLM_bergmanProjection`.
2. **Multivariate Cauchy–Szegő kernel and boundary reproducing formula on $\mathbb{B}^n$**:
   `PaperLib.Complex.unitBallSzegoKernel`, Hua's factorization
   `PaperLib.Complex.poissonSzegoKernel_eq_unitBallSzegoKernel`, the Bergman–Szegő power law
   `PaperLib.Complex.bergmanKernel_unitBall_pow_eq_unitBallSzegoKernel_pow`, and
   the Poisson–Szegő and Cauchy–Szegő reproducing formulas
   `PaperLib.Complex.integral_poissonSzegoKernel_smul_eq` and
   `PaperLib.Complex.integral_unitBallSzegoKernel_mul_eq`.
3. **Poincaré–Carathéodory pseudodistance, fundamental metric chain, and Hilbert ball coincidence**:
   `PaperLib.Complex.poincareCaratheodoryDistOn`,
   `PaperLib.Complex.caratheodoryReiffenOn_le_kobayashiMetric`,
   `PaperLib.Complex.poincareCaratheodoryDistOn_le_kobayashiDistOn`, and exact equality of the
   Poincaré–Carathéodory, Kobayashi, and Lempert distances with `Real.artanh ‖unitBallMobius z w‖`
   on every complex Hilbert unit ball (`PaperLib.Complex.poincareCaratheodoryDistOn_unitBall`,
   `PaperLib.Complex.kobayashiDistOn_unitBall`, `PaperLib.Complex.lempertDistOn_unitBall`).
4. **Carathéodory, Kobayashi, and Brody hyperbolicity hierarchy**:
   `PaperLib.Complex.IsCaratheodoryHyperbolicOn`, `PaperLib.Complex.IsKobayashiHyperbolicOn`,
   `PaperLib.Complex.IsBrodyHyperbolicOn`, implications among them, Hahn–Banach and Liouville
   hyperbolicity of bounded domains, and non-hyperbolicity of `Set.univ`.
5. **Cartan bounded symmetric domains**:
   `PaperLib.Complex.IsBoundedSymmetricDomain`, Cartan uniqueness of geodesic symmetry
   `PaperLib.Complex.eqOn_symmetry_of_isBoundedSymmetricDomain`, hyperbolicity, and Harish-Chandra /
   unit-ball / Type $\mathrm{I}_{p,q}$ matrix domain realizations.

## Main declarations

* `PaperLib.Complex.bergmanProjection`, `PaperLib.Complex.bergmanEvalCLM_bergmanProjection`.
* `PaperLib.Complex.unitBallSzegoKernel`,
  `PaperLib.Complex.poissonSzegoKernel_eq_unitBallSzegoKernel`,
  `PaperLib.Complex.bergmanKernel_unitBall_pow_eq_unitBallSzegoKernel_pow`,
  `PaperLib.Complex.integral_poissonSzegoKernel_smul_eq`,
  `PaperLib.Complex.integral_unitBallSzegoKernel_mul_eq`.
* `PaperLib.Complex.poincareCaratheodoryDistOn`,
  `PaperLib.Complex.caratheodoryReiffenOn_le_kobayashiMetric`,
  `PaperLib.Complex.poincareCaratheodoryDistOn_le_kobayashiDistOn`,
  `PaperLib.Complex.caratheodoryDistOn_unitBall`,
  `PaperLib.Complex.poincareCaratheodoryDistOn_unitBall`,
  `PaperLib.Complex.kobayashiDistOn_unitBall`,
  `PaperLib.Complex.lempertDistOn_unitBall`.
* `PaperLib.Complex.IsCaratheodoryHyperbolicOn`, `PaperLib.Complex.IsKobayashiHyperbolicOn`,
  `PaperLib.Complex.IsBrodyHyperbolicOn`,
  `PaperLib.Complex.IsCaratheodoryHyperbolicOn.isKobayashiHyperbolicOn`,
  `PaperLib.Complex.IsKobayashiHyperbolicOn.isBrodyHyperbolicOn`.
* `PaperLib.Complex.IsBoundedSymmetricDomain`,
  `PaperLib.Complex.eqOn_symmetry_of_isBoundedSymmetricDomain`,
  `PaperLib.Complex.HarishChandraDomain.isBoundedSymmetricDomain`,
  `PaperLib.Complex.isBoundedSymmetricDomain_unitBall`,
  `PaperLib.Complex.isBoundedSymmetricDomain_matrixHarishChandraDomain`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Orthogonal Bergman Projection and Integral Reproducing Formula -/

section BergmanProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal Hilbert-space Bergman projection `P_Ω : L²(Ω, μ) →L[ℂ] L²(Ω, μ)` onto the closed
submodule `Complex.bergmanSpace μ Ω`. -/
noncomputable def bergmanProjection (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) : Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  (bergmanSpace μ Ω).starProjection

/-- Definitional unfolding of `PaperLib.Complex.bergmanProjection`. -/
theorem bergmanProjection_def (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) :
    bergmanProjection μ hΩ =
      (have : Fact (IsOpen Ω) := ⟨hΩ⟩; (bergmanSpace μ Ω).starProjection) := by
  rfl

/-- `bergmanProjection μ hΩ u` belongs to `bergmanSpace μ Ω` for every `u ∈ L²(Ω, μ)`. -/
theorem bergmanProjection_mem (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω)
    (u : Lp ℂ 2 (μ.restrict Ω)) :
    bergmanProjection μ hΩ u ∈ bergmanSpace μ Ω := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  rw [bergmanProjection_def]
  exact Submodule.starProjection_apply_mem (bergmanSpace μ Ω) u

/-- `bergmanProjection μ hΩ` acts as the identity on elements of `bergmanSpace μ Ω`. -/
theorem bergmanProjection_eq_self_of_mem (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : Lp ℂ 2 (μ.restrict Ω)} (hu : u ∈ bergmanSpace μ Ω) :
    bergmanProjection μ hΩ u = u := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  rw [bergmanProjection_def]
  exact Submodule.starProjection_eq_self_iff.mpr hu

/-- Idempotence `P_Ω (P_Ω u) = P_Ω u` of `PaperLib.Complex.bergmanProjection`. -/
@[simp]
theorem bergmanProjection_idem (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω)
    (u : Lp ℂ 2 (μ.restrict Ω)) :
    bergmanProjection μ hΩ (bergmanProjection μ hΩ u) = bergmanProjection μ hΩ u :=
  bergmanProjection_eq_self_of_mem μ hΩ (bergmanProjection_mem μ hΩ u)

/-- Self-adjointness `⟪P_Ω u, v⟫ = ⟪u, P_Ω v⟫` of `PaperLib.Complex.bergmanProjection` in
`L²(Ω, μ)`. -/
theorem inner_bergmanProjection_left (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) (u v : Lp ℂ 2 (μ.restrict Ω)) :
    inner ℂ (bergmanProjection μ hΩ u) v = inner ℂ u (bergmanProjection μ hΩ v) := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  rw [bergmanProjection_def]
  set K := bergmanSpace μ Ω
  have h1 : inner ℂ (v - K.starProjection v) (K.starProjection u) = 0 :=
    Submodule.starProjection_inner_eq_zero v (K.starProjection u) (K.starProjection_apply_mem u)
  have h2 : inner ℂ (u - K.starProjection u) (K.starProjection v) = 0 :=
    Submodule.starProjection_inner_eq_zero u (K.starProjection v) (K.starProjection_apply_mem v)
  have h1' : inner ℂ (K.starProjection u) (v - K.starProjection v) = 0 :=
    inner_eq_zero_symm.mp h1
  rw [inner_sub_right, sub_eq_zero] at h1'
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1'.trans h2.symm

/-- Operator-norm contractivity `‖P_Ω‖ ≤ 1` of `PaperLib.Complex.bergmanProjection`. -/
theorem norm_bergmanProjection_le (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) :
    ‖bergmanProjection μ hΩ‖ ≤ 1 := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  rw [bergmanProjection_def]
  exact Submodule.starProjection_norm_le (bergmanSpace μ Ω)

/-- **Integral kernel representation of the Bergman orthogonal projection**: for every
`u ∈ L²(Ω, μ)` and every `z ∈ Ω`, evaluating the canonical holomorphic representative of
`bergmanProjection μ hΩ u` at `z` equals `∫ w, bergmanKernel μ Ω z w * u w ∂(μ.restrict Ω)`. -/
theorem bergmanEvalCLM_bergmanProjection (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) (u : Lp ℂ 2 (μ.restrict Ω)) {z : E} (hz : z ∈ Ω) :
    bergmanEvalCLM μ hΩ z ⟨bergmanProjection μ hΩ u, bergmanProjection_mem μ hΩ u⟩ =
      ∫ w, bergmanKernel μ Ω z w * u w ∂(μ.restrict Ω) := by
  let Pu : bergmanSpace μ Ω := ⟨bergmanProjection μ hΩ u, bergmanProjection_mem μ hΩ u⟩
  let kz : E → ℂ := fun w ↦ bergmanKernel μ Ω w z
  have hkz_holo : DifferentiableOn ℂ kz Ω := differentiableOn_bergmanKernel_left hΩ hz
  have hkz_mem : MemLp kz 2 (μ.restrict Ω) := memLp_bergmanKernel_left hΩ hz
  let Kz : Lp ℂ 2 (μ.restrict Ω) := hkz_mem.toLp kz
  have hKz_berg : Kz ∈ bergmanSpace μ Ω :=
    mem_bergmanSpace_iff.mpr ⟨kz, hkz_holo, hkz_mem.coeFn_toLp⟩
  have hPu_mem : MemLp (BergmanSpace.representative Pu) 2 (μ.restrict Ω) :=
    (Lp.memLp (Pu : Lp ℂ 2 (μ.restrict Ω))).ae_eq (BergmanSpace.coeFn_ae_eq_representative Pu)
  have hlhs : inner ℂ Kz (bergmanProjection μ hΩ u) = bergmanEvalCLM μ hΩ z Pu := by
    rw [L2.inner_def, bergmanEvalCLM_apply_of_mem μ hΩ hz Pu,
      ← integral_bergmanKernel_mul_eq (μ := μ) hΩ hz
        (BergmanSpace.differentiableOn_representative Pu) hPu_mem]
    refine integral_congr_ae ?_
    filter_upwards [hkz_mem.coeFn_toLp, BergmanSpace.coeFn_ae_eq_representative Pu] with w hkw hPw
    change inner ℂ (Kz w) ((Pu : Lp ℂ 2 (μ.restrict Ω)) w) = _
    rw [hkw, hPw, RCLike.inner_apply, mul_comm]
    simp only [kz, ← bergmanKernel_conj_symm]
  have hrhs : inner ℂ Kz u = ∫ w, bergmanKernel μ Ω z w * u w ∂(μ.restrict Ω) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hkz_mem.coeFn_toLp] with w hkw
    rw [hkw, RCLike.inner_apply, mul_comm]
    simp only [kz, ← bergmanKernel_conj_symm]
  calc bergmanEvalCLM μ hΩ z Pu
      = inner ℂ Kz (bergmanProjection μ hΩ u) := hlhs.symm
    _ = inner ℂ (bergmanProjection μ hΩ Kz) u := (inner_bergmanProjection_left μ hΩ Kz u).symm
    _ = inner ℂ Kz u := by rw [bergmanProjection_eq_self_of_mem μ hΩ hKz_berg]
    _ = ∫ w, bergmanKernel μ Ω z w * u w ∂(μ.restrict Ω) := hrhs

end BergmanProjection

/-! ### 2. Multivariate Cauchy–Szegő Kernel and Boundary Reproducing Formula on $\mathbb{B}^n$ -/

section UnitBallSzegoKernel

/-- Normalized multivariate Cauchy–Szegő kernel `S_n(z, w) = (1 - ⟪w, z⟫_ℂ)⁻¹ ^ n` on
`EuclideanSpace ℂ (Fin n)` (with respect to the uniform probability measure on the unit sphere). -/
noncomputable def unitBallSzegoKernel (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (1 - inner ℂ w z)⁻¹ ^ n

/-- Definitional unfolding of `PaperLib.Complex.unitBallSzegoKernel`. -/
theorem unitBallSzegoKernel_def (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    unitBallSzegoKernel n z w = (1 - inner ℂ w z)⁻¹ ^ n := by
  rfl

/-- At `z = 0`, `unitBallSzegoKernel n 0 w = 1`. -/
@[simp]
theorem unitBallSzegoKernel_zero_left (n : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    unitBallSzegoKernel n 0 w = 1 := by
  simp [unitBallSzegoKernel_def]

/-- At `w = 0`, `unitBallSzegoKernel n z 0 = 1`. -/
@[simp]
theorem unitBallSzegoKernel_zero_right (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    unitBallSzegoKernel n z 0 = 1 := by
  simp [unitBallSzegoKernel_def]

/-- Hermitian symmetry `conj (S_n(z, w)) = S_n(w, z)` of `PaperLib.Complex.unitBallSzegoKernel`. -/
theorem unitBallSzegoKernel_conj_symm (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    starRingEnd ℂ (unitBallSzegoKernel n z w) = unitBallSzegoKernel n w z := by
  simp [unitBallSzegoKernel_def, inner_conj_symm]

/-- For every `w ∈ Metric.closedBall 0 1`, `z ↦ unitBallSzegoKernel n z w` is holomorphic on
`Metric.ball 0 1`. -/
theorem differentiableOn_unitBallSzegoKernel_left {n : ℕ} {w : EuclideanSpace ℂ (Fin n)}
    (hw : w ∈ Metric.closedBall 0 1) :
    DifferentiableOn ℂ (fun z ↦ unitBallSzegoKernel n z w) (Metric.ball 0 1) := by
  intro z hz
  have hden_ne : 1 - inner ℂ w z ≠ 0 := by
    rw [show 1 - inner ℂ w z = conj (1 - inner ℂ z w) by rw [map_sub, map_one, inner_conj_symm]]
    exact (map_ne_zero _).mpr (one_sub_inner_ne_zero_of_mem_ball_closedBall hz hw)
  have hd : DifferentiableAt ℂ (fun x : EuclideanSpace ℂ (Fin n) ↦ 1 - innerSL ℂ w x) z :=
    (differentiableAt_const (1 : ℂ)).sub (innerSL ℂ w).differentiableAt
  exact ((hd.inv hden_ne).pow n).differentiableWithinAt

/-- **Hua's Poisson–Szegő factorization**: for `z ∈ Metric.ball 0 1` and `w` in
`EuclideanSpace ℂ (Fin n)`, `poissonSzegoKernel z w = ‖S_n(z, w)‖ ^ 2 / (S_n(z, z)).re`. -/
theorem poissonSzegoKernel_eq_unitBallSzegoKernel {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (w : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoKernel z w =
      ‖unitBallSzegoKernel n z w‖ ^ 2 / (unitBallSzegoKernel n z z).re := by
  have : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hdiag : (unitBallSzegoKernel n z z).re = (1 - ‖z‖ ^ 2)⁻¹ ^ n := by
    rw [unitBallSzegoKernel_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_inv, ← ofReal_pow, ofReal_re]
  have hnum : ‖unitBallSzegoKernel n z w‖ ^ 2 = (‖1 - inner ℂ w z‖ ^ 2)⁻¹ ^ n := by
    rw [unitBallSzegoKernel_def, norm_pow, norm_inv, ← pow_mul, mul_comm n 2, pow_mul, inv_pow]
  rw [poissonSzegoKernel_def, hdiag, hnum, inv_pow (1 - ‖z‖ ^ 2), div_inv_eq_mul, ← mul_pow,
    mul_comm, div_eq_mul_inv]

/-- **Bergman–Szegő kernel power relation** on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`
(`n ≥ 1`): `(μ.real B * K_B(z, w)) ^ n = S_n(z, w) ^ (n + 1)`. -/
theorem bergmanKernel_unitBall_pow_eq_unitBallSzegoKernel_pow {n : ℕ} [NeZero n]
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    ((μ.real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) : ℂ) *
      bergmanKernel μ (Metric.ball 0 1) z w) ^ n =
      unitBallSzegoKernel n z w ^ (n + 1) := by
  let E := EuclideanSpace ℂ (Fin n)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let D := unitBallHarishChandraDomain E
  have hD_dom : D.domain = Metric.ball (0 : E) 1 := unitBallHarishChandraDomain_domain E
  have hzD : z ∈ D.domain := hD_dom.symm ▸ hz
  have hwD : w ∈ D.domain := hD_dom.symm ▸ hw
  have hvol_ne : (μ.real (Metric.ball (0 : E) 1) : ℂ) ≠ 0 := by
    rw [← hD_dom]
    exact ofReal_ne_zero.mpr (D.measureReal_domain_pos μ).ne'
  have hker := D.bergmanKernel_eq μ hzD hwD
  have hgenus : D.genus = n + 1 := by
    rw [unitBallHarishChandraDomain_genus E, finrank_euclideanSpace_fin]
  have hgen : D.genericNorm z w = 1 - inner ℂ w z := by
    simp [D, unitBallHarishChandraDomain_genericNorm, unitBallGenericNorm_def]
  rw [hD_dom, hgenus, hgen] at hker
  rw [hker, ← mul_assoc, mul_inv_cancel₀ hvol_ne, one_mul, ← inv_pow, ← pow_mul,
    unitBallSzegoKernel_def, ← pow_mul, mul_comm (n + 1) n]

private noncomputable def sphereCircleRotLI (n : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := Complex.exp (θ * I) • x
  invFun x := Complex.exp (-(θ : ℂ) * I) • x
  map_add' x y := smul_add _ x y
  map_smul' r x := by
    rw [RingHom.id_apply, ← Complex.coe_smul r, ← Complex.coe_smul r, smul_comm]
  left_inv x := by simp [smul_smul, ← Complex.exp_add]
  right_inv x := by simp [smul_smul, ← Complex.exp_add]
  norm_map' x := by
    change ‖Complex.exp (θ * I) • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integral_sphere_eq_apply_zero {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = f 0 := by
  let E := EuclideanSpace ℂ (Fin n)
  have : Nontrivial E := ⟨⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ)), 0,
    fun h0 ↦ one_ne_zero (congrArg (fun v : E ↦ v.ofLp 0) h0)⟩⟩
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure ν := ⟨by simp⟩
  let F : ℝ × Metric.sphere (0 : E) 1 → ℂ := fun p ↦ f (Complex.exp (p.1 * I) • (p.2 : E))
  have hrot_cont : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      Complex.exp (p.1 * I) • (p.2 : E)) :=
    (Complex.continuous_exp.comp ((continuous_ofReal.comp continuous_fst).mul continuous_const)
      ).smul (continuous_subtype_val.comp continuous_snd)
  have hrot_cb : ∀ p : ℝ × Metric.sphere (0 : E) 1,
      Complex.exp (p.1 * I) • (p.2 : E) ∈ Metric.closedBall (0 : E) 1 := fun p ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_eq_of_mem_sphere p.2]
  have hF_cont : Continuous F := hf_cont.comp_continuous hrot_cont hrot_cb
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf_cont.comp (continuous_subtype_val.continuousOn) fun η _ ↦ sphere_subset_closedBall η.2)
  have hF_int : Integrable F (ν.prod σ) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable MF (Eventually.of_forall fun p ↦ ?_)
    let u : Metric.sphere (0 : E) 1 := ⟨Complex.exp (p.1 * I) • (p.2 : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_eq_of_mem_sphere p.2]⟩
    exact hMF u (mem_univ u)
  have hfθ : ∀ θ : ℝ, ∫ η, F (θ, η) ∂σ = ∫ η : Metric.sphere (0 : E) 1, f η ∂σ := fun θ ↦ by
    let UR := sphereCircleRotLI n θ
    have hUR : ∀ x ∈ Metric.sphere (0 : E) 1, UR x ∈ Metric.sphere (0 : E) 1 :=
      fun x hx ↦ by simpa using hx
    have hUR_symm : ∀ x ∈ Metric.sphere (0 : E) 1, UR.symm x ∈ Metric.sphere (0 : E) 1 :=
      fun x hx ↦ by simpa using hx
    let eU : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
      { toFun := Subtype.map UR hUR
        invFun := Subtype.map UR.symm hUR_symm
        left_inv := fun x ↦ Subtype.ext (UR.symm_apply_apply x)
        right_inv := fun x ↦ Subtype.ext (UR.apply_symm_apply x)
        measurable_toFun := UR.continuous.measurable.subtype_map hUR
        measurable_invFun := UR.symm.continuous.measurable.subtype_map hUR_symm }
    dsimp only [σ, E]
    conv_rhs => rw [← UR.map_uniformSphereMeasure]
    exact (eU.measurableEmbedding.integral_map (fun w : Metric.sphere (0 : E) 1 ↦ f w)).symm
  have hlhs : ∫ θ, (∫ η, F (θ, η) ∂σ) ∂ν =
      (2 * Real.pi) • ∫ η : Metric.sphere (0 : E) 1, f η ∂σ := by
    simp_rw [hfθ]
    rw [integral_const]
    simp [ν, Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
  have hslice : ∀ η : Metric.sphere (0 : E) 1, (2 * Real.pi)⁻¹ • ∫ θ, F (θ, η) ∂ν = f 0 :=
      fun η ↦ by
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • (η : E))
    have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
      refine ⟨hf_holo.comp (differentiable_id.smul_const (η : E)).differentiableOn fun ζ hζ ↦ ?_,
        ?_⟩
      · simp only [abs_one, mem_ball_zero_iff] at hζ
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere η, mul_one]
        exact hζ
      · rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
        exact hf_cont.comp (continuous_id.smul continuous_const).continuousOn fun ζ hζ ↦ by
          rw [mem_closedBall_zero_iff] at hζ ⊢
          rwa [norm_smul, norm_eq_of_mem_sphere η, mul_one]
    have havg := hg_dc.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    simpa [ν, F, g, circleMap] using havg
  calc ∫ η : Metric.sphere (0 : E) 1, f η ∂σ
      = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ∫ η : Metric.sphere (0 : E) 1, f η ∂σ) := by
          rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    _ = (2 * Real.pi)⁻¹ • ∫ η, (∫ θ, F (θ, η) ∂ν) ∂σ := by
          rw [← hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]
    _ = f 0 := by
          rw [← integral_smul]
          simp_rw [hslice]
          rw [integral_const, probReal_univ, one_smul]

/-- **Poisson–Szegő boundary reproducing formula**: for `n ≥ 1`, any `f : EuclideanSpace ℂ (Fin n)
→ ℂ` continuous on `Metric.closedBall 0 1` and holomorphic on `Metric.ball 0 1` satisfies
`∫ η, poissonSzegoKernel z η • f η ∂uniformSphereMeasure = f z` for every `z ∈ Metric.ball 0 1`. -/
theorem integral_poissonSzegoKernel_smul_eq {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, poissonSzegoKernel z η • f η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = f z := by
  let E := EuclideanSpace ℂ (Fin n)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let h : E → ℂ := f ∘ unitBallMobius z
  have hh_cont : ContinuousOn h (Metric.closedBall 0 1) :=
    hf_cont.comp (continuousOn_unitBallMobius_closedBall hz) (mapsTo_closedBall_unitBallMobius hz)
  have hh_holo : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf_holo.comp (differentiableOn_unitBallMobius hz) (mapsTo_unitBallMobius hz)
  have h0 : ∫ w : Metric.sphere (0 : E) 1, h w ∂σ = f z := by
    simpa [h] using integral_sphere_eq_apply_zero hh_cont hh_holo
  have hh_sph_cont : Continuous (fun w : Metric.sphere (0 : E) 1 ↦ h w) :=
    hh_cont.comp_continuous continuous_subtype_val (fun w ↦ sphere_subset_closedBall w.2)
  have hf_sph_cont : Continuous (fun η : Metric.sphere (0 : E) 1 ↦ f η) :=
    hf_cont.comp_continuous continuous_subtype_val (fun η ↦ sphere_subset_closedBall η.2)
  have hh_sph_int : Integrable (fun w : Metric.sphere (0 : E) 1 ↦ h w) σ :=
    hh_sph_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP_cont : Continuous (fun η : Metric.sphere (0 : E) 1 ↦ poissonSzegoKernel z η) := by
    have h1 : Continuous (fun η : Metric.sphere (0 : E) 1 ↦
        ((1 - ‖z‖ ^ 2) / ‖1 - inner ℂ z (η : E)‖ ^ 2) ^ n) :=
      (continuous_const.div
        ((continuous_const.sub ((innerSL ℂ z).continuous.comp continuous_subtype_val)).norm.pow 2)
        fun η ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (one_sub_inner_ne_zero_of_mem_ball_closedBall hz (sphere_subset_closedBall η.2)))).pow n
    simpa only [← poissonSzegoKernel_symm_inner] using h1
  have hfP_int : Integrable (fun η : Metric.sphere (0 : E) 1 ↦ poissonSzegoKernel z η • f η) σ :=
    (hP_cont.smul hf_sph_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq_int : ∫ η : Metric.sphere (0 : E) 1, poissonSzegoKernel z η • f η ∂σ =
      ∫ w : Metric.sphere (0 : E) 1, h w ∂σ := by
    apply Complex.ext
    · change Complex.reCLM (∫ η : Metric.sphere (0 : E) 1, poissonSzegoKernel z η • f η ∂σ) =
        Complex.reCLM (∫ w : Metric.sphere (0 : E) 1, h w ∂σ)
      rw [← Complex.reCLM.integral_comp_comm hfP_int,
        ← Complex.reCLM.integral_comp_comm hh_sph_int]
      have hcov := integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel hz
        (fun w : Metric.sphere (0 : E) 1 ↦ (h w).re)
      dsimp only [σ, E]
      refine (integral_congr_ae (Eventually.of_forall fun η ↦ ?_)).trans hcov.symm
      have hinv : unitBallMobius z (unitBallMobiusSphere hz η) = (η : E) := by
        rw [coe_unitBallMobiusSphere hz η]
        exact unitBallMobius_unitBallMobius_closedBall hz (sphere_subset_closedBall η.2)
      dsimp only [Function.comp_apply, h]
      rw [hinv, Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, mul_comm]
    · change Complex.imCLM (∫ η : Metric.sphere (0 : E) 1, poissonSzegoKernel z η • f η ∂σ) =
        Complex.imCLM (∫ w : Metric.sphere (0 : E) 1, h w ∂σ)
      rw [← Complex.imCLM.integral_comp_comm hfP_int,
        ← Complex.imCLM.integral_comp_comm hh_sph_int]
      have hcov := integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel hz
        (fun w : Metric.sphere (0 : E) 1 ↦ (h w).im)
      dsimp only [σ, E]
      refine (integral_congr_ae (Eventually.of_forall fun η ↦ ?_)).trans hcov.symm
      have hinv : unitBallMobius z (unitBallMobiusSphere hz η) = (η : E) := by
        rw [coe_unitBallMobiusSphere hz η]
        exact unitBallMobius_unitBallMobius_closedBall hz (sphere_subset_closedBall η.2)
      dsimp only [Function.comp_apply, h]
      rw [hinv, Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul, mul_comm]
  exact heq_int.trans h0

/-- **Multivariate Cauchy–Szegő boundary reproducing formula**: for `n ≥ 1`, any
`f : EuclideanSpace ℂ (Fin n) → ℂ` continuous on `Metric.closedBall 0 1` and holomorphic on
`Metric.ball 0 1` satisfies
`∫ η, unitBallSzegoKernel n z η * f η ∂uniformSphereMeasure = f z` for every `z ∈ Metric.ball 0 1`.
-/
theorem integral_unitBallSzegoKernel_mul_eq {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, unitBallSzegoKernel n z η * f η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = f z := by
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (1 - inner ℂ z w) ^ n * f w
  have hpoly : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 - innerSL ℂ z w) ^ n) :=
    ((differentiable_const (1 : ℂ)).sub (innerSL ℂ z).differentiable).pow n
  have hg_cont : ContinuousOn g (Metric.closedBall 0 1) :=
    hpoly.continuous.continuousOn.mul hf_cont
  have hg_holo : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hpoly.differentiableOn.mul hf_holo
  have hps := integral_poissonSzegoKernel_smul_eq hg_cont hg_holo hz
  have hz1_pos : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  let c : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ n
  have hc_ne : c ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr hz1_pos.ne')
  have hgz : g z = c * f z := by
    dsimp only [g, c]
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow,
      ← ofReal_one, ← ofReal_sub]
  have hpoint : ∀ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      poissonSzegoKernel z η • g η = c * (unitBallSzegoKernel n z η * f η) := fun η ↦ by
    let u : ℂ := 1 - inner ℂ (η : EuclideanSpace ℂ (Fin n)) z
    have hu_conj : 1 - inner ℂ z (η : EuclideanSpace ℂ (Fin n)) = conj u := by
      dsimp only [u]; rw [map_sub, map_one, inner_conj_symm]
    have hcu_ne : conj u ≠ 0 := by
      rw [← hu_conj]
      exact one_sub_inner_ne_zero_of_mem_ball_closedBall hz (sphere_subset_closedBall η.2)
    have hu_ne : u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mp hcu_ne
    have hnorm_u : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * conj u := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [g, c]
    rw [Complex.real_smul, poissonSzegoKernel_def, unitBallSzegoKernel_def,
      show 1 - inner ℂ (η : EuclideanSpace ℂ (Fin n)) z = u from rfl, hu_conj, ofReal_pow,
      ofReal_div, hnorm_u, div_pow, mul_pow, inv_pow]
    field_simp [pow_ne_zero n hu_ne, pow_ne_zero n hcu_ne]
  simp_rw [hpoint, hgz] at hps
  rw [integral_const_mul] at hps
  exact mul_left_cancel₀ hc_ne hps

end UnitBallSzegoKernel

/-! ### 3. Poincaré–Carathéodory Pseudodistance, Metric Chain, and Hilbert Ball Coincidence -/

section InvariantMetricChain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma artanh_mono_Ico {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    Real.artanh a ≤ Real.artanh b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact ((Real.artanh_lt_artanh_iff ⟨by linarith, hlt.trans hb1⟩ ⟨by linarith, hb1⟩).mpr hlt).le

/-- **Poincaré–Carathéodory pseudodistance** `c_U^P(z, w) = artanh (c_U(z, w))` on `U ⊆ E`,
normalized to match `TauCeti.hyperbolicDist` on the unit disc. -/
noncomputable def poincareCaratheodoryDistOn (U : Set E) (z w : E) : ℝ :=
  Real.artanh (caratheodoryDistOn U z w)

/-- Definitional unfolding of `PaperLib.Complex.poincareCaratheodoryDistOn`. -/
theorem poincareCaratheodoryDistOn_def (U : Set E) (z w : E) :
    poincareCaratheodoryDistOn U z w = Real.artanh (caratheodoryDistOn U z w) := by
  rfl

/-- Nonnegativity of `PaperLib.Complex.poincareCaratheodoryDistOn` for `z, w ∈ U`. -/
theorem poincareCaratheodoryDistOn_nonneg {U : Set E} {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    0 ≤ poincareCaratheodoryDistOn U z w :=
  Real.artanh_nonneg (caratheodoryDistOn_nonneg hz hw)

/-- Reflexivity `c_U^P(z, z) = 0`. -/
@[simp]
theorem poincareCaratheodoryDistOn_self (U : Set E) (z : E) :
    poincareCaratheodoryDistOn U z z = 0 := by
  simp [poincareCaratheodoryDistOn_def]

/-- Symmetry `c_U^P(z, w) = c_U^P(w, z)`. -/
theorem poincareCaratheodoryDistOn_comm (U : Set E) (z w : E) :
    poincareCaratheodoryDistOn U z w = poincareCaratheodoryDistOn U w z := by
  rw [poincareCaratheodoryDistOn_def, poincareCaratheodoryDistOn_def, caratheodoryDistOn_comm]

/-- Triangle inequality for `PaperLib.Complex.poincareCaratheodoryDistOn` when
`c_U(x, y) < 1` and `c_U(y, z) < 1`. -/
theorem poincareCaratheodoryDistOn_triangle {U : Set E} {x y z : E}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : caratheodoryDistOn U x y < 1) (hyz : caratheodoryDistOn U y z < 1) :
    poincareCaratheodoryDistOn U x z ≤
      poincareCaratheodoryDistOn U x y + poincareCaratheodoryDistOn U y z := by
  let L : ℝ := poincareCaratheodoryDistOn U x y + poincareCaratheodoryDistOn U y z
  have hcxz_le : caratheodoryDistOn U x z ≤ Real.tanh L := by
    refine caratheodoryDistOn_le fun f hf hmaps ↦ ?_
    have hfx := hmaps hx
    have hfy := hmaps hy
    have hfz := hmaps hz
    have htri := TauCeti.hyperbolicDist_triangle hfx hfz hfy
    have hd_xy : TauCeti.hyperbolicDist (f x) (f y) ≤ poincareCaratheodoryDistOn U x y := by
      rw [TauCeti.hyperbolicDist_def, poincareCaratheodoryDistOn_def]
      exact artanh_mono_Ico (TauCeti.pseudoHyperbolicExpr_nonneg (f x) (f y))
        (le_caratheodoryDistOn hx hy hf hmaps) hxy
    have hd_yz : TauCeti.hyperbolicDist (f y) (f z) ≤ poincareCaratheodoryDistOn U y z := by
      rw [TauCeti.hyperbolicDist_def, poincareCaratheodoryDistOn_def]
      exact artanh_mono_Ico (TauCeti.pseudoHyperbolicExpr_nonneg (f y) (f z))
        (le_caratheodoryDistOn hy hz hf hmaps) hyz
    have hd_le : TauCeti.hyperbolicDist (f x) (f z) ≤ L := by linarith
    have hp_lt : TauCeti.pseudoHyperbolicExpr (f x) (f z) < 1 :=
      TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hfx hfz
    have hp_nn : 0 ≤ TauCeti.pseudoHyperbolicExpr (f x) (f z) :=
      TauCeti.pseudoHyperbolicExpr_nonneg (f x) (f z)
    rw [TauCeti.hyperbolicDist_def] at hd_le
    have ht := Real.tanh_strictMono.monotone hd_le
    rwa [Real.tanh_artanh ⟨by linarith, hp_lt⟩] at ht
  rw [poincareCaratheodoryDistOn_def]
  exact (artanh_mono_Ico (caratheodoryDistOn_nonneg hx hz) hcxz_le (Real.tanh_lt_one L)).trans_eq
    (Real.artanh_tanh L)

/-- **Holomorphic contraction (Schwarz–Pick)** for `PaperLib.Complex.poincareCaratheodoryDistOn`. -/
theorem poincareCaratheodoryDistOn_map_le {U : Set E} {V : Set F} {Φ : E → F}
    (hΦ : DifferentiableOn ℂ Φ U) (hmaps : MapsTo Φ U V) {z w : E}
    (hz : z ∈ U) (hw : w ∈ U) (hzw : caratheodoryDistOn U z w < 1) :
    poincareCaratheodoryDistOn V (Φ z) (Φ w) ≤ poincareCaratheodoryDistOn U z w :=
  artanh_mono_Ico (caratheodoryDistOn_nonneg (hmaps hz) (hmaps hw))
    (caratheodoryDistOn_map_le hΦ hmaps hz hw) hzw

/-- **Biholomorphic invariance** of `PaperLib.Complex.poincareCaratheodoryDistOn`. -/
theorem poincareCaratheodoryDistOn_of_isBiholomorphicOn {U : Set E} {V : Set F} {Φ : E → F}
    (hΦ : IsBiholomorphicOn Φ U V) {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    poincareCaratheodoryDistOn V (Φ z) (Φ w) = poincareCaratheodoryDistOn U z w := by
  rw [poincareCaratheodoryDistOn_def, poincareCaratheodoryDistOn_def,
    caratheodoryDistOn_of_isBiholomorphicOn hΦ hz hw]

/-- **Infinitesimal Carathéodory–Kobayashi inequality**: on any open set `U ⊆ E`,
`caratheodoryReiffenOn U z v ≤ kobayashiMetric U z v` for all `z ∈ U` and `v : E`. -/
theorem caratheodoryReiffenOn_le_kobayashiMetric {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (v : E) :
    caratheodoryReiffenOn U z v ≤ kobayashiMetric U z v := by
  refine caratheodoryReiffenOn_le fun f hf hfmaps hfz ↦ ?_
  rw [kobayashiMetric_def]
  refine le_csInf (kobayashiMetric_admissible_nonempty (hU.mem_nhds hz) v) ?_
  rintro α ⟨hα, g, hg, hgmaps, hg0, hder⟩
  let h : ℂ → ℂ := f ∘ g
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := hf.comp hg hgmaps
  have hh_maps : MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.closedBall (h 0) 1) := by
    have h0 : h 0 = 0 := by simp [h, hg0, hfz]
    rw [h0]
    exact fun ζ hζ ↦ ball_subset_closedBall (hfmaps (hgmaps hζ))
  have hschwarz : ‖deriv h 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hh_maps zero_lt_one
  have hf_at : HasFDerivAt f (fderiv ℂ f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hg_at : HasDerivAt g (α⁻¹ • v) 0 := by
    rw [← hder]
    exact (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  rw [← hg0] at hf_at
  have hh_der : deriv h 0 = α⁻¹ • fderiv ℂ f z v := by
    simpa [h, hg0, map_smul] using (hf_at.comp_hasDerivAt 0 hg_at).deriv
  rw [hh_der, norm_smul, norm_inv, Real.norm_of_nonneg hα.le] at hschwarz
  exact (inv_mul_le_iff₀ hα).mp hschwarz |>.trans_eq (mul_one α)

/-- **Global Poincaré–Carathéodory vs Kobayashi comparison**: whenever `z, w ∈ U` are joined by a
finite `KobayashiChain U z w`, one has `caratheodoryDistOn U z w < 1` and
`poincareCaratheodoryDistOn U z w ≤ kobayashiDistOn U z w`. -/
theorem poincareCaratheodoryDistOn_le_kobayashiDistOn {U : Set E} {z w : E}
    (hz : z ∈ U) (hw : w ∈ U) (hne : Nonempty (KobayashiChain U z w)) :
    caratheodoryDistOn U z w < 1 ∧
      poincareCaratheodoryDistOn U z w ≤ kobayashiDistOn U z w := by
  have hchain_bound : ∀ c : KobayashiChain U z w,
      caratheodoryDistOn U z w ≤ Real.tanh c.totalLength := fun c ↦ by
    refine caratheodoryDistOn_le fun f hf hmaps ↦ ?_
    have hle : kobayashiDistOn (Metric.ball (0 : ℂ) 1) (f z) (f w) ≤ c.totalLength :=
      (kobayashiDistOn_le_totalLength (c.map hf hmaps)).trans_eq (c.map_totalLength hf hmaps)
    rw [kobayashiDistOn_unitDisc (hmaps hz) (hmaps hw), TauCeti.hyperbolicDist_def] at hle
    have hp_lt : TauCeti.pseudoHyperbolicExpr (f z) (f w) < 1 :=
      TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hmaps hz) (hmaps hw)
    have hp_nn : 0 ≤ TauCeti.pseudoHyperbolicExpr (f z) (f w) :=
      TauCeti.pseudoHyperbolicExpr_nonneg (f z) (f w)
    have ht := Real.tanh_strictMono.monotone hle
    rwa [Real.tanh_artanh ⟨by linarith, hp_lt⟩] at ht
  obtain ⟨c₀⟩ := hne
  have hlt1 : caratheodoryDistOn U z w < 1 :=
    (hchain_bound c₀).trans_lt (Real.tanh_lt_one c₀.totalLength)
  refine ⟨hlt1, le_kobayashiDistOn ⟨c₀⟩ fun c ↦ ?_⟩
  rw [poincareCaratheodoryDistOn_def]
  exact (artanh_mono_Ico (caratheodoryDistOn_nonneg hz hw) (hchain_bound c)
    (Real.tanh_lt_one c.totalLength)).trans_eq (Real.artanh_tanh c.totalLength)

/-- On the open unit ball `Metric.ball (0 : H) 1` of any complex inner product space `H`,
`caratheodoryDistOn` equals `‖unitBallMobius z w‖`. -/
theorem caratheodoryDistOn_unitBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z w : H} (hz : z ∈ Metric.ball (0 : H) 1) (hw : w ∈ Metric.ball (0 : H) 1) :
    caratheodoryDistOn (Metric.ball (0 : H) 1) z w = ‖unitBallMobius z w‖ := by
  rw [← caratheodoryDistOn_of_isBiholomorphicOn (isBiholomorphicOn_unitBallMobius hz) hz hw,
    unitBallMobius_self, caratheodoryDistOn_comm,
    caratheodoryDistOn_unitBall_zero (mapsTo_unitBallMobius hz hw)]

/-- On `Metric.ball (0 : H) 1`, `poincareCaratheodoryDistOn` equals
`Real.artanh ‖unitBallMobius z w‖`. -/
theorem poincareCaratheodoryDistOn_unitBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {z w : H}
    (hz : z ∈ Metric.ball (0 : H) 1) (hw : w ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDistOn (Metric.ball (0 : H) 1) z w = Real.artanh ‖unitBallMobius z w‖ := by
  rw [poincareCaratheodoryDistOn_def, caratheodoryDistOn_unitBall hz hw]

private lemma exists_holomorphicDisc_unitBall_mobius {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {z w : H}
    (hz : z ∈ Metric.ball (0 : H) 1) (hw : w ∈ Metric.ball (0 : H) 1) :
    ∃ φ : ℂ → H, IsHolomorphicDisc (Metric.ball (0 : H) 1) φ ∧
      φ 0 = z ∧ φ (‖unitBallMobius z w‖ : ℂ) = w := by
  let u : H := unitBallMobius z w
  by_cases hu0 : u = 0
  · have hzw : w = z := by
      have h1 := unitBallMobius_unitBallMobius hz hw
      dsimp only [u] at hu0
      rw [hu0, unitBallMobius_zero_right] at h1
      exact h1.symm
    exact ⟨fun _ ↦ z, isHolomorphicDisc_const hz, rfl, hzw.symm⟩
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hne : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    let ψ : ℂ → H := fun ζ ↦ (ζ / (‖u‖ : ℂ)) • u
    have hψ_disc : IsHolomorphicDisc (Metric.ball (0 : H) 1) ψ := by
      refine ⟨((differentiable_id.div_const (‖u‖ : ℂ)).smul_const u).differentiableOn,
        fun ζ hζ ↦ ?_⟩
      rw [mem_ball_zero_iff] at hζ ⊢
      dsimp only [ψ]
      rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_mul_cancel₀ _ hpos.ne']
      exact hζ
    refine ⟨unitBallMobius z ∘ ψ,
      hψ_disc.comp_map (differentiableOn_unitBallMobius hz) (mapsTo_unitBallMobius hz),
      by simp [ψ], ?_⟩
    change unitBallMobius z (((‖u‖ : ℂ) / (‖u‖ : ℂ)) • u) = w
    rw [div_self hne, one_smul]
    exact unitBallMobius_unitBallMobius hz hw

/-- **Exact Lempert function on complex Hilbert unit balls**: for all `z, w ∈ Metric.ball 0 1`,
`lempertDistOn (Metric.ball 0 1) z w = Real.artanh ‖unitBallMobius z w‖`. -/
theorem lempertDistOn_unitBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z w : H} (hz : z ∈ Metric.ball (0 : H) 1) (hw : w ∈ Metric.ball (0 : H) 1) :
    lempertDistOn (Metric.ball (0 : H) 1) z w = Real.artanh ‖unitBallMobius z w‖ := by
  obtain ⟨φ₀, hφ₀, h0, hrw⟩ := exists_holomorphicDisc_unitBall_mobius hz hw
  have hr_mem : ‖unitBallMobius z w‖ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_ball_zero_iff.mp (mapsTo_unitBallMobius hz hw)⟩
  have hupp : lempertDistOn (Metric.ball (0 : H) 1) z w ≤ Real.artanh ‖unitBallMobius z w‖ := by
    rw [lempertDistOn_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, r, -, ⟨hr0, hr1⟩, -, -, rfl⟩
                          exact hr0.trans (Real.self_le_artanh hr0 hr1)⟩
      ⟨φ₀, ‖unitBallMobius z w‖, hφ₀, hr_mem, h0, hrw, rfl⟩
  have hk_le : kobayashiDistOn (Metric.ball (0 : H) 1) z w ≤
      lempertDistOn (Metric.ball (0 : H) 1) z w :=
    kobayashiDistOn_le_lempertDistOn ⟨φ₀, ‖unitBallMobius z w‖, hφ₀, hr_mem, h0, hrw⟩
  have hchain : Nonempty (KobayashiChain (Metric.ball (0 : H) 1) z w) :=
    nonempty_kobayashiChain_of_isOpen_convex isOpen_ball (convex_ball 0 1) hz hw
  have hlow : Real.artanh ‖unitBallMobius z w‖ ≤ kobayashiDistOn (Metric.ball (0 : H) 1) z w := by
    rw [← poincareCaratheodoryDistOn_unitBall hz hw]
    exact (poincareCaratheodoryDistOn_le_kobayashiDistOn hz hw hchain).2
  exact le_antisymm hupp (hlow.trans hk_le)

/-- **Exact Kobayashi distance on complex Hilbert unit balls**: for all `z, w ∈ Metric.ball 0 1`,
`kobayashiDistOn (Metric.ball 0 1) z w = Real.artanh ‖unitBallMobius z w‖`, coinciding with both
`poincareCaratheodoryDistOn` and `lempertDistOn`. -/
theorem kobayashiDistOn_unitBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z w : H} (hz : z ∈ Metric.ball (0 : H) 1) (hw : w ∈ Metric.ball (0 : H) 1) :
    kobayashiDistOn (Metric.ball (0 : H) 1) z w = Real.artanh ‖unitBallMobius z w‖ := by
  obtain ⟨φ₀, hφ₀, h0, hrw⟩ := exists_holomorphicDisc_unitBall_mobius hz hw
  have hr_mem : ‖unitBallMobius z w‖ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_ball_zero_iff.mp (mapsTo_unitBallMobius hz hw)⟩
  have hk_le : kobayashiDistOn (Metric.ball (0 : H) 1) z w ≤
      Real.artanh ‖unitBallMobius z w‖ :=
    (kobayashiDistOn_le_lempertDistOn ⟨φ₀, ‖unitBallMobius z w‖, hφ₀, hr_mem, h0, hrw⟩).trans_eq
      (lempertDistOn_unitBall hz hw)
  have hchain : Nonempty (KobayashiChain (Metric.ball (0 : H) 1) z w) :=
    nonempty_kobayashiChain_of_isOpen_convex isOpen_ball (convex_ball 0 1) hz hw
  have hlow : Real.artanh ‖unitBallMobius z w‖ ≤ kobayashiDistOn (Metric.ball (0 : H) 1) z w := by
    rw [← poincareCaratheodoryDistOn_unitBall hz hw]
    exact (poincareCaratheodoryDistOn_le_kobayashiDistOn hz hw hchain).2
  exact le_antisymm hk_le hlow

end InvariantMetricChain

/-! ### 4. Carathéodory, Kobayashi, and Brody Hyperbolicity Hierarchy -/

section Hyperbolicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subset `U ⊆ E` is **Brody hyperbolic** if every entire holomorphic curve `f : ℂ → E` mapping
`Set.univ` into `U` is constant. -/
def IsBrodyHyperbolicOn (U : Set E) : Prop :=
  ∀ f : ℂ → E, Differentiable ℂ f → MapsTo f Set.univ U → ∀ z w : ℂ, f z = f w

/-- Definitional unfolding of `PaperLib.Complex.IsBrodyHyperbolicOn`. -/
theorem isBrodyHyperbolicOn_def (U : Set E) :
    IsBrodyHyperbolicOn U =
      (∀ f : ℂ → E, Differentiable ℂ f → MapsTo f Set.univ U → ∀ z w : ℂ, f z = f w) := by
  rfl

@[grind =]
theorem isBrodyHyperbolicOn_iff {U : Set E} :
    IsBrodyHyperbolicOn U ↔
      ∀ f : ℂ → E, Differentiable ℂ f → MapsTo f Set.univ U → ∀ z w : ℂ, f z = f w := by
  rfl

/-- A subset `U ⊆ E` is **Carathéodory hyperbolic** if `caratheodoryDistOn U` separates points of
`U`. -/
def IsCaratheodoryHyperbolicOn (U : Set E) : Prop :=
  ∀ z ∈ U, ∀ w ∈ U, caratheodoryDistOn U z w = 0 → z = w

/-- Definitional unfolding of `PaperLib.Complex.IsCaratheodoryHyperbolicOn`. -/
theorem isCaratheodoryHyperbolicOn_def (U : Set E) :
    IsCaratheodoryHyperbolicOn U =
      (∀ z ∈ U, ∀ w ∈ U, caratheodoryDistOn U z w = 0 → z = w) := by
  rfl

@[grind =]
theorem isCaratheodoryHyperbolicOn_iff {U : Set E} :
    IsCaratheodoryHyperbolicOn U ↔
      ∀ z ∈ U, ∀ w ∈ U, caratheodoryDistOn U z w = 0 → z = w := by
  rfl

/-- A subset `U ⊆ E` is **Kobayashi hyperbolic** if `kobayashiDistOn U` separates points of `U`. -/
def IsKobayashiHyperbolicOn (U : Set E) : Prop :=
  ∀ z ∈ U, ∀ w ∈ U, kobayashiDistOn U z w = 0 → z = w

/-- Definitional unfolding of `PaperLib.Complex.IsKobayashiHyperbolicOn`. -/
theorem isKobayashiHyperbolicOn_def (U : Set E) :
    IsKobayashiHyperbolicOn U =
      (∀ z ∈ U, ∀ w ∈ U, kobayashiDistOn U z w = 0 → z = w) := by
  rfl

@[grind =]
theorem isKobayashiHyperbolicOn_iff {U : Set E} :
    IsKobayashiHyperbolicOn U ↔
      ∀ z ∈ U, ∀ w ∈ U, kobayashiDistOn U z w = 0 → z = w := by
  rfl

/-- **Carathéodory hyperbolicity implies Kobayashi hyperbolicity** on chain-connected domains. -/
theorem IsCaratheodoryHyperbolicOn.isKobayashiHyperbolicOn {U : Set E}
    (hC : IsCaratheodoryHyperbolicOn U)
    (hchain : ∀ z ∈ U, ∀ w ∈ U, Nonempty (KobayashiChain U z w)) :
    IsKobayashiHyperbolicOn U := by
  intro z hz w hw hk0
  obtain ⟨hlt1, hle⟩ := poincareCaratheodoryDistOn_le_kobayashiDistOn hz hw (hchain z hz w hw)
  rw [hk0, poincareCaratheodoryDistOn_def] at hle
  have hnn : 0 ≤ caratheodoryDistOn U z w := caratheodoryDistOn_nonneg hz hw
  have hc0 : caratheodoryDistOn U z w = 0 :=
    le_antisymm ((Real.self_le_artanh hnn hlt1).trans hle) hnn
  exact hC z hz w hw hc0

private lemma kobayashiDistOn_univ_eq_zero (z w : ℂ) :
    kobayashiDistOn (Set.univ : Set ℂ) z w = 0 := by
  refine le_antisymm ?_ (kobayashiDistOn_nonneg Set.univ z w)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  by_cases hzw : w = z
  · subst hzw; simp [hε.le]
  · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    let r : ℝ := Real.tanh (min ε 1) / 2
    have htanh_pos : 0 < Real.tanh (min ε 1) := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono (lt_min hε zero_lt_one)
    have hr_pos : 0 < r := half_pos htanh_pos
    have hr_lt1 : r < 1 := by have := Real.tanh_lt_one (min ε 1); dsimp only [r]; linarith
    let R : ℝ := ‖w - z‖ / r
    have hR_pos : 0 < R := div_pos hpos hr_pos
    have hw_mem : w ∈ Metric.ball z R := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [R]
      exact (lt_div_iff₀ hr_pos).mpr (by nlinarith)
    have hup := kobayashiDistOn_le_artanh_div hR_pos (subset_univ _) hw_mem
    have hdiv : ‖w - z‖ / R = r := by dsimp only [R]; field_simp [hpos.ne', hr_pos.ne']
    rw [hdiv] at hup
    have hlt : Real.artanh r < Real.artanh (Real.tanh (min ε 1)) :=
      (Real.artanh_lt_artanh_iff ⟨by linarith, hr_lt1⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mpr (by dsimp only [r]; linarith)
    rw [Real.artanh_tanh] at hlt
    exact (hup.trans_lt hlt).le.trans (min_le_left ε 1)

/-- **Kobayashi hyperbolicity implies Brody hyperbolicity** on any subset `U ⊆ E`. -/
theorem IsKobayashiHyperbolicOn.isBrodyHyperbolicOn {U : Set E}
    (hK : IsKobayashiHyperbolicOn U) :
    IsBrodyHyperbolicOn U := by
  intro f hf hmaps z w
  have hne : Nonempty (KobayashiChain (Set.univ : Set ℂ) z w) :=
    nonempty_kobayashiChain_of_isOpen_convex isOpen_univ convex_univ (mem_univ z) (mem_univ w)
  have hcontr := kobayashiDistOn_map_le hf.differentiableOn hmaps hne
  rw [kobayashiDistOn_univ_eq_zero] at hcontr
  exact hK (f z) (hmaps (mem_univ z)) (f w) (hmaps (mem_univ w))
    (le_antisymm hcontr (kobayashiDistOn_nonneg U (f z) (f w)))

/-- **Hahn–Banach Carathéodory hyperbolicity of bounded subsets**: every bounded subset `U ⊆ E` of a
complex normed space is Carathéodory hyperbolic. -/
theorem isCaratheodoryHyperbolicOn_of_isBounded {U : Set E} (hU_bdd : Bornology.IsBounded U) :
    IsCaratheodoryHyperbolicOn U := by
  intro z hz w hw hc0
  by_contra hzw
  have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzw))
  obtain ⟨C, hC⟩ := hU_bdd.subset_closedBall z
  let R : ℝ := max C 0 + 1
  have hR : 0 < R := by positivity
  have hU_R : ∀ u ∈ U, ‖u - z‖ < R := fun u hu ↦ by
    have hmem : ‖u - z‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hu
    linarith [le_max_left C 0]
  obtain ⟨L, hL_norm, hL_val⟩ := exists_dual_vector ℂ (w - z) hpos.ne'
  let f : E → ℂ := fun u ↦ (R : ℂ)⁻¹ * L (u - z)
  have hf_diff : DifferentiableOn ℂ f U :=
    ((differentiable_const (R : ℂ)⁻¹).mul
      (L.differentiable.comp (differentiable_id.sub_const z))).differentiableOn
  have hf_maps : MapsTo f U (Metric.ball (0 : ℂ) 1) := fun u hu ↦ by
    rw [mem_ball_zero_iff]
    simp only [f, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hLu : ‖L (u - z)‖ ≤ ‖u - z‖ := by simpa [hL_norm] using L.le_opNorm (u - z)
    calc R⁻¹ * ‖L (u - z)‖ ≤ R⁻¹ * ‖u - z‖ := mul_le_mul_of_nonneg_left hLu (inv_nonneg.mpr hR.le)
      _ < R⁻¹ * R := mul_lt_mul_of_pos_left (hU_R u hu) (inv_pos.mpr hR)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hlow := le_caratheodoryDistOn hw hz hf_diff hf_maps
  rw [caratheodoryDistOn_comm, hc0] at hlow
  have hfz : f z = 0 := by simp [f]
  have hfw : ‖f w‖ = ‖w - z‖ / R := by
    simp only [f, hL_val, RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hpos.le, div_eq_inv_mul]
  rw [hfz, TauCeti.pseudoHyperbolicExpr_zero_right, hfw] at hlow
  linarith [div_pos hpos hR]

/-- Every bounded open convex subset `U ⊆ E` of a complex normed space is Kobayashi hyperbolic. -/
theorem isKobayashiHyperbolicOn_of_isOpen_convex_isBounded {U : Set E}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) :
    IsKobayashiHyperbolicOn U :=
  (isCaratheodoryHyperbolicOn_of_isBounded hU_bdd).isKobayashiHyperbolicOn
    fun _ hz _ hw ↦ nonempty_kobayashiChain_of_isOpen_convex hU_open hU_conv hz hw

/-- **Liouville Brody hyperbolicity**: every bounded subset `U ⊆ E` is Brody hyperbolic. -/
theorem isBrodyHyperbolicOn_of_isBounded {U : Set E} (hU_bdd : Bornology.IsBounded U) :
    IsBrodyHyperbolicOn U := by
  intro f hf hmaps z w
  exact hf.apply_eq_apply_of_bounded
    (hU_bdd.subset (Set.range_subset_iff.mpr fun ζ ↦ hmaps (mem_univ ζ))) z w

/-- In any nontrivial complex normed space `E`, `Set.univ : Set E` is not Brody hyperbolic. -/
theorem not_isBrodyHyperbolicOn_univ [Nontrivial E] :
    ¬ IsBrodyHyperbolicOn (Set.univ : Set E) := by
  intro hbrody
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have heq := hbrody (fun ζ : ℂ ↦ ζ • v) (differentiable_id.smul_const v)
    (fun _ _ ↦ mem_univ _) 1 0
  simp only [one_smul, zero_smul] at heq
  exact hv heq

end Hyperbolicity

/-! ### 5. Cartan Bounded Symmetric Domains and Harish-Chandra Realizations -/

section BoundedSymmetricDomain

/-- **Cartan's geometric definition of a bounded symmetric domain**: `Ω ⊆ E` is open, connected
(hence nonempty), and bounded, and every point `p ∈ Ω` admits an involutive biholomorphic symmetry
`s` of `Ω` fixing `p` with `fderiv ℂ s p = -ContinuousLinearMap.id ℂ E`. -/
def IsBoundedSymmetricDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ Ω, ∃ s : E → E,
      IsBiholomorphicOn s Ω Ω ∧ s p = p ∧ EqOn (s ∘ s) id Ω ∧
        fderiv ℂ s p = -ContinuousLinearMap.id ℂ E

/-- Definitional unfolding of `PaperLib.Complex.IsBoundedSymmetricDomain`. -/
theorem isBoundedSymmetricDomain_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) :
    IsBoundedSymmetricDomain Ω =
      (IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
        ∀ p ∈ Ω, ∃ s : E → E,
          IsBiholomorphicOn s Ω Ω ∧ s p = p ∧ EqOn (s ∘ s) id Ω ∧
            fderiv ℂ s p = -ContinuousLinearMap.id ℂ E) := by
  rfl

@[grind =]
theorem isBoundedSymmetricDomain_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} :
    IsBoundedSymmetricDomain Ω ↔
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
        ∀ p ∈ Ω, ∃ s : E → E,
          IsBiholomorphicOn s Ω Ω ∧ s p = p ∧ EqOn (s ∘ s) id Ω ∧
            fderiv ℂ s p = -ContinuousLinearMap.id ℂ E := by
  rfl

/-- Every bounded symmetric domain is Carathéodory hyperbolic. -/
theorem IsBoundedSymmetricDomain.isCaratheodoryHyperbolicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hΩ : IsBoundedSymmetricDomain Ω) :
    IsCaratheodoryHyperbolicOn Ω :=
  isCaratheodoryHyperbolicOn_of_isBounded hΩ.2.2.1

/-- Every bounded symmetric domain is Brody hyperbolic. -/
theorem IsBoundedSymmetricDomain.isBrodyHyperbolicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hΩ : IsBoundedSymmetricDomain Ω) :
    IsBrodyHyperbolicOn Ω :=
  isBrodyHyperbolicOn_of_isBounded hΩ.2.2.1

/-- **Cartan uniqueness of geodesic symmetry**: on a bounded connected open domain `Ω` in a
finite-dimensional complex normed space `E`, at most one biholomorphic automorphism of `Ω` fixes
`p ∈ Ω` with complex Fréchet derivative `-id` at `p`. -/
theorem eqOn_symmetry_of_isBoundedSymmetricDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : E} (hp : p ∈ Ω) {s₁ s₂ : E → E}
    (hs₁ : IsBiholomorphicOn s₁ Ω Ω) (hs₂ : IsBiholomorphicOn s₂ Ω Ω)
    (hp₁ : s₁ p = p) (hp₂ : s₂ p = p)
    (hd₁ : fderiv ℂ s₁ p = -ContinuousLinearMap.id ℂ E)
    (hd₂ : fderiv ℂ s₂ p = -ContinuousLinearMap.id ℂ E) :
    EqOn s₁ s₂ Ω := by
  obtain ⟨hs₁_d, hs₁_bij, g₁, hg₁_d, hleft₁, hright₁⟩ := isBiholomorphicOn_iff.mp hs₁
  obtain ⟨hs₂_d, hs₂_bij, _, _, _, _⟩ := isBiholomorphicOn_iff.mp hs₂
  have hg₁_maps : MapsTo g₁ Ω Ω := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hs₁_bij.surjOn hw
    exact (hleft₁ hz).symm ▸ hz
  have hg₁_p : g₁ p = p := by
    have h := hleft₁ hp
    rwa [hp₁] at h
  have hev_left : (g₁ ∘ s₁) =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (hΩ_open.mem_nhds hp) fun z hz ↦ hleft₁ hz
  have hcomp_d1 : (fderiv ℂ g₁ p).comp (fderiv ℂ s₁ p) = ContinuousLinearMap.id ℂ E := by
    have h := fderiv_comp p (hg₁_d.differentiableAt (hΩ_open.mem_nhds (hp₁.symm ▸ hp)))
      (hs₁_d.differentiableAt (hΩ_open.mem_nhds hp))
    rw [hp₁] at h
    exact h.symm.trans (hev_left.fderiv_eq.trans fderiv_id)
  have hd_g₁ : fderiv ℂ g₁ p = -ContinuousLinearMap.id ℂ E := by
    rw [hd₁] at hcomp_d1
    ext v
    have hv := DFunLike.congr_fun hcomp_d1 (-v)
    simpa using hv
  let f : E → E := g₁ ∘ s₂
  have hf_diff : DifferentiableOn ℂ f Ω := hg₁_d.comp hs₂_d hs₂_bij.mapsTo
  have hf_maps : MapsTo f Ω Ω := hg₁_maps.comp hs₂_bij.mapsTo
  have hfp : f p = p := by simp [f, hp₂, hg₁_p]
  have hfd : fderiv ℂ f p = ContinuousLinearMap.id ℂ E := by
    have h := fderiv_comp p (hg₁_d.differentiableAt (hΩ_open.mem_nhds (hp₂.symm ▸ hp)))
      (hs₂_d.differentiableAt (hΩ_open.mem_nhds hp))
    rw [hp₂, hd_g₁, hd₂] at h
    ext v
    simpa [f] using DFunLike.congr_fun h v
  have heq_id : EqOn f id Ω :=
    cartan_uniqueness_of_finiteDimensional hΩ_bdd hΩ_conn hΩ_open hp hf_diff hf_maps hfp hfd
  intro z hz
  have hz_eq : g₁ (s₂ z) = z := heq_id hz
  have h1 := congrArg s₁ hz_eq
  rw [hright₁ (hs₂_bij.mapsTo hz)] at h1
  exact h1.symm

private lemma isBiholomorphicOn_neg_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hneg : ∀ z ∈ Ω, -z ∈ Ω) :
    IsBiholomorphicOn (fun z : E ↦ -z) Ω Ω := by
  refine isBiholomorphicOn_iff.mpr ⟨differentiable_id.neg.differentiableOn,
    ⟨fun z hz ↦ hneg z hz, neg_injective.injOn, fun z hz ↦ ⟨-z, hneg z hz, neg_neg z⟩⟩,
    fun z ↦ -z, differentiable_id.neg.differentiableOn, fun z _ ↦ neg_neg z, fun z _ ↦ neg_neg z⟩

private lemma exists_conjugated_symmetry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω) (hneg : ∀ z ∈ Ω, -z ∈ Ω)
    {p : E} (hp : p ∈ Ω) {φ : E → E} (hφ : IsBiholomorphicOn φ Ω Ω) (hφp : φ p = 0) :
    ∃ s : E → E,
      IsBiholomorphicOn s Ω Ω ∧ s p = p ∧ EqOn (s ∘ s) id Ω ∧
        fderiv ℂ s p = -ContinuousLinearMap.id ℂ E := by
  obtain ⟨hφ_d, hφ_bij, ψ, hψ_d, hleft, hright⟩ := isBiholomorphicOn_iff.mp hφ
  have hψ_maps : MapsTo ψ Ω Ω := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hφ_bij.surjOn hw
    exact (hleft hz).symm ▸ hz
  have hψ_biholo : IsBiholomorphicOn ψ Ω Ω :=
    isBiholomorphicOn_iff.mpr ⟨hψ_d,
      ⟨hψ_maps, fun x hx y hy hxy ↦ by rw [← hright hx, ← hright hy, hxy],
        fun z hz ↦ ⟨φ z, hφ_bij.mapsTo hz, hleft hz⟩⟩,
      φ, hφ_d, hright, hleft⟩
  let s : E → E := fun z ↦ ψ (-φ z)
  have hs_biholo : IsBiholomorphicOn s Ω Ω :=
    hψ_biholo.comp ((isBiholomorphicOn_neg_of_neg_mem hneg).comp hφ)
  have hψ0 : ψ 0 = p := by
    have h := hleft hp
    rwa [hφp] at h
  have hsp : s p = p := by simp [s, hφp, hψ0]
  have hs_inv : EqOn (s ∘ s) id Ω := fun z hz ↦ by
    dsimp only [Function.comp_apply, s, id]
    have h1 : -φ z ∈ Ω := hneg (φ z) (hφ_bij.mapsTo hz)
    rw [hright h1, neg_neg, hleft hz]
  have hev_left : (ψ ∘ φ) =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (hΩ_open.mem_nhds hp) fun z hz ↦ hleft hz
  have hcomp_id : (fderiv ℂ ψ 0).comp (fderiv ℂ φ p) = ContinuousLinearMap.id ℂ E := by
    have hφp_mem : φ p ∈ Ω := hφp.symm ▸ h0
    have h := fderiv_comp p (hψ_d.differentiableAt (hΩ_open.mem_nhds hφp_mem))
      (hφ_d.differentiableAt (hΩ_open.mem_nhds hp))
    rw [hφp] at h
    exact h.symm.trans (hev_left.fderiv_eq.trans fderiv_id)
  have hs_fd : fderiv ℂ s p = -ContinuousLinearMap.id ℂ E := by
    have hneg_φ : HasFDerivAt (fun z : E ↦ -φ z) (-fderiv ℂ φ p) p :=
      (hφ_d.differentiableAt (hΩ_open.mem_nhds hp)).hasFDerivAt.neg
    have hψ_at : HasFDerivAt ψ (fderiv ℂ ψ 0) (-φ p) := by
      rw [hφp, neg_zero]
      exact (hψ_d.differentiableAt (hΩ_open.mem_nhds h0)).hasFDerivAt
    have hs_at : HasFDerivAt s ((fderiv ℂ ψ 0).comp (-fderiv ℂ φ p)) p :=
      hψ_at.comp p hneg_φ
    rw [hs_at.fderiv, ContinuousLinearMap.comp_neg, hcomp_id]
  exact ⟨s, hs_biholo, hsp, hs_inv, hs_fd⟩

/-- **Every Harish-Chandra bounded symmetric domain satisfies Cartan's geometric axioms**
`PaperLib.Complex.IsBoundedSymmetricDomain`. -/
theorem HarishChandraDomain.isBoundedSymmetricDomain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (D : HarishChandraDomain E) :
    IsBoundedSymmetricDomain D.domain := by
  have hneg : ∀ z ∈ D.domain, -z ∈ D.domain := fun z hz ↦ by
    simpa using D.balanced_domain z hz (-1 : ℂ) (by simp)
  refine ⟨D.isOpen_domain, ⟨⟨0, D.zero_mem_domain⟩, D.convex_domain.isPreconnected⟩,
    D.isBounded_domain, fun p hp ↦ ?_⟩
  exact exists_conjugated_symmetry D.isOpen_domain D.zero_mem_domain hneg hp
    (D.isBiholomorphicOn_symmetry p hp) (D.symmetry_self p hp)

/-- The open Hilbert unit ball `Metric.ball (0 : E) 1` in any complex inner product space `E`
(finite- or infinite-dimensional) is a Cartan bounded symmetric domain. -/
theorem isBoundedSymmetricDomain_unitBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    IsBoundedSymmetricDomain (Metric.ball (0 : E) 1) := by
  have hneg : ∀ z ∈ Metric.ball (0 : E) 1, -z ∈ Metric.ball (0 : E) 1 :=
    fun z hz ↦ by simpa [mem_ball_zero_iff] using hz
  refine ⟨isOpen_ball, ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩,
    isBounded_ball, fun p hp ↦ ?_⟩
  exact exists_conjugated_symmetry isOpen_ball (mem_ball_self zero_lt_one) hneg hp
    (isBiholomorphicOn_unitBallMobius hp) (unitBallMobius_self p)

/-- Every classical Type $\mathrm{I}_{p,q}$ contractive rectangular matrix domain
`(matrixHarishChandraDomain p q).domain` (`p, q ≥ 1`) is a Cartan bounded symmetric domain. -/
theorem isBoundedSymmetricDomain_matrixHarishChandraDomain (p q : ℕ) [NeZero p] [NeZero q] :
    IsBoundedSymmetricDomain (matrixHarishChandraDomain p q).domain :=
  HarishChandraDomain.isBoundedSymmetricDomain (matrixHarishChandraDomain p q)

end BoundedSymmetricDomain

end PaperLib.Complex
