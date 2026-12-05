module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.Dynamics.Teichmuller.HodgeNorm
public import PaperLib.Dynamics.Teichmuller.KontsevichZorich
public import PaperLib.Dynamics.Teichmuller.ParabolicAveraging
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Parabolic Følner Measures, Polish Ergodic Disintegration, and Symplectic Oseledets Splitting

Foundations (under standard Lean axioms) for Eskin–Mirzakhani–Mohammadi parabolic measure rigidity
and the symplectic
Kontsevich–Zorich Oseledets splitting on canonical carrier spaces (second-countable locally
compact Hausdorff spaces are already Polish via
`TopologicalSpace.polishSpace_of_locallyCompact_secondCountable` in
`PaperLib.MeasureTheory.Constructions.OpenSection`):

1. Planar rotations `Dynamics.sl2Rotation`, angular-geodesic averages
   `Dynamics.angularGeodesicAverage`, and parabolic Følner probability measures
   `Dynamics.parabolicFolnerMeasure` / `Dynamics.parabolicFolnerProbMeasure` evaluated via
   `Dynamics.parabolicFolnerAverage`.
2. Orbit convex combinations `Dynamics.IsOrbitConvexComb`, the Alaoglu–Birkhoff $L^2(\nu)$ ergodic
   projection `Dynamics.exists_parabolicInvariant_l2_projection`, Polish Borel ergodic
   disintegration `Dynamics.parabolicErgodicKernel`, and automatic $\mathrm{SL}_2(\mathbb{R})$
   invariance upgrade `Dynamics.smulInvariantMeasure_sl2_of_parabolic_ergodic_rigidity`.
3. Strong mixing (`Dynamics.IsStrongMixingFlow`) implies flow ergodicity
   (`Dynamics.isErgodicFlow_of_isStrongMixingFlow`), together with proxy-free Hodge–symplectic
   Cauchy–Schwarz bounds, Lyapunov-sum symplectic vanishing, paired symplectic $2$-planes, and
   Lagrangian unstable/stable Oseledets subspaces with genus-$1$ base-case and sharpness witnesses.

## Main declarations

- `Dynamics.sl2Rotation`, `Dynamics.sl2Rotation_zero`, `Dynamics.sl2Rotation_add`,
  `Dynamics.continuous_sl2Rotation`, `Dynamics.angularGeodesicAverage`,
  `Dynamics.abs_angularGeodesicAverage_le`, `Dynamics.parabolicFolnerMeasure`,
  `Dynamics.isProbabilityMeasure_parabolicFolnerMeasure`, `Dynamics.parabolicFolnerProbMeasure`,
  `Dynamics.integral_parabolicFolnerMeasure`.
- `Dynamics.IsOrbitConvexComb`, `Dynamics.exists_parabolicInvariant_l2_projection`,
  `Dynamics.parabolicErgodicKernel`, `Dynamics.bind_parabolicErgodicKernel_eq`,
  `Dynamics.ae_isProbabilityMeasure_parabolicErgodicKernel`,
  `Dynamics.ae_smulInvariantMeasure_parabolicErgodicKernel`,
  `Dynamics.ae_ergodicSMul_parabolicErgodicKernel`,
  `Dynamics.smulInvariantMeasure_sl2_of_parabolic_ergodic_rigidity`.
- `Dynamics.IsStrongMixingFlow`, `Dynamics.isErgodicFlow_of_isStrongMixingFlow`,
  `Dynamics.IsSymplecticOrthogonal`, `Dynamics.IsSymplecticNonDegenerateSubspace`,
  `Dynamics.isSymplecticOrthogonal_self_iff_isIsotropic`,
  `Dynamics.isLagrangian_iff_isSymplecticOrthogonal_and_two_mul_finrank`,
  `Dynamics.abs_symplecticForm_le_hodgeNorm_mul`,
  `Dynamics.symplecticForm_eq_zero_of_lyapunov_sum_ne_zero`,
  `Dynamics.HasSimpleSymplecticOseledetsAt`, `Dynamics.isSymplecticOrthogonal_oseledetsLine`,
  `Dynamics.kzSymplecticPlane`, `Dynamics.finrank_kzSymplecticPlane`,
  `Dynamics.isSymplecticNonDegenerateSubspace_kzSymplecticPlane`,
  `Dynamics.iSup_kzSymplecticPlane_eq_top`, `Dynamics.iSupIndep_kzSymplecticPlane`,
  `Dynamics.pairwise_isSymplecticOrthogonal_kzSymplecticPlane`, `Dynamics.map_kzSymplecticPlane`,
  `Dynamics.kzUnstableSubspace`, `Dynamics.finrank_kzUnstableSubspace`,
  `Dynamics.isLagrangian_kzUnstableSubspace`, `Dynamics.kzStableSubspace`,
  `Dynamics.finrank_kzStableSubspace`, `Dynamics.isLagrangian_kzStableSubspace`,
  `Dynamics.exists_hasSimpleSymplecticOseledetsAt_tautologicalHyperbolic`,
  `Dynamics.not_hasSimpleSymplecticOseledetsAt_idCocycle`.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MatrixGroups NNReal

namespace Dynamics

/-! ### 1. Planar rotations, angular-geodesic averages, and parabolic Følner measures -/

section RotationAndAverages

/-- Planar rotation matrix $r_\theta = \bigl(\begin{smallmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{R})$. -/
noncomputable def sl2Rotation (θ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then Real.cos θ else if i = 0 ∧ j = 1 then -Real.sin θ
      else if i = 1 ∧ j = 0 then Real.sin θ else Real.cos θ,
    by rw [Matrix.det_fin_two]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]⟩

lemma sl2Rotation_def (θ : ℝ) :
    (sl2Rotation θ : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then Real.cos θ else if i = 0 ∧ j = 1 then -Real.sin θ
      else if i = 1 ∧ j = 0 then Real.sin θ else Real.cos θ := by rw [sl2Rotation]

@[simp, grind =] lemma sl2Rotation_zero_zero (θ : ℝ) : (sl2Rotation θ).1 0 0 = Real.cos θ := by
  simp [sl2Rotation_def]

@[simp, grind =] lemma sl2Rotation_zero_one (θ : ℝ) : (sl2Rotation θ).1 0 1 = -Real.sin θ := by
  simp [sl2Rotation_def]

@[simp, grind =] lemma sl2Rotation_one_zero (θ : ℝ) : (sl2Rotation θ).1 1 0 = Real.sin θ := by
  simp [sl2Rotation_def]

@[simp, grind =] lemma sl2Rotation_one_one (θ : ℝ) : (sl2Rotation θ).1 1 1 = Real.cos θ := by
  simp [sl2Rotation_def]

/-- At $\theta = 0$, `Dynamics.sl2Rotation 0` is the identity in $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =] theorem sl2Rotation_zero : sl2Rotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- One-parameter subgroup law $r_{\theta + \varphi} = r_\theta r_\varphi$ for planar rotations. -/
theorem sl2Rotation_add (θ φ : ℝ) : sl2Rotation (θ + φ) = sl2Rotation θ * sl2Rotation φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse law $r_{-\theta} = r_\theta^{-1}$ for planar rotations. -/
@[simp, grind =] theorem sl2Rotation_neg (θ : ℝ) : sl2Rotation (-θ) = (sl2Rotation θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sl2Rotation_add, neg_add_cancel, sl2Rotation_zero])

/-- Continuity of $\theta \mapsto r_\theta \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem continuous_sl2Rotation : Continuous sl2Rotation := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact Real.continuous_cos.congr fun θ ↦ (sl2Rotation_zero_zero θ).symm
  · exact Real.continuous_sin.neg.congr fun θ ↦ (sl2Rotation_zero_one θ).symm
  · exact Real.continuous_sin.congr fun θ ↦ (sl2Rotation_one_zero θ).symm
  · exact Real.continuous_cos.congr fun θ ↦ (sl2Rotation_one_one θ).symm

private lemma abs_inv_mul_intervalIntegral_le {f : ℝ → ℝ} {L C : ℝ} (hL : 0 < L)
    (hf : ∀ t ∈ uIoc (0 : ℝ) L, |f t| ≤ C) : |L⁻¹ * ∫ t in (0 : ℝ)..L, f t| ≤ C := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hL)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L) (C := C)
    (f := f) fun t ht ↦ by simpa only [Real.norm_eq_abs] using hf t ht
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hb
  calc L⁻¹ * |∫ t in (0 : ℝ)..L, f t| ≤ L⁻¹ * (C * L) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL.le)
    _ = C := by field_simp

/-- Angular-geodesic trajectory average
$\frac{1}{T} \int_0^T \bigl(\frac{1}{2\pi} \int_0^{2\pi} \varphi((g_t r_\theta) \cdot x)\,
d\theta\bigr)\, dt$ of a bounded continuous observable $\varphi : X \to_b \mathbb{R}$. -/
noncomputable def angularGeodesicAverage {X : Type*} [TopologicalSpace X] [MulAction SL(2, ℝ) X]
    (x : X) (T : ℝ) (φ : X →ᵇ ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    φ ((sl2Geodesic t * sl2Rotation θ) • x)

lemma angularGeodesicAverage_def {X : Type*} [TopologicalSpace X] [MulAction SL(2, ℝ) X]
    (x : X) (T : ℝ) (φ : X →ᵇ ℝ) :
    angularGeodesicAverage x T φ =
      T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        φ ((sl2Geodesic t * sl2Rotation θ) • x) := by rw [angularGeodesicAverage]

@[simp, grind =] lemma angularGeodesicAverage_apply {X : Type*} [TopologicalSpace X]
    [MulAction SL(2, ℝ) X] (x : X) (T : ℝ) (φ : X →ᵇ ℝ) :
    angularGeodesicAverage x T φ =
      T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        φ ((sl2Geodesic t * sl2Rotation θ) • x) := angularGeodesicAverage_def x T φ

lemma angularGeodesicAverage_zero_fun {X : Type*} [TopologicalSpace X]
    [MulAction SL(2, ℝ) X] (x : X) (T : ℝ) : angularGeodesicAverage x T (0 : X →ᵇ ℝ) = 0 := by simp

lemma angularGeodesicAverage_const {X : Type*} [TopologicalSpace X] [MulAction SL(2, ℝ) X]
    (x : X) {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    angularGeodesicAverage x T (BoundedContinuousFunction.const X c) = c := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [angularGeodesicAverage_def, BoundedContinuousFunction.const_apply,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- Uniform sup-norm bound `|angularGeodesicAverage x T φ| ≤ ‖φ‖` for $T > 0$ and
$\varphi \in C_b(X)$. -/
theorem abs_angularGeodesicAverage_le {X : Type*} [TopologicalSpace X] [MulAction SL(2, ℝ) X]
    (x : X) {T : ℝ} (hT : 0 < T) (φ : X →ᵇ ℝ) : |angularGeodesicAverage x T φ| ≤ ‖φ‖ := by
  rw [angularGeodesicAverage_def]
  exact abs_inv_mul_intervalIntegral_le hT fun t _ ↦
    abs_inv_mul_intervalIntegral_le (by positivity) fun θ _ ↦
      by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm _

/-- Parabolic Følner empirical measure
$\nu_{\mu_0, S_0, T} = (2 S_0 T)^{-1} \int_0^T \int_{-S_0}^{S_0} (g_t u_s)_* \mu_0\,ds\,dt$
given by pushing forward $\mathrm{Leb}|_{(0, T]} \otimes \mathrm{Leb}|_{(-S_0, S_0]} \otimes \mu_0$
along $((t, s), y) \mapsto (g_t u_s) \cdot y$. -/
noncomputable def parabolicFolnerMeasure {X : Type*} [MeasurableSpace X] [MulAction SL(2, ℝ) X]
    (μ₀ : Measure X) (S₀ T : ℝ) : Measure X :=
  (ENNReal.ofReal (2 * S₀ * T))⁻¹ •
    (((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-S₀) S₀))).prod μ₀).map
      (fun q : (ℝ × ℝ) × X ↦ (sl2Geodesic q.1.1 * sl2UpperHorocycle q.1.2) • q.2)

lemma parabolicFolnerMeasure_def {X : Type*} [MeasurableSpace X] [MulAction SL(2, ℝ) X]
    (μ₀ : Measure X) (S₀ T : ℝ) :
    parabolicFolnerMeasure μ₀ S₀ T =
      (ENNReal.ofReal (2 * S₀ * T))⁻¹ •
        (((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-S₀) S₀))).prod μ₀).map
          (fun q : (ℝ × ℝ) × X ↦ (sl2Geodesic q.1.1 * sl2UpperHorocycle q.1.2) • q.2) := by
  rw [parabolicFolnerMeasure]

@[simp, grind =] lemma parabolicFolnerMeasure_zero_measure {X : Type*} [MeasurableSpace X]
    [MulAction SL(2, ℝ) X] (S₀ T : ℝ) : parabolicFolnerMeasure (0 : Measure X) S₀ T = 0 := by
  simp [parabolicFolnerMeasure_def]

private lemma continuous_parabolicProdAct {X : Type*} [TopologicalSpace X] [MulAction SL(2, ℝ) X]
    [ContinuousSMul SL(2, ℝ) X] :
    Continuous (fun q : (ℝ × ℝ) × X ↦ (sl2Geodesic q.1.1 * sl2UpperHorocycle q.1.2) • q.2) :=
  ((continuous_sl2Geodesic.comp (continuous_fst.comp continuous_fst)).mul
    (continuous_sl2UpperHorocycle.comp (continuous_snd.comp continuous_fst))).smul continuous_snd

section FolnerMeasures

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]

/-- For a Borel probability measure $\mu_0$ and $S_0, T > 0$, `Dynamics.parabolicFolnerMeasure` is a
Borel probability measure. -/
theorem isProbabilityMeasure_parabolicFolnerMeasure (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    {S₀ T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) :
    IsProbabilityMeasure (parabolicFolnerMeasure μ₀ S₀ T) := by
  refine ⟨?_⟩
  rw [parabolicFolnerMeasure_def, smul_apply,
    Measure.map_apply continuous_parabolicProdAct.measurable MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := μ₀), mul_one]
  have hvol : (volume.restrict (Ioc (0 : ℝ) T)) univ *
      (volume.restrict (Ioc (-S₀) S₀)) univ = ENNReal.ofReal (2 * S₀ * T) := by
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      sub_neg_eq_add]
    rw [← ENNReal.ofReal_mul hT.le]; congr 1; ring
  rw [hvol, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]

/-- Bundled `ProbabilityMeasure X` associated to `Dynamics.parabolicFolnerMeasure μ₀ S₀ T`. -/
noncomputable def parabolicFolnerProbMeasure (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (S₀ T : ℝ) (hS₀ : 0 < S₀) (hT : 0 < T) : ProbabilityMeasure X :=
  ⟨parabolicFolnerMeasure μ₀ S₀ T, isProbabilityMeasure_parabolicFolnerMeasure μ₀ hS₀ hT⟩

@[simp, grind =] lemma parabolicFolnerProbMeasure_coe (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (S₀ T : ℝ) (hS₀ : 0 < S₀) (hT : 0 < T) :
    (parabolicFolnerProbMeasure μ₀ S₀ T hS₀ hT : Measure X) = parabolicFolnerMeasure μ₀ S₀ T := by
  rw [parabolicFolnerProbMeasure]; rfl

/-- Exact evaluation of `Dynamics.parabolicFolnerMeasure` against $\varphi \in C_b(X)$ equals
`Dynamics.parabolicFolnerAverage`. -/
theorem integral_parabolicFolnerMeasure (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    {S₀ T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (φ : X →ᵇ ℝ) :
    ∫ y, φ y ∂(parabolicFolnerMeasure μ₀ S₀ T) = parabolicFolnerAverage μ₀ S₀ T φ := by
  have _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
  have _ : IsFiniteMeasure (volume.restrict (Ioc (-S₀) S₀)) := ⟨by simp [Real.volume_Ioc]⟩
  let μTS := (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-S₀) S₀))
  let act : (ℝ × ℝ) × X → X := fun q ↦ (sl2Geodesic q.1.1 * sl2UpperHorocycle q.1.2) • q.2
  have hact : Continuous act := continuous_parabolicProdAct
  have hintAll : Integrable (fun q : (ℝ × ℝ) × X ↦ φ (act q)) (μTS.prod μ₀) :=
    Integrable.of_bound (φ.continuous.comp hact).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun _ ↦ φ.norm_coe_le_norm _)
  rw [parabolicFolnerMeasure_def, parabolicFolnerAverage_def, integral_smul_measure,
    integral_map hact.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_prod _ hintAll, integral_prod _ hintAll.integral_prod_left,
    ← intervalIntegral.integral_of_le hT.le, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), mul_inv, mul_comm (2 * S₀)⁻¹, mul_assoc]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith : -S₀ ≤ S₀)]

end FolnerMeasures

end RotationAndAverages

/-! ### 2. Orbit convex combinations, Alaoglu–Birkhoff projection, and parabolic disintegration -/

section OrbitConvexComb

/-- Predicate asserting that $\varphi : X \to \mathbb{R}$ is a finite convex combination of
$G$-orbit translates $x \mapsto f(g_i \cdot x)$. -/
def IsOrbitConvexComb (G : Type*) {X : Type*} [SMul G X] (f φ : X → ℝ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (g : Fin m → G),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x, φ x = ∑ i, w i * f (g i • x)

lemma isOrbitConvexComb_def (G : Type*) {X : Type*} [SMul G X] (f φ : X → ℝ) :
    IsOrbitConvexComb G f φ = ∃ (m : ℕ) (w : Fin m → ℝ) (g : Fin m → G),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x, φ x = ∑ i, w i * f (g i • x) := by
  rw [IsOrbitConvexComb]

@[simp, grind =] lemma isOrbitConvexComb_iff {G X : Type*} [SMul G X] {f φ : X → ℝ} :
    IsOrbitConvexComb G f φ ↔ ∃ (m : ℕ) (w : Fin m → ℝ) (g : Fin m → G),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x, φ x = ∑ i, w i * f (g i • x) := by
  rw [isOrbitConvexComb_def]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsOrbitConvexComb` under `Equiv.Perm (Fin 2)`. -/
theorem isOrbitConvexComb_perm_fin2 :
    IsOrbitConvexComb (Equiv.Perm (Fin 2)) (({0} : Set (Fin 2)).indicator 1)
      (fun _ ↦ (2⁻¹ : ℝ)) := by
  rw [isOrbitConvexComb_iff]
  refine ⟨2, fun _ ↦ 2⁻¹, ![1, Equiv.swap 0 1], fun _ ↦ by positivity,
    by norm_num [Fin.sum_univ_two], fun x ↦ ?_⟩
  fin_cases x <;> simp [Fin.sum_univ_two, Equiv.Perm.smul_def, Pi.single_apply]

/-- Negative `[Nontrivial]` witness for `Dynamics.IsOrbitConvexComb` on `Fin 2`. -/
theorem not_isOrbitConvexComb_perm_fin2_neg_one :
    ¬ IsOrbitConvexComb (Equiv.Perm (Fin 2)) (({0} : Set (Fin 2)).indicator 1)
      (fun _ ↦ (-1 : ℝ)) := by
  rw [isOrbitConvexComb_iff]; rintro ⟨m, w, g, hw0, _, hφ⟩
  have h0 := hφ 0
  have hnn : 0 ≤ ∑ i : Fin m,
      w i * ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) (g i • (0 : Fin 2)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  linarith

end OrbitConvexComb

section ParabolicDisintegration

private lemma memLp_indicator_one_smul {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    {g : G} (hg : Measurable (fun x : X ↦ g • x)) :
    MemLp (fun x ↦ A.indicator (1 : X → ℝ) (g • x)) 2 μ :=
  MemLp.of_bound ((measurable_one.indicator hA).comp hg).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : g • x ∈ A <;> simp [hx])

private lemma memLp_of_isOrbitConvexComb {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hact : ∀ g : G, Measurable (fun x : X ↦ g • x))
    {A : Set X} (hA : MeasurableSet A) {φ : X → ℝ}
    (hφ : IsOrbitConvexComb G (A.indicator 1) φ) : MemLp φ 2 μ := by
  rcases isOrbitConvexComb_iff.mp hφ with ⟨m, w, g, _, _, hφeq⟩
  rw [funext hφeq]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_indicator_one_smul hA (hact (g i))).const_mul (w i)

private lemma setIntegral_isOrbitConvexComb_eq {G X : Type*} [SMul G X] [MeasurableSpace X]
    {ζ : Measure X} [IsFiniteMeasure ζ]
    (hmp : ∀ g : G, MeasurePreserving (fun x : X ↦ g • x) ζ ζ)
    {A F : Set X} (hA : MeasurableSet A) (hF : MeasurableSet F)
    (hFinv : ∀ g : G, (g • ·) ⁻¹' F =ᵐ[ζ] F) {φ : X → ℝ}
    (hφ : IsOrbitConvexComb G (A.indicator 1) φ) :
    ∫ x in F, φ x ∂ζ = (ζ (A ∩ F)).toReal := by
  rcases isOrbitConvexComb_iff.mp hφ with ⟨m, w, g, _, hw1, hφeq⟩
  have hint (i : Fin m) :
      IntegrableOn (fun x ↦ w i * A.indicator (1 : X → ℝ) (g i • x)) F ζ :=
    (((memLp_indicator_one_smul hA (hmp (g i)).measurable).const_mul (w i)).integrable
      one_le_two).integrableOn
  have hterm (i : Fin m) : ∫ x in F, A.indicator (1 : X → ℝ) (g i • x) ∂ζ = (ζ (A ∩ F)).toReal :=
    calc ∫ x in F, A.indicator (1 : X → ℝ) (g i • x) ∂ζ
        = ∫ x in (g i • ·) ⁻¹' F, A.indicator (1 : X → ℝ) (g i • x) ∂ζ :=
          (setIntegral_congr_set (hFinv (g i))).symm
      _ = ∫ y in F, A.indicator (1 : X → ℝ) y ∂ζ :=
          (setIntegral_map hF (measurable_one.indicator hA).aestronglyMeasurable
            (hmp (g i)).measurable.aemeasurable).symm.trans (by rw [(hmp (g i)).map_eq])
      _ = (ζ (A ∩ F)).toReal := by simp [setIntegral_indicator hA, Measure.real_def, inter_comm]
  calc ∫ x in F, φ x ∂ζ
      = ∫ x in F, (∑ i : Fin m, w i * A.indicator (1 : X → ℝ) (g i • x)) ∂ζ :=
        setIntegral_congr_fun hF fun x _ ↦ hφeq x
    _ = ∑ i : Fin m, w i * ∫ x in F, A.indicator (1 : X → ℝ) (g i • x) ∂ζ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _
    _ = (∑ i : Fin m, w i) * (ζ (A ∩ F)).toReal := by simp_rw [hterm, ← Finset.sum_mul]
    _ = (ζ (A ∩ F)).toReal := by rw [hw1, one_mul]

/-- **Alaoglu–Birkhoff $L^2(\nu)$ ergodic projection** for a continuous
`upperParabolicSubgroup`-action preserving a Borel probability measure $\nu$. -/
theorem exists_parabolicInvariant_l2_projection {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [MulAction upperParabolicSubgroup X] [ContinuousSMul upperParabolicSubgroup X]
    {ν : Measure X} [IsProbabilityMeasure ν] [SMulInvariantMeasure upperParabolicSubgroup X ν]
    {A : Set X} (hA : MeasurableSet A) :
    ∃ (v : X → ℝ) (φ : ℕ → X → ℝ),
      Measurable v ∧ Integrable v ν ∧
      (∀ p : upperParabolicSubgroup, (fun x ↦ v (p • x)) =ᵐ[ν] v) ∧
      (∀ m : ℕ, IsOrbitConvexComb upperParabolicSubgroup (A.indicator 1) (φ m)) ∧
      Tendsto (fun m : ℕ ↦ ∫ x, |φ m x - v x| ∂ν) atTop (𝓝 0) := by
  have hmp (p : upperParabolicSubgroup) : MeasurePreserving (fun x : X ↦ p • x) ν ν :=
    measurePreserving_smul p ν
  have hactm (p : upperParabolicSubgroup) : Measurable (fun x : X ↦ p • x) := (hmp p).measurable
  let C : Set (Lp ℝ 2 ν) := {u | ∃ φ, IsOrbitConvexComb upperParabolicSubgroup (A.indicator 1) φ ∧
    ∃ hφ : MemLp φ 2 ν, u = hφ.toLp φ}
  have h0 : IsOrbitConvexComb upperParabolicSubgroup (A.indicator 1)
      (fun x ↦ ∑ _ : Fin 1, (1 : ℝ) * A.indicator 1 ((1 : upperParabolicSubgroup) • x)) :=
    isOrbitConvexComb_iff.mpr ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun _ ↦ rfl⟩
  have hCne : C.Nonempty := ⟨_, _, h0, memLp_of_isOrbitConvexComb hactm hA h0, rfl⟩
  have hCconv : Convex ℝ C := by
    rintro _ ⟨φ₁, hφ₁c, hlp₁, rfl⟩ _ ⟨φ₂, hφ₂c, hlp₂, rfl⟩ a b ha hb hab
    rcases isOrbitConvexComb_iff.mp hφ₁c with ⟨m₁, w₁, g₁, hw₁0, hw₁1, hφ₁⟩
    rcases isOrbitConvexComb_iff.mp hφ₂c with ⟨m₂, w₂, g₂, hw₂0, hw₂1, hφ₂⟩
    have h₃ : IsOrbitConvexComb upperParabolicSubgroup (A.indicator 1)
        (fun x ↦ a * φ₁ x + b * φ₂ x) :=
      isOrbitConvexComb_iff.mpr
        ⟨m₁ + m₂, Fin.append (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j), Fin.append g₁ g₂,
          fun k ↦ Fin.addCases (fun i ↦ by simp [mul_nonneg ha (hw₁0 i)])
            (fun j ↦ by simp [mul_nonneg hb (hw₂0 j)]) k,
          by simp [Fin.sum_univ_add, ← Finset.mul_sum, hw₁1, hw₂1, hab],
          fun x ↦ by simp [hφ₁ x, hφ₂ x, Fin.sum_univ_add, Finset.mul_sum, mul_assoc]⟩
    exact ⟨_, h₃, memLp_of_isOrbitConvexComb hactm hA h₃, by
      rw [← MemLp.toLp_const_smul a hlp₁, ← MemLp.toLp_const_smul b hlp₂, ← MemLp.toLp_add]; rfl⟩
  obtain ⟨vLp, hvK, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hCne.closure
    isClosed_closure.isComplete hCconv.closure (0 : Lp ℝ 2 ν)
  simp only [zero_sub, norm_neg] at hmin
  have hinvLp (p : upperParabolicSubgroup) :
      Lp.compMeasurePreserving (fun x : X ↦ p • x) (hmp p) vLp = vLp := by
    let U : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ (fun x : X ↦ p • x) (hmp p)
    have hUC : MapsTo U C C := by
      rintro _ ⟨φ, hφc, hlp, rfl⟩
      rcases isOrbitConvexComb_iff.mp hφc with ⟨m, w, gp, hw0, hw1, hφ⟩
      have hc : IsOrbitConvexComb upperParabolicSubgroup (A.indicator 1) (fun x ↦ φ (p • x)) :=
        isOrbitConvexComb_iff.mpr ⟨m, w, fun i ↦ gp i * p, hw0, hw1, fun x ↦ by simp [hφ, mul_smul]⟩
      exact ⟨_, hc, memLp_of_isOrbitConvexComb hactm hA hc, Lp.ext
        ((Lp.coeFn_compMeasurePreserving _ (hmp p)).trans
          (((hmp p).quasiMeasurePreserving.ae_eq_comp hlp.coeFn_toLp).trans
            (memLp_of_isOrbitConvexComb hactm hA hc).coeFn_toLp.symm))⟩
    have hUvK : U vLp ∈ closure C :=
      closure_minimal (hUC.subset_preimage.trans (preimage_mono subset_closure))
        (isClosed_closure.preimage U.continuous) hvK
    have hmidK : (2⁻¹ : ℝ) • (vLp + U vLp) ∈ closure C := by
      simpa [smul_add] using hCconv.closure hvK hUvK (by positivity) (by positivity) (by norm_num)
    have hi := ciInf_le (f := fun w : closure C ↦ ‖(w : Lp ℝ 2 ν)‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨_, hmidK⟩
    have hle : ‖vLp‖ ≤ 2⁻¹ * ‖vLp + U vLp‖ := by
      simpa [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)] using
        hmin.trans_le hi
    have hpar := parallelogram_law_with_norm ℝ vLp (U vLp)
    exact show U vLp = vLp from (sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [U.norm_map vLp, norm_nonneg vLp, norm_nonneg (vLp + U vLp),
        sq_nonneg ‖vLp - U vLp‖]))).symm
  obtain ⟨uSeq, huC, hutend⟩ := mem_closure_iff_seq_limit.mp hvK
  choose φ hφcomb hφlp using huC
  let v : X → ℝ := (Lp.aestronglyMeasurable vLp).mk vLp
  have hv_ae : (vLp : X → ℝ) =ᵐ[ν] v := (Lp.aestronglyMeasurable vLp).ae_eq_mk
  refine ⟨v, φ, (Lp.aestronglyMeasurable vLp).stronglyMeasurable_mk.measurable,
    ((Lp.memLp vLp).integrable one_le_two).congr hv_ae, fun p ↦ ?_, hφcomb, ?_⟩
  · exact (((hmp p).quasiMeasurePreserving.ae_eq_comp hv_ae).symm.trans
      (Lp.coeFn_compMeasurePreserving vLp (hmp p)).symm).trans (by rw [hinvLp p]; exact hv_ae)
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hutend)
    rcases hφlp m with ⟨hlp, hu_eq⟩; rw [hu_eq]
    have hsub_ae : (hlp.toLp (φ m) - vLp : Lp ℝ 2 ν) =ᵐ[ν] fun x ↦ φ m x - v x :=
      (Lp.coeFn_sub _ _).trans (hlp.coeFn_toLp.sub hv_ae)
    have hasm := (Lp.aestronglyMeasurable (hlp.toLp (φ m) - vLp)).congr hsub_ae
    simp_rw [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_eNorm hasm, ← eLpNorm_one_eq_lintegral_eNorm hasm, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      one_le_two hasm).trans_eq ?_)
    rw [measure_univ, ENNReal.one_rpow, mul_one, eLpNorm_congr_ae hsub_ae.symm]

private noncomputable def countablePiSeq (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (k : ℕ) : Set X :=
  ⋂ m ∈ (Encodable.decode (α := Finset ℕ) k).getD ∅, MeasurableSpace.natGeneratingSequence X m

private lemma measurableSet_countablePiSeq (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (k : ℕ) : MeasurableSet (countablePiSeq X k) :=
  Finset.measurableSet_biInter _ fun m _ ↦ MeasurableSpace.measurableSet_natGeneratingSequence m

private lemma countablePiSeq_encode (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (s : Finset ℕ) :
    countablePiSeq X (Encodable.encode s) =
      ⋂ m ∈ s, MeasurableSpace.natGeneratingSequence X m := by
  simp [countablePiSeq, Encodable.encodek]

private lemma measure_eq_zero_or_compl_of_countablePiSeq_inter {X : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {ζ : Measure X} [IsProbabilityMeasure ζ] {F : Set X}
    (hF : MeasurableSet F)
    (hind : ∀ k : ℕ, ζ (countablePiSeq X k ∩ F) = ζ (countablePiSeq X k) * ζ F) :
    ζ F = 0 ∨ ζ Fᶜ = 0 := by
  classical
  have hpi : IsPiSystem (range (countablePiSeq X)) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _
    let s₁ := (Encodable.decode (α := Finset ℕ) k₁).getD ∅
    let s₂ := (Encodable.decode (α := Finset ℕ) k₂).getD ∅
    refine ⟨Encodable.encode (s₁ ∪ s₂), ?_⟩
    rw [countablePiSeq_encode]; ext x
    simp only [mem_inter_iff, countablePiSeq, mem_iInter, Finset.mem_union, s₁, s₂]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
      fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩
  have hgen : mX = MeasurableSpace.generateFrom (range (countablePiSeq X)) := by
    refine le_antisymm ((MeasurableSpace.generateFrom_natGeneratingSequence X).symm.trans_le
      (MeasurableSpace.generateFrom_mono ?_)) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨m, rfl⟩
      exact ⟨Encodable.encode ({m} : Finset ℕ), by simp [countablePiSeq_encode]⟩
    · rintro _ ⟨k, rfl⟩; exact measurableSet_countablePiSeq X k
  have huniv : (⋃ _ : ℕ, countablePiSeq X (Encodable.encode (∅ : Finset ℕ))) = univ := by
    simp [countablePiSeq_encode, iUnion_const]
  have heq : ζ.restrict F = ζ F • ζ := by
    refine Measure.ext_of_generateFrom_of_iUnion (range (countablePiSeq X))
      (fun _ ↦ countablePiSeq X (Encodable.encode (∅ : Finset ℕ))) hgen hpi huniv
      (fun _ ↦ ⟨_, rfl⟩) (fun _ ↦ measure_ne_top _ _) ?_
    rintro _ ⟨k, rfl⟩
    rw [Measure.restrict_apply (measurableSet_countablePiSeq X k), smul_apply, smul_eq_mul,
      mul_comm, hind k]
  have hidem : (ζ F).toReal = (ζ F).toReal * (ζ F).toReal := by
    simpa [Measure.restrict_apply hF, ENNReal.toReal_mul] using
      congrArg (fun μ : Measure X ↦ (μ F).toReal) heq
  rcases (mul_eq_zero.mp (show (ζ F).toReal * ((ζ F).toReal - 1) = 0 by linarith)) with h0 | h1
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff (ζ F)).mp h0 |>.resolve_right (measure_ne_top ζ F))
  · right
    have hF1 : ζ F = 1 := (ENNReal.toReal_eq_one_iff (ζ F)).mp (by linarith)
    rw [measure_compl hF (measure_ne_top ζ F), measure_univ, hF1, tsub_self]

private lemma setIntegral_eq_measure_mul_of_orbitConvexComb_tendsto {G X : Type*} [SMul G X]
    [MeasurableSpace X] {ζ : Measure X} [IsProbabilityMeasure ζ]
    (hmp : ∀ g : G, MeasurePreserving (fun x : X ↦ g • x) ζ ζ)
    {A F : Set X} (hA : MeasurableSet A) (hF : MeasurableSet F)
    (hFinv : ∀ g : G, (g • ·) ⁻¹' F =ᵐ[ζ] F) {ψ : ℕ → X → ℝ} {c : ℝ}
    (hcomb : ∀ j, IsOrbitConvexComb G (A.indicator 1) (ψ j))
    (htend : Tendsto (fun j ↦ ∫ x, |ψ j x - c| ∂ζ) atTop (𝓝 0)) :
    (ζ (A ∩ F)).toReal = (ζ F).toReal * c := by
  have htF : Tendsto (fun j ↦ ∫ x in F, ψ j x ∂ζ) atTop (𝓝 (∫ _ in F, c ∂ζ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) htend
    have hψi : Integrable (ψ j) ζ :=
      (memLp_of_isOrbitConvexComb (fun g ↦ (hmp g).measurable) hA (hcomb j)).integrable one_le_two
    rw [Real.norm_eq_abs, ← integral_sub hψi.integrableOn (integrable_const c).integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral (hψi.sub (integrable_const c)).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
  have hconst : (fun j ↦ ∫ x in F, ψ j x ∂ζ) = fun _ ↦ (ζ (A ∩ F)).toReal :=
    funext fun j ↦ setIntegral_isOrbitConvexComb_eq hmp hA hF hFinv (hcomb j)
  rw [hconst] at htF
  simpa [setIntegral_const, Measure.real_def, smul_eq_mul] using
    tendsto_nhds_unique tendsto_const_nhds htF

private lemma condDistrib_congr_measure {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] {π : X → Y} {ν₁ ν₂ : Measure X}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (h : ν₁ = ν₂) :
    condDistrib id π ν₁ = condDistrib id π ν₂ := by subst h; rfl

private lemma measurePreserving_condDistrib_ae {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {π : X → Y} (hπ : Measurable π)
    (hπinv : π ∘ T =ᵐ[μ] π) :
    ∀ᵐ ξ ∂(μ.map π), MeasurePreserving T (condDistrib id π μ ξ) (condDistrib id π μ ξ) := by
  have hmap : condDistrib id π (μ.map T) =ᵐ[μ.map (π ∘ T)] condDistrib T (π ∘ T) μ :=
    condDistrib_map (X := π) (Y := id) hπ.aemeasurable aemeasurable_id hT.measurable.aemeasurable
  rw [condDistrib_congr_measure hT.map_eq, Measure.map_congr hπinv,
    condDistrib_congr_right hπinv] at hmap
  have hcomp : condDistrib T π μ =ᵐ[μ.map π] (condDistrib id π μ).map T :=
    condDistrib_comp (X := π) (Y := id) hπ.aemeasurable aemeasurable_id hT.measurable
  filter_upwards [hmap, hcomp] with ξ hξ₁ hξ₂
  refine ⟨hT.measurable, ?_⟩
  have hξ : condDistrib id π μ ξ = (condDistrib id π μ).map T ξ := hξ₁.trans hξ₂
  rw [Kernel.map_apply _ hT.measurable] at hξ; exact hξ.symm

private lemma condDistrib_ae_eq_fiber {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsFiniteMeasure μ] {π : X → Y} (hπ : Measurable π) :
    ∀ᵐ ξ ∂(μ.map π), ∀ᵐ x ∂(condDistrib id π μ ξ), π x = ξ := by
  have h1 : condDistrib π π μ =ᵐ[μ.map π] (condDistrib id π μ).map π :=
    condDistrib_comp (X := π) (Y := id) hπ.aemeasurable aemeasurable_id hπ
  have h2 : condDistrib π π μ =ᵐ[μ.map π] Kernel.id := condDistrib_self hπ.aemeasurable
  filter_upwards [h1, h2] with ξ hξ₁ hξ₂
  have hmap : (condDistrib id π μ ξ).map π = Measure.dirac ξ := by
    rw [← Kernel.map_apply _ hπ, ← hξ₁, hξ₂, Kernel.id_apply]
  rw [ae_iff]; change (condDistrib id π μ ξ) (π ⁻¹' ({ξ}ᶜ : Set Y)) = 0
  rw [← Measure.map_apply hπ (measurableSet_singleton ξ).compl, hmap,
    Measure.dirac_apply' _ (measurableSet_singleton ξ).compl]; simp

private lemma exists_subseq_ae_condDistrib_tendsto_zero {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {π : X → Y} (hπ : Measurable π) {f : ℕ → X → ℝ} (hf : ∀ m, Integrable (f m) μ)
    (hf0 : ∀ m x, 0 ≤ f m x) (htend : Tendsto (fun m ↦ ∫ x, f m x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, ∀ᵐ ξ ∂(μ.map π),
      Tendsto (fun j ↦ ∫ x, f (ns j) x ∂(condDistrib id π μ ξ)) atTop (𝓝 0) := by
  let g : ℕ → Y → ℝ := fun m ξ ↦ ∫ x, f m x ∂(condDistrib id π μ ξ)
  have hgm (m : ℕ) : AEStronglyMeasurable (g m) (μ.map π) :=
    ((hf m).1.comp_snd_map_prodMk hπ.aemeasurable).integral_condDistrib_map
      hπ.aemeasurable aemeasurable_id
  have hgi (m : ℕ) : Integrable (g m) (μ.map π) :=
    (integrable_map_measure (hgm m) hπ.aemeasurable).mpr
      (integrable_condExp.congr (condExp_ae_eq_integral_condDistrib_id hπ (hf m)))
  have hintEq (m : ℕ) : ∫ ξ, g m ξ ∂(μ.map π) = ∫ x, f m x ∂μ := by
    rw [integral_map hπ.aemeasurable (hgm m)]
    exact (integral_congr_ae (condExp_ae_eq_integral_condDistrib_id hπ (hf m)).symm).trans
      (integral_condExp hπ.comap_le)
  have heLp (m : ℕ) : eLpNorm (g m - 0) 1 (μ.map π) = ENNReal.ofReal (∫ x, f m x ∂μ) := by
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hgm m),
      ← ofReal_integral_norm_eq_lintegral_eNorm (hgi m), ← hintEq m]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (integral_nonneg (hf0 m)))
  have ht0 : Tendsto (fun m ↦ eLpNorm (g m - 0) 1 (μ.map π)) atTop (𝓝 0) := by
    simp_rw [heLp]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht0).exists_seq_tendsto_ae
  exact ⟨ns, hns⟩

section PolishKernel

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction upperParabolicSubgroup X] [ContinuousSMul upperParabolicSubgroup X]

private lemma measurePreserving_upperParabolic_of_rat {ζ : Measure X} [IsProbabilityMeasure ζ]
    (hq : ∀ r : ℚ × ℚ,
      MeasurePreserving (fun x : X ↦ upperParabolicHomeomorph (r.1, r.2) • x) ζ ζ) :
    ∀ p : upperParabolicSubgroup, MeasurePreserving (fun x : X ↦ p • x) ζ ζ := by
  intro p; rw [← upperParabolicHomeomorph.apply_symm_apply p]
  have hm : Measurable (fun x : X ↦
      upperParabolicHomeomorph (upperParabolicHomeomorph.symm p) • x) :=
    (continuous_const.smul continuous_id).measurable
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  let Φ : ℝ × ℝ → ℝ := fun q ↦ ∫ x, f (upperParabolicHomeomorph q • x) ∂ζ
  have hcont : Continuous Φ := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Eventually.of_forall fun _ ↦
        (f.continuous.comp (continuous_const.smul continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (integrable_const ‖f‖) (Eventually.of_forall fun _ ↦
        (f.continuous.comp
          (upperParabolicHomeomorph.continuous.smul continuous_const)).continuousAt)
  have hrat : range (fun r : ℚ × ℚ ↦ ((r.1 : ℝ), (r.2 : ℝ))) ⊆
      {q : ℝ × ℝ | Φ q = ∫ x, f x ∂ζ} := by
    rintro _ ⟨r, rfl⟩; dsimp only [Φ]
    rw [mem_ofPred_eq, ← integral_map (hq r).measurable.aemeasurable
      f.continuous.aestronglyMeasurable, (hq r).map_eq]
  have hd : DenseRange (fun r : ℚ × ℚ ↦ ((r.1 : ℝ), (r.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have huniv : {q : ℝ × ℝ | Φ q = ∫ x, f x ∂ζ} = univ :=
    eq_univ_of_univ_subset
      (hd.closure_eq ▸ closure_minimal hrat (isClosed_eq hcont continuous_const))
  exact eq_univ_iff_forall.mp huniv (upperParabolicHomeomorph.symm p)

private noncomputable def parabolicErgodicFactor (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] (x : X) (k : ℕ) : ℝ :=
  (exists_parabolicInvariant_l2_projection (ν := ν) (measurableSet_countablePiSeq X k)).choose x

private lemma measurable_parabolicErgodicFactor (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] : Measurable (parabolicErgodicFactor ν) :=
  Measurable.of_eval fun k ↦
    (exists_parabolicInvariant_l2_projection (ν := ν)
      (measurableSet_countablePiSeq X k)).choose_spec.choose_spec.1

/-- Canonical Markov disintegration kernel `X → ProbabilityMeasure X` decomposing any
$P$-invariant Borel probability measure $\nu$ on a Polish Borel space into $P$-invariant,
$P$-ergodic fiber probability measures. -/
noncomputable def parabolicErgodicKernel (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] : ProbabilityTheory.Kernel X X :=
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  (condDistrib id (parabolicErgodicFactor ν) ν).comap
    (parabolicErgodicFactor ν) (measurable_parabolicErgodicFactor ν)

/-- `Dynamics.parabolicErgodicKernel ν` is a Markov kernel. -/
instance instIsMarkovKernelParabolicErgodicKernel (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] :
    IsMarkovKernel (parabolicErgodicKernel ν) := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  unfold parabolicErgodicKernel; infer_instance

/-- Direct-integral reconstruction `ν.bind (parabolicErgodicKernel ν) = ν`. -/
theorem bind_parabolicErgodicKernel_eq (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] :
    ν.bind (parabolicErgodicKernel ν) = ν := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let π := parabolicErgodicFactor ν
  have hπ : Measurable π := measurable_parabolicErgodicFactor ν
  ext s hs
  rw [Measure.bind_apply hs (parabolicErgodicKernel ν).aemeasurable]
  have heval : (fun x ↦ parabolicErgodicKernel ν x s) = fun x ↦ condDistrib id π ν (π x) s :=
    funext fun x ↦ by simp [parabolicErgodicKernel, π, Kernel.comap_apply]
  rw [heval, ← lintegral_map (Kernel.measurable_coe _ hs) hπ,
    ← Measure.bind_apply hs (condDistrib id π ν).aemeasurable]
  have hcomp := condDistrib_comp_map (X := π) (Y := id) (μ := ν) hπ.aemeasurable aemeasurable_id
  rw [Measure.map_id] at hcomp; exact congrArg (fun μ : Measure X ↦ μ s) hcomp

/-- Every (hence $\nu$-almost every) fiber of `Dynamics.parabolicErgodicKernel ν` is a probability
measure. -/
theorem ae_isProbabilityMeasure_parabolicErgodicKernel (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] :
    ∀ᵐ x ∂ν, IsProbabilityMeasure (parabolicErgodicKernel ν x) := ae_of_all ν fun _ ↦ inferInstance

/-- **Parabolic ergodic disintegration on Polish Borel spaces**: for $\nu$-almost every $x \in X$,
`Dynamics.parabolicErgodicKernel ν x` is $P$-invariant and $P$-ergodic. -/
theorem ae_ergodicSMul_parabolicErgodicKernel (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] :
    ∀ᵐ x ∂ν, ErgodicSMul upperParabolicSubgroup X (parabolicErgodicKernel ν x) := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let π := parabolicErgodicFactor ν
  have hπ : Measurable π := measurable_parabolicErgodicFactor ν
  have hπinv (p : upperParabolicSubgroup) : π ∘ (fun x : X ↦ p • x) =ᵐ[ν] π :=
    (ae_all_iff.mpr fun k ↦ (exists_parabolicInvariant_l2_projection (ν := ν)
      (measurableSet_countablePiSeq X k)).choose_spec.choose_spec.2.2.1 p).mono fun _ ↦ funext
  have hmp_ae : ∀ᵐ ξ ∂(ν.map π), ∀ p : upperParabolicSubgroup,
      MeasurePreserving (fun x : X ↦ p • x) (condDistrib id π ν ξ) (condDistrib id π ν ξ) :=
    (ae_all_iff.mpr fun _ : ℚ × ℚ ↦ measurePreserving_condDistrib_ae
      (measurePreserving_smul _ ν) hπ (hπinv _)).mono fun _ ↦
        measurePreserving_upperParabolic_of_rat
  have hfib_ae : ∀ᵐ ξ ∂(ν.map π), ∀ᵐ x ∂(condDistrib id π ν ξ), π x = ξ :=
    condDistrib_ae_eq_fiber hπ
  have hL1_ae : ∀ᵐ ξ ∂(ν.map π), ∀ k : ℕ, ∃ ψ : ℕ → X → ℝ,
      (∀ j, IsOrbitConvexComb upperParabolicSubgroup ((countablePiSeq X k).indicator 1) (ψ j)) ∧
      Tendsto (fun j ↦ ∫ x, |ψ j x - π x k| ∂(condDistrib id π ν ξ)) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro k
    let pr := exists_parabolicInvariant_l2_projection (ν := ν) (measurableSet_countablePiSeq X k)
    let v := pr.choose; let φ := pr.choose_spec.choose
    rcases pr.choose_spec.choose_spec with ⟨_, hvi, _, hφc, ht⟩
    have hfi (m : ℕ) : Integrable (fun x ↦ |φ m x - v x|) ν :=
      (((memLp_of_isOrbitConvexComb (fun p ↦ (measurePreserving_smul p ν).measurable)
        (measurableSet_countablePiSeq X k) (hφc m)).integrable one_le_two).sub hvi).abs
    obtain ⟨ns, hns⟩ := exists_subseq_ae_condDistrib_tendsto_zero hπ hfi (fun _ _ ↦ abs_nonneg _) ht
    exact hns.mono fun _ hξ ↦ ⟨fun j ↦ φ (ns j), fun j ↦ hφc (ns j), hξ⟩
  have herg_map : ∀ᵐ ξ ∂(ν.map π), ErgodicSMul upperParabolicSubgroup X (condDistrib id π ν ξ) := by
    filter_upwards [hmp_ae, hfib_ae, hL1_ae] with ξ hmp hfib hL1
    have _ : SMulInvariantMeasure upperParabolicSubgroup X (condDistrib id π ν ξ) :=
      ⟨fun p _ hs ↦ (hmp p).measure_preimage hs.nullMeasurableSet⟩
    refine ⟨fun {F} hF hFinv ↦ ?_⟩
    have h01 := measure_eq_zero_or_compl_of_countablePiSeq_inter hF fun k ↦ by
      obtain ⟨ψ, hψc, ht⟩ := hL1 k
      have ht' : Tendsto (fun j ↦ ∫ x, |ψ j x - ξ k| ∂(condDistrib id π ν ξ)) atTop (𝓝 0) :=
        ht.congr fun j ↦ integral_congr_ae (hfib.mono fun x hx ↦ by rw [hx])
      have hAF := setIntegral_eq_measure_mul_of_orbitConvexComb_tendsto hmp
        (measurableSet_countablePiSeq X k) hF hFinv hψc ht'
      have hAU := setIntegral_eq_measure_mul_of_orbitConvexComb_tendsto hmp
        (measurableSet_countablePiSeq X k) MeasurableSet.univ (fun _ ↦ by simp) hψc ht'
      simp only [inter_univ, measure_univ, ENNReal.toReal_one, one_mul] at hAU
      have htr : (condDistrib id π ν ξ (countablePiSeq X k ∩ F)).toReal =
          (condDistrib id π ν ξ (countablePiSeq X k) * condDistrib id π ν ξ F).toReal := by
        rw [hAF, ← hAU, mul_comm, ENNReal.toReal_mul]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp htr
    rw [eventuallyEmptyOrUniv_iff]
    rcases h01 with h0 | h1
    · exact Or.inr (ae_iff.mpr (by simpa using h0))
    · exact Or.inl (ae_iff.mpr h1)
  filter_upwards [ae_of_ae_map hπ.aemeasurable herg_map] with x hx
  simpa only [parabolicErgodicKernel, Kernel.comap_apply] using hx

/-- For $\nu$-almost every $x \in X$, `Dynamics.parabolicErgodicKernel ν x` is $P$-invariant. -/
theorem ae_smulInvariantMeasure_parabolicErgodicKernel (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup X ν] :
    ∀ᵐ x ∂ν, SMulInvariantMeasure upperParabolicSubgroup X (parabolicErgodicKernel ν x) :=
  (ae_ergodicSMul_parabolicErgodicKernel ν).mono fun _ h ↦ h.toSMulInvariantMeasure

end PolishKernel

/-- **Automatic $\mathrm{SL}_2(\mathbb{R})$-invariance upgrade under parabolic measure rigidity**:
if every $P$-ergodic Borel probability measure concentrated on a measurable set $X_1 \subseteq X$
is $\mathrm{SL}_2(\mathbb{R})$-invariant, then every $P$-invariant Borel probability measure
$\nu$ with $\nu(X_1^c) = 0$ is $\mathrm{SL}_2(\mathbb{R})$-invariant. -/
theorem smulInvariantMeasure_sl2_of_parabolic_ergodic_rigidity {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction SL(2, ℝ) X]
    [ContinuousSMul SL(2, ℝ) X] {X₁ : Set X} (hX₁ : MeasurableSet X₁)
    (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure upperParabolicSubgroup X ν]
    (hsupp : ν X₁ᶜ = 0)
    (hrigid : ∀ μ : Measure X, IsProbabilityMeasure μ → μ X₁ᶜ = 0 →
      ErgodicSMul upperParabolicSubgroup X μ → SMulInvariantMeasure SL(2, ℝ) X μ) :
    SMulInvariantMeasure SL(2, ℝ) X ν := by
  have hsupp_ae : ∀ᵐ x ∂ν, parabolicErgodicKernel ν x X₁ᶜ = 0 := by
    have hbind := congrArg (fun μ : Measure X ↦ μ X₁ᶜ) (bind_parabolicErgodicKernel_eq ν)
    rw [hsupp, Measure.bind_apply hX₁.compl (parabolicErgodicKernel ν).aemeasurable] at hbind
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hX₁.compl)).mp hbind
  have hsl2_ae : ∀ᵐ x ∂ν, SMulInvariantMeasure SL(2, ℝ) X (parabolicErgodicKernel ν x) := by
    filter_upwards [ae_isProbabilityMeasure_parabolicErgodicKernel ν, hsupp_ae,
      ae_ergodicSMul_parabolicErgodicKernel ν] with _ hprob hx₁ herg
    exact hrigid _ hprob hx₁ herg
  refine ⟨fun g s hs ↦ ?_⟩
  have hpre : MeasurableSet ((g • ·) ⁻¹' s) := (continuous_const.smul continuous_id).measurable hs
  rw [← bind_parabolicErgodicKernel_eq ν,
    Measure.bind_apply hpre (parabolicErgodicKernel ν).aemeasurable,
    Measure.bind_apply hs (parabolicErgodicKernel ν).aemeasurable]
  exact lintegral_congr_ae (hsl2_ae.mono fun _ hx ↦ hx.measure_preimage_smul g hs)

end ParabolicDisintegration

/-! ### 3. Strong mixing flows and Hodge–symplectic Oseledets splitting -/

section StrongMixingFlow

/-- **Strong mixing** of a real-time flow $\phi : \mathbb{R} \to X \to X$ for a measure $\mu$:
$\mu(\phi_t^{-1}(A) \cap B) \to \mu(A)\,\mu(B)$ in $\mathbb{R}_{\ge 0}^\infty$ as
$t \to +\infty$ for all measurable $A, B \subseteq X$. -/
def IsStrongMixingFlow {X : Type*} [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X) : Prop :=
  ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
    Tendsto (fun t : ℝ ↦ μ (φ t ⁻¹' A ∩ B)) atTop (𝓝 (μ A * μ B))

lemma isStrongMixingFlow_def {X : Type*} [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X) :
    IsStrongMixingFlow φ μ = ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun t : ℝ ↦ μ (φ t ⁻¹' A ∩ B)) atTop (𝓝 (μ A * μ B)) := by rw [IsStrongMixingFlow]

@[simp, grind =] lemma isStrongMixingFlow_iff {X : Type*} [MeasurableSpace X]
    {φ : ℝ → X → X} {μ : Measure X} :
    IsStrongMixingFlow φ μ ↔ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun t : ℝ ↦ μ (φ t ⁻¹' A ∩ B)) atTop (𝓝 (μ A * μ B)) := by
  rw [isStrongMixingFlow_def]

/-- Real-valued equivalence for `Dynamics.IsStrongMixingFlow` on finite measure spaces. -/
theorem isStrongMixingFlow_iff_toReal {X : Type*} [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} [IsFiniteMeasure μ] :
    IsStrongMixingFlow φ μ ↔
      ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
        Tendsto (fun t : ℝ ↦ (μ (φ t ⁻¹' A ∩ B)).toReal) atTop
          (𝓝 ((μ A).toReal * (μ B).toReal)) := by
  rw [isStrongMixingFlow_iff]
  refine ⟨fun h A B hA hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · have hmul_ne : μ A * μ B ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B)
    simpa only [Function.comp_def, ENNReal.toReal_mul] using
      (ENNReal.continuousAt_toReal hmul_ne).tendsto.comp (h hA hB)
  · have hlim := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h hA hB)).congr fun t ↦
      ENNReal.ofReal_toReal (measure_ne_top μ _)
    rwa [← ENNReal.toReal_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B))] at hlim

/-- Every strongly mixing flow on a probability space $(X, \mu)$ is ergodic
(`Dynamics.IsErgodicFlow`). -/
theorem isErgodicFlow_of_isStrongMixingFlow {X : Type*} [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hmix : IsStrongMixingFlow φ μ) :
    IsErgodicFlow φ μ := by
  intro A hA hinv
  have hAA := isStrongMixingFlow_iff.mp hmix hA hA
  have hconst : (fun t : ℝ ↦ μ (φ t ⁻¹' A ∩ A)) = fun _ ↦ μ A :=
    funext fun t ↦ by rw [hinv t, inter_self]
  rw [hconst] at hAA
  have hidem : μ A = μ A * μ A := tendsto_nhds_unique tendsto_const_nhds hAA
  have htr : (μ A).toReal = (μ A).toReal * (μ A).toReal := by rw [← ENNReal.toReal_mul, ← hidem]
  rcases (mul_eq_zero.mp (show (μ A).toReal * ((μ A).toReal - 1) = 0 by linarith)) with h0 | h1
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff (μ A)).mp h0 |>.resolve_right (measure_ne_top μ A))
  · right
    have hA1 : μ A = 1 := (ENNReal.toReal_eq_one_iff (μ A)).mp (by linarith)
    rw [measure_compl hA (measure_ne_top μ A), measure_univ, hA1, tsub_self]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsStrongMixingFlow` on `Fin 2`. -/
theorem isStrongMixingFlow_dirac_fin2 :
    IsStrongMixingFlow (fun (_ : ℝ) (x : Fin 2) ↦ x) (Measure.dirac (0 : Fin 2)) := by
  rw [isStrongMixingFlow_iff]; intro A B _ _
  by_cases hA : (0 : Fin 2) ∈ A <;> by_cases hB : (0 : Fin 2) ∈ B <;>
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hA, hB]

/-- Negative `[Nontrivial]` witness for `Dynamics.IsStrongMixingFlow` on `Fin 2`. -/
theorem not_isStrongMixingFlow_uniform_fin2 :
    ¬ IsStrongMixingFlow (fun (_ : ℝ) (x : Fin 2) ↦ x)
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2))) := by
  intro hmix
  have h00 := isStrongMixingFlow_iff.mp hmix (A := ({0} : Set (Fin 2))) (B := ({0} : Set (Fin 2)))
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hconst : (fun _ : ℝ ↦
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2)))
        ((fun x : Fin 2 ↦ x) ⁻¹' {0} ∩ {0})) = fun _ ↦ (2⁻¹ : ℝ≥0∞) := by
    ext _; simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hrhs : ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2))) {0} =
      (2⁻¹ : ℝ≥0∞) := by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [hconst, hrhs] at h00
  have htr := congrArg ENNReal.toReal (tendsto_nhds_unique tendsto_const_nhds h00)
  norm_num [ENNReal.toReal_mul] at htr

end StrongMixingFlow

section SymplecticHodge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Symplectic orthogonality $\Omega(U, W) = \{0\}$ between subspaces $U, W \le V$. -/
def IsSymplecticOrthogonal (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) : Prop :=
  ∀ u ∈ U, ∀ w ∈ W, Ω u w = 0

lemma isSymplecticOrthogonal_def (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) :
    IsSymplecticOrthogonal Ω U W = ∀ u ∈ U, ∀ w ∈ W, Ω u w = 0 := by rw [IsSymplecticOrthogonal]

@[simp, grind =] lemma isSymplecticOrthogonal_iff {Ω : LinearMap.BilinForm ℝ V}
    {U W : Submodule ℝ V} : IsSymplecticOrthogonal Ω U W ↔ ∀ u ∈ U, ∀ w ∈ W, Ω u w = 0 := by
  rw [isSymplecticOrthogonal_def]

/-- Symplectic non-degeneracy of a subspace $U \le V$: no nonzero vector in $U$ is
$\Omega$-orthogonal to all of $U$. -/
def IsSymplecticNonDegenerateSubspace (Ω : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) : Prop :=
  ∀ u ∈ U, (∀ w ∈ U, Ω u w = 0) → u = 0

lemma isSymplecticNonDegenerateSubspace_def (Ω : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    IsSymplecticNonDegenerateSubspace Ω U = ∀ u ∈ U, (∀ w ∈ U, Ω u w = 0) → u = 0 := by
  rw [IsSymplecticNonDegenerateSubspace]

@[simp, grind =] lemma isSymplecticNonDegenerateSubspace_iff {Ω : LinearMap.BilinForm ℝ V}
    {U : Submodule ℝ V} :
    IsSymplecticNonDegenerateSubspace Ω U ↔ ∀ u ∈ U, (∀ w ∈ U, Ω u w = 0) → u = 0 := by
  rw [isSymplecticNonDegenerateSubspace_def]

/-- Self-symplectic orthogonality agrees with canonical `LinearMap.BilinForm.IsIsotropic`. -/
theorem isSymplecticOrthogonal_self_iff_isIsotropic {Ω : LinearMap.BilinForm ℝ V}
    {L : Submodule ℝ V} :
    IsSymplecticOrthogonal Ω L L ↔ PaperLib.LinearMap.BilinForm.IsIsotropic Ω L := by
  rw [isSymplecticOrthogonal_iff, PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall]

/-- On a finite-dimensional nondegenerate bilinear space, `LinearMap.BilinForm.IsLagrangian` holds
iff $L$ is self-$\Omega$-orthogonal and half-dimensional. -/
theorem isLagrangian_iff_isSymplecticOrthogonal_and_two_mul_finrank [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hnd : Ω.Nondegenerate) {L : Submodule ℝ V} :
    PaperLib.LinearMap.BilinForm.IsLagrangian Ω L ↔
      IsSymplecticOrthogonal Ω L L ∧ 2 * Module.finrank ℝ L = Module.finrank ℝ V :=
  ⟨fun h ↦ ⟨isSymplecticOrthogonal_self_iff_isIsotropic.mpr h.isIsotropic, h.two_mul_finrank hnd⟩,
    fun ⟨hiso, hdim⟩ ↦
      (isSymplecticOrthogonal_self_iff_isIsotropic.mp hiso).isLagrangian_of_two_mul_finrank_eq
        hnd hdim⟩

/-- Symplectic orthogonality with a supremum of subspaces on the right follows componentwise. -/
theorem isSymplecticOrthogonal_iSup_right {ι : Type*} {Ω : LinearMap.BilinForm ℝ V}
    {U : Submodule ℝ V} {F : ι → Submodule ℝ V}
    (h : ∀ i : ι, IsSymplecticOrthogonal Ω U (F i)) :
    IsSymplecticOrthogonal Ω U (⨆ i : ι, F i) :=
  isSymplecticOrthogonal_iff.mpr fun u hu _ hw ↦
    (iSup_le (fun i w hw' ↦ isSymplecticOrthogonal_iff.mp (h i) u hu w hw') :
      _ ≤ LinearMap.ker (Ω u)) hw

/-- Symplectic orthogonality between two suprema of subspaces follows componentwise. -/
theorem isSymplecticOrthogonal_iSup {ι κ : Type*} {Ω : LinearMap.BilinForm ℝ V}
    {E : ι → Submodule ℝ V} {F : κ → Submodule ℝ V}
    (h : ∀ (i : ι) (j : κ), IsSymplecticOrthogonal Ω (E i) (F j)) :
    IsSymplecticOrthogonal Ω (⨆ i : ι, E i) (⨆ j : κ, F j) :=
  isSymplecticOrthogonal_iff.mpr fun _ hu w hw ↦
    (iSup_le (fun i v hv ↦ isSymplecticOrthogonal_iff.mp
      (isSymplecticOrthogonal_iSup_right (h i)) v hv w hw) : _ ≤ LinearMap.ker (Ω.flip w)) hu

/-- Every bilinear form admitting a compatible Hodge operator is nondegenerate. -/
theorem IsCompatibleHodge.nondegenerate {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (h : IsCompatibleHodge Ω J) : Ω.Nondegenerate := by
  rcases isCompatibleHodge_iff.mp h with ⟨hskew, _, _, hpos⟩
  refine ⟨fun u hu ↦ by by_contra hu0; exact (hpos u hu0).ne' (hu (J u)), fun v hv ↦ ?_⟩
  by_contra hv0; have h0 := hv (J v); rw [hskew (J v) v, neg_eq_zero] at h0
  exact (hpos v hv0).ne' h0

/-- A compatible Hodge operator $J$ preserves the induced Hodge norm: $\|J v\|_J = \|v\|_J$. -/
theorem IsCompatibleHodge.hodgeNorm_map_hodge {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (h : IsCompatibleHodge Ω J) (v : V) : hodgeNorm Ω J (J v) = hodgeNorm Ω J v := by
  rcases isCompatibleHodge_iff.mp h with ⟨_, _, hJinv, _⟩
  rw [hodgeNorm_def, hodgeNorm_def, hodgeInner_def, hodgeInner_def, hJinv v (J v)]

/-- Cauchy–Schwarz inequality $|\langle u, v \rangle_J| \le \|u\|_J \|v\|_J$ for
`Dynamics.hodgeInner`. -/
theorem abs_hodgeInner_le_hodgeNorm_mul {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (h : IsCompatibleHodge Ω J) (u v : V) :
    |hodgeInner Ω J u v| ≤ hodgeNorm Ω J u * hodgeNorm Ω J v := by
  rcases isCompatibleHodge_iff.mp h with ⟨_, _, _, hpos⟩
  have hnn (w : V) : 0 ≤ hodgeInner Ω J w w := by
    rw [hodgeInner_def]
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos w hw).le
  rw [hodgeNorm_def, hodgeNorm_def, ← Real.sqrt_mul (hnn u), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  by_cases hvv : hodgeInner Ω J v v = 0
  · have hv0 : v = 0 := by by_contra hv; exact (hpos v hv).ne' (hodgeInner_def Ω J v v ▸ hvv)
    simp [hv0, hodgeInner_def]
  · have hvp : 0 < hodgeInner Ω J v v := lt_of_le_of_ne (hnn v) (Ne.symm hvv)
    let c : ℝ := -hodgeInner Ω J u v / hodgeInner Ω J v v
    have hq := hnn (u + c • v)
    simp only [hodgeInner_add_left, hodgeInner_add_right, hodgeInner_smul_left,
      hodgeInner_smul_right, h.hodgeInner_symm v u] at hq
    have hcalc : hodgeInner Ω J v v *
        (hodgeInner Ω J u u + c * hodgeInner Ω J u v +
          (c * hodgeInner Ω J u v + c * (c * hodgeInner Ω J v v))) =
        hodgeInner Ω J u u * hodgeInner Ω J v v - hodgeInner Ω J u v ^ 2 := by
      dsimp only [c]; field_simp [hvv]; ring
    nlinarith [mul_nonneg hvp.le hq]

/-- **Hodge–symplectic norm bound** $|\Omega(u, v)| \le \|u\|_J \|v\|_J$ for any compatible Hodge
structure `(Ω, J)`. -/
theorem abs_symplecticForm_le_hodgeNorm_mul {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (h : IsCompatibleHodge Ω J) (u v : V) :
    |Ω u v| ≤ hodgeNorm Ω J u * hodgeNorm Ω J v := by
  rcases isCompatibleHodge_iff.mp h with ⟨_, hJsq, _, _⟩
  have hrew : Ω u v = -hodgeInner Ω J u (J v) := by rw [hodgeInner_def, hJsq v, map_neg, neg_neg]
  rw [hrew, abs_neg, ← h.hodgeNorm_map_hodge v]
  exact abs_hodgeInner_le_hodgeNorm_mul h u (J v)

/-- **Lyapunov-sum symplectic vanishing**: if a symplectic linear cocycle $G^t(x)$ over $\phi$
preserves $\Omega$ and $u, v \in V$ have forward and backward log-Hodge-norm growth rates $a, b$
with $a + b \ne 0$, then $\Omega_x(u, v) = 0$. -/
theorem symplecticForm_eq_zero_of_lyapunov_sum_ne_zero {X : Type*} {φ : ℝ → X → X}
    {Ω : X → LinearMap.BilinForm ℝ V} {J : X → Module.End ℝ V}
    (hJ : ∀ y, IsCompatibleHodge (Ω y) (J y)) {G : ℝ → X → Module.End ℝ V} {x : X}
    (hG : ∀ (t : ℝ) (u v : V), Ω (φ t x) (G t x u) (G t x v) = Ω x u v)
    {u v : V} {a b : ℝ} (hab : a + b ≠ 0)
    (hu_top : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x u)))
      atTop (𝓝 a))
    (hu_bot : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x u)))
      atBot (𝓝 a))
    (hv_top : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)))
      atTop (𝓝 b))
    (hv_bot : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)))
      atBot (𝓝 b)) : Ω x u v = 0 := by
  let N (t : ℝ) : ℝ :=
    hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x u) * hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)
  have hle (t : ℝ) : |Ω x u v| ≤ N t := by
    rw [← hG t u v]; exact abs_symplecticForm_le_hodgeNorm_mul (hJ (φ t x)) (G t x u) (G t x v)
  have hN_nn (t : ℝ) : 0 ≤ N t := by
    dsimp only [N]; rw [hodgeNorm_def, hodgeNorm_def]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hzero : ∃ t : ℝ, N t = 0
  · rcases hzero with ⟨t, ht⟩; exact abs_nonpos_iff.mp ((hle t).trans_eq ht)
  · push Not at hzero
    have hlog (t : ℝ) : t⁻¹ * Real.log (N t) =
        t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x u)) +
        t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)) := by
      rcases mul_ne_zero_iff.mp (hzero t) with ⟨hu0, hv0⟩; rw [Real.log_mul hu0 hv0, mul_add]
    rcases lt_or_gt_of_ne hab with hneg | hpos
    · have hsum := (hu_top.add hv_top).congr fun t ↦ (hlog t).symm
      have hlog_bot : Tendsto (fun t : ℝ ↦ Real.log (N t)) atTop atBot := by
        refine tendsto_atBot_mono' atTop ?_
          (tendsto_id.const_mul_atTop_of_neg (by linarith : (a + b) / 2 < 0))
        filter_upwards [(tendsto_order.mp hsum).2 ((a + b) / 2) (by linarith),
          eventually_gt_atTop (0 : ℝ)] with t ht ht0
        have hmul := mul_lt_mul_of_pos_left ht ht0
        rw [mul_inv_cancel_left₀ ht0.ne', mul_comm] at hmul; exact hmul.le
      have hN0 : Tendsto N atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp hlog_bot).congr fun t ↦
          Real.exp_log (lt_of_le_of_ne (hN_nn t) (hzero t).symm)
      exact abs_nonpos_iff.mp (ge_of_tendsto' hN0 hle)
    · have hsum := ((hu_bot.add hv_bot).congr fun t ↦ (hlog t).symm).comp tendsto_neg_atTop_atBot
      have hlog_bot : Tendsto (fun s : ℝ ↦ Real.log (N (-s))) atTop atBot := by
        refine tendsto_atBot_mono' atTop ?_
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -(a + b) / 2 < 0))
        filter_upwards [(tendsto_order.mp hsum).1 ((a + b) / 2) (by linarith),
          eventually_gt_atTop (0 : ℝ)] with s hs hs0
        dsimp only [Function.comp_apply, id] at hs ⊢
        have hmul := mul_lt_mul_of_neg_left hs (neg_lt_zero.mpr hs0)
        rw [mul_inv_cancel_left₀ (neg_lt_zero.mpr hs0).ne] at hmul; linarith
      have hN0 : Tendsto (fun s : ℝ ↦ N (-s)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp hlog_bot).congr fun s ↦
          Real.exp_log (lt_of_le_of_ne (hN_nn (-s)) (hzero (-s)).symm)
      exact abs_nonpos_iff.mp (ge_of_tendsto' hN0 fun s ↦ hle (-s))

end SymplecticHodge

section OseledetsSplitting

variable {X V : Type*} [AddCommGroup V] [Module ℝ V] {g : ℕ}

/-- Paired Oseledets symplectic $2$-plane $P_i(x) = L_i(x) \oplus L_{\mathrm{rev}(i)}(x)$. -/
noncomputable def kzSymplecticPlane (L : Fin (2 * g) → X → Submodule ℝ V) (i : Fin g) (x : X) :
    Submodule ℝ V := L (Fin.castLE (by omega) i) x ⊔ L (Fin.castLE (by omega) i).rev x

lemma kzSymplecticPlane_def (L : Fin (2 * g) → X → Submodule ℝ V) (i : Fin g) (x : X) :
    kzSymplecticPlane L i x =
      L (Fin.castLE (by omega) i) x ⊔ L (Fin.castLE (by omega) i).rev x := by rw [kzSymplecticPlane]

@[simp] lemma kzSymplecticPlane_bot (i : Fin g) (x : X) :
    kzSymplecticPlane (⊥ : Fin (2 * g) → X → Submodule ℝ V) i x = ⊥ := by
  simp [kzSymplecticPlane_def]

/-- Unstable Oseledets subspace $E^u(x) = \bigoplus_{i=0}^{g-1} L_i(x) \le V$. -/
noncomputable def kzUnstableSubspace (L : Fin (2 * g) → X → Submodule ℝ V) (x : X) :
    Submodule ℝ V := ⨆ i : Fin g, L (Fin.castLE (by omega) i) x

lemma kzUnstableSubspace_def (L : Fin (2 * g) → X → Submodule ℝ V) (x : X) :
    kzUnstableSubspace L x = ⨆ i : Fin g, L (Fin.castLE (by omega) i) x := by
  rw [kzUnstableSubspace]

@[simp] lemma kzUnstableSubspace_bot (x : X) :
    kzUnstableSubspace (⊥ : Fin (2 * g) → X → Submodule ℝ V) x = ⊥ := by
  simp [kzUnstableSubspace_def]

/-- Stable Oseledets subspace $E^s(x) = \bigoplus_{i=0}^{g-1} L_{\mathrm{rev}(i)}(x) \le V$. -/
noncomputable def kzStableSubspace (L : Fin (2 * g) → X → Submodule ℝ V) (x : X) : Submodule ℝ V :=
  ⨆ i : Fin g, L (Fin.castLE (by omega) i).rev x

lemma kzStableSubspace_def (L : Fin (2 * g) → X → Submodule ℝ V) (x : X) :
    kzStableSubspace L x = ⨆ i : Fin g, L (Fin.castLE (by omega) i).rev x := by
  rw [kzStableSubspace]

@[simp] lemma kzStableSubspace_bot (x : X) :
    kzStableSubspace (⊥ : Fin (2 * g) → X → Submodule ℝ V) x = ⊥ := by simp [kzStableSubspace_def]

/-- Simple symmetric Oseledets splitting at $x \in X$ for a cocycle $G^t$ over $\phi$ with
Hodge–symplectic family $(\Omega, J)$. -/
def HasSimpleSymplecticOseledetsAt (φ : ℝ → X → X) (Ω : X → LinearMap.BilinForm ℝ V)
    (J : X → Module.End ℝ V) (G : ℝ → X → Module.End ℝ V) (x : X)
    (lyap : Fin (2 * g) → ℝ) (L : Fin (2 * g) → X → Submodule ℝ V) : Prop :=
  StrictAnti lyap ∧ (∀ i : Fin (2 * g), lyap i.rev = -lyap i) ∧
  iSupIndep (fun i : Fin (2 * g) ↦ L i x) ∧ (⨆ i : Fin (2 * g), L i x) = ⊤ ∧
  (∀ i : Fin (2 * g), Module.finrank ℝ (L i x) = 1) ∧
  (∀ (t : ℝ) (i : Fin (2 * g)), (L i x).map (G t x) = L i (φ t x)) ∧
  (∀ (i : Fin (2 * g)) (v : V), v ∈ L i x → v ≠ 0 →
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)))
      atTop (𝓝 (lyap i)) ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)))
      atBot (𝓝 (lyap i)))

@[simp, grind =] lemma hasSimpleSymplecticOseledetsAt_iff {φ : ℝ → X → X}
    {Ω : X → LinearMap.BilinForm ℝ V} {J : X → Module.End ℝ V} {G : ℝ → X → Module.End ℝ V}
    {x : X} {lyap : Fin (2 * g) → ℝ} {L : Fin (2 * g) → X → Submodule ℝ V} :
    HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L ↔
      StrictAnti lyap ∧ (∀ i : Fin (2 * g), lyap i.rev = -lyap i) ∧
      iSupIndep (fun i : Fin (2 * g) ↦ L i x) ∧ (⨆ i : Fin (2 * g), L i x) = ⊤ ∧
      (∀ i : Fin (2 * g), Module.finrank ℝ (L i x) = 1) ∧
      (∀ (t : ℝ) (i : Fin (2 * g)), (L i x).map (G t x) = L i (φ t x)) ∧
      (∀ (i : Fin (2 * g)) (v : V), v ∈ L i x → v ≠ 0 →
        Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)))
          atTop (𝓝 (lyap i)) ∧
        Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm (Ω (φ t x)) (J (φ t x)) (G t x v)))
          atBot (𝓝 (lyap i))) := by rw [HasSimpleSymplecticOseledetsAt]

private lemma finrank_iSup_eq_sum_of_iSupIndep {ι : Type*} [Fintype ι] [FiniteDimensional ℝ V]
    {F : ι → Submodule ℝ V} (hF : iSupIndep F) :
    Module.finrank ℝ (⨆ i : ι, F i : Submodule ℝ V) = ∑ i : ι, Module.finrank ℝ (F i) := by
  classical
  have hfin (s : Finset ι) :
      Module.finrank ℝ (⨆ i ∈ s, F i : Submodule ℝ V) = ∑ i ∈ s, Module.finrank ℝ (F i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (F a) (⨆ i ∈ s, F i) :=
        (iSupIndep_def.mp hF a).mono_right (iSup₂_le fun i hi ↦
          le_iSup₂ (f := fun j (_ : j ≠ a) ↦ F j) i (fun hja ↦ ha (hja ▸ hi)))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ s, F i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd; rw [hadd, ih]
  have huniv : (⨆ i ∈ Finset.univ, F i) = ⨆ i : ι, F i := by simp
  rw [← huniv]; exact hfin Finset.univ

private lemma castLE_ne_rev_castLE (i j : Fin g) :
    (Fin.castLE (by omega) i : Fin (2 * g)) ≠ (Fin.castLE (by omega) j : Fin (2 * g)).rev := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castLE, Fin.val_rev] at hv; omega

private lemma rev_castLE_injective :
    Function.Injective (fun i : Fin g ↦ (Fin.castLE (by omega) i : Fin (2 * g)).rev) :=
  fun _ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; simp only [Fin.val_rev, Fin.val_castLE] at hv; omega)

private lemma castLE_injective :
    Function.Injective (fun i : Fin g ↦ (Fin.castLE (by omega) i : Fin (2 * g))) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

variable {φ : ℝ → X → X} {Ω : X → LinearMap.BilinForm ℝ V} {J : X → Module.End ℝ V}
  {G : ℝ → X → Module.End ℝ V} {x : X} {lyap : Fin (2 * g) → ℝ}
  {L : Fin (2 * g) → X → Submodule ℝ V}

/-- Distinct non-complementary Oseledets lines $L_i(x)$ and $L_j(x)$ ($j \ne \mathrm{rev}(i)$) are
$\Omega_x$-orthogonal. -/
theorem isSymplecticOrthogonal_oseledetsLine (hJ : ∀ y, IsCompatibleHodge (Ω y) (J y))
    (hG : ∀ (t : ℝ) (u v : V), Ω (φ t x) (G t x u) (G t x v) = Ω x u v)
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) {i j : Fin (2 * g)}
    (hij : j ≠ i.rev) : IsSymplecticOrthogonal (Ω x) (L i x) (L j x) := by
  rcases hasSimpleSymplecticOseledetsAt_iff.mp hOs with ⟨hanti, hrev, _, _, _, _, hlim⟩
  rw [isSymplecticOrthogonal_iff]; intro u hu v hv
  by_cases hu0 : u = 0; · simp [hu0]
  by_cases hv0 : v = 0; · simp [hv0]
  have hsum : lyap i + lyap j ≠ 0 := fun h0 ↦
    hij (hanti.injective (show lyap j = lyap i.rev by rw [hrev i]; linarith))
  exact symplecticForm_eq_zero_of_lyapunov_sum_ne_zero hJ hG hsum
    (hlim i u hu hu0).1 (hlim i u hu hu0).2 (hlim j v hv hv0).1 (hlim j v hv hv0).2

/-- Real dimension $\dim_{\mathbb{R}} P_i(x) = 2$ of each paired Oseledets symplectic plane. -/
theorem finrank_kzSymplecticPlane [FiniteDimensional ℝ V]
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) (i : Fin g) :
    Module.finrank ℝ (kzSymplecticPlane L i x) = 2 := by
  rcases hasSimpleSymplecticOseledetsAt_iff.mp hOs with ⟨_, _, hind, _, hdim, _, _⟩
  let a : Fin (2 * g) := Fin.castLE (by omega) i
  have hdisj : Disjoint (L a x) (L a.rev x) :=
    (hind.disjoint_biSup (by simp [a, castLE_ne_rev_castLE i i] : a ∉ ({a.rev} : Set _))).mono_right
      (le_iSup₂ (f := fun k (_ : k ∈ ({a.rev} : Set (Fin (2 * g)))) ↦ L k x) a.rev rfl)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (L a x) (L a.rev x)
  rw [hdisj.eq_bot, finrank_bot, add_zero, hdim a, hdim a.rev] at hadd; exact hadd

/-- Full fiber span $\bigoplus_{i=0}^{g-1} P_i(x) = V$ of the paired Oseledets $2$-planes. -/
theorem iSup_kzSymplecticPlane_eq_top (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    (⨆ i : Fin g, kzSymplecticPlane L i x) = ⊤ := by
  rcases hasSimpleSymplecticOseledetsAt_iff.mp hOs with ⟨_, _, _, htop, _, _, _⟩
  refine eq_top_iff.mpr (htop ▸ iSup_le fun k ↦ ?_)
  by_cases hk : k.1 < g
  · let i : Fin g := ⟨k.1, hk⟩
    have hi : Fin.castLE (by omega) i = k := Fin.ext rfl
    exact hi ▸ le_sup_left.trans (le_iSup (fun j : Fin g ↦ kzSymplecticPlane L j x) i)
  · let i : Fin g := ⟨2 * g - 1 - k.1, by omega⟩
    have hi : (Fin.castLE (by omega) i : Fin (2 * g)).rev = k :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE, i]; omega)
    exact hi ▸ le_sup_right.trans (le_iSup (fun j : Fin g ↦ kzSymplecticPlane L j x) i)

/-- Direct-sum independence of the paired Oseledets $2$-planes $P_0(x), \dots, P_{g-1}(x)$. -/
theorem iSupIndep_kzSymplecticPlane
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    iSupIndep (fun i : Fin g ↦ kzSymplecticPlane L i x) := by
  have hind := (hasSimpleSymplecticOseledetsAt_iff.mp hOs).2.2.1
  rw [iSupIndep_def]; intro i
  let a : Fin (2 * g) := Fin.castLE (by omega) i
  have hS : (⨆ j ≠ i, kzSymplecticPlane L j x) ≤
      ⨆ k ∈ ({a, a.rev}ᶜ : Set (Fin (2 * g))), L k x := by
    refine iSup₂_le fun j hji ↦ sup_le ?_ ?_
    · refine le_iSup₂ (f := fun k (_ : k ∈ ({a, a.rev}ᶜ : Set (Fin (2 * g)))) ↦ L k x)
        (Fin.castLE (by omega) j) ?_
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hji (castLE_injective h), castLE_ne_rev_castLE j i⟩
    · refine le_iSup₂ (f := fun k (_ : k ∈ ({a, a.rev}ᶜ : Set (Fin (2 * g)))) ↦ L k x)
        (Fin.castLE (by omega) j).rev ?_
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨(castLE_ne_rev_castLE i j).symm, fun h ↦ hji (rev_castLE_injective h)⟩
  have hP : kzSymplecticPlane L i x = ⨆ k ∈ ({a, a.rev} : Set (Fin (2 * g))), L k x :=
    le_antisymm (sup_le (le_iSup₂ (f := fun k (_ : k ∈ ({a, a.rev} : Set _)) ↦ L k x) a (by simp))
        (le_iSup₂ (f := fun k (_ : k ∈ ({a, a.rev} : Set _)) ↦ L k x) a.rev (by simp)))
      (iSup₂_le fun k hk ↦ by rcases hk with rfl | rfl; exacts [le_sup_left, le_sup_right])
  rw [hP]
  exact (hind.disjoint_biSup_biSup (s := ({a, a.rev} : Set (Fin (2 * g))))
    (t := ({a, a.rev}ᶜ : Set (Fin (2 * g)))) disjoint_compl_right).mono_right hS

/-- Cocycle equivariance $G^t(x)(P_i(x)) = P_i(\phi_t(x))$ of each paired Oseledets $2$-plane. -/
theorem map_kzSymplecticPlane (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) (t : ℝ)
    (i : Fin g) : (kzSymplecticPlane L i x).map (G t x) = kzSymplecticPlane L i (φ t x) := by
  have hmap := (hasSimpleSymplecticOseledetsAt_iff.mp hOs).2.2.2.2.2.1
  rw [kzSymplecticPlane_def, kzSymplecticPlane_def, Submodule.map_sup, hmap, hmap]

/-- Pairwise $\Omega_x$-orthogonality of distinct paired Oseledets $2$-planes. -/
theorem pairwise_isSymplecticOrthogonal_kzSymplecticPlane
    (hJ : ∀ y, IsCompatibleHodge (Ω y) (J y))
    (hG : ∀ (t : ℝ) (u v : V), Ω (φ t x) (G t x u) (G t x v) = Ω x u v)
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    Pairwise fun i j : Fin g ↦
      IsSymplecticOrthogonal (Ω x) (kzSymplecticPlane L i x) (kzSymplecticPlane L j x) := by
  intro i j hij
  let ai : Fin (2 * g) := Fin.castLE (by omega) i; let aj : Fin (2 * g) := Fin.castLE (by omega) j
  have h1 : aj ≠ ai.rev := castLE_ne_rev_castLE j i
  have h2 : aj.rev ≠ ai.rev := fun h ↦ hij (rev_castLE_injective h).symm
  have h3 : aj ≠ ai.rev.rev := by rw [Fin.rev_rev]; exact fun h ↦ hij (castLE_injective h).symm
  have h4 : aj.rev ≠ ai.rev.rev := by rw [Fin.rev_rev]; exact (castLE_ne_rev_castLE i j).symm
  have ho {p q : Fin (2 * g)} (hpq : q ≠ p.rev) :=
    isSymplecticOrthogonal_iff.mp (isSymplecticOrthogonal_oseledetsLine hJ hG hOs hpq)
  rw [isSymplecticOrthogonal_iff]; intro u hu v hv
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  simp only [map_add, LinearMap.add_apply, ho h1 u₁ hu₁ v₁ hv₁, ho h2 u₁ hu₁ v₂ hv₂,
    ho h3 u₂ hu₂ v₁ hv₁, ho h4 u₂ hu₂ v₂ hv₂, add_zero]

/-- Symplectic non-degeneracy of each paired Oseledets $2$-plane $P_i(x)$. -/
theorem isSymplecticNonDegenerateSubspace_kzSymplecticPlane
    (hJ : ∀ y, IsCompatibleHodge (Ω y) (J y))
    (hG : ∀ (t : ℝ) (u v : V), Ω (φ t x) (G t x u) (G t x v) = Ω x u v)
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) (i : Fin g) :
    IsSymplecticNonDegenerateSubspace (Ω x) (kzSymplecticPlane L i x) := by
  rw [isSymplecticNonDegenerateSubspace_iff]; intro u hu horth
  refine (hJ x).nondegenerate.1 u fun w ↦ ?_
  have hw : w ∈ ⨆ j : Fin g, kzSymplecticPlane L j x :=
    (iSup_kzSymplecticPlane_eq_top hOs).symm ▸ Submodule.mem_top
  refine (iSup_le fun j v hv ↦ ?_ : _ ≤ LinearMap.ker (Ω x u)) hw
  by_cases hji : j = i
  · exact horth v (hji ▸ hv)
  · exact isSymplecticOrthogonal_iff.mp
      (pairwise_isSymplecticOrthogonal_kzSymplecticPlane hJ hG hOs (Ne.symm hji)) u hu v hv

/-- Ambient dimension identity `Module.finrank ℝ V = 2 * g` forced by a simple symmetric Oseledets
splitting of genus $g$. -/
theorem finrank_eq_two_mul_of_hasSimpleSymplecticOseledetsAt [FiniteDimensional ℝ V]
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) : Module.finrank ℝ V = 2 * g := by
  rcases hasSimpleSymplecticOseledetsAt_iff.mp hOs with ⟨_, _, hind, htop, hdim, _, _⟩
  calc Module.finrank ℝ V = Module.finrank ℝ (⊤ : Submodule ℝ V) := (finrank_top ℝ V).symm
    _ = Module.finrank ℝ (⨆ i : Fin (2 * g), L i x : Submodule ℝ V) := by rw [htop]
    _ = ∑ i : Fin (2 * g), Module.finrank ℝ (L i x) := finrank_iSup_eq_sum_of_iSupIndep hind
    _ = 2 * g := by simp [hdim]

/-- Half-dimensional rank $\dim_{\mathbb{R}} E^u(x) = g$ of the unstable Oseledets subspace. -/
theorem finrank_kzUnstableSubspace [FiniteDimensional ℝ V]
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    Module.finrank ℝ (kzUnstableSubspace L x) = g := by
  have hind : iSupIndep (fun i : Fin g ↦ L (Fin.castLE (by omega) i) x) :=
    (hasSimpleSymplecticOseledetsAt_iff.mp hOs).2.2.1.comp castLE_injective
  rw [kzUnstableSubspace_def, finrank_iSup_eq_sum_of_iSupIndep hind]
  simp [(hasSimpleSymplecticOseledetsAt_iff.mp hOs).2.2.2.2.1]

/-- The unstable Oseledets subspace $E^u(x)$ is Lagrangian (`LinearMap.BilinForm.IsLagrangian`). -/
theorem isLagrangian_kzUnstableSubspace [FiniteDimensional ℝ V]
    (hJ : ∀ y, IsCompatibleHodge (Ω y) (J y))
    (hG : ∀ (t : ℝ) (u v : V), Ω (φ t x) (G t x u) (G t x v) = Ω x u v)
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (Ω x) (kzUnstableSubspace L x) := by
  rw [isLagrangian_iff_isSymplecticOrthogonal_and_two_mul_finrank (hJ x).nondegenerate]
  refine ⟨isSymplecticOrthogonal_iSup fun i j ↦
    isSymplecticOrthogonal_oseledetsLine hJ hG hOs (castLE_ne_rev_castLE j i), ?_⟩
  rw [finrank_kzUnstableSubspace hOs, finrank_eq_two_mul_of_hasSimpleSymplecticOseledetsAt hOs]

/-- Half-dimensional rank $\dim_{\mathbb{R}} E^s(x) = g$ of the stable Oseledets subspace. -/
theorem finrank_kzStableSubspace [FiniteDimensional ℝ V]
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    Module.finrank ℝ (kzStableSubspace L x) = g := by
  have hind : iSupIndep (fun i : Fin g ↦ L (Fin.castLE (by omega) i).rev x) :=
    (hasSimpleSymplecticOseledetsAt_iff.mp hOs).2.2.1.comp rev_castLE_injective
  rw [kzStableSubspace_def, finrank_iSup_eq_sum_of_iSupIndep hind]
  simp [(hasSimpleSymplecticOseledetsAt_iff.mp hOs).2.2.2.2.1]

/-- The stable Oseledets subspace $E^s(x)$ is Lagrangian (`LinearMap.BilinForm.IsLagrangian`). -/
theorem isLagrangian_kzStableSubspace [FiniteDimensional ℝ V]
    (hJ : ∀ y, IsCompatibleHodge (Ω y) (J y))
    (hG : ∀ (t : ℝ) (u v : V), Ω (φ t x) (G t x u) (G t x v) = Ω x u v)
    (hOs : HasSimpleSymplecticOseledetsAt φ Ω J G x lyap L) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (Ω x) (kzStableSubspace L x) := by
  rw [isLagrangian_iff_isSymplecticOrthogonal_and_two_mul_finrank (hJ x).nondegenerate]
  refine ⟨isSymplecticOrthogonal_iSup fun i j ↦
    isSymplecticOrthogonal_oseledetsLine hJ hG hOs (by
      rw [Fin.rev_rev]; exact (castLE_ne_rev_castLE i j).symm), ?_⟩
  rw [finrank_kzStableSubspace hOs, finrank_eq_two_mul_of_hasSimpleSymplecticOseledetsAt hOs]

end OseledetsSplitting

/-! ### 4. Genus-$1$ hyperbolic base-case and identity-cocycle sharpness witnesses -/

section GenusOneWitnesses

private def stdSymplecticFormTwo : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v : Fin 2 → ℝ ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private def stdHodgeStarTwo : Module.End ℝ (Fin 2 → ℝ) where
  toFun v := ![(-v 1), v 0]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp

private lemma isCompatibleHodge_stdTwo :
    IsCompatibleHodge stdSymplecticFormTwo stdHodgeStarTwo := by
  rw [isCompatibleHodge_iff]
  refine ⟨fun u v ↦ by simp [stdSymplecticFormTwo]; ring,
    fun u ↦ by ext i; fin_cases i <;> simp [stdHodgeStarTwo],
    fun u v ↦ by simp [stdSymplecticFormTwo, stdHodgeStarTwo]; ring, fun u hu ↦ ?_⟩
  simp only [stdSymplecticFormTwo, stdHodgeStarTwo, LinearMap.mk₂_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
    sub_neg_eq_add]
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hu (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0)]

private noncomputable def tautologicalHyperbolicEnd (t : ℝ) : Module.End ℝ (Fin 2 → ℝ) where
  toFun v := ![Real.exp t * v 0, Real.exp (-t) * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

private lemma hodgeNorm_stdTwo (v : Fin 2 → ℝ) :
    hodgeNorm stdSymplecticFormTwo stdHodgeStarTwo v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  simp only [hodgeNorm_def, hodgeInner_def, stdSymplecticFormTwo, stdHodgeStarTwo,
    LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, sub_neg_eq_add]
  congr 1; ring

/-- **Genus-$1$ tautological hyperbolic base case**: $\mathrm{diag}(e^t, e^{-t})$ over the
translation flow $y \mapsto y + t$ on $\mathbb{R}$ preserves the standard symplectic form on
$\mathbb{R}^2$ and satisfies `Dynamics.HasSimpleSymplecticOseledetsAt` with exponents $(+1, -1)$
along the two coordinate axes. -/
theorem exists_hasSimpleSymplecticOseledetsAt_tautologicalHyperbolic :
    ∃ (Ω : ℝ → LinearMap.BilinForm ℝ (Fin 2 → ℝ)) (J : ℝ → Module.End ℝ (Fin 2 → ℝ))
      (G : ℝ → ℝ → Module.End ℝ (Fin 2 → ℝ)) (lyap : Fin (2 * 1) → ℝ)
      (L : Fin (2 * 1) → ℝ → Submodule ℝ (Fin 2 → ℝ)),
      (∀ y, IsCompatibleHodge (Ω y) (J y)) ∧
      (∀ (t y : ℝ) (u v : Fin 2 → ℝ), Ω (y + t) (G t y u) (G t y v) = Ω y u v) ∧
      HasSimpleSymplecticOseledetsAt (fun (t : ℝ) (y : ℝ) ↦ y + t) Ω J G 0 lyap L := by
  let e₀ : Fin 2 → ℝ := ![1, 0]; let e₁ : Fin 2 → ℝ := ![0, 1]
  let lyap : Fin (2 * 1) → ℝ := ![1, -1]
  let L : Fin (2 * 1) → ℝ → Submodule ℝ (Fin 2 → ℝ) :=
    fun i _ ↦ if i = 0 then Submodule.span ℝ {e₀} else Submodule.span ℝ {e₁}
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have hlim_exp (a c : ℝ) (hc : c ≠ 0) (f : ℝ → ℝ) (hf : ∀ t, f t = Real.exp (a * t) * |c|) :
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (f t)) atTop (𝓝 a) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (f t)) atBot (𝓝 a) := by
    have hev (t : ℝ) (ht : t ≠ 0) : t⁻¹ * Real.log (f t) = a + t⁻¹ * Real.log |c| := by
      rw [hf t, Real.log_mul (Real.exp_pos _).ne' (abs_ne_zero.mpr hc), Real.log_exp, mul_add,
        ← mul_assoc, mul_comm t⁻¹ a, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_inv_atTop_zero.mul_const (Real.log |c|)).const_add a).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hev t ht.ne').symm)
    · simpa using ((tendsto_inv_atBot_zero.mul_const (Real.log |c|)).const_add a).congr'
        ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦ (hev t ht.ne).symm)
  refine ⟨fun _ ↦ stdSymplecticFormTwo, fun _ ↦ stdHodgeStarTwo,
    fun t _ ↦ tautologicalHyperbolicEnd t, lyap, L, fun _ ↦ isCompatibleHodge_stdTwo,
    fun t _ u v ↦ ?_, hasSimpleSymplecticOseledetsAt_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [stdSymplecticFormTwo, tautologicalHyperbolicEnd, LinearMap.mk₂_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hexp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lyap]
  · intro i; fin_cases i <;> simp [lyap, Fin.rev]
  · rw [iSupIndep_def]; intro i; fin_cases i
    · rw [Submodule.disjoint_def]; intro v hv0 hv1
      have hle : (⨆ j ≠ (0 : Fin 2), L j 0) ≤ Submodule.span ℝ {e₁} := iSup₂_le fun j hj ↦ by
        fin_cases j
        · exact (hj rfl).elim
        · simp [L]
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hv0) with ⟨c, rfl⟩
      rcases Submodule.mem_span_singleton.mp (hle hv1) with ⟨d, hd⟩
      have h0 := congrFun hd 0; simp [e₀, e₁] at h0; simp [h0]
    · rw [Submodule.disjoint_def]; intro v hv1 hv0
      have hle : (⨆ j ≠ (1 : Fin 2), L j 0) ≤ Submodule.span ℝ {e₀} := iSup₂_le fun j hj ↦ by
        fin_cases j
        · simp [L]
        · exact (hj rfl).elim
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hv1) with ⟨c, rfl⟩
      rcases Submodule.mem_span_singleton.mp (hle hv0) with ⟨d, hd⟩
      have h1 := congrFun hd 1; simp [e₀, e₁] at h1; simp [h1]
  · refine eq_top_iff.mpr fun v _ ↦ ?_
    have hv : v = v 0 • e₀ + v 1 • e₁ := by ext k; fin_cases k <;> simp [e₀, e₁]
    rw [hv]
    exact Submodule.add_mem _
      (le_iSup (fun i : Fin 2 ↦ L i 0) 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (le_iSup (fun i : Fin 2 ↦ L i 0) 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · intro i; fin_cases i <;> simp [L, finrank_span_singleton, he₀, he₁]
  · intro t i; fin_cases i
    · have hmap : tautologicalHyperbolicEnd t e₀ = Real.exp t • e₀ := by
        ext k; fin_cases k <;> simp [tautologicalHyperbolicEnd, e₀]
      have hL0 : L ⟨0, by decide⟩ (0 + t) = Submodule.span ℝ {e₀} := rfl
      rw [hL0, Submodule.map_span, image_singleton, hmap,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (Real.exp_pos t).ne')]
    · have hmap : tautologicalHyperbolicEnd t e₁ = Real.exp (-t) • e₁ := by
        ext k; fin_cases k <;> simp [tautologicalHyperbolicEnd, e₁]
      have hL1 : L ⟨1, by decide⟩ (0 + t) = Submodule.span ℝ {e₁} := rfl
      rw [hL1, Submodule.map_span, image_singleton, hmap,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (Real.exp_pos (-t)).ne')]
  · intro i v hv hv0; fin_cases i
    · rcases Submodule.mem_span_singleton.mp (by simpa [L] using hv) with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun h ↦ hv0 (by simp [h])
      simpa [lyap] using hlim_exp 1 c hc _ fun t ↦ by
        rw [hodgeNorm_stdTwo]
        simp [tautologicalHyperbolicEnd, e₀, Real.sqrt_sq (Real.exp_pos t).le, mul_comm]
    · rcases Submodule.mem_span_singleton.mp (by simpa [L] using hv) with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun h ↦ hv0 (by simp [h])
      simpa [lyap] using hlim_exp (-1) c hc _ fun t ↦ by
        rw [hodgeNorm_stdTwo]
        simp [tautologicalHyperbolicEnd, e₁, Real.sqrt_sq (Real.exp_pos (-t)).le, mul_comm]

/-- **Sharpness witness**: the trivial identity cocycle over a constant flow fails
`Dynamics.HasSimpleSymplecticOseledetsAt` for every genus $g \ge 1$, Hodge–symplectic structure,
exponent tuple, and line splitting. -/
theorem not_hasSimpleSymplecticOseledetsAt_idCocycle {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : ℕ} (hg : 1 ≤ g) (Ω : X → LinearMap.BilinForm ℝ V) (J : X → Module.End ℝ V) (x : X)
    (lyap : Fin (2 * g) → ℝ) (L : Fin (2 * g) → X → Submodule ℝ V) :
    ¬ HasSimpleSymplecticOseledetsAt (fun (_ : ℝ) (y : X) ↦ y) Ω J
      (fun _ _ ↦ LinearMap.id) x lyap L := by
  intro hOs
  rcases hasSimpleSymplecticOseledetsAt_iff.mp hOs with ⟨hanti, _, _, _, hdim, _, hlim⟩
  have hzero (i : Fin (2 * g)) : lyap i = 0 := by
    have hne : L i x ≠ ⊥ := fun hbot ↦ by
      have h1 := hdim i; rw [hbot, finrank_bot] at h1; exact zero_ne_one h1
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact tendsto_nhds_unique (hlim i v hv hv0).1
      (by simpa using tendsto_inv_atTop_zero.mul_const (Real.log (hodgeNorm (Ω x) (J x) v)))
  have hlt : lyap ⟨1, by omega⟩ < lyap ⟨0, by omega⟩ := hanti (Fin.mk_lt_mk.mpr zero_lt_one)
  rw [hzero ⟨0, by omega⟩, hzero ⟨1, by omega⟩] at hlt
  exact lt_irrefl 0 hlt

end GenusOneWitnesses

end Dynamics
