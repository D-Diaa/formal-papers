module

public import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexGauge
public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction
public import PaperLib.Geometry.SymplecticFloer.ComplexCalculus

import PaperLib.Geometry.SymplecticFloer.FourierGalerkin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fourier--Galerkin Discretization of Clarke's Dual Action Functional

Develops the complex phase-space Legendre duality API, weak Fourier regularity bootstrap, and
finite-dimensional Fourier--Galerkin minimization and approximation theory for Clarke's dual
action functional on smooth strictly convex bodies `SmoothConvexGauge n` ($n \ge 1$), entirely
under standard Lean axioms.

## Main definitions

- `phaseComplexEquiv`, `complexGaugeH`, `complexGaugeHStar`, `complexGradH`, `complexGradHStar`:
  complex identification of $\mathbb{R}^n \times \mathbb{R}^n$ with $\mathbb{C}^n$ and Legendre
  duality for smooth convex gauges.
- `ClarkeGalerkinModes`, `ClarkeGalerkinSpace`, `clarkeTrigLoop`, `clarkeRotDerivLoop`,
  `clarkeGalerkinQuad`, `clarkeGalerkinDual`: finite-dimensional trigonometric loop space and
  Clarke's quadratic dual action functional.

## Main results

- `ehzCapacity_pos_and_ne_top_of_smoothConvexGauge`: positivity and finiteness of
  $c_{\mathrm{EHZ}}(K)$ for a smooth strictly convex body $K$.
- `hasDerivAt_of_weak_fourier_eq`: weak Fourier ODE regularity bootstrap for $1$-periodic loops.
- `exists_clarkeGalerkin_minimizer`: existence and Euler--Lagrange equations of a
  finite-dimensional Clarke--Galerkin minimizer at every truncation level $N \ge 1$.
- `exists_clarkeGalerkin_near_ehzCapacity`: upper approximation of $c_{\mathrm{EHZ}}(K)$ by
  unit-action Galerkin loops.

## References

- F. H. Clarke, *Periodic solutions to Hamiltonian inclusions*, J. Differential Equations 40
  (1981), 1--6.
- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, Math. Z. 200 (1989),
  355--378.
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
-/

public section

open Filter Function Metric Set TauCeti Topology intervalIntegral
open MeasureTheory (volume)
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval NNReal

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Phase (n : ℕ) := E n × E n

private abbrev CSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev IccZ (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-! ### 1. Complex identification, Legendre duality, and uniform-convergence helpers -/

private lemma int_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, (f t + g t) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma int_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, (f t - g t) = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
  integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma int_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t) : ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..1, g t :=
  integral_mono_on zero_le_one (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) h

private lemma cont_fe {n : ℕ} (k : ℤ) {f : ℝ → CSpace n} (hf : Continuous f) :
    Continuous (fun t ↦ fourierExp k t • f t) := (continuous_fourierExp k).fun_smul hf

private lemma int_inner_left {n : ℕ} (a : CSpace n) {f : ℝ → CSpace n} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..1, realInnerC a (f t) = realInnerC a (∫ t in (0 : ℝ)..1, f t) := by
  simpa [realInnerCLM_apply] using ContinuousLinearMap.intervalIntegral_comp_comm
    (realInnerCLM a) (f := f) (hf.intervalIntegrable (μ := volume) 0 1)

private lemma int_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    {f : ι → ℝ → F} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in (0 : ℝ)..1, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [int_add (hf i (Finset.mem_insert_self i s))
      (continuous_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma int_fe_poly {n : ℕ} (N : ℕ) (a : ℤ → CSpace n) {k : ℤ} (hk : k ∈ IccZ N) :
    ∫ t in (0 : ℝ)..1, fourierExp (-k) t • (∑ l ∈ IccZ N, fourierExp l t • a l) = a k := by
  have hsum (t : ℝ) : fourierExp (-k) t • (∑ l ∈ IccZ N, fourierExp l t • a l) =
      ∑ l ∈ IccZ N, fourierExp (l - k) t • a l := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [smul_smul, fourierExp_mul_fourierExp, show -k + l = l - k by omega]
  rw [integral_congr fun t _ ↦ hsum t, int_sum _ fun l _ ↦ cont_fe _ continuous_const,
    Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [integral_fourierExp_smul_const,
        ite_eq_right_iff.mpr fun h ↦ absurd (sub_eq_zero.mp h) hlk]) (fun h ↦ absurd hk h)]
  simp

private lemma cont_inner {n : ℕ} {X : Type*} [TopologicalSpace X] {f g : X → CSpace n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ realInnerC (f x) (g x)) := by
  simp_rw [realInnerC_eq_sum]
  exact continuous_finsetSum _ fun j _ ↦
    ((Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp hf)).mul
      (Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp hg))).add
      ((Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp hf)).mul
        (Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp hg)))

private lemma tendsto_integral_of_unif_comp {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℕ → ℝ → V}
    {uStar : ℝ → V} {g : V → F} (hu_cont : ∀ m, Continuous (u m)) (huStar_cont : Continuous uStar)
    (hg_cont : Continuous g)
    (hunif : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ t ∈ Icc (0 : ℝ) 1, ‖u m t - uStar t‖ < ε) :
    Tendsto (fun m ↦ ∫ t in (0 : ℝ)..1, g (u m t)) atTop (𝓝 (∫ t in (0 : ℝ)..1, g (uStar t))) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    huStar_cont.continuousOn
  have huc := Metric.uniformContinuousOn_iff.mp <|
    (isCompact_closedBall (0 : V) (max R 0 + 1)).uniformContinuousOn_of_continuous
      hg_cont.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := hunif (min δ 1) (lt_min hδ_pos zero_lt_one)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, ← int_sub (f := fun t ↦ g (u m t)) (g := fun t ↦ g (uStar t))
    (hg_cont.comp (hu_cont m)) (hg_cont.comp huStar_cont)]
  have hle := norm_integral_le_of_norm_le_const (f := fun t ↦ g (u m t) - g (uStar t))
    (a := (0 : ℝ)) (b := 1) (C := ε / 2) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht; have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hdiff := hM m hm t hti
      have hdist := hδ (u m t) (mem_closedBall_zero_iff.mpr (by
        have := norm_add_le (u m t - uStar t) (uStar t); rw [sub_add_cancel] at this
        linarith [hdiff.trans_le (min_le_right _ _), hR t hti, le_max_left R 0]))
        (uStar t) (mem_closedBall_zero_iff.mpr (by linarith [hR t hti, le_max_left R 0]))
        (by rw [dist_eq_norm]; exact hdiff.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at hdist; exact hdist.le
  simp only [sub_zero, abs_one, mul_one] at hle; linarith

/-- Real-linear equivalence identifying phase space $\mathbb{R}^n \times \mathbb{R}^n$ with
$\mathbb{C}^n$. -/
noncomputable def phaseComplexEquiv (n : ℕ)
    : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 (fun j : Fin n ↦ (⟨z.1 j, z.2 j⟩ : ℂ))
      invFun := fun w ↦ (WithLp.toLp 2 (fun j ↦ (w j).re), WithLp.toLp 2 (fun j ↦ (w j).im))
      map_add' := fun _ _ ↦ by ext j; apply Complex.ext <;> simp
      map_smul' := fun _ _ ↦ by ext j; apply Complex.ext <;> simp [Complex.real_smul]
      left_inv := fun _ ↦ by ext j <;> simp
      right_inv := fun _ ↦ by ext j; apply Complex.ext <;> simp }

private lemma inner_toC {n : ℕ} (u v : Phase n) :
    realInnerC (phaseComplexEquiv n u) (phaseComplexEquiv n v) = symplecticInner u v := by
  rw [realInnerC_eq_sum, symplecticInner_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [phaseComplexEquiv, mul_comm]

private lemma inner_symm {n : ℕ} (u v : CSpace n) :
    realInnerC u v =
      symplecticInner ((phaseComplexEquiv n).symm u) ((phaseComplexEquiv n).symm v) := by
  rw [← inner_toC, (phaseComplexEquiv n).apply_symm_apply, (phaseComplexEquiv n).apply_symm_apply]

/-- Squared norm identity under `phaseComplexEquiv`. -/
lemma norm_sq_phaseComplexEquiv {n : ℕ} (u : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    : ‖phaseComplexEquiv n u‖ ^ 2 = symplecticInner u u := by
  rw [← realInnerC_self, inner_toC]

private lemma norm_le_toC {n : ℕ} (u : Phase n) : ‖u‖ ≤ ‖phaseComplexEquiv n u‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖phaseComplexEquiv n u‖ ^ 2 := by
    rw [norm_sq_phaseComplexEquiv, symplecticInner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, Prod.norm_def]
    rcases le_total ‖u.1‖ ‖u.2‖ with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h] ] <;> nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖]
  nlinarith [norm_nonneg u, norm_nonneg (phaseComplexEquiv n u)]

private lemma toComplexEquiv_rot {n : ℕ} (v : Phase n) :
    phaseComplexEquiv n (v.2, -v.1) = -(Complex.I • phaseComplexEquiv n v) := by
      ext j; apply Complex.ext <;> simp [phaseComplexEquiv]

/-- Rotation formula for multiplying by $i$ under `phaseComplexEquiv.symm`. -/
lemma rot_phaseComplexEquiv_symm_I_smul {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    (((phaseComplexEquiv n).symm (Complex.I • w)).2,
      -((phaseComplexEquiv n).symm (Complex.I • w)).1) = (phaseComplexEquiv n).symm w :=
  (phaseComplexEquiv n).injective <| by
    rw [toComplexEquiv_rot, (phaseComplexEquiv n).apply_symm_apply,
      (phaseComplexEquiv n).apply_symm_apply,
      smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

private lemma rotPhase_smul {n : ℕ} (s : ℝ) (v : Phase n) :
    ((s • v).2, -(s • v).1) = s • (v.2, -v.1) := by ext <;> simp

private lemma symp_eq_inner {n : ℕ} (u v : Phase n) :
    stdSymplecticForm u v =
      realInnerC (phaseComplexEquiv n u) (-(Complex.I • phaseComplexEquiv n v)) := by
  rw [stdSymplecticForm_eq_symplecticInner, ← inner_toC, toComplexEquiv_rot]

/-- Quadratic gauge Hamiltonian $H$ pulled back to $\mathbb{C}^n$. -/
noncomputable def complexGaugeH {n : ℕ} (G : SmoothConvexGauge n) (z : EuclideanSpace ℂ (Fin n))
    : ℝ :=
  G.H ((phaseComplexEquiv n).symm z)

/-- Legendre dual quadratic Hamiltonian $H^*$ pulled back to $\mathbb{C}^n$. -/
noncomputable def complexGaugeHStar {n : ℕ} (G : SmoothConvexGauge n) (w : EuclideanSpace ℂ (Fin n))
    : ℝ :=
  G.HStar ((phaseComplexEquiv n).symm w)

/-- Euclidean gradient of `complexGaugeH` on $\mathbb{C}^n$. -/
noncomputable def complexGradH {n : ℕ} (G : SmoothConvexGauge n) (z : EuclideanSpace ℂ (Fin n))
    : EuclideanSpace ℂ (Fin n) :=
  phaseComplexEquiv n (G.gradH ((phaseComplexEquiv n).symm z))

/-- Euclidean gradient of `complexGaugeHStar` on $\mathbb{C}^n$. -/
noncomputable def complexGradHStar {n : ℕ} (G : SmoothConvexGauge n) (w : EuclideanSpace ℂ (Fin n))
    : EuclideanSpace ℂ (Fin n) :=
  phaseComplexEquiv n (G.gradHStar ((phaseComplexEquiv n).symm w))

/-- Left inverse Legendre identity $\nabla H(\nabla H^*(w)) = w$ on $\mathbb{C}^n$. -/
@[simp]
lemma complexGradH_complexGradHStar {n : ℕ} (G : SmoothConvexGauge n) (w : EuclideanSpace ℂ (Fin n))
    :
    complexGradH G (complexGradHStar G w) = w := by
  simp only [complexGradH, complexGradHStar, ContinuousLinearEquiv.symm_apply_apply,
    G.gradH_gradHStar,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma gradHStarC_gradHC {n : ℕ} (G : SmoothConvexGauge n) (z : CSpace n) :
    complexGradHStar G (complexGradH G z) = z := by
  simp only [complexGradH, complexGradHStar, ContinuousLinearEquiv.symm_apply_apply,
    G.gradHStar_gradH,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma gradHC_zero {n : ℕ} (G : SmoothConvexGauge n) : complexGradH G 0 = 0 := by
  simp only [complexGradH, map_zero, G.gradH_zero]

/-- Vanishing of `complexGradHStar` at the origin. -/
@[simp]
lemma complexGradHStar_zero {n : ℕ} (G : SmoothConvexGauge n) : complexGradHStar G 0 = 0 := by
  simpa [gradHC_zero G] using gradHStarC_gradHC G 0

/-- Positive homogeneity of `complexGradH` on $\mathbb{C}^n$. -/
lemma complexGradH_smul {n : ℕ} (G : SmoothConvexGauge n) {c : ℝ} (hc : 0 ≤
    c) (z : EuclideanSpace ℂ (Fin n)) :
    complexGradH G (c • z) = c • complexGradH G z := by
      simp only [complexGradH, map_smul, G.gradH_smul _ hc]

/-- Value identity $H(\nabla H^*(w)) = H^*(w)$ on $\mathbb{C}^n$. -/
@[simp]
lemma complexGaugeH_complexGradHStar {n : ℕ} (G : SmoothConvexGauge n)
    (w : EuclideanSpace ℂ (Fin n)) :
    complexGaugeH G (complexGradHStar G w) = complexGaugeHStar G w := by
  simp only [complexGaugeH, complexGaugeHStar, complexGradHStar,
    ContinuousLinearEquiv.symm_apply_apply, G.H_gradHStar]

/-- Fréchet derivative of `complexGaugeH` on $\mathbb{C}^n$. -/
lemma hasFDerivAt_complexGaugeH {n : ℕ} (G : SmoothConvexGauge n) (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (complexGaugeH G) (realInnerCLM (complexGradH G z)) z := by
  refine ((G.hasFDerivAt_H ((phaseComplexEquiv n).symm z)).comp z
    (phaseComplexEquiv n).symm.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [complexGradH, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [symplecticInnerCLM_apply, realInnerCLM_apply, ← inner_toC,
    (phaseComplexEquiv n).apply_symm_apply]

/-- Continuity of `complexGaugeH`. -/
@[fun_prop]
lemma continuous_complexGaugeH {n : ℕ} (G : SmoothConvexGauge n) : Continuous (complexGaugeH G) :=
  G.contDiff_one_H.continuous.comp (phaseComplexEquiv n).symm.continuous

/-- Continuity of `complexGaugeHStar`. -/
@[fun_prop]
lemma continuous_complexGaugeHStar {n : ℕ} (G : SmoothConvexGauge n)
    : Continuous (complexGaugeHStar G) := by
  rw [show complexGaugeHStar G =
    fun w ↦ (1 / 2 : ℝ) * (symplecticSupportFun G.K ((phaseComplexEquiv n).symm w)) ^ 2 from
    funext fun w ↦ G.HStar_apply _]
  exact continuous_const.mul (((continuous_symplecticSupportFun G.nonempty_K
    G.isBounded_K).comp (phaseComplexEquiv n).symm.continuous).pow 2)

private lemma realInnerC_gradHStarC_self {n : ℕ} (G : SmoothConvexGauge n) (w : CSpace n) :
    realInnerC (complexGradHStar G w) w = 2 * complexGaugeHStar G w := by
  rw [inner_symm]; simp only [complexGradHStar, complexGaugeHStar,
    ContinuousLinearEquiv.symm_apply_apply,
    G.symplecticInner_gradHStar_self, G.HStar_apply]; ring

/-- Strong convexity lower bound for `complexGaugeH` on $\mathbb{C}^n$. -/
lemma complexGaugeH_ge_strong {n : ℕ} (G : SmoothConvexGauge n) (z₁ z₂ : EuclideanSpace ℂ (Fin n)) :
    complexGaugeH G z₁ ≥ complexGaugeH G z₂ + realInnerC (complexGradH G z₂) (z₁ - z₂) +
      (G.strongConvexConst / 2) * ‖z₁ - z₂‖ ^ 2 := by
  have h := G.H_ge_add_symplecticInner_gradH_add_strong ((phaseComplexEquiv n).symm z₁)
    ((phaseComplexEquiv n).symm z₂)
  rw [← map_sub, ← inner_toC, ← norm_sq_phaseComplexEquiv,
    (phaseComplexEquiv n).apply_symm_apply] at h
  simpa [complexGaugeH, complexGradH] using h

/-- Strong Fenchel--Young inequality on $\mathbb{C}^n$. -/
lemma fenchel_young_strong_complex {n : ℕ} (G : SmoothConvexGauge n)
    (z w : EuclideanSpace ℂ (Fin n)) :
    realInnerC z w + (G.strongConvexConst / 2) * ‖z - complexGradHStar G w‖ ^ 2 ≤
      complexGaugeH G z + complexGaugeHStar G w := by
  have h := complexGaugeH_ge_strong G z (complexGradHStar G w)
  rw [complexGradH_complexGradHStar, complexGaugeH_complexGradHStar, realInnerC_sub_right,
    realInnerC_comm w z,
    realInnerC_comm w (complexGradHStar G w), realInnerC_gradHStarC_self] at h; linarith

/-- Lipschitz estimate for `complexGradHStar`. -/
lemma norm_complexGradHStar_sub_le {n : ℕ} (G : SmoothConvexGauge n)
    (w₁ w₂ : EuclideanSpace ℂ (Fin n)) :
    ‖complexGradHStar G w₁ - complexGradHStar G w₂‖ ≤ G.strongConvexConst⁻¹ * ‖w₁ - w₂‖ := by
  have hmono := G.strong_mono_gradH ((phaseComplexEquiv n).symm (complexGradHStar G w₁))
    ((phaseComplexEquiv n).symm (complexGradHStar G w₂))
  let d : CSpace n := complexGradHStar G w₁ - complexGradHStar G w₂
  have hmono' : realInnerC (w₁ - w₂) d ≥ G.strongConvexConst * ‖d‖ ^ 2 := by
    dsimp only [d, complexGradHStar] at hmono ⊢
    rwa [(phaseComplexEquiv n).symm_apply_apply, (phaseComplexEquiv n).symm_apply_apply,
      G.gradH_gradHStar, G.gradH_gradHStar,
      ← inner_toC, ← norm_sq_phaseComplexEquiv, map_sub, map_sub,
        (phaseComplexEquiv n).apply_symm_apply,
      (phaseComplexEquiv n).apply_symm_apply] at hmono
  have hcs := (abs_le.mp (abs_realInnerC_le (w₁ - w₂) d)).2
  by_cases h0 : ‖d‖ = 0
  · change ‖d‖ ≤ _; rw [h0]
    exact mul_nonneg (inv_nonneg.mpr G.strongConvexConst_pos.le) (norm_nonneg _)
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    change ‖d‖ ≤ _; rw [inv_mul_eq_div, le_div_iff₀' G.strongConvexConst_pos]; nlinarith

/-- Continuity of `complexGradHStar`. -/
lemma continuous_complexGradHStar {n : ℕ} (G : SmoothConvexGauge n)
    : Continuous (complexGradHStar G) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal G.strongConvexConst⁻¹) fun w₁ w₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr G.strongConvexConst_pos.le)]
    exact norm_complexGradHStar_sub_le G w₁ w₂).continuous

private lemma HStarC_taylor_bounds {n : ℕ} (G : SmoothConvexGauge n) (w h : CSpace n) :
    0 ≤ complexGaugeHStar G (w + h) - complexGaugeHStar G w - realInnerC (complexGradHStar G w) h ∧
      complexGaugeHStar G (w + h) - complexGaugeHStar G w - realInnerC (complexGradHStar G w) h ≤
        G.strongConvexConst⁻¹ * ‖h‖ ^ 2 := by
  have h1 := fenchel_young_strong_complex G (complexGradHStar G w) (w + h)
  have h2 := fenchel_young_strong_complex G (complexGradHStar G (w + h)) w
  rw [realInnerC_add_right, realInnerC_gradHStarC_self, complexGaugeH_complexGradHStar] at h1
  have heq2 : realInnerC (complexGradHStar G (w + h)) w + realInnerC (complexGradHStar G (w +
    h)) h =
      complexGaugeH G (complexGradHStar G (w + h)) + complexGaugeHStar G (w + h) := by
    rw [← realInnerC_add_right, realInnerC_gradHStarC_self, complexGaugeH_complexGradHStar]; ring
  have hcs := (abs_le.mp (abs_realInnerC_le (complexGradHStar G (w +
    h) - complexGradHStar G w) h)).2
  have hlip := norm_complexGradHStar_sub_le G (w + h) w; rw [add_sub_cancel_left] at hlip
  rw [realInnerC_sub_left] at hcs
  exact ⟨by nlinarith [G.strongConvexConst_pos, sq_nonneg ‖complexGradHStar G w -
    complexGradHStar G (w + h)‖],
    by nlinarith [G.strongConvexConst_pos, norm_nonneg h,
      sq_nonneg ‖complexGradHStar G (w + h) - complexGradHStar G w‖]⟩

/-- Quadratic coercivity lower bound for `complexGaugeHStar`. -/
lemma exists_complexGaugeHStar_lower_bound {n : ℕ} (G : SmoothConvexGauge n) :
    ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ w : EuclideanSpace ℂ (Fin n), α₁ * ‖w‖ ^ 2 ≤ complexGaugeHStar G w := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := G.exists_norm_bounds
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  refine ⟨(1 / 2 : ℝ) * c₂⁻¹ ^ 2, by positivity, fun w ↦ ?_⟩
  rw [complexGaugeHStar, G.HStar_apply]
  have hlo : c₂⁻¹ * ‖w‖ ≤ symplecticSupportFun G.K ((phaseComplexEquiv n).symm w) := by
    by_cases hw : w = 0
    · subst hw; simpa using symplecticInner_le_symplecticSupportFun G.isBounded_K G.zero_mem_K 0
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let x : Phase n := (c₂ * ‖w‖)⁻¹ • (phaseComplexEquiv n).symm w
      have hx_mem : x ∈ G.K := (G.mem_K_iff x).mpr <| by
        have hnx : ‖phaseComplexEquiv n x‖ = c₂⁻¹ := by
          dsimp [x]; rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
            Real.norm_of_nonneg (by positivity)]; field_simp [hc₂.ne', hnw.ne']
        have := (hbd x).2.trans (mul_le_mul_of_nonneg_left (norm_le_toC x) hc₂.le)
        rwa [hnx, mul_inv_cancel₀ hc₂.ne'] at this
      have hle :=
        symplecticInner_le_symplecticSupportFun G.isBounded_K hx_mem ((phaseComplexEquiv n).symm w)
      dsimp [x] at hle; rw [symplecticInner_smul_left, ← inner_symm, realInnerC_self] at hle
      rwa [show (c₂ * ‖w‖)⁻¹ * ‖w‖ ^ 2 = c₂⁻¹ * ‖w‖ by field_simp [hc₂.ne', hnw.ne'] ] at hle
  have := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc₂.le) (norm_nonneg w)) hlo 2
  rw [mul_pow] at this; linarith

/-- Continuity of `complexGradH`. -/
lemma continuous_complexGradH {n : ℕ} (G : SmoothConvexGauge n) : Continuous (complexGradH G) := by
  rw [show complexGradH G = gradC (complexGaugeH G) from funext fun z ↦
    (gradC_eq_of_hasFDerivAt (hasFDerivAt_complexGaugeH G z)).symm]
  exact (contDiff_gradC (k :=
    0) (G.contDiff_one_H.comp (phaseComplexEquiv n).symm.contDiff)).continuous

/-- Linear growth bound for `complexGradH`. -/
lemma exists_linear_bound_complexGradH {n : ℕ} (G : SmoothConvexGauge n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℂ (Fin n), ‖complexGradH G z‖ ≤ M * ‖z‖ := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
    ∀ u ∈ Metric.sphere (0 : CSpace n) 1, ‖complexGradH G u‖ ≤ M := by
    rcases (Metric.sphere (0 : CSpace n) 1).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun _ hu ↦ False.elim (hemp.subset hu)⟩
    · obtain ⟨u₀, _, hmax⟩ := (isCompact_sphere (0 : CSpace n) 1).exists_isMaxOn hne
        (continuous_complexGradH G).norm.continuousOn
      exact ⟨‖complexGradH G u₀‖, norm_nonneg _, fun _ hu ↦ hmax hu⟩
  refine ⟨M, hM0, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · simp [hz, gradHC_zero]
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : CSpace n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hnz.ne']
    rw [show z = ‖z‖ • (‖z‖⁻¹ • z) from (smul_inv_smul₀ hnz.ne' z).symm, complexGradH_smul G hnz.le,
      norm_smul, Real.norm_of_nonneg hnz.le, smul_inv_smul₀ hnz.ne']
    exact mul_comm M ‖z‖ ▸ mul_le_mul_of_nonneg_left (hM _ hu) hnz.le

/-! ### 2. Capacity positivity/finiteness and Cauchy--Schwarz lower bound -/

/-- For a smooth strictly convex body $K$ in $\mathbb{R}^{2n}$ ($n \ge 1$), the EHZ capacity
$c_{\mathrm{EHZ}}(K)$ is strictly positive and finite. -/
theorem ehzCapacity_pos_and_ne_top_of_smoothConvexGauge {n : ℕ} [NeZero n]
    (G : SmoothConvexGauge n) : 0 < ehzCapacity G.K ∧ ehzCapacity G.K ≠ ⊤ := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := G.exists_norm_bounds
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let r : ℝ := (2 * c₂)⁻¹; let R : ℝ := 2 / c₁
  have hr : 0 < r := by positivity
  have hR : 0 < R := by positivity
  have hsub_in : symplecticBall n r ⊆ G.K := fun x hx ↦ (G.mem_K_iff x).mpr <| by
    have hsq := (mem_symplecticBall_iff_sq hr).mp hx
    have hnx : ‖x‖ ≤ r := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖, norm_nonneg x.1],
        by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖, norm_nonneg x.2]⟩
    have : c₂ * r = 1 / 2 := by dsimp [r]; field_simp [hc₂.ne']
    nlinarith [(hbd x).2]
  have hsub_out : G.K ⊆ symplecticBall n R := fun x hx ↦ (mem_symplecticBall_iff_sq hR).mpr <| by
    have h1 : ‖x‖ ≤ c₁⁻¹ := by
      rw [← mul_le_mul_iff_right₀ hc₁, mul_inv_cancel₀ hc₁.ne']
      linarith [(hbd x).1.trans ((G.mem_K_iff x).mp hx)]
    have hRsq : R ^ 2 = 4 * c₁⁻¹ ^ 2 := by dsimp [R]; field_simp [hc₁.ne']; ring
    have : 0 < c₁⁻¹ ^ 2 := by positivity
    nlinarith [(norm_fst_le x).trans h1, (norm_snd_le x).trans h1, norm_nonneg x.1, norm_nonneg x.2]
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
      (ehzCapacity_symplecticBall (n := n) hr ▸
        ehzCapacity_mono hsub_in ⟨0, zero_mem_symplecticBall hr⟩ G.isBounded_K),
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ehzCapacity_symplecticBall (n := n) hR ▸
      ehzCapacity_mono hsub_out G.nonempty_K (isBounded_symplecticBall n hR))⟩

private lemma sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
  let a : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - a) ^ 2 :=
    integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [integral_congr fun t _ ↦ show (f t - a) ^ 2 = (f t) ^ 2 - (2 * a) * f t + a ^ 2 by ring,
    int_add (f := fun t ↦ (f t) ^ 2 - (2 * a) * f t) (g := fun _ ↦ a ^ 2)
      ((hf.pow 2).sub (continuous_const.mul hf)) continuous_const,
    int_sub (f := fun t ↦ (f t) ^ 2) (g := fun t ↦ (2 * a) * f t)
      (hf.pow 2) (continuous_const.mul hf), integral_const_mul, integral_const] at hnn
  simp only [sub_zero, one_smul] at hnn; dsimp [a] at hnn; linarith

/-- Cauchy--Schwarz lower bound comparing $c_{\mathrm{EHZ}}(K)$ to Clarke's quadratic dual
action. -/
lemma ehzCapacity_toReal_le_dualAction {n : ℕ}
    (G : SmoothConvexGauge n) {γ : ℝ →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hγ : IsClarkeLoop γ) :
    (ehzCapacity G.K).toReal ≤
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv γ t).2, -(deriv γ t).1) := by
  have hcs := sq_integral_le_integral_sq (f := fun t ↦ symplecticSupportFun G.K
      ((deriv γ t).2, -(deriv γ t).1)) <|
    (continuous_symplecticSupportFun G.nonempty_K G.isBounded_K).comp
      ((continuous_snd.comp (hγ.contDiff.continuous_deriv le_rfl)).prodMk
        ((continuous_fst.comp (hγ.contDiff.continuous_deriv le_rfl)).neg))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
    (ehzCapacity_eq_iInf G.nonempty_K G.isBounded_K ▸ iInf₂_le γ hγ)
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hrhs : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv γ t).2, -(deriv γ t).1) =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1,
        (symplecticSupportFun G.K ((deriv γ t).2, -(deriv γ t).1)) ^ 2 := by
    simp only [G.HStar_apply, integral_const_mul]; ring
  linarith

/-! ### 3. Trigonometric polynomial approximation and weak Fourier ODE regularity -/

private lemma periodic_sub_floor {α : Type*} {f : ℝ → α} (hper : Function.Periodic f 1) (t : ℝ) :
    f (t - (⌊t⌋ : ℝ)) = f t := by
  simpa [sub_eq_add_neg, mul_one, neg_mul] using hper.int_mul (-⌊t⌋) t

private lemma exists_trigPoly_approx_complex {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (a : ℤ → ℂ), ∀ t : ℝ, ‖(∑ k ∈ IccZ M, fourierExp k t * a k) - f t‖ < ε := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco 1 0 f,
    AddCircle.liftIco_zero_continuous (by simpa using (hf_per 0).symm) hf_cont.continuousOn⟩
  have hg_mem : g ∈ closure ((Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
      Set C(AddCircle (1 : ℝ), ℂ))) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hp_span, hdist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp_span
  let M : ℕ := c.support.sup Int.natAbs; refine ⟨M, fun k ↦ c k, fun t ↦ ?_⟩
  let u : ℝ := t - (⌊t⌋ : ℝ)
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  have hp_per : Function.Periodic (fun s : ℝ ↦ ∑ k ∈ IccZ M, fourierExp k s * c k) 1 :=
    fun s ↦ Finset.sum_congr rfl fun k _ ↦ by rw [fourierExp_add_one]
  rw [← periodic_sub_floor hp_per t, ← periodic_sub_floor hf_per t]
  have hsum_eq : (∑ k ∈ IccZ M, fourierExp k u * c k) =
      (c.sum fun k a ↦ a • fourier (T := (1 : ℝ)) k) (u : AddCircle (1 : ℝ)) := by
    have hsub : c.support ⊆ IccZ M := fun k hk ↦ by
      have := Finset.le_sup (f := Int.natAbs) hk; rw [Finset.mem_Icc]; omega
    rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply,
      ← Finset.sum_subset hsub (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [fourierExp_def, mul_comm]
  rw [hsum_eq, show f u = g (u : AddCircle (1 : ℝ)) from (AddCircle.liftIco_zero_coe_apply hu).symm]
  have hle := ContinuousMap.norm_coe_le_norm
    ((c.sum fun k a ↦ a • fourier (T := (1 : ℝ)) k) - g) (u : AddCircle (1 : ℝ))
  rw [ContinuousMap.sub_apply] at hle; rw [dist_comm, dist_eq_norm] at hdist
  exact hle.trans_lt hdist

/-- Uniform trigonometric-polynomial approximation of continuous $1$-periodic loops in
$\mathbb{C}^n$. -/
lemma exists_trigPoly_approx {n : ℕ} {f : ℝ → EuclideanSpace ℂ (Fin n)} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (a : ℤ →
      EuclideanSpace ℂ (Fin n)), ∀ t : ℝ, ‖(∑ k ∈ Finset.Icc (-(M : ℤ)) M, fourierExp k t • a k) -
        f t‖ < ε := by
  choose Mj aj haj using fun j : Fin n ↦ exists_trigPoly_approx_complex
    ((EuclideanSpace.proj j).continuous.comp hf_cont)
    (fun t ↦ congrArg (fun v : CSpace n ↦ v j) (hf_per t)) (ε := ε / Real.sqrt ((n : ℝ) + 1))
    (by positivity)
  let M : ℕ := Finset.univ.sup Mj
  let a : ℤ → CSpace n := fun k ↦
    WithLp.toLp 2 (fun j : Fin n ↦ if k ∈ IccZ (Mj j) then aj j k else 0)
  refine ⟨M, a, fun t ↦ ?_⟩
  have hpt (j : Fin n) : ((∑ k ∈ IccZ M, fourierExp k t • a k) - f t) j =
      (∑ k ∈ IccZ (Mj j), fourierExp k t * aj j k) - f t j := by
    have hsum_j : (∑ k ∈ IccZ M, fourierExp k t • a k) j =
        ∑ k ∈ IccZ M, fourierExp k t * (a k j) := by
      change (EuclideanSpace.proj j) _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.map_smul]; rfl
    have hsub : IccZ (Mj j) ⊆ IccZ M := fun k hk ↦ by
      have : Mj j ≤ M := Finset.le_sup (Finset.mem_univ j); rw [Finset.mem_Icc] at hk ⊢; omega
    rw [PiLp.sub_apply, hsum_j, ← Finset.sum_subset hsub (fun k _ hk ↦ by simp [a, hk])]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [a, hk]
  rw [PiLp.norm_eq_of_L2]
  have hle : ∑ j : Fin n, ‖((∑ k ∈ IccZ M, fourierExp k t • a k) - f t) j‖ ^ 2 ≤
      ∑ _j : Fin n, (ε / Real.sqrt ((n : ℝ) + 1)) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by rw [hpt j]; exact pow_le_pow_left₀ (norm_nonneg _) (haj j t).le 2
  refine (Real.sqrt_lt' hε).mpr (hle.trans_lt ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (by positivity), mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hε]

/-- Weak Fourier derivative regularity bootstrap for continuous $1$-periodic loops. -/
lemma hasDerivAt_of_weak_fourier_eq {n : ℕ} {xStar : ℝ → EuclideanSpace ℂ (Fin n)} {cStar : ℤ →
    EuclideanSpace ℂ (Fin n)}
    {f : ℝ → EuclideanSpace ℂ (Fin n)} (hx_cont : Continuous xStar)
      (hx_per : Function.Periodic xStar 1)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1)
    (hcoeff_x : ∀ k : ℤ, ∫ t in (0 : ℝ)..1, fourierExp (-k) t • xStar t = cStar k)
    (hweak : ∀ k : ℤ, (2 * Real.pi * (k : ℝ)) • cStar k =
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t) :
    ∀ t : ℝ, HasDerivAt xStar (Complex.I • f t) t := by
  let g : ℝ → CSpace n := fun t ↦ Complex.I • f t
  have hg_cont : Continuous g := continuous_const.fun_smul hf_cont
  have hg_per : Function.Periodic g 1 := fun t ↦ by simp [g, hf_per t]
  have hg_int0 : ∫ s in (0 : ℝ)..1, g s = 0 := by
    have h0 := hweak 0; simp only [Int.cast_zero, mul_zero, zero_smul, neg_zero,
      fourierExp_zero_freq, one_smul] at h0
    dsimp [g]; rw [integral_smul, ← h0, smul_zero]
  let y : ℝ → CSpace n := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hy_deriv (t : ℝ) : HasDerivAt y (g t) t :=
    integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  have hy_per : Function.Periodic y 1 := fun t ↦ by
    dsimp [y]; rw [← integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) 0 t)
        (hg_cont.intervalIntegrable (μ := volume) t (t + 1)),
      show ∫ s in t..(t + 1), g s = ∫ s in (0 : ℝ)..1, g s from by
        simpa using hg_per.intervalIntegral_add_eq t 0, hg_int0, add_zero]
  have hy_coeff (k : ℤ) (hk : k ≠ 0) : ∫ t in (0 : ℝ)..1, fourierExp (-k) t • y t = cStar k := by
    have hibp := integral_smul_deriv_eq_deriv_smul (fun t _ ↦ hasDerivAt_fourierExp (-k) t)
      (fun t _ ↦ hy_deriv t) ((continuous_const.mul (continuous_fourierExp (-k))).intervalIntegrable
        (μ := volume) 0 1) (hg_cont.intervalIntegrable (μ := volume) 0 1)
    have hy0 : y 0 = 0 := by simp [y]
    rw [show y 1 = 0 by simpa [hy0] using hy_per 0, hy0, smul_zero, smul_zero, sub_self,
      zero_sub] at hibp
    have hlhs : ∫ t in (0 : ℝ)..1, fourierExp (-k) t • g t =
        (2 * Real.pi * Complex.I * (k : ℂ)) • cStar k := by
      rw [show (fun t ↦ fourierExp (-k) t • g t) = fun t ↦ Complex.I • (fourierExp (-k) t • f t)
          from funext fun t ↦ by dsimp [g]; rw [smul_comm], integral_smul, ← hweak k,
        ← Complex.coe_smul (2 * Real.pi * (k : ℝ)) (cStar k), smul_smul]; congr 1; push_cast; ring
    have hrhs : -∫ t in (0 : ℝ)..1,
          (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * fourierExp (-k) t) • y t =
        (2 * Real.pi * Complex.I * (k : ℂ)) • ∫ t in (0 : ℝ)..1, fourierExp (-k) t • y t := by
      rw [show (fun t ↦ (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * fourierExp (-k) t) • y t) =
          fun t ↦ (-(2 * Real.pi * Complex.I * (k : ℂ))) • (fourierExp (-k) t • y t) from
        funext fun t ↦ by rw [smul_smul]; congr 1; push_cast; ring,
        integral_smul, neg_smul, neg_neg]
    rw [hlhs, hrhs] at hibp
    exact (smul_right_injective (CSpace n)
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]) hibp).symm
  let c0 : CSpace n := (∫ s in (0 : ℝ)..1, y s) - cStar 0
  have hw0 : ∀ t, y t - xStar t - c0 = 0 := eq_zero_of_forall_integral_fourierExp_eq_zero
    ((hy_cont.sub hx_cont).sub continuous_const) (fun t ↦ by simp [hy_per t, hx_per t]) fun k ↦ by
      rw [integral_congr fun t _ ↦ show fourierExp (-k) t • (y t - xStar t - c0) =
            fourierExp (-k) t • y t - fourierExp (-k) t • xStar t - fourierExp (-k) t • c0 by
            simp only [smul_sub],
        int_sub (f := fun t ↦ fourierExp (-k) t • y t - fourierExp (-k) t • xStar t)
          ((cont_fe (-k) hy_cont).sub (cont_fe (-k) hx_cont)) (cont_fe (-k) continuous_const),
        int_sub (cont_fe (-k) hy_cont) (cont_fe (-k) hx_cont), hcoeff_x k,
        integral_fourierExp_smul_const]
      by_cases hk0 : k = 0
      · subst hk0; simp [c0]
      · rw [hy_coeff k hk0, ite_eq_right_iff.mpr fun h ↦ absurd (neg_eq_zero.mp h) hk0]; simp
  have hx_eq : xStar = fun t ↦ y t - c0 := funext fun t ↦ by
    have h := sub_eq_zero.mp (hw0 t); rw [← h]; abel
  intro t; rw [hx_eq]; simpa using (hy_deriv t).fun_sub (hasDerivAt_const t c0)

/-! ### 4. Finite-dimensional Galerkin minimization and convergence of minima -/

/-- Nonzero Fourier mode indices in $\{-N, \dots, N\} \setminus \{0\}$. -/
abbrev ClarkeGalerkinModes (N : ℕ) :=
  { k : ℤ // k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0 }

/-- Finite-dimensional space of nonzero Fourier coefficients up to degree $N$. -/
abbrev ClarkeGalerkinSpace (n N : ℕ) :=
  ClarkeGalerkinModes N → EuclideanSpace ℂ (Fin n)

/-- Zero-extended Fourier coefficient sequence of a `ClarkeGalerkinSpace` vector. -/
noncomputable def clarkeExtCoeff {n N : ℕ} (c : ClarkeGalerkinSpace n N) (k : ℤ)
    : EuclideanSpace ℂ (Fin n) :=
  if h : k ∈ (IccZ N).erase 0 then c ⟨k, h⟩ else 0

/-- Zero-mean trigonometric loop associated to a `ClarkeGalerkinSpace` vector. -/
noncomputable def clarkeTrigLoop {n N : ℕ} (c : ClarkeGalerkinSpace n N) (t : ℝ)
    : EuclideanSpace ℂ (Fin n) :=
  ∑ k : ClarkeGalerkinModes N, fourierExp k.1 t • c k

/-- Rotated derivative $-i \dot x$ of a `ClarkeGalerkinSpace` trigonometric loop. -/
noncomputable def clarkeRotDerivLoop {n N : ℕ} (c : ClarkeGalerkinSpace n N) (t : ℝ)
    : EuclideanSpace ℂ (Fin n) :=
  ∑ k : ClarkeGalerkinModes N, (2 * Real.pi * (k.1 : ℝ)) • (fourierExp k.1 t • c k)

/-- Symplectic loop action quadratic form on `ClarkeGalerkinSpace`. -/
noncomputable def clarkeGalerkinQuad {n N : ℕ} (c : ClarkeGalerkinSpace n N) : ℝ :=
  ∑ k : ClarkeGalerkinModes N, Real.pi * (k.1 : ℝ) * ‖c k‖ ^ 2

/-- Clarke quadratic dual action functional on `ClarkeGalerkinSpace`. -/
noncomputable def clarkeGalerkinDual {n N : ℕ} (G : SmoothConvexGauge n)
    (c : ClarkeGalerkinSpace n N) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, complexGaugeHStar G (clarkeRotDerivLoop c t)

/-- The zero mode of `clarkeExtCoeff` vanishes. -/
@[simp]
lemma clarkeExtCoeff_zero {n N : ℕ} (c : ClarkeGalerkinSpace n N) : clarkeExtCoeff c 0 = 0 := by
  simp [clarkeExtCoeff]

/-- Continuity of `clarkeTrigLoop`. -/
@[fun_prop]
lemma continuous_clarkeTrigLoop {n N : ℕ} (c : ClarkeGalerkinSpace n N)
    : Continuous (clarkeTrigLoop c) :=
  continuous_finsetSum _ fun k _ ↦ cont_fe k.1 continuous_const

/-- Continuity of `clarkeRotDerivLoop`. -/
@[fun_prop]
lemma continuous_clarkeRotDerivLoop {n N : ℕ} (c : ClarkeGalerkinSpace n N)
    : Continuous (clarkeRotDerivLoop c) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.fun_smul (cont_fe k.1 continuous_const)

private lemma sum_modes_eq_sum_Icc {β : Type*} [AddCommMonoid β] {N : ℕ} (f : ℤ → β)
    (hf0 : f 0 = 0) : (∑ k : ClarkeGalerkinModes N, f k.1) = ∑ k ∈ IccZ N, f k := by
  rw [Finset.sum_coe_sort ((IccZ N).erase 0) f]
  exact Finset.sum_subset (Finset.erase_subset 0 _) fun k hk hne ↦ by
    rw [show k = 0 from by by_contra h0; exact hne (Finset.mem_erase.mpr ⟨h0, hk⟩), hf0]

/-- Expansion of `clarkeTrigLoop` over `Finset.Icc (-N) N`. -/
lemma clarkeTrigLoop_eq_sum_extCoeff {n N : ℕ} (c : ClarkeGalerkinSpace n N) (t : ℝ) :
    clarkeTrigLoop c t = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourierExp k t • clarkeExtCoeff c k :=
  (Finset.sum_congr rfl fun k _ ↦ by simp [clarkeExtCoeff, k.2]).trans <|
    sum_modes_eq_sum_Icc (f :=
      fun k ↦ fourierExp k t • clarkeExtCoeff c k) (by simp [clarkeExtCoeff])

/-- Expansion of `clarkeRotDerivLoop` over `Finset.Icc (-N) N`. -/
lemma clarkeRotDerivLoop_eq_sum_extCoeff {n N : ℕ} (c : ClarkeGalerkinSpace n N) (t : ℝ) :
    clarkeRotDerivLoop c t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierExp k t • ((2 * Real.pi * (k : ℝ)) • clarkeExtCoeff c k) :=
  (Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]; simp only [clarkeExtCoeff, k.2,
    ↓reduceDIte]).trans <|
    sum_modes_eq_sum_Icc (f :=
      fun k ↦ fourierExp k t • ((2 * Real.pi * (k : ℝ)) • clarkeExtCoeff c k))
      (by simp [clarkeExtCoeff])

/-- Expansion of `clarkeGalerkinQuad` over `Finset.Icc (-N) N`. -/
lemma clarkeGalerkinQuad_eq_sum_extCoeff {n N : ℕ} (c : ClarkeGalerkinSpace n N) :
    clarkeGalerkinQuad c =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, Real.pi * (k : ℝ) * ‖clarkeExtCoeff c k‖ ^ 2 :=
  (Finset.sum_congr rfl fun k _ ↦ by simp [clarkeExtCoeff, k.2]).trans <|
    sum_modes_eq_sum_Icc (f := fun k ↦ Real.pi * (k : ℝ) * ‖clarkeExtCoeff c k‖ ^ 2) (by simp)

/-- Derivative formula for `clarkeTrigLoop`. -/
lemma hasDerivAt_clarkeTrigLoop {n N : ℕ} (c : ClarkeGalerkinSpace n N) (t : ℝ) :
    HasDerivAt (clarkeTrigLoop c) (Complex.I • clarkeRotDerivLoop c t) t := by
  refine (HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_fourierExp k.1 t).smul_const (c k)).congr_deriv ?_
  rw [clarkeRotDerivLoop, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Complex.coe_smul (2 * Real.pi * (k.1 : ℝ)), smul_smul, smul_smul]
    congr 1; push_cast; ring

private lemma rotDerivLoop_smul {n N : ℕ} (s : ℝ) (c : ClarkeGalerkinSpace n N) (t : ℝ) :
    clarkeRotDerivLoop (s • c) t = s • clarkeRotDerivLoop c t := by
  simp only [clarkeRotDerivLoop, Pi.smul_apply,
    Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_comm (fourierExp k.1 t) s (c k), smul_comm (2 * Real.pi * (k.1 : ℝ)) s]

private lemma galerkinQuad_smul {n N : ℕ} (s : ℝ) (c : ClarkeGalerkinSpace n N) :
    clarkeGalerkinQuad (s • c) = s ^ 2 * clarkeGalerkinQuad c := by
  simp only [clarkeGalerkinQuad, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma galerkinDual_smul {n N : ℕ} (G : SmoothConvexGauge n) {s : ℝ} (hs : 0 ≤ s)
    (c : ClarkeGalerkinSpace n N) : clarkeGalerkinDual G (s • c) =
      s ^ 2 * clarkeGalerkinDual G c := by
  simp only [clarkeGalerkinDual, rotDerivLoop_smul]
  rw [integral_congr fun t _ ↦ show complexGaugeHStar G (s • clarkeRotDerivLoop c t) =
    s ^ 2 * complexGaugeHStar G (clarkeRotDerivLoop c t) by
    simp only [complexGaugeHStar, G.HStar_apply, map_smul,
      symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K hs]; ring,
    integral_const_mul]; ring

/-- Zero mean of `clarkeRotDerivLoop`. -/
lemma integral_clarkeRotDerivLoop_eq_zero {n N : ℕ} (c : ClarkeGalerkinSpace n N)
    : ∫ t in (0 : ℝ)..1, clarkeRotDerivLoop c t = 0 := by
  simp only [clarkeRotDerivLoop]
  rw [int_sum Finset.univ fun k _ ↦ continuous_const.fun_smul (cont_fe k.1 continuous_const)]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [integral_smul, integral_fourierExp_smul_const,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp k.2).1, smul_zero]

/-- Pairing identity between `clarkeTrigLoop` and `clarkeRotDerivLoop`. -/
lemma integral_realInnerC_clarkeTrigLoop_rotDerivLoop {n N : ℕ} (c : ClarkeGalerkinSpace n N) :
    ∫ t in (0 : ℝ)..1, realInnerC (clarkeTrigLoop c t) (clarkeRotDerivLoop c t) =
      2 * clarkeGalerkinQuad c := by
  have hcont (k l : ClarkeGalerkinModes N) : Continuous (fun t ↦ (2 * Real.pi * (l.1 : ℝ)) *
      realInnerC (c k) (fourierExp (l.1 - k.1) t • c l)) :=
    continuous_const.mul (cont_inner continuous_const (cont_fe _ continuous_const))
  rw [integral_congr fun t _ ↦ show realInnerC (clarkeTrigLoop c t) (clarkeRotDerivLoop c t) =
      ∑ k : ClarkeGalerkinModes N, ∑ l : ClarkeGalerkinModes N, (2 * Real.pi * (l.1 : ℝ)) *
        realInnerC (c k) (fourierExp (l.1 - k.1) t • c l) by
      rw [clarkeTrigLoop, clarkeRotDerivLoop, realInnerC_comm, realInnerC_sum_right]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [realInnerC_comm, realInnerC_sum_right]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [realInnerC_real_smul_right, realInnerC_comm, realInnerC_smul_unit, realInnerC_comm,
            star_fourierExp, smul_smul, fourierExp_mul_fourierExp, show -k.1 + l.1 = l.1 - k.1 by
              omega],
    int_sum Finset.univ fun k _ ↦ continuous_finsetSum _ fun l _ ↦ hcont k l, clarkeGalerkinQuad,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [int_sum Finset.univ fun l _ ↦ hcont k l, Finset.sum_eq_single k
    (fun l _ hlk ↦ by
      rw [integral_const_mul, int_inner_left _ (cont_fe _ continuous_const),
        integral_fourierExp_smul_const,
        ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext (sub_eq_zero.mp h)) hlk,
        realInnerC_zero_right, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp only [sub_self, fourierExp_zero_freq, one_smul, integral_const_mul, integral_const, sub_zero,
    smul_eq_mul, one_mul, realInnerC_self]; ring

/-- Every unit-action Galerkin vector produces an `IsClarkeLoop`. -/
lemma isClarkeLoop_of_clarkeGalerkinQuad_eq_one {n N : ℕ} {c : ClarkeGalerkinSpace n N}
    (hc : clarkeGalerkinQuad c = 1) :
    IsClarkeLoop (fun t ↦ (phaseComplexEquiv n).symm (clarkeTrigLoop c t)) := by
  let γ : ℝ → Phase n := fun t ↦ (phaseComplexEquiv n).symm (clarkeTrigLoop c t)
  have hγ_deriv (t : ℝ)
    : HasDerivAt γ ((phaseComplexEquiv n).symm (Complex.I • clarkeRotDerivLoop c t)) t :=
    (phaseComplexEquiv n).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_clarkeTrigLoop c t)
  have hγ_c1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hγ_deriv t).differentiableAt,
    by rw [show deriv γ = _ from funext fun t ↦ (hγ_deriv t).deriv]
       exact (phaseComplexEquiv n).symm.continuous.comp
         (continuous_const.fun_smul (continuous_clarkeRotDerivLoop c))⟩
  refine ⟨hγ_c1, fun t ↦ congrArg (phaseComplexEquiv n).symm
    (Finset.sum_congr rfl fun k _ ↦ by rw [fourierExp_add_one]), ?_⟩
  rw [symplecticLoopAction_def, integral_congr fun t _ ↦ show stdSymplecticForm (γ t) (deriv γ t) =
      realInnerC (clarkeTrigLoop c t) (clarkeRotDerivLoop c t) by
      rw [(hγ_deriv t).deriv, stdSymplecticForm_eq_symplecticInner,
        rot_phaseComplexEquiv_symm_I_smul, ← inner_symm],
    integral_realInnerC_clarkeTrigLoop_rotDerivLoop, hc]; ring

/-- Uniform $H^1$ coercivity bound from `clarkeGalerkinDual`. -/
lemma h1_bound_of_clarkeGalerkinDual {n N : ℕ} (G : SmoothConvexGauge n) {α₁ : ℝ}
    (hα₁ : 0 < α₁) (hlo : ∀ w : EuclideanSpace ℂ (Fin n), α₁ * ‖w‖ ^ 2 ≤
      complexGaugeHStar G w) (c : ClarkeGalerkinSpace n N) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 + |(k : ℝ)|) ^ 2 * ‖clarkeExtCoeff c k‖ ^ 2 ≤
      (2 / α₁) * clarkeGalerkinDual G c := by
  have hint_le := int_mono (f := fun t ↦ α₁ * ‖clarkeRotDerivLoop c t‖ ^ 2) (g :=
    fun t ↦ complexGaugeHStar G (clarkeRotDerivLoop c t))
    (continuous_const.mul ((continuous_clarkeRotDerivLoop c).norm.pow 2))
      ((continuous_complexGaugeHStar G).comp (continuous_clarkeRotDerivLoop c))
    fun t _ ↦ hlo (clarkeRotDerivLoop c t)
  rw [integral_const_mul] at hint_le
  have hpars : ∫ t in (0 : ℝ)..1, ‖clarkeRotDerivLoop c t‖ ^ 2 =
      ∑ k : ClarkeGalerkinModes N, (2 * Real.pi * (k.1 : ℝ)) ^ 2 * ‖c k‖ ^ 2 := by
    simp_rw [clarkeRotDerivLoop_eq_sum_extCoeff]
    rw [integral_norm_sq_trigPoly, ← sum_modes_eq_sum_Icc (N := N)
      (f := fun k ↦ ‖(2 * Real.pi * (k : ℝ)) • clarkeExtCoeff c k‖ ^ 2) (by simp)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [clarkeExtCoeff, k.2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum_le : ∑ k ∈ IccZ N, (1 + |(k : ℝ)|) ^ 2 * ‖clarkeExtCoeff c k‖ ^ 2 ≤
      ∑ k : ClarkeGalerkinModes N, (2 * Real.pi * (k.1 : ℝ)) ^ 2 * ‖c k‖ ^ 2 := by
    rw [← sum_modes_eq_sum_Icc (N := N) (f :=
      fun k ↦ (1 + |(k : ℝ)|) ^ 2 * ‖clarkeExtCoeff c k‖ ^ 2)
      (by rw [clarkeExtCoeff_zero, norm_zero, zero_pow two_ne_zero, mul_zero])]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [clarkeExtCoeff, k.2, ↓reduceDIte]
    have hk_ge : (1 : ℝ) ≤ |(k.1 : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Finset.mem_erase.mp k.2).1
    exact mul_le_mul_of_nonneg_right (by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity)
        (show 1 + |(k.1 : ℝ)| ≤ 2 * Real.pi * |(k.1 : ℝ)| by nlinarith [Real.two_le_pi]) 2)
      (sq_nonneg _)
  rw [hpars] at hint_le; rw [clarkeGalerkinDual, div_mul_eq_mul_div, le_div_iff₀' hα₁]; nlinarith

private lemma continuous_galerkinQuad {n N : ℕ} : Continuous (clarkeGalerkinQuad (n := n) (N :=
    N)) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (((continuous_apply k).norm).pow 2)

private lemma continuous_galerkinDual {n N : ℕ} (G : SmoothConvexGauge n) :
    Continuous (clarkeGalerkinDual G (N := N)) := by
  have hunc : Continuous (uncurry fun (c : ClarkeGalerkinSpace n N) (t : ℝ) ↦
      complexGaugeHStar G (clarkeRotDerivLoop c t)) :=
    (continuous_complexGaugeHStar G).comp <| continuous_finsetSum _ fun k _ ↦
      continuous_const.fun_smul (((continuous_fourierExp k.1).comp continuous_snd).fun_smul
        ((continuous_apply k).comp continuous_fst))
  exact continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous' hunc 0 1)

private lemma hasDerivAt_galerkinQuad_line {n N : ℕ} (c v : ClarkeGalerkinSpace n N) :
    HasDerivAt (fun s : ℝ ↦ clarkeGalerkinQuad (c + s • v))
      (∑ k : ClarkeGalerkinModes N, (2 * Real.pi * (k.1 : ℝ)) * realInnerC (c k) (v k)) 0 := by
  rw [show (fun s : ℝ ↦ clarkeGalerkinQuad (c + s • v)) =
    fun s ↦ ∑ k : ClarkeGalerkinModes N, Real.pi * (k.1 : ℝ) *
      (‖c k‖ ^ 2 + 2 * s * realInnerC (c k) (v k) + s ^ 2 * ‖v k‖ ^ 2) from funext fun s ↦
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Pi.add_apply, Pi.smul_apply, norm_sq_add_realInnerC,
        realInnerC_real_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have h1 := ((hasDerivAt_const (0 : ℝ) (‖c k‖ ^ 2)).fun_add
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (realInnerC (c k) (v k)))).fun_add
    ((by simpa [sq] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ)) :
      HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0).mul_const (‖v k‖ ^ 2))
  exact (h1.const_mul (Real.pi * (k.1 : ℝ))).congr_deriv (by simp; ring)

private lemma hasDerivAt_galerkinDual_line {n N : ℕ} (G : SmoothConvexGauge n)
    (c v : ClarkeGalerkinSpace n N) :
    HasDerivAt (fun s : ℝ ↦ clarkeGalerkinDual G (c + s • v))
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        realInnerC (complexGradHStar G (clarkeRotDerivLoop c t)) (clarkeRotDerivLoop v t)) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let B : ℝ := (1 / 2 : ℝ) * G.strongConvexConst⁻¹ * ∫ t in (0 : ℝ)..1, ‖clarkeRotDerivLoop v t‖ ^ 2
  have hB : 0 ≤ B := mul_nonneg (by positivity [G.strongConvexConst_pos])
    (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (B + 1) by positivity)] with s hs
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hs
  have hc1 : Continuous (fun t ↦ complexGaugeHStar G (clarkeRotDerivLoop c t +
    s • clarkeRotDerivLoop v t)) :=
    (continuous_complexGaugeHStar G).comp
      ((continuous_clarkeRotDerivLoop c).add
        (continuous_const.fun_smul (continuous_clarkeRotDerivLoop v)))
  have hc2 : Continuous (fun t ↦ complexGaugeHStar G (clarkeRotDerivLoop c t)) :=
    (continuous_complexGaugeHStar G).comp (continuous_clarkeRotDerivLoop c)
  have hc3 : Continuous (fun t ↦
      s * realInnerC (complexGradHStar G (clarkeRotDerivLoop c t)) (clarkeRotDerivLoop v t)) :=
    continuous_const.mul (cont_inner
      ((continuous_complexGradHStar G).comp (continuous_clarkeRotDerivLoop c))
      (continuous_clarkeRotDerivLoop v))
  have hadd (t : ℝ) : clarkeRotDerivLoop (c + s • v) t =
    clarkeRotDerivLoop c t + s • clarkeRotDerivLoop v t := by
    rw [show clarkeRotDerivLoop (c + s • v) t =
      clarkeRotDerivLoop c t + clarkeRotDerivLoop (s • v) t by
      simp only [clarkeRotDerivLoop, Pi.add_apply, smul_add, Finset.sum_add_distrib],
        rotDerivLoop_smul]
  have hrem : clarkeGalerkinDual G (c +
    s • v) - clarkeGalerkinDual G c - s * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        realInnerC (complexGradHStar G (clarkeRotDerivLoop c t)) (clarkeRotDerivLoop v t)) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (complexGaugeHStar G (clarkeRotDerivLoop c t +
        s • clarkeRotDerivLoop v t) -
        complexGaugeHStar G (clarkeRotDerivLoop c t) -
          s * realInnerC (complexGradHStar G (clarkeRotDerivLoop c t)) (clarkeRotDerivLoop v t))
            := by
    simp only [clarkeGalerkinDual, hadd]
    rw [int_sub (f :=
      fun t ↦ complexGaugeHStar G (clarkeRotDerivLoop c t +
        s • clarkeRotDerivLoop v t) - complexGaugeHStar G (clarkeRotDerivLoop c t))
      (hc1.sub hc2) hc3, int_sub hc1 hc2, integral_const_mul]; ring
  have hlo : 0 ≤
    ∫ t in (0 : ℝ)..1, (complexGaugeHStar G (clarkeRotDerivLoop c t +
      s • clarkeRotDerivLoop v t) - complexGaugeHStar G (clarkeRotDerivLoop c t) -
      s * realInnerC (complexGradHStar G (clarkeRotDerivLoop c t)) (clarkeRotDerivLoop v t)) :=
        integral_nonneg zero_le_one fun t _ ↦ by
    simpa [realInnerC_real_smul_right] using
      (HStarC_taylor_bounds G (clarkeRotDerivLoop c t) (s • clarkeRotDerivLoop v t)).1
  have hhi := int_mono (f :=
    fun t ↦ complexGaugeHStar G (clarkeRotDerivLoop c t +
      s • clarkeRotDerivLoop v t) - complexGaugeHStar G (clarkeRotDerivLoop c t) -
      s * realInnerC (complexGradHStar G (clarkeRotDerivLoop c t)) (clarkeRotDerivLoop v t))
    (g := fun t ↦ (G.strongConvexConst⁻¹ * s ^ 2) * ‖clarkeRotDerivLoop v t‖ ^ 2)
    ((hc1.sub hc2).sub hc3)
      (continuous_const.mul ((continuous_clarkeRotDerivLoop v).norm.pow 2)) fun t _ ↦ by
      have hb := (HStarC_taylor_bounds G (clarkeRotDerivLoop c t) (s • clarkeRotDerivLoop v t)).2
      rw [realInnerC_real_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb; linarith
  rw [integral_const_mul] at hhi
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs]
  rw [hrem, abs_of_nonneg (mul_nonneg (by norm_num) hlo)]
  have : (1 / 2 : ℝ) * ((G.strongConvexConst⁻¹ * s ^ 2) * ∫ t in (0 : ℝ)..1,
    ‖clarkeRotDerivLoop v t‖ ^ 2) =
      B * |s| ^ 2 := by dsimp [B]; rw [sq_abs]; ring
  nlinarith [abs_nonneg s]

/-- Existence and Euler--Lagrange equations of a finite-dimensional Clarke--Galerkin minimizer. -/
lemma exists_clarkeGalerkin_minimizer {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ cMin : ClarkeGalerkinSpace n N, clarkeGalerkinQuad cMin = 1 ∧
      (∀ c : ClarkeGalerkinSpace n N, clarkeGalerkinQuad c = 1 →
        clarkeGalerkinDual G cMin ≤ clarkeGalerkinDual G c) ∧
      (∀ k : ClarkeGalerkinModes N, ∫ t in (0 : ℝ)..1,
        fourierExp (-k.1) t • complexGradHStar G (clarkeRotDerivLoop cMin t) =
        (2 * clarkeGalerkinDual G cMin) • cMin k) := by
  have h1_mem : (1 : ℤ) ∈ (IccZ N).erase 0 := by rw [Finset.mem_erase, Finset.mem_Icc]; omega
  let c₀ : ClarkeGalerkinSpace n N := fun k ↦ if k.1 = 1 then (Real.sqrt Real.pi)⁻¹ •
      EuclideanSpace.single 0 (1 : ℂ) else 0
  have hc₀_quad : clarkeGalerkinQuad c₀ = 1 := by
    rw [clarkeGalerkinQuad, Finset.sum_eq_single (⟨1, h1_mem⟩ : ClarkeGalerkinModes N)
      (fun k _ hk ↦ by simp [c₀, show k.1 ≠ 1 from fun h ↦ hk (Subtype.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [c₀, ↓reduceIte, Int.cast_one, mul_one, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    simp [inv_pow, Real.sq_sqrt Real.pi_pos.le]
  let M : ℝ := clarkeGalerkinDual G c₀
  obtain ⟨α₁, hα₁, hquad⟩ := exists_complexGaugeHStar_lower_bound G
  have hS_comp : IsCompact { c : ClarkeGalerkinSpace n N | clarkeGalerkinQuad c = 1 ∧
    clarkeGalerkinDual G c ≤ M } :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq continuous_galerkinQuad continuous_const).inter
        (isClosed_le (continuous_galerkinDual G) continuous_const))
      (Metric.isBounded_iff_subset_closedBall (0 : ClarkeGalerkinSpace n N) |>.mpr
        ⟨Real.sqrt ((2 / α₁) * max M 0), fun c hc ↦ by
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro k
          have hle := (Finset.single_le_sum (f := fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ 2 *
            ‖clarkeExtCoeff c l‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.erase_subset _ _ k.2)).trans
              (h1_bound_of_clarkeGalerkinDual G hα₁ hquad c)
          simp only [clarkeExtCoeff, k.2, ↓reduceDIte] at hle
          have : (1 : ℝ) ≤ (1 + |(k.1 : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k.1 : ℝ)]
          exact Real.le_sqrt_of_sq_le (by
            nlinarith [sq_nonneg ‖c k‖, hc.2, le_max_left M 0, div_pos zero_lt_two hα₁])⟩)
  obtain ⟨cMin, hcMin_S, hcMin_min⟩ :=
    hS_comp.exists_isMinOn ⟨c₀, hc₀_quad, le_rfl⟩ (continuous_galerkinDual G).continuousOn
  have hcMin_all (c : ClarkeGalerkinSpace n N) (hc : clarkeGalerkinQuad c =
    1) : clarkeGalerkinDual G cMin ≤ clarkeGalerkinDual G c :=
    if hM : clarkeGalerkinDual G c ≤ M then hcMin_min ⟨hc, hM⟩ else by linarith [hcMin_S.2]
  have hrayleigh (c : ClarkeGalerkinSpace n N) (hpos : 0 < clarkeGalerkinQuad c)
    : clarkeGalerkinDual G cMin ≤ clarkeGalerkinDual G c / clarkeGalerkinQuad c := by
    have hle := hcMin_all ((Real.sqrt (clarkeGalerkinQuad c))⁻¹ • c) (by
      rw [galerkinQuad_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne'])
    rwa [galerkinDual_smul G (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_eq_div] at hle
  refine ⟨cMin, hcMin_S.1, hcMin_all, fun k ↦
    realInnerCLM_injective (ContinuousLinearMap.ext fun w ↦ ?_)⟩
  let v : ClarkeGalerkinSpace n N := Pi.single k w
  let Q : ℝ → ℝ := fun s ↦ clarkeGalerkinDual G (cMin + s • v) / clarkeGalerkinQuad (cMin + s • v)
  have hQ_min : IsLocalMin Q 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_galerkinQuad.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).mem_nhds
        (by simp [hcMin_S.1] : 0 < clarkeGalerkinQuad (cMin + (0 : ℝ) • v))] with s hs
    simpa [Q, hcMin_S.1] using hrayleigh (cMin + s • v) hs
  have hQ_deriv : HasDerivAt Q (((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      realInnerC (complexGradHStar G (clarkeRotDerivLoop cMin t)) (clarkeRotDerivLoop v t)) -
        clarkeGalerkinDual G cMin *
        (∑ l : ClarkeGalerkinModes N,
          (2 * Real.pi * (l.1 : ℝ)) * realInnerC (cMin l) (v l))) 0 := by
    simpa [Q, hcMin_S.1] using (hasDerivAt_galerkinDual_line G cMin v).fun_div
      (hasDerivAt_galerkinQuad_line cMin v) (by simp [hcMin_S.1])
  have hcrit := sub_eq_zero.mp (hQ_min.hasDerivAt_eq_zero hQ_deriv)
  have hrot_v (t : ℝ) : clarkeRotDerivLoop v t =
    (2 * Real.pi * (k.1 : ℝ)) • (fourierExp k.1 t • w) := by
    rw [clarkeRotDerivLoop, Finset.sum_eq_single k (fun l _ hlk ↦ by simp [v,
      Pi.single_eq_of_ne hlk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]; simp [v]
  have hlhs : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    realInnerC (complexGradHStar G (clarkeRotDerivLoop cMin t)) (clarkeRotDerivLoop v t) =
      (Real.pi * (k.1 : ℝ)) * realInnerC
        (∫ t in (0 : ℝ)..1,
          fourierExp (-k.1) t • complexGradHStar G (clarkeRotDerivLoop cMin t)) w := by
    rw [integral_congr fun t _ ↦ show realInnerC (complexGradHStar G (clarkeRotDerivLoop cMin t))
      (clarkeRotDerivLoop v t) =
          (2 * Real.pi * (k.1 : ℝ)) * realInnerC w
            (fourierExp (-k.1) t • complexGradHStar G (clarkeRotDerivLoop cMin t))
          by rw [hrot_v, realInnerC_real_smul_right, realInnerC_smul_unit, star_fourierExp,
            realInnerC_comm],
      integral_const_mul, int_inner_left w
        (f := fun t ↦ fourierExp (-k.1) t • complexGradHStar G (clarkeRotDerivLoop cMin t))
        (cont_fe (-k.1)
          ((continuous_complexGradHStar G).comp (continuous_clarkeRotDerivLoop cMin))),
            realInnerC_comm]; ring
  have hrhs : ∑ l : ClarkeGalerkinModes N, (2 * Real.pi * (l.1 : ℝ)) * realInnerC (cMin l) (v l) =
      (2 * Real.pi * (k.1 : ℝ)) * realInnerC (cMin k) w := by
    rw [Finset.sum_eq_single k
      (fun l _ hlk ↦ by simp [v, Pi.single_eq_of_ne hlk, realInnerC_zero_right])
      (fun h ↦ absurd (Finset.mem_univ k) h)]; simp [v]
  rw [hlhs, hrhs] at hcrit; rw [realInnerCLM_apply, realInnerCLM_apply, realInnerC_real_smul_left]
  exact mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero
    (Int.cast_ne_zero.mpr (Finset.mem_erase.mp k.2).1)) (by linarith)

private lemma deriv_periodic_of_periodic {n : ℕ} {γ : ℝ → Phase n} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) : Function.Periodic (deriv γ) 1 := fun t ↦ by
  have h1 := (((hγ.differentiable (by simp)) (1 + t)).hasDerivAt).comp_const_add 1 t
  rw [show (fun u ↦ γ (1 + u)) = γ from funext fun u ↦ by rw [add_comm]; exact hper u,
    add_comm] at h1
  exact h1.deriv.symm

private lemma reparametrize_clarkeLoop {n : ℕ} (G : SmoothConvexGauge n)
    {γ : ℝ → Phase n} (hγ : IsClarkeLoop γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ' : ℝ → Phase n, IsClarkeLoop γ' ∧
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv γ' t).2, -(deriv γ' t).1) ≤
        (1 / 4 : ℝ) * ((∫ t in (0 : ℝ)..1,
          symplecticSupportFun G.K ((deriv γ t).2, -(deriv γ t).1)) + δ) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ symplecticSupportFun G.K ((deriv γ t).2, -(deriv γ t).1) + δ
  have hderiv_cont : Continuous (deriv γ) := hγ.contDiff.continuous_deriv le_rfl
  have hf_cont : Continuous f := ((continuous_symplecticSupportFun G.nonempty_K G.isBounded_K).comp
    ((continuous_snd.comp hderiv_cont).prodMk ((continuous_fst.comp hderiv_cont).neg))).add
    continuous_const
  have hf_per : Function.Periodic f 1 := fun t ↦ by
    simp [f, deriv_periodic_of_periodic hγ.contDiff hγ.periodic t]
  have hf_ge (t : ℝ) : δ ≤ f t := by
    have : 0 ≤ symplecticSupportFun G.K ((deriv γ t).2, -(deriv γ t).1) := by
      simpa using symplecticInner_le_symplecticSupportFun G.isBounded_K G.zero_mem_K _
    dsimp [f]; linarith
  let L : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hL_eq : L = (∫ t in (0 : ℝ)..1, symplecticSupportFun G.K ((deriv γ t).2, -(deriv γ t).1)) +
      δ := by
    dsimp [L, f]; rw [integral_add
      (intervalIntegrable_symplecticSupportFun_rot G.nonempty_K G.isBounded_K hγ.contDiff)
      (continuous_const.intervalIntegrable 0 1), integral_const]; simp
  have hL_pos : 0 < L := lt_of_lt_of_le hδ <| by
    simpa using int_mono continuous_const hf_cont fun t _ ↦ hf_ge t
  let s : ℝ → ℝ := fun t ↦ L⁻¹ * ∫ u in (0 : ℝ)..t, f u
  have hs_deriv (t : ℝ) : HasDerivAt s (L⁻¹ * f t) t :=
    (integral_hasDerivAt_right (hf_cont.intervalIntegrable (μ := volume) 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_mul L⁻¹
  have hs_mono : StrictMono s := strictMono_of_deriv_pos fun t ↦ by
    rw [(hs_deriv t).deriv]; exact mul_pos (inv_pos.mpr hL_pos) (hδ.trans_le (hf_ge t))
  have hs_0 : s 0 = 0 := by simp [s]
  have hs_add1 (t : ℝ) : s (t + 1) = s t + 1 := by
    change L⁻¹ * ∫ u in (0 : ℝ)..(t + 1), f u = L⁻¹ * (∫ u in (0 : ℝ)..t, f u) + 1
    rw [← integral_add_adjacent_intervals (hf_cont.intervalIntegrable (μ := volume) 0 t)
        (hf_cont.intervalIntegrable (μ := volume) t (t + 1)),
      show ∫ u in t..(t + 1), f u = L by simpa [L] using hf_per.intervalIntegral_add_eq t 0,
      mul_add, inv_mul_cancel₀ hL_pos.ne']
  have hs_int (m : ℤ) : s (m : ℝ) = m := by
    induction m with
    | zero => simp [hs_0]
    | succ k ih => simp only [Int.cast_add, Int.cast_one] at ih ⊢; rw [hs_add1, ih]
    | pred k ih =>
      have h1 := hs_add1 ((-(k : ℝ)) - 1); rw [sub_add_cancel] at h1
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢; linarith
  have hs_surj : Surjective s := fun y ↦ by
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (a := ((⌊y⌋ : ℤ) : ℝ)) (b := ((⌊y⌋ + 1 : ℤ) : ℝ))
      (by push_cast; linarith) (continuous_iff_continuousAt.mpr fun t ↦
        (hs_deriv t).continuousAt).continuousOn (by
        rw [hs_int, hs_int]; push_cast; exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩)
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := hs_mono.orderIsoOfSurjective s hs_surj
  let τ : ℝ → ℝ := e.symm
  have hτ_cont : Continuous τ := e.symm.toHomeomorph.continuous
  have hsτ (u : ℝ) : s (τ u) = u := e.apply_symm_apply u
  have hτ_0 : τ 0 = 0 := hs_mono.injective (by rw [hsτ, hs_0])
  have hτ_1 : τ 1 = 1 := hs_mono.injective (by rw [hsτ]; simpa [hs_0] using (hs_add1 0).symm)
  have hτ_add1 (u : ℝ) : τ (u + 1) = τ u + 1 := hs_mono.injective (by rw [hsτ, hs_add1, hsτ])
  have hτ_deriv (u : ℝ) : HasDerivAt τ (L / f (τ u)) u :=
    (HasDerivAt.of_local_left_inverse hτ_cont.continuousAt (hs_deriv (τ u))
      (mul_pos (inv_pos.mpr hL_pos) (hδ.trans_le (hf_ge (τ u)))).ne'
      (Eventually.of_forall hsτ)).congr_deriv (by rw [mul_inv, inv_inv, div_eq_mul_inv])
  let γ' : ℝ → Phase n := fun u ↦ γ (τ u)
  have hγ'_deriv (u : ℝ) : HasDerivAt γ' ((L / f (τ u)) • deriv γ (τ u)) u :=
    ((hγ.contDiff.differentiable (by simp)) (τ u)).hasDerivAt.scomp u (hτ_deriv u)
  have hγ'_c1 : ContDiff ℝ 1 γ' := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hγ'_deriv u).differentiableAt,
    by rw [show deriv γ' = _ from funext fun u ↦ (hγ'_deriv u).deriv]
       exact (continuous_const.div (hf_cont.comp hτ_cont) fun u ↦
         (hδ.trans_le (hf_ge (τ u))).ne').fun_smul (hderiv_cont.comp hτ_cont)⟩
  have hγ'_act : symplecticLoopAction γ' = 1 := by
    have hcov := integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1) (f := τ)
      (f' := fun u ↦ L / f (τ u))
      (g := fun t ↦ stdSymplecticForm (γ t) (deriv γ t)) (fun u _ ↦ hτ_deriv u)
      (continuous_const.div (hf_cont.comp hτ_cont) fun u ↦
        (hδ.trans_le (hf_ge (τ u))).ne').continuousOn
      (continuous_stdSymplecticForm_deriv hγ.contDiff)
    rw [hτ_0, hτ_1] at hcov
    rw [symplecticLoopAction_def,
      integral_congr fun u _ ↦ show stdSymplecticForm (γ' u) (deriv γ' u) =
        stdSymplecticForm (γ (τ u)) (deriv γ (τ u)) * (L / f (τ u)) by
      rw [(hγ'_deriv u).deriv, stdSymplecticForm_eq_symplecticInner,
        stdSymplecticForm_eq_symplecticInner, rotPhase_smul, symplecticInner_smul_right]; ring,
      show ∫ u in (0 : ℝ)..1, stdSymplecticForm (γ (τ u)) (deriv γ (τ u)) * (L / f (τ u)) =
        ∫ t in (0 : ℝ)..1, stdSymplecticForm (γ t) (deriv γ t) from hcov,
      ← symplecticLoopAction_def, hγ.action_eq_one]
  refine ⟨γ', ⟨hγ'_c1, fun u ↦ by dsimp [γ']; rw [hτ_add1 u]; exact hγ.periodic (τ u), hγ'_act⟩, ?_⟩
  have hcont_hs : Continuous (fun u ↦ G.HStar ((deriv γ' u).2, -(deriv γ' u).1)) := by
    rw [show (fun u ↦ G.HStar ((deriv γ' u).2, -(deriv γ' u).1)) =
        fun u ↦ complexGaugeHStar G (phaseComplexEquiv n ((deriv γ' u).2, -(deriv γ' u).1)) from
      funext fun u ↦ by dsimp [complexGaugeHStar]; rw [(phaseComplexEquiv n).symm_apply_apply] ]
    exact (continuous_complexGaugeHStar G).comp ((phaseComplexEquiv n).continuous.comp
      ((continuous_snd.comp (hγ'_c1.continuous_deriv le_rfl)).prodMk
        ((continuous_fst.comp (hγ'_c1.continuous_deriv le_rfl)).neg)))
  have hm := int_mono hcont_hs (continuous_const (y := (1 / 2 : ℝ) * L ^ 2)) fun u _ ↦ by
    have hpos_c : 0 ≤ L / f (τ u) := div_nonneg hL_pos.le (hδ.trans_le (hf_ge (τ u))).le
    rw [(hγ'_deriv u).deriv, G.HStar_apply, rotPhase_smul,
      symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K hpos_c]
    have hh_nn : 0 ≤ symplecticSupportFun G.K ((deriv γ (τ u)).2, -(deriv γ (τ u)).1) := by
      simpa using symplecticInner_le_symplecticSupportFun G.isBounded_K G.zero_mem_K _
    have hle_L : (L / f (τ u)) *
        symplecticSupportFun G.K ((deriv γ (τ u)).2, -(deriv γ (τ u)).1) ≤ L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (hδ.trans_le (hf_ge (τ u)))]; dsimp [f]; nlinarith
    linarith [pow_le_pow_left₀ (mul_nonneg hpos_c hh_nn) hle_L 2]
  simp only [integral_const, sub_zero, smul_eq_mul, one_mul] at hm; rw [← hL_eq]; linarith

/-- Approximation of $c_{\mathrm{EHZ}}(K)$ from above by unit-action Galerkin loops. -/
lemma exists_clarkeGalerkin_near_ehzCapacity {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ClarkeGalerkinSpace n N), 1 ≤ N ∧ clarkeGalerkinQuad c = 1 ∧
      clarkeGalerkinDual G c < (ehzCapacity G.K).toReal + ε := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcap := ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G
  have hcK_pos : 0 < cK := ENNReal.toReal_pos hcap.1.ne' hcap.2
  have hlt_inf : ehzCapacity G.K < ENNReal.ofReal (cK + ε / 4) := by
    rw [← ENNReal.ofReal_toReal hcap.2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  rw [ehzCapacity_eq_iInf G.nonempty_K G.isBounded_K, iInf_lt_iff] at hlt_inf
  obtain ⟨γ₀, hlt_inf⟩ := hlt_inf; rw [iInf_lt_iff] at hlt_inf; obtain ⟨hγ₀, hγ₀_lt⟩ := hlt_inf
  set I₀ : ℝ := ∫ t in (0 : ℝ)..1, symplecticSupportFun G.K ((deriv γ₀ t).2, -(deriv γ₀ t).1)
  have hval₀ : (1 / 4 : ℝ) * I₀ ^ 2 < cK + ε / 4 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hγ₀_lt
  have hI₀_nn := integral_symplecticSupportFun_deriv_nonneg G.nonempty_K G.isBounded_K
    hγ₀.contDiff hγ₀.periodic
  let δ : ℝ := min 1 (ε / (4 * (2 * I₀ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨γ, hγ, hγ_dual⟩ := reparametrize_clarkeLoop G hγ₀ hδ_pos
  have hγ_lt : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv γ t).2, -(deriv γ t).1) <
      cK + ε / 2 := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ * (2 * I₀ + 1) ≤ ε / 4 := by
      have := (le_div_iff₀ (show 0 < 4 * (2 * I₀ + 1) by positivity)).mp
        (min_le_right 1 (ε / (4 * (2 * I₀ + 1)))); linarith
    change _ ≤ (1 / 4 : ℝ) * (I₀ + δ) ^ 2 at hγ_dual; nlinarith
  let x : ℝ → CSpace n := fun t ↦ phaseComplexEquiv n (γ t)
  let y : ℝ → CSpace n := fun t ↦ phaseComplexEquiv n (deriv γ t)
  have hx_deriv (t : ℝ) : HasDerivAt x (y t) t :=
    (phaseComplexEquiv n).hasFDerivAt.comp_hasDerivAt t
      ((hγ.contDiff.differentiable (by simp)) t).hasDerivAt
  have hx_cont : Continuous x := (phaseComplexEquiv n).continuous.comp hγ.contDiff.continuous
  have hy_cont : Continuous y :=
    (phaseComplexEquiv n).continuous.comp (hγ.contDiff.continuous_deriv le_rfl)
  have hy_per : Function.Periodic y 1 := fun t ↦ by
    simp [y, deriv_periodic_of_periodic hγ.contDiff hγ.periodic t]
  have hy_int0 : ∫ t in (0 : ℝ)..1, y t = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hx_deriv t) (hy_cont.intervalIntegrable 0 1),
      show x 1 = x 0 by simpa [x] using congrArg (phaseComplexEquiv n) (hγ.periodic 0), sub_self]
  let w : ℝ → CSpace n := fun t ↦ -(Complex.I • y t)
  have hw_cont : Continuous w := (continuous_const.fun_smul hy_cont).neg
  let J₀ : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, complexGaugeHStar G (w t)
  have hJ₀_lt : J₀ < cK + ε / 2 := by
    have : J₀ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv γ t).2, -(deriv γ t).1) :=
      congrArg ((1 / 2 : ℝ) * ·) <| integral_congr fun t _ ↦ by
        dsimp [complexGaugeHStar, w, y]; rw [← toComplexEquiv_rot,
          (phaseComplexEquiv n).symm_apply_apply]
    linarith
  have hstep (m : ℕ) : ∃ (N : ℕ) (c : ClarkeGalerkinSpace n N), 1 ≤ N ∧
      ∀ t : ℝ, ‖Complex.I • clarkeRotDerivLoop c t - y t‖ < ((m : ℝ) + 1)⁻¹ := by
    obtain ⟨M, a, ha⟩ := exists_trigPoly_approx hy_cont hy_per (show 0 < ((m : ℝ) + 1)⁻¹ / 2 by
      positivity)
    let N : ℕ := max M 1
    let d : ℤ → CSpace n := fun k ↦ if k ∈ IccZ M then a k else 0
    let c : ClarkeGalerkinSpace n N := fun k ↦ (2 * Real.pi * Complex.I * (k.1 : ℂ))⁻¹ • d k.1
    refine ⟨N, c, le_max_right M 1, fun t ↦ ?_⟩
    have hq_eq : ∑ k ∈ IccZ M, fourierExp k t • a k = d 0 + Complex.I • clarkeRotDerivLoop c t := by
      have hrot : Complex.I • clarkeRotDerivLoop c t =
        ∑ k : ClarkeGalerkinModes N, fourierExp k.1 t • d k.1 := by
        rw [clarkeRotDerivLoop, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_ne : (2 * Real.pi * Complex.I * (k.1 : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, (Finset.mem_erase.mp k.2).1]
        dsimp [c]; rw [← Complex.coe_smul (2 * Real.pi * (k.1 : ℝ)), smul_smul, smul_smul,
          smul_smul]; congr 1
        rw [show Complex.I * ↑(2 * Real.pi * (k.1 : ℝ)) * fourierExp k.1 t *
            (2 * Real.pi * Complex.I * (k.1 : ℂ))⁻¹ = fourierExp k.1 t *
              ((2 * Real.pi * Complex.I * (k.1 : ℂ)) * (2 * Real.pi * Complex.I * (k.1 : ℂ))⁻¹)
            by push_cast; ring, mul_inv_cancel₀ hk_ne, mul_one]
      have hsub : IccZ M ⊆ IccZ N := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk ⊢; have := le_max_left M 1; omega
      have h0N : (0 : ℤ) ∈ IccZ N := by rw [Finset.mem_Icc]; omega
      rw [hrot, ← Finset.sum_congr rfl (fun k hk ↦ show fourierExp k t • d k = fourierExp k t • a k
            by simp only [d, hk, ↓reduceIte]),
        Finset.sum_subset hsub (fun k _ hk ↦ by simp only [d, hk, ↓reduceIte, smul_zero]),
        ← Finset.add_sum_erase _ _ h0N, fourierExp_zero_freq, one_smul,
        ← Finset.sum_coe_sort ((IccZ N).erase 0)]
    have hd0_le : ‖d 0‖ ≤ ((m : ℝ) + 1)⁻¹ / 2 := by
      have h0M : (0 : ℤ) ∈ IccZ M := by rw [Finset.mem_Icc]; omega
      have hd0_int : ∫ s in (0 : ℝ)..1, ((∑ k ∈ IccZ M, fourierExp k s • a k) - y s) = d 0 := by
        rw [int_sub (continuous_finsetSum _ fun k _ ↦ cont_fe k continuous_const) hy_cont,
          hy_int0, sub_zero]
        simpa [d, h0M] using int_fe_poly M a h0M
      rw [← hd0_int]; simpa using norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ((m : ℝ) + 1)⁻¹ / 2) fun s _ ↦ (ha s).le
    rw [show Complex.I • clarkeRotDerivLoop c t - y t =
      ((∑ k ∈ IccZ M, fourierExp k t • a k) - y t) - d 0 by rw [hq_eq]; abel]
    exact (norm_sub_le _ _).trans_lt (by linarith [ha t, hd0_le])
  choose Ns cs hNs hcs using hstep
  have hinv (η : ℝ) (hη : 0 < η) : ∃ M : ℕ, ∀ m ≥ M, ((m : ℝ) + 1)⁻¹ < η := by
    obtain ⟨M, hM⟩ := exists_nat_gt η⁻¹; exact ⟨M, fun m hm ↦ by
      rw [inv_lt_comm₀ (by positivity) hη]
      exact hM.trans_le (by exact_mod_cast (by omega : M ≤ m + 1))⟩
  have hunif_w (η : ℝ) (hη : 0 < η) : ∃ M : ℕ, ∀ m ≥ M, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖clarkeRotDerivLoop (cs m) t - w t‖ < η := by
    obtain ⟨M, hM⟩ := hinv η hη; refine ⟨M, fun m hm t _ ↦ ?_⟩
    rw [show clarkeRotDerivLoop (cs m) t - w t =
      -(Complex.I • (Complex.I • clarkeRotDerivLoop (cs m) t - y t)) by
      dsimp [w]; rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub, sub_neg_eq_add]
      abel, norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact (hcs m t).trans (hM m hm)
  have hunif_x (η : ℝ) (hη : 0 < η) : ∃ M : ℕ, ∀ m ≥ M, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(clarkeTrigLoop (cs m) t - clarkeTrigLoop (cs m) 0) - (x t - x 0)‖ < η := by
    obtain ⟨M, hM⟩ := hinv η hη; refine ⟨M, fun m hm t ⟨ht0, ht1⟩ ↦ ?_⟩
    rw [show (clarkeTrigLoop (cs m) t - clarkeTrigLoop (cs m) 0) - (x t - x 0) =
        ∫ s in (0 : ℝ)..t, (Complex.I • clarkeRotDerivLoop (cs m) s - y s) by
      rw [integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hasDerivAt_clarkeTrigLoop (cs m) s).fun_sub (hx_deriv s))
        (((continuous_const.fun_smul (continuous_clarkeRotDerivLoop (cs m))).sub
          hy_cont).intervalIntegrable (μ := volume) 0 t)]; abel]
    have hle := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := ((m : ℝ) + 1)⁻¹) fun s _ ↦ (hcs m s).le
    rw [sub_zero, abs_of_nonneg ht0] at hle
    exact (hle.trans (mul_le_of_le_one_right (by positivity) ht1)).trans_lt (hM m hm)
  have htend_dual : Tendsto (fun m ↦ clarkeGalerkinDual G (cs m)) atTop (𝓝 J₀) :=
    (tendsto_integral_of_unif_comp (fun m ↦ continuous_clarkeRotDerivLoop (cs m)) hw_cont
      (continuous_complexGaugeHStar G) hunif_w).const_mul (1 / 2 : ℝ)
  have htend_quad : Tendsto (fun m ↦ clarkeGalerkinQuad (cs m)) atTop (𝓝 1) := by
    have hact1 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, realInnerC (x t - x 0) (w t) = 1 := by
      have hw0 : ∫ t in (0 : ℝ)..1, w t = 0 := by
        dsimp [w]; rw [integral_neg, integral_smul, hy_int0, smul_zero, neg_zero]
      simp_rw [realInnerC_sub_left]
      rw [int_sub (cont_inner hx_cont hw_cont) (cont_inner continuous_const hw_cont),
        int_inner_left _ hw_cont, hw0, realInnerC_zero_right, sub_zero,
        integral_congr fun t _ ↦ (symp_eq_inner _ _).symm, ← symplecticLoopAction_def,
        hγ.action_eq_one]
    have hq_eq (m : ℕ) : clarkeGalerkinQuad (cs m) = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        realInnerC (clarkeTrigLoop (cs m) t -
          clarkeTrigLoop (cs m) 0) (clarkeRotDerivLoop (cs m) t) := by
      simp_rw [realInnerC_sub_left]
      rw [int_sub (cont_inner (continuous_clarkeTrigLoop _) (continuous_clarkeRotDerivLoop _))
          (cont_inner continuous_const (continuous_clarkeRotDerivLoop _)),
            int_inner_left _ (continuous_clarkeRotDerivLoop _),
        integral_clarkeRotDerivLoop_eq_zero, realInnerC_zero_right, sub_zero,
          integral_realInnerC_clarkeTrigLoop_rotDerivLoop]; ring
    simpa only [hq_eq, hact1] using (tendsto_integral_of_unif_comp
      (u := fun m t ↦ (clarkeTrigLoop (cs m) t -
        clarkeTrigLoop (cs m) 0, clarkeRotDerivLoop (cs m) t))
      (uStar := fun t ↦ (x t - x 0, w t)) (g := fun p : CSpace n × CSpace n ↦ realInnerC p.1 p.2)
      (fun m ↦ ((continuous_clarkeTrigLoop _).sub continuous_const).prodMk
        (continuous_clarkeRotDerivLoop _))
      ((hx_cont.sub continuous_const).prodMk hw_cont)
      (cont_inner continuous_fst continuous_snd) fun η hη ↦ by
        obtain ⟨M1, hM1⟩ := hunif_x η hη; obtain ⟨M2, hM2⟩ := hunif_w η hη
        exact ⟨max M1 M2, fun m hm t ht ↦ by
          rw [Prod.norm_def]; exact max_lt (hM1 m (le_of_max_le_left hm) t ht)
            (hM2 m (le_of_max_le_right hm) t ht)⟩).const_mul (1 / 2 : ℝ)
  have htend_ratio :
      Tendsto (fun m ↦ clarkeGalerkinDual G (cs m) / clarkeGalerkinQuad (cs m)) atTop (𝓝 J₀) := by
    have h := htend_dual.div htend_quad one_ne_zero; rw [div_one] at h; exact h.congr fun _ ↦ rfl
  obtain ⟨m, hq_pos, hrat_lt⟩ := ((htend_quad.eventually (lt_mem_nhds zero_lt_one)).and
    (htend_ratio.eventually (gt_mem_nhds (show J₀ < cK + ε by linarith)))).exists
  let s : ℝ := (Real.sqrt (clarkeGalerkinQuad (cs m)))⁻¹
  refine ⟨Ns m, s • cs m, hNs m,
    by rw [galerkinQuad_smul, inv_pow, Real.sq_sqrt hq_pos.le, inv_mul_cancel₀ hq_pos.ne'],
    by rw [galerkinDual_smul G (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hq_pos.le, inv_mul_eq_div]; exact hrat_lt⟩


/-- Pointwise formula for `complexGaugeH`. -/
theorem complexGaugeH_apply {n : ℕ} (G : SmoothConvexGauge n)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexGaugeH G z = G.H ((phaseComplexEquiv n).symm z) := by rfl

/-- Pointwise formula for `complexGaugeHStar`. -/
theorem complexGaugeHStar_apply {n : ℕ} (G : SmoothConvexGauge n)
    (w : EuclideanSpace ℂ (Fin n)) :
    complexGaugeHStar G w = G.HStar ((phaseComplexEquiv n).symm w) := by rfl

/-- Pointwise formula for `complexGradH`. -/
theorem complexGradH_apply {n : ℕ} (G : SmoothConvexGauge n)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexGradH G z = phaseComplexEquiv n (G.gradH ((phaseComplexEquiv n).symm z)) := by rfl

/-- Pointwise formula for `complexGradHStar`. -/
theorem complexGradHStar_apply {n : ℕ} (G : SmoothConvexGauge n)
    (w : EuclideanSpace ℂ (Fin n)) :
    complexGradHStar G w =
      phaseComplexEquiv n (G.gradHStar ((phaseComplexEquiv n).symm w)) := by rfl

/-- Pointwise formula for `clarkeExtCoeff`. -/
theorem clarkeExtCoeff_apply {n N : ℕ} (c : ClarkeGalerkinSpace n N) (k : ℤ) :
    clarkeExtCoeff c k =
      if h : k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0 then c ⟨k, h⟩ else 0 := by rfl

/-- Evaluation formula for `clarkeGalerkinDual`. -/
theorem clarkeGalerkinDual_apply {n N : ℕ} (G : SmoothConvexGauge n)
    (c : ClarkeGalerkinSpace n N) :
    clarkeGalerkinDual G c =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, complexGaugeHStar G (clarkeRotDerivLoop c t) := by rfl

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
