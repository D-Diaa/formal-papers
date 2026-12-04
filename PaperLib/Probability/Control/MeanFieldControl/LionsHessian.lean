module

public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus
public import PaperLib.Probability.Control.MeanFieldControl.RichSampling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetry of the Lions Hessian and Quadratic Integral Functionals

This module establishes the second-order symmetry identities for Lions derivatives in
$\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ together with the negated quadratic expectation
functional:

1. **Symmetry of the Lions Hessian**: for any $f \in \mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ on
   a probability space supporting a $d$-rich sub-$\sigma$-algebra, the spatial Jacobian of the first
   Lions derivative is symmetric (`lions_dx_dmu_transpose_eq`) and the second Lions derivative
   satisfies variable-exchange transpose symmetry (`lions_dmu2_transpose_eq`), with the 1D
   specialization `lions_dmu2_swap_dim1`.
2. **Negated quadratic integral functional**: `wassersteinQuadratic` defines
   $Q_\varphi(\mu) = -(\int \varphi\,\mathrm{d}\mu)^2$, together with its definitional unfolding
   lemmas and nonpositivity (`wassersteinQuadratic_nonpos`). Explicit $\mathbb{C}^2$ and
   $C^{1,2}_{\mathrm{b,loc}}$ Lions regularity theorems and examples for `wassersteinIntegral` and
   `wassersteinQuadratic` live in the companion module
   `PaperLib.Probability.Control.MeanFieldControl.IntegralFunctional`.

## Main declarations

- `PaperLib.ProbabilityTheory.lions_dx_dmu_transpose_eq`,
  `PaperLib.ProbabilityTheory.lions_dmu2_transpose_eq`,
  `PaperLib.ProbabilityTheory.lions_dmu2_swap_dim1`: symmetry of $\partial_x \partial_\mu f$ and
  variable-exchange transpose symmetry of $\partial_\mu^2 f$ (with 1D specialization).
- `PaperLib.ProbabilityTheory.wassersteinQuadratic`,
  `PaperLib.ProbabilityTheory.wassersteinQuadratic_def`,
  `PaperLib.ProbabilityTheory.wassersteinQuadratic_apply`,
  `PaperLib.ProbabilityTheory.wassersteinQuadratic_nonpos`:
  negated quadratic integral functional on `TauCeti.WassersteinSpace 2 E`.

## References

- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I:
  Mean Field FBSDEs, Control, and Games*, Probability Theory and Stochastic Modelling 83,
  Springer, 2018 (doi:10.1007/978-3-319-58920-6).
- R. Buckdahn, J. Li, S. Peng, and C. Rainer, "Mean-field stochastic differential equations and
  associated PDEs," *The Annals of Probability* 45(2):824–878, 2017 (doi:10.1214/15-aop1076).
- R. Carmona and F. Delarue, "Forward-backward stochastic differential equations and controlled
  McKean–Vlasov dynamics," *The Annals of Probability* 43(5):2647–2700, 2015
  (doi:10.1214/14-aop946).
- J.-F. Chassagneux, D. Crisan, and F. Delarue, *A Probabilistic Approach to Classical Solutions of
  the Master Equation for Large Population Equilibria*, Memoirs of the AMS 1379, 2022
  (doi:10.1090/memo/1379).
- A. Bensoussan, J. Frehse, and P. Yam, *Mean Field Games and Mean Field Type Control Theory*,
  SpringerBriefs in Mathematics, Springer, 2013 (doi:10.1007/978-1-4614-8508-7).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "P₂(" d ")" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "M(" d ")" => Matrix (Fin d) (Fin d) ℝ

/-! ### Negated quadratic integral functional -/

section WassersteinQuadratic

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The negated squared expectation functional
$Q_\varphi(\mu) = -(\int_E \varphi(x)\,\mu(\mathrm{d}x))^2$ on `TauCeti.WassersteinSpace 2 E`. -/
@[expose] def wassersteinQuadratic (φ : E → ℝ) (μ : TauCeti.WassersteinSpace 2 E) : ℝ :=
  -(wassersteinIntegral μ φ) ^ 2

/-- Definitional unfolding of `wassersteinQuadratic`. -/
theorem wassersteinQuadratic_def (φ : E → ℝ) (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinQuadratic φ μ = -(wassersteinIntegral μ φ) ^ 2 := rfl

/-- Evaluation formula for `wassersteinQuadratic`. -/
theorem wassersteinQuadratic_apply (φ : E → ℝ) (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinQuadratic φ μ = -(wassersteinIntegral μ φ) ^ 2 := rfl

/-- The negated squared expectation functional `wassersteinQuadratic φ μ` is always nonpositive. -/
theorem wassersteinQuadratic_nonpos (φ : E → ℝ) (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinQuadratic φ μ ≤ 0 := by
  rw [wassersteinQuadratic_apply]
  exact neg_nonpos.2 (sq_nonneg _)

end WassersteinQuadratic

/-! ### Symmetry of second-order Lions derivatives -/

section HessianSymmetry

private lemma inner_toEuclideanLin_eq {d : ℕ} (A : M(d)) (u v : E(d)) :
    ⟪u, Matrix.toEuclideanLin A v⟫ = ∑ i : Fin d, ∑ j : Fin d, u i * A i j * v j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∑ j : Fin d, A i j * v j) * u i = ∑ j : Fin d, u i * A i j * v j
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_transpose {d : ℕ} (A : M(d)) (u v : E(d)) :
    ⟪u, Matrix.toEuclideanLin A.transpose v⟫ = ⟪v, Matrix.toEuclideanLin A u⟫ := by
  rw [inner_toEuclideanLin_eq, inner_toEuclideanLin_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

private lemma matrix_eq_of_forall_inner_toEuclideanLin_eq {d : ℕ} {A B : M(d)}
    (h : ∀ u v : E(d), ⟪u, Matrix.toEuclideanLin A v⟫ = ⟪u, Matrix.toEuclideanLin B v⟫) :
    A = B := by
  ext i j
  have hij := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [inner_toEuclideanLin_eq, PiLp.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
  exact hij

private lemma continuous_toEuclideanLin_inner {X : Type*} [TopologicalSpace X] {d : ℕ}
    {A : X → M(d)} (hA : Continuous A) {u v : X → E(d)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ ⟪u x, Matrix.toEuclideanLin (A x) (v x)⟫) := by
  simp_rw [inner_toEuclideanLin_eq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (((EuclideanSpace.proj i).continuous.comp hu).mul
    ((continuous_apply j).comp ((continuous_apply i).comp hA))).mul
    ((EuclideanSpace.proj j).continuous.comp hv)

private lemma aestronglyMeasurable_inner_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {A : Ω → M(d)} {u v : Ω → E(d)}
    (hA : ∀ i j : Fin d, AEStronglyMeasurable (fun ω ↦ A ω i j) P)
    (hu : AEStronglyMeasurable u P) (hv : AEStronglyMeasurable v P) :
    AEStronglyMeasurable (fun ω ↦ ⟪u ω, Matrix.toEuclideanLin (A ω) (v ω)⟫) P := by
  simp_rw [inner_toEuclideanLin_eq]
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
  exact ((((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hu).mul (hA i j)).mul
    ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hv))

private lemma exists_entry_bound_on_compact {X : Type*} [TopologicalSpace X] {d : ℕ}
    {K : Set X} (hK : IsCompact K) {A : X → M(d)} (hA : Continuous A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ i j : Fin d, |A x i j| ≤ C := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun _ _ i ↦ i.elim0⟩
  · have hbdd : ∀ p : Fin d × Fin d, ∃ B : ℝ, ∀ x ∈ K, |A x p.1 p.2| ≤ B := fun p ↦ by
      have hc : Continuous (fun x ↦ |A x p.1 p.2|) :=
        continuous_abs.comp ((continuous_apply p.2).comp ((continuous_apply p.1).comp hA))
      obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
      exact ⟨B, fun x hx ↦ hB ⟨x, hx, rfl⟩⟩
    choose B hB using hbdd
    let p₀ : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
    refine ⟨max 0 (Finset.univ.sup' ⟨p₀, Finset.mem_univ _⟩ B) + 1, by positivity, ?_⟩
    intro x hx i j
    have h1 : |A x i j| ≤ B (i, j) := hB (i, j) x hx
    have h2 : B (i, j) ≤ Finset.univ.sup' ⟨p₀, Finset.mem_univ _⟩ B :=
      Finset.le_sup' (f := B) (Finset.mem_univ (i, j))
    linarith [le_max_right 0 (Finset.univ.sup' ⟨p₀, Finset.mem_univ _⟩ B)]

private lemma abs_inner_toEuclideanLin_le {d : ℕ} {A : M(d)} {u v : E(d)} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hA : ∀ i j, |A i j| ≤ C) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |⟪u, Matrix.toEuclideanLin A v⟫| ≤ (d : ℝ) ^ 2 * (R * C * R) := by
  rw [inner_toEuclideanLin_eq]
  calc |∑ i : Fin d, ∑ j : Fin d, u i * A i j * v j|
      ≤ ∑ i : Fin d, |∑ j : Fin d, u i * A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |u i * A i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (R * C * R) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hui : |u i| ≤ R :=
          (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le u i).trans hu)
        have hvj : |v j| ≤ R :=
          (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le v j).trans hv)
        exact mul_le_mul (mul_le_mul hui (hA i j) (abs_nonneg _) hR) hvj (abs_nonneg _)
          (mul_nonneg hR hC)
    _ = (d : ℝ) ^ 2 * (R * C * R) := by simp [sq]; ring

private lemma eq_of_double_integral_symm_eq {F₁ F₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (Function.uncurry F₁) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    (hc₂ : ContinuousOn (Function.uncurry F₂) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    (hint : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, F₁ s t =
        ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, F₂ s t) :
    F₁ 0 0 = F₂ 0 0 := by
  by_contra hne
  set D : ℝ × ℝ → ℝ := fun p ↦ F₁ p.1 p.2 - F₂ p.1 p.2
  have hDcont : ContinuousOn D (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := hc₁.sub hc₂
  have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  set ε := |D (0, 0)| / 2
  have hε : 0 < ε := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  obtain ⟨η, hη, hnear⟩ := Metric.continuousOn_iff.1 hDcont (0, 0) h0mem ε hε
  set a := min (1 / 2 : ℝ) (η / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hη)
  have ha_lt_one : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ha_lt_η : a < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have huIcc : Set.uIcc 0 a ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le ha_pos.le]
    exact fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans ha_lt_one.le⟩
  have hsub : ∀ s ∈ Set.uIcc 0 a, ∀ t ∈ Set.uIcc 0 a, |D (s, t) - D (0, 0)| ≤ ε := by
    intro s hs t ht
    refine (hnear (s, t) ⟨huIcc hs, huIcc ht⟩ ?_).le
    rw [Set.uIcc_of_le ha_pos.le] at hs ht
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hs.1, abs_of_nonneg ht.1]
    exact max_lt (hs.2.trans_lt ha_lt_η) (ht.2.trans_lt ha_lt_η)
  have hcont_slice : ∀ G : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry G) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) →
      ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..a, G s t) (Set.uIcc 0 a) := by
    intro G hG s₀ hs₀
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).bddAbove_image
      (continuous_norm.comp_continuousOn hG)
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hG.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨huIcc hs, huIcc ht⟩).aestronglyMeasurable
        measurableSet_uIcc |>.mono_set Set.uIoc_subset_uIcc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact .of_forall fun t ht ↦
        hB ⟨(s, t), ⟨huIcc hs, huIcc (Set.uIoc_subset_uIcc ht)⟩, rfl⟩
    · exact .of_forall fun t ht ↦ (hG.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨huIcc hs, huIcc (Set.uIoc_subset_uIcc ht)⟩) s₀ hs₀
  have hint_zero : ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, D (s, t) = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, D (s, t) =
        ∫ s in (0 : ℝ)..a, ((∫ t in (0 : ℝ)..a, F₁ s t) - ∫ t in (0 : ℝ)..a, F₂ s t) :=
      intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_sub
        (hc₁.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨huIcc hs, huIcc ht⟩).intervalIntegrable
        (hc₂.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨huIcc hs, huIcc ht⟩).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_sub
      (hcont_slice F₁ hc₁).intervalIntegrable (hcont_slice F₂ hc₂).intervalIntegrable,
      hint a ⟨ha_pos, ha_lt_one⟩, sub_self]
  have hdiff_eq : -a ^ 2 * D (0, 0) =
      ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0)) := by
    have hcongr : ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0)) =
        ∫ s in (0 : ℝ)..a, ((∫ t in (0 : ℝ)..a, D (s, t)) - a * D (0, 0)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hiD : ContinuousOn (fun t ↦ D (s, t)) (Set.uIcc 0 a) :=
        hDcont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨huIcc hs, huIcc ht⟩
      rw [intervalIntegral.integral_sub hiD.intervalIntegrable intervalIntegrable_const]
      simp [intervalIntegral.integral_const]
    rw [hcongr, intervalIntegral.integral_sub
      (hcont_slice (fun s t ↦ D (s, t)) hDcont).intervalIntegrable intervalIntegrable_const,
      hint_zero, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hnorm_bound : |∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0))| ≤ a ^ 2 * ε := by
    have hinner : ∀ s ∈ Set.uIoc 0 a, |∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0))| ≤ a * ε := by
      intro s hs
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := ε)
        fun t ht ↦ by
          rw [Real.norm_eq_abs]
          exact hsub s (Set.uIoc_subset_uIcc hs) t (Set.uIoc_subset_uIcc ht)
      simpa [Real.norm_eq_abs, abs_of_pos ha_pos, mul_comm] using h1
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (C := a * ε) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hinner s hs
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha_pos] at houter
    linarith
  have habs_lhs : |-a ^ 2 * D (0, 0)| = 2 * a ^ 2 * ε := by
    rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ha_pos)]
    simp only [ε]; ring
  rw [← hdiff_eq, habs_lhs] at hnorm_bound
  linarith [mul_pos (sq_pos_of_pos ha_pos) hε]

/-- Pointwise 1D differentiation of `t ↦ ⟪df (law (θ₀ + t • ζ)) (x₀ + t • z), u⟫` along a line
in `Lp × E(d)`. -/
private lemma hasDerivAt_inner_df_line {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f)
    (θ₀ ζ : Lp (E(d)) 2 P) (x₀ z u : E(d)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ⟪df (wassersteinLawOfLp P (θ₀ + r • ζ)) (x₀ + r • z), u⟫)
      (⟪u, Matrix.toEuclideanLin (dxdf (wassersteinLawOfLp P (θ₀ + t • ζ)) (x₀ + t • z)) z⟫ +
        ∫ ω', ⟪u, Matrix.toEuclideanLin
          (d2f (wassersteinLawOfLp P (θ₀ + t • ζ)) (x₀ + t • z) ((θ₀ + t • ζ) ω')) (ζ ω')⟫ ∂P)
      t := by
  rcases hf with ⟨_, hfc1_coord, hdxdf, hcont_dxdf, _⟩
  set x_t := x₀ + t • z
  let ν : ℝ → P₂(d) := fun r ↦ wassersteinLawOfLp P (θ₀ + r • ζ)
  have hcont_ν : Continuous ν :=
    (continuous_wassersteinLawOfLp P).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hpart2 : HasDerivAt (fun r : ℝ ↦ ⟪df (ν r) x_t, u⟫)
      (∫ ω', ⟪u, Matrix.toEuclideanLin (d2f (ν t) x_t ((θ₀ + t • ζ) ω')) (ζ ω')⟫ ∂P) t := by
    have hsum : (fun r : ℝ ↦ ⟪df (ν r) x_t, u⟫) = fun r ↦ ∑ i : Fin d, u i * df (ν r) x_t i := by
      ext r; rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsum]
    have hterm : ∀ i : Fin d, HasDerivAt (fun r : ℝ ↦ u i * df (ν r) x_t i)
        (u i * ∫ ω', ⟪(WithLp.toLp 2 fun j ↦ d2f (ν t) x_t ((θ₀ + t • ζ) ω') i j), ζ ω'⟫ ∂P)
        t := fun i ↦ by
      have hd := (hfc1_coord i x_t).2.2.hasDerivAt_add_smul θ₀ ζ t
      simpa [wassersteinLift_apply, ν] using hd.const_mul (u i)
    have htot := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
    convert htot using 1
    have hint_row : ∀ i : Fin d, Integrable (fun ω' ↦
        u i * ⟪(WithLp.toLp 2 fun j ↦ d2f (ν t) x_t ((θ₀ + t • ζ) ω') i j), ζ ω'⟫) P := fun i ↦ by
      obtain ⟨hmem_row, _⟩ := (hfc1_coord i x_t).2.2 (θ₀ + t • ζ)
      have hint_in : Integrable (fun ω' ↦ ⟪(hmem_row.toLp _) ω', ζ ω'⟫) P :=
        L2.integrable_inner (hmem_row.toLp _) ζ
      refine (hint_in.congr ?_).const_mul (u i)
      exact hmem_row.coeFn_toLp.mono fun ω' hω' ↦ by dsimp only; rw [hω']
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ hint_row i]
    refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
    dsimp only
    rw [inner_toEuclideanLin_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change u i * d2f (ν t) x_t ((θ₀ + t • ζ) ω') i j * ζ ω' j =
      u i * (ζ ω' j * d2f (ν t) x_t ((θ₀ + t • ζ) ω') i j)
    ring
  have hpart1 : Tendsto (fun r : ℝ ↦
      r⁻¹ * ⟪df (ν (t + r)) (x_t + r • z) - df (ν (t + r)) x_t, u⟫) (𝓝[≠] 0)
      (𝓝 ⟪u, Matrix.toEuclideanLin (dxdf (ν t) x_t) z⟫) := by
    have hftc_r : ∀ r : ℝ, r ≠ 0 →
        r⁻¹ * ⟪df (ν (t + r)) (x_t + r • z) - df (ν (t + r)) x_t, u⟫ =
        ∫ s in (0 : ℝ)..1, ⟪u, Matrix.toEuclideanLin (dxdf (ν (t + r)) (x_t + (s * r) • z)) z⟫ := by
      intro r hr
      have hd_s : ∀ s : ℝ, HasDerivAt
          (fun v : ℝ ↦ ⟪df (ν (t + r)) (x_t + (v * r) • z), u⟫)
          (r * ⟪u, Matrix.toEuclideanLin (dxdf (ν (t + r)) (x_t + (s * r) • z)) z⟫) s := fun s ↦ by
        have hline : HasDerivAt (fun v : ℝ ↦ x_t + (v * r) • z) (r • z) s := by
          have h1 : HasDerivAt (fun v : ℝ ↦ v * r) r s := by
            simpa using (hasDerivAt_id s).mul_const r
          simpa using (h1.smul_const z).const_add x_t
        have hcomp := (hdxdf (ν (t + r)) (x_t + (s * r) • z)).comp_hasDerivAt s hline
        have hlin : HasFDerivAt (fun y : E(d) ↦ ⟪y, u⟫) (innerSL ℝ u)
            (df (ν (t + r)) (x_t + (s * r) • z)) := by
          have heq : (fun y : E(d) ↦ ⟪y, u⟫) = fun y : E(d) ↦ innerSL ℝ u y := by
            ext y; rw [innerSL_apply_apply, real_inner_comm]
          rw [heq]; exact (innerSL ℝ u).hasFDerivAt
        have hinner_d := hlin.comp_hasDerivAt s hcomp
        have heq_d :
            innerSL ℝ u
              ((Matrix.toEuclideanLin
                (dxdf (ν (t + r)) (x_t + (s * r) • z))).toContinuousLinearMap (r • z)) =
            r * ⟪u, Matrix.toEuclideanLin (dxdf (ν (t + r)) (x_t + (s * r) • z)) z⟫ := by
          rw [innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap', map_smul,
            inner_smul_right]
        exact heq_d ▸ hinner_d
      have hcont_s : Continuous (fun s : ℝ ↦
          r * ⟪u, Matrix.toEuclideanLin (dxdf (ν (t + r)) (x_t + (s * r) • z)) z⟫) :=
        continuous_const.mul (continuous_toEuclideanLin_inner
          (hcont_dxdf.comp (continuous_const.prodMk
            (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))))
          continuous_const continuous_const)
      have hint_s := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun s _ ↦ hd_s s) hcont_s.continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hint_s
      simp only [one_mul, zero_mul, zero_smul, add_zero, ← inner_sub_left] at hint_s
      rw [← hint_s, inv_mul_cancel_left₀ hr]
    let H : ℝ × ℝ → ℝ := fun q ↦
      ⟪u, Matrix.toEuclideanLin (dxdf (ν (t + q.1)) (x_t + (q.2 * q.1) • z)) z⟫
    have hH_cont : Continuous H :=
      continuous_toEuclideanLin_inner
        (hcont_dxdf.comp ((hcont_ν.comp (continuous_const.add continuous_fst)).prodMk
          (continuous_const.add ((continuous_snd.mul continuous_fst).smul continuous_const))))
        continuous_const continuous_const
    have hlim_int : Tendsto (fun r : ℝ ↦ ∫ s in (0 : ℝ)..1, H (r, s)) (𝓝 0)
        (𝓝 (∫ s in (0 : ℝ)..1, H (0, s))) := by
      have hcompact : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨B, hB⟩ := hcompact.bddAbove_image (continuous_norm.comp hH_cont).continuousOn
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
      · exact .of_forall fun r ↦
          (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
          (show (0 : ℝ) < 1 by norm_num)] with r hr
        exact .of_forall fun s hs ↦ hB ⟨(r, s), ⟨hr, Set.uIoc_subset_uIcc hs |> fun h ↦ by
          rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h⟩, rfl⟩
      · exact .of_forall fun s _ ↦
          (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
    have hval0 : ∫ s in (0 : ℝ)..1, H (0, s) =
        ⟪u, Matrix.toEuclideanLin (dxdf (ν t) x_t) z⟫ := by simp [H]
    rw [hval0] at hlim_int
    refine (hlim_int.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hftc_r r hr).symm
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hpart1.add (hasDerivAt_iff_tendsto_slope_zero.1 hpart2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [ν, x_t, smul_eq_mul]
  have hadd_smul : x₀ + (t + r) • z = x₀ + t • z + r • z := by rw [add_smul, add_assoc]
  rw [hadd_smul, ← mul_add, inner_sub_left, sub_add_sub_cancel]

/-- Derivative under the integral sign along `t ↦ θ₀ + t • ζ` of the directional L-derivative
`∫ ω, ⟪df (law (θ₀ + t • ζ)) ((θ₀ + t • ζ) ω), η ω⟫ ∂P` for bounded `θ₀, η, ζ`. -/
private lemma hasDerivAt_integral_df_line {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f)
    (θ₀ η ζ : Lp (E(d)) 2 P)
    (hθ₀ : ∃ R, ∀ᵐ ω ∂P, ‖θ₀ ω‖ ≤ R) (hη : ∃ R, ∀ᵐ ω ∂P, ‖η ω‖ ≤ R)
    (hζ : ∃ R, ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ R) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦
      ∫ ω, ⟪df (wassersteinLawOfLp P (θ₀ + t • ζ)) ((θ₀ + t • ζ) ω), η ω⟫ ∂P)
      ((∫ ω, ⟪η ω, Matrix.toEuclideanLin
          (dxdf (wassersteinLawOfLp P (θ₀ + t₀ • ζ)) ((θ₀ + t₀ • ζ) ω)) (ζ ω)⟫ ∂P) +
        (∫ p, ⟪η p.1, Matrix.toEuclideanLin
          (d2f (wassersteinLawOfLp P (θ₀ + t₀ • ζ)) ((θ₀ + t₀ • ζ) p.1) ((θ₀ + t₀ • ζ) p.2))
          (ζ p.2)⟫ ∂(P.prod P)))
      t₀ := by
  obtain ⟨Rθ, hRθ⟩ := hθ₀; obtain ⟨Rη, hRη⟩ := hη; obtain ⟨Rζ, hRζ⟩ := hζ
  set R0 := max 0 (max Rθ (max Rη Rζ)) + 1
  set R := R0 * (|t₀| + 2)
  have hRpos : 0 < R := by positivity
  have hR0_le : R0 ≤ R := by dsimp only [R]; nlinarith [abs_nonneg t₀]
  have hRθ' : ∀ᵐ ω ∂P, ‖θ₀ ω‖ ≤ R0 := hRθ.mono fun _ hω ↦ hω.trans <| by
    dsimp only [R0]; linarith [le_max_right 0 (max Rθ (max Rη Rζ)), le_max_left Rθ (max Rη Rζ)]
  have hRη' : ∀ᵐ ω ∂P, ‖η ω‖ ≤ R := hRη.mono fun _ hω ↦ hω.trans <|
    (by dsimp only [R0]; linarith [le_max_right 0 (max Rθ (max Rη Rζ)),
      le_max_right Rθ (max Rη Rζ), le_max_left Rη Rζ] : Rη ≤ R0).trans hR0_le
  have hRζ_base : ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ R0 := hRζ.mono fun _ hω ↦ hω.trans <| by
    dsimp only [R0]
    linarith [le_max_right 0 (max Rθ (max Rη Rζ)), le_max_right Rθ (max Rη Rζ),
      le_max_right Rη Rζ]
  have hRζ' : ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ R := hRζ_base.mono fun _ hω ↦ hω.trans hR0_le
  set s_nbhd := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs_mem : s_nbhd ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have ht0_mem : t₀ ∈ s_nbhd := ⟨by linarith, by linarith⟩
  let ν : ℝ → P₂(d) := fun t ↦ wassersteinLawOfLp P (θ₀ + t • ζ)
  have hcont_ν : Continuous ν :=
    (continuous_wassersteinLawOfLp P).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  set K := ν '' s_nbhd
  set BR := Metric.closedBall (0 : E(d)) R
  obtain ⟨Cdx, hCdx_pos, hCdx⟩ :=
    exists_entry_bound_on_compact ((isCompact_Icc.image hcont_ν).prod (isCompact_closedBall 0 R))
      hf.2.2.2.1
  obtain ⟨Cd2, hCd2_pos, hCd2⟩ := exists_entry_bound_on_compact
    ((isCompact_Icc.image hcont_ν).prod ((isCompact_closedBall 0 R).prod
      (isCompact_closedBall 0 R))) hf.2.2.2.2
  have hmem_BR : ∀ t ∈ s_nbhd, ∀ x z : E(d), ‖x‖ ≤ R0 → ‖z‖ ≤ R0 → x + t • z ∈ BR :=
    fun t ht x z hx hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 := abs_le.1 (le_rfl : |t₀| ≤ |t₀|)
      have ht_abs : |t| ≤ |t₀| + 1 := abs_le.2 ⟨by linarith [ht.1, h0.1], by linarith [ht.2, h0.2]⟩
      exact (norm_add_le _ _).trans <| by
        rw [norm_smul, Real.norm_eq_abs]
        linarith [mul_le_mul ht_abs hz (norm_nonneg z) (by positivity),
          show R0 + (|t₀| + 1) * R0 = R by dsimp only [R]; ring]
  let F : ℝ → Ω → ℝ := fun t ω ↦ ⟪df (ν t) (θ₀ ω + t • ζ ω), η ω⟫
  let F'₁ : ℝ → Ω → ℝ := fun t ω ↦
    ⟪η ω, Matrix.toEuclideanLin (dxdf (ν t) (θ₀ ω + t • ζ ω)) (ζ ω)⟫
  let F'₂ : ℝ → Ω → ℝ := fun t ω ↦
    ∫ ω', ⟪η ω, Matrix.toEuclideanLin
      (d2f (ν t) (θ₀ ω + t • ζ ω) ((θ₀ + t • ζ) ω')) (ζ ω')⟫ ∂P
  let F' : ℝ → Ω → ℝ := fun t ω ↦ F'₁ t ω + F'₂ t ω
  have hF_congr : ∀ t : ℝ,
      (∫ ω, ⟪df (ν t) ((θ₀ + t • ζ) ω), η ω⟫ ∂P) = ∫ ω, F t ω ∂P := fun t ↦ by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add θ₀ (t • ζ), Lp.coeFn_smul t ζ] with ω h1 h2
    simp only [F, h1, h2, Pi.add_apply, Pi.smul_apply]
  simp_rw [show ∀ t, wassersteinLawOfLp P (θ₀ + t • ζ) = ν t from fun _ ↦ rfl]
  have hθm_t : ∀ t : ℝ, AEStronglyMeasurable (fun ω ↦ θ₀ ω + t • ζ ω) P := fun t ↦
    (Lp.aestronglyMeasurable θ₀).add ((Lp.aestronglyMeasurable ζ).const_smul t)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) P := fun t ↦
    continuous_inner.comp_aestronglyMeasurable
      (((hf.1.2.1.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
        (hθm_t t)).prodMk (Lp.aestronglyMeasurable η))
  have hF_int0 : Integrable (F t₀) P := by
    obtain ⟨hmem0, _⟩ := hf.1.2.2 (θ₀ + t₀ • ζ)
    refine (L2.integrable_inner (hmem0.toLp _) η).congr ?_
    filter_upwards [hmem0.coeFn_toLp, Lp.coeFn_add θ₀ (t₀ • ζ), Lp.coeFn_smul t₀ ζ]
      with ω h0 h1 h2
    dsimp only [F, ν]; rw [h0, h1, Pi.add_apply, h2, Pi.smul_apply]
  have hF'1_int : Integrable (F'₁ t₀) P := by
    refine (integrable_const ((d : ℝ) ^ 2 * (R * Cdx * R))).mono'
      (aestronglyMeasurable_inner_toEuclideanLin (fun i j ↦
        ((continuous_apply j).comp ((continuous_apply i).comp
          (hf.2.2.2.1.comp (continuous_const.prodMk continuous_id)))).comp_aestronglyMeasurable
          (hθm_t t₀))
        (Lp.aestronglyMeasurable η) (Lp.aestronglyMeasurable ζ)) ?_
    filter_upwards [hRθ', hRη', hRζ_base, hRζ'] with ω h1 h2 h3 h4
    rw [Real.norm_eq_abs]
    exact abs_inner_toEuclideanLin_le hCdx_pos.le hRpos.le
      (fun i j ↦ hCdx (ν t₀, _) ⟨⟨t₀, ht0_mem, rfl⟩, hmem_BR t₀ ht0_mem _ _ h1 h3⟩ i j) h2 h4
  have hprod_int : Integrable (fun p : Ω × Ω ↦
      ⟪η p.1, Matrix.toEuclideanLin
        (d2f (ν t₀) ((θ₀ + t₀ • ζ) p.1) ((θ₀ + t₀ • ζ) p.2)) (ζ p.2)⟫) (P.prod P) := by
    refine (integrable_const ((d : ℝ) ^ 2 * (R * Cd2 * R))).mono'
      (aestronglyMeasurable_inner_toEuclideanLin (fun i j ↦
        ((continuous_apply j).comp ((continuous_apply i).comp
          (hf.2.2.2.2.comp (continuous_const.prodMk continuous_id)))).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (θ₀ + t₀ • ζ)).comp_fst.prodMk
            (Lp.aestronglyMeasurable (θ₀ + t₀ • ζ)).comp_snd))
        (Lp.aestronglyMeasurable η).comp_fst (Lp.aestronglyMeasurable ζ).comp_snd) ?_
    have hae0 : ∀ᵐ ω ∂P, (θ₀ + t₀ • ζ) ω ∈ BR := by
      filter_upwards [Lp.coeFn_add θ₀ (t₀ • ζ), Lp.coeFn_smul t₀ ζ, hRθ', hRζ_base]
        with ω h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply]; exact hmem_BR t₀ ht0_mem _ _ h3 h4
    have hae1 : ∀ᵐ p : Ω × Ω ∂(P.prod P), (θ₀ + t₀ • ζ) p.1 ∈ BR ∧ ‖η p.1‖ ≤ R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hae0.and hRη')
    have hae2 : ∀ᵐ p : Ω × Ω ∂(P.prod P), (θ₀ + t₀ • ζ) p.2 ∈ BR ∧ ‖ζ p.2‖ ≤ R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hae0.and hRζ')
    filter_upwards [hae1, hae2] with p ⟨hp1, hη1⟩ ⟨hp2, hζ2⟩
    rw [Real.norm_eq_abs]
    exact abs_inner_toEuclideanLin_le hCd2_pos.le hRpos.le
      (fun i j ↦ hCd2 (ν t₀, _, _) ⟨⟨t₀, ht0_mem, rfl⟩, hp1, hp2⟩ i j) hη1 hζ2
  have hF'2_ae : F'₂ t₀ =ᵐ[P] fun ω ↦
      ∫ ω', ⟪η ω, Matrix.toEuclideanLin
        (d2f (ν t₀) ((θ₀ + t₀ • ζ) ω) ((θ₀ + t₀ • ζ) ω')) (ζ ω')⟫ ∂P := by
    filter_upwards [Lp.coeFn_add θ₀ (t₀ • ζ), Lp.coeFn_smul t₀ ζ] with ω h1 h2
    simp only [F'₂, h1, h2, Pi.add_apply, Pi.smul_apply]
  have hF'2_int : Integrable (F'₂ t₀) P := hprod_int.integral_prod_left.congr hF'2_ae.symm
  set B_const := (d : ℝ) ^ 2 * (R * Cdx * R) + (d : ℝ) ^ 2 * (R * Cd2 * R)
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ s_nbhd, ‖F' t ω‖ ≤ B_const := by
    filter_upwards [hRθ', hRη', hRζ_base, hRζ'] with ω h1 h2 h3 h4 t ht
    have hx_mem : θ₀ ω + t • ζ ω ∈ BR := hmem_BR t ht _ _ h1 h3
    have hb1 : |F'₁ t ω| ≤ (d : ℝ) ^ 2 * (R * Cdx * R) :=
      abs_inner_toEuclideanLin_le hCdx_pos.le hRpos.le
        (fun i j ↦ hCdx (ν t, _) ⟨⟨t, ht, rfl⟩, hx_mem⟩ i j) h2 h4
    have hae_ω' : ∀ᵐ ω' ∂P,
        |⟪η ω, Matrix.toEuclideanLin (d2f (ν t) (θ₀ ω + t • ζ ω) ((θ₀ + t • ζ) ω'))
          (ζ ω')⟫| ≤ (d : ℝ) ^ 2 * (R * Cd2 * R) := by
      filter_upwards [Lp.coeFn_add θ₀ (t • ζ), Lp.coeFn_smul t ζ, hRθ', hRζ_base, hRζ']
        with ω' ha' hs' h1' h3' h4'
      have hy_mem : (θ₀ + t • ζ) ω' ∈ BR := by
        rw [ha', Pi.add_apply, hs', Pi.smul_apply]; exact hmem_BR t ht _ _ h1' h3'
      exact abs_inner_toEuclideanLin_le hCd2_pos.le hRpos.le
        (fun i j ↦ hCd2 (ν t, _, _) ⟨⟨t, ht, rfl⟩, hx_mem, hy_mem⟩ i j) h2 h4'
    have hb2 : |F'₂ t ω| ≤ (d : ℝ) ^ 2 * (R * Cd2 * R) :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono_ae ((integrable_const ((d : ℝ) ^ 2 * (R * Cd2 * R))).mono'
          (continuous_abs.comp_aestronglyMeasurable
            (aestronglyMeasurable_inner_toEuclideanLin (fun i j ↦
              ((continuous_apply j).comp ((continuous_apply i).comp
                (hf.2.2.2.2.comp
                  (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
              |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (θ₀ + t • ζ)))
              aestronglyMeasurable_const (Lp.aestronglyMeasurable ζ)))
          (hae_ω'.mono fun _ hω' ↦ by rwa [Real.norm_eq_abs, abs_abs]))
          (integrable_const _) hae_ω').trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (.of_forall hF_meas) hF_int0 (hF'1_int.add hF'2_int).aestronglyMeasurable h_bound
    (integrable_const B_const)
    (.of_forall fun ω t _ ↦ hasDerivAt_inner_df_line hf θ₀ ζ (θ₀ ω) (ζ ω) (η ω) t)
  have hrhs : ∫ ω, F' t₀ ω ∂P =
      (∫ ω, ⟪η ω, Matrix.toEuclideanLin (dxdf (ν t₀) ((θ₀ + t₀ • ζ) ω)) (ζ ω)⟫ ∂P) +
        (∫ p, ⟪η p.1, Matrix.toEuclideanLin
          (d2f (ν t₀) ((θ₀ + t₀ • ζ) p.1) ((θ₀ + t₀ • ζ) p.2)) (ζ p.2)⟫ ∂(P.prod P)) := by
    rw [integral_add hF'1_int hF'2_int]; congr 1
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add θ₀ (t₀ • ζ), Lp.coeFn_smul t₀ ζ] with ω h1 h2
      simp only [F'₁, h1, h2, Pi.add_apply, Pi.smul_apply]
    · rw [integral_congr_ae hF'2_ae, ← integral_prod _ hprod_int]
  rw [hrhs] at hderiv
  exact hderiv.congr_of_eventuallyEq (.of_forall hF_congr)

private lemma continuousOn_integral_inner_toEuclideanLin {X Z : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {d : ℕ}
    {S : Set X} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {A : X → Z → M(d)} {u v : Z → E(d)}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu_bdd : ∀ᵐ z ∂μ, ‖u z‖ ≤ R) (hv_bdd : ∀ᵐ z ∂μ, ‖v z‖ ≤ R)
    (hA_meas : ∀ x ∈ S, ∀ i j : Fin d, AEStronglyMeasurable (fun z ↦ A x z i j) μ)
    (hA_bdd : ∀ x ∈ S, ∀ᵐ z ∂μ, ∀ i j : Fin d, |A x z i j| ≤ C)
    (hA_cont : ∀ z, Continuous (fun x ↦ A x z)) :
    ContinuousOn (fun x ↦ ∫ z, ⟪u z, Matrix.toEuclideanLin (A x z) (v z)⟫ ∂μ) S := by
  intro x₀ _
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := fun _ ↦ (d : ℝ) ^ 2 * (R * C * R)) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact aestronglyMeasurable_inner_toEuclideanLin (hA_meas x hx) hu hv
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [hA_bdd x hx, hu_bdd, hv_bdd] with z hAz huz hvz
    rw [Real.norm_eq_abs]
    exact abs_inner_toEuclideanLin_le hC hR hAz huz hvz
  · exact .of_forall fun z ↦
      (continuous_toEuclideanLin_inner (hA_cont z) continuous_const continuous_const)
        |>.continuousWithinAt

/-- Second-order rectangle formula: for bounded `ϑ, η, ζ`, the double integral over `[0, a]²`
of the mixed second directional derivative equals the rectangle difference of `wassersteinLift`. -/
private lemma lions_c2_double_integral_rect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f)
    (ϑ η ζ : Lp (E(d)) 2 P)
    (hϑ : ∃ R, ∀ᵐ ω ∂P, ‖ϑ ω‖ ≤ R) (hη : ∃ R, ∀ᵐ ω ∂P, ‖η ω‖ ≤ R)
    (hζ : ∃ R, ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ R) :
    let F : ℝ → ℝ → ℝ := fun s t ↦
      (∫ ω, ⟪η ω, Matrix.toEuclideanLin
        (dxdf (wassersteinLawOfLp P (ϑ + s • η + t • ζ)) ((ϑ + s • η + t • ζ) ω)) (ζ ω)⟫ ∂P) +
      (∫ p, ⟪η p.1, Matrix.toEuclideanLin
        (d2f (wassersteinLawOfLp P (ϑ + s • η + t • ζ))
          ((ϑ + s • η + t • ζ) p.1) ((ϑ + s • η + t • ζ) p.2))
        (ζ p.2)⟫ ∂(P.prod P))
    ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, F s t =
        wassersteinLift P f (ϑ + a • η + a • ζ) - wassersteinLift P f (ϑ + a • η) -
          (wassersteinLift P f (ϑ + a • ζ) - wassersteinLift P f ϑ) := by
  intro F
  obtain ⟨Rϑ, hRϑ⟩ := hϑ; obtain ⟨Rη, hRη⟩ := hη; obtain ⟨Rζ, hRζ⟩ := hζ
  set R := max 0 (max Rϑ (max Rη Rζ)) + 1
  have hRpos : 0 < R := by positivity
  have hRϑ' : ∀ᵐ ω ∂P, ‖ϑ ω‖ ≤ R := hRϑ.mono fun ω hω ↦ hω.trans <| by
    dsimp only [R]; linarith [le_max_right 0 (max Rϑ (max Rη Rζ)), le_max_left Rϑ (max Rη Rζ)]
  have hRη' : ∀ᵐ ω ∂P, ‖η ω‖ ≤ R := hRη.mono fun ω hω ↦ hω.trans <| by
    dsimp only [R]
    linarith [le_max_right 0 (max Rϑ (max Rη Rζ)), le_max_right Rϑ (max Rη Rζ),
      le_max_left Rη Rζ]
  have hRζ' : ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ R := hRζ.mono fun ω hω ↦ hω.trans <| by
    dsimp only [R]
    linarith [le_max_right 0 (max Rϑ (max Rη Rζ)), le_max_right Rϑ (max Rη Rζ),
      le_max_right Rη Rζ]
  set I := Set.Icc (-1 : ℝ) 1
  set S := I ×ˢ I
  let θ_st : ℝ → ℝ → Lp (E(d)) 2 P := fun s t ↦ ϑ + s • η + t • ζ
  let ν_st : ℝ → ℝ → P₂(d) := fun s t ↦ wassersteinLawOfLp P (θ_st s t)
  have hcont_ν : Continuous (Function.uncurry ν_st) :=
    (continuous_wassersteinLawOfLp P).comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const))
  set K := Function.uncurry ν_st '' S
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hcont_ν
  set B3 := Metric.closedBall (0 : E(d)) (3 * R)
  have hB3_comp : IsCompact B3 := isCompact_closedBall 0 (3 * R)
  obtain ⟨Cdx, hCdx_pos, hCdx⟩ := exists_entry_bound_on_compact (hK_comp.prod hB3_comp) hf.2.2.2.1
  obtain ⟨Cd2, hCd2_pos, hCd2⟩ :=
    exists_entry_bound_on_compact (hK_comp.prod (hB3_comp.prod hB3_comp)) hf.2.2.2.2
  have hθ_mem_B3 : ∀ s ∈ I, ∀ t ∈ I, ∀ ω, ‖ϑ ω‖ ≤ R → ‖η ω‖ ≤ R → ‖ζ ω‖ ≤ R →
      ϑ ω + s • η ω + t • ζ ω ∈ B3 := fun s hs t ht ω h1 h2 h3 ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs1 : |s| ≤ 1 := abs_le.2 hs
    have ht1 : |t| ≤ 1 := abs_le.2 ht
    calc ‖ϑ ω + s • η ω + t • ζ ω‖
        ≤ ‖ϑ ω‖ + ‖s • η ω‖ + ‖t • ζ ω‖ := norm_add₃_le
      _ = ‖ϑ ω‖ + |s| * ‖η ω‖ + |t| * ‖ζ ω‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ 3 * R := by nlinarith [norm_nonneg (η ω), norm_nonneg (ζ ω)]
  have hcF : ContinuousOn (Function.uncurry F) S := by
    have hF_eq : Function.uncurry F = fun p : ℝ × ℝ ↦
        (∫ ω, ⟪η ω, Matrix.toEuclideanLin (dxdf (ν_st p.1 p.2) (ϑ ω + p.1 • η ω + p.2 • ζ ω))
          (ζ ω)⟫ ∂P) +
        (∫ q : Ω × Ω, ⟪η q.1, Matrix.toEuclideanLin
          (d2f (ν_st p.1 p.2) (ϑ q.1 + p.1 • η q.1 + p.2 • ζ q.1)
            (ϑ q.2 + p.1 • η q.2 + p.2 • ζ q.2)) (ζ q.2)⟫ ∂(P.prod P)) := by
      ext ⟨s, t⟩
      have hae_θ : ∀ᵐ ω ∂P, (θ_st s t) ω = ϑ ω + s • η ω + t • ζ ω := by
        filter_upwards [Lp.coeFn_add (ϑ + s • η) (t • ζ), Lp.coeFn_add ϑ (s • η),
          Lp.coeFn_smul s η, Lp.coeFn_smul t ζ] with ω h1 h2 h3 h4
        simp only [θ_st, h1, h2, h3, h4, Pi.add_apply, Pi.smul_apply]
      dsimp only [Function.uncurry, F, ν_st, θ_st]
      congr 1
      · exact integral_congr_ae (hae_θ.mono fun ω hω ↦ by dsimp only; rw [hω])
      · have hae1 : ∀ᵐ q : Ω × Ω ∂(P.prod P), (θ_st s t) q.1 = ϑ q.1 + s • η q.1 + t • ζ q.1 :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_θ
        have hae2 : ∀ᵐ q : Ω × Ω ∂(P.prod P), (θ_st s t) q.2 = ϑ q.2 + s • η q.2 + t • ζ q.2 :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_θ
        exact integral_congr_ae (hae1.and hae2 |>.mono fun q ⟨hq1, hq2⟩ ↦ by
          dsimp only [θ_st] at hq1 hq2 ⊢; rw [hq1, hq2])
    rw [hF_eq]
    have hθ_ae : ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun ω ↦ ϑ ω + p.1 • η ω + p.2 • ζ ω) P :=
      fun p ↦ ((Lp.aestronglyMeasurable ϑ).add ((Lp.aestronglyMeasurable η).const_smul p.1)).add
        ((Lp.aestronglyMeasurable ζ).const_smul p.2)
    have hθ_cont : ∀ ω, Continuous (fun p : ℝ × ℝ ↦ ϑ ω + p.1 • η ω + p.2 • ζ ω) := fun _ ↦
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have hc1 := continuousOn_integral_inner_toEuclideanLin hCdx_pos.le hRpos.le
      (Lp.aestronglyMeasurable η) (Lp.aestronglyMeasurable ζ) hRη' hRζ'
      (fun p _ i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp
        (hf.2.2.2.1.comp (continuous_const.prodMk continuous_id)))).comp_aestronglyMeasurable
        (hθ_ae p))
      (fun p hp ↦ (hRϑ'.and (hRη'.and hRζ')).mono fun ω ⟨h1, h2, h3⟩ i j ↦
        hCdx (ν_st p.1 p.2, _) ⟨⟨p, hp, rfl⟩, hθ_mem_B3 p.1 hp.1 p.2 hp.2 ω h1 h2 h3⟩ i j)
      (fun ω ↦ hf.2.2.2.1.comp (hcont_ν.prodMk (hθ_cont ω)))
    have hae_p1 : ∀ᵐ q : Ω × Ω ∂(P.prod P), ‖ϑ q.1‖ ≤ R ∧ ‖η q.1‖ ≤ R ∧ ‖ζ q.1‖ ≤ R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hRϑ'.and (hRη'.and hRζ'))
    have hae_p2 : ∀ᵐ q : Ω × Ω ∂(P.prod P), ‖ϑ q.2‖ ≤ R ∧ ‖η q.2‖ ≤ R ∧ ‖ζ q.2‖ ≤ R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hRϑ'.and (hRη'.and hRζ'))
    have hc2 := continuousOn_integral_inner_toEuclideanLin hCd2_pos.le hRpos.le
      (Lp.aestronglyMeasurable η).comp_fst (Lp.aestronglyMeasurable ζ).comp_snd
      (hae_p1.mono fun _ h ↦ h.2.1) (hae_p2.mono fun _ h ↦ h.2.2)
      (fun p _ i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp
        (hf.2.2.2.2.comp (continuous_const.prodMk continuous_id)))).comp_aestronglyMeasurable
        ((hθ_ae p).comp_fst.prodMk (hθ_ae p).comp_snd))
      (fun p hp ↦ (hae_p1.and hae_p2).mono fun q ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩⟩ i j ↦
        hCd2 (ν_st p.1 p.2, _, _) ⟨⟨p, hp, rfl⟩, hθ_mem_B3 p.1 hp.1 p.2 hp.2 q.1 h11 h12 h13,
          hθ_mem_B3 p.1 hp.1 p.2 hp.2 q.2 h21 h22 h23⟩ i j)
      (fun q ↦ hf.2.2.2.2.comp (hcont_ν.prodMk ((hθ_cont q.1).prodMk (hθ_cont q.2))))
    exact hc1.add hc2
  refine ⟨hcF, fun a ha ↦ ?_⟩
  have ha_sub : Set.uIcc 0 a ⊆ I := by
    rw [Set.uIcc_of_le ha.1.le]
    exact fun u hu ↦ ⟨by linarith [hu.1], hu.2.trans ha.2.le⟩
  have hbdd_lin : ∀ (c : ℝ) (ξ : Lp (E(d)) 2 P), (∀ᵐ ω ∂P, ‖ξ ω‖ ≤ R) →
      ∃ Rc, ∀ᵐ ω ∂P, ‖(ϑ + c • ξ) ω‖ ≤ Rc := fun c ξ hξ ↦ by
    refine ⟨R + |c| * R, ?_⟩
    filter_upwards [Lp.coeFn_add ϑ (c • ξ), Lp.coeFn_smul c ξ, hRϑ', hξ] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add h3 (mul_le_mul_of_nonneg_left h4 (abs_nonneg c)))
  have hinner : ∀ s ∈ Set.uIcc 0 a,
      ∫ t in (0 : ℝ)..a, F s t =
        (∫ ω, ⟪df (ν_st s a) ((θ_st s a) ω), η ω⟫ ∂P) -
          (∫ ω, ⟪df (ν_st s 0) ((θ_st s 0) ω), η ω⟫ ∂P) := fun s hs ↦ by
    have hderiv_t : ∀ t ∈ Set.uIcc 0 a,
        HasDerivAt (fun r : ℝ ↦ ∫ ω, ⟪df (ν_st s r) ((θ_st s r) ω), η ω⟫ ∂P) (F s t) t :=
      fun t _ ↦ hasDerivAt_integral_df_line hf (ϑ + s • η) η ζ
        (hbdd_lin s η hRη') ⟨R, hRη'⟩ ⟨R, hRζ'⟩ t
    have hcont_slice : ContinuousOn (fun t ↦ F s t) (Set.uIcc 0 a) :=
      ContinuousOn.comp (g := Function.uncurry F) (f := fun t : ℝ ↦ (s, t)) hcF
        (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨ha_sub hs, ha_sub ht⟩
    simpa [θ_st, ν_st] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hcont_slice.intervalIntegrable
  rw [intervalIntegral.integral_congr hinner]
  have hcont_end : ∀ t : ℝ, Continuous (fun s ↦
      ∫ ω, ⟪df (ν_st s t) ((θ_st s t) ω), η ω⟫ ∂P) := fun t ↦
    continuous_iff_continuousAt.2 fun s₀ ↦ by
      have hcomm : ∀ s : ℝ, θ_st s t = (ϑ + t • ζ) + s • η := fun s ↦ by simp only [θ_st]; abel
      simpa [hcomm, ν_st] using (hasDerivAt_integral_df_line hf (ϑ + t • ζ) η η
        (hbdd_lin t ζ hRζ') ⟨R, hRη'⟩ ⟨R, hRη'⟩ s₀).continuousAt
  have hftc_s : ∀ t : ℝ,
      ∫ s in (0 : ℝ)..a, ∫ ω, ⟪df (ν_st s t) ((θ_st s t) ω), η ω⟫ ∂P =
        wassersteinLift P f (θ_st a t) - wassersteinLift P f (θ_st 0 t) := fun t ↦ by
    have hcomm : ∀ s : ℝ, θ_st s t = (ϑ + t • ζ) + s • η := fun s ↦ by simp only [θ_st]; abel
    have hhd : ∀ s ∈ Set.uIcc 0 a,
        HasDerivAt (fun r : ℝ ↦ wassersteinLift P f (θ_st r t))
          (∫ ω, ⟪df (ν_st s t) ((θ_st s t) ω), η ω⟫ ∂P) s := fun s _ ↦ by
      simpa [hcomm, ν_st] using hf.1.2.2.hasDerivAt_add_smul (ϑ + t • ζ) η s
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
      (hcont_end t).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_sub
    (hcont_end a).continuousOn.intervalIntegrable (hcont_end 0).continuousOn.intervalIntegrable,
    hftc_s a, hftc_s 0]
  simp only [θ_st, zero_smul, add_zero]
  ring

/-- Bounded-perturbation Schwarz identity for a `C²` Lions functional: the mixed second
directional derivative along `(η, ζ)` equals that along `(ζ, η)`. -/
private lemma lions_c2_schwarz_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f)
    (ϑ η ζ : Lp (E(d)) 2 P)
    (hϑ : ∃ R, ∀ᵐ ω ∂P, ‖ϑ ω‖ ≤ R) (hη : ∃ R, ∀ᵐ ω ∂P, ‖η ω‖ ≤ R)
    (hζ : ∃ R, ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ R) :
    (∫ ω, ⟪η ω, Matrix.toEuclideanLin (dxdf (wassersteinLawOfLp P ϑ) (ϑ ω)) (ζ ω)⟫ ∂P) +
      (∫ p, ⟪η p.1, Matrix.toEuclideanLin (d2f (wassersteinLawOfLp P ϑ) (ϑ p.1) (ϑ p.2))
        (ζ p.2)⟫ ∂(P.prod P)) =
    (∫ ω, ⟪ζ ω, Matrix.toEuclideanLin (dxdf (wassersteinLawOfLp P ϑ) (ϑ ω)) (η ω)⟫ ∂P) +
      (∫ p, ⟪ζ p.1, Matrix.toEuclideanLin (d2f (wassersteinLawOfLp P ϑ) (ϑ p.1) (ϑ p.2))
        (η p.2)⟫ ∂(P.prod P)) := by
  have h1 := lions_c2_double_integral_rect hf ϑ η ζ hϑ hη hζ
  have h2 := lions_c2_double_integral_rect hf ϑ ζ η hϑ hζ hη
  dsimp only at h1 h2
  have h00 := eq_of_double_integral_symm_eq h1.1 h2.1 fun a ha ↦ by
    rw [h1.2 a ha, h2.2 a ha]
    have hcomm : ϑ + a • η + a • ζ = ϑ + a • ζ + a • η := by abel
    rw [hcomm]; ring
  simpa using h00

private lemma tendsto_Lp_of_dominated_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {θ_fn : ℕ → Ω → E(d)} (hmem : ∀ k, MemLp (θ_fn k) 2 P)
    {θ₀_fn : Ω → E(d)} (hmem₀ : MemLp θ₀_fn 2 P)
    {g : Ω → ℝ} (hg : MemLp g 2 P)
    (hbdd : ∀ k, ∀ᵐ ω ∂P, ‖θ_fn k ω - θ₀_fn ω‖ ≤ g ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ θ_fn k ω) atTop (𝓝 (θ₀_fn ω))) :
    Tendsto (fun k ↦ (hmem k).toLp (θ_fn k)) atTop (𝓝 (hmem₀.toLp θ₀_fn)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' θ_fn hmem θ₀_fn hmem₀]
  have heq : ∀ k, eLpNorm (θ_fn k - θ₀_fn) 2 P =
      (∫⁻ ω, ‖θ_fn k ω - θ₀_fn ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := fun k ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hmem k).sub hmem₀).aestronglyMeasurable]
    simp
  simp_rw [heq]
  have hbound_int : ∫⁻ ω, (‖g ω‖ₑ ^ (2 : ℝ)) ∂P ≠ ∞ := by
    have hlt := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  let F_en : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ‖θ_fn k ω - θ₀_fn ω‖ₑ ^ (2 : ℝ)
  have hF_meas : ∀ k, AEMeasurable (F_en k) P := fun k ↦ by
    have hm : AEMeasurable (fun ω ↦ ‖(θ_fn k - θ₀_fn) ω‖ₑ) P :=
      (continuous_eNorm.comp_aestronglyMeasurable
        ((hmem k).sub hmem₀).aestronglyMeasurable).aemeasurable
    exact hm.pow_const (2 : ℝ)
  have hl_zero : Tendsto (fun k ↦ ∫⁻ ω, F_en k ω ∂P) atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence'
      (bound := fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) (f := fun _ ↦ 0) hF_meas
      (fun k ↦ (hbdd k).mono fun ω hω ↦ by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ‖θ_fn k ω - θ₀_fn ω‖ₑ = ENNReal.ofReal ‖θ_fn k ω - θ₀_fn ω‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (g ω) := ENNReal.ofReal_le_ofReal hω
          _ ≤ ‖g ω‖ₑ := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm))
      hbound_int
      (hlim.mono fun ω hω ↦ by
        have hnorm : Tendsto (fun k ↦ ‖θ_fn k ω - θ₀_fn ω‖) atTop (𝓝 0) := by
          have := continuous_norm.continuousAt.tendsto.comp (tendsto_sub_nhds_zero_iff.2 hω)
          simpa [Function.comp_def] using this
        have henorm : Tendsto (fun k ↦ ‖θ_fn k ω - θ₀_fn ω‖ₑ) atTop (𝓝 0) :=
          ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm).congr'
            (.of_forall fun k ↦ by simp [ofReal_norm])
            |>.trans_eq (by simp)
        have hr2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp henorm
        rw [ENNReal.zero_rpow_of_pos two_pos] at hr2
        exact hr2)
    simpa using hdom
  have hrpow := (ENNReal.continuous_rpow_const (y := (1 / (2 : ℝ)))).tendsto 0 |>.comp hl_zero
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
  exact hrpow

/-- Symmetry of both second-order Lions derivatives when `μ = law θ₀` for an a.e. bounded
random vector `θ₀` on a space supporting a `Unif([0, 1])` variable `Γ`. -/
private lemma lions_hessian_symm_of_bounded_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f)
    {θ₀_fn : Ω → E(d)} (hθ₀_meas : Measurable θ₀_fn) {M : ℝ}
    (hθ₀_bdd : ∀ᵐ ω ∂P, ‖θ₀_fn ω‖ ≤ M)
    {Γ : Ω → ℝ} (hΓ_meas : Measurable Γ)
    (hΓ_law : P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1))
    (x y : E(d)) :
    let hmem₀ : MemLp θ₀_fn 2 P := MemLp.of_bound hθ₀_meas.aestronglyMeasurable M hθ₀_bdd
    let μ := wassersteinLaw P θ₀_fn hmem₀
    (dxdf μ x).transpose = dxdf μ x ∧ (d2f μ y x).transpose = d2f μ x y := by
  intro hmem₀ μ
  let lam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ by dsimp only [lam]; positivity
  have hlam_lt_one : ∀ k : ℕ, lam k < 1 := fun k ↦ by
    dsimp only [lam]; rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply, lam]; push_cast; ring_nf
  let A : ℕ → Set Ω := fun k ↦ Γ ⁻¹' Set.Iio (lam k / 2)
  let B : ℕ → Set Ω := fun k ↦ Γ ⁻¹' Set.Ico (lam k / 2) (lam k)
  let C : ℕ → Set Ω := fun k ↦ Γ ⁻¹' Set.Ici (lam k)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ hΓ_meas measurableSet_Iio
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ hΓ_meas measurableSet_Ico
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k ↦ hΓ_meas measurableSet_Ici
  have hAB_disj : ∀ k, Disjoint (A k) (B k) := fun k ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hAC_disj : ∀ k, Disjoint (A k) (C k) := fun k ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      have : Γ _ < lam k / 2 := h1; have : lam k ≤ Γ _ := h2; linarith [hlam_pos k]
  have hBC_disj : ∀ k, Disjoint (B k) (C k) := fun k ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hPA : ∀ k, P.real (A k) = lam k / 2 := fun k ↦ by
    have hl0 : 0 ≤ lam k / 2 := (half_pos (hlam_pos k)).le
    have hl1 : lam k / 2 ≤ 1 := by linarith [hlam_lt_one k]
    rw [Measure.real, ← Measure.map_apply hΓ_meas measurableSet_Iio, hΓ_law,
      Measure.restrict_apply measurableSet_Iio]
    have hset : Set.Iio (lam k / 2) ∩ Set.Icc 0 1 = Set.Ico 0 (lam k / 2) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hl1⟩⟩
    rw [hset, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hl0]
  have hPB : ∀ k, P.real (B k) = lam k / 2 := fun k ↦ by
    have hl0 : 0 ≤ lam k / 2 := (half_pos (hlam_pos k)).le
    have hl1 : lam k ≤ 1 := (hlam_lt_one k).le
    rw [Measure.real, ← Measure.map_apply hΓ_meas measurableSet_Ico, hΓ_law,
      Measure.restrict_apply measurableSet_Ico]
    have hset : Set.Ico (lam k / 2) (lam k) ∩ Set.Icc 0 1 = Set.Ico (lam k / 2) (lam k) :=
      Set.inter_eq_left.2 fun r hr ↦ ⟨hl0.trans hr.1, hr.2.le.trans hl1⟩
    rw [hset, Real.volume_Ico, show lam k - lam k / 2 = lam k / 2 by ring,
      ENNReal.toReal_ofReal hl0]
  let θ_fn : ℕ → Ω → E(d) := fun k ω ↦
    (A k).indicator (fun _ ↦ x) ω + (B k).indicator (fun _ ↦ y) ω + (C k).indicator θ₀_fn ω
  have hθ_meas : ∀ k, Measurable (θ_fn k) := fun k ↦
    ((measurable_const.indicator (hA_meas k)).add
      (measurable_const.indicator (hB_meas k))).add (hθ₀_meas.indicator (hC_meas k))
  set Rθ := max ‖x‖ (max ‖y‖ M)
  have hval_A : ∀ k, ∀ ω ∈ A k, θ_fn k ω = x := fun k ω hω ↦ by
    simp [θ_fn, Set.indicator_of_mem hω,
      Set.indicator_of_notMem (Set.disjoint_left.1 (hAB_disj k) hω),
      Set.indicator_of_notMem (Set.disjoint_left.1 (hAC_disj k) hω)]
  have hval_B : ∀ k, ∀ ω ∈ B k, θ_fn k ω = y := fun k ω hω ↦ by
    simp [θ_fn, Set.indicator_of_notMem (Set.disjoint_right.1 (hAB_disj k) hω),
      Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.disjoint_left.1 (hBC_disj k) hω)]
  have hθ_bdd : ∀ k, ∀ᵐ ω ∂P, ‖θ_fn k ω‖ ≤ Rθ := fun k ↦
    hθ₀_bdd.mono fun ω hω ↦ by
      by_cases hAω : ω ∈ A k
      · rw [hval_A k ω hAω]; exact le_max_left _ _
      · by_cases hBω : ω ∈ B k
        · rw [hval_B k ω hBω]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · have hCω : ω ∈ C k := by
            simp only [A, B, C, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici]
              at hAω hBω ⊢
            push Not at hAω hBω; exact hBω hAω
          simp only [θ_fn, Set.indicator_of_notMem hAω, Set.indicator_of_notMem hBω,
            Set.indicator_of_mem hCω, zero_add]
          exact hω.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hθ_memLp : ∀ k, MemLp (θ_fn k) 2 P := fun k ↦
    MemLp.of_bound (hθ_meas k).aestronglyMeasurable Rθ (hθ_bdd k)
  let θ_lp : ℕ → Lp (E(d)) 2 P := fun k ↦ (hθ_memLp k).toLp (θ_fn k)
  let μ_k : ℕ → P₂(d) := fun k ↦ wassersteinLawOfLp P (θ_lp k)
  have hΓ_pos : ∀ᵐ ω ∂P, 0 < Γ ω := by
    have h0 : P (Γ ⁻¹' Set.Iic 0) = 0 := by
      rw [← Measure.map_apply hΓ_meas measurableSet_Iic, hΓ_law,
        Measure.restrict_apply measurableSet_Iic]
      have hset : Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 = {0} := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge, by linarith⟩⟩
      rw [hset, Real.volume_singleton]
    rw [ae_iff]; rwa [show {ω : Ω | ¬ 0 < Γ ω} = Γ ⁻¹' Set.Iic 0 by ext; simp [not_lt]]
  have hθ_tendsto : Tendsto θ_lp atTop (𝓝 (hmem₀.toLp θ₀_fn)) := by
    refine tendsto_Lp_of_dominated_ae hθ_memLp hmem₀ (memLp_const (2 * Rθ))
      (fun k ↦ (hθ_bdd k).and hθ₀_bdd |>.mono fun ω ⟨_, h2⟩ ↦ ?_) (hΓ_pos.mono fun ω hω ↦ ?_)
    · have h2' : ‖θ₀_fn ω‖ ≤ Rθ := h2.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (norm_sub_le _ _).trans (by linarith)
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlam_tendsto (Γ ω) hω
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hlt : lam k < Γ ω := by simpa [Real.dist_eq, abs_of_pos (hlam_pos k)] using hN k hk
      have hAω : ω ∉ A k := fun h ↦ by have : Γ ω < lam k / 2 := h; linarith [hlam_pos k]
      have hBω : ω ∉ B k := fun h ↦ not_lt_of_ge hlt.le h.2
      have hCω : ω ∈ C k := hlt.le
      simp [θ_fn, Set.indicator_of_notMem hAω, Set.indicator_of_notMem hBω,
        Set.indicator_of_mem hCω]
  have hμ_tendsto : Tendsto μ_k atTop (𝓝 μ) := by
    have hμ_eq : wassersteinLawOfLp P (hmem₀.toLp θ₀_fn) = μ := wassersteinLawOfLp_toLp P hmem₀
    rw [← hμ_eq]; exact (continuous_wassersteinLawOfLp P).tendsto _ |>.comp hθ_tendsto
  have hθ_lp_bdd : ∀ k, ∃ R, ∀ᵐ ω ∂P, ‖θ_lp k ω‖ ≤ R := fun k ↦
    ⟨Rθ, (hθ_memLp k).coeFn_toLp.mp ((hθ_bdd k).mono fun ω h1 h2 ↦ by
      rw [show θ_lp k ω = θ_fn k ω from h2]; exact h1)⟩
  have hind_memLp : ∀ (S : Set Ω), MeasurableSet S → ∀ (w : E(d)),
      MemLp (S.indicator fun _ ↦ w) 2 P := fun S hS w ↦
    memLp_indicator_const 2 hS.nullMeasurableSet w (Or.inr (measure_ne_top P S))
  have hind_bdd : ∀ (S : Set Ω) (hS : MeasurableSet S) (w : E(d)),
      ∃ R, ∀ᵐ ω ∂P, ‖((hind_memLp S hS w).toLp _) ω‖ ≤ R := fun S hS w ↦
    ⟨‖w‖, (hind_memLp S hS w).coeFn_toLp.mono fun ω hω ↦ by
      rw [hω]; by_cases h : ω ∈ S <;> simp [h]⟩
  have heval_prod : ∀ (k : ℕ) (S₁ S₂ : Set Ω), MeasurableSet S₁ → MeasurableSet S₂ →
      ∀ (z₁ z₂ w₁ w₂ : E(d)),
      (∀ ω ∈ S₁, θ_fn k ω = z₁) → (∀ ω ∈ S₂, θ_fn k ω = z₂) →
      P.real S₁ = lam k / 2 → P.real S₂ = lam k / 2 →
      ∀ (η' ζ' : Lp (E(d)) 2 P),
      (η' : Ω → E(d)) =ᵐ[P] S₁.indicator (fun _ ↦ w₁) →
      (ζ' : Ω → E(d)) =ᵐ[P] S₂.indicator (fun _ ↦ w₂) →
      (∫ p, ⟪η' p.1, Matrix.toEuclideanLin (d2f (μ_k k) (θ_lp k p.1) (θ_lp k p.2))
        (ζ' p.2)⟫ ∂(P.prod P)) =
        (lam k / 2) ^ 2 * ⟪w₁, Matrix.toEuclideanLin (d2f (μ_k k) z₁ z₂) w₂⟫ := by
    intro k S₁ S₂ hS₁ hS₂ z₁ z₂ w₁ w₂ hz₁ hz₂ hPS₁ hPS₂ η' ζ' hη' hζ'
    have hae1 : ∀ᵐ p : Ω × Ω ∂(P.prod P),
        η' p.1 = S₁.indicator (fun _ ↦ w₁) p.1 ∧ θ_lp k p.1 = θ_fn k p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (hη'.and (hθ_memLp k).coeFn_toLp)
    have hae2 : ∀ᵐ p : Ω × Ω ∂(P.prod P),
        ζ' p.2 = S₂.indicator (fun _ ↦ w₂) p.2 ∧ θ_lp k p.2 = θ_fn k p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (hζ'.and (hθ_memLp k).coeFn_toLp)
    have hae : (fun p : Ω × Ω ↦
        ⟪η' p.1, Matrix.toEuclideanLin (d2f (μ_k k) (θ_lp k p.1) (θ_lp k p.2)) (ζ' p.2)⟫)
        =ᵐ[P.prod P]
        (S₁ ×ˢ S₂).indicator
          (fun _ ↦ ⟪w₁, Matrix.toEuclideanLin (d2f (μ_k k) z₁ z₂) w₂⟫) := by
      filter_upwards [hae1, hae2] with p ⟨hη1, hθ1⟩ ⟨hζ2, hθ2⟩
      by_cases hp1 : p.1 ∈ S₁ <;> by_cases hp2 : p.2 ∈ S₂ <;>
        simp [hη1, hζ2, hθ1, hθ2, hp1, hp2, hz₁ p.1, hz₂ p.2]
    rw [integral_congr_ae hae, integral_indicator_const _ (hS₁.prod hS₂), smul_eq_mul,
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      hPS₁, hPS₂, sq]
  refine ⟨matrix_eq_of_forall_inner_toEuclideanLin_eq fun u v ↦ ?_,
    matrix_eq_of_forall_inner_toEuclideanLin_eq fun u v ↦ ?_⟩
  · rw [inner_toEuclideanLin_transpose]
    have hdiv_k : ∀ k : ℕ,
        ⟪u, Matrix.toEuclideanLin (dxdf (μ_k k) x) v⟫ +
          (lam k / 2) * ⟪u, Matrix.toEuclideanLin (d2f (μ_k k) x x) v⟫ =
        ⟪v, Matrix.toEuclideanLin (dxdf (μ_k k) x) u⟫ +
          (lam k / 2) * ⟪v, Matrix.toEuclideanLin (d2f (μ_k k) x x) u⟫ := fun k ↦ by
      let η_k := (hind_memLp (A k) (hA_meas k) u).toLp _
      let ζ_k := (hind_memLp (A k) (hA_meas k) v).toLp _
      have hsch := lions_c2_schwarz_bounded hf (θ_lp k) η_k ζ_k
        (hθ_lp_bdd k) (hind_bdd (A k) (hA_meas k) u) (hind_bdd (A k) (hA_meas k) v)
      have h1 : ∀ (w₁ w₂ : E(d)) (η' ζ' : Lp (E(d)) 2 P),
          (η' : Ω → E(d)) =ᵐ[P] (A k).indicator (fun _ ↦ w₁) →
          (ζ' : Ω → E(d)) =ᵐ[P] (A k).indicator (fun _ ↦ w₂) →
          (∫ ω, ⟪η' ω, Matrix.toEuclideanLin (dxdf (μ_k k) (θ_lp k ω)) (ζ' ω)⟫ ∂P) =
            (lam k / 2) * ⟪w₁, Matrix.toEuclideanLin (dxdf (μ_k k) x) w₂⟫ := by
        intro w₁ w₂ η' ζ' hη' hζ'
        have hae : (fun ω ↦ ⟪η' ω, Matrix.toEuclideanLin (dxdf (μ_k k) (θ_lp k ω)) (ζ' ω)⟫) =ᵐ[P]
            (A k).indicator (fun _ ↦ ⟪w₁, Matrix.toEuclideanLin (dxdf (μ_k k) x) w₂⟫) := by
          filter_upwards [hη', hζ', (hθ_memLp k).coeFn_toLp] with ω h1' h2' h3'
          have h3'' : θ_lp k ω = θ_fn k ω := h3'
          by_cases hω : ω ∈ A k <;> simp [h1', h2', h3'', hω, hval_A k ω]
        rw [integral_congr_ae hae, integral_indicator_const _ (hA_meas k), smul_eq_mul, hPA k]
      rw [h1 u v η_k ζ_k (hind_memLp (A k) (hA_meas k) u).coeFn_toLp
            (hind_memLp (A k) (hA_meas k) v).coeFn_toLp,
          heval_prod k (A k) (A k) (hA_meas k) (hA_meas k) x x u v (hval_A k) (hval_A k)
            (hPA k) (hPA k) η_k ζ_k (hind_memLp (A k) (hA_meas k) u).coeFn_toLp
            (hind_memLp (A k) (hA_meas k) v).coeFn_toLp,
          h1 v u ζ_k η_k (hind_memLp (A k) (hA_meas k) v).coeFn_toLp
            (hind_memLp (A k) (hA_meas k) u).coeFn_toLp,
          heval_prod k (A k) (A k) (hA_meas k) (hA_meas k) x x v u (hval_A k) (hval_A k)
            (hPA k) (hPA k) ζ_k η_k (hind_memLp (A k) (hA_meas k) v).coeFn_toLp
            (hind_memLp (A k) (hA_meas k) u).coeFn_toLp] at hsch
      exact mul_left_cancel₀ (half_pos (hlam_pos k)).ne' (by linarith)
    have hlim : ∀ w₁ w₂ : E(d), Tendsto (fun k : ℕ ↦
        ⟪w₁, Matrix.toEuclideanLin (dxdf (μ_k k) x) w₂⟫ +
          (lam k / 2) * ⟪w₁, Matrix.toEuclideanLin (d2f (μ_k k) x x) w₂⟫) atTop
        (𝓝 (⟪w₁, Matrix.toEuclideanLin (dxdf μ x) w₂⟫ +
          (0 / 2) * ⟪w₁, Matrix.toEuclideanLin (d2f μ x x) w₂⟫)) := fun w₁ w₂ ↦
      ((continuous_toEuclideanLin_inner (hf.2.2.2.1.comp (continuous_id.prodMk continuous_const))
        continuous_const continuous_const).tendsto μ |>.comp hμ_tendsto).add
        ((hlam_tendsto.div_const 2).mul
          ((continuous_toEuclideanLin_inner
            (hf.2.2.2.2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
            continuous_const continuous_const).tendsto μ |>.comp hμ_tendsto))
    simpa using (tendsto_nhds_unique (hlim u v) ((hlim v u).congr fun k ↦ (hdiv_k k).symm)).symm
  · rw [inner_toEuclideanLin_transpose]
    have hdiv_k : ∀ k : ℕ,
        ⟪u, Matrix.toEuclideanLin (d2f (μ_k k) x y) v⟫ =
        ⟪v, Matrix.toEuclideanLin (d2f (μ_k k) y x) u⟫ := fun k ↦ by
      let η_k := (hind_memLp (A k) (hA_meas k) u).toLp _
      let ζ_k := (hind_memLp (B k) (hB_meas k) v).toLp _
      have hsch := lions_c2_schwarz_bounded hf (θ_lp k) η_k ζ_k
        (hθ_lp_bdd k) (hind_bdd (A k) (hA_meas k) u) (hind_bdd (B k) (hB_meas k) v)
      have h1_zero : ∀ (S₁ S₂ : Set Ω) (w₁ w₂ : E(d)) (η' ζ' : Lp (E(d)) 2 P),
          Disjoint S₁ S₂ →
          (η' : Ω → E(d)) =ᵐ[P] S₁.indicator (fun _ ↦ w₁) →
          (ζ' : Ω → E(d)) =ᵐ[P] S₂.indicator (fun _ ↦ w₂) →
          (∫ ω, ⟪η' ω, Matrix.toEuclideanLin (dxdf (μ_k k) (θ_lp k ω)) (ζ' ω)⟫ ∂P) = 0 := by
        intro S₁ S₂ w₁ w₂ η' ζ' hdisj hη' hζ'
        have hae : (fun ω ↦ ⟪η' ω, Matrix.toEuclideanLin (dxdf (μ_k k) (θ_lp k ω)) (ζ' ω)⟫)
            =ᵐ[P] 0 := by
          filter_upwards [hη', hζ'] with ω h1' h2'
          by_cases hω1 : ω ∈ S₁
          · simp [h1', h2', Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hω1)]
          · simp [h1', Set.indicator_of_notMem hω1]
        rw [integral_congr_ae hae, Pi.zero_def, integral_zero]
      rw [h1_zero (A k) (B k) u v η_k ζ_k (hAB_disj k)
            (hind_memLp (A k) (hA_meas k) u).coeFn_toLp
            (hind_memLp (B k) (hB_meas k) v).coeFn_toLp,
          h1_zero (B k) (A k) v u ζ_k η_k (hAB_disj k).symm
            (hind_memLp (B k) (hB_meas k) v).coeFn_toLp
            (hind_memLp (A k) (hA_meas k) u).coeFn_toLp,
          zero_add, zero_add,
          heval_prod k (A k) (B k) (hA_meas k) (hB_meas k) x y u v (hval_A k) (hval_B k)
            (hPA k) (hPB k) η_k ζ_k (hind_memLp (A k) (hA_meas k) u).coeFn_toLp
            (hind_memLp (B k) (hB_meas k) v).coeFn_toLp,
          heval_prod k (B k) (A k) (hB_meas k) (hA_meas k) y x v u (hval_B k) (hval_A k)
            (hPB k) (hPA k) ζ_k η_k (hind_memLp (B k) (hB_meas k) v).coeFn_toLp
            (hind_memLp (A k) (hA_meas k) u).coeFn_toLp] at hsch
      exact mul_left_cancel₀ (sq_pos_of_pos (half_pos (hlam_pos k))).ne' hsch
    have hc : ∀ a b : E(d), ∀ w₁ w₂ : E(d),
        Continuous (fun ν : P₂(d) ↦ ⟪w₁, Matrix.toEuclideanLin (d2f ν a b) w₂⟫) := fun _ _ _ _ ↦
      continuous_toEuclideanLin_inner
        (hf.2.2.2.2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
        continuous_const continuous_const
    exact (tendsto_nhds_unique ((hc x y u v).tendsto μ |>.comp hμ_tendsto)
      (((hc y x v u).tendsto μ |>.comp hμ_tendsto).congr fun k ↦ (hdiv_k k).symm)).symm

/-- Combined Hessian symmetry theorem on a rich probability space: both `(dxdf μ x).transpose =
dxdf μ x` and `(d2f μ y x).transpose = d2f μ x y` hold for all `μ : P₂(d)` and `x, y : E(d)`. -/
private lemma lions_hessian_symm_aux {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} (hRich : IsRichSubSigmaAlgebra P 𝒢 d)
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : @IsLionsC2On Ω mΩ d P hRich.isProbabilityMeasure f df dxdf d2f)
    (μ : P₂(d)) (x y : E(d)) :
    (dxdf μ x).transpose = dxdf μ x ∧ (d2f μ y x).transpose = d2f μ x y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor <;> (ext i; exact i.elim0)
  · have hP : IsProbabilityMeasure P := hRich.isProbabilityMeasure
    obtain ⟨θ₀, hθ₀_measG, hθ₀_memLp, hθ₀_law⟩ := hRich.exists_law μ
    have hθ₀_meas : Measurable θ₀ := hθ₀_measG.mono hRich.le le_rfl
    obtain ⟨Γ, hΓ_measG, hΓ_law⟩ := hRich.exists_uniform_Icc hd
    have hΓ_meas : Measurable Γ := hΓ_measG.mono hRich.le le_rfl
    let S_M : ℕ → Set Ω := fun M ↦ {ω | ‖θ₀ ω‖ ≤ (M : ℝ)}
    have hSM_meas : ∀ M : ℕ, MeasurableSet (S_M M) := fun M ↦
      measurableSet_le hθ₀_meas.norm measurable_const
    let θ_trunc : ℕ → Ω → E(d) := fun M ↦ (S_M M).indicator θ₀
    have htrunc_meas : ∀ M : ℕ, Measurable (θ_trunc M) := fun M ↦
      hθ₀_meas.indicator (hSM_meas M)
    have htrunc_bdd : ∀ M : ℕ, ∀ᵐ ω ∂P, ‖θ_trunc M ω‖ ≤ (M : ℝ) := fun M ↦
      .of_forall fun ω ↦ by
        by_cases hω : ω ∈ S_M M
        · simp only [θ_trunc, Set.indicator_of_mem hω]; exact hω
        · simp only [θ_trunc, Set.indicator_of_notMem hω, norm_zero]; exact Nat.cast_nonneg M
    have htrunc_memLp : ∀ M : ℕ, MemLp (θ_trunc M) 2 P := fun M ↦
      MemLp.of_bound (htrunc_meas M).aestronglyMeasurable M (htrunc_bdd M)
    let μ_M : ℕ → P₂(d) := fun M ↦ wassersteinLaw P (θ_trunc M) (htrunc_memLp M)
    have hsymm_M : ∀ M : ℕ,
        (dxdf (μ_M M) x).transpose = dxdf (μ_M M) x ∧
          (d2f (μ_M M) y x).transpose = d2f (μ_M M) x y := fun M ↦
      lions_hessian_symm_of_bounded_indep hf (htrunc_meas M) (htrunc_bdd M) hΓ_meas hΓ_law x y
    have htrunc_tendsto : Tendsto (fun M ↦ (htrunc_memLp M).toLp (θ_trunc M)) atTop
        (𝓝 (hθ₀_memLp.toLp θ₀)) := by
      refine tendsto_Lp_of_dominated_ae htrunc_memLp hθ₀_memLp hθ₀_memLp.norm
        (fun M ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq ?_)
      · by_cases hω : ω ∈ S_M M
        · simp only [θ_trunc, Set.indicator_of_mem hω, sub_self, norm_zero]
          exact norm_nonneg _
        · simp only [θ_trunc, Set.indicator_of_notMem hω, zero_sub, norm_neg, le_refl]
      · obtain ⟨N, hN⟩ := exists_nat_ge ‖θ₀ ω‖
        filter_upwards [eventually_ge_atTop N] with M hM
        exact Set.indicator_of_mem (hN.trans (Nat.cast_le.2 hM)) _
    have hμ_eq : wassersteinLaw P θ₀ hθ₀_memLp = μ :=
      TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
        rw [wassersteinLaw_toMeasure, hθ₀_law]
    have hμM_tendsto : Tendsto μ_M atTop (𝓝 μ) := by
      have heq_M : ∀ M, μ_M M = wassersteinLawOfLp P ((htrunc_memLp M).toLp (θ_trunc M)) :=
        fun M ↦ (wassersteinLawOfLp_toLp P (htrunc_memLp M)).symm
      change Tendsto (fun M ↦ μ_M M) atTop (𝓝 μ)
      simp_rw [heq_M]
      rw [← hμ_eq, ← wassersteinLawOfLp_toLp P hθ₀_memLp]
      exact (continuous_wassersteinLawOfLp P).tendsto _ |>.comp htrunc_tendsto
    constructor
    · ext i j
      have hc_ij : Continuous (fun ν : P₂(d) ↦ dxdf ν x i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp
          (hf.2.2.2.1.comp (continuous_id.prodMk continuous_const)))
      have hc_ji : Continuous (fun ν : P₂(d) ↦ dxdf ν x j i) :=
        (continuous_apply i).comp ((continuous_apply j).comp
          (hf.2.2.2.1.comp (continuous_id.prodMk continuous_const)))
      exact tendsto_nhds_unique (hc_ji.tendsto μ |>.comp hμM_tendsto)
        ((hc_ij.tendsto μ |>.comp hμM_tendsto).congr fun M ↦ by
          simpa [Matrix.transpose_apply] using (congrFun (congrFun (hsymm_M M).1 i) j).symm)
    · ext i j
      have hc_ij : Continuous (fun ν : P₂(d) ↦ d2f ν x y i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp
          (hf.2.2.2.2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
      have hc_ji : Continuous (fun ν : P₂(d) ↦ d2f ν y x j i) :=
        (continuous_apply i).comp ((continuous_apply j).comp
          (hf.2.2.2.2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
      exact tendsto_nhds_unique (hc_ji.tendsto μ |>.comp hμM_tendsto)
        ((hc_ij.tendsto μ |>.comp hμM_tendsto).congr fun M ↦ by
          simpa [Matrix.transpose_apply] using (congrFun (congrFun (hsymm_M M).2 i) j).symm)

/-- **Symmetry of the spatial Jacobian of the first Lions derivative**: for any functional
$f \in \mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ on a probability space $(Ω, \mathcal{F}, P)$
supporting a $d$-rich sub-$\sigma$-algebra $\mathcal{G}$, $\partial_x \partial_\mu f(\mu; x)$
is symmetric for every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ and $x \in \mathbb{R}^d$. -/
theorem lions_dx_dmu_transpose_eq {Ω : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hRich : IsRichSubSigmaAlgebra P 𝒢 d)
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f) (μ : P₂(d)) (x : E(d)) :
    (dxdf μ x).transpose = dxdf μ x :=
  (lions_hessian_symm_aux hRich hf μ x x).1

/-- **Variable-exchange transpose symmetry of the second Lions derivative**: for any functional
$f \in \mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ on a probability space $(Ω, \mathcal{F}, P)$
supporting a $d$-rich sub-$\sigma$-algebra $\mathcal{G}$, we have
$(\partial_\mu^2 f(\mu; y, x))^\top = \partial_\mu^2 f(\mu; x, y)$ for all
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$ and $x, y \in \mathbb{R}^d$. -/
theorem lions_dmu2_transpose_eq {Ω : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hRich : IsRichSubSigmaAlgebra P 𝒢 d)
    {f : P₂(d) → ℝ} {df : P₂(d) → E(d) → E(d)} {dxdf : P₂(d) → E(d) → M(d)}
    {d2f : P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsC2On P f df dxdf d2f) (μ : P₂(d)) (x y : E(d)) :
    (d2f μ y x).transpose = d2f μ x y :=
  (lions_hessian_symm_aux hRich hf μ x y).2

/-- One-dimensional scalar specialization of `lions_dmu2_transpose_eq` (`d = 1`):
$\partial_\mu^2 f(\mu; x, y)_{0, 0} = \partial_\mu^2 f(\mu; y, x)_{0, 0}$. -/
theorem lions_dmu2_swap_dim1 {Ω : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hRich : IsRichSubSigmaAlgebra P 𝒢 1)
    {f : P₂(1) → ℝ} {df : P₂(1) → E(1) → E(1)} {dxdf : P₂(1) → E(1) → M(1)}
    {d2f : P₂(1) → E(1) → E(1) → M(1)}
    (hf : IsLionsC2On P f df dxdf d2f) (μ : P₂(1)) (x y : E(1)) :
    d2f μ x y 0 0 = d2f μ y x 0 0 := by
  have h := congrFun (congrFun (lions_dmu2_transpose_eq hRich hf μ x y) 0) 0
  simpa [Matrix.transpose_apply] using h.symm

end HessianSymmetry

end PaperLib.ProbabilityTheory
