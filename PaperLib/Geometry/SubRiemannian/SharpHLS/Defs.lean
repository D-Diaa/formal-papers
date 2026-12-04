module

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.CayleyTransform

import PaperLib.Analysis.MetricMeasure.RieszPotential
import PaperLib.Analysis.MvPolynomial.SphericalRieszKernel

/-!
# Sharp Hardy–Littlewood–Sobolev Constants, Bubble Profiles, and Attainment on CR Heisenberg Groups

This module develops the standard Lean axioms analytic and geometric infrastructure for the sharp
Hardy–Littlewood–Sobolev (HLS) inequality of Frank and Lieb on the $(2n + 1)$-dimensional CR
Heisenberg group `CRHeisenberg n` of homogeneous dimension $Q_n = 2n + 2$:

1. **Critical HLS exponent, sharp Frank–Lieb constant, and extremal bubble pairs**:
   `CRHeisenberg.hlsExp`, `CRHeisenberg.frankLiebConst`, `CRHeisenberg.frankLiebProfile`, and the
   optimizer-pair predicate `CRHeisenberg.IsFrankLiebOptimizerPair`, together with positivity,
   endpoint $d = 0$ evaluations, $n \ge 1$ integer-power specialization, and continuity.
2. **Product integrability, Fubini equivalence, and conformal scaling covariance**:
   Bochner integrability of
   $(\eta, \xi) \mapsto \overline{f(\eta)}\,g(\xi)\,\|\eta^{-1}\xi\|_K^{-d}$ on
   $\mathbb{H}^n \times \mathbb{H}^n$ for all $f, g \in L^p(\mathbb{H}^n; \mathbb{C})$ via the
   Ahlfors $Q_n$-regular HLS theorem, Fubini equality with the iterated integral, and exact scaling
   laws under left translations and Carnot dilations.
3. **Exact bubble $L^p$ norm, self-pairing evaluation, and sharp-constant attainment**:
   closed-form evaluation of $\|H_{n, d}\|_{L^p}^p = \frac{\pi^{n + 1}}{2^{2n} n!}$ via the CR
   Cayley Jacobian and of the self-pairing of $H_{n, d}$ via the Branson–Fontana–Morpurgo spherical
   Riesz eigenvalue at bidegree $(0, 0)$, yielding exact equality for every Frank–Lieb optimizer
   pair and the optimality lower bound $C_{\mathrm{FL}}(n, d) \le C$.
4. **Endpoint $d = 0$ base case and hypothesis-sharpness counterexamples**:
   the unconditional sharp $L^1$ inequality at $d = 0$, failure of bubble rigidity at $d = 0$ on
   the Korányi unit-ball indicator, and nonexistence of any finite HLS bound on $L^q(\mathbb{H}^n)$
   whenever $q \ne p_{n, d}$.

## Main declarations

- `CRHeisenberg.hlsExp`, `CRHeisenberg.frankLiebConst`, `CRHeisenberg.frankLiebProfile`,
  `CRHeisenberg.IsFrankLiebOptimizerPair`: critical HLS exponent, sharp Frank–Lieb constant,
  canonical extremal profile, and complex bubble optimizer-pair predicate.
- `CRHeisenberg.integrable_frankLiebKernel_prod`, `CRHeisenberg.integral_prod_frankLiebKernel_eq`,
  `CRHeisenberg.eLpNorm_comp_mul_left_dilation`,
  `CRHeisenberg.integral_frankLiebKernel_comp_mul_left_dilation`: product-measure integrability,
  Fubini equivalence, and left-translation / Carnot-dilation covariance.
- `CRHeisenberg.memLp_frankLiebProfile`, `CRHeisenberg.eLpNorm_frankLiebProfile_eq`,
  `CRHeisenberg.toReal_eLpNorm_frankLiebProfile_rpow_eq`,
  `CRHeisenberg.memLp_const_mul_frankLiebProfile_dilation`,
  `CRHeisenberg.eLpNorm_const_mul_frankLiebProfile_dilation`,
  `CRHeisenberg.integral_frankLiebProfile_self_eq`,
  `CRHeisenberg.norm_integral_eq_frankLiebConst_of_isFrankLiebOptimizerPair`,
  `CRHeisenberg.frankLiebConst_le_of_forall_hls_bound`: exact bubble norms, spherical Riesz
  self-pairing evaluation, optimizer attainment, and sharp-constant optimality.
- `CRHeisenberg.norm_integral_le_frankLiebConst_zero`,
  `CRHeisenberg.exists_eq_at_zero_not_isFrankLiebOptimizerPair`,
  `CRHeisenberg.not_exists_hls_bound_of_ne_hlsExp`: endpoint $d = 0$ inequality, endpoint bubble
  rigidity counterexample, and critical-exponent scaling sharpness.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal

namespace CRHeisenberg

/-! ### 1. Critical Exponent, Sharp Frank–Lieb Constant, and Extremal Bubble Profiles -/

section Definitions

private lemma homogDim_cast_pos (n : ℕ) : (0 : ℝ) < (homogDim n : ℝ) := by
  rw [homogDim_def]; positivity

private lemma homogDim_cast_eq (n : ℕ) : (homogDim n : ℝ) = 2 * ((n : ℝ) + 1) := by
  rw [homogDim_def]; push_cast; ring

/-- The critical **Hardy–Littlewood–Sobolev exponent**
$p_{n, d} = \frac{2 Q_n}{2 Q_n - d}$ on `CRHeisenberg n`, where $Q_n = 2n + 2$. -/
noncomputable def hlsExp (n : ℕ) (d : ℝ) : ℝ :=
  2 * (homogDim n : ℝ) / (2 * (homogDim n : ℝ) - d)

/-- Definitional unfolding of `CRHeisenberg.hlsExp`. -/
theorem hlsExp_def (n : ℕ) (d : ℝ) :
    hlsExp n d = 2 * (homogDim n : ℝ) / (2 * (homogDim n : ℝ) - d) := rfl

/-- At the endpoint $d = 0$, the critical HLS exponent equals $1$. -/
@[simp, grind =]
theorem hlsExp_zero (n : ℕ) : hlsExp n 0 = 1 := by
  have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
  rw [hlsExp_def, sub_zero, div_self (by positivity)]

/-- For $0 < d < Q_n$, the critical HLS exponent satisfies $1 < p_{n, d}$. -/
theorem one_lt_hlsExp {n : ℕ} {d : ℝ} (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) :
    1 < hlsExp n d := by
  have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
  rw [hlsExp_def, one_lt_div (by linarith)]
  linarith

/-- For $d < Q_n$, the critical HLS exponent satisfies $p_{n, d} < 2$. -/
theorem hlsExp_lt_two {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    hlsExp n d < 2 := by
  have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
  rw [hlsExp_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For $d < Q_n$, the critical HLS exponent is strictly positive. -/
theorem hlsExp_pos {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    0 < hlsExp n d := by
  have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
  rw [hlsExp_def]
  exact div_pos (by positivity) (by linarith)

/-- The **sharp Frank–Lieb constant** on `CRHeisenberg n`:
$$C_{\mathrm{FL}}(n, d)
  = \left(\frac{\pi^{n + 1}}{2^{n - 1} n!}\right)^{d / Q_n}
    \frac{n!\,\Gamma\bigl(\frac{Q_n - d}{2}\bigr)}{\Gamma\bigl(\frac{2 Q_n - d}{4}\bigr)^2}.$$ -/
noncomputable def frankLiebConst (n : ℕ) (d : ℝ) : ℝ :=
  (Real.pi ^ (n + 1) / ((2 : ℝ) ^ ((n : ℝ) - 1) * (n ! : ℝ))) ^ (d / (homogDim n : ℝ)) *
    ((n ! : ℝ) * Real.Gamma (((homogDim n : ℝ) - d) / 2) /
      Real.Gamma ((2 * (homogDim n : ℝ) - d) / 4) ^ 2)

/-- Definitional unfolding of `CRHeisenberg.frankLiebConst`. -/
theorem frankLiebConst_def (n : ℕ) (d : ℝ) :
    frankLiebConst n d =
      (Real.pi ^ (n + 1) / ((2 : ℝ) ^ ((n : ℝ) - 1) * (n ! : ℝ))) ^ (d / (homogDim n : ℝ)) *
        ((n ! : ℝ) * Real.Gamma (((homogDim n : ℝ) - d) / 2) /
          Real.Gamma ((2 * (homogDim n : ℝ) - d) / 4) ^ 2) := rfl

/-- For $d < Q_n$, the Frank–Lieb constant $C_{\mathrm{FL}}(n, d)$ is strictly positive. -/
theorem frankLiebConst_pos {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    0 < frankLiebConst n d := by
  have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
  have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hbase : 0 < Real.pi ^ (n + 1) / ((2 : ℝ) ^ ((n : ℝ) - 1) * (n ! : ℝ)) :=
    div_pos (pow_pos Real.pi_pos _) (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hfac)
  rw [frankLiebConst_def]
  exact mul_pos (Real.rpow_pos_of_pos hbase _)
    (div_pos (mul_pos hfac (Real.Gamma_pos_of_pos (by linarith)))
      (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))))

/-- At the endpoint $d = 0$, the Frank–Lieb constant equals $1$. -/
@[simp, grind =]
theorem frankLiebConst_zero (n : ℕ) : frankLiebConst n 0 = 1 := by
  rw [frankLiebConst_def, zero_div, Real.rpow_zero, one_mul, sub_zero, sub_zero, homogDim_cast_eq,
    show 2 * ((n : ℝ) + 1) / 2 = (n : ℝ) + 1 by ring,
    show 2 * (2 * ((n : ℝ) + 1)) / 4 = (n : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial, sq]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  exact div_self (mul_ne_zero hfac hfac)

/-- For $n \ge 1$, the real power $2^{(n : \mathbb{R}) - 1}$ in `frankLiebConst n d` agrees with
the natural power $2^{n - 1}$. -/
theorem frankLiebConst_of_one_le {n : ℕ} (hn : 1 ≤ n) (d : ℝ) :
    frankLiebConst n d =
      (Real.pi ^ (n + 1) / ((2 : ℝ) ^ (n - 1) * (n ! : ℝ))) ^ (d / (homogDim n : ℝ)) *
        ((n ! : ℝ) * Real.Gamma (((homogDim n : ℝ) - d) / 2) /
          Real.Gamma ((2 * (homogDim n : ℝ) - d) / 4) ^ 2) := by
  rw [frankLiebConst_def,
    show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
    Real.rpow_natCast]

/-- The canonical **Frank–Lieb extremal bubble profile**
$H_{n, d}(z, t) = \bigl((1 + \|z\|^2)^2 + t^2\bigr)^{-(2 Q_n - d)/4}$ on `CRHeisenberg n`. -/
noncomputable def frankLiebProfile (n : ℕ) (d : ℝ) (η : CRHeisenberg n) : ℝ :=
  ((1 + ‖η.horiz‖ ^ 2) ^ 2 + η.vert ^ 2) ^ (-(2 * (homogDim n : ℝ) - d) / 4)

/-- Definitional unfolding of `CRHeisenberg.frankLiebProfile`. -/
theorem frankLiebProfile_def (n : ℕ) (d : ℝ) (η : CRHeisenberg n) :
    frankLiebProfile n d η =
      ((1 + ‖η.horiz‖ ^ 2) ^ 2 + η.vert ^ 2) ^ (-(2 * (homogDim n : ℝ) - d) / 4) := rfl

/-- Representation of `frankLiebProfile` as a real power of `CRHeisenberg.cayleyRho`. -/
theorem frankLiebProfile_eq_cayleyRho_rpow (n : ℕ) (d : ℝ) (η : CRHeisenberg n) :
    frankLiebProfile n d η = η.cayleyRho ^ (-(2 * (homogDim n : ℝ) - d) / 4) := by
  rw [frankLiebProfile_def, cayleyRho_def]

/-- Strict positivity of `frankLiebProfile` everywhere on `CRHeisenberg n`. -/
theorem frankLiebProfile_pos (n : ℕ) (d : ℝ) (η : CRHeisenberg n) :
    0 < frankLiebProfile n d η := by
  rw [frankLiebProfile_eq_cayleyRho_rpow]
  exact Real.rpow_pos_of_pos (cayleyRho_pos η) _

/-- Nonvanishing of `frankLiebProfile` everywhere on `CRHeisenberg n`. -/
theorem frankLiebProfile_ne_zero (n : ℕ) (d : ℝ) (η : CRHeisenberg n) :
    frankLiebProfile n d η ≠ 0 :=
  (frankLiebProfile_pos n d η).ne'

/-- Continuity of `frankLiebProfile n d` on `CRHeisenberg n`. -/
theorem continuous_frankLiebProfile (n : ℕ) (d : ℝ) : Continuous (frankLiebProfile n d) := by
  have hrho : Continuous (cayleyRho (n := n)) := by
    rw [show cayleyRho (n := n) = fun η ↦ (1 + ‖η.horiz‖ ^ 2) ^ 2 + η.vert ^ 2 from
      funext cayleyRho_def]
    exact (((continuous_const.add (continuous_horiz.norm.pow 2)).pow 2).add (continuous_vert.pow 2))
  rw [show frankLiebProfile n d = fun η ↦ η.cayleyRho ^ (-(2 * (homogDim n : ℝ) - d) / 4) from
    funext (frankLiebProfile_eq_cayleyRho_rpow n d)]
  exact hrho.rpow_const fun η ↦ Or.inl (cayleyRho_pos η).ne'

/-- Predicate characterizing **Frank–Lieb optimizer pairs** $(f, g)$ on `CRHeisenberg n`:
either $f = 0$ Haar-a.e., $g = 0$ Haar-a.e., or $(f, g)$ coincides Haar-a.e. with a common
left-translated and Carnot-dilated bubble pair
$\bigl(c\,H_{n, d}(\delta_{\bar{\delta}}(a^{-1}\eta)),\,
  c'\,H_{n, d}(\delta_{\bar{\delta}}(a^{-1}\xi))\bigr)$ with $\bar{\delta} > 0$. -/
def IsFrankLiebOptimizerPair (n : ℕ) (d : ℝ) (f g : CRHeisenberg n → ℂ) : Prop :=
  (f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
    (g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
    ∃ (c c' : ℂ) (δ : ℝ) (a : CRHeisenberg n),
      0 < δ ∧
      f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
        (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ)) ∧
      g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
        (fun ξ ↦ c' * (frankLiebProfile n d (dilation δ (a⁻¹ * ξ)) : ℂ))

/-- Definitional unfolding of `CRHeisenberg.IsFrankLiebOptimizerPair`. -/
theorem isFrankLiebOptimizerPair_def (n : ℕ) (d : ℝ) (f g : CRHeisenberg n → ℂ) :
    IsFrankLiebOptimizerPair n d f g =
      ((f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
        (g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
        ∃ (c c' : ℂ) (δ : ℝ) (a : CRHeisenberg n),
          0 < δ ∧
          f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
            (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ)) ∧
          g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
            (fun ξ ↦ c' * (frankLiebProfile n d (dilation δ (a⁻¹ * ξ)) : ℂ))) := rfl

/-- Logical characterization of `CRHeisenberg.IsFrankLiebOptimizerPair`. -/
@[simp, grind =]
theorem isFrankLiebOptimizerPair_iff {n : ℕ} {d : ℝ} {f g : CRHeisenberg n → ℂ} :
    IsFrankLiebOptimizerPair n d f g ↔
      (f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
        (g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
        ∃ (c c' : ℂ) (δ : ℝ) (a : CRHeisenberg n),
          0 < δ ∧
          f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
            (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ)) ∧
          g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
            (fun ξ ↦ c' * (frankLiebProfile n d (dilation δ (a⁻¹ * ξ)) : ℂ)) := Iff.rfl

/-- Almost-everywhere congruence invariance of `IsFrankLiebOptimizerPair`. -/
theorem IsFrankLiebOptimizerPair.congr_ae {n : ℕ} {d : ℝ} {f f' g g' : CRHeisenberg n → ℂ}
    (h : IsFrankLiebOptimizerPair n d f g)
    (hf : f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] f')
    (hg : g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] g') :
    IsFrankLiebOptimizerPair n d f' g' := by
  rcases h with hf0 | hg0 | ⟨c, c', δ, a, hδ, hfb, hgb⟩
  · exact Or.inl (hf.symm.trans hf0)
  · exact Or.inr (Or.inl (hg.symm.trans hg0))
  · exact Or.inr (Or.inr ⟨c, c', δ, a, hδ, hf.symm.trans hfb, hg.symm.trans hgb⟩)

/-- Symmetry of `IsFrankLiebOptimizerPair` under swapping `(f, g)`. -/
theorem IsFrankLiebOptimizerPair.symm {n : ℕ} {d : ℝ} {f g : CRHeisenberg n → ℂ}
    (h : IsFrankLiebOptimizerPair n d f g) :
    IsFrankLiebOptimizerPair n d g f := by
  rcases h with hf0 | hg0 | ⟨c, c', δ, a, hδ, hfb, hgb⟩
  · exact Or.inr (Or.inl hf0)
  · exact Or.inl hg0
  · exact Or.inr (Or.inr ⟨c', c, δ, a, hδ, hgb, hfb⟩)

end Definitions

/-! ### 2. Conformal Scaling, Product Integrability, and Fubini Equivalence -/

section ScalingAndIntegrability

private noncomputable def mulLeftDilationHomeomorph (n : ℕ) (a : CRHeisenberg n)
    {δ : ℝ} (hδ : 0 < δ) : CRHeisenberg n ≃ₜ CRHeisenberg n :=
  (Homeomorph.mulLeft a⁻¹).trans (HomogeneousGroup.dilationHomeomorph δ hδ)

private lemma mulLeftDilationHomeomorph_apply (n : ℕ) (a : CRHeisenberg n)
    {δ : ℝ} (hδ : 0 < δ) (η : CRHeisenberg n) :
    mulLeftDilationHomeomorph n a hδ η = dilation δ (a⁻¹ * η) := by
  simp [mulLeftDilationHomeomorph, homogeneousGroup_dilation_eq hδ.le]

private lemma map_mulLeftDilationHomeomorph_haarMeasure (n : ℕ) (a : CRHeisenberg n)
    {δ : ℝ} (hδ : 0 < δ) :
    Measure.map (mulLeftDilationHomeomorph n a hδ)
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))) •
        HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have h1 : Measure.map (Homeomorph.mulLeft a⁻¹) μ = μ :=
    (measurePreserving_mul_left μ a⁻¹).map_eq
  rw [show (mulLeftDilationHomeomorph n a hδ : CRHeisenberg n → CRHeisenberg n) =
      HomogeneousGroup.dilation δ ∘ Homeomorph.mulLeft a⁻¹ from rfl,
    ← Measure.map_map (HomogeneousGroup.continuous_dilation δ).measurable
      (Homeomorph.mulLeft a⁻¹).continuous.measurable,
    h1, HomogeneousGroup.map_dilation_haarMeasure hδ, homDim_eq]

private lemma mul_rpow_of_pos_left {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (d : ℝ) :
    (δ * x) ^ d = δ ^ d * x ^ d := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · by_cases hd : d = 0
    · subst hd; simp
    · simp [Real.zero_rpow hd]
  · exact Real.mul_rpow hδ.le hx_pos.le

/-- Exact `eLpNorm` scaling under left translation and Carnot dilation on `CRHeisenberg n`:
for $q > 0$ and $\bar{\delta} > 0$,
$\|f(\delta_{\bar{\delta}}(a^{-1} \cdot))\|_{L^q} = \bar{\delta}^{-Q_n / q} \|f\|_{L^q}$. -/
theorem eLpNorm_comp_mul_left_dilation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (a : CRHeisenberg n) (f : CRHeisenberg n → E) :
    eLpNorm (fun η ↦ f (dilation δ (a⁻¹ * η))) (ENNReal.ofReal q)
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ENNReal.ofReal (δ ^ (-(homogDim n : ℝ) / q)) *
        eLpNorm f (ENNReal.ofReal q) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let e := mulLeftDilationHomeomorph n a hδ
  have hfn : (fun η ↦ f (dilation δ (a⁻¹ * η))) = f ∘ e :=
    funext fun η ↦ (congrArg f (mulLeftDilationHomeomorph_apply n a hδ η)).symm
  have hc_pos : 0 < ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ _)
  have hc_q_pos : 0 < ENNReal.ofReal (δ ^ (-(homogDim n : ℝ) / q)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ _)
  have haesm_iff : AEStronglyMeasurable (f ∘ e) μ ↔ AEStronglyMeasurable f μ := by
    rw [← e.measurableEmbedding.aestronglyMeasurable_map_iff,
      map_mulLeftDilationHomeomorph_haarMeasure]
    refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure _⟩
    have h' := h.smul_measure (ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))))⁻¹
    rwa [smul_smul, ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_ne_top, one_smul] at h'
  rw [hfn]
  by_cases hf : AEStronglyMeasurable f μ
  · have hfe : AEStronglyMeasurable (f ∘ e) μ := haesm_iff.mpr hf
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hfe,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hq.le]
    have hlin : ∫⁻ η, ‖(f ∘ e) η‖ₑ ^ q ∂μ =
        ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))) * ∫⁻ η, ‖f η‖ₑ ^ q ∂μ := by
      calc ∫⁻ η, ‖(f ∘ e) η‖ₑ ^ q ∂μ
        _ = ∫⁻ η, (fun x ↦ ‖f x‖ₑ ^ q) (e.toMeasurableEquiv η) ∂μ := rfl
        _ = ∫⁻ x, ‖f x‖ₑ ^ q ∂Measure.map e.toMeasurableEquiv μ :=
          (lintegral_map_equiv (fun x ↦ ‖f x‖ₑ ^ q) e.toMeasurableEquiv).symm
        _ = ∫⁻ x, ‖f x‖ₑ ^ q ∂(ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))) • μ) := by
          rw [show (e.toMeasurableEquiv : CRHeisenberg n → CRHeisenberg n) = e from rfl,
            map_mulLeftDilationHomeomorph_haarMeasure]
        _ = ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
          rw [lintegral_smul_measure, smul_eq_mul]
    rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _),
      ← Real.rpow_mul hδ.le, mul_one_div]
  · have hfe : ¬ AEStronglyMeasurable (f ∘ e) μ := fun h ↦ hf (haesm_iff.mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hfe, eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top hc_q_pos.ne']

/-- Preservation of `MemLp` under left translation and Carnot dilation on `CRHeisenberg n`. -/
theorem memLp_comp_mul_left_dilation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (a : CRHeisenberg n) {f : CRHeisenberg n → E}
    (hf : MemLp f (ENNReal.ofReal q) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    MemLp (fun η ↦ f (dilation δ (a⁻¹ * η))) (ENNReal.ofReal q)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  rw [memLp_iff, eLpNorm_comp_mul_left_dilation hq hδ a f]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- Exact covariance of the iterated Korányi Riesz integral under left translation and Carnot
dilation on `CRHeisenberg n`. -/
theorem integral_frankLiebKernel_comp_mul_left_dilation {n : ℕ} (d : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a : CRHeisenberg n) (f g : CRHeisenberg n → ℂ) :
    ∫ η, (∫ ξ, starRingEnd ℂ (f (dilation δ (a⁻¹ * η))) * g (dilation δ (a⁻¹ * ξ)) /
          ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ((δ ^ (d - 2 * (homogDim n : ℝ)) : ℝ) : ℂ) *
        ∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let e := mulLeftDilationHomeomorph n a hδ
  have hcov : ∀ H : CRHeisenberg n → ℂ,
      ∫ x, H (dilation δ (a⁻¹ * x)) ∂μ = ((δ ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * ∫ x, H x ∂μ := by
    intro H
    calc ∫ x, H (dilation δ (a⁻¹ * x)) ∂μ
      _ = ∫ x, H (e.toMeasurableEquiv x) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦
          congrArg H (mulLeftDilationHomeomorph_apply n a hδ x).symm)
      _ = ∫ x, H x ∂Measure.map e.toMeasurableEquiv μ :=
        (integral_map_equiv e.toMeasurableEquiv H).symm
      _ = ∫ x, H x ∂(ENNReal.ofReal (δ ^ (-(homogDim n : ℝ))) • μ) := by
        rw [show (e.toMeasurableEquiv : CRHeisenberg n → CRHeisenberg n) = e from rfl,
          map_mulLeftDilationHomeomorph_haarMeasure]
      _ = ((δ ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * ∫ x, H x ∂μ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le _),
          Complex.real_smul]
  have hdist : ∀ η ξ : CRHeisenberg n,
      ((koranyiNorm ((dilation δ (a⁻¹ * η))⁻¹ * dilation δ (a⁻¹ * ξ)) ^ d : ℝ) : ℂ) =
        ((δ ^ d : ℝ) : ℂ) * ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) := by
    intro η ξ
    have hk : koranyiNorm ((dilation δ (a⁻¹ * η))⁻¹ * dilation δ (a⁻¹ * ξ)) =
        δ * koranyiNorm (η⁻¹ * ξ) := by
      rw [← map_inv, ← map_mul, show (a⁻¹ * η)⁻¹ * (a⁻¹ * ξ) = η⁻¹ * ξ by group,
        koranyiNorm_dilation, abs_of_pos hδ]
    rw [hk, mul_rpow_of_pos_left hδ (koranyiNorm_nonneg _) d, Complex.ofReal_mul]
  have hδd_ne : ((δ ^ d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hδ d).ne'
  have hinner : ∀ η : CRHeisenberg n,
      ∫ ξ, starRingEnd ℂ (f (dilation δ (a⁻¹ * η))) * g (dilation δ (a⁻¹ * ξ)) /
          ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ =
        ((δ ^ (d - (homogDim n : ℝ)) : ℝ) : ℂ) *
          ∫ ξ, starRingEnd ℂ (f (dilation δ (a⁻¹ * η))) * g ξ /
            ((koranyiNorm ((dilation δ (a⁻¹ * η))⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ := by
    intro η
    have hpt : ∀ ξ : CRHeisenberg n,
        starRingEnd ℂ (f (dilation δ (a⁻¹ * η))) * g (dilation δ (a⁻¹ * ξ)) /
            ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) =
          ((δ ^ d : ℝ) : ℂ) *
            (starRingEnd ℂ (f (dilation δ (a⁻¹ * η))) * g (dilation δ (a⁻¹ * ξ)) /
              ((koranyiNorm ((dilation δ (a⁻¹ * η))⁻¹ * dilation δ (a⁻¹ * ξ)) ^ d : ℝ) : ℂ)) := by
      intro ξ; rw [hdist η ξ]; field_simp [hδd_ne]
    simp_rw [hpt]
    rw [integral_const_mul,
      hcov (fun ξ ↦ starRingEnd ℂ (f (dilation δ (a⁻¹ * η))) * g ξ /
        ((koranyiNorm ((dilation δ (a⁻¹ * η))⁻¹ * ξ) ^ d : ℝ) : ℂ)),
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hδ, sub_eq_add_neg]
  rw [integral_congr_ae (.of_forall hinner), integral_const_mul,
    hcov (fun η ↦ ∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ),
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hδ,
    show d - (homogDim n : ℝ) + -(homogDim n : ℝ) = d - 2 * (homogDim n : ℝ) by ring]

/-- **Product-measure integrability of the Frank–Lieb kernel**: for all $n \in \mathbb{N}$,
$0 < d < Q_n$, and $f, g \in L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$, the kernel
$(\eta, \xi) \mapsto \overline{f(\eta)}\,g(\xi)\,\|\eta^{-1}\xi\|_K^{-d}$ is Bochner integrable on
$\mathbb{H}^n \times \mathbb{H}^n$. -/
theorem integrable_frankLiebKernel_prod {n : ℕ} {d : ℝ} (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Integrable
      (fun p : CRHeisenberg n × CRHeisenberg n ↦
        starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ))
      ((HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod
        (HomogeneousGroup.haarMeasure (CRHeisenberg n))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have : SecondCountableTopology (CRHeisenberg n) :=
    HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  let Q : ℝ := (homogDim n : ℝ)
  let α : ℝ := Q - d
  let p : ℝ := hlsExp n d
  let q : ℝ := 2 * Q / d
  have hQ : 0 < Q := homogDim_cast_pos n
  have hα : 0 < α := sub_pos.mpr hdQ
  have hp1 : 1 < p := one_lt_hlsExp hd0 hdQ
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := div_pos (by positivity) hd0
  have h2Qd : 0 < 2 * Q - d := by dsimp [Q]; linarith
  have hp_eq : p = 2 * Q / (2 * Q - d) := hlsExp_def n d
  have hαp : α * p < Q := by
    rw [hp_eq, mul_div_assoc', div_lt_iff₀ h2Qd]; dsimp [α]; nlinarith
  have hpq : 1 / q = 1 / p - α / Q := by
    rw [hp_eq]; dsimp [α, q]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    rw [hp_eq]; dsimp [q]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring
  have hAhl := MeasureTheory.isAhlforsRegularWith_constants Q μ
  obtain ⟨C, -, hC⟩ :=
    MeasureTheory.exists_eLpNorm_metricRieszPotential_ennreal_le (E := ℂ) hAhl hα hp1 hαp hpq
  let F : CRHeisenberg n × CRHeisenberg n → ℂ :=
    fun z ↦ starRingEnd ℂ (f z.1) * g z.2 / ((koranyiNorm (z.1⁻¹ * z.2) ^ d : ℝ) : ℂ)
  have hdist_eq : (fun z : CRHeisenberg n × CRHeisenberg n ↦ koranyiNorm (z.1⁻¹ * z.2)) =
      fun z ↦ dist z.1 z.2 := funext fun z ↦ (dist_def z.1 z.2).symm
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_fst).mul
      hg.aestronglyMeasurable.comp_snd).div₀
      (Complex.continuous_ofReal.measurable.comp
        ((hdist_eq ▸ continuous_dist.measurable).pow_const d)).aestronglyMeasurable
  refine ⟨hF_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hpot_meas := (MeasureTheory.aemeasurable_metricRieszPotential (Q := Q) (α := α)
    hg.aestronglyMeasurable.eNorm).aestronglyMeasurable
  have hholder : ∫⁻ η, ‖f η‖ₑ * ‖MeasureTheory.metricRieszPotential μ Q α g η‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal p) μ *
        eLpNorm (MeasureTheory.metricRieszPotential μ Q α g) (ENNReal.ofReal q) μ := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.aestronglyMeasurable.eNorm
      hpot_meas.eNorm
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hpot_meas, ENNReal.toReal_ofReal hq0.le]
  calc ∫⁻ z, ‖F z‖ₑ ∂(μ.prod μ)
    _ = ∫⁻ η, ∫⁻ ξ, ‖F (η, ξ)‖ₑ ∂μ ∂μ := lintegral_prod _ hF_meas.eNorm
    _ ≤ ∫⁻ η, ‖f η‖ₑ * ‖MeasureTheory.metricRieszPotential μ Q α g η‖ₑ ∂μ := by
      refine lintegral_mono fun η ↦ ?_
      rw [eNorm_eq_self, MeasureTheory.metricRieszPotential_apply,
        ← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_mono fun ξ ↦ ?_
      dsimp only [F]
      rw [← dist_def η ξ]
      rcases (dist_nonneg (x := η) (y := ξ)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hd0.ne', Complex.ofReal_zero, div_zero, eNorm_zero]; exact zero_le
      · have hrd : (dist η ξ ^ d)⁻¹ = dist η ξ ^ (α - Q) := by
          rw [show α - Q = -d by dsimp [α]; ring, Real.rpow_neg dist_nonneg]
        have hn : ‖starRingEnd ℂ (f η) * g ξ / ((dist η ξ ^ d : ℝ) : ℂ)‖ =
            ‖f η‖ * (dist η ξ ^ (α - Q) * ‖g ξ‖) := by
          rw [norm_div, norm_mul, RCLike.norm_conj,
            Complex.norm_of_nonneg (Real.rpow_nonneg dist_nonneg d), div_eq_mul_inv, hrd]
          ring
        rw [← ofReal_norm, hn, ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg _), ofReal_norm,
          ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
          eLpNorm (MeasureTheory.metricRieszPotential μ Q α g) (ENNReal.ofReal q) μ := hholder
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ * (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) μ) := by
      gcongr; exact hC g
    _ < ∞ := ENNReal.mul_lt_top hf.eLpNorm_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- **Fubini equivalence for the Frank–Lieb kernel**: for $0 < d < Q_n$ and
$f, g \in L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$, the integral over
$\mathbb{H}^n \times \mathbb{H}^n$ equals the iterated integral. -/
theorem integral_prod_frankLiebKernel_eq {n : ℕ} {d : ℝ} (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ∫ p : CRHeisenberg n × CRHeisenberg n,
        starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)
      ∂((HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod
        (HomogeneousGroup.haarMeasure (CRHeisenberg n))) =
      ∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  integral_prod _ (integrable_frankLiebKernel_prod hd0 hdQ hf hg)

end ScalingAndIntegrability

/-! ### 3. Exact Bubble $L^p$ Norm, Spherical Riesz Self-Pairing, and Sharp-Constant Attainment -/

section BubbleEvaluation

private lemma frankLiebProfile_rpow_hlsExp {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ))
    (η : CRHeisenberg n) :
    frankLiebProfile n d η ^ hlsExp n d = (2 : ℝ)⁻¹ ^ (2 * n + 1) * cayleyJacobian η := by
  have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
  have h2Qd : 2 * (homogDim n : ℝ) - d ≠ 0 := by linarith
  have hexp : -(2 * (homogDim n : ℝ) - d) / 4 * hlsExp n d = -((n + 1 : ℕ) : ℝ) := by
    rw [hlsExp_def]; field_simp [h2Qd]; rw [homogDim_cast_eq]; push_cast; ring
  rw [frankLiebProfile_eq_cayleyRho_rpow, ← Real.rpow_mul (cayleyRho_pos η).le, hexp,
    Real.rpow_neg (cayleyRho_pos η).le, Real.rpow_natCast, cayleyJacobian_def, inv_pow]
  field_simp [(pow_pos (cayleyRho_pos η) (n + 1)).ne']

private lemma lintegral_cayleyJacobian_eq (n : ℕ) :
    ∫⁻ η : CRHeisenberg n, ENNReal.ofReal (cayleyJacobian η)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ENNReal.ofReal (2 * Real.pi ^ (n + 1) / (n ! : ℝ)) := by
  have h := lintegral_sphere_eq_lintegral_cayley (n := n) (fun _ ↦ 1)
  simp only [lintegral_const, mul_one, one_mul] at h
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * (n + 1) := by
    have hm := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1)))
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hm; exact hm.symm
  rw [← h, TauCeti.toSphere_volume_apply_univ, hfin,
    show ((2 * (n + 1) : ℕ) : ℝ) / 2 = (n : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- Exact closed-form `eLpNorm` of `frankLiebProfile n d` at the critical HLS exponent (`d < Q_n`):
$\|H_{n, d}\|_{L^{p_{n, d}}} = \bigl(\frac{\pi^{n + 1}}{2^{2n} n!}\bigr)^{1 / p_{n, d}}$. -/
theorem eLpNorm_frankLiebProfile_eq {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    eLpNorm (frankLiebProfile n d) (ENNReal.ofReal (hlsExp n d))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ENNReal.ofReal
        ((Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ))) ^ (1 / hlsExp n d)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hp : 0 < hlsExp n d := hlsExp_pos hdQ
  have hmeas : AEStronglyMeasurable (frankLiebProfile n d) μ :=
    (continuous_frankLiebProfile n d).measurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp.le]
  have hpt : ∀ η : CRHeisenberg n,
      ‖frankLiebProfile n d η‖ₑ ^ hlsExp n d =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * n + 1)) * ENNReal.ofReal (cayleyJacobian η) := by
    intro η
    rw [Real.eNorm_of_nonneg (frankLiebProfile_pos n d η).le,
      ENNReal.ofReal_rpow_of_pos (frankLiebProfile_pos n d η),
      frankLiebProfile_rpow_hlsExp hdQ η, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_cayleyJacobian_eq n,
    ← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ)⁻¹ ^ (2 * n + 1) * (2 * Real.pi ^ (n + 1) / (n ! : ℝ)) =
      Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ)) by
      rw [pow_succ, inv_pow]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero],
    ENNReal.ofReal_rpow_of_pos
      (div_pos (pow_pos Real.pi_pos _) (mul_pos (by positivity)
        (Nat.cast_pos.mpr n.factorial_pos)))]

/-- The canonical extremal profile `frankLiebProfile n d` belongs to $L^{p_{n, d}}(\mathbb{H}^n)$
for every $d < Q_n$. -/
theorem memLp_frankLiebProfile {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    MemLp (frankLiebProfile n d) (ENNReal.ofReal (hlsExp n d))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  rw [memLp_iff, eLpNorm_frankLiebProfile_eq hdQ]
  exact ENNReal.ofReal_lt_top

/-- Exact $p$-th power identity $\|H_{n, d}\|_{L^p}^p = \frac{\pi^{n + 1}}{2^{2n} n!}$ for
$d < Q_n$. -/
theorem toReal_eLpNorm_frankLiebProfile_rpow_eq {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    (eLpNorm (frankLiebProfile n d) (ENNReal.ofReal (hlsExp n d))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ hlsExp n d =
      Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ)) := by
  have hp : 0 < hlsExp n d := hlsExp_pos hdQ
  have hbase : 0 < Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ)) :=
    div_pos (pow_pos Real.pi_pos _) (mul_pos (by positivity) (Nat.cast_pos.mpr n.factorial_pos))
  rw [eLpNorm_frankLiebProfile_eq hdQ,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hbase _).le,
    ← Real.rpow_mul hbase.le, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Exact `eLpNorm` of a general complex dilated-translated bubble
$\eta \mapsto c\,H_{n, d}(\delta_{\bar{\delta}}(a^{-1}\eta))$ for $d < Q_n$ and $\bar{\delta} > 0$.
-/
theorem eLpNorm_const_mul_frankLiebProfile_dilation {n : ℕ} {d δ : ℝ}
    (hdQ : d < (homogDim n : ℝ)) (hδ : 0 < δ) (c : ℂ) (a : CRHeisenberg n) :
    eLpNorm (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ))
        (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ENNReal.ofReal
        (‖c‖ * δ ^ (-(homogDim n : ℝ) / hlsExp n d) *
          (Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ))) ^ (1 / hlsExp n d)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hp : 0 < hlsExp n d := hlsExp_pos hdQ
  have hm1 : AEStronglyMeasurable (frankLiebProfile n d) μ :=
    (continuous_frankLiebProfile n d).measurable.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun η ↦ (frankLiebProfile n d η : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hm1
  have heq_coe : eLpNorm (fun η ↦ (frankLiebProfile n d η : ℂ)) (ENNReal.ofReal (hlsExp n d)) μ =
      eLpNorm (frankLiebProfile n d) (ENNReal.ofReal (hlsExp n d)) μ :=
    eLpNorm_congr_norm_ae hm2 hm1 (.of_forall fun _ ↦ by simp)
  rw [show (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ)) =
      c • fun η ↦ (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ) from rfl,
    eLpNorm_const_smul,
    eLpNorm_comp_mul_left_dilation hp hδ a (fun x : CRHeisenberg n ↦ (frankLiebProfile n d x : ℂ)),
    heq_coe, eLpNorm_frankLiebProfile_eq hdQ, ← ofReal_norm, ← mul_assoc,
    ← ENNReal.ofReal_mul (norm_nonneg c),
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg c) (Real.rpow_nonneg hδ.le _))]

/-- Every complex dilated-translated bubble
$\eta \mapsto c\,H_{n, d}(\delta_{\bar{\delta}}(a^{-1}\eta))$ ($\bar{\delta} > 0$, $d < Q_n$)
belongs to $L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$. -/
theorem memLp_const_mul_frankLiebProfile_dilation {n : ℕ} {d δ : ℝ}
    (hdQ : d < (homogDim n : ℝ)) (hδ : 0 < δ) (c : ℂ) (a : CRHeisenberg n) :
    MemLp (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ))
      (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  rw [memLp_iff, eLpNorm_const_mul_frankLiebProfile_dilation hdQ hδ c a]
  exact ENNReal.ofReal_lt_top

/-- Pointwise intertwining of the CR Cayley Jacobian and spherical Riesz kernel with the
Heisenberg bubble self-pairing integrand. -/
private lemma cayleyJacobian_mul_sphericalRieszKernel_eq {n : ℕ} {d : ℝ} (hd0 : 0 < d)
    (η ξ : CRHeisenberg n) :
    cayleyJacobian η * (cayleyJacobian ξ *
        MvPolynomial.sphericalRieszKernel n (((homogDim n : ℝ) - d) / 2)
          (cayleyTransform η) (cayleyTransform ξ)) =
      (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) *
        (frankLiebProfile n d η * frankLiebProfile n d ξ / koranyiNorm (η⁻¹ * ξ) ^ d) := by
  set γ : ℝ := ((homogDim n : ℝ) - d) / 2
  have hγ_sub : γ - ((n : ℝ) + 1) = -d / 2 := by
    dsimp [γ]; rw [homogDim_cast_eq]; ring
  by_cases hηξ : η = ξ
  · subst hηξ
    have hin : inner ℂ (cayleyAmbient η) (cayleyAmbient η) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_cayleyAmbient]; simp
    rw [MvPolynomial.sphericalRieszKernel_def, coe_cayleyTransform, hin, sub_self, norm_zero,
      show γ - (n + 1 : ℝ) = -d / 2 from hγ_sub,
      Real.zero_rpow (by linarith), inv_mul_cancel, koranyiNorm_one, Real.zero_rpow hd0.ne',
      div_zero, mul_zero, mul_zero, mul_zero]
  · have hne1 : η⁻¹ * ξ ≠ 1 := fun h1 ↦ hηξ (inv_mul_eq_one.mp h1)
    have hk_pos : 0 < koranyiNorm (η⁻¹ * ξ) :=
      lt_of_le_of_ne (koranyiNorm_nonneg _) (Ne.symm (koranyiNorm_eq_zero_iff.not.mpr hne1))
    have hρ_η : 0 < cayleyRho η := cayleyRho_pos η
    have hρ_ξ : 0 < cayleyRho ξ := cayleyRho_pos ξ
    have hnorm := norm_one_sub_inner_cayleyAmbient ξ η
    have hker : MvPolynomial.sphericalRieszKernel n γ (cayleyTransform η) (cayleyTransform ξ) =
        (2 : ℝ) ^ (-d / 2) * (koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹ *
          cayleyRho η ^ (d / 4) * cayleyRho ξ ^ (d / 4) := by
      rw [MvPolynomial.sphericalRieszKernel_def, coe_cayleyTransform, coe_cayleyTransform, hnorm,
        show γ - (n + 1 : ℝ) = -d / 2 from hγ_sub,
        Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow zero_le_two (sq_nonneg _),
        ← Real.rpow_natCast (koranyiNorm _), ← Real.rpow_mul hk_pos.le,
        show ((2 : ℕ) : ℝ) * (-d / 2) = -d by push_cast; ring, Real.rpow_neg hk_pos.le,
        Real.sqrt_mul hρ_ξ.le, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hρ_ξ.le, ← Real.rpow_mul hρ_η.le,
        show (1 / 2 : ℝ) * (-d / 2) = -(d / 4) by ring,
        Real.rpow_neg hρ_ξ.le, Real.rpow_neg hρ_η.le]
      field_simp [(Real.rpow_pos_of_pos hρ_η (d / 4)).ne',
        (Real.rpow_pos_of_pos hρ_ξ (d / 4)).ne']
    have hprof : ∀ p : CRHeisenberg n,
        (cayleyRho p ^ (n + 1))⁻¹ * cayleyRho p ^ (d / 4) = frankLiebProfile n d p := by
      intro p
      have hp_pos : 0 < cayleyRho p := cayleyRho_pos p
      rw [← Real.rpow_natCast (cayleyRho p), ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_add hp_pos, frankLiebProfile_eq_cayleyRho_rpow]
      congr 1; rw [homogDim_cast_eq]; push_cast; ring
    have h2pow : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-d / 2) =
        (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) := by
      rw [← pow_add, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    rw [hker, cayleyJacobian_def, cayleyJacobian_def, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    calc (2 : ℝ) ^ (2 * n + 1) * (cayleyRho η ^ (n + 1))⁻¹ *
            ((2 : ℝ) ^ (2 * n + 1) * (cayleyRho ξ ^ (n + 1))⁻¹ *
              ((2 : ℝ) ^ (-d / 2) * (koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹ *
                cayleyRho η ^ (d / 4) * cayleyRho ξ ^ (d / 4)))
        = ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-d / 2)) *
            (((cayleyRho η ^ (n + 1))⁻¹ * cayleyRho η ^ (d / 4)) *
              ((cayleyRho ξ ^ (n + 1))⁻¹ * cayleyRho ξ ^ (d / 4)) *
              (koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹) := by ring
      _ = (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) *
            (frankLiebProfile n d η * frankLiebProfile n d ξ *
              (koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹) := by rw [h2pow, hprof η, hprof ξ]

/-- **Exact bubble self-pairing evaluation**: for $0 < d < Q_n$, the iterated Riesz self-pairing of
`frankLiebProfile n d` equals $C_{\mathrm{FL}}(n, d)\,\|H_{n, d}\|_{L^{p_{n, d}}}^2$. -/
theorem integral_frankLiebProfile_self_eq {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) :
    ∫ η, (∫ ξ, frankLiebProfile n d η * frankLiebProfile n d ξ / koranyiNorm (η⁻¹ * ξ) ^ d
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      frankLiebConst n d *
        (eLpNorm (frankLiebProfile n d) (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q : ℝ := (homogDim n : ℝ)
  let γ : ℝ := (Q - d) / 2
  have hQ_eq : Q = 2 * ((n : ℝ) + 1) := homogDim_cast_eq n
  have hγ0 : 0 < γ := by dsimp [γ, Q]; linarith
  have hγ1 : γ < (n + 1 : ℝ) := by dsimp [γ]; linarith
  have h1_biharm : (1 : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) ∈
      MvPolynomial.biharmonicSubmodule (n + 1) 0 0 :=
    have hbi : MvPolynomial.IsBihomogeneous 0 0
        (1 : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) := by
      simpa using MvPolynomial.isBihomogeneous_C (n + 1) (1 : ℂ)
    MvPolynomial.mem_biharmonicSubmodule_iff.mpr ⟨hbi, hbi.complexLaplacian_eq_zero_of_left_zero⟩
  let E₀ : ℝ := MvPolynomial.sphericalRieszConst n γ /
    Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) 0 0
  have hsphere_eval : ∀ η : CRHeisenberg n,
      ∫ ξ, cayleyJacobian ξ *
          MvPolynomial.sphericalRieszKernel n γ
            (cayleyTransform η) (cayleyTransform ξ) ∂μ = E₀ := by
    intro η
    have hbfm := MvPolynomial.integral_sphericalRieszKernel_biharmonic hγ0 hγ1 h1_biharm
      (cayleyTransform η)
    simp only [map_one, ContinuousMap.one_apply, mul_one] at hbfm
    rw [integral_complex_ofReal] at hbfm
    have hreal := Complex.ofReal_injective hbfm
    have hcay := integral_sphere_eq_integral_cayley (n := n)
      (fun ζ' ↦ MvPolynomial.sphericalRieszKernel n γ (cayleyTransform η) ζ')
    simp only [smul_eq_mul] at hcay
    exact hcay.symm.trans hreal
  have hdouble :
      (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) *
          ∫ η, (∫ ξ, frankLiebProfile n d η * frankLiebProfile n d ξ / koranyiNorm (η⁻¹ * ξ) ^ d
              ∂μ) ∂μ =
        E₀ * TauCeti.roundSphereVolume (2 * n + 1) := by
    calc (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) *
            ∫ η, (∫ ξ, frankLiebProfile n d η * frankLiebProfile n d ξ / koranyiNorm (η⁻¹ * ξ) ^ d
                ∂μ) ∂μ
      _ = ∫ η, (∫ ξ, (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) *
              (frankLiebProfile n d η * frankLiebProfile n d ξ / koranyiNorm (η⁻¹ * ξ) ^ d)
            ∂μ) ∂μ := by simp_rw [integral_const_mul]
      _ = ∫ η, cayleyJacobian η *
            (∫ ξ, cayleyJacobian ξ *
              MvPolynomial.sphericalRieszKernel n γ
                (cayleyTransform η) (cayleyTransform ξ) ∂μ) ∂μ := by
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun ξ ↦
          (cayleyJacobian_mul_sphericalRieszKernel_eq hd0 η ξ).symm)
      _ = ∫ η, cayleyJacobian η * E₀ ∂μ := by simp_rw [hsphere_eval]
      _ = E₀ * TauCeti.roundSphereVolume (2 * n + 1) := by
        rw [integral_mul_const, integral_cayleyJacobian_eq_roundSphereVolume, mul_comm]
  have hE₀_eq : E₀ = 2 * Real.pi ^ (n + 1) * Real.Gamma ((Q - d) / 2) /
      Real.Gamma ((2 * Q - d) / 4) ^ 2 := by
    dsimp [E₀]
    rw [MvPolynomial.sphericalRieszConst_def, Real.bigradedGammaEigenvalue_def,
      Real.shiftedGammaRatio_def]
    simp only [Nat.cast_zero, add_zero]
    have hα_arg : ((n + 1 : ℝ) - γ) / 2 = d / 4 := by dsimp [γ]; rw [hQ_eq]; ring
    have hβ_arg : ((n + 1 : ℝ) + γ) / 2 = (2 * Q - d) / 4 := by
      dsimp [γ, Q]; rw [homogDim_cast_eq]; ring
    rw [hα_arg, hβ_arg]
    have hGd : Real.Gamma (d / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2Q : Real.Gamma ((2 * Q - d) / 4) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by dsimp [Q]; linarith)).ne'
    dsimp [γ]; field_simp [hGd, hG2Q]
  have hvol_eq : TauCeti.roundSphereVolume (2 * n + 1) = 2 * Real.pi ^ (n + 1) / (n ! : ℝ) := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
      show (((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial,
      show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hnorm_sq :
      (eLpNorm (frankLiebProfile n d) (ENNReal.ofReal (hlsExp n d)) μ).toReal ^ 2 =
        (Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ))) ^ ((2 * Q - d) / Q) := by
    have hbase : 0 < Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ)) :=
      div_pos (pow_pos Real.pi_pos _) (mul_pos (by positivity) (Nat.cast_pos.mpr n.factorial_pos))
    have hQ_pos : 0 < Q := homogDim_cast_pos n
    rw [eLpNorm_frankLiebProfile_eq hdQ, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hbase _).le,
      ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    congr 1; rw [hlsExp_def]; dsimp [Q] at hQ_pos ⊢
    field_simp [hQ_pos.ne', (by linarith : 2 * (homogDim n : ℝ) - d ≠ 0)]
  have h2_ne : (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos zero_lt_two _).ne'
  apply mul_left_cancel₀ h2_ne
  rw [hdouble, hE₀_eq, hvol_eq, hnorm_sq, frankLiebConst_def]
  change 2 * Real.pi ^ (n + 1) * Real.Gamma ((Q - d) / 2) / Real.Gamma ((2 * Q - d) / 4) ^ 2 *
        (2 * Real.pi ^ (n + 1) / (n ! : ℝ)) =
      (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) *
        ((Real.pi ^ (n + 1) / ((2 : ℝ) ^ ((n : ℝ) - 1) * (n ! : ℝ))) ^ (d / Q) *
          ((n ! : ℝ) * Real.Gamma ((Q - d) / 2) / Real.Gamma ((2 * Q - d) / 4) ^ 2) *
          (Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ))) ^ ((2 * Q - d) / Q))
  have hQ_pos : 0 < Q := homogDim_cast_pos n
  have hpi : 0 < Real.pi ^ (n + 1) := pow_pos Real.pi_pos _
  have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hG2Q : Real.Gamma ((2 * Q - d) / 4) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp [Q]; linarith)).ne'
  rw [Real.div_rpow hpi.le (by positivity), Real.div_rpow hpi.le (by positivity),
    Real.mul_rpow (by positivity) hfac.le, Real.mul_rpow (by positivity) hfac.le,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_mul zero_le_two]
  have hpi_comb : (Real.pi ^ (n + 1)) ^ (d / Q) * (Real.pi ^ (n + 1)) ^ ((2 * Q - d) / Q) =
      (Real.pi ^ (n + 1)) ^ 2 := by
    rw [← Real.rpow_add hpi, show d / Q + (2 * Q - d) / Q = 2 by field_simp [hQ_pos.ne']; ring,
      Real.rpow_two]
  have hfac_comb : (n ! : ℝ) ^ (d / Q) * (n ! : ℝ) ^ ((2 * Q - d) / Q) = (n ! : ℝ) ^ 2 := by
    rw [← Real.rpow_add hfac, show d / Q + (2 * Q - d) / Q = 2 by field_simp [hQ_pos.ne']; ring,
      Real.rpow_two]
  have h2_comb : (2 : ℝ) ^ ((4 * (n : ℝ) + 2) - d / 2) =
      (4 : ℝ) * ((2 : ℝ) ^ (((n : ℝ) - 1) * (d / Q)) *
        (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) * ((2 * Q - d) / Q))) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add zero_lt_two]
    congr 1; rw [hQ_eq]; push_cast
    have hden : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [h2_comb]
  have h2a : (2 : ℝ) ^ (((n : ℝ) - 1) * (d / Q)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2b : (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) * ((2 * Q - d) / Q)) ≠ 0 :=
    (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hfa : (n ! : ℝ) ^ (d / Q) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
  have hfb : (n ! : ℝ) ^ ((2 * Q - d) / Q) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
  field_simp [hfac.ne', hG2Q, h2a, h2b, hfa, hfb]
  linear_combination
    4 * (Real.pi ^ (n + 1)) ^ 2 * Real.Gamma ((Q - d) / 2) * hfac_comb -
      4 * (n ! : ℝ) ^ 2 * Real.Gamma ((Q - d) / 2) * hpi_comb

/-- **Attainment of the sharp Frank–Lieb constant on all optimizer pairs**: for $0 < d < Q_n$ and
$f, g \in L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$, every `IsFrankLiebOptimizerPair n d f g`
achieves exact equality in the sharp HLS inequality. -/
theorem norm_integral_eq_frankLiebConst_of_isFrankLiebOptimizerPair {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hOpt : IsFrankLiebOptimizerPair n d f g) :
    ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  rw [← integral_prod_frankLiebKernel_eq hd0 hdQ hf hg]
  rcases hOpt with hf0 | hg0 | ⟨c, c', δ, a, hδ, hfb, hgb⟩
  · have hprod0 : (fun p : CRHeisenberg n × CRHeisenberg n ↦
        starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)) =ᵐ[μ.prod μ]
        0 := by
      filter_upwards
        [hf0.comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae]
        with p hp
      change starRingEnd ℂ (f p.1) * g p.2 / _ = 0
      rw [show f p.1 = 0 from hp, map_zero, zero_mul, zero_div]
    rw [integral_congr_ae hprod0, Pi.zero_def, integral_const, smul_zero, norm_zero,
      eLpNorm_congr_ae hf0, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, zero_mul]
  · have hprod0 : (fun p : CRHeisenberg n × CRHeisenberg n ↦
        starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)) =ᵐ[μ.prod μ]
        0 := by
      filter_upwards
        [hg0.comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae]
        with p hp
      change starRingEnd ℂ (f p.1) * g p.2 / _ = 0
      rw [show g p.2 = 0 from hp, mul_zero, zero_div]
    rw [integral_congr_ae hprod0, Pi.zero_def, integral_const, smul_zero, norm_zero,
      eLpNorm_congr_ae hg0, eLpNorm_zero, ENNReal.toReal_zero, mul_zero]
  · let f₀ : CRHeisenberg n → ℂ := fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ)
    let g₀ : CRHeisenberg n → ℂ := fun ξ ↦ c' * (frankLiebProfile n d (dilation δ (a⁻¹ * ξ)) : ℂ)
    have hf₀ : MemLp f₀ (ENNReal.ofReal (hlsExp n d)) μ :=
      memLp_const_mul_frankLiebProfile_dilation hdQ hδ c a
    have hg₀ : MemLp g₀ (ENNReal.ofReal (hlsExp n d)) μ :=
      memLp_const_mul_frankLiebProfile_dilation hdQ hδ c' a
    have hprod_eq : (fun p : CRHeisenberg n × CRHeisenberg n ↦
        starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)) =ᵐ[μ.prod μ]
        (fun p : CRHeisenberg n × CRHeisenberg n ↦
          starRingEnd ℂ (f₀ p.1) * g₀ p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)) := by
      filter_upwards
        [hfb.comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae,
         hgb.comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae]
        with p hp1 hp2
      rw [show f p.1 = f₀ p.1 from hp1, show g p.2 = g₀ p.2 from hp2]
    rw [integral_congr_ae hprod_eq, integral_prod_frankLiebKernel_eq hd0 hdQ hf₀ hg₀,
      eLpNorm_congr_ae hfb, eLpNorm_congr_ae hgb]
    have hscale := integral_frankLiebKernel_comp_mul_left_dilation d hδ a
      (fun η ↦ c * (frankLiebProfile n d η : ℂ)) (fun ξ ↦ c' * (frankLiebProfile n d ξ : ℂ))
    dsimp only [f₀, g₀]
    rw [hscale]
    have hpull :
        ∫ η, (∫ ξ, starRingEnd ℂ (c * (frankLiebProfile n d η : ℂ)) *
              (c' * (frankLiebProfile n d ξ : ℂ)) / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ =
          (starRingEnd ℂ c * c') *
            ((∫ η, (∫ ξ, frankLiebProfile n d η * frankLiebProfile n d ξ /
                koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ : ℝ) : ℂ) := by
      have hpt : ∀ η ξ : CRHeisenberg n,
          starRingEnd ℂ (c * (frankLiebProfile n d η : ℂ)) *
              (c' * (frankLiebProfile n d ξ : ℂ)) / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) =
            (starRingEnd ℂ c * c') *
              ((frankLiebProfile n d η * frankLiebProfile n d ξ /
                koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) := by
        intro η ξ; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul]
        ring
      simp_rw [hpt, integral_const_mul, integral_complex_ofReal]
    rw [hpull, integral_frankLiebProfile_self_eq hd0 hdQ, norm_mul, norm_mul, norm_mul,
      RCLike.norm_conj, Complex.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
      Complex.norm_of_nonneg (mul_nonneg (frankLiebConst_pos hdQ).le (sq_nonneg _)),
      eLpNorm_const_mul_frankLiebProfile_dilation hdQ hδ c a,
      eLpNorm_const_mul_frankLiebProfile_dilation hdQ hδ c' a,
      eLpNorm_frankLiebProfile_eq hdQ]
    set B : ℝ := (Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ))) ^ (1 / hlsExp n d)
    have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
    rw [ENNReal.toReal_ofReal
          (mul_nonneg (mul_nonneg (norm_nonneg c) (Real.rpow_nonneg hδ.le _)) hB),
      ENNReal.toReal_ofReal
        (mul_nonneg (mul_nonneg (norm_nonneg c') (Real.rpow_nonneg hδ.le _)) hB),
      ENNReal.toReal_ofReal hB]
    have hδ_exp : δ ^ (-(homogDim n : ℝ) / hlsExp n d) * δ ^ (-(homogDim n : ℝ) / hlsExp n d) =
        δ ^ (d - 2 * (homogDim n : ℝ)) := by
      have hQ : (0 : ℝ) < (homogDim n : ℝ) := homogDim_cast_pos n
      rw [← Real.rpow_add hδ]; congr 1; rw [hlsExp_def]
      field_simp [hQ.ne', (by linarith : 2 * (homogDim n : ℝ) - d ≠ 0)]; ring
    calc δ ^ (d - 2 * (homogDim n : ℝ)) * (‖c‖ * ‖c'‖ * (frankLiebConst n d * B ^ 2))
        = frankLiebConst n d * ‖c‖ * ‖c'‖ *
            (δ ^ (-(homogDim n : ℝ) / hlsExp n d) *
              δ ^ (-(homogDim n : ℝ) / hlsExp n d)) * B ^ 2 := by
          rw [hδ_exp]; ring
      _ = frankLiebConst n d * (‖c‖ * δ ^ (-(homogDim n : ℝ) / hlsExp n d) * B) *
            (‖c'‖ * δ ^ (-(homogDim n : ℝ) / hlsExp n d) * B) := by ring

/-- **Optimality lower bound for the Frank–Lieb constant**: any constant $C \in \mathbb{R}$
bounding the bilinear HLS pairing for all $f, g \in L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$
($0 < d < Q_n$) satisfies $C_{\mathrm{FL}}(n, d) \le C$. -/
theorem frankLiebConst_le_of_forall_hls_bound {n : ℕ} {d C : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    (hC : ∀ f g : CRHeisenberg n → ℂ,
      MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) →
      MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) →
      ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
        C * (eLpNorm f (ENNReal.ofReal (hlsExp n d))
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
          (eLpNorm g (ENNReal.ofReal (hlsExp n d))
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal) :
    frankLiebConst n d ≤ C := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let f₀ : CRHeisenberg n → ℂ := fun η ↦ (1 : ℂ) * (frankLiebProfile n d (dilation 1 (1⁻¹ * η)) : ℂ)
  have hf₀ : MemLp f₀ (ENNReal.ofReal (hlsExp n d)) μ :=
    memLp_const_mul_frankLiebProfile_dilation hdQ zero_lt_one 1 1
  have hOpt : IsFrankLiebOptimizerPair n d f₀ f₀ :=
    Or.inr (Or.inr ⟨1, 1, 1, 1, zero_lt_one, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩)
  have heq := norm_integral_eq_frankLiebConst_of_isFrankLiebOptimizerPair hd0 hdQ hf₀ hf₀ hOpt
  have hle := hC f₀ f₀ hf₀ hf₀
  rw [heq] at hle
  have hN_pos : 0 < (eLpNorm f₀ (ENNReal.ofReal (hlsExp n d)) μ).toReal := by
    rw [eLpNorm_const_mul_frankLiebProfile_dilation hdQ zero_lt_one 1 1]
    have hbase : 0 < Real.pi ^ (n + 1) / ((2 : ℝ) ^ (2 * n) * (n ! : ℝ)) :=
      div_pos (pow_pos Real.pi_pos _) (mul_pos (by positivity) (Nat.cast_pos.mpr n.factorial_pos))
    exact ENNReal.toReal_pos
      (ENNReal.ofReal_pos.mpr (by simp [Real.rpow_pos_of_pos hbase])).ne' ENNReal.ofReal_ne_top
  nlinarith [mul_pos hN_pos hN_pos]

end BubbleEvaluation

/-! ### 4. Endpoint Base Case ($d = 0$) and Hypothesis-Sharpness Counterexamples -/

section EndpointAndSharpness

/-- **Unconditional sharp HLS inequality at the endpoint $d = 0$**: for all $n \in \mathbb{N}$ and
$f, g \in L^1(\mathbb{H}^n; \mathbb{C})$ (`hlsExp n 0 = 1`, `frankLiebConst n 0 = 1`),
$\bigl|\iint \overline{f(\eta)} g(\xi) \|\eta^{-1}\xi\|_K^{-0}\bigr| \le
  C_{\mathrm{FL}}(n, 0)\,\|f\|_{L^1}\,\|g\|_{L^1}$. -/
theorem norm_integral_le_frankLiebConst_zero {n : ℕ} {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n 0)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n 0)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ (0 : ℝ) : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
      frankLiebConst n 0 *
        (eLpNorm f (ENNReal.ofReal (hlsExp n 0))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n 0))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  rw [hlsExp_zero, ENNReal.ofReal_one] at hf hg ⊢
  have hf_int : Integrable f μ := memLp_one_iff_integrable.mp hf
  have hg_int : Integrable g μ := memLp_one_iff_integrable.mp hg
  simp only [Real.rpow_zero, Complex.ofReal_one, div_one, frankLiebConst_zero, one_mul,
    integral_const_mul, integral_mul_const, norm_mul]
  have hL : ‖∫ η, starRingEnd ℂ (f η) ∂μ‖ ≤ (eLpNorm f 1 μ).toReal := by
    calc ‖∫ η, starRingEnd ℂ (f η) ∂μ‖
      _ ≤ ∫ η, ‖starRingEnd ℂ (f η)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ η, ‖f η‖ ∂μ := by simp_rw [RCLike.norm_conj]
      _ = (eLpNorm f 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable]
  have hR : ‖∫ ξ, g ξ ∂μ‖ ≤ (eLpNorm g 1 μ).toReal := by
    calc ‖∫ ξ, g ξ ∂μ‖
      _ ≤ ∫ ξ, ‖g ξ‖ ∂μ := norm_integral_le_integral_norm _
      _ = (eLpNorm g 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hg_int.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable]
  exact mul_le_mul hL hR (norm_nonneg _) ENNReal.toReal_nonneg

/-- **Failure of optimizer bubble rigidity at the endpoint $d = 0$**: on every `CRHeisenberg n`,
the unit Korányi ball indicator pair $(f, f)$ with $f = \mathbf{1}_{B_K(1, 1)}$ belongs to $L^1$,
attains exact equality at $d = 0$, and yet does **not** satisfy `IsFrankLiebOptimizerPair n 0 f f`.
Thus the strict positivity hypothesis $0 < d$ is sharp for optimizer classification. -/
theorem exists_eq_at_zero_not_isFrankLiebOptimizerPair (n : ℕ) :
    ∃ f g : CRHeisenberg n → ℂ,
      MemLp f (ENNReal.ofReal (hlsExp n 0)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
      MemLp g (ENNReal.ofReal (hlsExp n 0)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
      ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ /
            ((koranyiNorm (η⁻¹ * ξ) ^ (0 : ℝ) : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ =
        frankLiebConst n 0 *
          (eLpNorm f (ENNReal.ofReal (hlsExp n 0))
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
          (eLpNorm g (ENNReal.ofReal (hlsExp n 0))
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ∧
      ¬ IsFrankLiebOptimizerPair n 0 f g := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) 1
  let f : CRHeisenberg n → ℂ := fun η ↦ ((B.indicator (fun _ ↦ (1 : ℝ)) η : ℝ) : ℂ)
  have hB_pos : 0 < μ B :=
    Metric.isOpen_ball.measure_pos μ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have hB_lt : μ B < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (lt_top_iff_ne_top.mpr (haarMeasure_closedBall_one_pos_and_ne_top n).2)
  have hf_mem : MemLp f (ENNReal.ofReal (hlsExp n 0)) μ := by
    rw [hlsExp_zero, ENNReal.ofReal_one]
    have heq : f = B.indicator (fun _ ↦ (1 : ℂ)) := by
      ext η; by_cases hη : η ∈ B <;> simp [f, hη]
    rw [heq]
    exact memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet (1 : ℂ) (Or.inr hB_lt.ne)
  refine ⟨f, f, hf_mem, hf_mem, ?_, ?_⟩
  · rw [hlsExp_zero, ENNReal.ofReal_one, frankLiebConst_zero, one_mul]
    simp only [Real.rpow_zero, Complex.ofReal_one, div_one, integral_const_mul, integral_mul_const,
      norm_mul]
    have hconj : ∀ η, starRingEnd ℂ (f η) = f η := fun η ↦ by simp [f]
    simp_rw [hconj]
    have hint_val : ∫ η, f η ∂μ = ((μ.real B : ℝ) : ℂ) := by
      dsimp only [f]
      rw [integral_complex_ofReal, integral_indicator_const _ Metric.isOpen_ball.measurableSet,
        smul_eq_mul, mul_one]
    have hnorm_val : (eLpNorm f 1 μ).toReal = μ.real B := by
      have hf_int : Integrable f μ := memLp_one_iff_integrable.mp
        (by simpa [hlsExp_zero] using hf_mem)
      rw [eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hf_int.aestronglyMeasurable]
      have hn : (fun η ↦ ‖f η‖) = B.indicator (fun _ ↦ (1 : ℝ)) := by
        ext η; by_cases hη : η ∈ B <;> simp [f, hη]
      rw [hn, integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
    rw [hint_val, hnorm_val, Complex.norm_of_nonneg measureReal_nonneg]
  · intro hOpt
    have hnot_zero : ¬ (f =ᵐ[μ] 0) := by
      intro hf0
      have hsub : B ⊆ {η | f η ≠ 0} := fun η hη ↦ by simp [f, hη]
      exact hB_pos.ne' (measure_mono_null hsub (ae_iff.mp hf0))
    rcases hOpt with hf0 | hf0 | ⟨c, _, δ, a, _, hfb, _⟩
    · exact hnot_zero hf0
    · exact hnot_zero hf0
    · have hc : c ≠ 0 := by
        intro rfl
        exact hnot_zero (hfb.trans (.of_forall fun _ ↦ by simp))
      let p₀ : CRHeisenberg n := ⟨0, 4⟩
      let B' : Set (CRHeisenberg n) := Metric.ball p₀ 1
      have hB'_pos : 0 < μ B' :=
        Metric.isOpen_ball.measure_pos μ ⟨p₀, Metric.mem_ball_self zero_lt_one⟩
      have hdist_p₀ : dist (1 : CRHeisenberg n) p₀ = 2 := by
        rw [dist_one_left, koranyiNorm_mk_zero, show |(4 : ℝ)| = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hB'_disj : ∀ η ∈ B', f η = 0 := by
        intro η hη
        have hlt : dist η p₀ < 1 := Metric.mem_ball.mp hη
        have hge : 1 ≤ dist η 1 := by
          have htri := dist_triangle (1 : CRHeisenberg n) η p₀
          rw [hdist_p₀, dist_comm 1 η] at htri; linarith
        have hnotB : η ∉ B := by rw [Metric.mem_ball]; linarith
        simp [f, hnotB]
      have hB'_bub_ne : ∀ η ∈ B', c * (frankLiebProfile n 0 (dilation δ (a⁻¹ * η)) : ℂ) ≠ 0 :=
        fun η _ ↦ mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (frankLiebProfile_ne_zero n 0 _))
      have hsub : B' ⊆ {η | f η ≠ c * (frankLiebProfile n 0 (dilation δ (a⁻¹ * η)) : ℂ)} :=
        fun η hη heq ↦ hB'_bub_ne η hη (heq.symm.trans (hB'_disj η hη))
      exact hB'_pos.ne' (measure_mono_null hsub (ae_iff.mp hfb))

/-- **Critical-exponent scaling sharpness**: for $0 < d < Q_n$ and any $q > 0$ with
$q \ne p_{n, d} = \frac{2 Q_n}{2 Q_n - d}$, there exists **no** finite constant $C \in \mathbb{R}$
bounding the quadratic Korányi Riesz pairing on $L^q(\mathbb{H}^n; \mathbb{C})$. -/
theorem not_exists_hls_bound_of_ne_hlsExp {n : ℕ} {d q : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) (hq0 : 0 < q) (hq_ne : q ≠ hlsExp n d) :
    ¬ ∃ C : ℝ, ∀ f : CRHeisenberg n → ℂ,
      MemLp f (ENNReal.ofReal q) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) →
      ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * f ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
        C * (eLpNorm f (ENNReal.ofReal q)
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 := by
  rintro ⟨C, hC⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) 1
  let indB : CRHeisenberg n → ℝ := B.indicator (fun _ ↦ 1)
  let f₀ : CRHeisenberg n → ℂ := fun η ↦ (indB η : ℂ)
  have hB_pos : 0 < μ B :=
    Metric.isOpen_ball.measure_pos μ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have hB_lt : μ B < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (lt_top_iff_ne_top.mpr (haarMeasure_closedBall_one_pos_and_ne_top n).2)
  have hf₀_mem : ∀ r : ℝ, MemLp f₀ (ENNReal.ofReal r) μ := by
    intro r
    have heq : f₀ = B.indicator (fun _ ↦ (1 : ℂ)) := by
      ext η; by_cases hη : η ∈ B <;> simp [f₀, indB, hη]
    rw [heq]
    exact memLp_indicator_const (ENNReal.ofReal r) measurableSet_ball.nullMeasurableSet (1 : ℂ)
      (Or.inr hB_lt.ne)
  let F₀ : CRHeisenberg n × CRHeisenberg n → ℝ :=
    fun z ↦ indB z.1 * indB z.2 / koranyiNorm (z.1⁻¹ * z.2) ^ d
  have hF₀_coe : (fun z : CRHeisenberg n × CRHeisenberg n ↦ (F₀ z : ℂ)) =
      fun z ↦ starRingEnd ℂ (f₀ z.1) * f₀ z.2 / ((koranyiNorm (z.1⁻¹ * z.2) ^ d : ℝ) : ℂ) := by
    ext z; simp [F₀, f₀]
  have hF₀_int_c : Integrable (fun z ↦ (F₀ z : ℂ)) (μ.prod μ) := by
    rw [hF₀_coe]
    exact integrable_frankLiebKernel_prod hd0 hdQ (hf₀_mem (hlsExp n d)) (hf₀_mem (hlsExp n d))
  have hF₀_int : Integrable F₀ (μ.prod μ) := Complex.reCLM.integrable_comp hF₀_int_c
  set I₀ : ℝ := ∫ z, F₀ z ∂(μ.prod μ)
  have hI₀_pos : 0 < I₀ := by
    let p₁ : CRHeisenberg n := 1
    let p₂ : CRHeisenberg n := ⟨0, 1 / 4⟩
    let U₁ : Set (CRHeisenberg n) := Metric.ball p₁ (1 / 5)
    let U₂ : Set (CRHeisenberg n) := Metric.ball p₂ (1 / 5)
    have hp₁₂ : dist p₁ p₂ = 1 / 2 := by
      rw [dist_one_left, koranyiNorm_mk_zero, show |(1 / 4 : ℝ)| = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hU₁_sub : U₁ ⊆ B := Metric.ball_subset_ball (by norm_num)
    have hU₂_sub : U₂ ⊆ B := fun ξ hξ ↦ by
      rw [Metric.mem_ball] at hξ ⊢
      calc dist ξ 1 ≤ dist ξ p₂ + dist p₂ 1 := dist_triangle _ _ _
        _ < 1 / 5 + 1 / 2 := by rw [dist_comm p₂ 1, hp₁₂]; linarith
        _ < 1 := by norm_num
    have hU₁_pos : 0 < μ U₁ :=
      Metric.isOpen_ball.measure_pos μ ⟨p₁, Metric.mem_ball_self (by norm_num)⟩
    have hU₂_pos : 0 < μ U₂ :=
      Metric.isOpen_ball.measure_pos μ ⟨p₂, Metric.mem_ball_self (by norm_num)⟩
    have hU₁_lt : μ U₁ < ⊤ := (measure_mono hU₁_sub).trans_lt hB_lt
    have hU₂_lt : μ U₂ < ⊤ := (measure_mono hU₂_sub).trans_lt hB_lt
    have hprod_meas : MeasurableSet (U₁ ×ˢ U₂) :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    have hprod_lt : (μ.prod μ) (U₁ ×ˢ U₂) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hU₁_lt hU₂_lt
    have hprod_pos : 0 < (μ.prod μ).real (U₁ ×ˢ U₂) := by
      rw [measureReal_def, Measure.prod_prod]
      exact ENNReal.toReal_pos (ENNReal.mul_pos hU₁_pos.ne' hU₂_pos.ne').ne'
        (ENNReal.mul_ne_top hU₁_lt.ne hU₂_lt.ne)
    have hlow : ∀ z ∈ U₁ ×ˢ U₂, (2 : ℝ) ^ (-d) ≤ F₀ z := by
      rintro ⟨η, ξ⟩ ⟨hη, hξ⟩
      have hηB : η ∈ B := hU₁_sub hη
      have hξB : ξ ∈ B := hU₂_sub hξ
      have hd_pos : 0 < koranyiNorm (η⁻¹ * ξ) := by
        rw [← dist_def]
        have htri1 := dist_triangle p₁ η ξ
        have htri2 := dist_triangle p₁ ξ p₂
        have h1 : dist p₁ η < 1 / 5 := by simpa [dist_comm] using Metric.mem_ball.mp hη
        have h2 : dist ξ p₂ < 1 / 5 := Metric.mem_ball.mp hξ
        linarith [hp₁₂]
      have hd_lt : koranyiNorm (η⁻¹ * ξ) < 2 := by
        rw [← dist_def]
        calc dist η ξ ≤ dist η 1 + dist 1 ξ := dist_triangle _ _ _
          _ < 1 + 1 := add_lt_add (Metric.mem_ball.mp hηB)
            (by simpa [dist_comm] using Metric.mem_ball.mp hξB)
          _ = 2 := by norm_num
      have hrpow_le : koranyiNorm (η⁻¹ * ξ) ^ d ≤ (2 : ℝ) ^ d :=
        Real.rpow_le_rpow hd_pos.le hd_lt.le hd0.le
      dsimp only [F₀, indB]
      rw [Set.indicator_of_mem hηB, Set.indicator_of_mem hξB, one_mul, one_div,
        Real.rpow_neg zero_le_two]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos d) hrpow_le
    calc 0 < (μ.prod μ).real (U₁ ×ˢ U₂) * (2 : ℝ) ^ (-d) :=
          mul_pos hprod_pos (Real.rpow_pos_of_pos zero_lt_two _)
      _ = ∫ _ in U₁ ×ˢ U₂, (2 : ℝ) ^ (-d) ∂(μ.prod μ) := by simp [smul_eq_mul]
      _ ≤ ∫ z in U₁ ×ˢ U₂, F₀ z ∂(μ.prod μ) :=
          setIntegral_mono_on (integrableOn_const (C := (2 : ℝ) ^ (-d)) (hs := hprod_lt.ne))
            hF₀_int.integrableOn hprod_meas hlow
      _ ≤ ∫ z, F₀ z ∂(μ.prod μ) :=
          setIntegral_le_integral hF₀_int (.of_forall fun z ↦
            div_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
              (Real.rpow_nonneg (koranyiNorm_nonneg _) d))
  have hI₀_norm :
      ‖∫ η, (∫ ξ, starRingEnd ℂ (f₀ η) * f₀ ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ‖ =
        I₀ := by
    rw [← integral_prod_frankLiebKernel_eq hd0 hdQ (hf₀_mem (hlsExp n d)) (hf₀_mem (hlsExp n d)),
      ← hF₀_coe, integral_complex_ofReal, Complex.norm_of_nonneg hI₀_pos.le]
  set N₀ : ℝ := (eLpNorm f₀ (ENNReal.ofReal q) μ).toReal
  have hN₀_pos : 0 < N₀ := by
    have heq : f₀ = B.indicator (fun _ ↦ (1 : ℂ)) := by
      ext η; by_cases hη : η ∈ B <;> simp [f₀, indB, hη]
    dsimp [N₀]; rw [heq, eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top]
    simp only [eNorm_one, one_mul, ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.toReal_pos (ENNReal.rpow_pos hB_pos hB_lt.ne).ne'
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq0.le) hB_lt.ne)
  let Q : ℝ := (homogDim n : ℝ)
  have hQ_pos : 0 < Q := homogDim_cast_pos n
  have hbound : ∀ r : ℝ, 0 < r → r ^ (2 * Q / q + d - 2 * Q) ≤ C * N₀ ^ 2 / I₀ := by
    intro r hr
    let fr : CRHeisenberg n → ℂ := fun η ↦ f₀ (dilation r (1⁻¹ * η))
    have hfr_mem : MemLp fr (ENNReal.ofReal q) μ :=
      memLp_comp_mul_left_dilation hq0 hr 1 (hf₀_mem q)
    have hstep := hC fr hfr_mem
    have hint_r := integral_frankLiebKernel_comp_mul_left_dilation d hr 1 f₀ f₀
    have hnorm_r : (eLpNorm fr (ENNReal.ofReal q) μ).toReal = r ^ (-Q / q) * N₀ := by
      dsimp [fr, N₀, Q]
      rw [eLpNorm_comp_mul_left_dilation hq0 hr 1 f₀,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
    dsimp only [fr] at hstep
    rw [hint_r, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr.le _), hI₀_norm, hnorm_r]
      at hstep
    have hr1 : 0 < r ^ (2 * Q / q) := Real.rpow_pos_of_pos hr _
    have hmul := mul_le_mul_of_nonneg_left hstep hr1.le
    have hL : r ^ (2 * Q / q) * (r ^ (d - 2 * Q) * I₀) = r ^ (2 * Q / q + d - 2 * Q) * I₀ := by
      rw [← mul_assoc, ← Real.rpow_add hr]; congr 2; ring
    have hR : r ^ (2 * Q / q) * (C * (r ^ (-Q / q) * N₀) ^ 2) = C * N₀ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-Q / q)), ← Real.rpow_mul hr.le,
        show (-Q / q) * ((2 : ℕ) : ℝ) = -(2 * Q / q) by push_cast; ring]
      have hcancel : r ^ (2 * Q / q) * r ^ (-(2 * Q / q)) = 1 := by
        rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      calc r ^ (2 * Q / q) * (C * (r ^ (-(2 * Q / q)) * N₀ ^ 2))
          = (r ^ (2 * Q / q) * r ^ (-(2 * Q / q))) * (C * N₀ ^ 2) := by ring
        _ = C * N₀ ^ 2 := by rw [hcancel, one_mul]
    rw [hL, hR] at hmul
    exact (le_div_iff₀ hI₀_pos).mpr hmul
  let E : ℝ := 2 * Q / q + d - 2 * Q
  have hE_ne : E ≠ 0 := by
    intro hE0
    have h1 : 2 * Q / q = 2 * Q - d := by dsimp [E] at hE0; linarith
    have h2Qd : 0 < 2 * Q - d := by dsimp [Q]; linarith
    apply hq_ne
    rw [hlsExp_def]; change q = 2 * Q / (2 * Q - d)
    exact eq_div_of_mul_eq h2Qd.ne' (by rw [← h1, mul_comm, div_mul_cancel₀ _ hq0.ne'])
  set M : ℝ := max 0 (C * N₀ ^ 2 / I₀) + 1
  have hM_pos : 0 < M := by positivity
  have hr_pos : 0 < M ^ E⁻¹ := Real.rpow_pos_of_pos hM_pos _
  have hbad := hbound (M ^ E⁻¹) hr_pos
  rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hE_ne, Real.rpow_one] at hbad
  linarith [le_max_right 0 (C * N₀ ^ 2 / I₀)]

end EndpointAndSharpness

end CRHeisenberg
