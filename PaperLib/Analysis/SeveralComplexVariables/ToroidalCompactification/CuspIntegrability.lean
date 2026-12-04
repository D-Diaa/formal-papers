module

public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.CuspIdeal
public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.LogarithmicVolume

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Haar vs. Poincaré $L^p$-Integrability on Toroidal Compactification Charts

On a smooth toroidal compactification chart attached to a toric cone $\sigma \subseteq V$ with
integral lattice $i : N \to V$, ray numbering $\kappa : \mathrm{ToricRay}(\sigma)
\xrightarrow{\sim} \mathrm{Fin}\,k$, and extending integral basis
$B : (\mathrm{ToricRay}(\sigma) \oplus \mathrm{Fin}\,l) \to N$, complex points of the affine toric
scheme embed into $\mathbb{C}^k \times (\mathbb{C}^\times)^l \subseteq \mathbb{C}^k \times
\mathbb{C}^l$ via `coneChartAmbient`.

This module bridges the algebraic toroidal cusp ideal (`CuspIdeal`) with multivariable singular
radial and logarithmic cusp integrals (`LogarithmicVolume`) on mixed-coordinate cusp neighborhoods
$U_\sigma(R, r_1, r_2) = \prod_{a=1}^k D^*(R_a) \times \prod_{c=1}^l A(r_{1, c}, r_{2, c})$:

1. **Toroidal chart monomials, cusp neighborhoods, and weights**: `chartMonomial` realizes
   semigroup characters $m \in \sigma^\vee \cap M$ in mixed ambient coordinates and agrees with
   evaluation on `MonoidAlgebra.single (ofAdd m) 1` along `coneChartAmbient`; `toroidalCuspNhds`,
   `logHaarChartWeight`, and `poincareChartWeight` model $U_\sigma(R, r_1, r_2)$,
   $W_{\mathrm{Haar}}$, and $W_{\mathrm{Poin}, \alpha}$.
2. **Four-way toroidal cusp equivalence**: for $R_a > 0$, $0 < r_{1, c} < r_{2, c}$, and $p > 0$,
   logarithmic Haar $L^p$-integrability of `chartMonomial` on `toroidalCuspNhds`, membership in
   `cuspDualSet`, membership of the integral monomial in `cuspIdeal ℤ`, and vanishing along every
   toric boundary ray divisor are equivalent (`toroidal_cusp_integrability_tfae`), with exact
   product integral formula `setIntegral_toroidalCuspNhds_logHaarChartWeight`.
3. **Unconditional Poincaré cusp $L^p$-integrability**: for $0 < R_a < 1$,
   $0 < r_{1, c} < r_{2, c}$, $\alpha > 1$, and $p \ge 0$, every holomorphic character $m \in
   \sigma^\vee \cap M$ (including $m = 0$) is $L^p$-integrable against `poincareChartWeight` on
   `toroidalCuspNhds`, with sharpness `1 < α` when $k > 0$.
4. **Mixed-chart witnesses**: on the rank-2 lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ with a
   rank-1 ray cone ($k = 1, l = 1$, chart $\mathbb{C} \times \mathbb{C}^\times$), $m = 0$ is
   Poincaré-integrable at $\alpha = 2$ yet not Haar-integrable, whereas an explicit mixed cuspidal
   character $z_1 u_1$ is Haar-integrable.

## Main declarations

- `PaperLib.Toric.chartMonomial`, `PaperLib.Toric.chartMonomial_coneChartAmbient`,
  `PaperLib.Toric.norm_chartMonomial_rpow`.
- `PaperLib.Toric.toroidalCuspNhds`,
  `PaperLib.Toric.toroidalCuspNhds_subset_mixedChartDomain`,
  `PaperLib.Toric.logHaarChartWeight`, `PaperLib.Toric.poincareChartWeight`.
- `PaperLib.Toric.integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet`,
  `PaperLib.Toric.integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_single_mem_cuspIdeal`,
  `PaperLib.Toric.integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_vanishes_on_toricBoundary`,
  `PaperLib.Toric.toroidal_cusp_integrability_tfae`,
  `PaperLib.Toric.setIntegral_toroidalCuspNhds_logHaarChartWeight`,
  `PaperLib.Toric.setIntegral_toroidalCuspNhds_logHaarChartWeight_pos`.
- `PaperLib.Toric.integrableOn_toroidalCuspNhds_poincareChartWeight`,
  `PaperLib.Toric.integrableOn_toroidalCuspNhds_poincareChartWeight_iff`.
- `PaperLib.Toric.cuspMixedRayCone`, `PaperLib.Toric.cuspMixedBasis`,
  `PaperLib.Toric.cuspMixedRayEquiv`.
-/

public section
noncomputable section

namespace PaperLib.Toric

open TauCeti.Toric

/-! ### Toroidal mixed-coordinate chart monomials, cusp neighborhoods, and chart weights -/

section ChartMonomial

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
  {k l : ℕ} {B : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
  (hB : ∀ ρ, IsPrimitiveGenerator i ρ (B (Sum.inl ρ))) (κ : ToricRay σ ≃ Fin k)

/-- The ambient mixed chart monomial $\chi^m_{B, \kappa} : \mathbb{C}^k \times \mathbb{C}^l \to
\mathbb{C}$ associated to a dual-semigroup character `m : dualSemigroup hi σ` in the coordinates of
an extending basis `B` and ray numbering `κ`. -/
def chartMonomial (m : dualSemigroup hi σ) (w : (Fin k → ℂ) × (Fin l → ℂ)) : ℂ :=
  (∏ a : Fin k, w.1 a ^ (regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a)) *
    ∏ c : Fin l, w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m).2 c

/-- Function-level unfolding formula for `chartMonomial`. -/
theorem chartMonomial_def (m : dualSemigroup hi σ) :
    chartMonomial hi hσ hB κ m = fun w : (Fin k → ℂ) × (Fin l → ℂ) ↦
      (∏ a : Fin k, w.1 a ^ (regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a)) *
        ∏ c : Fin l, w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m).2 c := (rfl)

/-- Pointwise evaluation of `chartMonomial hi hσ hB κ m` at `w : (Fin k → ℂ) × (Fin l → ℂ)`. -/
@[simp, grind =]
theorem chartMonomial_apply (m : dualSemigroup hi σ) (w : (Fin k → ℂ) × (Fin l → ℂ)) :
    chartMonomial hi hσ hB κ m w =
      (∏ a : Fin k, w.1 a ^ (regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a)) *
        ∏ c : Fin l, w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m).2 c := (rfl)

/-- The zero character induces the constant monomial `1` on all of `ℂ ^ k × ℂ ^ l`. -/
@[simp]
theorem chartMonomial_zero : chartMonomial hi hσ hB κ 0 = 1 := by
  ext w; simp [chartMonomial_apply]

/-- On `mixedChartDomain k l` (where all torus coordinates are nonzero), `chartMonomial` converts
addition in `dualSemigroup hi σ` into pointwise multiplication. -/
theorem chartMonomial_add {m₁ m₂ : dualSemigroup hi σ} {w : (Fin k → ℂ) × (Fin l → ℂ)}
    (hw : w ∈ mixedChartDomain k l) :
    chartMonomial hi hσ hB κ (m₁ + m₂) w =
      chartMonomial hi hσ hB κ m₁ w * chartMonomial hi hσ hB κ m₂ w := by
  rw [chartMonomial_apply, chartMonomial_apply, chartMonomial_apply, map_add]
  have h1 : (∏ a : Fin k, w.1 a ^ ((regularDualSemigroupEquiv hi hσ hB m₁ +
        regularDualSemigroupEquiv hi hσ hB m₂).1 (κ.symm a))) =
      (∏ a : Fin k, w.1 a ^ (regularDualSemigroupEquiv hi hσ hB m₁).1 (κ.symm a)) *
        ∏ a : Fin k, w.1 a ^ (regularDualSemigroupEquiv hi hσ hB m₂).1 (κ.symm a) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ pow_add (w.1 a) _ _
  have h2 : (∏ c : Fin l, w.2 c ^ ((regularDualSemigroupEquiv hi hσ hB m₁ +
        regularDualSemigroupEquiv hi hσ hB m₂).2 c)) =
      (∏ c : Fin l, w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m₁).2 c) *
        ∏ c : Fin l, w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m₂).2 c := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ zpow_add₀ (mem_mixedChartDomain.mp hw c) _ _
  rw [h1, h2, mul_mul_mul_comm]

/-- Evaluating `chartMonomial` along the ambient analytic cone chart `coneChartAmbient` recovers
evaluation of the complex point `x` at the semigroup monomial `MonoidAlgebra.single (ofAdd m) 1`. -/
theorem chartMonomial_coneChartAmbient (m : dualSemigroup hi σ)
    (x : AffineSemigroupComplexPoint (dualSemigroup hi σ)) :
    chartMonomial hi hσ hB κ m (coneChartAmbient hi hσ hB κ x) =
      x (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) := by
  let _ : Fintype (ToricRay σ) := Fintype.ofEquiv (Fin k) κ.symm
  let z := coneChartEquiv hi hσ hB x
  conv_rhs => rw [← (coneChartEquiv hi hσ hB).symm_apply_apply x]
  rw [coneChartEquiv_symm_apply_single hi hσ hB z m, chartMonomial_apply]
  congr 1
  · rw [Finsupp.prod_fintype _ _ (fun ρ ↦ pow_zero (z.1 ρ)), ← κ.symm.prod_comp]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [coneChartAmbient_fst_apply]
  · rw [Finsupp.prod_fintype _ _ (fun c ↦ zpow_zero (z.2 c)), ← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, coneChartAmbient_snd_apply]

/-- Norm-power factorization of `chartMonomial` into boundary radial powers and torus Laurent
norm-powers for any real exponent `p : ℝ`. -/
theorem norm_chartMonomial_rpow (m : dualSemigroup hi σ) (w : (Fin k → ℂ) × (Fin l → ℂ))
    (p : ℝ) :
    ‖chartMonomial hi hσ hB κ m w‖ ^ p =
      (∏ a : Fin k, ‖w.1 a‖ ^ (((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p)) *
        ∏ c : Fin l, ‖w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m).2 c‖ ^ p := by
  rw [chartMonomial_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    norm_prod, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) p,
    ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) p]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]

end ChartMonomial

section CuspNhdsAndWeights

/-- The toroidal cusp neighborhood $U_\sigma(R, r_1, r_2) = \prod_{a=1}^k D^*(R_a) \times
\prod_{c=1}^l A(r_{1, c}, r_{2, c}) \subseteq \mathbb{C}^k \times \mathbb{C}^l$. -/
def toroidalCuspNhds {k l : ℕ} (R : Fin k → ℝ) (r₁ r₂ : Fin l → ℝ) :
    Set ((Fin k → ℂ) × (Fin l → ℂ)) :=
  puncturedPolydisc R ×ˢ
    Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c)

/-- Explicit Cartesian-product formula for `toroidalCuspNhds`. -/
theorem toroidalCuspNhds_def {k l : ℕ} (R : Fin k → ℝ) (r₁ r₂ : Fin l → ℝ) :
    toroidalCuspNhds R r₁ r₂ =
      puncturedPolydisc R ×ˢ
        Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c) := (rfl)

/-- A point `w : (Fin k → ℂ) × (Fin l → ℂ)` belongs to `toroidalCuspNhds R r₁ r₂` iff `w.1` lies
in `puncturedPolydisc R` and each `w.2 c` lies in the open annulus
`Metric.ball 0 (r₂ c) \ Metric.closedBall 0 (r₁ c)`. -/
@[grind =]
theorem mem_toroidalCuspNhds_iff {k l : ℕ} {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ}
    {w : (Fin k → ℂ) × (Fin l → ℂ)} :
    w ∈ toroidalCuspNhds R r₁ r₂ ↔
      w.1 ∈ puncturedPolydisc R ∧
        ∀ c, w.2 c ∈ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c) := by
  simp [toroidalCuspNhds_def]

/-- `toroidalCuspNhds R r₁ r₂` is open in `(Fin k → ℂ) × (Fin l → ℂ)`. -/
theorem isOpen_toroidalCuspNhds {k l : ℕ} (R : Fin k → ℝ) (r₁ r₂ : Fin l → ℝ) :
    IsOpen (toroidalCuspNhds R r₁ r₂) :=
  (isOpen_puncturedPolydisc R).prod
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)

/-- `toroidalCuspNhds R r₁ r₂` is Borel measurable in `(Fin k → ℂ) × (Fin l → ℂ)`. -/
theorem measurableSet_toroidalCuspNhds {k l : ℕ} (R : Fin k → ℝ) (r₁ r₂ : Fin l → ℝ) :
    MeasurableSet (toroidalCuspNhds R r₁ r₂) :=
  (isOpen_toroidalCuspNhds R r₁ r₂).measurableSet

private lemma annulusPolydisc_nonempty {l : ℕ} {r₁ r₂ : Fin l → ℝ}
    (hr₁ : ∀ c, 0 ≤ r₁ c) (hr : ∀ c, r₁ c < r₂ c) :
    (Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c)).Nonempty := by
  refine ⟨fun c ↦ (((r₁ c + r₂ c) / 2 : ℝ) : ℂ), fun c _ ↦ ?_⟩
  have hmid₁ : r₁ c < (r₁ c + r₂ c) / 2 := by linarith [hr c]
  have hmid₂ : (r₁ c + r₂ c) / 2 < r₂ c := by linarith [hr c]
  have hnorm : ‖(((r₁ c + r₂ c) / 2 : ℝ) : ℂ)‖ = (r₁ c + r₂ c) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ((hr₁ c).trans_lt hmid₁).le]
  simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hnorm]
  exact ⟨hmid₂, hmid₁⟩

/-- When `0 < R a` and `0 ≤ r₁ c < r₂ c`, `toroidalCuspNhds R r₁ r₂` is nonempty. -/
theorem toroidalCuspNhds_nonempty {k l : ℕ} {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ}
    (hR : ∀ a, 0 < R a) (hr₁ : ∀ c, 0 ≤ r₁ c) (hr : ∀ c, r₁ c < r₂ c) :
    (toroidalCuspNhds R r₁ r₂).Nonempty :=
  (puncturedPolydisc_nonempty_of_pos hR).prod (annulusPolydisc_nonempty hr₁ hr)

/-- When `0 ≤ r₁ c` for every torus coordinate `c`, `toroidalCuspNhds R r₁ r₂` lies inside
`mixedChartDomain k l`. -/
theorem toroidalCuspNhds_subset_mixedChartDomain {k l : ℕ} (R : Fin k → ℝ)
    {r₁ : Fin l → ℝ} (hr₁ : ∀ c, 0 ≤ r₁ c) (r₂ : Fin l → ℝ) :
    toroidalCuspNhds R r₁ r₂ ⊆ mixedChartDomain k l := by
  intro w hw
  rw [mem_mixedChartDomain]
  intro c
  have hc := (mem_toroidalCuspNhds_iff.mp hw).2 c
  rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hc
  exact norm_pos_iff.mp ((hr₁ c).trans_lt hc.2)

/-- The logarithmic Haar chart weight $W_{\mathrm{Haar}}(z, u) = \prod_a \|z_a\|^{-2}
\prod_c \|u_c\|^{-2}$ on `(Fin k → ℂ) × (Fin l → ℂ)`. -/
def logHaarChartWeight (k l : ℕ) (w : (Fin k → ℂ) × (Fin l → ℂ)) : ℝ :=
  (∏ a : Fin k, ‖w.1 a‖ ^ (-2 : ℝ)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ)

/-- Function-level unfolding formula for `logHaarChartWeight`. -/
theorem logHaarChartWeight_def (k l : ℕ) :
    logHaarChartWeight k l = fun w : (Fin k → ℂ) × (Fin l → ℂ) ↦
      (∏ a : Fin k, ‖w.1 a‖ ^ (-2 : ℝ)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ) := (rfl)

/-- Pointwise evaluation of `logHaarChartWeight k l` at `w : (Fin k → ℂ) × (Fin l → ℂ)`. -/
@[simp, grind =]
theorem logHaarChartWeight_apply (k l : ℕ) (w : (Fin k → ℂ) × (Fin l → ℂ)) :
    logHaarChartWeight k l w =
      (∏ a : Fin k, ‖w.1 a‖ ^ (-2 : ℝ)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ) := (rfl)

/-- `logHaarChartWeight` is nonnegative everywhere on `(Fin k → ℂ) × (Fin l → ℂ)`. -/
theorem logHaarChartWeight_nonneg {k l : ℕ} (w : (Fin k → ℂ) × (Fin l → ℂ)) :
    0 ≤ logHaarChartWeight k l w := by
  rw [logHaarChartWeight_apply]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- On `toroidalCuspNhds R r₁ r₂` with `0 ≤ r₁ c`, `logHaarChartWeight` is strictly positive. -/
theorem logHaarChartWeight_pos {k l : ℕ} {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ}
    (hr₁ : ∀ c, 0 ≤ r₁ c) {w : (Fin k → ℂ) × (Fin l → ℂ)}
    (hw : w ∈ toroidalCuspNhds R r₁ r₂) : 0 < logHaarChartWeight k l w := by
  obtain ⟨hw₁, hw₂⟩ := mem_toroidalCuspNhds_iff.mp hw
  rw [logHaarChartWeight_apply]
  refine mul_pos (Finset.prod_pos fun a _ ↦ ?_) (Finset.prod_pos fun c _ ↦ ?_)
  · exact Real.rpow_pos_of_pos
      (norm_pos_of_mem_puncturedDisc (mem_puncturedPolydisc_iff.mp hw₁ a)) _
  · have hc := hw₂ c
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hc
    exact Real.rpow_pos_of_pos ((hr₁ c).trans_lt hc.2) _

/-- The Poincaré cusp chart weight $W_{\mathrm{Poin}, \alpha}(z, u) =
\prod_a \omega_\alpha(z_a) \prod_c \|u_c\|^{-2}$ on `(Fin k → ℂ) × (Fin l → ℂ)`. -/
def poincareChartWeight (k l : ℕ) (α : ℝ) (w : (Fin k → ℂ) × (Fin l → ℂ)) : ℝ :=
  (∏ a : Fin k, poincareCuspDensity α (w.1 a)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ)

/-- Function-level unfolding formula for `poincareChartWeight`. -/
theorem poincareChartWeight_def (k l : ℕ) (α : ℝ) :
    poincareChartWeight k l α = fun w : (Fin k → ℂ) × (Fin l → ℂ) ↦
      (∏ a : Fin k, poincareCuspDensity α (w.1 a)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ) := (rfl)

/-- Pointwise evaluation of `poincareChartWeight k l α` at `w : (Fin k → ℂ) × (Fin l → ℂ)`. -/
@[simp, grind =]
theorem poincareChartWeight_apply (k l : ℕ) (α : ℝ) (w : (Fin k → ℂ) × (Fin l → ℂ)) :
    poincareChartWeight k l α w =
      (∏ a : Fin k, poincareCuspDensity α (w.1 a)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ) := (rfl)

/-- On `toroidalCuspNhds R r₁ r₂` with `R a ≤ 1`, `poincareChartWeight` is nonnegative. -/
theorem poincareChartWeight_nonneg {k l : ℕ} {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {α : ℝ}
    (hR : ∀ a, R a ≤ 1) {w : (Fin k → ℂ) × (Fin l → ℂ)}
    (hw : w ∈ toroidalCuspNhds R r₁ r₂) : 0 ≤ poincareChartWeight k l α w := by
  have hw₁ := (mem_toroidalCuspNhds_iff.mp hw).1
  rw [poincareChartWeight_apply]
  exact mul_nonneg
    (Finset.prod_nonneg fun a _ ↦
      poincareCuspDensity_nonneg (hR a) (mem_puncturedPolydisc_iff.mp hw₁ a))
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- On `toroidalCuspNhds R r₁ r₂` with `R a ≤ 1` and `0 ≤ r₁ c`, `poincareChartWeight` is strictly
positive. -/
theorem poincareChartWeight_pos {k l : ℕ} {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {α : ℝ}
    (hR : ∀ a, R a ≤ 1) (hr₁ : ∀ c, 0 ≤ r₁ c) {w : (Fin k → ℂ) × (Fin l → ℂ)}
    (hw : w ∈ toroidalCuspNhds R r₁ r₂) : 0 < poincareChartWeight k l α w := by
  obtain ⟨hw₁, hw₂⟩ := mem_toroidalCuspNhds_iff.mp hw
  rw [poincareChartWeight_apply]
  refine mul_pos
    (Finset.prod_pos fun a _ ↦ poincareCuspDensity_pos (hR a) (mem_puncturedPolydisc_iff.mp hw₁ a))
    (Finset.prod_pos fun c _ ↦ ?_)
  have hc := hw₂ c
  rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hc
  exact Real.rpow_pos_of_pos ((hr₁ c).trans_lt hc.2) _

end CuspNhdsAndWeights

/-! ### Four-way toroidal cusp equivalence for logarithmic Haar $L^p$-integrability -/

section CuspEquivalence

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
  {k l : ℕ} {B : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
  (hB : ∀ ρ, IsPrimitiveGenerator i ρ (B (Sum.inl ρ))) (κ : ToricRay σ ≃ Fin k)

private lemma logHaar_integrand_eqOn {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} (p : ℝ)
    (m : dualSemigroup hi σ) :
    Set.EqOn
      (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w)
      (fun w ↦
        (∏ a : Fin k,
          ‖w.1 a‖ ^ (((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p - 2)) *
          ∏ c : Fin l, (‖w.2 c ^ (regularDualSemigroupEquiv hi hσ hB m).2 c‖ ^ p *
            ‖w.2 c‖ ^ (-2 : ℝ)))
      (toroidalCuspNhds R r₁ r₂) := by
  intro w hw
  have hw₁ := (mem_toroidalCuspNhds_iff.mp hw).1
  dsimp only
  rw [norm_chartMonomial_rpow, logHaarChartWeight_apply, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hpos : 0 < ‖w.1 a‖ := norm_pos_of_mem_puncturedDisc (mem_puncturedPolydisc_iff.mp hw₁ a)
  rw [← Real.rpow_add hpos, sub_eq_add_neg]

private lemma measure_annulusPolydisc_ne_zero {r₁ r₂ : Fin l → ℝ}
    (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) :
    MeasureTheory.volume
      (Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c)) ≠ 0 := by
  have hopen :
      IsOpen (Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  exact (hopen.measure_pos MeasureTheory.volume
    (annulusPolydisc_nonempty (fun c ↦ (hr₁ c).le) hr)).ne'

/-- Logarithmic Haar $L^p$-integrability criterion (`p > 0`): `‖chartMonomial ... m w‖ ^ p *
logHaarChartWeight k l w` is integrable on `toroidalCuspNhds R r₁ r₂` iff `m ∈ cuspDualSet hi σ`. -/
theorem integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet
    {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {p : ℝ}
    (hR : ∀ a, 0 < R a) (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (hp : 0 < p)
    (m : dualSemigroup hi σ) :
    MeasureTheory.IntegrableOn
      (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w)
      (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume ↔ m ∈ cuspDualSet hi σ := by
  let n : Fin k → ℕ := fun a ↦ (regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a)
  let d : Fin l → ℤ := fun c ↦ (regularDualSemigroupEquiv hi hσ hB m).2 c
  let A : Set (Fin l → ℂ) :=
    Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c)
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet
  have hP_ne : MeasureTheory.volume (puncturedPolydisc R) ≠ 0 :=
    ((isOpen_puncturedPolydisc R).measure_pos MeasureTheory.volume
      (puncturedPolydisc_nonempty_of_pos hR)).ne'
  have hA_ne : MeasureTheory.volume A ≠ 0 := measure_annulusPolydisc_ne_zero hr₁ hr
  have hf_pos : ∀ z ∈ puncturedPolydisc R, 0 < ∏ a : Fin k, ‖z a‖ ^ ((n a : ℝ) * p - 2) :=
    fun z hz ↦ Finset.prod_pos fun a _ ↦
      Real.rpow_pos_of_pos (norm_pos_of_mem_puncturedDisc (mem_puncturedPolydisc_iff.mp hz a)) _
  have hg_pos : ∀ u ∈ A, 0 < ∏ c : Fin l, (‖u c ^ d c‖ ^ p * ‖u c‖ ^ (-2 : ℝ)) := by
    intro u hu
    refine Finset.prod_pos fun c _ ↦ ?_
    have hc := hu c trivial
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hc
    have hu_pos : 0 < ‖u c‖ := (hr₁ c).trans hc.2
    have hud_pos : 0 < ‖u c ^ d c‖ := norm_pos_iff.mpr (zpow_ne_zero _ (norm_pos_iff.mp hu_pos))
    exact mul_pos (Real.rpow_pos_of_pos hud_pos p) (Real.rpow_pos_of_pos hu_pos (-2))
  rw [MeasureTheory.integrableOn_congr_fun (logHaar_integrand_eqOn hi hσ hB κ p m)
      (measurableSet_toroidalCuspNhds R r₁ r₂),
    toroidalCuspNhds_def]
  change MeasureTheory.IntegrableOn
    (fun w : (Fin k → ℂ) × (Fin l → ℂ) ↦
      (∏ a : Fin k, ‖w.1 a‖ ^ ((n a : ℝ) * p - 2)) *
        ∏ c : Fin l, (‖w.2 c ^ d c‖ ^ p * ‖w.2 c‖ ^ (-2 : ℝ)))
    (puncturedPolydisc R ×ˢ A) (MeasureTheory.volume.prod MeasureTheory.volume) ↔ _
  rw [integrableOn_prod_mul_iff_of_pos (measurableSet_puncturedPolydisc R) hA_meas hP_ne hA_ne
      hf_pos hg_pos,
    and_iff_left (integrableOn_univ_pi_annulus_zpow_rpow_mul_inv_sq hr₁ hr d p),
    integrableOn_puncturedPolydisc_rpow_iff hR,
    mem_cuspDualSet_iff_regularDualSemigroupEquiv_pos hi hσ hB]
  refine ⟨fun h ρ ↦ ?_, fun h a ↦ ?_⟩
  · have ha := h (κ ρ)
    have hmul : 0 < ((regularDualSemigroupEquiv hi hσ hB m).1 ρ : ℝ) * p := by
      simpa only [n, κ.symm_apply_apply] using (by linarith : 0 < (n (κ ρ) : ℝ) * p)
    exact Nat.cast_pos.mp ((mul_pos_iff_of_pos_right hp).mp hmul)
  · have hpos : 0 < (n a : ℝ) * p := mul_pos (Nat.cast_pos.mpr (h (κ.symm a))) hp
    linarith

/-- Logarithmic Haar $L^p$-integrability (`p > 0`) is equivalent to membership of the integral
monomial `AddMonoidAlgebra.single m 1` in `cuspIdeal ℤ hi σ`. -/
theorem integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_single_mem_cuspIdeal
    {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {p : ℝ}
    (hR : ∀ a, 0 < R a) (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (hp : 0 < p)
    (m : dualSemigroup hi σ) :
    MeasureTheory.IntegrableOn
      (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w)
      (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume ↔
      AddMonoidAlgebra.single m (1 : ℤ) ∈ cuspIdeal ℤ hi σ :=
  (integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet
    hi hσ hB κ hR hr₁ hr hp m).trans (single_mem_cuspIdeal_iff one_ne_zero).symm

/-- Logarithmic Haar $L^p$-integrability (`p > 0`) is equivalent to vanishing of the character
monomial along every toric boundary ray divisor `(coneChartEquiv hi hσ hB x).1 ρ = 0`. -/
theorem integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_vanishes_on_toricBoundary
    {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {p : ℝ}
    (hR : ∀ a, 0 < R a) (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (hp : 0 < p)
    (m : dualSemigroup hi σ) :
    MeasureTheory.IntegrableOn
      (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w)
      (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume ↔
      ∀ (ρ : ToricRay σ) (x : AffineSemigroupComplexPoint (dualSemigroup hi σ)),
        (coneChartEquiv hi hσ hB x).1 ρ = 0 →
          x (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) = 0 :=
  (integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet
    hi hσ hB κ hR hr₁ hr hp m).trans (mem_cuspDualSet_iff_vanishes_on_toricBoundary hi hσ hB m)

/-- **Four-way toroidal cusp equivalence**: for `0 < R a`, `0 < r₁ c < r₂ c`, and `0 < p`,
logarithmic Haar $L^p$-integrability on `toroidalCuspNhds`, membership in `cuspDualSet`,
membership of `single m 1` in `cuspIdeal ℤ`, and toric boundary vanishing are equivalent. -/
theorem toroidal_cusp_integrability_tfae
    {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {p : ℝ}
    (hR : ∀ a, 0 < R a) (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (hp : 0 < p)
    (m : dualSemigroup hi σ) :
    [MeasureTheory.IntegrableOn
        (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w)
        (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume,
      m ∈ cuspDualSet hi σ,
      AddMonoidAlgebra.single m (1 : ℤ) ∈ cuspIdeal ℤ hi σ,
      ∀ (ρ : ToricRay σ) (x : AffineSemigroupComplexPoint (dualSemigroup hi σ)),
        (coneChartEquiv hi hσ hB x).1 ρ = 0 →
          x (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) = 0].TFAE := by
  tfae_have 1 ↔ 2 :=
    integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet hi hσ hB κ hR hr₁ hr hp m
  tfae_have 2 ↔ 3 := (single_mem_cuspIdeal_iff one_ne_zero).symm
  tfae_have 2 ↔ 4 := mem_cuspDualSet_iff_vanishes_on_toricBoundary hi hσ hB m
  tfae_finish

/-- Exact closed-form product factorization of the logarithmic Haar $L^p$-integral over
`toroidalCuspNhds R r₁ r₂` for a cuspidal character `m ∈ cuspDualSet hi σ`. -/
theorem setIntegral_toroidalCuspNhds_logHaarChartWeight
    {R : Fin k → ℝ} (hR : ∀ a, 0 < R a) (r₁ r₂ : Fin l → ℝ) {p : ℝ} (hp : 0 < p)
    {m : dualSemigroup hi σ} (hm : m ∈ cuspDualSet hi σ) :
    ∫ w in toroidalCuspNhds R r₁ r₂,
        ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w =
      (∏ a : Fin k,
        (2 * Real.pi / (((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p) *
          R a ^ (((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p))) *
        ∏ c : Fin l, ∫ u : ℂ in Metric.ball 0 (r₂ c) \ Metric.closedBall 0 (r₁ c),
          ‖u ^ (regularDualSemigroupEquiv hi hσ hB m).2 c‖ ^ p * ‖u‖ ^ (-2 : ℝ) := by
  have hm_pos := (mem_cuspDualSet_iff_regularDualSemigroupEquiv_pos hi hσ hB m).mp hm
  have hα : ∀ a : Fin k,
      -2 < ((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p - 2 := by
    intro a
    have hmul : 0 < ((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p :=
      mul_pos (Nat.cast_pos.mpr (hm_pos (κ.symm a))) hp
    linarith
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_toroidalCuspNhds R r₁ r₂)
      (logHaar_integrand_eqOn hi hσ hB κ p m),
    toroidalCuspNhds_def]
  change ∫ w : (Fin k → ℂ) × (Fin l → ℂ), _
    ∂((MeasureTheory.volume.prod MeasureTheory.volume).restrict _) = _
  rw [← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul
      (fun z : Fin k → ℂ ↦
        ∏ a : Fin k, ‖z a‖ ^ (((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p - 2))
      (fun u : Fin l → ℂ ↦
        ∏ c : Fin l, (‖u c ^ (regularDualSemigroupEquiv hi hσ hB m).2 c‖ ^ p * ‖u c‖ ^ (-2 : ℝ))),
    setIntegral_puncturedPolydisc_rpow hR hα, MeasureTheory.volume_pi,
    setIntegral_univ_pi_prod _
      (fun c u ↦ ‖u ^ (regularDualSemigroupEquiv hi hσ hB m).2 c‖ ^ p * ‖u‖ ^ (-2 : ℝ))]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [sub_add_cancel]

/-- Strict positivity of the logarithmic Haar $L^p$-integral over `toroidalCuspNhds R r₁ r₂` for
`m ∈ cuspDualSet hi σ` when `0 < R a`, `0 < r₁ c < r₂ c`, and `0 < p`. -/
theorem setIntegral_toroidalCuspNhds_logHaarChartWeight_pos
    {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {p : ℝ}
    (hR : ∀ a, 0 < R a) (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (hp : 0 < p)
    {m : dualSemigroup hi σ} (hm : m ∈ cuspDualSet hi σ) :
    0 < ∫ w in toroidalCuspNhds R r₁ r₂,
      ‖chartMonomial hi hσ hB κ m w‖ ^ p * logHaarChartWeight k l w := by
  have hm_pos := (mem_cuspDualSet_iff_regularDualSemigroupEquiv_pos hi hσ hB m).mp hm
  rw [setIntegral_toroidalCuspNhds_logHaarChartWeight hi hσ hB κ hR r₁ r₂ hp hm]
  refine mul_pos (Finset.prod_pos fun a _ ↦ ?_) (Finset.prod_pos fun c _ ↦
    setIntegral_annulus_zpow_rpow_mul_inv_sq_pos (hr₁ c) (hr c) _ p)
  have hexp : 0 < ((regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a) : ℝ) * p :=
    mul_pos (Nat.cast_pos.mpr (hm_pos (κ.symm a))) hp
  exact mul_pos (div_pos (mul_pos zero_lt_two Real.pi_pos) hexp)
    (Real.rpow_pos_of_pos (hR a) _)

end CuspEquivalence

/-! ### Unconditional Poincaré cusp $L^p$-integrability of holomorphic toroidal characters -/

section PoincareIntegrability

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
  {k l : ℕ} {B : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
  (hB : ∀ ρ, IsPrimitiveGenerator i ρ (B (Sum.inl ρ))) (κ : ToricRay σ ≃ Fin k)

private lemma continuousAt_finset_prod_aux {X α M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset α) {f : α → X → M} {x : X}
    (hf : ∀ a ∈ s, ContinuousAt (f a) x) :
    ContinuousAt (fun y ↦ ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Unconditional Poincaré cusp $L^p$-integrability**: for `0 < R a < 1`, `0 < r₁ c < r₂ c`,
`1 < α`, and `0 ≤ p`, *every* character `m : dualSemigroup hi σ` (including boundary-nonvanishing
characters such as `m = 0`) satisfies `IntegrableOn` against `poincareChartWeight k l α` on
`toroidalCuspNhds R r₁ r₂`. -/
theorem integrableOn_toroidalCuspNhds_poincareChartWeight
    {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ} {α p : ℝ}
    (hR₀ : ∀ a, 0 < R a) (hR₁ : ∀ a, R a < 1)
    (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (hα : 1 < α) (hp : 0 ≤ p)
    (m : dualSemigroup hi σ) :
    MeasureTheory.IntegrableOn
      (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * poincareChartWeight k l α w)
      (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume := by
  let n : Fin k → ℕ := fun a ↦ (regularDualSemigroupEquiv hi hσ hB m).1 (κ.symm a)
  let d : Fin l → ℤ := fun c ↦ (regularDualSemigroupEquiv hi hσ hB m).2 c
  have hmaj_bdry : MeasureTheory.IntegrableOn
      (fun z : Fin k → ℂ ↦ ∏ a, poincareCuspDensity α (z a))
      (puncturedPolydisc R) MeasureTheory.volume :=
    (integrableOn_puncturedPolydisc_poincareCuspDensity_iff hR₀ hR₁ (fun _ ↦ α)).mpr fun _ ↦ hα
  have hmaj_tor : MeasureTheory.IntegrableOn
      (fun u : Fin l → ℂ ↦ ∏ c, (‖u c ^ d c‖ ^ p * ‖u c‖ ^ (-2 : ℝ)))
      (Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c))
      MeasureTheory.volume :=
    integrableOn_univ_pi_annulus_zpow_rpow_mul_inv_sq hr₁ hr d p
  have hmaj : MeasureTheory.IntegrableOn
      (fun w : (Fin k → ℂ) × (Fin l → ℂ) ↦
        (∏ a, poincareCuspDensity α (w.1 a)) * ∏ c, (‖w.2 c ^ d c‖ ^ p * ‖w.2 c‖ ^ (-2 : ℝ)))
      (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume := by
    rw [MeasureTheory.IntegrableOn, toroidalCuspNhds_def]
    change MeasureTheory.Integrable _ ((MeasureTheory.volume.prod MeasureTheory.volume).restrict _)
    rw [← MeasureTheory.Measure.prod_restrict]
    exact hmaj_bdry.mul_prod hmaj_tor
  have hcont : ContinuousOn
      (fun w ↦ ‖chartMonomial hi hσ hB κ m w‖ ^ p * poincareChartWeight k l α w)
      (toroidalCuspNhds R r₁ r₂) := by
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := mem_toroidalCuspNhds_iff.mp hw
    have hw_fst_ne : ∀ a, w.1 a ≠ 0 :=
      fun a ↦ (mem_puncturedDisc_iff.mp (mem_puncturedPolydisc_iff.mp hw₁ a)).2
    have hw_snd_ne : ∀ c, w.2 c ≠ 0 := by
      intro c
      have hc := hw₂ c
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hc
      exact norm_pos_iff.mp ((hr₁ c).trans hc.2)
    have hmon_cont : ContinuousAt (chartMonomial hi hσ hB κ m) w := by
      rw [chartMonomial_def]
      refine (continuousAt_finset_prod_aux Finset.univ fun a _ ↦ ?_).mul
        (continuousAt_finset_prod_aux Finset.univ fun c _ ↦ ?_)
      · exact ((continuous_apply a).comp continuous_fst).continuousAt.pow _
      · exact ((continuous_apply c).comp continuous_snd).continuousAt.zpow₀ _ (Or.inl (hw_snd_ne c))
    have hmon_ne : ‖chartMonomial hi hσ hB κ m w‖ ≠ 0 := by
      rw [norm_ne_zero_iff, chartMonomial_apply]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (hw_fst_ne a))
        (Finset.prod_ne_zero_iff.mpr fun c _ ↦ zpow_ne_zero _ (hw_snd_ne c))
    have hpoin_cont : ContinuousAt (poincareChartWeight k l α) w := by
      rw [poincareChartWeight_def]
      refine (continuousAt_finset_prod_aux Finset.univ fun a _ ↦ ?_).mul
        (continuousAt_finset_prod_aux Finset.univ fun c _ ↦ ?_)
      · have hza := mem_puncturedPolydisc_iff.mp hw₁ a
        have hza_pos := norm_pos_of_mem_puncturedDisc hza
        have hza_lt : ‖w.1 a‖ < 1 := (mem_puncturedDisc_iff.mp hza).1.trans (hR₁ a)
        have hlog_ne : -Real.log ‖w.1 a‖ ≠ 0 := (neg_pos.mpr (Real.log_neg hza_pos hza_lt)).ne'
        have hc_norm : ContinuousAt (fun x : (Fin k → ℂ) × (Fin l → ℂ) ↦ ‖x.1 a‖) w :=
          ((continuous_apply a).comp continuous_fst).continuousAt.norm
        rw [poincareCuspDensity_def]
        exact (hc_norm.rpow_const (Or.inl hza_pos.ne')).mul
          ((hc_norm.log hza_pos.ne').neg.rpow_const (Or.inl hlog_ne))
      · exact (((continuous_apply c).comp continuous_snd).continuousAt.norm).rpow_const
          (Or.inl (norm_ne_zero_iff.mpr (hw_snd_ne c)))
    exact ((hmon_cont.norm.rpow_const (Or.inl hmon_ne)).mul hpoin_cont).continuousWithinAt
  refine hmaj.mono' (hcont.aestronglyMeasurable (measurableSet_toroidalCuspNhds R r₁ r₂)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_toroidalCuspNhds R r₁ r₂)] with w hw
  have hw_nn : 0 ≤ ‖chartMonomial hi hσ hB κ m w‖ ^ p * poincareChartWeight k l α w :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (poincareChartWeight_nonneg (fun a ↦ (hR₁ a).le) hw)
  rw [Real.norm_of_nonneg hw_nn, norm_chartMonomial_rpow, poincareChartWeight_apply,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun c _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) _))
  gcongr with a
  · intro b _
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (poincareCuspDensity_nonneg (hR₁ b).le
        (mem_puncturedPolydisc_iff.mp (mem_toroidalCuspNhds_iff.mp hw).1 b))
  · have hza := mem_puncturedPolydisc_iff.mp (mem_toroidalCuspNhds_iff.mp hw).1 a
    have hle_one : ‖w.1 a‖ ^ ((n a : ℝ) * p) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _)
        ((mem_puncturedDisc_iff.mp hza).1.trans (hR₁ a)).le
        (mul_nonneg (Nat.cast_nonneg _) hp)
    exact mul_le_of_le_one_left (poincareCuspDensity_nonneg (hR₁ a).le hza) hle_one

/-- Converse sharpness of `integrableOn_toroidalCuspNhds_poincareChartWeight` at `m = 0`: when the
cone has at least one boundary ray (`0 < k`), `poincareChartWeight k l α` is integrable on
`toroidalCuspNhds R r₁ r₂` if and only if `1 < α`. -/
theorem integrableOn_toroidalCuspNhds_poincareChartWeight_iff
    {k l : ℕ} (hk : 0 < k) {R : Fin k → ℝ} {r₁ r₂ : Fin l → ℝ}
    (hR₀ : ∀ a, 0 < R a) (hR₁ : ∀ a, R a < 1)
    (hr₁ : ∀ c, 0 < r₁ c) (hr : ∀ c, r₁ c < r₂ c) (α : ℝ) :
    MeasureTheory.IntegrableOn (poincareChartWeight k l α)
      (toroidalCuspNhds R r₁ r₂) MeasureTheory.volume ↔ 1 < α := by
  let A : Set (Fin l → ℂ) :=
    Set.univ.pi fun c ↦ Metric.ball (0 : ℂ) (r₂ c) \ Metric.closedBall 0 (r₁ c)
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet
  have hP_ne : MeasureTheory.volume (puncturedPolydisc R) ≠ 0 :=
    ((isOpen_puncturedPolydisc R).measure_pos MeasureTheory.volume
      (puncturedPolydisc_nonempty_of_pos hR₀)).ne'
  have hA_ne : MeasureTheory.volume A ≠ 0 := measure_annulusPolydisc_ne_zero hr₁ hr
  have hf_pos : ∀ z ∈ puncturedPolydisc R, 0 < ∏ a : Fin k, poincareCuspDensity α (z a) :=
    fun z hz ↦ Finset.prod_pos fun a _ ↦
      poincareCuspDensity_pos (hR₁ a).le (mem_puncturedPolydisc_iff.mp hz a)
  have hg_pos : ∀ u ∈ A, 0 < ∏ c : Fin l, ‖u c‖ ^ (-2 : ℝ) := by
    intro u hu
    refine Finset.prod_pos fun c _ ↦ ?_
    have hc := hu c trivial
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hc
    exact Real.rpow_pos_of_pos ((hr₁ c).trans hc.2) (-2)
  have htor_int : MeasureTheory.IntegrableOn (fun u : Fin l → ℂ ↦ ∏ c, ‖u c‖ ^ (-2 : ℝ))
      A MeasureTheory.volume := by
    simpa only [zpow_zero, norm_one, Real.rpow_zero, one_mul] using
      integrableOn_univ_pi_annulus_zpow_rpow_mul_inv_sq hr₁ hr (fun _ ↦ 0) 0
  rw [poincareChartWeight_def, toroidalCuspNhds_def]
  change MeasureTheory.IntegrableOn
    (fun w : (Fin k → ℂ) × (Fin l → ℂ) ↦
      (∏ a : Fin k, poincareCuspDensity α (w.1 a)) * ∏ c : Fin l, ‖w.2 c‖ ^ (-2 : ℝ))
    (puncturedPolydisc R ×ˢ A) (MeasureTheory.volume.prod MeasureTheory.volume) ↔ 1 < α
  rw [integrableOn_prod_mul_iff_of_pos (measurableSet_puncturedPolydisc R) hA_meas hP_ne hA_ne
      hf_pos hg_pos,
    and_iff_left htor_int,
    integrableOn_puncturedPolydisc_poincareCuspDensity_iff hR₀ hR₁]
  exact ⟨fun h ↦ h ⟨0, hk⟩, fun h _ ↦ h⟩

end PoincareIntegrability

/-! ### Domain-authentic mixed-chart witnesses (`k = 1, l = 1` in `ℝ²`) -/

section Witnesses

/-- The rank-1 ray cone in `Fin 2 → ℝ` generated by the first standard integer basis vector
`(1, 0)`, whose analytic toric chart is the nontrivial mixed space `ℂ × ℂˣ` (`k = 1, l = 1`). -/
def cuspMixedRayCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) 0)}

/-- Explicit singleton cone-hull definition of `cuspMixedRayCone`. -/
theorem cuspMixedRayCone_def :
    cuspMixedRayCone =
      PointedCone.hull ℝ {((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) 0)} :=
  (rfl)

private lemma cuspMixedRayGen_ne_zero :
    ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) 0) ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [Pi.basisFun_apply] at h0

/-- `cuspMixedRayCone` is a regular cone for `isIntegralLattice_intCast 2`. -/
theorem isRegularCone_cuspMixedRayCone :
    IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) cuspMixedRayCone :=
  isRegularCone_hull_singleton (isIntegralLattice_intCast 2)
    ((Pi.basisFun ℤ (Fin 2)).isPrimitive 0)

/-- `cuspMixedRayCone` has a unique toric ray. -/
instance instUniqueToricRayCuspMixedRayCone : Unique (ToricRay cuspMixedRayCone) := by
  have hne : ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) 0) ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [Pi.basisFun_apply] at h0
  rw [cuspMixedRayCone_def]
  exact ⟨⟨ToricRay.hullSingleton hne⟩, ToricRay.eq_hullSingleton hne⟩

private def cuspMixedBasisEquiv : (ToricRay cuspMixedRayCone ⊕ Fin 1) ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun j := if j = 0 then Sum.inl default else Sum.inr 0
  left_inv x := by
    rcases x with ρ | c
    · simp [Subsingleton.elim ρ default]
    · simp [Subsingleton.elim c 0]
  right_inv j := by fin_cases j <;> rfl

/-- Standard integral basis of `Fin 2 → ℤ` reindexed by `ToricRay cuspMixedRayCone ⊕ Fin 1`,
placing the primitive ray generator `(1, 0)` in the boundary slot and `(0, 1)` in the complementary
torus slot. -/
def cuspMixedBasis : Module.Basis (ToricRay cuspMixedRayCone ⊕ Fin 1) ℤ (Fin 2 → ℤ) :=
  (Pi.basisFun ℤ (Fin 2)).reindex cuspMixedBasisEquiv.symm

/-- `cuspMixedBasis` places the primitive ray generator of `cuspMixedRayCone` in its boundary
slot. -/
theorem isPrimitiveGenerator_cuspMixedBasis (ρ : ToricRay cuspMixedRayCone) :
    IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ρ
      (cuspMixedBasis (Sum.inl ρ)) := by
  have happly : cuspMixedBasis (Sum.inl ρ) = Pi.basisFun ℤ (Fin 2) 0 := by
    simp [cuspMixedBasis, cuspMixedBasisEquiv]
  rw [happly, isPrimitiveGenerator_iff]
  refine ⟨?_, (Pi.basisFun ℤ (Fin 2)).isPrimitive 0⟩
  clear happly; revert ρ; rw [cuspMixedRayCone_def]; intro ρ
  rw [ToricRay.eq_hullSingleton cuspMixedRayGen_ne_zero ρ, ToricRay.mem_hullSingleton]
  exact PointedCone.subset_hull (Set.mem_singleton _)

/-- Ray numbering `ToricRay cuspMixedRayCone ≃ Fin 1` for `cuspMixedRayCone`. -/
def cuspMixedRayEquiv : ToricRay cuspMixedRayCone ≃ Fin 1 :=
  Equiv.ofUnique _ _

/-- Domain-authentic `k = 1, l = 1` mixed-chart witnesses on `(Fin 1 → ℂ) × (Fin 1 → ℂ)` over the
rank-2 lattice `isIntegralLattice_intCast 2` and ray cone `cuspMixedRayCone`:
1. `m = 0` (`chartMonomial = 1`) is $L^2$-integrable against `poincareChartWeight 1 1 2` on
   `D*(1/2) × A(1, 2)` yet NOT $L^2$-integrable against `logHaarChartWeight 1 1`;
2. An explicit mixed cuspidal character `m ∈ cuspDualSet` with nonzero torus exponent IS
   $L^2$-integrable against `logHaarChartWeight 1 1`. -/
private theorem exists_cuspMixedRayCone_poincare_and_logHaar_witnesses :
    Nontrivial ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ∧
      MeasureTheory.IntegrableOn
        (fun w ↦ ‖chartMonomial (isIntegralLattice_intCast 2)
          isRegularCone_cuspMixedRayCone.toIsToricCone isPrimitiveGenerator_cuspMixedBasis
          cuspMixedRayEquiv 0 w‖ ^ (2 : ℝ) * poincareChartWeight 1 1 2 w)
        (toroidalCuspNhds (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2)) MeasureTheory.volume ∧
      ¬ MeasureTheory.IntegrableOn
        (fun w ↦ ‖chartMonomial (isIntegralLattice_intCast 2)
          isRegularCone_cuspMixedRayCone.toIsToricCone isPrimitiveGenerator_cuspMixedBasis
          cuspMixedRayEquiv 0 w‖ ^ (2 : ℝ) * logHaarChartWeight 1 1 w)
        (toroidalCuspNhds (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2)) MeasureTheory.volume ∧
      ∃ m : dualSemigroup (isIntegralLattice_intCast 2) cuspMixedRayCone,
        m ∈ cuspDualSet (isIntegralLattice_intCast 2) cuspMixedRayCone ∧
        (regularDualSemigroupEquiv (isIntegralLattice_intCast 2)
          isRegularCone_cuspMixedRayCone.toIsToricCone isPrimitiveGenerator_cuspMixedBasis m).2 0 ≠
            0 ∧
        MeasureTheory.IntegrableOn
          (fun w ↦ ‖chartMonomial (isIntegralLattice_intCast 2)
            isRegularCone_cuspMixedRayCone.toIsToricCone isPrimitiveGenerator_cuspMixedBasis
            cuspMixedRayEquiv m w‖ ^ (2 : ℝ) * logHaarChartWeight 1 1 w)
          (toroidalCuspNhds (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2)) MeasureTheory.volume := by
  let hi₂ := isIntegralLattice_intCast 2
  let hσ := isRegularCone_cuspMixedRayCone.toIsToricCone
  let hB := isPrimitiveGenerator_cuspMixedBasis
  let κ₁ := cuspMixedRayEquiv
  have hR₀ : ∀ _ : Fin 1, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hR₁ : ∀ _ : Fin 1, (1 / 2 : ℝ) < 1 := fun _ ↦ by norm_num
  have hr₁ : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ by norm_num
  have hr : ∀ _ : Fin 1, (1 : ℝ) < 2 := fun _ ↦ by norm_num
  have hne_bot : cuspMixedRayCone ≠ ⊥ := by
    intro hbot
    have hmem : ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) 0) ∈
        cuspMixedRayCone := PointedCone.subset_hull (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact cuspMixedRayGen_ne_zero hmem
  refine ⟨inferInstance,
    integrableOn_toroidalCuspNhds_poincareChartWeight hi₂ hσ hB κ₁ hR₀ hR₁ hr₁ hr one_lt_two
      zero_le_two 0,
    fun h0 ↦ zero_notMem_cuspDualSet hi₂ hne_bot
      ((integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet
        hi₂ hσ hB κ₁ hR₀ hr₁ hr zero_lt_two 0).mp h0), ?_⟩
  let mCusp := dualSemigroupCoord hi₂ hσ hB (Sum.inl default) +
    dualSemigroupCoord hi₂ hσ hB (Sum.inr 0)
  have hmCusp : mCusp ∈ cuspDualSet hi₂ cuspMixedRayCone := by
    rw [mem_cuspDualSet_iff_regularDualSemigroupEquiv_pos hi₂ hσ hB]
    intro ρ
    rw [Subsingleton.elim ρ default, map_add]
    simp
  have hmTorus : (regularDualSemigroupEquiv hi₂ hσ hB mCusp).2 0 ≠ 0 := by
    rw [map_add]
    simp only [Prod.snd_add, Finsupp.coe_add, Pi.add_apply, regularDualSemigroupEquiv_snd_apply]
    rw [dualSemigroupCoord_apply_basis_of_ne hi₂ hσ hB (by simp),
      dualSemigroupCoord_apply_basis_self hi₂ hσ hB (Sum.inr 0)]
    norm_num
  exact ⟨mCusp, hmCusp, hmTorus,
    (integrableOn_toroidalCuspNhds_logHaarChartWeight_iff_mem_cuspDualSet
      hi₂ hσ hB κ₁ hR₀ hr₁ hr zero_lt_two mCusp).mpr hmCusp⟩

end Witnesses

end PaperLib.Toric
