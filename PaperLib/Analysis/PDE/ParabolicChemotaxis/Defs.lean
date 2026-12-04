module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Parabolic--Elliptic Attraction--Repulsion Chemotaxis: Definitions, Balances, and Uniqueness

Formalizes the classical parabolic--elliptic attraction--repulsion chemotaxis system on Euclidean
`GaussGreenBundle` domains, its critical-mass parameter regime, unconditional conservation of mass
and screened elliptic $L^1(\Omega)$ balances, and unconditional uniqueness of classical solutions
and maximal finite-time blow-up horizons in every spatial dimension $n \ge 1$.

## Main definitions

- `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsAttractionDominated`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.criticalChemotacticMass`: attraction-dominated
  regime $\chi\alpha - \xi\gamma > 0$ and planar critical mass
  $\frac{4\pi}{\chi\alpha - \xi\gamma}$.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.chemotaxisFlux`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.chemotaxisParabolicRHS`: chemotactic flux
  $\nabla u - \chi u \nabla v + \xi u \nabla w$ and its divergence expansion identities.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsClassicalChemotaxisSolution`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.HasLInftyBlowUp`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsGlobalBoundedChemotaxisSolution`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsLocalBlowUpChemotaxisSolution`: classical local,
  global bounded, and finite-time $L^\infty$-blowing-up solution predicates.

## Main results

- `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsClassicalChemotaxisSolution.integral_u_eq_initial`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsClassicalChemotaxisSolution.beta_mul_integral_v_eq`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.IsClassicalChemotaxisSolution.delta_mul_integral_w_eq`:
  unconditional mass conservation and screened elliptic $L^1(\Omega)$ balances.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.eqOn_of_isClassicalChemotaxisSolution`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.eqOn_of_isGlobalBoundedChemotaxisSolution`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.tStar_eq_and_eqOn_of_isLocalBlowUpChemotaxisSolution`:
  unconditional standard Lean axioms classical uniqueness and uniqueness of maximal blow-up time on
  bounded Gauss--Green domains.

## References

- E. F. Keller and L. A. Segel, *Initiation of slime mold aggregation viewed as an instability*,
  J. Theor. Biol. **26** (1970), no. 3, 399--415, DOI `10.1016/0022-5193(70)90092-5`.
- H. Amann, *Nonhomogeneous linear and quasilinear elliptic and parabolic boundary value problems*,
  in *Function Spaces, Differential Operators and Nonlinear Analysis*, Teubner-Texte zur Mathematik,
  Vol. 133, Vieweg+Teubner, Stuttgart, 1993, pp. 9--126, DOI `10.1007/978-3-663-11336-2_1`.
- D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations **215** (2005), no. 1, 52--107, DOI `10.1016/j.jde.2004.10.022`.
- Y. Tao and Z.-A. Wang, *Competing effects of attraction vs. repulsion in chemotaxis*, Math. Models
  Methods Appl. Sci. **23** (2013), no. 1, 1--36, DOI `10.1142/S0218202512500443`.
- Q. Guo, Z. Jiang, and S. Zheng, *Critical mass for an attraction--repulsion chemotaxis system*,
  Applicable Analysis **97** (2018), no. 13, 2349--2354, DOI `10.1080/00036811.2017.1366989`.

## Tags

chemotaxis, attraction-repulsion, Keller-Segel, parabolic PDE, classical uniqueness, mass balance
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace PaperLib.Analysis.PDE.ParabolicChemotaxis

open TauCeti.PDE

/-! ### Section 1: Attraction-Dominated Regime and Planar Critical Mass -/

section CriticalMassRegime

/-- Attraction-dominated chemotactic parameter regime $\chi \alpha - \xi \gamma > 0$. -/
@[expose] def IsAttractionDominated (α γ χ ξ : ℝ) : Prop := 0 < χ * α - ξ * γ

/-- Definitional unfolding of `IsAttractionDominated`. -/
theorem isAttractionDominated_def (α γ χ ξ : ℝ) :
    IsAttractionDominated α γ χ ξ = (0 < χ * α - ξ * γ) := rfl

/-- Characterization of `IsAttractionDominated`. -/
@[grind =] theorem isAttractionDominated_iff {α γ χ ξ : ℝ} :
    IsAttractionDominated α γ χ ξ ↔ 0 < χ * α - ξ * γ := Iff.rfl

/-- Planar critical chemotactic mass $\frac{4\pi}{\chi \alpha - \xi \gamma}$. -/
@[expose] def criticalChemotacticMass (α γ χ ξ : ℝ) : ℝ := 4 * Real.pi / (χ * α - ξ * γ)

/-- Definitional unfolding of `criticalChemotacticMass`. -/
theorem criticalChemotacticMass_def (α γ χ : ℝ) :
    criticalChemotacticMass α γ χ = fun ξ ↦ 4 * Real.pi / (χ * α - ξ * γ) := rfl

/-- Evaluation formula for `criticalChemotacticMass`. -/
@[grind =] theorem criticalChemotacticMass_apply (α γ χ ξ : ℝ) :
    criticalChemotacticMass α γ χ ξ = 4 * Real.pi / (χ * α - ξ * γ) := rfl

/-- In the attraction-dominated regime $\chi \alpha - \xi \gamma > 0$, critical mass is $> 0$. -/
theorem criticalChemotacticMass_pos {α γ χ ξ : ℝ} (h : IsAttractionDominated α γ χ ξ) :
    0 < criticalChemotacticMass α γ χ ξ :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (isAttractionDominated_iff.mp h)

/-- At zero repulsion $\xi = 0$, the critical mass equals $\frac{4\pi}{\chi \alpha}$. -/
theorem criticalChemotacticMass_zero_repulsion (α γ χ : ℝ) :
    criticalChemotacticMass α γ χ 0 = 4 * Real.pi / (χ * α) := by
  simp [criticalChemotacticMass_apply]

end CriticalMassRegime

/-! ### Section 2: Chemotactic Flux, Parabolic Operator, and Classical Solution Predicates -/

section ChemotaxisSystem

variable {n : ℕ}

/-- Linearity of `fderivDivergence` on three-term $C^1$ vector-field combinations. -/
theorem fderivDivergence_linear_comb3 (a b c : ℝ)
    {F G H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ a • F y + b • G y + c • H y) x =
      a * fderivDivergence F x + b * fderivDivergence G x + c * fderivDivergence H x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    fderivDivergence_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : ∀ {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      ContDiff ℝ 1 K → DifferentiableAt ℝ (fun y ↦ K y j) x := fun hK ↦
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      hK).differentiable one_ne_zero x
  have hF' := hd hF; have hG' := hd hG; have hH' := hd hH
  have h1 : fderiv ℝ (fun y ↦ (a * F y j + b * G y j) + c * H y j) x =
      fderiv ℝ (fun y ↦ a * F y j + b * G y j) x + fderiv ℝ (fun y ↦ c * H y j) x :=
    fderiv_fun_add ((hF'.const_mul a).add (hG'.const_mul b)) (hH'.const_mul c)
  have h2 : fderiv ℝ (fun y ↦ a * F y j + b * G y j) x =
      fderiv ℝ (fun y ↦ a * F y j) x + fderiv ℝ (fun y ↦ b * G y j) x :=
    fderiv_fun_add (hF'.const_mul a) (hG'.const_mul b)
  change (fderiv ℝ (fun y ↦ (a * F y j + b * G y j) + c * H y j) x) _ = _
  rw [h1, h2, fderiv_const_mul hF', fderiv_const_mul hG', fderiv_const_mul hH',
    add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Pointwise chemotactic flux $\nabla u - \chi u \nabla v + \xi u \nabla w$ on $\mathbb{R}^n$. -/
@[expose] def chemotaxisFlux (χ ξ : ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient u x - (χ * u x) • gradient v x + (ξ * u x) • gradient w x

/-- Definitional unfolding of `chemotaxisFlux`. -/
theorem chemotaxisFlux_def (χ ξ : ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ) :
    chemotaxisFlux χ ξ u v w =
      fun x ↦ gradient u x - (χ * u x) • gradient v x + (ξ * u x) • gradient w x := rfl

/-- Pointwise evaluation of `chemotaxisFlux`. -/
@[grind =] theorem chemotaxisFlux_apply (χ ξ : ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    chemotaxisFlux χ ξ u v w x =
      gradient u x - (χ * u x) • gradient v x + (ξ * u x) • gradient w x := rfl

/-- Smoothness: $u, v, w \in C^2$ implies `chemotaxisFlux χ ξ u v w` is $C^1$. -/
theorem contDiff_chemotaxisFlux (χ ξ : ℝ) {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (chemotaxisFlux χ ξ u v w) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  rw [chemotaxisFlux_def]
  exact ((contDiff_gradient (k := 1) hu).sub
      ((contDiff_const.mul hu1).smul (contDiff_gradient (k := 1) hv))).add
    ((contDiff_const.mul hu1).smul (contDiff_gradient (k := 1) hw))

/-- Parabolic right-hand side $\nabla \cdot (\nabla u - \chi u \nabla v + \xi u \nabla w)$. -/
@[expose] def chemotaxisParabolicRHS (χ ξ : ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderivDivergence (chemotaxisFlux χ ξ u v w) x

/-- Definitional unfolding of `chemotaxisParabolicRHS`. -/
theorem chemotaxisParabolicRHS_def (χ ξ : ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ) :
    chemotaxisParabolicRHS χ ξ u v w = fderivDivergence (chemotaxisFlux χ ξ u v w) := rfl

/-- Pointwise evaluation of `chemotaxisParabolicRHS`. -/
@[grind =] theorem chemotaxisParabolicRHS_apply (χ ξ : ℝ)
    (u v w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    chemotaxisParabolicRHS χ ξ u v w x = fderivDivergence (chemotaxisFlux χ ξ u v w) x := rfl

/-- Divergence expansion $\Delta u - \chi\mathrm{div}(u\nabla v) + \xi\mathrm{div}(u\nabla w)$. -/
theorem chemotaxisParabolicRHS_eq (χ ξ : ℝ) {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (x : EuclideanSpace ℝ (Fin n)) :
    chemotaxisParabolicRHS χ ξ u v w x =
      Δ u x - χ * fderivDivergence (fun y ↦ u y • gradient v y) x +
        ξ * fderivDivergence (fun y ↦ u y • gradient w y) x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hgu : ContDiff ℝ 1 (gradient u) := contDiff_gradient (k := 1) hu
  have huv : ContDiff ℝ 1 (fun y ↦ u y • gradient v y) := hu1.smul (contDiff_gradient (k := 1) hv)
  have huw : ContDiff ℝ 1 (fun y ↦ u y • gradient w y) := hu1.smul (contDiff_gradient (k := 1) hw)
  have hflux : chemotaxisFlux χ ξ u v w = fun y ↦
      (1 : ℝ) • gradient u y + (-χ) • (u y • gradient v y) + ξ • (u y • gradient w y) :=
    funext fun y ↦ by
      simp only [chemotaxisFlux_apply, one_smul, smul_smul, sub_eq_add_neg, neg_mul, neg_smul]
  rw [chemotaxisParabolicRHS_apply, hflux,
    fderivDivergence_linear_comb3 1 (-χ) ξ hgu huv huw x,
    fderivDivergence_gradient_eq_laplacian hu x]; ring

/-- Product-rule expansion of `chemotaxisParabolicRHS` for $u, v, w \in C^2(\mathbb{R}^n)$. -/
theorem chemotaxisParabolicRHS_eq_expanded (χ ξ : ℝ) {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (x : EuclideanSpace ℝ (Fin n)) :
    chemotaxisParabolicRHS χ ξ u v w x =
      Δ u x - χ * (⟪gradient u x, gradient v x⟫_ℝ + u x * Δ v x) +
        ξ * (⟪gradient u x, gradient w x⟫_ℝ + u x * Δ w x) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  rw [chemotaxisParabolicRHS_eq χ ξ hu hv hw x,
    fderivDivergence_smul_eq hu1 (contDiff_gradient (k := 1) hv) x,
    fderivDivergence_smul_eq hu1 (contDiff_gradient (k := 1) hw) x,
    fderivDivergence_gradient_eq_laplacian hv x, fderivDivergence_gradient_eq_laplacian hw x]

/-- Elliptic-coupled expansion substituting the screened Poisson equations for $v$ and $w$. -/
theorem chemotaxisParabolicRHS_eq_of_elliptic {α β γ δ χ ξ : ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    {x : EuclideanSpace ℝ (Fin n)}
    (hev : 0 = Δ v x + α * u x - β * v x) (hew : 0 = Δ w x + γ * u x - δ * w x) :
    chemotaxisParabolicRHS χ ξ u v w x =
      Δ u x - χ * ⟪gradient u x, gradient v x⟫_ℝ + ξ * ⟪gradient u x, gradient w x⟫_ℝ
        + (α * χ - ξ * γ) * u x ^ 2 - χ * β * u x * v x + ξ * δ * u x * w x := by
  rw [chemotaxisParabolicRHS_eq_expanded χ ξ hu hv hw x,
    show Δ v x = β * v x - α * u x by linarith,
    show Δ w x = δ * w x - γ * u x by linarith]; ring

/-- Classical solution predicate for the attraction--repulsion system on `D` over $[0, T)$. -/
@[expose] def IsClassicalChemotaxisSolution (D : GaussGreenBundle n) (α β γ δ χ ξ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) : Prop :=
  0 < T ∧ (∀ x ∈ closure D.interiorSet, u x 0 = u₀ x) ∧
  (∀ x ∈ closure D.interiorSet, ∀ t ∈ Ico 0 T, 0 ≤ u x t ∧ 0 ≤ v x t ∧ 0 ≤ w x t) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2)
    (closure D.interiorSet ×ˢ Ico 0 T) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ v p.1 p.2)
    (closure D.interiorSet ×ˢ Ico 0 T) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1 p.2)
    (closure D.interiorSet ×ˢ Ico 0 T) ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t) ∧
    IsClassicalScreenedNeumannSolution D β (fun x ↦ α * u x t) (fun x ↦ v x t) ∧
    IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * u x t) (fun x ↦ w x t)) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    chemotaxisParabolicRHS χ ξ (fun y ↦ u y p.2) (fun y ↦ v y p.2) (fun y ↦ w y p.2) p.1)
    (closure D.interiorSet ×ˢ Ioo 0 T) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, HasDerivAt (u x)
    (chemotaxisParabolicRHS χ ξ (fun y ↦ u y t) (fun y ↦ v y t) (fun y ↦ w y t) x) t) ∧
  (∀ x ∈ D.boundarySet, ∀ t ∈ Ioo 0 T, ⟪gradient (fun y ↦ u y t) x, D.outwardNormal x⟫_ℝ = 0)

/-- Characterization of `IsClassicalChemotaxisSolution`. -/
@[grind =]
theorem isClassicalChemotaxisSolution_iff {D : GaussGreenBundle n} {α β γ δ χ ξ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} :
    IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T ↔
      0 < T ∧ (∀ x ∈ closure D.interiorSet, u x 0 = u₀ x) ∧
      (∀ x ∈ closure D.interiorSet, ∀ t ∈ Ico 0 T, 0 ≤ u x t ∧ 0 ≤ v x t ∧ 0 ≤ w x t) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2)
        (closure D.interiorSet ×ˢ Ico 0 T) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ v p.1 p.2)
        (closure D.interiorSet ×ˢ Ico 0 T) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1 p.2)
        (closure D.interiorSet ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t) ∧
        IsClassicalScreenedNeumannSolution D β (fun x ↦ α * u x t) (fun x ↦ v x t) ∧
        IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * u x t) (fun x ↦ w x t)) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        chemotaxisParabolicRHS χ ξ (fun y ↦ u y p.2) (fun y ↦ v y p.2) (fun y ↦ w y p.2) p.1)
        (closure D.interiorSet ×ˢ Ioo 0 T) ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, HasDerivAt (u x)
        (chemotaxisParabolicRHS χ ξ (fun y ↦ u y t) (fun y ↦ v y t) (fun y ↦ w y t) x) t) ∧
      (∀ x ∈ D.boundarySet, ∀ t ∈ Ioo 0 T,
        ⟪gradient (fun y ↦ u y t) x, D.outwardNormal x⟫_ℝ = 0) := Iff.rfl

section SolutionProjections
variable {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ}
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  (h : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T)
include h
/-- Strict positivity of the existence horizon $T > 0$. -/
theorem IsClassicalChemotaxisSolution.horizon_pos : 0 < T := h.1

/-- Pointwise attainment of the initial datum $u(\cdot, 0) = u_0$ on $\overline{\Omega}$. -/
theorem IsClassicalChemotaxisSolution.u_zero :
    ∀ x ∈ closure D.interiorSet, u x 0 = u₀ x := h.2.1

/-- Pointwise nonnegativity of the cell density $u$ on $\overline{\Omega} \times [0, T)$. -/
theorem IsClassicalChemotaxisSolution.u_nonneg {x} (hx : x ∈ closure D.interiorSet)
    {t} (ht : t ∈ Ico 0 T) : 0 ≤ u x t := (h.2.2.1 x hx t ht).1

/-- Pointwise nonnegativity of the chemoattractant $v$ on $\overline{\Omega} \times [0, T)$. -/
theorem IsClassicalChemotaxisSolution.v_nonneg {x} (hx : x ∈ closure D.interiorSet)
    {t} (ht : t ∈ Ico 0 T) : 0 ≤ v x t := (h.2.2.1 x hx t ht).2.1

/-- Pointwise nonnegativity of the chemorepellent $w$ on $\overline{\Omega} \times [0, T)$. -/
theorem IsClassicalChemotaxisSolution.w_nonneg {x} (hx : x ∈ closure D.interiorSet)
    {t} (ht : t ∈ Ico 0 T) : 0 ≤ w x t := (h.2.2.1 x hx t ht).2.2

/-- Joint continuity of $u$ on $\overline{\Omega} \times [0, T)$. -/
theorem IsClassicalChemotaxisSolution.continuousOn_u :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2)
      (closure D.interiorSet ×ˢ Ico 0 T) := h.2.2.2.1

/-- Joint continuity of $v$ on $\overline{\Omega} \times [0, T)$. -/
theorem IsClassicalChemotaxisSolution.continuousOn_v :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ v p.1 p.2)
      (closure D.interiorSet ×ˢ Ico 0 T) := h.2.2.2.2.1

/-- Joint continuity of $w$ on $\overline{\Omega} \times [0, T)$. -/
theorem IsClassicalChemotaxisSolution.continuousOn_w :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1 p.2)
      (closure D.interiorSet ×ˢ Ico 0 T) :=
  h.2.2.2.2.2.1

/-- Spatial $C^2$ regularity of $u(\cdot, t)$ for $t \in (0, T)$. -/
theorem IsClassicalChemotaxisSolution.contDiff_u {t} (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 2 (fun x ↦ u x t) := (h.2.2.2.2.2.2.1 t ht).1

/-- Screened Neumann elliptic equation $-\Delta v + \beta v = \alpha u$ for $t \in (0, T)$. -/
theorem IsClassicalChemotaxisSolution.screenedNeumann_v {t} (ht : t ∈ Ioo 0 T) :
    IsClassicalScreenedNeumannSolution D β (fun x ↦ α * u x t) (fun x ↦ v x t) :=
  (h.2.2.2.2.2.2.1 t ht).2.1

/-- Screened Neumann elliptic equation $-\Delta w + \delta w = \gamma u$ for $t \in (0, T)$. -/
theorem IsClassicalChemotaxisSolution.screenedNeumann_w {t} (ht : t ∈ Ioo 0 T) :
    IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * u x t) (fun x ↦ w x t) :=
  (h.2.2.2.2.2.2.1 t ht).2.2

/-- Spatial $C^2$ regularity of $v(\cdot, t)$ for $t \in (0, T)$. -/
theorem IsClassicalChemotaxisSolution.contDiff_v {t} (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 2 (fun x ↦ v x t) :=
  (isClassicalScreenedNeumannSolution_iff.mp (h.screenedNeumann_v ht)).1

/-- Spatial $C^2$ regularity of $w(\cdot, t)$ for $t \in (0, T)$. -/
theorem IsClassicalChemotaxisSolution.contDiff_w {t} (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 2 (fun x ↦ w x t) :=
  (isClassicalScreenedNeumannSolution_iff.mp (h.screenedNeumann_w ht)).1

/-- Joint continuity of the parabolic right-hand side on $\overline{\Omega} \times (0, T)$. -/
theorem IsClassicalChemotaxisSolution.continuousOn_rhs :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      chemotaxisParabolicRHS χ ξ (fun y ↦ u y p.2) (fun y ↦ v y p.2) (fun y ↦ w y p.2) p.1)
      (closure D.interiorSet ×ˢ Ioo 0 T) := h.2.2.2.2.2.2.2.1

/-- Pointwise parabolic evolution $\partial_t u = \mathrm{div}(J)$ on $\Omega \times (0, T)$. -/
theorem IsClassicalChemotaxisSolution.hasDerivAt_u {x} (hx : x ∈ D.interiorSet)
    {t} (ht : t ∈ Ioo 0 T) : HasDerivAt (u x)
      (chemotaxisParabolicRHS χ ξ (fun y ↦ u y t) (fun y ↦ v y t) (fun y ↦ w y t) x) t :=
  h.2.2.2.2.2.2.2.2.1 x hx t ht

/-- Homogeneous Neumann condition $\langle \nabla u, \nu \rangle = 0$ on
$\partial\Omega \times (0, T)$. -/
theorem IsClassicalChemotaxisSolution.neumann_u {x} (hx : x ∈ D.boundarySet)
    {t} (ht : t ∈ Ioo 0 T) : ⟪gradient (fun y ↦ u y t) x, D.outwardNormal x⟫_ℝ = 0 :=
  h.2.2.2.2.2.2.2.2.2 x hx t ht

/-- Homogeneous Neumann condition $\langle \nabla v, \nu \rangle = 0$ on
$\partial\Omega \times (0, T)$. -/
theorem IsClassicalChemotaxisSolution.neumann_v {x} (hx : x ∈ D.boundarySet)
    {t} (ht : t ∈ Ioo 0 T) : ⟪gradient (fun y ↦ v y t) x, D.outwardNormal x⟫_ℝ = 0 :=
  (isClassicalScreenedNeumannSolution_iff.mp (h.screenedNeumann_v ht)).2.2 x hx

/-- Homogeneous Neumann condition $\langle \nabla w, \nu \rangle = 0$ on
$\partial\Omega \times (0, T)$. -/
theorem IsClassicalChemotaxisSolution.neumann_w {x} (hx : x ∈ D.boundarySet)
    {t} (ht : t ∈ Ioo 0 T) : ⟪gradient (fun y ↦ w y t) x, D.outwardNormal x⟫_ℝ = 0 :=
  (isClassicalScreenedNeumannSolution_iff.mp (h.screenedNeumann_w ht)).2.2 x hx

/-- Zero normal chemotactic flux $\langle J, \nu \rangle = 0$ on $\partial \Omega \times (0, T)$. -/
theorem IsClassicalChemotaxisSolution.normal_chemotaxisFlux_eq_zero {x} (hx : x ∈ D.boundarySet)
    {t} (ht : t ∈ Ioo 0 T) :
    ⟪chemotaxisFlux χ ξ (fun y ↦ u y t) (fun y ↦ v y t) (fun y ↦ w y t) x,
      D.outwardNormal x⟫_ℝ = 0 := by
  rw [chemotaxisFlux_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, h.neumann_u hx ht, h.neumann_v hx ht, h.neumann_w hx ht]; ring

/-- Restriction of a classical chemotaxis solution to any shorter horizon $0 < T' \le T$. -/
theorem IsClassicalChemotaxisSolution.mono {T' : ℝ} (hT'0 : 0 < T') (hT' : T' ≤ T) :
    IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T' :=
  have hIco := Ico_subset_Ico_right hT'; have hIoo := Ioo_subset_Ioo_right hT'
  ⟨hT'0, h.u_zero, fun x hx t ht ↦ h.2.2.1 x hx t (hIco ht),
    h.continuousOn_u.mono (prod_mono Subset.rfl hIco),
    h.continuousOn_v.mono (prod_mono Subset.rfl hIco),
    h.continuousOn_w.mono (prod_mono Subset.rfl hIco), fun t ht ↦ h.2.2.2.2.2.2.1 t (hIoo ht),
    h.continuousOn_rhs.mono (prod_mono Subset.rfl hIoo),
    fun _ hx _ ht ↦ h.hasDerivAt_u hx (hIoo ht), fun _ hx _ ht ↦ h.neumann_u hx (hIoo ht)⟩
end SolutionProjections

/-- Classical $L^\infty(\Omega)$ finite-time blow-up at $t^* > 0$. -/
@[expose] def HasLInftyBlowUp (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (tStar : ℝ) : Prop :=
  0 < tStar ∧
    Filter.limsup (fun t ↦ eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω)) (𝓝[<] tStar) = ⊤

/-- Characterization of `HasLInftyBlowUp`. -/
@[grind =] theorem hasLInftyBlowUp_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {tStar : ℝ} :
    HasLInftyBlowUp Ω u tStar ↔ 0 < tStar ∧
      Filter.limsup (fun t ↦ eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω))
        (𝓝[<] tStar) = ⊤ := Iff.rfl

/-- Global uniformly bounded classical solution predicate on $[0, \infty)$. -/
@[expose] def IsGlobalBoundedChemotaxisSolution (D : GaussGreenBundle n) (α β γ δ χ ξ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ T : ℝ, 0 < T → IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) ∧
  ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
    eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict D.interiorSet) ≤ M ∧
    eLpNorm (fun x ↦ v x t) ⊤ (volume.restrict D.interiorSet) ≤ M ∧
    eLpNorm (fun x ↦ w x t) ⊤ (volume.restrict D.interiorSet) ≤ M

/-- Characterization of `IsGlobalBoundedChemotaxisSolution`. -/
@[grind =]
theorem isGlobalBoundedChemotaxisSolution_iff {D : GaussGreenBundle n} {α β γ δ χ ξ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsGlobalBoundedChemotaxisSolution D α β γ δ χ ξ u₀ u v w ↔
      (∀ T : ℝ, 0 < T → IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) ∧
      ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
        eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict D.interiorSet) ≤ M ∧
        eLpNorm (fun x ↦ v x t) ⊤ (volume.restrict D.interiorSet) ≤ M ∧
        eLpNorm (fun x ↦ w x t) ⊤ (volume.restrict D.interiorSet) ≤ M := Iff.rfl

/-- Local finite-time blowing-up classical chemotaxis solution on $[0, t^*)$. -/
@[expose] def IsLocalBlowUpChemotaxisSolution (D : GaussGreenBundle n) (α β γ δ χ ξ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (tStar : ℝ) : Prop :=
  IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar ∧ HasLInftyBlowUp D.interiorSet u tStar

/-- Characterization of `IsLocalBlowUpChemotaxisSolution`. -/
@[grind =] theorem isLocalBlowUpChemotaxisSolution_iff {D : GaussGreenBundle n}
    {α β γ δ χ ξ : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {tStar : ℝ} :
    IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar ↔
      IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar ∧
        HasLInftyBlowUp D.interiorSet u tStar := Iff.rfl

/-- Global uniformly bounded solutions cannot blow up in $L^\infty$ at any finite time $t^*$. -/
theorem not_isLocalBlowUpChemotaxisSolution_of_isGlobalBounded {D : GaussGreenBundle n}
    {α β γ δ χ ξ tStar : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hglob : IsGlobalBoundedChemotaxisSolution D α β γ δ χ ξ u₀ u v w) :
    ¬ IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar := by
  rintro ⟨_, htStar, hlim⟩; obtain ⟨_, M, hM_lt, hM⟩ := hglob
  have hle : Filter.limsup
      (fun t ↦ eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict D.interiorSet)) (𝓝[<] tStar) ≤ M :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (eventually_of_mem (Ico_mem_nhdsLT htStar) fun t ht ↦ (hM t ht.1).1)
  rw [hlim] at hle; exact (top_le_iff.mp hle ▸ hM_lt).false

/-! ### Section 3: Parametric Integral Differentiation, Mass Conservation, and Elliptic Balances -/

/-- Continuity of $t \mapsto \int_\Omega f(x, t)\,dx$ on $[0, T)$ from joint continuity on
$\overline{\Omega} \times [0, T)$. -/
theorem continuousOn_setIntegral_of_continuousOn_prod {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 p.2)
      (closure Ω ×ˢ Ico 0 T)) :
    ContinuousOn (fun t ↦ ∫ x in Ω, f x t) (Ico 0 T) := by
  intro t₀ ht₀; obtain ⟨t₁, ht₀_lt, ht₁_lt⟩ := exists_between ht₀.2
  obtain ⟨M, hM⟩ := (hΩ_bdd.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.mono (prod_mono Subset.rfl (Icc_subset_Ico_right ht₁_lt)))
  have hmem : Ico 0 t₁ ∈ 𝓝[Ico 0 T] t₀ := mem_nhdsWithin.mpr
    ⟨Iio t₁, isOpen_Iio, ht₀_lt, fun _ ⟨ht_lt, ht_mem⟩ ↦ ⟨ht_mem.1, ht_lt⟩⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (eventually_of_mem hmem fun t ht ↦
      ((hf.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, Ico_subset_Ico_right ht₁_lt.le ht⟩).mono
          subset_closure).aestronglyMeasurable hΩ_open.measurableSet)
    (eventually_of_mem hmem fun t ht ↦ (ae_restrict_iff' hΩ_open.measurableSet).mpr <|
      Eventually.of_forall fun x hx ↦ hM (x, t) ⟨subset_closure hx, ht.1, ht.2.le⟩)
    (((continuousOn_const.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
      subset_closure).integrable) <|
    (ae_restrict_iff' hΩ_open.measurableSet).mpr <| Eventually.of_forall fun x hx ↦ ?_
  have htp : Tendsto (fun t ↦ (x, t)) (𝓝[Ico 0 T] t₀) (𝓝[closure Ω ×ˢ Ico 0 T] (x, t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ ⟨subset_closure hx, ht⟩)
  exact (hf (x, t₀) ⟨subset_closure hx, ht₀⟩).tendsto.comp htp

/-- Differentiation under the integral sign on $(0, T)$ from joint continuity of $f$ and $f'$ on
$\overline{\Omega} \times (0, T)$. -/
theorem hasDerivAt_setIntegral_of_continuousOn_prod {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 p.2)
      (closure Ω ×ˢ Ico 0 T))
    (hf' : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f' p.1 p.2)
      (closure Ω ×ˢ Ioo 0 T))
    (hderiv : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (f x) (f' x t) t) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ x in Ω, f x s) (∫ x in Ω, f' x t) t := by
  obtain ⟨a, ha0, hat⟩ := exists_between ht.1; obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hIcc_Ioo : Icc a b ⊆ Ioo 0 T := fun _ hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans_lt hbT⟩
  obtain ⟨M, hM⟩ := (hΩ_bdd.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf'.mono (prod_mono Subset.rfl hIcc_Ioo))
  have hs_nhds : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hat, htb⟩
  have hslice_f : ∀ s ∈ Ioo a b, ContinuousOn (fun x ↦ f x s) (closure Ω) := fun s hs ↦
    hf.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, (ha0.trans hs.1).le, hs.2.trans hbT⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x ↦ f x s) (F' := fun s x ↦ f' x s) (bound := fun _ ↦ M) hs_nhds
    (eventually_of_mem hs_nhds fun s hs ↦
      ((hslice_f s hs).mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet)
    ((((hslice_f t ⟨hat, htb⟩).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
      subset_closure).integrable)
    (((hf'.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩).mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet)
    ((ae_restrict_iff' hΩ_open.measurableSet).mpr <| Eventually.of_forall fun x hx s hs ↦
      hM (x, s) ⟨subset_closure hx, Ioo_subset_Icc_self hs⟩)
    (((continuousOn_const.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
      subset_closure).integrable)
    ((ae_restrict_iff' hΩ_open.measurableSet).mpr <| Eventually.of_forall fun x hx s hs ↦
      hderiv x hx s (hIcc_Ioo (Ioo_subset_Icc_self hs)))).2

/-- Continuity of total mass $t \mapsto \int_\Omega u(x, t)\,dx$ on $[0, T)$. -/
theorem IsClassicalChemotaxisSolution.continuousOn_integral_u
    {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (h : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) :
    ContinuousOn (fun t ↦ ∫ x in D.interiorSet, u x t) (Ico 0 T) :=
  continuousOn_setIntegral_of_continuousOn_prod hopen hbdd h.continuousOn_u

/-- Unconditional mass conservation rate $\frac{d}{dt} \int_\Omega u(x, t)\,dx = 0$ on $(0, T)$. -/
theorem IsClassicalChemotaxisSolution.hasDerivAt_integral_u
    {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (h : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ x in D.interiorSet, u x s) 0 t := by
  have hd := hasDerivAt_setIntegral_of_continuousOn_prod hopen hbdd h.continuousOn_u
    h.continuousOn_rhs (fun _ hx _ hs ↦ h.hasDerivAt_u hx hs) ht
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hbnd : ∫ x in frontier D.interiorSet,
      ⟪chemotaxisFlux χ ξ (fun y ↦ u y t) (fun y ↦ v y t) (fun y ↦ w y t) x,
        D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hgg.2.1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ h.normal_chemotaxisFlux_eq_zero hx ht
  have hint0 : ∫ x in D.interiorSet,
      chemotaxisParabolicRHS χ ξ (fun y ↦ u y t) (fun y ↦ v y t) (fun y ↦ w y t) x = 0 := by
    have hc1 := contDiff_chemotaxisFlux χ ξ (h.contDiff_u ht) (h.contDiff_v ht) (h.contDiff_w ht)
    simpa only [chemotaxisParabolicRHS_apply] using (hgg.2.2.2.2.2.2.2 _ hc1).2.2.trans hbnd
  rwa [hint0] at hd

/-- Unconditional mass conservation $\int_\Omega u(x, t)\,dx = \int_\Omega u_0\,dx$ on $[0, T)$. -/
theorem IsClassicalChemotaxisSolution.integral_u_eq_initial
    {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (h : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ x in D.interiorSet, u x t = ∫ x in D.interiorSet, u₀ x := by
  let M : ℝ → ℝ := fun s ↦ ∫ x in D.interiorSet, u x s
  have hcont : ContinuousOn M (Icc 0 t) :=
    (h.continuousOn_integral_u hopen hbdd).mono (Icc_subset_Ico_right ht.2)
  have hderiv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt M 0 (interior (Icc 0 t)) s := by
    intro s hs; rw [interior_Icc] at hs
    exact (h.hasDerivAt_integral_u hGG hopen hbdd ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt
  have hM_eq : M t = M 0 := le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont hderiv (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont hderiv (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
  exact hM_eq.trans
    (setIntegral_congr_fun hopen.measurableSet fun x hx ↦ h.u_zero x (subset_closure hx))

private lemma lam_mul_integral_eq_of_screenedNeumann {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {lam : ℝ} {g V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsClassicalScreenedNeumannSolution D lam g V) :
    lam * ∫ x in D.interiorSet, V x = ∫ x in D.interiorSet, g x := by
  obtain ⟨hV2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hV
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hdiv := hgg.2.2.2.2.2.2.2 (gradient V) (contDiff_gradient (k := 1) hV2)
  have hlap0 : ∫ x in D.interiorSet, Δ V x = 0 :=
    (setIntegral_congr_fun hopen.measurableSet fun x _ ↦
      (fderivDivergence_gradient_eq_laplacian hV2 x).symm).trans
      (hdiv.2.2.trans (hgg.2.1 ▸ setIntegral_eq_zero_of_forall_eq_zero hbc))
  have hadd : ∫ x in D.interiorSet, (-Δ V x + lam * V x) =
      (∫ x in D.interiorSet, -Δ V x) + ∫ x in D.interiorSet, lam * V x :=
    integral_add
      (hdiv.1.congr_fun (fun x _ ↦ fderivDivergence_gradient_eq_laplacian hV2 x)
        hopen.measurableSet).neg
      (((continuousOn_const.mul hV2.continuous.continuousOn).integrableOn_compact
        hbdd.isCompact_closure).mono_set subset_closure)
  have hsum : ∫ x in D.interiorSet, (-Δ V x + lam * V x) = lam * ∫ x in D.interiorSet, V x := by
    rw [hadd, integral_neg, hlap0, neg_zero, zero_add, integral_const_mul]
  exact hsum.symm.trans (setIntegral_congr_fun hopen.measurableSet fun x hx ↦ hpde x hx)

/-- Unconditional $L^1$ elliptic balance $\beta \int_\Omega v = \alpha \int_\Omega u$. -/
theorem IsClassicalChemotaxisSolution.beta_mul_integral_v_eq
    {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (h : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    β * ∫ x in D.interiorSet, v x t = α * ∫ x in D.interiorSet, u x t := by
  simpa only [integral_const_mul] using
    lam_mul_integral_eq_of_screenedNeumann hGG hopen hbdd (h.screenedNeumann_v ht)

/-- Unconditional $L^1$ elliptic balance $\delta \int_\Omega w = \gamma \int_\Omega u$. -/
theorem IsClassicalChemotaxisSolution.delta_mul_integral_w_eq
    {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (h : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    δ * ∫ x in D.interiorSet, w x t = γ * ∫ x in D.interiorSet, u x t := by
  simpa only [integral_const_mul] using
    lam_mul_integral_eq_of_screenedNeumann hGG hopen hbdd (h.screenedNeumann_w ht)

/-! ### Section 4: Unconditional Classical Uniqueness and Uniqueness of Blow-Up Time -/

private lemma eqOn_closure_zero_of_integral_sq_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hint0 : ∫ x in Ω, g x ^ 2 = 0) :
    EqOn g 0 (closure Ω) := by
  have hint : IntegrableOn (fun x ↦ g x ^ 2) Ω volume :=
    ((hg.pow 2).integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hae0 : (fun x ↦ g x ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall fun x _ ↦ sq_nonneg (g x)))
      hint.integrable).mp hint0
  have hΩ0 : EqOn g 0 Ω := fun x hx ↦ by
    by_contra hne
    have hsq_ne : g x ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hca : ContinuousAt (fun y ↦ g y ^ 2) x :=
      ((hg.pow 2).mono subset_closure).continuousAt (hopen.mem_nhds hx)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (hopen.mem_nhds hx) (hca.preimage_mem_nhds (isOpen_ne.mem_nhds hsq_ne)))
    have hpos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
    have hzero : volume (Ω ∩ {y | g y ^ 2 ≠ 0}) = 0 := by
      have h1 : (volume.restrict Ω) {y | g y ^ 2 ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae0
      rwa [Measure.restrict_apply' hopen.measurableSet, inter_comm] at h1
    exact hpos.ne' (measure_mono_null hU_sub hzero)
  exact hΩ0.of_subset_closure hg continuousOn_const subset_closure Subset.rfl

private lemma gradient_sq_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ f y ^ 2) x = (2 * f x) • gradient f x := by
  have hcomp : HasFDerivAt (fun y ↦ f y ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    rw [show (fun y ↦ f y ^ 2) = fun y ↦ f y * f y from funext fun _ ↦ sq _]
    have hm := (hf x).hasFDerivAt.mul (hf x).hasFDerivAt
    refine hm.congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [map_smul, toDual_gradient, toDual_gradient, hcomp.fderiv]

private lemma integral_two_mul_inner_grad_eq_neg_laplacian {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ)
    (hbc : ∀ x ∈ D.boundarySet, ⟪gradient φ x, D.outwardNormal x⟫_ℝ = 0) :
    2 * ∫ x in D.interiorSet, f x * ⟪gradient f x, gradient φ x⟫_ℝ =
      -∫ x in D.interiorSet, f x ^ 2 * Δ φ x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf_sq1 : ContDiff ℝ 1 (fun x ↦ f x ^ 2) := hf1.pow 2
  have hgφ1 : ContDiff ℝ 1 (gradient φ) := contDiff_gradient (k := 1) hφ
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hdiv := hgg.2.2.2.2.2.2.2 (fun x ↦ f x ^ 2 • gradient φ x) (hf_sq1.smul hgφ1)
  have hbnd : ∫ x in frontier D.interiorSet,
      ⟪f x ^ 2 • gradient φ x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hgg.2.1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [real_inner_smul_left, hbc x hx, mul_zero]
  have hint0 : ∫ x in D.interiorSet,
      (2 * (f x * ⟪gradient f x, gradient φ x⟫_ℝ) + f x ^ 2 * Δ φ x) = 0 := by
    refine (setIntegral_congr_fun hopen.measurableSet fun x _ ↦ ?_).trans (hdiv.2.2.trans hbnd)
    rw [fderivDivergence_smul_eq hf_sq1 hgφ1 x, gradient_sq_eq (hf1.differentiable one_ne_zero) x,
      real_inner_smul_left, fderivDivergence_gradient_eq_laplacian hφ x]; ring
  have hi1 : IntegrableOn (fun x ↦ 2 * (f x * ⟪gradient f x, gradient φ x⟫_ℝ))
      D.interiorSet volume := by
    have hc : Continuous (fun x ↦ 2 * (f x * ⟪gradient f x, gradient φ x⟫_ℝ)) :=
      continuous_const.mul (hf.continuous.mul
        ((contDiff_gradient (k := 0) hf1).continuous.inner hgφ1.continuous))
    exact (hc.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hi2 : IntegrableOn (fun x ↦ f x ^ 2 * Δ φ x) D.interiorSet volume := by
    have hlap_cont : Continuous (Δ φ) := by
      have hfn : Δ φ = fderivDivergence (gradient φ) :=
        funext fun x ↦ (fderivDivergence_gradient_eq_laplacian hφ x).symm
      rw [hfn, fderivDivergence_def]
      exact continuous_finsetSum _ fun j _ ↦
        (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          hgφ1).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (((hf.continuous.pow 2).mul hlap_cont).continuousOn.integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  rw [integral_add hi1 hi2, integral_const_mul] at hint0
  linarith

private lemma screenedNeumann_diff_energy_bound {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {lam κ : ℝ} (hlam : 0 < lam) {u₁ u₂ φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContinuousOn u₁ (closure D.interiorSet))
    (hu₂ : ContinuousOn u₂ (closure D.interiorSet))
    (hφ₁ : IsClassicalScreenedNeumannSolution D lam (fun x ↦ κ * u₁ x) φ₁)
    (hφ₂ : IsClassicalScreenedNeumannSolution D lam (fun x ↦ κ * u₂ x) φ₂) :
    (∫ x in D.interiorSet, ‖gradient (fun y ↦ φ₁ y - φ₂ y) x‖ ^ 2) +
        lam * (∫ x in D.interiorSet, (φ₁ x - φ₂ x) ^ 2) =
      κ * (∫ x in D.interiorSet, (u₁ x - u₂ x) * (φ₁ x - φ₂ x)) ∧
    ∫ x in D.interiorSet, ‖gradient (fun y ↦ φ₁ y - φ₂ y) x‖ ^ 2 ≤
      (κ ^ 2 / (4 * lam)) * ∫ x in D.interiorSet, (u₁ x - u₂ x) ^ 2 := by
  have hdφ := hφ₁.sub hφ₂
  obtain ⟨hdφ2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hdφ
  let dφ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ₁ x - φ₂ x
  have hdφ1 : ContDiff ℝ 1 dφ := hdφ2.of_le (by norm_num)
  have hgdφ1 : ContDiff ℝ 1 (gradient dφ) := contDiff_gradient (k := 1) hdφ2
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hdiv := hgg.2.2.2.2.2.2.2 (fun x ↦ dφ x • gradient dφ x) (hdφ1.smul hgdφ1)
  have hbnd : ∫ x in frontier D.interiorSet,
      ⟪dφ x • gradient dφ x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hgg.2.1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [real_inner_smul_left, hbc x hx, mul_zero]
  have hibp : ∫ x in D.interiorSet, (‖gradient dφ x‖ ^ 2 + dφ x * Δ dφ x) = 0 := by
    refine (setIntegral_congr_fun hopen.measurableSet fun x _ ↦ ?_).trans (hdiv.2.2.trans hbnd)
    rw [fderivDivergence_smul_eq hdφ1 hgdφ1 x, real_inner_self_eq_norm_sq,
      fderivDivergence_gradient_eq_laplacian hdφ2 x]
  have hpt : ∀ x ∈ D.interiorSet,
      ‖gradient dφ x‖ ^ 2 + dφ x * Δ dφ x =
        ‖gradient dφ x‖ ^ 2 + lam * dφ x ^ 2 - κ * ((u₁ x - u₂ x) * dφ x) := fun x hx ↦ by
    have hp := hpde x hx
    dsimp only [dφ] at hp ⊢
    linarith [show dφ x * (-Δ dφ x + lam * dφ x) = dφ x * (κ * u₁ x - κ * u₂ x) from
      congrArg (dφ x * ·) hp]
  have hi_grad : IntegrableOn (fun x ↦ ‖gradient dφ x‖ ^ 2) D.interiorSet volume :=
    (((hgdφ1.continuous.norm.pow 2).continuousOn).integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have hi_sq : IntegrableOn (fun x ↦ dφ x ^ 2) D.interiorSet volume :=
    (((hdφ2.continuous.pow 2).continuousOn).integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have hi_prod : IntegrableOn (fun x ↦ (u₁ x - u₂ x) * dφ x) D.interiorSet volume :=
    (((hu₁.sub hu₂).mul hdφ2.continuous.continuousOn).integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have heq0 : ∫ x in D.interiorSet,
      (‖gradient dφ x‖ ^ 2 + lam * dφ x ^ 2 - κ * ((u₁ x - u₂ x) * dφ x)) = 0 :=
    (setIntegral_congr_fun hopen.measurableSet fun x hx ↦ (hpt x hx).symm).trans hibp
  have hi_gsq : IntegrableOn (fun x ↦ ‖gradient dφ x‖ ^ 2 + lam * dφ x ^ 2) D.interiorSet volume :=
    hi_grad.add (hi_sq.const_mul lam)
  have hi_kprod : IntegrableOn (fun x ↦ κ * ((u₁ x - u₂ x) * dφ x)) D.interiorSet volume :=
    hi_prod.const_mul κ
  have hi_lsq : IntegrableOn (fun x ↦ lam * dφ x ^ 2) D.interiorSet volume :=
    hi_sq.const_mul lam
  rw [integral_sub hi_gsq hi_kprod, integral_add hi_grad hi_lsq,
    integral_const_mul, integral_const_mul] at heq0
  have hid : (∫ x in D.interiorSet, ‖gradient dφ x‖ ^ 2) + lam * ∫ x in D.interiorSet, dφ x ^ 2 =
      κ * ∫ x in D.interiorSet, (u₁ x - u₂ x) * dφ x := by linarith
  refine ⟨hid, ?_⟩
  have hi_usq : IntegrableOn (fun x ↦ (u₁ x - u₂ x) ^ 2) D.interiorSet volume :=
    (((hu₁.sub hu₂).pow 2).integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hyoung : ∫ x in D.interiorSet, (κ * ((u₁ x - u₂ x) * dφ x) - lam * dφ x ^ 2) ≤
      ∫ x in D.interiorSet, (κ ^ 2 / (4 * lam)) * (u₁ x - u₂ x) ^ 2 := by
    refine setIntegral_mono_on (hi_kprod.sub hi_lsq)
      (hi_usq.const_mul _) hopen.measurableSet fun x _ ↦ ?_
    have hsq : 0 ≤ lam * (dφ x - κ / (2 * lam) * (u₁ x - u₂ x)) ^ 2 :=
      mul_nonneg hlam.le (sq_nonneg _)
    have hexp : κ * ((u₁ x - u₂ x) * dφ x) - lam * dφ x ^ 2 =
        (κ ^ 2 / (4 * lam)) * (u₁ x - u₂ x) ^ 2 -
          lam * (dφ x - κ / (2 * lam) * (u₁ x - u₂ x)) ^ 2 := by
      field_simp [hlam.ne']; ring
    linarith
  rw [integral_sub hi_kprod hi_lsq, integral_const_mul,
    integral_const_mul, integral_const_mul] at hyoung
  linarith

private lemma chemotaxis_diff_flux_young_le {D : GaussGreenBundle n} {χ ξ M : ℝ} (hM_pos : 0 < M)
    {U₁ U₂ V₁ V₂ W₁ W₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂)
    (hV₁ : ContDiff ℝ 2 V₁) (hV₂ : ContDiff ℝ 2 V₂) (hW₁ : ContDiff ℝ 2 W₁) (hW₂ : ContDiff ℝ 2 W₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.interiorSet)
    (hU₂_le : ∀ y ∈ D.interiorSet, |U₂ y| ≤ M) :
    -2 * ⟪gradient (fun y ↦ U₁ y - U₂ y) x,
        chemotaxisFlux χ ξ U₁ V₁ W₁ x - chemotaxisFlux χ ξ U₂ V₂ W₂ x⟫_ℝ ≤
      χ * (2 * ((U₁ x - U₂ x) * ⟪gradient (fun y ↦ U₁ y - U₂ y) x, gradient V₁ x⟫_ℝ)) -
      ξ * (2 * ((U₁ x - U₂ x) * ⟪gradient (fun y ↦ U₁ y - U₂ y) x, gradient W₁ x⟫_ℝ)) +
      (χ * M) ^ 2 * ‖gradient (fun y ↦ V₁ y - V₂ y) x‖ ^ 2 +
      (ξ * M) ^ 2 * ‖gradient (fun y ↦ W₁ y - W₂ y) x‖ ^ 2 := by
  let dU : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ U₁ y - U₂ y
  have hgrad_sub : ∀ {f g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := fun hf hg ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient,
      ((hf.differentiable one_ne_zero x).hasFDerivAt.fun_sub
        (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  have hdJ_exp : 2 * ⟪gradient dU x,
      chemotaxisFlux χ ξ U₁ V₁ W₁ x - chemotaxisFlux χ ξ U₂ V₂ W₂ x⟫_ℝ =
      2 * ‖gradient dU x‖ ^ 2 -
      χ * (2 * (dU x * ⟪gradient dU x, gradient V₁ x⟫_ℝ)) -
      2 * χ * (U₂ x * ⟪gradient dU x, gradient (fun y ↦ V₁ y - V₂ y) x⟫_ℝ) +
      ξ * (2 * (dU x * ⟪gradient dU x, gradient W₁ x⟫_ℝ)) +
      2 * ξ * (U₂ x * ⟪gradient dU x, gradient (fun y ↦ W₁ y - W₂ y) x⟫_ℝ) := by
    have hgu : gradient dU x = gradient U₁ x - gradient U₂ x :=
      hgrad_sub (hU₁.of_le (by norm_num)) (hU₂.of_le (by norm_num))
    have hgv := hgrad_sub (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num))
    have hgw := hgrad_sub (hW₁.of_le (by norm_num)) (hW₂.of_le (by norm_num))
    have hdJ_vec : chemotaxisFlux χ ξ U₁ V₁ W₁ x - chemotaxisFlux χ ξ U₂ V₂ W₂ x =
        gradient dU x - (χ * dU x) • gradient V₁ x -
        (χ * U₂ x) • gradient (fun y ↦ V₁ y - V₂ y) x +
        (ξ * dU x) • gradient W₁ x +
        (ξ * U₂ x) • gradient (fun y ↦ W₁ y - W₂ y) x := by
      simp only [chemotaxisFlux_apply]; rw [hgu, hgv, hgw]; dsimp only [dU]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdJ_vec, inner_add_right, inner_add_right, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]; ring
  have hyoung : ∀ (κ : ℝ) (Y : EuclideanSpace ℝ (Fin n)),
      |2 * κ * (U₂ x * ⟪gradient dU x, Y⟫_ℝ)| ≤
        ‖gradient dU x‖ ^ 2 + (κ * M) ^ 2 * ‖Y‖ ^ 2 := fun κ Y ↦ by
    have h1 : |2 * κ * (U₂ x * ⟪gradient dU x, Y⟫_ℝ)| ≤
        2 * (|κ| * M * ‖Y‖) * ‖gradient dU x‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 := mul_le_mul (hU₂_le x hx) (abs_real_inner_le_norm (gradient dU x) Y)
        (abs_nonneg _) hM_pos.le
      nlinarith [abs_nonneg κ]
    have h2 : (|κ| * M) ^ 2 = (κ * M) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
    nlinarith [sq_nonneg (‖gradient dU x‖ - |κ| * M * ‖Y‖)]
  dsimp only [dU] at hdJ_exp hyoung
  linarith [hdJ_exp, hyoung χ (gradient (fun y ↦ V₁ y - V₂ y) x),
    hyoung ξ (gradient (fun y ↦ W₁ y - W₂ y) x),
    le_abs_self (2 * χ * (U₂ x * ⟪gradient (fun y ↦ U₁ y - U₂ y) x,
      gradient (fun y ↦ V₁ y - V₂ y) x⟫_ℝ)),
    neg_le_abs (2 * ξ * (U₂ x * ⟪gradient (fun y ↦ U₁ y - U₂ y) x,
      gradient (fun y ↦ W₁ y - W₂ y) x⟫_ℝ))]

private lemma screened_laplacian_source_integral_le {D : GaussGreenBundle n}
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {κ a b M : ℝ} (hb : 0 < b) {U₁ dU Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU₁ : ContDiff ℝ 2 U₁) (hdU : ContDiff ℝ 2 dU) (hΦ : ContDiff ℝ 2 Φ)
    (hpde : ∀ x ∈ D.interiorSet, -Δ Φ x + b * Φ x = a * U₁ x)
    (hU₁M : ∀ x ∈ D.interiorSet, |U₁ x| ≤ M)
    (hΦM : ∀ x ∈ D.interiorSet, |Φ x| ≤ M) :
    κ * (-∫ x in D.interiorSet, dU x ^ 2 * Δ Φ x) ≤
      (|κ| * (|a| + b) * M) * ∫ x in D.interiorSet, dU x ^ 2 := by
  have hcont_int : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
      Continuous φ → IntegrableOn φ D.interiorSet volume :=
    fun hφ ↦ (hφ.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hi_dUsq : IntegrableOn (fun x ↦ dU x ^ 2) D.interiorSet volume :=
    hcont_int (hdU.continuous.pow 2)
  have heq_Φ : -∫ x in D.interiorSet, dU x ^ 2 * Δ Φ x =
      ∫ x in D.interiorSet, dU x ^ 2 * (a * U₁ x - b * Φ x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    have hlap : -Δ Φ x = a * U₁ x - b * Φ x := by linarith [hpde x hx]
    nlinarith
  rw [heq_Φ, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on (hcont_int (continuous_const.mul ((hdU.continuous.pow 2).mul
    ((continuous_const.mul hU₁.continuous).sub (continuous_const.mul hΦ.continuous)))))
    (hi_dUsq.const_mul _) hopen.measurableSet fun x hx ↦ ?_
  have hle_abs := le_abs_self (κ * (dU x ^ 2 * (a * U₁ x - b * Φ x)))
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (dU x))] at hle_abs
  have hsrc : |a * U₁ x - b * Φ x| ≤ (|a| + b) * M := by
    have h1 : |a * U₁ x - b * Φ x| ≤ |a| * |U₁ x| + b * |Φ x| :=
      (abs_sub (a * U₁ x) (b * Φ x)).trans (add_le_add (le_of_eq (abs_mul a (U₁ x)))
        (le_of_eq (by rw [abs_mul, abs_of_pos hb])))
    nlinarith [hU₁M x hx, hΦM x hx, abs_nonneg a]
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsrc (sq_nonneg (dU x))) (abs_nonneg κ)
  linarith

private lemma chemotaxis_diff_slice_energy_le {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {α β γ δ χ ξ M : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hM_pos : 0 < M)
    {U₁ U₂ V₁ V₂ W₁ W₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂)
    (hV₁s : IsClassicalScreenedNeumannSolution D β (fun x ↦ α * U₁ x) V₁)
    (hV₂s : IsClassicalScreenedNeumannSolution D β (fun x ↦ α * U₂ x) V₂)
    (hW₁s : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * U₁ x) W₁)
    (hW₂s : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * U₂ x) W₂)
    (hbc₁ : ∀ x ∈ D.boundarySet, ⟪gradient U₁ x, D.outwardNormal x⟫_ℝ = 0)
    (hbc₂ : ∀ x ∈ D.boundarySet, ⟪gradient U₂ x, D.outwardNormal x⟫_ℝ = 0)
    (hM_bound : ∀ x ∈ D.interiorSet, |U₁ x| ≤ M ∧ |U₂ x| ≤ M ∧ |V₁ x| ≤ M ∧ |W₁ x| ≤ M) :
    ∫ x in D.interiorSet, 2 * ((U₁ x - U₂ x) *
        (chemotaxisParabolicRHS χ ξ U₁ V₁ W₁ x - chemotaxisParabolicRHS χ ξ U₂ V₂ W₂ x)) ≤
      (|χ| * (|α| + β) * M + |ξ| * (|γ| + δ) * M +
        (χ * M) ^ 2 * (α ^ 2 / (4 * β)) + (ξ * M) ^ 2 * (γ ^ 2 / (4 * δ))) *
        ∫ x in D.interiorSet, (U₁ x - U₂ x) ^ 2 := by
  obtain ⟨hV₁, hpde_v, hbc_v₁⟩ := isClassicalScreenedNeumannSolution_iff.mp hV₁s
  obtain ⟨hV₂, _, _⟩ := isClassicalScreenedNeumannSolution_iff.mp hV₂s
  obtain ⟨hW₁, hpde_w, hbc_w₁⟩ := isClassicalScreenedNeumannSolution_iff.mp hW₁s
  obtain ⟨hW₂, _, _⟩ := isClassicalScreenedNeumannSolution_iff.mp hW₂s
  let dU : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ U₁ x - U₂ x
  let J₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := chemotaxisFlux χ ξ U₁ V₁ W₁
  let J₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := chemotaxisFlux χ ξ U₂ V₂ W₂
  let dJ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ J₁ x - J₂ x
  have hdU2 : ContDiff ℝ 2 dU := hU₁.sub hU₂
  have hdU1 : ContDiff ℝ 1 dU := hdU2.of_le (by norm_num)
  have hJ₁ : ContDiff ℝ 1 J₁ := contDiff_chemotaxisFlux χ ξ hU₁ hV₁ hW₁
  have hJ₂ : ContDiff ℝ 1 J₂ := contDiff_chemotaxisFlux χ ξ hU₂ hV₂ hW₂
  have hdJ : ContDiff ℝ 1 dJ := hJ₁.sub hJ₂
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hdiv_dJ := hgg.2.2.2.2.2.2.2 (fun x ↦ dU x • dJ x) (hdU1.smul hdJ)
  have hbnd_dJ : ∫ x in frontier D.interiorSet,
      ⟪dU x • dJ x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hgg.2.1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hn₁ : ⟪J₁ x, D.outwardNormal x⟫_ℝ = 0 := by
      dsimp only [J₁]; rw [chemotaxisFlux_apply, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, hbc₁ x hx, hbc_v₁ x hx, hbc_w₁ x hx]; ring
    have hn₂ : ⟪J₂ x, D.outwardNormal x⟫_ℝ = 0 := by
      dsimp only [J₂]; rw [chemotaxisFlux_apply, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, hbc₂ x hx,
        (isClassicalScreenedNeumannSolution_iff.mp hV₂s).2.2 x hx,
        (isClassicalScreenedNeumannSolution_iff.mp hW₂s).2.2 x hx]; ring
    rw [real_inner_smul_left, inner_sub_left, hn₁, hn₂, sub_self, mul_zero]
  have hibp_dJ : ∫ x in D.interiorSet,
      (2 * (dU x * (chemotaxisParabolicRHS χ ξ U₁ V₁ W₁ x -
        chemotaxisParabolicRHS χ ξ U₂ V₂ W₂ x)) + 2 * ⟪gradient dU x, dJ x⟫_ℝ) = 0 := by
    have hmul0 : 2 * ∫ x in D.interiorSet, fderivDivergence (fun x ↦ dU x • dJ x) x = 0 := by
      rw [hdiv_dJ.2.2.trans hbnd_dJ, mul_zero]
    rw [← integral_const_mul] at hmul0
    refine (setIntegral_congr_fun hopen.measurableSet fun x _ ↦ ?_).trans hmul0
    have hsub_div : fderivDivergence dJ x = fderivDivergence J₁ x - fderivDivergence J₂ x := by
      have heq_fn : dJ = fun y ↦
          (1 : ℝ) • J₁ y + (-1 : ℝ) • J₂ y + (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) :=
        funext fun y ↦ by simp [dJ, sub_eq_add_neg]
      rw [heq_fn, fderivDivergence_linear_comb3 1 (-1) 0 hJ₁ hJ₂ contDiff_const x]
      have hzero_div : fderivDivergence
          (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) x = 0 := by
        rw [fderivDivergence_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x) _ = 0
        rw [fderiv_const_apply]; rfl
      rw [hzero_div]; ring
    rw [fderivDivergence_smul_eq hdU1 hdJ x, hsub_div,
      chemotaxisParabolicRHS_apply, chemotaxisParabolicRHS_apply]; ring
  have hcont_int : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
      Continuous φ → IntegrableOn φ D.interiorSet volume :=
    fun hφ ↦ (hφ.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hcont_div : ∀ {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      ContDiff ℝ 1 K → Continuous (fderivDivergence K) :=
    fun hK ↦ by
      rw [fderivDivergence_def]
      exact continuous_finsetSum _ fun j _ ↦
        (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          hK).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi_rhs : IntegrableOn (fun x ↦ 2 * (dU x *
      (chemotaxisParabolicRHS χ ξ U₁ V₁ W₁ x - chemotaxisParabolicRHS χ ξ U₂ V₂ W₂ x)))
      D.interiorSet volume :=
    hcont_int (continuous_const.mul (hdU2.continuous.mul ((hcont_div hJ₁).sub (hcont_div hJ₂))))
  have hi_dJ : IntegrableOn (fun x ↦ 2 * ⟪gradient dU x, dJ x⟫_ℝ) D.interiorSet volume :=
    hcont_int (continuous_const.mul
      ((contDiff_gradient (k := 0) hdU1).continuous.inner hdJ.continuous))
  rw [integral_add hi_rhs hi_dJ] at hibp_dJ
  have hrhs_eq : ∫ x in D.interiorSet, 2 * (dU x *
      (chemotaxisParabolicRHS χ ξ U₁ V₁ W₁ x - chemotaxisParabolicRHS χ ξ U₂ V₂ W₂ x)) =
      -∫ x in D.interiorSet, 2 * ⟪gradient dU x, dJ x⟫_ℝ := by linarith
  have hi_t1 : IntegrableOn (fun x ↦ χ * (2 * (dU x * ⟪gradient dU x, gradient V₁ x⟫_ℝ)))
      D.interiorSet volume := hcont_int (continuous_const.mul (continuous_const.mul
    (hdU2.continuous.mul ((contDiff_gradient (k := 0) hdU1).continuous.inner
      (contDiff_gradient (k := 0) (hV₁.of_le (by norm_num))).continuous))))
  have hi_t2 : IntegrableOn (fun x ↦ ξ * (2 * (dU x * ⟪gradient dU x, gradient W₁ x⟫_ℝ)))
      D.interiorSet volume := hcont_int (continuous_const.mul (continuous_const.mul
    (hdU2.continuous.mul ((contDiff_gradient (k := 0) hdU1).continuous.inner
      (contDiff_gradient (k := 0) (hW₁.of_le (by norm_num))).continuous))))
  have hi_t3 : IntegrableOn (fun x ↦ (χ * M) ^ 2 * ‖gradient (fun y ↦ V₁ y - V₂ y) x‖ ^ 2)
      D.interiorSet volume := hcont_int (continuous_const.mul
    ((contDiff_gradient (k := 0) ((hV₁.sub hV₂).of_le (by norm_num))).continuous.norm.pow 2))
  have hi_t4 : IntegrableOn (fun x ↦ (ξ * M) ^ 2 * ‖gradient (fun y ↦ W₁ y - W₂ y) x‖ ^ 2)
      D.interiorSet volume := hcont_int (continuous_const.mul
    ((contDiff_gradient (k := 0) ((hW₁.sub hW₂).of_le (by norm_num))).continuous.norm.pow 2))
  have hi_t12 : IntegrableOn (fun x ↦ χ * (2 * (dU x * ⟪gradient dU x, gradient V₁ x⟫_ℝ)) -
      ξ * (2 * (dU x * ⟪gradient dU x, gradient W₁ x⟫_ℝ))) D.interiorSet volume := hi_t1.sub hi_t2
  have hi_t123 : IntegrableOn (fun x ↦ χ * (2 * (dU x * ⟪gradient dU x, gradient V₁ x⟫_ℝ)) -
      ξ * (2 * (dU x * ⟪gradient dU x, gradient W₁ x⟫_ℝ)) +
      (χ * M) ^ 2 * ‖gradient (fun y ↦ V₁ y - V₂ y) x‖ ^ 2) D.interiorSet volume :=
    hi_t12.add hi_t3
  have hi_t1234 : IntegrableOn (fun x ↦ χ * (2 * (dU x * ⟪gradient dU x, gradient V₁ x⟫_ℝ)) -
      ξ * (2 * (dU x * ⟪gradient dU x, gradient W₁ x⟫_ℝ)) +
      (χ * M) ^ 2 * ‖gradient (fun y ↦ V₁ y - V₂ y) x‖ ^ 2 +
      (ξ * M) ^ 2 * ‖gradient (fun y ↦ W₁ y - W₂ y) x‖ ^ 2) D.interiorSet volume :=
    hi_t123.add hi_t4
  have hint_le := setIntegral_mono_on
    (hi_dJ.neg.congr_fun (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) hopen.measurableSet)
    hi_t1234 hopen.measurableSet fun x hx ↦
      chemotaxis_diff_flux_young_le hM_pos hU₁ hU₂ hV₁ hV₂ hW₁ hW₂ hx fun y hy ↦ (hM_bound y hy).2.1
  rw [show (∫ x in D.interiorSet, -2 * ⟪gradient dU x, dJ x⟫_ℝ) =
      -∫ x in D.interiorSet, 2 * ⟪gradient dU x, dJ x⟫_ℝ from by
        rw [← integral_neg]; exact setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ by ring,
    ← hrhs_eq, integral_add hi_t123 hi_t4, integral_add hi_t12 hi_t3, integral_sub hi_t1 hi_t2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_two_mul_inner_grad_eq_neg_laplacian hGG hopen hbdd hdU2 hV₁ hbc_v₁,
    integral_two_mul_inner_grad_eq_neg_laplacian hGG hopen hbdd hdU2 hW₁ hbc_w₁] at hint_le
  have hv_lap_le := screened_laplacian_source_integral_le (κ := χ) hopen hbdd hβ hU₁ hdU2 hV₁
    hpde_v (fun x hx ↦ (hM_bound x hx).1) (fun x hx ↦ (hM_bound x hx).2.2.1)
  have hw_lap_le : -(ξ * (-∫ x in D.interiorSet, dU x ^ 2 * Δ W₁ x)) ≤
      (|ξ| * (|γ| + δ) * M) * ∫ x in D.interiorSet, dU x ^ 2 := by
    have h := screened_laplacian_source_integral_le (κ := -ξ) hopen hbdd hδ hU₁ hdU2 hW₁ hpde_w
      (fun x hx ↦ (hM_bound x hx).1) (fun x hx ↦ (hM_bound x hx).2.2.2)
    rw [abs_neg] at h; linarith
  have hgv_mul := mul_le_mul_of_nonneg_left
    (screenedNeumann_diff_energy_bound hGG hopen hbdd hβ hU₁.continuous.continuousOn
      hU₂.continuous.continuousOn hV₁s hV₂s).2 (sq_nonneg (χ * M))
  have hgw_mul := mul_le_mul_of_nonneg_left
    (screenedNeumann_diff_energy_bound hGG hopen hbdd hδ hU₁.continuous.continuousOn
      hU₂.continuous.continuousOn hW₁s hW₂s).2 (sq_nonneg (ξ * M))
  rw [integral_const_mul]
  dsimp only [dU] at hint_le hv_lap_le hw_lap_le hgv_mul hgw_mul ⊢
  linarith

/-- **Unconditional finite-horizon classical uniqueness**: on any bounded open Gauss--Green domain
`D` in $\mathbb{R}^n$ with $\beta > 0$ and $\delta > 0$, any two classical attraction--repulsion
chemotaxis solutions on $[0, T)$ sharing initial datum $u_0$ agree pointwise on
$\overline{\Omega} \times [0, T)$. -/
theorem eqOn_of_isClassicalChemotaxisSolution {D : GaussGreenBundle n} {α β γ δ χ ξ T : ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (hβ : 0 < β) (hδ : 0 < δ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ v₁ w₁ u₂ v₂ w₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u₁ v₁ w₁ T)
    (h₂ : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u₂ v₂ w₂ T) :
    ∀ x ∈ closure D.interiorSet, ∀ t ∈ Ico 0 T,
      u₁ x t = u₂ x t ∧ v₁ x t = v₂ x t ∧ w₁ x t = w₂ x t := by
  have hu_eq : ∀ t ∈ Ico 0 T, ∀ x ∈ closure D.interiorSet, u₁ x t = u₂ x t := by
    intro t₀ ht₀
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · intro x hx; rw [h₁.u_zero x hx, h₂.u_zero x hx]
    obtain ⟨T₁, ht₀_lt, hT₁_lt⟩ := exists_between ht₀.2
    have hK : IsCompact (closure D.interiorSet ×ˢ Icc 0 T₁) :=
      hbdd.isCompact_closure.prod isCompact_Icc
    have hsubK : closure D.interiorSet ×ˢ Icc 0 T₁ ⊆ closure D.interiorSet ×ˢ Ico 0 T :=
      prod_mono Subset.rfl (Icc_subset_Ico_right hT₁_lt)
    obtain ⟨Mu₂, hMu₂⟩ := hK.exists_bound_of_continuousOn (h₂.continuousOn_u.mono hsubK)
    obtain ⟨Mu₁, hMu₁⟩ := hK.exists_bound_of_continuousOn (h₁.continuousOn_u.mono hsubK)
    obtain ⟨Mv₁, hMv₁⟩ := hK.exists_bound_of_continuousOn (h₁.continuousOn_v.mono hsubK)
    obtain ⟨Mw₁, hMw₁⟩ := hK.exists_bound_of_continuousOn (h₁.continuousOn_w.mono hsubK)
    set M : ℝ := max 1 (max Mu₁ (max Mu₂ (max Mv₁ Mw₁)))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let F : ℝ → ℝ := fun s ↦ ∫ x in D.interiorSet, (u₁ x s - u₂ x s) ^ 2
    have hF_cont : ContinuousOn F (Ico 0 T) :=
      continuousOn_setIntegral_of_continuousOn_prod hopen hbdd
        ((h₁.continuousOn_u.sub h₂.continuousOn_u).pow 2)
    have hF0 : F 0 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [h₁.u_zero x (subset_closure hx), h₂.u_zero x (subset_closure hx), sub_self,
          zero_pow (by decide)]
    set K_rate : ℝ := |χ| * (|α| + β) * M + |ξ| * (|γ| + δ) * M +
      (χ * M) ^ 2 * (α ^ 2 / (4 * β)) + (ξ * M) ^ 2 * (γ ^ 2 / (4 * δ))
    have hF_deriv : ∀ s ∈ Ioo 0 T₁, ∃ F' : ℝ, HasDerivAt F F' s ∧ F' ≤ K_rate * F s := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hT₁_lt⟩
      have hu_ioo :
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₁ p.1 p.2 - u₂ p.1 p.2)
            (closure D.interiorSet ×ˢ Ioo 0 T) :=
        (h₁.continuousOn_u.sub h₂.continuousOn_u).mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
      have hdF := hasDerivAt_setIntegral_of_continuousOn_prod
        (f := fun x τ ↦ (u₁ x τ - u₂ x τ) ^ 2)
        (f' := fun x τ ↦ 2 * ((u₁ x τ - u₂ x τ) *
          (chemotaxisParabolicRHS χ ξ (fun y ↦ u₁ y τ) (fun y ↦ v₁ y τ) (fun y ↦ w₁ y τ) x -
           chemotaxisParabolicRHS χ ξ (fun y ↦ u₂ y τ) (fun y ↦ v₂ y τ) (fun y ↦ w₂ y τ) x)))
        hopen hbdd ((h₁.continuousOn_u.sub h₂.continuousOn_u).pow 2)
        (continuousOn_const.mul (hu_ioo.mul (h₁.continuousOn_rhs.sub h₂.continuousOn_rhs)))
        (fun x hx r hr ↦ by
          rw [show (fun τ ↦ (u₁ x τ - u₂ x τ) ^ 2) =
            fun τ ↦ (u₁ x τ - u₂ x τ) * (u₁ x τ - u₂ x τ) from funext fun _ ↦ sq _]
          exact (((h₁.hasDerivAt_u hx hr).sub (h₂.hasDerivAt_u hx hr)).mul
            ((h₁.hasDerivAt_u hx hr).sub (h₂.hasDerivAt_u hx hr))).congr_deriv
            (by simp only [Pi.sub_apply]; ring)) hsT
      refine ⟨_, hdF, chemotaxis_diff_slice_energy_le hGG hopen hbdd hβ hδ hM_pos
        (h₁.contDiff_u hsT) (h₂.contDiff_u hsT)
        (h₁.screenedNeumann_v hsT) (h₂.screenedNeumann_v hsT)
        (h₁.screenedNeumann_w hsT) (h₂.screenedNeumann_w hsT)
        (fun x hx ↦ h₁.neumann_u hx hsT) (fun x hx ↦ h₂.neumann_u hx hsT) fun x hx ↦ ?_⟩
      have hp : (x, s) ∈ closure D.interiorSet ×ˢ Icc 0 T₁ := ⟨subset_closure hx, hs.1.le, hs.2.le⟩
      exact ⟨(hMu₁ (x, s) hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hMu₂ (x, s) hp).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
        (hMv₁ (x, s) hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))),
        (hMw₁ (x, s) hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))⟩
    let G : ℝ → ℝ := fun s ↦ Real.exp (-K_rate * s) * F s
    have hG_cont : ContinuousOn G (Icc 0 t₀) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hF_cont.mono (Icc_subset_Ico_right ht₀.2))
    have hG_anti : G t₀ ≤ G 0 := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀) hG_cont
        (f' := fun s ↦ Real.exp (-K_rate * s) * (deriv F s - K_rate * F s))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos.le
      · rw [interior_Icc] at hs
        obtain ⟨F', hdF, _⟩ := hF_deriv s ⟨hs.1, hs.2.trans ht₀_lt⟩
        rw [hdF.deriv]
        have hexp_d : HasDerivAt (fun r ↦ Real.exp (-K_rate * r))
            (-K_rate * Real.exp (-K_rate * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-K_rate)).exp
        exact ((hexp_d.mul hdF).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨F', hdF, hle⟩ := hF_deriv s ⟨hs.1, hs.2.trans ht₀_lt⟩
        rw [hdF.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hFt0_le : F t₀ ≤ 0 := by
      have hG0 : G 0 = 0 := by simp [G, hF0]
      rw [hG0] at hG_anti
      exact nonpos_of_mul_nonpos_right hG_anti (Real.exp_pos _)
    have hFt0_eq : F t₀ = 0 := le_antisymm hFt0_le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hslice_cont : ContinuousOn (fun x ↦ u₁ x t₀ - u₂ x t₀) (closure D.interiorSet) :=
      (h₁.continuousOn_u.sub h₂.continuousOn_u).comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht₀⟩
    intro x hx
    exact sub_eq_zero.mp
      (eqOn_closure_zero_of_integral_sq_eq_zero hopen hbdd hslice_cont hFt0_eq hx)
  have hvw_ioo : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure D.interiorSet,
      v₁ x t = v₂ x t ∧ w₁ x t = w₂ x t := by
    intro t ht
    have hzero_comp : ∀ {lam κ : ℝ}, 0 < lam → ∀ {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ},
        IsClassicalScreenedNeumannSolution D lam (fun x ↦ κ * u₁ x t) φ₁ →
        IsClassicalScreenedNeumannSolution D lam (fun x ↦ κ * u₂ x t) φ₂ →
        EqOn (fun x ↦ φ₁ x - φ₂ x) 0 (closure D.interiorSet) := by
      intro lam κ hlam φ₁ φ₂ hφ₁ hφ₂
      have hid := (screenedNeumann_diff_energy_bound hGG hopen hbdd hlam
        (h₁.contDiff_u ht).continuous.continuousOn (h₂.contDiff_u ht).continuous.continuousOn
        hφ₁ hφ₂).1
      have hprod0 : ∫ x in D.interiorSet, (u₁ x t - u₂ x t) * (φ₁ x - φ₂ x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [hu_eq t ⟨ht.1.le, ht.2⟩ x (subset_closure hx), sub_self, zero_mul]
      rw [hprod0, mul_zero] at hid
      have hgrad_nn : 0 ≤ ∫ x in D.interiorSet, ‖gradient (fun y ↦ φ₁ y - φ₂ y) x‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsq_nn : 0 ≤ ∫ x in D.interiorSet, (φ₁ x - φ₂ x) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsq0 : ∫ x in D.interiorSet, (φ₁ x - φ₂ x) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlam) hsq_nn
      exact eqOn_closure_zero_of_integral_sq_eq_zero hopen hbdd
        (((isClassicalScreenedNeumannSolution_iff.mp hφ₁).1.sub
          (isClassicalScreenedNeumannSolution_iff.mp hφ₂).1).continuous.continuousOn) hsq0
    have hv0 := hzero_comp hβ (h₁.screenedNeumann_v ht) (h₂.screenedNeumann_v ht)
    have hw0 := hzero_comp hδ (h₁.screenedNeumann_w ht) (h₂.screenedNeumann_w ht)
    exact fun x hx ↦ ⟨sub_eq_zero.mp (hv0 hx), sub_eq_zero.mp (hw0 hx)⟩
  intro x hx t ht
  have hv_eq_slice : EqOn (fun s ↦ v₁ x s) (fun s ↦ v₂ x s) (Ico 0 T) :=
    EqOn.of_subset_closure (fun s hs ↦ (hvw_ioo s hs x hx).1)
      (h₁.continuousOn_v.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨hx, hs⟩)
      (h₂.continuousOn_v.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨hx, hs⟩)
      Ioo_subset_Ico_self (by rw [closure_Ioo h₁.horizon_pos.ne]; exact Ico_subset_Icc_self)
  have hw_eq_slice : EqOn (fun s ↦ w₁ x s) (fun s ↦ w₂ x s) (Ico 0 T) :=
    EqOn.of_subset_closure (fun s hs ↦ (hvw_ioo s hs x hx).2)
      (h₁.continuousOn_w.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨hx, hs⟩)
      (h₂.continuousOn_w.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨hx, hs⟩)
      Ioo_subset_Ico_self (by rw [closure_Ioo h₁.horizon_pos.ne]; exact Ico_subset_Icc_self)
  exact ⟨hu_eq t ht x hx, hv_eq_slice ht, hw_eq_slice ht⟩

/-- **Unconditional global classical uniqueness**: any two global uniformly bounded classical
solutions sharing initial datum $u_0$ agree pointwise on $\overline{\Omega} \times [0, \infty)$. -/
theorem eqOn_of_isGlobalBoundedChemotaxisSolution {D : GaussGreenBundle n} {α β γ δ χ ξ : ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (hβ : 0 < β) (hδ : 0 < δ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ v₁ w₁ u₂ v₂ w₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsGlobalBoundedChemotaxisSolution D α β γ δ χ ξ u₀ u₁ v₁ w₁)
    (h₂ : IsGlobalBoundedChemotaxisSolution D α β γ δ χ ξ u₀ u₂ v₂ w₂) :
    ∀ x ∈ closure D.interiorSet, ∀ t : ℝ, 0 ≤ t →
      u₁ x t = u₂ x t ∧ v₁ x t = v₂ x t ∧ w₁ x t = w₂ x t := by
  intro x hx t ht
  have hT : 0 < t + 1 := by linarith
  exact eqOn_of_isClassicalChemotaxisSolution hGG hopen hbdd hβ hδ (h₁.1 (t + 1) hT)
    (h₂.1 (t + 1) hT) x hx t ⟨ht, lt_add_one t⟩

/-- No local finite-time blowing-up classical solution at $t_1^*$ can coexist with a classical
solution sharing the same initial datum $u_0$ on a strictly longer horizon $T_2 > t_1^*$. -/
theorem not_lt_horizon_of_isLocalBlowUpChemotaxisSolution {D : GaussGreenBundle n}
    {α β γ δ χ ξ tStar₁ T₂ : ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (hβ : 0 < β) (hδ : 0 < δ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ v₁ w₁ u₂ v₂ w₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u₁ v₁ w₁ tStar₁)
    (h₂ : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u₂ v₂ w₂ T₂) :
    ¬ tStar₁ < T₂ := by
  intro hlt
  have heq := eqOn_of_isClassicalChemotaxisSolution hGG hopen hbdd hβ hδ h₁.1
    (h₂.mono h₁.1.horizon_pos hlt.le)
  obtain ⟨B, hB⟩ := (hbdd.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (h₂.continuousOn_u.mono (prod_mono Subset.rfl (Icc_subset_Ico_right hlt)))
  let M : ℝ := max B 0
  have heLp : ∀ t ∈ Ico 0 tStar₁,
      eLpNorm (fun x ↦ u₁ x t) ⊤ (volume.restrict D.interiorSet) ≤ ENNReal.ofReal M := by
    intro t ht
    have hmeas : AEStronglyMeasurable (fun x ↦ u₁ x t) (volume.restrict D.interiorSet) :=
      ((h₁.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, ht⟩).mono subset_closure).aestronglyMeasurable hopen.measurableSet
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_iff' hopen.measurableSet).mpr <| Eventually.of_forall fun x hx ↦ ?_)
    change ‖u₁ x t‖ ≤ M
    rw [(heq x (subset_closure hx) t ht).1]
    exact (hB (x, t) ⟨subset_closure hx, ht.1, ht.2.le⟩).trans (le_max_left B 0)
  have hlim_le : Filter.limsup
      (fun t ↦ eLpNorm (fun x ↦ u₁ x t) ⊤ (volume.restrict D.interiorSet)) (𝓝[<] tStar₁) ≤
      ENNReal.ofReal M :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (eventually_of_mem (Ico_mem_nhdsLT h₁.2.1) fun t ht ↦ heLp t ht)
  rw [h₁.2.2] at hlim_le
  exact (top_le_iff.mp hlim_le ▸ ENNReal.ofReal_lt_top).false

/-- **Unconditional uniqueness of maximal blow-up time and classical profile**: any two local
finite-time blowing-up classical solutions sharing initial datum $u_0$ have the same blow-up time
$t_1^* = t_2^*$ and agree pointwise on $\overline{\Omega} \times [0, t_1^*)$. -/
theorem tStar_eq_and_eqOn_of_isLocalBlowUpChemotaxisSolution {D : GaussGreenBundle n}
    {α β γ δ χ ξ tStar₁ tStar₂ : ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (hβ : 0 < β) (hδ : 0 < δ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ v₁ w₁ u₂ v₂ w₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u₁ v₁ w₁ tStar₁)
    (h₂ : IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u₂ v₂ w₂ tStar₂) :
    tStar₁ = tStar₂ ∧ ∀ x ∈ closure D.interiorSet, ∀ t ∈ Ico 0 tStar₁,
      u₁ x t = u₂ x t ∧ v₁ x t = v₂ x t ∧ w₁ x t = w₂ x t := by
  have heq_t : tStar₁ = tStar₂ := le_antisymm
    (not_lt.mp (not_lt_horizon_of_isLocalBlowUpChemotaxisSolution hGG hopen hbdd hβ hδ h₂ h₁.1))
    (not_lt.mp (not_lt_horizon_of_isLocalBlowUpChemotaxisSolution hGG hopen hbdd hβ hδ h₁ h₂.1))
  subst heq_t
  exact ⟨rfl, eqOn_of_isClassicalChemotaxisSolution hGG hopen hbdd hβ hδ h₁.1 h₂.1⟩

end ChemotaxisSystem

end PaperLib.Analysis.PDE.ParabolicChemotaxis
end
