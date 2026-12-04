module

public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.Basic
public import PaperLib.Meta.Megatheorem

/-!
# Gilbert Integral Representation for Relaxed Branched Transport

Canonical published missing-pillar `megatheorem` for the Brancolini–Wirth Gilbert integral
representation theorem (Brancolini–Wirth 2018, *Calc. Var. PDE* 57:82, Proposition 2.32): for every
nondecreasing concave cost $\tau : [0, \infty) \to \mathbb{R}$ with $\tau(0) = 0$, every compact
convex set $K \subseteq \mathbb{R}^n$, and probability measures $\mu_+, \mu_-$ supported on $K$,
every admissible flux $F$ supported on $K$ satisfies the exact Gilbert integral representation.

## Main declarations

- `PaperLib.Geometry.MeasureTheory.brancolini_wirth_gilbert_zero_flux_base_case`
- `PaperLib.Geometry.MeasureTheory.brancolini_wirth_gilbert_representation`
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

/-- **Base case (under standard Lean axioms) of the Brancolini–Wirth Gilbert integral
representation theorem**: for every $n \in \mathbb{N}$ and every cost function
$\tau : \mathbb{R} \to \mathbb{R}$, on the compact convex singleton $K = \{0\} \subseteq
\mathbb{R}^n$ with $\mu_+ = \mu_- = \delta_0$, the zero flux $F = 0$ satisfies all admissibility
hypotheses ($\mathrm{div}(F) = \delta_0 - \delta_0$ and $|F|(K^c) = 0$) as well as the exact
Gilbert integral representation formula (both sides equal $0$). -/
theorem brancolini_wirth_gilbert_zero_flux_base_case {n : ℕ} (τ : ℝ → ℝ) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := {0}
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := Measure.dirac 0
    let F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := 0
    let S := densitySupport1 F.variation
    let ξ := vectorRNDeriv (F.restrict S) (μHE[1].restrict S)
    let τ'0 : ℝ≥0∞ := ⨆ m : {m : ℝ // 0 < m}, ENNReal.ofReal (τ m.1 / m.1)
    IsCompact K ∧ Convex ℝ K ∧ μ Kᶜ = 0 ∧ HasDistDiv F μ μ ∧ F.variation Kᶜ = 0 ∧
      branchedTransportCost τ μ μ F =
        ∫⁻ x in S, ENNReal.ofReal (τ ‖ξ x‖) ∂μHE[1] +
          τ'0 * (F.restrict Sᶜ).variation Set.univ := by
  intro K μ F S ξ τ'0
  have hdiv : HasDistDiv F μ μ :=
    (hasDistDiv_def F μ μ).mpr
      ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ ↦ by simp [F]⟩
  have hS : S = ∅ := by
    ext x
    simp only [S, mem_densitySupport1_iff, upperDensity1_def, F, VectorMeasure.variation_zero,
      FunLike.coe_zero, Pi.zero_apply, ENNReal.zero_div, limsup_const, lt_self_iff_false,
      mem_empty_iff_false]
  have hcost : branchedTransportCost τ μ μ F = 0 := by
    refine le_antisymm ?_ zero_le
    have hle := branchedTransportCost_polyhedral_le τ (μp := μ) (μm := μ) (edges := [])
      (by simp) (by simpa [F] using hdiv)
    simpa [F] using hle
  refine ⟨isCompact_singleton, convex_singleton 0, by simp [K, μ], hdiv, by simp [F], ?_⟩
  rw [hcost, hS]
  simp [F]

/-- **Brancolini–Wirth Gilbert Integral Representation Theorem** (Brancolini–Wirth 2018,
*Calc. Var. PDE* 57:82, Proposition 2.32): for a nondecreasing concave cost
$\tau : [0, \infty) \to \mathbb{R}$ with $\tau(0) = 0$, a compact convex set
$K \subseteq \mathbb{R}^n$, and probability measures $\mu_+, \mu_-$ supported on $K$, every
admissible flux $F$ supported on $K$ satisfies the exact Gilbert integral formula with
$\tau'(0) = \sup_{m > 0} \tau(m)/m$. -/
megatheorem brancolini_wirth_gilbert_representation {n : ℕ}
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0)
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hdiv : HasDistDiv F μp μm) (hFK : F.variation Kᶜ = 0) :
    let S := densitySupport1 F.variation
    let ξ := vectorRNDeriv (F.restrict S) (μHE[1].restrict S)
    let τ'0 : ℝ≥0∞ := ⨆ m : {m : ℝ // 0 < m}, ENNReal.ofReal (τ m.1 / m.1)
    branchedTransportCost τ μp μm F =
      ∫⁻ x in S, ENNReal.ofReal (τ ‖ξ x‖) ∂μHE[1] +
        τ'0 * (F.restrict Sᶜ).variation Set.univ

end PaperLib.Geometry.MeasureTheory
