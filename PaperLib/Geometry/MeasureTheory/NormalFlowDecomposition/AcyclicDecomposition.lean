module

public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.CurveMultiplicity
import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.SmirnovDecomposition
import PaperLib.Meta.Megatheorem

/-!
# Smirnov's Acyclic Decomposition of Normal Flows

Smirnov's acyclic decomposition theorem (Smirnov 1993, *St. Petersburg Math. J.* 5, Theorem C;
Paolini–Stepanov 2012, *J. Funct. Anal.* 263(11), Theorem 5.5), derived as a corollary of the full
Smirnov–Paolini–Stepanov decomposition pillar
(`PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition`): every vector measure $F$ on
$\mathbb{R}^n$ with distributional divergence $\mathrm{div}(F) = \mu_+ - \mu_-$ decomposes into a
divergence-free solenoidal component $F_0$ and an acyclic component $G$ without total-variation
cancellation ($|F| = |F_0| + |G|$), where $G$ is represented by a zero-cancellation curve
superposition $\eta$ on $C([0, 1], \mathbb{R}^n)$ with endpoint marginals $\mu_+$ and $\mu_-$.

## Main declarations

- `MeasureTheory.smirnov_acyclic_decomposition`
-/

public section

open Set
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-- **Smirnov's Acyclic Decomposition Theorem** (Smirnov 1993, *St. Petersburg Math. J.* 5,
Theorem C; Paolini–Stepanov 2012, *J. Funct. Anal.* 263(11), Theorem 5.5): every vector measure
$F$ on $\mathbb{R}^n$ with distributional divergence $\mathrm{div}(F) = \mu_+ - \mu_-$ splits
without total-variation cancellation as $F = F_0 + G$, $|F| = |F_0| + |G|$, with
$\mathrm{div}(F_0) = 0$, $\mathrm{div}(G) = \mu_+ - \mu_-$, and $G$ represented by a
zero-cancellation curve superposition $\eta$ on $C([0, 1], \mathbb{R}^n)$ from $\mu_+$ to $\mu_-$.
Derived from `PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition`. -/
@[megatheorem_corollary]
theorem smirnov_acyclic_decomposition {n : ℕ}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasDistDiv F μp μm) :
    ∃ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (η : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))),
      F = F₀ + G ∧
      HasDistDiv F₀ 0 0 ∧
      HasDistDiv G μp μm ∧
      F.variation = F₀.variation + G.variation ∧
      IsCurveSuperposition G μp μm η := by
  obtain ⟨F₀, G, _, η, hFG, hF₀, hG, hvar, _, hsup⟩ :=
    PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition hdiv
  exact ⟨F₀, G, η, hFG, hF₀, hG, hvar, hsup⟩

end MeasureTheory
