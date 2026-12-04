module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Graph
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regular Euclidean Domains and `W^{1,1}` Sobolev–Poincaré Inequalities

Canonical boundary-regularity predicates on open subsets `Ω : Opens (EuclideanSpace ℝ (Fin N))`
and their bridge to `TauCeti`'s Lipschitz-domain Sobolev theory:

1. **Domain regularity predicates**:
   * `PaperLib.EllipticPDE.IsSmoothDomain`: bounded, connected open sets whose frontier is locally
     the graph of a smooth (`C^∞`) function with vanishing gradient at the chart center.
   * `PaperLib.EllipticPDE.IsW2LorentzDomain`: bounded, connected open sets whose frontier is
     locally the graph of a `C^1` function with vanishing gradient at the chart center and weak
     second derivative belonging to the Lorentz space `L^{θ, 1}`.
   * `PaperLib.EllipticPDE.IsBoundedConvexDomain`: bounded, nonempty, convex open sets.
2. **Hierarchy and Lipschitz bridge**: every smooth domain is a `W^2 L^{θ, 1}` domain for `1 < θ`
   (`IsSmoothDomain.isW2LorentzDomain`), every `W^2 L^{θ, 1}` (and hence smooth) domain in
   dimension `1 ≤ N` maps under `TauCeti.PDE.euclideanSplitEquiv` to a
   `Set.IsLipschitzDomainWith L` for every `L > 0` (`IsW2LorentzDomain.isLipschitzDomainWith`,
   `IsSmoothDomain.isLipschitzDomainWith`), and every bounded convex domain is connected
   (`IsBoundedConvexDomain.isConnected`).
3. **Positive and negative witnesses**: open Euclidean balls of positive radius witness all three
   predicates (`isSmoothDomain_ball`, `isW2LorentzDomain_ball`, `isBoundedConvexDomain_ball`),
   while `⊥` and (for `1 ≤ N`) `⊤` refute all three.
4. **Critical `W^{1,1} → L^{N / (N - 1)}` Sobolev–Poincaré inequalities (`2 ≤ N`)**: the
   Dirichlet inequality on `W^{1,1}_0(Ω)` (`eLpNorm_value_le_sobolevDirichlet_w11`) and the
   zero-mean Neumann Sobolev–Poincaré inequality on bounded connected Lipschitz domains
   (`exists_sobolevPoincare_w11_of_isLipschitzDomainWith`) with specializations to `W^2 L^{θ, 1}`
   and smooth domains.

## Main declarations

* `PaperLib.EllipticPDE.IsSmoothDomain`, `PaperLib.EllipticPDE.IsW2LorentzDomain`,
  `PaperLib.EllipticPDE.IsBoundedConvexDomain`, together with `_def`, `_iff`, and projection
  lemmas.
* `PaperLib.EllipticPDE.IsSmoothDomain.isW2LorentzDomain`,
  `PaperLib.EllipticPDE.IsW2LorentzDomain.isLipschitzDomainWith`,
  `PaperLib.EllipticPDE.IsSmoothDomain.isLipschitzDomainWith`,
  `PaperLib.EllipticPDE.IsBoundedConvexDomain.isConnected`.
* `PaperLib.EllipticPDE.isSmoothDomain_ball`, `PaperLib.EllipticPDE.isW2LorentzDomain_ball`,
  `PaperLib.EllipticPDE.isBoundedConvexDomain_ball`, `PaperLib.EllipticPDE.not_isSmoothDomain_bot`,
  `PaperLib.EllipticPDE.not_isW2LorentzDomain_bot`,
  `PaperLib.EllipticPDE.not_isBoundedConvexDomain_bot`,
  `PaperLib.EllipticPDE.not_isSmoothDomain_top`, `PaperLib.EllipticPDE.not_isW2LorentzDomain_top`,
  `PaperLib.EllipticPDE.not_isBoundedConvexDomain_top`.
* `PaperLib.EllipticPDE.eLpNorm_value_le_sobolevDirichlet_w11`,
  `PaperLib.EllipticPDE.exists_sobolevPoincare_w11_of_isLipschitzDomainWith`,
  `PaperLib.EllipticPDE.IsW2LorentzDomain.exists_sobolevPoincare_w11`,
  `PaperLib.EllipticPDE.IsSmoothDomain.exists_sobolevPoincare_w11`.

## References

* V. G. Maz'ya, *Sobolev Spaces*, 2nd ed., Springer, 2011.
* A. Cianchi and V. G. Maz'ya, *Global Lipschitz regularity for a class of quasilinear elliptic
  equations*, Comm. Partial Differential Equations **36** (2011), 100–133,
  DOI `10.1080/03605301003657843`.
-/

public noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.EllipticPDE

/-! ### Canonical Domain Regularity Predicates -/

section DomainPredicates

variable {N : ℕ}

/-- A **smooth (`C^∞`) bounded domain** in `EuclideanSpace ℝ (Fin N)`: bounded, connected, and
locally represented near every frontier point, in rigid coordinates centered at that point and
tangent to the boundary, as the strict epigraph of a smooth function with vanishing gradient at
the origin. -/
def IsSmoothDomain (Ω : Opens (EuclideanSpace ℝ (Fin N))) : Prop :=
  Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
    ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∃ (e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
        (φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ),
        e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffOn ℝ ∞ φ (Metric.ball 0 b) ∧
        fderiv ℝ φ 0 = 0 ∧
        ∀ z ∈ TauCeti.normalCylinder a b,
          (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ φ z.snd < z.fst)

/-- A **bounded `W^2 L^{θ, 1}` domain** in `EuclideanSpace ℝ (Fin N)`: bounded, connected, and
locally represented near every frontier point, in rigid coordinates centered at that point and
tangent to the boundary, as the strict epigraph of a `C^1` function whose derivative vanishes at
the origin and admits a weak Fréchet derivative `H` belonging to the Lorentz space `L^{θ, 1}` on
the chart ball. -/
def IsW2LorentzDomain (Ω : Opens (EuclideanSpace ℝ (Fin N))) (θ : ℝ) : Prop :=
  Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
    ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∃ (e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
        (φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ)
        (H : EuclideanSpace ℝ (Fin (N - 1)) →
          EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ),
        e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffOn ℝ 1 φ (Metric.ball 0 b) ∧
        fderiv ℝ φ 0 = 0 ∧
        TauCeti.HasWeakFDerivOn volume ⟨Metric.ball 0 b, Metric.isOpen_ball⟩ (fderiv ℝ φ) H ∧
        MeasureTheory.MemLorentz H (ENNReal.ofReal θ) 1 (volume.restrict (Metric.ball 0 b)) ∧
        ∀ z ∈ TauCeti.normalCylinder a b,
          (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ φ z.snd < z.fst)

/-- A **bounded nonempty convex open domain** in `EuclideanSpace ℝ (Fin N)`. -/
def IsBoundedConvexDomain (Ω : Opens (EuclideanSpace ℝ (Fin N))) : Prop :=
  Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty ∧
    Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin N)))

/-- Definitional unfolding of `PaperLib.EllipticPDE.IsSmoothDomain`. -/
theorem isSmoothDomain_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    IsSmoothDomain Ω =
      (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∃ (e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
            (φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ),
            e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffOn ℝ ∞ φ (Metric.ball 0 b) ∧
            fderiv ℝ φ 0 = 0 ∧
            ∀ z ∈ TauCeti.normalCylinder a b,
              (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ φ z.snd < z.fst)) := (rfl)

/-- Characterization of `PaperLib.EllipticPDE.IsSmoothDomain`. -/
@[grind =]
theorem isSmoothDomain_iff (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    IsSmoothDomain Ω ↔
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∃ (e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
            (φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ),
            e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffOn ℝ ∞ φ (Metric.ball 0 b) ∧
            fderiv ℝ φ 0 = 0 ∧
            ∀ z ∈ TauCeti.normalCylinder a b,
              (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ φ z.snd < z.fst) := Iff.rfl

/-- Definitional unfolding of `PaperLib.EllipticPDE.IsW2LorentzDomain`. -/
theorem isW2LorentzDomain_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (θ : ℝ) :
    IsW2LorentzDomain Ω θ =
      (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∃ (e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
            (φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ)
            (H : EuclideanSpace ℝ (Fin (N - 1)) →
              EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ),
            e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffOn ℝ 1 φ (Metric.ball 0 b) ∧
            fderiv ℝ φ 0 = 0 ∧
            TauCeti.HasWeakFDerivOn volume ⟨Metric.ball 0 b, Metric.isOpen_ball⟩ (fderiv ℝ φ) H ∧
            MeasureTheory.MemLorentz H (ENNReal.ofReal θ) 1 (volume.restrict (Metric.ball 0 b)) ∧
            ∀ z ∈ TauCeti.normalCylinder a b,
              (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ φ z.snd < z.fst)) := (rfl)

/-- Characterization of `PaperLib.EllipticPDE.IsW2LorentzDomain`. -/
@[grind =]
theorem isW2LorentzDomain_iff (Ω : Opens (EuclideanSpace ℝ (Fin N))) (θ : ℝ) :
    IsW2LorentzDomain Ω θ ↔
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∃ (e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
            (φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ)
            (H : EuclideanSpace ℝ (Fin (N - 1)) →
              EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ),
            e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffOn ℝ 1 φ (Metric.ball 0 b) ∧
            fderiv ℝ φ 0 = 0 ∧
            TauCeti.HasWeakFDerivOn volume ⟨Metric.ball 0 b, Metric.isOpen_ball⟩ (fderiv ℝ φ) H ∧
            MeasureTheory.MemLorentz H (ENNReal.ofReal θ) 1 (volume.restrict (Metric.ball 0 b)) ∧
            ∀ z ∈ TauCeti.normalCylinder a b,
              (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ φ z.snd < z.fst) := Iff.rfl

/-- Definitional unfolding of `PaperLib.EllipticPDE.IsBoundedConvexDomain`. -/
theorem isBoundedConvexDomain_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    IsBoundedConvexDomain Ω =
      (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty ∧
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin N)))) := (rfl)

/-- Characterization of `PaperLib.EllipticPDE.IsBoundedConvexDomain`. -/
@[grind =]
theorem isBoundedConvexDomain_iff (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    IsBoundedConvexDomain Ω ↔
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
        (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty ∧
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin N))) := Iff.rfl

/-- Every smooth domain is bounded. -/
theorem IsSmoothDomain.isBounded {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothDomain Ω) :
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) := hΩ.1

/-- Every smooth domain is connected. -/
theorem IsSmoothDomain.isConnected {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothDomain Ω) : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) := hΩ.2.1

/-- Every smooth domain is nonempty. -/
theorem IsSmoothDomain.nonempty {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothDomain Ω) :
    (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := hΩ.isConnected.nonempty

/-- Every smooth domain has positive Lebesgue measure. -/
theorem IsSmoothDomain.measure_pos {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothDomain Ω) : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  Ω.isOpen.measure_pos volume hΩ.nonempty

/-- Every smooth domain has finite Lebesgue measure. -/
theorem IsSmoothDomain.measure_lt_top {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothDomain Ω) : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- Every `W^2 L^{θ, 1}` domain is bounded. -/
theorem IsW2LorentzDomain.isBounded {Ω : Opens (EuclideanSpace ℝ (Fin N))} {θ : ℝ}
    (hΩ : IsW2LorentzDomain Ω θ) : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) := hΩ.1

/-- Every `W^2 L^{θ, 1}` domain is connected. -/
theorem IsW2LorentzDomain.isConnected {Ω : Opens (EuclideanSpace ℝ (Fin N))} {θ : ℝ}
    (hΩ : IsW2LorentzDomain Ω θ) : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) := hΩ.2.1

/-- Every `W^2 L^{θ, 1}` domain is nonempty. -/
theorem IsW2LorentzDomain.nonempty {Ω : Opens (EuclideanSpace ℝ (Fin N))} {θ : ℝ}
    (hΩ : IsW2LorentzDomain Ω θ) : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty :=
  hΩ.isConnected.nonempty

/-- Every `W^2 L^{θ, 1}` domain has positive Lebesgue measure. -/
theorem IsW2LorentzDomain.measure_pos {Ω : Opens (EuclideanSpace ℝ (Fin N))} {θ : ℝ}
    (hΩ : IsW2LorentzDomain Ω θ) : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  Ω.isOpen.measure_pos volume hΩ.nonempty

/-- Every `W^2 L^{θ, 1}` domain has finite Lebesgue measure. -/
theorem IsW2LorentzDomain.measure_lt_top {Ω : Opens (EuclideanSpace ℝ (Fin N))} {θ : ℝ}
    (hΩ : IsW2LorentzDomain Ω θ) : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- Every bounded convex domain is bounded. -/
theorem IsBoundedConvexDomain.isBounded {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedConvexDomain Ω) : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  hΩ.1

/-- Every bounded convex domain is nonempty. -/
theorem IsBoundedConvexDomain.nonempty {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedConvexDomain Ω) : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := hΩ.2.1

/-- Every bounded convex domain is convex. -/
theorem IsBoundedConvexDomain.convex {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedConvexDomain Ω) : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin N))) := hΩ.2.2

/-- Every bounded nonempty convex open set is connected. -/
theorem IsBoundedConvexDomain.isConnected {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedConvexDomain Ω) : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  ⟨hΩ.nonempty, hΩ.convex.isPreconnected⟩

/-- Every bounded convex domain has positive Lebesgue measure. -/
theorem IsBoundedConvexDomain.measure_pos {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedConvexDomain Ω) : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  Ω.isOpen.measure_pos volume hΩ.nonempty

/-- Every bounded convex domain has finite Lebesgue measure. -/
theorem IsBoundedConvexDomain.measure_lt_top {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedConvexDomain Ω) : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
  hΩ.isBounded.measure_lt_top

end DomainPredicates

/-! ### Hierarchy and Lipschitz-Domain Bridge -/

section Bridge

private lemma memLorentz_of_ae_norm_le_const {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {p q : ℝ≥0∞} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hμ : μ Set.univ ≠ ⊤) (hC : 0 ≤ C)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    MemLorentz f p q μ := by
  refine memLorentz_iff.2 ⟨hf, ?_⟩
  let g : α → ℝ := Set.univ.indicator fun _ ↦ C
  have hle_e : (fun x ↦ ‖f x‖ₑ) ≤ᵐ[μ] fun x ↦ ‖g x‖ₑ :=
    hle.mono fun x hx ↦ by
      simp only [g, Set.indicator_univ, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC]
      exact ENNReal.ofReal_le_ofReal hx
  have hnorm_le : eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ := by
    rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ,
      eLorentzNorm_eq_lintegral_rpow g hp0 hq0 hqtop μ]
    exact ENNReal.rpow_le_rpow
      (setLIntegral_mono' measurableSet_Ioi fun s _ ↦
        mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right
          (μ.decreasingRearrangement_mono_ae hle_e s) _) ENNReal.toReal_nonneg) _)
      ENNReal.toReal_nonneg
  have hg_lt : eLorentzNorm g p q μ < ⊤ := by
    rw [eLorentzNorm_indicator Set.univ C hp0 hptop hq0 hqtop μ]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hμ))
      eNorm_lt_top
  exact hnorm_le.trans_lt hg_lt

/-- Every smooth domain is a `W^2 L^{θ, 1}` domain for every `1 < θ`: shrinking each local
smooth chart ball to half its radius makes the classical Hessian continuous on a compact closed
ball, hence uniformly bounded and in `L^{θ, 1}`. -/
theorem IsSmoothDomain.isW2LorentzDomain {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {θ : ℝ}
    (hΩ : IsSmoothDomain Ω) (hθ : 1 < θ) : IsW2LorentzDomain Ω θ := by
  refine ⟨hΩ.isBounded, hΩ.isConnected, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ := hΩ.2.2 x₀ hx₀
  set b' : ℝ := b / 2
  have hb' : 0 < b' := half_pos hb
  have hb'le : b' ≤ b := half_le_self hb.le
  have hsub_cb : closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) b' ⊆ ball 0 b :=
    closedBall_subset_ball (half_lt_self hb)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) b' ⊆ ball 0 b :=
    ball_subset_ball hb'le
  have hφ2 : ContDiffOn ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) φ (ball 0 b) := hφ.of_le (by simp)
  have hφ1 : ContDiffOn ℝ 1 φ (ball 0 b') := (hφ.of_le (by simp)).mono hsub
  have hdφ1 : ContDiffOn ℝ 1 (fderiv ℝ φ) (ball 0 b) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : ℕ∞)) isOpen_ball).1 hφ2).2.2
  have hH_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) (ball 0 b) :=
    hdφ1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hH_weak :
      HasWeakFDerivOn volume ⟨ball 0 b', isOpen_ball⟩ (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ)) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hH_cont.mono hsub).locallyIntegrableOn isOpen_ball.measurableSet)
      fun y hy ↦ (hdφ1.differentiableOn one_ne_zero y (hsub hy)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hy))
  have hcb : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) b') :=
    isCompact_closedBall 0 b'
  have hH_cb : ContinuousOn (fderiv ℝ (fderiv ℝ φ))
      (closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) b') :=
    hH_cont.mono hsub_cb
  obtain ⟨C, hC⟩ := hcb.exists_bound_of_continuousOn
    (E := EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ) hH_cb
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hμ_fin : volume (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) b') < ⊤ := measure_ball_lt_top
  have hH_ae : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ φ))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) b')) :=
    (hH_cont.mono hsub).aestronglyMeasurable isOpen_ball.measurableSet
  have hH_lor :
      MemLorentz (fderiv ℝ (fderiv ℝ φ)) (ENNReal.ofReal θ) 1 (volume.restrict (ball 0 b')) := by
    refine memLorentz_of_ae_norm_le_const
      (E := EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ)
      hH_ae (by rw [Measure.restrict_apply_univ]; exact hμ_fin.ne) hC0 ?_
      (ENNReal.ofReal_pos.2 (zero_lt_one.trans hθ)).ne' ENNReal.ofReal_ne_top one_ne_zero
      ENNReal.one_ne_top
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    exact (hC y (ball_subset_closedBall hy)).trans (le_max_left C 0)
  refine ⟨e, φ, a, b', fderiv ℝ (fderiv ℝ φ), hex, ha, hb', hφ0, hφ1, hdφ, hH_weak, hH_lor,
    fun z hz ↦ hgraph z (normalCylinder_mono le_rfl hb'le hz)⟩

/-- Every `W^2 L^{θ, 1}` domain in dimension `1 ≤ N` maps under `TauCeti.PDE.euclideanSplitEquiv`
to a Lipschitz domain with any prescribed positive Lipschitz constant `L`. -/
theorem IsW2LorentzDomain.isLipschitzDomainWith {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {θ : ℝ} (hΩ : IsW2LorentzDomain Ω θ) (hN : 1 ≤ N) {L : ℝ≥0} (hL : 0 < L) :
    (euclideanSplitEquiv hN '' (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L := by
  refine (Set.isLipschitzDomainWith_image_iff
    (euclideanSplitEquiv hN).toAffineIsometryEquiv).2 ⟨Ω.isOpen, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨e, φ, a, b, _, hex, ha, hb, hφ0, hφ1, hdφ, _, _, hgraph⟩ := hΩ.2.2 x₀ hx₀
  obtain ⟨ψ, b', _, _, _, hchart⟩ := exists_isLipschitzChartWith_of_contDiffAt ha hb hφ0
    (hφ1.contDiffAt (ball_mem_nhds 0 hb)) (by simpa [hdφ] using hL) hgraph
  exact (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, ψ, a, b', hex, hchart⟩

/-- Every smooth domain in dimension `1 ≤ N` maps under `TauCeti.PDE.euclideanSplitEquiv` to a
Lipschitz domain with any prescribed positive Lipschitz constant `L`. -/
theorem IsSmoothDomain.isLipschitzDomainWith {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothDomain Ω) (hN : 1 ≤ N) {L : ℝ≥0} (hL : 0 < L) :
    (euclideanSplitEquiv hN '' (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L :=
  (hΩ.isW2LorentzDomain (θ := 2) one_lt_two).isLipschitzDomainWith hN hL

end Bridge

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Every open Euclidean ball of positive radius in dimension `1 ≤ N` is a smooth domain. -/
theorem isSmoothDomain_ball {N : ℕ} (hN : 1 ≤ N) (c : EuclideanSpace ℝ (Fin N)) {r : ℝ}
    (hr : 0 < r) : IsSmoothDomain ⟨Metric.ball c r, Metric.isOpen_ball⟩ := by
  refine ⟨isBounded_ball, ⟨nonempty_ball.2 hr, (convex_ball c r).isPreconnected⟩,
    fun x₀ hx₀ ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
    (euclideanSplitEquiv hN).toAffineIsometryEquiv
  set c' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) := g c
  set y₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) := g x₀
  have hyc : ‖c' - y₀‖ = r := by
    rw [← dist_eq_norm, dist_comm, g.dist_map]
    exact frontier_ball_subset_sphere hx₀
  set u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) := WithLp.toLp 2 ((1 : ℝ), 0)
  set v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) := r⁻¹ • (c' - y₀)
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = ‖u‖ := by
    rw [hu, norm_smul, hyc, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  set R := (ℝ ∙ (v - u))ᗮ.reflection
  have hRu : R u = v := by
    rw [← Submodule.reflection_sub hv, Submodule.reflection_reflection]
  let e' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
    (AffineIsometryEquiv.vaddConst ℝ y₀).symm.trans R.toAffineIsometryEquiv
  let e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
    g.trans e'
  have he' : ∀ z, e'.symm z - c' = R (z - r • u) := fun z ↦ by
    have hsymm : e'.symm z = R z + y₀ := by
      rw [e'.symm_apply_eq]
      simp [e', AffineIsometryEquiv.coe_trans, R, Submodule.reflection_reflection]
    rw [hsymm, map_sub, map_smul, hRu, smul_inv_smul₀ hr.ne']
    abel
  refine ⟨e, fun y ↦ r - √(r ^ 2 - ‖y‖ ^ 2), r, r, ?_, hr, hr, by simp [hr.le], ?_, ?_,
    fun z hz ↦ ?_⟩
  · simp [e, e', y₀]
  · refine contDiffOn_const.sub ((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt
      fun y hy ↦ ?_)
    rw [mem_ball, dist_zero_right] at hy
    nlinarith [norm_nonneg y]
  · simpa using ((hasFDerivAt_sqrt_sub_norm_sq (x := (0 : EuclideanSpace ℝ (Fin (N - 1))))
      (a := r ^ 2) (by simp [hr.ne'])).const_sub r).fderiv
  · have hball := symm_mem_ball_iff_ballGraph_lt (e := AffineIsometryEquiv.vaddConst ℝ (r • u))
      (ρ := r) hr.le (by simp [u]) (by simp [u]) hz
    rw [mem_normalCylinder] at hz
    have hdist : dist (e.symm z) c = dist (e'.symm z) c' := by
      rw [← g.dist_map]
      simp [e, c']
    rw [Opens.coe_mk, mem_ball, hdist, dist_eq_norm, he', LinearIsometryEquiv.norm_map]
    simpa [u, ballGraph_def, min_eq_left hz.2.2.le] using hball

/-- Every open Euclidean ball of positive radius in dimension `1 ≤ N` is a `W^2 L^{θ, 1}` domain
for every `1 < θ`. -/
theorem isW2LorentzDomain_ball {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 1 < θ)
    (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    IsW2LorentzDomain ⟨Metric.ball c r, Metric.isOpen_ball⟩ θ :=
  (isSmoothDomain_ball hN c hr).isW2LorentzDomain hθ

/-- Every open Euclidean ball of positive radius is a bounded convex domain. -/
theorem isBoundedConvexDomain_ball {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    IsBoundedConvexDomain ⟨Metric.ball c r, Metric.isOpen_ball⟩ :=
  ⟨isBounded_ball, nonempty_ball.2 hr, convex_ball c r⟩

/-- The empty open set `⊥` is not a smooth domain. -/
theorem not_isSmoothDomain_bot {N : ℕ} :
    ¬ IsSmoothDomain (⊥ : Opens (EuclideanSpace ℝ (Fin N))) := fun h ↦ by
  simpa using h.nonempty

/-- The empty open set `⊥` is not a `W^2 L^{θ, 1}` domain for any `θ : ℝ`. -/
theorem not_isW2LorentzDomain_bot {N : ℕ} (θ : ℝ) :
    ¬ IsW2LorentzDomain (⊥ : Opens (EuclideanSpace ℝ (Fin N))) θ := fun h ↦ by
  simpa using h.nonempty

/-- The empty open set `⊥` is not a bounded convex domain. -/
theorem not_isBoundedConvexDomain_bot {N : ℕ} :
    ¬ IsBoundedConvexDomain (⊥ : Opens (EuclideanSpace ℝ (Fin N))) := fun h ↦ by
  simpa using h.nonempty

private lemma not_isBounded_univ_euclidean {N : ℕ} (hN : 1 ≤ N) :
    ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin N))) := by
  intro h
  obtain ⟨C, hC⟩ := h.subset_closedBall 0
  let v : EuclideanSpace ℝ (Fin N) := (max C 0 + 1) • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have hv : ‖v‖ ≤ C := by
    simpa [mem_closedBall, dist_zero_right] using hC (mem_univ v)
  have hnv : ‖v‖ = max C 0 + 1 := by
    simp [v, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max C 0 + 1)]
  linarith [le_max_left C 0]

/-- In dimension `1 ≤ N`, the whole space `⊤` is unbounded and hence not a smooth domain. -/
theorem not_isSmoothDomain_top {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsSmoothDomain (⊤ : Opens (EuclideanSpace ℝ (Fin N))) := fun h ↦
  not_isBounded_univ_euclidean hN h.isBounded

/-- In dimension `1 ≤ N`, the whole space `⊤` is unbounded and hence not a `W^2 L^{θ, 1}` domain
for any `θ : ℝ`. -/
theorem not_isW2LorentzDomain_top {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    ¬ IsW2LorentzDomain (⊤ : Opens (EuclideanSpace ℝ (Fin N))) θ := fun h ↦
  not_isBounded_univ_euclidean hN h.isBounded

/-- In dimension `1 ≤ N`, the whole space `⊤` is unbounded and hence not a bounded convex
domain. -/
theorem not_isBoundedConvexDomain_top {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsBoundedConvexDomain (⊤ : Opens (EuclideanSpace ℝ (Fin N))) := fun h ↦
  not_isBounded_univ_euclidean hN h.isBounded

end Witnesses

/-! ### `W^{1,1} → L^{N'}` Sobolev–Poincaré Inequalities -/

section SobolevPoincare

private lemma w11_sobolevConjugate_inv_add {N : ℕ} (hN : 2 ≤ N) :
    (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ + (N : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hqpos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) := div_pos hNpos hNm1
  rw [← ENNReal.ofReal_inv_of_pos hqpos, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hNpos,
    ← ENNReal.ofReal_add (inv_nonneg.2 hqpos.le) (inv_nonneg.2 hNpos.le), inv_div,
    show ((N : ℝ) - 1) / (N : ℝ) + (N : ℝ)⁻¹ = 1 by field_simp; ring,
    ENNReal.ofReal_one, inv_one]

/-- **Dirichlet `W^{1,1} → L^{N / (N - 1)}` Sobolev inequality (`2 ≤ N`).** Every function
`u ∈ W^{1,1}_0(Ω)` satisfies `‖u‖_{L^{N / (N - 1)}(Ω)} ≤ C ‖∇u‖_{L^1(Ω)}` with Mathlib's
Gagliardo–Nirenberg–Sobolev constant `MeasureTheory.SNormLESNormFDerivOfEqConst`. -/
theorem eLpNorm_value_le_sobolevDirichlet_w11 {N : ℕ} (hN : 2 ≤ N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : TauCeti.W1p0 volume Ω 1) :
    MeasureTheory.eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1))
      (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
        (volume : Measure (EuclideanSpace ℝ (Fin N))) 1) *
      MeasureTheory.eLpNorm (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1)) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hexp :
      (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ +
        (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    exact w11_sobolevConjugate_inv_add hN
  have h := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (Omega := Ω) (p := 1)
    ENNReal.ofReal_ne_top hexp ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  simpa only [ENNReal.toReal_one, ENNReal.ofReal_coe_nnreal, Lp.eNorm_def] using h

private theorem exists_sobolevPoincare_w11_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {N : ℕ} (hN : 2 ≤ N)
    (hdim : finrank ℝ (WithLp 2 (ℝ × E)) = N)
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (hΩ'_conn : IsConnected (Ω' : Set (WithLp 2 (ℝ × E)))) :
    ∃ S : ℝ, 0 < S ∧ ∀ w : TauCeti.W1p volume Ω' 1,
      eLpNorm
        (fun y ↦ TauCeti.W1p.value w y -
          ⨍ z in (Ω' : Set (WithLp 2 (ℝ × E))), TauCeti.W1p.value w z)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) ≤
      ENNReal.ofReal S * ‖TauCeti.W1p.gradient w‖ₑ := by
  have hexp :
      (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ +
        (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
    rw [hdim]
    exact w11_sobolevConjugate_inv_add hN
  have hΩ'_pos : volume (Ω' : Set (WithLp 2 (ℝ × E))) ≠ 0 :=
    (Ω'.isOpen.measure_pos volume hΩ'_conn.nonempty).ne'
  obtain ⟨C₁, hC₁⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (Ω := Ω') (L := L) (p := 1) ENNReal.ofReal_ne_top hexp hΩ' hΩ'_bdd le_rfl
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
      (Ω := Ω') (L := L) (p := 1) hΩ' hΩ'_bdd hΩ'_conn.isPreconnected subset_rfl hΩ'_pos
  have : IsFiniteMeasure (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hΩ'_bdd.measure_lt_top.ne
  refine ⟨(C₁ : ℝ) * (C₂ + 1) + 1, by positivity, fun w ↦ ?_⟩
  set c : ℝ := ⨍ z in (Ω' : Set (WithLp 2 (ℝ × E))), TauCeti.W1p.value w z
  set v : TauCeti.W1p volume Ω' 1 := w - TauCeti.W1p.const c
  have hv_val : TauCeti.W1p.value v =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))]
      fun y ↦ TauCeti.W1p.value w y - c := by
    filter_upwards [TauCeti.W1p.value_sub_ae w (TauCeti.W1p.const c),
      Lp.coeFn_const 1 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) c] with y hy hc
    rw [hy, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply]
  have hv_grad : TauCeti.W1p.gradient v = TauCeti.W1p.gradient w := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  have hv_enorm : ‖v‖ₑ ≤ ‖TauCeti.W1p.value v‖ₑ + ‖TauCeti.W1p.gradient w‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _), ← hv_grad]
    exact ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_le_norm_value_add_norm_gradient v)
  have hv_pw : ‖TauCeti.W1p.value v‖ₑ ≤ ENNReal.ofReal C₂ * ‖TauCeti.W1p.gradient w‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hv_val]
    exact hC₂ w
  calc eLpNorm (fun y ↦ TauCeti.W1p.value w y - c)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E))))
      = eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
          (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := eLpNorm_congr_ae hv_val.symm
    _ ≤ C₁ * ‖v‖ₑ := hC₁ v
    _ ≤ C₁ * (‖TauCeti.W1p.value v‖ₑ + ‖TauCeti.W1p.gradient w‖ₑ) :=
        mul_le_mul_right hv_enorm _
    _ ≤ C₁ * (ENNReal.ofReal C₂ * ‖TauCeti.W1p.gradient w‖ₑ + ‖TauCeti.W1p.gradient w‖ₑ) :=
        mul_le_mul_right (add_le_add_left hv_pw _) _
    _ = ENNReal.ofReal ((C₁ : ℝ) * (C₂ + 1)) * ‖TauCeti.W1p.gradient w‖ₑ := by
        rw [← add_one_mul, ← mul_assoc, ENNReal.ofReal_mul (NNReal.coe_nonneg C₁),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add hC₂_nonneg zero_le_one, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal ((C₁ : ℝ) * (C₂ + 1) + 1) * ‖TauCeti.W1p.gradient w‖ₑ :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- **Neumann `W^{1,1} → L^{N / (N - 1)}` Sobolev–Poincaré inequality on bounded connected
Lipschitz domains (`2 ≤ N`).** There exists `S > 0` depending only on `Ω` and `N` such that every
`u ∈ W^{1,1}(Ω)` satisfies
`‖u - ⨍_Ω u‖_{L^{N / (N - 1)}(Ω)} ≤ S ‖∇u‖_{L^1(Ω)}`. -/
theorem exists_sobolevPoincare_w11_of_isLipschitzDomainWith {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {L : ℝ≥0}
    (hΩ_lip : (euclideanSplitEquiv (by omega) ''
      (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_conn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ S : ℝ, 0 < S ∧ ∀ u : TauCeti.W1p volume Ω 1,
      MeasureTheory.eLpNorm
        (fun x ↦ TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value u y)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal S * MeasureTheory.eLpNorm (TauCeti.W1p.gradient u) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hN1 : 1 ≤ N := by omega
  let E' := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))
  let e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] E' := euclideanSplitEquiv hN1
  let Ω' : Opens E' :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin N))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set E') :=
    e.isometry.lipschitzWith.isBounded_image hΩ_bdd
  have hΩ'_conn : IsConnected (Ω' : Set E') :=
    ⟨hΩ_conn.nonempty.image e, hΩ_conn.isPreconnected.image e e.continuous.continuousOn⟩
  have hdim : finrank ℝ E' = N := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨S, hS_pos, hS⟩ :=
    exists_sobolevPoincare_w11_model hN hdim hΩ_lip hΩ'_bdd hΩ'_conn
  have hΩ'Ω : (Ω' : Set E') = e.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set _) := by
    ext y
    simp only [Ω', mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  have hpre : (Ω' : Set E') = e.symm ⁻¹' (Ω : Set _) := hΩ'Ω
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set E'))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [hpre]
    exact e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  refine ⟨S, hS_pos, fun u ↦ ?_⟩
  let w : TauCeti.W1p volume Ω' 1 :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hΩ'Ω u
  have hw_val : TauCeti.W1p.value w =ᵐ[volume.restrict (Ω' : Set E')]
      fun y ↦ TauCeti.W1p.value u (e.symm y) :=
    TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hΩ'Ω u
  have hw_grad : TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ω' : Set E')]
      fun y ↦ e (TauCeti.W1p.gradient u (e.symm y)) := by
    simpa [LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv] using
      TauCeti.W1p.gradient_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hΩ'Ω u
  have havg : ⨍ y in (Ω' : Set E'), TauCeti.W1p.value w y =
      ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value u x := by
    rw [average_congr hw_val]
    have hvol : volume (Ω' : Set E') = volume (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [hpre]
      exact e.symm.measurePreserving.measure_preimage Ω.isOpen.measurableSet.nullMeasurableSet
    have hint : ∫ y in (Ω' : Set E'), TauCeti.W1p.value u (e.symm y) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value u x := by
      rw [hpre]
      exact e.symm.measurePreserving.setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (TauCeti.W1p.value u) (Ω : Set _)
    simp only [setAverage_eq, measureReal_def, hvol, hint]
  have hgrad_eq : ‖TauCeti.W1p.gradient w‖ₑ =
      MeasureTheory.eLpNorm (TauCeti.W1p.gradient u) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hw_grad]
    have hnorm :
        eLpNorm (fun y ↦ e (TauCeti.W1p.gradient u (e.symm y))) 1 (volume.restrict (Ω' : Set E')) =
          eLpNorm (fun y ↦ TauCeti.W1p.gradient u (e.symm y)) 1 (volume.restrict (Ω' : Set E')) :=
      eLpNorm_congr_norm_ae
        (e.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving))
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
        (Filter.Eventually.of_forall fun y ↦ e.norm_map _)
    rw [hnorm]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp
  have hlhs_eq :
      eLpNorm (fun x ↦ TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value u y)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) =
        eLpNorm (fun y ↦ TauCeti.W1p.value w y - ⨍ z in (Ω' : Set E'), TauCeti.W1p.value w z)
          (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1))) (volume.restrict (Ω' : Set E')) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ TauCeti.W1p.value u x - ⨍ z in (Ω' : Set E'), TauCeti.W1p.value w z)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).sub aestronglyMeasurable_const
    have hcomp := eLpNorm_comp_measurePreserving
      (p := ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1))) hmeas hmp
    rw [← havg, ← hcomp]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hw_val] with y hyw
    simp only [Function.comp_apply, hyw]
  rw [hlhs_eq, ← hgrad_eq]
  exact hS w

/-- **Neumann `W^{1,1} → L^{N / (N - 1)}` Sobolev–Poincaré inequality on `W^2 L^{θ, 1}` domains
(`2 ≤ N`).** -/
theorem IsW2LorentzDomain.exists_sobolevPoincare_w11 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {θ : ℝ} (hΩ : IsW2LorentzDomain Ω θ) (hN : 2 ≤ N) :
    ∃ S : ℝ, 0 < S ∧ ∀ u : TauCeti.W1p volume Ω 1,
      MeasureTheory.eLpNorm
        (fun x ↦ TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value u y)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal S * MeasureTheory.eLpNorm (TauCeti.W1p.gradient u) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  exists_sobolevPoincare_w11_of_isLipschitzDomainWith hN
    (hΩ.isLipschitzDomainWith (by omega) one_pos) hΩ.isBounded hΩ.isConnected

/-- **Neumann `W^{1,1} → L^{N / (N - 1)}` Sobolev–Poincaré inequality on smooth domains
(`2 ≤ N`).** -/
theorem IsSmoothDomain.exists_sobolevPoincare_w11 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothDomain Ω) (hN : 2 ≤ N) :
    ∃ S : ℝ, 0 < S ∧ ∀ u : TauCeti.W1p volume Ω 1,
      MeasureTheory.eLpNorm
        (fun x ↦ TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value u y)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal S * MeasureTheory.eLpNorm (TauCeti.W1p.gradient u) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (hΩ.isW2LorentzDomain (θ := 2) one_lt_two).exists_sobolevPoincare_w11 hN

end SobolevPoincare

end PaperLib.EllipticPDE
