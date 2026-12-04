/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Information-Constrained Optimal Transport and Sinkhorn Wasserstein Divergence

This module develops information-constrained (mutual-information regularized) Kantorovich optimal
transport and the Sinkhorn $p$-Wasserstein divergence on general measurable and extended
pseudometric spaces in `MeasureTheory`, built on `TauCeti.IsCoupling`, `TauCeti.transportCost`,
`TauCeti.wassersteinEDist`, and `InformationTheory.mutualInfo`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.IsInfoConstrainedCoupling`: predicate `TauCeti.IsCoupling π μ ν ∧
  InformationTheory.mutualInfo π ≤ R` characterizing couplings whose mutual information does not
  exceed a capacity bound $R \in [0, \infty]$.
* `MeasureTheory.infoConstrainedTransportCost`: infimum of $\int c \, d\pi$ over all
  information-constrained couplings $\pi$ of $\mu$ and $\nu$ with $I(\pi) \le R$.
* `MeasureTheory.sinkhornWassersteinEDist`: Sinkhorn $p$-Wasserstein divergence
  $W_{p, R}(\mu, \nu) = \inf \{ \|\mathrm{edist}\|_{L^p(\pi)} : \pi \in \Pi_R(\mu, \nu) \}$.

## Main results

* `MeasureTheory.isInfoConstrainedCoupling_zero_iff`,
  `MeasureTheory.isInfoConstrainedCoupling_prod`, `MeasureTheory.IsInfoConstrainedCoupling.swap`,
  `MeasureTheory.isInfoConstrainedCoupling_map_swap_iff`,
  `MeasureTheory.IsInfoConstrainedCoupling.map`: product-measure uniqueness at zero capacity
  ($R = 0$), universal feasibility of the independent product coupling for probability marginals,
  coordinate-swap symmetry, and two-sided data processing under measurable maps.
* `MeasureTheory.transportCost_le_infoConstrainedTransportCost`,
  `MeasureTheory.infoConstrainedTransportCost_antitone_right`,
  `MeasureTheory.infoConstrainedTransportCost_eq_transportCost_of_top`,
  `MeasureTheory.infoConstrainedTransportCost_zero_eq_lintegral_prod`,
  `MeasureTheory.infoConstrainedTransportCost_mono`,
  `MeasureTheory.infoConstrainedTransportCost_comm`: lower bound by the unconstrained Kantorovich
  cost, antitonicity in the information budget $R$, recovery of `TauCeti.transportCost` at
  $R = \infty$, evaluation as the independent product integral at $R = 0$, cost monotonicity, and
  symmetry for symmetric costs.
* `MeasureTheory.wassersteinEDist_le_sinkhornWassersteinEDist`,
  `MeasureTheory.sinkhornWassersteinEDist_antitone_right`,
  `MeasureTheory.sinkhornWassersteinEDist_eq_wassersteinEDist_of_top`,
  `MeasureTheory.sinkhornWassersteinEDist_zero_eq_eLpNorm_prod`,
  `MeasureTheory.sinkhornWassersteinEDist_self_of_mutualInfo_diagonal_le`,
  `MeasureTheory.sinkhornWassersteinEDist_dirac_self`,
  `MeasureTheory.sinkhornWassersteinEDist_self_top`,
  `MeasureTheory.sinkhornWassersteinEDist_comm`,
  `MeasureTheory.sinkhornWassersteinEDist_rpow_eq_infoConstrainedTransportCost`,
  `MeasureTheory.sinkhornWassersteinEDist_eq_infoConstrainedTransportCost_rpow`,
  `MeasureTheory.sinkhornWassersteinEDist_one_eq_infoConstrainedTransportCost`: comparison with
  `TauCeti.wassersteinEDist`, antitonicity in $R$, recovery of classical $W_p$ at $R = \infty$,
  evaluation at $R = 0$, diagonal vanishing criteria, symmetry, and the primal Kantorovich power
  identity $W_{p, R}(\mu, \nu)^p = \mathcal{T}_R(\mathrm{edist}^p; \mu, \nu)$.
* `MeasureTheory.exists_sinkhornWassersteinEDist_strict_separation`: exact evaluation and strict
  separation on $\{0, 1\} \subset \mathbb{R}$ showing $W_{2, 0}(\mu, \mu) = \sqrt{1/2} > 0 =
  W_2(\mu, \mu)$ and $W_{2, \log 2}(\mu, \mu) = 0$ for the uniform two-point law $\mu$.

## References

* M. Cuturi, *Sinkhorn Distances: Lightspeed Computation of Optimal Transport*, Adv. Neural Inf.
  Process. Syst. **26** (2013).
* G. Peyré and M. Cuturi, *Computational Optimal Transport with Applications to Data Sciences*,
  Found. Trends Mach. Learn. **11** (2019), 355–607, `doi:10.1561/2200000073`.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Progress in Nonlinear Differential Equations and Their Applications **87**,
  Birkhäuser, Cham, 2015, `doi:10.1007/978-3-319-20828-2`.

## Tags

optimal transport, Kantorovich cost, Wasserstein distance, Sinkhorn divergence, mutual information,
information-constrained coupling
-/

public section

noncomputable section

open InformationTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

section Couplings

variable {X Y X' Y' : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  {μ : Measure X} {ν : Measure Y} {R R₁ R₂ : ℝ≥0∞} {π : Measure (X × Y)}

/-- A joint measure `π` on `X × Y` is an **information-constrained coupling** of `μ` and `ν` at
mutual-information capacity bound `R : ℝ≥0∞` if `π` is a coupling of `μ` and `ν` whose mutual
information satisfies `InformationTheory.mutualInfo π ≤ R`. -/
@[expose] def IsInfoConstrainedCoupling (μ : Measure X) (ν : Measure Y) (R : ℝ≥0∞)
    (π : Measure (X × Y)) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ InformationTheory.mutualInfo π ≤ R

/-- Definitional unfolding of `IsInfoConstrainedCoupling`. -/
theorem isInfoConstrainedCoupling_def :
    IsInfoConstrainedCoupling μ ν R π ↔
      TauCeti.IsCoupling π μ ν ∧ InformationTheory.mutualInfo π ≤ R :=
  Iff.rfl

/-- Characterization of an information-constrained coupling as a coupling with mutual information
bounded by `R`. -/
@[simp, grind =]
theorem isInfoConstrainedCoupling_iff :
    IsInfoConstrainedCoupling μ ν R π ↔
      TauCeti.IsCoupling π μ ν ∧ InformationTheory.mutualInfo π ≤ R :=
  Iff.rfl

/-- An information-constrained coupling is in particular an unconstrained coupling of `μ` and
`ν`. -/
theorem IsInfoConstrainedCoupling.isCoupling (h : IsInfoConstrainedCoupling μ ν R π) :
    TauCeti.IsCoupling π μ ν :=
  h.1

/-- An information-constrained coupling at bound `R` has mutual information at most `R`. -/
theorem IsInfoConstrainedCoupling.mutualInfo_le (h : IsInfoConstrainedCoupling μ ν R π) :
    InformationTheory.mutualInfo π ≤ R :=
  h.2

/-- Increasing the mutual-information capacity bound `R₁ ≤ R₂` preserves feasibility of an
information-constrained coupling. -/
theorem IsInfoConstrainedCoupling.mono_right (hR : R₁ ≤ R₂)
    (h : IsInfoConstrainedCoupling μ ν R₁ π) :
    IsInfoConstrainedCoupling μ ν R₂ π :=
  ⟨h.1, h.2.trans hR⟩

/-- At infinite mutual-information capacity `R = ⊤`, information-constrained couplings coincide
with unconstrained couplings. -/
theorem isInfoConstrainedCoupling_top_iff :
    IsInfoConstrainedCoupling μ ν ⊤ π ↔ TauCeti.IsCoupling π μ ν := by
  simp only [IsInfoConstrainedCoupling, le_top, and_true]

/-- For probability measures `μ` and `ν`, the independent product measure `μ.prod ν` is an
information-constrained coupling at every capacity bound `R : ℝ≥0∞`. -/
theorem isInfoConstrainedCoupling_prod (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R : ℝ≥0∞) :
    IsInfoConstrainedCoupling μ ν R (μ.prod ν) :=
  ⟨TauCeti.isCoupling_prod μ ν, by simp only [InformationTheory.mutualInfo_prod, zero_le]⟩

/-- For probability measures `μ` and `ν`, a joint measure `π` is an information-constrained
coupling at zero capacity (`R = 0`) if and only if `π` equals the independent product `μ.prod ν`.
-/
theorem isInfoConstrainedCoupling_zero_iff (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (π : Measure (X × Y)) :
    IsInfoConstrainedCoupling μ ν 0 π ↔ π = μ.prod ν := by
  constructor
  · rintro ⟨hπ, hI⟩
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hzero : InformationTheory.mutualInfo π = 0 := nonpos_iff_eq_zero.mp hI
    rw [InformationTheory.mutualInfo_eq_zero_iff.mp hzero, hπ.fst_eq, hπ.snd_eq]
  · rintro rfl
    exact isInfoConstrainedCoupling_prod μ ν 0

/-- Swapping the coordinates of an information-constrained coupling of probability measures yields
an information-constrained coupling of the swapped marginals with the same capacity bound. -/
theorem IsInfoConstrainedCoupling.swap [IsProbabilityMeasure μ]
    (h : IsInfoConstrainedCoupling μ ν R π) :
    IsInfoConstrainedCoupling ν μ R (π.map Prod.swap) := by
  have : IsProbabilityMeasure π := h.1.isProbabilityMeasure
  refine ⟨h.1.swap, ?_⟩
  rw [InformationTheory.mutualInfo_swap]
  exact h.2

/-- Coordinate swap preserves information-constrained couplings of probability measures in both
directions. -/
theorem isInfoConstrainedCoupling_map_swap_iff [IsProbabilityMeasure μ] :
    IsInfoConstrainedCoupling ν μ R (π.map Prod.swap) ↔ IsInfoConstrainedCoupling μ ν R π := by
  refine ⟨fun h ↦ ?_, IsInfoConstrainedCoupling.swap⟩
  have hπ : TauCeti.IsCoupling π μ ν := TauCeti.isCoupling_map_swap_iff.mp h.1
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have hswap := h.swap
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hswap

/-- Pushing forward an information-constrained coupling of probability measures along measurable
maps `f : X → X'` and `g : Y → Y'` yields an information-constrained coupling of `μ.map f` and
`ν.map g` at the same capacity bound by data processing for mutual information. -/
theorem IsInfoConstrainedCoupling.map [IsProbabilityMeasure μ]
    (h : IsInfoConstrainedCoupling μ ν R π) {f : X → X'} {g : Y → Y'}
    (hf : Measurable f) (hg : Measurable g) :
    IsInfoConstrainedCoupling (μ.map f) (ν.map g) R (π.map (Prod.map f g)) := by
  have : IsProbabilityMeasure π := h.1.isProbabilityMeasure
  exact ⟨h.1.map hf hg, (InformationTheory.mutualInfo_map_prodMap_le π hf hg).trans h.2⟩

private lemma iInf_isInfoConstrainedCoupling_comm {X : Type*} [MeasurableSpace X]
    (F : Measure (X × X) → ℝ≥0∞)
    (hswap : ∀ π : Measure (X × X), IsProbabilityMeasure π → F (π.map Prod.swap) ≤ F π)
    (μ ν : Measure X) [IsProbabilityMeasure μ] (R : ℝ≥0∞) :
    (⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling μ ν R π), F π) =
      ⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling ν μ R π), F π := by
  have key : ∀ (μ ν : Measure X) [IsProbabilityMeasure μ],
      (⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling ν μ R π), F π) ≤
        ⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling μ ν R π), F π := by
    intro μ ν _
    refine le_iInf₂ fun π hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
    exact (iInf₂_le (π.map Prod.swap) hπ.swap).trans (hswap π ‹_›)
  by_cases htop : (⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling μ ν R π), F π) = ⊤
  · have htop' :
        (⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling ν μ R π), F π) = ⊤ := by
      rw [eq_top_iff]
      refine le_iInf₂ fun σ hσ ↦ ?_
      have : IsProbabilityMeasure ν := hσ.isCoupling.swap.isProbabilityMeasure_right
      exact (htop ▸ key ν μ).trans (iInf₂_le σ hσ)
    rw [htop, htop']
  · have hlt : ∃ π, IsInfoConstrainedCoupling μ ν R π ∧ F π < ⊤ := by
      simpa only [iInf_lt_iff, exists_prop] using Ne.lt_top htop
    obtain ⟨π, hπ, -⟩ := hlt
    have : IsProbabilityMeasure ν := hπ.isCoupling.isProbabilityMeasure_right
    exact le_antisymm (key ν μ) (key μ ν)

end Couplings

section TransportCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c c' : X × Y → ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
  {R : ℝ≥0∞} {a : ℝ≥0∞}

/-- The **information-constrained Kantorovich optimal transport cost** between `μ` and `ν` for
ground cost `c : X × Y → ℝ≥0∞` under mutual-information capacity bound `R : ℝ≥0∞`: the infimum of
`∫⁻ z, c z ∂π` over all couplings `π` of `μ` and `ν` satisfying `mutualInfo π ≤ R`. -/
@[expose] def infoConstrainedTransportCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y)
    (R : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : IsInfoConstrainedCoupling μ ν R π), ∫⁻ z, c z ∂π

/-- Definitional unfolding of `infoConstrainedTransportCost`. -/
theorem infoConstrainedTransportCost_def :
    infoConstrainedTransportCost c μ ν R =
      ⨅ (π : Measure (X × Y)) (_ : IsInfoConstrainedCoupling μ ν R π), ∫⁻ z, c z ∂π :=
  rfl

/-- Every information-constrained coupling bounds the information-constrained transport cost from
above. -/
theorem infoConstrainedTransportCost_le (hπ : IsInfoConstrainedCoupling μ ν R π)
    (c : X × Y → ℝ≥0∞) :
    infoConstrainedTransportCost c μ ν R ≤ ∫⁻ z, c z ∂π :=
  iInf₂_le π hπ

/-- A lower bound valid on every information-constrained coupling bounds the information-constrained
transport cost from below. -/
theorem le_infoConstrainedTransportCost
    (h : ∀ π, IsInfoConstrainedCoupling μ ν R π → a ≤ ∫⁻ z, c z ∂π) :
    a ≤ infoConstrainedTransportCost c μ ν R :=
  le_iInf₂ h

/-- The information-constrained transport cost is strictly below a threshold `a` if and only if
some information-constrained coupling achieves transport integral strictly below `a`. -/
theorem infoConstrainedTransportCost_lt_iff :
    infoConstrainedTransportCost c μ ν R < a ↔
      ∃ π, IsInfoConstrainedCoupling μ ν R π ∧ ∫⁻ z, c z ∂π < a := by
  simp only [infoConstrainedTransportCost, iInf_lt_iff, exists_prop]

/-- The unconstrained Kantorovich transport cost is at most the information-constrained transport
cost at any capacity bound `R`. -/
theorem transportCost_le_infoConstrainedTransportCost (c : X × Y → ℝ≥0∞) (μ : Measure X)
    (ν : Measure Y) (R : ℝ≥0∞) :
    TauCeti.transportCost c μ ν ≤ infoConstrainedTransportCost c μ ν R :=
  le_infoConstrainedTransportCost fun _ hπ ↦ TauCeti.transportCost_le_lintegral hπ.isCoupling c

/-- The information-constrained transport cost is antitone (non-increasing) in the
mutual-information capacity bound `R`. -/
theorem infoConstrainedTransportCost_antitone_right (c : X × Y → ℝ≥0∞) (μ : Measure X)
    (ν : Measure Y) :
    Antitone (infoConstrainedTransportCost c μ ν) :=
  fun _ _ hR ↦ le_infoConstrainedTransportCost fun _ hπ ↦
    infoConstrainedTransportCost_le (hπ.mono_right hR) c

/-- At infinite mutual-information capacity `R = ⊤`, the information-constrained transport cost
coincides with the classical Kantorovich transport cost `TauCeti.transportCost`. -/
@[simp]
theorem infoConstrainedTransportCost_eq_transportCost_of_top (c : X × Y → ℝ≥0∞) (μ : Measure X)
    (ν : Measure Y) :
    infoConstrainedTransportCost c μ ν ⊤ = TauCeti.transportCost c μ ν := by
  simp only [infoConstrainedTransportCost_def, TauCeti.transportCost_def,
    isInfoConstrainedCoupling_top_iff]

/-- At zero mutual-information capacity `R = 0`, the information-constrained transport cost
between probability measures `μ` and `ν` equals the expected cost under the independent product
measure `μ.prod ν`. -/
@[simp]
theorem infoConstrainedTransportCost_zero_eq_lintegral_prod (c : X × Y → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    infoConstrainedTransportCost c μ ν 0 = ∫⁻ z, c z ∂(μ.prod ν) := by
  refine le_antisymm
    (infoConstrainedTransportCost_le (isInfoConstrainedCoupling_prod μ ν 0) c)
    (le_infoConstrainedTransportCost fun π hπ ↦ ?_)
  rw [(isInfoConstrainedCoupling_zero_iff μ ν π).mp hπ]

/-- The information-constrained transport cost is monotone in the cost function `c`. -/
@[gcongr]
theorem infoConstrainedTransportCost_mono (h : c ≤ c') :
    infoConstrainedTransportCost c μ ν R ≤ infoConstrainedTransportCost c' μ ν R :=
  iInf₂_mono fun _ _ ↦ lintegral_mono h

/-- A symmetric cost function yields a symmetric information-constrained transport cost for
probability measures. -/
theorem infoConstrainedTransportCost_comm {c : X × X → ℝ≥0∞}
    (hsymm : ∀ x y, c (x, y) = c (y, x)) (μ ν : Measure X) [IsProbabilityMeasure μ]
    (R : ℝ≥0∞) :
    infoConstrainedTransportCost c μ ν R = infoConstrainedTransportCost c ν μ R := by
  refine iInf_isInfoConstrainedCoupling_comm (fun π ↦ ∫⁻ z, c z ∂π) (fun π _ ↦ ?_) μ ν R
  change ∫⁻ z, c z ∂(π.map MeasurableEquiv.prodComm) ≤ _
  rw [lintegral_map_equiv c MeasurableEquiv.prodComm]
  exact le_of_eq (lintegral_congr fun z ↦ hsymm z.2 z.1)

end TransportCost

section SinkhornWasserstein

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
  {p : ℝ≥0∞} {π : Measure (X × X)} {μ ν : Measure X} {R : ℝ≥0∞} {a : ℝ≥0∞}

/-- The **Sinkhorn $p$-Wasserstein divergence** (information-constrained $p$-Wasserstein distance)
between `μ` and `ν` at mutual-information capacity bound `R : ℝ≥0∞`: the infimum of the
$L^p(\pi)$ seminorm of `fun z : X × X ↦ edist z.1 z.2` over all couplings `π` of `μ` and `ν`
satisfying `mutualInfo π ≤ R`. -/
@[expose] def sinkhornWassersteinEDist (p : ℝ≥0∞) (μ ν : Measure X) (R : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling μ ν R π),
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π

/-- Definitional unfolding of `sinkhornWassersteinEDist`. -/
theorem sinkhornWassersteinEDist_def :
    sinkhornWassersteinEDist p μ ν R =
      ⨅ (π : Measure (X × X)) (_ : IsInfoConstrainedCoupling μ ν R π),
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
  rfl

/-- Every information-constrained coupling bounds the Sinkhorn $p$-Wasserstein divergence from
above. -/
theorem sinkhornWassersteinEDist_le (hπ : IsInfoConstrainedCoupling μ ν R π) (p : ℝ≥0∞) :
    sinkhornWassersteinEDist p μ ν R ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
  iInf₂_le π hπ

/-- A lower bound valid on every information-constrained coupling bounds the Sinkhorn
$p$-Wasserstein divergence from below. -/
theorem le_sinkhornWassersteinEDist
    (h : ∀ π, IsInfoConstrainedCoupling μ ν R π → a ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π) :
    a ≤ sinkhornWassersteinEDist p μ ν R :=
  le_iInf₂ h

/-- The Sinkhorn $p$-Wasserstein divergence is strictly below a threshold `a` if and only if some
information-constrained coupling achieves $L^p$ displacement seminorm strictly below `a`. -/
theorem sinkhornWassersteinEDist_lt_iff :
    sinkhornWassersteinEDist p μ ν R < a ↔
      ∃ π, IsInfoConstrainedCoupling μ ν R π ∧ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π < a := by
  simp only [sinkhornWassersteinEDist, iInf_lt_iff, exists_prop]

/-- The classical $p$-Wasserstein distance `TauCeti.wassersteinEDist` is at most the Sinkhorn
$p$-Wasserstein divergence at any capacity bound `R`. -/
theorem wassersteinEDist_le_sinkhornWassersteinEDist (p : ℝ≥0∞) (μ ν : Measure X) (R : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ ν ≤ sinkhornWassersteinEDist p μ ν R :=
  le_sinkhornWassersteinEDist fun _ hπ ↦ TauCeti.wassersteinEDist_le hπ.isCoupling p

/-- The Sinkhorn $p$-Wasserstein divergence is antitone (non-increasing) in the mutual-information
capacity bound `R`. -/
theorem sinkhornWassersteinEDist_antitone_right (p : ℝ≥0∞) (μ ν : Measure X) :
    Antitone (sinkhornWassersteinEDist p μ ν) :=
  fun _ _ hR ↦ le_sinkhornWassersteinEDist fun _ hπ ↦
    sinkhornWassersteinEDist_le (hπ.mono_right hR) p

/-- At infinite mutual-information capacity `R = ⊤`, the Sinkhorn $p$-Wasserstein divergence
coincides with the classical $p$-Wasserstein distance `TauCeti.wassersteinEDist`. -/
@[simp]
theorem sinkhornWassersteinEDist_eq_wassersteinEDist_of_top (p : ℝ≥0∞) (μ ν : Measure X) :
    sinkhornWassersteinEDist p μ ν ⊤ = TauCeti.wassersteinEDist p μ ν :=
  le_antisymm
    (TauCeti.le_wassersteinEDist fun _ hπ ↦
      sinkhornWassersteinEDist_le (isInfoConstrainedCoupling_top_iff.mpr hπ) p)
    (wassersteinEDist_le_sinkhornWassersteinEDist p μ ν ⊤)

/-- At zero mutual-information capacity `R = 0`, the Sinkhorn $p$-Wasserstein divergence between
probability measures `μ` and `ν` equals the $L^p(\mu \otimes \nu)$ seminorm of the ground
extended distance. -/
@[simp]
theorem sinkhornWassersteinEDist_zero_eq_eLpNorm_prod (p : ℝ≥0∞) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sinkhornWassersteinEDist p μ ν 0 =
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (μ.prod ν) := by
  refine le_antisymm
    (sinkhornWassersteinEDist_le (isInfoConstrainedCoupling_prod μ ν 0) p)
    (le_sinkhornWassersteinEDist fun π hπ ↦ ?_)
  rw [(isInfoConstrainedCoupling_zero_iff μ ν π).mp hπ]

private lemma eLpNorm_edist_diagonalCoupling [MeasurableEq X] (p : ℝ≥0∞) (μ : Measure X) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p μ.diagonalCoupling = 0 := by
  refine eLpNorm_eq_zero_of_ae_zero ?_
  have hdiag : (fun z : X × X ↦ z.1) =ᵐ[μ.diagonalCoupling] fun z ↦ z.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact (Measure.diagonalCoupling_apply μ
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).trans (by simp)
  filter_upwards [hdiag] with z hz
  simp [hz]

/-- When the diagonal coupling `μ.diagonalCoupling` has mutual information at most `R` and the
diagonal is measurable, the Sinkhorn $p$-Wasserstein divergence from `μ` to itself vanishes. -/
theorem sinkhornWassersteinEDist_self_of_mutualInfo_diagonal_le [MeasurableEq X] (p : ℝ≥0∞)
    {μ : Measure X} {R : ℝ≥0∞} (hR : InformationTheory.mutualInfo μ.diagonalCoupling ≤ R) :
    sinkhornWassersteinEDist p μ μ R = 0 := by
  have hdiag : IsInfoConstrainedCoupling μ μ R μ.diagonalCoupling :=
    ⟨μ.isCoupling_diagonalCoupling, hR⟩
  exact nonpos_iff_eq_zero.mp
    ((sinkhornWassersteinEDist_le hdiag p).trans_eq (eLpNorm_edist_diagonalCoupling p μ))

/-- The Sinkhorn $p$-Wasserstein divergence from a Dirac mass `Measure.dirac x` to itself vanishes
at every capacity bound `R : ℝ≥0∞`. -/
@[simp]
theorem sinkhornWassersteinEDist_dirac_self [MeasurableEq X] (p : ℝ≥0∞) (x : X) (R : ℝ≥0∞) :
    sinkhornWassersteinEDist p (Measure.dirac x) (Measure.dirac x) R = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hprod : IsInfoConstrainedCoupling (Measure.dirac x) (Measure.dirac x) R
      ((Measure.dirac x).prod (Measure.dirac x)) :=
    isInfoConstrainedCoupling_prod (Measure.dirac x) (Measure.dirac x) R
  calc sinkhornWassersteinEDist p (Measure.dirac x) (Measure.dirac x) R
      ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p ((Measure.dirac x).prod (Measure.dirac x)) :=
        sinkhornWassersteinEDist_le hprod p
    _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (Measure.dirac (x, x)) := by
        rw [Measure.dirac_prod_dirac]
    _ = 0 := by
        refine eLpNorm_eq_zero_of_ae_zero ?_
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {z : X × X | ¬edist z.1 z.2 = 0} ⊆ ({(x, x)} : Set (X × X))ᶜ := by
          rintro ⟨a, b⟩ hab hmem
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact hab (edist_self _)
        exact measure_mono_null hsub (by simp)

/-- At infinite capacity `R = ⊤`, the Sinkhorn $p$-Wasserstein divergence from any measure with
measurable diagonal to itself vanishes. -/
theorem sinkhornWassersteinEDist_self_top [MeasurableEq X] (p : ℝ≥0∞) (μ : Measure X) :
    sinkhornWassersteinEDist p μ μ ⊤ = 0 := by
  simp only [sinkhornWassersteinEDist_eq_wassersteinEDist_of_top, TauCeti.wassersteinEDist_self]

/-- Symmetry of the Sinkhorn $p$-Wasserstein divergence for a jointly measurable ground extended
distance and probability marginals. -/
theorem sinkhornWassersteinEDist_comm (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν : Measure X) [IsProbabilityMeasure μ] (R : ℝ≥0∞) :
    sinkhornWassersteinEDist p μ ν R = sinkhornWassersteinEDist p ν μ R := by
  refine iInf_isInfoConstrainedCoupling_comm
    (fun π ↦ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π) (fun π _ ↦ ?_) μ ν R
  rw [eLpNorm_map_measure hd.aestronglyMeasurable measurable_swap.aemeasurable]
  exact le_of_eq (eLpNorm_congr_ae (.of_forall fun z ↦ edist_comm z.2 z.1))

private lemma eLpNorm_edist_rpow_eq_lintegral
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (π : Measure (X × X)) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal =
      ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π :=
  TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hd.aemeasurable

/-- For a finite nonzero exponent `p`, every information-constrained coupling bounds the `p`-th
power of the Sinkhorn $p$-Wasserstein divergence by its transport integral of `edist ^ p`. -/
theorem sinkhornWassersteinEDist_rpow_le_lintegral
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} {R : ℝ≥0∞} {π : Measure (X × X)}
    (hπ : IsInfoConstrainedCoupling μ ν R π) :
    sinkhornWassersteinEDist p μ ν R ^ p.toReal ≤ ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π := by
  rw [← eLpNorm_edist_rpow_eq_lintegral hd hp0 hp π]
  exact ENNReal.rpow_le_rpow (sinkhornWassersteinEDist_le hπ p) ENNReal.toReal_nonneg

/-- **Primal Kantorovich bridge for Sinkhorn Wasserstein distance.** For a finite nonzero exponent
`p`, the `p`-th power of the Sinkhorn $p$-Wasserstein divergence equals the information-constrained
transport cost of `edist ^ p`. -/
theorem sinkhornWassersteinEDist_rpow_eq_infoConstrainedTransportCost
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) (R : ℝ≥0∞) :
    sinkhornWassersteinEDist p μ ν R ^ p.toReal =
      infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν R := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have key (π : Measure (X × X)) := eLpNorm_edist_rpow_eq_lintegral hd hp0 hp π
  -- Step 1: Bound the `p`-th power from above by every feasible coupling's `edist ^ p` integral.
  refine le_antisymm (le_infoConstrainedTransportCost fun π hπ ↦ ?_) ?_
  · rw [← key π]
    exact ENNReal.rpow_le_rpow (sinkhornWassersteinEDist_le hπ p) hr.le
  -- Step 2: Bound the `1 / p`-th power of the transport cost below by `sinkhornWassersteinEDist`.
  · have hle : infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν R ^
        (1 / p.toReal) ≤ sinkhornWassersteinEDist p μ ν R := by
      refine le_sinkhornWassersteinEDist fun π hπ ↦ ?_
      calc infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν R ^
              (1 / p.toReal)
          ≤ (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal) ^ (1 / p.toReal) := by
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            rw [key π]
            exact infoConstrainedTransportCost_le hπ _
        _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    calc infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν R
        = (infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν R ^
            (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      _ ≤ sinkhornWassersteinEDist p μ ν R ^ p.toReal := ENNReal.rpow_le_rpow hle hr.le

/-- Root form of `MeasureTheory.sinkhornWassersteinEDist_rpow_eq_infoConstrainedTransportCost`. -/
theorem sinkhornWassersteinEDist_eq_infoConstrainedTransportCost_rpow
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) (R : ℝ≥0∞) :
    sinkhornWassersteinEDist p μ ν R =
      infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν R ^
        (1 / p.toReal) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← sinkhornWassersteinEDist_rpow_eq_infoConstrainedTransportCost hd hp0 hp, ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- At exponent `1`, the Sinkhorn $1$-Wasserstein divergence equals the information-constrained
transport cost of the ground extended distance itself. -/
theorem sinkhornWassersteinEDist_one_eq_infoConstrainedTransportCost
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X) (R : ℝ≥0∞) :
    sinkhornWassersteinEDist 1 μ ν R =
      infoConstrainedTransportCost (fun z : X × X ↦ edist z.1 z.2) μ ν R := by
  simpa using
    sinkhornWassersteinEDist_eq_infoConstrainedTransportCost_rpow (X := X) hd one_ne_zero
      ENNReal.one_ne_top μ ν R

end SinkhornWasserstein

section Witnesses

private def twoPointEmbed : Bool → ℝ := fun b ↦ cond b 1 0

private lemma measurable_twoPointEmbed : Measurable twoPointEmbed := measurable_of_finite _

private noncomputable def uniformTwoPointMeasure : Measure ℝ :=
  InformationTheory.uniformBoolMeasure.map twoPointEmbed

private instance instIsProbabilityMeasureUniformTwoPointMeasure :
    IsProbabilityMeasure uniformTwoPointMeasure :=
  ⟨by rw [uniformTwoPointMeasure, Measure.map_apply measurable_twoPointEmbed MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma uniformTwoPointMeasure_eq :
    uniformTwoPointMeasure =
      (2⁻¹ : ℝ≥0) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0) • Measure.dirac (1 : ℝ) := by
  rw [uniformTwoPointMeasure, InformationTheory.uniformBoolMeasure_def,
    Measure.map_add _ _ measurable_twoPointEmbed,
    Measure.map_smul, Measure.map_smul,
    Measure.map_dirac (f := twoPointEmbed) false,
    Measure.map_dirac (f := twoPointEmbed) true]
  · simp [twoPointEmbed]
  · exact measurable_twoPointEmbed.aemeasurable
  · exact measurable_twoPointEmbed.aemeasurable

private lemma uniformTwoPointMeasure_prod_singleton (z : ℝ × ℝ) :
    (uniformTwoPointMeasure.prod uniformTwoPointMeasure) {z} =
      (if z.1 = 0 ∨ z.1 = 1 then (2 : ℝ≥0∞)⁻¹ else 0) *
        (if z.2 = 0 ∨ z.2 = 1 then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have h1 : ∀ x : ℝ, uniformTwoPointMeasure {x} =
      if x = 0 ∨ x = 1 then (2 : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
    rw [uniformTwoPointMeasure_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply,
      Set.mem_singleton_iff]
    by_cases hx0 : x = 0
    · subst hx0
      norm_num [ENNReal.coe_inv]
    · by_cases hx1 : x = 1
      · subst hx1
        norm_num [ENNReal.coe_inv]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hx0, hx1⟩),
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hx0),
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hx1)]
        norm_num
  rw [h1 z.1, h1 z.2]

private lemma mutualInfo_diagonalCoupling_uniformTwoPointMeasure_le :
    InformationTheory.mutualInfo uniformTwoPointMeasure.diagonalCoupling ≤
      ENNReal.ofReal (Real.log 2) := by
  have heq : uniformTwoPointMeasure.diagonalCoupling =
      InformationTheory.diagonalBoolMeasure.map (Prod.map twoPointEmbed twoPointEmbed) := by
    ext s hs
    have h1 : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
    have h2 : Measurable (fun b : Bool ↦ (b, b)) := measurable_id.prodMk measurable_id
    have h3 : Measurable (Prod.map twoPointEmbed twoPointEmbed) :=
      measurable_twoPointEmbed.prodMap measurable_twoPointEmbed
    rw [Measure.diagonalCoupling_apply uniformTwoPointMeasure hs, uniformTwoPointMeasure,
      InformationTheory.diagonalBoolMeasure_def,
      Measure.map_apply h3 hs,
      Measure.map_apply h2 (h3 hs)]
    exact Measure.map_apply measurable_twoPointEmbed (h1 hs)
  rw [heq, ← InformationTheory.mutualInfo_diagonalBoolMeasure]
  exact InformationTheory.mutualInfo_map_prodMap_le InformationTheory.diagonalBoolMeasure
    measurable_twoPointEmbed measurable_twoPointEmbed

private lemma sinkhornWassersteinEDist_twoPoint_zero :
    sinkhornWassersteinEDist 2 uniformTwoPointMeasure uniformTwoPointMeasure 0 =
      ENNReal.ofReal (Real.sqrt (1 / 2)) := by
  -- Step 1: Collapse `R = 0` to the `L^2` displacement norm under the product measure.
  rw [sinkhornWassersteinEDist_zero_eq_eLpNorm_prod]
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  -- Step 2: Evaluate the second moment `∫⁻ edist(x, y)^2 = 1/2` via finite support `{0, 1}²`.
  let S : Finset (ℝ × ℝ) := {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1}
  have hp : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2
      (uniformTwoPointMeasure.prod uniformTwoPointMeasure) ^ (2 : ℝ) =
      ENNReal.ofReal (1 / 2) := by
    rw [← h2_toReal, eLpNorm_edist_rpow_eq_lintegral measurable_edist h2_ne_zero h2_ne_top,
      h2_toReal]
    have hsupp : ∀ᵐ z ∂(uniformTwoPointMeasure.prod uniformTwoPointMeasure),
        z ∈ (S : Set (ℝ × ℝ)) := by
      rw [ae_iff]
      have hsub : {z : ℝ × ℝ | z ∉ (S : Set (ℝ × ℝ))} ⊆
          ({(0 : ℝ), 1}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ), 1}ᶜ) := by
        rintro ⟨x, y⟩ hxy
        simp only [S, Finset.coe_product, Finset.coe_insert, Finset.coe_singleton, Set.mem_prod,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_and_or, Set.mem_union, Set.mem_compl_iff,
          Set.mem_univ, and_true, true_and] at hxy ⊢
        exact hxy
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, uniformTwoPointMeasure_eq]
        simp
      · rw [Measure.prod_prod, uniformTwoPointMeasure_eq]
        simp
    have hzero : ∫⁻ x in (S : Set (ℝ × ℝ))ᶜ, edist x.1 x.2 ^ (2 : ℝ)
        ∂(uniformTwoPointMeasure.prod uniformTwoPointMeasure) = 0 :=
      setLIntegral_measure_zero _ _ (ae_iff.mp hsupp)
    rw [← lintegral_add_compl (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) S.measurableSet,
      hzero, add_zero, lintegral_finset]
    simp only [S, Finset.sum_product, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, uniformTwoPointMeasure_prod_singleton,
      edist_self, ENNReal.zero_rpow_of_pos zero_lt_two, true_or, or_true, ↓reduceIte]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  -- Step 3: Take square roots to obtain `√(1 / 2)`.
  have hpow : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2
      (uniformTwoPointMeasure.prod uniformTwoPointMeasure) =
      (ENNReal.ofReal (1 / 2)) ^ (1 / 2 : ℝ) := by
    calc eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2
          (uniformTwoPointMeasure.prod uniformTwoPointMeasure)
        = (eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2
            (uniformTwoPointMeasure.prod uniformTwoPointMeasure) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
      _ = (ENNReal.ofReal (1 / 2)) ^ (1 / 2 : ℝ) := by rw [hp]
  rw [hpow, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos (by norm_num)]

private lemma sinkhornWassersteinEDist_twoPoint_log_two :
    sinkhornWassersteinEDist 2 uniformTwoPointMeasure uniformTwoPointMeasure
      (ENNReal.ofReal (Real.log 2)) = 0 :=
  sinkhornWassersteinEDist_self_of_mutualInfo_diagonal_le 2
    mutualInfo_diagonalCoupling_uniformTwoPointMeasure_le

/-- Non-vacuity and strict separation witness on `ℝ`: for the uniform two-point probability law
$\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, the classical $2$-Wasserstein distance to itself
vanishes (`0`), whereas the zero-capacity Sinkhorn $2$-Wasserstein divergence to itself is strictly
positive and finite ($\sqrt{1/2}$), and collapses to `0` at capacity $\log 2$. -/
theorem exists_sinkhornWassersteinEDist_strict_separation :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      TauCeti.wassersteinEDist 2 μ μ = 0 ∧
      0 < sinkhornWassersteinEDist 2 μ μ 0 ∧
      sinkhornWassersteinEDist 2 μ μ 0 < ⊤ ∧
      sinkhornWassersteinEDist 2 μ μ (ENNReal.ofReal (Real.log 2)) = 0 := by
  refine ⟨uniformTwoPointMeasure, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact TauCeti.wassersteinEDist_self 2 uniformTwoPointMeasure
  · rw [sinkhornWassersteinEDist_twoPoint_zero, ENNReal.ofReal_pos]
    exact Real.sqrt_pos.mpr (by norm_num)
  · rw [sinkhornWassersteinEDist_twoPoint_zero]
    exact ENNReal.ofReal_lt_top
  · exact sinkhornWassersteinEDist_twoPoint_log_two

end Witnesses

end MeasureTheory
