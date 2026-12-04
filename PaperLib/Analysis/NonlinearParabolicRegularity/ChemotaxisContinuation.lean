module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannComparison
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.PDE.Chemotaxis.DomainComponents
import PaperLib.Analysis.PDE.Chemotaxis.MaximalContinuation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Quasilinear Parabolic Chemotaxis Local Well-Posedness and Maximal Continuation

This module formalizes the Horstmann–Winkler (2005, Theorem 3.1) and Amann (1993, Theorems 14.4
and 14.6) local-in-time classical well-posedness, uniqueness, chemical positivity lower bound, and
maximal `L^∞(Ω) × W^{1,q}(Ω)` (`q > n`) blow-up alternative for coupled parabolic chemotaxis
systems under homogeneous Neumann boundary conditions on smooth bounded Euclidean domains
`Ω ⊆ ℝⁿ` (`n ≥ 2`), directly over canonical weak first-order Sobolev spaces (`TauCeti.W1p` /
`TauCeti.HasWeakFDerivOn`).

## Main declarations

* Weak `W^{1,p}(Ω)` membership and extended norm on Euclidean domains:
  `TauCeti.PDE.MemSobolevW1p`, `TauCeti.PDE.memSobolevW1p_iff`,
  `TauCeti.PDE.memSobolevW1p_iff_exists_w1p`, `TauCeti.PDE.memSobolevW1p_of_contDiffOn`,
  `TauCeti.PDE.memSobolevW1p_const`, `TauCeti.PDE.sobolevW1pENorm`,
  `TauCeti.PDE.sobolevW1pENorm_lt_top_iff`, `TauCeti.PDE.sobolevW1pENorm_eq_of_hasWeakFDerivOn`,
  `TauCeti.PDE.sobolevW1pENorm_eq_of_w1p`, `TauCeti.PDE.sobolevW1pENorm_eq_of_contDiffOn`,
  `TauCeti.PDE.eLpNorm_le_sobolevW1pENorm`,
  `TauCeti.PDE.exists_continuousOn_closure_ae_eq_of_memSobolevW1p`.
* Classical chemotaxis solutions and blow-up norm:
  `TauCeti.PDE.IsClassicalChemotaxisSolution`, `TauCeti.PDE.isClassicalChemotaxisSolution_iff`,
  `TauCeti.PDE.IsClassicalChemotaxisSolution.mono`,
  `TauCeti.PDE.isClassicalChemotaxisSolution_of_forall_lt`,
  `TauCeti.PDE.chemotaxisBlowupNorm`, `TauCeti.PDE.chemotaxisBlowupNorm_def`,
  `TauCeti.PDE.eLpNorm_u_le_chemotaxisBlowupNorm`,
  `TauCeti.PDE.sobolevW1pENorm_v_le_chemotaxisBlowupNorm`.
* Main well-posedness theorem and corollaries:
  `TauCeti.PDE.horstmannWinkler_chemotaxis_local_wellposedness`,
  `TauCeti.PDE.horstmannWinkler_singularSensitivity_local_wellposedness`,
  `TauCeti.PDE.horstmannWinkler_global_of_finite_horizon_blowupNorm_bound`.
* Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples:
  `TauCeti.PDE.exists_global_classicalChemotaxisSolution_homogeneous`,
  `TauCeti.PDE.exists_memSobolevW1p_not_differentiableOn_ball`,
  `TauCeti.PDE.not_exists_classicalChemotaxisSolution_of_v₀_zero`,
  `TauCeti.PDE.not_exists_classicalChemotaxisSolution_of_negative_sink`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

/-! ### Weak `W^{1,p}(Ω)` membership, extended norm, and Morrey trace on Euclidean domains -/

section WeakSobolevW1p

variable {n : ℕ}

/-- Weak first-order Sobolev membership `f ∈ W^{1,p}(Ω)` (`1 ≤ p ≤ ∞`) on a subset
`Ω ⊆ EuclideanSpace ℝ (Fin n)`: `f ∈ L^p(Ω)` admits a vector-valued weak gradient `g ∈ L^p(Ω)`
satisfying `TauCeti.HasWeakFDerivOn` on `interior Ω`. -/
def MemSobolevW1p (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp g p (volume.restrict Ω) ∧
      TauCeti.HasWeakFDerivOn volume ⟨interior Ω, isOpen_interior⟩ f
        (fun x ↦ innerSL ℝ (g x))

/-- Definitional unfolding of `MemSobolevW1p`. -/
@[simp, grind =]
theorem memSobolevW1p_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSobolevW1p Ω p f ↔
      1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          MemLp g p (volume.restrict Ω) ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior Ω, isOpen_interior⟩ f
            (fun x ↦ innerSL ℝ (g x)) := by
  rw [MemSobolevW1p]

/-- Extended weak `W^{1,p}(Ω)` norm `‖f‖_{L^p(Ω)} + ‖∇_w f‖_{L^p(Ω)}` in `ℝ≥0∞`, taking the value
`⊤` outside `MemSobolevW1p Ω p f`. On open `Ω`, uniqueness of weak derivatives ensures the value is
independent of the chosen weak-gradient representative. -/
def sobolevW1pENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (MemSobolevW1p Ω p f) (Classical.propDecidable _)
    (fun h ↦ eLpNorm f p (volume.restrict Ω) + eLpNorm h.2.2.choose p (volume.restrict Ω))
    (fun _ ↦ ⊤)

/-- Outside `MemSobolevW1p Ω p f`, `sobolevW1pENorm Ω p f = ⊤`. -/
theorem sobolevW1pENorm_of_not_memSobolevW1p {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : ¬ MemSobolevW1p Ω p f) :
    sobolevW1pENorm Ω p f = ⊤ := by
  unfold sobolevW1pENorm
  split_ifs
  rfl

/-- `sobolevW1pENorm Ω p f` is finite if and only if `MemSobolevW1p Ω p f`. -/
@[simp]
theorem sobolevW1pENorm_lt_top_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    sobolevW1pENorm Ω p f < ⊤ ↔ MemSobolevW1p Ω p f := by
  constructor
  · intro hlt
    by_contra hnot
    rw [sobolevW1pENorm_of_not_memSobolevW1p hnot] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hmem
    unfold sobolevW1pENorm
    split_ifs
    exact ENNReal.add_lt_top.mpr ⟨hmem.2.1.eLpNorm_lt_top, hmem.2.2.choose_spec.1.eLpNorm_lt_top⟩

/-- The `L^p(Ω)` norm is bounded above by `sobolevW1pENorm Ω p f`. -/
theorem eLpNorm_le_sobolevW1pENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eLpNorm f p (volume.restrict Ω) ≤ sobolevW1pENorm Ω p f := by
  unfold sobolevW1pENorm
  split_ifs with h
  · exact le_self_add
  · exact le_top

private lemma hasWeakFDerivOn_open_iff_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D ↔
      TauCeti.HasWeakFDerivOn volume ⟨interior Ω, isOpen_interior⟩ f D := by
  have heq : (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin n))) = ⟨interior Ω, isOpen_interior⟩ :=
    Opens.ext hΩ.interior_eq.symm
  rw [heq]

/-- On an open set `Ω`, `MemSobolevW1p Ω p f` is equivalent to `f` being a.e.-represented on `Ω`
by a genuine element of `TauCeti.W1p volume ⟨Ω, hΩ⟩ p`. -/
theorem memSobolevW1p_iff_exists_w1p {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSobolevW1p Ω p f ↔
      ∃ V : TauCeti.W1p volume ⟨Ω, hΩ⟩ p,
        (TauCeti.W1p.value V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f := by
  constructor
  · rintro ⟨_, hf, g, hg, hweak⟩
    have hweak' : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f (fun x ↦ innerSL ℝ (g x)) :=
      (hasWeakFDerivOn_open_iff_interior hΩ).mpr hweak
    have hD : MemLp (fun x ↦ innerSL ℝ (g x)) p (volume.restrict (⟨Ω, hΩ⟩ : Opens _)) := by
      refine hg.of_le ((innerSL ℝ).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [innerSL_apply_norm]
    obtain ⟨V, hV_val, _⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf hD hweak'
    exact ⟨V, hV_val⟩
  · rintro ⟨V, hV⟩
    refine ⟨Fact.out, (Lp.memLp (TauCeti.W1p.value V)).ae_eq hV,
      TauCeti.W1p.gradient V, Lp.memLp (TauCeti.W1p.gradient V), ?_⟩
    exact (hasWeakFDerivOn_open_iff_interior hΩ).mp ((TauCeti.W1p.hasWeakFDerivOn V).congr_ae hV)

/-- On an open set `Ω`, any weak gradient `g ∈ L^p(Ω)` of `f ∈ L^p(Ω)` computes
`sobolevW1pENorm Ω p f = ‖f‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)}`. -/
theorem sobolevW1pENorm_eq_of_hasWeakFDerivOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f (fun x ↦ innerSL ℝ (g x))) :
    sobolevW1pENorm Ω p f =
      eLpNorm f p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω) := by
  have hmem : MemSobolevW1p Ω p f :=
    ⟨hp, hf, g, hg, (hasWeakFDerivOn_open_iff_interior hΩ).mp hweak⟩
  unfold sobolevW1pENorm
  split_ifs
  congr 1
  have hweak_ch : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f
      (fun x ↦ innerSL ℝ (hmem.2.2.choose x)) :=
    (hasWeakFDerivOn_open_iff_interior hΩ).mpr hmem.2.2.choose_spec.2
  refine eLpNorm_congr_ae ?_
  filter_upwards [hweak_ch.ae_eq hweak] with x hx
  exact innerSL_inj.mp hx

/-- Evaluation of `sobolevW1pENorm` from a `TauCeti.W1p` representative on open `Ω`. -/
theorem sobolevW1pENorm_eq_of_w1p {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (V : TauCeti.W1p volume ⟨Ω, hΩ⟩ p)
    (hV : (TauCeti.W1p.value V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f) :
    sobolevW1pENorm Ω p f =
      eLpNorm (TauCeti.W1p.value V) p (volume.restrict Ω) +
        eLpNorm (TauCeti.W1p.gradient V) p (volume.restrict Ω) := by
  rw [sobolevW1pENorm_eq_of_hasWeakFDerivOn hΩ Fact.out
      ((Lp.memLp (TauCeti.W1p.value V)).ae_eq hV) (Lp.memLp (TauCeti.W1p.gradient V))
      ((TauCeti.W1p.hasWeakFDerivOn V).congr_ae hV),
    eLpNorm_congr_ae hV]

/-- Every `C¹` function on an open set `Ω` with `f, ∇f ∈ L^p(Ω)` (`1 ≤ p`) belongs to
`MemSobolevW1p Ω p f`. -/
theorem memSobolevW1p_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiffOn ℝ 1 f Ω)
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp (gradient f) p (volume.restrict Ω)) :
    MemSobolevW1p Ω p f := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨V, hV, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := ⟨Ω, hΩ⟩) (p := p) hf_cd hf hg
  change _ =ᵐ[volume.restrict Ω] _ at hV
  exact (memSobolevW1p_iff_exists_w1p hΩ p).mpr ⟨V, hV⟩

/-- On an open set `Ω`, for `f ∈ C¹(Ω)` with `f, ∇f ∈ L^p(Ω)` (`1 ≤ p`), `sobolevW1pENorm Ω p f`
equals `‖f‖_{L^p(Ω)} + ‖∇f‖_{L^p(Ω)}`. -/
theorem sobolevW1pENorm_eq_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiffOn ℝ 1 f Ω)
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp (gradient f) p (volume.restrict Ω)) :
    sobolevW1pENorm Ω p f =
      eLpNorm f p (volume.restrict Ω) + eLpNorm (gradient f) p (volume.restrict Ω) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨V, hV, hG⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := ⟨Ω, hΩ⟩) (p := p) hf_cd hf hg
  change _ =ᵐ[volume.restrict Ω] _ at hV hG
  rw [sobolevW1pENorm_eq_of_w1p hΩ p V hV, eLpNorm_congr_ae hV, eLpNorm_congr_ae hG]

/-- Every constant function on a bounded open set `Ω` belongs to `MemSobolevW1p Ω p` (`1 ≤ p`). -/
theorem memSobolevW1p_const {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) :
    MemSobolevW1p Ω p (fun _ ↦ c) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ_bdd.measure_lt_top⟩
  refine memSobolevW1p_of_contDiffOn hΩ hp contDiffOn_const (memLp_const c) ?_
  have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
    ext x i; simp [gradient]
  rw [hg0]
  exact MemLp.zero

/-- **Morrey's continuous-trace theorem on smooth bounded Euclidean domains**: for `n ≥ 1`,
`IsSmoothBoundedDomain Ω`, and `q > n`, every `f` satisfying
`MemSobolevW1p Ω (ENNReal.ofReal q) f` agrees a.e. on `Ω` with a function continuous on
`closure Ω`. -/
theorem exists_continuousOn_closure_ae_eq_of_memSobolevW1p (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {q : ℝ} (hq : (n : ℝ) < q) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemSobolevW1p Ω (ENNReal.ofReal q) f) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn g (closure Ω) ∧ f =ᵐ[volume.restrict Ω] g := by
  have hq1 : 1 ≤ q := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let qnn : ℝ≥0 := ⟨q, by linarith⟩
  have hq_eq : ENNReal.ofReal q = (qnn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
  have : Fact (1 ≤ (qnn : ℝ≥0∞)) := ⟨by rw [← hq_eq]; exact ENNReal.one_le_ofReal.mpr hq1⟩
  have hf' : MemSobolevW1p Ω (qnn : ℝ≥0∞) f := by rwa [← hq_eq]
  obtain ⟨V, hV⟩ := (memSobolevW1p_iff_exists_w1p hΩ.isOpen (qnn : ℝ≥0∞)).mp hf'
  let eN := splitFirstCoordEquiv hn
  let M := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  let Ω' : Opens M := ⟨eN '' Ω, eN.toHomeomorph.isOpenMap _ hΩ.isOpen⟩
  have hΩ'_lip : (Ω' : Set M).IsLipschitzDomainWith 1 :=
    isLipschitzDomainWith_image_of_isSmoothBoundedDomain hn hΩ
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set M) :=
    eN.lipschitzWith.isBounded_image hΩ.isBounded
  have hpre : (Ω' : Set M) = eN.symm.toAffineIsometryEquiv ⁻¹' (Ωo : Set _) := by
    ext y
    simp only [Ω', Ωo, mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨eN.symm y, hy, eN.apply_symm_apply y⟩⟩
  let V' : TauCeti.W1p volume Ω' (qnn : ℝ≥0∞) :=
    TauCeti.W1p.compAffineIsometryEquivL (p := (qnn : ℝ≥0∞)) eN.symm.toAffineIsometryEquiv hpre V
  have hdim : (Module.finrank ℝ M : ℝ≥0) < qnn := by
    have hfr : Module.finrank ℝ M = n := by
      rw [← eN.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact_mod_cast (hfr.symm ▸ hq : (Module.finrank ℝ M : ℝ) < q)
  obtain ⟨g', hg'_cont, hg'_ae⟩ :=
    TauCeti.W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith hdim hΩ'_lip hΩ'_bdd V'
  refine ⟨fun x ↦ g' (eN x), hg'_cont.comp eN.continuous.continuousOn (fun x hx ↦ ?_), ?_⟩
  · exact image_closure_subset_closure_image eN.continuous ⟨x, hx, rfl⟩
  · have hmp : MeasurePreserving eN (volume.restrict Ω) (volume.restrict (Ω' : Set M)) := by
      have hpre_Ω : Ω = eN ⁻¹' (Ω' : Set M) := by
        ext x
        change x ∈ Ω ↔ eN x ∈ eN '' Ω
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hx'eq⟩ ↦ eN.injective hx'eq ▸ hx'⟩
      conv_lhs => rw [hpre_Ω]
      exact eN.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    have hval_comp :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae eN.symm.toAffineIsometryEquiv hpre V
    have hcomp_ae := hmp.quasiMeasurePreserving.ae (hval_comp.symm.trans hg'_ae)
    filter_upwards [hV.symm, hcomp_ae] with x hx1 hx2
    rw [hx1]
    have hsymm : eN.symm.toAffineIsometryEquiv (eN x) = x := eN.symm_apply_apply x
    simpa [hsymm] using hx2

end WeakSobolevW1p

/-! ### Classical solutions and blow-up norm for quasilinear parabolic chemotaxis systems -/

section ClassicalChemotaxisSystem

variable {n : ℕ}

/-- Classical `C^0(closure Ω × [0, T)) ∩ C^{2,1}(closure Ω × (0, T))` solution of the coupled
parabolic chemotaxis system
`∂_t u = d₁ Δu - div(u Φ(v) ∇v) + f(u, v)`, `∂_t v = d₂ Δv - α v + g(u, v)` on `Ω × (0, T)` with
homogeneous Neumann boundary conditions (`⟪∇u, ν⟫ = ⟪∇v, ν⟫ = 0` for every inward unit normal `ν`
along `frontier Ω`), nonnegativity `0 ≤ u`, strict chemical positivity `0 < v`, and initial data
`(u₀, v₀)` on `closure Ω`. -/
def IsClassicalChemotaxisSolution (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d₁ d₂ α : ℝ) (Φ : ℝ → ℝ) (f g : ℝ → ℝ → ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
    (∀ x ∈ closure Ω, u x 0 = u₀ x) ∧
    (∀ x ∈ closure Ω, v x 0 = v₀ x) ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, 0 ≤ u x t) ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, 0 < v x t) ∧
    ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
    ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Ico 0 T) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧ ContDiffAt ℝ 2 (fun y ↦ v y t) x) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun x ↦ u x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun x ↦ v x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Laplacian.laplacian (fun x ↦ u x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Laplacian.laplacian (fun x ↦ v x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (u x)
      (d₁ * Laplacian.laplacian (fun y ↦ u y t) x -
        divVec (fun y ↦ (u y t * Φ (v y t)) • gradient (fun z ↦ v z t) y) x +
        f (u x t) (v x t)) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (v x)
      (d₂ * Laplacian.laplacian (fun y ↦ v y t) x - α * v x t + g (u x t) (v x t)) t) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, ∀ ν : EuclideanSpace ℝ (Fin n),
      HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ u y t) x) ν = 0 ∧
        inner ℝ (gradient (fun y ↦ v y t) x) ν = 0)

/-- Definitional unfolding of `IsClassicalChemotaxisSolution`. -/
@[simp, grind =]
theorem isClassicalChemotaxisSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d₁ d₂ α : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ} :
    IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T ↔
      0 < T ∧
        (∀ x ∈ closure Ω, u x 0 = u₀ x) ∧
        (∀ x ∈ closure Ω, v x 0 = v₀ x) ∧
        (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, 0 ≤ u x t) ∧
        (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, 0 < v x t) ∧
        ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
        ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧ ContDiffAt ℝ 2 (fun y ↦ v y t) x) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun x ↦ u x p.2) p.1)
          (closure Ω ×ˢ Ioo 0 T) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun x ↦ v x p.2) p.1)
          (closure Ω ×ˢ Ioo 0 T) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Laplacian.laplacian (fun x ↦ u x p.2) p.1) (closure Ω ×ˢ Ioo 0 T) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Laplacian.laplacian (fun x ↦ v x p.2) p.1) (closure Ω ×ˢ Ioo 0 T) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (u x)
          (d₁ * Laplacian.laplacian (fun y ↦ u y t) x -
            divVec (fun y ↦ (u y t * Φ (v y t)) • gradient (fun z ↦ v z t) y) x +
            f (u x t) (v x t)) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (v x)
          (d₂ * Laplacian.laplacian (fun y ↦ v y t) x - α * v x t + g (u x t) (v x t)) t) ∧
        (∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, ∀ ν : EuclideanSpace ℝ (Fin n),
          HasInwardUnitNormalAt Ω ν x →
            inner ℝ (gradient (fun y ↦ u y t) x) ν = 0 ∧
            inner ℝ (gradient (fun y ↦ v y t) x) ν = 0) := by
  rw [IsClassicalChemotaxisSolution]

/-- Restriction of a classical chemotaxis solution to a shorter positive subhorizon `0 < T' ≤ T`. -/
theorem IsClassicalChemotaxisSolution.mono {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d₁ d₂ α : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T T' : ℝ}
    (h : IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T)
    (hT' : 0 < T') (hle : T' ≤ T) :
    IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T' := by
  have hIco : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hle
  have hIoo : Ioo 0 T' ⊆ Ioo 0 T := Ioo_subset_Ioo_right hle
  rcases h with ⟨_, hu0, hv0, hunn, hvpos, huc, hvc, hc2, hgu, hgv, hlu, hlv, hdu, hdv, hbc⟩
  exact ⟨hT', hu0, hv0,
    fun x hx t ht ↦ hunn x hx t (hIco ht),
    fun x hx t ht ↦ hvpos x hx t (hIco ht),
    huc.mono (prod_mono Subset.rfl hIco),
    hvc.mono (prod_mono Subset.rfl hIco),
    fun t ht x hx ↦ hc2 t (hIoo ht) x hx,
    hgu.mono (prod_mono Subset.rfl hIoo),
    hgv.mono (prod_mono Subset.rfl hIoo),
    hlu.mono (prod_mono Subset.rfl hIoo),
    hlv.mono (prod_mono Subset.rfl hIoo),
    fun x hx t ht ↦ hdu x hx t (hIoo ht),
    fun x hx t ht ↦ hdv x hx t (hIoo ht),
    fun x hx t ht ↦ hbc x hx t (hIoo ht)⟩

private lemma continuousOn_prod_right_of_forall_lt {α' β' : Type*} [TopologicalSpace α']
    [TopologicalSpace β'] {S : Set α'} {J : Set ℝ} {h : α' × ℝ → β'} {T : ℝ}
    (hJ : ∀ t ∈ J, 0 ≤ t ∧ t < T)
    (hall : ∀ T' ∈ Ioo 0 T, ContinuousOn h (S ×ˢ (J ∩ Iio T'))) : ContinuousOn h (S ×ˢ J) := by
  intro p hp
  obtain ⟨hp0, hpT⟩ := hJ p.2 hp.2
  let T' : ℝ := (p.2 + T) / 2
  have hp_lt : p.2 < T' := by dsimp [T']; linarith
  exact (hall T' ⟨by dsimp [T']; linarith, by dsimp [T']; linarith⟩ p ⟨hp.1, hp.2, hp_lt⟩)
    |>.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨univ ×ˢ Iio T', isOpen_univ.prod isOpen_Iio,
      ⟨trivial, hp_lt⟩, fun _ hq ↦ ⟨hq.2.1, hq.2.2, hq.1.2⟩⟩)

/-- Horizon gluing for classical chemotaxis solutions: solvability on every subhorizon
`T' ∈ (0, T)` upgrades to solvability on `[0, T)`. -/
theorem isClassicalChemotaxisSolution_of_forall_lt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d₁ d₂ α : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hall : ∀ T' ∈ Ioo 0 T, IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T') :
    IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T := by
  have hIco : ∀ {t : ℝ}, t ∈ Ico 0 T → (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Ico 0 ((t + T) / 2) :=
    fun ht ↦ ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, ⟨ht.1, by linarith [ht.2]⟩⟩
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo 0 T → (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Ioo 0 ((t + T) / 2) :=
    fun ht ↦ ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, ⟨ht.1, by linarith [ht.2]⟩⟩
  have hhalf : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hGlueIco : ∀ {β' : Type} [TopologicalSpace β'] {F : EuclideanSpace ℝ (Fin n) × ℝ → β'},
      (∀ T' ∈ Ioo 0 T, ContinuousOn F (closure Ω ×ˢ Ico 0 T')) →
        ContinuousOn F (closure Ω ×ˢ Ico 0 T) := fun hF ↦
    continuousOn_prod_right_of_forall_lt (fun _ ht ↦ ht) fun T' h ↦ by
      rw [Ico_inter_Iio, min_eq_right h.2.le]; exact hF T' h
  have hGlueIoo : ∀ {β' : Type} [TopologicalSpace β'] {F : EuclideanSpace ℝ (Fin n) × ℝ → β'},
      (∀ T' ∈ Ioo 0 T, ContinuousOn F (closure Ω ×ˢ Ioo 0 T')) →
        ContinuousOn F (closure Ω ×ˢ Ioo 0 T) := fun hF ↦
    continuousOn_prod_right_of_forall_lt (fun _ ht ↦ ⟨ht.1.le, ht.2⟩) fun T' h ↦ by
      rw [Ioo_inter_Iio, min_eq_right h.2.le]; exact hF T' h
  refine ⟨hT, (hall _ hhalf).2.1, (hall _ hhalf).2.2.1,
    fun x hx t ht ↦ (hall _ (hIco ht).1).2.2.2.1 x hx t (hIco ht).2,
    fun x hx t ht ↦ (hall _ (hIco ht).1).2.2.2.2.1 x hx t (hIco ht).2,
    hGlueIco fun T' h ↦ (hall T' h).2.2.2.2.2.1,
    hGlueIco fun T' h ↦ (hall T' h).2.2.2.2.2.2.1,
    fun t ht x hx ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.1 t (hIoo ht).2 x hx,
    hGlueIoo fun T' h ↦ (hall T' h).2.2.2.2.2.2.2.2.1,
    hGlueIoo fun T' h ↦ (hall T' h).2.2.2.2.2.2.2.2.2.1,
    hGlueIoo fun T' h ↦ (hall T' h).2.2.2.2.2.2.2.2.2.2.1,
    hGlueIoo fun T' h ↦ (hall T' h).2.2.2.2.2.2.2.2.2.2.2.1,
    fun x hx t ht ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t (hIoo ht).2,
    fun x hx t ht ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t (hIoo ht).2,
    fun x hx t ht ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx t (hIoo ht).2⟩

/-- Combined spatial `L^∞(Ω) × W^{1,q}(Ω)` norm
`‖u(·, t)‖_{L^∞(Ω)} + sobolevW1pENorm Ω (ENNReal.ofReal q) (v · t)` governing maximal continuation
of quasilinear parabolic chemotaxis systems. -/
def chemotaxisBlowupNorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω) +
    sobolevW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t)

/-- Definitional unfolding of `chemotaxisBlowupNorm`. -/
@[simp]
theorem chemotaxisBlowupNorm_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    chemotaxisBlowupNorm Ω q u v t =
      eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω) +
        sobolevW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) := by
  rw [chemotaxisBlowupNorm]

/-- `‖u(·, t)‖_{L^∞(Ω)} ≤ chemotaxisBlowupNorm Ω q u v t`. -/
theorem eLpNorm_u_le_chemotaxisBlowupNorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω) ≤ chemotaxisBlowupNorm Ω q u v t :=
  le_self_add

/-- `sobolevW1pENorm Ω (ENNReal.ofReal q) (v · t) ≤ chemotaxisBlowupNorm Ω q u v t`. -/
theorem sobolevW1pENorm_v_le_chemotaxisBlowupNorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    sobolevW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) ≤ chemotaxisBlowupNorm Ω q u v t :=
  le_add_self

end ClassicalChemotaxisSystem

/-! ### Horstmann–Winkler Local Well-Posedness & Corollaries -/

section WellPosednessAndCorollaries

private lemma domainW1pENorm_eq_sobolevW1pENorm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (p : ℝ≥0∞)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    PaperLib.Analysis.PDE.domainW1pENorm Ω p g = sobolevW1pENorm Ω p g := by
  by_cases h : MemSobolevW1p Ω p g
  · obtain ⟨hp, hg_lp, w, hw_lp, hweak⟩ := h
    have hweak' : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ g (fun x ↦ innerSL ℝ (w x)) :=
      (hasWeakFDerivOn_open_iff_interior hΩ).mpr hweak
    rw [PaperLib.Analysis.PDE.domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp hg_lp hw_lp hweak',
      sobolevW1pENorm_eq_of_hasWeakFDerivOn hΩ hp hg_lp hw_lp hweak']
  · rw [PaperLib.Analysis.PDE.domainW1pENorm_of_not_mem h,
      sobolevW1pENorm_of_not_memSobolevW1p h]

private lemma domainBlowupNorm_eq_chemotaxisBlowupNorm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    PaperLib.Analysis.PDE.domainBlowupNorm Ω q u v t = chemotaxisBlowupNorm Ω q u v t := by
  change eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω) +
      PaperLib.Analysis.PDE.domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) = _
  rw [domainW1pENorm_eq_sobolevW1pENorm hΩ, chemotaxisBlowupNorm]

/-- **Horstmann–Winkler local classical well-posedness and maximal `L^∞ × W^{1,q}` blow-up
alternative for quasilinear parabolic chemotaxis systems** (Horstmann & Winkler, *J. Differential
Equations* 215 (2005), Theorem 3.1; Amann, *Function Spaces, Differential Operators and Nonlinear
Analysis* (1993), Theorems 14.4 & 14.6): on any nonempty smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`)
with diffusivities `d₁, d₂ > 0`, damping parameter `α : ℝ`, supercritical Sobolev exponent `q > n`,
smooth sensitivity `Φ ∈ C³((0, ∞))`, and `C²` reaction rates `f, g : ℝ → ℝ → ℝ` preserving
nonnegativity (`0 ≤ f 0 v` for `v > 0`) and strict chemical positivity (`0 ≤ g u v` for `u ≥ 0`,
`v > 0`), every initial pair `(u₀, v₀)` with `u₀ ∈ C⁰(closure Ω)` (`u₀ ≥ 0`) and
`v₀ ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)` (`v₀ > 0` on `closure Ω`) admits a maximal existence horizon
`Tmax ∈ (0, ∞]` and a unique classical solution `(u, v)` on `closure Ω × [0, Tmax)` with local
chemical lower bounds, local `L^∞([0, T]; W^{1,q}(Ω))` regularity, and the blow-up alternative
`lim_{t → T⁻} (‖u(·, t)‖_{L^∞(Ω)} + ‖v(·, t)‖_{W^{1,q}(Ω)}) = ∞` whenever `Tmax = ofReal T < ∞`. -/
theorem horstmannWinkler_chemotaxis_local_wellposedness {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v)
    (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemSobolevW1p Ω (ENNReal.ofReal q) v₀) :
    ∃ (Tmax : ℝ≥0∞) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 < Tmax ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
        IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T ∧
        (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v x t) ∧
        (∃ C : ℝ≥0, ∀ t ∈ Ico 0 T,
          sobolevW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) ≤ C)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax →
        Tendsto (fun t : ℝ ↦ chemotaxisBlowupNorm Ω q u v t) (𝓝[<] T) (𝓝 ⊤)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
        ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u' v' T →
            ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t) := by
  obtain ⟨Tmax, u, v, hTmax, hloc, hblow, huniq⟩ :=
    PaperLib.Analysis.PDE.chemotaxis_wellposedness_of_connected hn hd₁ hd₂ hq hΦ hf hg
      hf_nn hg_nn
      (fun {_} hC {_ _} hu₀_c hu₀_n hv₀_c hv₀_p hv₀_w ↦
        PaperLib.Analysis.PDE.chemotaxis_wellposedness_connected hn hC hd₁ hd₂ hq hΦ hf hg
          hf_nn hg_nn hu₀_c hu₀_n hv₀_c hv₀_p hv₀_w)
      hΩ hΩ_ne hu₀_cont hu₀_nn hv₀_cont hv₀_pos hv₀_w1q
  refine ⟨Tmax, u, v, hTmax, fun T hT hlt ↦ ?_, fun T hT heq ↦ ?_, huniq⟩
  · obtain ⟨hsol, hη, K, hK⟩ := hloc T hT hlt
    refine ⟨hsol, hη, K, fun t ht ↦ ?_⟩
    rw [← domainW1pENorm_eq_sobolevW1pENorm hΩ.isOpen]
    exact hK t ht
  · simpa only [domainBlowupNorm_eq_chemotaxisBlowupNorm hΩ.isOpen] using hblow T hT heq

/-- **Singular Weber–Fechner chemotaxis local well-posedness and maximal continuation**
(`Φ(v) = χ / v`, `d₁ = 1`, `d₂ = k`, `α = 1`, `f = 0`, `g(u, v) = u`; Winkler 2011; Fujie 2015):
specialization of `horstmannWinkler_chemotaxis_local_wellposedness` to the parabolic Keller–Segel
system with singular sensitivity `χ / v`, upgrading classical solvability to all finite horizons
`ENNReal.ofReal T ≤ Tmax` via `isClassicalChemotaxisSolution_of_forall_lt`. -/
theorem horstmannWinkler_singularSensitivity_local_wellposedness {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {k χ q : ℝ} (hk : 0 < k) (hq : (n : ℝ) < q)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemSobolevW1p Ω (ENNReal.ofReal q) v₀) :
    ∃ (Tmax : ℝ≥0∞) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 < Tmax ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
        IsClassicalChemotaxisSolution Ω 1 k 1 (fun s ↦ χ / s) (fun _ _ ↦ 0) (fun a _ ↦ a)
          u₀ v₀ u v T) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
        (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v x t) ∧
        (∃ C : ℝ≥0, ∀ t ∈ Ico 0 T,
          sobolevW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) ≤ C)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax →
        Tendsto (fun t : ℝ ↦ chemotaxisBlowupNorm Ω q u v t) (𝓝[<] T) (𝓝 ⊤)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
        ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          IsClassicalChemotaxisSolution Ω 1 k 1 (fun s ↦ χ / s) (fun _ _ ↦ 0) (fun a _ ↦ a)
            u₀ v₀ u' v' T →
            ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t) := by
  have hΦ : ContDiffOn ℝ 3 (fun s : ℝ ↦ χ / s) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun s hs ↦ hs.out.ne'
  have hf : ContDiff ℝ 2 (Function.uncurry fun (_ _ : ℝ) ↦ (0 : ℝ)) := contDiff_const
  have hg : ContDiff ℝ 2 (Function.uncurry fun (a _ : ℝ) ↦ a) := contDiff_fst
  obtain ⟨Tmax, u, v, hTmax, hloc, hblow, huniq⟩ :=
    horstmannWinkler_chemotaxis_local_wellposedness hn hΩ hΩ_ne zero_lt_one hk hq hΦ hf hg
      (fun _ _ ↦ le_rfl) (fun u hu _ _ ↦ hu) hu₀_cont hu₀_nn hv₀_cont hv₀_pos hv₀_w1q
  refine ⟨Tmax, u, v, hTmax, ?_, fun T hT hlt ↦ (hloc T hT hlt).2, hblow, huniq⟩
  intro T hT hle
  exact isClassicalChemotaxisSolution_of_forall_lt hT fun T' hT' ↦
    (hloc T' hT'.1 (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hT'.2).trans_le hle)).1

/-- **Global classical continuation under finite-horizon `L^∞ × W^{1,q}` a priori bounds**: if
every finite classical solution on `[0, T)` obeys an a priori upper bound on
`chemotaxisBlowupNorm Ω q u v` over `(0, T)`, then `Tmax = ⊤` and the maximal solution exists
globally and uniquely on `[0, ∞)`. -/
theorem horstmannWinkler_global_of_finite_horizon_blowupNorm_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v)
    (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemSobolevW1p Ω (ENNReal.ofReal q) v₀)
    (hapriori : ∀ (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ), 0 < T →
      IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T →
      ∃ M : ℝ≥0, ∀ t ∈ Ioo 0 T, chemotaxisBlowupNorm Ω q u v t ≤ M) :
    ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ T : ℝ, 0 < T → IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T) ∧
      (∀ T : ℝ, 0 < T → ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u' v' T →
          ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t) := by
  obtain ⟨Tmax, u, v, hTmax, hloc, hblow, huniq⟩ :=
    horstmannWinkler_chemotaxis_local_wellposedness hn hΩ hΩ_ne hd₁ hd₂ hq hΦ hf hg hf_nn hg_nn
      hu₀_cont hu₀_nn hv₀_cont hv₀_pos hv₀_w1q
  have htop : Tmax = ⊤ := by
    by_contra hne
    have hlt : Tmax < ⊤ := lt_top_iff_ne_top.mpr hne
    let T : ℝ := Tmax.toReal
    have hT_pos : 0 < T := ENNReal.toReal_pos hTmax.ne' hne
    have hT_eq : ENNReal.ofReal T = Tmax := ENNReal.ofReal_toReal hne
    have hsol_T : IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T :=
      isClassicalChemotaxisSolution_of_forall_lt hT_pos fun T' hT' ↦
        (hloc T' hT'.1 (hT_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr hT'.2)).1
    obtain ⟨M, hM⟩ := hapriori u v T hT_pos hsol_T
    have htend := hblow T hT_pos hT_eq
    have hev_gt : ∀ᶠ t in 𝓝[<] T, (M : ℝ≥0∞) < chemotaxisBlowupNorm Ω q u v t :=
      (ENNReal.tendsto_nhds_top_iff_nnreal.mp htend) M
    have hev_mem : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T :=
      Ioo_mem_nhdsLT hT_pos
    obtain ⟨t₀, ht₀_gt, ht₀_mem⟩ := (hev_gt.and hev_mem).exists
    exact not_le_of_gt ht₀_gt (hM t₀ ht₀_mem)
  exact ⟨u, v,
    fun T hT ↦ (hloc T hT (htop ▸ ENNReal.ofReal_lt_top)).1,
    fun T hT ↦ huniq T hT (htop ▸ le_top)⟩

end WellPosednessAndCorollaries

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section StandardLeanAxiomsWitnesses

/-- **Base-case (under standard Lean axioms) witness**: for constant nonnegative `c_u ≥ 0`, constant
  positive
`c_v > 0`, `α > 0`, `β ≥ 0`, and any sensitivity `Φ`, the explicit ODE profile
`u(x, t) = c_u`, `v(x, t) = (c_v - β c_u / α) e^{-α t} + β c_u / α` is a global classical solution
on `[0, T)` for every `T > 0` on any domain `Ω ⊆ ℝⁿ`. -/
theorem exists_global_classicalChemotaxisSolution_homogeneous {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (d₁ d₂ : ℝ) {α β c_u c_v : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hcu : 0 ≤ c_u) (hcv : 0 < c_v) (Φ : ℝ → ℝ) :
    ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ∀ T : ℝ, 0 < T →
        IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ (fun _ _ ↦ 0) (fun a _ ↦ β * a)
          (fun _ ↦ c_u) (fun _ ↦ c_v) u v T := by
  let v_hom : ℝ → ℝ := fun t ↦ (c_v - β * c_u / α) * Real.exp (-α * t) + β * c_u / α
  have hv_pos : ∀ t : ℝ, 0 ≤ t → 0 < v_hom t := fun t ht ↦ by
    have he_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
    have he_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hrew : v_hom t = c_v * Real.exp (-α * t) + (β * c_u / α) * (1 - Real.exp (-α * t)) := by
      dsimp [v_hom]; ring
    rw [hrew]
    have h1 : 0 < c_v * Real.exp (-α * t) := mul_pos hcv he_pos
    have h2 : 0 ≤ (β * c_u / α) * (1 - Real.exp (-α * t)) :=
      mul_nonneg (div_nonneg (mul_nonneg hβ hcu) hα.le) (by linarith)
    linarith
  have hv_deriv : ∀ t : ℝ, HasDerivAt v_hom (-α * v_hom t + β * c_u) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have hexp : HasDerivAt (fun s : ℝ ↦ (c_v - β * c_u / α) * Real.exp (-α * s) + β * c_u / α)
        ((c_v - β * c_u / α) * (Real.exp (-α * t) * (-α)) + 0) t :=
      ((hlin.exp).const_mul (c_v - β * c_u / α)).add (hasDerivAt_const t (β * c_u / α))
    refine hexp.congr_deriv ?_
    dsimp [v_hom]
    field_simp [hα.ne']
    ring
  refine ⟨fun _ _ ↦ c_u, fun _ t ↦ v_hom t, fun T hT ↦ ?_⟩
  have hgrad_const : ∀ c : ℝ,
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) p.1) = fun _ ↦ 0 := by
    intro c; ext p i; simp [gradient]
  have hlap_const : ∀ c : ℝ,
      Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 :=
    fun c ↦ InnerProductSpace.laplacian_const (c := c)
  refine ⟨hT,
    fun _ _ ↦ rfl,
    fun _ _ ↦ by dsimp [v_hom]; simp,
    fun _ _ _ _ ↦ hcu,
    fun _ _ t ht ↦ hv_pos t ht.1,
    continuousOn_const,
    (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).add
      continuous_const)).continuousOn,
    fun _ _ _ _ ↦ ⟨contDiffAt_const, contDiffAt_const⟩,
    by rw [hgrad_const]; exact continuousOn_const,
    by
      have hg0 : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ v_hom p.2) p.1) = fun _ ↦ 0 := by
        ext p i; simp [gradient]
      rw [hg0]; exact continuousOn_const,
    by
      simp only [hlap_const, Pi.zero_apply]
      exact continuousOn_const,
    by
      simp only [hlap_const, Pi.zero_apply]
      exact continuousOn_const,
    fun x _ t _ ↦ by
      have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ v_hom t) = 0 := by
        ext y i; simp [gradient]
      have hflux0 : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (c_u * Φ (v_hom t)) • gradient (fun _ ↦ v_hom t) y) = 0 := by
        ext y i; simp [hg0]
      have hdiv0 : divVec (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
        simpa using divVec_eq_sum_single (F := 0) (differentiableAt_const 0)
      rw [hlap_const, Pi.zero_apply, mul_zero, hflux0, hdiv0, sub_zero, add_zero]
      exact hasDerivAt_const t c_u,
    fun x _ t _ ↦ by
      rw [hlap_const, Pi.zero_apply, mul_zero, zero_sub, ← neg_mul]
      exact hv_deriv t,
    fun x _ t _ ν _ ↦ by
      have hgu : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c_u) x = 0 := by
        ext i; simp [gradient]
      have hgv : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ v_hom t) x = 0 := by
        ext i; simp [gradient]
      simp [hgu, hgv]⟩

/-- **Non-`C¹` weak Sobolev initial-data witness (under standard Lean axioms)**: on the open unit
  ball
`Ω = Metric.ball 0 1 ⊆ ℝⁿ` (`n ≥ 2`), for every finite `q ≥ 1`, the Lipschitz ridge profile
`v₀(x) = 2 + |x₀|` satisfies `ContinuousOn v₀ (closure Ω)`, `∀ x ∈ closure Ω, 0 < v₀ x`, and
`MemSobolevW1p Ω (ENNReal.ofReal q) v₀`, yet is **not** classically differentiable on `Ω`
(`¬ DifferentiableOn ℝ v₀ Ω`, hence `v₀ ∉ C¹(Ω)`). -/
theorem exists_memSobolevW1p_not_differentiableOn_ball {n : ℕ} (hn : 2 ≤ n)
    {q : ℝ} (hq : 1 ≤ q) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    ∃ v₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v₀ (closure Ω) ∧
      (∀ x ∈ closure Ω, 0 < v₀ x) ∧
      MemSobolevW1p Ω (ENNReal.ofReal q) v₀ ∧
      ¬ DifferentiableOn ℝ v₀ Ω := by
  intro Ω
  let i₀ : Fin n := ⟨0, by omega⟩
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i₀
  let v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 + |ℓ x|
  have hcont : Continuous v₀ := continuous_const.add (continuous_abs.comp ℓ.continuous)
  have hp_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, Metric.isOpen_ball⟩
  have hΩ_bdd : Bornology.IsBounded (Ωo : Set (EuclideanSpace ℝ (Fin n))) := Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (Ωo : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ_bdd.measure_lt_top⟩
  obtain ⟨L_w, hL_val, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (Omega := Ωo) (p := ENNReal.ofReal q) hΩ_bdd ℓ
  let V_abs : TauCeti.W1p volume Ωo (ENNReal.ofReal q) :=
    TauCeti.W1p.posPart hp_ne_top L_w + TauCeti.W1p.posPart hp_ne_top (-L_w)
  let V : TauCeti.W1p volume Ωo (ENNReal.ofReal q) :=
    V_abs + TauCeti.W1p.const 2
  have hV_ae : (TauCeti.W1p.value V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] v₀ := by
    have hneg_val : TauCeti.W1p.value (-L_w) = -TauCeti.W1p.value L_w := by
      rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
    have hsum_val : TauCeti.W1p.value V_abs =
        Lp.posPart (TauCeti.W1p.value L_w) + Lp.posPart (-TauCeti.W1p.value L_w) := by
      change TauCeti.W1p.value
          (TauCeti.W1p.posPart hp_ne_top L_w + TauCeti.W1p.posPart hp_ne_top (-L_w)) = _
      rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.value_posPart, TauCeti.W1p.value_posPart, hneg_val]
    have hadd_const := TauCeti.W1p.value_add_const_ae V_abs 2
    change ∀ᵐ x ∂volume.restrict Ω,
      TauCeti.W1p.value V x = TauCeti.W1p.value V_abs x + 2 at hadd_const
    change _ =ᵐ[volume.restrict Ω] _ at hL_val
    filter_upwards [
      hadd_const,
      Lp.coeFn_add (Lp.posPart (TauCeti.W1p.value L_w)) (Lp.posPart (-TauCeti.W1p.value L_w)),
      Lp.coeFn_posPart (TauCeti.W1p.value L_w),
      Lp.coeFn_posPart (-TauCeti.W1p.value L_w),
      Lp.coeFn_neg (TauCeti.W1p.value L_w),
      hL_val] with x h1 h2 hp1 hp2 hn1 hl
    rw [h1, hsum_val, h2, Pi.add_apply, hp1, hp2, hn1, Pi.neg_apply, hl]
    dsimp [v₀]
    rcases le_or_gt 0 (ℓ x) with hnn | hneg
    · rw [abs_of_nonneg hnn, max_eq_left hnn, max_eq_right (by linarith), add_zero, add_comm]
    · rw [abs_of_neg hneg, max_eq_right hneg.le, max_eq_left (by linarith), zero_add, add_comm]
  refine ⟨v₀, hcont.continuousOn, fun x _ ↦ by dsimp [v₀]; positivity,
    (memSobolevW1p_iff_exists_w1p Metric.isOpen_ball (ENNReal.ofReal q)).mpr ⟨V, hV_ae⟩, ?_⟩
  intro hdiff
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := Metric.mem_ball_self zero_lt_one
  have hdiff0 : DifferentiableAt ℝ v₀ 0 :=
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦ s • e₀) 0 :=
    differentiableAt_id.smul_const e₀
  have hdiff0' : DifferentiableAt ℝ v₀ ((0 : ℝ) • e₀) := by simpa using hdiff0
  have h1d : DifferentiableAt ℝ (v₀ ∘ fun s : ℝ ↦ s • e₀) 0 :=
    DifferentiableAt.comp (f := fun s : ℝ ↦ s • e₀) (g := v₀) (0 : ℝ) hdiff0' hcurve
  have heq : (v₀ ∘ fun s : ℝ ↦ s • e₀) = fun s : ℝ ↦ 2 + |s| := by
    ext s
    simp [v₀, ℓ, e₀]
  rw [heq] at h1d
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    simpa using h1d.sub_const 2
  exact not_differentiableAt_abs_zero habs_diff

/-- **Hypothesis-sharpness counterexample (`v₀ > 0`)**: if `v₀` vanishes at any point
`x₀ ∈ closure Ω`, no classical chemotaxis solution exists on `[0, T)` for any `T > 0`. -/
theorem not_exists_classicalChemotaxisSolution_of_v₀_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω)
    (d₁ d₂ α : ℝ) (Φ : ℝ → ℝ) (f g : ℝ → ℝ → ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ) (hv₀ : v₀ x₀ = 0) :
    ¬ ∃ (T : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsClassicalChemotaxisSolution Ω d₁ d₂ α Φ f g u₀ v₀ u v T := by
  rintro ⟨T, u, v, hsol⟩
  have h0 : v x₀ 0 = 0 := (hsol.2.2.1 x₀ hx₀).trans hv₀
  have hpos : 0 < v x₀ 0 := hsol.2.2.2.2.1 x₀ hx₀ 0 ⟨le_rfl, hsol.1⟩
  linarith

/-- **Hypothesis-sharpness counterexample (`0 ≤ f 0 v`)**: when the nonnegativity-preservation
condition `0 ≤ f 0 v` is dropped (`f(u, v) = -1`, `Φ = 0`, `u₀ ≡ 0`) on any nonempty smooth bounded
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), no classical solution `(u, v)` with `u ≥ 0` exists on `[0, T)`. -/
theorem not_exists_classicalChemotaxisSolution_of_negative_sink {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {d₁ d₂ α : ℝ} (hd₁ : 0 < d₁) (g : ℝ → ℝ → ℝ) (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ ∃ (T : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsClassicalChemotaxisSolution Ω d₁ d₂ α (fun _ ↦ 0) (fun _ _ ↦ -1) g
        (fun _ ↦ 0) v₀ u v T := by
  rintro ⟨T, u, v, hsol⟩
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hT_pos : 0 < T := hsol.1
  let T₁ : ℝ := T / 2
  have hT₁_pos : 0 < T₁ := half_pos hT_pos
  have hT₁_lt : T₁ < T := half_lt_self hT_pos
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ u x t + t
  have hw_cont : ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc 0 T₁) :=
    (hsol.2.2.2.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Ico_right hT₁_lt))).add
      continuous_snd.continuousOn
  have hw_le := PaperLib.parabolic_neumann_max_principle_nonpos hn hΩ
    (t₀ := 0) (T := T₁) (A := d₁) (L := 0) (α := fun _ _ ↦ d₁) (w := w)
    (fun _ _ _ _ ↦ hd₁.le) (fun _ _ _ _ ↦ le_rfl) hw_cont
    (fun x hx t ht ↦ ((hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩).add
      (hasDerivAt_id t)).differentiableAt)
    (fun t ht x hx ↦
      ((hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩ x (subset_closure hx)).1).add
        contDiffAt_const)
    (fun t ht x hx ↦
      (((hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩ x
        (frontier_subset_closure hx)).1).differentiableAt (by decide)).add
        (differentiableAt_const t))
    (fun x hx t ht _ ↦ by
      have hdu := hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩
      have hflux0 : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (u y t * (0 : ℝ)) • gradient (fun z ↦ v z t) y) = 0 := by
        ext y i; simp
      have hdiv0 : divVec (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
        simpa using divVec_eq_sum_single (F := 0) (differentiableAt_const 0)
      rw [hflux0, hdiv0] at hdu
      have hdw : HasDerivAt (w x) (d₁ * Laplacian.laplacian (fun y ↦ u y t) x - 0 + (-1) + 1) t :=
        hdu.add (hasDerivAt_id t)
      have hlap_w : Laplacian.laplacian (fun y ↦ w y t) x =
          Laplacian.laplacian (fun y ↦ u y t) x := by
        have hc2 := (hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩ x (subset_closure hx)).1
        have hrew : (fun y ↦ w y t) = (fun y ↦ u y t) + fun _ ↦ t := rfl
        rw [hrew, hc2.laplacian_add contDiffAt_const,
          InnerProductSpace.laplacian_const (c := t), Pi.zero_apply, add_zero]
      rw [hdw.deriv, hlap_w]
      linarith)
    (fun x hx t ht _ ν hν ↦ by
      have hc2 := (hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩ x
        (frontier_subset_closure hx)).1
      have hgw : gradient (fun y ↦ w y t) x = gradient (fun y ↦ u y t) x := by
        have hrew : (fun y ↦ w y t) = (fun y ↦ u y t) + fun _ ↦ t := rfl
        rw [hrew,
          TauCeti.gradient_add (hc2.differentiableAt (by decide)) (differentiableAt_const t)]
        simp [gradient]
      rw [hgw, (hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx t ⟨ht.1, ht.2.trans_lt hT₁_lt⟩ ν hν).1])
    (fun x hx ↦ by
      dsimp [w]
      rw [hsol.2.1 x hx, add_zero])
  have hw_T₁ : u x₀ T₁ + T₁ ≤ 0 := hw_le x₀ (subset_closure hx₀) T₁ ⟨hT₁_pos.le, le_rfl⟩
  have hu_nn : 0 ≤ u x₀ T₁ := hsol.2.2.2.1 x₀ (subset_closure hx₀) T₁ ⟨hT₁_pos.le, hT₁_lt⟩
  linarith

end StandardLeanAxiomsWitnesses

end TauCeti.PDE

end
