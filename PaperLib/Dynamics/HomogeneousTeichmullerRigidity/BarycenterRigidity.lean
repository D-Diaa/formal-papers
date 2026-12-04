module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterDerivative
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzStructure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Barycenter Continuity, Uniform Visual Bounds, and Hyperbolic Geodesic Homotopies

This module establishes the topological, measure-theoretic, and geometric infrastructure linking the
Besson–Courtois–Gallot (BCG) barycenter map to proper homotopy theory and Mostow volume rigidity:

1. **Continuity and Borel measurability of the barycenter** (`TauCeti.isOpen_hasNoHeavyAtom`,
   `TauCeti.continuousOn_barycenter`, `TauCeti.measurable_barycenter_of_hasNoHeavyAtom`) and
   **uniqueness of the `K`-invariant probability measure on `S(V)`**
   (`TauCeti.sphereProbMeasure_eq_of_isInvariant`).
2. **Uniform visual-measure density bound on `UpperHalfSpace E`**
   (`TauCeti.exists_visualMeasure_stereo_le`): there is a constant `C > 0` depending only on `E`
   such that `ν_{cayley p}(stereo '' A) ≤ C · (height p)^(-dim E) · vol(A)` for all measurable
   `A ⊆ E`.
3. **Hyperbolic geodesic straight-line interpolation and horoball convexity**
   (`TauCeti.hypGeodesicInterpHyperboloid`, `TauCeti.hypGeodesicInterp`,
   `TauCeti.continuous_hypGeodesicInterp`, `TauCeti.hypGeodesicInterp_lorentz`,
   `TauCeti.horoball_geodesically_convex`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Pointwise Real

namespace TauCeti

/-! ### 1. Continuity, Measurability, and `K`-Uniqueness of the Barycenter -/

section BarycenterContinuity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The set of probability measures on `S(V)` with no atom of mass `≥ 1/2` is open in the weak
topology. -/
theorem isOpen_hasNoHeavyAtom :
    IsOpen {σ : ProbabilityMeasure (Metric.sphere (0 : V) 1) | HasNoHeavyAtom σ.toMeasure} := by
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  have hball : ∀ θ : Metric.sphere (0 : V) 1, ∃ r : ℝ, 0 < r ∧
      (σ : Measure (Metric.sphere (0 : V) 1)) (Metric.closedBall θ r) < (1 / 2 : ℝ≥0∞) := by
    intro θ
    let f : ℕ → Set (Metric.sphere (0 : V) 1) := fun k ↦ Metric.closedBall θ ((k + 1 : ℝ)⁻¹)
    have hanti : Antitone f := fun m n hmn ↦ Metric.closedBall_subset_closedBall
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
    have hinter : (⋂ k : ℕ, f k) = {θ} := by
      ext η
      simp only [Set.mem_iInter, f, Metric.mem_closedBall, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h k ↦ by rw [h, dist_self]; positivity⟩
      have hd0 : dist η θ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        (Eventually.of_forall h)
      exact dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)
    have htend : Tendsto (fun k ↦ (σ : Measure (Metric.sphere (0 : V) 1)) (f k)) atTop
        (𝓝 ((σ : Measure (Metric.sphere (0 : V) 1)) {θ})) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop
        (fun k ↦ (Metric.isClosed_closedBall.measurableSet).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (hσ θ))).exists
    exact ⟨((k + 1 : ℝ)⁻¹), by positivity, hk⟩
  choose r hr_pos hr_lt using hball
  have hcomp : IsCompact (Set.univ : Set (Metric.sphere (0 : V) 1)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : V) 1)
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun θ ↦ Metric.ball θ (r θ))
    (fun _ ↦ Metric.isOpen_ball) (fun θ _ ↦ Set.mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (hr_pos θ)⟩)
  have hev : ∀ θ ∈ F, ∀ᶠ σ' : ProbabilityMeasure (Metric.sphere (0 : V) 1) in 𝓝 σ,
      σ'.toMeasure (Metric.closedBall θ (r θ)) < (1 / 2 : ℝ≥0∞) := by
    intro θ _
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (L := 𝓝 σ)
      (μs := id) tendsto_id (F := Metric.closedBall θ (r θ)) Metric.isClosed_closedBall
    exact eventually_lt_of_limsup_lt (hlim.trans_lt (hr_lt θ))
  filter_upwards [(Filter.eventually_all_finset F).mpr hev] with σ' hσ' θ
  have hmem : θ ∈ ⋃ η ∈ F, Metric.ball η (r η) := hF (Set.mem_univ θ)
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨η, hηF, hθη⟩ := hmem
  exact (measure_mono (Set.singleton_subset_iff.mpr (Metric.ball_subset_closedBall hθη))).trans_lt
    (hσ' η hηF)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_hyperboloidDist_left (q₀ : hyperboloid V) :
    Continuous (fun q : hyperboloid V ↦ Hyperboloid.hyperboloidDist q₀ q) := by
  have h : (fun q : hyperboloid V ↦ Hyperboloid.hyperboloidDist q₀ q) =
      fun q : hyperboloid V ↦
        Real.log (-lorentzForm (q₀ : ℝ × V) (q : ℝ × V) +
          Real.sqrt ((-lorentzForm (q₀ : ℝ × V) (q : ℝ × V)) ^ 2 - 1)) := funext fun q ↦ by
    rw [Hyperboloid.hyperboloidDist_def, Real.arcosh]
  rw [h]
  have hf : Continuous (fun q : hyperboloid V ↦ -lorentzForm (q₀ : ℝ × V) (q : ℝ × V)) :=
    ((lorentzForm (q₀ : ℝ × V)).continuous.comp continuous_subtype_val).neg
  refine Continuous.log (hf.add (Real.continuous_sqrt.comp ((hf.pow 2).sub continuous_const)))
    fun q ↦ ?_
  have hge1 : 1 ≤ -lorentzForm (q₀ : ℝ × V) (q : ℝ × V) := by
    rw [← Hyperboloid.cosh_hyperboloidDist]; exact Real.one_le_cosh _
  linarith [Real.sqrt_nonneg ((-lorentzForm (q₀ : ℝ × V) (q : ℝ × V)) ^ 2 - 1)]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem isCompact_hyperboloid_closedBall (q₀ : hyperboloid V) (R : ℝ) :
    IsCompact {q : hyperboloid V | Hyperboloid.hyperboloidDist q₀ q ≤ R} := by
  let R₀ : ℝ := Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q₀ + max R 0
  have hsub : {q : hyperboloid V | Hyperboloid.hyperboloidDist q₀ q ≤ R} ⊆
      Hyperboloid.parametrization '' Metric.closedBall (0 : V) (Real.cosh R₀) := by
    intro q hq
    refine ⟨(q : ℝ × V).2, ?_, by
      rw [← Hyperboloid.parametrization_symm_apply]
      exact Hyperboloid.parametrization.apply_symm_apply q⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := Hyperboloid.hyperboloidDist_triangle (hyperboloidBasePoint V) q₀ q
    have hd : Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q ≤ R₀ := by
      have hle : Hyperboloid.hyperboloidDist q₀ q ≤ max R 0 := hq.trans (le_max_left R 0)
      dsimp only [R₀]; linarith
    have hcosh : (q : ℝ × V).1 =
        Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q) := by
      rw [Hyperboloid.cosh_hyperboloidDist]; simp [lorentzForm_apply]
    have hle : ‖(q : ℝ × V).2‖ ≤ (q : ℝ × V).1 := by
      nlinarith [Hyperboloid.time_sq q, Hyperboloid.time_pos q, norm_nonneg (q : ℝ × V).2]
    have hmono : Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q) ≤
        Real.cosh R₀ :=
      Real.cosh_strictMonoOn.monotoneOn (Hyperboloid.hyperboloidDist_nonneg _ _)
        (add_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _) (le_max_right R 0)) hd
    linarith
  have hcomp :
      IsCompact (Hyperboloid.parametrization '' Metric.closedBall (0 : V) (Real.cosh R₀)) :=
    (isCompact_closedBall (0 : V) (Real.cosh R₀)).image Hyperboloid.parametrization.continuous
  exact hcomp.of_isClosed_subset
    (isClosed_le (continuous_hyperboloidDist_left q₀) continuous_const) hsub

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hyperboloidDist_hypGeodesic_self (q₀ : hyperboloid V) (u : HyperboloidTangent q₀)
    (hu : ‖u‖ = 1) (t : ℝ) :
    Hyperboloid.hyperboloidDist q₀ (hypGeodesic q₀ u hu t) = |t| := by
  have hcosh : Real.cosh (Hyperboloid.hyperboloidDist q₀ (hypGeodesic q₀ u hu t)) =
      Real.cosh |t| := by
    rw [Hyperboloid.cosh_hyperboloidDist, Real.cosh_abs]
    change -lorentzForm (q₀ : ℝ × V)
      (Real.cosh t • (q₀ : ℝ × V) + Real.sinh t • (u.val : ℝ × V)) = Real.cosh t
    rw [map_add, map_smul, map_smul, Hyperboloid.lorentzForm_self_eq_neg_one,
      Hyperboloid.lorentzForm_eq_zero_of_mem_tangent q₀ u.val.property, smul_eq_mul, smul_eq_mul]
    ring
  exact Real.cosh_strictMonoOn.injOn (Hyperboloid.hyperboloidDist_nonneg _ _) (abs_nonneg t) hcosh

/-- **Continuity of the hyperbolic barycenter** on the open set of non-heavy-atom probability
measures on `S(V)`. -/
theorem continuousOn_barycenter [Nontrivial V] :
    ContinuousOn
      (fun σ : ProbabilityMeasure (Metric.sphere (0 : V) 1) ↦ barycenter σ.toMeasure)
      {σ | HasNoHeavyAtom σ.toMeasure} := by
  intro σ hσ
  classical
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro U hUopen hq₀U
  let q₀ := barycenter (σ : Measure (Metric.sphere (0 : V) 1))
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧
      ∀ q : hyperboloid V, Hyperboloid.hyperboloidDist q₀ q < ε → q ∈ U := by
    let K : Set (hyperboloid V) := {q | Hyperboloid.hyperboloidDist q₀ q ≤ 1} \ U
    have hK_comp : IsCompact K := (isCompact_hyperboloid_closedBall q₀ 1).diff hUopen
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine ⟨1, zero_lt_one, fun q hq ↦ ?_⟩
      by_contra hqU
      have hmem : q ∈ K := ⟨hq.le, hqU⟩
      rw [hK_emp] at hmem; exact hmem
    · obtain ⟨q₁, hq₁K, hq₁min⟩ := hK_comp.exists_isMinOn hK_ne
        (continuous_hyperboloidDist_left q₀).continuousOn
      have hq₁ne : q₁ ≠ q₀ := fun h ↦ hq₁K.2 (h ▸ hq₀U)
      have hd₁ : 0 < Hyperboloid.hyperboloidDist q₀ q₁ :=
        lt_of_le_of_ne (Hyperboloid.hyperboloidDist_nonneg q₀ q₁)
          fun h ↦ hq₁ne ((Hyperboloid.hyperboloidDist_eq_zero_iff q₀ q₁).mp h.symm).symm
      refine ⟨min 1 (Hyperboloid.hyperboloidDist q₀ q₁), lt_min zero_lt_one hd₁, fun q hq ↦ ?_⟩
      by_contra hqU
      have hmem : q ∈ K := ⟨(hq.trans_le (min_le_left _ _)).le, hqU⟩
      have hle : Hyperboloid.hyperboloidDist q₀ q₁ ≤ Hyperboloid.hyperboloidDist q₀ q :=
        hq₁min hmem
      linarith [hq.trans_le (min_le_right _ _)]
  obtain ⟨ε, hε_pos, hεU⟩ := hε_ex
  let S : Set (hyperboloid V) := {q | Hyperboloid.hyperboloidDist q₀ q = ε}
  have hS_comp : IsCompact S := (isCompact_hyperboloid_closedBall q₀ ε).of_isClosed_subset
    (isClosed_eq (continuous_hyperboloidDist_left q₀) continuous_const) fun _ h ↦ le_of_eq h
  have hS_ne : S.Nonempty := by
    have hdim : 0 < Module.finrank ℝ (HyperboloidTangent q₀) := by
      rw [HyperboloidTangent.finrank_eq]; exact Module.finrank_pos
    have _ : Nontrivial (HyperboloidTangent q₀) := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
    obtain ⟨v, hv⟩ := exists_ne (0 : HyperboloidTangent q₀)
    let u : HyperboloidTangent q₀ := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    refine ⟨hypGeodesic q₀ u hu ε, ?_⟩
    change Hyperboloid.hyperboloidDist q₀ (hypGeodesic q₀ u hu ε) = ε
    rw [hyperboloidDist_hypGeodesic_self, abs_of_pos hε_pos]
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_barycenterPotential (σ : Measure _)).continuousOn
  have hqStar_ne : qStar ≠ q₀ := fun h ↦ by
    have h0 : Hyperboloid.hyperboloidDist q₀ qStar = 0 := by
      rw [h, Hyperboloid.hyperboloidDist_self]
    have hε : Hyperboloid.hyperboloidDist q₀ qStar = ε := hqStar_mem
    linarith
  have hm_gt :
      barycenterPotential (σ : Measure _) q₀ < barycenterPotential (σ : Measure _) qStar := by
    have hle : barycenterPotential (σ : Measure _) q₀ ≤ barycenterPotential (σ : Measure _) qStar :=
      barycenter_isMinOn hσ (Set.mem_univ _)
    refine lt_of_le_of_ne hle fun heq ↦ hqStar_ne ?_
    have hmin : IsMinOn (barycenterPotential (σ : Measure _)) Set.univ qStar := fun r hr ↦ by
      rw [← heq]; exact barycenter_isMinOn hσ hr
    exact (existsUnique_barycenter hσ).unique hmin (barycenter_isMinOn hσ)
  let δ : ℝ := (barycenterPotential (σ : Measure _) qStar -
    barycenterPotential (σ : Measure _) q₀) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have htube : ∀ q : hyperboloid V, ∃ W : Set (hyperboloid V), IsOpen W ∧ q ∈ W ∧
      ∀ q' ∈ W, ∀ θ : Metric.sphere (0 : V) 1, |busemann θ q' - busemann θ q| < δ / 3 := by
    intro q
    let O : Set (Metric.sphere (0 : V) 1 × hyperboloid V) :=
      {x | |busemann x.1 x.2 - busemann x.1 q| < δ / 3}
    have hO_open : IsOpen O := isOpen_lt
      ((continuous_busemann.sub (continuous_busemann.comp
        (continuous_fst.prodMk continuous_const))).abs) continuous_const
    have hsub : (Set.univ : Set (Metric.sphere (0 : V) 1)) ×ˢ ({q} : Set (hyperboloid V)) ⊆ O := by
      rintro ⟨θ, r⟩ ⟨_, rfl⟩; simp [O, hδ_pos]
    have hcompS : IsCompact (Set.univ : Set (Metric.sphere (0 : V) 1)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : V) 1)
    obtain ⟨U₁, W, _, hW_open, hU₁_sub, hqW, hprod⟩ :=
      generalized_tube_lemma hcompS isCompact_singleton hO_open hsub
    exact ⟨W, hW_open, hqW (Set.mem_singleton q),
      fun q' hq' θ ↦ hprod (Set.mk_mem_prod (hU₁_sub (Set.mem_univ θ)) hq')⟩
  choose W hW_open hqW hW_bd using htube
  obtain ⟨F, hF_cov⟩ := hS_comp.elim_finite_subcover W hW_open
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, hqW q⟩)
  have hcont_pot : ∀ r : hyperboloid V,
      Tendsto (fun σ' : ProbabilityMeasure (Metric.sphere (0 : V) 1) ↦
        barycenterPotential σ'.toMeasure r) (𝓝 σ)
        (𝓝 (barycenterPotential σ.toMeasure r)) := by
    intro r
    let bcf : BoundedContinuousFunction (Metric.sphere (0 : V) 1) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun θ ↦ busemann θ r, continuous_busemann.comp (continuous_id.prodMk continuous_const)⟩
        (2 * Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) r) fun θ₁ θ₂ ↦ by
          rw [Real.dist_eq]
          calc |busemann θ₁ r - busemann θ₂ r|
              ≤ |busemann θ₁ r| + |busemann θ₂ r| := abs_sub _ _
            _ ≤ Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) r +
                  Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) r :=
                add_le_add (abs_busemann_le_hyperboloidDist θ₁ r)
                  (abs_busemann_le_hyperboloidDist θ₂ r)
            _ = 2 * Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) r := by ring
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id : Tendsto id (𝓝 σ) (𝓝 σ))) bcf
  have hev_fin : ∀ᶠ σ' : ProbabilityMeasure (Metric.sphere (0 : V) 1) in 𝓝 σ, ∀ r ∈ insert q₀ F,
      |barycenterPotential σ'.toMeasure r - barycenterPotential σ.toMeasure r| < δ / 3 :=
    (Filter.eventually_all_finset (insert q₀ F)).mpr fun r _ ↦ by
      simpa [Real.dist_eq] using (hcont_pot r).eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [isOpen_hasNoHeavyAtom.mem_nhds hσ, hev_fin] with σ' hσ' hpot
  apply hεU
  have hS_gt : ∀ q ∈ S, barycenterPotential (σ' : Measure _) q₀ <
      barycenterPotential (σ' : Measure _) q := by
    intro q hqS
    have hq_mem : q ∈ ⋃ r ∈ F, W r := hF_cov hqS
    simp only [Set.mem_iUnion, exists_prop] at hq_mem
    obtain ⟨r, hrF, hqWr⟩ := hq_mem
    have hdiff : ∀ μ : ProbabilityMeasure (Metric.sphere (0 : V) 1),
        |barycenterPotential (μ : Measure _) q - barycenterPotential (μ : Measure _) r| ≤
          δ / 3 := by
      intro μ
      calc |∫ θ, busemann θ q ∂(μ : Measure _) - ∫ θ, busemann θ r ∂(μ : Measure _)|
          = |∫ θ, (busemann θ q - busemann θ r) ∂(μ : Measure _)| := by
              rw [← integral_sub (integrable_busemann _ q) (integrable_busemann _ r)]
        _ ≤ ∫ θ, |busemann θ q - busemann θ r| ∂(μ : Measure _) :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ : Metric.sphere (0 : V) 1, (δ / 3 : ℝ) ∂(μ : Measure _) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun θ ↦ (hW_bd r q hqWr θ).le)
        _ = δ / 3 := by rw [integral_const, probReal_univ, one_smul]
    have h1 := abs_sub_le_iff.mp (hdiff σ')
    have h2 := abs_sub_le_iff.mp (hdiff σ)
    have h3 := abs_sub_lt_iff.mp (hpot r (Finset.mem_insert_of_mem hrF))
    have h4 := abs_sub_lt_iff.mp (hpot q₀ (Finset.mem_insert_self q₀ F))
    have h5 : barycenterPotential (σ : Measure _) qStar ≤ barycenterPotential (σ : Measure _) q :=
      hqStar_min hqS
    dsimp only [δ] at h1 h2 h3 h4 ⊢
    linarith
  by_contra hge
  push Not at hge
  let q₁ := barycenter (σ' : Measure (Metric.sphere (0 : V) 1))
  let d := Hyperboloid.hyperboloidDist q₀ q₁
  have hd_pos : 0 < d := lt_of_lt_of_le hε_pos hge
  have hne : q₀ ≠ q₁ := fun h ↦ by
    have : d = 0 := by dsimp only [d]; rw [h, Hyperboloid.hyperboloidDist_self]
    linarith
  obtain ⟨u, hu, hγd⟩ := exists_hypGeodesic_connecting hne
  have hγε_mem : hypGeodesic q₀ u hu ε ∈ S := by
    change Hyperboloid.hyperboloidDist q₀ (hypGeodesic q₀ u hu ε) = ε
    rw [hyperboloidDist_hypGeodesic_self, abs_of_pos hε_pos]
  have hlt := hS_gt _ hγε_mem
  have hconv := (hasDerivAt_barycenterPotential_hypGeodesic hσ' q₀ u hu).2.2.convexOn
  have ha_nonneg : 0 ≤ 1 - ε / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr hge)
  have hb_nonneg : 0 ≤ ε / d := div_nonneg hε_pos.le hd_pos.le
  have hab : (1 - ε / d) + ε / d = 1 := by ring
  have hcomb : (1 - ε / d) • (0 : ℝ) + (ε / d) • d = ε := by
    simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ ε hd_pos.ne'
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ d) ha_nonneg hb_nonneg hab
  dsimp only at hineq
  rw [hcomb, hypGeodesic_zero, hγd] at hineq
  have hmin : barycenterPotential (σ' : Measure _) q₁ ≤ barycenterPotential (σ' : Measure _) q₀ :=
    barycenter_isMinOn hσ' (Set.mem_univ q₀)
  simp only [smul_eq_mul] at hineq
  nlinarith

/-- Borel measurability of the extended barycenter map on `ProbabilityMeasure (S(V))`
(defaulting to `hyperboloidBasePoint V` outside the open locus `{HasNoHeavyAtom}`). -/
theorem measurable_barycenter_of_hasNoHeavyAtom [Nontrivial V]
    [DecidablePred fun σ : ProbabilityMeasure (Metric.sphere (0 : V) 1) ↦
      HasNoHeavyAtom σ.toMeasure] :
    Measurable (fun σ : ProbabilityMeasure (Metric.sphere (0 : V) 1) ↦
      if HasNoHeavyAtom σ.toMeasure then barycenter σ.toMeasure
      else hyperboloidBasePoint V) := by
  classical
  let U : Set (ProbabilityMeasure (Metric.sphere (0 : V) 1)) := {σ | HasNoHeavyAtom σ.toMeasure}
  have hU_open : IsOpen U := isOpen_hasNoHeavyAtom
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hcont_sub : Continuous (fun σ : U ↦ barycenter σ.1.toMeasure) :=
    continuousOn_iff_continuous_domRestrict.mp continuousOn_barycenter
  intro s hs
  have hpre : (fun σ : ProbabilityMeasure (Metric.sphere (0 : V) 1) ↦
      if HasNoHeavyAtom σ.toMeasure then barycenter σ.toMeasure
      else hyperboloidBasePoint V) ⁻¹' s =
      (((↑) : U → ProbabilityMeasure (Metric.sphere (0 : V) 1)) ''
        ((fun σ : U ↦ barycenter σ.1.toMeasure) ⁻¹' s)) ∪
      (Uᶜ ∩ if hyperboloidBasePoint V ∈ s then Set.univ else ∅) := by
    ext σ
    by_cases hσ : HasNoHeavyAtom σ.toMeasure
    · simp only [Set.mem_preimage, ite_eq_left hσ, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
        Set.mem_compl_iff, U, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ Or.inl ⟨⟨σ, hσ⟩, h, rfl⟩, by
        rintro (⟨⟨σ', _⟩, h, rfl⟩ | ⟨hnot, _⟩)
        · exact h
        · exact absurd hσ hnot⟩
    · simp only [Set.mem_preimage, ite_eq_right hσ, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
        Set.mem_compl_iff, U, Set.mem_ofPred_eq]
      constructor
      · intro h; right; exact ⟨hσ, by simp [h]⟩
      · rintro (⟨⟨σ', hσ'⟩, _, hEq⟩ | ⟨_, h⟩)
        · exact absurd (hEq ▸ hσ') hσ
        · by_contra hnot; simp [hnot] at h
  rw [hpre]
  refine MeasurableSet.union ?_ (hU_meas.compl.inter (by split_ifs <;> simp))
  exact (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.mpr
    (hcont_sub.measurable hs)

omit [MeasurableSpace V] [BorelSpace V] in
/-- For `2 ≤ Module.finrank ℝ V`, the compact stabilizer `specialLorentzBaseStabilizer V` acts
transitively on the unit sphere `S(V)`. -/
theorem exists_specialLorentzBaseStabilizer_smul_sphere_eq (hdim : 2 ≤ Module.finrank ℝ V)
    (θ₁ θ₂ : Metric.sphere (0 : V) 1) :
    ∃ k : specialLorentzBaseStabilizer V, k.1.1 • θ₁ = θ₂ := by
  have hnorm : ‖(θ₁ : V)‖ = ‖(θ₂ : V)‖ := by
    rw [mem_sphere_zero_iff_norm.mp θ₁.2, mem_sphere_zero_iff_norm.mp θ₂.2]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq hnorm
  rcases OrthochronousLorentz.det_eq_one_or_neg_one (lorentzOfLinearIsometryEquiv R) with h1 | hm1
  · refine ⟨⟨⟨lorentzOfLinearIsometryEquiv R, mem_specialOrthochronousLorentzSubgroup.mpr h1⟩,
        lorentzOfLinearIsometryEquiv_mem_baseStabilizer R⟩,
      Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere, hR])⟩
  · have hθ₂_ne : (θ₂ : V) ≠ 0 := fun h0 ↦ by
      have hn : ‖(θ₂ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hperp_pos : 0 < Module.finrank ℝ (ℝ ∙ (θ₂ : V))ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (θ₂ : V))
      rw [finrank_span_singleton hθ₂_ne] at hsum; omega
    have _ : Nontrivial (ℝ ∙ (θ₂ : V))ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hperp_pos
    obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ (θ₂ : V))ᗮ)
    have hu_ne : (u : V) ≠ 0 := fun h0 ↦ hu (Subtype.ext h0)
    let S : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (u : V))ᗮ.reflection
    have hS_θ₂ : S (θ₂ : V) = (θ₂ : V) := Submodule.reflection_mem_subspace_eq_self <|
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2)
    have hS_det : S.toLinearMap.det = -1 := by
      have hdet := Submodule.det_reflection (ℝ ∙ (u : V))ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hu_ne, pow_one] at hdet
      exact hdet
    let R' : V ≃ₗᵢ[ℝ] V := R.trans S
    have hR'_det : (OrthochronousLorentz.detHom (lorentzOfLinearIsometryEquiv R') : ℝ) = 1 := by
      rw [detHom_lorentzOfLinearIsometryEquiv] at hm1 ⊢
      change (S.toLinearMap.comp R.toLinearMap).det = 1
      rw [LinearMap.det_comp, hS_det, hm1]; ring
    exact ⟨⟨⟨lorentzOfLinearIsometryEquiv R', mem_specialOrthochronousLorentzSubgroup.mpr hR'_det⟩,
        lorentzOfLinearIsometryEquiv_mem_baseStabilizer R'⟩,
      Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere, R', hR, hS_θ₂])⟩

/-- **Uniqueness of the `K`-invariant probability measure on `S(V)`** (`dim V ≥ 2`): any
probability measure invariant under `specialLorentzBaseStabilizer V` equals `sphereProbMeasure V`.
-/
theorem sphereProbMeasure_eq_of_isInvariant (hdim : 2 ≤ Module.finrank ℝ V)
    {μ : Measure (Metric.sphere (0 : V) 1)} [IsProbabilityMeasure μ]
    (hinv : ∀ k : specialLorentzBaseStabilizer V, μ.map (k.1.1 • ·) = μ) :
    μ = sphereProbMeasure V := by
  let K := specialLorentzBaseStabilizer V
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_specialLorentzBaseStabilizer
  let _ : SecondCountableTopology K :=
    ((OrthochronousLorentz.isInducing_toCLM (V := V)).comp
      (IsInducing.subtypeVal.comp IsInducing.subtypeVal)).secondCountableTopology
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let K₀ : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μK : Measure K := Measure.haarMeasure K₀
  have hμK_univ : μK Set.univ = 1 := Measure.haarMeasure_self (K₀ := K₀)
  let _ : IsProbabilityMeasure μK := ⟨hμK_univ⟩
  have hμK_right : ∀ h : K, Measure.map (· * h) μK = μK := fun h ↦ by
    let ν := Measure.map (· * h) μK
    have hcont_r : Continuous (· * h : K → K) := continuous_mul_const h
    have hν_left : ν.IsMulLeftInvariant := ⟨fun g ↦ by
      rw [Measure.map_map (continuous_const_mul g).measurable hcont_r.measurable]
      have hcomp : ((g * ·) ∘ (· * h) : K → K) = (· * h) ∘ (g * ·) := funext fun x ↦ by
        simp [mul_assoc]
      rw [hcomp, ← Measure.map_map hcont_r.measurable (continuous_const_mul g).measurable,
        map_mul_left_eq_self μK g]⟩
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩; rw [Measure.map_apply hcont_r.measurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top μK Set.univ
    have hsc := Measure.isMulLeftInvariant_eq_smul ν μK
    have h1 : ν Set.univ = 1 := by
      rw [Measure.map_apply hcont_r.measurable MeasurableSet.univ, Set.preimage_univ, hμK_univ]
    have hfac : Measure.haarScalarFactor ν μK = 1 := by
      have h := congrArg (fun m : Measure K ↦ m Set.univ) hsc
      simp only [smul_apply, h1, hμK_univ] at h
      have h' : (Measure.haarScalarFactor ν μK : ℝ≥0∞) = 1 := by
        simpa [ENNReal.smul_def, smul_eq_mul] using h.symm
      exact_mod_cast h'
    change ν = μK
    rw [hsc, hfac, one_smul]
  have hact_cont : Continuous (fun p : K × Metric.sphere (0 : V) 1 ↦ p.1.1.1 • p.2) := by
    have h1 : Continuous (fun p : K × Metric.sphere (0 : V) 1 ↦
        (p.1.1.1 : OrthochronousLorentz V)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    exact (OrthochronousLorentz.continuous_smul_sphere).comp (h1.prodMk continuous_snd)
  have hsph_inv : ∀ k : K, (sphereProbMeasure V).map (k.1.1 • ·) = sphereProbMeasure V := fun k ↦ by
    rw [map_sphereProbMeasure_smul]
    have hd : ∀ θ : Metric.sphere (0 : V) 1, ((k.1.1⁻¹) (1, (θ : V))).1 = 1 := fun θ ↦ by
      have hinv_mem : k.1.1⁻¹ ∈ lorentzBaseStabilizer V :=
        Subgroup.inv_mem _ k.2
      rw [mem_lorentzBaseStabilizer_iff] at hinv_mem
      have h0 : ((k.1.1⁻¹) (0, (θ : V))).1 = 0 := lorentzBaseStabilizer_snd_time_zero hinv_mem θ
      have hsplit : ((1 : ℝ), (θ : V)) = (1, 0) + (0, (θ : V)) := by ext <;> simp
      rw [hsplit, map_add, Prod.fst_add, hinv_mem, h0, add_zero]
    have hdens : (fun θ : Metric.sphere (0 : V) 1 ↦
        ENNReal.ofReal ((((k.1.1⁻¹) (1, (θ : V))).1) ^ (-((Module.finrank ℝ V - 1 : ℕ) : ℝ)))) =
        (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) := funext fun θ ↦ by
      rw [hd θ, Real.one_rpow, ENNReal.ofReal_one]; rfl
    rw [hdens, withDensity_one]
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq V zero_le_one
  let θ₀ : Metric.sphere (0 : V) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
  have heval : ∀ (ν : Measure (Metric.sphere (0 : V) 1)) [IsProbabilityMeasure ν],
      (∀ k : K, ν.map (k.1.1 • ·) = ν) →
      ∀ s : Set (Metric.sphere (0 : V) 1), MeasurableSet s →
        ν s = ∫⁻ k : K, s.indicator 1 (k.1.1 • θ₀) ∂μK := by
    intro ν _ hν s hs
    have hmeas_ind : Measurable (fun p : K × Metric.sphere (0 : V) 1 ↦
        s.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) (p.1.1.1 • p.2)) :=
      (measurable_one.indicator hs).comp hact_cont.measurable
    have h1 : ν s = ∫⁻ k : K, ∫⁻ θ, s.indicator 1 (k.1.1 • θ) ∂ν ∂μK := by
      have hinner : ∀ k : K, ∫⁻ θ, s.indicator 1 (k.1.1 • θ) ∂ν = ν s := fun k ↦ by
        rw [← lintegral_map (measurable_one.indicator hs)
          (continuous_smul_sphere_const k.1.1).measurable, hν k, lintegral_indicator_one hs]
      simp_rw [hinner]; rw [lintegral_const, hμK_univ, mul_one]
    rw [h1, lintegral_lintegral_swap hmeas_ind.aemeasurable]
    have hconst : ∀ θ : Metric.sphere (0 : V) 1,
        ∫⁻ k : K, s.indicator 1 (k.1.1 • θ) ∂μK =
          ∫⁻ k : K, s.indicator 1 (k.1.1 • θ₀) ∂μK := fun θ ↦ by
      obtain ⟨h, hh⟩ := exists_specialLorentzBaseStabilizer_smul_sphere_eq hdim θ₀ θ
      rw [← hh]
      let g : K → ℝ≥0∞ := fun k ↦ s.indicator 1 (k.1.1 • θ₀)
      have hg_meas : Measurable g := (measurable_one.indicator hs).comp
        (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable
      have hcomp : (fun k : K ↦ s.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞)
          (k.1.1 • h.1.1 • θ₀)) = fun k ↦ g (k * h) := funext fun k ↦ by
        simp only [g, ← mul_smul]; rfl
      rw [hcomp, ← lintegral_map hg_meas (continuous_mul_const h).measurable, hμK_right h]
    simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
  ext s hs
  rw [heval μ hinv s hs, heval (sphereProbMeasure V) hsph_inv s hs]

end BarycenterContinuity

/-! ### 2. Uniform Visual-Measure Density Bound on `UpperHalfSpace E` -/

section VisualMeasureDensityBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_coe_stereoToSphere (z : E) :
    let r := 1 + ‖z‖ ^ 2
    let L1 : E →L[ℝ] E :=
      (2 / r) • ContinuousLinearMap.id ℝ E -
        ((4 / r ^ 2) • innerSL ℝ z).smulRight z
    let L2 : E →L[ℝ] ℝ := (4 / r ^ 2) • innerSL ℝ z
    HasFDerivAt (fun x : E ↦ (stereoToSphere x : WithLp 2 (E × ℝ)))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (L1.prod L2)) z := by
  intro r L1 L2
  have hr : 0 < r := by positivity
  have hd_nsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have h1 := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    have h2 : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫_ℝ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [h2]
    refine h1.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply,
      smul_apply, smul_eq_mul, real_inner_comm u z]
    ring
  have hd_r : HasFDerivAt (fun x : E ↦ 1 + ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
    (hasFDerivAt_const (1 : ℝ) z).add hd_nsq |>.congr_fderiv (by simp)
  have hd_inv : HasFDerivAt (fun x : E ↦ (1 + ‖x‖ ^ 2)⁻¹) (-(2 / r ^ 2) • innerSL ℝ z) z := by
    refine ((hasDerivAt_inv hr.ne').comp_hasFDerivAt z hd_r).congr_fderiv ?_
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply, div_eq_mul_inv]
    ring
  have hd_two_div : HasFDerivAt (fun x : E ↦ 2 / (1 + ‖x‖ ^ 2))
      (-(4 / r ^ 2) • innerSL ℝ z) z := by
    have h : HasFDerivAt (fun x : E ↦ 2 * (1 + ‖x‖ ^ 2)⁻¹) (-(4 / r ^ 2) • innerSL ℝ z) z :=
      (hd_inv.const_mul (2 : ℝ)).congr_fderiv (by
        ext u
        simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, neg_smul,
          div_eq_mul_inv]
        ring)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp only; rw [div_eq_mul_inv])
  have hd_fst : HasFDerivAt (fun x : E ↦ (2 / (1 + ‖x‖ ^ 2)) • x) L1 z := by
    refine (hd_two_div.smul (hasFDerivAt_id z)).congr_fderiv ?_
    ext u
    simp only [L1, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, neg_smul,
      sub_eq_add_neg, add_comm, id_eq]
    dsimp only [r]; rw [add_comm 1 (‖z‖ ^ 2)]
  have hd_snd : HasFDerivAt (fun x : E ↦ (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) L2 z := by
    have heq : (fun x : E ↦ (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) = fun x ↦ 1 - 2 / (1 + ‖x‖ ^ 2) :=
      funext fun x ↦ by
        have hx : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hx]; ring
    rw [heq]
    refine ((hasFDerivAt_const (1 : ℝ) z).sub hd_two_div).congr_fderiv ?_
    ext u; simp [L2, neg_smul]
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp
    z (hd_fst.prodMk hd_snd)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_fderiv_coe_stereoToSphere (z u₁ u₂ : E) :
    ⟪fderiv ℝ (fun x : E ↦ (stereoToSphere x : WithLp 2 (E × ℝ))) z u₁,
      fderiv ℝ (fun x : E ↦ (stereoToSphere x : WithLp 2 (E × ℝ))) z u₂⟫_ℝ =
      (2 / (1 + ‖z‖ ^ 2)) ^ 2 * ⟪u₁, u₂⟫_ℝ := by
  have hd := hasFDerivAt_coe_stereoToSphere z
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.prod_inner_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right]
  simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm u₁ z]
  have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
  rw [hR]
  have hr : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hr]; ring

/-- **Uniform visual-measure density bound on `UpperHalfSpace E`**: there exists `C > 0`
(depending only on `E`) such that for every `p ∈ UpperHalfSpace E` and every measurable `A ⊆ E`,
`visualMeasure (cayleyToHyperboloid p) (stereoToSphere '' A) ≤ C · (height p)^(-dim E) · vol(A)`.
-/
theorem exists_visualMeasure_stereo_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : UpperHalfSpace E) {A : Set E}, MeasurableSet A →
      visualMeasure (cayleyToHyperboloid p) (stereoToSphere '' A) ≤
        ENNReal.ofReal (C * (UpperHalfSpace.height p)⁻¹ ^ Module.finrank ℝ E) * volume A := by
  let V := WithLp 2 (E × ℝ)
  have _ : Nontrivial V :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  have hdimV : Module.finrank ℝ V - 1 = Module.finrank ℝ E := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ E + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  let Φ : E → V := fun x ↦ (stereoToSphere x : V)
  have hΦ_diff : Differentiable ℝ Φ := fun z ↦ (hasFDerivAt_coe_stereoToSphere z).differentiableAt
  have hΦ_normDet : ∀ z : E, (fderiv ℝ Φ z).toLinearMap.normDet =
      (2 / (1 + ‖z‖ ^ 2)) ^ Module.finrank ℝ E := fun z ↦ by
    let bE := stdOrthonormalBasis ℝ E
    have hpos : 0 < 2 / (1 + ‖z‖ ^ 2) := by positivity
    refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (pow_nonneg hpos.le _)).mp ?_
    have h1 := LinearMap.normDet_sq_eq_det_gram (fderiv ℝ Φ z).toLinearMap bE
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1; rw [h1]
    have hgram : Matrix.gram ℝ (fun i ↦ (fderiv ℝ Φ z).toLinearMap (bE i)) =
        ((2 / (1 + ‖z‖ ^ 2)) ^ 2) • (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ) := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ContinuousLinearMap.coe_coe]
      change ⟪fderiv ℝ (fun x : E ↦ (stereoToSphere x : WithLp 2 (E × ℝ))) z (bE i),
        fderiv ℝ (fun x : E ↦ (stereoToSphere x : WithLp 2 (E × ℝ))) z (bE j)⟫_ℝ = _
      rw [inner_fderiv_coe_stereoToSphere, orthonormal_iff_ite.mp bE.orthonormal i j]
    rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul, ← pow_mul,
      mul_comm 2]
  have hΦ_inj_deriv : ∀ z : E, Function.Injective (fderiv ℝ Φ z) := fun z ↦ by
    have hnd : (fderiv ℝ Φ z).toLinearMap.normDet ≠ 0 := by
      rw [hΦ_normDet z]; positivity
    exact LinearMap.ker_eq_bot.mp (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hnd))
  have hΦ_inj : Function.Injective Φ := fun x y h ↦ stereoToSphere_injective (Subtype.ext h)
  have hvol_univ_pos : 0 < ((volume : Measure V).toSphere Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  let C : ℝ := ((volume : Measure V).toSphere Set.univ).toReal⁻¹ * (2 : ℝ) ^ Module.finrank ℝ E
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr hvol_univ_pos) (by positivity)
  have hbase : ∀ {B : Set E}, MeasurableSet B →
      sphereProbMeasure V (stereoToSphere '' B) ≤ ENNReal.ofReal C * volume B := by
    intro B hB
    have hs_sphere : MeasurableSet (Metric.sphere (0 : V) 1) :=
      (isClosed_sphere (x := (0 : V)) (ε := 1)).measurableSet
    have hemb := MeasurableEmbedding.subtype_coe hs_sphere
    have him : ((↑) : Metric.sphere (0 : V) 1 → V) '' (stereoToSphere '' B) = Φ '' B := by
      rw [Set.image_image]
    change Probability.uniformSphereMeasure V (stereoToSphere '' B) ≤ ENNReal.ofReal C * volume B
    rw [Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul]
    have hmeas_toSph : (volume : Measure V).toSphere (stereoToSphere '' B) =
        ∫⁻ z in B, ENNReal.ofReal (fderiv ℝ Φ z).toLinearMap.normDet ∂volume := by
      rw [toSphere_volume_eq_comap_euclideanHausdorffMeasure, hemb.comap_apply, him, hdimV]
      have harea := lintegral_image_eq_lintegral_normDet_fderiv_mul (f := Φ) hB
        (fun z _ ↦ hΦ_diff z) (fun z _ ↦ hΦ_inj_deriv z) hΦ_inj.injOn (fun _ ↦ (1 : ℝ≥0∞))
      simpa only [setLIntegral_one, mul_one] using harea
    rw [hmeas_toSph]
    have hbd : ∫⁻ z in B, ENNReal.ofReal (fderiv ℝ Φ z).toLinearMap.normDet ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * volume B := by
      calc ∫⁻ z in B, ENNReal.ofReal (fderiv ℝ Φ z).toLinearMap.normDet ∂volume
          ≤ ∫⁻ _ in B, ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) ∂volume := by
              refine setLIntegral_mono' hB fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
              rw [hΦ_normDet z]
              refine pow_le_pow_left₀ (by positivity) ?_ _
              exact div_le_self zero_le_two (by nlinarith [sq_nonneg ‖z‖])
        _ = ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * volume B := by
              rw [setLIntegral_const]
    have hinv_eq : ((volume : Measure V).toSphere Set.univ)⁻¹ =
        ENNReal.ofReal ((volume : Measure V).toSphere Set.univ).toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hvol_univ_pos,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc ((volume : Measure V).toSphere Set.univ)⁻¹ *
          ∫⁻ z in B, ENNReal.ofReal (fderiv ℝ Φ z).toLinearMap.normDet ∂volume
        ≤ ((volume : Measure V).toSphere Set.univ)⁻¹ *
            (ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * volume B) := by
          gcongr
      _ = ENNReal.ofReal C * volume B := by
          rw [← mul_assoc, hinv_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_univ_pos.le)]
  refine ⟨C, hC_pos, fun p A hA ↦ ?_⟩
  let t : ℝ := UpperHalfSpace.height p
  have ht_pos : 0 < t := UpperHalfSpace.height_pos p
  let v : E := (p : WithLp 2 (E × ℝ)).fst
  let g : OrthochronousLorentz V := lorentzSimilarity t ht_pos (LinearIsometryEquiv.refl ℝ E) v
  have hp_eq : g • hyperboloidBasePoint V = cayleyToHyperboloid p := by
    have hsim := cayleyToHyperboloid_similarity t ht_pos (LinearIsometryEquiv.refl ℝ E) v
      (upperHalfSpaceBasePoint (E := E))
    have hpt : UpperHalfSpace.similarity t ht_pos (LinearIsometryEquiv.refl ℝ E) v
        (upperHalfSpaceBasePoint (E := E)) = p := by
      apply UpperHalfSpace.coe_injective
      apply (WithLp.equiv 2 (E × ℝ)).injective
      ext
      · simp [UpperHalfSpace.coe_similarity_apply, coe_upperHalfSpaceBasePoint, v]
      · simp [UpperHalfSpace.coe_similarity_apply, coe_upperHalfSpaceBasePoint,
          UpperHalfSpace.snd_coe, t]
    have hbp : cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) = hyperboloidBasePoint V :=
      Subtype.ext cayleyToHyperboloid_basePoint
    rw [hpt, hbp] at hsim
    exact hsim.symm
  let B : Set E := (fun x : E ↦ t • x + v) ⁻¹' A
  have hB_meas : MeasurableSet B :=
    hA.preimage ((continuous_const.smul continuous_id).add continuous_const).measurable
  have hpre_eq : (fun θ : Metric.sphere (0 : V) 1 ↦ g • θ) ⁻¹' (stereoToSphere '' A) =
      stereoToSphere '' B := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_image, B]
    constructor
    · rintro ⟨a, haA, hga⟩
      have hne : θ ≠ sphereInfinity := fun hinf ↦ by
        dsimp only [g] at hga
        rw [hinf, lorentzSimilarity_smul_sphereInfinity] at hga
        exact stereoToSphere_ne_sphereInfinity a hga
      obtain ⟨z, rfl⟩ := exists_stereoToSphere_eq hne
      dsimp only [g] at hga
      rw [lorentzSimilarity_smul_stereoToSphere] at hga
      have hza : a = t • z + v := stereoToSphere_injective (by simpa using hga)
      exact ⟨z, hza ▸ haA, rfl⟩
    · rintro ⟨z, hzB, rfl⟩
      exact ⟨t • z + v, hzB, by dsimp only [g]; rw [lorentzSimilarity_smul_stereoToSphere]; rfl⟩
  have hvis_eq : visualMeasure (cayleyToHyperboloid p) (stereoToSphere '' A) =
      sphereProbMeasure V (stereoToSphere '' B) := by
    have hmeas_im : MeasurableSet (stereoToSphere '' A) := by
      let invS : Metric.sphere (0 : V) 1 → E := fun θ ↦
        (1 - (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ (θ : V)).2)⁻¹ •
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ (θ : V)).1
      have hinvS_meas : Measurable invS :=
        ((measurable_const.sub (continuous_snd.measurable.comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous.measurable.comp
              measurable_subtype_coe))).inv).smul
          (continuous_fst.measurable.comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous.measurable.comp
              measurable_subtype_coe))
      have hinvS_left : ∀ z : E, invS (stereoToSphere z) = z := fun z ↦ by
        have hr : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
        change (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2))⁻¹ • ((2 / (1 + ‖z‖ ^ 2)) • z) = z
        rw [smul_smul]
        have hcoeff : (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2))⁻¹ * (2 / (1 + ‖z‖ ^ 2)) = 1 := by
          field_simp [hr]; ring
        rw [hcoeff, one_smul]
      have him_eq : stereoToSphere '' A =
          ({(sphereInfinity : Metric.sphere (0 : V) 1)}ᶜ) ∩ (invS ⁻¹' A) := by
        ext θ
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_preimage]
        constructor
        · rintro ⟨z, hzA, rfl⟩
          exact ⟨stereoToSphere_ne_sphereInfinity z, by rwa [hinvS_left z]⟩
        · rintro ⟨hne, hmem⟩
          obtain ⟨z, rfl⟩ := exists_stereoToSphere_eq hne
          rw [hinvS_left z] at hmem
          exact ⟨z, hmem, rfl⟩
      rw [him_eq]
      exact (measurableSet_singleton _).compl.inter (hinvS_meas hA)
    rw [← hp_eq, ← map_visualMeasure_smul g (hyperboloidBasePoint V), visualMeasure_basePoint,
      Measure.map_apply (continuous_smul_sphere_const g).measurable hmeas_im, hpre_eq]
  have hvolB : volume B = ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E) * volume A := by
    have hB_im2 : B = (t⁻¹ : ℝ) • ((fun y : E ↦ y + v) ⁻¹' A) := by
      ext z
      simp only [B, Set.mem_preimage, Set.mem_smul_set]
      refine ⟨fun hz ↦ ⟨t • z, by simpa using hz, by simp [smul_smul, inv_mul_cancel₀ ht_pos.ne']⟩,
        ?_⟩
      rintro ⟨y, hy, rfl⟩
      simpa [smul_smul, mul_inv_cancel₀ ht_pos.ne'] using hy
    rw [hB_im2, Measure.addHaar_smul, measure_preimage_add_right,
      abs_of_pos (pow_pos (inv_pos.mpr ht_pos) _)]
  rw [hvis_eq, ENNReal.ofReal_mul hC_pos.le, mul_assoc, ← hvolB]
  exact hbase hB_meas

end VisualMeasureDensityBound

/-! ### 3. Hyperbolic Geodesic Straight-Line Interpolation and Horoball Convexity -/

section GeodesicHomotopy

/-- Weight `sinh (t * d) / sinh d` (continuously extended by `t` at `d = 0`) used for hyperbolic
geodesic interpolation. -/
def hypGeodesicWeight (t d : ℝ) : ℝ :=
  if d = 0 then t else Real.sinh (t * d) / Real.sinh d

@[simp] theorem hypGeodesicWeight_zero_right (t : ℝ) : hypGeodesicWeight t 0 = t := by
  simp [hypGeodesicWeight]

private theorem hypGeodesicWeight_nonneg {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    0 ≤ hypGeodesicWeight t d := by
  dsimp only [hypGeodesicWeight]
  split_ifs with h
  · exact ht
  · exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht hd)) (Real.sinh_nonneg_iff.mpr hd)

private theorem hypGeodesicWeight_add_le_one {t d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hd : 0 ≤ d) :
    hypGeodesicWeight (1 - t) d + hypGeodesicWeight t d ≤ 1 := by
  dsimp only [hypGeodesicWeight]
  split_ifs with h
  · linarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hsd_pos : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
    rw [← add_div, div_le_one hsd_pos]
    have hadd : Real.sinh d = Real.sinh ((1 - t) * d) * Real.cosh (t * d) +
        Real.cosh ((1 - t) * d) * Real.sinh (t * d) := by
      rw [← Real.sinh_add]; congr 1; ring
    have hs1 : 0 ≤ Real.sinh ((1 - t) * d) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht1) hd)
    have hs2 : 0 ≤ Real.sinh (t * d) := Real.sinh_nonneg_iff.mpr (mul_nonneg ht0 hd)
    have hc1 : 1 ≤ Real.cosh ((1 - t) * d) := Real.one_le_cosh _
    have hc2 : 1 ≤ Real.cosh (t * d) := Real.one_le_cosh _
    nlinarith [hadd]

private theorem hypGeodesicWeight_quad (t d : ℝ) :
    hypGeodesicWeight (1 - t) d ^ 2 + hypGeodesicWeight t d ^ 2 +
      2 * hypGeodesicWeight (1 - t) d * hypGeodesicWeight t d * Real.cosh d = 1 := by
  dsimp only [hypGeodesicWeight]
  split_ifs with h
  · rw [h, Real.cosh_zero]; ring
  · have hsd : Real.sinh d ≠ 0 := by
      intro h0; exact h (Real.sinh_eq_zero.mp h0)
    have hadd : Real.sinh d = Real.sinh ((1 - t) * d) * Real.cosh (t * d) +
        Real.cosh ((1 - t) * d) * Real.sinh (t * d) := by
      rw [← Real.sinh_add]; congr 1; ring
    have hcos : Real.cosh d = Real.cosh ((1 - t) * d) * Real.cosh (t * d) +
        Real.sinh ((1 - t) * d) * Real.sinh (t * d) := by
      rw [← Real.cosh_add]; congr 1; ring
    have h1 := Real.cosh_sq_sub_sinh_sq ((1 - t) * d)
    have h2 := Real.cosh_sq_sub_sinh_sq (t * d)
    field_simp [hsd]
    rw [hadd, hcos]
    linear_combination -Real.sinh ((1 - t) * d) ^ 2 * h2 - Real.sinh (t * d) ^ 2 * h1

private theorem continuous_hypGeodesicWeight :
    Continuous (fun p : ℝ × ℝ ↦ hypGeodesicWeight p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, d₀⟩
  by_cases hd₀ : d₀ = 0
  · subst hd₀
    rw [ContinuousAt, hypGeodesicWeight_zero_right, Metric.tendsto_nhds]
    intro ε hε
    have hsinh_d : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    have hquot : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hsinh_d
      refine h.congr fun u ↦ ?_
      simp [slope_def_field]
    have hpos_rad : 0 < min (1 / 2 : ℝ) (ε / (8 * (|t₀| + 2))) :=
      lt_min (by norm_num) (by positivity)
    have hsin_nhds : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → |Real.sinh u / u - 1| < min (1 / 2)
        (ε / (8 * (|t₀| + 2))) := by
      have hmem := hquot (Metric.ball_mem_nhds (1 : ℝ) hpos_rad)
      rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
      obtain ⟨s, hs, hsub⟩ := hmem
      filter_upwards [hs] with u hu hune
      simpa [Real.dist_eq] using hsub ⟨hu, hune⟩
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hsin_nhds
    let δ : ℝ := min (min (ε / 4) 1) (min r₁ (r₁ / (|t₀| + 2)))
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one)
      (lt_min hr₁_pos (by positivity))
    filter_upwards [Metric.ball_mem_nhds (t₀, (0 : ℝ)) hδ_pos] with ⟨t, d⟩ htd
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at htd
    have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using htd.1
    have hd_dist : |d| < δ := by simpa [Real.dist_eq] using htd.2
    rw [Real.dist_eq]
    by_cases hd : d = 0
    · simp only [hypGeodesicWeight, ite_eq_left hd]
      have h1 : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · simp only [hypGeodesicWeight, ite_eq_right hd]
      have htd_abs : |t * d| < r₁ := by
        have ht_le : |t| ≤ |t₀| + 1 := by
          have h1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
          have := abs_sub_abs_le_abs_sub t t₀; linarith
        have hd_le : |d| < r₁ / (|t₀| + 2) :=
          hd_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_mul]
        calc |t| * |d| ≤ (|t₀| + 1) * |d| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg d)
          _ ≤ (|t₀| + 2) * |d| := by nlinarith [abs_nonneg d]
          _ < (|t₀| + 2) * (r₁ / (|t₀| + 2)) := mul_lt_mul_of_pos_left hd_le (by positivity)
          _ = r₁ := mul_div_cancel₀ r₁ (by positivity)
      have hd_r₁ : |d| < r₁ := hd_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hq_d : |Real.sinh d / d - 1| < min (1 / 2) (ε / (8 * (|t₀| + 2))) :=
        hr₁ (by simpa [Real.dist_eq] using hd_r₁) hd
      have hqd_ge : 1 / 2 ≤ Real.sinh d / d := by
        have := (abs_sub_lt_iff.mp (hq_d.trans_le (min_le_left _ _))).2; linarith
      have hqd_pos : 0 < Real.sinh d / d := by linarith
      have hdiff_t : |t - t₀| < ε / 4 :=
        ht_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have ht_le : |t| ≤ |t₀| + 1 := by
        have h1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        have := abs_sub_abs_le_abs_sub t t₀; linarith
      by_cases ht : t = 0
      · subst ht; simp only [zero_mul, Real.sinh_zero, zero_div, zero_sub, abs_neg]
        simpa using hdiff_t.trans (by linarith)
      · have hq_td : |Real.sinh (t * d) / (t * d) - 1| < min (1 / 2) (ε / (8 * (|t₀| + 2))) :=
          hr₁ (by simpa [Real.dist_eq] using htd_abs) (mul_ne_zero ht hd)
        have hrew : Real.sinh (t * d) / Real.sinh d - t =
            t * ((Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)) /
              (Real.sinh d / d) := by
          have hsd : Real.sinh d ≠ 0 := fun h0 ↦ hd (Real.sinh_eq_zero.mp h0)
          field_simp [hsd, hd, ht]; ring
        have hbd1 : |Real.sinh (t * d) / Real.sinh d - t| < ε / 2 := by
          rw [hrew, abs_div, abs_mul, abs_of_pos hqd_pos]
          have hnum : |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)| <
              ε / (4 * (|t₀| + 2)) := by
            have h1 := hq_td.trans_le (min_le_right _ _)
            have h2 := hq_d.trans_le (min_le_right _ _)
            calc |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)|
                ≤ |Real.sinh (t * d) / (t * d) - 1| + |Real.sinh d / d - 1| := abs_sub _ _
              _ < ε / (8 * (|t₀| + 2)) + ε / (8 * (|t₀| + 2)) := add_lt_add h1 h2
              _ = ε / (4 * (|t₀| + 2)) := by
                  have hne : (|t₀| + 2 : ℝ) ≠ 0 := by positivity
                  field_simp [hne]; ring
          have hmul : |t| * |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)| <
              ε / 4 := by
            calc |t| * |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)|
                ≤ (|t₀| + 1) * |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)| :=
                  mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
              _ ≤ (|t₀| + 2) * |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)| := by
                  nlinarith [abs_nonneg ((Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1))]
              _ < (|t₀| + 2) * (ε / (4 * (|t₀| + 2))) :=
                  mul_lt_mul_of_pos_left hnum (by positivity)
              _ = ε / 4 := by field_simp [show (|t₀| + 2 : ℝ) ≠ 0 by positivity]
          have hdiv : |t| * |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)| /
              (Real.sinh d / d) ≤
              |t| * |(Real.sinh (t * d) / (t * d) - 1) - (Real.sinh d / d - 1)| / (1 / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (by norm_num) hqd_ge
          linarith
        calc |Real.sinh (t * d) / Real.sinh d - t₀|
            ≤ |Real.sinh (t * d) / Real.sinh d - t| + |t - t₀| := abs_sub_le _ _ _
          _ < ε / 2 + ε / 4 := add_lt_add hbd1 hdiff_t
          _ < ε := by linarith
  · have hev : (fun p : ℝ × ℝ ↦ hypGeodesicWeight p.1 p.2) =ᶠ[𝓝 (t₀, d₀)]
        fun p ↦ Real.sinh (p.1 * p.2) / Real.sinh p.2 := by
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hd₀] with p hp
      exact ite_eq_right hp
    have hnum : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sinh (p.1 * p.2)) (t₀, d₀) :=
      (Real.continuous_sinh.comp (continuous_fst.mul continuous_snd)).continuousAt
    have hden : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sinh p.2) (t₀, d₀) :=
      (Real.continuous_sinh.comp continuous_snd).continuousAt
    exact (hnum.div hden fun h ↦ hd₀ (Real.sinh_eq_zero.mp h)).congr_of_eventuallyEq hev

section HyperboloidInterp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Hyperbolic geodesic straight-line interpolation** on `hyperboloid V`:
for `t ∈ [0, 1]`, returns the point at fraction `t` along the unique geodesic from `x` to `y`. -/
def hypGeodesicInterpHyperboloid (x y : hyperboloid V) (t : unitInterval) : hyperboloid V :=
  let d := Hyperboloid.hyperboloidDist x y
  let a := hypGeodesicWeight (1 - (t : ℝ)) d
  let b := hypGeodesicWeight (t : ℝ) d
  ⟨a • (x : ℝ × V) + b • (y : ℝ × V), by
    have hd : 0 ≤ d := Hyperboloid.hyperboloidDist_nonneg x y
    have ha : 0 ≤ a := hypGeodesicWeight_nonneg (sub_nonneg.mpr t.2.2) hd
    have hb : 0 ≤ b := hypGeodesicWeight_nonneg t.2.1 hd
    have hquad : a ^ 2 + b ^ 2 + 2 * a * b * Real.cosh d = 1 := hypGeodesicWeight_quad (t : ℝ) d
    have hxy : -lorentzForm (x : ℝ × V) (y : ℝ × V) = Real.cosh d :=
      Hyperboloid.cosh_hyperboloidDist x y |>.symm
    have hmink : minkowskiNormSq (a • (x : ℝ × V) + b • (y : ℝ × V)) = 1 := by
      have hform : lorentzForm (a • (x : ℝ × V) + b • (y : ℝ × V))
          (a • (x : ℝ × V) + b • (y : ℝ × V)) = -1 := by
        simp only [map_add, map_smul, add_apply, smul_apply,
          Hyperboloid.lorentzForm_self_eq_neg_one, lorentzForm_comm (y : ℝ × V) (x : ℝ × V),
          smul_eq_mul]
        have hl : lorentzForm (x : ℝ × V) (y : ℝ × V) = -Real.cosh d := by linarith
        rw [hl]
        nlinarith [hquad]
      rw [lorentzForm_self] at hform; linarith
    have htime : 0 < (a • (x : ℝ × V) + b • (y : ℝ × V)).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hx : 0 < (x : ℝ × V).1 := Hyperboloid.time_pos x
      have hy : 0 < (y : ℝ × V).1 := Hyperboloid.time_pos y
      have hab_pos : 0 < a + b := by
        by_contra hle; push Not at hle
        have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        rw [ha0, hb0] at hquad; norm_num at hquad
      rcases lt_or_eq_of_le ha with ha_pos | ha0
      · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
      · have hb_pos : 0 < b := by linarith
        linarith [mul_nonneg ha hx.le, mul_pos hb_pos hy]
    exact mem_hyperboloid.mpr ⟨htime, hmink⟩⟩

@[simp] theorem hypGeodesicInterpHyperboloid_zero (x y : hyperboloid V) :
    hypGeodesicInterpHyperboloid x y 0 = x := by
  apply Subtype.ext
  change hypGeodesicWeight (1 - 0) (Hyperboloid.hyperboloidDist x y) • (x : ℝ × V) +
    hypGeodesicWeight 0 (Hyperboloid.hyperboloidDist x y) • (y : ℝ × V) = (x : ℝ × V)
  have ha : hypGeodesicWeight (1 - 0) (Hyperboloid.hyperboloidDist x y) = 1 := by
    simp only [sub_zero, hypGeodesicWeight, one_mul]
    split_ifs with h
    · rfl
    · exact div_self fun h0 ↦ h (Real.sinh_eq_zero.mp h0)
  have hb : hypGeodesicWeight 0 (Hyperboloid.hyperboloidDist x y) = 0 := by
    simp [hypGeodesicWeight]
  rw [ha, hb, one_smul, zero_smul, add_zero]

@[simp] theorem hypGeodesicInterpHyperboloid_one (x y : hyperboloid V) :
    hypGeodesicInterpHyperboloid x y 1 = y := by
  apply Subtype.ext
  change hypGeodesicWeight (1 - 1) (Hyperboloid.hyperboloidDist x y) • (x : ℝ × V) +
    hypGeodesicWeight 1 (Hyperboloid.hyperboloidDist x y) • (y : ℝ × V) = (y : ℝ × V)
  have ha : hypGeodesicWeight (1 - 1) (Hyperboloid.hyperboloidDist x y) = 0 := by
    simp [hypGeodesicWeight]
  have hb : hypGeodesicWeight 1 (Hyperboloid.hyperboloidDist x y) = 1 := by
    simp only [hypGeodesicWeight, one_mul]
    split_ifs with h
    · rfl
    · exact div_self fun h0 ↦ h (Real.sinh_eq_zero.mp h0)
  rw [ha, hb, zero_smul, one_smul, zero_add]

theorem hypGeodesicInterpHyperboloid_smul (g : OrthochronousLorentz V) (x y : hyperboloid V)
    (t : unitInterval) :
    hypGeodesicInterpHyperboloid (g • x) (g • y) t =
      g • hypGeodesicInterpHyperboloid x y t := by
  apply Subtype.ext
  simp only [hypGeodesicInterpHyperboloid, OrthochronousLorentz.hyperboloidDist_smul,
    OrthochronousLorentz.coe_smul_hyperboloid, map_add, map_smul]

theorem continuous_hypGeodesicInterpHyperboloid :
    Continuous (fun p : unitInterval × hyperboloid V × hyperboloid V ↦
      hypGeodesicInterpHyperboloid p.2.1 p.2.2 p.1) := by
  have hdist : Continuous (fun p : unitInterval × hyperboloid V × hyperboloid V ↦
      Hyperboloid.hyperboloidDist p.2.1 p.2.2) := by
    have heq : (fun p : unitInterval × hyperboloid V × hyperboloid V ↦
        Hyperboloid.hyperboloidDist p.2.1 p.2.2) =
        fun p ↦ Real.log (-lorentzForm (p.2.1 : ℝ × V) (p.2.2 : ℝ × V) +
          Real.sqrt ((-lorentzForm (p.2.1 : ℝ × V) (p.2.2 : ℝ × V)) ^ 2 - 1)) :=
      funext fun p ↦ by rw [Hyperboloid.hyperboloidDist_def, Real.arcosh]
    rw [heq]
    have hf : Continuous (fun p : unitInterval × hyperboloid V × hyperboloid V ↦
        -lorentzForm (p.2.1 : ℝ × V) (p.2.2 : ℝ × V)) :=
      ((lorentzForm (E := V)).continuous₂.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).neg
    refine Continuous.log (hf.add (Real.continuous_sqrt.comp ((hf.pow 2).sub continuous_const)))
      fun p ↦ ?_
    have hge1 : 1 ≤ -lorentzForm (p.2.1 : ℝ × V) (p.2.2 : ℝ × V) := by
      rw [← Hyperboloid.cosh_hyperboloidDist]; exact Real.one_le_cosh _
    linarith [Real.sqrt_nonneg ((-lorentzForm (p.2.1 : ℝ × V) (p.2.2 : ℝ × V)) ^ 2 - 1)]
  refine Continuous.subtype_mk ?_ _
  have ha : Continuous (fun p : unitInterval × hyperboloid V × hyperboloid V ↦
      hypGeodesicWeight (1 - (p.1 : ℝ)) (Hyperboloid.hyperboloidDist p.2.1 p.2.2)) :=
    continuous_hypGeodesicWeight.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk hdist)
  have hb : Continuous (fun p : unitInterval × hyperboloid V × hyperboloid V ↦
      hypGeodesicWeight (p.1 : ℝ) (Hyperboloid.hyperboloidDist p.2.1 p.2.2)) :=
    continuous_hypGeodesicWeight.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk hdist)
  exact (ha.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
    (hb.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

end HyperboloidInterp

section UpperHalfSpaceInterp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hyperbolic geodesic straight-line interpolation** on `UpperHalfSpace E`. -/
def hypGeodesicInterp (p q : UpperHalfSpace E) (t : unitInterval) : UpperHalfSpace E :=
  hyperboloidToUpperHalfSpace
    (hypGeodesicInterpHyperboloid (cayleyToHyperboloid p) (cayleyToHyperboloid q) t)

@[simp] theorem hypGeodesicInterp_zero (p q : UpperHalfSpace E) :
    hypGeodesicInterp p q 0 = p := by
  simp [hypGeodesicInterp]

@[simp] theorem hypGeodesicInterp_one (p q : UpperHalfSpace E) :
    hypGeodesicInterp p q 1 = q := by
  simp [hypGeodesicInterp]

theorem hypGeodesicInterp_lorentz (g : OrthochronousLorentz (WithLp 2 (E × ℝ)))
    (p q : UpperHalfSpace E) (t : unitInterval) :
    hypGeodesicInterp (lorentzToUpperHalfSpaceIsom g p) (lorentzToUpperHalfSpaceIsom g q) t =
      lorentzToUpperHalfSpaceIsom g (hypGeodesicInterp p q t) := by
  simp only [hypGeodesicInterp, lorentzToUpperHalfSpaceIsom_apply,
    cayley_hyperboloidToUpperHalfSpace, hypGeodesicInterpHyperboloid_smul]

theorem continuous_hypGeodesicInterp :
    Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      hypGeodesicInterp x.2.1 x.2.2 x.1) := by
  let V := WithLp 2 (E × ℝ)
  have hcay : Continuous (cayleyToHyperboloid (E := E)) := cayleyHomeomorph.continuous
  have hinv : Continuous (hyperboloidToUpperHalfSpace (E := E)) := cayleyHomeomorph.symm.continuous
  have hx : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      (cayleyToHyperboloid x.2.1 : ℝ × V)) :=
    continuous_subtype_val.comp (hcay.comp (continuous_fst.comp continuous_snd))
  have hy : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      (cayleyToHyperboloid x.2.2 : ℝ × V)) :=
    continuous_subtype_val.comp (hcay.comp (continuous_snd.comp continuous_snd))
  have hfst : Continuous (fun v : V ↦ v.fst) := (WithLp.fstL 2 ℝ E ℝ).continuous
  have hsnd : Continuous (fun v : V ↦ v.snd) := (WithLp.sndL 2 ℝ E ℝ).continuous
  have hform : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      -lorentzForm (cayleyToHyperboloid x.2.1 : ℝ × V) (cayleyToHyperboloid x.2.2 : ℝ × V)) := by
    have heq : (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
        -lorentzForm (cayleyToHyperboloid x.2.1 : ℝ × V) (cayleyToHyperboloid x.2.2 : ℝ × V)) =
        fun x ↦ (cayleyToHyperboloid x.2.1 : ℝ × V).1 * (cayleyToHyperboloid x.2.2 : ℝ × V).1 -
          (⟪(cayleyToHyperboloid x.2.1 : ℝ × V).2.fst,
              (cayleyToHyperboloid x.2.2 : ℝ × V).2.fst⟫_ℝ +
            (cayleyToHyperboloid x.2.2 : ℝ × V).2.snd *
              (cayleyToHyperboloid x.2.1 : ℝ × V).2.snd) := funext fun x ↦ by
      rw [lorentzForm_apply, WithLp.prod_inner_apply]
      have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
      rw [hR]
      dsimp only [WithLp.fst, WithLp.snd]
      ring
    rw [heq]
    exact ((continuous_fst.comp hx).mul (continuous_fst.comp hy)).sub
      (((hfst.comp (continuous_snd.comp hx)).inner (hfst.comp (continuous_snd.comp hy))).add
        ((hsnd.comp (continuous_snd.comp hy)).mul (hsnd.comp (continuous_snd.comp hx))))
  have hdist : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x.2.1) (cayleyToHyperboloid x.2.2)) := by
    have heq : (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
        Hyperboloid.hyperboloidDist (cayleyToHyperboloid x.2.1) (cayleyToHyperboloid x.2.2)) =
        fun x ↦ Real.log (-lorentzForm (cayleyToHyperboloid x.2.1 : ℝ × V)
            (cayleyToHyperboloid x.2.2 : ℝ × V) +
          Real.sqrt ((-lorentzForm (cayleyToHyperboloid x.2.1 : ℝ × V)
            (cayleyToHyperboloid x.2.2 : ℝ × V)) ^ 2 - 1)) := funext fun x ↦ by
      rw [Hyperboloid.hyperboloidDist_def, Real.arcosh]
    rw [heq]
    refine Continuous.log
      (hform.add (Real.continuous_sqrt.comp ((hform.pow 2).sub continuous_const))) fun x ↦ ?_
    have hge1 : 1 ≤ -lorentzForm (cayleyToHyperboloid x.2.1 : ℝ × V)
        (cayleyToHyperboloid x.2.2 : ℝ × V) := by
      rw [← Hyperboloid.cosh_hyperboloidDist]; exact Real.one_le_cosh _
    linarith [Real.sqrt_nonneg ((-lorentzForm (cayleyToHyperboloid x.2.1 : ℝ × V)
      (cayleyToHyperboloid x.2.2 : ℝ × V)) ^ 2 - 1)]
  have ha : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      hypGeodesicWeight (1 - (x.1 : ℝ))
        (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x.2.1) (cayleyToHyperboloid x.2.2))) :=
    continuous_hypGeodesicWeight.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk hdist)
  have hb : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      hypGeodesicWeight (x.1 : ℝ)
        (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x.2.1) (cayleyToHyperboloid x.2.2))) :=
    continuous_hypGeodesicWeight.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk hdist)
  have hFG : Continuous (fun x : unitInterval × UpperHalfSpace E × UpperHalfSpace E ↦
      hypGeodesicInterpHyperboloid (cayleyToHyperboloid x.2.1)
        (cayleyToHyperboloid x.2.2) x.1) :=
    ((ha.smul hx).add (hb.smul hy)).subtype_mk _
  exact hinv.comp hFG

private theorem neg_lorentzForm_cayley_sphereInfinity (p : UpperHalfSpace E) :
    -lorentzForm (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ))
        (1, ((sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) =
      (UpperHalfSpace.height p)⁻¹ := by
  let q := UpperHalfSpace.inversion (0 : E) 1 one_ne_zero p
  have hJ : lorentzUnitInversion (E := E)
        (1, ((sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) =
      (1, (stereoToSphere (0 : E) : WithLp 2 (E × ℝ))) := by
    rw [lorentzUnitInversion_apply, coe_stereoToSphere]
    refine Prod.ext rfl ?_
    apply (WithLp.ext_iff 2).mpr
    simp [coe_sphereInfinity]
  have hq_cay : (cayleyToHyperboloid q : ℝ × WithLp 2 (E × ℝ)) =
      lorentzUnitInversion (E := E) (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ)) := by
    have h := cayleyToHyperboloid_unitInversion p
    exact congrArg Subtype.val h
  have hform : -lorentzForm (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ))
        (1, ((sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) =
      -lorentzForm (cayleyToHyperboloid q : ℝ × WithLp 2 (E × ℝ))
        (1, (stereoToSphere (0 : E) : WithLp 2 (E × ℝ))) := by
    rw [hq_cay, ← hJ, (lorentzUnitInversion (E := E)).lorentzForm_map]
  rw [hform, neg_lorentzForm_cayley_stereo q 0]
  have ht : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
  have hsnd : (p : WithLp 2 (E × ℝ)).snd = UpperHalfSpace.height p := UpperHalfSpace.snd_coe p
  have hdist_sq : ‖(p : WithLp 2 (E × ℝ))‖ ^ 2 =
      ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp [hsnd]
  have hr2 : 0 < ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2 := by positivity
  have hq_coe : (q : WithLp 2 (E × ℝ)) =
      (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2)⁻¹ •
        (p : WithLp 2 (E × ℝ)) := by
    dsimp only [q]
    rw [UpperHalfSpace.coe_inversion_apply]
    have hzero : WithLp.toLp 2 ((0 : E), (0 : ℝ)) = 0 := rfl
    simp [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, hzero, dist_zero_right, hdist_sq]
  have hq_fst : (q : WithLp 2 (E × ℝ)).fst =
      (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2)⁻¹ •
        (p : WithLp 2 (E × ℝ)).fst := congrArg WithLp.fst hq_coe
  have hq_ht : UpperHalfSpace.height q =
      (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2)⁻¹ *
        UpperHalfSpace.height p := by
    rw [← UpperHalfSpace.snd_coe q, congrArg WithLp.snd hq_coe]
    simp [hsnd]
  rw [sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_one, hq_fst, hq_ht, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr2)]
  field_simp [ht.ne', hr2.ne']

/-- **Horoball geodesic convexity** in `UpperHalfSpace E`: if `R < height p` and `R < height q`,
then `R < height (hypGeodesicInterp p q t)` for all `t ∈ [0, 1]`. -/
theorem horoball_geodesically_convex {R : ℝ} (hR : 0 < R) {p q : UpperHalfSpace E}
    (hp : R < UpperHalfSpace.height p) (hq : R < UpperHalfSpace.height q) (t : unitInterval) :
    R < UpperHalfSpace.height (hypGeodesicInterp p q t) := by
  set z := hypGeodesicInterp p q t
  have hz_pos : 0 < UpperHalfSpace.height z := UpperHalfSpace.height_pos z
  suffices hinv : (UpperHalfSpace.height z)⁻¹ < R⁻¹ by
    exact (inv_lt_inv₀ hz_pos hR).mp hinv
  have hinv_eq : (UpperHalfSpace.height z)⁻¹ =
      -lorentzForm (cayleyToHyperboloid z : ℝ × WithLp 2 (E × ℝ))
        (1, ((sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) :=
    (neg_lorentzForm_cayley_sphereInfinity z).symm
  rw [hinv_eq]
  have hcz : cayleyToHyperboloid z =
      hypGeodesicInterpHyperboloid (cayleyToHyperboloid p) (cayleyToHyperboloid q) t :=
    cayley_hyperboloidToUpperHalfSpace _
  rw [hcz]
  set d := Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q)
  set a := hypGeodesicWeight (1 - (t : ℝ)) d
  set b := hypGeodesicWeight (t : ℝ) d
  have hd : 0 ≤ d := Hyperboloid.hyperboloidDist_nonneg _ _
  have ha : 0 ≤ a := hypGeodesicWeight_nonneg (sub_nonneg.mpr t.2.2) hd
  have hb : 0 ≤ b := hypGeodesicWeight_nonneg t.2.1 hd
  have hab : a + b ≤ 1 := hypGeodesicWeight_add_le_one t.2.1 t.2.2 hd
  have hlin : -lorentzForm (hypGeodesicInterpHyperboloid (cayleyToHyperboloid p)
        (cayleyToHyperboloid q) t : ℝ × WithLp 2 (E × ℝ))
        (1, ((sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) =
      a * (UpperHalfSpace.height p)⁻¹ + b * (UpperHalfSpace.height q)⁻¹ := by
    change -lorentzForm (a • (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ)) +
        b • (cayleyToHyperboloid q : ℝ × WithLp 2 (E × ℝ)))
      (1, ((sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) = _
    rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      neg_add, ← mul_neg, ← mul_neg, neg_lorentzForm_cayley_sphereInfinity p,
      neg_lorentzForm_cayley_sphereInfinity q]
  rw [hlin]
  have hp' : (UpperHalfSpace.height p)⁻¹ < R⁻¹ :=
    (inv_lt_inv₀ (UpperHalfSpace.height_pos p) hR).mpr hp
  have hq' : (UpperHalfSpace.height q)⁻¹ < R⁻¹ :=
    (inv_lt_inv₀ (UpperHalfSpace.height_pos q) hR).mpr hq
  have hmax : max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ < R⁻¹ := max_lt hp' hq'
  have hmax_pos : 0 < max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ :=
    lt_of_lt_of_le (inv_pos.mpr (UpperHalfSpace.height_pos p)) (le_max_left _ _)
  calc a * (UpperHalfSpace.height p)⁻¹ + b * (UpperHalfSpace.height q)⁻¹
      ≤ a * max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ +
          b * max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = (a + b) * max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ := by ring
    _ ≤ 1 * max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ :=
        mul_le_mul_of_nonneg_right hab hmax_pos.le
    _ = max (UpperHalfSpace.height p)⁻¹ (UpperHalfSpace.height q)⁻¹ := one_mul _
    _ < R⁻¹ := hmax

end UpperHalfSpaceInterp

end GeodesicHomotopy

end TauCeti
