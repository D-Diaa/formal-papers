module

public import PaperLib.Probability.StochasticCalculus.KadotaShepp
public import TauCeti.Probability.BrownianMotion.UsualFiltration
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Process.HittingTime

/-!
# Yershov's Path-Space Equivalence Theorem for Non-Anticipative Itô Processes

This module formalizes Yershov's equivalence theorem on mutual absolute continuity of path laws
on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` for Itô processes driven by non-anticipative path functionals of
continuous Brownian motion over a finite horizon `T : ℝ≥0`:

1. **Path-space truncation and progressivity** (`ProbabilityTheory.truncateContinuousPath`,
   `ProbabilityTheory.IsNonAnticipativePathFunctional`,
   `ProbabilityTheory.isProgressive_pathFunctional`): truncates continuous paths on `[0, T]` at any
   time `t : ℝ≥0`, characterizes non-anticipative path functionals `γ` via invariance under
   truncation, and proves that `γ s (continuousPathMap T X ω) · 1_{[0, T]}(s)` is `ℱ`-progressive
   for any `ℱ`-adapted process `X` with everywhere continuous sample paths on `[0, T]`.
2. **Reciprocal Girsanov Radon–Nikodym density and Yershov's equivalence theorem**
   (`ProbabilityTheory.yershov_rnDeriv_backward`, `ProbabilityTheory.yershov_equivalent`): if `W`
   is a continuous `(ℱ, P)`-Brownian motion, `γ` is jointly Borel measurable and non-anticipative,
   `X` is adapted on `[0, T]` with almost surely continuous paths solving
   `X_t = W_t + ∫_0^t γ(s, X) ds` for `t ∈ [0, T]`, and both `∫_0^T γ(s, X)^2 ds < ∞` and
   `∫_0^T γ(s, W)^2 ds < ∞` hold `P`-almost surely, then `continuousPathLaw P T W` is pushed
   forward from `X` weighted by the Doléans–Dade stochastic exponential of `-ξ_pred`, and
   `continuousPathLaw P T X` and `continuousPathLaw P T W` are mutually absolutely continuous.
3. **State-dependent corollary and Ornstein–Uhlenbeck witness**
   (`ProbabilityTheory.yershov_state_equivalent`, `ProbabilityTheory.exists_yershov_witness`):
   specializes Yershov's theorem to Markovian drifts `b(X_s)` for arbitrary Borel measurable
   `b : ℝ → ℝ`, and exhibits a canonical Wiener-space Ornstein–Uhlenbeck realization (`b(x) = -x`)
   with equivalent yet distinct path laws.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.truncateContinuousPath`, `ProbabilityTheory.truncateContinuousPath_def`,
  `ProbabilityTheory.truncateContinuousPath_apply`
* `ProbabilityTheory.IsNonAnticipativePathFunctional`,
  `ProbabilityTheory.isNonAnticipativePathFunctional_def`,
  `ProbabilityTheory.isNonAnticipativePathFunctional_iff`
* `ProbabilityTheory.isProgressive_pathFunctional`
* `ProbabilityTheory.yershov_rnDeriv_backward`
* `ProbabilityTheory.yershov_equivalent`
* `ProbabilityTheory.yershov_state_equivalent`
* `ProbabilityTheory.exists_yershov_witness`
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Path-space truncation and progressivity of non-anticipative functionals -/

section NonAnticipativePathFunctional

/-- Truncates a continuous path `y : C(Set.Icc (0 : ℝ≥0) T, ℝ)` at time `t : ℝ≥0` by evaluating
`y` at `min r t` for each `r ∈ Set.Icc (0 : ℝ≥0) T`. -/
noncomputable def truncateContinuousPath (T t : ℝ≥0) (y : C(Set.Icc (0 : ℝ≥0) T, ℝ)) :
    C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  y.comp ⟨fun r : Set.Icc (0 : ℝ≥0) T ↦
    ⟨min r.1 t, ⟨zero_le, (min_le_left _ _).trans r.2.2⟩⟩,
    Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _⟩

/-- Definitional unfolding lemma for `ProbabilityTheory.truncateContinuousPath`. -/
theorem truncateContinuousPath_def (T t : ℝ≥0) :
    truncateContinuousPath T t = fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      y.comp ⟨fun r : Set.Icc (0 : ℝ≥0) T ↦
        ⟨min r.1 t, ⟨zero_le, (min_le_left _ _).trans r.2.2⟩⟩,
        Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _⟩ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.truncateContinuousPath`. -/
@[simp, grind =]
theorem truncateContinuousPath_apply (T t : ℝ≥0) (y : C(Set.Icc (0 : ℝ≥0) T, ℝ))
    (r : Set.Icc (0 : ℝ≥0) T) :
    truncateContinuousPath T t y r =
      y ⟨min r.1 t, ⟨zero_le, (min_le_left _ _).trans r.2.2⟩⟩ := by rfl

/-- A path functional `γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ` is non-anticipative on `[0, T]`
if `γ s y₁ = γ s y₂` whenever `s ∈ [0, T]` and `y₁, y₂` agree on `[0, s]`. -/
def IsNonAnticipativePathFunctional (T : ℝ≥0)
    (γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ y₁ y₂ : C(Set.Icc (0 : ℝ≥0) T, ℝ),
    (∀ r : Set.Icc (0 : ℝ≥0) T, r.1 ≤ s → y₁ r = y₂ r) → γ s y₁ = γ s y₂

/-- Definitional unfolding lemma for `ProbabilityTheory.IsNonAnticipativePathFunctional`. -/
theorem isNonAnticipativePathFunctional_def (T : ℝ≥0)
    (γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ) :
    IsNonAnticipativePathFunctional T γ ↔
      ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ y₁ y₂ : C(Set.Icc (0 : ℝ≥0) T, ℝ),
        (∀ r : Set.Icc (0 : ℝ≥0) T, r.1 ≤ s → y₁ r = y₂ r) → γ s y₁ = γ s y₂ := by rfl

/-- A path functional `γ` is non-anticipative on `[0, T]` if and only if for every `s ∈ [0, T]`
and continuous path `y`, `γ s y` equals `γ s (truncateContinuousPath T s y)`. -/
theorem isNonAnticipativePathFunctional_iff (T : ℝ≥0)
    (γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ) :
    IsNonAnticipativePathFunctional T γ ↔
      ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ y : C(Set.Icc (0 : ℝ≥0) T, ℝ),
        γ s y = γ s (truncateContinuousPath T s y) := by
  refine ⟨fun h s hs y ↦ h s hs y (truncateContinuousPath T s y) fun r hr ↦ ?_,
    fun h s hs y₁ y₂ heq ↦ ?_⟩
  · rw [truncateContinuousPath_apply]
    congr 1; exact Subtype.ext (min_eq_left hr).symm
  · rw [h s hs y₁, h s hs y₂]
    congr 1; ext r
    exact heq ⟨min r.1 s, ⟨zero_le, (min_le_left _ _).trans r.2.2⟩⟩ (min_le_right r.1 s)

/-- Any jointly Borel measurable, non-anticipative path functional evaluated on an `ℱ`-adapted
process `X` with everywhere continuous paths on `[0, T]` defines an `ℱ`-progressive process
when truncated to `[0, T]`. -/
theorem isProgressive_pathFunctional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ}
    (hγ_meas : Measurable (Function.uncurry γ))
    (hγ_nonant : IsNonAnticipativePathFunctional T γ)
    (hX_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    IsProgressive ℱ (fun s ω ↦ if s ≤ T then γ s (continuousPathMap T X ω) else 0) := by
  let Y : ℝ≥0 → Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
    fun s ω ↦ truncateContinuousPath T (min s T) (continuousPathMap T X ω)
  have hY_adapt : Adapted ℱ Y := by
    intro s
    let _ : MeasurableSpace Ω := ℱ s
    refine ContinuousMap.measurable_iff_eval.mpr fun r ↦ ?_
    have hev : (fun ω ↦ Y s ω r) = X (min r.1 (min s T)) := by
      ext ω
      simp only [Y, truncateContinuousPath_apply]
      exact continuousPathMap_apply_of_continuousOn (hX_cont ω)
        ⟨min r.1 (min s T), ⟨zero_le, (min_le_left _ _).trans r.2.2⟩⟩
    rw [hev]
    exact (hX_adapt (min r.1 (min s T)) ⟨zero_le, (min_le_right _ _).trans (min_le_right _ _)⟩).mono
      (ℱ.mono ((min_le_right _ _).trans (min_le_left _ _))) le_rfl
  have hY_cont (ω : Ω) : Continuous (fun s ↦ Y s ω) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    let f : ℝ≥0 × Set.Icc (0 : ℝ≥0) T → Set.Icc (0 : ℝ≥0) T :=
      fun p ↦ ⟨min p.2.1 (min p.1 T), ⟨zero_le, (min_le_left _ _).trans p.2.2.2⟩⟩
    have hf : Continuous f :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_snd).min (continuous_fst.min continuous_const)) _
    exact (continuousPathMap T X ω).continuous.comp hf
  have hY_prog : IsProgressive ℱ Y :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun s ↦ (hY_adapt s).stronglyMeasurable) hY_cont).isProgressive
  intro s
  let _ : MeasurableSpace Ω := ℱ s
  have hpair : Measurable (fun p : Set.Iic s × Ω ↦ (p.1.1, Y p.1.1 p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (hY_prog s)
  have hcomp : Measurable (fun p : Set.Iic s × Ω ↦ γ p.1.1 (Y p.1.1 p.2)) :=
    hγ_meas.comp hpair
  have hmem : MeasurableSet {p : Set.Iic s × Ω | p.1.1 ≤ T} :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Iic
  have heq : (fun p : Set.Iic s × Ω ↦
        if p.1.1 ≤ T then γ p.1.1 (continuousPathMap T X p.2) else 0) =
      fun p : Set.Iic s × Ω ↦ if p.1.1 ≤ T then γ p.1.1 (Y p.1.1 p.2) else 0 := by
    ext p
    by_cases hp : p.1.1 ≤ T
    · simp only [hp, ↓reduceIte]
      dsimp only [Y]
      rw [min_eq_left hp]
      exact hγ_nonant p.1.1 ⟨zero_le, hp⟩ _ _ fun r hr ↦ by
        rw [truncateContinuousPath_apply]
        congr 1; exact Subtype.ext (min_eq_left hr).symm
    · simp [hp]
  rw [heq]
  exact Measurable.ite hmem hcomp measurable_const

end NonAnticipativePathFunctional

/-! ### Section 2: Yershov's equivalence theorem -/

section YershovEquivalenceHelpers

private lemma lintegral_Ioc_ofReal_sq_le_of_le_hittingAfter {Ω : Type*}
    {A : ℝ≥0 → Ω → ℝ} {ω : Ω} {u : ℝ≥0} {n : ℕ}
    (hA_cont : Continuous (fun t ↦ A t ω))
    (hA_zero : A 0 ω = 0)
    (hu : (u : WithTop ℝ≥0) ≤ hittingAfter A (Set.Ici ((n : ℝ) + 1)) 0 ω) :
    A u ω ≤ (n : ℝ) + 1 := by
  by_contra hgt
  have hlt_val : (n : ℝ) + 1 < A u ω := lt_of_not_ge hgt
  have hu_pos : 0 < u := by
    by_contra hu0
    obtain rfl := le_antisymm (le_of_not_gt hu0) zero_le
    rw [hA_zero] at hlt_val
    linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hA_cont.tendsto u).eventually (Ioi_mem_nhds hlt_val))
  let m : ℝ := min (δ / 2) ((u : ℝ) / 2)
  have hm_pos : 0 < m := lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr hu_pos))
  let v : ℝ≥0 := ((u : ℝ) - m).toNNReal
  have hv_coe : (v : ℝ) = (u : ℝ) - m :=
    Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((u : ℝ) / 2), u.coe_nonneg])
  have hv_dist : dist v u < δ := by
    rw [NNReal.dist_eq, hv_coe, show (u : ℝ) - m - u = -m by ring, abs_neg, abs_of_pos hm_pos]
    linarith [min_le_left (δ / 2) ((u : ℝ) / 2)]
  have hv_mem : A v ω ∈ Set.Ici ((n : ℝ) + 1) := (hball hv_dist).le
  have hvu : v < u := by rw [← NNReal.coe_lt_coe, hv_coe]; linarith
  exact (WithTop.coe_lt_coe.mpr hvu).not_ge
    (hu.trans (hittingAfter_le_of_mem zero_le hv_mem))

private lemma itoQuadVar_ite_le_hittingAfter_le {Ω : Type*} {H : ℝ≥0 → Ω → ℝ}
    {A : ℝ≥0 → Ω → ℝ} {ω : Ω} {n : ℕ}
    (hA_cont : Continuous (fun t ↦ A t ω))
    (hA_eq : ∀ t : ℝ≥0, A t ω = ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume)
    (hH_int : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 t) nnvolume)
    (t : ℝ≥0) :
    itoQuadVar (fun (s : ℝ≥0) ω' ↦
      if (s : WithTop ℝ≥0) ≤ hittingAfter A (Set.Ici ((n : ℝ) + 1)) 0 ω'
      then H s ω' else 0) t ω ≤ (n : ℝ) + 1 := by
  let τ := hittingAfter A (Set.Ici ((n : ℝ) + 1)) 0
  have hA0 : A 0 ω = 0 := by rw [hA_eq 0]; simp
  by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
  · have heq : itoQuadVar (fun (s : ℝ≥0) ω' ↦
        if (s : WithTop ℝ≥0) ≤ τ ω' then H s ω' else 0) t ω = A t ω := by
      rw [itoQuadVar_apply, hA_eq t]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_le : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr hs.2).trans ht
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
    rw [heq]
    exact lintegral_Ioc_ofReal_sq_le_of_le_hittingAfter hA_cont hA0 ht
  · have hlt := lt_of_not_ge ht
    obtain ⟨u, hu_eq, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq hA_cont hlt.ne_top
    have hut : u ≤ t := WithTop.coe_le_coe.mp (hu_eq ▸ hlt.le)
    have huni : Set.Ioc 0 u ∪ Set.Ioc u t = Set.Ioc 0 t := Set.Ioc_union_Ioc_eq_Ioc zero_le hut
    have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioc u t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hint1 : IntegrableOn
        (fun s : ℝ≥0 ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2)
        (Set.Ioc 0 u) nnvolume := by
      refine (hH_int u).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      have hs_le : (s : WithTop ℝ≥0) ≤ τ ω := by
        dsimp only [τ]; rw [hu_eq]; exact WithTop.coe_le_coe.mpr hs.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
    have hint2 : IntegrableOn
        (fun s : ℝ≥0 ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2)
        (Set.Ioc u t) nnvolume := by
      refine (integrableOn_zero (μ := nnvolume) (s := Set.Ioc u t)).congr_fun
        (fun s hs ↦ ?_) measurableSet_Ioc
      have hs_gt : τ ω < (s : WithTop ℝ≥0) := by
        dsimp only [τ]; rw [hu_eq]; exact WithTop.coe_lt_coe.mpr hs.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hs_gt h.not_gt, zero_pow (OfNat.ofNat_ne_zero 2)]
    have heq : itoQuadVar (fun (s : ℝ≥0) ω' ↦
        if (s : WithTop ℝ≥0) ≤ τ ω' then H s ω' else 0) t ω = A u ω := by
      rw [itoQuadVar_apply, ← huni, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
      have hI1 : ∫ s : ℝ≥0 in Set.Ioc 0 u,
            (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂nnvolume =
          A u ω := by
        rw [hA_eq u]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_le : (s : WithTop ℝ≥0) ≤ τ ω := by
          dsimp only [τ]; rw [hu_eq]; exact WithTop.coe_le_coe.mpr hs.2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
      have hI2 : ∫ s : ℝ≥0 in Set.Ioc u t,
            (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂nnvolume = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
          integral_zero]
        have hs_gt : τ ω < (s : WithTop ℝ≥0) := by
          dsimp only [τ]; rw [hu_eq]; exact WithTop.coe_lt_coe.mpr hs.1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd hs_gt h.not_gt, zero_pow (OfNat.ofNat_ne_zero 2)]
      rw [hI1, hI2, add_zero]
    rw [heq]
    exact lintegral_Ioc_ofReal_sq_le_of_le_hittingAfter hA_cont hA0 hu_eq.symm.le

private lemma nullMeasurableSet_preimage_aem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) {s : Set β} (hs : MeasurableSet s) :
    NullMeasurableSet (f ⁻¹' s) μ :=
  (hs.preimage hf.measurable_mk).nullMeasurableSet.congr
    (hf.ae_eq_mk.symm.mono fun _ h ↦ by dsimp [Set.preimage]; rw [h])

private lemma continuous_path_modification {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    ∃ X' : ℝ≥0 → Ω → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[(ℱ.ambientNullAugmentation P) t] (X' t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ X' t ω) (Set.Icc 0 T)) ∧
      (∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) ∧
      continuousPathMap T X' =ᵐ[P] continuousPathMap T X ∧
      Measurable (continuousPathMap T X') := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hX_cont)
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X t ω
  have hX'_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Measurable[(ℱ.ambientNullAugmentation P) t] (X' t) := fun t ht ↦
    Measurable.ite (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
      measurable_const ((hX_adapt t ht).mono (ℱ.le_ambientNullAugmentation P t) le_rfl)
  have hX'_cont (ω : Ω) : ContinuousOn (fun t ↦ X' t ω) (Set.Icc 0 T) := by
    by_cases hω : ω ∈ N
    · simpa [X', hω] using continuousOn_const
    · have hcont : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
        by_contra hnot
        exact hω (hN_sub hnot)
      simpa [X', hω] using hcont
  have hXX'_ae : ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
    have hnot : ∀ᵐ ω ∂P, ω ∉ N :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_null)
    filter_upwards [hnot] with ω hω t
    dsimp only [X']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω]
  have hXX'_path : continuousPathMap T X' =ᵐ[P] continuousPathMap T X := by
    filter_upwards [hXX'_ae] with ω hω
    have hfun : (fun t : Set.Icc (0 : ℝ≥0) T ↦ X' t.1 ω) = fun t ↦ X t.1 ω := by
      ext t; exact hω t.1
    simp [continuousPathMap_def, hfun]
  have hX'_meas : Measurable (continuousPathMap T X') := by
    refine ContinuousMap.measurable_iff_eval.mpr fun r ↦ ?_
    have hev : (fun ω ↦ continuousPathMap T X' ω r) = X' r.1 := by
      ext ω; exact continuousPathMap_apply_of_continuousOn (hX'_cont ω) r
    rw [hev]
    exact (hX'_adapt r.1 r.2).mono ((ℱ.ambientNullAugmentation P).le r.1) le_rfl
  exact ⟨X', hX'_adapt, hX'_cont, hXX'_ae, hXX'_path, hX'_meas⟩

private lemma integral_Ioc_nnvolume_coe_eq {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ s in Set.Ioc a b, g (s : ℝ) ∂nnvolume = ∫ x in (a : ℝ)..(b : ℝ), g x := by
  have hIoc_inter : Set.Ioc (a : ℝ) (b : ℝ) ∩ Set.Ici 0 = Set.Ioc (a : ℝ) (b : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ a.coe_nonneg.trans hx.1.le
  have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ)) = Set.Ioc a b := by ext x; simp
  have hmap : ∫ s in Set.Ioc a b, g (s : ℝ) ∂nnvolume =
      ∫ x in Set.Ioc (a : ℝ) (b : ℝ), g x ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [← hpre, setIntegral_map measurableSet_Ioc hg.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable]
  rw [hmap, map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hIoc_inter,
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]

private lemma ae_prod_Ioc_mem {a b : ℝ≥0} :
    ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂((nnvolume.restrict (Set.Ioc 0 a)).prod (nnvolume.restrict (Set.Ioc 0 b))),
      p.1 ∈ Set.Ioc 0 a ∧ p.2 ∈ Set.Ioc 0 b := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 a)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 b)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine (Measure.ae_prod_iff_ae_ae
    ((measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_Ioc.preimage measurable_snd))).mpr ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ha ↦
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hb ↦ ⟨ha, hb⟩

private lemma continuousOn_integrableOn_Ioc_nnvolume {f : ℝ≥0 → ℝ} {S : ℝ≥0}
    (hf : ContinuousOn f (Set.Icc 0 S)) : IntegrableOn f (Set.Ioc 0 S) nnvolume := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 S)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) S)).exists_bound_of_continuousOn hf
  refine Integrable.of_bound
    ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hM s (Set.Ioc_subset_Icc_self hs)

private lemma integral_Ioc_nnvolume_id_mul_exp :
    ∫ s in Set.Ioc (0 : ℝ≥0) 1, (s : ℝ) * Real.exp (s : ℝ) ∂nnvolume = 1 := by
  rw [integral_Ioc_nnvolume_coe_eq (g := fun x : ℝ ↦ x * Real.exp x) zero_le_one
    (measurable_id.mul Real.continuous_exp.measurable), NNReal.coe_zero, NNReal.coe_one]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1) * Real.exp x) (x * Real.exp x) x := fun x _ ↦ by
    have := ((hasDerivAt_id x).sub_const 1).fun_mul (Real.hasDerivAt_exp x)
    simpa [sub_mul, add_mul, mul_add] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul Real.continuous_exp).intervalIntegrable _ _)]
  norm_num

private lemma integrable_prod_Ioc_one_of_continuous {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Continuous f) :
    Integrable f
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) 1)).prod
        (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) 1))) := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let S : Set (ℝ≥0 × ℝ≥0) := Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable M ?_
  filter_upwards [ae_prod_Ioc_mem (a := 1) (b := 1)] with p ⟨hp1, hp2⟩
  exact hM p ⟨Set.Ioc_subset_Icc_self hp1, Set.Ioc_subset_Icc_self hp2⟩

private lemma integral_sq_isPreBrownianReal_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (u : ℝ≥0) :
    MemLp (W u) 2 P ∧ ∫ ω, (W u ω) ^ 2 ∂P = (u : ℝ) := by
  have hlaw := hW.hasLaw_eval u
  have hmem : MemLp (W u) 2 P := hlaw.memLp (memLp_id_gaussianReal 2)
  refine ⟨hmem, ?_⟩
  have hmap : ∫ ω, (W u ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂Measure.map (W u) P :=
    (integral_map hlaw.aemeasurable (aestronglyMeasurable_id.pow 2)).symm
  rw [hmap, hlaw.map_eq]
  have hvar := variance_eq_integral (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 u) aemeasurable_id
  simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero] at hvar
  exact hvar.symm

end YershovEquivalenceHelpers

/-- **Reciprocal Girsanov Radon–Nikodym density in Yershov's theorem**: under the hypotheses of
`yershov_equivalent`, if `ξ_pred` is a locally Brownian-integrable `(ℱ.ambientNullAugmentation P)`
predictable modification of `s ↦ γ s (continuousPathMap T X ω) · 1_{[0, T]}(s)` matching its
cumulative time integrals on `[0, T]`, then for every Borel set `A` of `C(Set.Icc (0 : ℝ≥0) T, ℝ)`,
`continuousPathLaw P T W A` equals
`∫⁻ ω in continuousPathMap T X ⁻¹' A,`
`  ENNReal.ofReal ((hW.ambientNullAugmentation).stochasticExp (-ξ_pred) T ω) ∂P`. -/
theorem yershov_rnDeriv_backward {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hγ_meas : Measurable (Function.uncurry γ))
    (hγ_nonant : IsNonAnticipativePathFunctional T γ)
    (hX_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    (hX_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (γ s (continuousPathMap T X ω)) ^ 2)
      (Set.Ioc 0 T) nnvolume)
    (hW_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (γ s (continuousPathMap T W ω)) ^ 2)
      (Set.Ioc 0 T) nnvolume)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X ω) ∂nnvolume)
    {ξ_pred : ℝ≥0 → Ω → ℝ}
    (hξ_loc : LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P ξ_pred)
    (hξ_ae : ∀ᵐ ω ∂P,
      (∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)), ξ_pred s ω = γ s (continuousPathMap T X ω)) ∧
      ∀ t ∈ Set.Icc 0 T, ∫ s in Set.Ioc 0 t, ξ_pred s ω ∂nnvolume =
        ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X ω) ∂nnvolume)
    {A : Set C(Set.Icc (0 : ℝ≥0) T, ℝ)} (hA : MeasurableSet A) :
    continuousPathLaw P T W A =
      ∫⁻ ω in continuousPathMap T X ⁻¹' A,
        ENNReal.ofReal ((hW.ambientNullAugmentation).stochasticExp (-ξ_pred) T ω) ∂P := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ℱ' : Filtration ℝ≥0 mΩ := ℱ.ambientNullAugmentation P
  have hW' : IsFilteredPreBrownianReal ℱ' W P := hW.ambientNullAugmentation
  obtain ⟨X', _, hX'_cont, hXX'_ae, hXX'_path, hX'_meas⟩ :=
    continuous_path_modification ℱ P hX_adapt hX_cont
  let H : ℝ≥0 → Ω → ℝ := -ξ_pred
  have hH : LocallyBrownianIntegrable ℱ' P H := hξ_loc.neg
  obtain ⟨N_H, hNH_sub, hNH_meas, hNH_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hH.ae_integrableOn_sq)
  let Aproc : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ if ω ∈ N_H then 0 else ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume
  have hA_adapt : Adapted ℱ' Aproc := by
    have hsp := (isStronglyPredictable_integral_sq hH.isStronglyPredictable).stronglyAdapted
    intro t
    exact Measurable.ite (ℱ.measurableSet_ambientNullAugmentation_of_null P t hNH_meas hNH_null)
      measurable_const (hsp t).measurable
  have hA_cont (ω : Ω) : Continuous (fun t ↦ Aproc t ω) := by
    by_cases hω : ω ∈ N_H
    · simpa [Aproc, hω] using continuous_const
    · have hint : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 S) nnvolume := by
        by_contra hnot
        exact hω (hNH_sub hnot)
      simpa [Aproc, hω] using continuous_integral_Ioc_of_forall_integrable hint
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ hittingAfter Aproc (Set.Ici ((n : ℝ) + 1)) 0
  have hτ_stop (n : ℕ) : IsStoppingTime ℱ' (τ n) :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed hA_adapt hA_cont isClosed_Ici 0
  let Hn : ℕ → ℝ≥0 → Ω → ℝ :=
    fun n s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
  have hHn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ' P (Hn n) := hH.ite_le (hτ_stop n)
  have hHn_qv (n : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar (Hn n) t ω ≤ (n : ℝ) + 1 := by
    have hNH_ae : ∀ᵐ ω ∂P, ω ∉ N_H :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hNH_null)
    filter_upwards [hNH_ae] with ω hω
    have hω_not : ω ∉ N_H := hω
    have hint : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 S) nnvolume := by
      by_contra hnot
      exact hω_not (hNH_sub hnot)
    have hA_eq : ∀ u : ℝ≥0, Aproc u ω = ∫ s in Set.Ioc 0 u, (H s ω) ^ 2 ∂nnvolume :=
      fun u ↦ by dsimp only [Aproc]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω_not]
    exact itoQuadVar_ite_le_hittingAfter_le (hA_cont ω) hA_eq hint t
  let G : ℕ → Set C(Set.Icc (0 : ℝ≥0) T, ℝ) := fun n ↦
    {y | (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((γ s y) ^ 2) ∂nnvolume) <
      ENNReal.ofReal ((n : ℝ) + 1)}
  have hG_meas (n : ℕ) : MeasurableSet (G n) := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hF : Measurable (fun p : ℝ≥0 × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        ENNReal.ofReal ((γ p.1 p.2) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hγ_meas.pow_const 2)
    have hL : Measurable (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((γ s y) ^ 2) ∂nnvolume) :=
      hF.lintegral_prod_left
    exact measurableSet_lt hL measurable_const
  have hG_mono : Monotone G := by
    intro m n hmn y hy
    refine lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_)
    have hmnr : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    linarith
  have hae_W : AEMeasurable (continuousPathMap T W) P :=
    aemeasurable_continuousPathMap (fun t _ ↦ (hW.hasLaw_eval t).aemeasurable)
      (hc.mono fun _ h ↦ h.continuousOn)
  have hW_bm : IsBrownianReal W P := ⟨hW.toIsPreBrownianReal, hc⟩
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (hW'.stochasticExp H T ω)
  have hZ_meas : Measurable Z :=
    ENNReal.measurable_ofReal.comp
      (((hW'.stronglyAdapted_stochasticExp hH.isStronglyPredictable T).mono (ℱ'.le T)).measurable)
  have hGn_step (n : ℕ) : continuousPathLaw P T W (A ∩ G n) =
      ∫⁻ ω in continuousPathMap T X' ⁻¹' (A ∩ G n), Z ω ∂P := by
    let Wn : ℝ≥0 → Ω → ℝ := girsanovDrift W (Hn n) T
    let Qn : Measure Ω := girsanovMeasure P (hW'.stochasticExp (Hn n)) T
    have hmart_full := hW'.martingale_stochasticExp_of_itoQuadVar_le hc (hHn_loc n) (hHn_qv n)
    have hmart_min :=
      (hW'.martingale_stochasticExp_min_iff_integral_eq_one hc (hHn_loc n) T).mpr
        (hmart_full.2.1 T)
    obtain ⟨_, hQP, _, _⟩ := hW'.isFilteredPreBrownianReal_girsanovDrift hc (hHn_loc n) hmart_min
    have hWn_bm : IsBrownianReal Wn Qn :=
      hW'.isBrownianReal_girsanovDrift hc (hHn_loc n) hmart_min
    have hae_Wn_P : AEMeasurable (continuousPathMap T Wn) P :=
      aemeasurable_continuousPathMap
        (fun t _ ↦ (((stronglyAdapted_girsanovDrift
          (fun u ↦ (hW'.adapted u).stronglyMeasurable)
          (hHn_loc n).isStronglyPredictable T) t).mono (ℱ'.le t)).measurable.aemeasurable)
        ((ae_continuous_girsanovDrift hc (hHn_loc n) T).mono fun _ h ↦ h.continuousOn)
    have hpre_nm : NullMeasurableSet (continuousPathMap T Wn ⁻¹' (A ∩ G n)) P :=
      nullMeasurableSet_preimage_aem hae_Wn_P (hA.inter (hG_meas n))
    have hQn_eq : continuousPathLaw P T W (A ∩ G n) =
        ∫⁻ ω, (continuousPathMap T Wn ⁻¹' (A ∩ G n)).indicator
          (fun ω ↦ ENNReal.ofReal (hW'.stochasticExp (Hn n) T ω)) ω ∂P := by
      rw [continuousPathLaw_eq_of_isBrownianReal hW_bm hWn_bm T, continuousPathLaw_def,
        Measure.map_apply_of_aemeasurable (hae_Wn_P.mono_ac hQP) (hA.inter (hG_meas n)),
        girsanovMeasure_def, withDensity_apply', lintegral_indicator₀ hpre_nm]
    have hstop_ae := (hW'.stoppedProcess_stochasticExp_indist hc hH (hτ_stop n)).ae_eq_eval T
    have hT_lt_of_path : ∀ {Y : ℝ≥0 → Ω → ℝ} {ω : Ω},
        ω ∉ N_H →
        (∀ S : ℝ≥0, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 S) nnvolume) →
        continuousPathMap T Y ω ∈ A ∩ G n →
        (∀ t₀ ≤ T, (t₀ : WithTop ℝ≥0) = τ n ω →
          ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t₀)),
            (H s ω) ^ 2 = (γ s (continuousPathMap T Y ω)) ^ 2) →
        (T : WithTop ℝ≥0) < τ n ω := by
      intro Y ω hω_not hint_H ⟨_, hmemG⟩ h_ae
      by_contra hle_T
      obtain ⟨t₀, ht₀_eq, _, ht₀_mem⟩ :=
        isClosed_Ici.exists_hittingAfter_eq (hA_cont ω)
          (ne_top_of_le_ne_top WithTop.coe_ne_top (le_of_not_gt hle_T))
      have ht₀T : t₀ ≤ T := WithTop.coe_le_coe.mp (ht₀_eq ▸ le_of_not_gt hle_T)
      have hA_eq_t₀ : Aproc t₀ ω = ∫ s in Set.Ioc 0 t₀, (H s ω) ^ 2 ∂nnvolume := by
        dsimp only [Aproc]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω_not]
      have hA_ge : (n : ℝ) + 1 ≤ ∫ s in Set.Ioc 0 t₀, (H s ω) ^ 2 ∂nnvolume := by
        rw [← hA_eq_t₀]; exact ht₀_mem
      have hl_ge : ENNReal.ofReal ((n : ℝ) + 1) ≤
          ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((γ s (continuousPathMap T Y ω)) ^ 2)
            ∂nnvolume := by
        calc ENNReal.ofReal ((n : ℝ) + 1)
            ≤ ENNReal.ofReal (∫ s in Set.Ioc 0 t₀, (H s ω) ^ 2 ∂nnvolume) :=
              ENNReal.ofReal_le_ofReal hA_ge
          _ = ∫⁻ s in Set.Ioc 0 t₀, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume :=
              ofReal_integral_eq_lintegral_ofReal (hint_H t₀) (.of_forall fun _ ↦ sq_nonneg _)
          _ = ∫⁻ s in Set.Ioc 0 t₀,
                ENNReal.ofReal ((γ s (continuousPathMap T Y ω)) ^ 2) ∂nnvolume :=
              lintegral_congr_ae
                ((h_ae t₀ ht₀T ht₀_eq.symm).mono fun s hs ↦ by simp only [hs])
          _ ≤ ∫⁻ s in Set.Ioc 0 T,
                ENNReal.ofReal ((γ s (continuousPathMap T Y ω)) ^ 2) ∂nnvolume :=
              lintegral_mono_set (Set.Ioc_subset_Ioc_right ht₀T)
      exact absurd hmemG (not_lt.mpr hl_ge)
    have hpre_ae :
        (continuousPathMap T Wn ⁻¹' (A ∩ G n)).indicator
          (fun ω ↦ ENNReal.ofReal (hW'.stochasticExp (Hn n) T ω)) =ᵐ[P]
        (continuousPathMap T X' ⁻¹' (A ∩ G n)).indicator Z := by
      have hNH_ae : ∀ᵐ ω ∂P, ω ∉ N_H :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hNH_null)
      filter_upwards [ae_continuous_girsanovDrift hc (hHn_loc n) T, hXX'_ae, hXX'_path,
        hNH_ae, hξ_ae, hX_eq, hstop_ae]
        with ω hc_Wn hxx hpath hω_NH hξω hXω hst
      have hω_not : ω ∉ N_H := hω_NH
      have hint_H : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 S) nnvolume := by
        by_contra hnot
        exact hω_not (hNH_sub hnot)
      have hX'_eq_on : ∀ t ∈ Set.Icc 0 T,
          X' t ω = W t ω + ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X' ω) ∂nnvolume :=
        fun t ht ↦ by rw [hxx t, hXω t ht, hpath]
      have hξ_ae_on :
          (∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)),
            ξ_pred s ω = γ s (continuousPathMap T X' ω)) ∧
          ∀ t ∈ Set.Icc 0 T, ∫ s in Set.Ioc 0 t, ξ_pred s ω ∂nnvolume =
            ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X' ω) ∂nnvolume := by
        rw [hpath]; exact hξω
      have hpath_le : ∀ {t₀ : ℝ≥0}, (t₀ : WithTop ℝ≥0) ≤ τ n ω →
          ∀ r : Set.Icc (0 : ℝ≥0) T, r.1 ≤ t₀ →
            continuousPathMap T Wn ω r = continuousPathMap T X' ω r := by
        intro t₀ ht₀ r hr
        rw [continuousPathMap_apply_of_continuousOn hc_Wn.continuousOn r,
          continuousPathMap_apply_of_continuousOn (hX'_cont ω) r]
        rw [girsanovDrift_apply, min_eq_left r.2.2, hX'_eq_on r.1 r.2, ← hξ_ae_on.2 r.1 r.2]
        have hint_eq : ∫ s in Set.Ioc 0 r.1, Hn n s ω ∂nnvolume =
            - ∫ s in Set.Ioc 0 r.1, ξ_pred s ω ∂nnvolume := by
          rw [← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_le : (s : WithTop ℝ≥0) ≤ τ n ω :=
            (WithTop.coe_le_coe.mpr (hs.2.trans hr)).trans ht₀
          dsimp only [Hn, H, Pi.neg_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
        rw [hint_eq, sub_neg_eq_add]
      by_cases hT_lt : (T : WithTop ℝ≥0) < τ n ω
      · have hpath_eq : continuousPathMap T Wn ω = continuousPathMap T X' ω :=
          ContinuousMap.ext fun r ↦ hpath_le hT_lt.le r r.2.2
        have hZ_eq : hW'.stochasticExp (Hn n) T ω = hW'.stochasticExp H T ω := by
          rw [← hst, stoppedProcess_eq_of_le hT_lt.le]
        have hset : (ω ∈ continuousPathMap T Wn ⁻¹' (A ∩ G n)) ↔
            ω ∈ continuousPathMap T X' ⁻¹' (A ∩ G n) := by
          simp only [Set.mem_preimage, hpath_eq]
        dsimp only [Z]
        by_cases hmem : ω ∈ continuousPathMap T X' ⁻¹' (A ∩ G n)
        · rw [Set.indicator_of_mem (hset.mpr hmem), Set.indicator_of_mem hmem, hZ_eq]
        · rw [Set.indicator_of_notMem (mt hset.mp hmem), Set.indicator_of_notMem hmem]
      · have hle_T : τ n ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt hT_lt
        have hnot_X' : continuousPathMap T X' ω ∉ A ∩ G n := by
          intro hmem
          have hgt := hT_lt_of_path hω_not hint_H hmem fun t₀ ht₀ _ ↦ by
            have hsub := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht₀) le_rfl)
              hξ_ae_on.1
            filter_upwards [hsub] with s hs
            dsimp only [H, Pi.neg_apply]
            rw [hs, neg_sq]
          exact hgt.not_ge hle_T
        have hnot_Wn : continuousPathMap T Wn ω ∉ A ∩ G n := by
          intro hmem
          have hgt := hT_lt_of_path hω_not hint_H hmem fun t₀ ht₀ ht₀_eq ↦ by
            have hsub := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht₀) le_rfl)
              hξ_ae_on.1
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with s hs hs_eq
            have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, hs.2.trans ht₀⟩
            have hγ_eq : γ s (continuousPathMap T Wn ω) = γ s (continuousPathMap T X' ω) :=
              hγ_nonant s hs_mem _ _ fun r hr ↦
                hpath_le (ht₀_eq.le) r (hr.trans hs.2)
            dsimp only [H, Pi.neg_apply]
            rw [hs_eq, hγ_eq, neg_sq]
          exact hgt.not_ge hle_T
        rw [Set.indicator_of_notMem (show ω ∉ continuousPathMap T Wn ⁻¹' (A ∩ G n) from hnot_Wn),
          Set.indicator_of_notMem (show ω ∉ continuousPathMap T X' ⁻¹' (A ∩ G n) from hnot_X')]
    rw [hQn_eq, lintegral_congr_ae hpre_ae,
      lintegral_indicator ((hA.inter (hG_meas n)).preimage hX'_meas)]
  have hW_cover : continuousPathLaw P T W ((⋃ n : ℕ, G n)ᶜ) = 0 := by
    rw [continuousPathLaw_def,
      Measure.map_apply_of_aemeasurable hae_W (MeasurableSet.iUnion hG_meas).compl]
    have hpre_null : ∀ᵐ ω ∂P, ω ∉ continuousPathMap T W ⁻¹' (⋃ n : ℕ, G n)ᶜ := by
      filter_upwards [hW_sq] with ω hsq
      rw [Set.mem_preimage, Set.mem_compl_iff, not_not, Set.mem_iUnion]
      obtain ⟨n, hn⟩ := exists_nat_gt
        (∫ s in Set.Ioc 0 T, (γ s (continuousPathMap T W ω)) ^ 2 ∂nnvolume)
      refine ⟨n, ?_⟩
      change (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((γ s (continuousPathMap T W ω)) ^ 2)
          ∂nnvolume) < ENNReal.ofReal ((n : ℝ) + 1)
      rw [← ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hn.trans (lt_add_one _))
    exact ae_iff.mp (hpre_null.mono fun _ h ↦ by simpa using h)
  have hW_sup : continuousPathLaw P T W A = ⨆ n : ℕ, continuousPathLaw P T W (A ∩ G n) := by
    have h_diff : continuousPathLaw P T W (A \ ⋃ n : ℕ, G n) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl A (⋃ n : ℕ, G n)) hW_cover
    have h_inter_eq : A ∩ (⋃ n : ℕ, G n) = ⋃ n : ℕ, A ∩ G n := Set.inter_iUnion _ _
    have h_mono : Monotone (fun n : ℕ ↦ A ∩ G n) :=
      fun _ _ hmn ↦ Set.inter_subset_inter_right A (hG_mono hmn)
    rw [← measure_sdiff_null h_diff]
    have h_set : A \ (A \ ⋃ n : ℕ, G n) = ⋃ n : ℕ, A ∩ G n := by
      rw [← h_inter_eq]; ext y; simp
    rw [h_set, h_mono.measure_iUnion]
  have hX'_cover : ∀ᵐ ω ∂P, continuousPathMap T X' ω ∈ ⋃ n : ℕ, G n := by
    filter_upwards [hX_sq, hXX'_path] with ω hsq hpath
    rw [Set.mem_iUnion]
    obtain ⟨n, hn⟩ := exists_nat_gt
      (∫ s in Set.Ioc 0 T, (γ s (continuousPathMap T X' ω)) ^ 2 ∂nnvolume)
    refine ⟨n, ?_⟩
    change (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((γ s (continuousPathMap T X' ω)) ^ 2)
        ∂nnvolume) < ENNReal.ofReal ((n : ℝ) + 1)
    have hsq' : IntegrableOn (fun s ↦ (γ s (continuousPathMap T X' ω)) ^ 2)
        (Set.Ioc 0 T) nnvolume := by rwa [hpath]
    rw [← ofReal_integral_eq_lintegral_ofReal hsq' (.of_forall fun _ ↦ sq_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hn.trans (lt_add_one _))
  let S : ℕ → Set Ω := fun n ↦ continuousPathMap T X' ⁻¹' (A ∩ G n)
  have hS_meas (n : ℕ) : MeasurableSet (S n) := (hA.inter (hG_meas n)).preimage hX'_meas
  have hS_mono : Monotone S := fun _ _ hmn _ hω ↦ ⟨hω.1, hG_mono hmn hω.2⟩
  have h_sup_ind : (⨆ n : ℕ, ∫⁻ ω in S n, Z ω ∂P) =
      ∫⁻ ω, (⋃ n : ℕ, S n).indicator Z ω ∂P := by
    have h1 : ∀ n, ∫⁻ ω in S n, Z ω ∂P = ∫⁻ ω, (S n).indicator Z ω ∂P :=
      fun n ↦ (lintegral_indicator (hS_meas n) Z).symm
    simp_rw [h1]
    have h_mono_ind : ∀ᵐ ω ∂P, Monotone (fun n ↦ (S n).indicator Z ω) :=
      .of_forall fun ω m _ hmn ↦ by
        dsimp only
        by_cases hω : ω ∈ S m
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hS_mono hmn hω)]
        · rw [Set.indicator_of_notMem hω]; exact bot_le
    rw [← lintegral_iSup' (fun n ↦ (hZ_meas.indicator (hS_meas n)).aemeasurable) h_mono_ind]
    refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ ⋃ n : ℕ, S n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
      rw [Set.indicator_of_mem hω]
      exact le_antisymm
        (iSup_le fun n ↦ Set.indicator_le_self (S n) Z ω)
        (le_iSup_of_le k (by rw [Set.indicator_of_mem hk]))
    · rw [Set.indicator_of_notMem hω]
      refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
      have hnot : ω ∉ S n := fun hn ↦ hω (Set.mem_iUnion.mpr ⟨n, hn⟩)
      rw [Set.indicator_of_notMem hnot]
  have h_ae_ind : (⋃ n : ℕ, S n).indicator Z =ᵐ[P]
      (continuousPathMap T X ⁻¹' A).indicator Z := by
    filter_upwards [hXX'_path, hX'_cover] with ω hpath hcov
    have heq : (ω ∈ ⋃ n : ℕ, S n) ↔ ω ∈ continuousPathMap T X ⁻¹' A := by
      rw [Set.mem_iUnion]
      refine ⟨fun ⟨n, hn⟩ ↦ by rw [Set.mem_preimage, ← hpath]; exact hn.1, fun hA_mem ↦ ?_⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hcov
      exact ⟨n, hpath ▸ hA_mem, hn⟩
    by_cases hmem : ω ∈ continuousPathMap T X ⁻¹' A
    · rw [Set.indicator_of_mem (heq.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt heq.mp hmem), Set.indicator_of_notMem hmem]
  have h_nm_X : NullMeasurableSet (continuousPathMap T X ⁻¹' A) P :=
    nullMeasurableSet_preimage_aem (hX'_meas.aemeasurable.congr hXX'_path) hA
  rw [hW_sup]
  simp_rw [hGn_step]
  rw [h_sup_ind, lintegral_congr_ae h_ae_ind, lintegral_indicator₀ h_nm_X]

/-- **Yershov's Equivalence Theorem**: let `W` be a continuous `(ℱ, P)`-Brownian motion, let
`γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ` be a jointly Borel measurable non-anticipative path
functional, and let `X` be an `ℱ`-adapted process on `[0, T]` with `P`-almost surely continuous
paths satisfying
`X_t = W_t + ∫_0^t γ(s, X) ds` for all `t ∈ [0, T]` `P`-almost surely. If both
`∫_0^T γ(s, X)^2 ds < ∞` and `∫_0^T γ(s, W)^2 ds < ∞` hold `P`-almost surely, then the
continuous path laws `continuousPathLaw P T X` and `continuousPathLaw P T W` on
`C(Set.Icc (0 : ℝ≥0) T, ℝ)` are mutually absolutely continuous. -/
theorem yershov_equivalent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hγ_meas : Measurable (Function.uncurry γ))
    (hγ_nonant : IsNonAnticipativePathFunctional T γ)
    (hX_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    (hX_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (γ s (continuousPathMap T X ω)) ^ 2)
      (Set.Ioc 0 T) nnvolume)
    (hW_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (γ s (continuousPathMap T W ω)) ^ 2)
      (Set.Ioc 0 T) nnvolume)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X ω) ∂nnvolume) :
    continuousPathLaw P T X ≪ continuousPathLaw P T W ∧
      continuousPathLaw P T W ≪ continuousPathLaw P T X := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ℱ' : Filtration ℝ≥0 mΩ := ℱ.ambientNullAugmentation P
  have hW' : IsFilteredPreBrownianReal ℱ' W P := hW.ambientNullAugmentation
  obtain ⟨X', hX'_adapt, hX'_cont, hXX'_ae, hXX'_path, hX'_meas⟩ :=
    continuous_path_modification ℱ P hX_adapt hX_cont
  have hX_law_eq : continuousPathLaw P T X = continuousPathLaw P T X' :=
    continuousPathLaw_congr (hXX'_ae.mono fun _ h t _ ↦ (h t).symm)
  let ξ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then γ s (continuousPathMap T X' ω) else 0
  have hξ_prog : IsProgressive ℱ' ξ :=
    isProgressive_pathFunctional hγ_meas hγ_nonant hX'_adapt hX'_cont
  have hξ_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hX_sq, hXX'_path] with ω hsq hpath
    refine hsq.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    simp [ξ, hs.2, hpath]
  have hX'_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      X' t ω = W t ω + ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume := by
    filter_upwards [hX_eq, hXX'_ae, hXX'_path] with ω heq hxx hpath t ht
    rw [hxx t, heq t ht]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp [ξ, hs.2.trans ht.2, hpath]
  have hpart1 : continuousPathLaw P T X ≪ continuousPathLaw P T W := by
    rw [hX_law_eq]
    exact kadota_shepp_absolutelyContinuous hW' hc hξ_prog hξ_sq hX'_eq
  refine ⟨hpart1, ?_⟩
  obtain ⟨ξ_pred, hξ_loc, _, hξ_ae⟩ :=
    exists_locallyBrownianIntegrable_of_isProgressive hξ_prog hξ_sq
  have hξ_ae_X : ∀ᵐ ω ∂P,
      (∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)), ξ_pred s ω = γ s (continuousPathMap T X ω)) ∧
      ∀ t ∈ Set.Icc 0 T, ∫ s in Set.Ioc 0 t, ξ_pred s ω ∂nnvolume =
        ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X ω) ∂nnvolume := by
    filter_upwards [hξ_ae, hXX'_path] with ω hω hpath
    refine ⟨?_, fun t ht ↦ ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hω.1] with s hs hseq
      rw [hseq, ← hpath]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
    · rw [hω.2 t ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← hpath]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans ht.2) h
  refine Measure.AbsolutelyContinuous.mk fun A hA hXA ↦ ?_
  rw [yershov_rnDeriv_backward hW hc hγ_meas hγ_nonant hX_adapt hX_cont hX_sq hW_sq hX_eq
    hξ_loc hξ_ae_X hA]
  have hnull : P (continuousPathMap T X ⁻¹' A) = 0 := by
    rwa [continuousPathLaw_def,
      Measure.map_apply_of_aemeasurable (hX'_meas.aemeasurable.congr hXX'_path) hA] at hXA
  exact setLIntegral_measure_zero _ _ hnull

/-- **State-dependent Yershov Equivalence Theorem**: if `W` is a continuous `(ℱ, P)`-Brownian
motion, `b : ℝ → ℝ` is Borel measurable, and `X` is an `ℱ`-adapted process on `[0, T]` with
`P`-almost surely continuous paths solving `X_t = W_t + ∫_0^t b(X_s) ds` for `t ∈ [0, T]`
`P`-almost surely, with `∫_0^T b(X_s)^2 ds < ∞` and `∫_0^T b(W_s)^2 ds < ∞` `P`-almost surely,
then `continuousPathLaw P T X` and `continuousPathLaw P T W` are mutually absolutely
continuous. -/
theorem yershov_state_equivalent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hb : Measurable b)
    (hX_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    (hX_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (X s ω)) ^ 2) (Set.Ioc 0 T) nnvolume)
    (hW_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (W s ω)) ^ 2) (Set.Ioc 0 T) nnvolume)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, b (X s ω) ∂nnvolume) :
    continuousPathLaw P T X ≪ continuousPathLaw P T W ∧
      continuousPathLaw P T W ≪ continuousPathLaw P T X := by
  let γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ :=
    fun s y ↦ b (y ⟨min s T, ⟨zero_le, min_le_right s T⟩⟩)
  have hγ_meas : Measurable (Function.uncurry γ) := by
    have hcont : Continuous (fun p : ℝ≥0 × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        (p.2, (⟨min p.1 T, ⟨zero_le, min_le_right p.1 T⟩⟩ : Set.Icc (0 : ℝ≥0) T))) :=
      Continuous.prodMk continuous_snd
        (Continuous.subtype_mk (continuous_fst.min continuous_const) _)
    exact hb.comp (continuous_eval.comp hcont).measurable
  have hγ_nonant : IsNonAnticipativePathFunctional T γ := by
    intro s _ y₁ y₂ heq
    exact congrArg b (heq ⟨min s T, ⟨zero_le, min_le_right s T⟩⟩ (min_le_left s T))
  have hγ_apply : ∀ {Y : ℝ≥0 → Ω → ℝ} {ω : Ω},
      ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) →
      ∀ s ∈ Set.Icc 0 T, γ s (continuousPathMap T Y ω) = b (Y s ω) := by
    intro Y ω hYc s hs
    simp only [γ, continuousPathMap_apply_of_continuousOn hYc, min_eq_left hs.2]
  have hX_sq' : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (γ s (continuousPathMap T X ω)) ^ 2) (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hX_cont, hX_sq] with ω hXc hsq
    exact hsq.congr_fun (fun s hs ↦ by rw [hγ_apply hXc s ⟨hs.1.le, hs.2⟩]) measurableSet_Ioc
  have hW_sq' : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (γ s (continuousPathMap T W ω)) ^ 2) (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hc, hW_sq] with ω hWc hsq
    exact hsq.congr_fun
      (fun s hs ↦ by rw [hγ_apply hWc.continuousOn s ⟨hs.1.le, hs.2⟩]) measurableSet_Ioc
  have hX_eq' : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T X ω) ∂nnvolume := by
    filter_upwards [hX_cont, hX_eq] with ω hXc heq t ht
    rw [heq t ht]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hγ_apply hXc s ⟨hs.1.le, hs.2.trans ht.2⟩]
  exact yershov_equivalent hW hc hγ_meas hγ_nonant hX_adapt hX_cont hX_sq' hW_sq' hX_eq'

/-- **Canonical Wiener-space witness for Yershov's equivalence theorem**: on the glued Wiener
space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with natural filtration `ℱ`, Brownian motion
`W = gluedWienerProcess`, Ornstein–Uhlenbeck drift `b(x) = -x`, and mild solution
`X_t = W_t - e^{-t} ∫_0^t e^s W_s ds` on `[0, 1]`, all hypotheses of `yershov_state_equivalent`
hold jointly with `continuousPathLaw P 1 X ≪ continuousPathLaw P 1 W`,
`continuousPathLaw P 1 W ≪ continuousPathLaw P 1 X`, and
`continuousPathLaw P 1 X ≠ continuousPathLaw P 1 W`. -/
theorem exists_yershov_witness :
    ∃ (mΩ : MeasurableSpace (ℕ → C(unitInterval, ℝ)))
      (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (W X : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) (b : ℝ → ℝ),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ Measurable b ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) 1, Measurable[ℱ t] (X t)) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 1)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (X s ω)) ^ 2) (Set.Ioc 0 1) nnvolume) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (W s ω)) ^ 2) (Set.Ioc 0 1) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
        X t ω = W t ω + ∫ s in Set.Ioc 0 t, b (X s ω) ∂nnvolume) ∧
      continuousPathLaw P 1 X ≪ continuousPathLaw P 1 W ∧
      continuousPathLaw P 1 W ≪ continuousPathLaw P 1 X ∧
      continuousPathLaw P 1 X ≠ continuousPathLaw P 1 W := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall continuous_gluedWienerProcess
  let b : ℝ → ℝ := fun x ↦ -x
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
    W t ω - Real.exp (-(t : ℝ)) * ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * W s ω ∂nnvolume
  have hb_meas : Measurable b := measurable_neg
  have hW_prog : IsStronglyProgressive ℱ W :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun u ↦ (hW.adapted u).stronglyMeasurable) continuous_gluedWienerProcess
  have hX_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, Measurable[ℱ t] (X t) := by
    intro t _
    let _ : MeasurableSpace Ω := ℱ t
    have hW_t : Measurable (W t) := hW.adapted t
    let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp ((min s t : ℝ≥0) : ℝ) * W (min s t) ω
    have hG_meas : Measurable (Function.uncurry G) := by
      have h1 : Measurable (fun p : ℝ≥0 × Ω ↦ Real.exp ((min p.1 t : ℝ≥0) : ℝ)) :=
        Real.continuous_exp.measurable.comp
          (NNReal.continuous_coe.measurable.comp (measurable_fst.min measurable_const))
      have h2 : Measurable (fun p : ℝ≥0 × Ω ↦ W (min p.1 t) p.2) :=
        (hW_prog.isProgressive t).comp
          (((measurable_fst.min measurable_const).subtype_mk
            (h := fun p : ℝ≥0 × Ω ↦ min_le_right p.1 t)).prodMk measurable_snd)
      exact h1.mul h2
    have hI_meas : Measurable (fun ω ↦ ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * W s ω ∂nnvolume) := by
      have hsm :=
        hG_meas.stronglyMeasurable.integral_prod_left (μ := nnvolume.restrict (Set.Ioc 0 t))
      have heq : (fun ω ↦ ∫ s in Set.Ioc 0 t, G s ω ∂nnvolume) =
          fun ω ↦ ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * W s ω ∂nnvolume := by
        ext ω
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          dsimp only [G]; rw [min_eq_left hs.2]
      exact heq ▸ hsm.measurable
    exact hW_t.sub (measurable_const.mul hI_meas)
  have hX_cont_all (ω : Ω) : Continuous (fun t ↦ X t ω) := by
    have hcont_f : Continuous (fun s : ℝ≥0 ↦ Real.exp (s : ℝ) * W s ω) :=
      (Real.continuous_exp.comp NNReal.continuous_coe).mul (continuous_gluedWienerProcess ω)
    have hint_f : ∀ S : ℝ≥0,
        IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (s : ℝ) * W s ω) (Set.Ioc 0 S) nnvolume := fun S ↦
      continuousOn_integrableOn_Ioc_nnvolume hcont_f.continuousOn
    exact (continuous_gluedWienerProcess ω).sub
      ((Real.continuous_exp.comp NNReal.continuous_coe.neg).mul
        (continuous_integral_Ioc_of_forall_integrable hint_f))
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 1) :=
    .of_forall fun ω ↦ (hX_cont_all ω).continuousOn
  have hX_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (X s ω)) ^ 2) (Set.Ioc 0 1) nnvolume :=
    .of_forall fun ω ↦
      continuousOn_integrableOn_Ioc_nnvolume ((hX_cont_all ω).neg.pow 2).continuousOn
  have hW_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (W s ω)) ^ 2) (Set.Ioc 0 1) nnvolume :=
    .of_forall fun ω ↦
      continuousOn_integrableOn_Ioc_nnvolume
        ((continuous_gluedWienerProcess ω).neg.pow 2).continuousOn
  have hX_eq_all (ω : Ω) (t : ℝ≥0) :
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, b (X s ω) ∂nnvolume := by
    let μt : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 t)
    have : IsFiniteMeasure μt :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    let K : ℝ≥0 → ℝ≥0 → ℝ :=
      fun s r ↦ if r ≤ s then Real.exp (-(s : ℝ)) * (Real.exp (r : ℝ) * W r ω) else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      have hset : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      have hval : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦
          Real.exp (-(p.1 : ℝ)) * (Real.exp (p.2 : ℝ) * W p.2 ω)) :=
        ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.comp measurable_fst).mul
          (((Real.continuous_exp.comp NNReal.continuous_coe).mul
            (continuous_gluedWienerProcess ω)).measurable.comp measurable_snd)
      exact Measurable.ite hset hval measurable_const
    obtain ⟨M_W, hM_W⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) t)).exists_bound_of_continuousOn
        (continuous_gluedWienerProcess ω).continuousOn
    have hK_int : Integrable (Function.uncurry K) (μt.prod μt) := by
      refine Integrable.of_bound hK_meas.aestronglyMeasurable (Real.exp (t : ℝ) * max M_W 0) ?_
      filter_upwards [ae_prod_Ioc_mem (a := t) (b := t)] with ⟨s, r⟩ ⟨_, hr⟩
      dsimp only [Function.uncurry, K]
      rw [Real.norm_eq_abs]
      split_ifs with hrs
      · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          ← mul_assoc, ← Real.exp_add]
        have hexp : Real.exp (-(s : ℝ) + (r : ℝ)) ≤ Real.exp (t : ℝ) :=
          Real.exp_le_exp.mpr
            (by linarith [r.coe_nonneg, s.coe_nonneg, NNReal.coe_le_coe.mpr hr.2])
        have hMr : |W r ω| ≤ M_W := by
          simpa only [Real.norm_eq_abs] using hM_W r (Set.Ioc_subset_Icc_self hr)
        exact mul_le_mul hexp (hMr.trans (le_max_left _ _))
          (abs_nonneg _) (Real.exp_pos _).le
      · rw [abs_zero]
        exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hswap : (∫ s, (∫ r, K s r ∂μt) ∂μt) = ∫ r, (∫ s, K s r ∂μt) ∂μt :=
      integral_integral_swap hK_int
    have hlhs : (∫ s, (∫ r, K s r ∂μt) ∂μt) =
        ∫ s in Set.Ioc 0 t, Real.exp (-(s : ℝ)) *
          (∫ r in Set.Ioc 0 s, Real.exp (r : ℝ) * W r ω ∂nnvolume) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have heq_s : (fun r ↦ K s r) =
          (Set.Iic s).indicator (fun r ↦ Real.exp (-(s : ℝ)) * (Real.exp (r : ℝ) * W r ω)) := by
        ext r; by_cases hrs : r ≤ s <;> simp [K, hrs]
      rw [heq_s, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic,
        show Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s from by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨hrs, hr0, _⟩ ↦ ⟨hr0, hrs⟩, fun ⟨hr0, hrs⟩ ↦ ⟨hrs, hr0, hrs.trans hs.2⟩⟩,
        integral_const_mul]
    have hrhs : (∫ r, (∫ s, K s r ∂μt) ∂μt) =
        ∫ r in Set.Ioc 0 t, W r ω ∂nnvolume -
          Real.exp (-(t : ℝ)) * ∫ r in Set.Ioc 0 t, Real.exp (r : ℝ) * W r ω ∂nnvolume := by
      have hcongr : (∫ r, (∫ s, K s r ∂μt) ∂μt) =
          ∫ r in Set.Ioc 0 t, (W r ω - Real.exp (-(t : ℝ)) * (Real.exp (r : ℝ) * W r ω))
            ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        have heq_r : (fun s ↦ K s r) =
            (Set.Ici r).indicator (fun s ↦ Real.exp (-(s : ℝ)) * (Real.exp (r : ℝ) * W r ω)) := by
          ext s; by_cases hrs : r ≤ s <;> simp [K, hrs]
        rw [heq_r, integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici,
          show Set.Ici r ∩ Set.Ioc 0 t = Set.Icc r t from by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
            exact ⟨fun ⟨hrs, _, hst⟩ ↦ ⟨hrs, hst⟩, fun ⟨hrs, hst⟩ ↦ ⟨hrs, hr.1.trans_le hrs, hst⟩⟩,
          integral_Icc_eq_integral_Ioc, integral_mul_const,
          integral_Ioc_nnvolume_coe_eq (g := fun x : ℝ ↦ Real.exp (-x)) hr.2
            (Real.continuous_exp.measurable.comp measurable_neg)]
        have hexp_neg : ∫ x in (r : ℝ)..(t : ℝ), Real.exp (-x) =
            Real.exp (-(r : ℝ)) - Real.exp (-(t : ℝ)) := by
          rw [intervalIntegral.integral_comp_neg, integral_exp]
        rw [hexp_neg, sub_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]
      have hint_W : IntegrableOn (fun r ↦ W r ω) (Set.Ioc 0 t) nnvolume :=
        continuousOn_integrableOn_Ioc_nnvolume (continuous_gluedWienerProcess ω).continuousOn
      have hint_eW : IntegrableOn (fun r : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * (Real.exp (r : ℝ) * W r ω))
          (Set.Ioc 0 t) nnvolume :=
        continuousOn_integrableOn_Ioc_nnvolume
          (((Real.continuous_exp.comp NNReal.continuous_coe).mul
            (continuous_gluedWienerProcess ω)).const_mul
            (Real.exp (-(t : ℝ)))).continuousOn
      rw [hcongr, integral_sub hint_W hint_eW, integral_const_mul]
    have hint_W : IntegrableOn (fun s ↦ W s ω) (Set.Ioc 0 t) nnvolume :=
      continuousOn_integrableOn_Ioc_nnvolume (continuous_gluedWienerProcess ω).continuousOn
    have hint_J : IntegrableOn
        (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) * ∫ r in Set.Ioc 0 s, Real.exp (r : ℝ) * W r ω ∂nnvolume)
        (Set.Ioc 0 t) nnvolume := by
      have hcont_f : Continuous (fun r : ℝ≥0 ↦ Real.exp (r : ℝ) * W r ω) :=
        (Real.continuous_exp.comp NNReal.continuous_coe).mul (continuous_gluedWienerProcess ω)
      have hcont_I := continuous_integral_Ioc_of_forall_integrable fun S ↦
        continuousOn_integrableOn_Ioc_nnvolume hcont_f.continuousOn
      exact continuousOn_integrableOn_Ioc_nnvolume
        ((Real.continuous_exp.comp NNReal.continuous_coe.neg).mul hcont_I).continuousOn
    have hsplit_b : ∫ s in Set.Ioc 0 t, b (X s ω) ∂nnvolume =
        -(∫ s in Set.Ioc 0 t, W s ω ∂nnvolume) +
          ∫ s in Set.Ioc 0 t,
            Real.exp (-(s : ℝ)) * ∫ r in Set.Ioc 0 s, Real.exp (r : ℝ) * W r ω ∂nnvolume
              ∂nnvolume := by
      have hb_eq : (fun s ↦ b (X s ω)) = fun s ↦ -(W s ω) +
          Real.exp (-(s : ℝ)) * ∫ r in Set.Ioc 0 s, Real.exp (r : ℝ) * W r ω ∂nnvolume := by
        ext s; dsimp only [b, X]; ring
      rw [hb_eq,
        integral_add (f := fun s : ℝ≥0 ↦ -(W s ω))
          (g := fun s : ℝ≥0 ↦
            Real.exp (-(s : ℝ)) * ∫ r in Set.Ioc 0 s, Real.exp (r : ℝ) * W r ω ∂nnvolume)
          hint_W.neg hint_J,
        integral_neg]
    rw [hsplit_b, ← hlhs, hswap, hrhs]
    dsimp only [X]; ring
  have hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, b (X s ω) ∂nnvolume :=
    .of_forall fun ω t _ ↦ hX_eq_all ω t
  obtain ⟨hac1, hac2⟩ :=
    yershov_state_equivalent hW hc hb_meas hX_adapt hX_cont hX_sq hW_sq hX_eq
  have hne : continuousPathLaw P 1 X ≠ continuousPathLaw P 1 W := by
    intro heq
    let t1 : Set.Icc (0 : ℝ≥0) 1 := ⟨1, ⟨bot_le, le_rfl⟩⟩
    have hae_W : AEMeasurable (continuousPathMap 1 W) P :=
      aemeasurable_continuousPathMap (fun t _ ↦ (measurable_gluedWienerProcess t).aemeasurable)
        (.of_forall fun ω ↦ (continuous_gluedWienerProcess ω).continuousOn)
    have hae_X : AEMeasurable (continuousPathMap 1 X) P :=
      aemeasurable_continuousPathMap
        (fun t ht ↦ ((hX_adapt t ht).mono (ℱ.le t) le_rfl).aemeasurable)
        (.of_forall fun ω ↦ (hX_cont_all ω).continuousOn)
    have hW1_mem : MemLp (W 1) 2 P ∧ ∫ ω, (W 1 ω) ^ 2 ∂P = 1 := by
      simpa using integral_sq_isPreBrownianReal_eval hW.toIsPreBrownianReal 1
    have hW_int : ∫ γ, (γ t1) ^ 2 ∂continuousPathLaw P 1 W = 1 := by
      rw [continuousPathLaw_def,
        integral_map hae_W ((ContinuousMap.measurable_eval t1).pow_const 2).aestronglyMeasurable]
      have hcongr : ∫ ω, (continuousPathMap 1 W ω t1) ^ 2 ∂P = ∫ ω, (W 1 ω) ^ 2 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only [W]
          rw [continuousPathMap_apply_of_continuousOn
            (continuous_gluedWienerProcess ω).continuousOn t1])
      rw [hcongr, hW1_mem.2]
    have hX_int : ∫ γ, (γ t1) ^ 2 ∂continuousPathLaw P 1 X = ∫ ω, (X 1 ω) ^ 2 ∂P := by
      rw [continuousPathLaw_def,
        integral_map hae_X ((ContinuousMap.measurable_eval t1).pow_const 2).aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [continuousPathMap_apply_of_continuousOn (hX_cont_all ω).continuousOn t1])
    let μ₁ : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 1)
    have : IsFiniteMeasure μ₁ :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hW_joint : Measurable (fun p : ℝ≥0 × Ω ↦ W (min p.1 1) p.2) :=
      ((hW_prog.isProgressive 1).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le 1)) le_rfl).comp
        (((measurable_fst.min measurable_const).subtype_mk
          (h := fun p : ℝ≥0 × Ω ↦ min_le_right p.1 1)).prodMk measurable_snd)
    have hslice : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1,
        (∫⁻ ω, ‖Real.exp (s : ℝ) * W (min s 1) ω‖ₑ ^ (2 : ℝ) ∂P) ≤
          ENNReal.ofReal ((Real.exp 1) ^ 2) := by
      intro s hs
      have hmem_s := (integral_sq_isPreBrownianReal_eval hW.toIsPreBrownianReal s).1
      have hsq_s := (integral_sq_isPreBrownianReal_eval hW.toIsPreBrownianReal s).2
      have hcongr : (fun ω ↦ ‖Real.exp (s : ℝ) * W (min s 1) ω‖ₑ ^ (2 : ℝ)) =
          fun ω ↦ ENNReal.ofReal ((Real.exp (s : ℝ)) ^ 2 * (W s ω) ^ 2) := by
        ext ω
        rw [min_eq_left hs.2, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs, mul_pow]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((hmem_s.integrable_sq).const_mul _) (.of_forall fun _ ↦ by positivity),
        integral_const_mul, hsq_s]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : (Real.exp (s : ℝ)) ^ 2 ≤ (Real.exp 1) ^ 2 := by
        gcongr; simpa using NNReal.coe_le_coe.mpr hs.2
      exact (mul_le_mul hexp_le (by simpa using NNReal.coe_le_coe.mpr hs.2)
        s.coe_nonneg (sq_nonneg _)).trans_eq (mul_one _)
    have hF_memLp : MemLp (fun p : ℝ≥0 × Ω ↦ Real.exp (p.1 : ℝ) * W (min p.1 1) p.2) 2
        (μ₁.prod P) := by
      have hFm : Measurable (fun p : ℝ≥0 × Ω ↦ Real.exp (p.1 : ℝ) * W (min p.1 1) p.2) :=
        ((Real.continuous_exp.comp NNReal.continuous_coe).measurable.comp measurable_fst).mul
          hW_joint
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hFm.aestronglyMeasurable, ENNReal.toReal_ofNat]
      have hle_prod : (∫⁻ p : ℝ≥0 × Ω,
            ‖Real.exp (p.1 : ℝ) * W (min p.1 1) p.2‖ₑ ^ (2 : ℝ) ∂(μ₁.prod P)) ≤
          ENNReal.ofReal ((Real.exp 1) ^ 2) := by
        rw [lintegral_prod _ (hFm.eNorm.pow_const _).aemeasurable]
        calc (∫⁻ s, (∫⁻ ω, ‖Real.exp (s : ℝ) * W (min s 1) ω‖ₑ ^ (2 : ℝ) ∂P) ∂μ₁)
            ≤ ∫⁻ _, ENNReal.ofReal ((Real.exp 1) ^ 2) ∂μ₁ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hslice s hs
          _ = ENNReal.ofReal ((Real.exp 1) ^ 2) := by
              rw [lintegral_const, Measure.restrict_apply_univ, nnvolume_Ioc]; simp
      exact hle_prod.trans_lt ENNReal.ofReal_lt_top
    have hF1_int : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (p.1 : ℝ) * W (min p.1 1) p.2 * W 1 p.2)
        (μ₁.prod P) := by
      have hW1_prod : MemLp (fun p : ℝ≥0 × Ω ↦ W 1 p.2) 2 (μ₁.prod P) :=
        hW1_mem.1.comp_snd μ₁
      exact hF_memLp.integrable_mul hW1_prod
    have hF2_int : Integrable
        (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦
          (Real.exp (p.1.1 : ℝ) * W (min p.1.1 1) p.2) *
            (Real.exp (p.1.2 : ℝ) * W (min p.1.2 1) p.2))
        ((μ₁.prod μ₁).prod P) := by
      have hmem_proj : ∀ (proj : ℝ≥0 × ℝ≥0 → ℝ≥0) (_ : Measurable proj),
          (∀ᵐ q ∂(μ₁.prod μ₁), proj q ∈ Set.Ioc (0 : ℝ≥0) 1) →
          MemLp (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦
            Real.exp (proj p.1 : ℝ) * W (min (proj p.1) 1) p.2) 2 ((μ₁.prod μ₁).prod P) := by
        intro proj hpm hqp
        have hFm : Measurable (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦
            Real.exp (proj p.1 : ℝ) * W (min (proj p.1) 1) p.2) :=
          (Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp
            (hpm.comp measurable_fst))).mul
            (hW_joint.comp ((hpm.comp measurable_fst).prodMk measurable_snd))
        rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
          hFm.aestronglyMeasurable, ENNReal.toReal_ofNat]
        have hle_prod : (∫⁻ p : (ℝ≥0 × ℝ≥0) × Ω,
              ‖Real.exp (proj p.1 : ℝ) * W (min (proj p.1) 1) p.2‖ₑ ^ (2 : ℝ)
                ∂((μ₁.prod μ₁).prod P)) ≤
            ENNReal.ofReal ((Real.exp 1) ^ 2) := by
          rw [lintegral_prod _ (hFm.eNorm.pow_const _).aemeasurable]
          calc (∫⁻ q, (∫⁻ ω, ‖Real.exp (proj q : ℝ) * W (min (proj q) 1) ω‖ₑ ^ (2 : ℝ) ∂P)
                ∂(μ₁.prod μ₁))
              ≤ ∫⁻ _, ENNReal.ofReal ((Real.exp 1) ^ 2) ∂(μ₁.prod μ₁) :=
                lintegral_mono_ae (hqp.mono fun q hq ↦ hslice (proj q) hq)
            _ = ENNReal.ofReal ((Real.exp 1) ^ 2) := by
                rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod,
                  Measure.restrict_apply_univ, nnvolume_Ioc]; simp
        exact hle_prod.trans_lt ENNReal.ofReal_lt_top
      have hprod_mem : ∀ᵐ q : ℝ≥0 × ℝ≥0 ∂(μ₁.prod μ₁),
          q.1 ∈ Set.Ioc (0 : ℝ≥0) 1 ∧ q.2 ∈ Set.Ioc (0 : ℝ≥0) 1 :=
        ae_prod_Ioc_mem (a := 1) (b := 1)
      exact (hmem_proj Prod.fst measurable_fst (hprod_mem.mono fun _ h ↦ h.1)).integrable_mul
        (hmem_proj Prod.snd measurable_snd (hprod_mem.mono fun _ h ↦ h.2))
    have hcov_W : ∀ u v : ℝ≥0, ∫ ω, W u ω * W v ω ∂P = min (u : ℝ) (v : ℝ) := by
      intro u v
      have hu := (integral_sq_isPreBrownianReal_eval hW.toIsPreBrownianReal u).1
      have hv := (integral_sq_isPreBrownianReal_eval hW.toIsPreBrownianReal v).1
      have hc_eq := covariance_eq_sub hu hv
      rw [hW.toIsPreBrownianReal.covariance_eval u v, hW.toIsPreBrownianReal.integral_eval u,
        hW.toIsPreBrownianReal.integral_eval v, mul_zero, sub_zero] at hc_eq
      exact hc_eq.symm
    let J : Ω → ℝ := fun ω ↦
      Real.exp (-1) * ∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * W s ω ∂nnvolume
    have hWJ_int : Integrable (fun ω ↦ W 1 ω * J ω) P := by
      have hsw := hF1_int.integral_prod_right
      have heq : (fun ω ↦ Real.exp (-1) *
            ∫ s, Real.exp (s : ℝ) * W (min s 1) ω * W 1 ω ∂μ₁) =
          fun ω ↦ W 1 ω * J ω := by
        ext ω; dsimp only [J]
        have hc : ∫ s, Real.exp (s : ℝ) * W (min s 1) ω * W 1 ω ∂μ₁ =
            (∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * W s ω ∂nnvolume) * W 1 ω := by
          rw [integral_mul_const]
          dsimp only [μ₁]
          congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
        rw [hc]; ring
      exact heq ▸ (hsw.const_mul (Real.exp (-1)))
    have hWJ_val : ∫ ω, W 1 ω * J ω ∂P = Real.exp (-1) := by
      have hF1_lhs : ∫ p : ℝ≥0 × Ω, Real.exp (p.1 : ℝ) * W (min p.1 1) p.2 * W 1 p.2 ∂(μ₁.prod P) =
          ∫ ω, ∫ s, Real.exp (s : ℝ) * W (min s 1) ω * W 1 ω ∂μ₁ ∂P :=
        integral_prod_symm _ hF1_int
      have hF1_rhs : ∫ p : ℝ≥0 × Ω, Real.exp (p.1 : ℝ) * W (min p.1 1) p.2 * W 1 p.2 ∂(μ₁.prod P) =
          ∫ s, ∫ ω, Real.exp (s : ℝ) * W (min s 1) ω * W 1 ω ∂P ∂μ₁ :=
        integral_prod _ hF1_int
      have hinner1 : ∀ ω, (∫ s, Real.exp (s : ℝ) * W (min s 1) ω * W 1 ω ∂μ₁) =
          W 1 ω * (∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * W s ω ∂nnvolume) := by
        intro ω; rw [integral_mul_const, mul_comm]; dsimp only [μ₁]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
      have hinner2 : ∫ s, (∫ ω, Real.exp (s : ℝ) * W (min s 1) ω * W 1 ω ∂P) ∂μ₁ =
          ∫ s in Set.Ioc 0 1, (s : ℝ) * Real.exp (s : ℝ) ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp_rw [min_eq_left hs.2, mul_assoc, integral_const_mul, hcov_W s 1,
          min_eq_left (NNReal.coe_le_coe.mpr hs.2), mul_comm]
      have htot : ∫ ω, W 1 ω * J ω ∂P =
          Real.exp (-1) * ∫ ω, W 1 ω * (∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * W s ω ∂nnvolume)
            ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ by dsimp only [J]; ring)
      rw [htot, ← integral_congr_ae (.of_forall hinner1), ← hF1_lhs, hF1_rhs, hinner2,
        integral_Ioc_nnvolume_id_mul_exp, mul_one]
    have hJ2_int : Integrable (fun ω ↦ (J ω) ^ 2) P := by
      have hsw := hF2_int.integral_prod_right
      have heq : (fun ω ↦ (Real.exp (-1)) ^ 2 *
            ∫ p : ℝ≥0 × ℝ≥0,
              (Real.exp (p.1 : ℝ) * W (min p.1 1) ω) *
                (Real.exp (p.2 : ℝ) * W (min p.2 1) ω) ∂(μ₁.prod μ₁)) =
          fun ω ↦ (J ω) ^ 2 := by
        ext ω
        have hmul := integral_prod_mul (μ := μ₁) (ν := μ₁)
          (fun s ↦ Real.exp (s : ℝ) * W (min s 1) ω)
          (fun r ↦ Real.exp (r : ℝ) * W (min r 1) ω)
        have hcongr : ∫ s, Real.exp (s : ℝ) * W (min s 1) ω ∂μ₁ =
            ∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * W s ω ∂nnvolume := by
          dsimp only [μ₁]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
        dsimp only [J]
        rw [hmul, hcongr, mul_pow, sq, sq]
      exact heq ▸ (hsw.const_mul ((Real.exp (-1)) ^ 2))
    have hJ2_le : ∫ ω, (J ω) ^ 2 ∂P ≤ Real.exp (-1) - Real.exp (-2) := by
      have hF2_lhs : ∫ p : (ℝ≥0 × ℝ≥0) × Ω,
            (Real.exp (p.1.1 : ℝ) * W (min p.1.1 1) p.2) *
              (Real.exp (p.1.2 : ℝ) * W (min p.1.2 1) p.2) ∂((μ₁.prod μ₁).prod P) =
          ∫ ω, ∫ p : ℝ≥0 × ℝ≥0,
            (Real.exp (p.1 : ℝ) * W (min p.1 1) ω) *
              (Real.exp (p.2 : ℝ) * W (min p.2 1) ω) ∂(μ₁.prod μ₁) ∂P :=
        integral_prod_symm _ hF2_int
      have hF2_rhs : ∫ p : (ℝ≥0 × ℝ≥0) × Ω,
            (Real.exp (p.1.1 : ℝ) * W (min p.1.1 1) p.2) *
              (Real.exp (p.1.2 : ℝ) * W (min p.1.2 1) p.2) ∂((μ₁.prod μ₁).prod P) =
          ∫ p : ℝ≥0 × ℝ≥0, ∫ ω,
            (Real.exp (p.1 : ℝ) * W (min p.1 1) ω) *
              (Real.exp (p.2 : ℝ) * W (min p.2 1) ω) ∂P ∂(μ₁.prod μ₁) :=
        integral_prod _ hF2_int
      have hJ2_eq : ∫ ω, (J ω) ^ 2 ∂P = (Real.exp (-1)) ^ 2 *
          ∫ p : ℝ≥0 × ℝ≥0, ∫ ω,
            (Real.exp (p.1 : ℝ) * W (min p.1 1) ω) *
              (Real.exp (p.2 : ℝ) * W (min p.2 1) ω) ∂P ∂(μ₁.prod μ₁) := by
        rw [← hF2_rhs, hF2_lhs, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        have hmul := integral_prod_mul (μ := μ₁) (ν := μ₁)
          (fun s ↦ Real.exp (s : ℝ) * W (min s 1) ω)
          (fun r ↦ Real.exp (r : ℝ) * W (min r 1) ω)
        have hcongr : ∫ s, Real.exp (s : ℝ) * W (min s 1) ω ∂μ₁ =
            ∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * W s ω ∂nnvolume := by
          dsimp only [μ₁]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
        dsimp only [J]; rw [hmul, hcongr, mul_pow, sq, sq]
      have h_int_cov : Integrable
          (fun p : ℝ≥0 × ℝ≥0 ↦
            Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * min (p.1 : ℝ) (p.2 : ℝ))
          (μ₁.prod μ₁) := by
        refine (hF2_int.integral_prod_left).congr ?_
        filter_upwards [ae_prod_Ioc_mem (a := 1) (b := 1)] with ⟨s, r⟩ ⟨hs, hr⟩
        have heq_sr : (fun ω ↦ (Real.exp (s : ℝ) * W (min s 1) ω) *
              (Real.exp (r : ℝ) * W (min r 1) ω)) =
            fun ω ↦ (Real.exp (s : ℝ) * Real.exp (r : ℝ)) * (W s ω * W r ω) := by
          ext ω; rw [min_eq_left hs.2, min_eq_left hr.2]; ring
        rw [heq_sr, integral_const_mul, hcov_W s r]
      have h_int_avg : Integrable
          (fun p : ℝ≥0 × ℝ≥0 ↦
            Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * (((p.1 : ℝ) + (p.2 : ℝ)) / 2))
          (μ₁.prod μ₁) := by
        refine integrable_prod_Ioc_one_of_continuous ?_
        exact ((Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst)).mul
          (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_snd))).mul
          (((NNReal.continuous_coe.comp continuous_fst).add
            (NNReal.continuous_coe.comp continuous_snd)).div_const 2)
      have h_le_avg : (∫ p : ℝ≥0 × ℝ≥0,
            Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * min (p.1 : ℝ) (p.2 : ℝ) ∂(μ₁.prod μ₁)) ≤
          ∫ p : ℝ≥0 × ℝ≥0,
            Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * (((p.1 : ℝ) + (p.2 : ℝ)) / 2)
            ∂(μ₁.prod μ₁) := by
        refine integral_mono h_int_cov h_int_avg fun ⟨s, r⟩ ↦ ?_
        have hmin : min (s : ℝ) (r : ℝ) ≤ ((s : ℝ) + (r : ℝ)) / 2 := by
          linarith [min_le_left (s : ℝ) (r : ℝ), min_le_right (s : ℝ) (r : ℝ)]
        exact mul_le_mul_of_nonneg_left hmin (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      have h_avg_val : ∫ p : ℝ≥0 × ℝ≥0,
            Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * (((p.1 : ℝ) + (p.2 : ℝ)) / 2)
            ∂(μ₁.prod μ₁) = Real.exp 1 - 1 := by
        have h1 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
            ((p.1 : ℝ) * Real.exp (p.1 : ℝ)) * Real.exp (p.2 : ℝ) / 2) (μ₁.prod μ₁) :=
          integrable_prod_Ioc_one_of_continuous
            ((((NNReal.continuous_coe.comp continuous_fst).mul
              (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst))).mul
              (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_snd))).div_const 2)
        have h2 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
            Real.exp (p.1 : ℝ) * ((p.2 : ℝ) * Real.exp (p.2 : ℝ)) / 2) (μ₁.prod μ₁) :=
          integrable_prod_Ioc_one_of_continuous
            (((Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst)).mul
              ((NNReal.continuous_coe.comp continuous_snd).mul
                (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_snd)))).div_const
              2)
        have hsplit : (fun p : ℝ≥0 × ℝ≥0 ↦
              Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * (((p.1 : ℝ) + (p.2 : ℝ)) / 2)) =
            fun p ↦ ((p.1 : ℝ) * Real.exp (p.1 : ℝ)) * Real.exp (p.2 : ℝ) / 2 +
              Real.exp (p.1 : ℝ) * ((p.2 : ℝ) * Real.exp (p.2 : ℝ)) / 2 := by
          ext p; ring
        have h_exp : ∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) ∂nnvolume = Real.exp 1 - 1 := by
          rw [integral_Ioc_nnvolume_coe_eq (g := Real.exp) zero_le_one
            Real.continuous_exp.measurable, NNReal.coe_zero, NNReal.coe_one, integral_exp,
            Real.exp_zero]
        rw [hsplit, integral_add h1 h2]
        have h1' : (∫ p : ℝ≥0 × ℝ≥0, ((p.1 : ℝ) * Real.exp (p.1 : ℝ)) * Real.exp (p.2 : ℝ) / 2
            ∂(μ₁.prod μ₁)) = (Real.exp 1 - 1) / 2 := by
          rw [integral_div, integral_prod_mul (μ := μ₁) (ν := μ₁)
            (fun s ↦ (s : ℝ) * Real.exp (s : ℝ)) (fun r ↦ Real.exp (r : ℝ)),
            integral_Ioc_nnvolume_id_mul_exp, h_exp, one_mul]
        have h2' : (∫ p : ℝ≥0 × ℝ≥0, Real.exp (p.1 : ℝ) * ((p.2 : ℝ) * Real.exp (p.2 : ℝ)) / 2
            ∂(μ₁.prod μ₁)) = (Real.exp 1 - 1) / 2 := by
          rw [integral_div, integral_prod_mul (μ := μ₁) (ν := μ₁)
            (fun s ↦ Real.exp (s : ℝ)) (fun r ↦ (r : ℝ) * Real.exp (r : ℝ)),
            h_exp, integral_Ioc_nnvolume_id_mul_exp, mul_one]
        rw [h1', h2']; ring
      have h_rhs_eq : ∫ p : ℝ≥0 × ℝ≥0, ∫ ω,
            (Real.exp (p.1 : ℝ) * W (min p.1 1) ω) *
              (Real.exp (p.2 : ℝ) * W (min p.2 1) ω) ∂P ∂(μ₁.prod μ₁) =
          ∫ p : ℝ≥0 × ℝ≥0,
            Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * min (p.1 : ℝ) (p.2 : ℝ) ∂(μ₁.prod μ₁) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_prod_Ioc_mem (a := 1) (b := 1)] with ⟨s, r⟩ ⟨hs, hr⟩
        have heq_sr : (fun ω ↦ (Real.exp (s : ℝ) * W (min s 1) ω) *
              (Real.exp (r : ℝ) * W (min r 1) ω)) =
            fun ω ↦ (Real.exp (s : ℝ) * Real.exp (r : ℝ)) * (W s ω * W r ω) := by
          ext ω; rw [min_eq_left hs.2, min_eq_left hr.2]; ring
        rw [heq_sr, integral_const_mul, hcov_W s r]
      rw [hJ2_eq, h_rhs_eq]
      calc (Real.exp (-1)) ^ 2 * ∫ p : ℝ≥0 × ℝ≥0,
              Real.exp (p.1 : ℝ) * Real.exp (p.2 : ℝ) * min (p.1 : ℝ) (p.2 : ℝ) ∂(μ₁.prod μ₁)
          ≤ (Real.exp (-1)) ^ 2 * (Real.exp 1 - 1) := by
            gcongr; exact h_le_avg.trans_eq h_avg_val
        _ = Real.exp (-1) - Real.exp (-2) := by
            rw [sq, mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add]
            norm_num [Real.exp_zero]
    have hX1_eq : (fun ω ↦ (X 1 ω) ^ 2) =
        fun ω ↦ (W 1 ω) ^ 2 - 2 * (W 1 ω * J ω) + (J ω) ^ 2 := by
      ext ω; dsimp only [X, J]; simp only [NNReal.coe_one]; ring
    have hX1_int_lt : ∫ ω, (X 1 ω) ^ 2 ∂P < 1 := by
      rw [hX1_eq,
        integral_add (f := fun ω ↦ (W 1 ω) ^ 2 - 2 * (W 1 ω * J ω)) (g := fun ω ↦ (J ω) ^ 2)
          (hW1_mem.1.integrable_sq.sub (hWJ_int.const_mul 2)) hJ2_int,
        integral_sub (f := fun ω ↦ (W 1 ω) ^ 2) (g := fun ω ↦ 2 * (W 1 ω * J ω))
          hW1_mem.1.integrable_sq (hWJ_int.const_mul 2),
        integral_const_mul, hW1_mem.2, hWJ_val]
      linarith [Real.exp_pos (-1 : ℝ), Real.exp_pos (-2 : ℝ)]
    rw [heq, hW_int] at hX_int
    linarith
  exact ⟨inferInstance, P, inferInstance, ℱ, W, X, b, inferInstance, hW, hc, hb_meas,
    hX_adapt, hX_cont, hX_sq, hW_sq, hX_eq, hac1, hac2, hne⟩

end ProbabilityTheory
