module

public import PaperLib.Probability.EastModel.Lattice
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Excess.Memoryless

/-!
# Canonical Poisson–Bernoulli Graphical Space and Swart Percolation for the East Model

Constructs the canonical product-exponential / product-Bernoulli probability space for the
Harris–Swart graphical representation of the continuous-time East model on arbitrary site types
`V`, establishes almost-sure clock non-degeneracy on countable lattices, and proves Swart's
exponential percolation bound and almost-sure finiteness of backward causal clock-ring chains
on `Fin d → ℤ`.

## Main declarations

* `EastSample`, `eastClockStreamMeasure`, `eastClockMeasure`, `eastMarkMeasure`,
  `eastGraphicalMeasure`, `eastSampleSplit`, `measurePreserving_eastSampleSplit`,
  `indepFun_fst_snd_eastGraphicalMeasure`, `iIndepFun_eval_eastClockMeasure`,
  `iIndepFun_eastClock`, `iIndepFun_eastMark`.
* `eastClockGap`, `eastClockTime`, `eastProposedSpin`, `map_eastProposedSpin_eq_bernoulliMeasure`,
  `eastGraphicalMeasure_real_first_clock_ge`, `eastGraphicalMeasure_real_first_clock_gt`,
  `ae_pos_eastClockGap`, `ae_strictMono_eastClockTime`, `ae_unbounded_eastClockTime`,
  `ae_distinct_eastClockTime`, `IsGoodClockConfig`, `ae_isGoodClockConfig`.
* `HasEastClockChain`, `HasEastWalkChain`, `eastWalkOfDirs`, `hasEastClockChain_iff_exists_walk`,
  `measurableSet_hasEastClockChain`, `eastGraphicalMeasure_hasEastWalkChain_le`,
  `eastGraphicalMeasure_hasEastClockChain_le`, `ae_eventually_not_hasEastClockChain`,
  `IsSwartGoodSample`, `ae_isSwartGoodSample`, `hasEastClockChain_congr_pastBall`,
  `hasEastClockChain_congr_clocks_pastBall`.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Canonical Poisson–Bernoulli graphical probability space -/

section CanonicalSpace

/-- Canonical sample space `(V → ℕ → ℝ) × (V → ℕ → Bool)` pairing per-site unit-rate exponential
clock streams with per-site i.i.d. Bernoulli spin-proposal streams. -/
abbrev EastSample (V : Type*) := (V → ℕ → ℝ) × (V → ℕ → Bool)

/-- Law of a single i.i.d. unit-rate exponential inter-arrival stream on `ℕ → ℝ`. -/
def eastClockStreamMeasure : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

theorem eastClockStreamMeasure_def :
    eastClockStreamMeasure = Measure.infinitePi fun _ : ℕ ↦ expMeasure 1 := rfl

/-- `eastClockStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEastClockStreamMeasure :
    IsProbabilityMeasure eastClockStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [eastClockStreamMeasure_def]; infer_instance

/-- Independent unit-rate exponential clock streams indexed by sites `V`. -/
def eastClockMeasure (V : Type*) : Measure (V → ℕ → ℝ) :=
  Measure.infinitePi fun _ : V ↦ eastClockStreamMeasure

theorem eastClockMeasure_def (V : Type*) :
    eastClockMeasure V = Measure.infinitePi fun _ : V ↦ eastClockStreamMeasure := rfl

/-- `eastClockMeasure V` is a probability measure. -/
instance instIsProbabilityMeasureEastClockMeasure (V : Type*) :
    IsProbabilityMeasure (eastClockMeasure V) := by rw [eastClockMeasure_def]; infer_instance

/-- Independent homogeneous Bernoulli(`p`) spin-proposal streams indexed by sites `V`. -/
def eastMarkMeasure (V : Type*) (p : unitInterval) : Measure (V → ℕ → Bool) :=
  Measure.infinitePi fun _ : V ↦ bernoulliHomMeasure ℕ p

theorem eastMarkMeasure_def (V : Type*) (p : unitInterval) :
    eastMarkMeasure V p = Measure.infinitePi fun _ : V ↦ bernoulliHomMeasure ℕ p := rfl

/-- `eastMarkMeasure V p` is a probability measure. -/
instance instIsProbabilityMeasureEastMarkMeasure (V : Type*) (p : unitInterval) :
    IsProbabilityMeasure (eastMarkMeasure V p) := by rw [eastMarkMeasure_def]; infer_instance

/-- Canonical product probability measure `(eastClockMeasure V).prod (eastMarkMeasure V p)`. -/
def eastGraphicalMeasure (V : Type*) (p : unitInterval) : Measure (EastSample V) :=
  (eastClockMeasure V).prod (eastMarkMeasure V p)

theorem eastGraphicalMeasure_def (V : Type*) (p : unitInterval) :
    eastGraphicalMeasure V p = (eastClockMeasure V).prod (eastMarkMeasure V p) := rfl

/-- `eastGraphicalMeasure V p` is a probability measure. -/
instance instIsProbabilityMeasureEastGraphicalMeasure (V : Type*) (p : unitInterval) :
    IsProbabilityMeasure (eastGraphicalMeasure V p) := by
  rw [eastGraphicalMeasure_def]; infer_instance

@[simp] theorem eastGraphicalMeasure_fst (V : Type*) (p : unitInterval) :
    (eastGraphicalMeasure V p).map Prod.fst = eastClockMeasure V :=
  measurePreserving_fst.map_eq

@[simp] theorem eastGraphicalMeasure_snd (V : Type*) (p : unitInterval) :
    (eastGraphicalMeasure V p).map Prod.snd = eastMarkMeasure V p :=
  measurePreserving_snd.map_eq

@[simp] theorem eastClockMeasure_map_eval {V : Type*} (x : V) :
    (eastClockMeasure V).map (fun c ↦ c x) = eastClockStreamMeasure :=
  Measure.infinitePi_map_eval _ x

@[simp] theorem eastMarkMeasure_map_eval {V : Type*} (x : V) (p : unitInterval) :
    (eastMarkMeasure V p).map (fun m ↦ m x) = bernoulliHomMeasure ℕ p :=
  Measure.infinitePi_map_eval _ x

private theorem measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) :=
  ((((measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp
    ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd))).comp
    ((MeasurePreserving.id μa).prod
      ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd)))).comp
    ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm)).comp
    (measurePreserving_prodAssoc μa μb (μc.prod μd))

/-- Canonical measurable isomorphism splitting `EastSample V` into independent restrictions on
`S : Set V` and its complement `Sᶜ`. -/
def eastSampleSplit {V : Type*} (S : Set V) :
    EastSample V ≃ᵐ EastSample ↥S × EastSample ↥(Sᶜ : Set V) where
  toFun ω := ((S.domRestrict ω.1, S.domRestrict ω.2),
    ((Sᶜ : Set V).domRestrict ω.1, (Sᶜ : Set V).domRestrict ω.2))
  invFun z :=
    (fun x ↦ @dite (ℕ → ℝ) (x ∈ S) (Classical.propDecidable _)
        (fun hx ↦ z.1.1 ⟨x, hx⟩) (fun hx ↦ z.2.1 ⟨x, hx⟩),
     fun x ↦ @dite (ℕ → Bool) (x ∈ S) (Classical.propDecidable _)
        (fun hx ↦ z.1.2 ⟨x, hx⟩) (fun hx ↦ z.2.2 ⟨x, hx⟩))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
    (funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext
    (Prod.ext (funext fun ⟨_, hx⟩ ↦ dite_eq_left hx) (funext fun ⟨_, hx⟩ ↦ dite_eq_left hx))
    (Prod.ext (funext fun ⟨_, hx⟩ ↦ dite_eq_right hx) (funext fun ⟨_, hx⟩ ↦ dite_eq_right hx))
  measurable_toFun :=
    (((Set.measurable_restrict S).comp measurable_fst).prodMk
      ((Set.measurable_restrict S).comp measurable_snd)).prodMk
      (((Set.measurable_restrict (Sᶜ : Set V)).comp measurable_fst).prodMk
        ((Set.measurable_restrict (Sᶜ : Set V)).comp measurable_snd))
  measurable_invFun := by
    let P := EastSample ↥S × EastSample ↥(Sᶜ : Set V)
    have hjoin {α : Type} [MeasurableSpace α] {g₁ : P → ↥S → α} {g₂ : P → ↥(Sᶜ : Set V) → α}
        (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
        Measurable fun z x ↦ @dite α (x ∈ S) (Classical.propDecidable _)
          (fun h ↦ g₁ z ⟨x, h⟩) (fun h ↦ g₂ z ⟨x, h⟩) := Measurable.of_eval fun x ↦ by
      by_cases hx : x ∈ S
      · convert (measurable_pi_apply (⟨x, hx⟩ : ↥S)).comp hg₁ using 1
        exact funext fun _ ↦ dite_eq_left hx
      · convert (measurable_pi_apply (⟨x, hx⟩ : ↥(Sᶜ : Set V))).comp hg₂ using 1
        exact funext fun _ ↦ dite_eq_right hx
    exact (hjoin (α := ℕ → ℝ) (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).prodMk
      (hjoin (α := ℕ → Bool) (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd))

@[simp, grind =] theorem eastSampleSplit_apply {V : Type*} (S : Set V) (ω : EastSample V) :
    eastSampleSplit S ω = ((S.domRestrict ω.1, S.domRestrict ω.2),
      ((Sᶜ : Set V).domRestrict ω.1, (Sᶜ : Set V).domRestrict ω.2)) := rfl

@[simp, grind =] theorem eastSampleSplit_symm_fst_of_mem {V : Type*} (S : Set V)
    (z : EastSample ↥S × EastSample ↥(Sᶜ : Set V)) {x : V} (hx : x ∈ S) :
    ((eastSampleSplit S).symm z).1 x = z.1.1 ⟨x, hx⟩ := dite_eq_left hx

@[simp, grind =] theorem eastSampleSplit_symm_snd_of_mem {V : Type*} (S : Set V)
    (z : EastSample ↥S × EastSample ↥(Sᶜ : Set V)) {x : V} (hx : x ∈ S) :
    ((eastSampleSplit S).symm z).2 x = z.1.2 ⟨x, hx⟩ := dite_eq_left hx

@[simp, grind =] theorem eastSampleSplit_symm_fst_of_notMem {V : Type*} (S : Set V)
    (z : EastSample ↥S × EastSample ↥(Sᶜ : Set V)) {x : V} (hx : x ∉ S) :
    ((eastSampleSplit S).symm z).1 x = z.2.1 ⟨x, hx⟩ := dite_eq_right hx

@[simp, grind =] theorem eastSampleSplit_symm_snd_of_notMem {V : Type*} (S : Set V)
    (z : EastSample ↥S × EastSample ↥(Sᶜ : Set V)) {x : V} (hx : x ∉ S) :
    ((eastSampleSplit S).symm z).2 x = z.2.2 ⟨x, hx⟩ := dite_eq_right hx

/-- Joint evaluation of `(eastSampleSplit S).symm z` at a site `x ∈ S`. -/
theorem eastSampleSplit_symm_apply_of_mem {V : Type*} (S : Set V)
    (z : EastSample ↥S × EastSample ↥(Sᶜ : Set V)) {x : V} (hx : x ∈ S) :
    ((eastSampleSplit S).symm z).1 x = z.1.1 ⟨x, hx⟩ ∧
      ((eastSampleSplit S).symm z).2 x = z.1.2 ⟨x, hx⟩ := ⟨dite_eq_left hx, dite_eq_left hx⟩

/-- Joint evaluation of `(eastSampleSplit S).symm z` at a site `x ∉ S`. -/
theorem eastSampleSplit_symm_apply_of_notMem {V : Type*} (S : Set V)
    (z : EastSample ↥S × EastSample ↥(Sᶜ : Set V)) {x : V} (hx : x ∉ S) :
    ((eastSampleSplit S).symm z).1 x = z.2.1 ⟨x, hx⟩ ∧
      ((eastSampleSplit S).symm z).2 x = z.2.2 ⟨x, hx⟩ := ⟨dite_eq_right hx, dite_eq_right hx⟩

/-- Coordinate splitting `eastSampleSplit S` preserves `eastGraphicalMeasure V p`. -/
theorem measurePreserving_eastSampleSplit {V : Type*} (S : Set V) (p : unitInterval) :
    MeasurePreserving (eastSampleSplit S) (eastGraphicalMeasure V p)
      ((eastGraphicalMeasure ↥S p).prod (eastGraphicalMeasure ↥(Sᶜ : Set V) p)) := by
  have hmp {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
      MeasurePreserving (fun f : V → α ↦ (S.domRestrict f, (Sᶜ : Set V).domRestrict f))
        (Measure.infinitePi fun _ : V ↦ μ)
        ((Measure.infinitePi fun _ : ↥S ↦ μ).prod (Measure.infinitePi fun _ : ↥(Sᶜ : Set V) ↦ μ)) :=
    ⟨(Set.measurable_restrict S).prodMk (Set.measurable_restrict (Sᶜ : Set V)),
      infinitePi_map_pair_domRestrict _ disjoint_compl_right⟩
  exact (measurePreserving_prodProdProdComm (eastClockMeasure ↥S) (eastClockMeasure ↥(Sᶜ : Set V))
    (eastMarkMeasure ↥S p) (eastMarkMeasure ↥(Sᶜ : Set V) p)).comp
    ((hmp eastClockStreamMeasure).prod (hmp (bernoulliHomMeasure ℕ p)))

/-- Under `eastGraphicalMeasure V p`, clock streams and Bernoulli mark streams are independent. -/
theorem indepFun_fst_snd_eastGraphicalMeasure (V : Type*) (p : unitInterval) :
    IndepFun (Prod.fst : EastSample V → V → ℕ → ℝ) (Prod.snd : EastSample V → V → ℕ → Bool)
      (eastGraphicalMeasure V p) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    eastGraphicalMeasure_fst, eastGraphicalMeasure_snd]
  exact Measure.map_id

/-- Clock streams at distinct sites are mutually independent under `eastClockMeasure V`. -/
theorem iIndepFun_eval_eastClockMeasure (V : Type*) :
    iIndepFun (fun (x : V) (c : V → ℕ → ℝ) ↦ c x) (eastClockMeasure V) :=
  iIndepFun_eval_infinitePi _

/-- Clock streams at distinct sites are mutually independent under `eastGraphicalMeasure V p`. -/
theorem iIndepFun_eastClock (V : Type*) (p : unitInterval) :
    iIndepFun (fun (x : V) (ω : EastSample V) ↦ ω.1 x) (eastGraphicalMeasure V p) := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun x ↦ (measurable_pi_apply x).comp
    (measurable_fst : Measurable (Prod.fst : EastSample V → V → ℕ → ℝ))).mpr ?_
  change (eastGraphicalMeasure V p).map Prod.fst = _
  rw [eastGraphicalMeasure_fst, eastClockMeasure_def]; congr 1; funext x
  rw [← Measure.map_map (measurable_pi_apply x) measurable_fst, eastGraphicalMeasure_fst,
    eastClockMeasure_map_eval]

/-- Spin-proposal mark streams at distinct sites are mutually independent under
`eastGraphicalMeasure V p`. -/
theorem iIndepFun_eastMark (V : Type*) (p : unitInterval) :
    iIndepFun (fun (x : V) (ω : EastSample V) ↦ ω.2 x) (eastGraphicalMeasure V p) := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun x ↦ (measurable_pi_apply x).comp
    (measurable_snd : Measurable (Prod.snd : EastSample V → V → ℕ → Bool))).mpr ?_
  change (eastGraphicalMeasure V p).map Prod.snd = _
  rw [eastGraphicalMeasure_snd, eastMarkMeasure_def]; congr 1; funext x
  rw [← Measure.map_map (measurable_pi_apply x) measurable_snd, eastGraphicalMeasure_snd,
    eastMarkMeasure_map_eval]

end CanonicalSpace

/-! ### Clock arrival times, proposed marks, and basic Poisson stream laws -/

section ClockTimesAndStreamLaws

variable {V : Type*}

/-- Nonnegative clamped `n`-th inter-arrival gap `Real.toNNReal (ω.1 x n)` at site `x`. -/
def eastClockGap (ω : EastSample V) (x : V) (n : ℕ) : ℝ≥0 := Real.toNNReal (ω.1 x n)

theorem eastClockGap_def (ω : EastSample V) (x : V) (n : ℕ) :
    eastClockGap ω x n = Real.toNNReal (ω.1 x n) := rfl

/-- Measurability of `eastClockGap`. -/
theorem measurable_eastClockGap (x : V) (n : ℕ) :
    Measurable (fun ω : EastSample V ↦ eastClockGap ω x n) :=
  measurable_real_toNNReal.comp
    ((measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_fst))

/-- The `(n + 1)`-st clock arrival time `∑ k ∈ range (n + 1), max (ω.1 x k) 0` at site `x`. -/
def eastClockTime (ω : EastSample V) (x : V) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), max (ω.1 x k) 0

theorem eastClockTime_def (ω : EastSample V) (x : V) (n : ℕ) :
    eastClockTime ω x n = ∑ k ∈ Finset.range (n + 1), max (ω.1 x k) 0 := rfl

/-- Every clock arrival time is nonnegative. -/
theorem eastClockTime_nonneg (ω : EastSample V) (x : V) (n : ℕ) : 0 ≤ eastClockTime ω x n :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0

@[simp, grind =] theorem eastClockTime_zero (ω : EastSample V) (x : V) :
    eastClockTime ω x 0 = max (ω.1 x 0) 0 := by simp [eastClockTime_def]

@[simp, grind =] theorem eastClockTime_succ (ω : EastSample V) (x : V) (n : ℕ) :
    eastClockTime ω x (n + 1) = eastClockTime ω x n + max (ω.1 x (n + 1)) 0 := by
  simp [eastClockTime_def, Finset.sum_range_succ]

/-- Clock arrival times at a fixed site are monotone in the ring index. -/
theorem monotone_eastClockTime (ω : EastSample V) (x : V) : Monotone (eastClockTime ω x) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [eastClockTime_succ]; exact le_add_of_nonneg_right (le_max_right _ 0)

/-- Measurability of `eastClockTime`. -/
theorem measurable_eastClockTime (x : V) (n : ℕ) :
    Measurable (fun ω : EastSample V ↦ eastClockTime ω x n) :=
  Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp
    ((measurable_pi_apply x).comp measurable_fst)).max measurable_const

/-- The proposed Boolean spin `ω.2 x n` attached to the `(n + 1)`-st clock ring at site `x`. -/
def eastProposedSpin (ω : EastSample V) (x : V) (n : ℕ) : Bool := ω.2 x n

theorem eastProposedSpin_def (ω : EastSample V) (x : V) (n : ℕ) :
    eastProposedSpin ω x n = ω.2 x n := rfl

/-- Measurability of `eastProposedSpin`. -/
theorem measurable_eastProposedSpin (x : V) (n : ℕ) :
    Measurable (fun ω : EastSample V ↦ eastProposedSpin ω x n) :=
  (measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_snd)

/-- Each proposed spin has marginal law `bernoulliMeasure true false p`. -/
@[simp] theorem map_eastProposedSpin_eq_bernoulliMeasure (V : Type*) (p : unitInterval) (x : V)
    (n : ℕ) : (eastGraphicalMeasure V p).map (fun ω ↦ eastProposedSpin ω x n) =
      bernoulliMeasure true false p := by
  change (eastGraphicalMeasure V p).map
      ((fun u : ℕ → Bool ↦ u n) ∘ (fun m : V → ℕ → Bool ↦ m x) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply n) ((measurable_pi_apply x).comp measurable_snd),
    ← Measure.map_map (measurable_pi_apply x) measurable_snd, eastGraphicalMeasure_snd,
    eastMarkMeasure_map_eval, bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure]

private def streamGap (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := Real.toNNReal (w k)

private theorem measurable_streamGap (k : ℕ) : Measurable (streamGap k) :=
  measurable_real_toNNReal.comp (measurable_pi_apply k)

private theorem coe_arrival_streamGap (n : ℕ) (w : ℕ → ℝ) :
    (arrival streamGap (n + 1) w : ℝ) = ∑ k ∈ Finset.range (n + 1), max (w k) 0 := by
  simp only [arrival_def, NNReal.coe_sum, streamGap]
  exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal' (w k)

private theorem hasLaw_eval_eastClockStreamMeasure (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) eastClockStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private theorem iIndepFun_streamGap : iIndepFun streamGap eastClockStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)

private theorem hasLaw_streamGap (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ (streamGap k w : ℝ)) (expMeasure (1 : ℝ≥0)) eastClockStreamMeasure :=
  (hasLaw_eval_eastClockStreamMeasure k).congr <|
    (ae_pos_of_hasLaw_expMeasure (hasLaw_eval_eastClockStreamMeasure k)).mono fun w hw ↦
      Real.coe_toNNReal (w k) hw.le

private theorem eastClockStreamMeasure_arrival_eq_zero (n : ℕ) (c : ℝ) :
    eastClockStreamMeasure {w : ℕ → ℝ | ∑ k ∈ Finset.range (n + 1), max (w k) 0 = c} = 0 := by
  have hm : Measurable (fun w : ℕ → ℝ ↦ ∑ k ∈ Finset.range (n + 1), max (w k) 0) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).max measurable_const
  have hlaw := (hasLaw_arrival_gammaMeasure iIndepFun_streamGap hasLaw_streamGap
    (Nat.succ_ne_zero n)).congr (ae_of_all _ fun w ↦ (coe_arrival_streamGap n w).symm)
  rw [show {w : ℕ → ℝ | ∑ k ∈ Finset.range (n + 1), max (w k) 0 = c} =
      (fun w ↦ ∑ k ∈ Finset.range (n + 1), max (w k) 0) ⁻¹' {c} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton c), hlaw.map_eq]
  exact measure_singleton c

private theorem measurePreserving_clock_eval (p : unitInterval) (x : V) :
    MeasurePreserving (fun ω : EastSample V ↦ ω.1 x)
      (eastGraphicalMeasure V p) eastClockStreamMeasure :=
  ⟨(measurable_pi_apply x).comp measurable_fst, by
    change (eastGraphicalMeasure V p).map ((fun c : V → ℕ → ℝ ↦ c x) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply x) measurable_fst, eastGraphicalMeasure_fst,
      eastClockMeasure_map_eval]⟩

/-- Probability that the first clock ring at `x` occurs strictly after `t ≥ 0` is `exp (-t)`. -/
theorem eastGraphicalMeasure_real_first_clock_gt (p : unitInterval) (x : V) {t : ℝ} (ht : 0 ≤ t) :
    (eastGraphicalMeasure V p).real {ω | t < eastClockTime ω x 0} = Real.exp (-t) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hset : {ω : EastSample V | t < eastClockTime ω x 0} =
      ((fun w : ℕ → ℝ ↦ w 0) ∘ fun ω : EastSample V ↦ ω.1 x) ⁻¹' Set.Ioi t := by
    ext ω; simp only [Set.mem_ofPred_eq, eastClockTime_zero, Set.mem_preimage,
      Function.comp_apply, Set.mem_Ioi, lt_max_iff]
    exact ⟨fun h ↦ h.resolve_right (not_lt_of_ge ht), Or.inl⟩
  have hmp := measurePreserving_clock_eval p x
  rw [hset, ← map_measureReal_apply ((measurable_pi_apply 0).comp hmp.measurable) measurableSet_Ioi,
    ← Measure.map_map (measurable_pi_apply 0) hmp.measurable, hmp.map_eq,
    (hasLaw_eval_eastClockStreamMeasure 0).map_eq, measureReal_Ioi_expMeasure one_pos,
    ite_eq_left ht, one_mul]

/-- Probability that the first clock ring at `x` occurs at or after `t ≥ 0` is `exp (-t)`. -/
theorem eastGraphicalMeasure_real_first_clock_ge (p : unitInterval) (x : V) {t : ℝ} (ht : 0 ≤ t) :
    (eastGraphicalMeasure V p).real {ω | t ≤ eastClockTime ω x 0} = Real.exp (-t) := by
  have hm : Measurable (fun w : ℕ → ℝ ↦ ∑ k ∈ Finset.range 1, max (w k) 0) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).max measurable_const
  have hmp := measurePreserving_clock_eval p x
  have hnull : eastGraphicalMeasure V p {ω | eastClockTime ω x 0 = t} = 0 := by
    change eastGraphicalMeasure V p ((fun ω : EastSample V ↦ ω.1 x) ⁻¹'
      ((fun w : ℕ → ℝ ↦ ∑ k ∈ Finset.range 1, max (w k) 0) ⁻¹' {t})) = 0
    rw [← Measure.map_apply hmp.measurable (hm (measurableSet_singleton t)), hmp.map_eq]
    exact eastClockStreamMeasure_arrival_eq_zero 0 t
  have hae : ∀ᵐ ω ∂eastGraphicalMeasure V p, eastClockTime ω x 0 ≠ t := by
    rw [ae_iff]; simpa using hnull
  have hEq : {ω : EastSample V | t ≤ eastClockTime ω x 0} =ᵐ[eastGraphicalMeasure V p]
      {ω : EastSample V | t < eastClockTime ω x 0} := by
    filter_upwards [hae] with ω hω
    exact ⟨fun h ↦ lt_of_le_of_ne h hω.symm, le_of_lt⟩
  rw [measureReal_congr hEq, eastGraphicalMeasure_real_first_clock_gt p x ht]

/-- Almost every sample stream under `eastClockStreamMeasure` has strictly positive gaps. -/
theorem ae_pos_eastClockGap : ∀ᵐ w ∂eastClockStreamMeasure, ∀ n : ℕ, 0 < w n :=
  ae_all_iff.mpr fun n ↦ ae_pos_of_hasLaw_expMeasure (hasLaw_eval_eastClockStreamMeasure n)

/-- On a countable site type `V`, almost surely every clock arrival sequence is strictly
increasing. -/
theorem ae_strictMono_eastClockTime [Countable V] (p : unitInterval) :
    ∀ᵐ ω ∂eastGraphicalMeasure V p, ∀ x : V, StrictMono (eastClockTime ω x) :=
  ae_all_iff.mpr fun x ↦
    ((measurePreserving_clock_eval p x).quasiMeasurePreserving.ae ae_pos_eastClockGap).mono
      fun ω hω ↦ strictMono_nat_of_lt_succ fun n ↦ by
        rw [eastClockTime_succ]; linarith [hω (n + 1), le_max_left (ω.1 x (n + 1)) 0]

/-- On a countable site type `V`, almost surely every clock arrival sequence is unbounded above. -/
theorem ae_unbounded_eastClockTime [Countable V] (p : unitInterval) :
    ∀ᵐ ω ∂eastGraphicalMeasure V p, ∀ (x : V) (t : ℝ), ∃ n : ℕ, t < eastClockTime ω x n := by
  refine ae_all_iff.mpr fun x ↦ ?_
  have htend := ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_streamGap hasLaw_streamGap
  filter_upwards [(measurePreserving_clock_eval p x).quasiMeasurePreserving.ae htend] with ω hω t
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hω (Real.toNNReal (max t 0) + 1)).exists_forall_of_atTop
  have hcoe : ((Real.toNNReal (max t 0) + 1 : ℝ≥0) : ℝ) ≤ eastClockTime ω x N := by
    rw [eastClockTime_def, ← coe_arrival_streamGap N (ω.1 x)]
    exact_mod_cast hN (N + 1) (Nat.le_succ N)
  have hmax : max t 0 + 1 ≤ eastClockTime ω x N := by
    simpa [NNReal.coe_add, Real.coe_toNNReal (max t 0) (le_max_right t 0)] using hcoe
  exact ⟨N, by linarith [le_max_left t 0]⟩

private theorem ae_ne_clock_eval {x y : V} (hxy : x ≠ y) (m n : ℕ) :
    ∀ᵐ c ∂eastClockMeasure V, (∑ k ∈ Finset.range (m + 1), max (c x k) 0) ≠
      (∑ k ∈ Finset.range (n + 1), max (c y k) 0) := by
  let f (r : ℕ) (w : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (r + 1), max (w k) 0
  have hf (r : ℕ) : Measurable (f r) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).max measurable_const
  let S : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {q | f m q.1 = f n q.2}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun ((hf m).comp measurable_fst) ((hf n).comp measurable_snd)
  rw [ae_iff, show {c : V → ℕ → ℝ | ¬ f m (c x) ≠ f n (c y)} =
      (fun c : V → ℕ → ℝ ↦ (c x, c y)) ⁻¹' S from by ext; simp [S],
    ← Measure.map_apply ((measurable_pi_apply x).prodMk (measurable_pi_apply y)) hS,
    eastClockMeasure_def, Measure.infinitePi_map_eval_prod hxy, Measure.prod_apply hS]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mpr (ae_of_all _ fun w₁ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [show Prod.mk w₁ ⁻¹' S = {w₂ | f n w₂ = f m w₁} from by ext; simp [S, eq_comm]]
  exact eastClockStreamMeasure_arrival_eq_zero n (f m w₁)

/-- On a countable site type `V`, almost surely no two distinct clock rings `(x, m) ≠ (y, n)` occur
at the same time. -/
theorem ae_distinct_eastClockTime [Countable V] (p : unitInterval) :
    ∀ᵐ ω ∂eastGraphicalMeasure V p,
      ∀ (x y : V) (m n : ℕ), (x ≠ y ∨ m ≠ n) → eastClockTime ω x m ≠ eastClockTime ω y n := by
  have hmp : MeasurePreserving (Prod.fst : EastSample V → V → ℕ → ℝ)
      (eastGraphicalMeasure V p) (eastClockMeasure V) :=
    ⟨measurable_fst, eastGraphicalMeasure_fst V p⟩
  have hpair : ∀ᵐ ω ∂eastGraphicalMeasure V p,
      ∀ (x y : V) (m n : ℕ), x ≠ y → eastClockTime ω x m ≠ eastClockTime ω y n :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ by
      by_cases hxy : x = y
      · exact ae_of_all _ fun _ hne ↦ absurd hxy hne
      · exact (hmp.quasiMeasurePreserving.ae (ae_ne_clock_eval hxy m n)).mono fun _ hω _ ↦ hω
  filter_upwards [ae_strictMono_eastClockTime p, hpair] with ω hmono hne x y m n h
  rcases h with hxy | hmn
  · exact hne x y m n hxy
  · by_cases hxy : x = y
    · subst hxy; exact (hmono x).injective.ne hmn
    · exact hne x y m n hxy

/-- Non-degeneracy predicate on Poisson clock streams: strictly positive gaps, unbounded arrival
times at every site, and pairwise distinct clock ring times across all `(x, n)`. -/
def IsGoodClockConfig (ω : EastSample V) : Prop :=
  (∀ x n, 0 < ω.1 x n) ∧ (∀ x t, ∃ n, t < eastClockTime ω x n) ∧
  (∀ x y m n, (x ≠ y ∨ m ≠ n) → eastClockTime ω x m ≠ eastClockTime ω y n)

theorem isGoodClockConfig_def (ω : EastSample V) :
    IsGoodClockConfig ω =
      ((∀ x n, 0 < ω.1 x n) ∧ (∀ x t, ∃ n, t < eastClockTime ω x n) ∧
       (∀ x y m n, (x ≠ y ∨ m ≠ n) → eastClockTime ω x m ≠ eastClockTime ω y n)) := rfl

/-- Every raw inter-arrival gap in a good clock configuration is strictly positive. -/
theorem IsGoodClockConfig.pos {ω : EastSample V} (h : IsGoodClockConfig ω) (x : V) (n : ℕ) :
    0 < ω.1 x n := h.1 x n

/-- Arrival times at each site are strictly increasing in a good clock configuration. -/
theorem IsGoodClockConfig.strictMono {ω : EastSample V} (h : IsGoodClockConfig ω) (x : V) :
    StrictMono (eastClockTime ω x) := strictMono_nat_of_lt_succ fun n ↦ by
  rw [eastClockTime_succ]; linarith [h.1 x (n + 1), le_max_left (ω.1 x (n + 1)) 0]

/-- Every clock arrival time is strictly positive in a good clock configuration. -/
theorem IsGoodClockConfig.clockTime_pos {ω : EastSample V} (h : IsGoodClockConfig ω)
    (x : V) (n : ℕ) : 0 < eastClockTime ω x n :=
  lt_of_lt_of_le (by rw [eastClockTime_zero]; exact lt_of_lt_of_le (h.1 x 0) (le_max_left _ _))
    (monotone_eastClockTime ω x (Nat.zero_le n))

/-- Arrival times at each site are unbounded above in a good clock configuration. -/
theorem IsGoodClockConfig.unbounded {ω : EastSample V} (h : IsGoodClockConfig ω) (x : V) (t : ℝ) :
    ∃ n : ℕ, t < eastClockTime ω x n := h.2.1 x t

/-- Distinct clock rings occur at distinct times in a good clock configuration. -/
theorem IsGoodClockConfig.distinct {ω : EastSample V} (h : IsGoodClockConfig ω)
    {x y : V} {m n : ℕ} (hne : x ≠ y ∨ m ≠ n) : eastClockTime ω x m ≠ eastClockTime ω y n :=
  h.2.2 x y m n hne

/-- On a countable site type `V`, `IsGoodClockConfig ω` holds almost surely. -/
theorem ae_isGoodClockConfig [Countable V] (p : unitInterval) :
    ∀ᵐ ω ∂eastGraphicalMeasure V p, IsGoodClockConfig ω :=
  ((ae_all_iff.mpr fun x ↦ (measurePreserving_clock_eval p x).quasiMeasurePreserving.ae
    ae_pos_eastClockGap).and ((ae_unbounded_eastClockTime p).and (ae_distinct_eastClockTime p)))

end ClockTimesAndStreamLaws

/-! ### Swart causal clock-ring chains and exponential percolation bound -/

section SwartChains

variable {d : ℕ}

/-- Backward causal clock-ring chain of length `k` terminating at `(x, t)` in `Fin d → ℤ`. -/
def HasEastClockChain (ω : EastSample (Fin d → ℤ)) : (Fin d → ℤ) → ℝ → ℕ → Prop
  | _, _, 0 => True
  | x, t, k + 1 => ∃ n : ℕ, 0 < eastClockTime ω x n ∧ eastClockTime ω x n ≤ t ∧
      ∃ y ∈ eastPredecessors x, HasEastClockChain ω y (eastClockTime ω x n) k

@[simp] theorem hasEastClockChain_zero (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) :
    HasEastClockChain ω x t 0 := trivial

@[simp, grind =] theorem hasEastClockChain_succ_iff (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ)
    (t : ℝ) (k : ℕ) :
    HasEastClockChain ω x t (k + 1) ↔
      ∃ n : ℕ, 0 < eastClockTime ω x n ∧ eastClockTime ω x n ≤ t ∧
        ∃ y ∈ eastPredecessors x, HasEastClockChain ω y (eastClockTime ω x n) k := Iff.rfl

/-- `HasEastClockChain` is monotone in the horizon time `t`. -/
theorem hasEastClockChain_mono_time {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ}
    {s t : ℝ} (hst : s ≤ t) : ∀ {k : ℕ}, HasEastClockChain ω x s k → HasEastClockChain ω x t k
  | 0, _ => trivial
  | _ + 1, ⟨n, hp, hl, y, hy, hr⟩ => ⟨n, hp, hl.trans hst, y, hy, hr⟩

/-- `HasEastClockChain` is antitone in the chain length `k`. -/
theorem hasEastClockChain_antitone_len {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ}
    {t : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasEastClockChain ω x t k₂) :
    HasEastClockChain ω x t k₁ := by
  induction k₁ generalizing x t k₂ with
  | zero => trivial
  | succ k₁ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    rcases h with ⟨n, hp, hl, y, hy, hr⟩
    exact ⟨n, hp, hl, y, hy, ih (Nat.le_of_succ_le_succ hk) hr⟩

/-- Backward causal clock-ring chain along a fixed list of sites `w` by time `t`. -/
def HasEastWalkChain (ω : EastSample (Fin d → ℤ)) : List (Fin d → ℤ) → ℝ → Prop
  | [], _ => True
  | x :: rest, t => ∃ n : ℕ, 0 < eastClockTime ω x n ∧ eastClockTime ω x n ≤ t ∧
      HasEastWalkChain ω rest (eastClockTime ω x n)

@[simp] theorem hasEastWalkChain_nil (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    HasEastWalkChain ω [] t := trivial

@[simp, grind =] theorem hasEastWalkChain_cons_iff (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ)
    (rest : List (Fin d → ℤ)) (t : ℝ) :
    HasEastWalkChain ω (x :: rest) t ↔
      ∃ n : ℕ, 0 < eastClockTime ω x n ∧ eastClockTime ω x n ≤ t ∧
        HasEastWalkChain ω rest (eastClockTime ω x n) := Iff.rfl

/-- `HasEastWalkChain` is monotone in the horizon time `t`. -/
theorem hasEastWalkChain_mono_time {ω : EastSample (Fin d → ℤ)} {s t : ℝ} (hst : s ≤ t) :
    ∀ {w : List (Fin d → ℤ)}, HasEastWalkChain ω w s → HasEastWalkChain ω w t
  | [], _ => trivial
  | _ :: _, ⟨n, hp, hl, hr⟩ => ⟨n, hp, hl.trans hst, hr⟩

private theorem measurableSet_hasEastWalkChain_fun :
    ∀ (w : List (Fin d → ℤ)) {ft : EastSample (Fin d → ℤ) → ℝ},
      Measurable ft → MeasurableSet {ω | HasEastWalkChain ω w (ft ω)}
  | [], _, _ => by simp
  | x :: rest, ft, hft => by
    rw [show {ω : EastSample (Fin d → ℤ) | HasEastWalkChain ω (x :: rest) (ft ω)} =
        ⋃ n : ℕ, {ω | 0 < eastClockTime ω x n} ∩ {ω | eastClockTime ω x n ≤ ft ω} ∩
          {ω | HasEastWalkChain ω rest (eastClockTime ω x n)} from by
        ext ω; simp [HasEastWalkChain, and_assoc]]
    exact MeasurableSet.iUnion fun n ↦
      ((measurableSet_lt measurable_const (measurable_eastClockTime x n)).inter
        (measurableSet_le (measurable_eastClockTime x n) hft)).inter
      (measurableSet_hasEastWalkChain_fun rest (measurable_eastClockTime x n))

/-- The fixed-walk causal chain event `{ω | HasEastWalkChain ω w t}` is measurable. -/
theorem measurableSet_hasEastWalkChain (w : List (Fin d → ℤ)) (t : ℝ) :
    MeasurableSet {ω : EastSample (Fin d → ℤ) | HasEastWalkChain ω w t} :=
  measurableSet_hasEastWalkChain_fun w measurable_const

/-- Oriented predecessor walk of length `k` from `x` along directions `dir : Fin k → Fin d`. -/
def eastWalkOfDirs (x : Fin d → ℤ) : ∀ {k : ℕ}, (Fin k → Fin d) → List (Fin d → ℤ)
  | 0, _ => []
  | _ + 1, dir => x :: eastWalkOfDirs (x - eastBasisVec (dir 0)) (dir ∘ Fin.succ)

@[simp, grind =] theorem eastWalkOfDirs_zero (x : Fin d → ℤ) (dir : Fin 0 → Fin d) :
    eastWalkOfDirs x dir = [] := rfl

@[simp, grind =] theorem eastWalkOfDirs_succ (x : Fin d → ℤ) {k : ℕ} (dir : Fin (k + 1) → Fin d) :
    eastWalkOfDirs x dir = x :: eastWalkOfDirs (x - eastBasisVec (dir 0)) (dir ∘ Fin.succ) := rfl

@[simp, grind =] theorem eastWalkOfDirs_length (x : Fin d → ℤ) :
    ∀ {k : ℕ} (dir : Fin k → Fin d), (eastWalkOfDirs x dir).length = k
  | 0, _ => rfl
  | _ + 1, dir => by simp [eastWalkOfDirs_length]

/-- Every walk `eastWalkOfDirs x dir` is an oriented predecessor walk. -/
theorem isEastOrientedWalk_eastWalkOfDirs :
    ∀ {k : ℕ} (x : Fin d → ℤ) (dir : Fin k → Fin d), IsEastOrientedWalk (eastWalkOfDirs x dir)
  | 0, _, _ => fun _ hj ↦ by simp at hj
  | 1, _, _ => fun _ hj ↦ by simp at hj
  | _ + 2, x, dir => fun j hj ↦ by
    cases j with
    | zero => simp
    | succ j =>
      simpa using isEastOrientedWalk_eastWalkOfDirs (x - eastBasisVec (dir 0)) (dir ∘ Fin.succ) j
        (by simpa [eastWalkOfDirs_length] using hj)

/-- Every walk `eastWalkOfDirs x dir` visits pairwise distinct sites (`Nodup`). -/
theorem nodup_eastWalkOfDirs (x : Fin d → ℤ) {k : ℕ} (dir : Fin k → Fin d) :
    (eastWalkOfDirs x dir).Nodup := (isEastOrientedWalk_eastWalkOfDirs x dir).nodup

/-- A backward causal chain of length `k` from `(x, t)` exists iff it exists along
`eastWalkOfDirs x dir` for some direction sequence `dir : Fin k → Fin d`. -/
theorem hasEastClockChain_iff_exists_walk (ω : EastSample (Fin d → ℤ)) :
    ∀ (k : ℕ) (x : Fin d → ℤ) (t : ℝ),
      HasEastClockChain ω x t k ↔
        ∃ dir : Fin k → Fin d, HasEastWalkChain ω (eastWalkOfDirs x dir) t
  | 0, _, _ => ⟨fun _ ↦ ⟨Fin.elim0, trivial⟩, fun _ ↦ trivial⟩
  | k + 1, x, t => ⟨fun ⟨n, hpos, hle, y, hy, hrest⟩ ↦ by
      rcases mem_eastPredecessors_iff.mp hy with ⟨i, rfl⟩
      rcases (hasEastClockChain_iff_exists_walk ω k _ _).mp hrest with ⟨restDir, hwalk⟩
      exact ⟨Fin.cons i restDir, n, hpos, hle, by
        simpa [eastWalkOfDirs_succ, Function.comp_def] using hwalk⟩,
    fun ⟨dir, n, hpos, hle, hwalk⟩ ↦ ⟨n, hpos, hle, x - eastBasisVec (dir 0),
      sub_eastBasisVec_mem_eastPredecessors x (dir 0),
      (hasEastClockChain_iff_exists_walk ω k _ _).mpr ⟨dir ∘ Fin.succ, hwalk⟩⟩⟩

/-- The causal clock-ring chain event `{ω | HasEastClockChain ω x t k}` is measurable. -/
theorem measurableSet_hasEastClockChain (x : Fin d → ℤ) (t : ℝ) (k : ℕ) :
    MeasurableSet {ω : EastSample (Fin d → ℤ) | HasEastClockChain ω x t k} := by
  rw [show {ω : EastSample (Fin d → ℤ) | HasEastClockChain ω x t k} =
      ⋃ dir : Fin k → Fin d, {ω | HasEastWalkChain ω (eastWalkOfDirs x dir) t} from by
      ext ω; simp [hasEastClockChain_iff_exists_walk]]
  exact MeasurableSet.iUnion fun dir ↦ measurableSet_hasEastWalkChain (eastWalkOfDirs x dir) t

private def eastClockNext (u : ℕ → ℝ) (s : ℝ≥0) : ℝ≥0 := s + renewalExcess streamGap s u

private theorem measurable_renewalCountNat_joint :
    Measurable fun p : (ℕ → ℝ) × ℝ≥0 ↦ renewalCountNat streamGap p.2 p.1 := by
  let E : Set (ℕ → ℝ) := {u | Tendsto (fun n ↦ arrival streamGap n u) atTop atTop}
  have hE : MeasurableSet E := measurableSet_tendsto atTop (measurable_arrival measurable_streamGap)
  have hslice (k : ℕ) : MeasurableSet ((E ×ˢ Set.univ) ∩
      ({p : (ℕ → ℝ) × ℝ≥0 | arrival streamGap k p.1 ≤ p.2} ∩
        {p | p.2 < arrival streamGap (k + 1) p.1})) :=
    (hE.prod MeasurableSet.univ).inter
      ((measurableSet_le ((measurable_arrival measurable_streamGap k).comp measurable_fst)
        measurable_snd).inter (measurableSet_lt measurable_snd
          ((measurable_arrival measurable_streamGap (k + 1)).comp measurable_fst)))
  refine measurable_to_countable' fun k ↦ by
    cases k with
    | zero =>
      convert (hE.compl.prod MeasurableSet.univ).union (hslice 0) using 1
      ext ⟨u, s⟩; by_cases hu : Tendsto (fun n ↦ arrival streamGap n u) atTop atTop <;>
        simp [hu, renewalCountNat_eq_iff, E]
    | succ k =>
      convert hslice (k + 1) using 1
      ext ⟨u, s⟩; by_cases hu : Tendsto (fun n ↦ arrival streamGap n u) atTop atTop <;>
        simp [hu, renewalCountNat_eq_iff, E]

private theorem measurable_eastClockNext :
    Measurable fun p : (ℕ → ℝ) × ℝ≥0 ↦ eastClockNext p.1 p.2 := by
  have hnext : Measurable fun p : (ℕ → ℝ) × ℝ≥0 ↦
      arrival streamGap (renewalCountNat streamGap p.2 p.1 + 1) p.1 := fun B hB ↦ by
    convert MeasurableSet.iUnion fun k : ℕ ↦
      (measurable_renewalCountNat_joint (measurableSet_singleton k)).inter
        (((measurable_arrival measurable_streamGap (k + 1)).comp measurable_fst) hB) using 1
    ext ⟨u, s⟩; simp
  rw [show (fun p : (ℕ → ℝ) × ℝ≥0 ↦ eastClockNext p.1 p.2) =
      fun p ↦ p.2 + (arrival streamGap (renewalCountNat streamGap p.2 p.1 + 1) p.1 - p.2) from
      funext fun p ↦ congrArg (p.2 + ·) (renewalExcess_def streamGap p.2 p.1)]
  exact measurable_snd.add (hnext.sub measurable_snd)

private theorem lintegral_exp_neg_eastClockNext {lam : ℝ} (hlam : 0 < lam) (s : ℝ≥0) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (-lam * (eastClockNext u s : ℝ))) ∂eastClockStreamMeasure =
      ENNReal.ofReal (Real.exp (-lam * (s : ℝ))) * ENNReal.ofReal (1 / (1 + lam)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hlaw : HasLaw (fun u ↦ (renewalExcess streamGap s u : ℝ)) (expMeasure 1)
      eastClockStreamMeasure := by
    simpa only [NNReal.coe_one] using
      hasLaw_renewalExcess_expMeasure measurable_streamGap iIndepFun_streamGap hasLaw_streamGap s
  simp_rw [show ∀ u, ENNReal.ofReal (Real.exp (-lam * (eastClockNext u s : ℝ))) =
      ENNReal.ofReal (Real.exp (-lam * (s : ℝ))) *
        ENNReal.ofReal (Real.exp (-lam * (renewalExcess streamGap s u : ℝ))) from fun u ↦ by
      simp only [eastClockNext, NNReal.coe_add, mul_add, Real.exp_add]
      exact ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (((measurable_renewalExcess measurable_streamGap s).coe_nnreal_real
    |>.const_mul (-lam)).exp).ennreal_ofReal]; congr 1
  have hm_x : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * x)) :=
    ((measurable_id.const_mul (-lam)).exp).ennreal_ofReal
  rw [hlaw.lintegral_comp hm_x.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    show ∫ x : ℝ, Real.exp (-lam * x) ∂expMeasure 1 = mgf id (expMeasure 1) (-lam) from rfl,
    mgf_id_expMeasure one_pos (by linarith : -lam < 1)]
  congr 1; ring

private def eastWalkMinTime {V : Type*} (c : V → ℕ → ℝ) : List V → ℝ≥0
  | [] => 0
  | x :: rest => eastClockNext (c x) (eastWalkMinTime c rest)

private theorem measurable_eastWalkMinTime {V : Type*} :
    ∀ w : List V, Measurable fun c : V → ℕ → ℝ ↦ eastWalkMinTime c w
  | [] => measurable_const
  | x :: rest => measurable_eastClockNext.comp
      ((measurable_pi_apply x).prodMk (measurable_eastWalkMinTime rest))

private theorem eastWalkMinTime_congr_compl {V : Type*} (x : V) :
    ∀ (rest : List V) (hx : x ∉ rest) (c : V → ℕ → ℝ),
      eastWalkMinTime c rest = eastWalkMinTime (({x}ᶜ : Set V).domRestrict c)
        (rest.pmap (fun y hy ↦ ⟨y, hy⟩) (fun _ hy hEq ↦ hx (hEq ▸ hy)))
  | [], _, _ => rfl
  | y :: rest', hx, c => by
    simp only [eastWalkMinTime, List.pmap, Set.domRestrict_apply]; congr 1
    exact eastWalkMinTime_congr_compl x rest' (fun h ↦ hx (List.mem_cons_of_mem y h)) c

private theorem lintegral_exp_neg_eastWalkMinTime {V : Type*} {lam : ℝ} (hlam : 0 < lam) :
    ∀ (w : List V), w.Nodup →
      ∫⁻ c, ENNReal.ofReal (Real.exp (-lam * (eastWalkMinTime c w : ℝ))) ∂eastClockMeasure V =
        ENNReal.ofReal ((1 / (1 + lam)) ^ w.length)
  | [], _ => by simp [eastWalkMinTime]
  | x :: rest, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hx, hrest⟩
    let rest' : List ↥({x}ᶜ : Set V) :=
      rest.pmap (fun y hy ↦ ⟨y, hy⟩) (fun _ hy hEq ↦ hx (hEq ▸ hy))
    have hind : IndepFun (fun c : V → ℕ → ℝ ↦ eastWalkMinTime c rest) (fun c ↦ c x)
        (eastClockMeasure V) := by
      rw [show (fun c : V → ℕ → ℝ ↦ eastWalkMinTime c rest) =
          (fun c' : ↥({x}ᶜ : Set V) → ℕ → ℝ ↦ eastWalkMinTime c' rest') ∘
            ({x}ᶜ : Set V).domRestrict from funext fun c ↦ eastWalkMinTime_congr_compl x rest hx c]
      exact (indepFun_domRestrict_infinitePi (fun _ : V ↦ eastClockStreamMeasure)
        disjoint_compl_left).comp (measurable_eastWalkMinTime rest')
        (measurable_pi_apply (⟨x, rfl⟩ : ↥({x} : Set V)))
    let μ_r : Measure ℝ≥0 := (eastClockMeasure V).map (fun c ↦ eastWalkMinTime c rest)
    have hpair : (eastClockMeasure V).map (fun c ↦ (eastWalkMinTime c rest, c x)) =
        μ_r.prod eastClockStreamMeasure := by
      rw [hind.map_prod_eq_prod_map_map (measurable_eastWalkMinTime rest).aemeasurable
        (measurable_pi_apply x).aemeasurable, eastClockMeasure_map_eval]
    have hf_m : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦
        ENNReal.ofReal (Real.exp (-lam * (eastClockNext p.2 p.1 : ℝ))) :=
      (((measurable_eastClockNext.comp
        (measurable_snd.prodMk measurable_fst)).coe_nnreal_real.const_mul
        (-lam)).exp).ennreal_ofReal
    have hg_m : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-lam * (s : ℝ))) :=
      ((measurable_coe_nnreal_real.const_mul (-lam)).exp).ennreal_ofReal
    calc ∫⁻ c, ENNReal.ofReal (Real.exp (-lam * (eastWalkMinTime c (x :: rest) : ℝ)))
            ∂eastClockMeasure V
        = ∫⁻ p, ENNReal.ofReal (Real.exp (-lam * (eastClockNext p.2 p.1 : ℝ)))
            ∂(μ_r.prod eastClockStreamMeasure) := by
          rw [← hpair, lintegral_map hf_m
            ((measurable_eastWalkMinTime rest).prodMk (measurable_pi_apply x))]; rfl
      _ = ENNReal.ofReal ((1 / (1 + lam)) ^ (x :: rest).length) := by
          rw [lintegral_prod _ hf_m.aemeasurable]; simp_rw [lintegral_exp_neg_eastClockNext hlam]
          rw [lintegral_mul_const _ hg_m, lintegral_map hg_m (measurable_eastWalkMinTime rest),
            lintegral_exp_neg_eastWalkMinTime hlam rest hrest,
            ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
          simp only [List.length_cons, pow_succ]

private theorem tendsto_arrival_of_good {V : Type*} {ω : EastSample V} (h : IsGoodClockConfig ω)
    (x : V) : Tendsto (fun n ↦ arrival streamGap n (ω.1 x)) atTop atTop := by
  refine tendsto_atTop.mpr fun r ↦ ?_
  obtain ⟨N, hN⟩ := h.unbounded x (r : ℝ)
  refine eventually_atTop.mpr ⟨N + 1, fun m hm ↦ le_trans ?_ (monotone_arrival _ _ hm)⟩
  exact_mod_cast (by rw [coe_arrival_streamGap]; exact hN.le :
    (r : ℝ) ≤ (arrival streamGap (N + 1) (ω.1 x) : ℝ))

private theorem eastWalkMinTime_eq_zero_or_clockTime {V : Type*} {ω : EastSample V}
    (h : IsGoodClockConfig ω) :
    ∀ w : List V, (w = [] ∧ eastWalkMinTime ω.1 w = 0) ∨
      ∃ y ∈ w, ∃ n : ℕ, (eastWalkMinTime ω.1 w : ℝ) = eastClockTime ω y n
  | [] => Or.inl ⟨rfl, rfl⟩
  | x :: rest => Or.inr ⟨x, List.mem_cons_self,
      renewalCountNat streamGap (eastWalkMinTime ω.1 rest) (ω.1 x), by
        simp only [eastWalkMinTime, eastClockNext, add_renewalExcess (tendsto_arrival_of_good h x),
          coe_arrival_streamGap, eastClockTime_def]⟩

private theorem eastWalkMinTime_le_of_hasEastWalkChain {ω : EastSample (Fin d → ℤ)}
    (hgood : IsGoodClockConfig ω) :
    ∀ {w : List (Fin d → ℤ)}, w.Nodup → ∀ {t : ℝ}, 0 ≤ t → HasEastWalkChain ω w t →
      (eastWalkMinTime ω.1 w : ℝ) ≤ t
  | [], _, _, ht, _ => by simpa [eastWalkMinTime] using ht
  | x :: rest, hnodup, _, _, ⟨n, hpos, hle, hchain_rest⟩ => by
    rcases List.nodup_cons.mp hnodup with ⟨hx, hrest⟩
    have hprev_le := eastWalkMinTime_le_of_hasEastWalkChain hgood hrest
      (eastClockTime_nonneg ω x n) hchain_rest
    have hprev_lt : (eastWalkMinTime ω.1 rest : ℝ) < eastClockTime ω x n := by
      rcases eastWalkMinTime_eq_zero_or_clockTime hgood rest with ⟨_, h0⟩ | ⟨y, hy, m, hym⟩
      · simpa [h0] using hpos
      · exact lt_of_le_of_ne hprev_le (hym ▸ hgood.distinct (Or.inl fun heq ↦ hx (heq ▸ hy)))
    have htend := tendsto_arrival_of_good hgood x
    have hlt_nn : eastWalkMinTime ω.1 rest < arrival streamGap (n + 1) (ω.1 x) := by
      exact_mod_cast (by rwa [coe_arrival_streamGap] :
        (eastWalkMinTime ω.1 rest : ℝ) < (arrival streamGap (n + 1) (ω.1 x) : ℝ))
    have hcnt : renewalCountNat streamGap (eastWalkMinTime ω.1 rest) (ω.1 x) < n + 1 :=
      lt_of_not_ge fun hge ↦ hlt_nn.not_ge ((le_renewalCountNat_iff htend).mp hge)
    have hstep : eastWalkMinTime ω.1 (x :: rest) ≤ arrival streamGap (n + 1) (ω.1 x) := by
      simp only [eastWalkMinTime, eastClockNext, add_renewalExcess htend]
      exact monotone_arrival streamGap (ω.1 x) hcnt
    exact le_trans (by
      rw [eastClockTime_def, ← coe_arrival_streamGap n (ω.1 x)]; exact_mod_cast hstep) hle

/-- **Laplace–Chernoff upper bound on a fixed distinct-vertex walk**: for any `w.Nodup`, horizon
`t ≥ 0`, and `lam > 0`, `P(HasEastWalkChain ω w t) ≤ exp(lam * t) * (1 / (1 + lam)) ^ w.length`. -/
theorem eastGraphicalMeasure_hasEastWalkChain_le (p : unitInterval) {w : List (Fin d → ℤ)}
    (hw : w.Nodup) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) :
    eastGraphicalMeasure (Fin d → ℤ) p {ω | HasEastWalkChain ω w t} ≤
      ENNReal.ofReal (Real.exp (lam * t) * (1 / (1 + lam)) ^ w.length) := by
  let P := eastGraphicalMeasure (Fin d → ℤ) p
  let g (c : (Fin d → ℤ) → ℕ → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-lam * (eastWalkMinTime c w : ℝ)))
  have hg : Measurable g :=
    (((measurable_eastWalkMinTime w).coe_nnreal_real.const_mul (-lam)).exp).ennreal_ofReal
  have hsub : {ω : EastSample (Fin d → ℤ) | HasEastWalkChain ω w t} ≤ᵐ[P]
      {ω | ENNReal.ofReal (Real.exp (-lam * t)) ≤ g ω.1} :=
    (ae_isGoodClockConfig p).mono fun ω hgood hchain ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr
        (by nlinarith [eastWalkMinTime_le_of_hasEastWalkChain hgood hw ht hchain]))
  have hle1 : ENNReal.ofReal (Real.exp (-lam * t)) * P {ω | HasEastWalkChain ω w t} ≤
      ENNReal.ofReal ((1 / (1 + lam)) ^ w.length) := by
    refine (mul_le_mul_right (measure_mono_ae hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ (hg.comp measurable_fst).aemeasurable _).trans_eq ?_)
    dsimp only [Function.comp_apply]
    rw [← lintegral_map hg measurable_fst, eastGraphicalMeasure_fst,
      lintegral_exp_neg_eastWalkMinTime hlam w hw]
  calc P {ω | HasEastWalkChain ω w t}
      = ENNReal.ofReal (Real.exp (lam * t)) *
          (ENNReal.ofReal (Real.exp (-lam * t)) * P {ω | HasEastWalkChain ω w t}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; simp
    _ ≤ ENNReal.ofReal (Real.exp (lam * t)) * ENNReal.ofReal ((1 / (1 + lam)) ^ w.length) :=
        mul_le_mul_right hle1 _
    _ = ENNReal.ofReal (Real.exp (lam * t) * (1 / (1 + lam)) ^ w.length) :=
        (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm

/-- **Swart's exponential percolation bound** for backward causal clock-ring chains of length `k`
on `Fin d → ℤ` (valid for all `d : ℕ`, including `d = 0`). -/
theorem eastGraphicalMeasure_hasEastClockChain_le (p : unitInterval) (x : Fin d → ℤ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    eastGraphicalMeasure (Fin d → ℤ) p {ω | HasEastClockChain ω x t k} ≤
      ENNReal.ofReal (Real.exp ((2 * (d : ℝ) + 1) * t) * ((d : ℝ) / (2 * (d : ℝ) + 2)) ^ k) := by
  let lam : ℝ := 2 * (d : ℝ) + 1
  rw [show {ω : EastSample (Fin d → ℤ) | HasEastClockChain ω x t k} =
      ⋃ dir : Fin k → Fin d, {ω | HasEastWalkChain ω (eastWalkOfDirs x dir) t} from by
      ext ω; simp [hasEastClockChain_iff_exists_walk]]
  calc eastGraphicalMeasure (Fin d → ℤ) p (⋃ dir : Fin k → Fin d, _)
      ≤ ∑ dir : Fin k → Fin d,
          eastGraphicalMeasure (Fin d → ℤ) p {ω | HasEastWalkChain ω (eastWalkOfDirs x dir) t} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _dir : Fin k → Fin d, ENNReal.ofReal (Real.exp (lam * t) * (1 / (1 + lam)) ^ k) :=
        Finset.sum_le_sum fun dir _ ↦ by
          simpa [eastWalkOfDirs_length] using eastGraphicalMeasure_hasEastWalkChain_le p
            (nodup_eastWalkOfDirs x dir) ht (by positivity : 0 < lam)
    _ = ((Fintype.card (Fin k → Fin d) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (lam * t) * (1 / (1 + lam)) ^ k) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (Real.exp ((2 * (d : ℝ) + 1) * t) * ((d : ℝ) / (2 * (d : ℝ) + 2)) ^ k) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; simp only [Nat.cast_pow, lam, div_eq_mul_inv]
        rw [show 1 + (2 * (d : ℝ) + 1) = 2 * (d : ℝ) + 2 from by ring]; ring

/-- Almost surely under `eastGraphicalMeasure (Fin d → ℤ) p`, every site `x` and horizon `t : ℝ`
admit a finite upper bound `K : ℕ` on backward causal clock-ring chain lengths. -/
theorem ae_eventually_not_hasEastClockChain (p : unitInterval) :
    ∀ᵐ ω ∂eastGraphicalMeasure (Fin d → ℤ) p,
      ∀ (x : Fin d → ℤ) (t : ℝ), ∃ K : ℕ, ¬ HasEastClockChain ω x t K := by
  have hint : ∀ᵐ ω ∂eastGraphicalMeasure (Fin d → ℤ) p,
      ∀ (x : Fin d → ℤ) (m : ℕ), ∃ K : ℕ, ¬ HasEastClockChain ω x (m : ℝ) K :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun m ↦ by
      rw [ae_iff]
      let c : ℝ := Real.exp ((2 * (d : ℝ) + 1) * (m : ℝ))
      let r : ℝ := (d : ℝ) / (2 * (d : ℝ) + 2)
      have hle (K : ℕ) : eastGraphicalMeasure (Fin d → ℤ) p
          {ω | ¬ ∃ K : ℕ, ¬ HasEastClockChain ω x (m : ℝ) K} ≤ ENNReal.ofReal (c * r ^ K) :=
        (measure_mono fun ω hω ↦ by
          dsimp only [Set.mem_ofPred_eq] at hω; push Not at hω; exact hω K).trans
          (eastGraphicalMeasure_hasEastClockChain_le p x (Nat.cast_nonneg m) K)
      have hr_lt : r < 1 := by rw [div_lt_one (by positivity)]; linarith
      have htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (c * r ^ K)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun K : ℕ ↦ c * r ^ K) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).const_mul c
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le
  filter_upwards [hint] with ω hω x t
  obtain ⟨K, hK⟩ := hω x ⌈t⌉₊
  exact ⟨K, fun h ↦ hK (hasEastClockChain_mono_time (Nat.le_ceil t) h)⟩

/-- A Swart-good sample on `Fin d → ℤ` has non-degenerate Poisson clocks (`IsGoodClockConfig`) and
no infinite backward causal clock-ring chains at any site and finite time horizon. -/
def IsSwartGoodSample (ω : EastSample (Fin d → ℤ)) : Prop :=
  IsGoodClockConfig ω ∧ ∀ (x : Fin d → ℤ) (t : ℝ), ∃ K : ℕ, ¬ HasEastClockChain ω x t K

theorem isSwartGoodSample_def (ω : EastSample (Fin d → ℤ)) :
    IsSwartGoodSample ω = (IsGoodClockConfig ω ∧
      ∀ (x : Fin d → ℤ) (t : ℝ), ∃ K : ℕ, ¬ HasEastClockChain ω x t K) := rfl

/-- Almost every sample under `eastGraphicalMeasure (Fin d → ℤ) p` is Swart-good. -/
theorem ae_isSwartGoodSample (p : unitInterval) :
    ∀ᵐ ω ∂eastGraphicalMeasure (Fin d → ℤ) p, IsSwartGoodSample ω :=
  (ae_isGoodClockConfig p).and (ae_eventually_not_hasEastClockChain p)

private theorem eastPastBall_subset_of_mem_eastPredecessors {x y z : Fin d → ℤ} {K : ℕ}
    (hy : y ∈ eastPredecessors x) (hz : z ∈ eastPastBall y K) : z ∈ eastPastBall x (K + 1) := by
  rw [mem_eastPastBall_iff] at hz ⊢
  refine ⟨fun i ↦ (hz.1 i).trans (le_of_mem_eastPredecessors hy i), ?_⟩
  have hsum_y := sum_eq_sub_one_of_mem_eastPredecessors hy
  have : ∑ i : Fin d, (x i - z i) = (∑ i : Fin d, (y i - z i)) + 1 := by
    simp only [Finset.sum_sub_distrib]; linarith
  push_cast; linarith [hz.2]

/-- Locality of causal chains: `HasEastClockChain ω x t K` depends only on the arrival times in
`eastPastBall x K` occurring at or before time `t`. -/
theorem hasEastClockChain_congr_pastBall {ω₁ ω₂ : EastSample (Fin d → ℤ)} :
    ∀ {K : ℕ} {x : Fin d → ℤ} {t : ℝ},
      (∀ y ∈ eastPastBall x K, ∀ n : ℕ,
        (eastClockTime ω₁ y n ≤ t ∨ eastClockTime ω₂ y n ≤ t) →
        eastClockTime ω₁ y n = eastClockTime ω₂ y n) →
      (HasEastClockChain ω₁ x t K ↔ HasEastClockChain ω₂ x t K)
  | 0, _, _, _ => Iff.rfl
  | K + 1, x, t, h => by
    have hdir {α₁ α₂ : EastSample (Fin d → ℤ)}
        (h' : ∀ y ∈ eastPastBall x (K + 1), ∀ n : ℕ,
          (eastClockTime α₁ y n ≤ t ∨ eastClockTime α₂ y n ≤ t) →
          eastClockTime α₁ y n = eastClockTime α₂ y n) :
        HasEastClockChain α₁ x t (K + 1) → HasEastClockChain α₂ x t (K + 1) := by
      rintro ⟨n, hpos, hle, y, hy, hrest⟩
      have heq := h' x (self_mem_eastPastBall x (K + 1)) n (Or.inl hle)
      exact ⟨n, heq ▸ hpos, heq ▸ hle, y, hy, heq ▸
        (hasEastClockChain_congr_pastBall (K := K) (x := y) (t := eastClockTime α₁ x n)
          fun z hz m hzm ↦ h' z (eastPastBall_subset_of_mem_eastPredecessors hy hz) m
            (hzm.imp (·.trans hle) (·.trans hle))).mp hrest⟩
    exact ⟨hdir h, hdir fun y hy n hn ↦ (h y hy n hn.symm).symm⟩

/-- Clock-stream locality corollary: if `ω₁.1` and `ω₂.1` agree on `eastPastBall x K`, then
`HasEastClockChain ω₁ x t K ↔ HasEastClockChain ω₂ x t K`. -/
theorem hasEastClockChain_congr_clocks_pastBall {ω₁ ω₂ : EastSample (Fin d → ℤ)}
    {x : Fin d → ℤ} {t : ℝ} {K : ℕ} (h : ∀ y ∈ eastPastBall x K, ω₁.1 y = ω₂.1 y) :
    HasEastClockChain ω₁ x t K ↔ HasEastClockChain ω₂ x t K :=
  hasEastClockChain_congr_pastBall fun y hy n _ ↦ by simp [eastClockTime_def, h y hy]

end SwartChains

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsGoodClockConfig` on the nontrivial type `Fin 2`. -/
theorem exists_nontrivial_isGoodClockConfig :
    ∃ ω₁ ω₂ : EastSample (Fin 2), IsGoodClockConfig ω₁ ∧ ¬ IsGoodClockConfig ω₂ := by
  let c₁ : Fin 2 → ℕ → ℝ := fun i n ↦ if i = 0 then 1 else if n = 0 then 1 / 2 else 1
  let ω₁ : EastSample (Fin 2) := (c₁, fun _ _ ↦ false)
  let ω₂ : EastSample (Fin 2) := (fun _ _ ↦ 0, fun _ _ ↦ false)
  have ht0 (n : ℕ) : eastClockTime ω₁ 0 n = (n : ℝ) + 1 := by
    induction n with
    | zero => simp [ω₁, c₁]
    | succ n ih => rw [eastClockTime_succ, ih]; simp [ω₁, c₁]
  have ht1 (n : ℕ) : eastClockTime ω₁ 1 n = (n : ℝ) + 1 / 2 := by
    induction n with
    | zero => simp [ω₁, c₁]
    | succ n ih => rw [eastClockTime_succ, ih]; simp [ω₁, c₁]; ring
  have hne_half (m n : ℕ) : (m : ℝ) + 1 ≠ (n : ℝ) + 1 / 2 := fun heq ↦ by
    have : 2 * (m : ℤ) + 2 = 2 * (n : ℤ) + 1 := by
      exact_mod_cast (by linarith : (2 * (m : ℝ) + 2) = 2 * (n : ℝ) + 1)
    omega
  refine ⟨ω₁, ω₂, ⟨fun i n ↦ ?_, fun i t ↦ ?_, fun i j m n hne ↦ ?_⟩, fun h ↦ by
    have := h.pos 0 0; simp [ω₂] at this⟩
  · fin_cases i <;> by_cases hn : n = 0 <;> simp [ω₁, c₁, hn]
  · obtain ⟨N, hN⟩ := exists_nat_gt t; fin_cases i
    · exact ⟨N, by change t < eastClockTime ω₁ 0 N; rw [ht0]; linarith⟩
    · exact ⟨N, by change t < eastClockTime ω₁ 1 N; rw [ht1]; linarith⟩
  · fin_cases i <;> fin_cases j
    · have hmn := hne.resolve_left (by simp)
      change eastClockTime ω₁ 0 m ≠ eastClockTime ω₁ 0 n; rw [ht0, ht0]
      exact fun heq ↦ hmn (by exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ)))
    · change eastClockTime ω₁ 0 m ≠ eastClockTime ω₁ 1 n; rw [ht0, ht1]; exact hne_half m n
    · change eastClockTime ω₁ 1 m ≠ eastClockTime ω₁ 0 n; rw [ht1, ht0]; exact (hne_half n m).symm
    · have hmn := hne.resolve_left (by simp)
      change eastClockTime ω₁ 1 m ≠ eastClockTime ω₁ 1 n; rw [ht1, ht1]
      exact fun heq ↦ hmn (by exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ)))

/-- Positive and negative witnesses for `HasEastClockChain` on `Fin 1 → ℤ`. -/
theorem exists_nontrivial_hasEastClockChain :
    ∃ ω₁ ω₂ : EastSample (Fin 1 → ℤ),
      HasEastClockChain ω₁ 0 1 1 ∧ ¬ HasEastClockChain ω₂ 0 1 1 := by
  let ω₁ : EastSample (Fin 1 → ℤ) := (fun _ _ ↦ 1 / 2, fun _ _ ↦ false)
  let ω₂ : EastSample (Fin 1 → ℤ) := (fun _ _ ↦ 2, fun _ _ ↦ false)
  refine ⟨ω₁, ω₂, ⟨0, by norm_num [ω₁], by norm_num [ω₁], 0 - eastBasisVec (0 : Fin 1),
    sub_eastBasisVec_mem_eastPredecessors 0 0, trivial⟩, fun ⟨n, _, hle, _⟩ ↦ ?_⟩
  have h0 : eastClockTime ω₂ 0 0 = 2 := by norm_num [ω₂]
  linarith [h0 ▸ monotone_eastClockTime ω₂ 0 (Nat.zero_le n)]

/-- Positive, negative, and sharpness witnesses for `IsSwartGoodSample` on `Fin 1 → ℤ`: strictly
positive unbounded clocks do not by themselves preclude arbitrarily long chains in `[0, 1]`. -/
theorem exists_nontrivial_isSwartGoodSample :
    ∃ ω₁ ω₂ : EastSample (Fin 1 → ℤ), IsSwartGoodSample ω₁ ∧ ¬ IsSwartGoodSample ω₂ ∧
      (∀ x n, 0 < ω₂.1 x n) ∧ (∀ x t, ∃ n, t < eastClockTime ω₂ x n) := by
  obtain ⟨ω₁, hω₁⟩ := (ae_isSwartGoodSample (d := 1) ⟨1 / 2, by norm_num, by norm_num⟩).exists
  let c₂ : (Fin 1 → ℤ) → ℕ → ℝ := fun x n ↦ if n = 0 then (2 : ℝ) ^ (x 0 - 1) else 1
  let ω₂ : EastSample (Fin 1 → ℤ) := (c₂, fun _ _ ↦ false)
  have ht0 (x : Fin 1 → ℤ) : eastClockTime ω₂ x 0 = (2 : ℝ) ^ (x 0 - 1) := by
    rw [eastClockTime_zero]; exact max_eq_left (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hchain : ∀ (k : ℕ) (x : Fin 1 → ℤ), HasEastClockChain ω₂ x ((2 : ℝ) ^ (x 0 - 1)) k := by
    intro k; induction k with
    | zero => intro _; trivial
    | succ k ih =>
      intro x
      refine ⟨0, by rw [ht0]; exact zpow_pos (by norm_num) _, by rw [ht0],
        x - eastBasisVec (0 : Fin 1), sub_eastBasisVec_mem_eastPredecessors x 0, ?_⟩
      rw [ht0]; exact hasEastClockChain_mono_time
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by simp)) (ih _)
  refine ⟨ω₁, ω₂, hω₁, fun h ↦ ?_, fun x n ↦ ?_, fun x t ↦ ?_⟩
  · obtain ⟨K, hK⟩ := h.2 0 1
    exact hK (hasEastClockChain_mono_time (by norm_num : (2 : ℝ) ^ ((0 : Fin 1 → ℤ) 0 - 1) ≤ 1)
      (hchain K 0))
  · by_cases hn : n = 0
    · simp only [ω₂, c₂, hn, ↓reduceIte]; exact zpow_pos (by norm_num) _
    · simp [ω₂, c₂, hn]
  · obtain ⟨N, hN⟩ := exists_nat_gt t
    have hlow (n : ℕ) : (n : ℝ) ≤ eastClockTime ω₂ x n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [eastClockTime_succ, show ω₂.1 x (n + 1) = 1 from by simp [ω₂, c₂],
          max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; push_cast; linarith
    exact ⟨N, lt_of_lt_of_le hN (hlow N)⟩

end Witnesses

end ProbabilityTheory
