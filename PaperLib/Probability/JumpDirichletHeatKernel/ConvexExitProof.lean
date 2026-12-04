module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import PaperLib.Probability.JumpDirichletHeatKernel.ConvexExitChain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.PiSystem

/-!
# Convex Stable Exit-Time Moment Proof via Past-$\sigma$-Algebra Markov and Dyadic Strong Markov

Pure-proof under standard Lean axioms of the Kulczycki–Siudeja convex-domain exit-time $L^q$
perturbation bound for
isotropic $\alpha$-stable and Brownian exit processes ($0 < \alpha \le 2$, $d \ge 1$). Combining
the uniform dyadic convex-domain chain decay and ball geometric decay from `ConvexExitChain` with:
1. the $\mathcal{F}_s$-Markov multi-time chain identity on `pastSigma X s`,
2. the layer-cake conditional $L^q$ remaining-exit-time moment bound, and
3. a dyadic strong Markov partition at the hitting time of an $\eta$-neighborhood of $(D \cap G)^c$
   followed by Fatou's lemma, dominated convergence, and $\eta \to 0^+$,

this file exports
`ProbabilityTheory.IsIsotropicStableExitProcess.exists_convex_exitMoment_rpow_bound`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Past-$\sigma$-Algebra Markov Property and Conditional $L^q$ Moment Bound -/

section PastSigmaMarkovAndMoment

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

@[instance_reducible]
private def pastSigma {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ) : MeasurableSpace Ω :=
  ⨆ r : Set.Icc (0 : ℝ) s, MeasurableSpace.comap (X r.1) inferInstance

private def cylSet {d : ℕ} {Ω : Type*} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {m : ℕ} (r : Fin m → ℝ) (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) : Set Ω :=
  {ω | ∀ i, X (r i) ω ∈ A i}

private def pastCylinders {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ) : Set (Set Ω) :=
  {F | ∃ (m : ℕ) (r : Fin m → ℝ) (A : Fin m → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, 0 ≤ r i ∧ r i ≤ s) ∧ (∀ i, MeasurableSet (A i)) ∧ F = cylSet X r A}

private def stayEvent {d : ℕ} {Ω : Type*} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ → List ℝ → Set Ω
  | _, [] => Set.univ
  | s, dt :: rest => {ω | X (s + dt) ω ∈ U} ∩ stayEvent X U (s + dt) rest

private lemma pastSigma_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (s : ℝ) :
    pastSigma X s ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun r ↦ (hsys.measurable_X r.2.1).comap_le

private lemma measurable_X_pastSigma {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) {s r : ℝ} (h0 : 0 ≤ r) (hrs : r ≤ s) :
    @Measurable Ω (EuclideanSpace ℝ (Fin d)) (pastSigma X s) inferInstance (X r) :=
  measurable_iff_comap_le.mpr
    (le_iSup (fun t : Set.Icc (0 : ℝ) s ↦ MeasurableSpace.comap (X t.1) inferInstance)
      ⟨r, h0, hrs⟩)

private lemma pastSigma_mono {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    pastSigma X s₁ ≤ pastSigma X s₂ :=
  iSup_le fun r ↦
    le_iSup (fun t : Set.Icc (0 : ℝ) s₂ ↦ MeasurableSpace.comap (X t.1) inferInstance)
      ⟨r.1, r.2.1, r.2.2.trans h⟩

private lemma measurableSet_cylSet
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {m : ℕ} {r : Fin m → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    {A : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (cylSet X r A) := by
  have heq : cylSet X r A = ⋂ i : Fin m, X (r i) ⁻¹' A i := by ext ω; simp [cylSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ hsys.measurable_X (hr0 i) (hA i)

private lemma univ_mem_pastCylinders {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Set.univ ∈ pastCylinders X s :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    by ext ω; simp [cylSet]⟩

private lemma isPiSystem_pastCylinders {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsPiSystem (pastCylinders X s) := by
  rintro F₁ ⟨m₁, r₁, A₁, hr₁, hA₁, rfl⟩
    F₂ ⟨m₂, r₂, A₂, hr₂, hA₂, rfl⟩ -
  refine ⟨m₁ + m₂, Fin.append r₁ r₂, Fin.append A₁ A₂, ?_, ?_, ?_⟩
  · intro i
    exact Fin.addCases (fun j ↦ by simpa using hr₁ j) (fun j ↦ by simpa using hr₂ j) i
  · intro i
    exact Fin.addCases (fun j ↦ by simpa using hA₁ j) (fun j ↦ by simpa using hA₂ j) i
  · ext ω
    simp only [Set.mem_inter_iff, cylSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.addCases (fun j ↦ by simpa using h1 j) (fun j ↦ by simpa using h2 j) i
    · intro h
      exact ⟨fun j ↦ by simpa using h (Fin.castAdd m₂ j),
        fun j ↦ by simpa using h (Fin.natAdd m₁ j)⟩

private lemma pastSigma_eq_generateFrom {d : ℕ} {Ω : Type*}
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    pastSigma X s = MeasurableSpace.generateFrom (pastCylinders X s) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun r ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨1, fun _ ↦ r.1, fun _ ↦ B, fun _ ↦ r.2, fun _ ↦ hB, ?_⟩
    ext ω; simp [cylSet]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro F ⟨m, r, A, hr, hA, rfl⟩
    have heq : cylSet X r A = ⋂ i : Fin m, X (r i) ⁻¹' A i := by ext ω; simp [cylSet]
    rw [heq]
    exact @MeasurableSet.iInter Ω (Fin m) (pastSigma X s) _ _ fun i ↦
      measurable_X_pastSigma X (hr i).1 (hr i).2 (hA i)

private lemma measurableSet_stayEvent
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {s : ℝ} (hs : 0 ≤ s) {ss : List ℝ} (hss : ∀ u ∈ ss, 0 < u) :
    MeasurableSet (stayEvent X U s ss) := by
  induction ss generalizing s with
  | nil => exact MeasurableSet.univ
  | cons dt rest ih =>
      have hdt : 0 < dt := hss dt List.mem_cons_self
      have hrest : ∀ u ∈ rest, 0 < u := fun u hu ↦ hss u (List.mem_cons_of_mem dt hu)
      exact (hsys.measurable_X (by linarith) hU).inter (ih (by linarith) hrest)

private lemma ambient_integral_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, p s x y ≤ 1 := by
  have h := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.survivalProb_le_one hs x
  simpa [survivalProb_apply, setIntegral_univ] using h

private lemma integrableOn_mul_chain
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {s : ℝ} (hs : 0 < s) {ss : List ℝ} (hss : ∀ r ∈ ss, 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ p s x y * multiTimeChainIntegral p U ss y volume) U volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hgm := measurable_multiTimeChainIntegral (μ := volume) hp.measurable U ss
  refine (hp.integrableOn_set hs x U).mono'
    ((hp.integrableOn_set hs x U).aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hU] with y _
  have hnn := multiTimeChainIntegral_nonneg (fun _ ht a b ↦ hp.nonneg ht a b) U volume hss y
  have hle1 := multiTimeChainIntegral_le_one hp.measurable (fun _ ht a b ↦ hp.nonneg ht a b)
    (fun _ ht a ↦ hp.integrable ht a) (fun _ ht a ↦ ambient_integral_le_one hsys ht a) hU hss y
  rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hs x y) hnn)]
  exact mul_le_of_le_one_right (hp.nonneg hs x y) hle1

private lemma markov_cylinder_ennreal
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {m : ℕ} (r : Fin m → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (prob x) (cylSet X r A ∩ X (s + t) ⁻¹' B) =
      ∫⁻ ω in cylSet X r A, (∫⁻ y in B, ENNReal.ofReal (p t (X s ω) y)) ∂(prob x) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∫ y in B, p t z y
  have hmeas_p : Measurable
      (fun zy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (p t zy.1 zy.2)) :=
    ENNReal.measurable_ofReal.comp (hp.measurable.comp (measurable_const.prodMk measurable_id))
  have hmeas_lint : Measurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫⁻ y in B, ENNReal.ofReal (p t z y)) :=
    hmeas_p.lintegral_prod_right'
  have hlint_eq : ∀ z, ∫⁻ y in B, ENNReal.ofReal (p t z y) = ENNReal.ofReal (h z) := fun z ↦
    (ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_set ht z B)
      (ae_of_all _ fun y ↦ hp.nonneg ht z y)).symm
  have hh_nn : ∀ z, 0 ≤ h z := fun z ↦ integral_nonneg fun y ↦ hp.nonneg ht z y
  have hh_le1 : ∀ z, h z ≤ 1 := fun z ↦
    (setIntegral_le_integral (hp.integrable ht z) (ae_of_all _ fun y ↦ hp.nonneg ht z y)).trans
      (ambient_integral_le_one hsys ht z)
  have hh_meas : Measurable h := by
    have heq : h = fun z ↦ (∫⁻ y in B, ENNReal.ofReal (p t z y)).toReal := by
      ext z; rw [hlint_eq z, ENNReal.toReal_ofReal (hh_nn z)]
    rw [heq]; exact hmeas_lint.ennreal_toReal
  have hh_int : IntegrableOn (fun ω ↦ h (X s ω)) (cylSet X r A) (prob x) := by
    refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _)).mono'
      (hh_meas.comp (hsys.measurable_X hs)).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (hh_nn _)]
    exact hh_le1 _
  have hmc := hsys.markov_cylinder r hs ht hr A hA hB x
  have hset_eq : {ω | (∀ i, X (r i) ω ∈ A i) ∧ X (s + t) ω ∈ B} =
      cylSet X r A ∩ X (s + t) ⁻¹' B := by ext ω; simp [cylSet]
  rw [hset_eq] at hmc
  calc (prob x) (cylSet X r A ∩ X (s + t) ⁻¹' B)
      = ENNReal.ofReal ((prob x).real (cylSet X r A ∩ X (s + t) ⁻¹' B)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal (∫ ω in cylSet X r A, h (X s ω) ∂(prob x)) := by rw [hmc]; rfl
    _ = ∫⁻ ω in cylSet X r A, ENNReal.ofReal (h (X s ω)) ∂(prob x) :=
        ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ fun _ ↦ hh_nn _)
    _ = ∫⁻ ω in cylSet X r A, (∫⁻ y in B, ENNReal.ofReal (p t (X s ω) y)) ∂(prob x) :=
        setLIntegral_congr_fun (measurableSet_cylSet hsys (fun i ↦ (hr i).1) hA)
          fun ω _ ↦ (hlint_eq (X s ω)).symm

private lemma markov_cylinder_lintegral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {m : ℕ} (r : Fin m → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    (x : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in cylSet X r A, g (X (s + t) ω) ∂(prob x) =
      ∫⁻ ω in cylSet X r A,
        (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * g y) ∂(prob x) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hmeas_p : Measurable
      (fun zy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (p t zy.1 zy.2)) :=
    ENNReal.measurable_ofReal.comp (hp.measurable.comp (measurable_const.prodMk measurable_id))
  have hmeas_p_z : ∀ z : EuclideanSpace ℝ (Fin d),
      Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (p t z y)) := fun z ↦
    hmeas_p.comp (measurable_const.prodMk measurable_id)
  have hmeas_kern : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}, Measurable f →
      Measurable (fun ω ↦ ∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f y) := fun {f} hf ↦
    ((hmeas_p.mul (hf.comp measurable_snd)).lintegral_prod_right').comp (hsys.measurable_X hs)
  refine Measurable.ennreal_induction
    (motive := fun f ↦ ∫⁻ ω in cylSet X r A, f (X (s + t) ω) ∂(prob x) =
      ∫⁻ ω in cylSet X r A, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f y) ∂(prob x))
    ?_ ?_ ?_ hg
  · intro c B hB
    have hpre : (fun ω ↦ B.indicator (fun _ ↦ c) (X (s + t) ω)) =
        (X (s + t) ⁻¹' B).indicator (fun _ ↦ c) := by
      ext ω; by_cases h : X (s + t) ω ∈ B <;> simp [h]
    have hinner : ∀ z : EuclideanSpace ℝ (Fin d),
        (∫⁻ y, ENNReal.ofReal (p t z y) * B.indicator (fun _ ↦ c) y) =
          c * ∫⁻ y in B, ENNReal.ofReal (p t z y) := fun z ↦ by
      have hind : (fun y ↦ ENNReal.ofReal (p t z y) * B.indicator (fun _ ↦ c) y) =
          B.indicator (fun y ↦ c * ENNReal.ofReal (p t z y)) := by
        ext y; by_cases hy : y ∈ B <;> simp [hy, mul_comm]
      rw [hind, lintegral_indicator hB, lintegral_const_mul _ (hmeas_p_z z)]
    have hmeas_intB :
        Measurable (fun ω ↦ ∫⁻ y in B, ENNReal.ofReal (p t (X s ω) y)) :=
      hmeas_p.lintegral_prod_right'.comp (hsys.measurable_X hs)
    simp_rw [hpre, hinner]
    rw [lintegral_indicator (hsys.measurable_X (by linarith) hB),
      setLIntegral_const, Measure.restrict_apply (hsys.measurable_X (by linarith) hB),
      Set.inter_comm, lintegral_const_mul _ hmeas_intB,
      markov_cylinder_ennreal hsys r hs ht hr A hA hB x]
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    simp only [Pi.add_apply]
    have hmul : ∀ ω, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * (f₁ y + f₂ y)) =
        (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f₁ y) +
          (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f₂ y) := fun ω ↦ by
      simp_rw [mul_add]
      exact lintegral_add_left ((hmeas_p_z (X s ω)).mul hf₁) _
    have hf1X : Measurable (fun ω ↦ f₁ (X (s + t) ω)) :=
      hf₁.comp (hsys.measurable_X (by linarith))
    simp_rw [hmul]
    rw [lintegral_add_left hf1X, lintegral_add_left (hmeas_kern hf₁), ih₁, ih₂]
  · intro f hf hmono ih
    have hmul : ∀ ω, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * ⨆ n, f n y) =
        ⨆ n, ∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f n y := fun ω ↦ by
      simp_rw [ENNReal.mul_iSup]
      exact lintegral_iSup (fun n ↦ (hmeas_p_z (X s ω)).mul (hf n))
        (fun i j hij y ↦ mul_le_mul' le_rfl (hmono hij y))
    have hfX : ∀ n, Measurable (fun ω ↦ f n (X (s + t) ω)) := fun n ↦
      (hf n).comp (hsys.measurable_X (by linarith))
    simp_rw [hmul]
    rw [lintegral_iSup hfX (fun i j hij ω ↦ hmono hij (X (s + t) ω)),
      lintegral_iSup (fun n ↦ hmeas_kern (hf n))
        (fun i j hij ω ↦ lintegral_mono fun y ↦ mul_le_mul' le_rfl (hmono hij y))]
    exact iSup_congr ih

private lemma markov_cylinder_stayEvent
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {m : ℕ} (r : Fin m → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {ss : List ℝ} (hss : ∀ u ∈ ss, 0 < u)
    (x : EuclideanSpace ℝ (Fin d)) :
    (prob x) (cylSet X r A ∩ stayEvent X U s ss) =
      ∫⁻ ω in cylSet X r A,
        ENNReal.ofReal (multiTimeChainIntegral p U ss (X s ω) volume) ∂(prob x) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  induction ss generalizing m r s A with
  | nil =>
      simp [stayEvent, multiTimeChainIntegral_nil]
  | cons dt rest ih =>
      have hdt : 0 < dt := hss dt List.mem_cons_self
      have hrest : ∀ u ∈ rest, 0 < u := fun u hu ↦ hss u (List.mem_cons_of_mem dt hu)
      let r' : Fin (m + 1) → ℝ := Fin.snoc r (s + dt)
      let A' : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d)) := Fin.snoc A U
      have hr' : ∀ i, 0 ≤ r' i ∧ r' i ≤ s + dt := fun i ↦
        Fin.lastCases (by simp only [r', Fin.snoc_last]; exact ⟨by linarith, le_rfl⟩)
          (fun j ↦ by
            simp only [r', Fin.snoc_castSucc]; exact ⟨(hr j).1, by linarith [(hr j).2]⟩) i
      have hA' : ∀ i, MeasurableSet (A' i) := fun i ↦
        Fin.lastCases (by simpa [A'] using hU) (fun j ↦ by simpa [A'] using hA j) i
      have hcyl' : cylSet X r' A' = cylSet X r A ∩ {ω | X (s + dt) ω ∈ U} := by
        ext ω
        simp only [cylSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, ?_⟩
          · simpa [r', A'] using h j.castSucc
          · simpa [r', A'] using h (Fin.last m)
        · rintro ⟨h1, h2⟩ i
          exact Fin.lastCases (by simpa [r', A'] using h2)
            (fun j ↦ by simpa [r', A'] using h1 j) i
      have hset : cylSet X r A ∩ stayEvent X U s (dt :: rest) =
          cylSet X r' A' ∩ stayEvent X U (s + dt) rest := by
        simp only [stayEvent, hcyl', Set.inter_assoc]
      let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        U.indicator fun y ↦ ENNReal.ofReal (multiTimeChainIntegral p U rest y volume)
      have hg_meas : Measurable g :=
        (ENNReal.measurable_ofReal.comp
          (measurable_multiTimeChainIntegral (μ := volume) hp.measurable U rest)).indicator hU
      have hstep : ∫⁻ ω in cylSet X r' A',
            ENNReal.ofReal (multiTimeChainIntegral p U rest (X (s + dt) ω) volume) ∂(prob x) =
          ∫⁻ ω in cylSet X r A, g (X (s + dt) ω) ∂(prob x) := by
        have hX_meas : MeasurableSet (X (s + dt) ⁻¹' U) := hsys.measurable_X (by linarith) hU
        have hind : (fun ω ↦ g (X (s + dt) ω)) = (X (s + dt) ⁻¹' U).indicator
            (fun ω ↦
              ENNReal.ofReal (multiTimeChainIntegral p U rest (X (s + dt) ω) volume)) := by
          ext ω; by_cases h : X (s + dt) ω ∈ U <;> simp [g, h]
        rw [hind, lintegral_indicator hX_meas, Measure.restrict_restrict hX_meas,
          Set.inter_comm, hcyl']
        rfl
      rw [hset, ih r' (by linarith) hr' A' hA' hrest, hstep,
        markov_cylinder_lintegral hsys r hs hdt hr A hA x hg_meas]
      refine setLIntegral_congr_fun
        (measurableSet_cylSet hsys (fun i ↦ (hr i).1) hA) fun ω _ ↦ ?_
      have hmul_ind : (fun y ↦ ENNReal.ofReal (p dt (X s ω) y) * g y) =
          U.indicator (fun y ↦ ENNReal.ofReal
            (p dt (X s ω) y * multiTimeChainIntegral p U rest y volume)) := by
        ext y
        by_cases hy : y ∈ U
        · simp [g, hy, ENNReal.ofReal_mul (hp.nonneg hdt (X s ω) y)]
        · simp [g, hy]
      rw [hmul_ind, lintegral_indicator hU, multiTimeChainIntegral_cons,
        ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_chain hsys hU hdt hrest (X s ω))
          (ae_of_all _ fun y ↦ mul_nonneg (hp.nonneg hdt (X s ω) y)
            (multiTimeChainIntegral_nonneg (fun _ ht a b ↦ hp.nonneg ht a b) U volume hrest y))]

private lemma markov_pastSigma_stayEvent
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {s : ℝ} (hs : 0 ≤ s) {F : Set Ω} (hF : MeasurableSet[pastSigma X s] F)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {ss : List ℝ} (hss : ∀ u ∈ ss, 0 < u)
    (x : EuclideanSpace ℝ (Fin d)) :
    (prob x) (F ∩ stayEvent X U s ss) =
      ∫⁻ ω in F,
        ENNReal.ofReal (multiTimeChainIntegral p U ss (X s ω) volume) ∂(prob x) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  let S : Set Ω := stayEvent X U s ss
  let f : Ω → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (multiTimeChainIntegral p U ss (X s ω) volume)
  have huniv : (prob x) (Set.univ ∩ S) = ∫⁻ ω in Set.univ, f ω ∂(prob x) := by
    rcases univ_mem_pastCylinders X s with ⟨m, r, A, hr, hA, heq⟩
    rw [heq]; exact markov_cylinder_stayEvent hsys r hs hr A hA hU hss x
  refine @MeasurableSpace.induction_on_inter Ω (pastSigma X s)
    (fun G _ ↦ (prob x) (G ∩ S) = ∫⁻ ω in G, f ω ∂(prob x)) (pastCylinders X s)
    (pastSigma_eq_generateFrom X s) (isPiSystem_pastCylinders X s) ?_ ?_ ?_ ?_ F hF
  · simp
  · rintro G ⟨m, r, A, hr, hA, rfl⟩
    exact markov_cylinder_stayEvent hsys r hs hr A hA hU hss x
  · intro G hG ih
    have hGm : MeasurableSet G := pastSigma_le hsys s G hG
    have hSm : MeasurableSet S := measurableSet_stayEvent hsys hU hs hss
    have hdisj : Disjoint (G ∩ S) (Gᶜ ∩ S) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.1 h1.1
    have hunion : (G ∩ S) ∪ (Gᶜ ∩ S) = S := by ext ω; simp; tauto
    have hsum_m : (prob x) (G ∩ S) + (prob x) (Gᶜ ∩ S) = (prob x) S := by
      rw [← measure_union hdisj (hGm.compl.inter hSm), hunion]
    have hsum_i : (∫⁻ ω in G, f ω ∂(prob x)) + (∫⁻ ω in Gᶜ, f ω ∂(prob x)) =
        ∫⁻ ω in Set.univ, f ω ∂(prob x) := by
      rw [Measure.restrict_univ]; exact lintegral_add_compl f hGm
    rw [Set.univ_inter] at huniv
    rw [huniv, ih] at hsum_m
    have hfin : (∫⁻ ω in G, f ω ∂(prob x)) ≠ ⊤ :=
      ih ▸ measure_ne_top (prob x) (G ∩ S)
    exact (ENNReal.add_right_inj hfin).mp (hsum_m.trans hsum_i.symm)
  · intro g hdisj hg ih
    have hgm : ∀ i, MeasurableSet (g i) := fun i ↦ pastSigma_le hsys s _ (hg i)
    have hSm : MeasurableSet S := measurableSet_stayEvent hsys hU hs hss
    have hdisjS : Pairwise fun i j ↦ Disjoint (g i ∩ S) (g j ∩ S) :=
      fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.iUnion_inter, measure_iUnion hdisjS (fun i ↦ (hgm i).inter hSm),
      lintegral_iUnion hgm hdisj]
    exact tsum_congr ih

private lemma markov_pastSigma_stayEvent_real
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {s : ℝ} (hs : 0 ≤ s) {F : Set Ω} (hF : MeasurableSet[pastSigma X s] F)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {ss : List ℝ} (hss : ∀ u ∈ ss, 0 < u)
    (x : EuclideanSpace ℝ (Fin d)) :
    (prob x).real (F ∩ stayEvent X U s ss) =
      ∫ ω in F, multiTimeChainIntegral p U ss (X s ω) volume ∂(prob x) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hmeas : Measurable (fun ω ↦ multiTimeChainIntegral p U ss (X s ω) volume) :=
    (measurable_multiTimeChainIntegral (μ := volume) hp.measurable U ss).comp
      (hsys.measurable_X hs)
  have hnn : ∀ ω, 0 ≤ multiTimeChainIntegral p U ss (X s ω) volume := fun ω ↦
    multiTimeChainIntegral_nonneg (fun _ ht a b ↦ hp.nonneg ht a b) U volume hss (X s ω)
  have hle1 : ∀ ω, multiTimeChainIntegral p U ss (X s ω) volume ≤ 1 := fun ω ↦
    multiTimeChainIntegral_le_one hp.measurable (fun _ ht a b ↦ hp.nonneg ht a b)
      (fun _ ht a ↦ hp.integrable ht a) (fun _ ht a ↦ ambient_integral_le_one hsys ht a)
      hU hss (X s ω)
  have hint :
      IntegrableOn (fun ω ↦ multiTimeChainIntegral p U ss (X s ω) volume) F (prob x) := by
    refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hnn ω)]; exact hle1 ω
  rw [measureReal_def, markov_pastSigma_stayEvent hsys hs hF hU hss x,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma boundaryDist_le_two_mul_ball {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hsub : D ⊆ Metric.ball 0 B)
    (y : EuclideanSpace ℝ (Fin d)) :
    boundaryDist D y ≤ 2 * B := by
  by_cases hy : y ∈ D
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
    exact (le_boundaryDistSup_of_isBounded D (Metric.isBounded_ball.subset hsub) hy).trans
      (boundaryDistSup_le_two_mul_of_subset_ball hB hsub Subset.rfl)
  · rw [boundaryDist_eq_zero_of_notMem hy]; positivity

private lemma mem_stayEvent_of_forall_mem {d : ℕ} {Ω : Type*}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))} {ω : Ω}
    {s : ℝ} {ss : List ℝ} (hss : ∀ u ∈ ss, 0 < u)
    (hmem : ∀ u, s ≤ u → u ≤ s + ss.sum → X u ω ∈ U) :
    ω ∈ stayEvent X U s ss := by
  induction ss generalizing s with
  | nil => exact Set.mem_univ _
  | cons dt rest ih =>
      have hdt : 0 < dt := hss dt List.mem_cons_self
      have hrest : ∀ u ∈ rest, 0 < u := fun u hu ↦ hss u (List.mem_cons_of_mem dt hu)
      have hrest_sum_nn : 0 ≤ rest.sum := List.sum_nonneg fun u hu ↦ (hrest u hu).le
      refine ⟨hmem (s + dt) (by linarith) (by simp only [List.sum_cons]; linarith),
        ih hrest fun u hu1 hu2 ↦ hmem u (by linarith) ?_⟩
      simp only [List.sum_cons]; linarith

private lemma prob_exitTime_gt_le_stayEvent
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s t : ℝ} (hs : 0 ≤ s) {F : Set Ω}
    {ss : List ℝ} (hss : ∀ u ∈ ss, 0 < u) (hsum : ss.sum ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
      (prob x).real ((F ∩ {ω | X s ω ∈ D}) ∩ stayEvent X D s ss) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hsys.ae_exitTime_eq_sInf hD x] with ω hτ
  rintro ⟨hωF, hlt⟩
  have hmem : ∀ u, s ≤ u → u ≤ s + ss.sum → X u ω ∈ D := fun u hu1 hu2 ↦ by
    by_contra hnot
    have hle : exitTime D ω ≤ ENNReal.ofReal u := by
      rw [hτ]; exact sInf_le ⟨u, by linarith, rfl, hnot⟩
    have hlt_u : ENNReal.ofReal u < exitTime D ω :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hlt
    exact not_lt_of_ge hle hlt_u
  have hsum_nn : 0 ≤ ss.sum := List.sum_nonneg fun u hu ↦ (hss u hu).le
  exact ⟨⟨hωF, hmem s le_rfl (by linarith)⟩, mem_stayEvent_of_forall_mem hss hmem⟩

private lemma limit_discreteChain_integral_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {C : ℝ} (hC : 0 < C)
    (hchain : ∀ {B : ℝ} (_ : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
      (_ : IsOpen D) (_ : D ⊆ Metric.ball 0 B) (_ : Convex ℝ D)
      {y : EuclideanSpace ℝ (Fin d)} (_ : y ∈ D)
      {t : ℝ} (_ : 0 < t) {m : ℕ}
      (_ : t / (2 : ℝ) ^ m ≤ boundaryDist D y ^ α),
      discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) y volume ≤
        C * boundaryDist D y ^ (α / 2) * t ^ (-(1 : ℝ) / 2))
    {B : ℝ} (hB : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hsub : D ⊆ Metric.ball 0 B) (hconv : Convex ℝ D)
    {s t a : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    {F : Set Ω} (hF : MeasurableSet F) (x : EuclideanSpace ℝ (Fin d))
    (ha : ∀ m : ℕ, a ≤ ∫ ω in F ∩ {ω | X s ω ∈ D},
      discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) (X s ω) volume ∂(prob x)) :
    a ≤ C * t ^ (-(1 : ℝ) / 2) *
      ∫ ω in F, boundaryDist D (X s ω) ^ (α / 2) ∂(prob x) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hDc : Dᶜ.Nonempty := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      nontrivial_euclideanSpace_of_one_le hsys.one_le_dim
    obtain ⟨v, hv⟩ := exists_norm_eq (E := EuclideanSpace ℝ (Fin d)) hB.le
    exact ⟨v, fun hvD ↦ by
      have hlt : ‖v‖ < B := by simpa [Metric.mem_ball, dist_zero_right] using hsub hvD
      linarith⟩
  let F' : Set Ω := F ∩ {ω | X s ω ∈ D}
  have hF'_meas : MeasurableSet F' := hF.inter (hsys.measurable_X hs hD.measurableSet)
  let μ : Measure Ω := (prob x).restrict F'
  let h : ℕ → Ω → ℝ := fun m ω ↦
    discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) (X s ω) volume
  let g : Ω → ℝ := fun ω ↦ C * boundaryDist D (X s ω) ^ (α / 2) * t ^ (-(1 : ℝ) / 2)
  have hα_pos : 0 < α := hsys.alpha_pos
  have hbd_meas : Measurable (fun ω ↦ boundaryDist D (X s ω) ^ (α / 2)) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ α / 2)).comp
      (continuous_boundaryDist D)).measurable.comp (hsys.measurable_X hs)
  have hbd_nn : ∀ ω, 0 ≤ boundaryDist D (X s ω) ^ (α / 2) := fun ω ↦
    Real.rpow_nonneg (boundaryDist_nonneg D _) _
  have hbd_le : ∀ ω, boundaryDist D (X s ω) ^ (α / 2) ≤ (2 * B) ^ (α / 2) := fun ω ↦
    Real.rpow_le_rpow (boundaryDist_nonneg D _)
      (boundaryDist_le_two_mul_ball hsys.one_le_dim hB hsub _) (by positivity)
  have hbd_intF : IntegrableOn (fun ω ↦ boundaryDist D (X s ω) ^ (α / 2)) F (prob x) := by
    refine (integrableOn_const (C := (2 * B) ^ (α / 2)) (measure_ne_top _ _)).mono'
      hbd_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hbd_nn ω)]; exact hbd_le ω
  have hg_meas : Measurable g := (hbd_meas.const_mul C).mul_const _
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦
    mul_nonneg (mul_nonneg hC.le (hbd_nn ω)) (Real.rpow_nonneg ht.le _)
  have hg_int : Integrable g μ := by
    have h1 : IntegrableOn (fun ω ↦ boundaryDist D (X s ω) ^ (α / 2)) F' (prob x) :=
      hbd_intF.mono_set Set.inter_subset_left
    exact (h1.const_mul C).mul_const _
  have hh_meas : ∀ m, Measurable (h m) := fun m ↦
    (measurable_discreteChainIntegral (μ := volume) hp.measurable D _ _).comp
      (hsys.measurable_X hs)
  have hh_nn : ∀ m ω, 0 ≤ h m ω := fun m ω ↦
    discreteChainIntegral_nonneg (fun _ hr a b ↦ hp.nonneg hr a b) D (by positivity) (2 ^ m)
      (X s ω) volume
  have hh_le1 : ∀ m ω, h m ω ≤ 1 := fun m ω ↦
    discreteChainIntegral_le_one hp.measurable (fun _ hr a b ↦ hp.nonneg hr a b)
      (fun _ hr a ↦ hp.integrable hr a) (fun _ hr a ↦ ambient_integral_le_one hsys hr a)
      hD.measurableSet (by positivity) (2 ^ m) (X s ω)
  have hh_int : ∀ m, Integrable (h m) μ := fun m ↦
    (integrable_const (1 : ℝ)).mono' (hh_meas m).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hh_nn m ω)]; exact hh_le1 m ω)
  let rem : ℕ → Ω → ℝ := fun m ω ↦ max (h m ω - g ω) 0
  have hrem_meas : ∀ m, Measurable (rem m) := fun m ↦
    ((hh_meas m).sub hg_meas).max measurable_const
  have hrem_bound : ∀ m, ∀ᵐ ω ∂μ, ‖rem m ω‖ ≤ (1 : ℝ) := fun m ↦
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hh_le1 m ω, hg_nn ω]) zero_le_one
  have hrem_int : ∀ m, Integrable (rem m) μ := fun m ↦
    (integrable_const (1 : ℝ)).mono' (hrem_meas m).aestronglyMeasurable (hrem_bound m)
  have hrem_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ rem m ω) atTop (nhds 0) := by
    filter_upwards [ae_restrict_mem hF'_meas] with ω hω
    have hδ_pos : 0 < boundaryDist D (X s ω) ^ α :=
      Real.rpow_pos_of_pos (boundaryDist_pos_of_isOpen hD hDc hω.2) α
    have hpow_lim : Tendsto (fun m : ℕ ↦ t / (2 : ℝ) ^ m) atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul t
    have hev : ∀ᶠ m : ℕ in atTop, rem m ω = 0 := by
      filter_upwards [hpow_lim.eventually (gt_mem_nhds hδ_pos)] with m hm
      have hle := hchain hB hD hsub hconv hω.2 ht hm.le
      exact max_eq_right (sub_nonpos.mpr hle)
    exact tendsto_const_nhds.congr' (hev.mono fun _ hm ↦ hm.symm)
  have htend_rem : Tendsto (fun m ↦ ∫ ω, rem m ω ∂μ) atTop (nhds 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (hrem_meas m).aestronglyMeasurable) (integrable_const (1 : ℝ))
        hrem_bound hrem_lim
  have hle_sum : ∀ m, a ≤ (∫ ω, g ω ∂μ) + (∫ ω, rem m ω ∂μ) := fun m ↦
    calc a ≤ ∫ ω, h m ω ∂μ := ha m
      _ ≤ ∫ ω, (g ω + rem m ω) ∂μ :=
          integral_mono (hh_int m) (hg_int.add (hrem_int m))
            fun ω ↦ by dsimp only [rem]; linarith [le_max_left (h m ω - g ω) 0]
      _ = (∫ ω, g ω ∂μ) + (∫ ω, rem m ω ∂μ) := integral_add hg_int (hrem_int m)
  have htend_rhs : Tendsto (fun m ↦ (∫ ω, g ω ∂μ) + (∫ ω, rem m ω ∂μ)) atTop
      (nhds (∫ ω, g ω ∂μ)) := by
    simpa only [add_zero] using htend_rem.const_add (∫ ω, g ω ∂μ)
  have ha_le_g : a ≤ ∫ ω in F', g ω ∂(prob x) :=
    ge_of_tendsto htend_rhs (Eventually.of_forall hle_sum)
  calc a ≤ ∫ ω in F', g ω ∂(prob x) := ha_le_g
    _ ≤ ∫ ω in F, g ω ∂(prob x) :=
        setIntegral_mono_set ((hbd_intF.const_mul C).mul_const _)
          (ae_of_all _ hg_nn) Set.inter_subset_left.eventuallySubset
    _ = ∫ ω in F, (C * t ^ (-(1 : ℝ) / 2)) * boundaryDist D (X s ω) ^ (α / 2) ∂(prob x) :=
        setIntegral_congr_fun hF fun ω _ ↦ by dsimp only [g]; ring
    _ = C * t ^ (-(1 : ℝ) / 2) * ∫ ω in F, boundaryDist D (X s ω) ^ (α / 2) ∂(prob x) :=
        integral_const_mul _ _

private lemma summable_shift_pow_mul_geometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ k * θ ^ n) := by
  have hnorm : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * θ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hnorm
  have hshift : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ k * θ ^ (n + 2)) :=
    hbase.comp_injective (add_left_injective (2 : ℕ))
  refine (hshift.mul_right (θ ^ 2)⁻¹).congr fun n ↦ ?_
  push_cast
  rw [pow_add]
  field_simp [hθ0.ne']

private lemma lintegral_layer_cake_tail_bound
    (μF : Measure Ω) {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    {C θ T q : ℝ} (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hT : 0 < T) (hq : 1 ≤ q)
    (I_bd : ℝ≥0∞)
    (hsmall : ∀ {t : ℝ}, 0 < t →
      μF {ω | t < f ω} ≤ ENNReal.ofReal (C * t ^ (-(1 : ℝ) / 2)) * I_bd)
    (hlarge : ∀ (n : ℕ) {t : ℝ}, ((n : ℝ) + 1) * T < t →
      μF {ω | t < f ω} ≤ ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2)) * I_bd) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂μF ≤
      ENNReal.ofReal (q * C * T ^ (q - 1 / 2) *
        ((q - 1 / 2)⁻¹ + ∑' n : ℕ, ((n : ℝ) + 2) ^ Nat.ceil (q - 1) * θ ^ n)) * I_bd := by
  let k : ℕ := Nat.ceil (q - 1)
  have hsum_shift : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ k * θ ^ n) :=
    summable_shift_pow_mul_geometric hθ0 hθ1 k
  set S_geom : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) ^ k * θ ^ n
  have hq_half_pos : 0 < q - 1 / 2 := by linarith
  have hcover : Ioi (0 : ℝ) ⊆
      Ioc 0 T ∪ ⋃ n : ℕ, Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T) := fun t ht ↦ by
    rcases le_or_gt t T with hle | hgt
    · exact Or.inl ⟨ht, hle⟩
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hdiv_gt1 : 1 < t / T := (one_lt_div hT).mpr hgt
      have hceil_ge2 : 2 ≤ Nat.ceil (t / T) := by
        have h1 : 1 < Nat.ceil (t / T) := Nat.lt_ceil.mpr (by exact_mod_cast hdiv_gt1)
        omega
      refine ⟨Nat.ceil (t / T) - 2, ?_, ?_⟩
      · have hcast : ((Nat.ceil (t / T) - 2 : ℕ) : ℝ) + 1 =
            ((Nat.ceil (t / T) - 1 : ℕ) : ℝ) := by
          have : Nat.ceil (t / T) - 2 + 1 = Nat.ceil (t / T) - 1 := by omega
          exact_mod_cast this
        rw [hcast, ← lt_div_iff₀ hT]
        by_contra hle'
        push Not at hle'
        have hcle : Nat.ceil (t / T) ≤ Nat.ceil (t / T) - 1 := Nat.ceil_le.mpr hle'
        omega
      · have hcast : ((Nat.ceil (t / T) - 2 : ℕ) : ℝ) + 2 = (Nat.ceil (t / T) : ℝ) := by
          have : Nat.ceil (t / T) - 2 + 2 = Nat.ceil (t / T) := by omega
          exact_mod_cast this
        rw [hcast, ← div_le_iff₀ hT]
        exact Nat.le_ceil (t / T)
  have hpiece1 : ∫⁻ t in Ioc 0 T, μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (C * T ^ (q - 1 / 2) * (q - 1 / 2)⁻¹) * I_bd := by
    have hpt : ∀ t ∈ Ioc 0 T, μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (C * t ^ (q - 3 / 2)) * I_bd := fun t ht ↦
      calc μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))
          ≤ ENNReal.ofReal (C * t ^ (-(1 : ℝ) / 2)) * I_bd * ENNReal.ofReal (t ^ (q - 1)) :=
            mul_le_mul' (hsmall ht.1) le_rfl
        _ = (ENNReal.ofReal (C * t ^ (-(1 : ℝ) / 2)) * ENNReal.ofReal (t ^ (q - 1))) * I_bd := by
            ring
        _ = ENNReal.ofReal (C * t ^ (q - 3 / 2)) * I_bd := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg ht.1.le _)), mul_assoc,
              ← Real.rpow_add ht.1, show -(1 : ℝ) / 2 + (q - 1) = q - 3 / 2 by ring]
    have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (q - 3 / 2)) (Ioc 0 T) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by linarith)).1
    have hval_rpow : ∫ t in Ioc 0 T, t ^ (q - 3 / 2) = T ^ (q - 1 / 2) * (q - 1 / 2)⁻¹ := by
      rw [← intervalIntegral.integral_of_le hT.le,
        integral_rpow (Or.inl (by linarith)),
        show q - 3 / 2 + 1 = q - 1 / 2 by ring, Real.zero_rpow hq_half_pos.ne', sub_zero,
        div_eq_mul_inv]
    have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (C * t ^ (q - 3 / 2))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
    calc ∫⁻ t in Ioc 0 T, μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (C * t ^ (q - 3 / 2)) * I_bd :=
          setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ hpt)
      _ = (∫⁻ t in Ioc 0 T, ENNReal.ofReal (C * t ^ (q - 3 / 2))) * I_bd :=
          lintegral_mul_const _ hm1
      _ = ENNReal.ofReal (∫ t in Ioc 0 T, C * t ^ (q - 3 / 2)) * I_bd := by
          rw [ofReal_integral_eq_lintegral_ofReal (hint_rpow.const_mul C)
            ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
              mul_nonneg hC.le (Real.rpow_nonneg ht.1.le _)))]
      _ = ENNReal.ofReal (C * T ^ (q - 1 / 2) * (q - 1 / 2)⁻¹) * I_bd := by
          rw [integral_const_mul, hval_rpow, mul_assoc]
  have hpiece2_n : ∀ n : ℕ,
      ∫⁻ t in Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
        μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n)) * I_bd := fun n ↦ by
    have hpt : ∀ t ∈ Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
        μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2) *
          (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * I_bd := fun t ht ↦ by
      have ht_pos : 0 < t := lt_trans (by positivity) ht.1
      have hpow_le : t ^ (q - 1) ≤ ((n : ℝ) + 2) ^ k * T ^ (q - 1) :=
        calc t ^ (q - 1) ≤ (((n : ℝ) + 2) * T) ^ (q - 1) :=
              Real.rpow_le_rpow ht_pos.le ht.2 (by linarith)
          _ = ((n : ℝ) + 2) ^ (q - 1) * T ^ (q - 1) :=
              Real.mul_rpow (by positivity) hT.le
          _ ≤ ((n : ℝ) + 2) ^ (k : ℝ) * T ^ (q - 1) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (q - 1)))
                (Real.rpow_nonneg hT.le _)
          _ = ((n : ℝ) + 2) ^ k * T ^ (q - 1) := by rw [Real.rpow_natCast]
      calc μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))
          ≤ ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2)) * I_bd *
              ENNReal.ofReal (((n : ℝ) + 2) ^ k * T ^ (q - 1)) :=
            mul_le_mul' (hlarge n ht.1) (ENNReal.ofReal_le_ofReal hpow_le)
        _ = (ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2)) *
              ENNReal.ofReal (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * I_bd := by ring
        _ = ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2) *
              (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * I_bd := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    have hvol : volume (Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T)) = ENNReal.ofReal T := by
      rw [Real.volume_Ioc]; congr 1; ring
    have halg : θ ^ n * C * T ^ (-(1 : ℝ) / 2) * (((n : ℝ) + 2) ^ k * T ^ (q - 1)) * T =
        C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n) := by
      have hT_pow : T ^ (-(1 : ℝ) / 2) * T ^ (q - 1) * T = T ^ (q - 1 / 2) := by
        rw [← Real.rpow_add hT,
          show T ^ (-(1 : ℝ) / 2 + (q - 1)) * T =
            T ^ (-(1 : ℝ) / 2 + (q - 1)) * T ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hT]
        congr 1; ring
      calc θ ^ n * C * T ^ (-(1 : ℝ) / 2) * (((n : ℝ) + 2) ^ k * T ^ (q - 1)) * T
          = C * (T ^ (-(1 : ℝ) / 2) * T ^ (q - 1) * T) * (((n : ℝ) + 2) ^ k * θ ^ n) := by ring
        _ = C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n) := by rw [hT_pow]
    calc ∫⁻ t in Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
            μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ∫⁻ _ in Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
            ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2) *
              (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * I_bd :=
          setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ hpt)
      _ = ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2) *
            (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * I_bd * ENNReal.ofReal T := by
          rw [setLIntegral_const, hvol]
      _ = ENNReal.ofReal (C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n)) * I_bd := by
          rw [show ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2) *
                (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * I_bd * ENNReal.ofReal T =
              (ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2) *
                (((n : ℝ) + 2) ^ k * T ^ (q - 1))) * ENNReal.ofReal T) * I_bd by ring,
            ← ENNReal.ofReal_mul (by positivity), halg]
  have hpiece2 : ∫⁻ t in ⋃ n : ℕ, Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
      μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (C * T ^ (q - 1 / 2) * S_geom) * I_bd :=
    calc ∫⁻ t in ⋃ n : ℕ, Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
            μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ∑' n : ℕ, ∫⁻ t in Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
            μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ,
            ENNReal.ofReal (C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n)) * I_bd :=
          tsum_le_tsum hpiece2_n
      _ = (∑' n : ℕ, ENNReal.ofReal (C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n))) *
            I_bd := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' n : ℕ, C * T ^ (q - 1 / 2) * (((n : ℝ) + 2) ^ k * θ ^ n)) *
            I_bd := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsum_shift.mul_left _)]
      _ = ENNReal.ofReal (C * T ^ (q - 1 / 2) * S_geom) * I_bd := by
          rw [tsum_mul_left]
  calc ∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂μF
      = ENNReal.ofReal q * ∫⁻ t in Ioi 0, μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul μF (ae_of_all _ hf_nn)
          hf_meas.aemeasurable (by linarith)
    _ ≤ ENNReal.ofReal q *
          ((∫⁻ t in Ioc 0 T, μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))) +
           (∫⁻ t in ⋃ n : ℕ, Ioc (((n : ℝ) + 1) * T) (((n : ℝ) + 2) * T),
             μF {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)))) :=
        mul_le_mul' le_rfl ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _))
    _ ≤ ENNReal.ofReal q *
          (ENNReal.ofReal (C * T ^ (q - 1 / 2) * (q - 1 / 2)⁻¹) * I_bd +
           ENNReal.ofReal (C * T ^ (q - 1 / 2) * S_geom) * I_bd) :=
        mul_le_mul' le_rfl (add_le_add hpiece1 hpiece2)
    _ = ENNReal.ofReal (q * C * T ^ (q - 1 / 2) * ((q - 1 / 2)⁻¹ + S_geom)) * I_bd := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 2; ring

private lemma lintegral_sub_rpow_pastSigma_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {C θ : ℝ} (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hchain : ∀ {B : ℝ} (_ : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
      (_ : IsOpen D) (_ : D ⊆ Metric.ball 0 B) (_ : Convex ℝ D)
      {y : EuclideanSpace ℝ (Fin d)} (_ : y ∈ D)
      {t : ℝ} (_ : 0 < t) {m : ℕ}
      (_ : t / (2 : ℝ) ^ m ≤ boundaryDist D y ^ α),
      discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) y volume ≤
        C * boundaryDist D y ^ (α / 2) * t ^ (-(1 : ℝ) / 2))
    (hball : ∀ {B : ℝ} (_ : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
      (_ : IsOpen D) (_ : D ⊆ Metric.ball 0 B)
      {ss : List ℝ} (_ : ss ≠ []) (_ : ∀ s ∈ ss, 0 < s)
      (r : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      multiTimeChainIntegral p D (ss ++ List.replicate r ((2 * B) ^ α)) y volume ≤
        θ ^ r * multiTimeChainIntegral p D ss y volume)
    {B q : ℝ} (hB : 0 < B) (hq : 1 ≤ q) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
        ∀ (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (_ : 0 ≤ s)
          {F : Set Ω} (_ : MeasurableSet[pastSigma X s] F),
          ∫⁻ ω in F, (exitTime D ω - ENNReal.ofReal s) ^ q ∂(prob x) ≤
            ENNReal.ofReal C_mom *
              ∫⁻ ω in F, ENNReal.ofReal (boundaryDist D (X s ω) ^ (α / 2)) ∂(prob x) := by
  set T : ℝ := (2 * B) ^ α
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) α
  set S_geom : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) ^ Nat.ceil (q - 1) * θ ^ n
  have hS_nn : 0 ≤ S_geom := tsum_nonneg fun n ↦ by positivity
  set C_mom : ℝ := q * C * T ^ (q - 1 / 2) * ((q - 1 / 2)⁻¹ + S_geom)
  have hCmom_pos : 0 < C_mom :=
    mul_pos (mul_pos (mul_pos (by linarith) hC) (Real.rpow_pos_of_pos hT _))
      (add_pos_of_pos_of_nonneg (inv_pos.mpr (by linarith)) hS_nn)
  refine ⟨C_mom, hCmom_pos, fun {D} hD hsub hconv x {s} hs {F} hF ↦ ?_⟩
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hFm : MeasurableSet F := pastSigma_le hsys s F hF
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  have hα_pos : 0 < α := hsys.alpha_pos
  have hbd_meas : Measurable (fun ω ↦ boundaryDist D (X s ω) ^ (α / 2)) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ α / 2)).comp
      (continuous_boundaryDist D)).measurable.comp (hsys.measurable_X hs)
  have hbd_nn : ∀ ω, 0 ≤ boundaryDist D (X s ω) ^ (α / 2) := fun ω ↦
    Real.rpow_nonneg (boundaryDist_nonneg D _) _
  have hbd_intF : IntegrableOn (fun ω ↦ boundaryDist D (X s ω) ^ (α / 2)) F (prob x) := by
    refine (integrableOn_const (C := (2 * B) ^ (α / 2)) (measure_ne_top _ _)).mono'
      hbd_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hbd_nn ω)]
    exact Real.rpow_le_rpow (boundaryDist_nonneg D _)
      (boundaryDist_le_two_mul_ball hsys.one_le_dim hB hsub _) (by positivity)
  set I_bd_real : ℝ := ∫ ω in F, boundaryDist D (X s ω) ^ (α / 2) ∂(prob x)
  set I_bd : ℝ≥0∞ :=
    ∫⁻ ω in F, ENNReal.ofReal (boundaryDist D (X s ω) ^ (α / 2)) ∂(prob x)
  have hI_bd_eq : I_bd = ENNReal.ofReal I_bd_real :=
    (ofReal_integral_eq_lintegral_ofReal hbd_intF (ae_of_all _ hbd_nn)).symm
  let F' : Set Ω := F ∩ {ω | X s ω ∈ D}
  have hF'_past : MeasurableSet[pastSigma X s] F' :=
    hF.inter (measurable_X_pastSigma X hs le_rfl hD.measurableSet)
  have hsurv_small : ∀ {t : ℝ}, 0 < t →
      (prob x) (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
        ENNReal.ofReal (C * t ^ (-(1 : ℝ) / 2)) * I_bd := fun {t} ht ↦ by
    have hreal : (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
        C * t ^ (-(1 : ℝ) / 2) * I_bd_real := by
      refine limit_discreteChain_integral_le hsys hC hchain hB hD hsub hconv hs ht hFm x
        fun m ↦ ?_
      have hdt : 0 < t / (2 : ℝ) ^ m := by positivity
      have hss_pos : ∀ u ∈ List.replicate (2 ^ m) (t / (2 : ℝ) ^ m), 0 < u :=
        fun _ hu ↦ (List.mem_replicate.mp hu).2.symm ▸ hdt
      have hss_sum : (List.replicate (2 ^ m) (t / (2 : ℝ) ^ m)).sum ≤ t := by
        rw [List.sum_replicate, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_div_cancel₀ t (by positivity)]
      calc (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω})
          ≤ (prob x).real (F' ∩ stayEvent X D s (List.replicate (2 ^ m) (t / (2 : ℝ) ^ m))) :=
            prob_exitTime_gt_le_stayEvent hsys hD hs hss_pos hss_sum x
        _ = ∫ ω in F', discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) (X s ω) volume
              ∂(prob x) := by
            rw [markov_pastSigma_stayEvent_real hsys hs hF'_past hD.measurableSet hss_pos x]
            rfl
    rw [hI_bd_eq, ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg ht.le _)),
      ← ENNReal.ofReal_toReal (measure_ne_top (prob x) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsurv_large : ∀ (n : ℕ) {t : ℝ}, ((n : ℝ) + 1) * T < t →
      (prob x) (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
        ENNReal.ofReal (θ ^ n * C * T ^ (-(1 : ℝ) / 2)) * I_bd := fun n {t} hnt ↦ by
    have hθn_pos : 0 < θ ^ n := pow_pos hθ0 n
    have hreal_div :
        (θ ^ n)⁻¹ * (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
          C * T ^ (-(1 : ℝ) / 2) * I_bd_real := by
      refine limit_discreteChain_integral_le hsys hC hchain hB hD hsub hconv hs hT hFm x
        fun m ↦ ?_
      have hdt : 0 < T / (2 : ℝ) ^ m := by positivity
      let ss1 : List ℝ := List.replicate (2 ^ m) (T / (2 : ℝ) ^ m)
      let ss2 : List ℝ := List.replicate n T
      have hss1_ne : ss1 ≠ [] := by simp [ss1]
      have hss1_pos : ∀ u ∈ ss1, 0 < u := fun _ hu ↦ (List.mem_replicate.mp hu).2.symm ▸ hdt
      have hss2_pos : ∀ u ∈ ss2, 0 < u := fun _ hu ↦ (List.mem_replicate.mp hu).2.symm ▸ hT
      have hss_pos : ∀ u ∈ ss1 ++ ss2, 0 < u := fun u hu ↦
        (List.mem_append.mp hu).elim (hss1_pos u) (hss2_pos u)
      have hss_sum : (ss1 ++ ss2).sum ≤ t := by
        rw [List.sum_append, List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ T (by positivity)]
        linarith
      have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
      have hint_app : IntegrableOn
          (fun ω ↦ multiTimeChainIntegral p D (ss1 ++ ss2) (X s ω) volume) F' (prob x) := by
        refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _)).mono'
          ((measurable_multiTimeChainIntegral (μ := volume) hp.measurable D _).comp
            (hsys.measurable_X hs)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (multiTimeChainIntegral_nonneg
          (fun _ hr a b ↦ hp.nonneg hr a b) D volume hss_pos _)]
        exact multiTimeChainIntegral_le_one hp.measurable (fun _ hr a b ↦ hp.nonneg hr a b)
          (fun _ hr a ↦ hp.integrable hr a) (fun _ hr a ↦ ambient_integral_le_one hsys hr a)
          hD.measurableSet hss_pos _
      have hint_ss1 : IntegrableOn
          (fun ω ↦ multiTimeChainIntegral p D ss1 (X s ω) volume) F' (prob x) := by
        refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _)).mono'
          ((measurable_multiTimeChainIntegral (μ := volume) hp.measurable D _).comp
            (hsys.measurable_X hs)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (multiTimeChainIntegral_nonneg
          (fun _ hr a b ↦ hp.nonneg hr a b) D volume hss1_pos _)]
        exact multiTimeChainIntegral_le_one hp.measurable (fun _ hr a b ↦ hp.nonneg hr a b)
          (fun _ hr a ↦ hp.integrable hr a) (fun _ hr a ↦ ambient_integral_le_one hsys hr a)
          hD.measurableSet hss1_pos _
      have hprob_le : (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
          θ ^ n * ∫ ω in F',
            discreteChainIntegral p D (T / (2 : ℝ) ^ m) (2 ^ m) (X s ω) volume ∂(prob x) :=
        calc (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω})
            ≤ (prob x).real (F' ∩ stayEvent X D s (ss1 ++ ss2)) :=
              prob_exitTime_gt_le_stayEvent hsys hD hs hss_pos hss_sum x
          _ = ∫ ω in F', multiTimeChainIntegral p D (ss1 ++ ss2) (X s ω) volume ∂(prob x) :=
              markov_pastSigma_stayEvent_real hsys hs hF'_past hD.measurableSet hss_pos x
          _ ≤ ∫ ω in F', θ ^ n * multiTimeChainIntegral p D ss1 (X s ω) volume ∂(prob x) :=
              setIntegral_mono_on hint_app (hint_ss1.const_mul _)
                (pastSigma_le hsys s _ hF'_past) fun ω _ ↦
                  hball hB hD hsub hss1_ne hss1_pos n (X s ω)
          _ = θ ^ n * ∫ ω in F', discreteChainIntegral p D (T / (2 : ℝ) ^ m) (2 ^ m) (X s ω)
                volume ∂(prob x) := by
              rw [integral_const_mul]; rfl
      calc (θ ^ n)⁻¹ * (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω})
          ≤ (θ ^ n)⁻¹ * (θ ^ n * ∫ ω in F',
              discreteChainIntegral p D (T / (2 : ℝ) ^ m) (2 ^ m) (X s ω) volume ∂(prob x)) :=
            mul_le_mul_of_nonneg_left hprob_le (inv_nonneg.mpr hθn_pos.le)
        _ = ∫ ω in F', discreteChainIntegral p D (T / (2 : ℝ) ^ m) (2 ^ m) (X s ω) volume
              ∂(prob x) := inv_mul_cancel_left₀ hθn_pos.ne' _
    have hreal : (prob x).real (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) ≤
        θ ^ n * C * T ^ (-(1 : ℝ) / 2) * I_bd_real := by
      have hmul := mul_le_mul_of_nonneg_left hreal_div hθn_pos.le
      rw [mul_inv_cancel_left₀ hθn_pos.ne'] at hmul
      linarith
    rw [hI_bd_eq, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hθn_pos.le hC.le)
        (Real.rpow_nonneg hT.le _)), ← ENNReal.ofReal_toReal (measure_ne_top (prob x) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  let μF : Measure Ω := (prob x).restrict F
  let f : Ω → ℝ := fun ω ↦ (exitTime D ω - ENNReal.ofReal s).toReal
  have hf_meas : Measurable f :=
    ((hsys.measurable_exitTime hD).sub measurable_const).ennreal_toReal
  have hfin_ae : ∀ᵐ ω ∂μF, exitTime D ω < ⊤ :=
    ae_restrict_of_ae (hsys.ae_exitTime_lt_top hD hD_bdd x)
  have hlhs_eq : ∫⁻ ω in F, (exitTime D ω - ENNReal.ofReal s) ^ q ∂(prob x) =
      ∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂μF := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin_ae] with ω hfin
    have hsub_ne : exitTime D ω - ENNReal.ofReal s ≠ ⊤ :=
      (lt_of_le_of_lt tsub_le_self hfin).ne
    dsimp only [f]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
      ENNReal.ofReal_toReal hsub_ne]
  have hmeas_lt_eq : ∀ {t : ℝ}, 0 < t →
      μF {ω | t < f ω} = (prob x) (F ∩ {ω | ENNReal.ofReal (s + t) < exitTime D ω}) := by
    intro t ht
    have hset_ae : ({ω | t < f ω} : Set Ω) =ᵐ[μF]
        {ω | ENNReal.ofReal (s + t) < exitTime D ω} := by
      filter_upwards [hfin_ae] with ω hfin
      simp only [f]
      have hτ_eq : exitTime D ω = ENNReal.ofReal (exitTime D ω).toReal :=
        (ENNReal.ofReal_toReal hfin.ne).symm
      rw [hτ_eq, ← ENNReal.ofReal_sub _ hs]
      rcases le_or_gt (exitTime D ω).toReal s with hle | hgt
      · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle), ENNReal.toReal_zero]
        exact ⟨fun h ↦ absurd h (not_lt.mpr ht.le),
          fun h ↦ absurd h (not_lt.mpr (ENNReal.ofReal_le_ofReal (by linarith)))⟩
      · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hgt.le),
          ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hs hgt)]
        constructor <;> intro h <;> linarith
    rw [measure_congr hset_ae, Measure.restrict_apply
      (measurableSet_lt measurable_const (hsys.measurable_exitTime hD)), Set.inter_comm]
  rw [hlhs_eq]
  exact lintegral_layer_cake_tail_bound μF hf_meas (fun _ ↦ ENNReal.toReal_nonneg)
    hC hθ0 hθ1 hT hq I_bd
    (fun {t} ht ↦ (hmeas_lt_eq ht).symm ▸ hsurv_small ht)
    (fun n {t} hnt ↦ (hmeas_lt_eq (lt_trans (by positivity) hnt)).symm ▸ hsurv_large n hnt)

end PastSigmaMarkovAndMoment

/-! ### 2. Dyadic Strong Markov Partition and Main Convex Exit-Moment Theorem -/

section DyadicStrongMarkov

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private noncomputable def dyadicTime (n k : ℕ) : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ n

private lemma dyadicTime_pos (n k : ℕ) : 0 < dyadicTime n k := by
  unfold dyadicTime; positivity

private lemma dyadicTime_mono (n : ℕ) : Monotone (dyadicTime n) := fun k₁ k₂ h ↦ by
  unfold dyadicTime
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) (by positivity)

private lemma lintegral_ennrealAbsDiff_rpow_le_add_eta
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B q C_mom : ℝ} (hB : 0 < B) (hq : 1 ≤ q) (hCmom : 0 < C_mom)
    {D G : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hsub : D ⊆ Metric.ball 0 B) (hG : IsOpen G)
    (x : EuclideanSpace ℝ (Fin d))
    (hmom : ∀ {s : ℝ} (_ : 0 ≤ s) {F : Set Ω} (_ : MeasurableSet[pastSigma X s] F),
      ∫⁻ ω in F, (exitTime D ω - ENNReal.ofReal s) ^ q ∂(prob x) ≤
        ENNReal.ofReal C_mom *
          ∫⁻ ω in F, ENNReal.ofReal (boundaryDist D (X s ω) ^ (α / 2)) ∂(prob x))
    {η : ℝ} (hη : 0 < η) :
    ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
      ENNReal.ofReal (C_mom * (boundaryDistSup D (D \ G) + η) ^ (α / 2)) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  have hDc : Dᶜ.Nonempty := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      nontrivial_euclideanSpace_of_one_le hsys.one_le_dim
    obtain ⟨v, hv⟩ := exists_norm_eq (E := EuclideanSpace ℝ (Fin d)) hB.le
    exact ⟨v, fun hvD ↦ by
      have hlt : ‖v‖ < B := by simpa [Metric.mem_ball, dist_zero_right] using hsub hvD
      linarith⟩
  have hα_pos : 0 < α := hsys.alpha_pos
  set d₀ : ℝ := boundaryDistSup D (D \ G)
  have hd₀_nn : 0 ≤ d₀ := boundaryDistSup_nonneg D (D \ G)
  let O : Set (EuclideanSpace ℝ (Fin d)) := {y | boundaryDist (D ∩ G) y < η}
  have hO_open : IsOpen O := isOpen_lt (continuous_boundaryDist (D ∩ G)) continuous_const
  have hcompl_sub_O : (D ∩ G)ᶜ ⊆ O := fun y hy ↦ by
    change boundaryDist (D ∩ G) y < η
    rw [boundaryDist_eq_zero_of_notMem hy]; exact hη
  have hclosure_O : ∀ y ∈ closure O, boundaryDist D y ≤ d₀ + η := by
    have hO_le : O ⊆ {y | boundaryDist D y ≤ d₀ + η} := fun y hy ↦ by
      change boundaryDist D y ≤ d₀ + η
      by_cases hyD : y ∈ D
      · have hle := boundaryDist_sub_inter_le_boundaryDistSup hD_bdd hDc G y
        have hyO : boundaryDist (D ∩ G) y < η := hy
        linarith
      · rw [boundaryDist_eq_zero_of_notMem hyD]; linarith
    exact closure_minimal hO_le (isClosed_le (continuous_boundaryDist D) continuous_const)
  let H_O : Ω → ℝ≥0∞ := fun ω ↦
    sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X u ω ∈ O}
  let E : ℕ → ℕ → Set Ω := fun n k ↦
    {ω | ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) < dyadicTime n k ∧ X (r : ℝ) ω ∈ O}
  let F : ℕ → ℕ → Set Ω := fun n k ↦ match k with
    | 0 => E n 0
    | k + 1 => E n (k + 1) \ E n k
  have hE_mono : ∀ n, Monotone (E n) := fun n k₁ k₂ hle ω ⟨r, hr0, hrlt, hrO⟩ ↦
    ⟨r, hr0, lt_of_lt_of_le hrlt (dyadicTime_mono n hle), hrO⟩
  have hF_disj : ∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (F n k₁) (F n k₂) :=
    fun n k₁ k₂ hne ↦ by
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.2 ?_
    have hsub1 : F n k₁ ⊆ E n k₁ := by
      cases k₁ with
      | zero => exact Subset.rfl
      | succ _ => exact Set.sdiff_subset
    exact hE_mono n (by omega : k₁ ≤ k) (hsub1 h1)
  have hE_past : ∀ n k, MeasurableSet[pastSigma X (dyadicTime n k)] (E n k) := fun n k ↦ by
    have heq : E n k = ⋃ r : ℚ, ⋃ (_ : 0 ≤ (r : ℝ) ∧ (r : ℝ) < dyadicTime n k),
        X (r : ℝ) ⁻¹' O := by ext ω; simp [E, and_assoc]
    rw [heq]
    refine @MeasurableSet.iUnion Ω ℚ (pastSigma X (dyadicTime n k)) _ _ fun r ↦
      @MeasurableSet.iUnion Ω (0 ≤ (r : ℝ) ∧ (r : ℝ) < dyadicTime n k)
        (pastSigma X (dyadicTime n k)) _ _ fun hr ↦ ?_
    exact measurable_X_pastSigma X hr.1 hr.2.le hO_open.measurableSet
  have hF_past : ∀ n k, MeasurableSet[pastSigma X (dyadicTime n k)] (F n k) := fun n k ↦ by
    cases k with
    | zero => exact hE_past n 0
    | succ k =>
        exact (hE_past n (k + 1)).diff
          (pastSigma_mono X (dyadicTime_mono n (Nat.le_succ k)) _ (hE_past n k))
  have hF_meas : ∀ n k, MeasurableSet (F n k) := fun n k ↦
    pastSigma_le hsys (dyadicTime n k) _ (hF_past n k)
  let diffPow : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ∑' k : ℕ, (F n k).indicator
      (fun ω ↦ (exitTime D ω - ENNReal.ofReal (dyadicTime n k)) ^ q) ω
  let gENN : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ∑' k : ℕ, (F n k).indicator
      (fun ω ↦ ENNReal.ofReal (boundaryDist D (X (dyadicTime n k) ω) ^ (α / 2))) ω
  let gReal : ℕ → Ω → ℝ := fun n ω ↦ (gENN n ω).toReal
  have hdiff_term_meas : ∀ n k, Measurable fun ω ↦ (F n k).indicator
      (fun ω ↦ (exitTime D ω - ENNReal.ofReal (dyadicTime n k)) ^ q) ω := fun n k ↦
    (((hsys.measurable_exitTime hD).sub measurable_const).pow_const q).indicator (hF_meas n k)
  have hgENN_term_meas : ∀ n k, Measurable fun ω ↦ (F n k).indicator
      (fun ω ↦ ENNReal.ofReal (boundaryDist D (X (dyadicTime n k) ω) ^ (α / 2))) ω :=
    fun n k ↦
    (ENNReal.measurable_ofReal.comp
      (((Real.continuous_rpow_const (by positivity : 0 ≤ α / 2)).comp
        (continuous_boundaryDist D)).measurable.comp
        (hsys.measurable_X (dyadicTime_pos n k).le))).indicator (hF_meas n k)
  have hdiff_meas : ∀ n, Measurable (diffPow n) := fun n ↦ Measurable.tsum (hdiff_term_meas n)
  have hgENN_meas : ∀ n, Measurable (gENN n) := fun n ↦ Measurable.tsum (hgENN_term_meas n)
  have hgReal_meas : ∀ n, Measurable (gReal n) := fun n ↦ (hgENN_meas n).ennreal_toReal
  have hgENN_le : ∀ n ω, gENN n ω ≤ ENNReal.ofReal ((2 * B) ^ (α / 2)) := fun n ω ↦ by
    by_cases hex : ∃ k, ω ∈ F n k
    · rcases hex with ⟨k, hk⟩
      have hsingle : gENN n ω =
          ENNReal.ofReal (boundaryDist D (X (dyadicTime n k) ω) ^ (α / 2)) := by
        dsimp only [gENN]
        rw [tsum_eq_single k fun j hj ↦
          Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj n hj.symm) hk) _]
        exact Set.indicator_of_mem hk _
      rw [hsingle]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (boundaryDist_nonneg D _)
        (boundaryDist_le_two_mul_ball hsys.one_le_dim hB hsub _) (by positivity))
    · push Not at hex
      have hzero : gENN n ω = 0 := by
        dsimp only [gENN]
        rw [tsum_congr fun k ↦ Set.indicator_of_notMem (hex k) _, tsum_zero]
      rw [hzero]; exact zero_le
  have hgENN_eq_ofReal : ∀ n ω, gENN n ω = ENNReal.ofReal (gReal n ω) := fun n ω ↦
    (ENNReal.ofReal_toReal (lt_of_le_of_lt (hgENN_le n ω) ENNReal.ofReal_lt_top).ne).symm
  have hgReal_bound : ∀ n ω, ‖gReal n ω‖ ≤ (2 * B) ^ (α / 2) := fun n ω ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgENN_le n ω)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hstep_n : ∀ n : ℕ, ∫⁻ ω, diffPow n ω ∂(prob x) ≤
      ENNReal.ofReal C_mom * ENNReal.ofReal (∫ ω, gReal n ω ∂(prob x)) := fun n ↦ by
    have hgReal_int : Integrable (gReal n) (prob x) :=
      (integrable_const ((2 * B) ^ (α / 2))).mono' (hgReal_meas n).aestronglyMeasurable
        (ae_of_all _ (hgReal_bound n))
    have hlhs_tsum : ∫⁻ ω, diffPow n ω ∂(prob x) =
        ∑' k : ℕ, ∫⁻ ω in F n k,
          (exitTime D ω - ENNReal.ofReal (dyadicTime n k)) ^ q ∂(prob x) := by
      dsimp only [diffPow]
      rw [lintegral_tsum fun k ↦ (hdiff_term_meas n k).aemeasurable]
      exact tsum_congr fun k ↦ lintegral_indicator (hF_meas n k) _
    have hrhs_tsum : ∫⁻ ω, gENN n ω ∂(prob x) =
        ∑' k : ℕ, ∫⁻ ω in F n k,
          ENNReal.ofReal (boundaryDist D (X (dyadicTime n k) ω) ^ (α / 2)) ∂(prob x) := by
      dsimp only [gENN]
      rw [lintegral_tsum fun k ↦ (hgENN_term_meas n k).aemeasurable]
      exact tsum_congr fun k ↦ lintegral_indicator (hF_meas n k) _
    calc ∫⁻ ω, diffPow n ω ∂(prob x)
        = ∑' k : ℕ, ∫⁻ ω in F n k,
            (exitTime D ω - ENNReal.ofReal (dyadicTime n k)) ^ q ∂(prob x) := hlhs_tsum
      _ ≤ ∑' k : ℕ, ENNReal.ofReal C_mom * ∫⁻ ω in F n k,
            ENNReal.ofReal (boundaryDist D (X (dyadicTime n k) ω) ^ (α / 2)) ∂(prob x) :=
          tsum_le_tsum fun k ↦ hmom (dyadicTime_pos n k).le (hF_past n k)
      _ = ENNReal.ofReal C_mom * ∫⁻ ω, gENN n ω ∂(prob x) := by
          rw [ENNReal.tsum_mul_left, hrhs_tsum]
      _ = ENNReal.ofReal C_mom * ENNReal.ofReal (∫ ω, gReal n ω ∂(prob x)) := by
          congr 1
          simp_rw [hgENN_eq_ofReal n]
          exact (ofReal_integral_eq_lintegral_ofReal hgReal_int
            (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  let fLim : Ω → ℝ := fun ω ↦ boundaryDist D (X (H_O ω).toReal ω) ^ (α / 2)
  have hgood_ae : ∀ᵐ ω ∂(prob x),
      ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ≤
        liminf (fun n ↦ diffPow n ω) atTop ∧
      Tendsto (fun n ↦ gReal n ω) atTop (nhds (fLim ω)) ∧
      fLim ω ≤ (d₀ + η) ^ (α / 2) := by
    filter_upwards [hsys.ae_start_rightCont x, hsys.ae_exitTime_eq_sInf hD x,
      hsys.ae_exitTime_eq_sInf (hD.inter hG) x, hsys.ae_exitTime_lt_top hD hD_bdd x] with
      ω ⟨_, hrc⟩ hτD hτDG hτD_fin
    have hH_le_DG : H_O ω ≤ exitTime (D ∩ G) ω := by
      rw [hτDG]
      exact sInf_le_sInf fun r ⟨u, hu, hr, hnot⟩ ↦ ⟨u, hu, hr, hcompl_sub_O hnot⟩
    have hDG_le_D : exitTime (D ∩ G) ω ≤ exitTime D ω := by
      rw [hτDG, hτD]
      exact sInf_le_sInf fun r ⟨u, hu, hr, hnot⟩ ↦ ⟨u, hu, hr, fun h ↦ hnot h.1⟩
    have hH_fin : H_O ω < ⊤ := lt_of_le_of_lt (hH_le_DG.trans hDG_le_D) hτD_fin
    set τ₀ : ℝ := (H_O ω).toReal
    have hτ₀_nn : 0 ≤ τ₀ := ENNReal.toReal_nonneg
    have hH_eq : H_O ω = ENNReal.ofReal τ₀ := (ENNReal.ofReal_toReal hH_fin.ne).symm
    have hE_iff : ∀ {s : ℝ}, 0 < s →
        (H_O ω < ENNReal.ofReal s ↔
          ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) < s ∧ X (r : ℝ) ω ∈ O) := by
      intro s hs
      constructor
      · intro hlt
        obtain ⟨r₀, ⟨u, hu0, rfl, huO⟩, hult⟩ := sInf_lt_iff.mp hlt
        have hu_lt : u < s := (ENNReal.ofReal_lt_ofReal_iff hs).mp hult
        have hnhds : {v | X v ω ∈ O} ∈ nhdsWithin u (Ici u) :=
          hrc u hu0 (hO_open.mem_nhds huO)
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
        obtain ⟨q_rat, hq1, hq2⟩ :=
          exists_rat_btwn (lt_min hu_lt (lt_add_of_pos_right u hδ_pos))
        refine ⟨q_rat, by linarith, lt_of_lt_of_le hq2 (min_le_left _ _), ?_⟩
        refine hδ_ball ⟨?_, hq1.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
        linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]
      · rintro ⟨r, hr0, hrlt, hrO⟩
        exact lt_of_le_of_lt (sInf_le ⟨(r : ℝ), hr0, rfl, hrO⟩)
          ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hrlt)
    have hclosure_hit : X τ₀ ω ∈ closure O := by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hnhds : {v | X v ω ∈ U} ∈ nhdsWithin τ₀ (Ici τ₀) :=
        hrc τ₀ hτ₀_nn hU
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      have hlt : H_O ω < ENNReal.ofReal (τ₀ + ε) := by
        rw [hH_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨r₀, ⟨u, hu0, rfl, huO⟩, hult⟩ := sInf_lt_iff.mp hlt
      have hu_lt : u < τ₀ + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hult
      have hu_ge : τ₀ ≤ u := by
        have hle : ENNReal.ofReal τ₀ ≤ ENNReal.ofReal u :=
          hH_eq ▸ sInf_le ⟨u, hu0, rfl, huO⟩
        exact (ENNReal.ofReal_le_ofReal_iff hu0).mp hle
      refine ⟨X u ω, ?_, huO⟩
      refine hε_ball ⟨?_, hu_ge⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]
      linarith
    let kn : ℕ → ℕ := fun n ↦ Nat.floor (τ₀ * (2 : ℝ) ^ n)
    have hmem_F : ∀ n, ω ∈ F n (kn n) := fun n ↦ by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt_kn : τ₀ < dyadicTime n (kn n) := by
        unfold dyadicTime
        rw [lt_div_iff₀ hpow_pos]
        exact Nat.lt_floor_add_one (τ₀ * (2 : ℝ) ^ n)
      have hmem_E : ω ∈ E n (kn n) :=
        (hE_iff (dyadicTime_pos n (kn n))).mp
          (hH_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (dyadicTime_pos n (kn n))).mpr hlt_kn)
      cases hk : kn n with
      | zero => simpa [F, hk] using hmem_E
      | succ k' =>
          refine ⟨by simpa [hk] using hmem_E, fun hprev ↦ ?_⟩
          have hlt_prev := (hE_iff (dyadicTime_pos n k')).mpr hprev
          rw [hH_eq, ENNReal.ofReal_lt_ofReal_iff (dyadicTime_pos n k')] at hlt_prev
          have hle_k' : dyadicTime n k' ≤ τ₀ := by
            unfold dyadicTime
            rw [div_le_iff₀ hpow_pos]
            have hfl : (kn n : ℝ) ≤ τ₀ * (2 : ℝ) ^ n :=
              Nat.floor_le (mul_nonneg hτ₀_nn hpow_pos.le)
            rw [hk] at hfl
            simpa only [Nat.cast_add, Nat.cast_one] using hfl
          linarith
    have ht_ge : ∀ n, τ₀ ≤ dyadicTime n (kn n) := fun n ↦ by
      unfold dyadicTime
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      exact (Nat.lt_floor_add_one _).le
    have ht_le : ∀ n, dyadicTime n (kn n) ≤ τ₀ + ((2 : ℝ) ^ n)⁻¹ := fun n ↦ by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      unfold dyadicTime
      rw [div_le_iff₀ hpow_pos, add_mul, inv_mul_cancel₀ hpow_pos.ne']
      linarith [Nat.floor_le (mul_nonneg hτ₀_nn hpow_pos.le)]
    have ht_tend :
        Tendsto (fun n ↦ dyadicTime n (kn n)) atTop (nhdsWithin τ₀ (Ici τ₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall ht_ge)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ht_ge ht_le
      simpa only [add_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add τ₀
    have hdiff_eq : ∀ n, diffPow n ω =
        (exitTime D ω - ENNReal.ofReal (dyadicTime n (kn n))) ^ q := fun n ↦ by
      dsimp only [diffPow]
      rw [tsum_eq_single (kn n) fun j hj ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj n hj.symm) (hmem_F n)) _]
      exact Set.indicator_of_mem (hmem_F n) _
    have hgReal_eq : ∀ n, gReal n ω =
        boundaryDist D (X (dyadicTime n (kn n)) ω) ^ (α / 2) := fun n ↦ by
      have hg_single : gENN n ω =
          ENNReal.ofReal (boundaryDist D (X (dyadicTime n (kn n)) ω) ^ (α / 2)) := by
        dsimp only [gENN]
        rw [tsum_eq_single (kn n) fun j hj ↦
          Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj n hj.symm) (hmem_F n)) _]
        exact Set.indicator_of_mem (hmem_F n) _
      dsimp only [gReal]
      rw [hg_single, ENNReal.toReal_ofReal (Real.rpow_nonneg (boundaryDist_nonneg D _) _)]
    have hdiff_tend :
        Tendsto (fun n ↦ diffPow n ω) atTop (nhds ((exitTime D ω - H_O ω) ^ q)) := by
      simp_rw [hdiff_eq]
      have hsub_tend : Tendsto (fun n ↦ exitTime D ω - ENNReal.ofReal (dyadicTime n (kn n)))
          atTop (nhds (exitTime D ω - H_O ω)) := by
        have hτD_eq : exitTime D ω = ENNReal.ofReal (exitTime D ω).toReal :=
          (ENNReal.ofReal_toReal hτD_fin.ne).symm
        have h1 : Tendsto (fun n ↦ ENNReal.ofReal ((exitTime D ω).toReal - dyadicTime n (kn n)))
            atTop (nhds (ENNReal.ofReal ((exitTime D ω).toReal - τ₀))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (tendsto_nhds_of_tendsto_nhdsWithin ht_tend))
        refine h1.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
        · rw [ENNReal.ofReal_sub _ (dyadicTime_pos n (kn n)).le, ← hτD_eq]
        · rw [ENNReal.ofReal_sub _ hτ₀_nn, ← hτD_eq, ← hH_eq]
      exact (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp hsub_tend
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiff_tend.liminf_eq, ennrealAbsDiff_of_ge hDG_le_D]
      exact ENNReal.rpow_le_rpow (tsub_le_tsub_left hH_le_DG _) (by linarith)
    · simp_rw [hgReal_eq]
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ α / 2)).comp
        (continuous_boundaryDist D)).continuousAt.tendsto.comp
          ((hrc τ₀ hτ₀_nn).tendsto.comp ht_tend)
    · exact Real.rpow_le_rpow (boundaryDist_nonneg D _) (hclosure_O _ hclosure_hit) (by positivity)
  have hfLim_meas : AEStronglyMeasurable fLim (prob x) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hgReal_meas n).aestronglyMeasurable) (hgood_ae.mono fun _ h ↦ h.2.1)
  have hfLim_int : Integrable fLim (prob x) :=
    (integrable_const ((d₀ + η) ^ (α / 2))).mono' hfLim_meas
      (hgood_ae.mono fun ω h ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (boundaryDist_nonneg D _) _)]
        exact h.2.2)
  have htend_int : Tendsto (fun n ↦ ∫ ω, gReal n ω ∂(prob x)) atTop
      (nhds (∫ ω, fLim ω ∂(prob x))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ (α / 2))
      (fun n ↦ (hgReal_meas n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ (hgReal_bound n)) (hgood_ae.mono fun _ h ↦ h.2.1)
  have htend_rhs :
      Tendsto (fun n ↦ ENNReal.ofReal C_mom * ENNReal.ofReal (∫ ω, gReal n ω ∂(prob x)))
        atTop (nhds (ENNReal.ofReal C_mom * ENNReal.ofReal (∫ ω, fLim ω ∂(prob x)))) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_int)
  have hint_le : ∫ ω, fLim ω ∂(prob x) ≤ (d₀ + η) ^ (α / 2) := by
    calc ∫ ω, fLim ω ∂(prob x)
        ≤ ∫ _, (d₀ + η) ^ (α / 2) ∂(prob x) :=
          integral_mono_ae hfLim_int (integrable_const _) (hgood_ae.mono fun _ h ↦ h.2.2)
      _ = (d₀ + η) ^ (α / 2) := by simp
  calc ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x)
      ≤ ∫⁻ ω, liminf (fun n ↦ diffPow n ω) atTop ∂(prob x) :=
        lintegral_mono_ae (hgood_ae.mono fun _ h ↦ h.1)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, diffPow n ω ∂(prob x)) atTop :=
        lintegral_liminf_le hdiff_meas
    _ ≤ liminf (fun n ↦ ENNReal.ofReal C_mom * ENNReal.ofReal (∫ ω, gReal n ω ∂(prob x)))
          atTop := Filter.liminf_le_liminf (Eventually.of_forall hstep_n)
    _ = ENNReal.ofReal C_mom * ENNReal.ofReal (∫ ω, fLim ω ∂(prob x)) := htend_rhs.liminf_eq
    _ ≤ ENNReal.ofReal C_mom * ENNReal.ofReal ((d₀ + η) ^ (α / 2)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hint_le)
    _ = ENNReal.ofReal (C_mom * (d₀ + η) ^ (α / 2)) := (ENNReal.ofReal_mul hCmom.le).symm

/-- Uniform $L^q$ ($q \ge 1$) exit-time perturbation bound on bounded open convex domains
$D \subseteq B(0, B)$ for any isotropic $\alpha$-stable or Brownian exit process
($0 < \alpha \le 2$, $d \ge 1$). -/
public theorem IsIsotropicStableExitProcess.exists_convex_exitMoment_rpow_bound
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B q : ℝ} (hB : 0 < B) (hq : 1 ≤ q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G →
        ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ (α / 2)) := by
  obtain ⟨C, θ, hC, hθ0, hθ1, hchain, hball⟩ := hsys.exists_convex_chain_bounds
  obtain ⟨C_mom, hCmom, hmom⟩ :=
    lintegral_sub_rpow_pastSigma_le hsys hC hθ0 hθ1 hchain hball hB hq
  refine ⟨C_mom, hCmom, fun {D} hD hsub hconv {G} hG x _ ↦ ?_⟩
  have hα_pos : 0 < α := hsys.alpha_pos
  have h_eta : ∀ j : ℕ,
      ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
        ENNReal.ofReal (C_mom * (boundaryDistSup D (D \ G) + ((j : ℝ) + 1)⁻¹) ^ (α / 2)) :=
    fun j ↦ lintegral_ennrealAbsDiff_rpow_le_add_eta hsys hB hq hCmom hD hsub hG x
      (fun {s} hs {F} hF ↦ hmom hD hsub hconv x hs hF) (by positivity)
  have htend_inv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun j ↦ by rw [one_div]
  have htend_rhs : Tendsto
      (fun j : ℕ ↦ ENNReal.ofReal
        (C_mom * (boundaryDistSup D (D \ G) + ((j : ℝ) + 1)⁻¹) ^ (α / 2)))
      atTop (nhds (ENNReal.ofReal (C_mom * boundaryDistSup D (D \ G) ^ (α / 2)))) := by
    have hcont : Continuous (fun r : ℝ ↦
        ENNReal.ofReal (C_mom * (boundaryDistSup D (D \ G) + r) ^ (α / 2))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul
        ((Real.continuous_rpow_const (by positivity : 0 ≤ α / 2)).comp
          (continuous_const.add continuous_id)))
    simpa only [add_zero, Function.comp_def] using hcont.continuousAt.tendsto.comp htend_inv
  exact ge_of_tendsto htend_rhs (Eventually.of_forall h_eta)

end DyadicStrongMarkov

end ProbabilityTheory
