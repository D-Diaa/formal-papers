module

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift
public import PaperLib.Probability.ContactProcessPhaseTransition.PlanarBarrier
public import PaperLib.Probability.ContactProcessPhaseTransition.EdgeSpeed
public import PaperLib.Probability.ContactProcessPhaseTransition.SpeedPositivity

import PaperLib.Probability.ContactProcessPhaseTransition.InfectionRay

/-!
# Spatial Coordinate Independence, Box Open Paths, and Single Launcher Event

Spatial coordinate independence for the graphical product measure, box-confined Harris open
paths `HasOpenPathIn` with planar crossing and finite-path embedding, and the single
launcher lemma driven by positive asymptotic edge speed.

## Main declarations
- `ProbabilityTheory.dependsOnCoords`,
  `ProbabilityTheory.measure_iInter_eq_prod_of_disjoint_coords`.
- `ProbabilityTheory.boxGraph`, `ProbabilityTheory.HasOpenPathIn`, `ProbabilityTheory.boxCoords`,
  `ProbabilityTheory.HasOpenPathIn.cross`, `ProbabilityTheory.hasOpenPathIn_to_pathGraph`.
- `ProbabilityTheory.launcherEvent`, `ProbabilityTheory.measurableSet_launcherEvent`,
  `ProbabilityTheory.tendsto_measureReal_launcherEvent_compl`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter SimpleGraph
open scoped Topology ENNReal NNReal

section CoordinateIndependence

/-- A set of graphical samples depends only on coordinates in the finite set `F`. -/
def dependsOnCoords (F : Finset (ContactStreamIndex ℤ))
    (S : Set (ContactGraphicalSample ℤ)) : Prop :=
  ∀ ω₁ ω₂ : ContactGraphicalSample ℤ,
    (∀ i ∈ F, ω₁ i = ω₂ i) → (ω₁ ∈ S ↔ ω₂ ∈ S)

/-- Definitional characterization of `dependsOnCoords`. -/
@[simp] theorem dependsOnCoords_iff {F : Finset (ContactStreamIndex ℤ)}
    {S : Set (ContactGraphicalSample ℤ)} :
    dependsOnCoords F S ↔
      ∀ ω₁ ω₂ : ContactGraphicalSample ℤ,
        (∀ i ∈ F, ω₁ i = ω₂ i) → (ω₁ ∈ S ↔ ω₂ ∈ S) :=
  Iff.rfl

private def restrictCoords (F : Finset (ContactStreamIndex ℤ))
    (ω : ContactGraphicalSample ℤ) : F → (ℕ → ℝ) :=
  fun i ↦ ω i.1

private def extendCoords (F : Finset (ContactStreamIndex ℤ))
    (f : F → (ℕ → ℝ)) : ContactGraphicalSample ℤ :=
  fun i ↦ if h : i ∈ F then f ⟨i, h⟩ else fun _ ↦ 0

private lemma measurable_restrictCoords (F : Finset (ContactStreamIndex ℤ)) :
    Measurable (restrictCoords F) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private lemma measurable_extendCoords (F : Finset (ContactStreamIndex ℤ)) :
    Measurable (extendCoords F) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i ∈ F
  · have heq : (fun f : F → (ℕ → ℝ) ↦ extendCoords F f i) = fun f ↦ f ⟨i, h⟩ := by
      funext f; simp [extendCoords, h]
    rw [heq]
    exact measurable_pi_apply (⟨i, h⟩ : F)
  · have heq : (fun f : F → (ℕ → ℝ) ↦ extendCoords F f i) = fun _ ↦ fun _ ↦ 0 := by
      funext f; simp [extendCoords, h]
    rw [heq]
    exact measurable_const

private lemma preimage_extendCoords_restrictCoords {F : Finset (ContactStreamIndex ℤ)}
    {S : Set (ContactGraphicalSample ℤ)} (hdep : dependsOnCoords F S) :
    restrictCoords F ⁻¹' (extendCoords F ⁻¹' S) = S := by
  ext ω
  exact hdep (extendCoords F (restrictCoords F ω)) ω fun i hi ↦ by
    simp [extendCoords, restrictCoords, hi]

/-- Two measurable events depending on disjoint finite coordinate sets are independent. -/
theorem measure_inter_eq_mul_of_disjoint_coords
    {F₁ F₂ : Finset (ContactStreamIndex ℤ)} {S₁ S₂ : Set (ContactGraphicalSample ℤ)}
    (hdisj : Disjoint F₁ F₂) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdep₁ : dependsOnCoords F₁ S₁) (hdep₂ : dependsOnCoords F₂ S₂) :
    contactGraphicalMeasure ℤ (S₁ ∩ S₂) =
      contactGraphicalMeasure ℤ S₁ * contactGraphicalMeasure ℤ S₂ := by
  have hi : iIndepFun (fun (i : ContactStreamIndex ℤ) (ω : ContactGraphicalSample ℤ) ↦ ω i)
      (contactGraphicalMeasure ℤ) := by
    rw [contactGraphicalMeasure_def ℤ]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hind : IndepFun (restrictCoords F₁) (restrictCoords F₂) (contactGraphicalMeasure ℤ) :=
    hi.indepFun_finset F₁ F₂ hdisj fun i ↦ measurable_pi_apply i
  have hpre₁ := preimage_extendCoords_restrictCoords hdep₁
  have hpre₂ := preimage_extendCoords_restrictCoords hdep₂
  rw [← hpre₁, ← hpre₂]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    (extendCoords F₁ ⁻¹' S₁) (extendCoords F₂ ⁻¹' S₂)
    (measurable_extendCoords F₁ hS₁) (measurable_extendCoords F₂ hS₂)

/-- Finite intersections of measurable events depending on pairwise disjoint finite coordinate
sets factorize into products of probabilities. -/
theorem measure_iInter_eq_prod_of_disjoint_coords {ι : Type*}
    (I : Finset ι) (F : ι → Finset (ContactStreamIndex ℤ))
    (S : ι → Set (ContactGraphicalSample ℤ))
    (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (F a) (F b))
    (hmeas : ∀ a ∈ I, MeasurableSet (S a))
    (hdep : ∀ a ∈ I, dependsOnCoords (F a) (S a)) :
    contactGraphicalMeasure ℤ (⋂ a ∈ I, S a) =
      ∏ a ∈ I, contactGraphicalMeasure ℤ (S a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have hdisjJ : ∀ b ∈ J, ∀ c ∈ J, b ≠ c → Disjoint (F b) (F c) :=
      fun b hb c hc hbc ↦ hdisj b (Finset.mem_insert_of_mem hb) c
        (Finset.mem_insert_of_mem hc) hbc
    have hmeasJ : ∀ b ∈ J, MeasurableSet (S b) :=
      fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have hdepJ : ∀ b ∈ J, dependsOnCoords (F b) (S b) :=
      fun b hb ↦ hdep b (Finset.mem_insert_of_mem hb)
    have hdisj_a : Disjoint (F a) (J.biUnion F) := by
      rw [Finset.disjoint_left]
      intro i hia hiJ
      obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hiJ
      exact Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a J) b (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))) hia hib
    have hmeas_inter : MeasurableSet (⋂ b ∈ J, S b) :=
      Finset.measurableSet_biInter J hmeasJ
    have hdep_inter : dependsOnCoords (J.biUnion F) (⋂ b ∈ J, S b) := by
      intro ω₁ ω₂ hω
      simp only [Set.mem_iInter]
      refine forall₂_congr fun b hb ↦ hdepJ b hb ω₁ ω₂ fun i hi ↦ ?_
      exact hω i (Finset.mem_biUnion.mpr ⟨b, hb, hi⟩)
    have hset : (⋂ b ∈ insert a J, S b) = S a ∩ (⋂ b ∈ J, S b) := by
      ext ω; simp
    rw [hset, Finset.prod_insert ha,
      measure_inter_eq_mul_of_disjoint_coords hdisj_a
        (hmeas a (Finset.mem_insert_self a J)) hmeas_inter
        (hdep a (Finset.mem_insert_self a J)) hdep_inter,
      ih hdisjJ hmeasJ hdepJ]

end CoordinateIndependence

section BoxPaths

/-- Induced subgraph of `intLineGraph` on `[lo, hi]`, lifted to a spanning graph on `ℤ`. -/
def boxGraph (lo hi : ℤ) : SimpleGraph ℤ where
  Adj x y := x ∈ Set.Icc lo hi ∧ y ∈ Set.Icc lo hi ∧ intLineGraph.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, intLineGraph.symm.symm _ _ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ intLineGraph.loopless.irrefl _ h.2.2⟩

/-- Adjacency characterization of `boxGraph`. -/
@[simp] theorem boxGraph_adj_iff {lo hi x y : ℤ} :
    (boxGraph lo hi).Adj x y ↔
      x ∈ Set.Icc lo hi ∧ y ∈ Set.Icc lo hi ∧ intLineGraph.Adj x y :=
  Iff.rfl

/-- Convenience predicate asserting that `E` has no recovery or height-0 arrow mark at time `t`. -/
abbrev NoMarkAt (E : HarrisEnv ℤ) (t : ℝ) : Prop :=
  (∀ u : ℤ, t ∉ E.recoveries u) ∧ (∀ u v : ℤ, (t, 0) ∉ E.arrows u v)

/-- Open path confined to vertices in `[lo, hi]`. -/
def HasOpenPathIn (E : HarrisEnv ℤ) (rate : ℝ) (lo hi : ℤ)
    (s : ℝ) (u : ℤ) (t : ℝ) (v : ℤ) : Prop :=
  u ∈ Set.Icc lo hi ∧ E.HasOpenPath (boxGraph lo hi) rate s u t v

/-- Definitional characterization of `HasOpenPathIn`. -/
@[simp] theorem hasOpenPathIn_iff {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s : ℝ} {u : ℤ} {t : ℝ} {v : ℤ} :
    HasOpenPathIn E rate lo hi s u t v ↔
      u ∈ Set.Icc lo hi ∧ E.HasOpenPath (boxGraph lo hi) rate s u t v :=
  Iff.rfl

/-- Finite set of graphical coordinates belonging to vertices and arrows inside `[lo, hi]`. -/
def boxCoords (lo hi : ℤ) : Finset (ContactStreamIndex ℤ) :=
  (Finset.Icc lo hi).image Sum.inl ∪
    ((Finset.Icc lo hi) ×ˢ (Finset.Icc lo hi)).image Sum.inr

theorem disjoint_boxCoords_of_lt {lo₁ hi₁ lo₂ hi₂ : ℤ}
    (h : hi₁ < lo₂ ∨ hi₂ < lo₁) :
    Disjoint (boxCoords lo₁ hi₁) (boxCoords lo₂ hi₂) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [boxCoords, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc] at hi1 hi2
  rcases hi1 with ⟨x₁, hx₁, rfl⟩ | ⟨⟨x₁, y₁⟩, ⟨hx₁, _⟩, rfl⟩
  · rcases hi2 with ⟨x₂, hx₂, heq⟩ | ⟨⟨_, _⟩, _, heq⟩
    · simp only [Sum.inl.injEq] at heq; omega
    · exact Sum.inr_ne_inl heq
  · rcases hi2 with ⟨_, _, heq⟩ | ⟨⟨x₂, y₂⟩, ⟨hx₂, _⟩, heq⟩
    · exact Sum.inl_ne_inr heq
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq; omega

theorem HasOpenPathIn.end_mem {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s : ℝ} {u : ℤ} {t : ℝ} {v : ℤ} (hp : HasOpenPathIn E rate lo hi s u t v) :
    v ∈ Set.Icc lo hi := by
  rcases hp with ⟨hu, hpath⟩
  induction hpath with
  | residence _ _ => exact hu
  | arrowStep _ _ _ harrow _ ih =>
    rw [HarrisEnv.hasActiveArrow_iff, boxGraph_adj_iff] at harrow
    exact ih harrow.1.2.1

theorem HasOpenPathIn.to_intLineGraph {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s : ℝ} {u : ℤ} {t : ℝ} {v : ℤ} (hp : HasOpenPathIn E rate lo hi s u t v) :
    E.HasOpenPath intLineGraph rate s u t v := by
  refine hp.2.mono ?_ le_rfl
  intro x y hxy
  exact hxy.2.2

theorem HasOpenPathIn.trans {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s m t : ℝ} {u w v : ℤ}
    (h₁ : HasOpenPathIn E rate lo hi s u m w)
    (h₂ : HasOpenPathIn E rate lo hi m w t v) :
    HasOpenPathIn E rate lo hi s u t v :=
  ⟨h₁.1, h₁.2.trans h₂.2⟩

theorem HasOpenPathIn.mono_box {E : HarrisEnv ℤ} {rate : ℝ} {lo hi lo' hi' : ℤ}
    {s : ℝ} {u : ℤ} {t : ℝ} {v : ℤ}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (hp : HasOpenPathIn E rate lo hi s u t v) :
    HasOpenPathIn E rate lo' hi' s u t v :=
  ⟨Set.Icc_subset_Icc hlo hhi hp.1,
    hp.2.mono (fun x y (h : (boxGraph lo hi).Adj x y) ↦
      ⟨Set.Icc_subset_Icc hlo hhi h.1,
        Set.Icc_subset_Icc hlo hhi h.2.1, h.2.2⟩) le_rfl⟩

theorem HasOpenPathIn.exists_mid {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s m t : ℝ} {u v : ℤ} (hp : HasOpenPathIn E rate lo hi s u t v)
    (hsm : s ≤ m) (hmt : m ≤ t) :
    ∃ w ∈ Set.Icc lo hi,
      HasOpenPathIn E rate lo hi s u m w ∧ HasOpenPathIn E rate lo hi m w t v := by
  obtain ⟨w, h₁, h₂⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hsm hmt).mp hp.2
  have hw : w ∈ Set.Icc lo hi := HasOpenPathIn.end_mem ⟨hp.1, h₁⟩
  exact ⟨w, hw, ⟨hp.1, h₁⟩, ⟨hw, h₂⟩⟩

private def restrictBoxEnv (E : HarrisEnv ℤ) (lo hi : ℤ) : HarrisEnv ℤ where
  recoveries := E.recoveries
  arrows u v := if u ∈ Set.Icc lo hi ∧ v ∈ Set.Icc lo hi then E.arrows u v else ∅

private lemma hasOpenPath_boxGraph_iff_restrictBoxEnv (E : HarrisEnv ℤ) (rate : ℝ)
    (lo hi : ℤ) (s : ℝ) (u : ℤ) (t : ℝ) (v : ℤ) :
    E.HasOpenPath (boxGraph lo hi) rate s u t v ↔
      (restrictBoxEnv E lo hi).HasOpenPath intLineGraph rate s u t v := by
  have harr_iff : ∀ a b τ,
      E.HasActiveArrow (boxGraph lo hi) rate a b τ ↔
        (restrictBoxEnv E lo hi).HasActiveArrow intLineGraph rate a b τ := fun a b τ ↦ by
    simp only [HarrisEnv.hasActiveArrow_iff, boxGraph_adj_iff, restrictBoxEnv]
    by_cases h : a ∈ Set.Icc lo hi ∧ b ∈ Set.Icc lo hi
    · rw [ite_eq_left h]
      exact ⟨fun ⟨⟨_, _, hadj⟩, hrest⟩ ↦ ⟨hadj, hrest⟩,
        fun ⟨hadj, hrest⟩ ↦ ⟨⟨h.1, h.2, hadj⟩, hrest⟩⟩
    · rw [ite_eq_right h]
      exact ⟨fun ⟨⟨ha, hb, _⟩, _⟩ ↦ False.elim (h ⟨ha, hb⟩),
        fun ⟨_, _, _, hmem⟩ ↦ False.elim hmem⟩
  constructor
  · intro hp
    induction hp with
    | residence hab hrec => exact .residence hab hrec
    | arrowStep ham hmb hrec harrow _ ih =>
      exact .arrowStep ham hmb hrec ((harr_iff _ _ _).mp harrow) ih
  · intro hp
    induction hp with
    | residence hab hrec => exact .residence hab hrec
    | arrowStep ham hmb hrec harrow _ ih =>
      exact .arrowStep ham hmb hrec ((harr_iff _ _ _).mpr harrow) ih

/-- Planar crossing for box-confined open paths. -/
theorem HasOpenPathIn.cross {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s t : ℝ} {u₁ u₂ v₁ v₂ : ℤ}
    (h₁ : HasOpenPathIn E rate lo hi s u₁ t v₁)
    (h₂ : HasOpenPathIn E rate lo hi s u₂ t v₂) (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) :
    HasOpenPathIn E rate lo hi s u₁ t v₂ ∧ HasOpenPathIn E rate lo hi s u₂ t v₁ := by
  have h1' := (hasOpenPath_boxGraph_iff_restrictBoxEnv E rate lo hi s u₁ t v₁).mp h₁.2
  have h2' := (hasOpenPath_boxGraph_iff_restrictBoxEnv E rate lo hi s u₂ t v₂).mp h₂.2
  obtain ⟨hc1, hc2⟩ := hasOpenPath_cross_left_right h1' h2' hu hv
  exact ⟨⟨h₁.1,
      (hasOpenPath_boxGraph_iff_restrictBoxEnv E rate lo hi s u₁ t v₂).mpr hc1⟩,
    ⟨h₂.1, (hasOpenPath_boxGraph_iff_restrictBoxEnv E rate lo hi s u₂ t v₁).mpr hc2⟩⟩

/-- Upgrade an unrestricted open path on `intLineGraph` to `HasOpenPathIn` whenever all
reachable intermediate vertices along it remain inside `[lo, hi]`. -/
theorem hasOpenPathIn_of_bounds {E : HarrisEnv ℤ} {rate : ℝ} {lo hi : ℤ}
    {s t : ℝ} {u v : ℤ} (hp : E.HasOpenPath intLineGraph rate s u t v)
    (hbdd : ∀ m w, s ≤ m → m ≤ t → E.HasOpenPath intLineGraph rate s u m w →
      w ∈ Set.Icc lo hi) :
    HasOpenPathIn E rate lo hi s u t v := by
  induction hp with
  | @residence a b x hab hrec =>
    have hx : x ∈ Set.Icc lo hi :=
      hbdd a x le_rfl hab (.residence le_rfl (hrec.mono le_rfl hab))
    exact ⟨hx, .residence hab hrec⟩
  | @arrowStep a m b x w z ham hmb hrec harrow hrest ih =>
    have hx : x ∈ Set.Icc lo hi :=
      hbdd a x le_rfl (ham.trans hmb) (.residence le_rfl (hrec.mono le_rfl ham))
    have hw : w ∈ Set.Icc lo hi := by
      have hmid := (HarrisEnv.hasOpenPath_iff_exists_mid le_rfl hmb).mp hrest
      obtain ⟨_, hw1, _⟩ := hmid
      have hrec_w : E.IsRecoveryFree w m m := by
        cases hw1 with
        | residence _ hr => exact hr
        | arrowStep ha' _ hr _ _ => exact hr.mono le_rfl ha'
      exact hbdd m w ham hmb (.arrowStep ham le_rfl hrec harrow (.residence le_rfl hrec_w))
    have hrest_in : HasOpenPathIn E rate lo hi m w b z :=
      ih fun r y hmr hrb hwy ↦ hbdd r y (ham.trans hmr) hrb (.arrowStep ham hmr hrec harrow hwy)
    have harrow_in : E.HasActiveArrow (boxGraph lo hi) rate x w m := by
      rw [HarrisEnv.hasActiveArrow_iff, boxGraph_adj_iff]
      rw [HarrisEnv.hasActiveArrow_iff] at harrow
      exact ⟨⟨hx, hw, harrow.1⟩, harrow.2⟩
    exact ⟨hx, .arrowStep ham hmb hrec harrow_in hrest_in.2⟩

theorem measurableSet_hasOpenPathIn (rate : ℝ) (lo hi : ℤ) (s : ℝ) (u : ℤ)
    (t : ℝ) (v : ℤ) :
    MeasurableSet {ω : ContactGraphicalSample ℤ |
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate lo hi s u t v} := by
  by_cases hu : u ∈ Set.Icc lo hi
  · have heq : {ω : ContactGraphicalSample ℤ |
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate lo hi s u t v} =
        {ω | (canonicalHarrisEnv rate ω).HasOpenPath (boxGraph lo hi) rate s u t v} := by
      ext ω; simp [hu]
    rw [heq]
    exact measurableSet_hasOpenPath (boxGraph lo hi) rate u v measurable_const measurable_const
  · have heq : {ω : ContactGraphicalSample ℤ |
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate lo hi s u t v} = ∅ := by
      ext ω; simp [hu]
    rw [heq]
    exact MeasurableSet.empty

theorem hasOpenPathIn_congr_boxCoords {rate : ℝ} {lo hi : ℤ} {s t : ℝ} {u v : ℤ}
    {ω₁ ω₂ : ContactGraphicalSample ℤ}
    (hω : ∀ i ∈ boxCoords lo hi, ω₁ i = ω₂ i) :
    HasOpenPathIn (canonicalHarrisEnv rate ω₁) rate lo hi s u t v ↔
      HasOpenPathIn (canonicalHarrisEnv rate ω₂) rate lo hi s u t v := by
  suffices h : ∀ (η₁ η₂ : ContactGraphicalSample ℤ),
      (∀ i ∈ boxCoords lo hi, η₁ i = η₂ i) →
      HasOpenPathIn (canonicalHarrisEnv rate η₁) rate lo hi s u t v →
      HasOpenPathIn (canonicalHarrisEnv rate η₂) rate lo hi s u t v by
    exact ⟨h ω₁ ω₂ hω, h ω₂ ω₁ fun i hi ↦ (hω i hi).symm⟩
  intro η₁ η₂ hη ⟨hu, hp⟩
  refine ⟨hu, ?_⟩
  induction hp with
  | @residence a b x hab hrec =>
    refine .residence hab ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hrx ↦ ?_)
    have hmem : Sum.inl x ∈ boxCoords lo hi :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (Finset.mem_Icc.mpr hu))
    have heq := hη (.inl x) hmem
    have hrx1 : τ ∈ (canonicalHarrisEnv rate η₁).recoveries x := by
      simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, heq] using hrx
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hrec τ hτ hrx1
  | @arrowStep a m b x w z ham hmb hrec harrow _ ih =>
    rw [HarrisEnv.hasActiveArrow_iff, boxGraph_adj_iff] at harrow
    have hw : w ∈ Set.Icc lo hi := harrow.1.2.1
    have hmem_x : Sum.inl x ∈ boxCoords lo hi :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (Finset.mem_Icc.mpr hu))
    have hmem_xw : Sum.inr (x, w) ∈ boxCoords lo hi :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hu, Finset.mem_Icc.mpr hw⟩))
    have hrec2 : (canonicalHarrisEnv rate η₂).IsRecoveryFree x a m := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro τ hτ hrx
      have heq := hη (.inl x) hmem_x
      have hrx1 : τ ∈ (canonicalHarrisEnv rate η₁).recoveries x := by
        simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, heq] using hrx
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hrec τ hτ hrx1
    have harr2 : (canonicalHarrisEnv rate η₂).HasActiveArrow (boxGraph lo hi) rate x w m := by
      rw [HarrisEnv.hasActiveArrow_iff, boxGraph_adj_iff]
      refine ⟨harrow.1, ?_⟩
      obtain ⟨h, hh, hmem_arr⟩ := harrow.2
      have heq := hη (.inr (x, w)) hmem_xw
      refine ⟨h, hh, ?_⟩
      simpa [mem_arrows_canonicalHarrisEnv_iff, arrowArrival_def, heq] using hmem_arr
    exact .arrowStep ham hmb hrec2 harr2 (ih hw)

theorem hasOpenPathIn_comap_add_iff (a : ℤ) (rate : ℝ) (lo hi : ℤ)
    (s : ℝ) (u : ℤ) (t : ℝ) (v : ℤ) (ω : ContactGraphicalSample ℤ) :
    HasOpenPathIn (canonicalHarrisEnv rate (comapGraphicalSample (· + a) ω))
      rate lo hi s u t v ↔
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (lo + a) (hi + a) s (u + a) t (v + a) := by
  let e : boxGraph lo hi ≃g boxGraph (lo + a) (hi + a) :=
    { toEquiv := Equiv.addRight a
      map_rel_iff' := by
        intro x y
        change (x + a ∈ Set.Icc (lo + a) (hi + a) ∧ y + a ∈ Set.Icc (lo + a) (hi + a) ∧
          intLineGraph.Adj (x + a) (y + a)) ↔
          (x ∈ Set.Icc lo hi ∧ y ∈ Set.Icc lo hi ∧ intLineGraph.Adj x y)
        simp only [Set.mem_Icc, intLineGraph_adj_iff_eq_add_or_sub]
        omega }
  have hpre := HarrisEnv.hasOpenPath_comap_iso_iff (ω := canonicalHarrisEnv rate ω)
    (rate := rate) (s := s) (t := t) (w₁ := u) (w₂ := v) e
  have hcomap : (canonicalHarrisEnv rate ω).comap (e : ℤ → ℤ) =
      canonicalHarrisEnv rate (comapGraphicalSample (· + a) ω) := by
    change (canonicalHarrisEnv rate ω).comap (· + a) = _
    exact (canonicalHarrisEnv_comapGraphicalSample (· + a) rate ω).symm
  rw [hcomap] at hpre
  simp only [hasOpenPathIn_iff, Set.mem_Icc]
  have heq : (e u = u + a ∧ e v = v + a) := ⟨rfl, rfl⟩
  rw [heq.1, heq.2] at hpre
  constructor
  · rintro ⟨hu, hp⟩; exact ⟨by omega, hpre.mp hp⟩
  · rintro ⟨hu, hp⟩; exact ⟨by omega, hpre.mpr hp⟩

theorem hasOpenPathIn_comap_neg_iff (rate : ℝ) (lo hi : ℤ)
    (s : ℝ) (u : ℤ) (t : ℝ) (v : ℤ) (ω : ContactGraphicalSample ℤ) :
    HasOpenPathIn (canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω)) rate lo hi s u t v ↔
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (-hi) (-lo) s (-u) t (-v) := by
  let e : boxGraph lo hi ≃g boxGraph (-hi) (-lo) :=
    { toEquiv := Equiv.neg ℤ
      map_rel_iff' := by
        intro x y
        change (-x ∈ Set.Icc (-hi) (-lo) ∧ -y ∈ Set.Icc (-hi) (-lo) ∧
          intLineGraph.Adj (-x) (-y)) ↔
          (x ∈ Set.Icc lo hi ∧ y ∈ Set.Icc lo hi ∧ intLineGraph.Adj x y)
        simp only [Set.mem_Icc, intLineGraph_adj_iff_eq_add_or_sub]
        omega }
  have hpre := HarrisEnv.hasOpenPath_comap_iso_iff (ω := canonicalHarrisEnv rate ω)
    (rate := rate) (s := s) (t := t) (w₁ := u) (w₂ := v) e
  have hcomap : (canonicalHarrisEnv rate ω).comap (e : ℤ → ℤ) =
      canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω) := by
    change (canonicalHarrisEnv rate ω).comap Neg.neg = _
    exact (canonicalHarrisEnv_comapGraphicalSample Neg.neg rate ω).symm
  rw [hcomap] at hpre
  simp only [hasOpenPathIn_iff, Set.mem_Icc]
  have heq : (e u = -u ∧ e v = -v) := ⟨rfl, rfl⟩
  rw [heq.1, heq.2] at hpre
  constructor
  · rintro ⟨hu, hp⟩; exact ⟨by omega, hpre.mp hp⟩
  · rintro ⟨hu, hp⟩; exact ⟨by omega, hpre.mpr hp⟩

theorem hasOpenPathIn_truncateSample_iff {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    {T : ℝ≥0} {lo hi : ℤ} {s t : ℝ} (ht : t ≤ (T : ℝ)) {u v : ℤ} :
    HasOpenPathIn (canonicalHarrisEnv rate (truncateSample rate T ω)) rate lo hi s u t v ↔
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate lo hi s u t v := by
  simp only [hasOpenPathIn_iff]
  exact and_congr_right fun _ ↦
    hasOpenPath_truncateSample_iff hrate hgood ht

theorem hasOpenPathIn_timeShiftSample_iff {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    {T : ℝ≥0} (hno : NoMarkAt (canonicalHarrisEnv rate ω) (T : ℝ))
    {lo hi : ℤ} {s t : ℝ} (hs : 0 ≤ s) {u v : ℤ} :
    HasOpenPathIn (canonicalHarrisEnv rate (timeShiftSample rate T ω)) rate lo hi s u t v ↔
      HasOpenPathIn (canonicalHarrisEnv rate ω)
        rate lo hi (s + (T : ℝ)) u (t + (T : ℝ)) v := by
  simp only [hasOpenPathIn_iff]
  rw [add_comm s (T : ℝ), add_comm t (T : ℝ)]
  exact and_congr_right fun _ ↦
    hasOpenPath_timeShiftSample_iff hrate hgood hno hs

/-- Lift a box-confined open path inside `[0, n]` onto `pathGraph (n + 1)`. -/
theorem hasOpenPathIn_to_pathGraph {rate : ℝ} {ω : HarrisEnv ℤ} {n : ℕ}
    {s t : ℝ} {u v : ℤ} (hp : HasOpenPathIn ω rate 0 (n : ℤ) s u t v) :
    ∃ (hu : 0 ≤ u ∧ u ≤ (n : ℤ)) (hv : 0 ≤ v ∧ v ≤ (n : ℤ)),
      (ω.comap (pathGraphIntEmbedding n)).HasOpenPath (pathGraph (n + 1)) rate
        s ⟨u.toNat, by omega⟩ t ⟨v.toNat, by omega⟩ := by
  have hu : 0 ≤ u ∧ u ≤ (n : ℤ) := hp.1
  have hv : 0 ≤ v ∧ v ≤ (n : ℤ) := hp.end_mem
  refine ⟨hu, hv, ?_⟩
  rcases hp with ⟨_, hpath⟩
  induction hpath with
  | @residence a b x hab hrec =>
    refine .residence hab ((HarrisEnv.isRecoveryFree_comap_iff _ _ _ _ _).mpr ?_)
    simpa only [pathGraphIntEmbedding_apply, Int.toNat_of_nonneg hu.1] using hrec
  | @arrowStep a m b x w z ham hmb hrec harrow _ ih =>
    rw [HarrisEnv.hasActiveArrow_iff, boxGraph_adj_iff] at harrow
    obtain ⟨⟨_, ⟨hw0, hwn⟩, hadj⟩, hrest_arr⟩ := harrow
    have hadj_path : (pathGraph (n + 1)).Adj ⟨x.toNat, by omega⟩ ⟨w.toNat, by omega⟩ := by
      have h1 := (intLineGraph_adj_iff_eq_add_or_sub x w).mp hadj
      have hx_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hu.1
      have hw_eq : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw0
      rw [pathGraph_adj]; dsimp only; omega
    have harr_path : (ω.comap (pathGraphIntEmbedding n)).HasActiveArrow (pathGraph (n + 1)) rate
        ⟨x.toNat, by omega⟩ ⟨w.toNat, by omega⟩ m := by
      rw [HarrisEnv.hasActiveArrow_iff]
      refine ⟨hadj_path, ?_⟩
      simpa only [HarrisEnv.comap_arrows, pathGraphIntEmbedding_apply,
        Int.toNat_of_nonneg hu.1, Int.toNat_of_nonneg hw0] using hrest_arr
    refine .arrowStep ham hmb ((HarrisEnv.isRecoveryFree_comap_iff _ _ _ _ _).mpr ?_)
      harr_path (ih ⟨hw0, hwn⟩ hv ⟨hw0, hwn⟩)
    simpa only [pathGraphIntEmbedding_apply, Int.toNat_of_nonneg hu.1] using hrec

end BoxPaths

section Launcher

/-- Single launcher event on `[0, 2 * T]` confined to `[-B, d + B]`. -/
def launcherEvent (rate : ℝ) (T d B : ℕ) : Set (ContactGraphicalSample ℤ) :=
  {ω | ∃ u ∈ Set.Icc (0 : ℤ) (d : ℤ),
    ∃ w ∈ Set.Icc (4 * (d : ℤ)) (9 * (d : ℤ)),
    ∃ v : ℤ, 13 * (d : ℤ) ≤ v ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (-(B : ℤ)) ((d : ℤ) + (B : ℤ))
        0 u (T : ℝ) w ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (-(B : ℤ)) ((d : ℤ) + (B : ℤ))
        (T : ℝ) w ((2 * T : ℕ) : ℝ) v}

theorem measurableSet_launcherEvent (rate : ℝ) (T d B : ℕ) :
    MeasurableSet (launcherEvent rate T d B) := by
  have heq : launcherEvent rate T d B =
      ⋃ u : ℤ, ⋃ (_ : u ∈ Set.Icc (0 : ℤ) (d : ℤ)),
      ⋃ w : ℤ, ⋃ (_ : w ∈ Set.Icc (4 * (d : ℤ)) (9 * (d : ℤ))),
      ⋃ v : ℤ, ⋃ (_ : 13 * (d : ℤ) ≤ v),
        ({ω | HasOpenPathIn (canonicalHarrisEnv rate ω) rate (-(B : ℤ)) ((d : ℤ) + (B : ℤ))
          0 u (T : ℝ) w} ∩
         {ω | HasOpenPathIn (canonicalHarrisEnv rate ω) rate (-(B : ℤ)) ((d : ℤ) + (B : ℤ))
          (T : ℝ) w ((2 * T : ℕ) : ℝ) v}) := by
    ext ω
    simp only [launcherEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨u, hu, w, hw, v, hv, hp1, hp2⟩ ↦ ⟨u, hu, w, hw, v, hv, hp1, hp2⟩,
      fun ⟨u, hu, w, hw, v, hv, hp1, hp2⟩ ↦ ⟨u, hu, w, hw, v, hv, hp1, hp2⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦
      (measurableSet_hasOpenPathIn rate _ _ _ _ _ _).inter
        (measurableSet_hasOpenPathIn rate _ _ _ _ _ _)

private lemma measureReal_globalSurvivalEvent_Icc_zero_ge (rate : ℝ) (m : ℕ) :
    (contactGraphicalMeasure ℤ).real
      (globalSurvivalEvent intLineGraph rate
        (Set.Icc (-(m / 2 : ℕ) : ℤ) ((m / 2 : ℕ) : ℤ))) ≤
    (contactGraphicalMeasure ℤ).real
      (globalSurvivalEvent intLineGraph rate (Set.Icc (0 : ℤ) (m : ℤ))) := by
  let h := m / 2
  have hpre := preimage_globalSurvivalEvent_comapGraphicalSample_iso
    (intLineShiftIso (h : ℤ)) rate (Set.Icc (-(h : ℤ)) (h : ℤ))
  have himg : (⇑(intLineShiftIso (h : ℤ)) '' Set.Icc (-(h : ℤ)) (h : ℤ)) =
      Set.Icc (0 : ℤ) ((2 * h : ℕ) : ℤ) := by
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hval : (intLineShiftIso (h : ℤ)) x = x + (h : ℤ) := rfl
      rw [hval]; omega
    · intro hz
      refine ⟨z - (h : ℤ), ⟨by omega, by omega⟩, ?_⟩
      change (z - (h : ℤ)) + (h : ℤ) = z
      omega
  have hshift_eq : (contactGraphicalMeasure ℤ).real
      (globalSurvivalEvent intLineGraph rate (Set.Icc (-(h : ℤ)) (h : ℤ))) =
      (contactGraphicalMeasure ℤ).real
        (globalSurvivalEvent intLineGraph rate (Set.Icc (0 : ℤ) ((2 * h : ℕ) : ℤ))) := by
    have hmp := measurePreserving_comap_add (h : ℤ)
    rw [← himg, ← hpre]
    exact (hmp.measureReal_preimage
      (measurableSet_globalSurvivalEvent intLineGraph rate _).nullMeasurableSet).symm
  rw [hshift_eq]
  refine measureReal_mono (globalSurvivalEvent_mono_set intLineGraph rate ?_)
    (measure_ne_top _ _)
  intro z hz
  simp only [Set.mem_Icc] at hz ⊢
  omega

/-- Single launcher limit lemma: for `d(T) = ⌊(2/15) * α * T⌋` and `B(T) = 2 * C * T`, the
probability of `launcherEvent rate T (d T) (B T)` tends to `1` as `T → ∞`. -/
theorem tendsto_measureReal_launcherEvent_compl {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}))
    (hα : 0 < edgeSpeed rate) {C : ℕ}
    (hC_right : ∀ m : ℕ,
      (contactGraphicalMeasure ℤ).real {ω | C * m ≤ iterBarrierRight rate m ω} ≤
        Real.exp (-(m : ℝ))) :
    Tendsto (fun T : ℕ ↦
        (contactGraphicalMeasure ℤ).real
          (launcherEvent rate T (Nat.floor ((2 / 15 : ℝ) * edgeSpeed rate * (T : ℝ)))
            (2 * C * T))ᶜ)
      atTop (𝓝 0) := by
  let P := contactGraphicalMeasure ℤ
  let α := edgeSpeed rate
  let ε := α / 30
  have hε : 0 < ε := by dsimp [ε]; linarith
  let d : ℕ → ℕ := fun T ↦ Nat.floor ((2 / 15 : ℝ) * α * (T : ℝ))
  let B : ℕ → ℕ := fun T ↦ 2 * C * T
  let E_surv : ℕ → Set (ContactGraphicalSample ℤ) := fun T ↦
    (globalSurvivalEvent intLineGraph rate (Set.Icc (0 : ℤ) (d T : ℤ)))ᶜ
  let E_dev : ℕ → Set (ContactGraphicalSample ℤ) := fun n ↦
    {ω | ε < |(halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ) - α|}
  let E_r2 : ℕ → Set (ContactGraphicalSample ℤ) := fun T ↦ E_dev (2 * T)
  let E_r1 : ℕ → Set (ContactGraphicalSample ℤ) := fun T ↦
    comapGraphicalSample (· + (d T : ℤ)) ⁻¹' E_dev T
  let E_r3 : ℕ → Set (ContactGraphicalSample ℤ) := fun T ↦
    (timeShiftSample rate (T : ℝ≥0) ∘
      comapGraphicalSample (· + (4 * (d T : ℤ)))) ⁻¹' E_dev T
  let E_barR : ℕ → Set (ContactGraphicalSample ℤ) := fun T ↦
    comapGraphicalSample (· + (d T : ℤ)) ⁻¹' {ω | B T ≤ iterBarrierRight rate (2 * T) ω}
  let E_barL : ℕ → Set (ContactGraphicalSample ℤ) := fun T ↦
    {ω | B T ≤ iterBarrierLeft rate (2 * T) ω}
  have hE_dev_meas : ∀ n, MeasurableSet (E_dev n) := fun n ↦ by
    have hm : Measurable fun ω ↦
        |(halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ) - α| :=
      continuous_abs.measurable.comp
        ((((measurable_of_countable _).comp
          (measurable_halfLineRightEdge rate 0 (n : ℝ) 0)).div_const _).sub measurable_const)
    exact measurableSet_lt measurable_const hm
  have htend_dev : Tendsto (fun n : ℕ ↦ P.real (E_dev n)) atTop (𝓝 0) :=
    tendsto_measureReal_abs_halfLineRightEdge_div_sub_gt hrate hpos hε
  have htend_d : Tendsto (fun T : ℕ ↦ d T / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨Nat.ceil (((2 * M + 4 : ℕ) : ℝ) / ((2 / 15 : ℝ) * α)) + 1, fun T hT ↦ ?_⟩
    have hpos_c : 0 < (2 / 15 : ℝ) * α := by positivity
    have hT1 : ((2 * M + 4 : ℕ) : ℝ) / ((2 / 15 : ℝ) * α) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hT)
    have hmul : ((2 * M + 4 : ℕ) : ℝ) ≤ (2 / 15 : ℝ) * α * (T : ℝ) := by
      have := (div_le_iff₀ hpos_c).mp hT1
      linarith
    have hd_ge : 2 * M + 4 ≤ d T := Nat.le_floor hmul
    omega
  have htend_surv : Tendsto (fun T : ℕ ↦ P.real (E_surv T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ ↦
        (1 : ℝ) - P.real (globalSurvivalEvent intLineGraph rate
          (Set.Icc (-(d T / 2 : ℕ) : ℤ) ((d T / 2 : ℕ) : ℤ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_contactGraphicalMeasure_real_globalSurvivalEvent_Icc hpos).comp htend_d))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) h1
    rw [probReal_compl_eq_one_sub (measurableSet_globalSurvivalEvent intLineGraph rate _)]
    linarith [measureReal_globalSurvivalEvent_Icc_zero_ge rate (d T)]
  have htend_r2 : Tendsto (fun T : ℕ ↦ P.real (E_r2 T)) atTop (𝓝 0) :=
    htend_dev.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have htend_r1 : Tendsto (fun T : ℕ ↦ P.real (E_r1 T)) atTop (𝓝 0) := by
    refine htend_dev.congr fun T ↦ ?_
    exact ((measurePreserving_comap_add (d T : ℤ)).measureReal_preimage
      (hE_dev_meas T).nullMeasurableSet).symm
  have htend_r3 : Tendsto (fun T : ℕ ↦ P.real (E_r3 T)) atTop (𝓝 0) := by
    refine htend_dev.congr fun T ↦ ?_
    have hmp := (measurePreserving_timeShiftSample (V := ℤ) rate (T : ℝ≥0)).comp
      (measurePreserving_comap_add (4 * (d T : ℤ)))
    exact (hmp.measureReal_preimage (hE_dev_meas T).nullMeasurableSet).symm
  have htend_exp : Tendsto (fun T : ℕ ↦ Real.exp (-((2 * T : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    rw [tendsto_atBot]
    intro b
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (-b), fun T hT ↦ ?_⟩
    have h1 : -b ≤ (T : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hT)
    push_cast; linarith
  have htend_barR : Tendsto (fun T : ℕ ↦ P.real (E_barR T)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) htend_exp
    have hmp := measurePreserving_comap_add (d T : ℤ)
    have hpre : P.real (E_barR T) = P.real {ω | B T ≤ iterBarrierRight rate (2 * T) ω} :=
      hmp.measureReal_preimage
        (measurable_iterBarrierRight rate (2 * T)
          (measurableSet_Ici (a := B T))).nullMeasurableSet
    rw [hpre]
    have hBeq : B T = C * (2 * T) := by dsimp [B]; ring
    rw [hBeq]
    exact hC_right (2 * T)
  have htend_barL : Tendsto (fun T : ℕ ↦ P.real (E_barL T)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) htend_exp
    have hBeq : B T = C * (2 * T) := by dsimp [B]; ring
    have h1 : E_barL T = comapGraphicalSample (Neg.neg : ℤ → ℤ) ⁻¹'
        {ω | C * (2 * T) ≤ iterBarrierRight rate (2 * T) ω} := by
      rw [show E_barL T = {ω | C * (2 * T) ≤ iterBarrierLeft rate (2 * T) ω} by
        dsimp only [E_barL]; rw [hBeq]]
      rfl
    have hpre : P.real (E_barL T) =
        P.real {ω | C * (2 * T) ≤ iterBarrierRight rate (2 * T) ω} := by
      rw [h1]
      exact measurePreserving_comap_neg.measureReal_preimage
        (measurable_iterBarrierRight rate (2 * T)
          (measurableSet_Ici (a := C * (2 * T)))).nullMeasurableSet
    rw [hpre]
    exact hC_right (2 * T)
  have htend_sum : Tendsto (fun T : ℕ ↦
      P.real (E_surv T) + P.real (E_r2 T) + P.real (E_r1 T) + P.real (E_r3 T) +
        P.real (E_barR T) + P.real (E_barL T)) atTop (𝓝 0) := by
    simpa using ((((htend_surv.add htend_r2).add htend_r1).add htend_r3).add
      htend_barR).add htend_barL
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htend_sum
  have hT0 : ∃ T₀ : ℕ, 1 ≤ T₀ ∧ (300 : ℝ) < (1 / 30 : ℝ) * α * (T₀ : ℝ) := by
    refine ⟨max 1 (Nat.ceil (9001 / α)), le_max_left _ _, ?_⟩
    have h1 : 9001 / α ≤ ((max 1 (Nat.ceil (9001 / α)) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 9001 ≤ α * ((max 1 (Nat.ceil (9001 / α)) : ℕ) : ℝ) := by
      have := (div_le_iff₀ hα).mp h1
      linarith
    linarith
  obtain ⟨T₀, hT₀_pos, hT₀_big⟩ := hT0
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_big : (300 : ℝ) < (1 / 30 : ℝ) * α * (T : ℝ) :=
    hT₀_big.trans_le (by
      have hcast : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
      nlinarith [hα])
  have hd_le : (d T : ℝ) ≤ (2 / 15 : ℝ) * α * (T : ℝ) :=
    Nat.floor_le (by positivity)
  have hd_gt : (2 / 15 : ℝ) * α * (T : ℝ) - 1 < (d T : ℝ) :=
    Nat.sub_one_lt_floor _
  have hsub_ae : (launcherEvent rate T (d T) (B T))ᶜ ≤ᵐ[P]
      (E_surv T ∪ E_r2 T ∪ E_r1 T ∪ E_r3 T ∪ E_barR T ∪ E_barL T : Set _) := by
    have hmp_d := measurePreserving_comap_add (d T : ℤ)
    have hmp_4dT := (measurePreserving_timeShiftSample (V := ℤ) rate (T : ℝ≥0)).comp
      (measurePreserving_comap_add (4 * (d T : ℤ)))
    filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
      ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg T),
      ae_halfLineRightEdge_bounds hrate (Nat.cast_nonneg (2 * T)) 0,
      ae_halfLineRightEdge_bounds hrate (Nat.cast_nonneg T) (d T : ℤ),
      hmp_4dT.quasiMeasurePreserving.ae (ae_halfLineRightEdge_bounds hrate (Nat.cast_nonneg T) 0),
      hmp_d.quasiMeasurePreserving.ae (ae_hasOpenPath_le_iterBarrierRight hrate (2 * T)),
      ae_neg_iterBarrierLeft_le_hasOpenPath hrate (2 * T)]
        with ω hgood hnoT hb2 hb1 hb3 hbr hbl
    intro hnotL
    by_contra hnotU
    simp only [Set.mem_union, not_or] at hnotU
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hnotU
    have hsurv : ω ∈ globalSurvivalEvent intLineGraph rate (Set.Icc (0 : ℤ) (d T : ℤ)) :=
      not_not.mp h1
    have hr2_dev : |(halfLineRightEdge rate 0 ((2 * T : ℕ) : ℝ) 0 ω : ℝ) /
        ((2 * T : ℕ) : ℝ) - α| ≤ ε := not_lt.mp h2
    have hr1_dev : |(halfLineRightEdge rate 0 (T : ℝ) 0
        (comapGraphicalSample (· + (d T : ℤ)) ω) : ℝ) / (T : ℝ) - α| ≤ ε := not_lt.mp h3
    have hr3_dev : |(halfLineRightEdge rate 0 (T : ℝ) 0
        (timeShiftSample rate (T : ℝ≥0)
          (comapGraphicalSample (· + (4 * (d T : ℤ))) ω)) : ℝ) / (T : ℝ) - α| ≤ ε :=
      not_lt.mp h4
    have hbarR_lt : iterBarrierRight rate (2 * T)
        (comapGraphicalSample (· + (d T : ℤ)) ω) < B T :=
      not_le.mp h5
    have hbarL_lt : iterBarrierLeft rate (2 * T) ω < B T := not_le.mp h6
    have hgood_shift : comapGraphicalSample (· + (4 * (d T : ℤ))) ω ∈
        goodGraphicalSet ℤ := by
      intro i; cases i with
      | inl x => exact hgood (.inl (x + 4 * (d T : ℤ)))
      | inr p => exact hgood (.inr (p.1 + 4 * (d T : ℤ), p.2 + 4 * (d T : ℤ)))
    have hnoT_shift : NoMarkAt
        (canonicalHarrisEnv rate (comapGraphicalSample (· + (4 * (d T : ℤ))) ω))
        ((T : ℝ≥0) : ℝ) := by
      rw [canonicalHarrisEnv_comapGraphicalSample]
      have hTc : ((T : ℝ≥0) : ℝ) = (T : ℝ) := by simp
      rw [hTc]
      exact ⟨fun x ⟨m, hm⟩ ↦ hnoT.1 (x + 4 * (d T : ℤ)) ⟨m, hm⟩,
        fun x y ⟨m, hm⟩ ↦ hnoT.2 (x + 4 * (d T : ℤ)) (y + 4 * (d T : ℤ)) ⟨m, hm⟩⟩
    have hshift1 : halfLineRightEdge rate (T : ℝ) ((2 * T : ℕ) : ℝ) (4 * (d T : ℤ)) ω =
        halfLineRightEdge rate (T : ℝ) ((2 * T : ℕ) : ℝ) 0
          (comapGraphicalSample (· + (4 * (d T : ℤ))) ω) + 4 * (d T : ℤ) := by
      simpa only [zero_add] using
        halfLineRightEdge_add rate (T : ℝ) ((2 * T : ℕ) : ℝ) 0 (4 * (d T : ℤ)) ω
    have hshift2 : halfLineRightEdge rate 0 (T : ℝ) 0
        (timeShiftSample rate (T : ℝ≥0) (comapGraphicalSample (· + (4 * (d T : ℤ))) ω)) =
        halfLineRightEdge rate (T : ℝ) ((2 * T : ℕ) : ℝ) 0
          (comapGraphicalSample (· + (4 * (d T : ℤ))) ω) := by
      have hts := halfLineRightEdge_timeShiftSample_eq hrate (t := (T : ℝ≥0))
        hgood_shift hnoT_shift (s := 0) (s' := (T : ℝ)) le_rfl 0
      have h2T_eq : ((T : ℝ≥0) : ℝ) + (T : ℝ) = ((2 * T : ℕ) : ℝ) := by
        push_cast; ring
      have h0T_eq : ((T : ℝ≥0) : ℝ) + (0 : ℝ) = (T : ℝ) := by simp
      rwa [h0T_eq, h2T_eq] at hts
    have hr2_ge : 13 * (d T : ℤ) ≤ halfLineRightEdge rate 0 ((2 * T : ℕ) : ℝ) 0 ω := by
      have hlo := (abs_sub_le_iff.mp hr2_dev).2
      have h2T : (0 : ℝ) < ((2 * T : ℕ) : ℝ) := by push_cast; linarith
      have hmul : (α - ε) * ((2 * T : ℕ) : ℝ) ≤
          (halfLineRightEdge rate 0 ((2 * T : ℕ) : ℝ) 0 ω : ℝ) := by
        have := (le_div_iff₀ h2T).mp (by linarith : α - ε ≤ _)
        linarith
      have h13 : (13 * (d T : ℤ) : ℝ) ≤ (α - ε) * ((2 * T : ℕ) : ℝ) := by
        push_cast; dsimp [ε]; nlinarith [hd_le]
      exact_mod_cast h13.trans hmul
    have hr1_le : halfLineRightEdge rate 0 (T : ℝ) (d T : ℤ) ω ≤ 9 * (d T : ℤ) := by
      have hhi := (abs_sub_le_iff.mp hr1_dev).1
      have hmul : (halfLineRightEdge rate 0 (T : ℝ) 0
          (comapGraphicalSample (· + (d T : ℤ)) ω) : ℝ) ≤ (α + ε) * (T : ℝ) := by
        have := (div_le_iff₀ hT_pos).mp (by linarith : _ ≤ α + ε)
        linarith
      have heq := halfLineRightEdge_add rate 0 (T : ℝ) 0 (d T : ℤ) ω
      simp only [zero_add] at heq
      have h9 : (halfLineRightEdge rate 0 (T : ℝ) (d T : ℤ) ω : ℝ) ≤
          (9 * (d T : ℤ) : ℝ) := by
        rw [heq]; push_cast; dsimp only [ε] at hmul; nlinarith [hd_le, hd_gt, hT_big]
      exact_mod_cast h9
    have hr3_lt : halfLineRightEdge rate (T : ℝ) ((2 * T : ℕ) : ℝ) (4 * (d T : ℤ)) ω <
        13 * (d T : ℤ) := by
      have hhi := (abs_sub_le_iff.mp hr3_dev).1
      have hmul : (halfLineRightEdge rate 0 (T : ℝ) 0
          (timeShiftSample rate (T : ℝ≥0)
            (comapGraphicalSample (· + (4 * (d T : ℤ))) ω)) : ℝ) ≤
          (α + ε) * (T : ℝ) := by
        have := (div_le_iff₀ hT_pos).mp (by linarith : _ ≤ α + ε)
        linarith
      have hltR : (halfLineRightEdge rate (T : ℝ) ((2 * T : ℕ) : ℝ)
          (4 * (d T : ℤ)) ω : ℝ) <
          (13 * (d T : ℤ) : ℝ) := by
        rw [hshift1, ← hshift2]; push_cast; dsimp only [ε] at hmul
        nlinarith [hd_le, hd_gt, hT_big]
      exact_mod_cast hltR
    obtain ⟨y, u, hu, hpy⟩ := hsurv ((2 * T : ℕ) : ℝ) (Nat.cast_nonneg _)
    let r2 := halfLineRightEdge rate 0 ((2 * T : ℕ) : ℝ) 0 ω
    obtain ⟨⟨x0, hx0, hpr2⟩, _⟩ := mem_halfLineInfected_halfLineRightEdge hb2.1 hb2.2.1
    obtain ⟨v, hv_ge, hpv⟩ : ∃ v : ℤ, 13 * (d T : ℤ) ≤ v ∧
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u ((2 * T : ℕ) : ℝ) v := by
      by_cases hyr : r2 ≤ y
      · exact ⟨y, hr2_ge.trans hyr, hpy⟩
      · exact ⟨r2, hr2_ge,
          hasOpenPath_of_le_rightmost hpr2 hpy (hx0.trans hu.1) (le_of_not_ge hyr)⟩
    have hpv_box : HasOpenPathIn (canonicalHarrisEnv rate ω) rate
        (-(B T : ℤ)) ((d T : ℤ) + (B T : ℤ)) 0 u ((2 * T : ℕ) : ℝ) v := by
      refine hasOpenPathIn_of_bounds hpv fun m z hm0 hm2 hpz ↦ ?_
      have hlo : -(B T : ℤ) ≤ z := by
        have h1 := hbl m ⟨hm0, hm2⟩ u hu.1 z hpz
        omega
      have hhi : z ≤ (d T : ℤ) + (B T : ℤ) := by
        have hpz_shift : (canonicalHarrisEnv rate
            (comapGraphicalSample (· + (d T : ℤ)) ω)).HasOpenPath
            intLineGraph rate 0 (u - (d T : ℤ)) m (z - (d T : ℤ)) := by
          rw [hasOpenPath_comap_add_iff]
          simpa [sub_add_cancel] using hpz
        have h1 := hbr m ⟨hm0, hm2⟩ (u - (d T : ℤ)) (by have := hu.2; omega)
          (z - (d T : ℤ)) hpz_shift
        omega
      exact ⟨hlo, hhi⟩
    have hT_le_2T : (T : ℝ) ≤ ((2 * T : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨w, _, hpw1, hpw2⟩ := hpv_box.exists_mid (Nat.cast_nonneg T) hT_le_2T
    have hw_le : w ≤ 9 * (d T : ℤ) := by
      have hw_mem : w ∈ halfLineInfected rate 0 (T : ℝ) (d T : ℤ) ω :=
        ⟨u, hu.2, hpw1.to_intLineGraph⟩
      exact ((mem_halfLineInfected_halfLineRightEdge hb1.1 hb1.2.1).2 w hw_mem).trans hr1_le
    have hw_ge : 4 * (d T : ℤ) ≤ w := by
      by_contra hlt4
      have hw4 : w ≤ 4 * (d T : ℤ) := by omega
      have hpw2_shift : (canonicalHarrisEnv rate
          (timeShiftSample rate (T : ℝ≥0)
            (comapGraphicalSample (· + (4 * (d T : ℤ))) ω))).HasOpenPath
          intLineGraph rate 0 (w - 4 * (d T : ℤ)) (T : ℝ) (v - 4 * (d T : ℤ)) := by
        rw [hasOpenPath_timeShiftSample_iff hrate hgood_shift hnoT_shift le_rfl,
          hasOpenPath_comap_add_iff]
        have h0T : ((T : ℝ≥0) : ℝ) + (0 : ℝ) = (T : ℝ) := by simp
        have h2T : ((T : ℝ≥0) : ℝ) + (T : ℝ) = ((2 * T : ℕ) : ℝ) := by push_cast; ring
        rw [h0T, h2T, sub_add_cancel, sub_add_cancel]
        exact hpw2.to_intLineGraph
      have hv_mem : v - 4 * (d T : ℤ) ∈ halfLineInfected rate 0 (T : ℝ) 0
          (timeShiftSample rate (T : ℝ≥0) (comapGraphicalSample (· + (4 * (d T : ℤ))) ω)) :=
        ⟨w - 4 * (d T : ℤ), by omega, hpw2_shift⟩
      have hv_le' : v - 4 * (d T : ℤ) ≤ halfLineRightEdge rate 0 (T : ℝ) 0
          (timeShiftSample rate (T : ℝ≥0) (comapGraphicalSample (· + (4 * (d T : ℤ))) ω)) :=
        (mem_halfLineInfected_halfLineRightEdge hb3.1 hb3.2.1).2 _ hv_mem
      omega
    exact hnotL ⟨u, hu, w, ⟨hw_ge, hw_le⟩, v, hv_ge, hpw1, hpw2⟩
  have hle_m := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hu1 := measureReal_union_le (μ := P)
    (E_surv T ∪ E_r2 T ∪ E_r1 T ∪ E_r3 T ∪ E_barR T) (E_barL T)
  have hu2 := measureReal_union_le (μ := P)
    (E_surv T ∪ E_r2 T ∪ E_r1 T ∪ E_r3 T) (E_barR T)
  have hu3 := measureReal_union_le (μ := P) (E_surv T ∪ E_r2 T ∪ E_r1 T) (E_r3 T)
  have hu4 := measureReal_union_le (μ := P) (E_surv T ∪ E_r2 T) (E_r1 T)
  have hu5 := measureReal_union_le (μ := P) (E_surv T) (E_r2 T)
  rw [← Measure.real_def, ← Measure.real_def] at hle_m
  linarith


end Launcher

end ProbabilityTheory
