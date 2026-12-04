module

public import PaperLib.Probability.MarkovProcess.CompactFellerPath
public import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.CylindricalBorel
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Strong Markov Property and Resolvent Identity for Compact Feller Path Laws

This module proves, unconditionally under standard Lean axioms, that the canonical càdlàg path
laws `compactFellerPathLaw` associated with a positive conservative strongly continuous contraction
semigroup `S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)` on a nonempty compact metric Borel
space `K` depend measurably on the starting point, satisfy the deterministic and strong Markov
properties at all finite right-continuous stopping times, and reproduce the Laplace resolvent
`S.resolvent`.

## Main results

- `PaperLib.ProbabilityTheory.measurable_compactFellerPathLaw`: Borel measurability of
  `x ↦ compactFellerPathLaw S hpos hcons x B`.
- `PaperLib.ProbabilityTheory.markov_compactFellerPathLaw`: deterministic-time Markov property.
- `PaperLib.ProbabilityTheory.strongMarkov_compactFellerPathLaw`: strong Markov property at every
  finite right-continuous stopping time.
- `PaperLib.ProbabilityTheory.laplace_resolvent_compactFellerPathLaw`: Laplace resolvent
  representation of `S.resolvent` in terms of path expectations.
- `PaperLib.ProbabilityTheory.exists_cadlag_strongMarkov_of_compactFeller`: packaged existence
  theorem for compact Feller semigroups.
-/

open scoped NNReal ENNReal Topology ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory

public section

namespace PaperLib.ProbabilityTheory

/-! ### Path shifts and cylindrical sub-σ-algebras -/

section PathShift

variable {K : Type*} [TopologicalSpace K]

/-- Time-shifted càdlàg path `t ↦ ω (s + t)`. -/
def shiftPath (s : ℝ≥0) (ω : SkorokhodSpace K) : SkorokhodSpace K :=
  ⟨fun t ↦ ω (s + t),
    isCadlag_comp_continuous_strictMono ω.isCadlag
      (continuous_const.add continuous_id)
      fun _ _ h ↦ by simpa [add_comm] using add_lt_add_left h s⟩

/-- Evaluating `shiftPath s ω` at `t` gives `ω (s + t)`. -/
@[simp]
theorem shiftPath_apply (s : ℝ≥0) (ω : SkorokhodSpace K) (t : ℝ≥0) :
    shiftPath s ω t = ω (s + t) := by rfl

end PathShift

section Cylinders

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma measurable_shiftPath (s : ℝ≥0) : Measurable (shiftPath (K := K) s) := by
  rw [SkorokhodSpace.measurable_iff_forall_eval]
  intro t
  exact (SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) (s + t)

private abbrev pathFiltration (u : ℝ≥0) : MeasurableSpace (SkorokhodSpace K) :=
  ⨆ (s : ℝ≥0) (_ : s ≤ u),
    MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance

private lemma pathFiltration_le_borel (u : ℝ≥0) :
    pathFiltration (K := K) u ≤ SkorokhodSpace.instMeasurableSpace := by
  have hcyl : (SkorokhodSpace.instMeasurableSpace : MeasurableSpace (SkorokhodSpace K)) =
      SkorokhodSpace.cylindricalSigmaAlgebra K :=
    SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra
  rw [hcyl, SkorokhodSpace.cylindricalSigmaAlgebra_def]
  exact iSup₂_le fun s _ ↦ le_iSup (fun r : ℝ≥0 ↦
    MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω r) inferInstance) s

private def finDimRectCylindersLe (s : ℝ≥0) : Set (Set (SkorokhodSpace K)) :=
  {C | ∃ (m : ℕ) (t : Fin m → ℝ≥0) (E : Fin m → Set K),
    Monotone t ∧ (∀ i, t i ≤ s) ∧ (∀ i, MeasurableSet (E i)) ∧
    C = ⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ E i}}

omit [CompactSpace K] [BorelSpace K] in
private lemma isPiSystem_finDimRectCylindersLe (s : ℝ≥0) :
    IsPiSystem (finDimRectCylindersLe (K := K) s) := by
  rintro C₁ ⟨m₁, t₁, E₁, _, ht₁s, hE₁, rfl⟩ C₂ ⟨m₂, t₂, E₂, _, ht₂s, hE₂, rfl⟩ _
  let tCat : Fin (m₁ + m₂) → ℝ≥0 := Fin.append t₁ t₂
  let ECat : Fin (m₁ + m₂) → Set K := Fin.append E₁ E₂
  let σ : Equiv.Perm (Fin (m₁ + m₂)) := Tuple.sort tCat
  refine ⟨m₁ + m₂, tCat ∘ σ, ECat ∘ σ, Tuple.monotone_sort tCat, ?_, ?_, ?_⟩
  · intro i; dsimp only [Function.comp_apply, tCat]; generalize σ i = p
    exact Fin.addCases (fun j ↦ by simp [ht₁s j]) (fun k ↦ by simp [ht₂s k]) p
  · intro i; dsimp only [Function.comp_apply, ECat]; generalize σ i = p
    exact Fin.addCases (fun j ↦ by simp [hE₁ j]) (fun k ↦ by simp [hE₂ k]) p
  · ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨h₁, h₂⟩ i; dsimp only [tCat, ECat]; generalize σ i = p
      exact Fin.addCases (fun j ↦ by simp [h₁ j]) (fun k ↦ by simp [h₂ k]) p
    · intro h
      refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
      · simpa [tCat, ECat, Fin.append_left] using h (σ.symm (Fin.castAdd m₂ j))
      · simpa [tCat, ECat, Fin.append_right] using h (σ.symm (Fin.natAdd m₁ k))

omit [CompactSpace K] [BorelSpace K] in
private lemma generateFrom_finDimRectCylindersLe_eq (s : ℝ≥0) :
    MeasurableSpace.generateFrom (finDimRectCylindersLe (K := K) s) = pathFiltration s := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro C ⟨m, t, E, _, hts, hE, rfl⟩
    refine MeasurableSet.iInter fun i ↦ ?_
    exact (le_iSup₂ (f := fun r (_ : r ≤ s) ↦
      MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω r) inferInstance) (t i) (hts i))
      _ ⟨E i, hE i, rfl⟩
  · refine iSup₂_le fun r hr ↦ ?_
    rintro _ ⟨E, hE, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨1, ![r], ![E],
      (fun a b _ ↦ by fin_cases a; fin_cases b; exact le_rfl),
      (fun i ↦ by fin_cases i; exact hr), (fun i ↦ by fin_cases i; exact hE), ?_⟩
    ext ω; simp

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma mono_ofReal_prod_openIndicatorApprox {m : ℕ} (t : Fin m → ℝ≥0)
    (U : Fin m → Set K) (ω : SkorokhodSpace K) :
    Monotone (fun n : ℕ ↦ ENNReal.ofReal (∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i)))) :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀
    (fun i _ ↦ openIndicatorApprox_nonneg (U i) _ _)
    (fun i _ ↦ openIndicatorApprox_mono (U i) _ h))

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma iSup_ofReal_prod_openIndicatorApprox {m : ℕ} (t : Fin m → ℝ≥0)
    (U : Fin m → Set K) (hU : ∀ i, IsOpen (U i)) (ω : SkorokhodSpace K) :
    (⨆ n : ℕ, ENNReal.ofReal (∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i)))) =
      (⋂ i : Fin m, {ω' : SkorokhodSpace K | ω' (t i) ∈ U i}).indicator
        (1 : SkorokhodSpace K → ℝ≥0∞) ω := by
  classical
  by_cases hmem : ∀ i : Fin m, ω (t i) ∈ U i
  · have hω : ω ∈ ⋂ i : Fin m, {ω' : SkorokhodSpace K | ω' (t i) ∈ U i} := by simpa using hmem
    rw [Set.indicator_of_mem hω, Pi.one_apply]
    refine tendsto_nhds_unique
      (tendsto_atTop_iSup (mono_ofReal_prod_openIndicatorApprox t U ω)) ?_
    have hcoord : ∀ i : Fin m,
        Tendsto (fun n ↦ openIndicatorApprox (U i) n (ω (t i))) atTop (𝓝 1) := fun i ↦ by
      have hsup : Tendsto (fun n ↦ ENNReal.ofReal (openIndicatorApprox (U i) n (ω (t i))))
          atTop (𝓝 1) := by
        have h1 := iSup_ofReal_openIndicatorApprox (hU i) (ω (t i))
        rw [Set.indicator_of_mem (hmem i), Pi.one_apply] at h1
        exact h1 ▸ tendsto_atTop_iSup fun _ _ h ↦
          ENNReal.ofReal_le_ofReal (openIndicatorApprox_mono (U i) _ h)
      have hto := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hsup
      refine hto.congr fun n ↦ ENNReal.toReal_ofReal (openIndicatorApprox_nonneg (U i) n _)
    have hprod_real : Tendsto (fun n ↦ ∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i)))
        atTop (𝓝 1) := by
      have hcont : Continuous (fun y : Fin m → ℝ ↦ ∏ i : Fin m, y i) := by fun_prop
      have h1 : Tendsto (fun n ↦ ∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i)))
          atTop (𝓝 (∏ _i : Fin m, (1 : ℝ))) :=
        hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcoord)
      simpa only [Finset.prod_const_one] using h1
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal
        (∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i)))) atTop (𝓝 (ENNReal.ofReal 1)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod_real
    simpa only [ENNReal.ofReal_one] using hofReal
  · have hω : ω ∉ ⋂ i : Fin m, {ω' : SkorokhodSpace K | ω' (t i) ∈ U i} := by simpa using hmem
    rw [Set.indicator_of_notMem hω]
    push Not at hmem
    rcases hmem with ⟨i₀, hi₀⟩
    have hsup0 : (⨆ n : ℕ, ENNReal.ofReal (openIndicatorApprox (U i₀) n (ω (t i₀)))) = 0 := by
      rw [iSup_ofReal_openIndicatorApprox (hU i₀) (ω (t i₀)), Set.indicator_of_notMem hi₀]
    have hzero : ∀ n : ℕ, openIndicatorApprox (U i₀) n (ω (t i₀)) = 0 := fun n ↦ by
      have hle : ENNReal.ofReal (openIndicatorApprox (U i₀) n (ω (t i₀))) ≤ 0 :=
        hsup0 ▸ le_iSup (fun k ↦ ENNReal.ofReal (openIndicatorApprox (U i₀) k (ω (t i₀)))) n
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le))
        (openIndicatorApprox_nonneg (U i₀) n _)
    have hprod0 : ∀ n : ℕ, (∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i))) = 0 := fun n ↦
      Finset.prod_eq_zero (Finset.mem_univ i₀) (hzero n)
    simp [hprod0]

private lemma eval_measurable (t : ℝ≥0) : Measurable (fun ω : SkorokhodSpace K ↦ ω t) :=
  (SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) t

private lemma measurable_prod_openIndicatorApprox {m : ℕ} (t : Fin m → ℝ≥0)
    (U : Fin m → Set K) (n : ℕ) :
    Measurable (fun ω : SkorokhodSpace K ↦
      ENNReal.ofReal (∏ i : Fin m, openIndicatorApprox (U i) n (ω (t i)))) :=
  (Finset.measurable_prod _ fun i _ ↦
    (openIndicatorApprox (U i) n).continuous.measurable.comp (eval_measurable (t i))).ennreal_ofReal

private lemma measurableSet_cyl {m : ℕ} (t : Fin m → ℝ≥0) (E : Fin m → Set K)
    (hE : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ E i}) :=
  MeasurableSet.iInter fun i ↦ (hE i).preimage (eval_measurable (t i))

private lemma cyl_induction_of_open {m : ℕ} (t : Fin m → ℝ≥0)
    (Q : Set (SkorokhodSpace K) → Prop)
    (h0 : Q ∅)
    (hsdiff : ∀ C D, MeasurableSet C → MeasurableSet D → D ⊆ C → Q C → Q D → Q (C \ D))
    (hiUnion : ∀ f : ℕ → Set (SkorokhodSpace K), Pairwise (Function.onFun Disjoint f) →
      (∀ n, MeasurableSet (f n)) → (∀ n, Q (f n)) → Q (⋃ n, f n))
    (hopen : ∀ U : Fin m → Set K, (∀ i, IsOpen (U i)) →
      Q (⋂ i, {ω : SkorokhodSpace K | ω (t i) ∈ U i})) :
    ∀ E : Fin m → Set K, (∀ i, MeasurableSet (E i)) →
      Q (⋂ i, {ω : SkorokhodSpace K | ω (t i) ∈ E i}) := by
  have hind : ∀ k : ℕ, k ≤ m → ∀ E : Fin m → Set K,
      (∀ i : Fin m, i.1 < k → MeasurableSet (E i)) →
      (∀ i : Fin m, k ≤ i.1 → IsOpen (E i)) →
      Q (⋂ i, {ω : SkorokhodSpace K | ω (t i) ∈ E i}) := by
    intro k; induction k with
    | zero => intro _ E _ hO; exact hopen E fun i ↦ hO i (Nat.zero_le _)
    | succ k ih =>
      intro hk E hM hO
      let idx : Fin m := ⟨k, hk⟩
      let C : Set (SkorokhodSpace K) := ⋂ i ∈ (Finset.univ.erase idx), {ω | ω (t i) ∈ E i}
      have hCm : MeasurableSet C := MeasurableSet.biInter (Set.to_countable _) fun i hi ↦ by
        have hEi : MeasurableSet (E i) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1) with hlt | hgt
          · exact hM i (Nat.lt_succ_of_lt hlt)
          · exact (hO i hgt).measurableSet
        exact hEi.preimage (eval_measurable (t i))
      have hupd : ∀ A : Set K,
          (⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ Function.update E idx A i}) =
            C ∩ {ω | ω (t idx) ∈ A} := fun A ↦ by
        classical
        ext ω; simp only [C, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_erase,
          Finset.mem_univ, and_true]
        refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa [Function.update_of_ne hi] using h i,
          by simpa using h idx⟩, fun ⟨hC, hA⟩ i ↦ ?_⟩
        by_cases hi : i = idx
        · subst hi; simpa using hA
        · simpa [Function.update_of_ne hi] using hC i hi
      have hOpenStep : ∀ U : Set K, IsOpen U → Q (C ∩ {ω | ω (t idx) ∈ U}) := fun U hU ↦ by
        rw [← hupd U]
        refine ih (Nat.le_of_succ_le hk) (Function.update E idx U)
          (fun i hi ↦ by
            have hne : i ≠ idx := fun h ↦ by simp [idx, h] at hi
            classical rw [Function.update_of_ne hne]; exact hM i (Nat.lt_succ_of_lt hi))
          (fun i hi ↦ by
            classical
            by_cases hne : i = idx
            · subst hne; simpa using hU
            · rw [Function.update_of_ne hne]
              exact hO i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (Ne.symm (Fin.val_ne_of_ne hne)))))
      have hQC : Q C := by simpa using hOpenStep Set.univ isOpen_univ
      have hstep : Q (C ∩ {ω | ω (t idx) ∈ E idx}) := by
        refine MeasurableSpace.induction_on_inter
          (C := fun A _ ↦ Q (C ∩ {ω | ω (t idx) ∈ A}))
          (s := {U : Set K | IsOpen U}) BorelSpace.measurable_eq isPiSystem_isOpen
          (by simpa using h0) hOpenStep (fun A hA hQA ↦ ?_) (fun f hd hf hQf ↦ ?_)
          (E idx) (hM idx (Nat.lt_succ_self k))
        · have hEq : C ∩ {ω | ω (t idx) ∈ Aᶜ} = C \ (C ∩ {ω | ω (t idx) ∈ A}) := by ext ω; simp
          rw [hEq]
          exact hsdiff C _ hCm (hCm.inter (hA.preimage (eval_measurable (t idx))))
            Set.inter_subset_left hQC hQA
        · have hEq : C ∩ {ω | ω (t idx) ∈ ⋃ n, f n} = ⋃ n, (C ∩ {ω | ω (t idx) ∈ f n}) := by
            ext ω; simp
          rw [hEq]
          exact hiUnion _ (fun a b hab ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
            Set.disjoint_left.mp (hd hab) h₁.2 h₂.2)
            (fun n ↦ hCm.inter ((hf n).preimage (eval_measurable (t idx)))) hQf
      rw [← Function.update_eq_self idx E, hupd (E idx)]; exact hstep
  exact fun E hE ↦ hind m le_rfl E (fun i _ ↦ hE i) (fun i hi ↦ absurd i.2 (not_lt.mpr hi))

private lemma finiteMeasure_eq_on_cyl_of_open {μ ν : Measure (SkorokhodSpace K)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {m : ℕ} (t : Fin m → ℝ≥0)
    (hopen : ∀ U : Fin m → Set K, (∀ i, IsOpen (U i)) →
      μ (⋂ i, {ω | ω (t i) ∈ U i}) = ν (⋂ i, {ω | ω (t i) ∈ U i})) :
    ∀ E : Fin m → Set K, (∀ i, MeasurableSet (E i)) →
      μ (⋂ i, {ω | ω (t i) ∈ E i}) = ν (⋂ i, {ω | ω (t i) ∈ E i}) :=
  cyl_induction_of_open t (fun S ↦ μ S = ν S) (by simp)
    (fun C D _ hD hsub hC hD_eq ↦ by
      rw [measure_sdiff hsub hD.nullMeasurableSet (measure_ne_top _ _),
        measure_sdiff hsub hD.nullMeasurableSet (measure_ne_top _ _), hC, hD_eq])
    (fun f hd hf hEq ↦ by rw [measure_iUnion hd hf, measure_iUnion hd hf]; exact tsum_congr hEq)
    hopen

end Cylinders

/-! ### Measurability of `x ↦ compactFellerPathLaw S hpos hcons x B` -/

section Measurability

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
variable (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
variable (hcons : ∀ t : ℝ≥0, S t 1 = 1)

private lemma compactFellerPathLaw_openCyl (x : K) {m : ℕ} (t : Fin m → ℝ≥0) (ht : Monotone t)
    (U : Fin m → Set K) (hU : ∀ i, IsOpen (U i)) :
    compactFellerPathLaw S hpos hcons x (⋂ i : Fin m, {ω | ω (t i) ∈ U i}) =
      ⨆ n : ℕ, ENNReal.ofReal (iterFeller S t (fun i ↦ openIndicatorApprox (U i) n) x) := by
  rw [← lintegral_indicator_one (measurableSet_cyl t U fun i ↦ (hU i).measurableSet),
    show (⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ U i}).indicator
        (1 : SkorokhodSpace K → ℝ≥0∞) =
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (∏ i, openIndicatorApprox (U i) n (ω (t i))) from
      funext fun ω ↦ (iSup_ofReal_prod_openIndicatorApprox t U hU ω).symm,
    lintegral_iSup (measurable_prod_openIndicatorApprox t U)
      (fun _ _ h ω ↦ mono_ofReal_prod_openIndicatorApprox t U ω h)]
  exact iSup_congr fun n ↦ lintegral_prod_compactFellerPathLaw S hpos hcons x t ht
    (fun i ↦ openIndicatorApprox (U i) n) (fun i y ↦ openIndicatorApprox_nonneg (U i) n y)

/-- For every Borel set `B` in `SkorokhodSpace K`, the probability `x ↦ P_x(B)` is Borel
measurable in the starting point `x : K`. -/
theorem measurable_compactFellerPathLaw (B : Set (SkorokhodSpace K)) (hB : MeasurableSet B) :
    Measurable (fun x : K ↦ compactFellerPathLaw S hpos hcons x B) := by
  have hgen : (SkorokhodSpace.instMeasurableSpace : MeasurableSpace (SkorokhodSpace K)) =
      MeasurableSpace.generateFrom
        (SkorokhodSpace.finDimRectCylinders (fun (ω : SkorokhodSpace K) t ↦ ω t)) := by
    exact (SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra.trans
      (SkorokhodSpace.cylindricalSigmaAlgebra_def K)).trans
      (SkorokhodSpace.generateFrom_finDimRectCylinders_eq_iSup _).symm
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ Measurable (fun x : K ↦ compactFellerPathLaw S hpos hcons x s))
    hgen (SkorokhodSpace.isPiSystem_finDimRectCylinders _)
    (by simp [measurable_const]) (fun C hC ↦ ?_) (fun s hs hm ↦ ?_)
    (fun f hd hf hm ↦ ?_) B hB
  · rw [SkorokhodSpace.finDimRectCylinders_def] at hC
    rcases hC with ⟨m, t, E, ht, hE, rfl⟩
    refine cyl_induction_of_open t
      (fun A ↦ Measurable (fun x : K ↦ compactFellerPathLaw S hpos hcons x A))
      (by simp [measurable_const])
      (fun C D _ hD hsub hCm hDm ↦ by
        have hEq : (fun x : K ↦ compactFellerPathLaw S hpos hcons x (C \ D)) =
            fun x ↦ compactFellerPathLaw S hpos hcons x C -
              compactFellerPathLaw S hpos hcons x D :=
          funext fun x ↦ measure_sdiff hsub hD.nullMeasurableSet (measure_ne_top _ _)
        rw [hEq]; exact hCm.sub hDm)
      (fun f hd hf hfm ↦ by
        have hEq : (fun x : K ↦ compactFellerPathLaw S hpos hcons x (⋃ n, f n)) =
            fun x ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, compactFellerPathLaw S hpos hcons x (f n) :=
          funext fun x ↦ by rw [measure_iUnion hd hf, ENNReal.tsum_eq_iSup_nat]
        rw [hEq]; exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ hfm n)
      (fun U hU ↦ by
        have hEq : (fun x : K ↦ compactFellerPathLaw S hpos hcons x (⋂ i, {ω | ω (t i) ∈ U i})) =
            fun x ↦ ⨆ n : ℕ, ENNReal.ofReal
              (iterFeller S t (fun i ↦ openIndicatorApprox (U i) n) x) :=
          funext fun x ↦ compactFellerPathLaw_openCyl S hpos hcons x t ht U hU
        rw [hEq]
        exact Measurable.iSup fun n ↦ (iterFeller S t _).continuous.measurable.ennreal_ofReal)
      E hE
  · have hEq : (fun x : K ↦ compactFellerPathLaw S hpos hcons x sᶜ) =
        fun x ↦ 1 - compactFellerPathLaw S hpos hcons x s := by
      ext x; rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    rw [hEq]; exact measurable_const.sub hm
  · have hEq : (fun x : K ↦ compactFellerPathLaw S hpos hcons x (⋃ n, f n)) =
        fun x ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, compactFellerPathLaw S hpos hcons x (f n) := by
      ext x; rw [measure_iUnion hd hf, ENNReal.tsum_eq_iSup_nat]
    rw [hEq]; exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ hm n

/-- Shared π-λ lift: if the shifted path `ω ↦ shiftPath (σ ω) ω` matches `iterFeller` on all
finite nonnegative continuous products over `A`, then it satisfies the Markov kernel disintegration
identity on every Borel set `B`. -/
private lemma pathLaw_shift_eq_of_prod_eq (x : K) {σ : SkorokhodSpace K → ℝ≥0}
    {A B : Set (SkorokhodSpace K)}
      (hshift_m : Measurable (fun ω : SkorokhodSpace K ↦ shiftPath (σ ω) ω))
    (heval_m : Measurable (fun ω : SkorokhodSpace K ↦ ω (σ ω))) (hB : MeasurableSet B)
    (hprod : ∀ {b : ℕ} (u : Fin b → ℝ≥0), Monotone u → ∀ (g : Fin b → C(K, ℝ)),
      (∀ j y, 0 ≤ g j y) →
      ∫⁻ ω in A, ENNReal.ofReal (∏ j, g j (shiftPath (σ ω) ω (u j)))
          ∂(compactFellerPathLaw S hpos hcons x) =
        ∫⁻ ω in A, ENNReal.ofReal (iterFeller S u g (ω (σ ω)))
          ∂(compactFellerPathLaw S hpos hcons x)) :
    compactFellerPathLaw S hpos hcons x (A ∩ {ω : SkorokhodSpace K | shiftPath (σ ω) ω ∈ B}) =
      ∫⁻ ω in A, compactFellerPathLaw S hpos hcons (ω (σ ω)) B
        ∂(compactFellerPathLaw S hpos hcons x) := by
  set P := compactFellerPathLaw S hpos hcons
  have hPm : ∀ C, MeasurableSet C → Measurable (fun ω : SkorokhodSpace K ↦ P (ω (σ ω)) C) :=
    fun C hC ↦ (measurable_compactFellerPathLaw S hpos hcons C hC).comp heval_m
  let ν₁ : Measure (SkorokhodSpace K) := ((P x).restrict A).map (fun ω ↦ shiftPath (σ ω) ω)
  let ν₂ : Measure (SkorokhodSpace K) :=
    Measure.ofMeasurable (fun C _ ↦ ∫⁻ ω in A, P (ω (σ ω)) C ∂(P x)) (by simp)
      (fun f hf hd ↦ by
        simp_rw [measure_iUnion hd hf]
        exact lintegral_tsum fun n ↦ (hPm (f n) (hf n)).aemeasurable)
  have hν₁_apply : ∀ C, MeasurableSet C → ν₁ C = P x (A ∩ {ω | shiftPath (σ ω) ω ∈ C}) :=
    fun C hC ↦ by
      rw [Measure.map_apply hshift_m hC, Measure.restrict_apply (hC.preimage hshift_m)]
      congr 1; ext ω; simp [and_comm]
  have hν₂_apply : ∀ C, MeasurableSet C → ν₂ C = ∫⁻ ω in A, P (ω (σ ω)) C ∂(P x) :=
    fun C hC ↦ Measure.ofMeasurable_apply C hC
  have : IsFiniteMeasure ν₁ := ⟨by rw [hν₁_apply _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure ν₂ := ⟨by rw [hν₂_apply _ MeasurableSet.univ]; simp [measure_univ]⟩
  have hν_univ : ν₁ Set.univ = ν₂ Set.univ := by
    rw [hν₁_apply _ MeasurableSet.univ, hν₂_apply _ MeasurableSet.univ]; simp [measure_univ]
  have hν_cyl : ∀ C ∈ SkorokhodSpace.finDimRectCylinders (fun (ω : SkorokhodSpace K) t ↦ ω t),
      ν₁ C = ν₂ C := by
    intro C hC
    rw [SkorokhodSpace.finDimRectCylinders_def] at hC
    rcases hC with ⟨b, u, E, hu, hE, rfl⟩
    refine finiteMeasure_eq_on_cyl_of_open (μ := ν₁) (ν := ν₂) u (fun U hU ↦ ?_) E hE
    have hCm := measurableSet_cyl u U fun i ↦ (hU i).measurableSet
    rw [hν₁_apply _ hCm, hν₂_apply _ hCm]
    have hL : P x (A ∩ {ω | shiftPath (σ ω) ω ∈ ⋂ i, {ω' | ω' (u i) ∈ U i}}) =
        ⨆ n : ℕ, ∫⁻ ω in A, ENNReal.ofReal
          (∏ i, openIndicatorApprox (U i) n (shiftPath (σ ω) ω (u i))) ∂(P x) := by
      have hpre : MeasurableSet {ω : SkorokhodSpace K |
          shiftPath (σ ω) ω ∈ ⋂ i, {ω' | ω' (u i) ∈ U i}} := hCm.preimage hshift_m
      rw [Set.inter_comm A _, ← Measure.restrict_apply hpre, ← lintegral_indicator_one hpre]
      have hEq : ∀ ω : SkorokhodSpace K,
          ({ω : SkorokhodSpace K | shiftPath (σ ω) ω ∈ ⋂ i, {ω' | ω' (u i) ∈ U i}}).indicator
              (1 : SkorokhodSpace K → ℝ≥0∞) ω =
            ⨆ n : ℕ, ENNReal.ofReal
              (∏ i, openIndicatorApprox (U i) n (shiftPath (σ ω) ω (u i))) := fun ω ↦ by
        have h1 := (iSup_ofReal_prod_openIndicatorApprox u U hU (shiftPath (σ ω) ω)).symm
        classical
        by_cases hω : shiftPath (σ ω) ω ∈ ⋂ i, {ω' | ω' (u i) ∈ U i}
        · rw [Set.indicator_of_mem hω] at h1
          rw [Set.indicator_of_mem (show ω ∈ {ω | shiftPath (σ ω) ω ∈ _} from hω)]; exact h1
        · rw [Set.indicator_of_notMem hω] at h1
          rw [Set.indicator_of_notMem (show ω ∉ {ω | shiftPath (σ ω) ω ∈ _} from hω)]; exact h1
      simp_rw [hEq]
      exact lintegral_iSup
        (fun n ↦ (measurable_prod_openIndicatorApprox u U n).comp hshift_m)
        (fun _ _ h ω ↦ mono_ofReal_prod_openIndicatorApprox u U (shiftPath (σ ω) ω) h)
    have hR : ∫⁻ ω in A, P (ω (σ ω)) (⋂ i, {ω' | ω' (u i) ∈ U i}) ∂(P x) =
        ⨆ n : ℕ, ∫⁻ ω in A, ENNReal.ofReal
          (iterFeller S u (fun i ↦ openIndicatorApprox (U i) n) (ω (σ ω))) ∂(P x) := by
      simp_rw [P, compactFellerPathLaw_openCyl S hpos hcons _ u hu U hU]
      refine lintegral_iSup
        (fun n ↦ ((iterFeller S u _).continuous.measurable.comp heval_m).ennreal_ofReal)
        (fun m n hmn ω ↦ ?_)
      rw [← lintegral_prod_compactFellerPathLaw S hpos hcons (ω (σ ω)) u hu _
          (fun i y ↦ openIndicatorApprox_nonneg _ _ _),
        ← lintegral_prod_compactFellerPathLaw S hpos hcons (ω (σ ω)) u hu _
          (fun i y ↦ openIndicatorApprox_nonneg _ _ _)]
      exact lintegral_mono fun ω' ↦ mono_ofReal_prod_openIndicatorApprox u U ω' hmn
    rw [hL, hR]
    exact iSup_congr fun n ↦ hprod u hu (fun i ↦ openIndicatorApprox (U i) n)
      (fun i y ↦ openIndicatorApprox_nonneg _ _ _)
  have hgen : (SkorokhodSpace.instMeasurableSpace : MeasurableSpace (SkorokhodSpace K)) =
      MeasurableSpace.generateFrom
        (SkorokhodSpace.finDimRectCylinders (fun (ω : SkorokhodSpace K) t ↦ ω t)) := by
    exact (SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra.trans
      (SkorokhodSpace.cylindricalSigmaAlgebra_def K)).trans
      (SkorokhodSpace.generateFrom_finDimRectCylinders_eq_iSup _).symm
  have hEq : ν₁ B = ν₂ B := MeasurableSpace.induction_on_inter (C := fun C _ ↦ ν₁ C = ν₂ C)
    hgen (SkorokhodSpace.isPiSystem_finDimRectCylinders _) (by simp) hν_cyl
    (fun C hC hEq ↦ by
      rw [measure_compl hC (measure_ne_top _ _), measure_compl hC (measure_ne_top _ _),
        hν_univ, hEq])
    (fun f hd hf hEq ↦ by rw [measure_iUnion hd hf, measure_iUnion hd hf]; exact tsum_congr hEq)
    B hB
  rwa [hν₁_apply B hB, hν₂_apply B hB] at hEq

end Measurability

/-! ### Deterministic Markov property -/

section DeterministicMarkov

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
variable (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
variable (hcons : ∀ t : ℝ≥0, S t 1 = 1)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma iterFeller_congr {m n : ℕ} (h : m = n) (t : Fin m → ℝ≥0) (f : Fin m → C(K, ℝ)) :
    iterFeller S (fun i : Fin n ↦ t (i.cast h.symm)) (fun i : Fin n ↦ f (i.cast h.symm)) =
      iterFeller S t f := by
  subst h; rfl

omit [MeasurableSpace K] [BorelSpace K] in
include hcons in
private lemma iterFeller_add_const (s : ℝ≥0) {b : ℕ} (u : Fin b → ℝ≥0) (g : Fin b → C(K, ℝ)) :
    iterFeller S (fun k ↦ s + u k) g = S s (iterFeller S u g) := by
  cases b with
  | zero => simp [hcons s]
  | succ b' =>
    rw [iterFeller_succ, iterFeller_succ, ← S.toStronglyContinuousSemigroup_apply,
      S.toStronglyContinuousSemigroup.map_add_apply, S.toStronglyContinuousSemigroup_apply,
      S.toStronglyContinuousSemigroup_apply]
    congr 2
    have hsub : (fun i : Fin b' ↦ (s + u i.succ) - (s + u 0)) = fun i ↦ u i.succ - u 0 :=
      funext fun i ↦ add_tsub_add_eq_tsub_left s (u i.succ) (u 0)
    rw [hsub]

omit [MeasurableSpace K] [BorelSpace K] in
include hcons in
private lemma iterFeller_append_add_const (s : ℝ≥0) {a b : ℕ} :
    ∀ (t : Fin a → ℝ≥0), (∀ j, t j ≤ s) → ∀ (f : Fin a → C(K, ℝ)) (u : Fin b → ℝ≥0)
      (g : Fin b → C(K, ℝ)),
      iterFeller S (Fin.append t (fun k ↦ s + u k)) (Fin.append f g) =
        iterFeller S (Fin.snoc t s) (Fin.snoc f (iterFeller S u g)) := by
  induction a generalizing s with
  | zero =>
    intro t _ f u g
    have h0 : 0 + b = b := Nat.zero_add b
    have hL : iterFeller S (Fin.append t (fun k ↦ s + u k)) (Fin.append f g) =
        iterFeller S (fun k ↦ s + u k) g := by
      rw [← iterFeller_congr S h0 (Fin.append t (fun k ↦ s + u k)) (Fin.append f g)]
      congr 1 <;> funext k <;> rw [show k.cast h0.symm =
        Fin.natAdd 0 k by ext; simp, Fin.append_right]
    rw [hL, iterFeller_add_const S hcons s u g, iterFeller_succ, iterFeller_zero, mul_one,
      show (Fin.snoc (α := fun _ ↦ ℝ≥0) t s) 0 = s from Fin.snoc_last (α := fun _ ↦ ℝ≥0) s t,
      show (Fin.snoc (α := fun _ ↦ C(K, ℝ)) f (iterFeller S u g)) 0 = iterFeller S u g from
        Fin.snoc_last (α := fun _ ↦ C(K, ℝ)) _ f]
  | succ a' ih =>
    intro t hts f u g
    have h1 : a' + 1 + b = (a' + b) + 1 := Nat.succ_add a' b
    rw [← iterFeller_congr S h1 (Fin.append t (fun k ↦ s + u k)) (Fin.append f g),
      iterFeller_succ, iterFeller_succ]
    have h0eq : (0 : Fin ((a' + b) + 1)).cast h1.symm = Fin.castAdd b (0 : Fin (a' + 1)) := by
      ext; rfl
    rw [h0eq, Fin.append_left, Fin.append_left,
      show (Fin.snoc (α := fun _ ↦ ℝ≥0) t s) 0 = t 0 from
        Fin.snoc_castSucc (α := fun _ ↦ ℝ≥0) s t 0,
      show (Fin.snoc (α := fun _ ↦ C(K, ℝ)) f (iterFeller S u g)) 0 = f 0 from
        Fin.snoc_castSucc (α := fun _ ↦ C(K, ℝ)) _ f 0]
    congr 2
    have htail_t : (fun i : Fin (a' + b) ↦
          Fin.append t (fun k ↦ s + u k) (i.succ.cast h1.symm) - t 0) =
        Fin.append (fun j : Fin a' ↦ t j.succ - t 0) (fun k ↦ (s - t 0) + u k) := by
      funext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
      · rw [show (Fin.castAdd b j).succ.cast h1.symm = Fin.castAdd b j.succ by ext; simp,
          Fin.append_left, Fin.append_left]
      · rw [show (Fin.natAdd a' k).succ.cast h1.symm = Fin.natAdd (a' + 1) k by ext; simp; omega,
          Fin.append_right, Fin.append_right]
        apply NNReal.coe_injective
        have hle : t 0 ≤ s := hts 0
        simp only [NNReal.coe_sub (hle.trans le_self_add), NNReal.coe_add, NNReal.coe_sub hle]; ring
    have htail_f : (fun i : Fin (a' + b) ↦ Fin.append f g (i.succ.cast h1.symm)) =
        Fin.append (fun j : Fin a' ↦ f j.succ) g := by
      funext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
      · rw [show (Fin.castAdd b j).succ.cast h1.symm = Fin.castAdd b j.succ by ext; simp,
          Fin.append_left, Fin.append_left]
      · rw [show (Fin.natAdd a' k).succ.cast h1.symm = Fin.natAdd (a' + 1) k by ext; simp; omega,
          Fin.append_right, Fin.append_right]
    have hsn_t : (fun i : Fin (a' + 1) ↦ (Fin.snoc (α := fun _ ↦ ℝ≥0) t s) i.succ - t 0) =
        Fin.snoc (α := fun _ ↦ ℝ≥0) (fun j : Fin a' ↦ t j.succ - t 0) (s - t 0) := by
      funext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hsn_f : (fun i : Fin (a' + 1) ↦
          (Fin.snoc (α := fun _ ↦ C(K, ℝ)) f (iterFeller S u g)) i.succ) =
        Fin.snoc (α := fun _ ↦ C(K, ℝ)) (fun j : Fin a' ↦ f j.succ) (iterFeller S u g) := by
      funext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [htail_t, htail_f, hsn_t, hsn_f]
    exact ih (s - t 0) (fun j ↦ t j.succ - t 0) (fun j ↦ tsub_le_tsub_right (hts j.succ) (t 0))
      (fun j ↦ f j.succ) u g

private lemma lintegral_prod_shift_eq_iterFeller (x : K) (s : ℝ≥0)
    {A : Set (SkorokhodSpace K)} (hA : MeasurableSet[pathFiltration s] A)
    {b : ℕ} (u : Fin b → ℝ≥0) (hu : Monotone u)
    (g : Fin b → C(K, ℝ)) (hg : ∀ k y, 0 ≤ g k y) :
    ∫⁻ ω in A, ENNReal.ofReal (∏ k, g k (ω (s + u k))) ∂(compactFellerPathLaw S hpos hcons x) =
      ∫⁻ ω in A, ENNReal.ofReal (iterFeller S u g (ω s))
        ∂(compactFellerPathLaw S hpos hcons x) := by
  set P := compactFellerPathLaw S hpos hcons x
  let F₁ : SkorokhodSpace K → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (∏ k, g k (ω (s + u k)))
  let F₂ : SkorokhodSpace K → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (iterFeller S u g (ω s))
  have hF₁m : Measurable F₁ := (Finset.measurable_prod _ fun k _ ↦
    (g k).continuous.measurable.comp
      ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) (s + u k))).ennreal_ofReal
  have hF₂m : Measurable F₂ := ((iterFeller S u g).continuous.measurable.comp
    ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) s)).ennreal_ofReal
  set μ₁ : Measure (SkorokhodSpace K) := P.withDensity F₁
  set μ₂ : Measure (SkorokhodSpace K) := P.withDensity F₂
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ ω, F₁ ω ∂P ≤ ∫⁻ _, ENNReal.ofReal (∏ k, ‖g k‖) ∂P :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (by
        calc ∏ k, g k (ω (s + u k)) ≤ ∏ k, |g k (ω (s + u k))| :=
              Finset.prod_le_prod₀ (fun k _ ↦ hg k _) (fun k _ ↦ le_abs_self _)
          _ ≤ ∏ k, ‖g k‖ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              (fun k _ ↦ ContinuousMap.norm_coe_le_norm (g k) _))
    exact lt_of_le_of_lt hle (by simp)
  have hμ₂_fin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ ω, F₂ ω ∂P ≤ ∫⁻ _, ENNReal.ofReal ‖iterFeller S u g‖ ∂P :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (iterFeller S u g) _))
    exact lt_of_le_of_lt hle (by simp)
  have hprod_eq : ∀ {a : ℕ} (t : Fin a → ℝ≥0), Monotone t → (∀ j, t j ≤ s) →
      ∀ (f : Fin a → C(K, ℝ)), (∀ j y, 0 ≤ f j y) →
        ∫⁻ ω, ENNReal.ofReal (∏ j, f j (ω (t j))) * F₁ ω ∂P =
          ∫⁻ ω, ENNReal.ofReal (∏ j, f j (ω (t j))) * F₂ ω ∂P := by
    intro a t ht hts f hf
    have hmono_app : Monotone (Fin.append t (fun k ↦ s + u k)) := by
      intro i₁ i₂
      refine Fin.addCases
        (fun j₁ ↦ Fin.addCases
          (fun j₂ hle ↦ by
            simp only [Fin.append_left]
            exact ht (Fin.le_iff_val_le_val.mpr (by
              simp only [Fin.le_iff_val_le_val, Fin.val_castAdd] at hle; exact hle)))
          (fun k₂ _ ↦ by
            simp only [Fin.append_left, Fin.append_right]
            exact (hts j₁).trans le_self_add) i₂)
        (fun k₁ ↦ Fin.addCases
          (fun j₂ hle ↦ by
            simp only [Fin.le_iff_val_le_val, Fin.val_natAdd, Fin.val_castAdd] at hle; omega)
          (fun k₂ hle ↦ by
            simp only [Fin.append_right]
            have hk : k₁ ≤ k₂ := Fin.le_iff_val_le_val.mpr (by
              simp only [Fin.le_iff_val_le_val, Fin.val_natAdd] at hle; omega)
            exact add_le_add_right (hu hk) s) i₂) i₁
    have hmono_snoc : Monotone (Fin.snoc t s) := by
      intro i₁ i₂
      refine Fin.lastCases
        (Fin.lastCases (fun _ ↦ le_rfl)
          (fun j₂ hle ↦ by
            simp only [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at hle; omega) i₂)
        (fun j₁ ↦ Fin.lastCases (fun _ ↦ by simp [hts j₁])
          (fun j₂ hle ↦ by
            simp only [Fin.snoc_castSucc]
            exact ht (Fin.le_iff_val_le_val.mpr (by
              simp only [Fin.le_iff_val_le_val, Fin.val_castSucc] at hle; exact hle))) i₂)
        i₁
    have hL : ∫⁻ ω, ENNReal.ofReal (∏ j, f j (ω (t j))) * F₁ ω ∂P =
        ENNReal.ofReal (iterFeller S (Fin.append t (fun k ↦ s + u k)) (Fin.append f g) x) := by
      rw [← lintegral_prod_compactFellerPathLaw S hpos hcons x
          (Fin.append t (fun k ↦ s + u k)) hmono_app (Fin.append f g)
          (fun i y ↦ Fin.addCases (fun j ↦ by simp [hf j y]) (fun k ↦ by simp [hg k y]) i)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right, F₁]
      exact (ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hf j _)).symm
    have hR : ∫⁻ ω, ENNReal.ofReal (∏ j, f j (ω (t j))) * F₂ ω ∂P =
        ENNReal.ofReal (iterFeller S (Fin.snoc t s) (Fin.snoc f (iterFeller S u g)) x) := by
      rw [← lintegral_prod_compactFellerPathLaw S hpos hcons x
          (Fin.snoc t s) hmono_snoc (Fin.snoc f (iterFeller S u g))
          (fun i y ↦ Fin.lastCases (by simp [iterFeller_nonneg S hpos u g hg y])
            (fun j ↦ by simp [hf j y]) i)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, F₂]
      exact (ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hf j _)).symm
    rw [hL, hR, iterFeller_append_add_const S hcons s t hts f u g]
  have hμ_univ : μ₁ Set.univ = μ₂ Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
    simpa using hprod_eq (a := 0) Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) Fin.elim0
      (fun i ↦ i.elim0)
  have hμ_cyl : ∀ C ∈ finDimRectCylindersLe (K := K) s, μ₁ C = μ₂ C := by
    rintro C ⟨a, t, E, ht, hts, hE, rfl⟩
    refine finiteMeasure_eq_on_cyl_of_open (μ := μ₁) (ν := μ₂) t (fun U hU ↦ ?_) E hE
    have hCm := measurableSet_cyl t U fun i ↦ (hU i).measurableSet
    rw [withDensity_apply _ hCm, withDensity_apply _ hCm,
      ← lintegral_indicator hCm, ← lintegral_indicator hCm]
    have hrew : ∀ (F : SkorokhodSpace K → ℝ≥0∞) (hFm : Measurable F),
        ∫⁻ ω, (⋂ i, {ω' | ω' (t i) ∈ U i}).indicator F ω ∂P =
          ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (∏ i, openIndicatorApprox (U i) n (ω (t i))) * F ω ∂P := by
      intro F hFm
      rw [← lintegral_iSup
        (f := fun n ω ↦ ENNReal.ofReal (∏ i, openIndicatorApprox (U i) n (ω (t i))) * F ω)
        (fun n ↦ (measurable_prod_openIndicatorApprox t U n).mul hFm)
        (fun _ _ h ω ↦ mul_le_mul_of_nonneg_right
          (mono_ofReal_prod_openIndicatorApprox t U ω h) zero_le)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ENNReal.iSup_mul, iSup_ofReal_prod_openIndicatorApprox t U hU ω]
      classical
      by_cases hω : ω ∈ ⋂ i, {ω' | ω' (t i) ∈ U i} <;> simp [hω]
    rw [hrew F₁ hF₁m, hrew F₂ hF₂m]
    exact iSup_congr fun n ↦ hprod_eq t ht hts (fun i ↦ openIndicatorApprox (U i) n)
      (fun i y ↦ openIndicatorApprox_nonneg (U i) n y)
  have hμ_eq : μ₁ A = μ₂ A := by
    refine MeasurableSpace.induction_on_inter
      (C := fun S' _ ↦ μ₁ S' = μ₂ S')
      (generateFrom_finDimRectCylindersLe_eq s).symm
      (isPiSystem_finDimRectCylindersLe s) (by simp) hμ_cyl (fun S' hS' hEq ↦ ?_)
      (fun f hd hf hEq ↦ ?_) A hA
    · have hS'b : MeasurableSet S' := pathFiltration_le_borel s S' hS'
      rw [measure_compl hS'b (measure_ne_top _ _), measure_compl hS'b (measure_ne_top _ _),
        hμ_univ, hEq]
    · have hfb : ∀ n, MeasurableSet (f n) := fun n ↦ pathFiltration_le_borel s (f n) (hf n)
      rw [measure_iUnion hd hfb, measure_iUnion hd hfb]; exact tsum_congr hEq
  have hAb : MeasurableSet A := pathFiltration_le_borel s A hA
  rwa [withDensity_apply _ hAb, withDensity_apply _ hAb] at hμ_eq

/-- Deterministic-time Markov property for `compactFellerPathLaw`: for any time `s : ℝ≥0`, event
`A` in the natural filtration up to `s`, and Borel set `B` in `SkorokhodSpace K`,
`P_x(A ∩ {shiftPath s ω ∈ B}) = ∫⁻ ω in A, P_{ω s}(B) ∂P_x`. -/
theorem markov_compactFellerPathLaw (x : K) (s : ℝ≥0) {A B : Set (SkorokhodSpace K)}
    (hA : @MeasurableSet (SkorokhodSpace K)
      (⨆ (r : ℝ≥0) (_ : r ≤ s),
        MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω r) inferInstance) A)
    (hB : MeasurableSet B) :
    compactFellerPathLaw S hpos hcons x (A ∩ {ω : SkorokhodSpace K | shiftPath s ω ∈ B}) =
      ∫⁻ ω in A, compactFellerPathLaw S hpos hcons (ω s) B
        ∂(compactFellerPathLaw S hpos hcons x) :=
  pathLaw_shift_eq_of_prod_eq S hpos hcons x (σ := fun _ ↦ s)
    (measurable_shiftPath s)
    ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) s) hB
    fun u hu g hg ↦ lintegral_prod_shift_eq_iterFeller S hpos hcons x s hA u hu g hg

end DeterministicMarkov

/-! ### Strong Markov property at finite right-continuous stopping times -/

section StrongMarkov

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
variable (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
variable (hcons : ∀ t : ℝ≥0, S t 1 = 1)

private noncomputable def dyadicStop (τ : SkorokhodSpace K → ℝ≥0) (n : ℕ)
    (ω : SkorokhodSpace K) : ℝ≥0 :=
  ((Nat.floor ((2 : ℝ) ^ n * (τ ω : ℝ)) + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)

private noncomputable def dyadicLevel (n k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma dyadicStop_gt (τ : SkorokhodSpace K → ℝ≥0) (n : ℕ) (ω : SkorokhodSpace K) :
    τ ω < dyadicStop τ n ω := by
  change (τ ω : ℝ) < (dyadicStop τ n ω : ℝ)
  simp only [dyadicStop, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), mul_comm]
  exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ n * (τ ω : ℝ))

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma tendsto_dyadicStop_nhdsGT (τ : SkorokhodSpace K → ℝ≥0) (ω : SkorokhodSpace K) :
    Tendsto (fun n ↦ dyadicStop τ n ω) atTop (𝓝[>] (τ ω)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    Filter.Eventually.of_forall fun n ↦ dyadicStop_gt τ n ω⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hgt : (τ ω : ℝ) < (dyadicStop τ n ω : ℝ) := dyadicStop_gt τ n ω
  change |(dyadicStop τ n ω : ℝ) - (τ ω : ℝ)| < ε
  rw [abs_of_pos (sub_pos.mpr hgt)]
  simp only [dyadicStop, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos2]
  have hfl : (Nat.floor ((2 : ℝ) ^ n * (τ ω : ℝ)) : ℝ) ≤ (2 : ℝ) ^ n * (τ ω : ℝ) :=
    Nat.floor_le (mul_nonneg hpos2.le (NNReal.coe_nonneg _))
  have h2n : 1 / ε < (2 : ℝ) ^ n :=
    lt_of_lt_of_le (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
      (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have h1 : 1 < ε * (2 : ℝ) ^ n := by have := (div_lt_iff₀ hε).mp h2n; linarith
  push_cast; linarith

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma dyadicStop_eq_level_iff (τ : SkorokhodSpace K → ℝ≥0) (n k : ℕ)
    (ω : SkorokhodSpace K) :
    dyadicStop τ n ω = dyadicLevel n k ↔
      ((k : ℝ≥0) / ((2 : ℝ≥0) ^ n) ≤ τ ω ∧ τ ω < dyadicLevel n k) := by
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos2n : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  simp only [dyadicStop, dyadicLevel, div_left_inj₀ hpos2n.ne', Nat.cast_inj,
    Nat.add_right_cancel_iff]
  rw [Nat.floor_eq_iff (mul_nonneg hpos2.le (NNReal.coe_nonneg _))]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change ((k : ℝ) / (2 : ℝ) ^ n) ≤ (τ ω : ℝ)
      rw [div_le_iff₀ hpos2, mul_comm]; exact h1
    · change (τ ω : ℝ) < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      rw [lt_div_iff₀ hpos2, mul_comm]; push_cast; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' : (k : ℝ) / (2 : ℝ) ^ n ≤ (τ ω : ℝ) := h1
      rw [div_le_iff₀ hpos2, mul_comm] at h1'; exact h1'
    · have h2' : (τ ω : ℝ) < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := h2
      rw [lt_div_iff₀ hpos2, mul_comm] at h2'; push_cast at h2'; exact h2'

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma set_lt_eq_iUnion_le {τ : SkorokhodSpace K → ℝ≥0} {r : ℝ≥0} (hr : 0 < r) :
    {ω | τ ω < r} = ⋃ m : ℕ, {ω | τ ω ≤ r * ((m : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0))} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hlt
    have hpos : (0 : ℝ) < (r : ℝ) - (τ ω : ℝ) := sub_pos.mpr hlt
    obtain ⟨m, hm⟩ := exists_nat_gt ((τ ω : ℝ) / ((r : ℝ) - (τ ω : ℝ)))
    refine ⟨m, ?_⟩
    change (τ ω : ℝ) ≤ (r : ℝ) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ))
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hm1]
    have hmul : (τ ω : ℝ) < (m : ℝ) * ((r : ℝ) - (τ ω : ℝ)) := by
      have := (div_lt_iff₀ hpos).mp hm; linarith
    push_cast; linarith
  · rintro ⟨m, hle⟩
    have hm1 : (m : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self m
    exact lt_of_le_of_lt hle (by simpa using mul_lt_mul_of_pos_left hm1 hr)

omit [CompactSpace K] [BorelSpace K] in
private lemma measurableSet_inter_dyadicStop_eq
    {τ : SkorokhodSpace K → ℝ≥0} {A : Set (SkorokhodSpace K)}
    (hτ : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] {ω | τ ω ≤ t})
    (hA : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] (A ∩ {ω | τ ω ≤ t}))
    (n k : ℕ) :
    MeasurableSet[pathFiltration (dyadicLevel n k)]
      (A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k}) := by
  have hfrac : ∀ {r : ℝ≥0}, 0 < r → ∀ m : ℕ, r * ((m : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) < r :=
    fun hr m ↦ by
      have hm1 : (m : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self m
      simpa using mul_lt_mul_of_pos_left hm1 hr
  have hr : 0 < dyadicLevel n k := by unfold dyadicLevel; positivity
  have hA_lt : MeasurableSet[pathFiltration (dyadicLevel n k)]
      (A ∩ {ω | τ ω < dyadicLevel n k}) := by
    rw [set_lt_eq_iUnion_le hr, Set.inter_iUnion]
    exact MeasurableSet.iUnion fun m ↦ hA _ _ (hfrac hr m)
  have hge : MeasurableSet[pathFiltration (dyadicLevel n k)]
      {ω | (k : ℝ≥0) / ((2 : ℝ≥0) ^ n) ≤ τ ω} := by
    cases k with
    | zero =>
      convert MeasurableSet.univ using 1; ext ω; simp
    | succ k' =>
      set q : ℝ≥0 := ((k' + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)
      have hqpos : 0 < q := by positivity
      have hqlt : q < dyadicLevel n (k' + 1) := by
        unfold dyadicLevel
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (k' + 1)) (by positivity)
      have hlt_m : MeasurableSet[pathFiltration (dyadicLevel n (k' + 1))] {ω | τ ω < q} := by
        rw [set_lt_eq_iUnion_le hqpos]
        exact MeasurableSet.iUnion fun m ↦ hτ _ _ (lt_trans (hfrac hqpos m) hqlt)
      convert hlt_m.compl using 1; ext ω; simp [q, not_lt]
  have hEq : A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k} =
      (A ∩ {ω | τ ω < dyadicLevel n k}) ∩ {ω | (k : ℝ≥0) / ((2 : ℝ≥0) ^ n) ≤ τ ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dyadicStop_eq_level_iff]; tauto
  rw [hEq]; exact hA_lt.inter hge

private lemma measurableSet_dyadicStop_eq {τ : SkorokhodSpace K → ℝ≥0}
    (hτ : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] {ω | τ ω ≤ t}) (n k : ℕ) :
    MeasurableSet {ω : SkorokhodSpace K | dyadicStop τ n ω = dyadicLevel n k} := by
  have h := pathFiltration_le_borel (dyadicLevel n k) _
    (measurableSet_inter_dyadicStop_eq (A := Set.univ) hτ
      (fun t v htv ↦ by rw [Set.univ_inter]; exact hτ t v htv) n k)
  rwa [Set.univ_inter] at h

private lemma measurable_eval_add_dyadicStop {τ : SkorokhodSpace K → ℝ≥0}
    (hτ : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] {ω | τ ω ≤ t})
    (n : ℕ) (v : ℝ≥0) :
    Measurable (fun ω : SkorokhodSpace K ↦ ω (dyadicStop τ n ω + v)) := by
  intro E hE
  have hpre : (fun ω : SkorokhodSpace K ↦ ω (dyadicStop τ n ω + v)) ⁻¹' E =
      ⋃ k : ℕ, ({ω : SkorokhodSpace K | dyadicStop τ n ω = dyadicLevel n k} ∩
        {ω : SkorokhodSpace K | ω (dyadicLevel n k + v) ∈ E}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Nat.floor ((2 : ℝ) ^ n * (τ ω : ℝ)), rfl, h⟩, fun ⟨_, hk, hm⟩ ↦ hk ▸ hm⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (measurableSet_dyadicStop_eq hτ n k).inter (hE.preimage (eval_measurable (dyadicLevel n k + v)))

private lemma measurable_eval_add_stopping {τ : SkorokhodSpace K → ℝ≥0}
    (hτ : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] {ω | τ ω ≤ t}) (u : ℝ≥0) :
    Measurable (fun ω : SkorokhodSpace K ↦ ω (τ ω + u)) := by
  refine measurable_of_tendsto_metrizable (f := fun n ω ↦ ω (dyadicStop τ n ω + u))
    (fun n ↦ measurable_eval_add_dyadicStop hτ n u) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hlim : Tendsto (fun n ↦ dyadicStop τ n ω + u) atTop (𝓝[>] (τ ω + u)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨((tendsto_nhdsWithin_iff.mp (tendsto_dyadicStop_nhdsGT τ ω)).1).add tendsto_const_nhds,
      Filter.Eventually.of_forall fun n ↦ add_lt_add_left (dyadicStop_gt τ n ω) u⟩
  exact (ω.isCadlag.1 (τ ω + u)).tendsto.comp hlim

private lemma measurable_shiftPath_stopping {τ : SkorokhodSpace K → ℝ≥0}
    (hτ : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] {ω | τ ω ≤ t}) :
    Measurable (fun ω : SkorokhodSpace K ↦ shiftPath (τ ω) ω) := by
  rw [SkorokhodSpace.measurable_iff_forall_eval]; intro u
  exact measurable_eval_add_stopping hτ u

private lemma lintegral_prod_stopping (x : K) {τ : SkorokhodSpace K → ℝ≥0}
    {A : Set (SkorokhodSpace K)}
    (hτ : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] {ω | τ ω ≤ t})
    (hA : ∀ t u : ℝ≥0, t < u → MeasurableSet[pathFiltration u] (A ∩ {ω | τ ω ≤ t}))
    {b : ℕ} (u : Fin b → ℝ≥0) (hu : Monotone u)
    (g : Fin b → C(K, ℝ)) (hg : ∀ j y, 0 ≤ g j y) :
    ∫⁻ ω in A, ENNReal.ofReal (∏ j, g j (shiftPath (τ ω) ω (u j)))
        ∂(compactFellerPathLaw S hpos hcons x) =
      ∫⁻ ω in A, ENNReal.ofReal (iterFeller S u g (ω (τ ω)))
        ∂(compactFellerPathLaw S hpos hcons x) := by
  set P := compactFellerPathLaw S hpos hcons x
  have hEn : ∀ n k, MeasurableSet (A ∩ {ω : SkorokhodSpace K | dyadicStop τ n ω =
    dyadicLevel n k}) :=
    fun n k ↦ pathFiltration_le_borel _ _ (measurableSet_inter_dyadicStop_eq hτ hA n k)
  have hdisj : ∀ n, Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      A ∩ {ω : SkorokhodSpace K | dyadicStop τ n ω = dyadicLevel n k}) := fun n i j hij ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hij (by
      have heq : dyadicLevel n i = dyadicLevel n j := h₁.2.symm.trans h₂.2
      unfold dyadicLevel at heq
      have hpos2 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
      have := (div_left_inj₀ hpos2.ne').mp heq
      exact_mod_cast Nat.add_right_cancel (by exact_mod_cast this))
  have hunion : ∀ n, A = ⋃ k : ℕ, (A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k}) := fun n ↦ by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Nat.floor ((2 : ℝ) ^ n * (τ ω : ℝ)), h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hprod_bound : ∀ y : Fin b → K, ‖∏ j, g j (y j)‖ ≤ ∏ j, ‖g j‖ := fun y ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun j _ ↦ ContinuousMap.norm_coe_le_norm (g j) _)
  have hEq_n : ∀ n : ℕ,
      ∫ ω in A, ∏ j, g j (ω (dyadicStop τ n ω + u j)) ∂P =
        ∫ ω in A, iterFeller S u g (ω (dyadicStop τ n ω)) ∂P := fun n ↦ by
    have hl_eq :
        ∫⁻ ω in A, ENNReal.ofReal (∏ j, g j (ω (dyadicStop τ n ω + u j))) ∂P =
          ∫⁻ ω in A, ENNReal.ofReal (iterFeller S u g (ω (dyadicStop τ n ω))) ∂P := by
      nth_rw 1 [hunion n]; nth_rw 2 [hunion n]
      rw [lintegral_iUnion (hEn n) (hdisj n), lintegral_iUnion (hEn n) (hdisj n)]
      refine tsum_congr fun k ↦ ?_
      have hL : ∫⁻ ω in A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k},
            ENNReal.ofReal (∏ j, g j (ω (dyadicStop τ n ω + u j))) ∂P =
          ∫⁻ ω in A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k},
            ENNReal.ofReal (∏ j, g j (ω (dyadicLevel n k + u j))) ∂P :=
        setLIntegral_congr_fun (hEn n k) fun ω hω ↦ by rw [hω.2]
      have hR : ∫⁻ ω in A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k},
            ENNReal.ofReal (iterFeller S u g (ω (dyadicStop τ n ω))) ∂P =
          ∫⁻ ω in A ∩ {ω | dyadicStop τ n ω = dyadicLevel n k},
            ENNReal.ofReal (iterFeller S u g (ω (dyadicLevel n k))) ∂P :=
        setLIntegral_congr_fun (hEn n k) fun ω hω ↦ by rw [hω.2]
      rw [hL, hR]
      exact lintegral_prod_shift_eq_iterFeller S hpos hcons x (dyadicLevel n k)
        (measurableSet_inter_dyadicStop_eq hτ hA n k) u hu g hg
    have hint1 : IntegrableOn (fun ω ↦ ∏ j, g j (ω (dyadicStop τ n ω + u j))) A P :=
      Integrable.of_bound
        (Finset.measurable_prod _ fun j _ ↦ (g j).continuous.measurable.comp
          (measurable_eval_add_dyadicStop hτ n (u j))).aestronglyMeasurable
        (∏ j, ‖g j‖) (Filter.Eventually.of_forall fun ω ↦ hprod_bound _)
    have hint2 : IntegrableOn (fun ω ↦ iterFeller S u g (ω (dyadicStop τ n ω))) A P :=
      Integrable.of_bound
        ((iterFeller S u g).continuous.measurable.comp
          (by simpa using measurable_eval_add_dyadicStop hτ n 0)).aestronglyMeasurable
        ‖iterFeller S u g‖ (Filter.Eventually.of_forall fun ω ↦
          ContinuousMap.norm_coe_le_norm (iterFeller S u g) _)
    have hnn1 : 0 ≤ᵐ[P.restrict A] fun ω ↦ ∏ j, g j (ω (dyadicStop τ n ω + u j)) :=
      Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦ hg j _
    have hnn2 : 0 ≤ᵐ[P.restrict A] fun ω ↦ iterFeller S u g (ω (dyadicStop τ n ω)) :=
      Filter.Eventually.of_forall fun _ ↦ iterFeller_nonneg S hpos u g hg _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint1 hnn1,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint2 hnn2] at hl_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn1)
      (integral_nonneg_of_ae hnn2)).mp hl_eq
  have hlimL : Tendsto (fun n ↦ ∫ ω in A, ∏ j, g j (ω (dyadicStop τ n ω + u j)) ∂P) atTop
      (𝓝 (∫ ω in A, ∏ j, g j (ω (τ ω + u j)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∏ j : Fin b, ‖g j‖)
      (fun n ↦ (Finset.measurable_prod _ fun j _ ↦
        (g j).continuous.measurable.comp
          (measurable_eval_add_dyadicStop hτ n (u j))).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ hprod_bound _)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcont : Continuous (fun y : Fin b → K ↦ ∏ j, g j (y j)) := by fun_prop
    refine hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j ↦ ?_)
    have hlim : Tendsto (fun n ↦ dyadicStop τ n ω + u j) atTop (𝓝[>] (τ ω + u j)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨((tendsto_nhdsWithin_iff.mp (tendsto_dyadicStop_nhdsGT τ ω)).1).add tendsto_const_nhds,
        Filter.Eventually.of_forall fun n ↦ add_lt_add_left (dyadicStop_gt τ n ω) (u j)⟩
    exact (ω.isCadlag.1 (τ ω + u j)).tendsto.comp hlim
  have hlimR : Tendsto (fun n ↦ ∫ ω in A, iterFeller S u g (ω (dyadicStop τ n ω)) ∂P) atTop
      (𝓝 (∫ ω in A, iterFeller S u g (ω (τ ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖iterFeller S u g‖)
      (fun n ↦ ((iterFeller S u g).continuous.measurable.comp
        (by simpa using measurable_eval_add_dyadicStop hτ n 0)).aestronglyMeasurable)
      (integrable_const _)
      (fun _ ↦ Filter.Eventually.of_forall fun ω ↦
        ContinuousMap.norm_coe_le_norm (iterFeller S u g) _)
      (Filter.Eventually.of_forall fun ω ↦
        (iterFeller S u g).continuous.continuousAt.tendsto.comp
          ((ω.isCadlag.1 (τ ω)).tendsto.comp (tendsto_dyadicStop_nhdsGT τ ω)))
  have hint_eq : ∫ ω in A, ∏ j, g j (ω (τ ω + u j)) ∂P =
      ∫ ω in A, iterFeller S u g (ω (τ ω)) ∂P :=
    tendsto_nhds_unique hlimL (by simpa only [hEq_n] using hlimR)
  have hintL : IntegrableOn (fun ω ↦ ∏ j, g j (ω (τ ω + u j))) A P :=
    Integrable.of_bound
      (Finset.measurable_prod _ fun j _ ↦ (g j).continuous.measurable.comp
        (measurable_eval_add_stopping hτ (u j))).aestronglyMeasurable
      (∏ j, ‖g j‖) (Filter.Eventually.of_forall fun ω ↦ hprod_bound _)
  have hintR : IntegrableOn (fun ω ↦ iterFeller S u g (ω (τ ω))) A P :=
    Integrable.of_bound
      ((iterFeller S u g).continuous.measurable.comp
        (by simpa using measurable_eval_add_stopping hτ 0)).aestronglyMeasurable
      ‖iterFeller S u g‖ (Filter.Eventually.of_forall fun ω ↦
        ContinuousMap.norm_coe_le_norm (iterFeller S u g) _)
  simp_rw [shiftPath_apply]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintL
      (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦ hg j _),
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintR
      (Filter.Eventually.of_forall fun _ ↦ iterFeller_nonneg S hpos u g hg _),
    hint_eq]

/-- Strong Markov property for `compactFellerPathLaw` at any finite right-continuous stopping time
`τ : SkorokhodSpace K → ℝ≥0`. -/
theorem strongMarkov_compactFellerPathLaw (x : K) (τ : SkorokhodSpace K → ℝ≥0)
    (A B : Set (SkorokhodSpace K))
    (hτ : ∀ (t u : ℝ≥0), t < u →
      @MeasurableSet (SkorokhodSpace K)
        (⨆ (s : ℝ≥0) (_ : s ≤ u),
          MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance)
        {ω | τ ω ≤ t})
    (hA : ∀ (t u : ℝ≥0), t < u →
      @MeasurableSet (SkorokhodSpace K)
        (⨆ (s : ℝ≥0) (_ : s ≤ u),
          MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance)
        (A ∩ {ω | τ ω ≤ t}))
    (hB : MeasurableSet B) :
    compactFellerPathLaw S hpos hcons x (A ∩ {ω : SkorokhodSpace K | shiftPath (τ ω) ω ∈ B}) =
      ∫⁻ ω in A, compactFellerPathLaw S hpos hcons (ω (τ ω)) B
        ∂(compactFellerPathLaw S hpos hcons x) :=
  pathLaw_shift_eq_of_prod_eq S hpos hcons x (σ := τ)
    (measurable_shiftPath_stopping hτ)
    (by simpa using measurable_eval_add_stopping hτ 0) hB
    fun u hu g hg ↦ lintegral_prod_stopping S hpos hcons x hτ hA u hu g hg

end StrongMarkov

/-! ### Laplace resolvent identity, main theorem, and non-degenerate witness -/

section MainTheorem

/-- The Laplace transform of the path-law expectations recovers the contraction semigroup
resolvent `S.resolvent α hα g x`. -/
theorem laplace_resolvent_compactFellerPathLaw
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1)
    (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)) (x : K) :
    ∫ t in Set.Ici (0 : ℝ),
      Real.exp (-α * t) *
        ∫ ω : SkorokhodSpace K, g (ω t.toNNReal) ∂(compactFellerPathLaw S hpos hcons x) =
      S.resolvent α hα g x := by
  rw [compactFeller_resolvent_eval_eq S α hα g x, MeasureTheory.restrict_Ioi_eq_restrict_Ici]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  rw [integral_eval_compactFellerPathLaw S hpos hcons t.toNNReal g x,
    S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply,
    neg_mul]

/-- Unconditional existence of a Borel measurable family of càdlàg strong Markov path laws on
`SkorokhodSpace K` realizing any positive conservative strongly continuous contraction semigroup
on `C(K, ℝ)` over a compact metric Borel space `K`, together with its Laplace resolvent. -/
theorem exists_cadlag_strongMarkov_of_compactFeller
    {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) :
    ∃ P : K → Measure (SkorokhodSpace K),
      (∀ x : K, IsProbabilityMeasure (P x) ∧ P x {ω : SkorokhodSpace K | ω 0 = x} = 1) ∧
      (∀ B : Set (SkorokhodSpace K), MeasurableSet B → Measurable (fun x : K ↦ P x B)) ∧
      (∀ (x : K) (τ : SkorokhodSpace K → ℝ≥0) (A B : Set (SkorokhodSpace K)),
        (∀ (t u : ℝ≥0), t < u →
          @MeasurableSet (SkorokhodSpace K)
            (⨆ (s : ℝ≥0) (_ : s ≤ u),
              MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance)
            {ω | τ ω ≤ t}) →
        (∀ (t u : ℝ≥0), t < u →
          @MeasurableSet (SkorokhodSpace K)
            (⨆ (s : ℝ≥0) (_ : s ≤ u),
              MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance)
            (A ∩ {ω | τ ω ≤ t})) →
        MeasurableSet B →
        P x (A ∩ {ω : SkorokhodSpace K |
            (⟨fun t ↦ ω (τ ω + t),
              isCadlag_comp_continuous_strictMono ω.isCadlag
                (continuous_const.add continuous_id)
                fun _ _ h ↦ by simpa [add_comm] using add_lt_add_left h (τ ω)⟩ :
              SkorokhodSpace K) ∈ B}) =
          ∫⁻ ω in A, P (ω (τ ω)) B ∂(P x)) ∧
      (∀ (t : ℝ≥0) (g : C(K, ℝ)) (x : K),
        ∫ ω : SkorokhodSpace K, g (ω t) ∂(P x) = S t g x) ∧
      (∀ (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)) (x : K),
        ∫ t in Set.Ici (0 : ℝ),
          Real.exp (-α * t) * ∫ ω : SkorokhodSpace K, g (ω t.toNNReal) ∂(P x) =
            S.resolvent α hα g x) :=
  ⟨compactFellerPathLaw S hpos hcons,
    fun x ↦ ⟨isProbabilityMeasure_compactFellerPathLaw S hpos hcons x,
      compactFellerPathLaw_eval_zero S hpos hcons x⟩,
    fun B hB ↦ measurable_compactFellerPathLaw S hpos hcons B hB,
    fun x τ A B hτ hA hB ↦ strongMarkov_compactFellerPathLaw S hpos hcons x τ A B hτ hA hB,
    fun t g x ↦ integral_eval_compactFellerPathLaw S hpos hcons t g x,
    fun α hα g x ↦ laplace_resolvent_compactFellerPathLaw S hpos hcons α hα g x⟩

/-- Non-degenerate witness on the compact interval `[0, 1]`: the identity contraction semigroup
admits a strong Markov càdlàg path-law family `P` with distinct laws at `0` and `1`. -/
private theorem exists_cadlag_strongMarkov_unitInterval_witness :
    let K := Set.Icc (0 : ℝ) 1
    let S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) :=
      { toFun := fun _ ↦ ContinuousLinearMap.id ℝ C(K, ℝ)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        continuousAt_zero' := fun _ ↦ continuousAt_const
        contracting := fun _ ↦ ContinuousLinearMap.norm_id_le }
    ∃ P : K → Measure (SkorokhodSpace K),
      P ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ≠ P ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ ∧
      (∀ x : K, IsProbabilityMeasure (P x) ∧ P x {ω : SkorokhodSpace K | ω 0 = x} = 1) ∧
      (∀ (x : K) (τ : SkorokhodSpace K → ℝ≥0) (A B : Set (SkorokhodSpace K)),
        (∀ (t u : ℝ≥0), t < u →
          @MeasurableSet (SkorokhodSpace K)
            (⨆ (s : ℝ≥0) (_ : s ≤ u),
              MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance)
            {ω | τ ω ≤ t}) →
        (∀ (t u : ℝ≥0), t < u →
          @MeasurableSet (SkorokhodSpace K)
            (⨆ (s : ℝ≥0) (_ : s ≤ u),
              MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance)
            (A ∩ {ω | τ ω ≤ t})) →
        MeasurableSet B →
        P x (A ∩ {ω : SkorokhodSpace K |
            (⟨fun t ↦ ω (τ ω + t),
              isCadlag_comp_continuous_strictMono ω.isCadlag
                (continuous_const.add continuous_id)
                fun _ _ h ↦ by simpa [add_comm] using add_lt_add_left h (τ ω)⟩ :
              SkorokhodSpace K) ∈ B}) =
          ∫⁻ ω in A, P (ω (τ ω)) B ∂(P x)) ∧
      (∀ (t : ℝ≥0) (g : C(K, ℝ)) (x : K),
        ∫ ω : SkorokhodSpace K, g (ω t) ∂(P x) = S t g x) := by
  intro K S
  obtain ⟨P, hprob, _, hsm, heval, _⟩ :=
    exists_cadlag_strongMarkov_of_compactFeller (K := K) S (fun _ _ hg x ↦ hg x) (fun _ ↦ rfl)
  refine ⟨P, fun hEq ↦ ?_, hprob, hsm, heval⟩
  let g : C(K, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 := heval 0 g ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have h1 := heval 0 g ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  rw [hEq, h1] at h0
  exact zero_ne_one h0.symm

end MainTheorem

end PaperLib.ProbabilityTheory
