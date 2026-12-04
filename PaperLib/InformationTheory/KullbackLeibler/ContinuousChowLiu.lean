module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuous Chow–Liu and Weakly Meshed KL Decompositions

Continuous density-based tree-Markov and weakly meshed Markov models on finite products of
σ-finite measure spaces, automatic normalization, Kullback–Leibler (KL) divergence decompositions
via multi-information, mutual information, and relative differential entropy, and a non-degenerate
correlated continuous Gaussian witness. All proofs use only standard Lean axioms.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Section 1: Rooted parent maps -/

/-- A rooted parent map `pa : V → V` with root `r : V` fixes `r` and routes every vertex to `r`. -/
def IsRootedParentMap {V : Type*} (r : V) (pa : V → V) : Prop :=
  pa r = r ∧ ∀ v, ∃ k : ℕ, pa^[k] v = r

/-- Definitional unfolding of `IsRootedParentMap`. -/
theorem isRootedParentMap_def {V : Type*} (r : V) (pa : V → V) :
    IsRootedParentMap r pa ↔ pa r = r ∧ ∀ v, ∃ k : ℕ, pa^[k] v = r := by rfl

/-- The root is fixed by a rooted parent map. -/
theorem IsRootedParentMap.root_eq {V : Type*} {r : V} {pa : V → V}
    (h : IsRootedParentMap r pa) : pa r = r := h.1

/-- Every vertex reaches the root in finitely many iterations of a rooted parent map. -/
theorem IsRootedParentMap.exists_iterate_eq_root {V : Type*} {r : V} {pa : V → V}
    (h : IsRootedParentMap r pa) (v : V) : ∃ k : ℕ, pa^[k] v = r := h.2 v

/-- Every non-root vertex in a rooted parent map differs from its parent. -/
theorem IsRootedParentMap.parent_ne_self {V : Type*} {r : V} {pa : V → V}
    (h : IsRootedParentMap r pa) {v : V} (hv : v ≠ r) : pa v ≠ v := by
  intro hfix; rcases h.2 v with ⟨k, hk⟩
  have hiter : ∀ n : ℕ, pa^[n] v = v := fun n ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) n
  exact hv (by rw [← hiter k, hk])

/-- On a finite vertex set with a non-root vertex, a rooted parent map admits a leaf. -/
theorem IsRootedParentMap.exists_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {r : V} {pa : V → V} (h : IsRootedParentMap r pa) (hne : (Finset.univ.erase r).Nonempty) :
    ∃ u ∈ Finset.univ.erase r, ∀ v ∈ Finset.univ.erase r, pa v ≠ u := by
  classical
  let depth : V → ℕ := fun v ↦ Nat.find (h.2 v)
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image (Finset.univ.erase r) depth hne
  refine ⟨u, hu_mem, fun v hv hpa ↦ ?_⟩
  have hpos : 0 < depth v := by
    by_contra h0; exact (Finset.mem_erase.mp hv).1 (by
      simpa [depth, Nat.eq_zero_of_not_pos h0] using Nat.find_spec (h.2 v))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hle : depth (pa v) ≤ m := Nat.find_min' (h.2 (pa v))
    (by simpa [Function.iterate_succ_apply, depth, hm] using Nat.find_spec (h.2 v))
  have := hu_max v hv; rw [hpa] at hle; omega

/-- On a finite vertex set of cardinality at least `2`, a rooted parent map admits a leaf. -/
theorem IsRootedParentMap.exists_leaf_of_two_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {r : V} {pa : V → V} (h : IsRootedParentMap r pa) (hcard : 2 ≤ Fintype.card V) :
    ∃ u ∈ Finset.univ.erase r, ∀ v ∈ Finset.univ.erase r, pa v ≠ u :=
  h.exists_leaf (Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega))

/-! ### Section 2: Continuous tree-Markov and weakly meshed densities and measures -/

section Densities
variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}

/-- Continuous tree-Markov density with root `r` and parent map `pa`. -/
noncomputable def treeMarkovDensity (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    (r : V) (pa : V → V) (x : ∀ v, α v) : ℝ :=
  pMarg r (x r) *
    ∏ v ∈ Finset.univ.erase r, pPair v (pa v) (x v) (x (pa v)) / pMarg (pa v) (x (pa v))

/-- Definitional unfolding of `treeMarkovDensity`. -/
theorem treeMarkovDensity_def (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    (r : V) (pa : V → V) : treeMarkovDensity pMarg pPair r pa = fun x ↦ pMarg r (x r) *
      ∏ v ∈ Finset.univ.erase r, pPair v (pa v) (x v) (x (pa v)) / pMarg (pa v) (x (pa v)) := by rfl

/-- Evaluation formula for `treeMarkovDensity`. -/
@[simp] theorem treeMarkovDensity_apply (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    (r : V) (pa : V → V) (x : ∀ v, α v) : treeMarkovDensity pMarg pPair r pa x = pMarg r (x r) *
      ∏ v ∈ Finset.univ.erase r, pPair v (pa v) (x v) (x (pa v)) / pMarg (pa v) (x (pa v)) := by rfl

/-- Continuous tree-Markov measure with reference product measure `Measure.pi ν`. -/
noncomputable def treeMarkovMeasure [∀ v, MeasurableSpace (α v)]
    (ν : ∀ v, Measure (α v)) (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    (r : V) (pa : V → V) : Measure (∀ v, α v) :=
  (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (treeMarkovDensity pMarg pPair r pa x))

/-- Definitional unfolding of `treeMarkovMeasure`. -/
theorem treeMarkovMeasure_def [∀ v, MeasurableSpace (α v)]
    (ν : ∀ v, Measure (α v)) (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    (r : V) (pa : V → V) : treeMarkovMeasure ν pMarg pPair r pa = (Measure.pi ν).withDensity
      (fun x ↦ ENNReal.ofReal (treeMarkovDensity pMarg pPair r pa x)) := by rfl

/-- Continuous weakly meshed Markov density with two-parent node `m` conditioned on `(p₁, p₂)`. -/
noncomputable def weaklyMeshMarkovDensity (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    {m p₁ p₂ : V} (pTriple : α m → α p₁ → α p₂ → ℝ) (r : V) (pa : V → V) (x : ∀ v, α v) : ℝ :=
  pMarg r (x r) * (pTriple (x m) (x p₁) (x p₂) / pPair p₁ p₂ (x p₁) (x p₂)) *
    ∏ v ∈ (Finset.univ.erase r).erase m, pPair v (pa v) (x v) (x (pa v)) / pMarg (pa v) (x (pa v))

/-- Definitional unfolding of `weaklyMeshMarkovDensity`. -/
theorem weaklyMeshMarkovDensity_def (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    {m p₁ p₂ : V} (pTriple : α m → α p₁ → α p₂ → ℝ) (r : V) (pa : V → V) :
    weaklyMeshMarkovDensity pMarg pPair pTriple r pa = fun x ↦
      pMarg r (x r) * (pTriple (x m) (x p₁) (x p₂) / pPair p₁ p₂ (x p₁) (x p₂)) *
        ∏ v ∈ (Finset.univ.erase r).erase m,
          pPair v (pa v) (x v) (x (pa v)) / pMarg (pa v) (x (pa v)) := by rfl

/-- Evaluation formula for `weaklyMeshMarkovDensity`. -/
@[simp] theorem weaklyMeshMarkovDensity_apply (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    {m p₁ p₂ : V} (pTriple : α m → α p₁ → α p₂ → ℝ) (r : V) (pa : V → V) (x : ∀ v, α v) :
    weaklyMeshMarkovDensity pMarg pPair pTriple r pa x =
      pMarg r (x r) * (pTriple (x m) (x p₁) (x p₂) / pPair p₁ p₂ (x p₁) (x p₂)) *
        ∏ v ∈ (Finset.univ.erase r).erase m,
          pPair v (pa v) (x v) (x (pa v)) / pMarg (pa v) (x (pa v)) := by rfl

/-- Continuous weakly meshed Markov measure with reference product measure `Measure.pi ν`. -/
noncomputable def weaklyMeshMarkovMeasure [∀ v, MeasurableSpace (α v)]
    (ν : ∀ v, Measure (α v)) (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    {m p₁ p₂ : V} (pTriple : α m → α p₁ → α p₂ → ℝ) (r : V) (pa : V → V) : Measure (∀ v, α v) :=
  (Measure.pi ν).withDensity
    (fun x ↦ ENNReal.ofReal (weaklyMeshMarkovDensity pMarg pPair pTriple r pa x))

/-- Definitional unfolding of `weaklyMeshMarkovMeasure`. -/
theorem weaklyMeshMarkovMeasure_def [∀ v, MeasurableSpace (α v)]
    (ν : ∀ v, Measure (α v)) (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ)
    {m p₁ p₂ : V} (pTriple : α m → α p₁ → α p₂ → ℝ) (r : V) (pa : V → V) :
    weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa = (Measure.pi ν).withDensity
      (fun x ↦ ENNReal.ofReal (weaklyMeshMarkovDensity pMarg pPair pTriple r pa x)) := by rfl

end Densities

/-! ### Private measure-theoretic helpers -/

private lemma integrable_and_integral_finset_sum {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨ht1, ht2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a t)
    have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ t, f i x) μ := ha'.add ht1
    exact ⟨by simpa [Finset.sum_insert ha] using hadd, by
      simp_rw [Finset.sum_insert ha]; rw [integral_add ha' ht1, ht2]⟩
private lemma absolutelyContinuous_withDensity_of_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) :
    μ ≪ μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    have hm : Measurable (fun x ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hm] at h0
    simpa [ae_iff] using h0.mono fun x hx0 ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne' hx0
private lemma withDensity_prod_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity f)] [SigmaFinite (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) = (μ.prod ν).withDensity (fun p ↦ f p.1 * g p.2) :=
  Measure.prod_eq (μ := μ.withDensity f) (ν := ν.withDensity g) fun s t hs ht ↦ by
    have hm : Measurable (fun p : X × Y ↦ s.indicator f p.1 * t.indicator g p.2) :=
      ((hf.indicator hs).comp measurable_fst).mul ((hg.indicator ht).comp measurable_snd)
    rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht,
      ← lintegral_indicator (hs.prod ht),
      show (s ×ˢ t).indicator (fun p : X × Y ↦ f p.1 * g p.2) = fun p ↦
          s.indicator f p.1 * t.indicator g p.2 from funext fun p ↦ by
        by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.2 ∈ t <;> simp [h1, h2],
      lintegral_prod _ hm.aemeasurable]; simp_rw [lintegral_const_mul _ (hg.indicator ht)]
    rw [lintegral_mul_const _ (hf.indicator hs), lintegral_indicator hs, lintegral_indicator ht]
private lemma measurePreserving_piUnique {V : Type*} [Fintype V] [Unique V]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] (ν : ∀ v, Measure (α v)) [∀ v, SigmaFinite (ν v)] :
    MeasurePreserving (MeasurableEquiv.piUnique α) (Measure.pi ν) (ν default) :=
  (⟨(MeasurableEquiv.piUnique α).symm.measurable, (Measure.pi_eq fun s hs ↦ by
    rw [Measure.map_apply (MeasurableEquiv.piUnique α).symm.measurable (MeasurableSet.univ_pi hs),
      show (MeasurableEquiv.piUnique α).symm ⁻¹' Set.univ.pi s = s default by
        ext a; simp only [Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun h ↦ by simpa [MeasurableEquiv.piUnique] using h default,
          fun ha i ↦ by rw [Unique.eq_default i]; simpa [MeasurableEquiv.piUnique] using ha⟩,
      Fintype.prod_unique]).symm⟩ :
    MeasurePreserving (MeasurableEquiv.piUnique α).symm (ν default) (Measure.pi ν)).symm
private lemma lintegral_pi_split_one {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] (ν : ∀ v, Measure (α v)) [∀ v, SigmaFinite (ν v)]
    (u : V) {f : (∀ v, α v) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi ν) = ∫⁻ y : (∀ v : {v : V // v ≠ u}, α v.1),
      ∫⁻ a : α u, f (fun v ↦ if h : v = u then h ▸ a else y ⟨v, h⟩) ∂(ν u)
      ∂(Measure.pi fun v : {v : V // v ≠ u} ↦ ν v.1) := by
  let p : V → Prop := fun v ↦ v ≠ u; let e := MeasurableEquiv.piEquivPiSubtypeProd α p
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd ν p
  let : Unique {v : V // ¬ p v} :=
    { default := ⟨u, not_not.mpr rfl⟩, uniq := fun ⟨_, hv⟩ ↦ Subtype.ext (not_not.mp hv) }
  have hfe : Measurable (fun z ↦ f (e.symm z)) := hf.comp e.symm.measurable
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, lintegral_prod _ hfe.aemeasurable]
  refine lintegral_congr fun y ↦ (lintegral_congr fun w ↦ congrArg f (funext fun v ↦ by
    by_cases hvu : v = u
    · subst hvu; simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        MeasurableEquiv.piUnique, p]; rfl
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hvu])).trans
    ((measurePreserving_piUnique (fun v : {v : V // ¬ p v} ↦ ν v.1)).lintegral_comp_emb
      (MeasurableEquiv.piUnique (fun v : {v : V // ¬ p v} ↦ α v.1)).measurableEmbedding
      (fun a : α u ↦ f (fun v ↦ if h : v = u then h ▸ a else y ⟨v, h⟩)))
private lemma lintegral_pi_prod_eq_prod :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {β : W → Type*} [∀ w, MeasurableSpace (β w)]
      (μ : ∀ w, Measure (β w)) [∀ w, SigmaFinite (μ w)] (g : ∀ w, β w → ℝ≥0∞),
      (∀ w, Measurable (g w)) → Fintype.card W = n →
      ∫⁻ x, ∏ w : W, g w (x w) ∂(Measure.pi μ) = ∏ w : W, ∫⁻ a, g w a ∂(μ w) := by
  intro n; induction n with
  | zero =>
    intro W _ β _ μ _ g _ hn; have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    rw [show (fun x : ∀ w, β w ↦ ∏ w : W, g w (x w)) = fun _ ↦ 1 from funext fun _ ↦ by simp,
      lintegral_const, Finset.prod_eq_one (fun w _ ↦ (IsEmpty.false w).elim)]; simp
  | succ n ih =>
    intro W _ β _ μ _ g hg hn; classical
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
    have hmp : Measurable (fun x : ∀ w, β w ↦ ∏ w : W, g w (x w)) :=
      Finset.measurable_prod Finset.univ fun w _ ↦ (hg w).comp (measurable_pi_apply w)
    rw [lintegral_pi_split_one μ u hmp]
    simp_rw [show ∀ y : ∀ w : {w : W // w ≠ u}, β w.1,
        ∫⁻ a : β u, ∏ w : W, g w (if h : w = u then h ▸ a else y ⟨w, h⟩) ∂(μ u) =
          (∏ w : {w : W // w ≠ u}, g w.1 (y w)) * ∫⁻ a : β u, g u a ∂(μ u) from fun y ↦ by
      simp_rw [show ∀ a : β u, ∏ w : W, g w (if h : w = u then h ▸ a else y ⟨w, h⟩) =
          (∏ w : {w : W // w ≠ u}, g w.1 (y w)) * g u a from fun a ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), mul_comm]
        exact congrArg₂ (· * ·) (Finset.prod_bij
          (fun w hw ↦ (⟨w, (Finset.mem_erase.mp hw).1⟩ : {w : W // w ≠ u}))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
          fun w hw ↦ by simp [(Finset.mem_erase.mp hw).1]) (by simp)]
      exact lintegral_const_mul _ (hg u)]
    have hmp' : Measurable (fun y : ∀ w : {w : W // w ≠ u}, β w.1 ↦
        ∏ w : {w : W // w ≠ u}, g w.1 (y w)) :=
      Finset.measurable_prod Finset.univ fun w _ ↦ (hg w.1).comp (measurable_pi_apply w)
    rw [lintegral_mul_const _ hmp', ih (fun w : {w : W // w ≠ u} ↦ μ w.1) (fun w ↦ g w.1)
      (fun w ↦ hg w.1) (by
        have : Fintype.card {w : W // w ≠ u} = Fintype.card W - 1 := by
          simp [Fintype.card_subtype_compl]
        omega),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), mul_comm]
    congr 1; exact Finset.prod_bij (fun w _ ↦ w.1)
      (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
private lemma pi_withDensity_aux {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] (ν : ∀ v, Measure (α v)) [∀ v, SigmaFinite (ν v)]
    (f : ∀ v, α v → ℝ≥0∞) (hf : ∀ v, Measurable (f v))
    [∀ v, SigmaFinite ((ν v).withDensity (f v))] :
    Measure.pi (fun v ↦ (ν v).withDensity (f v)) =
      (Measure.pi ν).withDensity (fun x ↦ ∏ v : V, f v (x v)) := Measure.pi_eq fun s hs ↦ by
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs),
    show (Set.univ.pi s).indicator (fun x : ∀ v, α v ↦ ∏ v : V, f v (x v)) =
      fun x ↦ ∏ v : V, (s v).indicator (f v) (x v) from funext fun x ↦ by
        by_cases hx : x ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hx]; exact Finset.prod_congr rfl fun v _ ↦
            (Set.indicator_of_mem (hx v (Set.mem_univ v)) _).symm
        · rw [Set.indicator_of_notMem hx]; simp only [Set.mem_univ_pi, not_forall] at hx
          obtain ⟨v₀, hv₀⟩ := hx
          exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (Set.indicator_of_notMem hv₀ _)).symm,
    lintegral_pi_prod_eq_prod (Fintype.card V) ν
      (fun v ↦ (s v).indicator (f v)) (fun v ↦ (hf v).indicator (hs v)) rfl]
  exact Finset.prod_congr rfl fun v _ ↦ by
    rw [withDensity_apply _ (hs v), lintegral_indicator (hs v)]
private lemma map_eval_pi_absolutelyContinuous {V : Type*} [Fintype V]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] (ν : ∀ v, Measure (α v)) [∀ v, SigmaFinite (ν v)]
    (w : V) : (Measure.pi ν).map (Function.eval w) ≪ ν w := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply w) hs,
    show Function.eval w ⁻¹' s = Set.univ.pi (Function.update (fun _ ↦ Set.univ) w s) by
      ext x; simp only [Set.mem_preimage, Function.eval, Set.mem_univ_pi]
      exact ⟨fun hx v ↦ by by_cases hv : v = w <;> [subst hv; simp [hv]]; simpa using hx,
        fun h ↦ by simpa using h w⟩, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hzero])
private lemma map_pair_pi_absolutelyContinuous {V : Type*} [Fintype V]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] (ν : ∀ v, Measure (α v)) [∀ v, SigmaFinite (ν v)]
    {p₁ p₂ : V} (hne : p₁ ≠ p₂) :
    (Measure.pi ν).map (fun x : ∀ v, α v ↦ (x p₁, x p₂)) ≪ (ν p₁).prod (ν p₂) := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun S hS hzero ↦ ?_
  have hφ : Measurable (fun x : ∀ v, α v ↦ (x p₁, x p₂)) :=
    (measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂)
  have hm_ind : Measurable (fun x : ∀ v, α v ↦ S.indicator (1 : α p₁ × α p₂ → ℝ≥0∞) (x p₁, x p₂)) :=
    (measurable_const.indicator hS).comp hφ
  rw [Measure.map_apply hφ hS, ← lintegral_indicator_one (hφ hS),
    show (fun x : ∀ v, α v ↦ ((fun y : ∀ v, α v ↦ (y p₁, y p₂)) ⁻¹' S).indicator
        (1 : (∀ v, α v) → ℝ≥0∞) x) =
      fun x ↦ S.indicator (1 : α p₁ × α p₂ → ℝ≥0∞) (x p₁, x p₂) from
        funext fun x ↦ by by_cases hx : (x p₁, x p₂) ∈ S <;> simp [hx],
    lintegral_pi_split_one ν p₁ hm_ind]
  let p₂' : {v : V // v ≠ p₁} := ⟨p₂, hne.symm⟩
  have hmeas_y : Measurable (fun y : ∀ v : {v : V // v ≠ p₁}, α v.1 ↦
      ∫⁻ a : α p₁, S.indicator (1 : α p₁ × α p₂ → ℝ≥0∞) (a, y p₂') ∂(ν p₁)) :=
    ((measurable_const.indicator hS).lintegral_prod_left').comp (measurable_pi_apply p₂')
  rw [show (∫⁻ y : ∀ v : {v : V // v ≠ p₁}, α v.1, ∫⁻ a : α p₁,
        S.indicator (1 : α p₁ × α p₂ → ℝ≥0∞) ((if h : p₁ = p₁ then h ▸ a else y ⟨p₁, h⟩),
          (if h : p₂ = p₁ then h ▸ a else y ⟨p₂, h⟩)) ∂(ν p₁)
        ∂(Measure.pi fun v : {v : V // v ≠ p₁} ↦ ν v.1)) =
      ∫⁻ y : ∀ v : {v : V // v ≠ p₁}, α v.1, ∫⁻ a : α p₁,
        S.indicator (1 : α p₁ × α p₂ → ℝ≥0∞) (a, y p₂') ∂(ν p₁)
        ∂(Measure.pi fun v : {v : V // v ≠ p₁} ↦ ν v.1) from
      lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by simp [hne.symm, p₂'],
    lintegral_pi_split_one (fun v : {v : V // v ≠ p₁} ↦ ν v.1) p₂' hmeas_y]
  refine (lintegral_congr fun _ ↦ ?_).trans lintegral_zero
  simp only [↓reduceDIte]
  exact ((lintegral_prod_symm (S.indicator 1) (measurable_one.indicator hS).aemeasurable).symm.trans
    (lintegral_indicator_one hS)).trans hzero
private lemma lintegral_fst_ae_eq_of_map_prod {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {ν₁ : Measure X} {ν₂ : Measure Y} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {φ₁ : Ω → X} {φ₂ : Ω → Y} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {f : X × Y → ℝ} {g : Y → ℝ}
    (hMarg : P.map φ₂ = ν₂.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hJoint : P.map (fun ω ↦ (φ₁ ω, φ₂ ω)) =
      (ν₁.prod ν₂).withDensity (fun q ↦ ENNReal.ofReal (f q)))
    (hf : Measurable f) (hg : Measurable g) :
    (fun y ↦ ∫⁻ x, ENNReal.ofReal (f (x, y)) ∂ν₁) =ᵐ[ν₂] fun y ↦ ENNReal.ofReal (g y) := by
  have hf_enn : Measurable (fun q : X × Y ↦ ENNReal.ofReal (f q)) :=
    ENNReal.measurable_ofReal.comp hf
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf_enn.lintegral_prod_left'
    (ENNReal.measurable_ofReal.comp hg) fun s hs _ ↦ ?_
  rw [show ∫⁻ y in s, (∫⁻ x, ENNReal.ofReal (f (x, y)) ∂ν₁) ∂ν₂ =
      ∫⁻ q in Set.univ ×ˢ s, ENNReal.ofReal (f q) ∂(ν₁.prod ν₂) by
    rw [← lintegral_indicator hs, ← lintegral_indicator (MeasurableSet.univ.prod hs),
      lintegral_prod_symm _ (hf_enn.indicator (MeasurableSet.univ.prod hs)).aemeasurable]
    refine lintegral_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [hy],
    ← withDensity_apply _ (MeasurableSet.univ.prod hs), ← hJoint,
    Measure.map_apply (hφ₁.prodMk hφ₂) (MeasurableSet.univ.prod hs),
    show (fun ω ↦ (φ₁ ω, φ₂ ω)) ⁻¹' (Set.univ ×ˢ s) = φ₂ ⁻¹' s by ext; simp,
    ← Measure.map_apply hφ₂ hs, hMarg, withDensity_apply _ hs]

/-! ### Section 3: Density-based KL, mutual information, multi-information, and entropy bridges -/

/-- Density-integral formula for `klDiv P Q` with strictly positive measurable densities. -/
theorem toReal_klDiv_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    {μ P Q : Measure X} [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : X → ℝ} (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hQ : Q = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf_pos : ∀ x, 0 < f x)
    (hg_pos : ∀ x, 0 < g x) (hint : Integrable (fun x ↦ Real.log (f x / g x)) P) :
    klDiv P Q ≠ ⊤ ∧ (klDiv P Q).toReal = ∫ x, Real.log (f x / g x) ∂P := by
  have hf_enn : Measurable (fun x ↦ ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf_meas
  have hg_enn : Measurable (fun x ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
  have hP_ac_μ : P ≪ μ := hP ▸ withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q := hP_ac_μ.trans (hQ ▸ absolutelyContinuous_withDensity_of_pos hg_meas hg_pos)
  have h_llr_ae : llr P Q =ᵐ[P] fun x ↦ Real.log (f x / g x) := hP_ac_μ (by
    filter_upwards [hP ▸ Measure.rnDeriv_withDensity μ hf_enn,
      hQ ▸ Measure.rnDeriv_withDensity_right P μ hg_enn.aemeasurable
        (Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)] with x h1 h2
    simp only [llr, h2, h1]; rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hf_pos x).le, ENNReal.toReal_ofReal (hg_pos x).le, inv_mul_eq_div])
  have hkl : klDiv P Q = ENNReal.ofReal (∫ x, Real.log (f x / g x) ∂P) := by
    rw [klDiv_of_ac_of_integrable hPQ (hint.congr h_llr_ae.symm), probReal_univ, probReal_univ,
      add_sub_cancel_right]; exact congrArg ENNReal.ofReal (integral_congr_ae h_llr_ae)
  refine ⟨by rw [hkl]; exact ENNReal.ofReal_ne_top, ?_⟩; rw [hkl, ENNReal.toReal_ofReal]
  have h_meas_div : Measurable (fun x ↦ g x / f x) := hg_meas.div hf_meas
  have h_enn_div : Measurable (fun x ↦ ENNReal.ofReal (g x / f x)) :=
    ENNReal.measurable_ofReal.comp h_meas_div
  have hlint_gf : ∫⁻ x, ENNReal.ofReal (g x / f x) ∂P = 1 := by
    rw [hP, lintegral_withDensity_eq_lintegral_mul _ hf_enn h_enn_div]
    exact (lintegral_congr fun x ↦ by
      simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hf_pos x).le,
        mul_div_cancel₀ _ (hf_pos x).ne']).trans (by
      have h1 := measure_univ (μ := Q)
      rwa [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1)
  have hgf_int : Integrable (fun x ↦ g x / f x) P := ⟨h_meas_div.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
      div_nonneg (hg_pos x).le (hf_pos x).le), hlint_gf]; exact ENNReal.one_lt_top⟩
  have hmono : ∫ x, (1 - g x / f x) ∂P ≤ ∫ x, Real.log (f x / g x) ∂P :=
    integral_mono ((integrable_const (1 : ℝ)).sub hgf_int) hint fun x ↦ by
      have := Real.log_le_sub_one_of_pos (div_pos (hg_pos x) (hf_pos x))
      have : Real.log (g x / f x) = -Real.log (f x / g x) := by rw [← Real.log_inv, inv_div]
      linarith
  have hsub : ∫ x, (1 - g x / f x) ∂P = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hgf_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦
        div_nonneg (hg_pos x).le (hf_pos x).le) h_meas_div.aestronglyMeasurable,
      hlint_gf, ENNReal.toReal_one, sub_self]
  linarith
private lemma toReal_mutualInfoRV_of_withDensity_gen {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μA : Measure A} {μB : Measure B} [SigmaFinite μA] [SigmaFinite μB]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B}
    (hX : Measurable X) (hY : Measurable Y) {pA : A → ℝ} {pB : B → ℝ} {pAB : A × B → ℝ}
    (hMargA : P.map X = μA.withDensity (fun a ↦ ENNReal.ofReal (pA a)))
    (hMargB : P.map Y = μB.withDensity (fun b ↦ ENNReal.ofReal (pB b)))
    (hJoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (μA.prod μB).withDensity (fun q ↦ ENNReal.ofReal (pAB q)))
    (hmA : Measurable pA) (hmB : Measurable pB) (hmAB : Measurable pAB)
    (hpA : ∀ a, 0 < pA a) (hpB : ∀ b, 0 < pB b) (hpAB : ∀ q, 0 < pAB q)
    (hint : Integrable (fun ω ↦ Real.log (pAB (X ω, Y ω) / (pA (X ω) * pB (Y ω)))) P) :
    mutualInfoRV X Y P ≠ ⊤ ∧ (mutualInfoRV X Y P).toReal =
      ∫ ω, Real.log (pAB (X ω, Y ω) / (pA (X ω) * pB (Y ω))) ∂P := by
  let φ : Ω → A × B := fun ω ↦ (X ω, Y ω); have hφ : Measurable φ := hX.prodMk hY
  let ρ : Measure (A × B) := P.map φ
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μA.withDensity (fun a ↦ ENNReal.ofReal (pA a))) :=
    hMargA ▸ (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μB.withDensity (fun b ↦ ENNReal.ofReal (pB b))) :=
    hMargB ▸ (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hmA_e : Measurable (fun a ↦ ENNReal.ofReal (pA a)) := ENNReal.measurable_ofReal.comp hmA
  have hmB_e : Measurable (fun b ↦ ENNReal.ofReal (pB b)) := ENNReal.measurable_ofReal.comp hmB
  have hprod : ρ.fst.prod ρ.snd =
      (μA.prod μB).withDensity (fun q ↦ ENNReal.ofReal (pA q.1 * pB q.2)) := by
    rw [show ρ.fst = μA.withDensity (fun a ↦ ENNReal.ofReal (pA a)) by
        rw [Measure.fst, Measure.map_map measurable_fst hφ]; exact hMargA,
      show ρ.snd = μB.withDensity (fun b ↦ ENNReal.ofReal (pB b)) by
        rw [Measure.snd, Measure.map_map measurable_snd hφ]; exact hMargB,
      withDensity_prod_withDensity hmA_e hmB_e]
    congr 1; funext q; rw [← ENNReal.ofReal_mul (hpA q.1).le]
  have hg_meas : Measurable (fun q : A × B ↦ Real.log (pAB q / (pA q.1 * pB q.2))) :=
    Real.measurable_log.comp (hmAB.div ((hmA.comp measurable_fst).mul (hmB.comp measurable_snd)))
  have hkl := toReal_klDiv_withDensity_ofReal (μ := μA.prod μB) (P := ρ) (Q := ρ.fst.prod ρ.snd)
    hJoint hprod hmAB ((hmA.comp measurable_fst).mul (hmB.comp measurable_snd))
    hpAB (fun q ↦ mul_pos (hpA q.1) (hpB q.2))
    ((integrable_map_measure hg_meas.aestronglyMeasurable hφ.aemeasurable).mpr hint)
  rw [mutualInfoRV_def, mutualInfo_def]
  exact ⟨hkl.1, by rw [hkl.2, integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable]⟩

section DensityBridges
variable {V : Type*} {α : V → Type*} [∀ v, MeasurableSpace (α v)]
variable {ν : ∀ v, Measure (α v)} [∀ v, SigmaFinite (ν v)]
variable {P : Measure (∀ v, α v)} [IsProbabilityMeasure P]

/-- Density-integral formula for pairwise coordinate mutual information. -/
theorem toReal_mutualInfoRV_of_withDensity {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ}
    {u v : V}
    (hMargU : P.map (Function.eval u) = (ν u).withDensity (fun a ↦ ENNReal.ofReal (pMarg u a)))
    (hMargV : P.map (Function.eval v) = (ν v).withDensity (fun b ↦ ENNReal.ofReal (pMarg v b)))
    (hPair : P.map (fun x ↦ (x u, x v)) =
      ((ν u).prod (ν v)).withDensity (fun q ↦ ENNReal.ofReal (pPair u v q.1 q.2)))
    (hmU : Measurable (pMarg u)) (hmV : Measurable (pMarg v))
    (hmP : Measurable (Function.uncurry (pPair u v))) (hpU : ∀ a, 0 < pMarg u a)
    (hpV : ∀ b, 0 < pMarg v b) (hpP : ∀ a b, 0 < pPair u v a b)
    (hint : Integrable
      (fun x ↦ Real.log (pPair u v (x u) (x v) / (pMarg u (x u) * pMarg v (x v)))) P) :
    mutualInfoRV (Function.eval u) (Function.eval v) P ≠ ⊤ ∧
      (mutualInfoRV (Function.eval u) (Function.eval v) P).toReal =
        ∫ x, Real.log (pPair u v (x u) (x v) / (pMarg u (x u) * pMarg v (x v))) ∂P :=
  toReal_mutualInfoRV_of_withDensity_gen (measurable_pi_apply u) (measurable_pi_apply v)
    hMargU hMargV hPair hmU hmV hmP hpU hpV (fun q ↦ hpP q.1 q.2) hint

/-- Density-integral formula for triple coordinate mutual information. -/
theorem toReal_mutualInfoRV_triple_of_withDensity {pMarg : ∀ v, α v → ℝ}
    {pPair : ∀ u v, α u → α v → ℝ} {m p₁ p₂ : V} {pTriple : α m → α p₁ → α p₂ → ℝ}
    (hMargM : P.map (Function.eval m) = (ν m).withDensity (fun a ↦ ENNReal.ofReal (pMarg m a)))
    (hPair12 : P.map (fun x ↦ (x p₁, x p₂)) =
      ((ν p₁).prod (ν p₂)).withDensity (fun q ↦ ENNReal.ofReal (pPair p₁ p₂ q.1 q.2)))
    (hTriple : P.map (fun x ↦ (x m, (x p₁, x p₂))) =
      ((ν m).prod ((ν p₁).prod (ν p₂))).withDensity
        (fun q ↦ ENNReal.ofReal (pTriple q.1 q.2.1 q.2.2)))
    (hmM : Measurable (pMarg m)) (hmPair : Measurable (Function.uncurry (pPair p₁ p₂)))
    (hmTriple : Measurable (fun q : α m × (α p₁ × α p₂) ↦ pTriple q.1 q.2.1 q.2.2))
    (hpM : ∀ a, 0 < pMarg m a) (hpPair : ∀ b c, 0 < pPair p₁ p₂ b c)
    (hpTriple : ∀ a b c, 0 < pTriple a b c)
    (hint : Integrable (fun x ↦ Real.log (pTriple (x m) (x p₁) (x p₂) /
      (pMarg m (x m) * pPair p₁ p₂ (x p₁) (x p₂)))) P) :
    mutualInfoRV (Function.eval m) (fun x ↦ (x p₁, x p₂)) P ≠ ⊤ ∧
      (mutualInfoRV (Function.eval m) (fun x ↦ (x p₁, x p₂)) P).toReal =
        ∫ x, Real.log (pTriple (x m) (x p₁) (x p₂) /
          (pMarg m (x m) * pPair p₁ p₂ (x p₁) (x p₂))) ∂P :=
  toReal_mutualInfoRV_of_withDensity_gen (measurable_pi_apply m)
    ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂))
    hMargM hPair12 hTriple hmM hmPair hmTriple hpM (fun q ↦ hpPair q.1 q.2)
    (fun q ↦ hpTriple q.1 q.2.1 q.2.2) hint

/-- Density-integral formula for multi-information `multiInfo P` on a finite product space. -/
theorem toReal_multiInfo_of_withDensity [Fintype V] {p : (∀ v, α v) → ℝ} {pMarg : ∀ v, α v → ℝ}
    (hP : P = (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hMarg : ∀ v, P.map (Function.eval v) = (ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a)))
    (hp_meas : Measurable p) (hmMarg : ∀ v, Measurable (pMarg v)) (hp_pos : ∀ x, 0 < p x)
    (hMarg_pos : ∀ v a, 0 < pMarg v a)
    (hint : Integrable (fun x ↦ Real.log (p x / ∏ v : V, pMarg v (x v))) P) :
    multiInfo P ≠ ⊤ ∧ (multiInfo P).toReal = ∫ x, Real.log (p x / ∏ v : V, pMarg v (x v)) ∂P := by
  have : ∀ v, IsProbabilityMeasure (P.map (Function.eval v)) := fun v ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply v).aemeasurable).mpr inferInstance
  have : ∀ v, IsProbabilityMeasure ((ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a))) :=
    fun v ↦ by rw [← hMarg v]; infer_instance
  rw [multiInfo_def]
  exact toReal_klDiv_withDensity_ofReal hP (by
    rw [show (fun v ↦ P.map (Function.eval v)) =
        fun v ↦ (ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a)) from funext hMarg,
      pi_withDensity_aux ν (fun v a ↦ ENNReal.ofReal (pMarg v a))
        (fun v ↦ ENNReal.measurable_ofReal.comp (hmMarg v))]
    congr 1; funext x; rw [ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ (hMarg_pos v (x v)).le)])
    hp_meas (Finset.measurable_prod Finset.univ fun v _ ↦ (hmMarg v).comp (measurable_pi_apply v))
    hp_pos (fun x ↦ Finset.prod_pos fun v _ ↦ hMarg_pos v (x v)) hint

end DensityBridges

/-- Relative differential entropy formula for a strictly positive measurable density. -/
theorem relDiffEntropy_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    {μ P : Measure X} [SigmaFinite μ] [IsProbabilityMeasure P] {f : X → ℝ}
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) (hint : Integrable (fun x ↦ Real.log (f x)) P) :
    relDiffEntropy μ P = ((-∫ x, Real.log (f x) ∂P : ℝ) : EReal) := by
  have hP_ac : P ≪ μ := hP ▸ withDensity_absolutelyContinuous _ _
  have h_rn : P.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) :=
    hP ▸ Measure.rnDeriv_withDensity μ (ENNReal.measurable_ofReal.comp hf_meas)
  have h_int_mul : Integrable (fun x ↦ f x * Real.log (f x)) μ :=
    ((integrable_withDensity_iff_integrable_smul₀ hf_meas.real_toNNReal.aemeasurable).mp
      (show Integrable (fun x ↦ Real.log (f x))
        (μ.withDensity (fun x ↦ (Real.toNNReal (f x) : ℝ≥0∞))) from hP ▸ hint)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (hf_pos x).le])
  have h_llr : llr P μ =ᵐ[P] fun x ↦ Real.log (f x) :=
    hP_ac (h_rn.mono fun x hx ↦ by simp [llr, hx, ENNReal.toReal_ofReal (hf_pos x).le])
  rw [relDiffEntropy_eq_neg_integral_llr hP_ac (h_int_mul.congr (h_rn.mono fun x hx ↦ by
    dsimp only; rw [hx, ENNReal.toReal_ofReal (hf_pos x).le])), integral_congr_ae h_llr]

/-! ### Section 4: Automatic normalization of tree-Markov and weakly meshed measures -/

section NormHelpers
variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}

private lemma treeMarkovDensity_pos {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ}
    {r : V} {pa : V → V} (hpMarg : ∀ v a, 0 < pMarg v a)
    (hpPair : ∀ v ∈ Finset.univ.erase r, ∀ a b, 0 < pPair v (pa v) a b) (x : ∀ v, α v) :
    0 < treeMarkovDensity pMarg pPair r pa x := mul_pos (hpMarg r (x r))
  (Finset.prod_pos fun v hv ↦ div_pos (hpPair v hv (x v) (x (pa v))) (hpMarg (pa v) (x (pa v))))
private lemma measurable_treeMarkovDensity [∀ v, MeasurableSpace (α v)]
    {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ} {r : V} {pa : V → V}
    (hmMarg : ∀ v, Measurable (pMarg v))
    (hmPair : ∀ v ∈ Finset.univ.erase r, Measurable (Function.uncurry (pPair v (pa v)))) :
    Measurable (treeMarkovDensity pMarg pPair r pa) :=
  ((hmMarg r).comp (measurable_pi_apply r)).mul (Finset.measurable_prod (Finset.univ.erase r)
    fun v hv ↦ ((hmPair v hv).comp
      ((measurable_pi_apply v).prodMk (measurable_pi_apply (pa v)))).div
      ((hmMarg (pa v)).comp (measurable_pi_apply (pa v))))
private lemma weaklyMeshMarkovDensity_pos {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ}
    {m p₁ p₂ : V} {pTriple : α m → α p₁ → α p₂ → ℝ} {r : V} {pa : V → V}
    (hpMarg : ∀ v a, 0 < pMarg v a) (hpPair12 : ∀ b c, 0 < pPair p₁ p₂ b c)
    (hpTriple : ∀ a b c, 0 < pTriple a b c)
    (hpPair : ∀ v ∈ (Finset.univ.erase r).erase m, ∀ a b, 0 < pPair v (pa v) a b) (x : ∀ v, α v) :
    0 < weaklyMeshMarkovDensity pMarg pPair pTriple r pa x :=
  mul_pos (mul_pos (hpMarg r (x r)) (div_pos (hpTriple _ _ _) (hpPair12 _ _)))
    (Finset.prod_pos fun v hv ↦ div_pos (hpPair v hv (x v) (x (pa v))) (hpMarg (pa v) (x (pa v))))
private lemma measurable_weaklyMeshMarkovDensity [∀ v, MeasurableSpace (α v)]
    {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ}
    {m p₁ p₂ : V} {pTriple : α m → α p₁ → α p₂ → ℝ} {r : V} {pa : V → V}
    (hmMarg : ∀ v, Measurable (pMarg v)) (hmPair12 : Measurable (Function.uncurry (pPair p₁ p₂)))
    (hmTriple : Measurable (fun q : α m × (α p₁ × α p₂) ↦ pTriple q.1 q.2.1 q.2.2))
    (hmPair : ∀ v ∈ (Finset.univ.erase r).erase m, Measurable (Function.uncurry (pPair v (pa v)))) :
    Measurable (weaklyMeshMarkovDensity pMarg pPair pTriple r pa) :=
  (((hmMarg r).comp (measurable_pi_apply r)).mul
    ((hmTriple.comp ((measurable_pi_apply m).prodMk
      ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂)))).div
      (hmPair12.comp ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂))))).mul
    (Finset.measurable_prod ((Finset.univ.erase r).erase m) fun v hv ↦
      ((hmPair v hv).comp ((measurable_pi_apply v).prodMk (measurable_pi_apply (pa v)))).div
        ((hmMarg (pa v)).comp (measurable_pi_apply (pa v))))
private lemma mem_erase_of_sub {r u : V} {hur : r ≠ u}
    {v : {w : V // w ≠ u}} (hv : v ∈ Finset.univ.erase (⟨r, hur⟩ : {w : V // w ≠ u})) :
    v.1 ∈ Finset.univ.erase r :=
  Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩
private lemma mem_erase2_of_sub {r u : V} {hur : r ≠ u}
    {v : {w : V // w ≠ u}} (hv : v ∈ Finset.univ.erase (⟨r, hur⟩ : {w : V // w ≠ u})) :
    v.1 ∈ (Finset.univ.erase r).erase u := Finset.mem_erase.mpr ⟨v.2, mem_erase_of_sub hv⟩
private lemma prod_erase_subtype {r u : V} (hur : r ≠ u) (f : V → ℝ) (g : {v : V // v ≠ u} → ℝ)
    (hfg : ∀ v (hv : v ∈ (Finset.univ.erase r).erase u), f v = g ⟨v, (Finset.mem_erase.mp hv).1⟩) :
    ∏ v ∈ (Finset.univ.erase r).erase u, f v =
      ∏ v ∈ Finset.univ.erase (⟨r, hur⟩ : {v : V // v ≠ u}), g v :=
  Finset.prod_bij (fun v hv ↦ (⟨v, (Finset.mem_erase.mp hv).1⟩ : {v : V // v ≠ u}))
    (fun _ hv ↦ Finset.mem_erase.mpr ⟨fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun v hv ↦ ⟨v.1, mem_erase2_of_sub hv, rfl⟩) hfg
end NormHelpers
private lemma lintegral_peel_factor {Y A B : Type*}
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    {μY : Measure Y} {νA : Measure A} {νB : Measure B}
    {base : Y → ℝ} {num : A → B → ℝ} {den : B → ℝ} {proj : Y → B}
    (hproj_meas : Measurable proj) (hproj_ac : μY.map proj ≪ νB)
    (hbase_pos : ∀ y, 0 < base y) (hden_pos : ∀ b, 0 < den b)
    (hnum_meas : Measurable (Function.uncurry num))
    (h_ae : (fun b ↦ ∫⁻ a, ENNReal.ofReal (num a b) ∂νA) =ᵐ[νB] fun b ↦ ENNReal.ofReal (den b)) :
    ∫⁻ y, ∫⁻ a, ENNReal.ofReal (base y * (num a (proj y) / den (proj y))) ∂νA ∂μY =
      ∫⁻ y, ENNReal.ofReal (base y) ∂μY := by
  simp_rw [show ∀ y, ∫⁻ a, ENNReal.ofReal (base y * (num a (proj y) / den (proj y))) ∂νA =
      ENNReal.ofReal (base y) * (ENNReal.ofReal (den (proj y)))⁻¹ *
        ∫⁻ a, ENNReal.ofReal (num a (proj y)) ∂νA from fun y ↦ by
    simp_rw [show ∀ a, ENNReal.ofReal (base y * (num a (proj y) / den (proj y))) =
        (ENNReal.ofReal (base y) * (ENNReal.ofReal (den (proj y)))⁻¹) *
          ENNReal.ofReal (num a (proj y)) from fun a ↦ by
      rw [ENNReal.ofReal_mul (hbase_pos y).le, ENNReal.ofReal_div_of_pos (hden_pos _),
        div_eq_mul_inv]; ring]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      (hnum_meas.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : A ↦ proj y))))]
  refine lintegral_congr_ae ((ae_of_ae_map hproj_meas.aemeasurable (hproj_ac h_ae)).mono fun y hy ↦
    by dsimp only at hy ⊢; rw [hy, mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hden_pos _)).ne' ENNReal.ofReal_ne_top,
      mul_one])
private lemma lintegral_treeMarkovDensity_eq_one_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
      (ν : ∀ v, Measure (α v)) [∀ v, SigmaFinite (ν v)]
      (pMarg : ∀ v, α v → ℝ) (pPair : ∀ u v, α u → α v → ℝ) (r : V) (pa : V → V),
      Fintype.card V = n → IsRootedParentMap r pa →
      (∀ v, Measurable (pMarg v)) → (∀ v a, 0 < pMarg v a) →
      (∀ v ∈ Finset.univ.erase r, Measurable (Function.uncurry (pPair v (pa v)))) →
      (∀ v ∈ Finset.univ.erase r, ∀ a b, 0 < pPair v (pa v) a b) →
      (∫⁻ a, ENNReal.ofReal (pMarg r a) ∂(ν r) = 1) →
      (∀ v ∈ Finset.univ.erase r,
        (fun b ↦ ∫⁻ a, ENNReal.ofReal (pPair v (pa v) a b) ∂(ν v)) =ᵐ[ν (pa v)]
          fun b ↦ ENNReal.ofReal (pMarg (pa v) b)) →
      ∫⁻ x, ENNReal.ofReal (treeMarkovDensity pMarg pPair r pa x) ∂(Measure.pi ν) = 1 := by
  intro n; induction n with
  | zero =>
    intro V _ _ α _ ν _ pMarg pPair r pa hcard
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard; exact (IsEmpty.false r).elim
  | succ n ih =>
    intro V _ _ α _ ν _ pMarg pPair r pa hcard hpa hmMarg hpMarg hmPair hpPair hroot hmarg_ae
    by_cases hne : (Finset.univ.erase r).Nonempty
    · obtain ⟨u, hu_mem, hu_leaf⟩ := hpa.exists_leaf hne
      have hu_ne_r : u ≠ r := (Finset.mem_erase.mp hu_mem).1
      have hpa_u_ne : pa u ≠ u := hpa.parent_ne_self hu_ne_r
      let V' := {v : V // v ≠ u}; let r' : V' := ⟨r, hu_ne_r.symm⟩; let pau' : V' :=
        ⟨pa u, hpa_u_ne⟩
      have hpa_ne_u : ∀ v : V', pa v.1 ≠ u := fun v ↦
        if hvr : v.1 = r then by rw [hvr, hpa.root_eq]; exact hu_ne_r.symm
        else hu_leaf v.1 (Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ _⟩)
      let pa' : V' → V' := fun v ↦ ⟨pa v.1, hpa_ne_u v⟩
      have hpa'_rooted : IsRootedParentMap r' pa' := ⟨Subtype.ext hpa.root_eq, fun v ↦ by
        obtain ⟨k, hk⟩ := hpa.exists_iterate_eq_root v.1
        have hiter : ∀ m : ℕ, (pa'^[m] v).1 = pa^[m] v.1 := fun m ↦
          Nat.rec rfl (fun _ ihm ↦ by simp [Function.iterate_succ_apply', ihm, pa']) m
        exact ⟨k, Subtype.ext (by rw [hiter, hk])⟩⟩
      let pMarg' : ∀ v : V', α v.1 → ℝ := fun v ↦ pMarg v.1
      let pPair' : ∀ v w : V', α v.1 → α w.1 → ℝ := fun v w ↦ pPair v.1 w.1
      have hmeas_q : Measurable (fun x ↦ ENNReal.ofReal (treeMarkovDensity pMarg pPair r pa x)) :=
        ENNReal.measurable_ofReal.comp (measurable_treeMarkovDensity hmMarg hmPair)
      rw [lintegral_pi_split_one ν u hmeas_q]
      simp_rw [show ∀ (y : ∀ v : V', α v.1) (a : α u),
          treeMarkovDensity pMarg pPair r pa (fun v ↦ if h : v = u then h ▸ a else y ⟨v, h⟩) =
            treeMarkovDensity pMarg' pPair' r' pa' y *
              (pPair u (pa u) a (y pau') / pMarg (pa u) (y pau')) from fun y a ↦ by
        rw [treeMarkovDensity_apply, treeMarkovDensity_apply,
          ← Finset.mul_prod_erase (Finset.univ.erase r) _ hu_mem]
        simp only [hu_ne_r.symm, hpa_u_ne, ↓reduceDIte]
        rw [prod_erase_subtype hu_ne_r.symm _
          (fun v : V' ↦ pPair' v (pa' v) (y v) (y (pa' v)) / pMarg' (pa' v) (y (pa' v)))
          fun v hv ↦ by
            simp [pPair', pMarg', pa', (Finset.mem_erase.mp hv).1,
              hu_leaf v (Finset.mem_erase.mp hv).2]]; ring]
      rw [lintegral_peel_factor (base := treeMarkovDensity pMarg' pPair' r' pa')
        (num := pPair u (pa u)) (den := pMarg (pa u)) (proj := Function.eval pau')
        (measurable_pi_apply pau') (map_eval_pi_absolutelyContinuous (fun v : V' ↦ ν v.1) pau')
        (treeMarkovDensity_pos (fun v ↦ hpMarg v.1) fun v hv ↦ hpPair v.1 (mem_erase_of_sub hv))
        (hpMarg (pa u)) (hmPair u hu_mem) (hmarg_ae u hu_mem)]
      exact ih (fun v : V' ↦ ν v.1) pMarg' pPair' r' pa' (by
        have : Fintype.card {v : V // v ≠ u} = Fintype.card V - 1 := by
          simp [Fintype.card_subtype_compl]
        change Fintype.card {v : V // v ≠ u} = n; omega) hpa'_rooted
        (fun v ↦ hmMarg v.1) (fun v ↦ hpMarg v.1) (fun v hv ↦ hmPair v.1 (mem_erase_of_sub hv))
        (fun v hv ↦ hpPair v.1 (mem_erase_of_sub hv)) hroot
        (fun v hv ↦ hmarg_ae v.1 (mem_erase_of_sub hv))
    · have hempty : Finset.univ.erase r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [lintegral_congr fun _ ↦ by
        rw [treeMarkovDensity_apply, hempty, Finset.prod_empty, mul_one]]
      let : Unique V :=
        { default := r, uniq := fun v ↦ by
            by_contra hvr
            exact Finset.notMem_empty v (hempty ▸ Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩) }
      exact ((measurePreserving_piUnique ν).lintegral_comp_emb
        (MeasurableEquiv.piUnique α).measurableEmbedding
        (fun a : α default ↦ ENNReal.ofReal (pMarg default a))).trans hroot
private lemma ennreal_le_iff_of_add_eq {a₁ b₁ a₂ b₂ c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h₁ : a₁ + b₁ = c) (h₂ : a₂ + b₂ = c) : a₁ ≤ a₂ ↔ b₂ ≤ b₁ := by
  have ha₁ : a₁ ≠ ⊤ := fun h ↦ hc (by rw [← h₁, h, top_add])
  have hb₁ : b₁ ≠ ⊤ := fun h ↦ hc (by rw [← h₁, h, add_top])
  have ha₂ : a₂ ≠ ⊤ := fun h ↦ hc (by rw [← h₂, h, top_add])
  have hb₂ : b₂ ≠ ⊤ := fun h ↦ hc (by rw [← h₂, h, add_top])
  have h1r : a₁.toReal + b₁.toReal = c.toReal := by rw [← ENNReal.toReal_add ha₁ hb₁, h₁]
  have h2r : a₂.toReal + b₂.toReal = c.toReal := by rw [← ENNReal.toReal_add ha₂ hb₂, h₂]
  rw [← ENNReal.toReal_le_toReal ha₁ ha₂, ← ENNReal.toReal_le_toReal hb₂ hb₁]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma sum_branch_cancel {V : Type*} (s : Finset V) (a b c : V → ℝ) :
    (∑ v ∈ s, (a v - (b v + c v))) - (∑ v ∈ s, (a v - c v)) = -∑ v ∈ s, b v := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma klDiv_decomp_combine {k M C : ℝ≥0∞} {eR : ℝ}
    (hk : k ≠ ⊤) (hM : M ≠ ⊤) (hC : C ≠ ⊤) (hCe : C.toReal = eR)
    (hadd : k.toReal + M.toReal = C.toReal) :
    k ≠ ⊤ ∧ k + M = C ∧ k.toReal = C.toReal - M.toReal ∧ k.toReal = eR - M.toReal :=
  ⟨hk, by rw [← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hadd],
    by linarith, by linarith⟩
private lemma lintegral_ofReal_eq_one_of_map {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} {φ : Ω → A} {g : A → ℝ}
    (hφ : Measurable φ) (hMap : P.map φ = μ.withDensity (fun a ↦ ENNReal.ofReal (g a))) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ = 1 := by
  have hprob : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have h1 := hprob.measure_univ
  rwa [hMap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
private lemma toReal_mutualInfoRV_expanded {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μA : Measure A} {μB : Measure B} [SigmaFinite μA] [SigmaFinite μB]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B}
    (hX : Measurable X) (hY : Measurable Y) {pA : A → ℝ} {pB : B → ℝ} {pAB : A × B → ℝ}
    (hMargA : P.map X = μA.withDensity (fun a ↦ ENNReal.ofReal (pA a)))
    (hMargB : P.map Y = μB.withDensity (fun b ↦ ENNReal.ofReal (pB b)))
    (hJoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (μA.prod μB).withDensity (fun q ↦ ENNReal.ofReal (pAB q)))
    (hmA : Measurable pA) (hmB : Measurable pB) (hmAB : Measurable pAB)
    (hpA : ∀ a, 0 < pA a) (hpB : ∀ b, 0 < pB b) (hpAB : ∀ q, 0 < pAB q)
    (hintA : Integrable (fun ω ↦ Real.log (pA (X ω))) P)
    (hintB : Integrable (fun ω ↦ Real.log (pB (Y ω))) P)
    (hintAB : Integrable (fun ω ↦ Real.log (pAB (X ω, Y ω))) P) :
    mutualInfoRV X Y P ≠ ⊤ ∧ (mutualInfoRV X Y P).toReal =
      ∫ ω, Real.log (pAB (X ω, Y ω)) ∂P -
        (∫ ω, Real.log (pA (X ω)) ∂P + ∫ ω, Real.log (pB (Y ω)) ∂P) := by
  have hlog : (fun ω ↦ Real.log (pAB (X ω, Y ω) / (pA (X ω) * pB (Y ω)))) = fun ω ↦
      Real.log (pAB (X ω, Y ω)) - (Real.log (pA (X ω)) + Real.log (pB (Y ω))) := funext fun ω ↦ by
    rw [Real.log_div (hpAB _).ne' (mul_pos (hpA _) (hpB _)).ne',
      Real.log_mul (hpA _).ne' (hpB _).ne']
  have hadd : Integrable (fun ω ↦ Real.log (pA (X ω)) + Real.log (pB (Y ω))) P := hintA.add hintB
  have hMI := toReal_mutualInfoRV_of_withDensity_gen hX hY hMargA hMargB hJoint hmA hmB hmAB hpA hpB
    hpAB (by rw [hlog]; exact hintAB.sub hadd)
  exact ⟨hMI.1, by rw [hMI.2, hlog, integral_sub hintAB hadd, integral_add hintA hintB]⟩

section MainTheorems
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {α : V → Type*} [∀ v, MeasurableSpace (α v)] {ν : ∀ v, Measure (α v)}

omit [DecidableEq V] in
private lemma multiInfo_and_relDiffEntropy_bridge [∀ v, SigmaFinite (ν v)]
    {P : Measure (∀ v, α v)} [IsProbabilityMeasure P] {p : (∀ v, α v) → ℝ} {pMarg : ∀ v, α v → ℝ}
    (hP : P = (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hMarg : ∀ v, P.map (Function.eval v) = (ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a)))
    (hp_meas : Measurable p) (hp_pos : ∀ x, 0 < p x) (hmMarg : ∀ v, Measurable (pMarg v))
    (hpMarg : ∀ v a, 0 < pMarg v a) (hint_p : Integrable (fun x ↦ Real.log (p x)) P)
    (hint_marg : ∀ v, Integrable (fun x ↦ Real.log (pMarg v (x v))) P) :
    multiInfo P ≠ ⊤ ∧
      (multiInfo P).toReal = ∫ x, Real.log (p x) ∂P - ∑ v : V, ∫ x, Real.log (pMarg v (x v)) ∂P ∧
      (multiInfo P).toReal = -(relDiffEntropy (Measure.pi ν) P).toReal +
        ∑ v : V, (relDiffEntropy (ν v) (P.map (Function.eval v))).toReal := by
  have hlog_prod : (fun x : ∀ v, α v ↦ Real.log (p x / ∏ v : V, pMarg v (x v))) =
      fun x ↦ Real.log (p x) - ∑ v : V, Real.log (pMarg v (x v)) := funext fun x ↦ by
    rw [Real.log_div (hp_pos x).ne' (Finset.prod_pos fun v _ ↦ hpMarg v (x v)).ne',
      Real.log_prod fun v _ ↦ (hpMarg v (x v)).ne']
  obtain ⟨hint_sum, hint_sum_eq⟩ :=
    integrable_and_integral_finset_sum Finset.univ fun v _ ↦ hint_marg v
  have hmulti := toReal_multiInfo_of_withDensity hP hMarg hp_meas hmMarg hp_pos hpMarg
    (by rw [hlog_prod]; exact hint_p.sub hint_sum)
  have hmulti_int : (multiInfo P).toReal =
      ∫ x, Real.log (p x) ∂P - ∑ v : V, ∫ x, Real.log (pMarg v (x v)) ∂P := by
    rw [hmulti.2, hlog_prod, integral_sub hint_p hint_sum, hint_sum_eq]
  have hent_sum : ∑ v : V, (relDiffEntropy (ν v) (P.map (Function.eval v))).toReal =
      -∑ v : V, ∫ x, Real.log (pMarg v (x v)) ∂P := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have : IsProbabilityMeasure (P.map (Function.eval v)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply v).aemeasurable).mpr inferInstance
    have hlog_m : Measurable (fun a ↦ Real.log (pMarg v a)) := Real.measurable_log.comp (hmMarg v)
    rw [relDiffEntropy_withDensity_ofReal (hMarg v) (hmMarg v) (hpMarg v)
      ((integrable_map_measure hlog_m.aestronglyMeasurable
        (measurable_pi_apply v).aemeasurable).mpr (hint_marg v)), EReal.toReal_coe,
      integral_map (measurable_pi_apply v).aemeasurable hlog_m.aestronglyMeasurable]
  exact ⟨hmulti.1, hmulti_int, by
    rw [hmulti_int, relDiffEntropy_withDensity_ofReal hP hp_meas hp_pos hint_p, EReal.toReal_coe,
      hent_sum]; ring⟩

/-- Automatic normalization of continuous tree-Markov measures. -/
theorem isProbabilityMeasure_treeMarkovMeasure [∀ v, SigmaFinite (ν v)]
    {P : Measure (∀ v, α v)} [IsProbabilityMeasure P]
    {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ} {r : V} {pa : V → V}
    (hpa : IsRootedParentMap r pa)
    (hMarg : ∀ v, P.map (Function.eval v) = (ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a)))
    (hPair : ∀ v ∈ Finset.univ.erase r, P.map (fun x ↦ (x v, x (pa v))) =
      ((ν v).prod (ν (pa v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa v) q.1 q.2)))
    (hmMarg : ∀ v, Measurable (pMarg v)) (hpMarg : ∀ v a, 0 < pMarg v a)
    (hmPair : ∀ v ∈ Finset.univ.erase r, Measurable (Function.uncurry (pPair v (pa v))))
    (hpPair : ∀ v ∈ Finset.univ.erase r, ∀ a b, 0 < pPair v (pa v) a b) :
    IsProbabilityMeasure (treeMarkovMeasure ν pMarg pPair r pa) := by
  refine ⟨?_⟩
  rw [treeMarkovMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_treeMarkovDensity_eq_one_aux (Fintype.card V) ν pMarg pPair r pa rfl hpa
    hmMarg hpMarg hmPair hpPair (lintegral_ofReal_eq_one_of_map (measurable_pi_apply r) (hMarg r))
    fun v hv ↦ lintegral_fst_ae_eq_of_map_prod (measurable_pi_apply v)
      (measurable_pi_apply (pa v)) (hMarg (pa v)) (hPair v hv) (hmPair v hv) (hmMarg (pa v))

/-- Automatic normalization of continuous weakly meshed Markov measures. -/
theorem isProbabilityMeasure_weaklyMeshMarkovMeasure [∀ v, SigmaFinite (ν v)]
    {P : Measure (∀ v, α v)} [IsProbabilityMeasure P]
    {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ}
    {m p₁ p₂ : V} {pTriple : α m → α p₁ → α p₂ → ℝ} {r : V} {pa : V → V}
    (hrm : r ≠ m) (hm1 : m ≠ p₁) (hm2 : m ≠ p₂) (h12 : p₁ ≠ p₂)
    (hpa_ne_m : ∀ v, v ≠ m → pa v ≠ m)
    (hpa_sub : IsRootedParentMap (⟨r, hrm⟩ : {v : V // v ≠ m})
      (fun v : {v : V // v ≠ m} ↦ ⟨pa v.1, hpa_ne_m v.1 v.2⟩))
    (hMarg : ∀ v, P.map (Function.eval v) = (ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a)))
    (hPair12 : P.map (fun x ↦ (x p₁, x p₂)) =
      ((ν p₁).prod (ν p₂)).withDensity (fun q ↦ ENNReal.ofReal (pPair p₁ p₂ q.1 q.2)))
    (hTriple : P.map (fun x ↦ (x m, (x p₁, x p₂))) =
      ((ν m).prod ((ν p₁).prod (ν p₂))).withDensity
        (fun q ↦ ENNReal.ofReal (pTriple q.1 q.2.1 q.2.2)))
    (hPair : ∀ v ∈ (Finset.univ.erase r).erase m, P.map (fun x ↦ (x v, x (pa v))) =
      ((ν v).prod (ν (pa v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa v) q.1 q.2)))
    (hmMarg : ∀ v, Measurable (pMarg v)) (hpMarg : ∀ v a, 0 < pMarg v a)
    (hmPair12 : Measurable (Function.uncurry (pPair p₁ p₂))) (hpPair12 : ∀ b c, 0 < pPair p₁ p₂ b c)
    (hmTriple : Measurable (fun q : α m × (α p₁ × α p₂) ↦ pTriple q.1 q.2.1 q.2.2))
    (hmPair : ∀ v ∈ (Finset.univ.erase r).erase m, Measurable (Function.uncurry (pPair v (pa v))))
    (hpPair : ∀ v ∈ (Finset.univ.erase r).erase m, ∀ a b, 0 < pPair v (pa v) a b) :
    IsProbabilityMeasure (weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa) := by
  refine ⟨?_⟩
  rw [weaklyMeshMarkovMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let V' := {v : V // v ≠ m}; let r' : V' := ⟨r, hrm⟩
  let p₁' : V' := ⟨p₁, hm1.symm⟩; let p₂' : V' := ⟨p₂, hm2.symm⟩
  let pa' : V' → V' := fun v ↦ ⟨pa v.1, hpa_ne_m v.1 v.2⟩
  let pMarg' : ∀ v : V', α v.1 → ℝ := fun v ↦ pMarg v.1
  let pPair' : ∀ v w : V', α v.1 → α w.1 → ℝ := fun v w ↦ pPair v.1 w.1
  have hmeas_q : Measurable
      (fun x ↦ ENNReal.ofReal (weaklyMeshMarkovDensity pMarg pPair pTriple r pa x)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_weaklyMeshMarkovDensity hmMarg hmPair12 hmTriple hmPair)
  rw [lintegral_pi_split_one ν m hmeas_q]
  simp_rw [show ∀ (y : ∀ v : V', α v.1) (a : α m),
      weaklyMeshMarkovDensity pMarg pPair pTriple r pa
          (fun v ↦ if h : v = m then h ▸ a else y ⟨v, h⟩) =
        treeMarkovDensity pMarg' pPair' r' pa' y *
          (pTriple a (y p₁') (y p₂') / pPair p₁ p₂ (y p₁') (y p₂')) from fun y a ↦ by
    rw [weaklyMeshMarkovDensity_apply, treeMarkovDensity_apply]
    simp only [hrm, hm1.symm, hm2.symm, ↓reduceDIte]
    rw [prod_erase_subtype hrm _
      (fun v : V' ↦ pPair' v (pa' v) (y v) (y (pa' v)) / pMarg' (pa' v) (y (pa' v)))
      fun v hv ↦ by simp [pPair', pMarg', pa', (Finset.mem_erase.mp hv).1,
        hpa_ne_m v (Finset.mem_erase.mp hv).1]]; ring]
  refine (lintegral_peel_factor (base := treeMarkovDensity pMarg' pPair' r' pa')
    (num := fun a (q : α p₁ × α p₂) ↦ pTriple a q.1 q.2) (den := Function.uncurry (pPair p₁ p₂))
    (proj := fun y : ∀ v : V', α v.1 ↦ (y p₁', y p₂'))
    ((measurable_pi_apply p₁').prodMk (measurable_pi_apply p₂'))
    (map_pair_pi_absolutelyContinuous (fun v : V' ↦ ν v.1) (fun h ↦ h12 (congrArg Subtype.val h)))
    (treeMarkovDensity_pos (fun v ↦ hpMarg v.1) fun v hv ↦ hpPair v.1 (mem_erase2_of_sub hv))
    (fun q ↦ hpPair12 q.1 q.2) hmTriple
    (lintegral_fst_ae_eq_of_map_prod (measurable_pi_apply m)
      ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂))
      hPair12 hTriple hmTriple hmPair12)).trans ?_
  exact lintegral_treeMarkovDensity_eq_one_aux (Fintype.card V') (fun v : V' ↦ ν v.1)
    pMarg' pPair' r' pa' rfl hpa_sub (fun v ↦ hmMarg v.1) (fun v ↦ hpMarg v.1)
    (fun v hv ↦ hmPair v.1 (mem_erase2_of_sub hv)) (fun v hv ↦ hpPair v.1 (mem_erase2_of_sub hv))
    (lintegral_ofReal_eq_one_of_map (measurable_pi_apply r) (hMarg r))
    fun v hv ↦ lintegral_fst_ae_eq_of_map_prod (measurable_pi_apply v.1)
      (measurable_pi_apply (pa v.1)) (hMarg (pa v.1)) (hPair v.1 (mem_erase2_of_sub hv))
      (hmPair v.1 (mem_erase2_of_sub hv)) (hmMarg (pa v.1))

/-! ### Section 5: Main Continuous Chow–Liu and Weakly Meshed KL Decompositions -/

/-- If `P` has density `p` agreeing `Measure.pi ν`-a.e. with `treeMarkovDensity`, then
`klDiv P (treeMarkovMeasure ...) = 0`. -/
theorem klDiv_treeMarkovMeasure_self_eq_zero {P : Measure (∀ v, α v)} [IsFiniteMeasure P]
    {p : (∀ v, α v) → ℝ} {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ} {r : V} {pa : V → V}
    (hP : P = (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hae : ∀ᵐ x ∂(Measure.pi ν), treeMarkovDensity pMarg pPair r pa x = p x) :
    klDiv P (treeMarkovMeasure ν pMarg pPair r pa) = 0 := by
  rw [show treeMarkovMeasure ν pMarg pPair r pa = P from
    (treeMarkovMeasure_def _ _ _ _ _).trans <| hP.symm ▸ withDensity_congr_ae
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx]), klDiv_self]

section Decompositions
variable [∀ v, SigmaFinite (ν v)] {P : Measure (∀ v, α v)} [IsProbabilityMeasure P]
variable {p : (∀ v, α v) → ℝ} {pMarg : ∀ v, α v → ℝ} {pPair : ∀ u v, α u → α v → ℝ}
variable (hP : P = (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (p x)))
variable (hMarg : ∀ v, P.map (Function.eval v) =
  (ν v).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a)))
variable (hp_meas : Measurable p) (hp_pos : ∀ x, 0 < p x)
variable (hmMarg : ∀ v, Measurable (pMarg v)) (hpMarg : ∀ v a, 0 < pMarg v a)
variable (hint_p : Integrable (fun x ↦ Real.log (p x)) P)
variable (hint_marg : ∀ v, Integrable (fun x ↦ Real.log (pMarg v (x v))) P)
include hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg

/-- Continuous Chow–Liu KL decomposition for a rooted tree-Markov approximation. -/
theorem klDiv_treeMarkovMeasure_eq {r : V} {pa : V → V} (hpa : IsRootedParentMap r pa)
    (hPair : ∀ v ∈ Finset.univ.erase r, P.map (fun x ↦ (x v, x (pa v))) =
      ((ν v).prod (ν (pa v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa v) q.1 q.2)))
    (hmPair : ∀ v ∈ Finset.univ.erase r, Measurable (Function.uncurry (pPair v (pa v))))
    (hpPair : ∀ v ∈ Finset.univ.erase r, ∀ a b, 0 < pPair v (pa v) a b)
    (hint_pair : ∀ v ∈ Finset.univ.erase r,
      Integrable (fun x ↦ Real.log (pPair v (pa v) (x v) (x (pa v)))) P) :
    klDiv P (treeMarkovMeasure ν pMarg pPair r pa) ≠ ⊤ ∧
      klDiv P (treeMarkovMeasure ν pMarg pPair r pa) +
        ∑ v ∈ Finset.univ.erase r,
          mutualInfoRV (Function.eval v) (Function.eval (pa v)) P = multiInfo P ∧
      (klDiv P (treeMarkovMeasure ν pMarg pPair r pa)).toReal =
        (multiInfo P).toReal -
          ∑ v ∈ Finset.univ.erase r,
            (mutualInfoRV (Function.eval v) (Function.eval (pa v)) P).toReal ∧
      (klDiv P (treeMarkovMeasure ν pMarg pPair r pa)).toReal =
        -(relDiffEntropy (Measure.pi ν) P).toReal +
          ∑ v : V, (relDiffEntropy (ν v) (P.map (Function.eval v))).toReal -
          ∑ v ∈ Finset.univ.erase r,
            (mutualInfoRV (Function.eval v) (Function.eval (pa v)) P).toReal := by
  have : IsProbabilityMeasure (treeMarkovMeasure ν pMarg pPair r pa) :=
    isProbabilityMeasure_treeMarkovMeasure hpa hMarg hPair hmMarg hpMarg hmPair hpPair
  have hq_pos := treeMarkovDensity_pos hpMarg hpPair
  have hlog_pq : (fun x : ∀ v, α v ↦ Real.log (p x / treeMarkovDensity pMarg pPair r pa x)) =
      fun x ↦ (Real.log (p x) - Real.log (pMarg r (x r))) -
        ∑ v ∈ Finset.univ.erase r,
          (Real.log (pPair v (pa v) (x v) (x (pa v))) - Real.log (pMarg (pa v) (x (pa v)))) :=
    funext fun x ↦ by
      rw [Real.log_div (hp_pos x).ne' (hq_pos x).ne', treeMarkovDensity_apply,
        Real.log_mul (hpMarg r (x r)).ne'
          (Finset.prod_pos fun v hv ↦ div_pos (hpPair v hv _ _) (hpMarg (pa v) _)).ne',
        Real.log_prod fun v hv ↦ (div_pos (hpPair v hv _ _) (hpMarg (pa v) _)).ne',
        Finset.sum_congr rfl fun v hv ↦ Real.log_div (hpPair v hv _ _).ne' (hpMarg (pa v) _).ne']
      ring
  have hint_pm : Integrable (fun x ↦ Real.log (p x) - Real.log (pMarg r (x r))) P :=
    hint_p.sub (hint_marg r)
  obtain ⟨hint_q_sum, hint_q_sum_eq⟩ := integrable_and_integral_finset_sum (Finset.univ.erase r)
    (f := fun v (x : ∀ w, α w) ↦
      Real.log (pPair v (pa v) (x v) (x (pa v))) - Real.log (pMarg (pa v) (x (pa v))))
    fun v hv ↦ (hint_pair v hv).sub (hint_marg (pa v))
  have hkl := toReal_klDiv_withDensity_ofReal hP (treeMarkovMeasure_def ν pMarg pPair r pa)
    hp_meas (measurable_treeMarkovDensity hmMarg hmPair) hp_pos hq_pos
    (by rw [hlog_pq]; exact hint_pm.sub hint_q_sum)
  have hbr := multiInfo_and_relDiffEntropy_bridge hP hMarg hp_meas hp_pos hmMarg hpMarg
    hint_p hint_marg
  have hMI := fun v hv ↦ toReal_mutualInfoRV_expanded (measurable_pi_apply v)
    (measurable_pi_apply (pa v)) (hMarg v) (hMarg (pa v)) (hPair v hv) (hmMarg v) (hmMarg (pa v))
    (hmPair v hv) (hpMarg v) (hpMarg (pa v)) (fun q ↦ hpPair v hv q.1 q.2) (hint_marg v)
    (hint_marg (pa v)) (hint_pair v hv)
  simpa only [ENNReal.toReal_sum fun v hv ↦ (hMI v hv).1] using klDiv_decomp_combine hkl.1
    (ENNReal.sum_ne_top.mpr fun v hv ↦ (hMI v hv).1) hbr.1 hbr.2.2 (by
      rw [ENNReal.toReal_sum fun v hv ↦ (hMI v hv).1, hkl.2, hlog_pq,
        integral_sub hint_pm hint_q_sum, integral_sub hint_p (hint_marg r), hint_q_sum_eq,
        Finset.sum_congr rfl (fun v hv ↦ integral_sub (hint_pair v hv) (hint_marg (pa v))),
        Finset.sum_congr rfl (fun v hv ↦ (hMI v hv).2), hbr.2.1,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      linarith only [sum_branch_cancel (Finset.univ.erase r)
        (fun v ↦ ∫ x, Real.log (pPair v (pa v) (x v) (x (pa v))) ∂P)
        (fun v ↦ ∫ x, Real.log (pMarg v (x v)) ∂P)
        (fun v ↦ ∫ x, Real.log (pMarg (pa v) (x (pa v))) ∂P)])

/-- Continuous Chow–Liu comparison equivalence: minimizing KL divergence over rooted trees is
equivalent to maximizing total branch mutual information. -/
theorem klDiv_treeMarkovMeasure_le_iff {r₁ r₂ : V} {pa₁ pa₂ : V → V}
    (hpa₁ : IsRootedParentMap r₁ pa₁) (hpa₂ : IsRootedParentMap r₂ pa₂)
    (hPair₁ : ∀ v ∈ Finset.univ.erase r₁, P.map (fun x ↦ (x v, x (pa₁ v))) =
      ((ν v).prod (ν (pa₁ v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa₁ v) q.1 q.2)))
    (hPair₂ : ∀ v ∈ Finset.univ.erase r₂, P.map (fun x ↦ (x v, x (pa₂ v))) =
      ((ν v).prod (ν (pa₂ v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa₂ v) q.1 q.2)))
    (hmPair₁ : ∀ v ∈ Finset.univ.erase r₁, Measurable (Function.uncurry (pPair v (pa₁ v))))
    (hpPair₁ : ∀ v ∈ Finset.univ.erase r₁, ∀ a b, 0 < pPair v (pa₁ v) a b)
    (hmPair₂ : ∀ v ∈ Finset.univ.erase r₂, Measurable (Function.uncurry (pPair v (pa₂ v))))
    (hpPair₂ : ∀ v ∈ Finset.univ.erase r₂, ∀ a b, 0 < pPair v (pa₂ v) a b)
    (hint_pair₁ : ∀ v ∈ Finset.univ.erase r₁,
      Integrable (fun x ↦ Real.log (pPair v (pa₁ v) (x v) (x (pa₁ v)))) P)
    (hint_pair₂ : ∀ v ∈ Finset.univ.erase r₂,
      Integrable (fun x ↦ Real.log (pPair v (pa₂ v) (x v) (x (pa₂ v)))) P) :
    klDiv P (treeMarkovMeasure ν pMarg pPair r₁ pa₁) ≤
        klDiv P (treeMarkovMeasure ν pMarg pPair r₂ pa₂) ↔
      ∑ v ∈ Finset.univ.erase r₂, mutualInfoRV (Function.eval v) (Function.eval (pa₂ v)) P ≤
        ∑ v ∈ Finset.univ.erase r₁, mutualInfoRV (Function.eval v) (Function.eval (pa₁ v)) P :=
  ennreal_le_iff_of_add_eq
    (multiInfo_and_relDiffEntropy_bridge hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg).1
    (klDiv_treeMarkovMeasure_eq hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg
      hpa₁ hPair₁ hmPair₁ hpPair₁ hint_pair₁).2.1
    (klDiv_treeMarkovMeasure_eq hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg
      hpa₂ hPair₂ hmPair₂ hpPair₂ hint_pair₂).2.1

/-- Continuous weakly meshed KL decomposition. -/
theorem klDiv_weaklyMeshMarkovMeasure_eq
    {m p₁ p₂ : V} {pTriple : α m → α p₁ → α p₂ → ℝ} {r : V} {pa : V → V}
    (hrm : r ≠ m) (hm1 : m ≠ p₁) (hm2 : m ≠ p₂) (h12 : p₁ ≠ p₂)
    (hpa_ne_m : ∀ v, v ≠ m → pa v ≠ m)
    (hpa_sub : IsRootedParentMap (⟨r, hrm⟩ : {v : V // v ≠ m})
      (fun v : {v : V // v ≠ m} ↦ ⟨pa v.1, hpa_ne_m v.1 v.2⟩))
    (hPair12 : P.map (fun x ↦ (x p₁, x p₂)) =
      ((ν p₁).prod (ν p₂)).withDensity (fun q ↦ ENNReal.ofReal (pPair p₁ p₂ q.1 q.2)))
    (hTriple : P.map (fun x ↦ (x m, (x p₁, x p₂))) =
      ((ν m).prod ((ν p₁).prod (ν p₂))).withDensity
        (fun q ↦ ENNReal.ofReal (pTriple q.1 q.2.1 q.2.2)))
    (hPair : ∀ v ∈ (Finset.univ.erase r).erase m, P.map (fun x ↦ (x v, x (pa v))) =
      ((ν v).prod (ν (pa v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa v) q.1 q.2)))
    (hmPair12 : Measurable (Function.uncurry (pPair p₁ p₂))) (hpPair12 : ∀ b c, 0 < pPair p₁ p₂ b c)
    (hmTriple : Measurable (fun q : α m × (α p₁ × α p₂) ↦ pTriple q.1 q.2.1 q.2.2))
    (hpTriple : ∀ a b c, 0 < pTriple a b c)
    (hmPair : ∀ v ∈ (Finset.univ.erase r).erase m, Measurable (Function.uncurry (pPair v (pa v))))
    (hpPair : ∀ v ∈ (Finset.univ.erase r).erase m, ∀ a b, 0 < pPair v (pa v) a b)
    (hint_pair12 : Integrable (fun x : ∀ w, α w ↦ Real.log (pPair p₁ p₂ (x p₁) (x p₂))) P)
    (hint_triple : Integrable (fun x : ∀ w, α w ↦ Real.log (pTriple (x m) (x p₁) (x p₂))) P)
    (hint_pair : ∀ v ∈ (Finset.univ.erase r).erase m,
      Integrable (fun x : ∀ w, α w ↦ Real.log (pPair v (pa v) (x v) (x (pa v)))) P) :
    klDiv P (weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa) ≠ ⊤ ∧
      klDiv P (weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa) +
        (mutualInfoRV (Function.eval m) (fun x ↦ (x p₁, x p₂)) P +
          ∑ v ∈ (Finset.univ.erase r).erase m,
            mutualInfoRV (Function.eval v) (Function.eval (pa v)) P) = multiInfo P ∧
      (klDiv P (weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa)).toReal =
        (multiInfo P).toReal -
          ((mutualInfoRV (Function.eval m) (fun x ↦ (x p₁, x p₂)) P).toReal +
            ∑ v ∈ (Finset.univ.erase r).erase m,
              (mutualInfoRV (Function.eval v) (Function.eval (pa v)) P).toReal) ∧
      (klDiv P (weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa)).toReal =
        -(relDiffEntropy (Measure.pi ν) P).toReal +
          ∑ v : V, (relDiffEntropy (ν v) (P.map (Function.eval v))).toReal -
          ((mutualInfoRV (Function.eval m) (fun x ↦ (x p₁, x p₂)) P).toReal +
            ∑ v ∈ (Finset.univ.erase r).erase m,
              (mutualInfoRV (Function.eval v) (Function.eval (pa v)) P).toReal) := by
  have : IsProbabilityMeasure (weaklyMeshMarkovMeasure ν pMarg pPair pTriple r pa) :=
    isProbabilityMeasure_weaklyMeshMarkovMeasure hrm hm1 hm2 h12 hpa_ne_m hpa_sub hMarg
      hPair12 hTriple hPair hmMarg hpMarg hmPair12 hpPair12 hmTriple hmPair hpPair
  have hq_pos := weaklyMeshMarkovDensity_pos hpMarg hpPair12 hpTriple hpPair
  have hlog_pq : (fun x : ∀ v, α v ↦
        Real.log (p x / weaklyMeshMarkovDensity pMarg pPair pTriple r pa x)) =
      fun x ↦ ((Real.log (p x) - Real.log (pMarg r (x r))) -
        (Real.log (pTriple (x m) (x p₁) (x p₂)) - Real.log (pPair p₁ p₂ (x p₁) (x p₂)))) -
        ∑ v ∈ (Finset.univ.erase r).erase m,
          (Real.log (pPair v (pa v) (x v) (x (pa v))) - Real.log (pMarg (pa v) (x (pa v)))) :=
    funext fun x ↦ by
      rw [Real.log_div (hp_pos x).ne' (hq_pos x).ne', weaklyMeshMarkovDensity_apply,
        Real.log_mul (mul_pos (hpMarg r (x r)) (div_pos (hpTriple _ _ _) (hpPair12 _ _))).ne'
          (Finset.prod_pos fun v hv ↦ div_pos (hpPair v hv _ _) (hpMarg (pa v) _)).ne',
        Real.log_mul (hpMarg r (x r)).ne' (div_pos (hpTriple _ _ _) (hpPair12 _ _)).ne',
        Real.log_div (hpTriple _ _ _).ne' (hpPair12 _ _).ne',
        Real.log_prod fun v hv ↦ (div_pos (hpPair v hv _ _) (hpMarg (pa v) _)).ne',
        Finset.sum_congr rfl fun v hv ↦ Real.log_div (hpPair v hv _ _).ne' (hpMarg (pa v) _).ne']
      ring
  have hint_pm : Integrable (fun x ↦ Real.log (p x) - Real.log (pMarg r (x r))) P :=
    hint_p.sub (hint_marg r)
  have hint_tp : Integrable
      (fun x ↦ Real.log (pTriple (x m) (x p₁) (x p₂)) - Real.log (pPair p₁ p₂ (x p₁) (x p₂))) P :=
    hint_triple.sub hint_pair12
  have hint_pmtp : Integrable (fun x ↦ (Real.log (p x) - Real.log (pMarg r (x r))) -
      (Real.log (pTriple (x m) (x p₁) (x p₂)) - Real.log (pPair p₁ p₂ (x p₁) (x p₂)))) P :=
    hint_pm.sub hint_tp
  obtain ⟨hint_q_sum, hint_q_sum_eq⟩ := integrable_and_integral_finset_sum
    ((Finset.univ.erase r).erase m) (f := fun v (x : ∀ w, α w) ↦
      Real.log (pPair v (pa v) (x v) (x (pa v))) - Real.log (pMarg (pa v) (x (pa v))))
    fun v hv ↦ (hint_pair v hv).sub (hint_marg (pa v))
  have hkl := toReal_klDiv_withDensity_ofReal hP
    (weaklyMeshMarkovMeasure_def ν pMarg pPair pTriple r pa)
    hp_meas (measurable_weaklyMeshMarkovDensity hmMarg hmPair12 hmTriple hmPair) hp_pos hq_pos
    (by rw [hlog_pq]; exact hint_pmtp.sub hint_q_sum)
  have hbr := multiInfo_and_relDiffEntropy_bridge hP hMarg hp_meas hp_pos hmMarg hpMarg
    hint_p hint_marg
  have hMI_t := toReal_mutualInfoRV_expanded (measurable_pi_apply m)
    ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂)) (hMarg m) hPair12 hTriple (hmMarg m)
    hmPair12 hmTriple (hpMarg m) (fun q ↦ hpPair12 q.1 q.2) (fun q ↦ hpTriple q.1 q.2.1 q.2.2)
    (hint_marg m) hint_pair12 hint_triple
  have hMI := fun v hv ↦ toReal_mutualInfoRV_expanded (measurable_pi_apply v)
    (measurable_pi_apply (pa v)) (hMarg v) (hMarg (pa v)) (hPair v hv) (hmMarg v) (hmMarg (pa v))
    (hmPair v hv) (hpMarg v) (hpMarg (pa v)) (fun q ↦ hpPair v hv q.1 q.2) (hint_marg v)
    (hint_marg (pa v)) (hint_pair v hv)
  have hsum_ne : (∑ v ∈ (Finset.univ.erase r).erase m,
      mutualInfoRV (Function.eval v) (Function.eval (pa v)) P) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun v hv ↦ (hMI v hv).1
  simpa only [ENNReal.toReal_add hMI_t.1 hsum_ne, ENNReal.toReal_sum fun v hv ↦ (hMI v hv).1] using
    klDiv_decomp_combine hkl.1 (ENNReal.add_ne_top.mpr ⟨hMI_t.1, hsum_ne⟩) hbr.1 hbr.2.2 (by
      rw [ENNReal.toReal_add hMI_t.1 hsum_ne, ENNReal.toReal_sum fun v hv ↦ (hMI v hv).1, hkl.2,
        hlog_pq, integral_sub hint_pmtp hint_q_sum, integral_sub hint_pm hint_tp,
        integral_sub hint_p (hint_marg r), integral_sub hint_triple hint_pair12, hint_q_sum_eq,
        Finset.sum_congr rfl (fun v hv ↦ integral_sub (hint_pair v hv) (hint_marg (pa v))), hMI_t.2,
        Finset.sum_congr rfl (fun v hv ↦ (hMI v hv).2), hbr.2.1,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrm.symm, Finset.mem_univ m⟩)]
      linarith only [sum_branch_cancel ((Finset.univ.erase r).erase m)
        (fun v ↦ ∫ x, Real.log (pPair v (pa v) (x v) (x (pa v))) ∂P)
        (fun v ↦ ∫ x, Real.log (pMarg v (x v)) ∂P)
        (fun v ↦ ∫ x, Real.log (pMarg (pa v) (x (pa v))) ∂P)])

/-- Continuous weakly meshed KL comparison equivalence. -/
theorem klDiv_weaklyMeshMarkovMeasure_le_iff
    {m₁ p₁₁ p₁₂ : V} {pTriple₁ : α m₁ → α p₁₁ → α p₁₂ → ℝ} {r₁ : V} {pa₁ : V → V}
    {m₂ p₂₁ p₂₂ : V} {pTriple₂ : α m₂ → α p₂₁ → α p₂₂ → ℝ} {r₂ : V} {pa₂ : V → V}
    (hrm₁ : r₁ ≠ m₁) (hm1₁ : m₁ ≠ p₁₁) (hm2₁ : m₁ ≠ p₁₂) (h12₁ : p₁₁ ≠ p₁₂)
    (hpa_ne_m₁ : ∀ v, v ≠ m₁ → pa₁ v ≠ m₁)
    (hpa_sub₁ : IsRootedParentMap (⟨r₁, hrm₁⟩ : {v : V // v ≠ m₁})
      (fun v : {v : V // v ≠ m₁} ↦ ⟨pa₁ v.1, hpa_ne_m₁ v.1 v.2⟩))
    (hrm₂ : r₂ ≠ m₂) (hm1₂ : m₂ ≠ p₂₁) (hm2₂ : m₂ ≠ p₂₂) (h12₂ : p₂₁ ≠ p₂₂)
    (hpa_ne_m₂ : ∀ v, v ≠ m₂ → pa₂ v ≠ m₂)
    (hpa_sub₂ : IsRootedParentMap (⟨r₂, hrm₂⟩ : {v : V // v ≠ m₂})
      (fun v : {v : V // v ≠ m₂} ↦ ⟨pa₂ v.1, hpa_ne_m₂ v.1 v.2⟩))
    (hPair12₁ : P.map (fun x ↦ (x p₁₁, x p₁₂)) =
      ((ν p₁₁).prod (ν p₁₂)).withDensity (fun q ↦ ENNReal.ofReal (pPair p₁₁ p₁₂ q.1 q.2)))
    (hTriple₁ : P.map (fun x ↦ (x m₁, (x p₁₁, x p₁₂))) =
      ((ν m₁).prod ((ν p₁₁).prod (ν p₁₂))).withDensity
        (fun q ↦ ENNReal.ofReal (pTriple₁ q.1 q.2.1 q.2.2)))
    (hPair₁ : ∀ v ∈ (Finset.univ.erase r₁).erase m₁, P.map (fun x ↦ (x v, x (pa₁ v))) =
      ((ν v).prod (ν (pa₁ v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa₁ v) q.1 q.2)))
    (hPair12₂ : P.map (fun x ↦ (x p₂₁, x p₂₂)) =
      ((ν p₂₁).prod (ν p₂₂)).withDensity (fun q ↦ ENNReal.ofReal (pPair p₂₁ p₂₂ q.1 q.2)))
    (hTriple₂ : P.map (fun x ↦ (x m₂, (x p₂₁, x p₂₂))) =
      ((ν m₂).prod ((ν p₂₁).prod (ν p₂₂))).withDensity
        (fun q ↦ ENNReal.ofReal (pTriple₂ q.1 q.2.1 q.2.2)))
    (hPair₂ : ∀ v ∈ (Finset.univ.erase r₂).erase m₂, P.map (fun x ↦ (x v, x (pa₂ v))) =
      ((ν v).prod (ν (pa₂ v))).withDensity (fun q ↦ ENNReal.ofReal (pPair v (pa₂ v) q.1 q.2)))
    (hmPair12₁ : Measurable (Function.uncurry (pPair p₁₁ p₁₂)))
    (hpPair12₁ : ∀ b c, 0 < pPair p₁₁ p₁₂ b c)
    (hmTriple₁ : Measurable (fun q : α m₁ × (α p₁₁ × α p₁₂) ↦ pTriple₁ q.1 q.2.1 q.2.2))
    (hpTriple₁ : ∀ a b c, 0 < pTriple₁ a b c)
    (hmPair₁ : ∀ v ∈ (Finset.univ.erase r₁).erase m₁,
      Measurable (Function.uncurry (pPair v (pa₁ v))))
    (hpPair₁ : ∀ v ∈ (Finset.univ.erase r₁).erase m₁, ∀ a b, 0 < pPair v (pa₁ v) a b)
    (hmPair12₂ : Measurable (Function.uncurry (pPair p₂₁ p₂₂)))
    (hpPair12₂ : ∀ b c, 0 < pPair p₂₁ p₂₂ b c)
    (hmTriple₂ : Measurable (fun q : α m₂ × (α p₂₁ × α p₂₂) ↦ pTriple₂ q.1 q.2.1 q.2.2))
    (hpTriple₂ : ∀ a b c, 0 < pTriple₂ a b c)
    (hmPair₂ : ∀ v ∈ (Finset.univ.erase r₂).erase m₂,
      Measurable (Function.uncurry (pPair v (pa₂ v))))
    (hpPair₂ : ∀ v ∈ (Finset.univ.erase r₂).erase m₂, ∀ a b, 0 < pPair v (pa₂ v) a b)
    (hint_pair12₁ : Integrable (fun x : ∀ w, α w ↦ Real.log (pPair p₁₁ p₁₂ (x p₁₁) (x p₁₂))) P)
    (hint_triple₁ : Integrable (fun x : ∀ w, α w ↦ Real.log (pTriple₁ (x m₁) (x p₁₁) (x p₁₂))) P)
    (hint_pair₁ : ∀ v ∈ (Finset.univ.erase r₁).erase m₁,
      Integrable (fun x : ∀ w, α w ↦ Real.log (pPair v (pa₁ v) (x v) (x (pa₁ v)))) P)
    (hint_pair12₂ : Integrable (fun x : ∀ w, α w ↦ Real.log (pPair p₂₁ p₂₂ (x p₂₁) (x p₂₂))) P)
    (hint_triple₂ : Integrable (fun x : ∀ w, α w ↦ Real.log (pTriple₂ (x m₂) (x p₂₁) (x p₂₂))) P)
    (hint_pair₂ : ∀ v ∈ (Finset.univ.erase r₂).erase m₂,
      Integrable (fun x : ∀ w, α w ↦ Real.log (pPair v (pa₂ v) (x v) (x (pa₂ v)))) P) :
    klDiv P (weaklyMeshMarkovMeasure ν pMarg pPair pTriple₁ r₁ pa₁) ≤
        klDiv P (weaklyMeshMarkovMeasure ν pMarg pPair pTriple₂ r₂ pa₂) ↔
      mutualInfoRV (Function.eval m₂) (fun x ↦ (x p₂₁, x p₂₂)) P +
          ∑ v ∈ (Finset.univ.erase r₂).erase m₂,
            mutualInfoRV (Function.eval v) (Function.eval (pa₂ v)) P ≤
        mutualInfoRV (Function.eval m₁) (fun x ↦ (x p₁₁, x p₁₂)) P +
          ∑ v ∈ (Finset.univ.erase r₁).erase m₁,
            mutualInfoRV (Function.eval v) (Function.eval (pa₁ v)) P :=
  ennreal_le_iff_of_add_eq
    (multiInfo_and_relDiffEntropy_bridge hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg).1
    (klDiv_weaklyMeshMarkovMeasure_eq (m := m₁) (p₁ := p₁₁) (p₂ := p₁₂) (pTriple := pTriple₁)
      (r := r₁) (pa := pa₁) hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg hrm₁ hm1₁ hm2₁
      h12₁ hpa_ne_m₁ hpa_sub₁ hPair12₁ hTriple₁ hPair₁ hmPair12₁ hpPair12₁ hmTriple₁ hpTriple₁
      hmPair₁ hpPair₁ hint_pair12₁ hint_triple₁ hint_pair₁).2.1
    (klDiv_weaklyMeshMarkovMeasure_eq (m := m₂) (p₁ := p₂₁) (p₂ := p₂₂) (pTriple := pTriple₂)
      (r := r₂) (pa := pa₂) hP hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg hrm₂ hm1₂ hm2₂
      h12₂ hpa_ne_m₂ hpa_sub₂ hPair12₂ hTriple₂ hPair₂ hmPair12₂ hpPair12₂ hmTriple₂ hpTriple₂
      hmPair₂ hpPair₂ hint_pair12₂ hint_triple₂ hint_pair₂).2.1

end Decompositions
end MainTheorems

/-! ### Section 6: Non-degenerate continuous Gaussian witness -/

section GaussianWitness
open ProbabilityTheory

private lemma continuous_gaussianPDFReal_zero (v : ℝ≥0) : Continuous (gaussianPDFReal 0 v) := by
  rw [gaussianPDFReal_def]; exact continuous_const.mul (Real.continuous_exp.comp
    ((((continuous_id.sub continuous_const).pow 2).neg).div_const _))
private lemma lintegral_gaussianPDFReal_conv_one (b : ℝ) :
    ∫⁻ t, ENNReal.ofReal (gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (b - t)) ∂volume =
      ENNReal.ofReal (gaussianPDFReal 0 2 b) := by
  simp_rw [show ∀ t : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (b - t)) =
      ENNReal.ofReal (gaussianPDFReal 0 2 b) *
        ENNReal.ofReal (gaussianPDFReal (b / 2) (2⁻¹ : ℝ≥0) t) from fun t ↦ by
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_pos 0 2 b two_ne_zero).le]; congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_inv]
    have hpre : (√(2 * Real.pi * 1))⁻¹ * (√(2 * Real.pi * 1))⁻¹ =
        (√(2 * Real.pi * 2))⁻¹ * (√(2 * Real.pi * (2 : ℝ)⁻¹))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2; ring
    rw [mul_mul_mul_comm, ← Real.exp_add, hpre,
      show -(t ^ 2) / (2 * 1) + -((b - t) ^ 2) / (2 * 1) =
        -(b ^ 2) / (2 * 2) + -((t - b / 2) ^ 2) / (2 * (2 : ℝ)⁻¹) by ring, Real.exp_add]; ring]
  have hm : Measurable (fun t ↦ ENNReal.ofReal (gaussianPDFReal (b / 2) (2⁻¹) t)) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _)
  rw [lintegral_const_mul _ hm, lintegral_gaussianPDFReal_eq_one _ (inv_ne_zero two_ne_zero),
    mul_one]
private lemma withDensity_prod_fst_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    {f : X × Y → ℝ≥0∞} {g : X → ℝ≥0∞} (hf : Measurable f) (h : ∀ a, ∫⁻ b, f (a, b) ∂ν = g a) :
    ((μ.prod ν).withDensity f).fst = μ.withDensity g := Measure.ext fun s hs ↦ by
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs),
    lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun a ↦ by by_cases ha : a ∈ s <;> simp [ha, ← h a]
private lemma withDensity_prod_snd_eq {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    {f : ℝ × ℝ → ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∀ b, ∫⁻ a, f (a, b) ∂μ = g b) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity g := Measure.ext fun s hs ↦ by
  rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_snd hs),
    lintegral_prod_symm _ (hf.indicator (measurable_snd hs)).aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun b ↦ by by_cases hb : b ∈ s <;> simp [hb, ← h b]
private lemma fin3_withDensity_map_pair {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    {p : (Fin 3 → ℝ) → ℝ≥0∞} {q : ℝ × ℝ → ℝ≥0∞} (hp : Measurable p)
    (h : ∀ a b : ℝ, ∫⁻ c : ℝ, p (fun v ↦ if v = i then a else if v = j then b else c) ∂volume =
      q (a, b)) :
    ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).withDensity p).map (fun x ↦ (x i, x j)) =
      ((volume : Measure ℝ).prod volume).withDensity q := by
  have hcov : ∀ v : Fin 3, v = i ∨ v = j ∨ v = k := by clear p q hp h; revert i j k; decide
  let inv : (ℝ × ℝ) × ℝ → (Fin 3 → ℝ) :=
    fun z v ↦ if v = i then z.1.1 else if v = j then z.1.2 else z.2
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    { toFun := fun x ↦ ((x i, x j), x k), invFun := inv
      left_inv := fun _ ↦ funext fun v ↦ by
        rcases hcov v with rfl | rfl | rfl <;> simp [inv, hij.symm, hik.symm, hjk.symm]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp [inv, hij.symm, hik.symm, hjk.symm]
      measurable_toFun :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      measurable_invFun := Measurable.of_eval fun v ↦ by
        change Measurable (fun z : (ℝ × ℝ) × ℝ ↦
          if v = i then z.1.1 else if v = j then z.1.2 else z.2)
        rcases hcov v with rfl | rfl | rfl
        · simp only [↓reduceIte]; exact measurable_fst.comp measurable_fst
        · simp only [hij.symm, ↓reduceIte]; exact measurable_snd.comp measurable_fst
        · simp only [hik.symm, hjk.symm, ↓reduceIte]; exact measurable_snd }
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ))
      (((volume : Measure ℝ).prod volume).prod volume) :=
    (⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ by
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),
        show e.symm ⁻¹' Set.univ.pi s = (s i ×ˢ s j) ×ˢ s k by
          ext ⟨⟨_, _⟩, _⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e, inv]
          refine ⟨fun h ↦ ⟨⟨by simpa using h i, by simpa [hij.symm] using h j⟩,
            by simpa [hik.symm, hjk.symm] using h k⟩, fun ⟨⟨hi, hj⟩, hk⟩ v ↦ ?_⟩
          rcases hcov v with rfl | rfl | rfl <;> simp [hij.symm, hik.symm, hjk.symm, hi, hj, hk],
        Measure.prod_prod, Measure.prod_prod, ← show ({i, j, k} : Finset (Fin 3)) = Finset.univ from
          Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
            Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]; rfl),
        Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
        Finset.prod_singleton, mul_assoc]).symm⟩ : MeasurePreserving e.symm _ _).symm
  have hpe : Measurable (fun z ↦ p (e.symm z)) := hp.comp e.symm.measurable
  have hmap_e : ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).withDensity p).map e =
      (((volume : Measure ℝ).prod volume).prod volume).withDensity (fun z ↦ p (e.symm z)) :=
    Measure.ext fun S hS ↦ by
      rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
        withDensity_apply _ hS, ← lintegral_indicator (e.measurable hS), ← lintegral_indicator hS,
        show (e ⁻¹' S).indicator p = fun x ↦ S.indicator (fun z ↦ p (e.symm z)) (e x) from
          funext fun x ↦ by by_cases hx : e x ∈ S <;> simp [hx],
        ← lintegral_map (hpe.indicator hS) hmp.measurable, hmp.map_eq]
  rw [show (fun x : Fin 3 → ℝ ↦ (x i, x j)) = Prod.fst ∘ e from rfl,
    ← Measure.map_map measurable_fst e.measurable, ← Measure.fst, hmap_e]
  exact withDensity_prod_fst_eq hpe fun ⟨a, b⟩ ↦ h a b
private noncomputable def gauss3P : (Fin 3 → ℝ) → ℝ := fun x ↦
  gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 1 (x 1 - x 0) * gaussianPDFReal 0 1 (x 2)
private noncomputable def gauss3Marg : Fin 3 → ℝ → ℝ
  | 0 => gaussianPDFReal 0 1 | 1 => gaussianPDFReal 0 2 | 2 => gaussianPDFReal 0 1
private noncomputable def gauss3Pair : Fin 3 → Fin 3 → ℝ → ℝ → ℝ := fun u v a b ↦
  if u = 1 ∧ v = 0 then gaussianPDFReal 0 1 b * gaussianPDFReal 0 1 (a - b)
  else gauss3Marg u a * gauss3Marg v b

/-- Non-degenerate continuous Lebesgue-density witness on `Fin 3 → ℝ`: a correlated 3-variable
continuous Gaussian law `P` (`X₀ ~ N(0,1)`, `X₁ = X₀ + ε₁`, `X₂ ~ N(0,1)`) admits two rooted
trees `(0, pa₁)` and `(0, pa₂)` with `klDiv P Q₁ = 0 < klDiv P Q₂ < ⊤` and strictly larger
branch mutual-information sum for `pa₁`. -/
theorem exists_continuous_gaussian_treeMarkov_klDiv_strict :
    ∃ (P : Measure (Fin 3 → ℝ)) (_ : IsProbabilityMeasure P)
      (p : (Fin 3 → ℝ) → ℝ) (pMarg : ∀ _ : Fin 3, ℝ → ℝ) (pPair : ∀ _ _ : Fin 3, ℝ → ℝ → ℝ)
      (pa₁ pa₂ : Fin 3 → Fin 3),
      IsRootedParentMap (0 : Fin 3) pa₁ ∧ IsRootedParentMap (0 : Fin 3) pa₂ ∧
      P = (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).withDensity
            (fun x ↦ ENNReal.ofReal (p x)) ∧
      (∀ v, P.map (Function.eval v) =
            (volume : Measure ℝ).withDensity (fun a ↦ ENNReal.ofReal (pMarg v a))) ∧
      (∀ v ∈ Finset.univ.erase (0 : Fin 3), P.map (fun x ↦ (x v, x (pa₁ v))) =
            ((volume : Measure ℝ).prod volume).withDensity
              (fun q ↦ ENNReal.ofReal (pPair v (pa₁ v) q.1 q.2))) ∧
      (∀ v ∈ Finset.univ.erase (0 : Fin 3), P.map (fun x ↦ (x v, x (pa₂ v))) =
            ((volume : Measure ℝ).prod volume).withDensity
              (fun q ↦ ENNReal.ofReal (pPair v (pa₂ v) q.1 q.2))) ∧
      klDiv P (treeMarkovMeasure (fun _ ↦ volume) pMarg pPair 0 pa₁) = 0 ∧
      0 < klDiv P (treeMarkovMeasure (fun _ ↦ volume) pMarg pPair 0 pa₂) ∧
      klDiv P (treeMarkovMeasure (fun _ ↦ volume) pMarg pPair 0 pa₂) ≠ ⊤ ∧
      ∑ v ∈ Finset.univ.erase (0 : Fin 3),
          mutualInfoRV (Function.eval v) (Function.eval (pa₂ v)) P <
        ∑ v ∈ Finset.univ.erase (0 : Fin 3),
          mutualInfoRV (Function.eval v) (Function.eval (pa₁ v)) P := by
  let μ₃ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)
  let pa₁ : Fin 3 → Fin 3 := fun _ ↦ 0
  let pa₂ : Fin 3 → Fin 3 := fun v ↦ match v with | 0 => 0 | 1 => 2 | 2 => 0
  let P : Measure (Fin 3 → ℝ) := μ₃.withDensity (fun x ↦ ENNReal.ofReal (gauss3P x))
  have hg1_m := measurable_gaussianPDFReal 0 1; have hg2_m := measurable_gaussianPDFReal 0 2
  have hg1_em : Measurable (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) :=
    ENNReal.measurable_ofReal.comp hg1_m
  have hg1_sm : ∀ a : ℝ, Measurable (fun b ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (b - a))) :=
    fun _ ↦ ENNReal.measurable_ofReal.comp (hg1_m.comp (measurable_id.sub measurable_const))
  have hg1_pos := fun t ↦ gaussianPDFReal_pos 0 1 t one_ne_zero
  have hg2_pos := fun t ↦ gaussianPDFReal_pos 0 2 t two_ne_zero
  have hg1_int := lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hg1_shift : ∀ a : ℝ, ∫⁻ t, ENNReal.ofReal (gaussianPDFReal 0 1 (t - a)) ∂volume = 1 :=
    fun a ↦ by rw [lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) a,
      hg1_int]
  have hp_meas : Measurable gauss3P := ((hg1_m.comp (measurable_pi_apply 0)).mul
    (hg1_m.comp ((measurable_pi_apply 1).sub (measurable_pi_apply 0)))).mul
    (hg1_m.comp (measurable_pi_apply 2))
  have hp_enn : Measurable (fun x : Fin 3 → ℝ ↦ ENNReal.ofReal (gauss3P x)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hp_pos : ∀ x, 0 < gauss3P x := fun _ ↦ mul_pos (mul_pos (hg1_pos _) (hg1_pos _)) (hg1_pos _)
  have hPair_10 := fin3_withDensity_map_pair (i := 1) (j := 0) (k := 2) (by decide) (by decide)
    (by decide) hp_enn (q := fun q ↦ ENNReal.ofReal (gauss3Pair 1 0 q.1 q.2)) fun a b ↦ by
      simp only [gauss3P, gauss3Pair, and_self, ↓reduceIte, (by decide : (0 : Fin 3) ≠ 1),
        (by decide : (2 : Fin 3) ≠ 1), (by decide : (2 : Fin 3) ≠ 0),
        ENNReal.ofReal_mul (mul_pos (hg1_pos _) (hg1_pos _)).le]
      rw [lintegral_const_mul _ hg1_em, hg1_int, mul_one]
  have hPair_20 := fin3_withDensity_map_pair (i := 2) (j := 0) (k := 1) (by decide) (by decide)
    (by decide) hp_enn (q := fun q ↦ ENNReal.ofReal (gauss3Pair 2 0 q.1 q.2)) fun a b ↦ by
      simp_rw [show ∀ c : ℝ, ENNReal.ofReal (gauss3P (fun v ↦ if v = 2 then a else if v = 0 then b
          else c)) = ENNReal.ofReal (gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 b) *
            ENNReal.ofReal (gaussianPDFReal 0 1 (c - b)) from fun c ↦ by
        simp only [gauss3P, ↓reduceIte, (by decide : (0 : Fin 3) ≠ 2),
          (by decide : (1 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0)]
        rw [← ENNReal.ofReal_mul (mul_pos (hg1_pos _) (hg1_pos _)).le]; congr 1; ring]
      rw [lintegral_const_mul _ (hg1_sm b), hg1_shift b, mul_one]; simp [gauss3Pair, gauss3Marg]
  have hPair_12 := fin3_withDensity_map_pair (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    (by decide) hp_enn (q := fun q ↦ ENNReal.ofReal (gauss3Pair 1 2 q.1 q.2)) fun a b ↦ by
      simp_rw [show ∀ c : ℝ, ENNReal.ofReal (gauss3P (fun v ↦ if v = 1 then a else if v = 2 then b
          else c)) = ENNReal.ofReal (gaussianPDFReal 0 1 b) *
            ENNReal.ofReal (gaussianPDFReal 0 1 c * gaussianPDFReal 0 1 (a - c)) from fun c ↦ by
        simp only [gauss3P, ↓reduceIte, (by decide : (0 : Fin 3) ≠ 1),
          (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
        rw [← ENNReal.ofReal_mul (hg1_pos _).le]; congr 1; ring]
      have hcm : Measurable (fun c : ℝ ↦ ENNReal.ofReal
          (gaussianPDFReal 0 1 c * gaussianPDFReal 0 1 (a - c))) :=
        ENNReal.measurable_ofReal.comp (hg1_m.mul (hg1_m.comp (measurable_const.sub measurable_id)))
      rw [lintegral_const_mul _ hcm, lintegral_gaussianPDFReal_conv_one a,
        ← ENNReal.ofReal_mul (hg1_pos _).le, mul_comm]; simp [gauss3Pair, gauss3Marg]
  have hmap_fst : ∀ i j : Fin 3, P.map (Function.eval i) = (P.map (fun x ↦ (x i, x j))).fst :=
    fun i j ↦ (Measure.map_map measurable_fst
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).symm
  have hMarg : ∀ v : Fin 3, P.map (Function.eval v) =
      (volume : Measure ℝ).withDensity (fun a ↦ ENNReal.ofReal (gauss3Marg v a)) := fun v ↦
    match v with
    | 0 => by
      rw [show P.map (Function.eval (0 : Fin 3)) = (P.map (fun x ↦ (x 1, x 0))).snd from
          (Measure.map_map measurable_snd
            ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0))).symm, hPair_10]
      refine withDensity_prod_snd_eq (ENNReal.measurable_ofReal.comp
        ((hg1_m.comp measurable_snd).mul
          (hg1_m.comp (measurable_fst.sub measurable_snd)))) fun b ↦ ?_
      simp only [gauss3Pair, gauss3Marg, and_self, ↓reduceIte, ENNReal.ofReal_mul (hg1_pos b).le]
      rw [lintegral_const_mul _ (hg1_sm b), hg1_shift b, mul_one]
    | 1 => by
      rw [hmap_fst 1 2, hPair_12]
      refine withDensity_prod_fst_eq (ENNReal.measurable_ofReal.comp
        ((hg2_m.comp measurable_fst).mul (hg1_m.comp measurable_snd))) fun a ↦ ?_
      simp only [gauss3Pair, gauss3Marg, (by decide : (2 : Fin 3) ≠ 0), and_false, ↓reduceIte,
        ENNReal.ofReal_mul (hg2_pos a).le]; rw [lintegral_const_mul _ hg1_em, hg1_int, mul_one]
    | 2 => by
      rw [hmap_fst 2 0, hPair_20]
      refine withDensity_prod_fst_eq (ENNReal.measurable_ofReal.comp
        ((hg1_m.comp measurable_fst).mul (hg1_m.comp measurable_snd))) fun a ↦ ?_
      simp only [gauss3Pair, gauss3Marg, (by decide : (2 : Fin 3) ≠ 1), false_and, ↓reduceIte,
        ENNReal.ofReal_mul (hg1_pos a).le]; rw [lintegral_const_mul _ hg1_em, hg1_int, mul_one]
  have hprob : IsProbabilityMeasure P := ⟨by
    rw [show P Set.univ = (P.map (Function.eval (0 : Fin 3))) Set.univ by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ],
      hMarg 0, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hg1_int⟩
  have hpa₁ : IsRootedParentMap (0 : Fin 3) pa₁ := ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩
  have hpa₂ : IsRootedParentMap (0 : Fin 3) pa₂ := ⟨rfl, fun v ↦ ⟨2, by fin_cases v <;> decide⟩⟩
  have hmMarg : ∀ v : Fin 3, Measurable (gauss3Marg v) := fun v ↦ by fin_cases v <;> assumption
  have hpMarg : ∀ v : Fin 3, ∀ a, 0 < gauss3Marg v a := fun v ↦ by fin_cases v <;> assumption
  have hmPairAll : ∀ u v : Fin 3, Measurable (Function.uncurry (gauss3Pair u v)) := fun u v ↦ by
    change Measurable (fun q : ℝ × ℝ ↦ gauss3Pair u v q.1 q.2); by_cases h : u = 1 ∧ v = 0
    · rcases h with ⟨rfl, rfl⟩
      exact (hg1_m.comp measurable_snd).mul (hg1_m.comp (measurable_fst.sub measurable_snd))
    · simp only [gauss3Pair, h, ↓reduceIte]
      exact ((hmMarg u).comp measurable_fst).mul ((hmMarg v).comp measurable_snd)
  have hpPairAll : ∀ u v : Fin 3, ∀ a b, 0 < gauss3Pair u v a b := fun u v a b ↦ by
    by_cases h : u = 1 ∧ v = 0
    · rcases h with ⟨rfl, rfl⟩; exact mul_pos (hg1_pos _) (hg1_pos _)
    · simp only [gauss3Pair, h, ↓reduceIte]; exact mul_pos (hpMarg u a) (hpMarg v b)
  have hPair₁ : ∀ v ∈ Finset.univ.erase (0 : Fin 3), P.map (fun x ↦ (x v, x (pa₁ v))) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun q ↦ ENNReal.ofReal (gauss3Pair v (pa₁ v) q.1 q.2)) := fun v hv ↦ match v, hv with
    | 0, hv => absurd rfl (Finset.mem_erase.mp hv).1 | 1, _ => hPair_10 | 2, _ => hPair_20
  have hPair₂ : ∀ v ∈ Finset.univ.erase (0 : Fin 3), P.map (fun x ↦ (x v, x (pa₂ v))) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun q ↦ ENNReal.ofReal (gauss3Pair v (pa₂ v) q.1 q.2)) := fun v hv ↦ match v, hv with
    | 0, hv => absurd rfl (Finset.mem_erase.mp hv).1 | 1, _ => hPair_12 | 2, _ => hPair_20
  have hsq_of : ∀ {v : Fin 3} {w : ℝ≥0}, w ≠ 0 → P.map (Function.eval v) =
      volume.withDensity (fun a ↦ ENNReal.ofReal (gaussianPDFReal 0 w a)) →
      Integrable (fun x : Fin 3 → ℝ ↦ (x v) ^ 2) P := fun {v w} hw hM ↦
    (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (measurable_pi_apply v).aemeasurable).mp
      ((show P.map (Function.eval v) = gaussianReal 0 w by
        rw [hM, gaussianReal_of_var_ne_zero 0 hw]; rfl) ▸ (memLp_id_gaussianReal 2).integrable_sq)
  have hlog_g : ∀ {w : ℝ≥0} (_ : w ≠ 0) (f : (Fin 3 → ℝ) → ℝ), Integrable (fun x ↦ (f x) ^ 2) P →
      Integrable (fun x ↦ Real.log (gaussianPDFReal 0 w (f x))) P := fun {w} hw f hf2 ↦ by
    have hwpos : (0 : ℝ) < w := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
    rw [show (fun x ↦ Real.log (gaussianPDFReal 0 w (f x))) = fun x ↦
        Real.log ((√(2 * Real.pi * w))⁻¹) + (-(2 * (w : ℝ))⁻¹) * (f x) ^ 2 from funext fun x ↦ by
      simp only [gaussianPDFReal_def, sub_zero]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring]
    exact (integrable_const _).add (hf2.const_mul _)
  have hint_g10 := hlog_g one_ne_zero (fun x ↦ x 0) (hsq_of one_ne_zero (hMarg 0))
  have hint_g1d := hlog_g one_ne_zero (fun x ↦ x 1 - x 0)
    ((((hsq_of two_ne_zero (hMarg 1)).const_mul 2).add
      ((hsq_of one_ne_zero (hMarg 0)).const_mul 2)).mono'
      (((continuous_apply (1 : Fin 3)).sub (continuous_apply 0)).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (x 1 + x 0)]))
  have hint_g12 := hlog_g one_ne_zero (fun x ↦ x 2) (hsq_of one_ne_zero (hMarg 2))
  have hint_marg : ∀ v : Fin 3, Integrable (fun x ↦ Real.log (gauss3Marg v (x v))) P := fun v ↦
    match v with
    | 0 => hint_g10 | 1 => hlog_g two_ne_zero (fun x ↦ x 1) (hsq_of two_ne_zero (hMarg 1))
    | 2 => hint_g12
  have hint_p : Integrable (fun x ↦ Real.log (gauss3P x)) P :=
    (funext fun x ↦ by simp only [gauss3P]; rw [Real.log_mul (mul_pos (hg1_pos _) (hg1_pos _)).ne'
      (hg1_pos _).ne', Real.log_mul (hg1_pos _).ne' (hg1_pos _).ne'] :
      (fun x ↦ Real.log (gauss3P x)) = _) ▸ (hint_g10.add hint_g1d).add hint_g12
  have hint_pairAll : ∀ u v : Fin 3, Integrable (fun x ↦ Real.log (gauss3Pair u v (x u) (x v))) P :=
    fun u v ↦ by
      by_cases h : u = 1 ∧ v = 0
      · rcases h with ⟨rfl, rfl⟩
        exact (funext fun x ↦ by simp only [gauss3Pair, and_self, ↓reduceIte]; rw [Real.log_mul
          (hg1_pos _).ne' (hg1_pos _).ne'] :
          (fun x : Fin 3 → ℝ ↦ Real.log (gauss3Pair 1 0 (x 1) (x 0))) = _) ▸ hint_g10.add hint_g1d
      · exact (funext fun x ↦ by simp only [gauss3Pair, h, ↓reduceIte]; rw [Real.log_mul
          (hpMarg u _).ne' (hpMarg v _).ne'] : (fun x : Fin 3 → ℝ ↦
            Real.log (gauss3Pair u v (x u) (x v))) = _) ▸ (hint_marg u).add (hint_marg v)
  have hkl1_zero :
      klDiv P (treeMarkovMeasure (fun _ ↦ volume) gauss3Marg gauss3Pair 0 pa₁) = 0 := by
    refine klDiv_treeMarkovMeasure_self_eq_zero rfl (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [treeMarkovDensity_apply, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [pa₁, gauss3Pair, gauss3Marg, gauss3P, and_self, ↓reduceIte,
      (by decide : (2 : Fin 3) ≠ 1), false_and]; have h0 := (hg1_pos (x 0)).ne'; field_simp
  have hdec₁ := klDiv_treeMarkovMeasure_eq (ν := fun _ : Fin 3 ↦ (volume : Measure ℝ)) (P := P)
    (p := gauss3P) (pMarg := gauss3Marg) (pPair := gauss3Pair) rfl hMarg hp_meas hp_pos hmMarg
    hpMarg hint_p hint_marg hpa₁ hPair₁ (fun v _ ↦ hmPairAll v _) (fun v _ ↦ hpPairAll v _)
    (fun v _ ↦ hint_pairAll v _)
  have hdec₂ := klDiv_treeMarkovMeasure_eq (ν := fun _ : Fin 3 ↦ (volume : Measure ℝ)) (P := P)
    (p := gauss3P) (pMarg := gauss3Marg) (pPair := gauss3Pair) rfl hMarg hp_meas hp_pos hmMarg
    hpMarg hint_p hint_marg hpa₂ hPair₂ (fun v _ ↦ hmPairAll v _) (fun v _ ↦ hpPairAll v _)
    (fun v _ ↦ hint_pairAll v _)
  have hkl2_pos : 0 < klDiv P (treeMarkovMeasure (fun _ ↦ volume) gauss3Marg gauss3Pair 0 pa₂) := by
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    have : IsProbabilityMeasure (treeMarkovMeasure (fun _ ↦ volume) gauss3Marg gauss3Pair 0 pa₂) :=
      isProbabilityMeasure_treeMarkovMeasure hpa₂ hMarg hPair₂ hmMarg hpMarg
        (fun v _ ↦ hmPairAll v _) (fun v _ ↦ hpPairAll v _)
    have hq2_eq : ∀ x : Fin 3 → ℝ, treeMarkovDensity gauss3Marg gauss3Pair 0 pa₂ x =
        gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 2 (x 1) * gaussianPDFReal 0 1 (x 2) :=
      fun x ↦ by
        rw [treeMarkovDensity_apply, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
          Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp only [pa₂, gauss3Pair, gauss3Marg, (by decide : (2 : Fin 3) ≠ 0),
          (by decide : (2 : Fin 3) ≠ 1), and_false, false_and, ↓reduceIte]
        have h0 := (hg1_pos (x 0)).ne'; have h2 := (hg1_pos (x 2)).ne'; field_simp
    have hq2_enn : Measurable (fun x ↦ ENNReal.ofReal
        (treeMarkovDensity gauss3Marg gauss3Pair 0 pa₂ x)) :=
      ENNReal.measurable_ofReal.comp (measurable_treeMarkovDensity hmMarg fun v _ ↦ hmPairAll v _)
    have hae : ∀ᵐ x ∂μ₃, gauss3P x = treeMarkovDensity gauss3Marg gauss3Pair 0 pa₂ x := by
      filter_upwards [Measure.rnDeriv_withDensity μ₃ hp_enn,
        Measure.rnDeriv_withDensity μ₃ hq2_enn] with x hx1 hx2
      have h' := congrArg ENNReal.toReal (show ENNReal.ofReal (gauss3P x) =
          ENNReal.ofReal (treeMarkovDensity gauss3Marg gauss3Pair 0 pa₂ x) by
        rw [← hx1, ← hx2]; exact congrFun (congrArg (·.rnDeriv μ₃) (klDiv_eq_zero_iff.mp hzero)) x)
      rwa [ENNReal.toReal_ofReal (hp_pos x).le,
        ENNReal.toReal_ofReal (treeMarkovDensity_pos hpMarg (fun v _ ↦ hpPairAll v _) x).le] at h'
    have hcont_p : Continuous gauss3P := (((continuous_gaussianPDFReal_zero 1).comp
      (continuous_apply 0)).mul ((continuous_gaussianPDFReal_zero 1).comp
      ((continuous_apply 1).sub (continuous_apply 0)))).mul
      ((continuous_gaussianPDFReal_zero 1).comp (continuous_apply 2))
    have hne0 : gauss3P 0 ≠ treeMarkovDensity gauss3Marg gauss3Pair 0 pa₂ 0 := by
      rw [hq2_eq 0]; intro heq
      have hg0 := mul_left_cancel₀ (hg1_pos 0).ne'
        (mul_right_cancel₀ (hg1_pos 0).ne' (by simpa [gauss3P] using heq))
      simp only [gaussianPDFReal_def, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one, NNReal.coe_one, NNReal.coe_ofNat] at hg0
      have hsq0 := congrArg (· ^ 2) (inv_injective hg0)
      rw [Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)] at hsq0; linarith [Real.pi_pos]
    exact ((isOpen_ne_fun hcont_p
      ((funext hq2_eq).symm ▸ (((continuous_gaussianPDFReal_zero 1).comp (continuous_apply 0)).mul
        ((continuous_gaussianPDFReal_zero 2).comp (continuous_apply 1))).mul
        ((continuous_gaussianPDFReal_zero 1).comp (continuous_apply 2)))).measure_pos μ₃
      ⟨0, hne0⟩).ne' (ae_iff.mp hae)
  have hM_ne := (multiInfo_and_relDiffEntropy_bridge (ν := fun _ : Fin 3 ↦ (volume : Measure ℝ))
    (P := P) rfl hMarg hp_meas hp_pos hmMarg hpMarg hint_p hint_marg).1
  have hS1_eq : ∑ v ∈ Finset.univ.erase (0 : Fin 3),
      mutualInfoRV (Function.eval v) (Function.eval (pa₁ v)) P = multiInfo P := by
    simpa [hkl1_zero] using hdec₁.2.1
  exact ⟨P, hprob, gauss3P, gauss3Marg, gauss3Pair, pa₁, pa₂, hpa₁, hpa₂, rfl, hMarg, hPair₁,
    hPair₂, hkl1_zero, hkl2_pos, hdec₂.1,
    (ENNReal.lt_add_right (fun h ↦ hM_ne (by rw [← hdec₂.2.1, h, add_top]))
      hkl2_pos.ne').trans_eq (by rw [add_comm, hdec₂.2.1, ← hS1_eq])⟩

end GaussianWitness

end InformationTheory
