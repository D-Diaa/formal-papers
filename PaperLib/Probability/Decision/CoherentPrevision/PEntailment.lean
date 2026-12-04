module

public import PaperLib.Probability.Decision.CoherentPrevision.Conjunction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# p-Consistency, p-Entailment, and Conjunction Characterizations

This module develops Adams's and Gilio's probabilistic consistency (`p`-consistency) and
probabilistic entailment (`p`-entailment) for finite families of conditional events, together with
the Gilio–Sanfilippo characterization via conjunctions of conditional events:

1. **`p`-consistency**: `PaperLib.ProbabilityTheory.IsPConsistent`, subset monotonicity, singleton,
   pointwise, quasi-conjunction, and conjunction-book characterizations.
2. **`p`-entailment**: `PaperLib.ProbabilityTheory.PEntails`, premise monotonicity, tautology and
   quasi-conjunction criteria, the Adams–Gilio characterization, and singleton specialization.
3. **Conjunction characterizations**: pointwise dominance, conjunction absorption, and the exact
   equivalences `pEntails_iff_conjunction_eq` and `pEntails_iff_conjunction_le`.
4. **Concrete `Fin 4` witnesses**: nontrivial two-premise Modus Ponens (`fin4ModusPonensBook`) and
   a transitivity failure witness (`fin4TransitivityBook`).

## Main declarations

* `PaperLib.ProbabilityTheory.IsPConsistent`,
  `PaperLib.ProbabilityTheory.isPConsistent_iff_forall_exists`,
  `PaperLib.ProbabilityTheory.isPConsistent_iff_quasiConjunction`,
  `PaperLib.ProbabilityTheory.isPConsistent_iff_conjunctionBook_one`: `p`-consistency and its
  characterizations.
* `PaperLib.ProbabilityTheory.PEntails`, `PaperLib.ProbabilityTheory.PEntails.mono`,
  `PaperLib.ProbabilityTheory.pEntails_iff_condition_subset_or_exists_quasiConjunction`,
  `PaperLib.ProbabilityTheory.pEntails_singleton_iff`: `p`-entailment and the Adams–Gilio
  quasi-conjunction characterization.
* `PaperLib.ProbabilityTheory.conjunctionIndicator_le_of_pEntails`,
  `PaperLib.ProbabilityTheory.conjunctionIndicator_insert_eq_of_pEntails`,
  `PaperLib.ProbabilityTheory.pEntails_iff_conjunction_eq`,
  `PaperLib.ProbabilityTheory.pEntails_iff_conjunction_le`: conjunction characterizations of
  `p`-entailment.
* `PaperLib.ProbabilityTheory.pEntails_fin4ModusPonensBook`,
  `PaperLib.ProbabilityTheory.not_pEntails_fin4TransitivityBook`: concrete `Fin 4` witnesses.

## References

* A. Gilio and G. Sanfilippo, "Conditional Random Quantities and Compounds of Conditionals",
  *Studia Logica* (2013), doi:10.1007/s11225-013-9511-6.
* G. Coletti and R. Scozzafava, "Characterization of coherent conditional probabilities as a tool
  for their assessment and extension", *Internat. J. Uncertain. Fuzziness Knowledge-Based Systems*
  (1996), doi:10.1142/s021848859600007x.
* P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Springer, 1991,
  doi:10.1007/978-1-4899-3472-7.
* B. de Finetti, *Theory of Probability*, John Wiley & Sons, 2017,
  doi:10.1002/9781119286387.
-/

public section

open Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. p-Consistency of finite families of conditional events -/

section PConsistency

/-- A finite family `{e i | i ∈ F}` of conditional events is **`p`-consistent** if the constant-`1`
probability assessment `P(e i) = 1` for all `i ∈ F` is coherent. -/
@[expose] def IsPConsistent {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (F : Finset ι) : Prop :=
  IsCoherent (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPConsistent`. -/
theorem isPConsistent_def {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (F : Finset ι) :
    IsPConsistent e F =
      IsCoherent (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1) := rfl

/-- The empty family of conditional events is always `p`-consistent. -/
@[simp]
theorem isPConsistent_empty {Ω ι : Type*} (e : ι → ConditionalEvent Ω) :
    IsPConsistent e ∅ := fun _ ⟨⟨i, hi⟩, _⟩ ↦ False.elim (Finset.notMem_empty i hi)

/-- Any subfamily of a `p`-consistent finite family is `p`-consistent. -/
theorem IsPConsistent.subset {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F₁ F₂ : Finset ι}
    (h : IsPConsistent e F₂) (hsub : F₁ ⊆ F₂) : IsPConsistent e F₁ :=
  h.comp fun i : {i : ι // i ∈ F₁} ↦ ⟨i.1, hsub i.2⟩

/-- Pointwise realization characterization of `p`-consistency: `{e i | i ∈ F}` is `p`-consistent if
and only if every nonempty subset `S ⊆ F` admits a sample point in `⋃ i ∈ S, (e i).condition` at
which every active member of `S` holds. -/
theorem isPConsistent_iff_forall_exists {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) :
    IsPConsistent e F ↔
      ∀ (S : Finset ι), S.Nonempty → S ⊆ F →
        ∃ ω ∈ ⋃ i ∈ S, (e i).condition, ∀ i ∈ S, ω ∈ (e i).condition → ω ∈ (e i).event := by
  rw [isPConsistent_def, isCoherent_const_one_iff_forall_exists]
  constructor
  · intro h S hSne hSF
    let emb : {i : ι // i ∈ S} ↪ {i : ι // i ∈ F} :=
      ⟨fun i ↦ ⟨i.1, hSF i.2⟩, fun a b hab ↦ by cases a; cases b; simpa using hab⟩
    obtain ⟨ω, hω, hall⟩ := h (S.attach.map emb) (by
      obtain ⟨i, hi⟩ := hSne
      exact ⟨⟨i, hSF hi⟩, Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩⟩)
    refine ⟨ω, ?_, fun i hi hHi ↦
      hall ⟨i, hSF hi⟩ (Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) hHi⟩
    simp only [emb, mem_iUnion, Finset.mem_map, Finset.mem_attach, true_and, exists_prop] at hω ⊢
    rcases hω with ⟨_, ⟨⟨i, hi⟩, rfl⟩, hHi⟩; exact ⟨i, hi, hHi⟩
  · intro h J hJne
    let S : Finset ι := J.map ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨ω, hω, hall⟩ := h S (Finset.map_nonempty.mpr hJne)
      fun i hi ↦ by rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩; exact j.2
    refine ⟨ω, ?_, fun j hj hHj ↦ hall j.1 (Finset.mem_map.mpr ⟨j, hj, rfl⟩) hHj⟩
    simp only [S, mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk, exists_prop] at hω ⊢
    rcases hω with ⟨_, ⟨j, hj, rfl⟩, hHj⟩; exact ⟨j, hj, hHj⟩

/-- Quasi-conjunction characterization of `p`-consistency: `{e i | i ∈ F}` is `p`-consistent if and
only if for every nonempty `S ⊆ F`, the true part of `quasiConjunction (e '' ↑S)` is nonempty. -/
theorem isPConsistent_iff_quasiConjunction {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) :
    IsPConsistent e F ↔
      ∀ (S : Finset ι) (hS : S.Nonempty), S ⊆ F →
        let qc := ConditionalEvent.quasiConjunction (e '' ↑S) (hS.to_set.image e)
        (qc.event ∩ qc.condition).Nonempty := by
  rw [isPConsistent_iff_forall_exists]
  constructor
  · intro h S hSne hSF
    obtain ⟨ω, hω, hall⟩ := h S hSne hSF
    refine ⟨ω, (ConditionalEvent.mem_quasiConjunction_true_iff _ _ ω).mpr ⟨?_, ?_⟩⟩
    · simp only [mem_iUnion, exists_prop] at hω
      rcases hω with ⟨i, hi, hHi⟩; exact ⟨e i, Set.mem_image_of_mem e hi, hHi⟩
    · rintro _ ⟨i, hi, rfl⟩ hHi; exact hall i hi hHi
  · intro h S hSne hSF
    obtain ⟨ω, hω⟩ := h S hSne hSF
    rcases (ConditionalEvent.mem_quasiConjunction_true_iff _ _ ω).mp hω with
      ⟨⟨_, ⟨i, hi, rfl⟩, hHi⟩, hall⟩
    exact ⟨ω, Set.mem_biUnion hi hHi, fun j hj hHj ↦ hall (e j) (Set.mem_image_of_mem e hj) hHj⟩

/-- A singleton `{e i}` is `p`-consistent if and only if `(e i).event ∩ (e i).condition` is
nonempty. -/
theorem isPConsistent_singleton_iff {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (i : ι) :
    IsPConsistent e {i} ↔ ((e i).event ∩ (e i).condition).Nonempty := by
  rw [isPConsistent_iff_forall_exists]
  refine ⟨fun h ↦ ?_, fun ⟨ω, hEi, hHi⟩ S hSne hSsub ↦ ?_⟩
  · obtain ⟨ω, hω, hall⟩ := h {i} (Finset.singleton_nonempty i) Subset.rfl
    have hHi : ω ∈ (e i).condition := by simpa [mem_iUnion] using hω
    exact ⟨ω, hall i (Finset.mem_singleton_self i) hHi, hHi⟩
  · have hSeq : S = {i} := (Finset.subset_singleton_iff.mp hSsub).resolve_left hSne.ne_empty
    subst hSeq
    exact ⟨ω, Set.mem_biUnion (Finset.mem_singleton_self i) hHi,
      fun j hj _ ↦ by rwa [Finset.mem_singleton.mp hj]⟩

/-- Conjunction-book characterization of `p`-consistency: a nonempty finite family `{e i | i ∈ F}`
is `p`-consistent if and only if it admits a coherent conjunction book `x` on `F` with
`x F = 1`. -/
theorem isPConsistent_iff_conjunctionBook_one {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    {F : Finset ι} (hF : F.Nonempty) :
    IsPConsistent e F ↔ ∃ x : Finset ι → ℝ, IsCoherentConjunctionBook e F x ∧ x F = 1 := by
  constructor
  · intro hp
    obtain ⟨x, hx_sing, hx⟩ := IsCoherent.exists_conjunctionBook e F (x₀ := fun _ ↦ 1) hp
    exact ⟨x, hx, (hx.prevision_eq_one_iff hF Subset.rfl).mpr hx_sing⟩
  · rintro ⟨x, hx, hxF⟩
    have hsing : ∀ i ∈ F, x {i} = 1 := (hx.prevision_eq_one_iff hF Subset.rfl).mp hxF
    have hcoh := hx.coherent_singletons
    have heq :
        (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (x {i.1})) =
          fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1 := by
      funext i; rw [hsing i.1 i.2]
    rwa [heq] at hcoh

end PConsistency

/-! ### 2. p-Entailment and the Adams–Gilio characterization -/

section PEntailment

/-- A finite family `{e i | i ∈ F}` **`p`-entails** a conditional event `e'` if `{e i | i ∈ F}` is
`p`-consistent and every coherent assessment `(p, z)` on `{e i | i ∈ F} ∪ {e'}` with `p i = 1` for
all `i ∈ F` forces `z = 1`. -/
@[expose] def PEntails {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (F : Finset ι)
    (e' : ConditionalEvent Ω) : Prop :=
  IsPConsistent e F ∧
    ∀ (p : ι → ℝ) (z : ℝ),
      IsCoherent (Sum.elim
        (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (p i.1))
        (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z)) →
      (∀ i ∈ F, p i = 1) → z = 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.PEntails`. -/
theorem pEntails_def {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (F : Finset ι)
    (e' : ConditionalEvent Ω) :
    PEntails e F e' =
      (IsPConsistent e F ∧
        ∀ (p : ι → ℝ) (z : ℝ),
          IsCoherent (Sum.elim
            (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (p i.1))
            (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z)) →
          (∀ i ∈ F, p i = 1) → z = 1) := rfl

/-- Every `p`-entailing family is `p`-consistent. -/
theorem PEntails.isPConsistent {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F : Finset ι}
    {e' : ConditionalEvent Ω} (h : PEntails e F e') : IsPConsistent e F := h.1

/-- Under `p`-consistency of `F`, `PEntails e F e'` reduces to the constant-`1` assessment on `F`
forcing `z = 1` on `e'`. -/
theorem pEntails_iff_of_isPConsistent {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F : Finset ι}
    {e' : ConditionalEvent Ω} (hp : IsPConsistent e F) :
    PEntails e F e' ↔
      ∀ z : ℝ,
        IsCoherent (Sum.elim
          (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1)
          (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z)) →
        z = 1 := by
  refine ⟨fun h z hcoh ↦ h.2 (fun _ ↦ 1) z hcoh fun _ _ ↦ rfl,
    fun h ↦ ⟨hp, fun p z hcoh hp1 ↦ h z ?_⟩⟩
  have heq :
      Sum.elim (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (p i.1))
          (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z) =
        Sum.elim (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1)
          (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z) := by
    funext k; rcases k with i | ⟨⟩
    · simp [hp1 i.1 i.2]
    · rfl
  rwa [heq] at hcoh

/-- Monotonicity of `p`-entailment with respect to enlarging the premise set to a `p`-consistent
superset. -/
theorem PEntails.mono {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F₁ F₂ : Finset ι}
    {e' : ConditionalEvent Ω} (h : PEntails e F₁ e') (hsub : F₁ ⊆ F₂)
    (hp₂ : IsPConsistent e F₂) : PEntails e F₂ e' := by
  refine ⟨hp₂, fun p z hcoh hp1 ↦ ?_⟩
  let f : {i : ι // i ∈ F₁} ⊕ Unit → {i : ι // i ∈ F₂} ⊕ Unit :=
    Sum.map (fun i ↦ ⟨i.1, hsub i.2⟩) id
  have hcomp := hcoh.comp f
  have heq :
      (Sum.elim (fun i : {i : ι // i ∈ F₂} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (p i.1))
          (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z) ∘ f) =
        Sum.elim (fun i : {i : ι // i ∈ F₁} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (p i.1))
          (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z) := by
    funext k; rcases k with i | ⟨⟩ <;> rfl
  rw [heq] at hcomp; exact h.2 p z hcomp fun i hi ↦ hp1 i (hsub hi)

/-- Any `p`-consistent family `p`-entails every conditional event whose condition implies its
target event. -/
theorem pEntails_of_condition_subset {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F : Finset ι}
    {e' : ConditionalEvent Ω} (hp : IsPConsistent e F) (hsub : e'.condition ⊆ e'.event) :
    PEntails e F e' :=
  (pEntails_iff_of_isPConsistent hp).mpr fun _ hcoh ↦
    hcoh.prevision_eq_one_of_condition_subset (i := Sum.inr ()) rfl hsub

private lemma indicator_one_sub_one_le_zero {Ω : Type*} (c : ConditionalEvent Ω) (ω : Ω) :
    c.indicator 1 ω - 1 ≤ 0 :=
  sub_nonpos.mpr (c.indicator_mem_Icc ⟨zero_le_one, le_rfl⟩ ω).2

private lemma indicator_one_sub_one_eq_zero_of_imp {Ω : Type*} {c : ConditionalEvent Ω} {ω : Ω}
    (h : ω ∈ c.condition → ω ∈ c.event) : c.indicator 1 ω - 1 = 0 := by
  classical
  by_cases hH : ω ∈ c.condition
  · rw [c.indicator_of_mem_inter (h hH) hH, sub_self]
  · rw [c.indicator_of_notMem_condition hH, sub_self]

private lemma exists_false_of_qc_false {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S : Finset ι} {e' : ConditionalEvent Ω} (hSne : S.Nonempty)
    (hqc : (ConditionalEvent.quasiConjunction (e '' ↑S) (hSne.to_set.image e)).IsSubEvent e')
    {ω : Ω} (hE' : ω ∉ e'.event) (hH' : ω ∈ e'.condition) :
    ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
  rcases (ConditionalEvent.mem_quasiConjunction_false_iff _ _ ω).mp (hqc.2 ⟨hE', hH'⟩) with
    ⟨_, ⟨i, hiS, rfl⟩, hiE, hiH⟩
  exact ⟨i, hiS, hiH, hiE⟩

private lemma exists_false_of_qc_active {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S : Finset ι} {e' : ConditionalEvent Ω} (hSne : S.Nonempty)
    (hqc : (ConditionalEvent.quasiConjunction (e '' ↑S) (hSne.to_set.image e)).IsSubEvent e')
    {ω : Ω} (hωS : ω ∈ ⋃ i ∈ S, (e i).condition) (hH' : ω ∉ e'.condition) :
    ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
  by_contra hno; push Not at hno
  have htrue : ω ∈ (ConditionalEvent.quasiConjunction (e '' ↑S) (hSne.to_set.image e)).event ∩
      (ConditionalEvent.quasiConjunction (e '' ↑S) (hSne.to_set.image e)).condition := by
    rw [ConditionalEvent.mem_quasiConjunction_true_iff]
    refine ⟨?_, by rintro _ ⟨i, hiS, rfl⟩ hHi; exact hno i hiS hHi⟩
    simp only [mem_iUnion, exists_prop] at hωS
    rcases hωS with ⟨i, hiS, hHi⟩; exact ⟨e i, Set.mem_image_of_mem e hiS, hHi⟩
  exact hH' (hqc.1 htrue).2

/-- If a nonempty subfamily `S ⊆ F` of a `p`-consistent family `F` has quasi-conjunction included
in `e'` (in the Goodman–Nguyen sense), then `F` `p`-entails `e'`. -/
theorem pEntails_of_quasiConjunction_isSubEvent {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {e' : ConditionalEvent Ω} (hp : IsPConsistent e F)
    {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F)
    (hqc : (ConditionalEvent.quasiConjunction (e '' ↑S) (hSne.to_set.image e)).IsSubEvent e') :
    PEntails e F e' := by
  classical
  rw [pEntails_iff_of_isPConsistent hp]
  intro z hcoh
  have hz : z ∈ Set.Icc 0 1 := hcoh.prevision_mem_Icc_of_conditionalEvent (i := Sum.inr ()) rfl
  refine le_antisymm hz.2 ?_
  by_contra hlt; push Not at hlt
  let B : {i : ι // i ∈ F} ⊕ Unit → AssessedQuantity Ω :=
    Sum.elim (fun i ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1)
      (fun _ ↦ AssessedQuantity.ofConditionalEvent e' z)
  let K_S : Finset ({i : ι // i ∈ F} ⊕ Unit) := S.attach.image fun i ↦ Sum.inl ⟨i.1, hSF i.2⟩
  let s : {i : ι // i ∈ F} ⊕ Unit → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  have hinj : ∀ a ∈ S.attach, ∀ b ∈ S.attach,
      (Sum.inl ⟨a.1, hSF a.2⟩ : {i : ι // i ∈ F} ⊕ Unit) = Sum.inl ⟨b.1, hSF b.2⟩ → a = b :=
    fun a _ b _ hab ↦ by cases a; cases b; simpa using hab
  refine hcoh (insert (Sum.inr ()) K_S) (Finset.insert_nonempty _ _) s fun ω hω ↦ ?_
  have hsum :
      ∑ k ∈ insert (Sum.inr ()) K_S, s k * ((B k).quantity ω - (B k).prevision) =
        (e'.indicator z ω - z) + ∑ i ∈ S, (1 - (e i).indicator 1 ω) := by
    rw [Finset.sum_insert (by simp [K_S]), Finset.sum_image hinj]
    simp only [s, B, Sum.elim_inr, Sum.elim_inl, AssessedQuantity.ofConditionalEvent_quantity,
      AssessedQuantity.ofConditionalEvent_prevision, one_mul, neg_one_mul, neg_sub]
    rw [← Finset.sum_attach (f := fun i ↦ 1 - (e i).indicator 1 ω)]
  rw [hsum]
  have hnonneg : ∀ i ∈ S, (0 : ℝ) ≤ 1 - (e i).indicator 1 ω := fun i _ ↦ by
    linarith [indicator_one_sub_one_le_zero (e i) ω]
  have hge_of_false : ∀ i₀ ∈ S, ω ∈ (e i₀).condition → ω ∉ (e i₀).event →
      (1 : ℝ) ≤ ∑ i ∈ S, (1 - (e i).indicator 1 ω) := fun i₀ hi₀ hi₀H hi₀E ↦ by
    have hle := Finset.single_le_sum hnonneg hi₀
    rwa [(e i₀).indicator_of_notMem_event hi₀E hi₀H, sub_zero] at hle
  by_cases hH' : ω ∈ e'.condition
  · by_cases hE' : ω ∈ e'.event
    · rw [e'.indicator_of_mem_inter hE' hH']
      linarith [Finset.sum_nonneg hnonneg]
    · rcases exists_false_of_qc_false hSne hqc hE' hH' with ⟨i₀, hi₀S, hi₀H, hi₀E⟩
      rw [e'.indicator_of_notMem_event hE' hH']; linarith [hge_of_false i₀ hi₀S hi₀H hi₀E]
  · have hωS : ω ∈ ⋃ i ∈ S, (e i).condition := by
      simp only [K_S, mem_iUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
        true_and, exists_prop] at hω
      rcases hω with ⟨_, rfl | ⟨⟨i, hiS⟩, rfl⟩, hωk⟩
      · exact False.elim (hH' hωk)
      · exact Set.mem_biUnion hiS hωk
    rcases exists_false_of_qc_active hSne hqc hωS hH' with ⟨i₀, hi₀S, hi₀H, hi₀E⟩
    rw [e'.indicator_of_notMem_condition hH']; linarith [hge_of_false i₀ hi₀S hi₀H hi₀E]

/-- **Adams–Gilio characterization of `p`-entailment**: a finite family `{e i | i ∈ F}` `p`-entails
`e'` if and only if `F` is `p`-consistent and either `e'.condition ⊆ e'.event` or some nonempty
subfamily `S ⊆ F` has quasi-conjunction included in `e'`. Holds unconditionally for all finite `F`,
including `F = ∅`. -/
theorem pEntails_iff_condition_subset_or_exists_quasiConjunction {Ω ι : Type*}
    (e : ι → ConditionalEvent Ω) (F : Finset ι) (e' : ConditionalEvent Ω) :
    PEntails e F e' ↔
      IsPConsistent e F ∧
        (e'.condition ⊆ e'.event ∨
          ∃ (S : Finset ι) (hSne : S.Nonempty), S ⊆ F ∧
            (ConditionalEvent.quasiConjunction (e '' ↑S) (hSne.to_set.image e)).IsSubEvent e') := by
  classical
  refine ⟨fun hpe ↦ ⟨hpe.isPConsistent, ?_⟩, fun ⟨hp, h⟩ ↦ h.elim
    (pEntails_of_condition_subset hp)
    fun ⟨S, hSne, hSF, hqc⟩ ↦ pEntails_of_quasiConjunction_isSubEvent hp hSne hSF hqc⟩
  let B : {i : ι // i ∈ F} → AssessedQuantity Ω :=
    fun i ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1
  have hB : IsCoherent B := hpe.isPConsistent
  let X : Ω → ℝ := fun ω ↦ if ω ∈ e'.event then 1 else 0
  have hX : (Set.range X).Finite := ((Set.finite_singleton (0 : ℝ)).insert 1).subset fun _ ⟨ω, h⟩ ↦
    by rw [← h]; dsimp only [X]; split_ifs <;> simp
  have hlow_eq_one : lowerPrevision B X e'.condition = 1 := by
    have hcoh := (hB.coherent_extend_iff_mem_Icc e'.condition_nonempty hX
      (lowerPrevision B X e'.condition)).mpr
      ⟨le_rfl, hB.lowerPrevision_le_upperPrevision e'.condition_nonempty hX⟩
    have hof :
        AssessedQuantity.ofConditional X e'.condition e'.condition_nonempty hX
            (lowerPrevision B X e'.condition) =
          AssessedQuantity.ofConditionalEvent e' (lowerPrevision B X e'.condition) :=
      AssessedQuantity.ext (funext fun ω ↦ by
        simp only [AssessedQuantity.ofConditional_quantity,
          AssessedQuantity.ofConditionalEvent_quantity, ConditionalEvent.indicator_def, X]) rfl rfl
    rw [hof] at hcoh
    exact (pEntails_iff_of_isPConsistent hB).mp hpe _ hcoh
  have h0_lt : (0 : ℝ) < sSup (lowerSeparatingSet B X e'.condition) := by
    rw [← lowerPrevision_def, hlow_eq_one]; norm_num
  rw [lt_csSup_iff (hB.bddAbove_lowerSeparatingSet e'.condition_nonempty hX)
    (IsCoherent.lowerSeparatingSet_nonempty B e'.condition_nonempty hX)] at h0_lt
  rcases h0_lt with ⟨a, ha_mem, ha_pos⟩
  rcases mem_lowerSeparatingSet_iff.mp ha_mem with ⟨J, s, hJ_out, hJ_in⟩
  let S : Finset ι := (J.filter fun j ↦ s j < 0).image Subtype.val
  have hSF : S ⊆ F := fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact j.2
  by_cases hSne : S.Nonempty
  · right
    refine ⟨S, hSne, hSF, fun ω hω ↦ ?_, fun ω ⟨hωE', hωH'⟩ ↦ ?_⟩
    · rcases (ConditionalEvent.mem_quasiConjunction_true_iff _ _ ω).mp hω with
        ⟨⟨_, ⟨i₀, hi₀S, rfl⟩, hHi₀⟩, hall⟩
      have hsum_le : ∑ j ∈ J, s j * ((B j).quantity ω - (B j).prevision) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ by
          simp only [B, AssessedQuantity.ofConditionalEvent_quantity,
            AssessedQuantity.ofConditionalEvent_prevision]
          by_cases hsj : s j < 0
          · have hjS : j.1 ∈ S :=
              Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨hj, hsj⟩)
            rw [indicator_one_sub_one_eq_zero_of_imp fun hHj ↦
              hall (e j.1) (Set.mem_image_of_mem e hjS) hHj, mul_zero]
          · exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hsj)
              (indicator_one_sub_one_le_zero (e j.1) ω)
      have hωH' : ω ∈ e'.condition := by
        by_contra hnotH'
        rcases Finset.mem_image.mp hi₀S with ⟨j₀, hj₀_neg, rfl⟩
        linarith [hJ_out ω ⟨Set.mem_biUnion (Finset.mem_filter.mp hj₀_neg).1 hHi₀, hnotH'⟩]
      have hX_pos : 0 < X ω := by linarith [hJ_in ω hωH']
      exact ⟨by by_contra h; simp [X, h] at hX_pos, hωH'⟩
    · have hX0 : X ω = 0 := by have h : ω ∉ e'.event := hωE'; simp [X, h]
      have hex : ∃ j ∈ J, 0 < s j * ((B j).quantity ω - (B j).prevision) := by
        by_contra hno; push Not at hno; linarith [hJ_in ω hωH', Finset.sum_nonpos hno]
      rcases hex with ⟨j₀, hj₀J, hj₀_pos⟩
      simp only [B, AssessedQuantity.ofConditionalEvent_quantity,
        AssessedQuantity.ofConditionalEvent_prevision] at hj₀_pos
      have hj₀H : ω ∈ (e j₀.1).condition := by
        by_contra hnot
        rw [(e j₀.1).indicator_of_notMem_condition hnot, sub_self, mul_zero] at hj₀_pos
        exact lt_irrefl 0 hj₀_pos
      have hj₀E : ω ∉ (e j₀.1).event := fun hE ↦ by
        rw [(e j₀.1).indicator_of_mem_inter hE hj₀H, sub_self, mul_zero] at hj₀_pos
        exact lt_irrefl 0 hj₀_pos
      rw [(e j₀.1).indicator_of_notMem_event hj₀E hj₀H] at hj₀_pos
      have hj₀S : j₀.1 ∈ S :=
        Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨hj₀J, by linarith⟩)
      exact (ConditionalEvent.mem_quasiConjunction_false_iff _ _ ω).mpr
        ⟨e j₀.1, Set.mem_image_of_mem e hj₀S, hj₀E, hj₀H⟩
  · left
    intro ω hωH'
    have hsum_le : ∑ j ∈ J, s j * ((B j).quantity ω - (B j).prevision) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos
        (by by_contra hlt; push Not at hlt
            exact hSne ⟨j.1, Finset.mem_image_of_mem Subtype.val
              (Finset.mem_filter.mpr ⟨hj, hlt⟩)⟩)
        (indicator_one_sub_one_le_zero (e j.1) ω)
    have hX_pos : 0 < X ω := by linarith [hJ_in ω hωH']
    by_contra h; simp [X, h] at hX_pos

/-- Singleton specialization of `p`-entailment: a `p`-consistent singleton `{e i}` `p`-entails `e'`
if and only if either `e'.condition ⊆ e'.event` or `(e i).IsSubEvent e'`. -/
theorem pEntails_singleton_iff {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {i : ι}
    {e' : ConditionalEvent Ω} (hp : IsPConsistent e {i}) :
    PEntails e {i} e' ↔ e'.condition ⊆ e'.event ∨ (e i).IsSubEvent e' := by
  rw [pEntails_iff_condition_subset_or_exists_quasiConjunction]
  simp only [hp, true_and]
  refine or_congr Iff.rfl ⟨fun ⟨S, hSne, hSsub, hqc⟩ ↦ ?_, fun hsub ↦
    ⟨{i}, Finset.singleton_nonempty i, Subset.rfl, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩⟩
  · have hSeq : S = {i} := (Finset.subset_singleton_iff.mp hSsub).resolve_left hSne.ne_empty
    subst hSeq
    refine ⟨fun ω hω ↦ hqc.1 ((ConditionalEvent.mem_quasiConjunction_true_iff _ _ ω).mpr
      ⟨⟨e i, Set.mem_image_of_mem e (Finset.mem_singleton_self i), hω.2⟩, by
        rintro _ ⟨j, hj, rfl⟩ _; rw [Finset.mem_singleton.mp hj]; exact hω.1⟩),
      fun ω hω ↦ ?_⟩
    rcases exists_false_of_qc_false (Finset.singleton_nonempty i) hqc hω.1 hω.2 with
      ⟨j, hj, hH, hE⟩
    rw [Finset.mem_singleton.mp hj] at hH hE; exact ⟨hE, hH⟩
  · rcases (ConditionalEvent.mem_quasiConjunction_true_iff _ _ ω).mp hω with
      ⟨⟨_, ⟨j, hj, rfl⟩, hH⟩, hall⟩
    rw [Finset.mem_singleton.mp hj] at hH
    exact hsub.1 ⟨hall (e i) (Set.mem_image_of_mem e (Finset.mem_singleton_self i)) hH, hH⟩
  · have h1 := hsub.2 hω
    exact (ConditionalEvent.mem_quasiConjunction_false_iff _ _ ω).mpr
      ⟨e i, Set.mem_image_of_mem e (Finset.mem_singleton_self i), h1.1, h1.2⟩

end PEntailment

/-! ### 3. Conjunction characterization of p-entailment -/

section ConjunctionCharacterization

/-- If `F` is nonempty and `p`-entails `e'`, then for every coherent conjunction book `x` on `F`
jointly coherent with `ofConditionalEvent e' z`, we have `x F ≤ z` and pointwise dominance
`conjunctionIndicator e x F ω ≤ e'.indicator z ω` everywhere on `Ω`. -/
theorem conjunctionIndicator_le_of_pEntails {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {e' : ConditionalEvent Ω} {x : Finset ι → ℝ} {z : ℝ}
    (hF : F.Nonempty) (hpe : PEntails e F e')
    (hcoh : IsCoherent (Sum.elim
      (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F} ↦ conjunctionAssessed e x S.1 S.2.1)
      (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z))) :
    x F ≤ z ∧ ∀ ω, conjunctionIndicator e x F ω ≤ e'.indicator z ω := by
  classical
  have hx : IsCoherentConjunctionBook e F x := hcoh.comp Sum.inl
  have hz : z ∈ Set.Icc 0 1 := hcoh.prevision_mem_Icc_of_conditionalEvent (i := Sum.inr ()) rfl
  rcases (pEntails_iff_condition_subset_or_exists_quasiConjunction e F e').mp hpe with
    ⟨_, hsub | ⟨S, hSne, hSF, hqc⟩⟩
  · have hz1 : z = 1 := hcoh.prevision_eq_one_of_condition_subset (i := Sum.inr ()) rfl hsub
    subst hz1
    exact ⟨(hx.prevision_mem_Icc hF Subset.rfl).2, fun ω ↦ by
      rw [e'.indicator_of_condition_subset hsub ω]; exact (hx.indicator_mem_Icc hF Subset.rfl ω).2⟩
  · have hS_act : ∀ ω ∈ conjunctionActive e S ∪ e'.condition,
        conjunctionIndicator e x S ω ≤ e'.indicator z ω := fun ω hω ↦ by
      by_cases hH' : ω ∈ e'.condition
      · by_cases hE' : ω ∈ e'.event
        · rw [e'.indicator_of_mem_inter hE' hH']; exact (hx.indicator_mem_Icc hSne hSF ω).2
        · rw [conjunctionIndicator_of_exists_false (exists_false_of_qc_false hSne hqc hE' hH'),
            e'.indicator_of_notMem_event hE' hH']
      · rw [conjunctionIndicator_of_exists_false
            (exists_false_of_qc_active hSne hqc (hω.resolve_right hH') hH'),
          e'.indicator_of_notMem_condition hH']
        exact hz.1
    have hxS_le : x S ≤ z :=
      hcoh.prevision_le_prevision (i := Sum.inl ⟨S, hSne, hSF⟩) (j := Sum.inr ()) hS_act
    have hS_all : ∀ ω, conjunctionIndicator e x S ω ≤ e'.indicator z ω := fun ω ↦ by
      by_cases hω : ω ∈ conjunctionActive e S ∪ e'.condition
      · exact hS_act ω hω
      · simp only [mem_union, not_or] at hω
        rw [conjunctionIndicator_of_notMem_active hSne hω.1,
          e'.indicator_of_notMem_condition hω.2]
        exact hxS_le
    have hmono := hx.prevision_le_of_subset hSne hSF Subset.rfl
    exact ⟨hmono.1.trans hxS_le, fun ω ↦ (hmono.2 ω).trans (hS_all ω)⟩

private lemma insert_eq_card {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {e' : ConditionalEvent Ω} {x : Finset (Option ι) → ℝ}
    (hx : IsCoherentConjunctionBook (fun o ↦ Option.elim o e' e)
      ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) x)
    (P : Finset ι → Prop)
    (hP_sub : ∀ T, P T → T.Nonempty ∧ T ⊆ F)
    (hP_true : ∀ T, P T → ∀ ω, (∀ i ∈ T, ω ∈ (e i).condition → ω ∈ (e i).event) →
      ω ∈ e'.condition → ω ∈ e'.event)
    (hP_void : ∀ T, P T → ∀ ω, (∀ i ∈ T, ω ∈ (e i).condition → ω ∈ (e i).event) →
      ω ∉ e'.condition → ∀ V : Finset ι, (∀ i, i ∈ V ↔ i ∈ T ∧ ω ∉ (e i).condition) →
        (V.Nonempty → P V) ∧ (V = ∅ → x {none} = 1)) :
    ∀ k : ℕ, ∀ T : Finset ι, P T → T.card ≤ k →
      x ((T.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) =
        x (T.map ⟨some, Option.some_injective ι⟩) ∧
      ∀ ω,
        conjunctionIndicator (fun o ↦ Option.elim o e' e) x
          ((T.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) ω =
        conjunctionIndicator (fun o ↦ Option.elim o e' e) x
          (T.map ⟨some, Option.some_injective ι⟩) ω := by
  classical
  let eExt : Option ι → ConditionalEvent Ω := fun o ↦ Option.elim o e' e
  let F_ext : Finset (Option ι) := (F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hPT hcard
    obtain ⟨hTne, hTF⟩ := hP_sub T hPT
    let T_opt : Finset (Option ι) := T.map ⟨some, Option.some_injective ι⟩
    let T_ext : Finset (Option ι) := T_opt.cons none (by simp [T_opt])
    have hT_opt_ne : T_opt.Nonempty := Finset.map_nonempty.mpr hTne
    have hT_ext_ne : T_ext.Nonempty := ⟨none, Finset.mem_cons_self _ _⟩
    have hT_opt_sub : T_opt ⊆ F_ext := fun o ho ↦ by
      rcases Finset.mem_map.mp ho with ⟨i, hiT, rfl⟩
      exact Finset.mem_cons_of_mem (Finset.mem_map_of_mem _ (hTF hiT))
    have hT_ext_sub : T_ext ⊆ F_ext := Finset.cons_subset.mpr ⟨Finset.mem_cons_self _ _, hT_opt_sub⟩
    have hact : ∀ ω ∈ conjunctionActive eExt T_ext ∪ conjunctionActive eExt T_opt,
        conjunctionIndicator eExt x T_ext ω = conjunctionIndicator eExt x T_opt ω := fun ω hω ↦ by
      have hω_ext : ω ∈ conjunctionActive eExt T_ext :=
        hω.elim id fun h ↦ conjunctionActive_subset_of_subset (Finset.subset_cons _) h
      by_cases hfalse : ∃ o ∈ T_opt, ω ∈ (eExt o).condition ∧ ω ∉ (eExt o).event
      · rcases hfalse with ⟨o, ho, hoH, hoE⟩
        rw [conjunctionIndicator_of_exists_false ⟨o, Finset.mem_cons_of_mem ho, hoH, hoE⟩,
          conjunctionIndicator_of_exists_false ⟨o, ho, hoH, hoE⟩]
      · have hall_imp : ∀ i ∈ T, ω ∈ (e i).condition → ω ∈ (e i).event := fun i hiT hiH ↦ by
          by_contra hiE; exact hfalse ⟨some i, Finset.mem_map_of_mem _ hiT, hiH, hiE⟩
        have hnf_ext : ¬ ∃ o ∈ T_ext, ω ∈ (eExt o).condition ∧ ω ∉ (eExt o).event := by
          rintro ⟨o, ho, hoH, hoE⟩
          rcases Finset.mem_cons.mp ho with rfl | ho'
          · exact hoE (hP_true T hPT ω hall_imp hoH)
          · exact hfalse ⟨o, ho', hoH, hoE⟩
        let V : Finset ι := T.filter fun i ↦ ω ∉ (e i).condition
        let V_opt : Finset (Option ι) := V.map ⟨some, Option.some_injective ι⟩
        have hV_opt_iff : ∀ o, o ∈ V_opt ↔ o ∈ T_opt ∧ ω ∉ (eExt o).condition := fun o ↦ by
          rcases o with _ | i <;> simp [V_opt, T_opt, V, eExt]
        have hall_opt_of : ¬ V.Nonempty → ∀ o ∈ T_opt, ω ∈ (eExt o).event ∩ (eExt o).condition :=
          fun hVne o ho ↦ by
            rcases Finset.mem_map.mp ho with ⟨i, hiT, rfl⟩
            have hiH : ω ∈ (e i).condition := by
              by_contra hn; exact hVne ⟨i, Finset.mem_filter.mpr ⟨hiT, hn⟩⟩
            exact ⟨hall_imp i hiT hiH, hiH⟩
        by_cases hH' : ω ∈ e'.condition
        · have hV_ext_iff : ∀ o, o ∈ V_opt ↔ o ∈ T_ext ∧ ω ∉ (eExt o).condition := fun o ↦ by
            rcases o with _ | i <;> simp [V_opt, T_ext, T_opt, V, eExt, hH']
          by_cases hVne : V.Nonempty
          · rw [conjunctionIndicator_of_void hnf_ext (Finset.map_nonempty.mpr hVne) hV_ext_iff,
              conjunctionIndicator_of_void hfalse (Finset.map_nonempty.mpr hVne) hV_opt_iff]
          · rw [conjunctionIndicator_of_all_true (fun o ho ↦ by
                rcases Finset.mem_cons.mp ho with rfl | ho'
                · exact ⟨hP_true T hPT ω hall_imp hH', hH'⟩
                · exact hall_opt_of hVne o ho'),
              conjunctionIndicator_of_all_true (hall_opt_of hVne)]
        · let V_ext : Finset (Option ι) := V_opt.cons none (by simp [V_opt])
          have hV_ext_iff : ∀ o, o ∈ V_ext ↔ o ∈ T_ext ∧ ω ∉ (eExt o).condition := fun o ↦ by
            rcases o with _ | i <;> simp [V_ext, V_opt, T_ext, T_opt, V, eExt, hH']
          rw [conjunctionIndicator_of_void hnf_ext ⟨none, Finset.mem_cons_self _ _⟩ hV_ext_iff]
          obtain ⟨hPV, hVempty⟩ := hP_void T hPT ω hall_imp hH' V (fun _ ↦ Finset.mem_filter)
          by_cases hVne : V.Nonempty
          · rw [conjunctionIndicator_of_void hfalse (Finset.map_nonempty.mpr hVne) hV_opt_iff]
            have hV_ssub : V ⊂ T := by
              rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
              rcases mem_conjunctionActive_iff.mp hω_ext with ⟨o, ho, hoH⟩
              rcases Finset.mem_cons.mp ho with rfl | ho'
              · exact False.elim (hH' hoH)
              · rcases Finset.mem_map.mp ho' with ⟨i, hiT, rfl⟩
                exact ⟨i, hiT, fun hmem ↦ (Finset.mem_filter.mp hmem).2 hoH⟩
            exact (ih _ (lt_of_lt_of_le (Finset.card_lt_card hV_ssub) hcard) V (hPV hVne) le_rfl).1
          · have hV0 : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
            have hV_ext_eq : V_ext = {none} := by ext o; simp [V_ext, V_opt, hV0]
            change x V_ext = conjunctionIndicator eExt x T_opt ω
            rw [hV_ext_eq, hVempty hV0, conjunctionIndicator_of_all_true (hall_opt_of hVne)]
    have hprev : x T_ext = x T_opt :=
      hx.prevision_eq_prevision (i := ⟨T_ext, hT_ext_ne, hT_ext_sub⟩)
        (j := ⟨T_opt, hT_opt_ne, hT_opt_sub⟩) hact
    refine ⟨hprev, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ conjunctionActive eExt T_ext ∪ conjunctionActive eExt T_opt
    · exact hact ω hω
    · simp only [mem_union, not_or] at hω
      rw [conjunctionIndicator_of_notMem_active hT_ext_ne hω.1,
        conjunctionIndicator_of_notMem_active hT_opt_ne hω.2, hprev]

/-- If a nonempty finite family `F` `p`-entails `e'`, then in every coherent conjunction book `x`
on `F ∪ {e'}` (encoded via `Option ι`), adjoining `e'` to the conjunction of `F` leaves the
conjunction indicator unchanged everywhere on `Ω`. -/
theorem conjunctionIndicator_insert_eq_of_pEntails {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {e' : ConditionalEvent Ω} {x : Finset (Option ι) → ℝ}
    (hF : F.Nonempty) (hpe : PEntails e F e')
    (hx : IsCoherentConjunctionBook (fun o ↦ Option.elim o e' e)
      ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) x) :
    ∀ ω,
      conjunctionIndicator (fun o ↦ Option.elim o e' e) x
        ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) ω =
      conjunctionIndicator (fun o ↦ Option.elim o e' e) x
        (F.map ⟨some, Option.some_injective ι⟩) ω := by
  rcases (pEntails_iff_condition_subset_or_exists_quasiConjunction e F e').mp hpe with
    ⟨_, hsub | ⟨S, hSne, hSF, hqc⟩⟩
  · have hx_none : x {none} = 1 :=
      hx.prevision_eq_one_of_condition_subset
        (i := ⟨{none}, Finset.singleton_nonempty none,
          Finset.singleton_subset_iff.mpr (Finset.mem_cons_self _ _)⟩)
        (conjunctionAssessed_singleton (fun o ↦ Option.elim o e' e) x none) hsub
    exact (insert_eq_card hx (fun T ↦ T.Nonempty ∧ T ⊆ F) (fun _ h ↦ h)
      (fun _ _ _ _ hH' ↦ hsub hH')
      (fun T hPT _ _ _ V hV ↦
        ⟨fun hVne ↦ ⟨hVne, fun i hi ↦ hPT.2 ((hV i).mp hi).1⟩, fun _ ↦ hx_none⟩)
      F.card F ⟨hF, Subset.rfl⟩ le_rfl).2
  · refine (insert_eq_card hx (fun T ↦ S ⊆ T ∧ T ⊆ F)
      (fun _ h ↦ ⟨hSne.mono h.1, h.2⟩) ?_ ?_ F.card F ⟨hSF, Subset.rfl⟩ le_rfl).2
    · intro T hPT ω hall hH'
      by_contra hE'
      rcases exists_false_of_qc_false hSne hqc hE' hH' with ⟨i, hiS, hiH, hiE⟩
      exact hiE (hall i (hPT.1 hiS) hiH)
    · intro T hPT ω hall hH' V hV
      have hSV : S ⊆ V := fun i₀ hi₀S ↦ (hV i₀).mpr ⟨hPT.1 hi₀S, fun hi₀H ↦ by
        rcases exists_false_of_qc_active hSne hqc (Set.mem_biUnion hi₀S hi₀H) hH' with
          ⟨i, hiS, hiH, hiE⟩
        exact hiE (hall i (hPT.1 hiS) hiH)⟩
      exact ⟨fun _ ↦ ⟨hSV, fun i hi ↦ hPT.2 ((hV i).mp hi).1⟩,
        fun hV0 ↦ False.elim ((hSne.mono hSV).ne_empty hV0)⟩

private lemma exists_option_conjunctionBook_of_const_one {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {e' : ConditionalEvent Ω} {z : ℝ}
    (hF : F.Nonempty)
    (hcoh : IsCoherent (Sum.elim
      (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1)
      (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z))) :
    ∃ x : Finset (Option ι) → ℝ,
      x {none} = z ∧ x (F.map ⟨some, Option.some_injective ι⟩) = 1 ∧
      IsCoherentConjunctionBook (fun o ↦ Option.elim o e' e)
        ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) x := by
  let eExt : Option ι → ConditionalEvent Ω := fun o ↦ Option.elim o e' e
  let F_opt : Finset (Option ι) := F.map ⟨some, Option.some_injective ι⟩
  let F_ext : Finset (Option ι) := F_opt.cons none (by simp [F_opt])
  let x₀ : Option ι → ℝ := fun o ↦ Option.elim o z (fun _ ↦ 1)
  let g : {o : Option ι // o ∈ F_ext} → {i : ι // i ∈ F} ⊕ Unit
    | ⟨none, _⟩ => Sum.inr ()
    | ⟨some i, hi⟩ => Sum.inl ⟨i, by
        rcases Finset.mem_map.mp ((Finset.mem_cons.mp hi).resolve_left (Option.some_ne_none i)) with
          ⟨j, hj, hji⟩
        rwa [← Option.some_injective ι hji]⟩
  have hx₀_coh : IsCoherent (fun o : {o : Option ι // o ∈ F_ext} ↦
      AssessedQuantity.ofConditionalEvent (eExt o.1) (x₀ o.1)) := by
    have hcomp := hcoh.comp g
    have heq :
        (Sum.elim (fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) 1)
            (fun _ : Unit ↦ AssessedQuantity.ofConditionalEvent e' z) ∘ g) =
          fun o : {o : Option ι // o ∈ F_ext} ↦
            AssessedQuantity.ofConditionalEvent (eExt o.1) (x₀ o.1) := by
      funext ⟨o, _⟩; cases o <;> rfl
    rwa [heq] at hcomp
  obtain ⟨x, hx_sing, hx⟩ := IsCoherent.exists_conjunctionBook eExt F_ext hx₀_coh
  have hx_F_opt : x F_opt = 1 :=
    (hx.prevision_eq_one_iff (Finset.map_nonempty.mpr hF) (Finset.subset_cons _)).mpr fun o ho ↦ by
      rcases Finset.mem_map.mp ho with ⟨i, hi, rfl⟩
      exact hx_sing (some i) (Finset.mem_cons_of_mem (Finset.mem_map_of_mem _ hi))
  exact ⟨x, hx_sing none (Finset.mem_cons_self _ _), hx_F_opt, hx⟩

/-- **Conjunction absorption characterization of `p`-entailment** (Gilio–Sanfilippo): for a nonempty
`p`-consistent finite family `F`, `F` `p`-entails `e'` if and only if in every coherent conjunction
book on `F ∪ {e'}`, adjoining `e'` to `F` preserves the conjunction indicator pointwise. -/
theorem pEntails_iff_conjunction_eq {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F : Finset ι}
    {e' : ConditionalEvent Ω} (hF : F.Nonempty) (hp : IsPConsistent e F) :
    PEntails e F e' ↔
      ∀ x : Finset (Option ι) → ℝ,
        IsCoherentConjunctionBook (fun o ↦ Option.elim o e' e)
          ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) x →
        ∀ ω,
          conjunctionIndicator (fun o ↦ Option.elim o e' e) x
            ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) ω =
          conjunctionIndicator (fun o ↦ Option.elim o e' e) x
            (F.map ⟨some, Option.some_injective ι⟩) ω := by
  let F_opt : Finset (Option ι) := F.map ⟨some, Option.some_injective ι⟩
  let F_ext : Finset (Option ι) := F_opt.cons none (by simp [F_opt])
  refine ⟨fun hpe _ hx ↦ conjunctionIndicator_insert_eq_of_pEntails hF hpe hx, fun heq ↦ ?_⟩
  rw [pEntails_iff_of_isPConsistent hp]
  intro z hcoh
  obtain ⟨x, hx_none, hx_F_opt, hx⟩ := exists_option_conjunctionBook_of_const_one hF hcoh
  have hprev_eq : x F_ext = x F_opt :=
    hx.prevision_eq_prevision (i := ⟨F_ext, ⟨none, Finset.mem_cons_self _ _⟩, Subset.rfl⟩)
      (j := ⟨F_opt, Finset.map_nonempty.mpr hF, Finset.subset_cons _⟩) fun ω _ ↦ heq x hx ω
  have h1 := (hx.prevision_eq_one_iff ⟨none, Finset.mem_cons_self _ _⟩ Subset.rfl).mp
    (hprev_eq.trans hx_F_opt) none (Finset.mem_cons_self _ _)
  exact hx_none.symm.trans h1

/-- **Conjunction dominance characterization of `p`-entailment** (Gilio–Sanfilippo): for a nonempty
`p`-consistent finite family `F`, `F` `p`-entails `e'` if and only if in every coherent conjunction
book on `F ∪ {e'}`, the conjunction indicator of `F` is pointwise bounded above by the conditional
indicator of `e'`. -/
theorem pEntails_iff_conjunction_le {Ω ι : Type*} {e : ι → ConditionalEvent Ω} {F : Finset ι}
    {e' : ConditionalEvent Ω} (hF : F.Nonempty) (hp : IsPConsistent e F) :
    PEntails e F e' ↔
      ∀ x : Finset (Option ι) → ℝ,
        IsCoherentConjunctionBook (fun o ↦ Option.elim o e' e)
          ((F.map ⟨some, Option.some_injective ι⟩).cons none (by simp)) x →
        ∀ ω,
          conjunctionIndicator (fun o ↦ Option.elim o e' e) x
            (F.map ⟨some, Option.some_injective ι⟩) ω ≤
          e'.indicator (x {none}) ω := by
  let F_opt : Finset (Option ι) := F.map ⟨some, Option.some_injective ι⟩
  let F_ext : Finset (Option ι) := F_opt.cons none (by simp [F_opt])
  constructor
  · intro hpe x hx ω
    have heq := conjunctionIndicator_insert_eq_of_pEntails hF hpe hx ω
    have hle := (hx.prevision_le_of_subset (Finset.singleton_nonempty none)
      (Finset.singleton_subset_iff.mpr (Finset.mem_cons_self _ _)) Subset.rfl).2 ω
    rw [conjunctionIndicator_singleton] at hle
    exact heq.symm.le.trans hle
  · intro hle
    rw [pEntails_iff_of_isPConsistent hp]
    intro z hcoh
    obtain ⟨x, hx_none, hx_F_opt, hx⟩ := exists_option_conjunctionBook_of_const_one hF hcoh
    have hnone_sub : ({none} : Finset (Option ι)) ⊆ F_ext :=
      Finset.singleton_subset_iff.mpr (Finset.mem_cons_self _ _)
    have hx_le : x F_opt ≤ x {none} :=
      hx.prevision_le_prevision (i := ⟨F_opt, Finset.map_nonempty.mpr hF, Finset.subset_cons _⟩)
        (j := ⟨{none}, Finset.singleton_nonempty none, hnone_sub⟩) fun ω _ ↦ by
          simp only [conjunctionAssessed_quantity, conjunctionIndicator_singleton]; exact hle x hx ω
    have hmem := hx.prevision_mem_Icc (Finset.singleton_nonempty none) hnone_sub
    rw [hx_F_opt, hx_none] at hx_le; rw [hx_none] at hmem
    exact le_antisymm hmem.2 hx_le

end ConjunctionCharacterization

/-! ### 4. Concrete `Fin 4` witnesses: Modus Ponens and failure of transitivity -/

section Fin4Witnesses

/-- Two-premise Modus Ponens family on `Fin 4`: `e 0 = {0, 1} ∣ univ` (event `A`) and
`e 1 = {0, 2} ∣ {0, 1}` (conditional event `B ∣ A`). -/
def fin4ModusPonensBook : Fin 2 → ConditionalEvent (Fin 4)
  | 0 => ⟨{0, 1}, Set.univ, Set.univ_nonempty⟩
  | 1 => ⟨{0, 2}, {0, 1}, ⟨0, by simp⟩⟩

/-- Conclusion event `{0, 2} ∣ univ` (event `B`) for `fin4ModusPonensBook`. -/
def fin4ModusPonensConclusion : ConditionalEvent (Fin 4) := ⟨{0, 2}, Set.univ, Set.univ_nonempty⟩

/-- The Modus Ponens conclusion `fin4ModusPonensConclusion` is non-tautological. -/
theorem not_subset_fin4ModusPonensConclusion :
    ¬ (fin4ModusPonensConclusion.condition ⊆ fin4ModusPonensConclusion.event) := fun hsub ↦ by
  have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := hsub (Set.mem_univ (1 : Fin 4)); simp at h1

/-- The Modus Ponens premise pair `{A, B ∣ A}` on `Fin 4` is `p`-consistent (witnessed at `0`). -/
theorem isPConsistent_fin4ModusPonensBook :
    IsPConsistent fin4ModusPonensBook (Finset.univ : Finset (Fin 2)) :=
  (isPConsistent_iff_forall_exists _ _).mpr fun _ ⟨i₀, hi₀⟩ _ ↦
    ⟨0, Set.mem_biUnion hi₀ (by fin_cases i₀ <;> simp [fin4ModusPonensBook]),
      fun i _ _ ↦ by fin_cases i <;> simp [fin4ModusPonensBook]⟩

/-- Positive nontrivial two-premise `p`-entailment witness: `{A, B ∣ A}` `p`-entails `B` on
`Fin 4`. -/
theorem pEntails_fin4ModusPonensBook :
    PEntails fin4ModusPonensBook (Finset.univ : Finset (Fin 2)) fin4ModusPonensConclusion := by
  refine pEntails_of_quasiConjunction_isSubEvent isPConsistent_fin4ModusPonensBook
    ⟨0, Finset.mem_univ 0⟩ Subset.rfl ⟨fun ω hω ↦ ?_, fun ω ⟨hωB, _⟩ ↦ ?_⟩
  · rw [ConditionalEvent.mem_quasiConjunction_true_iff] at hω
    have h0 : ω ∈ ({0, 1} : Set (Fin 4)) :=
      hω.2 (fin4ModusPonensBook 0) (Set.mem_image_of_mem _ (Finset.mem_univ 0)) (Set.mem_univ ω)
    exact ⟨hω.2 (fin4ModusPonensBook 1) (Set.mem_image_of_mem _ (Finset.mem_univ 1)) h0,
      Set.mem_univ ω⟩
  · rw [ConditionalEvent.mem_quasiConjunction_false_iff]
    by_cases hA : ω ∈ ({0, 1} : Set (Fin 4))
    · exact ⟨fin4ModusPonensBook 1, Set.mem_image_of_mem _ (Finset.mem_univ 1), hωB, hA⟩
    · exact ⟨fin4ModusPonensBook 0, Set.mem_image_of_mem _ (Finset.mem_univ 0), hA, Set.mem_univ ω⟩

/-- The first Modus Ponens premise `{A}` alone does not `p`-entail `B`. -/
theorem not_pEntails_fin4ModusPonensBook_left :
    ¬ PEntails fin4ModusPonensBook {0} fin4ModusPonensConclusion := by
  rw [pEntails_singleton_iff (isPConsistent_fin4ModusPonensBook.subset (Finset.subset_univ _))]
  rintro (hsub | hsub)
  · exact not_subset_fin4ModusPonensConclusion hsub
  · simpa [fin4ModusPonensConclusion] using
      hsub.1 ⟨by simp [fin4ModusPonensBook], Set.mem_univ (1 : Fin 4)⟩

/-- The second Modus Ponens premise `{B ∣ A}` alone does not `p`-entail `B`. -/
theorem not_pEntails_fin4ModusPonensBook_right :
    ¬ PEntails fin4ModusPonensBook {1} fin4ModusPonensConclusion := by
  rw [pEntails_singleton_iff (isPConsistent_fin4ModusPonensBook.subset (Finset.subset_univ _))]
  rintro (hsub | hsub)
  · exact not_subset_fin4ModusPonensConclusion hsub
  · simpa [fin4ModusPonensBook] using
      hsub.2 ⟨by simp [fin4ModusPonensConclusion], Set.mem_univ (3 : Fin 4)⟩

/-- Transitivity counterexample premise family on `Fin 4`: with `A = {1, 2, 3}`, `B = {0, 1, 2}`,
and `C = {0, 2}`, `e 0 = B ∣ A` and `e 1 = C ∣ B`. -/
def fin4TransitivityBook : Fin 2 → ConditionalEvent (Fin 4)
  | 0 => ⟨{0, 1, 2}, {1, 2, 3}, ⟨1, by simp⟩⟩
  | 1 => ⟨{0, 2}, {0, 1, 2}, ⟨0, by simp⟩⟩

/-- Transitivity counterexample conclusion `C ∣ A = {0, 2} ∣ {1, 2, 3}` on `Fin 4`. -/
def fin4TransitivityConclusion : ConditionalEvent (Fin 4) := ⟨{0, 2}, {1, 2, 3}, ⟨1, by simp⟩⟩

/-- The transitivity counterexample pair `{B ∣ A, C ∣ B}` on `Fin 4` is `p`-consistent (witnessed
at `2 ∈ A ∩ B ∩ C`). -/
theorem isPConsistent_fin4TransitivityBook :
    IsPConsistent fin4TransitivityBook (Finset.univ : Finset (Fin 2)) :=
  (isPConsistent_iff_forall_exists _ _).mpr fun _ ⟨i₀, hi₀⟩ _ ↦
    ⟨2, Set.mem_biUnion hi₀ (by fin_cases i₀ <;> simp [fin4TransitivityBook]),
      fun i _ _ ↦ by fin_cases i <;> simp [fin4TransitivityBook]⟩

/-- Negative separation witness: `{B ∣ A, C ∣ B}` is `p`-consistent on `Fin 4`, yet does not
`p`-entail `C ∣ A`. -/
theorem not_pEntails_fin4TransitivityBook :
    ¬ PEntails fin4TransitivityBook (Finset.univ : Finset (Fin 2)) fin4TransitivityConclusion := by
  rw [pEntails_iff_condition_subset_or_exists_quasiConjunction]
  rintro ⟨_, hsub | ⟨S, hSne, _, hqc⟩⟩
  · have h1 : (1 : Fin 4) ∈ fin4TransitivityConclusion.event :=
      hsub (by simp [fin4TransitivityConclusion])
    simp [fin4TransitivityConclusion] at h1
  · by_cases h1S : (1 : Fin 2) ∈ S
    · have h0 := hqc.1 ((ConditionalEvent.mem_quasiConjunction_true_iff _ _ (0 : Fin 4)).mpr
        ⟨⟨fin4TransitivityBook 1, Set.mem_image_of_mem _ h1S, by simp [fin4TransitivityBook]⟩, by
          rintro _ ⟨i, _, rfl⟩ hiH; fin_cases i
          · simp [fin4TransitivityBook] at hiH
          · simp [fin4TransitivityBook]⟩)
      simp [fin4TransitivityConclusion] at h0
    · have h0S : (0 : Fin 2) ∈ S := by
        obtain ⟨i, hi⟩ := hSne
        fin_cases i
        · exact hi
        · exact False.elim (h1S hi)
      have h1 := hqc.1 ((ConditionalEvent.mem_quasiConjunction_true_iff _ _ (1 : Fin 4)).mpr
        ⟨⟨fin4TransitivityBook 0, Set.mem_image_of_mem _ h0S, by simp [fin4TransitivityBook]⟩, by
          rintro _ ⟨i, hiS, rfl⟩ _; fin_cases i
          · simp [fin4TransitivityBook]
          · exact False.elim (h1S hiS)⟩)
      simp [fin4TransitivityConclusion] at h1

end Fin4Witnesses

end PaperLib.ProbabilityTheory
