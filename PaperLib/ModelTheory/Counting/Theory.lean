module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import TauCeti.ModelTheory.Counting.EquivalenceRelation
public import TauCeti.ModelTheory.Counting.Vaught
public import TauCeti.ModelTheory.Infinitary.Theory
public import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import TauCeti.ModelTheory.Counting.BoundedRank
import TauCeti.ModelTheory.Counting.PureSet

/-!
# Infinitary Theories and First-Order Isomorphism Spectra

This module extends configuration model loci and tiered countable model counting to arbitrary
$\mathcal{L}_{\omega_1\omega}$ theories (`FirstOrder.Language.Theoryω`), proves enumeration-free
agreement with coded countable conjunctions, and connects infinitary theory counts to first-order
fixed-carrier model classes (`FirstOrder.Language.Theory.CarrierModelClasses`) and cardinal
isomorphism spectra $I(T, \kappa)$ (`FirstOrder.Language.Theory.isomorphismSpectrum`).

## Main declarations

- `modelsOfTheoryω`, `isoSetoidOnTheoryω`, `CountableTheoryωModelClasses`,
  `countableTheoryωModelCount`, `theoryωClassOf`, `HasPerfectlyManyCountableTheoryωModels`,
  `HasTheoryωVaughtDichotomy`, `HasTheoryωVaughtCount`: model loci, restricted isomorphism setoids,
  countable model classes across `ℕ` and `Fin n`, cardinal counts, universe-polymorphic classes,
  and Vaught dichotomies for $\mathcal{L}_{\omega_1\omega}$ theories.
- `countableTheoryωModelCount_anti`, `countableTheoryωModelCount_le_continuum`,
  `LEquiv.countableTheoryωModelClassesEquiv`, `countableTheoryωModelClassesEquivConjunction`,
  `morley_countableTheoryωModelCount_le_aleph_one_or_hasPerfectlyMany`,
  `hasTheoryωVaughtDichotomy_of_scottHeight_le`: lattice identities, antitonicity, language
  transport, conjunction reduction, Morley's dichotomy, bounded-rank Vaught, and witnesses.
- `Theory.carrierModelClassesEquivIsoSetoidOnTheoryω`,
  `Theory.isomorphismSpectrum_aleph0_eq_lift_mk_quotient`,
  `Theory.lift_countableTheoryωModelCount_image_toOmega`,
  `Cardinal.categorical_aleph0_iff_mk_quotient_le_one`,
  `Theory.IsComplete.mk_quotient_isoSetoidOnTheoryω_fin_le_one`,
  `Theory.isomorphismSpectrum_aleph0_le_aleph_one_or_eq_continuum_of_isRelational`: bridge to
  first-order fixed-carrier classes, spectra, categoricity, completeness, and Morley's dichotomy.
-/

@[expose] public section

universe u v u' v' w w'

open Cardinal FirstOrder FirstOrder.Language Ordinal Set

/-- A structure `M` models an indexed union of $\mathcal{L}_{\omega_1\omega}$ theories iff it
models each component theory `Ts i`. -/
@[simp, grind =]
theorem FirstOrder.Language.Theoryω.model_iUnion_iff {L : Language.{u, v}} {ι : Sort*}
    {Ts : ι → L.Theoryω} {M : Type w} [L.Structure M] :
    Theoryω.Model (⋃ i, Ts i) M ↔ ∀ i, (Ts i).Model M := by
  simp only [Theoryω.model_iff, mem_iUnion, forall_exists_index]
  exact ⟨fun h i φ hφ ↦ h φ i hφ, fun h φ i hφ ↦ h i φ hφ⟩

/-- Transporting a relational $\mathcal{L}$-structure along `e : M ≃ V` preserves and reflects
satisfaction of every $\mathcal{L}_{\omega_1\omega}$ theory. -/
theorem Equiv.model_encodeVia {L : Language.{u, v}} [L.IsRelational] {M : Type w} {V : Type w'}
    [L.Structure M] (e : M ≃ V) (T : L.Theoryω) :
    @Theoryω.Model L T V (e.encodeVia (L := L)).toStructure ↔ T.Model M := by
  simp only [Theoryω.model_iff, e.realize_encodeVia]

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational]

/-- The **model locus** $\mathrm{Mod}_V(T)$ of an $\mathcal{L}_{\omega_1\omega}$ theory $T$ on $V$:
the configurations on $V$ whose decoded $\mathcal{L}$-structure models $T$. -/
def modelsOfTheoryω (V : Type w) (T : L.Theoryω) : Set (RelationalConfiguration L V) :=
  {c | @Theoryω.Model L T V c.toStructure}

/-- Explicit set-builder definition of `modelsOfTheoryω`. -/
theorem modelsOfTheoryω_def (V : Type w) (T : L.Theoryω) :
    modelsOfTheoryω V T = {c | @Theoryω.Model L T V c.toStructure} := rfl

/-- Membership characterization for `modelsOfTheoryω V T`. -/
@[simp, grind =]
theorem mem_modelsOfTheoryω {V : Type w} {T : L.Theoryω} {c : RelationalConfiguration L V} :
    c ∈ modelsOfTheoryω V T ↔ @Theoryω.Model L T V c.toStructure := Iff.rfl

/-- Every theory model locus `modelsOfTheoryω V T` is closed under isomorphism on `V`. -/
theorem isomorphismInvariant_modelsOfTheoryω (V : Type w) (T : L.Theoryω) :
    IsomorphismInvariant (modelsOfTheoryω V T) :=
  isomorphismInvariant_iff.2 fun c d hcd hc ↦ by
    obtain ⟨f⟩ := isoSetoid_apply.1 hcd
    exact (@StrongHomClass.theoryω_model_iff L V V c.toStructure d.toStructure _ _ _ f T).1 hc

/-- The empty theory has full configuration space as its model locus on every carrier `V`. -/
@[simp, grind =]
theorem modelsOfTheoryω_empty (V : Type w) : modelsOfTheoryω V (∅ : L.Theoryω) = Set.univ := by
  ext c; simp only [mem_modelsOfTheoryω, @Theoryω.model_empty L V c.toStructure, mem_univ]

/-- The model locus of `{φ}` on `V` coincides with `modelsOf φ`. -/
@[simp, grind =]
theorem modelsOfTheoryω_singleton (V : Type w) (φ : L.Sentenceω) :
    modelsOfTheoryω V ({φ} : L.Theoryω) = modelsOf (V := V) φ := by
  ext c; simp only [mem_modelsOfTheoryω, @Theoryω.model_singleton_iff L V c.toStructure φ,
    mem_modelsOf]

/-- Adjoining `φ` to `T` intersects the model locus on `V` with `modelsOf φ`. -/
@[simp, grind =]
theorem modelsOfTheoryω_insert (V : Type w) (φ : L.Sentenceω) (T : L.Theoryω) :
    modelsOfTheoryω V (insert φ T) = modelsOf (V := V) φ ∩ modelsOfTheoryω V T := by
  ext c; simp only [mem_modelsOfTheoryω, @Theoryω.model_insert_iff L T V c.toStructure φ,
    mem_inter_iff, mem_modelsOf]

/-- The model locus of a binary union of theories is the intersection of their model loci. -/
@[simp, grind =]
theorem modelsOfTheoryω_union (V : Type w) (T₁ T₂ : L.Theoryω) :
    modelsOfTheoryω V (T₁ ∪ T₂) = modelsOfTheoryω V T₁ ∩ modelsOfTheoryω V T₂ := by
  ext c; simp only [mem_modelsOfTheoryω, @Theoryω.model_union_iff L T₁ T₂ V c.toStructure,
    mem_inter_iff]

/-- The model locus of an indexed union of theories is the indexed intersection of their loci. -/
@[simp, grind =]
theorem modelsOfTheoryω_iUnion {ι : Sort*} (V : Type w) (Ts : ι → L.Theoryω) :
    modelsOfTheoryω V (⋃ i, Ts i) = ⋂ i, modelsOfTheoryω V (Ts i) := by
  ext c; simp only [mem_modelsOfTheoryω, @Theoryω.model_iUnion_iff L ι Ts V c.toStructure,
    mem_iInter]

/-- Theory inclusion reverses inclusion of model loci on every carrier `V`. -/
theorem modelsOfTheoryω_anti (V : Type w) {T₁ T₂ : L.Theoryω} (h : T₁ ⊆ T₂) :
    modelsOfTheoryω V T₂ ⊆ modelsOfTheoryω V T₁ :=
  fun c hc ↦ @Theoryω.Model.mono L T₁ T₂ V c.toStructure hc h

/-- On every carrier `V`, `modelsOf (T.conjunction hT)` coincides with `modelsOfTheoryω V T`. -/
@[simp, grind =]
theorem modelsOf_conjunction (V : Type w) {T : L.Theoryω} (hT : T.Countable) :
    modelsOf (V := V) (T.conjunction hT) = modelsOfTheoryω V T := by
  ext c; simp only [mem_modelsOf, mem_modelsOfTheoryω,
    @Theoryω.realize_conjunction_iff L T V c.toStructure hT]

private lemma measurableSet_modelsOfTheoryω {V : Type w} [Countable V] {T : L.Theoryω}
    (hT : T.Countable) : MeasurableSet (modelsOfTheoryω V T) := by
  rw [← modelsOf_conjunction V hT]; exact measurableSet_modelsOf (T.conjunction hT)

/-- The model locus of `BoundedFormula.toOmega '' T` consists of the configurations whose decoded
structures model the first-order theory `T`. -/
@[simp, grind =]
theorem modelsOfTheoryω_image_toOmega (V : Type w) (T : L.Theory) :
    modelsOfTheoryω V (BoundedFormula.toOmega '' T) = {c | @Theory.Model L V c.toStructure T} := by
  ext c; simp only [mem_modelsOfTheoryω, @Theoryω.model_image_toOmega_iff L V c.toStructure T,
    mem_ofPred_eq]

/-- Isomorphism of decoded $\mathcal{L}$-structures restricted to `modelsOfTheoryω V T`. -/
abbrev isoSetoidOnTheoryω (V : Type w) (T : L.Theoryω) : Setoid (modelsOfTheoryω V T) :=
  (isoSetoid L V).comap Subtype.val

/-- Two models in `modelsOfTheoryω V T` are related by `isoSetoidOnTheoryω V T` iff their
underlying configurations are isomorphic. -/
@[simp, grind =]
theorem isoSetoidOnTheoryω_apply {V : Type w} {T : L.Theoryω} {c d : modelsOfTheoryω V T} :
    isoSetoidOnTheoryω V T c d ↔ isoSetoid L V c d := Iff.rfl

private lemma mk_quotient_isoSetoidOnTheoryω_anti (V : Type w) {T₁ T₂ : L.Theoryω} (h : T₁ ⊆ T₂) :
    #(Quotient (isoSetoidOnTheoryω V T₂)) ≤ #(Quotient (isoSetoidOnTheoryω V T₁)) := by
  refine mk_le_of_injective
    (f := Quotient.map (inclusion (modelsOfTheoryω_anti V h)) fun _ _ hcd ↦ hcd) ?_
  intro p q; induction p, q using Quotient.inductionOn₂ with
  | h c d => exact fun hcd ↦ Quotient.sound (Quotient.exact (s := isoSetoidOnTheoryω V T₁) hcd)

private lemma mk_quotient_isoSetoidOnTheoryω_le_continuum [∀ n, Countable (L.Relations n)]
    (V : Type w) [Countable V] (T : L.Theoryω) : #(Quotient (isoSetoidOnTheoryω V T)) ≤ 𝔠 :=
  mk_quotient_le.trans ((mk_subtype_le _).trans (mk_le_continuum L V))

end TauCeti.RelationalConfiguration

namespace TauCeti

open RelationalConfiguration

section TheoryωModelCounting

variable {L : Language.{u, v}} [L.IsRelational]

/-- The **countable model class space** $\mathcal{M}_{\le \aleph_0}(T)$ of an
$\mathcal{L}_{\omega_1\omega}$ theory $T$ across `ℕ` and all finite carriers `Fin n`. -/
abbrev CountableTheoryωModelClasses (T : L.Theoryω) : Type v :=
  Quotient (isoSetoidOnTheoryω ℕ T) ⊕ Σ n : ℕ, Quotient (isoSetoidOnTheoryω (Fin n) T)

/-- The **countable model count** $I_{\le \aleph_0}(T)$ of `T : L.Theoryω` up to isomorphism. -/
noncomputable def countableTheoryωModelCount (T : L.Theoryω) : Cardinal.{v} :=
  #(CountableTheoryωModelClasses T)

/-- Explicit definition of `countableTheoryωModelCount` as `#(CountableTheoryωModelClasses T)`. -/
theorem countableTheoryωModelCount_def (T : L.Theoryω) :
    countableTheoryωModelCount T = #(CountableTheoryωModelClasses T) := rfl

/-- Decomposition of `countableTheoryωModelCount T` across `ℕ` and all finite carriers `Fin n`. -/
theorem countableTheoryωModelCount_eq_add_sum (T : L.Theoryω) :
    countableTheoryωModelCount T = #(Quotient (isoSetoidOnTheoryω ℕ T)) +
      Cardinal.sum fun n ↦ #(Quotient (isoSetoidOnTheoryω (Fin n) T)) := by
  rw [countableTheoryωModelCount_def, mk_sum, mk_sigma, Cardinal.lift_id, Cardinal.lift_id]

private lemma mk_quotient_isoSetoidOnTheoryω_nat_le (T : L.Theoryω) :
    #(Quotient (isoSetoidOnTheoryω ℕ T)) ≤ countableTheoryωModelCount T :=
  mk_le_of_injective Sum.inl_injective

private lemma mk_quotient_isoSetoidOnTheoryω_fin_le (T : L.Theoryω) (n : ℕ) :
    #(Quotient (isoSetoidOnTheoryω (Fin n) T)) ≤ countableTheoryωModelCount T :=
  mk_le_of_injective (f := fun q ↦ .inr ⟨n, q⟩) (Sum.inr_injective.comp sigma_mk_injective)

private lemma countableTheoryωModelCount_le_add_aleph0_mul {T : L.Theoryω} {a b : Cardinal.{v}}
    (ha : #(Quotient (isoSetoidOnTheoryω ℕ T)) ≤ a)
    (hb : ∀ n, #(Quotient (isoSetoidOnTheoryω (Fin n) T)) ≤ b) :
    countableTheoryωModelCount T ≤ a + ℵ₀ * b := by
  rw [countableTheoryωModelCount_eq_add_sum]
  refine add_le_add ha ((sum_le_sum _ _ hb).trans_eq ?_)
  simp only [sum_const, mk_nat, lift_aleph0, Cardinal.lift_uzero]

/-- Antitonicity of `countableTheoryωModelCount` under theory inclusion `T₁ ⊆ T₂`. -/
theorem countableTheoryωModelCount_anti {T₁ T₂ : L.Theoryω} (h : T₁ ⊆ T₂) :
    countableTheoryωModelCount T₂ ≤ countableTheoryωModelCount T₁ := by
  rw [countableTheoryωModelCount_eq_add_sum, countableTheoryωModelCount_eq_add_sum]
  exact add_le_add (mk_quotient_isoSetoidOnTheoryω_anti ℕ h)
    (sum_le_sum _ _ fun n ↦ mk_quotient_isoSetoidOnTheoryω_anti (Fin n) h)

/-- Universal continuum upper bound: over countably many relation symbols of each arity, every (not
necessarily countable) `T : L.Theoryω` satisfies `countableTheoryωModelCount T ≤ 𝔠`. -/
theorem countableTheoryωModelCount_le_continuum [∀ n, Countable (L.Relations n)] (T : L.Theoryω) :
    countableTheoryωModelCount T ≤ 𝔠 :=
  (countableTheoryωModelCount_le_add_aleph0_mul
    (mk_quotient_isoSetoidOnTheoryω_le_continuum ℕ T)
    fun n ↦ mk_quotient_isoSetoidOnTheoryω_le_continuum (Fin n) T).trans_eq
      (by rw [aleph0_mul_continuum, continuum_add_self])



/-- Canonical isomorphism class $[\mathbf{M}]_T \in \mathcal{M}_{\le \aleph_0}(T)$ of a countable
model `M` of `T` in an arbitrary universe `w`. -/
noncomputable def theoryωClassOf (T : L.Theoryω) {M : Type w} [L.Structure M] [Countable M]
    (hM : T.Model M) : CountableTheoryωModelClasses T := by
  classical
  exact if h : Finite M then
    .inr ⟨Nat.card M, ⟦⟨(Finite.equivFin M).encodeVia,
      mem_modelsOfTheoryω.2 <| ((Finite.equivFin M).model_encodeVia T).2 hM⟩⟧⟩
  else
    have : Infinite M := not_finite_iff_infinite.1 h
    .inl ⟦⟨(nonempty_equiv_of_countable.some : M ≃ ℕ).encodeVia,
      mem_modelsOfTheoryω.2 <| (Equiv.model_encodeVia _ T).2 hM⟩⟧

/-- Class of a countably infinite model of `T` encoded along `e : M ≃ ℕ`. -/
theorem theoryωClassOf_eq_inl {T : L.Theoryω} {M : Type w} [L.Structure M] [Countable M]
    (hM : T.Model M) (e : M ≃ ℕ) : theoryωClassOf T hM =
      .inl ⟦⟨e.encodeVia, mem_modelsOfTheoryω.2 <| (e.model_encodeVia T).2 hM⟩⟧ := by
  have : Infinite M := Infinite.of_injective e.symm e.symm.injective
  rw [theoryωClassOf]; split_ifs with h
  · exact (not_finite M).elim
  · exact congrArg Sum.inl <| Quotient.sound <|
      (Equiv.isoSetoid_encodeVia_iff _ e).2 ⟨Language.Equiv.refl L M⟩

/-- Class of an `n`-element model of `T` encoded along `e : M ≃ Fin n`. -/
theorem theoryωClassOf_eq_inr {T : L.Theoryω} {M : Type w} [L.Structure M] [Countable M] {n : ℕ}
    (hM : T.Model M) (e : M ≃ Fin n) : theoryωClassOf T hM =
      .inr ⟨n, ⟦⟨e.encodeVia, mem_modelsOfTheoryω.2 <| (e.model_encodeVia T).2 hM⟩⟧⟩ := by
  have : Finite M := .of_equiv _ e.symm
  obtain rfl : Nat.card M = n := (Nat.card_congr e).trans (Nat.card_fin n)
  rw [theoryωClassOf]; split_ifs
  exact congrArg Sum.inr <| congrArg (Sigma.mk _) <| Quotient.sound <|
    (Equiv.isoSetoid_encodeVia_iff _ e).2 ⟨Language.Equiv.refl L M⟩

/-- `theoryωClassOf` of the decoded structure of a configuration `c` on `ℕ` is `.inl ⟦c⟧`. -/
@[simp]
theorem theoryωClassOf_toStructure_nat {T : L.Theoryω} (c : modelsOfTheoryω ℕ T) :
    @theoryωClassOf L _ T ℕ c.1.toStructure _ (mem_modelsOfTheoryω.1 c.2) = .inl ⟦c⟧ := by
  let _ := c.1.toStructure; rw [theoryωClassOf_eq_inl _ (Equiv.refl ℕ)]; congr; simp

/-- `theoryωClassOf` of the decoded structure of a configuration `c` on `Fin n` is
`.inr ⟨n, ⟦c⟧⟩`. -/
@[simp]
theorem theoryωClassOf_toStructure_fin {T : L.Theoryω} {n : ℕ} (c : modelsOfTheoryω (Fin n) T) :
    @theoryωClassOf L _ T (Fin n) c.1.toStructure _ (mem_modelsOfTheoryω.1 c.2) =
      .inr ⟨n, ⟦c⟧⟩ := by
  let _ := c.1.toStructure; rw [theoryωClassOf_eq_inr _ (Equiv.refl (Fin n))]; congr; simp

/-- Isomorphic countable models of `T` in independent universes `w` and `w'` have equal classes. -/
theorem theoryωClassOf_congr {T : L.Theoryω} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (g : M ≃[L] N) (hM : T.Model M) (hN : T.Model N) :
    theoryωClassOf T hM = theoryωClassOf T hN := by
  rcases finite_or_infinite M with hfin | hinf
  · let e := Finite.equivFin M
    rw [theoryωClassOf_eq_inr hM e, theoryωClassOf_eq_inr hN (g.symm.toEquiv.trans e)]
    exact congrArg Sum.inr <| congrArg (Sigma.mk _) <| Quotient.sound <|
      (Equiv.isoSetoid_encodeVia_iff _ _).2 ⟨g⟩
  · have : Infinite N := .of_injective (⇑g) g.injective
    let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [theoryωClassOf_eq_inl hM e, theoryωClassOf_eq_inl hN (g.symm.toEquiv.trans e)]
    exact congrArg Sum.inl <| Quotient.sound <| (Equiv.isoSetoid_encodeVia_iff _ _).2 ⟨g⟩

private lemma exists_theoryωClassOf_eq_inl_iff {T : L.Theoryω} {M : Type w} [L.Structure M]
    [Countable M] (hM : T.Model M) : (∃ q, theoryωClassOf T hM = .inl q) ↔ Infinite M := by
  rcases finite_or_infinite M with h | h
  · simp [theoryωClassOf_eq_inr hM (Finite.equivFin M), not_infinite_iff_finite.2 h]
  · simp [theoryωClassOf_eq_inl hM nonempty_equiv_of_countable.some, h]

private lemma exists_theoryωClassOf_eq_inr_iff {T : L.Theoryω} {M : Type w} [L.Structure M]
    [Countable M] (hM : T.Model M) (n : ℕ) :
    (∃ q, theoryωClassOf T hM = .inr ⟨n, q⟩) ↔ Nonempty (M ≃ Fin n) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨_, theoryωClassOf_eq_inr hM e⟩⟩
  rcases finite_or_infinite M with h | h
  · rw [theoryωClassOf_eq_inr hM (Finite.equivFin M), Sum.inr.injEq, Sigma.mk.inj_iff] at hq
    exact ⟨(Finite.equivFin M).trans (finCongr hq.1)⟩
  · rw [theoryωClassOf_eq_inl hM nonempty_equiv_of_countable.some] at hq
    exact absurd hq Sum.inl_ne_inr

/-- Two countable models `M` and `N` of `T`, in arbitrary independent universes `w` and `w'`, map
to the same class in `CountableTheoryωModelClasses T` if and only if they are isomorphic. -/
@[simp, grind =]
theorem theoryωClassOf_eq_theoryωClassOf_iff {T : L.Theoryω} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hM : T.Model M) (hN : T.Model N) :
    theoryωClassOf T hM = theoryωClassOf T hN ↔ Nonempty (M ≃[L] N) := by
  refine ⟨fun h ↦ ?_, fun ⟨g⟩ ↦ theoryωClassOf_congr g hM hN⟩
  rcases finite_or_infinite M with hM' | hM'
  · let e := Finite.equivFin M
    obtain ⟨f⟩ := (exists_theoryωClassOf_eq_inr_iff hN _).1 ⟨_, h ▸ theoryωClassOf_eq_inr hM e⟩
    rw [theoryωClassOf_eq_inr hM e, theoryωClassOf_eq_inr hN f, Sum.inr.injEq,
      Sigma.mk.inj_iff] at h
    exact (Equiv.isoSetoid_encodeVia_iff e f).1
      (Quotient.exact (s := isoSetoidOnTheoryω _ T) (eq_of_heq h.2))
  · let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    have : Infinite N := (exists_theoryωClassOf_eq_inl_iff hN).1 ⟨_, h ▸ theoryωClassOf_eq_inl hM e⟩
    let f : N ≃ ℕ := nonempty_equiv_of_countable.some
    rw [theoryωClassOf_eq_inl hM e, theoryωClassOf_eq_inl hN f, Sum.inl.injEq] at h
    exact (Equiv.isoSetoid_encodeVia_iff e f).1 (Quotient.exact (s := isoSetoidOnTheoryω ℕ T) h)

/-- Surjectivity of `theoryωClassOf` in every target universe `w`. -/
theorem theoryωClassOf_surjective (T : L.Theoryω) (q : CountableTheoryωModelClasses T) :
    ∃ (M : Type w) (S : L.Structure M) (hcnt : Countable M) (hM : @Theoryω.Model L T M S),
      @theoryωClassOf L _ T M S hcnt hM = q := by
  have key {V : Type} [Countable V] (c : modelsOfTheoryω V T) :
      ∃ (M : Type w) (S : L.Structure M) (hcnt : Countable M) (hM : @Theoryω.Model L T M S),
        @theoryωClassOf L _ T M S hcnt hM =
          @theoryωClassOf L _ T V c.1.toStructure inferInstance (mem_modelsOfTheoryω.1 c.2) := by
    let _ := c.1.toStructure
    let e : V ≃ ULift.{w} V := Equiv.ulift.symm
    let _ := e.inducedStructure (L := L)
    have hM : T.Model (ULift.{w} V) :=
      (StrongHomClass.theoryω_model_iff e.inducedStructureEquiv T).1 (mem_modelsOfTheoryω.1 c.2)
    exact ⟨ULift.{w} V, _, inferInstance, hM,
      theoryωClassOf_congr e.inducedStructureEquiv.symm hM _⟩
  rcases q with q | ⟨n, q⟩
  · induction q using Quotient.inductionOn with
    | h c => obtain ⟨M, S, hcnt, hM, h⟩ := key c
             exact ⟨M, S, hcnt, hM, h.trans (theoryωClassOf_toStructure_nat c)⟩
  · induction q using Quotient.inductionOn with
    | h c => obtain ⟨M, S, hcnt, hM, h⟩ := key c
             exact ⟨M, S, hcnt, hM, h.trans (theoryωClassOf_toStructure_fin c)⟩



/-- An $\mathcal{L}_{\omega_1\omega}$ theory `T` **has perfectly many countable models** if its
model locus on `ℕ` or on some `Fin n` admits a perfect antichain for `isoSetoid`. -/
def HasPerfectlyManyCountableTheoryωModels (T : L.Theoryω) : Prop :=
  (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheoryω ℕ T) ∨
    ∃ n, (isoSetoid L (Fin n)).HasPerfectAntichainOn (modelsOfTheoryω (Fin n) T)

/-- Explicit propositional definition of `HasPerfectlyManyCountableTheoryωModels`. -/
theorem hasPerfectlyManyCountableTheoryωModels_def (T : L.Theoryω) :
    HasPerfectlyManyCountableTheoryωModels T =
      ((isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheoryω ℕ T) ∨
        ∃ n, (isoSetoid L (Fin n)).HasPerfectAntichainOn (modelsOfTheoryω (Fin n) T)) := rfl

/-- Propositional unfolding equivalence for `HasPerfectlyManyCountableTheoryωModels`. -/
@[grind =]
theorem hasPerfectlyManyCountableTheoryωModels_iff {T : L.Theoryω} :
    HasPerfectlyManyCountableTheoryωModels T ↔
      (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheoryω ℕ T) ∨
        ∃ n, (isoSetoid L (Fin n)).HasPerfectAntichainOn (modelsOfTheoryω (Fin n) T) := Iff.rfl

/-- Over countably many relation symbols per arity, perfectly many countable models forces
`countableTheoryωModelCount T = 𝔠`. -/
theorem HasPerfectlyManyCountableTheoryωModels.countableTheoryωModelCount_eq
    [∀ n, Countable (L.Relations n)] {T : L.Theoryω}
    (h : HasPerfectlyManyCountableTheoryωModels T) : countableTheoryωModelCount T = 𝔠 := by
  refine (countableTheoryωModelCount_le_continuum T).antisymm ?_
  rcases h with h | ⟨n, h⟩
  · exact h.hasCantorAntichainOn.continuum_le_mk_quotient_comap.trans
      (mk_quotient_isoSetoidOnTheoryω_nat_le T)
  · exact h.hasCantorAntichainOn.continuum_le_mk_quotient_comap.trans
      (mk_quotient_isoSetoidOnTheoryω_fin_le T n)

/-- Witnessed form of **Vaught's dichotomy** for an $\mathcal{L}_{\omega_1\omega}$ theory `T`. -/
def HasTheoryωVaughtDichotomy (T : L.Theoryω) : Prop :=
  countableTheoryωModelCount T ≤ ℵ₀ ∨ HasPerfectlyManyCountableTheoryωModels T

/-- Explicit propositional definition of `HasTheoryωVaughtDichotomy`. -/
theorem hasTheoryωVaughtDichotomy_def (T : L.Theoryω) :
    HasTheoryωVaughtDichotomy T =
      (countableTheoryωModelCount T ≤ ℵ₀ ∨ HasPerfectlyManyCountableTheoryωModels T) := rfl

/-- Propositional unfolding equivalence for `HasTheoryωVaughtDichotomy`. -/
@[grind =]
theorem hasTheoryωVaughtDichotomy_iff {T : L.Theoryω} :
    HasTheoryωVaughtDichotomy T ↔
      countableTheoryωModelCount T ≤ ℵ₀ ∨ HasPerfectlyManyCountableTheoryωModels T := Iff.rfl

/-- Cardinal form of **Vaught's dichotomy** for an $\mathcal{L}_{\omega_1\omega}$ theory `T`. -/
def HasTheoryωVaughtCount (T : L.Theoryω) : Prop :=
  countableTheoryωModelCount T ≤ ℵ₀ ∨ countableTheoryωModelCount T = 𝔠

/-- Explicit propositional definition of `HasTheoryωVaughtCount`. -/
theorem hasTheoryωVaughtCount_def (T : L.Theoryω) :
    HasTheoryωVaughtCount T =
      (countableTheoryωModelCount T ≤ ℵ₀ ∨ countableTheoryωModelCount T = 𝔠) := rfl

/-- Propositional unfolding equivalence for `HasTheoryωVaughtCount`. -/
@[grind =]
theorem hasTheoryωVaughtCount_iff {T : L.Theoryω} :
    HasTheoryωVaughtCount T ↔
      countableTheoryωModelCount T ≤ ℵ₀ ∨ countableTheoryωModelCount T = 𝔠 := Iff.rfl

/-- Vaught's witnessed dichotomy for `T` implies Vaught's cardinal count for `T`. -/
theorem HasTheoryωVaughtDichotomy.cardinal [∀ n, Countable (L.Relations n)] {T : L.Theoryω}
    (h : HasTheoryωVaughtDichotomy T) : HasTheoryωVaughtCount T :=
  hasTheoryωVaughtCount_iff.2 <| (hasTheoryωVaughtDichotomy_iff.1 h).imp_right
    HasPerfectlyManyCountableTheoryωModels.countableTheoryωModelCount_eq

end TheoryωModelCounting

end TauCeti

namespace FirstOrder.Language.LEquiv

open TauCeti TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} {L' : Language.{u', v'}} [L.IsRelational] [L'.IsRelational]
  (e : L ≃ᴸ L')

/-- The preimage of `modelsOfTheoryω V (e.toLHom.onTheoryω T)` under `e.onConfiguration` is
`modelsOfTheoryω V T`. -/
@[simp, grind =]
theorem preimage_onConfiguration_modelsOfTheoryω (V : Type w) (T : L.Theoryω) :
    e.onConfiguration ⁻¹' modelsOfTheoryω V (e.toLHom.onTheoryω T) = modelsOfTheoryω V T := by
  ext c; simp only [mem_preimage, mem_modelsOfTheoryω, Theoryω.model_iff, LHom.mem_onTheoryω,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, e.realize_sentenceInf_onConfiguration]

/-- The image of `modelsOfTheoryω V T` under `e.onConfiguration` is
`modelsOfTheoryω V (e.toLHom.onTheoryω T)`. -/
@[simp, grind =]
theorem image_onConfiguration_modelsOfTheoryω (V : Type w) (T : L.Theoryω) :
    e.onConfiguration '' modelsOfTheoryω V T = modelsOfTheoryω V (e.toLHom.onTheoryω T) := by
  rw [← e.preimage_onConfiguration_modelsOfTheoryω V T,
    Set.image_preimage_eq _ e.onConfiguration.surjective]

/-- Explicit bijection between fixed-carrier isomorphism classes of `T` on `V` and those of
`e.toLHom.onTheoryω T` along `e : L ≃ᴸ L'`. -/
noncomputable def quotientIsoSetoidOnTheoryωEquiv (V : Type w) (T : L.Theoryω) :
    Quotient (isoSetoidOnTheoryω V T) ≃
      Quotient (isoSetoidOnTheoryω V (e.toLHom.onTheoryω T)) :=
  Quotient.congr
    (e.onConfiguration.toEquiv.subtypeEquiv fun c ↦ by
      rw [← Set.mem_preimage, Homeomorph.coe_toEquiv,
        e.preimage_onConfiguration_modelsOfTheoryω V T])
    fun _ _ ↦ e.isoSetoid_onConfiguration_iff.symm

/-- Explicit `Quotient.congr` definition of `quotientIsoSetoidOnTheoryωEquiv`. -/
theorem quotientIsoSetoidOnTheoryωEquiv_def (V : Type w) (T : L.Theoryω) :
    e.quotientIsoSetoidOnTheoryωEquiv V T = Quotient.congr
      (e.onConfiguration.toEquiv.subtypeEquiv fun c ↦ by
        rw [← Set.mem_preimage, Homeomorph.coe_toEquiv,
          e.preimage_onConfiguration_modelsOfTheoryω V T])
      (fun _ _ ↦ e.isoSetoid_onConfiguration_iff.symm) := rfl

/-- Action of `e.quotientIsoSetoidOnTheoryωEquiv V T` on a quotient class `⟦c⟧`. -/
@[simp, grind =]
theorem quotientIsoSetoidOnTheoryωEquiv_mk {V : Type w} {T : L.Theoryω} (c : modelsOfTheoryω V T) :
    e.quotientIsoSetoidOnTheoryωEquiv V T ⟦c⟧ = ⟦⟨e.onConfiguration c,
      by rw [← e.image_onConfiguration_modelsOfTheoryω V T]; exact ⟨c, c.2, rfl⟩⟩⟧ := rfl

/-- Action of `(e.quotientIsoSetoidOnTheoryωEquiv V T).symm` on a quotient class `⟦d⟧`. -/
@[simp]
theorem quotientIsoSetoidOnTheoryωEquiv_symm_mk {V : Type w} {T : L.Theoryω}
    (d : modelsOfTheoryω V (e.toLHom.onTheoryω T)) :
    (e.quotientIsoSetoidOnTheoryωEquiv V T).symm ⟦d⟧ = ⟦⟨e.onConfiguration.symm d, by
      have hd : d.1 ∈ e.onConfiguration '' modelsOfTheoryω V T := by
        simpa only [e.image_onConfiguration_modelsOfTheoryω V T] using d.2
      obtain ⟨c, hc, hcd⟩ := hd
      simpa only [← hcd, Homeomorph.symm_apply_apply] using hc⟩⟧ := rfl

/-- Explicit tier-by-tier bijection between countable model classes of `T` and those of
`e.toLHom.onTheoryω T` induced by `e : L ≃ᴸ L'`. -/
noncomputable def countableTheoryωModelClassesEquiv (T : L.Theoryω) :
    CountableTheoryωModelClasses T ≃ CountableTheoryωModelClasses (e.toLHom.onTheoryω T) :=
  (e.quotientIsoSetoidOnTheoryωEquiv ℕ T).sumCongr
    (_root_.Equiv.sigmaCongrRight fun n ↦ e.quotientIsoSetoidOnTheoryωEquiv (Fin n) T)

/-- Explicit sum-sigma congruence definition of `countableTheoryωModelClassesEquiv`. -/
theorem countableTheoryωModelClassesEquiv_def (T : L.Theoryω) :
    e.countableTheoryωModelClassesEquiv T = (e.quotientIsoSetoidOnTheoryωEquiv ℕ T).sumCongr
      (_root_.Equiv.sigmaCongrRight fun n ↦ e.quotientIsoSetoidOnTheoryωEquiv (Fin n) T) := rfl

/-- Action of `e.countableTheoryωModelClassesEquiv T` on the countably infinite tier `.inl q`. -/
@[simp, grind =]
theorem countableTheoryωModelClassesEquiv_inl {T : L.Theoryω}
    (q : Quotient (isoSetoidOnTheoryω ℕ T)) :
    e.countableTheoryωModelClassesEquiv T (.inl q) =
      .inl (e.quotientIsoSetoidOnTheoryωEquiv ℕ T q) := rfl

/-- Action of `e.countableTheoryωModelClassesEquiv T` on a finite tier `.inr ⟨n, q⟩`. -/
@[simp, grind =]
theorem countableTheoryωModelClassesEquiv_inr {T : L.Theoryω} {n : ℕ}
    (q : Quotient (isoSetoidOnTheoryω (Fin n) T)) :
    e.countableTheoryωModelClassesEquiv T (.inr ⟨n, q⟩) =
      .inr ⟨n, e.quotientIsoSetoidOnTheoryωEquiv (Fin n) T q⟩ := rfl

/-- Compatibility of `countableTheoryωModelClassesEquiv` with `theoryωClassOf` in any universe. -/
theorem countableTheoryωModelClassesEquiv_theoryωClassOf {T : L.Theoryω} {M : Type w}
    [L.Structure M] [Countable M] (hM : T.Model M)
    (hM' : @Theoryω.Model L' (e.toLHom.onTheoryω T) M (e.invLHom.reduct M)) :
    e.countableTheoryωModelClassesEquiv T (theoryωClassOf T hM) =
      @theoryωClassOf L' _ (e.toLHom.onTheoryω T) M (e.invLHom.reduct M) _ hM' := by
  let _ := e.invLHom.reduct M
  have hcode {V : Type} (f : M ≃ V) :
      e.onConfiguration (f.encodeVia (L := L)) = f.encodeVia (L := L') := by
    rw [e.coe_onConfiguration, e.invLHom.reductConfiguration_encodeVia f]
  rcases finite_or_infinite M with hfin | hinf
  · rw [theoryωClassOf_eq_inr hM (Finite.equivFin M),
      theoryωClassOf_eq_inr hM' (Finite.equivFin M),
      countableTheoryωModelClassesEquiv_inr, quotientIsoSetoidOnTheoryωEquiv_mk]
    simp_rw [hcode]
  · let f : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [theoryωClassOf_eq_inl hM f, theoryωClassOf_eq_inl hM' f,
      countableTheoryωModelClassesEquiv_inl, quotientIsoSetoidOnTheoryωEquiv_mk]
    simp_rw [hcode]

/-- Invariance of `countableTheoryωModelCount` (up to lift) along `e : L ≃ᴸ L'`. -/
theorem lift_countableTheoryωModelCount_onTheoryω (T : L.Theoryω) :
    Cardinal.lift.{v'} (countableTheoryωModelCount T) =
      Cardinal.lift.{v} (countableTheoryωModelCount (e.toLHom.onTheoryω T)) := by
  rw [countableTheoryωModelCount_def, countableTheoryωModelCount_def]
  exact Cardinal.lift_mk_eq'.2 ⟨e.countableTheoryωModelClassesEquiv T⟩

/-- Invariance of `HasPerfectlyManyCountableTheoryωModels` along `e : L ≃ᴸ L'`. -/
@[simp, grind =]
theorem hasPerfectlyManyCountableTheoryωModels_onTheoryω_iff (T : L.Theoryω) :
    HasPerfectlyManyCountableTheoryωModels (e.toLHom.onTheoryω T) ↔
      HasPerfectlyManyCountableTheoryωModels T := by
  simp only [hasPerfectlyManyCountableTheoryωModels_iff,
    ← e.image_onConfiguration_modelsOfTheoryω _ T,
    Setoid.hasPerfectAntichainOn_image_homeomorph_iff _
      (fun _ _ ↦ e.isoSetoid_onConfiguration_iff)]

end FirstOrder.Language.LEquiv

namespace TauCeti

open RelationalConfiguration

section ConjunctionReduction

variable {L : Language.{u, v}} [L.IsRelational]

/-- Explicit canonical bijection on carrier `V` between the isomorphism quotient of a countable
theory `T : L.Theoryω` and the isomorphism quotient of its coded conjunction `T.conjunction hT`. -/
noncomputable def quotientIsoSetoidOnTheoryωEquivConjunction (V : Type w) {T : L.Theoryω}
    (hT : T.Countable) :
    Quotient (isoSetoidOnTheoryω V T) ≃ Quotient (isoSetoidOn V (T.conjunction hT)) :=
  @Quotient.congr (modelsOfTheoryω V T) (modelsOf (V := V) (T.conjunction hT))
    (isoSetoidOnTheoryω V T) (isoSetoidOn V (T.conjunction hT))
    ((_root_.Equiv.refl _).subtypeEquiv fun _ ↦ by rw [modelsOf_conjunction V hT]; rfl)
    fun _ _ ↦ Iff.rfl

/-- Explicit `Quotient.congr` definition of `quotientIsoSetoidOnTheoryωEquivConjunction`. -/
theorem quotientIsoSetoidOnTheoryωEquivConjunction_def (V : Type w) {T : L.Theoryω}
    (hT : T.Countable) : quotientIsoSetoidOnTheoryωEquivConjunction V hT =
      @Quotient.congr (modelsOfTheoryω V T) (modelsOf (V := V) (T.conjunction hT))
        (isoSetoidOnTheoryω V T) (isoSetoidOn V (T.conjunction hT))
        ((_root_.Equiv.refl _).subtypeEquiv fun _ ↦ by rw [modelsOf_conjunction V hT]; rfl)
        (fun _ _ ↦ Iff.rfl) := rfl

/-- Action of `quotientIsoSetoidOnTheoryωEquivConjunction V hT` on a quotient class `⟦c⟧`. -/
@[simp, grind =]
theorem quotientIsoSetoidOnTheoryωEquivConjunction_mk {V : Type w} {T : L.Theoryω}
    (hT : T.Countable) (c : modelsOfTheoryω V T) :
    quotientIsoSetoidOnTheoryωEquivConjunction V hT ⟦c⟧ =
      ⟦⟨c.1, (modelsOf_conjunction V hT).symm ▸ c.2⟩⟧ := rfl

/-- Action of `(quotientIsoSetoidOnTheoryωEquivConjunction V hT).symm` on a quotient class `⟦c⟧`. -/
@[simp]
theorem quotientIsoSetoidOnTheoryωEquivConjunction_symm_mk {V : Type w} {T : L.Theoryω}
    (hT : T.Countable) (c : modelsOf (V := V) (T.conjunction hT)) :
    (quotientIsoSetoidOnTheoryωEquivConjunction V hT).symm ⟦c⟧ =
      ⟦⟨c.1, modelsOf_conjunction V hT ▸ c.2⟩⟧ := rfl

/-- Explicit canonical bijection $\mathcal{M}_{\le \aleph_0}(T) \simeq
\mathcal{M}_{\le \aleph_0}(\bigwedge T)$ between countable model classes of `T` and
`T.conjunction hT`. -/
noncomputable def countableTheoryωModelClassesEquivConjunction {T : L.Theoryω} (hT : T.Countable) :
    CountableTheoryωModelClasses T ≃ CountableModelClasses (T.conjunction hT) :=
  (quotientIsoSetoidOnTheoryωEquivConjunction ℕ hT).sumCongr
    (Equiv.sigmaCongrRight fun n ↦ quotientIsoSetoidOnTheoryωEquivConjunction (Fin n) hT)

/-- Explicit sum-sigma congruence definition of `countableTheoryωModelClassesEquivConjunction`. -/
theorem countableTheoryωModelClassesEquivConjunction_def {T : L.Theoryω} (hT : T.Countable) :
    countableTheoryωModelClassesEquivConjunction hT =
      (quotientIsoSetoidOnTheoryωEquivConjunction ℕ hT).sumCongr
        (Equiv.sigmaCongrRight fun n ↦ quotientIsoSetoidOnTheoryωEquivConjunction (Fin n) hT) := rfl

/-- Action of `countableTheoryωModelClassesEquivConjunction hT` on the infinite tier `.inl q`. -/
@[simp, grind =]
theorem countableTheoryωModelClassesEquivConjunction_inl {T : L.Theoryω} (hT : T.Countable)
    (q : Quotient (isoSetoidOnTheoryω ℕ T)) :
    countableTheoryωModelClassesEquivConjunction hT (.inl q) =
      .inl (quotientIsoSetoidOnTheoryωEquivConjunction ℕ hT q) := rfl

/-- Action of `countableTheoryωModelClassesEquivConjunction hT` on a finite tier `.inr ⟨n, q⟩`. -/
@[simp, grind =]
theorem countableTheoryωModelClassesEquivConjunction_inr {T : L.Theoryω} (hT : T.Countable) {n : ℕ}
    (q : Quotient (isoSetoidOnTheoryω (Fin n) T)) :
    countableTheoryωModelClassesEquivConjunction hT (.inr ⟨n, q⟩) =
      .inr ⟨n, quotientIsoSetoidOnTheoryωEquivConjunction (Fin n) hT q⟩ := rfl

/-- `countableTheoryωModelClassesEquivConjunction` sends `theoryωClassOf T hM` to `classOf` of
`T.conjunction hT` for every countable model `M` in any universe `w`. -/
@[simp, grind =]
theorem countableTheoryωModelClassesEquivConjunction_theoryωClassOf {T : L.Theoryω}
    (hT : T.Countable) {M : Type w} [L.Structure M] [Countable M] (hM : T.Model M) :
    countableTheoryωModelClassesEquivConjunction hT (theoryωClassOf T hM) =
      classOf (T.conjunction hT) ((Theoryω.realize_conjunction_iff hT).2 hM) := by
  have hM' : SentenceInf.Realize (T.conjunction hT) M := (Theoryω.realize_conjunction_iff hT).2 hM
  rcases finite_or_infinite M with hfin | hinf
  · rw [theoryωClassOf_eq_inr hM (Finite.equivFin M), classOf_eq_inr hM' (Finite.equivFin M),
      countableTheoryωModelClassesEquivConjunction_inr,
      quotientIsoSetoidOnTheoryωEquivConjunction_mk]
  · let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [theoryωClassOf_eq_inl hM e, classOf_eq_inl hM' e,
      countableTheoryωModelClassesEquivConjunction_inl,
      quotientIsoSetoidOnTheoryωEquivConjunction_mk]

/-- The inverse of `countableTheoryωModelClassesEquivConjunction hT` sends `classOf` of
`T.conjunction hT` back to `theoryωClassOf T`. -/
@[simp]
theorem countableTheoryωModelClassesEquivConjunction_symm_classOf {T : L.Theoryω}
    (hT : T.Countable) {M : Type w} [L.Structure M] [Countable M]
    (hM : SentenceInf.Realize (T.conjunction hT) M) :
    (countableTheoryωModelClassesEquivConjunction hT).symm (classOf (T.conjunction hT) hM) =
      theoryωClassOf T ((Theoryω.realize_conjunction_iff hT).1 hM) :=
  (countableTheoryωModelClassesEquivConjunction hT).symm_apply_eq.2
    (countableTheoryωModelClassesEquivConjunction_theoryωClassOf hT _).symm

/-- Enumeration-independent agreement of countable model counts: for every countable theory
`T : L.Theoryω`, `countableTheoryωModelCount T = countableModelCount (T.conjunction hT)`. -/
@[simp, grind =]
theorem countableTheoryωModelCount_eq_conjunction {T : L.Theoryω} (hT : T.Countable) :
    countableTheoryωModelCount T = countableModelCount (T.conjunction hT) := by
  rw [countableTheoryωModelCount_def, countableModelCount_def]
  exact Cardinal.mk_congr (countableTheoryωModelClassesEquivConjunction hT)

/-- Exact agreement of perfectly many countable models between `T` and `T.conjunction hT`. -/
@[simp, grind =]
theorem hasPerfectlyManyCountableTheoryωModels_iff_conjunction {T : L.Theoryω} (hT : T.Countable) :
    HasPerfectlyManyCountableTheoryωModels T ↔
      HasPerfectlyManyCountableModels (T.conjunction hT) := by
  simp only [hasPerfectlyManyCountableTheoryωModels_iff, hasPerfectlyManyCountableModels_iff,
    modelsOf_conjunction _ hT]

/-- Exact agreement of Vaught's witnessed dichotomy between `T` and `T.conjunction hT`. -/
@[simp, grind =]
theorem hasTheoryωVaughtDichotomy_iff_conjunction {T : L.Theoryω} (hT : T.Countable) :
    HasTheoryωVaughtDichotomy T ↔ HasVaughtDichotomy (T.conjunction hT) := by
  rw [hasTheoryωVaughtDichotomy_iff, hasVaughtDichotomy_iff,
    countableTheoryωModelCount_eq_conjunction hT,
    hasPerfectlyManyCountableTheoryωModels_iff_conjunction hT]

/-- Exact agreement of Vaught's cardinal count between `T` and `T.conjunction hT`. -/
@[simp, grind =]
theorem hasTheoryωVaughtCount_iff_conjunction {T : L.Theoryω} (hT : T.Countable) :
    HasTheoryωVaughtCount T ↔ HasVaughtCount (T.conjunction hT) := by
  rw [hasTheoryωVaughtCount_iff, hasVaughtCount_iff, countableTheoryωModelCount_eq_conjunction hT]

end ConjunctionReduction

section MorleyAndBoundedRank

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

private lemma mk_quotient_isoSetoidOnTheoryω_nat_le_aleph_one_or_eq_continuum
    {T : L.Theoryω} (hT : T.Countable) :
    #(Quotient (isoSetoidOnTheoryω ℕ T)) ≤ ℵ₁ ∨ #(Quotient (isoSetoidOnTheoryω ℕ T)) = 𝔠 :=
  mk_isoClasses_le_aleph_one_or_eq_continuum (measurableSet_modelsOfTheoryω hT)

/-- **Morley's countable model dichotomy (witnessed form)** for countable `T : L.Theoryω`. -/
theorem morley_countableTheoryωModelCount_le_aleph_one_or_hasPerfectlyMany
    {T : L.Theoryω} (hT : T.Countable) :
    countableTheoryωModelCount T ≤ ℵ₁ ∨ HasPerfectlyManyCountableTheoryωModels T := by
  rw [countableTheoryωModelCount_eq_conjunction hT,
    hasPerfectlyManyCountableTheoryωModels_iff_conjunction hT]
  exact morley_countableModelCount_le_aleph_one_or_hasPerfectlyMany (T.conjunction hT)

/-- **Morley's countable model dichotomy (cardinal form)** for countable `T : L.Theoryω`. -/
theorem morley_countableTheoryωModelCount {T : L.Theoryω} (hT : T.Countable) :
    countableTheoryωModelCount T ≤ ℵ₁ ∨ countableTheoryωModelCount T = 𝔠 :=
  (morley_countableTheoryωModelCount_le_aleph_one_or_hasPerfectlyMany hT).imp_right
    HasPerfectlyManyCountableTheoryωModels.countableTheoryωModelCount_eq

/-- **Bounded-rank Vaught dichotomy for Scott height** for a countable `T : L.Theoryω`. -/
theorem hasTheoryωVaughtDichotomy_of_scottHeight_le {T : L.Theoryω} (hT : T.Countable)
    {β : Ordinal.{0}} (hβ : β < ω₁)
    (hM : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], T.Model M →
      scottHeight (L := L) M ≤ β) : HasTheoryωVaughtDichotomy T := by
  rw [hasTheoryωVaughtDichotomy_iff_conjunction hT, hasVaughtDichotomy_iff]
  exact countableModelCount_le_aleph0_or_hasPerfectlyMany_of_scottHeight_le hβ
    fun M _ _ _ h ↦ hM M ((Theoryω.realize_conjunction_iff hT).1 h)

/-- **Bounded-rank cardinal Vaught dichotomy for Scott height** for a countable `T : L.Theoryω`. -/
theorem hasTheoryωVaughtCount_of_scottHeight_le {T : L.Theoryω} (hT : T.Countable)
    {β : Ordinal.{0}} (hβ : β < ω₁)
    (hM : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], T.Model M →
      scottHeight (L := L) M ≤ β) : HasTheoryωVaughtCount T :=
  (hasTheoryωVaughtDichotomy_of_scottHeight_le hT hβ hM).cardinal

/-- **Bounded-rank Vaught dichotomy for internal Scott rank** for a countable `T : L.Theoryω`. -/
theorem hasTheoryωVaughtDichotomy_of_internalScottRank_le {T : L.Theoryω} (hT : T.Countable)
    {β : Ordinal.{0}} (hβ : β < ω₁)
    (hM : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], T.Model M →
      internalScottRank (L := L) M ≤ β) : HasTheoryωVaughtDichotomy T := by
  rw [hasTheoryωVaughtDichotomy_iff_conjunction hT, hasVaughtDichotomy_iff]
  exact countableModelCount_le_aleph0_or_hasPerfectlyMany_of_internalScottRank_le hβ
    fun M _ _ _ h ↦ hM M ((Theoryω.realize_conjunction_iff hT).1 h)

/-- **Bounded-rank cardinal Vaught dichotomy for internal Scott rank** for countable `T`. -/
theorem hasTheoryωVaughtCount_of_internalScottRank_le {T : L.Theoryω} (hT : T.Countable)
    {β : Ordinal.{0}} (hβ : β < ω₁)
    (hM : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], T.Model M →
      internalScottRank (L := L) M ≤ β) : HasTheoryωVaughtCount T :=
  (hasTheoryωVaughtDichotomy_of_internalScottRank_le hT hβ hM).cardinal

end MorleyAndBoundedRank

section TheoryωWitnesses

private lemma countableTheoryωModelCount_eq_of_modelsOf_eq {L : Language.{u, v}} [L.IsRelational]
    {ι : Type*} {T : L.Theoryω} {φ : L.SentenceInf ι}
    (hℕ : modelsOfTheoryω ℕ T = modelsOf (V := ℕ) φ)
    (hfin : ∀ n, modelsOfTheoryω (Fin n) T = modelsOf (V := Fin n) φ) :
    countableTheoryωModelCount T = countableModelCount φ := by
  rw [countableTheoryωModelCount_eq_add_sum, countableModelCount_eq_add_sum]
  refine congrArg₂ (· + ·)
    (Cardinal.mk_congr (@Quotient.congr (modelsOfTheoryω ℕ T) (modelsOf (V := ℕ) φ)
      (isoSetoidOnTheoryω ℕ T) (isoSetoidOn ℕ φ)
      ((_root_.Equiv.refl _).subtypeEquiv fun _ ↦ by rw [hℕ]; rfl) fun _ _ ↦ Iff.rfl))
    (congrArg Cardinal.sum (funext fun n ↦ Cardinal.mk_congr
      (@Quotient.congr (modelsOfTheoryω (Fin n) T) (modelsOf (V := Fin n) φ)
        (isoSetoidOnTheoryω (Fin n) T) (isoSetoidOn (Fin n) φ)
        ((_root_.Equiv.refl _).subtypeEquiv fun _ ↦ by rw [hfin n]; rfl) fun _ _ ↦ Iff.rfl)))

/-- Over `Language.empty`, the empty theory `∅` has $\aleph_0$ countable models. -/
theorem countableTheoryωModelCount_empty_language_empty :
    countableTheoryωModelCount (∅ : Language.empty.Theoryω) = ℵ₀ :=
  (countableTheoryωModelCount_eq_of_modelsOf_eq
    ((modelsOfTheoryω_empty ℕ).trans modelsOf_top.symm)
    fun n ↦ (modelsOfTheoryω_empty (Fin n)).trans modelsOf_top.symm).trans
      countableModelCount_empty_top

/-- Negative witness: `∅` over `Language.empty` lacks perfectly many countable models. -/
theorem not_hasPerfectlyManyCountableTheoryωModels_empty_language_empty :
    ¬ HasPerfectlyManyCountableTheoryωModels (∅ : Language.empty.Theoryω) := by
  intro h; have heq := h.countableTheoryωModelCount_eq
  rw [countableTheoryωModelCount_empty_language_empty] at heq; exact aleph0_lt_continuum.ne heq

/-- Positive witness: `{equivalenceRelationSentence}` has perfectly many countable models. -/
theorem hasPerfectlyManyCountableTheoryωModels_singleton_equivalenceRelationSentence :
    HasPerfectlyManyCountableTheoryωModels
      ({equivalenceRelationSentence} : Language.graph.Theoryω) := by
  simpa only [hasPerfectlyManyCountableTheoryωModels_iff, hasPerfectlyManyCountableModels_iff,
    modelsOfTheoryω_singleton] using hasPerfectlyManyCountableModels_equivalenceRelationSentence

/-- Over `Language.graph`, `{equivalenceRelationSentence}` has `𝔠` countable models. -/
theorem countableTheoryωModelCount_singleton_equivalenceRelationSentence :
    countableTheoryωModelCount ({equivalenceRelationSentence} : Language.graph.Theoryω) = 𝔠 :=
  (countableTheoryωModelCount_eq_of_modelsOf_eq
    (modelsOfTheoryω_singleton ℕ equivalenceRelationSentence)
    fun n ↦ modelsOfTheoryω_singleton (Fin n) equivalenceRelationSentence).trans
      countableModelCount_equivalenceRelationSentence

end TheoryωWitnesses

end TauCeti

open TauCeti TauCeti.RelationalConfiguration

namespace FirstOrder.Language.Theory

section RelationalCarrierBridge

open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid carrierModelIsoSetoid_apply
    isomorphismSpectrum card_carrierModelClasses_eq_isomorphismSpectrum)

variable {L : Language.{u, v}} [L.IsRelational]

/-- Explicit bijection between nonempty fixed-carrier models `CarrierModel T V` on `[Nonempty V]`
and configuration models of `BoundedFormula.toOmega '' T` encoded on `V`. -/
noncomputable def carrierModelEquivModelsOfTheoryω (T : L.Theory) (V : Type w) [hV : Nonempty V] :
    CarrierModel T V ≃ modelsOfTheoryω V (BoundedFormula.toOmega '' T) where
  toFun S := ⟨@ofStructure L V S.1, mem_modelsOfTheoryω.2 <|
    (@Theoryω.model_image_toOmega_iff L V (@ofStructure L V S.1).toStructure T).2 <| by
      rw [toStructure_ofStructure]; exact S.is_model⟩
  invFun c := ⟨c.1.toStructure, hV,
    (@Theoryω.model_image_toOmega_iff L V c.1.toStructure T).1 (mem_modelsOfTheoryω.1 c.2)⟩
  left_inv S := CarrierModel.ext (toStructure_ofStructure S.1)
  right_inv c := Subtype.ext (ofStructure_toStructure c.1)

/-- Underlying configuration of `T.carrierModelEquivModelsOfTheoryω V S` is `ofStructure S.1`. -/
@[simp, grind =]
theorem carrierModelEquivModelsOfTheoryω_apply_coe (T : L.Theory) (V : Type w) [Nonempty V]
    (S : CarrierModel T V) :
    (T.carrierModelEquivModelsOfTheoryω V S : RelationalConfiguration L V) =
      @ofStructure L V S.1 := rfl

/-- Underlying structure of `(T.carrierModelEquivModelsOfTheoryω V).symm c` is `c.1.toStructure`. -/
@[simp, grind =]
theorem carrierModelEquivModelsOfTheoryω_symm_apply_fst (T : L.Theory) (V : Type w) [Nonempty V]
    (c : modelsOfTheoryω V (BoundedFormula.toOmega '' T)) :
    ((T.carrierModelEquivModelsOfTheoryω V).symm c).1 = c.1.toStructure := rfl

/-- `carrierModelEquivModelsOfTheoryω` preserves and reflects first-order isomorphism on `V`. -/
theorem carrierModelIsoSetoid_iff_isoSetoidOnTheoryω (T : L.Theory) (V : Type w) [Nonempty V]
    (S₁ S₂ : CarrierModel T V) : (carrierModelIsoSetoid T V).r S₁ S₂ ↔
      isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T)
        (T.carrierModelEquivModelsOfTheoryω V S₁)
        (T.carrierModelEquivModelsOfTheoryω V S₂) := by
  rw [carrierModelIsoSetoid_apply, isoSetoidOnTheoryω_apply, isoSetoid_apply,
    carrierModelEquivModelsOfTheoryω_apply_coe, carrierModelEquivModelsOfTheoryω_apply_coe,
    toStructure_ofStructure, toStructure_ofStructure]

/-- Canonical bijection on any nonempty carrier `V` between `CarrierModelClasses T V` and
restricted configuration isomorphism classes of `BoundedFormula.toOmega '' T`. -/
noncomputable def carrierModelClassesEquivIsoSetoidOnTheoryω (T : L.Theory) (V : Type w)
    [Nonempty V] : CarrierModelClasses T V ≃
      Quotient (isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T)) :=
  @Quotient.congr (CarrierModel T V) (modelsOfTheoryω V (BoundedFormula.toOmega '' T))
    (carrierModelIsoSetoid T V) (isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T))
    (T.carrierModelEquivModelsOfTheoryω V) (T.carrierModelIsoSetoid_iff_isoSetoidOnTheoryω V)

/-- Explicit `Quotient.congr` definition of `carrierModelClassesEquivIsoSetoidOnTheoryω`. -/
theorem carrierModelClassesEquivIsoSetoidOnTheoryω_def (T : L.Theory) (V : Type w) [Nonempty V] :
    T.carrierModelClassesEquivIsoSetoidOnTheoryω V =
      @Quotient.congr (CarrierModel T V) (modelsOfTheoryω V (BoundedFormula.toOmega '' T))
        (carrierModelIsoSetoid T V) (isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T))
        (T.carrierModelEquivModelsOfTheoryω V)
        (T.carrierModelIsoSetoid_iff_isoSetoidOnTheoryω V) := rfl

/-- Action of `T.carrierModelClassesEquivIsoSetoidOnTheoryω V` on `CarrierModelClasses.mk S`. -/
@[simp, grind =]
theorem carrierModelClassesEquivIsoSetoidOnTheoryω_mk (T : L.Theory) (V : Type w) [Nonempty V]
    (S : CarrierModel T V) :
    T.carrierModelClassesEquivIsoSetoidOnTheoryω V (CarrierModelClasses.mk S) =
      ⟦T.carrierModelEquivModelsOfTheoryω V S⟧ := rfl

/-- Action of `(T.carrierModelClassesEquivIsoSetoidOnTheoryω V).symm` on a quotient class `⟦c⟧`. -/
@[simp, grind =]
theorem carrierModelClassesEquivIsoSetoidOnTheoryω_symm_mk (T : L.Theory) (V : Type w) [Nonempty V]
    (c : modelsOfTheoryω V (BoundedFormula.toOmega '' T)) :
    (T.carrierModelClassesEquivIsoSetoidOnTheoryω V).symm ⟦c⟧ =
      CarrierModelClasses.mk ((T.carrierModelEquivModelsOfTheoryω V).symm c) := rfl

private lemma card_carrierModelClasses_type_zero_eq_lift_mk_quotient (T : L.Theory) (V : Type)
    [Nonempty V] : #(CarrierModelClasses T V) =
      Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T))) := by
  have heq := Cardinal.lift_mk_eq'.2 ⟨T.carrierModelClassesEquivIsoSetoidOnTheoryω V⟩
  have hlhs : Cardinal.lift.{v} #(CarrierModelClasses T V) = #(CarrierModelClasses T V) :=
    Cardinal.lift_id'.{v, max u v} _
  have hrhs : Cardinal.lift.{max u v}
      #(Quotient (isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T))) =
      Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω V (BoundedFormula.toOmega '' T))) :=
    congrFun (Cardinal.lift_umax.{v, u}) _
  exact hlhs.symm.trans (heq.trans hrhs)

/-- Countable isomorphism spectrum identity: $I(T, \aleph_0)$ equals `Cardinal.lift.{u}` of
`#(Quotient (isoSetoidOnTheoryω ℕ (BoundedFormula.toOmega '' T)))`. -/
theorem isomorphismSpectrum_aleph0_eq_lift_mk_quotient (T : L.Theory) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) =
      Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω ℕ (BoundedFormula.toOmega '' T))) :=
  (card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat).symm.trans
    (T.card_carrierModelClasses_type_zero_eq_lift_mk_quotient ℕ)

/-- Positive finite isomorphism spectrum identity: for every integer $n \ge 1$, $I(T, n)$ equals
`Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω (Fin n) (BoundedFormula.toOmega '' T)))`. -/
theorem isomorphismSpectrum_nat_eq_lift_mk_quotient (T : L.Theory) {n : ℕ} (hn : 0 < n) :
    isomorphismSpectrum T (n : Cardinal.{0}) =
      Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω (Fin n) (BoundedFormula.toOmega '' T))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  exact (card_carrierModelClasses_eq_isomorphismSpectrum T (Cardinal.mk_fin n)).symm.trans
    (T.card_carrierModelClasses_type_zero_eq_lift_mk_quotient (Fin n))

/-- Three-term decomposition of `countableTheoryωModelCount (BoundedFormula.toOmega '' T)` (after
lifting from `v` to `max u v`) into the empty-carrier count on `Fin 0`, $I(T, \aleph_0)$, and the
positive finite spectrum sum $\sum_{n = 0}^{\infty} I(T, n + 1)$. -/
theorem lift_countableTheoryωModelCount_image_toOmega (T : L.Theory) :
    Cardinal.lift.{u} (countableTheoryωModelCount (BoundedFormula.toOmega '' T)) =
      Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω (Fin 0) (BoundedFormula.toOmega '' T))) +
        isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) +
        Cardinal.sum fun n : ℕ ↦ isomorphismSpectrum T ((n + 1 : ℕ) : Cardinal.{0}) := by
  set Tω : L.Theoryω := BoundedFormula.toOmega '' T
  rw [countableTheoryωModelCount_eq_add_sum,
    Cardinal.sum_nat_eq_add_sum_succ fun n ↦ #(Quotient (isoSetoidOnTheoryω (Fin n) Tω)),
    Cardinal.lift_add, Cardinal.lift_add, Cardinal.lift_sum,
    ← T.isomorphismSpectrum_aleph0_eq_lift_mk_quotient]
  have hsum : (Cardinal.sum fun n : ℕ ↦
      Cardinal.lift.{u} #(Quotient (isoSetoidOnTheoryω (Fin (n + 1)) Tω))) =
      Cardinal.sum fun n : ℕ ↦ isomorphismSpectrum T ((n + 1 : ℕ) : Cardinal.{0}) :=
    congrArg Cardinal.sum (funext fun n ↦
      (T.isomorphismSpectrum_nat_eq_lift_mk_quotient (Nat.succ_pos n)).symm)
  rw [hsum, ← add_assoc, add_comm (isomorphismSpectrum T (ℵ₀ : Cardinal.{0}))]

/-- If a first-order relational theory `T` is complete, then for every $n \ge 1$ its configuration
isomorphism quotient on `Fin n` has cardinality at most $1$. -/
theorem IsComplete.mk_quotient_isoSetoidOnTheoryω_fin_le_one {T : L.Theory} (hT : T.IsComplete)
    {n : ℕ} (hn : 0 < n) :
    #(Quotient (isoSetoidOnTheoryω (Fin n) (BoundedFormula.toOmega '' T))) ≤ 1 := by
  have hspec : isomorphismSpectrum T (n : Cardinal.{0}) ≤ 1 :=
    PaperLib.FirstOrder.Language.Theory.IsComplete.isomorphismSpectrum_le_one_of_lt_aleph0 hT
      (Cardinal.natCast_lt_aleph0 (n := n))
  have h1 : Cardinal.lift.{u} (1 : Cardinal.{v}) = 1 := Cardinal.lift_one
  rw [T.isomorphismSpectrum_nat_eq_lift_mk_quotient hn, ← h1] at hspec
  exact Cardinal.lift_le.1 hspec

end RelationalCarrierBridge

end FirstOrder.Language.Theory

/-- A relational first-order theory `T` is $\aleph_0$-categorical iff its configuration isomorphism
quotient on `ℕ` has cardinality at most $1$. -/
theorem Cardinal.categorical_aleph0_iff_mk_quotient_le_one {L : Language.{u, v}} [L.IsRelational]
    {T : L.Theory} : Cardinal.Categorical (ℵ₀ : Cardinal.{0}) T ↔
      #(Quotient (isoSetoidOnTheoryω ℕ (BoundedFormula.toOmega '' T))) ≤ 1 := by
  have h1 : Cardinal.lift.{u} (1 : Cardinal.{v}) = 1 := Cardinal.lift_one
  rw [PaperLib.Cardinal.categorical_iff_isomorphismSpectrum_le_one,
    T.isomorphismSpectrum_aleph0_eq_lift_mk_quotient, ← h1, Cardinal.lift_le]

namespace FirstOrder.Language

/-- A relational language with countably many relation symbols has countable `L.Symbols`. -/
theorem countable_symbols_of_isRelational (L : Language.{u, v}) [L.IsRelational]
    [Countable (Σ n, L.Relations n)] : Countable L.Symbols := by
  change Countable ((Σ l, L.Functions l) ⊕ (Σ l, L.Relations l)); infer_instance

/-- Over a relational language with countably many relation symbols, `L.Sentence` is countable. -/
instance instCountableSentenceOfIsRelational {L : Language.{u, v}}
    [L.IsRelational] [Countable (Σ n, L.Relations n)] : Countable L.Sentence := by
  have : Countable L.Symbols := L.countable_symbols_of_isRelational
  change Countable (L.Formula Empty); infer_instance

end FirstOrder.Language

namespace FirstOrder.Language.Theory

/-- Every first-order theory `T` over a countable relational language is countable. -/
theorem countable_of_isRelational {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ n, L.Relations n)] (T : L.Theory) : T.Countable := Set.to_countable T

/-- Over a countable relational language, `BoundedFormula.toOmega '' T` is countable. -/
theorem countable_image_toOmega_of_isRelational {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ n, L.Relations n)] (T : L.Theory) : (BoundedFormula.toOmega '' T).Countable :=
  T.countable_of_isRelational.image _

/-- **Morley's dichotomy for the countable first-order isomorphism spectrum** over relational
signatures: for any relational language `L` with countably many relation symbols in total and any
first-order theory `T : L.Theory` (with no countability hypothesis on `T`), either
$I(T, \aleph_0) \le \aleph_1$ or $I(T, \aleph_0) = \mathfrak{c}$. -/
theorem isomorphismSpectrum_aleph0_le_aleph_one_or_eq_continuum_of_isRelational
    {L : Language.{u, v}} [L.IsRelational] [Countable (Σ n, L.Relations n)] (T : L.Theory) :
    PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ ∨
      PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  rw [T.isomorphismSpectrum_aleph0_eq_lift_mk_quotient]
  rcases mk_quotient_isoSetoidOnTheoryω_nat_le_aleph_one_or_eq_continuum
      T.countable_image_toOmega_of_isRelational with hle | heq
  · refine .inl ?_
    have hlift : Cardinal.lift.{u} (ℵ₁ : Cardinal.{v}) = ℵ₁ := by
      rw [← Cardinal.succ_aleph0, Cardinal.lift_succ, Cardinal.lift_aleph0, Cardinal.succ_aleph0]
    exact hlift ▸ Cardinal.lift_le.2 hle
  · exact .inr (by rw [heq, Cardinal.lift_continuum])

end FirstOrder.Language.Theory
