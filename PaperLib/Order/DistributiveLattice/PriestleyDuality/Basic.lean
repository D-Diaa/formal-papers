module

public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Topology.Order.Nachbin

/-!
# Priestley Duality for Bounded Distributive Lattices

This module develops general Priestley duality between bounded distributive lattices and compact
partially ordered Priestley spaces under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Order.PriestleySpectrum`, `PaperLib.Order.PriestleySpectrum.basicSet`,
  `PaperLib.Order.PriestleySpectrum.indicator`,
  `PaperLib.Order.PriestleySpectrum.instTopologicalSpace`,
  `PaperLib.Order.PriestleySpectrum.basicClopenUpper`: prime filter spectrum of a bounded
  distributive lattice `D`, ordered by inclusion and topologized via indicator maps into
  `D → Bool`, together with basic clopen upper sets.
- `PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIso`: algebraic Priestley representation
  `D ≃o ClopenUpperSet (PaperLib.Order.PriestleySpectrum D)` sending `a` to `basicClopenUpper a`.
- `PaperLib.ContinuousOrderHom.comapClopenUpperSet`, `PaperLib.Order.PriestleySpectrum.comap`:
  contravariant pullback functors on clopen upper sets and prime filter spectra.
- `PaperLib.PriestleySpace.evalSpectrum`, `PaperLib.PriestleySpace.evalOrderIso`,
  `PaperLib.PriestleySpace.evalHomeomorph`: spatial evaluation map and spatial Priestley duality
  isomorphisms for compact Priestley spaces.
- `PaperLib.PriestleySpace.orderIsoOfContinuousBijective`,
  `PaperLib.PriestleySpace.homeomorphOfContinuousBijective`,
  `PaperLib.PriestleySpace.clopenUpperSetOrderIsoOfContinuousBijective`,
  `PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIsoOfContinuousBijective`: continuous
  order-embedding bijection lifting to homeomorphisms and clopen-upper-set order isomorphisms.
- `PaperLib.ClopenUpperSet.orderIsoClopensOfDiscreteOrder`,
  `PaperLib.Order.PriestleySpectrum.clopensOrderIso`: Boolean specialization identifying
  clopen upper sets on discrete-ordered spaces with clopen sets (`B ≃o TopologicalSpace.Clopens`).

## Main results

- `PaperLib.Order.PriestleySpectrum.nonempty_iff_nontrivial`,
  `PaperLib.Order.PriestleySpectrum.basicSet_injective`,
  `PaperLib.Order.PriestleySpectrum.isClopen_basicSet`,
  `PaperLib.Order.PriestleySpectrum.priestleyTopology_eq_generateFrom`,
  `PaperLib.Order.PriestleySpectrum.isClosedEmbedding_indicator`,
  `PaperLib.Order.PriestleySpectrum.instCompactSpace`,
  `PaperLib.Order.PriestleySpectrum.instT2Space`,
  `PaperLib.Order.PriestleySpectrum.instPriestleySpace`: spectral separation, subbasis
  coincidence, closed embedding into `D → Bool`, and compact Hausdorff Priestley structure.
- `PaperLib.Order.PriestleySpectrum.basicClopenUpper_surjective`,
  `PaperLib.PriestleySpace.evalSpectrum_le_iff`,
  `PaperLib.PriestleySpace.evalSpectrum_surjective`,
  `PaperLib.PriestleySpace.evalSpectrum_bijective`: surjectivity of basic clopen upper sets
  and spatial representation via point evaluation.
- `PaperLib.Order.PriestleySpectrum.le_iff_eq`,
  `PaperLib.Order.PriestleySpectrum.exists_lt_fin3`: discrete dual order on Boolean algebras and
  strict comparability witness in `PaperLib.Order.PriestleySpectrum (Fin 3)`.

## References

- [H. A. Priestley, *Representation of distributive lattices by means of ordered Stone spaces*]
  (1970), Bull. London Math. Soc. **2**(2), 186–190, doi:10.1112/blms/2.2.186.
- [G. Birkhoff, *Rings of sets*][birkhoff1937] (1937), Duke Math. J. **3**(3), 443–454,
  doi:10.1215/S0012-7094-37-00334-X.
- [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Second edition, Cambridge University Press, doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4,
  MR1902334.

## Tags

Priestley duality, prime filter spectrum, Priestley space, distributive lattice, Stone duality
-/

public section

namespace PaperLib

private lemma isOpen_preimage_bool {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by
    ext x; cases h : φ x <;> simp [h]
  rw [hu]
  exact IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

/-! ### Prime filter spectrum of a bounded distributive lattice -/

namespace Order

/-- The Priestley spectrum $\mathrm{Spec}_{\mathrm{P}}(D)$ of a bounded distributive lattice `D`,
whose points are prime order filters on `D` ordered by inclusion and equipped with the Priestley
topology. -/
structure PriestleySpectrum (D : Type*) [DistribLattice D] [BoundedOrder D] where
  /-- The underlying prime order filter on `D`. -/
  toPFilter : _root_.Order.PFilter D
  /-- Primality witness for `toPFilter`. -/
  isPrime' : toPFilter.IsPrime

namespace PriestleySpectrum

section PrimeFilterAPI

variable {D : Type*} [DistribLattice D] [BoundedOrder D]

/-- Automatic `Order.PFilter.IsPrime` instance for `P.toPFilter`. -/
@[expose] instance instIsPrimeToPFilter (P : PriestleySpectrum D) : P.toPFilter.IsPrime :=
  P.isPrime'

/-- `SetLike` membership of lattice elements in points of `PaperLib.Order.PriestleySpectrum D`. -/
instance instSetLike : SetLike (PriestleySpectrum D) D where
  coe P := P.toPFilter
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `PaperLib.Order.PriestleySpectrum D`: `P ≤ Q ↔ ∀ a, a ∈ P → a ∈ Q`.
-/
instance instPartialOrder : PartialOrder (PriestleySpectrum D) :=
  PartialOrder.ofSetLike (PriestleySpectrum D)

/-- Two points of `PaperLib.Order.PriestleySpectrum D` are equal iff they contain the same elements
of `D`. -/
@[ext] theorem ext {P Q : PriestleySpectrum D} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q :=
  SetLike.ext h

/-- Membership in `⟨F, hF⟩ : PaperLib.Order.PriestleySpectrum D` coincides with membership in `F`.
-/
@[simp, grind =] lemma mem_mk_iff {F : _root_.Order.PFilter D} {hF : F.IsPrime} {a : D} :
    a ∈ (⟨F, hF⟩ : PriestleySpectrum D) ↔ a ∈ F := Iff.rfl

/-- Membership in `P.toPFilter` coincides with membership in `P`. -/
@[simp, grind =] lemma mem_toPFilter_iff {P : PriestleySpectrum D} {a : D} :
    a ∈ P.toPFilter ↔ a ∈ P := Iff.rfl

/-- Order comparison of underlying order filters coincides with the inclusion order. -/
@[simp, grind =] lemma toPFilter_le_iff {P Q : PriestleySpectrum D} :
    P.toPFilter ≤ Q.toPFilter ↔ P ≤ Q := Iff.rfl

/-- Inclusion characterization of the partial order on `PaperLib.Order.PriestleySpectrum D`. -/
lemma le_iff_forall_mem {P Q : PriestleySpectrum D} : P ≤ Q ↔ ∀ a, a ∈ P → a ∈ Q := Iff.rfl

/-- Every point of `PaperLib.Order.PriestleySpectrum D` contains `⊤`. -/
@[simp] lemma top_mem (P : PriestleySpectrum D) : (⊤ : D) ∈ P := P.toPFilter.top_mem

/-- No point of `PaperLib.Order.PriestleySpectrum D` contains `⊥`. -/
@[simp] lemma bot_notMem (P : PriestleySpectrum D) : (⊥ : D) ∉ P := P.toPFilter.bot_notMem

/-- A point of `PaperLib.Order.PriestleySpectrum D` contains `a ⊓ b` iff it contains both `a` and
`b`. -/
@[simp, grind =] lemma inf_mem_iff {P : PriestleySpectrum D} {a b : D} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := P.toPFilter.inf_mem_iff

/-- A point of `PaperLib.Order.PriestleySpectrum D` contains `a ⊔ b` iff it contains `a` or `b`. -/
@[simp, grind =] lemma sup_mem_iff {P : PriestleySpectrum D} {a b : D} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := _root_.Order.PFilter.sup_mem_iff

/-- Upward closure of membership in a point of `PaperLib.Order.PriestleySpectrum D`. -/
lemma mem_of_le {P : PriestleySpectrum D} {a b : D} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

/-- A point of `PaperLib.Order.PriestleySpectrum D` contains `s.inf f` iff it contains `f i` for all
`i ∈ s`. -/
@[grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → D}
    {P : PriestleySpectrum D} : s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ h => simp [h]

/-- A point of `PaperLib.Order.PriestleySpectrum D` contains `s.sup f` iff it contains `f i` for
some `i ∈ s`. -/
@[grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → D}
    {P : PriestleySpectrum D} : s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ h => simp [h]

/-- `PaperLib.Order.PriestleySpectrum D` is nonempty iff the bounded distributive lattice `D` is
nontrivial. -/
theorem nonempty_iff_nontrivial : Nonempty (PriestleySpectrum D) ↔ Nontrivial D := by
  refine ⟨fun ⟨P⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ P.bot_notMem (h ▸ P.top_mem)⟩⟩, fun _ ↦ ?_⟩
  have hnotle : ¬ (⊤ : D) ≤ ⊥ := fun hle ↦ top_ne_bot (le_bot_iff.mp hle)
  obtain ⟨P, hP, -, -⟩ := _root_.Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnotle
  exact ⟨⟨P, hP⟩⟩

end PrimeFilterAPI

/-! ### Basic sets, indicator embedding, compactness, and Priestley topology -/

section SpectrumTopology

variable {D : Type*} [DistribLattice D] [BoundedOrder D]

/-- Basic Priestley set $\widehat{a} = \{P \in \mathrm{Spec}_{\mathrm{P}}(D) \mid a \in P\}$. -/
@[expose] def basicSet (a : D) : Set (PriestleySpectrum D) := {P | a ∈ P}

/-- Definitional unfolding of `PaperLib.Order.PriestleySpectrum.basicSet`. -/
lemma basicSet_def (a : D) : basicSet a = {P : PriestleySpectrum D | a ∈ P} := rfl

/-- Membership in `basicSet a` is equivalent to `a ∈ P`. -/
@[simp, grind =] lemma mem_basicSet_iff {a : D} {P : PriestleySpectrum D} :
    P ∈ basicSet a ↔ a ∈ P := Iff.rfl

/-- `basicSet ⊤` is the whole spectrum. -/
@[simp, grind =] lemma basicSet_top : basicSet (⊤ : D) = Set.univ := by ext P; simp

/-- `basicSet ⊥` is the empty set. -/
@[simp, grind =] lemma basicSet_bot : basicSet (⊥ : D) = ∅ := by ext P; simp

/-- `basicSet` converts binary meets into intersections. -/
@[simp, grind =] lemma basicSet_inf (a b : D) : basicSet (a ⊓ b) = basicSet a ∩ basicSet b := by
  ext P; simp

/-- `basicSet` converts binary joins into unions. -/
@[simp, grind =] lemma basicSet_sup (a b : D) : basicSet (a ⊔ b) = basicSet a ∪ basicSet b := by
  ext P; simp

/-- `basicSet` converts finite meets into finite intersections. -/
@[simp, grind =] lemma basicSet_finsetInf {ι : Type*} (s : Finset ι) (f : ι → D) :
    basicSet (s.inf f) = ⋂ i ∈ s, basicSet (f i) := by
  ext P; simp [finsetInf_mem_iff]

/-- `basicSet` converts finite joins into finite unions. -/
@[simp, grind =] lemma basicSet_finsetSup {ι : Type*} (s : Finset ι) (f : ι → D) :
    basicSet (s.sup f) = ⋃ i ∈ s, basicSet (f i) := by
  ext P; simp [finsetSup_mem_iff]

/-- Inclusion of basic sets coincides with the lattice order on `D`. -/
@[simp, grind =] theorem basicSet_subset_iff {a b : D} : basicSet a ⊆ basicSet b ↔ a ≤ b :=
  ⟨fun h ↦ _root_.Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    fun hab _ ha ↦ mem_of_le hab ha⟩

/-- `PaperLib.Order.PriestleySpectrum.basicSet` is injective. -/
theorem basicSet_injective : Function.Injective (basicSet (D := D)) :=
  fun _ _ h ↦ le_antisymm (basicSet_subset_iff.mp h.subset) (basicSet_subset_iff.mp h.superset)

/-- Every basic set `basicSet a` is upward closed in `PaperLib.Order.PriestleySpectrum D`. -/
theorem isUpperSet_basicSet (a : D) : IsUpperSet (basicSet a) := fun _ _ hPQ haP ↦ hPQ haP

/-- Characteristic indicator map embedding `PaperLib.Order.PriestleySpectrum D` into `D → Bool`.
-/
noncomputable def indicator (P : PriestleySpectrum D) (a : D) : Bool := by
  classical exact decide (a ∈ P)

/-- Definitional unfolding of `PaperLib.Order.PriestleySpectrum.indicator`. -/
lemma indicator_def (P : PriestleySpectrum D) (a : D) :
    P.indicator a = @decide (a ∈ P) (Classical.propDecidable (a ∈ P)) := by classical rfl

/-- `P.indicator a = true` iff `a ∈ P`. -/
@[simp, grind =] lemma indicator_eq_true_iff {P : PriestleySpectrum D} {a : D} :
    P.indicator a = true ↔ a ∈ P := by classical simp [indicator]

/-- `P.indicator a = false` iff `a ∉ P`. -/
@[simp, grind =] lemma indicator_eq_false_iff {P : PriestleySpectrum D} {a : D} :
    P.indicator a = false ↔ a ∉ P := by classical simp [indicator]

/-- `PaperLib.Order.PriestleySpectrum.indicator` is injective. -/
theorem indicator_injective : Function.Injective (indicator (D := D)) := fun _ _ h ↦
  ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Priestley topology on `PaperLib.Order.PriestleySpectrum D`, induced from `D → Bool` along
`indicator`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PriestleySpectrum D) :=
  TopologicalSpace.induced indicator Pi.topologicalSpace

/-- Continuity of `PaperLib.Order.PriestleySpectrum.indicator` with respect to the Priestley
topology. -/
theorem continuous_indicator : Continuous (indicator (D := D)) := continuous_induced_dom

/-- Every basic set `basicSet a` is clopen in `PaperLib.Order.PriestleySpectrum D`. -/
theorem isClopen_basicSet (a : D) : IsClopen (basicSet a) := by
  have heq : basicSet a = indicator ⁻¹' ((fun g : D → Bool ↦ g a) ⁻¹' {true}) := by ext P; simp
  exact heq ▸ (isClopen_discrete {true}).preimage ((continuous_apply a).comp continuous_indicator)

/-- The induced Priestley topology on `PaperLib.Order.PriestleySpectrum D` coincides with the
topology generated by the subbasis
$\{\widehat{a}, \mathrm{Spec}_{\mathrm{P}}(D) \setminus \widehat{a} \mid a \in D\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (PriestleySpectrum D)) =
      TopologicalSpace.generateFrom
        ({s | ∃ a : D, s = basicSet a} ∪ {s | ∃ a : D, s = (basicSet a)ᶜ}) := by
  let sub : Set (Set (PriestleySpectrum D)) :=
    {s | ∃ a : D, s = basicSet a} ∪ {s | ∃ a : D, s = (basicSet a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (isClopen_basicSet a).isOpen
    · exact (isClopen_basicSet a).compl.isOpen
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : D, TopologicalSpace.induced (fun g : D → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]
    intro a
    rw [induced_compose, TopologicalSpace.le_def]
    intro s hs
    obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    have ht : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = true} := by
      have heq : {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = true} =
          basicSet a := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    have hf : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = false} := by
      have heq : {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = false} =
          (basicSet a)ᶜ := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    exact @isOpen_preimage_bool _ (TopologicalSpace.generateFrom sub) _ ht hf u

/-- Bundled basic clopen upper set
$\widehat{a} \in \mathcal{O}_\uparrow(\mathrm{Spec}_{\mathrm{P}}(D))$. -/
@[expose] noncomputable def basicClopenUpper (a : D) : ClopenUpperSet (PriestleySpectrum D) :=
  ClopenUpperSet.ofIsClopen (basicSet a) (isClopen_basicSet a) (isUpperSet_basicSet a)

/-- Definitional unfolding of `PaperLib.Order.PriestleySpectrum.basicClopenUpper`. -/
lemma basicClopenUpper_def (a : D) :
    basicClopenUpper a =
      ClopenUpperSet.ofIsClopen (basicSet a) (isClopen_basicSet a) (isUpperSet_basicSet a) :=
  rfl

/-- Underlying set of `basicClopenUpper a` is `basicSet a`. -/
@[simp, grind =] lemma coe_basicClopenUpper (a : D) :
    (basicClopenUpper a : Set (PriestleySpectrum D)) = basicSet a := rfl

/-- Membership characterization for `PaperLib.Order.PriestleySpectrum.basicClopenUpper a`. -/
@[simp, grind =] lemma mem_basicClopenUpper_iff {a : D} {P : PriestleySpectrum D} :
    P ∈ basicClopenUpper a ↔ a ∈ P := Iff.rfl

/-- `PaperLib.Order.PriestleySpectrum.basicClopenUpper` preserves and reflects the lattice order on
`D`. -/
@[simp, grind =] theorem basicClopenUpper_le_iff {a b : D} :
    basicClopenUpper a ≤ basicClopenUpper b ↔ a ≤ b :=
  basicSet_subset_iff

/-- `PaperLib.Order.PriestleySpectrum.basicClopenUpper` is injective. -/
theorem basicClopenUpper_injective : Function.Injective (basicClopenUpper (D := D)) :=
  fun _ _ h ↦ basicSet_injective (congrArg SetLike.coe h)

/-- `basicClopenUpper` preserves `⊤`. -/
@[simp] lemma basicClopenUpper_top : basicClopenUpper (⊤ : D) = ⊤ := SetLike.ext' basicSet_top

/-- `basicClopenUpper` preserves `⊥`. -/
@[simp] lemma basicClopenUpper_bot : basicClopenUpper (⊥ : D) = ⊥ := SetLike.ext' basicSet_bot

/-- `basicClopenUpper` preserves binary meets. -/
@[simp] lemma basicClopenUpper_inf (a b : D) :
    basicClopenUpper (a ⊓ b) = basicClopenUpper a ⊓ basicClopenUpper b :=
  SetLike.ext' (basicSet_inf a b)

/-- `basicClopenUpper` preserves binary joins. -/
@[simp] lemma basicClopenUpper_sup (a b : D) :
    basicClopenUpper (a ⊔ b) = basicClopenUpper a ⊔ basicClopenUpper b :=
  SetLike.ext' (basicSet_sup a b)

private def indicatorConstraintSet : Set (D → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : D) (b : D), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : D) (b : D), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (D := D)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : D)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : D)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : D → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : D → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (D := D)) = indicatorConstraintSet (D := D) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : D, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : D, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : _root_.Order.PFilter D := _root_.Order.IsPFilter.toPFilter <|
      _root_.Order.IsPFilter.of_def (F := {a : D | g a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, show g (a ⊓ b) = true by rw [hinf', ha, hb]; rfl,
          inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ show g b = true by
          rw [← congrArg g (sup_eq_right.mpr hab), hsup', ha, Bool.true_or])
    have hPrime : F.IsPrime := ⟨{
      IsLowerSet := fun a b hba ha hb ↦ ha (show g a = true by
        rw [← congrArg g (sup_eq_right.mpr hba), hsup', show g b = true from hb, Bool.true_or])
      Nonempty := ⟨⊥, fun h ↦ Bool.false_ne_true (hbot.symm.trans h)⟩
      Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦
        ((Bool.or_eq_true (g a) (g b)).mp ((hsup' a b).symm.trans hab)).elim ha hb,
        le_sup_left, le_sup_right⟩ }⟩
    exact ⟨⟨F, hPrime⟩, funext fun a ↦
      Bool.eq_iff_iff.mpr (indicator_eq_true_iff (P := ⟨F, hPrime⟩) (a := a))⟩

/-- `PaperLib.Order.PriestleySpectrum.indicator` is a closed topological embedding into `D → Bool`.
-/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (D := D)) where
  eq_induced := rfl
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (D := D)) ▸ isClosed_indicatorConstraintSet (D := D)

/-- Compactness of `PaperLib.Order.PriestleySpectrum D` (via Tychonoff compactness of `D → Bool`).
-/
instance instCompactSpace : CompactSpace (PriestleySpectrum D) :=
  isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `PaperLib.Order.PriestleySpectrum D`. -/
instance instT2Space : T2Space (PriestleySpectrum D) :=
  isClosedEmbedding_indicator.t2Space

/-- Priestley separation on `PaperLib.Order.PriestleySpectrum D`: whenever `¬ P ≤ Q`, some clopen
upper set `basicSet a` contains `P` and omits `Q`. -/
instance instPriestleySpace : _root_.PriestleySpace (PriestleySpectrum D) where
  priestley {P Q} hnot := by
    have hex : ∃ a ∈ P, a ∉ Q := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicSet a, isClopen_basicSet a, isUpperSet_basicSet a, haP, haQ⟩

end SpectrumTopology

/-! ### Algebraic Priestley representation -/

section Representation

variable {D : Type*} [DistribLattice D] [BoundedOrder D]

/-- Surjectivity of `PaperLib.Order.PriestleySpectrum.basicClopenUpper` onto all clopen upper sets
of `PaperLib.Order.PriestleySpectrum D`. -/
theorem basicClopenUpper_surjective : Function.Surjective (basicClopenUpper (D := D)) := by
  intro U
  let Uc : Set (PriestleySpectrum D) := (U : Set (PriestleySpectrum D))ᶜ
  have hpoint : ∀ p : U, ∃ c : D, p.1 ∈ basicSet c ∧ basicSet c ⊆ U := fun p ↦ by
    have hsep : ∀ q : Uc, ∃ a : D, a ∈ p.1 ∧ a ∉ q.1 := fun q ↦ by
      have hnotle : ¬ p.1 ≤ q.1 := fun hpq ↦ q.2 (U.upper hpq p.2)
      by_contra hall; push Not at hall; exact hnotle hall
    choose a ha_mem ha_notMem using hsep
    obtain ⟨s, hs⟩ := U.isClopen.compl.isClosed.isCompact.elim_finite_subcover
      (fun q : Uc ↦ (basicSet (a q))ᶜ) (fun q ↦ (isClopen_basicSet (a q)).compl.isOpen)
      (fun Q hQ ↦ Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, ha_notMem ⟨Q, hQ⟩⟩)
    refine ⟨s.inf a, finsetInf_mem_iff.mpr fun q _ ↦ ha_mem q, fun Q hQ ↦ ?_⟩
    by_contra hQU
    obtain ⟨q, hqs, hQa⟩ := Set.mem_iUnion₂.mp (hs hQU)
    exact hQa (finsetInf_mem_iff.mp hQ q hqs)
  choose c hc_mem hc_sub using hpoint
  obtain ⟨t, ht⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun p : U ↦ basicSet (c p)) (fun p ↦ (isClopen_basicSet (c p)).isOpen)
    (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hc_mem ⟨P, hP⟩⟩)
  refine ⟨t.sup c, ?_⟩
  ext P
  simp only [coe_basicClopenUpper, mem_basicSet_iff, finsetSup_mem_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, _, hPc⟩ ↦ hc_sub p hPc, fun hPU ↦ by
    obtain ⟨p, hpt, hPc⟩ := Set.mem_iUnion₂.mp (ht hPU); exact ⟨p, hpt, hPc⟩⟩

variable (D) in
/-- Algebraic Priestley representation: every bounded distributive lattice `D` is order-isomorphic
to `ClopenUpperSet (PaperLib.Order.PriestleySpectrum D)` via $a \mapsto \widehat{a}$. -/
@[expose] noncomputable def clopenUpperSetOrderIso :
    D ≃o ClopenUpperSet (PriestleySpectrum D) where
  toEquiv := Equiv.ofBijective basicClopenUpper
    ⟨basicClopenUpper_injective, basicClopenUpper_surjective⟩
  map_rel_iff' := basicClopenUpper_le_iff

/-- Forward evaluation of `PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIso D` equals
`basicClopenUpper`. -/
@[simp, grind =] lemma clopenUpperSetOrderIso_apply (a : D) :
    clopenUpperSetOrderIso D a = basicClopenUpper a := rfl

/-- Underlying set of `PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIso D a` is
`basicSet a`. -/
@[grind =] lemma coe_clopenUpperSetOrderIso_apply (a : D) :
    (clopenUpperSetOrderIso D a : Set (PriestleySpectrum D)) = basicSet a := rfl

/-- Membership characterization for `PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIso D a`.
-/
@[grind =] lemma mem_clopenUpperSetOrderIso_iff {a : D} {P : PriestleySpectrum D} :
    P ∈ clopenUpperSetOrderIso D a ↔ a ∈ P := Iff.rfl

/-- Membership characterization for
`(PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIso D).symm`. -/
@[simp, grind =] lemma mem_clopenUpperSetOrderIso_symm_iff
    {U : ClopenUpperSet (PriestleySpectrum D)} {P : PriestleySpectrum D} :
    (clopenUpperSetOrderIso D).symm U ∈ P ↔ P ∈ U := by
  rw [← mem_basicClopenUpper_iff, ← clopenUpperSetOrderIso_apply, OrderIso.apply_symm_apply]

/-- Applying `basicSet` to `(clopenUpperSetOrderIso D).symm U` recovers `U`. -/
@[simp, grind =] lemma basicSet_clopenUpperSetOrderIso_symm
    (U : ClopenUpperSet (PriestleySpectrum D)) :
    basicSet ((clopenUpperSetOrderIso D).symm U) = (U : Set (PriestleySpectrum D)) := by
  ext P; simp

/-- Applying `basicClopenUpper` to `(clopenUpperSetOrderIso D).symm U` recovers `U`. -/
@[simp, grind =] lemma basicClopenUpper_clopenUpperSetOrderIso_symm
    (U : ClopenUpperSet (PriestleySpectrum D)) :
    basicClopenUpper ((clopenUpperSetOrderIso D).symm U) = U :=
  (clopenUpperSetOrderIso D).apply_symm_apply U

end Representation

end PriestleySpectrum

end Order

/-! ### Contravariant pullbacks -/

namespace ContinuousOrderHom

section ComapClopenUpperSet

variable {X Y Z : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
  [Preorder Z] [TopologicalSpace Z]

/-- Pullback of clopen upper sets along a continuous monotone map `f : X →Co Y` as a bounded
lattice homomorphism `BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X)`. -/
@[expose] def comapClopenUpperSet (f : X →Co Y) :
    BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) :=
  ClopenUpperSet.comap f

/-- Definitional characterization of `PaperLib.ContinuousOrderHom.comapClopenUpperSet`. -/
lemma comapClopenUpperSet_def (f : X →Co Y) (U : ClopenUpperSet Y) :
    comapClopenUpperSet f U = ClopenUpperSet.comap f U := rfl

/-- Underlying set of `comapClopenUpperSet f U` is `f ⁻¹' U`. -/
@[simp, grind =] lemma coe_comapClopenUpperSet (f : X →Co Y) (U : ClopenUpperSet Y) :
    (comapClopenUpperSet f U : Set X) = f ⁻¹' U := rfl

/-- Membership characterization for `PaperLib.ContinuousOrderHom.comapClopenUpperSet`. -/
@[simp, grind =] lemma mem_comapClopenUpperSet_iff {f : X →Co Y} {U : ClopenUpperSet Y} {x : X} :
    x ∈ comapClopenUpperSet f U ↔ f x ∈ U := Iff.rfl

/-- Clopen-upper pullback along the identity map is the identity bounded lattice homomorphism. -/
@[simp, grind =] lemma comapClopenUpperSet_id :
    comapClopenUpperSet (_root_.ContinuousOrderHom.id X) =
      BoundedLatticeHom.id (ClopenUpperSet X) :=
  rfl

/-- Contravariant functoriality of `PaperLib.ContinuousOrderHom.comapClopenUpperSet` under
composition. -/
@[simp, grind =] lemma comapClopenUpperSet_comp (g : Y →Co Z) (f : X →Co Y) :
    comapClopenUpperSet (g.comp f) = (comapClopenUpperSet f).comp (comapClopenUpperSet g) :=
  rfl

end ComapClopenUpperSet

end ContinuousOrderHom

namespace Order

namespace PriestleySpectrum

section Comap

variable {D E F : Type*} [DistribLattice D] [BoundedOrder D] [DistribLattice E] [BoundedOrder E]
  [DistribLattice F] [BoundedOrder F]

/-- Contravariant spectral pullback
$h^* : \mathrm{Spec}_{\mathrm{P}}(E) \to \mathrm{Spec}_{\mathrm{P}}(D)$ induced by a bounded
lattice homomorphism $h : D \to E$, sending $P \mapsto h^{-1}(P)$ as a `ContinuousOrderHom`. -/
@[expose] def comap (h : BoundedLatticeHom D E) :
    _root_.ContinuousOrderHom (PriestleySpectrum E) (PriestleySpectrum D) where
  toFun P :=
    { toPFilter := _root_.Order.IsPFilter.toPFilter <|
        _root_.Order.IsPFilter.of_def (F := {a : D | h a ∈ P})
          ⟨⊤, show h ⊤ ∈ P by rw [map_top]; exact P.top_mem⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, show h (a ⊓ b) ∈ P by
            rw [map_inf]; exact P.toPFilter.inf_mem ha hb, inf_le_left, inf_le_right⟩)
          (fun {a b} hab ha ↦ P.mem_of_le (OrderHomClass.mono h hab) ha)
      isPrime' := by
        rw [_root_.Order.PFilter.isPrime_iff]
        refine ⟨fun _ _ hba hb ha ↦ hb (P.mem_of_le (OrderHomClass.mono h hba) ha),
          ⟨⊥, fun hbot : h ⊥ ∈ P ↦ P.bot_notMem (by rwa [map_bot] at hbot)⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab : h (a ⊔ b) ∈ P ↦ ?_, le_sup_left, le_sup_right⟩⟩
        rw [map_sup, sup_mem_iff] at hab
        exact hab.elim ha hb }
  monotone' _ _ hPQ _ ha := hPQ ha
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun a : D ↦ ?_)
    have hfn : (fun P : PriestleySpectrum E ↦
        @decide (h a ∈ P) (Classical.propDecidable (h a ∈ P))) =
        (fun g : E → Bool ↦ g (h a)) ∘ indicator := by
      funext P
      classical
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (indicator_eq_true_iff (P := P) (a := h a)).symm
    change Continuous (fun P : PriestleySpectrum E ↦
      @decide (h a ∈ P) (Classical.propDecidable (h a ∈ P)))
    exact hfn ▸ (continuous_apply (h a)).comp continuous_indicator

/-- Definitional characterization of `PaperLib.Order.PriestleySpectrum.comap` via its underlying
carrier. -/
lemma comap_def (h : BoundedLatticeHom D E) (P : PriestleySpectrum E) :
    ((comap h P : PriestleySpectrum D) : Set D) = h ⁻¹' (P : Set E) := rfl

/-- Membership characterization for `PaperLib.Order.PriestleySpectrum.comap`. -/
@[simp, grind =] lemma mem_comap {h : BoundedLatticeHom D E} {P : PriestleySpectrum E} {a : D} :
    a ∈ comap h P ↔ h a ∈ P := Iff.rfl

/-- Spectral pullback along the identity homomorphism is the identity continuous order map. -/
@[simp, grind =] theorem comap_id :
    comap (BoundedLatticeHom.id D) = _root_.ContinuousOrderHom.id (PriestleySpectrum D) :=
  _root_.ContinuousOrderHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl

/-- Contravariant functoriality of `PaperLib.Order.PriestleySpectrum.comap` under homomorphism
composition. -/
@[simp, grind =] theorem comap_comp (g : BoundedLatticeHom E F) (f : BoundedLatticeHom D E) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  _root_.ContinuousOrderHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl

/-- Preimage of `basicSet a` under `PaperLib.Order.PriestleySpectrum.comap h` is
`basicSet (h a)`. -/
@[simp, grind =] theorem preimage_basicSet_comap (h : BoundedLatticeHom D E) (a : D) :
    comap h ⁻¹' basicSet a = basicSet (h a) := rfl

/-- Pullback of `basicClopenUpper a` along `PaperLib.Order.PriestleySpectrum.comap h` is
`basicClopenUpper (h a)`. -/
@[simp, grind =] lemma comapClopenUpperSet_comap_basicClopenUpper (h : BoundedLatticeHom D E)
    (a : D) :
    ContinuousOrderHom.comapClopenUpperSet (comap h) (basicClopenUpper a) =
      basicClopenUpper (h a) :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Naturality of `clopenUpperSetOrderIso` with respect to
`PaperLib.Order.PriestleySpectrum.comap` and `PaperLib.ContinuousOrderHom.comapClopenUpperSet`. -/
@[grind =] lemma comapClopenUpperSet_comap_clopenUpperSetOrderIso (h : BoundedLatticeHom D E)
    (a : D) :
    ContinuousOrderHom.comapClopenUpperSet (comap h) (clopenUpperSetOrderIso D a) =
      clopenUpperSetOrderIso E (h a) :=
  comapClopenUpperSet_comap_basicClopenUpper h a

end Comap

end PriestleySpectrum

end Order

/-! ### Spatial Priestley duality, continuous bijection lifting, and Boolean specialization -/

namespace PriestleySpace

open PaperLib.Order

section EvalBasic

variable {X : Type*} [Preorder X] [TopologicalSpace X]

/-- Point evaluation $\varepsilon_X(x) = \{U \in \mathcal{O}_\uparrow(X) \mid x \in U\}$ sending a
point of `X` to the prime filter of clopen upper sets containing it. -/
@[expose] def evalSpectrum (x : X) : PriestleySpectrum (ClopenUpperSet X) where
  toPFilter := _root_.Order.IsPFilter.toPFilter <|
    _root_.Order.IsPFilter.of_def (F := {U : ClopenUpperSet X | x ∈ U}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
  isPrime' := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

/-- Definitional characterization of `PaperLib.PriestleySpace.evalSpectrum` via its underlying
carrier. -/
lemma evalSpectrum_def (x : X) :
    ((evalSpectrum x : PriestleySpectrum (ClopenUpperSet X)) : Set (ClopenUpperSet X)) =
      {U | x ∈ U} := rfl

/-- Membership characterization for `PaperLib.PriestleySpace.evalSpectrum x`. -/
@[simp, grind =] lemma mem_evalSpectrum_iff {x : X} {U : ClopenUpperSet X} :
    U ∈ evalSpectrum x ↔ x ∈ U := Iff.rfl

/-- Preimage of `PaperLib.Order.PriestleySpectrum.basicSet U` under `evalSpectrum` is `U`. -/
@[simp, grind =] lemma preimage_evalSpectrum_basicSet (U : ClopenUpperSet X) :
    evalSpectrum ⁻¹' PriestleySpectrum.basicSet U = (U : Set X) := rfl

/-- Point evaluation `PaperLib.PriestleySpace.evalSpectrum` is monotone. -/
lemma monotone_evalSpectrum : Monotone (evalSpectrum (X := X)) :=
  fun _ _ hxy _ hxU ↦ ClopenUpperSet.upper _ hxy hxU

/-- Point evaluation `PaperLib.PriestleySpace.evalSpectrum` is continuous into the Priestley
topology. -/
theorem continuous_evalSpectrum : Continuous (evalSpectrum (X := X)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun U : ClopenUpperSet X ↦ ?_)
  have ht : IsOpen {x : X | (PriestleySpectrum.indicator ∘ evalSpectrum) x U = true} := by
    convert U.isClopen.isOpen using 1; ext x; simp
  have hf : IsOpen {x : X | (PriestleySpectrum.indicator ∘ evalSpectrum) x U = false} := by
    convert U.isClopen.compl.isOpen using 1; ext x; simp
  exact continuous_def.mpr fun u _ ↦ isOpen_preimage_bool ht hf u

/-- `PaperLib.PriestleySpace.evalSpectrum` preserves and reflects the preorder on any Priestley
space. -/
@[simp, grind =] theorem evalSpectrum_le_iff [_root_.PriestleySpace X] {x y : X} :
    evalSpectrum x ≤ evalSpectrum y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ monotone_evalSpectrum hxy⟩
  by_contra hnot
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hnot
  exact hyU (@h (ClopenUpperSet.ofIsClopen U hUcl hUup) hxU)

/-- Compactness surjectivity: on any compact preordered space, every prime filter of
`ClopenUpperSet X` is realized by point evaluation `evalSpectrum x`. -/
theorem evalSpectrum_surjective [CompactSpace X] :
    Function.Surjective (evalSpectrum (X := X)) := by
  intro P
  by_contra hno; push Not at hno
  let Pos := {U : ClopenUpperSet X // U ∈ P}
  let Neg := {V : ClopenUpperSet X // V ∉ P}
  let cover : Pos ⊕ Neg → Set X := Sum.elim (fun u ↦ (u.1 : Set X)ᶜ) (fun v ↦ (v.1 : Set X))
  have hopen : ∀ i : Pos ⊕ Neg, IsOpen (cover i) := by
    rintro (u | v); exacts [u.1.isClopen.compl.isOpen, v.1.isClopen.isOpen]
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : Pos ⊕ Neg, cover i := fun x _ ↦ by
    have hdiff : ∃ W : ClopenUpperSet X, ¬ (x ∈ W ↔ W ∈ P) := by
      by_contra hall; push Not at hall; exact hno x (PriestleySpectrum.ext hall)
    obtain ⟨W, hW⟩ := hdiff
    by_cases hWP : W ∈ P
    · exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨W, hWP⟩, fun hx ↦ hW ⟨fun _ ↦ hWP, fun _ ↦ hx⟩⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨W, hWP⟩,
        Classical.not_not.mp fun hx ↦ hW ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hWP⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover cover hopen hcov
  classical
  let sPos : Finset Pos := t.preimage Sum.inl Sum.inl_injective.injOn
  let sNeg : Finset Neg := t.preimage Sum.inr Sum.inr_injective.injOn
  let U₀ : ClopenUpperSet X := sPos.inf Subtype.val
  let V₀ : ClopenUpperSet X := sNeg.sup Subtype.val
  have hU₀P : U₀ ∈ P := PriestleySpectrum.finsetInf_mem_iff.mpr fun u _ ↦ u.2
  have hV₀P : V₀ ∉ P := fun h ↦ by
    obtain ⟨v, -, hvP⟩ := PriestleySpectrum.finsetSup_mem_iff.mp h; exact v.2 hvP
  have hUV : U₀ ≤ V₀ := fun x hxU₀ ↦ by
    obtain ⟨u | v, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    · exact False.elim (hxi (ClopenUpperSet.mem_finsetInf_iff.mp hxU₀ u
        (Finset.mem_preimage.mpr hit)))
    · exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨v, Finset.mem_preimage.mpr hit, hxi⟩
  exact hV₀P (P.mem_of_le hUV hU₀P)

end EvalBasic

section SpatialDuality

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [_root_.PriestleySpace X]

/-- Point evaluation `PaperLib.PriestleySpace.evalSpectrum` is injective on any partially ordered
Priestley space. -/
theorem evalSpectrum_injective : Function.Injective (evalSpectrum (X := X)) :=
  fun _ _ h ↦ le_antisymm (evalSpectrum_le_iff.mp h.le) (evalSpectrum_le_iff.mp h.ge)

variable [CompactSpace X]

/-- `PaperLib.PriestleySpace.evalSpectrum` is bijective on any compact partially ordered Priestley
space. -/
theorem evalSpectrum_bijective : Function.Bijective (evalSpectrum (X := X)) :=
  ⟨evalSpectrum_injective, evalSpectrum_surjective⟩

variable (X) in
/-- Spatial Priestley duality (order component): every compact partially ordered Priestley space `X`
is order-isomorphic via `evalSpectrum` to `PaperLib.Order.PriestleySpectrum (ClopenUpperSet X)`.
-/
@[expose] noncomputable def evalOrderIso : X ≃o PriestleySpectrum (ClopenUpperSet X) where
  toEquiv := Equiv.ofBijective evalSpectrum evalSpectrum_bijective
  map_rel_iff' := evalSpectrum_le_iff

variable (X) in
/-- Spatial Priestley duality (topological component): `evalSpectrum` is a homeomorphism from any
compact partially ordered Priestley space `X` onto
`PaperLib.Order.PriestleySpectrum (ClopenUpperSet X)`. -/
@[expose] noncomputable def evalHomeomorph : X ≃ₜ PriestleySpectrum (ClopenUpperSet X) where
  toEquiv := (evalOrderIso X).toEquiv
  continuous_toFun := continuous_evalSpectrum
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (evalOrderIso X).toEquiv)
      continuous_evalSpectrum

/-- Evaluation of `PaperLib.PriestleySpace.evalOrderIso X` equals `evalSpectrum`. -/
@[simp, grind =] lemma evalOrderIso_apply (x : X) : evalOrderIso X x = evalSpectrum x := rfl

/-- Evaluation of `PaperLib.PriestleySpace.evalHomeomorph X` equals `evalSpectrum`. -/
@[simp, grind =] lemma evalHomeomorph_apply (x : X) : evalHomeomorph X x = evalSpectrum x := rfl

/-- The inverse of `evalHomeomorph X` coincides pointwise with `(evalOrderIso X).symm`. -/
@[grind =] lemma evalHomeomorph_symm_eq_evalOrderIso_symm
    (P : PriestleySpectrum (ClopenUpperSet X)) :
    (evalHomeomorph X).symm P = (evalOrderIso X).symm P := rfl

/-- Applying `evalSpectrum` to `(evalHomeomorph X).symm P` recovers `P`. -/
@[simp, grind =] lemma evalSpectrum_evalHomeomorph_symm
    (P : PriestleySpectrum (ClopenUpperSet X)) :
    evalSpectrum ((evalHomeomorph X).symm P) = P :=
  (evalHomeomorph X).apply_symm_apply P

/-- Applying `(evalHomeomorph X).symm` to `evalSpectrum x` recovers `x`. -/
@[simp, grind =] lemma evalHomeomorph_symm_evalSpectrum (x : X) :
    (evalHomeomorph X).symm (evalSpectrum x) = x :=
  (evalHomeomorph X).symm_apply_apply x

/-- Membership characterization for `(evalOrderIso X).symm P`. -/
@[simp, grind =] lemma mem_evalOrderIso_symm_iff
    {P : PriestleySpectrum (ClopenUpperSet X)} {U : ClopenUpperSet X} :
    (evalOrderIso X).symm P ∈ U ↔ U ∈ P := by
  rw [← mem_evalSpectrum_iff, ← evalOrderIso_apply, OrderIso.apply_symm_apply]

end SpatialDuality

end PriestleySpace

section BijectionLifting

namespace PriestleySpace

section OrderBijection

variable {X Y : Type*} [Preorder X] [Preorder Y]

/-- Any bijective order-embedding `θ : X → Y` induces an order isomorphism `X ≃o Y`. -/
@[expose] noncomputable def orderIsoOfContinuousBijective (θ : X → Y) (hbij : Function.Bijective θ)
    (hle : ∀ x₁ x₂ : X, θ x₁ ≤ θ x₂ ↔ x₁ ≤ x₂) : X ≃o Y where
  toEquiv := Equiv.ofBijective θ hbij
  map_rel_iff' := hle _ _

/-- Forward evaluation of `PaperLib.PriestleySpace.orderIsoOfContinuousBijective`. -/
@[simp, grind =] lemma orderIsoOfContinuousBijective_apply (θ : X → Y)
    (hbij : Function.Bijective θ) (hle : ∀ x₁ x₂ : X, θ x₁ ≤ θ x₂ ↔ x₁ ≤ x₂) (x : X) :
    orderIsoOfContinuousBijective θ hbij hle x = θ x := rfl

end OrderBijection

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [_root_.PriestleySpace Y]

/-- Every continuous bijection from a compact space `X` onto a partially ordered Priestley space
`Y` is a homeomorphism `X ≃ₜ Y`. -/
@[expose] noncomputable def homeomorphOfContinuousBijective (θ : X → Y) (hcont : Continuous θ)
    (hbij : Function.Bijective θ) : X ≃ₜ Y :=
  let e : X ≃ Y := Equiv.ofBijective θ hbij
  { toEquiv := e
    continuous_toFun := hcont
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e) hcont }

/-- Forward evaluation of `PaperLib.PriestleySpace.homeomorphOfContinuousBijective`. -/
@[simp, grind =] lemma homeomorphOfContinuousBijective_apply (θ : X → Y) (hcont : Continuous θ)
    (hbij : Function.Bijective θ) (x : X) :
    homeomorphOfContinuousBijective θ hcont hbij x = θ x := rfl

/-- Every continuous bijective order-embedding `θ : X → Y` from a compact preordered space `X` onto
a partially ordered Priestley space `Y` induces an order isomorphism
`ClopenUpperSet Y ≃o ClopenUpperSet X` via preimage `V ↦ θ ⁻¹' V`. -/
@[expose] noncomputable def clopenUpperSetOrderIsoOfContinuousBijective [Preorder X] (θ : X → Y)
    (hcont : Continuous θ) (hbij : Function.Bijective θ)
    (hle : ∀ x₁ x₂ : X, θ x₁ ≤ θ x₂ ↔ x₁ ≤ x₂) :
    ClopenUpperSet Y ≃o ClopenUpperSet X where
  toFun V := ClopenUpperSet.ofIsClopen (θ ⁻¹' V) (V.isClopen.preimage hcont)
    (fun x₁ x₂ hx₁₂ hx₁ ↦ V.upper ((hle x₁ x₂).mpr hx₁₂) hx₁)
  invFun U := ClopenUpperSet.ofIsClopen
    ((homeomorphOfContinuousBijective θ hcont hbij).symm ⁻¹' U)
    (U.isClopen.preimage (homeomorphOfContinuousBijective θ hcont hbij).symm.continuous)
    (fun y₁ y₂ hy₁₂ hy₁ ↦ U.upper ((hle
      ((homeomorphOfContinuousBijective θ hcont hbij).symm y₁)
      ((homeomorphOfContinuousBijective θ hcont hbij).symm y₂)).mp <| by
      rw [← homeomorphOfContinuousBijective_apply θ hcont hbij,
        ← homeomorphOfContinuousBijective_apply θ hcont hbij,
        Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      exact hy₁₂) hy₁)
  left_inv V := SetLike.ext fun y ↦ by
    change θ ((homeomorphOfContinuousBijective θ hcont hbij).symm y) ∈ V ↔ y ∈ V
    rw [← homeomorphOfContinuousBijective_apply θ hcont hbij, Homeomorph.apply_symm_apply]
  right_inv U := SetLike.ext fun x ↦ by
    change (homeomorphOfContinuousBijective θ hcont hbij).symm (θ x) ∈ U ↔ x ∈ U
    rw [← homeomorphOfContinuousBijective_apply θ hcont hbij, Homeomorph.symm_apply_apply]
  map_rel_iff' {V₁ V₂} :=
    ⟨fun h y hy₁ ↦ by
      have hy₁' : θ ((homeomorphOfContinuousBijective θ hcont hbij).symm y) ∈ V₁ := by
        rw [← homeomorphOfContinuousBijective_apply θ hcont hbij, Homeomorph.apply_symm_apply]
        exact hy₁
      have hy₂ := @h ((homeomorphOfContinuousBijective θ hcont hbij).symm y) hy₁'
      change θ ((homeomorphOfContinuousBijective θ hcont hbij).symm y) ∈ V₂ at hy₂
      rwa [← homeomorphOfContinuousBijective_apply θ hcont hbij,
        Homeomorph.apply_symm_apply] at hy₂,
      fun h _ hx ↦ h hx⟩

/-- Underlying set of `clopenUpperSetOrderIsoOfContinuousBijective` forward evaluation is
`θ ⁻¹' V`. -/
@[simp, grind =] lemma coe_clopenUpperSetOrderIsoOfContinuousBijective_apply [Preorder X]
    (θ : X → Y) (hcont : Continuous θ) (hbij : Function.Bijective θ)
    (hle : ∀ x₁ x₂ : X, θ x₁ ≤ θ x₂ ↔ x₁ ≤ x₂) (V : ClopenUpperSet Y) :
    (clopenUpperSetOrderIsoOfContinuousBijective θ hcont hbij hle V : Set X) = θ ⁻¹' V := rfl

end PriestleySpace

namespace Order

namespace PriestleySpectrum

/-- Dual lattice isomorphism from a continuous bijective order-embedding
`θ : PaperLib.Order.PriestleySpectrum D → Y` onto a partially ordered Priestley space `Y`, yielding
`D ≃o ClopenUpperSet Y`. -/
@[expose] noncomputable def clopenUpperSetOrderIsoOfContinuousBijective {D Y : Type*}
    [DistribLattice D] [BoundedOrder D] [PartialOrder Y] [TopologicalSpace Y]
    [_root_.PriestleySpace Y] (θ : PriestleySpectrum D → Y) (hcont : Continuous θ)
    (hbij : Function.Bijective θ) (hle : ∀ P Q : PriestleySpectrum D, θ P ≤ θ Q ↔ P ≤ Q) :
    D ≃o ClopenUpperSet Y :=
  (clopenUpperSetOrderIso D).trans
    (PriestleySpace.clopenUpperSetOrderIsoOfContinuousBijective θ hcont hbij hle).symm

/-- Membership characterization for
`PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIsoOfContinuousBijective`:
a point `θ P` belongs to the image of `a` iff `a ∈ P`. -/
theorem mem_clopenUpperSetOrderIsoOfContinuousBijective_apply {D Y : Type*}
    [DistribLattice D] [BoundedOrder D] [PartialOrder Y] [TopologicalSpace Y]
    [_root_.PriestleySpace Y] (θ : PriestleySpectrum D → Y) (hcont : Continuous θ)
    (hbij : Function.Bijective θ) (hle : ∀ P Q : PriestleySpectrum D, θ P ≤ θ Q ↔ P ≤ Q)
    (a : D) (P : PriestleySpectrum D) :
    θ P ∈ clopenUpperSetOrderIsoOfContinuousBijective θ hcont hbij hle a ↔ a ∈ P := by
  change (PriestleySpace.homeomorphOfContinuousBijective θ hcont hbij).symm (θ P) ∈
    basicClopenUpper a ↔ a ∈ P
  rw [← PriestleySpace.homeomorphOfContinuousBijective_apply θ hcont hbij P,
    Homeomorph.symm_apply_apply, mem_basicClopenUpper_iff]

end PriestleySpectrum

end Order

end BijectionLifting

section BooleanSpecialization

/-- On any preordered topological space `X` with discrete order (`∀ x y : X, x ≤ y ↔ x = y`),
every clopen subset is upward closed, giving `ClopenUpperSet X ≃o TopologicalSpace.Clopens X`. -/
@[expose] def ClopenUpperSet.orderIsoClopensOfDiscreteOrder {X : Type*} [Preorder X]
    [TopologicalSpace X] (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    _root_.ClopenUpperSet X ≃o TopologicalSpace.Clopens X where
  toFun U := U.toClopens
  invFun K := _root_.ClopenUpperSet.ofIsClopen K K.isClopen fun _ _ hle hx ↦ (hdisc _ _).mp hle ▸ hx
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `PaperLib.ClopenUpperSet.orderIsoClopensOfDiscreteOrder`. -/
@[simp, grind =] lemma ClopenUpperSet.orderIsoClopensOfDiscreteOrder_apply {X : Type*}
    [Preorder X] [TopologicalSpace X] (hdisc : ∀ x y : X, x ≤ y ↔ x = y)
    (U : _root_.ClopenUpperSet X) :
    (orderIsoClopensOfDiscreteOrder hdisc U : Set X) = U := rfl

/-- Inverse evaluation of `PaperLib.ClopenUpperSet.orderIsoClopensOfDiscreteOrder`. -/
@[simp, grind =] lemma ClopenUpperSet.orderIsoClopensOfDiscreteOrder_symm_apply {X : Type*}
    [Preorder X] [TopologicalSpace X] (hdisc : ∀ x y : X, x ≤ y ↔ x = y)
    (K : TopologicalSpace.Clopens X) :
    ((orderIsoClopensOfDiscreteOrder hdisc).symm K : Set X) = K := rfl

namespace Order

namespace PriestleySpectrum

/-- For any Boolean algebra `B`, `PaperLib.Order.PriestleySpectrum B` carries the discrete order
(`P ≤ Q ↔ P = Q`). -/
theorem le_iff_eq {B : Type*} [BooleanAlgebra B] {P Q : PriestleySpectrum B} :
    P ≤ Q ↔ P = Q := by
  refine ⟨fun hle ↦ ext fun a ↦ ⟨fun ha ↦ hle ha, fun haQ ↦ ?_⟩, fun heq ↦ heq.le⟩
  by_contra haP
  have hacP : aᶜ ∈ P := _root_.Order.PFilter.compl_mem_iff_notMem.mpr haP
  have hbot : a ⊓ aᶜ ∈ Q := Q.inf_mem_iff.mpr ⟨haQ, hle hacP⟩
  rw [inf_compl_eq_bot] at hbot
  exact Q.bot_notMem hbot

variable (B : Type*) [BooleanAlgebra B]

/-- Boolean specialization of algebraic Priestley representation: for any Boolean algebra `B`,
$B \simeq_o \mathrm{Clopen}(\mathrm{Spec}_{\mathrm{P}}(B))$. -/
@[expose] noncomputable def clopensOrderIso :
    B ≃o TopologicalSpace.Clopens (PriestleySpectrum B) :=
  (clopenUpperSetOrderIso B).trans
    (ClopenUpperSet.orderIsoClopensOfDiscreteOrder fun _ _ ↦ PriestleySpectrum.le_iff_eq)

/-- Underlying set of `PaperLib.Order.PriestleySpectrum.clopensOrderIso B a` is `basicSet a`. -/
@[simp, grind =] lemma coe_clopensOrderIso_apply (a : B) :
    (clopensOrderIso B a : Set (PriestleySpectrum B)) = basicSet a := rfl

/-- Membership characterization for `PaperLib.Order.PriestleySpectrum.clopensOrderIso B a`. -/
@[simp, grind =] lemma mem_clopensOrderIso_iff {a : B} {P : PriestleySpectrum B} :
    P ∈ clopensOrderIso B a ↔ a ∈ P := Iff.rfl

end PriestleySpectrum

end Order

end BooleanSpecialization

/-! ### Nontrivial concrete witness -/

section Witnesses

namespace Order

namespace PriestleySpectrum

/-- On the three-element chain `Fin 3`, `PaperLib.Order.PriestleySpectrum (Fin 3)` admits two prime
filters in strict inclusion, witnessing a genuinely non-discrete poset structure. -/
theorem exists_lt_fin3 : ∃ P Q : PriestleySpectrum (Fin 3), P < Q := by
  obtain ⟨F₁, hF₁, -, h1F₁⟩ :=
    _root_.Order.PFilter.exists_isPrime_mem_notMem_of_not_le (show ¬ (2 : Fin 3) ≤ 1 by decide)
  obtain ⟨F₂, hF₂, h1F₂, -⟩ :=
    _root_.Order.PFilter.exists_isPrime_mem_notMem_of_not_le (show ¬ (1 : Fin 3) ≤ 0 by decide)
  let P : PriestleySpectrum (Fin 3) := ⟨F₁, hF₁⟩
  let Q : PriestleySpectrum (Fin 3) := ⟨F₂, hF₂⟩
  refine ⟨P, Q, lt_of_le_of_ne (fun x hxP ↦ ?_) fun hPQ ↦
    h1F₁ (show (1 : Fin 3) ∈ P from hPQ.symm ▸ (show (1 : Fin 3) ∈ Q from h1F₂))⟩
  fin_cases x
  · exact False.elim (P.bot_notMem hxP)
  · exact False.elim (h1F₁ hxP)
  · exact Q.top_mem

end PriestleySpectrum

end Order

end Witnesses

end PaperLib
