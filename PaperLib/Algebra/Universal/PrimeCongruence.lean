module

public import PaperLib.Algebra.Universal.PrimeCongruence.Basic
public import Mathlib.Order.Sigma
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact

/-!
# Stone Topology, Quotient and Finite Product Spectra, and Spectral Separation Witnesses

This module builds on `PaperLib.Algebra.Universal.PrimeCongruence.Basic` to develop the Stone
topology on the prime congruence spectrum `L.PrimeSpectrum M` ($\mathrm{Spec}(M)$), establish
surjective/quotient spectrum homeomorphisms and finite direct product spectrum decompositions, and
provide concrete separation witnesses on `BoolAnd` and `BoolXor`:

- **Zero loci, basic opens, vanishing congruences, and the Stone topology**: set-level
  `primeZeroLocusSet` ($V_M(\theta)$) and `primeBasicOpenSet` ($D_M(\theta)$), spectrum-level
  `PrimeSpectrum.zeroLocus`, `PrimeSpectrum.openCompl`, `PrimeSpectrum.basicOpen`, and
  `PrimeSpectrum.vanishingCon` ($\mathcal{I}_M(T)$), the Stone topology
  `PrimeSpectrum.instTopologicalSpace`, closed-set and open-basis characterizations
  (`PrimeSpectrum.isClosed_iff_exists_zeroLocus`, `PrimeSpectrum.isTopologicalBasis_basicOpen`),
  the antitone Galois connection `PrimeSpectrum.gc_zeroLocus_vanishingCon` with
  `PrimeSpectrum.vanishingCon_zeroLocus` and Stone closure formulas
  (`PrimeSpectrum.closure_eq_zeroLocus_vanishingCon`, `PrimeSpectrum.closure_singleton`), and
  Stone compactness (`PrimeSpectrum.compactSpace_of_isDayTermSeqOn`).
- **Surjective and quotient spectrum order isomorphisms and homeomorphisms**: under Day shifting
  terms on `M`, pullback/pushforward primality persistence
  (`IsDayTermSeqOn.isPrime_comap_iff_of_surjective`,
  `IsDayTermSeqOn.isPrime_map_iff_of_surjective`) and the simultaneous order isomorphisms and
  Stone-topology homeomorphisms `PrimeSpectrum.surjectiveOrderIso`,
  `PrimeSpectrum.surjectiveHomeomorph`, `PrimeSpectrum.quotientOrderIso`, and
  `PrimeSpectrum.quotientHomeomorph`.
- **Finite product spectrum decomposition**: for finite nonempty families sharing Day shifting
  terms with factorable product congruences, `primeSpectrumSet_pi`, `zeroLocus_pi_factor`,
  `zeroLocus_pi`, `PrimeSpectrum.piOrderIso`, and `PrimeSpectrum.piHomeomorph` identifying
  `Σ i, L.PrimeSpectrum (A i)` with `L.PrimeSpectrum (∀ i, A i)` as both posets and Stone spaces.
- **Separation witnesses**: `BoolAnd` (nonempty compact one-point spectrum `{⊥}`, radical `⊥`
  with $m$-system complement, non-prime `⊤`) vs. `BoolXor` (two-class maximal `⊥` that is not
  prime, empty spectrum, non-radical `⊥` with radical `⊤`).

## Main declarations

- `FirstOrder.Language.primeZeroLocusSet`, `FirstOrder.Language.primeBasicOpenSet`,
  `FirstOrder.Language.PrimeSpectrum.zeroLocus`, `FirstOrder.Language.PrimeSpectrum.openCompl`,
  `FirstOrder.Language.PrimeSpectrum.basicOpen`, `FirstOrder.Language.PrimeSpectrum.vanishingCon`,
  `FirstOrder.Language.PrimeSpectrum.instTopologicalSpace`,
  `FirstOrder.Language.PrimeSpectrum.isClosed_iff_exists_zeroLocus`,
  `FirstOrder.Language.PrimeSpectrum.isTopologicalBasis_basicOpen`,
  `FirstOrder.Language.PrimeSpectrum.gc_zeroLocus_vanishingCon`,
  `FirstOrder.Language.PrimeSpectrum.vanishingCon_zeroLocus`,
  `FirstOrder.Language.PrimeSpectrum.closure_eq_zeroLocus_vanishingCon`,
  `FirstOrder.Language.PrimeSpectrum.closure_singleton`,
  `FirstOrder.Language.PrimeSpectrum.zeroLocus_eq_empty_iff_of_isDayTermSeqOn`,
  `FirstOrder.Language.PrimeSpectrum.compactSpace_of_isDayTermSeqOn`.
- `FirstOrder.Language.IsDayTermSeqOn.isPrime_comap_iff_of_surjective`,
  `FirstOrder.Language.IsDayTermSeqOn.isPrime_map_iff_of_surjective`,
  `FirstOrder.Language.PrimeSpectrum.surjectiveOrderIso`,
  `FirstOrder.Language.PrimeSpectrum.surjectiveHomeomorph`,
  `FirstOrder.Language.PrimeSpectrum.quotientOrderIso`,
  `FirstOrder.Language.PrimeSpectrum.quotientHomeomorph`.
- `FirstOrder.Language.primeSpectrumSet_pi`,
  `FirstOrder.Language.PrimeSpectrum.piOrderIso`,
  `FirstOrder.Language.PrimeSpectrum.piHomeomorph`,
  `FirstOrder.Language.zeroLocus_pi_factor`,
  `FirstOrder.Language.zeroLocus_pi`.
- `FirstOrder.Language.primeSpectrumSet_boolAnd`,
  `FirstOrder.Language.minimalPrimeSpectrumSet_boolAnd`,
  `FirstOrder.Language.maximalSpectrumSet_boolAnd`,
  `FirstOrder.Language.twoClassCongruenceSet_boolAnd`,
  `FirstOrder.Language.isRadical_bot_boolAnd`,
  `FirstOrder.Language.not_isPrime_top_boolAnd`,
  `FirstOrder.Language.not_isPrime_bot_boolXor`,
  `FirstOrder.Language.primeSpectrumSet_boolXor`,
  `FirstOrder.Language.radical_bot_boolXor`.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

/-! ### Set-Level Zero Loci and Basic Open Sets -/

section SetLevelZeroLocus

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The set-level prime zero locus `V_M(θ) = {ϕ ∈ Spec(M) | θ ≤ ϕ} ⊆ Con_L(M)`. -/
def primeZeroLocusSet (θ : L.Congruence M) : Set (L.Congruence M) := {ϕ | ϕ.IsPrime ∧ θ ≤ ϕ}

/-- Definitional unfolding of `primeZeroLocusSet θ`. -/
theorem primeZeroLocusSet_def (θ : L.Congruence M) :
    primeZeroLocusSet θ = {ϕ | ϕ.IsPrime ∧ θ ≤ ϕ} := rfl

@[simp, grind =] theorem mem_primeZeroLocusSet_iff {θ ϕ : L.Congruence M} :
    ϕ ∈ primeZeroLocusSet θ ↔ ϕ.IsPrime ∧ θ ≤ ϕ := Iff.rfl

/-- Every zero locus is contained in `primeSpectrumSet L M`. -/
theorem primeZeroLocusSet_subset_primeSpectrumSet (θ : L.Congruence M) :
    primeZeroLocusSet θ ⊆ primeSpectrumSet L M := fun _ h ↦ h.1

@[simp] theorem primeZeroLocusSet_bot :
    primeZeroLocusSet (⊥ : L.Congruence M) = primeSpectrumSet L M := by ext ϕ; simp

@[simp] theorem primeZeroLocusSet_top :
    primeZeroLocusSet (⊤ : L.Congruence M) = ∅ := by
  ext ϕ
  simp only [mem_primeZeroLocusSet_iff, top_le_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h ↦ h.ne_top

/-- The set-level basic open `D_M(θ) = {ϕ ∈ Spec(M) | ¬ θ ≤ ϕ} = Spec(M) \ V_M(θ)`. -/
def primeBasicOpenSet (θ : L.Congruence M) : Set (L.Congruence M) := {ϕ | ϕ.IsPrime ∧ ¬ θ ≤ ϕ}

/-- Definitional unfolding of `primeBasicOpenSet θ`. -/
theorem primeBasicOpenSet_def (θ : L.Congruence M) :
    primeBasicOpenSet θ = {ϕ | ϕ.IsPrime ∧ ¬ θ ≤ ϕ} := rfl

@[simp, grind =] theorem mem_primeBasicOpenSet_iff {θ ϕ : L.Congruence M} :
    ϕ ∈ primeBasicOpenSet θ ↔ ϕ.IsPrime ∧ ¬ θ ≤ ϕ := Iff.rfl

/-- `primeBasicOpenSet θ` is the set difference `primeSpectrumSet L M \ primeZeroLocusSet θ`. -/
theorem primeBasicOpenSet_eq_sdiff (θ : L.Congruence M) :
    primeBasicOpenSet θ = primeSpectrumSet L M \ primeZeroLocusSet θ := by
  ext ϕ
  simp only [mem_primeBasicOpenSet_iff, Set.mem_sdiff, mem_primeSpectrumSet_iff,
    mem_primeZeroLocusSet_iff, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩

end SetLevelZeroLocus

/-! ### Zero Loci, Vanishing Congruences, and the Stone Topology on `PrimeSpectrum` -/

namespace PrimeSpectrum

section StoneTopology

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The zero locus `V_M(θ) = {p ∈ Spec(M) | θ ≤ p}` inside `L.PrimeSpectrum M`. -/
def zeroLocus (θ : L.Congruence M) : Set (L.PrimeSpectrum M) := {p | θ ≤ (p : L.Congruence M)}

/-- Definitional unfolding of `PrimeSpectrum.zeroLocus`. -/
theorem zeroLocus_def (θ : L.Congruence M) :
    zeroLocus θ = {p : L.PrimeSpectrum M | θ ≤ (p : L.Congruence M)} := rfl

@[simp, grind =] theorem mem_zeroLocus_iff {θ : L.Congruence M} {p : L.PrimeSpectrum M} :
    p ∈ zeroLocus θ ↔ θ ≤ (p : L.Congruence M) := Iff.rfl

/-- `PrimeSpectrum.zeroLocus` is antitone in the congruence argument. -/
theorem zeroLocus_anti : Antitone (zeroLocus (L := L) (M := M)) :=
  fun _ _ h _ hp ↦ h.trans hp

@[simp] theorem zeroLocus_bot : zeroLocus (⊥ : L.Congruence M) = Set.univ := by ext p; simp

@[simp] theorem zeroLocus_top : zeroLocus (⊤ : L.Congruence M) = ∅ := by
  ext p
  simp only [mem_zeroLocus_iff, top_le_iff, Set.mem_empty_iff_false, iff_false]
  exact p.2.ne_top

/-- `zeroLocus` turns arbitrary joins into intersections. -/
theorem zeroLocus_iSup {ι : Sort*} (θ : ι → L.Congruence M) :
    zeroLocus (⨆ i, θ i) = ⋂ i, zeroLocus (θ i) := by ext p; simp

/-- `zeroLocus` turns `sSup` into `biInter`. -/
theorem zeroLocus_sSup (S : Set (L.Congruence M)) :
    zeroLocus (sSup S) = ⋂ θ ∈ S, zeroLocus θ := by ext p; simp

/-- `zeroLocus` turns binary joins into binary intersections. -/
theorem zeroLocus_sup (α β : L.Congruence M) :
    zeroLocus (α ⊔ β) = zeroLocus α ∩ zeroLocus β := by ext p; simp

/-- `zeroLocus` turns commutators into binary unions. -/
theorem zeroLocus_commutator (α β : L.Congruence M) :
    zeroLocus (α.commutator β) = zeroLocus α ∪ zeroLocus β := by
  ext p
  simp only [mem_zeroLocus_iff, Set.mem_union]
  exact ⟨fun h ↦ p.2.le_or_le h,
    fun h ↦ h.elim (Congruence.commutator_le_left α β).trans
      (Congruence.commutator_le_right α β).trans⟩

/-- `zeroLocus` turns binary meets into binary unions. -/
theorem zeroLocus_inf (α β : L.Congruence M) :
    zeroLocus (α ⊓ β) = zeroLocus α ∪ zeroLocus β := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (zeroLocus_anti inf_le_left)
    (zeroLocus_anti inf_le_right))
  rw [← zeroLocus_commutator α β]
  exact zeroLocus_anti (Congruence.commutator_le_inf α β)

@[simp] theorem zeroLocus_radical (θ : L.Congruence M) :
    zeroLocus θ.radical = zeroLocus θ := by
  ext p
  simp only [mem_zeroLocus_iff]
  exact ⟨(Congruence.le_radical θ).trans, fun h ↦ sInf_le ⟨p.2, h⟩⟩

/-- The open complement `D_M(θ) = (V_M(θ))ᶜ` inside `L.PrimeSpectrum M`. -/
def openCompl (θ : L.Congruence M) : Set (L.PrimeSpectrum M) := (zeroLocus θ)ᶜ

/-- Definitional unfolding of `PrimeSpectrum.openCompl`. -/
theorem openCompl_def (θ : L.Congruence M) : openCompl θ = (zeroLocus θ)ᶜ := rfl

@[simp, grind =] theorem mem_openCompl_iff {θ : L.Congruence M} {p : L.PrimeSpectrum M} :
    p ∈ openCompl θ ↔ ¬ θ ≤ (p : L.Congruence M) := Iff.rfl

@[simp] theorem openCompl_bot : openCompl (⊥ : L.Congruence M) = ∅ := by
  rw [openCompl_def, zeroLocus_bot, Set.compl_univ]

@[simp] theorem openCompl_top : openCompl (⊤ : L.Congruence M) = Set.univ := by
  rw [openCompl_def, zeroLocus_top, Set.compl_empty]

/-- `openCompl` turns arbitrary joins into unions. -/
theorem openCompl_iSup {ι : Sort*} (θ : ι → L.Congruence M) :
    openCompl (⨆ i, θ i) = ⋃ i, openCompl (θ i) := by
  rw [openCompl_def, zeroLocus_iSup, Set.compl_iInter]; rfl

/-- `openCompl` turns binary joins into binary unions. -/
theorem openCompl_sup (α β : L.Congruence M) :
    openCompl (α ⊔ β) = openCompl α ∪ openCompl β := by
  rw [openCompl_def, zeroLocus_sup, Set.compl_inter]; rfl

/-- `openCompl` turns commutators into binary intersections. -/
theorem openCompl_commutator (α β : L.Congruence M) :
    openCompl (α.commutator β) = openCompl α ∩ openCompl β := by
  rw [openCompl_def, zeroLocus_commutator, Set.compl_union]; rfl

/-- `openCompl` turns binary meets into binary intersections. -/
theorem openCompl_inf (α β : L.Congruence M) :
    openCompl (α ⊓ β) = openCompl α ∩ openCompl β := by
  rw [openCompl_def, zeroLocus_inf, Set.compl_union]; rfl

/-- The basic open set `D_M(a, b) = D_M(Cg_M(a, b))` for `a, b : M`. -/
def basicOpen (a b : M) : Set (L.PrimeSpectrum M) :=
  openCompl (Congruence.principal (L := L) a b)

/-- Definitional unfolding of `PrimeSpectrum.basicOpen`. -/
theorem basicOpen_def (a b : M) :
    basicOpen (L := L) a b = openCompl (Congruence.principal (L := L) a b) := rfl

@[simp, grind =] theorem mem_basicOpen_iff {a b : M} {p : L.PrimeSpectrum M} :
    p ∈ basicOpen (L := L) a b ↔ ¬ (p : L.Congruence M) a b := by
  rw [basicOpen_def, mem_openCompl_iff, Congruence.principal_le_iff]

/-- Decomposition of `openCompl θ` as the union of basic opens `D_M(a, b)` for `(a, b) ∈ θ`. -/
theorem openCompl_eq_biUnion_basicOpen (θ : L.Congruence M) :
    openCompl θ = ⋃ p ∈ {q : M × M | θ q.1 q.2}, basicOpen (L := L) p.1 p.2 := by
  ext x
  simp only [mem_openCompl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, mem_basicOpen_iff,
    Congruence.le_def]
  push Not
  exact ⟨fun ⟨a, b, h1, h2⟩ ↦ ⟨(a, b), h1, h2⟩, fun ⟨⟨a, b⟩, h1, h2⟩ ↦ ⟨a, b, h1, h2⟩⟩

/-- The vanishing congruence `I_M(T) = ⨅ p ∈ T, p` of a subset `T ⊆ L.PrimeSpectrum M`. -/
def vanishingCon (T : Set (L.PrimeSpectrum M)) : L.Congruence M :=
  ⨅ p ∈ T, (p : L.Congruence M)

/-- Definitional unfolding of `PrimeSpectrum.vanishingCon`. -/
theorem vanishingCon_def (T : Set (L.PrimeSpectrum M)) :
    vanishingCon T = ⨅ p ∈ T, (p : L.Congruence M) := rfl

@[simp, grind =] theorem vanishingCon_rel (T : Set (L.PrimeSpectrum M)) {x y : M} :
    vanishingCon T x y ↔ ∀ p ∈ T, (p : L.Congruence M) x y := by
  simp only [vanishingCon_def, Congruence.iInf_rel]

/-- `PrimeSpectrum.vanishingCon` is antitone. -/
theorem vanishingCon_anti : Antitone (vanishingCon (L := L) (M := M)) := fun _ _ h ↦ biInf_mono h

/-- Adjunction between `zeroLocus` and `vanishingCon`: `θ ≤ vanishingCon T ↔ T ⊆ zeroLocus θ`. -/
theorem le_vanishingCon_iff {θ : L.Congruence M} {T : Set (L.PrimeSpectrum M)} :
    θ ≤ vanishingCon T ↔ T ⊆ zeroLocus θ := by
  simp only [vanishingCon_def, le_iInf_iff, Set.subset_def, mem_zeroLocus_iff]

/-- Antitone Galois connection between `zeroLocus` and `vanishingCon`. -/
theorem gc_zeroLocus_vanishingCon :
    GaloisConnection
      (fun θ : L.Congruence M ↦ OrderDual.toDual (zeroLocus θ))
      (fun T : (Set (L.PrimeSpectrum M))ᵒᵈ ↦ vanishingCon (OrderDual.ofDual T)) :=
  fun _ _ ↦ le_vanishingCon_iff.symm

@[simp] theorem vanishingCon_empty : vanishingCon (∅ : Set (L.PrimeSpectrum M)) = ⊤ := by
  simp [vanishingCon_def]

@[simp] theorem vanishingCon_singleton (p : L.PrimeSpectrum M) :
    vanishingCon ({p} : Set (L.PrimeSpectrum M)) = (p : L.Congruence M) := by
  simp [vanishingCon_def]

@[simp] theorem vanishingCon_zeroLocus (θ : L.Congruence M) :
    vanishingCon (zeroLocus θ) = θ.radical := by
  ext x y
  simp only [vanishingCon_rel, mem_zeroLocus_iff, Congruence.radical_rel]
  exact ⟨fun h ϕ hϕ hθϕ ↦ h ⟨ϕ, hϕ⟩ hθϕ, fun h p hp ↦ h p p.2 hp⟩

/-- The Stone topology on `L.PrimeSpectrum M`, whose closed sets are precisely the zero loci
`zeroLocus θ` for `θ : L.Congruence M`. -/
instance instTopologicalSpace : TopologicalSpace (L.PrimeSpectrum M) :=
  TopologicalSpace.ofClosed (Set.range (zeroLocus (L := L) (M := M)))
    ⟨⊤, zeroLocus_top⟩
    (fun Zs hZs ↦ by
      rw [Set.sInter_eq_iInter]
      choose f hf using fun i : Zs ↦ hZs i.2
      exact ⟨⨆ i : Zs, f i, by rw [zeroLocus_iSup]; exact Set.iInter_congr fun i ↦ hf i⟩)
    (by
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
      exact ⟨α.commutator β, zeroLocus_commutator α β⟩)

/-- A subset of `L.PrimeSpectrum M` is closed in the Stone topology iff it is `zeroLocus θ` for
some congruence `θ`. -/
theorem isClosed_iff_exists_zeroLocus {Z : Set (L.PrimeSpectrum M)} :
    IsClosed Z ↔ ∃ θ : L.Congruence M, Z = zeroLocus θ := by
  rw [← isOpen_compl_iff]
  change Zᶜᶜ ∈ Set.range (zeroLocus (L := L) (M := M)) ↔ _
  simp only [compl_compl, Set.mem_range, @eq_comm _ Z]

/-- A subset of `L.PrimeSpectrum M` is open in the Stone topology iff it is `openCompl θ` for
some congruence `θ`. -/
theorem isOpen_iff_exists_openCompl {U : Set (L.PrimeSpectrum M)} :
    IsOpen U ↔ ∃ θ : L.Congruence M, U = openCompl θ := by
  rw [← isClosed_compl_iff, isClosed_iff_exists_zeroLocus]
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, by rw [openCompl_def, ← hθ, compl_compl]⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨θ, by rw [hθ, openCompl_def, compl_compl]⟩⟩

/-- Every zero locus `zeroLocus θ` is closed in the Stone topology. -/
theorem isClosed_zeroLocus (θ : L.Congruence M) : IsClosed (zeroLocus θ) :=
  isClosed_iff_exists_zeroLocus.mpr ⟨θ, rfl⟩

/-- Every open complement `openCompl θ` is open in the Stone topology. -/
theorem isOpen_openCompl (θ : L.Congruence M) : IsOpen (openCompl θ) :=
  isOpen_iff_exists_openCompl.mpr ⟨θ, rfl⟩

/-- Every basic open `basicOpen a b` is open in the Stone topology. -/
theorem isOpen_basicOpen (a b : M) : IsOpen (basicOpen (L := L) a b) := isOpen_openCompl _

/-- The family `{basicOpen a b | a, b ∈ M}` is a topological basis for the Stone topology on
`L.PrimeSpectrum M`. -/
theorem isTopologicalBasis_basicOpen :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun p : M × M ↦ basicOpen (L := L) p.1 p.2) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨p, rfl⟩; exact isOpen_basicOpen p.1 p.2) fun x U hxU hUopen ↦ ?_
  obtain ⟨θ, rfl⟩ := isOpen_iff_exists_openCompl.mp hUopen
  rw [openCompl_eq_biUnion_basicOpen, Set.mem_iUnion₂] at hxU
  obtain ⟨p, hpθ, hxp⟩ := hxU
  refine ⟨basicOpen (L := L) p.1 p.2, ⟨p, rfl⟩, hxp, ?_⟩
  rw [openCompl_eq_biUnion_basicOpen]
  exact Set.subset_biUnion_of_mem (u := fun q : M × M ↦ basicOpen (L := L) q.1 q.2) hpθ

/-- **Stone Closure Formula**: the closure of `T ⊆ L.PrimeSpectrum M` in the Stone topology is
`zeroLocus (vanishingCon T)`. -/
theorem closure_eq_zeroLocus_vanishingCon (T : Set (L.PrimeSpectrum M)) :
    closure T = zeroLocus (vanishingCon T) := by
  refine Set.Subset.antisymm
    ((isClosed_zeroLocus (vanishingCon T)).closure_subset_iff.mpr (le_vanishingCon_iff.mp le_rfl))
    ?_
  obtain ⟨θ, hθ⟩ := isClosed_iff_exists_zeroLocus.mp (isClosed_closure (s := T))
  exact (zeroLocus_anti (le_vanishingCon_iff.mpr (hθ ▸ subset_closure))).trans hθ.symm.subset

/-- The Stone closure of a singleton `{p}` is `zeroLocus p`. -/
theorem closure_singleton (p : L.PrimeSpectrum M) :
    closure ({p} : Set (L.PrimeSpectrum M)) = zeroLocus (p : L.Congruence M) := by
  rw [closure_eq_zeroLocus_vanishingCon, vanishingCon_singleton]

/-- Under Day shifting terms on `M`, compact `⊤`, and `[⊤, ⊤]_M = ⊤`, `zeroLocus θ = ∅` iff
`θ = ⊤`. -/
theorem zeroLocus_eq_empty_iff_of_isDayTermSeqOn {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (hm : IsDayTermSeqOn L M m) (hc : IsCompactElement (⊤ : L.Congruence M))
    (htop : (⊤ : L.Congruence M).commutator ⊤ = ⊤) {θ : L.Congruence M} :
    zeroLocus θ = ∅ ↔ θ = ⊤ := by
  refine ⟨fun hempty ↦ ?_, fun h ↦ h ▸ zeroLocus_top⟩
  by_contra hne
  obtain ⟨μ, hμ, hθμ⟩ := Congruence.exists_isCoatom_le_of_isCompactElement_top hc hne
  have hmem : (⟨μ, hm.isPrime_of_isCoatom htop hμ⟩ : L.PrimeSpectrum M) ∈ zeroLocus θ := hθμ
  rw [hempty] at hmem; exact hmem

/-- **Stone Compactness**: under Day shifting terms on `M`, compact `⊤`, and `[⊤, ⊤]_M = ⊤`,
`L.PrimeSpectrum M` is compact in the Stone topology. -/
theorem compactSpace_of_isDayTermSeqOn {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (hm : IsDayTermSeqOn L M m) (hc : IsCompactElement (⊤ : L.Congruence M))
    (htop : (⊤ : L.Congruence M).commutator ⊤ = ⊤) :
    CompactSpace (L.PrimeSpectrum M) := by
  refine isCompact_univ_iff.mp <| isCompact_iff_finite_subcover.mpr fun {ι} U hUopen hcov ↦ ?_
  choose θ hθ using fun i ↦ isOpen_iff_exists_openCompl.mp (hUopen i)
  have htop_eq : (⨆ i, θ i) = ⊤ := by
    rw [← zeroLocus_eq_empty_iff_of_isDayTermSeqOn hm hc htop]
    ext p; simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ p))
    rw [hθ i, mem_openCompl_iff] at hi
    exact hi ((le_iSup θ i).trans hp)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
      (Set.range fun t : Finset ι ↦ t.sup θ) ⟨⊥, ∅, by simp⟩
      (by
        rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩; classical
        exact ⟨(t₁ ∪ t₂).sup θ, ⟨t₁ ∪ t₂, rfl⟩, Finset.sup_mono Finset.subset_union_left,
          Finset.sup_mono Finset.subset_union_right⟩)
      (by rw [← htop_eq]; exact iSup_le fun i ↦ le_trans (by simp) (le_sSup ⟨{i}, rfl⟩))
  refine ⟨t, fun p _ ↦ ?_⟩
  rw [Set.mem_iUnion₂]; by_contra hnone; push Not at hnone
  have hle : t.sup θ ≤ (p : L.Congruence M) := Finset.sup_le fun i hi ↦ by
    have hnot := hnone i hi; rwa [hθ i, mem_openCompl_iff, not_not] at hnot
  exact p.2.ne_top (top_le_iff.mp (ht.trans hle))

end StoneTopology

end PrimeSpectrum

/-! ### Surjective and Quotient Spectrum Order Isomorphisms and Homeomorphisms -/

section SurjectiveAndQuotientSpectrum

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

namespace IsDayTermSeqOn

variable {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}

/-- Under Day shifting terms on `M` and surjective `f : M →[L] N`, a congruence `ψ` on `N` is
prime iff its pullback `ψ.comap f` on `M` is prime. -/
theorem isPrime_comap_iff_of_surjective (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) {ψ : L.Congruence N} :
    ψ.IsPrime ↔ (ψ.comap f).IsPrime := by
  have hne_iff : ψ ≠ ⊤ ↔ ψ.comap f ≠ ⊤ :=
    ⟨fun h htop ↦ h (Congruence.comap_injective_of_surjective hf
        (htop.trans (Congruence.comap_top f).symm)),
     fun h htop ↦ h (htop ▸ Congruence.comap_top f)⟩
  constructor
  · intro hψ
    refine ⟨hne_iff.mp hψ.ne_top, fun α β hcomm ↦ ?_⟩
    have hsup : α.commutator β ⊔ Congruence.ker f ≤ ψ.comap f :=
      sup_le hcomm (Congruence.ker_le_comap f ψ)
    rw [hm.commutator_sup_ker_eq_comap_of_surjective hf α β] at hsup
    have hmap : ((α ⊔ Congruence.ker f).map f).commutator ((β ⊔ Congruence.ker f).map f) ≤ ψ := by
      have h := Congruence.map_mono f hsup
      rwa [Congruence.map_comap_of_surjective hf, Congruence.map_comap_of_surjective hf] at h
    rcases hψ.le_or_le hmap with hα | hβ
    · exact Or.inl (le_sup_left.trans (Congruence.map_le_iff.mp hα))
    · exact Or.inr (le_sup_left.trans (Congruence.map_le_iff.mp hβ))
  · intro hcom
    refine ⟨hne_iff.mpr hcom.ne_top, fun α' β' hcomm ↦ ?_⟩
    have hle : (α'.comap f).commutator (β'.comap f) ≤ ψ.comap f := by
      have h := Congruence.comap_mono f hcomm
      rw [hm.comap_commutator_of_surjective hf α' β'] at h
      exact le_sup_left.trans h
    rcases hcom.le_or_le hle with hα | hβ
    · left
      have h := Congruence.map_mono f hα
      rwa [Congruence.map_comap_of_surjective hf, Congruence.map_comap_of_surjective hf] at h
    · right
      have h := Congruence.map_mono f hβ
      rwa [Congruence.map_comap_of_surjective hf, Congruence.map_comap_of_surjective hf] at h

/-- Under Day shifting terms on `M`, surjective `f : M →[L] N`, and `ker f ≤ ϕ`, `ϕ` is prime
iff `ϕ.map f` is prime. -/
theorem isPrime_map_iff_of_surjective (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) {ϕ : L.Congruence M} (hker : Congruence.ker f ≤ ϕ) :
    ϕ.IsPrime ↔ (ϕ.map f).IsPrime := by
  rw [hm.isPrime_comap_iff_of_surjective hf, Congruence.comap_map_of_surjective_of_ker_le hf hker]

end IsDayTermSeqOn

namespace PrimeSpectrum

variable {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}

/-- **Surjective Spectrum Order Isomorphism**: under Day shifting terms on `M`, any surjective
homomorphism `f : M →[L] N` induces an order isomorphism `Spec(N) ≃o V_M(ker f)` given by
pullback `f*` with inverse pushforward `f_*`. -/
def surjectiveOrderIso (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) :
    L.PrimeSpectrum N ≃o zeroLocus (Congruence.ker f) where
  toFun q := ⟨⟨(q : L.Congruence N).comap f, (hm.isPrime_comap_iff_of_surjective hf).mp q.2⟩,
    Congruence.ker_le_comap f q⟩
  invFun p := ⟨(p.1 : L.Congruence M).map f, (hm.isPrime_map_iff_of_surjective hf p.2).mp p.1.2⟩
  left_inv q := ext (Congruence.map_comap_of_surjective hf q)
  right_inv p := Subtype.ext (ext (Congruence.comap_map_of_surjective_of_ker_le hf p.2))
  map_rel_iff' {q₁ q₂} := by
    change (q₁ : L.Congruence N).comap f ≤ (q₂ : L.Congruence N).comap f ↔
      (q₁ : L.Congruence N) ≤ (q₂ : L.Congruence N)
    refine ⟨fun h ↦ ?_, fun h ↦ Congruence.comap_mono f h⟩
    have h' := Congruence.map_mono f h
    rwa [Congruence.map_comap_of_surjective hf, Congruence.map_comap_of_surjective hf] at h'

/-- Definitional unfolding of `PrimeSpectrum.surjectiveOrderIso`. -/
theorem surjectiveOrderIso_def (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) (q : L.PrimeSpectrum N) :
    surjectiveOrderIso hm hf q =
      ⟨⟨(q : L.Congruence N).comap f, (hm.isPrime_comap_iff_of_surjective hf).mp q.2⟩,
       Congruence.ker_le_comap f q⟩ := rfl

@[simp, grind =] theorem surjectiveOrderIso_apply_coe (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) (q : L.PrimeSpectrum N) :
    ((surjectiveOrderIso hm hf q).1 : L.Congruence M) = (q : L.Congruence N).comap f := rfl

@[simp, grind =] theorem surjectiveOrderIso_symm_apply_coe (hm : IsDayTermSeqOn L M m)
    {f : M →[L] N} (hf : Function.Surjective f) (p : zeroLocus (Congruence.ker f)) :
    ((surjectiveOrderIso hm hf).symm p : L.Congruence N) = (p.1 : L.Congruence M).map f := rfl

/-- **Surjective Spectrum Homeomorphism**: under Day shifting terms on `M`, any surjective
homomorphism `f : M →[L] N` induces a Stone-topology homeomorphism
`Spec(N) ≃ₜ V_M(ker f)` onto the closed subspace `V_M(ker f) ⊆ Spec(M)`. -/
def surjectiveHomeomorph (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) :
    L.PrimeSpectrum N ≃ₜ zeroLocus (Congruence.ker f) where
  toEquiv := (surjectiveOrderIso hm hf).toEquiv
  continuous_toFun := continuous_iff_isClosed.mpr fun C hC ↦ by
    obtain ⟨Z, hZ, rfl⟩ := isClosed_induced_iff.mp hC
    obtain ⟨γ, rfl⟩ := isClosed_iff_exists_zeroLocus.mp hZ
    have hpre : (surjectiveOrderIso hm hf).toFun ⁻¹' (Subtype.val ⁻¹' zeroLocus γ) =
        zeroLocus (γ.map f) := by
      ext q
      simp only [Set.mem_preimage, mem_zeroLocus_iff, OrderIso.toFun_eq_coe,
        surjectiveOrderIso_apply_coe, Congruence.map_le_iff]
    exact hpre ▸ isClosed_zeroLocus (γ.map f)
  continuous_invFun := continuous_iff_isClosed.mpr fun C hC ↦ by
    obtain ⟨η, rfl⟩ := isClosed_iff_exists_zeroLocus.mp hC
    have hpre : (surjectiveOrderIso hm hf).invFun ⁻¹' zeroLocus η =
        Subtype.val ⁻¹' zeroLocus (η.comap f) := by
      ext p; simp only [Set.mem_preimage, mem_zeroLocus_iff]
      change η ≤ (p.1 : L.Congruence M).map f ↔ η.comap f ≤ (p.1 : L.Congruence M)
      exact ⟨fun h ↦ (Congruence.comap_mono f h).trans
          (Congruence.comap_map_of_surjective_of_ker_le hf p.2).le,
        fun h ↦ by
          have h' := Congruence.map_mono f h
          rwa [Congruence.map_comap_of_surjective hf] at h'⟩
    exact hpre ▸ (isClosed_zeroLocus (η.comap f)).preimage continuous_subtype_val

/-- Definitional unfolding of `PrimeSpectrum.surjectiveHomeomorph`. -/
theorem surjectiveHomeomorph_def (hm : IsDayTermSeqOn L M m) {f : M →[L] N}
    (hf : Function.Surjective f) (q : L.PrimeSpectrum N) :
    surjectiveHomeomorph hm hf q = surjectiveOrderIso hm hf q := rfl

@[simp, grind =] theorem surjectiveHomeomorph_apply_coe (hm : IsDayTermSeqOn L M m)
    {f : M →[L] N} (hf : Function.Surjective f) (q : L.PrimeSpectrum N) :
    ((surjectiveHomeomorph hm hf q).1 : L.Congruence M) = (q : L.Congruence N).comap f := rfl

@[simp, grind =] theorem surjectiveHomeomorph_symm_apply_coe (hm : IsDayTermSeqOn L M m)
    {f : M →[L] N} (hf : Function.Surjective f) (p : zeroLocus (Congruence.ker f)) :
    ((surjectiveHomeomorph hm hf).symm p : L.Congruence N) = (p.1 : L.Congruence M).map f := rfl

/-- **Quotient Spectrum Order Isomorphism**: under Day shifting terms on `M`, for every
`θ : L.Congruence M`, `π_θ*` and `ϕ ↦ ϕ/θ` define an order isomorphism
`Spec(M/θ) ≃o V_M(θ)`. -/
def quotientOrderIso (hm : IsDayTermSeqOn L M m) (θ : L.Congruence M) :
    L.PrimeSpectrum θ.Quotient ≃o zeroLocus θ where
  toFun q := ⟨⟨(q : L.Congruence θ.Quotient).comap θ.quotMk,
    (hm.isPrime_comap_iff_of_surjective θ.quotMk_surjective).mp q.coe_isPrime⟩,
    θ.ker_quotMk.ge.trans (Congruence.ker_le_comap θ.quotMk q)⟩
  invFun p := ⟨θ.correspondence ⟨p.1, p.2⟩, by
    rw [Congruence.correspondence_apply_eq_map θ p.2]
    exact (hm.isPrime_map_iff_of_surjective θ.quotMk_surjective (θ.ker_quotMk.le.trans p.2)).mp
      p.1.coe_isPrime⟩
  left_inv q := ext <|
    (Congruence.correspondence_apply_eq_map θ
      (θ.ker_quotMk.ge.trans (Congruence.ker_le_comap θ.quotMk q))).trans
      (Congruence.map_comap_of_surjective θ.quotMk_surjective q)
  right_inv p := Subtype.ext <| ext <| by
    change (θ.correspondence ⟨(p.1 : L.Congruence M), p.2⟩).comap θ.quotMk = (p.1 : L.Congruence M)
    rw [Congruence.correspondence_apply_eq_map θ p.2]
    exact Congruence.comap_map_of_surjective_of_ker_le θ.quotMk_surjective
      (θ.ker_quotMk.le.trans p.2)
  map_rel_iff' {q₁ q₂} := by
    change (q₁ : L.Congruence θ.Quotient).comap θ.quotMk ≤
        (q₂ : L.Congruence θ.Quotient).comap θ.quotMk ↔
      (q₁ : L.Congruence θ.Quotient) ≤ (q₂ : L.Congruence θ.Quotient)
    refine ⟨fun h ↦ ?_, fun h ↦ Congruence.comap_mono θ.quotMk h⟩
    have h' := Congruence.map_mono θ.quotMk h
    rwa [Congruence.map_comap_of_surjective θ.quotMk_surjective,
      Congruence.map_comap_of_surjective θ.quotMk_surjective] at h'

/-- Definitional unfolding of `PrimeSpectrum.quotientOrderIso`. -/
theorem quotientOrderIso_def (hm : IsDayTermSeqOn L M m) (θ : L.Congruence M)
    (q : L.PrimeSpectrum θ.Quotient) :
    quotientOrderIso hm θ q =
      ⟨⟨(q : L.Congruence θ.Quotient).comap θ.quotMk,
        (hm.isPrime_comap_iff_of_surjective θ.quotMk_surjective).mp q.coe_isPrime⟩,
       θ.ker_quotMk.ge.trans (Congruence.ker_le_comap θ.quotMk q)⟩ := rfl

@[simp, grind =] theorem quotientOrderIso_apply_coe (hm : IsDayTermSeqOn L M m)
    (θ : L.Congruence M) (q : L.PrimeSpectrum θ.Quotient) :
    ((quotientOrderIso hm θ q).1 : L.Congruence M) =
      (q : L.Congruence θ.Quotient).comap θ.quotMk := rfl

@[simp, grind =] theorem quotientOrderIso_symm_apply_coe (hm : IsDayTermSeqOn L M m)
    (θ : L.Congruence M) (p : zeroLocus θ) :
    ((quotientOrderIso hm θ).symm p : L.Congruence θ.Quotient) =
      θ.correspondence ⟨p.1, p.2⟩ := rfl

/-- **Quotient Spectrum Homeomorphism**: under Day shifting terms on `M`, for every
`θ : L.Congruence M`, `Spec(M/θ)` is homeomorphic to the closed subspace `V_M(θ) ⊆ Spec(M)`. -/
def quotientHomeomorph (hm : IsDayTermSeqOn L M m) (θ : L.Congruence M) :
    L.PrimeSpectrum θ.Quotient ≃ₜ zeroLocus θ where
  toEquiv := (quotientOrderIso hm θ).toEquiv
  continuous_toFun := continuous_iff_isClosed.mpr fun C hC ↦ by
    obtain ⟨Z, hZ, rfl⟩ := isClosed_induced_iff.mp hC
    obtain ⟨γ, rfl⟩ := isClosed_iff_exists_zeroLocus.mp hZ
    have hpre : (quotientOrderIso hm θ).toFun ⁻¹' (Subtype.val ⁻¹' zeroLocus γ) =
        zeroLocus (γ.map θ.quotMk) := by
      ext q
      simp only [Set.mem_preimage, mem_zeroLocus_iff, OrderIso.toFun_eq_coe,
        quotientOrderIso_apply_coe, Congruence.map_le_iff]
    exact hpre ▸ isClosed_zeroLocus (γ.map θ.quotMk)
  continuous_invFun := continuous_iff_isClosed.mpr fun C hC ↦ by
    obtain ⟨η, rfl⟩ := isClosed_iff_exists_zeroLocus.mp hC
    have hpre : (quotientOrderIso hm θ).invFun ⁻¹' zeroLocus η =
        Subtype.val ⁻¹' zeroLocus (η.comap θ.quotMk) := by
      ext p; simp only [Set.mem_preimage, mem_zeroLocus_iff]
      change η ≤ θ.correspondence ⟨p.1, p.2⟩ ↔ η.comap θ.quotMk ≤ (p.1 : L.Congruence M)
      rw [Congruence.correspondence_apply_eq_map θ p.2]
      exact ⟨fun h ↦ (Congruence.comap_mono θ.quotMk h).trans
          (Congruence.comap_map_of_surjective_of_ker_le θ.quotMk_surjective
            (θ.ker_quotMk.le.trans p.2)).le,
        fun h ↦ by
          have h' := Congruence.map_mono θ.quotMk h
          rwa [Congruence.map_comap_of_surjective θ.quotMk_surjective] at h'⟩
    exact hpre ▸ (isClosed_zeroLocus (η.comap θ.quotMk)).preimage continuous_subtype_val

/-- Definitional unfolding of `PrimeSpectrum.quotientHomeomorph`. -/
theorem quotientHomeomorph_def (hm : IsDayTermSeqOn L M m) (θ : L.Congruence M)
    (q : L.PrimeSpectrum θ.Quotient) :
    quotientHomeomorph hm θ q = quotientOrderIso hm θ q := rfl

@[simp, grind =] theorem quotientHomeomorph_apply_coe (hm : IsDayTermSeqOn L M m)
    (θ : L.Congruence M) (q : L.PrimeSpectrum θ.Quotient) :
    ((quotientHomeomorph hm θ q).1 : L.Congruence M) =
      (q : L.Congruence θ.Quotient).comap θ.quotMk := rfl

@[simp, grind =] theorem quotientHomeomorph_symm_apply_coe (hm : IsDayTermSeqOn L M m)
    (θ : L.Congruence M) (p : zeroLocus θ) :
    ((quotientHomeomorph hm θ).symm p : L.Congruence θ.Quotient) =
      θ.correspondence ⟨p.1, p.2⟩ := rfl

end PrimeSpectrum

end SurjectiveAndQuotientSpectrum

/-! ### Finite Direct Product Spectrum Decomposition -/

section FiniteProductSpectrum

variable {L : Language.{u, v}} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]

private lemma comap_proj_eq_pi_update [DecidableEq ι] (i : ι) (θ : L.Congruence (A i)) :
    θ.comap (Hom.proj L A i) = Congruence.pi (Function.update (fun _ ↦ ⊤) i θ) := by
  ext x y
  simp only [Congruence.comap_rel, Hom.proj_apply, Congruence.pi_rel]
  refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
  by_cases hj : j = i
  · subst hj; simpa using h
  · simp [hj]

private lemma pi_le_comap_proj_iff [∀ i, Nonempty (A i)] (θ : ∀ j, L.Congruence (A j))
    (i : ι) (ψ : L.Congruence (A i)) :
    Congruence.pi θ ≤ ψ.comap (Hom.proj L A i) ↔ θ i ≤ ψ := by
  classical
  rw [comap_proj_eq_pi_update i ψ, Congruence.pi_le_pi_iff]
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using h
  · simp [hj]

private lemma comap_proj_le_comap_proj_iff [∀ i, Nonempty (A i)] {i j : ι}
    {ϕ : L.Congruence (A i)} {ψ : L.Congruence (A j)} (hψ : ψ ≠ ⊤) :
    ϕ.comap (Hom.proj L A i) ≤ ψ.comap (Hom.proj L A j) ↔
      ∃ h : i = j, h ▸ ϕ ≤ ψ := by
  classical
  rw [comap_proj_eq_pi_update i ϕ, comap_proj_eq_pi_update j ψ, Congruence.pi_le_pi_iff]
  constructor
  · intro hle
    have hij : i = j := by
      by_contra hne
      have hj := hle j
      simp only [Function.update_of_ne (Ne.symm hne), Function.update_self, top_le_iff] at hj
      exact hψ hj
    subst hij
    exact ⟨rfl, by simpa using hle i⟩
  · rintro ⟨rfl, hle⟩ k
    by_cases hk : k = i
    · subst hk; simpa using hle
    · simp [hk]

/-- Pulling back along a coordinate projection preserves and reflects primality when all factors
are nonempty and share Day shifting terms. -/
theorem isPrime_comap_proj_iff [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (i : ι) {ϕ : L.Congruence (A i)} :
    (ϕ.comap (Hom.proj L A i)).IsPrime ↔ ϕ.IsPrime :=
  ((IsDayTermSeqOn.pi hm).isPrime_comap_iff_of_surjective (Congruence.proj_surjective i)).symm

private lemma existsUnique_comap_proj_of_isPrime [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) {α : L.Congruence (∀ i, A i)} (hα : α.IsPrime) :
    ∃! p : Σ i, L.PrimeSpectrum (A i),
      (p.2 : L.Congruence (A p.1)).comap (Hom.proj L A p.1) = α := by
  classical
  obtain ⟨θ, rfl⟩ := hfac α
  have hex : ∃ i : ι, θ i ≠ ⊤ := by
    by_contra hall
    push Not at hall
    exact hα.ne_top (by rw [show θ = fun _ ↦ ⊤ from funext hall, Congruence.pi_top])
  obtain ⟨i, hi⟩ := hex
  let a : ∀ j, L.Congruence (A j) := Function.update (fun _ ↦ ⊤) i ⊥
  let b : ∀ j, L.Congruence (A j) := Function.update (fun _ ↦ ⊥) i ⊤
  have hcomm_bot : (Congruence.pi a).commutator (Congruence.pi b) = ⊥ := by
    rw [Congruence.commutator_pi hm a b]
    have hpoint : (fun j ↦ (a j).commutator (b j)) = fun _ ↦ ⊥ := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [a, b]
      · simp [a, b, hj]
    rw [hpoint, Congruence.pi_bot]
  have ha_le : Congruence.pi a ≤ Congruence.pi θ := by
    rcases hα.le_or_le (hcomm_bot.le.trans bot_le) with ha | hb
    · exact ha
    · exfalso
      have hbi : b i ≤ θ i := (Congruence.pi_le_pi_iff.mp hb) i
      simp only [b, Function.update_self, top_le_iff] at hbi
      exact hi hbi
  have hθ_eq : Congruence.pi θ = (θ i).comap (Hom.proj L A i) := by
    rw [comap_proj_eq_pi_update i (θ i)]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj]
      have haj : a j ≤ θ j := (Congruence.pi_le_pi_iff.mp ha_le) j
      simp only [a, Function.update_of_ne hj, top_le_iff] at haj
      exact haj
  have hθi_prime : (θ i).IsPrime := (isPrime_comap_proj_iff hm i).mp (hθ_eq ▸ hα)
  refine ⟨⟨i, ⟨θ i, hθi_prime⟩⟩, hθ_eq.symm, ?_⟩
  rintro ⟨j, ψ⟩ hψeq
  have hle1 : (ψ : L.Congruence (A j)).comap (Hom.proj L A j) ≤ (θ i).comap (Hom.proj L A i) :=
    (hψeq.trans hθ_eq).le
  have hle2 : (θ i).comap (Hom.proj L A i) ≤ (ψ : L.Congruence (A j)).comap (Hom.proj L A j) :=
    (hθ_eq.symm.trans hψeq.symm).le
  obtain ⟨rfl, h1⟩ := (comap_proj_le_comap_proj_iff hθi_prime.ne_top).mp hle1
  obtain ⟨_, h2⟩ := (comap_proj_le_comap_proj_iff ψ.2.ne_top).mp hle2
  exact Sigma.ext rfl (heq_of_eq (PrimeSpectrum.ext (le_antisymm h1 h2)))

/-- **Finite Product Prime Spectrum Set**: for a finite family of nonempty `L`-structures sharing
Day shifting terms with factorable product congruences, `Spec(∏ i, A i)` is the union of the
projection pullbacks of `Spec(A i)`. -/
theorem primeSpectrumSet_pi [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) :
    primeSpectrumSet L (∀ i, A i) =
      ⋃ i : ι, (fun ϕ : L.Congruence (A i) ↦ ϕ.comap (Hom.proj L A i)) ''
        primeSpectrumSet L (A i) := by
  ext α
  simp only [mem_primeSpectrumSet_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hα
    obtain ⟨⟨i, p⟩, hp, _⟩ := existsUnique_comap_proj_of_isPrime hm hfac hα
    exact ⟨i, p, p.2, hp⟩
  · rintro ⟨i, ϕ, hϕ, rfl⟩
    exact (isPrime_comap_proj_iff hm i).mpr hϕ

namespace PrimeSpectrum

/-- **Finite Product Spectrum Order Isomorphism**: for a finite family of nonempty `L`-structures
sharing Day shifting terms with factorable product congruences, `(i, ϕ) ↦ π_i*(ϕ)` is an order
isomorphism `(Σ i, Spec(A i)) ≃o Spec(∏ i, A i)`. -/
noncomputable def piOrderIso [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) :
    (Σ i, L.PrimeSpectrum (A i)) ≃o L.PrimeSpectrum (∀ i, A i) where
  toEquiv := _root_.Equiv.ofBijective
    (fun p : Σ i, L.PrimeSpectrum (A i) ↦
      ⟨(p.2 : L.Congruence (A p.1)).comap (Hom.proj L A p.1),
       (isPrime_comap_proj_iff hm p.1).mpr p.2.2⟩)
    ⟨fun ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ heq ↦ by
      have hval : (p₁ : L.Congruence (A i₁)).comap (Hom.proj L A i₁) =
          (p₂ : L.Congruence (A i₂)).comap (Hom.proj L A i₂) := congrArg Subtype.val heq
      obtain ⟨rfl, h1⟩ := (comap_proj_le_comap_proj_iff p₂.2.ne_top).mp hval.le
      obtain ⟨_, h2⟩ := (comap_proj_le_comap_proj_iff p₁.2.ne_top).mp hval.ge
      exact Sigma.ext rfl (heq_of_eq (ext (le_antisymm h1 h2))),
     fun q ↦ by
      obtain ⟨p, hp, _⟩ := existsUnique_comap_proj_of_isPrime hm hfac q.2
      exact ⟨p, ext hp⟩⟩
  map_rel_iff' := fun {a b} ↦ by
    rcases a with ⟨i, p⟩
    rcases b with ⟨j, q⟩
    change (p : L.Congruence (A i)).comap (Hom.proj L A i) ≤
        (q : L.Congruence (A j)).comap (Hom.proj L A j) ↔
      (⟨i, p⟩ : Σ k, L.PrimeSpectrum (A k)) ≤ ⟨j, q⟩
    refine (comap_proj_le_comap_proj_iff (L := L) (A := A) (i := i) (j := j)
      (ϕ := (p : L.Congruence (A i))) (ψ := (q : L.Congruence (A j))) q.coe_isPrime.ne_top).trans ?_
    rw [Sigma.le_def]
    exact ⟨fun ⟨h, hle⟩ ↦ ⟨h, by cases h; exact hle⟩,
      fun ⟨h, hle⟩ ↦ ⟨h, by cases h; exact hle⟩⟩

/-- Underlying congruence of `piOrderIso hm hfac ⟨i, p⟩` is `p.comap (Hom.proj L A i)`. -/
@[simp, grind =] theorem piOrderIso_apply_coe [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) (p : Σ i, L.PrimeSpectrum (A i)) :
    (piOrderIso hm hfac p : L.Congruence (∀ j, A j)) =
      (p.2 : L.Congruence (A p.1)).comap (Hom.proj L A p.1) := rfl

/-- **Finite Product Spectrum Homeomorphism**: for a finite family of nonempty `L`-structures
sharing Day shifting terms with factorable product congruences, `(i, ϕ) ↦ π_i*(ϕ)` is a
Stone-topology homeomorphism `(Σ i, Spec(A i)) ≃ₜ Spec(∏ i, A i)`. -/
noncomputable def piHomeomorph [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) :
    (Σ i, L.PrimeSpectrum (A i)) ≃ₜ L.PrimeSpectrum (∀ i, A i) where
  toEquiv := (piOrderIso hm hfac).toEquiv
  continuous_toFun := continuous_sigma_iff.mpr fun i ↦ continuous_iff_isClosed.mpr fun C hC ↦ by
    obtain ⟨γ, rfl⟩ := isClosed_iff_exists_zeroLocus.mp hC
    have hpre : (fun p : L.PrimeSpectrum (A i) ↦ (piOrderIso hm hfac).toFun ⟨i, p⟩) ⁻¹'
        zeroLocus γ = zeroLocus (γ.map (Hom.proj L A i)) := by
      ext p
      simp only [Set.mem_preimage, mem_zeroLocus_iff, OrderIso.toFun_eq_coe, piOrderIso_apply_coe,
        Congruence.map_le_iff]
    exact hpre ▸ isClosed_zeroLocus (γ.map (Hom.proj L A i))
  continuous_invFun := continuous_iff_isClosed.mpr fun C hC ↦ by
    rw [isClosed_sigma_iff] at hC
    choose θ hθ using fun i ↦ isClosed_iff_exists_zeroLocus.mp (hC i)
    have hpre : (piOrderIso hm hfac).invFun ⁻¹' C = zeroLocus (Congruence.pi θ) := by
      ext q; rw [Set.mem_preimage]
      obtain ⟨⟨i, p⟩, rfl⟩ := (piOrderIso hm hfac).surjective q
      change (piOrderIso hm hfac).symm (piOrderIso hm hfac ⟨i, p⟩) ∈ C ↔ _
      rw [OrderIso.symm_apply_apply, mem_zeroLocus_iff, piOrderIso_apply_coe,
        pi_le_comap_proj_iff]
      have hmem : (⟨i, p⟩ : Σ j, L.PrimeSpectrum (A j)) ∈ C ↔ p ∈ Sigma.mk i ⁻¹' C := Iff.rfl
      rw [hmem, hθ i, mem_zeroLocus_iff]
    exact hpre ▸ isClosed_zeroLocus (Congruence.pi θ)

/-- Definitional unfolding of `PrimeSpectrum.piHomeomorph`. -/
theorem piHomeomorph_def [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) (p : Σ i, L.PrimeSpectrum (A i)) :
    piHomeomorph hm hfac p = piOrderIso hm hfac p := rfl

@[simp, grind =] theorem piHomeomorph_apply_coe [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) (p : Σ i, L.PrimeSpectrum (A i)) :
    (piHomeomorph hm hfac p : L.Congruence (∀ j, A j)) =
      (p.2 : L.Congruence (A p.1)).comap (Hom.proj L A p.1) := rfl

end PrimeSpectrum

/-- Zero locus of a factor pullback congruence `π_i*(θ)` in `Spec(∏ j, A j)` equals the image of
`V_{A_i}(θ)` under the `i`-th summand embedding. -/
theorem zeroLocus_pi_factor [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) (i : ι) (θ : L.Congruence (A i)) :
    PrimeSpectrum.zeroLocus (θ.comap (Hom.proj L A i)) =
      (fun p : L.PrimeSpectrum (A i) ↦ PrimeSpectrum.piOrderIso hm hfac ⟨i, p⟩) ''
        PrimeSpectrum.zeroLocus θ := by
  ext q
  obtain ⟨⟨j, r⟩, rfl⟩ := (PrimeSpectrum.piOrderIso hm hfac).surjective q
  simp only [PrimeSpectrum.mem_zeroLocus_iff, PrimeSpectrum.piOrderIso_apply_coe, Set.mem_image,
    (PrimeSpectrum.piOrderIso hm hfac).injective.eq_iff, Sigma.mk.inj_iff]
  rw [comap_proj_le_comap_proj_iff (i := i) (j := j) (ϕ := θ) (ψ := r) r.coe_isPrime.ne_top]
  exact ⟨fun ⟨h, hle⟩ ↦ by subst h; exact ⟨r, hle, rfl, HEq.rfl⟩,
    fun ⟨p, hp, h, hpr⟩ ↦ by subst h; cases eq_of_heq hpr; exact ⟨rfl, hp⟩⟩

/-- Zero locus of a product congruence `∏ i, θ i` in `Spec(∏ i, A i)` is the union over `i` of
the embedded zero loci `V_{A_i}(θ i)`. -/
theorem zeroLocus_pi [Finite ι] [∀ i, Nonempty (A i)] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (hfac : HasFactorablePiCongruences L A) (θ : ∀ i, L.Congruence (A i)) :
    PrimeSpectrum.zeroLocus (Congruence.pi θ) =
      ⋃ i : ι, (fun p : L.PrimeSpectrum (A i) ↦ PrimeSpectrum.piOrderIso hm hfac ⟨i, p⟩) ''
        PrimeSpectrum.zeroLocus (θ i) := by
  ext q
  obtain ⟨⟨j, r⟩, rfl⟩ := (PrimeSpectrum.piOrderIso hm hfac).surjective q
  simp only [PrimeSpectrum.mem_zeroLocus_iff, PrimeSpectrum.piOrderIso_apply_coe,
    pi_le_comap_proj_iff, Set.mem_iUnion, Set.mem_image,
    (PrimeSpectrum.piOrderIso hm hfac).injective.eq_iff, Sigma.mk.inj_iff]
  exact ⟨fun hle ↦ ⟨j, r, hle, rfl, HEq.rfl⟩,
    fun ⟨_, p, hp, h, hpr⟩ ↦ by subst h; cases eq_of_heq hpr; exact hp⟩

end FiniteProductSpectrum

/-! ### Separation Witnesses: `BoolAnd` and `BoolXor` -/

section SeparationWitnesses

private lemma eq_bot_or_eq_top_of_two_bool {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (e : M ≃ Bool) (c : L.Congruence M) : c = ⊥ ∨ c = ⊤ := by
  by_cases h : c (e.symm false) (e.symm true)
  · right
    refine Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [← e.symm_apply_apply x, ← e.symm_apply_apply y]
    cases e x <;> cases e y
    · exact c.refl _
    · exact h
    · exact c.symm h
    · exact c.refl _
  · left
    refine Congruence.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ c.refl x⟩
    by_contra hne
    have hbool : e x ≠ e y := fun heq ↦ hne (e.injective heq)
    rw [← e.symm_apply_apply x, ← e.symm_apply_apply y] at hxy
    cases h1 : e x <;> cases h2 : e y
    · exact hbool (h1.trans h2.symm)
    · rw [h1, h2] at hxy; exact h hxy
    · rw [h1, h2] at hxy; exact h (c.symm hxy)
    · exact hbool (h1.trans h2.symm)

private lemma card_bot_quotient_eq_two {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (e : M ≃ Bool) : Nat.card (⊥ : L.Congruence M).Quotient = 2 := by
  have heq : (⊥ : L.Congruence M).Quotient ≃ M :=
    (_root_.Equiv.ofBijective (⊥ : L.Congruence M).quotMk
      ⟨fun x y h ↦ Congruence.bot_rel.mp (Congruence.quotMk_eq_iff.mp h),
       (⊥ : L.Congruence M).quotMk_surjective⟩).symm
  rw [Nat.card_congr (heq.trans e), Nat.card_eq_fintype_card, Fintype.card_bool]

private def boolAndEquivBool : BoolAnd ≃ Bool :=
  ⟨BoolAnd.toBool, BoolAnd.ofBool, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def boolXorEquivBool : BoolXor ≃ Bool :=
  ⟨BoolXor.toBool, BoolXor.ofBool, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma set_eq_singleton_bot_boolAnd {S : Set (binLanguage.Congruence BoolAnd)}
    (hbot : (⊥ : binLanguage.Congruence BoolAnd) ∈ S)
    (htop : (⊤ : binLanguage.Congruence BoolAnd) ∉ S) : S = {⊥} := by
  ext c; simp only [Set.mem_singleton_iff]
  rcases eq_bot_or_eq_top_of_two_bool boolAndEquivBool c with rfl | rfl
  · exact iff_of_true hbot rfl
  · exact iff_of_false htop (Congruence.bot_ne_top_iff.mpr inferInstance).symm

/-- On `BoolAnd`, `⊥` is a prime congruence. -/
theorem isPrime_bot_boolAnd : (⊥ : binLanguage.Congruence BoolAnd).IsPrime := by
  refine ⟨Congruence.bot_ne_top_iff.mpr inferInstance, fun α β h ↦ ?_⟩
  rcases eq_bot_or_eq_top_of_two_bool boolAndEquivBool α with rfl | rfl
  · exact Or.inl le_rfl
  · rcases eq_bot_or_eq_top_of_two_bool boolAndEquivBool β with rfl | rfl
    · exact Or.inr le_rfl
    · rw [commutator_top_boolAnd] at h
      exact (Congruence.bot_ne_top_iff.mpr inferInstance (top_le_iff.mp h)).elim

/-- On `BoolAnd`, `⊤` is not a prime congruence. -/
theorem not_isPrime_top_boolAnd : ¬ (⊤ : binLanguage.Congruence BoolAnd).IsPrime :=
  Congruence.not_isPrime_top

/-- On `BoolAnd`, `Spec(BoolAnd) = {⊥}`. -/
theorem primeSpectrumSet_boolAnd : primeSpectrumSet binLanguage BoolAnd = {⊥} :=
  set_eq_singleton_bot_boolAnd isPrime_bot_boolAnd not_isPrime_top_boolAnd

/-- On `BoolAnd`, `Min(BoolAnd) = {⊥}`. -/
theorem minimalPrimeSpectrumSet_boolAnd : minimalPrimeSpectrumSet binLanguage BoolAnd = {⊥} :=
  set_eq_singleton_bot_boolAnd ⟨isPrime_bot_boolAnd, fun _ _ _ ↦ bot_le⟩
    (fun h ↦ not_isPrime_top_boolAnd h.isPrime)

/-- On `BoolAnd`, `Max(BoolAnd) = {⊥}`. -/
theorem maximalSpectrumSet_boolAnd : maximalSpectrumSet binLanguage BoolAnd = {⊥} :=
  set_eq_singleton_bot_boolAnd
    (twoClassCongruenceSet_subset_maximalSpectrumSet (card_bot_quotient_eq_two boolAndEquivBool))
    (fun h ↦ h.1 rfl)

/-- On `BoolAnd`, `Con_2(BoolAnd) = {⊥}`. -/
theorem twoClassCongruenceSet_boolAnd : twoClassCongruenceSet binLanguage BoolAnd = {⊥} :=
  set_eq_singleton_bot_boolAnd (card_bot_quotient_eq_two boolAndEquivBool) fun h ↦
    (twoClassCongruenceSet_subset_maximalSpectrumSet h).1 rfl

/-- On `BoolAnd`, `⊥` is radical. -/
theorem isRadical_bot_boolAnd : (⊥ : binLanguage.Congruence BoolAnd).IsRadical :=
  isPrime_bot_boolAnd.isRadical

/-- On `BoolAnd`, `{(0, 1), (1, 0)}` (the complement of `⊥`) is an $m$-system. -/
theorem isMSystem_compl_bot_boolAnd :
    IsMSystem binLanguage BoolAnd {p : BoolAnd × BoolAnd | p.1 ≠ p.2} := by
  simpa only [Congruence.bot_rel] using
    Congruence.isPrime_iff_isMSystem_compl.mp isPrime_bot_boolAnd

/-- `binLanguage.PrimeSpectrum BoolAnd` is nonempty (contains `⊥`). -/
theorem nonempty_primeSpectrum_boolAnd : Nonempty (binLanguage.PrimeSpectrum BoolAnd) :=
  ⟨⟨⊥, isPrime_bot_boolAnd⟩⟩

/-- `binLanguage.PrimeSpectrum BoolAnd` is compact in the Stone topology (a one-point space). -/
theorem compactSpace_primeSpectrum_boolAnd : CompactSpace (binLanguage.PrimeSpectrum BoolAnd) := by
  have hbot : ∀ p : binLanguage.PrimeSpectrum BoolAnd, (p : binLanguage.Congruence BoolAnd) = ⊥ :=
    fun p ↦ Set.mem_singleton_iff.mp (primeSpectrumSet_boolAnd ▸ p.coe_isPrime)
  have : Subsingleton (binLanguage.PrimeSpectrum BoolAnd) :=
    ⟨fun p q ↦ PrimeSpectrum.ext ((hbot p).trans (hbot q).symm)⟩
  infer_instance

/-- On `BoolXor`, `⊥` is a two-class congruence (`⊥ ∈ Con_2(BoolXor)`). -/
theorem mem_twoClassCongruenceSet_bot_boolXor :
    (⊥ : binLanguage.Congruence BoolXor) ∈ twoClassCongruenceSet binLanguage BoolXor :=
  card_bot_quotient_eq_two boolXorEquivBool

/-- On `BoolXor`, `⊥` is maximal (`⊥ ∈ Max(BoolXor)`). -/
theorem mem_maximalSpectrumSet_bot_boolXor :
    (⊥ : binLanguage.Congruence BoolXor) ∈ maximalSpectrumSet binLanguage BoolXor :=
  twoClassCongruenceSet_subset_maximalSpectrumSet mem_twoClassCongruenceSet_bot_boolXor

/-- On the abelian structure `BoolXor`, `⊥` is not prime (witnessing that maximal and two-class
congruences need not be prime when `[⊤, ⊤] = ⊤` is omitted). -/
theorem not_isPrime_bot_boolXor : ¬ (⊥ : binLanguage.Congruence BoolXor).IsPrime := fun h ↦ by
  have hcomm : (⊤ : binLanguage.Congruence BoolXor).commutator ⊤ ≤ ⊥ :=
    (isAbelianStructure_boolXor.commutator_eq_bot ⊤ ⊤).le
  exact (h.le_or_le hcomm).elim
    (fun htop ↦ Congruence.bot_ne_top_iff.mpr inferInstance (top_le_iff.mp htop))
    (fun htop ↦ Congruence.bot_ne_top_iff.mpr inferInstance (top_le_iff.mp htop))

/-- On `BoolXor`, `Spec(BoolXor) = ∅`. -/
theorem primeSpectrumSet_boolXor : primeSpectrumSet binLanguage BoolXor = ∅ := by
  ext c; simp only [mem_primeSpectrumSet_iff, Set.mem_empty_iff_false, iff_false]
  rcases eq_bot_or_eq_top_of_two_bool boolXorEquivBool c with rfl | rfl
  · exact not_isPrime_bot_boolXor
  · exact Congruence.not_isPrime_top

/-- On `BoolXor`, the radical of `⊥` is `⊤` (the empty infimum). -/
theorem radical_bot_boolXor : (⊥ : binLanguage.Congruence BoolXor).radical = ⊤ :=
  top_le_iff.mp fun _ _ _ ↦ (Congruence.radical_rel ⊥).mpr fun _ hϕ _ ↦
    (primeSpectrumSet_boolXor ▸ mem_primeSpectrumSet_iff.mpr hϕ).elim

/-- On `BoolXor`, `⊥` is not radical (`⊥.radical = ⊤ ≠ ⊥`). -/
theorem not_isRadical_bot_boolXor : ¬ (⊥ : binLanguage.Congruence BoolXor).IsRadical := fun h ↦ by
  rw [Congruence.isRadical_iff, radical_bot_boolXor] at h
  exact Congruence.bot_ne_top_iff.mpr inferInstance h.symm

end SeparationWitnesses

end FirstOrder.Language
