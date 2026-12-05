module

public import PaperLib.SetTheory.InnerModel.PermAction
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Small.Basic
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Cumulative Hierarchy with Atoms: Finite Subsets, `HF(Z)`, and General Group Actions

Extending the canonical ZFA universe `PaperLib.SetTheory.ZFASet.{u} A` from
`PaperLib.SetTheory.InnerModel.ZFASet` and `PaperLib.SetTheory.InnerModel.PermAction` (under
standard Lean axioms), this module develops `Type u`-indexed set formation, smallness of element
subtypes, canonical pure-set and von Neumann ordinal embeddings, finite subsets and the
hereditarily finite hierarchy `HF(Z)`, and the induced `∈`-automorphism action of an arbitrary
group `G` acting on `A` via `MulAction.toPermHom G A`.

## Main definitions

* `PaperLib.SetTheory.ZFASet.mkSet`: `Type u`-indexed set formation in `ZFASet.{u} A`.
* `PaperLib.SetTheory.ZFASet.atoms`: the ZFA set of all atoms in `A`.
* `PaperLib.SetTheory.ZFASet.ofPSet`, `PaperLib.SetTheory.ZFASet.ofZFSet`,
  `PaperLib.SetTheory.ZFASet.ofOrdinal`: canonical pure set and von Neumann ordinal embeddings.
* `PaperLib.SetTheory.ZFASet.ofFinset`, `PaperLib.SetTheory.ZFASet.IsFiniteSet`,
  `PaperLib.SetTheory.ZFASet.finSubsets`, `PaperLib.SetTheory.ZFASet.finSubsetsLe`,
  `PaperLib.SetTheory.ZFASet.hfStage`, `PaperLib.SetTheory.ZFASet.hereditarilyFinite`:
  finite subsets and the hereditarily finite hierarchy `HF(Z)`.
* `PaperLib.SetTheory.ZFASet.act`: induced `∈`-automorphism action of a group `G` acting on `A`
  via `MulAction.toPermHom G A`, avoiding any `MulAction` instance diamond with
  `PaperLib.SetTheory.ZFASet.instMulActionPerm`.

## Main results

* `PaperLib.SetTheory.ZFASet.small_elts`: `u`-smallness of element subtypes `{y // y ∈ x}`.
* `PaperLib.SetTheory.ZFASet.ofOrdinal_mem_ofOrdinal_iff`,
  `PaperLib.SetTheory.ZFASet.mem_ofOrdinal_iff`: membership characterization for embedded ordinals.
* `PaperLib.SetTheory.ZFASet.subset_hereditarilyFinite`,
  `PaperLib.SetTheory.ZFASet.ofFinset_mem_hereditarilyFinite`,
  `PaperLib.SetTheory.ZFASet.hereditarilyFinite_induction`: closure and induction for `HF(Z)`.
* `PaperLib.SetTheory.ZFASet.mem_act_iff`, `PaperLib.SetTheory.ZFASet.act_finSubsets`,
  `PaperLib.SetTheory.ZFASet.act_hereditarilyFinite`, `PaperLib.SetTheory.ZFASet.act_ofOrdinal`:
  equivariance of ZFA constructors and pointwise fixation of pure sets and ordinals.

## References

* T. J. Jech, *The Axiom of Choice*, Chapter 4, North-Holland, Amsterdam (1973),
  doi:10.1016/s0049-237x(08)x7090-9.
* N. Brunner, *75 years of independence proofs by Fraenkel-Mostowski permutation models*,
  Math. Japon. 43 (1996), 177–199.
-/

public section

universe u

namespace PaperLib.SetTheory

namespace ZFASet

variable {A : Type u}

/-- Construct a ZFA set from a `Type u`-indexed family of elements in `ZFASet.{u} A`. -/
noncomputable def mkSet (ι : Type u) (f : ι → ZFASet.{u} A) : ZFASet.{u} A := range f

@[simp] theorem isSet_mkSet (ι : Type u) (f : ι → ZFASet.{u} A) : (mkSet ι f).IsSet :=
  isSet_range f

theorem mem_mkSet_iff {ι : Type u} {f : ι → ZFASet.{u} A} {z : ZFASet.{u} A} :
    z ∈ mkSet ι f ↔ ∃ i, f i = z := by
  rw [mkSet, mem_range_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- The subtype of elements of any `x : ZFASet.{u} A` is `u`-small. -/
instance small_elts (x : ZFASet.{u} A) : Small.{u} {y : ZFASet.{u} A // y ∈ x} := by
  rcases isAtom_or_isSet x with hx | hx
  · exact ⟨PEmpty.{u + 1}, ⟨⟨fun y ↦ (hx.notMem y.2).elim, PEmpty.elim,
      fun y ↦ (hx.notMem y.2).elim, fun p ↦ PEmpty.elim p⟩⟩⟩
  · classical
    obtain ⟨ι, f, rfl⟩ := isSet_iff_exists_mk_set.mp hx
    have hm : ∀ y : {y // y ∈ mk (.set ι f)}, ∃ i : ι, mk (f i) = y.1 := fun ⟨y, hy⟩ ↦
      let ⟨i, hi⟩ := mem_mk_set_iff.mp hy; ⟨i, hi.symm⟩
    exact small_of_injective (f := fun y ↦ Classical.choose (hm y)) fun y₁ y₂ h ↦ Subtype.ext <|
      (Classical.choose_spec (hm y₁)).symm.trans
        ((congrArg (mk ∘ f) h).trans (Classical.choose_spec (hm y₂)))

private abbrev EltsIdx (x : ZFASet.{u} A) : Type u := Shrink.{u} {y : ZFASet.{u} A // y ∈ x}

private noncomputable def eltsVal (x : ZFASet.{u} A) (i : EltsIdx x) : ZFASet.{u} A :=
  ((equivShrink {y : ZFASet.{u} A // y ∈ x}).symm i).1

private theorem eltsVal_mem (x : ZFASet.{u} A) (i : EltsIdx x) : eltsVal x i ∈ x :=
  ((equivShrink {y : ZFASet.{u} A // y ∈ x}).symm i).2

private theorem mem_iff_exists_eltsIdx {x z : ZFASet.{u} A} :
    z ∈ x ↔ ∃ i : EltsIdx x, eltsVal x i = z :=
  ⟨fun hz ↦ ⟨equivShrink _ ⟨z, hz⟩, by simp [eltsVal]⟩, fun ⟨i, hi⟩ ↦ hi ▸ eltsVal_mem x i⟩

/-- The ZFA set of all atoms in `A`. -/
noncomputable def atoms : ZFASet.{u} A := atomsSet A

@[simp] theorem isSet_atoms : (atoms : ZFASet.{u} A).IsSet := isSet_atomsSet

theorem mem_atoms_iff {x : ZFASet.{u} A} :
    x ∈ (atoms : ZFASet.{u} A) ↔ ∃ a : A, x = atom a := mem_atomsSet_iff

/-! ### Pure sets and von Neumann ordinals -/

/-- Recursive realization of a pure `PSet.{u}` inside `ZFASet.{u} A`. -/
noncomputable def ofPSet : PSet.{u} → ZFASet.{u} A | ⟨α, f⟩ => mkSet α fun i ↦ ofPSet (f i)

@[simp] theorem isSet_ofPSet (p : PSet.{u}) : (ofPSet (A := A) p).IsSet := by
  cases p; exact isSet_mkSet _ _

theorem mem_ofPSet_iff {p : PSet.{u}} {z : ZFASet.{u} A} :
    z ∈ ofPSet (A := A) p ↔ ∃ i : p.Type, ofPSet (A := A) (p.Func i) = z := by
  cases p; exact mem_mkSet_iff

private theorem ofPSet_eq_ofPure_mk (p : PSet.{u}) :
    ofPSet (A := A) p = ofPure (U := A) (ZFSet.mk p) := by
  induction p with | mk α f ih =>
    refine ext_of_isSet (isSet_ofPSet _) (isSet_ofPure _) fun z ↦ ?_
    rw [mem_ofPSet_iff, mem_ofPure_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨ZFSet.mk (f i), ZFSet.mk_mem_iff.2 (PSet.func_mem ⟨α, f⟩ i),
      hi.symm.trans (ih i)⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    induction w using Quotient.inductionOn with | h q =>
      obtain ⟨i, hi⟩ := ZFSet.mk_mem_iff.1 (ZFSet.mk_eq q ▸ hw)
      exact ⟨i, (ih i).trans (ofPure_inj.2 (ZFSet.mk_eq q ▸ ZFSet.sound hi.symm))⟩

/-- Canonical embedding of pure sets `ZFSet.{u}` into `ZFASet.{u} A`. -/
noncomputable def ofZFSet : ZFSet.{u} ↪ ZFASet.{u} A :=
  ⟨ofPure (U := A), ofPure_injective⟩

@[simp] theorem ofZFSet_mk (p : PSet.{u}) :
    ofZFSet (A := A) (ZFSet.mk p) = ofPSet (A := A) p := by
  change ofPure (U := A) (ZFSet.mk p) = ofPSet (A := A) p
  exact (ofPSet_eq_ofPure_mk p).symm

@[simp] theorem isSet_ofZFSet (z : ZFSet.{u}) : (ofZFSet (A := A) z).IsSet := isSet_ofPure z

@[simp] theorem ofZFSet_mem_ofZFSet_iff {u z : ZFSet.{u}} :
    ofZFSet (A := A) u ∈ ofZFSet (A := A) z ↔ u ∈ z := ofPure_mem_ofPure_iff

theorem mem_ofZFSet_iff {w : ZFASet.{u} A} {z : ZFSet.{u}} :
    w ∈ ofZFSet (A := A) z ↔ ∃ u ∈ z, w = ofZFSet (A := A) u := mem_ofPure_iff

/-- Canonical embedding of pure von Neumann ordinals `Ordinal.{u}` into `ZFASet.{u} A`. -/
noncomputable def ofOrdinal : Ordinal.{u} ↪ ZFASet.{u} A :=
  Function.Embedding.trans ⟨Ordinal.toZFSet, Ordinal.toZFSet_injective⟩ ofZFSet

theorem ofOrdinal_def (α : Ordinal.{u}) :
    ofOrdinal (A := A) α = ofZFSet (A := A) α.toZFSet := by unfold ofOrdinal; rfl

@[simp] theorem isSet_ofOrdinal (α : Ordinal.{u}) : (ofOrdinal (A := A) α).IsSet := by
  rw [ofOrdinal_def]; exact isSet_ofZFSet _

@[simp] theorem ofOrdinal_mem_ofOrdinal_iff {α β : Ordinal.{u}} :
    ofOrdinal (A := A) α ∈ ofOrdinal (A := A) β ↔ α < β := by
  rw [ofOrdinal_def, ofOrdinal_def, ofZFSet_mem_ofZFSet_iff, Ordinal.toZFSet_mem_toZFSet_iff]

theorem mem_ofOrdinal_iff {x : ZFASet.{u} A} {α : Ordinal.{u}} :
    x ∈ ofOrdinal (A := A) α ↔ ∃ β < α, x = ofOrdinal (A := A) β := by
  rw [ofOrdinal_def, mem_ofZFSet_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun ⟨β, hβ, h⟩ ↦
    ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hβ, h.trans (ofOrdinal_def β)⟩⟩
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hu
  exact ⟨β, hβ, h.trans (ofOrdinal_def β).symm⟩

/-! ### Finite sets and hereditarily finite sets `HF(Z)` -/

/-- Realize a `Finset (ZFASet.{u} A)` as an internal ZFA set via `ULift.{u} (Fin s.card)`. -/
noncomputable def ofFinset (s : Finset (ZFASet.{u} A)) : ZFASet.{u} A :=
  mkSet (ULift.{u} (Fin s.card)) fun i ↦
    ((Fintype.equivFin {x // x ∈ s}).symm (i.down.cast (Fintype.card_coe s).symm)).1

@[simp] theorem isSet_ofFinset (s : Finset (ZFASet.{u} A)) : (ofFinset s).IsSet := isSet_mkSet _ _

@[simp] theorem mem_ofFinset_iff {s : Finset (ZFASet.{u} A)} {z : ZFASet.{u} A} :
    z ∈ ofFinset s ↔ z ∈ s := by
  rw [ofFinset, mem_mkSet_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((Fintype.equivFin {x // x ∈ s}).symm _).2,
    fun hz ↦ ⟨⟨(Fintype.equivFin {x // x ∈ s} ⟨z, hz⟩).cast (Fintype.card_coe s)⟩, by simp⟩⟩

@[simp] theorem ofFinset_inj {s₁ s₂ : Finset (ZFASet.{u} A)} :
    ofFinset s₁ = ofFinset s₂ ↔ s₁ = s₂ :=
  ⟨fun h ↦ Finset.ext fun z ↦ by rw [← mem_ofFinset_iff, h, mem_ofFinset_iff], congrArg ofFinset⟩

@[simp] theorem ofFinset_empty : ofFinset (∅ : Finset (ZFASet.{u} A)) = ∅ :=
  ext_of_isSet (isSet_ofFinset _) isSet_empty fun _ ↦ by simp

/-- Predicate asserting that `x : ZFASet.{u} A` is a ZFA set with finitely many elements. -/
def IsFiniteSet (x : ZFASet.{u} A) : Prop := x.IsSet ∧ {y : ZFASet.{u} A | y ∈ x}.Finite

theorem isFiniteSet_def (x : ZFASet.{u} A) :
    x.IsFiniteSet ↔ x.IsSet ∧ {y : ZFASet.{u} A | y ∈ x}.Finite := by unfold IsFiniteSet; rfl

theorem isFiniteSet_iff_exists_finset {x : ZFASet.{u} A} :
    x.IsFiniteSet ↔ ∃ s : Finset (ZFASet.{u} A), x = ofFinset s := by
  rw [isFiniteSet_def]
  refine ⟨fun ⟨hx, hfin⟩ ↦ ⟨hfin.toFinset, ext_of_isSet hx (isSet_ofFinset _) fun _ ↦ by simp⟩, ?_⟩
  rintro ⟨s, rfl⟩; refine ⟨isSet_ofFinset s, ?_⟩; convert s.finite_toSet using 1; ext; simp

@[simp] theorem isFiniteSet_ofFinset (s : Finset (ZFASet.{u} A)) : (ofFinset s).IsFiniteSet :=
  isFiniteSet_iff_exists_finset.2 ⟨s, rfl⟩

/-- The ZFA set `[Z]^{< ω}` of all finite subsets of `Z : ZFASet.{u} A`. -/
noncomputable def finSubsets (Z : ZFASet.{u} A) : ZFASet.{u} A := sep (powerset Z) IsFiniteSet

@[simp] theorem isSet_finSubsets (Z : ZFASet.{u} A) : (finSubsets Z).IsSet := isSet_sep _ _

theorem mem_finSubsets_iff {Z x : ZFASet.{u} A} :
    x ∈ finSubsets Z ↔ ∃ s : Finset (ZFASet.{u} A), (∀ y ∈ s, y ∈ Z) ∧ x = ofFinset s := by
  rw [finSubsets, mem_sep_iff, mem_powerset_iff, isFiniteSet_iff_exists_finset]
  exact ⟨fun ⟨⟨_, hsub⟩, s, hs⟩ ↦ ⟨s, fun y hy ↦ hsub y (hs ▸ mem_ofFinset_iff.2 hy), hs⟩,
    fun ⟨s, hsub, hx⟩ ↦ hx ▸ ⟨⟨isSet_ofFinset s, fun y hy ↦ hsub y (mem_ofFinset_iff.1 hy)⟩,
      s, rfl⟩⟩

/-- The ZFA set `[Z]^{≤ n}` of finite subsets of `Z` of cardinality at most `n`. -/
noncomputable def finSubsetsLe (Z : ZFASet.{u} A) (n : ℕ) : ZFASet.{u} A :=
  sep (powerset Z) fun x ↦ ∃ s : Finset (ZFASet.{u} A), s.card ≤ n ∧ x = ofFinset s

@[simp] theorem isSet_finSubsetsLe (Z : ZFASet.{u} A) (n : ℕ) : (finSubsetsLe Z n).IsSet :=
  isSet_sep _ _

theorem mem_finSubsetsLe_iff {Z x : ZFASet.{u} A} {n : ℕ} :
    x ∈ finSubsetsLe Z n ↔
      ∃ s : Finset (ZFASet.{u} A), s.card ≤ n ∧ (∀ y ∈ s, y ∈ Z) ∧ x = ofFinset s := by
  rw [finSubsetsLe, mem_sep_iff, mem_powerset_iff]
  exact ⟨fun ⟨⟨_, hsub⟩, s, hle, hs⟩ ↦
      ⟨s, hle, fun y hy ↦ hsub y (hs ▸ mem_ofFinset_iff.2 hy), hs⟩,
    fun ⟨s, hle, hsub, hx⟩ ↦
      hx ▸ ⟨⟨isSet_ofFinset s, fun y hy ↦ hsub y (mem_ofFinset_iff.1 hy)⟩, s, hle, rfl⟩⟩

/-- Finite stage `HF_n(Z)` of the hereditarily finite hierarchy over `Z : ZFASet.{u} A`. -/
noncomputable def hfStage (Z : ZFASet.{u} A) : ℕ → ZFASet.{u} A
  | 0 => sep Z fun _ ↦ True
  | n + 1 => hfStage Z n ∪ finSubsets (hfStage Z n)

theorem hfStage_zero (Z : ZFASet.{u} A) : hfStage Z 0 = sep Z (fun _ ↦ True) := by
  conv_lhs => unfold hfStage

theorem hfStage_succ (Z : ZFASet.{u} A) (n : ℕ) :
    hfStage Z (n + 1) = hfStage Z n ∪ finSubsets (hfStage Z n) := by
  conv_lhs => unfold hfStage

@[simp] theorem isSet_hfStage (Z : ZFASet.{u} A) : ∀ n : ℕ, (hfStage Z n).IsSet
  | 0 => isSet_sep _ _
  | n + 1 => isSet_union (hfStage Z n) (finSubsets (hfStage Z n))

@[simp] theorem mem_hfStage_zero_iff {Z x : ZFASet.{u} A} : x ∈ hfStage Z 0 ↔ x ∈ Z := by
  simp [hfStage]

@[simp] theorem mem_hfStage_succ_iff {Z x : ZFASet.{u} A} {n : ℕ} :
    x ∈ hfStage Z (n + 1) ↔ x ∈ hfStage Z n ∨ x ∈ finSubsets (hfStage Z n) := by
  simp [hfStage_succ]

theorem hfStage_mono {Z : ZFASet.{u} A} {m n : ℕ} (h : m ≤ n) {x : ZFASet.{u} A}
    (hx : x ∈ hfStage Z m) : x ∈ hfStage Z n := by
  induction h with | refl => exact hx | step _ ih => exact mem_hfStage_succ_iff.2 (Or.inl ih)

/-- The ZFA set `HF(Z)` of hereditarily finite sets over `Z : ZFASet.{u} A`. -/
noncomputable def hereditarilyFinite (Z : ZFASet.{u} A) : ZFASet.{u} A :=
  sUnion (mkSet (ULift.{u} ℕ) fun n ↦ hfStage Z n.down)

@[simp] theorem isSet_hereditarilyFinite (Z : ZFASet.{u} A) : (hereditarilyFinite Z).IsSet :=
  isSet_sUnion _

theorem mem_hereditarilyFinite_iff {Z x : ZFASet.{u} A} :
    x ∈ hereditarilyFinite Z ↔ ∃ n : ℕ, x ∈ hfStage Z n := by
  rw [hereditarilyFinite, mem_sUnion_iff]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨hfStage Z n, mem_mkSet_iff.2 ⟨⟨n⟩, rfl⟩, hn⟩⟩
  rintro ⟨_, hy, hxy⟩; obtain ⟨⟨n⟩, rfl⟩ := mem_mkSet_iff.1 hy; exact ⟨n, hxy⟩

/-- Every element of `Z` belongs to `hereditarilyFinite Z`. -/
theorem subset_hereditarilyFinite {Z y : ZFASet.{u} A} (hy : y ∈ Z) : y ∈ hereditarilyFinite Z :=
  mem_hereditarilyFinite_iff.2 ⟨0, mem_hfStage_zero_iff.2 hy⟩

/-- Closure of `hereditarilyFinite Z` under arbitrary finite sets `ofFinset s`. -/
theorem ofFinset_mem_hereditarilyFinite {Z : ZFASet.{u} A} {s : Finset (ZFASet.{u} A)}
    (hs : ∀ y ∈ s, y ∈ hereditarilyFinite Z) : ofFinset s ∈ hereditarilyFinite Z := by
  classical
  have hex : ∀ y : {y // y ∈ s}, ∃ n : ℕ, y.1 ∈ hfStage Z n :=
    fun y ↦ mem_hereditarilyFinite_iff.1 (hs y.1 y.2)
  let N : ℕ := s.attach.sup fun y ↦ Classical.choose (hex y)
  refine mem_hereditarilyFinite_iff.2 ⟨N + 1, mem_hfStage_succ_iff.2 (Or.inr ?_)⟩
  refine mem_finSubsets_iff.2 ⟨s, fun y hy ↦ hfStage_mono ?_ (Classical.choose_spec (hex ⟨y, hy⟩)),
    rfl⟩
  exact Finset.le_sup (f := fun z : {z // z ∈ s} ↦ Classical.choose (hex z)) (Finset.mem_attach s _)

/-- Induction / minimality principle for `hereditarilyFinite Z`. -/
theorem hereditarilyFinite_induction {Z : ZFASet.{u} A} {p : ZFASet.{u} A → Prop}
    (hZ : ∀ y ∈ Z, p y)
    (hfin : ∀ s : Finset (ZFASet.{u} A), (∀ y ∈ s, y ∈ hereditarilyFinite Z ∧ p y) → p (ofFinset s))
    {x : ZFASet.{u} A} (hx : x ∈ hereditarilyFinite Z) : p x := by
  suffices ∀ (n : ℕ) {w : ZFASet.{u} A}, w ∈ hfStage Z n → p w from
    let ⟨n, hn⟩ := mem_hereditarilyFinite_iff.1 hx; this n hn
  intro n; induction n with
  | zero => exact fun hw ↦ hZ _ (mem_hfStage_zero_iff.1 hw)
  | succ n ih =>
    intro w hw; rcases mem_hfStage_succ_iff.1 hw with hw' | hsub
    · exact ih hw'
    · obtain ⟨s, hs, rfl⟩ := mem_finSubsets_iff.1 hsub
      exact hfin s fun y hy ↦ ⟨mem_hereditarilyFinite_iff.2 ⟨n, hs y hy⟩, ih (hs y hy)⟩

/-! ### Group action by `∈`-automorphisms via `MulAction.toPermHom` -/

section GroupAction

variable {G : Type*} [Group G] [MulAction G A]

/-- Induced `∈`-automorphism action of `g : G` on `ZFASet.{u} A`, defined via
`MulAction.toPermHom G A` so it never creates a `MulAction` instance diamond with
`PaperLib.SetTheory.ZFASet.instMulActionPerm`. -/
def act (g : G) (x : ZFASet.{u} A) : ZFASet.{u} A := (MulAction.toPermHom G A g) • x

theorem act_def (g : G) (x : ZFASet.{u} A) :
    act g x = (MulAction.toPermHom G A g) • x := by unfold act; rfl

@[simp] theorem act_one (x : ZFASet.{u} A) : act (1 : G) x = x := by
  rw [act_def, map_one, one_smul]

@[simp] theorem act_mul (g h : G) (x : ZFASet.{u} A) :
    act (g * h) x = act g (act h x) := by
  rw [act_def, act_def, act_def, map_mul, mul_smul]

@[simp] theorem act_inv_act (g : G) (x : ZFASet.{u} A) : act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] theorem act_act_inv (g : G) (x : ZFASet.{u} A) : act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_injective (g : G) : Function.Injective (act (A := A) g) :=
  fun _ _ h ↦ by simpa using congrArg (act g⁻¹) h

@[simp] theorem act_eq_iff_eq_act_inv {g : G} {x y : ZFASet.{u} A} :
    act g x = y ↔ x = act g⁻¹ y :=
  ⟨fun h ↦ h ▸ (act_inv_act g x).symm, fun h ↦ h ▸ act_act_inv g y⟩

@[simp] theorem act_atom (g : G) (a : A) :
    act g (atom a : ZFASet.{u} A) = atom (g • a) := by
  rw [act_def, smul_atom]; rfl

@[simp] theorem isAtom_act_iff (g : G) (x : ZFASet.{u} A) : (act g x).IsAtom ↔ x.IsAtom :=
  isAtom_smul_iff

@[simp] theorem isSet_act_iff (g : G) (x : ZFASet.{u} A) : (act g x).IsSet ↔ x.IsSet :=
  isSet_smul_iff

theorem act_mkSet (g : G) (ι : Type u) (f : ι → ZFASet.{u} A) :
    act g (mkSet ι f) = mkSet ι fun i ↦ act g (f i) :=
  smul_range _ _

@[simp] theorem mem_act_iff {g : G} {x y : ZFASet.{u} A} :
    y ∈ act g x ↔ act g⁻¹ y ∈ x := by
  rw [act_def, act_def, mem_smul_iff, map_inv]

theorem act_mem_act_iff {g : G} {x y : ZFASet.{u} A} :
    act g y ∈ act g x ↔ y ∈ x := by simp

private theorem act_set_ext {g : G} {x y : ZFASet.{u} A} (hx : x.IsSet) (hy : y.IsSet)
    (h : ∀ z, act g⁻¹ z ∈ x ↔ z ∈ y) : act g x = y :=
  ext_of_isSet ((isSet_act_iff g x).2 hx) hy fun z ↦ mem_act_iff.trans (h z)

@[simp] theorem act_atoms (g : G) : act g (atoms : ZFASet.{u} A) = atoms :=
  smul_atomsSet _

@[simp] theorem act_empty (g : G) : act g (∅ : ZFASet.{u} A) = ∅ :=
  smul_empty _

theorem act_singleton (g : G) (x : ZFASet.{u} A) :
    act g (singleton x) = singleton (act g x) :=
  smul_singleton _ _

theorem act_upair (g : G) (x y : ZFASet.{u} A) :
    act g (upair x y) = upair (act g x) (act g y) := by
  rw [act_def, act_def, act_def, upair_eq, upair_eq, smul_upair]

@[simp] theorem act_insert (g : G) (y x : ZFASet.{u} A) :
    act g (insert y x) = insert (act g y) (act g x) :=
  smul_insert _ _ _

@[simp] theorem act_pair (g : G) (x y : ZFASet.{u} A) :
    act g (pair x y) = pair (act g x) (act g y) :=
  smul_pair _ _ _

@[simp] theorem act_sUnion (g : G) (x : ZFASet.{u} A) :
    act g (sUnion x) = sUnion (act g x) :=
  smul_sUnion _ _

@[simp] theorem act_union (g : G) (x y : ZFASet.{u} A) :
    act g (x ∪ y) = act g x ∪ act g y :=
  smul_union _ _ _

@[simp] theorem act_inter (g : G) (x y : ZFASet.{u} A) :
    act g (x ∩ y) = act g x ∩ act g y :=
  smul_inter _ _ _

@[simp] theorem act_sdiff (g : G) (x y : ZFASet.{u} A) :
    act g (x \ y) = act g x \ act g y :=
  smul_sdiff _ _ _

@[simp] theorem act_powerset (g : G) (x : ZFASet.{u} A) :
    act g (powerset x) = powerset (act g x) :=
  smul_powerset _ _

@[simp] theorem act_prod (g : G) (x y : ZFASet.{u} A) :
    act g (prod x y) = prod (act g x) (act g y) :=
  smul_prod _ _ _

@[simp] theorem act_ofFinset (g : G) (s : Finset (ZFASet.{u} A)) :
    act g (ofFinset s) = ofFinset (s.map ⟨act g, act_injective g⟩) :=
  act_set_ext (isSet_ofFinset s) (isSet_ofFinset _) fun z ↦ by
    rw [mem_ofFinset_iff, mem_ofFinset_iff, Finset.mem_map]
    exact ⟨fun hz ↦ ⟨act g⁻¹ z, hz, act_act_inv g z⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩

private theorem map_act_sub {g : G} {Z : ZFASet.{u} A} {s : Finset (ZFASet.{u} A)}
    (hs : ∀ y ∈ s, y ∈ Z) : ∀ y ∈ s.map ⟨act g, act_injective g⟩, y ∈ act g Z := by
  intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy; simpa using hs w hw

@[simp] theorem act_finSubsets (g : G) (Z : ZFASet.{u} A) :
    act g (finSubsets Z) = finSubsets (act g Z) :=
  act_set_ext (isSet_finSubsets Z) (isSet_finSubsets _) fun _ ↦ by
    rw [mem_finSubsets_iff, mem_finSubsets_iff]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s.map ⟨act g, act_injective g⟩, map_act_sub hs,
        by simpa using congrArg (act g) h⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨s.map ⟨act g⁻¹, act_injective g⁻¹⟩,
        by simpa using map_act_sub (g := g⁻¹) hs, by rw [h, act_ofFinset]⟩⟩

@[simp] theorem act_finSubsetsLe (g : G) (Z : ZFASet.{u} A) (n : ℕ) :
    act g (finSubsetsLe Z n) = finSubsetsLe (act g Z) n :=
  act_set_ext (isSet_finSubsetsLe Z n) (isSet_finSubsetsLe _ n) fun _ ↦ by
    rw [mem_finSubsetsLe_iff, mem_finSubsetsLe_iff]
    exact ⟨fun ⟨s, hc, hs, h⟩ ↦ ⟨s.map ⟨act g, act_injective g⟩, by simpa using hc,
        map_act_sub hs, by simpa using congrArg (act g) h⟩,
      fun ⟨s, hc, hs, h⟩ ↦ ⟨s.map ⟨act g⁻¹, act_injective g⁻¹⟩, by simpa using hc,
        by simpa using map_act_sub (g := g⁻¹) hs, by rw [h, act_ofFinset]⟩⟩

@[simp] theorem act_hfStage (g : G) (Z : ZFASet.{u} A) :
    ∀ n : ℕ, act g (hfStage Z n) = hfStage (act g Z) n
  | 0 => act_set_ext (isSet_hfStage Z 0) (isSet_hfStage _ 0) fun _ ↦ by simp
  | n + 1 => by simp [hfStage_succ, act_hfStage g Z n]

@[simp] theorem act_hereditarilyFinite (g : G) (Z : ZFASet.{u} A) :
    act g (hereditarilyFinite Z) = hereditarilyFinite (act g Z) :=
  act_set_ext (isSet_hereditarilyFinite Z) (isSet_hereditarilyFinite _) fun _ ↦ by
    simp_rw [mem_hereditarilyFinite_iff, ← act_hfStage, mem_act_iff]

@[simp] theorem act_ofPSet (g : G) (p : PSet.{u}) :
    act g (ofPSet (A := A) p) = ofPSet (A := A) p := by
  rw [ofPSet_eq_ofPure_mk, act_def, smul_ofPure]

@[simp] theorem act_ofZFSet (g : G) (z : ZFSet.{u}) :
    act g (ofZFSet (A := A) z) = ofZFSet (A := A) z := by
  change act g (ofPure (U := A) z) = ofPure (U := A) z
  rw [act_def, smul_ofPure]

@[simp] theorem act_ofOrdinal (g : G) (α : Ordinal.{u}) :
    act g (ofOrdinal (A := A) α) = ofOrdinal (A := A) α := by rw [ofOrdinal_def, act_ofZFSet]

end GroupAction

/-- Non-vacuity witness: swapping `true` and `false` in `ZFASet Bool` genuinely moves ordered
pairs of distinct atoms while fixing the set `atoms` as a whole. -/
theorem swap_smul_pair_atoms_bool :
    act (Equiv.swap true false) (pair (atom true : ZFASet Bool) (atom false)) ≠
      pair (atom true) (atom false) ∧
    act (Equiv.swap true false) (atoms : ZFASet Bool) = atoms := by
  refine ⟨fun h ↦ ?_, act_atoms _⟩
  rw [act_pair, act_atom, act_atom, pair_inj] at h
  exact absurd (atom_injective h.1) (by decide)

end ZFASet

end PaperLib.SetTheory
