module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

/-!
# Zermelo–Fraenkel Sets with Atoms (`PaperLib.SetTheory.PZFA` and `PaperLib.SetTheory.ZFASet`)

Zermelo–Fraenkel set theory with atoms (urelements) parameterized by a carrier `U : Type u` of
atoms, constructed (under standard Lean axioms) as the extensional quotient of inductive
pre-sets with atoms:

1. **Pre-sets with atoms (`PaperLib.SetTheory.PZFA`)**: inductive tree representation with
   `.atom a` leaves and `.set ι f` set nodes, recursive extensional equivalence
   `PaperLib.SetTheory.PZFA.Equiv`, `PaperLib.SetTheory.PZFA.setoid`, pre-set membership
   `PaperLib.SetTheory.PZFA.Mem`, well-foundedness `PaperLib.SetTheory.PZFA.mem_wf`, pre-set
   constructors, and the canonical pure pre-set embedding `PaperLib.SetTheory.PZFA.ofPSet`.
2. **Quotient ZFA universe (`PaperLib.SetTheory.ZFASet`)**: `PaperLib.SetTheory.ZFASet.atom`,
   `PaperLib.SetTheory.ZFASet.IsAtom`, `PaperLib.SetTheory.ZFASet.IsSet`, lifted membership `∈`,
   extensionality on sets `PaperLib.SetTheory.ZFASet.ext_of_isSet`, well-foundedness
   `PaperLib.SetTheory.ZFASet.mem_wf`, irreflexivity and asymmetry of `∈`, empty set `∅`,
   sharpness of the `IsSet` hypothesis on extensionality
   (`PaperLib.SetTheory.ZFASet.atom_ne_empty`,
   `PaperLib.SetTheory.ZFASet.exists_ne_empty_forall_notMem`), and the set of all atoms
   `PaperLib.SetTheory.ZFASet.atomsSet`.
3. **Canonical pure-set embedding (`PaperLib.SetTheory.ZFASet.ofPure`,
   `PaperLib.SetTheory.ZFASet.IsPure`)**: injective membership-preserving embedding
   `ZFSet.{u} → PaperLib.SetTheory.ZFASet.{u} U`, hereditary characterization
   `PaperLib.SetTheory.ZFASet.isPure_iff`, and pure retraction `PaperLib.SetTheory.ZFASet.toPure`.
4. **ZFA set constructors and internal functions**: `insert`, `singleton`, `upair`, `sep`,
   `sUnion`, `union` (`∪`), `inter` (`∩`), `sdiff` (`\`), `powerset`, `range`, Kuratowski `pair`,
   Cartesian `prod`, `ofPure` compatibility theorems, and internal ZFA partial/total functions,
   injections, and bijections (`IsZFAPartialFunc`, `zfaDom`, `zfaRan`, `zfaApp`, `IsZFAFunc`,
   `IsZFAInjection`, `IsZFABijection`) with pure-set equivalence bridges.

## Main definitions

* `PaperLib.SetTheory.PZFA`, `PaperLib.SetTheory.PZFA.Equiv`, `PaperLib.SetTheory.PZFA.setoid`,
  `PaperLib.SetTheory.PZFA.Mem`, `PaperLib.SetTheory.PZFA.ofPSet`.
* `PaperLib.SetTheory.ZFASet`, `PaperLib.SetTheory.ZFASet.mk`, `PaperLib.SetTheory.ZFASet.atom`,
  `PaperLib.SetTheory.ZFASet.IsAtom`, `PaperLib.SetTheory.ZFASet.IsSet`,
  `PaperLib.SetTheory.ZFASet.atomsSet`, `PaperLib.SetTheory.ZFASet.ofPure`,
  `PaperLib.SetTheory.ZFASet.IsPure`, `PaperLib.SetTheory.ZFASet.toPure`.
* `PaperLib.SetTheory.ZFASet.singleton`, `PaperLib.SetTheory.ZFASet.upair`,
  `PaperLib.SetTheory.ZFASet.sep`, `PaperLib.SetTheory.ZFASet.sUnion`,
  `PaperLib.SetTheory.ZFASet.union`, `PaperLib.SetTheory.ZFASet.inter`,
  `PaperLib.SetTheory.ZFASet.sdiff`, `PaperLib.SetTheory.ZFASet.powerset`,
  `PaperLib.SetTheory.ZFASet.range`, `PaperLib.SetTheory.ZFASet.pair`,
  `PaperLib.SetTheory.ZFASet.prod`, `PaperLib.SetTheory.ZFASet.IsZFAPartialFunc`,
  `PaperLib.SetTheory.ZFASet.zfaDom`, `PaperLib.SetTheory.ZFASet.zfaRan`,
  `PaperLib.SetTheory.ZFASet.zfaApp`, `PaperLib.SetTheory.ZFASet.IsZFAFunc`,
  `PaperLib.SetTheory.ZFASet.IsZFAInjection`, `PaperLib.SetTheory.ZFASet.IsZFABijection`.

## Main results

* `PaperLib.SetTheory.PZFA.mem_wf`, `PaperLib.SetTheory.ZFASet.ext_of_isSet`,
  `PaperLib.SetTheory.ZFASet.mem_wf`, `PaperLib.SetTheory.ZFASet.exists_ne_empty_forall_notMem`.
* `PaperLib.SetTheory.ZFASet.ofPure_injective`, `PaperLib.SetTheory.ZFASet.isPure_iff`,
  `PaperLib.SetTheory.ZFASet.isZFAFunc_ofPure_iff`,
  `PaperLib.SetTheory.ZFASet.isZFAInjection_ofPure_iff`,
  `PaperLib.SetTheory.ZFASet.isZFABijection_ofPure_iff`.

## References

* A. Fraenkel, *Zu den Grundlagen der Cantor-Zermeloschen Mengenlehre*,
  Math. Ann. 86 (1922), doi:10.1007/bf01457986.
* T. J. Jech, *The Axiom of Choice*, Chapter 4, North-Holland, Amsterdam (1973),
  doi:10.1016/s0049-237x(08)x7090-9.
* L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*,
  Springer, London (2011), doi:10.1007/978-1-4471-2173-2.
-/

public section

universe u

namespace PaperLib.SetTheory

/-! ### 1. Pre-sets with atoms (`PZFA`) -/

/-- Pre-sets with atoms (urelements) from `U : Type u`: either an atomic urelement `.atom a` or a
set node `.set ι f` indexed by `ι : Type u`. -/
@[pp_with_univ]
inductive PZFA (U : Type u) : Type (u + 1)
  /-- An atomic urelement from `U`. -/
  | atom (a : U) : PZFA U
  /-- A pre-set node indexed by `ι : Type u` with member family `f : ι → PZFA U`. -/
  | set (ι : Type u) (f : ι → PZFA U) : PZFA U

namespace PZFA

section PreSets

variable {U : Type u}

/-- Recursive extensional equivalence of pre-sets with atoms: two atoms are equivalent iff equal in
`U`, two set nodes are equivalent iff every member of each is extensionally equivalent to some
member of the other, and an atom is never equivalent to a set node. -/
def Equiv : PZFA.{u} U → PZFA.{u} U → Prop
  | .atom a, .atom b => a = b
  | .set _ f, .set _ g => (∀ i, ∃ j, Equiv (f i) (g j)) ∧ (∀ j, ∃ i, Equiv (f i) (g j))
  | _, _ => False

/-- Every atom is extensionally equivalent to itself. -/
protected theorem Equiv.atom (a : U) : Equiv (PZFA.atom a) (.atom a) := by rfl

/-- Two `.set` pre-sets with mutually matching member families are extensionally equivalent. -/
protected theorem Equiv.set {ι κ : Type u} {f : ι → PZFA.{u} U} {g : κ → PZFA.{u} U}
    (h₁ : ∀ i, ∃ j, Equiv (f i) (g j)) (h₂ : ∀ j, ∃ i, Equiv (f i) (g j)) :
    Equiv (.set ι f) (.set κ g) := ⟨h₁, h₂⟩

/-- Extensional equivalence `PZFA.Equiv` is reflexive. -/
@[refl]
protected theorem Equiv.refl : (x : PZFA.{u} U) → Equiv x x
  | .atom _ => rfl
  | .set _ f => ⟨fun i ↦ ⟨i, Equiv.refl (f i)⟩, fun i ↦ ⟨i, Equiv.refl (f i)⟩⟩

/-- Extensional equivalence `PZFA.Equiv` is symmetric. -/
@[symm]
protected theorem Equiv.symm : {x y : PZFA.{u} U} → Equiv x y → Equiv y x
  | .atom _, .atom _, h => Eq.symm h
  | .atom _, .set _ _, h => False.elim h
  | .set _ _, .atom _, h => False.elim h
  | .set _ _, .set _ _, ⟨h₁, h₂⟩ =>
    ⟨fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, Equiv.symm hij⟩,
      fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, Equiv.symm hij⟩⟩

/-- Extensional equivalence `PZFA.Equiv` is transitive. -/
@[trans]
protected theorem Equiv.trans : {x y z : PZFA.{u} U} → Equiv x y → Equiv y z → Equiv x z
  | .atom _, .atom _, .atom _, hxy, hyz => Eq.trans hxy hyz
  | .atom _, .set _ _, _, hxy, _ => False.elim hxy
  | .set _ _, .atom _, _, hxy, _ => False.elim hxy
  | .set _ _, .set _ _, .atom _, _, hyz => False.elim hyz
  | .set _ _, .set _ _, .set _ _, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ =>
    ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i; let ⟨k, hjk⟩ := h₃ j; ⟨k, Equiv.trans hij hjk⟩,
      fun k ↦ let ⟨j, hjk⟩ := h₄ k; let ⟨i, hij⟩ := h₂ j; ⟨i, Equiv.trans hij hjk⟩⟩

@[simp, grind =] theorem equiv_atom_atom_iff {a b : U} : Equiv (.atom a) (.atom b) ↔ a = b :=
  Iff.rfl

@[simp] theorem not_equiv_atom_set {a : U} {ι : Type u} {f : ι → PZFA.{u} U} :
    ¬ Equiv (.atom a) (.set ι f) := False.elim

@[simp] theorem not_equiv_set_atom {ι : Type u} {f : ι → PZFA.{u} U} {a : U} :
    ¬ Equiv (.set ι f) (.atom a) := False.elim

/-- Characterization of extensional equivalence between two `.set` pre-sets. -/
theorem equiv_set_set_iff {ι κ : Type u} {f : ι → PZFA.{u} U} {g : κ → PZFA.{u} U} :
    Equiv (.set ι f) (.set κ g) ↔
      (∀ i, ∃ j, Equiv (f i) (g j)) ∧ (∀ j, ∃ i, Equiv (f i) (g j)) := Iff.rfl

/-- Setoid structure on `PZFA.{u} U` given by extensional equivalence `PZFA.Equiv`. -/
instance setoid (U : Type u) : Setoid (PZFA.{u} U) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Member index type of a pre-set (`PEmpty` on atoms, `ι` on `.set ι f`). -/
@[expose] def Idx : PZFA.{u} U → Type u
  | .atom _ => PEmpty
  | .set ι _ => ι

/-- Member family of a pre-set along `PZFA.Idx`. -/
@[expose] def elem : (x : PZFA.{u} U) → x.Idx → PZFA.{u} U
  | .atom _, i => i.elim
  | .set _ f, i => f i

/-- Pre-set membership: `Mem x y` holds when `x = .set ι f` and `y` is extensionally equivalent to
`f i` for some `i : ι`; atoms have no members. -/
def Mem : PZFA.{u} U → PZFA.{u} U → Prop
  | .atom _, _ => False
  | .set _ f, y => ∃ i, Equiv y (f i)

/-- `Membership` instance on `PZFA.{u} U` (`y ∈ x` means `PZFA.Mem x y`). -/
instance instMembership (U : Type u) : Membership (PZFA.{u} U) (PZFA.{u} U) := ⟨Mem⟩

@[simp] theorem notMem_atom (a : U) (y : PZFA.{u} U) : y ∉ (PZFA.atom a) := False.elim

theorem mem_set_iff {ι : Type u} {f : ι → PZFA.{u} U} {y : PZFA.{u} U} :
    y ∈ PZFA.set ι f ↔ ∃ i, Equiv y (f i) := Iff.rfl

theorem mem_iff_idx {x y : PZFA.{u} U} : y ∈ x ↔ ∃ i : x.Idx, Equiv y (x.elem i) := by
  cases x with
  | atom _ => exact ⟨False.elim, fun ⟨i, _⟩ ↦ i.elim⟩
  | set _ _ => exact Iff.rfl

/-- Pre-set membership respects extensional equivalence in both arguments. -/
theorem Mem.congr {x₁ x₂ y₁ y₂ : PZFA.{u} U} (hx : Equiv x₁ x₂) (hy : Equiv y₁ y₂) :
    (y₁ ∈ x₁) ↔ (y₂ ∈ x₂) := by
  cases x₁ <;> cases x₂
  · rfl
  · exact hx.elim
  · exact hx.elim
  · obtain ⟨h₁, h₂⟩ := hx
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · obtain ⟨j, hij⟩ := h₁ i; exact ⟨j, hy.symm.trans (hi.trans hij)⟩
    · obtain ⟨i, hij⟩ := h₂ j; exact ⟨i, hy.trans (hj.trans hij.symm)⟩

/-- Two `.set` pre-sets are extensionally equivalent iff they have the same `PZFA` members. -/
theorem equiv_set_iff_mem {ι κ : Type u} {f : ι → PZFA.{u} U} {g : κ → PZFA.{u} U} :
    Equiv (.set ι f) (.set κ g) ↔ ∀ z : PZFA.{u} U, z ∈ PZFA.set ι f ↔ z ∈ PZFA.set κ g := by
  refine ⟨fun h z ↦ Mem.congr h (.refl z), fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · exact (h (f i)).mp ⟨i, .refl _⟩
  · obtain ⟨i, hi⟩ := (h (g j)).mpr ⟨j, .refl _⟩; exact ⟨i, hi.symm⟩

private theorem mem_wf_aux : {x y : PZFA.{u} U} → Equiv x y → Acc (· ∈ ·) y
  | .atom _, .atom _, _ => Acc.intro _ fun _ hz ↦ hz.elim
  | .atom _, .set _ _, h => h.elim
  | .set _ _, .atom _, h => h.elim
  | .set _ _, .set _ _, ⟨_, h₂⟩ =>
    Acc.intro _ fun _ ⟨j, hzj⟩ ↦ let ⟨_, hij⟩ := h₂ j; mem_wf_aux (hij.trans hzj.symm)

/-- Pre-set membership `∈` on `PZFA.{u} U` is well-founded. -/
theorem mem_wf (U : Type u) : WellFounded (· ∈ · : PZFA.{u} U → PZFA.{u} U → Prop) :=
  ⟨fun x ↦ mem_wf_aux (.refl x)⟩

/-- Pre-set insertion: adjoins `x` to `.set ι f`, and sends `(x, .atom a)` to `{x}`. -/
def insert (x : PZFA.{u} U) : PZFA.{u} U → PZFA.{u} U
  | .atom _ => .set PUnit fun _ ↦ x
  | .set ι f => .set (Option ι) fun o ↦ Option.casesOn o x f

@[simp] theorem mem_insert_iff {x y z : PZFA.{u} U} : z ∈ insert x y ↔ Equiv z x ∨ z ∈ y := by
  cases y with
  | atom _ =>
    simp only [insert, mem_set_iff, notMem_atom, or_false]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩
  | set ι f =>
    simp only [insert, mem_set_iff]
    refine ⟨fun ⟨o, ho⟩ ↦ ?_, fun h ↦ ?_⟩
    · cases o with
      | none => exact Or.inl ho
      | some i => exact Or.inr ⟨i, ho⟩
    · rcases h with hzx | ⟨i, hi⟩
      · exact ⟨none, hzx⟩
      · exact ⟨some i, hi⟩

/-- `PZFA.insert` respects extensional equivalence in both arguments. -/
theorem insert_equiv {x₁ x₂ y₁ y₂ : PZFA.{u} U} (hx : Equiv x₁ x₂) (hy : Equiv y₁ y₂) :
    Equiv (insert x₁ y₁) (insert x₂ y₂) := by
  cases y₁ <;> cases y₂
  · exact equiv_set_iff_mem.mpr fun _ ↦
      ⟨fun ⟨_, h⟩ ↦ ⟨PUnit.unit, h.trans hx⟩, fun ⟨_, h⟩ ↦ ⟨PUnit.unit, h.trans hx.symm⟩⟩
  · exact hy.elim
  · exact hy.elim
  · refine equiv_set_iff_mem.mpr fun z ↦ ?_
    change z ∈ insert x₁ (.set _ _) ↔ z ∈ insert x₂ (.set _ _)
    rw [mem_insert_iff, mem_insert_iff]
    exact or_congr ⟨fun h ↦ h.trans hx, fun h ↦ h.trans hx.symm⟩ (Mem.congr hy (.refl z))

/-- Pre-set separation `{z ∈ x | p z}`, returning the empty set node on atoms. -/
def sep (p : PZFA.{u} U → Prop) : PZFA.{u} U → PZFA.{u} U
  | .atom _ => .set PEmpty PEmpty.elim
  | .set ι f => .set {i : ι // p (f i)} fun s ↦ f s.1

theorem mem_sep_iff {p : PZFA.{u} U → Prop} (hp : ∀ {a b}, Equiv a b → p a → p b)
    {x z : PZFA.{u} U} : z ∈ sep p x ↔ z ∈ x ∧ p z := by
  cases x with
  | atom _ =>
    simp only [sep, mem_set_iff, notMem_atom, false_and]
    exact ⟨fun ⟨i, _⟩ ↦ i.elim, False.elim⟩
  | set _ _ =>
    simp only [sep, mem_set_iff]
    exact ⟨fun ⟨⟨i, hi⟩, hzi⟩ ↦ ⟨⟨i, hzi⟩, hp hzi.symm hi⟩,
      fun ⟨⟨i, hzi⟩, hz⟩ ↦ ⟨⟨i, hp hzi hz⟩, hzi⟩⟩

/-- `PZFA.sep` respects extensional equivalence under an `Equiv`-invariant predicate. -/
theorem sep_equiv {p : PZFA.{u} U → Prop} (hp : ∀ {a b}, Equiv a b → p a → p b)
    {x₁ x₂ : PZFA.{u} U} (hx : Equiv x₁ x₂) : Equiv (sep p x₁) (sep p x₂) := by
  cases x₁ <;> cases x₂
  · exact .refl _
  · exact hx.elim
  · exact hx.elim
  · refine equiv_set_iff_mem.mpr fun z ↦ ?_
    change z ∈ sep p (.set _ _) ↔ z ∈ sep p (.set _ _)
    rw [mem_sep_iff hp, mem_sep_iff hp]
    exact and_congr_left fun _ ↦ Mem.congr hx (.refl z)

/-- Pre-set union `⋃₀ x`, collecting all members of set-members of `x`. -/
def sUnion (x : PZFA.{u} U) : PZFA.{u} U :=
  .set (Σ i : x.Idx, (x.elem i).Idx) fun p ↦ (x.elem p.1).elem p.2

theorem mem_sUnion_iff {x z : PZFA.{u} U} : z ∈ sUnion x ↔ ∃ y ∈ x, z ∈ y := by
  simp only [sUnion, mem_set_iff]
  refine ⟨fun ⟨⟨i, j⟩, hz⟩ ↦ ⟨x.elem i, mem_iff_idx.mpr ⟨i, .refl _⟩, mem_iff_idx.mpr ⟨j, hz⟩⟩,
    fun ⟨y, hyx, hzy⟩ ↦ ?_⟩
  obtain ⟨i, hyi⟩ := mem_iff_idx.mp hyx
  obtain ⟨j, hzj⟩ := mem_iff_idx.mp ((Mem.congr hyi (.refl z)).mp hzy)
  exact ⟨⟨i, j⟩, hzj⟩

/-- `PZFA.sUnion` respects extensional equivalence. -/
theorem sUnion_equiv {x₁ x₂ : PZFA.{u} U} (hx : Equiv x₁ x₂) :
    Equiv (sUnion x₁) (sUnion x₂) := by
  refine equiv_set_iff_mem.mpr fun z ↦ ?_
  change z ∈ sUnion x₁ ↔ z ∈ sUnion x₂
  rw [mem_sUnion_iff, mem_sUnion_iff]
  exact exists_congr fun y ↦ and_congr_left fun _ ↦ Mem.congr hx (.refl y)

/-- Pre-set powerset `𝒫(x)`, indexed by subsets of `x.Idx`. -/
def powerset (x : PZFA.{u} U) : PZFA.{u} U :=
  .set (Set x.Idx) fun s ↦ .set {i : x.Idx // i ∈ s} fun i ↦ x.elem i.1

theorem mem_powerset_set_iff {x : PZFA.{u} U} {κ : Type u} {g : κ → PZFA.{u} U} :
    PZFA.set κ g ∈ powerset x ↔ ∀ w : PZFA.{u} U, w ∈ PZFA.set κ g → w ∈ x := by
  simp only [powerset, mem_set_iff]
  refine ⟨fun ⟨s, hs⟩ w hw ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hwi⟩ := (Mem.congr hs (.refl w)).mp hw
    exact mem_iff_idx.mpr ⟨i.1, hwi⟩
  · refine ⟨{i : x.Idx | x.elem i ∈ PZFA.set κ g},
      .set (fun k ↦ ?_) (fun ⟨i, j, hij⟩ ↦ ⟨j, hij.symm⟩)⟩
    obtain ⟨i, hgi⟩ := mem_iff_idx.mp (h (g k) ⟨k, .refl _⟩)
    exact ⟨⟨i, ⟨k, hgi.symm⟩⟩, hgi⟩

/-- `PZFA.powerset` respects extensional equivalence. -/
theorem powerset_equiv {x₁ x₂ : PZFA.{u} U} (hx : Equiv x₁ x₂) :
    Equiv (powerset x₁) (powerset x₂) := by
  refine equiv_set_iff_mem.mpr fun z ↦ ?_
  cases z with
  | atom _ =>
    simp only [mem_set_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim, fun ⟨_, h⟩ ↦ h.elim⟩
  | set κ g =>
    change PZFA.set κ g ∈ powerset x₁ ↔ PZFA.set κ g ∈ powerset x₂
    rw [mem_powerset_set_iff, mem_powerset_set_iff]
    exact forall_congr' fun w ↦ imp_congr_right fun _ ↦ Mem.congr hx (.refl w)

/-- Canonical embedding of pure pre-sets `PSet.{u}` into pre-sets with atoms `PZFA.{u} U`. -/
def ofPSet : PSet.{u} → PZFA.{u} U
  | ⟨ι, f⟩ => .set ι fun i ↦ ofPSet (f i)

/-- `PZFA.ofPSet` reflects and preserves extensional equivalence. -/
theorem ofPSet_equiv_iff : {x y : PSet.{u}} →
    Equiv (ofPSet (U := U) x) (ofPSet y) ↔ PSet.Equiv x y
  | ⟨_, f⟩, ⟨_, g⟩ => by
    dsimp only [ofPSet]
    rw [equiv_set_set_iff, PSet.equiv_iff]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, ofPSet_equiv_iff.mp hij⟩,
        fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, ofPSet_equiv_iff.mp hij⟩⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, ofPSet_equiv_iff.mpr hij⟩,
        fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, ofPSet_equiv_iff.mpr hij⟩⟩⟩

end PreSets

end PZFA

/-! ### 2. Quotient ZFA universe (`ZFASet`), atoms vs sets, extensionality, and well-foundedness -/

/-- The universe of Zermelo–Fraenkel sets with atoms (urelements) from `U : Type u`, defined as
the quotient of `PZFA.{u} U` by extensional equivalence `PZFA.Equiv`. -/
@[expose, pp_with_univ]
def ZFASet (U : Type u) : Type (u + 1) := Quotient (PZFA.setoid U)

namespace ZFASet

section Core

variable {U : Type u}

/-- Quotient projection turning a pre-set with atoms into a `ZFASet`. -/
@[expose] def mk : PZFA.{u} U → ZFASet.{u} U := Quotient.mk''

theorem mk_def (x : PZFA.{u} U) : mk x = Quotient.mk'' x := rfl

@[simp] theorem mk_eq (x : PZFA.{u} U) : (⟦x⟧ : ZFASet.{u} U) = mk x := rfl

@[simp] theorem mk_out (x : ZFASet.{u} U) : mk x.out = x := Quotient.out_eq x

/-- Quotient induction principle on `ZFASet.{u} U` along `ZFASet.mk`. -/
theorem ind {motive : ZFASet.{u} U → Prop} (h : ∀ a : PZFA.{u} U, motive (mk a))
    (x : ZFASet.{u} U) : motive x := Quotient.inductionOn x h

/-- Extensional pre-sets project to equal ZFA elements. -/
theorem sound {x y : PZFA.{u} U} (h : PZFA.Equiv x y) : mk x = mk y := Quotient.sound h

/-- Equal ZFA elements come from extensionally equivalent pre-sets. -/
theorem exact {x y : PZFA.{u} U} (h : mk x = mk y) : PZFA.Equiv x y := Quotient.exact h

theorem mk_eq_mk_iff {x y : PZFA.{u} U} : mk x = mk y ↔ PZFA.Equiv x y := Quotient.eq

/-- Canonical embedding of an atom `a : U` into `ZFASet.{u} U`. -/
def atom (a : U) : ZFASet.{u} U := mk (.atom a)

theorem atom_def (a : U) : atom a = mk (.atom a) := by rfl

/-- `ZFASet.atom` is injective. -/
theorem atom_injective : Function.Injective (atom (U := U)) := fun _ _ h ↦ exact h

@[simp, grind =] theorem atom_inj {a b : U} : atom a = atom b ↔ a = b := atom_injective.eq_iff

@[simp] theorem atom_ne_mk_set (a : U) (ι : Type u) (f : ι → PZFA.{u} U) :
    atom a ≠ mk (.set ι f) := fun h ↦ exact h

@[simp] theorem mk_set_ne_atom (ι : Type u) (f : ι → PZFA.{u} U) (a : U) :
    mk (.set ι f) ≠ atom a := fun h ↦ exact h

/-- Predicate asserting that `x : ZFASet.{u} U` is an atom (urelement). -/
def IsAtom (x : ZFASet.{u} U) : Prop := ∃ a : U, x = atom a

theorem isAtom_def (x : ZFASet.{u} U) : x.IsAtom = (∃ a : U, x = atom a) := by rfl

@[grind =] theorem isAtom_iff {x : ZFASet.{u} U} : x.IsAtom ↔ ∃ a : U, x = atom a := Iff.rfl

@[simp] theorem isAtom_atom (a : U) : (atom a).IsAtom := ⟨a, rfl⟩

@[simp] theorem not_isAtom_mk_set (ι : Type u) (f : ι → PZFA.{u} U) : ¬ (mk (.set ι f)).IsAtom :=
  fun ⟨a, ha⟩ ↦ mk_set_ne_atom ι f a ha

/-- Predicate asserting that `x : ZFASet.{u} U` is a set (i.e., not an atom). -/
def IsSet (x : ZFASet.{u} U) : Prop := ¬ x.IsAtom

theorem isSet_def (x : ZFASet.{u} U) : x.IsSet = ¬ x.IsAtom := by rfl

@[grind =] theorem isSet_iff_not_isAtom {x : ZFASet.{u} U} : x.IsSet ↔ ¬ x.IsAtom := Iff.rfl

/-- A ZFA element is a set if and only if it is represented by a `.set ι f` pre-set node. -/
theorem isSet_iff_exists_mk_set {x : ZFASet.{u} U} :
    x.IsSet ↔ ∃ (ι : Type u) (f : ι → PZFA.{u} U), x = mk (.set ι f) := by
  refine ⟨?_, fun ⟨ι, f, h⟩ ↦ h ▸ not_isAtom_mk_set ι f⟩
  induction x using ind with
  | h p =>
    cases p with
    | atom a => exact fun h ↦ (h ⟨a, rfl⟩).elim
    | set ι f => exact fun _ ↦ ⟨ι, f, rfl⟩

@[simp] theorem isSet_mk_set (ι : Type u) (f : ι → PZFA.{u} U) : (mk (.set ι f)).IsSet :=
  not_isAtom_mk_set ι f

@[simp] theorem not_isSet_atom (a : U) : ¬ (atom a).IsSet := not_not_intro (isAtom_atom a)

/-- Every element of `ZFASet.{u} U` is either an atom or a set. -/
theorem isAtom_or_isSet (x : ZFASet.{u} U) : x.IsAtom ∨ x.IsSet := em x.IsAtom

theorem not_isSet_iff_isAtom {x : ZFASet.{u} U} : ¬ x.IsSet ↔ x.IsAtom := Classical.not_not

/-- Membership relation `y ∈ x` on `ZFASet.{u} U`, lifted from `PZFA.Mem`. -/
def Mem (x y : ZFASet.{u} U) : Prop :=
  Quotient.lift₂ PZFA.Mem (fun _ _ _ _ hx hy ↦ propext (PZFA.Mem.congr hx hy)) x y

/-- `Membership` instance on `ZFASet.{u} U`. -/
instance instMembership : Membership (ZFASet.{u} U) (ZFASet.{u} U) := ⟨Mem⟩

@[simp] theorem mk_mem_mk_iff {x y : PZFA.{u} U} : mk y ∈ mk x ↔ y ∈ x := by
  change Mem (mk x) (mk y) ↔ y ∈ x; rfl

@[grind =] theorem mem_mk_set_iff {ι : Type u} {f : ι → PZFA.{u} U} {y : ZFASet.{u} U} :
    y ∈ mk (.set ι f) ↔ ∃ i, y = mk (f i) := by
  induction y using ind with
  | h b => rw [mk_mem_mk_iff]; exact exists_congr fun _ ↦ mk_eq_mk_iff.symm

@[simp] theorem notMem_atom (a : U) (y : ZFASet.{u} U) : y ∉ atom a := by
  induction y using ind with
  | h b => rw [atom_def, mk_mem_mk_iff]; exact PZFA.notMem_atom a b

/-- An atom has no members. -/
theorem IsAtom.notMem {x y : ZFASet.{u} U} (hx : x.IsAtom) : y ∉ x := by
  obtain ⟨a, rfl⟩ := hx; exact notMem_atom a y

/-- Any element containing at least one member is a set. -/
theorem isSet_of_mem {x y : ZFASet.{u} U} (h : y ∈ x) : x.IsSet := fun hx ↦ hx.notMem h

/-- **ZFA Extensionality**: two sets with the same members are equal. -/
theorem ext_of_isSet {x y : ZFASet.{u} U} (hx : x.IsSet) (hy : y.IsSet)
    (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  obtain ⟨ι, f, rfl⟩ := isSet_iff_exists_mk_set.mp hx
  obtain ⟨κ, g, rfl⟩ := isSet_iff_exists_mk_set.mp hy
  refine sound (.set (fun i ↦ ?_) (fun j ↦ ?_))
  · obtain ⟨j, hj⟩ := mem_mk_set_iff.mp ((h (mk (f i))).mp (mem_mk_set_iff.mpr ⟨i, rfl⟩))
    exact ⟨j, exact hj⟩
  · obtain ⟨i, hi⟩ := mem_mk_set_iff.mp ((h (mk (g j))).mpr (mem_mk_set_iff.mpr ⟨j, rfl⟩))
    exact ⟨i, (exact hi).symm⟩

private theorem acc_mk {x : PZFA.{u} U} (hx : Acc (· ∈ ·) x) : Acc (· ∈ ·) (mk x) := by
  induction hx with
  | intro a _ ih =>
    refine Acc.intro (mk a) fun y hy ↦ ?_
    induction y using ind with
    | h b => exact ih b (mk_mem_mk_iff.mp hy)

/-- **ZFA Foundation**: the membership relation `∈` on `ZFASet.{u} U` is well-founded. -/
theorem mem_wf (U : Type u) : WellFounded (· ∈ · : ZFASet.{u} U → ZFASet.{u} U → Prop) :=
  ⟨fun x ↦ ind (fun a ↦ acc_mk ((PZFA.mem_wf U).apply a)) x⟩

/-- Well-founded relation instance on `ZFASet.{u} U` for `∈`-recursion. -/
instance instWellFoundedRelation : WellFoundedRelation (ZFASet.{u} U) := ⟨(· ∈ ·), mem_wf U⟩

/-- Transfinite `∈`-induction on `ZFASet.{u} U`. -/
theorem inductionOn {p : ZFASet.{u} U → Prop} (x : ZFASet.{u} U)
    (h : ∀ x, (∀ y ∈ x, p y) → p x) : p x := (mem_wf U).induction x h

/-- Asymmetry of ZFA membership: `x ∈ y → y ∉ x`. -/
theorem mem_asymm {x y : ZFASet.{u} U} (h : x ∈ y) : y ∉ x := by
  induction x using inductionOn generalizing y with
  | h _ ih => exact fun hyx ↦ ih y hyx hyx h

/-- Irreflexivity of ZFA membership: `x ∉ x`. -/
theorem mem_irrefl (x : ZFASet.{u} U) : x ∉ x := fun hx ↦ mem_asymm hx hx

end Core

/-! ### 3. Empty set, non-extensional atom witness, and `atomsSet` -/

section EmptyAndAtoms

variable {U : Type u}

/-- The empty ZFA set `∅`, represented by the `PEmpty`-indexed `.set` node. -/
protected def empty : ZFASet.{u} U := mk (.set PEmpty PEmpty.elim)

/-- `EmptyCollection` instance on `ZFASet.{u} U`. -/
instance instEmptyCollection : EmptyCollection (ZFASet.{u} U) := ⟨ZFASet.empty⟩

/-- `Inhabited` instance on `ZFASet.{u} U` defaulting to `∅`. -/
instance instInhabited : Inhabited (ZFASet.{u} U) := ⟨∅⟩

theorem empty_def : (∅ : ZFASet.{u} U) = mk (.set PEmpty PEmpty.elim) := by rfl

@[simp] theorem isSet_empty : (∅ : ZFASet.{u} U).IsSet := isSet_mk_set PEmpty PEmpty.elim

@[simp] theorem not_isAtom_empty : ¬ (∅ : ZFASet.{u} U).IsAtom := isSet_empty

@[simp] theorem notMem_empty (x : ZFASet.{u} U) : x ∉ (∅ : ZFASet.{u} U) := by
  simp [empty_def, mem_mk_set_iff]

/-- A ZFA set with no members is equal to `∅`. -/
theorem eq_empty_of_isSet_of_forall_notMem {x : ZFASet.{u} U} (hx : x.IsSet)
    (h : ∀ z, z ∉ x) : x = ∅ :=
  ext_of_isSet hx isSet_empty fun z ↦ ⟨fun hz ↦ (h z hz).elim, fun hz ↦ (notMem_empty z hz).elim⟩

theorem eq_empty_iff {x : ZFASet.{u} U} : x = ∅ ↔ x.IsSet ∧ ∀ z, z ∉ x :=
  ⟨fun h ↦ h ▸ ⟨isSet_empty, notMem_empty⟩,
    fun ⟨hx, h⟩ ↦ eq_empty_of_isSet_of_forall_notMem hx h⟩

/-- Every atom is distinct from the empty set `∅`, even though both have no members. -/
@[simp] theorem atom_ne_empty (a : U) : atom a ≠ ∅ := atom_ne_mk_set a PEmpty PEmpty.elim

@[simp] theorem empty_ne_atom (a : U) : (∅ : ZFASet.{u} U) ≠ atom a := (atom_ne_empty a).symm

/-- Sharpness of `IsSet` in ZFA Extensionality: whenever `U` is nonempty, there exists an element
`x ≠ ∅` in `ZFASet.{u} U` with no members. -/
theorem exists_ne_empty_forall_notMem [Nonempty U] :
    ∃ x : ZFASet.{u} U, x ≠ ∅ ∧ ∀ z, z ∉ x :=
  let ⟨a⟩ := ‹Nonempty U›; ⟨atom a, atom_ne_empty a, notMem_atom a⟩

/-- The ZFA set of all atoms `{atom a | a : U}`. -/
def atomsSet (U : Type u) : ZFASet.{u} U := mk (.set U PZFA.atom)

theorem atomsSet_def (U : Type u) : atomsSet U = mk (.set U PZFA.atom) := by rfl

@[simp] theorem isSet_atomsSet : (atomsSet U).IsSet := isSet_mk_set U PZFA.atom

@[simp] theorem not_isAtom_atomsSet : ¬ (atomsSet U).IsAtom := isSet_atomsSet

@[grind =] theorem mem_atomsSet_iff {x : ZFASet.{u} U} :
    x ∈ atomsSet U ↔ ∃ a : U, x = atom a := by simp [atomsSet_def, atom_def, mem_mk_set_iff]

theorem mem_atomsSet_iff_isAtom {x : ZFASet.{u} U} : x ∈ atomsSet U ↔ x.IsAtom := mem_atomsSet_iff

/-- Every atom belongs to `atomsSet U`. -/
theorem atom_mem_atomsSet (a : U) : atom a ∈ atomsSet U := mem_atomsSet_iff.mpr ⟨a, rfl⟩

end EmptyAndAtoms

/-! ### 4. Canonical pure-set embedding `ofPure` and `IsPure` -/

section Pure

variable {U : Type u}

/-- Canonical embedding of standard Lean axioms sets `ZFSet.{u}` into ZFA sets `ZFASet.{u} U`. -/
def ofPure : ZFSet.{u} → ZFASet.{u} U :=
  Quotient.lift (fun x ↦ mk (PZFA.ofPSet x)) fun _ _ h ↦ sound (PZFA.ofPSet_equiv_iff.mpr h)

@[simp] theorem ofPure_mk (x : PSet.{u}) :
    ofPure (U := U) (ZFSet.mk x) = mk (PZFA.ofPSet x) := by rfl

/-- `ZFASet.ofPure` is injective. -/
theorem ofPure_injective : Function.Injective (ofPure (U := U)) :=
  Quotient.ind₂ fun _ _ h ↦ ZFSet.sound (PZFA.ofPSet_equiv_iff.mp (exact h))

@[simp, grind =] theorem ofPure_inj {x y : ZFSet.{u}} :
    ofPure (U := U) x = ofPure y ↔ x = y := ofPure_injective.eq_iff

@[simp] theorem isSet_ofPure (z : ZFSet.{u}) : (ofPure (U := U) z).IsSet :=
  Quotient.inductionOn z fun ⟨ι, _⟩ ↦ isSet_mk_set ι _

@[simp] theorem not_isAtom_ofPure (z : ZFSet.{u}) : ¬ (ofPure (U := U) z).IsAtom := isSet_ofPure z

@[simp] theorem ofPure_ne_atom (z : ZFSet.{u}) (a : U) : ofPure z ≠ atom a :=
  fun h ↦ not_isAtom_ofPure z ⟨a, h⟩

@[simp] theorem atom_ne_ofPure (a : U) (z : ZFSet.{u}) : atom a ≠ ofPure z :=
  (ofPure_ne_atom z a).symm

/-- Membership in `ofPure z` corresponds to pure members of `z`. -/
theorem mem_ofPure_iff {y : ZFASet.{u} U} {z : ZFSet.{u}} :
    y ∈ ofPure (U := U) z ↔ ∃ w ∈ z, y = ofPure w := by
  induction z using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨ι, f⟩
    simp only [ZFSet.mk_eq, ofPure_mk, PZFA.ofPSet, mem_mk_set_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨ZFSet.mk (f i), PSet.Mem.mk f i, hi⟩, fun ⟨w, hw, hy⟩ ↦ ?_⟩
    induction w using Quotient.inductionOn with
    | h v => obtain ⟨i, hvi⟩ := hw; exact ⟨i, hy.trans (sound (PZFA.ofPSet_equiv_iff.mpr hvi))⟩

@[simp, grind =] theorem ofPure_mem_ofPure_iff {w z : ZFSet.{u}} :
    ofPure (U := U) w ∈ ofPure z ↔ w ∈ z := by
  rw [mem_ofPure_iff]
  exact ⟨fun ⟨w', hw', hEq⟩ ↦ ofPure_injective hEq ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩

@[simp, grind =] theorem ofPure_empty : ofPure (U := U) ∅ = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_ofPure ∅) fun y hy ↦ by
    obtain ⟨w, hw, _⟩ := mem_ofPure_iff.mp hy; exact ZFSet.notMem_empty w hw

/-- Predicate asserting that `x : ZFASet.{u} U` is a pure set (in the range of `ofPure`). -/
def IsPure (x : ZFASet.{u} U) : Prop := ∃ z : ZFSet.{u}, x = ofPure z

theorem isPure_def (x : ZFASet.{u} U) : x.IsPure = (∃ z : ZFSet.{u}, x = ofPure z) := by rfl
@[simp] theorem isPure_ofPure (z : ZFSet.{u}) : (ofPure (U := U) z).IsPure := ⟨z, rfl⟩
@[simp] theorem isPure_empty : (∅ : ZFASet.{u} U).IsPure :=
  ofPure_empty (U := U) ▸ isPure_ofPure ∅
@[simp] theorem not_isPure_atom (a : U) : ¬ (atom a).IsPure := fun ⟨z, hz⟩ ↦ atom_ne_ofPure a z hz

/-- Every pure ZFA element is a set. -/
theorem IsPure.isSet {x : ZFASet.{u} U} (hx : x.IsPure) : x.IsSet := by
  obtain ⟨z, rfl⟩ := hx; exact isSet_ofPure z

/-- Every member of a pure ZFA set is pure. -/
theorem IsPure.mem {x y : ZFASet.{u} U} (hx : x.IsPure) (hy : y ∈ x) : y.IsPure := by
  obtain ⟨z, rfl⟩ := hx; obtain ⟨w, _, rfl⟩ := mem_ofPure_iff.mp hy; exact isPure_ofPure w

/-- Recursive characterization of pure ZFA sets: `x` is pure iff `x` is a set whose members are all
pure. -/
theorem isPure_iff {x : ZFASet.{u} U} : x.IsPure ↔ x.IsSet ∧ ∀ y ∈ x, y.IsPure := by
  refine ⟨fun hx ↦ ⟨hx.isSet, fun _ hy ↦ hx.mem hy⟩, ?_⟩
  induction x using inductionOn with
  | h x _ =>
    rintro ⟨hx, hmem⟩
    obtain ⟨ι, f, rfl⟩ := isSet_iff_exists_mk_set.mp hx
    classical
    let g : ι → ZFSet.{u} := fun i ↦
      Classical.choose (hmem (mk (f i)) (mem_mk_set_iff.mpr ⟨i, rfl⟩))
    have hg : ∀ i, mk (f i) = ofPure (g i) := fun i ↦
      Classical.choose_spec (hmem (mk (f i)) (mem_mk_set_iff.mpr ⟨i, rfl⟩))
    refine ⟨ZFSet.range g, ext_of_isSet (isSet_mk_set ι f) (isSet_ofPure _) fun y ↦ ?_⟩
    rw [mem_mk_set_iff, mem_ofPure_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨g i, ZFSet.mem_range.mpr ⟨i, rfl⟩, hi.trans (hg i)⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hw
    exact ⟨i, (hg i).symm⟩

/-- Retraction sending a pure ZFA set `x` to its underlying `ZFSet.{u}` preimage (and `∅` on
non-pure elements). -/
noncomputable def toPure (x : ZFASet.{u} U) : ZFSet.{u} := by
  classical exact if h : x.IsPure then Classical.choose h else ∅

@[simp, grind =] theorem toPure_ofPure (z : ZFSet.{u}) : toPure (ofPure (U := U) z) = z := by
  classical
  have h : (ofPure (U := U) z).IsPure := isPure_ofPure z
  simp only [toPure, h, ↓reduceDIte]
  exact ofPure_injective (Classical.choose_spec h).symm

/-- `ofPure` is right-inverse to `toPure` on pure ZFA sets. -/
theorem ofPure_toPure {x : ZFASet.{u} U} (hx : x.IsPure) : ofPure (U := U) (toPure x) = x := by
  classical
  simp only [toPure, hx, ↓reduceDIte]
  exact (Classical.choose_spec hx).symm

end Pure

/-! ### 5. Standard ZFA set constructors, ordered pairs, and Cartesian products -/

section Constructors

variable {U : Type u}

/-! #### Insertion, singletons, and unordered pairs -/

/-- Insert `x` into `y`, producing the ZFA set `{x} ∪ y` (and `{x}` when `y` is an atom). -/
protected def insert (x y : ZFASet.{u} U) : ZFASet.{u} U :=
  Quotient.lift₂ (fun a b ↦ mk (PZFA.insert a b))
    (fun _ _ _ _ ha hb ↦ sound (PZFA.insert_equiv ha hb)) x y

/-- `Insert` instance on `ZFASet.{u} U`. -/
instance instInsert : Insert (ZFASet.{u} U) (ZFASet.{u} U) := ⟨ZFASet.insert⟩

theorem insert_def (x y : ZFASet.{u} U) : Insert.insert x y = ZFASet.insert x y := rfl

@[simp] theorem insert_eq (x y : ZFASet.{u} U) : ZFASet.insert x y = Insert.insert x y := rfl

@[simp] theorem insert_mk (a b : PZFA.{u} U) :
    Insert.insert (mk a) (mk b) = mk (PZFA.insert a b) := by
  change ZFASet.insert (mk a) (mk b) = mk (PZFA.insert a b); rfl

@[simp] theorem isSet_insert (x y : ZFASet.{u} U) : (insert x y : ZFASet.{u} U).IsSet := by
  induction x using ind with
  | h a =>
    induction y using ind with
    | h b => rw [insert_mk]; cases b <;> exact isSet_mk_set _ _

@[simp] theorem not_isAtom_insert (x y : ZFASet.{u} U) : ¬ (insert x y : ZFASet.{u} U).IsAtom :=
  isSet_insert x y

@[simp, grind =] theorem mem_insert_iff {x y z : ZFASet.{u} U} :
    z ∈ insert x y ↔ z = x ∨ z ∈ y := by
  induction x using ind with
  | h a =>
    induction y using ind with
    | h b =>
      induction z using ind with
      | h c => rw [insert_mk, mk_mem_mk_iff, mk_mem_mk_iff, PZFA.mem_insert_iff, mk_eq_mk_iff]

@[simp, grind =] theorem ofPure_insert (x y : ZFSet.{u}) :
    ofPure (U := U) (insert x y) = insert (ofPure x) (ofPure y) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_insert _ _) fun z ↦ ?_
  rw [mem_ofPure_iff, mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rcases ZFSet.mem_insert_iff.mp hw with rfl | hwy
    · exact Or.inl rfl
    · exact Or.inr (ofPure_mem_ofPure_iff.mpr hwy)
  · rintro (rfl | hz)
    · exact ⟨x, ZFSet.mem_insert x y, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := mem_ofPure_iff.mp hz
      exact ⟨w, ZFSet.mem_insert_of_mem x hw, rfl⟩

/-- Inserting a pure set into a pure set produces a pure set. -/
theorem IsPure.insert {x y : ZFASet.{u} U} (hx : x.IsPure) (hy : y.IsPure) :
    (insert x y).IsPure := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  exact ofPure_insert (U := U) u v ▸ isPure_ofPure (Insert.insert u v)

/-- Singleton ZFA set `{x}`. -/
def singleton (x : ZFASet.{u} U) : ZFASet.{u} U := insert x ∅

/-- `Singleton` instance on `ZFASet.{u} U`. -/
instance instSingleton : Singleton (ZFASet.{u} U) (ZFASet.{u} U) := ⟨singleton⟩

/-- `LawfulSingleton` instance (`insert x ∅ = {x}`) on `ZFASet.{u} U`. -/
instance instLawfulSingleton : LawfulSingleton (ZFASet.{u} U) (ZFASet.{u} U) := ⟨fun _ ↦ rfl⟩

theorem singleton_def (x : ZFASet.{u} U) : singleton x = insert x ∅ := by rfl
@[simp] theorem singleton_eq (x : ZFASet.{u} U) : singleton x = {x} := rfl
@[simp] theorem isSet_singleton (x : ZFASet.{u} U) : ({x} : ZFASet.{u} U).IsSet := isSet_insert x ∅
@[simp] theorem not_isAtom_singleton (x : ZFASet.{u} U) : ¬ ({x} : ZFASet.{u} U).IsAtom :=
  isSet_singleton x

@[simp, grind =] theorem mem_singleton_iff {x z : ZFASet.{u} U} :
    z ∈ ({x} : ZFASet.{u} U) ↔ z = x := by
  change z ∈ insert x ∅ ↔ z = x
  rw [mem_insert_iff, or_iff_left (notMem_empty z)]

/-- `ZFASet.singleton` is injective on all ZFA elements (atoms and sets). -/
theorem singleton_injective : Function.Injective (fun x : ZFASet.{u} U ↦ ({x} : ZFASet.{u} U)) := by
  intro x y h
  change ({x} : ZFASet.{u} U) = {y} at h
  have hm : x ∈ ({x} : ZFASet.{u} U) := mem_singleton_iff.mpr rfl
  rwa [h, mem_singleton_iff] at hm

@[simp, grind =] theorem singleton_inj {x y : ZFASet.{u} U} :
    ({x} : ZFASet.{u} U) = {y} ↔ x = y := singleton_injective.eq_iff

@[simp, grind =] theorem ofPure_singleton (x : ZFSet.{u}) :
    ofPure (U := U) {x} = {ofPure x} := by
  change ofPure (insert x ∅) = insert (ofPure x) ∅
  rw [ofPure_insert, ofPure_empty]

/-- The singleton of a pure set is pure. -/
theorem IsPure.singleton {x : ZFASet.{u} U} (hx : x.IsPure) : ({x} : ZFASet.{u} U).IsPure :=
  hx.insert isPure_empty

/-- Unordered pair `{x, y}` of two ZFA elements. -/
def upair (x y : ZFASet.{u} U) : ZFASet.{u} U := insert x {y}

theorem upair_def (x y : ZFASet.{u} U) : upair x y = insert x {y} := by rfl
@[simp] theorem upair_eq (x y : ZFASet.{u} U) : upair x y = {x, y} := by rfl

/-- Every unordered pair `upair x y` is a set. -/
theorem isSet_upair (x y : ZFASet.{u} U) : (upair x y).IsSet := isSet_insert x {y}

@[grind =] theorem mem_upair_iff {x y z : ZFASet.{u} U} : z ∈ upair x y ↔ z = x ∨ z = y := by simp

@[simp] theorem upair_self (x : ZFASet.{u} U) : ({x, x} : ZFASet.{u} U) = {x} :=
  ext_of_isSet (isSet_insert x {x}) (isSet_singleton x) fun _ ↦ by simp

/-- Unordered pairing is symmetric. -/
theorem upair_comm (x y : ZFASet.{u} U) : ({x, y} : ZFASet.{u} U) = {y, x} :=
  ext_of_isSet (isSet_insert x {y}) (isSet_insert y {x}) fun _ ↦ by simp [or_comm]

@[simp] theorem upair_eq_singleton_iff {x y z : ZFASet.{u} U} :
    ({x, y} : ZFASet.{u} U) = {z} ↔ x = z ∧ y = z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx : x ∈ ({x, y} : ZFASet.{u} U) := by simp
    have hy : y ∈ ({x, y} : ZFASet.{u} U) := by simp
    rw [h, mem_singleton_iff] at hx hy
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩; exact upair_self _

@[simp] theorem singleton_eq_upair_iff {x y z : ZFASet.{u} U} :
    ({x} : ZFASet.{u} U) = {y, z} ↔ x = y ∧ x = z := by
  rw [eq_comm, upair_eq_singleton_iff]; tauto

/-- `ofPure` commutes with unordered pairing `{x, y}`. -/
theorem ofPure_upair (x y : ZFSet.{u}) :
    ofPure (U := U) {x, y} = upair (ofPure x) (ofPure y) := by simp

/-- The unordered pair of two pure sets is pure. -/
theorem IsPure.upair {x y : ZFASet.{u} U} (hx : x.IsPure) (hy : y.IsPure) :
    ({x, y} : ZFASet.{u} U).IsPure := hx.insert hy.singleton

/-! #### Separation (`sep`) -/

/-- ZFA separation `{z ∈ x | p z}`, returning `∅` when `x` is an atom. -/
def sep (x : ZFASet.{u} U) (p : ZFASet.{u} U → Prop) : ZFASet.{u} U :=
  Quotient.lift (fun a ↦ mk (PZFA.sep (fun z ↦ p (mk z)) a))
    (fun _ _ hab ↦ sound (PZFA.sep_equiv (fun huv hu ↦ sound huv ▸ hu) hab)) x

@[simp] theorem sep_mk (a : PZFA.{u} U) (p : ZFASet.{u} U → Prop) :
    sep (mk a) p = mk (PZFA.sep (fun z ↦ p (mk z)) a) := by rfl

@[simp] theorem isSet_sep (x : ZFASet.{u} U) (p : ZFASet.{u} U → Prop) : (sep x p).IsSet := by
  induction x using ind with
  | h a => rw [sep_mk]; cases a <;> exact isSet_mk_set _ _

@[simp] theorem not_isAtom_sep (x : ZFASet.{u} U) (p : ZFASet.{u} U → Prop) : ¬ (sep x p).IsAtom :=
  isSet_sep x p

@[simp, grind =] theorem mem_sep_iff {x z : ZFASet.{u} U} {p : ZFASet.{u} U → Prop} :
    z ∈ sep x p ↔ z ∈ x ∧ p z := by
  induction x using ind with
  | h a =>
    induction z using ind with
    | h c =>
      rw [sep_mk, mk_mem_mk_iff, mk_mem_mk_iff]
      exact PZFA.mem_sep_iff (p := fun w ↦ p (mk w)) (fun huv hu ↦ sound huv ▸ hu)

@[simp] theorem sep_empty (p : ZFASet.{u} U → Prop) : sep (∅ : ZFASet.{u} U) p = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_sep ∅ p) (by simp)

@[simp] theorem sep_atom (a : U) (p : ZFASet.{u} U → Prop) : sep (atom a) p = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_sep (atom a) p) (by simp)

@[simp, grind =] theorem ofPure_sep (q : ZFSet.{u} → Prop) (z : ZFSet.{u}) :
    ofPure (U := U) (ZFSet.sep q z) = sep (ofPure z) (fun y ↦ ∃ w, y = ofPure w ∧ q w) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_sep _ _) fun y ↦ ?_
  rw [mem_ofPure_iff, mem_sep_iff, mem_ofPure_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwz, hqw⟩ := ZFSet.mem_sep.mp hw
    exact ⟨⟨w, hwz, rfl⟩, w, rfl, hqw⟩
  · rintro ⟨⟨w, hwz, rfl⟩, w', hEq, hqw'⟩
    cases ofPure_injective hEq
    exact ⟨w, ZFSet.mem_sep.mpr ⟨hwz, hqw'⟩, rfl⟩

/-- Separating over `ofPure z` corresponds to `ZFSet.sep` along `ofPure`. -/
theorem sep_ofPure (z : ZFSet.{u}) (p : ZFASet.{u} U → Prop) :
    sep (ofPure (U := U) z) p = ofPure (ZFSet.sep (fun w ↦ p (ofPure w)) z) := by
  refine ext_of_isSet (isSet_sep _ _) (isSet_ofPure _) fun y ↦ ?_
  rw [mem_sep_iff, mem_ofPure_iff, mem_ofPure_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨w, hwz, rfl⟩, hpy⟩; exact ⟨w, ZFSet.mem_sep.mpr ⟨hwz, hpy⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwz, hpw⟩ := ZFSet.mem_sep.mp hw
    exact ⟨⟨w, hwz, rfl⟩, hpw⟩

/-- Separation over a pure set produces a pure set. -/
theorem IsPure.sep {x : ZFASet.{u} U} (hx : x.IsPure) (p : ZFASet.{u} U → Prop) :
    (sep x p).IsPure :=
  isPure_iff.mpr ⟨isSet_sep x p, fun _ hy ↦ hx.mem (mem_sep_iff.mp hy).1⟩

/-! #### Arbitrary union (`sUnion`) and binary Boolean operations (`∪`, `∩`, `\`) -/

/-- ZFA union `⋃₀ x`, collecting all elements of elements of `x` (returning `∅` on atoms). -/
def sUnion (x : ZFASet.{u} U) : ZFASet.{u} U :=
  Quotient.lift (fun a ↦ mk (PZFA.sUnion a)) (fun _ _ hab ↦ sound (PZFA.sUnion_equiv hab)) x

@[simp] theorem sUnion_mk (a : PZFA.{u} U) : sUnion (mk a) = mk (PZFA.sUnion a) := by rfl
@[simp] theorem isSet_sUnion (x : ZFASet.{u} U) : (sUnion x).IsSet := by
  induction x using ind with
  | h a => rw [sUnion_mk]; exact isSet_mk_set _ _
@[simp] theorem not_isAtom_sUnion (x : ZFASet.{u} U) : ¬ (sUnion x).IsAtom := isSet_sUnion x

@[grind =] theorem mem_sUnion_iff {x z : ZFASet.{u} U} :
    z ∈ sUnion x ↔ ∃ y ∈ x, z ∈ y := by
  induction x using ind with
  | h a =>
    induction z using ind with
    | h c =>
      rw [sUnion_mk, mk_mem_mk_iff, PZFA.mem_sUnion_iff]
      refine ⟨fun ⟨y, hyx, hcy⟩ ↦ ⟨mk y, mk_mem_mk_iff.mpr hyx, mk_mem_mk_iff.mpr hcy⟩,
        fun ⟨y, hyx, hcy⟩ ↦ ?_⟩
      induction y using ind with
      | h b => exact ⟨b, mk_mem_mk_iff.mp hyx, mk_mem_mk_iff.mp hcy⟩

@[simp] theorem sUnion_empty : sUnion (∅ : ZFASet.{u} U) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_sUnion ∅) (by simp [mem_sUnion_iff])
@[simp] theorem sUnion_atom (a : U) : sUnion (atom a) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_sUnion (atom a)) (by simp [mem_sUnion_iff])
@[simp] theorem sUnion_singleton_of_isSet {x : ZFASet.{u} U} (hx : x.IsSet) : sUnion {x} = x :=
  ext_of_isSet (isSet_sUnion {x}) hx (by simp [mem_sUnion_iff])

@[simp, grind =] theorem ofPure_sUnion (z : ZFSet.{u}) :
    ofPure (U := U) (ZFSet.sUnion z) = sUnion (ofPure z) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_sUnion _) fun y ↦ ?_
  rw [mem_ofPure_iff, mem_sUnion_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hvz, hwv⟩ := ZFSet.mem_sUnion.mp hw
    exact ⟨ofPure v, ofPure_mem_ofPure_iff.mpr hvz, ofPure_mem_ofPure_iff.mpr hwv⟩
  · rintro ⟨u, huz, hyu⟩
    obtain ⟨v, hvz, rfl⟩ := mem_ofPure_iff.mp huz
    obtain ⟨w, hwv, rfl⟩ := mem_ofPure_iff.mp hyu
    exact ⟨w, ZFSet.mem_sUnion.mpr ⟨v, hvz, hwv⟩, rfl⟩

/-- Arbitrary union of a pure set is pure. -/
theorem IsPure.sUnion {x : ZFASet.{u} U} (hx : x.IsPure) : (sUnion x).IsPure :=
  isPure_iff.mpr ⟨isSet_sUnion x, fun _ hz ↦
    let ⟨_, hyx, hzy⟩ := mem_sUnion_iff.mp hz; (hx.mem hyx).mem hzy⟩

/-- Binary union `x ∪ y` of two ZFA elements, defined as `sUnion {x, y}`. -/
def union (x y : ZFASet.{u} U) : ZFASet.{u} U := sUnion {x, y}

/-- `Union` instance (`x ∪ y`) on `ZFASet.{u} U`. -/
instance instUnion : Union (ZFASet.{u} U) := ⟨union⟩

theorem union_def (x y : ZFASet.{u} U) : x ∪ y = sUnion {x, y} := by rfl
@[simp] theorem union_eq (x y : ZFASet.{u} U) : union x y = x ∪ y := rfl
@[simp] theorem isSet_union (x y : ZFASet.{u} U) : (x ∪ y).IsSet := by
  rw [union_def]; exact isSet_sUnion {x, y}
@[simp] theorem not_isAtom_union (x y : ZFASet.{u} U) : ¬ (x ∪ y).IsAtom := isSet_union x y
@[simp, grind =] theorem mem_union_iff {x y z : ZFASet.{u} U} : z ∈ x ∪ y ↔ z ∈ x ∨ z ∈ y := by
  simp [union_def, mem_sUnion_iff]

@[simp, grind =] theorem ofPure_union (x y : ZFSet.{u}) :
    ofPure (U := U) (x ∪ y) = ofPure x ∪ ofPure y := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_union _ _) fun z ↦ ?_
  rw [mem_ofPure_iff, mem_union_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rcases ZFSet.mem_union.mp hw with hwx | hwy
    · exact Or.inl (ofPure_mem_ofPure_iff.mpr hwx)
    · exact Or.inr (ofPure_mem_ofPure_iff.mpr hwy)
  · rintro (hzx | hzy)
    · obtain ⟨w, hw, rfl⟩ := mem_ofPure_iff.mp hzx
      exact ⟨w, ZFSet.mem_union.mpr (Or.inl hw), rfl⟩
    · obtain ⟨w, hw, rfl⟩ := mem_ofPure_iff.mp hzy
      exact ⟨w, ZFSet.mem_union.mpr (Or.inr hw), rfl⟩

/-- Binary union of two pure sets is pure. -/
theorem IsPure.union {x y : ZFASet.{u} U} (hx : x.IsPure) (hy : y.IsPure) : (x ∪ y).IsPure := by
  rw [union_def]; exact (hx.upair hy).sUnion

/-- Binary intersection `x ∩ y` of two ZFA elements. -/
def inter (x y : ZFASet.{u} U) : ZFASet.{u} U := sep x (· ∈ y)

/-- `Inter` instance (`x ∩ y`) on `ZFASet.{u} U`. -/
instance instInter : Inter (ZFASet.{u} U) := ⟨inter⟩

theorem inter_def (x y : ZFASet.{u} U) : x ∩ y = sep x (· ∈ y) := by rfl
@[simp] theorem inter_eq (x y : ZFASet.{u} U) : inter x y = x ∩ y := rfl
@[simp] theorem isSet_inter (x y : ZFASet.{u} U) : (x ∩ y).IsSet := by
  rw [inter_def]; exact isSet_sep x (· ∈ y)
@[simp] theorem not_isAtom_inter (x y : ZFASet.{u} U) : ¬ (x ∩ y).IsAtom := isSet_inter x y
@[simp, grind =] theorem mem_inter_iff {x y z : ZFASet.{u} U} : z ∈ x ∩ y ↔ z ∈ x ∧ z ∈ y := by
  rw [inter_def, mem_sep_iff]

@[simp, grind =] theorem ofPure_inter (x y : ZFSet.{u}) :
    ofPure (U := U) (x ∩ y) = ofPure x ∩ ofPure y := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_inter _ _) fun z ↦ ?_
  rw [mem_ofPure_iff, mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwx, hwy⟩ := ZFSet.mem_inter.mp hw
    exact ⟨ofPure_mem_ofPure_iff.mpr hwx, ofPure_mem_ofPure_iff.mpr hwy⟩
  · rintro ⟨hzx, hzy⟩
    obtain ⟨w, hwx, rfl⟩ := mem_ofPure_iff.mp hzx
    exact ⟨w, ZFSet.mem_inter.mpr ⟨hwx, ofPure_mem_ofPure_iff.mp hzy⟩, rfl⟩

/-- Intersecting a pure set with any ZFA element produces a pure set. -/
theorem IsPure.inter_left {x : ZFASet.{u} U} (hx : x.IsPure) (y : ZFASet.{u} U) :
    (x ∩ y).IsPure := by rw [inter_def]; exact hx.sep (· ∈ y)

/-- Set difference `x \ y` of two ZFA elements. -/
def sdiff (x y : ZFASet.{u} U) : ZFASet.{u} U := sep x (· ∉ y)

/-- `SDiff` instance (`x \ y`) on `ZFASet.{u} U`. -/
instance instSDiff : SDiff (ZFASet.{u} U) := ⟨sdiff⟩

theorem sdiff_def (x y : ZFASet.{u} U) : x \ y = sep x (· ∉ y) := by rfl
@[simp] theorem sdiff_eq (x y : ZFASet.{u} U) : sdiff x y = x \ y := rfl
@[simp] theorem isSet_sdiff (x y : ZFASet.{u} U) : (x \ y).IsSet := by
  rw [sdiff_def]; exact isSet_sep x (· ∉ y)
@[simp] theorem not_isAtom_sdiff (x y : ZFASet.{u} U) : ¬ (x \ y).IsAtom := isSet_sdiff x y
@[simp, grind =] theorem mem_sdiff_iff {x y z : ZFASet.{u} U} : z ∈ x \ y ↔ z ∈ x ∧ z ∉ y := by
  rw [sdiff_def, mem_sep_iff]

@[simp, grind =] theorem ofPure_sdiff (x y : ZFSet.{u}) :
    ofPure (U := U) (x \ y) = ofPure x \ ofPure y := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_sdiff _ _) fun z ↦ ?_
  rw [mem_ofPure_iff, mem_sdiff_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwx, hwy⟩ := ZFSet.mem_sdiff.mp hw
    exact ⟨ofPure_mem_ofPure_iff.mpr hwx, fun hz ↦ hwy (ofPure_mem_ofPure_iff.mp hz)⟩
  · rintro ⟨hzx, hzy⟩
    obtain ⟨w, hwx, rfl⟩ := mem_ofPure_iff.mp hzx
    exact ⟨w, ZFSet.mem_sdiff.mpr ⟨hwx, fun hwy ↦ hzy (ofPure_mem_ofPure_iff.mpr hwy)⟩, rfl⟩

/-- Removing any ZFA element from a pure set produces a pure set. -/
theorem IsPure.sdiff {x : ZFASet.{u} U} (hx : x.IsPure) (y : ZFASet.{u} U) :
    (x \ y).IsPure := by rw [sdiff_def]; exact hx.sep (· ∉ y)

/-! #### Powerset and indexed range -/

/-- ZFA powerset `𝒫(x)`, consisting of all ZFA sets `z` whose members belong to `x`. -/
def powerset (x : ZFASet.{u} U) : ZFASet.{u} U :=
  Quotient.lift (fun a ↦ mk (PZFA.powerset a)) (fun _ _ hab ↦ sound (PZFA.powerset_equiv hab)) x

@[simp] theorem powerset_mk (a : PZFA.{u} U) : powerset (mk a) = mk (PZFA.powerset a) := by rfl
@[simp] theorem isSet_powerset (x : ZFASet.{u} U) : (powerset x).IsSet := by
  induction x using ind with
  | h a => rw [powerset_mk]; exact isSet_mk_set _ _
@[simp] theorem not_isAtom_powerset (x : ZFASet.{u} U) : ¬ (powerset x).IsAtom := isSet_powerset x

@[grind =] theorem mem_powerset_iff {x z : ZFASet.{u} U} :
    z ∈ powerset x ↔ z.IsSet ∧ ∀ w ∈ z, w ∈ x := by
  induction x using ind with
  | h a =>
    induction z using ind with
    | h c =>
      rw [powerset_mk]
      cases c with
      | atom b =>
        rw [← atom_def b]
        refine ⟨fun h ↦ ?_, fun ⟨hb, _⟩ ↦ (not_isSet_atom b hb).elim⟩
        obtain ⟨_, hs⟩ := mem_mk_set_iff.mp h
        exact (atom_ne_mk_set b _ _ hs).elim
      | set κ g =>
        rw [mk_mem_mk_iff, PZFA.mem_powerset_set_iff]
        refine ⟨fun h ↦ ⟨isSet_mk_set κ g, fun w ↦ ?_⟩,
          fun ⟨_, h⟩ d hd ↦ mk_mem_mk_iff.mp (h (mk d) (mk_mem_mk_iff.mpr hd))⟩
        induction w using ind with
        | h d => exact fun hd ↦ mk_mem_mk_iff.mpr (h d (mk_mem_mk_iff.mp hd))

@[simp, grind =] theorem ofPure_powerset (z : ZFSet.{u}) :
    ofPure (U := U) (ZFSet.powerset z) = powerset (ofPure z) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_powerset _) fun y ↦ ?_
  rw [mem_ofPure_iff, mem_powerset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have hwz : w ⊆ z := ZFSet.mem_powerset.mp hw
    refine ⟨isSet_ofPure w, fun u hu ↦ ?_⟩
    obtain ⟨v, hvw, rfl⟩ := mem_ofPure_iff.mp hu
    exact ofPure_mem_ofPure_iff.mpr (hwz hvw)
  · rintro ⟨hy, hsub⟩
    have hyPure : y.IsPure := isPure_iff.mpr ⟨hy, fun u hu ↦ (isPure_ofPure z).mem (hsub u hu)⟩
    obtain ⟨w, rfl⟩ := hyPure
    refine ⟨w, ZFSet.mem_powerset.mpr fun v hvw ↦ ?_, rfl⟩
    exact ofPure_mem_ofPure_iff.mp (hsub (ofPure v) (ofPure_mem_ofPure_iff.mpr hvw))

/-- Powerset of a pure set is pure. -/
theorem IsPure.powerset {x : ZFASet.{u} U} (hx : x.IsPure) : (powerset x).IsPure := by
  obtain ⟨z, rfl⟩ := hx
  exact ofPure_powerset (U := U) z ▸ isPure_ofPure (ZFSet.powerset z)

/-- The ZFA set `{f i | i : ι}` formed as the range of `f : ι → ZFASet.{u} U` (`ι : Type u`). -/
noncomputable def range {ι : Type u} (f : ι → ZFASet.{u} U) : ZFASet.{u} U :=
  mk (.set ι fun i ↦ (f i).out)

theorem range_def {ι : Type u} (f : ι → ZFASet.{u} U) :
    range f = mk (.set ι fun i ↦ (f i).out) := by rfl
@[simp] theorem isSet_range {ι : Type u} (f : ι → ZFASet.{u} U) : (range f).IsSet :=
  isSet_mk_set ι _
@[simp] theorem not_isAtom_range {ι : Type u} (f : ι → ZFASet.{u} U) : ¬ (range f).IsAtom :=
  isSet_range f
@[grind =] theorem mem_range_iff {ι : Type u} {f : ι → ZFASet.{u} U} {z : ZFASet.{u} U} :
    z ∈ range f ↔ ∃ i, z = f i := by simp [range_def, mem_mk_set_iff]

/-- Every value `f i` belongs to `range f`. -/
theorem mem_range_self {ι : Type u} (f : ι → ZFASet.{u} U) (i : ι) : f i ∈ range f :=
  mem_range_iff.mpr ⟨i, rfl⟩

@[simp, grind =] theorem ofPure_range {ι : Type u} (f : ι → ZFSet.{u}) :
    ofPure (U := U) (ZFSet.range f) = range (fun i ↦ ofPure (f i)) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_range _) fun z ↦ ?_
  rw [mem_ofPure_iff, mem_range_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩; obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hw; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨f i, ZFSet.mem_range.mpr ⟨i, rfl⟩, rfl⟩

theorem isPure_range_iff {ι : Type u} {f : ι → ZFASet.{u} U} :
    (range f).IsPure ↔ ∀ i, (f i).IsPure := by rw [isPure_iff]; simp [mem_range_iff]

/-! #### Kuratowski ordered pair (`pair`) and Cartesian product (`prod`) -/

/-- Kuratowski ordered pair `⟨x, y⟩ = {{x}, {x, y}}` of two ZFA elements (atoms or sets). -/
def pair (x y : ZFASet.{u} U) : ZFASet.{u} U := upair (singleton x) (upair x y)

theorem pair_def (x y : ZFASet.{u} U) : pair x y = upair (singleton x) (upair x y) := by rfl

@[simp] theorem isSet_pair (x y : ZFASet.{u} U) : (pair x y).IsSet :=
  isSet_upair (singleton x) (upair x y)

@[simp] theorem not_isAtom_pair (x y : ZFASet.{u} U) : ¬ (pair x y).IsAtom := isSet_pair x y

theorem mem_pair_iff {x y z : ZFASet.{u} U} : z ∈ pair x y ↔ z = {x} ∨ z = {x, y} := by
  simp [pair_def]

/-- Kuratowski ordered pairing `ZFASet.pair` is injective in both coordinates on all ZFA elements
(both atoms and sets). -/
theorem pair_injective : Function.Injective2 (pair (U := U)) := by
  intro x₁ x₂ y₁ y₂ h
  have hx₁_mem : ({x₁} : ZFASet.{u} U) ∈ pair x₂ y₂ := h ▸ mem_pair_iff.mpr (Or.inl rfl)
  have hxEq : x₁ = x₂ := by
    rcases mem_pair_iff.mp hx₁_mem with h₁ | h₂
    · exact singleton_inj.mp h₁
    · exact (singleton_eq_upair_iff.mp h₂).1
  rcases hxEq with rfl
  by_cases hyx : y₁ = x₁
  · rw [hyx] at h
    have hy₂_mem : ({x₁, y₂} : ZFASet.{u} U) ∈ pair x₁ x₁ := h.symm ▸ mem_pair_iff.mpr (Or.inr rfl)
    rcases mem_pair_iff.mp hy₂_mem with h₁ | h₂
    · exact ⟨rfl, hyx.trans (upair_eq_singleton_iff.mp h₁).2.symm⟩
    · rw [upair_self] at h₂
      exact ⟨rfl, hyx.trans (upair_eq_singleton_iff.mp h₂).2.symm⟩
  · have hy₁_mem : ({x₁, y₁} : ZFASet.{u} U) ∈ pair x₁ y₂ := h ▸ mem_pair_iff.mpr (Or.inr rfl)
    rcases mem_pair_iff.mp hy₁_mem with h₁ | h₂
    · exact (hyx (upair_eq_singleton_iff.mp h₁).2).elim
    · have hy₁_in : y₁ ∈ ({x₁, y₂} : ZFASet.{u} U) := by rw [← h₂]; simp
      rcases mem_upair_iff.mp hy₁_in with hxy | hyy
      · exact (hyx hxy).elim
      · exact ⟨rfl, hyy⟩

@[simp, grind =] theorem pair_inj {x₁ y₁ x₂ y₂ : ZFASet.{u} U} :
    pair x₁ y₁ = pair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := pair_injective.eq_iff

@[simp, grind =] theorem ofPure_pair (x y : ZFSet.{u}) :
    ofPure (U := U) (ZFSet.pair x y) = pair (ofPure x) (ofPure y) := by simp [ZFSet.pair, pair_def]

theorem isPure_pair_iff {x y : ZFASet.{u} U} :
    (pair x y).IsPure ↔ x.IsPure ∧ y.IsPure := by
  refine ⟨fun hp ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.singleton.upair (hx.upair hy)⟩
  have hxy : ({x, y} : ZFASet.{u} U).IsPure := hp.mem (mem_pair_iff.mpr (Or.inr rfl))
  exact ⟨hxy.mem (by simp), hxy.mem (by simp)⟩

/-- Cartesian product `A × B = {pair a b | a ∈ A ∧ b ∈ B}` of two ZFA elements (empty when `A` or
`B` is an atom). -/
def prod (A B : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (powerset (powerset (A ∪ B))) fun z ↦ ∃ a ∈ A, ∃ b ∈ B, z = pair a b

theorem prod_def (A B : ZFASet.{u} U) :
    prod A B = sep (powerset (powerset (A ∪ B))) fun z ↦
      ∃ a ∈ A, ∃ b ∈ B, z = pair a b := by rfl

@[simp] theorem isSet_prod (A B : ZFASet.{u} U) : (prod A B).IsSet := isSet_sep _ _

@[simp] theorem not_isAtom_prod (A B : ZFASet.{u} U) : ¬ (prod A B).IsAtom := isSet_prod A B

@[grind =] theorem mem_prod_iff {A B z : ZFASet.{u} U} :
    z ∈ prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = pair a b := by
  rw [prod_def, mem_sep_iff]
  refine ⟨And.right, ?_⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  refine ⟨?_, a, ha, b, hb, rfl⟩
  rw [mem_powerset_iff]
  refine ⟨isSet_pair a b, fun u hu ↦ ?_⟩
  rw [mem_powerset_iff]
  rcases mem_pair_iff.mp hu with rfl | rfl
  · refine ⟨isSet_singleton a, fun w hw ↦ ?_⟩
    rw [mem_singleton_iff.mp hw]; exact mem_union_iff.mpr (Or.inl ha)
  · refine ⟨isSet_insert a {b}, fun w hw ↦ ?_⟩
    rcases mem_upair_iff.mp hw with rfl | rfl
    · exact mem_union_iff.mpr (Or.inl ha)
    · exact mem_union_iff.mpr (Or.inr hb)

@[grind =] theorem pair_mem_prod_iff {A B a b : ZFASet.{u} U} :
    pair a b ∈ prod A B ↔ a ∈ A ∧ b ∈ B := by simp [mem_prod_iff]

@[simp] theorem prod_empty_left (B : ZFASet.{u} U) : prod ∅ B = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_prod ∅ B) (by simp [mem_prod_iff])

@[simp] theorem prod_empty_right (A : ZFASet.{u} U) : prod A ∅ = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_prod A ∅) (by simp [mem_prod_iff])

@[simp, grind =] theorem ofPure_prod (A B : ZFSet.{u}) :
    ofPure (U := U) (ZFSet.prod A B) = prod (ofPure A) (ofPure B) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_prod _ _) fun z ↦ ?_
  rw [mem_ofPure_iff, mem_prod_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
    exact ⟨ofPure a, ofPure_mem_ofPure_iff.mpr ha, ofPure b, ofPure_mem_ofPure_iff.mpr hb,
      ofPure_pair a b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := mem_ofPure_iff.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_ofPure_iff.mp hb
    exact ⟨ZFSet.pair a' b', ZFSet.mem_prod.mpr ⟨a', ha', b', hb', rfl⟩, (ofPure_pair a' b').symm⟩

/-- Cartesian product of two pure sets is pure. -/
theorem IsPure.prod {A B : ZFASet.{u} U} (hA : A.IsPure) (hB : B.IsPure) :
    (prod A B).IsPure := ((hA.union hB).powerset.powerset).sep _

end Constructors

/-! ### 6. Internal ZFA functions, injections, bijections, and pure-set bridges -/

section Functions

variable {U : Type u}

/-- Internal ZFA partial function: a ZFA set consisting of Kuratowski ordered pairs that is
single-valued. -/
def IsZFAPartialFunc (f : ZFASet.{u} U) : Prop :=
  f.IsSet ∧ (∀ p ∈ f, ∃ a b, p = pair a b) ∧
    ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂

theorem isZFAPartialFunc_def (f : ZFASet.{u} U) :
    IsZFAPartialFunc f =
      (f.IsSet ∧ (∀ p ∈ f, ∃ a b, p = pair a b) ∧
        ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂) := by rfl
@[grind =] theorem isZFAPartialFunc_iff {f : ZFASet.{u} U} :
    IsZFAPartialFunc f ↔
      f.IsSet ∧ (∀ p ∈ f, ∃ a b, p = pair a b) ∧
        ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂ := Iff.rfl

/-- Every internal ZFA partial function is a set. -/
theorem IsZFAPartialFunc.isSet {f : ZFASet.{u} U} (hf : IsZFAPartialFunc f) : f.IsSet := hf.1

/-- Domain `{a | ∃ b, pair a b ∈ f}` of a ZFA relation `f`. -/
def zfaDom (f : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (sUnion (sUnion f)) fun a ↦ ∃ b, pair a b ∈ f

theorem zfaDom_def (f : ZFASet.{u} U) :
    zfaDom f = sep (sUnion (sUnion f)) fun a ↦ ∃ b, pair a b ∈ f := by rfl
@[simp] theorem isSet_zfaDom (f : ZFASet.{u} U) : (zfaDom f).IsSet := isSet_sep _ _

@[grind =] theorem mem_zfaDom_iff {f a : ZFASet.{u} U} :
    a ∈ zfaDom f ↔ ∃ b, pair a b ∈ f := by
  rw [zfaDom_def, mem_sep_iff, and_iff_right_iff_imp]
  rintro ⟨b, hab⟩
  exact mem_sUnion_iff.mpr ⟨{a},
    mem_sUnion_iff.mpr ⟨pair a b, hab, mem_pair_iff.mpr (Or.inl rfl)⟩,
    mem_singleton_iff.mpr rfl⟩

/-- Range `{b | ∃ a, pair a b ∈ f}` of a ZFA relation `f`. -/
def zfaRan (f : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (sUnion (sUnion f)) fun b ↦ ∃ a, pair a b ∈ f

theorem zfaRan_def (f : ZFASet.{u} U) :
    zfaRan f = sep (sUnion (sUnion f)) fun b ↦ ∃ a, pair a b ∈ f := by rfl
@[simp] theorem isSet_zfaRan (f : ZFASet.{u} U) : (zfaRan f).IsSet := isSet_sep _ _

@[grind =] theorem mem_zfaRan_iff {f b : ZFASet.{u} U} :
    b ∈ zfaRan f ↔ ∃ a, pair a b ∈ f := by
  rw [zfaRan_def, mem_sep_iff, and_iff_right_iff_imp]
  rintro ⟨a, hab⟩
  exact mem_sUnion_iff.mpr ⟨{a, b},
    mem_sUnion_iff.mpr ⟨pair a b, hab, mem_pair_iff.mpr (Or.inr rfl)⟩,
    mem_upair_iff.mpr (Or.inr rfl)⟩

/-- Value `f(a)` of a single-valued ZFA graph `f` at `a`, defaulting to `∅` outside `zfaDom f`. -/
noncomputable def zfaApp (f a : ZFASet.{u} U) : ZFASet.{u} U := by
  classical exact if h : ∃ b, pair a b ∈ f then Classical.choose h else ∅

theorem zfaApp_def (f a : ZFASet.{u} U) :
    zfaApp f a = (by classical exact if h : ∃ b, pair a b ∈ f then Classical.choose h else ∅) := by
  rfl

/-- Evaluation of a single-valued ZFA graph `f` on `pair a b ∈ f` recovers `b`. -/
theorem zfaApp_eq_of_pair_mem {f a b : ZFASet.{u} U} (hf : IsZFAPartialFunc f)
    (hab : pair a b ∈ f) : zfaApp f a = b := by
  classical
  have hex : ∃ y, pair a y ∈ f := ⟨b, hab⟩
  simp only [zfaApp, hex, ↓reduceDIte]
  exact hf.2.2 a _ b (Classical.choose_spec hex) hab

/-- For `a ∈ zfaDom f`, the ordered pair `pair a (zfaApp f a)` belongs to `f`. -/
theorem pair_zfaApp_mem {f a : ZFASet.{u} U} (ha : a ∈ zfaDom f) :
    pair a (zfaApp f a) ∈ f := by
  classical
  have hex : ∃ y, pair a y ∈ f := mem_zfaDom_iff.mp ha
  simp only [zfaApp, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Outside `zfaDom f`, `zfaApp f a` defaults to `∅`. -/
theorem zfaApp_eq_empty_of_notMem_zfaDom {f a : ZFASet.{u} U} (ha : a ∉ zfaDom f) :
    zfaApp f a = ∅ := by
  classical
  have hne : ¬ ∃ y, pair a y ∈ f := fun hex ↦ ha (mem_zfaDom_iff.mpr hex)
  simp [zfaApp, hne]

/-- For `a ∈ zfaDom f`, `zfaApp f a` belongs to `zfaRan f`. -/
theorem zfaApp_mem_zfaRan {f a : ZFASet.{u} U} (ha : a ∈ zfaDom f) :
    zfaApp f a ∈ zfaRan f := mem_zfaRan_iff.mpr ⟨a, pair_zfaApp_mem ha⟩

/-- Internal ZFA total function `f : A → B`, represented as a ZFA set of ordered pairs in
`prod A B` assigning a unique value in `B` to each `a ∈ A`. -/
def IsZFAFunc (A B f : ZFASet.{u} U) : Prop :=
  f.IsSet ∧ (∀ p ∈ f, p ∈ prod A B) ∧ ∀ a ∈ A, ∃! b, pair a b ∈ f

theorem isZFAFunc_def (A B f : ZFASet.{u} U) :
    IsZFAFunc A B f =
      (f.IsSet ∧ (∀ p ∈ f, p ∈ prod A B) ∧ ∀ a ∈ A, ∃! b, pair a b ∈ f) := by rfl
@[grind =] theorem isZFAFunc_iff {A B f : ZFASet.{u} U} :
    IsZFAFunc A B f ↔ f.IsSet ∧ (∀ p ∈ f, p ∈ prod A B) ∧ ∀ a ∈ A, ∃! b, pair a b ∈ f := Iff.rfl

/-- Every internal ZFA function is a set. -/
theorem IsZFAFunc.isSet {A B f : ZFASet.{u} U} (hf : IsZFAFunc A B f) : f.IsSet := hf.1

/-- Every internal ZFA total function is an internal ZFA partial function. -/
theorem IsZFAFunc.isZFAPartialFunc {A B f : ZFASet.{u} U} (hf : IsZFAFunc A B f) :
    IsZFAPartialFunc f :=
  ⟨hf.1,
    fun _ hp ↦ let ⟨a, _, b, _, hpeq⟩ := mem_prod_iff.mp (hf.2.1 _ hp); ⟨a, b, hpeq⟩,
    fun a _ _ h₁ h₂ ↦ (hf.2.2 a (pair_mem_prod_iff.mp (hf.2.1 _ h₁)).1).unique h₁ h₂⟩

theorem IsZFAFunc.mem_zfaDom_iff {A B f a : ZFASet.{u} U} (hf : IsZFAFunc A B f) :
    a ∈ zfaDom f ↔ a ∈ A := by
  rw [ZFASet.mem_zfaDom_iff]
  exact ⟨fun ⟨_, hab⟩ ↦ (pair_mem_prod_iff.mp (hf.2.1 _ hab)).1,
    fun ha ↦ let ⟨b, hab, _⟩ := hf.2.2 a ha; ⟨b, hab⟩⟩

/-- When `A` is a set, the domain of an internal ZFA function `f : A → B` equals `A`. -/
theorem IsZFAFunc.zfaDom_eq {A B f : ZFASet.{u} U} (hf : IsZFAFunc A B f) (hA : A.IsSet) :
    zfaDom f = A := ext_of_isSet (isSet_zfaDom f) hA fun _ ↦ hf.mem_zfaDom_iff

/-- For `a ∈ A`, `pair a (zfaApp f a)` belongs to `f`. -/
theorem IsZFAFunc.pair_zfaApp_mem {A B f a : ZFASet.{u} U} (hf : IsZFAFunc A B f) (ha : a ∈ A) :
    pair a (zfaApp f a) ∈ f := ZFASet.pair_zfaApp_mem (hf.mem_zfaDom_iff.mpr ha)

/-- Applying an internal ZFA function `f : A → B` to `a ∈ A` lands in `B`. -/
theorem IsZFAFunc.zfaApp_mem {A B f a : ZFASet.{u} U} (hf : IsZFAFunc A B f) (ha : a ∈ A) :
    zfaApp f a ∈ B := (pair_mem_prod_iff.mp (hf.2.1 _ (hf.pair_zfaApp_mem ha))).2

theorem IsZFAFunc.pair_mem_iff {A B f a b : ZFASet.{u} U} (hf : IsZFAFunc A B f) (ha : a ∈ A) :
    pair a b ∈ f ↔ zfaApp f a = b :=
  ⟨zfaApp_eq_of_pair_mem hf.isZFAPartialFunc, fun h ↦ h ▸ hf.pair_zfaApp_mem ha⟩

/-- Internal ZFA injection `f : A ↪ B`: a ZFA function whose graph is left-cancellative on `A`. -/
def IsZFAInjection (A B f : ZFASet.{u} U) : Prop :=
  IsZFAFunc A B f ∧ ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂

theorem isZFAInjection_def (A B f : ZFASet.{u} U) :
    IsZFAInjection A B f =
      (IsZFAFunc A B f ∧
        ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) := by rfl
@[grind =] theorem isZFAInjection_iff {A B f : ZFASet.{u} U} :
    IsZFAInjection A B f ↔
      IsZFAFunc A B f ∧ ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂ := Iff.rfl

/-- Every internal ZFA injection is an internal ZFA function. -/
theorem IsZFAInjection.isZFAFunc {A B f : ZFASet.{u} U} (hf : IsZFAInjection A B f) :
    IsZFAFunc A B f := hf.1

/-- An internal ZFA injection `f : A ↪ B` is injective under `zfaApp` on `A`. -/
theorem IsZFAInjection.zfaApp_inj_iff {A B f a₁ a₂ : ZFASet.{u} U} (hf : IsZFAInjection A B f)
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) : zfaApp f a₁ = zfaApp f a₂ ↔ a₁ = a₂ :=
  ⟨fun hEq ↦ hf.2 a₁ ha₁ a₂ ha₂ (zfaApp f a₁)
      (hf.1.pair_zfaApp_mem ha₁) (hEq ▸ hf.1.pair_zfaApp_mem ha₂),
    fun h ↦ h ▸ rfl⟩

/-- The empty graph `∅` is an internal ZFA injection from `∅` into any `B`. -/
theorem isZFAInjection_empty (B : ZFASet.{u} U) : IsZFAInjection (∅ : ZFASet.{u} U) B ∅ :=
  ⟨⟨isSet_empty, fun _ hp ↦ (notMem_empty _ hp).elim, fun _ ha ↦ (notMem_empty _ ha).elim⟩,
    fun _ ha ↦ (notMem_empty _ ha).elim⟩

/-- No ZFA element `f` is an internal ZFA injection from `{x}` into `∅`. -/
theorem not_isZFAInjection_singleton_empty (x f : ZFASet.{u} U) :
    ¬ IsZFAInjection ({x} : ZFASet.{u} U) ∅ f := fun ⟨hf, _⟩ ↦
  let ⟨b, hp, _⟩ := hf.2.2 x (mem_singleton_iff.mpr rfl)
  notMem_empty b (pair_mem_prod_iff.mp (hf.2.1 _ hp)).2

/-- Internal ZFA bijection `f : A ≃ B`: an internal ZFA injection that is surjective onto `B`. -/
def IsZFABijection (A B f : ZFASet.{u} U) : Prop :=
  IsZFAInjection A B f ∧ ∀ b ∈ B, ∃ a ∈ A, pair a b ∈ f

theorem isZFABijection_def (A B f : ZFASet.{u} U) :
    IsZFABijection A B f = (IsZFAInjection A B f ∧ ∀ b ∈ B, ∃ a ∈ A, pair a b ∈ f) := by rfl
@[grind =] theorem isZFABijection_iff {A B f : ZFASet.{u} U} :
    IsZFABijection A B f ↔ IsZFAInjection A B f ∧ ∀ b ∈ B, ∃ a ∈ A, pair a b ∈ f := Iff.rfl

/-- Every internal ZFA bijection is an internal ZFA injection. -/
theorem IsZFABijection.isZFAInjection {A B f : ZFASet.{u} U} (hf : IsZFABijection A B f) :
    IsZFAInjection A B f := hf.1

/-- Every internal ZFA bijection is an internal ZFA function. -/
theorem IsZFABijection.isZFAFunc {A B f : ZFASet.{u} U} (hf : IsZFABijection A B f) :
    IsZFAFunc A B f := hf.1.1

/-- The empty graph `∅` is an internal ZFA bijection from `∅` onto `∅`. -/
theorem isZFABijection_empty : IsZFABijection (∅ : ZFASet.{u} U) ∅ ∅ :=
  ⟨isZFAInjection_empty ∅, fun _ hb ↦ (notMem_empty _ hb).elim⟩

/-- No ZFA element `f` is an internal ZFA bijection from `∅` onto `{x}`. -/
theorem not_isZFABijection_empty_singleton (x f : ZFASet.{u} U) :
    ¬ IsZFABijection (∅ : ZFASet.{u} U) {x} f := fun ⟨_, hsurj⟩ ↦
  let ⟨a, ha, _⟩ := hsurj x (mem_singleton_iff.mpr rfl)
  notMem_empty a ha

/-! #### Pure-set bridges for internal functions, injections, and bijections -/

/-- `ofPure` reflects and preserves internal function graphs (`IsZFAFunc` ↔ `ZFSet.IsFunc`). -/
@[simp, grind =] theorem isZFAFunc_ofPure_iff {A B f : ZFSet.{u}} :
    IsZFAFunc (ofPure (U := U) A) (ofPure B) (ofPure f) ↔ ZFSet.IsFunc A B f := by
  refine ⟨fun ⟨_, hsub, huniq⟩ ↦ ⟨fun q hqf ↦ ?_, fun z hzA ↦ ?_⟩,
    fun ⟨hsub, huniq⟩ ↦ ⟨isSet_ofPure f, fun p hpf ↦ ?_, fun a haA ↦ ?_⟩⟩
  · have hmem := hsub (ofPure q) (ofPure_mem_ofPure_iff.mpr hqf)
    rwa [← ofPure_prod, ofPure_mem_ofPure_iff] at hmem
  · obtain ⟨b, hb_mem, hb_uniq⟩ := huniq (ofPure z) (ofPure_mem_ofPure_iff.mpr hzA)
    have hbB : b ∈ ofPure (U := U) B := (pair_mem_prod_iff.mp (hsub _ hb_mem)).2
    obtain ⟨w, _, rfl⟩ := mem_ofPure_iff.mp hbB
    refine ⟨w, ?_, fun w' hw' ↦ ?_⟩
    · dsimp only
      rwa [← ofPure_pair, ofPure_mem_ofPure_iff] at hb_mem
    · dsimp only at hw'
      have hw'_mem : pair (ofPure (U := U) z) (ofPure w') ∈ ofPure f := by
        rw [← ofPure_pair, ofPure_mem_ofPure_iff]; exact hw'
      exact ofPure_injective (hb_uniq (ofPure w') hw'_mem)
  · obtain ⟨q, hqf, rfl⟩ := mem_ofPure_iff.mp hpf
    rw [← ofPure_prod]; exact ofPure_mem_ofPure_iff.mpr (hsub hqf)
  · obtain ⟨z, hzA, rfl⟩ := mem_ofPure_iff.mp haA
    obtain ⟨w, hw_mem, hw_uniq⟩ := huniq z hzA
    refine ⟨ofPure w, ?_, fun b' hb' ↦ ?_⟩
    · dsimp only
      rw [← ofPure_pair, ofPure_mem_ofPure_iff]; exact hw_mem
    · dsimp only at hb'
      obtain ⟨q, hqf, hEq⟩ := mem_ofPure_iff.mp hb'
      obtain ⟨z', _, w', _, rfl⟩ := ZFSet.mem_prod.mp (hsub hqf)
      rw [ofPure_pair] at hEq
      obtain ⟨hzEq, rfl⟩ := pair_injective hEq
      cases ofPure_injective hzEq
      exact congrArg ofPure (hw_uniq w' hqf)

/-- `ofPure` reflects and preserves internal injections
(`IsZFAInjection` ↔ `ZFSet.IsZFInjection`). -/
@[simp, grind =] theorem isZFAInjection_ofPure_iff {A B f : ZFSet.{u}} :
    IsZFAInjection (ofPure (U := U) A) (ofPure B) (ofPure f) ↔ ZFSet.IsZFInjection A B f := by
  rw [isZFAInjection_iff, ZFSet.isZFInjection_iff, isZFAFunc_ofPure_iff]
  refine and_congr_right fun hfunc ↦ ⟨fun hinj z₁ hz₁ z₂ hz₂ w hp₁ hp₂ ↦ ?_,
    fun hinj a₁ ha₁ a₂ ha₂ b hp₁ hp₂ ↦ ?_⟩
  · refine ofPure_injective (hinj (ofPure z₁) (ofPure_mem_ofPure_iff.mpr hz₁)
      (ofPure z₂) (ofPure_mem_ofPure_iff.mpr hz₂) (ofPure w) ?_ ?_)
    · rwa [← ofPure_pair, ofPure_mem_ofPure_iff]
    · rwa [← ofPure_pair, ofPure_mem_ofPure_iff]
  · obtain ⟨z₁, hz₁, rfl⟩ := mem_ofPure_iff.mp ha₁
    obtain ⟨z₂, hz₂, rfl⟩ := mem_ofPure_iff.mp ha₂
    obtain ⟨q₁, hq₁, hEq₁⟩ := mem_ofPure_iff.mp hp₁
    obtain ⟨z₁', _, w, _, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hq₁)
    rw [ofPure_pair] at hEq₁
    obtain ⟨hzEq₁, rfl⟩ := pair_injective hEq₁
    cases ofPure_injective hzEq₁
    have hq₂ : ZFSet.pair z₂ w ∈ f := by rwa [← ofPure_pair, ofPure_mem_ofPure_iff] at hp₂
    exact congrArg ofPure (hinj z₁ hz₁ z₂ hz₂ w hq₁ hq₂)

/-- `ofPure` reflects and preserves internal bijections
(`IsZFABijection` ↔ `ZFSet.IsZFBijection`). -/
@[simp, grind =] theorem isZFABijection_ofPure_iff {A B f : ZFSet.{u}} :
    IsZFABijection (ofPure (U := U) A) (ofPure B) (ofPure f) ↔ ZFSet.IsZFBijection A B f := by
  rw [isZFABijection_iff, ZFSet.isZFBijection_iff, ← and_assoc, ← ZFSet.isZFInjection_iff,
    isZFAInjection_ofPure_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsurj w hwB ↦ ?_, fun hsurj b hbB ↦ ?_⟩
  · obtain ⟨a, haA, hp⟩ := hsurj (ofPure w) (ofPure_mem_ofPure_iff.mpr hwB)
    obtain ⟨z, hzA, rfl⟩ := mem_ofPure_iff.mp haA
    rw [← ofPure_pair, ofPure_mem_ofPure_iff] at hp
    exact ⟨z, hzA, hp⟩
  · obtain ⟨w, hwB, rfl⟩ := mem_ofPure_iff.mp hbB
    obtain ⟨z, hzA, hp⟩ := hsurj w hwB
    refine ⟨ofPure z, ofPure_mem_ofPure_iff.mpr hzA, ?_⟩
    rwa [← ofPure_pair, ofPure_mem_ofPure_iff]

end Functions

end ZFASet

end PaperLib.SetTheory
