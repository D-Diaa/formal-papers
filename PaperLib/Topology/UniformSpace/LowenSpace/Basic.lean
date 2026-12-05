module

public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval

/-!
# Stratified Lowen Fuzzy Topological Spaces, Fuzzy Opens, and Fuzzy Closeds

This module develops the foundational lattice-theoretic infrastructure of `[0, 1]`-valued stratified
Lowen fuzzy topological spaces (`PaperLib.Topology.LowenSpace`) over `unitInterval`, including the
complete lattice of Lowen topologies on a type ordered by inclusion of fuzzy-open collections, the
join-of-finite-meets normal form for generated Lowen topologies, bundled fuzzy open and fuzzy closed
sets (`PaperLib.Topology.FuzzyOpens` and `PaperLib.Topology.FuzzyCloseds`), and order-reversing
`[0, 1]`-complementation (`PaperLib.Topology.FuzzyOpens.complOrderIso`).

## Main definitions

- `PaperLib.Topology.LowenSpace`, `PaperLib.Topology.LowenSpace.generateFrom`: stratified
  `[0, 1]`-valued Lowen fuzzy topologies and generation from a subbase.
- `PaperLib.Topology.FuzzyOpens`, `PaperLib.Topology.LowenSpace.IsFuzzyClosed`,
  `PaperLib.Topology.FuzzyCloseds`, `PaperLib.Topology.FuzzyOpens.complOrderIso`: bundled fuzzy open
  sets, fuzzy closed predicate and bundled fuzzy closed sets, and order-reversing
  `[0, 1]`-complementation.

## Main results

- `PaperLib.Topology.LowenSpace.instCompleteLattice`,
  `PaperLib.Topology.LowenSpace.mem_generateFrom_iff`: complete lattice structure on Lowen
  topologies and the join-of-finite-meets generation formula.
- `PaperLib.Topology.FuzzyOpens.instCompleteLattice`, `PaperLib.Topology.FuzzyOpens.instFrame`,
  `PaperLib.Topology.FuzzyCloseds.instCompleteLattice`: pointwise complete lattice and `Order.Frame`
  structures on fuzzy opens and dual complete lattice on fuzzy closeds.

## References

- R. Lowen, *Fuzzy topological spaces and fuzzy compactness*, J. Math. Anal. Appl. 56 (1976),
  621--633, DOI `10.1016/0022-247x(76)90029-9`.
- R. Lowen, *Approach Spaces*, Oxford Mathematical Monographs, Clarendon Press, Oxford, 1997,
  DOI `10.1093/oso/9780198500308.001.0001`.
- D. Hofmann, G. J. Seal, and W. Tholen, *Monoidal Topology*, Encyclopedia of Mathematics and its
  Applications 153, Cambridge University Press, 2014, DOI `10.1017/cbo9781107517288`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer, Berlin, 1980, DOI `10.1007/978-3-642-67678-9`.
-/

public section

namespace PaperLib.Topology

universe u v w

/-! ### Core Lowen fuzzy topological spaces and complete lattice of topologies -/

/-- A stratified `[0, 1]`-valued Lowen fuzzy topological space on a type `X`: a family of fuzzy
subsets `X → unitInterval` containing all constant functions and closed under binary infima and
arbitrary suprema. -/
@[ext]
class LowenSpace (X : Type u) where
  /-- The collection of fuzzy open sets `u : X → unitInterval`. -/
  opens : Set (X → unitInterval)
  /-- Stratification: every constant map `X → unitInterval` is fuzzy open. -/
  const_mem_opens : ∀ a : unitInterval, Function.const X a ∈ opens
  /-- Binary infimum closure of fuzzy open sets. -/
  inf_mem_opens :
    ∀ {u v : X → unitInterval}, u ∈ opens → v ∈ opens → u ⊓ v ∈ opens
  /-- Arbitrary supremum closure of fuzzy open sets. -/
  sSup_mem_opens :
    ∀ {S : Set (X → unitInterval)}, (∀ u ∈ S, u ∈ opens) → sSup S ∈ opens

namespace LowenSpace

/-- Predicate asserting that a fuzzy subset `u : X → unitInterval` is fuzzy open. -/
@[expose] def IsFuzzyOpen {X : Type u} [τ : LowenSpace X] (u : X → unitInterval) : Prop :=
  u ∈ τ.opens

/-- Stratification: every constant map `X → unitInterval` is fuzzy open. -/
@[simp] lemma isFuzzyOpen_const {X : Type u} [τ : LowenSpace X] (a : unitInterval) :
    IsFuzzyOpen (Function.const X a) :=
  τ.const_mem_opens a

/-- Binary infimum closure of fuzzy open sets. -/
lemma isFuzzyOpen_inf {X : Type u} [τ : LowenSpace X] {u v : X → unitInterval}
    (hu : IsFuzzyOpen u) (hv : IsFuzzyOpen v) : IsFuzzyOpen (u ⊓ v) :=
  τ.inf_mem_opens hu hv

/-- Arbitrary supremum closure of fuzzy open sets. -/
lemma isFuzzyOpen_sSup {X : Type u} [τ : LowenSpace X] {S : Set (X → unitInterval)}
    (hS : ∀ u ∈ S, IsFuzzyOpen u) : IsFuzzyOpen (sSup S) :=
  τ.sSup_mem_opens hS

section Closure

variable {X : Type u} [τ : LowenSpace X]

@[simp] lemma isFuzzyOpen_const_fun (a : unitInterval) : IsFuzzyOpen (fun _ : X ↦ a) :=
  isFuzzyOpen_const a

@[simp] lemma isFuzzyOpen_zero : IsFuzzyOpen (0 : X → unitInterval) := isFuzzyOpen_const 0

@[simp] lemma isFuzzyOpen_one : IsFuzzyOpen (1 : X → unitInterval) := isFuzzyOpen_const 1

@[simp] lemma isFuzzyOpen_bot : IsFuzzyOpen (⊥ : X → unitInterval) := isFuzzyOpen_const ⊥

@[simp] lemma isFuzzyOpen_top : IsFuzzyOpen (⊤ : X → unitInterval) := isFuzzyOpen_const ⊤

/-- Binary infimum of fuzzy open functions is fuzzy open. -/
lemma IsFuzzyOpen.inf {u v : X → unitInterval} (hu : IsFuzzyOpen u) (hv : IsFuzzyOpen v) :
    IsFuzzyOpen (u ⊓ v) := isFuzzyOpen_inf hu hv

/-- Binary supremum of fuzzy open functions is fuzzy open. -/
lemma IsFuzzyOpen.sup {u v : X → unitInterval} (hu : IsFuzzyOpen u) (hv : IsFuzzyOpen v) :
    IsFuzzyOpen (u ⊔ v) := by
  rw [← sSup_pair]
  refine isFuzzyOpen_sSup fun w hw ↦ ?_
  rcases hw with rfl | rfl
  · exact hu
  · exact hv

/-- Indexed supremum of fuzzy open functions over any sort is fuzzy open. -/
lemma isFuzzyOpen_iSup {ι : Sort*} {f : ι → X → unitInterval}
    (hf : ∀ i, IsFuzzyOpen (f i)) : IsFuzzyOpen (⨆ i, f i) := by
  rw [iSup]
  exact isFuzzyOpen_sSup (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Bounded indexed supremum of fuzzy open functions is fuzzy open. -/
lemma isFuzzyOpen_biSup {ι : Sort*} {p : ι → Prop} {f : ∀ i, p i → X → unitInterval}
    (hf : ∀ i (hi : p i), IsFuzzyOpen (f i hi)) : IsFuzzyOpen (⨆ (i) (hi : p i), f i hi) :=
  isFuzzyOpen_iSup fun i ↦ isFuzzyOpen_iSup (hf i)

/-- Finite infimum (`Finset.inf`) of fuzzy open functions is fuzzy open. -/
lemma isFuzzyOpen_finset_inf {ι : Type*} (s : Finset ι) {f : ι → X → unitInterval}
    (hf : ∀ i ∈ s, IsFuzzyOpen (f i)) : IsFuzzyOpen (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact (hf a (Finset.mem_insert_self a s)).inf
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite supremum (`Finset.sup`) of fuzzy open functions is fuzzy open. -/
lemma isFuzzyOpen_finset_sup {ι : Type*} (s : Finset ι) {f : ι → X → unitInterval}
    (hf : ∀ i ∈ s, IsFuzzyOpen (f i)) : IsFuzzyOpen (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On a subsingleton carrier, every fuzzy subset is constant and hence fuzzy open. -/
lemma isFuzzyOpen_of_subsingleton [Subsingleton X] (u : X → unitInterval) : IsFuzzyOpen u := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Subsingleton.elim (0 : X → unitInterval) u ▸ isFuzzyOpen_zero
  · obtain ⟨x₀⟩ := hX
    have hu : u = Function.const X (u x₀) := funext fun x ↦ congrArg u (Subsingleton.elim x x₀)
    exact hu ▸ isFuzzyOpen_const (u x₀)

end Closure

section Lattice

variable {X : Type u}

/-- `LowenSpace X` embeds into `Set (X → unitInterval)` via its collection of fuzzy open sets. -/
instance instSetLike : SetLike (LowenSpace X) (X → unitInterval) where
  coe τ := τ.opens
  coe_injective _ _ h := LowenSpace.ext h

lemma mem_iff_isFuzzyOpen {τ : LowenSpace X} {u : X → unitInterval} :
    u ∈ τ ↔ @IsFuzzyOpen X τ u := Iff.rfl

/-- Pointwise intersection of a set of Lowen fuzzy topologies on `X`. -/
@[instance_reducible]
instance instInfSet : InfSet (LowenSpace X) where
  sInf S :=
    { opens := {u | ∀ τ ∈ S, u ∈ τ}
      const_mem_opens := fun a τ _ ↦ τ.isFuzzyOpen_const a
      inf_mem_opens := fun hu hv τ hτ ↦ τ.isFuzzyOpen_inf (hu τ hτ) (hv τ hτ)
      sSup_mem_opens := fun hT τ hτ ↦ τ.isFuzzyOpen_sSup fun u hu ↦ hT u hu τ hτ }

lemma sInf_def (S : Set (LowenSpace X)) :
    sInf S =
      { opens := {u | ∀ τ ∈ S, u ∈ τ}
        const_mem_opens := fun a τ _ ↦ τ.isFuzzyOpen_const a
        inf_mem_opens := fun hu hv τ hτ ↦ τ.isFuzzyOpen_inf (hu τ hτ) (hv τ hτ)
        sSup_mem_opens := fun hT τ hτ ↦ τ.isFuzzyOpen_sSup fun u hu ↦ hT u hu τ hτ } := rfl

@[simp, grind =] lemma mem_sInf {S : Set (LowenSpace X)} {u : X → unitInterval} :
    u ∈ sInf S ↔ ∀ τ ∈ S, u ∈ τ := Iff.rfl

/-- The coarsest stratified Lowen fuzzy topology on `X` containing a subbasis `g`. -/
@[expose, instance_reducible]
def generateFrom (g : Set (X → unitInterval)) : LowenSpace X :=
  sInf {τ : LowenSpace X | g ⊆ (τ : Set (X → unitInterval))}

lemma generateFrom_def (g : Set (X → unitInterval)) :
    generateFrom g = sInf {τ : LowenSpace X | g ⊆ (τ : Set (X → unitInterval))} := rfl

@[simp] lemma subset_generateFrom (g : Set (X → unitInterval)) :
    g ⊆ (generateFrom g : Set (X → unitInterval)) := fun _ hu _ hτ ↦ hτ hu

lemma mem_generateFrom_of_mem {g : Set (X → unitInterval)} {u : X → unitInterval} (hu : u ∈ g) :
    u ∈ generateFrom g := subset_generateFrom g hu

/-- Complete lattice structure on `LowenSpace X` ordered by inclusion of fuzzy open collections
(`τ₁ ≤ τ₂` iff every `τ₁`-open fuzzy set is `τ₂`-open). -/
instance instCompleteLattice : CompleteLattice (LowenSpace X) where
  __ := PartialOrder.ofSetLike (LowenSpace X)
  top :=
    { opens := Set.univ
      const_mem_opens := fun _ ↦ trivial
      inf_mem_opens := fun _ _ ↦ trivial
      sSup_mem_opens := fun _ ↦ trivial }
  le_top _ _ _ := trivial
  bot := generateFrom ∅
  bot_le τ _ hu := hu τ (Set.empty_subset _)
  inf τ₁ τ₂ :=
    { opens := {u | u ∈ τ₁ ∧ u ∈ τ₂}
      const_mem_opens := fun a ↦ ⟨τ₁.isFuzzyOpen_const a, τ₂.isFuzzyOpen_const a⟩
      inf_mem_opens := fun hu hv ↦
        ⟨τ₁.isFuzzyOpen_inf hu.1 hv.1, τ₂.isFuzzyOpen_inf hu.2 hv.2⟩
      sSup_mem_opens := fun hS ↦
        ⟨τ₁.isFuzzyOpen_sSup fun u hu ↦ (hS u hu).1, τ₂.isFuzzyOpen_sSup fun u hu ↦ (hS u hu).2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hu := ⟨h₁ hu, h₂ hu⟩
  sup τ₁ τ₂ := generateFrom ((τ₁ : Set (X → unitInterval)) ∪ τ₂)
  le_sup_left _ _ _ hu := subset_generateFrom _ (Or.inl hu)
  le_sup_right _ _ _ hu := subset_generateFrom _ (Or.inr hu)
  sup_le _ _ τ h₁ h₂ _ hu := hu τ (Set.union_subset h₁ h₂)
  sSup S := generateFrom (⋃ τ ∈ S, (τ : Set (X → unitInterval)))
  isLUB_sSup _ :=
    ⟨fun _ hτ _ hu ↦ subset_generateFrom _ (Set.mem_biUnion hτ hu),
      fun _ hτ _ hu ↦ hu _ (Set.iUnion₂_subset hτ)⟩
  isGLB_sInf _ := ⟨fun τ hτ _ hu ↦ hu τ hτ, fun _ hτ _ hu _ hτ' ↦ hτ hτ' hu⟩

@[grind =] lemma le_iff {τ₁ τ₂ : LowenSpace X} :
    τ₁ ≤ τ₂ ↔ ∀ u, @IsFuzzyOpen X τ₁ u → @IsFuzzyOpen X τ₂ u := Iff.rfl

lemma bot_def : (⊥ : LowenSpace X) = generateFrom ∅ := rfl

lemma top_def :
    (⊤ : LowenSpace X) =
      { opens := Set.univ
        const_mem_opens := fun _ ↦ trivial
        inf_mem_opens := fun _ _ ↦ trivial
        sSup_mem_opens := fun _ ↦ trivial } := rfl

lemma sSup_def (S : Set (LowenSpace X)) :
    sSup S = generateFrom (⋃ τ ∈ S, (τ : Set (X → unitInterval))) := rfl

lemma sup_def (τ₁ τ₂ : LowenSpace X) :
    τ₁ ⊔ τ₂ = generateFrom ((τ₁ : Set (X → unitInterval)) ∪ τ₂) := rfl

@[simp] lemma mem_top (u : X → unitInterval) : u ∈ (⊤ : LowenSpace X) := trivial

@[simp, grind =] lemma mem_inf {τ₁ τ₂ : LowenSpace X} {u : X → unitInterval} :
    u ∈ τ₁ ⊓ τ₂ ↔ u ∈ τ₁ ∧ u ∈ τ₂ := Iff.rfl

@[simp, grind =] lemma generateFrom_le_iff {g : Set (X → unitInterval)} {τ : LowenSpace X} :
    generateFrom g ≤ τ ↔ g ⊆ (τ : Set (X → unitInterval)) :=
  ⟨fun h _ hu ↦ h (subset_generateFrom g hu), fun h _ hu ↦ hu τ h⟩

/-- Inclusion of an element of `S` into `sSup S` in `LowenSpace X`. -/
lemma le_sSup {S : Set (LowenSpace X)} {τ : LowenSpace X} (hτ : τ ∈ S) : τ ≤ sSup S :=
  _root_.le_sSup hτ

/-- Least-upper-bound characterization for `sSup` in `LowenSpace X`. -/
@[grind =] lemma sSup_le_iff {S : Set (LowenSpace X)} {τ : LowenSpace X} :
    sSup S ≤ τ ↔ ∀ τ' ∈ S, τ' ≤ τ := _root_.sSup_le_iff

/-- Membership in the indiscrete stratified Lowen topology `⊥` holds if and only if the fuzzy set
is constant. -/
@[simp, grind =]
lemma mem_bot {u : X → unitInterval} :
    u ∈ (⊥ : LowenSpace X) ↔ ∃ a : unitInterval, u = Function.const X a := by
  constructor
  · intro hu
    let τ₀ : LowenSpace X :=
      { opens := {w | ∃ a : unitInterval, w = Function.const X a}
        const_mem_opens := fun a ↦ ⟨a, rfl⟩
        inf_mem_opens := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊓ b, rfl⟩
        sSup_mem_opens := fun {S} hS ↦ by
          refine ⟨⨆ w : S, (hS w.1 w.2).choose, funext fun x ↦ ?_⟩
          change (⨆ w : S, w.1 x) = ⨆ w : S, (hS w.1 w.2).choose
          exact iSup_congr fun w ↦ congrFun (hS w.1 w.2).choose_spec x }
    exact hu τ₀ (Set.empty_subset _)
  · rintro ⟨a, rfl⟩
    exact (⊥ : LowenSpace X).isFuzzyOpen_const a

/-- Explicit join-of-finite-meets characterization of the Lowen fuzzy topology generated by `g`:
`u` belongs to `LowenSpace.generateFrom g` if and only if `u` is a `Type u`-indexed supremum of
infima of constants with finite meets from `g`. -/
theorem mem_generateFrom_iff {g : Set (X → unitInterval)} {u : X → unitInterval} :
    u ∈ generateFrom g ↔
      ∃ (J : Type u) (c : J → unitInterval) (F : J → Finset (X → unitInterval)),
        (∀ j, (↑(F j) : Set (X → unitInterval)) ⊆ g) ∧
          u = ⨆ j, Function.const X (c j) ⊓ (F j).inf id := by
  classical
  constructor
  · intro hu
    let τg : LowenSpace X :=
      { opens :=
          {w | ∃ (J : Type u) (c : J → unitInterval) (F : J → Finset (X → unitInterval)),
            (∀ j, (↑(F j) : Set (X → unitInterval)) ⊆ g) ∧
              w = ⨆ j, Function.const X (c j) ⊓ (F j).inf id}
        const_mem_opens := fun a ↦
          ⟨PUnit.{u + 1}, fun _ ↦ a, fun _ ↦ (∅ : Finset (X → unitInterval)),
            fun _ ↦ by simp, by simp⟩
        inf_mem_opens := by
          rintro w₁ w₂ ⟨J₁, c₁, F₁, hF₁, rfl⟩ ⟨J₂, c₂, F₂, hF₂, rfl⟩
          refine ⟨J₁ × J₂, fun p ↦ c₁ p.1 ⊓ c₂ p.2, fun p ↦ F₁ p.1 ∪ F₂ p.2, fun p ↦ ?_, ?_⟩
          · rw [Finset.coe_union]
            exact Set.union_subset (hF₁ p.1) (hF₂ p.2)
          · funext x
            simp only [Pi.inf_apply, _root_.iSup_apply, Function.const_apply, Finset.inf_union]
            rw [iSup_inf_iSup]
            exact iSup_congr fun p ↦
              inf_inf_inf_comm (c₁ p.1) ((F₁ p.1).inf id x) (c₂ p.2) ((F₂ p.2).inf id x)
        sSup_mem_opens := fun {S} hS ↦ by
          choose J c F hFg hw using fun w : S ↦ hS w.1 w.2
          refine ⟨Σ w : S, J w, fun p ↦ c p.1 p.2, fun p ↦ F p.1 p.2, fun p ↦ hFg p.1 p.2, ?_⟩
          funext x
          rw [_root_.sSup_apply, _root_.iSup_apply, iSup_sigma]
          exact iSup_congr fun w ↦ by rw [hw w, _root_.iSup_apply] }
    refine hu τg fun v hv ↦ ⟨PUnit.{u + 1}, fun _ ↦ ⊤, fun _ ↦ {v}, ?_, ?_⟩
    · intro _; simpa using hv
    · funext x; simp
  · rintro ⟨J, c, F, hFg, rfl⟩
    exact isFuzzyOpen_iSup (τ := generateFrom g) fun j ↦
      (generateFrom g).isFuzzyOpen_inf ((generateFrom g).isFuzzyOpen_const (c j))
        (isFuzzyOpen_finset_inf (τ := generateFrom g) (F j) fun v hv ↦
          mem_generateFrom_of_mem (hFg j hv))

end Lattice

end LowenSpace

/-! ### Bundled fuzzy opens and fuzzy closeds -/

/-- Bundled fuzzy open subsets `X → unitInterval` of a Lowen fuzzy topological space `X`. -/
structure FuzzyOpens (X : Type u) [LowenSpace X] where
  /-- The underlying membership function `X → unitInterval`. -/
  val : X → unitInterval
  /-- Proof that `val` is fuzzy open in `X`. -/
  isFuzzyOpen' : LowenSpace.IsFuzzyOpen val

namespace FuzzyOpens

variable {X : Type u} [LowenSpace X]

/-- Function coercion from `FuzzyOpens X` to `X → unitInterval`. -/
instance instDFunLike : DFunLike (FuzzyOpens X) X (fun _ ↦ unitInterval) where
  coe := FuzzyOpens.val
  coe_injective u v h := by cases u; cases v; congr

@[ext] lemma ext {u v : FuzzyOpens X} (h : ∀ x, u x = v x) : u = v := DFunLike.ext u v h

@[simp] lemma val_eq_coe (u : FuzzyOpens X) : u.val = ⇑u := rfl

@[simp] lemma coe_mk (u : X → unitInterval) (hu : LowenSpace.IsFuzzyOpen u) :
    ⇑(⟨u, hu⟩ : FuzzyOpens X) = u := rfl

@[simp] lemma isFuzzyOpen (u : FuzzyOpens X) : LowenSpace.IsFuzzyOpen ⇑u := u.isFuzzyOpen'

/-- Constant fuzzy open subset taking value `a` everywhere on `X`. -/
@[expose]
def const (a : unitInterval) : FuzzyOpens X :=
  ⟨Function.const X a, LowenSpace.isFuzzyOpen_const a⟩

lemma const_def (a : unitInterval) :
    (const a : FuzzyOpens X) = ⟨Function.const X a, LowenSpace.isFuzzyOpen_const a⟩ := rfl

@[simp, grind =] lemma coe_const (a : unitInterval) :
    ⇑(const a : FuzzyOpens X) = Function.const X a := rfl

@[grind =] lemma const_apply (a : unitInterval) (x : X) : (const a : FuzzyOpens X) x = a := rfl

/-- Pointwise partial order on `FuzzyOpens X`. -/
instance instPartialOrder : PartialOrder (FuzzyOpens X) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise supremum of a set of bundled fuzzy open sets. -/
noncomputable instance instSupSet : SupSet (FuzzyOpens X) where
  sSup S := ⟨⨆ u ∈ S, ⇑u, LowenSpace.isFuzzyOpen_biSup fun u _ ↦ u.isFuzzyOpen'⟩

/-- Interior-style infimum `sInf S = sSup {w | ∀ u ∈ S, w ≤ u}` on `FuzzyOpens X`. -/
noncomputable instance instInfSet : InfSet (FuzzyOpens X) where
  sInf S := sSup {w : FuzzyOpens X | ∀ u ∈ S, w ≤ u}

/-- Complete lattice structure on `FuzzyOpens X` with pointwise order, `⊥ = const 0`,
`⊤ = const 1`, pointwise binary operations, and pointwise arbitrary suprema. -/
noncomputable instance instCompleteLattice : CompleteLattice (FuzzyOpens X) where
  __ := instPartialOrder
  __ := instSupSet
  __ := instInfSet
  sup u v := ⟨⇑u ⊔ ⇑v, u.isFuzzyOpen'.sup v.isFuzzyOpen'⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf u v := ⟨⇑u ⊓ ⇑v, u.isFuzzyOpen'.inf v.isFuzzyOpen'⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  bot := const 0
  bot_le _ _ := bot_le
  top := const 1
  le_top _ _ := le_top
  isLUB_sSup S :=
    ⟨fun u hu x ↦ by
        change u x ≤ (⨆ v ∈ S, ⇑v) x; simp only [_root_.iSup_apply]
        exact le_iSup₂ (f := fun (v : FuzzyOpens X) (_ : v ∈ S) ↦ v x) u hu,
      fun w hw x ↦ by
        change (⨆ v ∈ S, ⇑v) x ≤ w x; simp only [_root_.iSup_apply]
        exact iSup₂_le fun u hu ↦ hw hu x⟩
  isGLB_sInf S :=
    ⟨fun u hu x ↦ by
        change (⨆ w ∈ {w' : FuzzyOpens X | ∀ v ∈ S, w' ≤ v}, ⇑w) x ≤ u x
        simp only [_root_.iSup_apply]; exact iSup₂_le fun w hw ↦ hw u hu x,
      fun w hw x ↦ by
        change w x ≤ (⨆ w' ∈ {v : FuzzyOpens X | ∀ u ∈ S, v ≤ u}, ⇑w') x
        simp only [_root_.iSup_apply]
        exact le_iSup₂ (f := fun (w' : FuzzyOpens X) (_ : ∀ u ∈ S, w' ≤ u) ↦ w' x) w hw⟩

@[grind =] lemma le_def {u v : FuzzyOpens X} : u ≤ v ↔ ∀ x, u x ≤ v x := Iff.rfl

lemma sInf_def (S : Set (FuzzyOpens X)) :
    sInf S = sSup {w : FuzzyOpens X | ∀ u ∈ S, w ≤ u} := rfl

@[simp, grind =] lemma coe_bot : ⇑(⊥ : FuzzyOpens X) = 0 := rfl

@[simp, grind =] lemma coe_top : ⇑(⊤ : FuzzyOpens X) = 1 := rfl

@[simp, grind =] lemma coe_sup (u v : FuzzyOpens X) : ⇑(u ⊔ v) = ⇑u ⊔ ⇑v := rfl

@[simp, grind =] lemma coe_inf (u v : FuzzyOpens X) : ⇑(u ⊓ v) = ⇑u ⊓ ⇑v := rfl

@[simp, grind =] lemma coe_sSup (S : Set (FuzzyOpens X)) : ⇑(sSup S) = ⨆ u ∈ S, ⇑u := rfl

@[grind =] lemma sSup_apply (S : Set (FuzzyOpens X)) (x : X) : (sSup S) x = ⨆ u ∈ S, u x := by
  simp only [coe_sSup, _root_.iSup_apply]

@[simp, grind =] lemma coe_iSup {ι : Sort*} (f : ι → FuzzyOpens X) : ⇑(⨆ i, f i) = ⨆ i, ⇑(f i) := by
  funext x
  rw [iSup, sSup_apply, _root_.iSup_apply]
  simp only [Set.mem_range, iSup_exists]
  exact le_antisymm (iSup_le fun _ ↦ iSup_le fun i ↦ iSup_le fun h ↦ h ▸ le_iSup (fun j ↦ f j x) i)
    (iSup_le fun i ↦ le_iSup_of_le (f i) (le_iSup_of_le i (le_iSup_of_le rfl le_rfl)))

@[grind =] lemma iSup_apply {ι : Sort*} (f : ι → FuzzyOpens X) (x : X) :
    (⨆ i, f i) x = ⨆ i, f i x := by rw [coe_iSup, _root_.iSup_apply]

@[simp, grind =] lemma finset_sup_apply {ι : Type*} (s : Finset ι) (f : ι → FuzzyOpens X) (x : X) :
    (s.sup f) x = s.sup (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, coe_sup, Pi.sup_apply, ih]

@[simp, grind =] lemma finset_inf_apply {ι : Type*} (s : Finset ι) (f : ι → FuzzyOpens X) (x : X) :
    (s.inf f) x = s.inf (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, coe_inf, Pi.inf_apply, ih]

/-- Pointwise frame distributivity law on `FuzzyOpens X`. -/
lemma inf_sSup_le_iSup_inf (u : FuzzyOpens X) (s : Set (FuzzyOpens X)) :
    u ⊓ sSup s ≤ ⨆ b ∈ s, u ⊓ b := by
  intro x
  change u x ⊓ (sSup s) x ≤ (⨆ b ∈ s, u ⊓ b) x
  rw [sSup_apply, iSup_apply, inf_iSup_eq]
  refine iSup_mono fun b ↦ ?_
  rw [iSup_apply, inf_iSup_eq]
  exact iSup_mono fun _ ↦ le_rfl

/-- Frame structure on `FuzzyOpens X` inherited from the complete linear order on `unitInterval`. -/
noncomputable instance instFrame : Order.Frame (FuzzyOpens X) :=
  Order.Frame.ofMinimalAxioms ⟨inf_sSup_le_iSup_inf⟩

end FuzzyOpens

private def symmOrderIso : unitInterval ≃o unitIntervalᵒᵈ where
  toFun x := OrderDual.toDual (unitInterval.symm x)
  invFun x := unitInterval.symm (OrderDual.ofDual x)
  left_inv := unitInterval.symm_symm
  right_inv x := OrderDual.toDual_inj.mpr (unitInterval.symm_symm (OrderDual.ofDual x))
  map_rel_iff' := unitInterval.symm_le_symm

private lemma symm_iInf_unitInterval {ι : Sort*} (f : ι → unitInterval) :
    unitInterval.symm (⨅ i, f i) = ⨆ i, unitInterval.symm (f i) :=
  congrArg OrderDual.ofDual (symmOrderIso.map_iInf f)

private lemma symm_sup_unitInterval (a b : unitInterval) :
    unitInterval.symm (a ⊔ b) = unitInterval.symm a ⊓ unitInterval.symm b :=
  congrArg OrderDual.ofDual (symmOrderIso.map_sup a b)

private lemma symm_inf_unitInterval (a b : unitInterval) :
    unitInterval.symm (a ⊓ b) = unitInterval.symm a ⊔ unitInterval.symm b :=
  congrArg OrderDual.ofDual (symmOrderIso.map_inf a b)

namespace LowenSpace

variable {X : Type u} [LowenSpace X]

/-- A fuzzy subset `F : X → unitInterval` is fuzzy closed if its pointwise Zadeh complement
`x ↦ 1 - F x` (`unitInterval.symm`) is fuzzy open. -/
@[expose]
def IsFuzzyClosed (F : X → unitInterval) : Prop :=
  IsFuzzyOpen (fun x ↦ unitInterval.symm (F x))

lemma isFuzzyClosed_def (F : X → unitInterval) :
    IsFuzzyClosed F = IsFuzzyOpen (fun x ↦ unitInterval.symm (F x)) := rfl

@[grind =] lemma isFuzzyClosed_iff (F : X → unitInterval) :
    IsFuzzyClosed F ↔ IsFuzzyOpen (fun x ↦ unitInterval.symm (F x)) := Iff.rfl

@[simp] lemma isFuzzyClosed_const (a : unitInterval) : IsFuzzyClosed (Function.const X a) :=
  isFuzzyOpen_const (unitInterval.symm a)

@[simp] lemma isFuzzyClosed_zero : IsFuzzyClosed (0 : X → unitInterval) := isFuzzyClosed_const 0

@[simp] lemma isFuzzyClosed_one : IsFuzzyClosed (1 : X → unitInterval) := isFuzzyClosed_const 1

/-- Binary supremum of fuzzy closed functions is fuzzy closed. -/
lemma IsFuzzyClosed.sup {F G : X → unitInterval} (hF : IsFuzzyClosed F) (hG : IsFuzzyClosed G) :
    IsFuzzyClosed (F ⊔ G) := by
  have hEq : (fun x ↦ unitInterval.symm ((F ⊔ G) x)) =
      (fun x ↦ unitInterval.symm (F x)) ⊓ (fun x ↦ unitInterval.symm (G x)) :=
    funext fun x ↦ symm_sup_unitInterval (F x) (G x)
  rw [IsFuzzyClosed, hEq]
  exact IsFuzzyOpen.inf hF hG

/-- Binary infimum of fuzzy closed functions is fuzzy closed. -/
lemma IsFuzzyClosed.inf {F G : X → unitInterval} (hF : IsFuzzyClosed F) (hG : IsFuzzyClosed G) :
    IsFuzzyClosed (F ⊓ G) := by
  have hEq : (fun x ↦ unitInterval.symm ((F ⊓ G) x)) =
      (fun x ↦ unitInterval.symm (F x)) ⊔ (fun x ↦ unitInterval.symm (G x)) :=
    funext fun x ↦ symm_inf_unitInterval (F x) (G x)
  rw [IsFuzzyClosed, hEq]
  exact IsFuzzyOpen.sup hF hG

/-- Arbitrary infimum of fuzzy closed functions is fuzzy closed. -/
lemma isFuzzyClosed_sInf {S : Set (X → unitInterval)} (hS : ∀ F ∈ S, IsFuzzyClosed F) :
    IsFuzzyClosed (sInf S) := by
  have hEq : (fun x ↦ unitInterval.symm ((sInf S) x)) =
      ⨆ F : S, fun x ↦ unitInterval.symm (F.1 x) := by
    funext x
    rw [_root_.sInf_apply, symm_iInf_unitInterval, _root_.iSup_apply]
  rw [IsFuzzyClosed, hEq]
  exact isFuzzyOpen_iSup fun F ↦ hS F.1 F.2

/-- Indexed infimum of fuzzy closed functions is fuzzy closed. -/
lemma isFuzzyClosed_iInf {ι : Sort*} {F : ι → X → unitInterval}
    (hF : ∀ i, IsFuzzyClosed (F i)) : IsFuzzyClosed (⨅ i, F i) :=
  isFuzzyClosed_sInf (by rintro _ ⟨i, rfl⟩; exact hF i)

end LowenSpace

/-- Bundled fuzzy closed subsets `X → unitInterval` of a Lowen fuzzy topological space `X`. -/
structure FuzzyCloseds (X : Type u) [LowenSpace X] where
  /-- The underlying membership function `X → unitInterval`. -/
  val : X → unitInterval
  /-- Proof that `val` is fuzzy closed in `X`. -/
  isFuzzyClosed' : LowenSpace.IsFuzzyClosed val

namespace FuzzyCloseds

variable {X : Type u} [LowenSpace X]

/-- Function coercion from `FuzzyCloseds X` to `X → unitInterval`. -/
instance instDFunLike : DFunLike (FuzzyCloseds X) X (fun _ ↦ unitInterval) where
  coe := FuzzyCloseds.val
  coe_injective F G h := by cases F; cases G; congr

@[ext] lemma ext {F G : FuzzyCloseds X} (h : ∀ x, F x = G x) : F = G := DFunLike.ext F G h

@[simp] lemma val_eq_coe (F : FuzzyCloseds X) : F.val = ⇑F := rfl

@[simp] lemma coe_mk (F : X → unitInterval) (hF : LowenSpace.IsFuzzyClosed F) :
    ⇑(⟨F, hF⟩ : FuzzyCloseds X) = F := rfl

@[simp] lemma isFuzzyClosed (F : FuzzyCloseds X) : LowenSpace.IsFuzzyClosed ⇑F := F.isFuzzyClosed'

/-- Constant fuzzy closed subset taking value `a` everywhere on `X`. -/
@[expose]
def const (a : unitInterval) : FuzzyCloseds X :=
  ⟨Function.const X a, LowenSpace.isFuzzyClosed_const a⟩

lemma const_def (a : unitInterval) :
    (const a : FuzzyCloseds X) = ⟨Function.const X a, LowenSpace.isFuzzyClosed_const a⟩ := rfl

@[simp, grind =] lemma coe_const (a : unitInterval) :
    ⇑(const a : FuzzyCloseds X) = Function.const X a := rfl

@[grind =] lemma const_apply (a : unitInterval) (x : X) : (const a : FuzzyCloseds X) x = a := rfl

/-- Pointwise partial order on `FuzzyCloseds X`. -/
instance instPartialOrder : PartialOrder (FuzzyCloseds X) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise infimum of a set of bundled fuzzy closed sets. -/
noncomputable instance instInfSet : InfSet (FuzzyCloseds X) where
  sInf S :=
    ⟨⨅ F ∈ S, ⇑F,
      LowenSpace.isFuzzyClosed_iInf fun F ↦ LowenSpace.isFuzzyClosed_iInf fun _ ↦ F.isFuzzyClosed'⟩

/-- Closure-style supremum `sSup S = sInf {G | ∀ F ∈ S, F ≤ G}` on `FuzzyCloseds X`. -/
noncomputable instance instSupSet : SupSet (FuzzyCloseds X) where
  sSup S := sInf {G : FuzzyCloseds X | ∀ F ∈ S, F ≤ G}

/-- Complete lattice structure on `FuzzyCloseds X` with pointwise order, `⊥ = const 0`,
`⊤ = const 1`, pointwise binary operations, and pointwise arbitrary infima. -/
noncomputable instance instCompleteLattice : CompleteLattice (FuzzyCloseds X) where
  __ := instPartialOrder
  __ := instSupSet
  __ := instInfSet
  sup F G := ⟨⇑F ⊔ ⇑G, F.isFuzzyClosed'.sup G.isFuzzyClosed'⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf F G := ⟨⇑F ⊓ ⇑G, F.isFuzzyClosed'.inf G.isFuzzyClosed'⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  bot := const 0
  bot_le _ _ := bot_le
  top := const 1
  le_top _ _ := le_top
  isGLB_sInf S :=
    ⟨fun F hF x ↦ by
        change (⨅ G ∈ S, ⇑G) x ≤ F x; simp only [_root_.iInf_apply]
        exact iInf₂_le (f := fun (G : FuzzyCloseds X) (_ : G ∈ S) ↦ G x) F hF,
      fun G hG x ↦ by
        change G x ≤ (⨅ F ∈ S, ⇑F) x; simp only [_root_.iInf_apply]
        exact le_iInf₂ fun F hF ↦ hG hF x⟩
  isLUB_sSup S :=
    ⟨fun F hF x ↦ by
        change F x ≤ (⨅ G ∈ {G' : FuzzyCloseds X | ∀ H ∈ S, H ≤ G'}, ⇑G) x
        simp only [_root_.iInf_apply]; exact le_iInf₂ fun G hG ↦ hG F hF x,
      fun G hG x ↦ by
        change (⨅ G' ∈ {H : FuzzyCloseds X | ∀ F ∈ S, F ≤ H}, ⇑G') x ≤ G x
        simp only [_root_.iInf_apply]
        exact iInf₂_le (f := fun (G' : FuzzyCloseds X) (_ : ∀ F ∈ S, F ≤ G') ↦ G' x) G hG⟩

@[simp, grind =] lemma coe_bot : ⇑(⊥ : FuzzyCloseds X) = 0 := rfl

@[simp, grind =] lemma coe_top : ⇑(⊤ : FuzzyCloseds X) = 1 := rfl

@[simp, grind =] lemma coe_sup (F G : FuzzyCloseds X) : ⇑(F ⊔ G) = ⇑F ⊔ ⇑G := rfl

@[simp, grind =] lemma coe_inf (F G : FuzzyCloseds X) : ⇑(F ⊓ G) = ⇑F ⊓ ⇑G := rfl

lemma coe_sInf (S : Set (FuzzyCloseds X)) : ⇑(sInf S) = ⨅ F ∈ S, ⇑F := rfl

@[simp, grind =] lemma sInf_apply (S : Set (FuzzyCloseds X)) (x : X) :
    (sInf S) x = ⨅ F ∈ S, F x := by simp only [coe_sInf, _root_.iInf_apply]

lemma coe_iInf {ι : Sort*} (F : ι → FuzzyCloseds X) : ⇑(⨅ i, F i) = ⨅ i, ⇑(F i) := by
  funext x
  rw [iInf, sInf_apply, _root_.iInf_apply]
  simp only [Set.mem_range, iInf_exists]
  exact le_antisymm
    (le_iInf fun i ↦ iInf_le_of_le (F i) (iInf_le_of_le i (iInf_le_of_le rfl le_rfl)))
    (le_iInf fun _ ↦ le_iInf fun i ↦ le_iInf fun h ↦ h ▸ iInf_le (fun j ↦ F j x) i)

@[simp, grind =] lemma iInf_apply {ι : Sort*} (F : ι → FuzzyCloseds X) (x : X) :
    (⨅ i, F i) x = ⨅ i, F i x := by rw [coe_iInf, _root_.iInf_apply]

end FuzzyCloseds

section FuzzyComplement

variable {X : Type u} [LowenSpace X]

/-- Pointwise Zadeh `[0, 1]`-complement sending a bundled fuzzy open set to a fuzzy closed set. -/
@[expose]
def FuzzyOpens.compl (u : FuzzyOpens X) : FuzzyCloseds X :=
  ⟨fun x ↦ unitInterval.symm (u x), by simp [LowenSpace.IsFuzzyClosed]⟩

/-- Pointwise Zadeh `[0, 1]`-complement sending a bundled fuzzy closed set to a fuzzy open set. -/
@[expose]
def FuzzyCloseds.compl (F : FuzzyCloseds X) : FuzzyOpens X :=
  ⟨fun x ↦ unitInterval.symm (F x), F.isFuzzyClosed'⟩

@[simp, grind =] lemma FuzzyOpens.compl_apply (u : FuzzyOpens X) (x : X) :
    u.compl x = unitInterval.symm (u x) := rfl

@[simp, grind =] lemma FuzzyCloseds.compl_apply (F : FuzzyCloseds X) (x : X) :
    F.compl x = unitInterval.symm (F x) := rfl

@[simp, grind =] lemma FuzzyOpens.compl_compl (u : FuzzyOpens X) : u.compl.compl = u := by
  ext x; simp

@[simp, grind =] lemma FuzzyCloseds.compl_compl (F : FuzzyCloseds X) : F.compl.compl = F := by
  ext x; simp

/-- Order isomorphism between `FuzzyOpens X` and the order dual `(FuzzyCloseds X)ᵒᵈ` given by
pointwise `[0, 1]`-complementation. -/
@[expose]
def FuzzyOpens.complOrderIso : FuzzyOpens X ≃o (FuzzyCloseds X)ᵒᵈ where
  toFun u := OrderDual.toDual u.compl
  invFun F := (OrderDual.ofDual F).compl
  left_inv u := u.compl_compl
  right_inv F := OrderDual.toDual_inj.mpr (OrderDual.ofDual F).compl_compl
  map_rel_iff' :=
    ⟨fun h x ↦ unitInterval.symm_le_symm.mp (h x), fun h x ↦ unitInterval.symm_le_symm.mpr (h x)⟩

@[simp] lemma FuzzyOpens.ofDual_complOrderIso_apply (u : FuzzyOpens X) :
    OrderDual.ofDual (FuzzyOpens.complOrderIso u) = u.compl := rfl

@[simp] lemma FuzzyOpens.complOrderIso_symm_apply (F : (FuzzyCloseds X)ᵒᵈ) :
    FuzzyOpens.complOrderIso.symm F = (OrderDual.ofDual F).compl := rfl

end FuzzyComplement


end PaperLib.Topology
