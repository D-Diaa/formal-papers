module

public import PaperLib.Computability.LambdaCalculus.ConcurrentGV.Conf
public import Mathlib.Data.Finmap

/-!
# Concurrent GV Linear Typing Environments, Term, Buffer, and Configuration Typing

This module formalizes the Concurrent GV type system (`f:gvType`): linear typing environments
`ConcurrentGV.GVEnv` and pointwise mapping `ConcurrentGV.mapGVEnv` with its unfolding API,
proof-relevant derivation families for terms (`ConcurrentGV.TermDeriv`, `ConcurrentGV.CaseDerivs`),
directed buffers (`ConcurrentGV.BufDeriv`), and configurations (`ConcurrentGV.ConfDeriv`), the
corresponding propositional typing judgments (`ConcurrentGV.HasTermType`,
`ConcurrentGV.HasBufType`, `ConcurrentGV.HasConfType`) with constructor lemmas, `List.Forall₂`
branch equivalence, single-motive induction principles, and positive and negative non-vacuity
witnesses under standard Lean axioms.

## Main declarations

- `ConcurrentGV.GVEnv`, `ConcurrentGV.mapGVEnv`: finite-map linear typing environments and
  pointwise mapping, with `mapGVEnv_def` and `@[simp]` lemmas.
- `ConcurrentGV.TermDeriv`, `ConcurrentGV.CaseDerivs`, `ConcurrentGV.HasTermType`: term typing
  derivations `Γ ⊢M M : T` and propositional judgment, `nonempty_caseDerivs_iff_forall₂`,
  `TermDeriv.ind`, `HasTermType` constructor lemmas, and `HasTermType.ind`.
- `ConcurrentGV.BufDeriv`, `ConcurrentGV.HasBufType`: buffer typing derivations
  `Γ ⊢B [m⃗] : S' > S`, `HasBufType` constructor lemmas, `HasBufType.ind`, and
  `hasBufType_nil_iff`.
- `ConcurrentGV.ConfDeriv`, `ConcurrentGV.HasConfType`: marker-tracked configuration typing
  derivations `Γ ⊢C^φ C : T`, `HasConfType` constructor lemmas, `HasConfType.ind`,
  `ConfDeriv.thread_marker_eq`, `HasConfType.thread_marker_eq`, and
  `HasConfType.not_par_main_main`.
- `ConcurrentGV.exists_hasConfType_nontrivial`, `ConcurrentGV.exists_hasConfType_buffered_res`,
  `ConcurrentGV.exists_not_hasConfType_two_main`: constructive positive and negative witnesses.
-/

public section

universe u v

namespace ConcurrentGV

/-! ### Typing Environments -/

/-- Linear typing environment mapping variable and channel names to Concurrent GV value types. -/
abbrev GVEnv (Name : Type u) (Label : Type v) : Type (max u v) :=
  Finmap (fun _ : Name => GVType Label)

section Environments

private lemma keys_map_entries {Name : Type u} {Label : Type v}
    (f : GVType Label → GVType Label) (entries : List (Sigma fun _ : Name ↦ GVType Label)) :
    (entries.map (Sigma.map id (fun _ ↦ f) :
      Sigma (fun _ : Name ↦ GVType Label) →
        Sigma (fun _ : Name ↦ GVType Label))).keys = entries.keys := by
  simp only [List.keys, List.map_map]
  exact List.map_congr_left fun p _ ↦ by rcases p with ⟨_, _⟩; rfl

/-- Apply a type transformation `f` pointwise to every binding in a Concurrent GV environment. -/
def mapGVEnv {Name : Type u} {Label : Type v} (f : GVType Label → GVType Label)
    (Γ : GVEnv Name Label) : GVEnv Name Label :=
  Γ.liftOn
    (fun s ↦ AList.toFinmap ⟨s.entries.map (Sigma.map id fun _ ↦ f), by
      rw [List.NodupKeys, keys_map_entries]; exact s.nodupKeys⟩)
    (fun _ _ p ↦ AList.toFinmap_eq.2 (p.map _))

/-- Definitional unfolding of `ConcurrentGV.mapGVEnv`. -/
theorem mapGVEnv_def {Name : Type u} {Label : Type v} (f : GVType Label → GVType Label)
    (Γ : GVEnv Name Label) :
    mapGVEnv f Γ =
      Γ.liftOn
        (fun s ↦ AList.toFinmap ⟨s.entries.map (Sigma.map id fun _ ↦ f), by
          rw [List.NodupKeys, keys_map_entries]; exact s.nodupKeys⟩)
        (fun _ _ p ↦ AList.toFinmap_eq.2 (p.map _)) := by
  rw [mapGVEnv]

private lemma dlookup_map_entries {Name : Type u} {Label : Type v} [DecidableEq Name]
    (f : GVType Label → GVType Label) (entries : List (Sigma fun _ : Name ↦ GVType Label))
    (x : Name) :
    List.dlookup x
      (entries.map (Sigma.map id (fun _ ↦ f) :
        Sigma (fun _ : Name ↦ GVType Label) → Sigma (fun _ : Name ↦ GVType Label))) =
      (List.dlookup x entries).map f := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨k, val⟩
    simp only [List.map_cons, Sigma.map_mk, id_eq, List.dlookup]
    split_ifs with h
    · subst h; rfl
    · exact ih

/-- Lookup in `mapGVEnv f Γ` maps `f` over lookup in `Γ`. -/
@[simp] theorem lookup_mapGVEnv {Name : Type u} {Label : Type v} [DecidableEq Name]
    (f : GVType Label → GVType Label) (Γ : GVEnv Name Label) (x : Name) :
    (mapGVEnv f Γ).lookup x = (Γ.lookup x).map f := by
  induction Γ using Finmap.induction_on with
  | H s =>
    simp only [mapGVEnv, Finmap.liftOn_toFinmap, Finmap.lookup_toFinmap]
    exact dlookup_map_entries f s.entries x

/-- Membership in `mapGVEnv f Γ` coincides with membership in `Γ`. -/
@[simp] theorem mem_mapGVEnv {Name : Type u} {Label : Type v}
    {f : GVType Label → GVType Label} {Γ : GVEnv Name Label} {x : Name} :
    x ∈ mapGVEnv f Γ ↔ x ∈ Γ := by
  classical
  have h₁ : x ∈ mapGVEnv f Γ ↔ (mapGVEnv f Γ).lookup x ≠ none := by
    rw [ne_eq, Finmap.lookup_eq_none, not_not]
  have h₂ : x ∈ Γ ↔ Γ.lookup x ≠ none := by rw [ne_eq, Finmap.lookup_eq_none, not_not]
  rw [h₁, h₂, lookup_mapGVEnv]
  cases Γ.lookup x <;> simp

/-- `mapGVEnv` preserves the key finset of an environment. -/
@[simp] theorem keys_mapGVEnv {Name : Type u} {Label : Type v}
    (f : GVType Label → GVType Label) (Γ : GVEnv Name Label) : (mapGVEnv f Γ).keys = Γ.keys := by
  classical
  ext x
  simp only [Finmap.mem_keys, mem_mapGVEnv]

/-- Mapping over the empty environment returns the empty environment. -/
@[simp] theorem mapGVEnv_empty {Name : Type u} {Label : Type v}
    (f : GVType Label → GVType Label) : mapGVEnv f (∅ : GVEnv Name Label) = ∅ := by
  classical
  exact Finmap.ext_lookup fun x ↦ by simp

/-- Mapping over a singleton environment applies `f` to the single entry. -/
@[simp] theorem mapGVEnv_singleton {Name : Type u} {Label : Type v}
    (f : GVType Label → GVType Label) (x : Name) (T : GVType Label) :
    mapGVEnv f (Finmap.singleton x T) = Finmap.singleton x (f T) := by
  classical
  exact Finmap.ext_lookup fun y ↦ by
    by_cases h : y = x <;> [subst h; skip] <;> simp [Finmap.lookup_eq_none.mpr, *]

/-- `mapGVEnv` commutes with environment insertion. -/
@[simp] theorem mapGVEnv_insert {Name : Type u} {Label : Type v} [DecidableEq Name]
    (f : GVType Label → GVType Label) (x : Name) (T : GVType Label) (Γ : GVEnv Name Label) :
    mapGVEnv f (Γ.insert x T) = (mapGVEnv f Γ).insert x (f T) :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y = x <;> [subst h; skip] <;> simp [*]

/-- `mapGVEnv` distributes over environment union. -/
@[simp] theorem mapGVEnv_union {Name : Type u} {Label : Type v} [DecidableEq Name]
    (f : GVType Label → GVType Label) (Γ₁ Γ₂ : GVEnv Name Label) :
    mapGVEnv f (Γ₁ ∪ Γ₂) = mapGVEnv f Γ₁ ∪ mapGVEnv f Γ₂ :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y ∈ Γ₁ <;> simp [h]

/-- `mapGVEnv` commutes with environment erasure. -/
@[simp] theorem mapGVEnv_erase {Name : Type u} {Label : Type v} [DecidableEq Name]
    (f : GVType Label → GVType Label) (x : Name) (Γ : GVEnv Name Label) :
    mapGVEnv f (Γ.erase x) = (mapGVEnv f Γ).erase x := by
  refine Finmap.ext_lookup fun y ↦ ?_
  by_cases h : y = x
  · subst h; simp
  · simp [Finmap.lookup_erase_ne h]

/-- Environment disjointness is invariant under `mapGVEnv`. -/
@[simp] theorem disjoint_mapGVEnv_iff {Name : Type u} {Label : Type v}
    (f g : GVType Label → GVType Label) (Γ₁ Γ₂ : GVEnv Name Label) :
    (mapGVEnv f Γ₁).Disjoint (mapGVEnv g Γ₂) ↔ Γ₁.Disjoint Γ₂ := by
  classical
  simp [Finmap.Disjoint]

/-- Mapping the identity function fixes every typing environment. -/
@[simp] theorem mapGVEnv_id {Name : Type u} {Label : Type v} (Γ : GVEnv Name Label) :
    mapGVEnv id Γ = Γ := by
  classical
  exact Finmap.ext_lookup fun x ↦ by simp

/-- Pointwise environment mapping composes functorially. -/
theorem mapGVEnv_comp {Name : Type u} {Label : Type v}
    (g f : GVType Label → GVType Label) (Γ : GVEnv Name Label) :
    mapGVEnv g (mapGVEnv f Γ) = mapGVEnv (g ∘ f) Γ := by
  classical
  exact Finmap.ext_lookup fun x ↦ by simp [Option.map_map]

end Environments

/-! ### Term Typing -/

mutual
  /-- Proof-relevant term typing derivations `Γ ⊢M M : T` for Concurrent GV source and runtime
  terms (`f:gvType`, top). -/
  inductive TermDeriv {Name : Type u} {Label : Type v} [DecidableEq Name] :
      GVEnv Name Label → Term Name Label → GVType Label → Type (max u v)
    /-- `T-Var`: `x : T ⊢M x : T`. -/
    | var (x : Name) (T : GVType Label) : TermDeriv (Finmap.singleton x T) (.var x) T
    /-- `T-Abs`: `Γ, x : T ⊢M M : U` yields `Γ ⊢M λx. M : T ⊸ U`. -/
    | abs {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ) (T U : GVType Label)
        {M : Term Name Label} (d : TermDeriv (Γ.insert x T) M U) :
        TermDeriv Γ (.lam x M) (.lolli T U)
    /-- `T-App`: `Γ ⊢M M : T ⊸ U` and `Δ ⊢M N : T` yield `Γ, Δ ⊢M M N : U`. -/
    | app {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
        {T U : GVType Label} (dM : TermDeriv Γ M (.lolli T U)) (dN : TermDeriv Δ N T) :
        TermDeriv (Γ ∪ Δ) (.app M N) U
    /-- `T-Unit`: `∅ ⊢M () : 1`. -/
    | unit : TermDeriv ∅ .unit .unit
    /-- `T-Pair`: `Γ ⊢M M : T` and `Δ ⊢M N : U` yield `Γ, Δ ⊢M (M, N) : T × U`. -/
    | pair {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
        {T U : GVType Label} (dM : TermDeriv Γ M T) (dN : TermDeriv Δ N U) :
        TermDeriv (Γ ∪ Δ) (.pair M N) (.prod T U)
    /-- `T-Split`: `Γ ⊢M M : T × T'` and `Δ, x : T, y : T' ⊢M N : U` yield
    `Γ, Δ ⊢M let (x, y) = M in N : U`. -/
    | split {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name) (hxy : x ≠ y)
        (hx : x ∉ Δ) (hy : y ∉ Δ) {M N : Term Name Label} {T T' U : GVType Label}
        (dM : TermDeriv Γ M (.prod T T'))
        (dN : TermDeriv ((Δ.insert x T).insert y T') N U) :
        TermDeriv (Γ ∪ Δ) (.letPair x y M N) U
    /-- `T-New`: `∅ ⊢M new : S × dual(S)`. -/
    | newChan (S : GVSessionType Label) :
        TermDeriv ∅ .newChan (.prod (.session S) (.session S.dual))
    /-- `T-Spawn`: `Γ ⊢M M : 1 × T` yields `Γ ⊢M spawn M : T`. -/
    | spawn {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
        (d : TermDeriv Γ M (.prod .unit T)) : TermDeriv Γ (.spawn M) T
    /-- `T-EndL`: `Γ ⊢M M : T` yields `Γ, x : end ⊢M M : T`. -/
    | endL {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ) {M : Term Name Label}
        {T : GVType Label} (d : TermDeriv Γ M T) :
        TermDeriv (Γ.insert x (.session .sessEnd)) M T
    /-- `T-EndR`: `∅ ⊢M x : end`. -/
    | endR (x : Name) : TermDeriv ∅ (.var x) (.session .sessEnd)
    /-- `T-Send`: `Γ ⊢M M : T × !T.S` yields `Γ ⊢M send M : S`. -/
    | send {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
        {S : GVSessionType Label} (d : TermDeriv Γ M (.prod T (.session (.send T S)))) :
        TermDeriv Γ (.send M) (.session S)
    /-- `T-Recv`: `Γ ⊢M M : ?T.S` yields `Γ ⊢M recv M : T × S`. -/
    | recv {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
        {S : GVSessionType Label} (d : TermDeriv Γ M (.session (.recv T S))) :
        TermDeriv Γ (.recv M) (.prod T (.session S))
    /-- `T-Select`: `Γ ⊢M M : ⊕{i : Sᵢ}` and `(j, Sⱼ) ∈ bs` yield `Γ ⊢M select j M : Sⱼ`. -/
    | select {Γ : GVEnv Name Label} (j : Label) {Sⱼ : GVSessionType Label}
        (bs : List (Label × GVSessionType Label)) (hj : (j, Sⱼ) ∈ bs)
        {M : Term Name Label} (d : TermDeriv Γ M (.session (.select bs))) :
        TermDeriv Γ (.select j M) (.session Sⱼ)
    /-- `T-Case`: `Γ ⊢M M : &{i : Sᵢ}` and branch derivations `Δ ⊢M Nᵢ : Sᵢ ⊸ U` yield
    `Γ, Δ ⊢M case M of {i : Nᵢ} : U`. -/
    | case {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M : Term Name Label}
        {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)}
        {U : GVType Label} (dM : TermDeriv Γ M (.session (.branch bsS)))
        (dbs : CaseDerivs Δ U bsS bsM) : TermDeriv (Γ ∪ Δ) (.case M bsM) U
    /-- `T-Sub`: `Γ, x : T ⊢M M : U` and `Δ ⊢M N : T` yield `Γ, Δ ⊢M M⦃N/x⦄ : U`. -/
    | sub {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name) (hxΓ : x ∉ Γ)
        (hxΔ : x ∉ Δ) {M N : Term Name Label} {T U : GVType Label}
        (dM : TermDeriv (Γ.insert x T) M U) (dN : TermDeriv Δ N T) :
        TermDeriv (Γ ∪ Δ) (.esub M N x) U
    /-- `T-Send'`: `Γ ⊢M M : T` and `Δ ⊢M N : !T.S` yield `Γ, Δ ⊢M send'(M, N) : S`. -/
    | sendp {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
        {T : GVType Label} {S : GVSessionType Label} (dM : TermDeriv Γ M T)
        (dN : TermDeriv Δ N (.session (.send T S))) : TermDeriv (Γ ∪ Δ) (.sendp M N) (.session S)

  /-- Pointwise branch typing derivations matching `bsS` and `bsM` label-by-label with
  each branch term typed at `Δ ⊢M N : S ⊸ U`. -/
  inductive CaseDerivs {Name : Type u} {Label : Type v} [DecidableEq Name] :
      GVEnv Name Label → GVType Label →
      List (Label × GVSessionType Label) → List (Label × Term Name Label) → Type (max u v)
    | nil {Δ : GVEnv Name Label} {U : GVType Label} : CaseDerivs Δ U [] []
    | cons {Δ : GVEnv Name Label} {U : GVType Label} {ℓ : Label} {S : GVSessionType Label}
        {N : Term Name Label} {bsS : List (Label × GVSessionType Label)}
        {bsM : List (Label × Term Name Label)} :
        TermDeriv Δ N (.lolli (.session S) U) → CaseDerivs Δ U bsS bsM →
        CaseDerivs Δ U ((ℓ, S) :: bsS) ((ℓ, N) :: bsM)
end

/-- Propositional Concurrent GV term typing judgment `Γ ⊢M M : T`. -/
def HasTermType {Name : Type u} {Label : Type v} [DecidableEq Name]
    (Γ : GVEnv Name Label) (M : Term Name Label) (T : GVType Label) : Prop :=
  Nonempty (TermDeriv Γ M T)

section TermTypingAPI

variable {Name : Type u} {Label : Type v} [DecidableEq Name]

/-- Definitional unfolding of `ConcurrentGV.HasTermType`. -/
theorem hasTermType_def (Γ : GVEnv Name Label) (M : Term Name Label) (T : GVType Label) :
    HasTermType Γ M T = Nonempty (TermDeriv Γ M T) := by rw [HasTermType]

/-- Characterization of `ConcurrentGV.HasTermType` as nonemptiness of `TermDeriv`. -/
@[simp] theorem hasTermType_iff (Γ : GVEnv Name Label) (M : Term Name Label) (T : GVType Label) :
    HasTermType Γ M T ↔ Nonempty (TermDeriv Γ M T) := by rw [hasTermType_def]

private lemma caseDerivs_to_forall₂ {Δ : GVEnv Name Label} {U : GVType Label}
    {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)}
    (d : CaseDerivs Δ U bsS bsM) :
    List.Forall₂
      (fun bS bM ↦ bS.1 = bM.1 ∧ HasTermType Δ bM.2 (.lolli (.session bS.2) U)) bsS bsM :=
  match d with
  | .nil => .nil
  | .cons dN dbs => .cons ⟨rfl, ⟨dN⟩⟩ (caseDerivs_to_forall₂ dbs)

/-- Characterization of nonempty `CaseDerivs` as pointwise `List.Forall₂` on branch lists. -/
theorem nonempty_caseDerivs_iff_forall₂ {Δ : GVEnv Name Label} {U : GVType Label}
    {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)} :
    Nonempty (CaseDerivs Δ U bsS bsM) ↔
      List.Forall₂
        (fun bS bM ↦ bS.1 = bM.1 ∧ HasTermType Δ bM.2 (.lolli (.session bS.2) U))
        bsS bsM := by
  constructor
  · rintro ⟨dbs⟩; exact caseDerivs_to_forall₂ dbs
  · intro h
    induction h with
    | nil => exact ⟨.nil⟩
    | @cons bS bM _ _ hb _ ih =>
      rcases bS with ⟨ℓS, S⟩; rcases bM with ⟨ℓM, N⟩
      rcases hb with ⟨rfl, ⟨dN⟩⟩; rcases ih with ⟨dB⟩
      exact ⟨.cons dN dB⟩

/-- Single-motive `Prop`-valued induction principle for `TermDeriv`, exposing `List.Forall₂`
hypotheses in the `case` branch. -/
theorem TermDeriv.ind
    {motive : ∀ (Γ : GVEnv Name Label) (M : Term Name Label) (T : GVType Label),
      TermDeriv Γ M T → Prop}
    (var : ∀ (x : Name) (T : GVType Label), motive (Finmap.singleton x T) (.var x) T (.var x T))
    (abs : ∀ {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ) (T U : GVType Label)
      {M : Term Name Label} (d : TermDeriv (Γ.insert x T) M U),
      motive (Γ.insert x T) M U d → motive Γ (.lam x M) (.lolli T U) (.abs x hx T U d))
    (app : ∀ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
      {T U : GVType Label} (dM : TermDeriv Γ M (.lolli T U)) (dN : TermDeriv Δ N T),
      motive Γ M (.lolli T U) dM → motive Δ N T dN →
      motive (Γ ∪ Δ) (.app M N) U (.app hdisj dM dN))
    (unit : motive ∅ .unit .unit .unit)
    (pair : ∀ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
      {T U : GVType Label} (dM : TermDeriv Γ M T) (dN : TermDeriv Δ N U),
      motive Γ M T dM → motive Δ N U dN →
      motive (Γ ∪ Δ) (.pair M N) (.prod T U) (.pair hdisj dM dN))
    (split : ∀ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name) (hxy : x ≠ y)
      (hx : x ∉ Δ) (hy : y ∉ Δ) {M N : Term Name Label} {T T' U : GVType Label}
      (dM : TermDeriv Γ M (.prod T T')) (dN : TermDeriv ((Δ.insert x T).insert y T') N U),
      motive Γ M (.prod T T') dM → motive ((Δ.insert x T).insert y T') N U dN →
      motive (Γ ∪ Δ) (.letPair x y M N) U (.split hdisj x y hxy hx hy dM dN))
    (newChan : ∀ (S : GVSessionType Label),
      motive ∅ .newChan (.prod (.session S) (.session S.dual)) (.newChan S))
    (spawn : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
      (d : TermDeriv Γ M (.prod .unit T)),
      motive Γ M (.prod .unit T) d → motive Γ (.spawn M) T (.spawn d))
    (endL : ∀ {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ) {M : Term Name Label}
      {T : GVType Label} (d : TermDeriv Γ M T),
      motive Γ M T d → motive (Γ.insert x (.session .sessEnd)) M T (.endL x hx d))
    (endR : ∀ (x : Name), motive ∅ (.var x) (.session .sessEnd) (.endR x))
    (send : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
      {S : GVSessionType Label} (d : TermDeriv Γ M (.prod T (.session (.send T S)))),
      motive Γ M (.prod T (.session (.send T S))) d → motive Γ (.send M) (.session S) (.send d))
    (recv : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
      {S : GVSessionType Label} (d : TermDeriv Γ M (.session (.recv T S))),
      motive Γ M (.session (.recv T S)) d → motive Γ (.recv M) (.prod T (.session S)) (.recv d))
    (select : ∀ {Γ : GVEnv Name Label} (j : Label) {Sⱼ : GVSessionType Label}
      (bs : List (Label × GVSessionType Label)) (hj : (j, Sⱼ) ∈ bs) {M : Term Name Label}
      (d : TermDeriv Γ M (.session (.select bs))),
      motive Γ M (.session (.select bs)) d →
      motive Γ (.select j M) (.session Sⱼ) (.select j bs hj d))
    (case : ∀ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M : Term Name Label}
      {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)}
      {U : GVType Label} (dM : TermDeriv Γ M (.session (.branch bsS)))
      (dbs : CaseDerivs Δ U bsS bsM),
      motive Γ M (.session (.branch bsS)) dM →
      List.Forall₂ (fun bS bM ↦ bS.1 = bM.1 ∧
        ∃ dN : TermDeriv Δ bM.2 (.lolli (.session bS.2) U),
          motive Δ bM.2 (.lolli (.session bS.2) U) dN) bsS bsM →
      motive (Γ ∪ Δ) (.case M bsM) U (.case hdisj dM dbs))
    (sub : ∀ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name) (hxΓ : x ∉ Γ)
      (hxΔ : x ∉ Δ) {M N : Term Name Label} {T U : GVType Label}
      (dM : TermDeriv (Γ.insert x T) M U) (dN : TermDeriv Δ N T),
      motive (Γ.insert x T) M U dM → motive Δ N T dN →
      motive (Γ ∪ Δ) (.esub M N x) U (.sub hdisj x hxΓ hxΔ dM dN))
    (sendp : ∀ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
      {T : GVType Label} {S : GVSessionType Label} (dM : TermDeriv Γ M T)
      (dN : TermDeriv Δ N (.session (.send T S))),
      motive Γ M T dM → motive Δ N (.session (.send T S)) dN →
      motive (Γ ∪ Δ) (.sendp M N) (.session S) (.sendp hdisj dM dN))
    {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (d : TermDeriv Γ M T) : motive Γ M T d := by
  refine TermDeriv.rec (motive_1 := motive)
    (motive_2 := fun Δ U bsS bsM _ ↦ List.Forall₂
      (fun bS bM ↦ bS.1 = bM.1 ∧
        ∃ dN : TermDeriv Δ bM.2 (.lolli (.session bS.2) U),
          motive Δ bM.2 (.lolli (.session bS.2) U) dN)
      bsS bsM)
    var abs app unit pair split newChan spawn endL endR send recv select case sub sendp
    ?_ ?_ d
  · intro _ _; exact .nil
  · intro _ _ _ _ _ _ _ dN _ ihN ihB; exact .cons ⟨rfl, dN, ihN⟩ ihB

/-- Constructor lemma for `HasTermType` corresponding to `T-Var`. -/
theorem HasTermType.var (x : Name) (T : GVType Label) :
    HasTermType (Finmap.singleton x T) (.var x) T := ⟨.var x T⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Abs`. -/
theorem HasTermType.abs {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ) (T U : GVType Label)
    {M : Term Name Label} (h : HasTermType (Γ.insert x T) M U) :
    HasTermType Γ (.lam x M) (.lolli T U) := h.elim fun d ↦ ⟨.abs x hx T U d⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-App`. -/
theorem HasTermType.app {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M N : Term Name Label} {T U : GVType Label}
    (hM : HasTermType Γ M (.lolli T U)) (hN : HasTermType Δ N T) :
    HasTermType (Γ ∪ Δ) (.app M N) U := hM.elim fun dM ↦ hN.elim fun dN ↦ ⟨.app hdisj dM dN⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Unit`. -/
theorem HasTermType.unit : HasTermType (∅ : GVEnv Name Label) .unit .unit := ⟨.unit⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Pair`. -/
theorem HasTermType.pair {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M N : Term Name Label} {T U : GVType Label}
    (hM : HasTermType Γ M T) (hN : HasTermType Δ N U) :
    HasTermType (Γ ∪ Δ) (.pair M N) (.prod T U) :=
      hM.elim fun dM ↦ hN.elim fun dN ↦ ⟨.pair hdisj dM dN⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Split`. -/
theorem HasTermType.split {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name)
    (hxy : x ≠ y) (hx : x ∉ Δ) (hy : y ∉ Δ) {M N : Term Name Label} {T T' U : GVType Label}
    (hM : HasTermType Γ M (.prod T T')) (hN : HasTermType ((Δ.insert x T).insert y T') N U) :
    HasTermType (Γ ∪ Δ) (.letPair x y M N) U :=
  hM.elim fun dM ↦ hN.elim fun dN ↦ ⟨.split hdisj x y hxy hx hy dM dN⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-New`. -/
theorem HasTermType.newChan (S : GVSessionType Label) :
    HasTermType (∅ : GVEnv Name Label) .newChan (.prod (.session S) (.session S.dual)) :=
  ⟨.newChan S⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Spawn`. -/
theorem HasTermType.spawn {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (h : HasTermType Γ M (.prod .unit T)) : HasTermType Γ (.spawn M) T := h.elim fun d ↦ ⟨.spawn d⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-EndL`. -/
theorem HasTermType.endL {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ)
    {M : Term Name Label} {T : GVType Label} (h : HasTermType Γ M T) :
    HasTermType (Γ.insert x (.session .sessEnd)) M T := h.elim fun d ↦ ⟨.endL x hx d⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-EndR`. -/
theorem HasTermType.endR (x : Name) :
    HasTermType (∅ : GVEnv Name Label) (.var x) (.session .sessEnd) := ⟨.endR x⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Send`. -/
theorem HasTermType.send {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    {S : GVSessionType Label} (h : HasTermType Γ M (.prod T (.session (.send T S)))) :
    HasTermType Γ (.send M) (.session S) := h.elim fun d ↦ ⟨.send d⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Recv`. -/
theorem HasTermType.recv {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    {S : GVSessionType Label} (h : HasTermType Γ M (.session (.recv T S))) :
    HasTermType Γ (.recv M) (.prod T (.session S)) := h.elim fun d ↦ ⟨.recv d⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Select`. -/
theorem HasTermType.select {Γ : GVEnv Name Label} (j : Label) {Sⱼ : GVSessionType Label}
    (bs : List (Label × GVSessionType Label)) (hj : (j, Sⱼ) ∈ bs)
    {M : Term Name Label} (h : HasTermType Γ M (.session (.select bs))) :
    HasTermType Γ (.select j M) (.session Sⱼ) := h.elim fun d ↦ ⟨.select j bs hj d⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Case` from nonempty `CaseDerivs`. -/
theorem HasTermType.case {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M : Term Name Label} {bsS : List (Label × GVSessionType Label)}
    {bsM : List (Label × Term Name Label)} {U : GVType Label}
    (hM : HasTermType Γ M (.session (.branch bsS)))
    (hbs : Nonempty (CaseDerivs Δ U bsS bsM)) :
    HasTermType (Γ ∪ Δ) (.case M bsM) U := hM.elim fun dM ↦ hbs.elim fun dbs ↦ ⟨.case hdisj dM dbs⟩

/-- Derived `T-Case` rule for `HasTermType` taking a `List.Forall₂` branch premise. -/
theorem HasTermType.case_of_forall₂ {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M : Term Name Label} {bsS : List (Label × GVSessionType Label)}
    {bsM : List (Label × Term Name Label)} {U : GVType Label}
    (hM : HasTermType Γ M (.session (.branch bsS)))
    (hbs : List.Forall₂
      (fun bS bM ↦ bS.1 = bM.1 ∧ HasTermType Δ bM.2 (.lolli (.session bS.2) U)) bsS bsM) :
    HasTermType (Γ ∪ Δ) (.case M bsM) U :=
  HasTermType.case hdisj hM (nonempty_caseDerivs_iff_forall₂.mpr hbs)

/-- Constructor lemma for `HasTermType` corresponding to `T-Sub`. -/
theorem HasTermType.sub {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name)
    (hxΓ : x ∉ Γ) (hxΔ : x ∉ Δ) {M N : Term Name Label} {T U : GVType Label}
    (hM : HasTermType (Γ.insert x T) M U) (hN : HasTermType Δ N T) :
    HasTermType (Γ ∪ Δ) (.esub M N x) U :=
      hM.elim fun dM ↦ hN.elim fun dN ↦ ⟨.sub hdisj x hxΓ hxΔ dM dN⟩

/-- Constructor lemma for `HasTermType` corresponding to `T-Send'`. -/
theorem HasTermType.sendp {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M N : Term Name Label} {T : GVType Label} {S : GVSessionType Label}
    (hM : HasTermType Γ M T) (hN : HasTermType Δ N (.session (.send T S))) :
    HasTermType (Γ ∪ Δ) (.sendp M N) (.session S) :=
      hM.elim fun dM ↦ hN.elim fun dN ↦ ⟨.sendp hdisj dM dN⟩

/-- Single-motive induction principle for the propositional judgment `HasTermType`. -/
theorem HasTermType.ind
    {motive : GVEnv Name Label → Term Name Label → GVType Label → Prop}
    (var : ∀ (x : Name) (T : GVType Label), motive (Finmap.singleton x T) (.var x) T)
    (abs : ∀ {Γ : GVEnv Name Label} (x : Name) (_hx : x ∉ Γ) (T U : GVType Label)
      {M : Term Name Label}, HasTermType (Γ.insert x T) M U →
      motive (Γ.insert x T) M U → motive Γ (.lam x M) (.lolli T U))
    (app : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
      {T U : GVType Label}, HasTermType Γ M (.lolli T U) → HasTermType Δ N T →
      motive Γ M (.lolli T U) → motive Δ N T → motive (Γ ∪ Δ) (.app M N) U)
    (unit : motive ∅ .unit .unit)
    (pair : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
      {T U : GVType Label}, HasTermType Γ M T → HasTermType Δ N U →
      motive Γ M T → motive Δ N U → motive (Γ ∪ Δ) (.pair M N) (.prod T U))
    (split : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) (x y : Name) (_hxy : x ≠ y)
      (_hx : x ∉ Δ) (_hy : y ∉ Δ) {M N : Term Name Label} {T T' U : GVType Label},
      HasTermType Γ M (.prod T T') → HasTermType ((Δ.insert x T).insert y T') N U →
      motive Γ M (.prod T T') → motive ((Δ.insert x T).insert y T') N U →
      motive (Γ ∪ Δ) (.letPair x y M N) U)
    (newChan : ∀ (S : GVSessionType Label),
      motive ∅ .newChan (.prod (.session S) (.session S.dual)))
    (spawn : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label},
      HasTermType Γ M (.prod .unit T) → motive Γ M (.prod .unit T) → motive Γ (.spawn M) T)
    (endL : ∀ {Γ : GVEnv Name Label} (x : Name) (_hx : x ∉ Γ) {M : Term Name Label}
      {T : GVType Label},
      HasTermType Γ M T → motive Γ M T → motive (Γ.insert x (.session .sessEnd)) M T)
    (endR : ∀ (x : Name), motive ∅ (.var x) (.session .sessEnd))
    (send : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
      {S : GVSessionType Label}, HasTermType Γ M (.prod T (.session (.send T S))) →
      motive Γ M (.prod T (.session (.send T S))) → motive Γ (.send M) (.session S))
    (recv : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
      {S : GVSessionType Label}, HasTermType Γ M (.session (.recv T S)) →
      motive Γ M (.session (.recv T S)) → motive Γ (.recv M) (.prod T (.session S)))
    (select : ∀ {Γ : GVEnv Name Label} (j : Label) {Sⱼ : GVSessionType Label}
      (bs : List (Label × GVSessionType Label)) (_hj : (j, Sⱼ) ∈ bs) {M : Term Name Label},
      HasTermType Γ M (.session (.select bs)) →
      motive Γ M (.session (.select bs)) → motive Γ (.select j M) (.session Sⱼ))
    (case : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {M : Term Name Label}
      {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)}
      {U : GVType Label},
      HasTermType Γ M (.session (.branch bsS)) → motive Γ M (.session (.branch bsS)) →
      List.Forall₂ (fun bS bM ↦ bS.1 = bM.1 ∧
        HasTermType Δ bM.2 (.lolli (.session bS.2) U) ∧
        motive Δ bM.2 (.lolli (.session bS.2) U)) bsS bsM →
      motive (Γ ∪ Δ) (.case M bsM) U)
    (sub : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) (x : Name) (_hxΓ : x ∉ Γ)
      (_hxΔ : x ∉ Δ) {M N : Term Name Label} {T U : GVType Label},
      HasTermType (Γ.insert x T) M U → HasTermType Δ N T →
      motive (Γ.insert x T) M U → motive Δ N T → motive (Γ ∪ Δ) (.esub M N x) U)
    (sendp : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {M N : Term Name Label}
      {T : GVType Label} {S : GVSessionType Label},
      HasTermType Γ M T → HasTermType Δ N (.session (.send T S)) →
      motive Γ M T → motive Δ N (.session (.send T S)) →
      motive (Γ ∪ Δ) (.sendp M N) (.session S))
    {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (h : HasTermType Γ M T) : motive Γ M T := by
  rcases h with ⟨d⟩
  refine TermDeriv.ind (motive := fun Γ M T _ ↦ motive Γ M T) var
    (fun {_} x hx T U {_} dM ih ↦ abs x hx T U ⟨dM⟩ ih)
    (fun {_ _} hdisj {_ _ _ _} dM dN ihM ihN ↦ app hdisj ⟨dM⟩ ⟨dN⟩ ihM ihN) unit
    (fun {_ _} hdisj {_ _ _ _} dM dN ihM ihN ↦ pair hdisj ⟨dM⟩ ⟨dN⟩ ihM ihN)
    (fun {_ _} hdisj x y hxy hx hy {_ _ _ _ _} dM dN ihM ihN ↦
      split hdisj x y hxy hx hy ⟨dM⟩ ⟨dN⟩ ihM ihN) newChan
    (fun {_ _ _} dM ih ↦ spawn ⟨dM⟩ ih) (fun {_} x hx {_ _} dM ih ↦ endL x hx ⟨dM⟩ ih) endR
    (fun {_ _ _ _} dM ih ↦ send ⟨dM⟩ ih) (fun {_ _ _ _} dM ih ↦ recv ⟨dM⟩ ih)
    (fun {_} j {_} bs hj {_} dM ih ↦ select j bs hj ⟨dM⟩ ih)
    (fun {_ _} hdisj {_ _ _ _} dM _ ihM ihbs ↦ case hdisj ⟨dM⟩ ihM
      (ihbs.imp fun _ _ ⟨h1, dN, ihN⟩ ↦ ⟨h1, ⟨dN⟩, ihN⟩))
    (fun {_ _} hdisj x hxΓ hxΔ {_ _ _ _} dM dN ihM ihN ↦ sub hdisj x hxΓ hxΔ ⟨dM⟩ ⟨dN⟩ ihM ihN)
    (fun {_ _} hdisj {_ _ _ _} dM dN ihM ihN ↦ sendp hdisj ⟨dM⟩ ⟨dN⟩ ihM ihN) d

end TermTypingAPI

/-! ### Buffer Typing -/

/-- Proof-relevant buffer typing derivations `Γ ⊢B [m⃗] : S' > S` (`f:gvType`, middle),
asserting that `S'` is the continuation of `S` across the buffered messages `ms`. -/
inductive BufDeriv {Name : Type u} {Label : Type v} [DecidableEq Name] :
    GVEnv Name Label → List (Msg Name Label) → GVSessionType Label → GVSessionType Label →
    Type (max u v)
  /-- `T-Buf`: `∅ ⊢B [ε] : S' > S'`. -/
  | empty (S' : GVSessionType Label) : BufDeriv ∅ [] S' S'
  /-- `T-BufSend`: `Γ ⊢M M : T` and `Δ ⊢B [m⃗] : S' > S` yield
  `Γ, Δ ⊢B [m⃗, M] : S' > !T.S`. -/
  | send {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {M : Term Name Label}
      {ms : List (Msg Name Label)} {T : GVType Label} {S' S : GVSessionType Label}
      (dM : TermDeriv Γ M T) (dms : BufDeriv Δ ms S' S) :
      BufDeriv (Γ ∪ Δ) (ms ++ [.term M]) S' (.send T S)
  /-- `T-BufSelect`: `Γ ⊢B [m⃗] : S' > Sⱼ` and `(j, Sⱼ) ∈ bs` yield
  `Γ ⊢B [m⃗, j] : S' > ⊕{i : Sᵢ}`. -/
  | select {Γ : GVEnv Name Label} {ms : List (Msg Name Label)} {S' : GVSessionType Label}
      (j : Label) {Sⱼ : GVSessionType Label} (bs : List (Label × GVSessionType Label))
      (hj : (j, Sⱼ) ∈ bs) (dms : BufDeriv Γ ms S' Sⱼ) :
      BufDeriv Γ (ms ++ [.label j]) S' (.select bs)

/-- Propositional Concurrent GV buffer typing judgment `Γ ⊢B [m⃗] : S' > S`. -/
def HasBufType {Name : Type u} {Label : Type v} [DecidableEq Name]
    (Γ : GVEnv Name Label) (ms : List (Msg Name Label))
    (S' S : GVSessionType Label) : Prop :=
  Nonempty (BufDeriv Γ ms S' S)

section BufTypingAPI

variable {Name : Type u} {Label : Type v} [DecidableEq Name]

/-- Definitional unfolding of `ConcurrentGV.HasBufType`. -/
theorem hasBufType_def (Γ : GVEnv Name Label) (ms : List (Msg Name Label))
    (S' S : GVSessionType Label) :
    HasBufType Γ ms S' S = Nonempty (BufDeriv Γ ms S' S) := by rw [HasBufType]

/-- Characterization of `ConcurrentGV.HasBufType` as nonemptiness of `BufDeriv`. -/
@[simp] theorem hasBufType_iff (Γ : GVEnv Name Label) (ms : List (Msg Name Label))
    (S' S : GVSessionType Label) :
    HasBufType Γ ms S' S ↔ Nonempty (BufDeriv Γ ms S' S) := by rw [hasBufType_def]

/-- Constructor lemma for `HasBufType` corresponding to `T-Buf`. -/
theorem HasBufType.empty (S' : GVSessionType Label) :
    HasBufType (∅ : GVEnv Name Label) [] S' S' := ⟨.empty S'⟩

/-- Constructor lemma for `HasBufType` corresponding to `T-BufSend`. -/
theorem HasBufType.send {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M : Term Name Label} {ms : List (Msg Name Label)} {T : GVType Label}
    {S' S : GVSessionType Label} (hM : HasTermType Γ M T) (hms : HasBufType Δ ms S' S) :
    HasBufType (Γ ∪ Δ) (ms ++ [.term M]) S' (.send T S) :=
  hM.elim fun dM ↦ hms.elim fun dms ↦ ⟨.send hdisj dM dms⟩

/-- Constructor lemma for `HasBufType` corresponding to `T-BufSelect`. -/
theorem HasBufType.select {Γ : GVEnv Name Label} {ms : List (Msg Name Label)}
    {S' : GVSessionType Label} (j : Label) {Sⱼ : GVSessionType Label}
    (bs : List (Label × GVSessionType Label)) (hj : (j, Sⱼ) ∈ bs)
    (hms : HasBufType Γ ms S' Sⱼ) :
    HasBufType Γ (ms ++ [.label j]) S' (.select bs) := hms.elim fun dms ↦ ⟨.select j bs hj dms⟩

/-- Induction principle for the propositional buffer typing judgment `HasBufType`. -/
theorem HasBufType.ind
    {motive : GVEnv Name Label → List (Msg Name Label) →
      GVSessionType Label → GVSessionType Label → Prop}
    (empty : ∀ (S' : GVSessionType Label), motive ∅ [] S' S')
    (send : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {M : Term Name Label}
      {ms : List (Msg Name Label)} {T : GVType Label} {S' S : GVSessionType Label},
      HasTermType Γ M T → HasBufType Δ ms S' S → motive Δ ms S' S →
      motive (Γ ∪ Δ) (ms ++ [.term M]) S' (.send T S))
    (select : ∀ {Γ : GVEnv Name Label} {ms : List (Msg Name Label)} {S' : GVSessionType Label}
      (j : Label) {Sⱼ : GVSessionType Label} (bs : List (Label × GVSessionType Label))
      (_hj : (j, Sⱼ) ∈ bs), HasBufType Γ ms S' Sⱼ → motive Γ ms S' Sⱼ →
      motive Γ (ms ++ [.label j]) S' (.select bs))
    {Γ : GVEnv Name Label} {ms : List (Msg Name Label)} {S' S : GVSessionType Label}
    (h : HasBufType Γ ms S' S) : motive Γ ms S' S := by
  rcases h with ⟨d⟩
  induction d with
  | empty S' => exact empty S'
  | send hdisj dM dms ih => exact send hdisj ⟨dM⟩ ⟨dms⟩ ih
  | select j bs hj dms ih => exact select j bs hj ⟨dms⟩ ih

/-- An empty buffer is well-typed iff the environment is empty and the endpoint types agree. -/
theorem hasBufType_nil_iff (Γ : GVEnv Name Label) (S' S : GVSessionType Label) :
    HasBufType Γ [] S' S ↔ Γ = ∅ ∧ S' = S := by
  constructor
  · rintro ⟨d⟩
    have h : ∀ {ms}, BufDeriv Γ ms S' S → ms = [] → Γ = ∅ ∧ S' = S := by
      intro ms d hms
      cases d with
      | empty => exact ⟨rfl, rfl⟩
      | send => simp at hms
      | select => simp at hms
    exact h d rfl
  · rintro ⟨rfl, rfl⟩; exact HasBufType.empty S'

end BufTypingAPI

/-! ### Configuration Typing -/

/-- Proof-relevant configuration typing derivations `Γ ⊢C^φ C : T` (`f:gvType`, bottom),
tracking the presence of the unique main thread via `φ : Marker`. -/
inductive ConfDeriv {Name : Type u} {Label : Type v} [DecidableEq Name] :
    GVEnv Name Label → Marker → Conf Name Label → GVType Label → Type (max u v)
  /-- `T-Main`: `Γ ⊢M M : T` yields `Γ ⊢C^◆ (◆ M) : T`. -/
  | main {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
      (d : TermDeriv Γ M T) : ConfDeriv Γ .main (.thread .main M) T
  /-- `T-Child`: `Γ ⊢M M : 1` yields `Γ ⊢C^◇ (◇ M) : 1`. -/
  | child {Γ : GVEnv Name Label} {M : Term Name Label}
      (d : TermDeriv Γ M .unit) : ConfDeriv Γ .child (.thread .child M) .unit
  /-- `T-ParL`: `Γ ⊢C^◇ C : 1`, `Δ ⊢C^φ D : T`, and `◇ + φ = φ'` yield
  `Γ, Δ ⊢C^φ' (C ∥ D) : T`. -/
  | parL {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
      (hadd : Marker.Add .child φ φ') {C D : Conf Name Label} {T : GVType Label}
      (dC : ConfDeriv Γ .child C .unit) (dD : ConfDeriv Δ φ D T) :
      ConfDeriv (Γ ∪ Δ) φ' (.par C D) T
  /-- `T-ParR`: `Γ ⊢C^φ C : T`, `Δ ⊢C^◇ D : 1`, and `φ + ◇ = φ'` yield
  `Γ, Δ ⊢C^φ' (C ∥ D) : T`. -/
  | parR {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
      (hadd : Marker.Add φ .child φ') {C D : Conf Name Label} {T : GVType Label}
      (dC : ConfDeriv Γ φ C T) (dD : ConfDeriv Δ .child D .unit) :
      ConfDeriv (Γ ∪ Δ) φ' (.par C D) T
  /-- `T-Res`: `Γ ⊢B [m⃗] : S' > S` and `Δ, x : S', y : dual(S) ⊢C^φ C : T` yield
  `Γ, Δ ⊢C^φ ν(x[m⃗⟩y) C : T`. -/
  | res {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name) (hxy : x ≠ y)
      (hxΓ : x ∉ Γ) (hyΓ : y ∉ Γ) (hxΔ : x ∉ Δ) (hyΔ : y ∉ Δ)
      {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
      {C : Conf Name Label} {T : GVType Label} (dB : BufDeriv Γ ms S' S)
      (dC : ConfDeriv ((Δ.insert x (.session S')).insert y (.session S.dual)) φ C T) :
      ConfDeriv (Γ ∪ Δ) φ (.res x y ms C) T
  /-- `T-ResBuf`: `Γ, y : dual(S) ⊢B [m⃗] : S' > S` and `Δ, x : S' ⊢C^φ C : T` yield
  `Γ, Δ ⊢C^φ ν(x[m⃗⟩y) C : T`. -/
  | resBuf {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name) (hxy : x ≠ y)
      (hxΓ : x ∉ Γ) (hyΓ : y ∉ Γ) (hxΔ : x ∉ Δ) (hyΔ : y ∉ Δ)
      {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
      {C : Conf Name Label} {T : GVType Label}
      (dB : BufDeriv (Γ.insert y (.session S.dual)) ms S' S)
      (dC : ConfDeriv (Δ.insert x (.session S')) φ C T) : ConfDeriv (Γ ∪ Δ) φ (.res x y ms C) T
  /-- `T-ConfSub`: `Γ, x : T ⊢C^φ C : U` and `Δ ⊢M M : T` yield
  `Γ, Δ ⊢C^φ C⦃M/x⦄ : U`. -/
  | confSub {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name) (hxΓ : x ∉ Γ)
      (hxΔ : x ∉ Δ) {C : Conf Name Label} {M : Term Name Label} {φ : Marker}
      {T U : GVType Label} (dC : ConfDeriv (Γ.insert x T) φ C U) (dM : TermDeriv Δ M T) :
      ConfDeriv (Γ ∪ Δ) φ (.esub C M x) U

/-- Propositional Concurrent GV configuration typing judgment `Γ ⊢C^φ C : T`. -/
def HasConfType {Name : Type u} {Label : Type v} [DecidableEq Name]
    (Γ : GVEnv Name Label) (φ : Marker) (C : Conf Name Label) (T : GVType Label) : Prop :=
  Nonempty (ConfDeriv Γ φ C T)

section ConfTypingAPI

variable {Name : Type u} {Label : Type v} [DecidableEq Name]

/-- Definitional unfolding of `ConcurrentGV.HasConfType`. -/
theorem hasConfType_def (Γ : GVEnv Name Label) (φ : Marker) (C : Conf Name Label)
    (T : GVType Label) :
    HasConfType Γ φ C T = Nonempty (ConfDeriv Γ φ C T) := by rw [HasConfType]

/-- Characterization of `ConcurrentGV.HasConfType` as nonemptiness of `ConfDeriv`. -/
@[simp] theorem hasConfType_iff (Γ : GVEnv Name Label) (φ : Marker) (C : Conf Name Label)
    (T : GVType Label) :
    HasConfType Γ φ C T ↔ Nonempty (ConfDeriv Γ φ C T) := by rw [hasConfType_def]

/-- Constructor lemma for `HasConfType` corresponding to `T-Main`. -/
theorem HasConfType.main {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (h : HasTermType Γ M T) : HasConfType Γ .main (.thread .main M) T := h.elim fun d ↦ ⟨.main d⟩

/-- Constructor lemma for `HasConfType` corresponding to `T-Child`. -/
theorem HasConfType.child {Γ : GVEnv Name Label} {M : Term Name Label}
    (h : HasTermType Γ M .unit) : HasConfType Γ .child (.thread .child M) .unit :=
  h.elim fun d ↦ ⟨.child d⟩

/-- Constructor lemma for `HasConfType` corresponding to `T-ParL`. -/
theorem HasConfType.parL {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
    (hadd : Marker.Add .child φ φ') {C D : Conf Name Label} {T : GVType Label}
    (hC : HasConfType Γ .child C .unit) (hD : HasConfType Δ φ D T) :
    HasConfType (Γ ∪ Δ) φ' (.par C D) T :=
  hC.elim fun dC ↦ hD.elim fun dD ↦ ⟨.parL hdisj hadd dC dD⟩

/-- Constructor lemma for `HasConfType` corresponding to `T-ParR`. -/
theorem HasConfType.parR {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
    (hadd : Marker.Add φ .child φ') {C D : Conf Name Label} {T : GVType Label}
    (hC : HasConfType Γ φ C T) (hD : HasConfType Δ .child D .unit) :
    HasConfType (Γ ∪ Δ) φ' (.par C D) T :=
  hC.elim fun dC ↦ hD.elim fun dD ↦ ⟨.parR hdisj hadd dC dD⟩

/-- Constructor lemma for `HasConfType` corresponding to `T-Res`. -/
theorem HasConfType.res {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name)
    (hxy : x ≠ y) (hxΓ : x ∉ Γ) (hyΓ : y ∉ Γ) (hxΔ : x ∉ Δ) (hyΔ : y ∉ Δ)
    {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
    {C : Conf Name Label} {T : GVType Label} (hB : HasBufType Γ ms S' S)
    (hC : HasConfType ((Δ.insert x (.session S')).insert y (.session S.dual)) φ C T) :
    HasConfType (Γ ∪ Δ) φ (.res x y ms C) T :=
  hB.elim fun dB ↦ hC.elim fun dC ↦ ⟨.res hdisj x y hxy hxΓ hyΓ hxΔ hyΔ dB dC⟩

/-- Constructor lemma for `HasConfType` corresponding to `T-ResBuf`. -/
theorem HasConfType.resBuf {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name)
    (hxy : x ≠ y) (hxΓ : x ∉ Γ) (hyΓ : y ∉ Γ) (hxΔ : x ∉ Δ) (hyΔ : y ∉ Δ)
    {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
    {C : Conf Name Label} {T : GVType Label}
    (hB : HasBufType (Γ.insert y (.session S.dual)) ms S' S)
    (hC : HasConfType (Δ.insert x (.session S')) φ C T) :
    HasConfType (Γ ∪ Δ) φ (.res x y ms C) T :=
  hB.elim fun dB ↦ hC.elim fun dC ↦ ⟨.resBuf hdisj x y hxy hxΓ hyΓ hxΔ hyΔ dB dC⟩

/-- Constructor lemma for `HasConfType` corresponding to `T-ConfSub`. -/
theorem HasConfType.confSub {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name)
    (hxΓ : x ∉ Γ) (hxΔ : x ∉ Δ) {C : Conf Name Label} {M : Term Name Label} {φ : Marker}
    {T U : GVType Label} (hC : HasConfType (Γ.insert x T) φ C U) (hM : HasTermType Δ M T) :
    HasConfType (Γ ∪ Δ) φ (.esub C M x) U :=
  hC.elim fun dC ↦ hM.elim fun dM ↦ ⟨.confSub hdisj x hxΓ hxΔ dC dM⟩

/-- Induction principle for the propositional configuration typing judgment `HasConfType`. -/
theorem HasConfType.ind
    {motive : GVEnv Name Label → Marker → Conf Name Label → GVType Label → Prop}
    (main : ∀ {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label},
      HasTermType Γ M T → motive Γ .main (.thread .main M) T)
    (child : ∀ {Γ : GVEnv Name Label} {M : Term Name Label},
      HasTermType Γ M .unit → motive Γ .child (.thread .child M) .unit)
    (parL : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
      (_hadd : Marker.Add .child φ φ') {C D : Conf Name Label} {T : GVType Label},
      HasConfType Γ .child C .unit → HasConfType Δ φ D T →
      motive Γ .child C .unit → motive Δ φ D T → motive (Γ ∪ Δ) φ' (.par C D) T)
    (parR : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
      (_hadd : Marker.Add φ .child φ') {C D : Conf Name Label} {T : GVType Label},
      HasConfType Γ φ C T → HasConfType Δ .child D .unit →
      motive Γ φ C T → motive Δ .child D .unit → motive (Γ ∪ Δ) φ' (.par C D) T)
    (res : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) (x y : Name) (_hxy : x ≠ y)
      (_hxΓ : x ∉ Γ) (_hyΓ : y ∉ Γ) (_hxΔ : x ∉ Δ) (_hyΔ : y ∉ Δ)
      {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
      {C : Conf Name Label} {T : GVType Label}, HasBufType Γ ms S' S →
      HasConfType ((Δ.insert x (.session S')).insert y (.session S.dual)) φ C T →
      motive ((Δ.insert x (.session S')).insert y (.session S.dual)) φ C T →
      motive (Γ ∪ Δ) φ (.res x y ms C) T)
    (resBuf : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) (x y : Name) (_hxy : x ≠ y)
      (_hxΓ : x ∉ Γ) (_hyΓ : y ∉ Γ) (_hxΔ : x ∉ Δ) (_hyΔ : y ∉ Δ)
      {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
      {C : Conf Name Label} {T : GVType Label},
      HasBufType (Γ.insert y (.session S.dual)) ms S' S →
      HasConfType (Δ.insert x (.session S')) φ C T →
      motive (Δ.insert x (.session S')) φ C T → motive (Γ ∪ Δ) φ (.res x y ms C) T)
    (confSub : ∀ {Γ Δ : GVEnv Name Label} (_hdisj : Γ.Disjoint Δ) (x : Name) (_hxΓ : x ∉ Γ)
      (_hxΔ : x ∉ Δ) {C : Conf Name Label} {M : Term Name Label} {φ : Marker}
      {T U : GVType Label}, HasConfType (Γ.insert x T) φ C U → HasTermType Δ M T →
      motive (Γ.insert x T) φ C U → motive (Γ ∪ Δ) φ (.esub C M x) U)
    {Γ : GVEnv Name Label} {φ : Marker} {C : Conf Name Label} {T : GVType Label}
    (h : HasConfType Γ φ C T) : motive Γ φ C T := by
  rcases h with ⟨d⟩
  induction d with
  | main dM => exact main ⟨dM⟩
  | child dM => exact child ⟨dM⟩
  | parL hdisj hadd dC dD ihC ihD => exact parL hdisj hadd ⟨dC⟩ ⟨dD⟩ ihC ihD
  | parR hdisj hadd dC dD ihC ihD => exact parR hdisj hadd ⟨dC⟩ ⟨dD⟩ ihC ihD
  | res hdisj x y hxy hxΓ hyΓ hxΔ hyΔ dB dC ihC =>
    exact res hdisj x y hxy hxΓ hyΓ hxΔ hyΔ ⟨dB⟩ ⟨dC⟩ ihC
  | resBuf hdisj x y hxy hxΓ hyΓ hxΔ hyΔ dB dC ihC =>
    exact resBuf hdisj x y hxy hxΓ hyΓ hxΔ hyΔ ⟨dB⟩ ⟨dC⟩ ihC
  | confSub hdisj x hxΓ hxΔ dC dM ihC => exact confSub hdisj x hxΓ hxΔ ⟨dC⟩ ⟨dM⟩ ihC

/-- Any typing derivation for a single marked thread `.thread ψ M` has judgment marker `φ = ψ`. -/
theorem ConfDeriv.thread_marker_eq {Γ : GVEnv Name Label} {φ ψ : Marker}
    {M : Term Name Label} {T : GVType Label} (d : ConfDeriv Γ φ (.thread ψ M) T) : φ = ψ := by
  have h : ∀ {C}, ConfDeriv Γ φ C T → C = .thread ψ M → φ = ψ := by
    intro C d hC; cases d <;> cases hC <;> rfl
  exact h d rfl

/-- Any propositional typing judgment for `.thread ψ M` has judgment marker `φ = ψ`. -/
theorem HasConfType.thread_marker_eq {Γ : GVEnv Name Label} {φ ψ : Marker}
    {M : Term Name Label} {T : GVType Label} (h : HasConfType Γ φ (.thread ψ M) T) : φ = ψ :=
  h.elim fun d ↦ d.thread_marker_eq

/-- No parallel composition of two main threads is typable under any environment or marker. -/
theorem HasConfType.not_par_main_main (Γ : GVEnv Name Label) (φ : Marker)
    (M₁ M₂ : Term Name Label) (T : GVType Label) :
    ¬ HasConfType Γ φ (.par (.thread .main M₁) (.thread .main M₂)) T := by
  rintro ⟨d⟩
  have h : ∀ {C}, ConfDeriv Γ φ C T → C = .par (.thread .main M₁) (.thread .main M₂) → False := by
    intro C d hC
    cases d with
    | parL _ _ dC _ => cases hC; exact absurd dC.thread_marker_eq (by decide)
    | parR _ _ _ dD => cases hC; exact absurd dD.thread_marker_eq (by decide)
    | main | child | res | resBuf | confSub => cases hC
  exact h d rfl

end ConfTypingAPI

/-! ### Non-Vacuity and Negative Witnesses -/

section Witnesses

private lemma disjoint_empty_left {Name : Type u} {Label : Type v} (Γ : GVEnv Name Label) :
    (∅ : GVEnv Name Label).Disjoint Γ := fun _ h _ ↦ Finmap.notMem_empty h

private lemma disjoint_empty_right {Name : Type u} {Label : Type v} (Γ : GVEnv Name Label) :
    Γ.Disjoint (∅ : GVEnv Name Label) := fun _ _ h ↦ Finmap.notMem_empty h

private lemma empty_union_eq {Name : Type u} {Label : Type v} [DecidableEq Name]
    (Γ : GVEnv Name Label) : (∅ : GVEnv Name Label) ∪ Γ = Γ := Finmap.ext_lookup fun _ ↦ by simp

private lemma union_empty_eq {Name : Type u} {Label : Type v} [DecidableEq Name]
    (Γ : GVEnv Name Label) : Γ ∪ (∅ : GVEnv Name Label) = Γ :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y ∈ Γ <;> simp [h, Finmap.lookup_eq_none.mpr]

private lemma insert_empty_eq_singleton {Name : Type u} {Label : Type v} [DecidableEq Name]
    (x : Name) (T : GVType Label) : ((∅ : GVEnv Name Label).insert x T) = Finmap.singleton x T :=
  Finmap.ext_lookup fun y ↦ by
    by_cases h : y = x <;> [subst h; skip] <;> simp [Finmap.lookup_eq_none.mpr, *]

/-- Non-vacuity witness: over any name and label alphabets, there exists a closed nontrivial
configuration distinct from `.thread .main .unit` typed at `HasConfType ∅ .main C .unit`. -/
theorem exists_hasConfType_nontrivial {Name : Type u} {Label : Type v} [DecidableEq Name] :
    ∃ C : Conf Name Label,
      HasConfType (∅ : GVEnv Name Label) .main C .unit ∧
        C ≠ .thread .main .unit ∧ C.fn = ∅ := by
  refine ⟨.thread .main (.spawn (.pair .unit .unit)), ?_, (fun h ↦ by cases h), by simp⟩
  rw [← empty_union_eq (∅ : GVEnv Name Label)]
  exact .main (.spawn (.pair (disjoint_empty_left _) .unit .unit))

/-- Non-vacuity witness exercising buffered restriction, buffer send typing, parallel composition,
and session duality: whenever `Name` is nontrivial, there exists a closed non-thread configuration
typed at `HasConfType ∅ .main C .unit`. -/
theorem exists_hasConfType_buffered_res {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Nontrivial Name] :
    ∃ C : Conf Name Label,
      HasConfType (∅ : GVEnv Name Label) .main C .unit ∧
        (∀ φ M, C ≠ .thread φ M) ∧ C.fn = ∅ := by
  rcases exists_pair_ne Name with ⟨x, y, hxy⟩
  let S' : GVSessionType Label := .sessEnd
  let S : GVSessionType Label := .send .unit .sessEnd
  let C : Conf Name Label :=
    .res x y [.term .unit]
      (.par (.thread .main (.letPair x y (.recv (.var y)) (.var x))) (.thread .child .unit))
  refine ⟨C, ?_, (fun φ M h ↦ by simp [C] at h), ?_⟩
  · have hB : HasBufType (∅ : GVEnv Name Label) [.term .unit] S' S := by
      rw [← empty_union_eq (∅ : GVEnv Name Label)]
      exact .send (disjoint_empty_left _) .unit (.empty S')
    have hMain : HasConfType (Finmap.singleton y (.session S.dual)) .main
        (.thread .main (.letPair x y (.recv (.var y)) (.var x))) .unit := by
      refine .main ?_
      have hrecv : HasTermType (Finmap.singleton y (.session S.dual)) (.recv (.var y))
          (.prod .unit (.session .sessEnd)) := by
        simpa [S] using HasTermType.recv (.var y (.session (.recv .unit .sessEnd)))
      have hbody : HasTermType
          (((∅ : GVEnv Name Label).insert x .unit).insert y (.session .sessEnd))
          (.var x) .unit := by
        have hyx : y ∉ (Finmap.singleton x (.unit : GVType Label) : GVEnv Name Label) := by
          simp [Finmap.mem_singleton, hxy.symm]
        rw [insert_empty_eq_singleton]; exact HasTermType.endL y hyx (.var x .unit)
      rw [← union_empty_eq (Finmap.singleton y (.session S.dual))]
      exact .split (disjoint_empty_right _) x y hxy Finmap.notMem_empty
        Finmap.notMem_empty hrecv hbody
    have hChild : HasConfType (Finmap.singleton x (.session S')) .child
        (.thread .child .unit) .unit := by
      rw [← insert_empty_eq_singleton]
      exact .child (HasTermType.endL x Finmap.notMem_empty .unit)
    have hdisj : (Finmap.singleton y (.session S.dual) : GVEnv Name Label).Disjoint
        (Finmap.singleton x (.session S')) := by
      intro k hk1 hk2
      simp only [Finmap.mem_singleton] at hk1 hk2
      exact hxy (hk2.symm.trans hk1)
    have hPar : HasConfType
        (((∅ : GVEnv Name Label).insert x (.session S')).insert y (.session S.dual)) .main
        (.par (.thread .main (.letPair x y (.recv (.var y)) (.var x))) (.thread .child .unit))
        .unit := by
      have heq : (Finmap.singleton y (.session S.dual) : GVEnv Name Label) ∪
            Finmap.singleton x (.session S') =
          ((∅ : GVEnv Name Label).insert x (.session S')).insert y (.session S.dual) := by
        refine Finmap.ext_lookup fun k ↦ ?_
        rcases eq_or_ne k y with rfl | hky
        · rw [Finmap.lookup_union_left (by simp)]; simp
        rcases eq_or_ne k x with rfl | hkx
        · rw [Finmap.lookup_union_right (by simp [hxy])]
          simp [Finmap.lookup_insert_of_ne, hxy]
        rw [Finmap.lookup_union_right (by simp [hky])]
        simp [Finmap.lookup_insert_of_ne, hky, hkx, Finmap.lookup_eq_none.mpr]
      rw [← heq]; exact .parR hdisj .main_child hMain hChild
    rw [← empty_union_eq (∅ : GVEnv Name Label)]
    exact .res (disjoint_empty_left _) x y hxy Finmap.notMem_empty Finmap.notMem_empty
      Finmap.notMem_empty Finmap.notMem_empty hB hPar
  · simp only [C, Conf.fn_res, Conf.fn_par, Conf.fn_thread, Term.fn_letPair, Term.fn_recv,
      Term.fn_var, Term.fn_unit, List.foldr_cons, Msg.fn_term, List.foldr_nil, Finset.empty_union,
      Finset.union_empty]
    ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
    tauto

/-- Negative witness: parallel composition of two main threads fails configuration typing,
enforcing uniqueness of the main thread marker `◆`. -/
theorem exists_not_hasConfType_two_main {Name : Type u} {Label : Type v} [DecidableEq Name] :
    ¬ HasConfType (∅ : GVEnv Name Label) .main
      (.par (.thread .main .unit) (.thread .main .unit)) .unit :=
  HasConfType.not_par_main_main ∅ .main .unit .unit .unit

end Witnesses

end ConcurrentGV
