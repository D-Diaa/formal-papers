module

public import PaperLib.Logic.NonClassical.Subintuitionistic.Syntax
public import Mathlib.Basic.Rel

/-!
# Rooted Subintuitionistic Kripke Semantics, Hilbert Calculus $\mathsf{F}$, and Correspondence

Formalizes rooted subintuitionistic Kripke frames $\mathfrak{F} = \langle W, g, R \rangle$ with an
omniscient root (`RootedFrame`), relational forcing on full intuitionistic syntax (`IntFormula`)
and on the implicational (`Subintuitionistic.ImpFormula`) and implication–conjunction
(`Subintuitionistic.ImpConjFormula`) fragments, persistence heredity, canonical root adjunction
(`RootedFrame.withRoot`), the Hilbert calculus $\mathsf{F}$ and its extensions (`FTheorem`,
`FProvable`), soundness, bidirectional Kripke frame correspondence for $(R)$, $(T_1)$, $(T_2)$,
$(P)$, $(P_T)$, and syntactic interderivability of $(T_1) \leftrightarrow (T_2)$ and
$(P_T) \leftrightarrow (T_2) + (P)$.

## Main declarations

- `Subintuitionistic.RootedFrame`, `Subintuitionistic.RootedFrame.IsRefl`,
  `Subintuitionistic.RootedFrame.IsTrans`, `Subintuitionistic.RootedFrame.IsPersistent`,
  `Subintuitionistic.RootedFrame.withRoot`, `Subintuitionistic.RootedFrame.withRootVal`.
- `IntFormula.relForces`, `IntFormula.SubForces`, `IntFormula.SubTrueIn`,
  `IntFormula.SubFrameValid`, `IntFormula.SubKripkeEntails`,
  `Subintuitionistic.ImpFormula.SubForces`, `Subintuitionistic.ImpConjFormula.SubForces`,
  `IntFormula.relForces.mono`, `IntFormula.subForces_withRoot_some_iff`.
- `Subintuitionistic.FTheorem`, `Subintuitionistic.FProvable`, `Subintuitionistic.axR`,
  `Subintuitionistic.axP`, `Subintuitionistic.axT1`, `Subintuitionistic.axT2`,
  `Subintuitionistic.axPT`, `Subintuitionistic.fExtR`, `Subintuitionistic.fExtP`,
  `Subintuitionistic.fExtT1`, `Subintuitionistic.fExtT2`, `Subintuitionistic.fExtPT`,
  `Subintuitionistic.fExtFRT`, `Subintuitionistic.fExtFRP`.
- `Subintuitionistic.FTheorem.trueIn`, `Subintuitionistic.FProvable.entails`,
  `Subintuitionistic.frameValid_axR_iff_isRefl`,
  `Subintuitionistic.frameValid_axT1_iff_isTrans`,
  `Subintuitionistic.frameValid_axT2_iff_isTrans`,
  `Subintuitionistic.trueIn_axP_iff_isPersistent`,
  `Subintuitionistic.isPersistent_of_trueIn_axPT`,
  `Subintuitionistic.forces_mono_of_trueIn_axPT`,
  `Subintuitionistic.fTheorem_t1_iff_t2`, `Subintuitionistic.fTheorem_pt_iff_t2_p`.
-/

@[expose] public section

universe u v w

namespace Subintuitionistic

/-! ### Rooted Subintuitionistic Kripke Frames and Root Adjunction -/

/-- A rooted subintuitionistic Kripke frame $\langle W, g, R \rangle$ with an omniscient root
`root : W` accessing every world in `W`. -/
@[ext]
structure RootedFrame (W : Type w) where
  /-- Designated omniscient root world `g : W`. -/
  root : W
  /-- Accessibility relation `R : SetRel W W`. -/
  rel : SetRel W W
  /-- Omniscience of the root: `(root, w) ∈ rel` for every `w : W`. -/
  root_rel : ∀ w : W, (root, w) ∈ rel

namespace RootedFrame

section Basic

variable {P : Type u} {W : Type w}

/-- Every rooted frame over an inhabited carrier has a default frame with universal relation. -/
instance instInhabited [Inhabited W] : Inhabited (RootedFrame W) :=
  ⟨⟨default, (Set.univ : SetRel W W), fun _ ↦ trivial⟩⟩

/-- The underlying world type of any rooted frame is nonempty (inhabited by `F.root`). -/
theorem nonempty (F : RootedFrame W) : Nonempty W := ⟨F.root⟩

/-- A rooted frame `F` is reflexive when `(w, w) ∈ F.rel` for every `w : W`. -/
def IsRefl (F : RootedFrame W) : Prop := ∀ w : W, (w, w) ∈ F.rel

/-- Definitional unfolding of `RootedFrame.IsRefl`. -/
lemma isRefl_def (F : RootedFrame W) : F.IsRefl = ∀ w : W, (w, w) ∈ F.rel := rfl

/-- Characterization of `RootedFrame.IsRefl`. -/
@[simp, grind =]
theorem isRefl_iff {F : RootedFrame W} : F.IsRefl ↔ ∀ w : W, (w, w) ∈ F.rel := Iff.rfl

/-- A rooted frame `F` is transitive when `(w, v) ∈ F.rel` and `(v, u) ∈ F.rel` imply
`(w, u) ∈ F.rel`. -/
def IsTrans (F : RootedFrame W) : Prop :=
  ∀ ⦃w v u : W⦄, (w, v) ∈ F.rel → (v, u) ∈ F.rel → (w, u) ∈ F.rel

/-- Definitional unfolding of `RootedFrame.IsTrans`. -/
lemma isTrans_def (F : RootedFrame W) :
    F.IsTrans = ∀ ⦃w v u : W⦄, (w, v) ∈ F.rel → (v, u) ∈ F.rel → (w, u) ∈ F.rel := rfl

/-- Characterization of `RootedFrame.IsTrans`. -/
@[simp, grind =]
theorem isTrans_iff {F : RootedFrame W} :
    F.IsTrans ↔ ∀ ⦃w v u : W⦄, (w, v) ∈ F.rel → (v, u) ∈ F.rel → (w, u) ∈ F.rel := Iff.rfl

/-- A valuation `V : P → Set W` is persistent on `F` when each `V p` is upward closed under
`F.rel`. -/
def IsPersistent (F : RootedFrame W) (V : P → Set W) : Prop :=
  ∀ ⦃p : P⦄ ⦃w v : W⦄, w ∈ V p → (w, v) ∈ F.rel → v ∈ V p

/-- Definitional unfolding of `RootedFrame.IsPersistent`. -/
lemma isPersistent_def (F : RootedFrame W) (V : P → Set W) :
    F.IsPersistent V = ∀ ⦃p : P⦄ ⦃w v : W⦄, w ∈ V p → (w, v) ∈ F.rel → v ∈ V p := rfl

/-- Characterization of `RootedFrame.IsPersistent`. -/
@[simp, grind =]
theorem isPersistent_iff {F : RootedFrame W} {V : P → Set W} :
    F.IsPersistent V ↔ ∀ ⦃p : P⦄ ⦃w v : W⦄, w ∈ V p → (w, v) ∈ F.rel → v ∈ V p := Iff.rfl

end Basic

section RootAdjunction

variable {P : Type u} {W₀ : Type w}

/-- Accessibility relation on `Option W₀` adjoining an omniscient root `none` with no incoming
edges from `some _`. -/
def withRootRel (R₀ : SetRel W₀ W₀) : SetRel (Option W₀) (Option W₀) :=
  {p | match p.1, p.2 with
    | none, _ => True
    | some w₀, some v₀ => (w₀, v₀) ∈ R₀
    | some _, none => False}

/-- Definitional unfolding of `RootedFrame.withRootRel`. -/
lemma withRootRel_def (R₀ : SetRel W₀ W₀) :
    withRootRel R₀ = {p | match p.1, p.2 with
      | none, _ => True
      | some w₀, some v₀ => (w₀, v₀) ∈ R₀
      | some _, none => False} := rfl

/-- Every world in `Option W₀` is accessible from `none` under `withRootRel R₀`. -/
@[simp]
lemma mem_withRootRel_none (R₀ : SetRel W₀ W₀) (x : Option W₀) :
    (none, x) ∈ withRootRel R₀ := trivial

/-- Accessibility between `some w₀` and `some v₀` in `withRootRel R₀` coincides with `R₀`. -/
@[simp, grind =]
lemma mem_withRootRel_some_some (R₀ : SetRel W₀ W₀) (w₀ v₀ : W₀) :
    (some w₀, some v₀) ∈ withRootRel R₀ ↔ (w₀, v₀) ∈ R₀ := Iff.rfl

/-- No world `some w₀` accesses the adjoined root `none` in `withRootRel R₀`. -/
@[simp]
lemma not_mem_withRootRel_some_none (R₀ : SetRel W₀ W₀) (w₀ : W₀) :
    (some w₀, none) ∉ withRootRel R₀ := id

/-- Adjoining an omniscient root `none` to an arbitrary relational frame `(W₀, R₀)`. -/
def withRoot (R₀ : SetRel W₀ W₀) : RootedFrame (Option W₀) where
  root := none
  rel := withRootRel R₀
  root_rel x := mem_withRootRel_none R₀ x

/-- Root world of `RootedFrame.withRoot R₀` is `none`. -/
@[simp, grind =]
lemma withRoot_root (R₀ : SetRel W₀ W₀) : (withRoot R₀).root = none := rfl

/-- Relation of `RootedFrame.withRoot R₀` is `withRootRel R₀`. -/
@[simp, grind =]
lemma withRoot_rel (R₀ : SetRel W₀ W₀) : (withRoot R₀).rel = withRootRel R₀ := rfl

/-- Valuation on `Option W₀` extending `V₀ : P → Set W₀` with falsity at `none`. -/
def withRootVal (V₀ : P → Set W₀) (p : P) : Set (Option W₀) :=
  {x | ∃ w₀ : W₀, x = some w₀ ∧ w₀ ∈ V₀ p}

/-- Definitional unfolding of `RootedFrame.withRootVal`. -/
lemma withRootVal_def (V₀ : P → Set W₀) (p : P) :
    withRootVal V₀ p = {x | ∃ w₀ : W₀, x = some w₀ ∧ w₀ ∈ V₀ p} := rfl

/-- The adjoined root `none` satisfies no propositional variables under `withRootVal V₀`. -/
@[simp]
lemma not_none_mem_withRootVal (V₀ : P → Set W₀) (p : P) :
    none ∉ withRootVal V₀ p := by
  rintro ⟨_, h, _⟩; cases h

/-- At `some w₀`, membership in `withRootVal V₀ p` coincides with `w₀ ∈ V₀ p`. -/
@[simp, grind =]
lemma some_mem_withRootVal_iff (V₀ : P → Set W₀) (p : P) (w₀ : W₀) :
    some w₀ ∈ withRootVal V₀ p ↔ w₀ ∈ V₀ p :=
  ⟨fun ⟨_, h, hw⟩ ↦ Option.some.inj h ▸ hw, fun hw ↦ ⟨w₀, rfl, hw⟩⟩

/-- `withRoot R₀` is reflexive if and only if `R₀` is reflexive on `W₀`. -/
theorem isRefl_withRoot_iff {R₀ : SetRel W₀ W₀} :
    (withRoot R₀).IsRefl ↔ ∀ w₀ : W₀, (w₀, w₀) ∈ R₀ := by
  refine ⟨fun h w₀ ↦ h (some w₀), fun h x ↦ ?_⟩
  cases x with
  | none => exact mem_withRootRel_none R₀ none
  | some w₀ => exact h w₀

/-- `withRoot R₀` preserves reflexivity of `R₀`. -/
theorem isRefl_withRoot {R₀ : SetRel W₀ W₀} (h : ∀ w₀ : W₀, (w₀, w₀) ∈ R₀) :
    (withRoot R₀).IsRefl :=
  isRefl_withRoot_iff.mpr h

/-- `withRoot R₀` is transitive if and only if `R₀` is transitive on `W₀`. -/
theorem isTrans_withRoot_iff {R₀ : SetRel W₀ W₀} :
    (withRoot R₀).IsTrans ↔
      ∀ ⦃w₀ v₀ u₀ : W₀⦄, (w₀, v₀) ∈ R₀ → (v₀, u₀) ∈ R₀ → (w₀, u₀) ∈ R₀ := by
  refine ⟨fun h w₀ v₀ u₀ hwv hvu ↦ h (w := some w₀) (v := some v₀) (u := some u₀) hwv hvu, ?_⟩
  intro h x y z hxy hyz
  cases x with
  | none => exact mem_withRootRel_none R₀ z
  | some w₀ =>
    cases y with
    | none => exact False.elim hxy
    | some v₀ =>
      cases z with
      | none => exact False.elim hyz
      | some u₀ => exact h hxy hyz

/-- `withRoot R₀` preserves transitivity of `R₀`. -/
theorem isTrans_withRoot {R₀ : SetRel W₀ W₀}
    (h : ∀ ⦃w₀ v₀ u₀ : W₀⦄, (w₀, v₀) ∈ R₀ → (v₀, u₀) ∈ R₀ → (w₀, u₀) ∈ R₀) :
    (withRoot R₀).IsTrans :=
  isTrans_withRoot_iff.mpr h

/-- `withRootVal V₀` is persistent on `withRoot R₀` if and only if `V₀` is upward closed under
`R₀`. -/
theorem isPersistent_withRoot_iff {R₀ : SetRel W₀ W₀} {V₀ : P → Set W₀} :
    (withRoot R₀).IsPersistent (withRootVal V₀) ↔
      ∀ ⦃p : P⦄ ⦃w₀ v₀ : W₀⦄, w₀ ∈ V₀ p → (w₀, v₀) ∈ R₀ → v₀ ∈ V₀ p := by
  refine ⟨fun h p w₀ v₀ hw hwv ↦ ?_, fun h p x y hx hxy ↦ ?_⟩
  · exact (some_mem_withRootVal_iff V₀ p v₀).mp
      (h ((some_mem_withRootVal_iff V₀ p w₀).mpr hw) hwv)
  · rcases hx with ⟨w₀, rfl, hw₀⟩
    cases y with
    | none => exact False.elim hxy
    | some v₀ => exact (some_mem_withRootVal_iff V₀ p v₀).mpr (h hw₀ hxy)

/-- `withRootVal V₀` preserves persistence of `V₀` under `R₀`. -/
theorem isPersistent_withRoot {R₀ : SetRel W₀ W₀} {V₀ : P → Set W₀}
    (h : ∀ ⦃p : P⦄ ⦃w₀ v₀ : W₀⦄, w₀ ∈ V₀ p → (w₀, v₀) ∈ R₀ → v₀ ∈ V₀ p) :
    (withRoot R₀).IsPersistent (withRootVal V₀) :=
  isPersistent_withRoot_iff.mpr h

end RootAdjunction

end RootedFrame

end Subintuitionistic

/-! ### Relational and Rooted Subintuitionistic Forcing -/

namespace IntFormula

section RelationalForcing

variable {P : Type u} {Q : Type v} {W : Type w}

/-- Subintuitionistic Kripke forcing relation `relForces R V w φ` on an arbitrary binary relation
`R : SetRel W W` and valuation `V : P → Set W`. -/
def relForces (R : SetRel W W) (V : P → Set W) : W → IntFormula P → Prop
  | w, var p => w ∈ V p
  | _, bot => False
  | w, and φ ψ => relForces R V w φ ∧ relForces R V w ψ
  | w, or φ ψ => relForces R V w φ ∨ relForces R V w ψ
  | w, imp φ ψ => ∀ ⦃v : W⦄, (w, v) ∈ R → relForces R V v φ → relForces R V v ψ

/-- Definitional unfolding of `IntFormula.relForces`. -/
lemma relForces_def (R : SetRel W W) (V : P → Set W) (w : W) (φ : IntFormula P) :
    relForces R V w φ = match φ with
      | var p => w ∈ V p
      | bot => False
      | and a b => relForces R V w a ∧ relForces R V w b
      | or a b => relForces R V w a ∨ relForces R V w b
      | imp a b => ∀ ⦃v : W⦄, (w, v) ∈ R → relForces R V v a → relForces R V v b := by
  cases φ <;> rfl

/-- Atomic clause of `relForces`. -/
@[simp, grind =] lemma relForces_var (R : SetRel W W) (V : P → Set W) (w : W) (p : P) :
    relForces R V w (var p) ↔ w ∈ V p := Iff.rfl

/-- Falsum `bot` is never forced in `relForces`. -/
@[simp] lemma relForces_bot (R : SetRel W W) (V : P → Set W) (w : W) :
    ¬ relForces R V w (bot : IntFormula P) := id

/-- Conjunction clause of `relForces`. -/
@[simp, grind =] lemma relForces_and (R : SetRel W W) (V : P → Set W) (w : W)
    (φ ψ : IntFormula P) :
    relForces R V w (φ.and ψ) ↔ relForces R V w φ ∧ relForces R V w ψ := Iff.rfl

/-- Disjunction clause of `relForces`. -/
@[simp, grind =] lemma relForces_or (R : SetRel W W) (V : P → Set W) (w : W)
    (φ ψ : IntFormula P) :
    relForces R V w (φ.or ψ) ↔ relForces R V w φ ∨ relForces R V w ψ := Iff.rfl

/-- Implication clause of `relForces`. -/
@[simp, grind =] lemma relForces_imp (R : SetRel W W) (V : P → Set W) (w : W)
    (φ ψ : IntFormula P) :
    relForces R V w (φ.imp ψ) ↔
      ∀ ⦃v : W⦄, (w, v) ∈ R → relForces R V v φ → relForces R V v ψ := Iff.rfl

/-- Verum `IntFormula.top` is always forced under `relForces`. -/
@[simp] theorem relForces_top (R : SetRel W W) (V : P → Set W) (w : W) :
    relForces R V w (top : IntFormula P) := fun _ _ h ↦ h

/-- Subintuitionistic Kripke forcing `SubForces F V w φ` on a rooted frame `F`. -/
def SubForces (F : Subintuitionistic.RootedFrame W) (V : P → Set W) (w : W)
    (φ : IntFormula P) : Prop :=
  relForces F.rel V w φ

/-- Definitional unfolding of `IntFormula.SubForces`. -/
lemma subForces_def (F : Subintuitionistic.RootedFrame W) (V : P → Set W) (w : W)
    (φ : IntFormula P) : SubForces F V w φ = relForces F.rel V w φ := rfl

/-- Atomic clause of `SubForces`. -/
@[simp, grind =] lemma subForces_var (F : Subintuitionistic.RootedFrame W) (V : P → Set W)
    (w : W) (p : P) : SubForces F V w (var p) ↔ w ∈ V p := Iff.rfl

/-- Falsum `bot` is never forced in `SubForces`. -/
@[simp] lemma subForces_bot (F : Subintuitionistic.RootedFrame W) (V : P → Set W) (w : W) :
    ¬ SubForces F V w (bot : IntFormula P) := id

/-- Conjunction clause of `SubForces`. -/
@[simp, grind =] lemma subForces_and (F : Subintuitionistic.RootedFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    SubForces F V w (φ.and ψ) ↔ SubForces F V w φ ∧ SubForces F V w ψ := Iff.rfl

/-- Disjunction clause of `SubForces`. -/
@[simp, grind =] lemma subForces_or (F : Subintuitionistic.RootedFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    SubForces F V w (φ.or ψ) ↔ SubForces F V w φ ∨ SubForces F V w ψ := Iff.rfl

/-- Implication clause of `SubForces`. -/
@[simp, grind =] lemma subForces_imp (F : Subintuitionistic.RootedFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    SubForces F V w (φ.imp ψ) ↔
      ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v φ → SubForces F V v ψ := Iff.rfl

/-- Verum `IntFormula.top` is forced at every world of every rooted frame. -/
@[simp] theorem subForces_top (F : Subintuitionistic.RootedFrame W) (V : P → Set W) (w : W) :
    SubForces F V w (top : IntFormula P) := fun _ _ h ↦ h

/-- Renaming invariance of `SubForces`. -/
@[simp, grind =]
theorem subForces_map (f : P → Q) (F : Subintuitionistic.RootedFrame W) (V : Q → Set W) (w : W)
    (φ : IntFormula P) : SubForces F V w (φ.map f) ↔ SubForces F (V ∘ f) w φ := by
  induction φ generalizing w with
  | var _ => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [subForces_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [subForces_or, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [subForces_imp, ih₁, ih₂]

/-- Persistence heredity for `relForces` on a transitive relation with persistent valuation. -/
theorem relForces.mono {R : SetRel W W} {V : P → Set W}
    (htrans : ∀ ⦃w v u : W⦄, (w, v) ∈ R → (v, u) ∈ R → (w, u) ∈ R)
    (hpers : ∀ ⦃p : P⦄ ⦃w v : W⦄, w ∈ V p → (w, v) ∈ R → v ∈ V p)
    {φ : IntFormula P} {w v : W} (hwv : (w, v) ∈ R) (hw : relForces R V w φ) :
    relForces R V v φ := by
  induction φ generalizing w v with
  | var _ => exact hpers hw hwv
  | bot => exact hw.elim
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwv hw.1, ih₂ hwv hw.2⟩
  | or _ _ ih₁ ih₂ => exact hw.imp (ih₁ hwv) (ih₂ hwv)
  | imp _ _ _ _ => exact fun _ hvu hu ↦ hw (htrans hwv hvu) hu

/-- Persistence heredity for `SubForces` on a transitive rooted frame with persistent valuation. -/
theorem SubForces.mono {F : Subintuitionistic.RootedFrame W} {V : P → Set W}
    (htrans : F.IsTrans) (hpers : F.IsPersistent V) {φ : IntFormula P} {w v : W}
    (hwv : (w, v) ∈ F.rel) (hw : SubForces F V w φ) : SubForces F V v φ :=
  relForces.mono htrans hpers hwv hw

/-- Root adjunction preserves forcing of every formula at every original world `some w₀`. -/
theorem subForces_withRoot_some_iff {W₀ : Type w} (R₀ : SetRel W₀ W₀) (V₀ : P → Set W₀) (w₀ : W₀)
    (φ : IntFormula P) :
    SubForces (Subintuitionistic.RootedFrame.withRoot R₀)
      (Subintuitionistic.RootedFrame.withRootVal V₀) (some w₀) φ ↔ relForces R₀ V₀ w₀ φ := by
  induction φ generalizing w₀ with
  | var p => exact Subintuitionistic.RootedFrame.some_mem_withRootVal_iff V₀ p w₀
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [subForces_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [subForces_or, ih₁, ih₂]
  | imp a b ih₁ ih₂ =>
    simp only [subForces_imp, relForces_imp, Subintuitionistic.RootedFrame.withRoot_rel]
    refine ⟨fun h v₀ hwv hv₀ ↦ (ih₂ v₀).mp (h hwv ((ih₁ v₀).mpr hv₀)), fun h x hx hx₁ ↦ ?_⟩
    cases x with
    | none => exact False.elim hx
    | some v₀ => exact (ih₂ v₀).mpr (h hx ((ih₁ v₀).mp hx₁))

/-- Model truth `(F, V) ⊩ φ`: `φ` is forced at every world of `F`. -/
def SubTrueIn (F : Subintuitionistic.RootedFrame W) (V : P → Set W) (φ : IntFormula P) : Prop :=
  ∀ w : W, SubForces F V w φ

/-- Definitional unfolding of `IntFormula.SubTrueIn`. -/
lemma subTrueIn_def (F : Subintuitionistic.RootedFrame W) (V : P → Set W) (φ : IntFormula P) :
    SubTrueIn F V φ = ∀ w : W, SubForces F V w φ := rfl

/-- Characterization of `IntFormula.SubTrueIn`. -/
@[simp, grind =] theorem subTrueIn_iff {F : Subintuitionistic.RootedFrame W} {V : P → Set W}
    {φ : IntFormula P} : SubTrueIn F V φ ↔ ∀ w : W, SubForces F V w φ := Iff.rfl

/-- Frame validity `F ⊩ φ`: `φ` is true in `(F, V)` for every valuation `V : P → Set W`. -/
def SubFrameValid (F : Subintuitionistic.RootedFrame W) (φ : IntFormula P) : Prop :=
  ∀ V : P → Set W, SubTrueIn F V φ

/-- Definitional unfolding of `IntFormula.SubFrameValid`. -/
lemma subFrameValid_def (F : Subintuitionistic.RootedFrame W) (φ : IntFormula P) :
    SubFrameValid F φ = ∀ V : P → Set W, SubTrueIn F V φ := rfl

/-- Characterization of `IntFormula.SubFrameValid`. -/
@[simp, grind =] theorem subFrameValid_iff {F : Subintuitionistic.RootedFrame W}
    {φ : IntFormula P} : SubFrameValid F φ ↔ ∀ (V : P → Set W) (w : W), SubForces F V w φ :=
  Iff.rfl

/-- Local semantic consequence `Γ ⊩_K φ` over a class `K` of models `(W, F, V)`. -/
def SubKripkeEntails (K : ∀ {W : Type w}, Subintuitionistic.RootedFrame W → (P → Set W) → Prop)
    (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ {W : Type w} (F : Subintuitionistic.RootedFrame W) (V : P → Set W), K F V →
    ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ

/-- Definitional unfolding of `IntFormula.SubKripkeEntails`. -/
lemma subKripkeEntails_def
    (K : ∀ {W : Type w}, Subintuitionistic.RootedFrame W → (P → Set W) → Prop)
    (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    SubKripkeEntails K Γ φ = ∀ {W : Type w} (F : Subintuitionistic.RootedFrame W) (V : P → Set W),
      K F V → ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ := rfl

/-- Characterization of `IntFormula.SubKripkeEntails`. -/
@[simp, grind =]
theorem subKripkeEntails_iff
    {K : ∀ {W : Type w}, Subintuitionistic.RootedFrame W → (P → Set W) → Prop}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    SubKripkeEntails K Γ φ ↔ ∀ {W : Type w} (F : Subintuitionistic.RootedFrame W) (V : P → Set W),
      K F V → ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ := Iff.rfl

end RelationalForcing

end IntFormula

namespace Subintuitionistic

namespace ImpFormula

section KripkeForcing

variable {P : Type u} {W : Type w}

/-- Subintuitionistic Kripke forcing on implicational formulas `ImpFormula P`. -/
def SubForces (F : RootedFrame W) (V : P → Set W) :
    W → PaperLib.Subintuitionistic.ImpFormula P → Prop
  | w, .var p => w ∈ V p
  | w, .imp φ ψ => ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v φ → SubForces F V v ψ

/-- Definitional unfolding of `ImpFormula.SubForces`. -/
lemma subForces_def (F : RootedFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    SubForces F V w φ = match φ with
      | .var p => w ∈ V p
      | .imp a b => ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v a → SubForces F V v b := by
  cases φ <;> rfl

/-- Atomic clause of `ImpFormula.SubForces`. -/
@[simp, grind =] lemma subForces_var (F : RootedFrame W) (V : P → Set W)
    (w : W) (p : P) : SubForces F V w (.var p) ↔ w ∈ V p := Iff.rfl

/-- Implication clause of `ImpFormula.SubForces`. -/
@[simp, grind =] lemma subForces_imp (F : RootedFrame W) (V : P → Set W)
    (w : W) (φ ψ : PaperLib.Subintuitionistic.ImpFormula P) :
    SubForces F V w (φ.imp ψ) ↔
      ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v φ → SubForces F V v ψ := Iff.rfl

/-- Forcing of `φ : ImpFormula P` coincides with forcing of `φ.toInt` in `IntFormula P`. -/
@[simp, grind =]
theorem subForces_toInt (F : RootedFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    IntFormula.SubForces F V w φ.toInt ↔ SubForces F V w φ := by
  induction φ generalizing w with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Model truth `(F, V) ⊩ φ` for `φ : ImpFormula P`. -/
def SubTrueIn (F : RootedFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) : Prop :=
  ∀ w : W, SubForces F V w φ

/-- Definitional unfolding of `ImpFormula.SubTrueIn`. -/
lemma subTrueIn_def (F : RootedFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    SubTrueIn F V φ = ∀ w : W, SubForces F V w φ := rfl

/-- Model truth for `φ : ImpFormula P` coincides with `φ.toInt.SubTrueIn F V`. -/
theorem subTrueIn_toInt (F : RootedFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    φ.toInt.SubTrueIn F V ↔ SubTrueIn F V φ := by
  simp [subTrueIn_def]

/-- Local semantic consequence `Γ ⊩_K φ` on `ImpFormula P`. -/
def SubKripkeEntails (K : ∀ {W : Type w}, RootedFrame W → (P → Set W) → Prop)
    (Γ : Set (PaperLib.Subintuitionistic.ImpFormula P))
    (φ : PaperLib.Subintuitionistic.ImpFormula P) : Prop :=
  ∀ {W : Type w} (F : RootedFrame W) (V : P → Set W), K F V →
    ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ

/-- Definitional unfolding of `ImpFormula.SubKripkeEntails`. -/
lemma subKripkeEntails_def
    (K : ∀ {W : Type w}, RootedFrame W → (P → Set W) → Prop)
    (Γ : Set (PaperLib.Subintuitionistic.ImpFormula P))
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    SubKripkeEntails K Γ φ = ∀ {W : Type w} (F : RootedFrame W) (V : P → Set W),
      K F V → ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ := rfl

/-- Semantic consequence for `ImpFormula P` agrees with `IntFormula.SubKripkeEntails` via
`toInt`. -/
theorem subKripkeEntails_toInt_iff
    {K : ∀ {W : Type w}, RootedFrame W → (P → Set W) → Prop}
    {Γ : Set (PaperLib.Subintuitionistic.ImpFormula P)}
    {φ : PaperLib.Subintuitionistic.ImpFormula P} :
    IntFormula.SubKripkeEntails K (PaperLib.Subintuitionistic.ImpFormula.toInt '' Γ) φ.toInt ↔
      SubKripkeEntails K Γ φ := by
  refine ⟨fun h W F V hK w hΓ ↦ ?_, fun h W F V hK w hΓ ↦ ?_⟩
  · exact (subForces_toInt F V w φ).mp (h F V hK w fun _ ⟨ψ, hψ, heq⟩ ↦
      heq ▸ (subForces_toInt F V w ψ).mpr (hΓ ψ hψ))
  · exact (subForces_toInt F V w φ).mpr (h F V hK w fun ψ hψ ↦
      (subForces_toInt F V w ψ).mp
        (hΓ ψ.toInt (Set.mem_image_of_mem PaperLib.Subintuitionistic.ImpFormula.toInt hψ)))

end KripkeForcing

end ImpFormula

namespace ImpConjFormula

section KripkeForcing

variable {P : Type u} {W : Type w}

/-- Subintuitionistic Kripke forcing on implication–conjunction formulas `ImpConjFormula P`. -/
def SubForces (F : RootedFrame W) (V : P → Set W) :
    W → PaperLib.Subintuitionistic.ImpConjFormula P → Prop
  | w, .var p => w ∈ V p
  | w, .and φ ψ => SubForces F V w φ ∧ SubForces F V w ψ
  | w, .imp φ ψ => ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v φ → SubForces F V v ψ

/-- Definitional unfolding of `ImpConjFormula.SubForces`. -/
lemma subForces_def (F : RootedFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    SubForces F V w φ = match φ with
      | .var p => w ∈ V p
      | .and a b => SubForces F V w a ∧ SubForces F V w b
      | .imp a b => ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v a → SubForces F V v b := by
  cases φ <;> rfl

/-- Atomic clause of `ImpConjFormula.SubForces`. -/
@[simp, grind =] lemma subForces_var (F : RootedFrame W) (V : P → Set W)
    (w : W) (p : P) : SubForces F V w (.var p) ↔ w ∈ V p := Iff.rfl

/-- Conjunction clause of `ImpConjFormula.SubForces`. -/
@[simp, grind =] lemma subForces_and (F : RootedFrame W) (V : P → Set W)
    (w : W) (φ ψ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    SubForces F V w (φ.and ψ) ↔ SubForces F V w φ ∧ SubForces F V w ψ := Iff.rfl

/-- Implication clause of `ImpConjFormula.SubForces`. -/
@[simp, grind =] lemma subForces_imp (F : RootedFrame W) (V : P → Set W)
    (w : W) (φ ψ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    SubForces F V w (φ.imp ψ) ↔
      ∀ ⦃v : W⦄, (w, v) ∈ F.rel → SubForces F V v φ → SubForces F V v ψ := Iff.rfl

/-- Forcing of `φ : ImpConjFormula P` coincides with forcing of `φ.toInt` in `IntFormula P`. -/
@[simp, grind =]
theorem subForces_toInt (F : RootedFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    IntFormula.SubForces F V w φ.toInt ↔ SubForces F V w φ := by
  induction φ generalizing w with
  | var _ => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Forcing of `φ.toImpConj` coincides with forcing of `φ : ImpFormula P`. -/
@[simp, grind =]
theorem subForces_toImpConj (F : RootedFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    SubForces F V w φ.toImpConj ↔ ImpFormula.SubForces F V w φ := by
  rw [← subForces_toInt, PaperLib.Subintuitionistic.ImpFormula.toInt_toImpConj,
    ImpFormula.subForces_toInt]

/-- Model truth `(F, V) ⊩ φ` for `φ : ImpConjFormula P`. -/
def SubTrueIn (F : RootedFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) : Prop :=
  ∀ w : W, SubForces F V w φ

/-- Definitional unfolding of `ImpConjFormula.SubTrueIn`. -/
lemma subTrueIn_def (F : RootedFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    SubTrueIn F V φ = ∀ w : W, SubForces F V w φ := rfl

/-- Local semantic consequence `Γ ⊩_K φ` on `ImpConjFormula P`. -/
def SubKripkeEntails (K : ∀ {W : Type w}, RootedFrame W → (P → Set W) → Prop)
    (Γ : Set (PaperLib.Subintuitionistic.ImpConjFormula P))
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) : Prop :=
  ∀ {W : Type w} (F : RootedFrame W) (V : P → Set W), K F V →
    ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ

/-- Definitional unfolding of `ImpConjFormula.SubKripkeEntails`. -/
lemma subKripkeEntails_def
    (K : ∀ {W : Type w}, RootedFrame W → (P → Set W) → Prop)
    (Γ : Set (PaperLib.Subintuitionistic.ImpConjFormula P))
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    SubKripkeEntails K Γ φ = ∀ {W : Type w} (F : RootedFrame W) (V : P → Set W),
      K F V → ∀ w : W, (∀ ψ ∈ Γ, SubForces F V w ψ) → SubForces F V w φ := rfl

/-- Semantic consequence for `ImpConjFormula P` agrees with `IntFormula.SubKripkeEntails` via
`toInt`. -/
theorem subKripkeEntails_toInt_iff
    {K : ∀ {W : Type w}, RootedFrame W → (P → Set W) → Prop}
    {Γ : Set (PaperLib.Subintuitionistic.ImpConjFormula P)}
    {φ : PaperLib.Subintuitionistic.ImpConjFormula P} :
    IntFormula.SubKripkeEntails K (PaperLib.Subintuitionistic.ImpConjFormula.toInt '' Γ)
      φ.toInt ↔ SubKripkeEntails K Γ φ := by
  refine ⟨fun h W F V hK w hΓ ↦ ?_, fun h W F V hK w hΓ ↦ ?_⟩
  · exact (subForces_toInt F V w φ).mp (h F V hK w fun _ ⟨ψ, hψ, heq⟩ ↦
      heq ▸ (subForces_toInt F V w ψ).mpr (hΓ ψ hψ))
  · exact (subForces_toInt F V w φ).mpr (h F V hK w fun ψ hψ ↦
      (subForces_toInt F V w ψ).mp
        (hΓ ψ.toInt (Set.mem_image_of_mem PaperLib.Subintuitionistic.ImpConjFormula.toInt hψ)))

end KripkeForcing

end ImpConjFormula

/-! ### The Basic Subintuitionistic Calculus $\mathsf{F}$ and Its Extensions -/

section Calculus

variable {P : Type u}

/-- Theoremhood `∅ ⊢_{F+E} φ` in the basic subintuitionistic logic $\mathsf{F}$ extended by an
axiom set `E : Set (IntFormula P)`. -/
inductive FTheorem (E : Set (IntFormula P)) : IntFormula P → Prop where
  /-- Inclusion of an axiom instance from `E`. -/
  | extra {φ : IntFormula P} : φ ∈ E → FTheorem E φ
  /-- Disjunction left introduction `A → A ∨ B`. -/
  | axD1 (a b : IntFormula P) : FTheorem E (a.imp (a.or b))
  /-- Disjunction right introduction `B → A ∨ B`. -/
  | axD2 (a b : IntFormula P) : FTheorem E (b.imp (a.or b))
  /-- Conjunction left elimination `A ∧ B → A`. -/
  | axC1 (a b : IntFormula P) : FTheorem E ((a.and b).imp a)
  /-- Conjunction right elimination `A ∧ B → B`. -/
  | axC2 (a b : IntFormula P) : FTheorem E ((a.and b).imp b)
  /-- Distributivity `A ∧ (B ∨ C) → (A ∧ B) ∨ (A ∧ C)`. -/
  | axDist (a b c : IntFormula P) :
      FTheorem E ((a.and (b.or c)).imp ((a.and b).or (a.and c)))
  /-- Implication composition `(A → B) ∧ (B → C) → (A → C)`. -/
  | axComp (a b c : IntFormula P) :
      FTheorem E (((a.imp b).and (b.imp c)).imp (a.imp c))
  /-- Implication conjunction `(A → B) ∧ (A → C) → (A → B ∧ C)`. -/
  | axConjImp (a b c : IntFormula P) :
      FTheorem E (((a.imp b).and (a.imp c)).imp (a.imp (b.and c)))
  /-- Identity `A → A`. -/
  | axId (a : IntFormula P) : FTheorem E (a.imp a)
  /-- Implication disjunction `(A → C) ∧ (B → C) → (A ∨ B → C)`. -/
  | axDisjImp (a b c : IntFormula P) :
      FTheorem E (((a.imp c).and (b.imp c)).imp ((a.or b).imp c))
  /-- Ex falso quodlibet `⊥ → A`. -/
  | axEFQ (a : IntFormula P) : FTheorem E (IntFormula.bot.imp a)
  /-- Conjunction introduction: from `⊢ A` and `⊢ B` infer `⊢ A ∧ B`. -/
  | andIntro {a b : IntFormula P} : FTheorem E a → FTheorem E b → FTheorem E (a.and b)
  /-- Modus ponens on theorems: from `⊢ A` and `⊢ A → B` infer `⊢ B`. -/
  | mp {a b : IntFormula P} : FTheorem E a → FTheorem E (a.imp b) → FTheorem E b
  /-- Weakening (a fortiori): from `⊢ A` infer `⊢ B → A`. -/
  | weakening {a : IntFormula P} (b : IntFormula P) : FTheorem E a → FTheorem E (b.imp a)

/-- Consequence relation `Γ ⊢_{F+E} φ` in $\mathsf{F} + E$ with weak modus ponens, unrestricted
conjunction introduction, and theorem-only weakening. -/
inductive FProvable (E Γ : Set (IntFormula P)) : IntFormula P → Prop where
  /-- Hypothesis rule: every `φ ∈ Γ` is derivable from `Γ`. -/
  | hyp {φ : IntFormula P} : φ ∈ Γ → FProvable E Γ φ
  /-- Inclusion of any theorem `∅ ⊢_{F+E} φ`. -/
  | thm {φ : IntFormula P} : FTheorem E φ → FProvable E Γ φ
  /-- Unrestricted conjunction introduction: from `Γ ⊢ A` and `Γ ⊢ B` infer `Γ ⊢ A ∧ B`. -/
  | andIntro {a b : IntFormula P} : FProvable E Γ a → FProvable E Γ b → FProvable E Γ (a.and b)
  /-- Weak modus ponens: from `Γ ⊢ A` and `∅ ⊢ A → B` infer `Γ ⊢ B`. -/
  | weakMP {a b : IntFormula P} :
      FProvable E Γ a → FTheorem E (a.imp b) → FProvable E Γ b

namespace FTheorem

variable {E E' : Set (IntFormula P)} {a b c d : IntFormula P}

/-- Every `FTheorem E` instance is preserved when extending `E ⊆ E'`. -/
theorem mono (hsub : E ⊆ E') (h : FTheorem E a) : FTheorem E' a := by
  induction h with
  | extra hm => exact .extra (hsub hm)
  | axD1 x y => exact .axD1 x y
  | axD2 x y => exact .axD2 x y
  | axC1 x y => exact .axC1 x y
  | axC2 x y => exact .axC2 x y
  | axDist x y z => exact .axDist x y z
  | axComp x y z => exact .axComp x y z
  | axConjImp x y z => exact .axConjImp x y z
  | axId x => exact .axId x
  | axDisjImp x y z => exact .axDisjImp x y z
  | axEFQ x => exact .axEFQ x
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | weakening y _ ih => exact .weakening y ih

/-- Cut rule for `FTheorem`: if every axiom in `E` is a theorem of `E'`, then
`FTheorem E ⊆ FTheorem E'`. -/
theorem of_forall_thm (h : ∀ θ ∈ E, FTheorem E' θ) (hφ : FTheorem E a) : FTheorem E' a := by
  induction hφ with
  | extra hm => exact h _ hm
  | axD1 x y => exact .axD1 x y
  | axD2 x y => exact .axD2 x y
  | axC1 x y => exact .axC1 x y
  | axC2 x y => exact .axC2 x y
  | axDist x y z => exact .axDist x y z
  | axComp x y z => exact .axComp x y z
  | axConjImp x y z => exact .axConjImp x y z
  | axId x => exact .axId x
  | axDisjImp x y z => exact .axDisjImp x y z
  | axEFQ x => exact .axEFQ x
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | weakening y _ ih => exact .weakening y ih

/-- Verum `IntFormula.top` is a theorem of `FTheorem E`. -/
theorem top : FTheorem E IntFormula.top := .axId IntFormula.bot

/-- Implication transitivity for `FTheorem`: from `⊢ a → b` and `⊢ b → c` infer `⊢ a → c`. -/
theorem imp_trans (hab : FTheorem E (a.imp b)) (hbc : FTheorem E (b.imp c)) :
    FTheorem E (a.imp c) :=
  .mp (.andIntro hab hbc) (.axComp a b c)

/-- Conjunction introduction under an antecedent in `FTheorem`. -/
theorem imp_and (hab : FTheorem E (a.imp b)) (hac : FTheorem E (a.imp c)) :
    FTheorem E (a.imp (b.and c)) :=
  .mp (.andIntro hab hac) (.axConjImp a b c)

/-- Disjunction elimination under a common consequent in `FTheorem`. -/
theorem or_imp (hac : FTheorem E (a.imp c)) (hbc : FTheorem E (b.imp c)) :
    FTheorem E ((a.or b).imp c) :=
  .mp (.andIntro hac hbc) (.axDisjImp a b c)

/-- Left contravariant lifting rule in `FTheorem`: from `⊢ a → b` infer `⊢ (b → c) → (a → c)`. -/
theorem imp_left (c : IntFormula P) (hab : FTheorem E (a.imp b)) :
    FTheorem E ((b.imp c).imp (a.imp c)) := by
  have h1 : FTheorem E ((b.imp c).imp (a.imp b)) := .weakening (b.imp c) hab
  have h2 : FTheorem E ((b.imp c).imp (b.imp c)) := .axId (b.imp c)
  exact imp_trans (imp_and h1 h2) (.axComp a b c)

/-- Right covariant lifting rule in `FTheorem`: from `⊢ a → b` infer `⊢ (c → a) → (c → b)`. -/
theorem imp_right (c : IntFormula P) (hab : FTheorem E (a.imp b)) :
    FTheorem E ((c.imp a).imp (c.imp b)) := by
  have h1 : FTheorem E ((c.imp a).imp (c.imp a)) := .axId (c.imp a)
  have h2 : FTheorem E ((c.imp a).imp (a.imp b)) := .weakening (c.imp a) hab
  exact imp_trans (imp_and h1 h2) (.axComp c a b)

/-- Theorem soundness of `FTheorem E`: if every `θ ∈ E` is true in `(F, V)`, every theorem of
`FTheorem E` is true in `(F, V)`. -/
theorem trueIn {W : Type w} {F : RootedFrame W} {V : P → Set W}
    (hE : ∀ θ ∈ E, θ.SubTrueIn F V) (h : FTheorem E a) : a.SubTrueIn F V := by
  induction h with
  | extra hm => exact hE _ hm
  | axD1 x y => intro w v _ hv; exact Or.inl hv
  | axD2 x y => intro w v _ hv; exact Or.inr hv
  | axC1 x y => intro w v _ hv; exact hv.1
  | axC2 x y => intro w v _ hv; exact hv.2
  | axDist x y z =>
    intro w v _ ⟨hx, hyz⟩
    rcases hyz with hy | hz
    exacts [Or.inl ⟨hx, hy⟩, Or.inr ⟨hx, hz⟩]
  | axComp x y z =>
    intro w v _ ⟨hxy, hyz⟩ u hvu hu
    exact hyz hvu (hxy hvu hu)
  | axConjImp x y z =>
    intro w v _ ⟨hxy, hxz⟩ u hvu hu
    exact ⟨hxy hvu hu, hxz hvu hu⟩
  | axId x => intro w v _ hv; exact hv
  | axDisjImp x y z =>
    intro w v _ ⟨hxz, hyz⟩ u hvu hu
    rcases hu with hx | hy
    exacts [hxz hvu hx, hyz hvu hy]
  | axEFQ x => intro w v _ hv; exact hv.elim
  | andIntro _ _ ih₁ ih₂ => intro w; exact ⟨ih₁ w, ih₂ w⟩
  | mp _ _ ih₁ ih₂ =>
    intro w
    exact ih₂ F.root (F.root_rel w) (ih₁ w)
  | weakening y _ ih => intro w v _ _; exact ih v

end FTheorem

namespace FProvable

variable {E E' Γ Δ : Set (IntFormula P)} {φ ψ : IntFormula P}

/-- Monotonicity of `FProvable` under both extra-axiom inclusion and hypothesis inclusion. -/
theorem mono (hE : E ⊆ E') (hΓ : Γ ⊆ Δ) (h : FProvable E Γ φ) : FProvable E' Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hΓ hm)
  | thm ht => exact .thm (ht.mono hE)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | weakMP _ ht ih => exact .weakMP ih (ht.mono hE)

/-- `FProvable E ∅ φ` holds if and only if `FTheorem E φ`. -/
theorem empty_iff : FProvable E ∅ φ ↔ FTheorem E φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ .thm h⟩
  induction h with
  | hyp hm => exact hm.elim
  | thm ht => exact ht
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | weakMP _ ht ih => exact .mp ih ht

/-- Semantic soundness of `FProvable E` with respect to every model `(F, V)` validating `E`. -/
theorem entails {W : Type w} {F : RootedFrame W} {V : P → Set W}
    (hE : ∀ θ ∈ E, θ.SubTrueIn F V) (h : FProvable E Γ φ) (w : W)
    (hΓ : ∀ ψ ∈ Γ, IntFormula.SubForces F V w ψ) : IntFormula.SubForces F V w φ := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | thm ht => exact ht.trueIn hE w
  | andIntro _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | weakMP _ ht ih => exact ht.trueIn hE F.root (F.root_rel w) ih

end FProvable

end Calculus

/-! ### Standard Extensions of $\mathsf{F}$ and Relational Frame Correspondence -/

section Extensions

variable {P : Type u}

/-- Reflexivity schema `(R)`: `A ∧ (A → B) → B`. -/
def axR (a b : IntFormula P) : IntFormula P := (a.and (a.imp b)).imp b

/-- Definitional unfolding of `Subintuitionistic.axR`. -/
lemma axR_def (a b : IntFormula P) : axR a b = (a.and (a.imp b)).imp b := rfl

/-- Atomic persistence schema `(P)`: `p → (⊤ → p)`. -/
def axP (p : P) : IntFormula P := (IntFormula.var p).imp (IntFormula.top.imp (IntFormula.var p))

/-- Definitional unfolding of `Subintuitionistic.axP`. -/
lemma axP_def (p : P) :
    axP p = (IntFormula.var p).imp (IntFormula.top.imp (IntFormula.var p)) := rfl

/-- First transitivity schema `(T_1)`: `(A → B) → (C → (A → B))`. -/
def axT1 (a b c : IntFormula P) : IntFormula P := (a.imp b).imp (c.imp (a.imp b))

/-- Definitional unfolding of `Subintuitionistic.axT1`. -/
lemma axT1_def (a b c : IntFormula P) : axT1 a b c = (a.imp b).imp (c.imp (a.imp b)) := rfl

/-- Second transitivity schema `(T_2)`: `(A → B) → ((B → C) → (A → C))`. -/
def axT2 (a b c : IntFormula P) : IntFormula P := (a.imp b).imp ((b.imp c).imp (a.imp c))

/-- Definitional unfolding of `Subintuitionistic.axT2`. -/
lemma axT2_def (a b c : IntFormula P) :
    axT2 a b c = (a.imp b).imp ((b.imp c).imp (a.imp c)) := rfl

/-- Combined persistence-transitivity schema `(P_T)`: `A → (B → A)`. -/
def axPT (a b : IntFormula P) : IntFormula P := a.imp (b.imp a)

/-- Definitional unfolding of `Subintuitionistic.axPT`. -/
lemma axPT_def (a b : IntFormula P) : axPT a b = a.imp (b.imp a) := rfl

end Extensions

/-- Axiom set for $\mathsf{FR} = \mathsf{F} + R$. -/
def fExtR (P : Type u) : Set (IntFormula P) := {θ | ∃ a b, θ = axR a b}

/-- Axiom set for $\mathsf{FP} = \mathsf{F} + P$. -/
def fExtP (P : Type u) : Set (IntFormula P) := {θ | ∃ p, θ = axP p}

/-- Axiom set for $\mathsf{FT}_1 = \mathsf{F} + T_1$. -/
def fExtT1 (P : Type u) : Set (IntFormula P) := {θ | ∃ a b c, θ = axT1 a b c}

/-- Axiom set for $\mathsf{FT}_2 = \mathsf{F} + T_2$. -/
def fExtT2 (P : Type u) : Set (IntFormula P) := {θ | ∃ a b c, θ = axT2 a b c}

/-- Axiom set for $\mathsf{FP}_T = \mathsf{F} + P_T$. -/
def fExtPT (P : Type u) : Set (IntFormula P) := {θ | ∃ a b, θ = axPT a b}

/-- Axiom set for $\mathsf{FRT} = \mathsf{F} + R + T_2$. -/
def fExtFRT (P : Type u) : Set (IntFormula P) := fExtR P ∪ fExtT2 P

/-- Axiom set for $\mathsf{FRP} = \mathsf{F} + R + P$. -/
def fExtFRP (P : Type u) : Set (IntFormula P) := fExtR P ∪ fExtP P

section Correspondence

variable {P : Type u} {W : Type w}

/-- Every reflexive rooted frame validates the schema `(R)`. -/
theorem subFrameValid_axR_of_isRefl {F : RootedFrame W} (hrefl : F.IsRefl)
    (a b : IntFormula P) : (axR a b).SubFrameValid F :=
  fun _ _ v _ ⟨ha, hab⟩ ↦ hab (hrefl v) ha

/-- A rooted frame validating `(R)` (over a nonempty variable type) is reflexive. -/
theorem isRefl_of_subFrameValid_axR [Nonempty P] {F : RootedFrame W}
    (h : ∀ a b : IntFormula P, (axR a b).SubFrameValid F) : F.IsRefl := by
  intro w
  let p : P := Classical.arbitrary P
  let V : P → Set W := fun _ ↦ {x | (w, x) ∈ F.rel}
  have hv := h ((IntFormula.var p).imp (IntFormula.var p)) (IntFormula.var p) V F.root
    (F.root_rel w)
  have h1 : IntFormula.SubForces F V w ((IntFormula.var p).imp (IntFormula.var p)) :=
    fun _ _ h ↦ h
  have h2 : IntFormula.SubForces F V w
      (((IntFormula.var p).imp (IntFormula.var p)).imp (.var p)) :=
    fun v hwv _ ↦ hwv
  exact hv ⟨h1, h2⟩

/-- Bidirectional Kripke correspondence for `(R)`: `F` validates `(R)` iff `F` is reflexive. -/
theorem frameValid_axR_iff_isRefl [Nonempty P] {F : RootedFrame W} :
    (∀ a b : IntFormula P, (axR a b).SubFrameValid F) ↔ F.IsRefl :=
  ⟨isRefl_of_subFrameValid_axR, fun hr a b ↦ subFrameValid_axR_of_isRefl hr a b⟩

/-- Every transitive rooted frame validates `(T_1)`. -/
theorem subFrameValid_axT1_of_isTrans {F : RootedFrame W} (htrans : F.IsTrans)
    (a b c : IntFormula P) : (axT1 a b c).SubFrameValid F :=
  fun _ _ _ _ hab _ hwv _ _ hvu hs ↦ hab (htrans hwv hvu) hs

/-- A rooted frame validating `(T_1)` (over a nonempty variable type) is transitive. -/
theorem isTrans_of_subFrameValid_axT1 [Nonempty P] {F : RootedFrame W}
    (h : ∀ a b c : IntFormula P, (axT1 a b c).SubFrameValid F) : F.IsTrans := by
  intro w v u hwv hvu
  let p : P := Classical.arbitrary P
  let V : P → Set W := fun _ ↦ {x | (w, x) ∈ F.rel}
  have hvalid := h ((IntFormula.var p).imp (IntFormula.var p)) (IntFormula.var p)
    ((IntFormula.var p).imp (IntFormula.var p)) V F.root (F.root_rel w)
  have hpre : IntFormula.SubForces F V w
      (((IntFormula.var p).imp (IntFormula.var p)).imp (.var p)) :=
    fun x hwx _ ↦ hwx
  exact hvalid hpre hwv (fun _ _ hx ↦ hx) hvu (fun _ _ hx ↦ hx)

/-- Bidirectional Kripke correspondence for `(T_1)`. -/
theorem frameValid_axT1_iff_isTrans [Nonempty P] {F : RootedFrame W} :
    (∀ a b c : IntFormula P, (axT1 a b c).SubFrameValid F) ↔ F.IsTrans :=
  ⟨isTrans_of_subFrameValid_axT1, fun ht a b c ↦ subFrameValid_axT1_of_isTrans ht a b c⟩

/-- Every transitive rooted frame validates `(T_2)`. -/
theorem subFrameValid_axT2_of_isTrans {F : RootedFrame W} (htrans : F.IsTrans)
    (a b c : IntFormula P) : (axT2 a b c).SubFrameValid F :=
  fun _ _ _ _ hab _ hwv hbc _ hvu ha ↦ hbc hvu (hab (htrans hwv hvu) ha)

/-- A rooted frame validating `(T_2)` (over a nontrivial variable type) is transitive. -/
theorem isTrans_of_subFrameValid_axT2 [Nontrivial P] {F : RootedFrame W}
    (h : ∀ a b c : IntFormula P, (axT2 a b c).SubFrameValid F) : F.IsTrans := by
  classical
  intro w v u hwv hvu
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let V : P → Set W := fun r ↦
    if r = q then {x | (w, x) ∈ F.rel} else {x | (w, x) ∈ F.rel ∧ (v, x) ∈ F.rel}
  have hvalid := h ((IntFormula.var p).imp (IntFormula.var p)) (IntFormula.var q)
    (IntFormula.var p) V F.root (F.root_rel w)
  have h1 : IntFormula.SubForces F V w
      (((IntFormula.var p).imp (IntFormula.var p)).imp (.var q)) := by
    intro x hwx _
    change x ∈ V q
    simp [V, hwx]
  have h2 : IntFormula.SubForces F V v ((IntFormula.var q).imp (IntFormula.var p)) := by
    intro x hvx hxq
    have hwx : (w, x) ∈ F.rel := by simpa [V] using hxq
    change x ∈ V p
    simp [V, hpq, hwx, hvx]
  have hu := hvalid h1 hwv h2 hvu (fun _ _ hx ↦ hx)
  change u ∈ V p at hu
  simp only [V, hpq, ↓reduceIte, Set.mem_ofPred_eq] at hu
  exact hu.1

/-- Bidirectional Kripke correspondence for `(T_2)`. -/
theorem frameValid_axT2_iff_isTrans [Nontrivial P] {F : RootedFrame W} :
    (∀ a b c : IntFormula P, (axT2 a b c).SubFrameValid F) ↔ F.IsTrans :=
  ⟨isTrans_of_subFrameValid_axT2, fun ht a b c ↦ subFrameValid_axT2_of_isTrans ht a b c⟩

/-- Truth of `(P)` in `(F, V)` holds if and only if `V` is persistent on `F`. -/
theorem trueIn_axP_iff_isPersistent {F : RootedFrame W} {V : P → Set W} :
    (∀ p : P, (axP p).SubTrueIn F V) ↔ F.IsPersistent V := by
  refine ⟨fun h p w v hw hwv ↦ ?_, fun hp p w v _ hv u hvu _ ↦ hp hv hvu⟩
  exact h p F.root (F.root_rel w) hw hwv (IntFormula.subForces_top F V v)

/-- Transitivity together with persistence makes `(P_T)` true in `(F, V)` for all formulas. -/
theorem trueIn_axPT_of_isTrans_isPersistent {F : RootedFrame W} {V : P → Set W}
    (htrans : F.IsTrans) (hpers : F.IsPersistent V) (a b : IntFormula P) :
    (axPT a b).SubTrueIn F V :=
  fun _ _ _ ha _ hvu _ ↦ IntFormula.SubForces.mono htrans hpers hvu ha

/-- Truth of `(P_T)` in `(F, V)` for all formulas forces persistence of `V`. -/
theorem isPersistent_of_trueIn_axPT {F : RootedFrame W} {V : P → Set W}
    (h : ∀ a b : IntFormula P, (axPT a b).SubTrueIn F V) : F.IsPersistent V :=
  fun p w v hw hwv ↦ h (.var p) .top F.root (F.root_rel w) hw hwv (IntFormula.subForces_top F V v)

/-- Truth of `(P_T)` in `(F, V)` for all formulas makes forcing of every formula persistent. -/
theorem forces_mono_of_trueIn_axPT {F : RootedFrame W} {V : P → Set W}
    (h : ∀ a b : IntFormula P, (axPT a b).SubTrueIn F V) {a : IntFormula P} {w v : W}
    (hwv : (w, v) ∈ F.rel) (ha : IntFormula.SubForces F V w a) : IntFormula.SubForces F V v a :=
  h a .top F.root (F.root_rel w) ha hwv (IntFormula.subForces_top F V v)

end Correspondence

section SyntacticEquivalences

variable {P : Type u}

/-- Every instance of `(T_1)` is derivable in `F + T_2`. -/
theorem fTheorem_axT1_of_t2 (a b c : IntFormula P) :
    FTheorem (fExtT2 P) (axT1 a b c) := by
  have h1 : FTheorem (fExtT2 P) ((a.imp b).imp ((b.imp b).imp (a.imp b))) :=
    .extra ⟨a, b, b, rfl⟩
  have h2 : FTheorem (fExtT2 P) (c.imp (b.imp b)) := .weakening c (.axId b)
  have h3 : FTheorem (fExtT2 P)
      ((c.imp (b.imp b)).imp (((b.imp b).imp (a.imp b)).imp (c.imp (a.imp b)))) :=
    .extra ⟨c, b.imp b, a.imp b, rfl⟩
  exact FTheorem.imp_trans h1 (.mp h2 h3)

/-- Every instance of `(T_2)` is derivable in `F + T_1`. -/
theorem fTheorem_axT2_of_t1 (a b c : IntFormula P) :
    FTheorem (fExtT1 P) (axT2 a b c) := by
  have h1 : FTheorem (fExtT1 P) ((a.imp b).imp ((b.imp c).imp (a.imp b))) :=
    .extra ⟨a, b, b.imp c, rfl⟩
  have h2 : FTheorem (fExtT1 P) ((a.imp b).imp ((b.imp c).imp (b.imp c))) :=
    .weakening (a.imp b) (.axId (b.imp c))
  have h3 : FTheorem (fExtT1 P)
      ((a.imp b).imp (((b.imp c).imp (a.imp b)).and ((b.imp c).imp (b.imp c)))) :=
    FTheorem.imp_and h1 h2
  have h4 : FTheorem (fExtT1 P)
      ((((b.imp c).imp (a.imp b)).and ((b.imp c).imp (b.imp c))).imp
        ((b.imp c).imp ((a.imp b).and (b.imp c)))) :=
    .axConjImp (b.imp c) (a.imp b) (b.imp c)
  have h5 : FTheorem (fExtT1 P)
      (((b.imp c).imp ((a.imp b).and (b.imp c))).imp ((b.imp c).imp (a.imp c))) :=
    FTheorem.imp_right (b.imp c) (.axComp a b c)
  exact FTheorem.imp_trans (FTheorem.imp_trans h3 h4) h5

/-- Over $\mathsf{F}$, the transitivity extensions $\mathsf{FT}_1$ and $\mathsf{FT}_2$ have the same
theorems. -/
theorem fTheorem_t1_iff_t2 {φ : IntFormula P} :
    FTheorem (fExtT1 P) φ ↔ FTheorem (fExtT2 P) φ := by
  refine ⟨fun h ↦ h.of_forall_thm ?_, fun h ↦ h.of_forall_thm ?_⟩
  · rintro _ ⟨a, b, c, rfl⟩; exact fTheorem_axT1_of_t2 a b c
  · rintro _ ⟨a, b, c, rfl⟩; exact fTheorem_axT2_of_t1 a b c

/-- Every instance of `(P_T)` is derivable in `F + T_2 + P`. -/
theorem fTheorem_axPT_of_t2_p (a b : IntFormula P) :
    FTheorem (fExtT2 P ∪ fExtP P) (axPT a b) := by
  induction a generalizing b with
  | var p =>
    have hp : FTheorem (fExtT2 P ∪ fExtP P) (axP p) :=
      .extra (Or.inr ⟨p, rfl⟩)
    have hbt : FTheorem (fExtT2 P ∪ fExtP P) (b.imp IntFormula.top) :=
      .weakening b FTheorem.top
    have ht2 : FTheorem (fExtT2 P ∪ fExtP P)
        (axT2 b IntFormula.top (IntFormula.var p)) :=
      .extra (Or.inl ⟨b, IntFormula.top, IntFormula.var p, rfl⟩)
    exact FTheorem.imp_trans hp (.mp hbt ht2)
  | bot => exact .axEFQ (b.imp IntFormula.bot)
  | and x y ihx ihy =>
    have hx : FTheorem (fExtT2 P ∪ fExtP P) ((x.and y).imp (b.imp x)) :=
      FTheorem.imp_trans (.axC1 x y) (ihx b)
    have hy : FTheorem (fExtT2 P ∪ fExtP P) ((x.and y).imp (b.imp y)) :=
      FTheorem.imp_trans (.axC2 x y) (ihy b)
    exact FTheorem.imp_trans (FTheorem.imp_and hx hy) (.axConjImp b x y)
  | or x y ihx ihy =>
    have hx : FTheorem (fExtT2 P ∪ fExtP P) (x.imp (b.imp (x.or y))) :=
      FTheorem.imp_trans (ihx b) (FTheorem.imp_right b (.axD1 x y))
    have hy : FTheorem (fExtT2 P ∪ fExtP P) (y.imp (b.imp (x.or y))) :=
      FTheorem.imp_trans (ihy b) (FTheorem.imp_right b (.axD2 x y))
    exact FTheorem.or_imp hx hy
  | imp x y _ _ =>
    exact (fTheorem_axT1_of_t2 x y b).mono Set.subset_union_left

/-- Over $\mathsf{F}$, $\mathsf{FP}_T$ has the exact same theorems as $\mathsf{F} + T_2 + P$. -/
theorem fTheorem_pt_iff_t2_p {φ : IntFormula P} :
    FTheorem (fExtPT P) φ ↔ FTheorem (fExtT2 P ∪ fExtP P) φ := by
  refine ⟨fun h ↦ h.of_forall_thm ?_, fun h ↦ h.of_forall_thm ?_⟩
  · rintro _ ⟨a, b, rfl⟩; exact fTheorem_axPT_of_t2_p a b
  · rintro _ (⟨a, b, c, rfl⟩ | ⟨p, rfl⟩)
    · have ht : FTheorem (fExtT1 P) (axT2 a b c) := fTheorem_axT2_of_t1 a b c
      exact ht.of_forall_thm fun θ (hθ : θ ∈ fExtT1 P) ↦ by
        rcases hθ with ⟨x, y, z, rfl⟩
        exact .extra ⟨x.imp y, z, rfl⟩
    · exact .extra (show _ ∈ fExtPT P from ⟨.var p, .top, rfl⟩)

end SyntacticEquivalences

section Witnesses

/-- Concrete two-world non-reflexive rooted frame witnessing falsifiability of `(R)`. -/
def nonReflTwoFrame : RootedFrame Bool where
  root := false
  rel := {(false, false), (false, true)}
  root_rel w := by cases w <;> simp

/-- `nonReflTwoFrame` is not reflexive (fails at `true`) and hence refutes `(R)` on `Fin 2`. -/
theorem not_isRefl_nonReflTwoFrame : ¬ nonReflTwoFrame.IsRefl := by
  intro h; have ht : (true, true) ∈ nonReflTwoFrame.rel := h true; simp [nonReflTwoFrame] at ht

/-- Concrete two-world reflexive transitive rooted frame validating `(R)` and `(T_2)`. -/
def reflTransTwoFrame : RootedFrame Bool where
  root := false
  rel := Set.univ
  root_rel _ := trivial

/-- `reflTransTwoFrame` is reflexive and transitive, validating `(R)`, `(T_1)`, and `(T_2)`. -/
theorem reflTransTwoFrame_isRefl_isTrans :
    reflTransTwoFrame.IsRefl ∧ reflTransTwoFrame.IsTrans :=
  ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

end Witnesses

end Subintuitionistic

