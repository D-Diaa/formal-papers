module

public import Mathlib.Logic.Relation
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Abstract Rewriting Modulo an Equivalence Relation

This module develops reusable definitions, unfolding API, basic closure lemmas, and sharpness
witnesses for abstract reduction systems modulo an equivalence relation inside `namespace Relation`,
working directly on canonical `Mathlib` relation closures (`Relation.Comp`, `Relation.TransGen`,
`Relation.ReflTransGen`, `Relation.Join`) and `Relation.Joinable`, `Relation.HasNormalForm`, and
`Relation.IsTerminating` from `PaperLib.Logic.ProofTheory.Rewriting`:

1. **Peaks and parameterized joinability (`Peak`, `JoinRel`, `JoinMod`)**:
   peaks $t' \leftarrow_r s \rightarrow_p t$, asymmetric joins $s \rightarrow_r u \leftarrow_p t$,
   and joinability modulo a relation $e$, with monotonicity, symmetry, and reflexivity bridges.
2. **Compact joinability variants (`LeftStrictJoinable`, `RightStrictJoinable`, `StrictJoinable`,
   `JoinableMod`, `LeftStrictJoinableMod`, `RightStrictJoinableMod`, `StrictJoinableMod`)**:
   one-sided and two-sided strict joinability, ordinary and strict joinability modulo $e$, and
   their monotonicity, symmetry, and implication hierarchy.
3. **Abstract rewriting modulo predicates (`RewriteMod`, `ConversionStep`, `IsTerminatingMod`,
   `IsNormalizing`, `IsConfluentMod`, `IsChurchRosserModWith`, `IsChurchRosserMod`,
   `IsLocallyConfluentModWith`, `IsLocallyCoherentMod`, `IsWeaklyLocallyCoherentMod`,
   `IsHuetConfluentMod`, `HasPropertyAlpha`, `HasPropertyGamma`, `FundamentalAssumption`)**:
   rewriting modulo $e$ ($e \circ r \circ e$), one-step conversion, termination modulo $e$, weak
   normalization, confluence and Church--Rosser properties modulo $e$, local confluence and
   (weak) local coherence modulo $e$, Huet confluence with properties $\alpha$ and $\gamma$, and
   the fundamental sandwich assumption $r \subseteq r_E \subseteq e \circ r \circ e$. All results
   are proved under standard Lean axioms.
4. **Non-vacuity and sharpness witnesses**:
   finite systems on `Fin 3` and `Bool` separating confluence modulo $e$ from ordinary confluence
   of `RewriteMod e r`, weak local coherence from local coherence, and normalization from
   termination.

## Main declarations

* `Relation.Peak`, `Relation.JoinRel`, `Relation.JoinMod`: parameterized peaks, asymmetric joins,
  and joins modulo a binary relation.
* `Relation.LeftStrictJoinable`, `Relation.RightStrictJoinable`, `Relation.StrictJoinable`,
  `Relation.JoinableMod`, `Relation.LeftStrictJoinableMod`, `Relation.RightStrictJoinableMod`,
  `Relation.StrictJoinableMod`: strict and modulo joinability relations.
* `Relation.RewriteMod`, `Relation.ConversionStep`, `Relation.IsTerminatingMod`,
  `Relation.IsNormalizing`, `Relation.IsConfluentMod`, `Relation.IsChurchRosserModWith`,
  `Relation.IsChurchRosserMod`, `Relation.IsLocallyConfluentModWith`,
  `Relation.IsLocallyCoherentMod`, `Relation.IsWeaklyLocallyCoherentMod`,
  `Relation.IsHuetConfluentMod`, `Relation.HasPropertyAlpha`, `Relation.HasPropertyGamma`,
  `Relation.FundamentalAssumption`: abstract rewriting modulo predicates and basic closure facts.
* `Relation.exists_isConfluentMod_and_not_isConfluent_rewriteMod_fin3`,
  `Relation.exists_isWeaklyLocallyCoherentMod_and_not_isLocallyCoherentMod_bool`,
  `Relation.exists_isNormalizing_and_not_isTerminating_bool`: sharpness witnesses.
-/

@[expose] public section

namespace Relation

universe u

section PeaksAndParameterizedJoins

variable {α : Type u}

/-- A peak between `t'` and `t` along `r` and `p`: some `s` satisfies `r s t'` and `p s t`. -/
def Peak (r p : α → α → Prop) (t' t : α) : Prop := ∃ s, r s t' ∧ p s t

/-- Definitional expansion of `Relation.Peak`. -/
theorem peak_def (r p : α → α → Prop) (t' t : α) : Peak r p t' t = (∃ s, r s t' ∧ p s t) := rfl

/-- Characterization of `Relation.Peak r p t' t`. -/
@[simp] theorem peak_iff {r p : α → α → Prop} {t' t : α} :
    Peak r p t' t ↔ ∃ s, r s t' ∧ p s t := Iff.rfl

/-- Monotonicity of `Relation.Peak` in both relation arguments. -/
theorem peak_mono {r r' p p' : α → α → Prop} (hr : r ≤ r') (hp : p ≤ p')
    {t' t : α} (h : Peak r p t' t) : Peak r' p' t' t :=
  let ⟨s, hst', hst⟩ := h; ⟨s, hr s t' hst', hp s t hst⟩

/-- Symmetry of `Relation.Peak`, swapping the two relations and endpoints. -/
theorem peak_symm {r p : α → α → Prop} {t' t : α} (h : Peak r p t' t) : Peak p r t t' :=
  let ⟨s, hst', hst⟩ := h; ⟨s, hst, hst'⟩

/-- Parameterized joinability of `s` and `t` along `r` and `p`: some `u` satisfies `r s u` and
`p t u`. -/
def JoinRel (r p : α → α → Prop) (s t : α) : Prop := ∃ u, r s u ∧ p t u

/-- Definitional expansion of `Relation.JoinRel`. -/
theorem joinRel_def (r p : α → α → Prop) (s t : α) :
    JoinRel r p s t = (∃ u, r s u ∧ p t u) := rfl

/-- Characterization of `Relation.JoinRel r p s t`. -/
@[simp] theorem joinRel_iff {r p : α → α → Prop} {s t : α} :
    JoinRel r p s t ↔ ∃ u, r s u ∧ p t u := Iff.rfl

/-- Monotonicity of `Relation.JoinRel` in both relation arguments. -/
theorem joinRel_mono {r r' p p' : α → α → Prop} (hr : r ≤ r') (hp : p ≤ p')
    {s t : α} (h : JoinRel r p s t) : JoinRel r' p' s t :=
  let ⟨u, hsu, htu⟩ := h; ⟨u, hr s u hsu, hp t u htu⟩

/-- Symmetry of `Relation.JoinRel`, swapping the two relations and endpoints. -/
theorem joinRel_symm {r p : α → α → Prop} {s t : α} (h : JoinRel r p s t) : JoinRel p r t s :=
  let ⟨u, hsu, htu⟩ := h; ⟨u, htu, hsu⟩

/-- `JoinRel (ReflTransGen r) (ReflTransGen r)` coincides with `Relation.Joinable r`. -/
theorem joinRel_reflTransGen_eq_joinable (r : α → α → Prop) :
    JoinRel (ReflTransGen r) (ReflTransGen r) = Joinable r := rfl

/-- Joinability of `s` and `t` along `r` and `p` modulo `e`: some `u, u'` satisfy `r s u`,
`p t u'`, and `e u u'`. -/
def JoinMod (e r p : α → α → Prop) (s t : α) : Prop := ∃ u u', r s u ∧ p t u' ∧ e u u'

/-- Definitional expansion of `Relation.JoinMod`. -/
theorem joinMod_def (e r p : α → α → Prop) (s t : α) :
    JoinMod e r p s t = (∃ u u', r s u ∧ p t u' ∧ e u u') := rfl

/-- Characterization of `Relation.JoinMod e r p s t`. -/
@[simp] theorem joinMod_iff {e r p : α → α → Prop} {s t : α} :
    JoinMod e r p s t ↔ ∃ u u', r s u ∧ p t u' ∧ e u u' := Iff.rfl

/-- Monotonicity of `Relation.JoinMod` in the two reduction relation arguments. -/
theorem joinMod_mono {e r r' p p' : α → α → Prop} (hr : r ≤ r') (hp : p ≤ p')
    {s t : α} (h : JoinMod e r p s t) : JoinMod e r' p' s t :=
  let ⟨u, u', hsu, htu', he⟩ := h; ⟨u, u', hr s u hsu, hp t u' htu', he⟩

/-- Monotonicity of `Relation.JoinMod` in the equivalence relation argument. -/
theorem joinMod_mono_eqv {e e' r p : α → α → Prop} (he : e ≤ e')
    {s t : α} (h : JoinMod e r p s t) : JoinMod e' r p s t :=
  let ⟨u, u', hsu, htu', hu⟩ := h; ⟨u, u', hsu, htu', he u u' hu⟩

/-- Ordinary parameterized joinability implies joinability modulo any reflexive relation `e`. -/
theorem joinMod_of_joinRel {e r p : α → α → Prop} [Std.Refl e]
    {s t : α} (h : JoinRel r p s t) : JoinMod e r p s t :=
  let ⟨u, hsu, htu⟩ := h; ⟨u, u, hsu, htu, Std.Refl.refl u⟩

/-- Symmetry of `Relation.JoinMod` when `e` is symmetric. -/
theorem joinMod_symm {e r p : α → α → Prop} [Std.Symm e]
    {s t : α} (h : JoinMod e r p s t) : JoinMod e p r t s :=
  let ⟨u, u', hsu, htu', he⟩ := h; ⟨u', u, htu', hsu, symm_of e he⟩

end PeaksAndParameterizedJoins

section CompactJoinabilityVariants

variable {α : Type u}

/-- Left-strict joinability: `TransGen r` on the left and `ReflTransGen r` on the right. -/
def LeftStrictJoinable (r : α → α → Prop) : α → α → Prop := JoinRel (TransGen r) (ReflTransGen r)

/-- Definitional identification of `Relation.LeftStrictJoinable`. -/
theorem leftStrictJoinable_def (r : α → α → Prop) :
    LeftStrictJoinable r = JoinRel (TransGen r) (ReflTransGen r) := rfl

/-- Characterization of `Relation.LeftStrictJoinable r s t`. -/
@[simp] theorem leftStrictJoinable_iff {r : α → α → Prop} {s t : α} :
    LeftStrictJoinable r s t ↔ ∃ u, TransGen r s u ∧ ReflTransGen r t u := Iff.rfl

/-- Right-strict joinability: `ReflTransGen r` on the left and `TransGen r` on the right. -/
def RightStrictJoinable (r : α → α → Prop) : α → α → Prop := JoinRel (ReflTransGen r) (TransGen r)

/-- Definitional identification of `Relation.RightStrictJoinable`. -/
theorem rightStrictJoinable_def (r : α → α → Prop) :
    RightStrictJoinable r = JoinRel (ReflTransGen r) (TransGen r) := rfl

/-- Characterization of `Relation.RightStrictJoinable r s t`. -/
@[simp] theorem rightStrictJoinable_iff {r : α → α → Prop} {s t : α} :
    RightStrictJoinable r s t ↔ ∃ u, ReflTransGen r s u ∧ TransGen r t u := Iff.rfl

/-- Two-sided strict joinability: `TransGen r` on both sides. -/
def StrictJoinable (r : α → α → Prop) : α → α → Prop := JoinRel (TransGen r) (TransGen r)

/-- Definitional identification of `Relation.StrictJoinable`. -/
theorem strictJoinable_def (r : α → α → Prop) :
    StrictJoinable r = JoinRel (TransGen r) (TransGen r) := rfl

/-- Characterization of `Relation.StrictJoinable r s t`. -/
@[simp] theorem strictJoinable_iff {r : α → α → Prop} {s t : α} :
    StrictJoinable r s t ↔ ∃ u, TransGen r s u ∧ TransGen r t u := Iff.rfl

/-- Joinability modulo `e`: `ReflTransGen r` on both sides ending at `e`-related elements. -/
def JoinableMod (e r : α → α → Prop) : α → α → Prop :=
  JoinMod e (ReflTransGen r) (ReflTransGen r)

/-- Definitional identification of `Relation.JoinableMod`. -/
theorem joinableMod_def (e r : α → α → Prop) :
    JoinableMod e r = JoinMod e (ReflTransGen r) (ReflTransGen r) := rfl

/-- Characterization of `Relation.JoinableMod e r s t`. -/
@[simp] theorem joinableMod_iff {e r : α → α → Prop} {s t : α} :
    JoinableMod e r s t ↔ ∃ u u', ReflTransGen r s u ∧ ReflTransGen r t u' ∧ e u u' := Iff.rfl

/-- Left-strict joinability modulo `e`: `TransGen r` on the left and `ReflTransGen r` on the right
ending at `e`-related elements. -/
def LeftStrictJoinableMod (e r : α → α → Prop) : α → α → Prop :=
  JoinMod e (TransGen r) (ReflTransGen r)

/-- Definitional identification of `Relation.LeftStrictJoinableMod`. -/
theorem leftStrictJoinableMod_def (e r : α → α → Prop) :
    LeftStrictJoinableMod e r = JoinMod e (TransGen r) (ReflTransGen r) := rfl

/-- Characterization of `Relation.LeftStrictJoinableMod e r s t`. -/
@[simp] theorem leftStrictJoinableMod_iff {e r : α → α → Prop} {s t : α} :
    LeftStrictJoinableMod e r s t ↔
      ∃ u u', TransGen r s u ∧ ReflTransGen r t u' ∧ e u u' := Iff.rfl

/-- Right-strict joinability modulo `e`: `ReflTransGen r` on the left and `TransGen r` on the
right ending at `e`-related elements. -/
def RightStrictJoinableMod (e r : α → α → Prop) : α → α → Prop :=
  JoinMod e (ReflTransGen r) (TransGen r)

/-- Definitional identification of `Relation.RightStrictJoinableMod`. -/
theorem rightStrictJoinableMod_def (e r : α → α → Prop) :
    RightStrictJoinableMod e r = JoinMod e (ReflTransGen r) (TransGen r) := rfl

/-- Characterization of `Relation.RightStrictJoinableMod e r s t`. -/
@[simp] theorem rightStrictJoinableMod_iff {e r : α → α → Prop} {s t : α} :
    RightStrictJoinableMod e r s t ↔
      ∃ u u', ReflTransGen r s u ∧ TransGen r t u' ∧ e u u' := Iff.rfl

/-- Two-sided strict joinability modulo `e`: `TransGen r` on both sides ending at `e`-related
elements. -/
def StrictJoinableMod (e r : α → α → Prop) : α → α → Prop :=
  JoinMod e (TransGen r) (TransGen r)

/-- Definitional identification of `Relation.StrictJoinableMod`. -/
theorem strictJoinableMod_def (e r : α → α → Prop) :
    StrictJoinableMod e r = JoinMod e (TransGen r) (TransGen r) := rfl

/-- Characterization of `Relation.StrictJoinableMod e r s t`. -/
@[simp] theorem strictJoinableMod_iff {e r : α → α → Prop} {s t : α} :
    StrictJoinableMod e r s t ↔ ∃ u u', TransGen r s u ∧ TransGen r t u' ∧ e u u' := Iff.rfl

/-- Two-sided strict joinability implies left-strict joinability. -/
theorem StrictJoinable.leftStrictJoinable {r : α → α → Prop} {s t : α}
    (h : StrictJoinable r s t) : LeftStrictJoinable r s t :=
  joinRel_mono le_rfl (fun _ _ ↦ TransGen.to_reflTransGen) h

/-- Two-sided strict joinability implies right-strict joinability. -/
theorem StrictJoinable.rightStrictJoinable {r : α → α → Prop} {s t : α}
    (h : StrictJoinable r s t) : RightStrictJoinable r s t :=
  joinRel_mono (fun _ _ ↦ TransGen.to_reflTransGen) le_rfl h

/-- Left-strict joinability implies ordinary joinability. -/
theorem LeftStrictJoinable.joinable {r : α → α → Prop} {s t : α}
    (h : LeftStrictJoinable r s t) : Joinable r s t :=
  joinRel_mono (fun _ _ ↦ TransGen.to_reflTransGen) le_rfl h

/-- Right-strict joinability implies ordinary joinability. -/
theorem RightStrictJoinable.joinable {r : α → α → Prop} {s t : α}
    (h : RightStrictJoinable r s t) : Joinable r s t :=
  joinRel_mono le_rfl (fun _ _ ↦ TransGen.to_reflTransGen) h

/-- Two-sided strict joinability implies ordinary joinability. -/
theorem StrictJoinable.joinable {r : α → α → Prop} {s t : α}
    (h : StrictJoinable r s t) : Joinable r s t := h.leftStrictJoinable.joinable

/-- Swapping endpoints turns left-strict joinability into right-strict joinability. -/
theorem LeftStrictJoinable.symm {r : α → α → Prop} {s t : α}
    (h : LeftStrictJoinable r s t) : RightStrictJoinable r t s := joinRel_symm h

/-- Swapping endpoints turns right-strict joinability into left-strict joinability. -/
theorem RightStrictJoinable.symm {r : α → α → Prop} {s t : α}
    (h : RightStrictJoinable r s t) : LeftStrictJoinable r t s := joinRel_symm h

/-- Two-sided strict joinability is symmetric. -/
theorem StrictJoinable.symm {r : α → α → Prop} {s t : α}
    (h : StrictJoinable r s t) : StrictJoinable r t s := joinRel_symm h

/-- Ordinary joinability implies joinability modulo any reflexive relation `e`. -/
theorem Joinable.joinableMod {e r : α → α → Prop} [Std.Refl e] {s t : α}
    (h : Joinable r s t) : JoinableMod e r s t := joinMod_of_joinRel h

/-- Two-sided strict joinability modulo `e` implies left-strict joinability modulo `e`. -/
theorem StrictJoinableMod.leftStrictJoinableMod {e r : α → α → Prop} {s t : α}
    (h : StrictJoinableMod e r s t) : LeftStrictJoinableMod e r s t :=
  joinMod_mono le_rfl (fun _ _ ↦ TransGen.to_reflTransGen) h

/-- Two-sided strict joinability modulo `e` implies right-strict joinability modulo `e`. -/
theorem StrictJoinableMod.rightStrictJoinableMod {e r : α → α → Prop} {s t : α}
    (h : StrictJoinableMod e r s t) : RightStrictJoinableMod e r s t :=
  joinMod_mono (fun _ _ ↦ TransGen.to_reflTransGen) le_rfl h

/-- Left-strict joinability modulo `e` implies joinability modulo `e`. -/
theorem LeftStrictJoinableMod.joinableMod {e r : α → α → Prop} {s t : α}
    (h : LeftStrictJoinableMod e r s t) : JoinableMod e r s t :=
  joinMod_mono (fun _ _ ↦ TransGen.to_reflTransGen) le_rfl h

/-- Right-strict joinability modulo `e` implies joinability modulo `e`. -/
theorem RightStrictJoinableMod.joinableMod {e r : α → α → Prop} {s t : α}
    (h : RightStrictJoinableMod e r s t) : JoinableMod e r s t :=
  joinMod_mono le_rfl (fun _ _ ↦ TransGen.to_reflTransGen) h

/-- Two-sided strict joinability modulo `e` implies joinability modulo `e`. -/
theorem StrictJoinableMod.joinableMod {e r : α → α → Prop} {s t : α}
    (h : StrictJoinableMod e r s t) : JoinableMod e r s t :=
  h.leftStrictJoinableMod.joinableMod

/-- Joinability modulo a reflexive relation `e` is reflexive. -/
theorem JoinableMod.refl (e r : α → α → Prop) [Std.Refl e] (s : α) : JoinableMod e r s s :=
  ⟨s, s, .refl, .refl, Std.Refl.refl s⟩

/-- `Std.Refl` instance for `Relation.JoinableMod e r` when `e` is reflexive. -/
instance instReflJoinableMod (e r : α → α → Prop) [Std.Refl e] : Std.Refl (JoinableMod e r) :=
  ⟨JoinableMod.refl e r⟩

/-- Two `e`-related elements are joinable modulo `e` in zero reduction steps. -/
theorem JoinableMod.of_eqv {e r : α → α → Prop} {s t : α} (h : e s t) : JoinableMod e r s t :=
  ⟨s, t, .refl, .refl, h⟩

/-- Multi-step reduction `ReflTransGen r s t` implies `JoinableMod e r s t` for reflexive `e`. -/
theorem JoinableMod.of_reflTransGen_left {e r : α → α → Prop} [Std.Refl e] {s t : α}
    (h : ReflTransGen r s t) : JoinableMod e r s t := ⟨t, t, h, .refl, Std.Refl.refl t⟩

/-- Multi-step reduction `ReflTransGen r t s` implies `JoinableMod e r s t` for reflexive `e`. -/
theorem JoinableMod.of_reflTransGen_right {e r : α → α → Prop} [Std.Refl e] {s t : α}
    (h : ReflTransGen r t s) : JoinableMod e r s t := ⟨s, s, .refl, h, Std.Refl.refl s⟩

/-- Joinability modulo a symmetric relation `e` is symmetric. -/
theorem JoinableMod.symm {e r : α → α → Prop} [Std.Symm e] {s t : α}
    (h : JoinableMod e r s t) : JoinableMod e r t s := joinMod_symm h

/-- `Std.Symm` instance for `Relation.JoinableMod e r` when `e` is symmetric. -/
instance instSymmJoinableMod (e r : α → α → Prop) [Std.Symm e] : Std.Symm (JoinableMod e r) :=
  ⟨fun _ _ ↦ JoinableMod.symm⟩

/-- Swapping endpoints turns left-strict joinability modulo symmetric `e` into right-strict
joinability modulo `e`. -/
theorem LeftStrictJoinableMod.symm {e r : α → α → Prop} [Std.Symm e] {s t : α}
    (h : LeftStrictJoinableMod e r s t) : RightStrictJoinableMod e r t s := joinMod_symm h

/-- Swapping endpoints turns right-strict joinability modulo symmetric `e` into left-strict
joinability modulo `e`. -/
theorem RightStrictJoinableMod.symm {e r : α → α → Prop} [Std.Symm e] {s t : α}
    (h : RightStrictJoinableMod e r s t) : LeftStrictJoinableMod e r t s := joinMod_symm h

/-- Two-sided strict joinability modulo a symmetric relation `e` is symmetric. -/
theorem StrictJoinableMod.symm {e r : α → α → Prop} [Std.Symm e] {s t : α}
    (h : StrictJoinableMod e r s t) : StrictJoinableMod e r t s := joinMod_symm h

/-- Monotonicity of `Relation.JoinableMod` in the reduction relation. -/
theorem JoinableMod.mono {e r r' : α → α → Prop} (hr : r ≤ r') {s t : α}
    (h : JoinableMod e r s t) : JoinableMod e r' s t :=
  joinMod_mono (ReflTransGen.mono hr) (ReflTransGen.mono hr) h

/-- Monotonicity of `Relation.JoinableMod` in the equivalence relation. -/
theorem JoinableMod.mono_eqv {e e' r : α → α → Prop} (he : e ≤ e') {s t : α}
    (h : JoinableMod e r s t) : JoinableMod e' r s t := joinMod_mono_eqv he h

/-- Monotonicity of `Relation.LeftStrictJoinableMod` in the reduction relation. -/
theorem LeftStrictJoinableMod.mono {e r r' : α → α → Prop} (hr : r ≤ r') {s t : α}
    (h : LeftStrictJoinableMod e r s t) : LeftStrictJoinableMod e r' s t :=
  joinMod_mono (TransGen.mono hr) (ReflTransGen.mono hr) h

/-- Monotonicity of `Relation.RightStrictJoinableMod` in the reduction relation. -/
theorem RightStrictJoinableMod.mono {e r r' : α → α → Prop} (hr : r ≤ r') {s t : α}
    (h : RightStrictJoinableMod e r s t) : RightStrictJoinableMod e r' s t :=
  joinMod_mono (ReflTransGen.mono hr) (TransGen.mono hr) h

end CompactJoinabilityVariants

section AbstractRewritingModulo

variable {α : Type u}

/-- One-step rewriting modulo `e`: `RewriteMod e r = Comp (Comp e r) e`. -/
def RewriteMod (e r : α → α → Prop) : α → α → Prop := Comp (Comp e r) e

/-- Definitional identification of `Relation.RewriteMod`. -/
theorem rewriteMod_def (e r : α → α → Prop) : RewriteMod e r = Comp (Comp e r) e := rfl

/-- Characterization of `Relation.RewriteMod e r a b`. -/
@[simp] theorem rewriteMod_iff {e r : α → α → Prop} {a b : α} :
    RewriteMod e r a b ↔ ∃ a' b', e a a' ∧ r a' b' ∧ e b' b :=
  ⟨fun ⟨b', ⟨a', ha, hr⟩, hb⟩ ↦ ⟨a', b', ha, hr, hb⟩,
    fun ⟨a', b', ha, hr, hb⟩ ↦ ⟨b', ⟨a', ha, hr⟩, hb⟩⟩

/-- Monotonicity of `Relation.RewriteMod` in both relation arguments. -/
theorem rewriteMod_mono {e e' r r' : α → α → Prop} (he : e ≤ e') (hr : r ≤ r')
    {a b : α} (h : RewriteMod e r a b) : RewriteMod e' r' a b := by
  rcases rewriteMod_iff.mp h with ⟨a', b', ha, hab, hb⟩
  exact rewriteMod_iff.mpr ⟨a', b', he a a' ha, hr a' b' hab, he b' b hb⟩

/-- Every `r`-step is a `RewriteMod e r`-step when `e` is reflexive. -/
theorem le_rewriteMod {e r : α → α → Prop} [Std.Refl e] : r ≤ RewriteMod e r :=
  fun a b hab ↦ rewriteMod_iff.mpr ⟨a, b, Std.Refl.refl a, hab, Std.Refl.refl b⟩

/-- Left absorption of a transitive relation `e` into `RewriteMod e r`. -/
theorem rewriteMod_of_eqv_left {e r : α → α → Prop} [IsTrans α e] {a b c : α}
    (hab : e a b) (hbc : RewriteMod e r b c) : RewriteMod e r a c := by
  rcases rewriteMod_iff.mp hbc with ⟨b', c', hbb', hb'c', hc'c⟩
  exact rewriteMod_iff.mpr ⟨b', c', trans_of e hab hbb', hb'c', hc'c⟩

/-- Right absorption of a transitive relation `e` into `RewriteMod e r`. -/
theorem rewriteMod_of_eqv_right {e r : α → α → Prop} [IsTrans α e] {a b c : α}
    (hab : RewriteMod e r a b) (hbc : e b c) : RewriteMod e r a c := by
  rcases rewriteMod_iff.mp hab with ⟨a', b', haa', ha'b', hb'b⟩
  exact rewriteMod_iff.mpr ⟨a', b', haa', ha'b', trans_of e hb'b hbc⟩

/-- One-step conversion step with respect to equational steps `e₁` and reduction steps `r`. -/
def ConversionStep (e₁ r : α → α → Prop) (a b : α) : Prop := e₁ a b ∨ r a b ∨ r b a

/-- Definitional expansion of `Relation.ConversionStep`. -/
theorem conversionStep_def (e₁ r : α → α → Prop) (a b : α) :
    ConversionStep e₁ r a b = (e₁ a b ∨ r a b ∨ r b a) := rfl

/-- Characterization of `Relation.ConversionStep e₁ r a b`. -/
@[simp] theorem conversionStep_iff {e₁ r : α → α → Prop} {a b : α} :
    ConversionStep e₁ r a b ↔ e₁ a b ∨ r a b ∨ r b a := Iff.rfl

/-- `Std.Symm` instance for `Relation.ConversionStep e₁ r` when `e₁` is symmetric. -/
instance instSymmConversionStep (e₁ r : α → α → Prop) [Std.Symm e₁] :
    Std.Symm (ConversionStep e₁ r) :=
  ⟨fun _ _ h ↦ h.elim (fun he ↦ Or.inl (symm_of e₁ he)) fun hr ↦ Or.inr hr.symm⟩

/-- Multi-step equational steps embed into multi-step conversion `ConversionStep e₁ r`. -/
theorem reflTransGen_eqv_le_conversionStep (e₁ r : α → α → Prop) :
    ReflTransGen e₁ ≤ ReflTransGen (ConversionStep e₁ r) :=
  ReflTransGen.mono fun _ _ h ↦ Or.inl h

/-- Multi-step reduction embeds into multi-step conversion `ConversionStep e₁ r`. -/
theorem reflTransGen_rel_le_conversionStep (e₁ r : α → α → Prop) :
    ReflTransGen r ≤ ReflTransGen (ConversionStep e₁ r) :=
  ReflTransGen.mono fun _ _ h ↦ Or.inr (Or.inl h)

/-- Multi-step rewriting modulo `ReflTransGen e₁` embeds into multi-step conversion. -/
theorem reflTransGen_rewriteMod_le_conversionStep (e₁ r : α → α → Prop) :
    ReflTransGen (RewriteMod (ReflTransGen e₁) r) ≤ ReflTransGen (ConversionStep e₁ r) := by
  intro a b hab
  induction hab with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases rewriteMod_iff.mp hstep with ⟨a', b', ha, hr, hb⟩
    exact ih.trans ((reflTransGen_eqv_le_conversionStep e₁ r _ _ ha).trans
      (ReflTransGen.head (Or.inr (Or.inl hr))
        (reflTransGen_eqv_le_conversionStep e₁ r _ _ hb)))

/-- Multi-step conversion `ReflTransGen (ConversionStep e₁ r)` is symmetric for symmetric `e₁`. -/
theorem reflTransGen_conversionStep_symm {e₁ r : α → α → Prop} [Std.Symm e₁] {a b : α}
    (h : ReflTransGen (ConversionStep e₁ r) a b) : ReflTransGen (ConversionStep e₁ r) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ReflTransGen.head (symm_of (ConversionStep e₁ r) hstep) ih

/-- Multi-step conversion `ReflTransGen (ConversionStep e₁ r)` is an equivalence relation. -/
theorem equivalence_reflTransGen_conversionStep (e₁ r : α → α → Prop) [Std.Symm e₁] :
    Equivalence (ReflTransGen (ConversionStep e₁ r)) :=
  ⟨fun _ ↦ .refl, fun h ↦ reflTransGen_conversionStep_symm h, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Elements joinable modulo `ReflTransGen e₁` under `RewriteMod (ReflTransGen e₁) r` are
convertible under `ReflTransGen (ConversionStep e₁ r)`. -/
theorem joinableMod_le_reflTransGen_conversionStep {e₁ r : α → α → Prop} [Std.Symm e₁] {a b : α}
    (h : JoinableMod (ReflTransGen e₁) (RewriteMod (ReflTransGen e₁) r) a b) :
    ReflTransGen (ConversionStep e₁ r) a b := by
  rcases h with ⟨u, u', hau, hbu', huu'⟩
  exact (reflTransGen_rewriteMod_le_conversionStep e₁ r a u hau).trans
    ((reflTransGen_eqv_le_conversionStep e₁ r u u' huu').trans
      (reflTransGen_conversionStep_symm
        (reflTransGen_rewriteMod_le_conversionStep e₁ r b u' hbu')))

/-- Termination modulo `e`: `RewriteMod e r` is terminating. -/
def IsTerminatingMod (e r : α → α → Prop) : Prop := IsTerminating (RewriteMod e r)

/-- Definitional expansion of `Relation.IsTerminatingMod`. -/
theorem isTerminatingMod_def (e r : α → α → Prop) :
    IsTerminatingMod e r = IsTerminating (RewriteMod e r) := rfl

/-- Characterization of `Relation.IsTerminatingMod e r`. -/
@[simp] theorem isTerminatingMod_iff {e r : α → α → Prop} :
    IsTerminatingMod e r ↔ IsTerminating (RewriteMod e r) := Iff.rfl

/-- Termination modulo a reflexive relation `e` implies ordinary termination of `r`. -/
theorem IsTerminatingMod.isTerminating {e r : α → α → Prop} [Std.Refl e]
    (h : IsTerminatingMod e r) : IsTerminating r :=
  Subrelation.wf (fun {b a} hab ↦ le_rewriteMod a b hab) h

/-- Weak normalization: every element admits some normal form under `r`. -/
def IsNormalizing (r : α → α → Prop) : Prop := ∀ a, ∃ b, HasNormalForm r a b

/-- Definitional expansion of `Relation.IsNormalizing`. -/
theorem isNormalizing_def (r : α → α → Prop) :
    IsNormalizing r = (∀ a, ∃ b, HasNormalForm r a b) := rfl

/-- Characterization of `Relation.IsNormalizing r`. -/
@[simp] theorem isNormalizing_iff {r : α → α → Prop} :
    IsNormalizing r ↔ ∀ a, ∃ b, HasNormalForm r a b := Iff.rfl

/-- Every terminating relation is weakly normalizing. -/
theorem IsTerminating.isNormalizing {r : α → α → Prop} (h : IsTerminating r) : IsNormalizing r :=
  exists_hasNormalForm_of_isTerminating h

/-- Confluence modulo `e` of `RewriteMod e r`. -/
def IsConfluentMod (e r : α → α → Prop) : Prop :=
  ∀ s t t', ReflTransGen (RewriteMod e r) s t → ReflTransGen (RewriteMod e r) s t' →
    JoinableMod e (RewriteMod e r) t t'

/-- Definitional expansion of `Relation.IsConfluentMod`. -/
theorem isConfluentMod_def (e r : α → α → Prop) :
    IsConfluentMod e r = (∀ s t t', ReflTransGen (RewriteMod e r) s t →
      ReflTransGen (RewriteMod e r) s t' → JoinableMod e (RewriteMod e r) t t') := rfl

/-- Characterization of `Relation.IsConfluentMod e r`. -/
@[simp] theorem isConfluentMod_iff {e r : α → α → Prop} :
    IsConfluentMod e r ↔ ∀ s t t', ReflTransGen (RewriteMod e r) s t →
      ReflTransGen (RewriteMod e r) s t' → JoinableMod e (RewriteMod e r) t t' := Iff.rfl

/-- Ordinary confluence of `RewriteMod e r` implies confluence modulo any reflexive `e`. -/
theorem IsConfluent.isConfluentMod {e r : α → α → Prop} [Std.Refl e]
    (h : IsConfluent (RewriteMod e r)) : IsConfluentMod e r :=
  fun s t t' hst hst' ↦ (h s t t' hst hst').joinableMod

/-- Parameterized Church--Rosser property modulo `e₁` with respect to an intermediate `rE`. -/
def IsChurchRosserModWith (e₁ r rE : α → α → Prop) : Prop :=
  ∀ t t', ReflTransGen (ConversionStep e₁ r) t t' → JoinableMod (ReflTransGen e₁) rE t t'

/-- Definitional expansion of `Relation.IsChurchRosserModWith`. -/
theorem isChurchRosserModWith_def (e₁ r rE : α → α → Prop) :
    IsChurchRosserModWith e₁ r rE = (∀ t t', ReflTransGen (ConversionStep e₁ r) t t' →
      JoinableMod (ReflTransGen e₁) rE t t') := rfl

/-- Characterization of `Relation.IsChurchRosserModWith e₁ r rE`. -/
@[simp] theorem isChurchRosserModWith_iff {e₁ r rE : α → α → Prop} :
    IsChurchRosserModWith e₁ r rE ↔ ∀ t t', ReflTransGen (ConversionStep e₁ r) t t' →
      JoinableMod (ReflTransGen e₁) rE t t' := Iff.rfl

/-- Monotonicity of `Relation.IsChurchRosserModWith` in the intermediate reduction relation `rE`. -/
theorem IsChurchRosserModWith.mono {e₁ r rE rE' : α → α → Prop}
    (h : IsChurchRosserModWith e₁ r rE) (hr : rE ≤ rE') : IsChurchRosserModWith e₁ r rE' :=
  fun t t' htt' ↦ (h t t' htt').mono hr

/-- Church--Rosser property modulo `e₁` for `r`, using `RewriteMod (ReflTransGen e₁) r`. -/
def IsChurchRosserMod (e₁ r : α → α → Prop) : Prop :=
  IsChurchRosserModWith e₁ r (RewriteMod (ReflTransGen e₁) r)

/-- Definitional expansion of `Relation.IsChurchRosserMod`. -/
theorem isChurchRosserMod_def (e₁ r : α → α → Prop) :
    IsChurchRosserMod e₁ r = IsChurchRosserModWith e₁ r (RewriteMod (ReflTransGen e₁) r) := rfl

/-- Characterization of `Relation.IsChurchRosserMod e₁ r`. -/
@[simp] theorem isChurchRosserMod_iff {e₁ r : α → α → Prop} :
    IsChurchRosserMod e₁ r ↔ IsChurchRosserModWith e₁ r (RewriteMod (ReflTransGen e₁) r) := Iff.rfl

/-- The Church--Rosser property modulo a symmetric relation `e₁` implies confluence modulo
`ReflTransGen e₁`. -/
theorem IsChurchRosserMod.isConfluentMod {e₁ r : α → α → Prop} [Std.Symm e₁]
    (h : IsChurchRosserMod e₁ r) : IsConfluentMod (ReflTransGen e₁) r :=
  fun s t t' hst hst' ↦ h t t' ((reflTransGen_conversionStep_symm
    (reflTransGen_rewriteMod_le_conversionStep e₁ r s t hst)).trans
      (reflTransGen_rewriteMod_le_conversionStep e₁ r s t' hst'))

/-- Local confluence modulo `e` of `rE` against `r`. -/
def IsLocallyConfluentModWith (e rE r : α → α → Prop) : Prop :=
  ∀ s t t', rE s t → r s t' → JoinableMod e rE t t'

/-- Definitional expansion of `Relation.IsLocallyConfluentModWith`. -/
theorem isLocallyConfluentModWith_def (e rE r : α → α → Prop) :
    IsLocallyConfluentModWith e rE r = (∀ s t t', rE s t → r s t' → JoinableMod e rE t t') := rfl

/-- Characterization of `Relation.IsLocallyConfluentModWith e rE r`. -/
@[simp] theorem isLocallyConfluentModWith_iff {e rE r : α → α → Prop} :
    IsLocallyConfluentModWith e rE r ↔ ∀ s t t', rE s t → r s t' → JoinableMod e rE t t' := Iff.rfl

/-- Local coherence of `rE` modulo `e₁`: any cliff `t ←_{rE} s ↔_{e₁} t'` is right-strictly
joinable modulo `ReflTransGen e₁` using `rE`. -/
def IsLocallyCoherentMod (e₁ rE : α → α → Prop) : Prop :=
  ∀ s t t', rE s t → e₁ s t' → RightStrictJoinableMod (ReflTransGen e₁) rE t t'

/-- Definitional expansion of `Relation.IsLocallyCoherentMod`. -/
theorem isLocallyCoherentMod_def (e₁ rE : α → α → Prop) :
    IsLocallyCoherentMod e₁ rE =
      (∀ s t t', rE s t → e₁ s t' → RightStrictJoinableMod (ReflTransGen e₁) rE t t') := rfl

/-- Characterization of `Relation.IsLocallyCoherentMod e₁ rE`. -/
@[simp] theorem isLocallyCoherentMod_iff {e₁ rE : α → α → Prop} :
    IsLocallyCoherentMod e₁ rE ↔
      ∀ s t t', rE s t → e₁ s t' → RightStrictJoinableMod (ReflTransGen e₁) rE t t' := Iff.rfl

/-- Weak local coherence of `rE` modulo `e₁`: any cliff `t ←_{rE} s ↔_{e₁} t'` is joinable modulo
`ReflTransGen e₁` using `rE`. -/
def IsWeaklyLocallyCoherentMod (e₁ rE : α → α → Prop) : Prop :=
  ∀ s t t', rE s t → e₁ s t' → JoinableMod (ReflTransGen e₁) rE t t'

/-- Definitional expansion of `Relation.IsWeaklyLocallyCoherentMod`. -/
theorem isWeaklyLocallyCoherentMod_def (e₁ rE : α → α → Prop) :
    IsWeaklyLocallyCoherentMod e₁ rE =
      (∀ s t t', rE s t → e₁ s t' → JoinableMod (ReflTransGen e₁) rE t t') := rfl

/-- Characterization of `Relation.IsWeaklyLocallyCoherentMod e₁ rE`. -/
@[simp] theorem isWeaklyLocallyCoherentMod_iff {e₁ rE : α → α → Prop} :
    IsWeaklyLocallyCoherentMod e₁ rE ↔
      ∀ s t t', rE s t → e₁ s t' → JoinableMod (ReflTransGen e₁) rE t t' := Iff.rfl

/-- Local coherence modulo `e₁` implies weak local coherence modulo `e₁`. -/
theorem IsLocallyCoherentMod.isWeaklyLocallyCoherentMod {e₁ rE : α → α → Prop}
    (h : IsLocallyCoherentMod e₁ rE) : IsWeaklyLocallyCoherentMod e₁ rE :=
  fun s t t' hst hst' ↦ (h s t t' hst hst').joinableMod

/-- Huet's confluence modulo `e` for `r`. -/
def IsHuetConfluentMod (e r : α → α → Prop) : Prop :=
  ∀ s s' t t', e s s' → ReflTransGen r s t → ReflTransGen r s' t' → JoinableMod e r t t'

/-- Definitional expansion of `Relation.IsHuetConfluentMod`. -/
theorem isHuetConfluentMod_def (e r : α → α → Prop) :
    IsHuetConfluentMod e r = (∀ s s' t t', e s s' → ReflTransGen r s t →
      ReflTransGen r s' t' → JoinableMod e r t t') := rfl

/-- Characterization of `Relation.IsHuetConfluentMod e r`. -/
@[simp] theorem isHuetConfluentMod_iff {e r : α → α → Prop} :
    IsHuetConfluentMod e r ↔ ∀ s s' t t', e s s' → ReflTransGen r s t →
      ReflTransGen r s' t' → JoinableMod e r t t' := Iff.rfl

/-- Huet's property $\alpha$: local confluence of `r` with itself modulo `e`. -/
def HasPropertyAlpha (e r : α → α → Prop) : Prop := IsLocallyConfluentModWith e r r

/-- Definitional expansion of `Relation.HasPropertyAlpha`. -/
theorem hasPropertyAlpha_def (e r : α → α → Prop) :
    HasPropertyAlpha e r = IsLocallyConfluentModWith e r r := rfl

/-- Characterization of `Relation.HasPropertyAlpha e r`. -/
@[simp] theorem hasPropertyAlpha_iff {e r : α → α → Prop} :
    HasPropertyAlpha e r ↔ IsLocallyConfluentModWith e r r := Iff.rfl

/-- Huet's property $\gamma$: weak local coherence of `r` modulo `e₁`. -/
def HasPropertyGamma (e₁ r : α → α → Prop) : Prop := IsWeaklyLocallyCoherentMod e₁ r

/-- Definitional expansion of `Relation.HasPropertyGamma`. -/
theorem hasPropertyGamma_def (e₁ r : α → α → Prop) :
    HasPropertyGamma e₁ r = IsWeaklyLocallyCoherentMod e₁ r := rfl

/-- Characterization of `Relation.HasPropertyGamma e₁ r`. -/
@[simp] theorem hasPropertyGamma_iff {e₁ r : α → α → Prop} :
    HasPropertyGamma e₁ r ↔ IsWeaklyLocallyCoherentMod e₁ r := Iff.rfl

/-- Huet confluence modulo a reflexive relation `e` implies property $\alpha$. -/
theorem IsHuetConfluentMod.hasPropertyAlpha {e r : α → α → Prop} [Std.Refl e]
    (h : IsHuetConfluentMod e r) : HasPropertyAlpha e r :=
  fun s t t' hst hst' ↦ h s s t t' (Std.Refl.refl s) (.single hst) (.single hst')

/-- Huet confluence modulo `ReflTransGen e₁` implies property $\gamma$. -/
theorem IsHuetConfluentMod.hasPropertyGamma {e₁ r : α → α → Prop}
    (h : IsHuetConfluentMod (ReflTransGen e₁) r) : HasPropertyGamma e₁ r :=
  fun s t t' hst hst' ↦ h s t' t t' (.single hst') (.single hst) .refl

/-- Fundamental assumption of rewriting modulo `e` with an intermediate relation `rE`:
`r ≤ rE` and `rE ≤ RewriteMod e r`. -/
def FundamentalAssumption (e r rE : α → α → Prop) : Prop :=
  (∀ a b, r a b → rE a b) ∧ (∀ a b, rE a b → RewriteMod e r a b)

/-- Definitional expansion of `Relation.FundamentalAssumption`. -/
theorem fundamentalAssumption_def (e r rE : α → α → Prop) :
    FundamentalAssumption e r rE =
      ((∀ a b, r a b → rE a b) ∧ (∀ a b, rE a b → RewriteMod e r a b)) := rfl

/-- Characterization of `Relation.FundamentalAssumption e r rE`. -/
@[simp] theorem fundamentalAssumption_iff {e r rE : α → α → Prop} :
    FundamentalAssumption e r rE ↔
      (∀ a b, r a b → rE a b) ∧ (∀ a b, rE a b → RewriteMod e r a b) := Iff.rfl

/-- `RewriteMod e r` satisfies the fundamental assumption for any reflexive relation `e`. -/
theorem fundamentalAssumption_rewriteMod (e r : α → α → Prop) [Std.Refl e] :
    FundamentalAssumption e r (RewriteMod e r) := ⟨le_rewriteMod, fun _ _ h ↦ h⟩

/-- `r` itself satisfies the fundamental assumption for any reflexive relation `e`. -/
theorem fundamentalAssumption_self (e r : α → α → Prop) [Std.Refl e] :
    FundamentalAssumption e r r := ⟨fun _ _ h ↦ h, le_rewriteMod⟩

/-- Under the fundamental assumption, termination modulo `e` implies termination of `rE`. -/
theorem FundamentalAssumption.isTerminating {e r rE : α → α → Prop}
    (hfa : FundamentalAssumption e r rE) (hterm : IsTerminatingMod e r) : IsTerminating rE :=
  Subrelation.wf (fun {b a} hab ↦ hfa.2 a b hab) hterm

end AbstractRewritingModulo

section Witnesses

/-- Three-element sharpness witness on `Fin 3`: identifying `1` and `2` under `e` with single rule
`0 → 1`, the system is terminating, confluent, Church--Rosser, and Huet-confluent modulo `e`,
while `RewriteMod e r` fails ordinary confluence. -/
theorem exists_isConfluentMod_and_not_isConfluent_rewriteMod_fin3 :
    ∃ (e r : Fin 3 → Fin 3 → Prop),
      Equivalence e ∧ IsTerminatingMod e r ∧ IsConfluentMod e r ∧
        IsChurchRosserMod e r ∧ IsHuetConfluentMod e r ∧ ¬ IsConfluent (RewriteMod e r) := by
  let e : Fin 3 → Fin 3 → Prop := fun x y ↦ x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ y = 1
  have heqv : Equivalence e := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun h1 h2 ↦ ?_⟩
    · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]
    · rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · rcases h2 with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
        exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), absurd h (by decide), Or.inl rfl]
      · rcases h2 with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
        exacts [Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl, absurd h (by decide)]
  have hrt_e : ReflTransGen e = e := by
    funext x y; apply propext; constructor
    · intro h; induction h with
      | refl => exact heqv.refl _
      | tail _ hstep ih => exact heqv.trans ih hstep
    · exact ReflTransGen.single
  have hrm : ∀ a b, RewriteMod e r a b ↔ a = 0 ∧ (b = 1 ∨ b = 2) := by
    intro a b; rw [rewriteMod_iff]; constructor
    · rintro ⟨a', b', ha, ⟨rfl, rfl⟩, hb⟩; constructor
      · rcases ha with rfl | ⟨_, h⟩ | ⟨_, h⟩
        exacts [rfl, absurd h (by decide), absurd h (by decide)]
      · rcases hb with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd h (by decide)]
    · rintro ⟨rfl, rfl | rfl⟩
      · exact ⟨0, 1, Or.inl rfl, ⟨rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨0, 1, Or.inl rfl, ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hterm : IsTerminatingMod e r := Subrelation.wf
    (fun {b a} hab ↦ by
      change 3 - b.val < 3 - a.val
      rcases (hrm a b).mp hab with ⟨rfl, rfl | rfl⟩ <;> decide)
    (InvImage.wf (fun x : Fin 3 ↦ 3 - x.val) wellFounded_lt)
  have hto1 : ∀ x : Fin 3, ReflTransGen (RewriteMod e r) x 1 ∨ e x 1 := by
    rintro ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact Or.inl (.single ((hrm 0 1).mpr ⟨rfl, Or.inl rfl⟩))
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hjoin : ∀ t t' : Fin 3, JoinableMod e (RewriteMod e r) t t' := fun t t' ↦ by
    rcases hto1 t with ht | ht <;> rcases hto1 t' with ht' | ht'
    · exact ⟨1, 1, ht, ht', heqv.refl 1⟩
    · exact ⟨1, t', ht, .refl, heqv.symm ht'⟩
    · exact ⟨t, 1, .refl, ht', ht⟩
    · exact ⟨t, t', .refl, .refl, heqv.trans ht (heqv.symm ht')⟩
  have hhuet : IsHuetConfluentMod e r := by
    intro s s' t t' hss' hst hst'
    have hr_step : ∀ x y, ReflTransGen r x y → x = y ∨ (x = 0 ∧ y = 1) := by
      intro x y h; induction h with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        rcases hstep with ⟨rfl, rfl⟩
        rcases ih with rfl | ⟨_, h10⟩
        exacts [Or.inr ⟨rfl, rfl⟩, absurd h10 (by decide)]
    rcases hr_step s t hst with rfl | ⟨rfl, rfl⟩ <;>
      rcases hr_step s' t' hst' with rfl | ⟨rfl, rfl⟩
    · exact ⟨s, s', .refl, .refl, hss'⟩
    · rcases hss' with rfl | ⟨_, h⟩ | ⟨_, h⟩
      exacts [⟨1, 1, .single ⟨rfl, rfl⟩, .refl, heqv.refl 1⟩,
        absurd h (by decide), absurd h (by decide)]
    · rcases hss' with rfl | ⟨h, _⟩ | ⟨h, _⟩
      exacts [⟨1, 1, .refl, .single ⟨rfl, rfl⟩, heqv.refl 1⟩,
        absurd h (by decide), absurd h (by decide)]
    · exact ⟨1, 1, .refl, .refl, heqv.refl 1⟩
  have hn1 : IsNormalForm (RewriteMod e r) 1 := fun _ h ↦
    absurd ((hrm 1 _).mp h).1 (by decide)
  have hn2 : IsNormalForm (RewriteMod e r) 2 := fun _ h ↦
    absurd ((hrm 2 _).mp h).1 (by decide)
  refine ⟨e, r, heqv, hterm, fun _ t t' _ _ ↦ hjoin t t',
    fun t t' _ ↦ by rw [hrt_e]; exact hjoin t t', hhuet, fun hc ↦ ?_⟩
  have heq := eq_of_joinable_of_isNormalForm
    (hc 0 1 2 (.single ((hrm 0 1).mpr ⟨rfl, Or.inl rfl⟩))
      (.single ((hrm 0 2).mpr ⟨rfl, Or.inr rfl⟩))) hn1 hn2
  exact absurd heq (by decide)

/-- Two-element sharpness witness on `Bool`: swapping `true` and `false` under `e₁` with rule
`true → false`, `rE` is terminating and weakly locally coherent modulo `e₁`, yet not locally
coherent modulo `e₁`. -/
theorem exists_isWeaklyLocallyCoherentMod_and_not_isLocallyCoherentMod_bool :
    ∃ (e₁ rE : Bool → Bool → Prop),
      Std.Symm e₁ ∧ IsTerminating rE ∧
        IsWeaklyLocallyCoherentMod e₁ rE ∧ ¬ IsLocallyCoherentMod e₁ rE := by
  let e₁ : Bool → Bool → Prop := fun x y ↦ x ≠ y
  let rE : Bool → Bool → Prop := fun x y ↦ x = true ∧ y = false
  have hterm : IsTerminating rE := by
    have hf : Acc (flip rE) false := ⟨false, fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩
    exact ⟨fun a ↦ Bool.casesOn a hf ⟨true, fun _ ⟨_, hy⟩ ↦ hy ▸ hf⟩⟩
  have hweak : IsWeaklyLocallyCoherentMod e₁ rE := by
    intro s t t' ⟨hs, ht⟩ hne; subst hs; subst ht
    cases t' with
    | false => exact ⟨false, false, .refl, .refl, .refl⟩
    | true => exact absurd rfl hne
  refine ⟨e₁, rE, ⟨fun _ _ h ↦ h.symm⟩, hterm, hweak, fun hcoh ↦ ?_⟩
  rcases hcoh true false false ⟨rfl, rfl⟩ (by decide) with ⟨_, u', _, hstrict, _⟩
  have hno : ∀ y, TransGen rE false y → False := by
    intro y hy; induction hy with
    | single h => exact Bool.noConfusion h.1
    | tail _ _ ih => exact ih
  exact hno u' hstrict

/-- Two-element sharpness witness on `Bool`: `true → true` and `true → false` is weakly
normalizing yet not terminating. -/
theorem exists_isNormalizing_and_not_isTerminating_bool :
    ∃ r : Bool → Bool → Prop, IsNormalizing r ∧ ¬ IsTerminating r := by
  let r : Bool → Bool → Prop := fun x _ ↦ x = true
  have hnf : IsNormalForm r false := fun _ h ↦ Bool.noConfusion h
  refine ⟨r, fun a ↦ Bool.casesOn a ⟨false, .refl, hnf⟩ ⟨false, .single rfl, hnf⟩, fun ⟨h⟩ ↦ ?_⟩
  have hloop : ∀ b : Bool, Acc (flip r) b → b = true → False := by
    intro b hb; induction hb with | intro x _ ih => exact fun hx ↦ ih x hx hx
  exact hloop true (h true) rfl

end Witnesses

end Relation
