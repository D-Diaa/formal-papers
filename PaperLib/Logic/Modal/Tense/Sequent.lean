module

public import PaperLib.Logic.Modal.Tense.Syntax
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-!
# Labelled Nested Sequent Calculus for Bidirectional Tense Logic $Kt_\Pi$

Cut-free labelled nested sequent calculus $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$ for bidirectional tense
logic over path axioms $\Pi$, together with height-preserving structural admissibility,
invertibility, and contraction:

- **Sequent calculus & derivation height**: `LabelledTenseFormula.map`, `TenseDeriv`,
  `TenseDeriv.height`, `TenseProves`, and `TenseProvesAt`.
- **Height-preserving structural & invertibility rules**: `TenseDeriv.substRelPathClosure`,
  `TenseProvesAt.equivariance`, `TenseProvesAt.weaken`, `TenseProvesAt.subst`,
  `TenseProvesAt.elimRelAtom`, `TenseProvesAt.elimRelAtomBwd`, `TenseProves.genId`,
  `TenseProvesAt.invOr`, `TenseProvesAt.invAndLeft`, `TenseProvesAt.invAndRight`,
  `TenseProvesAt.invFBox`, `TenseProvesAt.invPBox`, and `TenseProvesAt.contract`.
-/

public section

namespace PaperLib.TenseLogic

universe u v w w₁ w₂

namespace LabelledTenseFormula

/-- Rename the world label of a labelled tense formula along `f : L₁ → L₂`. -/
@[expose] def map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} (f : L₁ → L₂)
    (φ : LabelledTenseFormula L₁ V) : LabelledTenseFormula L₂ V :=
  ⟨f φ.label, φ.formula⟩

/-- Definitional unfolding of `LabelledTenseFormula.map`. -/
lemma map_def {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} (f : L₁ → L₂)
    (φ : LabelledTenseFormula L₁ V) : φ.map f = ⟨f φ.label, φ.formula⟩ := by rfl

@[simp, grind =] theorem map_label {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} (f : L₁ → L₂)
    (φ : LabelledTenseFormula L₁ V) : (φ.map f).label = f φ.label := by rfl

@[simp, grind =] theorem map_formula {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} (f : L₁ → L₂)
    (φ : LabelledTenseFormula L₁ V) : (φ.map f).formula = φ.formula := by rfl

@[simp, grind =] theorem map_id {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) :
    φ.map id = φ := by rfl

@[simp, grind =] theorem map_comp {L₁ : Type w₁} {L₂ : Type w₂} {L₃ : Type v} {V : Type u}
    (f : L₁ → L₂) (g : L₂ → L₃) (φ : LabelledTenseFormula L₁ V) :
    (φ.map f).map g = φ.map (g ∘ f) := by rfl

@[simp, grind =] theorem map_dual {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} (f : L₁ → L₂)
    (φ : LabelledTenseFormula L₁ V) : φ.dual.map f = (φ.map f).dual := by rfl

end LabelledTenseFormula

/-! ### Labelled nested sequent calculus -/

/-- Cut-free derivations in the labelled nested sequent calculus $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$
for relational context `R : List (TenseRelAtom L)` and formula list
`Γ : List (LabelledTenseFormula L V)`. -/
inductive TenseDeriv {L : Type w} {V : Type u} [DecidableEq L] («Π» : Set PathAxiom) :
    List (TenseRelAtom L) → List (LabelledTenseFormula L V) → Type (max w u)
  /-- Atomic identity axiom on `x : v` and `x : ¬v`. -/
  | id {R Γ x v} : ⟨x, .atom v⟩ ∈ Γ → ⟨x, .negAtom v⟩ ∈ Γ → TenseDeriv «Π» R Γ
  /-- Verum axiom on `x : ⊤`. -/
  | top {R Γ x} : ⟨x, .top⟩ ∈ Γ → TenseDeriv «Π» R Γ
  /-- Disjunction rule on `x : A ∨ B`. -/
  | or {R Γ x A B} :
      ⟨x, .or A B⟩ ∈ Γ → TenseDeriv «Π» R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) → TenseDeriv «Π» R Γ
  /-- Conjunction rule on `x : A ∧ B`. -/
  | and {R Γ x A B} :
      ⟨x, .and A B⟩ ∈ Γ →
      TenseDeriv «Π» R (⟨x, A⟩ :: Γ) →
      TenseDeriv «Π» R (⟨x, B⟩ :: Γ) →
      TenseDeriv «Π» R Γ
  /-- Forward diamond propagation rule on `x : ◇_F A` along a path-closed walk to `y`. -/
  | fdia {R Γ x A y} :
      ⟨x, .fdia A⟩ ∈ Γ →
      RelPathClosure «Π» R x y →
      TenseDeriv «Π» R (⟨y, A⟩ :: Γ) →
      TenseDeriv «Π» R Γ
  /-- Forward box rule on `x : □_F A` introducing fresh world label `y`. -/
  | fbox {R Γ x A y} :
      ⟨x, .fbox A⟩ ∈ Γ →
      y ∉ seqLabels R Γ →
      TenseDeriv «Π» (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) →
      TenseDeriv «Π» R Γ
  /-- Past diamond propagation rule on `x : ◇_P A` along a reverse path-closed walk from `y`. -/
  | pdia {R Γ x A y} :
      ⟨x, .pdia A⟩ ∈ Γ →
      RelPathClosure «Π» R y x →
      TenseDeriv «Π» R (⟨y, A⟩ :: Γ) →
      TenseDeriv «Π» R Γ
  /-- Past box rule on `x : □_P A` introducing fresh world label `y`. -/
  | pbox {R Γ x A y} :
      ⟨x, .pbox A⟩ ∈ Γ →
      y ∉ seqLabels R Γ →
      TenseDeriv «Π» (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) →
      TenseDeriv «Π» R Γ

namespace TenseDeriv

/-- Height of a cut-free derivation in `TenseDeriv`, assigning `0` to initial sequents (`id`, `top`)
and `1` plus the maximum premise height to inference rules. -/
@[expose] def height {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} :
    TenseDeriv «Π» R Γ → ℕ
  | .id _ _ => 0
  | .top _ => 0
  | .or _ d => d.height + 1
  | .and _ d₁ d₂ => max d₁.height d₂.height + 1
  | .fdia _ _ d => d.height + 1
  | .fbox _ _ d => d.height + 1
  | .pdia _ _ d => d.height + 1
  | .pbox _ _ d => d.height + 1

/-- Definitional unfolding of `TenseDeriv.height`. -/
lemma height_def {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    (d : TenseDeriv «Π» R Γ) :
    d.height = match d with
      | .id _ _ => 0
      | .top _ => 0
      | .or _ d₁ => d₁.height + 1
      | .and _ d₁ d₂ => max d₁.height d₂.height + 1
      | .fdia _ _ d₁ => d₁.height + 1
      | .fbox _ _ d₁ => d₁.height + 1
      | .pdia _ _ d₁ => d₁.height + 1
      | .pbox _ _ d₁ => d₁.height + 1 := by
  cases d <;> rfl

@[simp] theorem height_id {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x : L} {v : V}
    (h₁ : ⟨x, .atom v⟩ ∈ Γ) (h₂ : ⟨x, .negAtom v⟩ ∈ Γ) :
    (TenseDeriv.id («Π» := «Π») (R := R) h₁ h₂).height = 0 := by rfl

@[simp] theorem height_top {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x : L}
    (h : ⟨x, .top⟩ ∈ Γ) : (TenseDeriv.top («Π» := «Π») (R := R) h).height = 0 := by rfl

@[simp] theorem height_or {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x : L}
    {A B : TenseFormula V} (h : ⟨x, .or A B⟩ ∈ Γ)
    (d : TenseDeriv «Π» R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ)) :
    (TenseDeriv.or h d).height = d.height + 1 := by rfl

@[simp] theorem height_and {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x : L}
    {A B : TenseFormula V} (h : ⟨x, .and A B⟩ ∈ Γ)
    (d₁ : TenseDeriv «Π» R (⟨x, A⟩ :: Γ)) (d₂ : TenseDeriv «Π» R (⟨x, B⟩ :: Γ)) :
    (TenseDeriv.and h d₁ d₂).height = max d₁.height d₂.height + 1 := by rfl

@[simp] theorem height_fdia {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x y : L}
    {A : TenseFormula V} (h : ⟨x, .fdia A⟩ ∈ Γ) (hp : RelPathClosure «Π» R x y)
    (d : TenseDeriv «Π» R (⟨y, A⟩ :: Γ)) :
    (TenseDeriv.fdia h hp d).height = d.height + 1 := by rfl

@[simp] theorem height_fbox {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x y : L}
    {A : TenseFormula V} (h : ⟨x, .fbox A⟩ ∈ Γ) (hy : y ∉ seqLabels R Γ)
    (d : TenseDeriv «Π» (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ)) :
    (TenseDeriv.fbox h hy d).height = d.height + 1 := by rfl

@[simp] theorem height_pdia {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x y : L}
    {A : TenseFormula V} (h : ⟨x, .pdia A⟩ ∈ Γ) (hp : RelPathClosure «Π» R y x)
    (d : TenseDeriv «Π» R (⟨y, A⟩ :: Γ)) :
    (TenseDeriv.pdia h hp d).height = d.height + 1 := by rfl

@[simp] theorem height_pbox {L : Type w} {V : Type u} [DecidableEq L] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {x y : L}
    {A : TenseFormula V} (h : ⟨x, .pbox A⟩ ∈ Γ) (hy : y ∉ seqLabels R Γ)
    (d : TenseDeriv «Π» (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ)) :
    (TenseDeriv.pbox h hy d).height = d.height + 1 := by rfl

end TenseDeriv

/-- Provability of a labelled sequent `R ⊢ Γ` in the cut-free calculus
$\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$. -/
@[expose] def TenseProves {L : Type w} {V : Type u} [DecidableEq L] («Π» : Set PathAxiom)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) : Prop :=
  Nonempty (TenseDeriv «Π» R Γ)

/-- Definitional unfolding of `TenseProves`. -/
lemma tenseProves_def {L : Type w} {V : Type u} [DecidableEq L] («Π» : Set PathAxiom)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    TenseProves «Π» R Γ = Nonempty (TenseDeriv «Π» R Γ) := by rfl

@[simp, grind =] theorem tenseProves_iff {L : Type w} {V : Type u} [DecidableEq L]
    («Π» : Set PathAxiom) (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    TenseProves «Π» R Γ ↔ Nonempty (TenseDeriv «Π» R Γ) := by rfl

/-- Height-bounded provability `TenseProvesAt Π h R Γ`: existence of a cut-free derivation of
`R ⊢ Γ` of height at most `h`. -/
@[expose] def TenseProvesAt {L : Type w} {V : Type u} [DecidableEq L] («Π» : Set PathAxiom) (h : ℕ)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) : Prop :=
  ∃ d : TenseDeriv «Π» R Γ, d.height ≤ h

/-- Definitional unfolding of `TenseProvesAt`. -/
lemma tenseProvesAt_def {L : Type w} {V : Type u} [DecidableEq L] («Π» : Set PathAxiom) (h : ℕ)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    TenseProvesAt «Π» h R Γ = ∃ d : TenseDeriv «Π» R Γ, d.height ≤ h := by rfl

/-- Monotonicity of height-bounded provability in the height bound `h`. -/
theorem TenseProvesAt.mono_height {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {h₁ h₂ : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (hle : h₁ ≤ h₂)
    (hd : TenseProvesAt «Π» h₁ R Γ) : TenseProvesAt «Π» h₂ R Γ :=
  let ⟨d, hd⟩ := hd
  ⟨d, Nat.le_trans hd hle⟩

/-- Forgetting the height bound of `TenseProvesAt Π h R Γ` yields `TenseProves Π R Γ`. -/
theorem TenseProvesAt.toTenseProves {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (hd : TenseProvesAt «Π» h R Γ) :
    TenseProves «Π» R Γ :=
  let ⟨d, _⟩ := hd
  ⟨d⟩

/-! ### Path-closure substitution, equivariance, weakening, and bridge elimination -/

@[simp] theorem seqLabels_map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] (f : L₁ → L₂)
    (R : List (TenseRelAtom L₁)) (Γ : List (LabelledTenseFormula L₁ V)) :
    seqLabels (R.map (TenseRelAtom.map f)) (Γ.map (LabelledTenseFormula.map f)) =
      (seqLabels R Γ).image f := by
  ext z
  simp only [mem_seqLabels_iff, List.mem_map, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, h⟩ | ⟨_, ⟨φ, hφ, rfl⟩, h⟩)
    · rcases h with rfl | rfl
      · exact ⟨a.src, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl⟩
      · exact ⟨a.dst, Or.inl ⟨a, ha, Or.inr rfl⟩, rfl⟩
    · exact ⟨φ.label, Or.inr ⟨φ, hφ, rfl⟩, h⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨a, ha, rfl | rfl⟩ | ⟨φ, hφ, rfl⟩
    · exact Or.inl ⟨a.map f, ⟨a, ha, rfl⟩, Or.inl rfl⟩
    · exact Or.inl ⟨a.map f, ⟨a, ha, rfl⟩, Or.inr rfl⟩
    · exact Or.inr ⟨φ.map f, ⟨φ, hφ, rfl⟩, rfl⟩

private inductive WordSubst («Π» : Set PathAxiom) :
    List TenseModality → List TenseModality → Prop
  | nil : WordSubst «Π» [] []
  | cons {m : TenseModality} {sf s s' : List TenseModality} :
      PathAxiom.Completion «Π» ⟨m, sf⟩ →
      WordSubst «Π» s s' →
      WordSubst «Π» (m :: s) (sf ++ s')

private theorem completion_of_wordSubst_aux {«Π» : Set PathAxiom} :
    ∀ (pre : List TenseModality) {s s' : List TenseModality} {r : TenseModality},
      WordSubst «Π» s s' →
      PathAxiom.Completion «Π» ⟨r, pre ++ s⟩ →
      PathAxiom.Completion «Π» ⟨r, pre ++ s'⟩
  | _, _, _, _, .nil, hC => hC
  | pre, _, _, r, .cons hCf hsub, hC => by
    rename_i m sf s₁ _
    have hcomp : PathAxiom.IsComposition ⟨m, sf⟩ ⟨r, pre ++ m :: s₁⟩ ⟨r, pre ++ sf ++ s₁⟩ :=
      (PathAxiom.isComposition_iff _ _ _).mpr ⟨pre, s₁, by simp [List.append_assoc], rfl⟩
    simpa [List.append_assoc] using
      completion_of_wordSubst_aux (pre ++ sf) hsub
        (by simpa [List.append_assoc] using PathAxiom.Completion.comp hCf hC hcomp)

private theorem tenseWalk_subst {L₁ : Type w₁} {L₂ : Type w₂} {«Π» : Set PathAxiom}
    {R₁ : List (TenseRelAtom L₁)} {R₂ : List (TenseRelAtom L₂)} (f : L₁ → L₂)
    (hR : ∀ a ∈ R₁, RelPathClosure «Π» R₂ (f a.src) (f a.dst))
    {x y : L₁} {s : List TenseModality} (hw : TenseWalk R₁ x y s) :
    ∃ s', TenseWalk R₂ (f x) (f y) s' ∧ WordSubst «Π» s s' := by
  induction hw with
  | nil x => exact ⟨[], .nil (f x), .nil⟩
  | fwd ha _ ih =>
    obtain ⟨sf, hwf, hCf⟩ := (relPathClosure_iff «Π» R₂ (f _) (f _)).mp (hR _ ha)
    obtain ⟨s', hw', hsub⟩ := ih
    exact ⟨sf ++ s', hwf.append hw', .cons hCf hsub⟩
  | bwd ha _ ih =>
    obtain ⟨sf, hwf, hCf⟩ := (relPathClosure_iff «Π» R₂ (f _) (f _)).mp (hR _ ha)
    obtain ⟨s', hw', hsub⟩ := ih
    exact ⟨(sf.map TenseModality.flip).reverse ++ s', hwf.reverse.append hw', .cons hCf.inv hsub⟩

/-- Substituting every relational atom `a ∈ R₁` by a path-closed walk in `R₂` preserves
`RelPathClosure`. -/
theorem RelPathClosure.subst {L₁ : Type w₁} {L₂ : Type w₂} {«Π» : Set PathAxiom}
    {R₁ : List (TenseRelAtom L₁)} {R₂ : List (TenseRelAtom L₂)} (f : L₁ → L₂)
    (hR : ∀ a ∈ R₁, RelPathClosure «Π» R₂ (f a.src) (f a.dst))
    {x y : L₁} (h : RelPathClosure «Π» R₁ x y) :
    RelPathClosure «Π» R₂ (f x) (f y) := by
  obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R₁ x y).mp h
  obtain ⟨s', hw', hsub⟩ := tenseWalk_subst f hR hw
  exact (relPathClosure_iff «Π» R₂ (f x) (f y)).mpr
    ⟨s', hw', completion_of_wordSubst_aux [] hsub hC⟩

namespace TenseDeriv

/-- Rename all world labels of a cut-free derivation along an injective map `f : L₁ → L₂`. -/
def map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} [DecidableEq L₁] [DecidableEq L₂]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L₁)} {Γ : List (LabelledTenseFormula L₁ V)}
    (f : L₁ → L₂) (hf : Function.Injective f) :
    TenseDeriv «Π» R Γ →
      TenseDeriv «Π» (R.map (TenseRelAtom.map f)) (Γ.map (LabelledTenseFormula.map f))
  | .id h₁ h₂ =>
    .id (List.mem_map.mpr ⟨_, h₁, rfl⟩) (List.mem_map.mpr ⟨_, h₂, rfl⟩)
  | .top h => .top (List.mem_map.mpr ⟨_, h, rfl⟩)
  | .or h d => .or (List.mem_map.mpr ⟨_, h, rfl⟩) (d.map f hf)
  | .and h d₁ d₂ => .and (List.mem_map.mpr ⟨_, h, rfl⟩) (d₁.map f hf) (d₂.map f hf)
  | .fdia h hp d => .fdia (List.mem_map.mpr ⟨_, h, rfl⟩) (hp.map f) (d.map f hf)
  | .fbox h hy d =>
    .fbox (List.mem_map.mpr ⟨_, h, rfl⟩)
      (by simpa [seqLabels_map, hf.eq_iff] using hy) (d.map f hf)
  | .pdia h hp d => .pdia (List.mem_map.mpr ⟨_, h, rfl⟩) (hp.map f) (d.map f hf)
  | .pbox h hy d =>
    .pbox (List.mem_map.mpr ⟨_, h, rfl⟩)
      (by simpa [seqLabels_map, hf.eq_iff] using hy) (d.map f hf)

@[simp] theorem height_map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L₁)} {Γ : List (LabelledTenseFormula L₁ V)}
    (f : L₁ → L₂) (hf : Function.Injective f) (d : TenseDeriv «Π» R Γ) :
    (d.map f hf).height = d.height := by
  induction d with
  | id | top => rfl
  | or _ _ ih => exact congrArg (· + 1) ih
  | and _ _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ max ih₁ ih₂)
  | fdia _ _ _ ih => exact congrArg (· + 1) ih
  | fbox _ _ _ ih => exact congrArg (· + 1) ih
  | pdia _ _ _ ih => exact congrArg (· + 1) ih
  | pbox _ _ _ ih => exact congrArg (· + 1) ih

private theorem substRelPathClosure_box {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] [Infinite L₂] {«Π» : Set PathAxiom}
    {R₁ : List (TenseRelAtom L₁)} {Γ₁ : List (LabelledTenseFormula L₁ V)}
    {R₂ : List (TenseRelAtom L₂)} {Γ₂ : List (LabelledTenseFormula L₂ V)}
    (isFwd : Bool) (f : L₁ → L₂)
    (hR : ∀ a ∈ R₁, RelPathClosure «Π» R₂ (f a.src) (f a.dst))
    (hΓ : Γ₁.map (LabelledTenseFormula.map f) ⊆ Γ₂)
    {x y : L₁} {A : TenseFormula V} {h : ℕ}
    (hx : ⟨x, if isFwd then .fbox A else .pbox A⟩ ∈ Γ₁)
    (hy : y ∉ seqLabels R₁ Γ₁)
    (ih : ∀ {R₂' : List (TenseRelAtom L₂)} {Γ₂' : List (LabelledTenseFormula L₂ V)}
      (f' : L₁ → L₂),
      (∀ a ∈ ((if isFwd then ⟨x, y⟩ else ⟨y, x⟩) :: R₁),
        RelPathClosure «Π» R₂' (f' a.src) (f' a.dst)) →
      (⟨y, A⟩ :: Γ₁).map (LabelledTenseFormula.map f') ⊆ Γ₂' →
      TenseProvesAt «Π» h R₂' Γ₂') :
    TenseProvesAt «Π» (h + 1) R₂ Γ₂ := by
  have hx' : ⟨f x, if isFwd then .fbox A else .pbox A⟩ ∈ Γ₂ :=
    hΓ (List.mem_map.mpr ⟨_, hx, rfl⟩)
  obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (seqLabels R₂ Γ₂)
  let f' : L₁ → L₂ := fun z ↦ if z = y then y' else f z
  have hxy : x ≠ y := fun h ↦ by subst h; exact hy (label_mem_seqLabels hx)
  have hf'y : f' y = y' := by simp [f']
  have hf'x : f' x = f x := ite_eq_right fun h ↦ absurd h hxy
  have hR' : ∀ a ∈ ((if isFwd then ⟨x, y⟩ else ⟨y, x⟩) :: R₁),
      RelPathClosure «Π» ((if isFwd then ⟨f x, y'⟩ else ⟨y', f x⟩) :: R₂)
        (f' a.src) (f' a.dst) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | haR
    · cases isFwd <;>
        · dsimp
          rw [hf'x, hf'y]
          exact relPathClosure_of_mem «Π» (List.mem_cons_self ..)
    · have h1 : f' a.src = f a.src :=
        ite_eq_right fun h ↦ by subst h; exact hy (src_mem_seqLabels haR)
      have h2 : f' a.dst = f a.dst :=
        ite_eq_right fun h ↦ by subst h; exact hy (dst_mem_seqLabels haR)
      rw [h1, h2]
      exact (hR a haR).mono (Set.Subset.refl _) (List.subset_cons_self ..)
  have hΓ' : (⟨y, A⟩ :: Γ₁).map (LabelledTenseFormula.map f') ⊆ ⟨y', A⟩ :: Γ₂ := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · simp [LabelledTenseFormula.map_def, hf'y]
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
      have hψy : ψ.label ≠ y := fun h ↦ hy (by rw [← h]; exact label_mem_seqLabels hψ)
      have hmap : ψ.map f' = ψ.map f := by cases ψ; simp [LabelledTenseFormula.map, f', hψy]
      rw [hmap]
      exact List.mem_cons_of_mem _ (hΓ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))
  obtain ⟨d₁', hd₁'⟩ := ih f' hR' hΓ'
  cases isFwd
  · exact ⟨.pbox hx' hy' d₁', Nat.succ_le_succ hd₁'⟩
  · exact ⟨.fbox hx' hy' d₁', Nat.succ_le_succ hd₁'⟩

/-- Height-preserving substitution along path-closed walks: if `f : L₁ → L₂` maps every edge
`a ∈ R₁` to a path-closed pair in `R₂` and `Γ₁.map (LabelledTenseFormula.map f) ⊆ Γ₂`, then any
derivation of `R₁ ⊢ Γ₁` yields a derivation of `R₂ ⊢ Γ₂` of at most the same height. -/
theorem substRelPathClosure {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] [Infinite L₂] {«Π» : Set PathAxiom}
    {R₁ : List (TenseRelAtom L₁)} {Γ₁ : List (LabelledTenseFormula L₁ V)}
    {R₂ : List (TenseRelAtom L₂)} {Γ₂ : List (LabelledTenseFormula L₂ V)}
    (f : L₁ → L₂) (hR : ∀ a ∈ R₁, RelPathClosure «Π» R₂ (f a.src) (f a.dst))
    (hΓ : Γ₁.map (LabelledTenseFormula.map f) ⊆ Γ₂) (d : TenseDeriv «Π» R₁ Γ₁) :
    TenseProvesAt «Π» d.height R₂ Γ₂ := by
  induction d generalizing R₂ Γ₂ f with
  | id h₁ h₂ =>
    exact ⟨.id (hΓ (List.mem_map.mpr ⟨_, h₁, rfl⟩)) (hΓ (List.mem_map.mpr ⟨_, h₂, rfl⟩)),
      le_rfl⟩
  | top h => exact ⟨.top (hΓ (List.mem_map.mpr ⟨_, h, rfl⟩)), le_rfl⟩
  | @or R₁ Γ₁ x A B hx d₁ ih =>
    have hx' : ⟨f x, .or A B⟩ ∈ Γ₂ := hΓ (List.mem_map.mpr ⟨_, hx, rfl⟩)
    have hΓ' : (⟨x, A⟩ :: ⟨x, B⟩ :: Γ₁).map (LabelledTenseFormula.map f) ⊆
        ⟨f x, A⟩ :: ⟨f x, B⟩ :: Γ₂ := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · exact List.mem_cons_self ..
      · rcases List.mem_cons.mp hφ with rfl | hφ
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ hφ))
    obtain ⟨d₁', hd₁'⟩ := ih f hR hΓ'
    exact ⟨.or hx' d₁', Nat.succ_le_succ hd₁'⟩
  | @and R₁ Γ₁ x A B hx d₁ d₂ ih₁ ih₂ =>
    have hx' : ⟨f x, .and A B⟩ ∈ Γ₂ := hΓ (List.mem_map.mpr ⟨_, hx, rfl⟩)
    have hΓA : (⟨x, A⟩ :: Γ₁).map (LabelledTenseFormula.map f) ⊆ ⟨f x, A⟩ :: Γ₂ :=
      List.cons_subset_cons _ hΓ
    have hΓB : (⟨x, B⟩ :: Γ₁).map (LabelledTenseFormula.map f) ⊆ ⟨f x, B⟩ :: Γ₂ :=
      List.cons_subset_cons _ hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ f hR hΓA
    obtain ⟨d₂', hd₂'⟩ := ih₂ f hR hΓB
    exact ⟨.and hx' d₁' d₂',
      Nat.succ_le_succ (max_le (le_trans hd₁' (le_max_left _ _))
        (le_trans hd₂' (le_max_right _ _)))⟩
  | @fdia R₁ Γ₁ x A y hx hp d₁ ih =>
    have hx' : ⟨f x, .fdia A⟩ ∈ Γ₂ := hΓ (List.mem_map.mpr ⟨_, hx, rfl⟩)
    have hΓ' : (⟨y, A⟩ :: Γ₁).map (LabelledTenseFormula.map f) ⊆ ⟨f y, A⟩ :: Γ₂ :=
      List.cons_subset_cons _ hΓ
    obtain ⟨d₁', hd₁'⟩ := ih f hR hΓ'
    exact ⟨.fdia hx' (hp.subst f hR) d₁', Nat.succ_le_succ hd₁'⟩
  | @fbox R₁ Γ₁ x A y hx hy d₁ ih =>
    exact substRelPathClosure_box true f hR hΓ hx hy ih
  | @pdia R₁ Γ₁ x A y hx hp d₁ ih =>
    have hx' : ⟨f x, .pdia A⟩ ∈ Γ₂ := hΓ (List.mem_map.mpr ⟨_, hx, rfl⟩)
    have hΓ' : (⟨y, A⟩ :: Γ₁).map (LabelledTenseFormula.map f) ⊆ ⟨f y, A⟩ :: Γ₂ :=
      List.cons_subset_cons _ hΓ
    obtain ⟨d₁', hd₁'⟩ := ih f hR hΓ'
    exact ⟨.pdia hx' (hp.subst f hR) d₁', Nat.succ_le_succ hd₁'⟩
  | @pbox R₁ Γ₁ x A y hx hy d₁ ih =>
    exact substRelPathClosure_box false f hR hΓ hx hy ih

end TenseDeriv

/-- Height-preserving equivariance of `TenseProvesAt` under an injective label renaming
`f : L₁ → L₂`. -/
theorem TenseProvesAt.equivariance {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L₁)}
    {Γ : List (LabelledTenseFormula L₁ V)}
    (f : L₁ → L₂) (hf : Function.Injective f) (hd : TenseProvesAt «Π» h R Γ) :
    TenseProvesAt «Π» h (R.map (TenseRelAtom.map f)) (Γ.map (LabelledTenseFormula.map f)) :=
  let ⟨d, hd⟩ := hd
  ⟨d.map f hf, by simpa using hd⟩

/-- Height-preserving weakening for `TenseProvesAt` under list inclusion on relational atoms
and labelled formulas. -/
theorem TenseProvesAt.weaken {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R₁ R₂ : List (TenseRelAtom L)}
    {Γ₁ Γ₂ : List (LabelledTenseFormula L V)}
    (hR : R₁ ⊆ R₂) (hΓ : Γ₁ ⊆ Γ₂) (hd : TenseProvesAt «Π» h R₁ Γ₁) :
    TenseProvesAt «Π» h R₂ Γ₂ := by
  obtain ⟨d, hd⟩ := hd
  have hΓ' : Γ₁.map (LabelledTenseFormula.map id) ⊆ Γ₂ := by
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
    exact hΓ hψ
  exact (d.substRelPathClosure id (fun a ha ↦ relPathClosure_of_mem «Π» (hR ha))
    hΓ').mono_height hd

/-- Weakening for `TenseProves` under list inclusion on relational atoms and labelled formulas. -/
theorem TenseProves.weaken {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {R₁ R₂ : List (TenseRelAtom L)}
    {Γ₁ Γ₂ : List (LabelledTenseFormula L V)}
    (hR : R₁ ⊆ R₂) (hΓ : Γ₁ ⊆ Γ₂) (hd : TenseProves «Π» R₁ Γ₁) :
    TenseProves «Π» R₂ Γ₂ :=
  let ⟨d⟩ := hd
  (TenseProvesAt.weaken hR hΓ ⟨d, le_rfl⟩).toTenseProves

/-- Height-preserving label substitution for `TenseProvesAt` along an arbitrary label map
`θ : L → L`. -/
theorem TenseProvesAt.subst {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (θ : L → L)
    (hd : TenseProvesAt «Π» h R Γ) :
    TenseProvesAt «Π» h (R.map (TenseRelAtom.map θ)) (Γ.map (LabelledTenseFormula.map θ)) := by
  obtain ⟨d, hd⟩ := hd
  exact (d.substRelPathClosure θ
    (fun a ha ↦ relPathClosure_of_mem «Π» (List.mem_map.mpr ⟨a, ha, rfl⟩))
    (List.Subset.refl _)).mono_height hd

/-- Label substitution for `TenseProves` along an arbitrary label map `θ : L → L`. -/
theorem TenseProves.subst {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (θ : L → L)
    (hd : TenseProves «Π» R Γ) :
    TenseProves «Π» (R.map (TenseRelAtom.map θ)) (Γ.map (LabelledTenseFormula.map θ)) :=
  let ⟨d⟩ := hd
  (TenseProvesAt.subst θ ⟨d, le_rfl⟩).toTenseProves

private abbrev boxAtom {L : Type w} (isFwd : Bool) (x y : L) : TenseRelAtom L :=
  if isFwd then ⟨x, y⟩ else ⟨y, x⟩

private theorem tenseWalk_eq_or_fst_mem {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (TenseRelAtom L)} (Γ : List (LabelledTenseFormula L V))
    {u v : L} {s : List TenseModality} (hw : TenseWalk R u v s) :
    (s = [] ∧ u = v) ∨ u ∈ seqLabels R Γ := by
  induction hw with
  | nil _ => exact Or.inl ⟨rfl, rfl⟩
  | fwd ha _ _ => exact Or.inr (src_mem_seqLabels ha)
  | bwd ha _ _ => exact Or.inr (dst_mem_seqLabels ha)

private theorem tenseWalk_eq_or_snd_mem {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (TenseRelAtom L)} (Γ : List (LabelledTenseFormula L V))
    {u v : L} {s : List TenseModality} (hw : TenseWalk R u v s) :
    (s = [] ∧ u = v) ∨ v ∈ seqLabels R Γ := by
  induction hw with
  | nil _ => exact Or.inl ⟨rfl, rfl⟩
  | fwd ha _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | hmem
    · exact Or.inr (dst_mem_seqLabels ha)
    · exact Or.inr hmem
  | bwd ha _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | hmem
    · exact Or.inr (src_mem_seqLabels ha)
    · exact Or.inr hmem

private theorem elimRelAtom_aux {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (isFwd : Bool) {x y z : L} {A : TenseFormula V}
    (hd : TenseProvesAt «Π» h (boxAtom isFwd x y :: R) (⟨y, A⟩ :: Γ))
    (hy : y ∉ seqLabels R Γ)
    (hrel : if isFwd then RelPathClosure «Π» R x z else RelPathClosure «Π» R z x) :
    TenseProvesAt «Π» h R (⟨z, A⟩ :: Γ) := by
  obtain ⟨d, hd⟩ := hd
  let θ : L → L := fun u ↦ if u = y then z else u
  have hθy : θ y = z := by simp [θ]
  have hR' : ∀ a ∈ (boxAtom isFwd x y :: R), RelPathClosure «Π» R (θ a.src) (θ a.dst) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | haR
    · by_cases hxy : x = y
      · subst hxy
        cases isFwd
        · obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R z x).mp hrel
          rcases tenseWalk_eq_or_snd_mem Γ hw with ⟨rfl, rfl⟩ | hmem
          · simp only [boxAtom, Bool.false_eq_true, ↓reduceIte, hθy]
            exact (relPathClosure_iff «Π» R _ _).mpr ⟨[], .nil _, hC⟩
          · exact False.elim (hy hmem)
        · obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R x z).mp hrel
          rcases tenseWalk_eq_or_fst_mem Γ hw with ⟨rfl, rfl⟩ | hmem
          · simp only [boxAtom, ↓reduceIte, hθy]
            exact (relPathClosure_iff «Π» R _ _).mpr ⟨[], .nil _, hC⟩
          · exact False.elim (hy hmem)
      · have hθx : θ x = x := ite_eq_right fun h ↦ absurd h hxy
        cases isFwd
        · simp only [boxAtom, Bool.false_eq_true, ↓reduceIte, hθy, hθx]; exact hrel
        · simp only [boxAtom, ↓reduceIte, hθy, hθx]; exact hrel
    · have h1 : θ a.src = a.src :=
        ite_eq_right fun h' ↦ by subst h'; exact hy (src_mem_seqLabels haR)
      have h2 : θ a.dst = a.dst :=
        ite_eq_right fun h' ↦ by subst h'; exact hy (dst_mem_seqLabels haR)
      rw [h1, h2]
      exact relPathClosure_of_mem «Π» haR
  have hΓ' : (⟨y, A⟩ :: Γ).map (LabelledTenseFormula.map θ) ⊆ ⟨z, A⟩ :: Γ := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · simp [LabelledTenseFormula.map_def, hθy]
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
      have hψy : ψ.label ≠ y := fun h' ↦ by subst h'; exact hy (label_mem_seqLabels hψ)
      have hmap : ψ.map θ = ψ := by cases ψ; simp [LabelledTenseFormula.map, θ, hψy]
      rw [hmap]
      exact List.mem_cons_of_mem _ hψ
  exact (d.substRelPathClosure θ hR' hΓ').mono_height hd

/-- Height-preserving bridge elimination: a fresh relational atom `⟨x, y⟩` with `y ∉ seqLabels R Γ`
and `RelPathClosure Π R x z` can be eliminated by substituting `z` for `y`. -/
theorem TenseProvesAt.elimRelAtom {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x y z : L} {A : TenseFormula V}
    (hd : TenseProvesAt «Π» h (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ))
    (hy : y ∉ seqLabels R Γ) (hxz : RelPathClosure «Π» R x z) :
    TenseProvesAt «Π» h R (⟨z, A⟩ :: Γ) :=
  elimRelAtom_aux true hd hy hxz

/-- Height-preserving backward bridge elimination: a fresh relational atom `⟨y, x⟩` with
`y ∉ seqLabels R Γ` and `RelPathClosure Π R z x` can be eliminated by substituting `z`
for `y`. -/
theorem TenseProvesAt.elimRelAtomBwd {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x y z : L} {A : TenseFormula V}
    (hd : TenseProvesAt «Π» h (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ))
    (hy : y ∉ seqLabels R Γ) (hzx : RelPathClosure «Π» R z x) :
    TenseProvesAt «Π» h R (⟨z, A⟩ :: Γ) :=
  elimRelAtom_aux false hd hy hzx

/-! ### Generalized identity, invertibility, and contraction -/

/-- Generalized identity: any sequent containing `x : φ` and `x : ¬φ` is cut-free provable. -/
theorem TenseProves.genId {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    {x : L} (φ : TenseFormula V) (h₁ : ⟨x, φ⟩ ∈ Γ) (h₂ : ⟨x, φ.neg⟩ ∈ Γ) :
    TenseProves «Π» R Γ := by
  induction φ generalizing R Γ x with
  | atom v => exact ⟨.id h₁ h₂⟩
  | negAtom v => exact ⟨.id h₂ h₁⟩
  | top => exact ⟨.top h₁⟩
  | bot => exact ⟨.top h₂⟩
  | and A B ihA ihB =>
    obtain ⟨dA⟩ := ihA (R := R) (Γ := ⟨x, A.neg⟩ :: ⟨x, B.neg⟩ :: ⟨x, A⟩ :: Γ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_self ..)
    obtain ⟨dB⟩ := ihB (R := R) (Γ := ⟨x, A.neg⟩ :: ⟨x, B.neg⟩ :: ⟨x, B⟩ :: Γ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨.and h₁
      (.or (List.mem_cons_of_mem _ h₂) dA)
      (.or (List.mem_cons_of_mem _ h₂) dB)⟩
  | or A B ihA ihB =>
    obtain ⟨dA⟩ := ihA (R := R) (Γ := ⟨x, A⟩ :: ⟨x, B⟩ :: ⟨x, A.neg⟩ :: Γ)
      (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    obtain ⟨dB⟩ := ihB (R := R) (Γ := ⟨x, A⟩ :: ⟨x, B⟩ :: ⟨x, B.neg⟩ :: Γ)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    exact ⟨.and h₂
      (.or (List.mem_cons_of_mem _ h₁) dA)
      (.or (List.mem_cons_of_mem _ h₁) dB)⟩
  | fbox A ih =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels R Γ)
    obtain ⟨d⟩ := ih (R := ⟨x, y⟩ :: R) (Γ := ⟨y, A.neg⟩ :: ⟨y, A⟩ :: Γ)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    exact ⟨.fbox h₁ hy (.fdia (List.mem_cons_of_mem _ h₂)
      (relPathClosure_of_mem «Π» (List.mem_cons_self ..)) d)⟩
  | fdia A ih =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels R Γ)
    obtain ⟨d⟩ := ih (R := ⟨x, y⟩ :: R) (Γ := ⟨y, A⟩ :: ⟨y, A.neg⟩ :: Γ)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨.fbox h₂ hy (.fdia (List.mem_cons_of_mem _ h₁)
      (relPathClosure_of_mem «Π» (List.mem_cons_self ..)) d)⟩
  | pbox A ih =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels R Γ)
    obtain ⟨d⟩ := ih (R := ⟨y, x⟩ :: R) (Γ := ⟨y, A.neg⟩ :: ⟨y, A⟩ :: Γ)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    exact ⟨.pbox h₁ hy (.pdia (List.mem_cons_of_mem _ h₂)
      (relPathClosure_of_mem «Π» (List.mem_cons_self ..)) d)⟩
  | pdia A ih =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels R Γ)
    obtain ⟨d⟩ := ih (R := ⟨y, x⟩ :: R) (Γ := ⟨y, A⟩ :: ⟨y, A.neg⟩ :: Γ)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨.pbox h₂ hy (.pdia (List.mem_cons_of_mem _ h₁)
      (relPathClosure_of_mem «Π» (List.mem_cons_self ..)) d)⟩

/-- Excluded middle sequent: `R ⊢ x : ¬φ, x : φ, Γ` is cut-free provable. -/
theorem tenseProves_em {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    («Π» : Set PathAxiom) (R : List (TenseRelAtom L))
    (Γ : List (LabelledTenseFormula L V)) (x : L) (φ : TenseFormula V) :
    TenseProves «Π» R (⟨x, φ.neg⟩ :: ⟨x, φ⟩ :: Γ) :=
  TenseProves.genId φ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

private theorem mem_seqLabels_of_relPathClosure {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    {x y : L} (hx : x ∈ seqLabels R Γ) (hxy : RelPathClosure «Π» R x y) :
    y ∈ seqLabels R Γ := by
  obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R x y).mp hxy
  clear hC hxy
  induction hw with
  | nil _ => exact hx
  | fwd ha _ ih => exact ih (dst_mem_seqLabels ha)
  | bwd ha _ ih => exact ih (src_mem_seqLabels ha)

private theorem mem_seqLabels_of_relPathClosure_symm {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    {x y : L} (hx : x ∈ seqLabels R Γ) (hyx : RelPathClosure «Π» R y x) :
    y ∈ seqLabels R Γ := by
  obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R y x).mp hyx
  clear hC hyx
  induction hw with
  | nil _ => exact hx
  | fwd ha _ _ => exact src_mem_seqLabels ha
  | bwd ha _ _ => exact dst_mem_seqLabels ha

private theorem map_swap_eq_of_notMem {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)} {z y : L}
    (hz : z ∉ seqLabels R Γ) (hy : y ∉ seqLabels R Γ) :
    R.map (TenseRelAtom.map (Equiv.swap z y)) = R ∧
      Γ.map (LabelledTenseFormula.map (Equiv.swap z y)) = Γ := by
  constructor
  · induction R with
    | nil => rfl
    | cons a R ih =>
      have hsub := seqLabels_subset_of_subset (List.subset_cons_self a R) (List.Subset.refl Γ)
      have hzR : z ∉ seqLabels R Γ := fun h ↦ hz (hsub h)
      have hyR : y ∉ seqLabels R Γ := fun h ↦ hy (hsub h)
      have h1 : a.src ≠ z := fun h ↦ hz (h ▸ src_mem_seqLabels (List.mem_cons_self ..))
      have h2 : a.src ≠ y := fun h ↦ hy (h ▸ src_mem_seqLabels (List.mem_cons_self ..))
      have h3 : a.dst ≠ z := fun h ↦ hz (h ▸ dst_mem_seqLabels (List.mem_cons_self ..))
      have h4 : a.dst ≠ y := fun h ↦ hy (h ▸ dst_mem_seqLabels (List.mem_cons_self ..))
      rw [List.map_cons, ih hzR hyR]
      congr 1; ext <;> simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
  · induction Γ with
    | nil => rfl
    | cons φ Γ ih =>
      have hsub := seqLabels_subset_of_subset (List.Subset.refl R) (List.subset_cons_self φ Γ)
      have hzΓ : z ∉ seqLabels R Γ := fun h ↦ hz (hsub h)
      have hyΓ : y ∉ seqLabels R Γ := fun h ↦ hy (hsub h)
      have h1 : φ.label ≠ z := fun h ↦ hz (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
      have h2 : φ.label ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
      rw [List.map_cons, ih hzΓ hyΓ]
      congr 1; ext <;> simp [Equiv.swap_apply_of_ne_of_ne, h1, h2]

private theorem subset_swap₂ {α : Type*} (a b : α) (l : List α) : a :: b :: l ⊆ b :: a :: l := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

private theorem subset_rot₃ {α : Type*} (a b c : α) (l : List α) :
    a :: b :: c :: l ⊆ c :: a :: b :: l := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem subset_rot₃' {α : Type*} (a b c : α) (l : List α) :
    c :: a :: b :: l ⊆ a :: b :: c :: l := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem subset_rot₄ {α : Type*} (a b c d : α) (l : List α) :
    a :: b :: c :: d :: l ⊆ c :: d :: a :: b :: l := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

private theorem subset_dup {α : Type*} (a : α) (l : List α) : a :: a :: l ⊆ a :: l := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [exact List.mem_cons_self ..; exact hx]

private theorem subset_dup₂ {α : Type*} (a b : α) (l : List α) :
    a :: b :: a :: b :: l ⊆ a :: b :: l := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self ..
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact hx

private theorem TenseProvesAt.swap {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {a b : LabelledTenseFormula L V}
    (hd : TenseProvesAt «Π» h R (a :: b :: Γ)) : TenseProvesAt «Π» h R (b :: a :: Γ) :=
  hd.weaken (List.Subset.refl _) (subset_swap₂ _ _ _)

private theorem TenseProvesAt.rot₃ {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {a b c : LabelledTenseFormula L V}
    (hd : TenseProvesAt «Π» h R (a :: b :: c :: Γ)) :
    TenseProvesAt «Π» h R (c :: a :: b :: Γ) :=
  hd.weaken (List.Subset.refl _) (subset_rot₃ _ _ _ _)

private theorem TenseProvesAt.cons {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (a : LabelledTenseFormula L V)
    (hd : TenseProvesAt «Π» h R Γ) : TenseProvesAt «Π» h R (a :: Γ) :=
  hd.weaken (List.Subset.refl _) (List.subset_cons_self _ _)

/-- Height-preserving invertibility of disjunction: if `R ⊢ x : A ∨ B, Γ` is provable in height
`≤ h`, then so is `R ⊢ x : A, x : B, Γ`. -/
theorem TenseProvesAt.invOr {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {A B : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, .or A B⟩ :: Γ)) :
    TenseProvesAt «Π» h R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) := by
  induction h generalizing R Γ with
  | zero =>
    obtain ⟨d, hd⟩ := hd
    cases d with
    | id h₁ h₂ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      rcases List.mem_cons.mp h₂ with hEq | h₂; · cases hEq
      exact ⟨.id (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)), Nat.zero_le _⟩
    | top h₁ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      exact ⟨.top (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁)), Nat.zero_le _⟩
    | _ => simp at hd
  | succ h ih =>
    obtain ⟨d, hd⟩ := hd
    cases d with
    | id h₁ h₂ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      rcases List.mem_cons.mp h₂ with hEq | h₂; · cases hEq
      exact ⟨.id (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)), Nat.zero_le _⟩
    | top h₁ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      exact ⟨.top (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁)), Nat.zero_le _⟩
    | @or _ _ u C D hmem d₁ =>
      have hd₁ : d₁.height ≤ h := Nat.le_of_succ_le_succ hd
      rcases List.mem_cons.mp hmem with hEq | hmemΓ
      · cases hEq
        exact ((ih (TenseProvesAt.rot₃ ⟨d₁, hd₁⟩)).weaken (List.Subset.refl _)
          (subset_dup₂ _ _ _)).mono_height (Nat.le_succ h)
      · obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.rot₃ ⟨d₁, hd₁⟩)).weaken
          (List.Subset.refl _) (subset_rot₄ _ _ _ _ _)
        exact ⟨.or (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemΓ)) d₁',
          Nat.succ_le_succ hd₁'⟩
    | @and _ _ u C D hmem d₁ d₂ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      have hd₁ : d₁.height ≤ h := Nat.le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hd)
      have hd₂ : d₂.height ≤ h := Nat.le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hd)
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, hd₁⟩)).rot₃
      obtain ⟨d₂', hd₂'⟩ := (ih (TenseProvesAt.swap ⟨d₂, hd₂⟩)).rot₃
      exact ⟨.and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemΓ)) d₁' d₂',
        Nat.succ_le_succ (max_le hd₁' hd₂')⟩
    | @fdia _ _ u C y hmem hpath d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).rot₃
      exact ⟨.fdia (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemΓ)) hpath d₁',
        Nat.succ_le_succ hd₁'⟩
    | @fbox _ _ u C y hmem hy d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      have hy' : y ∉ seqLabels R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) := by
        intro hmemy; apply hy
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hmemy ⊢; tauto
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).rot₃
      exact ⟨.fbox (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemΓ)) hy' d₁',
        Nat.succ_le_succ hd₁'⟩
    | @pdia _ _ u C y hmem hpath d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).rot₃
      exact ⟨.pdia (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemΓ)) hpath d₁',
        Nat.succ_le_succ hd₁'⟩
    | @pbox _ _ u C y hmem hy d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      have hy' : y ∉ seqLabels R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) := by
        intro hmemy; apply hy
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hmemy ⊢; tauto
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).rot₃
      exact ⟨.pbox (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemΓ)) hy' d₁',
        Nat.succ_le_succ hd₁'⟩

private theorem invAnd_aux {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} (A B : TenseFormula V) (isLeft : Bool)
    (hd : TenseProvesAt «Π» h R (⟨x, .and A B⟩ :: Γ)) :
    TenseProvesAt «Π» h R (⟨x, if isLeft then A else B⟩ :: Γ) := by
  induction h generalizing R Γ with
  | zero =>
    obtain ⟨d, hd⟩ := hd
    cases d with
    | id h₁ h₂ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      rcases List.mem_cons.mp h₂ with hEq | h₂; · cases hEq
      exact ⟨.id (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂), Nat.zero_le _⟩
    | top h₁ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      exact ⟨.top (List.mem_cons_of_mem _ h₁), Nat.zero_le _⟩
    | _ => simp at hd
  | succ h ih =>
    obtain ⟨d, hd⟩ := hd
    cases d with
    | id h₁ h₂ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      rcases List.mem_cons.mp h₂ with hEq | h₂; · cases hEq
      exact ⟨.id (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂), Nat.zero_le _⟩
    | top h₁ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases hEq
      exact ⟨.top (List.mem_cons_of_mem _ h₁), Nat.zero_le _⟩
    | @or _ _ u C D hmem d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.rot₃ ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).weaken
        (List.Subset.refl _) (subset_rot₃' _ _ _ _)
      exact ⟨.or (List.mem_cons_of_mem _ hmemΓ) d₁', Nat.succ_le_succ hd₁'⟩
    | @and _ _ u C D hmem d₁ d₂ =>
      have hd₁ : d₁.height ≤ h := Nat.le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hd)
      have hd₂ : d₂.height ≤ h := Nat.le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hd)
      rcases List.mem_cons.mp hmem with hEq | hmemΓ
      · cases hEq
        cases isLeft
        · exact ((ih (TenseProvesAt.swap ⟨d₂, hd₂⟩)).weaken
            (List.Subset.refl _) (subset_dup _ _)).mono_height (Nat.le_succ h)
        · exact ((ih (TenseProvesAt.swap ⟨d₁, hd₁⟩)).weaken
            (List.Subset.refl _) (subset_dup _ _)).mono_height (Nat.le_succ h)
      · obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, hd₁⟩)).swap
        obtain ⟨d₂', hd₂'⟩ := (ih (TenseProvesAt.swap ⟨d₂, hd₂⟩)).swap
        exact ⟨.and (List.mem_cons_of_mem _ hmemΓ) d₁' d₂',
          Nat.succ_le_succ (max_le hd₁' hd₂')⟩
    | @fdia _ _ u C y hmem hpath d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).swap
      exact ⟨.fdia (List.mem_cons_of_mem _ hmemΓ) hpath d₁', Nat.succ_le_succ hd₁'⟩
    | @fbox _ _ u C y hmem hy d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      have hy' : y ∉ seqLabels R (⟨x, if isLeft then A else B⟩ :: Γ) := by
        intro hmemy; apply hy
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hmemy ⊢; exact hmemy
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).swap
      exact ⟨.fbox (List.mem_cons_of_mem _ hmemΓ) hy' d₁', Nat.succ_le_succ hd₁'⟩
    | @pdia _ _ u C y hmem hpath d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).swap
      exact ⟨.pdia (List.mem_cons_of_mem _ hmemΓ) hpath d₁', Nat.succ_le_succ hd₁'⟩
    | @pbox _ _ u C y hmem hy d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases hEq
      have hy' : y ∉ seqLabels R (⟨x, if isLeft then A else B⟩ :: Γ) := by
        intro hmemy; apply hy
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hmemy ⊢; exact hmemy
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩)).swap
      exact ⟨.pbox (List.mem_cons_of_mem _ hmemΓ) hy' d₁', Nat.succ_le_succ hd₁'⟩

/-- Height-preserving left invertibility of conjunction: if `R ⊢ x : A ∧ B, Γ` is provable in
height `≤ h`, then so is `R ⊢ x : A, Γ`. -/
theorem TenseProvesAt.invAndLeft {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {A B : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, .and A B⟩ :: Γ)) :
    TenseProvesAt «Π» h R (⟨x, A⟩ :: Γ) :=
  invAnd_aux A B true hd

/-- Height-preserving right invertibility of conjunction: if `R ⊢ x : A ∧ B, Γ` is provable in
height `≤ h`, then so is `R ⊢ x : B, Γ`. -/
theorem TenseProvesAt.invAndRight {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {A B : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, .and A B⟩ :: Γ)) :
    TenseProvesAt «Π» h R (⟨x, B⟩ :: Γ) :=
  invAnd_aux A B false hd

private abbrev boxFormula {V : Type u} (isFwd : Bool) (A : TenseFormula V) : TenseFormula V :=
  if isFwd then .fbox A else .pbox A

private theorem invBox_freshBox {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (isFwd isBoxFwd : Bool)
    {x y u z : L} {A C : TenseFormula V}
    (hy : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: Γ))
    (hmemΓ : ⟨u, boxFormula isBoxFwd C⟩ ∈ Γ)
    (hz : z ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: Γ))
    (hd₁ : TenseProvesAt «Π» h (boxAtom isBoxFwd u z :: R)
      (⟨z, C⟩ :: ⟨x, boxFormula isFwd A⟩ :: Γ))
    (ih : ∀ {R' : List (TenseRelAtom L)} {Γ' : List (LabelledTenseFormula L V)} {y' : L},
      TenseProvesAt «Π» h R' (⟨x, boxFormula isFwd A⟩ :: Γ') →
      y' ∉ seqLabels R' (⟨x, boxFormula isFwd A⟩ :: Γ') →
      TenseProvesAt «Π» h (boxAtom isFwd x y' :: R') (⟨y', A⟩ :: Γ')) :
    TenseProvesAt «Π» (h + 1) (boxAtom isFwd x y :: R) (⟨y, A⟩ :: Γ) := by
  obtain ⟨z', hz'⟩ := Infinite.exists_notMem_finset
    (seqLabels (boxAtom isFwd x y :: R) (⟨y, A⟩ :: ⟨x, boxFormula isFwd A⟩ :: Γ))
  have hz'1 : z' ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: Γ) :=
    fun h ↦ hz' (seqLabels_subset_of_subset (List.subset_cons_self _ _)
      (List.subset_cons_self _ _) h)
  have hswap := TenseProvesAt.equivariance (Equiv.swap z z') (Equiv.swap z z').injective hd₁
  obtain ⟨hRsw, hΓsw⟩ := map_swap_eq_of_notMem hz hz'1
  rw [List.map_cons, hRsw, List.map_cons, hΓsw] at hswap
  have hzu : z ≠ u := fun h ↦ hz (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ))
  have hz'u : z' ≠ u := fun h ↦ hz'1 (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ))
  have hba : (boxAtom isBoxFwd u z).map (Equiv.swap z z') = boxAtom isBoxFwd u z' := by
    cases isBoxFwd <;> simp [boxAtom, TenseRelAtom.map_def,
      Equiv.swap_apply_of_ne_of_ne hzu.symm hz'u.symm]
  rw [hba] at hswap
  simp only [LabelledTenseFormula.map_def, Equiv.swap_apply_left] at hswap
  have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ))
  have hz'y : z' ≠ y := fun h ↦ hz' (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
  have hy' : y ∉ seqLabels (boxAtom isBoxFwd u z' :: R)
      (⟨x, boxFormula isFwd A⟩ :: ⟨z', C⟩ :: Γ) := by
    cases isBoxFwd <;>
      (simp only [boxAtom, seqLabels_cons_rel, seqLabels_cons_formula,
        Finset.mem_insert] at hy ⊢; tauto)
  obtain ⟨d₁', hd₁'⟩ := (ih hswap.swap hy').weaken (subset_swap₂ _ _ _) (subset_swap₂ _ _ _)
  have hz'fin : z' ∉ seqLabels (boxAtom isFwd x y :: R) (⟨y, A⟩ :: Γ) :=
    fun h ↦ hz' (seqLabels_subset_of_subset (List.Subset.refl _)
      (List.cons_subset_cons _ (List.subset_cons_self _ _)) h)
  cases isBoxFwd
  · exact ⟨.pbox (List.mem_cons_of_mem _ hmemΓ) hz'fin d₁', Nat.succ_le_succ hd₁'⟩
  · exact ⟨.fbox (List.mem_cons_of_mem _ hmemΓ) hz'fin d₁', Nat.succ_le_succ hd₁'⟩

private theorem invBox_aux {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (isFwd : Bool) {x y : L} {A : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, boxFormula isFwd A⟩ :: Γ))
    (hy : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: Γ)) :
    TenseProvesAt «Π» h (boxAtom isFwd x y :: R) (⟨y, A⟩ :: Γ) := by
  induction h generalizing R Γ y with
  | zero =>
    obtain ⟨d, hd⟩ := hd
    cases d with
    | id h₁ h₂ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases isFwd <;> cases hEq
      rcases List.mem_cons.mp h₂ with hEq | h₂; · cases isFwd <;> cases hEq
      exact ⟨.id (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂), Nat.zero_le _⟩
    | top h₁ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases isFwd <;> cases hEq
      exact ⟨.top (List.mem_cons_of_mem _ h₁), Nat.zero_le _⟩
    | _ => simp at hd
  | succ h ih =>
    obtain ⟨d, hd⟩ := hd
    cases d with
    | id h₁ h₂ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases isFwd <;> cases hEq
      rcases List.mem_cons.mp h₂ with hEq | h₂; · cases isFwd <;> cases hEq
      exact ⟨.id (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂), Nat.zero_le _⟩
    | top h₁ =>
      rcases List.mem_cons.mp h₁ with hEq | h₁; · cases isFwd <;> cases hEq
      exact ⟨.top (List.mem_cons_of_mem _ h₁), Nat.zero_le _⟩
    | @or _ _ u C D hmem d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases isFwd <;> cases hEq
      have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ))
      have hy' : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: ⟨u, C⟩ :: ⟨u, D⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.rot₃ ⟨d₁, Nat.le_of_succ_le_succ hd⟩) hy').weaken
        (List.Subset.refl _) (subset_rot₃' _ _ _ _)
      exact ⟨.or (List.mem_cons_of_mem _ hmemΓ) d₁', Nat.succ_le_succ hd₁'⟩
    | @and _ _ u C D hmem d₁ d₂ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases isFwd <;> cases hEq
      have hd₁ : d₁.height ≤ h := Nat.le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hd)
      have hd₂ : d₂.height ≤ h := Nat.le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hd)
      have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ))
      have hy1 : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: ⟨u, C⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      have hy2 : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: ⟨u, D⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, hd₁⟩) hy1).swap
      obtain ⟨d₂', hd₂'⟩ := (ih (TenseProvesAt.swap ⟨d₂, hd₂⟩) hy2).swap
      exact ⟨.and (List.mem_cons_of_mem _ hmemΓ) d₁' d₂', Nat.succ_le_succ (max_le hd₁' hd₂')⟩
    | @fdia _ _ u C v hmem hpath d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases isFwd <;> cases hEq
      have hv : v ∈ seqLabels R (⟨x, boxFormula isFwd A⟩ :: Γ) :=
        mem_seqLabels_of_relPathClosure (label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ)) hpath
      have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
      have hy' : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: ⟨v, C⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩) hy').swap
      exact ⟨.fdia (List.mem_cons_of_mem _ hmemΓ)
        (hpath.mono (Set.Subset.refl _) (List.subset_cons_self _ _)) d₁',
        Nat.succ_le_succ hd₁'⟩
    | @fbox _ _ u C z hmem hz d₁ =>
      have hd₁ : d₁.height ≤ h := Nat.le_of_succ_le_succ hd
      rcases List.mem_cons.mp hmem with hEq | hmemΓ
      · cases isFwd
        · cases hEq
        · cases hEq
          have hswap := TenseProvesAt.equivariance (Equiv.swap z y)
            (Equiv.swap z y).injective ⟨d₁, hd₁⟩
          obtain ⟨hRsw, hΓsw⟩ := map_swap_eq_of_notMem hz hy
          rw [List.map_cons, hRsw, List.map_cons, hΓsw] at hswap
          simp only [TenseRelAtom.map_def, LabelledTenseFormula.map_def,
            Equiv.swap_apply_left] at hswap
          have hzx : z ≠ x := fun h ↦ hz (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
          have hyx : y ≠ x := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
          rw [Equiv.swap_apply_of_ne_of_ne hzx.symm hyx.symm] at hswap
          obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
            (seqLabels (⟨x, y⟩ :: R) (⟨x, .fbox A⟩ :: ⟨y, A⟩ :: Γ))
          have hw' : w ∉ seqLabels (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) :=
            fun h ↦ hw (seqLabels_subset_of_subset (List.Subset.refl _)
              (List.subset_cons_self _ _) h)
          have helim := elimRelAtom_aux true (ih hswap.swap hw) hw'
            (relPathClosure_of_mem «Π» (List.mem_cons_self ..))
          exact (helim.weaken (List.Subset.refl _) (subset_dup _ _)).mono_height (Nat.le_succ h)
      · exact invBox_freshBox isFwd true hy hmemΓ hz ⟨d₁, hd₁⟩ ih
    | @pdia _ _ u C v hmem hpath d₁ =>
      rcases List.mem_cons.mp hmem with hEq | hmemΓ; · cases isFwd <;> cases hEq
      have hv : v ∈ seqLabels R (⟨x, boxFormula isFwd A⟩ :: Γ) :=
        mem_seqLabels_of_relPathClosure_symm
          (label_mem_seqLabels (List.mem_cons_of_mem _ hmemΓ)) hpath
      have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
      have hy' : y ∉ seqLabels R (⟨x, boxFormula isFwd A⟩ :: ⟨v, C⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d₁', hd₁'⟩ := (ih (TenseProvesAt.swap ⟨d₁, Nat.le_of_succ_le_succ hd⟩) hy').swap
      exact ⟨.pdia (List.mem_cons_of_mem _ hmemΓ)
        (hpath.mono (Set.Subset.refl _) (List.subset_cons_self _ _)) d₁',
        Nat.succ_le_succ hd₁'⟩
    | @pbox _ _ u C z hmem hz d₁ =>
      have hd₁ : d₁.height ≤ h := Nat.le_of_succ_le_succ hd
      rcases List.mem_cons.mp hmem with hEq | hmemΓ
      · cases isFwd
        · cases hEq
          have hswap := TenseProvesAt.equivariance (Equiv.swap z y)
            (Equiv.swap z y).injective ⟨d₁, hd₁⟩
          obtain ⟨hRsw, hΓsw⟩ := map_swap_eq_of_notMem hz hy
          rw [List.map_cons, hRsw, List.map_cons, hΓsw] at hswap
          simp only [TenseRelAtom.map_def, LabelledTenseFormula.map_def,
            Equiv.swap_apply_left] at hswap
          have hzx : z ≠ x := fun h ↦ hz (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
          have hyx : y ≠ x := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_self ..))
          rw [Equiv.swap_apply_of_ne_of_ne hzx.symm hyx.symm] at hswap
          obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
            (seqLabels (⟨y, x⟩ :: R) (⟨x, .pbox A⟩ :: ⟨y, A⟩ :: Γ))
          have hw' : w ∉ seqLabels (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) :=
            fun h ↦ hw (seqLabels_subset_of_subset (List.Subset.refl _)
              (List.subset_cons_self _ _) h)
          have helim := elimRelAtom_aux false (ih hswap.swap hw) hw'
            (relPathClosure_of_mem «Π» (List.mem_cons_self ..))
          exact (helim.weaken (List.Subset.refl _) (subset_dup _ _)).mono_height (Nat.le_succ h)
        · cases hEq
      · exact invBox_freshBox isFwd false hy hmemΓ hz ⟨d₁, hd₁⟩ ih

/-- Height-preserving invertibility of forward box: if `R ⊢ x : □_F A, Γ` is provable in height
`≤ h` and `y ∉ seqLabels R (x : □_F A :: Γ)`, then `R, x R y ⊢ y : A, Γ` is provable in height
`≤ h`. -/
theorem TenseProvesAt.invFBox {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x y : L} {A : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, .fbox A⟩ :: Γ))
    (hy : y ∉ seqLabels R (⟨x, .fbox A⟩ :: Γ)) :
    TenseProvesAt «Π» h (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) :=
  invBox_aux true hd hy

/-- Height-preserving invertibility of past box: if `R ⊢ x : □_P A, Γ` is provable in height
`≤ h` and `y ∉ seqLabels R (x : □_P A :: Γ)`, then `R, y R x ⊢ y : A, Γ` is provable in height
`≤ h`. -/
theorem TenseProvesAt.invPBox {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x y : L} {A : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, .pbox A⟩ :: Γ))
    (hy : y ∉ seqLabels R (⟨x, .pbox A⟩ :: Γ)) :
    TenseProvesAt «Π» h (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) :=
  invBox_aux false hd hy

/-- Height-preserving contraction for `TenseProvesAt`. -/
theorem TenseProvesAt.contract {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {C : TenseFormula V}
    (hd : TenseProvesAt «Π» h R (⟨x, C⟩ :: ⟨x, C⟩ :: Γ)) :
    TenseProvesAt «Π» h R (⟨x, C⟩ :: Γ) :=
  hd.weaken (List.Subset.refl R) (subset_dup _ _)

/-- Contraction for `TenseProves`. -/
theorem TenseProves.contract {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {C : TenseFormula V}
    (hd : TenseProves «Π» R (⟨x, C⟩ :: ⟨x, C⟩ :: Γ)) :
    TenseProves «Π» R (⟨x, C⟩ :: Γ) :=
  let ⟨d⟩ := hd
  (TenseProvesAt.contract ⟨d, le_rfl⟩).toTenseProves

end PaperLib.TenseLogic

