module

public import PaperLib.Order.Ortholattice.Basic

/-!
# Super-Amalgamation Property for Ortholattices (Miyazaki's Theorem)

A V-formation in the variety of ortholattices consists of ortholattices $A, A_1, A_2$ together with
injective ortholattice homomorphisms $\phi_1 : A \to_{\mathrm{OL}} A_1$ and
$\phi_2 : A \to_{\mathrm{OL}} A_2$. An amalgamation is an ortholattice $B$ with embeddings
$\psi_i : A_i \to_{\mathrm{OL}} B$ making $\psi_1 \circ \phi_1 = \psi_2 \circ \phi_2$; it is a
super-amalgamation if whenever $\psi_i(x_i) \le \psi_k(x_k)$ ($i \ne k$), some element $a \in A$
interpolates between them via
$\psi_i(x_i) \le \psi_i(\phi_i(a)) = \psi_k(\phi_k(a)) \le \psi_k(x_k)$.

This module constructs Miyazaki's canonical super-amalgamation for every V-formation
`V : VFormation A A₁ A₂` by forming the antisymmetrization orthoposet `AmalgOrthoposet V` on the
disjoint union `A₁ ⊕ A₂` and passing to its MacLaren–Dedekind–MacNeille completion
`DedekindCut (AmalgOrthoposet V)`.

## Main declarations

- `Ortholattice.VFormation`, `Ortholattice.Amalgamation`, `Ortholattice.Amalgamation.IsSuper`:
  V-formations, amalgamations, and super-amalgamations in the variety of ortholattices.
- `Ortholattice.AmalgOrthoposet`: Miyazaki's quotient orthoposet on `A₁ ⊕ A₂` carrying the canonical
  interpolating preorder across `V.φ₁` and `V.φ₂`.
- `Ortholattice.VFormation.superAmalgamLeft`, `Ortholattice.VFormation.superAmalgamRight`,
  `Ortholattice.VFormation.superAmalgamation`, `Ortholattice.VFormation.isSuper_superAmalgamation`:
  canonical super-amalgamation of any V-formation in the complete ortholattice
  `DedekindCut (AmalgOrthoposet V)`.
- `Ortholattice.exists_superAmalgamation`, `Ortholattice.exists_superAmalgamation_sameUniv`:
  Miyazaki's theorem in existential form (both general and same-universe).
- `Ortholattice.exists_nonDistrib_superAmalgamation`,
  `Ortholattice.not_exists_amalgamation_of_not_inj`: concrete non-Boolean witness on
  `Bool →ₒ BenzeneO6` and sharpness witness showing injectivity of the V-formation legs is
  necessary.
-/

@[expose] public section

namespace Ortholattice

open scoped Ortholattice

section Definitions

/-- A V-formation in the variety of ortholattices consists of three ortholattices `A`, `A₁`, `A₂`
and two injective ortholattice homomorphisms `φ₁ : A →ₒ A₁` and `φ₂ : A →ₒ A₂`. -/
@[ext]
structure VFormation (A A₁ A₂ : Type*) [Ortholattice A] [Ortholattice A₁]
    [Ortholattice A₂] where
  /-- Left leg embedding `A →ₒ A₁`. -/
  φ₁ : A →ₒ A₁
  /-- Right leg embedding `A →ₒ A₂`. -/
  φ₂ : A →ₒ A₂
  /-- Injectivity of `φ₁`. -/
  inj₁ : Function.Injective φ₁
  /-- Injectivity of `φ₂`. -/
  inj₂ : Function.Injective φ₂

/-- An amalgamation of a V-formation `V : VFormation A A₁ A₂` in an ortholattice `B` consists of
injective ortholattice homomorphisms `ψ₁ : A₁ →ₒ B` and `ψ₂ : A₂ →ₒ B` satisfying
`ψ₁.comp V.φ₁ = ψ₂.comp V.φ₂`. -/
@[ext]
structure Amalgamation {A A₁ A₂ : Type*} [Ortholattice A] [Ortholattice A₁] [Ortholattice A₂]
    (V : VFormation A A₁ A₂) (B : Type*) [Ortholattice B] where
  /-- Left amalgamating embedding `A₁ →ₒ B`. -/
  ψ₁ : A₁ →ₒ B
  /-- Right amalgamating embedding `A₂ →ₒ B`. -/
  ψ₂ : A₂ →ₒ B
  /-- Injectivity of `ψ₁`. -/
  inj₁ : Function.Injective ψ₁
  /-- Injectivity of `ψ₂`. -/
  inj₂ : Function.Injective ψ₂
  /-- Square commutativity `ψ₁ ∘ φ₁ = ψ₂ ∘ φ₂`. -/
  comm : ψ₁.comp V.φ₁ = ψ₂.comp V.φ₂

namespace Amalgamation

variable {A A₁ A₂ B : Type*} [Ortholattice A] [Ortholattice A₁] [Ortholattice A₂]
  [Ortholattice B] {V : VFormation A A₁ A₂} (M : Amalgamation V B)

/-- Pointwise evaluation of the amalgamating square commutativity. -/
@[simp, grind =] theorem comm_apply (a : A) : M.ψ₁ (V.φ₁ a) = M.ψ₂ (V.φ₂ a) :=
  DFunLike.congr_fun M.comm a

/-- An amalgamation `M : Amalgamation V B` is a super-amalgamation if every comparison between
images from different legs (`ψ₁ x₁ ≤ ψ₂ x₂` or `ψ₂ x₂ ≤ ψ₁ x₁`) is interpolated by an element
`a : A`. -/
def IsSuper : Prop :=
  (∀ x₁ : A₁, ∀ x₂ : A₂, M.ψ₁ x₁ ≤ M.ψ₂ x₂ →
    ∃ a : A, M.ψ₁ x₁ ≤ M.ψ₁ (V.φ₁ a) ∧ M.ψ₂ (V.φ₂ a) ≤ M.ψ₂ x₂) ∧
  (∀ x₂ : A₂, ∀ x₁ : A₁, M.ψ₂ x₂ ≤ M.ψ₁ x₁ →
    ∃ a : A, M.ψ₂ x₂ ≤ M.ψ₂ (V.φ₂ a) ∧ M.ψ₁ (V.φ₁ a) ≤ M.ψ₁ x₁)

/-- Definitional unfolding of `Amalgamation.IsSuper`. -/
theorem isSuper_iff : M.IsSuper ↔
    (∀ x₁ : A₁, ∀ x₂ : A₂, M.ψ₁ x₁ ≤ M.ψ₂ x₂ →
      ∃ a : A, M.ψ₁ x₁ ≤ M.ψ₁ (V.φ₁ a) ∧ M.ψ₂ (V.φ₂ a) ≤ M.ψ₂ x₂) ∧
    (∀ x₂ : A₂, ∀ x₁ : A₁, M.ψ₂ x₂ ≤ M.ψ₁ x₁ →
      ∃ a : A, M.ψ₂ x₂ ≤ M.ψ₂ (V.φ₂ a) ∧ M.ψ₁ (V.φ₁ a) ≤ M.ψ₁ x₁) := Iff.rfl

/-- By orthocomplementation symmetry, the left-to-right interpolation condition characterizes
`Amalgamation.IsSuper`. -/
theorem isSuper_iff_left : M.IsSuper ↔
    ∀ x₁ : A₁, ∀ x₂ : A₂, M.ψ₁ x₁ ≤ M.ψ₂ x₂ →
      ∃ a : A, M.ψ₁ x₁ ≤ M.ψ₁ (V.φ₁ a) ∧ M.ψ₂ (V.φ₂ a) ≤ M.ψ₂ x₂ := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x₂ x₁ hle ↦ ?_⟩⟩
  have hle' : M.ψ₁ x₁ᶜ ≤ M.ψ₂ x₂ᶜ := by
    rw [M.ψ₁.map_compl, M.ψ₂.map_compl, Ortholattice.compl_le_compl_iff]
    exact hle
  obtain ⟨a, ha₁, ha₂⟩ := h x₁ᶜ x₂ᶜ hle'
  refine ⟨aᶜ, ?_, ?_⟩
  · rw [V.φ₂.map_compl, M.ψ₂.map_compl, Ortholattice.le_compl_iff_le_compl, ← M.ψ₂.map_compl]
    exact ha₂
  · rw [V.φ₁.map_compl, M.ψ₁.map_compl, Ortholattice.compl_le_iff_compl_le, ← M.ψ₁.map_compl]
    exact ha₁

/-- Left-to-right super-amalgamation interpolation with explicit shared midpoint equality. -/
theorem IsSuper.exists_between_left (h : M.IsSuper) {x₁ : A₁} {x₂ : A₂}
    (hle : M.ψ₁ x₁ ≤ M.ψ₂ x₂) :
    ∃ a : A, M.ψ₁ x₁ ≤ M.ψ₁ (V.φ₁ a) ∧ M.ψ₁ (V.φ₁ a) = M.ψ₂ (V.φ₂ a) ∧
      M.ψ₂ (V.φ₂ a) ≤ M.ψ₂ x₂ := by
  obtain ⟨a, ha₁, ha₂⟩ := h.1 x₁ x₂ hle
  exact ⟨a, ha₁, M.comm_apply a, ha₂⟩

/-- Right-to-left super-amalgamation interpolation with explicit shared midpoint equality. -/
theorem IsSuper.exists_between_right (h : M.IsSuper) {x₂ : A₂} {x₁ : A₁}
    (hle : M.ψ₂ x₂ ≤ M.ψ₁ x₁) :
    ∃ a : A, M.ψ₂ x₂ ≤ M.ψ₂ (V.φ₂ a) ∧ M.ψ₂ (V.φ₂ a) = M.ψ₁ (V.φ₁ a) ∧
      M.ψ₁ (V.φ₁ a) ≤ M.ψ₁ x₁ := by
  obtain ⟨a, ha₂, ha₁⟩ := h.2 x₂ x₁ hle
  exact ⟨a, ha₂, (M.comm_apply a).symm, ha₁⟩

end Amalgamation

end Definitions

section MiyazakiConstruction

variable {A A₁ A₂ : Type*} [Ortholattice A] [Ortholattice A₁] [Ortholattice A₂]

/-- Preorder relation on `A₁ ⊕ A₂` induced by a V-formation `V : VFormation A A₁ A₂`,
interpolating cross-leg comparisons across `V.φ₁` and `V.φ₂`. -/
def amalgRel (V : VFormation A A₁ A₂) : A₁ ⊕ A₂ → A₁ ⊕ A₂ → Prop
  | .inl x₁, .inl y₁ => x₁ ≤ y₁
  | .inr x₂, .inr y₂ => x₂ ≤ y₂
  | .inl x₁, .inr y₂ => ∃ a : A, x₁ ≤ V.φ₁ a ∧ V.φ₂ a ≤ y₂
  | .inr x₂, .inl y₁ => ∃ a : A, x₂ ≤ V.φ₂ a ∧ V.φ₁ a ≤ y₁

/-- Reflexivity of `amalgRel V`. -/
theorem amalgRel_refl (V : VFormation A A₁ A₂) (x : A₁ ⊕ A₂) : amalgRel V x x := by
  cases x <;> exact le_rfl

/-- Transitivity of `amalgRel V`. -/
theorem amalgRel_trans (V : VFormation A A₁ A₂) {x y z : A₁ ⊕ A₂}
    (hxy : amalgRel V x y) (hyz : amalgRel V y z) : amalgRel V x z := by
  cases x with
  | inl x₁ =>
    cases y with
    | inl y₁ =>
      cases z with
      | inl z₁ => exact hxy.trans hyz
      | inr z₂ =>
        rcases hyz with ⟨a, ha₁, ha₂⟩
        exact ⟨a, hxy.trans ha₁, ha₂⟩
    | inr y₂ =>
      cases z with
      | inl z₁ =>
        rcases hxy with ⟨a, ha₁, ha₂⟩
        rcases hyz with ⟨b, hb₂, hb₁⟩
        have hab : a ≤ b := (V.φ₂.map_le_map_iff_of_injective V.inj₂).mp (ha₂.trans hb₂)
        exact ha₁.trans ((V.φ₁.mono hab).trans hb₁)
      | inr z₂ =>
        rcases hxy with ⟨a, ha₁, ha₂⟩
        exact ⟨a, ha₁, ha₂.trans hyz⟩
  | inr x₂ =>
    cases y with
    | inl y₁ =>
      cases z with
      | inl z₁ =>
        rcases hxy with ⟨a, ha₂, ha₁⟩
        exact ⟨a, ha₂, ha₁.trans hyz⟩
      | inr z₂ =>
        rcases hxy with ⟨a, ha₂, ha₁⟩
        rcases hyz with ⟨b, hb₁, hb₂⟩
        have hab : a ≤ b := (V.φ₁.map_le_map_iff_of_injective V.inj₁).mp (ha₁.trans hb₁)
        exact ha₂.trans ((V.φ₂.mono hab).trans hb₂)
    | inr y₂ =>
      cases z with
      | inl z₁ =>
        rcases hyz with ⟨a, ha₂, ha₁⟩
        exact ⟨a, hxy.trans ha₂, ha₁⟩
      | inr z₂ => exact hxy.trans hyz

/-- Equivalence relation (antisymmetrization kernel) associated with `amalgRel V`. -/
def amalgSetoid (V : VFormation A A₁ A₂) : Setoid (A₁ ⊕ A₂) where
  r x y := amalgRel V x y ∧ amalgRel V y x
  iseqv :=
    { refl := fun x ↦ ⟨amalgRel_refl V x, amalgRel_refl V x⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨amalgRel_trans V h₁.1 h₂.1, amalgRel_trans V h₂.2 h₁.2⟩ }

/-- Miyazaki's quotient orthoposet obtained by antisymmetrizing the interpolating preorder
`amalgRel V` on `A₁ ⊕ A₂`. -/
def AmalgOrthoposet (V : VFormation A A₁ A₂) : Type _ :=
  Quotient (amalgSetoid V)

namespace AmalgOrthoposet

variable (V : VFormation A A₁ A₂)

/-- Left leg inclusion `A₁ → AmalgOrthoposet V`. -/
def inl (x₁ : A₁) : AmalgOrthoposet V := Quotient.mk (amalgSetoid V) (.inl x₁)

/-- Right leg inclusion `A₂ → AmalgOrthoposet V`. -/
def inr (x₂ : A₂) : AmalgOrthoposet V := Quotient.mk (amalgSetoid V) (.inr x₂)

/-- Induction principle on `AmalgOrthoposet V` splitting into left-leg and right-leg images. -/
@[elab_as_elim]
theorem ind {p : AmalgOrthoposet V → Prop}
    (hl : ∀ x₁ : A₁, p (inl V x₁)) (hr : ∀ x₂ : A₂, p (inr V x₂))
    (q : AmalgOrthoposet V) : p q :=
  Quotient.ind (fun x ↦ match x with | Sum.inl x₁ => hl x₁ | Sum.inr x₂ => hr x₂) q

/-- Coordinatewise orthocomplementation on `A₁ ⊕ A₂`. -/
def sumCompl : A₁ ⊕ A₂ → A₁ ⊕ A₂
  | .inl x₁ => .inl x₁ᶜ
  | .inr x₂ => .inr x₂ᶜ

/-- Order-reversing compatibility of `sumCompl` with `amalgRel V`. -/
theorem amalgRel_sumCompl {x y : A₁ ⊕ A₂} (h : amalgRel V x y) :
    amalgRel V (sumCompl y) (sumCompl x) := by
  cases x with
  | inl x₁ =>
    cases y with
    | inl y₁ => exact Ortholattice.compl_anti h
    | inr y₂ =>
      rcases h with ⟨a, ha₁, ha₂⟩
      refine ⟨aᶜ, ?_, ?_⟩
      · show y₂ᶜ ≤ V.φ₂ aᶜ
        rw [V.φ₂.map_compl]
        exact Ortholattice.compl_anti ha₂
      · show V.φ₁ aᶜ ≤ x₁ᶜ
        rw [V.φ₁.map_compl]
        exact Ortholattice.compl_anti ha₁
  | inr x₂ =>
    cases y with
    | inl y₁ =>
      rcases h with ⟨a, ha₂, ha₁⟩
      refine ⟨aᶜ, ?_, ?_⟩
      · show y₁ᶜ ≤ V.φ₁ aᶜ
        rw [V.φ₁.map_compl]
        exact Ortholattice.compl_anti ha₁
      · show V.φ₂ aᶜ ≤ x₂ᶜ
        rw [V.φ₂.map_compl]
        exact Ortholattice.compl_anti ha₂
    | inr y₂ => exact Ortholattice.compl_anti h

/-- Partial order on `AmalgOrthoposet V` induced by `amalgRel V`. -/
instance instPartialOrder : PartialOrder (AmalgOrthoposet V) where
  le := Quotient.lift₂ (amalgRel V) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ amalgRel_trans V h₁.2 (amalgRel_trans V h h₂.1),
      fun h ↦ amalgRel_trans V h₁.1 (amalgRel_trans V h h₂.2)⟩
  le_refl x := Quotient.inductionOn x (amalgRel_refl V)
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ hxy hyz ↦ amalgRel_trans V hxy hyz
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ hxy hyx ↦ Quotient.sound ⟨hxy, hyx⟩

/-- Order comparison between two left-leg elements in `AmalgOrthoposet V`. -/
@[simp, grind =] theorem inl_le_inl_iff {x₁ y₁ : A₁} : inl V x₁ ≤ inl V y₁ ↔ x₁ ≤ y₁ := Iff.rfl

/-- Order comparison between two right-leg elements in `AmalgOrthoposet V`. -/
@[simp, grind =] theorem inr_le_inr_iff {x₂ y₂ : A₂} : inr V x₂ ≤ inr V y₂ ↔ x₂ ≤ y₂ := Iff.rfl

/-- Order comparison from the left leg to the right leg in `AmalgOrthoposet V`. -/
theorem inl_le_inr_iff {x₁ : A₁} {y₂ : A₂} :
    inl V x₁ ≤ inr V y₂ ↔ ∃ a : A, x₁ ≤ V.φ₁ a ∧ V.φ₂ a ≤ y₂ := Iff.rfl

/-- Order comparison from the right leg to the left leg in `AmalgOrthoposet V`. -/
theorem inr_le_inl_iff {x₂ : A₂} {y₁ : A₁} :
    inr V x₂ ≤ inl V y₁ ↔ ∃ a : A, x₂ ≤ V.φ₂ a ∧ V.φ₁ a ≤ y₁ := Iff.rfl

/-- Equality of left-leg images in `AmalgOrthoposet V`. -/
@[simp, grind =] theorem inl_eq_inl_iff {x₁ y₁ : A₁} : inl V x₁ = inl V y₁ ↔ x₁ = y₁ :=
  ⟨fun h ↦ le_antisymm ((inl_le_inl_iff V).mp h.le) ((inl_le_inl_iff V).mp h.ge),
    fun h ↦ h ▸ rfl⟩

/-- Equality of right-leg images in `AmalgOrthoposet V`. -/
@[simp, grind =] theorem inr_eq_inr_iff {x₂ y₂ : A₂} : inr V x₂ = inr V y₂ ↔ x₂ = y₂ :=
  ⟨fun h ↦ le_antisymm ((inr_le_inr_iff V).mp h.le) ((inr_le_inr_iff V).mp h.ge),
    fun h ↦ h ▸ rfl⟩

/-- `AmalgOrthoposet.inl` is injective. -/
theorem inl_injective : Function.Injective (inl V) := fun _ _ h ↦ (inl_eq_inl_iff V).mp h

/-- `AmalgOrthoposet.inr` is injective. -/
theorem inr_injective : Function.Injective (inr V) := fun _ _ h ↦ (inr_eq_inr_iff V).mp h

/-- Elements of `A` are identified across the two legs in `AmalgOrthoposet V`. -/
@[simp, grind =] theorem inl_phi₁_eq_inr_phi₂ (a : A) : inl V (V.φ₁ a) = inr V (V.φ₂ a) :=
  le_antisymm ((inl_le_inr_iff V).mpr ⟨a, le_rfl, le_rfl⟩)
    ((inr_le_inl_iff V).mpr ⟨a, le_rfl, le_rfl⟩)

/-- Bounded order instance on `AmalgOrthoposet V` with `⊥ = inl ⊥` and `⊤ = inl ⊤`. -/
instance instBoundedOrder : BoundedOrder (AmalgOrthoposet V) where
  bot := inl V ⊥
  top := inl V ⊤
  bot_le x := by
    induction x using AmalgOrthoposet.ind with
    | hl x₁ => exact (inl_le_inl_iff V).mpr bot_le
    | hr x₂ =>
      exact (inl_le_inr_iff V).mpr ⟨⊥, by rw [map_bot], by rw [map_bot]; exact bot_le⟩
  le_top x := by
    induction x using AmalgOrthoposet.ind with
    | hl x₁ => exact (inl_le_inl_iff V).mpr le_top
    | hr x₂ =>
      exact (inr_le_inl_iff V).mpr ⟨⊤, by rw [map_top]; exact le_top, by rw [map_top]⟩

/-- Orthocomplementation instance on `AmalgOrthoposet V`. -/
instance instCompl : Compl (AmalgOrthoposet V) where
  compl := Quotient.map sumCompl fun _ _ h ↦ ⟨amalgRel_sumCompl V h.2, amalgRel_sumCompl V h.1⟩

/-- `AmalgOrthoposet.inl` preserves `⊥`. -/
@[simp, grind =] theorem inl_bot : inl V (⊥ : A₁) = ⊥ := rfl

/-- `AmalgOrthoposet.inl` preserves `⊤`. -/
@[simp, grind =] theorem inl_top : inl V (⊤ : A₁) = ⊤ := rfl

/-- `AmalgOrthoposet.inr` preserves `⊥`. -/
@[simp, grind =] theorem inr_bot : inr V (⊥ : A₂) = ⊥ := by
  change inr V (⊥ : A₂) = inl V (⊥ : A₁)
  rw [← map_bot V.φ₂, ← map_bot V.φ₁, inl_phi₁_eq_inr_phi₂]

/-- `AmalgOrthoposet.inr` preserves `⊤`. -/
@[simp, grind =] theorem inr_top : inr V (⊤ : A₂) = ⊤ := by
  change inr V (⊤ : A₂) = inl V (⊤ : A₁)
  rw [← map_top V.φ₂, ← map_top V.φ₁, inl_phi₁_eq_inr_phi₂]

/-- `AmalgOrthoposet.inl` commutes with `ᶜ`. -/
@[simp, grind =] theorem inl_compl (x₁ : A₁) : (inl V x₁)ᶜ = inl V x₁ᶜ := rfl

/-- `AmalgOrthoposet.inr` commutes with `ᶜ`. -/
@[simp, grind =] theorem inr_compl (x₂ : A₂) : (inr V x₂)ᶜ = inr V x₂ᶜ := rfl

/-- Greatest lower bound of `{inl V x₁, inl V y₁}` in `AmalgOrthoposet V`. -/
theorem isGLB_inl_pair (x₁ y₁ : A₁) : IsGLB {inl V x₁, inl V y₁} (inl V (x₁ ⊓ y₁)) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro w (rfl | hw)
    · exact (inl_le_inl_iff V).mpr inf_le_left
    · rw [Set.mem_singleton_iff.mp hw]
      exact (inl_le_inl_iff V).mpr inf_le_right
  · have hzx : z ≤ inl V x₁ := hz (Set.mem_insert (inl V x₁) {inl V y₁})
    have hzy : z ≤ inl V y₁ := hz (Set.mem_insert_of_mem (inl V x₁) rfl)
    induction z using AmalgOrthoposet.ind with
    | hl z₁ =>
      exact (inl_le_inl_iff V).mpr (le_inf ((inl_le_inl_iff V).mp hzx) ((inl_le_inl_iff V).mp hzy))
    | hr z₂ =>
      rcases (inr_le_inl_iff V).mp hzx with ⟨a, haz₂, hax⟩
      rcases (inr_le_inl_iff V).mp hzy with ⟨b, hbz₂, hby⟩
      refine (inr_le_inl_iff V).mpr ⟨a ⊓ b, ?_, ?_⟩
      · rw [map_inf]
        exact le_inf haz₂ hbz₂
      · rw [map_inf]
        exact le_inf (inf_le_left.trans hax) (inf_le_right.trans hby)

/-- Greatest lower bound of `{inr V x₂, inr V y₂}` in `AmalgOrthoposet V`. -/
theorem isGLB_inr_pair (x₂ y₂ : A₂) : IsGLB {inr V x₂, inr V y₂} (inr V (x₂ ⊓ y₂)) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro w (rfl | hw)
    · exact (inr_le_inr_iff V).mpr inf_le_left
    · rw [Set.mem_singleton_iff.mp hw]
      exact (inr_le_inr_iff V).mpr inf_le_right
  · have hzx : z ≤ inr V x₂ := hz (Set.mem_insert (inr V x₂) {inr V y₂})
    have hzy : z ≤ inr V y₂ := hz (Set.mem_insert_of_mem (inr V x₂) rfl)
    induction z using AmalgOrthoposet.ind with
    | hl z₁ =>
      rcases (inl_le_inr_iff V).mp hzx with ⟨a, haz₁, hax⟩
      rcases (inl_le_inr_iff V).mp hzy with ⟨b, hbz₁, hby⟩
      refine (inl_le_inr_iff V).mpr ⟨a ⊓ b, ?_, ?_⟩
      · rw [map_inf]
        exact le_inf haz₁ hbz₁
      · rw [map_inf]
        exact le_inf (inf_le_left.trans hax) (inf_le_right.trans hby)
    | hr z₂ =>
      exact (inr_le_inr_iff V).mpr (le_inf ((inr_le_inr_iff V).mp hzx) ((inr_le_inr_iff V).mp hzy))

/-- Miyazaki's `Orthoposet` structure on `AmalgOrthoposet V`. -/
instance instOrthoposet : PaperLib.Orthoposet (AmalgOrthoposet V) :=
  let complCompl : ∀ u : AmalgOrthoposet V, uᶜᶜ = u := fun u ↦ by
    induction u using AmalgOrthoposet.ind with
    | hl u₁ => rw [inl_compl, inl_compl, Ortholattice.compl_compl]
    | hr u₂ => rw [inr_compl, inr_compl, Ortholattice.compl_compl]
  let complAnti : ∀ {u v : AmalgOrthoposet V}, u ≤ v → vᶜ ≤ uᶜ := fun {u v} huv ↦
    Quotient.inductionOn₂ u v (fun _ _ h ↦ amalgRel_sumCompl V h) huv
  { compl_compl := complCompl
    compl_anti := complAnti
    isGLB_compl := fun x ↦ by
      induction x using AmalgOrthoposet.ind with
      | hl x₁ =>
        rw [inl_compl, ← inl_bot V, ← Ortholattice.inf_compl_eq_bot x₁]
        exact isGLB_inl_pair V x₁ x₁ᶜ
      | hr x₂ =>
        rw [inr_compl, ← inr_bot V, ← Ortholattice.inf_compl_eq_bot x₂]
        exact isGLB_inr_pair V x₂ x₂ᶜ
    isLUB_compl := fun x ↦ by
      have compl_bot_loc : (⊥ : AmalgOrthoposet V)ᶜ = ⊤ := by
        rw [← inl_bot V, inl_compl, Ortholattice.compl_bot, inl_top V]
      have hglb_c : IsGLB {xᶜ, x} (⊥ : AmalgOrthoposet V) := by
        induction x using AmalgOrthoposet.ind with
        | hl x₁ =>
          rw [inl_compl, ← inl_bot V, ← Ortholattice.compl_inf_eq_bot x₁]
          exact isGLB_inl_pair V x₁ᶜ x₁
        | hr x₂ =>
          rw [inr_compl, ← inr_bot V, ← Ortholattice.compl_inf_eq_bot x₂]
          exact isGLB_inr_pair V x₂ᶜ x₂
      refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
      have hb' : bᶜ ∈ lowerBounds {xᶜ, x} := by
        rintro y (rfl | hy)
        · exact complAnti (hb (Set.mem_insert x {xᶜ}))
        · rw [Set.mem_singleton_iff.mp hy]
          have hle := complAnti (hb (Set.mem_insert_of_mem x rfl))
          rwa [complCompl x] at hle
      have hle := complAnti (hglb_c.2 hb')
      rwa [complCompl b, compl_bot_loc] at hle }

end AmalgOrthoposet

namespace VFormation

variable (V : VFormation A A₁ A₂)

/-- Canonical left embedding `A₁ →ₒ DedekindCut (AmalgOrthoposet V)` into the MacNeille
completion of Miyazaki's amalgamation orthoposet. -/
def superAmalgamLeft : A₁ →ₒ DedekindCut (AmalgOrthoposet V) :=
  DedekindCut.homOfOrthoposetInf (AmalgOrthoposet.inl V) (AmalgOrthoposet.inl_top V)
    (AmalgOrthoposet.inl_bot V) (fun x₁ ↦ (AmalgOrthoposet.inl_compl V x₁).symm)
    (AmalgOrthoposet.isGLB_inl_pair V)

/-- Canonical right embedding `A₂ →ₒ DedekindCut (AmalgOrthoposet V)` into the MacNeille
completion of Miyazaki's amalgamation orthoposet. -/
def superAmalgamRight : A₂ →ₒ DedekindCut (AmalgOrthoposet V) :=
  DedekindCut.homOfOrthoposetInf (AmalgOrthoposet.inr V) (AmalgOrthoposet.inr_top V)
    (AmalgOrthoposet.inr_bot V) (fun x₂ ↦ (AmalgOrthoposet.inr_compl V x₂).symm)
    (AmalgOrthoposet.isGLB_inr_pair V)

/-- Pointwise evaluation of `V.superAmalgamLeft`. -/
@[simp, grind =] theorem superAmalgamLeft_apply (x₁ : A₁) :
    V.superAmalgamLeft x₁ = DedekindCut.principal (AmalgOrthoposet.inl V x₁) := rfl

/-- Pointwise evaluation of `V.superAmalgamRight`. -/
@[simp, grind =] theorem superAmalgamRight_apply (x₂ : A₂) :
    V.superAmalgamRight x₂ = DedekindCut.principal (AmalgOrthoposet.inr V x₂) := rfl

/-- `V.superAmalgamLeft` is injective. -/
theorem superAmalgamLeft_injective : Function.Injective V.superAmalgamLeft :=
  DedekindCut.homOfOrthoposetInf_injective _ _ _ _ (AmalgOrthoposet.inl_injective V)

/-- `V.superAmalgamRight` is injective. -/
theorem superAmalgamRight_injective : Function.Injective V.superAmalgamRight :=
  DedekindCut.homOfOrthoposetInf_injective _ _ _ _ (AmalgOrthoposet.inr_injective V)

/-- Canonical amalgamation of `V : VFormation A A₁ A₂` in the complete ortholattice
`DedekindCut (AmalgOrthoposet V)`. -/
def superAmalgamation : Amalgamation V (DedekindCut (AmalgOrthoposet V)) where
  ψ₁ := V.superAmalgamLeft
  ψ₂ := V.superAmalgamRight
  inj₁ := V.superAmalgamLeft_injective
  inj₂ := V.superAmalgamRight_injective
  comm := by
    ext a
    simp only [OrtholatticeHom.comp_apply, superAmalgamLeft_apply, superAmalgamRight_apply,
      AmalgOrthoposet.inl_phi₁_eq_inr_phi₂]

/-- Left leg evaluation of `V.superAmalgamation`. -/
@[simp, grind =] theorem superAmalgamation_ψ₁ : V.superAmalgamation.ψ₁ = V.superAmalgamLeft := rfl

/-- Right leg evaluation of `V.superAmalgamation`. -/
@[simp, grind =] theorem superAmalgamation_ψ₂ : V.superAmalgamation.ψ₂ = V.superAmalgamRight := rfl

/-- Miyazaki's theorem (canonical form): `V.superAmalgamation` is a super-amalgamation of `V`. -/
theorem isSuper_superAmalgamation : V.superAmalgamation.IsSuper := by
  rw [Amalgamation.isSuper_iff_left]
  intro x₁ x₂ hle
  rw [superAmalgamation_ψ₁, superAmalgamation_ψ₂, superAmalgamLeft_apply, superAmalgamRight_apply,
    DedekindCut.principal_le_principal, AmalgOrthoposet.inl_le_inr_iff] at hle
  rcases hle with ⟨a, ha₁, ha₂⟩
  refine ⟨a, ?_, ?_⟩
  · simpa only [superAmalgamation_ψ₁, superAmalgamLeft_apply, DedekindCut.principal_le_principal,
      AmalgOrthoposet.inl_le_inl_iff] using ha₁
  · simpa only [superAmalgamation_ψ₂, superAmalgamRight_apply, DedekindCut.principal_le_principal,
      AmalgOrthoposet.inr_le_inr_iff] using ha₂

end VFormation

end MiyazakiConstruction

/-- Miyazaki's super-amalgamation theorem: every V-formation in the variety of ortholattices
admits a super-amalgamation (in fact, in a complete ortholattice). -/
theorem exists_superAmalgamation.{u₁, u₂, u₃} {A : Type u₁} {A₁ : Type u₂} {A₂ : Type u₃}
    [Ortholattice A] [Ortholattice A₁] [Ortholattice A₂] (V : VFormation A A₁ A₂) :
    ∃ (B : Type (max u₂ u₃)) (_ : CompleteOrtholattice B) (M : Amalgamation V B), M.IsSuper :=
  ⟨DedekindCut (AmalgOrthoposet V), inferInstance, V.superAmalgamation, V.isSuper_superAmalgamation⟩

/-- Same-universe specialization of Miyazaki's super-amalgamation theorem: when `A₁` and `A₂` lie in
universe `u`, the amalgamating complete ortholattice `B` also lies in universe `u`. -/
theorem exists_superAmalgamation_sameUniv.{u} {A : Type*} {A₁ A₂ : Type u} [Ortholattice A]
    [Ortholattice A₁] [Ortholattice A₂] (V : VFormation A A₁ A₂) :
    ∃ (B : Type u) (_ : CompleteOrtholattice B) (M : Amalgamation V B), M.IsSuper :=
  ⟨DedekindCut (AmalgOrthoposet V), inferInstance, V.superAmalgamation, V.isSuper_superAmalgamation⟩

section AmalgamationWitnesses

private def boolToBenzene : Bool →ₒ BenzeneO6 where
  toFun b := if b then ⊤ else ⊥
  map_sup' a b := by cases a <;> cases b <;> decide
  map_inf' a b := by cases a <;> cases b <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_compl' a := by cases a <;> decide

private lemma boolToBenzene_injective : Function.Injective boolToBenzene := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Positive non-Boolean witness: amalgamating two copies of the six-element benzene ortholattice
`BenzeneO6` over `Bool` yields a nontrivial non-distributive complete ortholattice admitting a
super-amalgamation. -/
theorem exists_nonDistrib_superAmalgamation :
    ∃ (V : VFormation Bool BenzeneO6 BenzeneO6) (B : Type) (_ : CompleteOrtholattice B)
      (M : Amalgamation V B), M.IsSuper ∧ Nontrivial B ∧
      ∃ x y z : B, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  let V : VFormation Bool BenzeneO6 BenzeneO6 :=
    ⟨boolToBenzene, boolToBenzene, boolToBenzene_injective, boolToBenzene_injective⟩
  let M := V.superAmalgamation
  have hnt : Nontrivial (DedekindCut (AmalgOrthoposet V)) := M.inj₁.nontrivial
  refine ⟨V, DedekindCut (AmalgOrthoposet V), inferInstance, M, V.isSuper_superAmalgamation, hnt,
    M.ψ₁ .bCompl, M.ψ₁ .b, M.ψ₁ .a, ?_⟩
  intro hdist
  have h1 : M.ψ₁ (.bCompl ⊓ (.b ⊔ .a)) = M.ψ₁ ((.bCompl ⊓ .b) ⊔ (.bCompl ⊓ .a)) := by
    rw [map_inf, map_sup, map_sup, map_inf, map_inf]
    exact hdist
  have h2 := M.inj₁ h1
  have hL : BenzeneO6.bCompl ⊓ (BenzeneO6.b ⊔ BenzeneO6.a) = BenzeneO6.bCompl := by decide
  have hR : (BenzeneO6.bCompl ⊓ BenzeneO6.b) ⊔ (BenzeneO6.bCompl ⊓ BenzeneO6.a) = BenzeneO6.a := by
    decide
  rw [hL, hR] at h2
  exact (by decide : BenzeneO6.bCompl ≠ BenzeneO6.a) h2

/-- Sharpness witness: dropping injectivity of `φ₁` breaks amalgamation; there is no ortholattice
`B` and embeddings `ψ₁ : PUnit →ₒ B`, `ψ₂ : BenzeneO6 →ₒ B` making the non-injective square with
`BenzeneO6 →ₒ PUnit` and `OrtholatticeHom.id BenzeneO6` commute. -/
theorem not_exists_amalgamation_of_not_inj :
    ¬ ∃ (B : Type) (_ : Ortholattice B) (ψ₁ : PUnit →ₒ B) (ψ₂ : BenzeneO6 →ₒ B),
      Function.Injective ψ₂ ∧
      ψ₁.comp
        { toFun := fun _ ↦ PUnit.unit
          map_sup' := fun _ _ ↦ rfl
          map_inf' := fun _ _ ↦ rfl
          map_top' := rfl
          map_bot' := rfl
          map_compl' := fun _ ↦ rfl } =
        ψ₂.comp (OrtholatticeHom.id BenzeneO6) := by
  rintro ⟨B, _, ψ₁, ψ₂, hψ₂, hcomm⟩
  have ha := DFunLike.congr_fun hcomm .a
  have hb := DFunLike.congr_fun hcomm .b
  have heq : ψ₂ .a = ψ₂ .b := ha.symm.trans hb
  exact absurd (hψ₂ heq) (by decide)

end AmalgamationWitnesses

end Ortholattice
