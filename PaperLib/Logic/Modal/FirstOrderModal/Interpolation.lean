module

public import PaperLib.Logic.Modal.FirstOrderModal.Bisimulation

/-!
# One-Variable First-Order Modal Logic: Interpolation, Definability, and Conservativity

This module develops the syntactic and bisimulation-soundness foundations of Craig interpolation,
projective Beth definability, bisimulation consistency, conservative extensions, and uniform
interpolation for constant-domain one-variable first-order modal logic $\mathsf{FOM}^1$ over
arbitrary universe-polymorphic predicate-symbol types `P : Type u` in both $\mathsf{Q}^1\mathsf{K}$
(`ValidK`) and $\mathsf{Q}^1\mathsf{S5}$ (`ValidS5`) under standard Lean axioms.

## Main declarations

- `FirstOrderModal.HasInterpolantK`, `FirstOrderModal.HasInterpolantS5`,
  `FirstOrderModal.HasCraigInterpolationK`, `FirstOrderModal.HasCraigInterpolationS5`: Craig
  interpolants and interpolation properties.
- `FirstOrderModal.copyAtom₂`, `FirstOrderModal.copy₁`, `FirstOrderModal.copy₂`,
  `FirstOrderModal.HasExplicitDefK`, `FirstOrderModal.HasExplicitDefS5`,
  `FirstOrderModal.HasImplicitDefK`, `FirstOrderModal.HasImplicitDefS5`,
  `FirstOrderModal.HasBethDefinabilityK`, `FirstOrderModal.HasBethDefinabilityS5`: explicit and
  implicit definability and fresh-renaming equivalences.
- `FirstOrderModal.BisimConsistentK`, `FirstOrderModal.BisimConsistentS5`,
  `FirstOrderModal.HasInterpolantK.not_bisimConsistentK`,
  `FirstOrderModal.HasInterpolantS5.not_bisimConsistentS5`,
  `FirstOrderModal.HasExplicitDefK.not_bisimConsistentK`,
  `FirstOrderModal.HasExplicitDefS5.not_bisimConsistentS5`: bisimulation consistency and
  soundness obstructions.
- `FirstOrderModal.IsConservativeExtensionK`, `FirstOrderModal.IsConservativeExtensionS5`,
  `FirstOrderModal.IsStrongConservativeExtensionK`,
  `FirstOrderModal.IsStrongConservativeExtensionS5`, `FirstOrderModal.IsUniformInterpolantK`,
  `FirstOrderModal.IsUniformInterpolantS5`, `FirstOrderModal.HasUniformInterpolantK`,
  `FirstOrderModal.HasUniformInterpolantS5`, `FirstOrderModal.HasUniformInterpolationK`,
  `FirstOrderModal.HasUniformInterpolationS5`: conservativity and uniform interpolation.
-/

public section

universe u v w w₁ w₂

namespace FirstOrderModal

namespace Formula

section ValidityHelpers

variable {P : Type u} {Q : Type v}

/-- Reflexivity of implication validity in $\mathsf{Q}^1\mathsf{K}$. -/
theorem ValidK.imp_refl (φ : Formula P) : (φ.imp φ).ValidK := fun _ _ _ ↦ by simp

/-- Transitivity of implication validity in $\mathsf{Q}^1\mathsf{K}$. -/
theorem ValidK.imp_trans {φ χ ψ : Formula P} (h₁ : (φ.imp χ).ValidK)
    (h₂ : (χ.imp ψ).ValidK) : (φ.imp ψ).ValidK := fun M w d ↦ by
  have h1 := h₁ M w d
  have h2 := h₂ M w d
  simp only [KripkeStructure.satisfies_iff, satisfies_imp] at h1 h2 ⊢
  exact fun hφ ↦ h2 (h1 hφ)

/-- Reflexivity of implication validity in $\mathsf{Q}^1\mathsf{S5}$. -/
theorem ValidS5.imp_refl (φ : Formula P) : (φ.imp φ).ValidS5 := fun _ _ _ ↦ by simp

/-- Transitivity of implication validity in $\mathsf{Q}^1\mathsf{S5}$. -/
theorem ValidS5.imp_trans {φ χ ψ : Formula P} (h₁ : (φ.imp χ).ValidS5)
    (h₂ : (χ.imp ψ).ValidS5) : (φ.imp ψ).ValidS5 := fun M w d ↦ by
  have h1 := h₁ M w d
  have h2 := h₂ M w d
  simp only [S5Structure.satisfies_iff, satisfies_imp] at h1 h2 ⊢
  exact fun hφ ↦ h2 (h1 hφ)

/-- Atom renaming preserves `ValidKIn` across arbitrary predicate-symbol types. -/
theorem ValidKIn.mapAtoms {φ : Formula P} (h : φ.ValidKIn.{u, w₁, w₂}) (f : P → Q) :
    (φ.mapAtoms f).ValidKIn.{v, w₁, w₂} := fun M w d ↦ by
  let M' : KripkeStructure.{u, w₁, w₂} P :=
    { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD,
      rel := M.rel, interp := fun w' p ↦ M.interp w' (f p) }
  have hm := h M' w d
  rw [KripkeStructure.satisfies_iff] at hm ⊢
  exact (satisfies_mapAtoms M.rel M.interp f w d φ).mpr hm

/-- Atom renaming preserves `ValidK` when the target predicate type lives in `Type u`. -/
theorem ValidK.mapAtoms {Q : Type u} {φ : Formula P} (h : φ.ValidK) (f : P → Q) :
    (φ.mapAtoms f).ValidK :=
  fun M w d ↦ ValidKIn.mapAtoms (Q := Q) (fun M' w' d' ↦ h M' w' d') f M w d

/-- Atom renaming preserves `ValidS5In` across arbitrary predicate-symbol types. -/
theorem ValidS5In.mapAtoms {φ : Formula P} (h : φ.ValidS5In.{u, w₁, w₂}) (f : P → Q) :
    (φ.mapAtoms f).ValidS5In.{v, w₁, w₂} := fun M w d ↦ by
  let M' : S5Structure.{u, w₁, w₂} P :=
    { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD,
      interp := fun w' p ↦ M.interp w' (f p) }
  have hm := h M' w d
  rw [S5Structure.satisfies_iff] at hm ⊢
  exact (satisfies_mapAtoms Set.univ M.interp f w d φ).mpr hm

/-- Atom renaming preserves `ValidS5` when the target predicate type lives in `Type u`. -/
theorem ValidS5.mapAtoms {Q : Type u} {φ : Formula P} (h : φ.ValidS5) (f : P → Q) :
    (φ.mapAtoms f).ValidS5 :=
  fun M w d ↦ ValidS5In.mapAtoms (Q := Q) (fun M' w' d' ↦ h M' w' d') f M w d

end ValidityHelpers

end Formula

/-! ### 1. Craig Interpolants and Craig Interpolation Properties -/

section CraigInterpolation

variable {P : Type u}

/-- Formulas `φ` and `ψ` admit a Craig interpolant `χ` in $\mathsf{Q}^1\mathsf{K}$. -/
def HasInterpolantK (φ ψ : Formula P) : Prop :=
  ∃ χ : Formula P, χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧ (φ.imp χ).ValidK ∧ (χ.imp ψ).ValidK

/-- Definitional expansion of `HasInterpolantK`. -/
lemma hasInterpolantK_def (φ ψ : Formula P) : HasInterpolantK φ ψ =
    (∃ χ : Formula P, χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧ (φ.imp χ).ValidK ∧ (χ.imp ψ).ValidK) := by
  rfl

/-- Unfolding characterization of `HasInterpolantK`. -/
@[simp, grind =] theorem hasInterpolantK_iff {φ ψ : Formula P} : HasInterpolantK φ ψ ↔
    ∃ χ : Formula P, χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧ (φ.imp χ).ValidK ∧ (χ.imp ψ).ValidK := by
  rfl

/-- Formulas `φ` and `ψ` admit a Craig interpolant `χ` in $\mathsf{Q}^1\mathsf{S5}$. -/
def HasInterpolantS5 (φ ψ : Formula P) : Prop :=
  ∃ χ : Formula P, χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧ (φ.imp χ).ValidS5 ∧ (χ.imp ψ).ValidS5

/-- Definitional expansion of `HasInterpolantS5`. -/
lemma hasInterpolantS5_def (φ ψ : Formula P) : HasInterpolantS5 φ ψ =
    (∃ χ : Formula P, χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧ (φ.imp χ).ValidS5 ∧ (χ.imp ψ).ValidS5) := by
  rfl

/-- Unfolding characterization of `HasInterpolantS5`. -/
@[simp, grind =] theorem hasInterpolantS5_iff {φ ψ : Formula P} : HasInterpolantS5 φ ψ ↔
    ∃ χ : Formula P, χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧ (φ.imp χ).ValidS5 ∧ (χ.imp ψ).ValidS5 := by
  rfl

/-- Existence of a $\mathsf{Q}^1\mathsf{K}$-interpolant entails $\mathsf{Q}^1\mathsf{K}$-validity
of `φ.imp ψ`. -/
theorem HasInterpolantK.validK_imp {φ ψ : Formula P} (h : HasInterpolantK φ ψ) :
    (φ.imp ψ).ValidK :=
  let ⟨_, _, h₁, h₂⟩ := h; Formula.ValidK.imp_trans h₁ h₂

/-- Every $\mathsf{Q}^1\mathsf{K}$-interpolant is also a $\mathsf{Q}^1\mathsf{S5}$-interpolant. -/
theorem HasInterpolantK.hasInterpolantS5 {φ ψ : Formula P} (h : HasInterpolantK φ ψ) :
    HasInterpolantS5 φ ψ :=
  let ⟨χ, hsig, h₁, h₂⟩ := h; ⟨χ, hsig, h₁.validS5, h₂.validS5⟩

/-- Existence of a $\mathsf{Q}^1\mathsf{S5}$-interpolant entails $\mathsf{Q}^1\mathsf{S5}$-validity
of `φ.imp ψ`. -/
theorem HasInterpolantS5.validS5_imp {φ ψ : Formula P} (h : HasInterpolantS5 φ ψ) :
    (φ.imp ψ).ValidS5 :=
  let ⟨_, _, h₁, h₂⟩ := h; Formula.ValidS5.imp_trans h₁ h₂

/-- The Craig interpolation property for $\mathsf{Q}^1\mathsf{K}$ over predicate type `P`. -/
def HasCraigInterpolationK (P : Type u) : Prop :=
  ∀ φ ψ : Formula P, (φ.imp ψ).ValidK → HasInterpolantK φ ψ

/-- Definitional expansion of `HasCraigInterpolationK`. -/
lemma hasCraigInterpolationK_def (P : Type u) : HasCraigInterpolationK P =
    ∀ φ ψ : Formula P, (φ.imp ψ).ValidK → HasInterpolantK φ ψ := by rfl

/-- Unfolding characterization of `HasCraigInterpolationK`. -/
@[simp, grind =] theorem hasCraigInterpolationK_iff (P : Type u) : HasCraigInterpolationK P ↔
    ∀ φ ψ : Formula P, (φ.imp ψ).ValidK → HasInterpolantK φ ψ := by rfl

/-- The Craig interpolation property for $\mathsf{Q}^1\mathsf{S5}$ over predicate type `P`. -/
def HasCraigInterpolationS5 (P : Type u) : Prop :=
  ∀ φ ψ : Formula P, (φ.imp ψ).ValidS5 → HasInterpolantS5 φ ψ

/-- Definitional expansion of `HasCraigInterpolationS5`. -/
lemma hasCraigInterpolationS5_def (P : Type u) : HasCraigInterpolationS5 P =
    ∀ φ ψ : Formula P, (φ.imp ψ).ValidS5 → HasInterpolantS5 φ ψ := by rfl

/-- Unfolding characterization of `HasCraigInterpolationS5`. -/
@[simp, grind =] theorem hasCraigInterpolationS5_iff (P : Type u) : HasCraigInterpolationS5 P ↔
    ∀ φ ψ : Formula P, (φ.imp ψ).ValidS5 → HasInterpolantS5 φ ψ := by rfl

end CraigInterpolation

/-! ### 2. Explicit and Implicit Definability -/

section BethDefinability

/-- Atom-renaming map sending symbols in `σ` to `Sum.inl p` and symbols outside `σ` to
`Sum.inr p`. -/
noncomputable def copyAtom₂ {P : Type u} (σ : Set P) (p : P) : P ⊕ P :=
  @ite _ (p ∈ σ) (Classical.propDecidable _) (Sum.inl p) (Sum.inr p)

/-- Definitional expansion of `copyAtom₂`. -/
lemma copyAtom₂_def {P : Type u} (σ : Set P) : copyAtom₂ σ =
    fun p ↦ @ite _ (p ∈ σ) (Classical.propDecidable _) (Sum.inl p) (Sum.inr p) := by rfl

/-- Applied definitional expansion of `copyAtom₂`. -/
lemma copyAtom₂_apply {P : Type u} (σ : Set P) (p : P) : copyAtom₂ σ p =
    @ite _ (p ∈ σ) (Classical.propDecidable _) (Sum.inl p) (Sum.inr p) := by rfl

/-- When `p ∈ σ`, `copyAtom₂ σ p` fixes `p` in the left copy `Sum.inl p`. -/
@[simp] theorem copyAtom₂_of_mem {P : Type u} {σ : Set P} {p : P} (hp : p ∈ σ) :
    copyAtom₂ σ p = Sum.inl p := by
  classical
  rw [copyAtom₂_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- When `p ∉ σ`, `copyAtom₂ σ p` moves `p` to the right copy `Sum.inr p`. -/
@[simp] theorem copyAtom₂_of_notMem {P : Type u} {σ : Set P} {p : P} (hp : p ∉ σ) :
    copyAtom₂ σ p = Sum.inr p := by
  classical
  rw [copyAtom₂_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- First disjoint copy embedding `Formula P → Formula (P ⊕ P)` via `Sum.inl`. -/
def copy₁ {P : Type u} (φ : Formula P) : Formula (P ⊕ P) := φ.mapAtoms Sum.inl

/-- Definitional expansion of `copy₁`. -/
lemma copy₁_def {P : Type u} :
    (copy₁ : Formula P → Formula (P ⊕ P)) = fun φ ↦ φ.mapAtoms Sum.inl := by rfl

/-- Unfolding characterization of `copy₁`. -/
@[simp, grind =] theorem copy₁_apply {P : Type u} (φ : Formula P) :
    copy₁ φ = φ.mapAtoms Sum.inl := by rfl

/-- Second copy embedding `Formula P → Formula (P ⊕ P)` sharing `σ` via `Sum.inl` and renaming
symbols outside `σ` via `Sum.inr`. -/
noncomputable def copy₂ {P : Type u} (σ : Set P) (φ : Formula P) : Formula (P ⊕ P) :=
  φ.mapAtoms (copyAtom₂ σ)

/-- Definitional expansion of `copy₂`. -/
lemma copy₂_def {P : Type u} (σ : Set P) :
    (copy₂ σ : Formula P → Formula (P ⊕ P)) = fun φ ↦ φ.mapAtoms (copyAtom₂ σ) := by rfl

/-- Unfolding characterization of `copy₂`. -/
@[simp, grind =] theorem copy₂_apply {P : Type u} (σ : Set P) (φ : Formula P) :
    copy₂ σ φ = φ.mapAtoms (copyAtom₂ σ) := by rfl

/-- Action of `copy₂ σ` on an atomic formula `.atom p` when `p ∈ σ`. -/
theorem copy₂_atom_of_mem {P : Type u} {σ : Set P} {p : P} (hp : p ∈ σ) :
    copy₂ σ (.atom p) = .atom (Sum.inl p) := by simp [hp]

/-- Action of `copy₂ σ` on an atomic formula `.atom p` when `p ∉ σ`. -/
theorem copy₂_atom_of_notMem {P : Type u} {σ : Set P} {p : P} (hp : p ∉ σ) :
    copy₂ σ (.atom p) = .atom (Sum.inr p) := by simp [hp]

/-- Formula `ψ` is explicitly `σ`-definable modulo `φ` in $\mathsf{Q}^1\mathsf{K}$. -/
def HasExplicitDefK {P : Type u} (σ : Set P) (φ ψ : Formula P) : Prop :=
  ∃ χ : Formula P, χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).ValidK

/-- Definitional expansion of `HasExplicitDefK`. -/
lemma hasExplicitDefK_def {P : Type u} (σ : Set P) (φ ψ : Formula P) : HasExplicitDefK σ φ ψ =
    ∃ χ : Formula P, χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).ValidK := by rfl

/-- Unfolding characterization of `HasExplicitDefK`. -/
@[simp, grind =] theorem hasExplicitDefK_iff {P : Type u} {σ : Set P} {φ ψ : Formula P} :
    HasExplicitDefK σ φ ψ ↔ ∃ χ : Formula P, χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).ValidK := by rfl

/-- Formula `ψ` is explicitly `σ`-definable modulo `φ` in $\mathsf{Q}^1\mathsf{S5}$. -/
def HasExplicitDefS5 {P : Type u} (σ : Set P) (φ ψ : Formula P) : Prop :=
  ∃ χ : Formula P, χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).ValidS5

/-- Definitional expansion of `HasExplicitDefS5`. -/
lemma hasExplicitDefS5_def {P : Type u} (σ : Set P) (φ ψ : Formula P) : HasExplicitDefS5 σ φ ψ =
    ∃ χ : Formula P, χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).ValidS5 := by rfl

/-- Unfolding characterization of `HasExplicitDefS5`. -/
@[simp, grind =] theorem hasExplicitDefS5_iff {P : Type u} {σ : Set P} {φ ψ : Formula P} :
    HasExplicitDefS5 σ φ ψ ↔ ∃ χ : Formula P, χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).ValidS5 := by
  rfl

/-- Explicit $\mathsf{Q}^1\mathsf{K}$-definability implies explicit
$\mathsf{Q}^1\mathsf{S5}$-definability. -/
theorem HasExplicitDefK.hasExplicitDefS5 {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : HasExplicitDefK σ φ ψ) : HasExplicitDefS5 σ φ ψ :=
  let ⟨χ, hsig, hv⟩ := h; ⟨χ, hsig, hv.validS5⟩

/-- Explicit $\mathsf{Q}^1\mathsf{K}$-definability is monotone in the defining signature `σ`. -/
theorem HasExplicitDefK.mono_sig {P : Type u} {σ σ' : Set P} (hsub : σ ⊆ σ')
    {φ ψ : Formula P} (h : HasExplicitDefK σ φ ψ) : HasExplicitDefK σ' φ ψ :=
  let ⟨χ, hsig, hv⟩ := h; ⟨χ, hsig.trans hsub, hv⟩

/-- Explicit $\mathsf{Q}^1\mathsf{S5}$-definability is monotone in the defining signature `σ`. -/
theorem HasExplicitDefS5.mono_sig {P : Type u} {σ σ' : Set P} (hsub : σ ⊆ σ')
    {φ ψ : Formula P} (h : HasExplicitDefS5 σ φ ψ) : HasExplicitDefS5 σ' φ ψ :=
  let ⟨χ, hsig, hv⟩ := h; ⟨χ, hsig.trans hsub, hv⟩

/-- Formula `ψ` is implicitly `σ`-definable modulo `φ` in $\mathsf{Q}^1\mathsf{K}$, expressed via
the canonical fresh-copy embedding into `P ⊕ P`. -/
def HasImplicitDefK {P : Type u} (σ : Set P) (φ ψ : Formula P) : Prop :=
  (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidK

/-- Definitional expansion of `HasImplicitDefK`. -/
lemma hasImplicitDefK_def {P : Type u} (σ : Set P) (φ ψ : Formula P) : HasImplicitDefK σ φ ψ =
    (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidK := by rfl

/-- Unfolding characterization of `HasImplicitDefK`. -/
@[simp, grind =] theorem hasImplicitDefK_iff {P : Type u} {σ : Set P} {φ ψ : Formula P} :
    HasImplicitDefK σ φ ψ ↔
      (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidK := by rfl

/-- Formula `ψ` is implicitly `σ`-definable modulo `φ` in $\mathsf{Q}^1\mathsf{S5}$, expressed via
the canonical fresh-copy embedding into `P ⊕ P`. -/
def HasImplicitDefS5 {P : Type u} (σ : Set P) (φ ψ : Formula P) : Prop :=
  (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidS5

/-- Definitional expansion of `HasImplicitDefS5`. -/
lemma hasImplicitDefS5_def {P : Type u} (σ : Set P) (φ ψ : Formula P) : HasImplicitDefS5 σ φ ψ =
    (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidS5 := by rfl

/-- Unfolding characterization of `HasImplicitDefS5`. -/
@[simp, grind =] theorem hasImplicitDefS5_iff {P : Type u} {σ : Set P} {φ ψ : Formula P} :
    HasImplicitDefS5 σ φ ψ ↔
      (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidS5 := by rfl

/-- Implicit $\mathsf{Q}^1\mathsf{K}$-definability implies implicit
$\mathsf{Q}^1\mathsf{S5}$-definability. -/
theorem HasImplicitDefK.hasImplicitDefS5 {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : HasImplicitDefK σ φ ψ) : HasImplicitDefS5 σ φ ψ :=
  Formula.ValidK.validS5 h

private noncomputable def collapseCopyMap {P : Type u} (σ' : Set P) : P ⊕ P → P ⊕ P
  | Sum.inl p => Sum.inl p
  | Sum.inr p => @ite _ (p ∈ σ') (Classical.propDecidable _) (Sum.inl p) (Sum.inr p)

private lemma collapseCopyMap_comp_inl {P : Type u} (σ' : Set P) :
    collapseCopyMap σ' ∘ Sum.inl = Sum.inl := rfl

private lemma collapseCopyMap_comp_copyAtom₂ {P : Type u} {σ σ' : Set P} (hsub : σ ⊆ σ') :
    collapseCopyMap σ' ∘ copyAtom₂ σ = copyAtom₂ σ' := by
  classical
  funext p
  by_cases hp : p ∈ σ
  · simp [collapseCopyMap, hp, hsub hp]
  · by_cases hp' : p ∈ σ'
    · rw [Function.comp_apply, copyAtom₂_of_notMem hp, copyAtom₂_of_mem hp', collapseCopyMap]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hp' h
    · rw [Function.comp_apply, copyAtom₂_of_notMem hp, copyAtom₂_of_notMem hp', collapseCopyMap]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hp'

/-- Implicit $\mathsf{Q}^1\mathsf{K}$-definability is monotone in the defining signature `σ`. -/
theorem HasImplicitDefK.mono_sig {P : Type u} {σ σ' : Set P} (hsub : σ ⊆ σ')
    {φ ψ : Formula P} (h : HasImplicitDefK σ φ ψ) : HasImplicitDefK σ' φ ψ := by
  simpa only [hasImplicitDefK_iff, copy₁_apply, copy₂_apply, Formula.mapAtoms_imp,
    Formula.mapAtoms_and, Formula.mapAtoms_iff, Formula.mapAtoms_comp,
    collapseCopyMap_comp_inl, collapseCopyMap_comp_copyAtom₂ hsub] using
    Formula.ValidK.mapAtoms h (collapseCopyMap σ')

/-- Implicit $\mathsf{Q}^1\mathsf{S5}$-definability is monotone in the defining signature `σ`. -/
theorem HasImplicitDefS5.mono_sig {P : Type u} {σ σ' : Set P} (hsub : σ ⊆ σ')
    {φ ψ : Formula P} (h : HasImplicitDefS5 σ φ ψ) : HasImplicitDefS5 σ' φ ψ := by
  simpa only [hasImplicitDefS5_iff, copy₁_apply, copy₂_apply, Formula.mapAtoms_imp,
    Formula.mapAtoms_and, Formula.mapAtoms_iff, Formula.mapAtoms_comp,
    collapseCopyMap_comp_inl, collapseCopyMap_comp_copyAtom₂ hsub] using
    Formula.ValidS5.mapAtoms h (collapseCopyMap σ')

private lemma satisfies_copy₁_iff_copy₂_of_sigSet_subset {P : Type u} {W : Type w₁} {D : Type w₂}
    {σ : Set P} {χ : Formula P} (hχ : χ.sigSet ⊆ σ) (R : SetRel W W)
    (I : W → P ⊕ P → Set D) (w : W) (d : D) :
    (copy₁ χ).Satisfies R I w d ↔ (copy₂ σ χ).Satisfies R I w d := by
  simp only [copy₁_apply, copy₂_apply, Formula.satisfies_mapAtoms]
  exact Formula.satisfies_congr_of_sigSet (fun p hp _ _ ↦ by rw [copyAtom₂_of_mem (hχ hp)]) w d

/-- Explicit $\mathsf{Q}^1\mathsf{K}$-definability implies implicit
$\mathsf{Q}^1\mathsf{K}$-definability. -/
theorem HasExplicitDefK.hasImplicitDefK {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : HasExplicitDefK σ φ ψ) : HasImplicitDefK σ φ ψ := by
  rcases h with ⟨χ, hsig, hv⟩
  intro M w d
  have h₁ := Formula.ValidK.mapAtoms hv Sum.inl M w d
  have h₂ := Formula.ValidK.mapAtoms hv (copyAtom₂ σ) M w d
  have hcongr := satisfies_copy₁_iff_copy₂_of_sigSet_subset hsig M.rel M.interp w d
  simp only [KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and,
    Formula.satisfies_iff, Formula.mapAtoms_imp, Formula.mapAtoms_iff, copy₁_apply,
    copy₂_apply] at h₁ h₂ ⊢
  exact fun ⟨hφ₁, hφ₂⟩ ↦ (h₁ hφ₁).trans (hcongr.trans (h₂ hφ₂).symm)

/-- Explicit $\mathsf{Q}^1\mathsf{S5}$-definability implies implicit
$\mathsf{Q}^1\mathsf{S5}$-definability. -/
theorem HasExplicitDefS5.hasImplicitDefS5 {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : HasExplicitDefS5 σ φ ψ) : HasImplicitDefS5 σ φ ψ := by
  rcases h with ⟨χ, hsig, hv⟩
  intro M w d
  have h₁ := Formula.ValidS5.mapAtoms hv Sum.inl M w d
  have h₂ := Formula.ValidS5.mapAtoms hv (copyAtom₂ σ) M w d
  have hcongr := satisfies_copy₁_iff_copy₂_of_sigSet_subset hsig Set.univ M.interp w d
  simp only [S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and,
    Formula.satisfies_iff, Formula.mapAtoms_imp, Formula.mapAtoms_iff, copy₁_apply,
    copy₂_apply] at h₁ h₂ ⊢
  exact fun ⟨hφ₁, hφ₂⟩ ↦ (h₁ hφ₁).trans (hcongr.trans (h₂ hφ₂).symm)

private lemma satisfies_copy_vs_mapAtoms {P : Type u} {Q : Type v} {W : Type w₁} {D : Type w₂}
    {σ : Set P} {g f : P → Q} {R : SetRel W W} (I : W → Q → Set D)
    {S : Set P} (heq : Set.EqOn g f (S ∩ σ))
    {θ : Formula P} (hθ : θ.sigSet ⊆ S) (w : W) (d : D) :
    ((copy₁ θ).Satisfies R (fun w' ↦ Sum.elim (fun p ↦ I w' (g p)) (fun p ↦ I w' (f p))) w d ↔
      (θ.mapAtoms g).Satisfies R I w d) ∧
    ((copy₂ σ θ).Satisfies R (fun w' ↦ Sum.elim (fun p ↦ I w' (g p)) (fun p ↦ I w' (f p))) w d ↔
      (θ.mapAtoms f).Satisfies R I w d) := by
  refine ⟨by simp [copy₁_apply, Formula.satisfies_mapAtoms], ?_⟩
  simp only [copy₂_apply, Formula.satisfies_mapAtoms]
  refine Formula.satisfies_congr_of_sigSet (fun p hp _ _ ↦ ?_) w d
  by_cases hpσ : p ∈ σ
  · simp [copyAtom₂_of_mem hpσ, heq ⟨hθ hp, hpσ⟩]
  · simp [copyAtom₂_of_notMem hpσ]

private lemma exists_interp_pullback {P : Type u} {Q : Type v} {W : Type w₁} {D : Type w₂}
    {σ : Set P} {g f : P → Q} {S : Set P} (hg : Set.InjOn g S) (hf : Set.InjOn f (S \ σ))
    (heq : Set.EqOn g f (S ∩ σ)) (hdisj : Disjoint (f '' (S \ σ)) (g '' S))
    (I : W → P ⊕ P → Set D) :
    ∃ I' : W → Q → Set D,
      (∀ p ∈ S, ∀ w', I' w' (g p) = I w' (Sum.inl p)) ∧
      (∀ p ∈ S, ∀ w', I' w' (f p) = I w' (copyAtom₂ σ p)) := by
  classical
  let I' : W → Q → Set D := fun w' q ↦
    if h₁ : ∃ p ∈ S, g p = q then I w' (Sum.inl (Classical.choose h₁))
    else if h₂ : ∃ p ∈ S \ σ, f p = q then I w' (Sum.inr (Classical.choose h₂))
    else ∅
  refine ⟨I', fun p hp w' ↦ ?_, fun p hp w' ↦ ?_⟩
  · have h₁ : ∃ p₁ ∈ S, g p₁ = g p := ⟨p, hp, rfl⟩
    dsimp only [I']
    split_ifs
    exact congrArg (fun x ↦ I w' (Sum.inl x))
      (hg (Classical.choose_spec h₁).1 hp (Classical.choose_spec h₁).2)
  · by_cases hpσ : p ∈ σ
    · have hfg : f p = g p := (heq ⟨hp, hpσ⟩).symm
      have h₁ : ∃ p₁ ∈ S, g p₁ = f p := ⟨p, hp, hfg.symm⟩
      rw [copyAtom₂_of_mem hpσ]
      dsimp only [I']
      split_ifs
      exact congrArg (fun x ↦ I w' (Sum.inl x))
        (hg (Classical.choose_spec h₁).1 hp ((Classical.choose_spec h₁).2.trans hfg))
    · rw [copyAtom₂_of_notMem hpσ]
      dsimp only [I']
      split_ifs with h₁ h₂
      · exfalso
        obtain ⟨p₁, hp₁, hgp⟩ := h₁
        exact Set.disjoint_left.mp hdisj ⟨p, ⟨hp, hpσ⟩, rfl⟩ ⟨p₁, hp₁, hgp⟩
      · exact congrArg (fun x ↦ I w' (Sum.inr x))
          (hf (Classical.choose_spec h₂).1 ⟨hp, hpσ⟩ (Classical.choose_spec h₂).2)
      · exact absurd ⟨p, ⟨hp, hpσ⟩, rfl⟩ h₂

private lemma satisfies_copy_iff_mapAtoms_pullback {P : Type u} {Q : Type v} {W : Type w₁}
    {D : Type w₂} {σ : Set P} {φ ψ : Formula P} {g f : P → Q} {R : SetRel W W}
    (I : W → P ⊕ P → Set D) (hg : Set.InjOn g (φ.sigSet ∪ ψ.sigSet))
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn g f ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (g '' (φ.sigSet ∪ ψ.sigSet)))
    (w : W) (d : D) :
    ∃ I' : W → Q → Set D,
      ((((φ.mapAtoms g).and (φ.mapAtoms f)).imp ((ψ.mapAtoms g).iff (ψ.mapAtoms f))).Satisfies
        R I' w d ↔
      (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).Satisfies R I w d) := by
  obtain ⟨I', hIg, hIf⟩ := exists_interp_pullback hg hf heq hdisj I
  refine ⟨I', ?_⟩
  have hcg : ∀ {θ : Formula P}, θ.sigSet ⊆ φ.sigSet ∪ ψ.sigSet →
      ((θ.mapAtoms g).Satisfies R I' w d ↔ (copy₁ θ).Satisfies R I w d) := by
    intro θ hθ
    simp only [copy₁_apply, Formula.satisfies_mapAtoms]
    exact Formula.satisfies_congr_of_sigSet (fun p hp w' _ ↦ by rw [hIg p (hθ hp) w']) w d
  have hcf : ∀ {θ : Formula P}, θ.sigSet ⊆ φ.sigSet ∪ ψ.sigSet →
      ((θ.mapAtoms f).Satisfies R I' w d ↔ (copy₂ σ θ).Satisfies R I w d) := by
    intro θ hθ
    simp only [copy₂_apply, Formula.satisfies_mapAtoms]
    exact Formula.satisfies_congr_of_sigSet (fun p hp w' _ ↦ by rw [hIf p (hθ hp) w']) w d
  simp only [Formula.satisfies_imp, Formula.satisfies_and, Formula.satisfies_iff,
    hcg Set.subset_union_left, hcf Set.subset_union_left,
    hcg Set.subset_union_right, hcf Set.subset_union_right]

/-- Universe-polymorphic equivalence between canonical `P ⊕ P` implicit definability in
$\mathsf{Q}^1\mathsf{K}$ and fresh-symbol substitutions `g, f : P → Q`. -/
theorem validKIn_copy_iff_mapAtoms {P : Type u} {Q : Type v} {σ : Set P} {φ ψ : Formula P}
    {g f : P → Q} (hg : Set.InjOn g (φ.sigSet ∪ ψ.sigSet))
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn g f ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (g '' (φ.sigSet ∪ ψ.sigSet))) :
    (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidKIn.{u, w₁, w₂} ↔
      (((φ.mapAtoms g).and (φ.mapAtoms f)).imp
        ((ψ.mapAtoms g).iff (ψ.mapAtoms f))).ValidKIn.{v, w₁, w₂} := by
  constructor
  · intro h M w d
    let M' : KripkeStructure.{u, w₁, w₂} (P ⊕ P) :=
      { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD, rel := M.rel,
        interp := fun w' ↦ Sum.elim (fun p ↦ M.interp w' (g p)) (fun p ↦ M.interp w' (f p)) }
    have hφc := satisfies_copy_vs_mapAtoms (R := M.rel) M.interp heq Set.subset_union_left w d
    have hψc := satisfies_copy_vs_mapAtoms (R := M.rel) M.interp heq Set.subset_union_right w d
    have hm := h M' w d
    simp only [M', KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and,
      Formula.satisfies_iff] at hm ⊢
    rw [hφc.1, hφc.2, hψc.1, hψc.2] at hm
    exact hm
  · intro h M w d
    obtain ⟨I', hiff⟩ := satisfies_copy_iff_mapAtoms_pullback M.interp hg hf heq hdisj w d
    let M' : KripkeStructure.{v, w₁, w₂} Q :=
      { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD,
        rel := M.rel, interp := I' }
    exact hiff.mp (h M' w d)

/-- Universe-polymorphic equivalence between canonical `P ⊕ P` implicit definability in
$\mathsf{Q}^1\mathsf{S5}$ and fresh-symbol substitutions `g, f : P → Q`. -/
theorem validS5In_copy_iff_mapAtoms {P : Type u} {Q : Type v} {σ : Set P} {φ ψ : Formula P}
    {g f : P → Q} (hg : Set.InjOn g (φ.sigSet ∪ ψ.sigSet))
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn g f ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (g '' (φ.sigSet ∪ ψ.sigSet))) :
    (((copy₁ φ).and (copy₂ σ φ)).imp ((copy₁ ψ).iff (copy₂ σ ψ))).ValidS5In.{u, w₁, w₂} ↔
      (((φ.mapAtoms g).and (φ.mapAtoms f)).imp
        ((ψ.mapAtoms g).iff (ψ.mapAtoms f))).ValidS5In.{v, w₁, w₂} := by
  constructor
  · intro h M w d
    let M' : S5Structure.{u, w₁, w₂} (P ⊕ P) :=
      { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD,
        interp := fun w' ↦ Sum.elim (fun p ↦ M.interp w' (g p)) (fun p ↦ M.interp w' (f p)) }
    have hφc := satisfies_copy_vs_mapAtoms (R := Set.univ) M.interp heq Set.subset_union_left w d
    have hψc := satisfies_copy_vs_mapAtoms (R := Set.univ) M.interp heq Set.subset_union_right w d
    have hm := h M' w d
    simp only [M', S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and,
      Formula.satisfies_iff] at hm ⊢
    rw [hφc.1, hφc.2, hψc.1, hψc.2] at hm
    exact hm
  · intro h M w d
    obtain ⟨I', hiff⟩ := satisfies_copy_iff_mapAtoms_pullback M.interp hg hf heq hdisj w d
    let M' : S5Structure.{v, w₁, w₂} Q :=
      { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD, interp := I' }
    exact hiff.mp (h M' w d)

/-- Characterization of `HasImplicitDefK` via arbitrary fresh-symbol maps `g, f : P → Q`. -/
theorem hasImplicitDefK_iff_mapAtoms {P Q : Type u} {σ : Set P} {φ ψ : Formula P}
    {g f : P → Q} (hg : Set.InjOn g (φ.sigSet ∪ ψ.sigSet))
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn g f ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (g '' (φ.sigSet ∪ ψ.sigSet))) :
    HasImplicitDefK σ φ ψ ↔
      (((φ.mapAtoms g).and (φ.mapAtoms f)).imp ((ψ.mapAtoms g).iff (ψ.mapAtoms f))).ValidK :=
  validKIn_copy_iff_mapAtoms.{u, u, u, u} hg hf heq hdisj

/-- Characterization of `HasImplicitDefS5` via arbitrary fresh-symbol maps `g, f : P → Q`. -/
theorem hasImplicitDefS5_iff_mapAtoms {P Q : Type u} {σ : Set P} {φ ψ : Formula P}
    {g f : P → Q} (hg : Set.InjOn g (φ.sigSet ∪ ψ.sigSet))
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn g f ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (g '' (φ.sigSet ∪ ψ.sigSet))) :
    HasImplicitDefS5 σ φ ψ ↔
      (((φ.mapAtoms g).and (φ.mapAtoms f)).imp ((ψ.mapAtoms g).iff (ψ.mapAtoms f))).ValidS5 :=
  validS5In_copy_iff_mapAtoms.{u, u, u, u} hg hf heq hdisj

/-- Characterization of `HasImplicitDefK` via an internal fresh renaming `f : P → P`. -/
theorem hasImplicitDefK_iff_rename {P : Type u} {σ : Set P} {φ ψ : Formula P} {f : P → P}
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn f id ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (φ.sigSet ∪ ψ.sigSet)) :
    HasImplicitDefK σ φ ψ ↔ ((φ.and (φ.mapAtoms f)).imp (ψ.iff (ψ.mapAtoms f))).ValidK := by
  simpa only [Formula.mapAtoms_id] using
    hasImplicitDefK_iff_mapAtoms (g := id) (f := f) (fun _ _ _ _ h ↦ h) hf heq.symm
      (by simpa only [Set.image_id] using hdisj)

/-- Characterization of `HasImplicitDefS5` via an internal fresh renaming `f : P → P`. -/
theorem hasImplicitDefS5_iff_rename {P : Type u} {σ : Set P} {φ ψ : Formula P} {f : P → P}
    (hf : Set.InjOn f ((φ.sigSet ∪ ψ.sigSet) \ σ))
    (heq : Set.EqOn f id ((φ.sigSet ∪ ψ.sigSet) ∩ σ))
    (hdisj : Disjoint (f '' ((φ.sigSet ∪ ψ.sigSet) \ σ)) (φ.sigSet ∪ ψ.sigSet)) :
    HasImplicitDefS5 σ φ ψ ↔ ((φ.and (φ.mapAtoms f)).imp (ψ.iff (ψ.mapAtoms f))).ValidS5 := by
  simpa only [Formula.mapAtoms_id] using
    hasImplicitDefS5_iff_mapAtoms (g := id) (f := f) (fun _ _ _ _ h ↦ h) hf heq.symm
      (by simpa only [Set.image_id] using hdisj)

/-- The projective Beth definability property for $\mathsf{Q}^1\mathsf{K}$. -/
def HasBethDefinabilityK (P : Type u) : Prop :=
  ∀ (σ : Set P) (φ ψ : Formula P), HasImplicitDefK σ φ ψ → HasExplicitDefK σ φ ψ

/-- Definitional expansion of `HasBethDefinabilityK`. -/
lemma hasBethDefinabilityK_def (P : Type u) :
    HasBethDefinabilityK P =
      ∀ (σ : Set P) (φ ψ : Formula P), HasImplicitDefK σ φ ψ → HasExplicitDefK σ φ ψ := by rfl

/-- Unfolding characterization of `HasBethDefinabilityK`. -/
@[simp, grind =]
theorem hasBethDefinabilityK_iff (P : Type u) :
    HasBethDefinabilityK P ↔
      ∀ (σ : Set P) (φ ψ : Formula P), HasImplicitDefK σ φ ψ → HasExplicitDefK σ φ ψ := by rfl

/-- The projective Beth definability property for $\mathsf{Q}^1\mathsf{S5}$. -/
def HasBethDefinabilityS5 (P : Type u) : Prop :=
  ∀ (σ : Set P) (φ ψ : Formula P), HasImplicitDefS5 σ φ ψ → HasExplicitDefS5 σ φ ψ

/-- Definitional expansion of `HasBethDefinabilityS5`. -/
lemma hasBethDefinabilityS5_def (P : Type u) :
    HasBethDefinabilityS5 P =
      ∀ (σ : Set P) (φ ψ : Formula P), HasImplicitDefS5 σ φ ψ → HasExplicitDefS5 σ φ ψ := by rfl

/-- Unfolding characterization of `HasBethDefinabilityS5`. -/
@[simp, grind =]
theorem hasBethDefinabilityS5_iff (P : Type u) :
    HasBethDefinabilityS5 P ↔
      ∀ (σ : Set P) (φ ψ : Formula P), HasImplicitDefS5 σ φ ψ → HasExplicitDefS5 σ φ ψ := by rfl

end BethDefinability

/-! ### 3. Bisimulation Consistency and Soundness -/

section BisimulationConsistency

variable {P : Type u}

/-- Two formulas `φ` and `ψ` are `σ`-bisimulation consistent in $\mathsf{Q}^1\mathsf{K}$. -/
def BisimConsistentK (σ : Set P) (φ ψ : Formula P) : Prop :=
  ∃ (M₁ M₂ : KripkeStructure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
    M₁.Satisfies w₁ d₁ φ ∧ M₂.Satisfies w₂ d₂ ψ ∧ Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂

/-- Definitional expansion of `BisimConsistentK`. -/
lemma bisimConsistentK_def (σ : Set P) (φ ψ : Formula P) :
    BisimConsistentK σ φ ψ =
      ∃ (M₁ M₂ : KripkeStructure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
        M₁.Satisfies w₁ d₁ φ ∧ M₂.Satisfies w₂ d₂ ψ ∧ Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ := by rfl

/-- Unfolding characterization of `BisimConsistentK`. -/
@[simp, grind =]
theorem bisimConsistentK_iff {σ : Set P} {φ ψ : Formula P} :
    BisimConsistentK σ φ ψ ↔
      ∃ (M₁ M₂ : KripkeStructure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
        M₁.Satisfies w₁ d₁ φ ∧ M₂.Satisfies w₂ d₂ ψ ∧ Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ := by rfl

/-- Two formulas `φ` and `ψ` are `σ`-$\mathsf{S5}$-bisimulation consistent. -/
def BisimConsistentS5 (σ : Set P) (φ ψ : Formula P) : Prop :=
  ∃ (M₁ M₂ : S5Structure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
    M₁.Satisfies w₁ d₁ φ ∧ M₂.Satisfies w₂ d₂ ψ ∧ S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂

/-- Definitional expansion of `BisimConsistentS5`. -/
lemma bisimConsistentS5_def (σ : Set P) (φ ψ : Formula P) :
    BisimConsistentS5 σ φ ψ =
      ∃ (M₁ M₂ : S5Structure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
        M₁.Satisfies w₁ d₁ φ ∧ M₂.Satisfies w₂ d₂ ψ ∧ S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ := by rfl

/-- Unfolding characterization of `BisimConsistentS5`. -/
@[simp, grind =]
theorem bisimConsistentS5_iff {σ : Set P} {φ ψ : Formula P} :
    BisimConsistentS5 σ φ ψ ↔
      ∃ (M₁ M₂ : S5Structure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
        M₁.Satisfies w₁ d₁ φ ∧ M₂.Satisfies w₂ d₂ ψ ∧ S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ := by rfl

/-- Equivalence between `BisimConsistentS5` and `BisimConsistentK` restricted to `S5Structure`s
viewed via `S5Structure.toKripkeStructure`. -/
theorem bisimConsistentS5_iff_exists_toKripkeStructure {σ : Set P} {φ ψ : Formula P} :
    BisimConsistentS5 σ φ ψ ↔
      ∃ (M₁ M₂ : S5Structure.{u, u, u} P) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
        M₁.toKripkeStructure.Satisfies w₁ d₁ φ ∧ M₂.toKripkeStructure.Satisfies w₂ d₂ ψ ∧
        Bisimilar σ M₁.toKripkeStructure w₁ d₁ M₂.toKripkeStructure w₂ d₂ := by
  simp only [bisimConsistentS5_iff, S5Structure.satisfies_toKripkeStructure,
    s5Bisimilar_iff_bisimilar]

/-- Every $\sigma$-$\mathsf{S5}$-bisimulation consistent pair is
$\sigma$-$\mathsf{K}$-bisimulation consistent. -/
theorem BisimConsistentS5.bisimConsistentK {σ : Set P} {φ ψ : Formula P}
    (h : BisimConsistentS5 σ φ ψ) : BisimConsistentK σ φ ψ :=
  let ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hbis⟩ :=
    bisimConsistentS5_iff_exists_toKripkeStructure.mp h
  ⟨M₁.toKripkeStructure, M₂.toKripkeStructure, w₁, d₁, w₂, d₂, h₁, h₂, hbis⟩

/-- Lift a `Type 0` pair of Kripke witnesses to `BisimConsistentK` in universe `u`. -/
theorem BisimConsistentK.of_type0 {σ : Set P} {φ ψ : Formula P}
    {M₁ M₂ : KripkeStructure.{u, 0, 0} P} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hφ : M₁.Satisfies w₁ d₁ φ) (hψ : M₂.Satisfies w₂ d₂ ψ)
    (hBis : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : BisimConsistentK σ φ ψ :=
  ⟨M₁.ulift.{u, u}, M₂.ulift.{u, u}, ⟨w₁⟩, ⟨d₁⟩, ⟨w₂⟩, ⟨d₂⟩,
    (KripkeStructure.satisfies_ulift_iff.{u, u} M₁ ⟨w₁⟩ ⟨d₁⟩ φ).mpr hφ,
    (KripkeStructure.satisfies_ulift_iff.{u, u} M₂ ⟨w₂⟩ ⟨d₂⟩ ψ).mpr hψ, hBis.ulift⟩

/-- Lift a `Type 0` pair of `S5Structure` witnesses to `BisimConsistentS5` in universe `u`. -/
theorem BisimConsistentS5.of_type0 {σ : Set P} {φ ψ : Formula P}
    {M₁ M₂ : S5Structure.{u, 0, 0} P} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hφ : M₁.Satisfies w₁ d₁ φ) (hψ : M₂.Satisfies w₂ d₂ ψ)
    (hBis : S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : BisimConsistentS5 σ φ ψ :=
  ⟨M₁.ulift.{u, u}, M₂.ulift.{u, u}, ⟨w₁⟩, ⟨d₁⟩, ⟨w₂⟩, ⟨d₂⟩,
    (S5Structure.satisfies_ulift_iff.{u, u} M₁ ⟨w₁⟩ ⟨d₁⟩ φ).mpr hφ,
    (S5Structure.satisfies_ulift_iff.{u, u} M₂ ⟨w₂⟩ ⟨d₂⟩ ψ).mpr hψ,
    s5Bisimilar_ulift_iff.{u, u, u, u}.mpr hBis⟩

/-- Symmetry of `BisimConsistentK`. -/
theorem BisimConsistentK.symm {σ : Set P} {φ ψ : Formula P} (h : BisimConsistentK σ φ ψ) :
    BisimConsistentK σ ψ φ :=
  let ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis⟩ := h
  ⟨M₂, M₁, w₂, d₂, w₁, d₁, h₂, h₁, hBis.symm⟩

/-- Signature downward monotonicity for `BisimConsistentK`. -/
theorem BisimConsistentK.mono_sig {σ σ' : Set P} (hsub : σ' ⊆ σ) {φ ψ : Formula P}
    (h : BisimConsistentK σ φ ψ) : BisimConsistentK σ' φ ψ :=
  let ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis⟩ := h
  ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis.mono hsub⟩

/-- Symmetry of `BisimConsistentS5`. -/
theorem BisimConsistentS5.symm {σ : Set P} {φ ψ : Formula P} (h : BisimConsistentS5 σ φ ψ) :
    BisimConsistentS5 σ ψ φ :=
  let ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis⟩ := h
  ⟨M₂, M₁, w₂, d₂, w₁, d₁, h₂, h₁, hBis.symm⟩

/-- Signature downward monotonicity for `BisimConsistentS5`. -/
theorem BisimConsistentS5.mono_sig {σ σ' : Set P} (hsub : σ' ⊆ σ) {φ ψ : Formula P}
    (h : BisimConsistentS5 σ φ ψ) : BisimConsistentS5 σ' φ ψ :=
  let ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis⟩ := h
  ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis.mono hsub⟩

/-- Failure of `(φ.imp ψ).ValidK` witnesses `BisimConsistentK σ φ ψ.neg` for any signature `σ`. -/
theorem BisimConsistentK.of_not_validK_imp (σ : Set P) {φ ψ : Formula P}
    (h : ¬ (φ.imp ψ).ValidK) : BisimConsistentK σ φ ψ.neg := by
  classical
  by_contra hno
  apply h
  intro M w d
  rw [KripkeStructure.satisfies_iff, Formula.satisfies_imp]
  intro hφ
  by_contra hψ
  exact hno ⟨M, M, w, d, w, d, hφ, hψ, Bisimilar.refl σ M w d⟩

/-- Failure of `(φ.imp ψ).ValidS5` witnesses `BisimConsistentS5 σ φ ψ.neg` for any signature `σ`.
-/
theorem BisimConsistentS5.of_not_validS5_imp (σ : Set P) {φ ψ : Formula P}
    (h : ¬ (φ.imp ψ).ValidS5) : BisimConsistentS5 σ φ ψ.neg := by
  classical
  by_contra hno
  apply h
  intro M w d
  rw [S5Structure.satisfies_iff, Formula.satisfies_imp]
  intro hφ
  by_contra hψ
  exact hno ⟨M, M, w, d, w, d, hφ, hψ, S5Bisimilar.refl σ M w d⟩

/-- Soundness against Craig interpolation in $\mathsf{Q}^1\mathsf{K}$. -/
theorem HasInterpolantK.not_bisimConsistentK {σ : Set P} {φ ψ : Formula P}
    (hInterp : HasInterpolantK φ ψ) (hsub : φ.sigSet ∩ ψ.sigSet ⊆ σ) :
    ¬ BisimConsistentK σ φ ψ.neg := by
  rintro ⟨M₁, M₂, w₁, d₁, w₂, d₂, hφ, hnegψ, hBis⟩
  rcases hInterp with ⟨χ, hχsig, hφχ, hχψ⟩
  have hχ₁ := (Formula.satisfies_imp M₁.rel M₁.interp w₁ d₁ φ χ).mp (hφχ M₁ w₁ d₁) hφ
  have hχ₂ := (formulaEquiv_iff.mp hBis.formulaEquiv χ (hχsig.trans hsub)).mp hχ₁
  have hψ₂ := (Formula.satisfies_imp M₂.rel M₂.interp w₂ d₂ χ ψ).mp (hχψ M₂ w₂ d₂) hχ₂
  exact (Formula.satisfies_neg M₂.rel M₂.interp w₂ d₂ ψ).mp hnegψ hψ₂

/-- Specialization of `HasInterpolantK.not_bisimConsistentK` to `σ = φ.sigSet ∩ ψ.sigSet`. -/
theorem HasInterpolantK.not_bisimConsistentK_inter {φ ψ : Formula P}
    (hInterp : HasInterpolantK φ ψ) : ¬ BisimConsistentK (φ.sigSet ∩ ψ.sigSet) φ ψ.neg :=
  hInterp.not_bisimConsistentK Set.Subset.rfl

/-- Soundness against Craig interpolation in $\mathsf{Q}^1\mathsf{S5}$. -/
theorem HasInterpolantS5.not_bisimConsistentS5 {σ : Set P} {φ ψ : Formula P}
    (hInterp : HasInterpolantS5 φ ψ) (hsub : φ.sigSet ∩ ψ.sigSet ⊆ σ) :
    ¬ BisimConsistentS5 σ φ ψ.neg := by
  rintro ⟨M₁, M₂, w₁, d₁, w₂, d₂, hφ, hnegψ, hBis⟩
  rcases hInterp with ⟨χ, hχsig, hφχ, hχψ⟩
  have hχ₁ := (Formula.satisfies_imp Set.univ M₁.interp w₁ d₁ φ χ).mp (hφχ M₁ w₁ d₁) hφ
  have hχ₂ := (hBis.satisfies_iff (hχsig.trans hsub)).mp hχ₁
  have hψ₂ := (Formula.satisfies_imp Set.univ M₂.interp w₂ d₂ χ ψ).mp (hχψ M₂ w₂ d₂) hχ₂
  exact (Formula.satisfies_neg Set.univ M₂.interp w₂ d₂ ψ).mp hnegψ hψ₂

/-- Specialization of `HasInterpolantS5.not_bisimConsistentS5` to `σ = φ.sigSet ∩ ψ.sigSet`. -/
theorem HasInterpolantS5.not_bisimConsistentS5_inter {φ ψ : Formula P}
    (hInterp : HasInterpolantS5 φ ψ) : ¬ BisimConsistentS5 (φ.sigSet ∩ ψ.sigSet) φ ψ.neg :=
  hInterp.not_bisimConsistentS5 Set.Subset.rfl

/-- Soundness against explicit definability in $\mathsf{Q}^1\mathsf{K}$. -/
theorem HasExplicitDefK.not_bisimConsistentK {σ : Set P} {φ ψ : Formula P}
    (hDef : HasExplicitDefK σ φ ψ) : ¬ BisimConsistentK σ (φ.and ψ) (φ.and ψ.neg) := by
  rintro ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis⟩
  rcases hDef with ⟨χ, hχsig, hv⟩
  have h₁' := (Formula.satisfies_and M₁.rel M₁.interp w₁ d₁ φ ψ).mp h₁
  have h₂' := (Formula.satisfies_and M₂.rel M₂.interp w₂ d₂ φ ψ.neg).mp h₂
  have hχ₁ := ((Formula.satisfies_iff _ _ _ _ _ _).mp
    ((Formula.satisfies_imp _ _ _ _ _ _).mp (hv M₁ w₁ d₁) h₁'.1)).mp h₁'.2
  have hχ₂ := (formulaEquiv_iff.mp hBis.formulaEquiv χ hχsig).mp hχ₁
  have hψ₂ := ((Formula.satisfies_iff _ _ _ _ _ _).mp
    ((Formula.satisfies_imp _ _ _ _ _ _).mp (hv M₂ w₂ d₂) h₂'.1)).mpr hχ₂
  exact (Formula.satisfies_neg M₂.rel M₂.interp w₂ d₂ ψ).mp h₂'.2 hψ₂

/-- Soundness against explicit definability in $\mathsf{Q}^1\mathsf{S5}$. -/
theorem HasExplicitDefS5.not_bisimConsistentS5 {σ : Set P} {φ ψ : Formula P}
    (hDef : HasExplicitDefS5 σ φ ψ) : ¬ BisimConsistentS5 σ (φ.and ψ) (φ.and ψ.neg) := by
  rintro ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, h₂, hBis⟩
  rcases hDef with ⟨χ, hχsig, hv⟩
  have h₁' := (Formula.satisfies_and Set.univ M₁.interp w₁ d₁ φ ψ).mp h₁
  have h₂' := (Formula.satisfies_and Set.univ M₂.interp w₂ d₂ φ ψ.neg).mp h₂
  have hχ₁ := ((Formula.satisfies_iff _ _ _ _ _ _).mp
    ((Formula.satisfies_imp _ _ _ _ _ _).mp (hv M₁ w₁ d₁) h₁'.1)).mp h₁'.2
  have hχ₂ := (hBis.satisfies_iff hχsig).mp hχ₁
  have hψ₂ := ((Formula.satisfies_iff _ _ _ _ _ _).mp
    ((Formula.satisfies_imp _ _ _ _ _ _).mp (hv M₂ w₂ d₂) h₂'.1)).mpr hχ₂
  exact (Formula.satisfies_neg Set.univ M₂.interp w₂ d₂ ψ).mp h₂'.2 hψ₂

end BisimulationConsistency

/-! ### 4. Conservative Extensions and Uniform Interpolants -/

section ConservativeAndUniform

variable {P : Type u}

/-- Formula `φ` is a conservative extension of `ψ` in $\mathsf{Q}^1\mathsf{K}$. -/
def IsConservativeExtensionK (φ ψ : Formula P) : Prop :=
  (φ.imp ψ).ValidK ∧ ∀ χ, χ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidK → (ψ.imp χ).ValidK

/-- Definitional expansion of `IsConservativeExtensionK`. -/
lemma isConservativeExtensionK_def (φ ψ : Formula P) : IsConservativeExtensionK φ ψ =
    ((φ.imp ψ).ValidK ∧ ∀ χ, χ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidK → (ψ.imp χ).ValidK) := by
  rfl

/-- Unfolding characterization of `IsConservativeExtensionK`. -/
@[simp, grind =] theorem isConservativeExtensionK_iff {φ ψ : Formula P} :
    IsConservativeExtensionK φ ψ ↔
      (φ.imp ψ).ValidK ∧ ∀ χ, χ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidK → (ψ.imp χ).ValidK := by
  rfl

/-- Formula `φ` is a conservative extension of `ψ` in $\mathsf{Q}^1\mathsf{S5}$. -/
def IsConservativeExtensionS5 (φ ψ : Formula P) : Prop :=
  (φ.imp ψ).ValidS5 ∧ ∀ χ, χ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidS5 → (ψ.imp χ).ValidS5

/-- Definitional expansion of `IsConservativeExtensionS5`. -/
lemma isConservativeExtensionS5_def (φ ψ : Formula P) : IsConservativeExtensionS5 φ ψ =
    ((φ.imp ψ).ValidS5 ∧ ∀ χ, χ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidS5 → (ψ.imp χ).ValidS5) := by
  rfl

/-- Unfolding characterization of `IsConservativeExtensionS5`. -/
@[simp, grind =] theorem isConservativeExtensionS5_iff {φ ψ : Formula P} :
    IsConservativeExtensionS5 φ ψ ↔ (φ.imp ψ).ValidS5 ∧
      ∀ χ, χ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidS5 → (ψ.imp χ).ValidS5 := by rfl

/-- Formula `φ` is a strong conservative extension of `ψ` in $\mathsf{Q}^1\mathsf{K}$. -/
def IsStrongConservativeExtensionK (φ ψ : Formula P) : Prop :=
  (φ.imp ψ).ValidK ∧
    ∀ χ, χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidK → (ψ.imp χ).ValidK

/-- Definitional expansion of `IsStrongConservativeExtensionK`. -/
lemma isStrongConservativeExtensionK_def (φ ψ : Formula P) : IsStrongConservativeExtensionK φ ψ =
    ((φ.imp ψ).ValidK ∧
      ∀ χ, χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidK → (ψ.imp χ).ValidK) := by rfl

/-- Unfolding characterization of `IsStrongConservativeExtensionK`. -/
@[simp, grind =] theorem isStrongConservativeExtensionK_iff {φ ψ : Formula P} :
    IsStrongConservativeExtensionK φ ψ ↔ (φ.imp ψ).ValidK ∧
      ∀ χ, χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidK → (ψ.imp χ).ValidK := by rfl

/-- Formula `φ` is a strong conservative extension of `ψ` in $\mathsf{Q}^1\mathsf{S5}$. -/
def IsStrongConservativeExtensionS5 (φ ψ : Formula P) : Prop :=
  (φ.imp ψ).ValidS5 ∧
    ∀ χ, χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidS5 → (ψ.imp χ).ValidS5

/-- Definitional expansion of `IsStrongConservativeExtensionS5`. -/
lemma isStrongConservativeExtensionS5_def (φ ψ : Formula P) : IsStrongConservativeExtensionS5 φ ψ =
    ((φ.imp ψ).ValidS5 ∧
      ∀ χ, χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidS5 → (ψ.imp χ).ValidS5) := by rfl

/-- Unfolding characterization of `IsStrongConservativeExtensionS5`. -/
@[simp, grind =] theorem isStrongConservativeExtensionS5_iff {φ ψ : Formula P} :
    IsStrongConservativeExtensionS5 φ ψ ↔ (φ.imp ψ).ValidS5 ∧
      ∀ χ, χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet → (φ.imp χ).ValidS5 → (ψ.imp χ).ValidS5 := by rfl

/-- Every strong conservative extension in $\mathsf{Q}^1\mathsf{K}$ is a conservative extension. -/
theorem IsStrongConservativeExtensionK.isConservativeExtensionK {φ ψ : Formula P}
    (h : IsStrongConservativeExtensionK φ ψ) : IsConservativeExtensionK φ ψ :=
  ⟨h.1, fun χ hsub hφχ ↦ h.2 χ (Set.inter_subset_left.trans hsub) hφχ⟩

/-- Every strong conservative extension in $\mathsf{Q}^1\mathsf{S5}$ is a conservative extension.
-/
theorem IsStrongConservativeExtensionS5.isConservativeExtensionS5 {φ ψ : Formula P}
    (h : IsStrongConservativeExtensionS5 φ ψ) : IsConservativeExtensionS5 φ ψ :=
  ⟨h.1, fun χ hsub hφχ ↦ h.2 χ (Set.inter_subset_left.trans hsub) hφχ⟩

/-- Formula `ψ` is a `σ`-uniform interpolant of `φ` in $\mathsf{Q}^1\mathsf{K}$. -/
def IsUniformInterpolantK (σ : Set P) (φ ψ : Formula P) : Prop :=
  ψ.sigSet = σ ∧ IsStrongConservativeExtensionK φ ψ

/-- Definitional expansion of `IsUniformInterpolantK`. -/
lemma isUniformInterpolantK_def (σ : Set P) (φ ψ : Formula P) :
    IsUniformInterpolantK σ φ ψ = (ψ.sigSet = σ ∧ IsStrongConservativeExtensionK φ ψ) := by rfl

/-- Unfolding characterization of `IsUniformInterpolantK`. -/
@[simp, grind =] theorem isUniformInterpolantK_iff {σ : Set P} {φ ψ : Formula P} :
    IsUniformInterpolantK σ φ ψ ↔ ψ.sigSet = σ ∧ IsStrongConservativeExtensionK φ ψ := by rfl

/-- Formula `ψ` is a `σ`-uniform interpolant of `φ` in $\mathsf{Q}^1\mathsf{S5}$. -/
def IsUniformInterpolantS5 (σ : Set P) (φ ψ : Formula P) : Prop :=
  ψ.sigSet = σ ∧ IsStrongConservativeExtensionS5 φ ψ

/-- Definitional expansion of `IsUniformInterpolantS5`. -/
lemma isUniformInterpolantS5_def (σ : Set P) (φ ψ : Formula P) :
    IsUniformInterpolantS5 σ φ ψ = (ψ.sigSet = σ ∧ IsStrongConservativeExtensionS5 φ ψ) := by rfl

/-- Unfolding characterization of `IsUniformInterpolantS5`. -/
@[simp, grind =] theorem isUniformInterpolantS5_iff {σ : Set P} {φ ψ : Formula P} :
    IsUniformInterpolantS5 σ φ ψ ↔ ψ.sigSet = σ ∧ IsStrongConservativeExtensionS5 φ ψ := by rfl

/-- A `(φ.sigSet ∩ χ.sigSet)`-uniform interpolant in $\mathsf{Q}^1\mathsf{K}$ yields a Craig
interpolant for any $\mathsf{Q}^1\mathsf{K}$-entailed formula `χ`. -/
theorem IsUniformInterpolantK.hasInterpolantK {φ ψ χ : Formula P}
    (h : IsUniformInterpolantK (φ.sigSet ∩ χ.sigSet) φ ψ) (himp : (φ.imp χ).ValidK) :
    HasInterpolantK φ χ :=
  ⟨ψ, h.1.subset, h.2.1, h.2.2 χ (by rw [h.1]; exact Set.inter_comm _ _ ▸ Set.Subset.rfl) himp⟩

/-- A `(φ.sigSet ∩ χ.sigSet)`-uniform interpolant in $\mathsf{Q}^1\mathsf{S5}$ yields a Craig
interpolant for any $\mathsf{Q}^1\mathsf{S5}$-entailed formula `χ`. -/
theorem IsUniformInterpolantS5.hasInterpolantS5 {φ ψ χ : Formula P}
    (h : IsUniformInterpolantS5 (φ.sigSet ∩ χ.sigSet) φ ψ) (himp : (φ.imp χ).ValidS5) :
    HasInterpolantS5 φ χ :=
  ⟨ψ, h.1.subset, h.2.1, h.2.2 χ (by rw [h.1]; exact Set.inter_comm _ _ ▸ Set.Subset.rfl) himp⟩

/-- Existence of a `σ`-uniform interpolant of `φ` in $\mathsf{Q}^1\mathsf{K}$. -/
def HasUniformInterpolantK (σ : Set P) (φ : Formula P) : Prop :=
  ∃ ψ : Formula P, IsUniformInterpolantK σ φ ψ

/-- Definitional expansion of `HasUniformInterpolantK`. -/
lemma hasUniformInterpolantK_def (σ : Set P) (φ : Formula P) :
    HasUniformInterpolantK σ φ = ∃ ψ : Formula P, IsUniformInterpolantK σ φ ψ := by rfl

/-- Unfolding characterization of `HasUniformInterpolantK`. -/
@[simp, grind =] theorem hasUniformInterpolantK_iff {σ : Set P} {φ : Formula P} :
    HasUniformInterpolantK σ φ ↔ ∃ ψ : Formula P, IsUniformInterpolantK σ φ ψ := by rfl

/-- Existence of a `σ`-uniform interpolant of `φ` in $\mathsf{Q}^1\mathsf{S5}$. -/
def HasUniformInterpolantS5 (σ : Set P) (φ : Formula P) : Prop :=
  ∃ ψ : Formula P, IsUniformInterpolantS5 σ φ ψ

/-- Definitional expansion of `HasUniformInterpolantS5`. -/
lemma hasUniformInterpolantS5_def (σ : Set P) (φ : Formula P) :
    HasUniformInterpolantS5 σ φ = ∃ ψ : Formula P, IsUniformInterpolantS5 σ φ ψ := by rfl

/-- Unfolding characterization of `HasUniformInterpolantS5`. -/
@[simp, grind =] theorem hasUniformInterpolantS5_iff {σ : Set P} {φ : Formula P} :
    HasUniformInterpolantS5 σ φ ↔ ∃ ψ : Formula P, IsUniformInterpolantS5 σ φ ψ := by rfl

/-- Existence of a `(φ.sigSet ∩ χ.sigSet)`-uniform interpolant implies `HasInterpolantK φ χ`. -/
theorem HasUniformInterpolantK.hasInterpolantK {φ χ : Formula P}
    (h : HasUniformInterpolantK (φ.sigSet ∩ χ.sigSet) φ) (himp : (φ.imp χ).ValidK) :
    HasInterpolantK φ χ :=
  let ⟨_, hψ⟩ := h; hψ.hasInterpolantK himp

/-- Existence of a `(φ.sigSet ∩ χ.sigSet)`-uniform interpolant implies `HasInterpolantS5 φ χ`. -/
theorem HasUniformInterpolantS5.hasInterpolantS5 {φ χ : Formula P}
    (h : HasUniformInterpolantS5 (φ.sigSet ∩ χ.sigSet) φ) (himp : (φ.imp χ).ValidS5) :
    HasInterpolantS5 φ χ :=
  let ⟨_, hψ⟩ := h; hψ.hasInterpolantS5 himp

/-- The uniform interpolation property for $\mathsf{Q}^1\mathsf{K}$. -/
def HasUniformInterpolationK (P : Type u) : Prop :=
  ∀ (σ : Set P) (φ : Formula P), σ ⊆ φ.sigSet → HasUniformInterpolantK σ φ

/-- Definitional expansion of `HasUniformInterpolationK`. -/
lemma hasUniformInterpolationK_def (P : Type u) : HasUniformInterpolationK P =
    ∀ (σ : Set P) (φ : Formula P), σ ⊆ φ.sigSet → HasUniformInterpolantK σ φ := by rfl

/-- Unfolding characterization of `HasUniformInterpolationK`. -/
@[simp, grind =] theorem hasUniformInterpolationK_iff (P : Type u) : HasUniformInterpolationK P ↔
    ∀ (σ : Set P) (φ : Formula P), σ ⊆ φ.sigSet → HasUniformInterpolantK σ φ := by rfl

/-- The uniform interpolation property for $\mathsf{Q}^1\mathsf{S5}$. -/
def HasUniformInterpolationS5 (P : Type u) : Prop :=
  ∀ (σ : Set P) (φ : Formula P), σ ⊆ φ.sigSet → HasUniformInterpolantS5 σ φ

/-- Definitional expansion of `HasUniformInterpolationS5`. -/
lemma hasUniformInterpolationS5_def (P : Type u) : HasUniformInterpolationS5 P =
    ∀ (σ : Set P) (φ : Formula P), σ ⊆ φ.sigSet → HasUniformInterpolantS5 σ φ := by rfl

/-- Unfolding characterization of `HasUniformInterpolationS5`. -/
@[simp, grind =] theorem hasUniformInterpolationS5_iff (P : Type u) : HasUniformInterpolationS5 P ↔
    ∀ (σ : Set P) (φ : Formula P), σ ⊆ φ.sigSet → HasUniformInterpolantS5 σ φ := by rfl

/-- Uniform interpolation implies Craig interpolation in $\mathsf{Q}^1\mathsf{K}$. -/
theorem HasUniformInterpolationK.hasCraigInterpolationK {P : Type u}
    (h : HasUniformInterpolationK P) : HasCraigInterpolationK P :=
  fun φ χ himp ↦ (h (φ.sigSet ∩ χ.sigSet) φ Set.inter_subset_left).hasInterpolantK himp

/-- Uniform interpolation implies Craig interpolation in $\mathsf{Q}^1\mathsf{S5}$. -/
theorem HasUniformInterpolationS5.hasCraigInterpolationS5 {P : Type u}
    (h : HasUniformInterpolationS5 P) : HasCraigInterpolationS5 P :=
  fun φ χ himp ↦ (h (φ.sigSet ∩ χ.sigSet) φ Set.inter_subset_left).hasInterpolantS5 himp

private noncomputable def tautPad {P : Type u} (T : Finset P) : Formula P :=
  Formula.conjList (T.toList.map fun p ↦ (Formula.atom p).or (Formula.atom p).neg)

private lemma sigSet_tautPad {P : Type u} (T : Finset P) :
    (tautPad T).sigSet = (T : Set P) := by
  ext r
  simp only [tautPad, Formula.mem_sigSet_conjList_iff, List.mem_map, Finset.mem_toList,
    Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hr⟩
    simp only [Formula.sigSet_or, Formula.sigSet_neg, Formula.sigSet_atom, Set.union_self,
      Set.mem_singleton_iff] at hr
    rwa [hr]
  · intro hr
    exact ⟨_, ⟨r, hr, rfl⟩, by simp⟩

private lemma validK_tautPad {P : Type u} (T : Finset P) : (tautPad T).ValidK := by
  intro M w d
  simp only [tautPad, KripkeStructure.satisfies_iff, Formula.satisfies_conjList, List.mem_map]
  rintro _ ⟨p, _, rfl⟩
  simp only [Formula.satisfies_or, Formula.satisfies_neg, Formula.satisfies_atom]
  exact Classical.em (d ∈ M.interp w p)

/-- Equivalence between subsignature and arbitrary finite-signature uniform interpolation in
$\mathsf{Q}^1\mathsf{K}$. -/
theorem hasUniformInterpolationK_iff_forall_finite (P : Type u) :
    HasUniformInterpolationK P ↔
      ∀ (σ : Set P) (φ : Formula P), σ.Finite → HasUniformInterpolantK σ φ := by
  refine ⟨fun h σ φ hfin ↦ ?_, fun h σ φ hsub ↦ h σ φ (φ.sigSet_finite.subset hsub)⟩
  classical
  obtain ⟨ψ₀, hψ₀sig, hψ₀imp, hψ₀cons⟩ := h (σ ∩ φ.sigSet) φ Set.inter_subset_right
  have hdiff : (σ \ φ.sigSet).Finite := hfin.subset Set.sdiff_subset
  let T : Finset P := hdiff.toFinset
  have hT : (ψ₀.and (tautPad T)).sigSet = σ := by
    rw [Formula.sigSet_and, hψ₀sig, sigSet_tautPad, Set.Finite.coe_toFinset hdiff,
      Set.inter_union_sdiff]
  refine ⟨ψ₀.and (tautPad T), hT, fun M w d ↦ ?_, fun χ hsub hφχ ↦ ?_⟩
  · simp only [KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
    exact fun hφ ↦ ⟨(Formula.satisfies_imp M.rel M.interp w d φ ψ₀).mp (hψ₀imp M w d) hφ,
      validK_tautPad T M w d⟩
  · have hsub' : χ.sigSet ∩ φ.sigSet ⊆ ψ₀.sigSet := by
      rw [hψ₀sig]
      intro r hr
      exact ⟨by simpa [hT] using hsub hr, hr.2⟩
    intro M w d
    have h' := hψ₀cons χ hsub' hφχ M w d
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
      at h' ⊢
    exact fun ⟨h₁, _⟩ ↦ h' h₁

/-- Equivalence between subsignature and arbitrary finite-signature uniform interpolation in
$\mathsf{Q}^1\mathsf{S5}$. -/
theorem hasUniformInterpolationS5_iff_forall_finite (P : Type u) :
    HasUniformInterpolationS5 P ↔
      ∀ (σ : Set P) (φ : Formula P), σ.Finite → HasUniformInterpolantS5 σ φ := by
  refine ⟨fun h σ φ hfin ↦ ?_, fun h σ φ hsub ↦ h σ φ (φ.sigSet_finite.subset hsub)⟩
  classical
  obtain ⟨ψ₀, hψ₀sig, hψ₀imp, hψ₀cons⟩ := h (σ ∩ φ.sigSet) φ Set.inter_subset_right
  have hdiff : (σ \ φ.sigSet).Finite := hfin.subset Set.sdiff_subset
  let T : Finset P := hdiff.toFinset
  have hT : (ψ₀.and (tautPad T)).sigSet = σ := by
    rw [Formula.sigSet_and, hψ₀sig, sigSet_tautPad, Set.Finite.coe_toFinset hdiff,
      Set.inter_union_sdiff]
  refine ⟨ψ₀.and (tautPad T), hT, fun M w d ↦ ?_, fun χ hsub hφχ ↦ ?_⟩
  · simp only [S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
    exact fun hφ ↦ ⟨(Formula.satisfies_imp Set.univ M.interp w d φ ψ₀).mp (hψ₀imp M w d) hφ,
      (validK_tautPad T).validS5 M w d⟩
  · have hsub' : χ.sigSet ∩ φ.sigSet ⊆ ψ₀.sigSet := by
      rw [hψ₀sig]
      intro r hr
      exact ⟨by simpa [hT] using hsub hr, hr.2⟩
    intro M w d
    have h' := hψ₀cons χ hsub' hφχ M w d
    simp only [S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
      at h' ⊢
    exact fun ⟨h₁, _⟩ ↦ h' h₁

end ConservativeAndUniform

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `p ∧ q` and `p` admit Craig interpolant `p` in both
$\mathsf{Q}^1\mathsf{K}$ and $\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_hasInterpolantK_and_hasInterpolantS5 :
    ∃ φ ψ : Formula (Fin 2), HasInterpolantK φ ψ ∧ HasInterpolantS5 φ ψ := by
  let p : Formula (Fin 2) := .atom 0
  let q : Formula (Fin 2) := .atom 1
  have hk : HasInterpolantK (p.and q) p := by
    refine ⟨p, fun _ hx ↦ ⟨Or.inl hx, hx⟩, fun M w d ↦ ?_, fun M w d ↦ by simp [p]⟩
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
    exact And.left
  exact ⟨p.and q, p, hk, hk.hasInterpolantS5⟩

/-- Negative witness: distinct atoms `p` and `q` admit no Craig interpolant in
$\mathsf{Q}^1\mathsf{K}$ or $\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_not_hasInterpolantK_and_not_hasInterpolantS5 :
    ∃ φ ψ : Formula (Fin 2), ¬ HasInterpolantK φ ψ ∧ ¬ HasInterpolantS5 φ ψ := by
  let p : Formula (Fin 2) := .atom 0
  let q : Formula (Fin 2) := .atom 1
  refine ⟨p, q, fun h ↦ ?_, fun h ↦ ?_⟩
  · let M : KripkeStructure.{0, 0, 0} (Fin 2) :=
      { W := PUnit, D := PUnit, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨PUnit.unit⟩,
        rel := ∅, interp := fun _ i ↦ if i = 0 then Set.univ else ∅ }
    have hsat := h.validK_imp M PUnit.unit PUnit.unit
    simp [p, q, M] at hsat
  · let M : S5Structure.{0, 0, 0} (Fin 2) :=
      { W := PUnit, D := PUnit, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨PUnit.unit⟩,
        interp := fun _ i ↦ if i = 0 then Set.univ else ∅ }
    have hsat := h.validS5_imp M PUnit.unit PUnit.unit
    simp [p, q, M] at hsat

private lemma bisimConsistentS5_empty_p_pneg :
    let p : Formula Unit := .atom ()
    BisimConsistentS5 ∅ p p.neg ∧
      BisimConsistentS5 ∅ (Formula.top.and p) (Formula.top.and p.neg) := by
  let M₁ : S5Structure.{0, 0, 0} Unit :=
    { W := PUnit, D := PUnit, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨PUnit.unit⟩,
      interp := fun _ _ ↦ Set.univ }
  let M₂ : S5Structure.{0, 0, 0} Unit :=
    { W := PUnit, D := PUnit, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨PUnit.unit⟩,
      interp := fun _ _ ↦ ∅ }
  have hbis : S5Bisimilar ∅ M₁ PUnit.unit PUnit.unit M₂ PUnit.unit PUnit.unit := by
    refine s5Bisimilar_iff.mpr ⟨Set.univ, Set.univ, isS5Bisimulation_iff.mpr ?_, trivial, trivial,
      litTypeEquiv_iff.mpr fun _ hp ↦ hp.elim⟩
    exact ⟨fun _ _ _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, trivial, litTypeEquiv_iff.mpr fun _ hp ↦ hp.elim⟩,
        fun _ ↦ ⟨PUnit.unit, trivial, litTypeEquiv_iff.mpr fun _ hp ↦ hp.elim⟩⟩,
      fun _ _ _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, trivial, litTypeEquiv_iff.mpr fun _ hp ↦ hp.elim⟩,
        fun _ ↦ ⟨PUnit.unit, trivial, litTypeEquiv_iff.mpr fun _ hp ↦ hp.elim⟩⟩⟩
  exact ⟨BisimConsistentS5.of_type0 (by simp [M₁]) (by simp [M₂]) hbis,
    BisimConsistentS5.of_type0 (by simp [M₁]) (by simp [M₂]) hbis⟩

/-- Positive witness for bisimulation consistency: `p` and `¬p` are `∅`-bisimulation consistent in
both $\mathsf{Q}^1\mathsf{K}$ and $\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_bisimConsistentK_and_bisimConsistentS5 :
    ∃ φ ψ : Formula Unit, BisimConsistentK ∅ φ ψ ∧ BisimConsistentS5 ∅ φ ψ :=
  ⟨Formula.atom (), (Formula.atom ()).neg, bisimConsistentS5_empty_p_pneg.1.bisimConsistentK,
    bisimConsistentS5_empty_p_pneg.1⟩

/-- Negative witness for bisimulation consistency: `p` and `¬p` are not `{()}`-bisimulation
consistent in either $\mathsf{Q}^1\mathsf{K}$ or $\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_not_bisimConsistentK_and_not_bisimConsistentS5 :
    ∃ (σ : Set Unit) (φ ψ : Formula Unit),
      ¬ BisimConsistentK σ φ ψ ∧ ¬ BisimConsistentS5 σ φ ψ := by
  let p : Formula Unit := .atom ()
  have hk : HasInterpolantK p p :=
    ⟨p, by simp, Formula.ValidK.imp_refl p, Formula.ValidK.imp_refl p⟩
  have hsig : p.sigSet ∩ p.sigSet = {()} := by simp [p]
  have h₁ := hk.not_bisimConsistentK_inter
  have h₂ := hk.hasInterpolantS5.not_bisimConsistentS5_inter
  rw [hsig] at h₁ h₂
  exact ⟨{()}, p, p.neg, h₁, h₂⟩

/-- Positive witness for explicit and implicit definability in both $\mathsf{Q}^1\mathsf{K}$ and
$\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_hasExplicitDefK_and_hasExplicitDefS5 :
    ∃ (σ : Set (Fin 2)) (φ ψ : Formula (Fin 2)),
      HasExplicitDefK σ φ ψ ∧ HasExplicitDefS5 σ φ ψ ∧
      HasImplicitDefK σ φ ψ ∧ HasImplicitDefS5 σ φ ψ := by
  let p : Formula (Fin 2) := .atom 0
  let q : Formula (Fin 2) := .atom 1
  have hk : HasExplicitDefK {0} (p.iff q) q := by
    refine ⟨p, by simp [p], fun M w d ↦ ?_⟩
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_iff]
    exact Iff.symm
  exact ⟨{0}, p.iff q, q, hk, hk.hasExplicitDefS5, hk.hasImplicitDefK,
    hk.hasExplicitDefS5.hasImplicitDefS5⟩

/-- Negative witness for explicit definability: an atom `p` is not explicitly definable over `∅`
modulo `⊤` in either $\mathsf{Q}^1\mathsf{K}$ or $\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_not_hasExplicitDefK_and_not_hasExplicitDefS5 :
    ∃ (σ : Set Unit) (φ ψ : Formula Unit),
      ¬ HasExplicitDefK σ φ ψ ∧ ¬ HasExplicitDefS5 σ φ ψ :=
  ⟨∅, .top, .atom (),
    fun h ↦ h.not_bisimConsistentK bisimConsistentS5_empty_p_pneg.2.bisimConsistentK,
    fun h ↦ h.not_bisimConsistentS5 bisimConsistentS5_empty_p_pneg.2⟩

/-- Positive witness for conservative extensions and uniform interpolants in both
$\mathsf{Q}^1\mathsf{K}$ and $\mathsf{Q}^1\mathsf{S5}$. -/
theorem exists_isConservativeExtension_and_isUniformInterpolant :
    ∃ (σ : Set (Fin 2)) (φ ψ : Formula (Fin 2)),
      IsConservativeExtensionK φ ψ ∧ IsUniformInterpolantK σ φ ψ ∧
      IsConservativeExtensionS5 φ ψ ∧ IsUniformInterpolantS5 σ φ ψ := by
  let p : Formula (Fin 2) := .atom 0
  let q : Formula (Fin 2) := .atom 1
  have hcongr : ∀ {W D : Type} (R : SetRel W W) (I : W → Fin 2 → Set D) {χ : Formula (Fin 2)},
      χ.sigSet ∩ (p.and q).sigSet ⊆ p.sigSet → ∀ w d,
      χ.Satisfies R I w d ↔
        χ.Satisfies R (fun w' r ↦ if r = 1 then Set.univ else I w' r) w d :=
    fun _ _ _ hsub w d ↦ Formula.satisfies_congr_of_sigSet (fun r hr _ _ ↦ by
      by_cases hr1 : r = 1
      · subst hr1; exact absurd (hsub ⟨hr, by simp [p, q]⟩) (by simp [p])
      · simp [hr1]) w d
  have hk : IsStrongConservativeExtensionK (p.and q) p := by
    refine ⟨fun M w d ↦ ?_, fun χ hsub hφχ M w d ↦ ?_⟩
    · simp only [KripkeStructure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
      exact And.left
    · rw [KripkeStructure.satisfies_iff, Formula.satisfies_imp]
      intro hp
      let M' : KripkeStructure.{0, 0, 0} (Fin 2) :=
        { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD, rel := M.rel,
          interp := fun w' r ↦ if r = 1 then Set.univ else M.interp w' r }
      have hsat : M'.Satisfies w d (p.and q) := by
        simp only [M', KripkeStructure.satisfies_iff, Formula.satisfies_and, Formula.satisfies_atom,
          p, q]
        exact ⟨by simpa [p] using hp, trivial⟩
      have hχM' := (Formula.satisfies_imp M'.rel M'.interp w d (p.and q) χ).mp (hφχ M' w d) hsat
      exact (hcongr M.rel M.interp hsub w d).mpr hχM'
  have hs5 : IsStrongConservativeExtensionS5 (p.and q) p := by
    refine ⟨fun M w d ↦ ?_, fun χ hsub hφχ M w d ↦ ?_⟩
    · simp only [S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
      exact And.left
    · rw [S5Structure.satisfies_iff, Formula.satisfies_imp]
      intro hp
      let M' : S5Structure.{0, 0, 0} (Fin 2) :=
        { W := M.W, D := M.D, nonemptyW := M.nonemptyW, nonemptyD := M.nonemptyD,
          interp := fun w' r ↦ if r = 1 then Set.univ else M.interp w' r }
      have hsat : M'.Satisfies w d (p.and q) := by
        simp only [M', S5Structure.satisfies_iff, Formula.satisfies_and, Formula.satisfies_atom,
          p, q]
        exact ⟨by simpa [p] using hp, trivial⟩
      have hχM' := (Formula.satisfies_imp Set.univ M'.interp w d (p.and q) χ).mp (hφχ M' w d) hsat
      exact (hcongr Set.univ M.interp hsub w d).mpr hχM'
  exact ⟨{0}, p.and q, p, hk.isConservativeExtensionK, ⟨by simp [p], hk⟩,
    hs5.isConservativeExtensionS5, ⟨by simp [p], hs5⟩⟩

private def sameOn (a b : Formula (Fin 4)) : Formula (Fin 4) :=
  (((a.and b).dia.imp (a.imp b).box).and ((a.and b.neg).dia.imp (a.imp b.neg).box)).all

private def disagree (a b p : Formula (Fin 4)) : Formula (Fin 4) :=
  (((a.and p).dia.and (b.and p.neg).dia).or ((a.and p.neg).dia.and (b.and p).dia)).ex

private lemma satisfies_sameOn_iff {W D : Type} (I : W → Fin 4 → Set D) (w : W) (d : D)
    (a b : Formula (Fin 4)) :
    (sameOn a b).Satisfies Set.univ I w d ↔
      ∀ x : D, ((∃ w', a.Satisfies Set.univ I w' x ∧ b.Satisfies Set.univ I w' x) →
          ∀ w', a.Satisfies Set.univ I w' x → b.Satisfies Set.univ I w' x) ∧
        ((∃ w', a.Satisfies Set.univ I w' x ∧ ¬ b.Satisfies Set.univ I w' x) →
          ∀ w', a.Satisfies Set.univ I w' x → ¬ b.Satisfies Set.univ I w' x) := by
  simp [sameOn]

private lemma sameOn_world_eq {W D : Type} {I : W → Fin 4 → Set D} {w : W} {d : D}
    {a b : Formula (Fin 4)} (hsame : (sameOn a b).Satisfies Set.univ I w d)
    {w₁ w₂ : W} {x : D} (h₁ : a.Satisfies Set.univ I w₁ x) (h₂ : a.Satisfies Set.univ I w₂ x) :
    b.Satisfies Set.univ I w₁ x ↔ b.Satisfies Set.univ I w₂ x := by
  have hx := (satisfies_sameOn_iff I w d a b).mp hsame x
  exact ⟨fun hb₁ ↦ hx.1 ⟨w₁, h₁, hb₁⟩ w₂ h₂,
    fun hb₂ ↦ by by_contra hnb₁; exact hx.2 ⟨w₁, h₁, hnb₁⟩ w₂ h₂ hb₂⟩

private lemma exists_disagree_of_sameOn {W D : Type} {I : W → Fin 4 → Set D} {w : W} {d : D}
    {a b p : Formula (Fin 4)} {u v : W}
    (hsa : (sameOn a p).Satisfies Set.univ I w d) (hsb : (sameOn b p).Satisfies Set.univ I w d)
    (hu : ∀ x, a.Satisfies Set.univ I u x) (hv : ∀ x, b.Satisfies Set.univ I v x)
    (hdab : (disagree a b p).Satisfies Set.univ I w d) :
    ∃ x : D, ¬ (p.Satisfies Set.univ I u x ↔ p.Satisfies Set.univ I v x) := by
  simp only [disagree, Formula.satisfies_ex, Formula.satisfies_or, Formula.satisfies_and,
    Formula.satisfies_dia, Formula.satisfies_neg, Set.mem_univ, true_and] at hdab
  rcases hdab with ⟨x, ⟨⟨u', hau, hpu⟩, ⟨v', hbv, hnpv⟩⟩ | ⟨⟨u', hau, hnpu⟩, ⟨v', hbv, hpv⟩⟩⟩
  · refine ⟨x, fun hiff ↦ hnpv ?_⟩
    exact (sameOn_world_eq hsb (hv x) hbv).mp (hiff.mp ((sameOn_world_eq hsa hau (hu x)).mp hpu))
  · refine ⟨x, fun hiff ↦ hnpu ?_⟩
    exact (sameOn_world_eq hsa (hu x) hau).mp (hiff.mpr ((sameOn_world_eq hsb hbv (hv x)).mp hpv))

/-- Separation witness: in $\mathsf{Q}^1\mathsf{S5}$, a conservative extension need not be a strong
conservative extension. -/
theorem exists_isConservativeExtensionS5_not_strong :
    ∃ φ ψ : Formula (Fin 4),
      IsConservativeExtensionS5 φ ψ ∧ ¬ IsStrongConservativeExtensionS5 φ ψ := by
  let p : Formula (Fin 4) := .atom 0
  let q : Formula (Fin 4) := .atom 1
  let r₁ : Formula (Fin 4) := .atom 2
  let r₂ : Formula (Fin 4) := .atom 3
  let ψ : Formula (Fin 4) := ((p.ex.and p.neg.ex).box).and ((p.dia.and p.neg.dia).all)
  let constQ : Formula (Fin 4) := (q.all.or q.neg.all).box
  let φ : Formula (Fin 4) := (constQ.and ((sameOn q p).and (sameOn q.neg p))).and ψ
  let c₁ : Formula (Fin 4) := r₁.and r₂.neg
  let c₂ : Formula (Fin 4) := r₁.neg.and r₂
  let c₃ : Formula (Fin 4) := r₁.and r₂
  let negChi : Formula (Fin 4) :=
    (c₁.all.dia.and (c₂.all.dia.and c₃.all.dia)).and
      (((sameOn c₁ p).and ((sameOn c₂ p).and (sameOn c₃ p))).and
        ((disagree c₁ c₂ p).and ((disagree c₂ c₃ p).and (disagree c₁ c₃ p))))
  let χ : Formula (Fin 4) := negChi.neg
  let M₁ : S5Structure.{0, 0, 0} (Fin 4) :=
    { W := Bool, D := Bool, nonemptyW := ⟨true⟩, nonemptyD := ⟨true⟩,
      interp := fun w i ↦
        if i = 0 then {d | d = w}
        else if i = 1 then if w then Set.univ else ∅ else ∅ }
  have hM₁φ : ∀ (w : M₁.W) (d : M₁.D), M₁.Satisfies w d φ := by
    intro w d
    rw [S5Structure.satisfies_iff]
    simp only [φ, Formula.satisfies_and]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [constQ, q, Formula.satisfies_box, Formula.satisfies_or, Formula.satisfies_all,
        Formula.satisfies_neg, Formula.satisfies_atom, M₁]
      intro w' _
      cases w' <;> simp
    · rw [satisfies_sameOn_iff]
      intro x
      refine ⟨fun ⟨w', _, _⟩ w'' _ ↦ ?_, fun ⟨w', _, _⟩ w'' _ ↦ ?_⟩ <;>
        · cases w' <;> cases w'' <;> simp_all [q, p, M₁]
    · rw [satisfies_sameOn_iff]
      intro x
      refine ⟨fun ⟨w', _, _⟩ w'' _ ↦ ?_, fun ⟨w', _, _⟩ w'' _ ↦ ?_⟩ <;>
        · cases w' <;> cases w'' <;> simp_all [q, p, M₁]
    · simp only [ψ, Formula.satisfies_and, Formula.satisfies_box, Formula.satisfies_ex,
        Formula.satisfies_all, Formula.satisfies_dia, Formula.satisfies_neg, Formula.satisfies_atom,
        p, M₁]
      exact ⟨fun w' _ ↦ ⟨⟨w', by simp⟩, ⟨!w', by cases w' <;> simp⟩⟩,
        fun d' ↦ ⟨⟨d', trivial, by simp⟩, ⟨!d', trivial, by cases d' <;> simp⟩⟩⟩
  refine ⟨φ, ψ, ⟨fun M w d ↦ by
      simp only [φ, S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and]
      exact And.right, fun θ hθsig hφθ M w d ↦ ?_⟩, fun hstrong ↦ ?_⟩
  · rw [S5Structure.satisfies_iff, Formula.satisfies_imp]
    intro hψ
    have hψ' :
        (∀ w' : M.W, (∃ d' : M.D, d' ∈ M.interp w' 0) ∧ (∃ d' : M.D, d' ∉ M.interp w' 0)) ∧
        (∀ d' : M.D, (∃ w' : M.W, d' ∈ M.interp w' 0) ∧ (∃ w' : M.W, d' ∉ M.interp w' 0)) := by
      simpa [ψ, p] using hψ
    let b : Bool := @ite _ (d ∈ M.interp w 0) (Classical.propDecidable _) true false
    have hlt : ∀ {v₁ : M.W} {e₁ : M.D} {v₂ e₂ : Bool},
        (e₁ ∈ M.interp v₁ 0 ↔ e₂ = v₂) → LitTypeEquiv {0} M v₁ e₁ M₁ v₂ e₂ := by
      intro v₁ e₁ v₂ e₂ h
      exact litTypeEquiv_iff.mpr fun r hr ↦ by obtain rfl : r = 0 := hr; simpa [M₁] using h
    have hbis : S5Bisimilar {0} M w d M₁ true b := by
      refine s5Bisimilar_iff.mpr ⟨Set.univ, Set.univ, isS5Bisimulation_iff.mpr ?_, trivial, trivial,
        hlt (by by_cases hd : d ∈ M.interp w 0 <;> simp [b, hd])⟩
      refine ⟨fun v₁ v₂ _ ↦ ⟨fun e₁ ↦ ?_, fun e₂ ↦ ?_⟩,
        fun e₁ e₂ _ ↦ ⟨fun v₁ ↦ ?_, fun v₂ ↦ ?_⟩⟩
      · by_cases he : e₁ ∈ M.interp v₁ 0
        · exact ⟨v₂, trivial, hlt (by simp [he])⟩
        · exact ⟨!v₂, trivial, hlt (by cases v₂ <;> simp [he])⟩
      · by_cases he : e₂ = v₂
        · obtain ⟨e₁, he₁⟩ := (hψ'.1 v₁).1
          exact ⟨e₁, trivial, hlt (by simp [he, he₁])⟩
        · obtain ⟨e₁, he₁⟩ := (hψ'.1 v₁).2
          exact ⟨e₁, trivial, hlt (by simp [he, he₁])⟩
      · by_cases hv : e₁ ∈ M.interp v₁ 0
        · exact ⟨e₂, trivial, hlt (by simp [hv])⟩
        · exact ⟨!e₂, trivial, hlt (by cases e₂ <;> simp [hv])⟩
      · by_cases hv : e₂ = v₂
        · obtain ⟨v₁, hv₁⟩ := (hψ'.2 e₁).1
          exact ⟨v₁, trivial, hlt (by simp [hv, hv₁])⟩
        · obtain ⟨v₁, hv₁⟩ := (hψ'.2 e₁).2
          exact ⟨v₁, trivial, hlt (by simp [hv, hv₁])⟩
    have hθsig' : θ.sigSet ⊆ {0} := by simpa [ψ, p] using hθsig
    have hM₁θ : M₁.Satisfies true b θ :=
      (Formula.satisfies_imp Set.univ M₁.interp true b φ θ).mp (hφθ M₁ true b) (hM₁φ true b)
    exact (hbis.satisfies_iff hθsig').mpr hM₁θ
  · have hχsub : χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet := by
      intro x ⟨hxχ, hxφ⟩
      rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) x with
          rfl | rfl | rfl | rfl
      · simp [ψ, p]
      · simp [χ, negChi, sameOn, disagree, c₁, c₂, c₃, p, r₁, r₂] at hxχ
      · simp [φ, constQ, sameOn, ψ, p, q] at hxφ
      · simp [φ, constQ, sameOn, ψ, p, q] at hxφ
    have hφχ : (φ.imp χ).ValidS5 := by
      intro M w d
      rw [S5Structure.satisfies_iff, Formula.satisfies_imp, Formula.satisfies_and,
        Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_neg]
      rintro ⟨⟨hconstQ, hsameQ, hsameNQ⟩, _⟩ hneg
      simp only [constQ, Formula.satisfies_box, Formula.satisfies_or, Formula.satisfies_all,
        Set.mem_univ, true_implies] at hconstQ
      simp only [negChi, Formula.satisfies_and, Formula.satisfies_dia, Formula.satisfies_all,
        Set.mem_univ, true_and] at hneg
      rcases hneg with ⟨⟨⟨w₁, hc₁⟩, ⟨w₂, hc₂⟩, ⟨w₃, hc₃⟩⟩, ⟨hs₁, hs₂, hs₃⟩, ⟨hd₁₂, hd₂₃, hd₁₃⟩⟩
      have hcontra : ∀ {u v : M.W} {a b : Formula (Fin 4)},
          (sameOn a p).Satisfies Set.univ M.interp w d →
          (sameOn b p).Satisfies Set.univ M.interp w d →
          (∀ x, a.Satisfies Set.univ M.interp u x) →
          (∀ x, b.Satisfies Set.univ M.interp v x) →
          (disagree a b p).Satisfies Set.univ M.interp w d →
          (((∀ x, q.Satisfies Set.univ M.interp u x) ∧
              (∀ x, q.Satisfies Set.univ M.interp v x)) ∨
            ((∀ x, q.neg.Satisfies Set.univ M.interp u x) ∧
              (∀ x, q.neg.Satisfies Set.univ M.interp v x))) → False := by
        intro u v a b hsa hsb hu hv hdab hq
        obtain ⟨x, hx⟩ := exists_disagree_of_sameOn hsa hsb hu hv hdab
        rcases hq with ⟨hqu, hqv⟩ | ⟨hqu, hqv⟩
        · exact hx (sameOn_world_eq hsameQ (hqu x) (hqv x))
        · exact hx (sameOn_world_eq hsameNQ (hqu x) (hqv x))
      rcases hconstQ w₁ with hq₁ | hq₁ <;> rcases hconstQ w₂ with hq₂ | hq₂ <;>
        rcases hconstQ w₃ with hq₃ | hq₃ <;> first
        | exact hcontra hs₁ hs₂ hc₁ hc₂ hd₁₂ (Or.inl ⟨hq₁, hq₂⟩)
        | exact hcontra hs₁ hs₂ hc₁ hc₂ hd₁₂ (Or.inr ⟨hq₁, hq₂⟩)
        | exact hcontra hs₁ hs₃ hc₁ hc₃ hd₁₃ (Or.inl ⟨hq₁, hq₃⟩)
        | exact hcontra hs₁ hs₃ hc₁ hc₃ hd₁₃ (Or.inr ⟨hq₁, hq₃⟩)
        | exact hcontra hs₂ hs₃ hc₂ hc₃ hd₂₃ (Or.inl ⟨hq₂, hq₃⟩)
        | exact hcontra hs₂ hs₃ hc₂ hc₃ hd₂₃ (Or.inr ⟨hq₂, hq₃⟩)
    have hψχ := hstrong.2 χ hχsub hφχ
    let M₂ : S5Structure.{0, 0, 0} (Fin 4) :=
      { W := Fin 3, D := Fin 3, nonemptyW := ⟨0⟩, nonemptyD := ⟨0⟩,
        interp := fun w i ↦
          if i = 0 then {d | d ≠ w}
          else if i = 2 then if w = 0 ∨ w = 2 then Set.univ else ∅
          else if i = 3 then if w = 1 ∨ w = 2 then Set.univ else ∅ else ∅ }
    have hsucc : ∀ a : Fin 3, a + 1 ≠ a := by decide
    have hM₂ψ : M₂.Satisfies 0 0 ψ := by
      simp only [ψ, S5Structure.satisfies_iff, Formula.satisfies_and, Formula.satisfies_box,
        Formula.satisfies_ex, Formula.satisfies_all, Formula.satisfies_dia,
        Formula.satisfies_neg, Formula.satisfies_atom, p]
      exact ⟨fun w' _ ↦ ⟨⟨w' + 1, by simp [M₂, hsucc w']⟩, ⟨w', by simp [M₂]⟩⟩,
        fun d' ↦ ⟨⟨d' + 1, trivial, by simp [M₂, (hsucc d').symm]⟩, ⟨d', trivial, by simp [M₂]⟩⟩⟩
    have hfin3 : ∀ w' : Fin 3, w' = 0 ∨ w' = 1 ∨ w' = 2 := by decide
    have hc1_iff : ∀ w' x, c₁.Satisfies Set.univ M₂.interp w' x ↔ w' = 0 := fun w' x ↦ by
      rcases hfin3 w' with rfl | rfl | rfl <;> simp [c₁, r₁, r₂, M₂]
    have hc2_iff : ∀ w' x, c₂.Satisfies Set.univ M₂.interp w' x ↔ w' = 1 := fun w' x ↦ by
      rcases hfin3 w' with rfl | rfl | rfl <;> simp [c₂, r₁, r₂, M₂]
    have hc3_iff : ∀ w' x, c₃.Satisfies Set.univ M₂.interp w' x ↔ w' = 2 := fun w' x ↦ by
      rcases hfin3 w' with rfl | rfl | rfl <;> simp [c₃, r₁, r₂, M₂]
    have hsame_pt : ∀ {c : Formula (Fin 4)} {w₀ : Fin 3},
        (∀ w' x, c.Satisfies Set.univ M₂.interp w' x ↔ w' = w₀) →
        (sameOn c p).Satisfies Set.univ M₂.interp 0 0 := by
      intro c w₀ hc
      rw [satisfies_sameOn_iff]
      refine fun x ↦ ⟨fun ⟨w', h1, hp⟩ w'' h2 ↦ ?_, fun ⟨w', h1, hp⟩ w'' h2 ↦ ?_⟩ <;>
        · rw [hc] at h1 h2; subst h1 h2; exact hp
    have hM₂neg : M₂.Satisfies 0 0 negChi := by
      rw [S5Structure.satisfies_iff]
      simp only [negChi, disagree, Formula.satisfies_and, Formula.satisfies_dia,
        Formula.satisfies_all, Formula.satisfies_ex, Formula.satisfies_or, Set.mem_univ, true_and]
      refine ⟨⟨⟨0, fun x ↦ (hc1_iff 0 x).mpr rfl⟩,
          ⟨1, fun x ↦ (hc2_iff 1 x).mpr rfl⟩, ⟨2, fun x ↦ (hc3_iff 2 x).mpr rfl⟩⟩,
        ⟨hsame_pt hc1_iff, hsame_pt hc2_iff, hsame_pt hc3_iff⟩,
        ⟨⟨0, Or.inr ⟨⟨0, (hc1_iff 0 0).mpr rfl, by simp [p, M₂]⟩,
            ⟨1, (hc2_iff 1 0).mpr rfl, by simp [p, M₂]⟩⟩⟩,
         ⟨1, Or.inr ⟨⟨1, (hc2_iff 1 1).mpr rfl, by simp [p, M₂]⟩,
            ⟨2, (hc3_iff 2 1).mpr rfl, by simp [p, M₂]⟩⟩⟩,
         ⟨0, Or.inr ⟨⟨0, (hc1_iff 0 0).mpr rfl, by simp [p, M₂]⟩,
            ⟨2, (hc3_iff 2 0).mpr rfl, by simp [p, M₂]⟩⟩⟩⟩⟩
    exact ((Formula.satisfies_imp Set.univ M₂.interp 0 0 ψ χ).mp (hψχ M₂ 0 0) hM₂ψ) hM₂neg

end Witnesses

end FirstOrderModal
