module

public import PaperLib.Logic.Bisimulation.Weak

/-!
# Expansion, Weak Traces, Divergence, and Bisimulation Up-To Weak Bisimilarity

This module extends the weak bisimulation library (`PaperLib.Logic.Bisimulation.Weak`) on
arbitrary $A$-labelled transition systems `T : A → SetRel X X` with silent action `τ : A`,
working strictly under standard Lean axioms:

- **Strict weak transitions (`SetRel.strictWeakStep`)**:
  $x \xRightarrow{\alpha}_{\mathrm{strict}} y$ requiring at least one $\alpha$-transition
  sandwiched between silent $\tau^*$-paths, coinciding with `SetRel.weakStep` on visible actions
  $\alpha \ne \tau$ and separating non-empty silent paths from reflexive stays when $\alpha = \tau$.
- **Weak traces and trace equivalence (`SetRel.HasWeakTrace`, `SetRel.WeakTraceEquiv`)**:
  reachability along word-saturated transitions `SetRel.weakWordStep` and equivalence on visible
  action words, implied by weak bisimilarity (`SetRel.WeakBisim.weakTraceEquiv`).
- **Bisimulation up-to weak bisimilarity (`SetRel.IsWeakBisimUpTo`)**: Milner's soundness theorem
  (`SetRel.IsWeakBisimUpTo.subset_weakBisimRel`) for symmetric relations whose strict weak
  challenges are matched up to $\approx \circ R \circ \approx$, together with a 3-state
  counterexample (`SetRel.exists_strongChallenge_upTo_not_weakBisim`) showing that restricting
  challenges to single steps is unsound for $\tau$.
- **Divergence and divergence-respecting weak bisimilarity (`SetRel.Diverges`,
  `SetRel.IsDivWeakBisimulation`, `SetRel.DivWeakBisim`)**: existence of infinite silent
  computations, greatest-relation characterization (`SetRel.isGreatest_isDivWeakBisimulation`),
  equivalence-relation properties, and separation from weak bisimilarity.
- **Expansion preorder (`SetRel.tauSteps`, `SetRel.IsExpansion`, `SetRel.Expands`,
  `SetRel.Contracts`)**: Sangiorgi–Walker's asymmetric efficiency preorder where `Expands T τ x y`
  ($x \lesssim y$) means $y$ simulates $x$ with at least as many silent transitions, proving
  reflexivity, transitivity via relation composition (`SetRel.IsExpansion.comp`), greatest-relation
  characterization, inclusions `StrongBisim → Expands → WeakBisim`, bounded $\tau$-step simulation
  (`SetRel.Expands.tauSteps_le`), divergence preservation (`SetRel.Expands.diverges`), and strict
  inclusion inside weak bisimilarity (`SetRel.exists_nontrivial_weakBisim_not_expands`).

## Main declarations

- `SetRel.strictWeakStep`, `SetRel.strictWeakStep_subset_weakStep`,
  `SetRel.strictWeakStep_eq_weakStep_of_ne`, `SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau`.
- `SetRel.HasWeakTrace`, `SetRel.WeakTraceEquiv`, `SetRel.WeakBisim.weakTraceEquiv`.
- `SetRel.IsWeakBisimUpTo`, `SetRel.IsWeakBisimUpTo.subset_weakBisimRel`,
  `SetRel.exists_strongChallenge_upTo_not_weakBisim`.
- `SetRel.Diverges`, `SetRel.IsDivWeakBisimulation`, `SetRel.DivWeakBisim`,
  `SetRel.divWeakBisimRel`, `SetRel.isGreatest_isDivWeakBisimulation`,
  `SetRel.exists_nontrivial_weakBisim_not_divWeakBisim`.
- `SetRel.tauSteps`, `SetRel.mem_tauStar_iff_exists_tauSteps`, `SetRel.IsExpansion`,
  `SetRel.Expands`, `SetRel.expandsRel`, `SetRel.Contracts`, `SetRel.IsExpansion.comp`,
  `SetRel.isGreatest_isExpansion`, `SetRel.StrongBisim.expands`, `SetRel.Expands.weakBisim`,
  `SetRel.Expands.tauSteps_le`, `SetRel.Expands.diverges`,
  `SetRel.exists_nontrivial_weakBisim_not_expands`.

## Formalization Notes

None.
-/

public section

section ExpansionAndWeakTheory

universe u v

namespace SetRel

variable {X : Type u} {A : Type v}

/-! ### 1. Strict weak transitions -/

/-- Strict single-action weak transition `SetRel.strictWeakStep T τ α`:
$x \Longrightarrow x_1 \xrightarrow{\alpha} x_2 \Longrightarrow y$ requiring an explicit
`T α` step even when $\alpha = \tau$. -/
def strictWeakStep (T : A → SetRel X X) (τ α : A) : SetRel X X :=
  {p | ∃ x₁ x₂ : X,
    (p.1, x₁) ∈ tauStar T τ ∧ (x₁, x₂) ∈ T α ∧ (x₂, p.2) ∈ tauStar T τ}

/-- Definitional expansion of `SetRel.strictWeakStep`. -/
lemma strictWeakStep_def (T : A → SetRel X X) (τ α : A) :
    strictWeakStep T τ α =
      {p | ∃ x₁ x₂ : X,
        (p.1, x₁) ∈ tauStar T τ ∧ (x₁, x₂) ∈ T α ∧ (x₂, p.2) ∈ tauStar T τ} := by rfl

/-- Membership characterization of `SetRel.strictWeakStep`. -/
@[simp, grind =]
theorem mem_strictWeakStep_iff {T : A → SetRel X X} {τ α : A} {x y : X} :
    (x, y) ∈ strictWeakStep T τ α ↔
      ∃ x₁ x₂ : X, (x, x₁) ∈ tauStar T τ ∧ (x₁, x₂) ∈ T α ∧ (x₂, y) ∈ tauStar T τ :=
  Iff.rfl

/-- Every strict weak transition is a weak transition. -/
theorem strictWeakStep_subset_weakStep (T : A → SetRel X X) (τ α : A) :
    strictWeakStep T τ α ⊆ weakStep T τ α := by
  rintro ⟨x, y⟩ ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩
  exact ⟨x₁, x₂, hx₁, mem_optStep_of_step τ hx₁₂, hx₂⟩

/-- On visible actions $\alpha \ne \tau$, strict weak transitions coincide with weak
transitions. -/
theorem strictWeakStep_eq_weakStep_of_ne (T : A → SetRel X X) {τ α : A} (h : α ≠ τ) :
    strictWeakStep T τ α = weakStep T τ α := by
  ext ⟨x, y⟩
  rw [mem_strictWeakStep_iff, mem_weakStep_of_ne h]

/-- Every direct `T α` transition is a strict weak transition. -/
theorem mem_strictWeakStep_of_step {T : A → SetRel X X} (τ : A) {α : A} {x y : X}
    (h : (x, y) ∈ T α) : (x, y) ∈ strictWeakStep T τ α :=
  ⟨x, y, tauStar_refl T τ x, h, tauStar_refl T τ y⟩

/-- Strict weak transitions are absorbed by flanking `tauStar` paths. -/
theorem tauStar_strictWeakStep_tauStar {T : A → SetRel X X} {τ α : A} {x x₁ x₂ y : X}
    (hx : (x, x₁) ∈ tauStar T τ) (hstep : (x₁, x₂) ∈ strictWeakStep T τ α)
    (hy : (x₂, y) ∈ tauStar T τ) : (x, y) ∈ strictWeakStep T τ α := by
  obtain ⟨z₁, z₂, hz₁, hz₁₂, hz₂⟩ := mem_strictWeakStep_iff.mp hstep
  exact ⟨z₁, z₂, tauStar_trans hx hz₁, hz₁₂, tauStar_trans hz₂ hy⟩

/-- Every strict silent weak transition is a `tauStar` path. -/
theorem mem_strictWeakStep_tau_imp_tauStar {T : A → SetRel X X} {τ : A} {x y : X}
    (h : (x, y) ∈ strictWeakStep T τ τ) : (x, y) ∈ tauStar T τ :=
  mem_weakStep_tau_iff.mp (strictWeakStep_subset_weakStep T τ τ h)

/-- A weak transition is either a strict weak transition or a zero-step silent stay. -/
theorem mem_weakStep_iff_strictWeakStep_or_eq_tau {T : A → SetRel X X} {τ α : A} {x y : X} :
    (x, y) ∈ weakStep T τ α ↔ (x, y) ∈ strictWeakStep T τ α ∨ (α = τ ∧ x = y) := by
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩
    rcases mem_optStep_iff.mp hx₁₂ with hstep | ⟨hα, rfl⟩
    · exact Or.inl ⟨x₁, x₂, hx₁, hstep, hx₂⟩
    · subst α
      have hxy : (x, y) ∈ tauStar T τ := tauStar_trans hx₁ hx₂
      rw [mem_tauStar_iff] at hxy
      rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨z, hxz, hzy⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨x, z, tauStar_refl T τ x, hxz, mem_tauStar_iff.mpr hzy⟩
  · rintro (h | ⟨hα, rfl⟩)
    · exact strictWeakStep_subset_weakStep T τ α h
    · subst α
      exact mem_weakStep_tau_iff.mpr (tauStar_refl T τ x)

/-! ### 2. Weak traces and trace equivalence -/

/-- State `x` exhibits the weak trace `w` if some state `y` is reachable via
`SetRel.weakWordStep T τ w`. -/
def HasWeakTrace (T : A → SetRel X X) (τ : A) (x : X) (w : List A) : Prop :=
  ∃ y : X, (x, y) ∈ weakWordStep T τ w

/-- Definitional expansion of `SetRel.HasWeakTrace`. -/
lemma hasWeakTrace_def (T : A → SetRel X X) (τ : A) (x : X) (w : List A) :
    HasWeakTrace T τ x w = (∃ y : X, (x, y) ∈ weakWordStep T τ w) := by rfl

/-- Unfolding characterization of `SetRel.HasWeakTrace`. -/
@[simp, grind =]
theorem hasWeakTrace_iff {T : A → SetRel X X} {τ : A} {x : X} {w : List A} :
    HasWeakTrace T τ x w ↔ ∃ y : X, (x, y) ∈ weakWordStep T τ w := Iff.rfl

/-- Every state exhibits the empty weak trace. -/
theorem hasWeakTrace_nil (T : A → SetRel X X) (τ : A) (x : X) : HasWeakTrace T τ x [] :=
  ⟨x, tauStar_refl T τ x⟩

/-- Two states `x` and `y` are weakly trace equivalent if they exhibit the same visible weak
traces. -/
def WeakTraceEquiv (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∀ w : List A, (∀ a ∈ w, a ≠ τ) → (HasWeakTrace T τ x w ↔ HasWeakTrace T τ y w)

/-- Definitional expansion of `SetRel.WeakTraceEquiv`. -/
lemma weakTraceEquiv_def (T : A → SetRel X X) (τ : A) (x y : X) :
    WeakTraceEquiv T τ x y =
      (∀ w : List A, (∀ a ∈ w, a ≠ τ) → (HasWeakTrace T τ x w ↔ HasWeakTrace T τ y w)) := by rfl

/-- Unfolding characterization of `SetRel.WeakTraceEquiv`. -/
@[simp, grind =]
theorem weakTraceEquiv_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakTraceEquiv T τ x y ↔
      ∀ w : List A, (∀ a ∈ w, a ≠ τ) → (HasWeakTrace T τ x w ↔ HasWeakTrace T τ y w) :=
  Iff.rfl

/-- Reflexivity of `SetRel.WeakTraceEquiv`. -/
@[refl]
theorem WeakTraceEquiv.refl (T : A → SetRel X X) (τ : A) (x : X) : WeakTraceEquiv T τ x x :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `SetRel.WeakTraceEquiv`. -/
@[symm]
theorem WeakTraceEquiv.symm {T : A → SetRel X X} {τ : A} {x y : X}
    (h : WeakTraceEquiv T τ x y) : WeakTraceEquiv T τ y x :=
  fun w hw ↦ (h w hw).symm

/-- Transitivity of `SetRel.WeakTraceEquiv`. -/
@[trans]
theorem WeakTraceEquiv.trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : WeakTraceEquiv T τ x y) (hyz : WeakTraceEquiv T τ y z) :
    WeakTraceEquiv T τ x z :=
  fun w hw ↦ (hxy w hw).trans (hyz w hw)

/-- Weak trace equivalence is an equivalence relation. -/
theorem equivalence_weakTraceEquiv (T : A → SetRel X X) (τ : A) :
    Equivalence (WeakTraceEquiv T τ) :=
  ⟨WeakTraceEquiv.refl T τ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Weak bisimilarity implies weak trace equivalence. -/
theorem WeakBisim.weakTraceEquiv {T : A → SetRel X X} {τ : A} {x y : X}
    (h : WeakBisim T τ x y) : WeakTraceEquiv T τ x y := by
  have hs : StrongBisim (weakWordStep T τ) x y :=
    weakBisim_iff_strongBisim_weakWordStep.mp h
  intro w _
  constructor
  · rintro ⟨x', hx'⟩
    obtain ⟨y', hy', _⟩ := hs.step hx'
    exact ⟨y', hy'⟩
  · rintro ⟨y', hy'⟩
    obtain ⟨x', hx', _⟩ := hs.symm.step hy'
    exact ⟨x', hx'⟩

/-! ### 3. Bisimulation up-to weak bisimilarity -/

/-- A symmetric relation `R` is a *weak bisimulation up-to weak bisimilarity* (Milner) if every
strict weak transition $(x, x') \in \mathrm{strictWeakStep}\ T\ \tau\ \alpha$ from $(x, y) \in R$
is matched by a weak transition $(y, y') \in \mathrm{weakStep}\ T\ \tau\ \alpha$ with
$(x', y') \in \approx \circ R \circ \approx$. -/
def IsWeakBisimUpTo (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ strictWeakStep T τ α →
      ∃ y' : X, (y, y') ∈ weakStep T τ α ∧
        (x', y') ∈ (weakBisimRel T τ).comp (R.comp (weakBisimRel T τ))

/-- Definitional expansion of `SetRel.IsWeakBisimUpTo`. -/
lemma isWeakBisimUpTo_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsWeakBisimUpTo T τ R =
      (R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ strictWeakStep T τ α →
          ∃ y' : X, (y, y') ∈ weakStep T τ α ∧
            (x', y') ∈ (weakBisimRel T τ).comp (R.comp (weakBisimRel T τ))) := by rfl

/-- Unfolding characterization of `SetRel.IsWeakBisimUpTo`. -/
@[simp, grind =]
theorem isWeakBisimUpTo_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakBisimUpTo T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ strictWeakStep T τ α →
          ∃ y' : X, (y, y') ∈ weakStep T τ α ∧
            (x', y') ∈ (weakBisimRel T τ).comp (R.comp (weakBisimRel T τ)) := Iff.rfl

/-- Symmetry extracted from `SetRel.IsWeakBisimUpTo`. -/
lemma IsWeakBisimUpTo.isSymm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimUpTo T τ R) : R.IsSymm := hR.1

/-- Flipping a pair in a bisimulation up-to weak bisimilarity. -/
lemma IsWeakBisimUpTo.symm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimUpTo T τ R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hxy

/-- Forward transfer step of a bisimulation up-to weak bisimilarity. -/
lemma IsWeakBisimUpTo.step {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimUpTo T τ R) {x y : X} (hxy : (x, y) ∈ R) {α : A} {x' : X}
    (hx : (x, x') ∈ strictWeakStep T τ α) :
    ∃ y' : X, (y, y') ∈ weakStep T τ α ∧
      (x', y') ∈ (weakBisimRel T τ).comp (R.comp (weakBisimRel T τ)) :=
  hR.2 x y hxy α x' hx

/-- The closure `≈ ○ R ○ ≈` of a weak bisimulation up-to weak bisimilarity is a weak
bisimulation. -/
theorem IsWeakBisimUpTo.isWeakBisimulation_comp {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimUpTo T τ R) :
    IsWeakBisimulation T τ ((weakBisimRel T τ).comp (R.comp (weakBisimRel T τ))) := by
  have hwb := isWeakBisimulation_weakBisimRel T τ
  have hwbS := isWeakBisimulation_iff_isStrongBisimulation_weakStep.mp hwb
  refine ⟨⟨?_⟩, ?_⟩
  · rintro x y ⟨u, hxu, v, huv, hvy⟩
    exact ⟨v, hvy.symm, u, hR.symm huv, hxu.symm⟩
  · rintro x y ⟨u, hxu, v, huv, hvy⟩ α x' hx
    obtain ⟨u', hu', hx'u'⟩ := hwb.step hxu hx
    rcases mem_weakStep_iff_strictWeakStep_or_eq_tau.mp hu' with hstrict | ⟨hα, rfl⟩
    · obtain ⟨v', hv', w₁, hu'w₁, w₂, hw₁₂, hw₂v'⟩ := hR.step huv hstrict
      obtain ⟨y', hy', hv'y'⟩ := hwbS.step hvy hv'
      exact ⟨y', hy', w₁, hx'u'.trans hu'w₁, w₂, hw₁₂, hw₂v'.trans hv'y'⟩
    · subst α
      exact ⟨y, mem_weakStep_tau_iff.mpr (tauStar_refl T τ y), u, hx'u', v, huv, hvy⟩

/-- Soundness of Milner's up-to weak bisimilarity technique: every weak bisimulation up-to weak
bisimilarity is contained in `SetRel.weakBisimRel T τ`. -/
theorem IsWeakBisimUpTo.subset_weakBisimRel {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimUpTo T τ R) : R ⊆ weakBisimRel T τ := by
  intro ⟨x, y⟩ hxy
  refine (isGreatest_isWeakBisimulation T τ).2 hR.isWeakBisimulation_comp ?_
  exact ⟨x, WeakBisim.refl T τ x, y, hxy, WeakBisim.refl T τ y⟩

/-- Pointwise soundness of `SetRel.IsWeakBisimUpTo`. -/
theorem IsWeakBisimUpTo.weakBisim {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimUpTo T τ R) {x y : X} (hxy : (x, y) ∈ R) : WeakBisim T τ x y :=
  hR.subset_weakBisimRel hxy

/-- Every weak bisimulation is a weak bisimulation up-to weak bisimilarity. -/
theorem IsWeakBisimulation.isWeakBisimUpTo {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) : IsWeakBisimUpTo T τ R := by
  have hS := isWeakBisimulation_iff_isStrongBisimulation_weakStep.mp hR
  refine ⟨hR.1, fun x y hxy α x' hx ↦ ?_⟩
  obtain ⟨y', hy', hmem⟩ := hS.step hxy (strictWeakStep_subset_weakStep T τ α hx)
  exact ⟨y', hy', x', WeakBisim.refl T τ x', y', hmem, WeakBisim.refl T τ y'⟩

/-- Counterexample on `Fin 3` (`Option Unit` actions) demonstrating why single-step challenges
`(x, x') ∈ T α` are unsound for bisimulation up-to weak bisimilarity: with `0 -τ→ 1 -a→ 2`,
the relation `R = {(0, 2), (2, 0)}` satisfies the single-step up-to-`≈` condition (since `1 ≈ 0`),
yet `¬ WeakBisim T τ 0 2`. -/
theorem exists_strongChallenge_upTo_not_weakBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X)
      (R : SetRel X X) (x y : X),
      R.IsSymm ∧
      (∀ u v, (u, v) ∈ R → ∀ α u', (u, u') ∈ T α →
        ∃ v', (v, v') ∈ weakStep T τ α ∧
          (u', v') ∈ (weakBisimRel T τ).comp (R.comp (weakBisimRel T τ))) ∧
      (x, y) ∈ R ∧ ¬ WeakBisim T τ x y := by
  let τ : Option Unit := none
  let a : Option Unit := some ()
  let T : Option Unit → SetRel (Fin 3) (Fin 3) := fun α ↦ match α with
    | none => {(0, 1)}
    | some () => {(1, 2)}
  let R : SetRel (Fin 3) (Fin 3) := {(0, 2), (2, 0)}
  have h10 : WeakBisim T τ 1 0 := by
    let B : SetRel (Fin 3) (Fin 3) := SetRel.id ∪ {(0, 1), (1, 0)}
    refine ⟨B, ⟨⟨?_⟩, ?_⟩, Or.inr (Or.inr rfl)⟩
    · rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) α u' hu
      · exact ⟨u', mem_weakStep_of_step τ hu, Or.inl rfl⟩
      · cases α with
        | none =>
          have hu' : u' = 1 := by simpa [T] using hu
          subst hu'
          exact ⟨1, mem_weakStep_tau_iff.mpr (tauStar_refl T τ 1), Or.inl rfl⟩
        | some u =>
          cases u
          simp [T] at hu
      · cases α with
        | none => simp [T] at hu
        | some u =>
          cases u
          have hu' : u' = 2 := by simpa [T] using hu
          subst hu'
          exact ⟨2,
            ⟨1, 2, tauStar_single (by simp [T, τ]), mem_optStep_of_step τ (by simp [T]),
              tauStar_refl T τ 2⟩,
            Or.inl rfl⟩
  refine ⟨Fin 3, inferInstance, Option Unit, τ, T, R, 0, 2, ⟨?_⟩, ?_, Or.inl rfl, ?_⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) α u' hu
    · cases α with
      | none =>
        have hu' : u' = 1 := by simpa [T] using hu
        subst hu'
        exact ⟨2, mem_weakStep_tau_iff.mpr (tauStar_refl T τ 2),
          0, h10, 2, Or.inl rfl, WeakBisim.refl T τ 2⟩
      | some u =>
        cases u
        simp [T] at hu
    · cases α with
      | none => simp [T] at hu
      | some u =>
        cases u
        simp [T] at hu
  · intro hwb
    have htr := hwb.weakTraceEquiv [a] (by simp [a, τ])
    have h0 : HasWeakTrace T τ 0 [a] := by
      refine ⟨2, ?_⟩
      rw [weakWordStep_singleton]
      exact ⟨1, 2, tauStar_single (by simp [T, τ]), mem_optStep_of_step τ (by simp [T, a]),
        tauStar_refl T τ 2⟩
    obtain ⟨y', hy'⟩ := htr.mp h0
    rw [weakWordStep_singleton] at hy'
    obtain ⟨z₁, z₂, hz₁, hz₁₂, _⟩ := (mem_weakStep_of_ne (by decide : a ≠ τ)).mp hy'
    have hz1 : z₁ = 2 := by
      rw [mem_tauStar_iff] at hz₁
      cases hz₁ using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head h _ => simp [T, τ] at h
    subst hz1
    simp [T, a] at hz₁₂

/-! ### 4. Divergence and divergence-respecting weak bisimulation -/

/-- A state `x` *diverges* (`SetRel.Diverges T τ x`) if it admits an infinite sequence of silent
`τ`-transitions. -/
def Diverges (T : A → SetRel X X) (τ : A) (x : X) : Prop :=
  ∃ f : ℕ → X, f 0 = x ∧ ∀ n : ℕ, (f n, f (n + 1)) ∈ T τ

/-- Definitional expansion of `SetRel.Diverges`. -/
lemma diverges_def (T : A → SetRel X X) (τ : A) (x : X) :
    Diverges T τ x = (∃ f : ℕ → X, f 0 = x ∧ ∀ n : ℕ, (f n, f (n + 1)) ∈ T τ) := by rfl

/-- Unfolding characterization of `SetRel.Diverges`. -/
@[simp, grind =]
theorem diverges_iff {T : A → SetRel X X} {τ : A} {x : X} :
    Diverges T τ x ↔ ∃ f : ℕ → X, f 0 = x ∧ ∀ n : ℕ, (f n, f (n + 1)) ∈ T τ := Iff.rfl

/-- Prepending a silent step preserves divergence. -/
theorem Diverges.of_tauStep {T : A → SetRel X X} {τ : A} {x y : X}
    (hxy : (x, y) ∈ T τ) (hy : Diverges T τ y) : Diverges T τ x := by
  obtain ⟨f, hf0, hstep⟩ := hy
  refine ⟨fun n ↦ match n with | 0 => x | k + 1 => f k, rfl, fun n ↦ ?_⟩
  cases n with
  | zero => simpa [hf0] using hxy
  | succ k => exact hstep k

/-- Prepending any finite `tauStar` path preserves divergence. -/
theorem Diverges.of_tauStar {T : A → SetRel X X} {τ : A} {x y : X}
    (hxy : (x, y) ∈ tauStar T τ) (hy : Diverges T τ y) : Diverges T τ x := by
  rw [mem_tauStar_iff] at hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head hstep _ ih => exact Diverges.of_tauStep hstep ih

/-- A silent self-loop witnesses divergence. -/
theorem Diverges.of_tauLoop {T : A → SetRel X X} {τ : A} {x : X}
    (h : (x, x) ∈ T τ) : Diverges T τ x :=
  ⟨fun _ ↦ x, rfl, fun _ ↦ h⟩

/-- A *divergence-respecting weak bisimulation* is a weak bisimulation whose related states agree
on divergence. -/
def IsDivWeakBisimulation (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  IsWeakBisimulation T τ R ∧ ∀ (x y : X), (x, y) ∈ R → (Diverges T τ x ↔ Diverges T τ y)

/-- Definitional expansion of `SetRel.IsDivWeakBisimulation`. -/
lemma isDivWeakBisimulation_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsDivWeakBisimulation T τ R =
      (IsWeakBisimulation T τ R ∧
        ∀ (x y : X), (x, y) ∈ R → (Diverges T τ x ↔ Diverges T τ y)) := by rfl

/-- Unfolding characterization of `SetRel.IsDivWeakBisimulation`. -/
@[simp, grind =]
theorem isDivWeakBisimulation_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsDivWeakBisimulation T τ R ↔
      IsWeakBisimulation T τ R ∧
        ∀ (x y : X), (x, y) ∈ R → (Diverges T τ x ↔ Diverges T τ y) := Iff.rfl

/-- Underlying weak bisimulation of a divergence-respecting weak bisimulation. -/
lemma IsDivWeakBisimulation.isWeakBisimulation {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsDivWeakBisimulation T τ R) : IsWeakBisimulation T τ R := hR.1

/-- Symmetry of pairs in a divergence-respecting weak bisimulation. -/
lemma IsDivWeakBisimulation.symm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsDivWeakBisimulation T τ R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  hR.1.symm hxy

/-- Divergence agreement along a divergence-respecting weak bisimulation. -/
lemma IsDivWeakBisimulation.diverges_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsDivWeakBisimulation T τ R) {x y : X} (hxy : (x, y) ∈ R) :
    Diverges T τ x ↔ Diverges T τ y :=
  hR.2 x y hxy

/-- The identity relation is a divergence-respecting weak bisimulation. -/
theorem isDivWeakBisimulation_id (T : A → SetRel X X) (τ : A) :
    IsDivWeakBisimulation T τ SetRel.id := by
  refine ⟨isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mpr
    (isStrongBisimulation_id (weakWordStep T τ)), ?_⟩
  rintro x _ rfl
  exact Iff.rfl

/-- Binary union of divergence-respecting weak bisimulations is a divergence-respecting weak
bisimulation. -/
theorem IsDivWeakBisimulation.union {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : IsDivWeakBisimulation T τ R₁) (h₂ : IsDivWeakBisimulation T τ R₂) :
    IsDivWeakBisimulation T τ (R₁ ∪ R₂) := by
  refine ⟨isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mpr
    ((isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mp h₁.1).union
      (isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mp h₂.1)), ?_⟩
  rintro x y (h | h)
  · exact h₁.diverges_iff h
  · exact h₂.diverges_iff h

/-- Arbitrary union of divergence-respecting weak bisimulations is a divergence-respecting weak
bisimulation. -/
theorem isDivWeakBisimulation_sUnion {T : A → SetRel X X} {τ : A} {ℛ : Set (SetRel X X)}
    (hℛ : ∀ R ∈ ℛ, IsDivWeakBisimulation T τ R) :
    IsDivWeakBisimulation T τ (⋃₀ ℛ) := by
  refine ⟨isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mpr
    (isStrongBisimulation_sUnion fun R hR ↦
      isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mp (hℛ R hR).1), ?_⟩
  rintro x y ⟨R, hR, hxy⟩
  exact (hℛ R hR).diverges_iff hxy

/-- Symmetrized composition of divergence-respecting weak bisimulations is a
divergence-respecting weak bisimulation. -/
theorem IsDivWeakBisimulation.comp_union_swap {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : IsDivWeakBisimulation T τ R₁) (h₂ : IsDivWeakBisimulation T τ R₂) :
    IsDivWeakBisimulation T τ ((R₁ ○ R₂) ∪ (R₂ ○ R₁)) := by
  refine ⟨isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mpr
    ((isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mp h₁.1).comp_union_swap
      (isWeakBisimulation_iff_isStrongBisimulation_weakWordStep.mp h₂.1)), ?_⟩
  rintro x z (⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩)
  · exact (h₁.diverges_iff hxy).trans (h₂.diverges_iff hyz)
  · exact (h₂.diverges_iff hxy).trans (h₁.diverges_iff hyz)

/-- Two states are *divergence-respectingly weakly bisimilar* (`SetRel.DivWeakBisim T τ x y`) if
they belong to some divergence-respecting weak bisimulation. -/
def DivWeakBisim (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∃ R : SetRel X X, IsDivWeakBisimulation T τ R ∧ (x, y) ∈ R

/-- The divergence-respecting weak bisimilarity relation as a `SetRel X X`. -/
def divWeakBisimRel (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | DivWeakBisim T τ p.1 p.2}

/-- Definitional expansion of `SetRel.DivWeakBisim`. -/
lemma divWeakBisim_def (T : A → SetRel X X) (τ : A) (x y : X) :
    DivWeakBisim T τ x y = (∃ R : SetRel X X, IsDivWeakBisimulation T τ R ∧ (x, y) ∈ R) := by rfl

/-- Unfolding characterization of `SetRel.DivWeakBisim`. -/
@[simp, grind =]
theorem divWeakBisim_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    DivWeakBisim T τ x y ↔ ∃ R : SetRel X X, IsDivWeakBisimulation T τ R ∧ (x, y) ∈ R := Iff.rfl

/-- Definitional expansion of `SetRel.divWeakBisimRel`. -/
lemma divWeakBisimRel_def (T : A → SetRel X X) (τ : A) :
    divWeakBisimRel T τ = {p : X × X | DivWeakBisim T τ p.1 p.2} := by rfl

/-- Membership characterization of `SetRel.divWeakBisimRel`. -/
@[simp, grind =]
theorem mem_divWeakBisimRel_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ divWeakBisimRel T τ ↔ DivWeakBisim T τ x y := Iff.rfl

/-- Reflexivity of `SetRel.DivWeakBisim`. -/
@[refl]
theorem DivWeakBisim.refl (T : A → SetRel X X) (τ : A) (x : X) : DivWeakBisim T τ x x :=
  ⟨SetRel.id, isDivWeakBisimulation_id T τ, rfl⟩

/-- Symmetry of `SetRel.DivWeakBisim`. -/
@[symm]
theorem DivWeakBisim.symm {T : A → SetRel X X} {τ : A} {x y : X} (h : DivWeakBisim T τ x y) :
    DivWeakBisim T τ y x := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR, hR.symm hxy⟩

/-- Transitivity of `SetRel.DivWeakBisim`. -/
@[trans]
theorem DivWeakBisim.trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : DivWeakBisim T τ x y) (hyz : DivWeakBisim T τ y z) : DivWeakBisim T τ x z := by
  obtain ⟨R₁, hR₁, h₁⟩ := hxy
  obtain ⟨R₂, hR₂, h₂⟩ := hyz
  exact ⟨(R₁ ○ R₂) ∪ (R₂ ○ R₁), hR₁.comp_union_swap hR₂, Or.inl ⟨y, h₁, h₂⟩⟩

/-- Divergence-respecting weak bisimilarity is an equivalence relation. -/
theorem equivalence_divWeakBisim (T : A → SetRel X X) (τ : A) :
    Equivalence (DivWeakBisim T τ) :=
  ⟨DivWeakBisim.refl T τ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- `SetRel.divWeakBisimRel T τ` is itself a divergence-respecting weak bisimulation. -/
theorem isDivWeakBisimulation_divWeakBisimRel (T : A → SetRel X X) (τ : A) :
    IsDivWeakBisimulation T τ (divWeakBisimRel T τ) := by
  have heq : divWeakBisimRel T τ = ⋃₀ {R : SetRel X X | IsDivWeakBisimulation T τ R} := by
    ext ⟨x, y⟩
    simp
  rw [heq]
  exact isDivWeakBisimulation_sUnion fun _ hR ↦ hR

/-- Every divergence-respecting weak bisimulation is contained in `SetRel.divWeakBisimRel T τ`. -/
theorem IsDivWeakBisimulation.subset_divWeakBisimRel {T : A → SetRel X X} {τ : A}
    {R : SetRel X X} (hR : IsDivWeakBisimulation T τ R) : R ⊆ divWeakBisimRel T τ :=
  fun ⟨_, _⟩ hxy ↦ ⟨R, hR, hxy⟩

/-- `SetRel.divWeakBisimRel T τ` is the greatest divergence-respecting weak bisimulation. -/
theorem isGreatest_isDivWeakBisimulation (T : A → SetRel X X) (τ : A) :
    IsGreatest {R : SetRel X X | IsDivWeakBisimulation T τ R} (divWeakBisimRel T τ) :=
  ⟨isDivWeakBisimulation_divWeakBisimRel T τ, fun _ hR ↦ hR.subset_divWeakBisimRel⟩

/-- Divergence-respecting weak bisimilarity implies weak bisimilarity. -/
theorem DivWeakBisim.weakBisim {T : A → SetRel X X} {τ : A} {x y : X}
    (h : DivWeakBisim T τ x y) : WeakBisim T τ x y := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR.isWeakBisimulation, hxy⟩

/-- Divergence-respectingly weakly bisimilar states agree on divergence. -/
theorem DivWeakBisim.diverges_iff {T : A → SetRel X X} {τ : A} {x y : X}
    (h : DivWeakBisim T τ x y) : Diverges T τ x ↔ Diverges T τ y := by
  obtain ⟨R, hR, hxy⟩ := h
  exact hR.diverges_iff hxy

/-- Separation witness on `Fin 2`: a state with a silent self-loop `0 -τ→ 0` and a deadlocked
state `1` are weakly bisimilar but not divergence-respectingly weakly bisimilar. -/
theorem exists_nontrivial_weakBisim_not_divWeakBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      WeakBisim T τ x y ∧ ¬ DivWeakBisim T τ x y := by
  let T : Unit → SetRel (Fin 2) (Fin 2) := fun _ ↦ {(0, 0)}
  refine ⟨Fin 2, inferInstance, Unit, (), T, 0, 1, ?_, ?_⟩
  · refine ⟨Set.univ, ⟨⟨fun _ _ _ ↦ trivial⟩, fun x y _ _ x' _ ↦ ?_⟩, trivial⟩
    exact ⟨y, mem_weakStep_tau_iff.mpr (tauStar_refl T () y), trivial⟩
  · intro hd
    have h0 : Diverges T () 0 := Diverges.of_tauLoop (by simp [T])
    obtain ⟨f, hf0, hstep⟩ := hd.diverges_iff.mp h0
    have h01 := hstep 0
    rw [hf0] at h01
    simp [T] at h01

/-! ### 5. Exact silent step counts and the expansion preorder -/

/-- Exact $n$-step silent transition relation `SetRel.tauSteps T τ n`. -/
def tauSteps (T : A → SetRel X X) (τ : A) : ℕ → SetRel X X
  | 0 => SetRel.id
  | n + 1 => (T τ).comp (tauSteps T τ n)

/-- Zero silent steps coincide with the identity relation. -/
@[simp, grind =]
theorem tauSteps_zero (T : A → SetRel X X) (τ : A) :
    tauSteps T τ 0 = SetRel.id := by rfl

/-- Definitional equation for `SetRel.tauSteps` at `n + 1`. -/
lemma tauSteps_succ (T : A → SetRel X X) (τ : A) (n : ℕ) :
    tauSteps T τ (n + 1) = (T τ).comp (tauSteps T τ n) := by rfl

/-- Membership characterization of `SetRel.tauSteps` at `n + 1`. -/
@[simp, grind =]
theorem mem_tauSteps_succ_iff {T : A → SetRel X X} {τ : A} {n : ℕ} {x y : X} :
    (x, y) ∈ tauSteps T τ (n + 1) ↔ ∃ z : X, (x, z) ∈ T τ ∧ (z, y) ∈ tauSteps T τ n :=
  Iff.rfl

/-- Characterization of `SetRel.tauStar` as the union of all finite-length `SetRel.tauSteps`. -/
theorem mem_tauStar_iff_exists_tauSteps {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ tauStar T τ ↔ ∃ n : ℕ, (x, y) ∈ tauSteps T τ n := by
  constructor
  · intro h
    rw [mem_tauStar_iff] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hstep, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      rcases hn with rfl
      exact tauStar_refl T τ x
    | succ n ih =>
      obtain ⟨z, hxz, hzy⟩ := mem_tauSteps_succ_iff.mp hn
      exact tauStar_head hxz (ih hzy)

/-- A binary relation `R` is an *expansion* (Sangiorgi–Walker) if whenever $(x, y) \in R$:
1. every step $(x, x') \in T(\alpha)$ is matched by $(y, y') \in \mathrm{strictWeakStep}\ T\ \tau\
   \alpha$ with $(x', y') \in R$;
2. every step $(y, y') \in T(\alpha)$ is matched by $(x, x') \in \mathrm{optStep}\ T\ \tau\
   \alpha$ with $(x', y') \in R$. -/
def IsExpansion (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  ∀ (x y : X), (x, y) ∈ R →
    (∀ (α : A) (x' : X), (x, x') ∈ T α →
      ∃ y' : X, (y, y') ∈ strictWeakStep T τ α ∧ (x', y') ∈ R) ∧
    (∀ (α : A) (y' : X), (y, y') ∈ T α →
      ∃ x' : X, (x, x') ∈ optStep T τ α ∧ (x', y') ∈ R)

/-- Definitional expansion of `SetRel.IsExpansion`. -/
lemma isExpansion_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsExpansion T τ R =
      (∀ (x y : X), (x, y) ∈ R →
        (∀ (α : A) (x' : X), (x, x') ∈ T α →
          ∃ y' : X, (y, y') ∈ strictWeakStep T τ α ∧ (x', y') ∈ R) ∧
        (∀ (α : A) (y' : X), (y, y') ∈ T α →
          ∃ x' : X, (x, x') ∈ optStep T τ α ∧ (x', y') ∈ R)) := by rfl

/-- Unfolding characterization of `SetRel.IsExpansion`. -/
@[simp, grind =]
theorem isExpansion_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsExpansion T τ R ↔
      ∀ (x y : X), (x, y) ∈ R →
        (∀ (α : A) (x' : X), (x, x') ∈ T α →
          ∃ y' : X, (y, y') ∈ strictWeakStep T τ α ∧ (x', y') ∈ R) ∧
        (∀ (α : A) (y' : X), (y, y') ∈ T α →
          ∃ x' : X, (x, x') ∈ optStep T τ α ∧ (x', y') ∈ R) := Iff.rfl

/-- Left-to-right transfer step of an expansion. -/
lemma IsExpansion.step_left {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) {x y : X} (hxy : (x, y) ∈ R) {α : A} {x' : X}
    (hx : (x, x') ∈ T α) :
    ∃ y' : X, (y, y') ∈ strictWeakStep T τ α ∧ (x', y') ∈ R :=
  (hR x y hxy).1 α x' hx

/-- Right-to-left transfer step of an expansion. -/
lemma IsExpansion.step_right {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) {x y : X} (hxy : (x, y) ∈ R) {α : A} {y' : X}
    (hy : (y, y') ∈ T α) :
    ∃ x' : X, (x, x') ∈ optStep T τ α ∧ (x', y') ∈ R :=
  (hR x y hxy).2 α y' hy

/-- The identity relation is an expansion. -/
theorem isExpansion_id (T : A → SetRel X X) (τ : A) : IsExpansion T τ SetRel.id := by
  rintro x _ rfl
  exact ⟨fun _ x' hx ↦ ⟨x', mem_strictWeakStep_of_step τ hx, rfl⟩,
    fun _ y' hy ↦ ⟨y', mem_optStep_of_step τ hy, rfl⟩⟩

/-- Lifting `tauStar` transitions from the left of an expansion. -/
theorem IsExpansion.tauStar_left {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) {x y x' : X} (hxy : (x, y) ∈ R) (hx : (x, x') ∈ tauStar T τ) :
    ∃ y' : X, (y, y') ∈ tauStar T τ ∧ (x', y') ∈ R := by
  rw [mem_tauStar_iff] at hx
  induction hx using Relation.ReflTransGen.head_induction_on generalizing y with
  | refl => exact ⟨y, tauStar_refl T τ y, hxy⟩
  | head hstep _ ih =>
    obtain ⟨y₁, hy₁, hR₁⟩ := hR.step_left hxy hstep
    obtain ⟨y', hy', hR'⟩ := ih hR₁
    exact ⟨y', tauStar_trans (mem_strictWeakStep_tau_imp_tauStar hy₁) hy', hR'⟩

/-- Lifting `strictWeakStep` transitions from the left of an expansion. -/
theorem IsExpansion.strictWeakStep_left {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) {x y x' : X} {α : A} (hxy : (x, y) ∈ R)
    (hx : (x, x') ∈ strictWeakStep T τ α) :
    ∃ y' : X, (y, y') ∈ strictWeakStep T τ α ∧ (x', y') ∈ R := by
  obtain ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩ := mem_strictWeakStep_iff.mp hx
  obtain ⟨y₁, hy₁, hR₁⟩ := hR.tauStar_left hxy hx₁
  obtain ⟨y₂, hy₂, hR₂⟩ := hR.step_left hR₁ hx₁₂
  obtain ⟨y', hy', hR'⟩ := hR.tauStar_left hR₂ hx₂
  exact ⟨y', tauStar_strictWeakStep_tauStar hy₁ hy₂ hy', hR'⟩

/-- Lifting `optStep` transitions from the right of an expansion. -/
theorem IsExpansion.optStep_right {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) {x y y' : X} {α : A} (hxy : (x, y) ∈ R)
    (hy : (y, y') ∈ optStep T τ α) :
    ∃ x' : X, (x, x') ∈ optStep T τ α ∧ (x', y') ∈ R := by
  rcases mem_optStep_iff.mp hy with hstep | ⟨hα, rfl⟩
  · exact hR.step_right hxy hstep
  · subst α
    exact ⟨x, mem_optStep_tau_refl T τ x, hxy⟩

/-- Relation composition of two expansions is an expansion. -/
theorem IsExpansion.comp {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : IsExpansion T τ R₁) (h₂ : IsExpansion T τ R₂) :
    IsExpansion T τ (R₁.comp R₂) := by
  rintro x z ⟨y, hxy, hyz⟩
  constructor
  · intro α x' hx
    obtain ⟨y', hy', h₁'⟩ := h₁.step_left hxy hx
    obtain ⟨z', hz', h₂'⟩ := h₂.strictWeakStep_left hyz hy'
    exact ⟨z', hz', y', h₁', h₂'⟩
  · intro α z' hz
    obtain ⟨y', hy', h₂'⟩ := h₂.step_right hyz hz
    obtain ⟨x', hx', h₁'⟩ := h₁.optStep_right hxy hy'
    exact ⟨x', hx', y', h₁', h₂'⟩

/-- Binary union of two expansions is an expansion. -/
theorem IsExpansion.union {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : IsExpansion T τ R₁) (h₂ : IsExpansion T τ R₂) :
    IsExpansion T τ (R₁ ∪ R₂) := by
  rintro x y (h | h)
  · refine ⟨fun α x' hx ↦ ?_, fun α y' hy ↦ ?_⟩
    · obtain ⟨y', hy', hmem⟩ := h₁.step_left h hx
      exact ⟨y', hy', Or.inl hmem⟩
    · obtain ⟨x', hx', hmem⟩ := h₁.step_right h hy
      exact ⟨x', hx', Or.inl hmem⟩
  · refine ⟨fun α x' hx ↦ ?_, fun α y' hy ↦ ?_⟩
    · obtain ⟨y', hy', hmem⟩ := h₂.step_left h hx
      exact ⟨y', hy', Or.inr hmem⟩
    · obtain ⟨x', hx', hmem⟩ := h₂.step_right h hy
      exact ⟨x', hx', Or.inr hmem⟩

/-- Arbitrary union of expansions is an expansion. -/
theorem isExpansion_sUnion {T : A → SetRel X X} {τ : A} {ℛ : Set (SetRel X X)}
    (hℛ : ∀ R ∈ ℛ, IsExpansion T τ R) : IsExpansion T τ (⋃₀ ℛ) := by
  rintro x y ⟨R, hR, hxy⟩
  refine ⟨fun α x' hx ↦ ?_, fun α y' hy ↦ ?_⟩
  · obtain ⟨y', hy', hmem⟩ := (hℛ R hR).step_left hxy hx
    exact ⟨y', hy', R, hR, hmem⟩
  · obtain ⟨x', hx', hmem⟩ := (hℛ R hR).step_right hxy hy
    exact ⟨x', hx', R, hR, hmem⟩

/-- The symmetrization `R ∪ R.inv` of any expansion is a weak bisimulation. -/
theorem IsExpansion.isWeakBisimulation_union_inv {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) : IsWeakBisimulation T τ (R ∪ R.inv) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rintro x y (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro x y (h | h) α x' hx
    · obtain ⟨y', hy', hmem⟩ := hR.step_left h hx
      exact ⟨y', strictWeakStep_subset_weakStep T τ α hy', Or.inl hmem⟩
    · obtain ⟨y', hy', hmem⟩ := hR.step_right h hx
      exact ⟨y', ⟨y, y', tauStar_refl T τ y, hy', tauStar_refl T τ y'⟩, Or.inr hmem⟩

/-- Every strong bisimulation is an expansion. -/
theorem IsStrongBisimulation.isExpansion {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) (τ : A) : IsExpansion T τ R := by
  intro x y hxy
  refine ⟨fun α x' hx ↦ ?_, fun α y' hy ↦ ?_⟩
  · obtain ⟨y', hy', hmem⟩ := hR.step hxy hx
    exact ⟨y', mem_strictWeakStep_of_step τ hy', hmem⟩
  · obtain ⟨x', hx', hmem⟩ := hR.step (hR.symm hxy) hy
    exact ⟨x', mem_optStep_of_step τ hx', hR.symm hmem⟩

/-- Expansion preorder `SetRel.Expands T τ x y` ($x \lesssim y$, meaning $y$ expands $x$). -/
def Expands (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∃ R : SetRel X X, IsExpansion T τ R ∧ (x, y) ∈ R

/-- The expansion relation `{p : X × X | Expands T τ p.1 p.2}` as a `SetRel X X`. -/
def expandsRel (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | Expands T τ p.1 p.2}

/-- Contraction preorder `SetRel.Contracts T τ x y` ($x \gtrsim y$), the dual of `Expands`. -/
def Contracts (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  Expands T τ y x

/-- Definitional expansion of `SetRel.Expands`. -/
lemma expands_def (T : A → SetRel X X) (τ : A) (x y : X) :
    Expands T τ x y = (∃ R : SetRel X X, IsExpansion T τ R ∧ (x, y) ∈ R) := by rfl

/-- Unfolding characterization of `SetRel.Expands`. -/
@[simp, grind =]
theorem expands_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    Expands T τ x y ↔ ∃ R : SetRel X X, IsExpansion T τ R ∧ (x, y) ∈ R := Iff.rfl

/-- Definitional expansion of `SetRel.expandsRel`. -/
lemma expandsRel_def (T : A → SetRel X X) (τ : A) :
    expandsRel T τ = {p : X × X | Expands T τ p.1 p.2} := by rfl

/-- Membership characterization of `SetRel.expandsRel`. -/
@[simp, grind =]
theorem mem_expandsRel_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ expandsRel T τ ↔ Expands T τ x y := Iff.rfl

/-- Definitional expansion of `SetRel.Contracts`. -/
lemma contracts_def (T : A → SetRel X X) (τ : A) (x y : X) :
    Contracts T τ x y = Expands T τ y x := by rfl

/-- Unfolding characterization of `SetRel.Contracts`. -/
@[simp, grind =]
theorem contracts_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    Contracts T τ x y ↔ Expands T τ y x := Iff.rfl

/-- Reflexivity of `SetRel.Expands`. -/
@[refl]
theorem Expands.refl (T : A → SetRel X X) (τ : A) (x : X) : Expands T τ x x :=
  ⟨SetRel.id, isExpansion_id T τ, rfl⟩

/-- Transitivity of `SetRel.Expands`. -/
@[trans]
theorem Expands.trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : Expands T τ x y) (hyz : Expands T τ y z) : Expands T τ x z := by
  obtain ⟨R₁, hR₁, h₁⟩ := hxy
  obtain ⟨R₂, hR₂, h₂⟩ := hyz
  exact ⟨R₁.comp R₂, hR₁.comp hR₂, y, h₁, h₂⟩

/-- `SetRel.expandsRel T τ` is itself an expansion. -/
theorem isExpansion_expandsRel (T : A → SetRel X X) (τ : A) :
    IsExpansion T τ (expandsRel T τ) := by
  have heq : expandsRel T τ = ⋃₀ {R : SetRel X X | IsExpansion T τ R} := by
    ext ⟨x, y⟩
    simp
  rw [heq]
  exact isExpansion_sUnion fun _ hR ↦ hR

/-- Every expansion is contained in `SetRel.expandsRel T τ`. -/
theorem IsExpansion.subset_expandsRel {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsExpansion T τ R) : R ⊆ expandsRel T τ :=
  fun ⟨_, _⟩ hxy ↦ ⟨R, hR, hxy⟩

/-- `SetRel.expandsRel T τ` is the greatest expansion relation under inclusion. -/
theorem isGreatest_isExpansion (T : A → SetRel X X) (τ : A) :
    IsGreatest {R : SetRel X X | IsExpansion T τ R} (expandsRel T τ) :=
  ⟨isExpansion_expandsRel T τ, fun _ hR ↦ hR.subset_expandsRel⟩

/-- Strong bisimilarity implies expansion. -/
theorem StrongBisim.expands {T : A → SetRel X X} {x y : X} (h : StrongBisim T x y) (τ : A) :
    Expands T τ x y := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR.isExpansion τ, hxy⟩

/-- Expansion implies weak bisimilarity. -/
theorem Expands.weakBisim {T : A → SetRel X X} {τ : A} {x y : X} (h : Expands T τ x y) :
    WeakBisim T τ x y :=
  ⟨expandsRel T τ ∪ (expandsRel T τ).inv,
    (isExpansion_expandsRel T τ).isWeakBisimulation_union_inv, Or.inl h⟩

/-- Lifting `tauStar` transitions along `SetRel.Expands`. -/
theorem Expands.tauStar {T : A → SetRel X X} {τ : A} {x y x' : X}
    (hxy : Expands T τ x y) (hx : (x, x') ∈ tauStar T τ) :
    ∃ y' : X, (y, y') ∈ tauStar T τ ∧ Expands T τ x' y' :=
  (isExpansion_expandsRel T τ).tauStar_left hxy hx

/-- Lifting `strictWeakStep` transitions along `SetRel.Expands`. -/
theorem Expands.strictWeakStep {T : A → SetRel X X} {τ : A} {x y x' : X} {α : A}
    (hxy : Expands T τ x y) (hx : (x, x') ∈ strictWeakStep T τ α) :
    ∃ y' : X, (y, y') ∈ strictWeakStep T τ α ∧ Expands T τ x' y' :=
  (isExpansion_expandsRel T τ).strictWeakStep_left hxy hx

/-- Lifting `weakStep` transitions along `SetRel.Expands`. -/
theorem Expands.weakStep {T : A → SetRel X X} {τ : A} {x y x' : X} {α : A}
    (hxy : Expands T τ x y) (hx : (x, x') ∈ weakStep T τ α) :
    ∃ y' : X, (y, y') ∈ weakStep T τ α ∧ Expands T τ x' y' := by
  rcases mem_weakStep_iff_strictWeakStep_or_eq_tau.mp hx with hstrict | ⟨hα, rfl⟩
  · obtain ⟨y', hy', h'⟩ := hxy.strictWeakStep hstrict
    exact ⟨y', strictWeakStep_subset_weakStep T τ α hy', h'⟩
  · subst α
    exact ⟨y, mem_weakStep_tau_iff.mpr (tauStar_refl T τ y), hxy⟩

/-- Quantitative silent-step efficiency of expansion: if `Expands T τ x y` ($x \lesssim y$) and
$y$ takes $n$ silent steps to $y'$, then $x$ matches $y'$ in at most $n$ silent steps. -/
theorem Expands.tauSteps_le {T : A → SetRel X X} {τ : A} {n : ℕ} {x y y' : X}
    (hxy : Expands T τ x y) (hy : (y, y') ∈ tauSteps T τ n) :
    ∃ m ≤ n, ∃ x' : X, (x, x') ∈ tauSteps T τ m ∧ Expands T τ x' y' := by
  induction n generalizing x y with
  | zero =>
    rcases hy with rfl
    exact ⟨0, le_rfl, x, rfl, hxy⟩
  | succ n ih =>
    obtain ⟨z, hyz, hzy'⟩ := mem_tauSteps_succ_iff.mp hy
    obtain ⟨x₁, hx₁, h₁⟩ := (isExpansion_expandsRel T τ).step_right hxy hyz
    obtain ⟨m, hmn, x', hx'm, h'⟩ := ih h₁ hzy'
    rcases mem_optStep_iff.mp hx₁ with hstep | ⟨_, rfl⟩
    · exact ⟨m + 1, Nat.succ_le_succ hmn, x', mem_tauSteps_succ_iff.mpr ⟨x₁, hstep, hx'm⟩, h'⟩
    · exact ⟨m, Nat.le_succ_of_le hmn, x', hx'm, h'⟩

private lemma exists_tauStep_of_strictWeakStep_tau {T : A → SetRel X X} {τ : A} {x y : X}
    (h : (x, y) ∈ strictWeakStep T τ τ) :
    ∃ z : X, (x, z) ∈ T τ ∧ (z, y) ∈ tauStar T τ := by
  obtain ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩ := mem_strictWeakStep_iff.mp h
  rw [mem_tauStar_iff] at hx₁
  rcases Relation.ReflTransGen.cases_head hx₁ with rfl | ⟨z, hxz, hzx₁⟩
  · exact ⟨x₂, hx₁₂, hx₂⟩
  · exact ⟨z, hxz, tauStar_trans (mem_tauStar_iff.mpr hzx₁) (tauStar_head hx₁₂ hx₂)⟩

/-- Expansion preserves divergence upward: if `Expands T τ x y` and `x` diverges, then `y`
diverges. -/
theorem Expands.diverges {T : A → SetRel X X} {τ : A} {x y : X}
    (hxy : Expands T τ x y) (hx : Diverges T τ x) : Diverges T τ y := by
  let Q : X → Prop := fun z ↦
    ∃ z' x' : X, (z, z') ∈ SetRel.tauStar T τ ∧ Expands T τ x' z' ∧ Diverges T τ x'
  have hstep : ∀ z : X, Q z → ∃ w : X, (z, w) ∈ T τ ∧ Q w := by
    rintro z ⟨z', x', hzz', hx'z', hx'⟩
    rw [mem_tauStar_iff] at hzz'
    rcases Relation.ReflTransGen.cases_head hzz' with rfl | ⟨w, hzw, hwz'⟩
    · obtain ⟨f, hf0, hfstep⟩ := hx'
      have hx'1 : (x', f 1) ∈ T τ := by simpa [hf0] using hfstep 0
      have hdiv1 : Diverges T τ (f 1) := ⟨fun n ↦ f (n + 1), rfl, fun n ↦ hfstep (n + 1)⟩
      obtain ⟨z'', hz'', hExp''⟩ := (isExpansion_expandsRel T τ).step_left hx'z' hx'1
      obtain ⟨w, hzw, hwz''⟩ := exists_tauStep_of_strictWeakStep_tau hz''
      exact ⟨w, hzw, z'', f 1, hwz'', hExp'', hdiv1⟩
    · exact ⟨w, hzw, z', x', mem_tauStar_iff.mpr hwz', hx'z', hx'⟩
  have hQ0 : Q y := ⟨y, x, tauStar_refl T τ y, hxy, hx⟩
  let seq : ℕ → Subtype Q :=
    Nat.rec ⟨y, hQ0⟩ fun _ cur ↦
      ⟨Classical.choose (hstep cur.1 cur.2), (Classical.choose_spec (hstep cur.1 cur.2)).2⟩
  refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ ?_⟩
  exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1

/-- Reflexivity of `SetRel.Contracts`. -/
@[refl]
theorem Contracts.refl (T : A → SetRel X X) (τ : A) (x : X) : Contracts T τ x x :=
  Expands.refl T τ x

/-- Transitivity of `SetRel.Contracts`. -/
@[trans]
theorem Contracts.trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : Contracts T τ x y) (hyz : Contracts T τ y z) : Contracts T τ x z :=
  Expands.trans hyz hxy

/-- Contraction implies weak bisimilarity. -/
theorem Contracts.weakBisim {T : A → SetRel X X} {τ : A} {x y : X}
    (h : Contracts T τ x y) : WeakBisim T τ x y :=
  (Expands.weakBisim h).symm

/-- Strict inclusion counterexample on `Fin 2`: with a single silent step `0 -τ→ 1`, states `0`
and `1` are weakly bisimilar and `Expands T τ 1 0` holds, while `¬ Expands T τ 0 1`. -/
theorem exists_nontrivial_weakBisim_not_expands :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      WeakBisim T τ y x ∧ Expands T τ y x ∧ ¬ Expands T τ x y := by
  let T : Unit → SetRel (Fin 2) (Fin 2) := fun _ ↦ {(0, 1)}
  have hexp : Expands T () 1 0 := by
    let R : SetRel (Fin 2) (Fin 2) := {(1, 0), (1, 1)}
    refine ⟨R, ?_, Or.inl rfl⟩
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨fun _ u' hu ↦ ?_, fun _ v' hv ↦ ?_⟩
      · simp [T] at hu
      · have hv' : v' = 1 := by simpa [T] using hv
        subst hv'
        exact ⟨1, mem_optStep_tau_refl T () 1, Or.inr rfl⟩
    · refine ⟨fun _ u' hu ↦ ?_, fun _ v' hv ↦ ?_⟩
      · simp [T] at hu
      · simp [T] at hv
  refine ⟨Fin 2, inferInstance, Unit, (), T, 0, 1, hexp.weakBisim, hexp, ?_⟩
  intro h01
  obtain ⟨y', hy', _⟩ := (isExpansion_expandsRel T ()).step_left h01 (α := ()) (x' := 1)
    (by simp [T])
  obtain ⟨z₁, z₂, hz₁, hz₁₂, _⟩ := mem_strictWeakStep_iff.mp hy'
  have hz1 : z₁ = 1 := by
    rw [mem_tauStar_iff] at hz₁
    cases hz₁ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h _ => simp [T] at h
  subst hz1
  simp [T] at hz₁₂

end SetRel

end ExpansionAndWeakTheory
