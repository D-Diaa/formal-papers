module

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.Descriptive.OrdinalNorm

/-!
# Pointclass Separation, Reduction, and Prewellordering Properties

This module develops the classical descriptive-set-theoretic structural properties for pointclasses
$\Gamma \subseteq \mathcal{P}(\mathcal{P}(X))$ on an arbitrary carrier type $X$ (Moschovakis,
*Descriptive Set Theory*, Chapter 4B):

1. **Dual pointclass and ambiguous pointclass**:
   - `Descriptive.dualPointclass Γ`: $\check{\Gamma} = \{A \subseteq X \mid A^c \in \Gamma\}$.
   - `Descriptive.ambiguousPointclass Γ`: $\Delta_\Gamma = \Gamma \cap \check{\Gamma}$.
2. **Separation, reduction, and prewellordering properties**:
   - `Descriptive.HasSeparationProperty Γ`: every pair of disjoint sets $A_1, A_2 \in \Gamma$ is
     separated by some $C \in \Gamma \cap \check{\Gamma}$ with $A_1 \subseteq C$ and
     $A_2 \subseteq C^c$.
   - `Descriptive.HasReductionProperty Γ`: every pair $A_1, A_2 \in \Gamma$ admits disjoint
     $B_1 \subseteq A_1$, $B_2 \subseteq A_2$ in $\Gamma$ with $A_1 \cup A_2 = B_1 \cup B_2$.
   - `Descriptive.HasPrewellorderingProperty Γ`: every $A \in \Gamma$ carries an ordinal norm
     $\varphi : A \to \mathrm{On}$ whose weak and strict prewellordering relations $\le^*_\varphi$
     and $<^*_\varphi$ are in $\Gamma$ (relative to a binary pointclass $\Gamma_2$ on $X \times X$).
3. **Classical Moschovakis implications (Moschovakis 4B.10–4B.11)**:
   - `Descriptive.hasSeparationProperty_dual_of_hasReductionProperty`: if $\Gamma$ has the
     reduction property, then $\check{\Gamma}$ has the separation property.
   - `Descriptive.hasReductionProperty_of_hasPrewellorderingProperty_prod_bool`: if every
     $A \in \Gamma$ admits a $\Gamma_2$-norm on disjoint-sum copies `X × Bool`, then $\Gamma$
     has the reduction property.
   - `Descriptive.hasSeparationProperty_dual_of_hasPrewellorderingProperty_prod_bool`:
     prewellordering for $\Gamma$ implies separation for $\check{\Gamma}$.
4. **Boldface projective specializations and concrete witnesses**:
   - `Descriptive.boldfaceSigmaPointclass` and `Descriptive.boldfacePiPointclass`, with duality
     and ambiguous-pointclass identities.
   - Positive witnesses: `Descriptive.hasSeparationProperty_isClopen` and
     `Descriptive.hasReductionProperty_isClopen`.
   - Negative witness: `Descriptive.not_hasSeparationProperty_fin3_pair` showing a nontrivial
     pointclass on `Fin 3` that fails the separation property.

## Main declarations

- `Descriptive.dualPointclass`, `Descriptive.ambiguousPointclass`,
  `Descriptive.dualPointclass_dualPointclass`, `Descriptive.ambiguousPointclass_dualPointclass`.
- `Descriptive.IsSeparatedBy`, `Descriptive.HasSeparationProperty`,
  `Descriptive.HasReductionProperty`, `Descriptive.HasPrewellorderingProperty`.
- `Descriptive.hasSeparationProperty_dual_of_hasReductionProperty`,
  `Descriptive.hasReductionProperty_of_hasPrewellorderingProperty_prod_bool`,
  `Descriptive.hasSeparationProperty_dual_of_hasPrewellorderingProperty_prod_bool`.
- `Descriptive.boldfaceSigmaPointclass`, `Descriptive.boldfacePiPointclass`,
  `Descriptive.dualPointclass_boldfaceSigmaPointclass`,
  `Descriptive.mem_ambiguousPointclass_boldfaceSigmaPointclass_iff`,
  `Descriptive.hasSeparationProperty_boldfaceSigmaPointclass_iff`.
- `Descriptive.hasSeparationProperty_isClopen`, `Descriptive.hasReductionProperty_isClopen`,
  `Descriptive.not_hasSeparationProperty_fin3_pair`.
-/

@[expose] public section

open Set

namespace Descriptive

section PointclassDefs

universe u v

variable {X : Type u}

/-- The dual pointclass $\check{\Gamma} = \{A \subseteq X \mid A^c \in \Gamma\}$. -/
def dualPointclass (Γ : Set (Set X)) : Set (Set X) :=
  {A : Set X | Aᶜ ∈ Γ}

theorem dualPointclass_def (Γ : Set (Set X)) :
    dualPointclass Γ = {A : Set X | Aᶜ ∈ Γ} := rfl

@[simp, grind =]
theorem mem_dualPointclass_iff {Γ : Set (Set X)} {A : Set X} :
    A ∈ dualPointclass Γ ↔ Aᶜ ∈ Γ := Iff.rfl

@[simp, grind =]
theorem dualPointclass_dualPointclass (Γ : Set (Set X)) :
    dualPointclass (dualPointclass Γ) = Γ := by
  ext A
  simp only [mem_dualPointclass_iff, compl_compl]

/-- The ambiguous (self-dual) pointclass $\Delta_\Gamma = \Gamma \cap \check{\Gamma}$. -/
def ambiguousPointclass (Γ : Set (Set X)) : Set (Set X) :=
  Γ ∩ dualPointclass Γ

theorem ambiguousPointclass_def (Γ : Set (Set X)) :
    ambiguousPointclass Γ = Γ ∩ dualPointclass Γ := rfl

@[simp, grind =]
theorem mem_ambiguousPointclass_iff {Γ : Set (Set X)} {A : Set X} :
    A ∈ ambiguousPointclass Γ ↔ A ∈ Γ ∧ Aᶜ ∈ Γ := Iff.rfl

@[simp, grind =]
theorem ambiguousPointclass_dualPointclass (Γ : Set (Set X)) :
    ambiguousPointclass (dualPointclass Γ) = ambiguousPointclass Γ := by
  ext A
  simp only [mem_ambiguousPointclass_iff, mem_dualPointclass_iff, compl_compl, and_comm]

theorem compl_mem_ambiguousPointclass_iff {Γ : Set (Set X)} {A : Set X} :
    Aᶜ ∈ ambiguousPointclass Γ ↔ A ∈ ambiguousPointclass Γ := by
  simp only [mem_ambiguousPointclass_iff, compl_compl, and_comm]

/-- A set `C : Set X` separates `A₁` from `A₂` when `A₁ ⊆ C` and `A₂ ⊆ Cᶜ` (equivalently
`A₁ ⊆ C` and `Disjoint C A₂`). -/
def IsSeparatedBy (A₁ A₂ C : Set X) : Prop :=
  A₁ ⊆ C ∧ A₂ ⊆ Cᶜ

theorem isSeparatedBy_def (A₁ A₂ C : Set X) :
    IsSeparatedBy A₁ A₂ C = (A₁ ⊆ C ∧ A₂ ⊆ Cᶜ) := rfl

@[simp, grind =]
theorem isSeparatedBy_iff {A₁ A₂ C : Set X} :
    IsSeparatedBy A₁ A₂ C ↔ A₁ ⊆ C ∧ A₂ ⊆ Cᶜ := Iff.rfl

theorem IsSeparatedBy.disjoint {A₁ A₂ C : Set X} (h : IsSeparatedBy A₁ A₂ C) :
    Disjoint A₁ A₂ :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ h.2 hx₂ (h.1 hx₁)

theorem IsSeparatedBy.symm_compl {A₁ A₂ C : Set X} (h : IsSeparatedBy A₁ A₂ C) :
    IsSeparatedBy A₂ A₁ Cᶜ :=
  ⟨h.2, by simpa only [compl_compl] using h.1⟩

/-- The **separation property** (`Sep(Γ)`): every pair of disjoint sets `A₁, A₂ ∈ Γ` is separated
by a set `C ∈ Γ ∩ Γ̌`. -/
def HasSeparationProperty (Γ : Set (Set X)) : Prop :=
  ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, Disjoint A₁ A₂ →
    ∃ C ∈ ambiguousPointclass Γ, IsSeparatedBy A₁ A₂ C

theorem hasSeparationProperty_def (Γ : Set (Set X)) :
    HasSeparationProperty Γ =
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, Disjoint A₁ A₂ →
        ∃ C ∈ ambiguousPointclass Γ, IsSeparatedBy A₁ A₂ C := rfl

@[grind =]
theorem hasSeparationProperty_iff {Γ : Set (Set X)} :
    HasSeparationProperty Γ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, Disjoint A₁ A₂ →
        ∃ C ∈ ambiguousPointclass Γ, IsSeparatedBy A₁ A₂ C := Iff.rfl

/-- The **reduction property** (`Red(Γ)`): every pair `A₁, A₂ ∈ Γ` admits disjoint subsets
`B₁ ⊆ A₁` and `B₂ ⊆ A₂` in `Γ` with `B₁ ∪ B₂ = A₁ ∪ A₂`. -/
def HasReductionProperty (Γ : Set (Set X)) : Prop :=
  ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ,
    ∃ B₁ ∈ Γ, ∃ B₂ ∈ Γ, B₁ ⊆ A₁ ∧ B₂ ⊆ A₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A₁ ∪ A₂

theorem hasReductionProperty_def (Γ : Set (Set X)) :
    HasReductionProperty Γ =
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ,
        ∃ B₁ ∈ Γ, ∃ B₂ ∈ Γ,
          B₁ ⊆ A₁ ∧ B₂ ⊆ A₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A₁ ∪ A₂ := rfl

@[grind =]
theorem hasReductionProperty_iff {Γ : Set (Set X)} :
    HasReductionProperty Γ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ,
        ∃ B₁ ∈ Γ, ∃ B₂ ∈ Γ,
          B₁ ⊆ A₁ ∧ B₂ ⊆ A₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A₁ ∪ A₂ := Iff.rfl

/-- The **prewellordering property** (`PWO(Γ, Γ₂)`): every `A ∈ Γ` admits an ordinal norm
`φ : OrdinalNorm.{u, v} A` that is a `Γ₂`-norm (its weak and strict prewellordering relations
`LeStar φ` and `LtStar φ` belong to `Γ₂` on `X × X`). -/
def HasPrewellorderingProperty (Γ : Set (Set X)) (Γ₂ : Set (Set (X × X))) : Prop :=
  ∀ A ∈ Γ, ∃ φ : OrdinalNorm.{u, v} A, IsGammaNorm Γ₂ A φ

theorem hasPrewellorderingProperty_def (Γ : Set (Set X)) (Γ₂ : Set (Set (X × X))) :
    HasPrewellorderingProperty.{u, v} Γ Γ₂ =
      ∀ A ∈ Γ, ∃ φ : OrdinalNorm.{u, v} A, IsGammaNorm Γ₂ A φ := rfl

@[grind =]
theorem hasPrewellorderingProperty_iff {Γ : Set (Set X)} {Γ₂ : Set (Set (X × X))} :
    HasPrewellorderingProperty.{u, v} Γ Γ₂ ↔
      ∀ A ∈ Γ, ∃ φ : OrdinalNorm.{u, v} A, IsGammaNorm Γ₂ A φ := Iff.rfl

end PointclassDefs

section ClassicalImplications

universe u v

variable {X : Type u}

/-- **Moschovakis 4B.11 (Reduction implies dual separation)**: if a pointclass `Γ` has the
reduction property, then its dual `dualPointclass Γ` has the separation property. -/
theorem hasSeparationProperty_dual_of_hasReductionProperty {Γ : Set (Set X)}
    (hRed : HasReductionProperty Γ) :
    HasSeparationProperty (dualPointclass Γ) := by
  intro A₁ hA₁ A₂ hA₂ hDisj
  obtain ⟨B₁, hB₁, B₂, hB₂, hB₁sub, hB₂sub, hBdisj, hBunion⟩ :=
    hRed A₁ᶜ hA₁ A₂ᶜ hA₂
  have hComplUnion : A₁ᶜ ∪ A₂ᶜ = Set.univ := by
    rw [← Set.compl_inter, hDisj.inter_eq, Set.compl_empty]
  have hBcomp : B₁ᶜ = B₂ := by
    ext x
    constructor
    · intro hx₁
      have hxU : x ∈ B₁ ∪ B₂ := by rw [hBunion, hComplUnion]; trivial
      exact hxU.resolve_left hx₁
    · intro hx₂ hx₁
      exact Set.disjoint_left.mp hBdisj hx₁ hx₂
  refine ⟨B₂, ?_, ?_, ?_⟩
  · rw [mem_ambiguousPointclass_iff, mem_dualPointclass_iff, mem_dualPointclass_iff, compl_compl]
    exact ⟨hBcomp ▸ by simpa only [compl_compl] using hB₁, hB₂⟩
  · intro x hx₁
    have hxnotB₁ : x ∉ B₁ := fun hxB₁ ↦ hB₁sub hxB₁ hx₁
    rw [← hBcomp]
    exact hxnotB₁
  · exact fun x hx₂ hxB₂ ↦ hB₂sub hxB₂ hx₂

/-- **Moschovakis 4B.10 (Prewellordering implies reduction on disjoint-sum carriers)**:
if `Γ` on `X` is closed under union with the left/right halves of a two-copy norm on `X × Bool`
(specifically, for any `A₁, A₂ ∈ Γ` the marked union `U = A₁ × {false} ∪ A₂ × {true}` carries an
ordinal norm whose slice prewellordering sets `{x | LeStar φ (x, false) (x, true)}` and
`{x | LtStar φ (x, true) (x, false)}` belong to `Γ`), then `Γ` has the reduction property. -/
theorem hasReductionProperty_of_hasPrewellorderingProperty_prod_bool
    {Γ : Set (Set X)} {Γb : Set (Set (X × Bool))} {Γ₂ : Set (Set ((X × Bool) × (X × Bool)))}
    (hUnion : ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ,
      (A₁ ×ˢ ({false} : Set Bool) ∪ A₂ ×ˢ ({true} : Set Bool)) ∈ Γb)
    (hPWO : HasPrewellorderingProperty.{u, v} Γb Γ₂)
    (hPull : ∀ R ∈ Γ₂, ∀ b₁ b₂ : Bool,
      {x : X | ((x, b₁), (x, b₂)) ∈ R} ∈ Γ) :
    HasReductionProperty Γ := by
  intro A₁ hA₁ A₂ hA₂
  let U : Set (X × Bool) := A₁ ×ˢ ({false} : Set Bool) ∪ A₂ ×ˢ ({true} : Set Bool)
  obtain ⟨φ, hφ⟩ := hPWO U (hUnion A₁ hA₁ A₂ hA₂)
  let B₁ : Set X := {x : X | OrdinalNorm.LeStar φ (x, false) (x, true)}
  let B₂ : Set X := {x : X | OrdinalNorm.LtStar φ (x, true) (x, false)}
  have hB₁ : B₁ ∈ Γ := hPull _ hφ.leStar_mem false true
  have hB₂ : B₂ ∈ Γ := hPull _ hφ.ltStar_mem true false
  have hU_false : ∀ x : X, (x, false) ∈ U ↔ x ∈ A₁ := fun x ↦ by
    simp [U]
  have hU_true : ∀ x : X, (x, true) ∈ U ↔ x ∈ A₂ := fun x ↦ by
    simp [U]
  have hB₁sub : B₁ ⊆ A₁ := fun x hx ↦ (hU_false x).mp hx.1
  have hB₂sub : B₂ ⊆ A₂ := fun x hx ↦ (hU_true x).mp hx.1
  have hDisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 := hx₁.2 hx₂.1
    have h2 := hx₂.2 hx₁.1
    exact not_lt_of_ge h1 h2
  have hUnionEq : B₁ ∪ B₂ = A₁ ∪ A₂ := by
    ext x
    constructor
    · rintro (hx₁ | hx₂)
      · exact Or.inl (hB₁sub hx₁)
      · exact Or.inr (hB₂sub hx₂)
    · rintro (hx₁ | hx₂)
      · by_cases hx₂' : x ∈ A₂
        · rcases le_or_gt (φ ⟨(x, false), (hU_false x).mpr hx₁⟩)
            (φ ⟨(x, true), (hU_true x).mpr hx₂'⟩) with hle | hgt
          · exact Or.inl ⟨(hU_false x).mpr hx₁, fun _ ↦ hle⟩
          · exact Or.inr ⟨(hU_true x).mpr hx₂', fun _ ↦ hgt⟩
        · exact Or.inl ⟨(hU_false x).mpr hx₁, fun ht ↦ (hx₂' ((hU_true x).mp ht)).elim⟩
      · by_cases hx₁' : x ∈ A₁
        · rcases le_or_gt (φ ⟨(x, false), (hU_false x).mpr hx₁'⟩)
            (φ ⟨(x, true), (hU_true x).mpr hx₂⟩) with hle | hgt
          · exact Or.inl ⟨(hU_false x).mpr hx₁', fun _ ↦ hle⟩
          · exact Or.inr ⟨(hU_true x).mpr hx₂, fun _ ↦ hgt⟩
        · exact Or.inr ⟨(hU_true x).mpr hx₂, fun hf ↦ (hx₁' ((hU_false x).mp hf)).elim⟩
  exact ⟨B₁, hB₁, B₂, hB₂, hB₁sub, hB₂sub, hDisj, hUnionEq⟩

/-- Combining Moschovakis 4B.10 and 4B.11: prewellordering for `Γ` implies separation for
`dualPointclass Γ`. -/
theorem hasSeparationProperty_dual_of_hasPrewellorderingProperty_prod_bool
    {Γ : Set (Set X)} {Γb : Set (Set (X × Bool))} {Γ₂ : Set (Set ((X × Bool) × (X × Bool)))}
    (hUnion : ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ,
      (A₁ ×ˢ ({false} : Set Bool) ∪ A₂ ×ˢ ({true} : Set Bool)) ∈ Γb)
    (hPWO : HasPrewellorderingProperty.{u, v} Γb Γ₂)
    (hPull : ∀ R ∈ Γ₂, ∀ b₁ b₂ : Bool,
      {x : X | ((x, b₁), (x, b₂)) ∈ R} ∈ Γ) :
    HasSeparationProperty (dualPointclass Γ) :=
  hasSeparationProperty_dual_of_hasReductionProperty
    (hasReductionProperty_of_hasPrewellorderingProperty_prod_bool hUnion hPWO hPull)

end ClassicalImplications

section ProjectivePointclasses

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The boldface projective pointclass $\boldsymbol{\Sigma}^1_n(X)$ packaged as a `Set (Set X)`. -/
def boldfaceSigmaPointclass (n : ℕ) : Set (Set X) :=
  {A : Set X | IsProjectiveSigma n A}

theorem boldfaceSigmaPointclass_def (n : ℕ) :
    boldfaceSigmaPointclass X n = {A : Set X | IsProjectiveSigma n A} := rfl

@[simp, grind =]
theorem mem_boldfaceSigmaPointclass_iff {n : ℕ} {A : Set X} :
    A ∈ boldfaceSigmaPointclass X n ↔ IsProjectiveSigma n A := Iff.rfl

/-- The boldface projective pointclass $\boldsymbol{\Pi}^1_n(X)$ packaged as a `Set (Set X)`. -/
def boldfacePiPointclass (n : ℕ) : Set (Set X) :=
  {A : Set X | IsProjectivePi n A}

theorem boldfacePiPointclass_def (n : ℕ) :
    boldfacePiPointclass X n = {A : Set X | IsProjectivePi n A} := rfl

@[simp, grind =]
theorem mem_boldfacePiPointclass_iff {n : ℕ} {A : Set X} :
    A ∈ boldfacePiPointclass X n ↔ IsProjectivePi n A := Iff.rfl

/-- The dual of $\boldsymbol{\Sigma}^1_n(X)$ is $\boldsymbol{\Pi}^1_n(X)$. -/
@[simp, grind =]
theorem dualPointclass_boldfaceSigmaPointclass (n : ℕ) :
    dualPointclass (boldfaceSigmaPointclass X n) = boldfacePiPointclass X n := by
  ext A
  simp only [mem_dualPointclass_iff, mem_boldfaceSigmaPointclass_iff, mem_boldfacePiPointclass_iff,
    isProjectivePi_iff]

/-- The dual of $\boldsymbol{\Pi}^1_n(X)$ is $\boldsymbol{\Sigma}^1_n(X)$. -/
@[simp, grind =]
theorem dualPointclass_boldfacePiPointclass (n : ℕ) :
    dualPointclass (boldfacePiPointclass X n) = boldfaceSigmaPointclass X n := by
  rw [← dualPointclass_boldfaceSigmaPointclass, dualPointclass_dualPointclass]

/-- The ambiguous pointclass of $\boldsymbol{\Sigma}^1_n(X)$ is $\boldsymbol{\Delta}^1_n(X)$. -/
@[grind =]
theorem mem_ambiguousPointclass_boldfaceSigmaPointclass_iff {n : ℕ} {A : Set X} :
    A ∈ ambiguousPointclass (boldfaceSigmaPointclass X n) ↔ IsProjectiveDelta n A := by
  simp only [mem_ambiguousPointclass_iff, mem_boldfaceSigmaPointclass_iff, isProjectiveDelta_iff,
    isProjectivePi_iff]

/-- Unfolding of the boldface $\boldsymbol{\Sigma}^1_n$-separation property on `X`:
every pair of disjoint $\boldsymbol{\Sigma}^1_n(X)$ sets can be separated by a
$\boldsymbol{\Delta}^1_n(X)$ set. -/
theorem hasSeparationProperty_boldfaceSigmaPointclass_iff {n : ℕ} :
    HasSeparationProperty (boldfaceSigmaPointclass X n) ↔
      ∀ A₁ A₂ : Set X, IsProjectiveSigma n A₁ → IsProjectiveSigma n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set X, IsProjectiveDelta n C ∧ A₁ ⊆ C ∧ A₂ ⊆ Cᶜ := by
  simp only [hasSeparationProperty_iff, mem_boldfaceSigmaPointclass_iff,
    mem_ambiguousPointclass_boldfaceSigmaPointclass_iff, isSeparatedBy_iff]
  exact ⟨fun h A₁ A₂ h₁ h₂ hd ↦ h A₁ h₁ A₂ h₂ hd, fun h A₁ h₁ A₂ h₂ hd ↦ h A₁ A₂ h₁ h₂ hd⟩

end ProjectivePointclasses

section Witnesses

/-- Positive witness: the pointclass of clopen subsets of any topological space `X` satisfies both
the separation and reduction properties. -/
theorem hasSeparationProperty_isClopen (X : Type*) [TopologicalSpace X] :
    HasSeparationProperty {A : Set X | IsClopen A} := by
  intro A₁ hA₁ A₂ _ hDisj
  refine ⟨A₁, ⟨hA₁, hA₁.compl⟩, Set.Subset.rfl, hDisj.subset_compl_left⟩

/-- Positive witness: the pointclass of clopen subsets of any topological space `X` satisfies the
reduction property. -/
theorem hasReductionProperty_isClopen (X : Type*) [TopologicalSpace X] :
    HasReductionProperty {A : Set X | IsClopen A} := by
  intro A₁ hA₁ A₂ hA₂
  refine ⟨A₁, hA₁, A₂ \ A₁, hA₂.diff hA₁, Set.Subset.rfl, Set.sdiff_subset,
    disjoint_sdiff_self_right, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

/-- Negative witness: on `Fin 3`, the pointclass `Γ = {{0}, {1}}` fails the separation property
because `{0}` and `{1}` are disjoint members of `Γ`, while `ambiguousPointclass Γ = ∅`. -/
theorem not_hasSeparationProperty_fin3_pair :
    ¬ HasSeparationProperty ({({(0 : Fin 3)}), ({(1 : Fin 3)})} : Set (Set (Fin 3))) := by
  intro hSep
  have h0 : ({(0 : Fin 3)} : Set (Fin 3)) ∈ ({({0}), ({1})} : Set (Set (Fin 3))) := Or.inl rfl
  have h1 : ({(1 : Fin 3)} : Set (Fin 3)) ∈ ({({0}), ({1})} : Set (Set (Fin 3))) := Or.inr rfl
  have hDisj : Disjoint ({(0 : Fin 3)} : Set (Fin 3)) ({(1 : Fin 3)} : Set (Fin 3)) := by
    simp
  obtain ⟨C, ⟨hC, hCc⟩, _⟩ := hSep _ h0 _ h1 hDisj
  rcases hC with rfl | rfl <;> rcases hCc with hEq | hEq
  · have := congrArg (fun S : Set (Fin 3) ↦ (2 : Fin 3) ∈ S) hEq; simp at this
  · have := congrArg (fun S : Set (Fin 3) ↦ (2 : Fin 3) ∈ S) hEq; simp at this
  · have := congrArg (fun S : Set (Fin 3) ↦ (2 : Fin 3) ∈ S) hEq; simp at this
  · have := congrArg (fun S : Set (Fin 3) ↦ (2 : Fin 3) ∈ S) hEq; simp at this

end Witnesses

end Descriptive
