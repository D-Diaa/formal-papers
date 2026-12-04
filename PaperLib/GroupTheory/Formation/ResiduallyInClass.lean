module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.Formation.Defs
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Residually-$\mathfrak{C}$ Groups, Finite Simple Classes, and Subdirect Criteria

This module develops the theory of groups residually in a group class `ℭ : GroupClass.{u}`
(`Group.IsResiduallyIn`), together with the classes of finite groups (`Group.finiteClass`),
finite simple groups (`Group.finiteSimpleClass`), and nonabelian finite simple groups
(`Group.nonabelianFiniteSimpleClass`), subdirect embedding criteria via
`MonoidHom.IsSubdirectEmbedding`, permanence properties, and concrete `[Nontrivial]` separation
witnesses.

## Main declarations

- **Residually-$\mathfrak{C}$ groups**: `Group.IsResiduallyIn`, `Group.isResiduallyIn_def`,
  `Group.isResiduallyIn_iff`, `Group.isResiduallyIn_iff_formationResidual_eq_bot`,
  `Group.isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv`,
  `Group.isResiduallyIn_iff_forall_exists_surjective`,
  `Group.isResiduallyIn_iff_forall_exists_hom_of_mulEquiv`,
  `Group.isResiduallyIn_iff_forall_exists_hom`.
- **Finite and finite simple group classes**: `Group.finiteClass`, `Group.finiteClass_def`,
  `Group.finiteClass_apply`, `Group.isGroupClass_finiteClass`,
  `Group.isSubgroupClosed_finiteClass`, `Group.isQuotientClosed_finiteClass`,
  `Group.isSubdirectClosed_finiteClass`, `Group.isFormation_finiteClass`,
  `Group.finiteSimpleClass`, `Group.finiteSimpleClass_def`, `Group.finiteSimpleClass_apply`,
  `Group.finiteSimpleClass_of_mulEquiv`, `Group.finiteSimpleClass_congr`,
  `Group.not_isGroupClass_finiteSimpleClass`, `Group.nonabelianFiniteSimpleClass`,
  `Group.nonabelianFiniteSimpleClass_def`, `Group.nonabelianFiniteSimpleClass_apply`,
  `Group.nonabelianFiniteSimpleClass_of_mulEquiv`, `Group.nonabelianFiniteSimpleClass_congr`,
  `Group.not_isGroupClass_nonabelianFiniteSimpleClass`,
  `Group.nonabelianFiniteSimpleClass_le_finiteSimpleClass`,
  `Group.finiteSimpleClass_le_finiteClass`,
  `Group.isResiduallyIn_finiteClass_iff_residuallyFinite`.
- **Subdirect embedding criteria**:
  `Group.IsResiduallyIn.of_isSubdirectEmbedding_of_mulEquiv`,
  `Group.IsResiduallyIn.of_isSubdirectEmbedding`,
  `Group.IsResiduallyIn.of_isSubdirectEmbedding_isResiduallyIn_of_mulEquiv`,
  `Group.IsResiduallyIn.of_isSubdirectEmbedding_isResiduallyIn`,
  `Group.isResiduallyIn_iff_exists_isSubdirectEmbedding_of_mulEquiv`,
  `Group.isResiduallyIn_iff_exists_isSubdirectEmbedding`.
- **Permanence properties**: `Group.IsResiduallyIn.of_subsingleton`,
  `Group.IsResiduallyIn.of_mem_of_mulEquiv`, `Group.IsResiduallyIn.of_mem`,
  `Group.IsResiduallyIn.of_mulEquiv_of_iso`, `Group.IsResiduallyIn.of_mulEquiv`,
  `Group.IsResiduallyIn.congr_of_mulEquiv`, `Group.IsResiduallyIn.congr`,
  `Group.IsResiduallyIn.mono`, `Group.IsResiduallyIn.of_injective_of_mulEquiv`,
  `Group.IsResiduallyIn.of_injective`, `Group.IsResiduallyIn.subgroup`,
  `Group.IsResiduallyIn.pi_of_mulEquiv`, `Group.IsResiduallyIn.pi`,
  `Group.IsResiduallyIn.prod_of_mulEquiv`, `Group.IsResiduallyIn.prod`.
- **Concrete `[Nontrivial]` witnesses**:
  `Group.isResiduallyIn_nonabelianFiniteSimpleClass_alternatingGroup_fin_five`,
  `Group.isResiduallyIn_finiteSimpleClass_alternatingGroup_fin_five`,
  `Group.isResiduallyIn_finiteSimpleClass_multiplicative_zmod_two`,
  `Group.not_isResiduallyIn_nonabelianFiniteSimpleClass_multiplicative_zmod_two`,
  `Group.not_isResiduallyIn_finiteSimpleClass_multiplicative_zmod_four`,
  `Group.witness_isResiduallyIn_separations`.
-/

@[expose] public section

open PaperLib

universe u

namespace Group

/-! ### 1. Definition and Basic Characterizations of `Group.IsResiduallyIn` -/

section DefinitionAndCharacterizations

/-- A group $G$ is *residually in $\mathfrak{C}$* (`Group.IsResiduallyIn ℭ G`) if every
non-identity element $g \neq 1$ avoids some normal subgroup $N \trianglelefteq G$ whose quotient
$G / N$ belongs to $\mathfrak{C}$. -/
def IsResiduallyIn (ℭ : GroupClass.{u}) (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), ℭ (G ⧸ N) ∧ g ∉ N

/-- Definitional equality unfolding `Group.IsResiduallyIn`. -/
theorem isResiduallyIn_def (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    IsResiduallyIn ℭ G =
      (∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), ℭ (G ⧸ N) ∧ g ∉ N) := rfl

/-- Characterization of `Group.IsResiduallyIn`: every $g \neq 1$ avoids a normal subgroup
$N \trianglelefteq G$ with $G / N \in \mathfrak{C}$. -/
@[simp, grind =]
theorem isResiduallyIn_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), ℭ (G ⧸ N) ∧ g ∉ N := Iff.rfl

/-- A group $G$ is residually in $\mathfrak{C}$ if and only if its $\mathfrak{C}$-residual
`formationResidual ℭ G` is trivial. -/
theorem isResiduallyIn_iff_formationResidual_eq_bot {ℭ : GroupClass.{u}} {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔ formationResidual ℭ G = ⊥ := by
  rw [isResiduallyIn_iff, Subgroup.eq_bot_iff_forall]
  simp_rw [mem_formationResidual_iff]
  constructor
  · intro h g hg
    by_contra hg1
    obtain ⟨N, _, hQ, hgN⟩ := h g hg1
    exact hgN (hg N hQ)
  · intro h g hg1
    by_contra! hno
    exact hg1 (h g fun N _ hQ ↦ hno N ‹_› hQ)

/-- If $\mathfrak{C}$ is closed under group isomorphisms, then $G$ is residually in $\mathfrak{C}$
if and only if every $g \neq 1$ survives under a surjective homomorphism onto some group in
$\mathfrak{C}$. -/
theorem isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (Q : Type u) (_ : Group Q) (_ : ℭ Q) (φ : G →* Q),
          Function.Surjective φ ∧ φ g ≠ 1 := by
  rw [isResiduallyIn_iff]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨N, _, hQ, hgN⟩ := h g hg
    refine ⟨G ⧸ N, inferInstance, hQ, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, ?_⟩
    rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  · obtain ⟨Q, _, hQ, φ, hφ_surj, hφg⟩ := h g hg
    exact ⟨φ.ker, inferInstance,
      hℭ (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm hQ,
      by simpa [MonoidHom.mem_ker] using hφg⟩

/-- If $\mathfrak{C}$ is an isomorphism-closed group class, then $G$ is residually in
$\mathfrak{C}$ if and only if every $g \neq 1$ survives under a surjective homomorphism onto some
group in $\mathfrak{C}$. -/
theorem isResiduallyIn_iff_forall_exists_surjective {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (Q : Type u) (_ : Group Q) (_ : ℭ Q) (φ : G →* Q),
          Function.Surjective φ ∧ φ g ≠ 1 :=
  isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv (fun e h ↦ hℭ.of_mulEquiv e h)

/-- If $\mathfrak{C}$ is closed under group isomorphisms and subgroups, then $G$ is residually in
$\mathfrak{C}$ if and only if every $g \neq 1$ survives under a homomorphism into some group in
$\mathfrak{C}$. -/
theorem isResiduallyIn_iff_forall_exists_hom_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    (hS : IsSubgroupClosed ℭ) {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∀ g : G, g ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : ℭ Q) (φ : G →* Q), φ g ≠ 1 := by
  rw [isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv hℭ]
  refine forall₂_congr fun g _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Q, _, hQ, φ, _, hφg⟩
    exact ⟨Q, inferInstance, hQ, φ, hφg⟩
  · rintro ⟨Q, _, hQ, φ, hφg⟩
    refine ⟨φ.range, inferInstance, isSubgroupClosed_iff.mp hS Q φ.range hQ, φ.rangeRestrict,
      φ.rangeRestrict_surjective, ?_⟩
    simpa [Subtype.ext_iff] using hφg

/-- If $\mathfrak{C}$ is an isomorphism- and subgroup-closed group class, then $G$ is residually
in $\mathfrak{C}$ if and only if every $g \neq 1$ survives under a homomorphism into some group in
$\mathfrak{C}$. -/
theorem isResiduallyIn_iff_forall_exists_hom {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (hS : IsSubgroupClosed ℭ) {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∀ g : G, g ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : ℭ Q) (φ : G →* Q), φ g ≠ 1 :=
  isResiduallyIn_iff_forall_exists_hom_of_mulEquiv (fun e h ↦ hℭ.of_mulEquiv e h) hS

end DefinitionAndCharacterizations

/-! ### 2. Finite, Finite Simple, and Nonabelian Finite Simple Group Classes -/

section FiniteAndSimpleClasses

/-- The group class of all finite groups in universe `u`. -/
def finiteClass : GroupClass.{u} := fun G _ ↦ Finite G

/-- Definitional equality unfolding `Group.finiteClass`. -/
theorem finiteClass_def : finiteClass.{u} = fun (G : Type u) [Group G] ↦ Finite G := rfl

/-- Membership in `Group.finiteClass` is finiteness of the group. -/
@[simp, grind =]
theorem finiteClass_apply (G : Type u) [Group G] : finiteClass G ↔ Finite G := Iff.rfl

/-- The class `Group.finiteClass` of finite groups is isomorphism-closed. -/
theorem isGroupClass_finiteClass : IsGroupClass finiteClass.{u} :=
  isGroupClass_iff.mpr
    ⟨fun G _ _ ↦ (finiteClass_apply G).mpr Finite.of_subsingleton,
      fun e hG ↦ (finiteClass_apply _).mpr
        (@Finite.of_equiv _ _ ((finiteClass_apply _).mp hG) e.toEquiv)⟩

/-- The class `Group.finiteClass` of finite groups is subgroup-closed. -/
theorem isSubgroupClosed_finiteClass : IsSubgroupClosed finiteClass.{u} :=
  isSubgroupClosed_iff.mpr fun G _ H hG ↦
    (finiteClass_apply H).mpr (@Subtype.finite G ((finiteClass_apply G).mp hG) _)

/-- The class `Group.finiteClass` of finite groups is quotient-closed. -/
theorem isQuotientClosed_finiteClass : IsQuotientClosed finiteClass.{u} :=
  isQuotientClosed_iff.mpr fun G _ N _ hG ↦ by
    have : Finite G := (finiteClass_apply G).mp hG
    exact (finiteClass_apply (G ⧸ N)).mpr (Finite.of_surjective _ (QuotientGroup.mk'_surjective N))

/-- The class `Group.finiteClass` of finite groups is $R_0$-closed. -/
theorem isSubdirectClosed_finiteClass : IsSubdirectClosed finiteClass.{u} :=
  isSubdirectClosed_iff.mpr fun G _ N₁ N₂ _ _ h₁ h₂ ↦ by
    have : Finite (G ⧸ N₁) := (finiteClass_apply (G ⧸ N₁)).mp h₁
    have : Finite (G ⧸ N₂) := (finiteClass_apply (G ⧸ N₂)).mp h₂
    have : N₁.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : N₂.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact (finiteClass_apply (G ⧸ (N₁ ⊓ N₂ : Subgroup G))).mpr
      Subgroup.finite_quotient_of_finiteIndex

/-- The class `Group.finiteClass` of finite groups is a formation. -/
theorem isFormation_finiteClass : IsFormation finiteClass.{u} :=
  isFormation_iff.mpr
    ⟨isGroupClass_finiteClass, isQuotientClosed_finiteClass, isSubdirectClosed_finiteClass⟩

/-- The group class of all finite simple groups in universe `u`. -/
def finiteSimpleClass : GroupClass.{u} := fun G _ ↦ Finite G ∧ IsSimpleGroup G

/-- Definitional equality unfolding `Group.finiteSimpleClass`. -/
theorem finiteSimpleClass_def :
    finiteSimpleClass.{u} = fun (G : Type u) [Group G] ↦ Finite G ∧ IsSimpleGroup G := rfl

/-- Membership in `Group.finiteSimpleClass` is finiteness together with simplicity. -/
@[simp, grind =]
theorem finiteSimpleClass_apply (G : Type u) [Group G] :
    finiteSimpleClass G ↔ Finite G ∧ IsSimpleGroup G := Iff.rfl

/-- `Group.finiteSimpleClass` is preserved by group isomorphisms. -/
theorem finiteSimpleClass_of_mulEquiv {G H : Type u} [Group G] [Group H] (e : G ≃* H)
    (hG : finiteSimpleClass G) : finiteSimpleClass H := by
  have : Finite G := hG.1
  have : IsSimpleGroup G := hG.2
  exact (finiteSimpleClass_apply H).mpr ⟨Finite.of_equiv _ e.toEquiv, e.symm.isSimpleGroup⟩

/-- Membership in `Group.finiteSimpleClass` is invariant under group isomorphisms. -/
theorem finiteSimpleClass_congr {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    finiteSimpleClass G ↔ finiteSimpleClass H :=
  ⟨finiteSimpleClass_of_mulEquiv e, finiteSimpleClass_of_mulEquiv e.symm⟩

/-- `Group.finiteSimpleClass` is not an `IsGroupClass` because simple groups are nontrivial. -/
theorem not_isGroupClass_finiteSimpleClass : ¬ IsGroupClass finiteSimpleClass.{u} := fun h ↦ by
  have hS := ((finiteSimpleClass_apply PUnit.{u + 1}).mp (h.of_subsingleton PUnit.{u + 1})).2
  have := hS.toNontrivial
  exact false_of_nontrivial_of_subsingleton PUnit.{u + 1}

/-- The group class of all nonabelian finite simple groups in universe `u`. -/
def nonabelianFiniteSimpleClass : GroupClass.{u} :=
  fun G _ ↦ Finite G ∧ IsNonabelianSimple G

/-- Definitional equality unfolding `Group.nonabelianFiniteSimpleClass`. -/
theorem nonabelianFiniteSimpleClass_def :
    nonabelianFiniteSimpleClass.{u} =
      fun (G : Type u) [Group G] ↦ Finite G ∧ IsNonabelianSimple G := rfl

/-- Membership in `Group.nonabelianFiniteSimpleClass` is finiteness together with nonabelian
simplicity. -/
@[simp, grind =]
theorem nonabelianFiniteSimpleClass_apply (G : Type u) [Group G] :
    nonabelianFiniteSimpleClass G ↔ Finite G ∧ IsNonabelianSimple G := Iff.rfl

/-- `Group.nonabelianFiniteSimpleClass` is preserved by group isomorphisms. -/
theorem nonabelianFiniteSimpleClass_of_mulEquiv {G H : Type u} [Group G] [Group H] (e : G ≃* H)
    (hG : nonabelianFiniteSimpleClass G) : nonabelianFiniteSimpleClass H := by
  have : Finite G := hG.1
  have : IsNonabelianSimple G := hG.2
  exact (nonabelianFiniteSimpleClass_apply H).mpr
    ⟨Finite.of_equiv _ e.toEquiv, IsNonabelianSimple.of_mulEquiv e⟩

/-- Membership in `Group.nonabelianFiniteSimpleClass` is invariant under group isomorphisms. -/
theorem nonabelianFiniteSimpleClass_congr {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    nonabelianFiniteSimpleClass G ↔ nonabelianFiniteSimpleClass H :=
  ⟨nonabelianFiniteSimpleClass_of_mulEquiv e, nonabelianFiniteSimpleClass_of_mulEquiv e.symm⟩

/-- `Group.nonabelianFiniteSimpleClass` is not an `IsGroupClass` because nonabelian simple groups
are nontrivial. -/
theorem not_isGroupClass_nonabelianFiniteSimpleClass :
    ¬ IsGroupClass nonabelianFiniteSimpleClass.{u} := fun h ↦ by
  have hS := ((nonabelianFiniteSimpleClass_apply PUnit.{u + 1}).mp
    (h.of_subsingleton PUnit.{u + 1})).2
  have := hS.toIsSimpleGroup.toNontrivial
  exact false_of_nontrivial_of_subsingleton PUnit.{u + 1}

/-- Every nonabelian finite simple group is a finite simple group. -/
theorem nonabelianFiniteSimpleClass_le_finiteSimpleClass :
    nonabelianFiniteSimpleClass.{u} ≤ finiteSimpleClass.{u} :=
  fun _ _ ⟨hFin, hS⟩ ↦ ⟨hFin, hS.toIsSimpleGroup⟩

/-- Every finite simple group is a finite group. -/
theorem finiteSimpleClass_le_finiteClass :
    finiteSimpleClass.{u} ≤ finiteClass.{u} :=
  fun _ _ ⟨hFin, _⟩ ↦ hFin

/-- A group $G$ is residually in `Group.finiteClass` if and only if $G$ is residually finite
(`Group.ResiduallyFinite G`). -/
theorem isResiduallyIn_finiteClass_iff_residuallyFinite {G : Type u} [Group G] :
    IsResiduallyIn finiteClass G ↔ ResiduallyFinite G := by
  rw [isResiduallyIn_iff, residuallyFinite_iff_exists_finiteIndex]
  refine forall₂_congr fun g _ ↦ ⟨?_, ?_⟩
  · rintro ⟨N, _, hFin, hgN⟩
    have : Finite (G ⧸ N) := (finiteClass_apply (G ⧸ N)).mp hFin
    exact ⟨N, Subgroup.finiteIndex_of_finite_quotient, hgN⟩
  · rintro ⟨H, hH_fi, hgH⟩
    refine ⟨H.normalCore, inferInstance, ?_, fun hgCore ↦ hgH (H.normalCore_le hgCore)⟩
    rw [finiteClass_apply]
    exact Subgroup.finite_quotient_of_finiteIndex

end FiniteAndSimpleClasses

/-! ### 3. Subdirect Embedding Criteria -/

section SubdirectCriteria

/-- If $e : G \to^* \prod_i Q_i$ is a subdirect embedding with $Q_i \in \mathfrak{C}$ for every
$i$, and $\mathfrak{C}$ is closed under group isomorphisms, then $G$ is residually in
$\mathfrak{C}$. -/
theorem IsResiduallyIn.of_isSubdirectEmbedding_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G : Type u} [Group G] {ι : Type*} {Q : ι → Type u} [∀ i, Group (Q i)]
    {e : G →* ∀ i, Q i} (he : e.IsSubdirectEmbedding) (hQ : ∀ i, ℭ (Q i)) :
    IsResiduallyIn ℭ G := by
  rw [isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv hℭ]
  intro g hg
  have heg : e g ≠ 1 := fun h1 ↦ hg (he.1 (h1.trans (map_one e).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heg
  exact ⟨Q i, inferInstance, hQ i, (Pi.evalMonoidHom Q i).comp e,
    (MonoidHom.isSubdirectEmbedding_iff.mp he).2 i, hi⟩

/-- If $e : G \to^* \prod_i Q_i$ is a subdirect embedding into a family of groups in an
isomorphism-closed group class $\mathfrak{C}$, then $G$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.of_isSubdirectEmbedding {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {ι : Type*} {Q : ι → Type u} [∀ i, Group (Q i)]
    {e : G →* ∀ i, Q i} (he : e.IsSubdirectEmbedding) (hQ : ∀ i, ℭ (Q i)) :
    IsResiduallyIn ℭ G :=
  IsResiduallyIn.of_isSubdirectEmbedding_of_mulEquiv (fun eq h ↦ hℭ.of_mulEquiv eq h) he hQ

/-- If $e : G \to^* \prod_i Q_i$ is a subdirect embedding and each $Q_i$ is residually in an
isomorphism-preserved class $\mathfrak{C}$, then $G$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.of_isSubdirectEmbedding_isResiduallyIn_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G : Type u} [Group G] {ι : Type*} {Q : ι → Type u} [∀ i, Group (Q i)]
    {e : G →* ∀ i, Q i} (he : e.IsSubdirectEmbedding) (hQ : ∀ i, IsResiduallyIn ℭ (Q i)) :
    IsResiduallyIn ℭ G := by
  rw [isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv hℭ]
  intro g hg
  have heg : e g ≠ 1 := fun h1 ↦ hg (he.1 (h1.trans (map_one e).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heg
  obtain ⟨N, _, hQN, hgiN⟩ := (isResiduallyIn_iff.mp (hQ i)) (e g i) hi
  let φ : G →* Q i ⧸ N := (QuotientGroup.mk' N).comp ((Pi.evalMonoidHom Q i).comp e)
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective N).comp ((MonoidHom.isSubdirectEmbedding_iff.mp he).2 i)
  refine ⟨Q i ⧸ N, inferInstance, hQN, φ, hφ_surj, ?_⟩
  simpa [φ, QuotientGroup.eq_one_iff] using hgiN

/-- If $e : G \to^* \prod_i Q_i$ is a subdirect embedding and each $Q_i$ is residually in an
isomorphism-closed group class $\mathfrak{C}$, then $G$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.of_isSubdirectEmbedding_isResiduallyIn {ℭ : GroupClass.{u}}
    (hℭ : IsGroupClass ℭ) {G : Type u} [Group G] {ι : Type*} {Q : ι → Type u}
    [∀ i, Group (Q i)] {e : G →* ∀ i, Q i} (he : e.IsSubdirectEmbedding)
    (hQ : ∀ i, IsResiduallyIn ℭ (Q i)) : IsResiduallyIn ℭ G :=
  IsResiduallyIn.of_isSubdirectEmbedding_isResiduallyIn_of_mulEquiv
    (fun eq h ↦ hℭ.of_mulEquiv eq h) he hQ

/-- **Birkhoff subdirect characterization**: for an isomorphism-preserved class $\mathfrak{C}$,
$G$ is residually in $\mathfrak{C}$ if and only if $G$ admits a subdirect embedding into a product
of groups in $\mathfrak{C}$. -/
theorem isResiduallyIn_iff_exists_isSubdirectEmbedding_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∃ (ι : Type u) (Q : ι → Type u) (_ : ∀ i, Group (Q i)) (e : G →* ∀ i, Q i),
        e.IsSubdirectEmbedding ∧ ∀ i, ℭ (Q i) := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, _, _, _, he, hQ⟩ ↦
    IsResiduallyIn.of_isSubdirectEmbedding_of_mulEquiv hℭ he hQ⟩
  let ι : Type u := {N : Subgroup G // ∃ (_ : N.Normal), ℭ (G ⧸ N)}
  let N : ι → Subgroup G := Subtype.val
  have hN_norm : ∀ i : ι, (N i).Normal := fun i ↦ i.2.choose
  have hiInf : (⨅ i : ι, N i) = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    by_contra hg1
    obtain ⟨M, hM_norm, hQM, hgM⟩ := (isResiduallyIn_iff.mp hG) g hg1
    exact hgM (Subgroup.mem_iInf.mp hg ⟨M, hM_norm, hQM⟩)
  refine ⟨ι, fun i ↦ G ⧸ N i, inferInstance, QuotientGroup.piMk' N,
    (QuotientGroup.isSubdirectEmbedding_piMk'_iff N).mpr hiInf, fun i ↦ i.2.choose_spec⟩

/-- **Birkhoff subdirect characterization**: for an isomorphism-closed group class $\mathfrak{C}$,
$G$ is residually in $\mathfrak{C}$ if and only if $G$ admits a subdirect embedding into a product
of groups in $\mathfrak{C}$. -/
theorem isResiduallyIn_iff_exists_isSubdirectEmbedding {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] :
    IsResiduallyIn ℭ G ↔
      ∃ (ι : Type u) (Q : ι → Type u) (_ : ∀ i, Group (Q i)) (e : G →* ∀ i, Q i),
        e.IsSubdirectEmbedding ∧ ∀ i, ℭ (Q i) :=
  isResiduallyIn_iff_exists_isSubdirectEmbedding_of_mulEquiv (fun eq h ↦ hℭ.of_mulEquiv eq h)

end SubdirectCriteria

/-! ### 4. Permanence Properties -/

section Permanence

/-- Every subsingleton group is residually in any group class $\mathfrak{C}$. -/
theorem IsResiduallyIn.of_subsingleton {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    [Subsingleton G] : IsResiduallyIn ℭ G :=
  fun g hg ↦ absurd (Subsingleton.elim g 1) hg

/-- Any group belonging to an isomorphism-preserved class $\mathfrak{C}$ is residually in
$\mathfrak{C}$. -/
theorem IsResiduallyIn.of_mem_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G : Type u} [Group G] (hG : ℭ G) : IsResiduallyIn ℭ G :=
  fun _ hg ↦ ⟨⊥, inferInstance, hℭ QuotientGroup.quotientBot.symm hG,
    by simpa [Subgroup.mem_bot] using hg⟩

/-- Any group belonging to an isomorphism-closed group class $\mathfrak{C}$ is residually in
$\mathfrak{C}$. -/
theorem IsResiduallyIn.of_mem {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] (hG : ℭ G) : IsResiduallyIn ℭ G :=
  IsResiduallyIn.of_mem_of_mulEquiv (fun eq h ↦ hℭ.of_mulEquiv eq h) hG

/-- Residual membership in an isomorphism-preserved class $\mathfrak{C}$ transfers along group
isomorphisms. -/
theorem IsResiduallyIn.of_mulEquiv_of_iso {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) (hG : IsResiduallyIn ℭ G) :
    IsResiduallyIn ℭ H := by
  intro h hh
  have hsh : e.symm h ≠ 1 := fun h1 ↦ hh (e.symm.injective (h1.trans (map_one e.symm).symm))
  obtain ⟨N, hN, hQ, hgN⟩ := hG (e.symm h) hsh
  have : (N.map e.toMonoidHom).Normal := hN.map e.toMonoidHom e.surjective
  refine ⟨N.map e.toMonoidHom, inferInstance,
    hℭ (QuotientGroup.congr N (N.map e.toMonoidHom) e rfl) hQ, ?_⟩
  rintro ⟨x, hxN, hxe⟩
  exact hgN (e.injective (hxe.trans (e.apply_symm_apply h).symm) ▸ hxN)

/-- Residual membership in an isomorphism-closed group class $\mathfrak{C}$ transfers along group
isomorphisms. -/
theorem IsResiduallyIn.of_mulEquiv {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) (hG : IsResiduallyIn ℭ G) :
    IsResiduallyIn ℭ H :=
  hG.of_mulEquiv_of_iso (fun eq h ↦ hℭ.of_mulEquiv eq h) e

/-- Residual membership in an isomorphism-preserved class $\mathfrak{C}$ is invariant under group
isomorphisms. -/
theorem IsResiduallyIn.congr_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    IsResiduallyIn ℭ G ↔ IsResiduallyIn ℭ H :=
  ⟨fun h ↦ h.of_mulEquiv_of_iso hℭ e, fun h ↦ h.of_mulEquiv_of_iso hℭ e.symm⟩

/-- Residual membership in an isomorphism-closed group class $\mathfrak{C}$ is invariant under
group isomorphisms. -/
theorem IsResiduallyIn.congr {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    IsResiduallyIn ℭ G ↔ IsResiduallyIn ℭ H :=
  ⟨fun h ↦ h.of_mulEquiv hℭ e, fun h ↦ h.of_mulEquiv hℭ e.symm⟩

/-- Residual membership is monotone with respect to group-class inclusion $\mathfrak{C}_1 \le
\mathfrak{C}_2$. -/
theorem IsResiduallyIn.mono {ℭ₁ ℭ₂ : GroupClass.{u}} (hle : ℭ₁ ≤ ℭ₂)
    {G : Type u} [Group G] (hG : IsResiduallyIn ℭ₁ G) : IsResiduallyIn ℭ₂ G :=
  fun g hg ↦
    let ⟨N, hN, hQ, hgN⟩ := hG g hg
    ⟨N, hN, hle (G ⧸ N) _ hQ, hgN⟩

/-- If $\mathfrak{C}$ is isomorphism-preserved and subgroup-closed, then residual membership pulls
back along injective group homomorphisms. -/
theorem IsResiduallyIn.of_injective_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    (hS : IsSubgroupClosed ℭ) {G H : Type u} [Group G] [Group H]
    (hH : IsResiduallyIn ℭ H) {f : G →* H} (hf : Function.Injective f) :
    IsResiduallyIn ℭ G := by
  intro g hg
  have hfg : f g ≠ 1 := fun h1 ↦ hg (hf (h1.trans (map_one f).symm))
  obtain ⟨N, _, hQN, hfgN⟩ := hH (f g) hfg
  let ψ : G →* H ⧸ N := (QuotientGroup.mk' N).comp f
  refine ⟨ψ.ker, inferInstance,
    hℭ (QuotientGroup.quotientKerEquivRange ψ).symm
      (isSubgroupClosed_iff.mp hS (H ⧸ N) ψ.range hQN), ?_⟩
  simpa [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff] using hfgN

/-- If $\mathfrak{C}$ is an isomorphism- and subgroup-closed group class, then residual membership
pulls back along injective group homomorphisms. -/
theorem IsResiduallyIn.of_injective {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (hS : IsSubgroupClosed ℭ) {G H : Type u} [Group G] [Group H]
    (hH : IsResiduallyIn ℭ H) {f : G →* H} (hf : Function.Injective f) :
    IsResiduallyIn ℭ G :=
  hH.of_injective_of_mulEquiv (fun eq h ↦ hℭ.of_mulEquiv eq h) hS hf

/-- If $\mathfrak{C}$ is an isomorphism- and subgroup-closed group class, then every subgroup of a
group residually in $\mathfrak{C}$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.subgroup {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (hS : IsSubgroupClosed ℭ) {G : Type u} [Group G] (hG : IsResiduallyIn ℭ G) (K : Subgroup G) :
    IsResiduallyIn ℭ K :=
  hG.of_injective hℭ hS K.subtype_injective

/-- Any indexed direct product of groups residually in an isomorphism-preserved class
$\mathfrak{C}$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.pi_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {ι : Type u} {F : ι → Type u} [∀ i, Group (F i)]
    (hF : ∀ i, IsResiduallyIn ℭ (F i)) : IsResiduallyIn ℭ (∀ i, F i) := by
  classical
  rw [isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv hℭ]
  intro f hf
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  obtain ⟨N, _, hQN, hfiN⟩ := (isResiduallyIn_iff.mp (hF i)) (f i) hi
  let φ : (∀ j, F j) →* F i ⧸ N := (QuotientGroup.mk' N).comp (Pi.evalMonoidHom F i)
  have heval_surj : Function.Surjective (Pi.evalMonoidHom F i) := fun x ↦
    ⟨fun j ↦ if h : j = i then h ▸ x else 1, by simp⟩
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective N).comp heval_surj
  refine ⟨F i ⧸ N, inferInstance, hQN, φ, hφ_surj, ?_⟩
  simpa [φ, QuotientGroup.eq_one_iff] using hfiN

/-- Any indexed direct product of groups residually in an isomorphism-closed group class
$\mathfrak{C}$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.pi {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {ι : Type u} {F : ι → Type u} [∀ i, Group (F i)]
    (hF : ∀ i, IsResiduallyIn ℭ (F i)) : IsResiduallyIn ℭ (∀ i, F i) :=
  IsResiduallyIn.pi_of_mulEquiv (fun eq h ↦ hℭ.of_mulEquiv eq h) hF

/-- The binary direct product of two groups residually in an isomorphism-preserved class
$\mathfrak{C}$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.prod_of_mulEquiv {ℭ : GroupClass.{u}}
    (hℭ : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G H : Type u} [Group G] [Group H]
    (hG : IsResiduallyIn ℭ G) (hH : IsResiduallyIn ℭ H) : IsResiduallyIn ℭ (G × H) := by
  rw [isResiduallyIn_iff_forall_exists_surjective_of_mulEquiv hℭ]
  rintro ⟨x, y⟩ hxy
  by_cases hx : x = 1
  · have hy : y ≠ 1 := fun h ↦ hxy (Prod.ext hx h)
    obtain ⟨N, _, hQN, hyN⟩ := (isResiduallyIn_iff.mp hH) y hy
    refine ⟨H ⧸ N, inferInstance, hQN, (QuotientGroup.mk' N).comp (MonoidHom.snd G H),
      (QuotientGroup.mk'_surjective N).comp Prod.snd_surjective, ?_⟩
    simpa [QuotientGroup.eq_one_iff] using hyN
  · obtain ⟨N, _, hQN, hxN⟩ := (isResiduallyIn_iff.mp hG) x hx
    refine ⟨G ⧸ N, inferInstance, hQN, (QuotientGroup.mk' N).comp (MonoidHom.fst G H),
      (QuotientGroup.mk'_surjective N).comp Prod.fst_surjective, ?_⟩
    simpa [QuotientGroup.eq_one_iff] using hxN

/-- The binary direct product of two groups residually in an isomorphism-closed group class
$\mathfrak{C}$ is residually in $\mathfrak{C}$. -/
theorem IsResiduallyIn.prod {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H]
    (hG : IsResiduallyIn ℭ G) (hH : IsResiduallyIn ℭ H) : IsResiduallyIn ℭ (G × H) :=
  hG.prod_of_mulEquiv (fun eq h ↦ hℭ.of_mulEquiv eq h) hH

end Permanence

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- The alternating group $A_5$ is residually in `Group.nonabelianFiniteSimpleClass`. -/
theorem isResiduallyIn_nonabelianFiniteSimpleClass_alternatingGroup_fin_five :
    IsResiduallyIn nonabelianFiniteSimpleClass (alternatingGroup (Fin 5)) :=
  IsResiduallyIn.of_mem_of_mulEquiv nonabelianFiniteSimpleClass_of_mulEquiv
    ((nonabelianFiniteSimpleClass_apply _).mpr ⟨inferInstance, inferInstance⟩)

/-- The alternating group $A_5$ is residually in `Group.finiteSimpleClass`. -/
theorem isResiduallyIn_finiteSimpleClass_alternatingGroup_fin_five :
    IsResiduallyIn finiteSimpleClass (alternatingGroup (Fin 5)) :=
  isResiduallyIn_nonabelianFiniteSimpleClass_alternatingGroup_fin_five.mono
    nonabelianFiniteSimpleClass_le_finiteSimpleClass

/-- $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is residually in
`Group.finiteSimpleClass`. -/
theorem isResiduallyIn_finiteSimpleClass_multiplicative_zmod_two :
    IsResiduallyIn finiteSimpleClass (Multiplicative (ZMod 2)) :=
  IsResiduallyIn.of_mem_of_mulEquiv finiteSimpleClass_of_mulEquiv
    ((finiteSimpleClass_apply _).mpr
      ⟨inferInstance, isPrimeCyclicSimple_multiplicative_zmod_two.isSimpleGroup⟩)

/-- $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not residually in
`Group.nonabelianFiniteSimpleClass`. -/
theorem not_isResiduallyIn_nonabelianFiniteSimpleClass_multiplicative_zmod_two :
    ¬ IsResiduallyIn nonabelianFiniteSimpleClass (Multiplicative (ZMod 2)) := by
  intro h
  obtain ⟨N, hN, hQ, _⟩ := (isResiduallyIn_iff.mp h) (Multiplicative.ofAdd (1 : ZMod 2)) (by decide)
  have hNA := ((nonabelianFiniteSimpleClass_apply _).mp hQ).2
  exact hNA.not_isMulCommutative inferInstance

/-- $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ is finite and residually finite, yet not
residually in `Group.finiteSimpleClass`. -/
theorem not_isResiduallyIn_finiteSimpleClass_multiplicative_zmod_four :
    ¬ IsResiduallyIn finiteSimpleClass (Multiplicative (ZMod 4)) := by
  intro h
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)
  have hg1 : g ≠ 1 := by decide
  obtain ⟨N, hN, hQ, hgN⟩ := (isResiduallyIn_iff.mp h) g hg1
  have hS : IsSimpleGroup (Multiplicative (ZMod 4) ⧸ N) := ((finiteSimpleClass_apply _).mp hQ).2
  rcases eq_or_ne N ⊥ with rfl | hN_ne
  · let K : Subgroup (Multiplicative (ZMod 4) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 4)))) :=
      Subgroup.zpowers (g : Multiplicative (ZMod 4) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 4))))
    have hK_norm : K.Normal := Subgroup.normal_of_isMulCommutative K
    rcases hS.eq_bot_or_eq_top_of_normal K with hbot | htop
    · have hmem : (g : Multiplicative (ZMod 4) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 4)))) ∈ K :=
        Subgroup.mem_zpowers _
      rw [hbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hmem
      exact hgN hmem
    · have h1 : (QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 4)) :
          Multiplicative (ZMod 4) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 4)))) ∈ K :=
        htop.symm ▸ Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
      have hpow : g ^ k = Multiplicative.ofAdd (1 : ZMod 4) := by
        rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_bot] at hk
        exact inv_mul_eq_one.mp hk
      have hsq : g ^ (2 : ℤ) = 1 := by decide
      have hpow2 : g ^ k = g ^ (k % 2) := by
        conv_lhs => rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul, hsq, one_zpow,
          one_mul]
      rw [hpow2] at hpow
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk0 | hk1
      · rw [hk0, zpow_zero] at hpow; exact absurd hpow (by decide)
      · rw [hk1, zpow_one] at hpow; exact absurd hpow (by decide)
  · obtain ⟨x, hxN, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hN_ne
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases a
    · exact absurd rfl hx1
    · exact hgN <| (by decide :
        Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = g) ▸ N.mul_mem hxN hxN
    · exact hgN hxN
    · exact hgN <| (by decide :
        Multiplicative.ofAdd (3 : ZMod 4) * Multiplicative.ofAdd 3 = g) ▸ N.mul_mem hxN hxN

/-- Bundled `[Nontrivial]` separation witnesses for `Group.IsResiduallyIn` on $A_5$, $C_2$, and
$C_4$. -/
theorem witness_isResiduallyIn_separations :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      IsResiduallyIn nonabelianFiniteSimpleClass (alternatingGroup (Fin 5)) ∧
      IsResiduallyIn finiteSimpleClass (alternatingGroup (Fin 5)) ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      IsResiduallyIn finiteSimpleClass (Multiplicative (ZMod 2)) ∧
      ¬ IsResiduallyIn nonabelianFiniteSimpleClass (Multiplicative (ZMod 2)) ∧
      Nontrivial (Multiplicative (ZMod 4)) ∧
      Finite (Multiplicative (ZMod 4)) ∧
      ResiduallyFinite (Multiplicative (ZMod 4)) ∧
      ¬ IsResiduallyIn finiteSimpleClass (Multiplicative (ZMod 4)) :=
  ⟨inferInstance, isResiduallyIn_nonabelianFiniteSimpleClass_alternatingGroup_fin_five,
    isResiduallyIn_finiteSimpleClass_alternatingGroup_fin_five,
    inferInstance, isResiduallyIn_finiteSimpleClass_multiplicative_zmod_two,
    not_isResiduallyIn_nonabelianFiniteSimpleClass_multiplicative_zmod_two,
    ⟨Multiplicative.ofAdd (0 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 4), by decide⟩,
    inferInstance, inferInstance,
    not_isResiduallyIn_finiteSimpleClass_multiplicative_zmod_four⟩

end ConcreteWitnesses

end Group
