module

public import PaperLib.GroupTheory.Subgroup.Radical.Defs
public import Mathlib.CategoryTheory.Adjunction.Unique

import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Ordinal.Family

/-!
# Coreflection Orthogonality, Group Socles and Radicals, and Transfinite Radical Chains

This module develops the foundational structural properties of categorical coreflections, group
$A$-socles, group $A$-radicals, the transfinite ordinal radical chain, and their $R$-module
analogues from `PaperLib.GroupTheory.Subgroup.Radical.Defs`:
1. Uniqueness of coreflections via counit compatibility, mutual $\mathrm{Hom}$-orthogonality of
   $(F, \eta)$-colocal objects and $F$-colocal equivalences, and comparison of isomorphism-closed
   coreflective full subcategories via counit-compatible natural transformations.
2. Functoriality, idempotence, and triviality criteria for $S_A H$, monotonicity of relative socles,
   and equivalence of the family socle $S_{\mathcal{A}} H$ with the free-product socle.
3. Functoriality, idempotence, quotient triviality, and extension closure of $T_A H$.
4. Monotonicity, ordinal stabilization, and the supremum identity
   $T_A H = \bigsqcup_\alpha T^\alpha_A(H)$ for the transfinite $A$-radical chain.
5. Universal factorization, functoriality, idempotence, and extension closure for $R$-module
   $A$-socles $S_A M$ and $A$-radicals $T_A M$.

## Main declarations

- `CategoryTheory.eq_rightAdjointUniq_hom_of_counit`,
  `CategoryTheory.Functor.isColocalObj_iff_forall_bijective`,
  `CategoryTheory.isColocalEquiv_iff_forall_bijective`,
  `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE_counit`,
  `CategoryTheory.ObjectProperty.eq_coreflectionNatTransOfLE_of_counit`,
  `CategoryTheory.ObjectProperty.le_iff_exists_counit_comp_eq`
- `Subgroup.map_groupSocle_le`, `Subgroup.map_groupSocle_eq_of_comp_surjective`,
  `Subgroup.map_groupSocle_eq_of_range_le`, `Subgroup.groupSocle_self`,
  `Subgroup.groupSocle_groupSocle`, `Subgroup.groupSocle_eq_bot_iff`,
  `Subgroup.familySocle_eq_groupSocle_coprodI`
- `Subgroup.groupSocle_le_groupRadical`, `Subgroup.groupRadical_eq_bot_iff`,
  `Subgroup.tfae_groupSocle_eq_bot`, `Subgroup.groupRadical_self`,
  `Subgroup.groupRadical_quotient_groupRadical`, `Subgroup.map_groupRadical_le`,
  `Subgroup.groupRadical_groupRadical`, `Subgroup.groupRadical_eq_top_of_extension`
- `Subgroup.groupRadicalChain_le_add_one`, `Subgroup.groupRadicalChain_mono`,
  `Subgroup.exists_groupRadicalChain_add_one_eq`, `Subgroup.groupRadicalChain_le_groupRadical`,
  `Subgroup.groupRadical_eq_iSup_groupRadicalChain`
- `Submodule.map_moduleSocle_le`, `Submodule.moduleSocleHomEquiv`,
  `Submodule.moduleSocle_moduleSocle`, `Submodule.moduleSocle_eq_bot_iff`,
  `Submodule.subsingleton_quotient_moduleRadical`, `Submodule.eq_moduleRadical_iff`,
  `Submodule.moduleSocle_le_moduleRadical`, `Submodule.tfae_moduleSocle_eq_bot`,
  `Submodule.map_moduleRadical_le`, `Submodule.moduleRadical_moduleRadical`,
  `Submodule.moduleRadical_eq_top_of_extension`
-/

@[expose] public section

section CoreflectionOrthogonality

namespace CategoryTheory

open Category CategoryTheory.Functor Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Any natural transformation $\tau : F_1 \Rightarrow F_2$ between right adjoints to a
functor $L : D \to C$ that commutes with the counits ($\eta_2 \circ (L \star \tau) = \eta_1$)
is equal to the canonical isomorphism `CategoryTheory.Adjunction.rightAdjointUniq`. -/
theorem eq_rightAdjointUniq_hom_of_counit {L : D ⥤ C} {F₁ F₂ : C ⥤ D}
    (adj₁ : L ⊣ F₁) (adj₂ : L ⊣ F₂) (τ : F₁ ⟶ F₂)
    (hτ : whiskerRight τ L ≫ adj₂.counit = adj₁.counit) :
    τ = (Adjunction.rightAdjointUniq adj₁ adj₂).hom := by
  ext X
  apply (adj₂.homEquiv (F₁.obj X) X).symm.injective
  have h1 : (adj₂.homEquiv (F₁.obj X) X).symm (τ.app X) = adj₁.counit.app X := by
    rw [Adjunction.homEquiv_counit]
    exact congr_app hτ X
  rw [h1, (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adj₁ adj₂ X).symm]

/-- Mutual $\mathrm{Hom}$-orthogonality for colocal objects: for a coreflection
$\mathrm{adj} : L \dashv F$ with $L$ fully faithful, an object $Z \in C$ is $F$-colocal if and only
if for every $F$-colocal equivalence $f : X \longrightarrow Y$, postcomposition with $f$ is a
bijection $\mathrm{Hom}_C(Z, X) \longrightarrow \mathrm{Hom}_C(Z, Y)$. -/
theorem Functor.isColocalObj_iff_forall_bijective {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [L.Full] [L.Faithful] (Z : C) :
    Functor.IsColocalObj L F adj.counit Z ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsColocalEquiv F f →
        Function.Bijective (fun g : Z ⟶ X ↦ g ≫ f) := by
  constructor
  · intro hZ X Y f hf
    exact hZ.bijective_postcomp_of_isColocalEquiv adj hf
  · intro h
    have hbij := h (adj.counit.app Z) (isColocalEquiv_counit_app adj Z)
    obtain ⟨s, hs⟩ := hbij.2 (𝟙 Z)
    have hbijL := (Functor.isColocalObj_obj adj Z).bijective_postcomp_of_isColocalEquiv adj
      (isColocalEquiv_counit_app adj Z)
    have hsec : adj.counit.app Z ≫ s = 𝟙 (L.obj (F.obj Z)) := by
      apply hbijL.1
      simp [Category.assoc, hs]
    rw [Functor.isColocalObj_iff]
    exact ⟨s, hsec, hs⟩

/-- Mutual $\mathrm{Hom}$-orthogonality for colocal equivalences: for a coreflection
$\mathrm{adj} : L \dashv F$ with $L$ fully faithful, a morphism $f : X \longrightarrow Y$ in $C$ is
an $F$-colocal equivalence if and only if for every $F$-colocal object $Z \in C$, postcomposition
with $f$ is a bijection $\mathrm{Hom}_C(Z, X) \longrightarrow \mathrm{Hom}_C(Z, Y)$. -/
theorem isColocalEquiv_iff_forall_bijective {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [L.Full] [L.Faithful] {X Y : C} (f : X ⟶ Y) :
    IsColocalEquiv F f ↔
      ∀ (Z : C), Functor.IsColocalObj L F adj.counit Z →
        Function.Bijective (fun g : Z ⟶ X ↦ g ≫ f) := by
  constructor
  · intro hf Z hZ
    exact hZ.bijective_postcomp_of_isColocalEquiv adj hf
  · intro h
    rw [isColocalEquiv_iff, ← ObjectProperty.isColocal_iff_isIso_map adj f]
    rintro Z ⟨W, rfl⟩
    exact h (L.obj W) (Functor.isColocalObj_L_obj adj W)

namespace ObjectProperty

/-- The canonical natural transformation `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`
commutes with the counits of the two coreflections: $\eta_2 \circ \tau_h = \eta_1$. -/
@[reassoc (attr := simp)]
theorem coreflectionNatTransOfLE_counit {P₁ P₂ : ObjectProperty C}
    [Coreflective P₁.ι] [Coreflective P₂.ι] (h : P₁ ≤ P₂) :
    coreflectionNatTransOfLE h ≫ (coreflectorAdjunction P₂.ι).counit =
      (coreflectorAdjunction P₁.ι).counit := by
  ext X
  simp only [NatTrans.comp_app, coreflectionNatTransOfLE_app]
  exact ((coreflectorAdjunction P₂.ι).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

/-- Componentwise compatibility of `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE` with
the coreflection counits at an object $X$. -/
@[reassoc]
theorem coreflectionNatTransOfLE_counit_app {P₁ P₂ : ObjectProperty C}
    [Coreflective P₁.ι] [Coreflective P₂.ι] (h : P₁ ≤ P₂) (X : C) :
    (coreflectionNatTransOfLE h).app X ≫ (coreflectorAdjunction P₂.ι).counit.app X =
      (coreflectorAdjunction P₁.ι).counit.app X :=
  congr_app (coreflectionNatTransOfLE_counit h) X

/-- Any natural transformation
$\tau : P_1.\iota \circ \mathrm{coreflector}(P_1.\iota) \Rightarrow
P_2.\iota \circ \mathrm{coreflector}(P_2.\iota)$ commuting with the counits ($\eta_2 \circ \tau =
\eta_1$) equals `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`. -/
theorem eq_coreflectionNatTransOfLE_of_counit {P₁ P₂ : ObjectProperty C}
    [Coreflective P₁.ι] [Coreflective P₂.ι] (h : P₁ ≤ P₂)
    (τ : coreflector P₁.ι ⋙ P₁.ι ⟶ coreflector P₂.ι ⋙ P₂.ι)
    (hτ : τ ≫ (coreflectorAdjunction P₂.ι).counit = (coreflectorAdjunction P₁.ι).counit) :
    τ = coreflectionNatTransOfLE h := by
  ext X
  have hcoloc : Functor.IsColocalObj P₂.ι (coreflector P₂.ι) (coreflectorAdjunction P₂.ι).counit
      (P₁.ι.obj ((coreflector P₁.ι).obj X)) := by
    rw [Functor.isColocalObj_iff_mem_essImage (coreflectorAdjunction P₂.ι)]
    exact ⟨(P₁.ιOfLE h).obj ((coreflector P₁.ι).obj X), ⟨Iso.refl _⟩⟩
  apply (hcoloc.bijective_postcomp_of_isColocalEquiv (coreflectorAdjunction P₂.ι)
    (isColocalEquiv_counit_app (coreflectorAdjunction P₂.ι) X)).1
  dsimp only
  have h1 := congr_app hτ X
  simp only [NatTrans.comp_app] at h1
  rw [h1, coreflectionNatTransOfLE_counit_app h X]

/-- If there exists a natural transformation between the coreflector endofunctors of two
coreflective object properties $P_1, P_2$ (with $P_2$ closed under isomorphisms) that commutes with
the counits, then $P_1 \le P_2$. -/
theorem le_of_counit_comp_eq {P₁ P₂ : ObjectProperty C}
    [P₂.IsClosedUnderIsomorphisms] [Coreflective P₁.ι] [Coreflective P₂.ι]
    (τ : coreflector P₁.ι ⋙ P₁.ι ⟶ coreflector P₂.ι ⋙ P₂.ι)
    (hτ : τ ≫ (coreflectorAdjunction P₂.ι).counit = (coreflectorAdjunction P₁.ι).counit) :
    P₁ ≤ P₂ := by
  intro X hX
  have hmem₁ : P₁.ι.essImage X := ⟨⟨X, hX⟩, ⟨Iso.refl X⟩⟩
  have : IsIso ((coreflectorAdjunction P₁.ι).counit.app X) :=
    Functor.essImage.counit_isIso hmem₁
  have : IsSplitEpi ((coreflectorAdjunction P₂.ι).counit.app X) :=
    IsSplitEpi.mk' ⟨inv ((coreflectorAdjunction P₁.ι).counit.app X) ≫ τ.app X, by
      rw [Category.assoc, ← NatTrans.comp_app, hτ, IsIso.inv_hom_id]⟩
  have hmem₂ : P₂.ι.essImage X := mem_essImage_of_counit_isSplitEpi
  rcases hmem₂ with ⟨Y, ⟨e⟩⟩
  exact P₂.prop_of_iso e Y.property

/-- Two coreflective object properties $P_1, P_2 : \mathrm{ObjectProperty}\,C$ (with $P_2$ closed
under isomorphisms) satisfy $P_1 \le P_2$ if and only if there exists a natural transformation
between their coreflector endofunctors commuting with the counits. -/
theorem le_iff_exists_counit_comp_eq (P₁ P₂ : ObjectProperty C)
    [P₂.IsClosedUnderIsomorphisms] [Coreflective P₁.ι] [Coreflective P₂.ι] :
    P₁ ≤ P₂ ↔ ∃ τ : coreflector P₁.ι ⋙ P₁.ι ⟶ coreflector P₂.ι ⋙ P₂.ι,
      τ ≫ (coreflectorAdjunction P₂.ι).counit = (coreflectorAdjunction P₁.ι).counit :=
  ⟨fun h ↦ ⟨coreflectionNatTransOfLE h, coreflectionNatTransOfLE_counit h⟩,
    fun ⟨τ, hτ⟩ ↦ le_of_counit_comp_eq τ hτ⟩

end ObjectProperty

end CategoryTheory

end CoreflectionOrthogonality

section GroupSocleProperties

namespace Subgroup

universe u v w

variable (A : Type u) [Group A] {H : Type v} [Group H] {G : Type w} [Group G]

/-- Any group homomorphism $\varphi : H \to^* G$ maps the $A$-socle of $H$ into the $A$-socle of
$G$. -/
theorem map_groupSocle_le (φ : H →* G) :
    (groupSocle A H).map φ ≤ groupSocle A G := by
  rw [groupSocle_def, Subgroup.map_iSup, iSup_le_iff]
  intro f
  rw [← MonoidHom.range_comp]
  exact le_groupSocle A G (φ.comp f)

/-- If postcomposition with $\varphi : H \to^* G$ is surjective on $\mathrm{Hom}(A, -)$, then
$\varphi(S_A H) = S_A G$. -/
theorem map_groupSocle_eq_of_comp_surjective {φ : H →* G}
    (hφ : Function.Surjective (fun f : A →* H ↦ φ.comp f)) :
    (groupSocle A H).map φ = groupSocle A G := by
  apply le_antisymm (map_groupSocle_le A φ)
  rw [groupSocle_def, iSup_le_iff]
  intro g
  obtain ⟨f, rfl⟩ := hφ g
  rw [MonoidHom.range_comp]
  exact Subgroup.map_mono (le_groupSocle A H f)

/-- If $\varphi : H \to^* G$ is injective and $S_A G \le \mathrm{range}(\varphi)$, then
$\varphi(S_A H) = S_A G$. -/
theorem map_groupSocle_eq_of_range_le {φ : H →* G}
    (hφ : groupSocle A G ≤ φ.range) (hinj : Function.Injective φ) :
    (groupSocle A H).map φ = groupSocle A G := by
  refine map_groupSocle_eq_of_comp_surjective A (fun f ↦ ?_)
  have hfr : f.range ≤ φ.range := (le_groupSocle A G f).trans hφ
  let e : H ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun x y hxy ↦ hinj (Subtype.ext_iff.mp hxy), φ.rangeRestrict_surjective⟩
  refine ⟨e.symm.toMonoidHom.comp (f.codRestrict φ.range (fun a ↦ hfr ⟨a, rfl⟩)), ?_⟩
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict φ.range (fun b ↦ hfr ⟨b, rfl⟩) a))

/-- The $A$-socle of $A$ itself is the whole group $\top$. -/
@[simp, grind =]
theorem groupSocle_self : groupSocle A A = ⊤ := by
  rw [eq_top_iff]
  intro a _
  exact apply_mem_groupSocle A A (MonoidHom.id A) a

variable (H)

/-- The $A$-socle is idempotent: $S_A(S_A H) = \top$. -/
@[simp, grind =]
theorem groupSocle_groupSocle : groupSocle A (groupSocle A H) = ⊤ := by
  apply Subgroup.map_injective (groupSocle A H).subtype_injective
  rw [map_groupSocle_eq_of_comp_surjective A (groupSocleHomEquiv A H).surjective,
    Subgroup.map_top, MonoidHom.range_eq_map, Subgroup.map_top]
  exact (groupSocle A H).range_subtype.symm

/-- The $A$-socle $S_A H$ is trivial if and only if $\mathrm{Hom}(A, H)$ is a subsingleton. -/
theorem groupSocle_eq_bot_iff :
    groupSocle A H = ⊥ ↔ Subsingleton (A →* H) := by
  rw [groupSocle_def, iSup_eq_bot, subsingleton_iff_forall_eq 1]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · ext a
    have ha : f a ∈ f.range := ⟨a, rfl⟩
    rw [h f] at ha
    exact ha
  · rw [h f]
    exact MonoidHom.range_one

/-- Monotonicity of `Subgroup.relativeGroupSocle` with respect to the predicate $Q$ on
homomorphisms $A \to^* H$. -/
theorem relativeGroupSocle_mono {Q₁ Q₂ : (A →* H) → Prop} (h : ∀ f, Q₁ f → Q₂ f) :
    relativeGroupSocle A H Q₁ ≤ relativeGroupSocle A H Q₂ :=
  iSup₂_le (fun f hf ↦ le_iSup₂_of_le f (h f hf) le_rfl)

/-- When the predicate $Q$ is identically false, `Subgroup.relativeGroupSocle` is $\bot$. -/
@[simp, grind =]
theorem relativeGroupSocle_bot :
    relativeGroupSocle A H (fun _ ↦ False) = ⊥ := by
  simp [relativeGroupSocle_def]

/-- Each constituent socle $S_{\mathcal{A}_i} H$ (`Subgroup.groupSocle`) is contained in
$S_{\mathcal{A}} H$ (`Subgroup.familySocle`). -/
theorem groupSocle_le_familySocle {ι : Type w} (𝒜 : ι → Type u) [∀ i, Group (𝒜 i)] (i : ι) :
    groupSocle (𝒜 i) H ≤ familySocle 𝒜 H :=
  le_iSup (fun j ↦ groupSocle (𝒜 j) H) i

/-- The family socle $S_{\mathcal{A}} H$ (`Subgroup.familySocle`) is contained in $K$ if and only
if $S_{\mathcal{A}_i} H \le K$ (`Subgroup.groupSocle`) for all $i \in \iota$. -/
theorem familySocle_le_iff {ι : Type w} (𝒜 : ι → Type u) [∀ i, Group (𝒜 i)] {K : Subgroup H} :
    familySocle 𝒜 H ≤ K ↔ ∀ i, groupSocle (𝒜 i) H ≤ K :=
  iSup_le_iff

/- Normal subgroup instance on `familySocle 𝒜 H`: safe as a global instance because the head symbol
is `Subgroup.familySocle`. -/
/-- For any indexed family of groups $\mathcal{A}$, $S_{\mathcal{A}} H$ (`Subgroup.familySocle`)
is a normal subgroup of $H$. -/
instance instNormalFamilySocle {ι : Type w} (𝒜 : ι → Type u) [∀ i, Group (𝒜 i)] :
    (familySocle 𝒜 H).Normal := by
  rw [familySocle_def]
  infer_instance

/-- The family socle with respect to $\mathcal{A} = (\mathcal{A}_i)_{i \in \iota}$ coincides with
the single-group socle with respect to the free product $\bigstar_{i \in \iota} \mathcal{A}_i$. -/
theorem familySocle_eq_groupSocle_coprodI {ι : Type w} (𝒜 : ι → Type u) [∀ i, Group (𝒜 i)] :
    familySocle 𝒜 H = groupSocle (Monoid.CoprodI 𝒜) H := by
  apply le_antisymm
  · rw [familySocle_le_iff]
    intro i
    rw [groupSocle_le_iff]
    intro f
    classical
    let fi : ∀ j, 𝒜 j →* H := fun j ↦ if h : j = i then h ▸ f else 1
    have hcomp : (Monoid.CoprodI.lift fi).comp Monoid.CoprodI.of = f := by
      rw [Monoid.CoprodI.lift_comp_of]
      simp [fi]
    rw [← hcomp, MonoidHom.range_comp]
    exact (Subgroup.map_le_range _ _).trans (le_groupSocle (Monoid.CoprodI 𝒜) H _)
  · rw [groupSocle_le_iff]
    intro F
    have heq : F = Monoid.CoprodI.lift (fun i ↦ F.comp Monoid.CoprodI.of) :=
      (Monoid.CoprodI.lift_comp_of' F).symm
    rw [heq, Monoid.CoprodI.range_eq_iSup, iSup_le_iff]
    intro i
    exact (le_groupSocle (𝒜 i) H (F.comp Monoid.CoprodI.of)).trans
      (groupSocle_le_familySocle H 𝒜 i)

end Subgroup

end GroupSocleProperties

section GroupRadicalBasic

namespace Subgroup

universe u v

variable (A : Type u) [Group A] (H : Type v) [Group H]

/-- The $A$-socle $S_A H$ is contained in the $A$-radical $T_A H$. -/
theorem groupSocle_le_groupRadical : groupSocle A H ≤ groupRadical A H := by
  rw [le_groupRadical_iff]
  intro N _ hsub
  exact groupSocle_le_of_subsingleton_quotient A H N hsub

/-- The $A$-radical $T_A H$ is trivial if and only if $\mathrm{Hom}(A, H)$ is a subsingleton. -/
theorem groupRadical_eq_bot_iff :
    groupRadical A H = ⊥ ↔ Subsingleton (A →* H) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← groupSocle_eq_bot_iff, ← le_bot_iff, ← h]
    exact groupSocle_le_groupRadical A H
  · rw [← le_bot_iff]
    have hsub : Subsingleton (A →* H ⧸ (⊥ : Subgroup H)) := by
      let e : H ⧸ (⊥ : Subgroup H) ≃* H := QuotientGroup.quotientBot
      refine ⟨fun f₁ f₂ ↦ ?_⟩
      have heq : e.toMonoidHom.comp f₁ = e.toMonoidHom.comp f₂ := Subsingleton.elim _ _
      ext a
      exact e.injective (DFunLike.congr_fun heq a)
    exact groupRadical_le_of_subsingleton A H ⊥ hsub

/-- The $A$-radical $T_A H$ is trivial if and only if the $A$-socle $S_A H$ is trivial. -/
theorem groupRadical_eq_bot_iff_groupSocle_eq_bot :
    groupRadical A H = ⊥ ↔ groupSocle A H = ⊥ :=
  (groupRadical_eq_bot_iff A H).trans (groupSocle_eq_bot_iff A H).symm

/-- For any groups $A$ and $H$, the following are equivalent:
1. $T_A H = \bot$ (`Subgroup.groupRadical`);
2. $\mathrm{Hom}(A, H)$ is a subsingleton;
3. $S_A H = \bot$ (`Subgroup.groupSocle`). -/
theorem tfae_groupSocle_eq_bot :
    List.TFAE [groupRadical A H = ⊥, Subsingleton (A →* H), groupSocle A H = ⊥] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false,
    groupRadical_eq_bot_iff A H, groupSocle_eq_bot_iff A H]
  rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> exact Iff.rfl

end Subgroup

end GroupRadicalBasic

section GroupRadicalProperties

namespace Subgroup

universe u v w

variable (A : Type u) [Group A]

/-- The $A$-radical of $A$ itself is the whole group $\top$. -/
@[simp, grind =]
theorem groupRadical_self : groupRadical A A = ⊤ :=
  top_unique ((groupSocle_self A).symm.trans_le (groupSocle_le_groupRadical A A))

variable (H : Type v) [Group H]

/-- The $A$-radical of the quotient $H / T_A H$ is trivial. -/
@[simp]
theorem groupRadical_quotient_groupRadical :
    groupRadical A (H ⧸ groupRadical A H) = ⊥ :=
  (groupRadical_eq_bot_iff A _).mpr (subsingleton_quotient_groupRadical A H)

variable {H} {G : Type w} [Group G]

/-- Any group homomorphism $\varphi : H \to^* G$ maps the $A$-radical of $H$ into the $A$-radical
of $G$. -/
theorem map_groupRadical_le (φ : H →* G) :
    (groupRadical A H).map φ ≤ groupRadical A G := by
  rw [Subgroup.map_le_iff_le_comap]
  have : ((groupRadical A G).comap φ).Normal := Subgroup.Normal.comap inferInstance φ
  apply groupRadical_le_of_subsingleton A H ((groupRadical A G).comap φ)
  let ψ : H ⧸ (groupRadical A G).comap φ →* G ⧸ groupRadical A G :=
    QuotientGroup.map ((groupRadical A G).comap φ) (groupRadical A G) φ le_rfl
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  have heq : ψ.comp f₁ = ψ.comp f₂ :=
    @Subsingleton.elim _ (subsingleton_quotient_groupRadical A G) _ _
  ext a
  exact hinj (DFunLike.congr_fun heq a)

variable (H)

/-- For any normal subgroup $K \trianglelefteq H$, the image of $T_A K$ in $H$ is a normal subgroup
of $H$. -/
theorem normal_map_groupRadical (K : Subgroup H) [hK : K.Normal] :
    ((groupRadical A K).map K.subtype).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rcases hx with ⟨k, hk, rfl⟩
  let conjK : K →* K :=
    { toFun := fun y ↦ ⟨g * y.1 * g⁻¹, hK.conj_mem y.1 y.2 g⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp [mul_assoc] }
  exact ⟨conjK k, map_groupRadical_le A conjK ⟨k, hk, rfl⟩, rfl⟩

/-- The $A$-radical is idempotent: $T_A(T_A H) = \top$. -/
@[simp, grind =]
theorem groupRadical_groupRadical :
    groupRadical A (groupRadical A H) = ⊤ := by
  let K := groupRadical A H
  let M : Subgroup H := (groupRadical A K).map K.subtype
  have : M.Normal := normal_map_groupRadical A H K
  have hMK : M ≤ K := by
    rintro _ ⟨k, -, rfl⟩
    exact k.2
  have hsub : Subsingleton (A →* H ⧸ M) := by
    rw [subsingleton_iff_forall_eq 1]
    intro f
    let π : H ⧸ M →* H ⧸ K := QuotientGroup.map M K (MonoidHom.id H) hMK
    have hπf : π.comp f = 1 :=
      @Subsingleton.elim _ (subsingleton_quotient_groupRadical A H) _ _
    let ι : K ⧸ groupRadical A K →* H ⧸ M :=
      QuotientGroup.map (groupRadical A K) M K.subtype
        (Subgroup.map_le_iff_le_comap.mp le_rfl)
    have hrange : f.range ≤ ι.range := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective M (f a)
      have hπa : π (f a) = 1 := DFunLike.congr_fun hπf a
      rw [← hh] at hπa
      have hhK : h ∈ K := (QuotientGroup.eq_one_iff h).mp hπa
      exact ⟨QuotientGroup.mk' (groupRadical A K) ⟨h, hhK⟩, hh⟩
    have hinj : Function.Injective ι := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map,
        Subgroup.comap_map_eq_self_of_injective K.subtype_injective,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    let e : K ⧸ groupRadical A K ≃* ι.range :=
      MulEquiv.ofBijective ι.rangeRestrict
        ⟨fun x y hxy ↦ hinj (Subtype.ext_iff.mp hxy), ι.rangeRestrict_surjective⟩
    let f' : A →* K ⧸ groupRadical A K :=
      e.symm.toMonoidHom.comp (f.codRestrict ι.range (fun a ↦ hrange ⟨a, rfl⟩))
    have hf' : f' = 1 :=
      @Subsingleton.elim _ (subsingleton_quotient_groupRadical A K) _ _
    ext a
    have hfa : ι (f' a) = f a :=
      congrArg Subtype.val (e.apply_symm_apply (f.codRestrict ι.range (fun b ↦ hrange ⟨b, rfl⟩) a))
    rw [← hfa, hf', MonoidHom.one_apply, map_one, MonoidHom.one_apply]
  have hK_le_M : K ≤ M := groupRadical_le_of_subsingleton A H M hsub
  rw [eq_top_iff]
  intro k _
  have hkM : (k : H) ∈ M := hK_le_M k.2
  rcases hkM with ⟨k', hk', hk_eq⟩
  obtain rfl : k' = k := Subtype.ext hk_eq
  exact hk'

variable {H}

/-- If $\varphi : H \to^* G$ is surjective and $T_A H = \top$, then $T_A G = \top$. -/
theorem groupRadical_eq_top_of_surjective {φ : H →* G} (hφ : Function.Surjective φ)
    (hH : groupRadical A H = ⊤) : groupRadical A G = ⊤ := by
  rw [← top_le_iff, ← Subgroup.map_top_of_surjective φ hφ, ← hH]
  exact map_groupRadical_le A φ

/-- If $N \trianglelefteq G$ is a normal subgroup with $T_A N = \top$ and $T_A(G / N) = \top$,
then $T_A G = \top$. -/
theorem groupRadical_eq_top_of_extension (N : Subgroup G) [N.Normal]
    (hN : groupRadical A N = ⊤) (hQ : groupRadical A (G ⧸ N) = ⊤) :
    groupRadical A G = ⊤ := by
  have hNle : N ≤ groupRadical A G := by
    have hmap := map_groupRadical_le A N.subtype
    rw [hN, Subgroup.map_top, Subgroup.range_subtype] at hmap
    exact hmap
  let π : G ⧸ N →* G ⧸ groupRadical A G :=
    QuotientGroup.map N (groupRadical A G) (MonoidHom.id G) hNle
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (groupRadical A G) y
    exact ⟨QuotientGroup.mk' N g, rfl⟩
  have htop : groupRadical A (G ⧸ groupRadical A G) = ⊤ :=
    groupRadical_eq_top_of_surjective A hπsurj hQ
  rw [groupRadical_quotient_groupRadical] at htop
  rw [eq_top_iff]
  intro g _
  have hmem : QuotientGroup.mk' (groupRadical A G) g ∈
      (⊤ : Subgroup (G ⧸ groupRadical A G)) := Subgroup.mem_top _
  rw [← htop, Subgroup.mem_bot] at hmem
  exact (QuotientGroup.eq_one_iff g).mp hmem

end Subgroup

end GroupRadicalProperties

section TransfiniteRadicalChainProperties

namespace Subgroup

universe u v

variable (A : Type u) [Group A] (H : Type v) [Group H]

/-- Each stage $T^\alpha_A(H)$ of the transfinite $A$-radical chain is contained in its successor
$T^{\alpha+1}_A(H)$. -/
theorem groupRadicalChain_le_add_one (α : Ordinal.{v}) :
    groupRadicalChain A H α ≤ groupRadicalChain A H (α + 1) := by
  rw [groupRadicalChain_add_one]
  intro x hx
  rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
  exact Subgroup.one_mem _

/-- The transfinite $A$-radical chain $\alpha \mapsto T^\alpha_A(H)$ is monotone. -/
theorem groupRadicalChain_mono : Monotone (groupRadicalChain A H) := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero =>
    rw [nonpos_iff_eq_zero.mp hab]
  | add_one b ih =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact (ih (Order.le_of_lt_add_one hlt)).trans (groupRadicalChain_le_add_one A H b)
    · exact le_rfl
  | limit b hb ih =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · rw [groupRadicalChain_limit A H hb]
      exact le_iSup (fun β : Set.Iio b ↦ groupRadicalChain A H β.1) ⟨a, hlt⟩
    · exact le_rfl

/-- For every ordinal $\alpha$, the $A$-socle $S_A H = T^0_A(H)$ is contained in
$T^\alpha_A(H)$. -/
theorem groupSocle_le_groupRadicalChain (α : Ordinal.{v}) :
    groupSocle A H ≤ groupRadicalChain A H α := by
  rw [← groupRadicalChain_zero A H]
  exact groupRadicalChain_mono A H zero_le

/-- By Burali-Forti / cardinality of `Subgroup` on $H$, the transfinite $A$-radical chain
stabilizes at some ordinal $\alpha$: $T^{\alpha+1}_A(H) = T^\alpha_A(H)$. -/
theorem exists_groupRadicalChain_add_one_eq :
    ∃ α : Ordinal.{v}, groupRadicalChain A H (α + 1) = groupRadicalChain A H α := by
  by_contra! h
  have hsm : StrictMono (groupRadicalChain A H) := by
    intro a b hab
    have hlt : groupRadicalChain A H a < groupRadicalChain A H (a + 1) :=
      lt_of_le_of_ne (groupRadicalChain_le_add_one A H a) (h a).symm
    exact lt_of_lt_of_le hlt (groupRadicalChain_mono A H (Order.add_one_le_of_lt hab))
  exact not_injective_of_ordinal (groupRadicalChain A H) hsm.injective

/-- Whenever $T^{\alpha+1}_A(H) = T^\alpha_A(H)$, the $A$-socle of the quotient
$H / T^\alpha_A(H)$ is trivial. -/
theorem groupSocle_quotient_eq_bot_of_groupRadicalChain_add_one_eq {α : Ordinal.{v}}
    (hα : groupRadicalChain A H (α + 1) = groupRadicalChain A H α) :
    groupSocle A (H ⧸ groupRadicalChain A H α) = ⊥ := by
  have hcomap : (groupSocle A (H ⧸ groupRadicalChain A H α)).comap
      (QuotientGroup.mk' (groupRadicalChain A H α)) =
      (⊥ : Subgroup (H ⧸ groupRadicalChain A H α)).comap
      (QuotientGroup.mk' (groupRadicalChain A H α)) := by
    rw [← groupRadicalChain_add_one, hα]
    exact (QuotientGroup.ker_mk' (groupRadicalChain A H α)).symm
  exact Subgroup.comap_injective (QuotientGroup.mk'_surjective (groupRadicalChain A H α)) hcomap

/-- If $N \trianglelefteq H$ is a normal subgroup with $\mathrm{Hom}(A, H / N)$ a subsingleton,
then every stage $T^\alpha_A(H)$ of the $A$-radical chain is contained in $N$. -/
theorem groupRadicalChain_le_of_subsingleton_quotient (N : Subgroup H) [N.Normal]
    (h : Subsingleton (A →* H ⧸ N)) (α : Ordinal.{v}) :
    groupRadicalChain A H α ≤ N := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [groupRadicalChain_zero]
    exact groupSocle_le_of_subsingleton_quotient A H N h
  | add_one α ih =>
    rw [groupRadicalChain_add_one]
    intro x hx
    rw [Subgroup.mem_comap] at hx
    let π : H ⧸ groupRadicalChain A H α →* H ⧸ N :=
      QuotientGroup.map (groupRadicalChain A H α) N (MonoidHom.id H) ih
    have hsoc : groupSocle A (H ⧸ groupRadicalChain A H α) ≤ π.ker := by
      rw [groupSocle_le_iff]
      rintro f _ ⟨a, rfl⟩
      rw [MonoidHom.mem_ker]
      have hπf : π.comp f = 1 := Subsingleton.elim _ _
      exact DFunLike.congr_fun hπf a
    have hxker : QuotientGroup.mk' (groupRadicalChain A H α) x ∈ π.ker := hsoc hx
    rw [MonoidHom.mem_ker] at hxker
    exact (QuotientGroup.eq_one_iff x).mp hxker
  | limit o ho ih =>
    rw [groupRadicalChain_limit A H ho, iSup_le_iff]
    rintro ⟨β, hβ⟩
    exact ih β hβ

/-- Every stage $T^\alpha_A(H)$ of the transfinite $A$-radical chain is contained in $T_A H$. -/
theorem groupRadicalChain_le_groupRadical (α : Ordinal.{v}) :
    groupRadicalChain A H α ≤ groupRadical A H :=
  groupRadicalChain_le_of_subsingleton_quotient A H (groupRadical A H)
    (subsingleton_quotient_groupRadical A H) α

/-- At any stabilization ordinal $\alpha$ with $T^{\alpha+1}_A(H) = T^\alpha_A(H)$, the $A$-radical
$T_A H$ equals $T^\alpha_A(H)$. -/
theorem groupRadical_eq_groupRadicalChain_of_add_one_eq {α : Ordinal.{v}}
    (hα : groupRadicalChain A H (α + 1) = groupRadicalChain A H α) :
    groupRadical A H = groupRadicalChain A H α := by
  apply le_antisymm
  · have hbot := groupSocle_quotient_eq_bot_of_groupRadicalChain_add_one_eq A H hα
    have hsub : Subsingleton (A →* H ⧸ groupRadicalChain A H α) :=
      (groupSocle_eq_bot_iff A _).mp hbot
    exact groupRadical_le_of_subsingleton A H (groupRadicalChain A H α) hsub
  · exact groupRadicalChain_le_groupRadical A H α

/-- The $A$-radical $T_A H$ equals the supremum $\bigsqcup_\alpha T^\alpha_A(H)$ of the transfinite
$A$-radical chain. -/
theorem groupRadical_eq_iSup_groupRadicalChain :
    groupRadical A H = ⨆ (α : Ordinal.{v}), groupRadicalChain A H α := by
  apply le_antisymm
  · obtain ⟨α, hα⟩ := exists_groupRadicalChain_add_one_eq A H
    rw [groupRadical_eq_groupRadicalChain_of_add_one_eq A H hα]
    exact le_iSup (groupRadicalChain A H) α
  · rw [iSup_le_iff]
    exact groupRadicalChain_le_groupRadical A H

end Subgroup

end TransfiniteRadicalChainProperties

section ModuleSocleRadicalProperties

namespace Submodule

universe uR uA uM uN

variable (R : Type uR) [Ring R] (A : Type uA) [AddCommGroup A] [Module R A]
  {M : Type uM} [AddCommGroup M] [Module R M] {N : Type uN} [AddCommGroup N] [Module R N]

/-- Any $R$-linear map $\varphi : M \to_R N$ maps the $A$-socle of $M$ into the $A$-socle of $N$. -/
theorem map_moduleSocle_le (φ : M →ₗ[R] N) :
    (moduleSocle R A M).map φ ≤ moduleSocle R A N := by
  rw [moduleSocle_def, Submodule.map_iSup, iSup_le_iff]
  intro f
  rw [← LinearMap.range_comp]
  exact le_moduleSocle R A N (φ.comp f)

/-- If postcomposition with $\varphi : M \to_R N$ is surjective on $\mathrm{Hom}_R(A, -)$, then
$\varphi(S_A M) = S_A N$. -/
theorem map_moduleSocle_eq_of_comp_surjective {φ : M →ₗ[R] N}
    (hφ : Function.Surjective (fun f : A →ₗ[R] M ↦ φ.comp f)) :
    (moduleSocle R A M).map φ = moduleSocle R A N := by
  apply le_antisymm (map_moduleSocle_le R A φ)
  rw [moduleSocle_def, iSup_le_iff]
  intro g
  obtain ⟨f, rfl⟩ := hφ g
  rw [LinearMap.range_comp]
  exact Submodule.map_mono (le_moduleSocle R A M f)

/-- The module $A$-socle of $A$ itself is $\top$. -/
@[simp, grind =]
theorem moduleSocle_self : moduleSocle R A A = ⊤ := by
  rw [eq_top_iff]
  intro a _
  exact apply_mem_moduleSocle R A A LinearMap.id a

variable (M)

/-- Every $R$-linear map $f : A \to_R M$ factors canonically through $S_A M$
(`Submodule.moduleSocle`). -/
def toModuleSocle (f : A →ₗ[R] M) : A →ₗ[R] moduleSocle R A M :=
  f.codRestrict (moduleSocle R A M) (apply_mem_moduleSocle R A M f)

/-- Definitional unfolding of `Submodule.toModuleSocle` via `LinearMap.codRestrict`. -/
theorem toModuleSocle_def (f : A →ₗ[R] M) :
    toModuleSocle R A M f = f.codRestrict (moduleSocle R A M) (apply_mem_moduleSocle R A M f) :=
  rfl

/-- Evaluating `Submodule.toModuleSocle` at $a \in A$ coerces in $M$ to $f(a)$. -/
@[simp, grind =]
theorem coe_toModuleSocle_apply (f : A →ₗ[R] M) (a : A) :
    (toModuleSocle R A M f a : M) = f a := rfl

/-- Composing the submodule inclusion with `Submodule.toModuleSocle` applied to $f$ recovers $f$. -/
@[simp, grind =]
theorem subtype_comp_toModuleSocle (f : A →ₗ[R] M) :
    (moduleSocle R A M).subtype.comp (toModuleSocle R A M f) = f := by ext a; rfl

/-- Applying `Submodule.toModuleSocle` after the submodule inclusion is the identity. -/
@[simp, grind =]
theorem toModuleSocle_comp_subtype (g : A →ₗ[R] moduleSocle R A M) :
    toModuleSocle R A M ((moduleSocle R A M).subtype.comp g) = g := by ext a; rfl

/-- Postcomposition with the submodule inclusion induces a canonical bijection
$(A \to_R S_A M) \simeq (A \to_R M)$. -/
@[simps]
def moduleSocleHomEquiv : (A →ₗ[R] moduleSocle R A M) ≃ (A →ₗ[R] M) where
  toFun g := (moduleSocle R A M).subtype.comp g
  invFun f := toModuleSocle R A M f
  left_inv := toModuleSocle_comp_subtype R A M
  right_inv := subtype_comp_toModuleSocle R A M

/-- Definitional unfolding of `Submodule.moduleSocleHomEquiv`. -/
theorem moduleSocleHomEquiv_def :
    moduleSocleHomEquiv R A M =
      { toFun := fun g ↦ (moduleSocle R A M).subtype.comp g
        invFun := fun f ↦ toModuleSocle R A M f
        left_inv := toModuleSocle_comp_subtype R A M
        right_inv := subtype_comp_toModuleSocle R A M } :=
  rfl

/-- The module $A$-socle is idempotent: $S_A(S_A M) = \top$. -/
@[simp, grind =]
theorem moduleSocle_moduleSocle : moduleSocle R A (moduleSocle R A M) = ⊤ := by
  apply Submodule.map_injective_of_injective (moduleSocle R A M).injective_subtype
  rw [map_moduleSocle_eq_of_comp_surjective R A (moduleSocleHomEquiv R A M).surjective,
    Submodule.map_top, Submodule.range_subtype]

/-- The module $A$-socle $S_A M$ is $\bot$ if and only if $\mathrm{Hom}_R(A, M)$ is a
subsingleton. -/
theorem moduleSocle_eq_bot_iff :
    moduleSocle R A M = ⊥ ↔ Subsingleton (A →ₗ[R] M) := by
  rw [moduleSocle_def, iSup_eq_bot, subsingleton_iff_forall_eq 0]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · ext a
    have ha : f a ∈ LinearMap.range f := ⟨a, rfl⟩
    rw [h f] at ha
    exact ha
  · rw [h f]
    exact LinearMap.range_zero

/-- A submodule $K \le M$ is contained in $T_A M$ (`Submodule.moduleRadical`) if and only if
$K \le L$ for every submodule $L \le M$ such that $\mathrm{Hom}_R(A, M / L)$ is a subsingleton. -/
theorem le_moduleRadical_iff {K : Submodule R M} :
    K ≤ moduleRadical R A M ↔
      ∀ (L : Submodule R M), Subsingleton (A →ₗ[R] M ⧸ L) → K ≤ L := by
  simp [moduleRadical_def, le_iInf_iff]

/-- The quotient $M / T_A M$ has only the zero $R$-linear map from $A$. -/
theorem subsingleton_quotient_moduleRadical :
    Subsingleton (A →ₗ[R] M ⧸ moduleRadical R A M) := by
  rw [subsingleton_iff_forall_eq 0]
  intro f
  ext a
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective (moduleRadical R A M) (f a)
  rw [← hm, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [moduleRadical_def, Submodule.mem_iInf]
  intro K
  rw [Submodule.mem_iInf]
  intro hsub
  have hle : moduleRadical R A M ≤ K := moduleRadical_le_of_subsingleton R A M K hsub
  let π : (M ⧸ moduleRadical R A M) →ₗ[R] M ⧸ K :=
    Submodule.factor hle
  have hπ : π.comp f = 0 := Subsingleton.elim _ _
  have hπa : π (f a) = 0 := DFunLike.congr_fun hπ a
  rw [← hm] at hπa
  exact (Submodule.Quotient.mk_eq_zero K).mp hπa

/-- Characterization of $T_A M$ (`Submodule.moduleRadical`) as the least submodule $K \le M$ whose
quotient $M / K$ has no non-zero $R$-linear maps from $A$. -/
theorem eq_moduleRadical_iff (K : Submodule R M) :
    K = moduleRadical R A M ↔
      Subsingleton (A →ₗ[R] M ⧸ K) ∧
        ∀ (L : Submodule R M), Subsingleton (A →ₗ[R] M ⧸ L) → K ≤ L := by
  refine ⟨by rintro rfl; exact ⟨subsingleton_quotient_moduleRadical R A M,
    fun L hL ↦ moduleRadical_le_of_subsingleton R A M L hL⟩, ?_⟩
  rintro ⟨hsub, hmin⟩
  exact le_antisymm (hmin (moduleRadical R A M) (subsingleton_quotient_moduleRadical R A M))
    (moduleRadical_le_of_subsingleton R A M K hsub)

/-- The module $A$-socle is contained in the module $A$-radical. -/
theorem moduleSocle_le_moduleRadical : moduleSocle R A M ≤ moduleRadical R A M := by
  rw [moduleSocle_le_iff]
  rintro f _ ⟨a, rfl⟩
  have hf : (moduleRadical R A M).mkQ.comp f = 0 :=
    @Subsingleton.elim _ (subsingleton_quotient_moduleRadical R A M) _ _
  have hfa : (moduleRadical R A M).mkQ (f a) = 0 := DFunLike.congr_fun hf a
  exact (Submodule.Quotient.mk_eq_zero _).mp hfa

/-- The module $A$-radical $T_A M$ (`Submodule.moduleRadical`) is $\bot$ if and only if
$\mathrm{Hom}_R(A, M)$ is a subsingleton. -/
theorem moduleRadical_eq_bot_iff :
    moduleRadical R A M = ⊥ ↔ Subsingleton (A →ₗ[R] M) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← moduleSocle_eq_bot_iff R A M, ← le_bot_iff, ← h]
    exact moduleSocle_le_moduleRadical R A M
  · rw [← le_bot_iff]
    have hsub : Subsingleton (A →ₗ[R] M ⧸ (⊥ : Submodule R M)) := by
      let e : (M ⧸ (⊥ : Submodule R M)) ≃ₗ[R] M := Submodule.quotEquivOfEqBot ⊥ rfl
      refine ⟨fun f₁ f₂ ↦ ?_⟩
      have heq : e.toLinearMap.comp f₁ = e.toLinearMap.comp f₂ := Subsingleton.elim _ _
      ext a
      exact e.injective (DFunLike.congr_fun heq a)
    exact moduleRadical_le_of_subsingleton R A M ⊥ hsub

/-- The module $A$-radical $T_A M$ (`Submodule.moduleRadical`) is $\bot$ if and only if the module
$A$-socle $S_A M$ (`Submodule.moduleSocle`) is $\bot$. -/
theorem moduleRadical_eq_bot_iff_moduleSocle_eq_bot :
    moduleRadical R A M = ⊥ ↔ moduleSocle R A M = ⊥ :=
  (moduleRadical_eq_bot_iff R A M).trans (moduleSocle_eq_bot_iff R A M).symm

/-- For any ring $R$ and $R$-modules $A$ and $M$, the following are equivalent:
1. $T_A M = \bot$ (`Submodule.moduleRadical`);
2. $\mathrm{Hom}_R(A, M)$ is a subsingleton;
3. $S_A M = \bot$ (`Submodule.moduleSocle`). -/
theorem tfae_moduleSocle_eq_bot :
    List.TFAE [moduleRadical R A M = ⊥, Subsingleton (A →ₗ[R] M), moduleSocle R A M = ⊥] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false,
    moduleRadical_eq_bot_iff R A M, moduleSocle_eq_bot_iff R A M]
  rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> exact Iff.rfl

/-- The module $A$-radical of the quotient $M / T_A M$ is $\bot$. -/
@[simp]
theorem moduleRadical_quotient_moduleRadical :
    moduleRadical R A (M ⧸ moduleRadical R A M) = ⊥ :=
  (moduleRadical_eq_bot_iff R A _).mpr (subsingleton_quotient_moduleRadical R A M)

variable {M}

/-- The module $A$-radical of $A$ itself is $\top$. -/
@[simp, grind =]
theorem moduleRadical_self : moduleRadical R A A = ⊤ :=
  top_unique ((moduleSocle_self R A).symm.trans_le (moduleSocle_le_moduleRadical R A A))

/-- Any $R$-linear map $\varphi : M \to_R N$ maps the $A$-radical of $M$ into the $A$-radical of
$N$. -/
theorem map_moduleRadical_le (φ : M →ₗ[R] N) :
    (moduleRadical R A M).map φ ≤ moduleRadical R A N := by
  rw [Submodule.map_le_iff_le_comap]
  apply moduleRadical_le_of_subsingleton R A M ((moduleRadical R A N).comap φ)
  let ψ : (M ⧸ (moduleRadical R A N).comap φ) →ₗ[R] N ⧸ moduleRadical R A N :=
    Submodule.mapQ ((moduleRadical R A N).comap φ) (moduleRadical R A N) φ le_rfl
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    exact Submodule.mkQ_map_self _
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  have heq : ψ.comp f₁ = ψ.comp f₂ :=
    @Subsingleton.elim _ (subsingleton_quotient_moduleRadical R A N) _ _
  ext a
  exact hinj (DFunLike.congr_fun heq a)

variable (M)

/-- The module $A$-radical is idempotent: $T_A(T_A M) = \top$. -/
@[simp, grind =]
theorem moduleRadical_moduleRadical :
    moduleRadical R A (moduleRadical R A M) = ⊤ := by
  let K := moduleRadical R A M
  let P : Submodule R M := (moduleRadical R A K).map K.subtype
  have hPK : P ≤ K := by
    rintro _ ⟨k, -, rfl⟩
    exact k.2
  have hsub : Subsingleton (A →ₗ[R] M ⧸ P) := by
    rw [subsingleton_iff_forall_eq 0]
    intro f
    let π : (M ⧸ P) →ₗ[R] M ⧸ K := Submodule.factor hPK
    have hπf : π.comp f = 0 :=
      @Subsingleton.elim _ (subsingleton_quotient_moduleRadical R A M) _ _
    let ι : (K ⧸ moduleRadical R A K) →ₗ[R] M ⧸ P :=
      Submodule.mapQ (moduleRadical R A K) P K.subtype
        (Submodule.map_le_iff_le_comap.mp le_rfl)
    have hrange : LinearMap.range f ≤ LinearMap.range ι := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨m, hm⟩ := Submodule.mkQ_surjective P (f a)
      have hπa : π (f a) = 0 := DFunLike.congr_fun hπf a
      rw [← hm] at hπa
      have hmK : m ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hπa
      exact ⟨(moduleRadical R A K).mkQ ⟨m, hmK⟩, hm⟩
    have hinj : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ,
        Submodule.comap_map_eq_of_injective K.injective_subtype]
      exact Submodule.mkQ_map_self _
    let e : (K ⧸ moduleRadical R A K) ≃ₗ[R] LinearMap.range ι :=
      LinearEquiv.ofInjective ι hinj
    let f' : A →ₗ[R] K ⧸ moduleRadical R A K :=
      e.symm.toLinearMap.comp (f.codRestrict (LinearMap.range ι) (fun a ↦ hrange ⟨a, rfl⟩))
    have hf' : f' = 0 :=
      @Subsingleton.elim _ (subsingleton_quotient_moduleRadical R A K) _ _
    ext a
    have hfa : ι (f' a) = f a := congrArg Subtype.val
      (e.apply_symm_apply (f.codRestrict (LinearMap.range ι) (fun b ↦ hrange ⟨b, rfl⟩) a))
    rw [← hfa, hf', LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  have hK_le_P : K ≤ P := moduleRadical_le_of_subsingleton R A M P hsub
  rw [eq_top_iff]
  intro k _
  have hkP : (k : M) ∈ P := hK_le_P k.2
  rcases hkP with ⟨k', hk', hk_eq⟩
  obtain rfl : k' = k := Subtype.ext hk_eq
  exact hk'

variable {M}

/-- If $\varphi : M \to_R N$ is surjective and $T_A M = \top$ (`Submodule.moduleRadical`), then
$T_A N = \top$. -/
theorem moduleRadical_eq_top_of_surjective {φ : M →ₗ[R] N} (hφ : Function.Surjective φ)
    (hM : moduleRadical R A M = ⊤) : moduleRadical R A N = ⊤ := by
  rw [← top_le_iff, ← LinearMap.range_eq_top.mpr hφ, ← Submodule.map_top, ← hM]
  exact map_moduleRadical_le R A φ

/-- If $K \le M$ satisfies $T_A K = \top$ and $T_A(M / K) = \top$ (`Submodule.moduleRadical`), then
$T_A M = \top$. -/
theorem moduleRadical_eq_top_of_extension (K : Submodule R M)
    (hK : moduleRadical R A K = ⊤) (hQ : moduleRadical R A (M ⧸ K) = ⊤) :
    moduleRadical R A M = ⊤ := by
  have hKle : K ≤ moduleRadical R A M := by
    have hmap := map_moduleRadical_le R A K.subtype
    rw [hK, Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap
  let π : (M ⧸ K) →ₗ[R] M ⧸ moduleRadical R A M := Submodule.factor hKle
  have hπsurj : Function.Surjective π := Submodule.factor_surjective hKle
  have htop : moduleRadical R A (M ⧸ moduleRadical R A M) = ⊤ :=
    moduleRadical_eq_top_of_surjective R A hπsurj hQ
  rw [moduleRadical_quotient_moduleRadical] at htop
  rw [eq_top_iff]
  intro m _
  have hmem : (moduleRadical R A M).mkQ m ∈
      (⊤ : Submodule R (M ⧸ moduleRadical R A M)) := Submodule.mem_top
  rw [← htop, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

end Submodule

end ModuleSocleRadicalProperties
