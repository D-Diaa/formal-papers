module

public import PaperLib.GroupTheory.GroupAction.GroupWithAction.Multiplicative
public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic

/-!
# Generalized Crossed Modules and Their Category

This module develops Yavari–Salemkar's theory of **generalized crossed modules** of groups with
action (`PaperLib.IsGeneralizedCrossedModule`), where the conjugation self-actions of ordinary
Whitehead crossed modules are replaced by arbitrary self-actions in $\mathsf{Gr}^\bullet$
(`PaperLib.MulGroupWithAction`), all under standard Lean axioms.

We establish:
- The `Prop`-valued typeclass `PaperLib.IsGeneralizedCrossedModule` on `bdy : A →* B` with
  `[MulGroupWithAction A]`, `[MulGroupWithAction B]`, and `[MulDistribMulAction B A]`, requiring
  $\alpha(b \cdot a) = {}^b\alpha(a)$ and $\alpha(a) \cdot a_1 = {}^a a_1$, together with
  automatic preservation of self-actions (`IsGeneralizedCrossedModule.map_selfAct`,
  `IsGeneralizedCrossedModule.toMulGroupWithActionHom`).
- `PaperLib.IsGeneralizedCrossedModule.IsAspherical` ($\ker \alpha = \bot$, equivalently
  `Function.Injective α`) and `PaperLib.IsGeneralizedCrossedModule.IsSimplyConnected`
  ($\mathrm{im}(\alpha) = \top$, equivalently `Function.Surjective α`).
- Canonical examples: ordinary Whitehead crossed modules under conjugation self-actions,
  trivial-action generalized crossed modules, self-action-invariant subgroup inclusions
  (specializing to characteristic subgroups and Datuashvili ideals), kernel and image
  generalized crossed modules, and triviality of the self-action of $\ker \alpha$ on $A$.
- Morphisms (`PaperLib.GeneralizedCrossedModuleHom`) and isomorphisms
  (`PaperLib.GeneralizedCrossedModuleEquiv`), transport of generalized crossed modules along
  `PaperLib.MulGroupWithActionEquiv`s on the base, domain, or both, and the bundled category
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat` ($\mathsf{GXMod}$).

## Main definitions

* `PaperLib.IsGeneralizedCrossedModule`,
  `PaperLib.IsGeneralizedCrossedModule.toMulGroupWithActionHom`,
  `PaperLib.IsGeneralizedCrossedModule.IsAspherical`,
  `PaperLib.IsGeneralizedCrossedModule.IsSimplyConnected`,
  `PaperLib.IsGeneralizedCrossedModule.trivialAction`.
* `PaperLib.MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction`,
  `PaperLib.GeneralizedCrossedModuleHom`, `PaperLib.GeneralizedCrossedModuleHom.homTopGwa`,
  `PaperLib.GeneralizedCrossedModuleHom.id`, `PaperLib.GeneralizedCrossedModuleHom.comp`.
* `PaperLib.GeneralizedCrossedModuleEquiv`,
  `PaperLib.GeneralizedCrossedModuleEquiv.toGeneralizedCrossedModuleHom`,
  `PaperLib.GeneralizedCrossedModuleEquiv.refl`, `PaperLib.GeneralizedCrossedModuleEquiv.symm`,
  `PaperLib.GeneralizedCrossedModuleEquiv.trans`,
  `PaperLib.GeneralizedCrossedModuleEquiv.ofBijective`.
* `PaperLib.IsGeneralizedCrossedModule.transportCodAction`,
  `PaperLib.IsGeneralizedCrossedModule.transportCodEquiv`,
  `PaperLib.IsGeneralizedCrossedModule.transportDomAction`,
  `PaperLib.IsGeneralizedCrossedModule.transportDomEquiv`,
  `PaperLib.IsGeneralizedCrossedModule.transportBothAction`,
  `PaperLib.IsGeneralizedCrossedModule.transportBothEquiv`.
* `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.of`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.Hom`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.ofHom`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.isoOfEquiv`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.equivOfIso`.

## Main results

* `PaperLib.isGeneralizedCrossedModule_iff`, `PaperLib.IsGeneralizedCrossedModule.map_selfAct`,
  `PaperLib.IsGeneralizedCrossedModule.toMulGroupWithActionHom_apply`,
  `PaperLib.IsGeneralizedCrossedModule.isAspherical_iff`,
  `PaperLib.IsGeneralizedCrossedModule.isAspherical_iff_injective`,
  `PaperLib.IsGeneralizedCrossedModule.isSimplyConnected_iff_range_eq_top`.
* `PaperLib.IsGeneralizedCrossedModule.ofIsCrossedModule`,
  `PaperLib.IsGeneralizedCrossedModule.toIsCrossedModule`,
  `PaperLib.IsGeneralizedCrossedModule.isCrossedModule_iff_conj`,
  `PaperLib.IsGeneralizedCrossedModule.ofTrivial`,
  `PaperLib.MulGroupWithAction.IsSelfActInvariant.isGeneralizedCrossedModule_subtype`,
  `PaperLib.MulGroupWithAction.IsSelfActInvariant.isAspherical_subtype`,
  `PaperLib.IsGeneralizedCrossedModule.isGeneralizedCrossedModule_ker_subtype`,
  `PaperLib.IsGeneralizedCrossedModule.isGeneralizedCrossedModule_range_subtype`,
  `PaperLib.IsGeneralizedCrossedModule.ker_selfAct_eq`.
* `PaperLib.GeneralizedCrossedModuleHom.map_ker_le`,
  `PaperLib.GeneralizedCrossedModuleHom.homBot_map_selfAct_of_surjective`,
  `PaperLib.IsGeneralizedCrossedModule.transportCod`,
  `PaperLib.IsGeneralizedCrossedModule.transportDom`,
  `PaperLib.IsGeneralizedCrossedModule.transportBoth`.

## References

* M. Yavari and A. Salemkar (2018), *The category of generalized crossed modules*, Categ. Gen.
  Algebr. Struct. Appl. **10** (1), 157–171, doi:10.29252/cgasa.10.1.157.
* T. Porter (1987), *Extensions, crossed modules and internal categories in categories of groups
  with operations*, Proc. Edinb. Math. Soc. **30** (3), 373–381, doi:10.1017/s0013091500026766.
* T. Datuashvili (1995), *Cohomologically trivial internal categories in categories of groups with
  operations*, Appl. Categ. Structures **3** (3), 221–237, doi:10.1007/bf00878442.
* J. H. C. Whitehead (1949), *Combinatorial homotopy. II*, Bull. Amer. Math. Soc. **55** (5),
  453–496, doi:10.1090/s0002-9904-1949-09213-3.
* R. Brown, P. J. Higgins, and R. Sivera (2011), *Nonabelian Algebraic Topology*, EMS Tracts Math.
  **15**, European Mathematical Society, doi:10.4171/083, ISBN 9783037190838.
* S. Mac Lane (1998), *Categories for the Working Mathematician*, 2nd ed., Grad. Texts in Math.
  **5**, Springer-Verlag, New York, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2.
* E. Riehl (2017), *Category Theory in Context*, Dover Publications, ISBN 048680903X.

## Tags

generalized crossed module, crossed module, group with action, category theory
-/

public section

namespace PaperLib

/-! ### 1. Generalized Crossed Modules -/

section Defs

variable {A B : Type*} [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B]
  [MulDistribMulAction B A]

/-- A group homomorphism `bdy : A →* B` between multiplicative groups with left self-action
equipped with a left action `MulDistribMulAction B A` is a *generalized crossed module*
(Yavari–Salemkar, 2018) if:
1. `bdy (b • a) = MulGroupWithAction.selfAct b (bdy a)` for all `b : B`, `a : A`;
2. `bdy a • a₁ = MulGroupWithAction.selfAct a a₁` for all `a a₁ : A`. -/
class IsGeneralizedCrossedModule (bdy : A →* B) : Prop where
  /-- Boundary equivariance with respect to the self-action on `B`. -/
  bdy_smul (b : B) (a : A) : bdy (b • a) = MulGroupWithAction.selfAct b (bdy a)
  /-- Generalized Peiffer identity relating `bdy a • a₁` to the self-action on `A`. -/
  peiffer (a a₁ : A) : bdy a • a₁ = MulGroupWithAction.selfAct a a₁

/-- Characterization of `IsGeneralizedCrossedModule bdy` by its two defining identities. -/
theorem isGeneralizedCrossedModule_iff {bdy : A →* B} :
    IsGeneralizedCrossedModule bdy ↔
      (∀ (b : B) (a : A), bdy (b • a) = MulGroupWithAction.selfAct b (bdy a)) ∧
      (∀ a a₁ : A, bdy a • a₁ = MulGroupWithAction.selfAct a a₁) :=
  ⟨fun h ↦ ⟨h.bdy_smul, h.peiffer⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end Defs

namespace IsGeneralizedCrossedModule

section Basic

variable {A B : Type*} [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B]
  [MulDistribMulAction B A] {bdy : A →* B} [IsGeneralizedCrossedModule bdy]

attribute [simp, grind =] bdy_smul peiffer

/-- The boundary homomorphism of a generalized crossed module automatically preserves the
self-actions, hence is a morphism in `Gr•`. -/
@[simp, grind =]
theorem map_selfAct (a a₁ : A) :
    bdy (MulGroupWithAction.selfAct a a₁) = MulGroupWithAction.selfAct (bdy a) (bdy a₁) := by
  rw [← peiffer (bdy := bdy) a a₁, bdy_smul]

variable (bdy) in
/-- The boundary homomorphism of a generalized crossed module bundled as a
`MulGroupWithActionHom`. -/
@[expose]
def toMulGroupWithActionHom : MulGroupWithActionHom A B where
  toMonoidHom := bdy
  map_selfAct' := map_selfAct (bdy := bdy)

/-- Application formula for `IsGeneralizedCrossedModule.toMulGroupWithActionHom`. -/
@[simp, grind =]
theorem toMulGroupWithActionHom_apply (a : A) : toMulGroupWithActionHom bdy a = bdy a := rfl

omit [MulGroupWithAction A] [MulGroupWithAction B] [MulDistribMulAction B A] in
/-- A generalized crossed module is *aspherical* if its boundary kernel is trivial. -/
@[expose]
def IsAspherical (bdy : A →* B) : Prop :=
  bdy.ker = ⊥

omit [MulGroupWithAction A] [MulGroupWithAction B] [MulDistribMulAction B A] in
/-- Characterization of asphericity via triviality of the boundary kernel. -/
theorem isAspherical_iff (bdy : A →* B) : IsAspherical bdy ↔ bdy.ker = ⊥ := Iff.rfl

omit [MulGroupWithAction A] [MulGroupWithAction B] [MulDistribMulAction B A] in
/-- Characterization of asphericity via injectivity of the boundary homomorphism. -/
theorem isAspherical_iff_injective (bdy : A →* B) :
    IsAspherical bdy ↔ Function.Injective bdy :=
  bdy.ker_eq_bot_iff

omit [MulGroupWithAction A] [MulGroupWithAction B] [MulDistribMulAction B A] in
/-- A generalized crossed module is *simply connected* if its boundary homomorphism is surjective
(i.e. has trivial cokernel). -/
@[expose]
def IsSimplyConnected (bdy : A →* B) : Prop :=
  Function.Surjective bdy

omit [MulGroupWithAction A] [MulGroupWithAction B] [MulDistribMulAction B A] in
/-- Characterization of simple connectivity via `bdy.range = ⊤`. -/
theorem isSimplyConnected_iff_range_eq_top (bdy : A →* B) :
    IsSimplyConnected bdy ↔ bdy.range = ⊤ :=
  MonoidHom.range_eq_top.symm

/-- The kernel `bdy.ker` is invariant under the self-action of `A`. -/
instance isSelfActInvariant_ker : MulGroupWithAction.IsSelfActInvariant bdy.ker where
  selfAct_mem a x hx := by
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [map_selfAct (bdy := bdy), hx, MulGroupWithAction.selfAct_one]

/-- The kernel `bdy.ker` is an ideal of `A` in `Gr•`. -/
instance isIdeal_ker : MulGroupWithAction.IsIdeal bdy.ker :=
  MulGroupWithAction.IsIdeal.ker (toMulGroupWithActionHom bdy)

/-- The image `bdy.range` is invariant under the self-action of `B`. -/
instance isSelfActInvariant_range : MulGroupWithAction.IsSelfActInvariant bdy.range where
  selfAct_mem b k hk := by
    rcases hk with ⟨a, rfl⟩
    exact ⟨b • a, bdy_smul b a⟩

/-- Every element of `bdy.ker` acts trivially on `A` under the self-action of `A`. -/
theorem ker_selfAct_eq {x : A} (hx : x ∈ bdy.ker) (a : A) :
    MulGroupWithAction.selfAct x a = a := by
  rw [← peiffer (bdy := bdy), MonoidHom.mem_ker.mp hx, one_smul]

end Basic

/-! ### 2. Canonical Examples -/

section CanonicalExamples

/-- Trivial `MulDistribMulAction B A` where `b • a = a`. -/
@[expose, instance_reducible]
def trivialAction (B A : Type*) [Group B] [Group A] : MulDistribMulAction B A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Every ordinary Whitehead crossed module is a generalized crossed module when both groups are
equipped with their conjugation self-actions. -/
theorem ofIsCrossedModule {A B : Type*} [Group A] [Group B] [MulDistribMulAction B A]
    (bdy : A →* B) [IsCrossedModule bdy] :
    @IsGeneralizedCrossedModule A B _ (MulGroupWithAction.conj A) _
      (MulGroupWithAction.conj B) _ bdy :=
  @IsGeneralizedCrossedModule.mk A B _ (MulGroupWithAction.conj A) _
    (MulGroupWithAction.conj B) _ bdy
    (fun b a ↦ IsPrecrossedModule.bdy_smul b a)
    (fun a a₁ ↦ IsCrossedModule.peiffer (bdy := bdy) a a₁)

/-- A generalized crossed module whose groups carry conjugation self-actions is an ordinary
Whitehead crossed module. -/
theorem toIsCrossedModule {A B : Type*} [Group A] [Group B] [MulDistribMulAction B A]
    (bdy : A →* B)
    (h : @IsGeneralizedCrossedModule A B _ (MulGroupWithAction.conj A) _
      (MulGroupWithAction.conj B) _ bdy) :
    IsCrossedModule bdy where
  bdy_smul b a := @IsGeneralizedCrossedModule.bdy_smul A B _ (MulGroupWithAction.conj A) _
    (MulGroupWithAction.conj B) _ bdy h b a
  peiffer a a₁ := @IsGeneralizedCrossedModule.peiffer A B _ (MulGroupWithAction.conj A) _
    (MulGroupWithAction.conj B) _ bdy h a a₁

/-- Under conjugation self-actions on `A` and `B`, generalized crossed modules coincide with
ordinary Whitehead crossed modules. -/
theorem isCrossedModule_iff_conj {A B : Type*} [Group A] [Group B] [MulDistribMulAction B A]
    (bdy : A →* B) :
    IsCrossedModule bdy ↔
      @IsGeneralizedCrossedModule A B _ (MulGroupWithAction.conj A) _
        (MulGroupWithAction.conj B) _ bdy :=
  ⟨fun _ ↦ ofIsCrossedModule bdy, fun h ↦ toIsCrossedModule bdy h⟩

/-- For any group homomorphism `bdy : A →* B`, equipping `A` and `B` with trivial self-actions and
the trivial action of `B` on `A` yields a generalized crossed module. -/
theorem ofTrivial {A B : Type*} [Group A] [Group B] (bdy : A →* B) :
    @IsGeneralizedCrossedModule A B _ (MulGroupWithAction.trivial A) _
      (MulGroupWithAction.trivial B) (trivialAction B A) bdy :=
  @IsGeneralizedCrossedModule.mk A B _ (MulGroupWithAction.trivial A) _
    (MulGroupWithAction.trivial B) (trivialAction B A) bdy
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

end CanonicalExamples

end IsGeneralizedCrossedModule

namespace MulGroupWithAction.IsSelfActInvariant

variable {G : Type*} [Group G] [MulGroupWithAction G] (H : Subgroup G) [IsSelfActInvariant H]

/-- A self-action-invariant subgroup `H ≤ G` carries a left action of `G` by group automorphisms
induced by the self-action of `G`. -/
@[expose, instance_reducible]
def instMulDistribMulAction : MulDistribMulAction G H where
  smul g h := ⟨MulGroupWithAction.selfAct g h.1, IsSelfActInvariant.selfAct_mem h.2⟩
  one_smul h := Subtype.ext (MulGroupWithAction.one_selfAct h.1)
  mul_smul g₁ g₂ h := Subtype.ext (MulGroupWithAction.mul_selfAct g₁ g₂ h.1)
  smul_one g := Subtype.ext (MulGroupWithAction.selfAct_one g)
  smul_mul g h₁ h₂ := Subtype.ext (MulGroupWithAction.selfAct_mul g h₁.1 h₂.1)

attribute [local instance] instMulDistribMulAction

/-- Coercion of the restricted `MulDistribMulAction` of `G` on a self-action-invariant subgroup
`H`. -/
@[simp, grind =]
theorem coe_smul (g : G) (h : H) :
    ((g • h : H) : G) = MulGroupWithAction.selfAct g (h : G) := rfl

/-- The inclusion `H.subtype : H →* G` of a self-action-invariant subgroup is an aspherical
generalized crossed module. -/
theorem isGeneralizedCrossedModule_subtype : IsGeneralizedCrossedModule H.subtype where
  bdy_smul _ _ := rfl
  peiffer _ _ := Subtype.ext rfl

omit [MulGroupWithAction G] [IsSelfActInvariant H] in
/-- The inclusion of a self-action-invariant subgroup is aspherical. -/
theorem isAspherical_subtype : IsGeneralizedCrossedModule.IsAspherical H.subtype :=
  (IsGeneralizedCrossedModule.isAspherical_iff_injective H.subtype).mpr Subtype.val_injective

end MulGroupWithAction.IsSelfActInvariant

namespace IsGeneralizedCrossedModule

section KernelAndRange

variable {A B : Type*} [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B]
  [MulDistribMulAction B A] (bdy : A →* B) [IsGeneralizedCrossedModule bdy]

/-- For any generalized crossed module `(A, B, α)`, the kernel inclusion
`bdy.ker.subtype : ker α →* A` is an aspherical generalized crossed module. -/
theorem isGeneralizedCrossedModule_ker_subtype :
    @IsGeneralizedCrossedModule bdy.ker A _ _ _ _
      (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction bdy.ker) bdy.ker.subtype :=
  MulGroupWithAction.IsSelfActInvariant.isGeneralizedCrossedModule_subtype bdy.ker

/-- For any generalized crossed module `(A, B, α)`, the image inclusion
`bdy.range.subtype : α(A) →* B` is an aspherical generalized crossed module. -/
theorem isGeneralizedCrossedModule_range_subtype :
    @IsGeneralizedCrossedModule bdy.range B _ _ _ _
      (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction bdy.range)
      bdy.range.subtype :=
  MulGroupWithAction.IsSelfActInvariant.isGeneralizedCrossedModule_subtype bdy.range

end KernelAndRange

end IsGeneralizedCrossedModule

/-! ### 3. Morphisms and Equivalences of Generalized Crossed Modules -/

/-- A morphism of generalized crossed modules `⟨homTop, homBot⟩ : (A, B, α) → (A', B', α')`
consists of group homomorphisms `homTop : A →* A'` and `homBot : B →* B'` commuting with the
boundary maps and preserving the action `homTop (b • a) = homBot b • homTop a`. -/
@[ext]
structure GeneralizedCrossedModuleHom {A B A' B' : Type*}
    [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B] [MulDistribMulAction B A]
    [Group A'] [MulGroupWithAction A'] [Group B'] [MulGroupWithAction B']
    [MulDistribMulAction B' A']
    (bdy : A →* B) (bdy' : A' →* B') where
  /-- The top group homomorphism `A →* A'`. -/
  homTop : A →* A'
  /-- The base group homomorphism `B →* B'`. -/
  homBot : B →* B'
  /-- Boundary compatibility: `bdy' (homTop a) = homBot (bdy a)`. -/
  comm_bdy' (a : A) : bdy' (homTop a) = homBot (bdy a)
  /-- Action equivariance: `homTop (b • a) = homBot b • homTop a`. -/
  map_smul' (b : B) (a : A) : homTop (b • a) = homBot b • homTop a

namespace GeneralizedCrossedModuleHom

section Basic

variable {A₁ B₁ A₂ B₂ A₃ B₃ : Type*}
  [Group A₁] [MulGroupWithAction A₁] [Group B₁] [MulGroupWithAction B₁]
  [MulDistribMulAction B₁ A₁]
  [Group A₂] [MulGroupWithAction A₂] [Group B₂] [MulGroupWithAction B₂]
  [MulDistribMulAction B₂ A₂]
  [Group A₃] [MulGroupWithAction A₃] [Group B₃] [MulGroupWithAction B₃]
  [MulDistribMulAction B₃ A₃]
  {bdy₁ : A₁ →* B₁} {bdy₂ : A₂ →* B₂} {bdy₃ : A₃ →* B₃}

/-- Boundary compatibility for a morphism of generalized crossed modules. -/
@[simp, grind =]
theorem comm_bdy (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) (a : A₁) :
    bdy₂ (f.homTop a) = f.homBot (bdy₁ a) := f.comm_bdy' a

/-- Composition-level boundary compatibility for a morphism of generalized crossed modules. -/
@[simp]
theorem bdy_comp_homTop (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) :
    bdy₂.comp f.homTop = f.homBot.comp bdy₁ := by
  ext a
  exact f.comm_bdy a

/-- Action equivariance for a morphism of generalized crossed modules. -/
@[simp, grind =]
theorem homTop_smul (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) (b : B₁) (a : A₁) :
    f.homTop (b • a) = f.homBot b • f.homTop a := f.map_smul' b a

/-- The top component of a morphism between generalized crossed modules automatically preserves
the self-action, hence is a morphism in `Gr•`. -/
theorem homTop_map_selfAct [IsGeneralizedCrossedModule bdy₁] [IsGeneralizedCrossedModule bdy₂]
    (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) (a a₁ : A₁) :
    f.homTop (MulGroupWithAction.selfAct a a₁) =
      MulGroupWithAction.selfAct (f.homTop a) (f.homTop a₁) := by
  rw [← IsGeneralizedCrossedModule.peiffer (bdy := bdy₁), f.homTop_smul, ← f.comm_bdy,
    IsGeneralizedCrossedModule.peiffer (bdy := bdy₂)]

/-- The top component of a morphism between generalized crossed modules bundled as a
`MulGroupWithActionHom`. -/
@[expose]
def homTopGwa [IsGeneralizedCrossedModule bdy₁] [IsGeneralizedCrossedModule bdy₂]
    (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) : MulGroupWithActionHom A₁ A₂ where
  toMonoidHom := f.homTop
  map_selfAct' := f.homTop_map_selfAct

/-- Identity morphism on a generalized crossed module. -/
@[expose]
def id (bdy : A₁ →* B₁) : GeneralizedCrossedModuleHom bdy bdy where
  homTop := MonoidHom.id A₁
  homBot := MonoidHom.id B₁
  comm_bdy' _ := rfl
  map_smul' _ _ := rfl

/-- Top component of the identity morphism. -/
@[simp]
theorem id_homTop (bdy : A₁ →* B₁) : (id bdy).homTop = MonoidHom.id A₁ := rfl

/-- Base component of the identity morphism. -/
@[simp]
theorem id_homBot (bdy : A₁ →* B₁) : (id bdy).homBot = MonoidHom.id B₁ := rfl

/-- Composition of morphisms of generalized crossed modules. -/
@[expose]
def comp (g : GeneralizedCrossedModuleHom bdy₂ bdy₃) (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) :
    GeneralizedCrossedModuleHom bdy₁ bdy₃ where
  homTop := g.homTop.comp f.homTop
  homBot := g.homBot.comp f.homBot
  comm_bdy' a := by simp only [MonoidHom.comp_apply, comm_bdy]
  map_smul' b a := by simp only [MonoidHom.comp_apply, homTop_smul]

/-- Top component of a composite morphism. -/
@[simp]
theorem comp_homTop (g : GeneralizedCrossedModuleHom bdy₂ bdy₃)
    (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) :
    (g.comp f).homTop = g.homTop.comp f.homTop := rfl

/-- Base component of a composite morphism. -/
@[simp]
theorem comp_homBot (g : GeneralizedCrossedModuleHom bdy₂ bdy₃)
    (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) :
    (g.comp f).homBot = g.homBot.comp f.homBot := rfl

/-- Left identity law for morphism composition. -/
@[simp]
theorem id_comp (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) : (id bdy₂).comp f = f := by
  ext <;> rfl

/-- Right identity law for morphism composition. -/
@[simp]
theorem comp_id (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) : f.comp (id bdy₁) = f := by
  ext <;> rfl

/-- Associativity of composition for morphisms of generalized crossed modules. -/
theorem comp_assoc {A₄ B₄ : Type*} [Group A₄] [MulGroupWithAction A₄] [Group B₄]
    [MulGroupWithAction B₄] [MulDistribMulAction B₄ A₄] {bdy₄ : A₄ →* B₄}
    (h : GeneralizedCrossedModuleHom bdy₃ bdy₄) (g : GeneralizedCrossedModuleHom bdy₂ bdy₃)
    (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext <;> rfl

/-- For any morphism `f : (A₁, B₁, α₁) → (A₂, B₂, α₂)`, the image of `ker α₁` under `f.homTop` is
contained in `ker α₂`. -/
theorem map_ker_le (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) :
    Subgroup.map f.homTop bdy₁.ker ≤ bdy₂.ker := by
  rintro _ ⟨a, ha, rfl⟩
  have ha' : bdy₁ a = 1 := ha
  rw [MonoidHom.mem_ker, f.comm_bdy, ha', map_one]

/-- When `bdy₁` is surjective (`IsSimplyConnected bdy₁`), `f.homBot` automatically preserves the
self-action as well. -/
theorem homBot_map_selfAct_of_surjective [IsGeneralizedCrossedModule bdy₁]
    [IsGeneralizedCrossedModule bdy₂]
    (f : GeneralizedCrossedModuleHom bdy₁ bdy₂) (hsurj : Function.Surjective bdy₁) (b₁ b₂ : B₁) :
    f.homBot (MulGroupWithAction.selfAct b₁ b₂) =
      MulGroupWithAction.selfAct (f.homBot b₁) (f.homBot b₂) := by
  rcases hsurj b₂ with ⟨a, rfl⟩
  rw [← IsGeneralizedCrossedModule.bdy_smul (bdy := bdy₁), ← f.comm_bdy, f.homTop_smul,
    IsGeneralizedCrossedModule.bdy_smul, f.comm_bdy]

end Basic

end GeneralizedCrossedModuleHom

/-- An isomorphism of generalized crossed modules consisting of component group isomorphisms
intertwining boundaries and actions. -/
@[ext]
structure GeneralizedCrossedModuleEquiv {A B A' B' : Type*}
    [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B] [MulDistribMulAction B A]
    [Group A'] [MulGroupWithAction A'] [Group B'] [MulGroupWithAction B']
    [MulDistribMulAction B' A']
    (bdy : A →* B) (bdy' : A' →* B') where
  /-- The top group isomorphism `A ≃* A'`. -/
  equivTop : A ≃* A'
  /-- The base group isomorphism `B ≃* B'`. -/
  equivBot : B ≃* B'
  /-- Boundary compatibility. -/
  comm_bdy' (a : A) : bdy' (equivTop a) = equivBot (bdy a)
  /-- Action equivariance. -/
  map_smul' (b : B) (a : A) : equivTop (b • a) = equivBot b • equivTop a

namespace GeneralizedCrossedModuleEquiv

section Basic

variable {A₁ B₁ A₂ B₂ A₃ B₃ : Type*}
  [Group A₁] [MulGroupWithAction A₁] [Group B₁] [MulGroupWithAction B₁]
  [MulDistribMulAction B₁ A₁]
  [Group A₂] [MulGroupWithAction A₂] [Group B₂] [MulGroupWithAction B₂]
  [MulDistribMulAction B₂ A₂]
  [Group A₃] [MulGroupWithAction A₃] [Group B₃] [MulGroupWithAction B₃]
  [MulDistribMulAction B₃ A₃]
  {bdy₁ : A₁ →* B₁} {bdy₂ : A₂ →* B₂} {bdy₃ : A₃ →* B₃}

/-- Boundary compatibility for an isomorphism of generalized crossed modules. -/
@[simp, grind =]
theorem comm_bdy (e : GeneralizedCrossedModuleEquiv bdy₁ bdy₂) (a : A₁) :
    bdy₂ (e.equivTop a) = e.equivBot (bdy₁ a) := e.comm_bdy' a

/-- Action equivariance for an isomorphism of generalized crossed modules. -/
@[simp, grind =]
theorem equivTop_smul (e : GeneralizedCrossedModuleEquiv bdy₁ bdy₂) (b : B₁) (a : A₁) :
    e.equivTop (b • a) = e.equivBot b • e.equivTop a := e.map_smul' b a

/-- Underlying morphism of a `GeneralizedCrossedModuleEquiv`. -/
@[expose]
def toGeneralizedCrossedModuleHom (e : GeneralizedCrossedModuleEquiv bdy₁ bdy₂) :
    GeneralizedCrossedModuleHom bdy₁ bdy₂ where
  homTop := e.equivTop.toMonoidHom
  homBot := e.equivBot.toMonoidHom
  comm_bdy' := e.comm_bdy'
  map_smul' := e.map_smul'

/-- Top component of the underlying morphism of an equivalence. -/
@[simp]
theorem toGeneralizedCrossedModuleHom_homTop (e : GeneralizedCrossedModuleEquiv bdy₁ bdy₂) :
    e.toGeneralizedCrossedModuleHom.homTop = e.equivTop.toMonoidHom := rfl

/-- Base component of the underlying morphism of an equivalence. -/
@[simp]
theorem toGeneralizedCrossedModuleHom_homBot (e : GeneralizedCrossedModuleEquiv bdy₁ bdy₂) :
    e.toGeneralizedCrossedModuleHom.homBot = e.equivBot.toMonoidHom := rfl

/-- Reflexivity of isomorphism of generalized crossed modules. -/
@[expose]
def refl (bdy : A₁ →* B₁) : GeneralizedCrossedModuleEquiv bdy bdy where
  equivTop := MulEquiv.refl A₁
  equivBot := MulEquiv.refl B₁
  comm_bdy' _ := rfl
  map_smul' _ _ := rfl

/-- Inverse of an isomorphism of generalized crossed modules. -/
@[expose]
def symm (e : GeneralizedCrossedModuleEquiv bdy₁ bdy₂) :
    GeneralizedCrossedModuleEquiv bdy₂ bdy₁ where
  equivTop := e.equivTop.symm
  equivBot := e.equivBot.symm
  comm_bdy' a₂ := by
    apply e.equivBot.injective
    rw [e.equivBot.apply_symm_apply, ← e.comm_bdy, e.equivTop.apply_symm_apply]
  map_smul' b₂ a₂ := by
    apply e.equivTop.injective
    rw [e.equivTop.apply_symm_apply, e.equivTop_smul, e.equivBot.apply_symm_apply,
      e.equivTop.apply_symm_apply]

/-- Composition (transitivity) of isomorphisms of generalized crossed modules. -/
@[expose]
def trans (e₁ : GeneralizedCrossedModuleEquiv bdy₁ bdy₂)
    (e₂ : GeneralizedCrossedModuleEquiv bdy₂ bdy₃) :
    GeneralizedCrossedModuleEquiv bdy₁ bdy₃ where
  equivTop := e₁.equivTop.trans e₂.equivTop
  equivBot := e₁.equivBot.trans e₂.equivBot
  comm_bdy' a := by simp only [MulEquiv.trans_apply, comm_bdy]
  map_smul' b a := by simp only [MulEquiv.trans_apply, equivTop_smul]

/-- Upgrade a componentwise bijective `GeneralizedCrossedModuleHom` to an isomorphism. -/
@[expose]
noncomputable def ofBijective (f : GeneralizedCrossedModuleHom bdy₁ bdy₂)
    (hTop : Function.Bijective f.homTop) (hBot : Function.Bijective f.homBot) :
    GeneralizedCrossedModuleEquiv bdy₁ bdy₂ where
  equivTop := MulEquiv.ofBijective f.homTop hTop
  equivBot := MulEquiv.ofBijective f.homBot hBot
  comm_bdy' := f.comm_bdy'
  map_smul' := f.map_smul'

end Basic

end GeneralizedCrossedModuleEquiv

/-! ### 4. Transport Along Isomorphisms in `Gr•` -/

namespace IsGeneralizedCrossedModule

section Transport

variable {A B A' B' : Type*}
  [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B] [MulDistribMulAction B A]
  [Group A'] [MulGroupWithAction A'] [Group B'] [MulGroupWithAction B']

/-- Transported action of `B'` on `A` along an isomorphism `f : B ≃_Gr• B'`, defined by
`b' • a = f.symm b' • a`. -/
@[expose, instance_reducible]
def transportCodAction (f : MulGroupWithActionEquiv B B') : MulDistribMulAction B' A where
  smul b' a := f.symm b' • a
  one_smul a := by
    change f.symm 1 • a = a
    rw [map_one, one_smul]
  mul_smul b₁' b₂' a := by
    change f.symm (b₁' * b₂') • a = f.symm b₁' • (f.symm b₂' • a)
    rw [map_mul, mul_smul]
  smul_one b' := by
    change f.symm b' • (1 : A) = 1
    exact smul_one _
  smul_mul b' a₁ a₂ := by
    change f.symm b' • (a₁ * a₂) = (f.symm b' • a₁) * (f.symm b' • a₂)
    exact smul_mul' _ _ _

/-- Transported generalized crossed module `(A, B', f ∘ α)` along `f : B ≃_Gr• B'`. -/
theorem transportCod {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    (f : MulGroupWithActionEquiv B B') :
    @IsGeneralizedCrossedModule A B' _ _ _ _ (transportCodAction f)
      (f.toMulEquiv.toMonoidHom.comp bdy) :=
  let _ : MulDistribMulAction B' A := transportCodAction f
  { bdy_smul := fun b' a ↦ by
      change f (bdy (f.symm b' • a)) = MulGroupWithAction.selfAct b' (f (bdy a))
      rw [bdy_smul, f.map_selfAct, f.apply_symm_apply]
    peiffer := fun a a₁ ↦ by
      change f.symm (f (bdy a)) • a₁ = MulGroupWithAction.selfAct a a₁
      rw [f.symm_apply_apply, peiffer (bdy := bdy)] }

/-- The canonical isomorphism `(A, B, α) ≃ (A, B', f ∘ α)` induced by `f : B ≃_Gr• B'`. -/
@[expose]
def transportCodEquiv (bdy : A →* B) (f : MulGroupWithActionEquiv B B') :
    @GeneralizedCrossedModuleEquiv A B A B' _ _ _ _ _ _ _ _ _ (transportCodAction f)
      bdy (f.toMulEquiv.toMonoidHom.comp bdy) :=
  let _ : MulDistribMulAction B' A := transportCodAction f
  { equivTop := MulEquiv.refl A
    equivBot := f.toMulEquiv
    comm_bdy' := fun _ ↦ rfl
    map_smul' := fun b a ↦ by
      change b • a = f.symm (f b) • a
      rw [f.symm_apply_apply] }

/-- Transported action of `B` on `A'` along an isomorphism `g : A' ≃_Gr• A`, defined by
`b • a' = g.symm (b • g a')`. -/
@[expose, instance_reducible]
def transportDomAction (g : MulGroupWithActionEquiv A' A) : MulDistribMulAction B A' where
  smul b a' := g.symm (b • g a')
  one_smul a' := by
    change g.symm ((1 : B) • g a') = a'
    rw [one_smul, g.symm_apply_apply]
  mul_smul b₁ b₂ a' := by
    change g.symm ((b₁ * b₂) • g a') = g.symm (b₁ • g (g.symm (b₂ • g a')))
    rw [g.apply_symm_apply, mul_smul]
  smul_one b := by
    change g.symm (b • g 1) = 1
    rw [map_one, smul_one, map_one]
  smul_mul b a₁' a₂' := by
    change g.symm (b • g (a₁' * a₂')) = g.symm (b • g a₁') * g.symm (b • g a₂')
    rw [map_mul, smul_mul', map_mul]

/-- Transported generalized crossed module `(A', B, α ∘ g)` along `g : A' ≃_Gr• A`. -/
theorem transportDom {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    (g : MulGroupWithActionEquiv A' A) :
    @IsGeneralizedCrossedModule A' B _ _ _ _ (transportDomAction g)
      (bdy.comp g.toMulEquiv.toMonoidHom) :=
  let _ : MulDistribMulAction B A' := transportDomAction g
  { bdy_smul := fun b a' ↦ by
      change bdy (g (g.symm (b • g a'))) = MulGroupWithAction.selfAct b (bdy (g a'))
      rw [g.apply_symm_apply, bdy_smul]
    peiffer := fun a' a₁' ↦ by
      change g.symm (bdy (g a') • g a₁') = MulGroupWithAction.selfAct a' a₁'
      rw [peiffer (bdy := bdy), ← g.map_selfAct, g.symm_apply_apply] }

/-- The canonical isomorphism `(A', B, α ∘ g) ≃ (A, B, α)` induced by `g : A' ≃_Gr• A`. -/
@[expose]
def transportDomEquiv (bdy : A →* B) (g : MulGroupWithActionEquiv A' A) :
    @GeneralizedCrossedModuleEquiv A' B A B _ _ _ _ (transportDomAction g) _ _ _ _ _
      (bdy.comp g.toMulEquiv.toMonoidHom) bdy :=
  let _ : MulDistribMulAction B A' := transportDomAction g
  { equivTop := g.toMulEquiv
    equivBot := MulEquiv.refl B
    comm_bdy' := fun _ ↦ rfl
    map_smul' := fun b a' ↦ by
      change g (g.symm (b • g a')) = b • g a'
      rw [g.apply_symm_apply] }

/-- Transported action of `B'` on `A'` along `f : B ≃_Gr• B'` and `g : A' ≃_Gr• A`, defined by
`b' • a' = g.symm (f.symm b' • g a')`. -/
@[expose, instance_reducible]
def transportBothAction (f : MulGroupWithActionEquiv B B') (g : MulGroupWithActionEquiv A' A) :
    MulDistribMulAction B' A' where
  smul b' a' := g.symm (f.symm b' • g a')
  one_smul a' := by
    change g.symm (f.symm 1 • g a') = a'
    rw [map_one, one_smul, g.symm_apply_apply]
  mul_smul b₁' b₂' a' := by
    change g.symm (f.symm (b₁' * b₂') • g a') =
      g.symm (f.symm b₁' • g (g.symm (f.symm b₂' • g a')))
    rw [g.apply_symm_apply, map_mul, mul_smul]
  smul_one b' := by
    change g.symm (f.symm b' • g 1) = 1
    rw [map_one, smul_one, map_one]
  smul_mul b' a₁' a₂' := by
    change g.symm (f.symm b' • g (a₁' * a₂')) =
      g.symm (f.symm b' • g a₁') * g.symm (f.symm b' • g a₂')
    rw [map_mul, smul_mul', map_mul]

/-- Transported generalized crossed module `(A', B', f ∘ α ∘ g)` along `f : B ≃_Gr• B'` and
`g : A' ≃_Gr• A`. -/
theorem transportBoth {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    (f : MulGroupWithActionEquiv B B') (g : MulGroupWithActionEquiv A' A) :
    @IsGeneralizedCrossedModule A' B' _ _ _ _ (transportBothAction f g)
      ((f.toMulEquiv.toMonoidHom.comp bdy).comp g.toMulEquiv.toMonoidHom) :=
  let _ : MulDistribMulAction B' A' := transportBothAction f g
  { bdy_smul := fun b' a' ↦ by
      change f (bdy (g (g.symm (f.symm b' • g a')))) =
        MulGroupWithAction.selfAct b' (f (bdy (g a')))
      rw [g.apply_symm_apply, bdy_smul, f.map_selfAct, f.apply_symm_apply]
    peiffer := fun a' a₁' ↦ by
      change g.symm (f.symm (f (bdy (g a'))) • g a₁') = MulGroupWithAction.selfAct a' a₁'
      rw [f.symm_apply_apply, peiffer (bdy := bdy), ← g.map_selfAct, g.symm_apply_apply] }

/-- The canonical isomorphism `(A', B', f ∘ α ∘ g) ≃ (A, B, α)`. -/
@[expose]
def transportBothEquiv (bdy : A →* B)
    (f : MulGroupWithActionEquiv B B') (g : MulGroupWithActionEquiv A' A) :
    @GeneralizedCrossedModuleEquiv A' B' A B _ _ _ _ (transportBothAction f g) _ _ _ _ _
      ((f.toMulEquiv.toMonoidHom.comp bdy).comp g.toMulEquiv.toMonoidHom) bdy :=
  let _ : MulDistribMulAction B' A' := transportBothAction f g
  { equivTop := g.toMulEquiv
    equivBot := f.symm.toMulEquiv
    comm_bdy' := fun a' ↦ by
      change bdy (g a') = f.symm (f (bdy (g a')))
      rw [f.symm_apply_apply]
    map_smul' := fun b' a' ↦ by
      change g (g.symm (f.symm b' • g a')) = f.symm b' • g a'
      rw [g.apply_symm_apply] }

end Transport

end IsGeneralizedCrossedModule

/-! ### 5. The Category `GeneralizedCrossedModuleCat` ($\mathsf{GXMod}$) -/

namespace CategoryTheory

open _root_.CategoryTheory

universe u

/-- A bundled generalized crossed module as an object of the category `GeneralizedCrossedModuleCat`
($\mathsf{GXMod}$). -/
structure GeneralizedCrossedModuleCat : Type (u + 1) where
  /-- The top group with action `A`. -/
  top : MulGroupWithActionCat.{u}
  /-- The base group with action `B`. -/
  bot : MulGroupWithActionCat.{u}
  /-- Left action of `bot` on `top` by group automorphisms. -/
  [act : MulDistribMulAction bot top]
  /-- Boundary group homomorphism `top →* bot`. -/
  bdy : top →* bot
  /-- Proof that `bdy` is a generalized crossed module. -/
  [isGenCrossed : IsGeneralizedCrossedModule bdy]

attribute [instance] GeneralizedCrossedModuleCat.act GeneralizedCrossedModuleCat.isGenCrossed

namespace GeneralizedCrossedModuleCat

/-- Construct an object of `GeneralizedCrossedModuleCat` from unbundled data. -/
abbrev of {A B : Type u} [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B]
    [act : MulDistribMulAction B A] (bdy : A →* B) [h : IsGeneralizedCrossedModule bdy] :
    GeneralizedCrossedModuleCat.{u} :=
  { top := MulGroupWithActionCat.of A
    bot := MulGroupWithActionCat.of B
    act := act
    bdy := bdy
    isGenCrossed := h }

/-- Morphisms in `GeneralizedCrossedModuleCat` wrap `GeneralizedCrossedModuleHom`. -/
@[ext]
structure Hom (X Y : GeneralizedCrossedModuleCat.{u}) where
  /-- The underlying `GeneralizedCrossedModuleHom`. -/
  hom : GeneralizedCrossedModuleHom X.bdy Y.bdy

/-- Category structure on `GeneralizedCrossedModuleCat`. -/
instance instCategory : Category GeneralizedCrossedModuleCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨GeneralizedCrossedModuleHom.id X.bdy⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := Hom.ext (GeneralizedCrossedModuleHom.comp_id _)
  comp_id _ := Hom.ext (GeneralizedCrossedModuleHom.id_comp _)
  assoc _ _ _ := Hom.ext (GeneralizedCrossedModuleHom.comp_assoc _ _ _)

/-- Package a `GeneralizedCrossedModuleHom` as a morphism in `GeneralizedCrossedModuleCat`. -/
@[expose]
def ofHom {X Y : GeneralizedCrossedModuleCat.{u}}
    (f : GeneralizedCrossedModuleHom X.bdy Y.bdy) : X ⟶ Y :=
  ⟨f⟩

/-- Unwrapping `ofHom` recovers the underlying `GeneralizedCrossedModuleHom`. -/
@[simp]
theorem hom_ofHom {X Y : GeneralizedCrossedModuleCat.{u}}
    (f : GeneralizedCrossedModuleHom X.bdy Y.bdy) : (ofHom f).hom = f := rfl

/-- Underlying `GeneralizedCrossedModuleHom` of an identity morphism. -/
@[simp]
theorem hom_id (X : GeneralizedCrossedModuleCat.{u}) :
    (𝟙 X : X ⟶ X).hom = GeneralizedCrossedModuleHom.id X.bdy := rfl

/-- Underlying `GeneralizedCrossedModuleHom` of a composite morphism. -/
@[simp]
theorem hom_comp {X Y Z : GeneralizedCrossedModuleCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extensionality for morphisms in `GeneralizedCrossedModuleCat`. -/
@[ext]
theorem hom_ext {X Y : GeneralizedCrossedModuleCat.{u}} {f g : X ⟶ Y}
    (hTop : f.hom.homTop = g.hom.homTop) (hBot : f.hom.homBot = g.hom.homBot) : f = g :=
  Hom.ext (GeneralizedCrossedModuleHom.ext hTop hBot)

/-- Convert a `GeneralizedCrossedModuleEquiv` into a categorical isomorphism. -/
@[expose]
def isoOfEquiv {X Y : GeneralizedCrossedModuleCat.{u}}
    (e : GeneralizedCrossedModuleEquiv X.bdy Y.bdy) : X ≅ Y where
  hom := ofHom e.toGeneralizedCrossedModuleHom
  inv := ofHom e.symm.toGeneralizedCrossedModuleHom
  hom_inv_id := by
    ext x
    · exact e.equivTop.symm_apply_apply x
    · exact e.equivBot.symm_apply_apply x
  inv_hom_id := by
    ext y
    · exact e.equivTop.apply_symm_apply y
    · exact e.equivBot.apply_symm_apply y

/-- Convert a categorical isomorphism in `GeneralizedCrossedModuleCat` to a
`GeneralizedCrossedModuleEquiv`. -/
@[expose]
def equivOfIso {X Y : GeneralizedCrossedModuleCat.{u}} (e : X ≅ Y) :
    GeneralizedCrossedModuleEquiv X.bdy Y.bdy where
  equivTop :=
    { toFun := e.hom.hom.homTop
      invFun := e.inv.hom.homTop
      left_inv := fun a ↦ by
        have h := congrArg (fun m : X ⟶ X ↦ m.hom.homTop a) e.hom_inv_id
        exact h
      right_inv := fun a ↦ by
        have h := congrArg (fun m : Y ⟶ Y ↦ m.hom.homTop a) e.inv_hom_id
        exact h
      map_mul' := e.hom.hom.homTop.map_mul }
  equivBot :=
    { toFun := e.hom.hom.homBot
      invFun := e.inv.hom.homBot
      left_inv := fun b ↦ by
        have h := congrArg (fun m : X ⟶ X ↦ m.hom.homBot b) e.hom_inv_id
        exact h
      right_inv := fun b ↦ by
        have h := congrArg (fun m : Y ⟶ Y ↦ m.hom.homBot b) e.inv_hom_id
        exact h
      map_mul' := e.hom.hom.homBot.map_mul }
  comm_bdy' := e.hom.hom.comm_bdy'
  map_smul' := e.hom.hom.map_smul'

end GeneralizedCrossedModuleCat

end CategoryTheory

end PaperLib
