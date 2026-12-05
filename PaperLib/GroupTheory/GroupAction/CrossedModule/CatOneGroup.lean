module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# $\mathrm{cat}^1$-Groups and Loday's Equivalence

This module develops **Jean-Louis Loday's theory of $\mathrm{cat}^1$-groups** (1982) as internal
groupoids in the category of groups and establishes Loday's equivalence with crossed modules:

- **$\mathrm{cat}^1$-groups and intrinsic endomorphisms** (`PaperLib.IsCatOneGroup`,
  `PaperLib.IsCatOneEndo`, `PaperLib.CatOneGroupHom`, `PaperLib.CatOneGroupEquiv`): quintuples
  $(L, G, s, t, e)$, mutual-absorption endomorphisms $(S, T)$ realized over
  $\mathrm{im}(S) = \mathrm{im}(T)$, morphisms, and equivalences.
- **Internal groupoid and middle-four interchange** (`PaperLib.IsCatOneGroup.vertComp`,
  `PaperLib.IsCatOneGroup.vertInv`, `PaperLib.IsCatOneGroup.vertComp_mul_vertComp`): unique
  factorizations, vertical composition $x \circ_{\mathrm{v}} y = x\,e(s(x))^{-1}\,y$, inverse
  $x^\dagger = e(s(x))\,x^{-1}\,e(t(x))$, groupoid laws, and middle-four interchange.
- **Semidirect realization and Peiffer criterion** (`PaperLib.CrossedSemidirect`,
  `PaperLib.catOneSource`, `PaperLib.catOneTarget`, `PaperLib.catOneEmbed`,
  `PaperLib.isCatOneGroup_semidirect_iff_isCrossedModule`): $T \rtimes G$ is a
  $\mathrm{cat}^1$-group iff $\partial$ is crossed, with order-$36$ positive and negative witnesses
  on $S_3$.
- **Loday's equivalence and homotopy groups** (`PaperLib.CatOneKer`, `PaperLib.catOneKerBdy`,
  `PaperLib.lodayCatOneEquiv`, `PaperLib.lodayCrossedModuleEquiv`,
  `PaperLib.CatOneGroupHom.toCrossedModuleHom`, `PaperLib.CrossedModuleHom.toCatOneGroupHom`,
  `PaperLib.kerCatOneKerBdyMulEquiv`, `PaperLib.piOneCatOneKerBdyMulEquiv`): source-kernel crossed
  modules, natural quasi-inverse equivalences, and $\pi_2, \pi_1$ formulas.

## Main definitions

- `PaperLib.IsCatOneGroup`, `PaperLib.IsCatOneEndo`, `PaperLib.CatOneGroupHom`,
  `PaperLib.CatOneGroupEquiv`, `PaperLib.IsCatOneEndo.targetRangeRestrict`,
  `PaperLib.IsCatOneGroup.vertComp`, `PaperLib.IsCatOneGroup.vertInv`.
- `PaperLib.CrossedSemidirect`, `PaperLib.catOneSource`, `PaperLib.catOneTarget`,
  `PaperLib.catOneEmbed`.
- `PaperLib.CatOneKer`, `PaperLib.catOneKerBdy`, `PaperLib.lodayTotalMulEquiv`,
  `PaperLib.lodayCatOneEquiv`, `PaperLib.lodayTopMulEquiv`, `PaperLib.lodayCrossedModuleEquiv`,
  `PaperLib.CatOneGroupHom.toCrossedModuleHom`, `PaperLib.CrossedModuleHom.toCatOneGroupHom`,
  `PaperLib.kerCatOneKerBdyMulEquiv`, `PaperLib.CatOneTargetImage`,
  `PaperLib.piOneCatOneKerBdyMulEquiv`.

## Main results

- `PaperLib.isCatOneGroup_iff_commutator_ker_eq_bot`, `PaperLib.IsCatOneEndo.isCatOneGroup_range`,
  `PaperLib.IsCatOneGroup.isCatOneEndo`, `PaperLib.CatOneGroupEquiv.isCatOneGroup_iff`.
- `PaperLib.IsCatOneGroup.existsUnique_ker_source_mul_embed`,
  `PaperLib.IsCatOneGroup.vertComp_assoc`, `PaperLib.IsCatOneGroup.vertComp_mul_vertComp`.
- `PaperLib.isCatOneGroup_semidirect_iff_isCrossedModule`, `PaperLib.IsCatOneGroup.instSemidirect`,
  `PaperLib.exists_retractions_and_not_isCatOneGroup_perm_fin3`.
- `PaperLib.CatOneKer.instIsCrossedModuleBdy`, `PaperLib.lodayCatOneEquiv_naturality`,
  `PaperLib.lodayCrossedModuleEquiv_naturality`, `PaperLib.IsCatOneGroup.normal_map_target_ker`.

## References

- J.-L. Loday, *Spaces with finitely many non-trivial homotopy groups*, J. Pure Appl. Algebra 24
  (1982), no. 2, 179–202, DOI: `10.1016/0022-4049(82)90014-7`.
- R. Brown and C. B. Spencer, *$G$-groupoids, crossed modules and the fundamental groupoid of a
  topological group*, Indag. Math. 79 (1976), no. 4, 296–302,
  DOI: `10.1016/1385-7258(76)90068-8`.
- R. Brown, P. J. Higgins, and R. Sivera, *Nonabelian Algebraic Topology*, EMS Press (2011),
  DOI: `10.4171/083`.
-/

public section

open scoped commutatorElement

namespace PaperLib

open scoped IsPrecrossedModule IsCrossedModule

/-! ### 1. $\mathrm{cat}^1$-Groups, Intrinsic Endomorphisms, and Morphisms -/
section Defs
variable {L G : Type*} [Group L] [Group G]
/-- $\mathrm{cat}^1$-group structure: $s \circ e = 1_G = t \circ e$ and $[\ker s, \ker t] = 1$. -/
class IsCatOneGroup (s t : L →* G) (e : G →* L) : Prop where
  /-- Source retraction identity $s(e(g)) = g$. -/
  source_embed (g : G) : s (e g) = g
  /-- Target retraction identity $t(e(g)) = g$. -/
  target_embed (g : G) : t (e g) = g
  /-- Kernel commutation law: elements of $\ker(s)$ commute with elements of $\ker(t)$ in $L$. -/
  commute_ker ⦃x y : L⦄ : x ∈ s.ker → y ∈ t.ker → Commute x y

/-- Characterization of `IsCatOneGroup s t e` by retraction and kernel-commutation laws. -/
theorem isCatOneGroup_iff {s t : L →* G} {e : G →* L} :
    IsCatOneGroup s t e ↔ (∀ g : G, s (e g) = g) ∧ (∀ g : G, t (e g) = g) ∧
      (∀ ⦃x y : L⦄, x ∈ s.ker → y ∈ t.ker → Commute x y) :=
  ⟨fun h ↦ ⟨h.source_embed, h.target_embed, h.commute_ker⟩, fun ⟨hs, ht, hc⟩ ↦ ⟨hs, ht, hc⟩⟩

/-- Characterization of `IsCatOneGroup s t e` via `⁅s.ker, t.ker⁆ = ⊥`. -/
theorem isCatOneGroup_iff_commutator_ker_eq_bot {s t : L →* G} {e : G →* L} :
    IsCatOneGroup s t e ↔
      s.comp e = MonoidHom.id G ∧ t.comp e = MonoidHom.id G ∧ ⁅s.ker, t.ker⁆ = ⊥ := by
  rw [isCatOneGroup_iff, Subgroup.commutator_eq_bot_iff_le_centralizer]
  refine ⟨fun ⟨hs, ht, hc⟩ ↦ ⟨by ext g; exact hs g, by ext g; exact ht g,
    fun _ hx _ hy ↦ (hc hx hy).symm⟩, fun ⟨hs, ht, hc⟩ ↦ ⟨fun g ↦ DFunLike.congr_fun hs g,
    fun g ↦ DFunLike.congr_fun ht g, fun _ _ hx hy ↦ (hc hx _ hy).symm⟩⟩
end Defs
namespace IsCatOneGroup
section Basic
variable {L G : Type*} [Group L] [Group G]
/-- Composite identity $s \circ e = \mathrm{id}_G$. -/
theorem s_comp_e (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] : s.comp e = MonoidHom.id G := by
  ext g; exact source_embed (t := t) g

/-- Composite identity $t \circ e = \mathrm{id}_G$. -/
theorem t_comp_e (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] : t.comp e = MonoidHom.id G := by
  ext g; exact target_embed (s := s) g

/-- Injectivity of the unit section `e : G →* L`. -/
theorem e_injective (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] : Function.Injective e :=
  Function.LeftInverse.injective (source_embed (s := s) (t := t))

/-- Surjectivity of the source homomorphism `s : L →* G`. -/
theorem s_surjective (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] : Function.Surjective s :=
  Function.RightInverse.surjective (source_embed (s := s) (t := t) (e := e))

/-- Surjectivity of the target homomorphism `t : L →* G`. -/
theorem t_surjective (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] : Function.Surjective t :=
  Function.RightInverse.surjective (target_embed (s := s) (t := t) (e := e))

/-- Explicit commutation $x y = y x$ for $x \in \ker(s)$ and $y \in \ker(t)$. -/
theorem mul_comm_of_mem_ker {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e] {x y : L}
    (hx : x ∈ s.ker) (hy : y ∈ t.ker) : x * y = y * x := commute_ker (e := e) hx hy

/-- Explicit commutation $y x = x y$ for $y \in \ker(t)$ and $x \in \ker(s)$. -/
theorem mul_comm_of_mem_ker_symm {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e] {x y : L}
    (hx : x ∈ s.ker) (hy : y ∈ t.ker) : y * x = x * y := (commute_ker (e := e) hx hy).symm

/-- Vanishing of the mixed commutator subgroup $[\ker(s), \ker(t)] = \bot$. -/
theorem commutator_ker_eq_bot (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    ⁅s.ker, t.ker⁆ = ⊥ :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun _ hx _ hy ↦
    (commute_ker (e := e) hx hy).symm

/-- Symmetry of `IsCatOneGroup` under swapping the source `s` and target `t`. -/
theorem symm {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e] : IsCatOneGroup t s e :=
  ⟨target_embed (s := s), source_embed (t := t), fun _ _ hx hy ↦ (commute_ker (e := e) hy hx).symm⟩
end Basic
end IsCatOneGroup
section EndoDefs
variable {L : Type*} [Group L]
/-- Intrinsic $\mathrm{cat}^1$ pair: $S \circ T = T$, $T \circ S = S$, $[\ker S, \ker T] = 1$. -/
class IsCatOneEndo (S T : L →* L) : Prop where
  /-- Left absorption identity $S(T(\ell)) = T(\ell)$. -/
  source_target (l : L) : S (T l) = T l
  /-- Right absorption identity $T(S(\ell)) = S(\ell)$. -/
  target_source (l : L) : T (S l) = S l
  /-- Kernel commutation law: elements of $\ker(S)$ commute with elements of $\ker(T)$ in $L$. -/
  commute_ker ⦃x y : L⦄ : x ∈ S.ker → y ∈ T.ker → Commute x y

/-- Characterization of `IsCatOneEndo S T` by mutual absorption and kernel commutation. -/
theorem isCatOneEndo_iff {S T : L →* L} :
    IsCatOneEndo S T ↔ (∀ l : L, S (T l) = T l) ∧ (∀ l : L, T (S l) = S l) ∧
      (∀ ⦃x y : L⦄, x ∈ S.ker → y ∈ T.ker → Commute x y) :=
  ⟨fun h ↦ ⟨h.source_target, h.target_source, h.commute_ker⟩, fun ⟨hst, hts, hc⟩ ↦ ⟨hst, hts, hc⟩⟩
end EndoDefs
namespace IsCatOneEndo
section Basic
variable {L : Type*} [Group L]
@[simp, grind =] theorem source_target_apply {S T : L →* L} [IsCatOneEndo S T] (l : L) :
    S (T l) = T l := source_target l

@[simp, grind =] theorem target_source_apply {S T : L →* L} [IsCatOneEndo S T] (l : L) :
    T (S l) = S l := target_source l

@[simp] theorem source_comp_target (S T : L →* L) [IsCatOneEndo S T] : S.comp T = T := by
  ext l; exact source_target l

@[simp] theorem target_comp_source (S T : L →* L) [IsCatOneEndo S T] : T.comp S = S := by
  ext l; exact target_source l

/-- Idempotence $S(S(\ell)) = S(\ell)$ of the source endomorphism `S`. -/
theorem source_idem (S T : L →* L) [IsCatOneEndo S T] (l : L) : S (S l) = S l := by
  rw [← target_source (T := T) l, source_target, target_source]

/-- Idempotence $T(T(\ell)) = T(\ell)$ of the target endomorphism `T`. -/
theorem target_idem (S T : L →* L) [IsCatOneEndo S T] (l : L) : T (T l) = T l := by
  rw [← source_target (S := S) l, target_source, source_target]

/-- Composite idempotence $S \circ S = S$. -/
theorem source_comp_self (S T : L →* L) [IsCatOneEndo S T] : S.comp S = S := by
  ext l; exact source_idem S T l

/-- Composite idempotence $T \circ T = T$. -/
theorem target_comp_self (S T : L →* L) [IsCatOneEndo S T] : T.comp T = T := by
  ext l; exact target_idem S T l

/-- Equality of images $\mathrm{im}(S) = \mathrm{im}(T)$ as subgroups of `L`. -/
theorem range_eq_range (S T : L →* L) [IsCatOneEndo S T] : S.range = T.range :=
  le_antisymm (fun _ ⟨l, hl⟩ ↦ ⟨S l, by rw [target_source, hl]⟩)
    (fun _ ⟨l, hl⟩ ↦ ⟨T l, by rw [source_target, hl]⟩)

/-- Elements of `S.range` are fixed by `S`. -/
theorem source_eq_self_of_mem_range (S T : L →* L) [IsCatOneEndo S T] {g : L} (hg : g ∈ S.range) :
    S g = g := by obtain ⟨l, rfl⟩ := hg; exact source_idem S T l

/-- Elements of `S.range` are fixed by `T`. -/
theorem target_eq_self_of_mem_range {S T : L →* L} [IsCatOneEndo S T] {g : L} (hg : g ∈ S.range) :
    T g = g := by obtain ⟨l, rfl⟩ := hg; exact target_source l

/-- Vanishing of the mixed commutator subgroup $[\ker(S), \ker(T)] = \bot$. -/
theorem commutator_ker_eq_bot (S T : L →* L) [IsCatOneEndo S T] : ⁅S.ker, T.ker⁆ = ⊥ :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun _ hx _ hy ↦
    (commute_ker (S := S) (T := T) hx hy).symm

/-- Corestricted target homomorphism $L \to_* \mathrm{im}(S)$ of an `IsCatOneEndo` pair. -/
@[expose] def targetRangeRestrict (S T : L →* L) [IsCatOneEndo S T] : L →* S.range :=
  T.codRestrict S.range fun l ↦ ⟨T l, source_target l⟩

@[simp, norm_cast] theorem coe_targetRangeRestrict (S T : L →* L) [IsCatOneEndo S T] (l : L) :
    ((targetRangeRestrict S T l : S.range) : L) = T l := rfl

@[simp] theorem ker_targetRangeRestrict (S T : L →* L) [IsCatOneEndo S T] :
    (targetRangeRestrict S T).ker = T.ker := by ext l; simp [MonoidHom.mem_ker, Subtype.ext_iff]

/-- Every `IsCatOneEndo S T` induces an `IsCatOneGroup` over the common image `S.range`. -/
instance isCatOneGroup_range (S T : L →* L) [IsCatOneEndo S T] :
    IsCatOneGroup S.rangeRestrict (targetRangeRestrict S T) S.range.subtype where
  source_embed g := Subtype.ext (source_eq_self_of_mem_range S T g.2)
  target_embed g := Subtype.ext (target_eq_self_of_mem_range g.2)
  commute_ker _ _ hx hy := by
    rw [MonoidHom.ker_rangeRestrict] at hx; rw [ker_targetRangeRestrict] at hy
    exact commute_ker hx hy
end Basic
end IsCatOneEndo
/-- Every `IsCatOneGroup s t e` induces an intrinsic `IsCatOneEndo (e.comp s) (e.comp t)`. -/
theorem IsCatOneGroup.isCatOneEndo {L G : Type*} [Group L] [Group G] (s t : L →* G) (e : G →* L)
    [IsCatOneGroup s t e] : IsCatOneEndo (e.comp s) (e.comp t) where
  source_target l := by simp only [MonoidHom.comp_apply, IsCatOneGroup.source_embed (t := t)]
  target_source l := by simp only [MonoidHom.comp_apply, IsCatOneGroup.target_embed (s := s)]
  commute_ker _ _ hx hy := by
    have he := IsCatOneGroup.e_injective s t e
    exact IsCatOneGroup.commute_ker (e := e)
      (MonoidHom.mem_ker.mpr <| he <| by simpa [MonoidHom.mem_ker] using hx)
      (MonoidHom.mem_ker.mpr <| he <| by simpa [MonoidHom.mem_ker] using hy)

/-- A morphism between $\mathrm{cat}^1$-group diagrams `(s₁, t₁, e₁)` and `(s₂, t₂, e₂)`. -/
@[ext] structure CatOneGroupHom {L₁ G₁ L₂ G₂ : Type*} [Group L₁] [Group G₁] [Group L₂] [Group G₂]
    (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) (s₂ t₂ : L₂ →* G₂) (e₂ : G₂ →* L₂) where
  /-- The total group homomorphism `L₁ →* L₂`. -/
  homTotal : L₁ →* L₂
  /-- The base group homomorphism `G₁ →* G₂`. -/
  homBase : G₁ →* G₂
  /-- Compatibility with source homomorphisms (`CatOneGroupHom.comm_source`). -/
  comm_source' : ∀ l : L₁, s₂ (homTotal l) = homBase (s₁ l)
  /-- Compatibility with target homomorphisms (`CatOneGroupHom.comm_target`). -/
  comm_target' : ∀ l : L₁, t₂ (homTotal l) = homBase (t₁ l)
  /-- Compatibility with unit sections (`CatOneGroupHom.comm_embed`). -/
  comm_embed' : ∀ g : G₁, homTotal (e₁ g) = e₂ (homBase g)
namespace CatOneGroupHom
section Basic
variable {L₁ G₁ L₂ G₂ L₃ G₃ : Type*} [Group L₁] [Group G₁] [Group L₂] [Group G₂]
  [Group L₃] [Group G₃] {s₁ t₁ : L₁ →* G₁} {e₁ : G₁ →* L₁} {s₂ t₂ : L₂ →* G₂}
  {e₂ : G₂ →* L₂} {s₃ t₃ : L₃ →* G₃} {e₃ : G₃ →* L₃}
/-- Total component of a constructed `CatOneGroupHom`. -/
theorem mk_homTotal (Φ : L₁ →* L₂) (β : G₁ →* G₂) (hs : ∀ l, s₂ (Φ l) = β (s₁ l))
    (ht : ∀ l, t₂ (Φ l) = β (t₁ l)) (he : ∀ g, Φ (e₁ g) = e₂ (β g)) :
    (CatOneGroupHom.mk Φ β hs ht he).homTotal = Φ := rfl

/-- Base component of a constructed `CatOneGroupHom`. -/
theorem mk_homBase (Φ : L₁ →* L₂) (β : G₁ →* G₂) (hs : ∀ l, s₂ (Φ l) = β (s₁ l))
    (ht : ∀ l, t₂ (Φ l) = β (t₁ l)) (he : ∀ g, Φ (e₁ g) = e₂ (β g)) :
    (CatOneGroupHom.mk Φ β hs ht he).homBase = β := rfl

@[simp, grind =] theorem comm_source (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) (l : L₁) :
    s₂ (f.homTotal l) = f.homBase (s₁ l) := f.comm_source' l

@[simp, grind =] theorem comm_target (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) (l : L₁) :
    t₂ (f.homTotal l) = f.homBase (t₁ l) := f.comm_target' l

@[simp, grind =] theorem comm_embed (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) (g : G₁) :
    f.homTotal (e₁ g) = e₂ (f.homBase g) := f.comm_embed' g

@[simp] theorem source_comp_homTotal (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    s₂.comp f.homTotal = f.homBase.comp s₁ := by ext l; exact f.comm_source l

@[simp] theorem target_comp_homTotal (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    t₂.comp f.homTotal = f.homBase.comp t₁ := by ext l; exact f.comm_target l

@[simp] theorem homTotal_comp_embed (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    f.homTotal.comp e₁ = e₂.comp f.homBase := by ext g; exact f.comm_embed g

/-- The identity morphism on a $\mathrm{cat}^1$-group diagram `(s₁, t₁, e₁)`. -/
@[expose] def id (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) : CatOneGroupHom s₁ t₁ e₁ s₁ t₁ e₁ :=
  ⟨MonoidHom.id L₁, MonoidHom.id G₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem id_homTotal (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) :
    (id s₁ t₁ e₁).homTotal = MonoidHom.id L₁ := rfl

@[simp] theorem id_homBase (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) :
    (id s₁ t₁ e₁).homBase = MonoidHom.id G₁ := rfl

/-- Composition of morphisms of $\mathrm{cat}^1$-group diagrams. -/
@[expose] def comp (g : CatOneGroupHom s₂ t₂ e₂ s₃ t₃ e₃) (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    CatOneGroupHom s₁ t₁ e₁ s₃ t₃ e₃ :=
  ⟨g.homTotal.comp f.homTotal, g.homBase.comp f.homBase, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp⟩

@[simp] theorem comp_homTotal (g : CatOneGroupHom s₂ t₂ e₂ s₃ t₃ e₃)
    (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) : (g.comp f).homTotal = g.homTotal.comp f.homTotal := rfl

@[simp] theorem comp_homBase (g : CatOneGroupHom s₂ t₂ e₂ s₃ t₃ e₃)
    (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) : (g.comp f).homBase = g.homBase.comp f.homBase := rfl

@[simp] theorem comp_id (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) : f.comp (id s₁ t₁ e₁) = f := by
  ext <;> rfl

@[simp] theorem id_comp (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) : (id s₂ t₂ e₂).comp f = f := by
  ext <;> rfl

/-- Associativity of composition of `CatOneGroupHom`s. -/
theorem comp_assoc {L₄ G₄ : Type*} [Group L₄] [Group G₄] {s₄ t₄ : L₄ →* G₄} {e₄ : G₄ →* L₄}
    (h : CatOneGroupHom s₃ t₃ e₃ s₄ t₄ e₄) (g : CatOneGroupHom s₂ t₂ e₂ s₃ t₃ e₃)
    (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) : (h.comp g).comp f = h.comp (g.comp f) := rfl
end Basic
section EndMonoid
variable {L G : Type*} [Group L] [Group G] (s t : L →* G) (e : G →* L)
/-- Endomorphisms `CatOneGroupHom s t e s t e` form a monoid under composition. -/
instance instMonoid : Monoid (CatOneGroupHom s t e s t e) :=
  { one := id s t e, mul := comp, one_mul := id_comp, mul_one := comp_id,
    mul_assoc := fun _ _ _ ↦ rfl }

/-- Inhabited instance on `CatOneGroupHom s t e s t e` via the identity endomorphism. -/
instance instInhabited : Inhabited (CatOneGroupHom s t e s t e) := ⟨1⟩

/-- Definitional equality for `1 : CatOneGroupHom s t e s t e`. -/
lemma one_def : (1 : CatOneGroupHom s t e s t e) = CatOneGroupHom.id s t e := rfl

/-- Definitional equality for multiplication (composition) in `CatOneGroupHom s t e s t e`. -/
lemma mul_def (f g : CatOneGroupHom s t e s t e) : f * g = f.comp g := rfl

@[simp] theorem one_homTotal : (1 : CatOneGroupHom s t e s t e).homTotal = MonoidHom.id L := rfl

@[simp] theorem one_homBase : (1 : CatOneGroupHom s t e s t e).homBase = MonoidHom.id G := rfl

@[simp] theorem mul_homTotal (f g : CatOneGroupHom s t e s t e) :
    (f * g).homTotal = f.homTotal.comp g.homTotal := rfl

@[simp] theorem mul_homBase (f g : CatOneGroupHom s t e s t e) :
    (f * g).homBase = f.homBase.comp g.homBase := rfl
end EndMonoid
end CatOneGroupHom
/-- An equivalence between $\mathrm{cat}^1$-group diagrams `(s₁, t₁, e₁)` and `(s₂, t₂, e₂)`. -/
@[ext] structure CatOneGroupEquiv {L₁ G₁ L₂ G₂ : Type*} [Group L₁] [Group G₁] [Group L₂] [Group G₂]
    (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) (s₂ t₂ : L₂ →* G₂) (e₂ : G₂ →* L₂) where
  /-- The total group isomorphism `L₁ ≃* L₂`. -/
  equivTotal : L₁ ≃* L₂
  /-- The base group isomorphism `G₁ ≃* G₂`. -/
  equivBase : G₁ ≃* G₂
  /-- Compatibility with source homomorphisms (`CatOneGroupEquiv.comm_source`). -/
  comm_source' : ∀ l : L₁, s₂ (equivTotal l) = equivBase (s₁ l)
  /-- Compatibility with target homomorphisms (`CatOneGroupEquiv.comm_target`). -/
  comm_target' : ∀ l : L₁, t₂ (equivTotal l) = equivBase (t₁ l)
  /-- Compatibility with unit sections (`CatOneGroupEquiv.comm_embed`). -/
  comm_embed' : ∀ g : G₁, equivTotal (e₁ g) = e₂ (equivBase g)
namespace CatOneGroupEquiv
section Basic
variable {L₁ G₁ L₂ G₂ L₃ G₃ : Type*} [Group L₁] [Group G₁] [Group L₂] [Group G₂]
  [Group L₃] [Group G₃] {s₁ t₁ : L₁ →* G₁} {e₁ : G₁ →* L₁} {s₂ t₂ : L₂ →* G₂}
  {e₂ : G₂ →* L₂} {s₃ t₃ : L₃ →* G₃} {e₃ : G₃ →* L₃}
/-- Total component of a constructed `CatOneGroupEquiv`. -/
theorem mk_equivTotal (Φ : L₁ ≃* L₂) (β : G₁ ≃* G₂) (hs : ∀ l, s₂ (Φ l) = β (s₁ l))
    (ht : ∀ l, t₂ (Φ l) = β (t₁ l)) (he : ∀ g, Φ (e₁ g) = e₂ (β g)) :
    (CatOneGroupEquiv.mk Φ β hs ht he).equivTotal = Φ := rfl

/-- Base component of a constructed `CatOneGroupEquiv`. -/
theorem mk_equivBase (Φ : L₁ ≃* L₂) (β : G₁ ≃* G₂) (hs : ∀ l, s₂ (Φ l) = β (s₁ l))
    (ht : ∀ l, t₂ (Φ l) = β (t₁ l)) (he : ∀ g, Φ (e₁ g) = e₂ (β g)) :
    (CatOneGroupEquiv.mk Φ β hs ht he).equivBase = β := rfl

@[simp, grind =] theorem comm_source (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) (l : L₁) :
    s₂ (f.equivTotal l) = f.equivBase (s₁ l) := f.comm_source' l

@[simp, grind =] theorem comm_target (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) (l : L₁) :
    t₂ (f.equivTotal l) = f.equivBase (t₁ l) := f.comm_target' l

@[simp, grind =] theorem comm_embed (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) (g : G₁) :
    f.equivTotal (e₁ g) = e₂ (f.equivBase g) := f.comm_embed' g

/-- Forgetful conversion of a `CatOneGroupEquiv` into its underlying `CatOneGroupHom`. -/
@[expose] def toCatOneGroupHom (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂ :=
  ⟨f.equivTotal.toMonoidHom, f.equivBase.toMonoidHom, f.comm_source, f.comm_target, f.comm_embed⟩

@[simp] theorem toCatOneGroupHom_homTotal (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.toCatOneGroupHom.homTotal = f.equivTotal.toMonoidHom := rfl

@[simp] theorem toCatOneGroupHom_homBase (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.toCatOneGroupHom.homBase = f.equivBase.toMonoidHom := rfl

/-- Upgrade a `CatOneGroupHom` with bijective total and base maps to a `CatOneGroupEquiv`. -/
@[expose] noncomputable def ofBijective (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂)
    (hTotal : Function.Bijective f.homTotal) (hBase : Function.Bijective f.homBase) :
    CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂ :=
  ⟨MulEquiv.ofBijective f.homTotal hTotal, MulEquiv.ofBijective f.homBase hBase,
    f.comm_source, f.comm_target, f.comm_embed⟩

@[simp] theorem ofBijective_equivTotal_apply (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂)
    (hTotal : Function.Bijective f.homTotal) (hBase : Function.Bijective f.homBase) (l : L₁) :
    (ofBijective f hTotal hBase).equivTotal l = f.homTotal l := rfl

@[simp] theorem ofBijective_equivBase_apply (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂)
    (hTotal : Function.Bijective f.homTotal) (hBase : Function.Bijective f.homBase) (g : G₁) :
    (ofBijective f hTotal hBase).equivBase g = f.homBase g := rfl

/-- Identity equivalence on a $\mathrm{cat}^1$-group diagram `(s₁, t₁, e₁)`. -/
@[expose] def refl (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) : CatOneGroupEquiv s₁ t₁ e₁ s₁ t₁ e₁ :=
  ⟨MulEquiv.refl L₁, MulEquiv.refl G₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem refl_equivTotal (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) :
    (refl s₁ t₁ e₁).equivTotal = MulEquiv.refl L₁ := rfl

@[simp] theorem refl_equivBase (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) :
    (refl s₁ t₁ e₁).equivBase = MulEquiv.refl G₁ := rfl

/-- Inverse equivalence of a `CatOneGroupEquiv`. -/
@[expose] def symm (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) : CatOneGroupEquiv s₂ t₂ e₂ s₁ t₁ e₁ :=
  ⟨f.equivTotal.symm, f.equivBase.symm,
    fun _ ↦ f.equivBase.injective <| by simp [← f.comm_source],
    fun _ ↦ f.equivBase.injective <| by simp [← f.comm_target],
    fun _ ↦ f.equivTotal.injective <| by simp [f.comm_embed]⟩

@[simp] theorem symm_equivTotal (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.symm.equivTotal = f.equivTotal.symm := rfl

@[simp] theorem symm_equivBase (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.symm.equivBase = f.equivBase.symm := rfl

/-- Diagrammatic composition of equivalences (`(f₁.trans f₂) x = f₂ (f₁ x)`). -/
@[expose] def trans (f₁ : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂)
    (f₂ : CatOneGroupEquiv s₂ t₂ e₂ s₃ t₃ e₃) :
    CatOneGroupEquiv s₁ t₁ e₁ s₃ t₃ e₃ :=
  ⟨f₁.equivTotal.trans f₂.equivTotal, f₁.equivBase.trans f₂.equivBase, fun _ ↦ by simp,
    fun _ ↦ by simp, fun _ ↦ by simp⟩

@[simp] theorem trans_equivTotal (f₁ : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂)
    (f₂ : CatOneGroupEquiv s₂ t₂ e₂ s₃ t₃ e₃) :
    (f₁.trans f₂).equivTotal = f₁.equivTotal.trans f₂.equivTotal := rfl

@[simp] theorem trans_equivBase (f₁ : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂)
    (f₂ : CatOneGroupEquiv s₂ t₂ e₂ s₃ t₃ e₃) :
    (f₁.trans f₂).equivBase = f₁.equivBase.trans f₂.equivBase := rfl

@[simp] theorem symm_symm (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) : f.symm.symm = f := rfl

@[simp] theorem refl_symm (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) :
    (refl s₁ t₁ e₁).symm = refl s₁ t₁ e₁ := rfl

@[simp] theorem trans_refl (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.trans (refl s₂ t₂ e₂) = f := by ext <;> rfl

@[simp] theorem refl_trans (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    (refl s₁ t₁ e₁).trans f = f := by ext <;> rfl

@[simp] theorem self_trans_symm (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.trans f.symm = refl s₁ t₁ e₁ := by ext <;> simp

@[simp] theorem symm_trans_self (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    f.symm.trans f = refl s₂ t₂ e₂ := by ext <;> simp

/-- Associativity of `CatOneGroupEquiv.trans`. -/
theorem trans_assoc {L₄ G₄ : Type*} [Group L₄] [Group G₄] {s₄ t₄ : L₄ →* G₄} {e₄ : G₄ →* L₄}
    (f₁ : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) (f₂ : CatOneGroupEquiv s₂ t₂ e₂ s₃ t₃ e₃)
    (f₃ : CatOneGroupEquiv s₃ t₃ e₃ s₄ t₄ e₄) :
    (f₁.trans f₂).trans f₃ = f₁.trans (f₂.trans f₃) := rfl

/-- Push `IsCatOneGroup` forward along a `CatOneGroupEquiv`. -/
theorem isCatOneGroup (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) [IsCatOneGroup s₁ t₁ e₁] :
    IsCatOneGroup s₂ t₂ e₂ where
  source_embed g₂ := by
    obtain ⟨g₁, rfl⟩ := f.equivBase.surjective g₂
    rw [← f.comm_embed, f.comm_source, IsCatOneGroup.source_embed (t := t₁)]
  target_embed g₂ := by
    obtain ⟨g₁, rfl⟩ := f.equivBase.surjective g₂
    rw [← f.comm_embed, f.comm_target, IsCatOneGroup.target_embed (s := s₁)]
  commute_ker x₂ y₂ hx₂ hy₂ := by
    obtain ⟨x₁, rfl⟩ := f.equivTotal.surjective x₂; obtain ⟨y₁, rfl⟩ := f.equivTotal.surjective y₂
    have hx₁ : x₁ ∈ s₁.ker := MonoidHom.mem_ker.mpr <| f.equivBase.injective <| by
      rw [← f.comm_source, MonoidHom.mem_ker.mp hx₂, map_one]
    have hy₁ : y₁ ∈ t₁.ker := MonoidHom.mem_ker.mpr <| f.equivBase.injective <| by
      rw [← f.comm_target, MonoidHom.mem_ker.mp hy₂, map_one]
    exact (IsCatOneGroup.commute_ker (e := e₁) hx₁ hy₁).map f.equivTotal

/-- `IsCatOneGroup` is invariant under `CatOneGroupEquiv`. -/
theorem isCatOneGroup_iff (f : CatOneGroupEquiv s₁ t₁ e₁ s₂ t₂ e₂) :
    IsCatOneGroup s₁ t₁ e₁ ↔ IsCatOneGroup s₂ t₂ e₂ :=
  ⟨fun _ ↦ f.isCatOneGroup, fun _ ↦ f.symm.isCatOneGroup⟩
end Basic
section AutGroup
variable {L G : Type*} [Group L] [Group G] (s t : L →* G) (e : G →* L)
/-- Automorphism group structure on `CatOneGroupEquiv s t e s t e` (`f₁ * f₂ = f₂.trans f₁`). -/
instance instGroup : Group (CatOneGroupEquiv s t e s t e) :=
  { one := refl s t e, mul := fun f₁ f₂ ↦ f₂.trans f₁, inv := symm,
    mul_assoc := fun _ _ _ ↦ rfl, one_mul := fun _ ↦ rfl, mul_one := fun _ ↦ rfl,
    inv_mul_cancel := self_trans_symm }

/-- Inhabited instance on `CatOneGroupEquiv s t e s t e` via the identity automorphism. -/
instance instInhabited : Inhabited (CatOneGroupEquiv s t e s t e) := ⟨1⟩

/-- Definitional equality for `1 : CatOneGroupEquiv s t e s t e`. -/
lemma one_def : (1 : CatOneGroupEquiv s t e s t e) = CatOneGroupEquiv.refl s t e := rfl

/-- Definitional equality for multiplication in `CatOneGroupEquiv s t e s t e`. -/
lemma mul_def (f₁ f₂ : CatOneGroupEquiv s t e s t e) : f₁ * f₂ = f₂.trans f₁ := rfl

/-- Definitional equality for inversion in `CatOneGroupEquiv s t e s t e`. -/
lemma inv_def (f : CatOneGroupEquiv s t e s t e) : f⁻¹ = f.symm := rfl

@[simp] theorem one_equivTotal : (1 : CatOneGroupEquiv s t e s t e).equivTotal = .refl L := rfl

@[simp] theorem one_equivBase : (1 : CatOneGroupEquiv s t e s t e).equivBase = .refl G := rfl

@[simp] theorem mul_equivTotal_apply (f₁ f₂ : CatOneGroupEquiv s t e s t e) (l : L) :
    (f₁ * f₂).equivTotal l = f₁.equivTotal (f₂.equivTotal l) := rfl

@[simp] theorem mul_equivBase_apply (f₁ f₂ : CatOneGroupEquiv s t e s t e) (g : G) :
    (f₁ * f₂).equivBase g = f₁.equivBase (f₂.equivBase g) := rfl

@[simp] theorem inv_equivTotal (f : CatOneGroupEquiv s t e s t e) :
    (f⁻¹).equivTotal = f.equivTotal.symm := rfl

@[simp] theorem inv_equivBase (f : CatOneGroupEquiv s t e s t e) :
    (f⁻¹).equivBase = f.equivBase.symm := rfl
end AutGroup
end CatOneGroupEquiv

/-! ### 2. Internal Groupoid Composition and the Middle-Four Interchange Law -/
namespace IsCatOneGroup
section FactorizationAndGroupoid
variable {L G : Type*} [Group L] [Group G]
/-- Right-factorization kernel projection $\ell \, e(s(\ell))^{-1} \in \ker(s)$. -/
theorem mul_inv_embed_source_mem_ker (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (l : L) :
    l * (e (s l))⁻¹ ∈ s.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, source_embed (t := t), mul_inv_cancel]

/-- Left-factorization kernel projection $e(s(\ell))^{-1} \ell \in \ker(s)$. -/
theorem inv_embed_source_mul_mem_ker (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (l : L) :
    (e (s l))⁻¹ * l ∈ s.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, source_embed (t := t), inv_mul_cancel]

/-- Right-factorization kernel projection $\ell \, e(t(\ell))^{-1} \in \ker(t)$. -/
theorem mul_inv_embed_target_mem_ker (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (l : L) :
    l * (e (t l))⁻¹ ∈ t.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, target_embed (s := s), mul_inv_cancel]

/-- Left-factorization kernel projection $e(t(\ell))^{-1} \ell \in \ker(t)$. -/
theorem inv_embed_target_mul_mem_ker (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (l : L) :
    (e (t l))⁻¹ * l ∈ t.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, target_embed (s := s), inv_mul_cancel]

/-- Factorization identity $(\ell \, e(s(\ell))^{-1}) \, e(s(\ell)) = \ell$. -/
theorem mul_inv_embed_source_mul_embed (s : L →* G) (e : G →* L) (l : L) :
    (l * (e (s l))⁻¹) * e (s l) = l := inv_mul_cancel_right l (e (s l))

/-- Factorization identity $(\ell \, e(t(\ell))^{-1}) \, e(t(\ell)) = \ell$. -/
theorem mul_inv_embed_target_mul_embed (t : L →* G) (e : G →* L) (l : L) :
    (l * (e (t l))⁻¹) * e (t l) = l := inv_mul_cancel_right l (e (t l))

/-- Uniqueness of the $\ker(s) \cdot e(G)$ factorization of $\ell \in L$. -/
theorem eq_of_mem_ker_source_of_mul_embed_eq {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e]
    {l x : L} {g : G} (hx : x ∈ s.ker) (h : x * e g = l) : x = l * (e (s l))⁻¹ ∧ g = s l := by
  have hg : g = s l := by
    rw [← h, map_mul, MonoidHom.mem_ker.mp hx, one_mul, source_embed (t := t)]
  exact ⟨by rw [← hg, ← h, mul_inv_cancel_right], hg⟩

/-- Exact $\exists!$ statement for the $\ker(s) \cdot e(G)$ factorization of $\ell \in L$. -/
theorem existsUnique_ker_source_mul_embed (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e]
    (l : L) : ∃! p : L × G, p.1 ∈ s.ker ∧ p.1 * e p.2 = l :=
  ⟨(l * (e (s l))⁻¹, s l), ⟨mul_inv_embed_source_mem_ker s t e l, inv_mul_cancel_right _ _⟩,
    fun ⟨_, _⟩ ⟨hx, h⟩ ↦ Prod.ext (eq_of_mem_ker_source_of_mul_embed_eq (t := t) hx h).1
      (eq_of_mem_ker_source_of_mul_embed_eq (t := t) hx h).2⟩

/-- Uniqueness of the $\ker(t) \cdot e(G)$ factorization of $\ell \in L$. -/
theorem eq_of_mem_ker_target_of_mul_embed_eq {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e]
    {l y : L} {h : G} (hy : y ∈ t.ker) (hl : y * e h = l) : y = l * (e (t l))⁻¹ ∧ h = t l :=
  @eq_of_mem_ker_source_of_mul_embed_eq L G _ _ t s e (IsCatOneGroup.symm (s := s)) l y h hy hl

/-- Exact $\exists!$ statement for the $\ker(t) \cdot e(G)$ factorization of $\ell \in L$. -/
theorem existsUnique_ker_target_mul_embed (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e]
    (l : L) : ∃! p : L × G, p.1 ∈ t.ker ∧ p.1 * e p.2 = l :=
  @existsUnique_ker_source_mul_embed L G _ _ t s e (IsCatOneGroup.symm (s := s)) l

/-- Internal groupoid vertical composition $x \circ_{\mathrm{v}} y := x \, e(s(x))^{-1} \, y$. -/
@[expose] def vertComp (s : L →* G) (e : G →* L) (x y : L) : L := x * (e (s x))⁻¹ * y

/-- Definitional equality for `vertComp`. -/
lemma vertComp_def (s : L →* G) (e : G →* L) (x y : L) :
    vertComp s e x y = x * (e (s x))⁻¹ * y := rfl

/-- Internal groupoid vertical inverse $x^\dagger := e(s(x)) \, x^{-1} \, e(t(x))$. -/
@[expose] def vertInv (s t : L →* G) (e : G →* L) (x : L) : L := e (s x) * x⁻¹ * e (t x)

/-- Definitional equality for `vertInv`. -/
lemma vertInv_def (s t : L →* G) (e : G →* L) (x : L) :
    vertInv s t e x = e (s x) * x⁻¹ * e (t x) := rfl

/-- Source of a vertical composite: $s(x \circ_{\mathrm{v}} y) = s(y)$. -/
theorem source_vertComp (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (x y : L) :
    s (vertComp s e x y) = s y := by
  rw [vertComp_def, map_mul, map_mul, map_inv, source_embed (t := t), mul_inv_cancel, one_mul]

/-- Target of a composable vertical composite: $t(x \circ_{\mathrm{v}} y) = t(x)$ if $s x = t y$. -/
theorem target_vertComp {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e] {x y : L}
    (hxy : s x = t y) : t (vertComp s e x y) = t x := by
  rw [vertComp_def, map_mul, map_mul, map_inv, target_embed (s := s), hxy, inv_mul_cancel_right]

/-- Source of the vertical inverse: $s(x^\dagger) = t(x)$. -/
@[simp, grind =] theorem source_vertInv (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (x : L) :
    s (vertInv s t e x) = t x := by
  rw [vertInv_def, map_mul, map_mul, map_inv, source_embed (t := t), source_embed (t := t),
    mul_inv_cancel, one_mul]

/-- Target of the vertical inverse: $t(x^\dagger) = s(x)$. -/
@[simp, grind =] theorem target_vertInv (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (x : L) :
    t (vertInv s t e x) = s x := by
  rw [vertInv_def, map_mul, map_mul, map_inv, target_embed (s := s), target_embed (s := s),
    inv_mul_cancel_right]

@[simp] theorem vertInv_vertInv (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (x : L) :
    vertInv s t e (vertInv s t e x) = x := by
  rw [vertInv_def, source_vertInv, target_vertInv, vertInv_def]; group

@[simp] theorem vertInv_embed (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (g : G) :
    vertInv s t e (e g) = e g := by
  rw [vertInv_def, source_embed (t := t), target_embed (s := s), mul_inv_cancel, one_mul]

/-- Associativity of vertical composition (`(x ∘ᵥ y) ∘ᵥ z = x ∘ᵥ (y ∘ᵥ z)`). -/
theorem vertComp_assoc (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] (x y z : L) :
    vertComp s e (vertComp s e x y) z = vertComp s e x (vertComp s e y z) := by
  rw [vertComp_def, source_vertComp s t e, vertComp_def, vertComp_def, vertComp_def]; group

/-- Left unit law $e(t(x)) \circ_{\mathrm{v}} x = x$ for internal groupoid composition. -/
@[simp, grind =] theorem vertComp_embed_target_left (s t : L →* G) (e : G →* L)
    [IsCatOneGroup s t e] (x : L) : vertComp s e (e (t x)) x = x := by
  rw [vertComp_def, source_embed (t := t), mul_inv_cancel, one_mul]

/-- Right unit law $x \circ_{\mathrm{v}} e(s(x)) = x$ for internal groupoid composition. -/
@[simp, grind =] theorem vertComp_embed_source_right (s : L →* G) (e : G →* L) (x : L) :
    vertComp s e x (e (s x)) = x := by rw [vertComp_def, inv_mul_cancel_right]

/-- Right vertical inverse law $x \circ_{\mathrm{v}} x^\dagger = e(t(x))$. -/
@[simp, grind =] theorem vertComp_vertInv (s t : L →* G) (e : G →* L) (x : L) :
    vertComp s e x (vertInv s t e x) = e (t x) := by rw [vertComp_def, vertInv_def]; group

/-- Left vertical inverse law $x^\dagger \circ_{\mathrm{v}} x = e(s(x))$. -/
@[simp, grind =] theorem vertInv_vertComp (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e]
    (x : L) : vertComp s e (vertInv s t e x) x = e (s x) := by
  rw [vertComp_def, source_vertInv, vertInv_def]; group

/-- Composability of products: $s(x_i) = t(y_i)$ for $i = 1, 2$ gives $s(x_1 x_2) = t(y_1 y_2)$. -/
theorem source_mul_eq_target_mul {s t : L →* G} {x₁ y₁ x₂ y₂ : L} (h₁ : s x₁ = t y₁)
    (h₂ : s x₂ = t y₂) : s (x₁ * x₂) = t (y₁ * y₂) := by rw [map_mul, map_mul, h₁, h₂]

/-- Eckmann–Hilton middle-four interchange $(x_1 \circ_{\mathrm{v}} y_1)(x_2 \circ_{\mathrm{v}}
y_2) = (x_1 x_2) \circ_{\mathrm{v}} (y_1 y_2)$ when $s(x_1) = t(y_1)$ and $s(x_2) = t(y_2)$. -/
theorem vertComp_mul_vertComp {s t : L →* G} {e : G →* L} [IsCatOneGroup s t e] {x₁ y₁ x₂ y₂ : L}
    (h₁ : s x₁ = t y₁) (h₂ : s x₂ = t y₂) :
    vertComp s e x₁ y₁ * vertComp s e x₂ y₂ = vertComp s e (x₁ * x₂) (y₁ * y₂) := by
  have hp : x₂ * (e (t y₂))⁻¹ ∈ s.ker := h₂ ▸ mul_inv_embed_source_mem_ker s t e x₂
  have hq : (e (s x₁))⁻¹ * y₁ ∈ t.ker := h₁ ▸ inv_embed_target_mul_mem_ker s t e y₁
  calc vertComp s e x₁ y₁ * vertComp s e x₂ y₂
      = x₁ * (((e (s x₁))⁻¹ * y₁) * (x₂ * (e (t y₂))⁻¹)) * y₂ := by
          rw [vertComp_def, vertComp_def, h₂]; group
    _ = x₁ * ((x₂ * (e (t y₂))⁻¹) * ((e (s x₁))⁻¹ * y₁)) * y₂ := by
          rw [mul_comm_of_mem_ker_symm (e := e) hp hq]
    _ = vertComp s e (x₁ * x₂) (y₁ * y₂) := by
          rw [vertComp_def, map_mul s, h₂, map_mul e]; group
end FactorizationAndGroupoid
end IsCatOneGroup

/-! ### 3. Semidirect Product Realization and Exact Peiffer Criterion -/
/-- Semidirect product $T \rtimes G$ attached to `MulDistribMulAction G T`. -/
abbrev CrossedSemidirect (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] : Type _ :=
  T ⋊[MulDistribMulAction.toMulAut G T] G

/-- Source homomorphism $s : T \rtimes G \to_* G$ sending $(n, g) \mapsto g$. -/
@[expose] def catOneSource (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] :
    T ⋊[MulDistribMulAction.toMulAut G T] G →* G := SemidirectProduct.rightHom

/-- Definitional equality for `catOneSource`. -/
lemma catOneSource_def (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] :
    catOneSource T G =
      (SemidirectProduct.rightHom : T ⋊[MulDistribMulAction.toMulAut G T] G →* G) := rfl

/-- Evaluation $s(n, 1) = 1$ of `catOneSource` on `SemidirectProduct.inl`. -/
theorem catOneSource_inl (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] (n : T) :
    catOneSource T G (SemidirectProduct.inl n) = 1 := rfl

/-- Evaluation $s(1, g) = g$ of `catOneSource` on `SemidirectProduct.inr`. -/
theorem catOneSource_inr (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] (g : G) :
    catOneSource T G (SemidirectProduct.inr g) = g := rfl

/-- Unit section $e : G \to_* T \rtimes G$ sending $g \mapsto (1, g)$. -/
@[expose] def catOneEmbed (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] :
    G →* T ⋊[MulDistribMulAction.toMulAut G T] G := SemidirectProduct.inr

/-- Definitional equality for `catOneEmbed`. -/
lemma catOneEmbed_def (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] :
    catOneEmbed T G =
      (SemidirectProduct.inr : G →* T ⋊[MulDistribMulAction.toMulAut G T] G) := rfl

@[simp] theorem left_catOneEmbed (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T]
    (g : G) : (catOneEmbed T G g).left = 1 := rfl

@[simp] theorem right_catOneEmbed (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T]
    (g : G) : (catOneEmbed T G g).right = g := rfl

/-- Source retraction identity $s(e(g)) = g$ on $T \rtimes G$. -/
@[grind =] theorem catOneSource_catOneEmbed (T G : Type*) [Group T] [Group G]
    [MulDistribMulAction G T] (g : G) : catOneSource T G (catOneEmbed T G g) = g := rfl

@[simp] theorem catOneSource_comp_catOneEmbed (T G : Type*) [Group T] [Group G]
    [MulDistribMulAction G T] : (catOneSource T G).comp (catOneEmbed T G) = MonoidHom.id G := rfl
section SemidirectRealization
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
@[simp, grind =] theorem catOneSource_apply (x : T ⋊[MulDistribMulAction.toMulAut G T] G) :
    catOneSource T G x = x.right := rfl

/-- Target homomorphism $t_\partial : T \rtimes G \to_* G$ sending $(n, g) \mapsto \partial(n)g$. -/
@[expose] def catOneTarget (bdy : T →* G) [IsPrecrossedModule bdy] :
    T ⋊[MulDistribMulAction.toMulAut G T] G →* G :=
  SemidirectProduct.lift bdy (MonoidHom.id G) fun g ↦ by
    ext n; exact IsPrecrossedModule.bdy_smul g n

/-- Definitional equality for `catOneTarget`. -/
lemma catOneTarget_def (bdy : T →* G) [IsPrecrossedModule bdy] : catOneTarget bdy =
    SemidirectProduct.lift bdy (MonoidHom.id G)
      (fun g ↦ by ext n; exact IsPrecrossedModule.bdy_smul g n) := rfl

@[simp, grind =] theorem catOneTarget_apply (bdy : T →* G) [IsPrecrossedModule bdy]
    (x : T ⋊[MulDistribMulAction.toMulAut G T] G) : catOneTarget bdy x = bdy x.left * x.right := rfl

/-- Evaluation $t_\partial(n, 1) = \partial(n)$ of `catOneTarget` on `SemidirectProduct.inl`. -/
theorem catOneTarget_inl (bdy : T →* G) [IsPrecrossedModule bdy] (n : T) :
    catOneTarget bdy (SemidirectProduct.inl n) = bdy n := by
  simp only [catOneTarget_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one]

/-- Evaluation $t_\partial(1, g) = g$ of `catOneTarget` on `SemidirectProduct.inr`. -/
theorem catOneTarget_inr (bdy : T →* G) [IsPrecrossedModule bdy] (g : G) :
    catOneTarget bdy (SemidirectProduct.inr g) = g := by
  simp only [catOneTarget_apply, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    map_one, one_mul]

/-- Target retraction identity $t_\partial(e(g)) = g$ on $T \rtimes G$. -/
@[grind =] theorem catOneTarget_catOneEmbed (bdy : T →* G) [IsPrecrossedModule bdy] (g : G) :
    catOneTarget bdy (catOneEmbed T G g) = g := catOneTarget_inr bdy g

@[simp] theorem catOneTarget_comp_catOneEmbed (bdy : T →* G) [IsPrecrossedModule bdy] :
    (catOneTarget bdy).comp (catOneEmbed T G) = MonoidHom.id G := by
  ext g; exact catOneTarget_catOneEmbed bdy g

/-- Kernel characterization $\ker(s) = \{(n, g) \mid g = 1\}$. -/
theorem mem_ker_catOneSource_iff {x : T ⋊[MulDistribMulAction.toMulAut G T] G} :
    x ∈ (catOneSource T G).ker ↔ x.right = 1 := Iff.rfl

/-- Explicit set description $\ker(s) = \{(n, 1) \mid n \in T\}$. -/
theorem mem_ker_catOneSource_iff_exists {x : T ⋊[MulDistribMulAction.toMulAut G T] G} :
    x ∈ (catOneSource T G).ker ↔ ∃ n : T, x = ⟨n, 1⟩ :=
  ⟨fun hx ↦ ⟨x.left, SemidirectProduct.ext rfl hx⟩, fun ⟨_, hn⟩ ↦ by rw [hn]; rfl⟩

/-- Kernel characterization $\ker(t_\partial) = \{(n, g) \mid g = \partial(n)^{-1}\}$. -/
theorem mem_ker_catOneTarget_iff_right_eq {bdy : T →* G} [IsPrecrossedModule bdy]
    {x : T ⋊[MulDistribMulAction.toMulAut G T] G} :
    x ∈ (catOneTarget bdy).ker ↔ x.right = (bdy x.left)⁻¹ := by
  rw [MonoidHom.mem_ker, catOneTarget_apply, mul_eq_one_iff_inv_eq, eq_comm]

/-- Explicit set description $\ker(t_\partial) = \{(m^{-1}, \partial(m)) \mid m \in T\}$. -/
theorem mem_ker_catOneTarget_iff {bdy : T →* G} [IsPrecrossedModule bdy]
    {x : T ⋊[MulDistribMulAction.toMulAut G T] G} :
    x ∈ (catOneTarget bdy).ker ↔ ∃ m : T, x = ⟨m⁻¹, bdy m⟩ := by
  rw [mem_ker_catOneTarget_iff_right_eq]
  refine ⟨fun hx ↦ ⟨x.left⁻¹, SemidirectProduct.ext (inv_inv x.left).symm ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · rw [hx, map_inv]
  · rw [hm]; simp only [map_inv, inv_inv]

/-- Exact Peiffer criterion: `(catOneSource T G, catOneTarget bdy, catOneEmbed T G)` is a
$\mathrm{cat}^1$-group on $T \rtimes G$ if and only if `bdy` is a crossed module. -/
theorem isCatOneGroup_semidirect_iff_isCrossedModule {bdy : T →* G} [IsPrecrossedModule bdy] :
    IsCatOneGroup (catOneSource T G) (catOneTarget bdy) (catOneEmbed T G) ↔
      IsCrossedModule bdy := by
  refine ⟨fun _ ↦ { bdy_smul := IsPrecrossedModule.bdy_smul, peiffer := fun t s ↦ ?_ },
    fun hCr ↦ ⟨catOneSource_catOneEmbed T G, catOneTarget_catOneEmbed bdy, fun x y hx hy ↦ ?_⟩⟩
  · have hx : (⟨s, 1⟩ : T ⋊[MulDistribMulAction.toMulAut G T] G) ∈ (catOneSource T G).ker := rfl
    have hy : (⟨t⁻¹, bdy t⟩ : T ⋊[MulDistribMulAction.toMulAut G T] G) ∈
        (catOneTarget bdy).ker := mem_ker_catOneTarget_iff.mpr ⟨t, rfl⟩
    have hcomm := congrArg SemidirectProduct.left
      (IsCatOneGroup.commute_ker (e := catOneEmbed T G) hx hy).symm
    simp only [SemidirectProduct.mul_left, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, one_smul] at hcomm
    calc bdy t • s = t * (t⁻¹ * (bdy t • s)) := by group
      _ = t * (s * t⁻¹) := by rw [hcomm]
      _ = t * s * t⁻¹ := by group
  · obtain ⟨n, rfl⟩ := mem_ker_catOneSource_iff_exists.mp hx
    obtain ⟨m, rfl⟩ := mem_ker_catOneTarget_iff.mp hy
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [SemidirectProduct.mul_left, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, one_smul, hCr.peiffer m n]; group

/-- Every crossed module `bdy : T →* G` induces a $\mathrm{cat}^1$-group on $T \rtimes G$. -/
instance IsCatOneGroup.instSemidirect {bdy : T →* G} [IsCrossedModule bdy] :
    IsCatOneGroup (catOneSource T G) (catOneTarget bdy) (catOneEmbed T G) :=
  isCatOneGroup_semidirect_iff_isCrossedModule.mpr inferInstance
end SemidirectRealization
section SeparationWitnesses
section PositivePermFin3
attribute [local instance high] Group.conjMulDistribMulAction
attribute [local instance] Group.isCrossedModule_id
/-- Positive witness: $\mathrm{id}_{S_3}$ under conjugation induces an `IsCatOneGroup`. -/
theorem isCatOneGroup_semidirect_id_perm_fin3 :
    IsCatOneGroup (catOneSource (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))
      (catOneTarget (MonoidHom.id (Equiv.Perm (Fin 3))))
      (catOneEmbed (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) := inferInstance

/-- The semidirect $\mathrm{cat}^1$-group of $\mathrm{id}_{S_3}$ has exact cardinality $36$. -/
theorem card_semidirect_id_perm_fin3 :
    Nat.card (CrossedSemidirect (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) = 36 := by
  rw [SemidirectProduct.card, Nat.card_eq_fintype_card]; decide

/-- The semidirect $\mathrm{cat}^1$-group of $\mathrm{id}_{S_3}$ is non-abelian. -/
theorem not_isMulCommutative_semidirect_id_perm_fin3 :
    ¬ IsMulCommutative (CrossedSemidirect (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) := fun h ↦ by
  let e := catOneEmbed (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
  have hc := h.is_comm.comm (e (Equiv.swap 0 1)) (e (Equiv.swap 1 2))
  rw [← map_mul, ← map_mul] at hc
  exact _root_.NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (commutatorElement_eq_one_iff_mul_comm.mpr (SemidirectProduct.inr_injective hc))
end PositivePermFin3
section NegativePermFin3
attribute [local instance] TauCeti.trivialMulDistribMulAction
/-- Negative witness: $1 : S_3 \to_* S_3$ under the trivial action fails `IsCatOneGroup`. -/
theorem not_isCatOneGroup_semidirect_one_perm_fin3 :
    ¬ IsCatOneGroup (catOneSource (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))
      (catOneTarget (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)))
      (catOneEmbed (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) := by
  rw [isCatOneGroup_semidirect_iff_isCrossedModule]; exact not_isCrossedModule_one_perm_fin3

/-- Explicit existence of retraction homomorphisms on a nontrivial group failing `IsCatOneGroup`. -/
theorem exists_retractions_and_not_isCatOneGroup_perm_fin3 :
    ∃ (s t : CrossedSemidirect (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) →* Equiv.Perm (Fin 3))
      (e : Equiv.Perm (Fin 3) →* CrossedSemidirect (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))),
      s.comp e = MonoidHom.id _ ∧ t.comp e = MonoidHom.id _ ∧ ¬ IsCatOneGroup s t e :=
  ⟨catOneSource (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)),
    catOneTarget (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)),
    catOneEmbed (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)),
    catOneSource_comp_catOneEmbed _ _, catOneTarget_comp_catOneEmbed _,
    not_isCatOneGroup_semidirect_one_perm_fin3⟩
end NegativePermFin3
end SeparationWitnesses

/-! ### 4. Loday's Equivalence Between Crossed Modules and $\mathrm{cat}^1$-Groups -/
/-- Carrier for $\ker(s)$ as a distinct type wrapper for $\mathrm{cat}^1$-group constructions. -/
@[expose]
def CatOneKer {L G : Type*} [Group L] [Group G] (s : L →* G) : Type _ := s.ker
namespace CatOneKer
variable {L G : Type*} [Group L] [Group G] {s : L →* G}
/-- Group structure on `CatOneKer s` inherited from `s.ker`. -/
instance instGroup (s : L →* G) : Group (CatOneKer s) :=
  inferInstanceAs (Group s.ker)

/-- Inhabited instance on `CatOneKer s` via $1$. -/
instance instInhabited (s : L →* G) : Inhabited (CatOneKer s) := ⟨1⟩

/-- Underlying element of `L` of an element of `CatOneKer s`. -/
@[expose] def val (x : CatOneKer s) : L := (x : s.ker).1

/-- Membership property `val x ∈ s.ker` for `x : CatOneKer s`. -/
theorem prop (x : CatOneKer s) : x.val ∈ s.ker := (x : s.ker).2

/-- Constructor for `CatOneKer s` from `l : L` and `hl : l ∈ s.ker`. -/
@[expose] def mk (l : L) (hl : l ∈ s.ker) : CatOneKer s := (⟨l, hl⟩ : s.ker)

/-- Two elements of `CatOneKer s` are equal if and only if their underlying elements in `L`
coincide. -/
@[ext] theorem ext {x y : CatOneKer s} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp] theorem val_mk (l : L) (hl : l ∈ s.ker) : (mk (s := s) l hl).val = l := rfl

@[simp] theorem mk_val (x : CatOneKer s) : mk x.val x.prop = x := rfl

@[simp] theorem val_one : (1 : CatOneKer s).val = 1 := rfl

@[simp] theorem val_mul (x y : CatOneKer s) : (x * y).val = x.val * y.val := rfl

@[simp] theorem val_inv (x : CatOneKer s) : (x⁻¹).val = x.val⁻¹ := rfl

@[simp, grind =] theorem source_val (x : CatOneKer s) : s x.val = 1 := MonoidHom.mem_ker.mp x.prop

/-- Canonical group isomorphism `CatOneKer s ≃* s.ker`. -/
@[expose] def mulEquivKer (s : L →* G) : CatOneKer s ≃* s.ker := MulEquiv.refl s.ker

@[simp] theorem coe_mulEquivKer (x : CatOneKer s) :
    ((mulEquivKer s x : s.ker) : L) = x.val := rfl

@[simp] theorem val_mulEquivKer_symm (x : s.ker) : ((mulEquivKer s).symm x).val = (x : L) := rfl

/-- Conjugation action $g \cdot x := e(g) \, x \, e(g)^{-1}$ of `G` on `CatOneKer s`. -/
@[expose, instance_reducible]
def instMulDistribMulAction (s : L →* G) (e : G →* L) :
    MulDistribMulAction G (CatOneKer s) where
  smul g x := mk (e g * x.val * (e g)⁻¹) ((MonoidHom.normal_ker s).conj_mem x.val x.prop (e g))
  one_smul x := ext <| by change e 1 * x.val * (e 1)⁻¹ = x.val; rw [map_one]; group
  mul_smul g₁ g₂ x := ext <| by
    change e (g₁ * g₂) * x.val * (e (g₁ * g₂))⁻¹ = e g₁ * (e g₂ * x.val * (e g₂)⁻¹) * (e g₁)⁻¹
    rw [map_mul]; group
  smul_one g := ext <| by change e g * 1 * (e g)⁻¹ = 1; group
  smul_mul g x y := ext <| by
    change e g * (x.val * y.val) * (e g)⁻¹ =
      (e g * x.val * (e g)⁻¹) * (e g * y.val * (e g)⁻¹); group

theorem val_smul {e : G →* L} (g : G) (x : CatOneKer s) :
    (@HSMul.hSMul G (CatOneKer s) (CatOneKer s)
      (@instHSMul G (CatOneKer s) (instMulDistribMulAction s e).toSMul) g x).val =
      e g * x.val * (e g)⁻¹ := rfl
end CatOneKer
section LodayEquivalence
variable {L G : Type*} [Group L] [Group G]
/-- Boundary homomorphism $\partial_{s, t} := t|_{\ker(s)} : \ker(s) \to_* G$ of `(s, t)`. -/
@[expose] def catOneKerBdy (s t : L →* G) : CatOneKer s →* G :=
  ⟨⟨fun x ↦ t x.val, map_one t⟩, fun x y ↦ map_mul t x.val y.val⟩

@[simp, grind =] theorem catOneKerBdy_apply (s t : L →* G) (x : CatOneKer s) :
    catOneKerBdy s t x = t x.val := rfl

/-- Loday's precrossed-module structure on `catOneKerBdy s t` for a $\mathrm{cat}^1$-group. -/
instance CatOneKer.instIsPrecrossedModuleBdy (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    @IsPrecrossedModule (CatOneKer s) G _ _ (CatOneKer.instMulDistribMulAction s e)
      (catOneKerBdy s t) :=
  let _ := CatOneKer.instMulDistribMulAction s e
  { bdy_smul := fun g x ↦ by
      rw [catOneKerBdy_apply, CatOneKer.val_smul (e := e), map_mul, map_mul, map_inv,
        IsCatOneGroup.target_embed (s := s), catOneKerBdy_apply] }

/-- Loday's theorem: $\partial_{s, t} = t|_{\ker(s)}$ is a crossed module over `G`. -/
instance CatOneKer.instIsCrossedModuleBdy (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    @IsCrossedModule (CatOneKer s) G _ _ (CatOneKer.instMulDistribMulAction s e)
      (catOneKerBdy s t) :=
  let _ := CatOneKer.instMulDistribMulAction s e
  { CatOneKer.instIsPrecrossedModuleBdy s t e with
    peiffer := fun x y ↦ CatOneKer.ext <| by
      rw [CatOneKer.val_smul (e := e), catOneKerBdy_apply, CatOneKer.val_mul, CatOneKer.val_mul,
        CatOneKer.val_inv]
      have hw := IsCatOneGroup.inv_embed_target_mul_mem_ker s t e x.val
      calc e (t x.val) * y.val * (e (t x.val))⁻¹
          = e (t x.val) * (y.val * ((e (t x.val))⁻¹ * x.val)) * x.val⁻¹ := by group
        _ = e (t x.val) * (((e (t x.val))⁻¹ * x.val) * y.val) * x.val⁻¹ := by
              rw [IsCatOneGroup.mul_comm_of_mem_ker (e := e) y.prop hw]
        _ = x.val * y.val * x.val⁻¹ := by group }

/-- Group isomorphism $\Psi : \ker(s) \rtimes G \simeq_* L$ sending $(x, g) \mapsto x\,e(g)$. -/
@[expose] def lodayTotalMulEquiv (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    CatOneKer s ⋊[@MulDistribMulAction.toMulAut G (CatOneKer s) _ _
      (CatOneKer.instMulDistribMulAction s e)] G ≃* L :=
  let _ := CatOneKer.instMulDistribMulAction s e
  { toFun := fun p ↦ p.left.val * e p.right
    invFun := fun l ↦ ⟨CatOneKer.mk (l * (e (s l))⁻¹)
      (IsCatOneGroup.mul_inv_embed_source_mem_ker s t e l), s l⟩
    left_inv := fun p ↦ by
      have hs : s (p.left.val * e p.right) = p.right := by
        rw [map_mul, CatOneKer.source_val, one_mul, IsCatOneGroup.source_embed (t := t)]
      exact SemidirectProduct.ext (CatOneKer.ext <| by simp [hs]) hs
    right_inv := fun l ↦ inv_mul_cancel_right l (e (s l))
    map_mul' := fun p q ↦ by
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
        CatOneKer.val_mul, CatOneKer.val_smul (e := e), map_mul]; group }

@[simp, grind =] theorem lodayTotalMulEquiv_apply (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e]
    (p : CatOneKer s ⋊[@MulDistribMulAction.toMulAut G (CatOneKer s) _ _
      (CatOneKer.instMulDistribMulAction s e)] G) :
    lodayTotalMulEquiv s t e p = p.left.val * e p.right := rfl

@[simp] theorem left_val_lodayTotalMulEquiv_symm (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e]
    (l : L) : ((lodayTotalMulEquiv s t e).symm l).left.val = l * (e (s l))⁻¹ := rfl

@[simp] theorem right_lodayTotalMulEquiv_symm (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e]
    (l : L) : ((lodayTotalMulEquiv s t e).symm l).right = s l := rfl

/-- Loday's round-trip isomorphism $(\Psi, \mathrm{id}_G)$ of $\mathrm{cat}^1$-groups. -/
@[expose] def lodayCatOneEquiv (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    CatOneGroupEquiv
      (@catOneSource (CatOneKer s) G _ _ (CatOneKer.instMulDistribMulAction s e))
      (@catOneTarget (CatOneKer s) G _ _ (CatOneKer.instMulDistribMulAction s e)
        (catOneKerBdy s t) (CatOneKer.instIsPrecrossedModuleBdy s t e))
      (@catOneEmbed (CatOneKer s) G _ _ (CatOneKer.instMulDistribMulAction s e))
      s t e :=
  let _ := CatOneKer.instMulDistribMulAction s e
  { equivTotal := lodayTotalMulEquiv s t e
    equivBase := MulEquiv.refl G
    comm_source' := fun p ↦ by
      rw [lodayTotalMulEquiv_apply, map_mul, CatOneKer.source_val, one_mul,
        IsCatOneGroup.source_embed (t := t), MulEquiv.refl_apply, catOneSource_apply]
    comm_target' := fun p ↦ by
      rw [lodayTotalMulEquiv_apply, map_mul, IsCatOneGroup.target_embed (s := s),
        MulEquiv.refl_apply, catOneTarget_apply, catOneKerBdy_apply]
    comm_embed' := fun g ↦ by
      rw [lodayTotalMulEquiv_apply, left_catOneEmbed, right_catOneEmbed, CatOneKer.val_one,
        one_mul, MulEquiv.refl_apply] }

@[simp] theorem lodayCatOneEquiv_equivTotal (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    (lodayCatOneEquiv s t e).equivTotal = lodayTotalMulEquiv s t e := rfl

@[simp] theorem lodayCatOneEquiv_equivBase (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    (lodayCatOneEquiv s t e).equivBase = MulEquiv.refl G := rfl
end LodayEquivalence
/-- Group isomorphism $\theta : T \simeq_* \ker(s)$ sending $n \mapsto (n, 1)$. -/
@[expose] def lodayTopMulEquiv (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T] :
    T ≃* CatOneKer (catOneSource T G) :=
  ⟨⟨fun n ↦ CatOneKer.mk (SemidirectProduct.inl n) rfl, fun x ↦ x.val.left, fun _ ↦ rfl,
    fun x ↦ CatOneKer.ext (SemidirectProduct.ext rfl x.prop.symm)⟩,
    fun n₁ n₂ ↦ CatOneKer.ext (map_mul SemidirectProduct.inl n₁ n₂)⟩

@[simp] theorem val_lodayTopMulEquiv (T G : Type*) [Group T] [Group G] [MulDistribMulAction G T]
    (n : T) : (lodayTopMulEquiv T G n).val = SemidirectProduct.inl n := rfl
section LodayCrossedRoundTrip
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
@[simp] theorem lodayTopMulEquiv_symm_apply (x : CatOneKer (catOneSource T G)) :
    (lodayTopMulEquiv T G).symm x = x.val.left := rfl

/-- Loday's round-trip isomorphism $\Theta = (\theta, \mathrm{id}_G)$ of crossed modules. -/
@[expose] def lodayCrossedModuleEquiv (bdy : T →* G) [IsPrecrossedModule bdy] :
    @CrossedModuleEquiv T G (CatOneKer (catOneSource T G)) G _ _ _ _ _
      (CatOneKer.instMulDistribMulAction (catOneSource T G) (catOneEmbed T G))
      bdy (catOneKerBdy (catOneSource T G) (catOneTarget bdy)) :=
  let _ := CatOneKer.instMulDistribMulAction (catOneSource T G) (catOneEmbed T G)
  { equivTop := lodayTopMulEquiv T G
    equivBot := MulEquiv.refl G
    comm_bdy' := fun n ↦ by
      rw [catOneKerBdy_apply, val_lodayTopMulEquiv, catOneTarget_inl, MulEquiv.refl_apply]
    map_smul' := fun g n ↦ CatOneKer.ext <| by
      rw [val_lodayTopMulEquiv, CatOneKer.val_smul (e := catOneEmbed T G), val_lodayTopMulEquiv,
        MulEquiv.refl_apply, catOneEmbed_def, ← map_inv SemidirectProduct.inr]
      exact SemidirectProduct.inl_aut (φ := MulDistribMulAction.toMulAut G T) g n }

@[simp] theorem lodayCrossedModuleEquiv_equivTop (bdy : T →* G) [IsPrecrossedModule bdy] :
    @CrossedModuleEquiv.equivTop _ _ _ _ _ _ _ _ _
      (CatOneKer.instMulDistribMulAction (catOneSource T G) (catOneEmbed T G)) _ _
      (lodayCrossedModuleEquiv bdy) = lodayTopMulEquiv T G := rfl

@[simp] theorem lodayCrossedModuleEquiv_equivBot (bdy : T →* G) [IsPrecrossedModule bdy] :
    @CrossedModuleEquiv.equivBot _ _ _ _ _ _ _ _ _
      (CatOneKer.instMulDistribMulAction (catOneSource T G) (catOneEmbed T G)) _ _
      (lodayCrossedModuleEquiv bdy) = MulEquiv.refl G := rfl
end LodayCrossedRoundTrip
namespace CatOneGroupHom
section ToCrossed
variable {L₁ G₁ L₂ G₂ L₃ G₃ : Type*} [Group L₁] [Group G₁] [Group L₂] [Group G₂]
  [Group L₃] [Group G₃] {s₁ t₁ : L₁ →* G₁} {e₁ : G₁ →* L₁} {s₂ t₂ : L₂ →* G₂}
  {e₂ : G₂ →* L₂} {s₃ t₃ : L₃ →* G₃} {e₃ : G₃ →* L₃}
/-- Restriction of a `CatOneGroupHom` to a `CrossedModuleHom` on source kernels. -/
@[expose] def toCrossedModuleHom (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    @CrossedModuleHom (CatOneKer s₁) G₁ (CatOneKer s₂) G₂ _ _
      (CatOneKer.instMulDistribMulAction s₁ e₁) _ _
      (CatOneKer.instMulDistribMulAction s₂ e₂)
      (catOneKerBdy s₁ t₁) (catOneKerBdy s₂ t₂) :=
  let _ := CatOneKer.instMulDistribMulAction s₁ e₁
  let _ := CatOneKer.instMulDistribMulAction s₂ e₂
  { homTop := ⟨⟨fun x ↦ CatOneKer.mk (f.homTotal x.val) <| by
      rw [MonoidHom.mem_ker, f.comm_source, CatOneKer.source_val, map_one],
      CatOneKer.ext (map_one f.homTotal)⟩, fun x y ↦ CatOneKer.ext (map_mul f.homTotal x.val y.val)⟩
    homBot := f.homBase
    comm_bdy' := fun x ↦ f.comm_target x.val
    map_smul' := fun g x ↦ CatOneKer.ext <| by
      change f.homTotal (e₁ g * x.val * (e₁ g)⁻¹) =
        e₂ (f.homBase g) * f.homTotal x.val * (e₂ (f.homBase g))⁻¹
      rw [map_mul, map_mul, map_inv, f.comm_embed] }

@[simp] theorem val_toCrossedModuleHom_homTop (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂)
    (x : CatOneKer s₁) :
    ((@CrossedModuleHom.homTop _ _ _ _ _ _ (CatOneKer.instMulDistribMulAction s₁ e₁) _ _
      (CatOneKer.instMulDistribMulAction s₂ e₂) _ _ f.toCrossedModuleHom) x).val =
      f.homTotal x.val := rfl

@[simp] theorem toCrossedModuleHom_homBot (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    (@CrossedModuleHom.homBot _ _ _ _ _ _ (CatOneKer.instMulDistribMulAction s₁ e₁) _ _
      (CatOneKer.instMulDistribMulAction s₂ e₂) _ _ f.toCrossedModuleHom) = f.homBase := rfl

@[simp] theorem toCrossedModuleHom_id (s₁ t₁ : L₁ →* G₁) (e₁ : G₁ →* L₁) :
    (id s₁ t₁ e₁).toCrossedModuleHom =
      @CrossedModuleHom.id (CatOneKer s₁) G₁ _ _ (CatOneKer.instMulDistribMulAction s₁ e₁)
        (catOneKerBdy s₁ t₁) :=
  let _ := CatOneKer.instMulDistribMulAction s₁ e₁
  by ext <;> rfl

/-- Functoriality of `CatOneGroupHom.toCrossedModuleHom` under composition. -/
theorem toCrossedModuleHom_comp (g : CatOneGroupHom s₂ t₂ e₂ s₃ t₃ e₃)
    (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    (g.comp f).toCrossedModuleHom =
      @CrossedModuleHom.comp _ _ _ _ _ _ _ _
        (CatOneKer.instMulDistribMulAction s₁ e₁) _ _
        (CatOneKer.instMulDistribMulAction s₂ e₂) _ _
        (CatOneKer.instMulDistribMulAction s₃ e₃) _ _ _
        g.toCrossedModuleHom f.toCrossedModuleHom :=
  let _ := CatOneKer.instMulDistribMulAction s₁ e₁
  let _ := CatOneKer.instMulDistribMulAction s₂ e₂
  let _ := CatOneKer.instMulDistribMulAction s₃ e₃
  by ext <;> rfl
end ToCrossed
end CatOneGroupHom
namespace CrossedModuleHom
section ToCatOne
variable {T₁ G₁ T₂ G₂ T₃ G₃ : Type*} [Group T₁] [Group G₁] [MulDistribMulAction G₁ T₁]
  [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂] [Group T₃] [Group G₃]
  [MulDistribMulAction G₃ T₃] {bdy₁ : T₁ →* G₁} {bdy₂ : T₂ →* G₂} {bdy₃ : T₃ →* G₃}
  [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂]
/-- Semidirect functoriality $(\alpha \rtimes \beta, \beta)$ sending `CrossedModuleHom`s. -/
@[expose] def toCatOneGroupHom (f : CrossedModuleHom bdy₁ bdy₂) :
    CatOneGroupHom (catOneSource T₁ G₁) (catOneTarget bdy₁) (catOneEmbed T₁ G₁)
      (catOneSource T₂ G₂) (catOneTarget bdy₂) (catOneEmbed T₂ G₂) where
  homTotal := SemidirectProduct.map f.homTop f.homBot fun g ↦ by ext t; exact f.homTop_smul g t
  homBase := f.homBot
  comm_source' _ := rfl
  comm_target' x := by
    simp only [catOneTarget_apply, SemidirectProduct.map_left, SemidirectProduct.map_right,
      f.comm_bdy, map_mul]
  comm_embed' g := by simp only [catOneEmbed_def, SemidirectProduct.map_inr]

@[simp] theorem left_toCatOneGroupHom_homTotal (f : CrossedModuleHom bdy₁ bdy₂)
    (x : T₁ ⋊[MulDistribMulAction.toMulAut G₁ T₁] G₁) :
    (f.toCatOneGroupHom.homTotal x).left = f.homTop x.left := rfl

@[simp] theorem right_toCatOneGroupHom_homTotal (f : CrossedModuleHom bdy₁ bdy₂)
    (x : T₁ ⋊[MulDistribMulAction.toMulAut G₁ T₁] G₁) :
    (f.toCatOneGroupHom.homTotal x).right = f.homBot x.right := rfl

@[simp] theorem toCatOneGroupHom_homBase (f : CrossedModuleHom bdy₁ bdy₂) :
    f.toCatOneGroupHom.homBase = f.homBot := rfl

@[simp] theorem toCatOneGroupHom_id (bdy : T₁ →* G₁) [IsPrecrossedModule bdy] :
    (id bdy).toCatOneGroupHom =
      CatOneGroupHom.id (catOneSource T₁ G₁) (catOneTarget bdy) (catOneEmbed T₁ G₁) := by
  ext <;> rfl

/-- Functoriality of `CrossedModuleHom.toCatOneGroupHom` under composition. -/
theorem toCatOneGroupHom_comp [IsPrecrossedModule bdy₃] (g : CrossedModuleHom bdy₂ bdy₃)
    (f : CrossedModuleHom bdy₁ bdy₂) :
    (g.comp f).toCatOneGroupHom = g.toCatOneGroupHom.comp f.toCatOneGroupHom := by ext <;> rfl
end ToCatOne
end CrossedModuleHom
section NaturalityAndHomotopy
/-- Naturality of Loday's equivalence $(\Psi, \mathrm{id}_G)$ with respect to `CatOneGroupHom`. -/
theorem lodayCatOneEquiv_naturality {L₁ G₁ L₂ G₂ : Type*} [Group L₁] [Group G₁] [Group L₂]
    [Group G₂] {s₁ t₁ : L₁ →* G₁} {e₁ : G₁ →* L₁} {s₂ t₂ : L₂ →* G₂} {e₂ : G₂ →* L₂}
    [IsCatOneGroup s₁ t₁ e₁] [IsCatOneGroup s₂ t₂ e₂] (f : CatOneGroupHom s₁ t₁ e₁ s₂ t₂ e₂) :
    f.comp (lodayCatOneEquiv s₁ t₁ e₁).toCatOneGroupHom =
      (lodayCatOneEquiv s₂ t₂ e₂).toCatOneGroupHom.comp
        (@CrossedModuleHom.toCatOneGroupHom (CatOneKer s₁) G₁ (CatOneKer s₂) G₂ _ _
          (CatOneKer.instMulDistribMulAction s₁ e₁) _ _
          (CatOneKer.instMulDistribMulAction s₂ e₂)
          (catOneKerBdy s₁ t₁) (catOneKerBdy s₂ t₂)
          (CatOneKer.instIsPrecrossedModuleBdy s₁ t₁ e₁)
          (CatOneKer.instIsPrecrossedModuleBdy s₂ t₂ e₂)
          f.toCrossedModuleHom) := by
  let _ := CatOneKer.instMulDistribMulAction s₁ e₁
  let _ := CatOneKer.instMulDistribMulAction s₂ e₂
  ext p
  · simp only [CatOneGroupHom.comp_homTotal, MonoidHom.comp_apply,
      CatOneGroupEquiv.toCatOneGroupHom_homTotal, lodayCatOneEquiv_equivTotal,
      MulEquiv.coe_toMonoidHom, lodayTotalMulEquiv_apply, map_mul, f.comm_embed,
      CrossedModuleHom.left_toCatOneGroupHom_homTotal,
      CrossedModuleHom.right_toCatOneGroupHom_homTotal,
      CatOneGroupHom.val_toCrossedModuleHom_homTop, CatOneGroupHom.toCrossedModuleHom_homBot]
  · rfl

/-- Naturality of Loday's equivalence $\Theta$ with respect to `CrossedModuleHom`. -/
theorem lodayCrossedModuleEquiv_naturality {T₁ G₁ T₂ G₂ : Type*} [Group T₁] [Group G₁]
    [MulDistribMulAction G₁ T₁] [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂]
    {bdy₁ : T₁ →* G₁} {bdy₂ : T₂ →* G₂} [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂]
    (f : CrossedModuleHom bdy₁ bdy₂) :
    @CrossedModuleHom.comp _ _ _ _ _ _ _ _ _ _ _
      (CatOneKer.instMulDistribMulAction (catOneSource T₁ G₁) (catOneEmbed T₁ G₁)) _ _
      (CatOneKer.instMulDistribMulAction (catOneSource T₂ G₂) (catOneEmbed T₂ G₂)) _ _ _
      f.toCatOneGroupHom.toCrossedModuleHom
      (@CrossedModuleEquiv.toCrossedModuleHom _ _ _ _ _ _ _ _ _
        (CatOneKer.instMulDistribMulAction (catOneSource T₁ G₁) (catOneEmbed T₁ G₁)) _ _
        (lodayCrossedModuleEquiv bdy₁)) =
      @CrossedModuleHom.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (CatOneKer.instMulDistribMulAction (catOneSource T₂ G₂) (catOneEmbed T₂ G₂)) _ _ _
        (@CrossedModuleEquiv.toCrossedModuleHom _ _ _ _ _ _ _ _ _
          (CatOneKer.instMulDistribMulAction (catOneSource T₂ G₂) (catOneEmbed T₂ G₂)) _ _
          (lodayCrossedModuleEquiv bdy₂)) f := by
  let _ := CatOneKer.instMulDistribMulAction (catOneSource T₁ G₁) (catOneEmbed T₁ G₁)
  let _ := CatOneKer.instMulDistribMulAction (catOneSource T₂ G₂) (catOneEmbed T₂ G₂)
  refine CrossedModuleHom.ext (MonoidHom.ext fun n ↦ CatOneKer.ext ?_) (MonoidHom.ext fun _ ↦ rfl)
  simp only [CrossedModuleHom.comp_homTop, MonoidHom.comp_apply,
    CrossedModuleEquiv.toCrossedModuleHom_homTop, lodayCrossedModuleEquiv_equivTop,
    MulEquiv.coe_toMonoidHom, CatOneGroupHom.val_toCrossedModuleHom_homTop, val_lodayTopMulEquiv]
  ext <;> simp
section HomotopyGroups
variable {L G : Type*} [Group L] [Group G]
/-- Isomorphism $\pi_2(\partial_{s, t}) = \ker(\partial_{s, t}) \simeq_* \ker(s) \cap \ker(t)$. -/
@[expose] def kerCatOneKerBdyMulEquiv (s t : L →* G) :
    (catOneKerBdy s t).ker ≃* ↥(s.ker ⊓ t.ker) :=
  ⟨⟨fun k ↦ ⟨k.1.val, k.1.prop, k.2⟩, fun m ↦ ⟨CatOneKer.mk m.1 m.2.1, m.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, norm_cast] theorem coe_kerCatOneKerBdyMulEquiv (s t : L →* G)
    (k : (catOneKerBdy s t).ker) :
    ((kerCatOneKerBdyMulEquiv s t k : ↥(s.ker ⊓ t.ker)) : L) = k.1.val := rfl

@[simp] theorem val_kerCatOneKerBdyMulEquiv_symm (s t : L →* G)
    (m : ↥(s.ker ⊓ t.ker)) : ((kerCatOneKerBdyMulEquiv s t).symm m).1.val = (m : L) := rfl

/-- The image of $\partial_{s, t} : \ker(s) \to_* G$ equals $t(\ker(s))$. -/
theorem range_catOneKerBdy (s t : L →* G) : (catOneKerBdy s t).range = s.ker.map t := by
  ext g; simp only [MonoidHom.mem_range, Subgroup.mem_map, catOneKerBdy_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.prop, hx⟩, fun ⟨l, hl, hg⟩ ↦ ⟨CatOneKer.mk l hl, hg⟩⟩

/-- Normal subgroup structure on $t(\ker(s)) \trianglelefteq G$ for any $\mathrm{cat}^1$-group. -/
theorem IsCatOneGroup.normal_map_target_ker (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    (s.ker.map t).Normal :=
  let _ := CatOneKer.instMulDistribMulAction s e
  range_catOneKerBdy s t ▸ IsPrecrossedModule.rangeNormal (bdy := catOneKerBdy s t)

/-- Target-kernel image subgroup $t(\ker(s)) \le G$ indexed by `(s, t)`. -/
@[expose]
def CatOneTargetImage (s t : L →* G) : Subgroup G := s.ker.map t

/-- Definitional equality for `CatOneTargetImage`. -/
lemma catOneTargetImage_def (s t : L →* G) : CatOneTargetImage s t = s.ker.map t := rfl

@[simp, grind =] theorem mem_catOneTargetImage_iff {s t : L →* G} {g : G} :
    g ∈ CatOneTargetImage s t ↔ g ∈ s.ker.map t := Iff.rfl

/-- Normality of `CatOneTargetImage s t = s.ker.map t` for a $\mathrm{cat}^1$-group. -/
theorem IsCatOneGroup.instNormalTargetImage (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    (CatOneTargetImage s t).Normal := IsCatOneGroup.normal_map_target_ker s t e

/-- Identification $\pi_1(\partial_{s, t}) \simeq_* G / t(\ker(s))$ for a $\mathrm{cat}^1$-group. -/
@[expose] def piOneCatOneKerBdyMulEquiv (s t : L →* G) (e : G →* L) [IsCatOneGroup s t e] :
    @MulEquiv (IsPrecrossedModule.PiOne (catOneKerBdy s t)) (G ⧸ CatOneTargetImage s t)
      (@IsPrecrossedModule.instGroupPiOne (CatOneKer s) G _ _
        (CatOneKer.instMulDistribMulAction s e) (catOneKerBdy s t)
        (CatOneKer.instIsPrecrossedModuleBdy s t e)).toMul
      (@QuotientGroup.Quotient.group G _ (CatOneTargetImage s t)
        (IsCatOneGroup.instNormalTargetImage s t e)).toMul :=
  let _ := CatOneKer.instMulDistribMulAction s e
  have _ := IsCatOneGroup.instNormalTargetImage s t e
  ⟨⟨IsPrecrossedModule.liftPiOne (QuotientGroup.mk' (CatOneTargetImage s t))
      (by rw [QuotientGroup.ker_mk', catOneTargetImage_def, range_catOneKerBdy]),
    QuotientGroup.lift (CatOneTargetImage s t) (IsPrecrossedModule.mkPiOne (catOneKerBdy s t))
      (by rw [IsPrecrossedModule.ker_mkPiOne, catOneTargetImage_def, range_catOneKerBdy]),
    fun x ↦ IsPrecrossedModule.piOne_induction_on x fun _ ↦ rfl,
    fun y ↦ QuotientGroup.induction_on y fun _ ↦ rfl⟩, map_mul _⟩

@[simp, grind =] theorem piOneCatOneKerBdyMulEquiv_mkPiOne (s t : L →* G) (e : G →* L)
    [IsCatOneGroup s t e] (g : G) :
    piOneCatOneKerBdyMulEquiv s t e
      (@IsPrecrossedModule.mkPiOne (CatOneKer s) G _ _
        (CatOneKer.instMulDistribMulAction s e) (catOneKerBdy s t)
        (CatOneKer.instIsPrecrossedModuleBdy s t e) g) =
      @QuotientGroup.mk' G _ (CatOneTargetImage s t)
        (IsCatOneGroup.instNormalTargetImage s t e) g := rfl

@[simp, grind =] theorem piOneCatOneKerBdyMulEquiv_symm_mk (s t : L →* G) (e : G →* L)
    [IsCatOneGroup s t e] (g : G) :
    (@MulEquiv.symm _ _
      (@IsPrecrossedModule.instGroupPiOne (CatOneKer s) G _ _
        (CatOneKer.instMulDistribMulAction s e) (catOneKerBdy s t)
        (CatOneKer.instIsPrecrossedModuleBdy s t e)).toMul
      (@QuotientGroup.Quotient.group G _ (CatOneTargetImage s t)
        (IsCatOneGroup.instNormalTargetImage s t e)).toMul
      (piOneCatOneKerBdyMulEquiv s t e))
      (@QuotientGroup.mk G _ (CatOneTargetImage s t) g) =
      @IsPrecrossedModule.mkPiOne (CatOneKer s) G _ _
        (CatOneKer.instMulDistribMulAction s e) (catOneKerBdy s t)
        (CatOneKer.instIsPrecrossedModuleBdy s t e) g := rfl
end HomotopyGroups
end NaturalityAndHomotopy

end PaperLib
