module

public import PaperLib.GroupTheory.GroupAction.GeneralizedCrossedModule.Basic

/-!
# Generalized $\mathrm{cat}^1$-Groups and the Functor to Generalized Crossed Modules

This module develops the theory of **generalized $\mathrm{cat}^1$-groups** (Aytekin Arıcı–Şahan,
2022) over multiplicative groups with left self-action (`PaperLib.MulGroupWithAction`): triples
$(G, s, t)$ where $G \in \mathsf{Gr}^\bullet$ and $s, t : G \to G$ are morphisms in
$\mathsf{Gr}^\bullet$ satisfying:
1. $s \circ t = t$ and $t \circ s = s$;
2. ${}^y x = x$ for all $x \in \ker s$ and $y \in \ker t$,
all under standard Lean axioms.

We establish:
- The `Prop`-valued typeclass `PaperLib.IsGeneralizedCatOneGroup` on a pair of
  `PaperLib.MulGroupWithActionHom` endomorphisms `s t : MulGroupWithActionHom G G`.
- Comparison with ordinary intrinsic $\mathrm{cat}^1$-groups when $G$ carries the conjugation
  self-action, and the trivial-action identity example $(G, \mathrm{id}_G, \mathrm{id}_G)$.
- Morphisms (`PaperLib.GeneralizedCatOneGroupHom`) and the bundled category
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat` ($\mathsf{GC^1Gp}$).
- The canonical generalized crossed module $(\ker s, \mathrm{im}\,s, \overline{t})$ associated to
  any generalized $\mathrm{cat}^1$-group $(G, s, t)$, together with the functor
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.toGeneralizedCrossedModuleCat :
    GeneralizedCatOneGroupCat ⥤ GeneralizedCrossedModuleCat`.

## Main definitions

* `PaperLib.IsGeneralizedCatOneGroup`, `PaperLib.IsGeneralizedCatOneGroup.kerAction`,
  `PaperLib.IsGeneralizedCatOneGroup.kerBdy`.
* `PaperLib.GeneralizedCatOneGroupHom`, `PaperLib.GeneralizedCatOneGroupHom.id`,
  `PaperLib.GeneralizedCatOneGroupHom.comp`,
  `PaperLib.GeneralizedCatOneGroupHom.toGeneralizedCrossedModuleHom`.
* `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat`,
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.of`,
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.Hom`,
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.ofHom`,
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.toGeneralizedCrossedModuleCat`.

## Main results

* `PaperLib.isGeneralizedCatOneGroup_iff`, `PaperLib.IsGeneralizedCatOneGroup.source_idem`,
  `PaperLib.IsGeneralizedCatOneGroup.target_idem`,
  `PaperLib.IsGeneralizedCatOneGroup.range_eq_range`,
  `PaperLib.IsGeneralizedCatOneGroup.inv_mul_target_mem_ker`,
  `PaperLib.IsGeneralizedCatOneGroup.target_mem_range_source`.
* `PaperLib.IsGeneralizedCatOneGroup.ofConjCommute`,
  `PaperLib.IsGeneralizedCatOneGroup.commute_ker_of_conj`,
  `PaperLib.IsGeneralizedCatOneGroup.isGeneralizedCatOneGroup_conj_iff`,
  `PaperLib.IsGeneralizedCatOneGroup.trivialId`.
* `PaperLib.IsGeneralizedCatOneGroup.coe_kerAction_smul`,
  `PaperLib.IsGeneralizedCatOneGroup.coe_kerBdy_apply`,
  `PaperLib.IsGeneralizedCatOneGroup.isGeneralizedCrossedModule_kerBdy`.
* `PaperLib.GeneralizedCatOneGroupHom.comm_source`,
  `PaperLib.GeneralizedCatOneGroupHom.comm_target`,
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.hom_ofHom`,
  `PaperLib.CategoryTheory.GeneralizedCatOneGroupCat.hom_ext`.

## References

* G. Aytekin Arıcı and T. Şahan (2022), *Coverings and liftings of generalized crossed modules*,
  Categ. Gen. Algebr. Struct. Appl. **17** (1), 117–140, doi:10.52547/cgasa.2022.102491.
* M. Yavari and A. Salemkar (2018), *The category of generalized crossed modules*, Categ. Gen.
  Algebr. Struct. Appl. **10** (1), 157–171, doi:10.29252/cgasa.10.1.157.
* J.-L. Loday (1982), *Spaces with finitely many non-trivial homotopy groups*, J. Pure Appl.
  Algebra **24** (2), 179–202, doi:10.1016/0022-4049(82)90014-7.
* R. Brown, P. J. Higgins, and R. Sivera (2011), *Nonabelian Algebraic Topology*, EMS Tracts Math.
  **15**, European Mathematical Society, doi:10.4171/083, ISBN 9783037190838.
* S. Mac Lane (1998), *Categories for the Working Mathematician*, 2nd ed., Grad. Texts in Math.
  **5**, Springer-Verlag, New York, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2.

## Tags

generalized cat1-group, cat1-group, generalized crossed module, group with action
-/

public section

namespace PaperLib

/-! ### 1. Generalized $\mathrm{cat}^1$-Groups -/

section Defs

variable {G : Type*} [Group G] [MulGroupWithAction G]

/-- A *generalized $\mathrm{cat}^1$-group* (Aytekin Arıcı–Şahan, 2022) consists of a
multiplicative group with left self-action `G` and two self-action-preserving endomorphisms
`s t : MulGroupWithActionHom G G` satisfying:
1. `s (t g) = t g` and `t (s g) = s g` for all `g : G`;
2. `MulGroupWithAction.selfAct y x = x` for all `x ∈ ker s` and `y ∈ ker t`. -/
class IsGeneralizedCatOneGroup (s t : MulGroupWithActionHom G G) : Prop where
  /-- Absorption law `s ∘ t = t`. -/
  source_target (g : G) : s (t g) = t g
  /-- Absorption law `t ∘ s = s`. -/
  target_source (g : G) : t (s g) = s g
  /-- Kernel self-action triviality: `${}^y x = x` for `x ∈ ker s` and `y ∈ ker t`. -/
  ker_selfAct ⦃x y : G⦄ : x ∈ s.toMonoidHom.ker → y ∈ t.toMonoidHom.ker →
    MulGroupWithAction.selfAct y x = x

/-- Characterization of `IsGeneralizedCatOneGroup s t`. -/
theorem isGeneralizedCatOneGroup_iff {s t : MulGroupWithActionHom G G} :
    IsGeneralizedCatOneGroup s t ↔
      (∀ g : G, s (t g) = t g) ∧ (∀ g : G, t (s g) = s g) ∧
      (∀ ⦃x y : G⦄, x ∈ s.toMonoidHom.ker → y ∈ t.toMonoidHom.ker →
        MulGroupWithAction.selfAct y x = x) :=
  ⟨fun h ↦ ⟨h.source_target, h.target_source, h.ker_selfAct⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end Defs

namespace IsGeneralizedCatOneGroup

section Basic

variable {G : Type*} [Group G] [MulGroupWithAction G]

attribute [simp, grind =] source_target target_source

/-- `s` is idempotent: `s (s g) = s g`. -/
theorem source_idem (s t : MulGroupWithActionHom G G) [IsGeneralizedCatOneGroup s t] (g : G) :
    s (s g) = s g := by
  calc s (s g) = s (t (s g)) := by rw [target_source (s := s) (t := t)]
    _ = t (s g) := source_target (s := s) (t := t) (s g)
    _ = s g := target_source (s := s) (t := t) g

/-- `t` is idempotent: `t (t g) = t g`. -/
theorem target_idem (s t : MulGroupWithActionHom G G) [IsGeneralizedCatOneGroup s t] (g : G) :
    t (t g) = t g := by
  calc t (t g) = t (s (t g)) := by rw [source_target (s := s) (t := t)]
    _ = s (t g) := target_source (s := s) (t := t) (t g)
    _ = t g := source_target (s := s) (t := t) g

/-- The images of `s` and `t` coincide as subgroups of `G`. -/
theorem range_eq_range (s t : MulGroupWithActionHom G G) [IsGeneralizedCatOneGroup s t] :
    s.toMonoidHom.range = t.toMonoidHom.range := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨s g, target_source (s := s) (t := t) g⟩
  · rintro ⟨g, rfl⟩
    exact ⟨t g, source_target (s := s) (t := t) g⟩

/-- For any `g : G`, `g⁻¹ * t g ∈ ker t`. -/
theorem inv_mul_target_mem_ker (s t : MulGroupWithActionHom G G) [IsGeneralizedCatOneGroup s t]
    (g : G) : g⁻¹ * t g ∈ t.toMonoidHom.ker := by
  rw [MonoidHom.mem_ker]
  change t (g⁻¹ * t g) = 1
  rw [map_mul, map_inv, target_idem s t, inv_mul_cancel]

/-- For any `g : G`, `t g ∈ im s`. -/
theorem target_mem_range_source (s t : MulGroupWithActionHom G G) [IsGeneralizedCatOneGroup s t]
    (g : G) : t g ∈ s.toMonoidHom.range :=
  ⟨t g, source_target (s := s) (t := t) g⟩

end Basic

section Examples

/-- Under conjugation self-action, `IsGeneralizedCatOneGroup` holds whenever `s ∘ t = t`,
`t ∘ s = s`, and elements of `ker s` and `ker t` commute. -/
theorem ofConjCommute {H : Type*} [Group H] (s t : H →* H)
    (hst : ∀ h, s (t h) = t h) (hts : ∀ h, t (s h) = s h)
    (hcomm : ∀ ⦃x y : H⦄, x ∈ s.ker → y ∈ t.ker → Commute y x) :
    @IsGeneralizedCatOneGroup H _ (MulGroupWithAction.conj H)
      (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t) :=
  @IsGeneralizedCatOneGroup.mk H _ (MulGroupWithAction.conj H)
    (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t) hst hts
    (fun x y hx hy ↦ by
      change y * x * y⁻¹ = x
      rw [(hcomm hx hy).eq, mul_inv_cancel_right])

/-- Under conjugation self-action, a generalized $\mathrm{cat}^1$-group satisfies
`Commute y x` for all `x ∈ ker s` and `y ∈ ker t` (ordinary $\mathrm{cat}^1$-group). -/
theorem commute_ker_of_conj {H : Type*} [Group H] (s t : H →* H)
    (h : @IsGeneralizedCatOneGroup H _ (MulGroupWithAction.conj H)
      (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t))
    ⦃x y : H⦄ (hx : x ∈ s.ker) (hy : y ∈ t.ker) : Commute y x := by
  have hact := @IsGeneralizedCatOneGroup.ker_selfAct H _ (MulGroupWithAction.conj H)
    (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t) h x y hx hy
  change y * x * y⁻¹ = x at hact
  exact mul_inv_eq_iff_eq_mul.mp hact

/-- Characterization of generalized $\mathrm{cat}^1$-groups under conjugation self-action as
ordinary $\mathrm{cat}^1$-groups. -/
theorem isGeneralizedCatOneGroup_conj_iff {H : Type*} [Group H] (s t : H →* H) :
    @IsGeneralizedCatOneGroup H _ (MulGroupWithAction.conj H)
        (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t) ↔
      (∀ h, s (t h) = t h) ∧ (∀ h, t (s h) = s h) ∧
        (∀ ⦃x y : H⦄, x ∈ s.ker → y ∈ t.ker → Commute y x) :=
  ⟨fun h ↦
    ⟨@IsGeneralizedCatOneGroup.source_target H _ (MulGroupWithAction.conj H)
        (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t) h,
     @IsGeneralizedCatOneGroup.target_source H _ (MulGroupWithAction.conj H)
        (MulGroupWithActionHom.ofConj s) (MulGroupWithActionHom.ofConj t) h,
     commute_ker_of_conj s t h⟩,
   fun ⟨hst, hts, hcomm⟩ ↦ ofConjCommute s t hst hts hcomm⟩

/-- Every group `H` with trivial self-action and `(id, id)` forms a generalized
$\mathrm{cat}^1$-group. -/
theorem trivialId (H : Type*) [Group H] :
    @IsGeneralizedCatOneGroup H _ (MulGroupWithAction.trivial H)
      (@MulGroupWithActionHom.id H _ (MulGroupWithAction.trivial H))
      (@MulGroupWithActionHom.id H _ (MulGroupWithAction.trivial H)) :=
  @IsGeneralizedCatOneGroup.mk H _ (MulGroupWithAction.trivial H)
    (@MulGroupWithActionHom.id H _ (MulGroupWithAction.trivial H))
    (@MulGroupWithActionHom.id H _ (MulGroupWithAction.trivial H))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

end Examples

/-! ### 2. Associated Generalized Crossed Module $(\ker s, \mathrm{im}\,s, \overline{t})$ -/

section ToGeneralizedCrossedModule

variable {G : Type*} [Group G] [MulGroupWithAction G]
  (s t : MulGroupWithActionHom G G) [IsGeneralizedCatOneGroup s t]

/-- `im s` acts on `ker s` via the ambient self-action `${}^x g`. -/
@[expose, instance_reducible]
def kerAction : MulDistribMulAction s.toMonoidHom.range s.toMonoidHom.ker where
  smul x g :=
    ⟨MulGroupWithAction.selfAct x.1 g.1, MulGroupWithAction.IsSelfActInvariant.selfAct_mem g.2⟩
  one_smul g := Subtype.ext (MulGroupWithAction.one_selfAct g.1)
  mul_smul x₁ x₂ g := Subtype.ext (MulGroupWithAction.mul_selfAct x₁.1 x₂.1 g.1)
  smul_one x := Subtype.ext (MulGroupWithAction.selfAct_one x.1)
  smul_mul x g₁ g₂ := Subtype.ext (MulGroupWithAction.selfAct_mul x.1 g₁.1 g₂.1)

attribute [local instance] kerAction

/-- Coercion of `kerAction` scalar multiplication on `ker s`. -/
@[simp, grind =]
theorem coe_kerAction_smul (x : s.toMonoidHom.range) (g : s.toMonoidHom.ker) :
    ((x • g : s.toMonoidHom.ker) : G) = MulGroupWithAction.selfAct (x : G) (g : G) := rfl

/-- The restricted target homomorphism `t|_{\ker s} : \ker s \to \mathrm{im}\,s`. -/
@[expose]
def kerBdy : s.toMonoidHom.ker →* s.toMonoidHom.range where
  toFun g := ⟨t g.1, target_mem_range_source s t g.1⟩
  map_one' := Subtype.ext (map_one t)
  map_mul' g₁ g₂ := Subtype.ext (map_mul t g₁.1 g₂.1)

/-- Coercion of `kerBdy` evaluated on an element of `ker s`. -/
@[simp, grind =]
theorem coe_kerBdy_apply (g : s.toMonoidHom.ker) :
    ((kerBdy s t g : s.toMonoidHom.range) : G) = t g.1 := rfl

/-- For every generalized $\mathrm{cat}^1$-group `(G, s, t)`, the triple
`(ker s, im s, t|_{ker s})` is a generalized crossed module. -/
theorem isGeneralizedCrossedModule_kerBdy : IsGeneralizedCrossedModule (kerBdy s t) where
  bdy_smul x g := by
    apply Subtype.ext
    rcases x with ⟨_, ⟨g₁, rfl⟩⟩
    change t (MulGroupWithAction.selfAct (s g₁) g.1) =
      MulGroupWithAction.selfAct (s g₁) (t g.1)
    rw [t.map_selfAct, target_source (s := s) (t := t)]
  peiffer g g' := by
    apply Subtype.ext
    change MulGroupWithAction.selfAct (t g.1) g'.1 = MulGroupWithAction.selfAct g.1 g'.1
    have hmem : g.1⁻¹ * t g.1 ∈ t.toMonoidHom.ker := inv_mul_target_mem_ker s t g.1
    have hfix : MulGroupWithAction.selfAct (g.1⁻¹ * t g.1) g'.1 = g'.1 :=
      ker_selfAct (s := s) (t := t) g'.2 hmem
    calc MulGroupWithAction.selfAct (t g.1) g'.1
        = MulGroupWithAction.selfAct (g.1 * (g.1⁻¹ * t g.1)) g'.1 := by rw [mul_inv_cancel_left]
      _ = MulGroupWithAction.selfAct g.1
            (MulGroupWithAction.selfAct (g.1⁻¹ * t g.1) g'.1) :=
          MulGroupWithAction.mul_selfAct _ _ _
      _ = MulGroupWithAction.selfAct g.1 g'.1 := by rw [hfix]

end ToGeneralizedCrossedModule

end IsGeneralizedCatOneGroup

/-! ### 3. Morphisms and the Category `GeneralizedCatOneGroupCat` ($\mathsf{GC^1Gp}$) -/

/-- A morphism of generalized $\mathrm{cat}^1$-groups `(G, s, t) → (G', s', t')` is a morphism
`f : G → G'` in `Gr•` commuting with both `s` and `t`. -/
@[ext]
structure GeneralizedCatOneGroupHom {G G' : Type*}
    [Group G] [MulGroupWithAction G] [Group G'] [MulGroupWithAction G']
    (s t : MulGroupWithActionHom G G) (s' t' : MulGroupWithActionHom G' G') where
  /-- The underlying `MulGroupWithActionHom`. -/
  hom : MulGroupWithActionHom G G'
  /-- Compatibility with the source endomorphism: `f ∘ s = s' ∘ f`. -/
  comm_source' (g : G) : hom (s g) = s' (hom g)
  /-- Compatibility with the target endomorphism: `f ∘ t = t' ∘ f`. -/
  comm_target' (g : G) : hom (t g) = t' (hom g)

namespace GeneralizedCatOneGroupHom

section Basic

variable {G₁ G₂ G₃ : Type*}
  [Group G₁] [MulGroupWithAction G₁] [Group G₂] [MulGroupWithAction G₂]
  [Group G₃] [MulGroupWithAction G₃]
  {s₁ t₁ : MulGroupWithActionHom G₁ G₁} {s₂ t₂ : MulGroupWithActionHom G₂ G₂}
  {s₃ t₃ : MulGroupWithActionHom G₃ G₃}

/-- Source compatibility for a morphism of generalized $\mathrm{cat}^1$-groups. -/
@[simp, grind =]
theorem comm_source (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) (g : G₁) :
    f.hom (s₁ g) = s₂ (f.hom g) := f.comm_source' g

/-- Target compatibility for a morphism of generalized $\mathrm{cat}^1$-groups. -/
@[simp, grind =]
theorem comm_target (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) (g : G₁) :
    f.hom (t₁ g) = t₂ (f.hom g) := f.comm_target' g

/-- Identity morphism of generalized $\mathrm{cat}^1$-groups. -/
@[expose]
def id (s t : MulGroupWithActionHom G₁ G₁) : GeneralizedCatOneGroupHom s t s t where
  hom := MulGroupWithActionHom.id G₁
  comm_source' _ := rfl
  comm_target' _ := rfl

/-- Underlying `MulGroupWithActionHom` of the identity morphism. -/
@[simp]
theorem id_hom (s t : MulGroupWithActionHom G₁ G₁) :
    (id s t).hom = MulGroupWithActionHom.id G₁ := rfl

/-- Composition of morphisms of generalized $\mathrm{cat}^1$-groups. -/
@[expose]
def comp (g : GeneralizedCatOneGroupHom s₂ t₂ s₃ t₃)
    (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) :
    GeneralizedCatOneGroupHom s₁ t₁ s₃ t₃ where
  hom := g.hom.comp f.hom
  comm_source' x := by
    change g.hom (f.hom (s₁ x)) = s₃ (g.hom (f.hom x))
    rw [f.comm_source, g.comm_source]
  comm_target' x := by
    change g.hom (f.hom (t₁ x)) = t₃ (g.hom (f.hom x))
    rw [f.comm_target, g.comm_target]

/-- Underlying `MulGroupWithActionHom` of a composite morphism. -/
@[simp]
theorem comp_hom (g : GeneralizedCatOneGroupHom s₂ t₂ s₃ t₃)
    (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) :
    (g.comp f).hom = g.hom.comp f.hom := rfl

/-- Left identity law for morphism composition. -/
@[simp]
theorem id_comp (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) : (id s₂ t₂).comp f = f := by
  ext x; rfl

/-- Right identity law for morphism composition. -/
@[simp]
theorem comp_id (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) : f.comp (id s₁ t₁) = f := by
  ext x; rfl

/-- Associativity of composition for morphisms of generalized $\mathrm{cat}^1$-groups. -/
theorem comp_assoc {G₄ : Type*} [Group G₄] [MulGroupWithAction G₄]
    {s₄ t₄ : MulGroupWithActionHom G₄ G₄}
    (h : GeneralizedCatOneGroupHom s₃ t₃ s₄ t₄) (g : GeneralizedCatOneGroupHom s₂ t₂ s₃ t₃)
    (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

/-- Induced morphism of associated generalized crossed modules
`(\ker s₁, \mathrm{im}\,s₁, \overline{t}_1) → (\ker s₂, \mathrm{im}\,s₂, \overline{t}_2)`. -/
@[expose]
def toGeneralizedCrossedModuleHom
    [IsGeneralizedCatOneGroup s₁ t₁] [IsGeneralizedCatOneGroup s₂ t₂]
    (f : GeneralizedCatOneGroupHom s₁ t₁ s₂ t₂) :
    @GeneralizedCrossedModuleHom _ _ _ _ _ _ _ _
      (IsGeneralizedCatOneGroup.kerAction s₁) _ _ _ _
      (IsGeneralizedCatOneGroup.kerAction s₂)
      (IsGeneralizedCatOneGroup.kerBdy s₁ t₁) (IsGeneralizedCatOneGroup.kerBdy s₂ t₂) :=
  let _ : MulDistribMulAction s₁.toMonoidHom.range s₁.toMonoidHom.ker :=
    IsGeneralizedCatOneGroup.kerAction s₁
  let _ : MulDistribMulAction s₂.toMonoidHom.range s₂.toMonoidHom.ker :=
    IsGeneralizedCatOneGroup.kerAction s₂
  { homTop :=
      { toFun := fun g ↦ ⟨f.hom g.1, by
          rw [MonoidHom.mem_ker]
          change s₂ (f.hom g.1) = 1
          have hg : s₁ g.1 = 1 := g.2
          rw [← f.comm_source, hg, map_one]⟩
        map_one' := Subtype.ext (map_one f.hom)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul f.hom g₁.1 g₂.1) }
    homBot :=
      { toFun := fun x ↦ ⟨f.hom x.1, by
          rcases x.2 with ⟨g, hg⟩
          have hg' : s₁ g = x.1 := hg
          exact ⟨f.hom g, by
            change s₂ (f.hom g) = f.hom x.1
            rw [← f.comm_source, hg']⟩⟩
        map_one' := Subtype.ext (map_one f.hom)
        map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul f.hom x₁.1 x₂.1) }
    comm_bdy' := fun g ↦ Subtype.ext (f.comm_target g.1).symm
    map_smul' := fun x g ↦ Subtype.ext (f.hom.map_selfAct x.1 g.1) }

end Basic

end GeneralizedCatOneGroupHom

/-! ### 4. Bundled Category $\mathsf{GC^1Gp}$ and Functor $\mathsf{GC^1Gp} \to \mathsf{GXMod}$ -/

namespace CategoryTheory

open _root_.CategoryTheory

universe u

/-- A bundled generalized $\mathrm{cat}^1$-group as an object of `GeneralizedCatOneGroupCat`
($\mathsf{GC^1Gp}$). -/
structure GeneralizedCatOneGroupCat : Type (u + 1) where
  /-- The underlying group with action `G`. -/
  carrier : MulGroupWithActionCat.{u}
  /-- The source endomorphism `s : G → G` in `Gr•`. -/
  source : MulGroupWithActionHom carrier carrier
  /-- The target endomorphism `t : G → G` in `Gr•`. -/
  target : MulGroupWithActionHom carrier carrier
  /-- Proof that `(carrier, source, target)` is a generalized $\mathrm{cat}^1$-group. -/
  [isGenCatOne : IsGeneralizedCatOneGroup source target]

attribute [instance] GeneralizedCatOneGroupCat.isGenCatOne

namespace GeneralizedCatOneGroupCat

/-- Construct an object of `GeneralizedCatOneGroupCat` from unbundled data. -/
abbrev of {G : Type u} [Group G] [MulGroupWithAction G]
    (s t : MulGroupWithActionHom G G) [h : IsGeneralizedCatOneGroup s t] :
    GeneralizedCatOneGroupCat.{u} :=
  { carrier := MulGroupWithActionCat.of G
    source := s
    target := t
    isGenCatOne := h }

/-- Morphisms in `GeneralizedCatOneGroupCat` wrap `GeneralizedCatOneGroupHom`. -/
@[ext]
structure Hom (X Y : GeneralizedCatOneGroupCat.{u}) where
  /-- The underlying `GeneralizedCatOneGroupHom`. -/
  hom : GeneralizedCatOneGroupHom X.source X.target Y.source Y.target

/-- Category structure on `GeneralizedCatOneGroupCat`. -/
instance instCategory : Category GeneralizedCatOneGroupCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨GeneralizedCatOneGroupHom.id X.source X.target⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := Hom.ext (GeneralizedCatOneGroupHom.comp_id _)
  comp_id _ := Hom.ext (GeneralizedCatOneGroupHom.id_comp _)
  assoc _ _ _ := Hom.ext (GeneralizedCatOneGroupHom.comp_assoc _ _ _)

/-- Package a `GeneralizedCatOneGroupHom` as a morphism in `GeneralizedCatOneGroupCat`. -/
@[expose]
def ofHom {X Y : GeneralizedCatOneGroupCat.{u}}
    (f : GeneralizedCatOneGroupHom X.source X.target Y.source Y.target) : X ⟶ Y :=
  ⟨f⟩

/-- Unwrapping `ofHom` recovers the underlying `GeneralizedCatOneGroupHom`. -/
@[simp]
theorem hom_ofHom {X Y : GeneralizedCatOneGroupCat.{u}}
    (f : GeneralizedCatOneGroupHom X.source X.target Y.source Y.target) : (ofHom f).hom = f := rfl

/-- Extensionality for morphisms in `GeneralizedCatOneGroupCat`. -/
@[ext]
theorem hom_ext {X Y : GeneralizedCatOneGroupCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.carrier, f.hom.hom x = g.hom.hom x) : f = g :=
  Hom.ext (GeneralizedCatOneGroupHom.ext (MulGroupWithActionHom.ext_fun h))

/-- The canonical functor $\mathsf{GC^1Gp} \to \mathsf{GXMod}$ sending `(G, s, t)` to
`(\ker s, \mathrm{im}\,s, t|_{\ker s})`. -/
@[expose]
def toGeneralizedCrossedModuleCat :
    GeneralizedCatOneGroupCat.{u} ⥤ GeneralizedCrossedModuleCat.{u} where
  obj X :=
    { top := MulGroupWithActionCat.of X.source.toMonoidHom.ker
      bot := MulGroupWithActionCat.of X.source.toMonoidHom.range
      act := IsGeneralizedCatOneGroup.kerAction X.source
      bdy := IsGeneralizedCatOneGroup.kerBdy X.source X.target
      isGenCrossed := IsGeneralizedCatOneGroup.isGeneralizedCrossedModule_kerBdy X.source X.target }
  map f :=
    GeneralizedCrossedModuleCat.ofHom f.hom.toGeneralizedCrossedModuleHom
  map_id X := by
    apply GeneralizedCrossedModuleCat.hom_ext
    · ext x; rfl
    · ext x; rfl
  map_comp f g := by
    apply GeneralizedCrossedModuleCat.hom_ext
    · ext x; rfl
    · ext x; rfl

end GeneralizedCatOneGroupCat

end CategoryTheory

end PaperLib
