module

public import PaperLib.GroupTheory.GroupAction.GeneralizedCrossedModule.Basic

/-!
# Coverings and Liftings of Generalized Crossed Modules

This module develops the theory of **covering morphisms** and **liftings** of generalized crossed
modules (Aytekin Arıcı–Şahan, 2022) and establishes the natural equivalence between the category of
coverings $\mathsf{Cov}_{\mathsf{GXMod}}(A, B, \alpha)$ and the category of liftings
$\mathsf{LGXM}/(A, B, \alpha)$ for any fixed generalized crossed module $(A, B, \alpha)$, all under
standard Lean axioms.

## Main definitions

* **Coverings**: `PaperLib.GeneralizedCrossedModuleHom.IsCovering`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.topMulEquiv`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.topGwaEquiv`,
  `PaperLib.GeneralizedCrossedModuleHom.transportCod`.
* **Liftings**: `PaperLib.GeneralizedCrossedModule.pullbackAction`,
  `PaperLib.GeneralizedCrossedModule.IsLifting`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.toGeneralizedCrossedModuleHom`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.compHom`.
* **Category equivalence**:
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.CoveringObj`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.CoveringHom`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.LiftingObj`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.LiftingHom`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.LiftingObj.toGxmod`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.LiftingHom.toGxmodHom`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.liftingToCoveringFunctor`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.coveringToLiftingFunctor`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.liftingEquivCovering`,
  `PaperLib.CategoryTheory.GeneralizedCrossedModuleCat.coveringEquivLifting`.

## Main results

* **Coverings**: `PaperLib.GeneralizedCrossedModuleHom.isCovering_iff`,
  `PaperLib.GeneralizedCrossedModuleHom.isCovering_id`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.isAspherical_dom`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.isAspherical_dom_of_subtype`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.isCovering_transportCod`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.comp`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.of_comp_left`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.exists_lift_iff`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.exists_covering_over_iff`,
  `PaperLib.GeneralizedCrossedModuleHom.IsCovering.exists_equiv_over_iff`.
* **Liftings**: `PaperLib.GeneralizedCrossedModule.isLifting_iff`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.ker_le`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.isCovering_toHom`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.isAspherical`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.isSelfActInvariant_range`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.transportCod`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.comp`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.of_comp_injective`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.exists_lift_hom_iff`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.exists_lifting_over_iff`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.exists_lifting_iff`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.exists_equiv_over_iff`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.quotientByIdeal`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.quotientByIdeal_and_ker`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.rangeRestrict`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.naturalLifting`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.ofTransportCod`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.ofTransportDom`,
  `PaperLib.GeneralizedCrossedModule.IsLifting.isAspherical_subtype`.

## References

* G. Aytekin Arıcı and T. Şahan (2022), *Coverings and liftings of generalized crossed modules*,
  Categ. Gen. Algebr. Struct. Appl. **17** (1), 117–140, doi:10.52547/cgasa.2022.102491.
* M. Yavari and A. Salemkar (2018), *The category of generalized crossed modules*, Categ. Gen.
  Algebr. Struct. Appl. **10** (1), 157–171, doi:10.29252/cgasa.10.1.157.
* R. Brown, P. J. Higgins, and R. Sivera (2011), *Nonabelian Algebraic Topology*, EMS Tracts Math.
  **15**, European Mathematical Society, doi:10.4171/083, ISBN 9783037190838.
* S. Mac Lane (1998), *Categories for the Working Mathematician*, 2nd ed., Grad. Texts in Math.
  **5**, Springer-Verlag, New York, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2.

## Tags

generalized crossed module, covering morphism, lifting, category equivalence
-/

public section

namespace PaperLib

/-! ### 1. Covering Morphisms of Generalized Crossed Modules -/

namespace GeneralizedCrossedModuleHom

section Covering

variable {A B A' B' A'' B'' : Type*}
  [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B] [MulDistribMulAction B A]
  [Group A'] [MulGroupWithAction A'] [Group B'] [MulGroupWithAction B']
  [MulDistribMulAction B' A']
  [Group A''] [MulGroupWithAction A''] [Group B''] [MulGroupWithAction B'']
  [MulDistribMulAction B'' A'']
  {bdy : A →* B} {bdy' : A' →* B'} {bdy'' : A'' →* B''}

/-- A morphism `f : (A', B', α') → (A, B, α)` of generalized crossed modules is a *covering
morphism* if its top homomorphism `f.homTop : A' →* A` is bijective (a group isomorphism, hence
also a `Gr•`-isomorphism when source and target are generalized crossed modules). -/
@[expose]
def IsCovering (f : GeneralizedCrossedModuleHom bdy' bdy) : Prop :=
  Function.Bijective f.homTop

/-- Characterization of `IsCovering f` as bijectivity of `f.homTop`. -/
theorem isCovering_iff (f : GeneralizedCrossedModuleHom bdy' bdy) :
    IsCovering f ↔ Function.Bijective f.homTop := Iff.rfl

/-- The identity morphism on any generalized crossed module is a covering morphism. -/
theorem isCovering_id (bdy : A →* B) : IsCovering (id bdy) :=
  Function.bijective_id

/-- The top component of a covering morphism as a `MulEquiv`. -/
@[expose]
noncomputable def IsCovering.topMulEquiv {f : GeneralizedCrossedModuleHom bdy' bdy}
    (hf : IsCovering f) : A' ≃* A :=
  MulEquiv.ofBijective f.homTop hf

/-- Evaluation of `IsCovering.topMulEquiv`. -/
@[simp, grind =]
theorem IsCovering.topMulEquiv_apply {f : GeneralizedCrossedModuleHom bdy' bdy}
    (hf : IsCovering f) (a' : A') : hf.topMulEquiv a' = f.homTop a' := rfl

/-- The top component of a covering morphism between generalized crossed modules as a
`MulGroupWithActionEquiv`. -/
noncomputable def IsCovering.topGwaEquiv [IsGeneralizedCrossedModule bdy']
    [IsGeneralizedCrossedModule bdy] {f : GeneralizedCrossedModuleHom bdy' bdy}
    (hf : IsCovering f) : MulGroupWithActionEquiv A' A :=
  MulGroupWithActionEquiv.ofBijective f.homTopGwa hf

/-- Evaluation of `IsCovering.topGwaEquiv`. -/
@[simp, grind =]
theorem IsCovering.topGwaEquiv_apply [IsGeneralizedCrossedModule bdy']
    [IsGeneralizedCrossedModule bdy] {f : GeneralizedCrossedModuleHom bdy' bdy}
    (hf : IsCovering f) (a' : A') : hf.topGwaEquiv a' = f.homTop a' := by
  dsimp [IsCovering.topGwaEquiv]
  exact MulGroupWithActionEquiv.ofBijective_apply f.homTopGwa hf a'

/-- If `f : (A', B', α') → (A, B, α)` is a covering morphism of an aspherical generalized crossed
module, then `(A', B', α')` is also aspherical. -/
theorem IsCovering.isAspherical_dom {f : GeneralizedCrossedModuleHom bdy' bdy}
    (hf : IsCovering f) (hasph : IsGeneralizedCrossedModule.IsAspherical bdy) :
    IsGeneralizedCrossedModule.IsAspherical bdy' := by
  rw [IsGeneralizedCrossedModule.isAspherical_iff_injective] at hasph ⊢
  intro x y hxy
  apply hf.1
  apply hasph
  rw [f.comm_bdy, f.comm_bdy, hxy]

/-- Every covering of the generalized crossed module `(H, G, i)` associated to a
self-action-invariant subgroup `H ≤ G` is aspherical. -/
theorem IsCovering.isAspherical_dom_of_subtype {G : Type*} [Group G] [MulGroupWithAction G]
    (H : Subgroup G) [MulGroupWithAction.IsSelfActInvariant H]
    {f : @GeneralizedCrossedModuleHom A' B' H G _ _ _ _ _ _ _ _ _
      (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction H) bdy' H.subtype}
    (hf : @IsCovering H G A' B' _ _ _ _
      (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction H)
      _ _ _ _ _ H.subtype bdy' f) :
    IsGeneralizedCrossedModule.IsAspherical bdy' :=
  let _ : MulDistribMulAction G H :=
    MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction H
  @IsCovering.isAspherical_dom H G A' B' _ _ _ _ _ _ _ _ _ _ H.subtype bdy' f hf
    (MulGroupWithAction.IsSelfActInvariant.isAspherical_subtype H)

/-- Transporting both base groups of a covering morphism along `Gr•`-isomorphisms
`h : B' ≃_Gr• C'` and `k : B ≃_Gr• C` produces a morphism `⟨f.homTop, k ∘ f.homBot ∘ h⁻¹⟩`. -/
@[expose]
def transportCod {C C' : Type*}
    [Group C] [MulGroupWithAction C] [Group C'] [MulGroupWithAction C']
    (f : GeneralizedCrossedModuleHom bdy' bdy)
    (h : MulGroupWithActionEquiv B' C') (k : MulGroupWithActionEquiv B C) :
    @GeneralizedCrossedModuleHom A' C' A C _ _ _ _
      (IsGeneralizedCrossedModule.transportCodAction h) _ _ _ _
      (IsGeneralizedCrossedModule.transportCodAction k)
      (h.toMulEquiv.toMonoidHom.comp bdy') (k.toMulEquiv.toMonoidHom.comp bdy) :=
  let _ : MulDistribMulAction C' A' := IsGeneralizedCrossedModule.transportCodAction h
  let _ : MulDistribMulAction C A := IsGeneralizedCrossedModule.transportCodAction k
  { homTop := f.homTop
    homBot := (k.toMulEquiv.toMonoidHom.comp f.homBot).comp h.symm.toMulEquiv.toMonoidHom
    comm_bdy' := fun a' ↦ by
      change k (bdy (f.homTop a')) = k (f.homBot (h.symm (h (bdy' a'))))
      rw [h.symm_apply_apply, f.comm_bdy]
    map_smul' := fun c' a' ↦ by
      change f.homTop (h.symm c' • a') =
        k.symm (k (f.homBot (h.symm c'))) • f.homTop a'
      rw [k.symm_apply_apply, f.homTop_smul] }

/-- The codomain-transported morphism of a covering morphism is again a covering morphism. -/
theorem IsCovering.isCovering_transportCod {C C' : Type*}
    [Group C] [MulGroupWithAction C] [Group C'] [MulGroupWithAction C']
    {f : GeneralizedCrossedModuleHom bdy' bdy} (hf : IsCovering f)
    (h : MulGroupWithActionEquiv B' C') (k : MulGroupWithActionEquiv B C) :
    @IsCovering A C A' C' _ _ _ _ (IsGeneralizedCrossedModule.transportCodAction k)
      _ _ _ _ (IsGeneralizedCrossedModule.transportCodAction h)
      (k.toMulEquiv.toMonoidHom.comp bdy) (h.toMulEquiv.toMonoidHom.comp bdy')
      (transportCod f h k) :=
  hf

/-- Composition of two covering morphisms is a covering morphism. -/
theorem IsCovering.comp {f : GeneralizedCrossedModuleHom bdy' bdy}
    {g : GeneralizedCrossedModuleHom bdy'' bdy'}
    (hf : IsCovering f) (hg : IsCovering g) :
    IsCovering (f.comp g) :=
  ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

/-- Any morphism between two coverings of `(A, B, α)` (commuting over `(A, B, α)`) is itself a
covering morphism. -/
theorem IsCovering.of_comp_left {f : GeneralizedCrossedModuleHom bdy'' bdy'}
    {p₁ : GeneralizedCrossedModuleHom bdy'' bdy} {p₂ : GeneralizedCrossedModuleHom bdy' bdy}
    (hp₁ : IsCovering p₁) (hp₂ : IsCovering p₂) (hcomm : p₂.comp f = p₁) :
    IsCovering f := by
  have htop : ∀ a : A'', p₂.homTop (f.homTop a) = p₁.homTop a := fun a ↦
    DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop hcomm) a
  constructor
  · intro x y hxy
    apply hp₁.1
    rw [← htop, ← htop, hxy]
  · intro y
    obtain ⟨x, hx⟩ := hp₁.2 (p₂.homTop y)
    refine ⟨x, hp₂.1 ?_⟩
    rw [htop, hx]

/-- **Lifting criterion for coverings of generalized crossed modules** (Aytekin Arıcı–Şahan, 2022):
given a simply connected generalized crossed module `(C, D, γ)`, a morphism
`f : (C, D, γ) → (A, B, α)`, and a covering morphism `p : (Ã, B̃, α̃) → (A, B, α)`, there exists a
generalized crossed module morphism `f' : (C, D, γ) → (Ã, B̃, α̃)` with `p ∘ f' = f` if and only if
`f.homTop (ker γ) ≤ p.homTop (ker α̃)`. -/
theorem IsCovering.exists_lift_iff [IsGeneralizedCrossedModule bdy'']
    [IsGeneralizedCrossedModule bdy'] [IsGeneralizedCrossedModule bdy]
    (hsurj : IsGeneralizedCrossedModule.IsSimplyConnected bdy'')
    (f : GeneralizedCrossedModuleHom bdy'' bdy)
    {p : GeneralizedCrossedModuleHom bdy' bdy} (hp : IsCovering p) :
    (∃ f' : GeneralizedCrossedModuleHom bdy'' bdy', p.comp f' = f) ↔
      Subgroup.map f.homTop bdy''.ker ≤ Subgroup.map p.homTop bdy'.ker := by
  constructor
  · rintro ⟨f', hf'⟩ _ ⟨c, hc, rfl⟩
    have hc' : bdy'' c = 1 := hc
    refine ⟨f'.homTop c, ?_, ?_⟩
    · change bdy' (f'.homTop c) = 1
      rw [f'.comm_bdy, hc', map_one]
    · exact DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop hf') c
  · intro hker
    classical
    let eA : A' ≃* A := hp.topMulEquiv
    let fTop : A'' →* A' := eA.symm.toMonoidHom.comp f.homTop
    have hfTop_ker : ∀ c ∈ bdy''.ker, fTop c ∈ bdy'.ker := by
      intro c hc
      have hmem : f.homTop c ∈ Subgroup.map p.homTop bdy'.ker :=
        hker ⟨c, hc, rfl⟩
      rcases hmem with ⟨a', ha', ha'eq⟩
      have heq : fTop c = a' := by
        change eA.symm (f.homTop c) = a'
        rw [← ha'eq]
        exact eA.symm_apply_apply a'
      rwa [heq]
    have hg'_well : ∀ {c₁ c₂ : A''}, bdy'' c₁ = bdy'' c₂ → bdy' (fTop c₁) = bdy' (fTop c₂) := by
      intro c₁ c₂ h
      have hker' : c₁⁻¹ * c₂ ∈ bdy''.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
      have h1 : bdy' (fTop (c₁⁻¹ * c₂)) = 1 := MonoidHom.mem_ker.mp (hfTop_ker _ hker')
      rw [map_mul, map_inv, map_mul, map_inv] at h1
      exact eq_of_inv_mul_eq_one h1
    let gFun : B'' → B' := fun d ↦ bdy' (fTop (hsurj d).choose)
    have hgFun_eq : ∀ c : A'', gFun (bdy'' c) = bdy' (fTop c) := fun c ↦
      hg'_well (hsurj (bdy'' c)).choose_spec
    let gBot : B'' →* B' :=
      { toFun := gFun
        map_one' := by
          rw [← map_one bdy'', hgFun_eq, map_one, map_one]
        map_mul' := fun d₁ d₂ ↦ by
          rcases hsurj d₁ with ⟨c₁, rfl⟩
          rcases hsurj d₂ with ⟨c₂, rfl⟩
          rw [← map_mul bdy'', hgFun_eq, hgFun_eq, hgFun_eq, map_mul, map_mul] }
    have hp_fTop : ∀ c : A'', p.homTop (fTop c) = f.homTop c := fun c ↦
      eA.apply_symm_apply (f.homTop c)
    have hsmul : ∀ (d : B'') (c : A''), fTop (d • c) = gBot d • fTop c := by
      intro d c
      rcases hsurj d with ⟨c₀, rfl⟩
      change fTop (bdy'' c₀ • c) = gFun (bdy'' c₀) • fTop c
      rw [hgFun_eq, IsGeneralizedCrossedModule.peiffer (bdy := bdy''),
        IsGeneralizedCrossedModule.peiffer (bdy := bdy')]
      apply eA.injective
      change p.homTop (fTop (MulGroupWithAction.selfAct c₀ c)) =
        p.homTop (MulGroupWithAction.selfAct (fTop c₀) (fTop c))
      rw [hp_fTop, p.homTop_map_selfAct, hp_fTop, hp_fTop, f.homTop_map_selfAct]
    refine ⟨⟨fTop, gBot, fun c ↦ (hgFun_eq c).symm, hsmul⟩, ?_⟩
    ext x
    · exact hp_fTop x
    · rcases hsurj x with ⟨c, rfl⟩
      change p.homBot (gFun (bdy'' c)) = f.homBot (bdy'' c)
      rw [hgFun_eq, ← p.comm_bdy, hp_fTop, f.comm_bdy]

/-- Given two covering morphisms `p₁ : (Ã, B̃, α̃) → (A, B, α)` and `p₂ : (A', B', α') → (A, B, α)`
with `(A', B', α')` simply connected, there exists a covering morphism `h : (A', B', α') →
(Ã, B̃, α̃)` over `(A, B, α)` iff `p₂.homTop (ker α') ≤ p₁.homTop (ker α̃)`. -/
theorem IsCovering.exists_covering_over_iff [IsGeneralizedCrossedModule bdy'']
    [IsGeneralizedCrossedModule bdy'] [IsGeneralizedCrossedModule bdy]
    (hsurj : IsGeneralizedCrossedModule.IsSimplyConnected bdy'')
    {p₁ : GeneralizedCrossedModuleHom bdy' bdy} (hp₁ : IsCovering p₁)
    {p₂ : GeneralizedCrossedModuleHom bdy'' bdy} (hp₂ : IsCovering p₂) :
    (∃ h : GeneralizedCrossedModuleHom bdy'' bdy', IsCovering h ∧ p₁.comp h = p₂) ↔
      Subgroup.map p₂.homTop bdy''.ker ≤ Subgroup.map p₁.homTop bdy'.ker := by
  rw [← hp₁.exists_lift_iff hsurj p₂]
  constructor
  · rintro ⟨h, _, hh⟩; exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩; exact ⟨h, IsCovering.of_comp_left hp₂ hp₁ hh, hh⟩

/-- Given two simply connected coverings `p₁ : (Ã, B̃, α̃) → (A, B, α)` and
`p₂ : (A', B', α') → (A, B, α)`, there exists an isomorphism `e : (A', B', α') ≃ (Ã, B̃, α̃)`
over `(A, B, α)` (i.e. `p₁ ∘ e = p₂`) if and only if `p₂.homTop (ker α') = p₁.homTop (ker α̃)`. -/
theorem IsCovering.exists_equiv_over_iff [IsGeneralizedCrossedModule bdy'']
    [IsGeneralizedCrossedModule bdy'] [IsGeneralizedCrossedModule bdy]
    (hsurj₁ : IsGeneralizedCrossedModule.IsSimplyConnected bdy')
    (hsurj₂ : IsGeneralizedCrossedModule.IsSimplyConnected bdy'')
    {p₁ : GeneralizedCrossedModuleHom bdy' bdy} (hp₁ : IsCovering p₁)
    {p₂ : GeneralizedCrossedModuleHom bdy'' bdy} (hp₂ : IsCovering p₂) :
    (∃ e : GeneralizedCrossedModuleEquiv bdy'' bdy',
        p₁.comp e.toGeneralizedCrossedModuleHom = p₂) ↔
      Subgroup.map p₂.homTop bdy''.ker = Subgroup.map p₁.homTop bdy'.ker := by
  constructor
  · rintro ⟨e, he⟩
    have h1 : Subgroup.map p₂.homTop bdy''.ker ≤ Subgroup.map p₁.homTop bdy'.ker :=
      (hp₁.exists_lift_iff hsurj₂ p₂).mp ⟨e.toGeneralizedCrossedModuleHom, he⟩
    have he_symm : p₂.comp e.symm.toGeneralizedCrossedModuleHom = p₁ := by
      ext x
      · have h := DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop he)
          (e.equivTop.symm x)
        change p₂.homTop (e.equivTop.symm x) = p₁.homTop x
        change p₁.homTop (e.equivTop (e.equivTop.symm x)) = p₂.homTop (e.equivTop.symm x) at h
        rw [e.equivTop.apply_symm_apply] at h
        exact h.symm
      · have h := DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homBot he)
          (e.equivBot.symm x)
        change p₂.homBot (e.equivBot.symm x) = p₁.homBot x
        change p₁.homBot (e.equivBot (e.equivBot.symm x)) = p₂.homBot (e.equivBot.symm x) at h
        rw [e.equivBot.apply_symm_apply] at h
        exact h.symm
    have h2 : Subgroup.map p₁.homTop bdy'.ker ≤ Subgroup.map p₂.homTop bdy''.ker :=
      (hp₂.exists_lift_iff hsurj₁ p₁).mp ⟨e.symm.toGeneralizedCrossedModuleHom, he_symm⟩
    exact le_antisymm h1 h2
  · intro hEq
    obtain ⟨f, hf⟩ := (hp₁.exists_lift_iff hsurj₂ p₂).mpr hEq.le
    obtain ⟨g, hg⟩ := (hp₂.exists_lift_iff hsurj₁ p₁).mpr hEq.symm.le
    have hgf_top : ∀ a'' : A'', g.homTop (f.homTop a'') = a'' := fun a'' ↦ by
      apply hp₂.1
      have h1 := DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop hg) (f.homTop a'')
      have h2 := DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop hf) a''
      exact h1.trans h2
    have hfg_top : ∀ a' : A', f.homTop (g.homTop a') = a' := fun a' ↦ by
      apply hp₁.1
      have h1 := DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop hf) (g.homTop a')
      have h2 := DFunLike.congr_fun (congrArg GeneralizedCrossedModuleHom.homTop hg) a'
      exact h1.trans h2
    have hgf_bot : ∀ b'' : B'', g.homBot (f.homBot b'') = b'' := fun b'' ↦ by
      rcases hsurj₂ b'' with ⟨a'', rfl⟩
      rw [← f.comm_bdy, ← g.comm_bdy, hgf_top]
    have hfg_bot : ∀ b' : B', f.homBot (g.homBot b') = b' := fun b' ↦ by
      rcases hsurj₁ b' with ⟨a', rfl⟩
      rw [← g.comm_bdy, ← f.comm_bdy, hfg_top]
    refine ⟨⟨⟨⟨f.homTop, g.homTop, hgf_top, hfg_top⟩, f.homTop.map_mul⟩,
      ⟨⟨f.homBot, g.homBot, hgf_bot, hfg_bot⟩, f.homBot.map_mul⟩,
      f.comm_bdy', f.map_smul'⟩, hf⟩

end Covering

end GeneralizedCrossedModuleHom

/-! ### 2. Liftings of Generalized Crossed Modules -/

namespace GeneralizedCrossedModule

section Pullback

variable {A B X : Type*} [Group A] [Group B] [MulDistribMulAction B A] [Group X]

/-- Action of `X` on `A` pulled back along a group homomorphism `ω : X →* B`, given by
`x • a = ω x • a`. -/
@[expose, instance_reducible]
def pullbackAction (ω : X →* B) : MulDistribMulAction X A where
  smul x a := ω x • a
  one_smul a := by
    change ω 1 • a = a
    rw [map_one, one_smul]
  mul_smul x₁ x₂ a := by
    change ω (x₁ * x₂) • a = ω x₁ • (ω x₂ • a)
    rw [map_mul, mul_smul]
  smul_one x := by
    change ω x • (1 : A) = 1
    exact smul_one _
  smul_mul x a₁ a₂ := by
    change ω x • (a₁ * a₂) = (ω x • a₁) * (ω x • a₂)
    exact smul_mul' _ _ _

end Pullback

section Lifting

variable {A B X : Type*}
  [Group A] [MulGroupWithAction A] [Group B] [MulGroupWithAction B] [MulDistribMulAction B A]
  [Group X] [MulGroupWithAction X]

/-- A generalized crossed module `(A, X, φ)` (with `X` acting on `A` via `ω : X →* B`) is a
*lifting* of `(A, B, α)` over `ω` if `ω ∘ φ = α` and `(A, X, φ)` is a generalized crossed module
under `pullbackAction ω`. -/
structure IsLifting (bdy : A →* B) (ω : X →* B) (φ : A →* X) : Prop where
  /-- Lifting factorization `ω ∘ φ = bdy`. -/
  comp_eq : ω.comp φ = bdy
  /-- `(A, X, φ)` is a generalized crossed module under `pullbackAction ω`. -/
  isGenCrossed : @IsGeneralizedCrossedModule A X _ _ _ _ (pullbackAction ω) φ

/-- Lifting criterion for homomorphisms: given a generalized crossed module `(A, B, α)` and
group homomorphisms `φ : A →* X`, `ω : X →* B` with `ω ∘ φ = α`, `(A, X, φ)` is a lifting of
`(A, B, α)` over `ω` if and only if `φ (ω x • a) = {}^{x} (φ a)` for all `x ∈ X`, `a ∈ A`. -/
theorem isLifting_iff {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    {ω : X →* B} {φ : A →* X} (hcomp : ω.comp φ = bdy) :
    IsLifting bdy ω φ ↔
      ∀ (x : X) (a : A), φ (ω x • a) = MulGroupWithAction.selfAct x (φ a) := by
  constructor
  · intro h x a
    let _ : MulDistribMulAction X A := pullbackAction ω
    exact @IsGeneralizedCrossedModule.bdy_smul A X _ _ _ _ (pullbackAction ω) φ h.isGenCrossed x a
  · intro h
    let _ : MulDistribMulAction X A := pullbackAction ω
    refine ⟨hcomp, { bdy_smul := h, peiffer := fun a a₁ ↦ ?_ }⟩
    change ω (φ a) • a₁ = MulGroupWithAction.selfAct a a₁
    have hfa : ω (φ a) = bdy a := DFunLike.congr_fun hcomp a
    rw [hfa, IsGeneralizedCrossedModule.peiffer (bdy := bdy)]

omit [MulGroupWithAction B] in
/-- For any lifting `(A, X, φ)` of `(A, B, α)` over `ω : X →* B`, `ker φ ≤ ker α`. -/
theorem IsLifting.ker_le {bdy : A →* B} {ω : X →* B} {φ : A →* X}
    (h : IsLifting bdy ω φ) : φ.ker ≤ bdy.ker := by
  intro a ha
  rw [MonoidHom.mem_ker] at ha ⊢
  rw [← h.comp_eq, MonoidHom.comp_apply, ha, map_one]

/-- The canonical generalized crossed module morphism `⟨id_A, ω⟩ : (A, X, φ) → (A, B, α)`
associated to a lifting `(A, X, φ)` over `ω`. -/
@[expose]
def IsLifting.toGeneralizedCrossedModuleHom {bdy : A →* B} {ω : X →* B} {φ : A →* X}
    (h : IsLifting bdy ω φ) :
    @GeneralizedCrossedModuleHom A X A B _ _ _ _ (pullbackAction ω) _ _ _ _ _ φ bdy :=
  let _ : MulDistribMulAction X A := pullbackAction ω
  { homTop := MonoidHom.id A
    homBot := ω
    comm_bdy' := fun a ↦ (DFunLike.congr_fun h.comp_eq a).symm
    map_smul' := fun _ _ ↦ rfl }

/-- The canonical morphism `⟨id_A, ω⟩` of a lifting is a covering morphism. -/
theorem IsLifting.isCovering_toHom {bdy : A →* B} {ω : X →* B} {φ : A →* X}
    (h : IsLifting bdy ω φ) :
    @GeneralizedCrossedModuleHom.IsCovering A B A X _ _ _ _ _ _ _ _ _ (pullbackAction ω) bdy φ
      h.toGeneralizedCrossedModuleHom :=
  Function.bijective_id

omit [MulGroupWithAction B] in
/-- Any lifting of an aspherical generalized crossed module is aspherical. -/
theorem IsLifting.isAspherical {bdy : A →* B} {ω : X →* B} {φ : A →* X}
    (h : IsLifting bdy ω φ) (hasph : IsGeneralizedCrossedModule.IsAspherical bdy) :
    IsGeneralizedCrossedModule.IsAspherical φ := by
  rw [IsGeneralizedCrossedModule.isAspherical_iff] at hasph ⊢
  exact le_bot_iff.mp (h.ker_le.trans hasph.le)

omit [MulGroupWithAction B] in
/-- For any lifting `(A, X, φ)` of `(A, B, α)` over `ω : X →* B`, the image `φ.range` is
invariant under the self-action of `X`. -/
theorem IsLifting.isSelfActInvariant_range {bdy : A →* B} {ω : X →* B} {φ : A →* X}
    (h : IsLifting bdy ω φ) : MulGroupWithAction.IsSelfActInvariant φ.range :=
  let _ : MulDistribMulAction X A := pullbackAction ω
  have _ : IsGeneralizedCrossedModule φ := h.isGenCrossed
  IsGeneralizedCrossedModule.isSelfActInvariant_range

/-- Transporting a lifting along `Gr•`-isomorphisms `f : X ≃_Gr• X'` and `g : B ≃_Gr• B'` yields
a lifting `(A, X', f ∘ φ)` of `(A, B', g ∘ α)` over `g ∘ ω ∘ f⁻¹`. -/
theorem IsLifting.transportCod {X' B' : Type*}
    [Group X'] [MulGroupWithAction X'] [Group B'] [MulGroupWithAction B']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    {ω : X →* B} {φ : A →* X} (h : IsLifting bdy ω φ)
    (f : MulGroupWithActionEquiv X X') (g : MulGroupWithActionEquiv B B') :
    let _ : MulDistribMulAction B' A := IsGeneralizedCrossedModule.transportCodAction g
    IsLifting
      (g.toMulEquiv.toMonoidHom.comp bdy)
      ((g.toMulEquiv.toMonoidHom.comp ω).comp f.symm.toMulEquiv.toMonoidHom)
      (f.toMulEquiv.toMonoidHom.comp φ) := by
  let _ : MulDistribMulAction B' A := IsGeneralizedCrossedModule.transportCodAction g
  have hcomp :
      ((g.toMulEquiv.toMonoidHom.comp ω).comp f.symm.toMulEquiv.toMonoidHom).comp
        (f.toMulEquiv.toMonoidHom.comp φ) = g.toMulEquiv.toMonoidHom.comp bdy := by
    ext a
    change g (ω (f.symm (f (φ a)))) = g (bdy a)
    rw [f.symm_apply_apply, ← h.comp_eq, MonoidHom.comp_apply]
  have _ : IsGeneralizedCrossedModule (g.toMulEquiv.toMonoidHom.comp bdy) :=
    IsGeneralizedCrossedModule.transportCod g
  rw [isLifting_iff hcomp]
  intro x' a
  change f (φ (g.symm (g (ω (f.symm x'))) • a)) = MulGroupWithAction.selfAct x' (f (φ a))
  rw [g.symm_apply_apply]
  have hbdy := @IsGeneralizedCrossedModule.bdy_smul A X _ _ _ _ (pullbackAction ω) φ
    h.isGenCrossed (f.symm x') a
  change φ (ω (f.symm x') • a) = MulGroupWithAction.selfAct (f.symm x') (φ a) at hbdy
  rw [hbdy, f.map_selfAct, f.apply_symm_apply]

omit [MulGroupWithAction B] in
/-- Transitivity of liftings: if `(A, X, φ)` lifts `(A, B, α)` over `ω` and `(A, X', φ')` lifts
`(A, X, φ)` over `ω'`, then `(A, X', φ')` lifts `(A, B, α)` over `ω ∘ ω'`. -/
theorem IsLifting.comp {X' : Type*} [Group X'] [MulGroupWithAction X']
    {bdy : A →* B} {ω : X →* B} {φ : A →* X} {ω' : X' →* X} {φ' : A →* X'}
    (h : IsLifting bdy ω φ)
    (h' : @IsLifting A X X' _ _ _ (pullbackAction ω) _ _ φ ω' φ') :
    IsLifting bdy (ω.comp ω') φ' := by
  have hcomp' : ω'.comp φ' = φ :=
    @IsLifting.comp_eq A X X' _ _ _ (pullbackAction ω) _ _ φ ω' φ' h'
  have hgen' :=
    @IsLifting.isGenCrossed A X X' _ _ _ (pullbackAction ω) _ _ φ ω' φ' h'
  refine ⟨by rw [MonoidHom.comp_assoc, hcomp', h.comp_eq], ?_⟩
  exact
    @IsGeneralizedCrossedModule.mk A X' _ _ _ _ (pullbackAction (ω.comp ω')) φ'
      (fun x' a ↦ @IsGeneralizedCrossedModule.bdy_smul A X' _ _ _ _
        (@pullbackAction A X X' _ _ (pullbackAction ω) _ ω') φ' hgen' x' a)
      (fun a a₁ ↦ @IsGeneralizedCrossedModule.peiffer A X' _ _ _ _
        (@pullbackAction A X X' _ _ (pullbackAction ω) _ ω') φ' hgen' a a₁)

omit [MulGroupWithAction B] in
/-- If `f : X →* X'` satisfies `ω' ∘ f = ω` for liftings `(A, X, φ)` and `(A, X', φ')` of
`(A, B, α)` and `ω'` is injective, then `(A, X, φ)` is a lifting of `(A, X', φ')` over `f`. -/
theorem IsLifting.of_comp_injective {X' : Type*} [Group X'] [MulGroupWithAction X']
    {bdy : A →* B} {ω : X →* B} {φ : A →* X} {ω' : X' →* B} {φ' : A →* X'}
    (h : IsLifting bdy ω φ) (h' : IsLifting bdy ω' φ')
    (f : X →* X') (hf : ω'.comp f = ω) (hinj : Function.Injective ω') :
    @IsLifting A X' X _ _ _ (pullbackAction ω') _ _ φ' f φ := by
  have hcomp : f.comp φ = φ' := by
    ext a
    apply hinj
    have h1 : ω' (f (φ a)) = ω (φ a) := DFunLike.congr_fun hf (φ a)
    have h2 : ω (φ a) = bdy a := DFunLike.congr_fun h.comp_eq a
    have h3 : ω' (φ' a) = bdy a := DFunLike.congr_fun h'.comp_eq a
    exact h1.trans (h2.trans h3.symm)
  subst hf
  exact
    @IsLifting.mk A X' X _ _ _ (pullbackAction ω') _ _ φ' f φ hcomp
      (@IsGeneralizedCrossedModule.mk A X _ _ _ _
        (@pullbackAction A X' X _ _ (pullbackAction ω') _ f) φ
        (fun x a ↦ @IsGeneralizedCrossedModule.bdy_smul A X _ _ _ _
          (pullbackAction (ω'.comp f)) φ h.isGenCrossed x a)
        (fun a a₁ ↦ @IsGeneralizedCrossedModule.peiffer A X _ _ _ _
          (pullbackAction (ω'.comp f)) φ h.isGenCrossed a a₁))

/-- Composing a morphism `⟨f, g⟩ : (Ã, B̃, α̃) → (A, B, α)` with a lifting `(Ã, X̃, φ̃)` over
`ω̃ : X̃ →* B̃` yields a morphism `⟨f, g ∘ ω̃⟩ : (Ã, X̃, φ̃) → (A, B, α)`. -/
@[expose]
def IsLifting.compHom {A' B' X' : Type*}
    [Group A'] [MulGroupWithAction A'] [Group B'] [MulGroupWithAction B']
    [MulDistribMulAction B' A']
    [Group X'] [MulGroupWithAction X'] {bdy : A →* B} {bdy' : A' →* B'}
    {ω' : X' →* B'} {φ' : A' →* X'}
    (m : GeneralizedCrossedModuleHom bdy' bdy) (h : IsLifting bdy' ω' φ') :
    @GeneralizedCrossedModuleHom A' X' A B _ _ _ _ (pullbackAction ω') _ _ _ _ _ φ' bdy :=
  let _ : MulDistribMulAction X' A' := pullbackAction ω'
  m.comp h.toGeneralizedCrossedModuleHom

/-- Lifting criterion for morphisms into a lifting `(A, X, φ)` over `ω : X →* B`. Given a simply
connected generalized crossed module `(Ã, B̃, α̃)` and a morphism
`⟨f, g⟩ : (Ã, B̃, α̃) → (A, B, α)`, there exists a morphism `⟨f, g̃⟩ : (Ã, B̃, α̃) → (A, X, φ)`
with `ω ∘ g̃ = g` if and only if `f (ker α̃) ≤ ker φ`. -/
theorem IsLifting.exists_lift_hom_iff {A' B' : Type*}
    [Group A'] [MulGroupWithAction A'] [Group B'] [MulGroupWithAction B']
    [MulDistribMulAction B' A']
    {bdy' : A' →* B'} [IsGeneralizedCrossedModule bdy']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    (hsurj : IsGeneralizedCrossedModule.IsSimplyConnected bdy')
    (m : GeneralizedCrossedModuleHom bdy' bdy)
    {ω : X →* B} {φ : A →* X} (h : IsLifting bdy ω φ) :
    (let _ : MulDistribMulAction X A := pullbackAction ω
     ∃ m' : GeneralizedCrossedModuleHom bdy' φ,
        m'.homTop = m.homTop ∧ ω.comp m'.homBot = m.homBot) ↔
      Subgroup.map m.homTop bdy'.ker ≤ φ.ker := by
  let _ : MulDistribMulAction X A := pullbackAction ω
  have _ : IsGeneralizedCrossedModule φ := h.isGenCrossed
  have hiff := GeneralizedCrossedModuleHom.IsCovering.exists_lift_iff
    hsurj m h.isCovering_toHom
  have hmap : Subgroup.map h.toGeneralizedCrossedModuleHom.homTop φ.ker = φ.ker :=
    Subgroup.map_id φ.ker
  rw [hmap] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨m', hm'top, hm'bot⟩
    refine ⟨m', ?_⟩
    ext x
    · exact DFunLike.congr_fun hm'top x
    · exact DFunLike.congr_fun hm'bot x
  · rintro ⟨m', hm'⟩
    exact ⟨m', congrArg GeneralizedCrossedModuleHom.homTop hm',
      congrArg GeneralizedCrossedModuleHom.homBot hm'⟩

/-- Given two liftings `(A, X, φ)` and `(A, X̃, φ̃)` of `(A, B, α)` over `ω` and `ω̃` with
`(A, X̃, φ̃)` simply connected, `ker φ̃ ≤ ker φ` if and only if there exists a morphism of liftings
`g̃ : X̃ →* X` (with `ω ∘ g̃ = ω̃`) making `(A, X̃, φ̃)` a lifting of `(A, X, φ)`. -/
theorem IsLifting.exists_lifting_over_iff {X' : Type*} [Group X'] [MulGroupWithAction X']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    {ω : X →* B} {φ : A →* X} (h : IsLifting bdy ω φ)
    {ω' : X' →* B} {φ' : A →* X'} (h' : IsLifting bdy ω' φ')
    (hsurj' : IsGeneralizedCrossedModule.IsSimplyConnected φ') :
    φ'.ker ≤ φ.ker ↔
      ∃ g : X' →* X, ω.comp g = ω' ∧
        @IsLifting A X X' _ _ _ (pullbackAction ω) _ _ φ g φ' := by
  let _ : MulDistribMulAction X A := pullbackAction ω
  let _ : MulDistribMulAction X' A := pullbackAction ω'
  have _ : IsGeneralizedCrossedModule φ := h.isGenCrossed
  have _ : IsGeneralizedCrossedModule φ' := h'.isGenCrossed
  have hiff := IsLifting.exists_lift_hom_iff hsurj' h'.toGeneralizedCrossedModuleHom h
  have hmap : Subgroup.map h'.toGeneralizedCrossedModuleHom.homTop φ'.ker = φ'.ker :=
    Subgroup.map_id φ'.ker
  rw [hmap] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨m', hm'top, hm'bot⟩
    refine ⟨m'.homBot, hm'bot, ?_⟩
    have hcomp : m'.homBot.comp φ' = φ := by
      ext a
      change m'.homBot (φ' a) = φ a
      rw [← m'.comm_bdy, hm'top]
      rfl
    refine ⟨hcomp, ?_⟩
    have hgen := h'.isGenCrossed
    exact
      @IsGeneralizedCrossedModule.mk A X' _ _ _ _
        (@pullbackAction A X X' _ _ (pullbackAction ω) _ m'.homBot) φ'
        (fun x' a ↦ by
          change φ' (ω (m'.homBot x') • a) = MulGroupWithAction.selfAct x' (φ' a)
          have hxe : ω (m'.homBot x') = ω' x' := DFunLike.congr_fun hm'bot x'
          rw [hxe]
          exact @IsGeneralizedCrossedModule.bdy_smul A X' _ _ _ _
            (pullbackAction ω') φ' hgen x' a)
        (fun a a₁ ↦ by
          change ω (m'.homBot (φ' a)) • a₁ = MulGroupWithAction.selfAct a a₁
          have hxe : ω (m'.homBot (φ' a)) = ω' (φ' a) := DFunLike.congr_fun hm'bot (φ' a)
          rw [hxe]
          exact @IsGeneralizedCrossedModule.peiffer A X' _ _ _ _
            (pullbackAction ω') φ' hgen a a₁)
  · rintro ⟨g, hg, hlift⟩
    refine ⟨⟨MonoidHom.id A, g, fun a ↦ (DFunLike.congr_fun hlift.comp_eq a).symm,
      fun x' a ↦ ?_⟩, rfl, hg⟩
    change ω' x' • a = ω (g x') • a
    rw [← MonoidHom.comp_apply, hg]

/-- Given two liftings `(A, X, φ)` and `(A, X̃, φ̃)` of `(A, B, α)` over `ω` and `ω̃` with
`(A, X̃, φ̃)` simply connected, `ker φ̃ ≤ ker φ` if and only if `(A, X̃, φ̃)` is a lifting of
`(A, X, φ)` over some group homomorphism `g : X̃ →* X`. -/
theorem IsLifting.exists_lifting_iff {X' : Type*} [Group X'] [MulGroupWithAction X']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    {ω : X →* B} {φ : A →* X} (h : IsLifting bdy ω φ)
    {ω' : X' →* B} {φ' : A →* X'} (h' : IsLifting bdy ω' φ')
    (hsurj' : IsGeneralizedCrossedModule.IsSimplyConnected φ') :
    φ'.ker ≤ φ.ker ↔
      ∃ g : X' →* X, @IsLifting A X X' _ _ _ (pullbackAction ω) _ _ φ g φ' := by
  constructor
  · intro hker
    obtain ⟨g, _, hlift⟩ := (h.exists_lifting_over_iff h' hsurj').mp hker
    exact ⟨g, hlift⟩
  · rintro ⟨g, hlift⟩
    exact @IsLifting.ker_le A X X' _ _ _ (pullbackAction ω) _ _ φ g φ' hlift

/-- Given two simply connected liftings `(A, X, φ)` and `(A, X̃, φ̃)` of `(A, B, α)` over `ω` and
`ω̃`, `ker φ̃ = ker φ` if and only if there is an isomorphism of liftings over `(A, B, α)` (a
`GeneralizedCrossedModuleEquiv` with top `id_A` and base `e : X ≃* X̃` satisfying `ω̃ ∘ e = ω`). -/
theorem IsLifting.exists_equiv_over_iff {X' : Type*} [Group X'] [MulGroupWithAction X']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    {ω : X →* B} {φ : A →* X} (h : IsLifting bdy ω φ)
    {ω' : X' →* B} {φ' : A →* X'} (h' : IsLifting bdy ω' φ')
    (hsurj : IsGeneralizedCrossedModule.IsSimplyConnected φ)
    (hsurj' : IsGeneralizedCrossedModule.IsSimplyConnected φ') :
    φ'.ker = φ.ker ↔
      let _ : MulDistribMulAction X A := pullbackAction ω
      let _ : MulDistribMulAction X' A := pullbackAction ω'
      ∃ e : GeneralizedCrossedModuleEquiv φ φ',
        e.equivTop = MulEquiv.refl A ∧ ω'.comp e.equivBot.toMonoidHom = ω := by
  let _ : MulDistribMulAction X A := pullbackAction ω
  let _ : MulDistribMulAction X' A := pullbackAction ω'
  have _ : IsGeneralizedCrossedModule φ := h.isGenCrossed
  have _ : IsGeneralizedCrossedModule φ' := h'.isGenCrossed
  constructor
  · intro hEq
    obtain ⟨g, hg, hlift⟩ := (h'.exists_lifting_over_iff h hsurj).mp hEq.symm.le
    obtain ⟨g', _, hlift'⟩ := (h.exists_lifting_over_iff h' hsurj').mp hEq.le
    have hgg' : ∀ x : X, g' (g x) = x := fun x ↦ by
      rcases hsurj x with ⟨a, rfl⟩
      have h1 : g (φ a) = φ' a := DFunLike.congr_fun hlift.comp_eq a
      have h2 : g' (φ' a) = φ a := DFunLike.congr_fun hlift'.comp_eq a
      rw [h1, h2]
    have hg'g : ∀ x' : X', g (g' x') = x' := fun x' ↦ by
      rcases hsurj' x' with ⟨a, rfl⟩
      have h1 : g' (φ' a) = φ a := DFunLike.congr_fun hlift'.comp_eq a
      have h2 : g (φ a) = φ' a := DFunLike.congr_fun hlift.comp_eq a
      rw [h1, h2]
    let eBot : X ≃* X' := ⟨⟨g, g', hgg', hg'g⟩, g.map_mul⟩
    refine ⟨⟨MulEquiv.refl A, eBot, fun a ↦ (DFunLike.congr_fun hlift.comp_eq a).symm,
      fun x a ↦ ?_⟩, rfl, hg⟩
    change ω x • a = ω' (g x) • a
    rw [← MonoidHom.comp_apply, hg]
  · rintro ⟨e, heTop, _⟩
    ext a
    constructor
    · intro ha
      rw [MonoidHom.mem_ker] at ha ⊢
      apply e.equivBot.injective
      rw [map_one, ← ha]
      have hc := e.comm_bdy a
      rw [heTop] at hc
      exact hc.symm
    · intro ha
      rw [MonoidHom.mem_ker] at ha ⊢
      have hc := e.comm_bdy a
      rw [heTop] at hc
      change φ' a = e.equivBot (φ a) at hc
      rw [hc, ha, map_one]

section QuotientLiftings
open scoped MulGroupWithAction.IsIdeal

/-- For any generalized crossed module `(A, B, α)` and any ideal `N` of `A` with `N ≤ ker α`,
`(A, A ⧸ N, mk' N)` is a lifting of `(A, B, α)` over the induced homomorphism `ω : A ⧸ N →* B`. -/
theorem IsLifting.quotientByIdeal {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    (N : Subgroup A) [MulGroupWithAction.IsIdeal N] (hN : N ≤ bdy.ker) :
    IsLifting bdy
      (QuotientGroup.lift N bdy fun _ ha ↦ MonoidHom.mem_ker.mp (hN ha))
      (QuotientGroup.mk' N) := by
  have hcomp :
      (QuotientGroup.lift N bdy fun _ ha ↦ MonoidHom.mem_ker.mp (hN ha)).comp
        (QuotientGroup.mk' N) = bdy := by
    ext a; rfl
  rw [isLifting_iff hcomp]
  refine Quotient.ind fun a ↦ fun a₁ ↦ ?_
  change QuotientGroup.mk (bdy a • a₁) =
    MulGroupWithAction.selfAct (QuotientGroup.mk a : A ⧸ N) (QuotientGroup.mk a₁ : A ⧸ N)
  rw [IsGeneralizedCrossedModule.peiffer (bdy := bdy),
    MulGroupWithAction.IsIdeal.quotient_selfAct_mk]

/-- For any generalized crossed module `(A, B, α)` and any ideal `N` of `A` with `N ≤ ker α`,
`(A, A ⧸ N, mk' N)` is a lifting of `(A, B, α)` over the induced homomorphism `ω : A ⧸ N →* B`,
and `ker (mk' N) = N`. -/
theorem IsLifting.quotientByIdeal_and_ker {bdy : A →* B} [IsGeneralizedCrossedModule bdy]
    (N : Subgroup A) [MulGroupWithAction.IsIdeal N] (hN : N ≤ bdy.ker) :
    IsLifting bdy
      (QuotientGroup.lift N bdy fun _ ha ↦ MonoidHom.mem_ker.mp (hN ha))
      (QuotientGroup.mk' N) ∧
      (QuotientGroup.mk' N).ker = N :=
  ⟨IsLifting.quotientByIdeal N hN, QuotientGroup.ker_mk' N⟩

end QuotientLiftings

/-- The canonical image factorization `(A, im α, rangeRestrict α)` is a lifting of `(A, B, α)`
over the subgroup inclusion `im α ↪ B`. -/
theorem IsLifting.rangeRestrict {bdy : A →* B} [IsGeneralizedCrossedModule bdy] :
    IsLifting bdy bdy.range.subtype bdy.rangeRestrict := by
  have hcomp : bdy.range.subtype.comp bdy.rangeRestrict = bdy := by
    ext a; rfl
  rw [isLifting_iff hcomp]
  intro x a
  apply Subtype.ext
  exact IsGeneralizedCrossedModule.bdy_smul x.1 a

/-- Natural lifting `(A, A ⧸ ker α, mk' (ker α))` of a generalized crossed module `(A, B, α)`. -/
theorem IsLifting.naturalLifting {bdy : A →* B} [IsGeneralizedCrossedModule bdy] :
    IsLifting bdy
      (QuotientGroup.lift bdy.ker bdy fun _ ha ↦ MonoidHom.mem_ker.mp ha)
      (QuotientGroup.mk' bdy.ker) :=
  IsLifting.quotientByIdeal bdy.ker le_rfl

/-- If `f : B ≃_Gr• B'` is a `Gr•`-isomorphism, then `(A, B, α)` is a lifting of
`(A, B', f ∘ α)` over `f`. -/
theorem IsLifting.ofTransportCod {B' : Type*} [Group B'] [MulGroupWithAction B']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy] (f : MulGroupWithActionEquiv B B') :
    let _ : MulDistribMulAction B' A := IsGeneralizedCrossedModule.transportCodAction f
    IsLifting (f.toMulEquiv.toMonoidHom.comp bdy) f.toMulEquiv.toMonoidHom bdy := by
  let _ : MulDistribMulAction B' A := IsGeneralizedCrossedModule.transportCodAction f
  have _ : IsGeneralizedCrossedModule (f.toMulEquiv.toMonoidHom.comp bdy) :=
    IsGeneralizedCrossedModule.transportCod f
  rw [isLifting_iff rfl]
  intro b a
  change bdy (f.symm (f b) • a) = MulGroupWithAction.selfAct b (bdy a)
  rw [f.symm_apply_apply, IsGeneralizedCrossedModule.bdy_smul]

/-- If `g : A' ≃_Gr• A` is a `Gr•`-isomorphism, then `(A', A, g)` is a lifting of
`(A', B, α ∘ g)` over `α`. -/
theorem IsLifting.ofTransportDom {A' : Type*} [Group A'] [MulGroupWithAction A']
    {bdy : A →* B} [IsGeneralizedCrossedModule bdy] (g : MulGroupWithActionEquiv A' A) :
    let _ : MulDistribMulAction B A' := IsGeneralizedCrossedModule.transportDomAction g
    IsLifting (bdy.comp g.toMulEquiv.toMonoidHom) bdy g.toMulEquiv.toMonoidHom := by
  let _ : MulDistribMulAction B A' := IsGeneralizedCrossedModule.transportDomAction g
  have _ : IsGeneralizedCrossedModule (bdy.comp g.toMulEquiv.toMonoidHom) :=
    IsGeneralizedCrossedModule.transportDom g
  rw [isLifting_iff rfl]
  intro a a'
  change g (g.symm (bdy a • g a')) = MulGroupWithAction.selfAct a (g a')
  rw [g.apply_symm_apply, IsGeneralizedCrossedModule.peiffer (bdy := bdy)]

end Lifting

section SubtypeLifting

variable {G X : Type*} [Group G] [MulGroupWithAction G] [Group X] [MulGroupWithAction X]

/-- Any lifting `(H, X, φ)` of the inclusion generalized crossed module `(H, G, i)` of a
self-action-invariant subgroup `H ≤ G` is aspherical, and its image `φ.range` is invariant under
the self-action of `X`. -/
theorem IsLifting.isAspherical_subtype (H : Subgroup G)
    [MulGroupWithAction.IsSelfActInvariant H]
    {ω : X →* G} {φ : H →* X}
    (h : @IsLifting H G X _ _ _
      (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction H) _ _ H.subtype ω φ) :
    IsGeneralizedCrossedModule.IsAspherical φ ∧ MulGroupWithAction.IsSelfActInvariant φ.range := by
  let _ : MulDistribMulAction G H :=
    MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction H
  have hasph := h.isAspherical (MulGroupWithAction.IsSelfActInvariant.isAspherical_subtype H)
  have hinv : MulGroupWithAction.IsSelfActInvariant φ.range := h.isSelfActInvariant_range
  exact ⟨hasph, hinv⟩

end SubtypeLifting

end GeneralizedCrossedModule

/-! ### 3. Categories $\mathsf{Cov}_{\mathsf{GXMod}}(M)$ and $\mathsf{LGXM}/M$ and Equivalence -/

namespace CategoryTheory.GeneralizedCrossedModuleCat

open _root_.CategoryTheory

universe u

section CategoriesAndEquivalence

variable (M : GeneralizedCrossedModuleCat.{u})

/-- An object of the category of coverings $\mathsf{Cov}_{\mathsf{GXMod}}(M)$: a generalized
crossed module `dom` together with a covering morphism `hom : dom ⟶ M`. -/
structure CoveringObj where
  /-- The covering generalized crossed module. -/
  dom : GeneralizedCrossedModuleCat.{u}
  /-- The covering morphism `dom ⟶ M`. -/
  hom : dom ⟶ M
  /-- Proof that `hom` is a covering morphism (its top homomorphism is bijective). -/
  isCovering : GeneralizedCrossedModuleHom.IsCovering hom.hom

/-- A morphism in $\mathsf{Cov}_{\mathsf{GXMod}}(M)$ from `C₁` to `C₂`: a morphism
`hom : C₁.dom ⟶ C₂.dom` in `GeneralizedCrossedModuleCat` commuting over `M`. -/
@[ext]
structure CoveringHom (C₁ C₂ : CoveringObj M) where
  /-- The underlying morphism `C₁.dom ⟶ C₂.dom`. -/
  hom : C₁.dom ⟶ C₂.dom
  /-- Triangle commutativity `hom ≫ C₂.hom = C₁.hom`. -/
  w : hom ≫ C₂.hom = C₁.hom

/-- Category structure on `CoveringObj M`. -/
instance instCategoryCoveringObj : Category (CoveringObj M) where
  Hom := CoveringHom M
  id C := ⟨𝟙 C.dom, Category.id_comp C.hom⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := CoveringHom.ext (Category.id_comp _)
  comp_id _ := CoveringHom.ext (Category.comp_id _)
  assoc _ _ _ := CoveringHom.ext (Category.assoc _ _ _)

/-- An object of the category of liftings $\mathsf{LGXM}/M$: a group with action `base`, a group
homomorphism `proj : base →* M.bot`, and a lifting boundary `liftBdy : M.top →* base` making
`(M.top, base, liftBdy)` a lifting of `M` over `proj`. -/
structure LiftingObj where
  /-- The lifting base group with action `X`. -/
  base : MulGroupWithActionCat.{u}
  /-- The group homomorphism `ω : X →* B`. -/
  proj : base →* M.bot
  /-- The lifted boundary homomorphism `φ : A →* X`. -/
  liftBdy : M.top →* base
  /-- Proof that `(A, X, φ)` is a lifting of `(A, B, α)` over `ω`. -/
  isLifting : GeneralizedCrossedModule.IsLifting M.bdy proj liftBdy

/-- A morphism in $\mathsf{LGXM}/M$ from `L₁` to `L₂`: a group homomorphism `hom : L₁.base →*
L₂.base` satisfying `L₂.proj ∘ hom = L₁.proj` and `hom ∘ L₁.liftBdy = L₂.liftBdy`. -/
@[ext]
structure LiftingHom (L₁ L₂ : LiftingObj M) where
  /-- The underlying group homomorphism `f : X₁ →* X₂`. -/
  hom : L₁.base →* L₂.base
  /-- Commutativity over `M.bot`: `L₂.proj ∘ hom = L₁.proj`. -/
  comm_proj : L₂.proj.comp hom = L₁.proj
  /-- Commutativity with the lifted boundaries: `hom ∘ L₁.liftBdy = L₂.liftBdy`. -/
  comm_liftBdy : hom.comp L₁.liftBdy = L₂.liftBdy

/-- Category structure on `LiftingObj M`. -/
instance instCategoryLiftingObj : Category (LiftingObj M) where
  Hom := LiftingHom M
  id L := ⟨MonoidHom.id L.base, MonoidHom.comp_id L.proj, MonoidHom.id_comp L.liftBdy⟩
  comp f g :=
    ⟨g.hom.comp f.hom,
      by rw [← MonoidHom.comp_assoc, g.comm_proj, f.comm_proj],
      by rw [MonoidHom.comp_assoc, f.comm_liftBdy, g.comm_liftBdy]⟩
  id_comp _ := LiftingHom.ext (MonoidHom.comp_id _)
  comp_id _ := LiftingHom.ext (MonoidHom.id_comp _)
  assoc _ _ _ := LiftingHom.ext (MonoidHom.comp_assoc _ _ _)

/-- Helper constructing the `GeneralizedCrossedModuleCat` object associated to a lifting `L`. -/
abbrev LiftingObj.toGxmod (L : LiftingObj M) : GeneralizedCrossedModuleCat.{u} where
  top := M.top
  bot := L.base
  act := GeneralizedCrossedModule.pullbackAction L.proj
  bdy := L.liftBdy
  isGenCrossed := L.isLifting.isGenCrossed

/-- Morphism of generalized crossed modules `L₁.toGxmod M ⟶ L₂.toGxmod M` induced by a lifting
morphism `f : L₁ ⟶ L₂`. -/
@[expose]
def LiftingHom.toGxmodHom {L₁ L₂ : LiftingObj M} (f : L₁ ⟶ L₂) :
    L₁.toGxmod M ⟶ L₂.toGxmod M :=
  ofHom
    (@GeneralizedCrossedModuleHom.mk M.top L₁.base M.top L₂.base
      _ _ _ _ (GeneralizedCrossedModule.pullbackAction L₁.proj)
      _ _ _ _ (GeneralizedCrossedModule.pullbackAction L₂.proj)
      L₁.liftBdy L₂.liftBdy
      (MonoidHom.id M.top)
      f.hom
      (fun a ↦ (DFunLike.congr_fun f.comm_liftBdy a).symm)
      (fun x a ↦ by
        have h : L₂.proj (f.hom x) = L₁.proj x := DFunLike.congr_fun f.comm_proj x
        exact congrArg (fun b : M.bot ↦ b • a) h.symm))

/-- The functor $\Phi : \mathsf{LGXM}/M \to \mathsf{Cov}_{\mathsf{GXMod}}(M)$ sending a lifting
`(A, X, φ)` over `ω` to the covering morphism `⟨1_A, ω⟩ : (A, X, φ) → (A, B, α)`. -/
@[expose]
def liftingToCoveringFunctor : LiftingObj M ⥤ CoveringObj M where
  obj L :=
    { dom := L.toGxmod M
      hom := ofHom L.isLifting.toGeneralizedCrossedModuleHom
      isCovering := L.isLifting.isCovering_toHom }
  map {L₁ L₂} f :=
    { hom := LiftingHom.toGxmodHom M f
      w := by
        apply hom_ext
        · ext a; rfl
        · exact f.comm_proj }
  map_id L := by
    apply CoveringHom.ext
    apply hom_ext
    · ext a; rfl
    · ext x; rfl
  map_comp f g := by
    apply CoveringHom.ext
    apply hom_ext
    · ext a; rfl
    · ext x; rfl

/-- The functor $\Psi : \mathsf{Cov}_{\mathsf{GXMod}}(M) \to \mathsf{LGXM}/M$ sending a covering
`⟨f, g⟩ : (Ã, B̃, α̃) → (A, B, α)` to the lifting `(A, B̃, α̃ ∘ f⁻¹)` over `g`. -/
@[expose]
noncomputable def coveringToLiftingFunctor : CoveringObj M ⥤ LiftingObj M where
  obj C :=
    { base := C.dom.bot
      proj := C.hom.hom.homBot
      liftBdy := C.dom.bdy.comp C.isCovering.topMulEquiv.symm.toMonoidHom
      isLifting := by
        have hcomp :
            C.hom.hom.homBot.comp (C.dom.bdy.comp C.isCovering.topMulEquiv.symm.toMonoidHom) =
              M.bdy := by
          ext a
          change C.hom.hom.homBot (C.dom.bdy (C.isCovering.topMulEquiv.symm a)) = M.bdy a
          rw [← C.hom.hom.comm_bdy]
          exact congrArg M.bdy (C.isCovering.topMulEquiv.apply_symm_apply a)
        rw [GeneralizedCrossedModule.isLifting_iff hcomp]
        intro b' a
        change C.dom.bdy (C.isCovering.topMulEquiv.symm (C.hom.hom.homBot b' • a)) =
          MulGroupWithAction.selfAct b' (C.dom.bdy (C.isCovering.topMulEquiv.symm a))
        rw [← IsGeneralizedCrossedModule.bdy_smul]
        congr 1
        apply C.isCovering.topMulEquiv.injective
        rw [C.isCovering.topMulEquiv.apply_symm_apply]
        change C.hom.hom.homBot b' • a =
          C.hom.hom.homTop (b' • C.isCovering.topMulEquiv.symm a)
        rw [C.hom.hom.homTop_smul]
        exact congrArg (C.hom.hom.homBot b' • ·)
          (C.isCovering.topMulEquiv.apply_symm_apply a).symm }
  map {C₁ C₂} u :=
    { hom := u.hom.hom.homBot
      comm_proj := congrArg (fun m : C₁.dom ⟶ M ↦ m.hom.homBot) u.w
      comm_liftBdy := by
        ext a
        change u.hom.hom.homBot (C₁.dom.bdy (C₁.isCovering.topMulEquiv.symm a)) =
          C₂.dom.bdy (C₂.isCovering.topMulEquiv.symm a)
        rw [← u.hom.hom.comm_bdy]
        congr 1
        apply C₂.isCovering.topMulEquiv.injective
        rw [C₂.isCovering.topMulEquiv.apply_symm_apply]
        have htop := DFunLike.congr_fun
          (congrArg (fun m : C₁.dom ⟶ M ↦ m.hom.homTop) u.w)
          (C₁.isCovering.topMulEquiv.symm a)
        exact htop.trans (C₁.isCovering.topMulEquiv.apply_symm_apply a) }
  map_id C := by
    apply LiftingHom.ext
    ext b; rfl
  map_comp u v := by
    apply LiftingHom.ext
    ext b; rfl

private lemma id_topMulEquiv_symm_eq (a : M.top) :
    (MulEquiv.ofBijective (MonoidHom.id M.top) Function.bijective_id).symm a = a :=
  (MulEquiv.ofBijective (MonoidHom.id M.top) Function.bijective_id).injective
    ((MulEquiv.ofBijective (MonoidHom.id M.top) Function.bijective_id).apply_symm_apply a)

/-- Component morphism `L ⟶ (Φ ⋙ Ψ).obj L` of the unit isomorphism. -/
@[expose]
noncomputable def liftingCoveringUnitHom (L : LiftingObj M) :
    L ⟶ (coveringToLiftingFunctor M).obj ((liftingToCoveringFunctor M).obj L) where
  hom := MonoidHom.id L.base
  comm_proj := MonoidHom.comp_id L.proj
  comm_liftBdy := by
    ext a
    change L.liftBdy a =
      L.liftBdy ((MulEquiv.ofBijective (MonoidHom.id M.top) Function.bijective_id).symm a)
    rw [id_topMulEquiv_symm_eq]

/-- Inverse component `(Φ ⋙ Ψ).obj L ⟶ L` of the unit isomorphism. -/
@[expose]
noncomputable def liftingCoveringUnitInv (L : LiftingObj M) :
    (coveringToLiftingFunctor M).obj ((liftingToCoveringFunctor M).obj L) ⟶ L where
  hom := MonoidHom.id L.base
  comm_proj := MonoidHom.comp_id L.proj
  comm_liftBdy := by
    ext a
    change L.liftBdy ((MulEquiv.ofBijective (MonoidHom.id M.top) Function.bijective_id).symm a) =
      L.liftBdy a
    rw [id_topMulEquiv_symm_eq]

/-- Natural isomorphism
`𝟭 (LiftingObj M) ≅ liftingToCoveringFunctor M ⋙ coveringToLiftingFunctor M`. -/
@[expose]
noncomputable def liftingCoveringUnitIso :
    𝟭 (LiftingObj M) ≅ liftingToCoveringFunctor M ⋙ coveringToLiftingFunctor M :=
  NatIso.ofComponents
    (fun L ↦
      { hom := liftingCoveringUnitHom M L
        inv := liftingCoveringUnitInv M L
        hom_inv_id := by apply LiftingHom.ext; ext x; rfl
        inv_hom_id := by apply LiftingHom.ext; ext x; rfl })
    (fun _ ↦ by apply LiftingHom.ext; ext x; rfl)

/-- Component morphism `(Ψ ⋙ Φ).obj C ⟶ C` of the counit isomorphism. -/
@[expose]
noncomputable def coveringLiftingCounitHom (C : CoveringObj M) :
    (liftingToCoveringFunctor M).obj ((coveringToLiftingFunctor M).obj C) ⟶ C where
  hom := ofHom
    (@GeneralizedCrossedModuleHom.mk M.top C.dom.bot C.dom.top C.dom.bot
      _ _ _ _ (GeneralizedCrossedModule.pullbackAction C.hom.hom.homBot)
      _ _ _ _ C.dom.act
      (C.dom.bdy.comp C.isCovering.topMulEquiv.symm.toMonoidHom) C.dom.bdy
      C.isCovering.topMulEquiv.symm.toMonoidHom
      (MonoidHom.id C.dom.bot)
      (fun _ ↦ rfl)
      (fun b' a ↦ by
        apply C.isCovering.topMulEquiv.injective
        change C.isCovering.topMulEquiv
            (C.isCovering.topMulEquiv.symm (C.hom.hom.homBot b' • a)) =
          C.isCovering.topMulEquiv (b' • C.isCovering.topMulEquiv.symm a)
        rw [C.isCovering.topMulEquiv.apply_symm_apply]
        change C.hom.hom.homBot b' • a =
          C.hom.hom.homTop (b' • C.isCovering.topMulEquiv.symm a)
        rw [C.hom.hom.homTop_smul]
        exact congrArg (C.hom.hom.homBot b' • ·)
          (C.isCovering.topMulEquiv.apply_symm_apply a).symm))
  w := by
    apply hom_ext
    · ext a
      exact C.isCovering.topMulEquiv.apply_symm_apply a
    · ext b'; rfl

/-- Inverse component `C ⟶ (Ψ ⋙ Φ).obj C` of the counit isomorphism. -/
@[expose]
noncomputable def coveringLiftingCounitInv (C : CoveringObj M) :
    C ⟶ (liftingToCoveringFunctor M).obj ((coveringToLiftingFunctor M).obj C) where
  hom := ofHom
    (@GeneralizedCrossedModuleHom.mk C.dom.top C.dom.bot M.top C.dom.bot
      _ _ _ _ C.dom.act
      _ _ _ _ (GeneralizedCrossedModule.pullbackAction C.hom.hom.homBot)
      C.dom.bdy (C.dom.bdy.comp C.isCovering.topMulEquiv.symm.toMonoidHom)
      C.isCovering.topMulEquiv.toMonoidHom
      (MonoidHom.id C.dom.bot)
      (fun a' ↦ by
        change C.dom.bdy (C.isCovering.topMulEquiv.symm (C.hom.hom.homTop a')) = C.dom.bdy a'
        exact congrArg C.dom.bdy (C.isCovering.topMulEquiv.symm_apply_apply a'))
      (fun b' a' ↦ C.hom.hom.homTop_smul b' a'))
  w := by
    apply hom_ext
    · ext a'; rfl
    · ext b'; rfl

/-- Natural isomorphism
`coveringToLiftingFunctor M ⋙ liftingToCoveringFunctor M ≅ 𝟭 (CoveringObj M)`. -/
@[expose]
noncomputable def coveringLiftingCounitIso :
    coveringToLiftingFunctor M ⋙ liftingToCoveringFunctor M ≅ 𝟭 (CoveringObj M) :=
  NatIso.ofComponents
    (fun C ↦
      { hom := coveringLiftingCounitHom M C
        inv := coveringLiftingCounitInv M C
        hom_inv_id := by
          apply CoveringHom.ext
          apply hom_ext
          · ext a
            exact C.isCovering.topMulEquiv.apply_symm_apply a
          · ext b'; rfl
        inv_hom_id := by
          apply CoveringHom.ext
          apply hom_ext
          · ext a'
            exact C.isCovering.topMulEquiv.symm_apply_apply a'
          · ext b'; rfl })
    (fun {C₁ C₂} u ↦ by
      apply CoveringHom.ext
      apply hom_ext
      · ext a
        let a' : M.top := a
        apply C₂.isCovering.topMulEquiv.injective
        change C₂.isCovering.topMulEquiv (C₂.isCovering.topMulEquiv.symm a') =
          C₂.hom.hom.homTop (u.hom.hom.homTop (C₁.isCovering.topMulEquiv.symm a'))
        have h1 : C₂.isCovering.topMulEquiv (C₂.isCovering.topMulEquiv.symm a') = a' :=
          C₂.isCovering.topMulEquiv.apply_symm_apply a'
        have htop := DFunLike.congr_fun
          (congrArg (fun m : C₁.dom ⟶ M ↦ m.hom.homTop) u.w)
          (C₁.isCovering.topMulEquiv.symm a')
        exact h1.trans (htop.trans (C₁.isCovering.topMulEquiv.apply_symm_apply a')).symm
      · ext b'; rfl)

/-- For any generalized crossed module `M`, the category of liftings $\mathsf{LGXM}/M$ is
equivalent to the category of coverings $\mathsf{Cov}_{\mathsf{GXMod}}(M)$
(Aytekin Arıcı–Şahan, 2022). -/
@[expose]
noncomputable def liftingEquivCovering : LiftingObj M ≌ CoveringObj M where
  functor := liftingToCoveringFunctor M
  inverse := coveringToLiftingFunctor M
  unitIso := liftingCoveringUnitIso M
  counitIso := coveringLiftingCounitIso M
  functor_unitIso_comp L := by
    apply CoveringHom.ext
    apply hom_ext
    · ext a
      change (MulEquiv.ofBijective (MonoidHom.id M.top) Function.bijective_id).symm a = a
      exact id_topMulEquiv_symm_eq M a
    · ext x; rfl

/-- Symmetric equivalence $\mathsf{Cov}_{\mathsf{GXMod}}(M) \simeq \mathsf{LGXM}/M$ for any
generalized crossed module `M`. -/
@[expose]
noncomputable def coveringEquivLifting : CoveringObj M ≌ LiftingObj M :=
  (liftingEquivCovering M).symm

end CategoriesAndEquivalence

end CategoryTheory.GeneralizedCrossedModuleCat

end PaperLib
