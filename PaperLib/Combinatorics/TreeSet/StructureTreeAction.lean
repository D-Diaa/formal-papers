module

public import PaperLib.Combinatorics.TreeSet.StructureTree

/-!
# Isomorphism Transport and Group Equivariance of Structure Trees

This module proves functoriality of the Dicks–Dunwoody structure tree $T(E)$ under vertex
bijections $\varphi \colon V \simeq V'$ and group actions $\Gamma \curvearrowright V$ leaving $E$
invariant, together with equivariance of the structure map $\nu \colon V \to V(T(E))$.

## Main declarations

- **Bijection transport**: `TreeSet.mapCutSetEquiv`, `TreeSet.mapStructureFunEquiv`,
  `TreeSet.mapStructureFunEquiv_structureSrc`, `TreeSet.mapStructureFunEquiv_structureTgt`,
  `TreeSet.structureTreeIso`, `TreeSet.IsOriented.image_mapCut`,
  `TreeSet.structureTreeIso_vertexEquiv_structureTreeMap`.
- **Group action & equivariance**: `TreeSet.smulStructureTreeVertex`,
  `TreeSet.smulStructureTreeVertex_apply`, `TreeSet.smulStructureTreeVertex_one`,
  `TreeSet.smulStructureTreeVertex_mul`, `TreeSet.structureTreeAut`,
  `TreeSet.smulStructureTreeVertex_structureTreeMap`.
-/

open scoped Graph

namespace TreeSet

section EquivarianceAndAction

variable {V V' : Type*}

private lemma cutLt_mapCut_iff' (φ : V ≃ V') {a b : V → ZMod 2} :
    CutLt (mapCut φ a) (mapCut φ b) ↔ CutLt a b :=
  and_congr cutLe_mapCut_iff (mapCut_injective φ).ne_iff

/-- Pushforward equivalence `E ≃ (mapCut φ '' E)` induced by `φ : V ≃ V'`. -/
@[expose]
public def mapCutSetEquiv (φ : V ≃ V') (E : Set (V → ZMod 2)) : E ≃ (mapCut φ '' E) where
  toFun e := ⟨mapCut φ e.1, ⟨e.1, e.2, rfl⟩⟩
  invFun e' := ⟨mapCut φ.symm e'.1, mem_of_mem_image_mapCut e'.2⟩
  left_inv e := Subtype.ext (mapCut_symm_mapCut φ e.1)
  right_inv e' := Subtype.ext (mapCut_mapCut_symm φ e'.1)

@[simp, grind =]
public lemma coe_mapCutSetEquiv_apply (φ : V ≃ V') (E : Set (V → ZMod 2)) (e : E) :
    (mapCutSetEquiv φ E e).1 = mapCut φ e.1 := rfl

@[simp, grind =]
public lemma coe_mapCutSetEquiv_symm_apply (φ : V ≃ V') (E : Set (V → ZMod 2))
    (e' : mapCut φ '' E) :
    ((mapCutSetEquiv φ E).symm e').1 = mapCut φ.symm e'.1 := rfl

/-- Equivalence `(E → ZMod 2) ≃ ((mapCut φ '' E) → ZMod 2)` induced by `φ : V ≃ V'`. -/
@[expose]
public def mapStructureFunEquiv (φ : V ≃ V') (E : Set (V → ZMod 2)) :
    (E → ZMod 2) ≃ ((mapCut φ '' E) → ZMod 2) :=
  Equiv.arrowCongr (mapCutSetEquiv φ E) (Equiv.refl (ZMod 2))

@[simp, grind =]
public lemma mapStructureFunEquiv_apply (φ : V ≃ V') (E : Set (V → ZMod 2))
    (x : E → ZMod 2) (e' : mapCut φ '' E) :
    mapStructureFunEquiv φ E x e' = x ((mapCutSetEquiv φ E).symm e') := rfl

@[simp, grind =]
public lemma mapStructureFunEquiv_symm_apply (φ : V ≃ V') (E : Set (V → ZMod 2))
    (y : (mapCut φ '' E) → ZMod 2) (e : E) :
    (mapStructureFunEquiv φ E).symm y e = y (mapCutSetEquiv φ E e) := rfl

public lemma mapStructureFunEquiv_structureSrc (φ : V ≃ V') (E : Set (V → ZMod 2)) (e : E) :
    mapStructureFunEquiv φ E (structureSrc E e) =
      structureSrc (mapCut φ '' E) (mapCutSetEquiv φ E e) := by
  ext e'
  have hiff : (CutLt e.1 ((mapCutSetEquiv φ E).symm e').1 ∨
      CutLt (cutCompl e.1) ((mapCutSetEquiv φ E).symm e').1) ↔
      (CutLt (mapCut φ e.1) e'.1 ∨ CutLt (cutCompl (mapCut φ e.1)) e'.1) := by
    change (CutLt e.1 (mapCut φ.symm e'.1) ∨ CutLt (cutCompl e.1) (mapCut φ.symm e'.1)) ↔ _
    rw [← mapCut_cutCompl]
    have h1 : CutLt (mapCut φ e.1) e'.1 ↔ CutLt e.1 (mapCut φ.symm e'.1) := by
      simpa only [mapCut_mapCut_symm] using
        cutLt_mapCut_iff' φ (a := e.1) (b := mapCut φ.symm e'.1)
    have h2 : CutLt (mapCut φ (cutCompl e.1)) e'.1 ↔ CutLt (cutCompl e.1) (mapCut φ.symm e'.1) := by
      simpa only [mapCut_mapCut_symm] using
        cutLt_mapCut_iff' φ (a := cutCompl e.1) (b := mapCut φ.symm e'.1)
    exact or_congr h1.symm h2.symm
  change structureSrc E e ((mapCutSetEquiv φ E).symm e') = _
  by_cases h1 : CutLt e.1 ((mapCutSetEquiv φ E).symm e').1 ∨
      CutLt (cutCompl e.1) ((mapCutSetEquiv φ E).symm e').1
  · rw [structureSrc_eq_one_iff.mpr h1, structureSrc_eq_one_iff.mpr (hiff.mp h1)]
  · rw [structureSrc_eq_zero_iff.mpr h1, structureSrc_eq_zero_iff.mpr (fun h2 ↦ h1 (hiff.mpr h2))]

public lemma mapStructureFunEquiv_structureTgt (φ : V ≃ V') (E : Set (V → ZMod 2)) (e : E) :
    mapStructureFunEquiv φ E (structureTgt E e) =
      structureTgt (mapCut φ '' E) (mapCutSetEquiv φ E e) := by
  ext e'
  change structureTgt E e ((mapCutSetEquiv φ E).symm e') = _
  by_cases hfe : (mapCutSetEquiv φ E).symm e' = e
  · rw [hfe, (mapCutSetEquiv φ E).symm_apply_eq.mp hfe, structureTgt_self, structureTgt_self]
  · rw [structureTgt_apply_of_ne _ hfe,
      structureTgt_apply_of_ne _ (fun h ↦ hfe ((mapCutSetEquiv φ E).symm_apply_eq.mpr h))]
    exact congr_fun (mapStructureFunEquiv_structureSrc φ E e) e'

/-- Multigraph isomorphism `Graph.Iso (structureTree E) (structureTree (mapCut φ '' E))` induced
by any bijection `φ : V ≃ V'`. -/
noncomputable def structureTreeIso (φ : V ≃ V') (E : Set (V → ZMod 2)) :
    Graph.Iso (structureTree E) (structureTree (mapCut φ '' E)) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨mapStructureFunEquiv φ E x.1, x.2.elim
        (fun ⟨e, he⟩ ↦ Or.inl ⟨mapCutSetEquiv φ E e,
          he ▸ (mapStructureFunEquiv_structureSrc φ E e).symm⟩)
        fun ⟨e, he⟩ ↦ Or.inr ⟨mapCutSetEquiv φ E e,
          he ▸ (mapStructureFunEquiv_structureTgt φ E e).symm⟩⟩
      invFun := fun y ↦ ⟨(mapStructureFunEquiv φ E).symm y.1, y.2.elim
        (fun ⟨e', he'⟩ ↦ Or.inl ⟨(mapCutSetEquiv φ E).symm e', by
          have heq := (mapCutSetEquiv φ E).apply_symm_apply e'
          have h1 := mapStructureFunEquiv_structureSrc φ E ((mapCutSetEquiv φ E).symm e')
          rw [heq, he'] at h1
          exact ((mapStructureFunEquiv φ E).symm_apply_apply _).symm.trans
            (congr_arg (mapStructureFunEquiv φ E).symm h1)⟩)
        fun ⟨e', he'⟩ ↦ Or.inr ⟨(mapCutSetEquiv φ E).symm e', by
          have heq := (mapCutSetEquiv φ E).apply_symm_apply e'
          have h1 := mapStructureFunEquiv_structureTgt φ E ((mapCutSetEquiv φ E).symm e')
          rw [heq, he'] at h1
          exact ((mapStructureFunEquiv φ E).symm_apply_apply _).symm.trans
            (congr_arg (mapStructureFunEquiv φ E).symm h1)⟩⟩
      left_inv x := Subtype.ext ((mapStructureFunEquiv φ E).symm_apply_apply x.1)
      right_inv y := Subtype.ext ((mapStructureFunEquiv φ E).apply_symm_apply y.1) }
  edgeEquiv :=
    (Equiv.Set.univ E).trans ((mapCutSetEquiv φ E).trans (Equiv.Set.univ (mapCut φ '' E)).symm)
  map_isLink_iff e x y := by
    change (structureTree (mapCut φ '' E)).IsLink (mapCutSetEquiv φ E e.1)
      (mapStructureFunEquiv φ E x.1) (mapStructureFunEquiv φ E y.1) ↔
      (structureTree E).IsLink e.1 x.1 y.1
    rw [structureTree_isLink_iff, structureTree_isLink_iff,
      ← mapStructureFunEquiv_structureSrc, ← mapStructureFunEquiv_structureTgt,
      Sym2.eq_iff, Sym2.eq_iff]
    simp only [(mapStructureFunEquiv φ E).injective.eq_iff]

@[simp, grind =] lemma coe_structureTreeIso_vertexEquiv_apply (φ : V ≃ V')
    (E : Set (V → ZMod 2)) (x : V(structureTree E)) :
    ((structureTreeIso φ E).vertexEquiv x).1 = mapStructureFunEquiv φ E x.1 := rfl

@[simp, grind =] lemma coe_structureTreeIso_vertexEquiv_symm_apply (φ : V ≃ V')
    (E : Set (V → ZMod 2)) (y : V(structureTree (mapCut φ '' E))) :
    ((structureTreeIso φ E).vertexEquiv.symm y).1 = (mapStructureFunEquiv φ E).symm y.1 := rfl

@[simp, grind =] lemma structureTreeIso_edgeEquiv_apply (φ : V ≃ V')
    (E : Set (V → ZMod 2)) (e : E(structureTree E)) :
    ((structureTreeIso φ E).edgeEquiv e).1 = mapCutSetEquiv φ E e.1 := rfl

@[simp, grind =] lemma structureTreeIso_edgeEquiv_symm_apply (φ : V ≃ V')
    (E : Set (V → ZMod 2)) (e' : E(structureTree (mapCut φ '' E))) :
    ((structureTreeIso φ E).edgeEquiv.symm e').1 = (mapCutSetEquiv φ E).symm e'.1 := rfl

lemma IsOriented.image_mapCut {E : Set (V → ZMod 2)} (hori : IsOriented E) (φ : V ≃ V') :
    IsOriented (mapCut φ '' E) := by
  rw [isOriented_iff_forall_cutCompl_notMem] at hori ⊢
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  rw [← mapCut_cutCompl, mapCut_inj] at hba
  exact hori a ha (hba ▸ hb)

/-- Naturality of `TreeSet.structureTreeMap` along any bijection `φ : V ≃ V'`. -/
@[simp, grind =] theorem structureTreeIso_vertexEquiv_structureTreeMap (φ : V ≃ V')
    {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (u : V) :
    (structureTreeIso φ E).vertexEquiv (structureTreeMap hE hori hne u) =
      structureTreeMap (hE.image_mapCut φ) (hori.image_mapCut φ) (hne.image (mapCut φ)) (φ u) := by
  ext e'
  change mapStructureFunEquiv φ E (structureTreeMap hE hori hne u).1 e' = _
  exact structureTreeMap_apply hE hori hne u ((mapCutSetEquiv φ E).symm e')

section GroupAction

variable {Γ : Type*} [Group Γ] [MulAction Γ V]

lemma smul_structureSrc_eq {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E) (γ : Γ) (e f : E) :
    structureSrc E e ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2⟩ =
      structureSrc E ⟨smulCut γ e.1, hE_inv γ e.2⟩ f := by
  have hf : f.1 ∈ mapCut (MulAction.toPerm γ) '' E :=
    ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2, funext fun v ↦ by simp [smulCut_apply]⟩
  have heq1 : (mapCutSetEquiv (MulAction.toPerm γ) E).symm ⟨f.1, hf⟩ =
      ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2⟩ := by
    apply Subtype.ext
    ext v
    dsimp [mapCutSetEquiv]
    simp
  have h := congr_fun (mapStructureFunEquiv_structureSrc (MulAction.toPerm γ) E e) ⟨f.1, hf⟩
  simp only [mapStructureFunEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply, heq1] at h
  have he' : (mapCutSetEquiv (MulAction.toPerm γ) E e).1 = smulCut γ e.1 := rfl
  refine h.trans ?_
  by_cases h1 : CutLt (smulCut γ e.1) f.1 ∨ CutLt (cutCompl (smulCut γ e.1)) f.1
  · rw [structureSrc_eq_one_iff.mpr (he' ▸ h1), structureSrc_eq_one_iff.mpr h1]
  · rw [structureSrc_eq_zero_iff.mpr (he' ▸ h1), structureSrc_eq_zero_iff.mpr h1]

lemma smul_structureTgt_eq {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E) (γ : Γ) (e f : E) :
    structureTgt E e ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2⟩ =
      structureTgt E ⟨smulCut γ e.1, hE_inv γ e.2⟩ f := by
  have hf : f.1 ∈ mapCut (MulAction.toPerm γ) '' E :=
    ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2, funext fun v ↦ by simp [smulCut_apply]⟩
  have heq1 : (mapCutSetEquiv (MulAction.toPerm γ) E).symm ⟨f.1, hf⟩ =
      ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2⟩ := by
    apply Subtype.ext
    ext v
    dsimp [mapCutSetEquiv]
    simp
  have h := congr_fun (mapStructureFunEquiv_structureTgt (MulAction.toPerm γ) E e) ⟨f.1, hf⟩
  simp only [mapStructureFunEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply, heq1] at h
  have he' : (mapCutSetEquiv (MulAction.toPerm γ) E e).1 = smulCut γ e.1 := rfl
  refine h.trans ?_
  by_cases h1 : CutLe (smulCut γ e.1) f.1 ∨ CutLt (cutCompl (smulCut γ e.1)) f.1
  · rw [structureTgt_eq_one_iff.mpr (he' ▸ h1), structureTgt_eq_one_iff.mpr h1]
  · rw [structureTgt_eq_zero_iff.mpr (he' ▸ h1), structureTgt_eq_zero_iff.mpr h1]

/-- Action of `γ : Γ` on `V(structureTree E)` when `E` is `Γ`-invariant. -/
def smulStructureTreeVertex {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (x : V(structureTree E)) : V(structureTree E) :=
  ⟨fun e ↦ x.1 ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩, x.2.elim
    (fun ⟨e, he⟩ ↦ Or.inl ⟨⟨smulCut γ e.1, hE_inv γ e.2⟩,
      funext fun f ↦ (smul_structureSrc_eq hE_inv γ e f).symm.trans (congr_fun he _)⟩)
    fun ⟨e, he⟩ ↦ Or.inr ⟨⟨smulCut γ e.1, hE_inv γ e.2⟩,
      funext fun f ↦ (smul_structureTgt_eq hE_inv γ e f).symm.trans (congr_fun he _)⟩⟩

@[simp, grind =] lemma smulStructureTreeVertex_apply {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (x : V(structureTree E)) (e : E) :
    (smulStructureTreeVertex hE_inv γ x).1 e = x.1 ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩ := rfl

@[simp, grind =] lemma smulStructureTreeVertex_one {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (x : V(structureTree E)) : smulStructureTreeVertex hE_inv (1 : Γ) x = x := by ext e; simp

lemma smulStructureTreeVertex_mul {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ₁ γ₂ : Γ) (x : V(structureTree E)) :
    smulStructureTreeVertex hE_inv (γ₁ * γ₂) x =
      smulStructureTreeVertex hE_inv γ₁ (smulStructureTreeVertex hE_inv γ₂ x) := by
  ext e; simp [mul_inv_rev, smulCut_mul]

/-- Automorphism of `structureTree E` induced by `γ : Γ` when `E` is `Γ`-invariant. -/
def structureTreeAut {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) : Graph.Iso (structureTree E) (structureTree E) where
  vertexEquiv :=
    { toFun := smulStructureTreeVertex hE_inv γ
      invFun := smulStructureTreeVertex hE_inv γ⁻¹
      left_inv x := by
        rw [← smulStructureTreeVertex_mul, inv_mul_cancel, smulStructureTreeVertex_one]
      right_inv x := by
        rw [← smulStructureTreeVertex_mul, mul_inv_cancel, smulStructureTreeVertex_one] }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨⟨smulCut γ e.1.1, hE_inv γ e.1.2⟩, trivial⟩
      invFun := fun e ↦ ⟨⟨smulCut γ⁻¹ e.1.1, hE_inv γ⁻¹ e.1.2⟩, trivial⟩
      left_inv e := Subtype.ext (Subtype.ext (by ext v; simp [smulCut_apply]))
      right_inv e := Subtype.ext (Subtype.ext (by ext v; simp [smulCut_apply])) }
  map_isLink_iff e x y := by
    let ψ : (E → ZMod 2) ≃ (E → ZMod 2) :=
      { toFun := fun z f ↦ z ⟨smulCut γ⁻¹ f.1, hE_inv γ⁻¹ f.2⟩
        invFun := fun z f ↦ z ⟨smulCut γ f.1, hE_inv γ f.2⟩
        left_inv z := funext fun f ↦ congr_arg z (Subtype.ext (by ext v; simp [smulCut_apply]))
        right_inv z := funext fun f ↦ congr_arg z (Subtype.ext (by ext v; simp [smulCut_apply])) }
    change (structureTree E).IsLink ⟨smulCut γ e.1.1, hE_inv γ e.1.2⟩
      (smulStructureTreeVertex hE_inv γ x).1 (smulStructureTreeVertex hE_inv γ y).1 ↔
      (structureTree E).IsLink e.1 x.1 y.1
    rw [structureTree_isLink_iff, structureTree_isLink_iff,
      ← show ψ (structureSrc E e.1) = structureSrc E (⟨smulCut γ e.1.1, hE_inv γ e.1.2⟩ : E) from
        funext fun f ↦ smul_structureSrc_eq hE_inv γ e.1 f,
      ← show ψ (structureTgt E e.1) = structureTgt E (⟨smulCut γ e.1.1, hE_inv γ e.1.2⟩ : E) from
        funext fun f ↦ smul_structureTgt_eq hE_inv γ e.1 f]
    change s(ψ x.1, ψ y.1) = s(ψ (structureSrc E e.1), ψ (structureTgt E e.1)) ↔
      s(x.1, y.1) = s(structureSrc E e.1, structureTgt E e.1)
    rw [Sym2.eq_iff, Sym2.eq_iff, ψ.injective.eq_iff, ψ.injective.eq_iff, ψ.injective.eq_iff,
      ψ.injective.eq_iff]

@[simp, grind =] lemma structureTreeAut_vertexEquiv_apply {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (x : V(structureTree E)) :
    (structureTreeAut hE_inv γ).vertexEquiv x = smulStructureTreeVertex hE_inv γ x := rfl

@[simp, grind =] lemma structureTreeAut_vertexEquiv_symm_apply {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (x : V(structureTree E)) :
    (structureTreeAut hE_inv γ).vertexEquiv.symm x = smulStructureTreeVertex hE_inv γ⁻¹ x := rfl

@[simp, grind =] lemma coe_structureTreeAut_edgeEquiv_apply {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (e : E(structureTree E)) :
    ((structureTreeAut hE_inv γ).edgeEquiv e).1.1 = smulCut γ e.1.1 := rfl

@[simp, grind =] lemma coe_structureTreeAut_edgeEquiv_symm_apply {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (e : E(structureTree E)) :
    ((structureTreeAut hE_inv γ).edgeEquiv.symm e).1.1 = smulCut γ⁻¹ e.1.1 := rfl

/-- `TreeSet.structureTreeMap` is `Γ`-equivariant under `TreeSet.smulStructureTreeVertex`. -/
@[simp, grind =] theorem smulStructureTreeVertex_structureTreeMap {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty)
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E) (γ : Γ) (u : V) :
    smulStructureTreeVertex hE_inv γ (structureTreeMap hE hori hne u) =
      structureTreeMap hE hori hne (γ • u) := by ext e; simp

end GroupAction

end EquivarianceAndAction

end TreeSet
