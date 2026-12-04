module

public import PaperLib.Order.Category.FrameColimit
public import PaperLib.Order.Frame.Point
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Étale Slices, Localic Local Homeomorphisms, and Pullback Preservation

Develops the point-free theory of étale slices and local homeomorphisms of frames and locales,
proves closure under identities, composition, arrow isomorphisms, open sublocale inclusions,
copowers, and arbitrary pullbacks in `Locale`, establishes functoriality under `topToLocale` and
`Locale.pt` together with sober equivalence, and proves that `topToLocale : TopCat ⥤ Locale`
preserves pullbacks along topological local homeomorphisms.

## Main declarations

- `Set.Iic.instFrame`, `FrameHom.restrictIic`, `FrameHom.liftIic`, `FrameHom.piConst`,
  `FrameHom.piEval`: principal-downset open sublocale frame structure, restriction and lifted
  downset homomorphisms, and product diagonal/projection frame homomorphisms.
- `FrameHom.IsEtaleSlice`, `FrameHom.IsEtaleSlice.baseOpen`, `FrameHom.IsEtaleSlice.orderIso`,
  `FrameHom.IsEtaleSlice.invFrameHom`, `FrameHom.isEtaleSlice_iff_exists_orderIso`: étale slices
  of a frame homomorphism `φ : FrameHom M E`, canonical base open `u : M`, restricted order
  isomorphism `Set.Iic u ≃o Set.Iic v`, and inverse slice frame homomorphism.
- `FrameHom.IsLocalHomeomorph`, `Locale.IsLocalHomeomorph`, `Locale.openInclusion`,
  `Locale.copowerCodiagonal`, `Locale.copowerIn`: localic local homeomorphisms, open sublocale
  inclusions, and copower codiagonal and injection morphisms, closed under identities,
  isomorphisms, composition, arrow isomorphisms, and pullbacks (`Locale.IsLocalHomeomorph.comp`,
  `Locale.IsLocalHomeomorph.of_arrow_iso`, `Locale.IsLocalHomeomorph.of_isPullback`).
- `IsLocalHomeomorph.topToLocale_map`, `Locale.IsLocalHomeomorph.pt_map`,
  `TopCat.isLocalHomeomorph_topToLocale_map_iff`: preservation of local homeomorphisms by
  `topToLocale` and `Locale.pt`, and equivalence on sober topological spaces.
- `TopCat.preservesLimit_cospan_topToLocale_of_isLocalHomeomorph`,
  `TopCat.isPullback_topToLocale_of_isLocalHomeomorph`: preservation of pullbacks along
  topological local homeomorphisms by `topToLocale : TopCat ⥤ Locale`.
- `TopCat.boolProdRatSnd`, `TopCat.ratToPUnit`, `TopCat.indiscreteBoolToPUnit`: non-injective
  positive covering witness on `Bool × ℚ → ℚ`, negative witness on `ℚ → PUnit`, and non-`T₀`
  sobriety-sharpness witness on `WithTopology Bool ⊤ → PUnit`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Order TopologicalSpace Topology

/-! ### Principal downset frames, restriction maps, and product frame homomorphisms -/

namespace Set.Iic

/-- For any element `a` of a frame `L`, the principal downset `Set.Iic a` inherits an `Order.Frame`
structure representing the open sublocale determined by `a`. -/
instance instFrame {L : Type*} [Order.Frame L] {a : L} : Order.Frame (Set.Iic a) :=
  Order.Frame.ofMinimalAxioms <|
    Function.frameMinimalAxioms Order.Frame.MinimalAxioms.of ((↑) : Set.Iic a → L)
      Subtype.coe_le_coe (fun _ _ ↦ Set.Iic.coe_inf) fun S ↦ by rw [Set.Iic.coe_sSup, sSup_image]

end Set.Iic

namespace FrameHom

section RestrictIic

variable {L : Type*} [Order.Frame L]

/-- Canonical open-restriction frame homomorphism `L → Set.Iic a` sending `x ↦ ⟨x ⊓ a, _⟩`. -/
def restrictIic (a : L) : FrameHom L (Set.Iic a) where
  toFun x := ⟨x ⊓ a, Set.mem_Iic.mpr inf_le_right⟩
  map_inf' x y := Subtype.ext <| by
    change (x ⊓ y) ⊓ a = (x ⊓ a) ⊓ (y ⊓ a)
    ac_rfl
  map_top' := Subtype.ext (top_inf_eq a)
  map_sSup' S := Subtype.ext <| by
    change sSup S ⊓ a =
      sSup (Subtype.val '' ((fun x ↦ ⟨x ⊓ a, Set.mem_Iic.mpr inf_le_right⟩) '' S))
    rw [Set.image_image, sSup_image, sSup_inf_eq]

/-- Underlying function formula for `FrameHom.restrictIic`. -/
lemma restrictIic_def (a : L) :
    ⇑(restrictIic a) = fun x : L ↦ (⟨x ⊓ a, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic a) := rfl

@[simp, grind =]
lemma restrictIic_apply (a x : L) :
    restrictIic a x = ⟨x ⊓ a, Set.mem_Iic.mpr inf_le_right⟩ := rfl

@[simp, grind =]
lemma coe_restrictIic_apply (a x : L) : ((restrictIic a x : Set.Iic a) : L) = x ⊓ a := rfl

/-- `FrameHom.restrictIic a` is surjective onto `Set.Iic a`. -/
theorem restrictIic_surjective (a : L) : Function.Surjective (restrictIic a) :=
  fun y ↦ ⟨y.1, Subtype.ext (inf_eq_left.mpr (Set.mem_Iic.mp y.2))⟩

end RestrictIic

section PiHoms

/-- Constant diagonal frame homomorphism `L → (A → L)` sending `x` to `fun _ ↦ x`. -/
def piConst (A : Type*) (L : Type*) [Order.Frame L] : FrameHom L (A → L) where
  toFun x _ := x
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := funext fun a ↦ le_antisymm
    (sSup_le fun x hx ↦ by
      rw [sSup_apply]
      exact le_iSup (fun f : (fun x : L ↦ fun _ : A ↦ x) '' S ↦ (f : A → L) a) ⟨_, ⟨x, hx, rfl⟩⟩)
    (by
      rw [sSup_apply]
      refine iSup_le ?_
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact le_sSup hx)

/-- Underlying function formula for `FrameHom.piConst`. -/
lemma piConst_def (A : Type*) (L : Type*) [Order.Frame L] :
    ⇑(piConst A L) = fun (x : L) (_ : A) ↦ x := rfl

@[simp, grind =]
lemma piConst_apply {A L : Type*} [Order.Frame L] (x : L) (a : A) :
    piConst A L x a = x := rfl

/-- Coordinate projection frame homomorphism `(A → L) → L` evaluating at `a : A`. -/
def piEval (A : Type*) (L : Type*) [Order.Frame L] (a : A) : FrameHom (A → L) L where
  toFun f := f a
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by rw [sSup_apply, sSup_image, iSup_subtype]

/-- Underlying function formula for `FrameHom.piEval`. -/
lemma piEval_def (A : Type*) (L : Type*) [Order.Frame L] (a : A) :
    ⇑(piEval A L a) = fun f : A → L ↦ f a := rfl

@[simp, grind =]
lemma piEval_apply {A L : Type*} [Order.Frame L] (a : A) (f : A → L) :
    piEval A L a f = f a := rfl

end PiHoms

section EtaleSlices

variable {M E : Type*} [Order.Frame M] [Order.Frame E]

/-- Lifted frame homomorphism `Set.Iic a → Set.Iic b` induced by `ψ : FrameHom M E` whenever
`b ≤ ψ a`, sending `x ↦ ⟨ψ x.1 ⊓ b, _⟩`. -/
def liftIic (ψ : FrameHom M E) {a : M} {b : E} (hb : b ≤ ψ a) :
    FrameHom (Set.Iic a) (Set.Iic b) where
  toFun x := ⟨ψ x.1 ⊓ b, Set.mem_Iic.mpr inf_le_right⟩
  map_inf' x y := Subtype.ext <| by
    change ψ (x.1 ⊓ y.1) ⊓ b = (ψ x.1 ⊓ b) ⊓ (ψ y.1 ⊓ b)
    rw [map_inf]
    ac_rfl
  map_top' := Subtype.ext (inf_eq_right.mpr hb)
  map_sSup' S := Subtype.ext <| by
    change ψ (sSup (Subtype.val '' S)) ⊓ b =
      sSup (Subtype.val ''
        ((fun x : Set.Iic a ↦ ⟨ψ x.1 ⊓ b, Set.mem_Iic.mpr inf_le_right⟩) '' S))
    rw [Set.image_image, sSup_image, sSup_image]
    simp_rw [map_iSup, iSup_inf_eq]

/-- Underlying function formula for `FrameHom.liftIic`. -/
lemma liftIic_def (ψ : FrameHom M E) {a : M} {b : E} (hb : b ≤ ψ a) :
    ⇑(liftIic ψ hb) =
      fun x : Set.Iic a ↦ (⟨ψ x.1 ⊓ b, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic b) := rfl

@[simp, grind =]
lemma liftIic_apply (ψ : FrameHom M E) {a : M} {b : E} (hb : b ≤ ψ a) (x : Set.Iic a) :
    liftIic ψ hb x = ⟨ψ x.1 ⊓ b, Set.mem_Iic.mpr inf_le_right⟩ := rfl

@[simp, grind =]
lemma coe_liftIic_apply (ψ : FrameHom M E) {a : M} {b : E} (hb : b ≤ ψ a) (x : Set.Iic a) :
    ((liftIic ψ hb x : Set.Iic b) : E) = ψ x.1 ⊓ b := rfl

/-! ### Étale slices and localic local homeomorphisms of frames -/

/-- An element `v : E` is an étale slice of a frame homomorphism `φ : FrameHom M E` if there
exists a base open `u : M` with `v ≤ φ u` such that `m ↦ φ m ⊓ v` restricts to a bijection from
`Set.Iic u` onto `Set.Iic v`. -/
def IsEtaleSlice (φ : FrameHom M E) (v : E) : Prop :=
  ∃ u : M, v ≤ φ u ∧
    (∀ ⦃m₁ m₂ : M⦄, m₁ ≤ u → m₂ ≤ u → φ m₁ ⊓ v = φ m₂ ⊓ v → m₁ = m₂) ∧
    ∀ ⦃w : E⦄, w ≤ v → ∃ m ≤ u, φ m ⊓ v = w

/-- Unfolding equation for `FrameHom.IsEtaleSlice`. -/
lemma isEtaleSlice_def (φ : FrameHom M E) (v : E) :
    φ.IsEtaleSlice v =
      (∃ u : M, v ≤ φ u ∧
        (∀ ⦃m₁ m₂ : M⦄, m₁ ≤ u → m₂ ≤ u → φ m₁ ⊓ v = φ m₂ ⊓ v → m₁ = m₂) ∧
        ∀ ⦃w : E⦄, w ≤ v → ∃ m ≤ u, φ m ⊓ v = w) := rfl

@[simp, grind =]
lemma isEtaleSlice_iff {φ : FrameHom M E} {v : E} :
    φ.IsEtaleSlice v ↔
      ∃ u : M, v ≤ φ u ∧
        (∀ ⦃m₁ m₂ : M⦄, m₁ ≤ u → m₂ ≤ u → φ m₁ ⊓ v = φ m₂ ⊓ v → m₁ = m₂) ∧
        ∀ ⦃w : E⦄, w ≤ v → ∃ m ≤ u, φ m ⊓ v = w := Iff.rfl

private lemma baseOpen_unique_aux {φ : FrameHom M E} {v : E} {u₁ u₂ : M}
    (hvu₁ : v ≤ φ u₁)
    (hinj₁ : ∀ ⦃m₁ m₂ : M⦄, m₁ ≤ u₁ → m₂ ≤ u₁ → φ m₁ ⊓ v = φ m₂ ⊓ v → m₁ = m₂)
    (hvu₂ : v ≤ φ u₂)
    (hinj₂ : ∀ ⦃m₁ m₂ : M⦄, m₁ ≤ u₂ → m₂ ≤ u₂ → φ m₁ ⊓ v = φ m₂ ⊓ v → m₁ = m₂) :
    u₁ = u₂ := by
  have h12 : u₁ ≤ u₂ := inf_eq_left.mp <| hinj₁ inf_le_left le_rfl <| by
    rw [map_inf, inf_assoc, inf_eq_right.mpr hvu₂]
  have h21 : u₂ ≤ u₁ := inf_eq_right.mp <| hinj₂ inf_le_right le_rfl <| by
    rw [map_inf, inf_comm (φ u₁), inf_assoc, inf_eq_right.mpr hvu₁]
  exact le_antisymm h12 h21

/-- The unique base element `u : M` associated to an étale slice `hv : φ.IsEtaleSlice v`. -/
noncomputable def IsEtaleSlice.baseOpen {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) : M :=
  hv.choose

/-- Unfolding equation for `FrameHom.IsEtaleSlice.baseOpen`. -/
lemma IsEtaleSlice.baseOpen_def {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    hv.baseOpen = hv.choose := rfl

/-- For an étale slice `hv : φ.IsEtaleSlice v`, `v ≤ φ hv.baseOpen`. -/
theorem IsEtaleSlice.le_map_baseOpen {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    v ≤ φ hv.baseOpen :=
  hv.choose_spec.1

@[simp, grind =]
theorem IsEtaleSlice.map_baseOpen_inf_self {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    φ hv.baseOpen ⊓ v = v :=
  inf_eq_right.mpr hv.le_map_baseOpen

/-- On `Set.Iic hv.baseOpen`, the map `m ↦ φ m ⊓ v` is injective. -/
theorem IsEtaleSlice.inj_on_baseOpen {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    {m₁ m₂ : M} (hm₁ : m₁ ≤ hv.baseOpen) (hm₂ : m₂ ≤ hv.baseOpen)
    (heq : φ m₁ ⊓ v = φ m₂ ⊓ v) : m₁ = m₂ :=
  hv.choose_spec.2.1 hm₁ hm₂ heq

/-- For `m₁ ≤ hv.baseOpen` and any `m₂ : M`, `φ m₁ ⊓ v ≤ φ m₂ ⊓ v` holds if and only if
`m₁ ≤ m₂`. -/
theorem IsEtaleSlice.le_of_inf_le_on_baseOpen {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    {m₁ m₂ : M} (hm₁ : m₁ ≤ hv.baseOpen) :
    φ m₁ ⊓ v ≤ φ m₂ ⊓ v ↔ m₁ ≤ m₂ := by
  refine ⟨fun hle ↦ inf_eq_left.mp (hv.inj_on_baseOpen (inf_le_of_left_le hm₁) hm₁ ?_),
    fun hle ↦ inf_le_inf_right v (OrderHomClass.mono φ hle)⟩
  calc φ (m₁ ⊓ m₂) ⊓ v
    _ = (φ m₁ ⊓ v) ⊓ (φ m₂ ⊓ v) := by rw [map_inf]; ac_rfl
    _ = φ m₁ ⊓ v := inf_eq_left.mpr hle

/-- Every element `w ≤ v` is of the form `φ m ⊓ v` for some `m ≤ hv.baseOpen`. -/
theorem IsEtaleSlice.exists_on_baseOpen {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    {w : E} (hw : w ≤ v) : ∃ m ≤ hv.baseOpen, φ m ⊓ v = w :=
  hv.choose_spec.2.2 hw

/-- Uniqueness of `hv.baseOpen`: any `u : M` with `v ≤ φ u` on whose principal downset
`m ↦ φ m ⊓ v` is injective equals `hv.baseOpen`. -/
theorem IsEtaleSlice.baseOpen_eq_of_spec {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    {u : M} (hvu : v ≤ φ u)
    (hinj : ∀ ⦃m₁ m₂ : M⦄, m₁ ≤ u → m₂ ≤ u → φ m₁ ⊓ v = φ m₂ ⊓ v → m₁ = m₂) :
    hv.baseOpen = u :=
  baseOpen_unique_aux hv.le_map_baseOpen (fun _ _ ↦ hv.inj_on_baseOpen) hvu hinj

/-- Canonical order isomorphism `Set.Iic hv.baseOpen ≃o Set.Iic v` induced by an étale slice
`hv : φ.IsEtaleSlice v`, sending `m ↦ ⟨φ m.1 ⊓ v, _⟩`. -/
noncomputable def IsEtaleSlice.orderIso {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    Set.Iic hv.baseOpen ≃o Set.Iic v where
  toFun m := ⟨φ m.1 ⊓ v, Set.mem_Iic.mpr inf_le_right⟩
  invFun w := ⟨(hv.exists_on_baseOpen (Set.mem_Iic.mp w.2)).choose,
    Set.mem_Iic.mpr (hv.exists_on_baseOpen (Set.mem_Iic.mp w.2)).choose_spec.1⟩
  left_inv m := Subtype.ext <| by
    have hw : φ m.1 ⊓ v ≤ v := inf_le_right
    exact hv.inj_on_baseOpen (hv.exists_on_baseOpen hw).choose_spec.1 (Set.mem_Iic.mp m.2)
      (hv.exists_on_baseOpen hw).choose_spec.2
  right_inv w := Subtype.ext (hv.exists_on_baseOpen (Set.mem_Iic.mp w.2)).choose_spec.2
  map_rel_iff' {m₁ _} := hv.le_of_inf_le_on_baseOpen (Set.mem_Iic.mp m₁.2)

/-- Underlying function formula for `FrameHom.IsEtaleSlice.orderIso`. -/
lemma IsEtaleSlice.orderIso_def {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    ⇑hv.orderIso = fun m : Set.Iic hv.baseOpen ↦
      (⟨φ m.1 ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic v) := rfl

@[simp, grind =]
lemma IsEtaleSlice.orderIso_apply {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (m : Set.Iic hv.baseOpen) :
    hv.orderIso m = ⟨φ m.1 ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ := rfl

@[simp, grind =]
lemma IsEtaleSlice.coe_orderIso_apply {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (m : Set.Iic hv.baseOpen) :
    ((hv.orderIso m : Set.Iic v) : E) = φ m.1 ⊓ v := rfl

@[simp, grind =]
lemma IsEtaleSlice.map_coe_orderIso_symm_inf {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (w : Set.Iic v) :
    φ (hv.orderIso.symm w : M) ⊓ v = w.1 :=
  congrArg Subtype.val (hv.orderIso.apply_symm_apply w)

/-- Restricting `φ m` to `Set.Iic v` factors through `hv.orderIso` and `restrictIic hv.baseOpen`. -/
theorem IsEtaleSlice.restrictIic_comp_eq {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (m : M) :
    restrictIic v (φ m) = hv.orderIso (restrictIic hv.baseOpen m) :=
  Subtype.ext <| by
    dsimp only [coe_restrictIic_apply, coe_orderIso_apply]
    rw [map_inf, inf_assoc, hv.map_baseOpen_inf_self]

/-- Characterization of `FrameHom.IsEtaleSlice φ v` via existence of a base open `u : M` and an
order isomorphism `θ : Set.Iic u ≃o Set.Iic v` factoring `restrictIic v ∘ φ = θ ∘ restrictIic u`. -/
theorem isEtaleSlice_iff_exists_orderIso {φ : FrameHom M E} {v : E} :
    φ.IsEtaleSlice v ↔
      ∃ (u : M) (θ : Set.Iic u ≃o Set.Iic v),
        ∀ m : M, restrictIic v (φ m) = θ (restrictIic u m) where
  mp hv := ⟨hv.baseOpen, hv.orderIso, hv.restrictIic_comp_eq⟩
  mpr := by
    rintro ⟨u, θ, hθ⟩
    refine ⟨u, ?_, ?_, ?_⟩
    · have htop : restrictIic v (φ u) = ⊤ := by
        rw [hθ u]
        have hu : restrictIic u u = ⊤ := Subtype.ext (inf_idem u)
        rw [hu, map_top]
      exact inf_eq_right.mp (congrArg Subtype.val htop)
    · intro m₁ m₂ hm₁ hm₂ heq
      have h₁ : restrictIic u m₁ = ⟨m₁, Set.mem_Iic.mpr hm₁⟩ := Subtype.ext (inf_eq_left.mpr hm₁)
      have h₂ : restrictIic u m₂ = ⟨m₂, Set.mem_Iic.mpr hm₂⟩ := Subtype.ext (inf_eq_left.mpr hm₂)
      have hθeq : θ ⟨m₁, Set.mem_Iic.mpr hm₁⟩ = θ ⟨m₂, Set.mem_Iic.mpr hm₂⟩ := by
        rw [← h₁, ← h₂, ← hθ m₁, ← hθ m₂]
        exact Subtype.ext heq
      exact congrArg Subtype.val (θ.injective hθeq)
    · intro w hw
      let m := θ.symm ⟨w, Set.mem_Iic.mpr hw⟩
      refine ⟨m.1, Set.mem_Iic.mp m.2, ?_⟩
      have hm : restrictIic u m.1 = m := Subtype.ext (inf_eq_left.mpr (Set.mem_Iic.mp m.2))
      have happ := congrArg Subtype.val (hθ m.1)
      rw [hm, θ.apply_symm_apply] at happ
      exact happ

/-- Inverse slice frame homomorphism `E → Set.Iic hv.baseOpen` sending `w : E` to
`hv.orderIso.symm (restrictIic v w)`. -/
noncomputable def IsEtaleSlice.invFrameHom {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    FrameHom E (Set.Iic hv.baseOpen) :=
  (hv.orderIso.symm : FrameHom (Set.Iic v) (Set.Iic hv.baseOpen)).comp (restrictIic v)

/-- Unfolding equation for `FrameHom.IsEtaleSlice.invFrameHom`. -/
lemma IsEtaleSlice.invFrameHom_def {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    hv.invFrameHom =
      (hv.orderIso.symm : FrameHom (Set.Iic v) (Set.Iic hv.baseOpen)).comp (restrictIic v) := rfl

/-- Evaluation formula for `FrameHom.IsEtaleSlice.invFrameHom`. -/
@[grind =]
lemma IsEtaleSlice.invFrameHom_apply {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) (w : E) :
    hv.invFrameHom w = hv.orderIso.symm (restrictIic v w) := rfl

/-- Composing `hv.invFrameHom` with `φ` recovers `FrameHom.restrictIic hv.baseOpen`. -/
@[simp]
theorem IsEtaleSlice.invFrameHom_comp {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    hv.invFrameHom.comp φ = restrictIic hv.baseOpen := by
  ext m
  change (hv.orderIso.symm (restrictIic v (φ m)) : M) = _
  rw [hv.restrictIic_comp_eq, OrderIso.symm_apply_apply]

@[simp, grind =]
lemma IsEtaleSlice.invFrameHom_comp_apply {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (m : M) :
    hv.invFrameHom (φ m) = restrictIic hv.baseOpen m :=
  DFunLike.congr_fun hv.invFrameHom_comp m

@[simp, grind =]
theorem IsEtaleSlice.invFrameHom_self {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v) :
    hv.invFrameHom v = ⊤ := by
  rw [invFrameHom_apply]
  have hvtop : restrictIic v v = ⊤ := Subtype.ext (inf_idem v)
  rw [hvtop, map_top]

@[simp, grind =]
theorem IsEtaleSlice.map_coe_invFrameHom_inf {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (w : E) :
    φ (hv.invFrameHom w : M) ⊓ v = w ⊓ v :=
  hv.map_coe_orderIso_symm_inf (restrictIic v w)

/-- The bottom element `⊥` is an étale slice of every frame homomorphism. -/
theorem IsEtaleSlice.bot (φ : FrameHom M E) : φ.IsEtaleSlice ⊥ :=
  ⟨⊥, bot_le, fun _ _ hm₁ hm₂ _ ↦ le_antisymm (hm₁.trans bot_le) (hm₂.trans bot_le),
    fun w hw ↦ ⟨⊥, le_rfl, by rw [inf_bot_eq, le_bot_iff.mp hw]⟩⟩

/-- Étale slices of a frame homomorphism are downward-closed: if `hv : φ.IsEtaleSlice v` and
`v' ≤ v`, then `φ.IsEtaleSlice v'`. -/
theorem IsEtaleSlice.antitone {φ : FrameHom M E} {v' v : E} (hv : φ.IsEtaleSlice v)
    (hle : v' ≤ v) : φ.IsEtaleSlice v' := by
  obtain ⟨u', hu'le, hu'eq⟩ := hv.exists_on_baseOpen hle
  refine ⟨u', hu'eq.symm.trans_le inf_le_left, ?_, ?_⟩
  · intro m₁ m₂ hm₁ hm₂ heq
    apply hv.inj_on_baseOpen (hm₁.trans hu'le) (hm₂.trans hu'le)
    calc φ m₁ ⊓ v
      _ = φ (m₁ ⊓ u') ⊓ v := by rw [inf_eq_left.mpr hm₁]
      _ = φ m₁ ⊓ (φ u' ⊓ v) := by rw [map_inf, inf_assoc]
      _ = φ m₁ ⊓ v' := by rw [hu'eq]
      _ = φ m₂ ⊓ v' := heq
      _ = φ m₂ ⊓ (φ u' ⊓ v) := by rw [hu'eq]
      _ = φ (m₂ ⊓ u') ⊓ v := by rw [map_inf, inf_assoc]
      _ = φ m₂ ⊓ v := by rw [inf_eq_left.mpr hm₂]
  · intro w hw
    obtain ⟨m, hmle, hmw⟩ := hv.exists_on_baseOpen (hw.trans hle)
    refine ⟨m ⊓ u', inf_le_right, ?_⟩
    calc φ (m ⊓ u') ⊓ v'
      _ = φ m ⊓ (φ u' ⊓ v') := by rw [map_inf, inf_assoc]
      _ = φ m ⊓ v' := by rw [inf_eq_right.mpr (hu'eq.symm.trans_le inf_le_left)]
      _ = (φ m ⊓ v) ⊓ v' := by rw [inf_assoc, inf_eq_right.mpr hle]
      _ = w ⊓ v' := by rw [hmw]
      _ = w := inf_eq_left.mpr hw

/-- Explicit formula for the base open of a restricted slice `φ u' ⊓ v ≤ v` when
`u' ≤ hv.baseOpen`. -/
theorem IsEtaleSlice.baseOpen_antitone_eq {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    {u' : M} (hu' : u' ≤ hv.baseOpen) :
    (hv.antitone (inf_le_right : φ u' ⊓ v ≤ v)).baseOpen = u' := by
  apply (hv.antitone inf_le_right).baseOpen_eq_of_spec inf_le_left
  intro m₁ m₂ hm₁ hm₂ heq
  apply hv.inj_on_baseOpen (hm₁.trans hu') (hm₂.trans hu')
  calc φ m₁ ⊓ v
    _ = φ (m₁ ⊓ u') ⊓ v := by rw [inf_eq_left.mpr hm₁]
    _ = φ m₁ ⊓ (φ u' ⊓ v) := by rw [map_inf, inf_assoc]
    _ = φ m₂ ⊓ (φ u' ⊓ v) := heq
    _ = φ (m₂ ⊓ u') ⊓ v := by rw [map_inf, inf_assoc]
    _ = φ m₂ ⊓ v := by rw [inf_eq_left.mpr hm₂]

/-- Every element `v : E` is an étale slice of a bijective frame homomorphism `φ : FrameHom M E`. -/
theorem IsEtaleSlice.of_bijective {φ : FrameHom M E} (hφ : Function.Bijective φ) (v : E) :
    φ.IsEtaleSlice v := by
  let e : M ≃o E :=
    { toEquiv := Equiv.ofBijective φ hφ
      map_rel_iff' := fun {x y} ↦ by
        change φ x ≤ φ y ↔ x ≤ y
        rw [← inf_eq_left, ← map_inf, hφ.1.eq_iff, inf_eq_left] }
  refine isEtaleSlice_iff_exists_orderIso.mpr
    ⟨e.symm v,
      { toFun := fun m ↦ ⟨e m.1, Set.mem_Iic.mpr (e.le_symm_apply.mp (Set.mem_Iic.mp m.2))⟩
        invFun := fun w ↦ ⟨e.symm w.1, Set.mem_Iic.mpr (e.symm.monotone (Set.mem_Iic.mp w.2))⟩
        left_inv := fun m ↦ Subtype.ext (e.symm_apply_apply m.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
        map_rel_iff' := e.map_rel_iff }, fun m ↦ Subtype.ext ?_⟩
  change φ m ⊓ v = φ (m ⊓ e.symm v)
  rw [map_inf]
  exact congrArg (φ m ⊓ ·) (e.apply_symm_apply v).symm

/-- The top element of `Set.Iic u₀` is a global étale slice of `FrameHom.restrictIic u₀`. -/
theorem isEtaleSlice_restrictIic_top (u₀ : M) : (restrictIic u₀).IsEtaleSlice ⊤ :=
  isEtaleSlice_iff_exists_orderIso.mpr
    ⟨u₀,
      { toFun := fun m ↦ ⟨m, Set.mem_Iic.mpr le_top⟩
        invFun := fun w ↦ w.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl },
      fun m ↦ Subtype.ext (inf_top_eq (restrictIic u₀ m))⟩

/-- A frame homomorphism `φ : FrameHom M E` is a localic local homeomorphism if `E` is covered
(`sSup S = ⊤`) by étale slices of `φ`. -/
def IsLocalHomeomorph (φ : FrameHom M E) : Prop :=
  ∃ S : Set E, sSup S = ⊤ ∧ ∀ v ∈ S, φ.IsEtaleSlice v

/-- Unfolding equation for `FrameHom.IsLocalHomeomorph`. -/
lemma isLocalHomeomorph_def (φ : FrameHom M E) :
    φ.IsLocalHomeomorph = (∃ S : Set E, sSup S = ⊤ ∧ ∀ v ∈ S, φ.IsEtaleSlice v) := rfl

@[simp, grind =]
lemma isLocalHomeomorph_iff {φ : FrameHom M E} :
    φ.IsLocalHomeomorph ↔ ∃ S : Set E, sSup S = ⊤ ∧ ∀ v ∈ S, φ.IsEtaleSlice v := Iff.rfl

/-- `φ : FrameHom M E` is a localic local homeomorphism if and only if the join of all étale slices
of `φ` equals `⊤`. -/
theorem isLocalHomeomorph_iff_sSup_isEtaleSlice {φ : FrameHom M E} :
    φ.IsLocalHomeomorph ↔ sSup {v : E | φ.IsEtaleSlice v} = ⊤ where
  mp h := by
    obtain ⟨_, hS, hslice⟩ := h
    exact top_unique (hS ▸ sSup_le_sSup hslice)
  mpr h := ⟨{v : E | φ.IsEtaleSlice v}, h, fun _ hv ↦ hv⟩

/-- Every bijective frame homomorphism is a localic local homeomorphism. -/
theorem IsLocalHomeomorph.of_bijective {φ : FrameHom M E} (hφ : Function.Bijective φ) :
    φ.IsLocalHomeomorph :=
  ⟨{⊤}, sSup_singleton, fun _ hv ↦ hv ▸ IsEtaleSlice.of_bijective hφ ⊤⟩

/-- Open-restriction homomorphisms `FrameHom.restrictIic u₀` are localic local homeomorphisms. -/
theorem isLocalHomeomorph_restrictIic (u₀ : M) : (restrictIic u₀).IsLocalHomeomorph :=
  ⟨{⊤}, sSup_singleton, fun _ hv ↦ hv ▸ isEtaleSlice_restrictIic_top u₀⟩

end EtaleSlices

section IdAndPiLocalHomeomorph

/-- Every element `v : L` is an étale slice of `FrameHom.id L`. -/
theorem IsEtaleSlice.id {L : Type*} [Order.Frame L] (v : L) : (FrameHom.id L).IsEtaleSlice v :=
  isEtaleSlice_iff_exists_orderIso.mpr ⟨v, OrderIso.refl (Set.Iic v), fun _ ↦ rfl⟩

/-- The identity frame homomorphism `FrameHom.id L` is a localic local homeomorphism. -/
theorem IsLocalHomeomorph.id (L : Type*) [Order.Frame L] :
    (FrameHom.id L).IsLocalHomeomorph :=
  ⟨{⊤}, sSup_singleton, fun _ hv ↦ hv ▸ IsEtaleSlice.id ⊤⟩

/-- Diagonal frame homomorphisms `FrameHom.piConst A L` are localic local homeomorphisms. -/
theorem isLocalHomeomorph_piConst (A : Type*) (L : Type*) [Order.Frame L] :
    (piConst A L).IsLocalHomeomorph := by
  classical
  let singleBot (a : A) (w : L) : A → L := fun b ↦ if b = a then w else ⊥
  refine ⟨Set.range fun a : A ↦ singleBot a ⊤, ?_, ?_⟩
  · ext b
    rw [sSup_apply, Pi.top_apply, eq_top_iff]
    refine le_trans ?_ (le_iSup (fun f : Set.range (fun a : A ↦ singleBot a ⊤) ↦ (f : A → L) b)
      ⟨singleBot b ⊤, ⟨b, rfl⟩⟩)
    simp [singleBot]
  · rintro _ ⟨a, rfl⟩
    refine ⟨⊤, le_top, fun m₁ m₂ _ _ heq ↦ ?_, fun w hw ↦ ⟨w a, le_top, ?_⟩⟩
    · have ha := congrFun heq a
      simpa only [Pi.inf_apply, piConst_apply, singleBot, ↓reduceIte, inf_top_eq] using ha
    · ext b
      by_cases hba : b = a
      · subst hba
        simp [singleBot]
      · have hwb : w b = ⊥ := le_bot_iff.mp ((hw b).trans (by simp [singleBot, hba]))
        simp [singleBot, hba, hwb]

/-- Coordinate projections `FrameHom.piEval A L a` are localic local homeomorphisms. -/
theorem isLocalHomeomorph_piEval (A : Type*) (L : Type*) [Order.Frame L] (a : A) :
    (piEval A L a).IsLocalHomeomorph := by
  classical
  let singleBot (w : L) : A → L := fun b ↦ if b = a then w else ⊥
  refine ⟨{⊤}, sSup_singleton, fun _ hv ↦ hv ▸ ⟨singleBot ⊤, ?_, ?_, ?_⟩⟩
  · simp [singleBot]
  · intro f₁ f₂ hf₁ hf₂ heq
    ext b
    by_cases hba : b = a
    · subst hba
      simpa only [piEval_apply, inf_top_eq] using heq
    · have h₁ : f₁ b = ⊥ := le_bot_iff.mp ((hf₁ b).trans (by simp [singleBot, hba]))
      have h₂ : f₂ b = ⊥ := le_bot_iff.mp ((hf₂ b).trans (by simp [singleBot, hba]))
      rw [h₁, h₂]
  · intro w _
    refine ⟨singleBot w, fun b ↦ ?_, by simp [singleBot]⟩
    by_cases hba : b = a <;> simp [singleBot, hba]

end IdAndPiLocalHomeomorph

section CompLocalHomeomorph

variable {M E F : Type*} [Order.Frame M] [Order.Frame E] [Order.Frame F]

/-- Composition of étale slices: if `hw : ψ.IsEtaleSlice w` and `hv : φ.IsEtaleSlice hw.baseOpen`,
then `(ψ.comp φ).IsEtaleSlice w`. -/
theorem IsEtaleSlice.comp {φ : FrameHom M E} {ψ : FrameHom E F} {w : F}
    (hw : ψ.IsEtaleSlice w) (hv : φ.IsEtaleSlice hw.baseOpen) :
    (ψ.comp φ).IsEtaleSlice w :=
  isEtaleSlice_iff_exists_orderIso.mpr
    ⟨hv.baseOpen, hv.orderIso.trans hw.orderIso, fun m ↦ by
      change restrictIic w (ψ (φ m)) = hw.orderIso (hv.orderIso (restrictIic hv.baseOpen m))
      rw [hw.restrictIic_comp_eq, hv.restrictIic_comp_eq]⟩

/-- Composition of localic local homeomorphisms of frames is a localic local homeomorphism. -/
theorem IsLocalHomeomorph.comp {φ : FrameHom M E} {ψ : FrameHom E F}
    (hψ : ψ.IsLocalHomeomorph) (hφ : φ.IsLocalHomeomorph) :
    (ψ.comp φ).IsLocalHomeomorph := by
  rw [isLocalHomeomorph_iff_sSup_isEtaleSlice] at hψ hφ ⊢
  rw [eq_top_iff, ← hψ]
  refine sSup_le fun w (hw : ψ.IsEtaleSlice w) ↦ ?_
  have hv_cov : hw.baseOpen = ⨆ x ∈ {x : E | φ.IsEtaleSlice x}, hw.baseOpen ⊓ x := by
    rw [← inf_sSup_eq, hφ, inf_top_eq]
  have hw_cov : w = ⨆ x ∈ {x : E | φ.IsEtaleSlice x}, ψ (hw.baseOpen ⊓ x) ⊓ w := by
    calc w
      _ = ψ hw.baseOpen ⊓ w := hw.map_baseOpen_inf_self.symm
      _ = ψ (⨆ x ∈ {x : E | φ.IsEtaleSlice x}, hw.baseOpen ⊓ x) ⊓ w := by
          exact congrArg (· ⊓ w) (congrArg ψ hv_cov)
      _ = ⨆ x ∈ {x : E | φ.IsEtaleSlice x}, ψ (hw.baseOpen ⊓ x) ⊓ w := by
          simp_rw [map_iSup, iSup_inf_eq]
  rw [hw_cov]
  refine iSup₂_le fun x (hx : φ.IsEtaleSlice x) ↦ le_sSup ?_
  have hw' : ψ.IsEtaleSlice (ψ (hw.baseOpen ⊓ x) ⊓ w) := hw.antitone inf_le_right
  have hbase : hw'.baseOpen = hw.baseOpen ⊓ x := hw.baseOpen_antitone_eq inf_le_left
  have hx' : φ.IsEtaleSlice hw'.baseOpen := hx.antitone (hbase.trans_le inf_le_right)
  exact hw'.comp hx'

end CompLocalHomeomorph

end FrameHom

/-! ### Pushout stability in `Frm` and localic local homeomorphisms in `Locale` -/

namespace Frm

/-- Pushouts in `Frm` preserve étale slices: if `IsPushout f g inl inr` in `Frm` and
`hv : g.hom.IsEtaleSlice v`, then `inl.hom.IsEtaleSlice (inr.hom v)`. -/
theorem isEtaleSlice_inr_of_isPushout {M Z E P : Frm.{u}} {f : M ⟶ Z} {g : M ⟶ E}
    {inl : Z ⟶ P} {inr : E ⟶ P} (hP : IsPushout f g inl inr)
    {v : E} (hv : g.hom.IsEtaleSlice v) :
    inl.hom.IsEtaleSlice (inr.hom v) := by
  let u : M := hv.baseOpen
  have hvu' : inr.hom v ≤ inl.hom (f.hom u) := by
    calc inr.hom v
      _ ≤ inr.hom (g.hom u) := OrderHomClass.mono inr.hom hv.le_map_baseOpen
      _ = (g ≫ inr).hom u := rfl
      _ = (f ≫ inl).hom u := congrArg (fun k : M ⟶ P ↦ k.hom u) hP.w.symm
      _ = inl.hom (f.hom u) := rfl
  let α₀ : Z ⟶ Frm.of (Set.Iic (f.hom u)) := Frm.ofHom (FrameHom.restrictIic (f.hom u))
  let β₀ : E ⟶ Frm.of (Set.Iic (f.hom u)) :=
    Frm.ofHom ((FrameHom.liftIic f.hom (le_rfl : f.hom u ≤ f.hom u)).comp hv.invFrameHom)
  have hcomm : f ≫ α₀ = g ≫ β₀ := by
    ext m
    change f.hom m ⊓ f.hom u = f.hom (hv.invFrameHom (g.hom m) : M) ⊓ f.hom u
    rw [hv.invFrameHom_comp_apply, FrameHom.coe_restrictIic_apply, map_inf, inf_assoc, inf_idem]
  let γ₀ : P ⟶ Frm.of (Set.Iic (f.hom u)) := hP.desc α₀ β₀ hcomm
  have hγ_inl : ∀ z : Z, γ₀.hom (inl.hom z) = FrameHom.restrictIic (f.hom u) z := fun z ↦
    congrArg (fun k : Z ⟶ Frm.of (Set.Iic (f.hom u)) ↦ k.hom z) (hP.inl_desc α₀ β₀ hcomm)
  have hγ_inr : ∀ w : E, γ₀.hom (inr.hom w) =
      FrameHom.liftIic f.hom le_rfl (hv.invFrameHom w) := fun w ↦
    congrArg (fun k : E ⟶ Frm.of (Set.Iic (f.hom u)) ↦ k.hom w) (hP.inr_desc α₀ β₀ hcomm)
  have hγ_v : γ₀.hom (inr.hom v) = ⊤ := by
    rw [hγ_inr, hv.invFrameHom_self, map_top]
  let L₁ : P ⟶ Frm.of (Set.Iic (inr.hom v)) := Frm.ofHom (FrameHom.restrictIic (inr.hom v))
  let L₂ : P ⟶ Frm.of (Set.Iic (inr.hom v)) := γ₀ ≫ Frm.ofHom (FrameHom.liftIic inl.hom hvu')
  have hL : L₂ = L₁ := by
    refine hP.hom_ext ?_ ?_
    · ext z
      change inl.hom (γ₀.hom (inl.hom z) : Z) ⊓ inr.hom v = inl.hom z ⊓ inr.hom v
      rw [hγ_inl, FrameHom.coe_restrictIic_apply, map_inf, inf_assoc, inf_eq_right.mpr hvu']
    · ext w
      change inl.hom (γ₀.hom (inr.hom w) : Z) ⊓ inr.hom v = inr.hom w ⊓ inr.hom v
      rw [hγ_inr, FrameHom.coe_liftIic_apply, inf_eq_left.mpr
        (OrderHomClass.mono f.hom (Set.mem_Iic.mp (hv.invFrameHom w).2))]
      have hfg : inl.hom (f.hom (hv.invFrameHom w : M)) =
          inr.hom (g.hom (hv.invFrameHom w : M)) :=
        congrArg (fun k : M ⟶ P ↦ k.hom (hv.invFrameHom w : M)) hP.w
      rw [hfg, ← map_inf, hv.map_coe_invFrameHom_inf, map_inf]
  refine ⟨f.hom u, hvu', ?_, ?_⟩
  · intro z₁ z₂ hz₁ hz₂ heq
    have hval : ∀ {z : Z}, z ≤ f.hom u → (γ₀.hom (inl.hom z ⊓ inr.hom v) : Z) = z := by
      intro z hz
      rw [map_inf, hγ_inl, hγ_v, inf_top_eq, FrameHom.coe_restrictIic_apply, inf_eq_left.mpr hz]
    exact (hval hz₁).symm.trans ((congrArg (fun x : P ↦ (γ₀.hom x : Z)) heq).trans (hval hz₂))
  · intro r hr
    refine ⟨(γ₀.hom r : Z), Set.mem_Iic.mp (γ₀.hom r).2, ?_⟩
    have hr' := congrArg (fun k : P ⟶ Frm.of (Set.Iic (inr.hom v)) ↦ (k.hom r : P)) hL
    dsimp only [L₁, L₂, Frm.hom_comp, FrameHom.comp_apply, Frm.hom_ofHom,
      FrameHom.coe_liftIic_apply, FrameHom.coe_restrictIic_apply] at hr'
    exact hr'.trans (inf_eq_left.mpr hr)

/-- Pushout stability of `FrameHom.IsLocalHomeomorph` along the left cocone leg in `Frm`. -/
theorem isLocalHomeomorph_inl_of_isPushout {M Z E P : Frm.{u}} {f : M ⟶ Z} {g : M ⟶ E}
    {inl : Z ⟶ P} {inr : E ⟶ P} (hP : IsPushout f g inl inr)
    (hg : g.hom.IsLocalHomeomorph) :
    inl.hom.IsLocalHomeomorph := by
  obtain ⟨S, hS, hslice⟩ := hg
  refine ⟨inr.hom '' S, ?_, ?_⟩
  · rw [← map_sSup, hS, map_top]
  · rintro _ ⟨v, hvS, rfl⟩
    exact isEtaleSlice_inr_of_isPushout hP (hslice v hvS)

/-- Pushout stability of `FrameHom.IsLocalHomeomorph` along the right cocone leg in `Frm`. -/
theorem isLocalHomeomorph_inr_of_isPushout {M Z E P : Frm.{u}} {f : M ⟶ Z} {g : M ⟶ E}
    {inl : Z ⟶ P} {inr : E ⟶ P} (hP : IsPushout f g inl inr)
    (hf : f.hom.IsLocalHomeomorph) :
    inr.hom.IsLocalHomeomorph :=
  isLocalHomeomorph_inl_of_isPushout hP.flip hf

end Frm

namespace Locale

/-- Open sublocale inclusion `Locale.of (Set.Iic u₀) ⟶ X` associated to an open `u₀ : X`. -/
def openInclusion (X : Locale.{u}) (u₀ : X) : Locale.of (Set.Iic u₀) ⟶ X :=
  op (Frm.ofHom (FrameHom.restrictIic u₀))

/-- Unfolding equation for `Locale.openInclusion`. -/
lemma openInclusion_def (X : Locale.{u}) (u₀ : X) :
    openInclusion X u₀ = op (Frm.ofHom (FrameHom.restrictIic u₀)) := rfl

/-- Copower codiagonal (fold morphism) `Locale.of (A → X) ⟶ X` of a locale `X` over a set `A`. -/
def copowerCodiagonal (A : Type u) (X : Locale.{u}) : Locale.of (A → X) ⟶ X :=
  op (Frm.ofHom (FrameHom.piConst A X))

/-- Unfolding equation for `Locale.copowerCodiagonal`. -/
lemma copowerCodiagonal_def (A : Type u) (X : Locale.{u}) :
    copowerCodiagonal A X = op (Frm.ofHom (FrameHom.piConst A X)) := rfl

/-- `a`-th copower injection `X ⟶ Locale.of (A → X)` into the copower locale. -/
def copowerIn (A : Type u) (X : Locale.{u}) (a : A) : X ⟶ Locale.of (A → X) :=
  op (Frm.ofHom (FrameHom.piEval A X a))

/-- Unfolding equation for `Locale.copowerIn`. -/
lemma copowerIn_def (A : Type u) (X : Locale.{u}) (a : A) :
    copowerIn A X a = op (Frm.ofHom (FrameHom.piEval A X a)) := rfl

/-- A morphism `f : X ⟶ Y` in `Locale` is a local homeomorphism if its inverse-image frame
homomorphism `f.unop.hom : FrameHom Y X` is covered by étale slices. -/
def IsLocalHomeomorph {X Y : Locale.{u}} (f : X ⟶ Y) : Prop :=
  f.unop.hom.IsLocalHomeomorph

/-- Unfolding equation for `Locale.IsLocalHomeomorph`. -/
lemma isLocalHomeomorph_def {X Y : Locale.{u}} (f : X ⟶ Y) :
    IsLocalHomeomorph f = f.unop.hom.IsLocalHomeomorph := rfl

/-- Unfolding equivalence for `Locale.IsLocalHomeomorph`. -/
@[grind =]
lemma isLocalHomeomorph_iff {X Y : Locale.{u}} {f : X ⟶ Y} :
    IsLocalHomeomorph f ↔ f.unop.hom.IsLocalHomeomorph := Iff.rfl

@[simp, grind =]
lemma isLocalHomeomorph_op_ofHom_iff {M E : Type u} [Order.Frame M] [Order.Frame E]
    (φ : FrameHom M E) :
    IsLocalHomeomorph (op (Frm.ofHom φ) : Locale.of E ⟶ Locale.of M) ↔ φ.IsLocalHomeomorph :=
  Iff.rfl

/-- The identity morphism on any locale is a local homeomorphism. -/
theorem IsLocalHomeomorph.id (X : Locale.{u}) : IsLocalHomeomorph (𝟙 X) :=
  FrameHom.IsLocalHomeomorph.id X

/-- Every isomorphism in `Locale` is a local homeomorphism. -/
theorem IsLocalHomeomorph.of_isIso {X Y : Locale.{u}} (f : X ⟶ Y) [IsIso f] :
    IsLocalHomeomorph f := by
  let e : Y.unop ≅ X.unop := (asIso f).unop
  exact FrameHom.IsLocalHomeomorph.of_bijective
    ⟨fun a b hab ↦ by
        change e.hom a = e.hom b at hab
        simpa only [Frm.inv_hom_apply] using congrArg e.inv hab,
      fun b ↦ ⟨e.inv b, Frm.hom_inv_apply e b⟩⟩

/-- Composition of local homeomorphisms in `Locale` is a local homeomorphism. -/
theorem IsLocalHomeomorph.comp {X Y Z : Locale.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (f ≫ g) :=
  FrameHom.IsLocalHomeomorph.comp hf hg

/-- Local homeomorphisms in `Locale` transfer across commutative squares of isomorphisms. -/
theorem IsLocalHomeomorph.of_arrow_iso {X Y X' Y' : Locale.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (eX : X ≅ X') (eY : Y ≅ Y') (hcomm : f ≫ eY.hom = eX.hom ≫ g)
    (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph g := by
  have hg : g = eX.inv ≫ f ≫ eY.hom := by
    rw [eX.eq_inv_comp, hcomm.symm]
  rw [hg]
  exact (IsLocalHomeomorph.of_isIso eX.inv).comp (hf.comp (IsLocalHomeomorph.of_isIso eY.hom))

/-- Equivalence of `Locale.IsLocalHomeomorph` across a commutative square of isomorphisms. -/
theorem IsLocalHomeomorph.iff_of_arrow_iso {X Y X' Y' : Locale.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (eX : X ≅ X') (eY : Y ≅ Y') (hcomm : f ≫ eY.hom = eX.hom ≫ g) :
    IsLocalHomeomorph f ↔ IsLocalHomeomorph g :=
  ⟨of_arrow_iso eX eY hcomm,
    of_arrow_iso eX.symm eY.symm <| by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, eX.eq_inv_comp,
        hcomm.symm]⟩

@[simp]
theorem IsLocalHomeomorph.iso_comp_iff {X' X Y : Locale.{u}} (e : X' ≅ X) (f : X ⟶ Y) :
    IsLocalHomeomorph (e.hom ≫ f) ↔ IsLocalHomeomorph f :=
  (iff_of_arrow_iso e.symm (Iso.refl Y) (by simp)).symm

@[simp]
theorem IsLocalHomeomorph.comp_iso_iff {X Y Y' : Locale.{u}} (f : X ⟶ Y) (e : Y ≅ Y') :
    IsLocalHomeomorph (f ≫ e.hom) ↔ IsLocalHomeomorph f :=
  (iff_of_arrow_iso (Iso.refl X) e (by simp)).symm

/-- Every open sublocale inclusion `Locale.openInclusion X u₀` is a local homeomorphism. -/
theorem isLocalHomeomorph_openInclusion (X : Locale.{u}) (u₀ : X) :
    IsLocalHomeomorph (openInclusion X u₀) :=
  FrameHom.isLocalHomeomorph_restrictIic u₀

/-- Every copower codiagonal `Locale.copowerCodiagonal A X` is a local homeomorphism. -/
theorem isLocalHomeomorph_copowerCodiagonal (A : Type u) (X : Locale.{u}) :
    IsLocalHomeomorph (copowerCodiagonal A X) :=
  FrameHom.isLocalHomeomorph_piConst A X

/-- Every copower injection `Locale.copowerIn A X a` is a local homeomorphism. -/
theorem isLocalHomeomorph_copowerIn (A : Type u) (X : Locale.{u}) (a : A) :
    IsLocalHomeomorph (copowerIn A X a) :=
  FrameHom.isLocalHomeomorph_piEval A X a

/-- Pullback stability of local homeomorphisms in `Locale`: in a pullback square
`IsPullback fst snd f p`, if `p` is a local homeomorphism then `fst` is a local homeomorphism. -/
theorem IsLocalHomeomorph.of_isPullback {P Z X Y : Locale.{u}}
    {fst : P ⟶ Z} {snd : P ⟶ X} {f : Z ⟶ Y} {p : X ⟶ Y}
    (hpb : IsPullback fst snd f p) (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph fst :=
  Frm.isLocalHomeomorph_inr_of_isPushout hpb.unop hp

/-- Symmetric pullback stability of local homeomorphisms in `Locale`: in a pullback square
`IsPullback fst snd f p`, if `f` is a local homeomorphism then `snd` is a local homeomorphism. -/
theorem IsLocalHomeomorph.of_isPullback_flip {P Z X Y : Locale.{u}}
    {fst : P ⟶ Z} {snd : P ⟶ X} {f : Z ⟶ Y} {p : X ⟶ Y}
    (hpb : IsPullback fst snd f p) (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph snd :=
  Frm.isLocalHomeomorph_inl_of_isPushout hpb.unop hf

/-- In `Locale`, `pullback.fst f p` is a local homeomorphism whenever `p` is a local
homeomorphism. -/
theorem IsLocalHomeomorph.pullback_fst {Z X Y : Locale.{u}} (f : Z ⟶ Y) {p : X ⟶ Y}
    (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph (pullback.fst f p) :=
  IsLocalHomeomorph.of_isPullback (IsPullback.of_hasPullback f p) hp

/-- In `Locale`, `pullback.snd f p` is a local homeomorphism whenever `f` is a local
homeomorphism. -/
theorem IsLocalHomeomorph.pullback_snd {Z X Y : Locale.{u}} {f : Z ⟶ Y} (p : X ⟶ Y)
    (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (pullback.snd f p) :=
  IsLocalHomeomorph.of_isPullback_flip (IsPullback.of_hasPullback f p) hf

end Locale

/-! ### Comparison between `TopCat` and `Locale` local homeomorphisms -/

section TopLocaleComparison

local notation "TopIsLocalHomeomorph" => IsLocalHomeomorph

namespace IsLocalHomeomorph

/-- If a continuous map `p : C(X, Y)` is a topological local homeomorphism, then its open-preimage
frame homomorphism `Opens.comap p` is a localic local homeomorphism. -/
theorem opensComap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p : C(X, Y)} (hp : IsLocalHomeomorph p) :
    (Opens.comap p).IsLocalHomeomorph := by
  refine ⟨Set.range fun x : X ↦ (⟨(hp x).choose.source, (hp x).choose.open_source⟩ : Opens X),
    ?_, ?_⟩
  · exact eq_top_iff.mpr fun x _ ↦ Opens.mem_sSup.mpr ⟨_, ⟨x, rfl⟩, (hp x).choose_spec.1⟩
  · rintro _ ⟨x, rfl⟩
    let e : OpenPartialHomeomorph X Y := (hp x).choose
    have he : ⇑p = ⇑e := (hp x).choose_spec.2
    let V : Opens X := ⟨e.source, e.open_source⟩
    let U : Opens Y := ⟨e.target, e.open_target⟩
    refine ⟨U, fun z hz ↦ ?_, ?_, ?_⟩
    · change p z ∈ e.target
      rw [he]
      exact e.map_source hz
    · intro M₁ M₂ hM₁ hM₂ hMeq
      have hsub : ∀ {A B : Opens Y}, A ≤ U → Opens.comap p A ⊓ V = Opens.comap p B ⊓ V →
          (A : Set Y) ⊆ B := by
        intro A B hAU hAB y hyA
        have hyU : y ∈ e.target := hAU hyA
        have hzV : e.symm y ∈ e.source := e.map_target hyU
        have hpz : p (e.symm y) = y := by rw [he]; exact e.right_inv hyU
        have hzA : e.symm y ∈ ((Opens.comap p A ⊓ V : Opens X) : Set X) :=
          ⟨by change p (e.symm y) ∈ A; rwa [hpz], hzV⟩
        rw [hAB] at hzA
        have hpzB : p (e.symm y) ∈ B := hzA.1
        rwa [hpz] at hpzB
      exact SetLike.coe_injective (Set.Subset.antisymm (hsub hM₁ hMeq) (hsub hM₂ hMeq.symm))
    · intro W hWV
      let M : Opens Y := ⟨e '' W, e.isOpen_image_of_subset_source W.isOpen hWV⟩
      refine ⟨M, ?_, ?_⟩
      · rintro _ ⟨z, hzW, rfl⟩
        exact e.map_source (hWV hzW)
      · ext z
        change (p z ∈ e '' W ∧ z ∈ e.source) ↔ z ∈ W
        rw [he]
        refine ⟨fun ⟨⟨w, hwW, hwz⟩, hzV⟩ ↦ ?_, fun hzW ↦ ⟨⟨z, hzW, rfl⟩, hWV hzW⟩⟩
        exact e.injOn (hWV hwW) hzV hwz ▸ hwW

/-- `topToLocale` sends every topological local homeomorphism in `TopCat` to a localic local
homeomorphism in `Locale`. -/
theorem topToLocale_map {X Y : TopCat.{u}} {p : X ⟶ Y}
    (hp : IsLocalHomeomorph p) :
    Locale.IsLocalHomeomorph (topToLocale.map p) :=
  hp.opensComap

end IsLocalHomeomorph

private noncomputable def liftPointOfSlice {M E : Type*} [Order.Frame M] [Order.Frame E]
    {φ : FrameHom M E} {v : E} (hv : φ.IsEtaleSlice v)
    (ζ : Locale.PT M) (hζ : ζ hv.baseOpen) : Locale.PT E :=
  FrameHom.comp
    { toFun := fun m : Set.Iic hv.baseOpen ↦ ζ m.1
      map_inf' := fun a b ↦ ζ.map_inf' a.1 b.1
      map_top' := eq_true hζ
      map_sSup' := fun T ↦ by
        change ζ (sSup (Subtype.val '' T)) = sSup ((fun m : Set.Iic hv.baseOpen ↦ ζ m.1) '' T)
        rw [map_sSup, Set.image_image] }
    hv.invFrameHom

/-- Every localic local homeomorphism of frames `φ : FrameHom M E` induces a topological local
homeomorphism `η ↦ η.comp φ` between point spectra `Locale.PT E → Locale.PT M`. -/
theorem FrameHom.IsLocalHomeomorph.pt_map {M E : Type*} [Order.Frame M] [Order.Frame E]
    {φ : FrameHom M E} (hφ : φ.IsLocalHomeomorph) :
    TopIsLocalHomeomorph (fun η : Locale.PT E ↦ η.comp φ) := by
  classical
  have hcont : Continuous (fun η : Locale.PT E ↦ η.comp φ) :=
    continuous_def.mpr <| by rintro _ ⟨m, rfl⟩; exact ⟨φ m, rfl⟩
  intro ξ
  obtain ⟨S, hS, hslice⟩ := hφ
  have hξtop : ξ (sSup S) := by
    rw [hS, map_top]
    exact True.intro
  rw [map_sSup, sSup_Prop_eq] at hξtop
  obtain ⟨_, ⟨v, hvS, rfl⟩, hξv⟩ := hξtop
  have hv : φ.IsEtaleSlice v := hslice v hvS
  let u : M := hv.baseOpen
  let src : Set (Locale.PT E) := {η | η v}
  let tgt : Set (Locale.PT M) := {ζ | ζ u}
  have hsrc_open : IsOpen src := ⟨v, rfl⟩
  have htgt_open : IsOpen tgt := ⟨u, rfl⟩
  let invFun : Locale.PT M → Locale.PT E :=
    fun ζ ↦ if hζ : ζ u then liftPointOfSlice hv ζ hζ else ξ
  have hinv : ∀ (ζ : Locale.PT M) (hζ : ζ u), invFun ζ = liftPointOfSlice hv ζ hζ :=
    fun _ hζ ↦ dite_eq_left_of_eq_true (eq_true hζ)
  refine ⟨{
    toFun := fun η : Locale.PT E ↦ η.comp φ
    invFun := invFun
    source := src
    target := tgt
    map_source' := fun η hη ↦ by
      have hle : η v → η (φ u) := OrderHomClass.mono η hv.le_map_baseOpen
      exact hle hη
    map_target' := fun ζ hζ ↦ by
      change (invFun ζ) v
      rw [hinv ζ hζ]
      change ζ (hv.invFrameHom v : M)
      rw [hv.invFrameHom_self]
      exact hζ
    left_inv' := fun η hη ↦ by
      have hle : η v → η (φ u) := OrderHomClass.mono η hv.le_map_baseOpen
      have hζ : (η.comp φ) u := hle hη
      rw [hinv (η.comp φ) hζ]
      ext w
      change η (φ (hv.invFrameHom w : M)) ↔ η w
      have h1 : η (φ (hv.invFrameHom w : M)) ↔ η (φ (hv.invFrameHom w : M) ⊓ v) := by
        rw [map_inf]
        exact ⟨fun h ↦ ⟨h, hη⟩, fun h ↦ h.1⟩
      have h2 : η (w ⊓ v) ↔ η w := by
        rw [map_inf]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hη⟩⟩
      exact h1.trans ((Eq.to_iff (congrArg η (hv.map_coe_invFrameHom_inf w))).trans h2)
    right_inv' := fun ζ hζ ↦ by
      rw [hinv ζ hζ]
      ext m
      change ζ ((hv.invFrameHom (φ m) : Set.Iic u) : M) ↔ ζ m
      rw [hv.invFrameHom_comp_apply, FrameHom.coe_restrictIic_apply, map_inf]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hζ⟩⟩
    open_source := hsrc_open
    open_target := htgt_open
    continuousOn_toFun := hcont.continuousOn
    continuousOn_invFun := (continuousOn_open_iff htgt_open).mpr fun T hT ↦ by
      obtain ⟨w, rfl⟩ := (Locale.PT.isOpen_iff E T).mp hT
      refine ⟨u ⊓ (hv.invFrameHom w : M), Set.ext fun ζ ↦ ?_⟩
      change ζ (u ⊓ (hv.invFrameHom w : M)) ↔ ζ u ∧ (invFun ζ) w
      rw [map_inf]
      exact ⟨fun ⟨hζ, hζw⟩ ↦ ⟨hζ, by rw [hinv ζ hζ]; exact hζw⟩,
        fun ⟨hζ, hζinv⟩ ↦ ⟨hζ, by rwa [hinv ζ hζ] at hζinv⟩⟩ }, hξv, rfl⟩

/-- `Locale.pt` sends every localic local homeomorphism in `Locale` to a topological local
homeomorphism in `TopCat`. -/
theorem Locale.IsLocalHomeomorph.pt_map {X Y : Locale.{u}} {f : X ⟶ Y}
    (hf : Locale.IsLocalHomeomorph f) :
    TopIsLocalHomeomorph (Locale.pt.map f) :=
  FrameHom.IsLocalHomeomorph.pt_map hf

/-- Between sober (`T₀` and quasi-sober) topological spaces, `p : X ⟶ Y` is a topological local
homeomorphism if and only if `topToLocale.map p` is a localic local homeomorphism. -/
theorem TopCat.isLocalHomeomorph_topToLocale_map_iff {X Y : TopCat.{u}}
    [T0Space X] [QuasiSober X] [T0Space Y] [QuasiSober Y] (p : X ⟶ Y) :
    Locale.IsLocalHomeomorph (topToLocale.map p) ↔ IsLocalHomeomorph p where
  mp hp := by
    have hpt : IsLocalHomeomorph (Locale.pt.map (topToLocale.map p)) := hp.pt_map
    have hconj : ⇑p = ⇑(Locale.homeomorphPTOpens Y).symm ∘
        ⇑(Locale.pt.map (topToLocale.map p)) ∘ ⇑(Locale.homeomorphPTOpens X) := by
      ext x
      have hunit : (Locale.pt.map (topToLocale.map p) (Locale.homeomorphPTOpens X x) :
          Locale.PT (Opens Y)) = Locale.homeomorphPTOpens Y (p x) :=
        FrameHom.ext fun _ ↦ rfl
      exact ((Locale.homeomorphPTOpens Y).symm_apply_apply (p x)).symm.trans
        (congrArg (Locale.homeomorphPTOpens Y).symm hunit.symm)
    rw [hconj]
    exact (Locale.homeomorphPTOpens Y).symm.isLocalHomeomorph.comp
      (hpt.comp (Locale.homeomorphPTOpens X).isLocalHomeomorph)
  mpr hp := hp.topToLocale_map

end TopLocaleComparison

/-! ### Preservation of pullbacks along local homeomorphisms by `topToLocale` -/

namespace TopCat

section PullbackPreservation

private abbrev EtaleChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y) :=
  { e : OpenPartialHomeomorph X Y // Set.EqOn p e e.source }

private def chartSourceOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (c : EtaleChart p) : Opens X :=
  ⟨c.1.source, c.1.open_source⟩

private def chartTargetOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (c : EtaleChart p) : Opens Y :=
  ⟨c.1.target, c.1.open_target⟩

private def chartInter {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (c₁ c₂ : EtaleChart p) : EtaleChart p :=
  ⟨c₁.1.restrOpen c₂.1.source c₂.1.open_source, fun _ hx ↦ c₁.2 hx.1⟩

private def chartSection {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (c : EtaleChart p) :
    C(Opens.comap f.hom (chartTargetOpen c), { q : Z × X // f q.1 = p q.2 }) where
  toFun t := ⟨(t.1, c.1.symm (f t.1)),
    ((c.2 (c.1.map_target t.2)).trans (c.1.right_inv t.2)).symm⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
    exact c.1.continuousOn_invFun.comp_continuous
      (f.hom.continuous.comp continuous_subtype_val) fun t ↦ t.2

private def chartSliceZ {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (c : EtaleChart p)
    (W : Opens { q : Z × X // f q.1 = p q.2 }) : Opens Z where
  carrier := { z : Z | ∃ hz : f z ∈ c.1.target,
    chartSection f c ⟨z, hz⟩ ∈ W }
  is_open' := by
    let O_Z : Opens Z := Opens.comap f.hom (chartTargetOpen c)
    have hpre : IsOpen ((chartSection f c) ⁻¹' (W : Set { q : Z × X // f q.1 = p q.2 })) :=
      W.isOpen.preimage (chartSection f c).continuous
    have himg : IsOpen ((Subtype.val : O_Z → Z) ''
        ((chartSection f c) ⁻¹' (W : Set { q : Z × X // f q.1 = p q.2 }))) :=
      O_Z.isOpen.isOpenMap_subtype_val _ hpre
    convert himg using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, SetLike.mem_coe, Subtype.exists]
    exact ⟨fun ⟨hz, hw⟩ ↦ ⟨z, hz, hw, rfl⟩, fun ⟨_, hz, hw, heq⟩ ↦ heq ▸ ⟨hz, hw⟩⟩

private lemma chartSliceZ_top {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (c : EtaleChart p) :
    chartSliceZ f c ⊤ = Opens.comap f.hom (chartTargetOpen c) := by
  ext z
  simp [chartSliceZ, chartTargetOpen]

private lemma chartSliceZ_inf {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (c : EtaleChart p)
    (W₁ W₂ : Opens { q : Z × X // f q.1 = p q.2 }) :
    chartSliceZ f c (W₁ ⊓ W₂) = chartSliceZ f c W₁ ⊓ chartSliceZ f c W₂ := by
  ext z
  change (∃ hz, chartSection f c ⟨z, hz⟩ ∈ W₁ ∧ chartSection f c ⟨z, hz⟩ ∈ W₂) ↔
    (∃ hz, chartSection f c ⟨z, hz⟩ ∈ W₁) ∧ (∃ hz, chartSection f c ⟨z, hz⟩ ∈ W₂)
  exact ⟨fun ⟨hz, h₁, h₂⟩ ↦ ⟨⟨hz, h₁⟩, ⟨hz, h₂⟩⟩, fun ⟨⟨hz, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hz, h₁, h₂⟩⟩

private lemma chartSliceZ_sSup {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (c : EtaleChart p)
    (S : Set (Opens { q : Z × X // f q.1 = p q.2 })) :
    chartSliceZ f c (sSup S) = ⨆ W ∈ S, chartSliceZ f c W := by
  refine le_antisymm (fun z ⟨hz, hW⟩ ↦ ?_) (iSup₂_le fun W hWS z ⟨hz, hW⟩ ↦
    ⟨hz, Opens.mem_sSup.mpr ⟨W, hWS, hW⟩⟩)
  obtain ⟨W, hWS, hW'⟩ := Opens.mem_sSup.mp hW
  exact Opens.mem_iSup.mpr ⟨W, Opens.mem_iSup.mpr ⟨hWS, hz, hW'⟩⟩

private lemma chartSliceZ_decomp {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (c : EtaleChart p)
    (W : Opens { q : Z × X // f q.1 = p q.2 }) :
    W ⊓ Opens.comap (pullbackSnd f p).hom (chartSourceOpen c) =
      Opens.comap (pullbackFst f p).hom (chartSliceZ f c W) ⊓
        Opens.comap (pullbackSnd f p).hom (chartSourceOpen c) := by
  ext ⟨⟨z, x⟩, hzx⟩
  change (_ ∈ W ∧ x ∈ c.1.source) ↔ ((∃ hz : f z ∈ c.1.target,
    chartSection f c ⟨z, hz⟩ ∈ W) ∧ x ∈ c.1.source)
  refine ⟨fun ⟨hqW, hx⟩ ↦ ⟨?_, hx⟩, fun ⟨⟨hz, hσ⟩, hx⟩ ↦ ⟨?_, hx⟩⟩
  · have hpx : f z = c.1 x := hzx.trans (c.2 hx)
    have hz : f z ∈ c.1.target := hpx ▸ c.1.map_source hx
    refine ⟨hz, ?_⟩
    have hsymm : c.1.symm (f z) = x := by rw [hpx, c.1.left_inv hx]
    have hqeq : chartSection f c ⟨z, hz⟩ = ⟨(z, x), hzx⟩ :=
      Subtype.ext (Prod.ext rfl hsymm)
    rwa [hqeq]
  · have hpx : f z = c.1 x := hzx.trans (c.2 hx)
    have hsymm : c.1.symm (f z) = x := by rw [hpx, c.1.left_inv hx]
    have hqeq : chartSection f c ⟨z, hz⟩ = ⟨(z, x), hzx⟩ :=
      Subtype.ext (Prod.ext rfl hsymm)
    rwa [← hqeq]

private lemma iSup_chartSourceOpen_eq_top {X Y : TopCat.{u}} {p : X ⟶ Y}
    (hp : IsLocalHomeomorph p) :
    ⨆ c : EtaleChart p, chartSourceOpen c = ⊤ := by
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion, Opens.coe_top, Set.mem_univ, iff_true]
  obtain ⟨e, hxe, he⟩ := hp x
  exact ⟨⟨e, fun z _ ↦ congrFun he z⟩, hxe⟩

private def pullbackFrameDesc {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y}
    (hp : IsLocalHomeomorph p) {L : Type u} [Order.Frame L]
    (α : FrameHom (Opens Z) L) (β : FrameHom (Opens X) L)
    (hcomm : ∀ U : Opens Y, α (Opens.comap f.hom U) = β (Opens.comap p.hom U)) :
    FrameHom (Opens { q : Z × X // f q.1 = p q.2 }) L where
  toFun W := ⨆ c : EtaleChart p, α (chartSliceZ f c W) ⊓ β (chartSourceOpen c)
  map_top' := by
    have hterm : ∀ c : EtaleChart p,
        α (chartSliceZ f c ⊤) ⊓ β (chartSourceOpen c) = β (chartSourceOpen c) := fun c ↦ by
      rw [chartSliceZ_top, hcomm, ← map_inf]
      congr 1
      ext x
      change (p x ∈ c.1.target ∧ x ∈ c.1.source) ↔ x ∈ c.1.source
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(c.2 hx).symm ▸ c.1.map_source hx, hx⟩⟩
    simp_rw [hterm, ← map_iSup, iSup_chartSourceOpen_eq_top hp, map_top]
  map_sSup' S := by
    simp_rw [chartSliceZ_sSup, map_iSup, iSup_inf_eq, sSup_image]
    rw [iSup_comm]
    exact iSup_congr fun W ↦ iSup_comm
  map_inf' W₁ W₂ := by
    refine le_antisymm ?_ ?_
    · refine le_inf (iSup_mono fun c ↦ inf_le_inf_right _ ?_)
        (iSup_mono fun c ↦ inf_le_inf_right _ ?_)
      · rw [chartSliceZ_inf]; exact OrderHomClass.mono α inf_le_left
      · rw [chartSliceZ_inf]; exact OrderHomClass.mono α inf_le_right
    · rw [iSup_inf_eq]
      refine iSup_le fun c₁ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun c₂ ↦ ?_
      let c₁₂ : EtaleChart p := chartInter c₁ c₂
      have hV₁₂ : chartSourceOpen c₁₂ = chartSourceOpen c₁ ⊓ chartSourceOpen c₂ := rfl
      have hβU : β (chartSourceOpen c₁₂) =
          α (Opens.comap f.hom (chartTargetOpen c₁₂)) ⊓ β (chartSourceOpen c₁₂) := by
        rw [hcomm, ← map_inf]
        congr 1
        ext x
        change x ∈ c₁₂.1.source ↔ p x ∈ c₁₂.1.target ∧ x ∈ c₁₂.1.source
        exact ⟨fun hx ↦ ⟨(c₁₂.2 hx).symm ▸ c₁₂.1.map_source hx, hx⟩, fun h ↦ h.2⟩
      have hZ₁₂ : chartSliceZ f c₁ W₁ ⊓ chartSliceZ f c₂ W₂ ⊓
          Opens.comap f.hom (chartTargetOpen c₁₂) ≤ chartSliceZ f c₁₂ (W₁ ⊓ W₂) := by
        rintro z ⟨⟨⟨hz₁, hW₁⟩, ⟨hz₂, hW₂⟩⟩, hz₁₂⟩
        refine ⟨hz₁₂, ?_, ?_⟩
        · have hsec₁ : chartSection f c₁₂ ⟨z, hz₁₂⟩ = chartSection f c₁ ⟨z, hz₁⟩ :=
            Subtype.ext (Prod.ext rfl rfl)
          rwa [hsec₁]
        · have hx₁₂ : c₁.1.symm (f z) ∈ c₁₂.1.source := c₁₂.1.map_target hz₁₂
          have hx₁ : c₁.1.symm (f z) ∈ c₁.1.source := hx₁₂.1
          have hx₂ : c₁.1.symm (f z) ∈ c₂.1.source := hx₁₂.2
          have hc₂x : c₂.1 (c₁.1.symm (f z)) = f z := by
            rw [← c₂.2 hx₂, c₁.2 hx₁, c₁.1.right_inv hz₁]
          have hsymm₂ : c₂.1.symm (f z) = c₁.1.symm (f z) := by
            rw [← hc₂x, c₂.1.left_inv hx₂]; rw [hc₂x]
          have hsec₂ : chartSection f c₁₂ ⟨z, hz₁₂⟩ = chartSection f c₂ ⟨z, hz₂⟩ :=
            Subtype.ext (Prod.ext rfl hsymm₂.symm)
          rwa [hsec₂]
      calc (α (chartSliceZ f c₁ W₁) ⊓ β (chartSourceOpen c₁)) ⊓
            (α (chartSliceZ f c₂ W₂) ⊓ β (chartSourceOpen c₂))
        _ = α (chartSliceZ f c₁ W₁ ⊓ chartSliceZ f c₂ W₂) ⊓ β (chartSourceOpen c₁₂) := by
            rw [hV₁₂, map_inf, map_inf]
            ac_rfl
        _ = α (chartSliceZ f c₁ W₁ ⊓ chartSliceZ f c₂ W₂) ⊓
              (α (Opens.comap f.hom (chartTargetOpen c₁₂)) ⊓ β (chartSourceOpen c₁₂)) :=
            congrArg (α (chartSliceZ f c₁ W₁ ⊓ chartSliceZ f c₂ W₂) ⊓ ·) hβU
        _ = α (chartSliceZ f c₁ W₁ ⊓ chartSliceZ f c₂ W₂ ⊓
              Opens.comap f.hom (chartTargetOpen c₁₂)) ⊓ β (chartSourceOpen c₁₂) := by
            rw [← inf_assoc, ← map_inf]
        _ ≤ α (chartSliceZ f c₁₂ (W₁ ⊓ W₂)) ⊓ β (chartSourceOpen c₁₂) :=
            inf_le_inf_right _ (OrderHomClass.mono α hZ₁₂)
        _ ≤ ⨆ c : EtaleChart p, α (chartSliceZ f c (W₁ ⊓ W₂)) ⊓ β (chartSourceOpen c) :=
            le_iSup (fun c : EtaleChart p ↦
              α (chartSliceZ f c (W₁ ⊓ W₂)) ⊓ β (chartSourceOpen c)) c₁₂

private lemma isPushout_opens_pullbackSubtype {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y}
    (hp : IsLocalHomeomorph p) :
    IsPushout (Frm.ofHom (Opens.comap p.hom)) (Frm.ofHom (Opens.comap f.hom))
      (Frm.ofHom (Opens.comap (pullbackSnd f p).hom))
      (Frm.ofHom (Opens.comap (pullbackFst f p).hom)) := by
  have hw : Frm.ofHom (Opens.comap p.hom) ≫ Frm.ofHom (Opens.comap (pullbackSnd f p).hom) =
      Frm.ofHom (Opens.comap f.hom) ≫ Frm.ofHom (Opens.comap (pullbackFst f p).hom) := by
    ext U ⟨⟨z, x⟩, hzx⟩
    change p x ∈ U ↔ f z ∈ U
    rw [hzx]
  refine IsPushout.of_isColimit' ⟨hw⟩ <| PushoutCocone.isColimitAux' _ fun s ↦ ?_
  have hcomm : ∀ U : Opens Y, s.inr.hom (Opens.comap f.hom U) =
      s.inl.hom (Opens.comap p.hom U) := fun U ↦
    congrArg (fun k : Frm.of (Opens Y) ⟶ s.pt ↦ k.hom U) s.condition.symm
  let γ : Frm.of (Opens { q : Z × X // f q.1 = p q.2 }) ⟶ s.pt :=
    Frm.ofHom (pullbackFrameDesc f hp s.inr.hom s.inl.hom hcomm)
  refine ⟨γ, ?_, ?_, ?_⟩
  · ext B
    change ⨆ c : EtaleChart p,
      s.inr.hom (chartSliceZ f c (Opens.comap (pullbackSnd f p).hom B)) ⊓
        s.inl.hom (chartSourceOpen c) = s.inl.hom B
    have hterm : ∀ c : EtaleChart p,
        s.inr.hom (chartSliceZ f c (Opens.comap (pullbackSnd f p).hom B)) ⊓
          s.inl.hom (chartSourceOpen c) = s.inl.hom (B ⊓ chartSourceOpen c) := fun c ↦ by
      let M_c : Opens Y := ⟨c.1 '' ((B : Set X) ∩ c.1.source),
        c.1.isOpen_image_of_subset_source (B.isOpen.inter c.1.open_source) Set.inter_subset_right⟩
      have hZB : chartSliceZ f c (Opens.comap (pullbackSnd f p).hom B) =
          Opens.comap f.hom M_c := by
        ext z
        change (∃ hz : f z ∈ c.1.target, c.1.symm (f z) ∈ B) ↔
          f z ∈ c.1 '' ((B : Set X) ∩ c.1.source)
        refine ⟨fun ⟨hz, hB⟩ ↦ ⟨c.1.symm (f z), ⟨hB, c.1.map_target hz⟩, c.1.right_inv hz⟩, ?_⟩
        rintro ⟨x, ⟨hxB, hxsrc⟩, hxe⟩
        refine ⟨hxe ▸ c.1.map_source hxsrc, ?_⟩
        rw [← hxe, c.1.left_inv hxsrc]
        exact hxB
      have hXB : Opens.comap p.hom M_c ⊓ chartSourceOpen c = B ⊓ chartSourceOpen c := by
        ext x
        change (p x ∈ c.1 '' ((B : Set X) ∩ c.1.source) ∧ x ∈ c.1.source) ↔
          (x ∈ B ∧ x ∈ c.1.source)
        refine ⟨fun ⟨⟨x', ⟨hx'B, hx'src⟩, hx'eq⟩, hxsrc⟩ ↦ ⟨?_, hxsrc⟩,
          fun ⟨hxB, hxsrc⟩ ↦ ⟨⟨x, ⟨hxB, hxsrc⟩, (c.2 hxsrc).symm⟩, hxsrc⟩⟩
        have hce : c.1 x' = c.1 x := hx'eq.trans (c.2 hxsrc)
        exact c.1.injOn hx'src hxsrc hce ▸ hx'B
      rw [hZB, hcomm, ← map_inf, hXB]
    simp_rw [hterm, ← map_iSup, ← inf_iSup_eq, iSup_chartSourceOpen_eq_top hp, inf_top_eq]
  · ext A
    change ⨆ c : EtaleChart p,
      s.inr.hom (chartSliceZ f c (Opens.comap (pullbackFst f p).hom A)) ⊓
        s.inl.hom (chartSourceOpen c) = s.inr.hom A
    have hZA : ∀ c : EtaleChart p,
        chartSliceZ f c (Opens.comap (pullbackFst f p).hom A) = A ⊓ chartSliceZ f c ⊤ := by
      intro c
      ext z
      change (∃ hz : f z ∈ c.1.target, z ∈ A) ↔ z ∈ A ∧ (∃ _ : f z ∈ c.1.target, True)
      exact ⟨fun ⟨hz, hzA⟩ ↦ ⟨hzA, hz, True.intro⟩, fun ⟨hzA, hz, _⟩ ↦ ⟨hz, hzA⟩⟩
    simp_rw [hZA, map_inf, inf_assoc, ← inf_iSup_eq]
    change s.inr.hom A ⊓ γ.hom ⊤ = s.inr.hom A
    rw [map_top, inf_top_eq]
  · intro m hm_inl hm_inr
    ext W
    have hW : W = ⨆ c : EtaleChart p,
        Opens.comap (pullbackFst f p).hom (chartSliceZ f c W) ⊓
          Opens.comap (pullbackSnd f p).hom (chartSourceOpen c) := by
      calc W
        _ = W ⊓ Opens.comap (pullbackSnd f p).hom (⨆ c : EtaleChart p, chartSourceOpen c) := by
            rw [iSup_chartSourceOpen_eq_top hp, map_top, inf_top_eq]
        _ = ⨆ c : EtaleChart p, W ⊓ Opens.comap (pullbackSnd f p).hom (chartSourceOpen c) := by
            rw [map_iSup, inf_iSup_eq]
        _ = ⨆ c : EtaleChart p,
              Opens.comap (pullbackFst f p).hom (chartSliceZ f c W) ⊓
                Opens.comap (pullbackSnd f p).hom (chartSourceOpen c) :=
            iSup_congr fun c ↦ chartSliceZ_decomp f c W
    have hm_inl' : ∀ B : Opens X,
        m.hom (Opens.comap (pullbackSnd f p).hom B) = s.inl.hom B := fun B ↦
      congrArg (fun k : Frm.of (Opens X) ⟶ s.pt ↦ k.hom B) hm_inl
    have hm_inr' : ∀ A : Opens Z,
        m.hom (Opens.comap (pullbackFst f p).hom A) = s.inr.hom A := fun A ↦
      congrArg (fun k : Frm.of (Opens Z) ⟶ s.pt ↦ k.hom A) hm_inr
    conv_lhs => rw [hW]
    rw [map_iSup]
    refine iSup_congr fun c ↦ ?_
    rw [map_inf, hm_inr', hm_inl']

/-- `topToLocale : TopCat.{u} ⥤ Locale.{u}` preserves the limit of `cospan f p` whenever `p` is a
topological local homeomorphism. -/
theorem preservesLimit_cospan_topToLocale_of_isLocalHomeomorph
    {Z X Y : TopCat.{u}} (f : Z ⟶ Y) {p : X ⟶ Y} (hp : IsLocalHomeomorph p) :
    PreservesLimit (cospan f p) topToLocale :=
  (IsPullback.of_isLimit (pullbackConeIsLimit f p)).preservesLimit_cospan_iff.mpr
    (IsPushout.unop_iff.mp (isPushout_opens_pullbackSubtype f hp))

/-- `topToLocale : TopCat.{u} ⥤ Locale.{u}` preserves the limit of `cospan f p` whenever `f` is a
topological local homeomorphism. -/
theorem preservesLimit_cospan_topToLocale_of_isLocalHomeomorph_left
    {Z X Y : TopCat.{u}} {f : Z ⟶ Y} (p : X ⟶ Y) (hf : IsLocalHomeomorph f) :
    PreservesLimit (cospan f p) topToLocale :=
  (IsPullback.of_isLimit (pullbackConeIsLimit p f)).flip.preservesLimit_cospan_iff.mpr
    (IsPushout.unop_iff.mp (isPushout_opens_pullbackSubtype p hf)).flip

/-- `topToLocale : TopCat.{u} ⥤ Locale.{u}` preserves pullbacks along topological local
homeomorphisms in the right leg. -/
theorem isPullback_topToLocale_of_isLocalHomeomorph
    {P Z X Y : TopCat.{u}} {fst : P ⟶ Z} {snd : P ⟶ X} {f : Z ⟶ Y} {p : X ⟶ Y}
    (hpb : IsPullback fst snd f p) (hp : IsLocalHomeomorph p) :
    IsPullback (topToLocale.map fst) (topToLocale.map snd)
      (topToLocale.map f) (topToLocale.map p) := by
  have hpres := preservesLimit_cospan_topToLocale_of_isLocalHomeomorph f hp
  exact hpb.map topToLocale

/-- `topToLocale : TopCat.{u} ⥤ Locale.{u}` preserves pullbacks along topological local
homeomorphisms in the left leg. -/
theorem isPullback_topToLocale_of_isLocalHomeomorph_left
    {P Z X Y : TopCat.{u}} {fst : P ⟶ Z} {snd : P ⟶ X} {f : Z ⟶ Y} {p : X ⟶ Y}
    (hpb : IsPullback fst snd f p) (hf : IsLocalHomeomorph f) :
    IsPullback (topToLocale.map fst) (topToLocale.map snd)
      (topToLocale.map f) (topToLocale.map p) := by
  have hpres := preservesLimit_cospan_topToLocale_of_isLocalHomeomorph_left p hf
  exact hpb.map topToLocale

end PullbackPreservation

/-! ### Concrete positive, negative, and sobriety-sharpness witnesses -/

section Witnesses

/-- Two-sheeted trivial covering morphism `TopCat.of (Bool × ℚ) ⟶ TopCat.of ℚ` projecting onto the
second coordinate. -/
def boolProdRatSnd : TopCat.of (Bool × ℚ) ⟶ TopCat.of ℚ :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- Unfolding equation for `TopCat.boolProdRatSnd`. -/
lemma boolProdRatSnd_def :
    boolProdRatSnd = TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ := rfl

@[simp, grind =]
lemma boolProdRatSnd_apply (x : Bool × ℚ) : boolProdRatSnd x = x.2 := rfl

/-- `TopCat.boolProdRatSnd` is not injective. -/
theorem not_injective_boolProdRatSnd : ¬ Function.Injective boolProdRatSnd := by
  intro hinj
  have heq : ((true, (0 : ℚ)) : Bool × ℚ) = (false, (0 : ℚ)) := hinj rfl
  exact Bool.false_ne_true (congrArg Prod.fst heq).symm

/-- `TopCat.boolProdRatSnd` is a non-injective topological local homeomorphism. -/
theorem isLocalHomeomorph_boolProdRatSnd : IsLocalHomeomorph boolProdRatSnd := by
  refine IsLocalHomeomorph.mk boolProdRatSnd fun ⟨b, q⟩ ↦ ?_
  refine ⟨{
    toFun := Prod.snd
    invFun := fun r ↦ (b, r)
    source := {b} ×ˢ Set.univ
    target := Set.univ
    map_source' := fun _ _ ↦ Set.mem_univ _
    map_target' := fun _ _ ↦ ⟨Set.mem_singleton b, Set.mem_univ _⟩
    left_inv' := fun ⟨b', _⟩ ⟨hb', _⟩ ↦ Prod.ext (Set.mem_singleton_iff.mp hb').symm rfl
    right_inv' := fun _ _ ↦ rfl
    open_source := (isOpen_discrete {b}).prod isOpen_univ
    open_target := isOpen_univ
    continuousOn_toFun := continuous_snd.continuousOn
    continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn },
    ⟨Set.mem_singleton b, Set.mem_univ q⟩, fun _ _ ↦ rfl⟩

/-- `topToLocale.map TopCat.boolProdRatSnd` is a non-isomorphic localic local homeomorphism. -/
theorem isLocalHomeomorph_topToLocale_boolProdRatSnd :
    Locale.IsLocalHomeomorph (topToLocale.map boolProdRatSnd) :=
  isLocalHomeomorph_boolProdRatSnd.topToLocale_map

/-- Constant morphism `TopCat.of ℚ ⟶ TopCat.of PUnit`. -/
def ratToPUnit : TopCat.of ℚ ⟶ TopCat.of PUnit :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- Unfolding equation for `TopCat.ratToPUnit`. -/
lemma ratToPUnit_def :
    ratToPUnit = TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ := rfl

@[simp, grind =]
lemma ratToPUnit_apply (q : ℚ) : ratToPUnit q = PUnit.unit := rfl

/-- `topToLocale.map TopCat.ratToPUnit` is not a localic local homeomorphism. -/
theorem not_isLocalHomeomorph_topToLocale_ratToPUnit :
    ¬ Locale.IsLocalHomeomorph (topToLocale.map ratToPUnit) := by
  change ¬ (Opens.comap ratToPUnit.hom).IsLocalHomeomorph
  rintro ⟨S, hS, hslice⟩
  have h0 : (0 : ℚ) ∈ (sSup S : Opens ℚ) := by
    rw [hS]
    exact Set.mem_univ 0
  rw [Opens.mem_sSup] at h0
  obtain ⟨V, hVS, h0V⟩ := h0
  obtain ⟨a, b, ⟨ha, hb⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp (V.isOpen.mem_nhds h0V)
  let q : ℚ := b / 2
  have hq0 : 0 < q := half_pos hb
  have hqV : q ∈ V := hIoo ⟨ha.trans hq0, half_lt_self hb⟩
  let W₁ : Opens ℚ := V ⊓ ⟨{(0 : ℚ)}ᶜ, isOpen_compl_singleton⟩
  have hW₁_le : W₁ ≤ V := inf_le_left
  obtain ⟨M, _, hMW⟩ := (hslice V hVS).exists_on_baseOpen hW₁_le
  by_cases hM : PUnit.unit ∈ M
  · have hMtop : Opens.comap ratToPUnit.hom M = ⊤ := by
      ext r
      exact ⟨fun _ ↦ True.intro, fun _ ↦ hM⟩
    rw [hMtop, top_inf_eq] at hMW
    have h0W₁ : (0 : ℚ) ∈ W₁ := hMW ▸ h0V
    exact h0W₁.2 (Set.mem_singleton 0)
  · have hMbot : Opens.comap ratToPUnit.hom M = ⊥ := by
      ext r
      exact ⟨fun hr ↦ (hM hr).elim, False.elim⟩
    rw [hMbot, bot_inf_eq] at hMW
    have hqW₁ : q ∈ W₁ := ⟨hqV, ne_of_gt hq0⟩
    rw [← hMW] at hqW₁
    exact hqW₁

/-- Constant morphism from the indiscrete two-point space `WithTopology Bool ⊤` to `PUnit`,
witnessing sharpness of the sobriety (`T₀`) hypothesis in
`TopCat.isLocalHomeomorph_topToLocale_map_iff`. -/
def indiscreteBoolToPUnit : TopCat.of (WithTopology Bool ⊤) ⟶ TopCat.of PUnit :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- Unfolding equation for `TopCat.indiscreteBoolToPUnit`. -/
lemma indiscreteBoolToPUnit_def :
    indiscreteBoolToPUnit = TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ := rfl

@[simp, grind =]
lemma indiscreteBoolToPUnit_apply (x : WithTopology Bool ⊤) :
    indiscreteBoolToPUnit x = PUnit.unit := rfl

/-- `topToLocale.map TopCat.indiscreteBoolToPUnit` is a localic local homeomorphism because
`Opens.comap` is bijective between the two-element open frames. -/
theorem isLocalHomeomorph_topToLocale_indiscreteBoolToPUnit :
    Locale.IsLocalHomeomorph (topToLocale.map indiscreteBoolToPUnit) := by
  change (Opens.comap indiscreteBoolToPUnit.hom).IsLocalHomeomorph
  refine FrameHom.IsLocalHomeomorph.of_bijective ⟨?_, ?_⟩
  · intro U₁ U₂ hU
    ext ⟨⟩
    exact SetLike.ext_iff.mp hU (WithTopology.toTopology ⊤ true)
  · intro W
    rcases (IndiscreteTopology.isOpen_iff _).mp W.isOpen with hW | hW
    · exact ⟨⊥, SetLike.coe_injective hW.symm⟩
    · exact ⟨⊤, SetLike.coe_injective hW.symm⟩

/-- `TopCat.indiscreteBoolToPUnit` is not a topological local homeomorphism because `PUnit` is
discrete whereas `WithTopology Bool ⊤` is indiscrete on two distinct points. -/
theorem not_isLocalHomeomorph_indiscreteBoolToPUnit :
    ¬ IsLocalHomeomorph indiscreteBoolToPUnit := by
  intro hp
  let _ : DiscreteTopology (WithTopology Bool ⊤) := hp.comap_discreteTopology
  have hopen : IsOpen ({WithTopology.toTopology ⊤ true} : Set (WithTopology Bool ⊤)) :=
    isOpen_discrete _
  rcases (IndiscreteTopology.isOpen_iff _).mp hopen with hemp | huniv
  · exact Set.singleton_ne_empty _ hemp
  · have hmem : WithTopology.toTopology ⊤ false ∈
        ({WithTopology.toTopology ⊤ true} : Set (WithTopology Bool ⊤)) :=
      huniv.symm ▸ Set.mem_univ _
    have hbf : false = true :=
      congrArg WithTopology.ofTopology (Set.mem_singleton_iff.mp hmem)
    exact Bool.false_ne_true hbf

end Witnesses

end TopCat
