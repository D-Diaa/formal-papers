module

public import PaperLib.Dynamics.Ergodic.TreeableEquivalence.QuasiPeriodic
public import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# Universe and Orbit-Equivalence Transport for Borel Bundles and Graph Bundles

Develops carrier retyping (`PaperLib.Setoid.BorelBundle.retypeCarrier`,
`PaperLib.Setoid.BorelGraphBundle.retype`, `PaperLib.Setoid.BorelGraphBundle.ulift`),
measurable-orbit-equivalence pullbacks (`PaperLib.Setoid.BorelBundle.comapOrbit`,
`PaperLib.Setoid.BorelBundleHom.comapOrbit`, `PaperLib.Setoid.BorelBundleEquiv.comapOrbit`,
`PaperLib.Setoid.BorelGraphBundle.comapOrbit`), and preservation of countability,
quasi-periodicity, and fiberwise tree structure under standard Lean axioms.

## Main declarations

- `PaperLib.Setoid.BorelBundle.retypeCarrier`,
  `PaperLib.Setoid.BorelBundle.retypeCarrierEquiv`: carrier retyping and induced
  `BorelBundleEquiv`.
- `PaperLib.Setoid.BorelBundle.comapOrbit`,
  `PaperLib.Setoid.BorelBundle.comapOrbitFiberEquiv`,
  `PaperLib.Setoid.BorelBundle.comapOrbit_isCountable_iff`,
  `PaperLib.Setoid.BorelBundle.comapOrbit_orbitSetoid_eq`,
  `PaperLib.Setoid.BorelBundle.comapOrbit_isQuasiPeriodic_iff`,
  `PaperLib.Setoid.BorelBundle.comapOrbitRestrictBaseEquiv`: pullback of Borel bundles along
  measurable orbit equivalences.
- `PaperLib.Setoid.BorelBundleHom.comapOrbit`,
  `PaperLib.Setoid.BorelBundleEquiv.fiberEquiv`,
  `PaperLib.Setoid.BorelBundleEquiv.isCountable_iff`,
  `PaperLib.Setoid.BorelBundleEquiv.isQuasiPeriodic_iff`,
  `PaperLib.Setoid.BorelBundleEquiv.subbundle`,
  `PaperLib.Setoid.BorelBundleEquiv.restrictBase`,
  `PaperLib.Setoid.BorelBundleEquiv.comapOrbit`: morphism and equivalence transport.
- `PaperLib.Setoid.BorelGraphBundle.comapOrbit`,
  `PaperLib.Setoid.BorelGraphBundle.comapOrbit_isTreeBundle_iff`,
  `PaperLib.Setoid.BorelGraphBundle.retype`,
  `PaperLib.Setoid.BorelGraphBundle.retype_isTreeBundle_iff`,
  `PaperLib.Setoid.BorelGraphBundle.ulift`,
  `PaperLib.Setoid.BorelGraphBundle.ulift_isTreeBundle_iff`,
  `PaperLib.Setoid.BorelGraphBundle.ulift_edge_isQuasiPeriodic_iff`: graph bundle transport and
  universe lifting.

## References

- A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Springer, 2004,
  DOI `10.1007/b99421`.
- A. S. Kechris, *Global Aspects of Ergodic Group Actions*, American Mathematical Society, 2010,
  DOI `10.1090/surv/160`.
- D. Gaboriau, "Coût des relations d'équivalence et des groupes", *Inventiones mathematicae*,
  2000, DOI `10.1007/s002229900019`.
- S. Jackson, A. S. Kechris, and A. Louveau, "Countable Borel equivalence relations",
  *Journal of Mathematical Logic*, 2002, DOI `10.1142/s0219061302000138`.
- G. Hjorth, "Treeable equivalence relations", *Journal of Mathematical Logic*, 2012,
  DOI `10.1142/s0219061312500031`.
-/

public section

open Descriptive Function MeasureTheory Set

universe u v w

namespace PaperLib.Setoid

open _root_.Setoid

namespace BorelBundle
section CarrierAndOrbitTransport

/-- Retype the carrier of a Borel `R`-bundle along `e : E.Carrier ≃ᵐ C`. -/
@[expose] def retypeCarrier {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (E : BorelBundle.{u, v} R) {C : Type w} [MeasurableSpace C] [StandardBorelSpace C]
    (e : E.Carrier ≃ᵐ C) : BorelBundle.{u, w} R where
  Carrier := C
  instMeasurableSpace := inferInstance
  instStandardBorelSpace := inferInstance
  proj c := E.proj (e.symm c)
  measurable_proj := E.measurable_proj.comp e.symm.measurable
  act {x} c h := e (E.act (e.symm c) h)
  proj_act {x} c h := by rw [e.symm_apply_apply]; exact E.proj_act (e.symm c) h
  act_refl c := by rw [E.act_refl, e.apply_symm_apply]
  act_trans {x y} c hxy hyv :=
    congrArg e ((E.act_congr rfl (e.symm_apply_apply (E.act (e.symm c) hyv))
      (by rw [e.symm_apply_apply, E.proj_act]; exact hxy)
      (by rw [E.proj_act]; exact hxy)).trans (E.act_trans (e.symm c) hxy hyv))
  measurable_act := by
    let m : {p : X × C // R p.1 (E.proj (e.symm p.2))} →
        {p : X × E.Carrier // R p.1 (E.proj p.2)} := fun p ↦ ⟨(p.1.1, e.symm p.1.2), p.2⟩
    have hm : Measurable m :=
      ((measurable_fst.comp measurable_subtype_coe).prodMk
        (e.symm.measurable.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
    exact e.measurable.comp (E.measurable_act.comp hm)

@[simp, grind =] lemma retypeCarrier_proj {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (E : BorelBundle.{u, v} R) {C : Type w} [MeasurableSpace C] [StandardBorelSpace C]
    (e : E.Carrier ≃ᵐ C) (c : C) : (E.retypeCarrier e).proj c = E.proj (e.symm c) := rfl

@[simp, grind =] lemma retypeCarrier_act {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (E : BorelBundle.{u, v} R) {C : Type w} [MeasurableSpace C] [StandardBorelSpace C]
    (e : E.Carrier ≃ᵐ C) {x : X} (c : C) (h : R x ((E.retypeCarrier e).proj c)) :
    (E.retypeCarrier e).act c h = e (E.act (e.symm c) h) := rfl

/-- Canonical `BorelBundleEquiv E (E.retypeCarrier e)` induced by `e : E.Carrier ≃ᵐ C`. -/
@[expose] def retypeCarrierEquiv {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (E : BorelBundle.{u, v} R) {C : Type w} [MeasurableSpace C] [StandardBorelSpace C]
    (e : E.Carrier ≃ᵐ C) : BorelBundleEquiv E (E.retypeCarrier e) where
  toMeasurableEquiv := e
  proj_toFun v := by change E.proj (e.symm (e v)) = E.proj v; rw [e.symm_apply_apply]
  map_act {x} v h := congrArg e (E.act_congr rfl (e.symm_apply_apply v).symm h _)

@[simp, grind =] lemma retypeCarrierEquiv_apply {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (E : BorelBundle.{u, v} R) {C : Type w} [MeasurableSpace C] [StandardBorelSpace C]
    (e : E.Carrier ≃ᵐ C) (v : E.Carrier) : E.retypeCarrierEquiv e v = e v := rfl

/-- Pullback `E.comapOrbit Φ` of a Borel `R`-bundle along `Φ : MeasurableOrbitEquiv Q R`. -/
@[expose] def comapOrbit {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X}
    (E : BorelBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R) : BorelBundle.{u, v} Q where
  Carrier := E.Carrier
  instMeasurableSpace := E.instMeasurableSpace
  instStandardBorelSpace := E.instStandardBorelSpace
  proj c := Φ.symm (E.proj c)
  measurable_proj := Φ.symm.toMeasurableEquiv.measurable.comp E.measurable_proj
  act {y} c h := E.act (x := Φ y) c (by
    have h' := Φ.rel_iff.mpr h
    change R (Φ y) (Φ (Φ.symm (E.proj c))) at h'
    rwa [Φ.apply_symm_apply] at h')
  proj_act {y} c h := by rw [E.proj_act, Φ.symm_apply_apply]
  act_refl c :=
    (E.act_congr (Φ.apply_symm_apply (E.proj c)) rfl _ (R.refl _)).trans (E.act_refl c)
  act_trans {y₁ y₂} c hy₁₂ hy₂c := by
    have h2 : R (Φ y₂) (E.proj c) := by
      have h' := Φ.rel_iff.mpr hy₂c
      change R (Φ y₂) (Φ (Φ.symm (E.proj c))) at h'
      rwa [Φ.apply_symm_apply] at h'
    have h1 := E.act_trans c (Φ.rel_iff.mpr hy₁₂) h2
    exact (E.act_congr rfl rfl _ _).trans (h1.trans (E.act_congr rfl rfl _ _))
  measurable_act := by
    let m : {p : Y × E.Carrier // Q p.1 (Φ.symm (E.proj p.2))} →
        {p : X × E.Carrier // R p.1 (E.proj p.2)} := fun p ↦
      ⟨(Φ p.1.1, p.1.2), by
        have h' := Φ.rel_iff.mpr p.2
        change R (Φ p.1.1) (Φ (Φ.symm (E.proj p.1.2))) at h'
        rwa [Φ.apply_symm_apply] at h'⟩
    have hm : Measurable m :=
      ((Φ.toMeasurableEquiv.measurable.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp measurable_subtype_coe)).subtype_mk
    exact E.measurable_act.comp hm

@[simp, grind =] lemma comapOrbit_proj {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) (c : E.Carrier) :
    (E.comapOrbit Φ).proj c = Φ.symm (E.proj c) := rfl

@[simp, grind =] lemma comapOrbit_act {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) {y : Y} (c : E.Carrier)
    (h : Q y ((E.comapOrbit Φ).proj c)) :
    (E.comapOrbit Φ).act c h = E.act c (by
      have h' := Φ.rel_iff.mpr h
      rw [comapOrbit_proj] at h'
      rwa [Φ.apply_symm_apply] at h' : R (Φ y) (E.proj c)) :=
  rfl

/-- Canonical bijection `(E.comapOrbit Φ).Fiber y ≃ E.Fiber (Φ y)`. -/
@[expose] def comapOrbitFiberEquiv {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) (y : Y) : (E.comapOrbit Φ).Fiber y ≃ E.Fiber (Φ y) where
  toFun e := ⟨e.1, (Φ.apply_symm_apply (E.proj e.1)).symm.trans (congrArg Φ e.2)⟩
  invFun e := ⟨e.1, by change Φ.symm (E.proj e.1) = y; rw [e.2, Φ.symm_apply_apply]⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma comapOrbit_fiber_eq {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) (y : Y) : (E.comapOrbit Φ).fiber y = E.fiber (Φ y) := by
  ext c; exact ⟨fun h ↦ (Φ.apply_symm_apply _).symm.trans (congrArg Φ h),
    fun h ↦ (congrArg Φ.symm h).trans (Φ.symm_apply_apply y)⟩

@[grind =] theorem comapOrbit_isCountable_iff {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) : (E.comapOrbit Φ).IsCountable ↔ E.IsCountable := by
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have h' := h (Φ.symm x); rwa [E.comapOrbit_fiber_eq Φ, Φ.apply_symm_apply] at h'
  · rw [E.comapOrbit_fiber_eq Φ]; exact h (Φ y)

@[simp, grind =] theorem comapOrbit_orbitSetoid_eq {Y : Type u} [MeasurableSpace Y]
    {Q : Setoid Y} {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) : (E.comapOrbit Φ).orbitSetoid = E.orbitSetoid := by
  ext u v; refine ⟨fun ⟨h, hact⟩ ↦ ?_, fun ⟨h, hact⟩ ↦ ?_⟩
  · have hR : R (E.proj u) (E.proj v) := by
      have h' := Φ.rel_iff.mpr h
      change R (Φ (Φ.symm (E.proj u))) (Φ (Φ.symm (E.proj v))) at h'
      rwa [Φ.apply_symm_apply, Φ.apply_symm_apply] at h'
    exact ⟨hR, (E.act_congr (Φ.apply_symm_apply _) rfl _ hR).symm.trans hact⟩
  · have hQ : Q ((E.comapOrbit Φ).proj u) ((E.comapOrbit Φ).proj v) := by
      change Q (Φ.symm (E.proj u)) (Φ.symm (E.proj v))
      rw [← Φ.rel_iff, Φ.apply_symm_apply, Φ.apply_symm_apply]; exact h
    exact ⟨hQ, (E.act_congr (Φ.apply_symm_apply _) rfl _ h).trans hact⟩

@[grind =] theorem comapOrbit_isQuasiPeriodic_iff {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (E : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) : (E.comapOrbit Φ).IsQuasiPeriodic ↔ E.IsQuasiPeriodic := by
  rw [isQuasiPeriodic_iff_hasFundamentalDomain, isQuasiPeriodic_iff_hasFundamentalDomain]
  simp only [hasFundamentalDomain_iff, isFundamentalDomain_iff]
  exact exists_congr fun D ↦ and_congr_right fun _ ↦
    forall_congr' fun v ↦ existsUnique_congr fun d ↦
      and_congr_right fun _ ↦ _root_.Setoid.ext_iff.mp (E.comapOrbit_orbitSetoid_eq Φ) v d

/-- Equivalence identifying `((V.comapOrbit Φ).restrictBase ht).comapOrbit Φ_res` with
`V.restrictBase hs`. -/
@[expose] def comapOrbitRestrictBaseEquiv {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (V : BorelBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) {s : Set X} (hs : MeasurableSet s)
    {t : Set Y} (ht : MeasurableSet t) (hst : ∀ y : Y, y ∈ t ↔ Φ y ∈ s)
    (Φ_res : MeasurableOrbitEquiv (restrict R s) (restrict Q t))
    (hres : ∀ x : s, (Φ_res x).1 = Φ.symm x.1) :
    BorelBundleEquiv (((V.comapOrbit Φ).restrictBase ht).comapOrbit Φ_res)
      (V.restrictBase hs) :=
  let me : (((V.comapOrbit Φ).restrictBase ht).comapOrbit Φ_res).Carrier ≃ᵐ
      (V.restrictBase hs).Carrier :=
    { toFun := fun v ↦ ⟨v.1, by
        have hv : Φ.symm (V.proj v.1) ∈ t := v.2
        rw [hst, Φ.apply_symm_apply] at hv; exact hv⟩
      invFun := fun v ↦ ⟨v.1, by
        change Φ.symm (V.proj v.1) ∈ t; rw [hst, Φ.apply_symm_apply]; exact v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  { toMeasurableEquiv := me
    proj_toFun := fun v ↦ by
      apply Φ_res.toEquiv.injective; apply Subtype.ext
      have hL : (Φ_res ((V.restrictBase hs).proj (me v))).1 = Φ.symm (V.proj v.1) := hres _
      have hR : (Φ_res ((((V.comapOrbit Φ).restrictBase ht).comapOrbit Φ_res).proj v)).1 =
          Φ.symm (V.proj v.1) := by
        change (Φ_res (Φ_res.symm ⟨Φ.symm (V.proj v.1), v.2⟩)).1 = Φ.symm (V.proj v.1)
        rw [Φ_res.apply_symm_apply]
      exact hL.trans hR.symm
    map_act := fun {x} _v _h ↦ Subtype.ext <| V.act_congr
      (by rw [hres, Φ.apply_symm_apply]) rfl _ _ }
end CarrierAndOrbitTransport
end BorelBundle

namespace BorelBundleHom
/-- Pullback of an `R`-bundle morphism along `Φ : MeasurableOrbitEquiv Q R`. -/
@[expose] def comapOrbit {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X}
    {B₁ B₂ : BorelBundle.{w, v} R} (Ψ : BorelBundleHom B₁ B₂) (Φ : MeasurableOrbitEquiv Q R) :
    BorelBundleHom (B₁.comapOrbit Φ) (B₂.comapOrbit Φ) where
  toFun := Ψ
  proj_toFun v := congrArg Φ.symm (Ψ.proj_apply v)
  measurable_toFun := Ψ.measurable
  map_act {_y} v _h := Ψ.map_act_apply v _

@[simp, grind =] lemma comapOrbit_apply {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} {B₁ B₂ : BorelBundle.{w, v} R}
    (Ψ : BorelBundleHom B₁ B₂) (Φ : MeasurableOrbitEquiv Q R) (v : B₁.Carrier) :
    Ψ.comapOrbit Φ v = Ψ v := rfl
end BorelBundleHom

namespace BorelBundleEquiv
section Transport
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
  {Y : BorelBundle.{u, v} R} {Z : BorelBundle.{u, w} R}

/-- Fiberwise bijection `Y.Fiber x ≃ Z.Fiber x` induced by `e : BorelBundleEquiv Y Z`. -/
@[expose] def fiberEquiv (e : BorelBundleEquiv Y Z) (x : X) : Y.Fiber x ≃ Z.Fiber x where
  toFun y := ⟨e y.1, (e.proj_apply y.1).trans y.2⟩
  invFun z := ⟨e.symm z.1, (e.symm.proj_apply z.1).trans z.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)

@[simp, grind =] lemma fiberEquiv_apply (e : BorelBundleEquiv Y Z) (x : X) (y : Y.Fiber x) :
    e.fiberEquiv x y = ⟨e y.1, (e.proj_apply y.1).trans y.2⟩ := rfl

theorem isCountable_iff (e : BorelBundleEquiv Y Z) : Y.IsCountable ↔ Z.IsCountable := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have : Countable (Y.Fiber x) := h.countable_fiber x
    exact Set.countable_coe_iff.mp (e.fiberEquiv x).symm.injective.countable
  · have : Countable (Z.Fiber x) := h.countable_fiber x
    exact Set.countable_coe_iff.mp (e.fiberEquiv x).injective.countable

theorem isQuasiPeriodic_iff (e : BorelBundleEquiv Y Z) :
    Y.IsQuasiPeriodic ↔ Z.IsQuasiPeriodic :=
  ⟨fun h ↦ e.symm.toHom.isQuasiPeriodic h, fun h ↦ e.toHom.isQuasiPeriodic h⟩

/-- Restriction of `e : BorelBundleEquiv Y Z` to equivalent measurable invariant subbundles. -/
@[expose] def subbundle (e : BorelBundleEquiv Y Z) {B : Set Y.Carrier} {B' : Set Z.Carrier}
    (hB : MeasurableSet B) (hB_inv : Y.IsInvariant B) (hB' : MeasurableSet B')
    (hB'_inv : Z.IsInvariant B') (hmem : ∀ v : Y.Carrier, v ∈ B ↔ e v ∈ B') :
    BorelBundleEquiv (Y.subbundle hB hB_inv) (Z.subbundle hB' hB'_inv) where
  toMeasurableEquiv :=
    { toFun := fun v ↦ ⟨e v.1, (hmem v.1).mp v.2⟩
      invFun := fun w ↦
        ⟨e.symm w.1, (hmem (e.symm w.1)).mpr (by rw [e.apply_symm_apply]; exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      measurable_toFun :=
        (e.toMeasurableEquiv.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun :=
        (e.symm.toMeasurableEquiv.measurable.comp measurable_subtype_coe).subtype_mk }
  proj_toFun v := e.proj_apply v.1
  map_act {x} v h := Subtype.ext (e.map_act_apply v.1 h)

/-- Base restriction of `e : BorelBundleEquiv Y Z` to `s : Set X`. -/
@[expose] def restrictBase (e : BorelBundleEquiv Y Z) {s : Set X} (hs : MeasurableSet s) :
    BorelBundleEquiv (Y.restrictBase hs) (Z.restrictBase hs) :=
  let me : (Y.restrictBase hs).Carrier ≃ᵐ (Z.restrictBase hs).Carrier :=
    { toFun := fun v ↦ ⟨e v.1, Eq.mpr (congrArg (· ∈ s) (e.proj_apply v.1)) v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, Eq.mpr (congrArg (· ∈ s) (e.symm.proj_apply w.1)) w.2⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      measurable_toFun :=
        (e.toMeasurableEquiv.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun :=
        (e.symm.toMeasurableEquiv.measurable.comp measurable_subtype_coe).subtype_mk }
  { toMeasurableEquiv := me
    proj_toFun := fun v ↦ Subtype.ext (e.proj_apply v.1)
    map_act := fun {_x} v h ↦ Subtype.ext (e.map_act_apply v.1 h) }

/-- Pullback of `e : BorelBundleEquiv Y Z` along `Φ : MeasurableOrbitEquiv Q R`. -/
@[expose] def comapOrbit {Q_X : Type*} [MeasurableSpace Q_X] {Q : Setoid Q_X}
    (e : BorelBundleEquiv Y Z) (Φ : MeasurableOrbitEquiv Q R) :
    BorelBundleEquiv (Y.comapOrbit Φ) (Z.comapOrbit Φ) where
  toMeasurableEquiv := e.toMeasurableEquiv
  proj_toFun v := congrArg Φ.symm (e.proj_apply v)
  map_act {_y} v _h := e.map_act_apply v _
end Transport
end BorelBundleEquiv

namespace BorelGraphBundle
section OrbitAndUniverseTransport

/-- Pullback `G.comapOrbit Φ` of a Borel graph bundle along `Φ : MeasurableOrbitEquiv Q R`. -/
@[expose] def comapOrbit {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R) : BorelGraphBundle.{u, v} Q where
  vert := G.vert.comapOrbit Φ
  edge := G.edge.comapOrbit Φ
  symmEdge := G.symmEdge.comapOrbit Φ
  symmEdge_involutive := G.symmEdge_involutive
  symmEdge_ne := G.symmEdge_ne
  src := G.src.comapOrbit Φ
  tgt := G.tgt.comapOrbit Φ
  tgt_eq_src_symm := G.tgt_eq_src_symm
  src_ne_tgt := G.src_ne_tgt
  endpoints_injective := G.endpoints_injective

@[simp, grind =] lemma comapOrbit_vert {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R) :
    (G.comapOrbit Φ).vert = G.vert.comapOrbit Φ := rfl

@[simp, grind =] lemma comapOrbit_edge {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R) :
    (G.comapOrbit Φ).edge = G.edge.comapOrbit Φ := rfl

/-- Fiber graph isomorphism `G.fiberGraph (Φ y) ≃g (G.comapOrbit Φ).fiberGraph y`. -/
def comapOrbitFiberIso {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (G : BorelGraphBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) (y : Y) :
    G.fiberGraph (Φ y) ≃g (G.comapOrbit Φ).fiberGraph y where
  toEquiv := (G.vert.comapOrbitFiberEquiv Φ y).symm
  map_rel_iff' := by intro _ _; rfl

theorem comapOrbit_isTreeBundle_iff {Y : Type u} [MeasurableSpace Y] {Q : Setoid Y}
    {X : Type w} [MeasurableSpace X] {R : Setoid X} (G : BorelGraphBundle.{w, v} R)
    (Φ : MeasurableOrbitEquiv Q R) : (G.comapOrbit Φ).IsTreeBundle ↔ G.IsTreeBundle := by
  rw [isTreeBundle_iff, isTreeBundle_iff, isCountable_iff, isCountable_iff]
  refine and_congr (G.vert.comapOrbit_isCountable_iff Φ) ⟨fun h x ↦ ?_, fun h y ↦
    (G.comapOrbitFiberIso Φ y).isTree_iff.mp (h (Φ y))⟩
  rw [← Φ.apply_symm_apply x]
  exact (G.comapOrbitFiberIso Φ (Φ.symm x)).symm.isTree_iff.mp (h (Φ.symm x))

/-- Retype vertices and edges of `G : BorelGraphBundle.{u, v} R` along measurable equivalences. -/
@[expose] def retype {X : Type u} [MeasurableSpace X] {R : Setoid X} (G : BorelGraphBundle.{u, v} R)
    {V' E' : Type w} [MeasurableSpace V'] [StandardBorelSpace V']
    [MeasurableSpace E'] [StandardBorelSpace E']
    (ev : G.vert.Carrier ≃ᵐ V') (ee : G.edge.Carrier ≃ᵐ E') : BorelGraphBundle.{u, w} R where
  vert := G.vert.retypeCarrier ev
  edge := G.edge.retypeCarrier ee
  symmEdge :=
    { toFun := fun a ↦ ee (G.symmEdge (ee.symm a))
      proj_toFun := fun a ↦
        (congrArg G.edge.proj (ee.symm_apply_apply _)).trans (G.symmEdge.proj_apply (ee.symm a))
      measurable_toFun := ee.measurable.comp (G.symmEdge.measurable.comp ee.symm.measurable)
      map_act := fun {_x} a _h ↦
        congrArg ee ((congrArg G.symmEdge (ee.symm_apply_apply _)).trans
          ((G.symmEdge.map_act_apply (ee.symm a) _).trans
            (G.edge.act_congr rfl (ee.symm_apply_apply _).symm _ _))) }
  symmEdge_involutive a :=
    (congrArg ee ((congrArg G.symmEdge (ee.symm_apply_apply _)).trans
      (G.symmEdge_symmEdge (ee.symm a)))).trans (ee.apply_symm_apply a)
  symmEdge_ne a h :=
    G.symmEdge_ne (ee.symm a) (ee.injective (h.trans (ee.apply_symm_apply a).symm))
  src :=
    { toFun := fun a ↦ ev (G.src (ee.symm a))
      proj_toFun := fun a ↦
        (congrArg G.vert.proj (ev.symm_apply_apply _)).trans (G.src.proj_apply (ee.symm a))
      measurable_toFun := ev.measurable.comp (G.src.measurable.comp ee.symm.measurable)
      map_act := fun {_x} a _h ↦
        congrArg ev ((congrArg G.src (ee.symm_apply_apply _)).trans
          ((G.src.map_act_apply (ee.symm a) _).trans
            (G.vert.act_congr rfl (ev.symm_apply_apply _).symm _ _))) }
  tgt :=
    { toFun := fun a ↦ ev (G.tgt (ee.symm a))
      proj_toFun := fun a ↦
        (congrArg G.vert.proj (ev.symm_apply_apply _)).trans (G.tgt.proj_apply (ee.symm a))
      measurable_toFun := ev.measurable.comp (G.tgt.measurable.comp ee.symm.measurable)
      map_act := fun {_x} a _h ↦
        congrArg ev ((congrArg G.tgt (ee.symm_apply_apply _)).trans
          ((G.tgt.map_act_apply (ee.symm a) _).trans
            (G.vert.act_congr rfl (ev.symm_apply_apply _).symm _ _))) }
  tgt_eq_src_symm a :=
    congrArg ev
      ((G.tgt_eq_src_symm (ee.symm a)).trans (congrArg G.src (ee.symm_apply_apply _).symm))
  src_ne_tgt a h := G.src_ne_tgt (ee.symm a) (ev.injective h)
  endpoints_injective _a₁ _a₂ hs ht :=
    ee.symm.injective (G.endpoints_injective _ _ (ev.injective hs) (ev.injective ht))

@[simp, grind =] lemma retype_vert {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{u, v} R) {V' E' : Type w} [MeasurableSpace V'] [StandardBorelSpace V']
    [MeasurableSpace E'] [StandardBorelSpace E']
    (ev : G.vert.Carrier ≃ᵐ V') (ee : G.edge.Carrier ≃ᵐ E') :
    (G.retype ev ee).vert = G.vert.retypeCarrier ev := rfl

@[simp, grind =] lemma retype_edge {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{u, v} R) {V' E' : Type w} [MeasurableSpace V'] [StandardBorelSpace V']
    [MeasurableSpace E'] [StandardBorelSpace E']
    (ev : G.vert.Carrier ≃ᵐ V') (ee : G.edge.Carrier ≃ᵐ E') :
    (G.retype ev ee).edge = G.edge.retypeCarrier ee := rfl

/-- Fiber graph isomorphism `G.fiberGraph x ≃g (G.retype ev ee).fiberGraph x`. -/
def retypeFiberIso {X : Type u} [MeasurableSpace X] {R : Setoid X} (G : BorelGraphBundle.{u, v} R)
    {V' E' : Type w} [MeasurableSpace V'] [StandardBorelSpace V']
    [MeasurableSpace E'] [StandardBorelSpace E']
    (ev : G.vert.Carrier ≃ᵐ V') (ee : G.edge.Carrier ≃ᵐ E') (x : X) :
    G.fiberGraph x ≃g (G.retype ev ee).fiberGraph x where
  toEquiv := (G.vert.retypeCarrierEquiv ev).fiberEquiv x
  map_rel_iff' := fun {u w} ↦ by
    simp only [fiberGraph_adj, retype]
    refine ⟨fun ⟨(e' : E'), hs', ht'⟩ ↦ ⟨ee.symm e', ev.injective hs', ev.injective ht'⟩,
      fun ⟨(e : G.edge.Carrier), hs, ht⟩ ↦ ⟨ee e, ?_, ?_⟩⟩
    · change ev (G.src (ee.symm (ee e))) = ev u.1; rw [ee.symm_apply_apply, hs]
    · change ev (G.tgt (ee.symm (ee e))) = ev w.1; rw [ee.symm_apply_apply, ht]

theorem retype_isTreeBundle_iff {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{u, v} R) {V' E' : Type w} [MeasurableSpace V'] [StandardBorelSpace V']
    [MeasurableSpace E'] [StandardBorelSpace E']
    (ev : G.vert.Carrier ≃ᵐ V') (ee : G.edge.Carrier ≃ᵐ E') :
    (G.retype ev ee).IsTreeBundle ↔ G.IsTreeBundle := by
  rw [isTreeBundle_iff, isTreeBundle_iff, isCountable_iff, isCountable_iff]
  exact and_congr (G.vert.retypeCarrierEquiv ev).isCountable_iff.symm
    (forall_congr' fun x ↦ (G.retypeFiberIso ev ee x).symm.isTree_iff)

/-- Lift carrier universes of `G : BorelGraphBundle.{u, v} R` via `ULift.{w, v}`. -/
@[expose] def ulift {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{u, v} R) : BorelGraphBundle.{u, max v w} R :=
  have instV : StandardBorelSpace (ULift.{w, v} G.vert.Carrier) :=
    (MeasurableEquiv.ulift.{v, w} (α := G.vert.Carrier)).measurableEmbedding.standardBorel
  have instE : StandardBorelSpace (ULift.{w, v} G.edge.Carrier) :=
    (MeasurableEquiv.ulift.{v, w} (α := G.edge.Carrier)).measurableEmbedding.standardBorel
  @BorelGraphBundle.retype X _ R G (ULift.{w, v} G.vert.Carrier) (ULift.{w, v} G.edge.Carrier)
    _ instV _ instE MeasurableEquiv.ulift.{v, w}.symm MeasurableEquiv.ulift.{v, w}.symm

theorem ulift_isTreeBundle_iff {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{u, v} R) : G.ulift.{u, v, w}.IsTreeBundle ↔ G.IsTreeBundle := by
  have instV : StandardBorelSpace (ULift.{w, v} G.vert.Carrier) :=
    (MeasurableEquiv.ulift.{v, w} (α := G.vert.Carrier)).measurableEmbedding.standardBorel
  have instE : StandardBorelSpace (ULift.{w, v} G.edge.Carrier) :=
    (MeasurableEquiv.ulift.{v, w} (α := G.edge.Carrier)).measurableEmbedding.standardBorel
  exact @retype_isTreeBundle_iff X _ R G (ULift.{w, v} G.vert.Carrier) (ULift.{w, v} G.edge.Carrier)
    _ instV _ instE MeasurableEquiv.ulift.{v, w}.symm MeasurableEquiv.ulift.{v, w}.symm

theorem ulift_edge_isQuasiPeriodic_iff {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (G : BorelGraphBundle.{u, v} R) :
    G.ulift.{u, v, w}.edge.IsQuasiPeriodic ↔ G.edge.IsQuasiPeriodic := by
  have instE : StandardBorelSpace (ULift.{w, v} G.edge.Carrier) :=
    (MeasurableEquiv.ulift.{v, w} (α := G.edge.Carrier)).measurableEmbedding.standardBorel
  change (G.edge.retypeCarrier MeasurableEquiv.ulift.{v, w}.symm).IsQuasiPeriodic ↔
    G.edge.IsQuasiPeriodic
  exact (@BorelBundleEquiv.isQuasiPeriodic_iff X _ R G.edge
    (G.edge.retypeCarrier MeasurableEquiv.ulift.{v, w}.symm)
    (@BorelBundle.retypeCarrierEquiv X _ R G.edge (ULift.{w, v} G.edge.Carrier)
      _ instE MeasurableEquiv.ulift.{v, w}.symm)).symm

end OrbitAndUniverseTransport
end BorelGraphBundle

end PaperLib.Setoid
