module

public import PaperLib.CategoryTheory.ProtoExact.Incidence

/-!
# Kernels, Cokernels, Monomorphisms, and Epimorphisms in Incidence Categories

This module constructs explicit kernels and cokernels in `CategoryTheory.IncidenceCategory F` and
characterizes monomorphisms (`Hom.domIdeal f = ∅`) and epimorphisms (`Hom.imgIdeal f = Set.univ`).

## Main declarations

* `CategoryTheory.IncidenceCategory.kernelObj`, `CategoryTheory.IncidenceCategory.kernelι`,
  `CategoryTheory.IncidenceCategory.isLimitKernelFork`,
  `CategoryTheory.IncidenceCategory.instHasKernels`: explicit kernels in `IncidenceCategory F`.
* `CategoryTheory.IncidenceCategory.cokernelObj`, `CategoryTheory.IncidenceCategory.cokernelπ`,
  `CategoryTheory.IncidenceCategory.isColimitCokernelCofork`,
  `CategoryTheory.IncidenceCategory.instHasCokernels`: explicit cokernels in `IncidenceCategory F`.
* `CategoryTheory.IncidenceCategory.mono_iff_domIdeal_eq_empty`,
  `CategoryTheory.IncidenceCategory.epi_iff_imgIdeal_eq_univ`: characterizations of monomorphisms
  and epimorphisms via domain and image ideals.

## References

* Matt Szczęsny, *Incidence categories*, J. Pure Appl. Algebra **215** (2011), no. 4, 503–509.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject

universe u v

namespace IncidenceCategory

section KernelsAndCokernels

variable {F : IncidencePosetFamily.{u, v}}

/-- The kernel object `f.domIdeal` of a morphism `f : P ⟶ Q` in `IncidenceCategory F`. -/
abbrev kernelObj {P Q : IncidenceCategory F} (f : P ⟶ Q) : IncidenceCategory F :=
  ⟨F.convexSub P.toObj (Hom.domIdeal f) (Hom.isLowerSet_dom f).ordConnected⟩

/-- The canonical kernel inclusion `kernelObj f ⟶ P`. -/
def kernelι {P Q : IncidenceCategory F} (f : P ⟶ Q) : kernelObj f ⟶ P where
  domIdeal := ∅
  imgIdeal := Hom.domIdeal f
  isLowerSet_dom := isLowerSet_empty
  isLowerSet_img := Hom.isLowerSet_dom f
  toOrderIso :=
    (setOrderIsoOfEq (∅ : Set (F.Carrier (kernelObj f).toObj))ᶜ Set.univ Set.compl_empty).trans
      ((univSetOrderIso _).trans
        (F.convexSubEquiv P.toObj (Hom.domIdeal f) (Hom.isLowerSet_dom f).ordConnected))
  mem_isoSet := by
    have hu := F.univIso_mem (kernelObj f).toObj
    exact F.mem_isoSet_of_eq_left Set.compl_empty.symm
      Set.ordConnected_univ isLowerSet_empty.compl.ordConnected
      (fun x hx₁ hx₂ => by
        simp only [IncidencePosetFamily.univIso_apply, IncidencePosetFamily.inducedIso_apply]
        rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
        exact ((F.convexSubEquiv P.toObj (Hom.domIdeal f)
          (Hom.isLowerSet_dom f).ordConnected).symm_apply_apply x).symm)
      hu

@[simp]
theorem kernelι_domIdeal {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    Hom.domIdeal (kernelι f) = ∅ := rfl

@[simp]
theorem kernelι_imgIdeal {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    Hom.imgIdeal (kernelι f) = Hom.domIdeal f := rfl

theorem kernelι_apply {P Q : IncidenceCategory F} (f : P ⟶ Q)
    (x : F.Carrier (kernelObj f).toObj)
    (hx : x ∈ (Hom.domIdeal (kernelι f) : Set (F.Carrier (kernelObj f).toObj))ᶜ) :
    ((Hom.toOrderIso (kernelι f)) ⟨x, hx⟩ : F.Carrier P.toObj) =
      F.convexSubEquiv P.toObj (Hom.domIdeal f) (Hom.isLowerSet_dom f).ordConnected x := rfl

theorem coe_kernelι_symm_apply {P Q : IncidenceCategory F} (f : P ⟶ Q)
    (y : F.Carrier P.toObj) (hy : y ∈ Hom.domIdeal f) :
    (F.convexSubEquiv P.toObj (Hom.domIdeal f) (Hom.isLowerSet_dom f).ordConnected
      ((Hom.toOrderIso (kernelι f)).symm ⟨y, hy⟩) : F.Carrier P.toObj) = y := by
  change (F.convexSubEquiv P.toObj (Hom.domIdeal f) _
    ((F.convexSubEquiv P.toObj (Hom.domIdeal f) _).symm ⟨y, hy⟩) : F.Carrier P.toObj) = y
  simp

@[reassoc (attr := simp)]
theorem kernelι_comp {P Q : IncidenceCategory F} (f : P ⟶ Q) : kernelι f ≫ f = 0 := by
  rw [eq_zero_iff_imgIdeal]
  ext z
  simp only [comp_imgIdeal, kernelι_imgIdeal, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨hz, hmem⟩
  exact ((Hom.toOrderIso f).symm ⟨z, hz⟩).2 hmem

/-- `kernelι f` exhibits `kernelObj f` as a kernel of `f`. -/
def isLimitKernelFork {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) := by
  let eP := F.convexSubEquiv P.toObj (Hom.domIdeal f) (Hom.isLowerSet_dom f).ordConnected
  have himg_of : ∀ {X : IncidenceCategory F} (h : X ⟶ P),
      h ≫ f = 0 → Hom.imgIdeal h ⊆ Hom.domIdeal f := by
    intro X h hh y hy
    by_contra hy'
    have h0 : Hom.imgIdeal (h ≫ f) = ∅ := by rw [hh, zero_imgIdeal]
    have hmem : ((Hom.toOrderIso f) ⟨y, hy'⟩ : F.Carrier Q.toObj) ∈ Hom.imgIdeal (h ≫ f) := by
      simp only [comp_imgIdeal, Set.mem_ofPred_eq]
      exact ⟨((Hom.toOrderIso f) ⟨y, hy'⟩).2, by simpa using hy⟩
    rw [h0] at hmem
    exact hmem
  refine KernelFork.IsLimit.ofι _ _ (fun {X} h hh => ?_) (fun {X} h hh => ?_)
    (fun {X} h hh m hm => ?_)
  · have himg := himg_of h hh
    let KImg : Set (F.Carrier (kernelObj f).toObj) :=
      (fun u => (eP u : F.Carrier P.toObj)) ⁻¹' Hom.imgIdeal h
    have hKImg : IsLowerSet KImg := fun u₁ u₂ hu h₂ =>
      Hom.isLowerSet_img h (Subtype.coe_le_coe.mpr (eP.monotone hu)) h₂
    let φ : ((Hom.domIdeal h : Set (F.Carrier X.toObj))ᶜ : Set (F.Carrier X.toObj)) ≃o KImg :=
      { toFun := fun x =>
          ⟨eP.symm ⟨((Hom.toOrderIso h) x : F.Carrier P.toObj), himg ((Hom.toOrderIso h) x).2⟩,
            by
              change (eP (eP.symm ⟨((Hom.toOrderIso h) x : F.Carrier P.toObj),
                himg ((Hom.toOrderIso h) x).2⟩) : F.Carrier P.toObj) ∈ Hom.imgIdeal h
              rw [eP.apply_symm_apply]
              exact (h.toOrderIso x).2⟩
        invFun := fun u => (Hom.toOrderIso h).symm ⟨(eP u.1 : F.Carrier P.toObj), u.2⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun u => by
          apply Subtype.ext; dsimp only
          have hy := congrArg Subtype.val
            ((Hom.toOrderIso h).apply_symm_apply ⟨(eP u.1 : F.Carrier P.toObj), u.2⟩)
          simp only [hy, Subtype.coe_eta]
          exact eP.symm_apply_apply u.1
        map_rel_iff' := fun {x₁ x₂} =>
          Subtype.mk_le_mk.trans (eP.symm.map_rel_iff.trans
            (Subtype.mk_le_mk.trans (Hom.toOrderIso h).map_rel_iff)) }
    refine
      { domIdeal := Hom.domIdeal h, imgIdeal := KImg
        isLowerSet_dom := Hom.isLowerSet_dom h, isLowerSet_img := hKImg
        toOrderIso := φ
        mem_isoSet := by
          have ht := F.symm_mem (F.convexSubTransIso_mem P.toObj himg
            (Hom.isLowerSet_img h).ordConnected (Hom.isLowerSet_dom f).ordConnected)
          have hcomp := F.trans_mem (Hom.mem_isoSet h) ht
          exact F.mem_isoSet_of_eq_right rfl
            (ordConnected_preimage_sub eP (Hom.isLowerSet_img h).ordConnected) hKImg.ordConnected
            (fun x => by
              rw [IncidencePosetFamily.inducedIso_apply]
              change ((F.convexSubEquiv _ _ _) ((F.convexSubTransIso P.toObj himg
                (Hom.isLowerSet_img h).ordConnected (Hom.isLowerSet_dom f).ordConnected).symm
                ((F.convexSubEquiv P.toObj (Hom.imgIdeal h) _).symm
                  ((Hom.toOrderIso h) (F.convexSubEquiv X.toObj (Hom.domIdeal h)ᶜ _ x))))).1 =
                ((F.convexSubEquiv (kernelObj f).toObj KImg _)
                  ((F.convexSubEquiv (kernelObj f).toObj KImg _).symm
                    (φ (F.convexSubEquiv X.toObj (Hom.domIdeal h)ᶜ _ x)))).1
              rw [IncidencePosetFamily.convexSubTransIso_symm_apply, OrderIso.apply_symm_apply,
                OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
              rfl)
            hcomp }
  · have himg := himg_of h hh
    refine hom_ext ?_ ?_ ?_
    · ext x; simp
    · ext y
      simp only [comp_imgIdeal, kernelι_imgIdeal, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hu⟩
        change (eP ((Hom.toOrderIso (kernelι f)).symm ⟨y, hy⟩) : F.Carrier P.toObj) ∈
          Hom.imgIdeal h at hu
        rwa [coe_kernelι_symm_apply] at hu
      · intro hy
        refine ⟨himg hy, ?_⟩
        change (eP ((Hom.toOrderIso (kernelι f)).symm ⟨y, himg hy⟩) : F.Carrier P.toObj) ∈
          Hom.imgIdeal h
        rwa [coe_kernelι_symm_apply]
    · intro x hx₁ hx₂
      have hx₁' : x ∈ (Hom.domIdeal h : Set (F.Carrier X.toObj))ᶜ := hx₂
      rw [comp_toOrderIso_apply _ _ x hx₁ hx₁' (Set.notMem_empty _)]
      change (eP (eP.symm ⟨((Hom.toOrderIso h) ⟨x, hx₁'⟩ : F.Carrier P.toObj), _⟩) :
        F.Carrier P.toObj) = (Hom.toOrderIso h) ⟨x, hx₂⟩
      rw [eP.apply_symm_apply]
  · have hm_dom : Hom.domIdeal m = Hom.domIdeal h := by rw [← hm]; ext x; simp
    refine hom_ext hm_dom ?_ ?_
    · ext u
      have hu : ((Hom.toOrderIso (kernelι f)) ⟨u, Set.notMem_empty u⟩ : F.Carrier P.toObj) ∈
          Hom.imgIdeal (m ≫ kernelι f) ↔ u ∈ Hom.imgIdeal m := by
        simp only [comp_imgIdeal, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hv⟩
          have heq : (Hom.toOrderIso (kernelι f)).symm
              ⟨((Hom.toOrderIso (kernelι f)) ⟨u, Set.notMem_empty u⟩ :
                F.Carrier P.toObj), hy⟩ = ⟨u, Set.notMem_empty u⟩ :=
            (Hom.toOrderIso (kernelι f)).symm_apply_apply ⟨u, Set.notMem_empty u⟩
          rw [heq] at hv; exact hv
        · intro hu
          have hy := (F.convexSubEquiv P.toObj (Hom.domIdeal f) _ u).2
          refine ⟨hy, ?_⟩
          have heq : (Hom.toOrderIso (kernelι f)).symm
              ⟨((Hom.toOrderIso (kernelι f)) ⟨u, Set.notMem_empty u⟩ :
                F.Carrier P.toObj), hy⟩ = ⟨u, Set.notMem_empty u⟩ :=
            (Hom.toOrderIso (kernelι f)).symm_apply_apply ⟨u, Set.notMem_empty u⟩
          rw [heq]; exact hu
      rw [hm] at hu
      exact hu.symm
    · intro x hxm hxh
      have hx_comp : x ∈ (Hom.domIdeal (m ≫ kernelι f) : Set (F.Carrier X.toObj))ᶜ := by
        rw [hm]; exact hxh
      have hcomm := hom_toOrderIso_eq_of_eq hm x hx_comp hxh
      rw [comp_toOrderIso_apply m (kernelι f) x hx_comp hxm (Set.notMem_empty _)] at hcomm
      have hmem : ((Hom.toOrderIso h) ⟨x, hxh⟩ : F.Carrier P.toObj) ∈
          Hom.imgIdeal (kernelι f) := by
        rw [← hcomm]
        exact ((Hom.toOrderIso (kernelι f)) ⟨((Hom.toOrderIso m) ⟨x, hxm⟩ :
          F.Carrier (kernelObj f).toObj), Set.notMem_empty _⟩).2
      have h2 := congrArg (Hom.toOrderIso (kernelι f)).symm
        (Subtype.ext hcomm : (Hom.toOrderIso (kernelι f)) ⟨((Hom.toOrderIso m) ⟨x, hxm⟩ :
          F.Carrier (kernelObj f).toObj), Set.notMem_empty _⟩ =
          ⟨((Hom.toOrderIso h) ⟨x, hxh⟩ : F.Carrier P.toObj), hmem⟩)
      rw [(Hom.toOrderIso (kernelι f)).symm_apply_apply] at h2
      exact Subtype.ext_iff.mp h2

instance instHasKernels : HasKernels (IncidenceCategory F) where
  has_limit f := ⟨⟨⟨KernelFork.ofι (kernelι f) (kernelι_comp f), isLimitKernelFork f⟩⟩⟩

/-- The cokernel object `f.imgIdealᶜ` of a morphism `f : P ⟶ Q` in `IncidenceCategory F`. -/
abbrev cokernelObj {P Q : IncidenceCategory F} (f : P ⟶ Q) : IncidenceCategory F :=
  ⟨F.convexSub Q.toObj (Hom.imgIdeal f)ᶜ (Hom.isLowerSet_img f).compl.ordConnected⟩

/-- The canonical cokernel projection `Q ⟶ cokernelObj f`. -/
def cokernelπ {P Q : IncidenceCategory F} (f : P ⟶ Q) : Q ⟶ cokernelObj f where
  domIdeal := Hom.imgIdeal f
  imgIdeal := Set.univ
  isLowerSet_dom := Hom.isLowerSet_img f
  isLowerSet_img := isLowerSet_univ
  toOrderIso :=
    (F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ
      (Hom.isLowerSet_img f).compl.ordConnected).symm.trans (univSetOrderIso _).symm
  mem_isoSet := by
    have hu := F.symm_mem (F.univIso_mem (cokernelObj f).toObj)
    exact F.mem_isoSet_of_eq_right rfl
      Set.ordConnected_univ isLowerSet_univ.ordConnected
      (fun x => by
        simp only [IncidencePosetFamily.univIso_symm_apply, IncidencePosetFamily.inducedIso_apply]
        rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
        exact ((F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ
          (Hom.isLowerSet_img f).compl.ordConnected).symm_apply_apply x).symm)
      hu

@[simp]
theorem cokernelπ_domIdeal {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    Hom.domIdeal (cokernelπ f) = Hom.imgIdeal f := rfl

@[simp]
theorem cokernelπ_imgIdeal {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    Hom.imgIdeal (cokernelπ f) = Set.univ := rfl

theorem cokernelπ_apply {P Q : IncidenceCategory F} (f : P ⟶ Q)
    (y : F.Carrier Q.toObj)
    (hy : y ∈ (Hom.domIdeal (cokernelπ f) : Set (F.Carrier Q.toObj))ᶜ) :
    ((Hom.toOrderIso (cokernelπ f)) ⟨y, hy⟩ : F.Carrier (cokernelObj f).toObj) =
      (F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ
        (Hom.isLowerSet_img f).compl.ordConnected).symm ⟨y, hy⟩ := rfl

theorem coe_cokernelπ_apply {P Q : IncidenceCategory F} (f : P ⟶ Q)
    (y : F.Carrier Q.toObj) (hy : y ∈ (Hom.imgIdeal f : Set (F.Carrier Q.toObj))ᶜ) :
    (F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ
      (Hom.isLowerSet_img f).compl.ordConnected
      ((Hom.toOrderIso (cokernelπ f)) ⟨y, hy⟩) : F.Carrier Q.toObj) = y := by
  change (F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ _
    ((F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ _).symm ⟨y, hy⟩) : F.Carrier Q.toObj) = y
  simp

@[reassoc (attr := simp)]
theorem comp_cokernelπ {P Q : IncidenceCategory F} (f : P ⟶ Q) : f ≫ cokernelπ f = 0 := by
  rw [eq_zero_iff_domIdeal]
  ext x
  simp only [comp_domIdeal, cokernelπ_domIdeal, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact by_cases (fun hx : x ∈ Hom.domIdeal f => Or.inl hx)
    (fun hx => Or.inr ⟨hx, ((Hom.toOrderIso f) ⟨x, hx⟩).2⟩)

/-- `cokernelπ f` exhibits `cokernelObj f` as a cokernel of `f`. -/
def isColimitCokernelCofork {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) := by
  let eQ := F.convexSubEquiv Q.toObj (Hom.imgIdeal f)ᶜ (Hom.isLowerSet_img f).compl.ordConnected
  have hdom_of : ∀ {Y : IncidenceCategory F} (g : Q ⟶ Y),
      f ≫ g = 0 → Hom.imgIdeal f ⊆ Hom.domIdeal g := by
    intro Y g hg y hy
    by_contra hy'
    have h0 : Hom.domIdeal (f ≫ g) = Set.univ := by rw [hg, zero_domIdeal]
    set hx := (Hom.toOrderIso f).symm ⟨y, hy⟩ with hhx
    have hmem : hx.1 ∈ Hom.domIdeal (f ≫ g) := by rw [h0]; trivial
    simp only [comp_domIdeal, Set.mem_ofPred_eq] at hmem
    rcases hmem with hmem | ⟨hx', hmem⟩
    · exact hx.2 hmem
    · have hsub : (⟨hx.1, hx'⟩ : ↥(Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ) = hx :=
        Subtype.ext rfl
      rw [hsub, hhx, congrArg Subtype.val ((Hom.toOrderIso f).apply_symm_apply ⟨y, hy⟩)] at hmem
      exact hy' hmem
  let desc : ∀ {Y : IncidenceCategory F} (g : Q ⟶ Y), f ≫ g = 0 → (cokernelObj f ⟶ Y) :=
    fun {Y} g hg =>
      have hdom := hdom_of g hg
      let CDom : Set (F.Carrier (cokernelObj f).toObj) :=
        (fun u => (eQ u : F.Carrier Q.toObj)) ⁻¹' Hom.domIdeal g
      have hCDom : IsLowerSet CDom := fun u₁ u₂ hu h₂ =>
        Hom.isLowerSet_dom g (Subtype.coe_le_coe.mpr (eQ.monotone hu)) h₂
      have hSub : (Hom.domIdeal g : Set (F.Carrier Q.toObj))ᶜ ⊆ (Hom.imgIdeal f)ᶜ :=
        Set.compl_subset_compl.mpr hdom
      let ψ : (CDomᶜ : Set (F.Carrier (cokernelObj f).toObj)) ≃o Hom.imgIdeal g :=
        { toFun := fun u => (Hom.toOrderIso g) ⟨(eQ u.1 : F.Carrier Q.toObj), u.2⟩
          invFun := fun z => ⟨eQ.symm ⟨((Hom.toOrderIso g).symm z : F.Carrier Q.toObj),
            hSub ((Hom.toOrderIso g).symm z).2⟩, by
              have h1 : (eQ (eQ.symm ⟨((Hom.toOrderIso g).symm z : F.Carrier Q.toObj),
                  hSub ((Hom.toOrderIso g).symm z).2⟩) : F.Carrier Q.toObj) =
                  ((Hom.toOrderIso g).symm z : F.Carrier Q.toObj) :=
                congrArg Subtype.val (eQ.apply_symm_apply _)
              change (eQ (eQ.symm ⟨((Hom.toOrderIso g).symm z : F.Carrier Q.toObj),
                hSub ((Hom.toOrderIso g).symm z).2⟩) : F.Carrier Q.toObj) ∉ Hom.domIdeal g
              rw [h1]
              exact ((Hom.toOrderIso g).symm z).2⟩
          left_inv := fun u => by
            apply Subtype.ext; dsimp only
            have hz := congrArg Subtype.val
              ((Hom.toOrderIso g).symm_apply_apply ⟨(eQ u.1 : F.Carrier Q.toObj), u.2⟩)
            simp only [hz, Subtype.coe_eta]
            exact eQ.symm_apply_apply u.1
          right_inv := fun z => Subtype.ext (by
            have h1 : (eQ (eQ.symm ⟨((Hom.toOrderIso g).symm z : F.Carrier Q.toObj),
                hSub ((Hom.toOrderIso g).symm z).2⟩) : F.Carrier Q.toObj) =
                ((Hom.toOrderIso g).symm z : F.Carrier Q.toObj) :=
              congrArg Subtype.val (eQ.apply_symm_apply _)
            have h2 : (⟨(eQ (eQ.symm ⟨((Hom.toOrderIso g).symm z : F.Carrier Q.toObj),
                hSub ((Hom.toOrderIso g).symm z).2⟩) : F.Carrier Q.toObj), by
                  change (eQ (eQ.symm ⟨((Hom.toOrderIso g).symm z : F.Carrier Q.toObj),
                    hSub ((Hom.toOrderIso g).symm z).2⟩) : F.Carrier Q.toObj) ∉ Hom.domIdeal g
                  rw [h1]
                  exact ((Hom.toOrderIso g).symm z).2⟩ :
                ↥(Hom.domIdeal g : Set (F.Carrier Q.toObj))ᶜ) = (Hom.toOrderIso g).symm z :=
              Subtype.ext h1
            change ((Hom.toOrderIso g) ⟨(eQ (eQ.symm ⟨((Hom.toOrderIso g).symm z :
              F.Carrier Q.toObj), hSub ((Hom.toOrderIso g).symm z).2⟩) :
              F.Carrier Q.toObj), _⟩ : F.Carrier Y.toObj) = z
            rw [h2]
            exact congrArg Subtype.val ((Hom.toOrderIso g).apply_symm_apply z))
          map_rel_iff' := fun {u₁ u₂} =>
            Subtype.mk_le_mk.trans ((Hom.toOrderIso g).map_rel_iff.trans
              (Subtype.mk_le_mk.trans eQ.map_rel_iff)) }
      { domIdeal := CDom, imgIdeal := Hom.imgIdeal g
        isLowerSet_dom := hCDom, isLowerSet_img := Hom.isLowerSet_img g
        toOrderIso := ψ
        mem_isoSet := by
          have ht := F.convexSubTransIso_mem Q.toObj hSub (Hom.isLowerSet_dom g).compl.ordConnected
            (Hom.isLowerSet_img f).compl.ordConnected
          have hcomp := F.trans_mem ht (Hom.mem_isoSet g)
          exact F.mem_isoSet_of_eq_left Set.preimage_compl.symm
            (ordConnected_preimage_sub eQ (Hom.isLowerSet_dom g).compl.ordConnected)
            hCDom.compl.ordConnected
            (fun u hu₁ hu₂ => by
              rw [IncidencePosetFamily.inducedIso_apply]
              change (F.inducedIso (Hom.isLowerSet_dom g).compl.ordConnected
                (Hom.isLowerSet_img g).ordConnected (Hom.toOrderIso g))
                (F.convexSubTransIso Q.toObj hSub (Hom.isLowerSet_dom g).compl.ordConnected
                  (Hom.isLowerSet_img f).compl.ordConnected
                  ((F.convexSubEquiv _ _ _).symm ⟨u, hu₁⟩)) =
                (F.convexSubEquiv Y.toObj (Hom.imgIdeal g) _).symm
                  (ψ ((F.convexSubEquiv _ _ _)
                    ((F.convexSubEquiv _ _ _).symm ⟨u, hu₁⟩)))
              rw [IncidencePosetFamily.convexSubTransIso_apply,
                IncidencePosetFamily.inducedIso_apply, OrderIso.apply_symm_apply,
                OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
              rfl)
            hcomp }
  refine CokernelCofork.IsColimit.ofπ _ _ desc (fun {Y} g hg => ?_) (fun {Y} g hg m hm => ?_)
  · have hdom := hdom_of g hg
    refine hom_ext ?_ ?_ ?_
    · ext y
      simp only [comp_domIdeal, cokernelπ_domIdeal, Set.mem_ofPred_eq]
      constructor
      · rintro (hy | ⟨hyf, hy⟩)
        · exact hdom hy
        · change (eQ ((Hom.toOrderIso (cokernelπ f)) ⟨y, hyf⟩) : F.Carrier Q.toObj) ∈
            Hom.domIdeal g at hy
          rwa [coe_cokernelπ_apply] at hy
      · intro hy
        by_cases hyf : y ∈ Hom.imgIdeal f
        · exact Or.inl hyf
        · refine Or.inr ⟨hyf, ?_⟩
          change (eQ ((Hom.toOrderIso (cokernelπ f)) ⟨y, hyf⟩) : F.Carrier Q.toObj) ∈
            Hom.domIdeal g
          rwa [coe_cokernelπ_apply]
    · ext z; simp [desc]
    · intro y hy₁ hy₂
      have hyf : y ∈ (Hom.domIdeal (cokernelπ f) : Set (F.Carrier Q.toObj))ᶜ :=
        fun hy => hy₂ (hdom hy)
      have hy_cdom : ((Hom.toOrderIso (cokernelπ f)) ⟨y, hyf⟩ :
          F.Carrier (cokernelObj f).toObj) ∈
          (Hom.domIdeal (desc g hg) : Set (F.Carrier (cokernelObj f).toObj))ᶜ := by
        change (eQ (eQ.symm ⟨y, hyf⟩) : F.Carrier Q.toObj) ∉ Hom.domIdeal g
        rw [eQ.apply_symm_apply]
        exact hy₂
      rw [comp_toOrderIso_apply (cokernelπ f) (desc g hg) y hy₁ hyf hy_cdom]
      change ((Hom.toOrderIso g) ⟨(eQ (eQ.symm ⟨y, hyf⟩) : F.Carrier Q.toObj), _⟩ :
        F.Carrier Y.toObj) = (Hom.toOrderIso g) ⟨y, hy₂⟩
      simp [eQ]
  · have hm_img : Hom.imgIdeal m = Hom.imgIdeal g := by rw [← hm]; ext z; simp
    refine hom_ext ?_ hm_img ?_
    · ext u
      have hu : (eQ u : F.Carrier Q.toObj) ∈ Hom.domIdeal (cokernelπ f ≫ m) ↔
          u ∈ Hom.domIdeal m := by
        simp only [comp_domIdeal, Set.mem_ofPred_eq]
        constructor
        · rintro (hu' | ⟨_, hu'⟩)
          · exact False.elim ((eQ u).2 hu')
          · have heq : ((Hom.toOrderIso (cokernelπ f)) ⟨(eQ u : F.Carrier Q.toObj), (eQ u).2⟩ :
                F.Carrier (cokernelObj f).toObj) = u := eQ.symm_apply_apply u
            rwa [heq] at hu'
        · intro hu'
          refine Or.inr ⟨(eQ u).2, ?_⟩
          have heq : ((Hom.toOrderIso (cokernelπ f)) ⟨(eQ u : F.Carrier Q.toObj), (eQ u).2⟩ :
              F.Carrier (cokernelObj f).toObj) = u := eQ.symm_apply_apply u
          rwa [heq]
      rw [hm] at hu
      simp only [Set.mem_preimage, desc, eQ] at hu ⊢
      exact hu.symm
    · intro u hum hug
      have hy : (eQ u : F.Carrier Q.toObj) ∈
          (Hom.domIdeal (cokernelπ f ≫ m) : Set (F.Carrier Q.toObj))ᶜ := by
        rw [hm]; exact hug
      have hcomm := hom_toOrderIso_eq_of_eq hm (eQ u : F.Carrier Q.toObj) hy hug
      have hum' : ((Hom.toOrderIso (cokernelπ f)) ⟨(eQ u : F.Carrier Q.toObj), (eQ u).2⟩ :
          F.Carrier (cokernelObj f).toObj) ∈
          (Hom.domIdeal m : Set (F.Carrier (cokernelObj f).toObj))ᶜ := by
        change (eQ.symm ⟨(eQ u : F.Carrier Q.toObj), (eQ u).2⟩ :
          F.Carrier (cokernelObj f).toObj) ∉ Hom.domIdeal m
        simpa using hum
      rw [comp_toOrderIso_apply (cokernelπ f) m (eQ u : F.Carrier Q.toObj) hy (eQ u).2 hum']
        at hcomm
      have heq : ((Hom.toOrderIso (cokernelπ f)) (eQ u) : F.Carrier (cokernelObj f).toObj) = u :=
        eQ.symm_apply_apply u
      have hsub : (⟨((Hom.toOrderIso (cokernelπ f)) (eQ u) : F.Carrier (cokernelObj f).toObj),
          hum'⟩ : ↥(Hom.domIdeal m : Set (F.Carrier (cokernelObj f).toObj))ᶜ) = ⟨u, hum⟩ :=
        Subtype.ext heq
      have hcomm' : ((Hom.toOrderIso m) ⟨((Hom.toOrderIso (cokernelπ f)) (eQ u) :
          F.Carrier (cokernelObj f).toObj), hum'⟩ : F.Carrier Y.toObj) =
          (Hom.toOrderIso g) ⟨(eQ u : F.Carrier Q.toObj), hug⟩ := hcomm
      rw [hsub] at hcomm'
      exact hcomm'

instance instHasCokernels : HasCokernels (IncidenceCategory F) where
  has_colimit f := ⟨⟨⟨CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f),
    isColimitCokernelCofork f⟩⟩⟩

/-- A morphism `f : P ⟶ Q` in `IncidenceCategory F` is a monomorphism iff `Hom.domIdeal f = ∅`. -/
theorem mono_iff_domIdeal_eq_empty {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    Mono f ↔ Hom.domIdeal f = ∅ := by
  constructor
  · intro hf
    have h0 : kernelι f = (0 : kernelObj f ⟶ P) :=
      (cancel_mono f).mp (by rw [kernelι_comp, zero_comp])
    simpa using congrArg Hom.imgIdeal h0
  · intro hf
    refine ⟨fun {X} g₁ g₂ hg => ?_⟩
    have hdom : Hom.domIdeal g₁ = Hom.domIdeal g₂ := by
      ext x
      have hx : x ∈ Hom.domIdeal (g₁ ≫ f) ↔ x ∈ Hom.domIdeal (g₂ ≫ f) := by rw [hg]
      simpa [hf] using hx
    refine hom_ext hdom ?_ ?_
    · ext y
      have hiff : ∀ (h₁ h₂ : X ⟶ P), h₁ ≫ f = h₂ ≫ f → Hom.imgIdeal h₁ ⊆ Hom.imgIdeal h₂ := by
        intro h₁ h₂ h12 u hu
        have hu_compl : u ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ := by
          rw [hf]; exact Set.notMem_empty u
        let z : F.Carrier Q.toObj := (Hom.toOrderIso f) ⟨u, hu_compl⟩
        have hz1 : z ∈ Hom.imgIdeal (h₁ ≫ f) := by
          simp only [comp_imgIdeal, Set.mem_ofPred_eq]
          exact ⟨((Hom.toOrderIso f) ⟨u, hu_compl⟩).2, by simpa [z] using hu⟩
        rw [h12] at hz1
        simp only [comp_imgIdeal, Set.mem_ofPred_eq] at hz1
        obtain ⟨hzf, hu2⟩ := hz1
        have heq : (Hom.toOrderIso f).symm ⟨z, hzf⟩ = ⟨u, hu_compl⟩ := by
          apply (Hom.toOrderIso f).injective; simp [z]
        simpa [heq] using hu2
      exact ⟨fun hy => hiff g₁ g₂ hg hy, fun hy => hiff g₂ g₁ hg.symm hy⟩
    · intro x hx₁ hx₂
      have h1 : ((Hom.toOrderIso g₁) ⟨x, hx₁⟩ : F.Carrier P.toObj) ∈
          (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ := by rw [hf]; exact Set.notMem_empty _
      have h2 : ((Hom.toOrderIso g₂) ⟨x, hx₂⟩ : F.Carrier P.toObj) ∈
          (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ := by rw [hf]; exact Set.notMem_empty _
      have hx1' : x ∈ (Hom.domIdeal (g₁ ≫ f) : Set (F.Carrier X.toObj))ᶜ := by
        change x ∉ Hom.domIdeal (g₁ ≫ f); simpa [hf] using hx₁
      have hx2' : x ∈ (Hom.domIdeal (g₂ ≫ f) : Set (F.Carrier X.toObj))ᶜ := by
        change x ∉ Hom.domIdeal (g₂ ≫ f); simpa [hf] using hx₂
      have hcomm := hom_toOrderIso_eq_of_eq hg x hx1' hx2'
      rw [comp_toOrderIso_apply g₁ f x hx1' hx₁ h1,
        comp_toOrderIso_apply g₂ f x hx2' hx₂ h2] at hcomm
      exact Subtype.ext_iff.mp ((Hom.toOrderIso f).injective (Subtype.ext hcomm))

/-- A morphism `f : P ⟶ Q` in `IncidenceCategory F` is an epimorphism iff
`Hom.imgIdeal f = Set.univ`. -/
theorem epi_iff_imgIdeal_eq_univ {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    Epi f ↔ Hom.imgIdeal f = Set.univ := by
  constructor
  · intro hf
    have h0 : cokernelπ f = (0 : Q ⟶ cokernelObj f) :=
      (cancel_epi f).mp (by rw [comp_cokernelπ, comp_zero])
    simpa using congrArg Hom.domIdeal h0
  · intro hf
    refine ⟨fun {Y} g₁ g₂ hg => ?_⟩
    have himg : Hom.imgIdeal g₁ = Hom.imgIdeal g₂ := by
      ext z
      have hz : z ∈ Hom.imgIdeal (f ≫ g₁) ↔ z ∈ Hom.imgIdeal (f ≫ g₂) := by rw [hg]
      simpa [hf] using hz
    have hdom : Hom.domIdeal g₁ = Hom.domIdeal g₂ := by
      ext y
      have hyf : y ∈ Hom.imgIdeal f := by rw [hf]; trivial
      let x := (Hom.toOrderIso f).symm ⟨y, hyf⟩
      have hx : x.1 ∈ Hom.domIdeal (f ≫ g₁) ↔ x.1 ∈ Hom.domIdeal (f ≫ g₂) := by rw [hg]
      simp only [comp_domIdeal, Set.mem_ofPred_eq] at hx
      constructor
      · intro hy₁
        rcases hx.mp (Or.inr ⟨x.2, by simpa [x] using hy₁⟩) with hbad | ⟨_, hy₂⟩
        · exact False.elim (x.2 hbad)
        · simpa [x] using hy₂
      · intro hy₂
        rcases hx.mpr (Or.inr ⟨x.2, by simpa [x] using hy₂⟩) with hbad | ⟨_, hy₁⟩
        · exact False.elim (x.2 hbad)
        · simpa [x] using hy₁
    refine hom_ext hdom himg ?_
    · intro y hy₁ hy₂
      have hyf : y ∈ Hom.imgIdeal f := by rw [hf]; trivial
      let x := (Hom.toOrderIso f).symm ⟨y, hyf⟩
      have hx1 : x.1 ∈ (Hom.domIdeal (f ≫ g₁) : Set (F.Carrier P.toObj))ᶜ := by
        simp only [comp_domIdeal, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists]
        exact ⟨x.2, fun _ => by simpa [x] using hy₁⟩
      have hx2 : x.1 ∈ (Hom.domIdeal (f ≫ g₂) : Set (F.Carrier P.toObj))ᶜ := by
        simp only [comp_domIdeal, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists]
        exact ⟨x.2, fun _ => by simpa [x] using hy₂⟩
      have hcomm := hom_toOrderIso_eq_of_eq hg x.1 hx1 hx2
      rw [comp_toOrderIso_apply f g₁ x.1 hx1 x.2 (by simpa [x] using hy₁),
        comp_toOrderIso_apply f g₂ x.1 hx2 x.2 (by simpa [x] using hy₂)] at hcomm
      simpa [x] using hcomm


end KernelsAndCokernels

end IncidenceCategory

end CategoryTheory
