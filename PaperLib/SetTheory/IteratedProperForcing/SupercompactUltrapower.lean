module

public import PaperLib.SetTheory.IteratedProperForcing.ClassUltrapower

/-!
# Supercompact Ultrapowers, Closure, and Projection Preservation

For any fine normal ultrafilter `U` on `Cardinal.SmallSubsets κ lam`
($\aleph_0 < \kappa \le \lambda$), the Mostowski-collapsed class ultrapower
`(Ultrafilter.ultModel U, Ultrafilter.ultEmbed U)`:

1. Represents the diagonal set `j '' lam` and `κ` via `diagFun` and `diagSubFun`.
2. Satisfies `ZFClass.IsLambdaSupercompactEmbedding κ lam`, contains every set `z` with
   `z.transitiveClosure.card ≤ lam`, and preserves guessing pairs `⟨κ, x⟩ ∈ j(L)` under
   canonical restriction projections `W.map (projSmallSubsets hlamμ)` whenever
   `x.transitiveClosure.card ≤ lam`.

## Main declarations

- `Ultrafilter.diagFun`, `Ultrafilter.diagSubFun`, `Ultrafilter.mem_ultCollapse_diagFun`,
  `Ultrafilter.ultCollapse_diagSubFun`,
  `Ultrafilter.IsFineNormalOnSmallSubsets.isLambdaSupercompactEmbedding`,
  `ZFClass.IsLambdaSupercompactEmbedding.of_le`, `Cardinal.projSmallSubsets`,
  `Ultrafilter.IsFineNormalOnSmallSubsets.map_proj`,
  `Ultrafilter.IsFineNormalOnSmallSubsets.mem_ultModel_of_card_tc_le`,
  `Ultrafilter.IsFineNormalOnSmallSubsets.mem_ultModel_of_mem_vonNeumann`,
  `Ultrafilter.IsFineNormalOnSmallSubsets.proj_pair_mem_ultEmbed`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Ordinal

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).1

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).2

@[simp] private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) :
    toOrd (mkOrd a ha) = a := by simp [toOrd]

private lemma toOrd_injective {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

private lemma mkOrd_toOrd {o : Ordinal.{u}} (x : o.ToType) :
    mkOrd (toOrd x) (toOrd_lt x) = x :=
  toOrd_injective (toOrd_mk (toOrd_lt x))

namespace Ultrafilter

/-! ### 3. Fine Normal Ultrafilters on $\mathcal{P}_\kappa(\lambda)$ and Projections -/

section FineNormalUltrapower

variable {κ lam : Cardinal.{u}}

/-- The diagonal subset function `x ↦ ofOrdinalSub lam.ord x.1` on `SmallSubsets κ lam`. -/
noncomputable def diagFun (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
  ZFSet.ofOrdinalSub lam.ord x.1

/-- The restricted diagonal function `x ↦ x ∩ κ` on `SmallSubsets κ lam` for `κ ≤ lam`. -/
noncomputable def diagSubFun (hκlam : κ ≤ lam) (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
  ZFSet.ofOrdinalSub κ.ord
    {a : κ.ord.ToType |
      Ordinal.ToType.mk ⟨((Ordinal.ToType.mk (o := κ.ord)).symm a).1,
        ((Ordinal.ToType.mk (o := κ.ord)).symm a).2.trans_le (Cardinal.ord_le_ord.mpr hκlam)⟩ ∈ x.1}

@[simp]
theorem mem_diagSubFun_iff (hκlam : κ ≤ lam) (x : Cardinal.SmallSubsets κ lam) (u : ZFSet.{u}) :
    u ∈ diagSubFun hκlam x ↔ u ∈ ZFSet.ofOrdinalSub lam.ord x.1 ∧ u ∈ κ.ord.toZFSet := by
  simp only [diagSubFun, ZFSet.mem_ofOrdinalSub_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨Ordinal.ToType.mk ⟨((Ordinal.ToType.mk (o := κ.ord)).symm a).1,
        ((Ordinal.ToType.mk (o := κ.ord)).symm a).2.trans_le (Cardinal.ord_le_ord.mpr hκlam)⟩,
        ha, ?_⟩,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.ToType.mk (o := κ.ord)).symm a).2⟩
    simp [OrderIso.symm_apply_apply]
  · rintro ⟨⟨b, hb, rfl⟩, huκ⟩
    have hlt : ((Ordinal.ToType.mk (o := lam.ord)).symm b).1 < κ.ord :=
      Ordinal.toZFSet_mem_toZFSet_iff.mp huκ
    refine ⟨Ordinal.ToType.mk ⟨((Ordinal.ToType.mk (o := lam.ord)).symm b).1, hlt⟩, ?_, ?_⟩
    · simp only [OrderIso.symm_apply_apply, Subtype.coe_eta, OrderIso.apply_symm_apply]
      exact hb
    · simp [OrderIso.symm_apply_apply]

private lemma exists_surj_of_card_le {lam : Cardinal.{u}} {z : ZFSet.{u}}
    (hne : z.Nonempty) (hcard : z.card ≤ lam) :
    ∃ surj : lam.ord.ToType → ZFSet.{u}, (∀ a, surj a ∈ z) ∧ (∀ y ∈ z, ∃ a, surj a = y) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  have hmk_le : #(Shrink.{u} z) ≤ #lam.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    have hEq : #(Shrink.{u} z) = z.card :=
      Cardinal.lift_inj.mp ((Cardinal.lift_mk_shrink''.{u + 1, u} z).trans
        ZFSet.cardinalMk_coe_sort)
    exact hEq ▸ hcard
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp hmk_le
  let surj : lam.ord.ToType → ZFSet.{u} := fun a ↦
    if h : ∃ s : Shrink.{u} z, ι s = a then ((equivShrink.{u} z).symm (Classical.choose h)).1
    else y₀
  refine ⟨surj, fun a ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [surj]
    split_ifs with h
    · exact ((equivShrink.{u} z).symm (Classical.choose h)).2
    · exact hy₀
  · let s := equivShrink.{u} z ⟨y, hy⟩
    refine ⟨ι s, ?_⟩
    have hex : ∃ s' : Shrink.{u} z, ι s' = ι s := ⟨s, rfl⟩
    have hch : Classical.choose hex = s := ι.injective (Classical.choose_spec hex)
    dsimp only [surj]
    rw [dite_eq_left hex, hch]
    simp [s]

private lemma ultCollapse_iUnion_smallSubsets {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hU : U.IsFineNormalOnSmallSubsets)
    (hwf : WellFounded (ultMem U))
    {gf : lam.ord.ToType → Cardinal.SmallSubsets κ lam → ZFSet.{u}}
    {F : lam.ord.ToType → ZFSet.{u}}
    (hgf : ∀ a, ultCollapse U hwf (Quotient.mk (ultSetoid U) (gf a)) = F a) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ ZFSet.iUnion fun a : x.1 ↦ {gf a.1 x}) =
      ZFSet.iUnion fun a : lam.ord.ToType ↦ {F a} := by
  classical
  have hlam_pos : (0 : Ordinal.{u}) < lam.ord :=
    Cardinal.ord_pos.mpr ((Cardinal.aleph0_pos.trans hω).trans_le hκlam)
  have hreg := (Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive.mp hU).2.2
  ext y
  simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton]
  constructor
  · intro hy
    obtain ⟨h, hh, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hy
    have hex : ∀ x : Cardinal.SmallSubsets κ lam,
        h x ∈ (ZFSet.iUnion fun a : x.1 ↦ {gf a.1 x}) → ∃ a ∈ x.1, h x = gf a x := fun _ hx ↦ by
      obtain ⟨a, ha⟩ := ZFSet.mem_iUnion.mp hx
      exact ⟨a.1, a.2, ZFSet.mem_singleton.mp ha⟩
    let r : Cardinal.SmallSubsets κ lam → lam.ord.ToType := fun x ↦
      if hx : h x ∈ (ZFSet.iUnion fun a : x.1 ↦ {gf a.1 x}) then
        Classical.choose (hex x hx)
      else mkOrd 0 hlam_pos
    obtain ⟨a, ha⟩ := hreg r (Filter.mem_of_superset hh fun x hx ↦ by
      dsimp only [Set.mem_ofPred_eq] at hx ⊢
      dsimp only [r]
      rw [dite_eq_left hx]
      exact (Classical.choose_spec (hex x hx)).1)
    refine ⟨a, ?_⟩
    rw [← hgf a, ultCollapse_inj, ult_mk_eq]
    refine Filter.mem_of_superset (Filter.inter_mem hh ha) fun x ⟨hxh, hxa⟩ ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at hxh hxa ⊢
    have hrx : Classical.choose (hex x hxh) = a := by
      dsimp only [r] at hxa
      rwa [dite_eq_left hxh] at hxa
    rw [(Classical.choose_spec (hex x hxh)).2, hrx]
  · rintro ⟨a, rfl⟩
    rw [← hgf a, ultCollapse_mem_iff, ultMem_mk]
    exact Filter.mem_of_superset (hU.2.1 a) fun x hx ↦
      ZFSet.mem_iUnion.mpr ⟨⟨a, hx⟩, ZFSet.mem_singleton.mpr rfl⟩

/-- The collapsed diagonal function `[diagFun]_U` consists precisely of the images
`ultEmbed U hwf α.toZFSet` for ordinals `α < lam.ord`. -/
theorem mem_ultCollapse_diagFun {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hU : U.IsFineNormalOnSmallSubsets)
    (hwf : WellFounded (ultMem U)) {z : ZFSet.{u}} :
    z ∈ ultCollapse U hwf (Quotient.mk (ultSetoid U) (diagFun (κ := κ) (lam := lam))) ↔
      ∃ α < lam.ord, z = ultEmbed U hwf α.toZFSet := by
  classical
  have hlam_pos : (0 : Ordinal.{u}) < lam.ord :=
    Cardinal.ord_pos.mpr ((Cardinal.aleph0_pos.trans hω).trans_le hκlam)
  have hreg := (Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive.mp hU).2.2
  constructor
  · intro hz
    obtain ⟨f, hf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
    have hex : ∀ x : Cardinal.SmallSubsets κ lam, f x ∈ diagFun x →
        ∃ a ∈ x.1, f x = (toOrd a).toZFSet := fun _ hx ↦
      ZFSet.mem_ofOrdinalSub_iff.mp hx
    let r : Cardinal.SmallSubsets κ lam → lam.ord.ToType := fun x ↦
      if hx : f x ∈ diagFun x then Classical.choose (hex x hx) else mkOrd 0 hlam_pos
    have hr_mem : {x : Cardinal.SmallSubsets κ lam | r x ∈ x.1} ∈ U :=
      Filter.mem_of_superset hf fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [r]
        rw [dite_eq_left hx]
        exact (Classical.choose_spec (hex x hx)).1
    obtain ⟨a, ha⟩ := hreg r hr_mem
    refine ⟨toOrd a, toOrd_lt a, ?_⟩
    rw [ultEmbed_def, ultCollapse_inj, ult_mk_eq]
    refine Filter.mem_of_superset (Filter.inter_mem hf ha) fun x ⟨hxf, hxa⟩ ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at hxf hxa ⊢
    have hfx := (Classical.choose_spec (hex x hxf)).2
    have hrx : Classical.choose (hex x hxf) = a := by
      dsimp only [r] at hxa
      rwa [dite_eq_left hxf] at hxa
    rw [hfx, hrx]
  · rintro ⟨α, hα, rfl⟩
    rw [ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
    refine Filter.mem_of_superset (hU.2.1 (mkOrd α hα)) fun x hx ↦ ?_
    dsimp only [diagFun, Set.mem_ofPred_eq] at hx ⊢
    exact ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd α hα, hx, by simp [mkOrd]⟩

/-- The collapsed restricted diagonal function `[diagSubFun hκlam]_U` represents `κ.ord.toZFSet` in
the ultrapower of a fine normal ultrafilter on `SmallSubsets κ lam`. -/
theorem ultCollapse_diagSubFun {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hU : U.IsFineNormalOnSmallSubsets)
    (hwf : WellFounded (ultMem U)) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) (diagSubFun hκlam)) = κ.ord.toZFSet := by
  classical
  have hlam_pos : (0 : Ordinal.{u}) < lam.ord :=
    Cardinal.ord_pos.mpr ((Cardinal.aleph0_pos.trans hω).trans_le hκlam)
  have hreg := (Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive.mp hU).2.2
  ext z
  constructor
  · intro hz
    obtain ⟨f, hf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
    have hex : ∀ x : Cardinal.SmallSubsets κ lam, f x ∈ diagSubFun hκlam x →
        ∃ a : κ.ord.ToType,
          mkOrd (toOrd a) ((toOrd_lt a).trans_le (Cardinal.ord_le_ord.mpr hκlam)) ∈ x.1 ∧
          f x = (toOrd a).toZFSet := fun _ hx ↦
      ZFSet.mem_ofOrdinalSub_iff.mp hx
    let r : Cardinal.SmallSubsets κ lam → lam.ord.ToType := fun x ↦
      if hx : f x ∈ diagSubFun hκlam x then
        mkOrd (toOrd (Classical.choose (hex x hx)))
          ((toOrd_lt _).trans_le (Cardinal.ord_le_ord.mpr hκlam))
      else mkOrd 0 hlam_pos
    have hr_mem : {x : Cardinal.SmallSubsets κ lam | r x ∈ x.1} ∈ U :=
      Filter.mem_of_superset hf fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [r]
        rw [dite_eq_left hx]
        exact (Classical.choose_spec (hex x hx)).1
    obtain ⟨b, hb⟩ := hreg r hr_mem
    obtain ⟨x₀, hxf₀, hxb₀⟩ := U.nonempty_of_mem (Filter.inter_mem hf hb)
    dsimp only [Set.mem_ofPred_eq] at hxf₀ hxb₀
    have hb_lt : toOrd b < κ.ord := by
      have hrb : r x₀ = b := hxb₀
      rw [← hrb]
      dsimp only [r]
      rw [dite_eq_left hxf₀, toOrd_mk]
      exact toOrd_lt _
    have hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U) f) =
        ultEmbed U hwf (toOrd b).toZFSet := by
      rw [ultEmbed_def, ultCollapse_inj, ult_mk_eq]
      refine Filter.mem_of_superset (Filter.inter_mem hf hb) fun x ⟨hxf, hxb⟩ ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hxf hxb ⊢
      have hrx : toOrd (r x) = toOrd b := congrArg toOrd hxb
      dsimp only [r] at hrx
      rw [dite_eq_left hxf, toOrd_mk] at hrx
      rw [(Classical.choose_spec (hex x hxf)).2, hrx]
    rw [hEq, ultEmbed_toZFSet_eq_self U hwf hU.1 hb_lt]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb_lt
  · intro hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    rw [← ultEmbed_toZFSet_eq_self U hwf hU.1 hα, ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
    refine Filter.mem_of_superset
      (hU.2.1 (mkOrd α (hα.trans_le (Cardinal.ord_le_ord.mpr hκlam)))) fun x hx ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    refine ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd α hα, ?_, by simp [mkOrd]⟩
    simpa [mkOrd] using hx

/-- Every fine normal ultrafilter on `SmallSubsets κ lam` induces a `lam`-supercompact
elementary embedding `(ultModel U, ultEmbed U)` with critical point `κ`. -/
theorem IsFineNormalOnSmallSubsets.isLambdaSupercompactEmbedding
    {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hU : U.IsFineNormalOnSmallSubsets) :
    ZFClass.IsLambdaSupercompactEmbedding κ lam
      (ultModel U (wellFounded_ultMem U hω hU.1))
      (ultEmbed U (wellFounded_ultMem U hω hU.1)) := by
  classical
  let hwf := wellFounded_ultMem U hω hU.1
  have htr : (ultModel U hwf).IsTransitiveClass := isTransitiveClass_ultModel U hwf
  have hj : ZFClass.IsElementaryEmbedding Set.univ (ultModel U hwf) (ultEmbed U hwf) :=
    isElementaryEmbedding_ultEmbed U hwf
  have hM : (ultModel U hwf).IsInnerModelZFC := isInnerModelZFC_ultModel U hwf
  -- Pointwise order-type collapse of `x.1` inside `κ.ord`
  let rx (x : Cardinal.SmallSubsets κ lam) : x.1 → x.1 → Prop :=
    fun a b ↦ a.1 < b.1
  have hwo : ∀ x : Cardinal.SmallSubsets κ lam, IsWellOrder x.1 (rx x) := fun x ↦
    { trichotomous := fun a b h₁ h₂ ↦ Subtype.ext (le_antisymm (not_lt.mp h₂) (not_lt.mp h₁))
      wf := InvImage.wf Subtype.val wellFounded_lt }
  let otp (x : Cardinal.SmallSubsets κ lam) : Ordinal.{u} :=
    @Ordinal.type x.1 (rx x) (hwo x)
  let pos (x : Cardinal.SmallSubsets κ lam) (a : x.1) : Ordinal.{u} :=
    @Ordinal.typein x.1 (rx x) (hwo x) a
  have hotp_lt : ∀ x : Cardinal.SmallSubsets κ lam, otp x < κ.ord := fun x ↦ by
    refine Cardinal.lt_ord.mpr ?_
    rw [show (otp x).card = #x.1 from @Ordinal.card_type x.1 (rx x) (hwo x)]
    exact x.2
  let isoGraph (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
    ZFSet.iUnion fun a : x.1 ↦ {ZFSet.pair (pos x a).toZFSet (toOrd a.1).toZFSet}
  let memRel (B : ZFSet.{u}) : ZFSet.{u} :=
    (B.prod B).sep fun p ↦ ∃ u ∈ B, ∃ v ∈ B, p = ZFSet.pair u v ∧ u ∈ v
  let D : ZFSet.{u} := ultCollapse U hwf (Quotient.mk (ultSetoid U) (diagFun (κ := κ) (lam := lam)))
  let η : ZFSet.{u} := ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ (otp x).toZFSet)
  let E : ZFSet.{u} := ultCollapse U hwf (Quotient.mk (ultSetoid U) isoGraph)
  let R : ZFSet.{u} := memRel D
  have hR_eq : ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ memRel (diagFun x)) = R := by
    ext p
    rw [mem_ultCollapse_mk_iff]
    change _ ↔ p ∈ (D.prod D).sep _
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hprod : ultCollapse U hwf (Quotient.mk (ultSetoid U) h) ∈ D.prod D := by
        rw [← ultCollapse_prod, ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset hh fun _ hx ↦ (ZFSet.mem_sep.mp hx).1
      have hex : ∀ x : Cardinal.SmallSubsets κ lam, h x ∈ memRel (diagFun x) →
          ∃ u ∈ diagFun x, ∃ v ∈ diagFun x, h x = ZFSet.pair u v ∧ u ∈ v := fun _ hx ↦
        (ZFSet.mem_sep.mp hx).2
      let uf (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
        if hx : h x ∈ memRel (diagFun x) then Classical.choose (hex x hx) else ∅
      let vf (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
        if hx : h x ∈ memRel (diagFun x) then
          Classical.choose (Classical.choose_spec (hex x hx)).2
        else ∅
      refine ⟨hprod, ultCollapse U hwf (Quotient.mk (ultSetoid U) uf), ?_,
        ultCollapse U hwf (Quotient.mk (ultSetoid U) vf), ?_, ?_, ?_⟩
      · rw [ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset hh fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [uf]
          rw [dite_eq_left hx]
          exact (Classical.choose_spec (hex x hx)).1
      · rw [ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset hh fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [vf]
          rw [dite_eq_left hx]
          exact (Classical.choose_spec (Classical.choose_spec (hex x hx)).2).1
      · rw [← ultCollapse_pair, ultCollapse_inj, ult_mk_eq]
        exact Filter.mem_of_superset hh fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [uf, vf]
          rw [dite_eq_left hx, dite_eq_left hx]
          exact (Classical.choose_spec (Classical.choose_spec (hex x hx)).2).2.1
      · rw [ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset hh fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [uf, vf]
          rw [dite_eq_left hx, dite_eq_left hx]
          exact (Classical.choose_spec (Classical.choose_spec (hex x hx)).2).2.2
    · rintro ⟨_, u, hu, v, hv, rfl, huv⟩
      obtain ⟨uf, huf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hu
      obtain ⟨vf, hvf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hv
      have huvU : {x | uf x ∈ vf x} ∈ U := (ultCollapse_mem_iff U hwf).mp huv
      exact ⟨fun x ↦ ZFSet.pair (uf x) (vf x),
        Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem huf hvf) huvU)
          fun x ⟨⟨h1, h2⟩, h3⟩ ↦ ZFSet.mem_sep.mpr
            ⟨ZFSet.pair_mem_prod.mpr ⟨h1, h2⟩, uf x, h1, vf x, h2, rfl, h3⟩,
        ultCollapse_pair U hwf uf vf⟩
  -- Pointwise `IsZFOrdRelIso` for `isoGraph x`
  have hiso_pt : ∀ x : Cardinal.SmallSubsets κ lam,
      ZFSet.IsZFOrdRelIso (isoGraph x) (otp x).toZFSet (diagFun x) (memRel (diagFun x)) := by
    intro x
    have hpos_inj : ∀ a b : x.1, pos x a = pos x b → a = b := fun a b hEq ↦
      (@Ordinal.typein_inj x.1 (rx x) (hwo x)).mp hEq
    refine ⟨ZFSet.isOrdinal_toZFSet (otp x), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, ha⟩ := ZFSet.mem_iUnion.mp hp
      rw [ZFSet.mem_singleton.mp ha, ZFSet.pair_mem_prod]
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (@Ordinal.typein_lt_type x.1 (rx x) (hwo x) a),
        ZFSet.mem_ofOrdinalSub_iff.mpr ⟨a.1, a.2, rfl⟩⟩
    · intro u hu
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      obtain ⟨a, ha⟩ := @Ordinal.typein_surj x.1 (rx x) (hwo x) β hβ
      refine ⟨(toOrd a.1).toZFSet,
        ZFSet.mem_iUnion.mpr ⟨a, ZFSet.mem_singleton.mpr (by rw [show pos x a = β from ha])⟩,
        fun w hw ↦ ?_⟩
      obtain ⟨a', ha'⟩ := ZFSet.mem_iUnion.mp hw
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp ha')
      have haEq : a' = a := hpos_inj a' a ((Ordinal.toZFSet_injective h1).symm.trans ha.symm)
      exact h2.trans (by rw [haEq])
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hv
      exact ⟨(pos x ⟨a, ha⟩).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (@Ordinal.typein_lt_type x.1 (rx x) (hwo x) ⟨a, ha⟩),
        ZFSet.mem_iUnion.mpr ⟨⟨a, ha⟩, ZFSet.mem_singleton.mpr rfl⟩⟩
    · intro u₁ _ u₂ _ v₁ hv₁ v₂ hv₂ hp₁ hp₂
      obtain ⟨a₁, ha₁⟩ := ZFSet.mem_iUnion.mp hp₁
      obtain ⟨a₂, ha₂⟩ := ZFSet.mem_iUnion.mp hp₂
      obtain ⟨hu₁, hv₁Eq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp ha₁)
      obtain ⟨hu₂, hv₂Eq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp ha₂)
      rw [hu₁, hu₂, hv₁Eq, hv₂Eq, Ordinal.toZFSet_mem_toZFSet_iff]
      simp only [memRel, ZFSet.mem_sep]
      constructor
      · intro hlt
        have hra : rx x a₁ a₂ := (@Ordinal.typein_lt_typein x.1 (rx x) (hwo x)).mp hlt
        have hord_lt : toOrd a₁.1 < toOrd a₂.1 :=
          Subtype.coe_lt_coe.mpr ((Ordinal.ToType.mk (o := lam.ord)).symm.strictMono hra)
        refine ⟨ZFSet.pair_mem_prod.mpr ⟨hv₁Eq ▸ hv₁, hv₂Eq ▸ hv₂⟩,
          _, hv₁Eq ▸ hv₁, _, hv₂Eq ▸ hv₂, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hord_lt⟩
      · rintro ⟨_, u, _, v, _, hpeq, huv⟩
        obtain ⟨hpu, hpv⟩ := ZFSet.pair_injective hpeq
        have hord_lt : toOrd a₁.1 < toOrd a₂.1 :=
          Ordinal.toZFSet_mem_toZFSet_iff.mp (hpu ▸ hpv ▸ huv)
        have hra : rx x a₁ a₂ :=
          (Ordinal.ToType.mk (o := lam.ord)).symm.strictMono.lt_iff_lt.mp
            (Subtype.coe_lt_coe.mp hord_lt)
        exact (@Ordinal.typein_lt_typein x.1 (rx x) (hwo x)).mpr hra
  -- Lift `IsZFOrdRelIso` to `(E, η, D, R)` via ultrapower
  have hη_ord : η.IsOrdinal := by
    have hη_sub : η ∈ ultEmbed U hwf κ.ord.toZFSet := by
      rw [ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset U.univ_sets fun x _ ↦
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (hotp_lt x)
    exact (hj.isOrdinal_map htr (ZFSet.isOrdinal_toZFSet κ.ord)).mem hη_sub
  have hE_iso : ZFSet.IsZFOrdRelIso E η D R := by
    refine ⟨hη_ord, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      rw [← ultCollapse_prod]
      obtain ⟨h, hh, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hp
      rw [ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hh fun x hx ↦ (hiso_pt x).2.1.1 hx
    · intro u hu
      obtain ⟨uf, huf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hu
      have hex : ∀ x : Cardinal.SmallSubsets κ lam, uf x ∈ (otp x).toZFSet →
          ∃ v, ZFSet.pair (uf x) v ∈ isoGraph x := fun x hx ↦
        let ⟨v, hv, _⟩ := (hiso_pt x).2.1.2 (uf x) hx; ⟨v, hv⟩
      let vf (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
        if hx : uf x ∈ (otp x).toZFSet then Classical.choose (hex x hx) else ∅
      refine ⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) vf), ?_, fun w hw ↦ ?_⟩
      · dsimp only
        rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset huf fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [vf]
          rw [dite_eq_left hx]
          exact Classical.choose_spec (hex x hx)
      · have hwM : w ∈ ultModel U hwf :=
          htr.mem_of_mem (htr.mem_of_mem (htr.mem_of_mem (ultCollapse_mem_ultModel U hwf _) hw)
            (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
            (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
        obtain ⟨wf, rfl⟩ := (mem_ultModel_iff U hwf).mp hwM
        rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk] at hw
        rw [ultCollapse_inj, ult_mk_eq]
        refine Filter.mem_of_superset (Filter.inter_mem huf hw) fun x ⟨h1, h2⟩ ↦ ?_
        dsimp only [Set.mem_ofPred_eq] at h1 h2 ⊢
        have hspec : ZFSet.pair (uf x) (vf x) ∈ isoGraph x := by
          dsimp only [vf]
          rw [dite_eq_left h1]
          exact Classical.choose_spec (hex x h1)
        exact ((hiso_pt x).2.1.2 (uf x) h1).unique h2 hspec
    · intro v hv
      obtain ⟨vf, hvf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hv
      have hex : ∀ x : Cardinal.SmallSubsets κ lam, vf x ∈ diagFun x →
          ∃ u ∈ (otp x).toZFSet, ZFSet.pair u (vf x) ∈ isoGraph x := fun x hx ↦
        (hiso_pt x).2.2.1 (vf x) hx
      let uf (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
        if hx : vf x ∈ diagFun x then Classical.choose (hex x hx) else ∅
      refine ⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) uf), ?_, ?_⟩
      · rw [ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset hvf fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [uf]
          rw [dite_eq_left hx]
          exact (Classical.choose_spec (hex x hx)).1
      · rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset hvf fun x hx ↦ by
          dsimp only [Set.mem_ofPred_eq] at hx ⊢
          dsimp only [uf]
          rw [dite_eq_left hx]
          exact (Classical.choose_spec (hex x hx)).2
    · intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂
      obtain ⟨uf₁, huf₁, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hu₁
      obtain ⟨uf₂, huf₂, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hu₂
      obtain ⟨vf₁, hvf₁, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hv₁
      obtain ⟨vf₂, hvf₂, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hv₂
      rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk] at hp₁ hp₂
      rw [← hR_eq, ← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk,
        ultCollapse_mem_iff, ultMem_mk]
      have hctx : {x | uf₁ x ∈ (otp x).toZFSet ∧ uf₂ x ∈ (otp x).toZFSet ∧
          vf₁ x ∈ diagFun x ∧ vf₂ x ∈ diagFun x ∧
          ZFSet.pair (uf₁ x) (vf₁ x) ∈ isoGraph x ∧
          ZFSet.pair (uf₂ x) (vf₂ x) ∈ isoGraph x} ∈ U :=
        Filter.inter_mem huf₁ (Filter.inter_mem huf₂ (Filter.inter_mem hvf₁
          (Filter.inter_mem hvf₂ (Filter.inter_mem hp₁ hp₂))))
      constructor
      · intro hlt
        refine Filter.mem_of_superset (Filter.inter_mem hctx hlt)
          fun x ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ ↦
            ((hiso_pt x).2.2.2 _ h1 _ h2 _ h3 _ h4 h5 h6).mp h7
      · intro hlt
        refine Filter.mem_of_superset (Filter.inter_mem hctx hlt)
          fun x ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ ↦
            ((hiso_pt x).2.2.2 _ h1 _ h2 _ h3 _ h4 h5 h6).mpr h7
  -- Canonical order isomorphism `E' : lam.ord.toZFSet ≃o (D, R)` via `α ↦ j(α)`
  let E' : ZFSet.{u} :=
    ZFSet.iUnion fun a : lam.ord.ToType ↦
      {ZFSet.pair (toOrd a).toZFSet (ultEmbed U hwf (toOrd a).toZFSet)}
  have hE'_iso : ZFSet.IsZFOrdRelIso E' lam.ord.toZFSet D R := by
    refine ⟨ZFSet.isOrdinal_toZFSet lam.ord, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, ha⟩ := ZFSet.mem_iUnion.mp hp
      rw [ZFSet.mem_singleton.mp ha, ZFSet.pair_mem_prod]
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a),
        (mem_ultCollapse_diagFun hω hκlam hU hwf).mpr ⟨toOrd a, toOrd_lt a, rfl⟩⟩
    · intro u hu
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      refine ⟨ultEmbed U hwf α.toZFSet,
        ZFSet.mem_iUnion.mpr ⟨mkOrd α hα, ZFSet.mem_singleton.mpr (by simp)⟩, fun w hw ↦ ?_⟩
      obtain ⟨a, ha⟩ := ZFSet.mem_iUnion.mp hw
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp ha)
      rw [h2, ← h1]
    · intro v hv
      obtain ⟨α, hα, rfl⟩ := (mem_ultCollapse_diagFun hω hκlam hU hwf).mp hv
      exact ⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα,
        ZFSet.mem_iUnion.mpr ⟨mkOrd α hα, ZFSet.mem_singleton.mpr (by simp)⟩⟩
    · intro u₁ _ u₂ _ v₁ hv₁ v₂ hv₂ hp₁ hp₂
      obtain ⟨a₁, ha₁⟩ := ZFSet.mem_iUnion.mp hp₁
      obtain ⟨a₂, ha₂⟩ := ZFSet.mem_iUnion.mp hp₂
      obtain ⟨hu₁, hv₁Eq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp ha₁)
      obtain ⟨hu₂, hv₂Eq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp ha₂)
      rw [hu₁, hu₂, hv₁Eq, hv₂Eq]
      simp only [R, memRel, ZFSet.mem_sep]
      constructor
      · intro hlt
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨hv₁Eq ▸ hv₁, hv₂Eq ▸ hv₂⟩,
          _, hv₁Eq ▸ hv₁, _, hv₂Eq ▸ hv₂, rfl, (hj.map_mem_iff trivial trivial).mpr hlt⟩
      · rintro ⟨_, u, _, v, _, hpeq, huv⟩
        obtain ⟨hpu, hpv⟩ := ZFSet.pair_injective hpeq
        exact (hj.map_mem_iff trivial trivial).mp (hpu ▸ hpv ▸ huv)
  -- By uniqueness of `IsZFOrdRelIso`, `η = lam.ord.toZFSet` and `E = E'`!
  obtain ⟨hη_eq, hE_eq⟩ := hE_iso.unique hE'_iso
  have hlam_mem : lam.ord.toZFSet ∈ ultEmbed U hwf κ.ord.toZFSet := by
    rw [← hη_eq, ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
    exact Filter.mem_of_superset U.univ_sets fun x _ ↦
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (hotp_lt x)
  have hκ_mem : κ.ord.toZFSet ∈ ultEmbed U hwf κ.ord.toZFSet := by
    rcases (Cardinal.ord_le_ord.mpr hκlam).eq_or_lt with hEq | hlt
    · exact hEq ▸ hlam_mem
    · exact (hj.isOrdinal_map htr (ZFSet.isOrdinal_toZFSet κ.ord)).isTransitive.mem_trans
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hlam_mem
  -- For every `a : lam.ord.ToType`, the coordinate `x ↦ pos x a` collapses to `(toOrd a).toZFSet`
  let idx (a : lam.ord.ToType) (x : Cardinal.SmallSubsets κ lam) : ZFSet.{u} :=
    if h : a ∈ x.1 then (pos x ⟨a, h⟩).toZFSet else ∅
  have hidx_col : ∀ a : lam.ord.ToType,
      ultCollapse U hwf (Quotient.mk (ultSetoid U) (idx a)) = (toOrd a).toZFSet := fun a ↦ by
    have hpair_mem : ZFSet.pair (ultCollapse U hwf (Quotient.mk (ultSetoid U) (idx a)))
        (ultEmbed U hwf (toOrd a).toZFSet) ∈ E' := by
      rw [← hE_eq, ultEmbed_def, ← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk]
      refine Filter.mem_of_superset (hU.2.1 a) fun x hx ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hx ⊢
      refine ZFSet.mem_iUnion.mpr ⟨⟨a, hx⟩, ZFSet.mem_singleton.mpr ?_⟩
      dsimp only [idx]
      rw [dite_eq_left hx]
    obtain ⟨b, hb⟩ := ZFSet.mem_iUnion.mp hpair_mem
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)
    have hab : (toOrd a).toZFSet = (toOrd b).toZFSet :=
      (hj.map_eq_iff trivial trivial).mp h2
    exact h1.trans hab.symm
  -- Assemble `IsLambdaSupercompactEmbedding`
  refine ⟨hM, ⟨htr, hj, fun ξ hξ ↦ ultEmbed_toZFSet_eq_self U hwf hU.1 hξ, hκ_mem⟩, hlam_mem, ?_⟩
  -- Closure of `ultModel U hwf` under `lam`-sequences
  intro F hFM
  have hrep : ∀ a : lam.ord.ToType,
      ∃ g : Cardinal.SmallSubsets κ lam → ZFSet.{u},
        ultCollapse U hwf (Quotient.mk (ultSetoid U) g) = F a := fun a ↦
    (mem_ultModel_iff U hwf).mp (hFM a)
  let gf : lam.ord.ToType → Cardinal.SmallSubsets κ lam → ZFSet.{u} := fun a ↦
    Classical.choose (hrep a)
  have hgf : ∀ a : lam.ord.ToType,
      ultCollapse U hwf (Quotient.mk (ultSetoid U) (gf a)) = F a := fun a ↦
    Classical.choose_spec (hrep a)
  have hK := ultCollapse_iUnion_smallSubsets hω hκlam hU hwf
    (gf := fun a x ↦ ZFSet.pair (idx a x) (gf a x))
    (F := fun a ↦ ZFSet.pair (toOrd a).toZFSet (F a))
    fun a ↦ by rw [ultCollapse_pair, hidx_col a, hgf a]
  exact hK ▸ ultCollapse_mem_ultModel U hwf _

/-- Every `z : ZFSet.{u}` with `z.transitiveClosure.card ≤ lam` belongs to `ultModel U hwf`. -/
theorem IsFineNormalOnSmallSubsets.mem_ultModel_of_card_tc_le
    {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hU : U.IsFineNormalOnSmallSubsets)
    (hwf : WellFounded (ultMem U)) {z : ZFSet.{u}}
    (hz : z.transitiveClosure.card ≤ lam) : z ∈ ultModel U hwf := by
  classical
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    rcases ZFSet.eq_empty_or_nonempty z with rfl | hne
    · exact (ultCollapse_empty U hwf) ▸ ultCollapse_mem_ultModel U hwf _
    · obtain ⟨surj, hsurj_mem, hsurj_onto⟩ := exists_surj_of_card_le hne
        ((ZFSet.card_mono (ZFSet.subset_transitiveClosure z)).trans hz)
      have hrep : ∀ a : lam.ord.ToType,
          ∃ g : Cardinal.SmallSubsets κ lam → ZFSet.{u},
            ultCollapse U hwf (Quotient.mk (ultSetoid U) g) = surj a := fun a ↦
        (mem_ultModel_iff U hwf).mp (ih (surj a) (hsurj_mem a)
          ((ZFSet.card_mono (ZFSet.transitiveClosure_subset_of_mem (hsurj_mem a))).trans hz))
      let gf : lam.ord.ToType → Cardinal.SmallSubsets κ lam → ZFSet.{u} := fun a ↦
        Classical.choose (hrep a)
      have hS := ultCollapse_iUnion_smallSubsets hω hκlam hU hwf (gf := gf) (F := surj)
        fun a ↦ Classical.choose_spec (hrep a)
      have hEq : (ZFSet.iUnion fun a : lam.ord.ToType ↦ {surj a}) = z := by
        ext y
        simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton]
        exact ⟨fun ⟨a, hy⟩ ↦ hy ▸ hsurj_mem a, fun hy ↦
          let ⟨a, ha⟩ := hsurj_onto y hy; ⟨a, ha.symm⟩⟩
      exact (hS.trans hEq) ▸ ultCollapse_mem_ultModel U hwf _

/-- If `(ZFSet.vonNeumann η).card ≤ lam`, then `ZFSet.vonNeumann η ⊆ ultModel U hwf`. -/
theorem IsFineNormalOnSmallSubsets.mem_ultModel_of_mem_vonNeumann
    {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hU : U.IsFineNormalOnSmallSubsets)
    (hwf : WellFounded (ultMem U)) {η : Ordinal.{u}}
    (hη : (ZFSet.vonNeumann η).card ≤ lam) {z : ZFSet.{u}}
    (hz : z ∈ ZFSet.vonNeumann η) : z ∈ ultModel U hwf := by
  have hsub : z.transitiveClosure ⊆ ZFSet.vonNeumann η :=
    ZFSet.transitiveClosure_subset (ZFSet.isTransitive_vonNeumann η)
      (fun w hw ↦ (ZFSet.isTransitive_vonNeumann η).mem_trans hw hz)
  exact hU.mem_ultModel_of_card_tc_le hω hκlam hwf ((ZFSet.card_mono hsub).trans hη)

end FineNormalUltrapower

end Ultrafilter

/-! ### 4. Monotonicity and Projection Preservation -/

namespace ZFClass

/-- Monotonicity of `IsLambdaSupercompactEmbedding` in `lam`: any `lam₂`-supercompact embedding
with `lam₁ ≤ lam₂` is also a `lam₁`-supercompact embedding. -/
theorem IsLambdaSupercompactEmbedding.of_le {κ lam₁ lam₂ : Cardinal.{u}} {M : ZFClass.{u}}
    {j : ZFSet.{u} → ZFSet.{u}} (h : IsLambdaSupercompactEmbedding κ lam₂ M j)
    (hle : lam₁ ≤ lam₂) : IsLambdaSupercompactEmbedding κ lam₁ M j := by
  classical
  obtain ⟨hM, hc, hlam₂, hcl⟩ := h
  have htr : M.IsTransitiveClass := hc.1
  have hj : IsElementaryEmbedding Set.univ M j := hc.2.1
  have hlam₁ : lam₁.ord.toZFSet ∈ j κ.ord.toZFSet := by
    rcases (Cardinal.ord_le_ord.mpr hle).eq_or_lt with hEq | hlt
    · exact hEq ▸ hlam₂
    · exact (hj.isOrdinal_map htr (ZFSet.isOrdinal_toZFSet κ.ord)).isTransitive.mem_trans
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hlam₂
  refine ⟨hM, hc, hlam₁, fun f hf ↦ ?_⟩
  let f' : lam₂.ord.ToType → ZFSet.{u} := fun a ↦
    if hlt : toOrd a < lam₁.ord then f (mkOrd (toOrd a) hlt) else ∅
  have hf' : ∀ a, f' a ∈ M := fun a ↦ by
    dsimp only [f']
    split_ifs
    · exact hf _
    · exact hM.isZFCModel.isZFModel.isRudimentaryClosed.empty_mem
  have hG' : (ZFSet.iUnion fun i : lam₂.ord.ToType ↦
      {ZFSet.pair (toOrd i).toZFSet (f' i)}) ∈ M := hcl f' hf'
  let G' : ZFSet.{u} := ZFSet.iUnion fun i : lam₂.ord.ToType ↦
    {ZFSet.pair (toOrd i).toZFSet (f' i)}
  let lam₁M : M := ⟨lam₁.ord.toZFSet, hM.isInnerModel.toZFSet_mem lam₁.ord⟩
  -- Formula `φ(p)`: `∃ u ∈ p, ∃ α ∈ lam₁, u = {α}` (characterizes first coordinate `< lam₁`)
  let bv {k : ℕ} (i : Fin k) : Language.set.Term (M ⊕ Fin k) := Term.var (Sum.inr i)
  let isSing {k : ℕ} (u x : Fin k) : Language.set.BoundedFormula M k :=
    ((bv x).bdMem (bv u)) ⊓ BoundedFormula.bdAll (bv u) ((bv (Fin.last k)).bdEqual (bv x.castSucc))
  let φ : Language.set.BoundedFormula M 1 :=
    BoundedFormula.bdEx (bv (0 : Fin 1))
      (BoundedFormula.bdEx (Term.var (Sum.inl lam₁M))
        (isSing (Fin.last 1).castSucc (Fin.last 2)))
  have hsep := hM.isZFCModel.isZFModel.satisfiesComprehension.sep_boundedFormula_mem hG' φ
  suffices hEq : (ZFSet.iUnion fun i : lam₁.ord.ToType ↦ {ZFSet.pair (toOrd i).toZFSet (f i)}) =
      G'.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) by
    exact hEq ▸ hsep
  ext z
  simp only [ZFSet.mem_sep, ZFSet.mem_iUnion, ZFSet.mem_singleton]
  have hφ_iff : ∀ (z : ZFSet.{u}) (hz : z ∈ M),
      φ.Realize id ![⟨z, hz⟩] ↔ ∃ u ∈ z, ∃ α ∈ lam₁.ord.toZFSet, u = {α} := fun z hz ↦ by
    simp only [φ, isSing, bv, BoundedFormula.realize_bdEx, BoundedFormula.realize_inf,
      Term.realize_bdMem, BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEqual,
      ZFClass.relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl, id_eq,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
    constructor
    · rintro ⟨u, huz, α, hα, hαu, hall⟩
      refine ⟨u.1, huz, α.1, hα, ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
      · exact ZFSet.mem_singleton.mpr (congrArg Subtype.val
          (hall ⟨w, htr.mem_of_mem u.2 hw⟩ hw))
      · exact ZFSet.mem_singleton.mp hw ▸ hαu
    · rintro ⟨u, huz, α, hα, rfl⟩
      refine ⟨⟨{α}, htr.mem_of_mem hz huz⟩, huz, ⟨α, htr.mem_of_mem lam₁M.2 hα⟩, hα,
        ZFSet.mem_singleton.mpr rfl, fun w hw ↦ Subtype.ext (ZFSet.mem_singleton.mp hw)⟩
  constructor
  · rintro ⟨i, rfl⟩
    have hi₂ : toOrd i < lam₂.ord := (toOrd_lt i).trans_le (Cardinal.ord_le_ord.mpr hle)
    have hmemG' : ZFSet.pair (toOrd i).toZFSet (f i) ∈ G' := by
      refine ZFSet.mem_iUnion.mpr ⟨mkOrd (toOrd i) hi₂, ZFSet.mem_singleton.mpr ?_⟩
      simp [f', toOrd_lt i, mkOrd_toOrd]
    refine ⟨hmemG', htr.mem_of_mem hG' hmemG', (hφ_iff _ _).mpr ?_⟩
    exact ⟨{(toOrd i).toZFSet}, ZFSet.mem_insert_iff.mpr (.inl rfl),
      (toOrd i).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt i), rfl⟩
  · rintro ⟨hzG', hzM, hφ⟩
    obtain ⟨j₂, hj₂⟩ := ZFSet.mem_iUnion.mp hzG'
    have hzeq := ZFSet.mem_singleton.mp hj₂
    obtain ⟨u, huz, α, hα, huEq⟩ := (hφ_iff z hzM).mp hφ
    rw [hzeq, ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at huz
    have hlt : toOrd j₂ < lam₁.ord := by
      rcases huz with h1 | h2
      · have hαeq : (toOrd j₂).toZFSet = α := by
          have : (toOrd j₂).toZFSet ∈ ({α} : ZFSet.{u}) :=
            huEq ▸ h1 ▸ ZFSet.mem_singleton.mpr rfl
          exact ZFSet.mem_singleton.mp this
        exact Ordinal.toZFSet_mem_toZFSet_iff.mp (hαeq ▸ hα)
      · have hαeq : (toOrd j₂).toZFSet = α := by
          have : (toOrd j₂).toZFSet ∈ ({α} : ZFSet.{u}) :=
            huEq ▸ h2 ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
          exact ZFSet.mem_singleton.mp this
        exact Ordinal.toZFSet_mem_toZFSet_iff.mp (hαeq ▸ hα)
    refine ⟨mkOrd (toOrd j₂) hlt, ?_⟩
    simpa [f', hlt] using hzeq

end ZFClass

namespace Cardinal

/-- Canonical restriction projection `SmallSubsets κ μ → SmallSubsets κ lam` for `lam ≤ μ`. -/
noncomputable def projSmallSubsets {κ lam μ : Cardinal.{u}} (hlamμ : lam ≤ μ)
    (s : SmallSubsets κ μ) : SmallSubsets κ lam :=
  let ι : lam.ord.ToType ↪ μ.ord.ToType :=
    ⟨fun a ↦ Ordinal.ToType.mk ⟨((Ordinal.ToType.mk (o := lam.ord)).symm a).1,
        ((Ordinal.ToType.mk (o := lam.ord)).symm a).2.trans_le (Cardinal.ord_le_ord.mpr hlamμ)⟩,
      fun _ _ h ↦ by
        have h' := congrArg (fun b ↦ ((Ordinal.ToType.mk (o := μ.ord)).symm b).1) h
        simp only [OrderIso.symm_apply_apply] at h'
        exact (Ordinal.ToType.mk (o := lam.ord)).symm.injective (Subtype.ext h')⟩
  ⟨ι ⁻¹' s.1,
    (Cardinal.mk_le_of_injective (f := fun a : (ι ⁻¹' s.1 : Set lam.ord.ToType) ↦
      (⟨ι a.1, a.2⟩ : s.1)) fun _ _ h ↦ Subtype.ext (ι.injective (congrArg Subtype.val h))).trans_lt
      s.2⟩

@[simp]
theorem mem_projSmallSubsets_iff {κ lam μ : Cardinal.{u}} (hlamμ : lam ≤ μ)
    {s : SmallSubsets κ μ} {a : lam.ord.ToType} :
    a ∈ (projSmallSubsets hlamμ s).1 ↔
      Ordinal.ToType.mk ⟨((Ordinal.ToType.mk (o := lam.ord)).symm a).1,
        ((Ordinal.ToType.mk (o := lam.ord)).symm a).2.trans_le (Cardinal.ord_le_ord.mpr hlamμ)⟩ ∈
        s.1 :=
  Iff.rfl

end Cardinal

namespace Ultrafilter

/-- Pushing forward a fine normal ultrafilter on `SmallSubsets κ μ` along `projSmallSubsets hlamμ`
yields a fine normal ultrafilter on `SmallSubsets κ lam`. -/
theorem IsFineNormalOnSmallSubsets.map_proj {κ lam μ : Cardinal.{u}} (hlamμ : lam ≤ μ)
    {W : Ultrafilter (Cardinal.SmallSubsets κ μ)} (hW : W.IsFineNormalOnSmallSubsets) :
    (W.map (Cardinal.projSmallSubsets hlamμ)).IsFineNormalOnSmallSubsets := by
  rw [Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive]
  have hWreg := (Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive.mp hW).2.2
  refine ⟨Ultrafilter.coe_map _ W ▸ isKappaComplete_map hW.1 _, fun a ↦ ?_, fun f hf ↦ ?_⟩
  · change {s : Cardinal.SmallSubsets κ μ | a ∈ (Cardinal.projSmallSubsets hlamμ s).1} ∈ W
    simpa [Cardinal.mem_projSmallSubsets_iff, toOrd, mkOrd] using
      hW.2.1 (mkOrd (toOrd a) ((toOrd_lt a).trans_le (Cardinal.ord_le_ord.mpr hlamμ)))
  · change {s : Cardinal.SmallSubsets κ μ |
        f (Cardinal.projSmallSubsets hlamμ s) ∈ (Cardinal.projSmallSubsets hlamμ s).1} ∈ W at hf
    let ι : lam.ord.ToType → μ.ord.ToType := fun a ↦
      mkOrd (toOrd a) ((toOrd_lt a).trans_le (Cardinal.ord_le_ord.mpr hlamμ))
    have hι_inj : Function.Injective ι := fun _ _ h ↦
      toOrd_injective (by simpa [ι] using congrArg toOrd h)
    have hf' :
        {s : Cardinal.SmallSubsets κ μ | ι (f (Cardinal.projSmallSubsets hlamμ s)) ∈ s.1} ∈ W :=
      hf
    obtain ⟨b, hb⟩ := hWreg (fun s ↦ ι (f (Cardinal.projSmallSubsets hlamμ s))) hf'
    obtain ⟨s₀, hs₀⟩ := W.nonempty_of_mem hb
    let a : lam.ord.ToType := f (Cardinal.projSmallSubsets hlamμ s₀)
    have hba : b = ι a := hs₀.symm
    refine ⟨a, ?_⟩
    change {s : Cardinal.SmallSubsets κ μ | f (Cardinal.projSmallSubsets hlamμ s) = a} ∈ W
    refine Filter.mem_of_superset hb fun s hs ↦ hι_inj (hs.trans hba)

/-- **Projection Preservation Theorem**: if `W` is fine normal on `SmallSubsets κ μ`, `κ ≤ lam ≤ μ`,
`U = W.map (projSmallSubsets hlamμ)`, `x.transitiveClosure.card ≤ lam`, and
`pair κ.ord.toZFSet x ∈ ultEmbed W L`, then `pair κ.ord.toZFSet x ∈ ultEmbed U L`. -/
theorem IsFineNormalOnSmallSubsets.proj_pair_mem_ultEmbed {κ lam μ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hκlam : κ ≤ lam) (hlamμ : lam ≤ μ)
    {W : Ultrafilter (Cardinal.SmallSubsets κ μ)} (hW : W.IsFineNormalOnSmallSubsets)
    {x L : ZFSet.{u}} (hx : x.transitiveClosure.card ≤ lam)
    (hmem : ZFSet.pair κ.ord.toZFSet x ∈
      ultEmbed W (wellFounded_ultMem W hω hW.1) L) :
    ZFSet.pair κ.ord.toZFSet x ∈
      ultEmbed (W.map (Cardinal.projSmallSubsets hlamμ))
        (wellFounded_ultMem (W.map (Cardinal.projSmallSubsets hlamμ)) hω (hW.map_proj hlamμ).1)
        L := by
  classical
  let p := Cardinal.projSmallSubsets (κ := κ) hlamμ
  let U := W.map p
  have hU : U.IsFineNormalOnSmallSubsets := hW.map_proj hlamμ
  let hwfW := wellFounded_ultMem W hω hW.1
  let hwfU := wellFounded_ultMem U hω hU.1
  have hμ_pos : (0 : Ordinal.{u}) < μ.ord :=
    Cardinal.ord_pos.mpr ((Cardinal.aleph0_pos.trans hω).trans_le (hκlam.trans hlamμ))
  have hWreg := (Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive.mp hW).2.2
  -- Show by `∈`-induction that every `z` with `z.transitiveClosure.card ≤ lam` has a
  -- representative `g : SmallSubsets κ lam → ZFSet.{u}` collapsing to `z` in BOTH `U` and `W`!
  have hboth : ∀ z : ZFSet.{u}, z.transitiveClosure.card ≤ lam →
      ∃ g : Cardinal.SmallSubsets κ lam → ZFSet.{u},
        ultCollapse U hwfU (Quotient.mk (ultSetoid U) g) = z ∧
        ultCollapse W hwfW (Quotient.mk (ultSetoid W) (g ∘ p)) = z := by
    intro z
    induction z using ZFSet.mem_wf.induction with
    | h z ih =>
      intro hz
      rcases ZFSet.eq_empty_or_nonempty z with rfl | hne
      · refine ⟨fun _ ↦ ∅, ultCollapse_empty U hwfU, ultCollapse_empty W hwfW⟩
      · obtain ⟨surj, hsurj_mem, hsurj_onto⟩ := exists_surj_of_card_le hne
          ((ZFSet.card_mono (ZFSet.subset_transitiveClosure z)).trans hz)
        have hrep : ∀ a : lam.ord.ToType,
            ∃ g : Cardinal.SmallSubsets κ lam → ZFSet.{u},
              ultCollapse U hwfU (Quotient.mk (ultSetoid U) g) = surj a ∧
              ultCollapse W hwfW (Quotient.mk (ultSetoid W) (g ∘ p)) = surj a := fun a ↦
          ih (surj a) (hsurj_mem a)
            ((ZFSet.card_mono (ZFSet.transitiveClosure_subset_of_mem (hsurj_mem a))).trans hz)
        let gf : lam.ord.ToType → Cardinal.SmallSubsets κ lam → ZFSet.{u} := fun a ↦
          Classical.choose (hrep a)
        have hgfU : ∀ a, ultCollapse U hwfU (Quotient.mk (ultSetoid U) (gf a)) = surj a := fun a ↦
          (Classical.choose_spec (hrep a)).1
        have hgfW : ∀ a, ultCollapse W hwfW (Quotient.mk (ultSetoid W) (gf a ∘ p)) = surj a :=
          fun a ↦ (Classical.choose_spec (hrep a)).2
        let S : Cardinal.SmallSubsets κ lam → ZFSet.{u} := fun t ↦
          ZFSet.iUnion fun a : t.1 ↦ {gf a.1 t}
        have hEqZ : (ZFSet.iUnion fun a : lam.ord.ToType ↦ {surj a}) = z := by
          ext y
          simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton]
          exact ⟨fun ⟨a, hy⟩ ↦ hy ▸ hsurj_mem a, fun hy ↦
            let ⟨a, ha⟩ := hsurj_onto y hy; ⟨a, ha.symm⟩⟩
        refine ⟨S, (ultCollapse_iUnion_smallSubsets hω hκlam hU hwfU hgfU).trans hEqZ, ?_⟩
        ext y
        constructor
        · intro hy
          obtain ⟨h, hh, rfl⟩ := (mem_ultCollapse_mk_iff W hwfW).mp hy
          have hex : ∀ s : Cardinal.SmallSubsets κ μ, h s ∈ S (p s) →
              ∃ a ∈ (p s).1, h s = gf a (p s) := fun _ hs ↦ by
            obtain ⟨a, ha⟩ := ZFSet.mem_iUnion.mp hs
            exact ⟨a.1, a.2, ZFSet.mem_singleton.mp ha⟩
          let r : Cardinal.SmallSubsets κ μ → μ.ord.ToType := fun s ↦
            if hs : h s ∈ S (p s) then
              mkOrd (toOrd (Classical.choose (hex s hs)))
                ((toOrd_lt _).trans_le (Cardinal.ord_le_ord.mpr hlamμ))
            else mkOrd 0 hμ_pos
          obtain ⟨b, hb⟩ := hWreg r (Filter.mem_of_superset hh fun s hs ↦ by
            dsimp only [Set.mem_ofPred_eq, Function.comp_apply] at hs ⊢
            dsimp only [r]
            rw [dite_eq_left hs]
            exact (Cardinal.mem_projSmallSubsets_iff hlamμ).mp (Classical.choose_spec (hex s hs)).1)
          obtain ⟨s₀, hsh₀, hsb₀⟩ := W.nonempty_of_mem (Filter.inter_mem hh hb)
          dsimp only [Set.mem_ofPred_eq, Function.comp_apply] at hsh₀ hsb₀
          let a : lam.ord.ToType := Classical.choose (hex s₀ hsh₀)
          have hba : toOrd b = toOrd a := by
            have hrb : r s₀ = b := hsb₀
            rw [← hrb]
            dsimp only [r]
            rw [dite_eq_left hsh₀, toOrd_mk]
          have hEq : ultCollapse W hwfW (Quotient.mk (ultSetoid W) h) = surj a := by
            rw [← hgfW a, ultCollapse_inj, ult_mk_eq]
            refine Filter.mem_of_superset (Filter.inter_mem hh hb) fun s ⟨hsh, hsb⟩ ↦ ?_
            dsimp only [Set.mem_ofPred_eq, Function.comp_apply] at hsh hsb ⊢
            have hrs : Classical.choose (hex s hsh) = a := toOrd_injective <| by
              have hrb : toOrd (r s) = toOrd b := congrArg toOrd hsb
              dsimp only [r] at hrb
              rw [dite_eq_left hsh, toOrd_mk] at hrb
              exact hrb.trans hba
            simpa [Function.comp_apply, hrs] using (Classical.choose_spec (hex s hsh)).2
          exact hEq ▸ hsurj_mem a
        · intro hy
          obtain ⟨a, rfl⟩ := hsurj_onto y hy
          rw [← hgfW a, ultCollapse_mem_iff, ultMem_mk]
          have haW : {s : Cardinal.SmallSubsets κ μ | a ∈ (p s).1} ∈ W := by
            simpa [p, Cardinal.mem_projSmallSubsets_iff, toOrd, mkOrd] using
              hW.2.1 (mkOrd (toOrd a) ((toOrd_lt a).trans_le (Cardinal.ord_le_ord.mpr hlamμ)))
          exact Filter.mem_of_superset haW fun s hs ↦
            ZFSet.mem_iUnion.mpr ⟨⟨a, hs⟩, ZFSet.mem_singleton.mpr rfl⟩
  obtain ⟨gx, hgxU, hgxW⟩ := hboth x hx
  have hdiag_comp : diagSubFun hκlam ∘ p = diagSubFun (hκlam.trans hlamμ) := by
    funext s
    ext z
    simp only [Function.comp_apply, diagSubFun, ZFSet.mem_ofOrdinalSub_iff, Set.mem_ofPred_eq,
      p, Cardinal.mem_projSmallSubsets_iff, OrderIso.symm_apply_apply]
  rw [← ultCollapse_diagSubFun hω hκlam hU hwfU, ← hgxU, ← ultCollapse_pair,
    ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
  rw [← ultCollapse_diagSubFun hω (hκlam.trans hlamμ) hW hwfW, ← hdiag_comp, ← hgxW,
    ← ultCollapse_pair, ultEmbed_def, ultCollapse_mem_iff, ultMem_mk] at hmem
  exact hmem

end Ultrafilter
