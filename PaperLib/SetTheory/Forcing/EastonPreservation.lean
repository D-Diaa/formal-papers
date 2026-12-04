module

public import PaperLib.SetTheory.Forcing.BooleanCardinalSemantics
public import PaperLib.SetTheory.Forcing.ChainConditionPreservation
public import PaperLib.SetTheory.Forcing.Closure
public import PaperLib.SetTheory.Forcing.CohenCollapse

import PaperLib.SetTheory.Forcing.ForcingRelation
import PaperLib.SetTheory.Forcing.ProductCCC
import PaperLib.SetTheory.Cardinal.WeakPower

/-!
# Cohen Continuum Forcing and Easton's Lemma

We establish Cohen continuum forcing via the $\Delta$-system lemma and nice-name counting,
and Easton's lemma for products of $\kappa^+$-cc and ${\le}\kappa$-closed forcing preorders.

## Main declarations

- `Forcing.cohenPoset_forces_continuum_ge`, `Forcing.cohenPoset_forces_continuum_eq`: Cohen
  continuum forcing via the $\Delta$-system lemma and nice-name counting.
- `Forcing.eastonLemma_dense_ground_name`, `Forcing.eastonLemma_preserves_succ_regular`,
  `Forcing.eastonLemma_no_new_subsets`, `Forcing.eastonLemma_bvContinuumLe`: Easton's lemma
  for $\kappa^+$-cc $\times$ ${\le}\kappa$-closed products.
-/

public section

universe u

namespace Forcing

open FirstOrder FirstOrder.Language
open scoped Cardinal Ordinal

/-! ### Private ordinal-ZFSet and nice-name helpers -/

section LocalHelpers

private lemma exists_ne_bot_of_iSup_ne_bot {B : Type*} [CompleteLattice B] {ι : Sort*}
    {f : ι → B} (h : (⨆ i, f i) ≠ ⊥) : ∃ i, f i ≠ ⊥ := by
  by_contra! hall
  exact h (iSup_eq_bot.mpr hall)

private lemma exists_le_of_inf_ne_bot' {P : Type u} [Preorder P] {p : P}
    {b : RegularOpenAlgebra P} (h : toRegularOpen p ⊓ b ≠ ⊥) :
    ∃ q ≤ p, toRegularOpen q ≤ b := by
  obtain ⟨s, hs⟩ := exists_toRegularOpen_le h
  obtain ⟨q, hqs, hqp⟩ := compat_iff.mp (toRegularOpen_le_iff.mp (hs.trans inf_le_left) s le_rfl)
  exact ⟨q, hqp, (toRegularOpen.monotone hqs).trans (hs.trans inf_le_right)⟩

private noncomputable def toZFSetOfToType {o : Ordinal.{u}} (a : o.ToType) : ZFSet.{u} :=
  (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) a).toZFSet

private lemma toZFSetOfToType_mem {o : Ordinal.{u}} (a : o.ToType) :
    toZFSetOfToType a ∈ o.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
    have hlt := Ordinal.typein_lt_type ((· < ·) : o.ToType → o.ToType → Prop) a
    rwa [Ordinal.type_toType] at hlt)

private lemma toZFSetOfToType_injective {o : Ordinal.{u}} :
    Function.Injective (toZFSetOfToType (o := o)) := fun _ _ hab ↦
  (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop)).injective
    (Ordinal.toZFSet_injective hab)

private noncomputable def equivToTypeToZFSet (o : Ordinal.{u}) :
    o.ToType ≃ {x : ZFSet.{u} // x ∈ o.toZFSet} where
  toFun a := ⟨toZFSetOfToType a, toZFSetOfToType_mem a⟩
  invFun x :=
    Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)
      ⟨(Ordinal.mem_toZFSet_iff.mp x.2).choose,
        (Ordinal.type_toType o).symm ▸ (Ordinal.mem_toZFSet_iff.mp x.2).choose_spec.1⟩
  left_inv a := toZFSetOfToType_injective (by
    set α := (Ordinal.mem_toZFSet_iff.mp (toZFSetOfToType_mem a)).choose
    have hspec := (Ordinal.mem_toZFSet_iff.mp (toZFSetOfToType_mem a)).choose_spec
    have hlt : α < Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop) :=
      (Ordinal.type_toType o).symm ▸ hspec.1
    change toZFSetOfToType (Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop) ⟨α, hlt⟩) =
      toZFSetOfToType a
    rw [toZFSetOfToType, Ordinal.typein_enum]
    exact hspec.2)
  right_inv x := Subtype.ext (by
    set α := (Ordinal.mem_toZFSet_iff.mp x.2).choose
    have hspec := (Ordinal.mem_toZFSet_iff.mp x.2).choose_spec
    have hlt : α < Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop) :=
      (Ordinal.type_toType o).symm ▸ hspec.1
    change toZFSetOfToType (Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop) ⟨α, hlt⟩) = x.1
    rw [toZFSetOfToType, Ordinal.typein_enum]
    exact hspec.2)

private lemma bvIsFunc_checkZF_graph {B : Type u} [CompleteBooleanAlgebra B]
    (ν : Cardinal.{u}) (Y : BVSet.{u, u} B) (val : ν.ord.ToType → BVSet.{u, u} B)
    (hY : ∀ i, BVSet.bvMem (val i) Y = ⊤) :
    BVSet.bvIsFunc
      ⟨ν.ord.ToType, fun i ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (val i),
        fun _ ↦ ⊤⟩
      (BVSet.checkZF ν.ord.toZFSet) Y = ⊤ := by
  rw [BVSet.bvIsFunc_def, eq_top_iff, le_inf_iff, le_inf_iff]
  refine ⟨⟨le_iInf fun z ↦ le_himp_iff.mpr ?_, le_iInf fun x ↦ le_himp_iff.mpr
    (le_iInf fun y₁ ↦ le_himp_iff.mpr (le_iInf fun y₂ ↦ le_himp_iff.mpr
      (le_himp_iff.mpr ?_)))⟩, le_iInf fun x ↦ le_himp_iff.mpr ?_⟩
  · rw [top_inf_eq, BVSet.bvMem_mk]
    refine iSup_le fun i ↦ ?_
    rw [top_inf_eq]
    exact le_iSup_of_le (BVSet.checkZF (toZFSetOfToType i))
      (le_inf (le_top.trans (BVSet.bvMem_checkZF_of_mem (toZFSetOfToType_mem i)).ge)
        (le_iSup_of_le (val i) (le_inf (le_top.trans (hY i).ge) le_rfl)))
  · refine le_trans (inf_le_right : _ ≤ BVSet.bvMem _ _ ⊓ BVSet.bvMem _ _) ?_
    rw [BVSet.bvMem_mk, BVSet.bvMem_mk, iSup_inf_eq]
    refine iSup_le fun i₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun i₂ ↦ ?_
    simp only [top_inf_eq]
    have h1 := BVSet.bvEq_bvOPair_le x y₁ (BVSet.checkZF (toZFSetOfToType i₁)) (val i₁)
    have h2 := BVSet.bvEq_bvOPair_le x y₂ (BVSet.checkZF (toZFSetOfToType i₂)) (val i₂)
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · refine (inf_le_inf (h1.trans inf_le_right) (h2.trans inf_le_right)).trans ?_
      rw [BVSet.bvEq_symm y₂]
      exact BVSet.bvEq_trans _ _ _
    · refine ((inf_le_inf (h1.trans inf_le_left) (h2.trans inf_le_left)).trans ?_).trans bot_le
      rw [BVSet.bvEq_symm x (BVSet.checkZF (toZFSetOfToType i₁))]
      refine (BVSet.bvEq_trans _ x _).trans ?_
      rw [BVSet.bvEq_checkZF_of_ne (fun h ↦ hne (toZFSetOfToType_injective h))]
  · rw [top_inf_eq, BVSet.bvMem_checkZF_eq_biSup]
    refine iSup₂_le fun x₀ hx₀ ↦ ?_
    let i := (equivToTypeToZFSet ν.ord).symm ⟨x₀, hx₀⟩
    have hi_eq : toZFSetOfToType i = x₀ :=
      congrArg Subtype.val ((equivToTypeToZFSet ν.ord).apply_symm_apply ⟨x₀, hx₀⟩)
    refine le_iSup_of_le (val i) (le_inf (le_top.trans (hY i).ge) ?_)
    rw [BVSet.bvMem_mk]
    refine le_iSup_of_le i ?_
    rw [top_inf_eq, ← hi_eq]
    exact (le_inf le_rfl (le_top.trans (BVSet.bvEq_refl _).ge)).trans
      (BVSet.bvEq_bvOPair_of_le x _ (val i) (val i))

private lemma exists_antichain_iSup_eq {P : Type u} [Preorder P]
    (u : RegularOpenAlgebra P) :
    ∃ A : Set P, IsAntichain Compat A ∧ (⨆ p ∈ A, toRegularOpen p) = u := by
  let S : Set P := {p : P | toRegularOpen p ≤ u}
  obtain ⟨A, hAS, hAanti, hAmax⟩ := exists_maxAntichain_compat_subset S
  refine ⟨A, hAanti, le_antisymm (iSup₂_le fun p hp ↦ hAS hp) ?_⟩
  rw [← disjoint_compl_right_iff, disjoint_iff]
  by_contra hne
  obtain ⟨q, hq⟩ := exists_toRegularOpen_le hne
  obtain ⟨a, haA, hcompat⟩ := hAmax q (hq.trans inf_le_left)
  have hle_c : (⨆ p ∈ A, toRegularOpen p)ᶜ ≤ (toRegularOpen a)ᶜ :=
    compl_le_compl (le_iSup₂_of_le a haA le_rfl)
  have hbot : toRegularOpen q ⊓ toRegularOpen a ≤ ⊥ :=
    (le_inf (inf_le_left.trans (hq.trans inf_le_right)) inf_le_right).trans
      ((inf_le_inf_right (toRegularOpen a) hle_c).trans
        (le_of_eq (by rw [inf_comm]; exact inf_compl_eq_bot)))
  exact toRegularOpen_inf_ne_bot_iff.mpr hcompat (le_bot_iff.mp hbot)

private noncomputable def niceBV {P : Type u} [Preorder P] {θ μ : Cardinal.{u}}
    (n : μ.ord.ToType → {A : Set P // #A < θ}) : BVSet.{u, u} (RegularOpenAlgebra P) :=
  ⟨Σ x : μ.ord.ToType, (n x).1, fun p ↦ BVSet.checkZF (toZFSetOfToType p.1),
    fun p ↦ toRegularOpen p.2.1⟩

private lemma bvMem_niceBV_powerset {P : Type u} [Preorder P] {θ μ : Cardinal.{u}}
    (n : μ.ord.ToType → {A : Set P // #A < θ}) :
    BVSet.bvMem (niceBV n) (BVSet.bvPowerset (BVSet.checkZF μ.ord.toZFSet)) = ⊤ := by
  rw [BVSet.bvMem_bvPowerset, eq_top_iff]
  refine le_iInf fun z ↦ le_himp_iff.mpr ?_
  rw [top_inf_eq]
  change BVSet.bvMem z ⟨Σ x : μ.ord.ToType, (n x).1, _, _⟩ ≤ _
  rw [BVSet.bvMem_mk]
  exact iSup_le fun p ↦ inf_le_right.trans (by
    rw [BVSet.bvMem_checkZF_eq_biSup]
    exact le_iSup₂_of_le (toZFSetOfToType p.1) (toZFSetOfToType_mem p.1) le_rfl)

private lemma bvMem_powerset_le_bvEq_niceBV {P : Type u} [Preorder P] {θ μ : Cardinal.{u}}
    (y : BVSet.{u, u} (RegularOpenAlgebra P))
    (n : μ.ord.ToType → {A : Set P // #A < θ})
    (hAsup : ∀ x : μ.ord.ToType,
      (⨆ p ∈ (n x).1, toRegularOpen p) = BVSet.bvMem (BVSet.checkZF (toZFSetOfToType x)) y) :
    BVSet.bvMem y (BVSet.bvPowerset (BVSet.checkZF μ.ord.toZFSet)) ≤
      BVSet.bvEq y (niceBV n) := by
  rw [BVSet.bvEq_eq_iInf_himp, BVSet.bvMem_bvPowerset]
  refine le_iInf fun z ↦ le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · have hz_sub : (⨅ w : BVSet.{u, u} (RegularOpenAlgebra P),
        BVSet.bvMem w y ⇨ BVSet.bvMem w (BVSet.checkZF μ.ord.toZFSet)) ⊓ BVSet.bvMem z y ≤
        BVSet.bvMem z (BVSet.checkZF μ.ord.toZFSet) ⊓ BVSet.bvMem z y :=
      le_inf ((inf_le_inf_right _ (iInf_le _ z)).trans himp_inf_le) inf_le_right
    refine hz_sub.trans ?_
    rw [BVSet.bvMem_checkZF_eq_biSup, iSup_inf_eq]
    refine iSup_le fun x₀ ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun hx₀ ↦ ?_
    let x := (equivToTypeToZFSet μ.ord).symm ⟨x₀, hx₀⟩
    have hx_eq : toZFSetOfToType x = x₀ :=
      congrArg Subtype.val ((equivToTypeToZFSet μ.ord).apply_symm_apply ⟨x₀, hx₀⟩)
    have hdup : BVSet.bvEq z (BVSet.checkZF x₀) ⊓ BVSet.bvMem z y ≤
        BVSet.bvMem (BVSet.checkZF x₀) y ⊓ BVSet.bvEq z (BVSet.checkZF x₀) :=
      le_inf (BVSet.bvMem_congr_left _ _ y) inf_le_left
    refine hdup.trans ?_
    rw [← hx_eq, ← hAsup x, iSup_inf_eq]
    refine iSup_le fun p ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun hp ↦ ?_
    change toRegularOpen p ⊓ _ ≤ BVSet.bvMem z ⟨Σ x : μ.ord.ToType, (n x).1, _, _⟩
    rw [BVSet.bvMem_mk]
    exact le_iSup_of_le ⟨x, ⟨p, hp⟩⟩ le_rfl
  · refine inf_le_right.trans ?_
    dsimp only [niceBV]
    rw [BVSet.bvMem_mk]
    refine iSup_le fun p ↦ ?_
    have hsup_p : toRegularOpen p.2.1 ≤
        BVSet.bvMem (BVSet.checkZF (toZFSetOfToType p.1)) y := by
      rw [← hAsup p.1]
      exact le_iSup₂_of_le p.2.1 p.2.2 le_rfl
    refine (inf_le_inf hsup_p le_rfl).trans ?_
    rw [inf_comm, BVSet.bvEq_symm z _]
    exact BVSet.bvMem_congr_left _ _ y

private lemma bvMem_graph_of_eq {B : Type u} [CompleteBooleanAlgebra B]
    {ν : Cardinal.{u}} (val : ν.ord.ToType → BVSet.{u, u} B) (i₀ : ν.ord.ToType)
    {y w : BVSet.{u, u} B} (hi₀ : val i₀ = w) :
    BVSet.bvEq y w ≤
      BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i₀)) (BVSet.checkZF ν.ord.toZFSet) ⊓
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i₀)) y)
          ⟨ν.ord.ToType, fun i ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (val i),
            fun _ ↦ ⊤⟩ := by
  refine le_inf (le_top.trans (BVSet.bvMem_checkZF_of_mem (toZFSetOfToType_mem i₀)).ge) ?_
  rw [BVSet.bvMem_mk]
  refine le_iSup_of_le i₀ ?_
  rw [top_inf_eq, hi₀]
  exact (le_inf (le_top.trans (BVSet.bvEq_refl (BVSet.checkZF (toZFSetOfToType i₀))).ge)
    le_rfl).trans
    (BVSet.bvEq_bvOPair_of_le (BVSet.checkZF (toZFSetOfToType i₀))
      (BVSet.checkZF (toZFSetOfToType i₀)) y w)

private lemma bvContinuumLe_of_hasChainCondition {P : Type u} [Preorder P]
    {θ μ ν : Cardinal.{u}} [HasChainCondition P θ]
    (hcard : (max ℵ₀ (#P ^< θ)) ^ μ ≤ ν) :
    BVSet.bvContinuumLe (RegularOpenAlgebra P) μ ν := by
  classical
  let Nice := μ.ord.ToType → {A : Set P // #A < θ}
  have hnice_card : #Nice ≤ ν := by
    have hA : #{A : Set P // #A < θ} ≤ max ℵ₀ (#P ^< θ) := by
      rcases lt_or_ge #P ℵ₀ with hP | hP
      · refine ((Cardinal.mk_le_of_injective (Subtype.val_injective :
            Function.Injective (fun A : {A : Set P // #A < θ} ↦ A.1))).trans_eq
          (Cardinal.mk_set)).trans ?_
        exact le_max_of_le_left (Cardinal.power_lt_aleph0 Cardinal.natCast_lt_aleph0 hP).le
      · have heq : #{A : Set P // #A < θ} = #{A : Set P | #A < θ} := rfl
        rw [heq]
        exact (Cardinal.mk_setOf_card_lt_le hP θ).trans (le_max_right _ _)
    calc #Nice = #{A : Set P // #A < θ} ^ #μ.ord.ToType := by
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #{A : Set P // #A < θ} ^ μ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
      _ ≤ (max ℵ₀ (#P ^< θ)) ^ μ := Cardinal.power_le_power_right hA
      _ ≤ ν := hcard
  have hne_Nice : Nonempty Nice :=
    ⟨fun _ ↦ ⟨∅, HasChainCondition.card_lt (Set.pairwise_empty _)⟩⟩
  have hle_mk : #Nice ≤ #ν.ord.ToType := by
    simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hnice_card
  obtain ⟨emb⟩ := (Cardinal.le_def Nice ν.ord.ToType).mp hle_mk
  let φ : ν.ord.ToType → Nice := Function.invFun emb
  have hφ : Function.Surjective φ := Function.invFun_surjective emb.injective
  let s : BVSet.{u, u} (RegularOpenAlgebra P) :=
    ⟨ν.ord.ToType, fun i ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (niceBV (φ i)),
      fun _ ↦ ⊤⟩
  refine ⟨s, eq_top_iff.mpr ?_⟩
  rw [BVSet.bvIsSurj_def, le_inf_iff]
  refine ⟨le_top.trans (bvIsFunc_checkZF_graph ν _ (fun i ↦ niceBV (φ i))
    (fun i ↦ bvMem_niceBV_powerset (φ i))).ge, le_iInf fun y ↦ le_himp_iff.mpr ?_⟩
  rw [top_inf_eq]
  have hAx : ∀ x : μ.ord.ToType, ∃ A : Set P, IsAntichain Compat A ∧
      (⨆ p ∈ A, toRegularOpen p) = BVSet.bvMem (BVSet.checkZF (toZFSetOfToType x)) y :=
    fun x ↦ exists_antichain_iSup_eq (BVSet.bvMem (BVSet.checkZF (toZFSetOfToType x)) y)
  choose A hAanti hAsup using hAx
  let n₀ : Nice := fun x ↦ ⟨A x, HasChainCondition.card_lt (hAanti x)⟩
  obtain ⟨i₀, hi₀⟩ := hφ n₀
  have hy_eq : BVSet.bvMem y (BVSet.bvPowerset (BVSet.checkZF μ.ord.toZFSet)) ≤
      BVSet.bvEq y (niceBV n₀) :=
    bvMem_powerset_le_bvEq_niceBV y n₀ hAsup
  exact hy_eq.trans ((bvMem_graph_of_eq (fun i ↦ niceBV (φ i)) i₀ (congrArg niceBV hi₀)).trans
    (le_iSup (fun x ↦ BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓
      BVSet.bvMem (BVSet.bvOPair x y) s) _))

end LocalHelpers

/-! ### Cohen continuum forcing -/

section CohenContinuum

/-- **Cohen Continuum Lower Bound**: `CohenPoset κ.out` ($\mathrm{Fn}(\kappa \times \omega, 2)$)
forces $2^{\check{\aleph}_0} \ge \check{\kappa}$ in $V^{(\mathrm{RO}(\mathrm{Cohen}(\kappa)))}$. -/
theorem cohenPoset_forces_continuum_ge (κ : Cardinal.{u}) :
    BVSet.bvContinuumGe (RegularOpenAlgebra (CohenPoset κ.out)) ℵ₀ κ := by
  classical
  obtain ⟨e⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_out] :
    #κ.ord.ToType = #κ.out)
  let c : κ.ord.ToType → BVSet.{u, u} (RegularOpenAlgebra (CohenPoset κ.out)) :=
    fun a ↦ (cohenRealName (e a)).toBVSet
  have hc_pow : ∀ a, BVSet.bvMem (c a)
      (BVSet.bvPowerset (BVSet.checkZF (ℵ₀ : Cardinal.{u}).ord.toZFSet)) = ⊤ := by
    intro a
    rw [BVSet.bvMem_bvPowerset, eq_top_iff]
    refine le_iInf fun z ↦ le_himp_iff.mpr ?_
    rw [top_inf_eq]
    dsimp only [c]
    rw [cohenRealName_def, PName.toBVSet_mk, BVSet.bvMem_mk]
    refine iSup_le fun n ↦ inf_le_right.trans ?_
    rw [PName.toBVSet_checkPName, BVSet.bvMem_checkZF_eq_biSup]
    exact le_iSup₂_of_le ((n.down : Ordinal.{u}).toZFSet)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
        rw [Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 n.down)) le_rfl
  have hc_inj : ∀ {a₁ a₂ : κ.ord.ToType}, a₁ ≠ a₂ → BVSet.bvEq (c a₁) (c a₂) = ⊥ := by
    intro a₁ a₂ hne
    have hforces := forces_cohenRealName_ne_of_ne (I := κ.out) (e.injective.ne hne)
    rw [Forces_iff, toRegularOpen_top, BVSet.bvVal_not, BVSet.bvVal_bdEqual] at hforces
    simp only [Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hforces
    exact compl_eq_top.mp (top_le_iff.mp hforces)
  let h : BVSet.{u, u} (RegularOpenAlgebra (CohenPoset κ.out)) :=
    ⟨κ.ord.ToType, fun a ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) (c a), fun _ ↦ ⊤⟩
  refine ⟨h, eq_top_iff.mpr ?_⟩
  rw [BVSet.bvIsInj_def, le_inf_iff]
  refine ⟨le_top.trans (bvIsFunc_checkZF_graph κ _ c hc_pow).ge,
    le_iInf fun x₁ ↦ le_himp_iff.mpr (le_iInf fun x₂ ↦ le_himp_iff.mpr
      (le_iInf fun y ↦ le_himp_iff.mpr (le_himp_iff.mpr ?_)))⟩
  refine le_trans (inf_le_right : _ ≤
      BVSet.bvMem (BVSet.bvOPair x₁ y) h ⊓ BVSet.bvMem (BVSet.bvOPair x₂ y) h) ?_
  rw [BVSet.bvMem_mk, BVSet.bvMem_mk, iSup_inf_eq]
  refine iSup_le fun a₁ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun a₂ ↦ ?_
  simp only [top_inf_eq]
  have h1 := BVSet.bvEq_bvOPair_le x₁ y (BVSet.checkZF (toZFSetOfToType a₁)) (c a₁)
  have h2 := BVSet.bvEq_bvOPair_le x₂ y (BVSet.checkZF (toZFSetOfToType a₂)) (c a₂)
  rcases eq_or_ne a₁ a₂ with rfl | hne
  · refine (inf_le_inf (h1.trans inf_le_left) (h2.trans inf_le_left)).trans ?_
    rw [BVSet.bvEq_symm x₂]
    exact BVSet.bvEq_trans _ _ _
  · refine ((inf_le_inf (h1.trans inf_le_right) (h2.trans inf_le_right)).trans ?_).trans bot_le
    rw [BVSet.bvEq_symm y (c a₁)]
    refine (BVSet.bvEq_trans _ y _).trans ?_
    rw [hc_inj hne]

/-- **Cohen Continuum Realization**: when $\kappa \ge \aleph_0$ and $\kappa^{\aleph_0} = \kappa$,
`CohenPoset κ.out` forces $2^{\check{\aleph}_0} = \check{\kappa}$ in
$V^{(\mathrm{RO}(\mathrm{Cohen}(\kappa)))}$. -/
theorem cohenPoset_forces_continuum_eq {κ : Cardinal.{u}} (hκ_inf : ℵ₀ ≤ κ)
    (hκ_pow : κ ^ (ℵ₀ : Cardinal.{u}) = κ) :
    BVSet.bvContinuumEq (RegularOpenAlgebra (CohenPoset κ.out)) ℵ₀ κ := by
  have hge := cohenPoset_forces_continuum_ge κ
  have hκ_ne : κ ≠ 0 := (Cardinal.aleph0_pos.trans_le hκ_inf).ne'
  have hP_card : #(CohenPoset κ.out) ≤ κ := by
    let graph : CohenPoset κ.out → Set ((κ.out × ℕ) × Bool) :=
      fun p ↦ {z : (κ.out × ℕ) × Bool | z.2 ∈ p.toPFun z.1}
    have hgraph_inj : Function.Injective graph := by
      intro p q hpq
      refine AddPoset.ext (funext fun x ↦ Part.ext fun y ↦ ?_)
      exact Set.ext_iff.mp hpq (x, y)
    have hgraph_lt : ∀ p : CohenPoset κ.out, #(graph p) < ℵ₀ := by
      intro p
      let proj : graph p → p.toPFun.Dom := fun z ↦ ⟨z.1.1, (PFun.mem_dom _ _).mpr ⟨z.1.2, z.2⟩⟩
      have hproj_inj : Function.Injective proj := by
        intro ⟨⟨x₁, b₁⟩, h₁⟩ ⟨⟨x₂, b₂⟩, h₂⟩ heq
        have hx : x₁ = x₂ := congrArg Subtype.val heq
        subst hx
        have hb : b₁ = b₂ := Part.mem_unique h₁ h₂
        subst hb
        rfl
      exact (Cardinal.mk_le_of_injective hproj_inj).trans_lt p.card_dom_lt
    have hdom_card : #((κ.out × ℕ) × Bool) = κ := by
      rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_out, Cardinal.mk_denumerable,
        Cardinal.mk_fintype, Fintype.card_bool]
      simp only [Cardinal.lift_aleph0, Cardinal.lift_natCast, Cardinal.lift_id'.{0, u}]
      rw [Cardinal.mul_eq_left hκ_inf hκ_inf Cardinal.aleph0_ne_zero,
        Cardinal.mul_eq_left hκ_inf (Cardinal.natCast_lt_aleph0.le.trans hκ_inf) (by simp)]
    have hset_le : #{S : Set ((κ.out × ℕ) × Bool) | #S < ℵ₀} ≤ κ := by
      have hsub := Cardinal.mk_setOf_card_lt_le
        (X := (κ.out × ℕ) × Bool) (hdom_card.symm ▸ hκ_inf) ℵ₀
      rw [hdom_card, Cardinal.powerlt_aleph0 hκ_inf] at hsub
      exact hsub
    have hinj_set : Function.Injective
        (fun p : CohenPoset κ.out ↦ (⟨graph p, hgraph_lt p⟩ :
          {S : Set ((κ.out × ℕ) × Bool) | #S < ℵ₀})) :=
      fun _ _ h ↦ hgraph_inj (congrArg Subtype.val h)
    exact (Cardinal.mk_le_of_injective hinj_set).trans hset_le
  have hpowlt_le : (#(CohenPoset κ.out)) ^< Cardinal.aleph 1 ≤ κ := by
    rw [← Cardinal.succ_aleph0, Cardinal.powerlt_le]
    intro μ hμ
    have hμ_le : μ ≤ ℵ₀ := Order.lt_succ_iff.mp hμ
    calc (#(CohenPoset κ.out)) ^ μ ≤ κ ^ μ := Cardinal.power_le_power_right hP_card
      _ ≤ κ ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_left hκ_ne hμ_le
      _ = κ := hκ_pow
  have hbound : (max ℵ₀ (#(CohenPoset κ.out) ^< Cardinal.aleph 1)) ^ (ℵ₀ : Cardinal.{u}) ≤ κ :=
    (Cardinal.power_le_power_right (max_le hκ_inf hpowlt_le)).trans_eq hκ_pow
  exact bvContinuumEq_of_bvContinuumGe_of_bvContinuumLe hge
    (bvContinuumLe_of_hasChainCondition (θ := Cardinal.aleph 1) hbound)

end CohenContinuum

/-! ### Easton's lemma for $\kappa^+$-cc $\times$ $\le \kappa$-closed products -/

section EastonLemma

private lemma isClosedBelow_prev {Q : Type u} [Preorder Q] {θ : Cardinal.{u}}
    [IsClosedBelow Q θ] {o : Ordinal.{u}} (q₀ : Q) (η : o.ToType)
    (hη_card : (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η).card < θ)
    (prev : ∀ ζ, ζ < η → Q)
    (hq₀ : ∀ ζ (hζ : ζ < η), prev ζ hζ ≤ q₀)
    (hanti : ∀ ζ₁ ζ₂ (h₁ : ζ₁ < η) (h₂ : ζ₂ < η), ζ₁ ≤ ζ₂ → prev ζ₂ h₂ ≤ prev ζ₁ h₁) :
    ∃ r' ≤ q₀, ∀ ζ (hζ : ζ < η), r' ≤ prev ζ hζ := by
  by_cases hne : ∃ ζ, ζ < η
  · obtain ⟨ζ₀, hζ₀⟩ := hne
    let γ₀ := Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η
    have hγ₀_lt_type : γ₀ < Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop) :=
      Ordinal.typein_lt_type _ η
    have hγ₀_pos : 0 < γ₀ :=
      bot_le.trans_lt ((Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop)).lt_iff_lt.mpr hζ₀)
    let mapζ : Set.Iio γ₀ → {ζ : o.ToType // ζ < η} := fun z ↦
      ⟨Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop) ⟨z.1, z.2.trans hγ₀_lt_type⟩,
        (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop)).lt_iff_lt.mp (by
          change Ordinal.typein _ _ < γ₀
          rw [Ordinal.typein_enum]; exact z.2)⟩
    have hmap_anti : Antitone (fun z : Set.Iio γ₀ ↦ prev (mapζ z).1 (mapζ z).2) := by
      intro z₁ z₂ hz
      refine hanti _ _ (mapζ z₁).2 (mapζ z₂).2 (not_lt.mp fun hlt ↦ ?_)
      have hlt' := (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop)).lt_iff_lt.mpr hlt
      change Ordinal.typein _ (Ordinal.enum _ _) < Ordinal.typein _ (Ordinal.enum _ _) at hlt'
      rw [Ordinal.typein_enum, Ordinal.typein_enum] at hlt'
      exact hz.not_gt hlt'
    obtain ⟨r', hr'⟩ := (isClosedBelow_iff Q θ).mp ‹IsClosedBelow Q θ› hγ₀_pos hη_card
      _ hmap_anti
    have hprev_eq : ∀ {a b : o.ToType} (ha : a < η) (hb : b < η), a = b →
        prev a ha = prev b hb := by
      rintro a b ha hb rfl; rfl
    have hr'_all : ∀ ζ (hζ : ζ < η), r' ≤ prev ζ hζ := fun ζ hζ ↦ by
      let z : Set.Iio γ₀ :=
        ⟨Ordinal.typein _ ζ, (Ordinal.typein ((· < ·) : o.ToType → o.ToType →
          Prop)).lt_iff_lt.mpr hζ⟩
      exact (hr' z).trans_eq (hprev_eq _ _ (Ordinal.enum_typein _ ζ))
    exact ⟨r', (hr'_all ζ₀ hζ₀).trans (hq₀ ζ₀ hζ₀), hr'_all⟩
  · push Not at hne
    exact ⟨q₀, le_rfl, fun ζ hζ ↦ False.elim ((hne ζ).not_gt hζ)⟩

private lemma eastonInnerStep {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)]
    (p₀ : P) (q_in : Q) (x₀ : ZFSet.{u}) (Y : ZFSet.{u})
    (f : BVSet.{u, u} (RegularOpenAlgebra (P × Q)))
    (hf : ∀ q ≤ q_in, ∀ p ≤ p₀, toRegularOpen (p, q) ≤
      ⨆ (y : ZFSet.{u}) (_ : y ∈ Y),
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y)) f) :
    ∃ q_out ≤ q_in, ∃ A : Set P, ∃ y : P → {w : ZFSet.{u} // w ∈ Y},
      IsAntichain Compat A ∧
      (∀ p ∈ A, p ≤ p₀ ∧ toRegularOpen (p, q_out) ≤
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (y p).1)) f) ∧
      toRegularOpen p₀ ≤ ⨆ p ∈ A, toRegularOpen p := by
  classical
  let θ := Order.succ κ
  let StepState := Option (P × {w : ZFSet.{u} // w ∈ Y}) × Q
  let Valid (η : θ.ord.ToType) (prev : ∀ ζ, ζ < η → StepState) : Prop :=
    (∀ ζ (hζ : ζ < η), (prev ζ hζ).2 ≤ q_in) ∧
    (∀ ζ₁ ζ₂ (h₁ : ζ₁ < η) (h₂ : ζ₂ < η), ζ₁ ≤ ζ₂ → (prev ζ₂ h₂).2 ≤ (prev ζ₁ h₁).2) ∧
    (∀ ζ (hζ : ζ < η) py, (prev ζ hζ).1 = some py →
      py.1 ≤ p₀ ∧ toRegularOpen (py.1, (prev ζ hζ).2) ≤
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF py.2.1)) f) ∧
    (∀ ζ₁ ζ₂ (h₁ : ζ₁ < η) (h₂ : ζ₂ < η), ζ₁ < ζ₂ → ∀ py₁ py₂,
      (prev ζ₁ h₁).1 = some py₁ → (prev ζ₂ h₂).1 = some py₂ → ¬ Compat py₁.1 py₂.1)
  have hlower : ∀ (η : θ.ord.ToType) (prev : ∀ ζ, ζ < η → StepState),
      Valid η prev → ∃ r' ≤ q_in, ∀ ζ (hζ : ζ < η), r' ≤ (prev ζ hζ).2 := by
    intro η prev ⟨hqin, hanti, _, _⟩
    have hlt : Ordinal.typein ((· < ·) : θ.ord.ToType → θ.ord.ToType → Prop) η < θ.ord :=
      (Ordinal.typein_lt_type _ η).trans_eq (Ordinal.type_toType θ.ord)
    exact isClosedBelow_prev (θ := θ) q_in η (Cardinal.lt_ord.mp hlt)
      (fun ζ hζ ↦ (prev ζ hζ).2) hqin hanti
  have hnext : ∀ (r' : Q), r' ≤ q_in → ∀ (p : P), p ≤ p₀ →
      ∃ pr : P × Q, pr ≤ (p, r') ∧ ∃ w : {w : ZFSet.{u} // w ∈ Y},
        toRegularOpen pr ≤
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF w.1)) f := by
    intro r' hr' p hp₀
    have hne_sup : toRegularOpen (p, r') ⊓ ⨆ (y : ZFSet.{u}) (_ : y ∈ Y),
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y)) f ≠ ⊥ := by
      rw [inf_eq_left.mpr (hf r' hr' p hp₀)]
      exact toRegularOpen_ne_bot (p, r')
    rw [inf_iSup_eq] at hne_sup
    obtain ⟨w, hw_ne⟩ := exists_ne_bot_of_iSup_ne_bot hne_sup
    rw [inf_iSup_eq] at hw_ne
    obtain ⟨hw1, hw2⟩ := exists_ne_bot_of_iSup_ne_bot hw_ne
    obtain ⟨pr, hpr, hpr_le⟩ := exists_le_of_inf_ne_bot' hw2
    exact ⟨pr, hpr, ⟨w, hw1⟩, hpr_le⟩
  let step : (η : θ.ord.ToType) → (∀ ζ, ζ < η → StepState) → StepState := fun η prev ↦
    if hv : Valid η prev then
      let r' := (hlower η prev hv).choose
      let hr'_spec := (hlower η prev hv).choose_spec
      if hex : ∃ p ≤ p₀, ∀ ζ (hζ : ζ < η) py, (prev ζ hζ).1 = some py → ¬ Compat p py.1 then
        let ex := hnext r' hr'_spec.1 hex.choose hex.choose_spec.1
        (some (ex.choose.1, ex.choose_spec.2.choose), ex.choose.2)
      else
        (none, r')
    else
      (none, q_in)
  let seq : θ.ord.ToType → StepState := wellFounded_lt.fix step
  have hstep_eq : ∀ ζ, seq ζ = step ζ (fun ξ _ ↦ seq ξ) := fun ζ ↦
    wellFounded_lt.fix_eq step ζ
  have hseq_valid : ∀ η : θ.ord.ToType, Valid η (fun ζ _ ↦ seq ζ) := by
    intro η
    refine wellFounded_lt.induction
      (C := fun η ↦ Valid η (fun ζ _ ↦ seq ζ)) η fun η ih ↦ ?_
    refine ⟨fun ζ hζ ↦ ?_, fun ζ₁ ζ₂ h₁ h₂ h12 ↦ ?_, fun ζ hζ py hpy ↦ ?_,
      fun ζ₁ ζ₂ h₁ h₂ h12 py₁ py₂ hpy₁ hpy₂ ↦ ?_⟩
    · change (seq ζ).2 ≤ q_in
      rw [hstep_eq ζ]; dsimp only [step]
      rw [dite_eq_left_of_eq_true (eq_true (ih ζ hζ))]
      by_cases hex : ∃ p ≤ p₀, ∀ ξ (hξ : ξ < ζ) py, (seq ξ).1 = some py → ¬ Compat p py.1
      · rw [dite_eq_left_of_eq_true (eq_true hex)]
        let r' := (hlower ζ _ (ih ζ hζ)).choose
        let hr' := (hlower ζ _ (ih ζ hζ)).choose_spec.1
        exact (hnext r' hr' hex.choose hex.choose_spec.1).choose_spec.1.2.trans hr'
      · rw [dite_eq_right_of_eq_false (eq_false hex)]
        exact (hlower ζ _ (ih ζ hζ)).choose_spec.1
    · rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · change (seq ζ₂).2 ≤ (seq ζ₁).2
        rw [hstep_eq ζ₂]; dsimp only [step]
        rw [dite_eq_left_of_eq_true (eq_true (ih ζ₂ h₂))]
        by_cases hex : ∃ p ≤ p₀, ∀ ξ (hξ : ξ < ζ₂) py, (seq ξ).1 = some py → ¬ Compat p py.1
        · rw [dite_eq_left_of_eq_true (eq_true hex)]
          let r' := (hlower ζ₂ _ (ih ζ₂ h₂)).choose
          let hr' := (hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.1
          exact (hnext r' hr' hex.choose hex.choose_spec.1).choose_spec.1.2.trans
            ((hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.2 ζ₁ hlt)
        · rw [dite_eq_right_of_eq_false (eq_false hex)]
          exact (hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.2 ζ₁ hlt
    · change (seq ζ).1 = some py at hpy
      change py.1 ≤ p₀ ∧ toRegularOpen (py.1, (seq ζ).2) ≤ _
      rw [hstep_eq ζ] at hpy ⊢; dsimp only [step] at hpy ⊢
      rw [dite_eq_left_of_eq_true (eq_true (ih ζ hζ))] at hpy ⊢
      by_cases hex : ∃ p ≤ p₀, ∀ ξ (hξ : ξ < ζ) py, (seq ξ).1 = some py → ¬ Compat p py.1
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hpy ⊢
        obtain rfl := Option.some.inj hpy
        let r' := (hlower ζ _ (ih ζ hζ)).choose
        let hr' := (hlower ζ _ (ih ζ hζ)).choose_spec.1
        let ex := hnext r' hr' hex.choose hex.choose_spec.1
        exact ⟨ex.choose_spec.1.1.trans hex.choose_spec.1, ex.choose_spec.2.choose_spec⟩
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hpy
        cases hpy
    · change (seq ζ₁).1 = some py₁ at hpy₁
      change (seq ζ₂).1 = some py₂ at hpy₂
      rw [hstep_eq ζ₂] at hpy₂; dsimp only [step] at hpy₂
      rw [dite_eq_left_of_eq_true (eq_true (ih ζ₂ h₂))] at hpy₂
      by_cases hex : ∃ p ≤ p₀, ∀ ξ (hξ : ξ < ζ₂) py, (seq ξ).1 = some py → ¬ Compat p py.1
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hpy₂
        obtain rfl := Option.some.inj hpy₂
        intro hc
        let r' := (hlower ζ₂ _ (ih ζ₂ h₂)).choose
        let hr' := (hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.1
        obtain ⟨s, hs1, hs2⟩ := compat_iff.mp hc
        exact (Exists.choose_spec hex).2 ζ₁ h12 py₁ hpy₁
          (compat_iff.mpr ⟨s, hs2.trans
            (hnext r' hr' hex.choose hex.choose_spec.1).choose_spec.1.1, hs1⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hpy₂
        cases hpy₂
  have hex_none : ∃ η₀ : θ.ord.ToType, (seq η₀).1 = none := by
    by_contra hall
    push Not at hall
    let getP : θ.ord.ToType → P := fun η ↦
      ((Option.ne_none_iff_exists'.mp (hall η)).choose).1
    have hgetP_eq : ∀ η, ∃ y, (seq η).1 = some (getP η, y) := fun η ↦ by
      let py := (Option.ne_none_iff_exists'.mp (hall η)).choose
      exact ⟨py.2, (Option.ne_none_iff_exists'.mp (hall η)).choose_spec⟩
    have hstep_ncompat : ∀ {ζ₁ ζ₂ : θ.ord.ToType}, ζ₁ < ζ₂ → ¬ Compat (getP ζ₁) (getP ζ₂) := by
      intro ζ₁ ζ₂ hlt hc
      obtain ⟨y₁, hy₁⟩ := hgetP_eq ζ₁
      obtain ⟨y₂, hy₂⟩ := hgetP_eq ζ₂
      rw [hstep_eq ζ₂] at hy₂; dsimp only [step] at hy₂
      rw [dite_eq_left_of_eq_true (eq_true (hseq_valid ζ₂))] at hy₂
      by_cases hex : ∃ p ≤ p₀, ∀ ξ (hξ : ξ < ζ₂) py, (seq ξ).1 = some py → ¬ Compat p py.1
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hy₂
        let r' := (hlower ζ₂ _ (hseq_valid ζ₂)).choose
        let hr' := (hlower ζ₂ _ (hseq_valid ζ₂)).choose_spec.1
        have hp₂ : getP ζ₂ = (hnext r' hr' hex.choose hex.choose_spec.1).choose.1 :=
          (congrArg Prod.fst (Option.some.inj hy₂)).symm
        have hle : getP ζ₂ ≤ hex.choose :=
          hp₂ ▸ (hnext r' hr' hex.choose hex.choose_spec.1).choose_spec.1.1
        exact hex.choose_spec.2 ζ₁ hlt ⟨getP ζ₁, y₁⟩ hy₁ (hc.of_le_right hle).symm
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hy₂
        cases hy₂
    have hinj : Function.Injective getP := fun η₁ η₂ heq ↦ by
      rcases lt_trichotomy η₁ η₂ with hlt | rfl | hgt
      · exact False.elim (hstep_ncompat hlt (heq ▸ Compat.refl (getP η₁)))
      · rfl
      · exact False.elim (hstep_ncompat hgt (heq ▸ Compat.refl (getP η₂)))
    have hanti : IsAntichain Compat (Set.range getP) := by
      rw [isAntichain_compat_iff]
      rintro _ ⟨η₁, rfl⟩ _ ⟨η₂, rfl⟩ hne
      have hne' : η₁ ≠ η₂ := fun h ↦ hne (congrArg getP h)
      rcases lt_trichotomy η₁ η₂ with hlt | h_eq | hgt
      · exact hstep_ncompat hlt
      · exact False.elim (hne' h_eq)
      · exact fun hc ↦ hstep_ncompat hgt hc.symm
    have hcard : #(Set.range getP) < θ := HasChainCondition.card_lt hanti
    have hmk : #(Set.range getP) = θ := by
      have h1 := Cardinal.mk_range_eq_of_injective hinj
      rw [Cardinal.mk_toType, Cardinal.card_ord] at h1
      exact Cardinal.lift_inj.{u, u}.mp h1
    rw [hmk] at hcard
    exact hcard.false
  obtain ⟨η₀, hη₀⟩ := hex_none
  have hv₀ := hseq_valid η₀
  have hη₀_eq : seq η₀ = step η₀ (fun ζ _ ↦ seq ζ) := hstep_eq η₀
  dsimp only [step] at hη₀_eq
  rw [dite_eq_left_of_eq_true (eq_true hv₀)] at hη₀_eq
  by_cases hex : ∃ p ≤ p₀, ∀ ζ (hζ : ζ < η₀) py, (seq ζ).1 = some py → ¬ Compat p py.1
  · exfalso
    rw [dite_eq_left_of_eq_true (eq_true hex)] at hη₀_eq
    rw [hη₀_eq] at hη₀
    cases hη₀
  · rw [dite_eq_right_of_eq_false (eq_false hex)] at hη₀_eq
    push Not at hex
    have hstep_mem : ∃ w, w ∈ Y := by
      have hne := hf q_in le_rfl p₀ le_rfl
      have hnz : toRegularOpen (p₀, q_in) ⊓ ⨆ (w : ZFSet.{u}) (_ : w ∈ Y),
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF w)) f ≠ ⊥ := by
        rw [inf_eq_left.mpr hne]; exact toRegularOpen_ne_bot (p₀, q_in)
      rw [inf_iSup_eq] at hnz
      obtain ⟨w, hw⟩ := exists_ne_bot_of_iSup_ne_bot hnz
      rw [inf_iSup_eq] at hw
      exact ⟨w, (exists_ne_bot_of_iSup_ne_bot hw).1⟩
    let A : Set P := {p : P | ∃ ζ < η₀, ∃ w, (seq ζ).1 = some (p, w)}
    let q_out := (seq η₀).2
    have hq_out_le : q_out ≤ q_in := by
      dsimp only [q_out]; rw [hη₀_eq]; exact (hlower η₀ _ hv₀).choose_spec.1
    have hq_out_prev : ∀ ζ < η₀, q_out ≤ (seq ζ).2 := fun ζ hζ ↦ by
      dsimp only [q_out]; rw [hη₀_eq]; exact (hlower η₀ _ hv₀).choose_spec.2 ζ hζ
    let y : P → {w : ZFSet.{u} // w ∈ Y} := fun p ↦
      if hp : p ∈ A then hp.choose_spec.2.choose
      else ⟨hstep_mem.choose, hstep_mem.choose_spec⟩
    refine ⟨q_out, hq_out_le, A, y, ?_, ?_, ?_⟩
    · rw [isAntichain_compat_iff]
      rintro p₁ ⟨ζ₁, hζ₁, w₁, h1⟩ p₂ ⟨ζ₂, hζ₂, w₂, h2⟩ hne
      rcases lt_trichotomy ζ₁ ζ₂ with hlt | rfl | hgt
      · exact hv₀.2.2.2 ζ₁ ζ₂ hζ₁ hζ₂ hlt _ _ h1 h2
      · exfalso; rw [h1] at h2; exact hne (congrArg Prod.fst (Option.some.inj h2))
      · exact fun hc ↦ hv₀.2.2.2 ζ₂ ζ₁ hζ₂ hζ₁ hgt _ _ h2 h1 hc.symm
    · intro p hp
      have hy_eq : y p = hp.choose_spec.2.choose := dite_eq_left_of_eq_true (eq_true hp)
      rw [hy_eq]
      have hpair := hv₀.2.2.1 hp.choose hp.choose_spec.1 (p, hp.choose_spec.2.choose)
        hp.choose_spec.2.choose_spec
      exact ⟨hpair.1, (toRegularOpen.monotone (Prod.mk_le_mk.mpr
        ⟨le_rfl, hq_out_prev _ hp.choose_spec.1⟩)).trans hpair.2⟩
    · rw [← disjoint_compl_right_iff, disjoint_iff]
      by_contra hne
      obtain ⟨p, hp⟩ := exists_toRegularOpen_le hne
      obtain ⟨r, hrp, hrp₀⟩ :=
        compat_iff.mp (toRegularOpen_le_iff.mp (hp.trans inf_le_left) p le_rfl)
      have hr_compl : toRegularOpen r ≤ (⨆ q ∈ A, toRegularOpen q)ᶜ :=
        (toRegularOpen.monotone hrp).trans (hp.trans inf_le_right)
      obtain ⟨ζ, hζ, py, hpy, hc⟩ := hex r hrp₀
      obtain ⟨s, hsr, hspy⟩ := hc
      have hpy_in : py.1 ∈ A := ⟨ζ, hζ, py.2, by rcases py with ⟨p', y'⟩; exact hpy⟩
      have hle_bot : toRegularOpen s ≤ ⊥ := by
        calc toRegularOpen s ≤ toRegularOpen r ⊓ toRegularOpen py.1 :=
              le_inf (toRegularOpen.monotone hsr) (toRegularOpen.monotone hspy)
          _ ≤ (⨆ q ∈ A, toRegularOpen q)ᶜ ⊓ ⨆ q ∈ A, toRegularOpen q :=
              inf_le_inf hr_compl (le_iSup₂_of_le py.1 hpy_in le_rfl)
          _ = ⊥ := compl_inf_eq_bot
      exact toRegularOpen_ne_bot s (le_bot_iff.mp hle_bot)

private lemma eastonLemma_ground_aux {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)]
    {γ : Ordinal.{u}} (hγ : γ.card ≤ κ)
    (Y : ZFSet.{u}) (f : BVSet.{u, u} (RegularOpenAlgebra (P × Q)))
    (p₀ : P) (q₀ : Q)
    (hf : toRegularOpen (p₀, q₀) ≤
      BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y)) :
    ∃ q' ≤ q₀, ∃ A : γ.ToType → Set P, ∃ y : γ.ToType → P → {w : ZFSet.{u} // w ∈ Y},
      (∀ η, IsAntichain Compat (A η)) ∧
      (∀ η, ∀ p ∈ A η, p ≤ p₀) ∧
      (let g : BVSet.{u, u} (RegularOpenAlgebra P) :=
        ⟨Σ η : γ.ToType, A η,
          fun s ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType s.1))
            (BVSet.checkZF (y s.1 s.2.1).1),
          fun s ↦ toRegularOpen s.2.1⟩
      toRegularOpen (p₀, q') ≤ BVSet.bvEq f (bvLiftFst g) ∧
      ∀ {p : P} {q : Q} {x₀ y₀ : ZFSet.{u}},
        x₀ ∈ γ.toZFSet → y₀ ∈ Y →
        toRegularOpen (p, q) ≤
          toRegularOpen (p₀, q') ⊓
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f →
        ∃ η : γ.ToType, ∃ p₁ ∈ A η, y₀ = (y η p₁).1) := by
  classical
  let o : Ordinal.{u} := γ + 1
  let Valid (η : o.ToType) (prev : ∀ ζ, ζ < η → Q) : Prop :=
    (∀ ζ (hζ : ζ < η), prev ζ hζ ≤ q₀) ∧
    (∀ ζ₁ ζ₂ (h₁ : ζ₁ < η) (h₂ : ζ₂ < η), ζ₁ ≤ ζ₂ → prev ζ₂ h₂ ≤ prev ζ₁ h₁)
  have hlower : ∀ (η : o.ToType) (prev : ∀ ζ, ζ < η → Q),
      Valid η prev → ∃ q_in ≤ q₀, ∀ ζ (hζ : ζ < η), q_in ≤ prev ζ hζ := by
    intro η prev ⟨hqin, hanti⟩
    have hγ₀_lt : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η < o :=
      (Ordinal.typein_lt_type _ η).trans_eq (Ordinal.type_toType o)
    have hγ₀_le : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η ≤ γ :=
      Order.lt_succ_iff.mp hγ₀_lt
    have hη_card : (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η).card < Order.succ κ :=
      ((Ordinal.card_le_card hγ₀_le).trans hγ).trans_lt (Order.lt_succ κ)
    exact isClosedBelow_prev (θ := Order.succ κ) q₀ η hη_card prev hqin hanti
  have hinner : ∀ (η : o.ToType) (q_in : Q), q_in ≤ q₀ →
      Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η < γ →
      ∃ q_out ≤ q_in, ∃ A : Set P, ∃ y : P → {w : ZFSet.{u} // w ∈ Y},
        IsAntichain Compat A ∧
        (∀ p ∈ A, p ≤ p₀ ∧ toRegularOpen (p, q_out) ≤
          BVSet.bvMem (BVSet.bvOPair
            (BVSet.checkZF (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η).toZFSet)
            (BVSet.checkZF (y p).1)) f) ∧
        toRegularOpen p₀ ≤ ⨆ p ∈ A, toRegularOpen p := by
    intro η q_in hq_in hlt
    refine eastonInnerStep (κ := κ) p₀ q_in
      (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η).toZFSet Y f fun q hq p hp ↦ ?_
    have hle : toRegularOpen (p, q) ≤
        BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y) :=
      (toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨hp, hq.trans hq_in⟩)).trans hf
    exact BVSet.le_biSup_bvMem_bvOPair_of_le_bvIsFunc hle
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  let step : (η : o.ToType) → (∀ ζ, ζ < η → Q) → Q := fun η prev ↦
    if hv : Valid η prev then
      let q_in := (hlower η prev hv).choose
      let hq_in := (hlower η prev hv).choose_spec.1
      if hlt : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η < γ then
        (hinner η q_in hq_in hlt).choose
      else
        q_in
    else
      q₀
  let seq : o.ToType → Q := wellFounded_lt.fix step
  have hstep_eq : ∀ ζ, seq ζ = step ζ (fun ξ _ ↦ seq ξ) := fun ζ ↦
    wellFounded_lt.fix_eq step ζ
  have hseq_valid : ∀ η : o.ToType, Valid η (fun ζ _ ↦ seq ζ) := by
    intro η
    refine wellFounded_lt.induction
      (C := fun η ↦ Valid η (fun ζ _ ↦ seq ζ)) η fun η ih ↦ ?_
    refine ⟨fun ζ hζ ↦ ?_, fun ζ₁ ζ₂ h₁ h₂ h12 ↦ ?_⟩
    · change seq ζ ≤ q₀
      rw [hstep_eq ζ]; dsimp only [step]
      rw [dite_eq_left_of_eq_true (eq_true (ih ζ hζ))]
      by_cases hlt : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) ζ < γ
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]
        let q_in := (hlower ζ _ (ih ζ hζ)).choose
        let hq_in := (hlower ζ _ (ih ζ hζ)).choose_spec.1
        exact (hinner ζ q_in hq_in hlt).choose_spec.1.trans hq_in
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]
        exact (hlower ζ _ (ih ζ hζ)).choose_spec.1
    · rcases eq_or_lt_of_le h12 with rfl | hlt12
      · exact le_rfl
      · change seq ζ₂ ≤ seq ζ₁
        rw [hstep_eq ζ₂]; dsimp only [step]
        rw [dite_eq_left_of_eq_true (eq_true (ih ζ₂ h₂))]
        by_cases hlt : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) ζ₂ < γ
        · rw [dite_eq_left_of_eq_true (eq_true hlt)]
          let q_in := (hlower ζ₂ _ (ih ζ₂ h₂)).choose
          let hq_in := (hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.1
          exact (hinner ζ₂ q_in hq_in hlt).choose_spec.1.trans
            ((hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.2 ζ₁ hlt12)
        · rw [dite_eq_right_of_eq_false (eq_false hlt)]
          exact (hlower ζ₂ _ (ih ζ₂ h₂)).choose_spec.2 ζ₁ hlt12
  have hγ_lt_o : γ < Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop) := by
    rw [Ordinal.type_toType]; exact Order.lt_succ γ
  let η_top : o.ToType := Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop) ⟨γ, hγ_lt_o⟩
  have hη_top_eq : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η_top = γ :=
    Ordinal.typein_enum _ _
  have hv_top := hseq_valid η_top
  have htop_not_lt : ¬ Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) η_top < γ := by
    rw [hη_top_eq]; exact lt_irrefl γ
  let q' := seq η_top
  have hq'_le : q' ≤ q₀ := by
    dsimp only [q']
    rw [hstep_eq η_top]; dsimp only [step]
    rw [dite_eq_left_of_eq_true (eq_true hv_top),
      dite_eq_right_of_eq_false (eq_false htop_not_lt)]
    exact (hlower η_top _ hv_top).choose_spec.1
  have hq'_prev : ∀ ζ < η_top, q' ≤ seq ζ := fun ζ hζ ↦ by
    dsimp only [q']
    rw [hstep_eq η_top]; dsimp only [step]
    rw [dite_eq_left_of_eq_true (eq_true hv_top),
      dite_eq_right_of_eq_false (eq_false htop_not_lt)]
    exact (hlower η_top _ hv_top).choose_spec.2 ζ hζ
  let toO : γ.ToType → o.ToType := fun ξ ↦
    Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)
      ⟨Ordinal.typein ((· < ·) : γ.ToType → γ.ToType → Prop) ξ,
        ((Ordinal.typein_lt_type _ ξ).trans_eq (Ordinal.type_toType γ)).trans
          ((Order.lt_succ γ).trans_eq (Ordinal.type_toType o).symm)⟩
  have htoO_typein : ∀ ξ : γ.ToType,
      Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) (toO ξ) =
        Ordinal.typein ((· < ·) : γ.ToType → γ.ToType → Prop) ξ := fun ξ ↦
    Ordinal.typein_enum _ _
  have htoO_lt_γ : ∀ ξ : γ.ToType,
      Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) (toO ξ) < γ := fun ξ ↦ by
    rw [htoO_typein]
    exact (Ordinal.typein_lt_type _ ξ).trans_eq (Ordinal.type_toType γ)
  have htoO_lt_top : ∀ ξ : γ.ToType, toO ξ < η_top := fun ξ ↦
    (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop)).lt_iff_lt.mp
      ((htoO_lt_γ ξ).trans_eq hη_top_eq.symm)
  let wspec (ξ : γ.ToType) :=
    (hinner (toO ξ) (hlower (toO ξ) _ (hseq_valid (toO ξ))).choose
      (hlower (toO ξ) _ (hseq_valid (toO ξ))).choose_spec.1 (htoO_lt_γ ξ)).choose_spec
  let A : γ.ToType → Set P := fun ξ ↦ (wspec ξ).2.choose
  let y : γ.ToType → P → {w : ZFSet.{u} // w ∈ Y} := fun ξ ↦ (wspec ξ).2.choose_spec.choose
  have hAanti : ∀ ξ, IsAntichain Compat (A ξ) := fun ξ ↦
    (wspec ξ).2.choose_spec.choose_spec.1
  have hAmem : ∀ ξ, ∀ p ∈ A ξ, p ≤ p₀ ∧ toRegularOpen (p, q') ≤
      BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType ξ))
        (BVSet.checkZF (y ξ p).1)) f := by
    intro ξ p hp
    have hspec := (wspec ξ).2.choose_spec.choose_spec.2.1 p hp
    have hseq_eq : seq (toO ξ) =
        (hinner (toO ξ) (hlower (toO ξ) _ (hseq_valid (toO ξ))).choose
          (hlower (toO ξ) _ (hseq_valid (toO ξ))).choose_spec.1 (htoO_lt_γ ξ)).choose := by
      rw [hstep_eq (toO ξ)]; dsimp only [step]
      rw [dite_eq_left_of_eq_true (eq_true (hseq_valid (toO ξ))),
        dite_eq_left_of_eq_true (eq_true (htoO_lt_γ ξ))]
    refine ⟨hspec.1, ?_⟩
    have hle_seq : toRegularOpen (p, q') ≤ toRegularOpen (p, seq (toO ξ)) :=
      toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq'_prev (toO ξ) (htoO_lt_top ξ)⟩)
    rw [hseq_eq] at hle_seq
    have hx_eq : (Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) (toO ξ)).toZFSet =
        toZFSetOfToType ξ := by
      rw [htoO_typein]; rfl
    exact hle_seq.trans (hx_eq ▸ hspec.2)
  have hAsup : ∀ ξ, toRegularOpen p₀ ≤ ⨆ p ∈ A ξ, toRegularOpen p := fun ξ ↦
    (wspec ξ).2.choose_spec.choose_spec.2.2
  let g : BVSet.{u, u} (RegularOpenAlgebra P) :=
    ⟨Σ η : γ.ToType, A η,
      fun s ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType s.1))
        (BVSet.checkZF (y s.1 s.2.1).1),
      fun s ↦ toRegularOpen s.2.1⟩
  refine ⟨q', hq'_le, A, y, hAanti, fun ξ p hp ↦ (hAmem ξ p hp).1, ?_, ?_⟩
  · have hq'f : toRegularOpen (p₀, q') ≤
        BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y) :=
      (toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq'_le⟩)).trans hf
    rw [BVSet.bvEq_eq_iInf_himp]
    refine le_iInf fun z ↦ le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
    · have hmem_f := BVSet.inf_bvMem_le_biSup_bvEq_bvOPair_of_le_bvIsFunc hq'f z
      have hdup : toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f ≤
          (toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f) ⊓
            ⨆ (x₀ : ZFSet.{u}) (_ : x₀ ∈ γ.toZFSet), ⨆ (y₀ : ZFSet.{u}) (_ : y₀ ∈ Y),
              BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) :=
        le_inf le_rfl hmem_f
      refine hdup.trans ?_
      rw [inf_iSup_eq]; refine iSup_le fun x₀ ↦ ?_
      rw [inf_iSup_eq]; refine iSup_le fun hx₀ ↦ ?_
      rw [inf_iSup_eq]; refine iSup_le fun y₀ ↦ ?_
      rw [inf_iSup_eq]; refine iSup_le fun hy₀ ↦ ?_
      let ξ := (equivToTypeToZFSet γ).symm ⟨x₀, hx₀⟩
      have hx_eq : toZFSetOfToType ξ = x₀ :=
        congrArg Subtype.val ((equivToTypeToZFSet γ).apply_symm_apply ⟨x₀, hx₀⟩)
      have hsup_ro : toRegularOpen (p₀, q') ≤ ⨆ p ∈ A ξ, roLiftFst (Q := Q) (toRegularOpen p) := by
        calc toRegularOpen (p₀, q') ≤ roLiftFst (Q := Q) (toRegularOpen p₀) :=
              toRegularOpen_pair_le_roLiftFst_iff.mpr le_rfl
          _ ≤ roLiftFst (Q := Q) (⨆ p ∈ A ξ, toRegularOpen p) := roLiftFst_mono (hAsup ξ)
          _ = ⨆ p ∈ A ξ, roLiftFst (Q := Q) (toRegularOpen p) := by simp only [roLiftFst_iSup]
      have hdup2 : (toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f) ⊓
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) ≤
          ((toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f) ⊓
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀))) ⊓
              ⨆ p ∈ A ξ, roLiftFst (Q := Q) (toRegularOpen p) :=
        le_inf le_rfl ((inf_le_left.trans inf_le_left).trans hsup_ro)
      refine hdup2.trans ?_
      rw [inf_iSup_eq]; refine iSup_le fun p ↦ ?_
      rw [inf_iSup_eq]; refine iSup_le fun hp ↦ ?_
      have hp_pair : toRegularOpen (p₀, q') ⊓ roLiftFst (Q := Q) (toRegularOpen p) ≤
          toRegularOpen (p, q') :=
        toRegularOpen_pair_inf_roLiftFst_le p p₀ q'
      rcases eq_or_ne y₀ (y ξ p).1 with rfl | hne
      · have hle_g : roLiftFst (Q := Q) (toRegularOpen p) ⊓
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (y ξ p).1)) ≤
            BVSet.bvMem z (bvLiftFst g) := by
          dsimp only [g]
          rw [bvLiftFst_mk, BVSet.bvMem_mk]
          refine le_iSup_of_le ⟨ξ, ⟨p, hp⟩⟩ ?_
          rw [bvLiftFst_bvOPair, bvLiftFst_checkZF (P := P) (Q := Q),
            bvLiftFst_checkZF (P := P) (Q := Q), hx_eq]
        exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hle_g
      · have hbot := BVSet.inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hq'f hx₀ hy₀ (y ξ p).2 hne
        have hc := BVSet.bvMem_congr_left z
          (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f
        have hmem_y₀ : ((toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f) ⊓
              BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀))) ⊓
              roLiftFst (Q := Q) (toRegularOpen p) ≤
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f :=
          (le_inf (inf_le_left.trans inf_le_right)
            (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans hc
        have hmem_yp : ((toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f) ⊓
              BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀))) ⊓
              roLiftFst (Q := Q) (toRegularOpen p) ≤
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (y ξ p).1)) f := by
          refine (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans
            (hp_pair.trans ?_)
          rw [← hx_eq]
          exact (hAmem ξ p hp).2
        have hle_bot : ((toRegularOpen (p₀, q') ⊓ BVSet.bvMem z f) ⊓
              BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀))) ⊓
              roLiftFst (Q := Q) (toRegularOpen p) ≤ ⊥ := by
          rw [← hbot]
          exact le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) hmem_y₀) hmem_yp
        exact hle_bot.trans bot_le
    · have hmem_g_sup : BVSet.bvMem z (bvLiftFst g) =
          ⨆ s : Σ η : γ.ToType, A η,
            roLiftFst (Q := Q) (toRegularOpen s.2.1) ⊓
              BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType s.1))
                (BVSet.checkZF (y s.1 s.2.1).1)) := by
        dsimp only [g]
        rw [bvLiftFst_mk, BVSet.bvMem_mk]
        refine iSup_congr fun s ↦ ?_
        rw [bvLiftFst_bvOPair, bvLiftFst_checkZF (P := P) (Q := Q),
          bvLiftFst_checkZF (P := P) (Q := Q)]
      rw [hmem_g_sup, inf_iSup_eq]
      refine iSup_le fun s ↦ ?_
      have hp_pair : toRegularOpen (p₀, q') ⊓ roLiftFst (Q := Q) (toRegularOpen s.2.1) ≤
          toRegularOpen (s.2.1, q') :=
        toRegularOpen_pair_inf_roLiftFst_le s.2.1 p₀ q'
      have hmem_s : toRegularOpen (p₀, q') ⊓
            (roLiftFst (Q := Q) (toRegularOpen s.2.1) ⊓
              BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType s.1))
                (BVSet.checkZF (y s.1 s.2.1).1))) ≤
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType s.1))
            (BVSet.checkZF (y s.1 s.2.1).1)) f :=
        (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
          (hp_pair.trans (hAmem s.1 s.2.1 s.2.2).2)
      refine (le_inf (inf_le_right.trans inf_le_right) hmem_s).trans ?_
      rw [BVSet.bvEq_symm z]
      exact BVSet.bvMem_congr_left _ _ f
  · intro p q x₀ y₀ hx₀ hy₀ hp
    have hq'f : toRegularOpen (p₀, q') ≤
        BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y) :=
      (toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq'_le⟩)).trans hf
    let ξ := (equivToTypeToZFSet γ).symm ⟨x₀, hx₀⟩
    have hx_eq : toZFSetOfToType ξ = x₀ :=
      congrArg Subtype.val ((equivToTypeToZFSet γ).apply_symm_apply ⟨x₀, hx₀⟩)
    have hsup_ro : toRegularOpen (p₀, q') ≤ ⨆ p₁ ∈ A ξ, roLiftFst (Q := Q) (toRegularOpen p₁) := by
      calc toRegularOpen (p₀, q') ≤ roLiftFst (Q := Q) (toRegularOpen p₀) :=
            toRegularOpen_pair_le_roLiftFst_iff.mpr le_rfl
        _ ≤ roLiftFst (Q := Q) (⨆ p₁ ∈ A ξ, toRegularOpen p₁) := roLiftFst_mono (hAsup ξ)
        _ = ⨆ p₁ ∈ A ξ, roLiftFst (Q := Q) (toRegularOpen p₁) := by simp only [roLiftFst_iSup]
    have hne : toRegularOpen (p, q) ⊓ ⨆ p₁ ∈ A ξ, roLiftFst (Q := Q) (toRegularOpen p₁) ≠ ⊥ := by
      rw [inf_eq_left.mpr ((hp.trans inf_le_left).trans hsup_ro)]
      exact toRegularOpen_ne_bot (p, q)
    rw [inf_iSup_eq] at hne
    obtain ⟨p₁, hp₁⟩ := exists_ne_bot_of_iSup_ne_bot hne
    rw [inf_iSup_eq] at hp₁
    obtain ⟨hp₁A, hp₁_ne⟩ := exists_ne_bot_of_iSup_ne_bot hp₁
    refine ⟨ξ, p₁, hp₁A, ?_⟩
    by_contra hne_y
    have hbot := BVSet.inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hq'f hx₀ hy₀ (y ξ p₁).2 hne_y
    have h1 : toRegularOpen (p, q) ⊓ roLiftFst (Q := Q) (toRegularOpen p₁) ≤
        toRegularOpen (p₀, q') ⊓
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f :=
      inf_le_left.trans hp
    have h2 : toRegularOpen (p, q) ⊓ roLiftFst (Q := Q) (toRegularOpen p₁) ≤
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (y ξ p₁).1)) f := by
      refine (le_inf (inf_le_left.trans (hp.trans inf_le_left)) inf_le_right).trans ?_
      refine (toRegularOpen_pair_inf_roLiftFst_le p₁ p₀ q').trans ?_
      rw [← hx_eq]
      exact (hAmem ξ p₁ hp₁A).2
    have hle_bot : toRegularOpen (p, q) ⊓ roLiftFst (Q := Q) (toRegularOpen p₁) ≤ ⊥ := by
      rw [← hbot]
      exact le_inf h1 h2
    exact hp₁_ne (le_bot_iff.mp hle_bot)

/-- **Easton's Lemma (Ground-Name Approximation)**: if `P` is $\kappa^+$-cc and `Q` is
${\le}\kappa$-closed, then every $(P \times Q)$-name for a function $\check{\kappa} \to \check{Y}$
is densely equal below any $(p_0, q_0)$ to a lifted $P$-name `bvLiftFst g` after shrinking only
`q_0` to some `q' ≤ q_0`. -/
theorem eastonLemma_dense_ground_name {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}}
    (Y : ZFSet.{u}) (f : BVSet.{u, u} (RegularOpenAlgebra (P × Q)))
    (p₀ : P) (q₀ : Q)
    (hf : toRegularOpen (p₀, q₀) ≤
      BVSet.bvIsFunc f (BVSet.checkZF κ.ord.toZFSet) (BVSet.checkZF Y))
    [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)] :
    ∃ q' ≤ q₀, ∃ g : BVSet.{u, u} (RegularOpenAlgebra P),
      toRegularOpen (p₀, q') ≤ BVSet.bvEq f (bvLiftFst g) := by
  obtain ⟨q', hq', _, _, _, _, hEq, _⟩ :=
    eastonLemma_ground_aux (P := P) (Q := Q) (κ := κ) (γ := κ.ord)
      (Cardinal.card_ord κ).le Y f p₀ q₀ hf
  exact ⟨q', hq', _, hEq⟩

/-- **Easton's Lemma (Preservation of $\kappa^+$)**: if $\kappa \ge \aleph_0$, `P` satisfies the
$\kappa^+$-chain condition, and `Q` is ${\le}\kappa$-closed, then $\kappa^+$ remains regular in
$V^{(\mathrm{RO}(P \times Q))}$. -/
theorem eastonLemma_preserves_succ_regular {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)] :
    BVSet.bvIsRegular (RegularOpenAlgebra (P × Q)) (Order.succ κ) := by
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  refine ⟨hreg.aleph0_le, fun γ hγ f ↦ ?_⟩
  set b := BVSet.bvIsCofinal f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF (Order.succ κ).ord.toZFSet)
  by_contra hb
  obtain ⟨⟨p₀, q₀⟩, hpq⟩ := exists_toRegularOpen_le hb
  have hγ_card : γ.card ≤ κ := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hγ)
  obtain ⟨q', hq', A, y, hAanti, _, _, hcov⟩ :=
    eastonLemma_ground_aux (P := P) (Q := Q) (κ := κ) (γ := γ) hγ_card
      (Order.succ κ).ord.toZFSet f p₀ q₀ (hpq.trans inf_le_left)
  let H : Set ZFSet.{u} := {w : ZFSet.{u} | ∃ η : γ.ToType, ∃ p ∈ A η, (y η p).1 = w}
  have hH_card : #H < Cardinal.lift.{u + 1, u} (Order.succ κ) := by
    let φ : ULift.{u + 1} (Σ η : γ.ToType, A η) → H :=
      fun s ↦ ⟨(y s.down.1 s.down.2.1).1, ⟨s.down.1, s.down.2.1, s.down.2.2, rfl⟩⟩
    have hφ_surj : Function.Surjective φ :=
      fun ⟨_, η, p, hp, hw⟩ ↦ ⟨⟨⟨η, ⟨p, hp⟩⟩⟩, Subtype.ext hw⟩
    have hsum_lt : #(Σ η : γ.ToType, A η) < Order.succ κ := by
      rw [Cardinal.mk_sigma]
      have hle_sum : Cardinal.sum (fun η : γ.ToType ↦ #(A η)) ≤
          Cardinal.sum (fun _ : γ.ToType ↦ κ) :=
        Cardinal.sum_le_sum _ _ fun η ↦
          Order.lt_succ_iff.mp (HasChainCondition.card_lt (hAanti η))
      refine hle_sum.trans_lt ?_
      rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_toType]
      have hmul : γ.card * κ ≤ κ := by
        calc γ.card * κ ≤ κ * κ := mul_le_mul' hγ_card le_rfl
          _ = κ := Cardinal.mul_eq_self hκ
      exact hmul.trans_lt (Order.lt_succ κ)
    refine (Cardinal.mk_le_of_surjective hφ_surj).trans_lt ?_
    simpa only [Cardinal.mk_uLift, Cardinal.lift_lt] using hsum_lt
  have hbot : toRegularOpen (p₀, q') = ⊥ :=
    bvIsCofinal_eq_bot_of_ground_cover hreg f (toRegularOpen (p₀, q'))
      ((toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq'⟩)).trans hpq) H hH_card
      fun {pq} {x₀ y₀} hx₀ hy₀ hle ↦ by
        obtain ⟨η, p₁, hp₁, hy_eq⟩ := hcov hx₀ hy₀ hle
        exact ⟨η, p₁, hp₁, hy_eq.symm⟩
  exact toRegularOpen_ne_bot (p₀, q') hbot

/-- **Easton's Lemma (No New Subsets of $\kappa$)**: if `P` satisfies the $\kappa^+$-chain
condition and `Q` is ${\le}\kappa$-closed, then every $(P \times Q)$-name for a subset of
$\check{\kappa}$ is densely equal below any $(p_0, q_0)$ to a lifted $P$-name `bvLiftFst T`
after shrinking only `q_0` to `q' ≤ q_0`. -/
theorem eastonLemma_no_new_subsets {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}}
    (S : BVSet.{u, u} (RegularOpenAlgebra (P × Q)))
    (p₀ : P) (q₀ : Q)
    (hS : toRegularOpen (p₀, q₀) ≤
      BVSet.bvMem S (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)))
    [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)] :
    ∃ q' ≤ q₀, ∃ T : BVSet.{u, u} (RegularOpenAlgebra P),
      BVSet.bvMem T (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)) = ⊤ ∧
      toRegularOpen (p₀, q') ≤ BVSet.bvEq S (bvLiftFst T) := by
  classical
  let y0 : ZFSet.{u} := (0 : Ordinal.{u}).toZFSet
  let y1 : ZFSet.{u} := (1 : Ordinal.{u}).toZFSet
  let Y : ZFSet.{u} := (2 : Ordinal.{u}).toZFSet
  have hy0_mem : y0 ∈ Y :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.zero_lt_succ 1)
  have hy1_mem : y1 ∈ Y := Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.one_lt_two)
  have hy10_ne : y1 ≠ y0 := fun h ↦ by
    have : (1 : Ordinal.{u}) = 0 := Ordinal.toZFSet_injective h
    exact one_ne_zero this
  let f : BVSet.{u, u} (RegularOpenAlgebra (P × Q)) :=
    ⟨κ.ord.ToType ⊕ κ.ord.ToType,
      Sum.elim (fun i ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1))
        (fun i ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y0)),
      Sum.elim (fun i ↦ BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S)
        (fun i ↦ (BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S)ᶜ)⟩
  have hf_func : BVSet.bvIsFunc f (BVSet.checkZF κ.ord.toZFSet) (BVSet.checkZF Y) = ⊤ := by
    rw [BVSet.bvIsFunc_def, eq_top_iff, le_inf_iff, le_inf_iff]
    refine ⟨⟨le_iInf fun z ↦ le_himp_iff.mpr ?_, le_iInf fun x ↦ le_himp_iff.mpr
      (le_iInf fun b₁ ↦ le_himp_iff.mpr (le_iInf fun b₂ ↦ le_himp_iff.mpr
        (le_himp_iff.mpr ?_)))⟩, le_iInf fun x ↦ le_himp_iff.mpr ?_⟩
    · rw [top_inf_eq]; dsimp only [f]; rw [BVSet.bvMem_mk]
      refine iSup_le fun s ↦ ?_
      rcases s with i | i
      · exact le_iSup_of_le (BVSet.checkZF (toZFSetOfToType i)) (le_inf
          (inf_le_left.trans (le_top.trans (BVSet.bvMem_checkZF_of_mem (toZFSetOfToType_mem i)).ge))
          (le_iSup_of_le (BVSet.checkZF y1) (le_inf (inf_le_left.trans
            (le_top.trans (BVSet.bvMem_checkZF_of_mem hy1_mem).ge)) inf_le_right)))
      · exact le_iSup_of_le (BVSet.checkZF (toZFSetOfToType i)) (le_inf
          (inf_le_left.trans (le_top.trans (BVSet.bvMem_checkZF_of_mem (toZFSetOfToType_mem i)).ge))
          (le_iSup_of_le (BVSet.checkZF y0) (le_inf (inf_le_left.trans
            (le_top.trans (BVSet.bvMem_checkZF_of_mem hy0_mem).ge)) inf_le_right)))
    · refine le_trans (inf_le_right : _ ≤ BVSet.bvMem _ _ ⊓ BVSet.bvMem _ _) ?_
      dsimp only [f]; rw [BVSet.bvMem_mk, BVSet.bvMem_mk, iSup_inf_eq]
      refine iSup_le fun s₁ ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun s₂ ↦ ?_
      rcases s₁ with i₁ | i₁ <;> rcases s₂ with i₂ | i₂
      · have h1 := BVSet.bvEq_bvOPair_le x b₁
          (BVSet.checkZF (B := RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₁)) (BVSet.checkZF y1)
        have h2 := BVSet.bvEq_bvOPair_le x b₂
          (BVSet.checkZF (B := RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₂)) (BVSet.checkZF y1)
        refine (inf_le_inf (inf_le_right.trans (h1.trans inf_le_right))
          (inf_le_right.trans (h2.trans inf_le_right))).trans ?_
        rw [BVSet.bvEq_symm b₂]; exact BVSet.bvEq_trans _ _ _
      · rcases eq_or_ne i₁ i₂ with rfl | hne
        · exact ((inf_le_inf inf_le_left inf_le_left).trans inf_compl_eq_bot.le).trans bot_le
        · have h1 := BVSet.bvEq_bvOPair_le x b₁
            (BVSet.checkZF (B :=
              RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₁)) (BVSet.checkZF y1)
          have h2 := BVSet.bvEq_bvOPair_le x b₂
            (BVSet.checkZF (B :=
              RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₂)) (BVSet.checkZF y0)
          refine ((inf_le_inf (inf_le_right.trans (h1.trans inf_le_left))
            (inf_le_right.trans (h2.trans inf_le_left))).trans ?_).trans bot_le
          rw [BVSet.bvEq_symm x]; refine (BVSet.bvEq_trans _ x _).trans ?_
          rw [BVSet.bvEq_checkZF_of_ne (fun h ↦ hne (toZFSetOfToType_injective h))]
      · rcases eq_or_ne i₁ i₂ with rfl | hne
        · exact ((inf_le_inf inf_le_left inf_le_left).trans compl_inf_eq_bot.le).trans bot_le
        · have h1 := BVSet.bvEq_bvOPair_le x b₁
            (BVSet.checkZF (B :=
              RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₁)) (BVSet.checkZF y0)
          have h2 := BVSet.bvEq_bvOPair_le x b₂
            (BVSet.checkZF (B :=
              RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₂)) (BVSet.checkZF y1)
          refine ((inf_le_inf (inf_le_right.trans (h1.trans inf_le_left))
            (inf_le_right.trans (h2.trans inf_le_left))).trans ?_).trans bot_le
          rw [BVSet.bvEq_symm x]; refine (BVSet.bvEq_trans _ x _).trans ?_
          rw [BVSet.bvEq_checkZF_of_ne (fun h ↦ hne (toZFSetOfToType_injective h))]
      · have h1 := BVSet.bvEq_bvOPair_le x b₁
          (BVSet.checkZF (B := RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₁)) (BVSet.checkZF y0)
        have h2 := BVSet.bvEq_bvOPair_le x b₂
          (BVSet.checkZF (B := RegularOpenAlgebra (P × Q)) (toZFSetOfToType i₂)) (BVSet.checkZF y0)
        refine (inf_le_inf (inf_le_right.trans (h1.trans inf_le_right))
          (inf_le_right.trans (h2.trans inf_le_right))).trans ?_
        rw [BVSet.bvEq_symm b₂]; exact BVSet.bvEq_trans _ _ _
    · rw [top_inf_eq, BVSet.bvMem_checkZF_eq_biSup]
      refine iSup₂_le fun x₀ hx₀ ↦ ?_
      let i := (equivToTypeToZFSet κ.ord).symm ⟨x₀, hx₀⟩
      have hi_eq : toZFSetOfToType i = x₀ :=
        congrArg Subtype.val ((equivToTypeToZFSet κ.ord).apply_symm_apply ⟨x₀, hx₀⟩)
      have hcov : BVSet.bvEq x (BVSet.checkZF x₀) ≤
          (BVSet.bvEq x (BVSet.checkZF x₀) ⊓ BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S) ⊔
          (BVSet.bvEq x (BVSet.checkZF x₀) ⊓
            (BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S)ᶜ) := by
        rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      refine hcov.trans (sup_le ?_ ?_)
      · refine le_iSup_of_le (BVSet.checkZF y1)
          (le_inf (le_top.trans (BVSet.bvMem_checkZF_of_mem hy1_mem).ge) ?_)
        dsimp only [f]; rw [BVSet.bvMem_mk]
        refine le_iSup_of_le (Sum.inl i) ?_
        have h1 : BVSet.bvEq x (BVSet.checkZF x₀) ≤
            BVSet.bvEq (BVSet.bvOPair x (BVSet.checkZF y1))
              (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) := by
          rw [hi_eq]
          exact (le_inf le_rfl (le_top.trans (BVSet.bvEq_refl _).ge)).trans
            (BVSet.bvEq_bvOPair_of_le (B := RegularOpenAlgebra (P × Q)) _ _ _ _)
        exact le_inf inf_le_right (inf_le_left.trans h1)
      · refine le_iSup_of_le (BVSet.checkZF y0)
          (le_inf (le_top.trans (BVSet.bvMem_checkZF_of_mem hy0_mem).ge) ?_)
        dsimp only [f]; rw [BVSet.bvMem_mk]
        refine le_iSup_of_le (Sum.inr i) ?_
        have h1 : BVSet.bvEq x (BVSet.checkZF x₀) ≤
            BVSet.bvEq (BVSet.bvOPair x (BVSet.checkZF y0))
              (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y0)) := by
          rw [hi_eq]
          exact (le_inf le_rfl (le_top.trans (BVSet.bvEq_refl _).ge)).trans
            (BVSet.bvEq_bvOPair_of_le (B := RegularOpenAlgebra (P × Q)) _ _ _ _)
        exact le_inf inf_le_right (inf_le_left.trans h1)
  obtain ⟨q', hq', g, hg⟩ := eastonLemma_dense_ground_name Y f p₀ q₀ (le_top.trans hf_func.ge)
  let T : BVSet.{u, u} (RegularOpenAlgebra P) :=
    ⟨κ.ord.ToType, fun i ↦ BVSet.checkZF (toZFSetOfToType i),
      fun i ↦ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) g⟩
  refine ⟨q', hq', T, ?_, ?_⟩
  · rw [BVSet.bvMem_bvPowerset, eq_top_iff]
    refine le_iInf fun z ↦ le_himp_iff.mpr ?_
    rw [top_inf_eq]; dsimp only [T]; rw [BVSet.bvMem_mk]
    refine iSup_le fun i ↦ inf_le_right.trans ?_
    rw [BVSet.bvMem_checkZF_eq_biSup]
    exact le_iSup₂_of_le (toZFSetOfToType i) (toZFSetOfToType_mem i) le_rfl
  · have hS' : toRegularOpen (p₀, q') ≤
        BVSet.bvMem S (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)) :=
      (toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq'⟩)).trans hS
    have hf_mem1 : ∀ i : κ.ord.ToType,
        BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S ≤
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) f :=
      fun i ↦ by
        dsimp only [f]; rw [BVSet.bvMem_mk]
        refine le_iSup_of_le (Sum.inl i) ?_
        exact le_inf le_rfl (le_top.trans (BVSet.bvEq_refl _).ge)
    have hf_mem1_le : ∀ i : κ.ord.ToType,
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) f ≤
        BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S := fun i ↦ by
      dsimp only [f]; rw [BVSet.bvMem_mk]
      refine iSup_le fun s ↦ ?_
      rcases s with j | j
      · rcases eq_or_ne i j with rfl | hne
        · exact inf_le_left
        · have hbot := BVSet.bvEq_bvOPair_le
            (BVSet.checkZF (B := RegularOpenAlgebra (P × Q)) (toZFSetOfToType i))
            (BVSet.checkZF y1) (BVSet.checkZF (toZFSetOfToType j)) (BVSet.checkZF y1)
          refine (inf_le_right.trans (hbot.trans inf_le_left)).trans ?_
          rw [BVSet.bvEq_checkZF_of_ne (fun h ↦ hne (toZFSetOfToType_injective h))]
          exact bot_le
      · have hbot := BVSet.bvEq_bvOPair_le
          (BVSet.checkZF (B := RegularOpenAlgebra (P × Q)) (toZFSetOfToType i))
          (BVSet.checkZF y1) (BVSet.checkZF (toZFSetOfToType j)) (BVSet.checkZF y0)
        refine (inf_le_right.trans (hbot.trans inf_le_right)).trans ?_
        rw [BVSet.bvEq_checkZF_of_ne hy10_ne]
        exact bot_le
    rw [BVSet.bvEq_eq_iInf_himp]
    refine le_iInf fun z ↦ le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
    · have hz_mem : toRegularOpen (p₀, q') ⊓ BVSet.bvMem z S ≤
          (toRegularOpen (p₀, q') ⊓ BVSet.bvMem z S) ⊓
            BVSet.bvMem z (BVSet.checkZF κ.ord.toZFSet) := by
        refine le_inf le_rfl ?_
        have hpow : BVSet.bvMem S (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)) ⊓
            BVSet.bvMem z S ≤ BVSet.bvMem z (BVSet.checkZF κ.ord.toZFSet) := by
          rw [BVSet.bvMem_bvPowerset]
          exact (inf_le_inf_right _ (iInf_le _ z)).trans himp_inf_le
        exact (inf_le_inf_right _ hS').trans hpow
      refine hz_mem.trans ?_
      rw [BVSet.bvMem_checkZF_eq_biSup, inf_iSup_eq]
      refine iSup_le fun x₀ ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun hx₀ ↦ ?_
      let i := (equivToTypeToZFSet κ.ord).symm ⟨x₀, hx₀⟩
      have hi_eq : toZFSetOfToType i = x₀ :=
        congrArg Subtype.val ((equivToTypeToZFSet κ.ord).apply_symm_apply ⟨x₀, hx₀⟩)
      have hmem_S : (toRegularOpen (p₀, q') ⊓ BVSet.bvMem z S) ⊓ BVSet.bvEq z (BVSet.checkZF x₀) ≤
          BVSet.bvMem (BVSet.checkZF (toZFSetOfToType i)) S := by
        rw [hi_eq]
        exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
          (BVSet.bvMem_congr_left _ _ S)
      have hmem_g : (toRegularOpen (p₀, q') ⊓ BVSet.bvMem z S) ⊓ BVSet.bvEq z (BVSet.checkZF x₀) ≤
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1))
            (bvLiftFst g) := by
        refine (le_inf ((inf_le_left.trans inf_le_left).trans hg)
          (hmem_S.trans (hf_mem1 i))).trans ?_
        exact BVSet.bvMem_congr_right _ _ _
      have hmem_g' : (toRegularOpen (p₀, q') ⊓ BVSet.bvMem z S) ⊓
            BVSet.bvEq z (BVSet.checkZF x₀) ≤
          roLiftFst (Q := Q) (BVSet.bvMem (BVSet.bvOPair
            (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) g) := by
        rw [← bvMem_bvLiftFst, bvLiftFst_bvOPair, bvLiftFst_checkZF, bvLiftFst_checkZF]
        exact hmem_g
      dsimp only [T]
      rw [bvLiftFst_mk, BVSet.bvMem_mk]
      refine le_iSup_of_le i ?_
      rw [bvLiftFst_checkZF]
      exact le_inf hmem_g' (hi_eq ▸ inf_le_right)
    · have hmem_T : BVSet.bvMem z (bvLiftFst T) =
          ⨆ i : κ.ord.ToType,
            roLiftFst (Q := Q) (BVSet.bvMem (BVSet.bvOPair
              (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) g) ⊓
              BVSet.bvEq z (BVSet.checkZF (toZFSetOfToType i)) := by
        dsimp only [T]
        rw [bvLiftFst_mk, BVSet.bvMem_mk]
        refine iSup_congr fun i ↦ ?_
        rw [bvLiftFst_checkZF (P := P) (Q := Q)]
      rw [hmem_T, inf_iSup_eq]
      refine iSup_le fun i ↦ ?_
      have hmem_g : toRegularOpen (p₀, q') ⊓
            (roLiftFst (Q := Q) (BVSet.bvMem (BVSet.bvOPair
              (BVSet.checkZF (toZFSetOfToType i)) (BVSet.checkZF y1)) g) ⊓
              BVSet.bvEq z (BVSet.checkZF (toZFSetOfToType i))) ≤
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i))
            (BVSet.checkZF y1)) f := by
        rw [← bvMem_bvLiftFst, bvLiftFst_bvOPair, bvLiftFst_checkZF, bvLiftFst_checkZF]
        refine (le_inf ((inf_le_left.trans hg).trans (by rw [BVSet.bvEq_symm]))
          (inf_le_right.trans inf_le_left)).trans ?_
        exact BVSet.bvMem_congr_right _ _ _
      have hmem_S := hmem_g.trans (hf_mem1_le i)
      refine (le_inf (inf_le_right.trans inf_le_right) hmem_S).trans ?_
      rw [BVSet.bvEq_symm z]
      exact BVSet.bvMem_congr_left _ _ S

private lemma bvMem_liftNiceBV_powerset {P Q : Type u} [Preorder P] [Preorder Q]
    {θ κ : Cardinal.{u}} (n : κ.ord.ToType → {A : Set P // #A < θ}) :
    BVSet.bvMem (bvLiftFst (Q := Q) (niceBV n))
      (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)) = ⊤ := by
  rw [BVSet.bvMem_bvPowerset, eq_top_iff]
  refine le_iInf fun z ↦ le_himp_iff.mpr ?_
  rw [top_inf_eq]
  change BVSet.bvMem z (bvLiftFst (Q := Q) (niceBV n)) ≤ _
  dsimp only [niceBV]
  rw [bvLiftFst_mk, BVSet.bvMem_mk]
  exact iSup_le fun p ↦ inf_le_right.trans (by
    rw [bvLiftFst_checkZF (P := P) (Q := Q), BVSet.bvMem_checkZF_eq_biSup]
    exact le_iSup₂_of_le (toZFSetOfToType p.1) (toZFSetOfToType_mem p.1) le_rfl)

private lemma exists_niceBV_bvEq_of_mem_powerset {P : Type u} [Preorder P]
    {θ κ : Cardinal.{u}} [HasChainCondition P θ] (T : BVSet.{u, u} (RegularOpenAlgebra P))
    (hT : BVSet.bvMem T (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)) = ⊤) :
    ∃ n₀ : κ.ord.ToType → {A : Set P // #A < θ}, BVSet.bvEq T (niceBV n₀) = ⊤ := by
  have hAx : ∀ x : κ.ord.ToType, ∃ A : Set P, IsAntichain Compat A ∧
      (⨆ p ∈ A, toRegularOpen p) = BVSet.bvMem (BVSet.checkZF (toZFSetOfToType x)) T :=
    fun x ↦ exists_antichain_iSup_eq (BVSet.bvMem (BVSet.checkZF (toZFSetOfToType x)) T)
  choose A hAanti hAsup using hAx
  let n₀ : κ.ord.ToType → {A : Set P // #A < θ} :=
    fun x ↦ ⟨A x, HasChainCondition.card_lt (hAanti x)⟩
  refine ⟨n₀, ?_⟩
  have hT_eq := bvMem_powerset_le_bvEq_niceBV T n₀ hAsup
  rw [hT] at hT_eq
  exact top_le_iff.mp hT_eq

private lemma bvMem_powerset_le_iSup_liftNiceBV {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)]
    (y : BVSet.{u, u} (RegularOpenAlgebra (P × Q))) :
    BVSet.bvMem y (BVSet.bvPowerset (BVSet.checkZF κ.ord.toZFSet)) ≤
      ⨆ n : κ.ord.ToType → {A : Set P // #A < Order.succ κ},
        BVSet.bvEq y (bvLiftFst (Q := Q) (niceBV n)) := by
  rw [← disjoint_compl_right_iff, disjoint_iff]
  by_contra hne
  obtain ⟨⟨p₀, q₀⟩, hpq⟩ := exists_toRegularOpen_le hne
  obtain ⟨q', hq', T, hT_pow, hEq⟩ := eastonLemma_no_new_subsets y p₀ q₀ (hpq.trans inf_le_left)
  obtain ⟨n₀, hT_top⟩ := exists_niceBV_bvEq_of_mem_powerset (θ := Order.succ κ) T hT_pow
  have hy_nice : toRegularOpen (p₀, q') ≤ BVSet.bvEq y (bvLiftFst (Q := Q) (niceBV n₀)) := by
    have h1 : BVSet.bvEq (bvLiftFst (Q := Q) T) (bvLiftFst (niceBV n₀)) = ⊤ := by
      rw [bvEq_bvLiftFst, hT_top, roLiftFst_top]
    exact (le_inf hEq (le_top.trans h1.ge)).trans (BVSet.bvEq_trans _ _ _)
  have hbot : toRegularOpen (p₀, q') ≤ ⊥ := by
    have hle_pq : toRegularOpen (p₀, q') ≤ toRegularOpen (p₀, q₀) :=
      toRegularOpen.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq'⟩)
    have hcompl : toRegularOpen (p₀, q') ≤
        (⨆ n : κ.ord.ToType → {A : Set P // #A < Order.succ κ},
          BVSet.bvEq y (bvLiftFst (Q := Q) (niceBV n)))ᶜ :=
      hle_pq.trans (hpq.trans inf_le_right)
    exact (le_inf (hy_nice.trans (le_iSup (fun n : κ.ord.ToType →
      {A : Set P // #A < Order.succ κ} ↦ BVSet.bvEq y (bvLiftFst (Q := Q) (niceBV n))) n₀))
      hcompl).trans inf_compl_eq_bot.le
  exact toRegularOpen_ne_bot (p₀, q') (le_bot_iff.mp hbot)

/-- **Easton's Lemma (Continuum Upper Bound)**: if `P` is $\kappa^+$-cc, `Q` is
${\le}\kappa$-closed, and $(\max(\aleph_0, |P|^{<\kappa^+}))^\kappa \le \nu$, then
$2^{\check{\kappa}} \le \check{\nu}$ in $V^{(\mathrm{RO}(P \times Q))}$. -/
theorem eastonLemma_bvContinuumLe {P Q : Type u} [Preorder P] [Preorder Q]
    {κ ν : Cardinal.{u}}
    (hcard : (max ℵ₀ (#P ^< Order.succ κ)) ^ κ ≤ ν)
    [HasChainCondition P (Order.succ κ)] [IsClosedBelow Q (Order.succ κ)] :
    BVSet.bvContinuumLe (RegularOpenAlgebra (P × Q)) κ ν := by
  classical
  let θ := Order.succ κ
  let Nice := κ.ord.ToType → {A : Set P // #A < θ}
  have hnice_card : #Nice ≤ ν := by
    have hA : #{A : Set P // #A < θ} ≤ max ℵ₀ (#P ^< θ) := by
      rcases lt_or_ge #P ℵ₀ with hP | hP
      · refine ((Cardinal.mk_le_of_injective (Subtype.val_injective :
            Function.Injective (fun A : {A : Set P // #A < θ} ↦ A.1))).trans_eq
          (Cardinal.mk_set)).trans ?_
        exact le_max_of_le_left (Cardinal.power_lt_aleph0 Cardinal.natCast_lt_aleph0 hP).le
      · have heq : #{A : Set P // #A < θ} = #{A : Set P | #A < θ} := rfl
        rw [heq]
        exact (Cardinal.mk_setOf_card_lt_le hP θ).trans (le_max_right _ _)
    calc #Nice = #{A : Set P // #A < θ} ^ #κ.ord.ToType := by
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #{A : Set P // #A < θ} ^ κ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
      _ ≤ (max ℵ₀ (#P ^< θ)) ^ κ := Cardinal.power_le_power_right hA
      _ ≤ ν := hcard
  have hne_Nice : Nonempty Nice :=
    ⟨fun _ ↦ ⟨∅, HasChainCondition.card_lt (Set.pairwise_empty _)⟩⟩
  have hle_mk : #Nice ≤ #ν.ord.ToType := by
    simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hnice_card
  obtain ⟨emb⟩ := (Cardinal.le_def Nice ν.ord.ToType).mp hle_mk
  let φ : ν.ord.ToType → Nice := Function.invFun emb
  have hφ : Function.Surjective φ := Function.invFun_surjective emb.injective
  let val : ν.ord.ToType → BVSet.{u, u} (RegularOpenAlgebra (P × Q)) :=
    fun i ↦ bvLiftFst (niceBV (φ i))
  let s : BVSet.{u, u} (RegularOpenAlgebra (P × Q)) :=
    ⟨ν.ord.ToType, fun i ↦ BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType i)) (val i), fun _ ↦ ⊤⟩
  refine ⟨s, eq_top_iff.mpr ?_⟩
  rw [BVSet.bvIsSurj_def, le_inf_iff]
  refine ⟨le_top.trans (bvIsFunc_checkZF_graph ν _ val
    (fun i ↦ bvMem_liftNiceBV_powerset (φ i))).ge, le_iInf fun y ↦ le_himp_iff.mpr ?_⟩
  rw [top_inf_eq]
  refine (bvMem_powerset_le_iSup_liftNiceBV y).trans (iSup_le fun n₀ ↦ ?_)
  obtain ⟨i₀, hi₀⟩ := hφ n₀
  exact (bvMem_graph_of_eq val i₀ (congrArg (fun x ↦ bvLiftFst (niceBV x)) hi₀)).trans
    (le_iSup (fun x ↦ BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓
      BVSet.bvMem (BVSet.bvOPair x y) s) _)

end EastonLemma

end Forcing

