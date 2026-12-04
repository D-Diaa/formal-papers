module

public import PaperLib.SetTheory.Forcing.BooleanCardinalSemantics
public import PaperLib.SetTheory.Forcing.ChainCondition
public import PaperLib.SetTheory.Forcing.Closure

import PaperLib.SetTheory.Forcing.ProductCCC

/-!
# Chain-Condition and Closure Preservation in Boolean-Valued Models

We establish the $\kappa$-chain-condition approximation lemma, cardinal and cofinality
preservation above $\kappa$ for $\kappa$-cc forcing (and for all cardinals and cofinalities under
ccc), bounded-sequence ground realization and cardinal/cofinality preservation up to $\kappa$ under
${<}\kappa$-closure, and the Boolean-valued Cantor–Schröder–Bernstein theorem under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Forcing.exists_ground_cover_of_hasChainCondition`, `Forcing.bvIsRegular_of_hasChainCondition`,
  `Forcing.bvCofEq_of_hasChainCondition`, `Forcing.bvIsCardinal_of_hasChainCondition`,
  `Forcing.bvIsRegular_of_hasCCC`, `Forcing.bvCofEq_of_hasCCC`, `Forcing.bvIsCardinal_of_hasCCC`:
  $\kappa$-cc approximation lemma and cardinal/cofinality preservation.
- `Forcing.isDense_exists_checkZF_eq_of_isClosedBelow`, `Forcing.bvIsRegular_of_isClosedBelow`,
  `Forcing.bvCofEq_of_isClosedBelow`, `Forcing.bvIsCardinal_of_isClosedBelow`: bounded-sequence
  ground realization and cardinal/cofinality preservation under ${<}\kappa$-closure.
- `Forcing.bvContinuumEq_of_bvContinuumGe_of_bvContinuumLe`: Boolean-valued
  Cantor–Schröder–Bernstein theorem for continuum bounds.
-/

public section

universe u

namespace Forcing

open scoped Cardinal Ordinal

/-! ### Private ordinal-cardinality and Boolean lattice helpers -/

section Helpers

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

private lemma bvOrdLe_checkZF_eq_bot_of_gt {B : Type u} [CompleteBooleanAlgebra B]
    {α β : Ordinal.{u}} (h : β < α) :
    BVSet.bvOrdLe (BVSet.checkZF (B := B) α.toZFSet) (BVSet.checkZF β.toZFSet) = ⊥ := by
  rw [BVSet.bvOrdLe_apply, BVSet.bvMem_checkZF_of_not_mem, BVSet.bvEq_checkZF_of_ne, bot_sup_eq]
  · intro heq
    exact h.ne (Ordinal.toZFSet_injective heq).symm
  · rw [Ordinal.toZFSet_mem_toZFSet_iff]
    exact h.not_gt

private lemma bvEq_inf_bvOrdLe_checkZF_le_bot {B : Type u} [CompleteBooleanAlgebra B]
    {ζ : BVSet.{u, u} B} {α β : Ordinal.{u}} (h : β < α) :
    BVSet.bvEq ζ (BVSet.checkZF β.toZFSet) ⊓
      BVSet.bvOrdLe (BVSet.checkZF α.toZFSet) ζ ≤ ⊥ := by
  rw [← bvOrdLe_checkZF_eq_bot_of_gt (B := B) h, BVSet.bvOrdLe_apply, BVSet.bvOrdLe_apply,
    inf_sup_left]
  refine sup_le ((BVSet.bvMem_congr_right _ _ _).trans le_sup_left) ?_
  refine ((inf_le_inf_left _ le_rfl).trans ?_).trans le_sup_right
  rw [inf_comm]
  exact BVSet.bvEq_trans _ _ _

private lemma bvIsFunc_strict_cofinal_bot {P : Type u} [Preorder P] {lam : Cardinal.{u}}
    (hlam_reg : lam.IsRegular) {γ : Ordinal.{u}}
    (f : BVSet.{u, u} (RegularOpenAlgebra P)) (b : RegularOpenAlgebra P)
    (hb_cof : b ≤ BVSet.bvIsCofinal f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF lam.ord.toZFSet))
    (H : Set lam.ord.ToType) (hH : #H < lam)
    (hcover : ∀ {p : P} {x₀ : ZFSet.{u}} {a : lam.ord.ToType},
      x₀ ∈ γ.toZFSet →
      toRegularOpen p ≤ b ⊓
        BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (toZFSetOfToType a))) f →
      a ∈ H) :
    b = ⊥ := by
  by_contra hne
  let β_ord : H → Ordinal.{u} := fun y ↦
    Ordinal.typein ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) y.1
  have hβ_lt : ∀ y : H, β_ord y < lam.ord := fun y ↦ by
    have hlt := Ordinal.typein_lt_type ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) y.1
    rwa [Ordinal.type_toType] at hlt
  let ξ₀ : Ordinal.{u} := ⨆ y : H, Order.succ (β_ord y)
  have hξ₀ : ξ₀ < lam.ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun y ↦
      (Cardinal.isSuccLimit_ord hlam_reg.aleph0_le).succ_lt (hβ_lt y)
    rw [hlam_reg.cof_ord]
    exact hH
  have hcof_ξ₀ : b ≤ ⨆ η : BVSet.{u, u} (RegularOpenAlgebra P),
      BVSet.bvMem η (BVSet.checkZF γ.toZFSet) ⊓
        ⨆ ζ : BVSet.{u, u} (RegularOpenAlgebra P),
          BVSet.bvMem ζ (BVSet.checkZF lam.ord.toZFSet) ⊓
            (BVSet.bvMem (BVSet.bvOPair η ζ) f ⊓
              BVSet.bvOrdLe (BVSet.checkZF ξ₀.toZFSet) ζ) := by
    refine (hb_cof.trans inf_le_right).trans ((iInf_le _ (BVSet.checkZF ξ₀.toZFSet)).trans ?_)
    rw [BVSet.bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ₀), top_himp]
  have hne1 : b ⊓ ⨆ η : BVSet.{u, u} (RegularOpenAlgebra P),
      BVSet.bvMem η (BVSet.checkZF γ.toZFSet) ⊓
        ⨆ ζ : BVSet.{u, u} (RegularOpenAlgebra P),
          BVSet.bvMem ζ (BVSet.checkZF lam.ord.toZFSet) ⊓
            (BVSet.bvMem (BVSet.bvOPair η ζ) f ⊓
              BVSet.bvOrdLe (BVSet.checkZF ξ₀.toZFSet) ζ) ≠ ⊥ := by
    rwa [inf_eq_left.mpr hcof_ξ₀]
  rw [inf_iSup_eq] at hne1
  obtain ⟨η, hη⟩ := exists_ne_bot_of_iSup_ne_bot hne1
  rw [BVSet.bvMem_checkZF_eq_biSup, iSup_inf_eq, inf_iSup_eq] at hη
  obtain ⟨x₀, hx₀_ne⟩ := exists_ne_bot_of_iSup_ne_bot hη
  rw [iSup_inf_eq, inf_iSup_eq] at hx₀_ne
  obtain ⟨hx₀, hx₀'⟩ := exists_ne_bot_of_iSup_ne_bot hx₀_ne
  rw [← inf_assoc, inf_iSup_eq] at hx₀'
  obtain ⟨ζ, hζ⟩ := exists_ne_bot_of_iSup_ne_bot hx₀'
  rw [BVSet.bvMem_checkZF_eq_biSup] at hζ
  simp only [inf_iSup_eq, iSup_inf_eq] at hζ
  obtain ⟨y₀, hy₀_ne⟩ := exists_ne_bot_of_iSup_ne_bot hζ
  obtain ⟨hy₀, hy₀'⟩ := exists_ne_bot_of_iSup_ne_bot hy₀_ne
  obtain ⟨p, hp⟩ := exists_toRegularOpen_le hy₀'
  have hp_b : toRegularOpen p ≤ b :=
    hp.trans (inf_le_left.trans inf_le_left)
  have hp_η : toRegularOpen p ≤ BVSet.bvEq η (BVSet.checkZF x₀) :=
    hp.trans (inf_le_left.trans inf_le_right)
  have hp_ζ : toRegularOpen p ≤ BVSet.bvEq ζ (BVSet.checkZF y₀) :=
    hp.trans (inf_le_right.trans inf_le_left)
  have hp_f : toRegularOpen p ≤ BVSet.bvMem (BVSet.bvOPair η ζ) f :=
    hp.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hp_ord : toRegularOpen p ≤ BVSet.bvOrdLe (BVSet.checkZF ξ₀.toZFSet) ζ :=
    hp.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  have hp_mem : toRegularOpen p ≤
      BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f :=
    (le_inf (le_inf hp_η hp_ζ) hp_f).trans BVSet.bvMem_bvOPair_congr
  let a : lam.ord.ToType := (equivToTypeToZFSet lam.ord).symm ⟨y₀, hy₀⟩
  have ha_eq : toZFSetOfToType a = y₀ :=
    congrArg Subtype.val ((equivToTypeToZFSet lam.ord).apply_symm_apply ⟨y₀, hy₀⟩)
  have haH : a ∈ H := hcover hx₀ (ha_eq.symm ▸ le_inf hp_b hp_mem)
  have hlt_ord : β_ord ⟨a, haH⟩ < ξ₀ :=
    (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun y ↦ Order.succ (β_ord y)) ⟨a, haH⟩)
  have hbot : toRegularOpen p ≤ ⊥ := by
    refine (le_inf hp_ζ hp_ord).trans ?_
    rw [← ha_eq]
    exact bvEq_inf_bvOrdLe_checkZF_le_bot hlt_ord
  exact toRegularOpen_ne_bot p (le_bot_iff.mp hbot)

end Helpers

/-! ### $\kappa$-cc approximation and preservation of cardinals and cofinalities -/

section ChainConditionPreservation

/-- **Bounded-Range Cofinality Exclusion**: if $\lambda$ is regular and every ground value
forced into $\check{\lambda}$ below `b` by `f` lies in a ground set $H$ of cardinality $< \lambda$,
then `b = ⊥`. -/
theorem bvIsCofinal_eq_bot_of_ground_cover {P : Type u} [Preorder P] {lam : Cardinal.{u}}
    (hlam_reg : lam.IsRegular) {γ : Ordinal.{u}}
    (f : BVSet.{u, u} (RegularOpenAlgebra P)) (b : RegularOpenAlgebra P)
    (hb_cof : b ≤ BVSet.bvIsCofinal f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF lam.ord.toZFSet))
    (H : Set ZFSet.{u}) (hH : #H < Cardinal.lift.{u + 1, u} lam)
    (hcover : ∀ {p : P} {x₀ y₀ : ZFSet.{u}},
      x₀ ∈ γ.toZFSet → y₀ ∈ lam.ord.toZFSet →
      toRegularOpen p ≤ b ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f →
      y₀ ∈ H) :
    b = ⊥ := by
  let H' : Set lam.ord.ToType := {a : lam.ord.ToType | toZFSetOfToType a ∈ H}
  have hH'_lt : #H' < lam := by
    refine Cardinal.lift_lt.{u, u + 1}.mp ?_
    refine (Cardinal.lift_mk_le'.mpr ⟨⟨fun a ↦ ⟨toZFSetOfToType a.1, a.2⟩, fun a₁ a₂ h ↦
      Subtype.ext (toZFSetOfToType_injective (congrArg Subtype.val h))⟩⟩).trans_lt ?_
    rw [Cardinal.lift_id'.{u, u + 1}]
    exact hH
  exact bvIsFunc_strict_cofinal_bot hlam_reg f b hb_cof H' hH'_lt fun hx₀ hp ↦
    hcover hx₀ (toZFSetOfToType_mem _) hp

/-- **$\kappa$-cc Approximation Lemma**: if `P` satisfies the $\kappa$-chain condition and `f` is a
Boolean-valued function $\check{X} \to \check{Y}$ with truth value $\top$, then there exists a
ground function $H \colon X \to \mathcal{P}(Y)$ such that $|H(x)| < \kappa$ for every $x \in X$
and $\llbracket \forall x, y, s,\, (\langle x, y \rangle \in f \land \langle x, s \rangle \in
\check{H})
\to y \in s \rrbracket = \top$. -/
theorem exists_ground_cover_of_hasChainCondition {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] (X Y : ZFSet.{u})
    (f : BVSet.{u, u} (RegularOpenAlgebra P))
    (hf : BVSet.bvIsFunc f (BVSet.checkZF X) (BVSet.checkZF Y) = ⊤) :
    ∃ H : ZFSet.{u}, ZFSet.IsFunc X Y.powerset H ∧
      (∀ x ∈ X, ∀ s : ZFSet.{u}, ZFSet.pair x s ∈ H →
        #{y : ZFSet.{u} | y ∈ s} < Cardinal.lift.{u + 1, u} κ) ∧
      BVSet.bvVal BVSet.funcCoveredByFormula Empty.elim ![f, BVSet.checkZF H] = ⊤ := by
  classical
  let cov : ZFSet.{u} → ZFSet.{u} := fun x ↦
    Y.sep fun y ↦ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x) (BVSet.checkZF y)) f ≠ ⊥
  let H : ZFSet.{u} :=
    (X.prod Y.powerset).sep fun z ↦ ∃ x ∈ X, z = ZFSet.pair x (cov x)
  have hHfunc : ZFSet.IsFunc X Y.powerset H := by
    refine ⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩
    refine ⟨cov x, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hx, ZFSet.mem_powerset.mpr ZFSet.sep_subset⟩, x, hx, rfl⟩, fun w hw ↦ ?_⟩
    obtain ⟨_, x', _, hpair⟩ := ZFSet.mem_sep.mp hw
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hpair
    subst h1
    exact h2
  refine ⟨H, hHfunc, fun x hx s hs ↦ ?_, ?_⟩
  · have hs_eq : s = cov x := by
      obtain ⟨_, _, huniq⟩ := hHfunc.2 x hx
      exact (huniq s hs).trans (huniq (cov x) (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hx, ZFSet.mem_powerset.mpr ZFSet.sep_subset⟩, x, hx, rfl⟩)).symm
    subst hs_eq
    let R : P → PUnit.{u + 1} → ZFSet.{u} → Prop := fun p _ y ↦
      y ∈ Y ∧ toRegularOpen p ≤ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x) (BVSet.checkZF y)) f
    have hR : ∀ ⦃p q : P⦄ ⦃z : PUnit.{u + 1}⦄ ⦃y₁ y₂ : ZFSet.{u}⦄,
        R p z y₁ → R q z y₂ → y₁ ≠ y₂ → ¬ Compat p q := by
      intro p q _ y₁ y₂ ⟨hy₁, hp⟩ ⟨hy₂, hq⟩ hne ⟨r, hrp, hrq⟩
      have hle : toRegularOpen r ≤
          (⊤ : RegularOpenAlgebra P) ⊓
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x) (BVSet.checkZF y₁)) f ⊓
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x) (BVSet.checkZF y₂)) f := by
        rw [top_inf_eq]
        exact le_inf ((toRegularOpen.monotone hrp).trans hp) ((toRegularOpen.monotone hrq).trans hq)
      rw [BVSet.inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hf.ge hx hy₁ hy₂ hne] at hle
      exact toRegularOpen_ne_bot r (le_bot_iff.mp hle)
    have hsub : {y : ZFSet.{u} | y ∈ cov x} ⊆ candidateValues R PUnit.unit := by
      intro y hy
      obtain ⟨hyY, hyne⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨p, hp⟩ := exists_toRegularOpen_le hyne
      exact ⟨p, hyY, hp⟩
    have hlt := lift_card_candidateValues_lt (P := P) (κ := κ) (X := PUnit.{u + 1})
      (Y := ZFSet.{u}) hR PUnit.unit
    calc #{y : ZFSet.{u} | y ∈ cov x}
        ≤ #(candidateValues R PUnit.unit) := Cardinal.mk_le_mk_of_subset hsub
      _ = Cardinal.lift.{u, u + 1} #(candidateValues R PUnit.unit) :=
        (Cardinal.lift_id'.{u, u + 1} _).symm
      _ < Cardinal.lift.{u + 1, u} κ := hlt
  · rw [BVSet.bvVal_funcCoveredByFormula, eq_top_iff]
    refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun s ↦ le_himp_iff.mpr ?_
    rw [top_inf_eq, inf_comm, BVSet.bvMem_checkZF_eq_biSup, iSup_inf_eq]
    refine iSup_le fun w ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun hw ↦ ?_
    obtain ⟨_, x₀, hx₀, rfl⟩ := ZFSet.mem_sep.mp hw
    have hpair_le : BVSet.bvEq (BVSet.bvOPair x s)
          (BVSet.checkZF (B := RegularOpenAlgebra P) (ZFSet.pair x₀ (cov x₀))) ≤
        BVSet.bvEq x (BVSet.checkZF x₀) ⊓ BVSet.bvEq s (BVSet.checkZF (cov x₀)) := by
      have ht := BVSet.bvEq_trans (BVSet.bvOPair x s)
        (BVSet.checkZF (B := RegularOpenAlgebra P) (ZFSet.pair x₀ (cov x₀)))
        (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (cov x₀)))
      rw [BVSet.bvEq_checkZF_pair, inf_top_eq] at ht
      exact ht.trans (BVSet.bvEq_bvOPair_le _ _ _ _)
    have hstep : BVSet.bvEq (BVSet.bvOPair x s) (BVSet.checkZF (ZFSet.pair x₀ (cov x₀))) ⊓
          BVSet.bvMem (BVSet.bvOPair x y) f ≤
        BVSet.bvEq s (BVSet.checkZF (cov x₀)) ⊓
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f := by
      refine le_inf (inf_le_left.trans (hpair_le.trans inf_le_right)) ?_
      have hc := BVSet.bvMem_bvOPair_congr (f := f) (x₁ := x) (x₂ := BVSet.checkZF x₀)
        (y₁ := y) (y₂ := y)
      rw [BVSet.bvEq_refl, inf_top_eq] at hc
      exact (le_inf (inf_le_left.trans (hpair_le.trans inf_le_left)) inf_le_right).trans hc
    have hstep' : BVSet.bvEq (BVSet.bvOPair x s) (BVSet.checkZF (ZFSet.pair x₀ (cov x₀))) ⊓
          BVSet.bvMem (BVSet.bvOPair x y) f ≤
        BVSet.bvEq s (BVSet.checkZF (cov x₀)) ⊓
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f ⊓
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f := by
      simpa only [inf_assoc, inf_idem] using hstep
    refine hstep'.trans ?_
    have hmem_f : BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f ≤
        ⨆ (x₁ : ZFSet.{u}) (_ : x₁ ∈ X), ⨆ (y₁ : ZFSet.{u}) (_ : y₁ ∈ Y),
          BVSet.bvEq (BVSet.bvOPair (BVSet.checkZF x₀) y)
            (BVSet.bvOPair (BVSet.checkZF x₁) (BVSet.checkZF y₁)) := by
      have h := BVSet.inf_bvMem_le_biSup_bvEq_bvOPair_of_le_bvIsFunc hf.ge
        (BVSet.bvOPair (BVSet.checkZF x₀) y)
      rwa [top_inf_eq] at h
    refine (inf_le_inf_left _ hmem_f).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun x₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun hx₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun y₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun hy₁ ↦ ?_
    have hop := BVSet.bvEq_bvOPair_le (BVSet.checkZF (B := RegularOpenAlgebra P) x₀) y
      (BVSet.checkZF x₁) (BVSet.checkZF y₁)
    rcases eq_or_ne x₀ x₁ with rfl | hx01
    · have hy_mem : BVSet.bvEq (BVSet.bvOPair (BVSet.checkZF x₀) y)
            (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₁)) ≤
          BVSet.bvEq y (BVSet.checkZF y₁) := hop.trans inf_le_right
      by_cases hbot : BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₁)) f = ⊥
      · have hc := BVSet.bvMem_bvOPair_congr (f := f) (x₁ := BVSet.checkZF x₀)
          (x₂ := BVSet.checkZF x₀) (y₁ := y) (y₂ := BVSet.checkZF y₁)
        rw [BVSet.bvEq_refl, top_inf_eq] at hc
        calc
          BVSet.bvEq s (BVSet.checkZF (cov x₀)) ⊓
              BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f ⊓
              BVSet.bvEq (BVSet.bvOPair (BVSet.checkZF x₀) y)
                (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₁))
              ≤ BVSet.bvEq y (BVSet.checkZF y₁) ⊓
                  BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f :=
                le_inf (inf_le_right.trans hy_mem) (inf_le_left.trans inf_le_right)
          _ ≤ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₁)) f := hc
          _ = ⊥ := hbot
          _ ≤ BVSet.bvMem y s := bot_le
      · have hy1_cov : y₁ ∈ cov x₀ := ZFSet.mem_sep.mpr ⟨hy₁, hbot⟩
        have hys : BVSet.bvEq y (BVSet.checkZF (B := RegularOpenAlgebra P) y₁) ≤
            BVSet.bvMem y (BVSet.checkZF (cov x₀)) := by
          rw [BVSet.bvMem_checkZF_eq_biSup]
          exact le_iSup₂_of_le y₁ hy1_cov le_rfl
        have h1 : BVSet.bvEq s (BVSet.checkZF (cov x₀)) ⊓
              BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) y) f ⊓
              BVSet.bvEq (BVSet.bvOPair (BVSet.checkZF x₀) y)
                (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₁)) ≤
            BVSet.bvEq s (BVSet.checkZF (cov x₀)) ⊓
              BVSet.bvMem y (BVSet.checkZF (cov x₀)) :=
          le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (hy_mem.trans hys))
        refine h1.trans ?_
        rw [BVSet.bvEq_symm s (BVSet.checkZF (cov x₀))]
        exact BVSet.bvMem_congr_right y (BVSet.checkZF (cov x₀)) s
    · refine ((inf_le_right.trans hop).trans inf_le_left).trans ?_
      rw [BVSet.bvEq_checkZF_of_ne hx01]
      exact bot_le

/-- Every regular cardinal $\lambda \ge \kappa$ remains regular in $V^{(\mathrm{RO}(P))}$ whenever
`P` satisfies the $\kappa$-chain condition. -/
theorem bvIsRegular_of_hasChainCondition {P : Type u} [Preorder P] {κ lam : Cardinal.{u}}
    [HasChainCondition P κ] (hκ : κ ≤ lam) (hlam : lam.IsRegular) :
    BVSet.bvIsRegular (RegularOpenAlgebra P) lam := by
  have : HasChainCondition P lam := HasChainCondition.mono ‹HasChainCondition P κ› hκ
  refine ⟨hlam.aleph0_le, fun γ hγ f ↦ ?_⟩
  set b := BVSet.bvIsCofinal f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF lam.ord.toZFSet)
  let R : P → γ.ToType → lam.ord.ToType → Prop :=
    fun p x a ↦ toRegularOpen p ≤
      b ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x))
        (BVSet.checkZF (toZFSetOfToType a))) f
  have hR : ∀ ⦃p q : P⦄ ⦃x : γ.ToType⦄ ⦃a₁ a₂ : lam.ord.ToType⦄,
      R p x a₁ → R q x a₂ → a₁ ≠ a₂ → ¬ Compat p q := by
    intro p q x a₁ a₂ hp hq hne ⟨r, hrp, hrq⟩
    have hle : toRegularOpen r ≤
        b ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x))
            (BVSet.checkZF (toZFSetOfToType a₁))) f ⊓
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x))
            (BVSet.checkZF (toZFSetOfToType a₂))) f := by
      have h1 := (toRegularOpen.monotone hrp).trans hp
      have h2 := (toRegularOpen.monotone hrq).trans hq
      exact le_inf (le_inf (h1.trans inf_le_left) (h1.trans inf_le_right)) (h2.trans inf_le_right)
    have hbot := BVSet.inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc (b := b) inf_le_left
      (toZFSetOfToType_mem x) (toZFSetOfToType_mem a₁) (toZFSetOfToType_mem a₂)
      (fun heq ↦ hne (toZFSetOfToType_injective heq))
    rw [hbot] at hle
    exact toRegularOpen_ne_bot r (le_bot_iff.mp hle)
  have hX : #γ.ToType < lam := by
    rw [Cardinal.mk_toType]
    exact Cardinal.lt_ord.mp hγ
  have hS : #(possibleRange R) < lam :=
    card_possibleRange_lt_of_hasChainCondition hlam hX hR
  refine bvIsFunc_strict_cofinal_bot hlam f b le_rfl (possibleRange R) hS ?_
  intro p x₀ a hx₀ hp
  let x : γ.ToType := (equivToTypeToZFSet γ).symm ⟨x₀, hx₀⟩
  have hx_eq : toZFSetOfToType x = x₀ :=
    congrArg Subtype.val ((equivToTypeToZFSet γ).apply_symm_apply ⟨x₀, hx₀⟩)
  refine mem_possibleRange_iff.mpr ⟨p, x, ?_⟩
  dsimp only [R]
  rw [hx_eq]
  exact hp

/-- Every ordinal with cofinality $\ge \kappa$ preserves its cofinality in $V^{(\mathrm{RO}(P))}$
whenever `P` satisfies the $\kappa$-chain condition. -/
theorem bvCofEq_of_hasChainCondition {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] {α : Ordinal.{u}} (hα : κ ≤ α.cof) :
    BVSet.bvCofEq (RegularOpenAlgebra P) α α.cof :=
  BVSet.bvCofEq_of_bvIsRegular_cof fun hreg ↦ bvIsRegular_of_hasChainCondition hα hreg

/-- Every cardinal $\mu \ge \kappa$ remains a cardinal in $V^{(\mathrm{RO}(P))}$ whenever `P`
satisfies the $\kappa$-chain condition for a regular cardinal $\kappa$. -/
theorem bvIsCardinal_of_hasChainCondition {P : Type u} [Preorder P] {κ μ : Cardinal.{u}}
    [HasChainCondition P κ] (hκ : κ.IsRegular) (hκμ : κ ≤ μ) :
    BVSet.bvIsCardinal (RegularOpenAlgebra P) μ := by
  refine BVSet.bvIsCardinal_of_forall_lt_regular fun θ hθ ↦ ?_
  rcases lt_or_ge θ κ with hlt | hge
  · exact ⟨κ, hlt, hκμ, bvIsRegular_of_hasChainCondition le_rfl hκ⟩
  · exact ⟨Order.succ θ, Order.lt_succ θ, Order.succ_le_of_lt hθ,
      bvIsRegular_of_hasChainCondition (hge.trans (Order.le_succ θ))
        (Cardinal.isRegular_succ (hκ.aleph0_le.trans hge))⟩

/-- Every regular cardinal remains regular in $V^{(\mathrm{RO}(P))}$ when `P` satisfies ccc. -/
theorem bvIsRegular_of_hasCCC {P : Type u} [Preorder P] [HasCCC P] {lam : Cardinal.{u}}
    (hlam : lam.IsRegular) : BVSet.bvIsRegular (RegularOpenAlgebra P) lam := by
  rcases eq_or_lt_of_le hlam.aleph0_le with rfl | hgt
  · exact BVSet.bvIsRegular_aleph0
  · exact bvIsRegular_of_hasChainCondition
      (Cardinal.succ_aleph0 ▸ Order.succ_le_of_lt hgt) hlam

/-- Every ordinal preserves its cofinality in $V^{(\mathrm{RO}(P))}$ when `P` satisfies ccc. -/
theorem bvCofEq_of_hasCCC {P : Type u} [Preorder P] [HasCCC P] (α : Ordinal.{u}) :
    BVSet.bvCofEq (RegularOpenAlgebra P) α α.cof :=
  BVSet.bvCofEq_of_bvIsRegular_cof fun hreg ↦ bvIsRegular_of_hasCCC hreg

/-- Every cardinal remains a cardinal in $V^{(\mathrm{RO}(P))}$ when `P` satisfies ccc. -/
theorem bvIsCardinal_of_hasCCC {P : Type u} [Preorder P] [HasCCC P] (μ : Cardinal.{u}) :
    BVSet.bvIsCardinal (RegularOpenAlgebra P) μ := by
  rcases lt_or_ge μ ℵ₀ with hlt | hge
  · exact BVSet.bvIsCardinal_of_lt_aleph0 hlt
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact BVSet.bvIsCardinal_of_bvIsRegular BVSet.bvIsRegular_aleph0
    · exact bvIsCardinal_of_hasChainCondition Cardinal.isRegular_aleph_one
        (Cardinal.succ_aleph0 ▸ Order.succ_le_of_lt hgt)

end ChainConditionPreservation

/-! ### Bounded sequences and cardinal/cofinality preservation under `< κ`-closure -/

section ClosurePreservation

private lemma bvEq_checkZF_groundFunc_of_mem_bvOPair {P : Type u} [Preorder P]
    {γ : Ordinal.{u}} {Y : ZFSet.{u}} {f : BVSet.{u, u} (RegularOpenAlgebra P)}
    {q : P} (hf : toRegularOpen q ≤ BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y))
    {g₀ : γ.ToType → {y : ZFSet.{u} // y ∈ Y}}
    (hg₀ : ∀ x : γ.ToType, toRegularOpen q ≤
      BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x)) (BVSet.checkZF (g₀ x).1)) f)
    {g : ZFSet.{u}}
    (hg_mem : ∀ x : γ.ToType, ZFSet.pair (toZFSetOfToType x) (g₀ x).1 ∈ g)
    (hg_in : ∀ w ∈ g, ∃ x : γ.ToType, w = ZFSet.pair (toZFSetOfToType x) (g₀ x).1) :
    toRegularOpen q ≤ BVSet.bvEq f (BVSet.checkZF g) := by
  rw [BVSet.bvEq_eq_iInf_himp]
  refine le_iInf fun z ↦ le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · have hmem_f := BVSet.inf_bvMem_le_biSup_bvEq_bvOPair_of_le_bvIsFunc hf z
    have hmem_dup : toRegularOpen q ⊓ BVSet.bvMem z f ≤
        (toRegularOpen q ⊓ BVSet.bvMem z f) ⊓
          ⨆ (x₀ : ZFSet.{u}) (_ : x₀ ∈ γ.toZFSet), ⨆ (y₀ : ZFSet.{u}) (_ : y₀ ∈ Y),
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) :=
      le_inf le_rfl hmem_f
    refine hmem_dup.trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun x₀ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun hx₀ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun y₀ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun hy₀ ↦ ?_
    let x := (equivToTypeToZFSet γ).symm ⟨x₀, hx₀⟩
    have hx_eq : toZFSetOfToType x = x₀ :=
      congrArg Subtype.val ((equivToTypeToZFSet γ).apply_symm_apply ⟨x₀, hx₀⟩)
    rcases eq_or_ne y₀ (g₀ x).1 with rfl | hne
    · have hpair_mem : ZFSet.pair x₀ (g₀ x).1 ∈ g := hx_eq ▸ hg_mem x
      have hle : BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (g₀ x).1)) ≤
          BVSet.bvEq z (BVSet.checkZF (ZFSet.pair x₀ (g₀ x).1)) := by
        have ht := BVSet.bvEq_trans z
          (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (g₀ x).1))
          (BVSet.checkZF (B := RegularOpenAlgebra P) (ZFSet.pair x₀ (g₀ x).1))
        rw [BVSet.bvEq_symm (BVSet.bvOPair _ _), BVSet.bvEq_checkZF_pair, inf_top_eq] at ht
        exact ht
      refine inf_le_right.trans (hle.trans ?_)
      rw [BVSet.bvMem_checkZF_eq_biSup]
      exact le_iSup₂_of_le (ZFSet.pair x₀ (g₀ x).1) hpair_mem le_rfl
    · have hc2 := BVSet.bvMem_congr_left z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f
      have hmem1 : toRegularOpen q ⊓ BVSet.bvMem z f ⊓
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) ≤
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f :=
        (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hc2
      have hmem2 : toRegularOpen q ⊓ BVSet.bvMem z f ⊓
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) ≤
          toRegularOpen q := inf_le_left.trans inf_le_left
      have hbot := BVSet.inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hf hx₀ hy₀ (g₀ x).2 hne
      have hle_bot : toRegularOpen q ⊓ BVSet.bvMem z f ⊓
            BVSet.bvEq z (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) ≤
          toRegularOpen q ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF y₀)) f ⊓
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (g₀ x).1)) f :=
        le_inf (le_inf hmem2 hmem1) (hmem2.trans (hx_eq ▸ hg₀ x))
      rw [hbot] at hle_bot
      exact hle_bot.trans bot_le
  · refine BVSet.biSup_bvEq_inf_le fun w hw ↦ ?_
    obtain ⟨x, rfl⟩ := hg_in w hw
    have hle : BVSet.bvEq z
          (BVSet.checkZF (B := RegularOpenAlgebra P) (ZFSet.pair (toZFSetOfToType x) (g₀ x).1)) ≤
        BVSet.bvEq z
          (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x)) (BVSet.checkZF (g₀ x).1)) := by
      have ht := BVSet.bvEq_trans z
        (BVSet.checkZF (B := RegularOpenAlgebra P) (ZFSet.pair (toZFSetOfToType x) (g₀ x).1))
        (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x)) (BVSet.checkZF (g₀ x).1))
      rwa [BVSet.bvEq_checkZF_pair, inf_top_eq] at ht
    refine (inf_le_inf (hg₀ x) hle).trans ?_
    rw [inf_comm, BVSet.bvEq_symm z _]
    exact BVSet.bvMem_congr_left _ _ f

private lemma exists_le_checkZF_eq_of_isClosedBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [IsClosedBelow P κ] {γ : Ordinal.{u}} (hγ : γ.card < κ) (Y : ZFSet.{u})
    (f : BVSet.{u, u} (RegularOpenAlgebra P)) {p₀ : P}
    (hf : toRegularOpen p₀ ≤ BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y)) :
    ∃ q ≤ p₀, ∃ g : ZFSet.{u}, ZFSet.IsFunc γ.toZFSet Y g ∧
      toRegularOpen q ≤ BVSet.bvEq f (BVSet.checkZF g) := by
  classical
  let D : γ.ToType → Set P := fun x ↦
    {r : P | (∃ y : {y : ZFSet.{u} // y ∈ Y},
      toRegularOpen r ≤ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x))
        (BVSet.checkZF y.1)) f) ∨ ¬ Compat r p₀}
  have hd : ∀ x, IsDense (D x) := by
    intro x p
    by_cases hcompat : Compat p p₀
    · obtain ⟨r, hrp, hrp₀⟩ := compat_iff.mp hcompat
      have htot := (toRegularOpen.monotone hrp₀).trans
        (BVSet.le_biSup_bvMem_bvOPair_of_le_bvIsFunc hf (toZFSetOfToType_mem x))
      have hne : toRegularOpen r ⊓ ⨆ (y : ZFSet.{u}) (_ : y ∈ Y),
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x))
            (BVSet.checkZF y)) f ≠ ⊥ := by
        rw [inf_eq_left.mpr htot]
        exact toRegularOpen_ne_bot r
      rw [inf_iSup_eq] at hne
      obtain ⟨y, hy_ne⟩ := exists_ne_bot_of_iSup_ne_bot hne
      rw [inf_iSup_eq] at hy_ne
      obtain ⟨hy, hy'⟩ := exists_ne_bot_of_iSup_ne_bot hy_ne
      obtain ⟨q, hqr, hq⟩ := exists_le_of_inf_ne_bot' hy'
      exact ⟨q, hqr.trans hrp, Or.inl ⟨⟨y, hy⟩, hq⟩⟩
    · exact ⟨p, le_rfl, Or.inr hcompat⟩
  have hlow : ∀ x, IsLowerSet (D x) := by
    intro x p q hqp hp
    rcases hp with ⟨y, hp⟩ | hnc
    · exact Or.inl ⟨y, (toRegularOpen.monotone hqp).trans hp⟩
    · exact Or.inr fun hc ↦ hnc (hc.of_le_left hqp)
  have hcard : #γ.ToType < κ := by
    rw [Cardinal.mk_toType]
    exact hγ
  obtain ⟨q, hqp₀, hqmem⟩ :=
    (isDense_iff.mp (IsDistributiveBelow.isDense_iInter hcard D hd hlow)) p₀
  have hq_ex : ∀ x : γ.ToType, ∃ y : {y : ZFSet.{u} // y ∈ Y},
      toRegularOpen q ≤ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType x))
        (BVSet.checkZF y.1)) f := fun x ↦ by
    rcases Set.mem_iInter.mp hqmem x with h | hnc
    · exact h
    · exact False.elim (hnc (compat_of_le_right hqp₀))
  choose g₀ hg₀ using hq_ex
  let g : ZFSet.{u} := (γ.toZFSet.prod Y).sep fun z ↦
    ∃ x : γ.ToType, z = ZFSet.pair (toZFSetOfToType x) (g₀ x).1
  have hg_func : ZFSet.IsFunc γ.toZFSet Y g := by
    refine ⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩
    let x := (equivToTypeToZFSet γ).symm ⟨z, hz⟩
    have hx_eq : toZFSetOfToType x = z :=
      congrArg Subtype.val ((equivToTypeToZFSet γ).apply_symm_apply ⟨z, hz⟩)
    refine ⟨(g₀ x).1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hz, (g₀ x).2⟩, x, by rw [hx_eq]⟩, fun w hw ↦ ?_⟩
    obtain ⟨_, x', hpair⟩ := ZFSet.mem_sep.mp hw
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hpair
    have hxx' : x = x' := toZFSetOfToType_injective (hx_eq.trans h1)
    subst hxx'
    exact h2
  refine ⟨q, hqp₀, g, hg_func, bvEq_checkZF_groundFunc_of_mem_bvOPair
    ((toRegularOpen.monotone hqp₀).trans hf) hg₀ ?_ ?_⟩
  · intro x
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨toZFSetOfToType_mem x, (g₀ x).2⟩, x, rfl⟩
  · intro w hw
    exact (ZFSet.mem_sep.mp hw).2

/-- **Bounded-Sequence Ground Realization under `< κ`-Closure**: if `P` is `< κ`-closed and `f`
is a Boolean-valued function $\check{\gamma} \to \check{Y}$ with $\gamma.\mathrm{card} < \kappa$ and
Boolean value $\top$, then the set of conditions forcing $f = \check{g}$ for some ground function
$g \colon \gamma \to Y$ is dense in `P`, and $\bigvee_{g : \gamma \to Y} \llbracket f = \check{g}
\rrbracket = \top$. -/
theorem isDense_exists_checkZF_eq_of_isClosedBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [IsClosedBelow P κ] {γ : Ordinal.{u}} (hγ : γ.card < κ) (Y : ZFSet.{u})
    (f : BVSet.{u, u} (RegularOpenAlgebra P))
    (hf : BVSet.bvIsFunc f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF Y) = ⊤) :
    IsDense {p : P | ∃ g : ZFSet.{u}, ZFSet.IsFunc γ.toZFSet Y g ∧
        toRegularOpen p ≤ BVSet.bvEq f (BVSet.checkZF g)} ∧
      (⨆ g : {g : ZFSet.{u} // ZFSet.IsFunc γ.toZFSet Y g},
        BVSet.bvEq f (BVSet.checkZF g.1)) = ⊤ := by
  have hd : IsDense {p : P | ∃ g : ZFSet.{u}, ZFSet.IsFunc γ.toZFSet Y g ∧
      toRegularOpen p ≤ BVSet.bvEq f (BVSet.checkZF g)} := fun p ↦
    exists_le_checkZF_eq_of_isClosedBelow hγ Y f (le_top.trans hf.ge)
  refine ⟨hd, eq_top_iff.mpr ?_⟩
  rw [← biSup_toRegularOpen_eq_top_of_isDense hd]
  refine iSup₂_le fun p ⟨g, hg, hp⟩ ↦ ?_
  exact hp.trans (le_iSup (fun g : {g : ZFSet.{u} // ZFSet.IsFunc γ.toZFSet Y g} ↦
    BVSet.bvEq f (BVSet.checkZF g.1)) ⟨g, hg⟩)

/-- Every regular cardinal $\lambda \le \kappa$ remains regular in $V^{(\mathrm{RO}(P))}$ whenever
`P` is `< κ`-closed. -/
theorem bvIsRegular_of_isClosedBelow {P : Type u} [Preorder P] {κ lam : Cardinal.{u}}
    [IsClosedBelow P κ] (hlam_reg : lam.IsRegular) (hlam_le : lam ≤ κ) :
    BVSet.bvIsRegular (RegularOpenAlgebra P) lam := by
  refine ⟨hlam_reg.aleph0_le, fun γ hγ f ↦ ?_⟩
  by_contra hne
  obtain ⟨p₀, hp₀⟩ := exists_toRegularOpen_le hne
  have hγ_card : γ.card < κ := (Cardinal.lt_ord.mp hγ).trans_le hlam_le
  obtain ⟨q, hqp₀, g, hg_func, hqg⟩ :=
    exists_le_checkZF_eq_of_isClosedBelow hγ_card lam.ord.toZFSet f (hp₀.trans inf_le_left)
  have hqcof : toRegularOpen q ≤
      BVSet.bvIsCofinal f (BVSet.checkZF γ.toZFSet) (BVSet.checkZF lam.ord.toZFSet) :=
    (toRegularOpen.monotone hqp₀).trans hp₀
  have hc_ex : ∀ x : γ.ToType, ∃ a : lam.ord.ToType,
      ZFSet.pair (toZFSetOfToType x) (toZFSetOfToType a) ∈ g := fun x ↦ by
    obtain ⟨y, hy_mem, _⟩ := hg_func.2 (toZFSetOfToType x) (toZFSetOfToType_mem x)
    have hyY : y ∈ lam.ord.toZFSet := (ZFSet.pair_mem_prod.mp (hg_func.1 hy_mem)).2
    let a := (equivToTypeToZFSet lam.ord).symm ⟨y, hyY⟩
    have ha_eq : toZFSetOfToType a = y :=
      congrArg Subtype.val ((equivToTypeToZFSet lam.ord).apply_symm_apply ⟨y, hyY⟩)
    exact ⟨a, ha_eq ▸ hy_mem⟩
  choose c hc using hc_ex
  refine (toRegularOpen_ne_bot q) ?_
  exact bvIsFunc_strict_cofinal_bot hlam_reg f (toRegularOpen q) hqcof
    (Set.range c) ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_toType γ)).trans_lt
      (Cardinal.lt_ord.mp hγ)) fun {p x₀ a} hx₀ hp ↦ by
    let x := (equivToTypeToZFSet γ).symm ⟨x₀, hx₀⟩
    have hx_eq : toZFSetOfToType x = x₀ :=
      congrArg Subtype.val ((equivToTypeToZFSet γ).apply_symm_apply ⟨x₀, hx₀⟩)
    have hp_g : toRegularOpen p ≤ BVSet.bvMem
        (BVSet.bvOPair (BVSet.checkZF x₀) (BVSet.checkZF (toZFSetOfToType a))) (BVSet.checkZF g) :=
      (le_inf ((hp.trans inf_le_left).trans hqg) (hp.trans inf_le_right)).trans
        (BVSet.bvMem_congr_right _ _ _)
    have hmem : ZFSet.pair x₀ (toZFSetOfToType a) ∈ g := by
      by_contra hnot
      rw [BVSet.bvMem_bvOPair_checkZF_of_not_mem hnot] at hp_g
      exact toRegularOpen_ne_bot p (le_bot_iff.mp hp_g)
    obtain ⟨_, _, huniq⟩ := hg_func.2 x₀ hx₀
    have heq := (huniq _ (hx_eq ▸ hc x)).trans (huniq _ hmem).symm
    exact ⟨x, toZFSetOfToType_injective heq⟩

/-- Every ordinal with cofinality $\le \kappa$ preserves its cofinality in $V^{(\mathrm{RO}(P))}$
whenever `P` is `< κ`-closed. -/
theorem bvCofEq_of_isClosedBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [IsClosedBelow P κ] {α : Ordinal.{u}} (hα : α.cof ≤ κ) :
    BVSet.bvCofEq (RegularOpenAlgebra P) α α.cof :=
  BVSet.bvCofEq_of_bvIsRegular_cof fun hreg ↦ bvIsRegular_of_isClosedBelow hreg hα

/-- Every cardinal $\mu \le \kappa$ remains a cardinal in $V^{(\mathrm{RO}(P))}$ whenever `P` is
`< κ`-closed. -/
theorem bvIsCardinal_of_isClosedBelow {P : Type u} [Preorder P] {κ μ : Cardinal.{u}}
    [IsClosedBelow P κ] (hμ : μ ≤ κ) :
    BVSet.bvIsCardinal (RegularOpenAlgebra P) μ := by
  rcases lt_or_ge μ ℵ₀ with hlt | hge
  · exact BVSet.bvIsCardinal_of_lt_aleph0 hlt
  · refine BVSet.bvIsCardinal_of_forall_lt_regular fun θ hθ ↦ ?_
    rcases lt_or_ge θ ℵ₀ with hθ0 | hθ0
    · exact ⟨ℵ₀, hθ0, hge, BVSet.bvIsRegular_aleph0⟩
    · exact ⟨Order.succ θ, Order.lt_succ θ, Order.succ_le_of_lt hθ,
        bvIsRegular_of_isClosedBelow (Cardinal.isRegular_succ hθ0)
          ((Order.succ_le_of_lt hθ).trans hμ)⟩

end ClosurePreservation

/-! ### Boolean-valued Cantor–Schröder–Bernstein theorem -/

section BooleanCSB

private lemma bvIsInj_of_bvIsSurj_checkZF {B : Type u} [CompleteBooleanAlgebra B]
    {ν : Cardinal.{u}} {Y s : BVSet.{u, u} B}
    (hs : BVSet.bvIsSurj s (BVSet.checkZF ν.ord.toZFSet) Y = ⊤) :
    ∃ g : BVSet.{u, u} B, BVSet.bvIsInj g Y (BVSet.checkZF ν.ord.toZFSet) = ⊤ := by
  let R : BVSet.{u, u} B → BVSet.{u, u} B → B := fun y x ↦
    ⨆ a : ν.ord.ToType,
      BVSet.bvEq x (BVSet.checkZF (toZFSetOfToType a)) ⊓
      BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y) s ⊓
      ⨅ (b : ν.ord.ToType) (_ : b < a),
        (BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType b)) y) s)ᶜ
  have hR_ext : ∀ y₁ y₂ x₁ x₂, BVSet.bvEq y₁ y₂ ⊓ BVSet.bvEq x₁ x₂ ⊓ R y₁ x₁ ≤ R y₂ x₂ := by
    intro y₁ y₂ x₁ x₂
    dsimp only [R]
    rw [inf_iSup_eq]
    refine iSup_le fun a ↦ le_iSup_of_le a (le_inf (le_inf ?_ ?_) (le_iInf₂ fun b hba ↦ ?_))
    · have ht := BVSet.bvEq_trans x₂ x₁ (BVSet.checkZF (B := B) (toZFSetOfToType a))
      rw [BVSet.bvEq_symm x₂ x₁] at ht
      exact (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans ht
    · have hc := BVSet.bvMem_bvOPair_congr (f := s)
        (x₁ := BVSet.checkZF (toZFSetOfToType a)) (x₂ := BVSet.checkZF (toZFSetOfToType a))
        (y₁ := y₁) (y₂ := y₂)
      rw [BVSet.bvEq_refl, top_inf_eq] at hc
      exact (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans hc
    · rw [le_compl_iff_disjoint_right, disjoint_iff]
      have hc := BVSet.bvMem_bvOPair_congr (f := s)
        (x₁ := BVSet.checkZF (toZFSetOfToType b)) (x₂ := BVSet.checkZF (toZFSetOfToType b))
        (y₁ := y₂) (y₂ := y₁)
      rw [BVSet.bvEq_refl, top_inf_eq, BVSet.bvEq_symm y₂ y₁] at hc
      have hle : (BVSet.bvEq y₁ y₂ ⊓ BVSet.bvEq x₁ x₂ ⊓
          (BVSet.bvEq x₁ (BVSet.checkZF (toZFSetOfToType a)) ⊓
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y₁) s ⊓
            ⨅ (b : ν.ord.ToType) (_ : b < a),
              (BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType b)) y₁) s)ᶜ)) ⊓
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType b)) y₂) s ≤
          BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType b)) y₁) s ⊓
          (BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType b)) y₁) s)ᶜ :=
        le_inf ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans hc)
          (((inf_le_left.trans inf_le_right).trans inf_le_right).trans (iInf₂_le b hba))
      exact le_bot_iff.mp (hle.trans inf_compl_eq_bot.le)
  have huniq : ∀ y x₁ x₂,
      ⊤ ⊓ BVSet.bvMem y Y ⊓ BVSet.bvMem x₁ (BVSet.checkZF ν.ord.toZFSet) ⊓
        BVSet.bvMem x₂ (BVSet.checkZF ν.ord.toZFSet) ⊓ R y x₁ ⊓ R y x₂ ≤ BVSet.bvEq x₁ x₂ := by
    intro y x₁ x₂
    refine (inf_le_inf inf_le_right le_rfl).trans ?_
    dsimp only [R]
    rw [iSup_inf_eq]
    refine iSup_le fun a₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun a₂ ↦ ?_
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans (iInf₂_le a₁ hlt)))).trans
        inf_compl_eq_bot.le).trans bot_le
    · refine (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        ((inf_le_right.trans (inf_le_left.trans inf_le_left)).trans
          (BVSet.bvEq_symm _ _).le)).trans (BVSet.bvEq_trans _ _ _)
    · exact ((le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans (inf_le_right.trans (iInf₂_le a₂ hgt)))).trans
        inf_compl_eq_bot.le).trans bot_le
  have htot : ∀ y, ⊤ ⊓ BVSet.bvMem y Y ≤
      ⨆ x : BVSet.{u, u} B, BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y x := by
    intro y
    rw [top_inf_eq, ← disjoint_compl_right_iff, disjoint_iff]
    set p : B := BVSet.bvMem y Y ⊓
      (⨆ x : BVSet.{u, u} B, BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y x)ᶜ
    by_contra hp_ne
    let S : Set ν.ord.ToType :=
      {a : ν.ord.ToType |
        p ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y) s ≠ ⊥}
    have hS_ne : S.Nonempty := by
      by_contra hS_emp
      rw [Set.not_nonempty_iff_eq_empty] at hS_emp
      have hdisj : ∀ a : ν.ord.ToType,
          p ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y) s = ⊥ :=
        fun a ↦ by_contra fun hne ↦ by
          have ha : a ∈ S := hne
          rw [hS_emp] at ha
          exact ha
      have hp_le : p ≤ ⨆ x : BVSet.{u, u} B,
          BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ BVSet.bvMem (BVSet.bvOPair x y) s :=
        inf_le_left.trans (BVSet.bvIsSurj_surj hs.ge y)
      have hsup_le : (⨆ x : BVSet.{u, u} B,
          BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ BVSet.bvMem (BVSet.bvOPair x y) s) ≤
          ⨆ a : ν.ord.ToType,
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y) s := by
        refine iSup_le fun x ↦ ?_
        rw [inf_comm, BVSet.bvMem_checkZF_eq_biSup, inf_iSup_eq]
        refine iSup_le fun x₀ ↦ ?_
        rw [inf_iSup_eq]
        refine iSup_le fun hx₀ ↦ ?_
        let a := (equivToTypeToZFSet ν.ord).symm ⟨x₀, hx₀⟩
        have ha_eq : toZFSetOfToType a = x₀ :=
          congrArg Subtype.val ((equivToTypeToZFSet ν.ord).apply_symm_apply ⟨x₀, hx₀⟩)
        refine le_iSup_of_le a ?_
        rw [ha_eq]
        have hc := BVSet.bvMem_bvOPair_congr (f := s) (x₁ := x) (x₂ := BVSet.checkZF x₀)
          (y₁ := y) (y₂ := y)
        rw [BVSet.bvEq_refl, inf_top_eq] at hc
        exact (le_inf inf_le_right inf_le_left).trans hc
      have hp_bot : p = ⊥ := by
        calc p = p ⊓ ⨆ a : ν.ord.ToType,
            BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y) s :=
              (inf_eq_left.mpr (hp_le.trans hsup_le)).symm
          _ = ⨆ a : ν.ord.ToType,
            p ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a)) y) s := by
              rw [inf_iSup_eq]
          _ = ⊥ := iSup_eq_bot.mpr hdisj
      exact hp_ne hp_bot
    let a₀ := wellFounded_lt.min S hS_ne
    have ha₀_mem : a₀ ∈ S := wellFounded_lt.min_mem S hS_ne
    have hmin : ∀ b < a₀,
        p ≤ (BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType b)) y) s)ᶜ :=
      fun b hba ↦ le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (by
        by_contra hne
        exact hba.not_ge (WellFoundedLT.min_le hne)))
    have hle_R : p ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a₀)) y) s ≤
        BVSet.bvMem (BVSet.checkZF (toZFSetOfToType a₀)) (BVSet.checkZF ν.ord.toZFSet) ⊓
          R y (BVSet.checkZF (toZFSetOfToType a₀)) := by
      refine le_inf (le_top.trans (BVSet.bvMem_checkZF_of_mem (toZFSetOfToType_mem a₀)).ge) ?_
      refine le_iSup_of_le a₀ (le_inf (le_inf (le_top.trans (BVSet.bvEq_refl _).ge) inf_le_right)
        (le_iInf fun b ↦ le_iInf fun hba ↦ inf_le_left.trans (hmin b hba)))
    have hbot : p ⊓ BVSet.bvMem (BVSet.bvOPair (BVSet.checkZF (toZFSetOfToType a₀)) y) s ≤ ⊥ :=
      (le_inf (hle_R.trans (le_iSup (fun x ↦
        BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y x) _))
        (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le
    exact ha₀_mem (le_bot_iff.mp hbot)
  have hfunc := BVSet.le_bvIsFunc_mkBVGraph hR_ext huniq htot
  refine ⟨BVSet.mkBVGraph Y (BVSet.checkZF ν.ord.toZFSet) R,
    eq_top_iff.mpr (BVSet.le_bvIsInj_mkBVGraph hR_ext hfunc fun y₁ y₂ x ↦ ?_)⟩
  have h1 := BVSet.bvIsFunc_uniq (hs.ge.trans inf_le_left) x y₁ y₂
  have hmem_s : ∀ y, BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y x ≤
      BVSet.bvMem (BVSet.bvOPair x y) s := fun y ↦ inf_le_right.trans (iSup_le fun a ↦ by
    have hc := BVSet.bvMem_bvOPair_congr (f := s)
      (x₁ := BVSet.checkZF (toZFSetOfToType a)) (x₂ := x) (y₁ := y) (y₂ := y)
    rw [BVSet.bvEq_refl, inf_top_eq, BVSet.bvEq_symm] at hc
    exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)).trans hc)
  have hx : ⊤ ⊓ BVSet.bvMem y₁ Y ⊓ BVSet.bvMem y₂ Y ⊓
      BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y₁ x ⊓ R y₂ x ≤
      BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) :=
    inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hy₁ : ⊤ ⊓ BVSet.bvMem y₁ Y ⊓ BVSet.bvMem y₂ Y ⊓
      BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y₁ x ⊓ R y₂ x ≤ BVSet.bvMem y₁ Y :=
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hy₂ : ⊤ ⊓ BVSet.bvMem y₁ Y ⊓ BVSet.bvMem y₂ Y ⊓
      BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y₁ x ⊓ R y₂ x ≤ BVSet.bvMem y₂ Y :=
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hs₁ : ⊤ ⊓ BVSet.bvMem y₁ Y ⊓ BVSet.bvMem y₂ Y ⊓
      BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y₁ x ⊓ R y₂ x ≤
      BVSet.bvMem (BVSet.bvOPair x y₁) s :=
    (le_inf hx (inf_le_left.trans inf_le_right)).trans (hmem_s y₁)
  have hs₂ : ⊤ ⊓ BVSet.bvMem y₁ Y ⊓ BVSet.bvMem y₂ Y ⊓
      BVSet.bvMem x (BVSet.checkZF ν.ord.toZFSet) ⊓ R y₁ x ⊓ R y₂ x ≤
      BVSet.bvMem (BVSet.bvOPair x y₂) s :=
    (le_inf hx inf_le_right).trans (hmem_s y₂)
  exact (le_inf (le_inf (le_inf (le_inf hx hy₁) hy₂) hs₁) hs₂).trans h1

private def csbChain {B : Type u} [CompleteBooleanAlgebra B]
    (A Y f g : BVSet.{u, u} B) : ℕ → BVSet.{u, u} B → B
  | 0, x => BVSet.bvMem x A ⊓
      (⨆ y : BVSet.{u, u} B, BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g)ᶜ
  | n + 1, x => BVSet.bvMem x A ⊓
      ⨆ y : BVSet.{u, u} B, BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓
        ⨆ x' : BVSet.{u, u} B,
          BVSet.bvMem x' A ⊓ BVSet.bvMem (BVSet.bvOPair x' y) f ⊓ csbChain A Y f g n x'

private lemma csbChain_ext {B : Type u} [CompleteBooleanAlgebra B] (A Y f g : BVSet.{u, u} B) :
    ∀ n x₁ x₂, BVSet.bvEq x₁ x₂ ⊓ csbChain A Y f g n x₁ ≤ csbChain A Y f g n x₂
  | 0, x₁, x₂ => by
    dsimp only [csbChain]
    refine le_inf ((inf_le_inf_left _ inf_le_left).trans (BVSet.bvMem_congr_left x₁ x₂ A)) ?_
    rw [le_compl_iff_disjoint_right, disjoint_iff, inf_iSup_eq]
    refine iSup_eq_bot.mpr fun y ↦ le_bot_iff.mp ?_
    have hc := BVSet.bvMem_bvOPair_congr (f := g) (x₁ := y) (x₂ := y) (y₁ := x₂) (y₂ := x₁)
    rw [BVSet.bvEq_refl, top_inf_eq, BVSet.bvEq_symm x₂ x₁] at hc
    have hle1 : BVSet.bvEq x₁ x₂ ⊓ (BVSet.bvMem x₁ A ⊓
        (⨆ y, BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g)ᶜ) ⊓
        (BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₂) g) ≤
        BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g :=
      le_inf (inf_le_right.trans inf_le_left)
        ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans hc)
    have hle2 : BVSet.bvEq x₁ x₂ ⊓ (BVSet.bvMem x₁ A ⊓
        (⨆ y, BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g)ᶜ) ⊓
        (BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₂) g) ≤
        (⨆ y, BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g)ᶜ :=
      inf_le_left.trans (inf_le_right.trans inf_le_right)
    exact (le_inf (hle1.trans (le_iSup (fun y ↦
      BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g) y)) hle2).trans inf_compl_eq_bot.le
  | n + 1, x₁, x₂ => by
    dsimp only [csbChain]
    refine le_inf ((inf_le_inf_left _ inf_le_left).trans (BVSet.bvMem_congr_left x₁ x₂ A)) ?_
    rw [← inf_assoc, inf_iSup_eq]
    refine iSup_le fun y ↦ le_iSup_of_le y (le_inf (le_inf
      (inf_le_right.trans (inf_le_left.trans inf_le_left)) ?_) (inf_le_right.trans inf_le_right))
    have hc := BVSet.bvMem_bvOPair_congr (f := g) (x₁ := y) (x₂ := y) (y₁ := x₁) (y₂ := x₂)
    rw [BVSet.bvEq_refl, top_inf_eq] at hc
    exact (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans hc

private lemma bvIsBij_of_bvIsInj {B : Type u} [CompleteBooleanAlgebra B]
    {A Y f g : BVSet.{u, u} B}
    (hf : BVSet.bvIsInj f A Y = ⊤) (hg : BVSet.bvIsInj g Y A = ⊤) :
    ∃ h : BVSet.{u, u} B, BVSet.bvIsBij h A Y = ⊤ := by
  let inC : BVSet.{u, u} B → B := fun x ↦ ⨆ n : ℕ, csbChain A Y f g n x
  have hinC_ext : ∀ x₁ x₂, BVSet.bvEq x₁ x₂ ⊓ inC x₁ ≤ inC x₂ := fun x₁ x₂ ↦ by
    dsimp only [inC]; rw [inf_iSup_eq]
    exact iSup_le fun n ↦ le_iSup_of_le n (csbChain_ext A Y f g n x₁ x₂)
  have hcomp_ext : ∀ x₁ x₂, BVSet.bvEq x₁ x₂ ⊓ (inC x₁)ᶜ ≤ (inC x₂)ᶜ := fun x₁ x₂ ↦ by
    rw [le_compl_iff_disjoint_right, disjoint_iff]
    have h1 : BVSet.bvEq x₁ x₂ ⊓ (inC x₁)ᶜ ⊓ inC x₂ ≤ inC x₁ ⊓ (inC x₁)ᶜ := by
      refine le_inf ?_ (inf_le_left.trans inf_le_right)
      rw [BVSet.bvEq_symm x₁ x₂]
      exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hinC_ext x₂ x₁)
    exact le_bot_iff.mp (h1.trans inf_compl_eq_bot.le)
  let R : BVSet.{u, u} B → BVSet.{u, u} B → B := fun x y ↦
    (inC x ⊓ BVSet.bvMem (BVSet.bvOPair x y) f) ⊔ ((inC x)ᶜ ⊓ BVSet.bvMem (BVSet.bvOPair y x) g)
  have hR_ext : ∀ x₁ x₂ y₁ y₂, BVSet.bvEq x₁ x₂ ⊓ BVSet.bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂ := by
    intro x₁ x₂ y₁ y₂
    dsimp only [R]; rw [inf_sup_left]
    refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)
    · exact le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        (hinC_ext x₁ x₂)) ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
          BVSet.bvMem_bvOPair_congr)
    · refine le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        (hcomp_ext x₁ x₂)) ?_
      rw [inf_comm (BVSet.bvEq x₁ x₂)]
      exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans BVSet.bvMem_bvOPair_congr
  have hstep : ∀ x y x',
      BVSet.bvMem x A ⊓ BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓
        BVSet.bvMem x' A ⊓ BVSet.bvMem (BVSet.bvOPair x' y) f ⊓ inC x' ≤ inC x := by
    intro x y x'
    dsimp only [inC]; rw [inf_iSup_eq]
    refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
    refine le_inf
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
      (le_iSup_of_le y (le_inf
        (le_inf (inf_le_left.trans (inf_le_left.trans
          (inf_le_left.trans (inf_le_left.trans inf_le_right))))
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
        (le_iSup_of_le x' (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_left.trans inf_le_right)) inf_le_right))))
  have hnot_base : ∀ x, BVSet.bvMem x A ⊓ (inC x)ᶜ ≤
      ⨆ y : BVSet.{u, u} B, BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g := by
    intro x
    have hc : (inC x)ᶜ ≤ (csbChain A Y f g 0 x)ᶜ :=
      compl_le_compl (le_iSup (fun n ↦ csbChain A Y f g n x) 0)
    dsimp only [csbChain] at hc
    rw [compl_inf, compl_compl] at hc
    have hle := inf_le_inf_left (BVSet.bvMem x A) hc
    rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq] at hle
    exact hle.trans inf_le_right
  have hran : ∀ x y,
      BVSet.bvMem x A ⊓ BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓ inC x ≤
      ⨆ x' : BVSet.{u, u} B,
        BVSet.bvMem x' A ⊓ BVSet.bvMem (BVSet.bvOPair x' y) f ⊓ inC x' := by
    intro x y
    dsimp only [inC]; rw [inf_iSup_eq]
    refine iSup_le fun n ↦ ?_
    cases n with
    | zero =>
      dsimp only [csbChain]
      have hbot : BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓
          (⨆ y' : BVSet.{u, u} B,
            BVSet.bvMem y' Y ⊓ BVSet.bvMem (BVSet.bvOPair y' x) g)ᶜ ≤ ⊥ :=
        (inf_le_inf_right _ (le_iSup (fun y' ↦
          BVSet.bvMem y' Y ⊓ BVSet.bvMem (BVSet.bvOPair y' x) g) y)).trans inf_compl_eq_bot.le
      exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_right)).trans
        (hbot.trans bot_le)
    | succ n =>
      dsimp only [csbChain]
      refine (inf_le_inf_left _ inf_le_right).trans ?_
      rw [inf_iSup_eq]
      refine iSup_le fun y' ↦ ?_
      have hy_eq : BVSet.bvMem x A ⊓ BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓
          (BVSet.bvMem y' Y ⊓ BVSet.bvMem (BVSet.bvOPair y' x) g) ≤ BVSet.bvEq y' y :=
        (le_inf (le_inf (le_inf (le_inf (inf_le_right.trans inf_le_left)
          (inf_le_left.trans (inf_le_left.trans inf_le_right)))
          (inf_le_left.trans (inf_le_left.trans inf_le_left)))
          (inf_le_right.trans inf_le_right)) (inf_le_left.trans inf_le_right)).trans
            (BVSet.bvIsInj_inj hg.ge y' y x)
      have hreass : BVSet.bvMem x A ⊓ BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓
          (BVSet.bvMem y' Y ⊓ BVSet.bvMem (BVSet.bvOPair y' x) g ⊓
            ⨆ x', BVSet.bvMem x' A ⊓ BVSet.bvMem (BVSet.bvOPair x' y') f ⊓
              csbChain A Y f g n x') ≤
          BVSet.bvEq y' y ⊓
            ⨆ x', BVSet.bvMem x' A ⊓ BVSet.bvMem (BVSet.bvOPair x' y') f ⊓
              csbChain A Y f g n x' :=
        le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hy_eq)
          (inf_le_right.trans inf_le_right)
      refine hreass.trans ?_
      rw [inf_iSup_eq]
      refine iSup_le fun x' ↦ le_iSup_of_le x' (le_inf (le_inf ?_ ?_) ?_)
      · exact inf_le_right.trans (inf_le_left.trans inf_le_left)
      · have hc := BVSet.bvMem_bvOPair_congr (f := f) (x₁ := x') (x₂ := x') (y₁ := y') (y₂ := y)
        rw [BVSet.bvEq_refl, top_inf_eq] at hc
        exact (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans hc
      · exact (inf_le_right.trans inf_le_right).trans
          (le_iSup (fun m ↦ csbChain A Y f g m x') n)
  let h := BVSet.mkBVGraph A Y R
  have hfunc : ⊤ ≤ BVSet.bvIsFunc h A Y := by
    refine BVSet.le_bvIsFunc_mkBVGraph hR_ext (fun x y₁ y₂ ↦ ?_) (fun x ↦ ?_)
    · have hcase : R x y₁ ⊓ R x y₂ ≤
          (BVSet.bvMem (BVSet.bvOPair x y₁) f ⊓ BVSet.bvMem (BVSet.bvOPair x y₂) f) ⊔
          (BVSet.bvMem (BVSet.bvOPair y₁ x) g ⊓ BVSet.bvMem (BVSet.bvOPair y₂ x) g) := by
        dsimp only [R]
        rw [inf_sup_right, inf_sup_left, inf_sup_left]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · exact le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_right)
            (inf_le_right.trans inf_le_right))
        · exact ((le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans inf_le_left)).trans inf_compl_eq_bot.le).trans bot_le
        · exact ((le_inf (inf_le_right.trans inf_le_left)
            (inf_le_left.trans inf_le_left)).trans inf_compl_eq_bot.le).trans bot_le
        · exact le_sup_of_le_right (le_inf (inf_le_left.trans inf_le_right)
            (inf_le_right.trans inf_le_right))
      rw [inf_assoc]
      refine (inf_le_inf_left _ hcase).trans ?_
      rw [inf_sup_left]
      refine sup_le ?_ ?_
      · exact (le_inf (le_inf (le_inf (le_inf
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
          (inf_le_left.trans (inf_le_left.trans inf_le_right)))
          (inf_le_left.trans inf_le_right))
          (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)).trans
          (BVSet.bvIsFunc_uniq (hf.ge.trans inf_le_left) x y₁ y₂)
      · exact (le_inf (le_inf (le_inf (le_inf
          (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_left.trans inf_le_right))
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
          (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)).trans
          (BVSet.bvIsInj_inj hg.ge y₁ y₂ x)
    · rw [top_inf_eq]
      have hsplit : BVSet.bvMem x A =
          (BVSet.bvMem x A ⊓ inC x) ⊔ (BVSet.bvMem x A ⊓ (inC x)ᶜ) := by
        rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      rw [hsplit]
      refine sup_le ?_ ?_
      · have htot_f := inf_le_inf_right (inC x) (BVSet.bvIsFunc_tot (hf.ge.trans inf_le_left) x)
        rw [iSup_inf_eq] at htot_f
        refine htot_f.trans (iSup_le fun y ↦ le_iSup_of_le y (le_inf
          (inf_le_left.trans inf_le_left) (le_sup_of_le_left
            (le_inf inf_le_right (inf_le_left.trans inf_le_right)))))
      · have hnb : BVSet.bvMem x A ⊓ (inC x)ᶜ ≤
            (inC x)ᶜ ⊓ ⨆ y : BVSet.{u, u} B,
              BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g :=
          le_inf inf_le_right (hnot_base x)
        refine hnb.trans ?_
        rw [inf_iSup_eq]
        exact iSup_le fun y ↦ le_iSup_of_le y (le_inf (inf_le_right.trans inf_le_left)
          (le_sup_of_le_right (le_inf inf_le_left (inf_le_right.trans inf_le_right))))
  have hinj : ⊤ ≤ BVSet.bvIsInj h A Y := by
    refine BVSet.le_bvIsInj_mkBVGraph hR_ext hfunc fun x₁ x₂ y ↦ ?_
    have hcase : R x₁ y ⊓ R x₂ y ≤
        (BVSet.bvMem (BVSet.bvOPair x₁ y) f ⊓ BVSet.bvMem (BVSet.bvOPair x₂ y) f) ⊔
        (inC x₁ ⊓ BVSet.bvMem (BVSet.bvOPair x₁ y) f ⊓
          ((inC x₂)ᶜ ⊓ BVSet.bvMem (BVSet.bvOPair y x₂) g)) ⊔
        ((inC x₁)ᶜ ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g ⊓
          (inC x₂ ⊓ BVSet.bvMem (BVSet.bvOPair x₂ y) f)) ⊔
        (BVSet.bvMem (BVSet.bvOPair y x₁) g ⊓ BVSet.bvMem (BVSet.bvOPair y x₂) g) := by
      dsimp only [R]
      rw [inf_sup_right, inf_sup_left, inf_sup_left]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))))
      · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right le_rfl))
      · exact le_sup_of_le_left (le_sup_of_le_right le_rfl)
      · exact le_sup_of_le_right (le_inf (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right))
    rw [inf_assoc]
    refine (inf_le_inf_left _ hcase).trans ?_
    rw [inf_sup_left, inf_sup_left, inf_sup_left]
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact (le_inf (le_inf (le_inf (le_inf
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        (inf_le_left.trans inf_le_right))
        (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)).trans
        (BVSet.bvIsInj_inj hf.ge x₁ x₂ y)
    · have hle_in : ⊤ ⊓ BVSet.bvMem x₁ A ⊓ BVSet.bvMem x₂ A ⊓ BVSet.bvMem y Y ⊓
          (inC x₁ ⊓ BVSet.bvMem (BVSet.bvOPair x₁ y) f ⊓
            ((inC x₂)ᶜ ⊓ BVSet.bvMem (BVSet.bvOPair y x₂) g)) ≤ inC x₂ :=
        (le_inf (le_inf (le_inf (le_inf (le_inf
          (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_left.trans inf_le_right))
          (inf_le_right.trans (inf_le_right.trans inf_le_right)))
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
          (inf_le_right.trans (inf_le_left.trans inf_le_right)))
          (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (hstep x₂ y x₁)
      exact ((le_inf hle_in (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
        inf_compl_eq_bot.le).trans bot_le
    · have hle_in : ⊤ ⊓ BVSet.bvMem x₁ A ⊓ BVSet.bvMem x₂ A ⊓ BVSet.bvMem y Y ⊓
          ((inC x₁)ᶜ ⊓ BVSet.bvMem (BVSet.bvOPair y x₁) g ⊓
            (inC x₂ ⊓ BVSet.bvMem (BVSet.bvOPair x₂ y) f)) ≤ inC x₁ :=
        (le_inf (le_inf (le_inf (le_inf (le_inf
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
          (inf_le_left.trans inf_le_right))
          (inf_le_right.trans (inf_le_left.trans inf_le_right)))
          (inf_le_left.trans (inf_le_left.trans inf_le_right)))
          (inf_le_right.trans (inf_le_right.trans inf_le_right)))
          (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (hstep x₁ y x₂)
      exact ((le_inf hle_in (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
        inf_compl_eq_bot.le).trans bot_le
    · exact (le_inf (le_inf (le_inf (le_inf
        (inf_le_left.trans inf_le_right)
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
        (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)).trans
        (BVSet.bvIsFunc_uniq (hg.ge.trans inf_le_left) y x₁ x₂)
  have hsurj : ⊤ ≤ BVSet.bvIsSurj h A Y := by
    refine BVSet.le_bvIsSurj_mkBVGraph hR_ext hfunc fun y ↦ ?_
    rw [top_inf_eq]
    have hdup : BVSet.bvMem y Y ≤ BVSet.bvMem y Y ⊓
        ⨆ x : BVSet.{u, u} B, BVSet.bvMem x A ⊓ BVSet.bvMem (BVSet.bvOPair y x) g :=
      le_inf le_rfl (BVSet.bvIsFunc_tot (hg.ge.trans inf_le_left) y)
    refine hdup.trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun x ↦ ?_
    have hsplit : BVSet.bvMem y Y ⊓ (BVSet.bvMem x A ⊓ BVSet.bvMem (BVSet.bvOPair y x) g) =
        (BVSet.bvMem y Y ⊓ (BVSet.bvMem x A ⊓ BVSet.bvMem (BVSet.bvOPair y x) g) ⊓ inC x) ⊔
        (BVSet.bvMem y Y ⊓ (BVSet.bvMem x A ⊓ BVSet.bvMem (BVSet.bvOPair y x) g) ⊓ (inC x)ᶜ) := by
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    rw [hsplit]
    refine sup_le ?_ ?_
    · have hle : BVSet.bvMem y Y ⊓ (BVSet.bvMem x A ⊓ BVSet.bvMem (BVSet.bvOPair y x) g) ⊓
          inC x ≤ BVSet.bvMem x A ⊓ BVSet.bvMem y Y ⊓ BVSet.bvMem (BVSet.bvOPair y x) g ⊓
          inC x :=
        le_inf (le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_left)) (inf_le_left.trans (inf_le_right.trans inf_le_right)))
          inf_le_right
      refine (hle.trans (hran x y)).trans (iSup_le fun x' ↦ le_iSup_of_le x' (le_inf
        (inf_le_left.trans inf_le_left) (le_sup_of_le_left (le_inf inf_le_right
          (inf_le_left.trans inf_le_right)))))
    · exact le_iSup_of_le x (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (le_sup_of_le_right (le_inf inf_le_right
          (inf_le_left.trans (inf_le_right.trans inf_le_right)))))
  exact ⟨h, eq_top_iff.mpr (le_inf hinj hsurj)⟩

/-- **Boolean-Valued Cantor–Schröder–Bernstein Theorem** for continuum bounds: if
$2^{\check{\mu}} \ge \check{\nu}$ and $2^{\check{\mu}} \le \check{\nu}$ in $V^{(B)}$, then
$2^{\check{\mu}} = \check{\nu}$ in $V^{(B)}$. -/
theorem bvContinuumEq_of_bvContinuumGe_of_bvContinuumLe {B : Type u}
    [CompleteBooleanAlgebra B] {μ ν : Cardinal.{u}}
    (hge : BVSet.bvContinuumGe B μ ν) (hle : BVSet.bvContinuumLe B μ ν) :
    BVSet.bvContinuumEq B μ ν := by
  obtain ⟨f, hf⟩ := hge
  obtain ⟨s, hs⟩ := hle
  obtain ⟨g, hg⟩ := bvIsInj_of_bvIsSurj_checkZF hs
  exact bvIsBij_of_bvIsInj hf hg

end BooleanCSB

/-! ### Product forcing embeddings and Easton ground-name approximation -/

section ProductEastonHelpers

/-- Canonical complete Boolean algebra embedding
$\mathrm{RO}(P) \hookrightarrow \mathrm{RO}(P \times Q)$ lifting conditions on the first factor. -/
@[expose]
def roLiftFst {P Q : Type u} [Preorder P] [Preorder Q]
    (u : RegularOpenAlgebra P) : RegularOpenAlgebra (P × Q) where
  val := ⟨{z : P × Q | z.1 ∈ (u : LowerSet P)}, fun _ _ hle hz ↦ (u : LowerSet P).lower hle.1 hz⟩
  property := LowerSet.isRegular_iff.mpr fun ⟨p, q⟩ h ↦
    LowerSet.isRegular_iff.mp u.2 p fun p' hp' ↦ by
      obtain ⟨⟨r, _⟩, hrs, hr⟩ := h (p', q) ⟨hp', le_rfl⟩
      exact ⟨r, hrs.1, hr⟩

@[simp]
theorem toRegularOpen_pair_le_roLiftFst_iff {P Q : Type u} [Preorder P] [Preorder Q]
    {p : P} {q : Q} {u : RegularOpenAlgebra P} :
    toRegularOpen (p, q) ≤ roLiftFst u ↔ toRegularOpen p ≤ u := by
  rw [toRegularOpen_le_iff_mem, toRegularOpen_le_iff_mem]
  rfl

private lemma ro_le_iff_forall_toRegularOpen {R : Type u} [Preorder R]
    {u v : RegularOpenAlgebra R} :
    u ≤ v ↔ ∀ r : R, toRegularOpen r ≤ u → toRegularOpen r ≤ v :=
  ⟨fun huv _ hr ↦ hr.trans huv, fun h ↦ by
    rw [eq_biSup_toRegularOpen u]
    exact iSup₂_le fun r hr ↦ h r (toRegularOpen_le_iff_mem.mpr hr)⟩

private lemma toRegularOpen_le_compl_iff {R : Type u} [Preorder R]
    {r : R} {w : RegularOpenAlgebra R} :
    toRegularOpen r ≤ wᶜ ↔ ∀ r' ≤ r, ¬ toRegularOpen r' ≤ w := by
  rw [toRegularOpen_le_iff_mem]
  change r ∈ (w : LowerSet R)ᶜ ↔ _
  rw [LowerSet.mem_compl]
  simp only [toRegularOpen_le_iff_mem]

/-- `roLiftFst` preserves `⊤`. -/
@[simp]
theorem roLiftFst_top {P Q : Type u} [Preorder P] [Preorder Q] :
    roLiftFst (P := P) (Q := Q) ⊤ = ⊤ :=
  le_antisymm le_top (ro_le_iff_forall_toRegularOpen.mpr fun _ _ ↦ by
    rw [toRegularOpen_pair_le_roLiftFst_iff]; exact le_top)

/-- `roLiftFst` is monotone. -/
theorem roLiftFst_mono {P Q : Type u} [Preorder P] [Preorder Q]
    {u v : RegularOpenAlgebra P} (h : u ≤ v) :
    roLiftFst (Q := Q) u ≤ roLiftFst v :=
  ro_le_iff_forall_toRegularOpen.mpr fun ⟨_, _⟩ hr ↦
    toRegularOpen_pair_le_roLiftFst_iff.mpr ((toRegularOpen_pair_le_roLiftFst_iff.mp hr).trans h)

private lemma roLiftFst_inf {P Q : Type u} [Preorder P] [Preorder Q]
    (u v : RegularOpenAlgebra P) :
    roLiftFst (Q := Q) (u ⊓ v) = roLiftFst u ⊓ roLiftFst v := by
  refine le_antisymm (le_inf ?_ ?_) (ro_le_iff_forall_toRegularOpen.mpr fun ⟨p, q⟩ h ↦ ?_)
  · exact ro_le_iff_forall_toRegularOpen.mpr fun ⟨p, q⟩ h ↦
      toRegularOpen_pair_le_roLiftFst_iff.mpr
        ((toRegularOpen_pair_le_roLiftFst_iff.mp h).trans inf_le_left)
  · exact ro_le_iff_forall_toRegularOpen.mpr fun ⟨p, q⟩ h ↦
      toRegularOpen_pair_le_roLiftFst_iff.mpr
        ((toRegularOpen_pair_le_roLiftFst_iff.mp h).trans inf_le_right)
  · rw [toRegularOpen_pair_le_roLiftFst_iff, le_inf_iff]
    exact ⟨toRegularOpen_pair_le_roLiftFst_iff.mp (h.trans inf_le_left),
      toRegularOpen_pair_le_roLiftFst_iff.mp (h.trans inf_le_right)⟩

private lemma roLiftFst_compl {P Q : Type u} [Preorder P] [Preorder Q]
    (u : RegularOpenAlgebra P) :
    roLiftFst (Q := Q) uᶜ = (roLiftFst u)ᶜ := by
  refine le_antisymm ?_ ?_ <;> refine ro_le_iff_forall_toRegularOpen.mpr fun ⟨p, q⟩ h ↦ ?_
  · rw [toRegularOpen_le_compl_iff]
    intro ⟨p', _⟩ hp' hle
    exact toRegularOpen_le_compl_iff.mp (toRegularOpen_pair_le_roLiftFst_iff.mp h)
      p' hp'.1 (toRegularOpen_pair_le_roLiftFst_iff.mp hle)
  · rw [toRegularOpen_pair_le_roLiftFst_iff, toRegularOpen_le_compl_iff]
    intro p' hp' hle
    exact toRegularOpen_le_compl_iff.mp h (p', q) ⟨hp', le_rfl⟩
      (toRegularOpen_pair_le_roLiftFst_iff.mpr hle)

private lemma roLiftFst_iInf {P Q : Type u} [Preorder P] [Preorder Q]
    {ι : Sort*} (f : ι → RegularOpenAlgebra P) :
    roLiftFst (Q := Q) (⨅ i, f i) = ⨅ i, roLiftFst (f i) := by
  refine le_antisymm (le_iInf fun i ↦ ro_le_iff_forall_toRegularOpen.mpr fun ⟨p, q⟩ h ↦ ?_)
    (ro_le_iff_forall_toRegularOpen.mpr fun ⟨p, q⟩ h ↦ ?_)
  · exact toRegularOpen_pair_le_roLiftFst_iff.mpr
      ((toRegularOpen_pair_le_roLiftFst_iff.mp h).trans (iInf_le f i))
  · rw [toRegularOpen_pair_le_roLiftFst_iff]
    exact le_iInf fun i ↦ toRegularOpen_pair_le_roLiftFst_iff.mp (h.trans (iInf_le _ i))

/-- `roLiftFst` preserves arbitrary suprema. -/
@[simp]
theorem roLiftFst_iSup {P Q : Type u} [Preorder P] [Preorder Q]
    {ι : Sort*} (f : ι → RegularOpenAlgebra P) :
    roLiftFst (Q := Q) (⨆ i, f i) = ⨆ i, roLiftFst (f i) := by
  have h1 : ⨆ i, f i = (⨅ i, (f i)ᶜ)ᶜ := by rw [← compl_iSup, compl_compl]
  have h2 : ⨆ i, roLiftFst (Q := Q) (f i) = (⨅ i, (roLiftFst (f i))ᶜ)ᶜ := by
    rw [← compl_iSup, compl_compl]
  rw [h1, h2, roLiftFst_compl, roLiftFst_iInf]
  simp_rw [roLiftFst_compl]

private lemma roLiftFst_himp {P Q : Type u} [Preorder P] [Preorder Q]
    (u v : RegularOpenAlgebra P) :
    roLiftFst (Q := Q) (u ⇨ v) = roLiftFst u ⇨ roLiftFst v := by
  rw [himp_eq, himp_eq, ← compl_compl (v ⊔ uᶜ), compl_sup, compl_compl,
    roLiftFst_compl, roLiftFst_inf, roLiftFst_compl, compl_inf, compl_compl]

/-- Compatibility bound between `(p₀, q)` and `roLiftFst (toRegularOpen p)`. -/
theorem toRegularOpen_pair_inf_roLiftFst_le {P Q : Type u} [Preorder P] [Preorder Q]
    (p p₀ : P) (q : Q) :
    toRegularOpen (p₀, q) ⊓ roLiftFst (toRegularOpen p) ≤ toRegularOpen (p, q) := by
  refine ro_le_iff_forall_toRegularOpen.mpr fun ⟨r, s⟩ h ↦ ?_
  rw [toRegularOpen_le_iff_mem]
  change (r, s) ∈ ((LowerSet.Iic (p, q))ᶜᶜ : LowerSet (P × Q))
  rw [LowerSet.mem_compl_compl_iff]
  intro ⟨r', s'⟩ hrs'
  have hrs1 : toRegularOpen (r', s') ≤ toRegularOpen (p₀, q) :=
    (toRegularOpen.monotone hrs').trans (h.trans inf_le_left)
  have hrs2 : toRegularOpen (r', s') ≤ roLiftFst (toRegularOpen p) :=
    (toRegularOpen.monotone hrs').trans (h.trans inf_le_right)
  rw [toRegularOpen_le_iff_mem] at hrs1
  change (r', s') ∈ ((LowerSet.Iic (p₀, q))ᶜᶜ : LowerSet (P × Q)) at hrs1
  obtain ⟨⟨r₁, s₁⟩, hr₁s₁, hr₁p₀, hs₁q⟩ :=
    LowerSet.mem_compl_compl_iff.mp hrs1 (r', s') le_rfl
  have hr₁_le : toRegularOpen r₁ ≤ toRegularOpen p :=
    (toRegularOpen.monotone hr₁s₁.1).trans (toRegularOpen_pair_le_roLiftFst_iff.mp hrs2)
  obtain ⟨r₂, hr₂r₁, hr₂p⟩ := compat_iff.mp (toRegularOpen_le_iff.mp hr₁_le r₁ le_rfl)
  exact ⟨(r₂, s₁), ⟨hr₂r₁.trans hr₁s₁.1, hr₁s₁.2⟩, ⟨hr₂p, hs₁q⟩⟩

/-- Lift of a `RegularOpenAlgebra P`-valued set to a `RegularOpenAlgebra (P × Q)`-valued set
along `roLiftFst`. -/
@[expose]
noncomputable def bvLiftFst {P Q : Type u} [Preorder P] [Preorder Q] :
    BVSet.{u, u} (RegularOpenAlgebra P) → BVSet.{u, u} (RegularOpenAlgebra (P × Q))
  | ⟨d, e, v⟩ => ⟨d, fun i ↦ bvLiftFst (e i), fun i ↦ roLiftFst (v i)⟩

@[simp]
theorem bvLiftFst_mk {P Q : Type u} [Preorder P] [Preorder Q]
    (d : Type u) (e : d → BVSet.{u, u} (RegularOpenAlgebra P))
    (v : d → RegularOpenAlgebra P) :
    bvLiftFst (Q := Q) ⟨d, e, v⟩ = ⟨d, fun i ↦ bvLiftFst (e i), fun i ↦ roLiftFst (v i)⟩ := rfl

@[simp]
theorem bvEq_bvLiftFst {P Q : Type u} [Preorder P] [Preorder Q]
    (x y : BVSet.{u, u} (RegularOpenAlgebra P)) :
    BVSet.bvEq (bvLiftFst (Q := Q) x) (bvLiftFst y) = roLiftFst (BVSet.bvEq x y) := by
  suffices h : ∀ m : Ordinal.{u}, ∀ x y : BVSet.{u, u} (RegularOpenAlgebra P),
      max (BVSet.rank x) (BVSet.rank y) = m →
      BVSet.bvEq (bvLiftFst (Q := Q) x) (bvLiftFst y) = roLiftFst (BVSet.bvEq x y) from
    h _ x y rfl
  intro m
  refine wellFounded_lt.induction
    (C := fun m ↦ ∀ x y : BVSet.{u, u} (RegularOpenAlgebra P),
      max (BVSet.rank x) (BVSet.rank y) = m →
      BVSet.bvEq (bvLiftFst (Q := Q) x) (bvLiftFst y) = roLiftFst (BVSet.bvEq x y))
    m fun m ih x y hm ↦ ?_
  cases x with | mk α f w => cases y with | mk β g r =>
  rw [bvLiftFst_mk, bvLiftFst_mk, BVSet.bvEq_mk, BVSet.bvEq_mk,
    roLiftFst_inf, roLiftFst_iInf, roLiftFst_iInf]
  have h1 : ∀ i : α,
      (roLiftFst (Q := Q) (w i) ⇨ ⨆ j : β, roLiftFst (r j) ⊓
        BVSet.bvEq (bvLiftFst (f i)) (bvLiftFst (g j))) =
      roLiftFst (w i ⇨ ⨆ j : β, r j ⊓ BVSet.bvEq (f i) (g j)) := fun i ↦ by
    rw [roLiftFst_himp, roLiftFst_iSup]
    congr 1; apply congrArg iSup; funext j
    rw [roLiftFst_inf]
    have hlt : max (BVSet.rank (f i)) (BVSet.rank (g j)) < m :=
      hm ▸ max_lt_max (BVSet.rank_elem_lt ⟨α, f, w⟩ i) (BVSet.rank_elem_lt ⟨β, g, r⟩ j)
    rw [ih _ hlt (f i) (g j) rfl]
  have h2 : ∀ j : β,
      (roLiftFst (Q := Q) (r j) ⇨ ⨆ i : α, roLiftFst (w i) ⊓
        BVSet.bvEq (bvLiftFst (f i)) (bvLiftFst (g j))) =
      roLiftFst (r j ⇨ ⨆ i : α, w i ⊓ BVSet.bvEq (f i) (g j)) := fun j ↦ by
    rw [roLiftFst_himp, roLiftFst_iSup]
    congr 1; apply congrArg iSup; funext i
    rw [roLiftFst_inf]
    have hlt : max (BVSet.rank (f i)) (BVSet.rank (g j)) < m :=
      hm ▸ max_lt_max (BVSet.rank_elem_lt ⟨α, f, w⟩ i) (BVSet.rank_elem_lt ⟨β, g, r⟩ j)
    rw [ih _ hlt (f i) (g j) rfl]
  simp_rw [h1, h2]

@[simp]
theorem bvMem_bvLiftFst {P Q : Type u} [Preorder P] [Preorder Q]
    (x y : BVSet.{u, u} (RegularOpenAlgebra P)) :
    BVSet.bvMem (bvLiftFst (Q := Q) x) (bvLiftFst y) = roLiftFst (BVSet.bvMem x y) := by
  cases y with | mk β g r =>
  rw [bvLiftFst_mk, BVSet.bvMem_mk, BVSet.bvMem_mk, roLiftFst_iSup]
  congr 1; funext j
  rw [roLiftFst_inf, bvEq_bvLiftFst]

@[simp]
theorem bvLiftFst_check {P Q : Type u} [Preorder P] [Preorder Q] (x : PSet.{u}) :
    bvLiftFst (Q := Q) (BVSet.check (B := RegularOpenAlgebra P) x) = BVSet.check x := by
  induction x with
  | mk α A ih =>
    rw [BVSet.check_mk (B := RegularOpenAlgebra P),
      BVSet.check_mk (B := RegularOpenAlgebra (P × Q)), bvLiftFst_mk]
    congr 1
    funext i; exact ih i

@[simp]
theorem bvLiftFst_checkZF {P Q : Type u} [Preorder P] [Preorder Q] (X : ZFSet.{u}) :
    bvLiftFst (Q := Q) (BVSet.checkZF (B := RegularOpenAlgebra P) X) = BVSet.checkZF X := by
  rw [BVSet.checkZF_def (B := RegularOpenAlgebra P),
    BVSet.checkZF_def (B := RegularOpenAlgebra (P × Q)), bvLiftFst_check]

private lemma bvLiftFst_pair {P Q : Type u} [Preorder P] [Preorder Q]
    (x y : BVSet.{u, u} (RegularOpenAlgebra P)) :
    bvLiftFst (Q := Q) (BVSet.pair x y) = BVSet.pair (bvLiftFst x) (bvLiftFst y) := by
  rw [BVSet.pair_def (B := RegularOpenAlgebra P),
    BVSet.pair_def (B := RegularOpenAlgebra (P × Q)), bvLiftFst_mk]
  congr 1
  funext b; cases b.down <;> rfl

@[simp]
theorem bvLiftFst_bvOPair {P Q : Type u} [Preorder P] [Preorder Q]
    (x y : BVSet.{u, u} (RegularOpenAlgebra P)) :
    bvLiftFst (Q := Q) (BVSet.bvOPair x y) = BVSet.bvOPair (bvLiftFst x) (bvLiftFst y) := by
  rw [BVSet.bvOPair_def (B := RegularOpenAlgebra P),
    BVSet.bvOPair_def (B := RegularOpenAlgebra (P × Q)),
    BVSet.singleton_def (B := RegularOpenAlgebra P),
    BVSet.singleton_def (B := RegularOpenAlgebra (P × Q)),
    bvLiftFst_pair, bvLiftFst_pair, bvLiftFst_pair]

end ProductEastonHelpers

end Forcing
