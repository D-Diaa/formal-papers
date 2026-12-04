module

public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import Mathlib.ModelTheory.Order

import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Special Structures, Cardinality-Bounded Saturated Extensions, and First-Order Reducts

This module develops special first-order structures and first-order reducts in ZFC without GCH:
cardinality-bounded $\lambda^+$-saturated elementary extensions
(`FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated_card_le`), special structures
(`FirstOrder.Language.IsSpecial`) and unconditional existence of special elementary extensions
(`FirstOrder.Language.exists_elementaryEmbedding_isSpecial_of_card_le`,
`FirstOrder.Language.exists_elementaryEmbedding_isSpecial_of_card_lt`,
`FirstOrder.Language.exists_elementaryEmbedding_isSpecial`), first-order reducts
(`FirstOrder.Language.FirstOrderReduct`) with term-eliminating formula translation and preservation
of speciality (`FirstOrder.Language.IsSpecial.reduct`), finite constant expansions
(`FirstOrder.Language.IsSpecial.withConstants`), and concrete positive/negative witnesses.

## Main declarations

- `FirstOrder.Language.IsLambdaSaturated.le_mk`,
  `FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated_card_le`: cardinality lower
  bound and cardinality-bounded $\lambda^+$-saturated elementary extensions.
- `FirstOrder.Language.IsSpecial`, `FirstOrder.Language.IsSaturated.isSpecial`,
  `FirstOrder.Language.Equiv.isSpecial_iff`, `FirstOrder.Language.IsSpecial.equiv`,
  `FirstOrder.Language.exists_elementaryEmbedding_isSpecial_of_card_le`,
  `FirstOrder.Language.exists_elementaryEmbedding_isSpecial_of_card_lt`,
  `FirstOrder.Language.exists_elementaryEmbedding_isSpecial`: special structures and existence.
- `FirstOrder.Language.FirstOrderReduct`, `FirstOrder.Language.FirstOrderReduct.IsFunctional`,
  `FirstOrder.Language.FirstOrderReduct.toStructure`,
  `FirstOrder.Language.FirstOrderReduct.translateBoundedFormula`,
  `FirstOrder.Language.FirstOrderReduct.realize_translateBoundedFormula`,
  `FirstOrder.Language.FirstOrderReduct.elementarySubstructure`,
  `FirstOrder.Language.IsLambdaSaturated.reduct`, `FirstOrder.Language.IsSpecial.reduct`:
  first-order reducts, formula translation, and preservation of saturation and speciality.
- `FirstOrder.Language.IsLambdaSaturated.withConstants_of_isExpansionOn`,
  `FirstOrder.Language.IsSpecial.withConstants_of_isExpansionOn`,
  `FirstOrder.Language.IsSpecial.withConstants`: finite constant expansions of special structures.
- `FirstOrder.Language.not_isSpecial_constantsOn_of_infinite`,
  `FirstOrder.Language.orderDualReduct`,
  `FirstOrder.Language.exists_special_order_and_dual_reduct`: concrete witnesses.
-/

@[expose] public section

open Cardinal FirstOrder Order Set

namespace FirstOrder.Language

section CardinalityBoundedSaturation

/- Explicit universes `u`, `v`, and `w` allow `L : Language.{u, v}` and `M : Type w` to vary
independently while keeping cardinality-bounded extensions inside `Type w`. -/
universe u v w

variable {L : Language.{u, v}}

private lemma isFinitelySatisfiableOver_image_of_realize
    {L₁ L₂ : Language} {M : Type*} (s₁ : L₁.Structure M) (s₂ : L₂.Structure M)
    {I₁ I₂ : Type*} {a₁ : I₁ → M} {a₂ : I₂ → M} {p : Set (L₁.Formula (I₁ ⊕ Unit))}
    (f : L₁.Formula (I₁ ⊕ Unit) → L₂.Formula (I₂ ⊕ Unit))
    (hreal : ∀ (φ : L₁.Formula (I₁ ⊕ Unit)) (m : M),
      @Formula.Realize L₂ M s₂ _ (f φ) (Sum.elim a₂ (fun _ : Unit ↦ m)) ↔
        @Formula.Realize L₁ M s₁ _ φ (Sum.elim a₁ (fun _ : Unit ↦ m)))
    (hp : @IsFinitelySatisfiableOver L₁ M s₁ _ _ a₁ p) :
    @IsFinitelySatisfiableOver L₂ M s₂ _ _ a₂ (f '' p) := by
  let _ : L₂.Structure M := s₂
  rw [isFinitelySatisfiableOver_iff]; intro s hs; classical
  have hpre : ∀ ψ : s, ∃ φ ∈ p, f φ = ψ.1 := fun ψ ↦ hs ψ.2
  let s₀ : Finset (L₁.Formula (I₁ ⊕ Unit)) := s.attach.image fun ψ ↦ Classical.choose (hpre ψ)
  have hs₀ : (↑s₀ : Set (L₁.Formula (I₁ ⊕ Unit))) ⊆ p := fun _ hφ ↦ by
    rcases Finset.mem_image.mp hφ with ⟨ψ, -, rfl⟩; exact (Classical.choose_spec (hpre ψ)).1
  obtain ⟨x, hx⟩ := hp s₀ hs₀
  refine ⟨x, fun ψ hψ ↦ ?_⟩
  have hmem : Classical.choose (hpre ⟨ψ, hψ⟩) ∈ s₀ :=
    Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩
  have heq : f (Classical.choose (hpre ⟨ψ, hψ⟩)) = ψ := (Classical.choose_spec (hpre ⟨ψ, hψ⟩)).2
  have hxc : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
  rw [← heq, hxc, hreal]; exact hxc ▸ hx _ hmem

/-- Every infinite $\kappa$-saturated $L$-structure $M$ satisfies $\kappa \le \#M$. -/
theorem IsLambdaSaturated.le_mk {M : Type w} [L.Structure M] [Infinite M] {κ : Cardinal.{w}}
    (hsat : L.IsLambdaSaturated M κ) : κ ≤ #M := by
  by_contra hlt; push Not at hlt
  let f : M → L.Formula (M ⊕ Unit) := fun m ↦
    ((Term.var (Sum.inl (Sum.inr ())) : L.Term ((M ⊕ Unit) ⊕ Fin 0)).bdEqual
      (Term.var (Sum.inl (Sum.inl m)))).not
  have hreal : ∀ (m c : M), (f m).Realize (Sum.elim id (fun _ : Unit ↦ c)) ↔ c ≠ m :=
    fun _ _ ↦ by simp [f, Formula.Realize]
  have hp : L.IsFinitelySatisfiableOver (id : M → M) (range f) := by
    rw [isFinitelySatisfiableOver_iff]; intro s hs; classical
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      (s.attach.image fun x ↦ Classical.choose (hs x.2))
    refine ⟨fun _ : Unit ↦ c, fun φ hφ ↦ ?_⟩
    rw [← Classical.choose_spec (hs hφ), hreal]
    exact fun heq ↦ hc (heq ▸ Finset.mem_image.mpr ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨c, hc⟩ :=
    (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hlt id (range f) hp
  exact ((hreal c c).mp (hc (f c) (mem_range_self c))) rfl

private lemma isLambdaSaturated_of_equiv_lift {M : Type w} {N : Type (max u v w)}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {κ : Cardinal.{w}}
    (hN : L.IsLambdaSaturated N (Cardinal.lift.{max u v} κ)) :
    L.IsLambdaSaturated M κ := by
  rw [isLambdaSaturated_iff_forall_isFinitelySatisfiableOver] at hN ⊢
  intro I hI a p hp
  let eI : I ≃ ULift.{max u v} I := _root_.Equiv.ulift.symm
  have hI' : #(ULift.{max u v} I) < Cardinal.lift.{max u v} κ :=
    Cardinal.mk_uLift I ▸ Cardinal.lift_lt.mpr hI
  have hp' : L.IsFinitelySatisfiableOver (e ∘ (a ∘ eI.symm))
      (Formula.relabel (Sum.map eI id) '' p) :=
    (e.toElementaryEmbedding.isFinitelySatisfiableOver_unit_comp_iff _ _).mpr
      (hp.image_relabel eI (_root_.Equiv.refl Unit))
  obtain ⟨c', hc'⟩ := hN hI' (e ∘ (a ∘ eI.symm)) _ hp'
  refine ⟨e.symm c', fun φ hφ ↦ ?_⟩
  have hreal := hc' (φ.relabel (Sum.map eI id)) ⟨φ, hφ, rfl⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at hreal
  have hcomp : Sum.elim ((e ∘ (a ∘ eI.symm)) ∘ eI) (fun _ : Unit ↦ c') =
      e.toElementaryEmbedding ∘ Sum.elim a (fun _ : Unit ↦ e.symm c') := by
    ext (i | _) <;> simp [eI]
  rw [hcomp] at hreal; exact (e.toElementaryEmbedding.map_formula φ _).mp hreal

private lemma exists_mem_of_monotone_fin {ι α : Type*} [LinearOrder ι] [Nonempty ι]
    (S : ι → Set α) (hmono : ∀ {i j}, i ≤ j → S i ⊆ S j)
    {n : ℕ} (x : Fin n → ⋃ i, S i) : ∃ i : ι, ∀ k : Fin n, (x k : α) ∈ S i := by
  classical
  have hex : ∀ k : Fin n, ∃ i : ι, (x k : α) ∈ S i := fun k ↦ mem_iUnion.mp (x k).2
  by_cases hn : n = 0
  · subst hn; exact ⟨Classical.arbitrary ι, fun k ↦ k.elim0⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.sup' hne fun k ↦ Classical.choose (hex k), fun k ↦
      hmono (Finset.le_sup' (fun j ↦ Classical.choose (hex j)) (Finset.mem_univ k))
        (Classical.choose_spec (hex k))⟩

private def iUnionElementarySubstructure {K : Type*} [L.Structure K]
    {ι : Type*} [LinearOrder ι] [Nonempty ι] (S : ι → L.ElementarySubstructure K)
    (hmono : ∀ {i j}, i ≤ j → (S i : Set K) ⊆ (S j : Set K)) : L.ElementarySubstructure K :=
  let U : L.Substructure K :=
    { carrier := ⋃ i, (S i : Set K)
      fun_mem := fun {_} f x hx ↦ by
        obtain ⟨i, hi⟩ := exists_mem_of_monotone_fin (fun j ↦ (S j : Set K)) hmono
          (fun k ↦ ⟨x k, hx k⟩)
        exact mem_iUnion.mpr ⟨i, (S i).toSubstructure.fun_mem f x hi⟩ }
  U.toElementarySubstructure fun n φ x a hφ ↦ by
    obtain ⟨i, hi⟩ := exists_mem_of_monotone_fin (fun j ↦ (S j : Set K)) hmono x
    let x' : Fin n → S i := fun k ↦ ⟨(x k : K), hi k⟩
    have hmapEx := (S i).subtype.map_boundedFormula φ.ex default x'
    rw [Unique.eq_default ((S i).subtype ∘ default)] at hmapEx
    obtain ⟨b, hb⟩ :=
      BoundedFormula.realize_ex.mp (hmapEx.mp (BoundedFormula.realize_ex.mpr ⟨a, hφ⟩))
    refine ⟨⟨b.1, mem_iUnion.mpr ⟨i, b.2⟩⟩, ?_⟩
    have hmap := (S i).subtype.map_boundedFormula φ default (Fin.snoc x' b)
    rw [Unique.eq_default ((S i).subtype ∘ default)] at hmap
    have hsnoc : (S i).subtype ∘ Fin.snoc x' b = Fin.snoc (Subtype.val ∘ x) (b : K) := by
      ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [x']
    rw [hsnoc] at hmap; exact hmap.mpr hb

private lemma card_formula_le_of_card_le {α : Type (max u v w)} {lam' : Cardinal.{max u v w}}
    (hinf : ℵ₀ ≤ lam') (hα : #α ≤ lam') (hL : Cardinal.lift.{w} L.card ≤ lam') :
    #(L.Formula α) ≤ lam' := by
  have hinj : #(L.Formula α) ≤ #(Σ n, L.BoundedFormula α n) :=
    Cardinal.mk_le_of_injective (f := fun φ : L.Formula α ↦ (⟨0, φ⟩ : Σ n, L.BoundedFormula α n))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  refine hinj.trans (BoundedFormula.card_le.trans ?_)
  rw [Cardinal.lift_id'.{max u v, max u v w}, Cardinal.lift_umax.{max u v, w}]
  exact max_le hinf ((add_le_add hα hL).trans (Cardinal.add_eq_self hinf).le)

private lemma card_skolem_closure_le {K : Type (max u v w)} [L.Structure K] [Nonempty K]
    {μ' : Cardinal.{max u v w}} (hinf : ℵ₀ ≤ μ') (hL : Cardinal.lift.{w} L.card ≤ μ')
    {s : Set K} (hs : #s ≤ μ') :
    #((Substructure.closure (L.sum L.skolem₁) s).elementarySkolem₁Reduct : Set K) ≤ μ' := by
  have hcl := Substructure.lift_card_closure_le (L := L.sum L.skolem₁) (s := s)
  rw [Cardinal.lift_id'.{max u v, max u v w}, Cardinal.lift_id'.{max u v, max u v w}] at hcl
  have hfun : Cardinal.lift.{max u v w} #(Σ n, (L.sum L.skolem₁).Functions n) ≤ μ' := by
    rw [Cardinal.lift_umax.{max u v, w}]
    refine (Cardinal.lift_le.{w}.mpr (card_functions_sum_skolem₁_le (L := L))).trans ?_
    rw [Cardinal.lift_max, Cardinal.lift_aleph0]; exact max_le hinf hL
  change #(Substructure.closure (L.sum L.skolem₁) s) ≤ μ'
  exact hcl.trans (max_le hinf ((add_le_add hs hfun).trans (Cardinal.add_eq_self hinf).le))

private lemma exists_skolem_one_step_substructure
    {Big : Type (max u v w)} [L.Structure Big] [Nonempty Big]
    {lam' μ' : Cardinal.{max u v w}}
    (hlam_inf : ℵ₀ ≤ lam') (hL : Cardinal.lift.{w} L.card ≤ lam')
    (hlam_le : lam' ≤ μ') (hpow : μ' ^ lam' ≤ μ') (htwo : 2 ^ lam' ≤ μ')
    (hBig : L.IsLambdaSaturated Big (Order.succ lam'))
    (A : L.ElementarySubstructure Big) (hA_ne : Nonempty A) (hA_card : #(A : Set Big) ≤ μ') :
    ∃ A' : L.ElementarySubstructure Big,
      (A : Set Big) ⊆ (A' : Set Big) ∧ #(A' : Set Big) ≤ μ' ∧
      ∀ ⦃I : Type (max u v w)⦄, #I < Order.succ lam' →
        ∀ (a : I → A) (p : Set (L.Formula (I ⊕ Unit))),
          L.IsFinitelySatisfiableOver a p →
          ∃ c : A', ∀ φ ∈ p,
            φ.Realize (Sum.elim (A.subtype ∘ a) (fun _ : Unit ↦ (c : Big))) := by
  classical
  let J := lam'.ord.ToType; have hJ : #J = lam' := Cardinal.mk_ord_toType lam'
  let PType := { q : (J → A) × Set (L.Formula (J ⊕ Unit)) // L.IsFinitelySatisfiableOver q.1 q.2 }
  have hex : ∀ q : PType, ∃ c : Big,
      ∀ φ ∈ q.1.2, φ.Realize (Sum.elim (A.subtype ∘ q.1.1) (fun _ : Unit ↦ c)) := fun q ↦
    (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hBig) (hJ ▸ Order.lt_succ lam') _ _
      ((A.subtype.isFinitelySatisfiableOver_unit_comp_iff q.1.1 q.1.2).mpr q.2)
  let wit : PType → Big := fun q ↦ Classical.choose (hex q)
  let W : Set Big := (A : Set Big) ∪ range wit
  have hform : #(L.Formula (J ⊕ Unit)) ≤ lam' := card_formula_le_of_card_le hlam_inf (by
    rw [Cardinal.mk_sum, hJ, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id']
    exact (add_le_add le_rfl (Cardinal.one_le_aleph0.trans hlam_inf)).trans
      (Cardinal.add_eq_self hlam_inf).le) hL
  have hPType : #PType ≤ μ' := (Cardinal.mk_subtype_le _).trans <| by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_arrow,
      Cardinal.lift_id, Cardinal.lift_id, hJ, Cardinal.mk_set]
    exact (mul_le_mul' ((Cardinal.power_le_power_right hA_card).trans hpow)
      ((Cardinal.power_le_power_left (by norm_num) hform).trans htwo)).trans
      (Cardinal.mul_eq_self (hlam_inf.trans hlam_le)).le
  have hW : #W ≤ μ' := (Cardinal.mk_union_le _ _).trans
    ((add_le_add hA_card (Cardinal.mk_range_le.trans hPType)).trans
      (Cardinal.add_eq_self (hlam_inf.trans hlam_le)).le)
  let A' : L.ElementarySubstructure Big :=
    (Substructure.closure (L.sum L.skolem₁) W).elementarySkolem₁Reduct
  have hW_sub : W ⊆ (A' : Set Big) := Substructure.subset_closure
  refine ⟨A', subset_union_left.trans hW_sub,
    card_skolem_closure_le (hlam_inf.trans hlam_le) (hL.trans hlam_le) hW, ?_⟩
  intro I hI a p hp
  obtain ⟨ι⟩ := (Cardinal.le_def I J).mp (hJ.symm ▸ Order.lt_succ_iff.mp hI); obtain ⟨a₀⟩ := hA_ne
  let a' : J → A := Function.extend ι a (fun _ ↦ a₀)
  have ha'_comp : a' ∘ ι = a := funext fun i ↦ ι.injective.extend_apply a (fun _ ↦ a₀) i
  let q : PType := ⟨(a', Formula.relabel (Sum.map ι id) '' p),
    isFinitelySatisfiableOver_image_of_realize inferInstance inferInstance
      (Formula.relabel (Sum.map ι id))
      (fun _ _ ↦ by rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, ha'_comp]) hp⟩
  refine ⟨⟨wit q, hW_sub (Or.inr (mem_range_self q))⟩, fun φ hφ ↦ ?_⟩
  have hreal := Classical.choose_spec (hex q) (Formula.relabel (Sum.map ι id) φ) ⟨φ, hφ, rfl⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at hreal
  have hcomp : (A.subtype ∘ a') ∘ ι = A.subtype ∘ a := funext fun i ↦
    congrArg A.subtype (congrFun ha'_comp i)
  rwa [hcomp] at hreal

private lemma mk_iUnion_le_of_card_le.{u₀, w₀} {ι : Type w₀} {K : Type (max u₀ w₀)}
    {μ' : Cardinal.{max u₀ w₀}} (hμ'_inf : ℵ₀ ≤ μ') (hι : Cardinal.lift.{u₀} #ι ≤ μ')
    (f : ι → Set K) (hf : ∀ i, #(f i) ≤ μ') : #(⋃ i, f i) ≤ μ' := by
  have h1 := Cardinal.mk_iUnion_le_lift f
  rw [Cardinal.lift_id'.{w₀, max u₀ w₀}, Cardinal.lift_umax.{w₀, u₀}] at h1
  exact h1.trans ((mul_le_mul' hι (ciSup_le' fun i ↦ by
    rw [Cardinal.lift_id'.{w₀, max u₀ w₀}]; exact hf i)).trans (Cardinal.mul_eq_self hμ'_inf).le)

private lemma shrink_elementarySubstructure_card_le {L : Language.{u, v}} {M : Type w}
    {Big : Type (max u v w)} [L.Structure M] [L.Structure Big] (e : M ↪ₑ[L] Big)
    (S : L.ElementarySubstructure Big) (hrange : range e ⊆ (S : Set Big))
    {κ μ : Cardinal.{w}} (hS_card : #S ≤ Cardinal.lift.{max u v} μ)
    (hS_sat : L.IsLambdaSaturated S (Cardinal.lift.{max u v} κ)) :
    ∃ (N : Type w) (_ : L.Structure N) (_ : M ↪ₑ[L] N), L.IsLambdaSaturated N κ ∧ #N ≤ μ := by
  have hsmall : Small.{w} S := by
    obtain ⟨g⟩ := (Cardinal.le_def S (ULift.{max u v} μ.ord.ToType)).mp
      (by simpa [Cardinal.mk_uLift, Cardinal.mk_ord_toType] using hS_card)
    exact small_of_injective fun _ _ hxy ↦ g.injective (ULift.ext hxy)
  let N : Type w := Shrink.{w} S; let eShrink : S ≃ N := equivShrink S
  let sN : L.Structure N := eShrink.inducedStructure
  let eqv : @Language.Equiv L S N _ sN := eShrink.inducedStructureEquiv
  let e_M_S : M ↪ₑ[L] S := ⟨fun m ↦ ⟨e m, hrange (mem_range_self m)⟩,
    fun _ φ x ↦ (S.subtype.map_formula φ _).symm.trans (e.map_formula φ x)⟩
  let f : @ElementaryEmbedding L M N _ sN := @ElementaryEmbedding.comp L M S N _ _ sN
    (@Language.Equiv.toElementaryEmbedding L S N _ sN eqv) e_M_S
  have hN_card : #N ≤ μ := by
    rw [← Cardinal.lift_le.{max u v}]
    have hmk := Cardinal.lift_mk_eq'.mpr ⟨eShrink.symm⟩
    rw [Cardinal.lift_id'.{w, max u v w}, Cardinal.lift_umax.{w, max u v}] at hmk
    exact hmk.symm ▸ hS_card
  exact ⟨N, sN, f, @isLambdaSaturated_of_equiv_lift L N S sN _ eqv.symm κ hS_sat, hN_card⟩

private lemma exists_elementaryEmbedding_isLambdaSaturated_card_le_infinite
    (L : Language.{u, v}) (M : Type w) [L.Structure M] [Infinite M] (lam : Cardinal.{w})
    (hinf : ℵ₀ ≤ lam) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} lam) :
    ∃ (N : Type w) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N (Order.succ lam) ∧ #N ≤ #M ^ lam := by
  classical
  let κ : Cardinal.{w} := Order.succ lam; let μ : Cardinal.{w} := #M ^ lam
  let lam' : Cardinal.{max u v w} := Cardinal.lift.{max u v} lam
  let κ' : Cardinal.{max u v w} := Cardinal.lift.{max u v} κ
  let μ' : Cardinal.{max u v w} := Cardinal.lift.{max u v} μ
  have hκ'_eq : κ' = Order.succ lam' := Cardinal.lift_succ lam
  have hlam'_inf : ℵ₀ ≤ lam' := by simpa [lam'] using Cardinal.lift_le.{max u v}.mpr hinf
  have htwo_le_μ : 2 ^ lam ≤ μ :=
    Cardinal.power_le_power_right (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk M))
  have hκ_le_μ : κ ≤ μ := (Order.succ_le_of_lt (Cardinal.cantor lam)).trans htwo_le_μ
  have hlam_le_μ : lam ≤ μ := (Order.le_succ lam).trans hκ_le_μ
  have hM_le_μ : #M ≤ μ := Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hinf)
  have hμ'_inf : ℵ₀ ≤ μ' := by
    simpa [μ'] using Cardinal.lift_le.{max u v}.mpr (hinf.trans hlam_le_μ)
  have hlam'_le_μ' : lam' ≤ μ' := Cardinal.lift_le.{max u v}.mpr hlam_le_μ
  have hκ'_le_μ' : κ' ≤ μ' := Cardinal.lift_le.{max u v}.mpr hκ_le_μ
  have hμ'_pow : μ' ^ lam' ≤ μ' := by
    rw [← Cardinal.lift_power, ← Cardinal.power_mul, Cardinal.mul_eq_self hinf]
  have htwo'_le_μ' : (2 : Cardinal.{max u v w}) ^ lam' ≤ μ' := by
    simpa [lam', μ'] using Cardinal.lift_le.{max u v}.mpr htwo_le_μ
  obtain ⟨Big, _, e, hBig⟩ := L.exists_elementaryEmbedding_isLambdaSaturated M κ'
  have _ : Nonempty Big := e.nonempty_iff.mpr inferInstance
  let ι : Type w := κ.ord.ToType; have hι_card : #ι = κ := Cardinal.mk_ord_toType κ
  have hcof : Order.cof ι = κ := by rw [Ordinal.cof_toType, (Cardinal.isRegular_succ hinf).cof_ord]
  have _ : Nonempty ι := Order.cof_ne_zero_iff.mp <| by
    rw [hcof]; exact (Cardinal.aleph0_pos.trans_le (hinf.trans (Order.le_succ lam))).ne'
  have hstep := fun A hne hcard ↦ exists_skolem_one_step_substructure hlam'_inf hL hlam'_le_μ'
    hμ'_pow htwo'_le_μ' (hκ'_eq ▸ hBig) A hne hcard
  let buildB : ∀ (α : ι), (∀ β < α, L.ElementarySubstructure Big) →
      L.ElementarySubstructure Big := fun α f ↦
    (Substructure.closure (L.sum L.skolem₁)
      (range e ∪ ⋃ β : { β : ι // β < α }, (f β.1 β.2 : Set Big))).elementarySkolem₁Reduct
  let S : ι → L.ElementarySubstructure Big := WellFoundedLT.fix fun α f ↦
    let B := buildB α f
    if h : Nonempty B ∧ #(B : Set Big) ≤ μ' then Classical.choose (hstep B h.1 h.2) else B
  have hS_eq : ∀ α : ι, S α = let B := buildB α (fun β _ ↦ S β);
      if h : Nonempty B ∧ #(B : Set Big) ≤ μ' then Classical.choose (hstep B h.1 h.2) else B :=
    fun α ↦ WellFoundedLT.fix_eq _ α
  have hrange_B : ∀ α : ι, range e ⊆ (buildB α (fun β _ ↦ S β) : Set Big) := fun _ ↦
    subset_union_left.trans Substructure.subset_closure
  have hB_ne : ∀ α : ι, Nonempty (buildB α (fun β _ ↦ S β)) := fun α ↦
    ⟨⟨e (Classical.arbitrary M), hrange_B α (mem_range_self _)⟩⟩
  have hB_card_and_S : ∀ α : ι,
      #(buildB α (fun β _ ↦ S β) : Set Big) ≤ μ' ∧ #(S α : Set Big) ≤ μ' := fun α ↦ by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hr : #(range e) ≤ μ' := by
        have hre := Cardinal.mk_range_eq_of_injective e.injective
        rw [Cardinal.lift_id'.{w, max u v w}, Cardinal.lift_umax.{w, max u v}] at hre
        exact hre.symm ▸ Cardinal.lift_le.{max u v}.mpr hM_le_μ
      have hu : #(⋃ β : { β : ι // β < α }, (S β.1 : Set Big)) ≤ μ' :=
        mk_iUnion_le_of_card_le hμ'_inf
          ((Cardinal.lift_le.{max u v}.mpr ((Cardinal.mk_subtype_le _).trans_eq hι_card)).trans
            hκ'_le_μ') (fun β ↦ (S β.1 : Set Big)) fun β ↦ (ih β.1 β.2).2
      have hB : #(buildB α (fun β _ ↦ S β) : Set Big) ≤ μ' :=
        card_skolem_closure_le hμ'_inf (hL.trans hlam'_le_μ')
          ((Cardinal.mk_union_le (range e) _).trans
            ((add_le_add hr hu).trans (Cardinal.add_eq_self hμ'_inf).le))
      refine ⟨hB, ?_⟩
      rw [hS_eq α]; simp only [hB_ne α, hB, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hstep _ (hB_ne α) hB)).2.1
  have hB_sub_S : ∀ α : ι, (buildB α (fun β _ ↦ S β) : Set Big) ⊆ (S α : Set Big) := fun α ↦ by
    rw [hS_eq α]; simp only [hB_ne α, (hB_card_and_S α).1, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hstep _ (hB_ne α) (hB_card_and_S α).1)).1
  have hmono : ∀ {α β : ι}, α ≤ β → (S α : Set Big) ⊆ (S β : Set Big) := fun {α β} hαβ ↦
    (eq_or_lt_of_le hαβ).elim (fun h ↦ h ▸ Subset.rfl) fun hlt ↦
      ((subset_iUnion (fun γ : { γ : ι // γ < β } ↦ (S γ.1 : Set Big)) ⟨α, hlt⟩).trans
        subset_union_right).trans (Substructure.subset_closure.trans (hB_sub_S β))
  let S_lim : L.ElementarySubstructure Big := iUnionElementarySubstructure S hmono
  have hrange_lim : range e ⊆ (S_lim : Set Big) :=
    (hrange_B (Classical.arbitrary ι)).trans ((hB_sub_S _).trans
      (subset_iUnion (fun α : ι ↦ (S α : Set Big)) _))
  have hSlim_card : #S_lim ≤ μ' := mk_iUnion_le_of_card_le hμ'_inf (hι_card.symm ▸ hκ'_le_μ')
    (fun α ↦ (S α : Set Big)) fun α ↦ (hB_card_and_S α).2
  have hSlim_sat : L.IsLambdaSaturated S_lim κ' := by
    rw [hκ'_eq, isLambdaSaturated_iff_forall_isFinitelySatisfiableOver]
    intro I hI a p hp
    have hex_i : ∀ i : I, ∃ α : ι, (a i : Big) ∈ (S α : Set Big) := fun i ↦ mem_iUnion.mp (a i).2
    let idx : I → ι := fun i ↦ Classical.choose (hex_i i)
    have hr_lt : #(range idx) < κ := by
      have hr_le : Cardinal.lift.{max u v w} #(range idx) ≤ Cardinal.lift.{w} #I :=
        Cardinal.mk_range_le_lift
      rw [Cardinal.lift_id'.{w, max u v w}, Cardinal.lift_umax.{w, max u v}] at hr_le
      exact Cardinal.lift_lt.mp (hr_le.trans_lt (by change #I < κ'; rwa [hκ'_eq]))
    have hnot_cof : ¬ IsCofinal (range idx) := fun hc ↦ not_lt_of_ge (hcof ▸ Order.cof_le hc) hr_lt
    dsimp only [IsCofinal] at hnot_cof; push Not at hnot_cof; obtain ⟨α₀, hα₀⟩ := hnot_cof
    let B₀ := buildB α₀ (fun β _ ↦ S β)
    let aB : I → B₀ := fun i ↦ ⟨(a i : Big), Substructure.subset_closure (Or.inr
      (mem_iUnion.mpr ⟨⟨idx i, hα₀ _ (mem_range_self i)⟩, Classical.choose_spec (hex_i i)⟩))⟩
    obtain ⟨c₀, hc₀⟩ := (Classical.choose_spec (hstep B₀ (hB_ne α₀) (hB_card_and_S α₀).1)).2.2 hI
      aB p ((B₀.subtype.isFinitelySatisfiableOver_unit_comp_iff aB p).mp
        ((S_lim.subtype.isFinitelySatisfiableOver_unit_comp_iff a p).mpr hp))
    have hc₀_mem : (c₀ : Big) ∈ (S_lim : Set Big) := mem_iUnion.mpr ⟨α₀,
      (congrArg SetLike.coe ((hS_eq α₀).trans
        (dite_eq_left ⟨hB_ne α₀, (hB_card_and_S α₀).1⟩))).symm.subset c₀.2⟩
    refine ⟨⟨(c₀ : Big), hc₀_mem⟩, fun φ hφ ↦ ?_⟩
    have hreal := hc₀ φ hφ
    have hsum_eq : Sum.elim (B₀.subtype ∘ aB) (fun _ : Unit ↦ (c₀ : Big)) =
        S_lim.subtype ∘ Sum.elim a (fun _ : Unit ↦ ⟨(c₀ : Big), hc₀_mem⟩) := by ext (_ | _) <;> rfl
    rw [hsum_eq] at hreal; exact (S_lim.subtype.map_formula φ _).mp hreal
  exact shrink_elementarySubstructure_card_le e S_lim hrange_lim hSlim_card hSlim_sat

/-- **Cardinality-Bounded $\lambda^+$-Saturated Elementary Extension**: For every first-order
language $L$, $L$-structure $M$ in universe $w$, and infinite cardinal $\lambda$ in universe $w$
satisfying $|L| \le \lambda$, there exists a $\lambda^+$-saturated elementary extension
$e : M \hookrightarrow_e N$ in the same universe $w$ with $\#N \le (\#M)^\lambda$. -/
theorem exists_elementaryEmbedding_isLambdaSaturated_card_le
    (L : Language.{u, v}) (M : Type w) [L.Structure M] (lam : Cardinal.{w})
    (hinf : ℵ₀ ≤ lam) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} lam) :
    ∃ (N : Type w) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N (Order.succ lam) ∧ #N ≤ #M ^ lam := by
  rcases finite_or_infinite M with _ | _
  · exact ⟨M, inferInstance, ElementaryEmbedding.refl L M,
      IsLambdaSaturated.of_finite (Order.succ lam),
      Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hinf)⟩
  · exact exists_elementaryEmbedding_isLambdaSaturated_card_le_infinite L M lam hinf hL

end CardinalityBoundedSaturation

section SpecialStructures

universe u v w
variable {L : Language.{u, v}}

variable (L) in
/-- An $L$-structure $M$ is *special* (`FirstOrder.Language.IsSpecial`) if $M$ is infinite and
admits a monotone chain $(B_\lambda)_{\lambda < \#M}$ of elementary substructures of $M$ whose
union is $M$ and where each $B_\lambda$ is $\lambda^+$-saturated. -/
def IsSpecial (M : Type w) [L.Structure M] : Prop :=
  Infinite M ∧
    ∃ B : { lam : Cardinal.{w} // lam < #M } → L.ElementarySubstructure M,
      (∀ lam₁ lam₂, lam₁.1 ≤ lam₂.1 → (B lam₁ : Set M) ⊆ (B lam₂ : Set M)) ∧
      (∀ x : M, ∃ lam, x ∈ B lam) ∧
      (∀ lam, L.IsLambdaSaturated (B lam) (Order.succ lam.1))

variable (L) in
/-- Definitional unfolding of `FirstOrder.Language.IsSpecial`. -/
lemma isSpecial_def (M : Type w) [L.Structure M] :
    L.IsSpecial M =
      (Infinite M ∧ ∃ B : { lam : Cardinal.{w} // lam < #M } → L.ElementarySubstructure M,
        (∀ lam₁ lam₂, lam₁.1 ≤ lam₂.1 → (B lam₁ : Set M) ⊆ (B lam₂ : Set M)) ∧
        (∀ x : M, ∃ lam, x ∈ B lam) ∧ (∀ lam, L.IsLambdaSaturated (B lam) (Order.succ lam.1))) :=
  rfl

/-- Unfolding characterization of `FirstOrder.Language.IsSpecial`. -/
@[grind =] theorem isSpecial_iff {M : Type w} [L.Structure M] :
    L.IsSpecial M ↔
      Infinite M ∧ ∃ B : { lam : Cardinal.{w} // lam < #M } → L.ElementarySubstructure M,
        (∀ lam₁ lam₂, lam₁.1 ≤ lam₂.1 → (B lam₁ : Set M) ⊆ (B lam₂ : Set M)) ∧
        (∀ x : M, ∃ lam, x ∈ B lam) ∧ (∀ lam, L.IsLambdaSaturated (B lam) (Order.succ lam.1)) :=
  Iff.rfl

/-- Every special $L$-structure is infinite. -/
theorem IsSpecial.infinite {M : Type w} [L.Structure M] (h : L.IsSpecial M) : Infinite M := h.1

/-- No finite $L$-structure is special. -/
theorem not_isSpecial_of_finite {M : Type w} [L.Structure M] [Finite M] : ¬ L.IsSpecial M :=
  fun h ↦ not_finite_iff_infinite.mpr h.infinite ‹Finite M›

/-- Every infinite saturated $L$-structure is special (via the constant chain $B_\lambda = M$). -/
theorem IsSaturated.isSpecial {M : Type w} [L.Structure M] [Infinite M] (h : L.IsSaturated M) :
    L.IsSpecial M :=
  ⟨inferInstance, fun _ ↦ ⊤, fun _ _ _ ↦ Subset.rfl,
    fun x ↦ ⟨⟨0, Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk M)⟩,
      ElementarySubstructure.mem_top x⟩,
    fun lam ↦ (Substructure.topEquiv (L := L) (M := M)).isLambdaSaturated_iff.mpr
      ((isSaturated_iff.mp h).mono (Order.succ_le_of_lt lam.2))⟩

private def mapSubstructure {M P : Type w} [L.Structure M] [L.Structure P]
    (e : M ≃[L] P) (S : L.ElementarySubstructure M) : L.Substructure P where
  carrier := e '' (S : Set M)
  fun_mem {n} f x hx := by
    have hpre : ∀ i : Fin n, e.symm (x i) ∈ S := fun i ↦ by
      rcases hx i with ⟨y, hy, hyx⟩; simpa [← hyx] using hy
    refine ⟨Structure.funMap f (fun i ↦ e.symm (x i)), S.toSubstructure.fun_mem f _ hpre, ?_⟩
    rw [HomClass.map_fun]; congr 1; ext i; exact e.apply_symm_apply (x i)

private def mapSubstructureEquiv {M P : Type w} [L.Structure M] [L.Structure P]
    (e : M ≃[L] P) (S : L.ElementarySubstructure M) : S ≃[L] mapSubstructure e S where
  toFun s := ⟨e s.1, mem_image_of_mem e s.2⟩
  invFun t := ⟨e.symm t.1, by rcases t.2 with ⟨s, hs, hst⟩; simpa [← hst] using hs⟩
  left_inv s := Subtype.ext (e.symm_apply_apply s.1)
  right_inv t := Subtype.ext (e.apply_symm_apply t.1)
  map_fun' f _ := Subtype.ext (e.map_fun f _)
  map_rel' r _ := e.map_rel r _

private def mapElementarySubstructure {M P : Type w} [L.Structure M] [L.Structure P]
    (e : M ≃[L] P) (S : L.ElementarySubstructure M) : L.ElementarySubstructure P :=
  ⟨mapSubstructure e S, fun {_} φ x ↦ by
    let eqv := mapSubstructureEquiv e S
    have h3 := e.toElementaryEmbedding.map_formula φ (Subtype.val ∘ (eqv.symm ∘ x))
    have hcomp : e.toElementaryEmbedding ∘ (Subtype.val ∘ (eqv.symm ∘ x)) = Subtype.val ∘ x := by
      ext i; exact e.apply_symm_apply (x i).1
    rw [hcomp] at h3
    exact h3.trans ((S.isElementary φ (eqv.symm ∘ x)).trans
      (eqv.symm.toElementaryEmbedding.map_formula φ x))⟩

/-- Speciality is preserved along any $L$-isomorphism $e : M \simeq_L P$. -/
theorem IsSpecial.equiv {M P : Type w} [L.Structure M] [L.Structure P]
    (h : L.IsSpecial M) (e : M ≃[L] P) : L.IsSpecial P := by
  obtain ⟨_, B, hmono, hunion, hsat⟩ := h
  have hcard : #M = #P := Cardinal.mk_congr e.toEquiv
  refine ⟨Infinite.of_injective e e.injective,
    fun lam ↦ mapElementarySubstructure e (B ⟨lam.1, hcard.symm ▸ lam.2⟩),
    fun lam₁ lam₂ hle ↦ image_mono (hmono ⟨lam₁.1, _⟩ ⟨lam₂.1, _⟩ hle), fun y ↦ ?_, fun lam ↦
      (mapSubstructureEquiv e (B ⟨lam.1, hcard.symm ▸ lam.2⟩)).isLambdaSaturated_iff.mp
        (hsat ⟨lam.1, hcard.symm ▸ lam.2⟩)⟩
  obtain ⟨lam, hmem⟩ := hunion (e.symm y)
  exact ⟨⟨lam.1, hcard ▸ lam.2⟩, ⟨e.symm y, hmem, e.apply_symm_apply y⟩⟩

/-- Isomorphism invariance of `FirstOrder.Language.IsSpecial`. -/
theorem Equiv.isSpecial_iff {M P : Type w} [L.Structure M] [L.Structure P] (e : M ≃[L] P) :
    L.IsSpecial M ↔ L.IsSpecial P := ⟨fun h ↦ h.equiv e, fun h ↦ h.equiv e.symm⟩

private def elementaryRange {M N : Type w} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) : L.ElementarySubstructure N :=
  ⟨f.toHom.range, fun {_} φ x ↦ by
    have h2 := f.map_formula φ (f.toEmbedding.equivRange.symm ∘ x)
    have hcomp : f ∘ (f.toEmbedding.equivRange.symm ∘ x) = Subtype.val ∘ x := by
      ext i
      exact (Embedding.equivRange_apply f.toEmbedding
        (f.toEmbedding.equivRange.symm (x i))).symm.trans
        (congrArg Subtype.val (f.toEmbedding.equivRange.apply_symm_apply (x i)))
    rw [hcomp] at h2
    exact h2.trans (f.toEmbedding.equivRange.symm.toElementaryEmbedding.map_formula φ x)⟩

/-- **Same-Universe Existence of Special Elementary Extensions**: For every language $L$, infinite
$L$-structure $M$ in universe $w$, and cardinal $\kappa_0$ in universe $w$ with $|L| \le \kappa_0$,
there exists a special elementary extension $e : M \hookrightarrow_e N$ in universe $w$ with
$\kappa_0 < \#N$. -/
theorem exists_elementaryEmbedding_isSpecial_of_card_le
    (L : Language.{u, v}) (M : Type w) [L.Structure M] [Infinite M]
    (κ₀ : Cardinal.{w}) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ₀) :
    ∃ (N : Type w) (_ : L.Structure N) (_ : M ↪ₑ[L] N), L.IsSpecial N ∧ κ₀ < #N := by
  classical
  let μ : ℕ → Cardinal.{w} := Nat.rec (max (max #M κ₀) ℵ₀) (fun _ c ↦ 2 ^ c)
  have hμ_strict : StrictMono μ := strictMono_nat_of_lt_succ fun n ↦ Cardinal.cantor (μ n)
  have hμ_inf : ∀ n : ℕ, ℵ₀ ≤ μ n := fun n ↦
    (le_max_right _ _).trans (hμ_strict.monotone (Nat.zero_le n))
  have hμ_L : ∀ n : ℕ, Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} (μ n) := fun n ↦
    hL.trans (Cardinal.lift_le.{max u v}.mpr
      (((le_max_right #M κ₀).trans (le_max_left _ _)).trans (hμ_strict.monotone (Nat.zero_le n))))
  have hstep : ∀ (n : ℕ) (B : CategoryTheory.Bundled.{w} L.Structure), Infinite B.α → #B.α ≤ μ n →
      ∃ (B' : CategoryTheory.Bundled.{w} L.Structure)
        (_ : @ElementaryEmbedding L B.α B'.α B.str B'.str),
        @IsLambdaSaturated L B'.α B'.str (Order.succ (μ n)) ∧
        #B'.α ≤ μ (n + 1) ∧ Infinite B'.α := fun n B _ hcardB ↦ by
    let _ : L.Structure B.α := B.str
    obtain ⟨N', sN', e', hsat', hcard'⟩ :=
      L.exists_elementaryEmbedding_isLambdaSaturated_card_le B.α (μ n) (hμ_inf n) (hμ_L n)
    exact ⟨⟨N', sN'⟩, e', hsat',
      hcard'.trans ((Cardinal.power_le_power_right hcardB).trans
        (Cardinal.power_self_eq (hμ_inf n)).le), Infinite.of_injective e' e'.injective⟩
  let Stage : ℕ → Type (max u v (w + 1)) := fun n ↦
    { B : CategoryTheory.Bundled.{w} L.Structure // #B.α ≤ μ n ∧ Infinite B.α }
  let chain : ∀ n, Stage n := Nat.rec
    ⟨⟨M, inferInstance⟩, (le_max_left #M κ₀).trans (le_max_left _ _), inferInstance⟩ fun n S ↦
      let h := hstep n S.1 S.2.2 S.2.1
      ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2⟩
  let G : ℕ → Type w := fun n ↦ (chain n).1.α
  let _ : ∀ n, L.Structure (G n) := fun n ↦ (chain n).1.str
  let e : ∀ n, G n ↪ₑ[L] G (n + 1) := fun n ↦
    Classical.choose (Classical.choose_spec (hstep n (chain n).1 (chain n).2.2 (chain n).2.1))
  have hsat_succ : ∀ n, L.IsLambdaSaturated (G (n + 1)) (Order.succ (μ n)) := fun n ↦
    (Classical.choose_spec (Classical.choose_spec
      (hstep n (chain n).1 (chain n).2.2 (chain n).2.1))).1
  let N : Type w := Language.DirectLimit G (fun i j h ↦ (natElementaryChain e i j h).toEmbedding)
  let ofN : ∀ n, G n ↪ₑ[L] N := fun n ↦ DirectLimit.ofElementary L ℕ G (natElementaryChain e) n
  have hμ_lt_N : ∀ n : ℕ, μ n < #N := fun n ↦ by
    have _ : Infinite (G (n + 1)) := (chain (n + 1)).2.2
    exact (Order.lt_succ (μ n)).trans_le
      ((hsat_succ n).le_mk.trans (Cardinal.mk_le_of_injective (ofN (n + 1)).injective))
  have hbdd : BddAbove (range μ) := @Cardinal.bddAbove_of_small (range μ)
    (small_of_surjective
      (f := fun n : ULift.{w} ℕ ↦ (⟨μ n.down, mem_range_self n.down⟩ : range μ))
      fun ⟨_, n, hn⟩ ↦ ⟨ULift.up n, Subtype.ext hn⟩)
  have hN_le_sup : #N ≤ ⨆ n : ℕ, μ n := by
    have hsurj : Function.Surjective (fun p : Σ n : ℕ, G n ↦ ofN p.1 p.2) := fun x ↦ by
      obtain ⟨n, y, hy⟩ := DirectLimit.exists_of (L := L) (ι := ℕ) (G := G)
        (f := fun i j h ↦ (natElementaryChain e i j h).toEmbedding) x
      exact ⟨⟨n, y⟩, hy⟩
    refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ _ fun n ↦ (chain n).2.1).trans
      ((Cardinal.sum_le_lift_mk_mul_iSup μ).trans ?_)
    rw [Cardinal.mk_nat, Cardinal.lift_aleph0]
    have hinf_sup : ℵ₀ ≤ ⨆ n : ℕ, μ n := (hμ_inf 0).trans (le_ciSup hbdd 0)
    rw [Cardinal.mul_eq_max le_rfl hinf_sup]; exact max_le hinf_sup le_rfl
  have hex_μ : ∀ lam : { lam : Cardinal.{w} // lam < #N }, ∃ n : ℕ, lam.1 ≤ μ n := fun lam ↦ by
    obtain ⟨n, hn⟩ := (lt_ciSup_iff hbdd).mp (lam.2.trans_le hN_le_sup); exact ⟨n, hn.le⟩
  let idx : { lam : Cardinal.{w} // lam < #N } → ℕ :=
    fun lam ↦ @Nat.find (fun n ↦ lam.1 ≤ μ n) (Classical.decPred _) (hex_μ lam)
  have hidx_spec : ∀ lam, lam.1 ≤ μ (idx lam) :=
    fun lam ↦ @Nat.find_spec (fun n ↦ lam.1 ≤ μ n) (Classical.decPred _) (hex_μ lam)
  refine ⟨N, inferInstance, ofN 0,
    ⟨Infinite.of_injective (ofN 0) (ofN 0).injective,
      fun lam ↦ elementaryRange (ofN (idx lam + 1)), ?_, ?_, fun lam ↦
        (ofN (idx lam + 1)).toEmbedding.equivRange.isLambdaSaturated_iff.mp
          ((hsat_succ (idx lam)).mono (Order.succ_le_succ (hidx_spec lam)))⟩,
    ((le_max_right #M κ₀).trans (le_max_left _ _)).trans_lt (hμ_lt_N 0)⟩
  · intro lam₁ lam₂ hle
    have hsucc : idx lam₁ + 1 ≤ idx lam₂ + 1 := Nat.succ_le_succ
      (@Nat.find_min' (fun n ↦ lam₁.1 ≤ μ n) (Classical.decPred _) (hex_μ lam₁) (idx lam₂)
        (hle.trans (hidx_spec lam₂)))
    rintro _ ⟨y, rfl⟩
    exact ⟨natElementaryChain e (idx lam₁ + 1) (idx lam₂ + 1) hsucc y,
      DirectLimit.ofElementary_f G (natElementaryChain e) hsucc y⟩
  · intro x
    obtain ⟨k, y, rfl⟩ := DirectLimit.exists_of (L := L) (ι := ℕ) (G := G)
      (f := fun i j h ↦ (natElementaryChain e i j h).toEmbedding) x
    let lam : { lam : Cardinal.{w} // lam < #N } := ⟨μ k, hμ_lt_N k⟩
    have hk_le : k ≤ idx lam + 1 :=
      (hμ_strict.le_iff_le.mp (hidx_spec lam)).trans (Nat.le_succ _)
    exact ⟨lam, ⟨natElementaryChain e k (idx lam + 1) hk_le y,
      DirectLimit.ofElementary_f G (natElementaryChain e) hk_le y⟩⟩

/-- **Existence of Special Elementary Extensions with Cardinality Above $|L|$**: Every infinite
$L$-structure $M$ in universe $w$ admits a special elementary extension in universe $\max(u, v, w)$
whose cardinality strictly exceeds $\mathrm{lift}\,|L|$. -/
theorem exists_elementaryEmbedding_isSpecial_of_card_lt
    (L : Language.{u, v}) (M : Type w) [L.Structure M] [Infinite M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsSpecial N ∧ Cardinal.lift.{w} L.card < #N := by
  let M' : Type (max u v w) := ULift.{max u v} M
  let _ : L.Structure M' := L.uliftStructure M
  have _ : Infinite M' := Infinite.of_injective ULift.up ULift.up_injective
  obtain ⟨N, sN, f', hspec, hlt⟩ :=
    L.exists_elementaryEmbedding_isSpecial_of_card_le M' (Cardinal.lift.{w} L.card) (by simp)
  exact ⟨N, sN, f'.comp (uliftStructureEquiv.{u, v, w, max u v} L M).toElementaryEmbedding,
    hspec, hlt⟩

/-- **Existence of Special Elementary Extensions (Hodges)**: Every infinite $L$-structure $M$ in
universe $w$ admits a special elementary extension in universe $\max(u, v, w)$. -/
theorem exists_elementaryEmbedding_isSpecial
    (L : Language.{u, v}) (M : Type w) [L.Structure M] [Infinite M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N), L.IsSpecial N := by
  obtain ⟨N, sN, f, hspec, -⟩ := L.exists_elementaryEmbedding_isSpecial_of_card_lt M
  exact ⟨N, sN, f, hspec⟩

end SpecialStructures

section FirstOrderReducts

universe u v u' v' w w'

/-- A syntactic *first-order reduct* specification (`FirstOrder.Language.FirstOrderReduct`) from a
source language $L$ to a target language $L'$, assigning an $n$-ary $L$-formula to every $n$-ary
relation symbol of $L'$ and an $(n+1)$-ary $L$-formula (for the graph) to every $n$-ary function
symbol of $L'$. -/
@[ext]
structure FirstOrderReduct (L : Language.{u, v}) (L' : Language.{u', v'}) where
  /-- Defining $L$-formula in $n$ free variables for each $n$-ary relation symbol of $L'$. -/
  relFormula : ∀ {n : ℕ}, L'.Relations n → L.Formula (Fin n)
  /-- Defining $L$-formula in $n + 1$ free variables for the graph of each $n$-ary function symbol
  of $L'$, with the output in the final coordinate. -/
  funFormula : ∀ {n : ℕ}, L'.Functions n → L.Formula (Fin (n + 1))

namespace FirstOrderReduct

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- Canonical first-order reduct induced by a language homomorphism $\varphi : L' \to^L L$. -/
def ofLHom (φ : L' →ᴸ L) : FirstOrderReduct L L' where
  relFormula r := Relations.boundedFormula (φ.onRelation r) (fun i ↦ Term.var (Sum.inl i))
  funFormula f :=
    Term.func (φ.onFunction f) (fun i ↦ Term.var (Sum.inl i.castSucc)) ='
      Term.var (Sum.inl (Fin.last _))

/-- Definitional unfolding of `FirstOrder.Language.FirstOrderReduct.ofLHom`. -/
lemma ofLHom_def (φ : L' →ᴸ L) :
    ofLHom φ = ⟨fun r ↦ Relations.boundedFormula (φ.onRelation r) (fun i ↦ Term.var (Sum.inl i)),
      fun f ↦ Term.func (φ.onFunction f) (fun i ↦ Term.var (Sum.inl i.castSucc)) ='
        Term.var (Sum.inl (Fin.last _))⟩ := rfl

/-- Relation formula of `FirstOrder.Language.FirstOrderReduct.ofLHom`. -/
@[simp, grind =] lemma ofLHom_relFormula (φ : L' →ᴸ L) {n : ℕ} (r : L'.Relations n) :
    (ofLHom φ).relFormula r =
      Relations.boundedFormula (φ.onRelation r) (fun i ↦ Term.var (Sum.inl i)) := rfl

/-- Function-graph formula of `FirstOrder.Language.FirstOrderReduct.ofLHom`. -/
@[simp, grind =] lemma ofLHom_funFormula (φ : L' →ᴸ L) {n : ℕ} (f : L'.Functions n) :
    (ofLHom φ).funFormula f =
      (Term.func (φ.onFunction f) (fun i ↦ Term.var (Sum.inl i.castSucc)) ='
        Term.var (Sum.inl (Fin.last _))) := rfl

/-- A first-order reduct specification `R : FirstOrderReduct L L'` is *functional* in $M$ if for
every $n$-ary function symbol $f$ of $L'$ and tuple $x : \mathrm{Fin}\,n \to M$, there exists a
unique $y \in M$ satisfying `R.funFormula f` at `Fin.snoc x y`. -/
def IsFunctional (R : FirstOrderReduct L L') (M : Type w) [L.Structure M] : Prop :=
  ∀ {n : ℕ} (f : L'.Functions n) (x : Fin n → M), ∃! y : M, (R.funFormula f).Realize (Fin.snoc x y)

/-- Definitional unfolding of `FirstOrder.Language.FirstOrderReduct.IsFunctional`. -/
lemma isFunctional_def (R : FirstOrderReduct L L') (M : Type w) [L.Structure M] :
    R.IsFunctional M =
      (∀ {n : ℕ} (f : L'.Functions n) (x : Fin n → M),
        ∃! y : M, (R.funFormula f).Realize (Fin.snoc x y)) := rfl

/-- Unfolding characterization of `FirstOrder.Language.FirstOrderReduct.IsFunctional`. -/
@[grind =] theorem isFunctional_iff (R : FirstOrderReduct L L') (M : Type w) [L.Structure M] :
    R.IsFunctional M ↔
      ∀ {n : ℕ} (f : L'.Functions n) (x : Fin n → M),
        ∃! y : M, (R.funFormula f).Realize (Fin.snoc x y) := Iff.rfl

/-- Every first-order reduct into a relational language $L'$ is automatically functional in $M$. -/
theorem isFunctional_of_isRelational [L'.IsRelational] (R : FirstOrderReduct L L')
    (M : Type w) [L.Structure M] : R.IsFunctional M := fun f _ ↦ IsEmpty.elim inferInstance f

/-- The reduct `FirstOrder.Language.FirstOrderReduct.ofLHom` is functional in every $M$. -/
theorem isFunctional_ofLHom (φ : L' →ᴸ L) (M : Type w) [L.Structure M] :
    (ofLHom φ).IsFunctional M := fun {_} f x ↦
  ⟨Structure.funMap (φ.onFunction f) x, by simp [ofLHom, Formula.Realize], fun _ hy ↦ by
    simp only [ofLHom, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func,
      Term.realize_var, Sum.elim_inl, Fin.snoc_castSucc, Fin.snoc_last] at hy
    exact hy.symm⟩

private noncomputable def functionalSentence {n : ℕ} (φ : L.Formula (Fin (n + 1))) : L.Sentence :=
  (((φ.relabel (Fin.lastCases (Sum.inr ()) Sum.inl)).iExsUnique Unit).relabel Sum.inr).iAlls (Fin n)

private lemma realize_functionalSentence {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.Formula (Fin (n + 1))) :
    M ⊨ functionalSentence φ ↔ ∀ x : Fin n → M, ∃! y : M, φ.Realize (Fin.snoc x y) := by
  simp only [functionalSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.elim_comp_inr, Formula.realize_iExsUnique]
  refine forall_congr' fun x ↦ ?_
  have heq : ∀ u : Unit → M,
      (Sum.elim x u ∘ Fin.lastCases (Sum.inr ()) Sum.inl) = Fin.snoc x (u ()) := fun _ ↦ by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  refine ⟨fun ⟨u, hu, huniq⟩ ↦ ⟨u (), by dsimp only; rwa [← heq u], fun y hy ↦
    congrFun (huniq (fun _ ↦ y) (by simpa [heq] using hy)) ()⟩, fun ⟨y, hy, huniq⟩ ↦
    ⟨fun _ ↦ y, by simpa [heq] using hy, fun u hu ↦ funext fun _ ↦ ?_⟩⟩
  dsimp only at hu; rw [heq u] at hu; exact huniq (u ()) hu

section FunctionalTransfer
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Functionality of a first-order reduct is invariant under elementary equivalence. -/
theorem isFunctional_iff_of_elementarilyEquivalent (R : FirstOrderReduct L L') (heq : M ≅[L] N) :
    R.IsFunctional M ↔ R.IsFunctional N := by
  simp only [isFunctional_iff, ← realize_functionalSentence]
  exact forall₂_congr fun _ f ↦ heq.realize_sentence (functionalSentence (R.funFormula f))

/-- Elementary equivalence preserves `FirstOrder.Language.FirstOrderReduct.IsFunctional`. -/
theorem IsFunctional.of_elementarilyEquivalent {R : FirstOrderReduct L L'}
    (hR : R.IsFunctional M) (heq : M ≅[L] N) : R.IsFunctional N :=
  (R.isFunctional_iff_of_elementarilyEquivalent heq).mp hR

/-- Forward transfer of `IsFunctional` along an elementary embedding $M \hookrightarrow_e N$. -/
theorem IsFunctional.of_elementaryEmbedding {R : FirstOrderReduct L L'}
    (hR : R.IsFunctional M) (e : M ↪ₑ[L] N) : R.IsFunctional N :=
  hR.of_elementarilyEquivalent e.elementarilyEquivalent

/-- Backward transfer of `IsFunctional` along an elementary embedding $M \hookrightarrow_e N$. -/
theorem IsFunctional.of_elementaryEmbedding_target {R : FirstOrderReduct L L'}
    (hR : R.IsFunctional N) (e : M ↪ₑ[L] N) : R.IsFunctional M :=
  hR.of_elementarilyEquivalent e.elementarilyEquivalent.symm

end FunctionalTransfer

section StructureAndTranslation
variable (R : FirstOrderReduct L L')

/-- The $L'$-structure on $M$ induced by a functional first-order reduct `R`. -/
@[instance_reducible] noncomputable def toStructure (M : Type w) [L.Structure M]
    (hR : R.IsFunctional M) : L'.Structure M where
  funMap f x := Classical.choose (hR f x)
  RelMap r x := (R.relFormula r).Realize x

/-- Relation interpretation of `FirstOrder.Language.FirstOrderReduct.toStructure`. -/
@[simp] theorem toStructure_relMap {M : Type w} [L.Structure M] (hR : R.IsFunctional M)
    {n : ℕ} (r : L'.Relations n) (x : Fin n → M) :
    @Structure.RelMap L' M (R.toStructure M hR) n r x = (R.relFormula r).Realize x := rfl

/-- The function interpretation of `toStructure` realizes `R.funFormula f`. -/
theorem realize_funFormula_toStructure_funMap {M : Type w} [L.Structure M]
    (hR : R.IsFunctional M) {n : ℕ} (f : L'.Functions n) (x : Fin n → M) :
    (R.funFormula f).Realize (Fin.snoc x (@Structure.funMap L' M (R.toStructure M hR) n f x)) :=
  (Classical.choose_spec (hR f x)).1

/-- Graph characterization of `funMap` in `FirstOrder.Language.FirstOrderReduct.toStructure`. -/
@[simp] theorem toStructure_funMap_eq_iff {M : Type w} [L.Structure M] (hR : R.IsFunctional M)
    {n : ℕ} (f : L'.Functions n) (x : Fin n → M) (y : M) :
    @Structure.funMap L' M (R.toStructure M hR) n f x = y ↔
      (R.funFormula f).Realize (Fin.snoc x y) :=
  ⟨fun h ↦ h ▸ R.realize_funFormula_toStructure_funMap hR f x,
   fun hy ↦ ((Classical.choose_spec (hR f x)).2 y hy).symm⟩

private lemma realize_relabel_formula {M : Type w} [L.Structure M] {α β : Type*} {m : ℕ}
    (φ : L.Formula α) (g : α → β ⊕ Fin m) (v : β → M) (xs : Fin m → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congr (congrArg (BoundedFormula.Realize φ) ?_) (Subsingleton.elim _ _))
  ext a; cases g a <;> rfl

/-- Recursive $L$-formula in free variables $\gamma \oplus \mathrm{Unit}$ defining the graph
$t(v) = y$ of an $L'$-term $t : L'.\mathrm{Term}\,\gamma$ under a first-order reduct `R`. -/
noncomputable def termFormula {γ : Type*} : L'.Term γ → L.Formula (γ ⊕ Unit)
  | Term.var x => Term.var (Sum.inl (Sum.inl x)) =' Term.var (Sum.inl (Sum.inr ()))
  | @Term.func _ _ m f ts =>
    ((BoundedFormula.iInf fun i : Fin m ↦
        BoundedFormula.relabel (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
          (termFormula (ts i))) ⊓
      BoundedFormula.relabel (Fin.lastCases (Sum.inl (Sum.inr ())) (fun i ↦ Sum.inr i))
        (R.funFormula f)).exs

/-- Evaluation of `FirstOrder.Language.FirstOrderReduct.termFormula` on a variable term. -/
@[simp, grind =] lemma termFormula_var {γ : Type*} (x : γ) :
    R.termFormula (Term.var x : L'.Term γ) =
      (Term.var (Sum.inl (Sum.inl x)) =' Term.var (Sum.inl (Sum.inr ()))) := rfl

/-- Evaluation of `FirstOrder.Language.FirstOrderReduct.termFormula` on a function application. -/
@[simp, grind =] lemma termFormula_func {γ : Type*} {m : ℕ} (f : L'.Functions m)
    (ts : Fin m → L'.Term γ) :
    R.termFormula (Term.func f ts) =
      ((BoundedFormula.iInf fun i : Fin m ↦
          BoundedFormula.relabel (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
            (R.termFormula (ts i))) ⊓
        BoundedFormula.relabel (Fin.lastCases (Sum.inl (Sum.inr ())) (fun i ↦ Sum.inr i))
          (R.funFormula f)).exs := rfl

/-- Semantic soundness of `FirstOrder.Language.FirstOrderReduct.termFormula`: for any functional
first-order reduct `R` on $M$, `R.termFormula t` defines $t(v) = y$ in `R.toStructure M hR`. -/
theorem realize_termFormula {M : Type w} [L.Structure M] (hR : R.IsFunctional M) {γ : Type*}
    (t : L'.Term γ) (v : γ → M) (y : M) :
    (R.termFormula t).Realize (Sum.elim v (fun _ : Unit ↦ y)) ↔
      @Term.realize L' M (R.toStructure M hR) γ v t = y := by
  let _ : L'.Structure M := R.toStructure M hR
  induction t generalizing y with
  | var x => simp [Formula.Realize]
  | @func m f ts ih =>
    rw [termFormula_func, BoundedFormula.realize_exs]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_relabel_formula]
    have harg : ∀ (xs : Fin m → M) (i : Fin m),
        (Sum.elim (Sum.elim v (fun _ : Unit ↦ y)) xs ∘
          Sum.elim (fun x : γ ↦ Sum.inl (Sum.inl x)) (fun _ : Unit ↦ Sum.inr i)) =
          Sum.elim v (fun _ : Unit ↦ xs i) := fun _ _ ↦ by ext (_ | _) <;> rfl
    have hfun : ∀ xs : Fin m → M,
        (Sum.elim (Sum.elim v (fun _ : Unit ↦ y)) xs ∘
          Fin.lastCases (Sum.inl (Sum.inr ())) (fun i : Fin m ↦ Sum.inr i)) =
          Fin.snoc xs y := fun _ ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
    refine ⟨fun ⟨xs, hxs, hval⟩ ↦ ?_, fun hval ↦ ⟨fun i ↦ (ts i).realize v,
      fun i ↦ by rw [harg _ i]; exact (ih i _).mpr rfl,
      by rw [hfun]; exact (R.toStructure_funMap_eq_iff hR f _ y).mp hval⟩⟩
    have hts : (fun i : Fin m ↦ (ts i).realize v) = xs :=
      funext fun i ↦ (ih i (xs i)).mp (harg xs i ▸ hxs i)
    rw [Term.realize_func, hts]
    exact (R.toStructure_funMap_eq_iff hR f xs y).mpr (hfun xs ▸ hval)

/-- Recursive syntactic translation of an $L'$-bounded formula into an $L$-bounded formula of the
same free-variable type and bound-variable arity, eliminating $L'$-terms via `termFormula`. -/
noncomputable def translateBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, L'.BoundedFormula α n → L.BoundedFormula α n
  | _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, BoundedFormula.equal t₁ t₂ =>
    BoundedFormula.relabel id
      ((BoundedFormula.relabel (Sum.map id (fun _ : Unit ↦ (0 : Fin 1)))
        (R.termFormula t₁ ⊓ R.termFormula t₂)).ex)
  | _, @BoundedFormula.rel _ _ _ m r ts =>
    BoundedFormula.relabel id
      (((BoundedFormula.iInf fun i : Fin m ↦
          BoundedFormula.relabel (Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr i))
            (R.termFormula (ts i))) ⊓
        BoundedFormula.relabel (fun i : Fin m ↦ Sum.inr i) (R.relFormula r)).exs)
  | _, BoundedFormula.imp φ₁ φ₂ =>
    (translateBoundedFormula φ₁).imp (translateBoundedFormula φ₂)
  | _, BoundedFormula.all φ => (translateBoundedFormula φ).all

/-- Translation of `BoundedFormula.falsum` is `BoundedFormula.falsum`. -/
@[simp, grind =] lemma translateBoundedFormula_falsum {α : Type*} {n : ℕ} :
    R.translateBoundedFormula (BoundedFormula.falsum : L'.BoundedFormula α n) =
      BoundedFormula.falsum := rfl

/-- Translation commutes with implication `BoundedFormula.imp`. -/
@[simp, grind =] lemma translateBoundedFormula_imp {α : Type*} {n : ℕ}
    (φ₁ φ₂ : L'.BoundedFormula α n) : R.translateBoundedFormula (φ₁.imp φ₂) =
      (R.translateBoundedFormula φ₁).imp (R.translateBoundedFormula φ₂) := rfl

/-- Translation commutes with universal quantification `BoundedFormula.all`. -/
@[simp, grind =] lemma translateBoundedFormula_all {α : Type*} {n : ℕ}
    (φ : L'.BoundedFormula α (n + 1)) :
    R.translateBoundedFormula φ.all = (R.translateBoundedFormula φ).all := rfl

/-- Semantic soundness of `FirstOrder.Language.FirstOrderReduct.translateBoundedFormula`: realizing
`R.translateBoundedFormula φ` in $M$ coincides with realizing $\varphi$ in `R.toStructure M hR`. -/
theorem realize_translateBoundedFormula {M : Type w} [L.Structure M] (hR : R.IsFunctional M)
    {α : Type*} {n : ℕ} (φ : L'.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (R.translateBoundedFormula φ).Realize v xs ↔
      @BoundedFormula.Realize L' M (R.toStructure M hR) α n φ v xs := by
  induction φ with
  | falsum => rfl
  | @equal k t₁ t₂ =>
    rw [translateBoundedFormula, realize_relabel_formula, Function.comp_id, Formula.Realize,
      BoundedFormula.realize_ex]
    simp only [realize_relabel_formula, Formula.realize_inf, BoundedFormula.Realize]
    have hcomp : ∀ y : M,
        (Sum.elim (Sum.elim v xs) (Fin.snoc default y) ∘
          Sum.map id (fun _ : Unit ↦ (0 : Fin 1))) =
          Sum.elim (Sum.elim v xs) (fun _ : Unit ↦ y) := fun _ ↦ by ext (_ | _) <;> simp [Fin.snoc]
    refine ⟨fun ⟨y, h1, h2⟩ ↦ ?_, fun heq ↦
      ⟨@Term.realize L' M (R.toStructure M hR) _ (Sum.elim v xs) t₁,
        by rw [hcomp]; exact (R.realize_termFormula hR t₁ _ _).mpr rfl,
        by rw [hcomp]; exact (R.realize_termFormula hR t₂ _ _).mpr heq.symm⟩⟩
    rw [hcomp y] at h1 h2
    exact ((R.realize_termFormula hR t₁ _ y).mp h1).trans
      ((R.realize_termFormula hR t₂ _ y).mp h2).symm
  | @rel k m r ts =>
    rw [translateBoundedFormula, realize_relabel_formula, Function.comp_id,
      BoundedFormula.realize_exs]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_relabel_formula,
      BoundedFormula.Realize, R.toStructure_relMap hR]
    have harg : ∀ (ys : Fin m → M) (i : Fin m),
        (Sum.elim (Sum.elim v xs) ys ∘ Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr i)) =
          Sum.elim (Sum.elim v xs) (fun _ : Unit ↦ ys i) := fun _ _ ↦ by ext (_ | _) <;> rfl
    refine ⟨fun ⟨ys, hys, hrel⟩ ↦ ?_, fun hrel ↦
      ⟨fun i ↦ @Term.realize L' M (R.toStructure M hR) _ (Sum.elim v xs) (ts i),
        fun i ↦ by rw [harg _ i]; exact (R.realize_termFormula hR (ts i) _ _).mpr rfl, hrel⟩⟩
    have hts : (fun i : Fin m ↦
        @Term.realize L' M (R.toStructure M hR) _ (Sum.elim v xs) (ts i)) = ys :=
      funext fun i ↦ (R.realize_termFormula hR (ts i) _ (ys i)).mp (harg ys i ▸ hys i)
    exact hts ▸ hrel
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [translateBoundedFormula_imp, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [translateBoundedFormula_all, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- Translation of an $L'$-formula into an $L$-formula in the same free variables. -/
noncomputable def translateFormula {α : Type*} (φ : L'.Formula α) : L.Formula α :=
  R.translateBoundedFormula φ

/-- Definitional unfolding of `FirstOrder.Language.FirstOrderReduct.translateFormula`. -/
lemma translateFormula_def {α : Type*} (φ : L'.Formula α) :
    R.translateFormula φ = R.translateBoundedFormula φ := rfl

/-- Semantic soundness of `FirstOrder.Language.FirstOrderReduct.translateFormula`. -/
theorem realize_translateFormula {M : Type w} [L.Structure M] (hR : R.IsFunctional M) {α : Type*}
    (φ : L'.Formula α) (v : α → M) :
    (R.translateFormula φ).Realize v ↔ @Formula.Realize L' M (R.toStructure M hR) α φ v :=
  R.realize_translateBoundedFormula hR φ v default

/-- Translation of an $L'$-sentence into an $L$-sentence. -/
noncomputable def translateSentence (σ : L'.Sentence) : L.Sentence := R.translateFormula σ

/-- Definitional unfolding of `FirstOrder.Language.FirstOrderReduct.translateSentence`. -/
lemma translateSentence_def (σ : L'.Sentence) :
    R.translateSentence σ = R.translateFormula σ := rfl

/-- Semantic soundness of `FirstOrder.Language.FirstOrderReduct.translateSentence`. -/
theorem realize_translateSentence {M : Type w} [L.Structure M] (hR : R.IsFunctional M)
    (σ : L'.Sentence) :
    M ⊨ R.translateSentence σ ↔ @Sentence.Realize L' M (R.toStructure M hR) σ :=
  R.realize_translateFormula hR σ default

/-- On any $L$-elementary substructure $S \preceq_L M$, the reduct function interpretation on $M$
restricts to the reduct function interpretation on $S$. -/
theorem toStructure_funMap_elementarySubstructure {M : Type w} [L.Structure M]
    (hR : R.IsFunctional M) (S : L.ElementarySubstructure M) {n : ℕ} (f : L'.Functions n)
    (x : Fin n → S) :
    @Structure.funMap L' M (R.toStructure M hR) n f (Subtype.val ∘ x) =
      (@Structure.funMap L' S (R.toStructure S (hR.of_elementaryEmbedding_target S.subtype))
        n f x : M) := by
  have hRS : R.IsFunctional S := hR.of_elementaryEmbedding_target S.subtype
  have hmap := S.subtype.map_formula (R.funFormula f)
    (Fin.snoc x (@Structure.funMap L' S (R.toStructure S hRS) n f x))
  have hsnoc : S.subtype ∘ Fin.snoc x (@Structure.funMap L' S (R.toStructure S hRS) n f x) =
      Fin.snoc (Subtype.val ∘ x)
        ((@Structure.funMap L' S (R.toStructure S hRS) n f x : S) : M) := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  rw [hsnoc] at hmap
  exact (R.toStructure_funMap_eq_iff hR f _ _).mpr
    (hmap.mpr (R.realize_funFormula_toStructure_funMap hRS f x))

/-- An $L$-elementary substructure $S \preceq_L M$ induces an $L'$-elementary substructure of the
reduct `R.toStructure M hR` with the exact same underlying subset of $M$. -/
noncomputable def elementarySubstructure {M : Type w} [L.Structure M] (hR : R.IsFunctional M)
    (S : L.ElementarySubstructure M) : @ElementarySubstructure L' M (R.toStructure M hR) :=
  let _ : L'.Structure M := R.toStructure M hR
  have hRS : R.IsFunctional S := hR.of_elementaryEmbedding_target S.subtype
  let T : L'.Substructure M :=
    { carrier := (S : Set M)
      fun_mem := fun {n} f x hx ↦
        (R.toStructure_funMap_elementarySubstructure hR S f (fun i ↦ ⟨x i, hx i⟩)) ▸
          (@Structure.funMap L' S (R.toStructure S hRS) n f (fun i ↦ ⟨x i, hx i⟩)).2 }
  let eBare : S ≃ T :=
    { toFun := fun s ↦ ⟨s.1, s.2⟩, invFun := fun t ↦ ⟨t.1, t.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let hEqv : @Language.Equiv L' S T (R.toStructure S hRS) T.inducedStructure :=
    @Language.Equiv.mk L' S T (R.toStructure S hRS) T.inducedStructure eBare
      (fun f x ↦ Subtype.ext (R.toStructure_funMap_elementarySubstructure hR S f x).symm)
      (fun r x ↦ S.subtype.map_formula (R.relFormula r) x)
  let hSymm : @Language.Equiv L' T S T.inducedStructure (R.toStructure S hRS) :=
    @Language.Equiv.symm L' S T (R.toStructure S hRS) T.inducedStructure hEqv
  ⟨T, fun {_} φ x ↦
    (R.realize_translateFormula hR φ (Subtype.val ∘ x)).symm.trans
      ((S.isElementary (R.translateFormula φ) (eBare.symm ∘ x)).trans
        ((R.realize_translateFormula hRS φ (eBare.symm ∘ x)).trans
          (@ElementaryEmbedding.map_formula L' T S T.inducedStructure (R.toStructure S hRS)
            (@Language.Equiv.toElementaryEmbedding L' T S T.inducedStructure (R.toStructure S hRS)
              hSymm) _ φ x)))⟩

/-- The underlying subset of `FirstOrder.Language.FirstOrderReduct.elementarySubstructure` equals
that of $S$. -/
@[simp, grind =] theorem coe_elementarySubstructure {M : Type w} [L.Structure M]
    (hR : R.IsFunctional M) (S : L.ElementarySubstructure M) :
    ((R.elementarySubstructure hR S : @ElementarySubstructure L' M (R.toStructure M hR)) : Set M) =
      (S : Set M) := rfl

/-- Canonical $L'$-isomorphism identifying the reduct structure on $S$ with the induced
substructure structure on `R.elementarySubstructure hR S`. -/
noncomputable def elementarySubstructureEquiv {M : Type w} [L.Structure M] (hR : R.IsFunctional M)
    (S : L.ElementarySubstructure M) :
    @Language.Equiv L' S (R.elementarySubstructure hR S)
      (R.toStructure S (hR.of_elementaryEmbedding_target S.subtype))
      (@ElementarySubstructure.inducedStructure L' M (R.toStructure M hR)
        (R.elementarySubstructure hR S)) :=
  let _ : L'.Structure M := R.toStructure M hR
  @Language.Equiv.mk L' S (R.elementarySubstructure hR S)
    (R.toStructure S (hR.of_elementaryEmbedding_target S.subtype))
    (@ElementarySubstructure.inducedStructure L' M (R.toStructure M hR)
      (R.elementarySubstructure hR S))
    { toFun := fun s ↦ ⟨s.1, s.2⟩, invFun := fun t ↦ ⟨t.1, t.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (fun f x ↦ Subtype.ext (R.toStructure_funMap_elementarySubstructure hR S f x).symm)
    (fun r x ↦ S.subtype.map_formula (R.relFormula r) x)

end StructureAndTranslation

end FirstOrderReduct

/-- Every functional first-order reduct of a $\kappa$-saturated structure is $\kappa$-saturated. -/
theorem IsLambdaSaturated.reduct {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
    [L.Structure M] {κ : Cardinal.{w}} (hsat : L.IsLambdaSaturated M κ)
    (R : FirstOrderReduct L L') (hR : R.IsFunctional M) :
    @IsLambdaSaturated L' M (R.toStructure M hR) κ := by
  let _ : L'.Structure M := R.toStructure M hR
  rw [isLambdaSaturated_iff_forall_isFinitelySatisfiableOver] at hsat ⊢
  intro I hI a p hp
  obtain ⟨c, hc⟩ := hsat hI a (R.translateFormula '' p)
    (isFinitelySatisfiableOver_image_of_realize (R.toStructure M hR) inferInstance
      R.translateFormula (fun φ _ ↦ R.realize_translateFormula hR φ _) hp)
  exact ⟨c, fun φ hφ ↦ (R.realize_translateFormula hR φ _).mp (hc _ ⟨φ, hφ, rfl⟩)⟩

/-- **First-Order Reducts of Special Structures Are Special (Hodges)**: Every functional
first-order reduct `R.toStructure M hR` of a special $L$-structure $M$ is special. -/
theorem IsSpecial.reduct {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M : Type w} [L.Structure M] (hspec : L.IsSpecial M)
    (R : FirstOrderReduct L L') (hR : R.IsFunctional M) :
    @IsSpecial L' M (R.toStructure M hR) := by
  let _ : L'.Structure M := R.toStructure M hR
  obtain ⟨hinf, B, hmono, hunion, hsat⟩ := hspec
  refine ⟨hinf, fun lam ↦ R.elementarySubstructure hR (B lam),
    fun lam₁ lam₂ hle ↦ hmono lam₁ lam₂ hle, fun x ↦ hunion x, fun lam ↦ ?_⟩
  let _ : L'.Structure (B lam) := R.toStructure (B lam)
    (hR.of_elementaryEmbedding_target (B lam).subtype)
  exact (R.elementarySubstructureEquiv hR (B lam)).isLambdaSaturated_iff.mp
    ((hsat lam).reduct R (hR.of_elementaryEmbedding_target (B lam).subtype))

end FirstOrderReducts

section FiniteConstantExpansion

universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}

/-- Adjoining `k` constants preserves saturation with a cardinal shift of at most `k`: if $M$ is
$(\lambda + k)^+$-saturated over $L$, then any expansion of $M$ to $L[[\mathrm{Fin}\,k]]$ is
$\lambda^+$-saturated. -/
theorem IsLambdaSaturated.withConstants_of_isExpansionOn
    [L[[Fin k]].Structure M] [(L.lhomWithConstants (Fin k)).IsExpansionOn M]
    {lam : Cardinal.{w}} (hsat : L.IsLambdaSaturated M (Order.succ (lam + (k : Cardinal.{w})))) :
    L[[Fin k]].IsLambdaSaturated M (Order.succ lam) := by
  rw [isLambdaSaturated_iff_forall_isFinitelySatisfiableOver] at hsat ⊢
  intro I hI a p hp
  let c : Fin k → M := fun i ↦ (L.con i : M)
  let assoc : Fin k ⊕ (I ⊕ Unit) ≃ (Fin k ⊕ I) ⊕ Unit := (_root_.Equiv.sumAssoc (Fin k) I Unit).symm
  let trans : L[[Fin k]].Formula (I ⊕ Unit) → L.Formula ((Fin k ⊕ I) ⊕ Unit) := fun φ ↦
    Formula.relabel assoc (BoundedFormula.constantsVarsEquiv φ)
  have hreal : ∀ (φ : L[[Fin k]].Formula (I ⊕ Unit)) (m : M),
      (trans φ).Realize (Sum.elim (Sum.elim c a) (fun _ : Unit ↦ m)) ↔
        φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) := fun φ m ↦ by
    have hcomp : Sum.elim (Sum.elim c a) (fun _ : Unit ↦ m) ∘ assoc =
        Sum.elim c (Sum.elim a (fun _ : Unit ↦ m)) := by ext (_ | _ | _) <;> rfl
    rw [Formula.realize_relabel, hcomp]; exact BoundedFormula.realize_constantsVarsEquiv
  have hcard : #(Fin k ⊕ I) < Order.succ (lam + (k : Cardinal.{w})) := by
    rw [Order.lt_succ_iff, Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_natCast,
      Cardinal.lift_id', add_comm]
    exact add_le_add (Order.lt_succ_iff.mp hI) le_rfl
  obtain ⟨m, hm⟩ := hsat hcard (Sum.elim c a) (trans '' p)
    (isFinitelySatisfiableOver_image_of_realize inferInstance inferInstance trans hreal hp)
  exact ⟨m, fun φ hφ ↦ (hreal φ m).mp (hm _ ⟨φ, hφ, rfl⟩)⟩

private def expandElementarySubstructure [L[[Fin k]].Structure M]
    [(L.lhomWithConstants (Fin k)).IsExpansionOn M] (S : L.ElementarySubstructure M)
    (hc : ∀ i : Fin k, (L.con i : M) ∈ S) : L[[Fin k]].ElementarySubstructure M :=
  let T : L[[Fin k]].Substructure M :=
    { carrier := (S : Set M)
      fun_mem := fun {n} f x hx ↦ match f with
        | Sum.inl fL => by rw [withConstants_funMap_sumInl]; exact S.toSubstructure.fun_mem fL x hx
        | Sum.inr fc => match n, fc with
          | 0, fc => Subsingleton.elim x default ▸ hc fc
          | _ + 1, fc => IsEmpty.elim inferInstance fc }
  let _ : L.Structure T := S.inducedStructure
  have hExp : (L.lhomWithConstants (Fin k)).IsExpansionOn T :=
    ⟨fun _ _ ↦ Subtype.ext (withConstants_funMap_sumInl (L := L) (M := M)),
     fun r x ↦ withConstants_relMap_sumInl (L := L) (M := M) (R := r) (x := Subtype.val ∘ x)⟩
  ⟨T, fun {n} φ x ↦ by
    have hM := BoundedFormula.realize_constantsVarsEquiv (L := L) (α := Fin k) (M := M)
      (φ := φ) (v := Subtype.val ∘ x) (xs := default)
    have hT := BoundedFormula.realize_constantsVarsEquiv (L := L) (α := Fin k) (M := T)
      (φ := φ) (v := x) (xs := default)
    have hval : Sum.elim (fun i : Fin k ↦ (L.con i : M)) (Subtype.val ∘ x) =
        S.subtype ∘ Sum.elim (fun i : Fin k ↦ (⟨(L.con i : M), hc i⟩ : S))
          (fun j ↦ ⟨(x j : M), (x j).2⟩) := by ext (_ | _) <;> rfl
    have hT_eq : (Sum.elim (fun i : Fin k ↦ (L.con i : T)) x : Fin k ⊕ Fin n → T) =
        Sum.elim (fun i : Fin k ↦ (⟨(L.con i : M), hc i⟩ : T)) x :=
      funext fun
        | Sum.inl i => Subtype.ext (T.subtype.toHom.map_constants (L.con i))
        | Sum.inr _ => rfl
    rw [Formula.Realize, Formula.Realize, ← hM, ← hT, hval, hT_eq]
    exact S.subtype.map_formula (BoundedFormula.constantsVarsEquiv φ) _⟩

/-- **Finite Constant Expansion Preserves Speciality**: If $M$ is a special $L$-structure, then
any expansion of $M$ to $L[[\mathrm{Fin}\,k]]$ is special. -/
theorem IsSpecial.withConstants_of_isExpansionOn [L[[Fin k]].Structure M]
    [(L.lhomWithConstants (Fin k)).IsExpansionOn M] (hspec : L.IsSpecial M) :
    L[[Fin k]].IsSpecial M := by
  obtain ⟨hinf, B, hmono, hunion, hsat⟩ := hspec
  have hex_lam₀ : ∃ lam₀ : { lam : Cardinal.{w} // lam < #M },
      ∀ i : Fin k, (L.con i : M) ∈ B lam₀ := by
    classical
    have hex_i : ∀ i : Fin k, ∃ lam : { lam : Cardinal.{w} // lam < #M },
        (L.con i : M) ∈ B lam := fun i ↦ hunion (L.con i : M)
    by_cases hk : k = 0
    · subst hk
      exact ⟨⟨0, Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk M)⟩, fun i ↦ i.elim0⟩
    · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
      let idx : Fin k → Cardinal.{w} := fun i ↦ (Classical.choose (hex_i i)).1
      exact ⟨⟨Finset.univ.sup' hne idx,
        (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (Classical.choose (hex_i i)).2⟩, fun i ↦
        hmono _ _ (Finset.le_sup' idx (Finset.mem_univ i)) (Classical.choose_spec (hex_i i))⟩
  obtain ⟨lam₀, hlam₀⟩ := hex_lam₀
  have hadd_lt : ∀ lam : { lam : Cardinal.{w} // lam < #M },
      lam.1 + (k : Cardinal.{w}) < #M := fun lam ↦
    (lt_or_ge lam.1 ℵ₀).elim
      (fun hfin ↦ (Cardinal.add_lt_aleph0 hfin Cardinal.natCast_lt_aleph0).trans_le
        (Cardinal.aleph0_le_mk M))
      (fun hinf' ↦ by
        rw [Cardinal.add_eq_left hinf' (Cardinal.natCast_le_aleph0.trans hinf')]; exact lam.2)
  let shift : { lam : Cardinal.{w} // lam < #M } → { lam : Cardinal.{w} // lam < #M } :=
    fun lam ↦ ⟨max (lam.1 + (k : Cardinal.{w})) lam₀.1, max_lt (hadd_lt lam) lam₀.2⟩
  have hc_shift : ∀ lam (i : Fin k), (L.con i : M) ∈ B (shift lam) := fun lam i ↦
    hmono lam₀ (shift lam) (le_max_right _ _) (hlam₀ i)
  refine ⟨hinf, fun lam ↦ expandElementarySubstructure (B (shift lam)) (hc_shift lam),
    fun lam₁ lam₂ hle ↦
      hmono (shift lam₁) (shift lam₂) (max_le_max_right _ (add_le_add hle le_rfl)),
    fun x ↦ let ⟨lam, hmem⟩ := hunion x;
      ⟨lam, hmono lam (shift lam) (le_trans le_self_add (le_max_left _ _)) hmem⟩, fun lam ↦ ?_⟩
  let S' := expandElementarySubstructure (B (shift lam)) (hc_shift lam)
  let _ : L.Structure S' := (B (shift lam)).inducedStructure
  have hExp : (L.lhomWithConstants (Fin k)).IsExpansionOn S' :=
    ⟨fun _ _ ↦ Subtype.ext (withConstants_funMap_sumInl (L := L) (M := M)),
     fun r x ↦ withConstants_relMap_sumInl (L := L) (M := M) (R := r) (x := Subtype.val ∘ x)⟩
  exact IsLambdaSaturated.withConstants_of_isExpansionOn
    ((hsat (shift lam)).mono (Order.succ_le_succ (le_max_left _ _)))

/-- **Finite Constant Expansion Preserves Speciality (Explicit Tuple Form)**: For any special
$L$-structure $M$ and tuple $a : \mathrm{Fin}\,k \to M$, the expanded structure on $M$ in
$L[[\mathrm{Fin}\,k]]$ interpreting the new constants via $a$ is special. -/
theorem IsSpecial.withConstants (a : Fin k → M) (hspec : L.IsSpecial M) :
    @IsSpecial L[[Fin k]] M (@withConstantsStructure L M _ (Fin k) (constantsOn.structure a)) := by
  let _ : (constantsOn (Fin k)).Structure M := constantsOn.structure a
  exact hspec.withConstants_of_isExpansionOn

end FiniteConstantExpansion

section Witnesses

/-- Over `FirstOrder.Language.constantsOn` on any infinite carrier $K$, $K$ is not $1$-saturated. -/
theorem not_isLambdaSaturated_constantsOn_one_of_infinite {K : Type*} [Infinite K] :
    ¬ (Language.constantsOn K).IsLambdaSaturated K 1 := by
  intro hsat
  obtain ⟨N, ⟨e⟩, hN⟩ := exists_elementaryEmbedding_card_eq_of_ge (Language.constantsOn K) K
    (Order.succ #K) (by simp [Language.card_constantsOn, Order.le_succ]) (by simp [Order.le_succ])
  have hrange : #(range e) = #K := by simpa using Cardinal.mk_range_eq_of_injective e.injective
  have hex_b : ∃ b : N, b ∉ range e := by
    by_contra! hall
    exact (hrange.trans_lt (hN ▸ Order.lt_succ #K)).ne
      (by rw [Set.eq_univ_of_forall hall, Cardinal.mk_univ])
  obtain ⟨b, hb⟩ := hex_b
  obtain ⟨c, hc⟩ := (isLambdaSaturated_iff.mp hsat) e (by simp : #PEmpty < (1 : Cardinal))
    PEmpty.elim b
  rw [elementarilyEquivalentOnTuples_iff] at hc
  let c' : (Language.constantsOn K).Constants := c
  let φ : (Language.constantsOn K).Formula (PEmpty ⊕ Unit) :=
    (Term.var (Sum.inl (Sum.inr ()))).bdEqual (Constants.term c')
  have hb_real : φ.Realize (Sum.elim (e ∘ PEmpty.elim) (fun _ : Unit ↦ b)) :=
    (hc φ).mp (by simp [φ, Formula.Realize]; rfl)
  simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Term.realize_constants] at hb_real
  exact hb ⟨c, (e.toHom.map_constants c').trans hb_real.symm⟩

/-- Over `FirstOrder.Language.constantsOn` on any carrier $K$, $K$ is not special. -/
theorem not_isSpecial_constantsOn_of_infinite {K : Type*} :
    ¬ (Language.constantsOn K).IsSpecial K := by
  rintro ⟨hinf, B, _, _, hsat⟩
  let lam0 : { lam : Cardinal // lam < #K } :=
    ⟨0, Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk K)⟩
  have hfull : ∀ k : K, k ∈ B lam0 := fun k ↦
    (B lam0).toSubstructure.fun_mem (n := 0) k Fin.elim0 fun i ↦ i.elim0
  let eqv : B lam0 ≃[Language.constantsOn K] K :=
    { toFun := Subtype.val, invFun := fun k ↦ ⟨k, hfull k⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_fun' := fun {n} f _ ↦ match n, f with
        | 0, _ => rfl | _ + 1, f => IsEmpty.elim inferInstance f
      map_rel' := fun r _ ↦ IsEmpty.elim inferInstance r }
  exact not_isLambdaSaturated_constantsOn_one_of_infinite
    (eqv.isLambdaSaturated_iff.mp (by simpa [lam0] using hsat lam0))

/-- Negative witness: $\mathbb{N}$ with all elements named by constants is infinite, not special. -/
theorem exists_infinite_not_isSpecial :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Infinite M) (_ : L.Structure M), ¬ L.IsSpecial M :=
  ⟨Language.constantsOn ℕ, ℕ, inferInstance, inferInstance, not_isSpecial_constantsOn_of_infinite⟩

/-- Concrete first-order reduct on `Language.order` reversing $\le$ to its dual $\ge$. -/
def orderDualReduct : FirstOrderReduct Language.order Language.order where
  relFormula := fun {n} r ↦ match n, r with
    | 2, .le => (leSymb : Language.order.Relations 2).boundedFormula₂
        (Term.var (Sum.inl 1)) (Term.var (Sum.inl 0))
  funFormula f := IsEmpty.elim inferInstance f

/-- Definitional unfolding of `FirstOrder.Language.orderDualReduct`. -/
lemma orderDualReduct_def :
    orderDualReduct = ⟨fun {n} r ↦ match n, r with
        | 2, .le => (leSymb : Language.order.Relations 2).boundedFormula₂
            (Term.var (Sum.inl 1)) (Term.var (Sum.inl 0)),
      fun f ↦ IsEmpty.elim inferInstance f⟩ := rfl

/-- Relation formula of `FirstOrder.Language.orderDualReduct` on `leSymb`. -/
@[simp, grind =] lemma orderDualReduct_relFormula :
    orderDualReduct.relFormula (leSymb : Language.order.Relations 2) =
      (leSymb : Language.order.Relations 2).boundedFormula₂
        (Term.var (Sum.inl 1)) (Term.var (Sum.inl 0)) := rfl

/-- `FirstOrder.Language.orderDualReduct` is functional in every `Language.order`-structure. -/
theorem isFunctional_orderDualReduct (M : Type*) [Language.order.Structure M] :
    orderDualReduct.IsFunctional M := orderDualReduct.isFunctional_of_isRelational M

/-- In any ordered structure `(M, ≤)`, `orderDualReduct` interprets `leSymb` as `x₁ ≤ x₀`. -/
theorem orderDualReduct_toStructure_relMap {M : Type*} [LE M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] (x : Fin 2 → M) :
    @Structure.RelMap Language.order M
      (orderDualReduct.toStructure M (isFunctional_orderDualReduct M)) 2 leSymb x ↔
      x 1 ≤ x 0 := by simp [FirstOrderReduct.toStructure_relMap, Formula.Realize]

/-- Concrete positive witness: $(\mathbb{N}, \le)$ admits a special elementary extension $N$ whose
dual-order reduct (`orderDualReduct`) and $1$-constant expansions are all special. -/
theorem exists_special_order_and_dual_reduct :
    ∃ (N : Type) (sN : Language.order.Structure N)
      (_ : @ElementaryEmbedding Language.order ℕ N (orderStructure ℕ) sN),
      @IsSpecial Language.order N sN ∧
      @IsSpecial Language.order N (orderDualReduct.toStructure N (isFunctional_orderDualReduct N)) ∧
      ∀ a : Fin 1 → N, @IsSpecial (Language.order[[Fin 1]]) N
        (@withConstantsStructure Language.order N sN (Fin 1) (constantsOn.structure a)) := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  obtain ⟨N, sN, e, hspec⟩ := Language.order.exists_elementaryEmbedding_isSpecial ℕ
  exact ⟨N, sN, e, hspec, hspec.reduct orderDualReduct (isFunctional_orderDualReduct N),
    fun a ↦ hspec.withConstants a⟩

/-- Negative witness for `FirstOrderReduct.IsFunctional`: defining a constant by $\bot$ fails on
$\mathbb{N}$. -/
theorem exists_nontrivial_not_isFunctional_reduct :
    ∃ (R : FirstOrderReduct Language.empty (Language.constantsOn Unit)),
      ¬ @FirstOrderReduct.IsFunctional Language.empty (Language.constantsOn Unit) R ℕ
        Language.emptyStructure := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  refine ⟨⟨fun r ↦ IsEmpty.elim inferInstance r, fun _ ↦ ⊥⟩, fun hR ↦ ?_⟩
  obtain ⟨_, hy, -⟩ := hR (n := 0) () Fin.elim0
  exact hy

end Witnesses

end FirstOrder.Language
