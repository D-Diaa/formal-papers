module

public import PaperLib.SetTheory.InnerModel.MostowskiCollapse
public import PaperLib.SetTheory.IteratedProperForcing.Supercompact

/-!
# Class Ultrapowers, Łoś's Theorem, and Mostowski Collapse

Class ultrapower construction (under standard Lean axioms) for $\kappa$-complete ultrafilters:

1. **Class ultrapower and Łoś's theorem**: for any ultrafilter `U : Ultrafilter I`, the quotient
   `Ultrafilter.Ult U` with membership `Ultrafilter.ultMem U` satisfies Łoś's theorem with
   arbitrary parameter types, extensionality, local `Small.{u}` predecessor fibers, and
   well-foundedness whenever `U` is $\kappa$-complete for $\aleph_0 < \kappa$.
2. **Mostowski collapse and inner-model structure**: collapsing `(Ult U, ultMem U)` via
   `ZFSet.mostowskiCollapse` yields a transitive $\mathrm{ZFC}$ inner model `Ultrafilter.ultModel`
   and an elementary embedding `Ultrafilter.ultEmbed : V → ultModel` fixing all ordinals `< κ`
   (and all of $V_\kappa$ when $\kappa$ is strongly inaccessible).

## Main declarations

- `Ultrafilter.ultSetoid`, `Ultrafilter.Ult`, `Ultrafilter.ultMem`,
  `Ultrafilter.realize_boundedFormula_ult_iff`, `Ultrafilter.isExtensional_ultMem`,
  `Ultrafilter.small_ultMem_pred`, `Ultrafilter.wellFounded_ultMem`.
- `Ultrafilter.ultCollapse`, `Ultrafilter.ultModel`, `Ultrafilter.ultEmbed`,
  `Ultrafilter.isElementaryEmbedding_ultEmbed`, `Ultrafilter.isInnerModelZFC_ultModel`,
  `Ultrafilter.ultEmbed_toZFSet_eq_self`, `Ultrafilter.ultEmbed_eq_self_of_mem_vonNeumann`.
-/

@[expose] public section

universe u w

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

/-! ### 1. Ultrapower Quotient, Łoś's Theorem, and Well-Foundedness -/

namespace Ultrafilter

section UltrapowerCore

variable {I : Type u} (U : Ultrafilter I)

/-- The `U`-almost-everywhere equality setoid on `I → ZFSet.{u}`. -/
def ultSetoid : Setoid (I → ZFSet.{u}) where
  r f g := {x : I | f x = g x} ∈ U
  iseqv :=
    { refl := fun _ ↦ by
        have h : ({x : I | True} : Set I) ∈ U := U.univ_sets
        exact Filter.mem_of_superset h fun _ _ ↦ rfl
      symm := fun h ↦ Filter.mem_of_superset h fun _ hx ↦ hx.symm
      trans := fun h₁ h₂ ↦ Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨hx₁, hx₂⟩ ↦
        hx₁.trans hx₂ }

/-- The class ultrapower carrier `Ult U = (I → ZFSet.{u}) / ~_U`. -/
abbrev Ult : Type (u + 1) := Quotient (ultSetoid U)

@[simp]
theorem ult_mk_eq {f g : I → ZFSet.{u}} :
    (Quotient.mk (ultSetoid U) f : Ult U) = Quotient.mk (ultSetoid U) g ↔
      {x : I | f x = g x} ∈ U :=
  Quotient.eq

/-- The ultrapower membership relation `∈_U` on `Ult U`. -/
def ultMem : Ult U → Ult U → Prop :=
  Quotient.lift₂ (fun f g : I → ZFSet.{u} ↦ {x : I | f x ∈ g x} ∈ U) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun hm ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem h₁ h₂) hm)
        fun _ ⟨⟨e₁, e₂⟩, hxm⟩ ↦ by
          dsimp only [Set.mem_ofPred_eq] at e₁ e₂ hxm ⊢
          exact e₁ ▸ e₂ ▸ hxm,
      fun hm ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem h₁ h₂) hm)
        fun _ ⟨⟨e₁, e₂⟩, hxm⟩ ↦ by
          dsimp only [Set.mem_ofPred_eq] at e₁ e₂ hxm ⊢
          exact e₁.symm ▸ e₂.symm ▸ hxm⟩

@[simp]
theorem ultMem_mk {f g : I → ZFSet.{u}} :
    ultMem U (Quotient.mk (ultSetoid U) f) (Quotient.mk (ultSetoid U) g) ↔
      {x : I | f x ∈ g x} ∈ U :=
  Iff.rfl

private lemma ult_term_realize {β : Type w} {n : ℕ}
    (t : Language.set.Term (β ⊕ Fin n)) (v : β → I → ZFSet.{u}) (fs : Fin n → I → ZFSet.{u}) :
    @Term.realize Language.set (Ult U) (setStructureOfRel (ultMem U)) _
        (Sum.elim (fun b ↦ Quotient.mk (ultSetoid U) (v b))
          (fun i ↦ Quotient.mk (ultSetoid U) (fs i))) t =
      Quotient.mk (ultSetoid U)
        (fun x ↦ t.realize (Sum.elim (fun b ↦ v b x) (fun i ↦ fs i x))) := by
  cases t with
  | var a => cases a <;> rfl
  | func f _ => exact Empty.elim f

/-- **Łoś's theorem** for `Language.set.BoundedFormula` with arbitrary parameter type `β` over
`(Ult U, setStructureOfRel (ultMem U))`. -/
theorem realize_boundedFormula_ult_iff {β : Type w} {n : ℕ}
    (φ : Language.set.BoundedFormula β n) (v : β → I → ZFSet.{u}) (fs : Fin n → I → ZFSet.{u}) :
    @BoundedFormula.Realize Language.set (Ult U) (setStructureOfRel (ultMem U)) β n φ
        (fun b ↦ Quotient.mk (ultSetoid U) (v b)) (fun i ↦ Quotient.mk (ultSetoid U) (fs i)) ↔
      {x : I | φ.Realize (fun b ↦ v b x) (fun i ↦ fs i x)} ∈ U := by
  classical
  induction φ with
  | falsum =>
    simp only [BoundedFormula.Realize, Set.ofPred_false, U.empty_notMem]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize, ult_term_realize, ult_mk_eq]
  | rel R ts =>
    cases R
    simp only [BoundedFormula.Realize, relMap_memSymb_setStructureOfRel, ult_term_realize,
      ultMem_mk]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize]
    rw [ih₁, ih₂]
    constructor
    · intro himp
      rcases U.mem_or_compl_mem {x : I | φ₁.Realize (fun b ↦ v b x) (fun i ↦ fs i x)} with h | h
      · exact Filter.mem_of_superset (himp h) fun _ hx _ ↦ hx
      · exact Filter.mem_of_superset h fun _ hx h1 ↦ (hx h1).elim
    · intro h h1
      exact Filter.mem_of_superset (Filter.inter_mem h h1) fun _ ⟨hx, hx1⟩ ↦ hx hx1
  | all ψ ih =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro hall
      by_contra hnot
      have hcompl : {x : I | ¬ ∀ a : ZFSet.{u},
          ψ.Realize (fun b ↦ v b x) (Fin.snoc (fun i ↦ fs i x) a)} ∈ U :=
        Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have hex : ∀ x, (¬ ∀ a : ZFSet.{u},
          ψ.Realize (fun b ↦ v b x) (Fin.snoc (fun i ↦ fs i x) a)) →
          ∃ a : ZFSet.{u}, ¬ ψ.Realize (fun b ↦ v b x) (Fin.snoc (fun i ↦ fs i x) a) :=
        fun _ hx ↦ not_forall.mp hx
      let g : I → ZFSet.{u} := fun x ↦
        if hx : ¬ ∀ a : ZFSet.{u},
            ψ.Realize (fun b ↦ v b x) (Fin.snoc (fun i ↦ fs i x) a) then
          Classical.choose (hex x hx)
        else ∅
      have hg_all := hall (Quotient.mk (ultSetoid U) g)
      have hsnoc : Fin.snoc (fun i ↦ Quotient.mk (ultSetoid U) (fs i))
          (Quotient.mk (ultSetoid U) g) =
          fun j ↦ Quotient.mk (ultSetoid U) (Fin.snoc (α := fun _ ↦ I → ZFSet.{u}) fs g j) := by
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      rw [hsnoc, ih] at hg_all
      have hinter := Filter.inter_mem hcompl hg_all
      obtain ⟨x, hxC, hxg⟩ := U.nonempty_of_mem hinter
      have hsnoc_x : (fun i ↦ Fin.snoc (α := fun _ ↦ I → ZFSet.{u}) fs g i x) =
          Fin.snoc (fun i ↦ fs i x) (g x) := by
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      dsimp only [Set.mem_ofPred_eq] at hxC hxg
      rw [hsnoc_x] at hxg
      have hg_spec : ¬ ψ.Realize (fun b ↦ v b x) (Fin.snoc (fun i ↦ fs i x) (g x)) := by
        dsimp only [g]
        rw [dite_eq_left hxC]
        exact Classical.choose_spec (hex x hxC)
      exact hg_spec hxg
    · intro h a
      refine Quotient.inductionOn a fun g ↦ ?_
      have hsnoc : Fin.snoc (fun i ↦ Quotient.mk (ultSetoid U) (fs i))
          (Quotient.mk (ultSetoid U) g) =
          fun j ↦ Quotient.mk (ultSetoid U) (Fin.snoc (α := fun _ ↦ I → ZFSet.{u}) fs g j) := by
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      rw [hsnoc, ih]
      refine Filter.mem_of_superset h fun x hx ↦ ?_
      have hsnoc_x : (fun i ↦ Fin.snoc (α := fun _ ↦ I → ZFSet.{u}) fs g i x) =
          Fin.snoc (fun i ↦ fs i x) (g x) := by
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      dsimp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hsnoc_x]
      exact hx (g x)

/-- The ultrapower membership relation `ultMem U` is extensional. -/
theorem isExtensional_ultMem : Relation.IsExtensional (ultMem U) where
  extensional a b h := by
    classical
    refine Quotient.inductionOn₂ a b (fun f g h ↦ ?_) h
    rw [ult_mk_eq]
    by_contra hnot
    have hne : {x : I | f x ≠ g x} ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    have hex : ∀ x, f x ≠ g x → ∃ z : ZFSet.{u}, ¬ (z ∈ f x ↔ z ∈ g x) := fun x hx ↦ by
      by_contra! hall
      exact hx (ZFSet.ext hall)
    let k : I → ZFSet.{u} := fun x ↦
      if hx : f x ≠ g x then Classical.choose (hex x hx) else ∅
    have hk_spec : ∀ x (hx : f x ≠ g x), ¬ (k x ∈ f x ↔ k x ∈ g x) := fun x hx ↦ by
      dsimp only [k]
      rw [dite_eq_left hx]
      exact Classical.choose_spec (hex x hx)
    have hiff := h (Quotient.mk (ultSetoid U) k)
    simp only [ultMem_mk] at hiff
    rcases U.mem_or_compl_mem {x : I | k x ∈ f x} with hf | hf
    · have hg := hiff.mp hf
      obtain ⟨x, ⟨hxne, hxf⟩, hxg⟩ :=
        U.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hne hf) hg)
      exact hk_spec x hxne ⟨fun _ ↦ hxg, fun _ ↦ hxf⟩
    · have hg : {x : I | k x ∉ g x} ∈ U :=
        Ultrafilter.compl_mem_iff_notMem.mpr fun hgm ↦
          U.empty_notMem (Set.inter_compl_self _ ▸ Filter.inter_mem (hiff.mpr hgm) hf)
      obtain ⟨x, ⟨hxne, hxf⟩, hxg⟩ :=
        U.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hne hf) hg)
      exact hk_spec x hxne ⟨fun h' ↦ (hxf h').elim, fun h' ↦ (hxg h').elim⟩

/-- Every `ultMem U`-predecessor fiber is `u`-small (no Scott's trick needed for collapse). -/
theorem small_ultMem_pred (a : Ult U) : Small.{u} {b : Ult U // ultMem U b a} := by
  classical
  let f : I → ZFSet.{u} := Quotient.out a
  have hfa : Quotient.mk (ultSetoid U) f = a := Quotient.out_eq a
  let T : Type u := (x : I) → Option (Shrink.{u} (f x))
  let enc : {b : Ult U // ultMem U b a} → T := fun b x ↦
    let g := Quotient.out b.1
    if h : g x ∈ f x then some (equivShrink.{u} (f x) ⟨g x, h⟩) else none
  let dec : T → Ult U := fun t ↦
    Quotient.mk (ultSetoid U) fun x ↦
      match t x with
      | some y => ((equivShrink.{u} (f x)).symm y).1
      | none => ∅
  have hleft : ∀ b : {b : Ult U // ultMem U b a}, dec (enc b) = b.1 := fun b ↦ by
    have hbmem : {x : I | Quotient.out b.1 x ∈ f x} ∈ U := by
      have h : ultMem U (Quotient.mk (ultSetoid U) (Quotient.out b.1))
          (Quotient.mk (ultSetoid U) f) := by
        rw [Quotient.out_eq, hfa]
        exact b.2
      exact (ultMem_mk U).mp h
    rw [← Quotient.out_eq b.1, ult_mk_eq]
    refine Filter.mem_of_superset hbmem fun x hx ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    dsimp only [dec, enc]
    rw [dite_eq_left hx]
    simp
  refine small_of_injective (β := T) (f := enc) fun b₁ b₂ hEq ↦ Subtype.ext ?_
  rw [← hleft b₁, ← hleft b₂, hEq]

/-- If `U` is $\kappa$-complete with $\aleph_0 < \kappa$, then `ultMem U` is well-founded. -/
theorem wellFounded_ultMem {κ : Cardinal.{u}} (hω : ℵ₀ < κ)
    (hcomp : (U : Filter I).IsKappaComplete κ) : WellFounded (ultMem U) := by
  classical
  refine WellFounded.intro fun a₀ ↦ ?_
  by_contra hnot
  have hex : ∀ a : Ult U, ¬ Acc (ultMem U) a → ∃ b : Ult U, ultMem U b a ∧ ¬ Acc (ultMem U) b := by
    intro a ha
    by_contra! hall
    exact ha (Acc.intro a hall)
  let step : {a : Ult U // ¬ Acc (ultMem U) a} → {a : Ult U // ¬ Acc (ultMem U) a} := fun a ↦
    ⟨Classical.choose (hex a.1 a.2), (Classical.choose_spec (hex a.1 a.2)).2⟩
  let seq : ℕ → {a : Ult U // ¬ Acc (ultMem U) a} := Nat.rec ⟨a₀, hnot⟩ fun _ a ↦ step a
  have hchain : ∀ n : ℕ, ultMem U (seq (n + 1)).1 (seq n).1 := fun n ↦
    (Classical.choose_spec (hex (seq n).1 (seq n).2)).1
  let f : ℕ → I → ZFSet.{u} := fun n ↦ Quotient.out (seq n).1
  have hmem : ∀ n : ℕ, {x : I | f (n + 1) x ∈ f n x} ∈ (U : Filter I) := fun n ↦ by
    have h := hchain n
    rw [← Quotient.out_eq (seq (n + 1)).1, ← Quotient.out_eq (seq n).1, ultMem_mk] at h
    exact h
  have hcard : #(ULift.{u} ℕ) < κ := by simpa using hω
  have hinter : (⋂ n : ULift.{u} ℕ, {x : I | f (n.down + 1) x ∈ f n.down x}) ∈ (U : Filter I) :=
    hcomp hcard (fun n : ULift.{u} ℕ ↦ {x : I | f (n.down + 1) x ∈ f n.down x}) fun n ↦
      hmem n.down
  obtain ⟨x, hx⟩ := U.nonempty_of_mem hinter
  have hdec : ∀ n : ℕ, (f (n + 1) x).rank < (f n x).rank := fun n ↦
    ZFSet.rank_lt_of_mem (Set.mem_iInter.mp hx (ULift.up n))
  have hanti : StrictAnti (fun n : ℕ ↦ (f n x).rank) := strictAnti_nat_of_succ_lt hdec
  exact (RelEmbedding.wellFounded_iff_isEmpty.mp wellFounded_lt).false
    ⟨⟨fun n ↦ (f n x).rank, hanti.injective⟩, fun {a b} ↦ by
      change (f a x).rank < (f b x).rank ↔ b < a
      exact hanti.lt_iff_gt⟩

end UltrapowerCore

/-! ### 2. Mostowski Collapse, Target Inner Model, and Elementary Embedding -/

section CollapseModel

variable {I : Type u} (U : Ultrafilter I) (hwf : WellFounded (ultMem U))

/-- The Mostowski collapse map `π_U : Ult U → ZFSet.{u}`. -/
noncomputable def ultCollapse : Ult U → ZFSet.{u} :=
  @ZFSet.mostowskiCollapse.{u, u + 1} (Ult U) (ultMem U) hwf (small_ultMem_pred U)

/-- The transitive Mostowski image class `M_U = range(π_U) : ZFClass.{u}`. -/
noncomputable def ultModel : ZFClass.{u} :=
  @ZFSet.mostowskiImage.{u, u + 1} (Ult U) (ultMem U) hwf (small_ultMem_pred U)

/-- The canonical ultrapower elementary embedding `j_U : V → M_U`, `z ↦ π_U [fun _ ↦ z]`. -/
noncomputable def ultEmbed (z : ZFSet.{u}) : ZFSet.{u} :=
  ultCollapse U hwf (Quotient.mk (ultSetoid U) fun _ ↦ z)

theorem ultEmbed_def (z : ZFSet.{u}) :
    ultEmbed U hwf z = ultCollapse U hwf (Quotient.mk (ultSetoid U) fun _ ↦ z) :=
  rfl

@[simp]
theorem ultCollapse_mem_ultModel (a : Ult U) : ultCollapse U hwf a ∈ ultModel U hwf :=
  @ZFSet.mostowskiCollapse_mem_mostowskiImage.{u, u + 1} (Ult U) (ultMem U) hwf
    (small_ultMem_pred U) a

@[simp]
theorem ultEmbed_mem_ultModel (z : ZFSet.{u}) : ultEmbed U hwf z ∈ ultModel U hwf :=
  ultCollapse_mem_ultModel U hwf _

@[simp]
theorem isTransitiveClass_ultModel : (ultModel U hwf).IsTransitiveClass :=
  @ZFSet.isTransitiveClass_mostowskiImage.{u, u + 1} (Ult U) (ultMem U) hwf (small_ultMem_pred U)

@[simp]
theorem ultCollapse_inj {a b : Ult U} :
    ultCollapse U hwf a = ultCollapse U hwf b ↔ a = b :=
  (@ZFSet.mostowskiCollapse_injective.{u, u + 1} (Ult U) (ultMem U) hwf
    (small_ultMem_pred U) (isExtensional_ultMem U)).eq_iff

@[simp]
theorem ultCollapse_mem_iff {a b : Ult U} :
    ultCollapse U hwf a ∈ ultCollapse U hwf b ↔ ultMem U a b :=
  @ZFSet.mostowskiCollapse_mem_mostowskiCollapse_iff.{u, u + 1} (Ult U) (ultMem U) hwf
    (small_ultMem_pred U) (isExtensional_ultMem U) b a

theorem mem_ultCollapse_iff {a : Ult U} {z : ZFSet.{u}} :
    z ∈ ultCollapse U hwf a ↔ ∃ b : Ult U, ultMem U b a ∧ ultCollapse U hwf b = z :=
  @ZFSet.mem_mostowskiCollapse_iff.{u, u + 1} (Ult U) (ultMem U) hwf (small_ultMem_pred U) a z

theorem mem_ultCollapse_mk_iff {f : I → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ ultCollapse U hwf (Quotient.mk (ultSetoid U) f) ↔
      ∃ g : I → ZFSet.{u}, {x : I | g x ∈ f x} ∈ U ∧
        ultCollapse U hwf (Quotient.mk (ultSetoid U) g) = z := by
  rw [mem_ultCollapse_iff]
  exact ⟨fun ⟨b, hb, hEq⟩ ↦ Quotient.inductionOn b (fun g hb hEq ↦ ⟨g, hb, hEq⟩) hb hEq,
    fun ⟨g, hg, hEq⟩ ↦ ⟨Quotient.mk (ultSetoid U) g, hg, hEq⟩⟩

theorem mem_ultModel_iff {z : ZFSet.{u}} :
    z ∈ ultModel U hwf ↔
      ∃ f : I → ZFSet.{u}, ultCollapse U hwf (Quotient.mk (ultSetoid U) f) = z := by
  change (∃ a : Ult U, ultCollapse U hwf a = z) ↔ _
  exact ⟨fun ⟨a, ha⟩ ↦ Quotient.inductionOn a (fun f hf ↦ ⟨f, hf⟩) ha,
    fun ⟨f, hf⟩ ↦ ⟨Quotient.mk (ultSetoid U) f, hf⟩⟩

@[simp]
theorem ultCollapse_empty :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun _ ↦ (∅ : ZFSet.{u})) = ∅ := by
  ext z
  simp only [mem_ultCollapse_mk_iff, ZFSet.notMem_empty, Set.ofPred_false, U.empty_notMem,
    false_and, exists_false]

/-- The Mostowski collapse commutes with pointwise unordered pairs in `Ult U`. -/
theorem ultCollapse_upair (f g : I → ZFSet.{u}) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ ({f x, g x} : ZFSet.{u})) =
      {ultCollapse U hwf (Quotient.mk (ultSetoid U) f),
       ultCollapse U hwf (Quotient.mk (ultSetoid U) g)} := by
  ext z
  rw [mem_ultCollapse_mk_iff, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hunion : ({x : I | h x = f x} ∪ {x : I | h x = g x}) ∈ U :=
      Filter.mem_of_superset hh fun x hx ↦ by
        simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hx
    rcases U.union_mem_iff.mp hunion with hf | hg
    · exact .inl ((ultCollapse_inj U hwf).mpr ((ult_mk_eq U).mpr hf))
    · exact .inr ((ultCollapse_inj U hwf).mpr ((ult_mk_eq U).mpr hg))
  · rintro (rfl | rfl)
    · exact ⟨f, Filter.mem_of_superset U.univ_sets fun _ _ ↦ by simp, rfl⟩
    · exact ⟨g, Filter.mem_of_superset U.univ_sets fun _ _ ↦ by simp, rfl⟩

/-- The Mostowski collapse commutes with pointwise Kuratowski ordered pairs in `Ult U`. -/
theorem ultCollapse_pair (f g : I → ZFSet.{u}) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ ZFSet.pair (f x) (g x)) =
      ZFSet.pair (ultCollapse U hwf (Quotient.mk (ultSetoid U) f))
        (ultCollapse U hwf (Quotient.mk (ultSetoid U) g)) := by
  have h1 : ∀ x, ZFSet.pair (f x) (g x) = ({{f x, f x}, {f x, g x}} : ZFSet.{u}) := fun x ↦ by
    simp [ZFSet.pair]
  simp_rw [h1, ultCollapse_upair, ZFSet.pair]
  congr 1
  ext; simp

/-- The Mostowski collapse commutes with pointwise set union `sUnion` in `Ult U`. -/
theorem ultCollapse_sUnion (f : I → ZFSet.{u}) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ (f x).sUnion) =
      (ultCollapse U hwf (Quotient.mk (ultSetoid U) f)).sUnion := by
  classical
  ext z
  rw [mem_ultCollapse_mk_iff, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hex : ∀ x, h x ∈ (f x).sUnion → ∃ w ∈ f x, h x ∈ w := fun _ hx ↦
      ZFSet.mem_sUnion.mp hx
    let w : I → ZFSet.{u} := fun x ↦
      if hx : h x ∈ (f x).sUnion then Classical.choose (hex x hx) else ∅
    refine ⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) w), ?_, ?_⟩
    · rw [ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hh fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [w]
        rw [dite_eq_left hx]
        exact (Classical.choose_spec (hex x hx)).1
    · rw [ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hh fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [w]
        rw [dite_eq_left hx]
        exact (Classical.choose_spec (hex x hx)).2
  · rintro ⟨w, hwf_mem, hzw⟩
    obtain ⟨wf, hwfU, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hwf_mem
    obtain ⟨h, hhU, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hzw
    refine ⟨h, Filter.mem_of_superset (Filter.inter_mem hwfU hhU) fun x ⟨h1, h2⟩ ↦
      ZFSet.mem_sUnion.mpr ⟨wf x, h1, h2⟩, rfl⟩

/-- The Mostowski collapse commutes with pointwise set difference in `Ult U`. -/
theorem ultCollapse_sdiff (f g : I → ZFSet.{u}) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ f x \ g x) =
      ultCollapse U hwf (Quotient.mk (ultSetoid U) f) \
        ultCollapse U hwf (Quotient.mk (ultSetoid U) g) := by
  ext z
  rw [mem_ultCollapse_mk_iff, ZFSet.mem_sdiff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(ultCollapse_mem_iff U hwf).mpr (Filter.mem_of_superset hh fun _ hx ↦
        (ZFSet.mem_sdiff.mp hx).1), fun hmem ↦ ?_⟩
    have hg : {x : I | h x ∈ g x} ∈ U := (ultCollapse_mem_iff U hwf).mp hmem
    obtain ⟨x, hx1, hx2⟩ := U.nonempty_of_mem (Filter.inter_mem hh hg)
    exact (ZFSet.mem_sdiff.mp hx1).2 hx2
  · rintro ⟨hf, hng⟩
    obtain ⟨h, hhU, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hf
    have hngU : {x : I | h x ∉ g x} ∈ U :=
      Ultrafilter.compl_mem_iff_notMem.mpr fun hm ↦ hng ((ultCollapse_mem_iff U hwf).mpr hm)
    exact ⟨h, Filter.mem_of_superset (Filter.inter_mem hhU hngU) fun _ ⟨h1, h2⟩ ↦
      ZFSet.mem_sdiff.mpr ⟨h1, h2⟩, rfl⟩

/-- The Mostowski collapse commutes with pointwise Cartesian products in `Ult U`. -/
theorem ultCollapse_prod (f g : I → ZFSet.{u}) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ (f x).prod (g x)) =
      (ultCollapse U hwf (Quotient.mk (ultSetoid U) f)).prod
        (ultCollapse U hwf (Quotient.mk (ultSetoid U) g)) := by
  classical
  ext z
  rw [mem_ultCollapse_mk_iff, ZFSet.mem_prod]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hex : ∀ x, h x ∈ (f x).prod (g x) →
        ∃ a ∈ f x, ∃ b ∈ g x, h x = ZFSet.pair a b := fun _ hx ↦ ZFSet.mem_prod.mp hx
    let a : I → ZFSet.{u} := fun x ↦
      if hx : h x ∈ (f x).prod (g x) then Classical.choose (hex x hx) else ∅
    let b : I → ZFSet.{u} := fun x ↦
      if hx : h x ∈ (f x).prod (g x) then
        Classical.choose (Classical.choose_spec (hex x hx)).2
      else ∅
    refine ⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) a), ?_,
      ultCollapse U hwf (Quotient.mk (ultSetoid U) b), ?_, ?_⟩
    · rw [ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hh fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [a]
        rw [dite_eq_left hx]
        exact (Classical.choose_spec (hex x hx)).1
    · rw [ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hh fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [b]
        rw [dite_eq_left hx]
        exact (Classical.choose_spec (Classical.choose_spec (hex x hx)).2).1
    · rw [← ultCollapse_pair, ultCollapse_inj, ult_mk_eq]
      exact Filter.mem_of_superset hh fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [a, b]
        rw [dite_eq_left hx, dite_eq_left hx]
        exact (Classical.choose_spec (Classical.choose_spec (hex x hx)).2).2
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨af, haf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp ha
    obtain ⟨bf, hbf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hb
    exact ⟨fun x ↦ ZFSet.pair (af x) (bf x),
      Filter.mem_of_superset (Filter.inter_mem haf hbf) fun _ ⟨h1, h2⟩ ↦
        ZFSet.pair_mem_prod.mpr ⟨h1, h2⟩,
      ultCollapse_pair U hwf af bf⟩

/-- `ultEmbed U hwf : Set.univ → ultModel U hwf` is an elementary $\mathcal{L}_{\in}$-embedding. -/
theorem isElementaryEmbedding_ultEmbed :
    ZFClass.IsElementaryEmbedding Set.univ (ultModel U hwf) (ultEmbed U hwf) := by
  refine ⟨fun z _ ↦ ultEmbed_mem_ultModel U hwf z, fun n φ xs ↦ ?_⟩
  let iso := @ZFSet.mostowskiRelIso.{u, u + 1} (Ult U) (ultMem U) hwf
    (small_ultMem_pred U) (isExtensional_ultMem U)
  have huniv := ZFClass.realize_boundedFormula_univ_iff φ Empty.elim xs
  have h2 : Subtype.val ∘ (Empty.elim : Empty → (Set.univ : ZFClass.{u})) = Empty.elim :=
    funext fun e ↦ e.elim
  rw [h2] at huniv
  have hcol := @ZFSet.realize_boundedFormula_mostowskiCollapse_iff.{u, u + 1, 0}
    (Ult U) (ultMem U) hwf (small_ultMem_pred U) (isExtensional_ultMem U) Empty n φ
    Empty.elim (fun i ↦ Quotient.mk (ultSetoid U) fun _ ↦ (xs i).1)
  have hcomp_e : iso ∘ (Empty.elim : Empty → Ult U) = Empty.elim := funext fun e ↦ e.elim
  have hcomp_xs : iso ∘ (fun i ↦ Quotient.mk (ultSetoid U) fun _ ↦ (xs i).1) =
      fun i ↦ ⟨ultEmbed U hwf (xs i).1, ultEmbed_mem_ultModel U hwf (xs i).1⟩ := rfl
  rw [hcomp_e, hcomp_xs] at hcol
  have hlos := realize_boundedFormula_ult_iff U φ (Empty.elim : Empty → I → ZFSet.{u})
    (fun i _ ↦ (xs i).1)
  have hlos_e : (fun b : Empty ↦ Quotient.mk (ultSetoid U) (Empty.elim b)) = Empty.elim :=
    funext fun e ↦ e.elim
  have hlos_e2 : ∀ x : I, (fun b : Empty ↦ (Empty.elim : Empty → I → ZFSet.{u}) b x) = Empty.elim :=
    fun _ ↦ funext fun e ↦ e.elim
  simp_rw [hlos_e, hlos_e2] at hlos
  have hconst : φ.Realize Empty.elim (Subtype.val ∘ xs) ↔
      {x : I | φ.Realize Empty.elim (fun i ↦ (xs i).1)} ∈ U := by
    by_cases hp : φ.Realize Empty.elim (fun i ↦ (xs i).1)
    · simp only [Function.comp_def, hp, true_iff, Set.ofPred_true]
      exact U.univ_sets
    · simp [Function.comp_def, hp]
  exact huniv.symm.trans (hconst.trans (hlos.symm.trans hcol.symm))

/-- The collapsed ultrapower `ultModel U hwf` is an inner model of $\mathrm{ZFC}$. -/
theorem isInnerModelZFC_ultModel : (ultModel U hwf).IsInnerModelZFC := by
  classical
  have htr : (ultModel U hwf).IsTransitiveClass := isTransitiveClass_ultModel U hwf
  have hj : ZFClass.IsElementaryEmbedding Set.univ (ultModel U hwf) (ultEmbed U hwf) :=
    isElementaryEmbedding_ultEmbed U hwf
  have hrud : (ultModel U hwf).IsRudimentaryClosed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (ultCollapse_empty U hwf) ▸ ultCollapse_mem_ultModel U hwf _
    · have hω : ultEmbed U hwf ZFSet.omega = ZFSet.omega := by
        rw [ZFSet.omega_eq_toZFSet_omega0]
        exact hj.map_omega0_toZFSet htr
      exact hω ▸ ultEmbed_mem_ultModel U hwf ZFSet.omega
    · intro x y hx hy
      obtain ⟨f, rfl⟩ := (mem_ultModel_iff U hwf).mp hx
      obtain ⟨g, rfl⟩ := (mem_ultModel_iff U hwf).mp hy
      exact (ultCollapse_upair U hwf f g) ▸ ultCollapse_mem_ultModel U hwf _
    · intro x hx
      obtain ⟨f, rfl⟩ := (mem_ultModel_iff U hwf).mp hx
      exact (ultCollapse_sUnion U hwf f) ▸ ultCollapse_mem_ultModel U hwf _
    · intro x y hx hy
      obtain ⟨f, rfl⟩ := (mem_ultModel_iff U hwf).mp hx
      obtain ⟨g, rfl⟩ := (mem_ultModel_iff U hwf).mp hy
      exact (ultCollapse_sdiff U hwf f g) ▸ ultCollapse_mem_ultModel U hwf _
    · intro x y hx hy
      obtain ⟨f, rfl⟩ := (mem_ultModel_iff U hwf).mp hx
      obtain ⟨g, rfl⟩ := (mem_ultModel_iff U hwf).mp hy
      exact (ultCollapse_prod U hwf f g) ▸ ultCollapse_mem_ultModel U hwf _
  have halm : (ultModel U hwf).IsAlmostUniversal := by
    refine ZFClass.isAlmostUniversal_of_filtration
      (W := fun α ↦ ultEmbed U hwf (ZFSet.vonNeumann α)) ?_ ?_ fun α ↦
      ultEmbed_mem_ultModel U hwf _
    · intro α β hαβ
      exact (hj.map_subset_iff htr _ _).mpr (ZFSet.vonNeumann_subset_of_le hαβ)
    · ext z
      simp only [Set.mem_iUnion, SetLike.mem_coe]
      constructor
      · rintro ⟨α, hz⟩
        exact htr.mem_of_mem (ultEmbed_mem_ultModel U hwf _) hz
      · intro hz
        obtain ⟨f, rfl⟩ := (mem_ultModel_iff U hwf).mp hz
        refine ⟨⨆ x : I, Order.succ (f x).rank, ?_⟩
        rw [ultEmbed, ultCollapse_mem_iff, ultMem_mk]
        refine Filter.mem_of_superset U.univ_sets fun x _ ↦ ?_
        dsimp only [Set.mem_ofPred_eq]
        rw [ZFSet.mem_vonNeumann]
        exact (Order.lt_succ (f x).rank).trans_le
          (Ordinal.le_iSup (fun y : I ↦ Order.succ (f y).rank) x)
  have hcomp : (ultModel U hwf).SatisfiesComprehension := by
    rw [ZFClass.satisfiesComprehension_iff_boundedFormula]
    intro a ha φ
    obtain ⟨fa, rfl⟩ := (mem_ultModel_iff U hwf).mp ha
    let iso := @ZFSet.mostowskiRelIso.{u, u + 1} (Ult U) (ultMem U) hwf
      (small_ultMem_pred U) (isExtensional_ultMem U)
    let rep : ultModel U hwf → I → ZFSet.{u} := fun m ↦ Quotient.out (iso.symm m)
    have hrep : ∀ m : ultModel U hwf, iso (Quotient.mk (ultSetoid U) (rep m)) = m := fun m ↦
      (congrArg iso (Quotient.out_eq (iso.symm m))).trans (iso.apply_symm_apply m)
    have hcol_iff : ∀ h : I → ZFSet.{u},
        φ.Realize id ![⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) h),
          ultCollapse_mem_ultModel U hwf _⟩] ↔
        {x : I | φ.Realize (fun m ↦ rep m x) ![h x]} ∈ U := fun h ↦ by
      have h1 := @ZFSet.realize_boundedFormula_mostowskiCollapse_iff.{u, u + 1, u + 1}
        (Ult U) (ultMem U) hwf (small_ultMem_pred U) (isExtensional_ultMem U)
        (ultModel U hwf) 1 φ (fun m ↦ Quotient.mk (ultSetoid U) (rep m))
        ![Quotient.mk (ultSetoid U) h]
      have hcomp_v : iso ∘ (fun m : ultModel U hwf ↦ Quotient.mk (ultSetoid U) (rep m)) = id :=
        funext hrep
      have hcomp_xs : iso ∘ ![Quotient.mk (ultSetoid U) h] =
          ![⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) h),
            ultCollapse_mem_ultModel U hwf _⟩] := by
        funext i; fin_cases i; rfl
      change φ.Realize (iso ∘ (fun m ↦ Quotient.mk (ultSetoid U) (rep m)))
          (iso ∘ ![Quotient.mk (ultSetoid U) h]) ↔ _ at h1
      rw [hcomp_v, hcomp_xs] at h1
      have hlos := realize_boundedFormula_ult_iff U φ rep ![h]
      have hmk : (fun i : Fin 1 ↦ Quotient.mk (ultSetoid U) (![h] i)) =
          ![Quotient.mk (ultSetoid U) h] := by funext i; fin_cases i; rfl
      have hpt : ∀ x : I, (fun i : Fin 1 ↦ ![h] i x) = ![h x] := fun x ↦ by
        funext i; fin_cases i; rfl
      simp_rw [hmk, hpt] at hlos
      exact h1.trans hlos
    let g : I → ZFSet.{u} := fun x ↦
      (fa x).sep fun z ↦ φ.Realize (fun m ↦ rep m x) ![z]
    suffices hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U) g) =
        (ultCollapse U hwf (Quotient.mk (ultSetoid U) fa)).sep
          (fun z ↦ ∃ hz : z ∈ ultModel U hwf, φ.Realize id ![⟨z, hz⟩]) by
      exact hEq ▸ ultCollapse_mem_ultModel U hwf _
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      obtain ⟨h, hh, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
      have hfa_mem : {x : I | h x ∈ fa x} ∈ U :=
        Filter.mem_of_superset hh fun _ hx ↦ (ZFSet.mem_sep.mp hx).1
      have hφ_mem : {x : I | φ.Realize (fun m ↦ rep m x) ![h x]} ∈ U :=
        Filter.mem_of_superset hh fun _ hx ↦ (ZFSet.mem_sep.mp hx).2
      exact ⟨(ultCollapse_mem_iff U hwf).mpr hfa_mem, ultCollapse_mem_ultModel U hwf _,
        (hcol_iff h).mpr hφ_mem⟩
    · rintro ⟨hza, _, hφ⟩
      obtain ⟨h, hhfa, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hza
      have hlos := (hcol_iff h).mp hφ
      rw [ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset (Filter.inter_mem hhfa hlos) fun _ ⟨h1, h2⟩ ↦
        ZFSet.mem_sep.mpr ⟨Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2⟩
  have hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ ultModel U hwf := by
    let g : Ordinal.{u} → Ordinal.{u} := fun α ↦ (ultEmbed U hwf α.toZFSet).rank
    have hg_eq : ∀ α : Ordinal.{u}, (g α).toZFSet = ultEmbed U hwf α.toZFSet := fun α ↦
      (hj.isOrdinal_map htr (ZFSet.isOrdinal_toZFSet α)).toZFSet_rank_eq
    have hg_mono : StrictMono g := fun α β hαβ ↦ by
      rw [← Ordinal.toZFSet_mem_toZFSet_iff, hg_eq, hg_eq, hj.map_mem_iff trivial trivial]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hαβ
    intro α
    rcases (hg_mono.id_le α).eq_or_lt with hEq | hlt
    · dsimp only [id] at hEq
      rw [hEq, hg_eq]
      exact ultEmbed_mem_ultModel U hwf _
    · exact htr.mem_of_mem (ultEmbed_mem_ultModel U hwf α.toZFSet)
        (hg_eq α ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  have hchoice : (ultModel U hwf).SatisfiesChoice := by
    intro a ha h0
    obtain ⟨f, rfl⟩ := (mem_ultModel_iff U hwf).mp ha
    have h0U : {x : I | (∅ : ZFSet.{u}) ∉ f x} ∈ U :=
      (Ultrafilter.compl_mem_iff_notMem (s := {x : I | (∅ : ZFSet.{u}) ∈ f x})).mpr fun hm ↦
        h0 <| by
          rw [← ultCollapse_empty U hwf, ultCollapse_mem_iff, ultMem_mk]
          exact hm
    let ch : ZFSet.{u} → ZFSet.{u} := fun s ↦
      ZFSet.iUnion fun y : Shrink.{u} s ↦
        {ZFSet.pair ((equivShrink.{u} s).symm y).1
          (Classical.epsilon fun z : ZFSet.{u} ↦ z ∈ ((equivShrink.{u} s).symm y).1)}
    have hch_mem : ∀ {s : ZFSet.{u}} {u v : ZFSet.{u}},
        ZFSet.pair u v ∈ ch s ↔ u ∈ s ∧ v = Classical.epsilon fun z : ZFSet.{u} ↦ z ∈ u := by
      intro s u v
      simp only [ch, ZFSet.mem_iUnion, ZFSet.mem_singleton]
      constructor
      · rintro ⟨y, hp⟩
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective hp
        exact ⟨h1 ▸ ((equivShrink.{u} s).symm y).2, h1 ▸ h2⟩
      · rintro ⟨hu, rfl⟩
        exact ⟨equivShrink.{u} s ⟨u, hu⟩, by simp⟩
    have hch_eps : ∀ {s u : ZFSet.{u}}, (∅ : ZFSet.{u}) ∉ s → u ∈ s →
        (Classical.epsilon fun z : ZFSet.{u} ↦ z ∈ u) ∈ u := fun {s u} hs hu ↦
      Classical.epsilon_spec (by_contra fun hne ↦ hs <| by
        have hu0 : u = ∅ := by
          ext z; simp only [ZFSet.notMem_empty, iff_false]; exact fun hz ↦ hne ⟨z, hz⟩
        exact hu0 ▸ hu)
    refine ⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦ ch (f x)),
      ultCollapse_mem_ultModel U hwf _, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rw [← ultCollapse_sUnion, ← ultCollapse_prod]
      obtain ⟨h, hh, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hp
      rw [ultCollapse_mem_iff, ultMem_mk]
      refine Filter.mem_of_superset (Filter.inter_mem h0U hh) fun x ⟨hx0, hxh⟩ ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hx0 hxh ⊢
      obtain ⟨y, hy⟩ := ZFSet.mem_iUnion.mp hxh
      rw [ZFSet.mem_singleton.mp hy, ZFSet.pair_mem_prod]
      exact ⟨((equivShrink.{u} (f x)).symm y).2,
        ZFSet.mem_sUnion.mpr ⟨_, ((equivShrink.{u} (f x)).symm y).2,
          hch_eps hx0 ((equivShrink.{u} (f x)).symm y).2⟩⟩
    · intro u hu
      obtain ⟨uf, huf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hu
      refine ⟨ultCollapse U hwf (Quotient.mk (ultSetoid U) fun x ↦
          Classical.epsilon fun z : ZFSet.{u} ↦ z ∈ uf x), ?_, ?_⟩
      · dsimp only
        rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk]
        exact Filter.mem_of_superset huf fun x hx ↦ hch_mem.mpr ⟨hx, rfl⟩
      · intro v hv
        have hvM : v ∈ ultModel U hwf :=
          htr.mem_of_mem (htr.mem_of_mem (htr.mem_of_mem (ultCollapse_mem_ultModel U hwf _) hv)
            (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
            (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
        obtain ⟨vf, rfl⟩ := (mem_ultModel_iff U hwf).mp hvM
        rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk] at hv
        rw [ultCollapse_inj, ult_mk_eq]
        exact Filter.mem_of_superset hv fun x hx ↦ (hch_mem.mp hx).2
    · intro u hu v hv
      obtain ⟨uf, huf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hu
      have hvM : v ∈ ultModel U hwf :=
        htr.mem_of_mem (htr.mem_of_mem (htr.mem_of_mem (ultCollapse_mem_ultModel U hwf _) hv)
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      obtain ⟨vf, rfl⟩ := (mem_ultModel_iff U hwf).mp hvM
      rw [← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk] at hv
      rw [ultCollapse_mem_iff, ultMem_mk]
      refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem h0U huf) hv)
        fun x ⟨⟨hx0, hxu⟩, hxp⟩ ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hx0 hxu hxp ⊢
      rw [(hch_mem.mp hxp).2]
      exact hch_eps hx0 hxu
  exact ⟨ZFClass.isInnerModel_iff.mpr ⟨htr, hrud, halm, hcomp, hord⟩, hchoice⟩

/-- If `U` is $\kappa$-complete, then `ultEmbed U hwf` fixes every ordinal `< κ.ord`. -/
theorem ultEmbed_toZFSet_eq_self {κ : Cardinal.{u}}
    (hcomp : (U : Filter I).IsKappaComplete κ) {ξ : Ordinal.{u}} (hξ : ξ < κ.ord) :
    ultEmbed U hwf ξ.toZFSet = ξ.toZFSet := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    ext z
    constructor
    · intro hz
      obtain ⟨f, hf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
      have hcard : #ξ.ToType < κ := by
        rw [Cardinal.mk_toType]
        exact Cardinal.lt_ord.mp hξ
      have hex : ∃ a : ξ.ToType, {x : I | f x = (toOrd a).toZFSet} ∈ U := by
        by_contra! hnot
        have hinter : (⋂ a : ξ.ToType, {x : I | f x ≠ (toOrd a).toZFSet}) ∈ (U : Filter I) :=
          hcomp hcard (fun a : ξ.ToType ↦ {x : I | f x ≠ (toOrd a).toZFSet}) fun a ↦
            Ultrafilter.compl_mem_iff_notMem.mpr (hnot a)
        obtain ⟨x, hxf, hxall⟩ := U.nonempty_of_mem (Filter.inter_mem hf hinter)
        obtain ⟨η, hη, hηEq⟩ := Ordinal.mem_toZFSet_iff.mp hxf
        exact Set.mem_iInter.mp hxall (mkOrd η hη) (by simpa using hηEq.symm)
      obtain ⟨a, ha⟩ := hex
      have hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U) f) =
          ultEmbed U hwf (toOrd a).toZFSet := (ultCollapse_inj U hwf).mpr ((ult_mk_eq U).mpr ha)
      rw [hEq, ih (toOrd a) (toOrd_lt a) ((toOrd_lt a).trans hξ)]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a)
    · intro hz
      obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [← ih η hη (hη.trans hξ)]
      exact ((isElementaryEmbedding_ultEmbed U hwf).map_mem_iff trivial trivial).mpr
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hη)

/-- If `U` is $\kappa$-complete and $\kappa$ is strongly inaccessible, then `ultEmbed U hwf` fixes
every set in `ZFSet.vonNeumann κ.ord`. -/
theorem ultEmbed_eq_self_of_mem_vonNeumann {κ : Cardinal.{u}}
    (hcomp : (U : Filter I).IsKappaComplete κ) (hκ : κ.IsInaccessible) {z : ZFSet.{u}}
    (hz : z ∈ ZFSet.vonNeumann κ.ord) : ultEmbed U hwf z = z := by
  have hH : ZFSet.hereditarilyLT κ = ZFSet.vonNeumann κ.ord :=
    ZFSet.hereditarilyLT_eq_vonNeumann_of_isRegular_of_isStrongLimit hκ.isRegular hκ.isStrongLimit
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    have hz_card : z.card < κ :=
      (ZFSet.mem_hereditarilyLT_iff.mp (hH.symm ▸ hz)).2.card_lt
    ext w
    constructor
    · intro hw
      obtain ⟨f, hf, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hw
      have hcard : #(Shrink.{u} z) < κ := by
        have hEq : #(Shrink.{u} z) = z.card :=
          Cardinal.lift_inj.mp ((Cardinal.lift_mk_shrink''.{u + 1, u} z).trans
            ZFSet.cardinalMk_coe_sort)
        exact hEq ▸ hz_card
      have hex : ∃ y : Shrink.{u} z, {x : I | f x = ((equivShrink.{u} z).symm y).1} ∈ U := by
        by_contra! hnot
        have hinter :
            (⋂ y : Shrink.{u} z, {x : I | f x ≠ ((equivShrink.{u} z).symm y).1}) ∈ (U : Filter I) :=
          hcomp hcard (fun y : Shrink.{u} z ↦ {x : I | f x ≠ ((equivShrink.{u} z).symm y).1})
            fun y ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnot y)
        obtain ⟨x, hxf, hxall⟩ := U.nonempty_of_mem (Filter.inter_mem hf hinter)
        exact Set.mem_iInter.mp hxall (equivShrink.{u} z ⟨f x, hxf⟩) (by simp)
      obtain ⟨y, hy⟩ := hex
      have hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U) f) =
          ultEmbed U hwf ((equivShrink.{u} z).symm y).1 :=
        (ultCollapse_inj U hwf).mpr ((ult_mk_eq U).mpr hy)
      have hyz : ((equivShrink.{u} z).symm y).1 ∈ z := ((equivShrink.{u} z).symm y).2
      rw [hEq, ih _ hyz ((ZFSet.isTransitive_vonNeumann κ.ord).mem_trans hyz hz)]
      exact hyz
    · intro hw
      rw [← ih w hw ((ZFSet.isTransitive_vonNeumann κ.ord).mem_trans hw hz)]
      exact ((isElementaryEmbedding_ultEmbed U hwf).map_mem_iff trivial trivial).mpr hw

end CollapseModel

end Ultrafilter
