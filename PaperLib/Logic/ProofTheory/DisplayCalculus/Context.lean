module

public import PaperLib.Logic.ProofTheory.DisplayCalculus.Basic

/-!
# Proper Display Calculi for Basic Normal LE-Logics: Contexts and the Display Property

One-hole structural contexts, sequent contexts, uniform context substitution, display partners,
polarized variable decomposition, and the display property for proper display calculi
($\mathbf{D.LE}$) over arbitrary lattice-expansion signatures `LESig.{u}` and atomic proposition
types `α : Type w`. All theorems are proved under standard Lean axioms.

## Main declarations

- `DisplayCalculus.Ctx`, `DisplayCalculus.Ctx.plug`, `DisplayCalculus.Ctx.subst`,
  `DisplayCalculus.Ctx.subst_plug`, `DisplayCalculus.Ctx.vars`, `DisplayCalculus.Ctx.vars_plug`.
- `DisplayCalculus.Ctx.displayPartner`, `DisplayCalculus.Ctx.display_property`.
- `DisplayCalculus.SeqCtx`, `DisplayCalculus.SeqCtx.plug`, `DisplayCalculus.SeqCtx.subst`,
  `DisplayCalculus.SeqCtx.subst_plug`, `DisplayCalculus.SeqCtx.displayPartner`,
  `DisplayCalculus.SeqCtx.vars`.
- `DisplayCalculus.display_property`, `DisplayCalculus.SeqCtx.vars_eq_displayPartner_vars`.
-/

public section

universe u w

namespace DisplayCalculus

/-! ### Structural Contexts and Sequent Contexts -/

/-- One-hole structural context with a hole of sort `h` inside an outer structure of sort `s`. -/
inductive Ctx (sig : LESig.{u}) (α : Type w) (h : SortTag) : SortTag → Type (max u w)
  /-- The trivial empty context `[-]`. -/
  | hole : Ctx sig α h h
  /-- Context descending into coordinate `k` of a structural connective `o`. -/
  | op {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
      (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
      (sub : Ctx sig α h (s.act (o.ot k))) : Ctx sig α h s

/-- One-hole sequent context with a hole of sort `h` on either the antecedent or succedent side. -/
inductive SeqCtx (sig : LESig.{u}) (α : Type w) (h : SortTag) : Type (max u w)
  /-- Hole located inside the antecedent structure. -/
  | left (C : Ctx sig α h .fSort) (Δ : Struct sig α .gSort) : SeqCtx sig α h
  /-- Hole located inside the succedent structure. -/
  | right (Γ : Struct sig α .fSort) (C : Ctx sig α h .gSort) : SeqCtx sig α h

namespace Ctx

variable {sig : LESig.{u}} {α β : Type w}

/-- Fill the hole of a structural context with a structure `X` of the matching sort. -/
def plug {h : SortTag} : {s : SortTag} → Ctx sig α h s → Struct sig α h → Struct sig α s
  | _, .hole, X => X
  | _, .op o k rest sub, X =>
    .op o (fun i => if hi : i = k then hi ▸ sub.plug X else rest i hi)

@[simp] theorem plug_hole {h : SortTag} (X : Struct sig α h) :
    (Ctx.hole (sig := sig) (α := α)).plug X = X := by rfl

@[simp] theorem plug_op {h s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (sub : Ctx sig α h (s.act (o.ot k))) (X : Struct sig α h) :
    (Ctx.op o k rest sub).plug X =
      .op o (fun i => if hi : i = k then hi ▸ sub.plug X else rest i hi) := by rfl

/-- Uniform formula substitution lifted to structural contexts. -/
def subst (σ : α → Formula sig β) {h : SortTag} :
    {s : SortTag} → Ctx sig α h s → Ctx sig β h s
  | _, .hole => .hole
  | _, .op o k rest sub =>
    .op o k (fun i hi => (rest i hi).subst σ) (sub.subst σ)

@[simp] theorem subst_hole (σ : α → Formula sig β) {h : SortTag} :
    (Ctx.hole (sig := sig) (α := α) (h := h)).subst σ = .hole := by rfl

@[simp] theorem subst_op (σ : α → Formula sig β) {h s : SortTag} (o : StructOp sig s)
    (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (sub : Ctx sig α h (s.act (o.ot k))) :
    (Ctx.op o k rest sub).subst σ =
      .op o k (fun i hi => (rest i hi).subst σ) (sub.subst σ) := by rfl

/-- Substitution commutes with filling a structural context. -/
theorem subst_plug (σ : α → Formula sig β) {h s : SortTag}
    (C : Ctx sig α h s) (X : Struct sig α h) :
    (C.plug X).subst σ = (C.subst σ).plug (X.subst σ) := by
  induction C with
  | hole => rfl
  | op o k rest sub ih =>
    simp only [plug_op, subst_op, Struct.subst_op]
    congr 1
    funext i
    split_ifs with hi
    · subst hi; exact ih
    · rfl

/-- Variables occurring outside the hole of a structural context with polarity `pol`. -/
def vars (pol : OrderType) {h : SortTag} : {s : SortTag} → Ctx sig α h s → Set α
  | _, .hole => ∅
  | _, .op o k rest sub =>
    (⋃ i, ⋃ (hi : i ≠ k), (rest i hi).vars (pol.mul (o.ot i))) ∪
      sub.vars (pol.mul (o.ot k))

@[simp] theorem vars_hole (pol : OrderType) {h : SortTag} :
    (Ctx.hole (sig := sig) (α := α) (h := h)).vars pol = ∅ := by rfl

@[simp] theorem vars_op (pol : OrderType) {h s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (sub : Ctx sig α h (s.act (o.ot k))) :
    (Ctx.op o k rest sub).vars pol =
      (⋃ i, ⋃ (hi : i ≠ k), (rest i hi).vars (pol.mul (o.ot i))) ∪
        sub.vars (pol.mul (o.ot k)) := by rfl

/-- Polarized variables of `C.plug X` decompose into context variables and shifted hole
variables. -/
theorem vars_plug (pol : OrderType) {h s : SortTag} (C : Ctx sig α h s) (X : Struct sig α h) :
    (C.plug X).vars pol = C.vars pol ∪ X.vars (pol.mul (SortTag.diff h s)) := by
  induction C generalizing pol with
  | hole => simp
  | op o k rest sub ih =>
    simp only [plug_op, Struct.vars_op, vars_op]
    ext a
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hik : i = k
      · subst hik
        simp only [dite_true] at hi
        rw [ih] at hi
        rcases hi with hsub | hX
        · exact Or.inl (Or.inr hsub)
        · right
          rw [SortTag.diff_act_right, OrderType.mul_comm (h.diff _), ← OrderType.mul_assoc,
            OrderType.mul_assoc pol, OrderType.mul_self, OrderType.mul_pos] at hX
          exact hX
      · split_ifs at hi
        exact Or.inl (Or.inl ⟨i, hik, hi⟩)
    · rintro ((⟨i, hik, hi⟩ | hsub) | hX)
      · exact ⟨i, by simp [hik, hi]⟩
      · refine ⟨k, ?_⟩
        simp only [dite_true]
        rw [ih]
        exact Or.inl hsub
      · refine ⟨k, ?_⟩
        simp only [dite_true]
        rw [ih]
        right
        rw [SortTag.diff_act_right, OrderType.mul_comm (h.diff _), ← OrderType.mul_assoc,
          OrderType.mul_assoc pol, OrderType.mul_self, OrderType.mul_pos]
        exact hX

/-! ### Display Partner Construction and Display Property -/

private theorem cast_cast_sort {s₁ s₂ : SortTag} {h₁ : s₁ = s₂} {h₂ : s₂ = s₁}
    (X : Struct sig α s₁) :
    cast (congrArg (Struct sig α) h₂) (cast (congrArg (Struct sig α) h₁) X) = X := by
  subst h₁; rfl

private theorem mkOrientedSeq_cast_right {h₁ h₂ : SortTag} {heq : h₁ = h₂}
    (X : Struct sig α h₁) (Y : Struct sig α h₂.flip) :
    mkOrientedSeq X (cast (congrArg (Struct sig α) (congrArg SortTag.flip heq.symm)) Y) =
      mkOrientedSeq (cast (congrArg (Struct sig α) heq) X) Y := by
  subst heq; rfl

private theorem mkOrientedSeq_symm_cast {h₁ h₂ : SortTag} {heq : h₁ = h₂.flip}
    (X : Struct sig α h₁) (Y : Struct sig α h₂) :
    mkOrientedSeq Y (cast (congrArg (Struct sig α) heq) X) =
      mkOrientedSeq X
        (cast (congrArg (Struct sig α) (show h₂ = h₁.flip by rw [heq, SortTag.flip_flip])) Y) := by
  cases h₁ <;> cases h₂ <;> cases heq <;> rfl

private def peelPrim {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (rest : (i : Fin (sig.arity o)) → i ≠ k → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) : Struct sig α (OrderType.resSort s (sig.ot o k)) :=
  .op (sig.resStructOp o k)
    (resArgs o k (fun i => if hi : i = k then .form _ .bot else rest i hi) Y)

private theorem peelPrim_display {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (rest : (i : Fin (sig.arity o)) → i ≠ k → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) (Z : Struct sig α (s.act (sig.ot o k))) :
    DisplayEquiv sig α
      (mkOrientedSeq
        (.op (.prim o) (fun i : Fin (sig.arity o) => if hi : i = k then hi ▸ Z else rest i hi)) Y)
      (mkOrientedSeq Z (peelPrim o k rest Y)) := by
  let args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
    fun i => if hi : i = k then hi ▸ Z else rest i hi
  have hstep := DisplayStep.fwd o k args Y
  have hargk : args k = Z := by simp [args]
  have hres : resArgs o k args Y =
      resArgs o k (fun i => if hi : i = k then .form _ .bot else rest i hi) Y :=
    resArgs_congr o k (fun i hi => by simp [args, hi]) Y
  rw [hargk, hres] at hstep
  exact DisplayEquiv.single hstep

private def peelOp : {s : SortTag} → (o : StructOp sig s) → (k : Fin o.arity) →
    ((i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i))) →
    Struct sig α s.flip → Struct sig α (s.act (o.ot k)).flip
  | _, .prim f, k, rest, Y => peelPrim f k rest Y
  | _, .res (s := s₀) f j hnone, k, rest, Y =>
    let k' : Fin (sig.arity f) := k
    if hk : k' = j then
      let args' : (i : Fin (sig.arity f)) → Struct sig α (s₀.act (sig.ot f i)) := fun i =>
        if hi : i = j then cast (congrArg (Struct sig α) (by rw [hi, OrderType.resSort_flip])) Y
        else cast (congrArg (Struct sig α) (by
          rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hi]))
          (rest i (fun h => hi (h.trans hk)))
      cast (congrArg (Struct sig α) (Eq.symm (show
        ((OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot k')).flip = s₀ by
        rw [StructOp.ot_res, hk, OrderType.act_resOT_self, SortTag.flip_flip])))
        (.op (.prim f) args')
    else
      let rest' : (i : Fin (sig.arity f)) → i ≠ k' → Struct sig α (s₀.act (sig.ot f i)) :=
        fun i hik =>
          if hij : i = j then
            cast (congrArg (Struct sig α) (by rw [hij, OrderType.resSort_flip])) Y
          else
            cast (congrArg (Struct sig α) (by
              rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hij])) (rest i hik)
      let Y₀ : Struct sig α s₀.flip :=
        cast (congrArg (Struct sig α) (by
          rw [StructOp.ot_res, OrderType.act_resOT_self])) (rest j (Ne.symm hk))
      cast (congrArg (Struct sig α) (Eq.symm (show
        ((OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot k')).flip =
          OrderType.resSort s₀ (sig.ot f k') by
        rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hk]; rfl)))
        (peelPrim f k' rest' Y₀)

private theorem cast_op_res_eq {s₀ : SortTag} (f : sig.Op s₀) (j : Fin (sig.arity f))
    (hnone : sig.primRes f j = none)
    (args : (i : Fin (sig.arity f)) → Struct sig α (s₀.act (sig.ot f i)))
    (Y₀ : Struct sig α s₀.flip)
    (rargs : (i : Fin (StructOp.res f j hnone).arity) →
      Struct sig α ((OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot i)))
    (hself : HEq Y₀ (rargs j))
    (hne : ∀ i : Fin (sig.arity f), i ≠ j → HEq (args i) (rargs i)) :
    DisplayStep sig α
      (mkOrientedSeq (.op (.res f j hnone) rargs)
        (cast (congrArg (Struct sig α) (OrderType.resSort_flip s₀ (sig.ot f j)).symm) (args j)))
      (mkOrientedSeq (.op (.prim f) args) Y₀) := by
  have hstep := DisplayStep.bwd f j args Y₀
  have hop : Struct.op (sig.resStructOp f j) (resArgs f j args Y₀) =
      Struct.op (.res f j hnone) rargs := by
    refine Struct.op_congr (sig.resStructOp_of_none f j hnone) fun i i' hi => ?_
    let i₀ : Fin (sig.arity f) := i'
    by_cases hij : i₀ = j
    · have h1 := resArgs_heq_self f j args Y₀ i (hi.trans (congrArg Fin.val hij))
      have hcongr : ∀ a b : Fin (StructOp.res f j hnone).arity, a = b →
          HEq (rargs a) (rargs b) := by intro a b hab; subst hab; rfl
      exact h1.trans (hself.trans (hcongr j i' hij.symm))
    · have h1 := resArgs_heq_ne f j args Y₀ i (by rw [hi]; exact fun h => hij (Fin.ext h))
      have hic : i.cast (sig.resStructOp_arity f j) = i₀ := Fin.ext hi
      rw [hic] at h1
      exact h1.trans (hne i₀ hij)
  have hcast : mkOrientedSeq (args j) (.op (sig.resStructOp f j) (resArgs f j args Y₀)) =
      mkOrientedSeq (.op (.res f j hnone) rargs)
        (cast (congrArg (Struct sig α) (OrderType.resSort_flip s₀ (sig.ot f j)).symm)
          (args j)) := by
    have hop' : (Struct.op (sig.resStructOp f j) (resArgs f j args Y₀) :
        Struct sig α (s₀.act (sig.ot f j)).flip) = Struct.op (.res f j hnone) rargs := hop
    rw [hop']
    exact (mkOrientedSeq_symm_cast (heq := (OrderType.resSort_flip s₀ (sig.ot f j)).symm)
      (args j) (.op (.res f j hnone) rargs)).symm
  rw [hcast] at hstep
  exact hstep

private theorem peelOp_display {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (Y : Struct sig α s.flip) (Z : Struct sig α (s.act (o.ot k))) :
    DisplayEquiv sig α
      (mkOrientedSeq (.op o (fun i => if hi : i = k then hi ▸ Z else rest i hi)) Y)
      (mkOrientedSeq Z (peelOp o k rest Y)) := by
  cases o with
  | prim f => exact peelPrim_display f k rest Y Z
  | res f j hnone =>
    rename_i s₀
    let k' : Fin (sig.arity f) := k
    dsimp only [peelOp]
    split_ifs with hk
    · have hk_eq : k' = j := hk
      let args : (i : Fin (sig.arity f)) → Struct sig α (s₀.act (sig.ot f i)) := fun i =>
        if hi : i = j then cast (congrArg (Struct sig α) (by rw [hi, OrderType.resSort_flip])) Y
        else cast (congrArg (Struct sig α) (by
          rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hi]))
          (rest i (fun h => hi (h.trans hk)))
      let Y₀ : Struct sig α s₀.flip :=
        cast (congrArg (Struct sig α) (by
          change (OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot k') = s₀.flip
          rw [StructOp.ot_res, hk_eq, OrderType.act_resOT_self])) Z
      have hstep := cast_op_res_eq f j hnone args Y₀
        (fun i => if hi : i = k then hi ▸ Z else rest i hi)
        (by
          have hjk : (j : Fin (StructOp.res f j hnone).arity) = k := hk_eq.symm
          split_ifs with h
          · exact (cast_heq _ Z).trans (by subst h; rfl)
          · exact absurd hjk h)
        (fun i hi => by
          have hik : (i : Fin (StructOp.res f j hnone).arity) ≠ k := fun h => hi (h.trans hk_eq)
          dsimp only [args]
          split_ifs with h1 h2 h2
          · exact absurd h1 hi
          · exact absurd h1 hi
          · exact absurd h2 hik
          · exact cast_heq _ (rest i hik))
      have hargj : cast (congrArg (Struct sig α)
          (OrderType.resSort_flip s₀ (sig.ot f j)).symm) (args j) = Y := by
        dsimp only [args]
        split_ifs with h1
        · exact cast_cast_sort (h₁ := OrderType.resSort_flip s₀ (sig.ot f j))
            (h₂ := (OrderType.resSort_flip s₀ (sig.ot f j)).symm) Y
        · exact absurd rfl h1
      have hright : mkOrientedSeq (.op (.prim f) args) Y₀ =
          mkOrientedSeq Z (cast (congrArg (Struct sig α) (Eq.symm (show
            ((OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot k')).flip =
              s₀ by
            rw [StructOp.ot_res, hk_eq, OrderType.act_resOT_self, SortTag.flip_flip])))
            (.op (.prim f) args)) :=
        mkOrientedSeq_symm_cast
          (heq := by
            change (OrderType.resSort s₀ (sig.ot f j)).act
              ((StructOp.res f j hnone).ot k') = s₀.flip
            rw [StructOp.ot_res, hk_eq, OrderType.act_resOT_self])
          Z (.op (.prim f) args)
      rw [hargj, hright] at hstep
      exact DisplayEquiv.single hstep
    · let rest' : (i : Fin (sig.arity f)) → i ≠ k' → Struct sig α (s₀.act (sig.ot f i)) :=
        fun i hik =>
          if hij : i = j then
            cast (congrArg (Struct sig α) (by rw [hij, OrderType.resSort_flip])) Y
          else
            cast (congrArg (Struct sig α) (by
              rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hij])) (rest i hik)
      let Y₀ : Struct sig α s₀.flip :=
        cast (congrArg (Struct sig α) (by
          rw [StructOp.ot_res, OrderType.act_resOT_self])) (rest j (Ne.symm hk))
      let Z' : Struct sig α (s₀.act (sig.ot f k')) :=
        cast (congrArg (Struct sig α) (by
          have hne : k' ≠ j := hk
          change (OrderType.resSort s₀ (sig.ot f j)).act
            ((StructOp.res f j hnone).ot k') = s₀.act (sig.ot f k')
          rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hne])) Z
      let args : (i : Fin (sig.arity f)) → Struct sig α (s₀.act (sig.ot f i)) :=
        fun i => if hik : i = k' then hik ▸ Z' else rest' i hik
      have hstep1 := cast_op_res_eq f j hnone args Y₀
        (fun i => if hi : i = k then hi ▸ Z else rest i hi)
        (by
          have hjk : (j : Fin (StructOp.res f j hnone).arity) ≠ k := Ne.symm hk
          split_ifs with h
          · exact absurd h hjk
          · exact cast_heq _ (rest j hjk))
        (fun i hij => by
          by_cases hik : i = k'
          · dsimp only [args]
            split_ifs with h1
            · subst h1; exact cast_heq _ Z
            · exact absurd hik h1
          · dsimp only [args, rest']
            split_ifs with h1
            · exact absurd h1 hik
            · exact cast_heq _ (rest i h1))
      have hargj : cast (congrArg (Struct sig α)
          (OrderType.resSort_flip s₀ (sig.ot f j)).symm) (args j) = Y := by
        dsimp only [args, rest']
        split_ifs with h1 h2
        · exact absurd h1 (Ne.symm hk)
        · exact cast_cast_sort (h₁ := OrderType.resSort_flip s₀ (sig.ot f j))
            (h₂ := (OrderType.resSort_flip s₀ (sig.ot f j)).symm) Y
        · exact absurd rfl h2
      rw [hargj] at hstep1
      have hstep2 := peelPrim_display f k' rest' Y₀ Z'
      have hright : mkOrientedSeq Z' (peelPrim f k' rest' Y₀) =
          mkOrientedSeq Z (cast (congrArg (Struct sig α) (Eq.symm (show
            ((OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot k')).flip =
              OrderType.resSort s₀ (sig.ot f k') by
            rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hk]; rfl)))
            (peelPrim f k' rest' Y₀)) :=
        (mkOrientedSeq_cast_right
          (heq := by
            have hne : k' ≠ j := hk
            change (OrderType.resSort s₀ (sig.ot f j)).act
              ((StructOp.res f j hnone).ot k') = s₀.act (sig.ot f k')
            rw [StructOp.ot_res, OrderType.act_resOT_ne s₀ (sig.ot f) hne])
          Z (peelPrim f k' rest' Y₀)).symm
      rw [hright] at hstep2
      exact DisplayEquiv.trans (DisplayEquiv.single hstep1) hstep2

/-- Display partner computed by peeling off every connective layer of a structural context `C`
against an opposite-side structure `Y`. -/
def displayPartner {h : SortTag} :
    {s : SortTag} → Ctx sig α h s → Struct sig α s.flip → Struct sig α h.flip
  | _, .hole, Y => Y
  | _, .op o k rest sub, Y => sub.displayPartner (peelOp o k rest Y)

@[simp] theorem displayPartner_hole {h : SortTag} (Y : Struct sig α h.flip) :
    (Ctx.hole (sig := sig) (α := α)).displayPartner Y = Y := by rfl

/-- Contextual display property: any structure `X` inside `C` can be displayed against
`C.displayPartner Y`. -/
theorem display_property {h s : SortTag} (C : Ctx sig α h s) (Y : Struct sig α s.flip)
    (X : Struct sig α h) :
    DisplayEquiv sig α (mkOrientedSeq (C.plug X) Y) (mkOrientedSeq X (C.displayPartner Y)) := by
  induction C with
  | hole => exact DisplayEquiv.refl _
  | op o k rest sub ih =>
    exact DisplayEquiv.trans (peelOp_display o k rest Y (sub.plug X))
      (ih (peelOp o k rest Y))

end Ctx

namespace SeqCtx

variable {sig : LESig.{u}} {α β : Type w}

/-- Fill the hole of a sequent context with a structure `X` of the hole sort. -/
def plug {h : SortTag} : SeqCtx sig α h → Struct sig α h → Sequent sig α
  | .left C Δ, X => (C.plug X, Δ)
  | .right Γ C, X => (Γ, C.plug X)

@[simp] theorem plug_left {h : SortTag} (C : Ctx sig α h .fSort) (Δ : Struct sig α .gSort)
    (X : Struct sig α h) : (SeqCtx.left C Δ).plug X = (C.plug X, Δ) := by rfl

@[simp] theorem plug_right {h : SortTag} (Γ : Struct sig α .fSort) (C : Ctx sig α h .gSort)
    (X : Struct sig α h) : (SeqCtx.right Γ C).plug X = (Γ, C.plug X) := by rfl

/-- Uniform formula substitution lifted to sequent contexts. -/
def subst (σ : α → Formula sig β) {h : SortTag} : SeqCtx sig α h → SeqCtx sig β h
  | .left C Δ => .left (C.subst σ) (Δ.subst σ)
  | .right Γ C => .right (Γ.subst σ) (C.subst σ)

@[simp] theorem subst_left (σ : α → Formula sig β) {h : SortTag}
    (C : Ctx sig α h .fSort) (Δ : Struct sig α .gSort) :
    (SeqCtx.left C Δ).subst σ = .left (C.subst σ) (Δ.subst σ) := by rfl

@[simp] theorem subst_right (σ : α → Formula sig β) {h : SortTag}
    (Γ : Struct sig α .fSort) (C : Ctx sig α h .gSort) :
    (SeqCtx.right Γ C).subst σ = .right (Γ.subst σ) (C.subst σ) := by rfl

/-- Substitution commutes with filling a sequent context. -/
theorem subst_plug (σ : α → Formula sig β) {h : SortTag}
    (C : SeqCtx sig α h) (X : Struct sig α h) :
    Sequent.subst σ (C.plug X) = (C.subst σ).plug (X.subst σ) := by
  cases C with
  | left C Δ => simp [Ctx.subst_plug]
  | right Γ C => simp [Ctx.subst_plug]

/-- The structure displayed opposite the hole of a sequent context `C`. -/
def displayPartner {h : SortTag} : SeqCtx sig α h → Struct sig α h.flip
  | .left C Δ => C.displayPartner Δ
  | .right Γ C => C.displayPartner Γ

@[simp] theorem displayPartner_left {h : SortTag} (C : Ctx sig α h .fSort)
    (Δ : Struct sig α .gSort) :
    (SeqCtx.left C Δ).displayPartner = C.displayPartner Δ := by rfl

@[simp] theorem displayPartner_right {h : SortTag} (Γ : Struct sig α .fSort)
    (C : Ctx sig α h .gSort) :
    (SeqCtx.right Γ C).displayPartner = C.displayPartner Γ := by rfl

/-- Polarized variables occurring outside the hole of a sequent context `C`, oriented to match
the polarity of `C.displayPartner`. -/
def vars (pol : OrderType) {h : SortTag} : SeqCtx sig α h → Set α
  | .left C Δ =>
    match h with
    | .fSort => C.vars pol.opp ∪ Δ.vars pol
    | .gSort => C.vars pol ∪ Δ.vars pol.opp
  | .right Γ C =>
    match h with
    | .fSort => Γ.vars pol.opp ∪ C.vars pol
    | .gSort => Γ.vars pol ∪ C.vars pol.opp

/-- Positive variables $\mathrm{Var}^+(C)$ of a sequent context. -/
abbrev posVars {h : SortTag} (C : SeqCtx sig α h) : Set α := C.vars .pos

/-- Negative variables $\mathrm{Var}^-(C)$ of a sequent context. -/
abbrev negVars {h : SortTag} (C : SeqCtx sig α h) : Set α := C.vars .dual

@[simp] theorem vars_left_fSort (pol : OrderType) (C : Ctx sig α .fSort .fSort)
    (Δ : Struct sig α .gSort) :
    (SeqCtx.left C Δ).vars pol = C.vars pol.opp ∪ Δ.vars pol := by rfl

@[simp] theorem vars_right_fSort (pol : OrderType) (Γ : Struct sig α .fSort)
    (C : Ctx sig α .fSort .gSort) :
    (SeqCtx.right Γ C).vars pol = Γ.vars pol.opp ∪ C.vars pol := by rfl

@[simp] theorem vars_left_gSort (pol : OrderType) (C : Ctx sig α .gSort .fSort)
    (Δ : Struct sig α .gSort) :
    (SeqCtx.left C Δ).vars pol = C.vars pol ∪ Δ.vars pol.opp := by rfl

@[simp] theorem vars_right_gSort (pol : OrderType) (Γ : Struct sig α .fSort)
    (C : Ctx sig α .gSort .gSort) :
    (SeqCtx.right Γ C).vars pol = Γ.vars pol ∪ C.vars pol.opp := by rfl

end SeqCtx

/-- The **display property** of $\mathbf{D.LE}$: every substructure `X` occurring in a sequent
context `C` can be displayed as the sole structure on its side of the turnstile, with opposite
side `C.displayPartner`, uniformly in `X`. -/
theorem display_property {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (C : SeqCtx sig α h) (X : Struct sig α h) :
    DisplayEquiv sig α (C.plug X) (mkOrientedSeq X C.displayPartner) := by
  cases C with
  | left C Δ => exact C.display_property Δ X
  | right Γ C => exact C.display_property Γ X

/-- The polarized variable set of a sequent context `C` coincides with the polarized variable set
of its display partner `C.displayPartner`. -/
theorem SeqCtx.vars_eq_displayPartner_vars {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (pol : OrderType) (C : SeqCtx sig α h) :
    C.vars pol = C.displayPartner.vars pol := by
  cases h with
  | fSort =>
    have hdisp := (display_property C .topHat).vars_eq pol
    rw [Sequent.vars_mkOrientedSeq] at hdisp
    cases C with
    | left C Δ => simpa [Ctx.vars_plug] using hdisp
    | right Γ C => simpa [Ctx.vars_plug] using hdisp
  | gSort =>
    have hdisp := (display_property C .botCheck).vars_eq pol.opp
    rw [Sequent.vars_mkOrientedSeq] at hdisp
    cases C with
    | left C Δ => simpa [Ctx.vars_plug] using hdisp
    | right Γ C => simpa [Ctx.vars_plug] using hdisp

end DisplayCalculus

end
