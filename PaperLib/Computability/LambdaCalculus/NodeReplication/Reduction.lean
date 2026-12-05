module

public import PaperLib.Computability.LambdaCalculus.NodeReplication.AlphaSubst
public import PaperLib.Logic.ProofTheory.AbstractRewriting
public import PaperLib.Data.Multiset.DershowitzManna

/-!
# Reduction Relations, Cut Measures, Grammars, and Strategies for Node Replication

This module defines the operational semantics, termination-measure objects, restricted grammars,
skeleton-extraction relations, evaluation strategies, and observational equivalence for the node
replication $\lambda$-calculus ($\lambda_R$).

## Main declarations

- **Contextual closure and $\alpha$-lifting**: `NodeReplication.CtxStep`,
  `NodeReplication.PreCtxClosure`, `NodeReplication.ctxStep_iff_preCtxClosure`,
  `NodeReplication.AlphaStep`, `NodeReplication.AlphaTerm.applyCtx`,
  `NodeReplication.quotRel_alphaSetoid_mk_iff`,
  `NodeReplication.reflTransGen_quotRel_alphaSetoid_mk_iff`,
  `NodeReplication.isNormalForm_quotRel_alphaSetoid_mk_iff`.
- **Standard $\lambda$-calculus reductions**: `NodeReplication.RootBeta`,
  `NodeReplication.StepBeta`, `NodeReplication.StepBetaAlpha`, `NodeReplication.StepWHR`,
  `NodeReplication.StepWHRAlpha`.
- **Structural permutations and $\lambda_R$ reductions**: `NodeReplication.RootPerm`,
  `NodeReplication.StepPerm`, `NodeReplication.StepPermAlpha`, `NodeReplication.StepPermStar`,
  `NodeReplication.RootDB`, `NodeReplication.RootApp`, `NodeReplication.RootDist`,
  `NodeReplication.RootAbs`, `NodeReplication.RootVar`, `NodeReplication.RootSub`,
  `NodeReplication.RootR`, `NodeReplication.StepDB`, `NodeReplication.StepSub`,
  `NodeReplication.StepR`, `NodeReplication.RootPureDB`, `NodeReplication.RootPureApp`,
  `NodeReplication.RootPureDist`, `NodeReplication.RootPureAbs`, `NodeReplication.RootPureVar`,
  `NodeReplication.RootPureSub`, `NodeReplication.RootPureR`, `NodeReplication.StepPureSub`,
  `NodeReplication.StepPureR`, `NodeReplication.StepRestrictedR`.
- **Cut-level measure**: `NodeReplication.CutObj`, `NodeReplication.CutObj.level`,
  `NodeReplication.CutObj.shift`, `NodeReplication.CutObj.lt`,
  `NodeReplication.CutObj.esubElems`, `NodeReplication.CutObj.distElems`,
  `NodeReplication.CutObj.leLevel`, `NodeReplication.CutObj.gtLevel`,
  `NodeReplication.CutObj.shiftMultiset`, `NodeReplication.Term.cutMeasure`.
- **Restricted grammars, needed variables, and normal forms**: `NodeReplication.Term.IsValue`,
  `NodeReplication.IsLinearCutValue`, `NodeReplication.IsCommList`,
  `NodeReplication.IsRestricted`, `NodeReplication.Term.ndv`,
  `NodeReplication.IsNameNeutral`, `NodeReplication.IsNameNF`,
  `NodeReplication.IsNeedNeutral`, `NodeReplication.IsNeedNF`.
- **Evaluation strategies, skeletons, and observational equivalence**:
  `NodeReplication.StepNameDB`, `NodeReplication.StepNameSub`, `NodeReplication.StepName`,
  `NodeReplication.NaryPureCtx`, `NodeReplication.thetaSkeleton`, `NodeReplication.mfeList`,
  `NodeReplication.BigStepSkel`, `NodeReplication.RootSkelSS`, `NodeReplication.StepSkelSS`,
  `NodeReplication.HasSkelSSNF`, `NodeReplication.RootNeedDB`, `NodeReplication.RootNeedSpl`,
  `NodeReplication.RootNeedSub`, `NodeReplication.RootNeed`, `NodeReplication.StepNeed`,
  `NodeReplication.ObsEquivR`, `NodeReplication.ObsEquivRTerm`, `NodeReplication.ObsEquivAlpha`.
- **Non-vacuity witnesses**: `NodeReplication.exists_stepDB`, `NodeReplication.exists_stepPerm`,
  `NodeReplication.exists_isLinearCutValue_and_not`, `NodeReplication.exists_cutObj_lt`.

All results are proved under standard Lean axioms.
-/

namespace NodeReplication

public section

/-! ### Context congruence, contextual closure, and $\alpha$-lifting -/

/-- $\alpha$-equivalence is a congruence with respect to plugging into any pre-context. -/
theorem AlphaEq.apply_preCtx (C : PreCtx) {t u : Term} (h : AlphaEq t u) :
    AlphaEq (C.apply t) (C.apply u) := by
  induction C with
  | hole => simpa using h
  | lam x C ih => simpa using AlphaEq.lam_congr ih
  | appL C s ih => simpa using AlphaEq.app ih (.refl s)
  | appR s C ih => simpa using AlphaEq.app (.refl s) ih
  | cutL k C x s ih => simpa using AlphaEq.cut_congr ih (.refl s)
  | cutR k s x C ih => simpa using AlphaEq.cut_congr (.refl s) ih

/-- $\alpha$-equivalence is a congruence with respect to plugging into any term context. -/
theorem AlphaEq.apply_ctx (C : Ctx) {t u : Term} (h : AlphaEq t u) :
    AlphaEq (C.apply t) (C.apply u) := by
  simpa [Ctx.apply_toPreCtx] using h.apply_preCtx C.toPreCtx

/-- $\alpha$-equivalence is a congruence with respect to plugging into any list context. -/
theorem AlphaEq.apply_listCtx (L : ListCtx) {t u : Term} (h : AlphaEq t u) :
    AlphaEq (L.apply t) (L.apply u) := by
  simpa [ListCtx.apply_toPreCtx] using h.apply_preCtx L.toPreCtx

/-- $\alpha$-equivalence is a congruence with respect to plugging into any need context. -/
theorem AlphaEq.apply_needCtx (N : NeedCtx) {t u : Term} (h : AlphaEq t u) :
    AlphaEq (N.apply t) (N.apply u) := by
  simpa [NeedCtx.apply_toPreCtx] using h.apply_preCtx N.toPreCtx

/-- Action of a term context `C` on $\alpha$-equivalence classes of terms. -/
def AlphaTerm.applyCtx (C : Ctx) : AlphaTerm → AlphaTerm :=
  Quotient.map C.apply fun _ _ h =>
    (alphaSetoid_r _ _).mpr (((alphaSetoid_r _ _).mp h).apply_ctx C)

theorem AlphaTerm.applyCtx_def (C : Ctx) :
    AlphaTerm.applyCtx C =
      Quotient.map C.apply fun _ _ h =>
        (alphaSetoid_r _ _).mpr (((alphaSetoid_r _ _).mp h).apply_ctx C) := by rfl

@[simp] theorem AlphaTerm.applyCtx_mk (C : Ctx) (t : Term) :
    AlphaTerm.applyCtx C (Quotient.mk alphaSetoid t) = Quotient.mk alphaSetoid (C.apply t) := by
  rfl

/-- Inductive closure of a raw binary term relation under all one-hole raw term contexts. -/
inductive CtxStep (r : Term → Term → Prop) : Term → Term → Prop
  | root {t u : Term} : r t u → CtxStep r t u
  | lam {x : ℕ} {t u : Term} : CtxStep r t u → CtxStep r (.lam x t) (.lam x u)
  | appL {t u s : Term} : CtxStep r t u → CtxStep r (.app t s) (.app u s)
  | appR {t u s : Term} : CtxStep r u s → CtxStep r (.app t u) (.app t s)
  | cutL {k : CutKind} {t u s : Term} {x : ℕ} :
      CtxStep r t u → CtxStep r (.cut k t x s) (.cut k u x s)
  | cutR {k : CutKind} {t u s : Term} {x : ℕ} :
      CtxStep r u s → CtxStep r (.cut k t x u) (.cut k t x s)

/-- Explicit pre-context closure of a binary term relation. -/
def PreCtxClosure (r : Term → Term → Prop) (a b : Term) : Prop :=
  ∃ (C : PreCtx) (t₁ t₂ : Term), C.apply t₁ = a ∧ C.apply t₂ = b ∧ r t₁ t₂

theorem preCtxClosure_def (r : Term → Term → Prop) (a b : Term) :
    PreCtxClosure r a b =
      (∃ (C : PreCtx) (t₁ t₂ : Term), C.apply t₁ = a ∧ C.apply t₂ = b ∧ r t₁ t₂) := by rfl

theorem preCtxClosure_iff {r : Term → Term → Prop} {a b : Term} :
    PreCtxClosure r a b ↔
      ∃ (C : PreCtx) (t₁ t₂ : Term), C.apply t₁ = a ∧ C.apply t₂ = b ∧ r t₁ t₂ := Iff.rfl

theorem CtxStep.mono {r₁ r₂ : Term → Term → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {t u : Term} (htu : CtxStep r₁ t u) : CtxStep r₂ t u := by
  induction htu with
  | root hr => exact .root (h _ _ hr)
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | cutL _ ih => exact .cutL ih
  | cutR _ ih => exact .cutR ih

theorem CtxStep.apply_preCtx {r : Term → Term → Prop} (C : PreCtx) {t u : Term}
    (h : CtxStep r t u) : CtxStep r (C.apply t) (C.apply u) := by
  induction C with
  | hole => simpa using h
  | lam x C ih => simpa using CtxStep.lam ih
  | appL C s ih => simpa using CtxStep.appL ih
  | appR s C ih => simpa using CtxStep.appR ih
  | cutL k C x s ih => simpa using CtxStep.cutL ih
  | cutR k s x C ih => simpa using CtxStep.cutR ih

theorem CtxStep.apply_ctx {r : Term → Term → Prop} (C : Ctx) {t u : Term}
    (h : CtxStep r t u) : CtxStep r (C.apply t) (C.apply u) := by
  simpa [Ctx.apply_toPreCtx] using h.apply_preCtx C.toPreCtx

theorem CtxStep.apply_listCtx {r : Term → Term → Prop} (L : ListCtx) {t u : Term}
    (h : CtxStep r t u) : CtxStep r (L.apply t) (L.apply u) := by
  simpa [ListCtx.apply_toPreCtx] using h.apply_preCtx L.toPreCtx

/-- Inductive contextual closure coincides with explicit closure under `PreCtx`. -/
theorem ctxStep_iff_preCtxClosure {r : Term → Term → Prop} {a b : Term} :
    CtxStep r a b ↔ PreCtxClosure r a b := by
  constructor
  · intro h
    induction h with
    | root hr => exact ⟨.hole, _, _, by simp, by simp, hr⟩
    | @lam x _ _ _ ih =>
      rcases ih with ⟨C, _, _, rfl, rfl, hr⟩; exact ⟨.lam x C, _, _, by simp, by simp, hr⟩
    | @appL _ _ s _ ih =>
      rcases ih with ⟨C, _, _, rfl, rfl, hr⟩; exact ⟨.appL C s, _, _, by simp, by simp, hr⟩
    | @appR t _ _ _ ih =>
      rcases ih with ⟨C, _, _, rfl, rfl, hr⟩; exact ⟨.appR t C, _, _, by simp, by simp, hr⟩
    | @cutL k _ _ s x _ ih =>
      rcases ih with ⟨C, _, _, rfl, rfl, hr⟩; exact ⟨.cutL k C x s, _, _, by simp, by simp, hr⟩
    | @cutR k t _ _ x _ ih =>
      rcases ih with ⟨C, _, _, rfl, rfl, hr⟩; exact ⟨.cutR k t x C, _, _, by simp, by simp, hr⟩
  · rintro ⟨C, _, _, rfl, rfl, hr⟩; exact (CtxStep.root hr).apply_preCtx C

/-- Contextual closure distributes over disjunction of root rules. -/
theorem ctxStep_or_iff {r₁ r₂ : Term → Term → Prop} {a b : Term} :
    CtxStep (fun x y => r₁ x y ∨ r₂ x y) a b ↔ CtxStep r₁ a b ∨ CtxStep r₂ a b := by
  constructor
  · intro h
    induction h with
    | root hr => exact hr.elim (fun h => Or.inl (.root h)) (fun h => Or.inr (.root h))
    | lam _ ih => exact ih.elim (fun h => Or.inl (.lam h)) (fun h => Or.inr (.lam h))
    | appL _ ih => exact ih.elim (fun h => Or.inl (.appL h)) (fun h => Or.inr (.appL h))
    | appR _ ih => exact ih.elim (fun h => Or.inl (.appR h)) (fun h => Or.inr (.appR h))
    | cutL _ ih => exact ih.elim (fun h => Or.inl (.cutL h)) (fun h => Or.inr (.cutL h))
    | cutR _ ih => exact ih.elim (fun h => Or.inl (.cutR h)) (fun h => Or.inr (.cutR h))
  · rintro (h | h)
    · exact h.mono (fun _ _ hr => Or.inl hr)
    · exact h.mono (fun _ _ hr => Or.inr hr)

/-- Closure of a raw reduction relation modulo $\alpha$-equivalence on both sides. -/
def AlphaStep (r : Term → Term → Prop) (t u : Term) : Prop :=
  ∃ t' u' : Term, AlphaEq t t' ∧ r t' u' ∧ AlphaEq u' u

theorem alphaStep_def (r : Term → Term → Prop) (t u : Term) :
    AlphaStep r t u = (∃ t' u' : Term, AlphaEq t t' ∧ r t' u' ∧ AlphaEq u' u) := by rfl

theorem alphaStep_iff {r : Term → Term → Prop} {t u : Term} :
    AlphaStep r t u ↔ ∃ t' u' : Term, AlphaEq t t' ∧ r t' u' ∧ AlphaEq u' u := Iff.rfl

theorem AlphaStep.of_rel {r : Term → Term → Prop} {t u : Term} (h : r t u) : AlphaStep r t u :=
  ⟨t, u, .refl t, h, .refl u⟩

theorem AlphaStep.mono {r₁ r₂ : Term → Term → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {t u : Term} (htu : AlphaStep r₁ t u) : AlphaStep r₂ t u := by
  rcases htu with ⟨t', u', ht, hr, hu⟩; exact ⟨t', u', ht, h t' u' hr, hu⟩

theorem AlphaStep.of_alphaEq_left {r : Term → Term → Prop} {t₁ t₂ u : Term}
    (hα : AlphaEq t₁ t₂) (hr : AlphaStep r t₂ u) : AlphaStep r t₁ u := by
  rcases hr with ⟨t', u', ht, hstep, hu⟩; exact ⟨t', u', hα.trans ht, hstep, hu⟩

theorem AlphaStep.of_alphaEq_right {r : Term → Term → Prop} {t u₁ u₂ : Term}
    (hr : AlphaStep r t u₁) (hα : AlphaEq u₁ u₂) : AlphaStep r t u₂ := by
  rcases hr with ⟨t', u', ht, hstep, hu⟩; exact ⟨t', u', ht, hstep, hu.trans hα⟩

/-- On representatives of `AlphaTerm`, `QuotRel alphaSetoid r` coincides with `AlphaStep r`. -/
theorem quotRel_alphaSetoid_mk_iff {r : Term → Term → Prop} {t u : Term} :
    Relation.QuotRel alphaSetoid r (Quotient.mk alphaSetoid t) (Quotient.mk alphaSetoid u) ↔
      AlphaStep r t u := by
  rw [Relation.quotRel_mk_iff, alphaStep_iff]
  simp only [alphaSetoid_r]

/-- Reflexive-transitive closure of `QuotRel alphaSetoid r` on `AlphaTerm` corresponds on raw
representatives to either $\alpha$-equivalence or a positive sequence of `AlphaStep r` steps. -/
theorem reflTransGen_quotRel_alphaSetoid_mk_iff {r : Term → Term → Prop} {t u : Term} :
    Relation.ReflTransGen (Relation.QuotRel alphaSetoid r)
        (Quotient.mk alphaSetoid t) (Quotient.mk alphaSetoid u) ↔
      AlphaEq t u ∨ Relation.TransGen (AlphaStep r) t u := by
  constructor
  · intro h
    suffices ∀ x y : AlphaTerm,
        Relation.ReflTransGen (Relation.QuotRel alphaSetoid r) x y →
        ∀ a b : Term, Quotient.mk alphaSetoid a = x → Quotient.mk alphaSetoid b = y →
          AlphaEq a b ∨ Relation.TransGen (AlphaStep r) a b by
      exact this _ _ h t u rfl rfl
    intro x y hxy
    induction hxy with
    | refl =>
      intro a b ha hb
      exact Or.inl ((alphaSetoid_r a b).mp (Quotient.exact (ha.trans hb.symm)))
    | @tail y z _ hyz ih =>
      intro a b ha hb
      induction y using Quotient.ind with
      | _ c =>
        have hstep : AlphaStep r c b := by
          rw [← hb] at hyz; exact quotRel_alphaSetoid_mk_iff.mp hyz
        rcases ih a c ha rfl with hac | hac
        · exact Or.inr (.single (hstep.of_alphaEq_left hac))
        · exact Or.inr (hac.tail hstep)
  · rintro (hα | hsteps)
    · rw [Quotient.sound ((alphaSetoid_r t u).mpr hα)]
    · induction hsteps with
      | single h => exact Relation.ReflTransGen.single (quotRel_alphaSetoid_mk_iff.mpr h)
      | tail _ hstep ih => exact ih.tail (quotRel_alphaSetoid_mk_iff.mpr hstep)

/-- A representative is normal for `QuotRel alphaSetoid r` iff it is normal for `AlphaStep r`. -/
theorem isNormalForm_quotRel_alphaSetoid_mk_iff {r : Term → Term → Prop} {t : Term} :
    Relation.IsNormalForm (Relation.QuotRel alphaSetoid r) (Quotient.mk alphaSetoid t) ↔
      Relation.IsNormalForm (AlphaStep r) t := by
  rw [Relation.isNormalForm_iff, Relation.isNormalForm_iff]
  constructor
  · intro h u htu; exact h (Quotient.mk alphaSetoid u) (quotRel_alphaSetoid_mk_iff.mpr htu)
  · intro h y hty
    induction y using Quotient.ind with
    | _ u => exact h u (quotRel_alphaSetoid_mk_iff.mp hty)

/-! ### Standard $\lambda$-calculus reductions -/

/-- Root $\beta$-reduction rule `(λx. t) u ↦_β t {x / u}`. -/
inductive RootBeta : Term → Term → Prop
  | beta (x : ℕ) (t u : Term) : RootBeta (.app (.lam x t) u) (Term.subst x u t)

/-- Contextual $\beta$-reduction `→_β` on raw terms. -/
public abbrev StepBeta : Term → Term → Prop := CtxStep RootBeta

/-- $\beta$-reduction modulo $\alpha$-equivalence. -/
public abbrev StepBetaAlpha : Term → Term → Prop := AlphaStep StepBeta

/-- Weak-head reduction `→_wh` on $\lambda$-terms (root $\beta$ closed under left application). -/
inductive StepWHR : Term → Term → Prop
  | root {t u : Term} : RootBeta t u → StepWHR t u
  | appL {t t' u : Term} : StepWHR t t' → StepWHR (.app t u) (.app t' u)

/-- Weak-head reduction modulo $\alpha$-equivalence. -/
public abbrev StepWHRAlpha : Term → Term → Prop := AlphaStep StepWHR

theorem StepWHR.to_stepBeta {t u : Term} (h : StepWHR t u) : StepBeta t u := by
  induction h with
  | root hr => exact .root hr
  | appL _ ih => exact .appL ih

/-! ### Structural permutation rules (`→_π`) -/

/-- Root permutation rules pushing explicit cuts outward across constructors. -/
inductive RootPerm : Term → Term → Prop
  | lam (k : CutKind) (y x : ℕ) (t u : Term) (hyu : y ∉ u.fv) (hyx : y ≠ x) :
      RootPerm (.lam y (.cut k t x u)) (.cut k (.lam y t) x u)
  | appL (k : CutKind) (x : ℕ) (t u s : Term) (hxs : x ∉ s.fv) :
      RootPerm (.app (.cut k t x u) s) (.cut k (.app t s) x u)
  | appR (k : CutKind) (x : ℕ) (t s u : Term) (hxt : x ∉ t.fv) :
      RootPerm (.app t (.cut k s x u)) (.cut k (.app t s) x u)
  | cutR (k₁ k₂ : CutKind) (x y : ℕ) (t u s : Term) (hyt : y ∉ t.fv.erase x) :
      RootPerm (.cut k₁ t x (.cut k₂ u y s)) (.cut k₂ (.cut k₁ t x u) y s)

/-- Contextual permutation reduction `→_π` on raw terms. -/
public abbrev StepPerm : Term → Term → Prop := CtxStep RootPerm

/-- One-step permutation reduction modulo $\alpha$-equivalence. -/
public abbrev StepPermAlpha : Term → Term → Prop := AlphaStep StepPerm

/-- Reflexive-transitive closure of permutation reduction modulo $\alpha$-equivalence. -/
def StepPermStar (t u : Term) : Prop :=
  Relation.ReflTransGen (Relation.QuotRel alphaSetoid StepPerm)
    (Quotient.mk alphaSetoid t) (Quotient.mk alphaSetoid u)

theorem stepPermStar_def (t u : Term) :
    StepPermStar t u =
      Relation.ReflTransGen (Relation.QuotRel alphaSetoid StepPerm)
        (Quotient.mk alphaSetoid t) (Quotient.mk alphaSetoid u) := by rfl

theorem stepPermStar_iff {t u : Term} :
    StepPermStar t u ↔ AlphaEq t u ∨ Relation.TransGen StepPermAlpha t u :=
  reflTransGen_quotRel_alphaSetoid_mk_iff

theorem StepPermStar.refl (t : Term) : StepPermStar t t := Relation.ReflTransGen.refl

theorem StepPermStar.of_alphaEq {t u : Term} (h : AlphaEq t u) : StepPermStar t u :=
  stepPermStar_iff.mpr (Or.inl h)

theorem StepPermStar.of_reflTransGen {t u : Term} (h : Relation.ReflTransGen StepPerm t u) :
    StepPermStar t u := Relation.reflTransGen_quotRel_of_reflTransGen h

theorem StepPermStar.trans {t u v : Term} (h₁ : StepPermStar t u) (h₂ : StepPermStar u v) :
    StepPermStar t v := Relation.ReflTransGen.trans h₁ h₂

/-! ### Distant $\lambda_R$ reduction rules (`→_dB`, `→_s`, `→_R`) -/

/-- Distant $\beta$-rule `L⟨λx. t⟩ u ↦_dB L⟨t [x / u]⟩`. -/
inductive RootDB : Term → Term → Prop
  | db (L : ListCtx) (x : ℕ) (t u : Term) (hcap : Disjoint L.dom u.fv) :
      RootDB (.app (L.apply (.lam x t)) u) (L.apply (.esub t x u))

/-- Distant application-replication rule
`t [x / L⟨u s⟩] ↦_app L⟨(t {x / y z}) [y / u] [z / s]⟩`. -/
inductive RootApp : Term → Term → Prop
  | app (L : ListCtx) (x y z : ℕ) (t u s : Term)
      (hyz : y ≠ z) (hyx : y ≠ x) (hzx : z ≠ x)
      (hyt : y ∉ t.fv) (hzt : z ∉ t.fv)
      (hyu : y ∉ u.fv) (hzu : z ∉ u.fv)
      (hys : y ∉ s.fv) (hzs : z ∉ s.fv)
      (hcap : Disjoint L.dom (t.fv.erase x)) :
      RootApp (.esub t x (L.apply (.app u s)))
        (L.apply (.esub (.esub (Term.subst x (.app (.var y) (.var z)) t) y u) z s))

/-- Distant distributor-creation rule `t [x / L⟨λy. u⟩] ↦_dist L⟨t [x // λy. z [z / u]]⟩`. -/
inductive RootDist : Term → Term → Prop
  | dist (L : ListCtx) (x y z : ℕ) (t u : Term)
      (hzy : z ≠ y) (hzu : z ∉ u.fv) (hcap : Disjoint L.dom (t.fv.erase x)) :
      RootDist (.esub t x (L.apply (.lam y u)))
        (L.apply (.dist t x (.lam y (.esub (.var z) z u))))

/-- Distant abstraction-replication rule `t [x // λy. u] ↦_abs L⟨t {x / λy. p}⟩` where
`u →_π^* L⟨p⟩` modulo $\alpha$-equivalence, `p` is pure, and `y ∉ L.fv ∪ L.dom`. -/
inductive RootAbs : Term → Term → Prop
  | abs (L : ListCtx) (x y : ℕ) (t u p : Term)
      (hp : p.IsPure) (hperm : StepPermStar u (L.apply p))
      (hyLfv : y ∉ L.fv) (hyLdom : y ∉ L.dom) (hcap : Disjoint L.dom (t.fv.erase x)) :
      RootAbs (.dist t x (.lam y u)) (L.apply (Term.subst x (.lam y p) t))

/-- Distant variable-replication rule `t [x / L⟨y⟩] ↦_var L⟨t {x / y}⟩`. -/
inductive RootVar : Term → Term → Prop
  | var (L : ListCtx) (x y : ℕ) (t : Term) (hcap : Disjoint L.dom (t.fv.erase x)) :
      RootVar (.esub t x (L.apply (.var y))) (L.apply (Term.subst x (.var y) t))

/-- Root substitution rules of $\lambda_R$: union of `app`, `dist`, `abs`, and `var`. -/
public abbrev RootSub (t u : Term) : Prop :=
  RootApp t u ∨ RootDist t u ∨ RootAbs t u ∨ RootVar t u

/-- Full root rules of $\lambda_R$: union of `RootDB` and `RootSub`. -/
public abbrev RootR (t u : Term) : Prop := RootDB t u ∨ RootSub t u

/-- Contextual distant $\beta$-reduction `→_dB`. -/
public abbrev StepDB : Term → Term → Prop := CtxStep RootDB

/-- Contextual substitution reduction `→_s`. -/
public abbrev StepSub : Term → Term → Prop := CtxStep RootSub

/-- Contextual full $\lambda_R$ reduction `→_R`. -/
public abbrev StepR : Term → Term → Prop := CtxStep RootR

theorem stepR_iff_or {t u : Term} : StepR t u ↔ StepDB t u ∨ StepSub t u := ctxStep_or_iff

/-- Distant $\beta$-reduction modulo $\alpha$-equivalence. -/
public abbrev StepDBAlpha : Term → Term → Prop := AlphaStep StepDB

/-- Substitution reduction modulo $\alpha$-equivalence. -/
public abbrev StepSubAlpha : Term → Term → Prop := AlphaStep StepSub

/-- Full $\lambda_R$ reduction modulo $\alpha$-equivalence. -/
public abbrev StepRAlpha : Term → Term → Prop := AlphaStep StepR

/-! ### Non-distant (local) $\lambda_R$ rules and restricted weak reduction -/

/-- Local (non-distant) $\beta$-rule `(λx. t) u ↦_dB' t [x / u]`. -/
inductive RootPureDB : Term → Term → Prop
  | db (x : ℕ) (t u : Term) : RootPureDB (.app (.lam x t) u) (.esub t x u)

/-- Local (non-distant) application-replication rule. -/
inductive RootPureApp : Term → Term → Prop
  | app (x y z : ℕ) (t u s : Term)
      (hyz : y ≠ z) (hyx : y ≠ x) (hzx : z ≠ x)
      (hyt : y ∉ t.fv) (hzt : z ∉ t.fv)
      (hyu : y ∉ u.fv) (hzu : z ∉ u.fv)
      (hys : y ∉ s.fv) (hzs : z ∉ s.fv) :
      RootPureApp (.esub t x (.app u s))
        (.esub (.esub (Term.subst x (.app (.var y) (.var z)) t) y u) z s)

/-- Local (non-distant) distributor-creation rule. -/
inductive RootPureDist : Term → Term → Prop
  | dist (x y z : ℕ) (t u : Term) (hzy : z ≠ y) (hzu : z ∉ u.fv) :
      RootPureDist (.esub t x (.lam y u)) (.dist t x (.lam y (.esub (.var z) z u)))

/-- Local (non-distant) abstraction-replication rule for a pure body `p`. -/
inductive RootPureAbs : Term → Term → Prop
  | abs (x y : ℕ) (t p : Term) (hp : p.IsPure) :
      RootPureAbs (.dist t x (.lam y p)) (Term.subst x (.lam y p) t)

/-- Local (non-distant) variable-replication rule. -/
inductive RootPureVar : Term → Term → Prop
  | var (x y : ℕ) (t : Term) : RootPureVar (.esub t x (.var y)) (Term.subst x (.var y) t)

/-- Union of the four local (non-distant) substitution rules. -/
public abbrev RootPureSub (t u : Term) : Prop :=
  RootPureApp t u ∨ RootPureDist t u ∨ RootPureAbs t u ∨ RootPureVar t u

/-- Union of the local (non-distant) $\lambda_R$ root rules. -/
public abbrev RootPureR (t u : Term) : Prop := RootPureDB t u ∨ RootPureSub t u

/-- Contextual closure of the local substitution rules. -/
public abbrev StepPureSub : Term → Term → Prop := CtxStep RootPureSub

/-- Contextual closure of the local $\lambda_R$ rules. -/
public abbrev StepPureR : Term → Term → Prop := CtxStep RootPureR

theorem RootPureDB.to_rootDB {t u : Term} (h : RootPureDB t u) : RootDB t u := by
  cases h with
  | db x t u => exact by simpa using (RootDB.db .hole x t u (by simp))

theorem RootPureSub.to_rootSub {t u : Term} (h : RootPureSub t u) : RootSub t u := by
  rcases h with h | h | h | h
  · cases h with
    | app x y z t u s hyz hyx hzx hyt hzt hyu hzu hys hzs =>
      exact Or.inl (by
        simpa using (RootApp.app .hole x y z t u s hyz hyx hzx hyt hzt hyu hzu hys hzs (by simp)))
  · cases h with
    | dist x y z t u hzy hzu =>
      exact Or.inr (Or.inl (by simpa using (RootDist.dist .hole x y z t u hzy hzu (by simp))))
  · cases h with
    | abs x y t p hp =>
      exact Or.inr (Or.inr (Or.inl (by
        simpa using (RootAbs.abs .hole x y t p p hp (by simpa using StepPermStar.refl p)
          (by simp) (by simp) (by simp)))))
  · cases h with
    | var x y t =>
      exact Or.inr (Or.inr (Or.inr (by simpa using (RootVar.var .hole x y t (by simp)))))

theorem RootPureR.to_rootR {t u : Term} (h : RootPureR t u) : RootR t u :=
  h.elim (fun hdb => Or.inl hdb.to_rootDB) (fun hs => Or.inr hs.to_rootSub)

theorem StepPureSub.to_stepSub {t u : Term} (h : StepPureSub t u) : StepSub t u :=
  h.mono (fun _ _ hr => hr.to_rootSub)

theorem StepPureR.to_stepR {t u : Term} (h : StepPureR t u) : StepR t u :=
  h.mono (fun _ _ hr => hr.to_rootR)

/-- Restricted $\lambda_R$ reduction forbidding $\mathsf{dB}$-steps under abstractions and inside
distributors (preserving the restricted grammar `IsRestricted`). -/
inductive StepRestrictedR : Term → Term → Prop
  | root {t u : Term} : RootR t u → StepRestrictedR t u
  | lam {x : ℕ} {t u : Term} : StepSub t u → StepRestrictedR (.lam x t) (.lam x u)
  | appL {t u s : Term} : StepRestrictedR t u → StepRestrictedR (.app t s) (.app u s)
  | appR {t u s : Term} : StepRestrictedR u s → StepRestrictedR (.app t u) (.app t s)
  | cutL {k : CutKind} {t u s : Term} {x : ℕ} :
      StepRestrictedR t u → StepRestrictedR (.cut k t x s) (.cut k u x s)
  | esubR {t u s : Term} {x : ℕ} :
      StepRestrictedR u s → StepRestrictedR (.esub t x u) (.esub t x s)
  | distR {t u s : Term} {x : ℕ} :
      StepSub u s → StepRestrictedR (.dist t x u) (.dist t x s)

/-- Restricted $\lambda_R$ reduction modulo $\alpha$-equivalence. -/
public abbrev StepRestrictedRAlpha : Term → Term → Prop := AlphaStep StepRestrictedR

theorem StepSub.to_stepRestrictedR {t u : Term} (h : StepSub t u) : StepRestrictedR t u := by
  induction h with
  | root hr => exact .root (Or.inr hr)
  | lam h' _ => exact .lam h'
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | cutL _ ih => exact .cutL ih
  | @cutR k _ _ _ _ h' ih => cases k with | esub => exact .esubR ih | dist => exact .distR h'

theorem StepRestrictedR.to_stepR {t u : Term} (h : StepRestrictedR t u) : StepR t u := by
  induction h with
  | root hr => exact .root hr
  | lam hs => exact .lam (hs.mono (fun _ _ h => Or.inr h))
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | cutL _ ih => exact .cutL ih
  | esubR _ ih => exact .cutR ih
  | distR hs => exact .cutR (hs.mono (fun _ _ h => Or.inr h))

/-! ### Termination measure objects `CutObj` and cut-level measure `Term.cutMeasure` -/

/-- Elements of the cut-measure carrier $\mathcal{O}$: explicit-substitution objects `a(k, n)`
and distributor objects `b(k)`. -/
inductive CutObj : Type
  | esub (k n : ℕ)
  | dist (k : ℕ)
  deriving DecidableEq, Repr

namespace CutObj

/-- First component (cut level `k`) of a cut-measure object. -/
def level : CutObj → ℕ
  | .esub k _ => k
  | .dist k => k

@[simp] theorem level_esub (k n : ℕ) : (CutObj.esub k n).level = k := by rfl

@[simp] theorem level_dist (k : ℕ) : (CutObj.dist k).level = k := by rfl

/-- Boolean test recognizing explicit-substitution objects `a(k, n)`. -/
def isEsub : CutObj → Bool
  | .esub _ _ => true
  | .dist _ => false

@[simp] theorem isEsub_esub (k n : ℕ) : (CutObj.esub k n).isEsub = true := by rfl

@[simp] theorem isEsub_dist (k : ℕ) : (CutObj.dist k).isEsub = false := by rfl

/-- Boolean test recognizing distributor objects `b(k)`. -/
def isDist : CutObj → Bool
  | .esub _ _ => false
  | .dist _ => true

@[simp] theorem isDist_esub (k n : ℕ) : (CutObj.esub k n).isDist = false := by rfl

@[simp] theorem isDist_dist (k : ℕ) : (CutObj.dist k).isDist = true := by rfl

/-- Shifting the level component of a cut-measure object by `p`. -/
def shift (p : ℕ) : CutObj → CutObj
  | .esub k n => .esub (p + k) n
  | .dist k => .dist (p + k)

@[simp] theorem shift_esub (p k n : ℕ) : CutObj.shift p (.esub k n) = .esub (p + k) n := by rfl

@[simp] theorem shift_dist (p k : ℕ) : CutObj.shift p (.dist k) = .dist (p + k) := by rfl

@[simp] theorem shift_zero (o : CutObj) : CutObj.shift 0 o = o := by cases o <;> simp

theorem shift_shift (p q : ℕ) (o : CutObj) :
    CutObj.shift p (CutObj.shift q o) = CutObj.shift (p + q) o := by
  cases o <;> simp [Nat.add_assoc]

/-- Strict order on `CutObj` (the reverse of `>^O`): `a(k', n') < a(k, n)` iff `k' < k` or
`(k' = k ∧ n' < n)`, `a(k', n') < b(k)` iff `k' ≤ k`, and `b(k') < o` iff `k' < o.level`. -/
def lt : CutObj → CutObj → Prop
  | .esub k₁ n₁, .esub k₂ n₂ => k₁ < k₂ ∨ (k₁ = k₂ ∧ n₁ < n₂)
  | .esub k₁ _, .dist k₂ => k₁ ≤ k₂
  | .dist k₁, .esub k₂ _ => k₁ < k₂
  | .dist k₁, .dist k₂ => k₁ < k₂

@[simp] theorem lt_esub_esub (k₁ n₁ k₂ n₂ : ℕ) :
    CutObj.lt (.esub k₁ n₁) (.esub k₂ n₂) ↔ k₁ < k₂ ∨ (k₁ = k₂ ∧ n₁ < n₂) := Iff.rfl

@[simp] theorem lt_esub_dist (k₁ n₁ k₂ : ℕ) :
    CutObj.lt (.esub k₁ n₁) (.dist k₂) ↔ k₁ ≤ k₂ := Iff.rfl

@[simp] theorem lt_dist_esub (k₁ k₂ n₂ : ℕ) :
    CutObj.lt (.dist k₁) (.esub k₂ n₂) ↔ k₁ < k₂ := Iff.rfl

@[simp] theorem lt_dist_dist (k₁ k₂ : ℕ) :
    CutObj.lt (.dist k₁) (.dist k₂) ↔ k₁ < k₂ := Iff.rfl

theorem lt_irrefl (o : CutObj) : ¬ CutObj.lt o o := by cases o <;> simp [lt]

theorem lt_trans {a b c : CutObj} (hab : CutObj.lt a b) (hbc : CutObj.lt b c) :
    CutObj.lt a c := by
  cases a <;> cases b <;> cases c <;> simp only [lt] at hab hbc ⊢ <;> omega

theorem lt_asymm {a b : CutObj} (h : CutObj.lt a b) : ¬ CutObj.lt b a :=
  fun hba => lt_irrefl a (lt_trans h hba)

instance instPartialOrder : PartialOrder CutObj where
  le a b := a = b ∨ CutObj.lt a b
  lt := CutObj.lt
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (lt_trans hab hbc)
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact (lt_asymm hab hba).elim
  lt_iff_le_not_ge a b := by
    constructor
    · intro h; refine ⟨Or.inr h, ?_⟩
      rintro (hba | hba)
      · exact lt_irrefl a (hba ▸ h)
      · exact lt_asymm h hba
    · rintro ⟨rfl | h, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact h

theorem lt_iff {a b : CutObj} : a < b ↔ CutObj.lt a b := Iff.rfl

theorem le_iff {a b : CutObj} : a ≤ b ↔ a = b ∨ CutObj.lt a b := Iff.rfl

/-- Shifting by `p` is strictly monotone on `CutObj`. -/
theorem shift_strictMono (p : ℕ) : StrictMono (CutObj.shift p) := by
  intro a b hab
  cases a <;> cases b <;> simp only [lt_iff, shift, lt] at hab ⊢ <;> omega

/-- Submultiset of explicit-substitution objects in `M`. -/
def esubElems (M : Multiset CutObj) : Multiset CutObj := M.filter (fun o => o.isEsub = true)

theorem esubElems_def (M : Multiset CutObj) :
    esubElems M = M.filter (fun o => o.isEsub = true) := by rfl

/-- Submultiset of distributor objects in `M`. -/
def distElems (M : Multiset CutObj) : Multiset CutObj := M.filter (fun o => o.isDist = true)

theorem distElems_def (M : Multiset CutObj) :
    distElems M = M.filter (fun o => o.isDist = true) := by rfl

/-- Submultiset of objects in `M` with level at most `K`. -/
def leLevel (K : ℕ) (M : Multiset CutObj) : Multiset CutObj := M.filter (fun o => o.level ≤ K)

theorem leLevel_def (K : ℕ) (M : Multiset CutObj) :
    leLevel K M = M.filter (fun o => o.level ≤ K) := by rfl

/-- Submultiset of objects in `M` with level strictly greater than `K`. -/
def gtLevel (K : ℕ) (M : Multiset CutObj) : Multiset CutObj := M.filter (fun o => K < o.level)

theorem gtLevel_def (K : ℕ) (M : Multiset CutObj) :
    gtLevel K M = M.filter (fun o => K < o.level) := by rfl

/-- Level-shifting action `p · M` on multisets of cut-measure objects. -/
def shiftMultiset (p : ℕ) (M : Multiset CutObj) : Multiset CutObj := M.map (CutObj.shift p)

theorem shiftMultiset_def (p : ℕ) (M : Multiset CutObj) :
    shiftMultiset p M = M.map (CutObj.shift p) := by rfl

@[simp] theorem shiftMultiset_zero_left (M : Multiset CutObj) :
    shiftMultiset 0 M = M := by simp [shiftMultiset_def]

@[simp] theorem shiftMultiset_zero_right (p : ℕ) :
    shiftMultiset p 0 = 0 := by simp [shiftMultiset_def]

@[simp] theorem shiftMultiset_add (p : ℕ) (M₁ M₂ : Multiset CutObj) :
    shiftMultiset p (M₁ + M₂) = shiftMultiset p M₁ + shiftMultiset p M₂ := by
  simp [shiftMultiset_def]

@[simp] theorem shiftMultiset_singleton (p : ℕ) (o : CutObj) :
    shiftMultiset p {o} = {CutObj.shift p o} := by simp [shiftMultiset_def]

theorem shiftMultiset_shiftMultiset (p q : ℕ) (M : Multiset CutObj) :
    shiftMultiset p (shiftMultiset q M) = shiftMultiset (p + q) M := by
  rw [shiftMultiset_def, shiftMultiset_def, shiftMultiset_def, Multiset.map_map]
  congr 1; funext o; exact shift_shift p q o

theorem esubElems_add_distElems (M : Multiset CutObj) : esubElems M + distElems M = M := by
  have h : distElems M = M.filter (fun o => ¬ (o.isEsub = true)) :=
    Multiset.filter_congr fun o _ => by cases o <;> simp
  rw [esubElems_def, h]
  exact Multiset.filter_add_not (fun o : CutObj => o.isEsub = true) M

theorem leLevel_add_gtLevel (K : ℕ) (M : Multiset CutObj) :
    leLevel K M + gtLevel K M = M := by
  have h : gtLevel K M = M.filter (fun o => ¬ (o.level ≤ K)) :=
    Multiset.filter_congr fun o _ => Nat.not_le.symm
  rw [leLevel_def, h]
  exact Multiset.filter_add_not (fun o : CutObj => o.level ≤ K) M

/-- Three-way decomposition `M = M_b + M_a^{>K} + M_a^{≤K}` for any cut level `K`. -/
theorem decomp_esub_dist_level (K : ℕ) (M : Multiset CutObj) :
    distElems M + gtLevel K (esubElems M) + leLevel K (esubElems M) = M := by
  rw [add_assoc, add_comm (gtLevel K (esubElems M)), leLevel_add_gtLevel, add_comm,
    esubElems_add_distElems]

end CutObj

namespace Term

/-- The cuts-level multiset measure $\mathsf{C}(t)$ on raw terms. -/
def cutMeasure : Term → Multiset CutObj
  | .var _ => 0
  | .lam _ t => t.cutMeasure
  | .app t u => t.cutMeasure + u.cutMeasure
  | .cut .esub t x u =>
    t.cutMeasure + CutObj.shiftMultiset (t.level x + 1) u.cutMeasure +
      {CutObj.esub (t.level x + 1) u.size}
  | .cut .dist t x u =>
    t.cutMeasure + CutObj.shiftMultiset (t.level x) u.cutMeasure +
      {CutObj.dist (t.level x)}

@[simp] theorem cutMeasure_var (x : ℕ) : (Term.var x).cutMeasure = 0 := by rfl

@[simp] theorem cutMeasure_lam (x : ℕ) (t : Term) : (Term.lam x t).cutMeasure = t.cutMeasure := by
  rfl

@[simp] theorem cutMeasure_app (t u : Term) :
    (Term.app t u).cutMeasure = t.cutMeasure + u.cutMeasure := by rfl

@[simp] theorem cutMeasure_esub (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .esub t x u).cutMeasure =
      t.cutMeasure + CutObj.shiftMultiset (t.level x + 1) u.cutMeasure +
        {CutObj.esub (t.level x + 1) u.size} := by rfl

@[simp] theorem cutMeasure_dist (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .dist t x u).cutMeasure =
      t.cutMeasure + CutObj.shiftMultiset (t.level x) u.cutMeasure +
        {CutObj.dist (t.level x)} := by rfl

/-- Every pure $\lambda$-term has empty cut-level measure. -/
theorem cutMeasure_of_isPure {t : Term} (h : t.IsPure) : t.cutMeasure = 0 := by
  induction t with
  | var x => simp
  | lam x t ih => exact ih ((isPure_lam_iff x t).mp h)
  | app t u iht ihu =>
    rcases (isPure_app_iff t u).mp h with ⟨ht, hu⟩; simp [iht ht, ihu hu]
  | cut k t x u => exact ((isPure_cut_iff k t x u).mp h).elim

/-- Variable permutations leave the cut-level measure invariant. -/
@[simp] theorem cutMeasure_perm (π : Equiv.Perm ℕ) (t : Term) :
    (t.perm π).cutMeasure = t.cutMeasure := by
  induction t with
  | var x => simp
  | lam x t ih => simp [ih]
  | app t u iht ihu => simp [iht, ihu]
  | cut k t x u iht ihu => cases k <;> simp [iht, ihu, level_perm]

end Term

/-- $\alpha$-equivalent terms have identical cut-level measures. -/
theorem AlphaEq.cutMeasure_eq {t u : Term} (h : AlphaEq t u) : t.cutMeasure = u.cutMeasure := by
  induction h with
  | var x => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih => simpa [Term.swapVar_def] using ih (freshVar L) (freshVar_notMem L)
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L hf hu ih₁ ih₂ =>
    let z := freshVar (L ∪ t₁.fv ∪ t₂.fv)
    have hz : z ∉ L ∪ t₁.fv ∪ t₂.fv := freshVar_notMem _
    simp only [Finset.mem_union, not_or] at hz
    have hbody : t₁.cutMeasure = t₂.cutMeasure := by simpa [Term.swapVar_def] using ih₁ z hz.1.1
    have hlv : t₁.level x₁ = t₂.level x₂ := by
      have heq := (hf z hz.1.1).level_eq z
      rw [Term.swapVar_def, Term.swapVar_def] at heq
      have h1 := Term.level_perm (Equiv.swap x₁ z) x₁ t₁
      have h2 := Term.level_perm (Equiv.swap x₂ z) x₂ t₂
      rw [Equiv.swap_apply_left] at h1 h2; omega
    have hsz : u₁.size = u₂.size := hu.size_eq
    cases k <;> simp [hbody, ih₂, hlv, hsz]

/-! ### Values, restricted grammars, needed variables, and normal-form grammars -/

namespace Term

/-- A value is a pure abstraction `λx. p` with `p.IsPure`. -/
def IsValue (t : Term) : Prop := ∃ x p, t = .lam x p ∧ p.IsPure

theorem isValue_def (t : Term) : t.IsValue = (∃ x p, t = .lam x p ∧ p.IsPure) := by rfl

theorem isValue_iff {t : Term} : t.IsValue ↔ ∃ x p, t = .lam x p ∧ p.IsPure := Iff.rfl

theorem IsValue.isPure {t : Term} (h : t.IsValue) : t.IsPure := by
  rcases h with ⟨x, p, rfl, hp⟩; exact (isPure_lam_iff x p).mpr hp

theorem IsValue.isRTerm {t : Term} (h : t.IsValue) : t.IsRTerm := h.isPure.isRTerm

end Term

mutual
  /-- Linear cut values (`T ::= λx. LL⟨p⟩` where `p` is pure, `LL` is a commutative list, and
  every variable in `LL.dom` occurs free exactly once in `p`). -/
  inductive IsLinearCutValue : Term → Prop
    | mk (x : ℕ) (L : ListCtx) (p : Term) :
        p.IsPure → IsCommList L → (∀ y ∈ L.dom, p.occCount y = 1) →
        IsLinearCutValue (.lam x (L.apply p))

  /-- Commutative list contexts (`LL ::= ◇ | LL [x / p] | LL [x // T]` with `x ∉ LL.fv` and
  `x ∉ LL.dom`). -/
  inductive IsCommList : ListCtx → Prop
    | hole : IsCommList .hole
    | esub (L : ListCtx) (x : ℕ) (p : Term) :
        IsCommList L → p.IsPure → x ∉ L.fv → x ∉ L.dom → IsCommList (.esub L x p)
    | dist (L : ListCtx) (x y : ℕ) (u : Term) :
        IsCommList L → IsLinearCutValue (.lam y u) → x ∉ L.fv → x ∉ L.dom →
        IsCommList (.dist L x y u)
end

/-- Every value is a linear cut value (with the empty commutative list). -/
theorem Term.IsValue.isLinearCutValue {t : Term} (h : t.IsValue) : IsLinearCutValue t := by
  rcases h with ⟨x, p, rfl, hp⟩
  simpa using IsLinearCutValue.mk x .hole p hp .hole (by simp)

/-- Every linear cut value is a well-formed $\lambda_R$-term. -/
theorem IsLinearCutValue.isRTerm {t : Term} (h : IsLinearCutValue t) : t.IsRTerm :=
  IsLinearCutValue.rec
    (motive_1 := fun t _ => t.IsRTerm)
    (motive_2 := fun L _ => L.IsRTerm)
    (fun x _ _ hp _ _ ihL => (Term.isRTerm_lam_iff x _).mpr (ihL.apply hp.isRTerm))
    (ListCtx.isRTerm_hole.mpr trivial)
    (fun L x p _ hp _ _ ihL => (ListCtx.isRTerm_esub L x p).mpr ⟨ihL, hp.isRTerm⟩)
    (fun L x y u _ _ _ _ ihL ihu =>
      (ListCtx.isRTerm_dist L x y u).mpr ⟨ihL, (Term.isRTerm_lam_iff y u).mp ihu⟩)
    h

/-- Every commutative list context consists of well-formed $\lambda_R$-terms. -/
theorem IsCommList.isRTerm {L : ListCtx} (h : IsCommList L) : L.IsRTerm :=
  IsCommList.rec
    (motive_1 := fun t _ => t.IsRTerm)
    (motive_2 := fun L _ => L.IsRTerm)
    (fun x _ _ hp _ _ ihL => (Term.isRTerm_lam_iff x _).mpr (ihL.apply hp.isRTerm))
    (ListCtx.isRTerm_hole.mpr trivial)
    (fun L x p _ hp _ _ ihL => (ListCtx.isRTerm_esub L x p).mpr ⟨ihL, hp.isRTerm⟩)
    (fun L x y u _ _ _ _ ihL ihu =>
      (ListCtx.isRTerm_dist L x y u).mpr ⟨ihL, (Term.isRTerm_lam_iff y u).mp ihu⟩)
    h

/-- Restricted terms `U ::= x | v | U U | U [x / U] | U [x // T]`, where distributors carry
linear cut values. -/
inductive IsRestricted : Term → Prop
  | var (x : ℕ) : IsRestricted (.var x)
  | val {t : Term} : t.IsValue → IsRestricted t
  | app {t u : Term} : IsRestricted t → IsRestricted u → IsRestricted (.app t u)
  | esub {t u : Term} (x : ℕ) : IsRestricted t → IsRestricted u → IsRestricted (.esub t x u)
  | dist {t u : Term} (x : ℕ) :
      IsRestricted t → IsLinearCutValue u → IsRestricted (.dist t x u)

/-- Every pure $\lambda$-term belongs to the restricted grammar `IsRestricted`. -/
theorem Term.IsPure.isRestricted {t : Term} (h : t.IsPure) : IsRestricted t := by
  induction t with
  | var x => exact .var x
  | lam x t _ => exact .val ⟨x, t, rfl, (Term.isPure_lam_iff x t).mp h⟩
  | app t u iht ihu =>
    rcases (Term.isPure_app_iff t u).mp h with ⟨ht, hu⟩; exact .app (iht ht) (ihu hu)
  | cut k t x u => exact ((Term.isPure_cut_iff k t x u).mp h).elim

/-- Every restricted term is a well-formed $\lambda_R$-term. -/
theorem IsRestricted.isRTerm {t : Term} (h : IsRestricted t) : t.IsRTerm := by
  induction h with
  | var x => simp
  | val hv => exact hv.isRTerm
  | app _ _ iht ihu => exact (Term.isRTerm_app_iff _ _).mpr ⟨iht, ihu⟩
  | esub x _ _ iht ihu => exact (Term.isRTerm_esub_iff _ x _).mpr ⟨iht, ihu⟩
  | dist x _ hu iht =>
    have hlam := hu.isRTerm
    cases hu with
    | mk y L p _ _ _ => exact (Term.isRTerm_dist_iff _ x _).mpr ⟨iht, hlam, Term.isLam_lam y _⟩

namespace Term

/-- Needed free variables $\mathrm{ndv}(t)$ of a term (erasing the binder `x` at distributors so
needed variables remain free and $\alpha$-invariant). -/
def ndv : Term → Finset ℕ
  | .var x => {x}
  | .lam _ _ => ∅
  | .app t _ => t.ndv
  | .cut .esub t y u => if y ∈ t.ndv then t.ndv.erase y ∪ u.ndv else t.ndv
  | .cut .dist t x _ => t.ndv.erase x

@[simp] theorem ndv_var (x : ℕ) : (Term.var x).ndv = {x} := by rfl

@[simp] theorem ndv_lam (x : ℕ) (t : Term) : (Term.lam x t).ndv = ∅ := by rfl

@[simp] theorem ndv_app (t u : Term) : (Term.app t u).ndv = t.ndv := by rfl

@[simp] theorem ndv_esub (t : Term) (y : ℕ) (u : Term) :
    (Term.cut .esub t y u).ndv =
      if y ∈ t.ndv then t.ndv.erase y ∪ u.ndv else t.ndv := by rfl

@[simp] theorem ndv_dist (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .dist t x u).ndv = t.ndv.erase x := by rfl

/-- Every needed free variable of a term is a free variable of that term. -/
theorem ndv_subset_fv (t : Term) : t.ndv ⊆ t.fv := by
  induction t with
  | var x => simp
  | lam x t _ => simp
  | app t u iht _ => intro z hz; rw [fv_app]; exact Finset.mem_union_left u.fv (iht hz)
  | cut k t x u iht ihu =>
    cases k with
    | esub =>
      intro z hz; rw [fv_cut]; simp only [ndv_esub] at hz
      split_ifs at hz with hx
      · simp only [Finset.mem_union, Finset.mem_erase] at hz
        rcases hz with ⟨hne, hzt⟩ | hzu
        · exact Finset.mem_union_left u.fv (Finset.mem_erase.mpr ⟨hne, iht hzt⟩)
        · exact Finset.mem_union_right _ (ihu hzu)
      · have hne : z ≠ x := fun h => hx (h ▸ hz)
        exact Finset.mem_union_left u.fv (Finset.mem_erase.mpr ⟨hne, iht hz⟩)
    | dist =>
      intro z hz; rw [fv_cut]; simp only [ndv_dist, Finset.mem_erase] at hz
      exact Finset.mem_union_left u.fv (Finset.mem_erase.mpr ⟨hz.1, iht hz.2⟩)

/-- Variable permutations map needed free variables equivariantly. -/
@[simp] theorem mem_ndv_perm (π : Equiv.Perm ℕ) (z : ℕ) (t : Term) :
    z ∈ (t.perm π).ndv ↔ π.symm z ∈ t.ndv := by
  induction t generalizing z with
  | var x => simp [(Equiv.symm_apply_eq π).symm]
  | lam x t _ => simp
  | app t u iht _ => simp [iht]
  | cut k t x u iht ihu =>
    cases k with
    | esub =>
      simp only [perm_cut, ndv_esub, iht, Equiv.symm_apply_apply]
      split_ifs <;> simp [Equiv.symm_apply_eq, iht, ihu]
    | dist => simp [Equiv.symm_apply_eq, iht]

end Term

/-- $\alpha$-equivalent terms have the same needed free variables. -/
theorem AlphaEq.ndv_eq {t u : Term} (h : AlphaEq t u) : t.ndv = u.ndv := by
  induction h with
  | var x => rfl
  | app _ _ ih₁ _ => exact ih₁
  | lam _ _ _ => rfl
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    let z := freshVar (L ∪ t₁.fv ∪ t₂.fv ∪ {x₁, x₂})
    have hz : z ∉ L ∪ t₁.fv ∪ t₂.fv ∪ {x₁, x₂} := freshVar_notMem _
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hswap : (t₁.swapVar x₁ z).ndv = (t₂.swapVar x₂ z).ndv := ih₁ z hz.1.1.1
    have hz₁ : z ∉ t₁.ndv := fun hm => hz.1.1.2 (Term.ndv_subset_fv t₁ hm)
    have hz₂ : z ∉ t₂.ndv := fun hm => hz.1.2 (Term.ndv_subset_fv t₂ hm)
    have herase : t₁.ndv.erase x₁ = t₂.ndv.erase x₂ := by
      ext w
      by_cases hwz : w = z
      · subst hwz; simp [hz₁, hz₂]
      · have hmem : w ∈ (t₁.swapVar x₁ z).ndv ↔ w ∈ (t₂.swapVar x₂ z).ndv := by rw [hswap]
        rw [Term.swapVar_def, Term.swapVar_def, Term.mem_ndv_perm, Term.mem_ndv_perm,
          Equiv.symm_swap, Equiv.symm_swap] at hmem
        by_cases hwx₁ : w = x₁ <;> by_cases hwx₂ : w = x₂
        · subst hwx₁; subst hwx₂; simp
        · subst hwx₁
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwx₂ hwz] at hmem
          simp [hwx₂, hmem.symm, hz₁]
        · subst hwx₂
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwx₁ hwz] at hmem
          simp [hwx₁, hmem, hz₂]
        · simp only [Equiv.swap_apply_of_ne_of_ne hwx₁ hwz,
            Equiv.swap_apply_of_ne_of_ne hwx₂ hwz] at hmem
          simp [hwx₁, hwx₂, hmem]
    have hx_iff : x₁ ∈ t₁.ndv ↔ x₂ ∈ t₂.ndv := by
      have hmem : z ∈ (t₁.swapVar x₁ z).ndv ↔ z ∈ (t₂.swapVar x₂ z).ndv := by rw [hswap]
      rw [Term.swapVar_def, Term.swapVar_def, Term.mem_ndv_perm, Term.mem_ndv_perm,
        Equiv.symm_swap, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_right] at hmem
      exact hmem
    cases k with
    | esub =>
      simp only [Term.ndv_esub, hx_iff]
      split_ifs with hx
      · rw [herase, ih₂]
      · have hx₁ : x₁ ∉ t₁.ndv := fun h => hx (hx_iff.mp h)
        rw [← Finset.erase_eq_of_notMem hx₁, herase, Finset.erase_eq_of_notMem hx]
    | dist => simpa using herase

/-- Call-by-name neutral terms (`ne_name ::= x | ne_name t`). -/
inductive IsNameNeutral : Term → Prop
  | var (x : ℕ) : IsNameNeutral (.var x)
  | app {t u : Term} : IsNameNeutral t → IsNameNeutral (.app t u)

/-- Call-by-name normal forms (`no_name ::= λx. p | ne_name` with `p.IsPure`). -/
inductive IsNameNF : Term → Prop
  | lam (x : ℕ) (p : Term) : p.IsPure → IsNameNF (.lam x p)
  | neutral {t : Term} : IsNameNeutral t → IsNameNF t

/-- Call-by-need neutral terms: variables, applications with neutral head, cuts with non-needed
bound variable, and explicit substitutions with needed bound variable and neutral body. -/
inductive IsNeedNeutral : Term → Prop
  | var (x : ℕ) : IsNeedNeutral (.var x)
  | app {t u : Term} : IsNeedNeutral t → IsNeedNeutral (.app t u)
  | cut_notMem {k : CutKind} {t u : Term} (x : ℕ) :
      IsNeedNeutral t → x ∉ t.ndv → IsNeedNeutral (.cut k t x u)
  | esub_mem {t u : Term} (x : ℕ) :
      IsNeedNeutral t → IsNeedNeutral u → x ∈ t.ndv → IsNeedNeutral (.esub t x u)

/-- Call-by-need normal forms (`no ::= L⟨λx. t⟩ | ne`). -/
inductive IsNeedNF : Term → Prop
  | answer (L : ListCtx) (x : ℕ) (t : Term) : IsNeedNF (L.apply (.lam x t))
  | neutral {t : Term} : IsNeedNeutral t → IsNeedNF t

theorem IsNameNeutral.isNeedNeutral {t : Term} (h : IsNameNeutral t) : IsNeedNeutral t := by
  induction h with | var x => exact .var x | app _ ih => exact .app ih

theorem IsNameNF.isNeedNF {t : Term} (h : IsNameNF t) : IsNeedNF t := by
  cases h with
  | lam x p _ => simpa using IsNeedNF.answer .hole x p
  | neutral hn => exact .neutral hn.isNeedNeutral

/-! ### Call-by-name evaluation strategy (`→_ndB`, `→_ns`, `→_name`) -/

/-- Call-by-name distant $\beta$-step `→_ndB`. -/
inductive StepNameDB : Term → Term → Prop
  | root {t u : Term} : RootDB t u → StepNameDB t u
  | appL {t t' u : Term} : StepNameDB t t' → StepNameDB (.app t u) (.app t' u)
  | cutL {k : CutKind} {t t' u : Term} {x : ℕ} :
      StepNameDB t t' → StepNameDB (.cut k t x u) (.cut k t' x u)

/-- Call-by-name substitution step `→_ns`. -/
inductive StepNameSub : Term → Term → Prop
  | root {t u : Term} : RootSub t u → StepNameSub t u
  | appL {t t' u : Term} : StepNameSub t t' → StepNameSub (.app t u) (.app t' u)
  | distR {u t t' : Term} {x y : ℕ} :
      StepNameSub t t' → StepNameSub (.dist u x (.lam y t)) (.dist u x (.lam y t'))

/-- Call-by-name strategy `→_name`, union of `StepNameDB` and `StepNameSub`. -/
public abbrev StepName (t u : Term) : Prop := StepNameDB t u ∨ StepNameSub t u

/-- Call-by-name strategy modulo $\alpha$-equivalence. -/
public abbrev StepNameAlpha : Term → Term → Prop := AlphaStep StepName

theorem StepNameDB.to_stepDB {t u : Term} (h : StepNameDB t u) : StepDB t u := by
  induction h with
  | root hr => exact .root hr
  | appL _ ih => exact .appL ih
  | cutL _ ih => exact .cutL ih

theorem StepNameSub.to_stepSub {t u : Term} (h : StepNameSub t u) : StepSub t u := by
  induction h with
  | root hr => exact .root hr
  | appL _ ih => exact .appL ih
  | distR _ ih => exact .cutR (.lam ih)

theorem StepName.to_stepRestrictedR {t u : Term} (h : StepName t u) : StepRestrictedR t u := by
  rcases h with hdb | hs
  · induction hdb with
    | root hr => exact .root (Or.inl hr)
    | appL _ ih => exact .appL ih
    | cutL _ ih => exact .cutL ih
  · exact hs.to_stepSub.to_stepRestrictedR

/-! ### Multi-hole pure contexts, $\theta$-skeleton, and big-step/small-step extraction -/

/-- Multi-hole ($n$-ary) pure $\lambda$-contexts used to represent skeletons. -/
inductive NaryPureCtx : Type
  | hole
  | var (x : ℕ)
  | lam (x : ℕ) (c : NaryPureCtx)
  | app (c₁ c₂ : NaryPureCtx)
  deriving DecidableEq, Repr

namespace NaryPureCtx

/-- Number of holes occurring in an $n$-ary pure context. -/
def holes : NaryPureCtx → ℕ
  | .hole => 1
  | .var _ => 0
  | .lam _ c => c.holes
  | .app c₁ c₂ => c₁.holes + c₂.holes

@[simp] theorem holes_hole : NaryPureCtx.hole.holes = 1 := by rfl

@[simp] theorem holes_var (x : ℕ) : (NaryPureCtx.var x).holes = 0 := by rfl

@[simp] theorem holes_lam (x : ℕ) (c : NaryPureCtx) : (NaryPureCtx.lam x c).holes = c.holes := by
  rfl

@[simp] theorem holes_app (c₁ c₂ : NaryPureCtx) :
    (NaryPureCtx.app c₁ c₂).holes = c₁.holes + c₂.holes := by rfl

/-- Left-to-right plugging of a list of terms into the holes of an $n$-ary pure context. -/
def plug : NaryPureCtx → List Term → Term
  | .hole, t :: _ => t
  | .hole, [] => .var 0
  | .var x, _ => .var x
  | .lam x c, ts => .lam x (c.plug ts)
  | .app c₁ c₂, ts => .app (c₁.plug (ts.take c₁.holes)) (c₂.plug (ts.drop c₁.holes))

@[simp] theorem plug_hole_cons (t : Term) (ts : List Term) :
    NaryPureCtx.hole.plug (t :: ts) = t := by rfl

@[simp] theorem plug_var (x : ℕ) (ts : List Term) : (NaryPureCtx.var x).plug ts = .var x := by rfl

@[simp] theorem plug_lam (x : ℕ) (c : NaryPureCtx) (ts : List Term) :
    (NaryPureCtx.lam x c).plug ts = .lam x (c.plug ts) := by rfl

@[simp] theorem plug_app (c₁ c₂ : NaryPureCtx) (ts : List Term) :
    (NaryPureCtx.app c₁ c₂).plug ts =
      .app (c₁.plug (ts.take c₁.holes)) (c₂.plug (ts.drop c₁.holes)) := by rfl

theorem plug_app_append {c₁ c₂ : NaryPureCtx} {ts₁ ts₂ : List Term}
    (h : ts₁.length = c₁.holes) :
    (NaryPureCtx.app c₁ c₂).plug (ts₁ ++ ts₂) = .app (c₁.plug ts₁) (c₂.plug ts₂) := by
  simp [h]

/-- Plugging pure terms into every hole of an $n$-ary pure context produces a pure term. -/
theorem isPure_plug {c : NaryPureCtx} {ts : List Term}
    (hlen : ts.length = c.holes) (hp : ∀ t ∈ ts, t.IsPure) : (c.plug ts).IsPure := by
  induction c generalizing ts with
  | hole => cases ts with | nil => simp at hlen | cons t rest => exact hp t (by simp)
  | var x => simp
  | lam x c ih => exact (Term.isPure_lam_iff x _).mpr (ih hlen hp)
  | app c₁ c₂ ih₁ ih₂ =>
    simp only [holes_app] at hlen; rw [plug_app, Term.isPure_app_iff]
    refine ⟨ih₁ ?_ ?_, ih₂ ?_ ?_⟩
    · rw [List.length_take]; omega
    · intro t ht; exact hp t (List.mem_of_mem_take ht)
    · rw [List.length_drop]; omega
    · intro t ht; exact hp t (List.mem_of_mem_drop ht)

end NaryPureCtx

/-- The $\theta$-skeleton of a pure term: maximal subterms whose free variables are disjoint from
`θ` are replaced by holes. -/
def thetaSkeleton (θ : Finset ℕ) : Term → NaryPureCtx
  | .var x => if Disjoint θ {x} then .hole else .var x
  | .lam x p =>
    if Disjoint θ (p.fv.erase x) then .hole else .lam x (thetaSkeleton (insert x θ) p)
  | .app p₁ p₂ =>
    if Disjoint θ (p₁.fv ∪ p₂.fv) then .hole else .app (thetaSkeleton θ p₁) (thetaSkeleton θ p₂)
  | .cut _ _ _ _ => .hole

@[simp] theorem thetaSkeleton_var (θ : Finset ℕ) (x : ℕ) :
    thetaSkeleton θ (.var x) = if Disjoint θ {x} then .hole else .var x := by rfl

@[simp] theorem thetaSkeleton_lam (θ : Finset ℕ) (x : ℕ) (p : Term) :
    thetaSkeleton θ (.lam x p) =
      if Disjoint θ (p.fv.erase x) then .hole else .lam x (thetaSkeleton (insert x θ) p) := by rfl

@[simp] theorem thetaSkeleton_app (θ : Finset ℕ) (p₁ p₂ : Term) :
    thetaSkeleton θ (.app p₁ p₂) =
      if Disjoint θ (p₁.fv ∪ p₂.fv) then .hole
      else .app (thetaSkeleton θ p₁) (thetaSkeleton θ p₂) := by rfl

@[simp] theorem thetaSkeleton_cut (θ : Finset ℕ) (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    thetaSkeleton θ (.cut k t x u) = .hole := by rfl

theorem thetaSkeleton_of_disjoint {θ : Finset ℕ} {p : Term} (h : Disjoint θ p.fv) :
    thetaSkeleton θ p = .hole := by
  cases p with
  | var x =>
    rw [Term.fv_var] at h; rw [thetaSkeleton_var, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
  | lam x p =>
    rw [Term.fv_lam] at h; rw [thetaSkeleton_lam, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
  | app p₁ p₂ =>
    rw [Term.fv_app] at h; rw [thetaSkeleton_app, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
  | cut k t x u => simp

/-- Ordered left-to-right list of maximal free expressions (MFEs) of a term with respect to `θ`. -/
def mfeList (θ : Finset ℕ) : Term → List Term
  | .var x => if Disjoint θ {x} then [.var x] else []
  | .lam x p => if Disjoint θ (p.fv.erase x) then [.lam x p] else mfeList (insert x θ) p
  | .app p₁ p₂ =>
    if Disjoint θ (p₁.fv ∪ p₂.fv) then [.app p₁ p₂] else mfeList θ p₁ ++ mfeList θ p₂
  | .cut k t x u => [.cut k t x u]

@[simp] theorem mfeList_var (θ : Finset ℕ) (x : ℕ) :
    mfeList θ (.var x) = if Disjoint θ {x} then [.var x] else [] := by rfl

@[simp] theorem mfeList_lam (θ : Finset ℕ) (x : ℕ) (p : Term) :
    mfeList θ (.lam x p) =
      if Disjoint θ (p.fv.erase x) then [.lam x p] else mfeList (insert x θ) p := by rfl

@[simp] theorem mfeList_app (θ : Finset ℕ) (p₁ p₂ : Term) :
    mfeList θ (.app p₁ p₂) =
      if Disjoint θ (p₁.fv ∪ p₂.fv) then [.app p₁ p₂] else mfeList θ p₁ ++ mfeList θ p₂ := by rfl

@[simp] theorem mfeList_cut (θ : Finset ℕ) (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    mfeList θ (.cut k t x u) = [.cut k t x u] := by rfl

theorem mfeList_of_disjoint {θ : Finset ℕ} {p : Term} (h : Disjoint θ p.fv) :
    mfeList θ p = [p] := by
  cases p with
  | var x =>
    rw [Term.fv_var] at h; rw [mfeList_var, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
  | lam x p =>
    rw [Term.fv_lam] at h; rw [mfeList_lam, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
  | app p₁ p₂ =>
    rw [Term.fv_app] at h; rw [mfeList_app, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
  | cut k t x u => simp

/-- The number of holes in `thetaSkeleton θ p` equals the number of MFEs in `mfeList θ p`. -/
theorem holes_thetaSkeleton_eq_length_mfeList (θ : Finset ℕ) (p : Term) :
    (thetaSkeleton θ p).holes = (mfeList θ p).length := by
  induction p generalizing θ with
  | var x => by_cases h : Disjoint θ {x} <;> simp [h]
  | lam x p ih => by_cases h : Disjoint θ (p.fv.erase x) <;> simp [h, ih]
  | app p₁ p₂ ih₁ ih₂ => by_cases h : Disjoint θ (p₁.fv ∪ p₂.fv) <;> simp [h, ih₁, ih₂]
  | cut k t x u => simp

/-- Plugging the MFE list back into the $\theta$-skeleton reconstructs `p`. -/
theorem plug_thetaSkeleton_mfeList (θ : Finset ℕ) (p : Term) :
    (thetaSkeleton θ p).plug (mfeList θ p) = p := by
  induction p generalizing θ with
  | var x => by_cases h : Disjoint θ {x} <;> simp [h]
  | lam x p ih => by_cases h : Disjoint θ (p.fv.erase x) <;> simp [h, ih]
  | app p₁ p₂ ih₁ ih₂ =>
    by_cases h : Disjoint θ (p₁.fv ∪ p₂.fv)
    · simp [h]
    · simp only [thetaSkeleton_app, mfeList_app, h, ↓reduceIte]
      rw [NaryPureCtx.plug_app_append (holes_thetaSkeleton_eq_length_mfeList θ p₁).symm, ih₁, ih₂]
  | cut k t x u => simp

/-- Every maximal free expression in `mfeList θ p` has free variables disjoint from `θ`. -/
theorem disjoint_fv_of_mem_mfeList {θ : Finset ℕ} {p q : Term}
    (hp : p.IsPure) (hq : q ∈ mfeList θ p) : Disjoint θ q.fv := by
  induction p generalizing θ with
  | var x =>
    by_cases h : Disjoint θ {x}
    · simp only [mfeList_var, h, ↓reduceIte, List.mem_singleton] at hq; subst hq; rwa [Term.fv_var]
    · simp [h] at hq
  | lam x p ih =>
    have hp' : p.IsPure := (Term.isPure_lam_iff x p).mp hp
    by_cases h : Disjoint θ (p.fv.erase x)
    · simp only [mfeList_lam, h, ↓reduceIte, List.mem_singleton] at hq; subst hq; rwa [Term.fv_lam]
    · simp only [mfeList_lam, h, ↓reduceIte] at hq
      exact (ih hp' hq).mono_left (Finset.subset_insert x θ)
  | app p₁ p₂ ih₁ ih₂ =>
    rcases (Term.isPure_app_iff p₁ p₂).mp hp with ⟨hp₁, hp₂⟩
    by_cases h : Disjoint θ (p₁.fv ∪ p₂.fv)
    · simp only [mfeList_app, h, ↓reduceIte, List.mem_singleton] at hq; subst hq; rwa [Term.fv_app]
    · simp only [mfeList_app, h, ↓reduceIte, List.mem_append] at hq
      exact hq.elim (ih₁ hp₁) (ih₂ hp₂)
  | cut k t x u => exact ((Term.isPure_cut_iff k t x u).mp hp).elim

/-- Every MFE of a pure term is pure. -/
theorem isPure_of_mem_mfeList {θ : Finset ℕ} {p q : Term}
    (hp : p.IsPure) (hq : q ∈ mfeList θ p) : q.IsPure := by
  induction p generalizing θ with
  | var x =>
    by_cases h : Disjoint θ {x}
    · simp only [mfeList_var, h, ↓reduceIte, List.mem_singleton] at hq; subst hq; exact hp
    · simp [h] at hq
  | lam x p ih =>
    have hp' : p.IsPure := (Term.isPure_lam_iff x p).mp hp
    by_cases h : Disjoint θ (p.fv.erase x)
    · simp only [mfeList_lam, h, ↓reduceIte, List.mem_singleton] at hq; subst hq; exact hp
    · simp only [mfeList_lam, h, ↓reduceIte] at hq; exact ih hp' hq
  | app p₁ p₂ ih₁ ih₂ =>
    rcases (Term.isPure_app_iff p₁ p₂).mp hp with ⟨hp₁, hp₂⟩
    by_cases h : Disjoint θ (p₁.fv ∪ p₂.fv)
    · simp only [mfeList_app, h, ↓reduceIte, List.mem_singleton] at hq; subst hq; exact hp
    · simp only [mfeList_app, h, ↓reduceIte, List.mem_append] at hq
      exact hq.elim (ih₁ hp₁) (ih₂ hp₂)
  | cut k t x u => exact ((Term.isPure_cut_iff k t x u).mp hp).elim

/-- Big-step skeleton and MFE splitting relation `p ⇓_θ t`. -/
inductive BigStepSkel : Finset ℕ → Term → Term → Prop
  | mfe (θ : Finset ℕ) (p : Term) (x : ℕ)
      (hdisj : Disjoint θ p.fv) (hxθ : x ∉ θ) (hxp : x ∉ p.fv) :
      BigStepSkel θ p (.esub (.var x) x p)
  | var (θ : Finset ℕ) (x : ℕ) (hx : x ∈ θ) : BigStepSkel θ (.var x) (.var x)
  | lam (θ : Finset ℕ) (x : ℕ) (p p' : Term) (L : ListCtx)
      (hnd : ¬ Disjoint θ (p.fv.erase x)) (hp' : p'.IsPure)
      (hxLfv : x ∉ L.fv) (hxLdom : x ∉ L.dom)
      (hsub : BigStepSkel (insert x θ) p (L.apply p')) :
      BigStepSkel θ (.lam x p) (L.apply (.lam x p'))
  | app (θ : Finset ℕ) (p q p' q' : Term) (L₁ L₂ : ListCtx)
      (hnd : ¬ Disjoint θ (p.fv ∪ q.fv)) (hp' : p'.IsPure) (hq' : q'.IsPure)
      (hcap₁ : Disjoint L₁.dom q'.fv) (hcap₂ : Disjoint L₂.dom (p'.fv ∪ L₁.fv))
      (hdom : Disjoint L₁.dom L₂.dom)
      (hp : BigStepSkel θ p (L₁.apply p')) (hq : BigStepSkel θ q (L₂.apply q')) :
      BigStepSkel θ (.app p q) (L₂.apply (L₁.apply (.app p' q')))

/-- Root small-step skeleton-extraction rules parameterized by the focused variable `y`. -/
inductive RootSkelSS (y : ℕ) : Term → Term → Prop
  | var (x : ℕ) (t : Term) : RootSkelSS y (.esub t x (.var y)) (Term.subst x (.var y) t)
  | app (x x₁ x₂ : ℕ) (t p₁ p₂ : Term)
      (hy : y ∈ (Term.app p₁ p₂).fv) (hp₁ : p₁.IsPure) (hp₂ : p₂.IsPure)
      (hne : x₁ ≠ x₂) (h₁x : x₁ ≠ x) (h₂x : x₂ ≠ x)
      (h₁t : x₁ ∉ t.fv) (h₂t : x₂ ∉ t.fv)
      (h₁p₁ : x₁ ∉ p₁.fv) (h₂p₁ : x₂ ∉ p₁.fv)
      (h₁p₂ : x₁ ∉ p₂.fv) (h₂p₂ : x₂ ∉ p₂.fv) :
      RootSkelSS y (.esub t x (.app p₁ p₂))
        (.esub (.esub (Term.subst x (.app (.var x₁) (.var x₂)) t) x₁ p₁) x₂ p₂)
  | dist (x z w : ℕ) (t p : Term)
      (hy : y ∈ (Term.lam z p).fv) (hp : p.IsPure) (hwz : w ≠ z) (hwp : w ∉ p.fv) :
      RootSkelSS y (.esub t x (.lam z p)) (.dist t x (.lam z (.esub (.var w) w p)))
  | abs (x z : ℕ) (L : ListCtx) (t p : Term)
      (hy : y ∈ (Term.lam z (L.apply p)).fv) (hp : p.IsPure) (hL : IsCommList L)
      (hzLfv : z ∉ L.fv) (hzLdom : z ∉ L.dom) (hcap : Disjoint L.dom (t.fv.erase x)) :
      RootSkelSS y (.dist t x (.lam z (L.apply p))) (L.apply (Term.subst x (.lam z p) t))

theorem RootSkelSS.to_rootSub {y : ℕ} {t u : Term} (h : RootSkelSS y t u) : RootSub t u := by
  cases h with
  | var x t =>
    exact Or.inr (Or.inr (Or.inr (by simpa using (RootVar.var .hole x y t (by simp)))))
  | app x x₁ x₂ t p₁ p₂ _ _ _ hne h₁x h₂x h₁t h₂t h₁p₁ h₂p₁ h₁p₂ h₂p₂ =>
    exact Or.inl (by
      simpa using (RootApp.app .hole x x₁ x₂ t p₁ p₂
        hne h₁x h₂x h₁t h₂t h₁p₁ h₂p₁ h₁p₂ h₂p₂ (by simp)))
  | dist x z w t p _ _ hwz hwp =>
    exact Or.inr (Or.inl (by simpa using (RootDist.dist .hole x z w t p hwz hwp (by simp))))
  | abs x z L t p _ hp _ hzLfv hzLdom hcap =>
    exact Or.inr (Or.inr (Or.inl (RootAbs.abs L x z t (L.apply p) p hp (.refl _)
      hzLfv hzLdom hcap)))

/-- Small-step skeleton-extraction strategy `→_st` on linear cut values. -/
inductive StepSkelSS : Term → Term → Prop
  | top (y : ℕ) (L : ListCtx) {t t' : Term}
      (hroot : RootSkelSS y t t') (hy : y ∈ t.fv)
      (hL : IsCommList L) (hyLfv : y ∉ L.fv) (hyLdom : y ∉ L.dom) :
      StepSkelSS (.lam y (L.apply t)) (.lam y (L.apply t'))
  | deep (y x : ℕ) (L : ListCtx) (u : Term) {t t' : Term}
      (hstep : StepSkelSS t t') (hy : y ∈ t.fv)
      (hL : IsCommList L) (hyLfv : y ∉ L.fv) (hyLdom : y ∉ L.dom) :
      StepSkelSS (.lam y (L.apply (.dist u x t))) (.lam y (L.apply (.dist u x t')))

/-- Small-step skeleton extraction modulo $\alpha$-equivalence. -/
public abbrev StepSkelSSAlpha : Term → Term → Prop := AlphaStep StepSkelSS

theorem StepSkelSS.to_stepSub {t u : Term} (h : StepSkelSS t u) : StepSub t u := by
  induction h with
  | top _ L hroot _ _ _ _ => exact CtxStep.lam ((CtxStep.root hroot.to_rootSub).apply_listCtx L)
  | deep _ _ L _ _ _ _ _ _ ih => exact CtxStep.lam ((CtxStep.cutR ih).apply_listCtx L)

/-- Small-step skeleton normal-form relation `t ⇓_st u` (modulo $\alpha$-equivalence). -/
def HasSkelSSNF (t u : Term) : Prop :=
  Relation.HasNormalForm (Relation.QuotRel alphaSetoid StepSkelSS)
    (Quotient.mk alphaSetoid t) (Quotient.mk alphaSetoid u)

theorem hasSkelSSNF_def (t u : Term) :
    HasSkelSSNF t u =
      Relation.HasNormalForm (Relation.QuotRel alphaSetoid StepSkelSS)
        (Quotient.mk alphaSetoid t) (Quotient.mk alphaSetoid u) := by rfl

theorem hasSkelSSNF_iff {t u : Term} :
    HasSkelSSNF t u ↔
      (AlphaEq t u ∨ Relation.TransGen StepSkelSSAlpha t u) ∧
        Relation.IsNormalForm StepSkelSSAlpha u := by
  rw [hasSkelSSNF_def, Relation.hasNormalForm_iff,
    reflTransGen_quotRel_alphaSetoid_mk_iff, isNormalForm_quotRel_alphaSetoid_mk_iff]

/-! ### Call-by-need evaluation strategy (`→_need`) -/

/-- Call-by-need distant $\beta$-rule `L⟨λx. p⟩ u ↦_dB L⟨p [x / u]⟩` on values. -/
inductive RootNeedDB : Term → Term → Prop
  | db (L : ListCtx) (x : ℕ) (p u : Term) (hp : p.IsPure) (hcap : Disjoint L.dom u.fv) :
      RootNeedDB (.app (L.apply (.lam x p)) u) (L.apply (.esub p x u))

/-- Call-by-need skeleton-splitting rule
`N⟨⟨x⟩⟩ [x / L⟨λy. p⟩] ↦_spl L⟨LL⟨N⟨⟨x⟩⟩ [x // λy. p']⟩⟩` where `λy. z [z / p] ⇓_st λy. LL⟨p'⟩`. -/
inductive RootNeedSpl : Term → Term → Prop
  | spl (N : NeedCtx) (L LL : ListCtx) (x y z : ℕ) (p p' : Term)
      (hN : N.WellFormed) (hxN : x ∉ N.capturedVars)
      (hp : p.IsPure) (hp' : p'.IsPure) (hLL : IsCommList LL)
      (hzy : z ≠ y) (hzp : z ∉ p.fv)
      (hskel : HasSkelSSNF (.lam y (.esub (.var z) z p)) (.lam y (LL.apply p')))
      (hyLLfv : y ∉ LL.fv) (hyLLdom : y ∉ LL.dom) (hxLLdom : x ∉ LL.dom)
      (hcapL : Disjoint L.dom ((N.apply (.var x)).fv.erase x))
      (hcapLL : Disjoint LL.dom ((N.apply (.var x)).fv.erase x)) :
      RootNeedSpl (.esub (N.apply (.var x)) x (L.apply (.lam y p)))
        (L.apply (LL.apply (.dist (N.apply (.var x)) x (.lam y p'))))

/-- Call-by-need linear value-substitution rule `N⟨⟨x⟩⟩ [x // v] ↦_lsub N⟨⟨v⟩⟩ [x // v]`,
requiring `x ∉ v.fv` so duplicating `v` under `[x // v]` avoids variable capture. -/
inductive RootNeedSub : Term → Term → Prop
  | lsub (N : NeedCtx) (x : ℕ) (v : Term)
      (hN : N.WellFormed) (hxN : x ∉ N.capturedVars) (hv : v.IsValue)
      (hxvfv : x ∉ v.fv) (hcap : N.NoCapture v) :
      RootNeedSub (.dist (N.apply (.var x)) x v) (.dist (N.apply v) x v)

/-- Union of the three call-by-need root rules. -/
public abbrev RootNeed (t u : Term) : Prop :=
  RootNeedDB t u ∨ RootNeedSpl t u ∨ RootNeedSub t u

/-- Call-by-need strategy `→_need`: closure of `RootNeed` under well-formed need contexts. -/
inductive StepNeed : Term → Term → Prop
  | root {t u : Term} : RootNeed t u → StepNeed t u
  | appL {t t' u : Term} : StepNeed t t' → StepNeed (.app t u) (.app t' u)
  | cutL {k : CutKind} {t t' u : Term} {x : ℕ} :
      StepNeed t t' → StepNeed (.cut k t x u) (.cut k t' x u)
  | esubR (N₁ : NeedCtx) {x : ℕ} {u u' : Term} :
      N₁.WellFormed → x ∉ N₁.capturedVars → StepNeed u u' →
      StepNeed (.esub (N₁.apply (.var x)) x u) (.esub (N₁.apply (.var x)) x u')

/-- Call-by-need strategy modulo $\alpha$-equivalence. -/
public abbrev StepNeedAlpha : Term → Term → Prop := AlphaStep StepNeed

theorem StepNeed.apply_needCtx {N : NeedCtx} (hN : N.WellFormed) {t u : Term}
    (h : StepNeed t u) : StepNeed (N.apply t) (N.apply u) := by
  induction N with
  | hole => simpa using h
  | appL N s ih => simpa using StepNeed.appL (ih ((NeedCtx.wellFormed_appL N s).mp hN))
  | cutL k N x s ih =>
    simpa using StepNeed.cutL (ih ((NeedCtx.wellFormed_cutL k N x s).mp hN))
  | esubR N₁ x N₂ _ ih₂ =>
    rcases (NeedCtx.wellFormed_esubR N₁ x N₂).mp hN with ⟨hN₁, hN₂, hxN₁⟩
    simpa using StepNeed.esubR N₁ hN₁ hxN₁ (ih₂ hN₂)

/-- Inductive `StepNeed` coincides with explicit closure of `RootNeed` under well-formed
`NeedCtx`. -/
theorem stepNeed_iff_exists_needCtx {a b : Term} :
    StepNeed a b ↔
      ∃ (N : NeedCtx) (t₁ t₂ : Term),
        N.WellFormed ∧ N.apply t₁ = a ∧ N.apply t₂ = b ∧ RootNeed t₁ t₂ := by
  constructor
  · intro h
    induction h with
    | root hr => exact ⟨.hole, _, _, NeedCtx.wellFormed_hole.mpr trivial, by simp, by simp, hr⟩
    | @appL _ _ u _ ih =>
      rcases ih with ⟨N, _, _, hN, rfl, rfl, hr⟩
      exact ⟨.appL N u, _, _, (NeedCtx.wellFormed_appL N u).mpr hN, by simp, by simp, hr⟩
    | @cutL k _ _ u x _ ih =>
      rcases ih with ⟨N, _, _, hN, rfl, rfl, hr⟩
      exact ⟨.cutL k N x u, _, _, (NeedCtx.wellFormed_cutL k N x u).mpr hN, by simp, by simp, hr⟩
    | @esubR N₁ x _ _ hN₁ hxN₁ _ ih =>
      rcases ih with ⟨N₂, _, _, hN₂, rfl, rfl, hr⟩
      exact ⟨.esubR N₁ x N₂, _, _, (NeedCtx.wellFormed_esubR N₁ x N₂).mpr ⟨hN₁, hN₂, hxN₁⟩,
        by simp, by simp, hr⟩
  · rintro ⟨N, _, _, hN, rfl, rfl, hr⟩; exact (StepNeed.root hr).apply_needCtx hN

/-! ### Observational equivalence -/

/-- Contextual observational equivalence on raw terms for a reduction relation `r`. -/
public abbrev ObsEquivR (r : Term → Term → Prop) (t u : Term) : Prop :=
  Relation.ObsEquiv Ctx.apply r t u

/-- Contextual observational equivalence restricted to well-formed $\lambda_R$ contexts. -/
public abbrev ObsEquivRTerm (r : Term → Term → Prop) (t u : Term) : Prop :=
  Relation.ObsEquiv (fun C : { C : Ctx // C.IsRTerm } => C.1.apply) r t u

/-- Contextual observational equivalence on $\alpha$-equivalence classes `AlphaTerm`. -/
public abbrev ObsEquivAlpha (r : AlphaTerm → AlphaTerm → Prop) (t u : AlphaTerm) : Prop :=
  Relation.ObsEquiv AlphaTerm.applyCtx r t u

/-! ### Non-vacuity witnesses -/

/-- Witness of a concrete distant $\beta$-reduction step: `(λ0. 0) 1 →_dB 0 [0 / 1]`. -/
theorem exists_stepDB : ∃ t u : Term, StepDB t u :=
  ⟨.app (.lam 0 (.var 0)) (.var 1), .esub (.var 0) 0 (.var 1),
    .root (by simpa using (RootDB.db .hole 0 (.var 0) (.var 1) (by simp)))⟩

/-- Witness of a concrete permutation step: `λ0. (0 [1 / 2]) →_π (λ0. 0) [1 / 2]`. -/
theorem exists_stepPerm : ∃ t u : Term, StepPerm t u :=
  ⟨.lam 0 (.esub (.var 0) 1 (.var 2)), .esub (.lam 0 (.var 0)) 1 (.var 2),
    .root (RootPerm.lam .esub 0 1 (.var 0) (.var 2) (by simp) (by decide))⟩

/-- Witnesses separating linear cut values (`λ0. (1 2) [1 / I] [2 / I] ∈ T`) from non-linear
cut abstractions (`λ0. (1 1) [1 / I] ∉ T`). -/
theorem exists_isLinearCutValue_and_not :
    (∃ t : Term, IsLinearCutValue t ∧ ¬ t.IsValue) ∧ (∃ t : Term, ¬ IsLinearCutValue t) := by
  refine ⟨⟨.lam 0 (.esub (.esub (.app (.var 1) (.var 2)) 1 Term.idTerm) 2 Term.idTerm), ?_, ?_⟩,
    ⟨.lam 0 (.esub (.app (.var 1) (.var 1)) 1 Term.idTerm), ?_⟩⟩
  · have h := IsLinearCutValue.mk 0 (.esub (.esub .hole 1 Term.idTerm) 2 Term.idTerm)
      (.app (.var 1) (.var 2)) (by simp) ?_ ?_
    · simpa using h
    · refine IsCommList.esub _ 2 Term.idTerm ?_ (by simp [Term.idTerm_def])
        (by simp [Term.idTerm_def]) (by simp)
      exact IsCommList.esub .hole 1 Term.idTerm .hole (by simp [Term.idTerm_def])
        (by simp) (by simp)
    · intro y hy
      simp only [ListCtx.dom_esub, ListCtx.dom_hole, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hy
      rcases hy with rfl | rfl <;> simp
  · rintro ⟨x, p, heq, hp⟩
    injection heq with _ hp_eq; subst hp_eq; simp at hp
  · intro h
    generalize heq : Term.lam 0 (.esub (.app (.var 1) (.var 1)) 1 Term.idTerm) = t at h
    cases h with
    | mk x L p hp _ hocc =>
      injection heq with _ heq
      cases L with
      | hole => rw [ListCtx.apply_hole] at heq; rw [← heq] at hp; simp at hp
      | esub L₁ z u =>
        rw [ListCtx.apply_esub] at heq
        injection heq with _ hL₁ hz _
        cases L₁ with
        | hole =>
          rw [ListCtx.apply_hole] at hL₁
          have h1 : p.occCount z = 1 := hocc z (by simp)
          rw [← hL₁, ← hz] at h1; simp at h1
        | esub _ _ _ => rw [ListCtx.apply_esub] at hL₁; cases hL₁
        | dist _ _ _ _ => rw [ListCtx.apply_dist] at hL₁; cases hL₁
      | dist L₁ z w u => rw [ListCtx.apply_dist] at heq; cases heq

/-- Witness of a strictly increasing chain in `CutObj`: `a(1, 2) < a(1, 4) < b(1) < a(2, 0)`. -/
theorem exists_cutObj_lt :
    CutObj.esub 1 2 < CutObj.esub 1 4 ∧
      CutObj.esub 1 4 < CutObj.dist 1 ∧
      CutObj.dist 1 < CutObj.esub 2 0 :=
  ⟨Or.inr ⟨rfl, by omega⟩, by simp [CutObj.lt_iff], by simp [CutObj.lt_iff]⟩

end

end NodeReplication
