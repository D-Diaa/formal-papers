module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.MainSoundness
public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.TypeInformativeSoundness
public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.BooleanDisjunction
import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformSequentRules

/-!
# Simpler Existential Clause Soundness and Precise-Type Simplifications

This module defines the type-informative functional interpretation ($\mathcal{I}$-interpretation)
under the simpler existential quantifier clause (`iPosTypesSimpler`, `iNegTypesSimpler`,
`iInterpSimpler`) parameterized by a predicate `S` on finite types, proves the bidirectional
Dialectica witness coercion under `SimplerExistsCond`, establishes the Main Soundness Theorem
(`main_soundness_simpler`) for the simpler interpretation, and derives precise-type Dialectica
quantifier and Boolean disjunction simplifications.

All results are proved under standard Lean axioms.

## Main declarations

- `FunctionalInterpretation.BaseInterp.iPosTypesSimpler`,
  `FunctionalInterpretation.BaseInterp.iNegTypesSimpler`, and
  `FunctionalInterpretation.BaseInterp.iInterpSimpler`: positive/negative witness types and
  interpretation relation under the simpler existential quantifier clause.
- `FunctionalInterpretation.BaseInterp.SimplerExistsCond`,
  `FunctionalInterpretation.BaseInterp.isIInterpretable_of_isIInterpretableSimpler`, and
  `FunctionalInterpretation.BaseInterp.isISequentWitnessedSimpler_of_isISequentWitnessed`:
  semantic existential condition and bidirectional witness coercion with the standard
  $\mathcal{I}$-interpretation.
- `FunctionalInterpretation.BaseInterp.main_soundness_simpler` and
  `FunctionalInterpretation.BaseInterp.isIInterpretableSimpler_of_seqDeriv`: Main Soundness
  Theorem and empty-antecedent corollary for the simpler existential clause.
- `FunctionalInterpretation.BaseInterp.simplerExistsCond_of_precise`,
  `FunctionalInterpretation.BaseInterp.iInterpSimpler_ex_precise`,
  `FunctionalInterpretation.BaseInterp.iInterpSimpler_all_precise`, and
  `FunctionalInterpretation.BaseInterp.iInterpSimpler_boolOr_precise`: precise-type Dialectica
  quantifier and Boolean disjunction simplifications.
-/

public section

namespace FunctionalInterpretation

universe u v w z a b c

namespace BaseInterp

/-! ### Simpler existential clause interpretation and soundness -/

section SimplerExistential
variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

mutual
/-- Positive witnessing star-type tuple under the simpler existential clause for `S`. -/
@[expose] noncomputable def iPosTypesSimpler (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    (S : FiniteType L.Ground → Prop) :
    {Δ : List (FiniteType L.Ground)} → SrcFormula L Δ → List (StarType W)
  | _, .bot | _, .eq _ _ => []
  | _, .rel r _ => B.posTypes (.inl r)
  | _, .and φ ψ => iPosTypesSimpler B S φ ++ iPosTypesSimpler B S ψ
  | _, .imp φ ψ => funTuple (iPosTypesSimpler B S φ) (iPosTypesSimpler B S ψ) ++
      funTuple (iPosTypesSimpler B S φ ++ iNegTypesSimpler B S ψ)
        (starTuple (iNegTypesSimpler B S φ))
  | _, .all σ φ => funTuple (B.typePosTypes σ) (iPosTypesSimpler B S φ) ++
      funTuple (B.typePosTypes σ ++ iNegTypesSimpler B S φ) (starTuple (B.typeNegTypes σ))
  | _, .ex σ φ => B.typePosTypes σ ++ iPosTypesSimpler B S φ

/-- Negative witnessing star-type tuple under the simpler existential clause for `S`. -/
@[expose] noncomputable def iNegTypesSimpler (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    (S : FiniteType L.Ground → Prop) :
    {Δ : List (FiniteType L.Ground)} → SrcFormula L Δ → List (StarType W)
  | _, .bot | _, .eq _ _ => []
  | _, .rel r _ => B.negTypes (.inl r)
  | _, .and φ ψ => iNegTypesSimpler B S φ ++ iNegTypesSimpler B S ψ
  | _, .imp φ ψ => iPosTypesSimpler B S φ ++ iNegTypesSimpler B S ψ
  | _, .all σ φ => B.typePosTypes σ ++ iNegTypesSimpler B S φ
  | _, .ex σ φ => @ite _ (S σ) (Classical.propDecidable (S σ))
      (B.typeNegTypes σ ++ iNegTypesSimpler B S φ)
      (starTuple (B.typeNegTypes σ ++ iNegTypesSimpler B S φ))
end

section SimplerSimp
variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (S : FiniteType L.Ground → Prop)
variable {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
@[simp] lemma iPosTypesSimpler_bot : B.iPosTypesSimpler S (.bot : SrcFormula L Δ) = [] := rfl

@[simp] lemma iPosTypesSimpler_eq (t u : SrcTerm L Δ σ) :
    B.iPosTypesSimpler S (.eq t u) = [] := rfl

@[simp] lemma iPosTypesSimpler_rel (r : L.Rel) (a : SrcTermTuple L Δ (L.relArity r)) :
    B.iPosTypesSimpler S (.rel r a) = B.posTypes (.inl r) := rfl

@[simp] lemma iPosTypesSimpler_and (φ ψ : SrcFormula L Δ) :
    B.iPosTypesSimpler S (φ.and ψ) = B.iPosTypesSimpler S φ ++ B.iPosTypesSimpler S ψ := rfl

@[simp] lemma iPosTypesSimpler_imp (φ ψ : SrcFormula L Δ) :
    B.iPosTypesSimpler S (φ.imp ψ) = funTuple (B.iPosTypesSimpler S φ) (B.iPosTypesSimpler S ψ) ++
      funTuple (B.iPosTypesSimpler S φ ++ B.iNegTypesSimpler S ψ)
        (starTuple (B.iNegTypesSimpler S φ)) := rfl

@[simp] lemma iPosTypesSimpler_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iPosTypesSimpler S (.all σ φ) = funTuple (B.typePosTypes σ) (B.iPosTypesSimpler S φ) ++
      funTuple (B.typePosTypes σ ++ B.iNegTypesSimpler S φ) (starTuple (B.typeNegTypes σ)) := rfl

@[simp] lemma iPosTypesSimpler_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iPosTypesSimpler S (.ex σ φ) = B.typePosTypes σ ++ B.iPosTypesSimpler S φ := rfl

@[simp] lemma iNegTypesSimpler_bot : B.iNegTypesSimpler S (.bot : SrcFormula L Δ) = [] := rfl

@[simp] lemma iNegTypesSimpler_eq (t u : SrcTerm L Δ σ) :
    B.iNegTypesSimpler S (.eq t u) = [] := rfl

@[simp] lemma iNegTypesSimpler_rel (r : L.Rel) (a : SrcTermTuple L Δ (L.relArity r)) :
    B.iNegTypesSimpler S (.rel r a) = B.negTypes (.inl r) := rfl

@[simp] lemma iNegTypesSimpler_and (φ ψ : SrcFormula L Δ) :
    B.iNegTypesSimpler S (φ.and ψ) = B.iNegTypesSimpler S φ ++ B.iNegTypesSimpler S ψ := rfl

@[simp] lemma iNegTypesSimpler_imp (φ ψ : SrcFormula L Δ) :
    B.iNegTypesSimpler S (φ.imp ψ) = B.iPosTypesSimpler S φ ++ B.iNegTypesSimpler S ψ := rfl

@[simp] lemma iNegTypesSimpler_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iNegTypesSimpler S (.all σ φ) = B.typePosTypes σ ++ B.iNegTypesSimpler S φ := rfl

@[simp] lemma iNegTypesSimpler_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iNegTypesSimpler S (.ex σ φ) = @ite _ (S σ) (Classical.propDecidable (S σ))
      (B.typeNegTypes σ ++ B.iNegTypesSimpler S φ)
      (starTuple (B.typeNegTypes σ ++ B.iNegTypesSimpler S φ)) := rfl

lemma iNegTypesSimpler_ex_pos (hS : S σ) (φ : SrcFormula L (σ :: Δ)) :
    B.iNegTypesSimpler S (.ex σ φ) = B.typeNegTypes σ ++ B.iNegTypesSimpler S φ := by
  classical rw [iNegTypesSimpler_ex]; exact ite_eq_left_iff.mpr (fun h ↦ (h hS).elim)

lemma iNegTypesSimpler_ex_neg (hS : ¬ S σ) (φ : SrcFormula L (σ :: Δ)) :
    B.iNegTypesSimpler S (.ex σ φ) = starTuple (B.typeNegTypes σ ++ B.iNegTypesSimpler S φ) := by
  classical rw [iNegTypesSimpler_ex]; exact ite_eq_right_iff.mpr (fun h ↦ (hS h).elim)
end SimplerSimp

/-- The $\mathcal{I}$-interpretation using the simpler existential quantifier clause for `S`. -/
@[expose] def iInterpSimpler (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    (S : FiniteType L.Ground → Prop) :
    {Δ : List (FiniteType L.Ground)} → (φ : SrcFormula L Δ) → SrcEnv M Δ →
    TupleVal G (B.iPosTypesSimpler S φ) → TupleVal G (B.iNegTypesSimpler S φ) → Prop
  | _, .bot, _, _, _ => False
  | _, .eq t u, env, _, _ => t.eval M env = u.eval M env
  | _, .rel r args, env, p, q => B.relInterp (.inl r) (args.eval M env) p q
  | _, .and φ ψ, env, p, q =>
      iInterpSimpler B S φ env p.splitLeft q.splitLeft ∧
        iInterpSimpler B S ψ env p.splitRight q.splitRight
  | _, .imp φ ψ, env, fg, ad =>
      (∀ pb, pb.mem (fg.splitRight.applyTuple ad) → iInterpSimpler B S φ env ad.splitLeft pb) →
        iInterpSimpler B S ψ env (fg.splitLeft.applyTuple ad.splitLeft) ad.splitRight
  | _, .all σ φ, env, fg, ud =>
      ∀ x : M.carrier σ, (∀ pv, pv.mem (fg.splitRight.applyTuple ud) →
        B.typeRel σ x ud.splitLeft pv) →
        iInterpSimpler B S φ (x, env) (fg.splitLeft.applyTuple ud.splitLeft) ud.splitRight
  | _, .ex σ φ, env, ua, q =>
      @dite _ (S σ) (Classical.propDecidable (S σ))
        (fun h ↦ let q' := cast (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_pos S h φ)) q
          ∃ x : M.carrier σ, B.typeRel σ x ua.splitLeft q'.splitLeft ∧
            iInterpSimpler B S φ (x, env) ua.splitRight q'.splitRight)
        (fun h ↦ let VB := cast (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_neg S h φ)) q
          ∃ x : M.carrier σ, ∀ d : TupleVal G (B.typeNegTypes σ ++ B.iNegTypesSimpler S φ),
            d.mem VB → B.typeRel σ x ua.splitLeft d.splitLeft ∧
              iInterpSimpler B S φ (x, env) ua.splitRight d.splitRight)

section SimplerInterpSimp
variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (S : FiniteType L.Ground → Prop)
variable {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
@[simp] lemma iInterpSimpler_bot (env : SrcEnv M Δ) (p q : TupleVal G []) :
    B.iInterpSimpler S (.bot : SrcFormula L Δ) env p q = False := rfl

@[simp] lemma iInterpSimpler_eq (t u : SrcTerm L Δ σ) (env : SrcEnv M Δ) (p q : TupleVal G []) :
    B.iInterpSimpler S (.eq t u) env p q = (t.eval M env = u.eval M env) := rfl

@[simp] lemma iInterpSimpler_rel (r : L.Rel) (a : SrcTermTuple L Δ (L.relArity r))
    (env : SrcEnv M Δ) (p : TupleVal G (B.posTypes (.inl r)))
    (q : TupleVal G (B.negTypes (.inl r))) :
    B.iInterpSimpler S (.rel r a) env p q = B.relInterp (.inl r) (a.eval M env) p q := rfl

@[simp] lemma iInterpSimpler_and (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.iPosTypesSimpler S φ ++ B.iPosTypesSimpler S ψ))
    (q : TupleVal G (B.iNegTypesSimpler S φ ++ B.iNegTypesSimpler S ψ)) :
    B.iInterpSimpler S (φ.and ψ) env p q =
      (B.iInterpSimpler S φ env p.splitLeft q.splitLeft ∧
        B.iInterpSimpler S ψ env p.splitRight q.splitRight) := rfl

@[simp] lemma iInterpSimpler_imp (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.iPosTypesSimpler S (φ.imp ψ)))
    (ad : TupleVal G (B.iNegTypesSimpler S (φ.imp ψ))) :
    B.iInterpSimpler S (φ.imp ψ) env fg ad =
      ((∀ pb, pb.mem (fg.splitRight.applyTuple ad) → B.iInterpSimpler S φ env ad.splitLeft pb) →
        B.iInterpSimpler S ψ env (fg.splitLeft.applyTuple ad.splitLeft) ad.splitRight) := rfl

@[simp] lemma iInterpSimpler_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ))
    (env : SrcEnv M Δ) (fg : TupleVal G (B.iPosTypesSimpler S (.all σ φ)))
    (ud : TupleVal G (B.iNegTypesSimpler S (.all σ φ))) :
    B.iInterpSimpler S (.all σ φ) env fg ud =
      (∀ x : M.carrier σ, (∀ pv, pv.mem (fg.splitRight.applyTuple ud) →
        B.typeRel σ x ud.splitLeft pv) →
        B.iInterpSimpler S φ (x, env) (fg.splitLeft.applyTuple ud.splitLeft) ud.splitRight) := rfl

lemma iInterpSimpler_ex_pos (hS : S σ) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (ua : TupleVal G (B.iPosTypesSimpler S (.ex σ φ)))
    (q : TupleVal G (B.iNegTypesSimpler S (.ex σ φ))) :
    B.iInterpSimpler S (.ex σ φ) env ua q ↔
      ∃ x : M.carrier σ, B.typeRel σ x ua.splitLeft
          (cast (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_pos S hS φ)) q).splitLeft ∧
        B.iInterpSimpler S φ (x, env) ua.splitRight
          (cast (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_pos S hS φ)) q).splitRight := by
  change (@dite _ (S σ) (Classical.propDecidable (S σ)) _ _) ↔ _
  rw [dite_eq_left_of_eq_true (eq_true hS)]

lemma iInterpSimpler_ex_neg (hS : ¬ S σ) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (ua : TupleVal G (B.iPosTypesSimpler S (.ex σ φ)))
    (q : TupleVal G (B.iNegTypesSimpler S (.ex σ φ))) :
    B.iInterpSimpler S (.ex σ φ) env ua q ↔
      ∃ x : M.carrier σ, ∀ d : TupleVal G (B.typeNegTypes σ ++ B.iNegTypesSimpler S φ),
        d.mem (cast (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_neg S hS φ)) q) →
          B.typeRel σ x ua.splitLeft d.splitLeft ∧
            B.iInterpSimpler S φ (x, env) ua.splitRight d.splitRight := by
  change (@dite _ (S σ) (Classical.propDecidable (S σ)) _ _) ↔ _
  rw [dite_eq_right_of_eq_false (eq_false hS)]
end SimplerInterpSimp

/-- Positive witnessing star-type tuple for a context under the simpler existential clause. -/
@[expose] noncomputable def iCtxPosTypesSimpler
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (S : FiniteType L.Ground → Prop)
    {Δ : List (FiniteType L.Ground)} : List (SrcFormula L Δ) → List (StarType W)
  | [] => []
  | φ :: Γ => B.iPosTypesSimpler S φ ++ B.iCtxPosTypesSimpler S Γ

/-- Negative witnessing star-type tuple for a context under the simpler existential clause. -/
@[expose] noncomputable def iCtxNegTypesSimpler
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (S : FiniteType L.Ground → Prop)
    {Δ : List (FiniteType L.Ground)} : List (SrcFormula L Δ) → List (StarType W)
  | [] => []
  | φ :: Γ => B.iNegTypesSimpler S φ ++ B.iCtxNegTypesSimpler S Γ

/-- Context witnessing relation under the simpler existential clause. -/
@[expose] def iCtxInterpSimpler (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    (S : FiniteType L.Ground → Prop) {Δ : List (FiniteType L.Ground)} :
    (Γ : List (SrcFormula L Δ)) → SrcEnv M Δ → TupleVal G (B.iCtxPosTypesSimpler S Γ) →
    TupleVal G (starTuple (B.iCtxNegTypesSimpler S Γ)) → Prop
  | [], _, _, _ => True
  | φ :: Γ, env, p, SΓ =>
      let Ssp := cast (congrArg (TupleVal G)
        (starTuple_append (B.iNegTypesSimpler S φ) (B.iCtxNegTypesSimpler S Γ))) SΓ
      (∀ q, q.mem Ssp.splitLeft → B.iInterpSimpler S φ env p.splitLeft q) ∧
        B.iCtxInterpSimpler S Γ env p.splitRight Ssp.splitRight

variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)

private theorem iTypesSimpler_rename (S : FiniteType L.Ground → Prop)
    {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.iPosTypesSimpler S (φ.rename ρ) = B.iPosTypesSimpler S φ ∧
      B.iNegTypesSimpler S (φ.rename ρ) = B.iNegTypesSimpler S φ := by
  induction φ generalizing Δ with
  | bot | eq _ _ | rel _ _ => exact ⟨rfl, rfl⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨p₁, n₁⟩ := ih₁ ρ; obtain ⟨p₂, n₂⟩ := ih₂ ρ; exact ⟨by simp [p₁, p₂], by simp [n₁, n₂]⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨p₁, n₁⟩ := ih₁ ρ; obtain ⟨p₂, n₂⟩ := ih₂ ρ
    exact ⟨by simp [p₁, p₂, n₁, n₂], by simp [p₁, n₂]⟩
  | all σ _ ih => obtain ⟨p, n⟩ := ih (SrcRen.lift (σ := σ) ρ); exact ⟨by simp [p, n], by simp [n]⟩
  | ex σ _ ih =>
    obtain ⟨p, n⟩ := ih (SrcRen.lift (σ := σ) ρ)
    exact ⟨by simp [p], by simp only [SrcFormula.rename_ex, B.iNegTypesSimpler_ex, n]⟩

@[simp] theorem iPosTypesSimpler_rename (S : FiniteType L.Ground → Prop)
    {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.iPosTypesSimpler S (φ.rename ρ) = B.iPosTypesSimpler S φ := (B.iTypesSimpler_rename S ρ φ).1

@[simp] theorem iNegTypesSimpler_rename (S : FiniteType L.Ground → Prop)
    {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.iNegTypesSimpler S (φ.rename ρ) = B.iNegTypesSimpler S φ := (B.iTypesSimpler_rename S ρ φ).2

@[simp] theorem iPosTypesSimpler_weaken (S : FiniteType L.Ground → Prop)
    {Γ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (φ : SrcFormula L Γ) :
    B.iPosTypesSimpler S (φ.weaken (σ := σ)) = B.iPosTypesSimpler S φ :=
  B.iPosTypesSimpler_rename S SrcRen.shift φ

@[simp] theorem iNegTypesSimpler_weaken (S : FiniteType L.Ground → Prop)
    {Γ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (φ : SrcFormula L Γ) :
    B.iNegTypesSimpler S (φ.weaken (σ := σ)) = B.iNegTypesSimpler S φ :=
  B.iNegTypesSimpler_rename S SrcRen.shift φ

private lemma applyTuple_heq_local {α₁ α₂ β₁ β₂ : List (StarType W)} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : TupleVal G (funTuple α₁ β₁)} {f₂ : TupleVal G (funTuple α₂ β₂)} (hf : HEq f₁ f₂)
    {x₁ : TupleVal G α₁} {x₂ : TupleVal G α₂} (hx : HEq x₁ x₂) :
    HEq (f₁.applyTuple x₁) (f₂.applyTuple x₂) := by subst hα; subst hβ; cases hf; cases hx; rfl

private lemma compRen_lift_eq {Γ Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (ρ : SrcRen Γ Δ) (x : M.carrier σ) (env : SrcEnv M Δ) :
    SrcEnv.compRen M (SrcRen.lift (σ := σ) ρ) (x, env) = (x, SrcEnv.compRen M ρ env) := by
  refine Prod.ext rfl ?_; induction Γ with
  | nil => rfl | cons _ _ ih => exact Prod.ext rfl (ih (fun v ↦ ρ (.there v)))

private theorem iInterpSimpler_rename_heq (S : FiniteType L.Ground → Prop)
    {Γ Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Γ) (ρ : SrcRen Γ Δ) (env : SrcEnv M Δ)
    (p₁ : TupleVal G (B.iPosTypesSimpler S (φ.rename ρ)))
    (p₂ : TupleVal G (B.iPosTypesSimpler S φ)) (hp : HEq p₁ p₂)
    (q₁ : TupleVal G (B.iNegTypesSimpler S (φ.rename ρ)))
    (q₂ : TupleVal G (B.iNegTypesSimpler S φ)) (hq : HEq q₁ q₂) :
    B.iInterpSimpler S (φ.rename ρ) env p₁ q₁ ↔
      B.iInterpSimpler S φ (SrcEnv.compRen M ρ env) p₂ q₂ := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq t u =>
    exact (B.iInterpSimpler_eq S _ _ env p₁ q₁).to_iff.trans ((by
      rw [SrcTerm.eval_rename, SrcTerm.eval_rename] :
      (t.rename ρ).eval M env = (u.rename ρ).eval M env ↔ _).trans
      (B.iInterpSimpler_eq S t u _ p₂ q₂).symm.to_iff)
  | rel r args =>
    cases hp; cases hq
    exact (B.iInterpSimpler_rel S r _ env p₁ q₁).to_iff.trans
      ((congrArg (fun v ↦ B.relInterp (.inl r) v p₁ q₁)
        (SrcTermTuple.eval_rename M ρ args env)).to_iff.trans
        (B.iInterpSimpler_rel S r args _ p₁ q₁).symm.to_iff)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr
      (ih₁ ρ env _ _ (splitLeft_heq_of_heq (B.iPosTypesSimpler_rename S ρ φ)
        (B.iPosTypesSimpler_rename S ρ ψ) hp) _ _ (splitLeft_heq_of_heq
        (B.iNegTypesSimpler_rename S ρ φ) (B.iNegTypesSimpler_rename S ρ ψ) hq))
      (ih₂ ρ env _ _ (splitRight_heq_of_heq (B.iPosTypesSimpler_rename S ρ φ)
        (B.iPosTypesSimpler_rename S ρ ψ) hp) _ _ (splitRight_heq_of_heq
        (B.iNegTypesSimpler_rename S ρ φ) (B.iNegTypesSimpler_rename S ρ ψ) hq))
  | imp φ ψ ih₁ ih₂ =>
    have hp₁ := B.iPosTypesSimpler_rename S ρ φ; have hp₂ := B.iPosTypesSimpler_rename S ρ ψ
    have hn₁ := B.iNegTypesSimpler_rename S ρ φ; have hn₂ := B.iNegTypesSimpler_rename S ρ ψ
    have h₁₂ := congrArg₂ (· ++ ·) hp₁ hn₂
    have hf := splitLeft_heq_of_heq (congrArg₂ funTuple hp₁ hp₂)
      (congrArg₂ funTuple h₁₂ (congrArg starTuple hn₁)) hp
    have hg := splitRight_heq_of_heq (congrArg₂ funTuple hp₁ hp₂)
      (congrArg₂ funTuple h₁₂ (congrArg starTuple hn₁)) hp
    have ha := splitLeft_heq_of_heq hp₁ hn₂ hq
    have hgad := applyTuple_heq_local h₁₂ (congrArg starTuple hn₁) hg hq
    refine imp_congr ⟨fun h pb hpb ↦ ?_, fun h pb' hpb' ↦ ?_⟩
      (ih₂ ρ env _ _ (applyTuple_heq_local hp₁ hp₂ hf ha) _ _ (splitRight_heq_of_heq hp₁ hn₂ hq))
    · have hc := cast_heq (congrArg (TupleVal G) hn₁.symm) pb
      exact (ih₁ ρ env _ _ ha _ _ hc).mp (h _ ((mem_heq_of_heq hn₁ hc hgad).mpr hpb))
    · have hc := (cast_heq (congrArg (TupleVal G) hn₁) pb').symm
      exact (ih₁ ρ env _ _ ha _ _ hc).mpr (h _ ((mem_heq_of_heq hn₁ hc hgad).mp hpb'))
  | all σ φ ih =>
    have hpφ := B.iPosTypesSimpler_rename S (SrcRen.lift (σ := σ) ρ) φ
    have hnφ := B.iNegTypesSimpler_rename S (SrcRen.lift (σ := σ) ρ) φ
    have hf := splitLeft_heq_of_heq (congrArg (funTuple _) hpφ)
      (congrArg (fun l ↦ funTuple (B.typePosTypes σ ++ l) _) hnφ) hp
    have hg := splitRight_heq_of_heq (congrArg (funTuple _) hpφ)
      (congrArg (fun l ↦ funTuple (B.typePosTypes σ ++ l) _) hnφ) hp
    have hu := eq_of_heq (splitLeft_heq_of_heq rfl hnφ hq)
    have hgs := eq_of_heq (applyTuple_heq_local (congrArg (B.typePosTypes σ ++ ·) hnφ) rfl hg hq)
    refine forall_congr' fun x ↦ imp_congr (by rw [hu, hgs]) ?_
    simpa only [compRen_lift_eq] using ih (SrcRen.lift (σ := σ) ρ) (x, env) _ _
      (applyTuple_heq_local rfl hpφ hf (heq_of_eq hu)) _ _ (splitRight_heq_of_heq rfl hnφ hq)
  | ex σ φ ih =>
    have hpφ := B.iPosTypesSimpler_rename S (SrcRen.lift (σ := σ) ρ) φ
    have hnφ := B.iNegTypesSimpler_rename S (SrcRen.lift (σ := σ) ρ) φ
    have hu := eq_of_heq (splitLeft_heq_of_heq rfl hpφ hp)
    have ha := splitRight_heq_of_heq rfl hpφ hp
    by_cases hS : S σ
    · refine (B.iInterpSimpler_ex_pos S hS (φ.rename (SrcRen.lift ρ)) env p₁ q₁).trans
        ((exists_congr fun x ↦ ?_).trans (B.iInterpSimpler_ex_pos S hS φ _ p₂ q₂).symm)
      have hq' := (cast_heq (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_pos S hS _)) q₁).trans
        (hq.trans (cast_heq (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_pos S hS φ)) q₂).symm)
      refine and_congr (by rw [hu, eq_of_heq (splitLeft_heq_of_heq rfl hnφ hq')]) ?_
      simpa only [compRen_lift_eq] using ih (SrcRen.lift (σ := σ) ρ) (x, env) _ _ ha _ _
        (splitRight_heq_of_heq rfl hnφ hq')
    · refine (B.iInterpSimpler_ex_neg S hS (φ.rename (SrcRen.lift ρ)) env p₁ q₁).trans
        ((exists_congr fun x ↦ ?_).trans (B.iInterpSimpler_ex_neg S hS φ _ p₂ q₂).symm)
      have hVB := (cast_heq (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_neg S hS _)) q₁).trans
        (hq.trans (cast_heq (congrArg (TupleVal G) (B.iNegTypesSimpler_ex_neg S hS φ)) q₂).symm)
      have hn' := congrArg (B.typeNegTypes σ ++ ·) hnφ
      refine ⟨fun h d hd ↦ ?_, fun h d' hd' ↦ ?_⟩
      · have hd_h := cast_heq (congrArg (TupleVal G) hn'.symm) d
        obtain ⟨hr, hφ⟩ := h _ ((mem_heq_of_heq hn' hd_h hVB).mpr hd)
        have hst := ih (SrcRen.lift (σ := σ) ρ) (x, env) _ _ ha _ _
          (splitRight_heq_of_heq rfl hnφ hd_h)
        rw [compRen_lift_eq] at hst
        exact ⟨by rw [← hu, ← eq_of_heq (splitLeft_heq_of_heq rfl hnφ hd_h)]; exact hr,
          hst.mp hφ⟩
      · have hd_h := (cast_heq (congrArg (TupleVal G) hn') d').symm
        obtain ⟨hr, hφ⟩ := h _ ((mem_heq_of_heq hn' hd_h hVB).mp hd')
        have hst := ih (SrcRen.lift (σ := σ) ρ) (x, env) _ _ ha _ _
          (splitRight_heq_of_heq rfl hnφ hd_h)
        rw [compRen_lift_eq] at hst
        exact ⟨by rw [hu, eq_of_heq (splitLeft_heq_of_heq rfl hnφ hd_h)]; exact hr, hst.mpr hφ⟩

/-- Weakening invariance of `iInterpSimpler`. -/
theorem iInterpSimpler_weaken (S : FiniteType L.Ground → Prop)
    {Γ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (φ : SrcFormula L Γ)
    (x : M.carrier σ) (env : SrcEnv M Γ)
    (p : TupleVal G (B.iPosTypesSimpler S (φ.weaken (σ := σ))))
    (q : TupleVal G (B.iNegTypesSimpler S (φ.weaken (σ := σ)))) :
    B.iInterpSimpler S (φ.weaken (σ := σ)) (x, env) p q ↔
      B.iInterpSimpler S φ env
        (cast (congrArg (TupleVal G) (B.iPosTypesSimpler_weaken S φ)) p)
        (cast (congrArg (TupleVal G) (B.iNegTypesSimpler_weaken S φ)) q) := by
  have h := B.iInterpSimpler_rename_heq S φ SrcRen.shift (x, env)
    p (cast (congrArg (TupleVal G) (B.iPosTypesSimpler_weaken S φ)) p) (cast_heq _ p).symm
    q (cast (congrArg (TupleVal G) (B.iNegTypesSimpler_weaken S φ)) q) (cast_heq _ q).symm
  rwa [SrcEnv.compRen_shift] at h

/-- Semantic condition justifying the simpler existential clause for all types satisfying `S`. -/
@[expose] def SimplerExistsCond (S : FiniteType L.Ground → Prop) : Prop :=
  ∀ (σ : FiniteType L.Ground), S σ → ∀ {Δ : List (FiniteType L.Ground)}
    (A : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (c : TupleVal G (B.typePosTypes σ)) (a : TupleVal G (B.iPosTypesSimpler S A))
    (R : TupleVal G (starTuple (B.typeNegTypes σ)))
    (Q : TupleVal G (starTuple (B.iNegTypesSimpler S A))),
    (∀ e, e.mem R → ∀ b, b.mem Q →
      ∃ z : M.carrier σ, B.typeRel σ z c e ∧ B.iInterpSimpler S A (z, env) a b) →
    ∃ z : M.carrier σ, (∀ e, e.mem R → B.typeRel σ z c e) ∧
      (∀ b, b.mem Q → B.iInterpSimpler S A (z, env) a b)

/-- Formula $\mathcal{I}$-interpretability under the simpler existential clause. -/
@[expose] def IsIInterpretableSimpler (S : FiniteType L.Ground → Prop) {C : StarType W → Type c}
    (I : StarTargetInterp G C) (D : WitDomain I) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) : Prop :=
  ∃ (q : ClosedStarTermTuple C
      (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypesSimpler S φ) (starTuple (B.typeCtxNegTypes Δ))))
    (t : ClosedStarTermTuple C (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypesSimpler S φ))),
    ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ))
      (b : TupleVal G (B.iNegTypesSimpler S φ)), D.tupleMem c → D.tupleMem b →
      B.typeCtxInterp Δ env c ((q.eval I).applyTuple (c.append b)) →
      B.iInterpSimpler S φ env ((t.eval I).applyTuple c) b

/-- Soundness of a base interpretation for axioms `Ax` under the simpler existential clause. -/
@[expose] def IsISoundBaseInterpSimpler (S : FiniteType L.Ground → Prop) {C : StarType W → Type c}
    (I : StarTargetInterp G C) (D : WitDomain I)
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) : Prop :=
  B.IsTypeInformativeBaseInterp I D ∧
    ∀ {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ}, Ax φ →
      B.IsIInterpretableSimpler S I D φ

/-- Sequent witnessing under the simpler existential clause. -/
@[expose] def IsISequentWitnessedSimpler (S : FiniteType L.Ground → Prop) {C : StarType W → Type c}
    (I : StarTargetInterp G C) (D : WitDomain I) {Δ : List (FiniteType L.Ground)}
    (Γ : List (SrcFormula L Δ)) (A : SrcFormula L Δ) : Prop :=
  ∃ (q : ClosedStarTermTuple C
        (funTuple (B.iCtxPosTypesSimpler S Γ ++ B.typeCtxPosTypes Δ ++ B.iNegTypesSimpler S A)
          (starTuple (B.typeCtxNegTypes Δ))))
    (s : ClosedStarTermTuple C
        (funTuple (B.iCtxPosTypesSimpler S Γ ++ B.typeCtxPosTypes Δ ++ B.iNegTypesSimpler S A)
          (starTuple (B.iCtxNegTypesSimpler S Γ))))
    (t : ClosedStarTermTuple C
        (funTuple (B.iCtxPosTypesSimpler S Γ ++ B.typeCtxPosTypes Δ) (B.iPosTypesSimpler S A))),
    ∀ (env : SrcEnv M Δ) (a : TupleVal G (B.iCtxPosTypesSimpler S Γ))
      (c : TupleVal G (B.typeCtxPosTypes Δ)) (d : TupleVal G (B.iNegTypesSimpler S A)),
      D.tupleMem a → D.tupleMem c → D.tupleMem d →
      B.typeCtxInterp Δ env c ((q.eval I).applyTuple ((a.append c).append d)) →
      B.iCtxInterpSimpler S Γ env a ((s.eval I).applyTuple ((a.append c).append d)) →
      B.iInterpSimpler S A env ((t.eval I).applyTuple (a.append c)) d

/-! #### Bidirectional Dialectica bridge and Main Soundness for the simpler existential clause -/

section SimplerBridgeSec
open StarTermTuple (varsRevSplitLeft varsRevSplitRight varsRevPrefix varsRevSplit3₁
  varsRevSplit3₂ varsRevSplit3₃ lamsTuple ofClosed eval_append eval_applyTermTuple eval_ofClosed
  eval_splitLeft eval_splitRight eval_varsRevSplitLeft eval_varsRevSplitRight eval_varsRevPrefix
  eval_lamsTuple eval_biUnionTermTuple eval_weakenRev eval_singletonTermTuple eval_varsRevSplit3₁
  eval_varsRevSplit3₂ eval_varsRevSplit3₃)
open TupleVal (splitLeft_append splitRight_append append_splitLeft_splitRight mem_singletonTuple
  exists_mem mem_biUnionTuple_of_mem)
open ClosedStarTermTuple (idTuple compTuple singletonFunTuple eval_idTuple eval_compTuple
  eval_singletonFunTuple)
variable {C : StarType W → Type c}

private abbrev CST (C : StarType W → Type c) (α β : List (StarType W)) :=
  ClosedStarTermTuple C (funTuple α β)

private abbrev TV (G : W → Type b) (α : List (StarType W)) := TupleVal G α

private lemma mem_split_of_starTuple_append {αs βs : List (StarType W)}
    (ab : TV G (αs ++ βs)) (ST : TV G (starTuple (αs ++ βs))) :
    ab.mem ST ↔ ab.splitLeft.mem (tCast G (starTuple_append αs βs) ST).splitLeft ∧
      ab.splitRight.mem (tCast G (starTuple_append αs βs) ST).splitRight := by
  have h1 := TupleVal.mem_append (G := G) ab.splitLeft ab.splitRight
    (tCast G (starTuple_append αs βs) ST).splitLeft
    (tCast G (starTuple_append αs βs) ST).splitRight
  rw [append_splitLeft_splitRight, append_splitLeft_splitRight] at h1
  rw [cast_eq_tCast (starTuple_append αs βs).symm, tCast_tCast, tCast_rfl] at h1; exact h1

private lemma applyTuple_castFun_mem {I : StarTargetInterp G C} {α α' β β' : List (StarType W)}
    (hα : α = α') (hβ : β = β') (f : CST C α (starTuple β)) (x : TV G α') (y : TV G β')
    (hy : (tCast G hβ.symm y).mem ((f.eval I).applyTuple (tCast G hα.symm x))) :
    y.mem (((castFun hα (congrArg starTuple hβ) f).eval I).applyTuple x) := by
  subst hα; subst hβ; exact hy

private lemma mem_biUnion_lams {I : StarTargetInterp G C} {α β γ : List (StarType W)}
    {S : StarTermTuple C α (starTuple β)} {body : StarTermTuple C (β.reverseAux α) (starTuple γ)}
    {env : TV G α} {b : TV G β} {c : TV G γ}
    (hb : b.mem (S.eval I env)) (hc : c.mem (body.eval I (TupleVal.appendRev b env))) :
    c.mem ((S.biUnionTermTuple (lamsTuple (σs := β) body)).eval I env) := by
  rw [eval_biUnionTermTuple]; exact mem_biUnionTuple_of_mem hb (by rw [eval_lamsTuple]; exact hc)

private def pairMapTuple {α₁ α₂ β₁ β₂ : List (StarType W)}
    (f₁ : CST C α₁ β₁) (f₂ : CST C α₂ β₂) : CST C (α₁ ++ α₂) (β₁ ++ β₂) :=
  closedLams (((ofClosed f₁).applyTermTuple (varsRevSplitLeft α₁ α₂ [])).append
    ((ofClosed f₂).applyTermTuple (varsRevSplitRight α₁ α₂ [])))

private lemma eval_pairMapTuple (I : StarTargetInterp G C) {α₁ α₂ β₁ β₂ : List (StarType W)}
    (f₁ : CST C α₁ β₁) (f₂ : CST C α₂ β₂) (x : TV G (α₁ ++ α₂)) :
    ((pairMapTuple f₁ f₂).eval I).applyTuple x =
      ((f₁.eval I).applyTuple x.splitLeft).append ((f₂.eval I).applyTuple x.splitRight) := by
  conv_lhs => rw [(append_splitLeft_splitRight x).symm]
  simp only [pairMapTuple, applyTuple_eval_closedLams, eval_append, eval_applyTermTuple,
    eval_ofClosed, eval_varsRevSplitLeft, eval_varsRevSplitRight]

private def pairNegTuple {α₁ α₂ γ₁ γ₂ δ₁ δ₂ : List (StarType W)}
    (g₁ : CST C (α₁ ++ γ₁) (starTuple δ₁)) (g₂ : CST C (α₂ ++ γ₂) (starTuple δ₂)) :
    CST C ((α₁ ++ α₂) ++ (γ₁ ++ γ₂)) (starTuple (δ₁ ++ δ₂)) :=
  let a := varsRevSplitLeft (C := C) (α₁ ++ α₂) (γ₁ ++ γ₂) []
  let c := varsRevSplitRight (C := C) (α₁ ++ α₂) (γ₁ ++ γ₂) []
  closedLams (castTuple (starTuple_append δ₁ δ₂).symm
    (((ofClosed g₁).applyTermTuple (a.splitLeft.append c.splitLeft)).append
      ((ofClosed g₂).applyTermTuple (a.splitRight.append c.splitRight))))

private def impPosTuple {P₁ P₂ N₁ N₂ Q₁ Q₂ N₁' N₂' : List (StarType W)}
    (bp : CST C Q₁ P₁) (fp : CST C P₂ Q₂) (fn : CST C (P₂ ++ N₂') (starTuple N₂))
    (bn : CST C (Q₁ ++ N₁) (starTuple N₁')) :
    CST C (funTuple P₁ P₂ ++ funTuple (P₁ ++ N₂) (starTuple N₁))
      (funTuple Q₁ Q₂ ++ funTuple (Q₁ ++ N₂') (starTuple N₁')) :=
  let Γ := (funTuple P₁ P₂ ++ funTuple (P₁ ++ N₂) (starTuple N₁)).reverseAux []
  let f := varsRevSplitLeft (C := C) (funTuple P₁ P₂) (funTuple (P₁ ++ N₂) (starTuple N₁)) []
  let g := varsRevSplitRight (C := C) (funTuple P₁ P₂) (funTuple (P₁ ++ N₂) (starTuple N₁)) []
  let Γ₁ := (Q₁ ++ N₂').reverseAux Γ
  let q₁ := varsRevSplitLeft (C := C) Q₁ N₂' Γ; let p₁ := (ofClosed bp).applyTermTuple q₁
  let S₂ := (ofClosed fn).applyTermTuple
    (((f.weakenRev (Q₁ ++ N₂')).applyTermTuple p₁).append (varsRevSplitRight Q₁ N₂' Γ))
  let S₁ := ((g.weakenRev (Q₁ ++ N₂')).weakenRev N₂).applyTermTuple
    ((p₁.weakenRev N₂).append (varsRevPrefix N₂ Γ₁))
  closedLams ((lamsTuple (σs := Q₁) ((ofClosed fp).applyTermTuple ((f.weakenRev Q₁).applyTermTuple
    ((ofClosed bp).applyTermTuple (varsRevPrefix Q₁ Γ))))).append (lamsTuple (σs := Q₁ ++ N₂')
    (S₂.biUnionTermTuple (lamsTuple (σs := N₂) (S₁.biUnionTermTuple (lamsTuple (σs := N₁)
      ((ofClosed bn).applyTermTuple (((q₁.weakenRev N₂).weakenRev N₁).append
        (varsRevPrefix N₁ (N₂.reverseAux Γ₁))))))))))

private def impNegTuple {P₁ P₂ N₁ N₂ Q₁ N₂' : List (StarType W)}
    (bp : CST C Q₁ P₁) (fn : CST C (P₂ ++ N₂') (starTuple N₂)) :
    CST C ((funTuple P₁ P₂ ++ funTuple (P₁ ++ N₂) (starTuple N₁)) ++ (Q₁ ++ N₂'))
      (starTuple (P₁ ++ N₂)) :=
  let fg := varsRevSplitLeft (C := C)
    (funTuple P₁ P₂ ++ funTuple (P₁ ++ N₂) (starTuple N₁)) (Q₁ ++ N₂') []
  let qn := varsRevSplitRight (C := C)
    (funTuple P₁ P₂ ++ funTuple (P₁ ++ N₂) (starTuple N₁)) (Q₁ ++ N₂') []
  let p₁ := (ofClosed bp).applyTermTuple qn.splitLeft
  closedLams (castTuple (starTuple_append P₁ N₂).symm (p₁.singletonTermTuple.append
    ((ofClosed fn).applyTermTuple ((fg.splitLeft.applyTermTuple p₁).append qn.splitRight))))

private def exNegLiftTuple {T₁ T₂ P N N' : List (StarType W)} (fn : CST C (P ++ N') (starTuple N)) :
    CST C ((T₁ ++ P) ++ starTuple (T₂ ++ N')) (starTuple (T₂ ++ N)) :=
  let Γ := ((T₁ ++ P) ++ starTuple (T₂ ++ N')).reverseAux []
  let ua := varsRevSplitLeft (C := C) (T₁ ++ P) (starTuple (T₂ ++ N')) []
  let VB := castTuple (starTuple_append T₂ N')
    (varsRevSplitRight (C := C) (T₁ ++ P) (starTuple (T₂ ++ N')) [])
  closedLams (castTuple (starTuple_append T₂ N).symm (VB.splitLeft.append
    (VB.splitRight.biUnionTermTuple (lamsTuple (σs := N') ((ofClosed fn).applyTermTuple
      ((ua.splitRight.weakenRev N').append (varsRevPrefix N' Γ)))))))

private lemma eval_exNegLiftTuple (I : StarTargetInterp G C) {T₁ T₂ P N N' : List (StarType W)}
    (fn : CST C (P ++ N') (starTuple N)) (ua : TV G (T₁ ++ P))
    (VB : TV G (starTuple (T₂ ++ N'))) :
    (tCast G (starTuple_append T₂ N)
      (((exNegLiftTuple (T₁ := T₁) (T₂ := T₂) fn).eval I).applyTuple (ua.append VB))).splitLeft =
        (tCast G (starTuple_append T₂ N') VB).splitLeft ∧
      ∀ {b : TV G N'} {n : TV G N}, b.mem (tCast G (starTuple_append T₂ N') VB).splitRight →
        n.mem ((fn.eval I).applyTuple (ua.splitRight.append b)) →
        n.mem (tCast G (starTuple_append T₂ N) (((exNegLiftTuple (T₁ := T₁) (T₂ := T₂) fn).eval
          I).applyTuple (ua.append VB))).splitRight := by
  refine ⟨by simp only [exNegLiftTuple, applyTuple_eval_closedLams, eval_castTuple, tCast_tCast,
    tCast_rfl, eval_append, splitLeft_append, eval_splitLeft, eval_varsRevSplitRight],
      fun hb hn ↦ ?_⟩
  simp only [exNegLiftTuple, applyTuple_eval_closedLams, eval_castTuple, tCast_tCast, tCast_rfl,
    eval_append, splitRight_append]
  exact mem_biUnion_lams (by simpa only [eval_splitRight, eval_castTuple, eval_varsRevSplitRight]
    using hb) (by simpa only [eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev,
      eval_splitRight, eval_varsRevSplitLeft, eval_varsRevPrefix] using hn)

private def singNegTuple (P N : List (StarType W)) : CST C (P ++ N) (starTuple N) :=
  closedLams (varsRevSplitRight (C := C) P N []).singletonTermTuple

private lemma eval_singNegTuple (I : StarTargetInterp G C) (P N : List (StarType W))
    (p : TV G P) (n : TV G N) : ((singNegTuple P N).eval I).applyTuple (p.append n) =
      n.singletonTuple := by
  simp only [singNegTuple, applyTuple_eval_closedLams, eval_singletonTermTuple,
    eval_varsRevSplitRight]

private lemma and_step_sound {I : StarTargetInterp G C} {D : WitDomain I}
    {P₁ P₂ N₁ N₂ Q₁ Q₂ N₁' N₂' : List (StarType W)}
    {R₁ : TV G P₁ → TV G N₁ → Prop} {R₂ : TV G P₂ → TV G N₂ → Prop}
    {R₁' : TV G Q₁ → TV G N₁' → Prop} {R₂' : TV G Q₂ → TV G N₂' → Prop}
    (f₁ : CST C P₁ Q₁) (f₂ : CST C P₂ Q₂)
    (g₁ : CST C (P₁ ++ N₁') (starTuple N₁)) (g₂ : CST C (P₂ ++ N₂') (starTuple N₂))
    (h₁ : ∀ a b, D.tupleMem a → D.tupleMem b →
      (∀ n, n.mem ((g₁.eval I).applyTuple (a.append b)) → R₁ a n) →
        R₁' ((f₁.eval I).applyTuple a) b)
    (h₂ : ∀ a b, D.tupleMem a → D.tupleMem b →
      (∀ n, n.mem ((g₂.eval I).applyTuple (a.append b)) → R₂ a n) →
        R₂' ((f₂.eval I).applyTuple a) b)
    (a : TV G (P₁ ++ P₂)) (b : TV G (N₁' ++ N₂')) (ha : D.tupleMem a) (hb : D.tupleMem b)
    (h : ∀ n : TV G (N₁ ++ N₂), n.mem (((pairNegTuple g₁ g₂).eval I).applyTuple (a.append b)) →
      R₁ a.splitLeft n.splitLeft ∧ R₂ a.splitRight n.splitRight) :
    R₁' (((pairMapTuple f₁ f₂).eval I).applyTuple a).splitLeft b.splitLeft ∧
      R₂' (((pairMapTuple f₁ f₂).eval I).applyTuple a).splitRight b.splitRight := by
  rw [eval_pairMapTuple, splitLeft_append, splitRight_append]
  have hp : ((pairNegTuple g₁ g₂).eval I).applyTuple (a.append b) =
      tCast G (starTuple_append N₁ N₂).symm (((g₁.eval I).applyTuple
        (a.splitLeft.append b.splitLeft)).append ((g₂.eval I).applyTuple
        (a.splitRight.append b.splitRight))) := by
    simp only [pairNegTuple, applyTuple_eval_closedLams, eval_castTuple, eval_append,
      eval_applyTermTuple, eval_ofClosed, eval_splitLeft, eval_splitRight, eval_varsRevSplitLeft,
      eval_varsRevSplitRight]
  rw [hp] at h
  obtain ⟨n₁₀, hn₁₀⟩ := exists_mem ((g₁.eval I).applyTuple (a.splitLeft.append b.splitLeft))
  obtain ⟨n₂₀, hn₂₀⟩ := exists_mem ((g₂.eval I).applyTuple (a.splitRight.append b.splitRight))
  refine ⟨h₁ _ _ (D.tupleMem_splitLeft ha) (D.tupleMem_splitLeft hb) (fun n₁ hn₁ ↦
      splitLeft_append n₁ n₂₀ ▸
        (h (n₁.append n₂₀) ((TupleVal.mem_append _ _ _ _).mpr ⟨hn₁, hn₂₀⟩)).1),
    h₂ _ _ (D.tupleMem_splitRight ha) (D.tupleMem_splitRight hb) (fun n₂ hn₂ ↦
      splitRight_append n₁₀ n₂ ▸
        (h (n₁₀.append n₂) ((TupleVal.mem_append _ _ _ _).mpr ⟨hn₁₀, hn₂⟩)).2)⟩

private lemma imp_step_sound {I : StarTargetInterp G C} {D : WitDomain I}
    {P₁ P₂ N₁ N₂ Q₁ Q₂ N₁' N₂' : List (StarType W)}
    {R₁ : TV G P₁ → TV G N₁ → Prop} {R₂ : TV G P₂ → TV G N₂ → Prop}
    {R₁' : TV G Q₁ → TV G N₁' → Prop} {R₂' : TV G Q₂ → TV G N₂' → Prop}
    (bp : CST C Q₁ P₁) (fp : CST C P₂ Q₂)
    (fn : CST C (P₂ ++ N₂') (starTuple N₂)) (bn : CST C (Q₁ ++ N₁) (starTuple N₁'))
    (h₁ : ∀ a n, D.tupleMem a → D.tupleMem n →
      (∀ n', n'.mem ((bn.eval I).applyTuple (a.append n)) → R₁' a n') →
        R₁ ((bp.eval I).applyTuple a) n)
    (h₂ : ∀ a n', D.tupleMem a → D.tupleMem n' →
      (∀ n, n.mem ((fn.eval I).applyTuple (a.append n')) → R₂ a n) →
        R₂' ((fp.eval I).applyTuple a) n')
    (fg : TV G (funTuple P₁ P₂ ++ funTuple (P₁ ++ N₂) (starTuple N₁)))
    (ad : TV G (Q₁ ++ N₂')) (hfg : D.tupleMem fg) (had : D.tupleMem ad)
    (h : ∀ x : TV G (P₁ ++ N₂),
      x.mem (((impNegTuple (N₁ := N₁) bp fn).eval I).applyTuple (fg.append ad)) →
      (∀ n, n.mem (fg.splitRight.applyTuple x) → R₁ x.splitLeft n) →
      R₂ (fg.splitLeft.applyTuple x.splitLeft) x.splitRight) :
    (∀ n', n'.mem ((((impPosTuple bp fp fn bn).eval I).applyTuple fg).splitRight.applyTuple ad) →
      R₁' ad.splitLeft n') →
    R₂' ((((impPosTuple bp fp fn bn).eval I).applyTuple fg).splitLeft.applyTuple ad.splitLeft)
      ad.splitRight := by
  have hL : (((impPosTuple bp fp fn bn).eval I).applyTuple fg).splitLeft.applyTuple ad.splitLeft =
      (fp.eval I).applyTuple (fg.splitLeft.applyTuple ((bp.eval I).applyTuple ad.splitLeft)) := by
    conv_lhs => rw [(append_splitLeft_splitRight fg).symm]
    simp only [impPosTuple, applyTuple_eval_closedLams, eval_append, splitLeft_append,
      eval_lamsTuple, eval_applyTermTuple, eval_ofClosed, eval_weakenRev, eval_varsRevSplitLeft,
      eval_varsRevPrefix]
  rw [hL]; intro hAnt
  have hbp := tupleMem_applyTuple_closed D bp (D.tupleMem_splitLeft had)
  have hf := tupleMem_applyTuple_val D (D.tupleMem_splitLeft hfg) hbp
  refine h₂ _ _ hf (D.tupleMem_splitRight had) (fun d hd ↦ ?_)
  have hd_m := D.tupleMem_of_mem (tupleMem_applyTuple_closed D fn
    ((D.tupleMem_append _ _).mpr ⟨hf, D.tupleMem_splitRight had⟩)) hd
  have hneg : (((bp.eval I).applyTuple ad.splitLeft).append d).mem
      (((impNegTuple (N₁ := N₁) bp fn).eval I).applyTuple (fg.append ad)) := by
    simp only [impNegTuple, applyTuple_eval_closedLams, eval_castTuple, eval_append,
      eval_singletonTermTuple, eval_applyTermTuple, eval_ofClosed, eval_splitLeft, eval_splitRight,
      eval_varsRevSplitLeft, eval_varsRevSplitRight]
    exact (TupleVal.mem_append _ _ _ _).mpr ⟨(mem_singletonTuple _ _).mpr rfl, hd⟩
  have hst := h _ hneg; rw [splitLeft_append, splitRight_append] at hst
  refine hst (fun b hb ↦ h₁ _ _ (D.tupleMem_splitLeft had) (D.tupleMem_of_mem
    (tupleMem_applyTuple_val D (D.tupleMem_splitRight hfg)
      ((D.tupleMem_append _ _).mpr ⟨hbp, hd_m⟩))
    hb) (fun b' hb' ↦ hAnt b' ?_))
  conv_rhs =>
    rw [(append_splitLeft_splitRight fg).symm, (append_splitLeft_splitRight ad).symm]
  simp only [impPosTuple, applyTuple_eval_closedLams, eval_append, splitRight_append,
    eval_lamsTuple]
  refine mem_biUnion_lams (by simpa only [eval_applyTermTuple, eval_ofClosed, eval_append,
    eval_weakenRev, eval_varsRevSplitLeft, eval_varsRevSplitRight] using hd) (mem_biUnion_lams
    (by simpa only [eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev,
      eval_varsRevSplitLeft, eval_varsRevSplitRight, eval_varsRevPrefix] using hb)
    (by simpa only [eval_lamsTuple, eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev,
      eval_varsRevSplitLeft, eval_varsRevPrefix] using hb'))

private lemma ex_neg_step_sound {I : StarTargetInterp G C} {D : WitDomain I} {X : Type z}
    {T₁ T₂ P N Q N' : List (StarType W)} {TR : X → TV G T₁ → TV G T₂ → Prop}
    {R : X → TV G P → TV G N → Prop} {R' : X → TV G Q → TV G N' → Prop}
    (fp : CST C P Q) (fn : CST C (P ++ N') (starTuple N))
    (hφ : ∀ x a b, D.tupleMem a → D.tupleMem b →
      (∀ n, n.mem ((fn.eval I).applyTuple (a.append b)) → R x a n) →
        R' x ((fp.eval I).applyTuple a) b)
    (ua : TV G (T₁ ++ P)) (VB : TV G (starTuple (T₂ ++ N')))
    (hua : D.tupleMem ua) (hVB : D.tupleMem VB)
    (hx : ∃ x : X, ∀ d : TV G (T₂ ++ N),
      d.mem (((exNegLiftTuple (T₁ := T₁) (T₂ := T₂) fn).eval I).applyTuple (ua.append VB)) →
      TR x ua.splitLeft d.splitLeft ∧ R x ua.splitRight d.splitRight) :
    ∃ x : X, ∀ q : TV G (T₂ ++ N'), q.mem VB →
      TR x ua.splitLeft q.splitLeft ∧ R' x ((fp.eval I).applyTuple ua.splitRight) q.splitRight := by
  rcases hx with ⟨x, hx⟩; obtain ⟨hL, hR⟩ := eval_exNegLiftTuple I (T₁ := T₁) (T₂ := T₂) fn ua VB
  refine ⟨x, fun q hq ↦ ?_⟩; obtain ⟨he, hb⟩ := (mem_split_of_starTuple_append q VB).mp hq
  refine ⟨?_, hφ x ua.splitRight q.splitRight (D.tupleMem_splitRight hua) (D.tupleMem_of_mem
    (D.tupleMem_splitRight (tupleMem_cast (D := D) (starTuple_append T₂ N') hVB)) hb)
      (fun n hn ↦ ?_)⟩
  · obtain ⟨n₀, hn₀⟩ := exists_mem (tCast G (starTuple_append T₂ N)
      (((exNegLiftTuple (T₁ := T₁) (T₂ := T₂) fn).eval I).applyTuple (ua.append VB))).splitRight
    exact splitLeft_append q.splitLeft n₀ ▸ (hx (q.splitLeft.append n₀)
      ((mem_split_of_starTuple_append _ _).mpr
        (by rw [splitLeft_append, splitRight_append]; exact ⟨hL.symm ▸ he, hn₀⟩))).1
  · exact splitRight_append q.splitLeft n ▸ (hx (q.splitLeft.append n)
      ((mem_split_of_starTuple_append _ _).mpr
        (by rw [splitLeft_append, splitRight_append]; exact ⟨hL.symm ▸ he, hR hb hn⟩))).2

private structure SimplerBridge
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (S : FiniteType L.Ground → Prop)
    (I : StarTargetInterp G C) (D : WitDomain I) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) where
  fwdPos : CST C (B.iPosTypesSimpler S φ) (B.iPosTypes φ)
  fwdNeg : CST C (B.iPosTypesSimpler S φ ++ B.iNegTypes φ) (starTuple (B.iNegTypesSimpler S φ))
  bwdPos : CST C (B.iPosTypes φ) (B.iPosTypesSimpler S φ)
  bwdNeg : CST C (B.iPosTypes φ ++ B.iNegTypesSimpler S φ) (starTuple (B.iNegTypes φ))
  fwd_sound : ∀ env a b, D.tupleMem a → D.tupleMem b →
    (∀ b_s, b_s.mem ((fwdNeg.eval I).applyTuple (a.append b)) → B.iInterpSimpler S φ env a b_s) →
    B.iInterp φ env ((fwdPos.eval I).applyTuple a) b
  bwd_sound : ∀ env a b_s, D.tupleMem a → D.tupleMem b_s →
    (∀ b, b.mem ((bwdNeg.eval I).applyTuple (a.append b_s)) → B.iInterp φ env a b) →
    B.iInterpSimpler S φ env ((bwdPos.eval I).applyTuple a) b_s

private noncomputable def simplerBridge_atomic {S : FiniteType L.Ground → Prop}
    {I : StarTargetInterp G C} {D : WitDomain I} {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) (hP : B.iPosTypesSimpler S φ = B.iPosTypes φ)
    (hN : B.iNegTypesSimpler S φ = B.iNegTypes φ)
    (hI : ∀ env p q, B.iInterpSimpler S φ env p q ↔ B.iInterp φ env (tCast G hP p) (tCast G hN q)) :
    SimplerBridge B S I D φ where
  fwdPos := castFun rfl hP (idTuple _)
  fwdNeg := castFun (congrArg (B.iPosTypesSimpler S φ ++ ·) hN) rfl (singNegTuple _ _)
  bwdPos := castFun hP rfl (idTuple _)
  bwdNeg := castFun (congrArg (· ++ B.iNegTypesSimpler S φ) hP) (congrArg starTuple hN)
    (singNegTuple _ _)
  fwd_sound env a b _ _ h := by
    have h1 := (hI env a (tCast G hN.symm b)).mp (h _ (applyTuple_castFun_mem _ rfl _ _ _ (by
      rw [tCast_append_right hN, eval_singNegTuple, tCast_rfl]
      exact (mem_singletonTuple _ _).mpr rfl)))
    rw [tCast_tCast, tCast_rfl] at h1; rw [applyTuple_eval_castFun, eval_idTuple]; exact h1
  bwd_sound env a b_s _ _ h := by
    rw [applyTuple_eval_castFun, eval_idTuple, tCast_rfl]
    refine (hI env (tCast G hP.symm a) b_s).mpr ?_; rw [tCast_tCast, tCast_rfl]
    exact h _ (applyTuple_castFun_mem _ hN _ _ _ (by
      rw [tCast_append_left hP, eval_singNegTuple, tCast_tCast, tCast_rfl]
      exact (mem_singletonTuple _ _).mpr rfl))

private lemma eval_pairIdMap (I : StarTargetInterp G C) {T P Q : List (StarType W)}
    (f : CST C P Q) (ua : TV G (T ++ P)) :
    ((pairMapTuple (idTuple T) f).eval I).applyTuple ua =
      ua.splitLeft.append ((f.eval I).applyTuple ua.splitRight) := by
  rw [eval_pairMapTuple, eval_idTuple]

private def exPosBwdNegTuple {T₁ T₂ P N N' : List (StarType W)}
    (bn : CST C (P ++ N') (starTuple N)) :
    CST C ((T₁ ++ P) ++ (T₂ ++ N')) (starTuple (starTuple (T₂ ++ N))) :=
  let ua := varsRevSplitLeft (C := C) (T₁ ++ P) (T₂ ++ N') []
  let eb := varsRevSplitRight (C := C) (T₁ ++ P) (T₂ ++ N') []
  closedLams (castTuple (starTuple_append T₂ N).symm
    (eb.splitLeft.singletonTermTuple.append
      ((ofClosed bn).applyTermTuple (ua.splitRight.append eb.splitRight)))).singletonTermTuple

private noncomputable def simplerBridge_ex_pos {S : FiniteType L.Ground → Prop}
    {I : StarTargetInterp G C} {D : WitDomain I} {Δ : List (FiniteType L.Ground)}
    {σ : FiniteType L.Ground} (hS : S σ) (hCond : B.SimplerExistsCond S)
    {φ : SrcFormula L (σ :: Δ)} (bφ : SimplerBridge B S I D φ) :
    SimplerBridge B S I D (.ex σ φ) where
  fwdPos := pairMapTuple (idTuple (B.typePosTypes σ)) bφ.fwdPos
  fwdNeg := castFun rfl (congrArg starTuple (B.iNegTypesSimpler_ex_pos S hS φ).symm)
    (exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ) bφ.fwdNeg)
  bwdPos := pairMapTuple (idTuple (B.typePosTypes σ)) bφ.bwdPos
  bwdNeg := castFun (congrArg (B.iPosTypes (.ex σ φ) ++ ·) (B.iNegTypesSimpler_ex_pos S hS φ).symm)
    rfl (exPosBwdNegTuple bφ.bwdNeg)
  fwd_sound env ua VB hua hVB h := by
    let ua' : TV G (B.typePosTypes σ ++ B.iPosTypesSimpler S φ) := ua
    let VB' : TV G (starTuple (B.typeNegTypes σ ++ B.iNegTypes φ)) := VB
    refine (congrArg (fun p ↦ B.iInterp (.ex σ φ) env p VB) (eval_pairIdMap I bφ.fwdPos ua')).mpr
      ((B.iInterp_ex σ φ env _ VB).mpr ?_)
    let lifted := ((exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ)
      bφ.fwdNeg).eval I).applyTuple (ua'.append VB')
    let lSp := tCast G (starTuple_append (B.typeNegTypes σ) (B.iNegTypesSimpler S φ)) lifted
    obtain ⟨hL, hR⟩ := eval_exNegLiftTuple I (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ)
      bφ.fwdNeg ua' VB'
    obtain ⟨z, hzR, hzQ⟩ := hCond σ hS φ env ua'.splitLeft ua'.splitRight lSp.splitLeft
      lSp.splitRight fun e he b_s hb_s ↦ by
        let q_s := tCast G (B.iNegTypesSimpler_ex_pos S hS φ).symm (e.append b_s)
        have hmem := applyTuple_castFun_mem (I := I) rfl (B.iNegTypesSimpler_ex_pos S hS φ).symm
          (exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ) bφ.fwdNeg)
          (ua'.append VB') q_s (by
            rw [tCast_rfl]; dsimp only [q_s]; rw [tCast_tCast, tCast_rfl]
            exact (mem_split_of_starTuple_append (e.append b_s) lifted).mpr
              (by rw [splitLeft_append, splitRight_append]; exact ⟨he, hb_s⟩))
        rcases (B.iInterpSimpler_ex_pos S hS φ env ua q_s).mp (h q_s hmem) with ⟨z, hz, hφ⟩
        have hq : cast (congrArg (TV G) (B.iNegTypesSimpler_ex_pos S hS φ)) q_s = e.append b_s := by
          rw [cast_eq_tCast (B.iNegTypesSimpler_ex_pos S hS φ)]
          dsimp only [q_s]; rw [tCast_tCast, tCast_rfl]
        exact ⟨z, splitLeft_append e b_s ▸ hq ▸ hz, splitRight_append e b_s ▸ hq ▸ hφ⟩
    refine ⟨z, fun q hq ↦ ?_⟩; obtain ⟨he, hb⟩ := (mem_split_of_starTuple_append q VB').mp hq
    exact ⟨(splitLeft_append ua'.splitLeft _).symm ▸ hzR q.splitLeft (hL.symm ▸ he),
      (splitRight_append ua'.splitLeft _).symm ▸ bφ.fwd_sound (z, env) ua'.splitRight q.splitRight
        (D.tupleMem_splitRight hua) (D.tupleMem_of_mem (D.tupleMem_splitRight
          (tupleMem_cast (D := D) (starTuple_append (B.typeNegTypes σ) (B.iNegTypes φ)) hVB)) hb)
        (fun b_s hb_s ↦ hzQ b_s (hR hb hb_s))⟩
  bwd_sound env ua q_s hua hq_s h := by
    let ua' : TV G (B.typePosTypes σ ++ B.iPosTypes φ) := ua
    refine (congrArg (fun p ↦ B.iInterpSimpler S (.ex σ φ) env p q_s)
      (eval_pairIdMap I bφ.bwdPos ua')).mpr ((B.iInterpSimpler_ex_pos S hS φ env _ q_s).mpr ?_)
    rw [splitLeft_append, splitRight_append]
    let eb := cast (congrArg (TV G) (B.iNegTypesSimpler_ex_pos S hS φ)) q_s
    let VB₀ : TV G (starTuple (B.typeNegTypes σ ++ B.iNegTypes φ)) :=
      tCast G (starTuple_append (B.typeNegTypes σ) (B.iNegTypes φ)).symm
        (eb.splitLeft.singletonTuple.append
          ((bφ.bwdNeg.eval I).applyTuple (ua'.splitRight.append eb.splitRight)))
    have hmem := applyTuple_castFun_mem (I := I)
      (congrArg (B.typePosTypes σ ++ B.iPosTypes φ ++ ·) (B.iNegTypesSimpler_ex_pos S hS φ).symm)
      rfl (exPosBwdNegTuple bφ.bwdNeg) (ua'.append q_s) VB₀ (by
        rw [tCast_rfl, tCast_append_right (B.iNegTypesSimpler_ex_pos S hS φ).symm]
        simp only [exPosBwdNegTuple, applyTuple_eval_closedLams, eval_singletonTermTuple,
          eval_castTuple, eval_append, eval_applyTermTuple, eval_ofClosed, eval_splitLeft,
          eval_splitRight, eval_varsRevSplitLeft, eval_varsRevSplitRight]
        exact (mem_singletonTuple _ _).mpr rfl)
    rcases (B.iInterp_ex σ φ env ua' VB₀ ▸ h VB₀ hmem) with ⟨x, hx⟩
    have heb := tupleMem_cast (D := D) (B.iNegTypesSimpler_ex_pos S hS φ) hq_s
    have hmemVB : ∀ b : TV G (B.iNegTypes φ),
        b.mem ((bφ.bwdNeg.eval I).applyTuple (ua'.splitRight.append eb.splitRight)) →
        (eb.splitLeft.append b).mem VB₀ := fun b hb ↦
      (TupleVal.mem_append _ _ _ _).mpr ⟨(mem_singletonTuple _ _).mpr rfl, hb⟩
    obtain ⟨b₀, hb₀⟩ := exists_mem
      ((bφ.bwdNeg.eval I).applyTuple (ua'.splitRight.append eb.splitRight))
    exact ⟨x, splitLeft_append eb.splitLeft b₀ ▸ (hx (eb.splitLeft.append b₀) (hmemVB b₀ hb₀)).1,
      bφ.bwd_sound (x, env) ua'.splitRight eb.splitRight (D.tupleMem_splitRight hua)
        (D.tupleMem_splitRight heb) (fun b hb ↦ splitRight_append eb.splitLeft b ▸
          (hx (eb.splitLeft.append b) (hmemVB b hb)).2)⟩

private lemma ex_neg_bridge_step {I : StarTargetInterp G C} {D : WitDomain I} {X : Type z}
    {T₁ T₂ P N Q N' : List (StarType W)} {TR : X → TV G T₁ → TV G T₂ → Prop}
    {R : X → TV G P → TV G N → Prop} {R' : X → TV G Q → TV G N' → Prop}
    (fp : CST C P Q) (fn : CST C (P ++ N') (starTuple N))
    (hφ : ∀ x a b, D.tupleMem a → D.tupleMem b →
      (∀ n, n.mem ((fn.eval I).applyTuple (a.append b)) → R x a n) →
        R' x ((fp.eval I).applyTuple a) b)
    (ua : TV G (T₁ ++ P)) (VB : TV G (starTuple (T₂ ++ N')))
    (hua : D.tupleMem ua) (hVB : D.tupleMem VB)
    (hx : ∀ q : TV G (starTuple (T₂ ++ N)),
      q.mem (((compTuple (singletonFunTuple _)
        (exNegLiftTuple (T₁ := T₁) (T₂ := T₂) fn)).eval I).applyTuple (ua.append VB)) →
      ∃ x : X, ∀ d : TV G (T₂ ++ N), d.mem q →
        TR x ua.splitLeft d.splitLeft ∧ R x ua.splitRight d.splitRight) :
    ∃ x : X, ∀ q : TV G (T₂ ++ N'), q.mem VB →
      TR x ua.splitLeft q.splitLeft ∧ R' x ((fp.eval I).applyTuple ua.splitRight) q.splitRight := by
  let q := ((exNegLiftTuple (T₁ := T₁) (T₂ := T₂) fn).eval I).applyTuple (ua.append VB)
  refine ex_neg_step_sound (D := D) fp fn hφ ua VB hua hVB (hx q ?_)
  rw [eval_compTuple, eval_singletonFunTuple]; exact (mem_singletonTuple _ _).mpr rfl

private noncomputable def simplerBridge_ex_neg {S : FiniteType L.Ground → Prop}
    {I : StarTargetInterp G C} {D : WitDomain I} {Δ : List (FiniteType L.Ground)}
    {σ : FiniteType L.Ground} (hS : ¬ S σ) {φ : SrcFormula L (σ :: Δ)}
    (bφ : SimplerBridge B S I D φ) : SimplerBridge B S I D (.ex σ φ) where
  fwdPos := pairMapTuple (idTuple (B.typePosTypes σ)) bφ.fwdPos
  fwdNeg := castFun rfl (congrArg starTuple (B.iNegTypesSimpler_ex_neg S hS φ).symm)
    (compTuple (singletonFunTuple _)
      (exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ) bφ.fwdNeg))
  bwdPos := pairMapTuple (idTuple (B.typePosTypes σ)) bφ.bwdPos
  bwdNeg := castFun (congrArg (B.iPosTypes (.ex σ φ) ++ ·) (B.iNegTypesSimpler_ex_neg S hS φ).symm)
    rfl (compTuple (singletonFunTuple _)
      (exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ) bφ.bwdNeg))
  fwd_sound env ua VB hua hVB h := by
    let ua' : TV G (B.typePosTypes σ ++ B.iPosTypesSimpler S φ) := ua
    let VB' : TV G (starTuple (B.typeNegTypes σ ++ B.iNegTypes φ)) := VB
    refine (congrArg (fun p ↦ B.iInterp (.ex σ φ) env p VB) (eval_pairIdMap I bφ.fwdPos ua')).mpr
      ((B.iInterp_ex σ φ env _ VB).mpr ?_)
    obtain ⟨z, hz⟩ := ex_neg_bridge_step (D := D) bφ.fwdPos bφ.fwdNeg
      (fun x ↦ bφ.fwd_sound (x, env)) ua' VB' hua hVB (fun q hq ↦ by
        let q_s := tCast G (B.iNegTypesSimpler_ex_neg S hS φ).symm q
        have hmem := applyTuple_castFun_mem (I := I) rfl (B.iNegTypesSimpler_ex_neg S hS φ).symm
          (compTuple (singletonFunTuple _)
            (exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ) bφ.fwdNeg))
          (ua'.append VB') q_s (by rw [tCast_rfl]; dsimp only [q_s]; rwa [tCast_tCast, tCast_rfl])
        have hex := (B.iInterpSimpler_ex_neg S hS φ env ua q_s).mp (h q_s hmem)
        rw [cast_eq_tCast (B.iNegTypesSimpler_ex_neg S hS φ)] at hex
        dsimp only [q_s] at hex; rwa [tCast_tCast, tCast_rfl] at hex)
    exact ⟨z, fun q hq ↦ ⟨(splitLeft_append ua'.splitLeft _).symm ▸ (hz q hq).1,
      (splitRight_append ua'.splitLeft _).symm ▸ (hz q hq).2⟩⟩
  bwd_sound env ua q_s hua hq_s h := by
    let ua' : TV G (B.typePosTypes σ ++ B.iPosTypes φ) := ua
    refine (congrArg (fun p ↦ B.iInterpSimpler S (.ex σ φ) env p q_s)
      (eval_pairIdMap I bφ.bwdPos ua')).mpr ((B.iInterpSimpler_ex_neg S hS φ env _ q_s).mpr ?_)
    let VB_s := cast (congrArg (TV G) (B.iNegTypesSimpler_ex_neg S hS φ)) q_s
    obtain ⟨z, hz⟩ := ex_neg_bridge_step (D := D) bφ.bwdPos bφ.bwdNeg
      (fun x ↦ bφ.bwd_sound (x, env)) ua' VB_s hua
      (tupleMem_cast (D := D) (B.iNegTypesSimpler_ex_neg S hS φ) hq_s) (fun lifted hl ↦ by
        have hl' := applyTuple_castFun_mem (I := I)
          (congrArg (B.typePosTypes σ ++ B.iPosTypes φ ++ ·)
            (B.iNegTypesSimpler_ex_neg S hS φ).symm) rfl
          (compTuple (singletonFunTuple _)
            (exNegLiftTuple (T₁ := B.typePosTypes σ) (T₂ := B.typeNegTypes σ) bφ.bwdNeg))
          (ua'.append q_s) lifted (by
            rw [tCast_rfl, tCast_append_right (B.iNegTypesSimpler_ex_neg S hS φ).symm]
            exact hl)
        exact B.iInterp_ex σ φ env ua' lifted ▸ h lifted hl')
    exact ⟨z, fun q hq ↦ by rw [splitLeft_append, splitRight_append]; exact hz q hq⟩

private noncomputable def simplerBridge (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {S : FiniteType L.Ground → Prop} (I : StarTargetInterp G C) (D : WitDomain I)
    (hCond : B.SimplerExistsCond S) :
    {Δ : List (FiniteType L.Ground)} → (φ : SrcFormula L Δ) → SimplerBridge B S I D φ
  | _, .bot => B.simplerBridge_atomic .bot rfl rfl (fun _ _ _ ↦ Iff.rfl)
  | _, .eq t u => B.simplerBridge_atomic (.eq t u) rfl rfl
      (fun env p q ↦ (B.iInterp_eq t u env p q).symm.to_iff)
  | _, .rel r args => B.simplerBridge_atomic (.rel r args) rfl rfl
      (fun env p q ↦ (B.iInterp_rel r args env p q).symm.to_iff)
  | _, .and φ ψ =>
      let bφ := simplerBridge B I D hCond φ; let bψ := simplerBridge B I D hCond ψ
      { fwdPos := pairMapTuple bφ.fwdPos bψ.fwdPos, fwdNeg := pairNegTuple bφ.fwdNeg bψ.fwdNeg
        bwdPos := pairMapTuple bφ.bwdPos bψ.bwdPos, bwdNeg := pairNegTuple bφ.bwdNeg bψ.bwdNeg
        fwd_sound := fun env ↦ and_step_sound _ _ _ _ (bφ.fwd_sound env) (bψ.fwd_sound env)
        bwd_sound := fun env ↦ and_step_sound _ _ _ _ (bφ.bwd_sound env) (bψ.bwd_sound env) }
  | _, .imp φ ψ =>
      let bφ := simplerBridge B I D hCond φ; let bψ := simplerBridge B I D hCond ψ
      { fwdPos := impPosTuple bφ.bwdPos bψ.fwdPos bψ.fwdNeg bφ.bwdNeg
        fwdNeg := impNegTuple bφ.bwdPos bψ.fwdNeg
        bwdPos := impPosTuple bφ.fwdPos bψ.bwdPos bψ.bwdNeg bφ.fwdNeg
        bwdNeg := impNegTuple bφ.fwdPos bψ.bwdNeg
        fwd_sound := fun env ↦ imp_step_sound _ _ _ _ (bφ.bwd_sound env) (bψ.fwd_sound env)
        bwd_sound := fun env ↦ imp_step_sound _ _ _ _ (bφ.fwd_sound env) (bψ.bwd_sound env) }
  | _, .all σ φ =>
      let bφ := simplerBridge B I D hCond φ
      let idT := idTuple (C := C) (B.typePosTypes σ)
      let sgT := singNegTuple (C := C) (B.typePosTypes σ) (B.typeNegTypes σ)
      have hid : ∀ x a n, D.tupleMem a → D.tupleMem n →
          (∀ n', n'.mem ((sgT.eval I).applyTuple (a.append n)) → B.typeRel σ x a n') →
          B.typeRel σ x ((idT.eval I).applyTuple a) n := fun _ _ n _ _ h ↦ by
        rw [eval_idTuple]
        exact h n (by rw [eval_singNegTuple]; exact (mem_singletonTuple _ _).mpr rfl)
      { fwdPos := impPosTuple idT bφ.fwdPos bφ.fwdNeg sgT, fwdNeg := impNegTuple idT bφ.fwdNeg
        bwdPos := impPosTuple idT bφ.bwdPos bφ.bwdNeg sgT, bwdNeg := impNegTuple idT bφ.bwdNeg
        fwd_sound := fun env fg ud hfg hud h x ↦ imp_step_sound _ _ _ _ (hid x)
          (bφ.fwd_sound (x, env)) fg ud hfg hud (fun u hu ↦ h u hu x)
        bwd_sound := fun env fg ud hfg hud h x ↦ imp_step_sound _ _ _ _ (hid x)
          (bφ.bwd_sound (x, env)) fg ud hfg hud (fun u hu ↦ h u hu x) }
  | _, .ex σ φ => @dite _ (S σ) (Classical.propDecidable (S σ))
      (fun hS ↦ B.simplerBridge_ex_pos hS hCond (simplerBridge B I D hCond φ))
      (fun hS ↦ B.simplerBridge_ex_neg hS (simplerBridge B I D hCond φ))

private lemma iCtxInterpSimpler_mono {S : FiniteType L.Ground → Prop}
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {env : SrcEnv M Δ}
    {a : TV G (B.iCtxPosTypesSimpler S Γ)} {T₁ T₂ : TV G (starTuple (B.iCtxNegTypesSimpler S Γ))}
    (hsub : ∀ q : TV G (B.iCtxNegTypesSimpler S Γ), q.mem T₁ → q.mem T₂)
    (h : B.iCtxInterpSimpler S Γ env a T₂) : B.iCtxInterpSimpler S Γ env a T₁ := by
  induction Γ with
  | nil => trivial
  | cons φ Γ ih =>
    let T₁' := cast (congrArg (TV G)
      (starTuple_append (B.iNegTypesSimpler S φ) (B.iCtxNegTypesSimpler S Γ))) T₁
    obtain ⟨q₁, hq₁⟩ := exists_mem T₁'.splitLeft
    obtain ⟨q₂, hq₂⟩ := exists_mem T₁'.splitRight
    refine ⟨fun q hq ↦ h.1 q ?_, ih (fun q hq ↦ ?_) h.2⟩
    · exact splitLeft_append q q₂ ▸ ((mem_split_of_starTuple_append (q.append q₂) T₂).mp
        (hsub _ ((mem_split_of_starTuple_append (q.append q₂) T₁).mpr
          (by rw [splitLeft_append, splitRight_append]; exact ⟨hq, hq₂⟩)))).1
    · exact splitRight_append q₁ q ▸ ((mem_split_of_starTuple_append (q₁.append q) T₂).mp
        (hsub _ ((mem_split_of_starTuple_append (q₁.append q) T₁).mpr
          (by rw [splitLeft_append, splitRight_append]; exact ⟨hq₁, hq⟩)))).2

private structure CtxSimplerFwd
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (S : FiniteType L.Ground → Prop)
    (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (Γ : List (SrcFormula L Δ)) where
  pos : CST C (B.iCtxPosTypesSimpler S Γ) (B.iCtxPosTypes Γ)
  neg : CST C (B.iCtxPosTypesSimpler S Γ ++ starTuple (B.iCtxNegTypes Γ))
    (starTuple (B.iCtxNegTypesSimpler S Γ))
  sound : ∀ env a SΓ, D.tupleMem a → D.tupleMem SΓ →
    B.iCtxInterpSimpler S Γ env a ((neg.eval I).applyTuple (a.append SΓ)) →
    B.iCtxInterp Γ env ((pos.eval I).applyTuple a) SΓ

private def ctxConsNegTuple {P₁ P₂ N₁ N₂ N₁' N₂' : List (StarType W)}
    (fn₁ : CST C (P₁ ++ N₁') (starTuple N₁))
    (fn₂ : CST C (P₂ ++ starTuple N₂') (starTuple N₂)) :
    CST C ((P₁ ++ P₂) ++ starTuple (N₁' ++ N₂')) (starTuple (N₁ ++ N₂)) :=
  let Γ := ((P₁ ++ P₂) ++ starTuple (N₁' ++ N₂')).reverseAux []
  let a := varsRevSplitLeft (C := C) (P₁ ++ P₂) (starTuple (N₁' ++ N₂')) []
  let ST := castTuple (starTuple_append N₁' N₂')
    (varsRevSplitRight (C := C) (P₁ ++ P₂) (starTuple (N₁' ++ N₂')) [])
  closedLams (castTuple (starTuple_append N₁ N₂).symm ((ST.splitLeft.biUnionTermTuple
    (lamsTuple (σs := N₁') ((ofClosed fn₁).applyTermTuple
      ((a.splitLeft.weakenRev N₁').append (varsRevPrefix N₁' Γ))))).append
    ((ofClosed fn₂).applyTermTuple (a.splitRight.append ST.splitRight))))

private lemma eval_ctxConsNegTuple (I : StarTargetInterp G C)
    {P₁ P₂ N₁ N₂ N₁' N₂' : List (StarType W)} (fn₁ : CST C (P₁ ++ N₁') (starTuple N₁))
    (fn₂ : CST C (P₂ ++ starTuple N₂') (starTuple N₂)) (a : TV G (P₁ ++ P₂))
    (ST : TV G (starTuple (N₁' ++ N₂'))) :
    (tCast G (starTuple_append N₁ N₂)
      (((ctxConsNegTuple fn₁ fn₂).eval I).applyTuple (a.append ST))).splitRight =
        (fn₂.eval I).applyTuple
          (a.splitRight.append (tCast G (starTuple_append N₁' N₂') ST).splitRight) ∧
      ∀ (b : TV G N₁') (n : TV G N₁), b.mem (tCast G (starTuple_append N₁' N₂') ST).splitLeft →
        n.mem ((fn₁.eval I).applyTuple (a.splitLeft.append b)) →
        n.mem (tCast G (starTuple_append N₁ N₂)
          (((ctxConsNegTuple fn₁ fn₂).eval I).applyTuple (a.append ST))).splitLeft := by
  refine ⟨by simp only [ctxConsNegTuple, applyTuple_eval_closedLams, eval_castTuple, tCast_tCast,
    tCast_rfl, eval_append, splitRight_append, eval_applyTermTuple, eval_ofClosed, eval_splitRight,
    eval_varsRevSplitLeft, eval_varsRevSplitRight], fun b n hb hn ↦ ?_⟩
  simp only [ctxConsNegTuple, applyTuple_eval_closedLams, eval_castTuple, tCast_tCast, tCast_rfl,
    eval_append, splitLeft_append]
  exact mem_biUnion_lams (by simpa only [eval_splitLeft, eval_castTuple, eval_varsRevSplitRight]
    using hb) (by simpa only [eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev,
      eval_splitLeft, eval_varsRevSplitLeft, eval_varsRevPrefix] using hn)

private noncomputable def ctxSimplerFwd (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {S : FiniteType L.Ground → Prop} (I : StarTargetInterp G C) (D : WitDomain I)
    (hCond : B.SimplerExistsCond S) {Δ : List (FiniteType L.Ground)} :
    (Γ : List (SrcFormula L Δ)) → CtxSimplerFwd B S I D Γ
  | [] => { pos := idTuple [], neg := StarTermTuple.defaultTermTuple _,
            sound := fun _ _ _ _ _ _ ↦ trivial }
  | φ :: Γ =>
    let bφ := simplerBridge B I D hCond φ; let cΓ := ctxSimplerFwd B I D hCond Γ
    { pos := pairMapTuple bφ.fwdPos cΓ.pos, neg := ctxConsNegTuple bφ.fwdNeg cΓ.neg
      sound := fun env a SΓ ha hSΓ h ↦ by
        refine (congrArg (fun p ↦ B.iCtxInterp (φ :: Γ) env p SΓ)
          (eval_pairMapTuple I bφ.fwdPos cΓ.pos a)).mpr
          ((B.uCtxInterp_cons φ.relativize (Γ.map SrcFormula.relativize) env _ SΓ).mpr ?_)
        have hS_sp := tupleMem_cast (D := D) (starTuple_append (B.iNegTypes φ) (B.iCtxNegTypes Γ))
          hSΓ
        obtain ⟨hR, hL⟩ := eval_ctxConsNegTuple I bφ.fwdNeg cΓ.neg a SΓ
        refine ⟨fun b hb ↦ (congrArg (fun p ↦ B.uInterp φ.relativize env p b)
            (splitLeft_append _ _)).mpr (bφ.fwd_sound env a.splitLeft b (D.tupleMem_splitLeft ha)
              (D.tupleMem_of_mem (D.tupleMem_splitLeft hS_sp) hb)
              (fun b_s hb_s ↦ h.1 b_s (hL b b_s hb hb_s))),
          (congrArg (fun p ↦ B.uCtxInterp (Γ.map SrcFormula.relativize) env p _)
            (splitRight_append _ _)).mpr (cΓ.sound env a.splitRight _ (D.tupleMem_splitRight ha)
              (D.tupleMem_splitRight hS_sp) (hR ▸ h.2))⟩ }

/-- Under `B.SimplerExistsCond S`, `IsIInterpretableSimpler` implies `IsIInterpretable`. -/
theorem isIInterpretable_of_isIInterpretableSimpler {S : FiniteType L.Ground → Prop}
    {I : StarTargetInterp G C} {D : WitDomain I} (hCond : B.SimplerExistsCond S)
    {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ}
    (h : B.IsIInterpretableSimpler S I D φ) : B.IsIInterpretable I D φ := by
  rcases h with ⟨q_s, t_s, h_s⟩; let br := simplerBridge B I D hCond φ
  let Γ := (B.typeCtxPosTypes Δ ++ B.iNegTypes φ).reverseAux []
  let cV := varsRevSplitLeft (C := C) (B.typeCtxPosTypes Δ) (B.iNegTypes φ) []
  let S_bs := (ofClosed br.fwdNeg).applyTermTuple (((ofClosed t_s).applyTermTuple cV).append
    (varsRevSplitRight (C := C) (B.typeCtxPosTypes Δ) (B.iNegTypes φ) []))
  rw [B.isIInterpretable_iff]
  refine ⟨closedLams (S_bs.biUnionTermTuple (lamsTuple (σs := B.iNegTypesSimpler S φ)
    ((ofClosed q_s).applyTermTuple ((cV.weakenRev (B.iNegTypesSimpler S φ)).append
      (varsRevPrefix (B.iNegTypesSimpler S φ) Γ))))), compTuple br.fwdPos t_s,
    fun env c b hc hb hctx ↦ ?_⟩
  rw [eval_compTuple]; have ht := tupleMem_applyTuple_closed D t_s hc
  refine br.fwd_sound env ((t_s.eval I).applyTuple c) b ht hb (fun b_s hb_s ↦ h_s env c b_s hc
    (D.tupleMem_of_mem (tupleMem_applyTuple_closed D br.fwdNeg ((D.tupleMem_append _ _).mpr
      ⟨ht, hb⟩)) hb_s) (B.uCtxInterp_mono (fun e he ↦ ?_) hctx))
  rw [applyTuple_eval_closedLams]
  exact mem_biUnion_lams (by simpa only [S_bs, cV, eval_applyTermTuple, eval_ofClosed, eval_append,
    eval_varsRevSplitLeft, eval_varsRevSplitRight] using hb_s) (by simpa only [cV,
      eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev, eval_varsRevSplitLeft,
      eval_varsRevPrefix] using he)

/-- Under `B.SimplerExistsCond S`, `IsISequentWitnessed` implies `IsISequentWitnessedSimpler`. -/
theorem isISequentWitnessedSimpler_of_isISequentWitnessed {S : FiniteType L.Ground → Prop}
    {I : StarTargetInterp G C} {D : WitDomain I} (hCond : B.SimplerExistsCond S)
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {A : SrcFormula L Δ}
    (h : B.IsISequentWitnessed I D Γ A) : B.IsISequentWitnessedSimpler S I D Γ A := by
  rcases h with ⟨q, s, t, hqst⟩
  let cΓ := ctxSimplerFwd B I D hCond Γ; let brA := simplerBridge B I D hCond A
  let PΓs := B.iCtxPosTypesSimpler S Γ; let PΔ := B.typeCtxPosTypes Δ
  let NAs := B.iNegTypesSimpler S A; let Γ₃ := (PΓs ++ PΔ ++ NAs).reverseAux []
  let aV := varsRevSplit3₁ (C := C) PΓs PΔ NAs []; let cV := varsRevSplit3₂ (C := C) PΓs PΔ NAs []
  let aStd := (ofClosed cΓ.pos).applyTermTuple aV
  let S_d := (ofClosed brA.bwdNeg).applyTermTuple (((ofClosed t).applyTermTuple
    (aStd.append cV)).append (varsRevSplit3₃ (C := C) PΓs PΔ NAs []))
  let arg3 := ((aStd.weakenRev (B.iNegTypes A)).append (cV.weakenRev (B.iNegTypes A))).append
    (varsRevPrefix (C := C) (B.iNegTypes A) Γ₃)
  let t_s := closedLams ((ofClosed brA.bwdPos).applyTermTuple ((ofClosed t).applyTermTuple
    (((ofClosed cΓ.pos).applyTermTuple (varsRevSplitLeft PΓs PΔ [])).append
      (varsRevSplitRight PΓs PΔ []))))
  refine ⟨closedLams (S_d.biUnionTermTuple (lamsTuple (σs := B.iNegTypes A)
      ((ofClosed q).applyTermTuple arg3))),
    closedLams (S_d.biUnionTermTuple (lamsTuple (σs := B.iNegTypes A)
      ((ofClosed cΓ.neg).applyTermTuple ((aV.weakenRev (B.iNegTypes A)).append
        ((ofClosed s).applyTermTuple arg3))))),
    t_s, fun env a c d_s ha hc hd_s hqs hss ↦ ?_⟩
  have haStd := tupleMem_applyTuple_closed D cΓ.pos ha
  have htVal := tupleMem_applyTuple_closed D t ((D.tupleMem_append _ _).mpr ⟨haStd, hc⟩)
  rw [show (t_s.eval I).applyTuple (a.append c) = (brA.bwdPos.eval I).applyTuple
      ((t.eval I).applyTuple (((cΓ.pos.eval I).applyTuple a).append c)) by
    simp only [t_s, applyTuple_eval_closedLams, eval_applyTermTuple, eval_ofClosed, eval_append,
      PΓs, PΔ, eval_varsRevSplitLeft, eval_varsRevSplitRight]]
  refine brA.bwd_sound env _ d_s htVal hd_s (fun d hd ↦ ?_)
  have hd_m := D.tupleMem_of_mem
    (tupleMem_applyTuple_closed D brA.bwdNeg ((D.tupleMem_append _ _).mpr ⟨htVal, hd_s⟩)) hd
  have hS_d :
      d.mem (S_d.eval I (((a.append c).append d_s).appendRev (nilTuple G))) := by
    simpa only [S_d, aStd, aV, cV, PΓs, PΔ, NAs, eval_applyTermTuple, eval_ofClosed, eval_append,
      eval_varsRevSplit3₁, eval_varsRevSplit3₂, eval_varsRevSplit3₃] using hd
  refine hqst env _ c d haStd hc hd_m (B.uCtxInterp_mono (fun e he ↦ ?_) hqs)
    (cΓ.sound env a _ ha (tupleMem_applyTuple_closed D s
      ((D.tupleMem_append _ _).mpr ⟨(D.tupleMem_append _ _).mpr ⟨haStd, hc⟩, hd_m⟩))
      (B.iCtxInterpSimpler_mono (fun b hb ↦ ?_) hss))
  · rw [applyTuple_eval_closedLams]
    exact mem_biUnion_lams hS_d (by simpa only [arg3, aStd, aV, cV, PΓs, PΔ, NAs,
      eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev, eval_varsRevSplit3₁,
      eval_varsRevSplit3₂, eval_varsRevPrefix] using he)
  · rw [applyTuple_eval_closedLams]
    exact mem_biUnion_lams hS_d (by simpa only [arg3, aStd, aV, cV, PΓs, PΔ, NAs,
      eval_applyTermTuple, eval_ofClosed, eval_append, eval_weakenRev, eval_varsRevSplit3₁,
      eval_varsRevSplit3₂, eval_varsRevPrefix] using hb)
end SimplerBridgeSec

/-- **Main Soundness Theorem with the simpler existential clause**. -/
theorem main_soundness_simpler {S : FiniteType L.Ground → Prop} {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hCond : B.SimplerExistsCond S) (hB : B.IsISoundBaseInterpSimpler S I D Ax)
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {A : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ A) : B.IsISequentWitnessedSimpler S I D Γ A :=
  B.isISequentWitnessedSimpler_of_isISequentWitnessed hCond (B.main_soundness
    ⟨hB.1, fun hA ↦ B.isIInterpretable_of_isIInterpretableSimpler hCond (hB.2 hA)⟩ h)

/-- Empty-context corollary of `main_soundness_simpler`. -/
theorem isIInterpretableSimpler_of_seqDeriv {S : FiniteType L.Ground → Prop}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hCond : B.SimplerExistsCond S) (hB : B.IsISoundBaseInterpSimpler S I D Ax)
    {Δ : List (FiniteType L.Ground)} {A : SrcFormula L Δ} (h : SeqDeriv Ax [] A) :
    B.IsIInterpretableSimpler S I D A := by
  rcases B.main_soundness_simpler hCond hB h with ⟨q, _, t, hqst⟩
  exact ⟨q, t, fun env c d hc hd hctx ↦ hqst env PUnit.unit c d trivial hc hd hctx trivial⟩

end SimplerExistential

/-! ### Precise-type Dialectica quantifier and Boolean disjunction simplifications -/

section PreciseSimplifications
variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b} (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)

private lemma splitRight_nil_heq {l τs : List (StarType W)} (hl : l = [])
    (u : TupleVal G (l ++ τs)) : HEq u.splitRight u := by subst hl; exact HEq.rfl

/-- Any family `S` of precisely interpreted types satisfies `B.SimplerExistsCond S`. -/
theorem simplerExistsCond_of_precise {S : FiniteType L.Ground → Prop}
    (hPrecise : ∀ σ, S σ → ∃ val : TupleVal G (B.typePosTypes σ) → M.carrier σ,
      ∀ (x : M.carrier σ) (c : TupleVal G (B.typePosTypes σ)) (d : TupleVal G (B.typeNegTypes σ)),
        B.typeRel σ x c d ↔ x = val c) : B.SimplerExistsCond S := by
  intro σ hS _ _ _ c _ R _ h; obtain ⟨val, hval⟩ := hPrecise σ hS
  refine ⟨val c, fun e _ ↦ (hval _ c e).mpr rfl, fun b hb ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := TupleVal.exists_mem R; obtain ⟨z, hz, hA⟩ := h e₀ he₀ b hb
  rwa [(hval z c e₀).mp hz] at hA

/-- Simplified Dialectica existential clause for a precisely interpreted type `σ` with `S σ`. -/
theorem iInterpSimpler_ex_precise {S : FiniteType L.Ground → Prop}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (hS : S σ)
    (hNoNeg : B.TypeHasNoNegWit σ) (val : TupleVal G (B.typePosTypes σ) → M.carrier σ)
    (hRel : ∀ (x : M.carrier σ) (c : TupleVal G (B.typePosTypes σ))
      (d : TupleVal G (B.typeNegTypes σ)), B.typeRel σ x c d ↔ x = val c)
    (A : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ) (c : TupleVal G (B.typePosTypes σ))
    (a : TupleVal G (B.iPosTypesSimpler S A)) (b : TupleVal G (B.iNegTypesSimpler S A)) :
    B.iInterpSimpler S (.ex σ A) env (c.append a)
        (cast (congrArg (TupleVal G) (show B.iNegTypesSimpler S (.ex σ A) =
          B.iNegTypesSimpler S A by
            rw [B.iNegTypesSimpler_ex_pos S hS A, hNoNeg, List.nil_append]).symm) b) ↔
      B.iInterpSimpler S A (val c, env) a b := by
  have hEq : B.iNegTypesSimpler S (.ex σ A) = B.iNegTypesSimpler S A := by
    rw [B.iNegTypesSimpler_ex_pos S hS A, hNoNeg, List.nil_append]
  rw [B.iInterpSimpler_ex_pos S hS A env (c.append a) (cast (congrArg (TupleVal G) hEq.symm) b),
    TupleVal.splitLeft_append, TupleVal.splitRight_append,
    eq_of_heq ((splitRight_nil_heq hNoNeg _).trans ((cast_heq _ _).trans (cast_heq _ b)))]
  exact ⟨fun ⟨x, hx, hA⟩ ↦ (hRel x c _).mp hx ▸ hA, fun hA ↦ ⟨val c, (hRel _ c _).mpr rfl, hA⟩⟩

/-- Simplified Dialectica universal clause for a precisely interpreted type `σ`. -/
theorem iInterpSimpler_all_precise {S : FiniteType L.Ground → Prop}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (val : TupleVal G (B.typePosTypes σ) → M.carrier σ)
    (hRel : ∀ (x : M.carrier σ) (c : TupleVal G (B.typePosTypes σ))
      (d : TupleVal G (B.typeNegTypes σ)), B.typeRel σ x c d ↔ x = val c)
    (A : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.iPosTypesSimpler S (.all σ A)))
    (c : TupleVal G (B.typePosTypes σ)) (b : TupleVal G (B.iNegTypesSimpler S A)) :
    B.iInterpSimpler S (.all σ A) env fg (c.append b) ↔
      B.iInterpSimpler S A (val c, env) (fg.splitLeft.applyTuple c) b := by
  rw [B.iInterpSimpler_all S σ A env fg (c.append b), TupleVal.splitLeft_append,
    TupleVal.splitRight_append]
  refine ⟨fun h ↦ h (val c) (fun pv _ ↦ (hRel _ c pv).mpr rfl), fun h x hx ↦ ?_⟩
  obtain ⟨pv₀, hpv₀⟩ := TupleVal.exists_mem (fg.splitRight.applyTuple (c.append b))
  rwa [(hRel x c pv₀).mp (hx pv₀ hpv₀)]

/-- Positive witnessing types of `spec.boolOr A B` under `iInterpSimpler`. -/
theorem iPosTypesSimpler_boolOr (S : FiniteType L.Ground → Prop) (spec : BoolSortSpec L)
    {Δ : List (FiniteType L.Ground)} (A B' : SrcFormula L Δ) :
    B.iPosTypesSimpler S (spec.boolOr A B') =
      B.typePosTypes (.ground spec.boolSort) ++ (B.iPosTypesSimpler S A ++ B.iPosTypesSimpler S B')
        := by simp [BoolSortSpec.boolOr_def, funTuple_nil_left, funTuple_nil_right, starTuple_nil]

/-- Negative witnessing types of `spec.boolOr A B` under `iInterpSimpler` when the Boolean sort
satisfies `S` and carries no negative witnesses. -/
theorem iNegTypesSimpler_boolOr_precise (S : FiniteType L.Ground → Prop) (spec : BoolSortSpec L)
    (hS : S (.ground spec.boolSort)) (hNoNeg : B.TypeHasNoNegWit (.ground spec.boolSort))
    {Δ : List (FiniteType L.Ground)} (A B' : SrcFormula L Δ) :
    B.iNegTypesSimpler S (spec.boolOr A B') =
      B.iNegTypesSimpler S A ++ B.iNegTypesSimpler S B' := by
  rw [BoolSortSpec.boolOr_def, B.iNegTypesSimpler_ex_pos S hS, hNoNeg, List.nil_append]; simp

private lemma applyTuple_nil_eq {τs : List (StarType W)} (f : TupleVal G (funTuple [] τs))
    (u : TupleVal G []) :
    f.applyTuple u = cast (congrArg (TupleVal G) (funTuple_nil_left τs)) f := by
  induction τs with
  | nil => cases f; rfl
  | cons τ τs ih =>
    rcases f with ⟨f₀, fs⟩
    have hc : cast (congrArg (TupleVal G) (funTuple_nil_left (τ :: τs))) (f₀, fs) =
        (f₀, cast (congrArg (TupleVal G) (funTuple_nil_left τs)) fs) :=
      (fun l (h : funTuple [] τs = l) (v : TupleVal G (funTuple [] τs)) ↦ (by subst h; rfl :
        cast (congrArg (TupleVal G) (congrArg (τ :: ·) h)) (f₀, v) =
          (f₀, cast (congrArg (TupleVal G) h) v))) τs (funTuple_nil_left τs) fs
    rw [hc]; exact congrArg (Prod.mk f₀) (ih fs)

private lemma append_nil_heq :
    {α : List (StarType W)} → (v : TupleVal G α) → HEq v (TupleVal.append (τs := []) v PUnit.unit)
  | [], v => by cases v; exact HEq.rfl
  | τ :: α, (x, v) => (fun {l₁ l₂} (hl : l₁ = l₂) {u₁ : TupleVal G l₁} {u₂ : TupleVal G l₂}
      (hu : HEq u₁ u₂) ↦ (by subst hl; cases hu; exact HEq.rfl :
        HEq ((x, u₁) : TupleVal G (τ :: l₁)) ((x, u₂) : TupleVal G (τ :: l₂))))
      (List.append_nil α).symm (append_nil_heq v)

private lemma splitLeft_heq_of_right_nil {α β : List (StarType W)} (hβ : β = [])
    (u : TupleVal G (α ++ β)) : HEq u.splitLeft u := by
  subst hβ
  exact (append_nil_heq u.splitLeft).trans (heq_of_eq (TupleVal.append_splitLeft_splitRight u))

private lemma split_cast_append {α₁ α₂ β₁ β₂ : List (StarType W)} (h₁ : α₁ = β₁) (h₂ : α₂ = β₂)
    (x : TupleVal G β₁) (y : TupleVal G β₂) :
    (cast (congrArg (TupleVal G) (congrArg₂ (· ++ ·) h₁ h₂).symm) (x.append y)).splitLeft =
      cast (congrArg (TupleVal G) h₁.symm) x ∧
    (cast (congrArg (TupleVal G) (congrArg₂ (· ++ ·) h₁ h₂).symm) (x.append y)).splitRight =
      cast (congrArg (TupleVal G) h₂.symm) y := by
  subst h₁; subst h₂; exact ⟨TupleVal.splitLeft_append x y, TupleVal.splitRight_append x y⟩

/-- **Precise-Boolean disjunction simplification** under `BoolSortSpec`:
`(val j = boolZero → |A|_a^b) ∧ (val j = boolOne → |B|_c^d)`. -/
theorem iInterpSimpler_boolOr_precise {S : FiniteType L.Ground → Prop} (spec : BoolSortSpec L)
    (hS : S (.ground spec.boolSort)) (hNoNeg : B.TypeHasNoNegWit (.ground spec.boolSort))
    (val : TupleVal G (B.typePosTypes (.ground spec.boolSort)) → M.carrier (.ground spec.boolSort))
    (hRel : ∀ (x : M.carrier (.ground spec.boolSort))
      (c : TupleVal G (B.typePosTypes (.ground spec.boolSort)))
      (d : TupleVal G (B.typeNegTypes (.ground spec.boolSort))),
      B.typeRel (.ground spec.boolSort) x c d ↔ x = val c)
    {Δ : List (FiniteType L.Ground)} (A B' : SrcFormula L Δ) (env : SrcEnv M Δ)
    (j : TupleVal G (B.typePosTypes (.ground spec.boolSort)))
    (a : TupleVal G (B.iPosTypesSimpler S A)) (c : TupleVal G (B.iPosTypesSimpler S B'))
    (b : TupleVal G (B.iNegTypesSimpler S A)) (d : TupleVal G (B.iNegTypesSimpler S B')) :
    B.iInterpSimpler S (spec.boolOr A B') env
        (cast (congrArg (TupleVal G) (B.iPosTypesSimpler_boolOr S spec A B').symm)
          (j.append (a.append c)))
        (cast (congrArg (TupleVal G)
          (B.iNegTypesSimpler_boolOr_precise S spec hS hNoNeg A B').symm) (b.append d)) ↔
      (val j = M.constVal spec.boolZero → B.iInterpSimpler S A env a b) ∧
      (val j = M.constVal spec.boolOne → B.iInterpSimpler S B' env c d) := by
  let φ₁ : SrcFormula L (.ground spec.boolSort :: Δ) :=
    .imp (.eq (.var .here) (.const spec.boolZero)) A.weaken
  let φ₂ : SrcFormula L (.ground spec.boolSort :: Δ) :=
    .imp (.eq (.var .here) (.const spec.boolOne)) B'.weaken
  have hP₁ : B.iPosTypesSimpler S φ₁ = B.iPosTypesSimpler S A := by
    simp [φ₁, funTuple_nil_left, funTuple_nil_right, starTuple_nil]
  have hP₂ : B.iPosTypesSimpler S φ₂ = B.iPosTypesSimpler S B' := by
    simp [φ₂, funTuple_nil_left, funTuple_nil_right, starTuple_nil]
  have hN₁ : B.iNegTypesSimpler S φ₁ = B.iNegTypesSimpler S A := by simp [φ₁]
  have hN₂ : B.iNegTypesSimpler S φ₂ = B.iNegTypesSimpler S B' := by simp [φ₂]
  have hPosAnd : B.iPosTypesSimpler S (φ₁.and φ₂) =
      B.iPosTypesSimpler S A ++ B.iPosTypesSimpler S B' := congrArg₂ (· ++ ·) hP₁ hP₂
  have hNegAnd : B.iNegTypesSimpler S (φ₁.and φ₂) =
      B.iNegTypesSimpler S A ++ B.iNegTypesSimpler S B' := congrArg₂ (· ++ ·) hN₁ hN₂
  let ac' := cast (congrArg (TupleVal G) hPosAnd.symm) (a.append c)
  let bd' := cast (congrArg (TupleVal G) hNegAnd.symm) (b.append d)
  have hPosCast : cast (congrArg (TupleVal G) (B.iPosTypesSimpler_boolOr S spec A B').symm)
      (j.append (a.append c)) = j.append ac' :=
    (fun l (hl : l = _) (hAll : B.typePosTypes (.ground spec.boolSort) ++ l = _) ↦
      (by subst hl; rfl : cast (congrArg (TupleVal G) hAll.symm) (j.append (a.append c)) =
        j.append (cast (congrArg (TupleVal G) hl.symm) (a.append c))))
      (B.iPosTypesSimpler S (φ₁.and φ₂)) hPosAnd (B.iPosTypesSimpler_boolOr S spec A B')
  have hNegEx : B.iNegTypesSimpler S (.ex (.ground spec.boolSort) (φ₁.and φ₂)) =
      B.iNegTypesSimpler S (φ₁.and φ₂) := by
    rw [B.iNegTypesSimpler_ex_pos S hS (φ₁.and φ₂), hNoNeg, List.nil_append]
  have hNegCast : cast (congrArg (TupleVal G)
      (B.iNegTypesSimpler_boolOr_precise S spec hS hNoNeg A B').symm) (b.append d) =
      cast (congrArg (TupleVal G) hNegEx.symm) bd' := by dsimp only [bd']; rw [cast_cast]; rfl
  change B.iInterpSimpler S (.ex (.ground spec.boolSort) (φ₁.and φ₂)) env _ _ ↔ _
  rw [hPosCast, hNegCast, B.iInterpSimpler_ex_precise hS hNoNeg val hRel (φ₁.and φ₂) env j ac' bd',
    B.iInterpSimpler_and S φ₁ φ₂ ((val j, env) : SrcEnv M (.ground spec.boolSort :: Δ)) ac' bd']
  obtain ⟨hLa, hRc⟩ := split_cast_append hP₁ hP₂ a c
  obtain ⟨hLb, hRd⟩ := split_cast_append hN₁ hN₂ b d
  rw [show ac'.splitLeft = _ from hLa, show ac'.splitRight = _ from hRc,
    show bd'.splitLeft = _ from hLb, show bd'.splitRight = _ from hRd]
  have hBranch : ∀ (cB : L.Const (.ground spec.boolSort)) (C_f : SrcFormula L Δ)
      (hPC : B.iPosTypesSimpler S (.imp (.eq (.var .here) (.const cB)) C_f.weaken) = _)
      (hNC : B.iNegTypesSimpler S (.imp (.eq (.var .here) (.const cB)) C_f.weaken) = _) p q,
      B.iInterpSimpler S (.imp (.eq (.var .here) (.const cB)) C_f.weaken)
        ((val j, env) : SrcEnv M (.ground spec.boolSort :: Δ))
        (cast (congrArg (TupleVal G) hPC.symm) p) (cast (congrArg (TupleVal G) hNC.symm) q) ↔
      (val j = M.constVal cB → B.iInterpSimpler S C_f env p q) := by
    intro cB C_f hPC hNC p q
    rw [B.iInterpSimpler_imp S _ C_f.weaken ((val j, env) : SrcEnv M (.ground spec.boolSort :: Δ)),
      B.iInterpSimpler_weaken]
    refine imp_congr ⟨fun h ↦ (B.iInterpSimpler_eq S _ _ _ _ _).mp (h PUnit.unit trivial),
      fun h _ _ ↦ (B.iInterpSimpler_eq S _ _ _ _ _).mpr h⟩ (congrArg₂ (B.iInterpSimpler S C_f env)
        ((congrArg (cast (congrArg (TupleVal G) (B.iPosTypesSimpler_weaken S C_f)))
          (applyTuple_nil_eq _ _)).trans (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
          ((splitLeft_heq_of_right_nil (by simp [starTuple_nil, funTuple_nil_right]) _).trans
            (cast_heq _ p)))))) (eq_of_heq ((cast_heq _ _).trans (cast_heq _ q)))).to_iff
  exact and_congr (hBranch spec.boolZero A hP₁ hN₁ a b) (hBranch spec.boolOne B' hP₂ hN₂ c d)

section PreciseTypeBaseCorollaries
variable (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z) (e : ∀ X, G X)
variable (c : ∀ {σ}, L.Const σ → σ.eval G)
variable (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G)

/-- `preciseTypeBase` satisfies `SimplerExistsCond` for every predicate `S`. -/
theorem preciseTypeBase_simplerExistsCond (S : FiniteType L.Ground → Prop) :
    (preciseTypeBase L G e c B₀).SimplerExistsCond S :=
  (preciseTypeBase L G e c B₀).simplerExistsCond_of_precise fun σ _ ↦
    ⟨fun p ↦ cast (StarType.eval_ofFiniteType G σ) p.1, fun _ _ _ ↦ Iff.rfl⟩

/-- Dialectica existential simplification specialized to `preciseTypeBase`. -/
theorem preciseTypeBase_iInterpSimpler_ex {S : FiniteType L.Ground → Prop}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (hS : S σ)
    (A : SrcFormula L (σ :: Δ)) (env : SrcEnv (TypeStructure.full L G e c) Δ)
    (x : TupleVal G [StarType.ofFiniteType σ])
    (a : TupleVal G ((preciseTypeBase L G e c B₀).iPosTypesSimpler S A))
    (b : TupleVal G ((preciseTypeBase L G e c B₀).iNegTypesSimpler S A)) :
    (preciseTypeBase L G e c B₀).iInterpSimpler S (.ex σ A) env (x.append a)
        (cast (congrArg (TupleVal G) (show (preciseTypeBase L G e c B₀).iNegTypesSimpler S
          (.ex σ A) = (preciseTypeBase L G e c B₀).iNegTypesSimpler S A by
            rw [(preciseTypeBase L G e c B₀).iNegTypesSimpler_ex_pos S hS A,
              preciseTypeBase_typeNegTypes, List.nil_append]).symm) b) ↔
      (preciseTypeBase L G e c B₀).iInterpSimpler S A
        (cast (StarType.eval_ofFiniteType G σ) x.1, env) a b :=
  (preciseTypeBase L G e c B₀).iInterpSimpler_ex_precise hS rfl
    (fun p ↦ cast (StarType.eval_ofFiniteType G σ) p.1) (fun _ _ _ ↦ Iff.rfl) A env x a b

/-- Dialectica universal simplification specialized to `preciseTypeBase`. -/
theorem preciseTypeBase_iInterpSimpler_all {S : FiniteType L.Ground → Prop}
    {Δ : List (FiniteType L.Ground)} (σ : FiniteType L.Ground) (A : SrcFormula L (σ :: Δ))
    (env : SrcEnv (TypeStructure.full L G e c) Δ)
    (fg : TupleVal G ((preciseTypeBase L G e c B₀).iPosTypesSimpler S (.all σ A)))
    (x : TupleVal G [StarType.ofFiniteType σ])
    (b : TupleVal G ((preciseTypeBase L G e c B₀).iNegTypesSimpler S A)) :
    (preciseTypeBase L G e c B₀).iInterpSimpler S (.all σ A) env fg (x.append b) ↔
      (preciseTypeBase L G e c B₀).iInterpSimpler S A
        (cast (StarType.eval_ofFiniteType G σ) x.1, env) (fg.splitLeft.applyTuple x) b :=
  (preciseTypeBase L G e c B₀).iInterpSimpler_all_precise
    (fun p ↦ cast (StarType.eval_ofFiniteType G σ) p.1) (fun _ _ _ ↦ Iff.rfl) A env fg x b
end PreciseTypeBaseCorollaries
end PreciseSimplifications
end BaseInterp
end FunctionalInterpretation
