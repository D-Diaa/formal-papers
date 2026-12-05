module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.TypeInformativeSoundness
public import Mathlib.Basic.Real.Basic
import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformSoundness
import PaperLib.Logic.ProofTheory.FunctionalInterpretation.BooleanDisjunction
import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformSequentRules
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Main Soundness Theorem and No-Negative-Witness Refinements

This module proves the Main Soundness Theorem for type-informative functional interpretations
($\mathcal{I}$-interpretations) of intuitionistic finite-type logic, develops refinements for
types and formulas carrying no negative witnesses (including an admissible universal rule), and
instantiates the admissible universal rule to approximate real-number equality.

All results are proved under standard Lean axioms.

## Main declarations

- `FunctionalInterpretation.BaseInterp.main_soundness` and
  `FunctionalInterpretation.BaseInterp.isIInterpretable_of_seqDeriv`: Main Soundness Theorem and
  empty-antecedent interpretability corollary.
- `FunctionalInterpretation.BaseInterp.typeCtxInterpNoNeg`,
  `FunctionalInterpretation.BaseInterp.iCtxInterpNoNeg`,
  `FunctionalInterpretation.BaseInterp.main_soundness_noNegWit`, and
  `FunctionalInterpretation.BaseInterp.admissible_universal_rule_noNegWit`: refinements and
  admissible universal rule for types carrying no negative witnesses.
- `FunctionalInterpretation.BaseInterp.real_eq_imp_approxEq_isIInterpretable`,
  `FunctionalInterpretation.BaseInterp.admissible_real_approxEq_rule`, and
  `FunctionalInterpretation.BaseInterp.admissible_real_approxEq_var_rule`: approximate real
  equality interpretability and admissible equality rules.
-/

public section

namespace FunctionalInterpretation

universe u v w z a b c

/-! ### Environments, universal prefixes, and real equality -/

/-- Concatenate two source-language variable environments. -/
@[expose] def SrcEnv.append {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L} :
    {Θ Δ : List (FiniteType L.Ground)} → SrcEnv M Θ → SrcEnv M Δ → SrcEnv M (Θ ++ Δ)
  | [], _, _, e₂ => e₂
  | _ :: _, _, (x, e₁), e₂ => (x, SrcEnv.append e₁ e₂)

@[simp] lemma SrcEnv.append_nil {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
    {Δ : List (FiniteType L.Ground)} (e₁ : SrcEnv M []) (e₂ : SrcEnv M Δ) :
    SrcEnv.append e₁ e₂ = e₂ := rfl

@[simp] lemma SrcEnv.append_cons {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
    {σ : FiniteType L.Ground} {Θ Δ : List (FiniteType L.Ground)} (x : M.carrier σ)
    (e₁ : SrcEnv M Θ) (e₂ : SrcEnv M Δ) :
    SrcEnv.append (Θ := σ :: Θ) (x, e₁) e₂ = (x, SrcEnv.append e₁ e₂) := rfl

/-- Universally quantify over a prefix `Θ` of the free-variable context `Θ ++ Δ`. -/
@[expose] def SrcFormula.forAllPrefix {L : FiniteTypeLang.{u, v, w}} :
    {Θ Δ : List (FiniteType L.Ground)} → SrcFormula L (Θ ++ Δ) → SrcFormula L Δ
  | [], _, φ => φ
  | σ :: _, _, φ => SrcFormula.forAllPrefix (.all σ φ)

@[simp] lemma SrcFormula.forAllPrefix_nil {L : FiniteTypeLang.{u, v, w}}
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    SrcFormula.forAllPrefix (Θ := []) φ = φ := rfl

@[simp] lemma SrcFormula.forAllPrefix_cons {L : FiniteTypeLang.{u, v, w}}
    {σ : FiniteType L.Ground} {Θ Δ : List (FiniteType L.Ground)} (φ : SrcFormula L (σ :: Θ ++ Δ)) :
    SrcFormula.forAllPrefix (Θ := σ :: Θ) φ = SrcFormula.forAllPrefix (Θ := Θ) (.all σ φ) := rfl

/-- Standard Archimedean characterization of real equality. -/
theorem real_eq_of_forall_abs_sub_le_inv_succ {x y : ℝ}
    (h : ∀ k : ℕ, |x - y| ≤ 1 / ((k : ℝ) + 1)) : x = y := by
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
  exact not_lt_of_ge (h k) hk

namespace BaseInterp

/-! ### Main Soundness Theorem -/

section MainSoundness
variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- **Main Soundness Theorem** for type-informative functional interpretations. -/
theorem main_soundness (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsISoundBaseInterp I D Ax)
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {A : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ A) : B.IsISequentWitnessed I D Γ A :=
  B.isISequentWitnessed_of_uSequentWitnessed_relativize
    (B.uniform_soundness (B.isSoundBaseInterp_relativizedAx hB) (relativize_seqDeriv h))

/-- Every formula derivable with empty antecedent context is $\mathcal{I}$-interpretable. -/
theorem isIInterpretable_of_seqDeriv (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsISoundBaseInterp I D Ax)
    {Δ : List (FiniteType L.Ground)} {A : SrcFormula L Δ} (h : SeqDeriv Ax [] A) :
    B.IsIInterpretable I D A :=
  B.isIInterpretable_of_isISequentWitnessed_nil (B.main_soundness hB h)
end MainSoundness

/-! ### Refinements for types with no negative witnesses -/

section NoNegWitRefinements
open TupleVal (splitLeft_append splitRight_append)
variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b} (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)

private lemma tupleVal_subsingleton_of_nil {τs : List (StarType W)} (h : τs = [])
    (x y : TupleVal G τs) : x = y := by subst h; cases x; cases y; rfl

private lemma cast_punit_eq {τs : List (StarType W)} (h : τs = []) (x : TupleVal G τs) :
    x = cast (congrArg (TupleVal G) h.symm) (PUnit.unit : TupleVal G []) :=
  tupleVal_subsingleton_of_nil h x _

private lemma splitRight_nil_heq {l τs : List (StarType W)} (hl : l = [])
    (u : TupleVal G (l ++ τs)) : HEq u.splitRight u := by subst hl; exact HEq.rfl

private lemma tupleVal_heq_of_nil {l₁ l₂ : List (StarType W)} (hl₁ : l₁ = []) (hl₂ : l₂ = [])
    (u : TupleVal G l₁) (v : TupleVal G l₂) : HEq u v := by
  subst hl₁; subst hl₂; cases u; cases v; exact HEq.rfl

@[simp] lemma typeCtxPosTypes_nil : B.typeCtxPosTypes [] = [] := rfl

@[simp] lemma typeCtxNegTypes_nil : B.typeCtxNegTypes [] = [] := rfl

@[simp] theorem typeCtxPosTypes_cons (σ : FiniteType L.Ground) (Δ : List (FiniteType L.Ground)) :
    B.typeCtxPosTypes (σ :: Δ) = B.typePosTypes σ ++ B.typeCtxPosTypes Δ := by
  change B.posTypes (.inr σ) ++ B.uCtxPosTypes ((SrcFormula.typePredCtx Δ).map SrcFormula.weaken) =
    _
  rw [B.uCtxPosTypes_map_weaken]; rfl

@[simp] theorem typeCtxNegTypes_cons (σ : FiniteType L.Ground) (Δ : List (FiniteType L.Ground)) :
    B.typeCtxNegTypes (σ :: Δ) = B.typeNegTypes σ ++ B.typeCtxNegTypes Δ := by
  change B.negTypes (.inr σ) ++ B.uCtxNegTypes ((SrcFormula.typePredCtx Δ).map SrcFormula.weaken) =
    _
  rw [B.uCtxNegTypes_map_weaken]; rfl

/-- If every type in `Δ` carries no negative witnesses, then `B.typeCtxNegTypes Δ = []`. -/
theorem typeCtxNegTypes_eq_nil_of_noNegWit {Δ : List (FiniteType L.Ground)}
    (hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ) : B.typeCtxNegTypes Δ = [] := by
  induction Δ with
  | nil => rfl
  | cons σ _ ih =>
    rw [B.typeCtxNegTypes_cons, hNoNeg σ (List.mem_cons_self ..),
      ih (fun τ hτ ↦ hNoNeg τ (List.mem_cons_of_mem σ hτ)), List.nil_append]

/-- If every formula in `Γ` carries no negative $\mathcal{I}$-witnesses, `B.iCtxNegTypes Γ = []`. -/
theorem iCtxNegTypes_eq_nil_of_noNegWit {Δ : List (FiniteType L.Ground)}
    {Γ : List (SrcFormula L Δ)} (hNoNeg : ∀ φ ∈ Γ, B.HasNoNegIWit φ) :
    B.iCtxNegTypes Γ = [] := by
  induction Γ with
  | nil => rfl
  | cons φ _ ih =>
    change B.iNegTypes φ ++ B.iCtxNegTypes _ = []
    rw [hNoNeg φ (List.mem_cons_self ..),
      ih (fun ψ hψ ↦ hNoNeg ψ (List.mem_cons_of_mem φ hψ)), List.nil_append]

/-- Type-context witness relation with negative type witnesses quantified out. -/
@[expose] def typeCtxInterpNoNeg (Δ : List (FiniteType L.Ground)) (env : SrcEnv M Δ)
    (c : TupleVal G (B.typeCtxPosTypes Δ)) : Prop :=
  ∀ e : TupleVal G (starTuple (B.typeCtxNegTypes Δ)), B.typeCtxInterp Δ env c e

/-- Antecedent-context witness relation with negative witnesses quantified out. -/
@[expose] def iCtxInterpNoNeg {Δ : List (FiniteType L.Ground)} (Γ : List (SrcFormula L Δ))
    (env : SrcEnv M Δ) (a : TupleVal G (B.iCtxPosTypes Γ)) : Prop :=
  ∀ b : TupleVal G (starTuple (B.iCtxNegTypes Γ)), B.iCtxInterp Γ env a b

/-- `typeCtxInterp` coincides with `typeCtxInterpNoNeg` when `Δ` has no negative witnesses. -/
theorem typeCtxInterp_iff_typeCtxInterpNoNeg {Δ : List (FiniteType L.Ground)}
    (hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ) (env : SrcEnv M Δ)
    (c : TupleVal G (B.typeCtxPosTypes Δ)) (e : TupleVal G (starTuple (B.typeCtxNegTypes Δ))) :
    B.typeCtxInterp Δ env c e ↔ B.typeCtxInterpNoNeg Δ env c := by
  have hn : starTuple (B.typeCtxNegTypes Δ) = [] := by
    rw [B.typeCtxNegTypes_eq_nil_of_noNegWit hNoNeg]; rfl
  exact ⟨fun h e' ↦ (tupleVal_subsingleton_of_nil hn e e') ▸ h, fun h ↦ h e⟩

/-- `iCtxInterp` coincides with `iCtxInterpNoNeg` when `Γ` has no negative witnesses. -/
theorem iCtxInterp_iff_iCtxInterpNoNeg {Δ : List (FiniteType L.Ground)}
    {Γ : List (SrcFormula L Δ)} (hNoNeg : ∀ φ ∈ Γ, B.HasNoNegIWit φ) (env : SrcEnv M Δ)
    (a : TupleVal G (B.iCtxPosTypes Γ)) (b : TupleVal G (starTuple (B.iCtxNegTypes Γ))) :
    B.iCtxInterp Γ env a b ↔ B.iCtxInterpNoNeg Γ env a := by
  have hn : starTuple (B.iCtxNegTypes Γ) = [] := by
    rw [B.iCtxNegTypes_eq_nil_of_noNegWit hNoNeg]; rfl
  exact ⟨fun h b' ↦ (tupleVal_subsingleton_of_nil hn b b') ▸ h, fun h ↦ h b⟩

@[simp] theorem typeCtxInterpNoNeg_nil (env : SrcEnv M []) (c : TupleVal G []) :
    B.typeCtxInterpNoNeg [] env c ↔ True := ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Head-cons unwinding of `typeCtxInterpNoNeg` when `σ :: Δ` carries no negative witnesses. -/
theorem typeCtxInterpNoNeg_cons {σ : FiniteType L.Ground} {Δ : List (FiniteType L.Ground)}
    (hNoNegσ : B.TypeHasNoNegWit σ) (hNoNegΔ : ∀ τ ∈ Δ, B.TypeHasNoNegWit τ)
    (x : M.carrier σ) (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes (σ :: Δ))) :
    B.typeCtxInterpNoNeg (σ :: Δ) (x, env) c ↔
      B.typeRel σ x (cast (congrArg (TupleVal G) (B.typeCtxPosTypes_cons σ Δ)) c).splitLeft
          (cast (congrArg (TupleVal G) hNoNegσ.symm) PUnit.unit) ∧
        B.typeCtxInterpNoNeg Δ env
          (cast (congrArg (TupleVal G) (B.typeCtxPosTypes_cons σ Δ)) c).splitRight := by
  have hAll : ∀ τ ∈ σ :: Δ, B.TypeHasNoNegWit τ := fun τ hτ ↦
    (List.mem_cons.mp hτ).elim (fun h ↦ h ▸ hNoNegσ) (hNoNegΔ τ)
  have hnilAll : starTuple (B.typeCtxNegTypes (σ :: Δ)) = [] := by
    rw [B.typeCtxNegTypes_eq_nil_of_noNegWit hAll]; rfl
  let e₀ : TupleVal G (starTuple (B.typeCtxNegTypes (σ :: Δ))) :=
    cast (congrArg (TupleVal G) hnilAll.symm) PUnit.unit
  rw [← B.typeCtxInterp_iff_typeCtxInterpNoNeg hAll (x, env) c e₀]
  refine (B.uCtxInterp_cons' (SrcFormula.typePred σ (.var .here))
    ((SrcFormula.typePredCtx Δ).map SrcFormula.weaken)
    ((x, env) : SrcEnv M.toWithTypePreds (σ :: Δ)) c e₀).to_iff.trans ?_
  have hPosWk := B.uCtxPosTypes_map_weaken (σ := σ) (SrcFormula.typePredCtx Δ)
  have hc_h : HEq (tCast G (rfl : B.uCtxPosTypes _ = _) c)
      (cast (congrArg (TupleVal G) (B.typeCtxPosTypes_cons σ Δ)) c) :=
    (cast_heq _ c).trans (cast_heq _ c).symm
  have hTN : starTuple (B.typeCtxNegTypes Δ) = [] := by
    rw [B.typeCtxNegTypes_eq_nil_of_noNegWit hNoNegΔ]; rfl
  let eΔ : TupleVal G (starTuple (B.typeCtxNegTypes Δ)) :=
    cast (congrArg (TupleVal G) hTN.symm) PUnit.unit
  have hL := eq_of_heq (splitLeft_heq_of_heq rfl hPosWk hc_h)
  refine and_congr ⟨fun h1 ↦ ?_, fun hrel q _ ↦ hL.symm ▸ (cast_punit_eq hNoNegσ q) ▸ hrel⟩
    ((B.uCtxInterp_map_weaken_heq (SrcFormula.typePredCtx Δ) x env _ _
      (splitRight_heq_of_heq rfl hPosWk hc_h) _ _ (tupleVal_heq_of_nil
        (by rw [B.uCtxNegTypes_map_weaken]; exact hTN) hTN _ _)).trans
      (B.typeCtxInterp_iff_typeCtxInterpNoNeg hNoNegΔ env _ eΔ))
  obtain ⟨q₀, hq₀⟩ := TupleVal.exists_mem (tCast G (B.starTuple_uCtxNegTypes_cons _ _) e₀).splitLeft
  exact hL ▸ (cast_punit_eq hNoNegσ q₀) ▸ h1 q₀ hq₀

private lemma typeCtxInterpNoNeg_cons_append {σ : FiniteType L.Ground}
    {Δ : List (FiniteType L.Ground)} (hNoNegσ : B.TypeHasNoNegWit σ)
    (hNoNegΔ : ∀ τ ∈ Δ, B.TypeHasNoNegWit τ) {x : M.carrier σ} {env : SrcEnv M Δ}
    {u : TupleVal G (B.typePosTypes σ)} {cΔ : TupleVal G (B.typeCtxPosTypes Δ)}
    (hrel : B.typeRel σ x u (cast (congrArg (TupleVal G) hNoNegσ.symm) PUnit.unit))
    (htype : B.typeCtxInterpNoNeg Δ env cΔ) :
    B.typeCtxInterpNoNeg (σ :: Δ) (x, env)
      (cast (congrArg (TupleVal G) (B.typeCtxPosTypes_cons σ Δ).symm) (u.append cΔ)) := by
  rw [B.typeCtxInterpNoNeg_cons hNoNegσ hNoNegΔ, cast_cast, cast_eq, splitLeft_append,
    splitRight_append]; exact ⟨hrel, htype⟩

/-- Simplified universal quantifier clause when `σ` carries no negative witnesses. -/
theorem iInterp_all_noNegWit {σ : FiniteType L.Ground} {Δ : List (FiniteType L.Ground)}
    (hNoNeg : B.TypeHasNoNegWit σ) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.iPosTypes (.all σ φ))) (ud : TupleVal G (B.iNegTypes (.all σ φ))) :
    B.iInterp (.all σ φ) env fg ud ↔
      ∀ x : M.carrier σ,
        B.typeRel σ x ud.splitLeft (cast (congrArg (TupleVal G) hNoNeg.symm) PUnit.unit) →
        B.iInterp φ (x, env) (fg.splitLeft.applyTuple ud.splitLeft) ud.splitRight := by
  rw [B.iInterp_all]
  refine forall_congr' fun x ↦ imp_congr ⟨fun h ↦ ?_, fun h pv _ ↦ (cast_punit_eq hNoNeg pv) ▸ h⟩
    Iff.rfl
  obtain ⟨pv, hpv⟩ := TupleVal.exists_mem (fg.splitRight.applyTuple ud)
  exact (cast_punit_eq hNoNeg pv) ▸ h pv hpv

/-- Simplified existential quantifier clause when `σ` carries no negative witnesses. -/
theorem iInterp_ex_noNegWit {σ : FiniteType L.Ground} {Δ : List (FiniteType L.Ground)}
    (hNoNeg : B.TypeHasNoNegWit σ) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (ua : TupleVal G (B.iPosTypes (.ex σ φ))) (VB : TupleVal G (B.iNegTypes (.ex σ φ))) :
    B.iInterp (.ex σ φ) env ua VB ↔
      ∃ x : M.carrier σ,
        B.typeRel σ x ua.splitLeft (cast (congrArg (TupleVal G) hNoNeg.symm) PUnit.unit) ∧
        ∀ b : TupleVal G (B.iNegTypes φ),
          b.mem (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs))
            (show B.typeNegTypes σ ++ B.iNegTypes φ = B.iNegTypes φ by
              rw [hNoNeg, List.nil_append])) VB) → B.iInterp φ (x, env) ua.splitRight b := by
  have hEq : B.typeNegTypes σ ++ B.iNegTypes φ = B.iNegTypes φ := by rw [hNoNeg, List.nil_append]
  rw [B.iInterp_ex]; refine exists_congr fun x ↦ ?_
  have hmem : ∀ q : TupleVal G (B.typeNegTypes σ ++ B.iNegTypes φ),
      q.mem VB ↔ q.splitRight.mem (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hEq) VB) :=
    fun q ↦ mem_heq_of_heq hEq (splitRight_nil_heq hNoNeg q).symm (cast_heq _ VB).symm
  refine ⟨fun h ↦ ?_, fun ⟨hrel, hall⟩ q hq ↦
    ⟨(cast_punit_eq hNoNeg q.splitLeft).symm ▸ hrel, hall q.splitRight ((hmem q).mp hq)⟩⟩
  obtain ⟨q₀, hq₀⟩ := TupleVal.exists_mem VB
  refine ⟨(cast_punit_eq hNoNeg q₀.splitLeft) ▸ (h q₀ hq₀).1, fun b hb ↦ ?_⟩
  have hres := (h (TupleVal.append (cast (congrArg (TupleVal G) hNoNeg.symm) PUnit.unit) b)
    (by rw [hmem, splitRight_append]; exact hb)).2
  rwa [splitRight_append] at hres

/-- Universal quantification over a type with no negative witnesses preserves `HasNoPosIWit`. -/
theorem hasNoPosIWit_all {σ : FiniteType L.Ground} {Δ : List (FiniteType L.Ground)}
    {A : SrcFormula L (σ :: Δ)} (hNoNeg : B.TypeHasNoNegWit σ) (hNoPos : B.HasNoPosIWit A) :
    B.HasNoPosIWit (.all σ A) := by
  rw [hasNoPosIWit_iff, B.iPosTypes_all, hNoPos, hNoNeg]; simp

/-- Universal prefix quantification over types without negative witnesses preserves
`HasNoPosIWit`. -/
theorem hasNoPosIWit_forAllPrefix {Θ Δ : List (FiniteType L.Ground)} {A : SrcFormula L (Θ ++ Δ)}
    (hNoNeg : ∀ σ ∈ Θ, B.TypeHasNoNegWit σ) (hNoPos : B.HasNoPosIWit A) :
    B.HasNoPosIWit (SrcFormula.forAllPrefix A) := by
  induction Θ with
  | nil => exact hNoPos
  | cons σ _ ih =>
    exact ih (fun τ hτ ↦ hNoNeg τ (List.mem_cons_of_mem σ hτ))
      (B.hasNoPosIWit_all (hNoNeg σ (List.mem_cons_self ..)) hNoPos)

/-- Universal closure over types with no negative witnesses preserves `HasNoPosIWit`. -/
theorem hasNoPosIWit_forAllList {Δ : List (FiniteType L.Ground)} {A : SrcFormula L Δ}
    (hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ) (hNoPos : B.HasNoPosIWit A) :
    B.HasNoPosIWit (SrcFormula.forAllList A) := by
  induction Δ with
  | nil => exact hNoPos
  | cons σ _ ih =>
    exact ih (fun τ hτ ↦ hNoNeg τ (List.mem_cons_of_mem σ hτ))
      (B.hasNoPosIWit_all (hNoNeg σ (List.mem_cons_self ..)) hNoPos)

/-- Characterization of universal-prefix $\mathcal{I}$-interpretation with no negative type
witnesses and no positive formula witnesses. -/
theorem forall_iInterp_forAllPrefix_iff {C : StarType W → Type c} {I : StarTargetInterp G C}
    (D : WitDomain I) {Θ Δ : List (FiniteType L.Ground)} {A : SrcFormula L (Θ ++ Δ)}
    (hNoNeg : ∀ σ ∈ Θ, B.TypeHasNoNegWit σ) (hNoPos : B.HasNoPosIWit A) (env : SrcEnv M Δ) :
    (∀ d : TupleVal G (B.iNegTypes (SrcFormula.forAllPrefix A)), D.tupleMem d →
      B.iInterp (SrcFormula.forAllPrefix A) env
        (cast (congrArg (TupleVal G) (B.hasNoPosIWit_forAllPrefix hNoNeg hNoPos).symm)
          PUnit.unit) d) ↔
    (∀ (envΘ : SrcEnv M Θ) (c : TupleVal G (B.typeCtxPosTypes Θ)) (b : TupleVal G (B.iNegTypes A)),
      D.tupleMem c → D.tupleMem b → B.typeCtxInterpNoNeg Θ envΘ c →
      B.iInterp A (SrcEnv.append envΘ env)
        (cast (congrArg (TupleVal G) hNoPos.symm) PUnit.unit) b) := by
  induction Θ with
  | nil =>
    exact ⟨fun h _ _ b _ hb _ ↦ h b hb, fun h d hd ↦
      h PUnit.unit PUnit.unit d trivial hd ((B.typeCtxInterpNoNeg_nil _ _).mpr trivial)⟩
  | cons σ Θ ih =>
    have hNσ := hNoNeg σ (List.mem_cons_self ..)
    have hNΘ : ∀ τ ∈ Θ, B.TypeHasNoNegWit τ := fun τ hτ ↦ hNoNeg τ (List.mem_cons_of_mem σ hτ)
    refine (ih hNΘ (B.hasNoPosIWit_all hNσ hNoPos)).trans
      ⟨fun h ⟨x, envΘ⟩ c b hc hb htype ↦ ?_, fun h envΘ cΘ ub hcΘ hub htypeΘ ↦ ?_⟩
    · let c' := cast (congrArg (TupleVal G) (B.typeCtxPosTypes_cons σ Θ)) c
      have hc' := tupleMem_cast (D := D) (B.typeCtxPosTypes_cons σ Θ) hc
      obtain ⟨hrel, htypeΘ⟩ := (B.typeCtxInterpNoNeg_cons hNσ hNΘ x envΘ c).mp htype
      have hall := (B.iInterp_all_noNegWit hNσ A (SrcEnv.append envΘ env) _ _).mp
        (h envΘ c'.splitRight (c'.splitLeft.append b) (D.tupleMem_splitRight hc')
          ((D.tupleMem_append _ _).mpr ⟨D.tupleMem_splitLeft hc', hb⟩) htypeΘ) x
      exact (tupleVal_subsingleton_of_nil hNoPos _
        (cast (congrArg (TupleVal G) hNoPos.symm) PUnit.unit)) ▸
        (splitRight_append c'.splitLeft b) ▸ hall ((splitLeft_append c'.splitLeft b).symm ▸ hrel)
    · rw [B.iInterp_all_noNegWit hNσ A (SrcEnv.append envΘ env)]; intro x hrel
      have hres := h (x, envΘ) _ ub.splitRight (tupleMem_cast (D := D)
        (B.typeCtxPosTypes_cons σ Θ).symm ((D.tupleMem_append _ _).mpr
          ⟨D.tupleMem_splitLeft hub, hcΘ⟩)) (D.tupleMem_splitRight hub)
        (B.typeCtxInterpNoNeg_cons_append hNσ hNΘ hrel htypeΘ)
      exact (congrArg (fun p ↦ B.iInterp A (x, envΘ.append env) p ub.splitRight)
        (tupleVal_subsingleton_of_nil hNoPos _ _)).mp hres

/-- Interpretability when `Δ` has no negative type witnesses and `A` has no positive witnesses. -/
theorem isIInterpretable_of_noNegWit_noPosWit {C : StarType W → Type c} (I : StarTargetInterp G C)
    (D : WitDomain I) {Δ : List (FiniteType L.Ground)} (A : SrcFormula L Δ)
    (hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ) (hNoPos : B.HasNoPosIWit A)
    (hValid : ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ))
      (b : TupleVal G (B.iNegTypes A)), D.tupleMem c → D.tupleMem b →
      B.typeCtxInterpNoNeg Δ env c →
      B.iInterp A env (cast (congrArg (TupleVal G) hNoPos.symm) PUnit.unit) b) :
    B.IsIInterpretable I D A := by
  rw [B.isIInterpretable_iff]
  refine ⟨StarTermTuple.defaultTermTuple _, ClosedStarTermTuple.constTuple (B.typeCtxPosTypes Δ)
    (castTuple hNoPos.symm (.nil : ClosedStarTermTuple C [])), fun env c b hc hb hctx ↦ ?_⟩
  rw [tupleVal_subsingleton_of_nil hNoPos (TupleVal.applyTuple _ c) _]
  exact hValid env c b hc hb ((B.typeCtxInterp_iff_typeCtxInterpNoNeg hNoNeg env c _).mp hctx)

/-- Universal-closure interpretability when `Δ` has no negative witnesses and `A` has no positive
$\mathcal{I}$-witnesses. -/
theorem isIInterpretable_allList_of_noNegWit_noPosWit {C : StarType W → Type c}
    (I : StarTargetInterp G C) (D : WitDomain I) {Δ : List (FiniteType L.Ground)}
    (A : SrcFormula L Δ) (hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ) (hNoPos : B.HasNoPosIWit A)
    (hValid : ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ))
      (b : TupleVal G (B.iNegTypes A)), D.tupleMem c → D.tupleMem b →
      B.typeCtxInterpNoNeg Δ env c →
      B.iInterp A env (cast (congrArg (TupleVal G) hNoPos.symm) PUnit.unit) b) :
    B.IsIInterpretable I D (SrcFormula.forAllList A) := by
  induction Δ with
  | nil => exact B.isIInterpretable_of_noNegWit_noPosWit I D A hNoNeg hNoPos hValid
  | cons σ Δ ih =>
    have hNσ := hNoNeg σ (List.mem_cons_self ..)
    have hNΔ : ∀ τ ∈ Δ, B.TypeHasNoNegWit τ := fun τ hτ ↦ hNoNeg τ (List.mem_cons_of_mem σ hτ)
    refine ih (.all σ A) hNΔ (B.hasNoPosIWit_all hNσ hNoPos) fun env cΔ ub hcΔ hub htypeΔ ↦ ?_
    rw [B.iInterp_all_noNegWit hNσ A env]; intro x hrel
    exact (congrArg (fun p ↦ B.iInterp A (x, env) p ub.splitRight)
      (tupleVal_subsingleton_of_nil hNoPos _ _)).mp (hValid (x, env) _ ub.splitRight
        (tupleMem_cast (D := D) (B.typeCtxPosTypes_cons σ Δ).symm
          ((D.tupleMem_append _ _).mpr ⟨D.tupleMem_splitLeft hub, hcΔ⟩))
        (D.tupleMem_splitRight hub) (B.typeCtxInterpNoNeg_cons_append hNσ hNΔ hrel htypeΔ))

/-- Simplified Main Soundness conclusion when `Δ` has no negative witnesses and `Γ = []`. -/
theorem main_soundness_noNegWit {C : StarType W → Type c} {I : StarTargetInterp G C}
    {D : WitDomain I} {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsISoundBaseInterp I D Ax) {Δ : List (FiniteType L.Ground)}
    (hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ) {A : SrcFormula L Δ} (h : SeqDeriv Ax [] A) :
    ∃ (t : ClosedStarTermTuple C (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypes A))),
      ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ)) (d : TupleVal G (B.iNegTypes A)),
        D.tupleMem c → D.tupleMem d → B.typeCtxInterpNoNeg Δ env c →
        B.iInterp A env ((t.eval I).applyTuple c) d := by
  rcases (B.isIInterpretable_iff I D A).mp (B.isIInterpretable_of_seqDeriv hB h) with ⟨_, t, hqt⟩
  exact ⟨t, fun env c d hc hd htype ↦
    hqt env c d hc hd ((B.typeCtxInterp_iff_typeCtxInterpNoNeg hNoNeg env c _).mpr htype)⟩

/-- **Admissible universal rule** for types without negative witnesses. -/
theorem admissible_universal_rule_noNegWit {C : StarType W → Type c} {I : StarTargetInterp G C}
    {D : WitDomain I} {Δ Θ₁ Θ₂ : List (FiniteType L.Ground)}
    (hNoNegΔ : ∀ ρ ∈ Δ, B.TypeHasNoNegWit ρ) (hNoNeg₁ : ∀ σ ∈ Θ₁, B.TypeHasNoNegWit σ)
    (hNoNeg₂ : ∀ τ ∈ Θ₂, B.TypeHasNoNegWit τ)
    {Γ : List (SrcFormula L Δ)} (hNoNegΓ : ∀ φ ∈ Γ, B.HasNoNegIWit φ)
    {A : SrcFormula L (Θ₁ ++ Δ)} (hNoPosA : B.HasNoPosIWit A)
    {B' : SrcFormula L (Θ₂ ++ Δ)} (hNoPosB : B.HasNoPosIWit B')
    (hImp : ∀ (envΔ : SrcEnv M Δ) (a : TupleVal G (B.typeCtxPosTypes Δ)),
      D.tupleMem a → B.typeCtxInterpNoNeg Δ envΔ a →
      (∀ (env₁ : SrcEnv M Θ₁) (c : TupleVal G (B.typeCtxPosTypes Θ₁))
        (b : TupleVal G (B.iNegTypes A)), D.tupleMem c → D.tupleMem b →
        B.typeCtxInterpNoNeg Θ₁ env₁ c → B.iInterp A (SrcEnv.append env₁ envΔ)
          (cast (congrArg (TupleVal G) hNoPosA.symm) PUnit.unit) b) →
      (∀ (env₂ : SrcEnv M Θ₂) (e : TupleVal G (B.typeCtxPosTypes Θ₂))
        (d : TupleVal G (B.iNegTypes B')), D.tupleMem e → D.tupleMem d →
        B.typeCtxInterpNoNeg Θ₂ env₂ e → B.iInterp B' (SrcEnv.append env₂ envΔ)
          (cast (congrArg (TupleVal G) hNoPosB.symm) PUnit.unit) d))
    (hPrem : B.IsISequentWitnessed I D Γ (SrcFormula.forAllPrefix A)) :
    B.IsISequentWitnessed I D Γ (SrcFormula.forAllPrefix B') := by
  rcases hPrem with ⟨_, _, t₁, h₁⟩
  have hPA := B.hasNoPosIWit_forAllPrefix hNoNeg₁ hNoPosA
  have hPB := B.hasNoPosIWit_forAllPrefix hNoNeg₂ hNoPosB
  refine ⟨StarTermTuple.defaultTermTuple _, StarTermTuple.defaultTermTuple _,
    ClosedStarTermTuple.constTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ)
      (castTuple hPB.symm (.nil : ClosedStarTermTuple C [])), fun envΔ u a d hu ha hd hq hs ↦ ?_⟩
  have htypeΔ := (B.typeCtxInterp_iff_typeCtxInterpNoNeg hNoNegΔ envΔ a _).mp hq
  have hΓ := (B.iCtxInterp_iff_iCtxInterpNoNeg hNoNegΓ envΔ u _).mp hs
  have hA : ∀ dA, D.tupleMem dA → B.iInterp (SrcFormula.forAllPrefix A) envΔ
      (cast (congrArg (TupleVal G) hPA.symm) PUnit.unit) dA := fun dA hdA ↦
    (congrArg (fun p ↦ B.iInterp (SrcFormula.forAllPrefix A) envΔ p dA)
      (tupleVal_subsingleton_of_nil hPA _ _)).mp (h₁ envΔ u a dA hu ha hdA (htypeΔ _) (hΓ _))
  exact (congrArg (fun p ↦ B.iInterp (SrcFormula.forAllPrefix B') envΔ p d)
    (tupleVal_subsingleton_of_nil hPB _ _)).mp
    ((B.forall_iInterp_forAllPrefix_iff D hNoNeg₂ hNoPosB envΔ).mpr
      (hImp envΔ a ha htypeΔ ((B.forall_iInterp_forAllPrefix_iff D hNoNeg₁ hNoPosA envΔ).mp hA))
      d hd)

/-! ### Real-equality admissible rule instantiation -/

section RealEquality
variable {C : StarType W → Type c} (realSort : L.Ground) (realEqRel : L.Rel) (natWit : W)
variable (hArity : L.relArity realEqRel = [.ground realSort, .ground realSort])
variable (eReal : M.carrier (.ground realSort) ≃ ℝ) (eNat : G natWit ≃ ℕ)
variable (hPosRel : B.posTypes (.inl realEqRel) = [])
variable (hNegRel : B.negTypes (.inl realEqRel) = [.ground natWit])
variable (hRelInterp : ∀ (x y : M.carrier (.ground realSort)) (k : G natWit),
  B.relInterp (.inl realEqRel)
    (cast (congrArg (SrcTupleVal M.carrier) hArity.symm) (x, y, PUnit.unit))
    (cast (congrArg (TupleVal G) hPosRel.symm) PUnit.unit)
    (cast (congrArg (TupleVal G) hNegRel.symm) (k, PUnit.unit)) ↔
  |eReal x - eReal y| ≤ 1 / ((eNat k : ℝ) + 1))

private lemma eval_cast_binary_args {Δ : List (FiniteType L.Ground)}
    (t q : SrcTerm L Δ (.ground realSort)) (env : SrcEnv M Δ) :
    (cast (congrArg (SrcTermTuple L Δ) hArity.symm) (.cons t (.cons q .nil))).eval M env =
      cast (congrArg (SrcTupleVal M.carrier) hArity.symm)
        (t.eval M env, q.eval M env, PUnit.unit) :=
  (fun l (hl : l = [.ground realSort, .ground realSort]) ↦ (by subst hl; rfl :
    (cast (congrArg (SrcTermTuple L Δ) hl.symm) (.cons t (.cons q .nil))).eval M env =
      cast (congrArg (SrcTupleVal M.carrier) hl.symm)
        (t.eval M env, q.eval M env, PUnit.unit))) (L.relArity realEqRel) hArity

include eReal eNat hPosRel hNegRel hRelInterp

/-- `∀ x^ℝ ∀ y^ℝ (x ≡_ℝ y → x =_ℝ y)` is $\mathcal{I}$-interpretable under approximate real
equality `|x - y| ≤ 1 / (k + 1)`. -/
theorem real_eq_imp_approxEq_isIInterpretable (I : StarTargetInterp G C) (D : WitDomain I)
    (hNegReal : B.TypeHasNoNegWit (.ground realSort)) :
    let Δ : List (FiniteType L.Ground) := [.ground realSort, .ground realSort]
    let args : SrcTermTuple L Δ (L.relArity realEqRel) :=
      cast (congrArg (SrcTermTuple L Δ) hArity.symm)
        (.cons (.var .here) (.cons (.var (.there .here)) .nil))
    B.IsIInterpretable I D (SrcFormula.forAllList
      (.imp (.eq (.var .here) (.var (.there .here))) (.rel realEqRel args))) := by
  intro Δ args
  have hNoNeg : ∀ σ ∈ Δ, B.TypeHasNoNegWit σ := fun σ hσ ↦ by
    rcases List.mem_cons.mp hσ with rfl | hσ'; · exact hNegReal
    rcases List.mem_cons.mp hσ' with rfl | hσ''; · exact hNegReal
    exact nomatch hσ''
  have hNoPos : B.HasNoPosIWit
      (.imp (.eq (.var .here) (.var (.there .here))) (.rel realEqRel args)) := by
    rw [hasNoPosIWit_iff, B.iPosTypes_imp, B.iPosTypes_rel, B.iNegTypes_eq, hPosRel]; simp
  refine B.isIInterpretable_allList_of_noNegWit_noPosWit I D _ hNoNeg hNoPos fun env _ b _ _ _ ↦
    (B.iInterp_imp _ _ env _ b).mpr fun hEq ↦ (B.iInterp_rel _ _ env _ _).mpr ?_
  have hxy : env.1 = env.2.1 := (B.iInterp_eq _ _ env _ _).mp (hEq PUnit.unit trivial)
  let bR : TupleVal G (B.negTypes (.inl realEqRel)) := b.splitRight
  rcases hkv : cast (congrArg (TupleVal G) hNegRel) bR with ⟨k, k0⟩; cases k0
  have hk_eq : bR = cast (congrArg (TupleVal G) hNegRel.symm) (k, PUnit.unit) := by
    rw [← hkv, cast_cast, cast_eq]
  let pL : TupleVal G (B.posTypes (.inl realEqRel)) :=
    (cast (congrArg (TupleVal G) hNoPos.symm) PUnit.unit).splitLeft.applyTuple b.splitLeft
  change B.relInterp (.inl realEqRel) (args.eval M env) pL bR
  rw [eval_cast_binary_args realSort realEqRel hArity (.var (.here : SrcVar Δ (.ground realSort)))
    (.var (.there .here)) env, tupleVal_subsingleton_of_nil hPosRel pL _, hk_eq]
  refine (hRelInterp env.1 env.2.1 k).mpr ?_; rw [hxy, sub_self, abs_zero]; positivity

/-- Admissible rule for approximate real equality (term form): `Γ ⊢ t =_ℝ q` implies
`Γ ⊢ t ≡_ℝ q`. -/
theorem admissible_real_approxEq_rule {I : StarTargetInterp G C} {D : WitDomain I}
    (hNatMem : ∀ k : G natWit, D.mem (.ground natWit) k)
    {Δ : List (FiniteType L.Ground)} (hNoNegΔ : ∀ ρ ∈ Δ, B.TypeHasNoNegWit ρ)
    {Γ : List (SrcFormula L Δ)} (hNoNegΓ : ∀ φ ∈ Γ, B.HasNoNegIWit φ)
    (t q : SrcTerm L Δ (.ground realSort))
    (hPrem : B.IsISequentWitnessed I D Γ
      (.rel realEqRel (cast (congrArg (SrcTermTuple L Δ) hArity.symm) (.cons t (.cons q .nil))))) :
    B.IsISequentWitnessed I D Γ (.eq t q) := by
  let args : SrcTermTuple L Δ (L.relArity realEqRel) :=
    cast (congrArg (SrcTermTuple L Δ) hArity.symm) (.cons t (.cons q .nil))
  refine B.admissible_universal_rule_noNegWit (Θ₁ := []) (Θ₂ := []) hNoNegΔ (fun _ h ↦ nomatch h)
    (fun _ h ↦ nomatch h) hNoNegΓ (A := .rel realEqRel args)
    ((hasNoPosIWit_iff _ _).mpr (by rw [B.iPosTypes_rel, hPosRel]))
    (B' := .eq t q) (B.iPosTypes_eq t q) (fun envΔ _ _ _ hA _ _ _ _ _ _ ↦
      (B.iInterp_eq t q envΔ _ _).mpr ?_) hPrem
  apply eReal.injective; apply real_eq_of_forall_abs_sub_le_inv_succ; intro k
  let b : TupleVal G (B.iNegTypes (.rel realEqRel args)) :=
    cast (congrArg (TupleVal G) hNegRel.symm) (eNat.symm k, PUnit.unit)
  have hres := (B.iInterp_rel realEqRel args envΔ _ b).mp (hA PUnit.unit PUnit.unit b trivial
    (tupleMem_cast (D := D) hNegRel.symm ⟨hNatMem (eNat.symm k), trivial⟩)
    ((B.typeCtxInterpNoNeg_nil _ _).mpr trivial))
  rw [eval_cast_binary_args realSort realEqRel hArity] at hres
  simpa only [Equiv.apply_symm_apply] using
    (hRelInterp (t.eval M envΔ) (q.eval M envΔ) (eNat.symm k)).mp
      ((congrArg (fun p ↦ B.relInterp (.inl realEqRel) _ p b)
        (tupleVal_subsingleton_of_nil hPosRel _ _)).mp hres)

/-- Admissible rule for approximate real equality (variable form `Γ ⊢ x =_ℝ y` to `Γ ⊢ x ≡_ℝ y`). -/
theorem admissible_real_approxEq_var_rule {I : StarTargetInterp G C} {D : WitDomain I}
    (hNatMem : ∀ k : G natWit, D.mem (.ground natWit) k)
    (hNegReal : B.TypeHasNoNegWit (.ground realSort))
    {Δ : List (FiniteType L.Ground)} (hNoNegΔ : ∀ ρ ∈ Δ, B.TypeHasNoNegWit ρ)
    {Γ : List (SrcFormula L (.ground realSort :: .ground realSort :: Δ))}
    (hNoNegΓ : ∀ φ ∈ Γ, B.HasNoNegIWit φ)
    (hPrem : B.IsISequentWitnessed I D Γ
      (.rel realEqRel (cast (congrArg (SrcTermTuple L (.ground realSort :: .ground realSort :: Δ))
        hArity.symm) (.cons (.var .here) (.cons (.var (.there .here)) .nil))))) :
    B.IsISequentWitnessed I D Γ (.eq (.var .here) (.var (.there .here))) :=
  B.admissible_real_approxEq_rule realSort realEqRel natWit hArity eReal eNat hPosRel
    hNegRel hRelInterp hNatMem
    (fun ρ hρ ↦ (List.mem_cons.mp hρ).elim (fun h ↦ h ▸ hNegReal) fun hρ₁ ↦
      (List.mem_cons.mp hρ₁).elim (fun h ↦ h ▸ hNegReal) (hNoNegΔ ρ))
    hNoNegΓ (.var .here) (.var (.there .here)) hPrem

end RealEquality
end NoNegWitRefinements
end BaseInterp
end FunctionalInterpretation
