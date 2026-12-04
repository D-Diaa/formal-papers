module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformInterpretation
import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformSequentRules

/-!
# Uniform Soundness Theorem for Intuitionistic Finite-Type Logic

This module proves the Uniform Soundness Theorem (Ferreira–Oliva, Theorem 2.9) for the
intuitionistic Gentzen sequent calculus over multi-sorted finite-type languages with respect to
the uniform functional interpretation ($\mathcal{U}$-interpretation) into witnessing star types:

- `FunctionalInterpretation.BaseInterp.uniform_soundness`: every sequent
  $\Gamma \vdash_{\mathrm{Ax}} A$ derivable from non-logical axioms $\mathrm{Ax}$ that are
  $\mathcal{U}$-interpretable under a base interpretation `B` in `(I, D)` is uniformly witnessed
  (`B.IsUSequentWitnessed I D Γ A`) by closed star-calculus term tuples `s` and `t`.
- `FunctionalInterpretation.BaseInterp.isUInterpretable_of_seqDeriv`: every formula
  $A(\boldsymbol{x})$ derivable with empty antecedent context (`SeqDeriv Ax [] A`) under a sound
  base interpretation is $\mathcal{U}$-interpretable in `(I, D)`, even when $A(\boldsymbol{x})$
  contains free variables.

## Main declarations

- `FunctionalInterpretation.BaseInterp.uniform_soundness`
- `FunctionalInterpretation.BaseInterp.isUInterpretable_of_seqDeriv`
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w z a b c

namespace BaseInterp

section UniformSoundness

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

private theorem witness_allL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    {A : SrcFormula L (σ :: Δ)} {B_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (r : SrcTerm L Δ σ)
    (ih : B.IsUSequentWitnessed I D (A.subst0 r :: Γ) B_f) :
    B.IsUSequentWitnessed I D (.all σ A :: Γ) B_f := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hP : B.uCtxPosTypes (A.subst0 r :: Γ) = B.uCtxPosTypes (.all σ A :: Γ) := by
    simp [B.posTypesF_subst0]
  have hN :
      starTuple (B.uCtxNegTypes (A.subst0 r :: Γ)) =
        starTuple (B.uCtxNegTypes (.all σ A :: Γ)) := by
    simp [B.negTypesF_subst0]
  let s := castFun (congrArg (· ++ B.negTypesF B_f) hP) hN s₁
  let t := castFun hP rfl t₁
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p' := tCast G hP.symm p
  have hp' : D.tupleMem p' := tupleMem_cast hP.symm hp
  have hs_eval :
      ((s.eval I).applyTuple (p.append d)) =
        tCast G hN ((s₁.eval I).applyTuple (p'.append d)) := by
    simp only [s, p', applyTuple_eval_castFun, tCast_append_left hP]
  let S₁ := (s₁.eval I).applyTuple (p'.append d)
  let S₁_sp := tCast G (B.starTuple_uCtxNegTypes_cons (A.subst0 r) Γ) S₁
  let S_sp := tCast G (B.starTuple_uCtxNegTypes_cons (.all σ A) Γ)
    ((s.eval I).applyTuple (p.append d))
  let p'_sp := tCast G (B.uCtxPosTypes_cons (A.subst0 r) Γ) p'
  let p_sp := tCast G (B.uCtxPosTypes_cons (.all σ A) Γ) p
  have hctx' : B.uCtxInterp (A.subst0 r :: Γ) env p' S₁ := by
    rw [B.uCtxInterp_cons'] at hctx ⊢
    have hp_sp_heq : HEq p'_sp p_sp :=
      (cast_heq _ _).trans ((cast_heq _ p).trans (cast_heq _ _).symm)
    have hPsub : B.posTypesF (A.subst0 r) = B.posTypesF (.all σ A) := B.posTypesF_subst0 A r
    have hNsub : B.negTypesF (A.subst0 r) = B.negTypesF (.all σ A) := B.negTypesF_subst0 A r
    have hpL : HEq p'_sp.splitLeft p_sp.splitLeft := splitLeft_heq_of_heq hPsub rfl hp_sp_heq
    have hpR : p'_sp.splitRight = p_sp.splitRight :=
      eq_of_heq (splitRight_heq_of_heq hPsub rfl hp_sp_heq)
    have hs_sp_heq : HEq S₁_sp S_sp :=
      (cast_heq _ S₁).trans ((cast_heq _ S₁).symm.trans
        ((heq_of_eq hs_eval).symm.trans (cast_heq _ _).symm))
    have hsL : HEq S₁_sp.splitLeft S_sp.splitLeft :=
      splitLeft_heq_of_heq (congrArg starTuple hNsub) rfl hs_sp_heq
    have hsR : S₁_sp.splitRight = S_sp.splitRight :=
      eq_of_heq (splitRight_heq_of_heq (congrArg starTuple hNsub) rfl hs_sp_heq)
    change (∀ q : TupleVal G (B.negTypesF (A.subst0 r)),
      q.mem S₁_sp.splitLeft → B.uInterp (A.subst0 r) env p'_sp.splitLeft q) ∧
      B.uCtxInterp Γ env p'_sp.splitRight S₁_sp.splitRight
    rw [hpR, hsR]
    refine ⟨fun q hq ↦ ?_, hctx.2⟩
    let q' : TupleVal G (B.negTypesF (.all σ A)) := tCast G hNsub q
    have hq_heq : HEq q q' := (cast_heq _ q).symm
    have hall := hctx.1 q' ((mem_heq_of_heq hNsub hq_heq hsL).mp hq)
    rw [B.uInterp_all'] at hall
    have hall_r := hall (r.eval M env)
    refine (B.uInterp_subst0 A r env p'_sp.splitLeft q).mpr ?_
    exact (B.uInterp_heq_iff rfl rfl
      (((cast_heq _ _).trans hpL).trans (cast_heq _ _).symm)
      (((cast_heq _ _).trans hq_heq).trans (cast_heq _ _).symm)).mpr hall_r
  have ht_eval : (t.eval I).applyTuple p = (t₁.eval I).applyTuple p' := by
    simp only [t, p', applyTuple_eval_castFun, tCast_rfl]
  rw [ht_eval]
  exact h₁ env p' d hp' hd hctx'

private theorem witness_allR (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    {A : SrcFormula L (σ :: Δ)} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (Γ.map (SrcFormula.weaken (σ := σ))) A) :
    B.IsUSequentWitnessed I D Γ (.all σ A) := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hP := B.uCtxPosTypes_map_weaken (σ := σ) Γ
  have hN :
      starTuple (B.uCtxNegTypes (Γ.map (SrcFormula.weaken (σ := σ)))) =
        starTuple (B.uCtxNegTypes Γ) :=
    congrArg starTuple (B.uCtxNegTypes_map_weaken (σ := σ) Γ)
  have hPA : B.posTypesF A = B.posTypesF (.all σ A) := (B.posTypesF_all σ A).symm
  have hNA : B.negTypesF A = B.negTypesF (.all σ A) := (B.negTypesF_all σ A).symm
  let s := castFun (congrArg₂ (· ++ ·) hP hNA) hN s₁
  let t := castFun hP hPA t₁
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  rw [B.uInterp_all']
  intro x
  let p' := tCast G hP.symm p
  let d' := tCast G hNA.symm d
  have hp' : D.tupleMem p' := tupleMem_cast hP.symm hp
  have hd' : D.tupleMem d' := tupleMem_cast hNA.symm hd
  have hs_eval :
      ((s.eval I).applyTuple (p.append d)) =
        tCast G hN ((s₁.eval I).applyTuple (p'.append d')) := by
    simp only [s, p', d', applyTuple_eval_castFun, tCast_append_both hP hNA]
  have hctx' :
      B.uCtxInterp (Γ.map (SrcFormula.weaken (σ := σ))) ((x, env) : SrcEnv M (σ :: Δ)) p'
        ((s₁.eval I).applyTuple (p'.append d')) :=
    (B.uCtxInterp_map_weaken_heq Γ x env p' p (cast_heq _ p)
      _ ((s.eval I).applyTuple (p.append d)) (hs_eval ▸ (cast_heq _ _).symm)).mpr hctx
  have ht_eval :
      tCast G (B.posTypesF_all σ A) ((t.eval I).applyTuple p) = (t₁.eval I).applyTuple p' := by
    simp only [t, p', applyTuple_eval_castFun, tCast_tCast, tCast_rfl]
  rw [ht_eval]
  exact h₁ ((x, env) : SrcEnv M (σ :: Δ)) p' d' hp' hd' hctx'

private theorem witness_exL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    {A : SrcFormula L (σ :: Δ)} {B_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (A :: Γ.map (SrcFormula.weaken (σ := σ)))
      (B_f.weaken (σ := σ))) :
    B.IsUSequentWitnessed I D (.ex σ A :: Γ) B_f := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hP_ctx :
      B.uCtxPosTypes (A :: Γ.map (SrcFormula.weaken (σ := σ))) =
        B.uCtxPosTypes (.ex σ A :: Γ) := by
    simp [B.uCtxPosTypes_map_weaken]
  have hPB : B.posTypesF (B_f.weaken (σ := σ)) = B.posTypesF B_f :=
    B.posTypesF_weaken (σ := σ) B_f
  have hNB : B.negTypesF (B_f.weaken (σ := σ)) = B.negTypesF B_f :=
    B.negTypesF_weaken (σ := σ) B_f
  let t := castFun hP_ctx hPB t₁
  let v_all := StarTermTuple.varsRevPrefix (C := C)
    (B.uCtxPosTypes (A :: Γ.map (SrcFormula.weaken (σ := σ))) ++
      B.negTypesF (B_f.weaken (σ := σ))) []
  let s₁_c := castTuple
    (B.starTuple_uCtxNegTypes_cons A (Γ.map (SrcFormula.weaken (σ := σ))))
    ((StarTermTuple.ofClosed s₁).applyTermTuple v_all)
  have hN_eq :
      starTuple (starTuple (B.negTypesF A)) ++
        starTuple (B.uCtxNegTypes (Γ.map (SrcFormula.weaken (σ := σ)))) =
      starTuple (B.uCtxNegTypes (.ex σ A :: Γ)) := by
    rw [B.starTuple_uCtxNegTypes_cons, B.negTypesF_ex, B.uCtxNegTypes_map_weaken]
  let s := castFun (congrArg₂ (· ++ ·) hP_ctx hNB) hN_eq
    (closedLams (s₁_c.splitLeft.singletonTermTuple.append s₁_c.splitRight))
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p' := tCast G hP_ctx.symm p
  let d' := tCast G hNB.symm d
  have hp' : D.tupleMem p' := tupleMem_cast hP_ctx.symm hp
  have hd' : D.tupleMem d' := tupleMem_cast hNB.symm hd
  let p'_sp := tCast G (B.uCtxPosTypes_cons A (Γ.map (SrcFormula.weaken (σ := σ)))) p'
  let p_sp := tCast G (B.uCtxPosTypes_cons (.ex σ A) Γ) p
  have hp_sp_heq : HEq p'_sp p_sp :=
    (cast_heq _ _).trans ((cast_heq _ p).trans (cast_heq _ _).symm)
  have hpR_heq : HEq p'_sp.splitRight p_sp.splitRight :=
    splitRight_heq_of_heq (B.posTypesF_ex σ A).symm
      (B.uCtxPosTypes_map_weaken (σ := σ) Γ) hp_sp_heq
  let S₁_all := (s₁.eval I).applyTuple (p'.append d')
  let S₁_c := tCast G
    (B.starTuple_uCtxNegTypes_cons A (Γ.map (SrcFormula.weaken (σ := σ)))) S₁_all
  have hs_eval :
      ((s.eval I).applyTuple (p.append d)) =
        tCast G hN_eq (S₁_c.splitLeft.singletonTuple.append S₁_c.splitRight) := by
    simp only [s, s₁_c, S₁_all, S₁_c, v_all, p', d', applyTuple_eval_castFun,
      tCast_append_both hP_ctx hNB, applyTuple_eval_closedLams, StarTermTuple.eval_append,
      StarTermTuple.eval_singletonTermTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight, eval_castTuple, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_ofClosed, StarTermTuple.eval_varsRevPrefix]
  have hctx' :
      B.uCtxInterp (.ex σ A :: Γ) env
        (tCast G (B.uCtxPosTypes_cons (.ex σ A) Γ).symm
          ((tCast G (B.posTypesF_ex σ A).symm p'_sp.splitLeft).append p_sp.splitRight))
        (tCast G (B.starTuple_uCtxNegTypes_cons (.ex σ A) Γ).symm
          ((tCast G (congrArg starTuple (B.negTypesF_ex σ A).symm)
            S₁_c.splitLeft.singletonTuple).append
            (tCast G (congrArg starTuple (B.uCtxNegTypes_map_weaken (σ := σ) Γ))
              S₁_c.splitRight))) := by
    refine (B.uCtxInterp_heq_iff rfl rfl ?_ ?_).mp hctx
    · have hp_sp_eq : p'_sp = p'_sp.splitLeft.append p'_sp.splitRight :=
        (TupleVal.append_splitLeft_splitRight p'_sp).symm
      refine (cast_heq _ p).symm.trans ((cast_heq _ _).symm.trans ((heq_of_eq hp_sp_eq).trans ?_))
      exact (append_heq (B.posTypesF_ex σ A).symm (B.uCtxPosTypes_map_weaken (σ := σ) Γ)
        (cast_heq _ _).symm hpR_heq).trans (cast_heq _ _).symm
    · rw [hs_eval]
      refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
      exact append_heq (congrArg starTuple (B.negTypesF_ex σ A).symm)
        (congrArg starTuple (B.uCtxNegTypes_map_weaken (σ := σ) Γ))
        (cast_heq _ _).symm (cast_heq _ _).symm
  obtain ⟨h_ex, hΓ⟩ := B.uCtxInterp_cons_elim_append hctx'
  let q_sing : TupleVal G (B.negTypesF (.ex σ A)) :=
    tCast G (B.negTypesF_ex σ A).symm S₁_c.splitLeft
  have hq_mem : q_sing.mem
      (tCast G (congrArg starTuple (B.negTypesF_ex σ A).symm) S₁_c.splitLeft.singletonTuple) :=
    (mem_heq_of_heq (B.negTypesF_ex σ A).symm (cast_heq _ _).symm (cast_heq _ _).symm).mp
      ((TupleVal.mem_singletonTuple S₁_c.splitLeft S₁_c.splitLeft).mpr rfl)
  have hex_app := h_ex q_sing hq_mem
  rw [B.uInterp_ex', tCast_tCast, tCast_rfl, tCast_tCast, tCast_rfl] at hex_app
  obtain ⟨x, hx⟩ := hex_app
  have hAΓ :
      B.uCtxInterp (A :: Γ.map (SrcFormula.weaken (σ := σ)))
        ((x, env) : SrcEnv M (σ :: Δ)) p' S₁_all := by
    rw [eq_tCast_symm_split
      (B.starTuple_uCtxNegTypes_cons A (Γ.map (SrcFormula.weaken (σ := σ)))) S₁_all]
    refine B.uCtxInterp_cons_mk hx ?_
    exact (B.uCtxInterp_map_weaken_heq Γ x env p'_sp.splitRight p_sp.splitRight
      hpR_heq S₁_c.splitRight _ (cast_heq _ _).symm).mpr hΓ
  have hB_wk := h₁ ((x, env) : SrcEnv M (σ :: Δ)) p' d' hp' hd' hAΓ
  have ht_eval : (t.eval I).applyTuple p = tCast G hPB ((t₁.eval I).applyTuple p') := by
    simp only [t, p', applyTuple_eval_castFun]
  rw [ht_eval]
  have hres :=
    (B.uInterp_weaken (σ := σ) B_f x env ((t₁.eval I).applyTuple p') d').mp hB_wk
  rw [cast_eq_tCast (B.posTypesF_weaken (σ := σ) B_f),
    cast_eq_tCast (B.negTypesF_weaken (σ := σ) B_f)] at hres
  have hd_id : tCast G hNB d' = d := (tCast_tCast _ _ _).trans (tCast_rfl _ _)
  rwa [hd_id] at hres

private theorem witness_exR (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    {A : SrcFormula L (σ :: Δ)} {Γ : List (SrcFormula L Δ)}
    (r : SrcTerm L Δ σ)
    (ih : B.IsUSequentWitnessed I D Γ (A.subst0 r)) :
    B.IsUSequentWitnessed I D Γ (.ex σ A) := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hPA : B.posTypesF (A.subst0 r) = B.posTypesF (.ex σ A) :=
    (B.posTypesF_subst0 A r).trans (B.posTypesF_ex σ A).symm
  have hNA : B.negTypesF (A.subst0 r) = B.negTypesF A := B.negTypesF_subst0 A r
  have hN_ex : starTuple (B.negTypesF A) = B.negTypesF (.ex σ A) := (B.negTypesF_ex σ A).symm
  let t := castFun rfl hPA t₁
  let Θ₁ := (B.uCtxPosTypes Γ ++ starTuple (B.negTypesF A)).reverseAux []
  let vp := StarTermTuple.varsRevSplitLeft (C := C)
    (B.uCtxPosTypes Γ) (starTuple (B.negTypesF A)) []
  let vF := StarTermTuple.varsRevSplitRight (C := C)
    (B.uCtxPosTypes Γ) (starTuple (B.negTypesF A)) []
  let vf := StarTermTuple.varsRevPrefix (C := C) (B.negTypesF A) Θ₁
  let fn_s₁ := StarTermTuple.lamsTuple
    ((StarTermTuple.ofClosed s₁).applyTermTuple
      ((vp.weakenRev (B.negTypesF A)).append (castTuple hNA.symm vf)))
  let s := castFun (congrArg (B.uCtxPosTypes Γ ++ ·) hN_ex) rfl
    (closedLams (vF.biUnionTermTuple fn_s₁))
  refine ⟨s, t, fun env p F hp hF hctx ↦ ?_⟩
  rw [B.uInterp_ex']
  let F_sp := tCast G (B.negTypesF_ex σ A) F
  let env₁ : TupleVal G ((B.uCtxPosTypes Γ ++ starTuple (B.negTypesF A)).reverseAux []) :=
    (p.append F_sp).appendRev (nilTuple G)
  let fnVal := fn_s₁.eval I env₁
  have hs_eval : ((s.eval I).applyTuple (p.append F)) = F_sp.biUnionTuple fnVal := by
    simp only [s, fnVal, env₁, F_sp, vF, applyTuple_eval_castFun, tCast_rfl,
      tCast_append_right hN_ex, applyTuple_eval_closedLams, StarTermTuple.eval_biUnionTermTuple,
      StarTermTuple.eval_varsRevSplitRight]
  refine ⟨r.eval M env, fun f hf ↦ ?_⟩
  have hf_mem : D.tupleMem f := WitDomain.tupleMem_of_mem (tupleMem_cast (B.negTypesF_ex σ A) hF) hf
  let f' := tCast G hNA.symm f
  have hf'_mem : D.tupleMem f' := tupleMem_cast hNA.symm hf_mem
  have hfn_f : fnVal.applyTuple f = (s₁.eval I).applyTuple (p.append f') := by
    simp only [fnVal, fn_s₁, env₁, f', vf, vp, Θ₁, StarTermTuple.eval_lamsTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed, StarTermTuple.eval_append,
      StarTermTuple.eval_weakenRev, eval_castTuple, StarTermTuple.eval_varsRevPrefix,
      StarTermTuple.eval_varsRevSplitLeft]
  have hΓ_f : B.uCtxInterp Γ env p ((s₁.eval I).applyTuple (p.append f')) := by
    refine B.uCtxInterp_mono (fun q hq ↦ ?_) hctx
    rw [← hfn_f] at hq
    rw [hs_eval]
    exact TupleVal.mem_biUnionTuple_of_mem hf hq
  have hsubst := h₁ env p f' hp hf'_mem hΓ_f
  have ht_eval :
      tCast G (B.posTypesF_ex σ A) ((t.eval I).applyTuple p) =
        tCast G (B.posTypesF_subst0 A r) ((t₁.eval I).applyTuple p) := by
    simp only [t, applyTuple_eval_castFun, tCast_rfl, tCast_tCast]
  rw [ht_eval]
  have hres := (B.uInterp_subst0 A r env ((t₁.eval I).applyTuple p) f').mp hsubst
  rw [cast_eq_tCast (B.posTypesF_subst0 A r), cast_eq_tCast (B.negTypesF_subst0 A r)] at hres
  have hf_id : tCast G hNA f' = f := (tCast_tCast _ _ _).trans (tCast_rfl _ _)
  rwa [hf_id] at hres

private theorem witness_eqRefl (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (r : SrcTerm L Δ σ) :
    B.IsUSequentWitnessed I D [] (.eq r r) :=
  ⟨StarTermTuple.nil, StarTermTuple.nil, fun _ _ _ _ _ _ ↦ rfl⟩

private theorem witness_eqSubst (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (φ : SrcFormula L (σ :: Δ)) (r u : SrcTerm L Δ σ) :
    B.IsUSequentWitnessed I D [φ.subst0 r, SrcFormula.eq r u] (φ.subst0 u) := by
  have hP : B.posTypesF (φ.subst0 r) = B.posTypesF (φ.subst0 u) :=
    (B.posTypesF_subst0 φ r).trans (B.posTypesF_subst0 φ u).symm
  have hN : B.negTypesF (φ.subst0 u) = B.negTypesF (φ.subst0 r) :=
    (B.negTypesF_subst0 φ u).trans (B.negTypesF_subst0 φ r).symm
  have hP_ctx :
      B.posTypesF (φ.subst0 r) ++ B.uCtxPosTypes [SrcFormula.eq r u] =
        B.uCtxPosTypes [φ.subst0 r, SrcFormula.eq r u] :=
    (B.uCtxPosTypes_cons (φ.subst0 r) [SrcFormula.eq r u]).symm
  let t₀ := ClosedStarTermTuple.projLeftTuple (C := C)
    (B.posTypesF (φ.subst0 r)) (B.uCtxPosTypes [SrcFormula.eq r u])
  let t := castFun hP_ctx hP t₀
  let vd := StarTermTuple.varsRevSplitRight (C := C)
    (B.uCtxPosTypes [φ.subst0 r, SrcFormula.eq r u]) (B.negTypesF (φ.subst0 u)) []
  let nilT : StarTermTuple C
      ((B.uCtxPosTypes [φ.subst0 r, SrcFormula.eq r u] ++ B.negTypesF (φ.subst0 u)).reverseAux [])
      (starTuple (B.uCtxNegTypes [SrcFormula.eq r u])) := StarTermTuple.nil
  let s₀ := closedLams ((castTuple hN vd).singletonTermTuple.append nilT)
  let s := castFun rfl (B.starTuple_uCtxNegTypes_cons (φ.subst0 r) [SrcFormula.eq r u]).symm s₀
  refine ⟨s, t, fun env p d _ _ hctx ↦ ?_⟩
  let d' := tCast G hN d
  let nilStar : TupleVal G (starTuple (B.uCtxNegTypes [SrcFormula.eq r u])) := nilTuple G
  have hs_eval :
      ((s.eval I).applyTuple (p.append d)) =
        tCast G (B.starTuple_uCtxNegTypes_cons (φ.subst0 r) [SrcFormula.eq r u]).symm
          (d'.singletonTuple.append nilStar) := by
    simp only [s, s₀, d', vd, applyTuple_eval_castFun, tCast_rfl,
      applyTuple_eval_closedLams, StarTermTuple.eval_append, StarTermTuple.eval_singletonTermTuple,
      eval_castTuple, StarTermTuple.eval_varsRevSplitRight]
    rfl
  rw [hs_eval] at hctx
  obtain ⟨hφr_all, hru_all⟩ := B.uCtxInterp_cons_elim hctx
  let p_sp := tCast G (B.uCtxPosTypes_cons (φ.subst0 r) [SrcFormula.eq r u]) p
  have hφr : B.uInterp (φ.subst0 r) env p_sp.splitLeft d' :=
    hφr_all d' ((TupleVal.mem_singletonTuple d' d').mpr rfl)
  rw [B.uCtxInterp_cons'] at hru_all
  have hru : r.eval M env = u.eval M env := hru_all.1 (nilTuple G) trivial
  have hφ_at_r := (B.uInterp_subst0 φ r env p_sp.splitLeft d').mp hφr
  rw [cast_eq_tCast (B.posTypesF_subst0 φ r),
    cast_eq_tCast (B.negTypesF_subst0 φ r), hru] at hφ_at_r
  have ht_eval : (t.eval I).applyTuple p = tCast G hP p_sp.splitLeft := by
    dsimp only [t, t₀]
    rw [applyTuple_eval_castFun]
    congr 1
    change (ClosedStarTermTuple.eval I
      (ClosedStarTermTuple.projLeftTuple (B.posTypesF (φ.subst0 r))
        (B.uCtxPosTypes [SrcFormula.eq r u]))).applyTuple p_sp = p_sp.splitLeft
    conv_lhs => rw [(TupleVal.append_splitLeft_splitRight p_sp).symm]
    exact ClosedStarTermTuple.eval_projLeftTuple I
      (B.posTypesF (φ.subst0 r)) (B.uCtxPosTypes [SrcFormula.eq r u]) _ _
  rw [ht_eval]
  refine (B.uInterp_subst0 φ u env (tCast G hP p_sp.splitLeft) d).mpr ?_
  rw [cast_eq_tCast (B.posTypesF_subst0 φ u), cast_eq_tCast (B.negTypesF_subst0 φ u)]
  have hp_id :
      tCast G (B.posTypesF_subst0 φ u) (tCast G hP p_sp.splitLeft) =
        tCast G (B.posTypesF_subst0 φ r) p_sp.splitLeft := tCast_tCast _ _ _
  have hd_id :
      tCast G (B.negTypesF_subst0 φ u) d =
        tCast G (B.negTypesF_subst0 φ r) d' := (tCast_tCast _ _ d).symm
  rwa [hp_id, hd_id]

private theorem witness_combKAx (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {ρ σ : FiniteType L.Ground}
    (r : SrcTerm L Δ ρ) (u : SrcTerm L Δ σ) :
    B.IsUSequentWitnessed I D [] (.eq (.app (.app .combK r) u) r) := by
  refine ⟨StarTermTuple.nil, StarTermTuple.nil, fun env _ _ _ _ _ ↦ ?_⟩
  change ((SrcTerm.combK.app r).app u).eval M env = r.eval M env
  simp

private theorem witness_combSAx (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {ρ σ γ : FiniteType L.Ground}
    (f : SrcTerm L Δ (.arrow γ (.arrow σ ρ)))
    (g : SrcTerm L Δ (.arrow γ σ)) (x : SrcTerm L Δ γ) :
    B.IsUSequentWitnessed I D []
      (.eq (.app (.app (.app .combS f) g) x) (.app (.app f x) (.app g x))) := by
  refine ⟨StarTermTuple.nil, StarTermTuple.nil, fun env _ _ _ _ _ ↦ ?_⟩
  change (((SrcTerm.combS.app f).app g).app x).eval M env = ((f.app x).app (g.app x)).eval M env
  simp

/-! ### Uniform Soundness Theorem and Closed/Open Interpretability Corollary -/

/-- **Uniform Soundness Theorem** (Ferreira–Oliva, Theorem 2.9): if `B` is a sound base
interpretation for the non-logical axioms `Ax` in `(I, D)`, then every intuitionistic Gentzen
sequent derivation `SeqDeriv Ax Γ A` is uniformly witnessed by closed star-calculus term tuples
`s` and `t`. -/
theorem uniform_soundness (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsSoundBaseInterp I D Ax)
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {A : SrcFormula L Δ}
    (hderiv : SeqDeriv Ax Γ A) :
    B.IsUSequentWitnessed I D Γ A := by
  induction hderiv with
  | ax hφ => exact B.witness_ax hB hφ
  | id φ => exact B.witness_id φ
  | weakL _ ih => exact B.witness_weakL ih
  | contrL _ ih => exact B.witness_contrL ih
  | exchL _ ih => exact B.witness_exchL ih
  | cut _ _ ih₁ ih₂ => exact B.witness_cut ih₁ ih₂
  | botL => exact B.witness_botL _
  | andL₁ _ ih => exact B.witness_andL₁ ih
  | andL₂ _ ih => exact B.witness_andL₂ ih
  | andR _ _ ih₁ ih₂ => exact B.witness_andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ => exact B.witness_impL ih₁ ih₂
  | impR _ ih => exact B.witness_impR ih
  | allL r _ ih => exact B.witness_allL r ih
  | allR _ ih => exact B.witness_allR ih
  | exL _ ih => exact B.witness_exL ih
  | exR r _ ih => exact B.witness_exR r ih
  | eqRefl r => exact B.witness_eqRefl r
  | eqSubst φ _ r u => exact B.witness_eqSubst φ r u
  | combKAx r u => exact B.witness_combKAx r u
  | combSAx f g x => exact B.witness_combSAx f g x

/-- Every formula `A` (possibly containing free variables) derivable with empty antecedent context
under a sound base interpretation is $\mathcal{U}$-interpretable in `(I, D)`. -/
theorem isUInterpretable_of_seqDeriv (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsSoundBaseInterp I D Ax)
    {Δ : List (FiniteType L.Ground)} {A : SrcFormula L Δ}
    (hderiv : SeqDeriv Ax [] A) :
    B.IsUInterpretable I D A :=
  B.isUInterpretable_of_sequentWitnessed_nil (B.uniform_soundness hB hderiv)

end UniformSoundness

end BaseInterp

end FunctionalInterpretation
