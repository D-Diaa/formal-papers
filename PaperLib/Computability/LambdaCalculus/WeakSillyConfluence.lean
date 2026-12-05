module

public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus

/-!
# Diamond Properties and Local Confluence for the Weak Silly Calculus

This module establishes the foundational confluence properties of the weak silly linear
substitution calculus (`StepWeakMult`, `StepWeakExp`, and `StepWeakGCVal`):

1. **Diamond properties**: `RootMult.unique`, `RootGCVal.unique`, `isDiamond_stepWeakMult`,
   and `isDiamond_stepWeakGCVal`.
2. **Local confluence of weak exponential steps**: via multi-hole weak contexts `MultiWeakCtx`,
   `esub_multiWeakCtx_stepWeakExp`, and `multiWeakCtx_stepWeakExp`, establishing
   `isLocallyConfluent_stepWeakExp`.
3. **Substitution-context inversion helpers**: `subCtx_plug_eq_weakCtx_plug_var` and
   `subCtx_plug_stepWeakExp_inv` for analyzing weak exponential and variable-plugging
   interactions with substitution contexts.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace LinearSubstitutionCalculus

universe u

section
variable {V : Type u} [DecidableEq V] [Infinite V]

/-! ## Section 1: Uniqueness of Root Redexes and Diamond Properties -/

private lemma subCtx_fv_plug (L : SubCtx V) (t : Term V) :
    (L.plug t).fv = (t.fv \ L.capturedVars) ∪ L.fv := by
  induction L with
  | hole => simp
  | esub L x u ih =>
    simp only [SubCtx.plug_esub, Term.fv_esub, ih, SubCtx.capturedVars_esub, SubCtx.fv_esub]
    ext z
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    tauto

omit [Infinite V] in
private lemma disjoint_capturedVars_swapVar {L : SubCtx V} {S : Finset V} {x y : V}
    (hL : Disjoint L.capturedVars S) (hx : x ∉ S) (hy : y ∉ S) :
    Disjoint (L.swapVar x y).capturedVars S := by
  rw [SubCtx.capturedVars_swapVar, Finset.disjoint_left]
  intro w hw hwS
  rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
  have hne₁ : z ≠ x := fun h => by subst h; rw [Equiv.swap_apply_left] at hwS; exact hy hwS
  have hne₂ : z ≠ y := fun h => by subst h; rw [Equiv.swap_apply_right] at hwS; exact hx hwS
  rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂] at hwS
  exact Finset.disjoint_left.mp hL hz hwS

private lemma subCtx_plug_esub_eq_of_plug_lam_eq :
    ∀ (L₁ L₂ : SubCtx V) {x₁ x₂ : V} {t₁ t₂ u : Term V},
      Disjoint L₁.capturedVars u.fv →
      Disjoint L₂.capturedVars u.fv →
      L₁.plug (.lam x₁ t₁) = L₂.plug (.lam x₂ t₂) →
      L₁.plug (.esub t₁ x₁ u) = L₂.plug (.esub t₂ x₂ u)
  | .hole, .hole, _, _, _, _, _, _, _, h => by
      simp only [SubCtx.plug_hole] at h ⊢
      exact Term.esub_eq_esub_iff.mpr ⟨rfl, Term.lam_eq_lam_iff.mp h⟩
  | .hole, .esub L₂ y₂ v₂, _, _, _, _, _, _, _, h => by
      simp only [SubCtx.plug_hole, SubCtx.plug_esub] at h
      exact absurd h (Term.lam_ne_esub _ _ _ _ _)
  | .esub L₁ y₁ v₁, .hole, _, _, _, _, _, _, _, h => by
      simp only [SubCtx.plug_hole, SubCtx.plug_esub] at h
      exact absurd h (Term.esub_ne_lam _ _ _ _ _)
  | .esub L₁ y₁ v₁, .esub L₂ y₂ v₂, x₁, x₂, t₁, t₂, u, h₁, h₂, h => by
      simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at h₁ h₂
      simp only [SubCtx.plug_esub] at h ⊢
      rcases Term.esub_eq_esub_iff.mp h with ⟨rfl, ⟨rfl, heq⟩ | ⟨hne, hnot, heq⟩⟩
      · exact congrArg (fun s => Term.esub s y₁ v₁)
          (subCtx_plug_esub_eq_of_plug_lam_eq L₁ L₂ h₁.2 h₂.2 heq)
      · rw [← SubCtx.plug_swapVar, Term.swapVar_lam] at heq
        have h₂' := disjoint_capturedVars_swapVar h₂.2 h₂.1 h₁.1
        have ih := subCtx_plug_esub_eq_of_plug_lam_eq L₁ (L₂.swapVar y₂ y₁) h₁.2 h₂' heq
        have hu : u.swapVar y₂ y₁ = u := Term.swapVar_eq_self_of_notMem_fv h₂.1 h₁.1
        conv_rhs at ih => rw [← hu, ← Term.swapVar_esub, SubCtx.plug_swapVar]
        refine Term.esub_eq_esub_iff.mpr ⟨rfl, Or.inr ⟨hne, ?_, ih⟩⟩
        rw [subCtx_fv_plug] at hnot ⊢
        simp only [Term.fv_lam, Term.fv_esub, Finset.mem_union, Finset.mem_sdiff,
          not_or] at hnot ⊢
        refine ⟨?_, hnot.2⟩
        intro ⟨hmem, hncap⟩
        rcases hmem with hmem | hmem
        · exact hnot.1 ⟨hmem, hncap⟩
        · exact h₁.1 hmem

private lemma subCtx_plug_eq_of_plug_val_eq :
    ∀ (L₁ L₂ : SubCtx V) {v₁ v₂ t : Term V},
      v₁.IsValue → v₂.IsValue →
      Disjoint L₁.capturedVars t.fv →
      Disjoint L₂.capturedVars t.fv →
      L₁.plug v₁ = L₂.plug v₂ →
      L₁.plug t = L₂.plug t
  | .hole, .hole, _, _, _, _, _, _, _, _ => by simp
  | .hole, .esub L₂ y₂ w₂, v₁, _, _, hv₁, _, _, _, h => by
      rcases (Term.isValue_iff v₁).mp hv₁ with ⟨x₁, b₁, rfl⟩
      simp only [SubCtx.plug_hole, SubCtx.plug_esub] at h
      exact absurd h (Term.lam_ne_esub _ _ _ _ _)
  | .esub L₁ y₁ w₁, .hole, _, v₂, _, _, hv₂, _, _, h => by
      rcases (Term.isValue_iff v₂).mp hv₂ with ⟨x₂, b₂, rfl⟩
      simp only [SubCtx.plug_hole, SubCtx.plug_esub] at h
      exact absurd h (Term.esub_ne_lam _ _ _ _ _)
  | .esub L₁ y₁ w₁, .esub L₂ y₂ w₂, v₁, v₂, t, hv₁, hv₂, h₁, h₂, h => by
      simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at h₁ h₂
      simp only [SubCtx.plug_esub] at h ⊢
      rcases Term.esub_eq_esub_iff.mp h with ⟨rfl, ⟨rfl, heq⟩ | ⟨hne, hnot, heq⟩⟩
      · exact congrArg (fun s => Term.esub s y₁ w₁)
          (subCtx_plug_eq_of_plug_val_eq L₁ L₂ hv₁ hv₂ h₁.2 h₂.2 heq)
      · rw [← SubCtx.plug_swapVar] at heq
        have h₂' := disjoint_capturedVars_swapVar h₂.2 h₂.1 h₁.1
        have hv₂' : (v₂.swapVar y₂ y₁).IsValue := (Term.isValue_swapVar y₂ y₁ v₂).mpr hv₂
        have ih := subCtx_plug_eq_of_plug_val_eq L₁ (L₂.swapVar y₂ y₁) hv₁ hv₂' h₁.2 h₂' heq
        have ht : t.swapVar y₂ y₁ = t := Term.swapVar_eq_self_of_notMem_fv h₂.1 h₁.1
        conv_rhs at ih => rw [← ht, SubCtx.plug_swapVar]
        refine Term.esub_eq_esub_iff.mpr ⟨rfl, Or.inr ⟨hne, ?_, ih⟩⟩
        rw [subCtx_fv_plug] at hnot ⊢
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hnot ⊢
        exact ⟨fun ⟨hmem, _⟩ => h₁.1 hmem, hnot.2⟩

/-- Root multiplicative steps are deterministic: every multiplicative redex has a unique
contractum. -/
theorem RootMult.unique {r r₁ r₂ : Term V} (h₁ : RootMult r r₁) (h₂ : RootMult r r₂) :
    r₁ = r₂ := by
  rw [rootMult_iff] at h₁ h₂
  rcases h₁ with ⟨L₁, x₁, t₁, u₁, hd₁, hr₁, rfl⟩
  rcases h₂ with ⟨L₂, x₂, t₂, u₂, hd₂, hr₂, rfl⟩
  rw [hr₁] at hr₂
  rcases Term.app_inj.mp hr₂ with ⟨hL, rfl⟩
  exact subCtx_plug_esub_eq_of_plug_lam_eq L₁ L₂ hd₁ hd₂ hL

/-- Root garbage-collection-by-value steps are deterministic. -/
theorem RootGCVal.unique {r r₁ r₂ : Term V} (h₁ : RootGCVal r r₁) (h₂ : RootGCVal r r₂) :
    r₁ = r₂ := by
  rw [rootGCVal_iff] at h₁ h₂
  rcases h₁ with ⟨L₁, t₁, v₁, x₁, hv₁, hx₁, hd₁, hr₁, rfl⟩
  rcases h₂ with ⟨L₂, t₂, v₂, x₂, hv₂, hx₂, hd₂, hr₂, rfl⟩
  rw [hr₁] at hr₂
  rcases Term.esub_eq_esub_iff.mp hr₂ with ⟨hL, ⟨rfl, rfl⟩ | ⟨_, hnot, heq⟩⟩
  · exact subCtx_plug_eq_of_plug_val_eq L₁ L₂ hv₁ hv₂ hd₁ hd₂ hL
  · have ht : t₁ = t₂ := by
      rw [heq, Term.swapVar_eq_self_of_notMem_fv hx₂ hnot]
    subst ht
    exact subCtx_plug_eq_of_plug_val_eq L₁ L₂ hv₁ hv₂ hd₁ hd₂ hL

private lemma rootMult_not_var (x : V) (r' : Term V) : ¬ RootMult (.var x) r' := by
  intro h; rcases rootMult_iff.mp h with ⟨_, _, _, _, _, he, _⟩; exact Term.var_ne_app _ _ _ he

private lemma rootMult_not_lam (x : V) (t r' : Term V) : ¬ RootMult (.lam x t) r' := by
  intro h; rcases rootMult_iff.mp h with ⟨_, _, _, _, _, he, _⟩; exact Term.lam_ne_app _ _ _ _ he

private lemma rootGCVal_not_var (x : V) (r' : Term V) : ¬ RootGCVal (.var x) r' := by
  intro h; rcases rootGCVal_iff.mp h with ⟨_, _, _, _, _, _, _, he, _⟩
  exact Term.var_ne_esub _ _ _ _ he

private lemma rootGCVal_not_lam (x : V) (t r' : Term V) : ¬ RootGCVal (.lam x t) r' := by
  intro h; rcases rootGCVal_iff.mp h with ⟨_, _, _, _, _, _, _, he, _⟩
  exact Term.lam_ne_esub _ _ _ _ _ he

private lemma rootExp_not_var (x : V) (r' : Term V) : ¬ RootExp (fun _ => True) (.var x) r' := by
  intro h; rcases rootExp_iff.mp h with ⟨_, _, _, _, _, _, he, _⟩; exact Term.var_ne_esub _ _ _ _ he

private lemma rootExp_not_lam (x : V) (t r' : Term V) :
    ¬ RootExp (fun _ => True) (.lam x t) r' := by
  intro h; rcases rootExp_iff.mp h with ⟨_, _, _, _, _, _, he, _⟩
  exact Term.lam_ne_esub _ _ _ _ _ he

private lemma stepWeakMult_esub_iff {t u t' : Term V} {x : V} :
    StepWeakMult (.esub t x u) t' ↔
      (∃ t₁, StepWeakMult t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakMult u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakMult_iff, WeakClosure.esub_iff (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakMult_iff]
  refine ⟨fun h => h.elim (fun hr => ?_) id, Or.inr⟩
  rcases rootMult_iff.mp hr with ⟨_, _, _, _, _, heq, _⟩
  exact absurd heq.symm (Term.app_ne_esub _ _ _ _ _)

private lemma stepWeakGCVal_esub_iff {t u t' : Term V} {x : V} :
    StepWeakGCVal (.esub t x u) t' ↔
      RootGCVal (.esub t x u) t' ∨
      (∃ t₁, StepWeakGCVal t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakGCVal u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakGCVal_iff,
    WeakClosure.esub_iff (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakGCVal_iff]

private lemma subCtx_plug_stepWeakMult_inv (L : SubCtx V) {a b : Term V}
    (h : StepWeakMult (L.plug a) b) :
    (∃ a', StepWeakMult a a' ∧ b = L.plug a') ∨
    ∃ L' : SubCtx V, L'.capturedVars = L.capturedVars ∧ b = L'.plug a ∧
      ∀ s : Term V, StepWeakMult (L.plug s) (L'.plug s) := by
  induction L generalizing b with
  | hole => exact Or.inl ⟨b, by simpa using h, by simp⟩
  | esub L y w ih =>
    simp only [SubCtx.plug_esub] at h
    rcases stepWeakMult_esub_iff.mp h with ⟨a₁, ha, rfl⟩ | ⟨w₁, hw, rfl⟩
    · rcases ih ha with ⟨a', ha', rfl⟩ | ⟨L', hcap, rfl, hstep⟩
      · exact Or.inl ⟨a', ha', by rw [SubCtx.plug_esub]⟩
      · refine Or.inr ⟨.esub L' y w, by simp [hcap], by rw [SubCtx.plug_esub], fun s => ?_⟩
        rw [SubCtx.plug_esub, SubCtx.plug_esub]
        exact stepWeakMult_iff.mpr (WeakClosure.esubL y w (stepWeakMult_iff.mp (hstep s)))
    · refine Or.inr ⟨.esub L y w₁, by simp, by rw [SubCtx.plug_esub], fun s => ?_⟩
      rw [SubCtx.plug_esub, SubCtx.plug_esub]
      exact stepWeakMult_iff.mpr (WeakClosure.esubR (L.plug s) y (stepWeakMult_iff.mp hw))

private lemma subCtx_plug_stepWeakMult (L : SubCtx V) {v : Term V} (hv : v.IsValue)
    {b : Term V} (h : StepWeakMult (L.plug v) b) :
    ∃ L' : SubCtx V, L'.capturedVars = L.capturedVars ∧ b = L'.plug v ∧
      ∀ s : Term V, StepWeakMult (L.plug s) (L'.plug s) := by
  rcases subCtx_plug_stepWeakMult_inv L h with ⟨a', ha', _⟩ | hL'
  · rcases (Term.isValue_iff v).mp hv with ⟨x, t, rfl⟩
    exact absurd (stepWeakMult_iff.mp ha') (WeakClosure.not_lam rootMult_not_lam x t a')
  · exact hL'

private lemma subCtx_plug_stepWeakGCVal (L : SubCtx V) {v : Term V} (hv : v.IsValue)
    (S : Finset V) (hLS : Disjoint L.capturedVars S)
    {b : Term V} (h : StepWeakGCVal (L.plug v) b) :
    ∃ L' : SubCtx V, Disjoint L'.capturedVars S ∧ b = L'.plug v ∧
      ∀ s : Term V, s.fv ⊆ v.fv ∪ S → StepWeakGCVal (L.plug s) (L'.plug s) := by
  induction L generalizing b with
  | hole =>
    rw [SubCtx.plug_hole] at h
    rcases (Term.isValue_iff v).mp hv with ⟨x, t, rfl⟩
    exact absurd (stepWeakGCVal_iff.mp h) (WeakClosure.not_lam rootGCVal_not_lam x t b)
  | esub L y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hLS
    simp only [SubCtx.plug_esub] at h
    rcases stepWeakGCVal_esub_iff.mp h with hr | ⟨a₁, ha, rfl⟩ | ⟨w₁, hw, rfl⟩
    · rcases rootGCVal_iff.mp hr with ⟨K, t₀, v₀, y₀, hv₀, hy₀, hKt₀, heq, rfl⟩
      have ⟨hw, hyL, ht₀eq⟩ : w = K.plug v₀ ∧ y ∉ (L.plug v).fv ∧ L.plug v = t₀ := by
        rcases Term.esub_eq_esub_iff.mp heq with ⟨hw, ⟨rfl, rfl⟩ | ⟨_, hnot, ht₀⟩⟩
        · exact ⟨hw, hy₀, rfl⟩
        · have heq' : L.plug v = t₀ := by
            rw [ht₀, Term.swapVar_eq_self_of_notMem_fv hy₀ hnot]
          exact ⟨hw, heq' ▸ hnot, heq'⟩
      subst ht₀eq
      rcases SubCtx.exists_disjoint_plug (S ∪ (L.plug v).fv) K v₀ with ⟨K', π, hK'd, hK'eq⟩
      have hK'S : Disjoint K'.capturedVars S :=
        Finset.disjoint_of_subset_right Finset.subset_union_left hK'd
      have hK'Lv : Disjoint K'.capturedVars (L.plug v).fv :=
        Finset.disjoint_of_subset_right Finset.subset_union_right hK'd
      have hroot' : RootGCVal (.esub (L.plug v) y w) (K'.plug (L.plug v)) :=
        rootGCVal_iff.mpr ⟨K', L.plug v, v₀.perm π, y, (Term.isValue_perm π v₀).mpr hv₀,
          hyL, hK'Lv, by rw [hw, hK'eq], rfl⟩
      have hbeq : K.plug (L.plug v) = (K'.comp L).plug v := by
        rw [SubCtx.plug_comp]; exact RootGCVal.unique hr hroot'
      refine ⟨K'.comp L, by rw [SubCtx.capturedVars_comp]; exact
        Finset.disjoint_union_left.mpr ⟨hK'S, hLS.2⟩, hbeq, fun s hs => ?_⟩
      have hLs : (L.plug s).fv ⊆ (L.plug v).fv ∪ S := by
        intro z hz
        rw [subCtx_fv_plug] at hz ⊢
        simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
        rcases hz with ⟨hzs, hznc⟩ | hzL
        · rcases Finset.mem_union.mp (hs hzs) with hzv | hzS
          · exact Or.inl (Or.inl ⟨hzv, hznc⟩)
          · exact Or.inr hzS
        · exact Or.inl (Or.inr hzL)
      rw [SubCtx.plug_esub, SubCtx.plug_comp]
      refine stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
        ⟨K', L.plug s, v₀.perm π, y, (Term.isValue_perm π v₀).mpr hv₀, ?_, ?_,
          by rw [hw, hK'eq], rfl⟩))
      · intro hmem
        exact (Finset.mem_union.mp (hLs hmem)).elim hyL hLS.1
      · exact Finset.disjoint_of_subset_right hLs
          (Finset.disjoint_union_right.mpr ⟨hK'Lv, hK'S⟩)
    · rcases ih hLS.2 ha with ⟨L', hL'S, rfl, hstep⟩
      refine ⟨.esub L' y w, by rw [SubCtx.capturedVars_esub]; exact
        Finset.disjoint_insert_left.mpr ⟨hLS.1, hL'S⟩, by rw [SubCtx.plug_esub], fun s hs => ?_⟩
      rw [SubCtx.plug_esub, SubCtx.plug_esub]
      exact stepWeakGCVal_iff.mpr (WeakClosure.esubL y w (stepWeakGCVal_iff.mp (hstep s hs)))
    · refine ⟨.esub L y w₁, by rw [SubCtx.capturedVars_esub]; exact
        Finset.disjoint_insert_left.mpr hLS, by rw [SubCtx.plug_esub], fun s _ => ?_⟩
      rw [SubCtx.plug_esub, SubCtx.plug_esub]
      exact stepWeakGCVal_iff.mpr (WeakClosure.esubR (L.plug s) y (stepWeakGCVal_iff.mp hw))

omit [Infinite V] in
private lemma reflTransGen_weakClosure_plug {R : Term V → Term V → Prop} (W : WeakCtx V)
    {t t' : Term V} (h : Relation.ReflTransGen (WeakClosure R) t t') :
    Relation.ReflTransGen (WeakClosure R) (W.plug t) (W.plug t') :=
  h.lift W.plug (fun _ _ hr => WeakClosure.plug W hr)

omit [Infinite V] in
private lemma transGen_weakClosure_plug {R : Term V → Term V → Prop} (W : WeakCtx V)
    {t t' : Term V} (h : Relation.TransGen (WeakClosure R) t t') :
    Relation.TransGen (WeakClosure R) (W.plug t) (W.plug t') :=
  h.lift W.plug (fun _ _ hr => WeakClosure.plug W hr)

private lemma weakClosure_diamond_of_root {R : Term V → Term V → Prop}
    (hvar : ∀ x r', ¬ R (.var x) r') (hlam : ∀ x t r', ¬ R (.lam x t) r')
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv)
    (hroot : ∀ t t₁ t₂, R t t₁ → WeakClosure R t t₂ →
      t₁ = t₂ ∨ ∃ c, WeakClosure R t₁ c ∧ WeakClosure R t₂ c) :
    Relation.IsDiamond (WeakClosure R) := by
  rw [Relation.isDiamond_iff]
  intro t
  refine Term.induction (fun x b₁ b₂ h₁ => absurd h₁ (WeakClosure.not_var hvar x b₁))
    (fun x t _ b₁ b₂ h₁ => absurd h₁ (WeakClosure.not_lam hlam x t b₁))
    (fun t u iht ihu b₁ b₂ h₁ h₂ => ?_) (fun t x u iht ihu b₁ b₂ h₁ h₂ => ?_) t
  · rcases WeakClosure.app_iff.mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact hroot _ _ _ hr₁ h₂
    · rcases WeakClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact (hroot _ _ _ hr₂ h₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · exact (iht _ _ ht₁ ht₂).imp (fun h => by rw [h])
          fun ⟨c, hc₁, hc₂⟩ => ⟨.app c u, WeakClosure.appL u hc₁, WeakClosure.appL u hc₂⟩
      · exact Or.inr ⟨.app t₁ u₂, WeakClosure.appR t₁ hu₂, WeakClosure.appL u₂ ht₁⟩
    · rcases WeakClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact (hroot _ _ _ hr₂ h₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · exact Or.inr ⟨.app t₂ u₁, WeakClosure.appL u₁ ht₂, WeakClosure.appR t₂ hu₁⟩
      · exact (ihu _ _ hu₁ hu₂).imp (fun h => by rw [h])
          fun ⟨c, hc₁, hc₂⟩ => ⟨.app t c, WeakClosure.appR t hc₁, WeakClosure.appR t hc₂⟩
  · rcases (WeakClosure.esub_iff hperm hfv).mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact hroot _ _ _ hr₁ h₂
    · rcases (WeakClosure.esub_iff hperm hfv).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact (hroot _ _ _ hr₂ h₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · exact (iht _ _ ht₁ ht₂).imp (fun h => by rw [h])
          fun ⟨c, hc₁, hc₂⟩ => ⟨.esub c x u, WeakClosure.esubL x u hc₁, WeakClosure.esubL x u hc₂⟩
      · exact Or.inr ⟨.esub t₁ x u₂, WeakClosure.esubR t₁ x hu₂, WeakClosure.esubL x u₂ ht₁⟩
    · rcases (WeakClosure.esub_iff hperm hfv).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact (hroot _ _ _ hr₂ h₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · exact Or.inr ⟨.esub t₂ x u₁, WeakClosure.esubL x u₁ ht₂, WeakClosure.esubR t₂ x hu₁⟩
      · exact (ihu _ _ hu₁ hu₂).imp (fun h => by rw [h])
          fun ⟨c, hc₁, hc₂⟩ => ⟨.esub t x c, WeakClosure.esubR t x hc₁, WeakClosure.esubR t x hc₂⟩

private lemma weakClosure_commute_of_root {R₁ R₂ Q₁ Q₂ : Term V → Term V → Prop}
    (hvar₁ : ∀ x r', ¬ R₁ (.var x) r') (hlam₁ : ∀ x t r', ¬ R₁ (.lam x t) r')
    (hperm₁ : ∀ (π : Equiv.Perm V) r r', R₁ r r' → R₁ (r.perm π) (r'.perm π))
    (hfv₁ : ∀ r r', R₁ r r' → r'.fv ⊆ r.fv)
    (hperm₂ : ∀ (π : Equiv.Perm V) r r', R₂ r r' → R₂ (r.perm π) (r'.perm π))
    (hfv₂ : ∀ r r', R₂ r r' → r'.fv ⊆ r.fv)
    (hQ₁ : ∀ t t', WeakClosure R₁ t t' → Q₁ t t')
    (hQ₂ : ∀ t t', WeakClosure R₂ t t' → Q₂ t t')
    (hplug₁ : ∀ (W : WeakCtx V) t t', Q₁ t t' → Q₁ (W.plug t) (W.plug t'))
    (hplug₂ : ∀ (W : WeakCtx V) t t', Q₂ t t' → Q₂ (W.plug t) (W.plug t'))
    (hroot₁ : ∀ t t₁ t₂, R₁ t t₁ → WeakClosure R₂ t t₂ → ∃ c, Q₂ t₁ c ∧ Q₁ t₂ c)
    (hroot₂ : ∀ t t₁ t₂, WeakClosure R₁ t t₁ → R₂ t t₂ → ∃ c, Q₂ t₁ c ∧ Q₁ t₂ c) :
    ∀ t t₁ t₂, WeakClosure R₁ t t₁ → WeakClosure R₂ t t₂ → ∃ c, Q₂ t₁ c ∧ Q₁ t₂ c := by
  intro t
  refine Term.induction (fun x b₁ b₂ h₁ => absurd h₁ (WeakClosure.not_var hvar₁ x b₁))
    (fun x t _ b₁ b₂ h₁ => absurd h₁ (WeakClosure.not_lam hlam₁ x t b₁))
    (fun t u iht ihu b₁ b₂ h₁ h₂ => ?_) (fun t x u iht ihu b₁ b₂ h₁ h₂ => ?_) t
  · rcases WeakClosure.app_iff.mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact hroot₁ _ _ _ hr₁ h₂
    · rcases WeakClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₂ _ _ _ h₁ hr₂
      · rcases iht _ _ ht₁ ht₂ with ⟨c, hc₂, hc₁⟩
        exact ⟨.app c u, by simpa using hplug₂ (.appL .hole u) _ _ hc₂,
          by simpa using hplug₁ (.appL .hole u) _ _ hc₁⟩
      · exact ⟨.app t₁ u₂, hQ₂ _ _ (WeakClosure.appR t₁ hu₂), hQ₁ _ _ (WeakClosure.appL u₂ ht₁)⟩
    · rcases WeakClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₂ _ _ _ h₁ hr₂
      · exact ⟨.app t₂ u₁, hQ₂ _ _ (WeakClosure.appL u₁ ht₂), hQ₁ _ _ (WeakClosure.appR t₂ hu₁)⟩
      · rcases ihu _ _ hu₁ hu₂ with ⟨c, hc₂, hc₁⟩
        exact ⟨.app t c, by simpa using hplug₂ (.appR t .hole) _ _ hc₂,
          by simpa using hplug₁ (.appR t .hole) _ _ hc₁⟩
  · rcases (WeakClosure.esub_iff hperm₁ hfv₁).mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact hroot₁ _ _ _ hr₁ h₂
    · rcases (WeakClosure.esub_iff hperm₂ hfv₂).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₂ _ _ _ h₁ hr₂
      · rcases iht _ _ ht₁ ht₂ with ⟨c, hc₂, hc₁⟩
        exact ⟨.esub c x u, by simpa using hplug₂ (.esubL .hole x u) _ _ hc₂,
          by simpa using hplug₁ (.esubL .hole x u) _ _ hc₁⟩
      · exact ⟨.esub t₁ x u₂,
          hQ₂ _ _ (WeakClosure.esubR t₁ x hu₂), hQ₁ _ _ (WeakClosure.esubL x u₂ ht₁)⟩
    · rcases (WeakClosure.esub_iff hperm₂ hfv₂).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₂ _ _ _ h₁ hr₂
      · exact ⟨.esub t₂ x u₁,
          hQ₂ _ _ (WeakClosure.esubL x u₁ ht₂), hQ₁ _ _ (WeakClosure.esubR t₂ x hu₁)⟩
      · rcases ihu _ _ hu₁ hu₂ with ⟨c, hc₂, hc₁⟩
        exact ⟨.esub t x c, by simpa using hplug₂ (.esubR t x .hole) _ _ hc₂,
          by simpa using hplug₁ (.esubR t x .hole) _ _ hc₁⟩

private lemma weakClosure_postpone_of_root {R₁ R₂ Q₁ Q₂ : Term V → Term V → Prop}
    (hvar₂ : ∀ x r', ¬ R₂ (.var x) r') (hlam₂ : ∀ x t r', ¬ R₂ (.lam x t) r')
    (hperm₂ : ∀ (π : Equiv.Perm V) r r', R₂ r r' → R₂ (r.perm π) (r'.perm π))
    (hfv₂ : ∀ r r', R₂ r r' → r'.fv ⊆ r.fv)
    (hperm₁ : ∀ (π : Equiv.Perm V) r r', R₁ r r' → R₁ (r.perm π) (r'.perm π))
    (hfv₁ : ∀ r r', R₁ r r' → r'.fv ⊆ r.fv)
    (hQ₁ : ∀ t t', WeakClosure R₁ t t' → Q₁ t t')
    (hQ₂ : ∀ t t', WeakClosure R₂ t t' → Q₂ t t')
    (hplug₁ : ∀ (W : WeakCtx V) t t', Q₁ t t' → Q₁ (W.plug t) (W.plug t'))
    (hplug₂ : ∀ (W : WeakCtx V) t t', Q₂ t t' → Q₂ (W.plug t) (W.plug t'))
    (hroot₂ : ∀ t t' t'', R₂ t t' → WeakClosure R₁ t' t'' → ∃ t''', Q₁ t t''' ∧ Q₂ t''' t'')
    (hroot₁ : ∀ t t' t'', WeakClosure R₂ t t' → R₁ t' t'' → ∃ t''', Q₁ t t''' ∧ Q₂ t''' t'') :
    ∀ t t' t'', WeakClosure R₂ t t' → WeakClosure R₁ t' t'' → ∃ t''', Q₁ t t''' ∧ Q₂ t''' t'' := by
  intro t
  refine Term.induction (fun x b₁ b₂ h₁ => absurd h₁ (WeakClosure.not_var hvar₂ x b₁))
    (fun x t _ b₁ b₂ h₁ => absurd h₁ (WeakClosure.not_lam hlam₂ x t b₁))
    (fun t u iht ihu b₁ b₂ h₁ h₂ => ?_) (fun t x u iht ihu b₁ b₂ h₁ h₂ => ?_) t
  · rcases WeakClosure.app_iff.mp h₁ with hr₂ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact hroot₂ _ _ _ hr₂ h₂
    · rcases WeakClosure.app_iff.mp h₂ with hr₁ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₁ _ _ _ h₁ hr₁
      · rcases iht _ _ ht₁ ht₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.app c u, by simpa using hplug₁ (.appL .hole u) _ _ hc₁,
          by simpa using hplug₂ (.appL .hole u) _ _ hc₂⟩
      · exact ⟨.app t u₂, hQ₁ _ _ (WeakClosure.appR t hu₂), hQ₂ _ _ (WeakClosure.appL u₂ ht₁)⟩
    · rcases WeakClosure.app_iff.mp h₂ with hr₁ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₁ _ _ _ h₁ hr₁
      · exact ⟨.app t₂ u, hQ₁ _ _ (WeakClosure.appL u ht₂), hQ₂ _ _ (WeakClosure.appR t₂ hu₁)⟩
      · rcases ihu _ _ hu₁ hu₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.app t c, by simpa using hplug₁ (.appR t .hole) _ _ hc₁,
          by simpa using hplug₂ (.appR t .hole) _ _ hc₂⟩
  · rcases (WeakClosure.esub_iff hperm₂ hfv₂).mp h₁ with hr₂ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact hroot₂ _ _ _ hr₂ h₂
    · rcases (WeakClosure.esub_iff hperm₁ hfv₁).mp h₂ with hr₁ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₁ _ _ _ h₁ hr₁
      · rcases iht _ _ ht₁ ht₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub c x u, by simpa using hplug₁ (.esubL .hole x u) _ _ hc₁,
          by simpa using hplug₂ (.esubL .hole x u) _ _ hc₂⟩
      · exact ⟨.esub t x u₂,
          hQ₁ _ _ (WeakClosure.esubR t x hu₂), hQ₂ _ _ (WeakClosure.esubL x u₂ ht₁)⟩
    · rcases (WeakClosure.esub_iff hperm₁ hfv₁).mp h₂ with hr₁ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
      · exact hroot₁ _ _ _ h₁ hr₁
      · exact ⟨.esub t₂ x u,
          hQ₁ _ _ (WeakClosure.esubL x u ht₂), hQ₂ _ _ (WeakClosure.esubR t₂ x hu₁)⟩
      · rcases ihu _ _ hu₁ hu₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub t x c, by simpa using hplug₁ (.esubR t x .hole) _ _ hc₁,
          by simpa using hplug₂ (.esubR t x .hole) _ _ hc₂⟩

/-- Weak multiplicative reduction satisfies the diamond property. -/
theorem isDiamond_stepWeakMult : Relation.IsDiamond (StepWeakMult (V := V)) := by
  have heq : (StepWeakMult (V := V)) = WeakClosure RootMult := by
    funext t t'; exact stepWeakMult_def t t'
  rw [heq]
  refine weakClosure_diamond_of_root (fun x _ h => ?_) (fun x _ _ h => ?_)
    (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset) (fun t t₁ t₂ hr₁ h₂ => ?_)
  · rcases rootMult_iff.mp h with ⟨_, _, _, _, _, he, _⟩; exact Term.var_ne_app _ _ _ he
  · rcases rootMult_iff.mp h with ⟨_, _, _, _, _, he, _⟩; exact Term.lam_ne_app _ _ _ _ he
  · rcases rootMult_iff.mp hr₁ with ⟨L, x, e, u, hd, rfl, rfl⟩
    rcases WeakClosure.app_iff.mp h₂ with hr₂ | ⟨a₂, ha₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · exact Or.inl (RootMult.unique hr₁ hr₂)
    · rcases subCtx_plug_stepWeakMult L (by simp) (stepWeakMult_iff.mpr ha₂) with
        ⟨L', hcap, rfl, hstep⟩
      refine Or.inr ⟨L'.plug (.esub e x u), stepWeakMult_iff.mp (hstep _),
        WeakClosure.of_root (rootMult_iff.mpr ⟨L', x, e, u, hcap.symm ▸ hd, rfl, rfl⟩)⟩
    · have hd₂ : Disjoint L.capturedVars u₂.fv :=
        Finset.disjoint_of_subset_right ((stepWeakMult_iff.mpr hu₂).fv_subset) hd
      refine Or.inr ⟨L.plug (.esub e x u₂), ?_,
        WeakClosure.of_root (rootMult_iff.mpr ⟨L, x, e, u₂, hd₂, rfl, rfl⟩)⟩
      rw [← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
      exact WeakClosure.plug L.toWeakCtx (WeakClosure.esubR e x hu₂)

/-- Weak garbage collection by value satisfies the diamond property. -/
theorem isDiamond_stepWeakGCVal : Relation.IsDiamond (StepWeakGCVal (V := V)) := by
  have heq : (StepWeakGCVal (V := V)) = WeakClosure RootGCVal := by
    funext t t'; exact stepWeakGCVal_def t t'
  rw [heq]
  refine weakClosure_diamond_of_root (fun x _ h => ?_) (fun x _ _ h => ?_)
    (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset) (fun t t₁ t₂ hr₁ h₂ => ?_)
  · rcases rootGCVal_iff.mp h with ⟨_, _, _, _, _, _, _, he, _⟩; exact Term.var_ne_esub _ _ _ _ he
  · rcases rootGCVal_iff.mp h with ⟨_, _, _, _, _, _, _, he, _⟩; exact Term.lam_ne_esub _ _ _ _ _ he
  · rcases rootGCVal_iff.mp hr₁ with ⟨L, a, v, x, hv, hx, hd, rfl, rfl⟩
    rcases stepWeakGCVal_esub_iff.mp (stepWeakGCVal_iff.mpr h₂) with
      hr₂ | ⟨a₂, ha₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · exact Or.inl (RootGCVal.unique hr₁ hr₂)
    · refine Or.inr ⟨L.plug a₂, ?_, WeakClosure.of_root (rootGCVal_iff.mpr
        ⟨L, a₂, v, x, hv, fun hm => hx (ha₂.fv_subset hm),
          Finset.disjoint_of_subset_right ha₂.fv_subset hd, rfl, rfl⟩)⟩
      rw [← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
      exact WeakClosure.plug L.toWeakCtx (stepWeakGCVal_iff.mp ha₂)
    · rcases subCtx_plug_stepWeakGCVal L hv a.fv hd hu₂ with ⟨L', hd', rfl, hstep⟩
      exact Or.inr ⟨L'.plug a, stepWeakGCVal_iff.mp (hstep a Finset.subset_union_right),
        WeakClosure.of_root (rootGCVal_iff.mpr ⟨L', a, v, x, hv, hx, hd', rfl, rfl⟩)⟩

/-! ## Section 2: Multi-Hole Weak Contexts and Local Confluence of Weak Exponential Steps -/

private lemma stepWeakExp_app_iff {t u t' : Term V} :
    StepWeakExp (.app t u) t' ↔
      (∃ t₁, StepWeakExp t t₁ ∧ t' = .app t₁ u) ∨ (∃ u₁, StepWeakExp u u₁ ∧ t' = .app t u₁) := by
  rw [stepWeakExp_iff, WeakClosure.app_iff]; simp only [stepWeakExp_iff]
  refine ⟨fun h => h.elim (fun hr => ?_) id, Or.inr⟩
  rcases rootExp_iff.mp hr with ⟨_, _, _, _, _, _, heq, _⟩
  exact absurd heq (Term.app_ne_esub _ _ _ _ _)

private lemma stepWeakExp_esub_iff {t u t' : Term V} {x : V} :
    StepWeakExp (.esub t x u) t' ↔ RootExp (fun _ => True) (.esub t x u) t' ∨
      (∃ t₁, StepWeakExp t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakExp u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakExp_iff, WeakClosure.esub_iff
    (fun π _ _ h => h.perm π (fun _ _ => trivial)) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakExp_iff]

end

/-- Multi-hole weak contexts permitting zero, one, or multiple occurrences of the hole outside
abstractions. -/
inductive MultiWeakCtx (V : Type u) [DecidableEq V] : Type u
  | hole
  | const (t : Term V)
  | app (C₁ C₂ : MultiWeakCtx V)
  | esub (C₁ : MultiWeakCtx V) (x : V) (C₂ : MultiWeakCtx V)

section
variable {V : Type u} [DecidableEq V] [Infinite V]

/-- Whether a multi-hole weak context contains at least one hole. -/
def MultiWeakCtx.hasHole : MultiWeakCtx V → Bool
  | .hole => true
  | .const _ => false
  | .app C₁ C₂ => C₁.hasHole || C₂.hasHole
  | .esub C₁ _ C₂ => C₁.hasHole || C₂.hasHole

omit [Infinite V] in @[simp] theorem MultiWeakCtx.hasHole_hole :
    (MultiWeakCtx.hole : MultiWeakCtx V).hasHole = true := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.hasHole_const (t : Term V) :
    (MultiWeakCtx.const t).hasHole = false := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.hasHole_app (C₁ C₂ : MultiWeakCtx V) :
    (MultiWeakCtx.app C₁ C₂).hasHole = (C₁.hasHole || C₂.hasHole) := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.hasHole_esub (C₁ : MultiWeakCtx V) (x : V)
    (C₂ : MultiWeakCtx V) : (MultiWeakCtx.esub C₁ x C₂).hasHole = (C₁.hasHole || C₂.hasHole) := by
  rfl

/-- Plug a term simultaneously into every hole of a multi-hole weak context. -/
def MultiWeakCtx.plug : MultiWeakCtx V → Term V → Term V
  | .hole, s => s
  | .const t, _ => t
  | .app C₁ C₂, s => .app (C₁.plug s) (C₂.plug s)
  | .esub C₁ x C₂, s => .esub (C₁.plug s) x (C₂.plug s)

omit [Infinite V] in @[simp] theorem MultiWeakCtx.plug_hole (s : Term V) :
    (MultiWeakCtx.hole : MultiWeakCtx V).plug s = s := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.plug_const (t s : Term V) :
    (MultiWeakCtx.const t).plug s = t := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.plug_app (C₁ C₂ : MultiWeakCtx V) (s : Term V) :
    (MultiWeakCtx.app C₁ C₂).plug s = .app (C₁.plug s) (C₂.plug s) := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.plug_esub (C₁ : MultiWeakCtx V) (x : V)
    (C₂ : MultiWeakCtx V) (s : Term V) :
    (MultiWeakCtx.esub C₁ x C₂).plug s = .esub (C₁.plug s) x (C₂.plug s) := by rfl

/-- Variables captured by explicit substitutions enclosing at least one hole of a multi-hole
weak context. -/
def MultiWeakCtx.capturedVars : MultiWeakCtx V → Finset V
  | .hole => ∅
  | .const _ => ∅
  | .app C₁ C₂ => C₁.capturedVars ∪ C₂.capturedVars
  | .esub C₁ x C₂ => (if C₁.hasHole then insert x C₁.capturedVars else ∅) ∪ C₂.capturedVars

omit [Infinite V] in @[simp] theorem MultiWeakCtx.capturedVars_hole :
    (MultiWeakCtx.hole : MultiWeakCtx V).capturedVars = ∅ := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.capturedVars_const (t : Term V) :
    (MultiWeakCtx.const t).capturedVars = ∅ := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.capturedVars_app (C₁ C₂ : MultiWeakCtx V) :
    (MultiWeakCtx.app C₁ C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by rfl

omit [Infinite V] in @[simp] theorem MultiWeakCtx.capturedVars_esub (C₁ : MultiWeakCtx V) (x : V)
    (C₂ : MultiWeakCtx V) : (MultiWeakCtx.esub C₁ x C₂).capturedVars =
      (if C₁.hasHole then insert x C₁.capturedVars else ∅) ∪ C₂.capturedVars := by rfl

omit [Infinite V] in
private lemma MultiWeakCtx.plug_eq_of_not_hasHole {C : MultiWeakCtx V} (h : C.hasHole = false)
    (s₁ s₂ : Term V) : C.plug s₁ = C.plug s₂ := by
  induction C with
  | hole => simp at h
  | const _ => rfl
  | app C₁ C₂ ih₁ ih₂ | esub C₁ _ C₂ ih₁ ih₂ =>
    simp only [hasHole_app, hasHole_esub, Bool.or_eq_false_iff] at h
    simp [ih₁ h.1, ih₂ h.2]

/-- Embed a single-hole weak context as a multi-hole weak context. -/
def WeakCtx.toMultiWeakCtx : WeakCtx V → MultiWeakCtx V
  | .hole => .hole
  | .appL W u => .app W.toMultiWeakCtx (.const u)
  | .appR t W => .app (.const t) W.toMultiWeakCtx
  | .esubL W x u => .esub W.toMultiWeakCtx x (.const u)
  | .esubR t x W => .esub (.const t) x W.toMultiWeakCtx

omit [Infinite V] in @[simp] theorem WeakCtx.hasHole_toMultiWeakCtx (W : WeakCtx V) :
    W.toMultiWeakCtx.hasHole = true := by induction W <;> simp [WeakCtx.toMultiWeakCtx, *]

omit [Infinite V] in @[simp] theorem WeakCtx.plug_toMultiWeakCtx (W : WeakCtx V) (t : Term V) :
    W.toMultiWeakCtx.plug t = W.plug t := by induction W <;> simp [WeakCtx.toMultiWeakCtx, *]

omit [Infinite V] in @[simp] theorem WeakCtx.capturedVars_toMultiWeakCtx (W : WeakCtx V) :
    W.toMultiWeakCtx.capturedVars = W.capturedVars := by
  induction W <;> simp [WeakCtx.toMultiWeakCtx, *]

private lemma esub_weakCtx_multiWeakCtx_stepWeakExp (C : MultiWeakCtx V) (W : WeakCtx V)
    (x : V) (u : Term V) (hxW : x ∉ W.capturedVars) (hxC : x ∉ C.capturedVars)
    (hdW : Disjoint (insert x W.capturedVars) u.fv)
    (hdC : Disjoint (insert x C.capturedVars) u.fv) :
    Relation.ReflTransGen StepWeakExp
      (.esub (W.plug (C.plug (.var x))) x u)
      (.esub (W.plug (C.plug u)) x u) := by
  induction C generalizing W with
  | hole =>
    simp only [MultiWeakCtx.plug_hole]
    exact Relation.ReflTransGen.single (stepWeakExp_iff.mpr (WeakClosure.of_root
      (rootExp_iff.mpr ⟨W, x, u, trivial, hxW, hdW, rfl, rfl⟩)))
  | const t => exact Relation.ReflTransGen.refl
  | app C₁ C₂ ih₁ ih₂ =>
    simp only [MultiWeakCtx.capturedVars_app, Finset.mem_union, not_or] at hxC
    have hd₁ : Disjoint (insert x C₁.capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x Finset.subset_union_left) hdC
    have hd₂ : Disjoint (insert x C₂.capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x Finset.subset_union_right) hdC
    have h₁ := ih₁ (W.comp (.appL .hole (C₂.plug (.var x))))
      (by simpa [WeakCtx.capturedVars_comp] using hxW) hxC.1
      (by simpa [WeakCtx.capturedVars_comp] using hdW) hd₁
    have h₂ := ih₂ (W.comp (.appR (C₁.plug u) .hole))
      (by simpa [WeakCtx.capturedVars_comp] using hxW) hxC.2
      (by simpa [WeakCtx.capturedVars_comp] using hdW) hd₂
    simp only [WeakCtx.plug_comp, WeakCtx.plug_appL, WeakCtx.plug_appR, WeakCtx.plug_hole] at h₁ h₂
    exact h₁.trans h₂
  | esub C₁ y C₂ ih₁ ih₂ =>
    simp only [MultiWeakCtx.capturedVars_esub, Finset.mem_union, not_or] at hxC
    have hd₂ : Disjoint (insert x C₂.capturedVars) u.fv := by
      refine Finset.disjoint_of_subset_left ?_ hdC
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
    have h₁ : Relation.ReflTransGen StepWeakExp
        (.esub (W.plug (.esub (C₁.plug (.var x)) y (C₂.plug (.var x)))) x u)
        (.esub (W.plug (.esub (C₁.plug u) y (C₂.plug (.var x)))) x u) := by
      cases hH : C₁.hasHole
      · rw [MultiWeakCtx.plug_eq_of_not_hasHole hH (.var x) u]
      · simp only [hH, ↓reduceIte, Finset.mem_insert, not_or] at hxC
        have hsub : insert y C₁.capturedVars ⊆ (MultiWeakCtx.esub C₁ y C₂).capturedVars := by
          simp [hH]
        have hyu : y ∉ u.fv := Finset.disjoint_left.mp hdC
          (Finset.mem_insert_of_mem (hsub (Finset.mem_insert_self y _)))
        have hd₁ : Disjoint (insert x C₁.capturedVars) u.fv := by
          refine Finset.disjoint_of_subset_left ?_ hdC
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hsub (Finset.mem_insert_of_mem hz))
        have hstep := ih₁ (W.comp (.esubL .hole y (C₂.plug (.var x))))
          (by simp [WeakCtx.capturedVars_comp, hxW, hxC.1.1]) hxC.1.2
          (by
            rw [WeakCtx.capturedVars_comp, WeakCtx.capturedVars_esubL, WeakCtx.capturedVars_hole]
            refine Finset.disjoint_left.mpr fun z hz hzu => ?_
            simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at hz
            rcases hz with rfl | hz | rfl
            · exact Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _) hzu
            · exact Finset.disjoint_left.mp hdW (Finset.mem_insert_of_mem hz) hzu
            · exact hyu hzu) hd₁
        simpa [WeakCtx.plug_comp] using hstep
    have h₂ := ih₂ (W.comp (.esubR (C₁.plug u) y .hole))
      (by simpa [WeakCtx.capturedVars_comp] using hxW) hxC.2
      (by simpa [WeakCtx.capturedVars_comp] using hdW) hd₂
    simp only [WeakCtx.plug_comp, WeakCtx.plug_esubR, WeakCtx.plug_hole] at h₂
    exact h₁.trans h₂

/-- Expanding every occurrence of `x` marked by a multi-hole weak context `C` inside an
explicit substitution `[x ← u]` takes zero or more weak exponential steps. -/
theorem esub_multiWeakCtx_stepWeakExp (C : MultiWeakCtx V) (x : V) (u : Term V)
    (hx : x ∉ C.capturedVars) (hd : Disjoint (insert x C.capturedVars) u.fv) :
    Relation.ReflTransGen StepWeakExp (.esub (C.plug (.var x)) x u) (.esub (C.plug u) x u) := by
  have h := esub_weakCtx_multiWeakCtx_stepWeakExp C .hole x u (by simp) hx
    (by
      rw [WeakCtx.capturedVars_hole]
      exact Finset.disjoint_of_subset_left
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x _)) hd) hd
  simpa using h

omit [Infinite V] in
private def MultiWeakCtx.perm (π : Equiv.Perm V) : MultiWeakCtx V → MultiWeakCtx V
  | .hole => .hole
  | .const t => .const (t.perm π)
  | .app C₁ C₂ => .app (C₁.perm π) (C₂.perm π)
  | .esub C₁ x C₂ => .esub (C₁.perm π) (π x) (C₂.perm π)

omit [Infinite V] in
private lemma MultiWeakCtx.hasHole_perm (π : Equiv.Perm V) (C : MultiWeakCtx V) :
    (C.perm π).hasHole = C.hasHole := by
  induction C <;> simp [MultiWeakCtx.perm, *]

omit [Infinite V] in
private lemma MultiWeakCtx.plug_perm (π : Equiv.Perm V) (C : MultiWeakCtx V) (s : Term V) :
    (C.perm π).plug (s.perm π) = (C.plug s).perm π := by
  induction C <;> simp [MultiWeakCtx.perm, Term.perm_app, Term.perm_esub, *]

omit [Infinite V] in
private lemma MultiWeakCtx.capturedVars_perm (π : Equiv.Perm V) (C : MultiWeakCtx V) :
    (C.perm π).capturedVars = C.capturedVars.image π := by
  induction C with
  | hole | const _ => simp [MultiWeakCtx.perm]
  | app _ _ ih₁ ih₂ => simp [MultiWeakCtx.perm, Finset.image_union, ih₁, ih₂]
  | esub C₁ x C₂ ih₁ ih₂ =>
    cases hH : C₁.hasHole <;>
      simp [MultiWeakCtx.perm, MultiWeakCtx.hasHole_perm, hH, Finset.image_union,
        Finset.image_insert, ih₁, ih₂]

omit [Infinite V] in
private lemma MultiWeakCtx.perm_mul (π₁ π₂ : Equiv.Perm V) (C : MultiWeakCtx V) :
    C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C <;> simp [MultiWeakCtx.perm, Term.perm_mul, *]

omit [Infinite V] in
private lemma MultiWeakCtx.perm_one (C : MultiWeakCtx V) : C.perm 1 = C := by
  induction C <;> simp [MultiWeakCtx.perm, Term.perm_one, *]

omit [Infinite V] in
private def WeakCtx.compMulti : WeakCtx V → MultiWeakCtx V → MultiWeakCtx V
  | .hole, C => C
  | .appL W u, C => .app (W.compMulti C) (.const u)
  | .appR t W, C => .app (.const t) (W.compMulti C)
  | .esubL W x u, C => .esub (W.compMulti C) x (.const u)
  | .esubR t x W, C => .esub (.const t) x (W.compMulti C)

omit [Infinite V] in
private lemma WeakCtx.plug_compMulti (W : WeakCtx V) (C : MultiWeakCtx V) (s : Term V) :
    (W.compMulti C).plug s = W.plug (C.plug s) := by
  induction W <;> simp [WeakCtx.compMulti, *]

omit [Infinite V] in
private lemma WeakCtx.capturedVars_compMulti_subset (W : WeakCtx V) (C : MultiWeakCtx V) :
    (W.compMulti C).capturedVars ⊆ W.capturedVars ∪ C.capturedVars := by
  induction W with
  | hole => simp [WeakCtx.compMulti]
  | appL W u ih | appR t W ih | esubR t x W ih =>
    simpa [WeakCtx.compMulti] using ih
  | esubL W x u ih =>
    simp only [WeakCtx.compMulti, MultiWeakCtx.capturedVars_esub, MultiWeakCtx.capturedVars_const,
      Finset.union_empty, WeakCtx.capturedVars_esubL]
    split_ifs
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_union] at hz ⊢
      rcases hz with rfl | hz
      · exact Or.inl (Or.inl rfl)
      · rcases Finset.mem_union.mp (ih hz) with hW | hC
        · exact Or.inl (Or.inr hW)
        · exact Or.inr hC
    · exact Finset.empty_subset _

omit [Infinite V] in private lemma term_swapVar_eq (x y : V) (t : Term V) :
    t.swapVar x y = t.perm (Equiv.swap x y) := by rw [Term.swapVar_def]

omit [Infinite V] in private lemma notMem_image_swap {s : Finset V} {a b c : V}
    (hc : c ∉ s) (hca : c ≠ a) (hcb : c ≠ b) : c ∉ s.image (Equiv.swap a b) := by
  intro hm; rcases Finset.mem_image.mp hm with ⟨v, hv, hev⟩
  have h1 : v ≠ a := fun h => by subst h; rw [Equiv.swap_apply_left] at hev; exact hcb hev.symm
  have h2 : v ≠ b := fun h => by subst h; rw [Equiv.swap_apply_right] at hev; exact hca hev.symm
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hev; subst hev; exact hc hv

omit [Infinite V] in private lemma disjoint_image_swap {s t : Finset V} {a b : V}
    (h : Disjoint s t) (ha : a ∉ t) (hb : b ∉ t) : Disjoint (s.image (Equiv.swap a b)) t := by
  rw [Finset.disjoint_left]; intro w hw hwt
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  have h1 : v ≠ a := fun h => by subst h; rw [Equiv.swap_apply_left] at hwt; exact hb hwt
  have h2 : v ≠ b := fun h => by subst h; rw [Equiv.swap_apply_right] at hwt; exact ha hwt
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hwt; exact Finset.disjoint_left.mp h hv hwt

omit [Infinite V] in private lemma weakCtx_swapVar_capturedVars {W : WeakCtx V} {x z : V}
    {S : Finset V} (hxW : x ∉ W.capturedVars) (hd : Disjoint (insert x W.capturedVars) S)
    (hzS : z ∉ S) :
    z ∉ (W.swapVar x z).capturedVars ∧ Disjoint (insert z (W.swapVar x z).capturedVars) S := by
  refine ⟨?_, Finset.disjoint_insert_left.mpr ⟨hzS, ?_⟩⟩
  · rw [WeakCtx.capturedVars_swapVar]; intro hm
    rcases Finset.mem_image.mp hm with ⟨v, hv, hev⟩
    have hev' : Equiv.swap x z v = Equiv.swap x z x := by rwa [Equiv.swap_apply_left]
    exact hxW ((Equiv.swap x z).injective hev' ▸ hv)
  · rw [WeakCtx.capturedVars_swapVar]
    exact disjoint_image_swap (Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd)
      (Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)) hzS

private lemma esub_eq_esub_replace_rhs {t₁ t₂ u₁ u₂ v : Term V} {x₁ x₂ : V}
    (h : Term.esub t₁ x₁ u₁ = Term.esub t₂ x₂ u₂) : Term.esub t₁ x₁ v = Term.esub t₂ x₂ v :=
  Term.esub_eq_esub_iff.mpr ⟨rfl, (Term.esub_eq_esub_iff.mp h).2⟩

private lemma esub_eq_swap_fresh {t₁ t₂ u₁ u₂ : Term V} {x₁ x₂ z : V}
    (h : Term.esub t₁ x₁ u₁ = Term.esub t₂ x₂ u₂) (hz₁ : z ∉ t₁.fv) (hz₂ : z ∉ t₂.fv) :
    t₁.swapVar x₁ z = t₂.swapVar x₂ z := by
  have h1 : Term.esub (t₁.swapVar x₁ z) z u₂ = Term.esub (t₂.swapVar x₂ z) z u₂ := by
    rw [← Term.esub_eq_esub_swap (Or.inr hz₁), ← (Term.esub_eq_esub_iff.mp h).1, h,
      Term.esub_eq_esub_swap (Or.inr hz₂), (Term.esub_eq_esub_iff.mp h).1]
  rcases (Term.esub_eq_esub_iff.mp h1).2 with ⟨_, he⟩ | ⟨hne, _⟩
  · exact he
  · exact absurd rfl hne

private lemma weakCtx_perm_exists_disjoint_plug (W : WeakCtx V) :
    ∀ (S : Finset V) (π : Equiv.Perm V), ∃ W' : WeakCtx V, Disjoint W'.capturedVars S ∧
      ∀ s : Term V, Disjoint (W.perm π).capturedVars s.fv → Disjoint W'.capturedVars s.fv →
        W'.plug s = (W.perm π).plug s := by
  induction W with
  | hole => intro S π; exact ⟨.hole, by simp, fun s _ _ => by simp⟩
  | appL W u ih =>
    intro S π; rcases ih S π with ⟨W', hW'S, hplug⟩
    refine ⟨.appL W' (u.perm π), by simpa using hW'S, fun s h₁ h₂ => ?_⟩
    simp only [WeakCtx.perm_appL, WeakCtx.plug_appL, WeakCtx.capturedVars_appL] at h₁ h₂ ⊢
    rw [hplug s h₁ h₂]
  | appR t W ih =>
    intro S π; rcases ih S π with ⟨W', hW'S, hplug⟩
    refine ⟨.appR (t.perm π) W', by simpa using hW'S, fun s h₁ h₂ => ?_⟩
    simp only [WeakCtx.perm_appR, WeakCtx.plug_appR, WeakCtx.capturedVars_appR] at h₁ h₂ ⊢
    rw [hplug s h₁ h₂]
  | esubR t x W ih =>
    intro S π; rcases ih S π with ⟨W', hW'S, hplug⟩
    refine ⟨.esubR (t.perm π) (π x) W', by simpa using hW'S, fun s h₁ h₂ => ?_⟩
    simp only [WeakCtx.perm_esubR, WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at h₁ h₂ ⊢
    rw [hplug s h₁ h₂]
  | esubL W x u ih =>
    intro S π
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (S ∪ {π x} ∪ (W.perm π).fv)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy'
    rcases ih (insert y' S) (Equiv.swap (π x) y' * π) with ⟨W', hW'S, hplug⟩
    refine ⟨.esubL W' y' (u.perm π), (by
      rw [WeakCtx.capturedVars_esubL]
      exact Finset.disjoint_insert_left.mpr
        ⟨hy'.1.1, Finset.disjoint_of_subset_right (Finset.subset_insert y' S) hW'S⟩),
      fun s h₁ h₂ => ?_⟩
    simp only [WeakCtx.perm_esubL, WeakCtx.capturedVars_esubL,
      Finset.disjoint_insert_left] at h₁ h₂
    have hpeq := hplug s (by
      rw [WeakCtx.perm_mul, ← WeakCtx.swapVar_def, WeakCtx.capturedVars_swapVar]
      exact disjoint_image_swap h₁.2 h₁.1 h₂.1) h₂.2
    rw [WeakCtx.perm_mul, ← WeakCtx.swapVar_def] at hpeq
    conv_rhs at hpeq =>
      rw [← Term.swapVar_eq_self_of_notMem_fv h₁.1 h₂.1, WeakCtx.plug_swapVar]
    simp only [WeakCtx.plug_esubL, WeakCtx.perm_esubL, hpeq]
    exact (Term.esub_eq_esub_swap (Or.inr fun hm =>
      (Finset.mem_union.mp (WeakCtx.fv_plug_subset (W.perm π) s hm)).elim h₂.1 hy'.2)).symm

private lemma weakCtx_exists_disjoint_plug (S : Finset V) (W : WeakCtx V) :
    ∃ W' : WeakCtx V, Disjoint W'.capturedVars S ∧
      ∀ s : Term V, Disjoint W.capturedVars s.fv → Disjoint W'.capturedVars s.fv →
        W'.plug s = W.plug s := by
  simpa [WeakCtx.perm_one] using weakCtx_perm_exists_disjoint_plug W S 1

private lemma weakCtx_compMulti_avoid (W : WeakCtx V) (C₂ : MultiWeakCtx V) (x z : V) (u : Term V)
    (hzW : z ∉ W.capturedVars) (hxC₂ : x ∉ C₂.capturedVars)
    (hdC₂ : Disjoint (insert x C₂.capturedVars) u.fv)
    (hdW : Disjoint W.capturedVars (C₂.plug (.var x)).fv) :
    ∃ W' : WeakCtx V, x ∉ (W'.compMulti C₂).capturedVars ∧
      Disjoint (insert x (W'.compMulti C₂).capturedVars) u.fv ∧ z ∉ W'.capturedVars ∧
      Disjoint W'.capturedVars (C₂.plug u).fv ∧
      (W'.compMulti C₂).plug (.var x) = W.plug (C₂.plug (.var x)) ∧
      W.plug (.var z) = W'.plug (.var z) ∧ (W'.compMulti C₂).plug u = W'.plug (C₂.plug u) := by
  let S : Finset V := insert x (insert z (u.fv ∪ (C₂.plug (.var x)).fv ∪ (C₂.plug u).fv))
  rcases weakCtx_exists_disjoint_plug S W with ⟨W', hW'S, hW'plug⟩
  have hm : ∀ v, v ∈ S → v ∉ W'.capturedVars := fun v hv h => Finset.disjoint_left.mp hW'S h hv
  have hxW' : x ∉ W'.capturedVars := hm x (by simp [S])
  have hzW' : z ∉ W'.capturedVars := hm z (by simp [S])
  refine ⟨W', fun h => (Finset.mem_union.mp (WeakCtx.capturedVars_compMulti_subset W' C₂ h)).elim
      hxW' hxC₂,
    Finset.disjoint_of_subset_left
      (Finset.insert_subset_insert x (WeakCtx.capturedVars_compMulti_subset W' C₂)) (by
        rw [← Finset.insert_union]
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_insert_left.mpr
             ⟨Finset.disjoint_left.mp hdC₂ (Finset.mem_insert_self _ _),
              Finset.disjoint_left.mpr fun v hv hvu => hm v (by simp [S, hvu]) hv⟩,
           Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdC₂⟩),
    hzW', Finset.disjoint_left.mpr fun v hv hvu => hm v (by simp [S, hvu]) hv, (by
      rw [WeakCtx.plug_compMulti]
      exact hW'plug _ hdW (Finset.disjoint_left.mpr fun v hv hvx => hm v (by simp [S, hvx]) hv)),
    (hW'plug (.var z) (by simp [hzW]) (by simp [hzW'])).symm, WeakCtx.plug_compMulti W' C₂ u⟩

private lemma multiWeakCtx_plug_eq_weakCtx_plug_var (C₁ : MultiWeakCtx V) :
    ∀ (π : Equiv.Perm V) (W : WeakCtx V) {C₂ : MultiWeakCtx V} {x z : V} {u : Term V},
      (x = z → C₂ = .const u) → x ∉ (C₁.perm π).capturedVars → z ∉ W.capturedVars →
      x ∉ C₂.capturedVars → Disjoint (insert x (C₁.perm π).capturedVars) u.fv →
      Disjoint (insert x C₂.capturedVars) u.fv →
      Disjoint (insert z W.capturedVars) (C₂.plug (.var x)).fv →
      (C₁.perm π).plug (.var x) = W.plug (.var z) →
      ∃ C₁' : MultiWeakCtx V, x ∉ C₁'.capturedVars ∧
        Disjoint (insert x C₁'.capturedVars) u.fv ∧ C₁'.plug (.var x) = W.plug (C₂.plug (.var x)) ∧
        ((C₁.perm π).plug u = C₁'.plug u ∨
          ∃ W' : WeakCtx V, z ∉ W'.capturedVars ∧ Disjoint W'.capturedVars (C₂.plug u).fv ∧
            (C₁.perm π).plug u = W'.plug (.var z) ∧ C₁'.plug u = W'.plug (C₂.plug u)) := by
  induction C₁ with
  | hole =>
    intro π W C₂ x z u hxz _ _ _ _ hdC₂ _ heq
    cases W with
    | hole =>
      simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_hole, WeakCtx.plug_hole, Term.var_inj] at heq
      rcases hxz heq with rfl
      exact ⟨.const u, by simp, by simpa using hdC₂, by simp, Or.inl (by simp [MultiWeakCtx.perm])⟩
    | appL _ _ | appR _ _ | esubL _ _ _ | esubR _ _ _ => simp [MultiWeakCtx.perm] at heq
  | const t =>
    intro π W C₂ x z u _ _ hzW hxC₂ _ hdC₂ hdW heq
    simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_const] at heq ⊢
    rcases weakCtx_compMulti_avoid W C₂ x z u hzW hxC₂ hdC₂
      (Finset.disjoint_of_subset_left (Finset.subset_insert z _) hdW) with
      ⟨W', hx', hd', hz', hdW', h1, h2, h3⟩
    exact ⟨W'.compMulti C₂, hx', hd', h1, Or.inr ⟨W', hz', hdW', heq.trans h2, h3⟩⟩
  | app A B ihA ihB =>
    intro π W C₂ x z u hxz hxAB hzW hxC₂ hdAB hdC₂ hdW heq
    simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_app, MultiWeakCtx.capturedVars_app,
      Finset.mem_union, not_or] at hxAB heq
    have hdA : Disjoint (insert x (A.perm π).capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x
        (by simp [MultiWeakCtx.perm])) hdAB
    have hdB : Disjoint (insert x (B.perm π).capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x
        (by simp [MultiWeakCtx.perm])) hdAB
    cases W with
    | hole | esubL _ _ _ | esubR _ _ _ => simp at heq
    | appL W₁ r =>
      simp only [WeakCtx.plug_appL, WeakCtx.capturedVars_appL] at hzW hdW heq
      rcases Term.app_inj.mp heq with ⟨hL, rfl⟩
      rcases ihA π W₁ hxz hxAB.1 hzW hxC₂ hdA hdC₂ hdW hL with ⟨A', hxA', hdA', hAx, hrest⟩
      refine ⟨.app A' (B.perm π), by simp [hxA', hxAB.2], (by
        rw [MultiWeakCtx.capturedVars_app, ← Finset.insert_union]
        exact Finset.disjoint_union_left.mpr ⟨hdA', Finset.disjoint_of_subset_left
          (Finset.subset_insert x _) hdB⟩), by simp [hAx],
        hrest.imp (fun h => by simp [MultiWeakCtx.perm, h])
          fun ⟨W₁', hz₁, hd₁, hAu, hA'u⟩ => ⟨.appL W₁' ((B.perm π).plug u), by simpa using hz₁,
            by simpa using hd₁, by simp [MultiWeakCtx.perm, hAu], by simp [hA'u]⟩⟩
    | appR l W₁ =>
      simp only [WeakCtx.plug_appR, WeakCtx.capturedVars_appR] at hzW hdW heq
      rcases Term.app_inj.mp heq with ⟨rfl, hR⟩
      rcases ihB π W₁ hxz hxAB.2 hzW hxC₂ hdB hdC₂ hdW hR with ⟨B', hxB', hdB', hBx, hrest⟩
      refine ⟨.app (A.perm π) B', by simp [hxAB.1, hxB'], (by
        rw [MultiWeakCtx.capturedVars_app, ← Finset.insert_union]
        exact Finset.disjoint_union_left.mpr ⟨hdA, Finset.disjoint_of_subset_left
          (Finset.subset_insert x _) hdB'⟩), by simp [hBx],
        hrest.imp (fun h => by simp [MultiWeakCtx.perm, h])
          fun ⟨W₁', hz₁, hd₁, hBu, hB'u⟩ => ⟨.appR ((A.perm π).plug u) W₁', by simpa using hz₁,
            by simpa using hd₁, by simp [MultiWeakCtx.perm, hBu], by simp [hB'u]⟩⟩
  | esub A b B ihA ihB =>
    intro π W C₂ x z u hxz hxAB hzW hxC₂ hdAB hdC₂ hdW heq
    simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_esub, MultiWeakCtx.capturedVars_esub,
      Finset.mem_union, not_or] at hxAB heq
    have hdB : Disjoint (insert x (B.perm π).capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x
        (by simp [MultiWeakCtx.perm])) hdAB
    cases W with
    | hole | appL _ _ | appR _ _ => simp at heq
    | esubR l b₀ W₁ =>
      simp only [WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at hzW hdW heq
      rcases ihB π W₁ hxz hxAB.2 hzW hxC₂ hdB hdC₂ hdW (Term.esub_eq_esub_iff.mp heq).1 with
        ⟨B', hxB', hdB', hBx, hrest⟩
      refine ⟨.esub (A.perm π) (π b) B', by simp [hxAB.1, hxB'], (by
        rw [MultiWeakCtx.capturedVars_esub, ← Finset.insert_union]
        exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left
          (Finset.insert_subset_insert x (by simp [MultiWeakCtx.perm])) hdAB,
          Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdB'⟩), (by
        simp only [MultiWeakCtx.plug_esub, WeakCtx.plug_esubR, hBx]
        exact esub_eq_esub_replace_rhs heq),
        hrest.imp (fun h => by simp [MultiWeakCtx.perm, h])
          fun ⟨W₁', hz₁, hd₁, hBu, hB'u⟩ => ⟨.esubR ((A.perm π).plug u) (π b) W₁',
            by simpa using hz₁, by simpa using hd₁, by simp [MultiWeakCtx.perm, hBu],
            by simp [hB'u]⟩⟩
    | esubL W₁ b₀ r =>
      simp only [WeakCtx.plug_esubL, WeakCtx.capturedVars_esubL, Finset.mem_insert,
        not_or, Finset.disjoint_insert_left] at hzW hdW heq
      have hrb : (B.perm π).plug (.var x) = r := (Term.esub_eq_esub_iff.mp heq).1
      have hxu : x ∉ u.fv := Finset.disjoint_left.mp hdC₂ (Finset.mem_insert_self _ _)
      obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset
        (insert x (insert z (insert (π b) (insert b₀ (u.fv ∪ (C₂.plug (.var x)).fv ∪
          (C₂.plug u).fv ∪ ((A.perm π).plug (.var x)).fv ∪ ((A.perm π).plug u).fv ∪
          (W₁.plug (.var z)).fv ∪ (W₁.plug (C₂.plug (.var x))).fv)))))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hb'
      rcases hb' with ⟨hb'x, hb'z, _, _, ⟨⟨⟨⟨⟨⟨hb'u, hb'C₂x⟩, hb'C₂u⟩, hb'Ax⟩, hb'Au⟩,
        hb'W₁z⟩, hb'W₁C₂x⟩⟩
      have hzW₁sw : z ∉ (W₁.swapVar b₀ b').capturedVars := by
        rw [WeakCtx.capturedVars_swapVar]; exact notMem_image_swap hzW.2 hzW.1 (Ne.symm hb'z)
      have hdW₁sw : Disjoint (W₁.swapVar b₀ b').capturedVars (C₂.plug (.var x)).fv := by
        rw [WeakCtx.capturedVars_swapVar]; exact disjoint_image_swap hdW.2.2 hdW.2.1 hb'C₂x
      have hbase : ∀ (A' : MultiWeakCtx V), x ∉ A'.capturedVars →
          Disjoint (insert x A'.capturedVars) u.fv →
          A'.plug (.var x) = (W₁.swapVar b₀ b').plug (C₂.plug (.var x)) →
          x ∉ (MultiWeakCtx.esub A' b' (B.perm π)).capturedVars ∧
          Disjoint (insert x (MultiWeakCtx.esub A' b' (B.perm π)).capturedVars) u.fv ∧
          (MultiWeakCtx.esub A' b' (B.perm π)).plug (.var x) =
            (W₁.esubL b₀ r).plug (C₂.plug (.var x)) := by
        intro A' hxA' hdA' hAx
        refine ⟨by simp only [MultiWeakCtx.capturedVars_esub, Finset.mem_union, not_or]
                   exact ⟨by split_ifs <;> simp [Ne.symm hb'x, hxA'], hxAB.2⟩, (by
          rw [MultiWeakCtx.capturedVars_esub, ← Finset.insert_union]
          refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_of_subset_left
            (Finset.subset_insert x _) hdB⟩
          split_ifs
          · exact Finset.disjoint_insert_left.mpr ⟨hxu, Finset.disjoint_insert_left.mpr
              ⟨hb'u, Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdA'⟩⟩
          · simp [hxu]), (by
          simp only [MultiWeakCtx.plug_esub, WeakCtx.plug_esubL, hAx, hrb]
          conv_lhs => rw [← Term.swapVar_eq_self_of_notMem_fv hdW.2.1 hb'C₂x, WeakCtx.plug_swapVar]
          exact (Term.esub_eq_esub_swap (Or.inr hb'W₁C₂x)).symm)⟩
      cases hAH : (A.perm π).hasHole
      · rcases weakCtx_compMulti_avoid (W₁.swapVar b₀ b') C₂ x z u hzW₁sw hxC₂ hdC₂ hdW₁sw with
          ⟨W₁', hx', hd', hz', hdW₁', hAx, hzEq, hA'u⟩
        rcases hbase (W₁'.compMulti C₂) hx' hd' hAx with ⟨h1, h2, h3⟩
        refine ⟨.esub (W₁'.compMulti C₂) b' (B.perm π), h1, h2, h3,
          Or.inr ⟨.esubL W₁' b' ((B.perm π).plug u), by simp [Ne.symm hb'z, hz'],
            by simpa [WeakCtx.capturedVars_esubL] using
              Finset.disjoint_insert_left.mpr ⟨hb'C₂u, hdW₁'⟩, ?_, by simp [hA'u]⟩⟩
        simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_esub, WeakCtx.plug_esubL, ← hzEq]
        have hzv : (Term.var z).swapVar b₀ b' = .var z := by
          rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hzW.1 (Ne.symm hb'z)]
        conv_rhs => rw [← hzv, WeakCtx.plug_swapVar]
        rw [(Term.esub_eq_esub_swap (Or.inr hb'W₁z)).symm,
          MultiWeakCtx.plug_eq_of_not_hasHole hAH u (.var x)]
        exact esub_eq_esub_replace_rhs heq
      · simp only [hAH, ↓reduceIte, Finset.mem_insert, not_or] at hxAB
        have hsubA : insert (π b) (A.perm π).capturedVars ⊆
            (MultiWeakCtx.esub A b B |>.perm π).capturedVars := by simp [MultiWeakCtx.perm, hAH]
        have hbu : π b ∉ u.fv := Finset.disjoint_left.mp hdAB
          (Finset.mem_insert_of_mem (hsubA (Finset.mem_insert_self _ _)))
        have hdA : Disjoint (insert x (A.perm π).capturedVars) u.fv :=
          Finset.disjoint_of_subset_left (fun v hv => (Finset.mem_insert.mp hv).elim
            (fun h => h ▸ Finset.mem_insert_self _ _)
            (fun h => Finset.mem_insert_of_mem (hsubA (Finset.mem_insert_of_mem h)))) hdAB
        let π' := Equiv.swap (π b) b' * π
        have hAsw : A.perm π' = (A.perm π).perm (Equiv.swap (π b) b') := MultiWeakCtx.perm_mul _ _ A
        have heq' : (A.perm π').plug (.var x) = (W₁.swapVar b₀ b').plug (.var z) := by
          have hxsw : (Term.var x).perm (Equiv.swap (π b) b') = .var x := by
            rw [Term.perm_var, Equiv.swap_apply_of_ne_of_ne hxAB.1.1 (Ne.symm hb'x)]
          have hzsw : (Term.var z).swapVar b₀ b' = .var z := by
            rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hzW.1 (Ne.symm hb'z)]
          rw [hAsw, ← hxsw, MultiWeakCtx.plug_perm, ← term_swapVar_eq,
            esub_eq_swap_fresh heq hb'Ax hb'W₁z]
          conv_rhs => rw [← hzsw, WeakCtx.plug_swapVar]
        have hAu_sw : ((A.perm π).plug u).esub (π b) ((B.perm π).plug u) =
            ((A.perm π').plug u).esub b' ((B.perm π).plug u) := by
          rw [hAsw]
          have husw : u.perm (Equiv.swap (π b) b') = u := by
            rw [← term_swapVar_eq]; exact Term.swapVar_eq_self_of_notMem_fv hbu hb'u
          conv_rhs => arg 1; rw [← husw, MultiWeakCtx.plug_perm, ← term_swapVar_eq]
          exact Term.esub_eq_esub_swap (Or.inr hb'Au)
        rcases ihA π' (W₁.swapVar b₀ b') hxz
          (by rw [hAsw, MultiWeakCtx.capturedVars_perm]
              exact notMem_image_swap hxAB.1.2 hxAB.1.1 (Ne.symm hb'x))
          hzW₁sw hxC₂
          (by rw [Finset.disjoint_insert_left, hAsw, MultiWeakCtx.capturedVars_perm]
              exact ⟨hxu, disjoint_image_swap
                (Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdA) hbu hb'u⟩)
          hdC₂ (Finset.disjoint_insert_left.mpr ⟨hdW.1, hdW₁sw⟩) heq' with
          ⟨A', hxA'', hdA'', hAx, hrest⟩
        rcases hbase A' hxA'' hdA'' hAx with ⟨h1, h2, h3⟩
        refine ⟨.esub A' b' (B.perm π), h1, h2, h3, ?_⟩
        rcases hrest with heqU | ⟨W₁', hzW₁', hdW₁', hAu, hA'u⟩
        · exact Or.inl (by simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_esub, hAu_sw, heqU])
        · exact Or.inr ⟨.esubL W₁' b' ((B.perm π).plug u), by simp [Ne.symm hb'z, hzW₁'],
            by simpa [WeakCtx.capturedVars_esubL] using
              Finset.disjoint_insert_left.mpr ⟨hb'C₂u, hdW₁'⟩,
            by simp only [MultiWeakCtx.perm, MultiWeakCtx.plug_esub, WeakCtx.plug_esubL, hAu_sw,
              hAu],
            by simp [hA'u]⟩

/-- Deformation of a multi-hole weak context under a weak exponential step: if `C⟨x⟩ →_{we} s`,
then `s = C'⟨x⟩` for a multi-hole weak context `C'` such that `C⟨u⟩ →_{we}* C'⟨u⟩`. -/
theorem multiWeakCtx_stepWeakExp (C : MultiWeakCtx V) (x : V) (u : Term V)
    (hx : x ∉ C.capturedVars) (hd : Disjoint (insert x C.capturedVars) u.fv)
    {s : Term V} (h : StepWeakExp (C.plug (.var x)) s) :
    ∃ C' : MultiWeakCtx V, x ∉ C'.capturedVars ∧ Disjoint (insert x C'.capturedVars) u.fv ∧
      s = C'.plug (.var x) ∧ Relation.ReflTransGen StepWeakExp (C.plug u) (C'.plug u) := by
  induction C generalizing s with
  | hole => exact absurd (stepWeakExp_iff.mp h) (WeakClosure.not_var rootExp_not_var x s)
  | const t =>
    exact ⟨.const s, by simp, by
      simpa using Finset.disjoint_of_subset_left
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x _)) hd,
      rfl, Relation.ReflTransGen.single h⟩
  | app C₁ C₂ ih₁ ih₂ =>
    simp only [MultiWeakCtx.capturedVars_app, Finset.mem_union, not_or] at hx
    have hd₁ : Disjoint (insert x C₁.capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x Finset.subset_union_left) hd
    have hd₂ : Disjoint (insert x C₂.capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x Finset.subset_union_right) hd
    rcases stepWeakExp_app_iff.mp h with ⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩
    · rcases ih₁ hx.1 hd₁ hs₁ with ⟨C₁', hx₁', hd₁', rfl, hst⟩
      refine ⟨.app C₁' C₂, by simp [hx₁', hx.2],
        by rw [MultiWeakCtx.capturedVars_app, ← Finset.insert_union]
           exact Finset.disjoint_union_left.mpr ⟨hd₁',
             Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd₂⟩, rfl,
        hst.lift (fun t => .app t (C₂.plug u))
          (fun _ _ hr => stepWeakExp_iff.mpr (WeakClosure.appL _ (stepWeakExp_iff.mp hr)))⟩
    · rcases ih₂ hx.2 hd₂ hs₂ with ⟨C₂', hx₂', hd₂', rfl, hst⟩
      refine ⟨.app C₁ C₂', by simp [hx.1, hx₂'],
        by rw [MultiWeakCtx.capturedVars_app, ← Finset.insert_union]
           exact Finset.disjoint_union_left.mpr ⟨hd₁,
             Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd₂'⟩, rfl,
        hst.lift (Term.app (C₁.plug u))
          (fun _ _ hr => stepWeakExp_iff.mpr (WeakClosure.appR _ (stepWeakExp_iff.mp hr)))⟩
  | esub C₁ y C₂ ih₁ ih₂ =>
    simp only [MultiWeakCtx.capturedVars_esub, Finset.mem_union, not_or] at hx
    have hxu : x ∉ u.fv := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
    have hd₂ : Disjoint (insert x C₂.capturedVars) u.fv :=
      Finset.disjoint_of_subset_left (Finset.insert_subset_insert x Finset.subset_union_right) hd
    rcases stepWeakExp_esub_iff.mp h with hr | ⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩
    · rcases rootExp_iff.mp hr with ⟨W, y₀, w, _, hy₀W, hdW, heq, rfl⟩
      have hw : C₂.plug (.var x) = w := (Term.esub_eq_esub_iff.mp heq).1; subst hw
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
        (insert x (insert y (insert y₀ (u.fv ∪ (C₁.plug (.var x)).fv ∪ (C₁.plug u).fv ∪
          (C₂.plug (.var x)).fv ∪ (C₂.plug u).fv ∪ (W.plug (.var y₀)).fv ∪
          (W.plug (C₂.plug (.var x))).fv))))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨hzx, _, _, ⟨⟨⟨⟨⟨⟨hzu, hzC₁x⟩, hzC₁u⟩, hzC₂x⟩, hzC₂u⟩, hzWy₀⟩, hzWw⟩⟩
      rcases weakCtx_swapVar_capturedVars hy₀W hdW hzC₂x with ⟨hWsw_z, hWsw_d⟩
      have hbase : ∀ (C₁' : MultiWeakCtx V), x ∉ C₁'.capturedVars →
          Disjoint (insert x C₁'.capturedVars) u.fv →
          C₁'.plug (.var x) = (W.swapVar y₀ z).plug (C₂.plug (.var x)) →
          x ∉ (MultiWeakCtx.esub C₁' z C₂).capturedVars ∧
          Disjoint (insert x (MultiWeakCtx.esub C₁' z C₂).capturedVars) u.fv ∧
          Term.esub (W.plug (C₂.plug (.var x))) y₀ (C₂.plug (.var x)) =
            (MultiWeakCtx.esub C₁' z C₂).plug (.var x) := by
        intro C₁' hxC₁' hdC₁' hC₁'x
        refine ⟨by simp only [MultiWeakCtx.capturedVars_esub, Finset.mem_union, not_or]
                   exact ⟨by split_ifs <;> simp [Ne.symm hzx, hxC₁'], hx.2⟩, (by
          rw [MultiWeakCtx.capturedVars_esub, ← Finset.insert_union]
          refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_of_subset_left
            (Finset.subset_insert x _) hd₂⟩
          split_ifs
          · exact Finset.disjoint_insert_left.mpr ⟨hxu, Finset.disjoint_insert_left.mpr
              ⟨hzu, Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdC₁'⟩⟩
          · simp [hxu]), (by
          simp only [MultiWeakCtx.plug_esub, hC₁'x]
          conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv
            (Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)) hzC₂x, WeakCtx.plug_swapVar]
          exact Term.esub_eq_esub_swap (Or.inr hzWw))⟩
      cases hH : C₁.hasHole
      · rcases weakCtx_compMulti_avoid (W.swapVar y₀ z) C₂ x z u hWsw_z hx.2 hd₂
          (Finset.disjoint_of_subset_left (Finset.subset_insert z _) hWsw_d) with
          ⟨W', hx', hd', hz', hdW', hAx, hzEq, hAu⟩
        rcases hbase (W'.compMulti C₂) hx' hd' hAx with ⟨h1, h2, h3⟩
        refine ⟨.esub (W'.compMulti C₂) z C₂, h1, h2, h3, ?_⟩
        have hC₁u : Term.esub (C₁.plug u) y (C₂.plug u) =
            Term.esub (W'.plug (.var z)) z (C₂.plug u) := by
          rw [← hzEq]
          have hzv : (Term.var y₀).swapVar y₀ z = .var z := by
            rw [Term.swapVar_var, Equiv.swap_apply_left]
          conv_rhs => arg 1; rw [← hzv, WeakCtx.plug_swapVar]
          rw [(Term.esub_eq_esub_swap (Or.inr hzWy₀)).symm,
            MultiWeakCtx.plug_eq_of_not_hasHole hH u (.var x)]
          exact esub_eq_esub_replace_rhs heq
        simp only [MultiWeakCtx.plug_esub, hC₁u, hAu]
        exact Relation.ReflTransGen.single (stepWeakExp_iff.mpr (WeakClosure.of_root
          (rootExp_iff.mpr ⟨W', z, C₂.plug u, trivial, hz',
            Finset.disjoint_insert_left.mpr ⟨hzC₂u, hdW'⟩, rfl, rfl⟩)))
      · simp only [hH, ↓reduceIte, Finset.mem_insert, not_or] at hx
        have hsub₁ : insert y C₁.capturedVars ⊆ (MultiWeakCtx.esub C₁ y C₂).capturedVars := by
          simp [hH]
        have hyu : y ∉ u.fv := Finset.disjoint_left.mp hd
          (Finset.mem_insert_of_mem (hsub₁ (Finset.mem_insert_self y _)))
        have hd₁ : Disjoint (insert x C₁.capturedVars) u.fv :=
          Finset.disjoint_of_subset_left (fun v hv => (Finset.mem_insert.mp hv).elim
            (fun h => h ▸ Finset.mem_insert_self _ _)
            (fun h => Finset.mem_insert_of_mem (hsub₁ (Finset.mem_insert_of_mem h)))) hd
        have heq' : (C₁.perm (Equiv.swap y z)).plug (.var x) = (W.swapVar y₀ z).plug (.var z) := by
          have hxsw : (Term.var x).perm (Equiv.swap y z) = .var x := by
            rw [Term.perm_var, Equiv.swap_apply_of_ne_of_ne hx.1.1 (Ne.symm hzx)]
          have hzsw : (Term.var y₀).swapVar y₀ z = .var z := by
            rw [Term.swapVar_var, Equiv.swap_apply_left]
          rw [← hxsw, MultiWeakCtx.plug_perm, ← term_swapVar_eq,
            esub_eq_swap_fresh heq hzC₁x hzWy₀]
          conv_rhs => rw [← hzsw, WeakCtx.plug_swapVar]
        have hC₁sw : Term.esub (C₁.plug u) y (C₂.plug u) =
            Term.esub ((C₁.perm (Equiv.swap y z)).plug u) z (C₂.plug u) := by
          have husw : u.perm (Equiv.swap y z) = u := by
            rw [← term_swapVar_eq]; exact Term.swapVar_eq_self_of_notMem_fv hyu hzu
          conv_rhs => arg 1; rw [← husw, MultiWeakCtx.plug_perm, ← term_swapVar_eq]
          exact Term.esub_eq_esub_swap (Or.inr hzC₁u)
        rcases multiWeakCtx_plug_eq_weakCtx_plug_var C₁ (Equiv.swap y z) (W.swapVar y₀ z)
          (fun h => absurd h.symm hzx)
          (by rw [MultiWeakCtx.capturedVars_perm]
              exact notMem_image_swap hx.1.2 hx.1.1 (Ne.symm hzx))
          hWsw_z hx.2
          (by rw [Finset.disjoint_insert_left, MultiWeakCtx.capturedVars_perm]
              exact ⟨hxu, disjoint_image_swap
                (Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd₁) hyu hzu⟩)
          hd₂ hWsw_d heq' with ⟨C₁', hxC₁', hdC₁', hC₁'x, hrest⟩
        rcases hbase C₁' hxC₁' hdC₁' hC₁'x with ⟨h1, h2, h3⟩
        refine ⟨.esub C₁' z C₂, h1, h2, h3, ?_⟩
        rcases hrest with heqU | ⟨W', hzW', hdW', hC₁u, hC₁'u⟩
        · simp only [MultiWeakCtx.plug_esub, hC₁sw, heqU]; exact Relation.ReflTransGen.refl
        · simp only [MultiWeakCtx.plug_esub, hC₁sw, hC₁u, hC₁'u]
          exact Relation.ReflTransGen.single (stepWeakExp_iff.mpr (WeakClosure.of_root
            (rootExp_iff.mpr ⟨W', z, C₂.plug u, trivial, hzW',
              Finset.disjoint_insert_left.mpr ⟨hzC₂u, hdW'⟩, rfl, rfl⟩)))
    · cases hH : C₁.hasHole
      · refine ⟨.esub (.const s₁) y C₂, by simp [hx.2], by simpa using hd₂, by simp,
          Relation.ReflTransGen.single ?_⟩
        simp only [MultiWeakCtx.plug_esub, MultiWeakCtx.plug_const]
        rw [MultiWeakCtx.plug_eq_of_not_hasHole hH u (.var x)]
        exact stepWeakExp_iff.mpr (WeakClosure.esubL y _ (stepWeakExp_iff.mp hs₁))
      · simp only [hH, ↓reduceIte, Finset.mem_insert, not_or] at hx
        have hsub₁ : insert y C₁.capturedVars ⊆ (MultiWeakCtx.esub C₁ y C₂).capturedVars := by
          simp [hH]
        have hyu : y ∉ u.fv := Finset.disjoint_left.mp hd
          (Finset.mem_insert_of_mem (hsub₁ (Finset.mem_insert_self y _)))
        have hd₁ : Disjoint (insert x C₁.capturedVars) u.fv :=
          Finset.disjoint_of_subset_left (fun v hv => (Finset.mem_insert.mp hv).elim
            (fun h => h ▸ Finset.mem_insert_self _ _)
            (fun h => Finset.mem_insert_of_mem (hsub₁ (Finset.mem_insert_of_mem h)))) hd
        rcases ih₁ hx.1.2 hd₁ hs₁ with ⟨C₁', hx₁', hd₁', rfl, hst⟩
        refine ⟨.esub C₁' y C₂, (by
          simp only [MultiWeakCtx.capturedVars_esub, Finset.mem_union, not_or]
          exact ⟨by split_ifs <;> simp [hx.1.1, hx₁'], hx.2⟩), (by
          rw [MultiWeakCtx.capturedVars_esub, ← Finset.insert_union]
          refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_of_subset_left
            (Finset.subset_insert x _) hd₂⟩
          split_ifs
          · exact Finset.disjoint_insert_left.mpr ⟨hxu, Finset.disjoint_insert_left.mpr
              ⟨hyu, Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd₁'⟩⟩
          · simp [hxu]), rfl,
          hst.lift (fun t => .esub t y (C₂.plug u))
            (fun _ _ hr => stepWeakExp_iff.mpr (WeakClosure.esubL y _ (stepWeakExp_iff.mp hr)))⟩
    · rcases ih₂ hx.2 hd₂ hs₂ with ⟨C₂', hx₂', hd₂', rfl, hst⟩
      refine ⟨.esub C₁ y C₂', by simp [hx.1, hx₂'], (by
        rw [MultiWeakCtx.capturedVars_esub, ← Finset.insert_union]
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left
             (Finset.insert_subset_insert x Finset.subset_union_left) hd,
           Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd₂'⟩), rfl,
        hst.lift (Term.esub (C₁.plug u) y)
          (fun _ _ hr => stepWeakExp_iff.mpr (WeakClosure.esubR _ y (stepWeakExp_iff.mp hr)))⟩

/-- Weak exponential reduction is locally confluent. -/
theorem isLocallyConfluent_stepWeakExp : Relation.IsLocallyConfluent (StepWeakExp (V := V)) := by
  have heq : (StepWeakExp (V := V)) = WeakClosure (RootExp fun _ => True) := by
    funext t t'; exact stepWeakExp_def t t'
  rw [heq]; intro t t₁ t₂ h₁ h₂
  have hroot : ∀ a b₁ b₂ : Term V, RootExp (fun _ => True) a b₁ →
      WeakClosure (RootExp fun _ => True) a b₂ →
      ∃ c, Relation.ReflTransGen (WeakClosure (RootExp fun _ => True)) b₁ c ∧
        Relation.ReflTransGen (WeakClosure (RootExp fun _ => True)) b₂ c := by
    intro a b₁ b₂ hr₁ h₂'
    rcases rootExp_iff.mp hr₁ with ⟨W₁, x, u, _, hxW₁, hdW₁, rfl, rfl⟩
    rcases stepWeakExp_esub_iff.mp (stepWeakExp_iff.mpr h₂') with
      hr₂ | ⟨a₂, ha₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · rcases rootExp_iff.mp hr₂ with ⟨W₂, x₂, u', _, hxW₂, hdW₂, heq₂, rfl⟩
      have hu' : u = u' := (Term.esub_eq_esub_iff.mp heq₂).1; subst hu'
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
        (u.fv ∪ (W₁.plug (.var x)).fv ∪ (W₁.plug u).fv ∪ (W₂.plug (.var x₂)).fv ∪ (W₂.plug u).fv)
      simp only [Finset.mem_union, not_or] at hz
      rcases hz with ⟨⟨⟨⟨hzu, h1x⟩, h1u⟩, h2x⟩, h2u⟩
      rcases weakCtx_swapVar_capturedVars hxW₁ hdW₁ hzu with ⟨hz₁, hd₁'⟩
      rcases weakCtx_swapVar_capturedVars hxW₂ hdW₂ hzu with ⟨hz₂, hd₂'⟩
      have h12 : ((W₁.swapVar x z).toMultiWeakCtx.perm 1).plug (.var z) =
          (W₂.swapVar x₂ z).plug (.var z) := by
        rw [MultiWeakCtx.perm_one, WeakCtx.plug_toMultiWeakCtx]
        have hx1 : (Term.var x).swapVar x z = .var z := by
          rw [Term.swapVar_var, Equiv.swap_apply_left]
        have hx2 : (Term.var x₂).swapVar x₂ z = .var z := by
          rw [Term.swapVar_var, Equiv.swap_apply_left]
        conv_lhs => rw [← hx1, WeakCtx.plug_swapVar]
        rw [esub_eq_swap_fresh heq₂ h1x h2x]; conv_rhs => rw [← hx2, WeakCtx.plug_swapVar]
      have hu₁ : (W₁.swapVar x z).plug u = (W₁.plug u).swapVar x z := by
        conv_lhs => rw [← Term.swapVar_eq_self_of_notMem_fv
          (Finset.disjoint_left.mp hdW₁ (Finset.mem_insert_self _ _)) hzu]
        exact WeakCtx.plug_swapVar _ _ _ _
      have hu₂ : (W₂.swapVar x₂ z).plug u = (W₂.plug u).swapVar x₂ z := by
        conv_lhs => rw [← Term.swapVar_eq_self_of_notMem_fv
          (Finset.disjoint_left.mp hdW₂ (Finset.mem_insert_self _ _)) hzu]
        exact WeakCtx.plug_swapVar _ _ _ _
      have heq_b₁ : Term.esub (W₁.plug u) x u = Term.esub ((W₁.swapVar x z).plug u) z u := by
        rw [hu₁]; exact Term.esub_eq_esub_swap (Or.inr h1u)
      have heq_b₂ : Term.esub (W₂.plug u) x₂ u = Term.esub ((W₂.swapVar x₂ z).plug u) z u := by
        rw [hu₂]; exact Term.esub_eq_esub_swap (Or.inr h2u)
      rcases multiWeakCtx_plug_eq_weakCtx_plug_var (W₁.swapVar x z).toMultiWeakCtx 1
        (W₂.swapVar x₂ z) (C₂ := .const u) (fun _ => rfl)
        (by simpa [MultiWeakCtx.perm_one] using hz₁) hz₂ (by simp)
        (by simpa [MultiWeakCtx.perm_one] using hd₁') (by simp [hzu])
        (by simpa using hd₂') h12 with ⟨C₁', hzC₁', hdC₁', hC₁'z, hrest⟩
      simp only [MultiWeakCtx.plug_const, MultiWeakCtx.perm_one,
        WeakCtx.plug_toMultiWeakCtx] at hC₁'z hrest
      have hstep₂ : Relation.ReflTransGen (WeakClosure (RootExp fun _ => True))
          (.esub (W₂.plug u) x₂ u) (.esub (C₁'.plug u) z u) := by
        rw [heq_b₂, ← hC₁'z]
        have hexp := esub_multiWeakCtx_stepWeakExp C₁' z u hzC₁' hdC₁'; rwa [heq] at hexp
      rcases hrest with hEq | ⟨W', hzW', hdW', hW'z, hW'u⟩
      · exact ⟨.esub (C₁'.plug u) z u, by rw [heq_b₁, hEq], hstep₂⟩
      · refine ⟨.esub (C₁'.plug u) z u, ?_, hstep₂⟩
        rw [heq_b₁, hW'z, hW'u]
        exact Relation.ReflTransGen.single (WeakClosure.of_root (rootExp_iff.mpr
          ⟨W', z, u, trivial, hzW', Finset.disjoint_insert_left.mpr ⟨hzu, hdW'⟩, rfl, rfl⟩))
    · rcases multiWeakCtx_stepWeakExp W₁.toMultiWeakCtx x u
        (by simpa using hxW₁) (by simpa using hdW₁) (by simpa using ha₂) with
        ⟨C', hxC', hdC', rfl, hst⟩
      refine ⟨.esub (C'.plug u) x u, ?_, ?_⟩
      · rw [heq] at hst; simpa using reflTransGen_weakClosure_plug (.esubL .hole x u) hst
      · have hexp := esub_multiWeakCtx_stepWeakExp C' x u hxC' hdC'; rwa [heq] at hexp
    · refine ⟨.esub (W₁.plug u₂) x u₂,
        Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single
            (WeakClosure.esubL x u (WeakClosure.plug W₁ (stepWeakExp_iff.mp hu₂))))
          (Relation.ReflTransGen.single
            (WeakClosure.esubR (W₁.plug u₂) x (stepWeakExp_iff.mp hu₂))),
        Relation.ReflTransGen.single (WeakClosure.of_root (rootExp_iff.mpr
          ⟨W₁, x, u₂, trivial, hxW₁, Finset.disjoint_of_subset_right hu₂.fv_subset hdW₁, rfl,
            rfl⟩))⟩
  exact weakClosure_commute_of_root rootExp_not_var rootExp_not_lam
    (fun π _ _ h => h.perm π fun _ _ => trivial) (fun _ _ h => h.fv_subset)
    (fun π _ _ h => h.perm π fun _ _ => trivial) (fun _ _ h => h.fv_subset)
    (fun _ _ h => Relation.ReflTransGen.single h) (fun _ _ h => Relation.ReflTransGen.single h)
    (fun W _ _ h => reflTransGen_weakClosure_plug W h)
    (fun W _ _ h => reflTransGen_weakClosure_plug W h)
    hroot (fun a b₁ b₂ h₁' hr₂ => let ⟨c, hc₁, hc₂⟩ := hroot a b₂ b₁ hr₂ h₁'; ⟨c, hc₂, hc₁⟩)
    t t₁ t₂ h₁ h₂

/-! ## Section 3: Substitution-Context Inversion Helpers -/

private lemma weakCtx_fv_subset_plug (W : WeakCtx V) (t : Term V) : W.fv ⊆ (W.plug t).fv := by
  induction W with
  | hole => simp
  | appL W r ih =>
    simp only [WeakCtx.fv_appL, WeakCtx.plug_appL, Term.fv_app]
    exact Finset.union_subset_union_left ih
  | appR l W ih =>
    simp only [WeakCtx.fv_appR, WeakCtx.plug_appR, Term.fv_app]
    exact Finset.union_subset_union_right ih
  | esubL W y r ih =>
    simp only [WeakCtx.fv_esubL, WeakCtx.plug_esubL, Term.fv_esub]
    exact Finset.union_subset_union_left (Finset.erase_subset_erase y ih)
  | esubR l y W ih =>
    simp only [WeakCtx.fv_esubR, WeakCtx.plug_esubR, Term.fv_esub]
    exact Finset.union_subset_union_right ih

private lemma weakCtx_fv_plug_subset_plug (W : WeakCtx V) (t u : Term V) :
    (W.plug u).fv ⊆ (W.plug t).fv ∪ u.fv := by
  intro v hv
  rcases Finset.mem_union.mp (WeakCtx.fv_plug_subset W u hv) with hvu | hvW
  · exact Finset.mem_union_right _ hvu
  · exact Finset.mem_union_left _ (weakCtx_fv_subset_plug W t hvW)

/-- Structural overlap between a substitution context `L⟨a⟩` and a weak context `W⟨x⟩`:
either `x` occurs shallowly inside `a`, or `x` occurs inside one of the substitution bodies
of `L`, preserving the substitution context under plugging an alternative term `s`. -/
theorem subCtx_plug_eq_weakCtx_plug_var (L : SubCtx V) :
    ∀ (π : Equiv.Perm V) (W : WeakCtx V) {a s : Term V} {x : V} {S U : Finset V},
      x ∉ W.capturedVars → Disjoint (L.perm π).capturedVars S →
      Disjoint (insert x W.capturedVars) U → (L.perm π).plug a = W.plug (.var x) →
      (∃ (σ : Equiv.Perm V) (L' : SubCtx V) (W₁ : WeakCtx V), σ x = x ∧ (∀ v ∈ S, σ v = v) ∧
        Disjoint L'.capturedVars S ∧ x ∉ W₁.capturedVars ∧ Disjoint (insert x W₁.capturedVars) U ∧
        a.perm σ = W₁.plug (.var x) ∧ (L.perm π).plug s = L'.plug (s.perm σ) ∧
        ∀ u : Term V, u.fv ⊆ U → W.plug u = L'.plug (W₁.plug u)) ∨
      (∃ (σ : Equiv.Perm V) (W' : WeakCtx V), σ x = x ∧ (∀ v ∈ S, σ v = v) ∧
        x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        (L.perm π).plug s = W'.plug (.var x) ∧
        ∀ u : Term V, u.fv ⊆ U → ∃ L' : SubCtx V, Disjoint L'.capturedVars S ∧
          W.plug u = L'.plug (a.perm σ) ∧ L'.plug (s.perm σ) = W'.plug u) := by
  induction L with
  | hole =>
    intro π W a s x S U hxW _ hdW heq
    exact Or.inl ⟨1, .hole, W, rfl, fun _ _ => rfl, by simp, hxW, hdW,
      by simpa [SubCtx.perm_hole] using heq, by simp [SubCtx.perm_hole, Term.perm_one],
      fun _ _ => by simp⟩
  | esub L₁ y w ih =>
    intro π W a s x S U hxW hdL hdW heq
    simp only [SubCtx.perm_esub, SubCtx.capturedVars_esub, Finset.disjoint_insert_left,
      SubCtx.plug_esub] at hdL heq
    cases W with
    | hole | appL _ _ | appR _ _ => simp at heq
    | esubR l y₀ W₁ =>
      simp only [WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at hxW hdW heq
      have hwx : w.perm π = W₁.plug (.var x) := (Term.esub_eq_esub_iff.mp heq).1
      refine Or.inr ⟨1, .esubR ((L₁.perm π).plug s) (π y) W₁, rfl, fun _ _ => rfl,
        by simpa using hxW, by simpa using hdW, by simp [SubCtx.perm_esub, hwx], fun u _ =>
          ⟨.esub (L₁.perm π) (π y) (W₁.plug u),
            by simp [Finset.disjoint_insert_left, hdL.1, hdL.2],
            (by rw [WeakCtx.plug_esubR, SubCtx.plug_esub, Term.perm_one]
                exact (esub_eq_esub_replace_rhs heq).symm),
            by simp [Term.perm_one]⟩⟩
    | esubL W₁ y₀ w₀ =>
      simp only [WeakCtx.plug_esubL, WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
        Finset.disjoint_insert_left] at hxW hdW heq
      have hww : w.perm π = w₀ := (Term.esub_eq_esub_iff.mp heq).1
      have hxne : x ≠ π y := by
        have hxW₁ : x ∈ (W₁.plug (.var x)).fv := Term.ofv_subset_fv _
          (WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp [Term.ofv_var]) hxW.2)
        rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨h, _⟩ | ⟨_, hnot, _⟩
        · exact h ▸ hxW.1
        · intro h; exact hnot (h ▸ hxW₁)
      obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
        (insert x (insert (π y) (insert y₀ (S ∪ U ∪ ((L₁.perm π).plug a).fv ∪
          ((L₁.perm π).plug s).fv ∪ (W₁.plug (.var x)).fv ∪ W₁.fv))))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
      rcases hy' with ⟨hy'x, _, _, ⟨⟨⟨⟨⟨hy'S, hy'U⟩, hy'a⟩, hy's⟩, hy'Wx⟩, hy'W₁⟩⟩
      let τ : Equiv.Perm V := Equiv.swap (π y) y'
      have hτx : τ x = x := Equiv.swap_apply_of_ne_of_ne hxne (Ne.symm hy'x)
      have hτS : ∀ v ∈ S, τ v = v := fun v hv =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hdL.1 (h ▸ hv)) (fun h => hy'S (h ▸ hv))
      have hL₁' : L₁.perm (τ * π) = (L₁.perm π).perm τ := SubCtx.perm_mul τ π L₁
      have heq' : (L₁.perm (τ * π)).plug (a.perm τ) = (W₁.swapVar y₀ y').plug (.var x) := by
        rw [hL₁', SubCtx.plug_perm, ← term_swapVar_eq, esub_eq_swap_fresh heq hy'a hy'Wx]
        have hxsw : (Term.var x).swapVar y₀ y' = .var x := by
          rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hxW.1 (Ne.symm hy'x)]
        conv_rhs => rw [← hxsw, WeakCtx.plug_swapVar]
      have hW₁_u : ∀ u : Term V, u.fv ⊆ U →
          Term.esub (W₁.plug u) y₀ w₀ = Term.esub ((W₁.swapVar y₀ y').plug u) y' w₀ := by
        intro u hu
        have hy₀u : y₀ ∉ u.fv := fun h => hdW.2.1 (hu h)
        have hy'u : y' ∉ u.fv := fun h => hy'U (hu h)
        conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv hy₀u hy'u, WeakCtx.plug_swapVar]
        exact Term.esub_eq_esub_swap (Or.inr fun h =>
          (Finset.mem_union.mp (WeakCtx.fv_plug_subset W₁ u h)).elim hy'u hy'W₁)
      have hLs : ((SubCtx.esub L₁ y w).perm π).plug s =
          Term.esub ((L₁.perm (τ * π)).plug (s.perm τ)) y' w₀ := by
        rw [SubCtx.perm_esub, SubCtx.plug_esub, hL₁', SubCtx.plug_perm, ← term_swapVar_eq, hww]
        exact Term.esub_eq_esub_swap (Or.inr hy's)
      rcases ih (τ * π) (W₁.swapVar y₀ y') (a := a.perm τ) (s := s.perm τ)
        (by rw [WeakCtx.capturedVars_swapVar]; exact notMem_image_swap hxW.2 hxW.1 (Ne.symm hy'x))
        (by rw [hL₁', SubCtx.capturedVars_perm]; exact disjoint_image_swap hdL.2 hdL.1 hy'S)
        (by rw [Finset.disjoint_insert_left, WeakCtx.capturedVars_swapVar]
            exact ⟨hdW.1, disjoint_image_swap hdW.2.2 hdW.2.1 hy'U⟩) heq' with
        ⟨σ, L₁', W₂, hσx, hσS, hdL₁', hxW₂, hdW₂, ha', hs', hu'⟩ |
        ⟨σ, W₁', hσx, hσS, hxW₁', hdW₁', hs', hu'⟩
      · refine Or.inl ⟨σ * τ, .esub L₁' y' w₀, W₂, by simp [hτx, hσx],
          fun v hv => by simp [hτS v hv, hσS v hv],
          by simp [Finset.disjoint_insert_left, hy'S, hdL₁'], hxW₂, hdW₂,
          by rw [Term.perm_mul, ha'], by rw [Term.perm_mul, hLs, hs', SubCtx.plug_esub],
          fun u hu => by rw [WeakCtx.plug_esubL, hW₁_u u hu, hu' u hu, SubCtx.plug_esub]⟩
      · refine Or.inr ⟨σ * τ, .esubL W₁' y' w₀, by simp [hτx, hσx],
          fun v hv => by simp [hτS v hv, hσS v hv], by simp [Ne.symm hy'x, hxW₁'],
          by simp [Finset.disjoint_insert_left, hdW.1, hy'U,
            Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdW₁'],
          by rw [hLs, hs', WeakCtx.plug_esubL], fun u hu => ?_⟩
        rcases hu' u hu with ⟨L₁', hdL₁', hWu, hsu⟩
        exact ⟨.esub L₁' y' w₀, by simp [Finset.disjoint_insert_left, hy'S, hdL₁'],
          by rw [WeakCtx.plug_esubL, hW₁_u u hu, hWu, Term.perm_mul, SubCtx.plug_esub],
          by rw [Term.perm_mul, SubCtx.plug_esub, hsu, WeakCtx.plug_esubL]⟩

/-- Inversion of a weak exponential step out of a plugged substitution context `L⟨a⟩` when
`L` captures no shallow free variable of `a`: either the step occurs inside `a`, or it
occurs inside `L` and lifts uniformly to any plugged term `s`. -/
theorem subCtx_plug_stepWeakExp_inv (L : SubCtx V) {a b : Term V} {S : Finset V}
    (hLS : Disjoint L.capturedVars S) (ha : Disjoint L.capturedVars a.ofv)
    (h : StepWeakExp (L.plug a) b) :
    (∃ a', StepWeakExp a a' ∧ b = L.plug a') ∨
    ∀ s : Term V, ∃ (L' : SubCtx V) (σ : Equiv.Perm V), (∀ v ∈ S, σ v = v) ∧
      Disjoint L'.capturedVars S ∧ b = L'.plug (a.perm σ) ∧
      StepWeakExp (L.plug s) (L'.plug (s.perm σ)) := by
  induction L generalizing b with
  | hole => exact Or.inl ⟨b, by simpa using h, by simp⟩
  | esub L₁ y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hLS ha h
    rcases stepWeakExp_esub_iff.mp h with hr | ⟨a₁, ha₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
    · rcases rootExp_iff.mp hr with ⟨W, y₀, w', _, hy₀W, hdW, heq, rfl⟩
      have hw : w = w' := (Term.esub_eq_esub_iff.mp heq).1; subst hw
      refine Or.inr fun s => ?_
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
        (insert y (insert y₀ (S ∪ w.fv ∪ (L₁.plug a).fv ∪ (L₁.plug s).fv ∪
          (W.plug (.var y₀)).fv ∪ W.fv)))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨_, _, ⟨⟨⟨⟨⟨hzS, hzw⟩, hzLa⟩, hzLs⟩, hzWy₀⟩, hzW⟩⟩
      let τ : Equiv.Perm V := Equiv.swap y z
      have hτS : ∀ v ∈ S, τ v = v := fun v hv =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hLS.1 (h ▸ hv)) (fun h => hzS (h ▸ hv))
      have hzWsw := weakCtx_swapVar_capturedVars hy₀W hdW hzw
      have heq' : (L₁.perm τ).plug (a.perm τ) = (W.swapVar y₀ z).plug (.var z) := by
        rw [SubCtx.plug_perm, ← term_swapVar_eq, esub_eq_swap_fresh heq hzLa hzWy₀]
        have hzsw : (Term.var y₀).swapVar y₀ z = .var z := by
          rw [Term.swapVar_var, Equiv.swap_apply_left]
        conv_rhs => rw [← hzsw, WeakCtx.plug_swapVar]
      rcases subCtx_plug_eq_weakCtx_plug_var L₁ τ (W.swapVar y₀ z) (a := a.perm τ) (s := s.perm τ)
        hzWsw.1 (by rw [SubCtx.capturedVars_perm]; exact disjoint_image_swap hLS.2 hLS.1 hzS)
        hzWsw.2 heq' with
        ⟨σ, _, W₁, hσz, _, _, hzW₁, _, haW, _, _⟩ | ⟨σ, W', _, hσS, hzW', hdW', hsW', hu'⟩
      · exfalso
        have hmem : z ∈ ((a.perm τ).perm σ).ofv := by
          rw [haW]; exact WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp [Term.ofv_var]) hzW₁
        rw [Term.ofv_perm, Term.ofv_perm, Finset.mem_image] at hmem
        rcases hmem with ⟨v₁, hv₁, hv₁z⟩; rcases Finset.mem_image.mp hv₁ with ⟨v, hv, rfl⟩
        have hv₁_eq : τ v = z := σ.injective (hv₁z.trans hσz.symm)
        have hvy : v = y := τ.injective (hv₁_eq.trans (Equiv.swap_apply_left y z).symm)
        exact ha.1 (hvy ▸ hv)
      · rcases hu' w (Finset.Subset.refl _) with ⟨L₁', hdL₁', hWw, hsu⟩
        have hres : Term.esub (W.plug w) y₀ w = Term.esub (L₁'.plug (a.perm (σ * τ))) z w := by
          rw [Term.perm_mul, ← hWw]
          conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv
            (Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)) hzw, WeakCtx.plug_swapVar]
          exact Term.esub_eq_esub_swap (Or.inr fun h =>
            (Finset.mem_union.mp (WeakCtx.fv_plug_subset W w h)).elim hzw hzW)
        refine ⟨.esub L₁' z w, σ * τ, fun v hv => by simp [hτS v hv, hσS v hv],
          by simp [Finset.disjoint_insert_left, hzS, hdL₁'],
          by rw [SubCtx.plug_esub, hres], ?_⟩
        rw [SubCtx.plug_esub, SubCtx.plug_esub, Term.perm_mul, hsu]
        have hLs : Term.esub (L₁.plug s) y w = Term.esub (W'.plug (.var z)) z w := by
          rw [← hsW', SubCtx.plug_perm, ← term_swapVar_eq]
          exact Term.esub_eq_esub_swap (Or.inr hzLs)
        rw [hLs]
        exact stepWeakExp_iff.mpr (WeakClosure.of_root (rootExp_iff.mpr
          ⟨W', z, w, trivial, hzW', hdW', rfl, rfl⟩))
    · rcases ih hLS.2 ha.2 ha₁ with ⟨a', ha', rfl⟩ | hL'
      · exact Or.inl ⟨a', ha', by rw [SubCtx.plug_esub]⟩
      · refine Or.inr fun s => ?_
        rcases hL' s with ⟨L₁', σ, hσS, hdL₁', rfl, hst⟩
        exact ⟨.esub L₁' y w, σ, hσS, by simp [Finset.disjoint_insert_left, hLS.1, hdL₁'],
          by rw [SubCtx.plug_esub], by rw [SubCtx.plug_esub, SubCtx.plug_esub]
                                       exact stepWeakExp_iff.mpr
                                         (WeakClosure.esubL y w (stepWeakExp_iff.mp hst))⟩
    · refine Or.inr fun s => ⟨.esub L₁ y w₁, 1, fun _ _ => rfl,
        by simp [Finset.disjoint_insert_left, hLS.1, hLS.2],
        by simp [Term.perm_one], by rw [Term.perm_one, SubCtx.plug_esub, SubCtx.plug_esub]
                                    exact stepWeakExp_iff.mpr
                                      (WeakClosure.esubR (L₁.plug s) y (stepWeakExp_iff.mp hw₁))⟩

end

end LinearSubstitutionCalculus
