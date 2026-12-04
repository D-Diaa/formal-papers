module

public import PaperLib.Computability.LambdaCalculus.SillyStrategy
public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus
public import PaperLib.Computability.LambdaCalculus.WeakSillyConfluence
public import PaperLib.Computability.LambdaCalculus.WeakSillyPostponement

/-!
# Call-by-Silly Strategy: Answer Normalization and GC Diamond Property

This module establishes the rewriting properties of call-by-silly garbage collection by value
(`StepCbSGCVal`) and call-by-name garbage collection by value (`NameClosure RootGCVal`):

1. **Answer invariance and strict-answer normalization**: `IsAnswer.stepCbSGCVal_inv`,
   `IsAnswer.stepCbSGCVal`, `IsAnswer.stepWeakGCVal_iff_stepCbSGCVal`, and
   `IsAnswer.exists_stepCbSGCVal_to_isStrictAnswer`.
2. **Context-closure inversion lemmas**: `NameClosure.app_iff`, `NameClosure.esub_iff`,
   `AuxClosure.esub_iff`, `SillyClosure.app_iff`, and `SillyClosure.esub_iff`.
3. **Diamond property**: `isDiamond_stepNameGCVal` and `isDiamond_stepCbSGCVal`.
-/

public section

namespace LinearSubstitutionCalculus

universe u

section
variable {V : Type u} [DecidableEq V]

private lemma NameClosure.not_var {R : Term V → Term V → Prop}
    (hR : ∀ x r', ¬ R (.var x) r') (x : V) (t' : Term V) : ¬ NameClosure R (.var x) t' :=
  fun h => WeakClosure.not_var hR x t' h.weakClosure

private lemma NameClosure.not_lam {R : Term V → Term V → Prop}
    (hR : ∀ x t r', ¬ R (.lam x t) r') (x : V) (t t' : Term V) :
    ¬ NameClosure R (.lam x t) t' :=
  fun h => WeakClosure.not_lam hR x t t' h.weakClosure

private lemma SillyClosure.not_var {R : Term V → Term V → Prop}
    (hR : ∀ x r', ¬ R (.var x) r') (x : V) (t' : Term V) : ¬ SillyClosure R (.var x) t' :=
  fun h => WeakClosure.not_var hR x t' h.weakClosure

private lemma SillyClosure.not_lam {R : Term V → Term V → Prop}
    (hR : ∀ x t r', ¬ R (.lam x t) r') (x : V) (t t' : Term V) :
    ¬ SillyClosure R (.lam x t) t' :=
  fun h => WeakClosure.not_lam hR x t t' h.weakClosure

private lemma sillyClosure_iff_auxClosure_nameClosure {R : Term V → Term V → Prop}
    {t t' : Term V} : SillyClosure R t t' ↔ AuxClosure (NameClosure R) t t' := by
  rw [sillyClosure_iff, auxClosure_iff]
  constructor
  · rintro ⟨⟨A, N⟩, r, r', hr, rfl, rfl⟩
    exact ⟨A, N.plug r, N.plug r', nameClosure_iff.mpr ⟨N, r, r', hr, rfl, rfl⟩,
      by simp [SillyCtx.plug_mk], by simp [SillyCtx.plug_mk]⟩
  · rintro ⟨A, m, m', hm, rfl, rfl⟩
    rcases nameClosure_iff.mp hm with ⟨N, r, r', hr, rfl, rfl⟩
    exact ⟨⟨A, N⟩, r, r', hr, by simp [SillyCtx.plug_mk], by simp [SillyCtx.plug_mk]⟩

end

section
variable {V : Type u} [DecidableEq V] [Infinite V]

/-! ## Section 1: Answer Invariance and Strict-Answer Normalization -/

private lemma isAnswer_rootGCVal {r r' : Term V} (ha : IsAnswer r) (h : RootGCVal r r') :
    IsAnswer r' := by
  rcases rootGCVal_iff.mp h with ⟨L, t, v, x, _, _, hd, rfl, rfl⟩
  clear hd h
  rcases ha.esub_inv with ⟨ht, hLv⟩
  clear ha
  induction L with
  | hole => simpa using ht
  | esub L₁ y u ih =>
    simp only [SubCtx.plug_esub] at hLv ⊢
    rcases hLv.esub_inv with ⟨hL₁, hu⟩
    exact .esub y (ih hL₁) hu

private lemma isAnswer_stepWeakGCVal {a a' : Term V} (ha : IsAnswer a) (h : StepWeakGCVal a a') :
    IsAnswer a' := by
  have h' := weakClosure_iff.mp (stepWeakGCVal_iff.mp h)
  clear h
  rcases h' with ⟨W, r, r', hr, rfl, rfl⟩
  induction W with
  | hole => simpa using isAnswer_rootGCVal (by simpa using ha) hr
  | appL W₁ u => simp only [WeakCtx.plug_appL] at ha; exact absurd ha (IsAnswer.not_app _ _)
  | appR s W₁ => simp only [WeakCtx.plug_appR] at ha; exact absurd ha (IsAnswer.not_app _ _)
  | esubL W₁ x u ih =>
    simp only [WeakCtx.plug_esubL] at ha ⊢
    rcases ha.esub_inv with ⟨hW₁, hu⟩
    exact .esub x (ih hW₁) hu
  | esubR s x W₁ ih =>
    simp only [WeakCtx.plug_esubR] at ha ⊢
    rcases ha.esub_inv with ⟨hs, hW₁⟩
    exact .esub x hs (ih hW₁)

private lemma isAnswer_rootGCVal_inv {r r' : Term V} (h : RootGCVal r r') (ha : IsAnswer r') :
    IsAnswer r := by
  rcases rootGCVal_iff.mp h with ⟨L, t, v, x, hv, _, hd, rfl, rfl⟩
  clear hd h
  induction L with
  | hole => simp only [SubCtx.plug_hole] at ha ⊢; exact .esub x ha (.val hv)
  | esub L₁ y u ih =>
    simp only [SubCtx.plug_esub] at ha ⊢
    rcases ha.esub_inv with ⟨hL₁, hu⟩
    rcases (ih hL₁).esub_inv with ⟨ht, hLv⟩
    exact .esub x ht (.esub y hLv hu)

private lemma isAnswer_stepWeakGCVal_inv {t a : Term V} (h : StepWeakGCVal t a)
    (ha : IsAnswer a) : IsAnswer t := by
  have h' := weakClosure_iff.mp (stepWeakGCVal_iff.mp h)
  clear h
  rcases h' with ⟨W, r, r', hr, rfl, rfl⟩
  induction W with
  | hole => simpa using isAnswer_rootGCVal_inv hr (by simpa using ha)
  | appL W₁ u => simp only [WeakCtx.plug_appL] at ha; exact absurd ha (IsAnswer.not_app _ _)
  | appR s W₁ => simp only [WeakCtx.plug_appR] at ha; exact absurd ha (IsAnswer.not_app _ _)
  | esubL W₁ x u ih =>
    simp only [WeakCtx.plug_esubL] at ha ⊢
    rcases ha.esub_inv with ⟨hW₁, hu⟩
    exact .esub x (ih hW₁) hu
  | esubR s x W₁ ih =>
    simp only [WeakCtx.plug_esubR] at ha ⊢
    rcases ha.esub_inv with ⟨hs, hW₁⟩
    exact .esub x hs (ih hW₁)

/-- Answers are reflected backwards under `StepCbSGCVal`. -/
theorem IsAnswer.stepCbSGCVal_inv {t a : Term V} (h : StepCbSGCVal t a) (ha : IsAnswer a) :
    IsAnswer t :=
  isAnswer_stepWeakGCVal_inv h.stepWeakGCVal ha

/-- Answers are preserved forwards under `StepCbSGCVal`. -/
theorem IsAnswer.stepCbSGCVal {a a' : Term V} (ha : IsAnswer a) (h : StepCbSGCVal a a') :
    IsAnswer a' :=
  isAnswer_stepWeakGCVal ha h.stepWeakGCVal

private lemma weakCtx_exists_auxCtx_of_isAnswer_plug (W : WeakCtx V) {t : Term V}
    (ha : IsAnswer (W.plug t)) : ∃ A : AuxCtx V, W = A.toWeakCtx := by
  induction W with
  | hole => exact ⟨.hole, by simp⟩
  | appL W₁ u => simp only [WeakCtx.plug_appL] at ha; exact absurd ha (IsAnswer.not_app _ _)
  | appR s W₁ => simp only [WeakCtx.plug_appR] at ha; exact absurd ha (IsAnswer.not_app _ _)
  | esubL W₁ x u ih =>
    simp only [WeakCtx.plug_esubL] at ha
    rcases ih ha.esub_inv.1 with ⟨A₁, rfl⟩
    exact ⟨.esubL A₁ x u, by simp⟩
  | esubR s x W₁ ih =>
    simp only [WeakCtx.plug_esubR] at ha
    rcases ha.esub_inv with ⟨hs, hW₁⟩
    rcases ih hW₁ with ⟨A₁, rfl⟩
    exact ⟨.ansEsub s hs x A₁, by simp⟩

/-- On answers, weak garbage collection by value coincides with call-by-silly garbage collection
by value. -/
theorem IsAnswer.stepWeakGCVal_iff_stepCbSGCVal {a t' : Term V} (ha : IsAnswer a) :
    StepWeakGCVal a t' ↔ StepCbSGCVal a t' := by
  refine ⟨fun h => ?_, fun h => h.stepWeakGCVal⟩
  rcases weakClosure_iff.mp (stepWeakGCVal_iff.mp h) with ⟨W, r, r', hr, rfl, rfl⟩
  rcases weakCtx_exists_auxCtx_of_isAnswer_plug W ha with ⟨A, rfl⟩
  simp only [AuxCtx.plug_toWeakCtx]
  exact stepCbSGCVal_iff.mpr (SillyClosure.of_auxClosure
    (auxClosure_iff.mpr ⟨A, r, r', hr, rfl, rfl⟩))

/-- Every answer reduces via `StepCbSGCVal` to a strict answer. -/
theorem IsAnswer.exists_stepCbSGCVal_to_isStrictAnswer {a : Term V} (ha : IsAnswer a) :
    ∃ s, IsStrictAnswer s ∧ Relation.ReflTransGen StepCbSGCVal a s := by
  rcases ha.exists_stepWeakGCVal_to_isStrictAnswer with ⟨s, hweak, hs⟩
  refine ⟨s, hs, ?_⟩
  induction hweak using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hxy _ ih =>
    exact .head ((ha.stepWeakGCVal_iff_stepCbSGCVal).mp hxy) (ih (isAnswer_stepWeakGCVal ha hxy))

/-! ## Section 2: Closure Inversion and Diamond Property of `StepCbSGCVal` -/

omit [Infinite V] in
/-- Inversion of `NameClosure` on an application. -/
theorem NameClosure.app_iff {R : Term V → Term V → Prop} {t u t' : Term V} :
    NameClosure R (.app t u) t' ↔
      R (.app t u) t' ∨ (∃ t₁, NameClosure R t t₁ ∧ t' = .app t₁ u) := by
  rw [nameClosure_iff]
  constructor
  · rintro ⟨N, r, r', hr, heq, rfl⟩; cases N with
    | hole => simp only [NameCtx.plug_hole] at heq ⊢; exact Or.inl (heq ▸ hr)
    | appL N₁ v =>
      simp only [NameCtx.plug_appL, Term.app_inj] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact Or.inr ⟨N₁.plug r', nameClosure_iff.mpr ⟨N₁, r, r', hr, rfl, rfl⟩,
        by simp [NameCtx.plug_appL]⟩
    | esubL _ _ _ =>
      exact False.elim (Term.app_ne_esub _ _ _ _ _ (by simpa only [NameCtx.plug_esubL] using heq))
  · rintro (h | ⟨_, ht, rfl⟩)
    · exact nameClosure_iff.mp (NameClosure.of_root h)
    · simpa using nameClosure_iff.mp (ht.plug (.appL .hole u))

/-- Inversion of `NameClosure` on an explicit substitution. -/
theorem NameClosure.esub_iff {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t u t' : Term V} {x : V} :
    NameClosure R (.esub t x u) t' ↔
      R (.esub t x u) t' ∨ (∃ t₁, NameClosure R t t₁ ∧ t' = .esub t₁ x u) := by
  rw [nameClosure_iff]
  constructor
  · rintro ⟨N, r, r', hr, heq, rfl⟩; cases N with
    | hole => simp only [NameCtx.plug_hole] at heq ⊢; exact Or.inl (heq ▸ hr)
    | appL _ _ =>
      exact False.elim (Term.esub_ne_app _ _ _ _ _ (by simpa only [NameCtx.plug_appL] using heq))
    | esubL N₁ y v =>
      simp only [NameCtx.plug_esubL] at heq ⊢
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hxN, rfl⟩⟩
      · exact Or.inr ⟨N₁.plug r', nameClosure_iff.mpr ⟨N₁, r, r', hr, rfl, rfl⟩, rfl⟩
      · have hxr' : x ∉ (N₁.plug r').fv := fun hm =>
          hxN ((NameClosure.fv_subset hfv (nameClosure_iff.mpr ⟨N₁, r, r', hr, rfl, rfl⟩)) hm)
        refine Or.inr ⟨(N₁.swapVar y x).plug (r'.swapVar y x),
          nameClosure_iff.mpr ⟨N₁.swapVar y x, r.swapVar y x, r'.swapVar y x,
            by simpa only [Term.swapVar_apply] using hperm (Equiv.swap y x) r r' hr,
            by simp, rfl⟩, ?_⟩
        rw [NameCtx.plug_swapVar]; exact Term.esub_eq_esub_swap (Or.inr hxr')
  · rintro (h | ⟨_, ht, rfl⟩)
    · exact nameClosure_iff.mp (NameClosure.of_root h)
    · simpa using nameClosure_iff.mp (ht.plug (.esubL .hole x u))

/-- Inversion of `AuxClosure` on an explicit substitution. -/
theorem AuxClosure.esub_iff {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t u t' : Term V} {x : V} :
    AuxClosure R (.esub t x u) t' ↔
      R (.esub t x u) t' ∨ (∃ t₁, AuxClosure R t t₁ ∧ t' = .esub t₁ x u) ∨
      (IsAnswer t ∧ ∃ u₁, AuxClosure R u u₁ ∧ t' = .esub t x u₁) := by
  rw [auxClosure_iff]
  constructor
  · rintro ⟨A, r, r', hr, heq, rfl⟩; cases A with
    | hole => simp only [AuxCtx.plug_hole] at heq ⊢; exact Or.inl (heq ▸ hr)
    | esubL A₁ y v =>
      simp only [AuxCtx.plug_esubL] at heq ⊢
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hxA, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨A₁.plug r', auxClosure_iff.mpr ⟨A₁, r, r', hr, rfl, rfl⟩, rfl⟩)
      · have hxr' : x ∉ (A₁.plug r').fv := fun hm =>
          hxA ((AuxClosure.fv_subset hfv (auxClosure_iff.mpr ⟨A₁, r, r', hr, rfl, rfl⟩)) hm)
        refine Or.inr (Or.inl ⟨(A₁.swapVar y x).plug (r'.swapVar y x),
          auxClosure_iff.mpr ⟨A₁.swapVar y x, r.swapVar y x, r'.swapVar y x,
            by simpa only [Term.swapVar_apply] using hperm (Equiv.swap y x) r r' hr,
            by rw [AuxCtx.plug_swapVar], rfl⟩, ?_⟩)
        rw [AuxCtx.plug_swapVar]; exact Term.esub_eq_esub_swap (Or.inr hxr')
    | ansEsub a ha y A₁ =>
      simp only [AuxCtx.plug_ansEsub] at heq ⊢
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hxa, rfl⟩⟩
      · exact Or.inr (Or.inr ⟨ha, A₁.plug r', auxClosure_iff.mpr ⟨A₁, r, r', hr, rfl, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨ha.swapVar y x, A₁.plug r',
          auxClosure_iff.mpr ⟨A₁, r, r', hr, rfl, rfl⟩, Term.esub_eq_esub_swap (Or.inr hxa)⟩)
  · rintro (h | ⟨_, ht, rfl⟩ | ⟨ha, _, hu, rfl⟩)
    · exact auxClosure_iff.mp (AuxClosure.of_root h)
    · simpa using auxClosure_iff.mp (ht.plug (.esubL .hole x u))
    · simpa using auxClosure_iff.mp (hu.plug (.ansEsub t ha x .hole))

omit [Infinite V] in
/-- Inversion of `SillyClosure` on an application. -/
theorem SillyClosure.app_iff {R : Term V → Term V → Prop} {t u t' : Term V} :
    SillyClosure R (.app t u) t' ↔
      R (.app t u) t' ∨ (∃ t₁, NameClosure R t t₁ ∧ t' = .app t₁ u) := by
  rw [sillyClosure_iff_auxClosure_nameClosure, auxClosure_iff]
  constructor
  · rintro ⟨A, m, m', hm, heq, rfl⟩
    cases A with
    | hole =>
      simp only [AuxCtx.plug_hole] at heq ⊢
      exact NameClosure.app_iff.mp (heq ▸ hm)
    | ansEsub _ _ _ _ =>
      exact absurd (by simpa only [AuxCtx.plug_ansEsub] using heq) (Term.app_ne_esub _ _ _ _ _)
    | esubL _ _ _ =>
      exact absurd (by simpa only [AuxCtx.plug_esubL] using heq) (Term.app_ne_esub _ _ _ _ _)
  · rintro (hr | ⟨t₁, ht, rfl⟩)
    · exact auxClosure_iff.mp (AuxClosure.of_root (NameClosure.of_root hr))
    · exact auxClosure_iff.mp (AuxClosure.of_root (NameClosure.app_iff.mpr (Or.inr ⟨t₁, ht, rfl⟩)))

/-- Inversion of `SillyClosure` on an explicit substitution. -/
theorem SillyClosure.esub_iff {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t u t' : Term V} {x : V} :
    SillyClosure R (.esub t x u) t' ↔
      R (.esub t x u) t' ∨ (∃ t₁, SillyClosure R t t₁ ∧ t' = .esub t₁ x u) ∨
      (IsAnswer t ∧ ∃ u₁, SillyClosure R u u₁ ∧ t' = .esub t x u₁) := by
  simp only [sillyClosure_iff_auxClosure_nameClosure]
  rw [AuxClosure.esub_iff (fun π _ _ h => h.perm hperm π) (fun _ _ h => h.fv_subset hfv),
    NameClosure.esub_iff hperm hfv]
  constructor
  · rintro ((hr | ⟨t₁, ht₁, rfl⟩) | h1 | h2)
    · exact Or.inl hr
    · exact Or.inr (Or.inl ⟨t₁, AuxClosure.of_root ht₁, rfl⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (hr | ⟨t₁, ht₁, rfl⟩ | h2)
    · exact Or.inl (Or.inl hr)
    · exact Or.inr (Or.inl ⟨t₁, ht₁, rfl⟩)
    · exact Or.inr (Or.inr h2)

private lemma rootGCVal_not_var (x : V) (r' : Term V) : ¬ RootGCVal (.var x) r' := by
  rw [rootGCVal_iff]; rintro ⟨_, _, _, _, _, _, _, he, _⟩; exact Term.var_ne_esub _ _ _ _ he

private lemma rootGCVal_not_lam (x : V) (t r' : Term V) : ¬ RootGCVal (.lam x t) r' := by
  rw [rootGCVal_iff]; rintro ⟨_, _, _, _, _, _, _, he, _⟩; exact Term.lam_ne_esub _ _ _ _ _ he

private lemma rootGCVal_not_app (t u r' : Term V) : ¬ RootGCVal (.app t u) r' := by
  rw [rootGCVal_iff]; rintro ⟨_, _, _, _, _, _, _, he, _⟩; exact Term.app_ne_esub _ _ _ _ _ he

private lemma rootGCVal_esub_inv {a w b : Term V} {y : V} (S : Finset V)
    (hr : RootGCVal (.esub a y w) b) :
    ∃ (L : SubCtx V) (v : Term V), v.IsValue ∧ y ∉ a.fv ∧
      Disjoint L.capturedVars (S ∪ a.fv) ∧ w = L.plug v ∧ b = L.plug a := by
  rcases rootGCVal_iff.mp hr with ⟨K, t₀, v₀, y₀, hv₀, hy₀, _, heq, _⟩
  have ⟨hw, hya, haeq⟩ : w = K.plug v₀ ∧ y ∉ a.fv ∧ a = t₀ := by
    rcases Term.esub_eq_esub_iff.mp heq with ⟨hw, ⟨rfl, rfl⟩ | ⟨_, hnot, ht₀⟩⟩
    · exact ⟨hw, hy₀, rfl⟩
    · have h' : a = t₀ := by rw [ht₀, Term.swapVar_eq_self_of_notMem_fv hy₀ hnot]
      exact ⟨hw, h' ▸ hnot, h'⟩
  subst haeq
  rcases SubCtx.exists_disjoint_plug (S ∪ a.fv) K v₀ with ⟨K', σ', hK'd, hK'eq⟩
  have hv' : (v₀.perm σ').IsValue := (Term.isValue_perm σ' v₀).mpr hv₀
  have hroot' : RootGCVal (.esub a y w) (K'.plug a) := rootGCVal_iff.mpr
    ⟨K', a, v₀.perm σ', y, hv', hya,
      Finset.disjoint_of_subset_right Finset.subset_union_right hK'd, by rw [hw, hK'eq], rfl⟩
  exact ⟨K', v₀.perm σ', hv', hya, hK'd, hw.trans hK'eq, RootGCVal.unique hr hroot'⟩

private lemma isAnswer_subCtx_plug {L : SubCtx V} {v s : Term V}
    (hs : IsAnswer s) (h : IsAnswer (L.plug v)) : IsAnswer (L.plug s) := by
  induction L with
  | hole => simpa using hs
  | esub L₁ y u ih =>
    simp only [SubCtx.plug_esub] at h ⊢
    rcases h.esub_inv with ⟨hL₁, hu⟩
    exact .esub y (ih hL₁) hu

private lemma subCtx_plug_stepCbSGCVal (L : SubCtx V) {v : Term V} (hv : v.IsValue)
    (S : Finset V) (hLS : Disjoint L.capturedVars S) {b : Term V}
    (h : StepCbSGCVal (L.plug v) b) :
    ∃ L' : SubCtx V, Disjoint L'.capturedVars S ∧ b = L'.plug v ∧
      ∀ s : Term V, IsAnswer s → s.fv ⊆ v.fv ∪ S → StepCbSGCVal (L.plug s) (L'.plug s) := by
  induction L generalizing b with
  | hole =>
    rw [SubCtx.plug_hole] at h
    rcases (Term.isValue_iff v).mp hv with ⟨x, t, rfl⟩
    exact absurd (stepCbSGCVal_iff.mp h) (SillyClosure.not_lam rootGCVal_not_lam x t b)
  | esub L₁ y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hLS h
    rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp h) with
      hr | ⟨a₁, ha₁, rfl⟩ | ⟨haL₁, w₁, hw₁, rfl⟩
    · rcases rootGCVal_esub_inv S hr with ⟨K', v', hv', hyL₁, hK'd, hw, rfl⟩
      have hK'S := Finset.disjoint_of_subset_right Finset.subset_union_left hK'd
      have hK'Lv := Finset.disjoint_of_subset_right Finset.subset_union_right hK'd
      refine ⟨K'.comp L₁, by rw [SubCtx.capturedVars_comp]; exact
        Finset.disjoint_union_left.mpr ⟨hK'S, hLS.2⟩, by rw [SubCtx.plug_comp], fun s _ hs => ?_⟩
      have hLs : (L₁.plug s).fv ⊆ (L₁.plug v).fv ∪ S := by
        intro z hz; rw [SubCtx.fv_plug] at hz ⊢
        simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
        rcases hz with ⟨hzs, hznc⟩ | hzL
        · exact (Finset.mem_union.mp (hs hzs)).elim (fun hzv => Or.inl (Or.inl ⟨hzv, hznc⟩)) Or.inr
        · exact Or.inl (Or.inr hzL)
      rw [SubCtx.plug_esub, SubCtx.plug_comp]
      exact StepCbSGCVal.of_root (rootGCVal_iff.mpr
        ⟨K', L₁.plug s, v', y, hv', fun hm => (Finset.mem_union.mp (hLs hm)).elim hyL₁ hLS.1,
          Finset.disjoint_of_subset_right hLs (Finset.disjoint_union_right.mpr ⟨hK'Lv, hK'S⟩),
          by rw [hw], rfl⟩)
    · rcases ih hLS.2 (stepCbSGCVal_iff.mpr ha₁) with ⟨L₁', hL₁'S, rfl, hstep⟩
      refine ⟨.esub L₁' y w, by rw [SubCtx.capturedVars_esub]; exact
        Finset.disjoint_insert_left.mpr ⟨hLS.1, hL₁'S⟩, by rw [SubCtx.plug_esub],
        fun s has hs => ?_⟩
      simpa using (hstep s has hs).aux_plug (.esubL .hole y w)
    · refine ⟨.esub L₁ y w₁, by rw [SubCtx.capturedVars_esub]; exact
        Finset.disjoint_insert_left.mpr hLS, by rw [SubCtx.plug_esub], fun s has _ => ?_⟩
      simpa using (stepCbSGCVal_iff.mpr hw₁).aux_plug
        (.ansEsub (L₁.plug s) (isAnswer_subCtx_plug has haL₁) y .hole)

/-- Call-by-name garbage collection by value satisfies the diamond property. -/
theorem isDiamond_stepNameGCVal : Relation.IsDiamond (NameClosure (RootGCVal (V := V))) := by
  rw [Relation.isDiamond_iff]
  intro t
  refine Term.induction
    (fun x b₁ b₂ h₁ => absurd h₁ (NameClosure.not_var (R := RootGCVal) rootGCVal_not_var x b₁))
    (fun x t _ b₁ b₂ h₁ =>
      absurd h₁ (NameClosure.not_lam (R := RootGCVal) rootGCVal_not_lam x t b₁))
    (fun t u iht _ b₁ b₂ h₁ h₂ => ?_)
    (fun t x u iht _ b₁ b₂ h₁ h₂ => ?_) t
  · rcases NameClosure.app_iff.mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩
    · exact absurd hr₁ (rootGCVal_not_app t u b₁)
    · rcases NameClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact absurd hr₂ (rootGCVal_not_app t u b₂)
      · exact (iht t₁ t₂ ht₁ ht₂).imp (fun h => by rw [h])
          fun ⟨c, hc₁, hc₂⟩ => ⟨.app c u, by simpa using hc₁.plug (.appL .hole u),
            by simpa using hc₂.plug (.appL .hole u)⟩
  · have hperm : ∀ (π : Equiv.Perm V) r r', RootGCVal r r' → RootGCVal (r.perm π) (r'.perm π) :=
      fun π _ _ hr => hr.perm π
    have hfv : ∀ r r' : Term V, RootGCVal r r' → r'.fv ⊆ r.fv := fun _ _ hr => hr.fv_subset
    have hroot : ∀ b₁ b₂, RootGCVal (.esub t x u) b₁ → NameClosure RootGCVal t b₂ →
        b₁ = .esub b₂ x u ∨
          ∃ c, NameClosure RootGCVal b₁ c ∧ NameClosure RootGCVal (.esub b₂ x u) c := by
      intro b₁ b₂ hr₁ ht₂
      rcases rootGCVal_esub_inv ∅ hr₁ with ⟨L, v, hv, hx, hd, rfl, rfl⟩
      simp only [Finset.empty_union] at hd
      refine Or.inr ⟨L.plug b₂, ?_, NameClosure.of_root (rootGCVal_iff.mpr ⟨L, b₂, v, x, hv,
        fun hm => hx ((ht₂.fv_subset hfv) hm),
        Finset.disjoint_of_subset_right (ht₂.fv_subset hfv) hd, rfl, rfl⟩)⟩
      simpa using ht₂.plug L.toNameCtx
    rcases (NameClosure.esub_iff hperm hfv).mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩
    · rcases (NameClosure.esub_iff hperm hfv).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact Or.inl (RootGCVal.unique hr₁ hr₂)
      · exact hroot _ _ hr₁ ht₂
    · rcases (NameClosure.esub_iff hperm hfv).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact (hroot _ _ hr₂ ht₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · exact (iht t₁ t₂ ht₁ ht₂).imp (fun h => by rw [h])
          fun ⟨c, hc₁, hc₂⟩ => ⟨.esub c x u, by simpa using hc₁.plug (.esubL .hole x u),
            by simpa using hc₂.plug (.esubL .hole x u)⟩

/-- Call-by-silly garbage collection by value satisfies the diamond property. -/
theorem isDiamond_stepCbSGCVal : Relation.IsDiamond (StepCbSGCVal (V := V)) := by
  have heq : (StepCbSGCVal (V := V)) = SillyClosure RootGCVal := by
    funext t t'; exact stepCbSGCVal_def t t'
  rw [heq, Relation.isDiamond_iff]
  intro t
  refine Term.induction
    (fun x b₁ b₂ h₁ => absurd h₁ (SillyClosure.not_var (R := RootGCVal) rootGCVal_not_var x b₁))
    (fun x t _ b₁ b₂ h₁ =>
      absurd h₁ (SillyClosure.not_lam (R := RootGCVal) rootGCVal_not_lam x t b₁))
    (fun t u _ _ b₁ b₂ h₁ h₂ => ?_)
    (fun t x u iht ihu b₁ b₂ h₁ h₂ => ?_) t
  · rcases SillyClosure.app_iff.mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩
    · exact absurd hr₁ (rootGCVal_not_app t u b₁)
    · rcases SillyClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact absurd hr₂ (rootGCVal_not_app t u b₂)
      · exact (Relation.isDiamond_iff.mp isDiamond_stepNameGCVal t t₁ t₂ ht₁ ht₂).imp
          (fun h => by rw [h]) fun ⟨c, hc₁, hc₂⟩ =>
          ⟨.app c u, SillyClosure.of_nameClosure (by simpa using hc₁.plug (.appL .hole u)),
            SillyClosure.of_nameClosure (by simpa using hc₂.plug (.appL .hole u))⟩
  · have hperm : ∀ (π : Equiv.Perm V) r r', RootGCVal r r' → RootGCVal (r.perm π) (r'.perm π) :=
      fun π _ _ hr => hr.perm π
    have hfv : ∀ r r' : Term V, RootGCVal r r' → r'.fv ⊆ r.fv := fun _ _ hr => hr.fv_subset
    have hroot_esubL : ∀ b₁ b₂, RootGCVal (.esub t x u) b₁ → SillyClosure RootGCVal t b₂ →
        b₁ = .esub b₂ x u ∨
          ∃ c, SillyClosure RootGCVal b₁ c ∧ SillyClosure RootGCVal (.esub b₂ x u) c := by
      intro b₁ b₂ hr₁ ht₂
      rcases rootGCVal_esub_inv ∅ hr₁ with ⟨L, v, hv, hx, hd, rfl, rfl⟩
      simp only [Finset.empty_union] at hd
      refine Or.inr ⟨L.plug b₂, ?_, SillyClosure.of_root (rootGCVal_iff.mpr ⟨L, b₂, v, x, hv,
        fun hm => hx ((ht₂.fv_subset hfv) hm),
        Finset.disjoint_of_subset_right (ht₂.fv_subset hfv) hd, rfl, rfl⟩)⟩
      exact stepCbSGCVal_iff.mp (by simpa using (stepCbSGCVal_iff.mpr ht₂).aux_plug L.toAuxCtx)
    have hroot_ans : ∀ b₁ b₂, RootGCVal (.esub t x u) b₁ → IsAnswer t →
        SillyClosure RootGCVal u b₂ →
        b₁ = .esub t x b₂ ∨
          ∃ c, SillyClosure RootGCVal b₁ c ∧ SillyClosure RootGCVal (.esub t x b₂) c := by
      intro b₁ b₂ hr₁ ht hu₂
      rcases rootGCVal_esub_inv ∅ hr₁ with ⟨L, v, hv, hx, hd, rfl, rfl⟩
      simp only [Finset.empty_union] at hd
      rcases subCtx_plug_stepCbSGCVal L hv t.fv hd (stepCbSGCVal_iff.mpr hu₂) with
        ⟨L', hd', rfl, hstep⟩
      exact Or.inr ⟨L'.plug t, stepCbSGCVal_iff.mp (hstep t ht Finset.subset_union_right),
        SillyClosure.of_root (rootGCVal_iff.mpr ⟨L', t, v, x, hv, hx, hd', rfl, rfl⟩)⟩
    rcases (SillyClosure.esub_iff hperm hfv).mp h₁ with
      hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨ht, u₁, hu₁, rfl⟩
    · rcases (SillyClosure.esub_iff hperm hfv).mp h₂ with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨ht, u₂, hu₂, rfl⟩
      · exact Or.inl (RootGCVal.unique hr₁ hr₂)
      · exact hroot_esubL _ _ hr₁ ht₂
      · exact hroot_ans _ _ hr₁ ht hu₂
    · rcases (SillyClosure.esub_iff hperm hfv).mp h₂ with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨ht, u₂, hu₂, rfl⟩
      · exact (hroot_esubL _ _ hr₂ ht₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · exact (iht t₁ t₂ ht₁ ht₂).imp (fun h => by rw [h]) fun ⟨c, hc₁, hc₂⟩ =>
          ⟨.esub c x u,
            stepCbSGCVal_iff.mp (by
              simpa using (stepCbSGCVal_iff.mpr hc₁).aux_plug (.esubL .hole x u)),
            stepCbSGCVal_iff.mp (by
              simpa using (stepCbSGCVal_iff.mpr hc₂).aux_plug (.esubL .hole x u))⟩
      · have ht₁_ans : IsAnswer t₁ := ht.stepCbSGCVal (stepCbSGCVal_iff.mpr ht₁)
        exact Or.inr ⟨.esub t₁ x u₂,
          stepCbSGCVal_iff.mp (by
            simpa using (stepCbSGCVal_iff.mpr hu₂).aux_plug (.ansEsub t₁ ht₁_ans x .hole)),
          stepCbSGCVal_iff.mp (by
            simpa using (stepCbSGCVal_iff.mpr ht₁).aux_plug (.esubL .hole x u₂))⟩
    · rcases (SillyClosure.esub_iff hperm hfv).mp h₂ with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨_, u₂, hu₂, rfl⟩
      · exact (hroot_ans _ _ hr₂ ht hu₁).imp Eq.symm fun ⟨c, hc₁, hc₂⟩ => ⟨c, hc₂, hc₁⟩
      · have ht₂_ans : IsAnswer t₂ := ht.stepCbSGCVal (stepCbSGCVal_iff.mpr ht₂)
        exact Or.inr ⟨.esub t₂ x u₁,
          stepCbSGCVal_iff.mp (by
            simpa using (stepCbSGCVal_iff.mpr ht₂).aux_plug (.esubL .hole x u₁)),
          stepCbSGCVal_iff.mp (by
            simpa using (stepCbSGCVal_iff.mpr hu₁).aux_plug (.ansEsub t₂ ht₂_ans x .hole))⟩
      · exact (ihu u₁ u₂ hu₁ hu₂).imp (fun h => by rw [h]) fun ⟨c, hc₁, hc₂⟩ =>
          ⟨.esub t x c,
            stepCbSGCVal_iff.mp (by
              simpa using (stepCbSGCVal_iff.mpr hc₁).aux_plug (.ansEsub t ht x .hole)),
            stepCbSGCVal_iff.mp (by
              simpa using (stepCbSGCVal_iff.mpr hc₂).aux_plug (.ansEsub t ht x .hole))⟩

end

end LinearSubstitutionCalculus
