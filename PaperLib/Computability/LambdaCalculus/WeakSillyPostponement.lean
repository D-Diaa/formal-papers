module

public import PaperLib.Computability.LambdaCalculus.WeakSillyConfluence

/-!
# Garbage Collection Postponement and Confluence for the Weak Silly Calculus

This module establishes the global rewriting properties of the weak silly linear substitution
calculus (`StepWeakMult`, `StepWeakExp`, `StepWeakGCVal`, `StepWeakNonGC`, and `StepWeakSSC`):

1. **Local and global postponement of garbage collection by value**:
   `local_postponement_stepWeakGCVal_stepWeakMult`,
   `local_postponement_stepWeakGCVal_stepWeakExp`, and `gc_postponement_weak`.
2. **Strict strong local commutations and normal-form reflection**:
   `strictlyStronglyCommutes_stepWeakGCVal_stepWeakMult`,
   `strictlyStronglyCommutes_stepWeakExp_stepWeakMult`,
   `strictlyStronglyCommutes_stepWeakExp_stepWeakGCVal`,
   `isNormalForm_stepWeakNonGC_of_stepWeakGCVal`,
   `isNormalForm_stepWeakNonGC_of_relPow_stepWeakGCVal`, and
   `isNormalForm_stepWeakNonGC_of_reflTransGen_stepWeakGCVal`.
3. **Confluence**: `isConfluent_stepWeakMult`, `isConfluent_stepWeakGCVal`,
   `isConfluent_stepWeakExp`, `isConfluent_stepWeakNonGC`, and `isConfluent_stepWeakSSC`.
4. **Non-vacuity witnesses** on `V = ℕ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace LinearSubstitutionCalculus

universe u

section
variable {V : Type u} [DecidableEq V] [Infinite V]

/-! ## Section 1: Private Context and Closure Helpers -/

omit [Infinite V] in
private lemma term_swapVar_eq (x y : V) (t : Term V) :
    t.swapVar x y = t.perm (Equiv.swap x y) := by rw [Term.swapVar_def]

private lemma subCtx_fv_plug (L : SubCtx V) (t : Term V) :
    (L.plug t).fv = (t.fv \ L.capturedVars) ∪ L.fv := by
  induction L with
  | hole => simp
  | esub L x u ih =>
    simp only [SubCtx.plug_esub, Term.fv_esub, ih, SubCtx.capturedVars_esub, SubCtx.fv_esub]
    ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    tauto

private lemma weakCtx_fv_plug_subset_plug (W : WeakCtx V) (t u : Term V) :
    (W.plug u).fv ⊆ (W.plug t).fv ∪ u.fv := fun _ hv =>
  (Finset.mem_union.mp (WeakCtx.fv_plug_subset W u hv)).elim
    (Finset.mem_union_right _) (fun h => Finset.mem_union_left _ (WeakCtx.fv_subset_plug W t h))

omit [Infinite V] in
private lemma notMem_image_swap {s : Finset V} {a b c : V}
    (hc : c ∉ s) (hca : c ≠ a) (hcb : c ≠ b) : c ∉ s.image (Equiv.swap a b) := by
  intro hm; rcases Finset.mem_image.mp hm with ⟨v, hv, hev⟩
  have h1 : v ≠ a := fun h => by subst h; rw [Equiv.swap_apply_left] at hev; exact hcb hev.symm
  have h2 : v ≠ b := fun h => by subst h; rw [Equiv.swap_apply_right] at hev; exact hca hev.symm
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hev; subst hev; exact hc hv

omit [Infinite V] in
private lemma disjoint_image_swap {s t : Finset V} {a b : V}
    (h : Disjoint s t) (ha : a ∉ t) (hb : b ∉ t) : Disjoint (s.image (Equiv.swap a b)) t := by
  rw [Finset.disjoint_left]; intro w hw hwt
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  have h1 : v ≠ a := fun h => by subst h; rw [Equiv.swap_apply_left] at hwt; exact hb hwt
  have h2 : v ≠ b := fun h => by subst h; rw [Equiv.swap_apply_right] at hwt; exact ha hwt
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hwt; exact Finset.disjoint_left.mp h hv hwt

omit [Infinite V] in
private lemma weakCtx_swapVar_capturedVars {W : WeakCtx V} {x z : V} {S : Finset V}
    (hxW : x ∉ W.capturedVars) (hd : Disjoint (insert x W.capturedVars) S) (hzS : z ∉ S) :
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
  | hole => intro _ _; exact ⟨.hole, by simp, fun _ _ _ => by simp⟩
  | appL W u ih =>
    intro S π; rcases ih S π with ⟨W', hW'S, hp⟩
    exact ⟨.appL W' (u.perm π), by simpa using hW'S, fun s h₁ h₂ => by
      simp only [WeakCtx.perm_appL, WeakCtx.plug_appL, WeakCtx.capturedVars_appL] at h₁ h₂ ⊢
      rw [hp s h₁ h₂]⟩
  | appR t W ih =>
    intro S π; rcases ih S π with ⟨W', hW'S, hp⟩
    exact ⟨.appR (t.perm π) W', by simpa using hW'S, fun s h₁ h₂ => by
      simp only [WeakCtx.perm_appR, WeakCtx.plug_appR, WeakCtx.capturedVars_appR] at h₁ h₂ ⊢
      rw [hp s h₁ h₂]⟩
  | esubR t x W ih =>
    intro S π; rcases ih S π with ⟨W', hW'S, hp⟩
    exact ⟨.esubR (t.perm π) (π x) W', by simpa using hW'S, fun s h₁ h₂ => by
      simp only [WeakCtx.perm_esubR, WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at h₁ h₂ ⊢
      rw [hp s h₁ h₂]⟩
  | esubL W x u ih =>
    intro S π
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (S ∪ {π x} ∪ (W.perm π).fv)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy'
    rcases ih (insert y' S) (Equiv.swap (π x) y' * π) with ⟨W', hW'S, hp⟩
    refine ⟨.esubL W' y' (u.perm π), (by
      rw [WeakCtx.capturedVars_esubL]
      exact Finset.disjoint_insert_left.mpr
        ⟨hy'.1.1, Finset.disjoint_of_subset_right (Finset.subset_insert y' S) hW'S⟩),
      fun s h₁ h₂ => ?_⟩
    simp only [WeakCtx.perm_esubL, WeakCtx.capturedVars_esubL,
      Finset.disjoint_insert_left] at h₁ h₂
    have hpeq := hp s (by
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

private lemma rootMult_not_var (x : V) (r' : Term V) : ¬ RootMult (.var x) r' := fun h =>
  let ⟨_, _, _, _, _, he, _⟩ := rootMult_iff.mp h; Term.var_ne_app _ _ _ he

private lemma rootMult_not_lam (x : V) (t r' : Term V) : ¬ RootMult (.lam x t) r' := fun h =>
  let ⟨_, _, _, _, _, he, _⟩ := rootMult_iff.mp h; Term.lam_ne_app _ _ _ _ he

private lemma rootGCVal_not_var (x : V) (r' : Term V) : ¬ RootGCVal (.var x) r' := fun h =>
  let ⟨_, _, _, _, _, _, _, he, _⟩ := rootGCVal_iff.mp h; Term.var_ne_esub _ _ _ _ he

private lemma rootGCVal_not_lam (x : V) (t r' : Term V) : ¬ RootGCVal (.lam x t) r' := fun h =>
  let ⟨_, _, _, _, _, _, _, he, _⟩ := rootGCVal_iff.mp h; Term.lam_ne_esub _ _ _ _ _ he

private lemma rootExp_not_var (x : V) (r' : Term V) : ¬ RootExp (fun _ => True) (.var x) r' :=
  fun h => let ⟨_, _, _, _, _, _, he, _⟩ := rootExp_iff.mp h; Term.var_ne_esub _ _ _ _ he

private lemma rootExp_not_lam (x : V) (t r' : Term V) : ¬ RootExp (fun _ => True) (.lam x t) r' :=
  fun h => let ⟨_, _, _, _, _, _, he, _⟩ := rootExp_iff.mp h; Term.lam_ne_esub _ _ _ _ _ he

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

private lemma stepWeakMult_esub_iff {t u t' : Term V} {x : V} :
    StepWeakMult (.esub t x u) t' ↔
      (∃ t₁, StepWeakMult t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakMult u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakMult_iff, WeakClosure.esub_iff (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakMult_iff]
  exact ⟨fun h => h.elim (fun hr =>
    let ⟨_, _, _, _, _, he, _⟩ := rootMult_iff.mp hr; absurd he.symm (Term.app_ne_esub _ _ _ _ _))
    id, Or.inr⟩

private lemma stepWeakGCVal_app_iff {t u t' : Term V} :
    StepWeakGCVal (.app t u) t' ↔
      (∃ t₁, StepWeakGCVal t t₁ ∧ t' = .app t₁ u) ∨
      (∃ u₁, StepWeakGCVal u u₁ ∧ t' = .app t u₁) := by
  rw [stepWeakGCVal_iff, WeakClosure.app_iff]; simp only [stepWeakGCVal_iff]
  exact ⟨fun h => h.elim (fun hr =>
    let ⟨_, _, _, _, _, _, _, he, _⟩ := rootGCVal_iff.mp hr; absurd he (Term.app_ne_esub _ _ _ _ _))
    id, Or.inr⟩

private lemma stepWeakGCVal_esub_iff {t u t' : Term V} {x : V} :
    StepWeakGCVal (.esub t x u) t' ↔ RootGCVal (.esub t x u) t' ∨
      (∃ t₁, StepWeakGCVal t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakGCVal u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakGCVal_iff, WeakClosure.esub_iff (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakGCVal_iff]

private lemma stepWeakExp_app_iff {t u t' : Term V} :
    StepWeakExp (.app t u) t' ↔
      (∃ t₁, StepWeakExp t t₁ ∧ t' = .app t₁ u) ∨ (∃ u₁, StepWeakExp u u₁ ∧ t' = .app t u₁) := by
  rw [stepWeakExp_iff, WeakClosure.app_iff]; simp only [stepWeakExp_iff]
  exact ⟨fun h => h.elim (fun hr =>
    let ⟨_, _, _, _, _, _, he, _⟩ := rootExp_iff.mp hr; absurd he (Term.app_ne_esub _ _ _ _ _))
    id, Or.inr⟩

private lemma stepWeakExp_esub_iff {t u t' : Term V} {x : V} :
    StepWeakExp (.esub t x u) t' ↔ RootExp (fun _ => True) (.esub t x u) t' ∨
      (∃ t₁, StepWeakExp t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakExp u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakExp_iff, WeakClosure.esub_iff
    (fun π _ _ h => h.perm π (fun _ _ => trivial)) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakExp_iff]

omit [Infinite V] in
private lemma transGen_weakClosure_plug {R : Term V → Term V → Prop} (W : WeakCtx V)
    {t t' : Term V} (h : Relation.TransGen (WeakClosure R) t t') :
    Relation.TransGen (WeakClosure R) (W.plug t) (W.plug t') :=
  h.lift W.plug (fun _ _ hr => WeakClosure.plug W hr)

private lemma weakClosure_commute_of_root {R₁ R₂ Q₁ Q₂ : Term V → Term V → Prop}
    (hvar₁ : ∀ x r', ¬ R₁ (.var x) r') (hlam₁ : ∀ x t r', ¬ R₁ (.lam x t) r')
    (hperm₁ : ∀ (π : Equiv.Perm V) r r', R₁ r r' → R₁ (r.perm π) (r'.perm π))
    (hfv₁ : ∀ r r', R₁ r r' → r'.fv ⊆ r.fv)
    (hperm₂ : ∀ (π : Equiv.Perm V) r r', R₂ r r' → R₂ (r.perm π) (r'.perm π))
    (hfv₂ : ∀ r r', R₂ r r' → r'.fv ⊆ r.fv)
    (hQ₁ : ∀ t t', WeakClosure R₁ t t' → Q₁ t t') (hQ₂ : ∀ t t', WeakClosure R₂ t t' → Q₂ t t')
    (hplug₁ : ∀ (W : WeakCtx V) t t', Q₁ t t' → Q₁ (W.plug t) (W.plug t'))
    (hplug₂ : ∀ (W : WeakCtx V) t t', Q₂ t t' → Q₂ (W.plug t) (W.plug t'))
    (hroot₁ : ∀ t t₁ t₂, R₁ t t₁ → WeakClosure R₂ t t₂ → ∃ c, Q₂ t₁ c ∧ Q₁ t₂ c)
    (hroot₂ : ∀ t t₁ t₂, WeakClosure R₁ t t₁ → R₂ t t₂ → ∃ c, Q₂ t₁ c ∧ Q₁ t₂ c) :
    ∀ t t₁ t₂, WeakClosure R₁ t t₁ → WeakClosure R₂ t t₂ → ∃ c, Q₂ t₁ c ∧ Q₁ t₂ c := fun t =>
  Term.induction (fun x _ _ h₁ => absurd h₁ (WeakClosure.not_var hvar₁ x _))
    (fun x t _ _ _ h₁ => absurd h₁ (WeakClosure.not_lam hlam₁ x t _))
    (fun t u iht ihu _ _ h₁ h₂ => by
      rcases WeakClosure.app_iff.mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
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
            by simpa using hplug₁ (.appR t .hole) _ _ hc₁⟩)
    (fun t x u iht ihu _ _ h₁ h₂ => by
      rcases (WeakClosure.esub_iff hperm₁ hfv₁).mp h₁ with hr₁ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
      · exact hroot₁ _ _ _ hr₁ h₂
      · rcases (WeakClosure.esub_iff hperm₂ hfv₂).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
        · exact hroot₂ _ _ _ h₁ hr₂
        · rcases iht _ _ ht₁ ht₂ with ⟨c, hc₂, hc₁⟩
          exact ⟨.esub c x u, by simpa using hplug₂ (.esubL .hole x u) _ _ hc₂,
            by simpa using hplug₁ (.esubL .hole x u) _ _ hc₁⟩
        · exact ⟨.esub t₁ x u₂, hQ₂ _ _ (WeakClosure.esubR t₁ x hu₂),
            hQ₁ _ _ (WeakClosure.esubL x u₂ ht₁)⟩
      · rcases (WeakClosure.esub_iff hperm₂ hfv₂).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
        · exact hroot₂ _ _ _ h₁ hr₂
        · exact ⟨.esub t₂ x u₁, hQ₂ _ _ (WeakClosure.esubL x u₁ ht₂),
            hQ₁ _ _ (WeakClosure.esubR t₂ x hu₁)⟩
        · rcases ihu _ _ hu₁ hu₂ with ⟨c, hc₂, hc₁⟩
          exact ⟨.esub t x c, by simpa using hplug₂ (.esubR t x .hole) _ _ hc₂,
            by simpa using hplug₁ (.esubR t x .hole) _ _ hc₁⟩) t

private lemma weakClosure_postpone_of_root {R₁ R₂ Q₁ Q₂ : Term V → Term V → Prop}
    (hvar₂ : ∀ x r', ¬ R₂ (.var x) r') (hlam₂ : ∀ x t r', ¬ R₂ (.lam x t) r')
    (hperm₂ : ∀ (π : Equiv.Perm V) r r', R₂ r r' → R₂ (r.perm π) (r'.perm π))
    (hfv₂ : ∀ r r', R₂ r r' → r'.fv ⊆ r.fv)
    (hperm₁ : ∀ (π : Equiv.Perm V) r r', R₁ r r' → R₁ (r.perm π) (r'.perm π))
    (hfv₁ : ∀ r r', R₁ r r' → r'.fv ⊆ r.fv)
    (hQ₁ : ∀ t t', WeakClosure R₁ t t' → Q₁ t t') (hQ₂ : ∀ t t', WeakClosure R₂ t t' → Q₂ t t')
    (hplug₁ : ∀ (W : WeakCtx V) t t', Q₁ t t' → Q₁ (W.plug t) (W.plug t'))
    (hplug₂ : ∀ (W : WeakCtx V) t t', Q₂ t t' → Q₂ (W.plug t) (W.plug t'))
    (hroot₂ : ∀ t t' t'', R₂ t t' → WeakClosure R₁ t' t'' → ∃ t''', Q₁ t t''' ∧ Q₂ t''' t'')
    (hroot₁ : ∀ t t' t'', WeakClosure R₂ t t' → R₁ t' t'' → ∃ t''', Q₁ t t''' ∧ Q₂ t''' t'') :
    ∀ t t' t'', WeakClosure R₂ t t' → WeakClosure R₁ t' t'' → ∃ t''', Q₁ t t''' ∧ Q₂ t''' t'' :=
  fun t => Term.induction (fun x _ _ h₁ => absurd h₁ (WeakClosure.not_var hvar₂ x _))
    (fun x t _ _ _ h₁ => absurd h₁ (WeakClosure.not_lam hlam₂ x t _))
    (fun t u iht ihu _ _ h₁ h₂ => by
      rcases WeakClosure.app_iff.mp h₁ with hr₂ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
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
            by simpa using hplug₂ (.appR t .hole) _ _ hc₂⟩)
    (fun t x u iht ihu _ _ h₁ h₂ => by
      rcases (WeakClosure.esub_iff hperm₂ hfv₂).mp h₁ with hr₂ | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
      · exact hroot₂ _ _ _ hr₂ h₂
      · rcases (WeakClosure.esub_iff hperm₁ hfv₁).mp h₂ with hr₁ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
        · exact hroot₁ _ _ _ h₁ hr₁
        · rcases iht _ _ ht₁ ht₂ with ⟨c, hc₁, hc₂⟩
          exact ⟨.esub c x u, by simpa using hplug₁ (.esubL .hole x u) _ _ hc₁,
            by simpa using hplug₂ (.esubL .hole x u) _ _ hc₂⟩
        · exact ⟨.esub t x u₂, hQ₁ _ _ (WeakClosure.esubR t x hu₂),
            hQ₂ _ _ (WeakClosure.esubL x u₂ ht₁)⟩
      · rcases (WeakClosure.esub_iff hperm₁ hfv₁).mp h₂ with hr₁ | ⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
        · exact hroot₁ _ _ _ h₁ hr₁
        · exact ⟨.esub t₂ x u, hQ₁ _ _ (WeakClosure.esubL x u ht₂),
            hQ₂ _ _ (WeakClosure.esubR t₂ x hu₁)⟩
        · rcases ihu _ _ hu₁ hu₂ with ⟨c, hc₁, hc₂⟩
          exact ⟨.esub t x c, by simpa using hplug₁ (.esubR t x .hole) _ _ hc₁,
            by simpa using hplug₂ (.esubR t x .hole) _ _ hc₂⟩) t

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
      · exact Or.inr ⟨.esub L' y w, by simp [hcap], by rw [SubCtx.plug_esub], fun s => by
          rw [SubCtx.plug_esub, SubCtx.plug_esub]
          exact stepWeakMult_iff.mpr (WeakClosure.esubL y w (stepWeakMult_iff.mp (hstep s)))⟩
    · exact Or.inr ⟨.esub L y w₁, by simp, by rw [SubCtx.plug_esub], fun s => by
        rw [SubCtx.plug_esub, SubCtx.plug_esub]
        exact stepWeakMult_iff.mpr (WeakClosure.esubR (L.plug s) y (stepWeakMult_iff.mp hw))⟩

private lemma subCtx_plug_stepWeakMult (L : SubCtx V) {v : Term V} (hv : v.IsValue)
    {b : Term V} (h : StepWeakMult (L.plug v) b) :
    ∃ L' : SubCtx V, L'.capturedVars = L.capturedVars ∧ b = L'.plug v ∧
      ∀ s : Term V, StepWeakMult (L.plug s) (L'.plug s) :=
  (subCtx_plug_stepWeakMult_inv L h).elim (fun ⟨_, ha', _⟩ =>
    let ⟨x, t, hv'⟩ := (Term.isValue_iff v).mp hv
    absurd (stepWeakMult_iff.mp (hv' ▸ ha')) (WeakClosure.not_lam rootMult_not_lam x t _)) id

private lemma subCtx_plug_stepWeakGCVal (L : SubCtx V) {v : Term V} (hv : v.IsValue)
    (S : Finset V) (hLS : Disjoint L.capturedVars S) {b : Term V}
    (h : StepWeakGCVal (L.plug v) b) :
    ∃ L' : SubCtx V, Disjoint L'.capturedVars S ∧ b = L'.plug v ∧
      ∀ s : Term V, s.fv ⊆ v.fv ∪ S → StepWeakGCVal (L.plug s) (L'.plug s) := by
  induction L generalizing b with
  | hole =>
    rw [SubCtx.plug_hole] at h; rcases (Term.isValue_iff v).mp hv with ⟨x, t, rfl⟩
    exact absurd (stepWeakGCVal_iff.mp h) (WeakClosure.not_lam rootGCVal_not_lam x t b)
  | esub L y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hLS h
    rcases stepWeakGCVal_esub_iff.mp h with hr | ⟨a₁, ha, rfl⟩ | ⟨w₁, hw, rfl⟩
    · rcases rootGCVal_esub_inv S hr with ⟨K', v', hv', hyL, hK'd, hw, rfl⟩
      have hK'S := Finset.disjoint_of_subset_right Finset.subset_union_left hK'd
      have hK'Lv := Finset.disjoint_of_subset_right Finset.subset_union_right hK'd
      refine ⟨K'.comp L, by rw [SubCtx.capturedVars_comp]; exact
        Finset.disjoint_union_left.mpr ⟨hK'S, hLS.2⟩, by rw [SubCtx.plug_comp], fun s hs => ?_⟩
      have hLs : (L.plug s).fv ⊆ (L.plug v).fv ∪ S := by
        intro z hz; rw [subCtx_fv_plug] at hz ⊢
        simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
        rcases hz with ⟨hzs, hznc⟩ | hzL
        · exact (Finset.mem_union.mp (hs hzs)).elim (fun hzv => Or.inl (Or.inl ⟨hzv, hznc⟩)) Or.inr
        · exact Or.inl (Or.inr hzL)
      rw [SubCtx.plug_esub, SubCtx.plug_comp]
      exact stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
        ⟨K', L.plug s, v', y, hv', fun hm => (Finset.mem_union.mp (hLs hm)).elim hyL hLS.1,
          Finset.disjoint_of_subset_right hLs (Finset.disjoint_union_right.mpr ⟨hK'Lv, hK'S⟩),
          by rw [hw], rfl⟩))
    · rcases ih hLS.2 ha with ⟨L', hL'S, rfl, hstep⟩
      exact ⟨.esub L' y w, by rw [SubCtx.capturedVars_esub]; exact
        Finset.disjoint_insert_left.mpr ⟨hLS.1, hL'S⟩, by rw [SubCtx.plug_esub], fun s hs => by
          rw [SubCtx.plug_esub, SubCtx.plug_esub]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubL y w (stepWeakGCVal_iff.mp (hstep s hs)))⟩
    · exact ⟨.esub L y w₁, by rw [SubCtx.capturedVars_esub]; exact
        Finset.disjoint_insert_left.mpr hLS, by rw [SubCtx.plug_esub], fun s _ => by
          rw [SubCtx.plug_esub, SubCtx.plug_esub]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubR (L.plug s) y (stepWeakGCVal_iff.mp hw))⟩

private lemma fv_perm_subset_union {s v : Term V} {S : Finset V} {π : Equiv.Perm V}
    (hS : ∀ z ∈ S, π z = z) (hs : s.fv ⊆ v.fv ∪ S) :
    (s.perm π).fv ⊆ (v.perm π).fv ∪ S := by
  intro z hz; rw [Term.fv_perm, Finset.mem_image] at hz; rcases hz with ⟨w, hw, rfl⟩
  rcases Finset.mem_union.mp (hs hw) with hwv | hwS
  · exact Finset.mem_union_left _ (by rw [Term.fv_perm]; exact Finset.mem_image_of_mem _ hwv)
  · rw [hS w hwS]; exact Finset.mem_union_right _ hwS

private lemma subCtx_plug_eq_subCtx_plug_val :
    ∀ (K L : SubCtx V) {a v : Term V} {S : Finset V},
      v.IsValue → Disjoint K.capturedVars S → Disjoint L.capturedVars S →
      K.plug a = L.plug v →
      ∃ (M : SubCtx V) (π : Equiv.Perm V), (∀ z ∈ S, π z = z) ∧ Disjoint M.capturedVars S ∧
        a = M.plug (v.perm π) ∧
        ∀ s : Term V, s.fv ⊆ v.fv ∪ S → K.plug (M.plug (s.perm π)) = L.plug s
  | .hole, L, _, _, _, _, _, hLS, heq =>
      ⟨L, 1, fun _ _ => rfl, hLS, by simpa [Term.perm_one] using heq,
        fun _ _ => by simp [Term.perm_one]⟩
  | .esub _ _ _, .hole, _, v, _, hv, _, _, heq => by
      rcases (Term.isValue_iff v).mp hv with ⟨_, _, rfl⟩
      simp only [SubCtx.plug_esub, SubCtx.plug_hole] at heq
      exact absurd heq (Term.esub_ne_lam _ _ _ _ _)
  | .esub K₁ z w₁, .esub L₁ z' w₁', _, v, S, hv, hKS, hLS, heq => by
      simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hKS hLS
      simp only [SubCtx.plug_esub] at heq
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, h1⟩ | ⟨hne, hnot, h1⟩⟩
      · rcases subCtx_plug_eq_subCtx_plug_val K₁ L₁ hv hKS.2 hLS.2 h1 with
          ⟨M, π, hπS, hMS, ha, hplug⟩
        exact ⟨M, π, hπS, hMS, ha, fun s hs => by simp only [SubCtx.plug_esub, hplug s hs]⟩
      · rw [← SubCtx.plug_swapVar] at h1
        have hL₁' : Disjoint (L₁.swapVar z' z).capturedVars S := by
          rw [SubCtx.capturedVars_swapVar]; exact disjoint_image_swap hLS.2 hLS.1 hKS.1
        rcases subCtx_plug_eq_subCtx_plug_val K₁ (L₁.swapVar z' z)
          ((Term.isValue_swapVar z' z v).mpr hv) hKS.2 hL₁' h1 with
          ⟨M, π, hπS, hMS, ha, hplug⟩
        let τ : Equiv.Perm V := Equiv.swap z' z
        have hτS : ∀ w ∈ S, τ w = w := fun w hw =>
          Equiv.swap_apply_of_ne_of_ne (fun h => hLS.1 (h ▸ hw)) (fun h => hKS.1 (h ▸ hw))
        refine ⟨M, π * τ, fun w hw => by simp [hτS w hw, hπS w hw], hMS,
          by rw [Term.perm_mul, ← term_swapVar_eq, ha], fun s hs => ?_⟩
        have hs' : (s.swapVar z' z).fv ⊆ (v.swapVar z' z).fv ∪ S := by
          rw [term_swapVar_eq, term_swapVar_eq]; exact fv_perm_subset_union hτS hs
        have hstep := hplug (s.swapVar z' z) hs'
        rw [SubCtx.plug_swapVar] at hstep
        rw [SubCtx.plug_esub, SubCtx.plug_esub, Term.perm_mul]
        dsimp only [τ]
        rw [← term_swapVar_eq, hstep]
        refine Term.esub_eq_esub_iff.mpr ⟨rfl, Or.inr ⟨hne, ?_, rfl⟩⟩
        intro hmem; rw [subCtx_fv_plug] at hmem hnot
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hmem hnot
        rcases hmem with ⟨hzs, hznc⟩ | hzL
        · exact (Finset.mem_union.mp (hs hzs)).elim (fun hzv => hnot.1 ⟨hzv, hznc⟩) hKS.1
        · exact hnot.2 hzL

private lemma subCtx_plug_val_of_stepWeakGCVal :
    ∀ (n : ℕ) (a : Term V), a.size ≤ n →
      ∀ {L : SubCtx V} {v : Term V} {S : Finset V},
        v.IsValue → Disjoint L.capturedVars S → StepWeakGCVal a (L.plug v) →
        ∃ (L₀ : SubCtx V) (π : Equiv.Perm V), (∀ z ∈ S, π z = z) ∧ Disjoint L₀.capturedVars S ∧
          a = L₀.plug (v.perm π) ∧
          ∀ s : Term V, s.fv ⊆ v.fv ∪ S → StepWeakGCVal (L₀.plug (s.perm π)) (L.plug s) := by
  intro n; induction n with
  | zero =>
    intro a hsz; exfalso
    cases a using Term.induction <;> simp [Term.size_app, Term.size_esub] at hsz
  | succ n ih =>
    intro a hsz L v S hv hLS hstep
    cases a using Term.induction with
    | var x => exact absurd (stepWeakGCVal_iff.mp hstep) (WeakClosure.not_var rootGCVal_not_var x _)
    | lam x b _ =>
      exact absurd (stepWeakGCVal_iff.mp hstep) (WeakClosure.not_lam rootGCVal_not_lam x b _)
    | app a₁ a₂ _ _ =>
      rcases (Term.isValue_iff v).mp hv with ⟨x, b, rfl⟩
      rcases stepWeakGCVal_app_iff.mp hstep with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;>
        exact absurd heq (SubCtx.plug_lam_ne_app L x b _ _)
    | esub a₁ y w _ _ =>
      rw [Term.size_esub] at hsz
      rcases stepWeakGCVal_esub_iff.mp hstep with hr | ⟨a₁', ha₁, heq⟩ | ⟨w₁, hw, heq⟩
      · rcases rootGCVal_esub_inv S hr with ⟨K', v', hv', hya₁, hK'd, hw, hKL⟩
        have hK'S := Finset.disjoint_of_subset_right Finset.subset_union_left hK'd
        have hK'a₁ := Finset.disjoint_of_subset_right Finset.subset_union_right hK'd
        rcases subCtx_plug_eq_subCtx_plug_val K' L hv hK'S hLS hKL.symm with
          ⟨M, π, hπS, hMS, ha₁M, hplug⟩
        obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (S ∪ a₁.fv)
        simp only [Finset.mem_union, not_or] at hy'
        refine ⟨.esub M y' (K'.plug v'), π, hπS,
          by simp [Finset.disjoint_insert_left, hy'.1, hMS], ?_, fun s hs => ?_⟩
        · rw [SubCtx.plug_esub, ← ha₁M, ← hw]
          conv_rhs => rw [← Term.swapVar_eq_self_of_notMem_fv hya₁ hy'.2]
          exact Term.esub_eq_esub_swap (Or.inr hy'.2)
        · have hMs : (M.plug (s.perm π)).fv ⊆ a₁.fv ∪ S := by
            intro z hz; rw [subCtx_fv_plug] at hz; rw [ha₁M, subCtx_fv_plug]
            simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
            rcases hz with ⟨hzs, hznc⟩ | hzM
            · exact (Finset.mem_union.mp (fv_perm_subset_union hπS hs hzs)).elim
                (fun hzv => Or.inl (Or.inl ⟨hzv, hznc⟩)) Or.inr
            · exact Or.inl (Or.inr hzM)
          rw [SubCtx.plug_esub, ← hplug s hs]
          exact stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
            ⟨K', M.plug (s.perm π), v', y', hv',
              fun hm => (Finset.mem_union.mp (hMs hm)).elim hy'.2 hy'.1,
              Finset.disjoint_of_subset_right hMs (Finset.disjoint_union_right.mpr ⟨hK'a₁, hK'S⟩),
              rfl, rfl⟩))
      · cases L with
        | hole =>
          rcases (Term.isValue_iff v).mp hv with ⟨_, _, rfl⟩
          rw [SubCtx.plug_hole] at heq; exact absurd heq (Term.lam_ne_esub _ _ _ _ _)
        | esub L₁ z w' =>
          simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hLS
          simp only [SubCtx.plug_esub] at heq
          have hww : w' = w := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
            (insert y (insert z (S ∪ v.fv ∪ a₁.fv ∪ a₁'.fv ∪ (L₁.plug v).fv ∪ L₁.fv)))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases hy' with ⟨_, _, ⟨⟨⟨⟨⟨hy'S, hy'v⟩, hy'a₁⟩, hy'a₁'⟩, hy'Lv⟩, hy'L₁⟩⟩
          have hstep' : StepWeakGCVal (a₁.swapVar y y')
              ((L₁.swapVar z y').plug (v.swapVar z y')) := by
            rw [SubCtx.plug_swapVar, ← esub_eq_swap_fresh heq.symm hy'a₁' hy'Lv,
              term_swapVar_eq, term_swapVar_eq]
            exact ha₁.perm (Equiv.swap y y')
          have hL₁' : Disjoint (L₁.swapVar z y').capturedVars S := by
            rw [SubCtx.capturedVars_swapVar]; exact disjoint_image_swap hLS.2 hLS.1 hy'S
          rcases ih (a₁.swapVar y y') (by rw [Term.size_swapVar]; omega)
            ((Term.isValue_swapVar z y' v).mpr hv) hL₁' hstep' with
            ⟨L₁₀, π, hπS, hL₁₀S, ha₁₀, hst⟩
          let τ : Equiv.Perm V := Equiv.swap z y'
          have hτS : ∀ p ∈ S, τ p = p := fun p hp =>
            Equiv.swap_apply_of_ne_of_ne (fun h => hLS.1 (h ▸ hp)) (fun h => hy'S (h ▸ hp))
          refine ⟨.esub L₁₀ y' w', π * τ, fun p hp => by simp [hτS p hp, hπS p hp],
            by simp [Finset.disjoint_insert_left, hy'S, hL₁₀S],
            by rw [SubCtx.plug_esub, Term.perm_mul, ← term_swapVar_eq, ← ha₁₀]
               exact Term.esub_eq_esub_swap (Or.inr hy'a₁), fun s hs => ?_⟩
          have h1 := hst (s.swapVar z y')
            (by rw [term_swapVar_eq, term_swapVar_eq]; exact fv_perm_subset_union hτS hs)
          rw [SubCtx.plug_swapVar] at h1
          have hy'Ls : y' ∉ (L₁.plug s).fv := fun hm => by
            rw [subCtx_fv_plug] at hm
            exact (Finset.mem_union.mp hm).elim
              (fun hms => (Finset.mem_union.mp (hs (Finset.mem_sdiff.mp hms).1)).elim hy'v hy'S)
              hy'L₁
          rw [SubCtx.plug_esub, SubCtx.plug_esub, Term.perm_mul, ← term_swapVar_eq,
            ← (Term.esub_eq_esub_swap (Or.inr hy'Ls)).symm]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubL y' w' (stepWeakGCVal_iff.mp h1))
      · cases L with
        | hole =>
          rcases (Term.isValue_iff v).mp hv with ⟨_, _, rfl⟩
          rw [SubCtx.plug_hole] at heq; exact absurd heq (Term.lam_ne_esub _ _ _ _ _)
        | esub L₁ z w' =>
          simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hLS
          simp only [SubCtx.plug_esub] at heq
          have hww : w' = w₁ := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
            (insert y (insert z (S ∪ v.fv ∪ a₁.fv ∪ (L₁.plug v).fv ∪ L₁.fv)))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases hy' with ⟨_, _, ⟨⟨⟨⟨hy'S, hy'v⟩, hy'a₁⟩, hy'Lv⟩, hy'L₁⟩⟩
          let τ : Equiv.Perm V := Equiv.swap z y'
          have hτS : ∀ p ∈ S, τ p = p := fun p hp =>
            Equiv.swap_apply_of_ne_of_ne (fun h => hLS.1 (h ▸ hp)) (fun h => hy'S (h ▸ hp))
          have hL₁' : Disjoint (L₁.swapVar z y').capturedVars S := by
            rw [SubCtx.capturedVars_swapVar]; exact disjoint_image_swap hLS.2 hLS.1 hy'S
          refine ⟨.esub (L₁.swapVar z y') y' w, τ, hτS,
            by simp [Finset.disjoint_insert_left, hy'S, hL₁'],
            by rw [SubCtx.plug_esub, ← term_swapVar_eq, SubCtx.plug_swapVar,
                ← esub_eq_swap_fresh heq.symm hy'a₁ hy'Lv]
               exact Term.esub_eq_esub_swap (Or.inr hy'a₁), fun s hs => ?_⟩
          have hy'Ls : y' ∉ (L₁.plug s).fv := fun hm => by
            rw [subCtx_fv_plug] at hm
            exact (Finset.mem_union.mp hm).elim
              (fun hms => (Finset.mem_union.mp (hs (Finset.mem_sdiff.mp hms).1)).elim hy'v hy'S)
              hy'L₁
          rw [SubCtx.plug_esub, SubCtx.plug_esub, ← term_swapVar_eq, SubCtx.plug_swapVar,
            ← (Term.esub_eq_esub_swap (Or.inr hy'Ls)).symm]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubR _ y' (stepWeakGCVal_iff.mp hw))

private lemma weakCtx_plug_var_of_stepWeakGCVal :
    ∀ (n : ℕ) (b : Term V), b.size ≤ n →
      ∀ {W : WeakCtx V} {z : V} {U : Finset V},
        z ∉ W.capturedVars → Disjoint (insert z W.capturedVars) U →
        StepWeakGCVal b (W.plug (.var z)) →
        ∃ W₀ : WeakCtx V, z ∉ W₀.capturedVars ∧ Disjoint (insert z W₀.capturedVars) U ∧
          b = W₀.plug (.var z) ∧
          ∀ u : Term V, u.fv ⊆ U → StepWeakGCVal (W₀.plug u) (W.plug u) := by
  intro n
  induction n with
  | zero =>
    intro b hsz; exfalso
    cases b using Term.induction with
    | var _ => simp at hsz
    | lam _ _ _ => simp at hsz
    | app _ _ _ _ => simp [Term.size_app] at hsz
    | esub _ _ _ _ _ => simp [Term.size_esub] at hsz
  | succ n ih =>
    intro b hsz W z U hzW hdW hstep
    cases b using Term.induction with
    | var x => exact absurd (stepWeakGCVal_iff.mp hstep) (WeakClosure.not_var rootGCVal_not_var x _)
    | lam x t _ =>
      exact absurd (stepWeakGCVal_iff.mp hstep) (WeakClosure.not_lam rootGCVal_not_lam x t _)
    | app b₁ b₂ _ _ =>
      rw [Term.size_app] at hsz
      rcases stepWeakGCVal_app_iff.mp hstep with ⟨b₁', hb₁, heq⟩ | ⟨b₂', hb₂, heq⟩
      · cases W with
        | hole | esubL _ _ _ | esubR _ _ _ => simp at heq
        | appL W₁ r =>
          simp only [WeakCtx.plug_appL, WeakCtx.capturedVars_appL] at hzW hdW heq
          rcases Term.app_inj.mp heq with ⟨h1, rfl⟩
          rcases ih b₁ (by omega) hzW hdW (h1 ▸ hb₁) with ⟨W₁₀, hz₀, hd₀, hb₁eq, hst⟩
          exact ⟨.appL W₁₀ r, by simpa using hz₀, by simpa using hd₀, by simp [hb₁eq],
            fun u hu => by
              rw [WeakCtx.plug_appL, WeakCtx.plug_appL]
              exact stepWeakGCVal_iff.mpr (WeakClosure.appL r (stepWeakGCVal_iff.mp (hst u hu)))⟩
        | appR l W₁ =>
          simp only [WeakCtx.plug_appR, WeakCtx.capturedVars_appR] at hzW hdW heq
          rcases Term.app_inj.mp heq with ⟨rfl, rfl⟩
          exact ⟨.appR b₁ W₁, by simpa using hzW, by simpa using hdW, by simp, fun u _ => by
            rw [WeakCtx.plug_appR, WeakCtx.plug_appR]
            exact stepWeakGCVal_iff.mpr (WeakClosure.appL (W₁.plug u) (stepWeakGCVal_iff.mp hb₁))⟩
      · cases W with
        | hole | esubL _ _ _ | esubR _ _ _ => simp at heq
        | appL W₁ r =>
          simp only [WeakCtx.plug_appL, WeakCtx.capturedVars_appL] at hzW hdW heq
          rcases Term.app_inj.mp heq with ⟨rfl, rfl⟩
          exact ⟨.appL W₁ b₂, by simpa using hzW, by simpa using hdW, by simp, fun u _ => by
            rw [WeakCtx.plug_appL, WeakCtx.plug_appL]
            exact stepWeakGCVal_iff.mpr (WeakClosure.appR (W₁.plug u) (stepWeakGCVal_iff.mp hb₂))⟩
        | appR l W₁ =>
          simp only [WeakCtx.plug_appR, WeakCtx.capturedVars_appR] at hzW hdW heq
          rcases Term.app_inj.mp heq with ⟨rfl, h2⟩
          rcases ih b₂ (by omega) hzW hdW (h2 ▸ hb₂) with ⟨W₁₀, hz₀, hd₀, hb₂eq, hst⟩
          exact ⟨.appR l W₁₀, by simpa using hz₀, by simpa using hd₀, by simp [hb₂eq],
            fun u hu => by
              rw [WeakCtx.plug_appR, WeakCtx.plug_appR]
              exact stepWeakGCVal_iff.mpr (WeakClosure.appR l (stepWeakGCVal_iff.mp (hst u hu)))⟩
    | esub b₁ y w _ _ =>
      rw [Term.size_esub] at hsz
      rcases stepWeakGCVal_esub_iff.mp hstep with hr | ⟨b₁', hb₁, heq⟩ | ⟨w₁, hw, heq⟩
      · rcases rootGCVal_esub_inv U hr with ⟨K', v', hv', hyb₁, hK'd, hw, hKW'⟩
        have hKW : (K'.perm 1).plug b₁ = W.plug (.var z) := by
          rw [SubCtx.perm_one]; exact hKW'.symm
        rcases subCtx_plug_eq_weakCtx_plug_var K' 1 W (a := b₁) (s := v')
          (S := U ∪ b₁.fv) (U := U) hzW (by simpa [SubCtx.perm_one] using hK'd) hdW hKW with
          ⟨σ, L', W₁, _, hσS, hdL', hzW₁, hdW₁, hb₁σ, hKv, hWu⟩ |
          ⟨σ, W', _, hσS, hzW', hdW', hKv, hWu⟩
        · have hb₁id : b₁.perm σ = b₁ :=
            Term.perm_eq_self_of_idOn_fv (fun p hp => hσS p (Finset.mem_union_right _ hp))
          rw [hb₁id] at hb₁σ; rw [SubCtx.perm_one] at hKv
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (insert z (U ∪ b₁.fv))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          refine ⟨.esubL W₁ y' (L'.plug (v'.perm σ)), by simp [Ne.symm hy'.1, hzW₁],
            by rw [WeakCtx.capturedVars_esubL]
               exact Finset.disjoint_insert_left.mpr
                 ⟨Finset.disjoint_left.mp hdW₁ (Finset.mem_insert_self _ _),
                  Finset.disjoint_insert_left.mpr ⟨hy'.2.1,
                    Finset.disjoint_of_subset_left (Finset.subset_insert z _) hdW₁⟩⟩,
            ?_, fun u hu => ?_⟩
          · rw [WeakCtx.plug_esubL, ← hb₁σ, ← hKv, ← hw]
            have hsw : b₁.swapVar y y' = b₁ := Term.swapVar_eq_self_of_notMem_fv hyb₁ hy'.2.2
            conv_rhs => rw [← hsw]
            exact Term.esub_eq_esub_swap (Or.inr hy'.2.2)
          · have hW₁u : (W₁.plug u).fv ⊆ U ∪ b₁.fv := fun p hp =>
              (Finset.mem_union.mp (weakCtx_fv_plug_subset_plug W₁ (.var z) u hp)).elim
                (fun hp₁ => Finset.mem_union_right _ (hb₁σ ▸ hp₁))
                (fun hpu => Finset.mem_union_left _ (hu hpu))
            rw [WeakCtx.plug_esubL, hWu u hu]
            exact stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
              ⟨L', W₁.plug u, v'.perm σ, y', (Term.isValue_perm σ v').mpr hv',
                fun hm => (Finset.mem_union.mp (hW₁u hm)).elim hy'.2.1 hy'.2.2,
                Finset.disjoint_of_subset_right hW₁u hdL', rfl, rfl⟩))
        · have hb₁id : b₁.perm σ = b₁ :=
            Term.perm_eq_self_of_idOn_fv (fun p hp => hσS p (Finset.mem_union_right _ hp))
          rw [SubCtx.perm_one] at hKv
          refine ⟨.esubR b₁ y W', by simpa using hzW', by simpa using hdW',
            by rw [WeakCtx.plug_esubR, ← hKv, ← hw], fun u hu => ?_⟩
          rcases hWu u hu with ⟨L', hdL', hWueq, hL'eq⟩
          rw [hb₁id] at hWueq; rw [WeakCtx.plug_esubR, ← hL'eq, hWueq]
          exact stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
            ⟨L', b₁, v'.perm σ, y, (Term.isValue_perm σ v').mpr hv', hyb₁,
              Finset.disjoint_of_subset_right Finset.subset_union_right hdL', rfl, rfl⟩))
      · cases W with
        | hole | appL _ _ | appR _ _ => simp at heq
        | esubL W₁ y₀ w₀ =>
          simp only [WeakCtx.plug_esubL, WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
            Finset.disjoint_insert_left] at hzW hdW heq
          have hww : w₀ = w := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
            (insert z (insert y (insert y₀
              (U ∪ b₁.fv ∪ b₁'.fv ∪ (W₁.plug (.var z)).fv ∪ W₁.fv))))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases hy' with ⟨hy'z, _, _, ⟨⟨⟨⟨hy'U, hy'b₁⟩, hy'b₁'⟩, hy'W₁z⟩, hy'W₁⟩⟩
          have hstep' : StepWeakGCVal (b₁.swapVar y y') ((W₁.swapVar y₀ y').plug (.var z)) := by
            have hzsw : (Term.var z).swapVar y₀ y' = .var z := by
              rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hzW.1 (Ne.symm hy'z)]
            rw [← hzsw, WeakCtx.plug_swapVar, ← esub_eq_swap_fresh heq.symm hy'b₁' hy'W₁z,
              term_swapVar_eq, term_swapVar_eq]
            exact hb₁.perm (Equiv.swap y y')
          have hzW₁' : z ∉ (W₁.swapVar y₀ y').capturedVars := by
            rw [WeakCtx.capturedVars_swapVar]; exact notMem_image_swap hzW.2 hzW.1 (Ne.symm hy'z)
          have hdW₁' : Disjoint (insert z (W₁.swapVar y₀ y').capturedVars) U := by
            rw [Finset.disjoint_insert_left, WeakCtx.capturedVars_swapVar]
            exact ⟨hdW.1, disjoint_image_swap hdW.2.2 hdW.2.1 hy'U⟩
          have hsz₁ : (b₁.swapVar y y').size ≤ n := by rw [Term.size_swapVar]; omega
          rcases ih (b₁.swapVar y y') hsz₁ hzW₁' hdW₁' hstep' with ⟨W₁₀, hz₀, hd₀, hb₁eq, hst⟩
          refine ⟨.esubL W₁₀ y' w₀, by simp [Ne.symm hy'z, hz₀],
            by rw [WeakCtx.capturedVars_esubL]
               exact Finset.disjoint_insert_left.mpr
                 ⟨hdW.1, Finset.disjoint_insert_left.mpr
                   ⟨hy'U, Finset.disjoint_of_subset_left (Finset.subset_insert z _) hd₀⟩⟩,
            ?_, fun u hu => ?_⟩
          · rw [WeakCtx.plug_esubL, ← hb₁eq]; exact Term.esub_eq_esub_swap (Or.inr hy'b₁)
          · have hW₁u : Term.esub ((W₁.swapVar y₀ y').plug u) y' w₀ =
                Term.esub (W₁.plug u) y₀ w₀ := by
              have hy₀u : y₀ ∉ u.fv := fun h => hdW.2.1 (hu h)
              have hy'u : y' ∉ u.fv := fun h => hy'U (hu h)
              conv_lhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv hy₀u hy'u,
                WeakCtx.plug_swapVar]
              exact (Term.esub_eq_esub_swap (Or.inr fun hm =>
                (Finset.mem_union.mp (WeakCtx.fv_plug_subset W₁ u hm)).elim hy'u hy'W₁)).symm
            rw [WeakCtx.plug_esubL, WeakCtx.plug_esubL, ← hW₁u]
            exact stepWeakGCVal_iff.mpr (WeakClosure.esubL y' w₀ (stepWeakGCVal_iff.mp (hst u hu)))
        | esubR l y₀ W₁ =>
          simp only [WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at hzW hdW heq
          have hww : W₁.plug (.var z) = w := (Term.esub_eq_esub_iff.mp heq).1
          refine ⟨.esubR b₁ y W₁, by simpa using hzW, by simpa using hdW, by simp [hww],
            fun u _ => ?_⟩
          rw [WeakCtx.plug_esubR, WeakCtx.plug_esubR, ← esub_eq_esub_replace_rhs heq.symm]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubL y _ (stepWeakGCVal_iff.mp hb₁))
      · cases W with
        | hole | appL _ _ | appR _ _ => simp at heq
        | esubL W₁ y₀ w₀ =>
          simp only [WeakCtx.plug_esubL, WeakCtx.capturedVars_esubL] at hzW hdW heq
          have hww : w₀ = w₁ := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          refine ⟨.esubL W₁ y₀ w, by simpa [WeakCtx.capturedVars_esubL] using hzW,
            by simpa [WeakCtx.capturedVars_esubL] using hdW,
            by rw [WeakCtx.plug_esubL]; exact (esub_eq_esub_replace_rhs heq).symm,
            fun u _ => ?_⟩
          rw [WeakCtx.plug_esubL, WeakCtx.plug_esubL]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubR (W₁.plug u) y₀ (stepWeakGCVal_iff.mp hw))
        | esubR l y₀ W₁ =>
          simp only [WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at hzW hdW heq
          have hww : W₁.plug (.var z) = w₁ := (Term.esub_eq_esub_iff.mp heq).1
          rcases ih w (by omega) hzW hdW (hww ▸ hw) with ⟨W₁₀, hz₀, hd₀, hweq, hst⟩
          refine ⟨.esubR b₁ y W₁₀, by simpa using hz₀, by simpa using hd₀, by simp [hweq],
            fun u hu => ?_⟩
          rw [WeakCtx.plug_esubR, WeakCtx.plug_esubR, ← esub_eq_esub_replace_rhs heq.symm]
          exact stepWeakGCVal_iff.mpr (WeakClosure.esubR b₁ y (stepWeakGCVal_iff.mp (hst u hu)))

private lemma weakCtx_plug_var_step_of_root {R : Term V → Term V → Prop}
    (hvar : ∀ x r', ¬ R (.var x) r')
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv)
    (happL : ∀ (W₁ : WeakCtx V) (r a₂ : Term V) {x : V} {U : Finset V},
      x ∉ W₁.capturedVars → Disjoint (insert x W₁.capturedVars) U →
      R (.app (W₁.plug (.var x)) r) a₂ →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        a₂ = W'.plug (.var x) ∧ ∀ u, u.fv ⊆ U → WeakClosure R (.app (W₁.plug u) r) (W'.plug u))
    (happR : ∀ (l : Term V) (W₁ : WeakCtx V) (a₂ : Term V) {x : V} {U : Finset V},
      x ∉ W₁.capturedVars → Disjoint (insert x W₁.capturedVars) U →
      R (.app l (W₁.plug (.var x))) a₂ →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        a₂ = W'.plug (.var x) ∧ ∀ u, u.fv ⊆ U → WeakClosure R (.app l (W₁.plug u)) (W'.plug u))
    (hesubL : ∀ (W₁ : WeakCtx V) (y : V) (r a₂ : Term V) {x : V} {U : Finset V},
      x ≠ y → x ∉ W₁.capturedVars → x ∉ U → y ∉ U → Disjoint W₁.capturedVars U →
      R (.esub (W₁.plug (.var x)) y r) a₂ →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        a₂ = W'.plug (.var x) ∧ ∀ u, u.fv ⊆ U → WeakClosure R (.esub (W₁.plug u) y r) (W'.plug u))
    (hesubR : ∀ (l : Term V) (y : V) (W₁ : WeakCtx V) (a₂ : Term V) {x : V} {U : Finset V},
      x ∉ W₁.capturedVars → Disjoint (insert x W₁.capturedVars) U →
      R (.esub l y (W₁.plug (.var x))) a₂ →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        a₂ = W'.plug (.var x) ∧ ∀ u, u.fv ⊆ U → WeakClosure R (.esub l y (W₁.plug u)) (W'.plug u))
    (W : WeakCtx V) {x : V} {U : Finset V}
    (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    {a₂ : Term V} (h : WeakClosure R (W.plug (.var x)) a₂) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      a₂ = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U → WeakClosure R (W.plug u) (W'.plug u) := by
  induction W generalizing a₂ with
  | hole => rw [WeakCtx.plug_hole] at h; exact absurd h (WeakClosure.not_var hvar x a₂)
  | appL W₁ r ih =>
    simp only [WeakCtx.plug_appL, WeakCtx.capturedVars_appL] at hxW hdW h
    rcases WeakClosure.app_iff.mp h with hr | ⟨s₁, hs₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩
    · rcases happL W₁ r a₂ hxW hdW hr with ⟨W', hx', hd', heq, hst⟩
      exact ⟨W', hx', hd', heq, fun u hu => by rw [WeakCtx.plug_appL]; exact hst u hu⟩
    · rcases ih hxW hdW hs₁ with ⟨W₁', hx', hd', rfl, hst⟩
      exact ⟨.appL W₁' r, by simpa using hx', by simpa using hd', by simp, fun u hu => by
        rw [WeakCtx.plug_appL, WeakCtx.plug_appL]; exact WeakClosure.appL r (hst u hu)⟩
    · exact ⟨.appL W₁ r₁, by simpa using hxW, by simpa using hdW, by simp, fun u _ => by
        rw [WeakCtx.plug_appL, WeakCtx.plug_appL]; exact WeakClosure.appR (W₁.plug u) hr₁⟩
  | appR l W₁ ih =>
    simp only [WeakCtx.plug_appR, WeakCtx.capturedVars_appR] at hxW hdW h
    rcases WeakClosure.app_iff.mp h with hr | ⟨l₁, hl₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
    · rcases happR l W₁ a₂ hxW hdW hr with ⟨W', hx', hd', heq, hst⟩
      exact ⟨W', hx', hd', heq, fun u hu => by rw [WeakCtx.plug_appR]; exact hst u hu⟩
    · exact ⟨.appR l₁ W₁, by simpa using hxW, by simpa using hdW, by simp, fun u _ => by
        rw [WeakCtx.plug_appR, WeakCtx.plug_appR]; exact WeakClosure.appL (W₁.plug u) hl₁⟩
    · rcases ih hxW hdW hs₁ with ⟨W₁', hx', hd', rfl, hst⟩
      exact ⟨.appR l W₁', by simpa using hx', by simpa using hd', by simp, fun u hu => by
        rw [WeakCtx.plug_appR, WeakCtx.plug_appR]; exact WeakClosure.appR l (hst u hu)⟩
  | esubL W₁ y r ih =>
    simp only [WeakCtx.plug_esubL, WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
      Finset.disjoint_insert_left] at hxW hdW h
    rcases (WeakClosure.esub_iff hperm hfv).mp h with hr | ⟨s₁, hs₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩
    · rcases hesubL W₁ y r a₂ hxW.1 hxW.2 hdW.1 hdW.2.1 hdW.2.2 hr with ⟨W', hx', hd', heq, hst⟩
      exact ⟨W', hx', hd', heq, fun u hu => by rw [WeakCtx.plug_esubL]; exact hst u hu⟩
    · rcases ih hxW.2 (Finset.disjoint_insert_left.mpr ⟨hdW.1, hdW.2.2⟩) hs₁ with
        ⟨W₁', hx', hd', rfl, hst⟩
      exact ⟨.esubL W₁' y r, by simp [hxW.1, hx'],
        by rw [WeakCtx.capturedVars_esubL]
           exact Finset.disjoint_insert_left.mpr ⟨hdW.1, Finset.disjoint_insert_left.mpr
             ⟨hdW.2.1, Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd'⟩⟩,
        by simp, fun u hu => by
          rw [WeakCtx.plug_esubL, WeakCtx.plug_esubL]; exact WeakClosure.esubL y r (hst u hu)⟩
    · exact ⟨.esubL W₁ y r₁, by simp [hxW.1, hxW.2],
        by rw [WeakCtx.capturedVars_esubL]
           exact Finset.disjoint_insert_left.mpr
             ⟨hdW.1, Finset.disjoint_insert_left.mpr ⟨hdW.2.1, hdW.2.2⟩⟩,
        by simp, fun u _ => by
          rw [WeakCtx.plug_esubL, WeakCtx.plug_esubL]; exact WeakClosure.esubR (W₁.plug u) y hr₁⟩
  | esubR l y W₁ ih =>
    simp only [WeakCtx.plug_esubR, WeakCtx.capturedVars_esubR] at hxW hdW h
    rcases (WeakClosure.esub_iff hperm hfv).mp h with hr | ⟨l₁, hl₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
    · rcases hesubR l y W₁ a₂ hxW hdW hr with ⟨W', hx', hd', heq, hst⟩
      exact ⟨W', hx', hd', heq, fun u hu => by rw [WeakCtx.plug_esubR]; exact hst u hu⟩
    · exact ⟨.esubR l₁ y W₁, by simpa using hxW, by simpa using hdW, by simp, fun u _ => by
        rw [WeakCtx.plug_esubR, WeakCtx.plug_esubR]; exact WeakClosure.esubL y (W₁.plug u) hl₁⟩
    · rcases ih hxW hdW hs₁ with ⟨W₁', hx', hd', rfl, hst⟩
      exact ⟨.esubR l y W₁', by simpa using hx', by simpa using hd', by simp, fun u hu => by
        rw [WeakCtx.plug_esubR, WeakCtx.plug_esubR]; exact WeakClosure.esubR l y (hst u hu)⟩

private lemma weakCtx_plug_var_stepWeakMult (W : WeakCtx V) {x : V} {U : Finset V}
    (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    {a₂ : Term V} (h : StepWeakMult (W.plug (.var x)) a₂) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      a₂ = W'.plug (.var x) ∧
      ∀ u : Term V, u.fv ⊆ U → StepWeakMult (W.plug u) (W'.plug u) := by
  have hres := weakCtx_plug_var_step_of_root (R := RootMult) rootMult_not_var
    (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun W₁ r a₂ {x U} hxW hdW hr => ?_) (fun l W₁ a₂ {x U} hxW hdW hr => ?_)
    (fun _ _ _ _ {_ _} _ _ _ _ _ hr =>
      let ⟨_, _, _, _, _, he, _⟩ := rootMult_iff.mp hr; absurd he.symm (Term.app_ne_esub _ _ _ _ _))
    (fun _ _ _ _ {_ _} _ _ hr =>
      let ⟨_, _, _, _, _, he, _⟩ := rootMult_iff.mp hr; absurd he.symm (Term.app_ne_esub _ _ _ _ _))
    W hxW hdW (stepWeakMult_iff.mp h)
  · rcases hres with ⟨W', hx', hd', heq, hst⟩
    exact ⟨W', hx', hd', heq, fun u hu => stepWeakMult_iff.mpr (hst u hu)⟩
  · rcases rootMult_iff.mp hr with ⟨L, y, e, r', _, heq, rfl⟩
    rcases Term.app_inj.mp heq with ⟨hL, rfl⟩
    rcases SubCtx.exists_disjoint_plug (r.fv ∪ U) L (.lam y e) with ⟨L', σ', hL'd, hL'eq⟩
    have hroot' : RootMult (.app (W₁.plug (.var x)) r)
        (L'.plug (.esub (e.perm σ') (σ' y) r)) :=
      rootMult_iff.mpr ⟨L', σ' y, e.perm σ', r,
        Finset.disjoint_of_subset_right Finset.subset_union_left hL'd,
        by rw [hL, hL'eq, Term.perm_lam], rfl⟩
    have ha₂eq := RootMult.unique hr hroot'
    have hL'W : (L'.perm 1).plug (.lam (σ' y) (e.perm σ')) = W₁.plug (.var x) := by
      rw [SubCtx.perm_one, ← Term.perm_lam, ← hL'eq, hL]
    rcases subCtx_plug_eq_weakCtx_plug_var L' 1 W₁ (a := .lam (σ' y) (e.perm σ'))
      (s := .esub (e.perm σ') (σ' y) r) (S := r.fv ∪ U) (U := U) hxW
      (by simpa [SubCtx.perm_one] using hL'd) hdW hL'W with
      ⟨σ, _, W₂, _, _, _, hxW₂, _, hlam, _, _⟩ | ⟨σ, W', _, hσS, hxW', hdW', hsW', hWu⟩
    · exfalso
      have hm : x ∈ ((Term.lam (σ' y) (e.perm σ')).perm σ).ofv := by
        rw [hlam]; exact WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp [Term.ofv_var]) hxW₂
      simp [Term.perm_lam] at hm
    · rw [SubCtx.perm_one] at hsW'
      refine ⟨W', hxW', hdW', ha₂eq.trans hsW', fun u hu => ?_⟩
      rcases hWu u hu with ⟨L'', hdL'', hW₁u, hL''u⟩
      have hrσ := Term.perm_eq_self_of_idOn_fv (fun p hp => hσS p (Finset.mem_union_left _ hp))
      rw [hW₁u, ← hL''u, Term.perm_lam, Term.perm_esub, hrσ]
      exact WeakClosure.of_root (rootMult_iff.mpr
        ⟨L'', σ (σ' y), (e.perm σ').perm σ, r,
          Finset.disjoint_of_subset_right Finset.subset_union_left hdL'', rfl, rfl⟩)
  · rcases rootMult_iff.mp hr with ⟨L, y, e, r', _, heq, rfl⟩
    rcases Term.app_inj.mp heq with ⟨hL, rfl⟩
    rcases SubCtx.exists_disjoint_plug (insert x (U ∪ (W₁.plug (.var x)).fv)) L (.lam y e) with
      ⟨L', σ', hL'd, hL'eq⟩
    have hxL' := Finset.disjoint_right.mp hL'd (Finset.mem_insert_self _ _)
    have hL'U := Finset.disjoint_of_subset_right
      (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)) hL'd
    have hL'W := Finset.disjoint_of_subset_right
      (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)) hL'd
    have hroot' : RootMult (.app l (W₁.plug (.var x)))
        (L'.plug (.esub (e.perm σ') (σ' y) (W₁.plug (.var x)))) :=
      rootMult_iff.mpr ⟨L', σ' y, e.perm σ', W₁.plug (.var x), hL'W,
        by rw [hL, hL'eq, Term.perm_lam], rfl⟩
    refine ⟨L'.toWeakCtx.comp (.esubR (e.perm σ') (σ' y) W₁),
      by simp [WeakCtx.capturedVars_comp, SubCtx.capturedVars_toWeakCtx, hxL', hxW],
      by rw [WeakCtx.capturedVars_comp, SubCtx.capturedVars_toWeakCtx, WeakCtx.capturedVars_esubR]
         exact Finset.disjoint_insert_left.mpr
           ⟨Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _),
            Finset.disjoint_union_left.mpr
              ⟨hL'U, Finset.disjoint_of_subset_left (Finset.subset_insert x _) hdW⟩⟩,
      by rw [RootMult.unique hr hroot', WeakCtx.plug_comp, SubCtx.plug_toWeakCtx,
          WeakCtx.plug_esubR],
      fun u hu => ?_⟩
    have hL'u : Disjoint L'.capturedVars (W₁.plug u).fv :=
      Finset.disjoint_of_subset_right
        ((weakCtx_fv_plug_subset_plug W₁ (.var x) u).trans (Finset.union_subset_union_right hu))
        (Finset.disjoint_union_right.mpr ⟨hL'W, hL'U⟩)
    rw [WeakCtx.plug_comp, SubCtx.plug_toWeakCtx, WeakCtx.plug_esubR]
    exact WeakClosure.of_root (rootMult_iff.mpr
      ⟨L', σ' y, e.perm σ', W₁.plug u, hL'u, by rw [hL, hL'eq, Term.perm_lam], rfl⟩)

private lemma weakCtx_plug_var_stepWeakGCVal (W : WeakCtx V) {x : V} {U : Finset V}
    (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    {a₂ : Term V} (h : StepWeakGCVal (W.plug (.var x)) a₂) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      a₂ = W'.plug (.var x) ∧
      ∀ u : Term V, u.fv ⊆ U → StepWeakGCVal (W.plug u) (W'.plug u) := by
  have hres := weakCtx_plug_var_step_of_root (R := RootGCVal) rootGCVal_not_var
    (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun _ _ _ {_ _} _ _ hr =>
      let ⟨_, _, _, _, _, _, _, he, _⟩ :=
        rootGCVal_iff.mp hr; absurd he (Term.app_ne_esub _ _ _ _ _))
    (fun _ _ _ {_ _} _ _ hr =>
      let ⟨_, _, _, _, _, _, _, he, _⟩ :=
        rootGCVal_iff.mp hr; absurd he (Term.app_ne_esub _ _ _ _ _))
    (fun W₁ y r a₂ {x U} hxy hxW₁ hxU hyU hdW₁ hr => ?_)
    (fun l y W₁ a₂ {x U} hxW₁ hdW₁ hr => ?_)
    W hxW hdW (stepWeakGCVal_iff.mp h)
  · rcases hres with ⟨W', hx', hd', heq, hst⟩
    exact ⟨W', hx', hd', heq, fun u hu => stepWeakGCVal_iff.mpr (hst u hu)⟩
  · rcases rootGCVal_esub_inv (insert x U) hr with ⟨L', v', hv', hyW, hL'd, hr_eq, rfl⟩
    have hxL' : x ∉ L'.capturedVars := Finset.disjoint_right.mp hL'd
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hL'U := Finset.disjoint_of_subset_right
      (Finset.Subset.trans (Finset.subset_insert _ _) Finset.subset_union_left) hL'd
    have hL'W := Finset.disjoint_of_subset_right Finset.subset_union_right hL'd
    refine ⟨L'.toWeakCtx.comp W₁,
      by simp [WeakCtx.capturedVars_comp, SubCtx.capturedVars_toWeakCtx, hxL', hxW₁],
      by rw [WeakCtx.capturedVars_comp, SubCtx.capturedVars_toWeakCtx]
         exact Finset.disjoint_insert_left.mpr
           ⟨hxU, Finset.disjoint_union_left.mpr ⟨hL'U, hdW₁⟩⟩,
      by rw [WeakCtx.plug_comp, SubCtx.plug_toWeakCtx], fun u hu => ?_⟩
    have hW₁u : (W₁.plug u).fv ⊆ (W₁.plug (.var x)).fv ∪ U :=
      (weakCtx_fv_plug_subset_plug W₁ (.var x) u).trans (Finset.union_subset_union_right hu)
    rw [WeakCtx.plug_comp, SubCtx.plug_toWeakCtx]
    exact WeakClosure.of_root (rootGCVal_iff.mpr
      ⟨L', W₁.plug u, v', y, hv', fun hm => (Finset.mem_union.mp (hW₁u hm)).elim hyW hyU,
        Finset.disjoint_of_subset_right hW₁u (Finset.disjoint_union_right.mpr ⟨hL'W, hL'U⟩),
        by rw [hr_eq], rfl⟩)
  · rcases rootGCVal_esub_inv U hr with ⟨L', v', hv', hyl, hL'd, hW₁L, rfl⟩
    have hL'W : (L'.perm 1).plug v' = W₁.plug (.var x) := by rw [SubCtx.perm_one, ← hW₁L]
    rcases subCtx_plug_eq_weakCtx_plug_var L' 1 W₁ (a := v') (s := l)
      (S := U ∪ l.fv) (U := U) hxW₁ (by simpa [SubCtx.perm_one] using hL'd) hdW₁ hL'W with
      ⟨σ, _, W₂, _, _, _, hxW₂, _, hval, _, _⟩ | ⟨σ, W', _, hσS, hxW', hdW', hsW', hWu⟩
    · exfalso
      rcases (Term.isValue_iff _).mp ((Term.isValue_perm σ v').mpr hv') with ⟨_, _, heq'⟩
      have hm : x ∈ (v'.perm σ).ofv := by
        rw [hval]; exact WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp [Term.ofv_var]) hxW₂
      simp [heq'] at hm
    · rw [SubCtx.perm_one] at hsW'
      refine ⟨W', hxW', hdW', hsW', fun u hu => ?_⟩
      rcases hWu u hu with ⟨L'', hdL'', hW₁u, hL''u⟩
      rw [Term.perm_eq_self_of_idOn_fv (fun p hp => hσS p (Finset.mem_union_right _ hp))] at hL''u
      rw [hW₁u, ← hL''u]
      exact WeakClosure.of_root (rootGCVal_iff.mpr
        ⟨L'', l, v'.perm σ, y, (Term.isValue_perm σ v').mpr hv', hyl,
          Finset.disjoint_of_subset_right Finset.subset_union_right hdL'', rfl, rfl⟩)

/-! ## Section 2: Local and Global Postponement of Garbage Collection by Value -/

/-- Local postponement of weak garbage collection by value over weak multiplicative steps:
if `t →_{wgcv} t' →_{wm} t''`, then `t →_{wm} t''' →_{wgcv} t''` for some `t'''`. -/
theorem local_postponement_stepWeakGCVal_stepWeakMult {t t' t'' : Term V}
    (h₁ : StepWeakGCVal t t') (h₂ : StepWeakMult t' t'') :
    ∃ t''', StepWeakMult t t''' ∧ StepWeakGCVal t''' t'' := by
  have hroot_gc : ∀ a b c : Term V, RootGCVal a b → WeakClosure RootMult b c →
      ∃ t''', WeakClosure RootMult a t''' ∧ WeakClosure RootGCVal t''' c := by
    intro a b c hr₂ h₁'
    rcases rootGCVal_iff.mp hr₂ with ⟨L, t₀, v, x, hv, hx, hd, rfl, rfl⟩
    rcases subCtx_plug_stepWeakMult_inv L (stepWeakMult_iff.mpr h₁') with
      ⟨t₁, ht₁, rfl⟩ | ⟨L', hcap, rfl, hstep⟩
    · exact ⟨.esub t₁ x (L.plug v), WeakClosure.esubL x (L.plug v) (stepWeakMult_iff.mp ht₁),
        WeakClosure.of_root (rootGCVal_iff.mpr ⟨L, t₁, v, x, hv,
          fun hm => hx (ht₁.fv_subset hm), Finset.disjoint_of_subset_right ht₁.fv_subset hd,
          rfl, rfl⟩)⟩
    · exact ⟨.esub t₀ x (L'.plug v), WeakClosure.esubR t₀ x (stepWeakMult_iff.mp (hstep v)),
        WeakClosure.of_root (rootGCVal_iff.mpr ⟨L', t₀, v, x, hv, hx, hcap.symm ▸ hd, rfl, rfl⟩)⟩
  have h := weakClosure_postpone_of_root (R₁ := RootMult) (R₂ := RootGCVal)
    (Q₁ := WeakClosure RootMult) (Q₂ := WeakClosure RootGCVal)
    rootGCVal_not_var rootGCVal_not_lam (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun _ _ hr => hr) (fun _ _ hr => hr)
    (fun W _ _ hr => WeakClosure.plug W hr) (fun W _ _ hr => WeakClosure.plug W hr)
    hroot_gc (fun a b c h₂' hr₁ => ?_) t t' t''
    (stepWeakGCVal_iff.mp h₁) (stepWeakMult_iff.mp h₂)
  · rcases h with ⟨t''', hm, hg⟩
    exact ⟨t''', stepWeakMult_iff.mpr hm, stepWeakGCVal_iff.mpr hg⟩
  · rcases rootMult_iff.mp hr₁ with ⟨L, x, e, u, hd, hb, rfl⟩
    cases a using Term.induction with
    | var z => exact absurd h₂' (WeakClosure.not_var rootGCVal_not_var z _)
    | lam z e₀ _ => exact absurd h₂' (WeakClosure.not_lam rootGCVal_not_lam z e₀ _)
    | esub a₁ y w _ _ =>
      rcases stepWeakGCVal_esub_iff.mp (stepWeakGCVal_iff.mpr h₂') with
        hr | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
      · exact hroot_gc _ _ _ hr (WeakClosure.of_root hr₁)
      · exact absurd (heq.symm.trans hb) (Term.esub_ne_app _ _ _ _ _)
      · exact absurd (heq.symm.trans hb) (Term.esub_ne_app _ _ _ _ _)
    | app a₁ a₂ _ _ =>
      rcases stepWeakGCVal_app_iff.mp (stepWeakGCVal_iff.mpr h₂') with
        ⟨a₁', ha₁, heq⟩ | ⟨a₂', ha₂, heq⟩
      · rcases Term.app_inj.mp (heq.symm.trans hb) with ⟨hL, hu⟩; subst hu
        rcases subCtx_plug_val_of_stepWeakGCVal a₁.size a₁ le_rfl (L := L) (v := .lam x e)
          (S := a₂.fv) (by simp) hd (hL ▸ ha₁) with ⟨L₀, π, hπa₂, hL₀a₂, ha₁eq, hst⟩
        have ha₂π : a₂.perm π = a₂ := Term.perm_eq_self_of_idOn_fv hπa₂
        have hfv : (Term.esub e x a₂).fv ⊆ (Term.lam x e).fv ∪ a₂.fv := by
          simp [Term.fv_esub, Term.fv_lam]
        have hstep := hst (.esub e x a₂) hfv; rw [Term.perm_esub, ha₂π] at hstep
        refine ⟨L₀.plug (.esub (e.perm π) (π x) a₂), ?_, stepWeakGCVal_iff.mp hstep⟩
        rw [ha₁eq, Term.perm_lam]
        exact WeakClosure.of_root (rootMult_iff.mpr ⟨L₀, π x, e.perm π, a₂, hL₀a₂, rfl, rfl⟩)
      · rcases Term.app_inj.mp (heq.symm.trans hb) with ⟨rfl, rfl⟩
        rcases SubCtx.exists_disjoint_plug (a₂.fv ∪ a₂'.fv) L (.lam x e) with
          ⟨L', σ', hL'd, hL'eq⟩
        have hL'a₂ := Finset.disjoint_of_subset_right Finset.subset_union_left hL'd
        have hL'u := Finset.disjoint_of_subset_right Finset.subset_union_right hL'd
        have hroot' : RootMult (.app (L.plug (.lam x e)) a₂')
            (L'.plug (.esub (e.perm σ') (σ' x) a₂')) :=
          rootMult_iff.mpr ⟨L', σ' x, e.perm σ', a₂', hL'u, by rw [hL'eq, Term.perm_lam], rfl⟩
        have hceq : L.plug (.esub e x a₂') = L'.plug (.esub (e.perm σ') (σ' x) a₂') :=
          RootMult.unique (rootMult_iff.mpr ⟨L, x, e, a₂', hd, rfl, rfl⟩) hroot'
        refine ⟨L'.plug (.esub (e.perm σ') (σ' x) a₂),
          WeakClosure.of_root (rootMult_iff.mpr
            ⟨L', σ' x, e.perm σ', a₂, hL'a₂, by rw [hL'eq, Term.perm_lam], rfl⟩), ?_⟩
        rw [hceq, ← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
        exact WeakClosure.plug L'.toWeakCtx (WeakClosure.esubR _ _ (stepWeakGCVal_iff.mp ha₂))

/-- Local postponement of weak garbage collection by value over weak exponential steps:
if `t →_{wgcv} t' →_{we} t''`, then `t →_{we} t''' →_{wgcv}^+ t''` for some `t'''`. -/
theorem local_postponement_stepWeakGCVal_stepWeakExp {t t' t'' : Term V}
    (h₁ : StepWeakGCVal t t') (h₂ : StepWeakExp t' t'') :
    ∃ t''', StepWeakExp t t''' ∧ Relation.TransGen StepWeakGCVal t''' t'' := by
  have heq_gcv : (StepWeakGCVal (V := V)) = WeakClosure RootGCVal := by
    funext a b; exact stepWeakGCVal_def a b
  have hroot_gc : ∀ a b c : Term V, RootGCVal a b → WeakClosure (RootExp fun _ => True) b c →
      ∃ t''', WeakClosure (RootExp fun _ => True) a t''' ∧
        Relation.TransGen (WeakClosure RootGCVal) t''' c := by
    intro a b c hr₂ h₁'
    rcases rootGCVal_iff.mp hr₂ with ⟨L, t₀, v, x, hv, hx, hd, rfl, rfl⟩
    have haofv : Disjoint L.capturedVars t₀.ofv :=
      Finset.disjoint_of_subset_right (Term.ofv_subset_fv t₀) hd
    rcases subCtx_plug_stepWeakExp_inv L hd haofv (stepWeakExp_iff.mpr h₁') with
      ⟨t₁, ht₁, rfl⟩ | hL'
    · exact ⟨.esub t₁ x (L.plug v), WeakClosure.esubL x (L.plug v) (stepWeakExp_iff.mp ht₁),
        Relation.TransGen.single (WeakClosure.of_root (rootGCVal_iff.mpr
          ⟨L, t₁, v, x, hv, fun hm => hx (ht₁.fv_subset hm),
            Finset.disjoint_of_subset_right ht₁.fv_subset hd, rfl, rfl⟩))⟩
    · rcases hL' v with ⟨L', σ, hσt₀, hdL', hceq, hstep⟩
      rw [Term.perm_eq_self_of_idOn_fv hσt₀] at hceq
      exact ⟨.esub t₀ x (L'.plug (v.perm σ)),
        WeakClosure.esubR t₀ x (stepWeakExp_iff.mp hstep),
        Relation.TransGen.single (hceq ▸ WeakClosure.of_root (rootGCVal_iff.mpr
          ⟨L', t₀, v.perm σ, x, (Term.isValue_perm σ v).mpr hv, hx, hdL', rfl, rfl⟩))⟩
  have h := weakClosure_postpone_of_root (R₁ := RootExp fun _ => True) (R₂ := RootGCVal)
    (Q₁ := WeakClosure (RootExp fun _ => True))
    (Q₂ := Relation.TransGen (WeakClosure RootGCVal))
    rootGCVal_not_var rootGCVal_not_lam (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun π _ _ hr => hr.perm π fun _ _ => trivial) (fun _ _ hr => hr.fv_subset)
    (fun _ _ hr => hr) (fun _ _ hr => Relation.TransGen.single hr)
    (fun W _ _ hr => WeakClosure.plug W hr) (fun W _ _ hr => transGen_weakClosure_plug W hr)
    hroot_gc (fun a b c h₂' hr₁ => ?_) t t' t''
    (stepWeakGCVal_iff.mp h₁) (stepWeakExp_iff.mp h₂)
  · rcases h with ⟨t''', he, hg⟩
    exact ⟨t''', stepWeakExp_iff.mpr he, heq_gcv ▸ hg⟩
  · rcases rootExp_iff.mp hr₁ with ⟨W, x₀, u, _, hx₀W, hdW, hb, rfl⟩
    cases a using Term.induction with
    | var z => exact absurd h₂' (WeakClosure.not_var rootGCVal_not_var z _)
    | lam z e₀ _ => exact absurd h₂' (WeakClosure.not_lam rootGCVal_not_lam z e₀ _)
    | app a₁ a₂ _ _ =>
      rcases stepWeakGCVal_app_iff.mp (stepWeakGCVal_iff.mpr h₂') with
        ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;>
        exact absurd (heq.symm.trans hb) (Term.app_ne_esub _ _ _ _ _)
    | esub a₁ y w _ _ =>
      rcases stepWeakGCVal_esub_iff.mp (stepWeakGCVal_iff.mpr h₂') with
        hr | ⟨a₁', ha₁, heq⟩ | ⟨w₁, hw, heq⟩
      · exact hroot_gc _ _ _ hr (WeakClosure.of_root hr₁)
      · have heq' : Term.esub a₁' y w = Term.esub (W.plug (.var x₀)) x₀ u := heq.symm.trans hb
        have hwu : w = u := (Term.esub_eq_esub_iff.mp heq').1; subst hwu
        obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
          (insert y (insert x₀ (w.fv ∪ a₁.fv ∪ a₁'.fv ∪ (W.plug (.var x₀)).fv ∪ W.fv)))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
        rcases hz with ⟨_, _, ⟨⟨⟨⟨hzw, hza₁⟩, hza₁'⟩, hzWx₀⟩, hzW⟩⟩
        rcases weakCtx_swapVar_capturedVars hx₀W hdW hzw with ⟨hzW', hdW'⟩
        have hstep' : StepWeakGCVal (a₁.swapVar y z) ((W.swapVar x₀ z).plug (.var z)) := by
          have hzsw : (Term.var x₀).swapVar x₀ z = .var z := by
            rw [Term.swapVar_var, Equiv.swap_apply_left]
          rw [← hzsw, WeakCtx.plug_swapVar, ← esub_eq_swap_fresh heq' hza₁' hzWx₀,
            term_swapVar_eq, term_swapVar_eq]
          exact ha₁.perm (Equiv.swap y z)
        rcases weakCtx_plug_var_of_stepWeakGCVal (a₁.swapVar y z).size (a₁.swapVar y z) le_rfl
          hzW' hdW' hstep' with ⟨W₀, hz₀, hd₀, ha₁eq, hst⟩
        have ht_eq : Term.esub a₁ y w = Term.esub (W₀.plug (.var z)) z w := by
          rw [← ha₁eq]; exact Term.esub_eq_esub_swap (Or.inr hza₁)
        have ht''_eq : Term.esub (W.plug w) x₀ w = Term.esub ((W.swapVar x₀ z).plug w) z w := by
          have hx₀w : x₀ ∉ w.fv := Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)
          conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv hx₀w hzw, WeakCtx.plug_swapVar]
          exact Term.esub_eq_esub_swap (Or.inr fun hm =>
            (Finset.mem_union.mp (WeakCtx.fv_plug_subset W w hm)).elim hzw hzW)
        refine ⟨.esub (W₀.plug w) z w, ?_, Relation.TransGen.single ?_⟩
        · rw [ht_eq]
          exact WeakClosure.of_root (rootExp_iff.mpr ⟨W₀, z, w, trivial, hz₀, hd₀, rfl, rfl⟩)
        · rw [ht''_eq]
          exact WeakClosure.esubL z w (stepWeakGCVal_iff.mp (hst w (Finset.Subset.refl _)))
      · have heq' : Term.esub a₁ y w₁ = Term.esub (W.plug (.var x₀)) x₀ u := heq.symm.trans hb
        have hwu : w₁ = u := (Term.esub_eq_esub_iff.mp heq').1; subst hwu
        obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
          (insert x₀ (w.fv ∪ w₁.fv ∪ (W.plug (.var x₀)).fv ∪ W.fv))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
        rcases hz with ⟨_, ⟨⟨⟨hzw, hzw₁⟩, hzWx₀⟩, hzW⟩⟩
        have hWsw := weakCtx_swapVar_capturedVars hx₀W hdW hzw₁
        have hWsw_d := Finset.disjoint_of_subset_left (Finset.subset_insert z _) hWsw.2
        rcases weakCtx_exists_disjoint_plug (insert z (w.fv ∪ w₁.fv)) (W.swapVar x₀ z) with
          ⟨W', hW'S, hW'plug⟩
        have hzW' := Finset.disjoint_right.mp hW'S (Finset.mem_insert_self _ _)
        have hdW'w : Disjoint (insert z W'.capturedVars) w.fv :=
          Finset.disjoint_insert_left.mpr ⟨hzw, Finset.disjoint_of_subset_right
            (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)) hW'S⟩
        have hdW'w₁ := Finset.disjoint_of_subset_right
          (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)) hW'S
        have hW'z : W'.plug (.var z) = (W.swapVar x₀ z).plug (.var z) :=
          hW'plug (.var z) (by simp [hWsw.1]) (by simp [hzW'])
        have hW'w₁ : W'.plug w₁ = (W.swapVar x₀ z).plug w₁ := hW'plug w₁ hWsw_d hdW'w₁
        have ht_eq : Term.esub a₁ y w = Term.esub (W'.plug (.var z)) z w := by
          rw [hW'z]
          have hzsw : (Term.var x₀).swapVar x₀ z = .var z := by
            rw [Term.swapVar_var, Equiv.swap_apply_left]
          conv_rhs => arg 1; rw [← hzsw, WeakCtx.plug_swapVar]
          rw [← Term.esub_eq_esub_swap (Or.inr hzWx₀)]
          exact esub_eq_esub_replace_rhs heq'
        have ht''_eq : Term.esub (W.plug w₁) x₀ w₁ = Term.esub (W'.plug w₁) z w₁ := by
          rw [hW'w₁]
          have hx₀w₁ : x₀ ∉ w₁.fv := Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)
          conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv hx₀w₁ hzw₁,
            WeakCtx.plug_swapVar]
          exact Term.esub_eq_esub_swap (Or.inr fun hm =>
            (Finset.mem_union.mp (WeakCtx.fv_plug_subset W w₁ hm)).elim hzw₁ hzW)
        refine ⟨.esub (W'.plug w) z w, ?_, ?_⟩
        · rw [ht_eq]
          exact WeakClosure.of_root (rootExp_iff.mpr ⟨W', z, w, trivial, hzW', hdW'w, rfl, rfl⟩)
        · rw [ht''_eq]
          exact Relation.TransGen.trans
            (Relation.TransGen.single
              (WeakClosure.esubL z w (WeakClosure.plug W' (stepWeakGCVal_iff.mp hw))))
            (Relation.TransGen.single
              (WeakClosure.esubR (W'.plug w₁) z (stepWeakGCVal_iff.mp hw)))

private def weakSSCSeqToBool :
    {t t' : Term V} → WeakSSCSeq t t' →
      Relation.LabeledSeq (fun (b : Bool) x y ↦
        if b then StepWeakNonGC x y else StepWeakGCVal x y) t t'
  | t, _, .nil _ => .nil t
  | _, _, .cons (l := l) h d =>
    match l, h with
    | .mult, hm => .cons (l := true)
        (by simpa using stepWeakNonGC_iff.mpr (Or.inl ((stepWeakSSCLabeled_mult _ _).mp hm)))
        (weakSSCSeqToBool d)
    | .exp, he => .cons (l := true)
        (by simpa using stepWeakNonGC_iff.mpr (Or.inr ((stepWeakSSCLabeled_exp _ _).mp he)))
        (weakSSCSeqToBool d)
    | .gcv, hg => .cons (l := false)
        (by simpa using (stepWeakSSCLabeled_gcv _ _).mp hg) (weakSSCSeqToBool d)

private lemma weakSSCSeqToBool_count_false {t t' : Term V} (d : WeakSSCSeq t t') :
    (weakSSCSeqToBool d).countLabel (· = false) = d.countLabel (· = .gcv) := by
  induction d with
  | nil _ => simp [weakSSCSeqToBool]
  | @cons l _ _ _ _ _ ih => cases l <;> simp [weakSSCSeqToBool, ih]

private lemma weakSSCSeqToBool_count_true {t t' : Term V} (d : WeakSSCSeq t t') :
    (weakSSCSeqToBool d).countLabel (· = true) = d.countLabel (fun l => l ≠ .gcv) := by
  induction d with
  | nil _ => simp [weakSSCSeqToBool]
  | @cons l _ _ _ _ _ ih => cases l <;> simp [weakSSCSeqToBool, ih]

/-- Global postponement of weak garbage collection by value: every weak SSC reduction sequence
`d : t →_w* t'` can be rearranged into a sequence of non-erasing weak steps of the exact same
non-GC length followed by at least as many weak garbage-collection-by-value steps. -/
theorem gc_postponement_weak {t t' : Term V} (d : WeakSSCSeq t t') :
    ∃ (m : Term V) (h : ℕ),
      d.countLabel (· = .gcv) ≤ h ∧
      Relation.RelPow StepWeakNonGC (d.countLabel (fun l => l ≠ .gcv)) t m ∧
      Relation.RelPow StepWeakGCVal h m t' := by
  have hpost : ∀ a b c : Term V, StepWeakGCVal a b → StepWeakNonGC b c →
      ∃ e, StepWeakNonGC a e ∧ Relation.TransGen StepWeakGCVal e c := by
    intro a b c hgc hngc
    rcases stepWeakNonGC_iff.mp hngc with hm | he
    · rcases local_postponement_stepWeakGCVal_stepWeakMult hgc hm with ⟨e, hm', hgc'⟩
      exact ⟨e, stepWeakNonGC_iff.mpr (Or.inl hm'), Relation.TransGen.single hgc'⟩
    · rcases local_postponement_stepWeakGCVal_stepWeakExp hgc he with ⟨e, he', hgc'⟩
      exact ⟨e, stepWeakNonGC_iff.mpr (Or.inr he'), hgc'⟩
  rcases Relation.strong_postponement_relPow hpost (weakSSCSeqToBool d) with
    ⟨m, h, hle, hngc, hgc⟩
  rw [weakSSCSeqToBool_count_false] at hle
  rw [weakSSCSeqToBool_count_true] at hngc
  exact ⟨m, h, hle, hngc, hgc⟩

/-! ## Section 3: Strict Strong Local Commutations and Normal-Form Reflection -/

/-- Weak garbage collection by value strictly strongly commutes over weak multiplicative
reduction. -/
theorem strictlyStronglyCommutes_stepWeakGCVal_stepWeakMult :
    Relation.StrictlyStronglyCommutes (StepWeakGCVal (V := V)) StepWeakMult := by
  rw [Relation.strictlyStronglyCommutes_iff]
  have heq_mult : (StepWeakMult (V := V)) = WeakClosure RootMult := by
    funext a b; exact stepWeakMult_def a b
  intro t t₁ t₂ h₁ h₂
  have h := weakClosure_commute_of_root (R₁ := RootGCVal) (R₂ := RootMult)
    (Q₁ := WeakClosure RootGCVal) (Q₂ := Relation.TransGen (WeakClosure RootMult))
    rootGCVal_not_var rootGCVal_not_lam (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun _ _ hr => hr) (fun _ _ hr => Relation.TransGen.single hr)
    (fun W _ _ hr => WeakClosure.plug W hr) (fun W _ _ hr => transGen_weakClosure_plug W hr)
    (fun a b₁ b₂ hr₁ h₂' => ?_) (fun a b₁ b₂ h₁' hr₂ => ?_) t t₁ t₂
    (stepWeakGCVal_iff.mp h₁) (stepWeakMult_iff.mp h₂)
  · rcases h with ⟨c, hm, hg⟩
    exact ⟨c, heq_mult ▸ hm, stepWeakGCVal_iff.mpr hg⟩
  · rcases rootGCVal_iff.mp hr₁ with ⟨L, a₀, v, x, hv, hx, hd, rfl, rfl⟩
    rcases stepWeakMult_esub_iff.mp (stepWeakMult_iff.mpr h₂') with
      ⟨a₂, ha₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · refine ⟨L.plug a₂, Relation.TransGen.single ?_, WeakClosure.of_root (rootGCVal_iff.mpr
        ⟨L, a₂, v, x, hv, fun hm => hx (ha₂.fv_subset hm),
          Finset.disjoint_of_subset_right ha₂.fv_subset hd, rfl, rfl⟩)⟩
      rw [← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
      exact WeakClosure.plug L.toWeakCtx (stepWeakMult_iff.mp ha₂)
    · rcases subCtx_plug_stepWeakMult L hv hu₂ with ⟨L', hcap, rfl, hstep⟩
      exact ⟨L'.plug a₀, Relation.TransGen.single (stepWeakMult_iff.mp (hstep a₀)),
        WeakClosure.of_root (rootGCVal_iff.mpr ⟨L', a₀, v, x, hv, hx, hcap.symm ▸ hd, rfl, rfl⟩)⟩
  · rcases rootMult_iff.mp hr₂ with ⟨L, x, e, u, hd, rfl, rfl⟩
    rcases stepWeakGCVal_app_iff.mp (stepWeakGCVal_iff.mpr h₁') with
      ⟨a₁, ha₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · rcases subCtx_plug_stepWeakGCVal L (by simp) u.fv hd ha₁ with ⟨L', hd', rfl, hstep⟩
      have hfv : (Term.esub e x u).fv ⊆ (Term.lam x e).fv ∪ u.fv := by
        simp [Term.fv_esub, Term.fv_lam]
      exact ⟨L'.plug (.esub e x u),
        Relation.TransGen.single (WeakClosure.of_root (rootMult_iff.mpr
          ⟨L', x, e, u, hd', rfl, rfl⟩)),
        stepWeakGCVal_iff.mp (hstep (.esub e x u) hfv)⟩
    · refine ⟨L.plug (.esub e x u₁),
        Relation.TransGen.single (WeakClosure.of_root (rootMult_iff.mpr
          ⟨L, x, e, u₁, Finset.disjoint_of_subset_right hu₁.fv_subset hd, rfl, rfl⟩)), ?_⟩
      rw [← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
      exact WeakClosure.plug L.toWeakCtx (WeakClosure.esubR e x (stepWeakGCVal_iff.mp hu₁))

/-- Weak exponential reduction strictly strongly commutes over weak multiplicative reduction. -/
theorem strictlyStronglyCommutes_stepWeakExp_stepWeakMult :
    Relation.StrictlyStronglyCommutes (StepWeakExp (V := V)) StepWeakMult := by
  rw [Relation.strictlyStronglyCommutes_iff]
  have heq_mult : (StepWeakMult (V := V)) = WeakClosure RootMult := by
    funext a b; exact stepWeakMult_def a b
  intro t t₁ t₂ h₁ h₂
  have h := weakClosure_commute_of_root (R₁ := RootExp fun _ => True) (R₂ := RootMult)
    (Q₁ := WeakClosure (RootExp fun _ => True)) (Q₂ := Relation.TransGen (WeakClosure RootMult))
    rootExp_not_var rootExp_not_lam
    (fun π _ _ hr => hr.perm π fun _ _ => trivial) (fun _ _ hr => hr.fv_subset)
    (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun _ _ hr => hr) (fun _ _ hr => Relation.TransGen.single hr)
    (fun W _ _ hr => WeakClosure.plug W hr) (fun W _ _ hr => transGen_weakClosure_plug W hr)
    (fun a b₁ b₂ hr₁ h₂' => ?_) (fun a b₁ b₂ h₁' hr₂ => ?_) t t₁ t₂
    (stepWeakExp_iff.mp h₁) (stepWeakMult_iff.mp h₂)
  · rcases h with ⟨c, hm, he⟩
    exact ⟨c, heq_mult ▸ hm, stepWeakExp_iff.mpr he⟩
  · rcases rootExp_iff.mp hr₁ with ⟨W, x, u, _, hxW, hdW, rfl, rfl⟩
    rcases stepWeakMult_esub_iff.mp (stepWeakMult_iff.mpr h₂') with
      ⟨a₂, ha₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · rcases weakCtx_plug_var_stepWeakMult W hxW hdW ha₂ with ⟨W', hx', hd', rfl, hst⟩
      exact ⟨.esub (W'.plug u) x u,
        Relation.TransGen.single (WeakClosure.esubL x u
          (stepWeakMult_iff.mp (hst u (Finset.Subset.refl _)))),
        WeakClosure.of_root (rootExp_iff.mpr ⟨W', x, u, trivial, hx', hd', rfl, rfl⟩)⟩
    · exact ⟨.esub (W.plug u₂) x u₂,
        Relation.TransGen.trans
          (Relation.TransGen.single
            (WeakClosure.esubL x u (WeakClosure.plug W (stepWeakMult_iff.mp hu₂))))
          (Relation.TransGen.single
            (WeakClosure.esubR (W.plug u₂) x (stepWeakMult_iff.mp hu₂))),
        WeakClosure.of_root (rootExp_iff.mpr
          ⟨W, x, u₂, trivial, hxW, Finset.disjoint_of_subset_right hu₂.fv_subset hdW, rfl, rfl⟩)⟩
  · rcases rootMult_iff.mp hr₂ with ⟨L, x, e, u, hd, rfl, rfl⟩
    rcases stepWeakExp_app_iff.mp (stepWeakExp_iff.mpr h₁') with
      ⟨a₁, ha₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · rcases subCtx_plug_stepWeakExp_inv L hd (by simp) ha₁ with ⟨a', ha', _⟩ | hL'
      · exact absurd (stepWeakExp_iff.mp ha') (WeakClosure.not_lam rootExp_not_lam x e a')
      · rcases hL' (.esub e x u) with ⟨L', σ, hσu, hdL', rfl, hstep⟩
        rw [Term.perm_esub, Term.perm_eq_self_of_idOn_fv hσu] at hstep
        refine ⟨L'.plug (.esub (e.perm σ) (σ x) u),
          Relation.TransGen.single (WeakClosure.of_root (rootMult_iff.mpr
            ⟨L', σ x, e.perm σ, u, hdL', by rw [Term.perm_lam], rfl⟩)),
          stepWeakExp_iff.mp hstep⟩
    · refine ⟨L.plug (.esub e x u₁),
        Relation.TransGen.single (WeakClosure.of_root (rootMult_iff.mpr
          ⟨L, x, e, u₁, Finset.disjoint_of_subset_right hu₁.fv_subset hd, rfl, rfl⟩)), ?_⟩
      rw [← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
      exact WeakClosure.plug L.toWeakCtx (WeakClosure.esubR e x (stepWeakExp_iff.mp hu₁))

/-- Weak exponential reduction strictly strongly commutes over weak garbage collection by value. -/
theorem strictlyStronglyCommutes_stepWeakExp_stepWeakGCVal :
    Relation.StrictlyStronglyCommutes (StepWeakExp (V := V)) StepWeakGCVal := by
  rw [Relation.strictlyStronglyCommutes_iff]
  have heq_gcv : (StepWeakGCVal (V := V)) = WeakClosure RootGCVal := by
    funext a b; exact stepWeakGCVal_def a b
  intro t t₁ t₂ h₁ h₂
  have h := weakClosure_commute_of_root (R₁ := RootExp fun _ => True) (R₂ := RootGCVal)
    (Q₁ := WeakClosure (RootExp fun _ => True))
    (Q₂ := Relation.TransGen (WeakClosure RootGCVal))
    rootExp_not_var rootExp_not_lam
    (fun π _ _ hr => hr.perm π fun _ _ => trivial) (fun _ _ hr => hr.fv_subset)
    (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun _ _ hr => hr) (fun _ _ hr => Relation.TransGen.single hr)
    (fun W _ _ hr => WeakClosure.plug W hr) (fun W _ _ hr => transGen_weakClosure_plug W hr)
    (fun a b₁ b₂ hr₁ h₂' => ?_) (fun a b₁ b₂ h₁' hr₂ => ?_) t t₁ t₂
    (stepWeakExp_iff.mp h₁) (stepWeakGCVal_iff.mp h₂)
  · rcases h with ⟨c, hg, he⟩
    exact ⟨c, heq_gcv ▸ hg, stepWeakExp_iff.mpr he⟩
  · rcases rootExp_iff.mp hr₁ with ⟨W, x, u, _, hxW, hdW, rfl, rfl⟩
    rcases stepWeakGCVal_esub_iff.mp (stepWeakGCVal_iff.mpr h₂') with
      hr₂ | ⟨a₂, ha₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · exfalso
      rcases rootGCVal_esub_inv ∅ hr₂ with ⟨_, _, _, hxnot, _, _, _⟩
      exact hxnot (Term.ofv_subset_fv _
        (WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp [Term.ofv_var]) hxW))
    · rcases weakCtx_plug_var_stepWeakGCVal W hxW hdW ha₂ with ⟨W', hx', hd', rfl, hst⟩
      exact ⟨.esub (W'.plug u) x u,
        Relation.TransGen.single (WeakClosure.esubL x u
          (stepWeakGCVal_iff.mp (hst u (Finset.Subset.refl _)))),
        WeakClosure.of_root (rootExp_iff.mpr ⟨W', x, u, trivial, hx', hd', rfl, rfl⟩)⟩
    · exact ⟨.esub (W.plug u₂) x u₂,
        Relation.TransGen.trans
          (Relation.TransGen.single
            (WeakClosure.esubL x u (WeakClosure.plug W (stepWeakGCVal_iff.mp hu₂))))
          (Relation.TransGen.single
            (WeakClosure.esubR (W.plug u₂) x (stepWeakGCVal_iff.mp hu₂))),
        WeakClosure.of_root (rootExp_iff.mpr
          ⟨W, x, u₂, trivial, hxW, Finset.disjoint_of_subset_right hu₂.fv_subset hdW, rfl, rfl⟩)⟩
  · rcases rootGCVal_iff.mp hr₂ with ⟨L, a₀, v, x, hv, hx, hd, rfl, rfl⟩
    rcases stepWeakExp_esub_iff.mp (stepWeakExp_iff.mpr h₁') with
      hr₁ | ⟨a₁, ha₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exfalso
      rcases rootExp_iff.mp hr₁ with ⟨W, x₀, u', _, hx₀W, _, heq, _⟩
      have hx₀fv : x₀ ∈ (W.plug (.var x₀)).fv := Term.ofv_subset_fv _
        (WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp [Term.ofv_var]) hx₀W)
      rcases Term.esub_eq_esub_iff.mp heq.symm with ⟨_, ⟨rfl, rfl⟩ | ⟨_, hnot, heq'⟩⟩
      · exact hx hx₀fv
      · have ha₀eq : W.plug (.var x₀) = a₀ := by
          rw [heq', Term.swapVar_eq_self_of_notMem_fv hx hnot]
        exact hnot (ha₀eq ▸ hx₀fv)
    · refine ⟨L.plug a₁, Relation.TransGen.single (WeakClosure.of_root (rootGCVal_iff.mpr
        ⟨L, a₁, v, x, hv, fun hm => hx (ha₁.fv_subset hm),
          Finset.disjoint_of_subset_right ha₁.fv_subset hd, rfl, rfl⟩)), ?_⟩
      rw [← SubCtx.plug_toWeakCtx, ← SubCtx.plug_toWeakCtx]
      exact WeakClosure.plug L.toWeakCtx (stepWeakExp_iff.mp ha₁)
    · have hvofv : Disjoint L.capturedVars v.ofv := by
        rcases (Term.isValue_iff v).mp hv with ⟨_, _, rfl⟩; simp
      rcases subCtx_plug_stepWeakExp_inv L hd hvofv hu₁ with ⟨v', hv', _⟩ | hL'
      · rcases (Term.isValue_iff v).mp hv with ⟨z, e, rfl⟩
        exact absurd (stepWeakExp_iff.mp hv') (WeakClosure.not_lam rootExp_not_lam z e v')
      · rcases hL' a₀ with ⟨L', σ, hσa₀, hdL', rfl, hstep⟩
        rw [Term.perm_eq_self_of_idOn_fv hσa₀] at hstep
        exact ⟨L'.plug a₀,
          Relation.TransGen.single (WeakClosure.of_root (rootGCVal_iff.mpr
            ⟨L', a₀, v.perm σ, x, (Term.isValue_perm σ v).mpr hv, hx, hdL', rfl, rfl⟩)),
          stepWeakExp_iff.mp hstep⟩

/-- Non-erasing weak normal forms are reflected backwards across a single weak
garbage-collection-by-value step. -/
theorem isNormalForm_stepWeakNonGC_of_stepWeakGCVal {m m₁ : Term V}
    (hgc : StepWeakGCVal m m₁) (hnf : Relation.IsNormalForm StepWeakNonGC m₁) :
    Relation.IsNormalForm StepWeakNonGC m := by
  intro m' hm'
  rcases stepWeakNonGC_iff.mp hm' with hm | he
  · rcases (Relation.strictlyStronglyCommutes_iff.mp
      strictlyStronglyCommutes_stepWeakGCVal_stepWeakMult) m m₁ m' hgc hm with ⟨c, hmc, _⟩
    have hex : ∀ {x}, Relation.TransGen StepWeakMult m₁ x → ∃ m₂, StepWeakMult m₁ m₂ :=
      fun h => by induction h with | single hs => exact ⟨_, hs⟩ | tail _ _ ih => exact ih
    rcases hex hmc with ⟨m₂, hstep⟩
    exact hnf m₂ (stepWeakNonGC_iff.mpr (Or.inl hstep))
  · rcases (Relation.strictlyStronglyCommutes_iff.mp
      strictlyStronglyCommutes_stepWeakExp_stepWeakGCVal) m m' m₁ he hgc with ⟨c, _, hec⟩
    exact hnf c (stepWeakNonGC_iff.mpr (Or.inr hec))

/-- Non-erasing weak normal forms are reflected backwards across any finite sequence of weak
garbage-collection-by-value steps. -/
theorem isNormalForm_stepWeakNonGC_of_relPow_stepWeakGCVal {h : ℕ} {m s : Term V}
    (hgc : Relation.RelPow StepWeakGCVal h m s)
    (hnf : Relation.IsNormalForm StepWeakNonGC s) :
    Relation.IsNormalForm StepWeakNonGC m := by
  induction hgc with
  | zero => exact hnf
  | succ hstep _ ih => exact isNormalForm_stepWeakNonGC_of_stepWeakGCVal hstep (ih hnf)

/-- Non-erasing weak normal forms are reflected backwards across the reflexive-transitive
closure of weak garbage collection by value. -/
theorem isNormalForm_stepWeakNonGC_of_reflTransGen_stepWeakGCVal {m s : Term V}
    (hgc : Relation.ReflTransGen StepWeakGCVal m s)
    (hnf : Relation.IsNormalForm StepWeakNonGC s) :
    Relation.IsNormalForm StepWeakNonGC m := by
  rcases Relation.reflTransGen_iff_exists_relPow.mp hgc with ⟨h, hpow⟩
  exact isNormalForm_stepWeakNonGC_of_relPow_stepWeakGCVal hpow hnf

/-! ## Section 4: Confluence of the Weak Silly Calculus -/

/-- Weak multiplicative reduction is confluent. -/
theorem isConfluent_stepWeakMult : Relation.IsConfluent (StepWeakMult (V := V)) :=
  isDiamond_stepWeakMult.isConfluent

/-- Weak garbage collection by value is confluent. -/
theorem isConfluent_stepWeakGCVal : Relation.IsConfluent (StepWeakGCVal (V := V)) :=
  isDiamond_stepWeakGCVal.isConfluent

/-- Weak exponential reduction is confluent (via Newman's lemma from termination and local
confluence). -/
theorem isConfluent_stepWeakExp : Relation.IsConfluent (StepWeakExp (V := V)) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    isTerminating_stepWeakExp isLocallyConfluent_stepWeakExp

/-- Non-erasing weak SSC reduction (`StepWeakMult ∪ StepWeakExp`) is confluent. -/
theorem isConfluent_stepWeakNonGC : Relation.IsConfluent (StepWeakNonGC (V := V)) := by
  have heq : (StepWeakNonGC (V := V)) = fun a b ↦ StepWeakMult a b ∨ StepWeakExp a b := by
    funext a b; exact stepWeakNonGC_def a b
  rw [heq]
  exact Relation.hindley_rosen isConfluent_stepWeakMult isConfluent_stepWeakExp
    strictlyStronglyCommutes_stepWeakExp_stepWeakMult.commutes.symm

/-- Full weak SSC reduction (`StepWeakMult ∪ StepWeakExp ∪ StepWeakGCVal`) is confluent. -/
theorem isConfluent_stepWeakSSC : Relation.IsConfluent (StepWeakSSC (V := V)) := by
  have heq : (StepWeakSSC (V := V)) = fun a b ↦ StepWeakNonGC a b ∨ StepWeakGCVal a b := by
    funext a b; rw [stepWeakSSC_def, stepWeakNonGC_def]; exact propext or_assoc.symm
  rw [heq]
  have hcomm : Relation.Commutes (StepWeakNonGC (V := V)) StepWeakGCVal := by
    have hngc : (StepWeakNonGC (V := V)) = fun a b ↦ StepWeakMult a b ∨ StepWeakExp a b := by
      funext a b; exact stepWeakNonGC_def a b
    rw [hngc]
    exact Relation.commutes_union_left
      strictlyStronglyCommutes_stepWeakGCVal_stepWeakMult.commutes.symm
      strictlyStronglyCommutes_stepWeakExp_stepWeakGCVal.commutes
  exact Relation.hindley_rosen isConfluent_stepWeakNonGC isConfluent_stepWeakGCVal hcomm

end

/-! ## Section 5: Non-Vacuity Witnesses -/

/-- Non-vacuity witness for GC postponement on `V = ℕ`: a weak SSC sequence with one
garbage-collection step before one exponential step, whose postponed form performs one
non-erasing step followed by two garbage-collection steps. -/
theorem exists_weakSSCSeq_gc_postponement_duplication :
    let v₀ : Term ℕ := .lam 0 (.var 0)
    let u : Term ℕ := .esub v₀ 1 v₀
    let t : Term ℕ := .esub (.var 2) 2 u
    let t'' : Term ℕ := .esub v₀ 2 v₀
    ∃ d : WeakSSCSeq t t'',
      d.countLabel (· = .gcv) = 1 ∧
      d.countLabel (fun l => l ≠ .gcv) = 1 ∧
      Relation.RelPow StepWeakNonGC 1 t (.esub u 2 u) ∧
      Relation.RelPow StepWeakGCVal 2 (.esub u 2 u) t'' := by
  intro v₀ u t t''
  have hv₀ : v₀.IsValue := by simp [v₀]
  have h1v₀ : (1 : ℕ) ∉ v₀.fv := by simp [v₀]
  have h2v₀ : (2 : ℕ) ∉ v₀.fv := by simp [v₀]
  have h2u : (2 : ℕ) ∉ u.fv := by simp [u, v₀]
  have hu_gcv : StepWeakGCVal u v₀ :=
    stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
      ⟨.hole, v₀, v₀, 1, hv₀, h1v₀, by simp, by simp [u], by simp⟩))
  have h1 : StepWeakSSCLabeled .gcv t (.esub (.var 2) 2 v₀) :=
    (stepWeakSSCLabeled_gcv _ _).mpr (stepWeakGCVal_iff.mpr
      (WeakClosure.esubR (.var 2) 2 (stepWeakGCVal_iff.mp hu_gcv)))
  have h2 : StepWeakSSCLabeled .exp (.esub (.var 2) 2 v₀) t'' :=
    (stepWeakSSCLabeled_exp _ _).mpr (stepWeakExp_iff.mpr (WeakClosure.of_root (rootExp_iff.mpr
      ⟨.hole, 2, v₀, trivial, by simp, by simp [h2v₀], by simp, by simp [t'']⟩)))
  refine ⟨.cons h1 (.cons h2 (.nil t'')),
    by simp [Relation.LabeledSeq.countLabel_cons, Relation.LabeledSeq.countLabel_nil],
    by simp [Relation.LabeledSeq.countLabel_cons, Relation.LabeledSeq.countLabel_nil], ?_, ?_⟩
  · exact Relation.RelPow.single (stepWeakNonGC_iff.mpr (Or.inr
      (stepWeakExp_iff.mpr (WeakClosure.of_root (rootExp_iff.mpr
        ⟨.hole, 2, u, trivial, by simp, by simp [h2u], by simp [t], by simp⟩)))))
  · exact Relation.RelPow.succ
      (stepWeakGCVal_iff.mpr (WeakClosure.esubL 2 u (stepWeakGCVal_iff.mp hu_gcv)))
      (Relation.RelPow.single
        (stepWeakGCVal_iff.mpr (WeakClosure.esubR v₀ 2 (stepWeakGCVal_iff.mp hu_gcv))))

/-- Non-vacuity witness for strict strong commutation and confluence on `V = ℕ`: a term with
two distinct weak SSC reducts (one multiplicative, one garbage-collection) that join in one
step at a common contractum. -/
theorem exists_stepWeakSSC_confluence_diamond :
    let v₀ : Term ℕ := .lam 0 (.var 0)
    let v₁ : Term ℕ := .lam 1 (.var 1)
    let u : Term ℕ := .esub v₁ 2 v₁
    let t : Term ℕ := .app v₀ u
    let t₁ : Term ℕ := .esub (.var 0) 0 u
    let t₂ : Term ℕ := .app v₀ v₁
    let c : Term ℕ := .esub (.var 0) 0 v₁
    t₁ ≠ t₂ ∧
      StepWeakMult t t₁ ∧ StepWeakGCVal t t₂ ∧
      StepWeakGCVal t₁ c ∧ StepWeakMult t₂ c := by
  intro v₀ v₁ u t t₁ t₂ c
  have hu_gcv : StepWeakGCVal u v₁ :=
    stepWeakGCVal_iff.mpr (WeakClosure.of_root (rootGCVal_iff.mpr
      ⟨.hole, v₁, v₁, 2, by simp [v₁], by simp [v₁], by simp, by simp [u], by simp⟩))
  refine ⟨Term.esub_ne_app _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact stepWeakMult_iff.mpr (WeakClosure.of_root (rootMult_iff.mpr
      ⟨.hole, 0, .var 0, u, by simp, by simp [t, v₀], by simp [t₁]⟩))
  · exact stepWeakGCVal_iff.mpr (WeakClosure.appR v₀ (stepWeakGCVal_iff.mp hu_gcv))
  · exact stepWeakGCVal_iff.mpr (WeakClosure.esubR (.var 0) 0 (stepWeakGCVal_iff.mp hu_gcv))
  · exact stepWeakMult_iff.mpr (WeakClosure.of_root (rootMult_iff.mpr
      ⟨.hole, 0, .var 0, v₁, by simp, by simp [t₂, v₀], by simp [c]⟩))

end LinearSubstitutionCalculus
