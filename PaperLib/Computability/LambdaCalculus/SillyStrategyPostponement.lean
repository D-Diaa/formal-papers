module

public import PaperLib.Computability.LambdaCalculus.SillyStrategy
public import PaperLib.Computability.LambdaCalculus.SillyStrategyDiamond
public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus
public import PaperLib.Computability.LambdaCalculus.WeakSillyConfluence
public import PaperLib.Computability.LambdaCalculus.WeakSillyPostponement

/-!
# Call-by-Silly Strategy: Backward Deformation and Linear GC Postponement

This module establishes the backward context deformation lemmas and linear postponement of garbage
collection by value (`StepCbSGCVal`) for the call-by-silly strategy (`StepCbSMult`, `StepCbSEaa`,
`StepCbSEyn`, `StepCbSNonGC`, and `StepCbS`):

1. **Backward deformation lemmas**: `nameCtx_plug_var_of_stepNameGCVal` and
   `sillyCtx_plug_var_of_stepCbSGCVal`.
2. **Local linear postponement**: `local_postponement_stepCbSGCVal_stepCbSMult`,
   `local_postponement_stepCbSGCVal_stepCbSEaa`, `local_postponement_stepCbSGCVal_stepCbSEyn`, and
   `local_postponement_stepCbSGCVal_stepCbSNonGC`.
3. **Global linear postponement**: `gc_postponement_cbs` (for labeled `CbSSeq` sequences) and
   `gc_postponement_cbs_relPow` (for `Relation.RelPow StepCbS`).
4. **Non-vacuity and linearity witnesses** on `V = ℕ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace LinearSubstitutionCalculus

universe u

section
variable {V : Type u} [DecidableEq V]

/-! ## Section 1: Private Context, Swap, and Closure Helpers -/

private lemma term_swapVar_eq (x y : V) (t : Term V) :
    t.swapVar x y = t.perm (Equiv.swap x y) := by rw [Term.swapVar_def]

private lemma finset_image_swap_eq {S : Finset V} {y y' : V} (hy : y ∉ S) (hy' : y' ∉ S) :
    S.image (Equiv.swap y y') = S := by
  ext z; simp only [Finset.mem_image]; constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [Equiv.swap_apply_of_ne_of_ne (fun e => by subst e; exact hy hw)
      (fun e => by subst e; exact hy' hw)]
  · intro hz; exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne (fun e => by subst e; exact hy hz)
      (fun e => by subst e; exact hy' hz)⟩

private lemma disjoint_image_swap {s t : Finset V} {a b : V}
    (h : Disjoint s t) (ha : a ∉ t) (hb : b ∉ t) : Disjoint (s.image (Equiv.swap a b)) t := by
  rw [Finset.disjoint_left]; intro w hw hwt; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  have h1 : v ≠ a := fun e => by subst e; rw [Equiv.swap_apply_left] at hwt; exact hb hwt
  have h2 : v ≠ b := fun e => by subst e; rw [Equiv.swap_apply_right] at hwt; exact ha hwt
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hwt; exact Finset.disjoint_left.mp h hv hwt

private lemma nameCtx_swapVar_capturedVars {N : NameCtx V} {x z : V} {S : Finset V}
    (hxN : x ∉ N.capturedVars) (hd : Disjoint (insert x N.capturedVars) S) (hzS : z ∉ S) :
    z ∉ (N.swapVar x z).capturedVars ∧ Disjoint (insert z (N.swapVar x z).capturedVars) S :=
  ⟨by rw [NameCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hxN,
    Finset.disjoint_insert_left.mpr ⟨hzS, by
      rw [NameCtx.capturedVars_swapVar]
      exact disjoint_image_swap (Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd)
        (Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)) hzS⟩⟩

private lemma sillyCtx_swapVar_capturedVars {Y : SillyCtx V} {x z : V} {S : Finset V}
    (hxY : x ∉ Y.capturedVars) (hd : Disjoint (insert x Y.capturedVars) S) (hzS : z ∉ S) :
    z ∉ (Y.swapVar x z).capturedVars ∧ Disjoint (insert z (Y.swapVar x z).capturedVars) S :=
  ⟨by rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hxY,
    Finset.disjoint_insert_left.mpr ⟨hzS, by
      rw [SillyCtx.swapVar_apply, SillyCtx.capturedVars_perm]
      exact disjoint_image_swap (Finset.disjoint_of_subset_left (Finset.subset_insert x _) hd)
        (Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)) hzS⟩⟩

private lemma sillyCtx_esubL_ok {Y : SillyCtx V} {y z : V} {w : Term V} {U : Finset V}
    (hzy : z ≠ y) (hzY : z ∉ Y.capturedVars) (hyU : y ∉ U)
    (hdY : Disjoint (insert z Y.capturedVars) U) :
    z ∉ (SillyCtx.mk (.esubL Y.aux y w) Y.name).capturedVars ∧
      Disjoint (insert z (SillyCtx.mk (.esubL Y.aux y w) Y.name).capturedVars) U := by
  have hz := (by simpa [SillyCtx.capturedVars_eq] using hzY :
    z ∉ Y.aux.capturedVars ∧ z ∉ Y.name.capturedVars)
  refine ⟨by simp [SillyCtx.capturedVars_eq, hzy, hz], ?_⟩
  rw [SillyCtx.capturedVars_eq, AuxCtx.capturedVars_esubL, Finset.insert_union]
  exact Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hdY (Finset.mem_insert_self _ _),
    Finset.disjoint_insert_left.mpr ⟨hyU, by
      simpa [SillyCtx.capturedVars_eq] using
        Finset.disjoint_of_subset_left (Finset.subset_insert z _) hdY⟩⟩

private lemma AuxClosure.not_app {R : Term V → Term V → Prop}
    (hR : ∀ t u r', ¬ R (.app t u) r') (t u t' : Term V) : ¬ AuxClosure R (.app t u) t' := by
  rw [auxClosure_iff]; rintro ⟨A, r, r', hr, heq, _⟩; cases A with
  | hole => exact hR t u r' ((by simpa only [AuxCtx.plug_hole] using heq) ▸ hr)
  | ansEsub _ _ _ _ | esubL _ _ _ => simp at heq

end

section
variable {V : Type u} [DecidableEq V] [Infinite V]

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

private lemma nameCtx_fv_plug_subset_plug (N : NameCtx V) (t u : Term V) :
    (N.plug u).fv ⊆ (N.plug t).fv ∪ u.fv := fun _ hv => by
  rw [← NameCtx.plug_toWeakCtx] at hv
  exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset N.toWeakCtx u hv)).elim
    (Finset.mem_union_right _) (fun h => Finset.mem_union_left _
      (by rw [← NameCtx.plug_toWeakCtx]; exact WeakCtx.fv_subset_plug N.toWeakCtx t h))

private lemma sillyCtx_fv_plug_subset_plug (Y : SillyCtx V) (t u : Term V) :
    (Y.plug u).fv ⊆ (Y.plug t).fv ∪ u.fv := fun _ hv => by
  rw [← SillyCtx.plug_toWeakCtx] at hv
  exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset Y.toWeakCtx u hv)).elim
    (Finset.mem_union_right _) (fun h => Finset.mem_union_left _
      (by rw [← SillyCtx.plug_toWeakCtx]; exact WeakCtx.fv_subset_plug Y.toWeakCtx t h))

private lemma rootMult_not_esub (t : Term V) (x : V) (u r' : Term V)
    : ¬ RootMult (.esub t x u) r' :=
  fun h => let ⟨_, _, _, _, _, he, _⟩ := rootMult_iff.mp h; Term.esub_ne_app _ _ _ _ _ he

private lemma rootGCVal_not_var (x : V) (r' : Term V) : ¬ RootGCVal (.var x) r' :=
  fun h => let ⟨_, _, _, _, _, _, _, he, _⟩ := rootGCVal_iff.mp h; Term.var_ne_esub _ _ _ _ he

private lemma rootGCVal_not_lam (x : V) (t r' : Term V) : ¬ RootGCVal (.lam x t) r' :=
  fun h => let ⟨_, _, _, _, _, _, _, he, _⟩ := rootGCVal_iff.mp h; Term.lam_ne_esub _ _ _ _ _ he

private lemma rootGCVal_not_app (t u r' : Term V) : ¬ RootGCVal (.app t u) r' :=
  fun h => let ⟨_, _, _, _, _, _, _, he, _⟩ := rootGCVal_iff.mp h; Term.app_ne_esub _ _ _ _ _ he

private lemma rootExp_not_app {P : WeakCtx V →
    Prop} (t u r' : Term V) : ¬ RootExp P (.app t u) r' :=
  fun h => let ⟨_, _, _, _, _, _, he, _⟩ := rootExp_iff.mp h; Term.app_ne_esub _ _ _ _ _ he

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
  subst haeq; rcases SubCtx.exists_disjoint_plug (S ∪ a.fv) K v₀ with ⟨K', σ', hK'd, hK'eq⟩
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
    simp only [SubCtx.plug_esub] at h ⊢; rcases h.esub_inv with ⟨hL₁, hu⟩; exact .esub y (ih hL₁) hu

private lemma isAnswer_subCtx_plug_inv {L : SubCtx V} {t : Term V} (h : IsAnswer (L.plug t)) :
    IsAnswer t := IsAnswer.nameCtx_plug_inv (by rwa [SubCtx.plug_toNameCtx])

private lemma IsAnswer.not_stepCbSMult {a t' : Term V} (ha : IsAnswer a) : ¬ StepCbSMult a t' :=
  fun h => (isNormalForm_stepCbSNonGC_iff_isAnswer ha.ofv_eq_empty).mpr ha t'
    (stepCbSNonGC_iff.mpr (Or.inl h))

private lemma IsAnswer.not_stepCbSEaa {a t' : Term V} (ha : IsAnswer a) : ¬ StepCbSEaa a t' :=
  fun h => (isNormalForm_stepCbSNonGC_iff_isAnswer ha.ofv_eq_empty).mpr ha t'
    (stepCbSNonGC_iff.mpr (Or.inr (Or.inl h)))

private lemma IsAnswer.not_stepCbSEyn {a t' : Term V} (ha : IsAnswer a) : ¬ StepCbSEyn a t' :=
  fun h => (isNormalForm_stepCbSNonGC_iff_isAnswer ha.ofv_eq_empty).mpr ha t'
    (stepCbSNonGC_iff.mpr (Or.inr (Or.inr h)))

private lemma fv_perm_subset_union {s v : Term V} {S : Finset V} {π : Equiv.Perm V}
    (hS : ∀ z ∈ S, π z = z) (hs : s.fv ⊆ v.fv ∪ S) : (s.perm π).fv ⊆ (v.perm π).fv ∪ S := by
  intro z hz; rw [Term.fv_perm, Finset.mem_image] at hz; rcases hz with ⟨w, hw, rfl⟩
  rcases Finset.mem_union.mp (hs hw) with hwv | hwS
  · exact Finset.mem_union_left _ (by rw [Term.fv_perm]; exact Finset.mem_image_of_mem _ hwv)
  · rw [hS w hwS]; exact Finset.mem_union_right _ hwS

/-! ## Section 2: Backward Context Deformation Lemmas -/

private lemma subCtx_plug_eq_subCtx_plug_val :
    ∀ (K L : SubCtx V) {a v : Term V} {S : Finset V},
      v.IsValue → Disjoint K.capturedVars S → Disjoint L.capturedVars S → K.plug a = L.plug v →
      ∃ (M : SubCtx V) (π : Equiv.Perm V), (∀ z ∈ S, π z = z) ∧ Disjoint M.capturedVars S ∧
        a = M.plug (v.perm π) ∧
        ∀ s : Term V, s.fv ⊆ v.fv ∪ S → K.plug (M.plug (s.perm π)) = L.plug s
  | .hole, L, _, _, _, _, _, hLS, heq =>
      ⟨L, 1, fun _ _ => rfl, hLS, by simpa [Term.perm_one] using heq,
        fun _ _ => by simp [Term.perm_one]⟩
  | .esub _ _ _, .hole, _, v, _, hv, _, _, heq => by
      rcases (Term.isValue_iff v).mp hv with ⟨_, _, rfl⟩; simp at heq
  | .esub K₁ z w₁, .esub L₁ z' w₁', _, v, S, hv, hKS, hLS, heq => by
      simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at *
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, h1⟩ | ⟨hne, hnot, h1⟩⟩
      · rcases subCtx_plug_eq_subCtx_plug_val K₁ L₁ hv hKS.2 hLS.2 h1 with
          ⟨M, π, hπS, hMS, ha, hplug⟩
        exact ⟨M, π, hπS, hMS, ha, fun s hs => by simp only [hplug s hs]⟩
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
        have hstep := hplug (s.swapVar z' z)
          (by rw [term_swapVar_eq, term_swapVar_eq]; exact fv_perm_subset_union hτS hs)
        rw [SubCtx.plug_swapVar] at hstep; rw [Term.perm_mul]; dsimp only [τ]
        rw [← term_swapVar_eq, hstep]
        refine Term.esub_eq_esub_iff.mpr ⟨rfl, Or.inr ⟨hne, fun hmem => ?_, rfl⟩⟩
        rw [SubCtx.fv_plug] at hmem hnot
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hmem hnot
        rcases hmem with ⟨hzs, hznc⟩ | hzL
        · exact (Finset.mem_union.mp (hs hzs)).elim (fun hzv => hnot.1 ⟨hzv, hznc⟩) hKS.1
        · exact hnot.2 hzL

private lemma subCtx_plug_val_of_stepNameGCVal :
    ∀ (n : ℕ) (a : Term V), a.size ≤ n →
      ∀ {L : SubCtx V} {v : Term V} {S : Finset V},
        v.IsValue → Disjoint L.capturedVars S → NameClosure RootGCVal a (L.plug v) →
        ∃ (L₀ : SubCtx V) (π : Equiv.Perm V), (∀ z ∈ S, π z = z) ∧ Disjoint L₀.capturedVars S ∧
          a = L₀.plug (v.perm π) ∧
          ∀ s : Term V, s.fv ⊆ v.fv ∪ S →
            NameClosure RootGCVal (L₀.plug (s.perm π)) (L.plug s) := by
  intro n; induction n with
  | zero => intro a hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro a hsz L v S hv hLS hstep
    cases a using Term.induction with
    | var x => exact absurd hstep.weakClosure (WeakClosure.not_var rootGCVal_not_var x _)
    | lam x b _ => exact absurd hstep.weakClosure (WeakClosure.not_lam rootGCVal_not_lam x b _)
    | app a₁ a₂ _ _ =>
      rcases (Term.isValue_iff v).mp hv with ⟨x, b, rfl⟩
      rcases NameClosure.app_iff.mp hstep with hr | ⟨_, _, heq⟩
      · exact absurd hr (rootGCVal_not_app _ _ _)
      · exact absurd heq (SubCtx.plug_lam_ne_app L x b _ _)
    | esub a₁ y w _ _ =>
      rw [Term.size_esub] at hsz
      rcases (NameClosure.esub_iff (fun π _ _ hr => hr.perm π)
        (fun _ _ hr => hr.fv_subset)).mp hstep with hr | ⟨a₁', ha₁, heq⟩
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
            intro z hz; rw [SubCtx.fv_plug] at hz; rw [ha₁M, SubCtx.fv_plug]
            simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
            rcases hz with ⟨hzs, hznc⟩ | hzM
            · exact (Finset.mem_union.mp (fv_perm_subset_union hπS hs hzs)).elim
                (fun hzv => Or.inl (Or.inl ⟨hzv, hznc⟩)) Or.inr
            · exact Or.inl (Or.inr hzM)
          rw [SubCtx.plug_esub, ← hplug s hs]
          exact NameClosure.of_root (rootGCVal_iff.mpr ⟨K', M.plug (s.perm π), v', y', hv',
            fun hm => (Finset.mem_union.mp (hMs hm)).elim hy'.2 hy'.1,
            Finset.disjoint_of_subset_right hMs (Finset.disjoint_union_right.mpr ⟨hK'a₁, hK'S⟩),
            rfl, rfl⟩)
      · cases L with
        | hole => rcases (Term.isValue_iff v).mp hv with ⟨_, _, rfl⟩; simp at heq
        | esub L₁ z w' =>
          simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at *
          have hww : w' = w := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
            (insert y (insert z (S ∪ v.fv ∪ a₁.fv ∪ a₁'.fv ∪ (L₁.plug v).fv ∪ L₁.fv)))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases hy' with ⟨_, _, ⟨⟨⟨⟨⟨hy'S, hy'v⟩, hy'a₁⟩, hy'a₁'⟩, hy'Lv⟩, hy'L₁⟩⟩
          have hstep' : NameClosure RootGCVal (a₁.swapVar y y')
              ((L₁.swapVar z y').plug (v.swapVar z y')) := by
            rw [SubCtx.plug_swapVar, ← esub_eq_swap_fresh heq.symm hy'a₁' hy'Lv,
              term_swapVar_eq, term_swapVar_eq]
            exact ha₁.perm (fun π _ _ hr => hr.perm π) (Equiv.swap y y')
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
            rw [SubCtx.fv_plug] at hm
            exact (Finset.mem_union.mp hm).elim
              (fun hms => (Finset.mem_union.mp (hs (Finset.mem_sdiff.mp hms).1)).elim hy'v hy'S)
              hy'L₁
          rw [Term.perm_mul, ← term_swapVar_eq, ← (Term.esub_eq_esub_swap (Or.inr hy'Ls)).symm]
          simpa using h1.plug (.esubL .hole y' w')

private lemma subCtx_plug_eq_nameCtx_plug_var (K : SubCtx V) :
    ∀ (N : NameCtx V) {b₁ : Term V} {z : V} {U : Finset V},
      z ∉ N.capturedVars → Disjoint K.capturedVars (U ∪ b₁.fv) →
      Disjoint (insert z N.capturedVars) U → K.plug b₁ = N.plug (.var z) →
      ∃ N₁ : NameCtx V, z ∉ N₁.capturedVars ∧ Disjoint (insert z N₁.capturedVars) U ∧
        b₁ = N₁.plug (.var z) ∧ ∀ u : Term V, u.fv ⊆ U → K.plug (N₁.plug u) = N.plug u := by
  induction K with
  | hole => intro N _ _ _ hzN _ hdN heq; exact ⟨N, hzN, hdN, by simpa using heq, fun _ _ => by simp⟩
  | esub K₁ y₁ w₁ ih =>
    intro N b₁ z U hzN hKd hdN heq
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hKd heq
    have hy₁U : y₁ ∉ U := fun hm => hKd.1 (Finset.mem_union_left _ hm)
    cases N with
    | hole | appL _ _ => simp at heq
    | esubL N₁ y₂ w₂ =>
      simp only [NameCtx.capturedVars_esubL, Finset.mem_insert, not_or,
        Finset.disjoint_insert_left, NameCtx.plug_esubL] at hzN hdN heq
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, h1⟩ | ⟨_, hy₁N, h1⟩⟩
      · rcases ih N₁ hzN.2 hKd.2 (Finset.disjoint_insert_left.mpr ⟨hdN.1, hdN.2.2⟩) h1 with
          ⟨N', hz', hd', hb₁, hplug⟩
        exact ⟨N', hz', hd', hb₁, fun u hu => by simp [hplug u hu]⟩
      · have hzfv : z ∈ (N₁.plug (.var z)).fv := by
          rw [← NameCtx.plug_toWeakCtx]
          exact WeakCtx.fv_sdiff_capturedVars_subset N₁.toWeakCtx (.var z)
            (Finset.mem_sdiff.mpr ⟨by simp, by rw [NameCtx.capturedVars_toWeakCtx]; exact hzN.2⟩)
        have hy₁z : y₁ ≠ z := fun e => hy₁N (e ▸ hzfv)
        have hswap : (N₁.plug (.var z)).swapVar y₂ y₁ = (N₁.swapVar y₂ y₁).plug (.var z) := by
          rw [← NameCtx.plug_swapVar, Term.swapVar_var,
            Equiv.swap_apply_of_ne_of_ne hzN.1 hy₁z.symm]
        have hzsw : z ∉ (N₁.swapVar y₂ y₁).capturedVars := by
          rw [NameCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_of_ne_of_ne hzN.1 hy₁z.symm]
          exact hzN.2
        have hdsw : Disjoint (insert z (N₁.swapVar y₂ y₁).capturedVars) U := by
          rw [Finset.disjoint_insert_left, NameCtx.capturedVars_swapVar]
          exact ⟨hdN.1, disjoint_image_swap hdN.2.2 hdN.2.1 hy₁U⟩
        rcases ih (N₁.swapVar y₂ y₁) hzsw hKd.2 hdsw (h1.trans hswap) with
          ⟨N', hz', hd', hb₁, hplug⟩
        refine ⟨N', hz', hd', hb₁, fun u hu => ?_⟩
        rw [SubCtx.plug_esub, NameCtx.plug_esubL, hplug u hu]
        have hNsw : (N₁.swapVar y₂ y₁).plug u = (N₁.plug u).swapVar y₂ y₁ := by
          conv_lhs =>
            rw [← Term.swapVar_eq_self_of_notMem_fv (fun hm => hdN.2.1 (hu hm))
              (fun hm => hy₁U (hu hm)), NameCtx.plug_swapVar]
        have hy₁u : y₁ ∉ (N₁.plug u).fv := fun hm =>
          (Finset.mem_union.mp (nameCtx_fv_plug_subset_plug N₁ (.var z) u hm)).elim hy₁N
            (fun h => hy₁U (hu h))
        rw [hNsw]; exact (Term.esub_eq_esub_swap (Or.inr hy₁u)).symm

private lemma nameCtx_plug_var_of_stepNameGCVal_aux :
    ∀ (n : ℕ) (b : Term V), b.size ≤ n →
      ∀ {N : NameCtx V} {z : V} {U : Finset V},
        z ∉ N.capturedVars → Disjoint (insert z N.capturedVars) U →
        NameClosure RootGCVal b (N.plug (.var z)) →
        ∃ N₀ : NameCtx V, z ∉ N₀.capturedVars ∧ Disjoint (insert z N₀.capturedVars) U ∧
          b = N₀.plug (.var z) ∧
          ∀ u : Term V, u.fv ⊆ U → NameClosure RootGCVal (N₀.plug u) (N.plug u) := by
  intro n; induction n with
  | zero => intro b hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro b hsz N z U hzN hdN hstep
    cases b using Term.induction with
    | var x => exact absurd hstep.weakClosure (WeakClosure.not_var rootGCVal_not_var x _)
    | lam x t _ => exact absurd hstep.weakClosure (WeakClosure.not_lam rootGCVal_not_lam x t _)
    | app b₁ b₂ _ _ =>
      rw [Term.size_app] at hsz
      rcases NameClosure.app_iff.mp hstep with hr | ⟨b₁', hb₁, heq⟩
      · exact absurd hr (rootGCVal_not_app _ _ _)
      · cases N with
        | hole | esubL _ _ _ => simp at heq
        | appL N₁ r =>
          simp only [NameCtx.plug_appL, NameCtx.capturedVars_appL] at hzN hdN heq
          rcases Term.app_inj.mp heq with ⟨h1, rfl⟩
          rcases ih b₁ (by omega) hzN hdN (h1 ▸ hb₁) with ⟨N₁₀, hz₀, hd₀, hb₁eq, hst⟩
          exact ⟨.appL N₁₀ r, by simpa using hz₀, by simpa using hd₀, by simp [hb₁eq],
            fun u hu => by simpa using (hst u hu).plug (.appL .hole r)⟩
    | esub b₁ y w _ _ =>
      rw [Term.size_esub] at hsz
      rcases (NameClosure.esub_iff (fun π _ _ hr => hr.perm π)
        (fun _ _ hr => hr.fv_subset)).mp hstep with hr | ⟨b₁', hb₁, heq⟩
      · rcases rootGCVal_esub_inv U hr with ⟨K', v', hv', hyb₁, hK'd, hw, hKN⟩
        rcases subCtx_plug_eq_nameCtx_plug_var K' N hzN hK'd hdN hKN.symm with
          ⟨N₁, hzN₁, hdN₁, hb₁eq, hplug⟩
        obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (insert z (U ∪ b₁.fv))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
        refine ⟨.esubL N₁ y' (K'.plug v'), by simp [Ne.symm hy'.1, hzN₁],
          by rw [NameCtx.capturedVars_esubL]
             exact Finset.disjoint_insert_left.mpr
               ⟨Finset.disjoint_left.mp hdN₁ (Finset.mem_insert_self _ _),
                Finset.disjoint_insert_left.mpr ⟨hy'.2.1,
                  Finset.disjoint_of_subset_left (Finset.subset_insert z _) hdN₁⟩⟩,
          ?_, fun u hu => ?_⟩
        · rw [NameCtx.plug_esubL, ← hb₁eq, ← hw]
          conv_rhs => rw [← Term.swapVar_eq_self_of_notMem_fv hyb₁ hy'.2.2]
          exact Term.esub_eq_esub_swap (Or.inr hy'.2.2)
        · have hN₁u : (N₁.plug u).fv ⊆ U ∪ b₁.fv := fun p hp =>
            (Finset.mem_union.mp (nameCtx_fv_plug_subset_plug N₁ (.var z) u hp)).elim
              (fun hp₁ => Finset.mem_union_right _ (hb₁eq ▸ hp₁))
              (fun hpu => Finset.mem_union_left _ (hu hpu))
          rw [NameCtx.plug_esubL, ← hplug u hu]
          exact NameClosure.of_root (rootGCVal_iff.mpr ⟨K', N₁.plug u, v', y', hv',
            fun hm => (Finset.mem_union.mp (hN₁u hm)).elim hy'.2.1 hy'.2.2,
            Finset.disjoint_of_subset_right hN₁u hK'd, rfl, rfl⟩)
      · cases N with
        | hole | appL _ _ => simp at heq
        | esubL N₁ y₂ w₂ =>
          simp only [NameCtx.plug_esubL, NameCtx.capturedVars_esubL, Finset.mem_insert, not_or,
            Finset.disjoint_insert_left] at hzN hdN heq
          have hww : w₂ = w := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
            (insert z (insert y (insert y₂ (U ∪ b₁.fv ∪ b₁'.fv ∪ (N₁.plug (.var z)).fv ∪ N₁.fv))))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases hy' with ⟨hy'z, _, _, ⟨⟨⟨⟨hy'U, hy'b₁⟩, hy'b₁'⟩, hy'Nz⟩, hy'N₁⟩⟩
          have hzsw : z ∉ (N₁.swapVar y₂ y').capturedVars := by
            rw [NameCtx.mem_capturedVars_swapVar_iff,
              Equiv.swap_apply_of_ne_of_ne hzN.1 (Ne.symm hy'z)]; exact hzN.2
          have hdsw : Disjoint (insert z (N₁.swapVar y₂ y').capturedVars) U := by
            rw [Finset.disjoint_insert_left, NameCtx.capturedVars_swapVar]
            exact ⟨hdN.1, disjoint_image_swap hdN.2.2 hdN.2.1 hy'U⟩
          have hstep' : NameClosure RootGCVal (b₁.swapVar y y')
              ((N₁.swapVar y₂ y').plug (.var z)) := by
            have hzvar : (Term.var z).swapVar y₂ y' = .var z := by
              rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hzN.1 (Ne.symm hy'z)]
            rw [← hzvar, NameCtx.plug_swapVar, ← esub_eq_swap_fresh heq.symm hy'b₁' hy'Nz,
              term_swapVar_eq, term_swapVar_eq]
            exact hb₁.perm (fun π _ _ hr => hr.perm π) (Equiv.swap y y')
          rcases ih (b₁.swapVar y y') (by rw [Term.size_swapVar]; omega) hzsw hdsw hstep' with
            ⟨N₁₀, hz₀, hd₀, hb₁eq, hst⟩
          refine ⟨.esubL N₁₀ y' w₂, by simp [Ne.symm hy'z, hz₀],
            by rw [NameCtx.capturedVars_esubL]
               exact Finset.disjoint_insert_left.mpr ⟨hdN.1, Finset.disjoint_insert_left.mpr
                 ⟨hy'U, Finset.disjoint_of_subset_left (Finset.subset_insert z _) hd₀⟩⟩,
            by rw [NameCtx.plug_esubL, ← hb₁eq]; exact Term.esub_eq_esub_swap (Or.inr hy'b₁),
            fun u hu => ?_⟩
          have hN₁u : (N₁.swapVar y₂ y').plug u = (N₁.plug u).swapVar y₂ y' := by
            conv_lhs =>
              rw [← Term.swapVar_eq_self_of_notMem_fv (fun hm => hdN.2.1 (hu hm))
                (fun hm => hy'U (hu hm)), NameCtx.plug_swapVar]
          have hy'Nu : y' ∉ (N₁.plug u).fv := fun hm => by
            rw [← NameCtx.plug_toWeakCtx] at hm
            exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset N₁.toWeakCtx u hm)).elim
              (fun h => hy'U (hu h)) (by rw [NameCtx.fv_toWeakCtx]; exact hy'N₁)
          rw [NameCtx.plug_esubL, NameCtx.plug_esubL,
            Term.esub_eq_esub_swap (x := y₂) (y := y') (Or.inr hy'Nu), ← hN₁u]
          simpa using (hst u hu).plug (.esubL .hole y' w₂)

/-- Backward deformation for call-by-name contexts under call-by-name garbage collection by
value. -/
theorem nameCtx_plug_var_of_stepNameGCVal {N : NameCtx V} {z : V} {U : Finset V} {b : Term V}
    (hzN : z ∉ N.capturedVars) (hdN : Disjoint (insert z N.capturedVars) U)
    (h : NameClosure RootGCVal b (N.plug (.var z))) :
    ∃ N₀ : NameCtx V, z ∉ N₀.capturedVars ∧ Disjoint (insert z N₀.capturedVars) U ∧
      b = N₀.plug (.var z) ∧
      ∀ u : Term V, u.fv ⊆ U → NameClosure RootGCVal (N₀.plug u) (N.plug u) :=
  nameCtx_plug_var_of_stepNameGCVal_aux b.size b le_rfl hzN hdN h

private lemma subCtx_plug_eq_sillyCtx_plug_var (K : SubCtx V) :
    ∀ (Y : SillyCtx V) {b₁ : Term V} {z : V} {U : Finset V},
      z ∉ Y.capturedVars → Disjoint K.capturedVars (U ∪ b₁.fv) →
      Disjoint (insert z Y.capturedVars) U → K.plug b₁ = Y.plug (.var z) →
      (∃ Y₁ : SillyCtx V, z ∉ Y₁.capturedVars ∧ Disjoint (insert z Y₁.capturedVars) U ∧
        b₁ = Y₁.plug (.var z) ∧ ∀ u : Term V, u.fv ⊆ U → K.plug (Y₁.plug u) = Y.plug u) ∨
      (IsAnswer b₁ ∧ ∀ v : Term V, v.IsValue →
        ∃ Yv : SillyCtx V, z ∉ Yv.capturedVars ∧ Disjoint (insert z Yv.capturedVars) U ∧
          K.plug v = Yv.plug (.var z) ∧
          ∀ u : Term V, u.fv ⊆ U →
            ∃ K' : SubCtx V, K'.capturedVars = K.capturedVars ∧
              Yv.plug u = K'.plug v ∧ K'.plug b₁ = Y.plug u) := by
  induction K with
  | hole =>
    intro Y _ _ _ hzY _ hdY heq; exact Or.inl ⟨Y, hzY, hdY, by simpa using heq, fun _ _ => by simp⟩
  | esub K₁ y₁ w₁ ih =>
    intro Y b₁ z U hzY hKd hdY heq
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hKd heq
    have hy₁U : y₁ ∉ U := fun hm => hKd.1 (Finset.mem_union_left _ hm)
    rw [← Y.top_plug] at heq; rw [← Y.top_capturedVars] at hzY hdY
    cases hT : Y.top with
    | hole | appL _ _ => simp [hT] at heq
    | ansEsub a ha y₂ Y₁ =>
      simp only [hT, SillyTop.plug_ansEsub, SillyTop.capturedVars_ansEsub] at heq hzY hdY
      have hw₁ : w₁ = Y₁.plug (.var z) := (Term.esub_eq_esub_iff.mp heq).1
      have hK₁a : IsAnswer (K₁.plug b₁) := by
        rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact h.symm ▸ ha
        · exact h.symm ▸ ha.swapVar y₂ y₁
      refine Or.inr ⟨isAnswer_subCtx_plug_inv hK₁a, fun v hv => ?_⟩
      refine ⟨⟨.ansEsub (K₁.plug v) (isAnswer_subCtx_plug (.val hv) hK₁a) y₁ Y₁.aux, Y₁.name⟩,
        by simpa [SillyCtx.capturedVars_eq] using hzY,
          by simpa [SillyCtx.capturedVars_eq] using hdY,
        by simp [SubCtx.plug_esub, SillyCtx.plug_mk, ← SillyCtx.plug_def, hw₁], fun u _ =>
        ⟨.esub K₁ y₁ (Y₁.plug u), by simp,
          by simp [SubCtx.plug_esub, SillyCtx.plug_mk, ← SillyCtx.plug_def], by
          rw [SubCtx.plug_esub, ← Y.top_plug, hT, SillyTop.plug_ansEsub]
          exact esub_eq_esub_replace_rhs heq⟩⟩
    | esubL Y₁ y₂ w₂ =>
      simp only [hT, SillyTop.plug_esubL, SillyTop.capturedVars_esubL, Finset.mem_insert, not_or,
        Finset.disjoint_insert_left] at heq hzY hdY
      suffices ∃ Y₁' : SillyCtx V, z ≠ y₁ ∧ z ∉ Y₁'.capturedVars ∧
          Disjoint (insert z Y₁'.capturedVars) U ∧ K₁.plug b₁ = Y₁'.plug (.var z) ∧
          ∀ u : Term V, u.fv ⊆ U → Term.esub (Y₁'.plug u) y₁ w₁ = Y.plug u by
        rcases this with ⟨Y₁', hzy₁, hz₁', hd₁', h1', hplug_top⟩
        rcases ih Y₁' hz₁' hKd.2 hd₁' h1' with ⟨Y', hz', hd', hb₁, hplug⟩ | ⟨hb₁, hvfn⟩
        · exact Or.inl ⟨Y', hz', hd', hb₁, fun u hu => by
            rw [SubCtx.plug_esub, hplug u hu]; exact hplug_top u hu⟩
        · refine Or.inr ⟨hb₁, fun v hv => ?_⟩
          rcases hvfn v hv with ⟨Yv, hz', hd', hKv, hufn⟩
          rcases sillyCtx_esubL_ok hzy₁ hz' hy₁U hd' (w := w₁) with ⟨hzv, hdv⟩
          refine ⟨⟨.esubL Yv.aux y₁ w₁, Yv.name⟩, hzv, hdv,
            by simp [SubCtx.plug_esub, SillyCtx.plug_mk, ← SillyCtx.plug_def, hKv], fun u hu => ?_⟩
          rcases hufn u hu with ⟨K₁', hcap, hYvu, hK₁'b⟩
          exact ⟨.esub K₁' y₁ w₁, by simp [hcap],
            by simp [SubCtx.plug_esub, SillyCtx.plug_mk, ← SillyCtx.plug_def, hYvu],
            by rw [SubCtx.plug_esub, hK₁'b]; exact hplug_top u hu⟩
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, h1⟩ | ⟨_, hy₁Y, h1⟩⟩
      · exact ⟨Y₁, hzY.1, hzY.2, Finset.disjoint_insert_left.mpr ⟨hdY.1, hdY.2.2⟩, h1,
          fun u _ => by rw [← Y.top_plug, hT, SillyTop.plug_esubL]⟩
      · have hzfv : z ∈ (Y₁.plug (.var z)).fv := by
          rw [← SillyCtx.plug_toWeakCtx]
          exact WeakCtx.fv_sdiff_capturedVars_subset Y₁.toWeakCtx (.var z)
            (Finset.mem_sdiff.mpr ⟨by simp, by rw [← SillyCtx.capturedVars_def]; exact hzY.2⟩)
        have hy₁z : y₁ ≠ z := fun e => hy₁Y (e ▸ hzfv)
        have hswap : (Y₁.plug (.var z)).swapVar y₂ y₁ = (Y₁.swapVar y₂ y₁).plug (.var z) := by
          rw [← SillyCtx.plug_swapVar, Term.swapVar_var,
            Equiv.swap_apply_of_ne_of_ne hzY.1 hy₁z.symm]
        have hzsw : z ∉ (Y₁.swapVar y₂ y₁).capturedVars := by
          rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_of_ne_of_ne hzY.1 hy₁z.symm]
          exact hzY.2
        have hdsw : Disjoint (insert z (Y₁.swapVar y₂ y₁).capturedVars) U := by
          rw [Finset.disjoint_insert_left, SillyCtx.swapVar_apply, SillyCtx.capturedVars_perm]
          exact ⟨hdY.1, disjoint_image_swap hdY.2.2 hdY.2.1 hy₁U⟩
        refine ⟨Y₁.swapVar y₂ y₁, hy₁z.symm, hzsw, hdsw, h1.trans hswap, fun u hu => ?_⟩
        have hYsw : (Y₁.swapVar y₂ y₁).plug u = (Y₁.plug u).swapVar y₂ y₁ := by
          conv_lhs =>
            rw [← Term.swapVar_eq_self_of_notMem_fv (fun hm => hdY.2.1 (hu hm))
              (fun hm => hy₁U (hu hm)), SillyCtx.plug_swapVar]
        have hy₁u : y₁ ∉ (Y₁.plug u).fv := fun hm =>
          (Finset.mem_union.mp (sillyCtx_fv_plug_subset_plug Y₁ (.var z) u hm)).elim hy₁Y
            (fun h => hy₁U (hu h))
        rw [hYsw, ← Y.top_plug, hT, SillyTop.plug_esubL]
        exact (Term.esub_eq_esub_swap (Or.inr hy₁u)).symm

private lemma sillyCtx_plug_var_of_stepCbSGCVal_aux :
    ∀ (n : ℕ) (b : Term V), b.size ≤ n →
      ∀ {Y : SillyCtx V} {z : V} {U : Finset V},
        z ∉ Y.capturedVars → Disjoint (insert z Y.capturedVars) U →
        StepCbSGCVal b (Y.plug (.var z)) →
        ∃ Y₀ : SillyCtx V, z ∉ Y₀.capturedVars ∧ Disjoint (insert z Y₀.capturedVars) U ∧
          b = Y₀.plug (.var z) ∧
          ∀ u : Term V, u.fv ⊆ U → StepCbSGCVal (Y₀.plug u) (Y.plug u) := by
  intro n; induction n with
  | zero => intro b hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro b hsz Y z U hzY hdY hstep
    cases b using Term.induction with
    | var x =>
      exact absurd (stepCbSGCVal_iff.mp hstep).weakClosure
        (WeakClosure.not_var rootGCVal_not_var x _)
    | lam x t _ =>
      exact absurd (stepCbSGCVal_iff.mp hstep).weakClosure
        (WeakClosure.not_lam rootGCVal_not_lam x t _)
    | app b₁ b₂ _ _ =>
      rcases SillyClosure.app_iff.mp (stepCbSGCVal_iff.mp hstep) with hr | ⟨b₁', hb₁, heq⟩
      · exact absurd hr (rootGCVal_not_app _ _ _)
      · rw [← Y.top_plug] at heq; rw [← Y.top_capturedVars] at hzY hdY
        cases hT : Y.top with
        | hole | esubL _ _ _ | ansEsub _ _ _ _ => simp [hT] at heq
        | appL N₁ r =>
          simp only [hT, SillyTop.plug_appL, SillyTop.capturedVars_appL] at hzY hdY heq
          rcases Term.app_inj.mp heq with ⟨h1, rfl⟩
          rcases nameCtx_plug_var_of_stepNameGCVal hzY hdY (h1 ▸ hb₁) with
            ⟨N₁₀, hz₀, hd₀, hb₁eq, hst⟩
          exact ⟨SillyCtx.ofName (.appL N₁₀ r), by simpa using hz₀, by simpa using hd₀,
            by simp [hb₁eq], fun u hu => by
              rw [SillyCtx.plug_ofName, NameCtx.plug_appL, ← Y.top_plug, hT, SillyTop.plug_appL]
              exact stepCbSGCVal_iff.mpr (SillyClosure.of_nameClosure
                (by simpa using (hst u hu).plug (.appL .hole r)))⟩
    | esub b₁ y w _ _ =>
      rw [Term.size_esub] at hsz
      rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
        (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp hstep) with
        hr | ⟨b₁', hb₁, heq⟩ | ⟨hb₁, w₁, hw₁, heq⟩
      · rcases rootGCVal_esub_inv U hr with ⟨K', v', hv', hyb₁, hK'd, hw, hKY⟩
        rcases subCtx_plug_eq_sillyCtx_plug_var K' Y hzY hK'd hdY hKY.symm with
          ⟨Y₁, hzY₁, hdY₁, hb₁eq, hplug⟩ | ⟨hb₁, hvfn⟩
        · obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (insert z (U ∪ b₁.fv))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases sillyCtx_esubL_ok (Ne.symm hy'.1) hzY₁ hy'.2.1 hdY₁ (w := K'.plug v') with
            ⟨hz0, hd0⟩
          refine ⟨⟨.esubL Y₁.aux y' (K'.plug v'), Y₁.name⟩, hz0, hd0, ?_, fun u hu => ?_⟩
          · rw [SillyCtx.plug_mk, AuxCtx.plug_esubL, ← SillyCtx.plug_def, ← hb₁eq, ← hw]
            conv_rhs => rw [← Term.swapVar_eq_self_of_notMem_fv hyb₁ hy'.2.2]
            exact Term.esub_eq_esub_swap (Or.inr hy'.2.2)
          · have hY₁u : (Y₁.plug u).fv ⊆ U ∪ b₁.fv := fun p hp =>
              (Finset.mem_union.mp (sillyCtx_fv_plug_subset_plug Y₁ (.var z) u hp)).elim
                (fun hp₁ => Finset.mem_union_right _ (hb₁eq ▸ hp₁))
                (fun hpu => Finset.mem_union_left _ (hu hpu))
            rw [SillyCtx.plug_mk, AuxCtx.plug_esubL, ← SillyCtx.plug_def, ← hplug u hu]
            exact StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨K', Y₁.plug u, v', y', hv',
              fun hm => (Finset.mem_union.mp (hY₁u hm)).elim hy'.2.1 hy'.2.2,
              Finset.disjoint_of_subset_right hY₁u hK'd, rfl, rfl⟩)
        · rcases hvfn v' hv' with ⟨Yv, hzYv, hdYv, hKv, hufn⟩
          refine ⟨⟨.ansEsub b₁ hb₁ y Yv.aux, Yv.name⟩,
            by simpa [SillyCtx.capturedVars_eq] using hzYv,
            by simpa [SillyCtx.capturedVars_eq] using hdYv,
            by simp [SillyCtx.plug_mk, ← SillyCtx.plug_def, hw, hKv], fun u hu => ?_⟩
          rcases hufn u hu with ⟨K'', hcap, hYvu, hK''b⟩
          rw [SillyCtx.plug_mk, AuxCtx.plug_ansEsub, ← SillyCtx.plug_def, hYvu, ← hK''b]
          exact StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨K'', b₁, v', y, hv', hyb₁,
            hcap.symm ▸ Finset.disjoint_of_subset_right Finset.subset_union_right hK'd, rfl, rfl⟩)
      · rw [← Y.top_plug] at heq; rw [← Y.top_capturedVars] at hzY hdY
        cases hT : Y.top with
        | hole | appL _ _ => simp [hT] at heq
        | ansEsub a ha y₂ Y₁ =>
          simp only [hT, SillyTop.plug_ansEsub, SillyTop.capturedVars_ansEsub] at heq hzY hdY
          have hw : w = Y₁.plug (.var z) := (Term.esub_eq_esub_iff.mp heq).1.symm
          have hb₁'a : IsAnswer b₁' := by
            rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, h⟩ | ⟨_, _, h⟩
            · exact h ▸ ha
            · have h' := congrArg (Term.swapVar y y₂) h; rw [Term.swapVar_swapVar] at h'
              exact h' ▸ ha.swapVar y y₂
          refine ⟨⟨.ansEsub b₁ (hb₁'a.stepCbSGCVal_inv (stepCbSGCVal_iff.mpr hb₁)) y Y₁.aux,
            Y₁.name⟩, by simpa [SillyCtx.capturedVars_eq] using hzY,
            by simpa [SillyCtx.capturedVars_eq] using hdY,
            by simp [SillyCtx.plug_mk, ← SillyCtx.plug_def, hw], fun u _ => by
              rw [SillyCtx.plug_mk, AuxCtx.plug_ansEsub, ← SillyCtx.plug_def, ← Y.top_plug, hT,
                SillyTop.plug_ansEsub, esub_eq_esub_replace_rhs heq]
              simpa using (stepCbSGCVal_iff.mpr hb₁).aux_plug (.esubL .hole y (Y₁.plug u))⟩
        | esubL Y₁ y₂ w₂ =>
          simp only [hT, SillyTop.plug_esubL, SillyTop.capturedVars_esubL, Finset.mem_insert,
            not_or,
            Finset.disjoint_insert_left] at heq hzY hdY
          have hww : w₂ = w := (Term.esub_eq_esub_iff.mp heq).1; subst hww
          obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
            (insert z (insert y (insert y₂
              (U ∪ b₁.fv ∪ b₁'.fv ∪ (Y₁.plug (.var z)).fv ∪ Y₁.toWeakCtx.fv))))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
          rcases hy' with ⟨hy'z, _, _, ⟨⟨⟨⟨hy'U, hy'b₁⟩, hy'b₁'⟩, hy'Yz⟩, hy'Y₁⟩⟩
          have hzsw : z ∉ (Y₁.swapVar y₂ y').capturedVars := by
            rw [SillyCtx.mem_capturedVars_swapVar_iff,
              Equiv.swap_apply_of_ne_of_ne hzY.1 (Ne.symm hy'z)]; exact hzY.2
          have hdsw : Disjoint (insert z (Y₁.swapVar y₂ y').capturedVars) U := by
            rw [Finset.disjoint_insert_left, SillyCtx.swapVar_apply, SillyCtx.capturedVars_perm]
            exact ⟨hdY.1, disjoint_image_swap hdY.2.2 hdY.2.1 hy'U⟩
          have hstep' : StepCbSGCVal (b₁.swapVar y y') ((Y₁.swapVar y₂ y').plug (.var z)) := by
            have hzvar : (Term.var z).swapVar y₂ y' = .var z := by
              rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hzY.1 (Ne.symm hy'z)]
            rw [← hzvar, SillyCtx.plug_swapVar, ← esub_eq_swap_fresh heq.symm hy'b₁' hy'Yz,
              term_swapVar_eq, term_swapVar_eq]
            exact (stepCbSGCVal_iff.mpr hb₁).perm (Equiv.swap y y')
          rcases ih (b₁.swapVar y y') (by rw [Term.size_swapVar]; omega) hzsw hdsw hstep' with
            ⟨Y₁₀, hz₀, hd₀, hb₁eq, hst⟩
          rcases sillyCtx_esubL_ok (Ne.symm hy'z) hz₀ hy'U hd₀ (w := w₂) with ⟨hz0, hd0⟩
          refine ⟨⟨.esubL Y₁₀.aux y' w₂, Y₁₀.name⟩, hz0, hd0,
            by rw [SillyCtx.plug_mk, AuxCtx.plug_esubL, ← SillyCtx.plug_def, ← hb₁eq]
               exact Term.esub_eq_esub_swap (Or.inr hy'b₁), fun u hu => ?_⟩
          have hY₁u : (Y₁.swapVar y₂ y').plug u = (Y₁.plug u).swapVar y₂ y' := by
            conv_lhs =>
              rw [← Term.swapVar_eq_self_of_notMem_fv (fun hm => hdY.2.1 (hu hm))
                (fun hm => hy'U (hu hm)), SillyCtx.plug_swapVar]
          have hy'Yu : y' ∉ (Y₁.plug u).fv := fun hm => by
            rw [← SillyCtx.plug_toWeakCtx] at hm
            exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset Y₁.toWeakCtx u hm)).elim
              (fun h => hy'U (hu h)) hy'Y₁
          rw [SillyCtx.plug_mk, AuxCtx.plug_esubL, ← SillyCtx.plug_def, ← Y.top_plug, hT,
            SillyTop.plug_esubL, Term.esub_eq_esub_swap (x := y₂) (y := y') (Or.inr hy'Yu), ← hY₁u]
          simpa using (hst u hu).aux_plug (.esubL .hole y' w₂)
      · rw [← Y.top_plug] at heq; rw [← Y.top_capturedVars] at hzY hdY
        cases hT : Y.top with
        | hole | appL _ _ => simp [hT] at heq
        | esubL Y₁ y₂ w₂ =>
          simp only [hT, SillyTop.plug_esubL, SillyTop.capturedVars_esubL, Finset.mem_insert,
            not_or] at heq hzY
          rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, h⟩ | ⟨_, _, h⟩
          · exact absurd (h.symm ▸ hb₁) (SillyCtx.plug_var_not_isAnswer hzY.2)
          · exact absurd (h.symm ▸ hb₁.swapVar y y₂) (SillyCtx.plug_var_not_isAnswer hzY.2)
        | ansEsub a ha y₂ Y₁ =>
          simp only [hT, SillyTop.plug_ansEsub, SillyTop.capturedVars_ansEsub] at heq hzY hdY
          have hw₁eq : w₁ = Y₁.plug (.var z) := (Term.esub_eq_esub_iff.mp heq).1.symm
          rcases ih w (by omega) hzY hdY (hw₁eq ▸ stepCbSGCVal_iff.mpr hw₁) with
            ⟨Y₁₀, hz₀, hd₀, hweq, hst⟩
          refine ⟨⟨.ansEsub b₁ hb₁ y Y₁₀.aux, Y₁₀.name⟩,
            by simpa [SillyCtx.capturedVars_eq] using hz₀,
            by simpa [SillyCtx.capturedVars_eq] using hd₀,
            by simp [SillyCtx.plug_mk, ← SillyCtx.plug_def, hweq], fun u hu => by
              rw [SillyCtx.plug_mk, AuxCtx.plug_ansEsub, ← SillyCtx.plug_def, ← Y.top_plug, hT,
                SillyTop.plug_ansEsub, esub_eq_esub_replace_rhs heq]
              simpa using (hst u hu).aux_plug (.ansEsub b₁ hb₁ y .hole)⟩

/-- Backward deformation for silly contexts under call-by-silly garbage collection by value. -/
theorem sillyCtx_plug_var_of_stepCbSGCVal {Y : SillyCtx V} {z : V} {U : Finset V} {b : Term V}
    (hzY : z ∉ Y.capturedVars) (hdY : Disjoint (insert z Y.capturedVars) U)
    (h : StepCbSGCVal b (Y.plug (.var z))) :
    ∃ Y₀ : SillyCtx V, z ∉ Y₀.capturedVars ∧ Disjoint (insert z Y₀.capturedVars) U ∧
      b = Y₀.plug (.var z) ∧
      ∀ u : Term V, u.fv ⊆ U → StepCbSGCVal (Y₀.plug u) (Y.plug u) :=
  sillyCtx_plug_var_of_stepCbSGCVal_aux b.size b le_rfl hzY hdY h

private lemma stepNameGCVal_of_stepCbSGCVal_nameCtx_plug_var :
    ∀ (n : ℕ) (b : Term V), b.size ≤ n →
      ∀ {N : NameCtx V} {z : V}, z ∉ N.capturedVars →
        StepCbSGCVal b (N.plug (.var z)) → NameClosure RootGCVal b (N.plug (.var z)) := by
  intro n; induction n with
  | zero => intro b hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro b hsz N z hzN hstep
    cases b using Term.induction with
    | var x =>
      exact absurd (stepCbSGCVal_iff.mp hstep).weakClosure
        (WeakClosure.not_var rootGCVal_not_var x _)
    | lam x t _ =>
      exact absurd (stepCbSGCVal_iff.mp hstep).weakClosure
        (WeakClosure.not_lam rootGCVal_not_lam x t _)
    | app b₁ b₂ _ _ =>
      rcases SillyClosure.app_iff.mp (stepCbSGCVal_iff.mp hstep) with hr | ⟨b₁', hb₁, heq⟩
      · exact absurd hr (rootGCVal_not_app _ _ _)
      · rw [heq]; simpa using hb₁.plug (.appL .hole b₂)
    | esub b₁ y w _ _ =>
      rw [Term.size_esub] at hsz
      rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
        (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp hstep) with
        hr | ⟨b₁', hb₁, heq⟩ | ⟨hb₁, _, _, heq⟩
      · exact NameClosure.of_root hr
      · cases N with
        | hole | appL _ _ => simp at heq
        | esubL N₁ y₂ w₂ =>
          simp only [NameCtx.plug_esubL, NameCtx.capturedVars_esubL, Finset.mem_insert,
            not_or] at heq hzN
          rw [NameCtx.plug_esubL, heq]
          rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, h1⟩ | ⟨_, hy₂b, h1⟩⟩
          · have hb₁n := ih b₁ (by omega) hzN.2 (h1 ▸ stepCbSGCVal_iff.mpr hb₁)
            rw [h1] at hb₁n; simpa using hb₁n.plug (.esubL .hole y₂ w₂)
          · have h1' : (N₁.plug (.var z)).swapVar y y₂ = b₁' := by rw [h1, Term.swapVar_swapVar]
            have hzfv : z ∈ (N₁.plug (.var z)).fv := by
              rw [← NameCtx.plug_toWeakCtx]
              exact WeakCtx.fv_sdiff_capturedVars_subset N₁.toWeakCtx (.var z)
                (Finset.mem_sdiff.mpr ⟨by simp,
                  by rw [NameCtx.capturedVars_toWeakCtx]; exact hzN.2⟩)
            have hyz : y ≠ z := fun e => by
              subst e; apply hy₂b; rw [← h1', term_swapVar_eq, Term.fv_perm]
              exact Finset.mem_image.mpr ⟨y, hzfv, Equiv.swap_apply_left y y₂⟩
            have hswap : (N₁.plug (.var z)).swapVar y y₂ = (N₁.swapVar y y₂).plug (.var z) := by
              rw [← NameCtx.plug_swapVar, Term.swapVar_var,
                Equiv.swap_apply_of_ne_of_ne hyz.symm hzN.1]
            have hzsw : z ∉ (N₁.swapVar y y₂).capturedVars := by
              rw [NameCtx.mem_capturedVars_swapVar_iff,
                Equiv.swap_apply_of_ne_of_ne hyz.symm hzN.1]; exact hzN.2
            have hb₁n := ih b₁ (by omega) hzsw ((h1'.symm.trans hswap) ▸ stepCbSGCVal_iff.mpr hb₁)
            rw [← hswap, h1'] at hb₁n; simpa using hb₁n.plug (.esubL .hole y w₂)
      · cases N with
        | hole | appL _ _ => simp at heq
        | esubL N₁ y₂ w₂ =>
          simp only [NameCtx.plug_esubL, NameCtx.capturedVars_esubL, Finset.mem_insert,
            not_or] at heq hzN
          have hna : ¬ IsAnswer (N₁.plug (.var z)) := by
            simpa using SillyCtx.plug_var_not_isAnswer (Y := SillyCtx.ofName N₁)
              (by simpa using hzN.2)
          rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, h⟩ | ⟨_, _, h⟩
          · exact absurd (h.symm ▸ hb₁) hna
          · exact absurd (h.symm ▸ hb₁.swapVar y y₂) hna

/-! ## Section 3: Substitution-Context Inversion Lemmas -/

private lemma not_rootExp_name_subCtx {L : SubCtx V} {t₀ w c : Term V} {y : V}
    (hd : Disjoint L.capturedVars t₀.fv) (hy : y ∉ t₀.fv) :
    ¬ RootExp IsNameWeakCtx (.esub (L.plug t₀) y w) c := by
  intro hr; rcases rootExp_iff.mp hr with ⟨W, y₀, w₀, hW, hy₀, _, heq, _⟩
  rcases isNameWeakCtx_iff.mp hW with ⟨N, rfl⟩
  simp only [NameCtx.plug_toWeakCtx, NameCtx.capturedVars_toWeakCtx] at heq hy₀
  have hcontr : ∀ (N' : NameCtx V), y ∉ N'.capturedVars → L.plug t₀ ≠ N'.plug (.var y) := by
    intro N' hyN' hEq
    rcases subCtx_plug_eq_nameCtx_plug_var L N' (U := ∅) hyN' (by simpa using hd) (by simp) hEq with
      ⟨N₁, hyN₁, _, ht₀, _⟩
    have hm : y ∈ (N₁.plug (.var y)).fv := by
      rw [← NameCtx.plug_toWeakCtx]
      exact WeakCtx.fv_sdiff_capturedVars_subset N₁.toWeakCtx (.var y)
        (Finset.mem_sdiff.mpr ⟨by simp, by rw [NameCtx.capturedVars_toWeakCtx]; exact hyN₁⟩)
    exact hy (ht₀ ▸ hm)
  rcases Term.esub_eq_esub_iff.mp heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
  · exact hcontr N hy₀ h1
  · have hswap : (N.plug (.var y₀)).swapVar y₀ y = (N.swapVar y₀ y).plug (.var y) := by
      rw [← NameCtx.plug_swapVar, Term.swapVar_var, Equiv.swap_apply_left]
    have hysw : y ∉ (N.swapVar y₀ y).capturedVars := by
      rw [NameCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hy₀
    exact hcontr (N.swapVar y₀ y) hysw (h1.trans hswap)

private lemma subCtx_plug_nameClosure_inv {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (L : SubCtx V) {t₀ c : Term V}
    (hno : ∀ (L₁ : SubCtx V) (y : V) (w c' : Term V),
      Disjoint L₁.capturedVars t₀.fv → y ∉ t₀.fv → ¬ R (.esub (L₁.plug t₀) y w) c')
    (hd : Disjoint L.capturedVars t₀.fv) (h : NameClosure R (L.plug t₀) c) :
    ∃ t₁, NameClosure R t₀ t₁ ∧ c = L.plug t₁ := by
  induction L generalizing c with
  | hole => exact ⟨c, by simpa using h, by simp⟩
  | esub L₁ y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hd h
    rcases (NameClosure.esub_iff hperm hfv).mp h with hr | ⟨a₁, ha₁, rfl⟩
    · exact absurd hr (hno L₁ y w c hd.2 hd.1)
    · rcases ih hd.2 ha₁ with ⟨t₁, ht₁, rfl⟩; exact ⟨t₁, ht₁, by rw [SubCtx.plug_esub]⟩

private lemma subCtx_plug_sillyClosure_inv {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (L : SubCtx V) {t₀ c : Term V}
    (hno : ∀ (L₁ : SubCtx V) (y : V) (w c' : Term V),
      Disjoint L₁.capturedVars t₀.fv → y ∉ t₀.fv → ¬ R (.esub (L₁.plug t₀) y w) c')
    (hd : Disjoint L.capturedVars t₀.fv) (h : SillyClosure R (L.plug t₀) c) :
    (∃ t₁, SillyClosure R t₀ t₁ ∧ c = L.plug t₁) ∨
    (IsAnswer t₀ ∧ ∃ L' : SubCtx V, L'.capturedVars = L.capturedVars ∧ c = L'.plug t₀ ∧
      ∀ v : Term V, v.IsValue → SillyClosure R (L.plug v) (L'.plug v)) := by
  induction L generalizing c with
  | hole => exact Or.inl ⟨c, by simpa using h, by simp⟩
  | esub L₁ y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hd h
    rcases (SillyClosure.esub_iff hperm hfv).mp h with hr | ⟨a₁, ha₁, rfl⟩ | ⟨haL₁, w₁, hw₁, rfl⟩
    · exact absurd hr (hno L₁ y w c hd.2 hd.1)
    · rcases ih hd.2 ha₁ with ⟨t₁, ht₁, rfl⟩ | ⟨ht₀, L₁', hcap, rfl, hst⟩
      · exact Or.inl ⟨t₁, ht₁, by rw [SubCtx.plug_esub]⟩
      · exact Or.inr ⟨ht₀, .esub L₁' y w, by simp [hcap], by rw [SubCtx.plug_esub],
          fun v hv => by simpa using (hst v hv).aux_plug (.esubL .hole y w)⟩
    · refine Or.inr ⟨isAnswer_subCtx_plug_inv haL₁, .esub L₁ y w₁, by simp,
        by rw [SubCtx.plug_esub], fun v hv => by
          simpa using hw₁.aux_plug (.ansEsub (L₁.plug v)
            (isAnswer_subCtx_plug (.val hv) haL₁) y .hole)⟩

private lemma subCtx_exists_disjoint_pair (L : SubCtx V) :
    ∀ (S : Finset V) (t₀ v : Term V), Disjoint L.capturedVars t₀.fv →
      ∃ (L' : SubCtx V) (σ : Equiv.Perm V),
        Disjoint L'.capturedVars (S ∪ t₀.fv) ∧
        L.plug t₀ = L'.plug t₀ ∧ L.plug v = L'.plug (v.perm σ) := by
  induction L with
  | hole => intro _ _ _ _; exact ⟨.hole, 1, by simp, rfl, by simp⟩
  | esub L₁ y u ih =>
    intro S t₀ v hd
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hd
    rcases ih (insert y S) t₀ v hd.2 with ⟨L₁', σ, hL₁'d, ht₀, hv⟩
    have hyL₁' : y ∉ L₁'.capturedVars :=
      Finset.disjoint_right.mp hL₁'d (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
      (insert y (S ∪ t₀.fv ∪ (L₁'.plug t₀).fv ∪ (L₁'.plug (v.perm σ)).fv ∪ L₁'.capturedVars))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
    rcases hy' with ⟨_, ⟨⟨⟨⟨hy'S, hy't₀⟩, hy'Lt₀⟩, hy'Lv⟩, hy'L₁'⟩⟩
    have hcap : (L₁'.swapVar y y').capturedVars = L₁'.capturedVars := by
      rw [SubCtx.capturedVars_swapVar]; exact finset_image_swap_eq hyL₁' hy'L₁'
    refine ⟨.esub (L₁'.swapVar y y') y' u, Equiv.swap y y' * σ, ?_, ?_, ?_⟩
    · rw [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, hcap]
      exact ⟨by simp [hy'S, hy't₀], Finset.disjoint_of_subset_right
        (Finset.union_subset_union_left (Finset.subset_insert y S)) hL₁'d⟩
    · rw [SubCtx.plug_esub, SubCtx.plug_esub, ht₀, Term.esub_eq_esub_swap (Or.inr hy'Lt₀),
        ← SubCtx.plug_swapVar, Term.swapVar_eq_self_of_notMem_fv hd.1 hy't₀]
    · rw [SubCtx.plug_esub, SubCtx.plug_esub, hv, Term.esub_eq_esub_swap (Or.inr hy'Lv),
        ← SubCtx.plug_swapVar, Term.perm_mul, ← term_swapVar_eq]

private lemma subCtx_plug_stepCbSEaa_inv (L : SubCtx V) {t₀ v c : Term V}
    (hd : Disjoint L.capturedVars t₀.fv) (hv : v.IsValue) (h : StepCbSEaa (L.plug t₀) c) :
    (∃ t₁, StepCbSEaa t₀ t₁ ∧ c = L.plug t₁) ∨
    (IsAnswer t₀ ∧ ∃ (L' : SubCtx V) (v' : Term V), v'.IsValue ∧ Disjoint L'.capturedVars t₀.fv ∧
      c = L'.plug t₀ ∧ StepCbSEaa (L.plug v) (L'.plug v')) := by
  induction L generalizing c with
  | hole => exact Or.inl ⟨c, by simpa using h, by simp⟩
  | esub L₁ y w ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left, SubCtx.plug_esub] at hd h
    rcases (AuxClosure.esub_iff (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π))
      (fun _ _ hr => hr.fv_subset)).mp (stepCbSEaa_iff.mp h) with
      hr | ⟨a₁, ha₁, rfl⟩ | ⟨haL₁, w₁, hw₁, rfl⟩
    · rcases rootExp_iff.mp hr with ⟨W, y₀, w₀, hW, hy₀, hdY, heq, rfl⟩
      rcases isSillyWeakCtx_iff.mp hW with ⟨Y, rfl⟩
      simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def] at heq hy₀ hdY ⊢
      have hww : w = w₀ := (Term.esub_eq_esub_iff.mp heq).1; subst hww
      rcases subCtx_exists_disjoint_pair L₁ (insert y w.fv) t₀ v hd.2 with
        ⟨L₁₀, σ, hL₁₀d, hL₁t₀, hL₁v⟩
      have hyL₁₀ : y ∉ L₁₀.capturedVars :=
        Finset.disjoint_right.mp hL₁₀d (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
        (insert y (insert y₀ (w.fv ∪ t₀.fv ∪ (L₁₀.plug t₀).fv ∪ (L₁₀.plug (v.perm σ)).fv ∪
          (Y.plug (.var y₀)).fv ∪ Y.toWeakCtx.fv ∪ L₁₀.capturedVars)))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
      rcases hy' with ⟨_, _, ⟨⟨⟨⟨⟨⟨hy'w, hy't₀⟩, hy'Lt₀⟩, hy'Lv⟩, hy'Yy₀⟩, hy'Y⟩, hy'L₁₀⟩⟩
      have hL₁₀d' : Disjoint (L₁₀.swapVar y y').capturedVars (w.fv ∪ t₀.fv) := by
        rw [SubCtx.capturedVars_swapVar, finset_image_swap_eq hyL₁₀ hy'L₁₀]
        exact Finset.disjoint_of_subset_right
          (Finset.union_subset_union_left (Finset.subset_insert y w.fv)) hL₁₀d
      rcases sillyCtx_swapVar_capturedVars hy₀ hdY hy'w with ⟨hy'Ysw, hdYsw⟩
      have heq' : (L₁₀.swapVar y y').plug t₀ = (Y.swapVar y₀ y').plug (.var y') := by
        have ht₀sw : t₀.swapVar y y' = t₀ := Term.swapVar_eq_self_of_notMem_fv hd.1 hy't₀
        have hyvar : (Term.var y₀).swapVar y₀ y' = .var y' := by
          rw [Term.swapVar_var, Equiv.swap_apply_left]
        rw [← ht₀sw, SubCtx.plug_swapVar, ← hyvar, SillyCtx.plug_swapVar]
        exact esub_eq_swap_fresh (hL₁t₀ ▸ heq) hy'Lt₀ hy'Yy₀
      rcases subCtx_plug_eq_sillyCtx_plug_var (L₁₀.swapVar y y') (Y.swapVar y₀ y') hy'Ysw hL₁₀d'
        hdYsw heq' with ⟨Y₁, hy'Y₁, _, ht₀Y₁, _⟩ | ⟨ht₀, hvfn⟩
      · exfalso; apply hy't₀; rw [ht₀Y₁, ← SillyCtx.plug_toWeakCtx]
        exact WeakCtx.fv_sdiff_capturedVars_subset Y₁.toWeakCtx (.var y')
          (Finset.mem_sdiff.mpr ⟨by simp, by rw [← SillyCtx.capturedVars_def]; exact hy'Y₁⟩)
      · let v' : Term V := (v.perm σ).swapVar y y'
        have hv' : v'.IsValue := (Term.isValue_swapVar y y' _).mpr ((Term.isValue_perm σ v).mpr hv)
        rcases hvfn v' hv' with ⟨Yv, hy'Yv, hdYv, hLv, hufn⟩
        rcases hufn w Finset.Subset.rfl with ⟨L₁', hL₁'cap, hYvw, hYw⟩
        have hdL₁' : Disjoint L₁'.capturedVars t₀.fv :=
          hL₁'cap.symm ▸ Finset.disjoint_of_subset_right Finset.subset_union_right hL₁₀d'
        refine Or.inr ⟨ht₀, .esub L₁' y' w, v', hv',
          by rw [SubCtx.capturedVars_esub]; exact Finset.disjoint_insert_left.mpr ⟨hy't₀, hdL₁'⟩,
          ?_, ?_⟩
        · have hYsw : (Y.swapVar y₀ y').plug w = (Y.plug w).swapVar y₀ y' := by
            conv_lhs =>
              rw [← Term.swapVar_eq_self_of_notMem_fv
                (Finset.disjoint_left.mp hdY (Finset.mem_insert_self _ _)) hy'w,
                SillyCtx.plug_swapVar]
          have hy'Yw : y' ∉ (Y.plug w).fv := fun hm => by
            rw [← SillyCtx.plug_toWeakCtx] at hm
            exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset Y.toWeakCtx w hm)).elim hy'w hy'Y
          rw [SubCtx.plug_esub, hYw, hYsw]; exact Term.esub_eq_esub_swap (Or.inr hy'Yw)
        · have hLv' : Term.esub (L₁.plug v) y w = Term.esub (Yv.plug (.var y')) y' w := by
            rw [hL₁v, ← hLv, SubCtx.plug_swapVar]; exact Term.esub_eq_esub_swap (Or.inr hy'Lv)
          rw [SubCtx.plug_esub, SubCtx.plug_esub, hLv', ← hYvw]
          exact StepCbSEaa.of_root (rootExp_iff.mpr ⟨Yv.toWeakCtx, y', w,
            isSillyWeakCtx_toWeakCtx Yv, by rw [← SillyCtx.capturedVars_def]; exact hy'Yv,
            by rw [← SillyCtx.capturedVars_def]; exact hdYv, by simp, by simp⟩)
    · rcases ih hd.2 (stepCbSEaa_iff.mpr ha₁) with ⟨t₁, ht₁, rfl⟩ | ⟨ht₀, L₁', v', hv', hd', rfl,
      hst⟩
      · exact Or.inl ⟨t₁, ht₁, by rw [SubCtx.plug_esub]⟩
      · exact Or.inr ⟨ht₀, .esub L₁' y w, v', hv',
          by rw [SubCtx.capturedVars_esub]; exact Finset.disjoint_insert_left.mpr ⟨hd.1, hd'⟩,
          by rw [SubCtx.plug_esub], by simpa using hst.aux_plug (.esubL .hole y w)⟩
    · refine Or.inr ⟨isAnswer_subCtx_plug_inv haL₁, .esub L₁ y w₁, v, hv,
        by rw [SubCtx.capturedVars_esub]; exact Finset.disjoint_insert_left.mpr hd,
        by rw [SubCtx.plug_esub], by
          simpa using (stepCbSEaa_iff.mpr hw₁).aux_plug
            (.ansEsub (L₁.plug v) (isAnswer_subCtx_plug (.val hv) haL₁) y .hole)⟩

/-! ## Section 4: Local Linear Postponement -/

private lemma rootMult_postpone_of_stepNameGCVal {a₁ a₂ e : Term V} {L : SubCtx V} {x : V}
    (hd : Disjoint L.capturedVars a₂.fv) (ha₁ : NameClosure RootGCVal a₁ (L.plug (.lam x e))) :
    ∃ t''', RootMult (.app a₁ a₂) t''' ∧ NameClosure RootGCVal t''' (L.plug (.esub e x a₂)) := by
  rcases subCtx_plug_val_of_stepNameGCVal a₁.size a₁ le_rfl (L := L) (v := .lam x e)
    (S := a₂.fv) (by simp) hd ha₁ with ⟨L₀, π, hπa₂, hL₀a₂, ha₁eq, hst⟩
  have hstep := hst (.esub e x a₂) (by simp [Term.fv_esub, Term.fv_lam])
  rw [Term.perm_esub, Term.perm_eq_self_of_idOn_fv hπa₂] at hstep
  refine ⟨L₀.plug (.esub (e.perm π) (π x) a₂), ?_, hstep⟩
  rw [ha₁eq, Term.perm_lam]; exact rootMult_iff.mpr ⟨L₀, π x, e.perm π, a₂, hL₀a₂, rfl, rfl⟩

private lemma rootExp_name_postpone_of_stepNameGCVal {a₁ a₁' u : Term V} {y x₀ : V} {N : NameCtx V}
    (hx₀ : x₀ ∉ N.capturedVars) (hdN : Disjoint (insert x₀ N.capturedVars) u.fv)
    (heq : Term.esub a₁' y u = Term.esub (N.plug (.var x₀)) x₀ u)
    (ha₁ : NameClosure RootGCVal a₁ a₁') :
    ∃ t''', RootExp IsNameWeakCtx (.esub a₁ y u) t''' ∧
      NameClosure RootGCVal t''' (.esub (N.plug u) x₀ u) := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
    (insert y (insert x₀ (u.fv ∪ a₁.fv ∪ a₁'.fv ∪ (N.plug (.var x₀)).fv ∪ N.fv)))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
  rcases hz with ⟨_, _, ⟨⟨⟨⟨hzu, hza₁⟩, hza₁'⟩, hzNx₀⟩, hzN⟩⟩
  rcases nameCtx_swapVar_capturedVars hx₀ hdN hzu with ⟨hzN', hdN'⟩
  have hstep' : NameClosure RootGCVal (a₁.swapVar y z) ((N.swapVar x₀ z).plug (.var z)) := by
    have hzsw : (Term.var x₀).swapVar x₀ z = .var z := by
      rw [Term.swapVar_var, Equiv.swap_apply_left]
    rw [← hzsw, NameCtx.plug_swapVar, ← esub_eq_swap_fresh heq hza₁' hzNx₀,
      term_swapVar_eq, term_swapVar_eq]
    exact ha₁.perm (fun π _ _ hr => hr.perm π) (Equiv.swap y z)
  rcases nameCtx_plug_var_of_stepNameGCVal hzN' hdN' hstep' with ⟨N₀, hz₀, hd₀, ha₁eq, hst⟩
  have ht_eq : Term.esub a₁ y u = Term.esub (N₀.plug (.var z)) z u := by
    rw [← ha₁eq]; exact Term.esub_eq_esub_swap (Or.inr hza₁)
  have ht''_eq : Term.esub (N.plug u) x₀ u = Term.esub ((N.swapVar x₀ z).plug u) z u := by
    conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv
      (Finset.disjoint_left.mp hdN (Finset.mem_insert_self _ _)) hzu, NameCtx.plug_swapVar]
    exact Term.esub_eq_esub_swap (Or.inr fun hm => by
      rw [← NameCtx.plug_toWeakCtx] at hm
      exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset N.toWeakCtx u hm)).elim hzu
        (by rw [NameCtx.fv_toWeakCtx]; exact hzN))
  refine ⟨.esub (N₀.plug u) z u, ?_, ?_⟩
  · rw [ht_eq]
    exact rootExp_iff.mpr ⟨N₀.toWeakCtx, z, u, isNameWeakCtx_toWeakCtx N₀, by simpa,
      by rw [NameCtx.capturedVars_toWeakCtx]; exact hd₀, by simp, by simp⟩
  · rw [ht''_eq]; simpa using (hst u Finset.Subset.rfl).plug (.esubL .hole z u)

private lemma nameClosure_postpone_gcv {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv)
    (hroot_gc : ∀ a b c, RootGCVal a b → NameClosure R b c →
      ∃ t''', NameClosure R a t''' ∧ NameClosure RootGCVal t''' c)
    (hroot_r : ∀ a b c, NameClosure RootGCVal a b → R b c →
      ∃ t''', NameClosure R a t''' ∧ NameClosure RootGCVal t''' c)
    {t t' t'' : Term V} (h₁ : NameClosure RootGCVal t t') (h₂ : NameClosure R t' t'') :
    ∃ t''', NameClosure R t t''' ∧ NameClosure RootGCVal t''' t'' := by
  induction t using Term.induction generalizing t' t'' with
  | var x => exact absurd h₁.weakClosure (WeakClosure.not_var rootGCVal_not_var x _)
  | lam x t _ => exact absurd h₁.weakClosure (WeakClosure.not_lam rootGCVal_not_lam x t _)
  | app t u iht _ =>
    rcases NameClosure.app_iff.mp h₁ with hr | ⟨t₁, ht₁, rfl⟩
    · exact absurd hr (rootGCVal_not_app _ _ _)
    · rcases NameClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact hroot_r _ _ _ h₁ hr₂
      · rcases iht ht₁ ht₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.app c u, by simpa using hc₁.plug (.appL .hole u),
          by simpa using hc₂.plug (.appL .hole u)⟩
  | esub t x u iht _ =>
    rcases (NameClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp h₁ with hr | ⟨t₁, ht₁, rfl⟩
    · exact hroot_gc _ _ _ hr h₂
    · rcases (NameClosure.esub_iff hperm hfv).mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact hroot_r _ _ _ h₁ hr₂
      · rcases iht ht₁ ht₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub c x u, by simpa using hc₁.plug (.esubL .hole x u),
          by simpa using hc₂.plug (.esubL .hole x u)⟩

private lemma sillyClosure_postpone_gcv {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (hno_ans : ∀ a b, IsAnswer a → ¬ SillyClosure R a b)
    (hname : ∀ a b c, NameClosure RootGCVal a b → NameClosure R b c →
      ∃ t''', NameClosure R a t''' ∧ NameClosure RootGCVal t''' c)
    (hroot_gc : ∀ a b c, RootGCVal a b → SillyClosure R b c →
      ∃ t''', SillyClosure R a t''' ∧ StepCbSGCVal t''' c)
    (hroot_r : ∀ a b c, StepCbSGCVal a b → R b c →
      ∃ t''', SillyClosure R a t''' ∧ StepCbSGCVal t''' c)
    {t t' t'' : Term V} (h₁ : StepCbSGCVal t t') (h₂ : SillyClosure R t' t'') :
    ∃ t''', SillyClosure R t t''' ∧ StepCbSGCVal t''' t'' := by
  induction t using Term.induction generalizing t' t'' with
  | var x =>
    exact absurd (stepCbSGCVal_iff.mp h₁).weakClosure (WeakClosure.not_var rootGCVal_not_var x _)
  | lam x t _ =>
    exact absurd (stepCbSGCVal_iff.mp h₁).weakClosure (WeakClosure.not_lam rootGCVal_not_lam x t _)
  | app t u _ _ =>
    rcases SillyClosure.app_iff.mp (stepCbSGCVal_iff.mp h₁) with hr | ⟨t₁, ht₁, rfl⟩
    · exact absurd hr (rootGCVal_not_app _ _ _)
    · rcases SillyClosure.app_iff.mp h₂ with hr₂ | ⟨t₂, ht₂, rfl⟩
      · exact hroot_r _ _ _ h₁ hr₂
      · rcases hname _ _ _ ht₁ ht₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.app c u, SillyClosure.of_nameClosure (by simpa using hc₁.plug (.appL .hole u)),
          stepCbSGCVal_iff.mpr (SillyClosure.of_nameClosure
            (by simpa using hc₂.plug (.appL .hole u)))⟩
  | esub t x u iht ihu =>
    rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp h₁) with
      hr | ⟨t₁, ht₁, rfl⟩ | ⟨ht, u₁, hu₁, rfl⟩
    · exact hroot_gc _ _ _ hr h₂
    · rcases (SillyClosure.esub_iff hperm hfv).mp h₂ with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨ht₁a, u₂, hu₂, rfl⟩
      · exact hroot_r _ _ _ h₁ hr₂
      · rcases iht (stepCbSGCVal_iff.mpr ht₁) ht₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub c x u, by simpa using hc₁.aux_plug (.esubL .hole x u),
          by simpa using hc₂.aux_plug (.esubL .hole x u)⟩
      · have hta : IsAnswer t := ht₁a.stepCbSGCVal_inv (stepCbSGCVal_iff.mpr ht₁)
        exact ⟨.esub t x u₂, by simpa using hu₂.aux_plug (.ansEsub t hta x .hole),
          by simpa using (stepCbSGCVal_iff.mpr ht₁).aux_plug (.esubL .hole x u₂)⟩
    · rcases (SillyClosure.esub_iff hperm hfv).mp h₂ with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨_, u₂, hu₂, rfl⟩
      · exact hroot_r _ _ _ h₁ hr₂
      · exact absurd ht₂ (hno_ans t t₂ ht)
      · rcases ihu (stepCbSGCVal_iff.mpr hu₁) hu₂ with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub t x c, by simpa using hc₁.aux_plug (.ansEsub t ht x .hole),
          by simpa using hc₂.aux_plug (.ansEsub t ht x .hole)⟩

private lemma stepCbSGCVal_not_var (x : V) (t' : Term V) : ¬ StepCbSGCVal (.var x) t' :=
  fun h => WeakClosure.not_var rootGCVal_not_var x t' (stepCbSGCVal_iff.mp h).weakClosure

private lemma stepCbSGCVal_not_lam (x : V) (t t' : Term V) : ¬ StepCbSGCVal (.lam x t) t' :=
  fun h => WeakClosure.not_lam rootGCVal_not_lam x t t' (stepCbSGCVal_iff.mp h).weakClosure

private lemma rootGCVal_postpone_nameClosure {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (hfvN : ∀ a b, NameClosure R a b → b.fv ⊆ a.fv)
    (hno : ∀ (L : SubCtx V) (t₀ : Term V) (y : V) (w b : Term V),
      Disjoint L.capturedVars t₀.fv → y ∉ t₀.fv → ¬ R (.esub (L.plug t₀) y w) b)
    {a b c : Term V} (hr₂ : RootGCVal a b) (hR : NameClosure R b c) :
    ∃ t''', NameClosure R a t''' ∧ NameClosure RootGCVal t''' c := by
  rcases rootGCVal_iff.mp hr₂ with ⟨L, t₀, v, x, hv, hx, hd, rfl, rfl⟩
  rcases subCtx_plug_nameClosure_inv hperm hfv L (fun L' y w c' => hno L' t₀ y w c') hd hR with
    ⟨t₁, ht₁, rfl⟩
  exact ⟨.esub t₁ x (L.plug v), by simpa using ht₁.plug (.esubL .hole x (L.plug v)),
    NameClosure.of_root (rootGCVal_iff.mpr ⟨L, t₁, v, x, hv, fun m => hx (hfvN _ _ ht₁ m),
      Finset.disjoint_of_subset_right (hfvN _ _ ht₁) hd, rfl, rfl⟩)⟩

private lemma rootGCVal_postpone_sillyClosure {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (hfvS : ∀ a b, SillyClosure R a b → b.fv ⊆ a.fv)
    (hno : ∀ (L : SubCtx V) (t₀ : Term V) (y : V) (w b : Term V),
      Disjoint L.capturedVars t₀.fv → y ∉ t₀.fv → ¬ R (.esub (L.plug t₀) y w) b)
    {a b c : Term V} (hr₂ : RootGCVal a b) (hR : SillyClosure R b c) :
    ∃ t''', SillyClosure R a t''' ∧ StepCbSGCVal t''' c := by
  rcases rootGCVal_iff.mp hr₂ with ⟨L, t₀, v, x, hv, hx, hd, rfl, rfl⟩
  rcases subCtx_plug_sillyClosure_inv hperm hfv L (fun L' y w c' => hno L' t₀ y w c') hd hR with
    ⟨t₁, ht₁, rfl⟩ | ⟨ht₀, L', hcap, rfl, hst⟩
  · exact ⟨.esub t₁ x (L.plug v), by simpa using ht₁.aux_plug (.esubL .hole x (L.plug v)),
      StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨L, t₁, v, x, hv, fun m => hx (hfvS _ _ ht₁ m),
        Finset.disjoint_of_subset_right (hfvS _ _ ht₁) hd, rfl, rfl⟩)⟩
  · exact ⟨.esub t₀ x (L'.plug v), by simpa using (hst v hv).aux_plug (.ansEsub t₀ ht₀ x .hole),
      StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨L', t₀, v, x, hv, hx, hcap.symm ▸ hd, rfl, rfl⟩)⟩

private lemma stepCbSGCVal_to_esub_not_isAnswer_inv {a b₁ u : Term V} {x₀ : V}
    (hna : ¬ IsAnswer b₁) (hgc : StepCbSGCVal a (.esub b₁ x₀ u)) :
    RootGCVal a (.esub b₁ x₀ u) ∨
    ∃ (a₁ a₁' : Term V) (y : V), a = .esub a₁ y u ∧ SillyClosure RootGCVal a₁ a₁' ∧
      Term.esub a₁' y u = Term.esub b₁ x₀ u := by
  cases a using Term.induction with
  | var z => exact absurd hgc (stepCbSGCVal_not_var z _)
  | lam z e₀ _ => exact absurd hgc (stepCbSGCVal_not_lam z e₀ _)
  | app a₁ a₂ _ _ =>
    rcases SillyClosure.app_iff.mp (stepCbSGCVal_iff.mp hgc) with hr | ⟨_, _, heq⟩
    · exact absurd hr (rootGCVal_not_app _ _ _)
    · exact absurd heq.symm (Term.app_ne_esub _ _ _ _ _)
  | esub a₁ y w _ _ =>
    rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp hgc) with
      hr | ⟨a₁', ha₁, heq⟩ | ⟨ha₁, _, _, heq⟩
    · exact Or.inl hr
    · have hwu : w = u := (Term.esub_eq_esub_iff.mp heq.symm).1; subst hwu
      exact Or.inr ⟨a₁, a₁', y, rfl, ha₁, heq.symm⟩
    · rcases (Term.esub_eq_esub_iff.mp heq.symm).2 with ⟨_, h⟩ | ⟨_, _, h⟩
      · exact absurd (h ▸ ha₁) hna
      · have h' := congrArg (Term.swapVar x₀ y) h; rw [Term.swapVar_swapVar] at h'
        exact absurd (h' ▸ ha₁.swapVar x₀ y) hna

private lemma local_postponement_stepNameGCVal_stepNameMult {t t' t'' : Term V}
    (h₁ : NameClosure RootGCVal t t') (h₂ : NameClosure RootMult t' t'') :
    ∃ t''', NameClosure RootMult t t''' ∧ NameClosure RootGCVal t''' t'' := by
  have hroot_gc := fun (a b c : Term V) hr hm =>
    rootGCVal_postpone_nameClosure (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)
      (fun _ _ h => (stepNameMult_iff.mpr h).fv_subset)
      (fun _ _ _ _ _ _ _ => rootMult_not_esub _ _ _ _) (a := a) (b := b) (c := c) hr hm
  refine nameClosure_postpone_gcv (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    hroot_gc (fun a b c hgc hr₁ => ?_) h₁ h₂
  rcases rootMult_iff.mp hr₁ with ⟨L, x, e, u, hd, hb, rfl⟩
  cases a using Term.induction with
  | var z => exact absurd hgc.weakClosure (WeakClosure.not_var rootGCVal_not_var z _)
  | lam z e₀ _ => exact absurd hgc.weakClosure (WeakClosure.not_lam rootGCVal_not_lam z e₀ _)
  | esub a₁ y w _ _ =>
    rcases (NameClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp hgc with hr | ⟨_, _, heq⟩
    · exact hroot_gc _ _ _ hr (NameClosure.of_root hr₁)
    · exact absurd (heq.symm.trans hb) (Term.esub_ne_app _ _ _ _ _)
  | app a₁ a₂ _ _ =>
    rcases NameClosure.app_iff.mp hgc with hr | ⟨a₁', ha₁, heq⟩
    · exact absurd hr (rootGCVal_not_app _ _ _)
    · rcases Term.app_inj.mp (heq.symm.trans hb) with ⟨hL, rfl⟩
      rcases rootMult_postpone_of_stepNameGCVal hd (hL ▸ ha₁) with ⟨t''', hr', hg'⟩
      exact ⟨t''', NameClosure.of_root hr', hg'⟩

private lemma local_postponement_stepNameGCVal_stepNameExp {t t' t'' : Term V}
    (h₁ : NameClosure RootGCVal t t') (h₂ : NameClosure (RootExp IsNameWeakCtx) t' t'') :
    ∃ t''', NameClosure (RootExp IsNameWeakCtx) t t''' ∧ NameClosure RootGCVal t''' t'' := by
  have hroot_gc := fun (a b c : Term V) hr he =>
    rootGCVal_postpone_nameClosure (fun π _ _ h => h.perm π (fun _ hW => hW.perm π))
      (fun _ _ h => h.fv_subset) (fun _ _ h => (stepNameExp_iff.mpr h).fv_subset)
      (fun _ _ _ _ _ h1 h2 => not_rootExp_name_subCtx h1 h2) (a := a) (b := b) (c := c) hr he
  refine nameClosure_postpone_gcv (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π))
    (fun _ _ hr => hr.fv_subset) hroot_gc (fun a b c hgc hr₁ => ?_) h₁ h₂
  rcases rootExp_iff.mp hr₁ with ⟨W, x₀, u, hW, hx₀, hdN, hb, rfl⟩
  rcases isNameWeakCtx_iff.mp hW with ⟨N, rfl⟩
  simp only [NameCtx.plug_toWeakCtx, NameCtx.capturedVars_toWeakCtx] at hr₁ hx₀ hdN hb ⊢
  cases a using Term.induction with
  | var z => exact absurd hgc.weakClosure (WeakClosure.not_var rootGCVal_not_var z _)
  | lam z e₀ _ => exact absurd hgc.weakClosure (WeakClosure.not_lam rootGCVal_not_lam z e₀ _)
  | app a₁ a₂ _ _ =>
    rcases NameClosure.app_iff.mp hgc with hr | ⟨_, _, heq⟩
    · exact absurd hr (rootGCVal_not_app _ _ _)
    · exact absurd (heq.symm.trans hb) (Term.app_ne_esub _ _ _ _ _)
  | esub a₁ y w _ _ =>
    rcases (NameClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp hgc with hr | ⟨a₁', ha₁, heq⟩
    · exact hroot_gc _ _ _ hr (NameClosure.of_root hr₁)
    · have heq' : Term.esub a₁' y w = Term.esub (N.plug (.var x₀)) x₀ u := heq.symm.trans hb
      have hwu : w = u := (Term.esub_eq_esub_iff.mp heq').1; subst hwu
      rcases rootExp_name_postpone_of_stepNameGCVal hx₀ hdN heq' ha₁ with ⟨t''', hr', hg'⟩
      exact ⟨t''', NameClosure.of_root hr', hg'⟩

/-- Local linear postponement of call-by-silly garbage collection by value over call-by-silly
multiplicative steps. -/
theorem local_postponement_stepCbSGCVal_stepCbSMult {t t' t'' : Term V}
    (h₁ : StepCbSGCVal t t') (h₂ : StepCbSMult t' t'') :
    ∃ t''', StepCbSMult t t''' ∧ StepCbSGCVal t''' t'' := by
  have hroot_gc := fun (a b c : Term V) hr hm =>
    rootGCVal_postpone_sillyClosure (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)
      (fun _ _ h => (stepCbSMult_iff.mpr h).fv_subset)
      (fun _ _ _ _ _ _ _ => rootMult_not_esub _ _ _ _) (a := a) (b := b) (c := c) hr hm
  have hroot_m : ∀ a b c : Term V, StepCbSGCVal a b → RootMult b c →
      ∃ t''', SillyClosure RootMult a t''' ∧ StepCbSGCVal t''' c := by
    intro a b c hgc hr₁; rcases rootMult_iff.mp hr₁ with ⟨L, x, e, u, hd, hb, rfl⟩
    cases a using Term.induction with
    | var z => exact absurd hgc (stepCbSGCVal_not_var z _)
    | lam z e₀ _ => exact absurd hgc (stepCbSGCVal_not_lam z e₀ _)
    | esub a₁ y w _ _ =>
      rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
        (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp hgc) with
        hr | ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩
      · exact hroot_gc _ _ _ hr (SillyClosure.of_root hr₁)
      · exact absurd (heq.symm.trans hb) (Term.esub_ne_app _ _ _ _ _)
      · exact absurd (heq.symm.trans hb) (Term.esub_ne_app _ _ _ _ _)
    | app a₁ a₂ _ _ =>
      rcases SillyClosure.app_iff.mp (stepCbSGCVal_iff.mp hgc) with hr | ⟨a₁', ha₁, heq⟩
      · exact absurd hr (rootGCVal_not_app _ _ _)
      · rcases Term.app_inj.mp (heq.symm.trans hb) with ⟨hL, rfl⟩
        rcases rootMult_postpone_of_stepNameGCVal hd (hL ▸ ha₁) with ⟨t''', hr', hg'⟩
        exact ⟨t''', SillyClosure.of_root hr',
          stepCbSGCVal_iff.mpr (SillyClosure.of_nameClosure hg')⟩
  rcases sillyClosure_postpone_gcv (fun π _ _ hr => hr.perm π) (fun _ _ hr => hr.fv_subset)
    (fun _ _ ha h => ha.not_stepCbSMult (stepCbSMult_iff.mpr h))
    (fun _ _ _ => local_postponement_stepNameGCVal_stepNameMult) hroot_gc hroot_m
    h₁ (stepCbSMult_iff.mp h₂) with ⟨t''', hm', hg'⟩
  exact ⟨t''', stepCbSMult_iff.mpr hm', hg'⟩

/-- Local linear postponement of call-by-silly garbage collection by value over call-by-silly
auxiliary exponential steps. -/
theorem local_postponement_stepCbSGCVal_stepCbSEaa {t t' t'' : Term V}
    (h₁ : StepCbSGCVal t t') (h₂ : StepCbSEaa t' t'') :
    ∃ t''', StepCbSEaa t t''' ∧ StepCbSGCVal t''' t'' := by
  have hroot_gc : ∀ a b c : Term V, RootGCVal a b → StepCbSEaa b c →
      ∃ t''', StepCbSEaa a t''' ∧ StepCbSGCVal t''' c := by
    intro a b c hr₂ he; rcases rootGCVal_iff.mp hr₂ with ⟨L, t₀, v, x, hv, hx, hd, rfl, rfl⟩
    rcases subCtx_plug_stepCbSEaa_inv L hd hv he with
      ⟨t₁, ht₁, rfl⟩ | ⟨ht₀, L', v', hv', hd', rfl, hst⟩
    · exact ⟨.esub t₁ x (L.plug v), by simpa using ht₁.aux_plug (.esubL .hole x (L.plug v)),
        StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨L, t₁, v, x, hv, fun m => hx (ht₁.fv_subset m),
          Finset.disjoint_of_subset_right ht₁.fv_subset hd, rfl, rfl⟩)⟩
    · exact ⟨.esub t₀ x (L'.plug v'), by simpa using hst.aux_plug (.ansEsub t₀ ht₀ x .hole),
        StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨L', t₀, v', x, hv', hx, hd', rfl, rfl⟩)⟩
  have hroot_e : ∀ a b c : Term V, StepCbSGCVal a b → RootExp IsSillyWeakCtx b c →
      ∃ t''', StepCbSEaa a t''' ∧ StepCbSGCVal t''' c := by
    intro a b c hgc hr₁; rcases rootExp_iff.mp hr₁ with ⟨W, x₀, u, hW, hx₀, hdY, hb, rfl⟩
    rcases isSillyWeakCtx_iff.mp hW with ⟨Y, rfl⟩
    simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def] at hr₁ hx₀ hdY hb ⊢
    rcases stepCbSGCVal_to_esub_not_isAnswer_inv (SillyCtx.plug_var_not_isAnswer hx₀)
      (hb ▸ hgc) with hr | ⟨a₁, a₁', y, rfl, ha₁, heq'⟩
    · exact hroot_gc _ _ _ hr (StepCbSEaa.of_root (hb ▸ hr₁))
    · obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
        (insert y (insert x₀ (u.fv ∪ a₁.fv ∪ a₁'.fv ∪ (Y.plug (.var x₀)).fv ∪ Y.toWeakCtx.fv)))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨_, _, ⟨⟨⟨⟨hzu, hza₁⟩, hza₁'⟩, hzYx₀⟩, hzY⟩⟩
      rcases sillyCtx_swapVar_capturedVars hx₀ hdY hzu with ⟨hzY', hdY'⟩
      have hstep' : StepCbSGCVal (a₁.swapVar y z) ((Y.swapVar x₀ z).plug (.var z)) := by
        have hzsw : (Term.var x₀).swapVar x₀ z = .var z := by
          rw [Term.swapVar_var, Equiv.swap_apply_left]
        rw [← hzsw, SillyCtx.plug_swapVar, ← esub_eq_swap_fresh heq' hza₁' hzYx₀,
          term_swapVar_eq, term_swapVar_eq]
        exact (stepCbSGCVal_iff.mpr ha₁).perm (Equiv.swap y z)
      rcases sillyCtx_plug_var_of_stepCbSGCVal hzY' hdY' hstep' with ⟨Y₀, hz₀, hd₀, ha₁eq, hst⟩
      have ht_eq : Term.esub a₁ y u = Term.esub (Y₀.plug (.var z)) z u := by
        rw [← ha₁eq]; exact Term.esub_eq_esub_swap (Or.inr hza₁)
      have ht''_eq : Term.esub (Y.plug u) x₀ u = Term.esub ((Y.swapVar x₀ z).plug u) z u := by
        conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv
          (Finset.disjoint_left.mp hdY (Finset.mem_insert_self _ _)) hzu, SillyCtx.plug_swapVar]
        exact Term.esub_eq_esub_swap (Or.inr fun hm => by
          rw [← SillyCtx.plug_toWeakCtx] at hm
          exact (Finset.mem_union.mp (WeakCtx.fv_plug_subset Y.toWeakCtx u hm)).elim hzu hzY)
      refine ⟨.esub (Y₀.plug u) z u, ?_, ?_⟩
      · rw [ht_eq]
        exact StepCbSEaa.of_root (rootExp_iff.mpr ⟨Y₀.toWeakCtx, z, u, isSillyWeakCtx_toWeakCtx Y₀,
          by rw [← SillyCtx.capturedVars_def]; exact hz₀,
          by rw [← SillyCtx.capturedVars_def]; exact hd₀, by simp, by simp⟩)
      · rw [ht''_eq]; simpa using (hst u Finset.Subset.rfl).aux_plug (.esubL .hole z u)
  induction t using Term.induction generalizing t' t'' with
  | var x => exact absurd h₁ (stepCbSGCVal_not_var x _)
  | lam x t _ => exact absurd h₁ (stepCbSGCVal_not_lam x t _)
  | app t u _ _ =>
    rcases SillyClosure.app_iff.mp (stepCbSGCVal_iff.mp h₁) with hr | ⟨_, _, rfl⟩
    · exact absurd hr (rootGCVal_not_app _ _ _)
    · exact absurd (stepCbSEaa_iff.mp h₂) (AuxClosure.not_app rootExp_not_app _ _ _)
  | esub t x u iht ihu =>
    rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp h₁) with
      hr | ⟨t₁, ht₁, rfl⟩ | ⟨ht, u₁, hu₁, rfl⟩
    · exact hroot_gc _ _ _ hr h₂
    · rcases (AuxClosure.esub_iff (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π))
        (fun _ _ hr => hr.fv_subset)).mp (stepCbSEaa_iff.mp h₂) with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨ht₁a, u₂, hu₂, rfl⟩
      · exact hroot_e _ _ _ h₁ hr₂
      · rcases iht (stepCbSGCVal_iff.mpr ht₁) (stepCbSEaa_iff.mpr ht₂) with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub c x u, by simpa using hc₁.aux_plug (.esubL .hole x u),
          by simpa using hc₂.aux_plug (.esubL .hole x u)⟩
      · have hta : IsAnswer t := ht₁a.stepCbSGCVal_inv (stepCbSGCVal_iff.mpr ht₁)
        exact ⟨.esub t x u₂,
          by simpa using (stepCbSEaa_iff.mpr hu₂).aux_plug (.ansEsub t hta x .hole),
          by simpa using (stepCbSGCVal_iff.mpr ht₁).aux_plug (.esubL .hole x u₂)⟩
    · rcases (AuxClosure.esub_iff (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π))
        (fun _ _ hr => hr.fv_subset)).mp (stepCbSEaa_iff.mp h₂) with
        hr₂ | ⟨t₂, ht₂, rfl⟩ | ⟨_, u₂, hu₂, rfl⟩
      · exact hroot_e _ _ _ h₁ hr₂
      · exact absurd (stepCbSEaa_iff.mpr ht₂) ht.not_stepCbSEaa
      · rcases ihu (stepCbSGCVal_iff.mpr hu₁) (stepCbSEaa_iff.mpr hu₂) with ⟨c, hc₁, hc₂⟩
        exact ⟨.esub t x c, by simpa using hc₁.aux_plug (.ansEsub t ht x .hole),
          by simpa using hc₂.aux_plug (.ansEsub t ht x .hole)⟩

/-- Local linear postponement of call-by-silly garbage collection by value over call-by-silly
name exponential steps. -/
theorem local_postponement_stepCbSGCVal_stepCbSEyn {t t' t'' : Term V}
    (h₁ : StepCbSGCVal t t') (h₂ : StepCbSEyn t' t'') :
    ∃ t''', StepCbSEyn t t''' ∧ StepCbSGCVal t''' t'' := by
  have hroot_gc := fun (a b c : Term V) hr he =>
    rootGCVal_postpone_sillyClosure (fun π _ _ h => h.perm π (fun _ hW => hW.perm π))
      (fun _ _ h => h.fv_subset) (fun _ _ h => (stepCbSEyn_iff.mpr h).fv_subset)
      (fun _ _ _ _ _ h1 h2 => not_rootExp_name_subCtx h1 h2) (a := a) (b := b) (c := c) hr he
  have hroot_e : ∀ a b c : Term V, StepCbSGCVal a b → RootExp IsNameWeakCtx b c →
      ∃ t''', SillyClosure (RootExp IsNameWeakCtx) a t''' ∧ StepCbSGCVal t''' c := by
    intro a b c hgc hr₁; rcases rootExp_iff.mp hr₁ with ⟨W, x₀, u, hW, hx₀, hdN, hb, rfl⟩
    rcases isNameWeakCtx_iff.mp hW with ⟨N, rfl⟩
    simp only [NameCtx.plug_toWeakCtx, NameCtx.capturedVars_toWeakCtx] at hr₁ hx₀ hdN hb ⊢
    have hna : ¬ IsAnswer (N.plug (.var x₀)) := by
      simpa using SillyCtx.plug_var_not_isAnswer (Y := SillyCtx.ofName N) (by simpa using hx₀)
    rcases stepCbSGCVal_to_esub_not_isAnswer_inv hna (hb ▸ hgc) with
      hr | ⟨a₁, a₁', y, rfl, ha₁, heq'⟩
    · exact hroot_gc _ _ _ hr (SillyClosure.of_root (hb ▸ hr₁))
    · have ha₁n : NameClosure RootGCVal a₁ a₁' := by
        rcases (Term.esub_eq_esub_iff.mp heq').2 with ⟨rfl, h1⟩ | ⟨_, _, h1⟩
        · exact h1.symm ▸ stepNameGCVal_of_stepCbSGCVal_nameCtx_plug_var _ _ le_rfl hx₀
            (h1 ▸ stepCbSGCVal_iff.mpr ha₁)
        · have hswap : (N.plug (.var x₀)).swapVar x₀ y = (N.swapVar x₀ y).plug (.var y) := by
            rw [← NameCtx.plug_swapVar, Term.swapVar_var, Equiv.swap_apply_left]
          have hysw : y ∉ (N.swapVar x₀ y).capturedVars := by
            rw [NameCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hx₀
          have hstep := stepNameGCVal_of_stepCbSGCVal_nameCtx_plug_var _ _ le_rfl hysw
            ((h1.trans hswap) ▸ stepCbSGCVal_iff.mpr ha₁)
          rwa [← hswap, ← h1] at hstep
      rcases rootExp_name_postpone_of_stepNameGCVal hx₀ hdN heq' ha₁n with ⟨t''', hr', hg'⟩
      exact ⟨t''', SillyClosure.of_root hr',
        stepCbSGCVal_iff.mpr (SillyClosure.of_nameClosure hg')⟩
  rcases sillyClosure_postpone_gcv (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π))
    (fun _ _ hr => hr.fv_subset) (fun _ _ ha h => ha.not_stepCbSEyn (stepCbSEyn_iff.mpr h))
    (fun _ _ _ => local_postponement_stepNameGCVal_stepNameExp) hroot_gc hroot_e
    h₁ (stepCbSEyn_iff.mp h₂) with ⟨t''', he', hg'⟩
  exact ⟨t''', stepCbSEyn_iff.mpr he', hg'⟩

/-- Combined local linear postponement of call-by-silly garbage collection by value over
non-erasing call-by-silly steps. -/
theorem local_postponement_stepCbSGCVal_stepCbSNonGC {t t' t'' : Term V}
    (h₁ : StepCbSGCVal t t') (h₂ : StepCbSNonGC t' t'') :
    ∃ t''', StepCbSNonGC t t''' ∧ StepCbSGCVal t''' t'' := by
  rcases stepCbSNonGC_iff.mp h₂ with hm | heaa | heyn
  · rcases local_postponement_stepCbSGCVal_stepCbSMult h₁ hm with ⟨t''', hm', hg'⟩
    exact ⟨t''', stepCbSNonGC_iff.mpr (Or.inl hm'), hg'⟩
  · rcases local_postponement_stepCbSGCVal_stepCbSEaa h₁ heaa with ⟨t''', he', hg'⟩
    exact ⟨t''', stepCbSNonGC_iff.mpr (Or.inr (Or.inl he')), hg'⟩
  · rcases local_postponement_stepCbSGCVal_stepCbSEyn h₁ heyn with ⟨t''', he', hg'⟩
    exact ⟨t''', stepCbSNonGC_iff.mpr (Or.inr (Or.inr he')), hg'⟩

/-! ## Section 5: Global Linear Postponement -/

private def cbSSeqToBool :
    {t t' : Term V} → CbSSeq t t' →
      Relation.LabeledSeq (fun (b : Bool) x y ↦
        if b then StepCbSNonGC x y else StepCbSGCVal x y) t t'
  | t, _, .nil _ => .nil t
  | _, _, .cons (l := l) h d =>
    match l, h with
    | .mult, hm => .cons (l := true)
        (by simpa using stepCbSNonGC_iff.mpr (Or.inl ((stepCbSLabeled_mult _ _).mp hm)))
        (cbSSeqToBool d)
    | .eaa, he => .cons (l := true)
        (by simpa using stepCbSNonGC_iff.mpr (Or.inr (Or.inl ((stepCbSLabeled_eaa _ _).mp he))))
        (cbSSeqToBool d)
    | .eyn, he => .cons (l := true)
        (by simpa using stepCbSNonGC_iff.mpr (Or.inr (Or.inr ((stepCbSLabeled_eyn _ _).mp he))))
        (cbSSeqToBool d)
    | .gcv, hg => .cons (l := false)
        (by simpa using (stepCbSLabeled_gcv _ _).mp hg) (cbSSeqToBool d)

private lemma cbSSeqToBool_count_false {t t' : Term V} (d : CbSSeq t t') :
    (cbSSeqToBool d).countLabel (· = false) = d.countLabel (· = .gcv) := by
  induction d with
  | nil _ => simp [cbSSeqToBool]
  | @cons l _ _ _ _ _ ih => cases l <;> simp [cbSSeqToBool, ih]

private lemma cbSSeqToBool_count_true {t t' : Term V} (d : CbSSeq t t') :
    (cbSSeqToBool d).countLabel (· = true) = d.countLabel (fun l => l ≠ .gcv) := by
  induction d with
  | nil _ => simp [cbSSeqToBool]
  | @cons l _ _ _ _ _ ih => cases l <;> simp [cbSSeqToBool, ih]

/-- Global linear postponement of call-by-silly garbage collection by value on labeled sequences. -/
theorem gc_postponement_cbs {t t' : Term V} (d : CbSSeq t t') :
    ∃ m : Term V,
      Relation.RelPow StepCbSNonGC (d.countLabel (fun l => l ≠ .gcv)) t m ∧
      Relation.RelPow StepCbSGCVal (d.countLabel (· = .gcv)) m t' := by
  have hpost : ∀ a b c : Term V, StepCbSGCVal a b → StepCbSNonGC b c →
      ∃ e, StepCbSNonGC a e ∧ StepCbSGCVal e c := fun _ _ _ h1 h2 =>
    local_postponement_stepCbSGCVal_stepCbSNonGC h1 h2
  rcases Relation.linear_postponement_relPow hpost (cbSSeqToBool d) with ⟨m, hngc, hgc⟩
  rw [cbSSeqToBool_count_true] at hngc; rw [cbSSeqToBool_count_false] at hgc; exact ⟨m, hngc, hgc⟩

private lemma relPow_stepCbSNonGC_swap_stepCbSGCVal {n : ℕ} {a b c : Term V}
    (hgc : StepCbSGCVal a b) (hngc : Relation.RelPow StepCbSNonGC n b c) :
    ∃ d : Term V, Relation.RelPow StepCbSNonGC n a d ∧ StepCbSGCVal d c := by
  induction hngc generalizing a with
  | zero _ => exact ⟨a, .zero a, hgc⟩
  | succ hbx _ ih =>
    rcases local_postponement_stepCbSGCVal_stepCbSNonGC hgc hbx with ⟨u, hau, hux⟩
    rcases ih hux with ⟨d, hud, hdc⟩; exact ⟨d, .succ hau hud, hdc⟩

/-- Global linear postponement of call-by-silly garbage collection by value for unlabeled
exact-length reduction powers. -/
theorem gc_postponement_cbs_relPow {k : ℕ} {t t' : Term V} (h : Relation.RelPow StepCbS k t t') :
    ∃ k₁ k₂ : ℕ, ∃ m : Term V, k₁ + k₂ = k ∧
      Relation.RelPow StepCbSNonGC k₁ t m ∧ Relation.RelPow StepCbSGCVal k₂ m t' := by
  induction h with
  | zero a => exact ⟨0, 0, a, rfl, .zero a, .zero a⟩
  | succ hxy _ ih =>
    rcases ih with ⟨k₁, k₂, m, hk, hngc, hgc⟩
    rcases stepCbS_iff.mp hxy with hm | heaa | heyn | hg
    · exact ⟨k₁ + 1, k₂, m, by omega, .succ (stepCbSNonGC_iff.mpr (Or.inl hm)) hngc, hgc⟩
    · exact ⟨k₁ + 1, k₂, m, by omega,
        .succ (stepCbSNonGC_iff.mpr (Or.inr (Or.inl heaa))) hngc, hgc⟩
    · exact ⟨k₁ + 1, k₂, m, by omega,
        .succ (stepCbSNonGC_iff.mpr (Or.inr (Or.inr heyn))) hngc, hgc⟩
    · rcases relPow_stepCbSNonGC_swap_stepCbSGCVal hg hngc with ⟨u, hngc', hgu⟩
      exact ⟨k₁, k₂ + 1, u, by omega, hngc', .succ hgu hgc⟩

/-! ## Section 6: Non-Vacuity and Linearity Witnesses -/

/-- Concrete witness of linear postponement over `ℕ`, together with a negative witness showing
that `StepCbSGCVal` cannot fire inside the argument of a non-answer explicit substitution
(whereas `StepWeakGCVal` can). -/
theorem exists_cbsSeq_linear_postponement_witness :
    let id₀ : Term ℕ := .lam 0 (.var 0)
    let id₁ : Term ℕ := .lam 1 (.var 1)
    let id₂ : Term ℕ := .lam 2 (.var 2)
    let t : Term ℕ := .app (.esub id₀ 3 id₁) id₂
    let t'' : Term ℕ := .esub (.var 0) 0 id₂
    let blocked : Term ℕ := .esub (.var 0) 0 (.esub id₁ 3 id₂)
    (∃ d : CbSSeq t t'',
      d.countLabel (fun l => l ≠ .gcv) = 1 ∧ d.countLabel (· = .gcv) = 1 ∧
      ∃ m, Relation.RelPow StepCbSNonGC 1 t m ∧ Relation.RelPow StepCbSGCVal 1 m t'') ∧
    StepWeakGCVal blocked (.esub (.var 0) 0 id₁) ∧ ¬ ∃ s, StepCbSGCVal blocked s := by
  dsimp only
  have hid₁ : (Term.lam (1 : ℕ) (.var 1)).IsValue := (Term.isValue_iff _).mpr ⟨1, .var 1, rfl⟩
  have hid₂ : (Term.lam (2 : ℕ) (.var 2)).IsValue := (Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩
  have hgc₁ : StepCbSGCVal
      (.app (.esub (.lam (0 : ℕ) (.var 0)) 3 (.lam 1 (.var 1))) (.lam 2 (.var 2)))
      (.app (.lam 0 (.var 0)) (.lam 2 (.var 2))) :=
    stepCbSGCVal_iff.mpr (SillyClosure.of_nameClosure (by
      simpa using (NameClosure.of_root (rootGCVal_iff.mpr ⟨.hole, .lam (0 : ℕ) (.var 0),
        .lam 1 (.var 1), 3, hid₁, by simp, by simp, by simp, by simp⟩)).plug
        (.appL .hole (.lam 2 (.var 2)))))
  have hm₁ : StepCbSMult (.app (.lam (0 : ℕ) (.var 0)) (.lam 2 (.var 2)))
      (.esub (.var 0) 0 (.lam 2 (.var 2))) :=
    StepCbSMult.of_root (rootMult_iff.mpr ⟨.hole, 0, .var 0, .lam 2 (.var 2),
      by simp, by simp, by simp⟩)
  let d : CbSSeq (.app (.esub (.lam (0 : ℕ) (.var 0)) 3 (.lam 1 (.var 1))) (.lam 2 (.var 2)))
      (.esub (.var 0) 0 (.lam 2 (.var 2))) :=
    .cons (l := .gcv) ((stepCbSLabeled_gcv _ _).mpr hgc₁)
      (.cons (l := .mult) ((stepCbSLabeled_mult _ _).mpr hm₁) (.nil _))
  have hc1 : d.countLabel (fun l => l ≠ .gcv) = 1 := by simp [d]
  have hc2 : d.countLabel (· = .gcv) = 1 := by simp [d]
  rcases gc_postponement_cbs d with ⟨m, hngc, hgc⟩; rw [hc1] at hngc; rw [hc2] at hgc
  have hweak : StepWeakGCVal (.esub (.var (0 : ℕ)) 0 (.esub (.lam 1 (.var 1)) 3 (.lam 2 (.var 2))))
      (.esub (.var 0) 0 (.lam 1 (.var 1))) :=
    stepWeakGCVal_iff.mpr (WeakClosure.esubR (.var 0) 0 (WeakClosure.of_root (rootGCVal_iff.mpr
      ⟨.hole, .lam 1 (.var 1), .lam 2 (.var 2), 3, hid₂, by simp, by simp, by simp, by simp⟩)))
  have hneg : ¬ ∃ s, StepCbSGCVal
      (.esub (.var (0 : ℕ)) 0 (.esub (.lam 1 (.var 1)) 3 (.lam 2 (.var 2)))) s := by
    rintro ⟨s, hs⟩
    rcases (SillyClosure.esub_iff (fun π _ _ hr => hr.perm π)
      (fun _ _ hr => hr.fv_subset)).mp (stepCbSGCVal_iff.mp hs) with
      hr | ⟨t₁, ht₁, _⟩ | ⟨ha, _, _, _⟩
    · rcases rootGCVal_esub_inv ∅ hr with ⟨_, _, _, h0, _, _, _⟩; exact h0 (by simp)
    · exact WeakClosure.not_var rootGCVal_not_var 0 t₁ ht₁.weakClosure
    · exact SillyCtx.plug_var_not_isAnswer (Y := SillyCtx.ofAux .hole) (x := (0 : ℕ))
        (by simp) (by simpa using ha)
  exact ⟨⟨d, hc1, hc2, m, hngc, hgc⟩, hweak, hneg⟩

end

end LinearSubstitutionCalculus
