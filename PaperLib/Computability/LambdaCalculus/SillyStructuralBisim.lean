module

public import PaperLib.Computability.LambdaCalculus.SillyStructuralReduction
public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus
public import PaperLib.Computability.LambdaCalculus.WeakSillyConfluence

/-!
# Strong Bisimulation for Structural Reductions of the Weak Silly Calculus

This module proves that the applicative structural reduction `StredApp` (`→_{@l}*`), the answer
structural reduction `StredAns` (`→_{ans}?`), their sequential composition `Stred`
(`→_{@l}* · →_{ans}?`), and its reflexive-transitive closure `StredStar` (`→_{str}*`) are strong
bisimulations with respect to weak multiplicative reduction (`StepWeakMult`), weak exponential
reduction (`StepWeakExp`), and their union (`StepWeakNonGC`), using standard Lean axioms:

1. **Strong bisimulation for `StredApp`**: `StredApp.bisim_stepWeakMult_left`,
   `StredApp.bisim_stepWeakMult_right`, `StredApp.bisim_stepWeakExp_left`,
   `StredApp.bisim_stepWeakExp_right`, and packaged `Relation.IsStrongBisimulation` witnesses.
2. **Strong bisimulation for `StredAns`**: `StredAns.bisim_stepWeakMult_left`,
   `StredAns.bisim_stepWeakMult_right`, `StredAns.bisim_stepWeakExp_left`,
   `StredAns.bisim_stepWeakExp_right`, and packaged `Relation.IsStrongBisimulation` witnesses.
3. **Combined bisimulation, postponement, and answer invariance**: `Stred` and `StredStar` strong
   bisimulations for `StepWeakMult`, `StepWeakExp`, and `StepWeakNonGC`, exact-length `RelPow` and
   `ReflTransGen` postponement of `StredStar` over `StepWeakNonGC`, and `StredStar.isAnswer_iff`.
4. **Non-vacuity witnesses**: concrete commuting diagrams on `V = ℕ`.
-/

public section

namespace LinearSubstitutionCalculus

universe u

section Helpers

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem wm_root {r r' : Term V} (h : RootMult r r') : StepWeakMult r r' :=
  stepWeakMult_iff.mpr (WeakClosure.of_root h)

private theorem wm_appL {t t' : Term V} (u : Term V) (h : StepWeakMult t t') :
    StepWeakMult (.app t u) (.app t' u) := stepWeakMult_iff.mpr ((stepWeakMult_iff.mp h).appL u)

private theorem wm_appR (t : Term V) {u u' : Term V} (h : StepWeakMult u u') :
    StepWeakMult (.app t u) (.app t u') := stepWeakMult_iff.mpr ((stepWeakMult_iff.mp h).appR t)

private theorem wm_esubL {t t' : Term V} (x : V) (u : Term V) (h : StepWeakMult t t') :
    StepWeakMult (.esub t x u) (.esub t' x u) :=
  stepWeakMult_iff.mpr ((stepWeakMult_iff.mp h).esubL x u)

private theorem wm_esubR (t : Term V) (x : V) {u u' : Term V} (h : StepWeakMult u u') :
    StepWeakMult (.esub t x u) (.esub t x u') :=
  stepWeakMult_iff.mpr ((stepWeakMult_iff.mp h).esubR t x)

private theorem we_root {r r' : Term V} (h : RootExp (fun _ => True) r r') : StepWeakExp r r' :=
  stepWeakExp_iff.mpr (WeakClosure.of_root h)

private theorem we_appL {t t' : Term V} (u : Term V) (h : StepWeakExp t t') :
    StepWeakExp (.app t u) (.app t' u) := stepWeakExp_iff.mpr ((stepWeakExp_iff.mp h).appL u)

private theorem we_appR (t : Term V) {u u' : Term V} (h : StepWeakExp u u') :
    StepWeakExp (.app t u) (.app t u') := stepWeakExp_iff.mpr ((stepWeakExp_iff.mp h).appR t)

private theorem we_esubL {t t' : Term V} (x : V) (u : Term V) (h : StepWeakExp t t') :
    StepWeakExp (.esub t x u) (.esub t' x u) :=
  stepWeakExp_iff.mpr ((stepWeakExp_iff.mp h).esubL x u)

private theorem we_esubR (t : Term V) (x : V) {u u' : Term V} (h : StepWeakExp u u') :
    StepWeakExp (.esub t x u) (.esub t x u') :=
  stepWeakExp_iff.mpr ((stepWeakExp_iff.mp h).esubR t x)

private theorem sa_root {t u s : Term V} {x : V} (hxs : x ∉ s.fv) :
    StepStredApp (.app (.esub t x u) s) (.esub (.app t s) x u) :=
  StepStredApp.of_root (rootStredApp_iff.mpr ⟨t, u, s, x, hxs, rfl, rfl⟩)

private theorem sn_root {a t u : Term V} {x y : V} (ha : IsAnswer a) (hya : y ∉ a.fv) :
    StepStredAns (.esub a x (.esub t y u)) (.esub (.esub a x t) y u) :=
  StepStredAns.of_root (rootStredAns_iff.mpr ⟨a, t, u, x, y, ha, hya, rfl, rfl⟩)

private theorem esub_eq_esub_replace_rhs {t₁ t₂ u₁ u₂ : Term V} {x₁ x₂ : V}
    (h : Term.esub t₁ x₁ u₁ = Term.esub t₂ x₂ u₂) (w : Term V) :
    Term.esub t₁ x₁ w = Term.esub t₂ x₂ w :=
  Term.esub_eq_esub_iff.mpr ⟨rfl, (Term.esub_eq_esub_iff.mp h).2⟩

private theorem esub_eq_swap_fresh {t₁ t₂ u₁ u₂ : Term V} {x₁ x₂ z : V}
    (h : Term.esub t₁ x₁ u₁ = Term.esub t₂ x₂ u₂) (hz₁ : z ∉ t₁.fv) (hz₂ : z ∉ t₂.fv) :
    t₁.swapVar x₁ z = t₂.swapVar x₂ z := by
  have h1 : Term.esub (t₁.swapVar x₁ z) z u₁ = Term.esub (t₂.swapVar x₂ z) z u₂ := by
    rw [← Term.esub_eq_esub_swap (Or.inr hz₁), h, Term.esub_eq_esub_swap (Or.inr hz₂)]
  rcases (Term.esub_eq_esub_iff.mp h1).2 with ⟨_, heq⟩ | ⟨hne, _, _⟩
  · exact heq
  · exact False.elim (hne rfl)

private theorem esub_eq_swap_plug_var {t u₁ u₂ : Term V} {W : WeakCtx V} {x y z : V}
    (h : Term.esub t x u₁ = Term.esub (W.plug (.var y)) y u₂)
    (hzt : z ∉ t.fv) (hzWy : z ∉ (W.plug (.var y)).fv) :
    t.swapVar x z = (W.swapVar y z).plug (.var z) := by
  have hzsw : (Term.var y).swapVar y z = .var z := by rw [Term.swapVar_var, Equiv.swap_apply_left]
  conv_rhs => rw [← hzsw, WeakCtx.plug_swapVar]
  exact esub_eq_swap_fresh h hzt hzWy

private theorem esub_weakCtx_plug_swap {W : WeakCtx V} {u : Term V} {y z : V}
    (hyu : y ∉ u.fv) (hzu : z ∉ u.fv) (hzW : z ∉ W.fv) :
    Term.esub (W.plug u) y u = Term.esub ((W.swapVar y z).plug u) z u := by
  conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv hyu hzu, WeakCtx.plug_swapVar]
  exact Term.esub_eq_esub_swap (Or.inr fun hm =>
    (Finset.mem_union.mp (WeakCtx.fv_plug_subset W u hm)).elim hzu hzW)

private theorem esub_swap_outer_fresh {a s : Term V} {x y z : V} (hya : y ∉ a.fv) (hza : z ∉ a.fv) :
    Term.esub (a.swapVar y z) (Equiv.swap y z x) s = Term.esub a x s := by
  by_cases hxy : x = y
  · subst hxy; rw [Equiv.swap_apply_left]; exact (Term.esub_eq_esub_swap (Or.inr hza)).symm
  · by_cases hxz : x = z
    · subst hxz; rw [Equiv.swap_apply_right, Term.swapVar_comm]
      exact (Term.esub_eq_esub_swap (Or.inr hya)).symm
    · rw [Equiv.swap_apply_of_ne_of_ne hxy hxz, Term.swapVar_eq_self_of_notMem_fv hya hza]

omit [Infinite V] in
private theorem notMem_image_swap {S : Finset V} {x y z : V}
    (hx : x ∉ S) (hxy : x ≠ y) (hxz : x ≠ z) : x ∉ S.image (Equiv.swap y z) := by
  intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwx⟩
  have hwy : w ≠ y := fun h => hxz (hwx.symm.trans (by rw [h, Equiv.swap_apply_left]))
  have hwz : w ≠ z := fun h => hxy (hwx.symm.trans (by rw [h, Equiv.swap_apply_right]))
  rw [Equiv.swap_apply_of_ne_of_ne hwy hwz] at hwx; exact hx (hwx ▸ hw)

omit [Infinite V] in
private theorem disjoint_image_swap {S₁ S₂ : Finset V} {x y : V}
    (h : Disjoint S₁ S₂) (hx : x ∉ S₂) (hy : y ∉ S₂) :
    Disjoint (S₁.image (Equiv.swap x y)) S₂ := by
  rw [Finset.disjoint_left]; intro w hw hw₂; rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
  have hzx : z ≠ x := fun h => by subst h; rw [Equiv.swap_apply_left] at hw₂; exact hy hw₂
  have hzy : z ≠ y := fun h => by subst h; rw [Equiv.swap_apply_right] at hw₂; exact hx hw₂
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hw₂; exact Finset.disjoint_left.mp h hz hw₂

omit [Infinite V] in
private theorem weakCtx_swapVar_capturedVars {W : WeakCtx V} {y z : V} {U : Finset V}
    (hyW : y ∉ W.capturedVars) (hdW : Disjoint (insert y W.capturedVars) U) (hzU : z ∉ U) :
    z ∉ (W.swapVar y z).capturedVars ∧ Disjoint (insert z (W.swapVar y z).capturedVars) U := by
  rw [Finset.disjoint_insert_left] at hdW
  refine ⟨?_, ?_⟩
  · rw [WeakCtx.capturedVars_swapVar]; intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwz⟩
    exact hyW (((Equiv.swap y z).injective (hwz.trans (Equiv.swap_apply_left y z).symm)) ▸ hw)
  · rw [Finset.disjoint_insert_left, WeakCtx.capturedVars_swapVar]
    exact ⟨hzU, disjoint_image_swap hdW.2 hdW.1 hzU⟩

private theorem stepWeakMult_app_iff {t u t' : Term V} :
    StepWeakMult (.app t u) t' ↔ RootMult (.app t u) t' ∨
      (∃ t₁, StepWeakMult t t₁ ∧ t' = .app t₁ u) ∨ (∃ u₁, StepWeakMult u u₁ ∧ t' = .app t u₁) := by
  simpa only [stepWeakMult_iff] using (WeakClosure.app_iff (R := RootMult))

private theorem stepWeakMult_esub_iff {t u t' : Term V} {x : V} :
    StepWeakMult (.esub t x u) t' ↔
      (∃ t₁, StepWeakMult t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakMult u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakMult_iff, WeakClosure.esub_iff (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakMult_iff]
  refine ⟨fun h => h.elim (fun hr => ?_) id, Or.inr⟩
  rcases rootMult_iff.mp hr with ⟨_, _, _, _, _, he, _⟩
  exact absurd he (Term.esub_ne_app _ _ _ _ _)

private theorem stepWeakExp_app_iff {t u t' : Term V} :
    StepWeakExp (.app t u) t' ↔
      (∃ t₁, StepWeakExp t t₁ ∧ t' = .app t₁ u) ∨ (∃ u₁, StepWeakExp u u₁ ∧ t' = .app t u₁) := by
  rw [stepWeakExp_iff, WeakClosure.app_iff]; simp only [stepWeakExp_iff]
  refine ⟨fun h => h.elim (fun hr => ?_) id, Or.inr⟩
  rcases rootExp_iff.mp hr with ⟨_, _, _, _, _, _, he, _⟩
  exact absurd he (Term.app_ne_esub _ _ _ _ _)

private theorem stepWeakExp_esub_iff {t u t' : Term V} {x : V} :
    StepWeakExp (.esub t x u) t' ↔ RootExp (fun _ => True) (.esub t x u) t' ∨
      (∃ t₁, StepWeakExp t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, StepWeakExp u u₁ ∧ t' = .esub t x u₁) := by
  rw [stepWeakExp_iff,
    WeakClosure.esub_iff (fun π _ _ h => h.perm π fun _ _ => trivial) (fun _ _ h => h.fv_subset)]
  simp only [stepWeakExp_iff]

private theorem stepStredApp_flip_iff {a b : Term V} :
    StepStredApp a b ↔ WeakClosure (fun r' r => RootStredApp r r') b a := by
  rw [stepStredApp_iff, weakClosure_iff, weakClosure_iff]
  exact ⟨fun ⟨W, r, r', hr, ha, hb⟩ => ⟨W, r', r, hr, hb, ha⟩,
         fun ⟨W, r', r, hr, hb, ha⟩ => ⟨W, r, r', hr, ha, hb⟩⟩

private theorem rootStredApp_bwd_esub {a p u : Term V} {x : V}
    (h : RootStredApp a (.esub p x u)) :
    ∃ (t s : Term V), x ∉ s.fv ∧ p = .app t s ∧ a = .app (.esub t x u) s := by
  rcases rootStredApp_iff.mp h with ⟨t₀, u₀, s, y, hys, rfl, heq⟩
  rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, hp⟩ | ⟨_, hxts, hp⟩⟩
  · exact ⟨t₀, s, hys, hp, rfl⟩
  · simp only [Term.fv_app, Finset.mem_union, not_or] at hxts
    rw [Term.swapVar_app, Term.swapVar_eq_self_of_notMem_fv hys hxts.2] at hp
    exact ⟨t₀.swapVar y x, s, hxts.2, hp, by rw [Term.esub_eq_esub_swap (Or.inr hxts.1)]⟩

private theorem rootStredAns_bwd_esub {a p u : Term V} {y : V}
    (h : RootStredAns a (.esub p y u)) :
    ∃ (ans t : Term V) (x : V),
      IsAnswer ans ∧ y ∉ ans.fv ∧ p = .esub ans x t ∧ a = .esub ans x (.esub t y u) := by
  rcases rootStredAns_iff.mp h with ⟨ans₀, t₀, u₀, x₀, y₀, hans₀, hy₀, rfl, heq⟩
  rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, hp⟩ | ⟨_, hyat, hp⟩⟩
  · exact ⟨ans₀, t₀, x₀, hans₀, hy₀, hp, rfl⟩
  · simp only [Term.fv_esub, Finset.mem_union, not_or] at hyat
    let ans := ans₀.swapVar y₀ y; let t := t₀.swapVar y₀ y; let x := Equiv.swap y₀ y x₀
    have hyans : y ∉ ans.fv := by
      dsimp only [ans]; rw [Term.swapVar_apply, Term.fv_perm]
      intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwy⟩
      exact hy₀ (((Equiv.swap y₀ y).injective (hwy.trans (Equiv.swap_apply_left y₀ y).symm)) ▸ hw)
    rw [Term.swapVar_esub] at hp
    have htu : Term.esub t₀ y₀ u = Term.esub t y u := Term.esub_eq_esub_swap (Or.inr hyat.2)
    have ha' : Term.esub ans₀ x₀ (Term.esub t y u) = Term.esub ans x (Term.esub t y u) := by
      by_cases hx₀y : x₀ = y
      · subst hx₀y; rw [show x = y₀ from Equiv.swap_apply_right y₀ x₀]
        simpa only [ans, Term.swapVar_comm] using
          (Term.esub_eq_esub_swap (t := ans₀) (x := x₀) (y := y₀) (u := Term.esub t x₀ u)
            (Or.inr hy₀))
      · exact (esub_swap_outer_fresh hy₀ (fun hm =>
          hyat.1 (Finset.mem_erase.mpr ⟨Ne.symm hx₀y, hm⟩))).symm
    exact ⟨ans, t, x, hans₀.swapVar y₀ y, hyans, hp, by rw [htu, ha']⟩

private theorem subClosure_esub_iff {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t u t' : Term V} {x : V} :
    SubClosure R (.esub t x u) t' ↔
      R (.esub t x u) t' ∨ ∃ t₁, SubClosure R t t₁ ∧ t' = .esub t₁ x u := by
  constructor
  · intro h; rcases subClosure_iff.mp h with ⟨L, r, r', hr, heq, rfl⟩
    cases L with
    | hole => simp only [SubCtx.plug_hole] at heq ⊢; exact Or.inl (heq ▸ hr)
    | esub L₁ y v =>
      simp only [SubCtx.plug_esub] at heq ⊢
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hxL, rfl⟩⟩
      · exact Or.inr ⟨L₁.plug r', subClosure_iff.mpr ⟨L₁, r, r', hr, rfl, rfl⟩, rfl⟩
      · have hsub : SubClosure R (L₁.plug r) (L₁.plug r') :=
          subClosure_iff.mpr ⟨L₁, r, r', hr, rfl, rfl⟩
        exact Or.inr ⟨(L₁.plug r').swapVar y x,
          by simpa only [Term.swapVar_apply] using hsub.perm hperm (Equiv.swap y x),
          Term.esub_eq_esub_swap (Or.inr fun hm => hxL (hsub.fv_subset hfv hm))⟩
  · rintro (h | ⟨_, h, rfl⟩)
    · exact SubClosure.of_root h
    · exact h.esub x u

private theorem stepStredAns_flip_iff {a b : Term V} :
    StepStredAns a b ↔ SubClosure (fun r' r => RootStredAns r r') b a := by
  rw [stepStredAns_iff, subClosure_iff, subClosure_iff]
  exact ⟨fun ⟨L, r, r', hr, ha, hb⟩ => ⟨L, r', r, hr, hb, ha⟩,
         fun ⟨L, r', r, hr, hb, ha⟩ => ⟨L, r, r', hr, ha, hb⟩⟩

private theorem weakCtx_esubL_swap_var {W₂ : WeakCtx V} {t w : Term V} {x y y₀ z : V} {U : Finset V}
    (hxy₀ : x ≠ y₀) (hxW₂ : x ∉ W₂.capturedVars) (hy₀U : y₀ ∉ U) (hdW₂ : Disjoint W₂.capturedVars U)
    (hzx : z ≠ x) (hzU : z ∉ U) (hzt : z ∉ t.fv) (hzW₂x : z ∉ (W₂.plug (.var x)).fv)
    (hW₁ : Term.esub (W₂.plug (.var x)) y₀ w = Term.esub t y w) :
    (W₂.swapVar y₀ z).plug (.var x) = t.swapVar y z ∧
      x ∉ (W₂.swapVar y₀ z).capturedVars ∧ Disjoint (W₂.swapVar y₀ z).capturedVars U := by
  refine ⟨?_, by rw [WeakCtx.capturedVars_swapVar]; exact notMem_image_swap hxW₂ hxy₀ (Ne.symm hzx),
    by rw [WeakCtx.capturedVars_swapVar]; exact disjoint_image_swap hdW₂ hy₀U hzU⟩
  have h1 := esub_eq_swap_fresh hW₁ hzW₂x hzt
  have hxsw : (Term.var x).swapVar y₀ z = .var x := by
    rw [Term.swapVar_var, Equiv.swap_apply_of_ne_of_ne hxy₀ (Ne.symm hzx)]
  conv_lhs => rw [← hxsw, WeakCtx.plug_swapVar]
  exact h1

private theorem isAnswer_not_stepWeakMult {a a' : Term V} (ha : IsAnswer a) :
    ¬ StepWeakMult a a' := fun h =>
  ((isNormalForm_stepWeakNonGC_iff_isAnswer ha.ofv_eq_empty).mpr ha) a'
    (stepWeakNonGC_iff.mpr (Or.inl h))

private theorem isAnswer_not_stepWeakExp {a a' : Term V} (ha : IsAnswer a) :
    ¬ StepWeakExp a a' := fun h =>
  ((isNormalForm_stepWeakNonGC_iff_isAnswer ha.ofv_eq_empty).mpr ha) a'
    (stepWeakNonGC_iff.mpr (Or.inr h))

private theorem isAnswer_not_weakCtx_var {a : Term V} (ha : IsAnswer a) (W : WeakCtx V)
    {x : V} (hxW : x ∉ W.capturedVars) : a ≠ W.plug (.var x) := by
  intro heq
  have hx : x ∈ a.ofv := by
    rw [heq]; exact WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp) hxW
  rw [ha.ofv_eq_empty] at hx; exact Finset.notMem_empty x hx

private theorem esubL_rootExp_bisim {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) a b, R a b → R (a.perm π) (b.perm π))
    (hplug : ∀ (W : WeakCtx V) (x : V) (U : Finset V) (b : Term V),
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U → R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U → R (W.plug u) (W'.plug u))
    (hesub : ∀ {a b : Term V} (x : V) (u : Term V), R a b → R (.esub a x u) (.esub b x u))
    {a b u t' : Term V} {x : V} (hab : R a b)
    (hre : RootExp (fun _ => True) (.esub a x u) t') :
    ∃ t₂', StepWeakExp (.esub b x u) t₂' ∧ R t' t₂' := by
  rcases rootExp_iff.mp hre with ⟨V₀, y, u', _, hyV₀, hdV₀, heq, rfl⟩
  have hu : u = u' := (Term.esub_eq_esub_iff.mp heq).1; subst hu
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
    (insert x (insert y (u.fv ∪ a.fv ∪ b.fv ∪ (V₀.plug (.var y)).fv ∪ V₀.fv)))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
  rcases hz with ⟨_, _, ⟨⟨⟨⟨hzu, hza⟩, hzb⟩, hzVy⟩, hzV₀⟩⟩
  have hVsw := weakCtx_swapVar_capturedVars hyV₀ hdV₀ hzu
  have hst : R ((V₀.swapVar y z).plug (.var z)) (b.swapVar x z) :=
    (esub_eq_swap_plug_var heq hza hzVy) ▸
      (by simpa only [Term.swapVar_apply] using hperm (Equiv.swap x z) a b hab)
  rcases hplug (V₀.swapVar y z) z u.fv (b.swapVar x z) hVsw.1 hVsw.2 hst with
    ⟨V', hzV', hdV', hb', hVstep⟩
  have hyu : y ∉ u.fv := Finset.disjoint_left.mp hdV₀ (Finset.mem_insert_self _ _)
  refine ⟨.esub (V'.plug u) z u, ?_, ?_⟩
  · have hren : Term.esub b x u = Term.esub (V'.plug (.var z)) z u := by
      rw [← hb']; exact Term.esub_eq_esub_swap (Or.inr hzb)
    rw [hren]; exact we_root (rootExp_iff.mpr ⟨V', z, u, trivial, hzV', hdV', rfl, rfl⟩)
  · rw [esub_weakCtx_plug_swap hyu hzu hzV₀]; exact hesub z u (hVstep u (Finset.Subset.refl _))

omit [Infinite V] in
private theorem rtg_mono {R₁ R₂ : Term V → Term V → Prop}
    (h : ∀ a b, R₁ a b → R₂ a b) {a b : Term V} (hab : Relation.ReflTransGen R₁ a b) :
    Relation.ReflTransGen R₂ a b := by
  induction hab with | refl => exact .refl | tail _ hbc ih => exact ih.tail (h _ _ hbc)

omit [Infinite V] in
private theorem reflTransGen_flip {S : Term V → Term V → Prop} {a b : Term V}
    (h : Relation.ReflTransGen (fun y x => S x y) b a) : Relation.ReflTransGen S a b := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact .head hbc ih

omit [Infinite V] in
private theorem reflTransGen_bisim_left {S R : Term V → Term V → Prop}
    (hstep : ∀ a b a', S a b → R a a' → ∃ b', R b b' ∧ Relation.ReflTransGen S a' b')
    {t₁ t₂ t₁' : Term V} (hs : Relation.ReflTransGen S t₁ t₂) (hr : R t₁ t₁') :
    ∃ t₂', R t₂ t₂' ∧ Relation.ReflTransGen S t₁' t₂' := by
  induction hs generalizing t₁' with
  | refl => exact ⟨t₁', hr, .refl⟩
  | tail _ hbc ih =>
    rcases ih hr with ⟨m', hm', hs₁⟩; rcases hstep _ _ _ hbc hm' with ⟨t₂', ht₂', hs₂⟩
    exact ⟨t₂', ht₂', hs₁.trans hs₂⟩

omit [Infinite V] in
private theorem reflTransGen_bisim_right {S R : Term V → Term V → Prop}
    (hstep : ∀ a b b', S a b → R b b' → ∃ a', R a a' ∧ Relation.ReflTransGen S a' b')
    {t₁ t₂ t₂' : Term V} (hs : Relation.ReflTransGen S t₁ t₂) (hr : R t₂ t₂') :
    ∃ t₁', R t₁ t₁' ∧ Relation.ReflTransGen S t₁' t₂' := by
  induction hs generalizing t₂' with
  | refl => exact ⟨t₂', hr, .refl⟩
  | tail _ hbc ih =>
    rcases hstep _ _ _ hbc hr with ⟨m', hm', hs₂⟩; rcases ih hm' with ⟨t₁', ht₁', hs₁⟩
    exact ⟨t₁', ht₁', hs₁.trans hs₂⟩

omit [Infinite V] in
private theorem weakClosure_plug_rtg {R : Term V → Term V → Prop} (W : WeakCtx V)
    {a b : Term V} (h : Relation.ReflTransGen (WeakClosure R) a b) :
    Relation.ReflTransGen (WeakClosure R) (W.plug a) (W.plug b) := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (hbc.plug W)

private theorem weakClosure_fv_eq {R : Term V → Term V → Prop}
    (hfv : ∀ r r', R r r' → r'.fv = r.fv) {a b : Term V} (h : WeakClosure R a b) : b.fv = a.fv := by
  rcases weakClosure_iff.mp h with ⟨W, r, r', hr, rfl, rfl⟩
  exact Finset.Subset.antisymm
    (WeakClosure.fv_subset (fun _ _ h => (hfv _ _ h).subset)
      (weakClosure_iff.mpr ⟨W, r, r', hr, rfl, rfl⟩))
    (WeakClosure.fv_subset (R := fun y x => R x y) (fun _ _ h => (hfv _ _ h).symm.subset)
      (weakClosure_iff.mpr ⟨W, r', r, hr, rfl, rfl⟩))

private theorem weakClosure_bisim_stepWeakMult {R : Term V → Term V → Prop}
    (hfv : ∀ r r', R r r' → r'.fv = r.fv)
    (hroot : ∀ r₁ r₂ t₁', R r₁ r₂ → StepWeakMult r₁ t₁' →
      ∃ t₂', StepWeakMult r₂ t₂' ∧ Relation.ReflTransGen (WeakClosure R) t₁' t₂')
    (hlam : ∀ (L : SubCtx V) (x : V) (b t' : Term V), WeakClosure R (L.plug (.lam x b)) t' →
      ∃ L' : SubCtx V, L'.capturedVars = L.capturedVars ∧ t' = L'.plug (.lam x b) ∧
        ∀ s, WeakClosure R (L.plug s) (L'.plug s))
    {t₁ t₂ t₁' : Term V} (hs : WeakClosure R t₁ t₂) (hm : StepWeakMult t₁ t₁') :
    ∃ t₂', StepWeakMult t₂ t₂' ∧ Relation.ReflTransGen (WeakClosure R) t₁' t₂' := by
  rw [weakClosure_iff] at hs; rcases hs with ⟨W, r, r', hr, rfl, rfl⟩
  induction W generalizing t₁' with
  | hole => simp only [WeakCtx.plug_hole] at hm ⊢; exact hroot r r' t₁' hr hm
  | appL W₁ s ih =>
    simp only [WeakCtx.plug_appL] at hm ⊢
    rcases stepWeakMult_app_iff.mp hm with hrm | ⟨_, ha₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
    · rcases rootMult_iff.mp hrm with ⟨L, z, b, _, hdisj, heq, rfl⟩
      rcases Term.app_inj.mp heq with ⟨hL, rfl⟩
      rcases hlam L z b (W₁.plug r') (hL ▸ weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩) with
        ⟨L', hcap, hW₁', hLs⟩
      exact ⟨L'.plug (.esub b z s), wm_root (rootMult_iff.mpr
        ⟨L', z, b, s, hcap ▸ hdisj, by rw [hW₁'], rfl⟩), .single (hLs (.esub b z s))⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩
      exact ⟨.app b₁ s, wm_appL s hb₁, by simpa using weakClosure_plug_rtg (.appL .hole s) hst⟩
    · exact ⟨_, wm_appR (W₁.plug r') hs₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).appL s₁)⟩
  | appR s W₁ ih =>
    simp only [WeakCtx.plug_appR] at hm ⊢
    rcases stepWeakMult_app_iff.mp hm with hrm | ⟨s₁, hs₁, rfl⟩ | ⟨_, ha₁, rfl⟩
    · rcases rootMult_iff.mp hrm with ⟨L, z, b, u', hdisj, heq, rfl⟩
      rcases Term.app_inj.mp heq with ⟨rfl, hu'⟩
      have hst : WeakClosure R u' (W₁.plug r') :=
        hu' ▸ weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩
      exact ⟨L.plug (.esub b z (W₁.plug r')), wm_root (rootMult_iff.mpr
        ⟨L, z, b, W₁.plug r', (weakClosure_fv_eq hfv hst) ▸ hdisj, rfl, rfl⟩),
        .single (by simpa using (hst.esubR b z).plug L.toWeakCtx)⟩
    · exact ⟨_, wm_appL (W₁.plug r') hs₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).appR s₁)⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩
      exact ⟨.app s b₁, wm_appR s hb₁, by simpa using weakClosure_plug_rtg (.appR s .hole) hst⟩
  | esubL W₁ x u ih =>
    simp only [WeakCtx.plug_esubL] at hm ⊢
    rcases stepWeakMult_esub_iff.mp hm with ⟨_, ha₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩; exact ⟨.esub b₁ x u, wm_esubL x u hb₁,
        by simpa using weakClosure_plug_rtg (.esubL .hole x u) hst⟩
    · exact ⟨_, wm_esubR (W₁.plug r') x hu₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).esubL x u₁)⟩
  | esubR s x W₁ ih =>
    simp only [WeakCtx.plug_esubR] at hm ⊢
    rcases stepWeakMult_esub_iff.mp hm with ⟨s₁, hs₁, rfl⟩ | ⟨_, ha₁, rfl⟩
    · exact ⟨_, wm_esubL x (W₁.plug r') hs₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).esubR s₁ x)⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩; exact ⟨.esub s x b₁, wm_esubR s x hb₁,
        by simpa using weakClosure_plug_rtg (.esubR s x .hole) hst⟩

private theorem weakClosure_bisim_stepWeakExp {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv = r.fv)
    (hroot : ∀ r₁ r₂ t₁', R r₁ r₂ → StepWeakExp r₁ t₁' →
      ∃ t₂', StepWeakExp r₂ t₂' ∧ Relation.ReflTransGen (WeakClosure R) t₁' t₂')
    (hplug : ∀ (W : WeakCtx V) (x : V) (U : Finset V) (b : Term V),
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U →
        WeakClosure R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U → WeakClosure R (W.plug u) (W'.plug u))
    {t₁ t₂ t₁' : Term V} (hs : WeakClosure R t₁ t₂) (he : StepWeakExp t₁ t₁') :
    ∃ t₂', StepWeakExp t₂ t₂' ∧ Relation.ReflTransGen (WeakClosure R) t₁' t₂' := by
  rw [weakClosure_iff] at hs; rcases hs with ⟨W, r, r', hr, rfl, rfl⟩
  induction W generalizing t₁' with
  | hole => simp only [WeakCtx.plug_hole] at he ⊢; exact hroot r r' t₁' hr he
  | appL W₁ s ih =>
    simp only [WeakCtx.plug_appL] at he ⊢
    rcases stepWeakExp_app_iff.mp he with ⟨_, ha₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩
      exact ⟨.app b₁ s, we_appL s hb₁, by simpa using weakClosure_plug_rtg (.appL .hole s) hst⟩
    · exact ⟨_, we_appR (W₁.plug r') hs₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).appL s₁)⟩
  | appR s W₁ ih =>
    simp only [WeakCtx.plug_appR] at he ⊢
    rcases stepWeakExp_app_iff.mp he with ⟨s₁, hs₁, rfl⟩ | ⟨_, ha₁, rfl⟩
    · exact ⟨_, we_appL (W₁.plug r') hs₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).appR s₁)⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩
      exact ⟨.app s b₁, we_appR s hb₁, by simpa using weakClosure_plug_rtg (.appR s .hole) hst⟩
  | esubL W₁ x u ih =>
    simp only [WeakCtx.plug_esubL] at he ⊢
    rcases stepWeakExp_esub_iff.mp he with hre | ⟨_, ha₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · rcases esubL_rootExp_bisim (fun π _ _ h => h.perm hperm π) hplug
        (fun x u h => h.esubL x u) (weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩) hre with
        ⟨t₂', ht₂', hst⟩
      exact ⟨t₂', ht₂', .single hst⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩; exact ⟨.esub b₁ x u, we_esubL x u hb₁,
        by simpa using weakClosure_plug_rtg (.esubL .hole x u) hst⟩
    · exact ⟨_, we_esubR (W₁.plug r') x hu₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).esubL x u₁)⟩
  | esubR s x W₁ ih =>
    simp only [WeakCtx.plug_esubR] at he ⊢
    rcases stepWeakExp_esub_iff.mp he with hre | ⟨s₁, hs₁, rfl⟩ | ⟨_, ha₁, rfl⟩
    · rcases rootExp_iff.mp hre with ⟨V₀, y, u', _, hyV₀, hdV₀, heq, rfl⟩
      have hu : W₁.plug r = u' := (Term.esub_eq_esub_iff.mp heq).1; subst hu
      have hst : WeakClosure R (W₁.plug r) (W₁.plug r') :=
        weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩
      refine ⟨.esub (V₀.plug (W₁.plug r')) y (W₁.plug r'), ?_,
        Relation.ReflTransGen.trans (.single (hst.esubR (V₀.plug (W₁.plug r)) y))
          (.single ((hst.plug V₀).esubL y (W₁.plug r')))⟩
      rw [esub_eq_esub_replace_rhs heq (W₁.plug r')]
      exact we_root (rootExp_iff.mpr
        ⟨V₀, y, W₁.plug r', trivial, hyV₀, (weakClosure_fv_eq hfv hst) ▸ hdV₀, rfl, rfl⟩)
    · exact ⟨_, we_esubL x (W₁.plug r') hs₁,
        .single ((weakClosure_iff.mpr ⟨W₁, r, r', hr, rfl, rfl⟩).esubR s₁ x)⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩; exact ⟨.esub s x b₁, we_esubR s x hb₁,
        by simpa using weakClosure_plug_rtg (.esubR s x .hole) hst⟩

private theorem subClosure_bisim_stepWeakMult {R : Term V → Term V → Prop}
    (hroot : ∀ r₁ r₂ t₁', R r₁ r₂ → StepWeakMult r₁ t₁' →
      ∃ t₂', StepWeakMult r₂ t₂' ∧ SubClosure R t₁' t₂')
    {t₁ t₂ t₁' : Term V} (hs : SubClosure R t₁ t₂) (hm : StepWeakMult t₁ t₁') :
    ∃ t₂', StepWeakMult t₂ t₂' ∧ SubClosure R t₁' t₂' := by
  rw [subClosure_iff] at hs; rcases hs with ⟨L, r, r', hr, rfl, rfl⟩
  induction L generalizing t₁' with
  | hole => simp only [SubCtx.plug_hole] at hm ⊢; exact hroot r r' t₁' hr hm
  | esub L₁ z w ih =>
    simp only [SubCtx.plug_esub] at hm ⊢
    rcases stepWeakMult_esub_iff.mp hm with ⟨_, ha₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩; exact ⟨.esub b₁ z w, wm_esubL z w hb₁, hst.esub z w⟩
    · exact ⟨_, wm_esubR (L₁.plug r') z hw₁,
        (subClosure_iff.mpr ⟨L₁, r, r', hr, rfl, rfl⟩).esub z w₁⟩

private theorem subClosure_bisim_stepWeakExp {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hroot : ∀ r₁ r₂ t₁', R r₁ r₂ → StepWeakExp r₁ t₁' →
      ∃ t₂', StepWeakExp r₂ t₂' ∧ SubClosure R t₁' t₂')
    (hplug : ∀ (W : WeakCtx V) (x : V) (U : Finset V) (b : Term V),
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U → SubClosure R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U → SubClosure R (W.plug u) (W'.plug u))
    {t₁ t₂ t₁' : Term V} (hs : SubClosure R t₁ t₂) (he : StepWeakExp t₁ t₁') :
    ∃ t₂', StepWeakExp t₂ t₂' ∧ SubClosure R t₁' t₂' := by
  rw [subClosure_iff] at hs; rcases hs with ⟨L, r, r', hr, rfl, rfl⟩
  induction L generalizing t₁' with
  | hole => simp only [SubCtx.plug_hole] at he ⊢; exact hroot r r' t₁' hr he
  | esub L₁ x u ih =>
    simp only [SubCtx.plug_esub] at he ⊢
    rcases stepWeakExp_esub_iff.mp he with hre | ⟨_, ha₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · exact esubL_rootExp_bisim (fun π _ _ h => h.perm hperm π) hplug
        (fun x u h => h.esub x u) (subClosure_iff.mpr ⟨L₁, r, r', hr, rfl, rfl⟩) hre
    · rcases ih ha₁ with ⟨b₁, hb₁, hst⟩; exact ⟨.esub b₁ x u, we_esubL x u hb₁, hst.esub x u⟩
    · exact ⟨_, we_esubR (L₁.plug r') x hu₁,
        (subClosure_iff.mpr ⟨L₁, r, r', hr, rfl, rfl⟩).esub x u₁⟩

private theorem weakCtx_plug_var_weakClosure {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (hvar : ∀ x r', ¬ R (.var x) r')
    (hroot : ∀ (W : WeakCtx V) (x : V) (U : Finset V) (b : Term V),
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U → R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U → WeakClosure R (W.plug u) (W'.plug u))
    (W : WeakCtx V) : ∀ {x : V} {U : Finset V} {b : Term V},
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U →
      WeakClosure R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U → WeakClosure R (W.plug u) (W'.plug u) := by
  induction W with
  | hole => intro x _ b _ _ h; exact False.elim (WeakClosure.not_var hvar x b (by simpa using h))
  | appL W₁ s ih =>
    intro x U b hxW hdW h; simp only [WeakCtx.capturedVars_appL, WeakCtx.plug_appL] at hxW hdW h
    rcases WeakClosure.app_iff.mp h with hr | ⟨a₁, ha₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
    · exact hroot (.appL W₁ s) x U b (by simpa using hxW) (by simpa using hdW) (by simpa using hr)
    · rcases ih hxW hdW ha₁ with ⟨W₁', hx', hd', rfl, hs⟩
      exact ⟨.appL W₁' s, by simpa using hx', by simpa using hd', by simp,
        fun u hu => by simpa using (hs u hu).appL s⟩
    · exact ⟨.appL W₁ s₁, by simpa using hxW, by simpa using hdW, by simp,
        fun u _ => by simpa using hs₁.appR (W₁.plug u)⟩
  | appR t W₁ ih =>
    intro x U b hxW hdW h; simp only [WeakCtx.capturedVars_appR, WeakCtx.plug_appR] at hxW hdW h
    rcases WeakClosure.app_iff.mp h with hr | ⟨t₁, ht₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩
    · exact hroot (.appR t W₁) x U b (by simpa using hxW) (by simpa using hdW) (by simpa using hr)
    · exact ⟨.appR t₁ W₁, by simpa using hxW, by simpa using hdW, by simp,
        fun u _ => by simpa using ht₁.appL (W₁.plug u)⟩
    · rcases ih hxW hdW ha₁ with ⟨W₁', hx', hd', rfl, hs⟩
      exact ⟨.appR t W₁', by simpa using hx', by simpa using hd', by simp,
        fun u hu => by simpa using (hs u hu).appR t⟩
  | esubL W₁ y w ih =>
    intro x U b hxW hdW h
    simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
      Finset.disjoint_insert_left, WeakCtx.plug_esubL] at hxW hdW h
    rcases (WeakClosure.esub_iff hperm hfv).mp h with hr | ⟨a₁, ha₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
    · exact hroot (.esubL W₁ y w) x U b (by simp [hxW.1, hxW.2])
        (by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hdW.2.2]) (by simpa using hr)
    · rcases ih hxW.2 (by rw [Finset.disjoint_insert_left]; exact ⟨hdW.1, hdW.2.2⟩) ha₁ with
        ⟨W₁', hx', hd', rfl, hs⟩
      rw [Finset.disjoint_insert_left] at hd'
      exact ⟨.esubL W₁' y w, by simp [hxW.1, hx'],
        by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hd'.2], by simp,
        fun u hu => by simpa using (hs u hu).esubL y w⟩
    · exact ⟨.esubL W₁ y w₁, by simp [hxW.1, hxW.2],
        by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hdW.2.2], by simp,
        fun u _ => by simpa using hw₁.esubR (W₁.plug u) y⟩
  | esubR t y W₁ ih =>
    intro x U b hxW hdW h; simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW h
    rcases (WeakClosure.esub_iff hperm hfv).mp h with hr | ⟨t₁, ht₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩
    · exact hroot (.esubR t y W₁) x U b (by simpa using hxW)
        (by simpa using hdW) (by simpa using hr)
    · exact ⟨.esubR t₁ y W₁, by simpa using hxW, by simpa using hdW, by simp,
        fun u _ => by simpa using ht₁.esubL y (W₁.plug u)⟩
    · rcases ih hxW hdW ha₁ with ⟨W₁', hx', hd', rfl, hs⟩
      exact ⟨.esubR t y W₁', by simpa using hx', by simpa using hd', by simp,
        fun u hu => by simpa using (hs u hu).esubR t y⟩

private theorem weakCtx_plug_var_subClosure {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv)
    (hvar : ∀ x r', ¬ R (.var x) r') (happ : ∀ t u r', ¬ R (.app t u) r')
    (hroot : ∀ (W : WeakCtx V) (x : V) (U : Finset V) (b : Term V),
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U → R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ w : Term V, w.fv ⊆ U → SubClosure R (W.plug w) (W'.plug w))
    (W : WeakCtx V) : ∀ {x : V} {U : Finset V} {b : Term V},
      x ∉ W.capturedVars → Disjoint (insert x W.capturedVars) U →
      SubClosure R (W.plug (.var x)) b →
      ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
        b = W'.plug (.var x) ∧ ∀ w : Term V, w.fv ⊆ U → SubClosure R (W.plug w) (W'.plug w) := by
  induction W with
  | hole =>
    intro x _ _ _ _ h; rcases subClosure_iff.mp h with ⟨L, r, r', hr, heq, _⟩
    cases L with
    | hole => rw [WeakCtx.plug_hole,
      SubCtx.plug_hole] at heq; exact False.elim (hvar x r' (heq ▸ hr))
    | esub _ _ _ => simp at heq
  | appL _ _ _ | appR _ _ _ =>
    intro _ _ _ _ _ h; rcases subClosure_iff.mp h with ⟨L, r, r', hr, heq, _⟩
    cases L with
    | hole => simp only [WeakCtx.plug_appL, WeakCtx.plug_appR, SubCtx.plug_hole] at heq
              exact False.elim (happ _ _ r' (heq ▸ hr))
    | esub _ _ _ => simp at heq
  | esubL W₁ y u ih =>
    intro x U b hxW hdW h
    simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
      Finset.disjoint_insert_left, WeakCtx.plug_esubL] at hxW hdW h
    rcases (subClosure_esub_iff hperm hfv).mp h with hr | ⟨a₁, ha₁, rfl⟩
    · exact hroot (.esubL W₁ y u) x U b (by simp [hxW.1, hxW.2])
        (by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hdW.2.2]) (by simpa using hr)
    · rcases ih hxW.2 (by rw [Finset.disjoint_insert_left]; exact ⟨hdW.1, hdW.2.2⟩) ha₁ with
        ⟨W₁', hx', hd', rfl, hs⟩
      rw [Finset.disjoint_insert_left] at hd'
      exact ⟨.esubL W₁' y u, by simp [hxW.1, hx'],
        by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hd'.2], by simp,
        fun w hw => by simpa using (hs w hw).esub y u⟩
  | esubR p y W₁ _ =>
    intro x U b hxW hdW h; simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW h
    rcases (subClosure_esub_iff hperm hfv).mp h with hr | ⟨p₁, hp₁, rfl⟩
    · exact hroot (.esubR p y W₁) x U b (by simpa using hxW)
        (by simpa using hdW) (by simpa using hr)
    · exact ⟨.esubR p₁ y W₁, by simpa using hxW, by simpa using hdW, by simp,
        fun w _ => by simpa using hp₁.esub y (W₁.plug w)⟩

end Helpers

/-! ### 1. Strong Bisimulation for `StredApp` w.r.t. `StepWeakMult` -/

section StredAppMult

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem subCtx_plug_lam_weakClosure {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (hlam : ∀ z c r', ¬ R (.lam z c) r')
    (hesub : ∀ (L₁ : SubCtx V) x b y w r', ¬ R (.esub (L₁.plug (.lam x b)) y w) r')
    (L : SubCtx V) {x : V} {b t' : Term V} (h : WeakClosure R (L.plug (.lam x b)) t') :
    ∃ L' : SubCtx V, L'.capturedVars = L.capturedVars ∧ t' = L'.plug (.lam x b) ∧
      ∀ s : Term V, WeakClosure R (L.plug s) (L'.plug s) := by
  induction L generalizing t' with
  | hole => rw [SubCtx.plug_hole] at h; exact False.elim (WeakClosure.not_lam hlam x b t' h)
  | esub L₁ y w ih =>
    simp only [SubCtx.plug_esub] at h
    rcases (WeakClosure.esub_iff hperm hfv).mp h with hr | ⟨t₁, ht₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
    · exact False.elim (hesub L₁ x b y w t' hr)
    · rcases ih ht₁ with ⟨L₁', hcap, rfl, hstep⟩
      exact ⟨.esub L₁' y w, by simp [hcap], by rw [SubCtx.plug_esub], fun s => by
        rw [SubCtx.plug_esub, SubCtx.plug_esub]; exact (hstep s).esubL y w⟩
    · exact ⟨.esub L₁ y w₁, by simp, by rw [SubCtx.plug_esub], fun s => by
        rw [SubCtx.plug_esub, SubCtx.plug_esub]; exact hw₁.esubR (L₁.plug s) y⟩

private theorem rootStredApp_bisim_stepWeakMult_left {r₁ r₂ t₁' : Term V}
    (hs : RootStredApp r₁ r₂) (hm : StepWeakMult r₁ t₁') :
    ∃ t₂', StepWeakMult r₂ t₂' ∧ StredApp t₁' t₂' := by
  rcases rootStredApp_iff.mp hs with ⟨t, u, s, x, hxs, rfl, rfl⟩
  rcases stepWeakMult_app_iff.mp hm with hrm | ⟨a₁, ha₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
  · rcases rootMult_iff.mp hrm with ⟨L, z, b, s', hdisj, heq, rfl⟩
    rcases Term.app_inj.mp heq with ⟨hL, rfl⟩
    cases L with
    | hole => simp at hL
    | esub L₁ y w =>
      simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left,
        SubCtx.plug_esub] at hdisj hL ⊢
      have hw : u = w := (Term.esub_eq_esub_iff.mp hL).1; subst hw
      rcases (Term.esub_eq_esub_iff.mp hL).2 with ⟨rfl, ht⟩ | ⟨_, hnot, ht⟩
      · exact ⟨.esub (L₁.plug (.esub b z s)) x u,
          wm_esubL x u (wm_root (rootMult_iff.mpr ⟨L₁, z, b, s, hdisj.2, by rw [ht], rfl⟩)),
          StredApp.refl _⟩
      · refine ⟨.esub ((L₁.swapVar y x).plug (.esub (b.swapVar y x)
            (Equiv.swap y x z) s)) x u, ?_, ?_⟩
        · have hL₁s : Disjoint (L₁.swapVar y x).capturedVars s.fv := by
            rw [SubCtx.capturedVars_swapVar]; exact disjoint_image_swap hdisj.2 hdisj.1 hxs
          exact wm_esubL x u (wm_root (rootMult_iff.mpr
            ⟨L₁.swapVar y x, Equiv.swap y x z, b.swapVar y x, s, hL₁s,
              by rw [ht, ← Term.swapVar_lam, SubCtx.plug_swapVar], rfl⟩))
        · have hnot' : x ∉ (L₁.plug (.esub b z s)).fv := fun hmem => by
            have hrm' : RootMult (.app (L₁.plug (.lam z b)) s) (L₁.plug (.esub b z s)) :=
              rootMult_iff.mpr ⟨L₁, z, b, s, hdisj.2, rfl, rfl⟩
            exact (Finset.mem_union.mp (by simpa only [Term.fv_app] using hrm'.fv_subset hmem)).elim
              hnot hxs
          have hplug : (L₁.swapVar y x).plug (.esub (b.swapVar y x) (Equiv.swap y x z) s) =
              (L₁.plug (.esub b z s)).swapVar y x := by
            conv_lhs => rw [← Term.swapVar_eq_self_of_notMem_fv hdisj.1 hxs,
              ← Term.swapVar_esub, SubCtx.plug_swapVar]
          rw [hplug, ← Term.esub_eq_esub_swap (Or.inr hnot')]; exact StredApp.refl _
  · rcases stepWeakMult_esub_iff.mp ha₁ with ⟨t', ht', rfl⟩ | ⟨u', hu', rfl⟩
    · exact ⟨.esub (.app t' s) x u, wm_esubL x u (wm_appL s ht'), StredApp.of_step (sa_root hxs)⟩
    · exact ⟨.esub (.app t s) x u', wm_esubR (.app t s) x hu', StredApp.of_step (sa_root hxs)⟩
  · exact ⟨.esub (.app t s₁) x u, wm_esubL x u (wm_appR t hs₁),
      StredApp.of_step (sa_root (fun hm => hxs (hs₁.fv_subset hm)))⟩

private theorem rootStredApp_bisim_stepWeakMult_right {r₁ r₂ t₂' : Term V}
    (hs : RootStredApp r₁ r₂) (hm : StepWeakMult r₂ t₂') :
    ∃ t₁', StepWeakMult r₁ t₁' ∧ StredApp t₁' t₂' := by
  rcases rootStredApp_iff.mp hs with ⟨t, u, s, x, hxs, rfl, rfl⟩
  rcases stepWeakMult_esub_iff.mp hm with ⟨b₁, hb₁, rfl⟩ | ⟨u', hu', rfl⟩
  · rcases stepWeakMult_app_iff.mp hb₁ with hrm | ⟨t', ht', rfl⟩ | ⟨s', hs', rfl⟩
    · rcases rootMult_iff.mp hrm with ⟨L, z, b, s', hdisj, heq, rfl⟩
      rcases Term.app_inj.mp heq with ⟨rfl, rfl⟩
      exact ⟨.esub (L.plug (.esub b z s)) x u, wm_root (rootMult_iff.mpr
        ⟨.esub L x u, z, b, s, by simpa [Finset.disjoint_insert_left] using ⟨hxs, hdisj⟩,
          by simp, by simp⟩), StredApp.refl _⟩
    · exact ⟨.app (.esub t' x u) s, wm_appL s (wm_esubL x u ht'), StredApp.of_step (sa_root hxs)⟩
    · exact ⟨.app (.esub t x u) s', wm_appR (.esub t x u) hs',
        StredApp.of_step (sa_root (fun hm => hxs (hs'.fv_subset hm)))⟩
  · exact ⟨.app (.esub t x u') s, wm_appL s (wm_esubR t x hu'), StredApp.of_step (sa_root hxs)⟩

/-- Left-to-right strong bisimulation of `StredApp` with respect to `StepWeakMult`. -/
theorem StredApp.bisim_stepWeakMult_left {t₁ t₂ t₁' : Term V}
    (hs : StredApp t₁ t₂) (hm : StepWeakMult t₁ t₁') :
    ∃ t₂', StepWeakMult t₂ t₂' ∧ StredApp t₁' t₂' := by
  simpa only [stredApp_iff] using reflTransGen_bisim_left (fun _ _ _ h1 h2 => by
    rcases weakClosure_bisim_stepWeakMult (R := RootStredApp) (fun _ _ h => h.fv_eq)
      (fun _ _ _ h1 h2 => let ⟨b', hb', h'⟩ := rootStredApp_bisim_stepWeakMult_left h1 h2
        ⟨b', hb', rtg_mono (fun _ _ h => stepStredApp_iff.mp h) (stredApp_iff.mp h')⟩)
      (fun L _ _ _ h => subCtx_plug_lam_weakClosure (fun π _ _ h => h.perm π)
        (fun _ _ h => h.fv_subset)
        (fun _ _ _ hr => by rcases rootStredApp_iff.mp hr with ⟨_, _, _, _, _, he, _⟩; simp at he)
        (fun _ _ _ _ _ _ hr => by
          rcases rootStredApp_iff.mp hr with ⟨_, _, _, _, _, he, _⟩; simp at he) L h)
      (stepStredApp_iff.mp h1) h2 with ⟨t₂', ht₂', hst⟩
    exact ⟨t₂', ht₂', rtg_mono (fun _ _ h => stepStredApp_iff.mpr h) hst⟩) (stredApp_iff.mp hs) hm

/-- Right-to-left strong bisimulation of `StredApp` with respect to `StepWeakMult`. -/
theorem StredApp.bisim_stepWeakMult_right {t₁ t₂ t₂' : Term V}
    (hs : StredApp t₁ t₂) (hm : StepWeakMult t₂ t₂') :
    ∃ t₁', StepWeakMult t₁ t₁' ∧ StredApp t₁' t₂' := by
  simpa only [stredApp_iff] using reflTransGen_bisim_right (fun _ _ _ h1 h2 => by
    rcases weakClosure_bisim_stepWeakMult (R := fun r' r => RootStredApp r r')
      (fun _ _ h => h.fv_eq.symm)
      (fun _ _ _ h1 h2 => let ⟨a', ha', h'⟩ := rootStredApp_bisim_stepWeakMult_right h1 h2
        ⟨a', ha', reflTransGen_flip (rtg_mono (fun _ _ h => stepStredApp_flip_iff.mp h)
          (stredApp_iff.mp h'))⟩)
      (fun L _ _ _ h => subCtx_plug_lam_weakClosure (fun π _ _ h => h.perm π)
        (fun _ _ h => h.fv_eq.symm.subset)
        (fun _ _ _ hr => by rcases rootStredApp_iff.mp hr with ⟨_, _, _, _, _, _, he⟩; simp at he)
        (fun L₁ x b _ _ _ hr => by
          rcases rootStredApp_bwd_esub hr with ⟨t₀, s₀, _, hp, _⟩
          exact SubCtx.plug_lam_ne_app L₁ x b t₀ s₀ hp) L h)
      (stepStredApp_flip_iff.mp h1) h2 with ⟨t₁', ht₁', hst⟩
    exact ⟨t₁', ht₁', reflTransGen_flip (rtg_mono (fun _ _ h => stepStredApp_flip_iff.mpr h) hst)⟩)
    (stredApp_iff.mp hs) hm

/-- `StredApp` is a strong bisimulation for `StepWeakMult`. -/
theorem isStrongBisimulation_stredApp_stepWeakMult :
    Relation.IsStrongBisimulation (StredApp (V := V)) StepWeakMult :=
  Relation.isStrongBisimulation_iff.mpr
    ⟨fun _ _ _ s m => s.bisim_stepWeakMult_left m, fun _ _ _ s m => s.bisim_stepWeakMult_right m⟩

end StredAppMult

/-! ### 2. Strong Bisimulation for `StredApp` w.r.t. `StepWeakExp` -/

section StredAppExp

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem weakCtx_plug_var_stepStredApp_fwd (W : WeakCtx V) {x : V} {U : Finset V}
    {b : Term V} (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    (h : WeakClosure RootStredApp (W.plug (.var x)) b) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      b = W'.plug (.var x) ∧
      ∀ u : Term V, u.fv ⊆ U → WeakClosure RootStredApp (W.plug u) (W'.plug u) :=
  weakCtx_plug_var_weakClosure (R := RootStredApp)
    (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)
    (fun z r' hr => by rcases rootStredApp_iff.mp hr with ⟨_, _, _, _, _, he, _⟩; simp at he)
    (fun W₀ x U b hxW hdW hr => by
      rcases rootStredApp_iff.mp hr with ⟨t, w, s', y, hys, heq, rfl⟩
      cases W₀ with
      | hole | esubL _ _ _ | esubR _ _ _ => simp at heq
      | appL W₁ s =>
        simp only [WeakCtx.capturedVars_appL, WeakCtx.plug_appL] at hxW hdW heq
        rcases Term.app_inj.mp heq with ⟨hW₁, rfl⟩
        cases W₁ with
        | hole | appL _ _ | appR _ _ => simp at hW₁
        | esubL W₂ y₀ w₀ =>
          simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
            Finset.disjoint_insert_left, WeakCtx.plug_esubL] at hxW hdW hW₁
          have hw₀ : w₀ = w := (Term.esub_eq_esub_iff.mp hW₁).1; subst w₀
          obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
            (insert x (insert y (insert y₀ (U ∪ s.fv ∪ t.fv ∪ (W₂.plug (.var x)).fv ∪ W₂.fv))))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
          rcases hz with ⟨hzx, _, _, ⟨⟨⟨⟨hzU, hzs⟩, hzt⟩, hzW₂x⟩, hzW₂⟩⟩
          have ⟨htsw, hW₂'cap, hW₂'d⟩ :=
            weakCtx_esubL_swap_var hxW.1 hxW.2 hdW.2.1 hdW.2.2 hzx hzU hzt hzW₂x hW₁
          refine ⟨.esubL (.appL (W₂.swapVar y₀ z) s) z w, by simp [Ne.symm hzx, hW₂'cap],
            by simp [Finset.disjoint_insert_left, hdW.1, hzU, hW₂'d], ?_, fun u hu => ?_⟩
          · simp only [WeakCtx.plug_esubL, WeakCtx.plug_appL, htsw]
            conv_rhs => rw [← Term.swapVar_eq_self_of_notMem_fv hys hzs, ← Term.swapVar_app]
            exact Term.esub_eq_esub_swap (Or.inr (by simp [hzt, hzs]))
          · simp only [WeakCtx.plug_appL, WeakCtx.plug_esubL]
            rw [esub_eq_esub_replace_rhs (esub_weakCtx_plug_swap
              (fun hm => hdW.2.1 (hu hm)) (fun hm => hzU (hu hm)) hzW₂) w]
            exact stepStredApp_iff.mp (sa_root hzs)
        | esubR t₀ y₀ W₂ =>
          simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW hW₁
          have hw : W₂.plug (.var x) = w := (Term.esub_eq_esub_iff.mp hW₁).1
          refine ⟨.esubR (.app t s) y W₂, by simpa using hxW, by simpa using hdW,
            by simp [hw], fun u _ => ?_⟩
          simp only [WeakCtx.plug_appL, WeakCtx.plug_esubR]
          rw [esub_eq_esub_replace_rhs hW₁ (W₂.plug u)]; exact stepStredApp_iff.mp (sa_root hys)
      | appR t' W₁ =>
        simp only [WeakCtx.capturedVars_appR, WeakCtx.plug_appR] at hxW hdW heq
        rcases Term.app_inj.mp heq with ⟨rfl, hs'⟩
        obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
          (insert x (insert y (U ∪ t.fv ∪ W₁.fv ∪ (W₁.plug (.var x)).fv)))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
        rcases hz with ⟨hzx, _, ⟨⟨⟨hzU, hzt⟩, hzW₁⟩, hzW₁x⟩⟩
        have hren : Term.esub (Term.app t (W₁.plug (.var x))) y w =
            Term.esub (Term.app (t.swapVar y z) (W₁.plug (.var x))) z w := by
          conv_rhs => rw [← Term.swapVar_eq_self_of_notMem_fv (hs' ▸ hys) hzW₁x, ← Term.swapVar_app]
          exact Term.esub_eq_esub_swap (Or.inr (by simp [hzt, hzW₁x]))
        refine ⟨.esubL (.appR (t.swapVar y z) W₁) z w, by simp [Ne.symm hzx, hxW],
          by simp only [WeakCtx.capturedVars_esubL, WeakCtx.capturedVars_appR,
               Finset.disjoint_insert_left] at hdW ⊢; exact ⟨hdW.1, hzU, hdW.2⟩,
          by simp [← hs', hren], fun u hu => ?_⟩
        simp only [WeakCtx.plug_appR, WeakCtx.plug_esubL]
        have hzW₁u : z ∉ (W₁.plug u).fv := fun hm =>
          (Finset.mem_union.mp (WeakCtx.fv_plug_subset W₁ u hm)).elim (fun h1 => hzU (hu h1)) hzW₁
        rw [Term.esub_eq_esub_swap (Or.inr hzt)]; exact stepStredApp_iff.mp (sa_root hzW₁u))
    W hxW hdW h

private theorem weakCtx_plug_var_stepStredApp_bwd (W : WeakCtx V) {x : V} {U : Finset V}
    {a : Term V} (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    (h : WeakClosure (fun r' r => RootStredApp r r') (W.plug (.var x)) a) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      a = W'.plug (.var x) ∧ ∀ u : Term V, u.fv ⊆ U →
        WeakClosure (fun r' r => RootStredApp r r') (W.plug u) (W'.plug u) :=
  weakCtx_plug_var_weakClosure (R := fun r' r => RootStredApp r r')
    (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_eq.symm.subset)
    (fun z r hr => by rcases rootStredApp_iff.mp hr with ⟨_, _, _, _, _, _, he⟩; simp at he)
    (fun W₀ x U a hxW hdW hr => by
      cases W₀ with
      | hole | appL _ _ | appR _ _ =>
        rcases rootStredApp_iff.mp hr with ⟨_, _, _, _, _, _, he⟩; simp at he
      | esubL W₁ y w =>
        simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
          Finset.disjoint_insert_left, WeakCtx.plug_esubL] at hxW hdW hr
        rcases rootStredApp_bwd_esub hr with ⟨t, s, hys, hW₁, rfl⟩
        cases W₁ with
        | hole | esubL _ _ _ | esubR _ _ _ => simp at hW₁
        | appL W₂ s₀ =>
          simp only [WeakCtx.capturedVars_appL, WeakCtx.plug_appL] at hxW hdW hW₁
          rcases Term.app_inj.mp hW₁ with ⟨rfl, rfl⟩
          exact ⟨.appL (.esubL W₂ y w) s₀, by simp [hxW.1, hxW.2],
            by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hdW.2.2], by simp,
            fun u _ => stepStredApp_flip_iff.mp (by
              simpa only [WeakCtx.plug_appL, WeakCtx.plug_esubL] using sa_root hys)⟩
        | appR t₀ W₂ =>
          simp only [WeakCtx.capturedVars_appR, WeakCtx.plug_appR] at hxW hdW hW₁
          rcases Term.app_inj.mp hW₁ with ⟨rfl, rfl⟩
          have hyW₂ : y ∉ W₂.fv := fun hm => hys (W₂.fv_subset_plug (.var x) hm)
          refine ⟨.appR (.esub t₀ y w) W₂, by simpa using hxW.2,
            by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.2], by simp, fun u hu => ?_⟩
          have hyW₂u : y ∉ (W₂.plug u).fv := fun hm =>
            (Finset.mem_union.mp (WeakCtx.fv_plug_subset W₂ u hm)).elim
              (fun h1 => hdW.2.1 (hu h1)) hyW₂
          exact stepStredApp_flip_iff.mp (by
            simpa only [WeakCtx.plug_appR, WeakCtx.plug_esubL] using sa_root hyW₂u)
      | esubR t y W₁ =>
        simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW hr
        rcases rootStredApp_bwd_esub hr with ⟨t₀, s₀, hys₀, rfl, rfl⟩
        exact ⟨.appL (.esubR t₀ y W₁) s₀, by simpa using hxW, by simpa using hdW, by simp,
          fun u _ => stepStredApp_flip_iff.mp (by
            simpa only [WeakCtx.plug_appL, WeakCtx.plug_esubR] using sa_root hys₀)⟩)
    W hxW hdW h

private theorem rootStredApp_bisim_stepWeakExp_left {r₁ r₂ t₁' : Term V}
    (hs : RootStredApp r₁ r₂) (he : StepWeakExp r₁ t₁') :
    ∃ t₂', StepWeakExp r₂ t₂' ∧ StredApp t₁' t₂' := by
  rcases rootStredApp_iff.mp hs with ⟨t, u, s, x, hxs, rfl, rfl⟩
  rcases stepWeakExp_app_iff.mp he with ⟨a₁, ha₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
  · rcases stepWeakExp_esub_iff.mp ha₁ with hre | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · rcases rootExp_iff.mp hre with ⟨W, y, u', _, hyW, hdW, heq, rfl⟩
      have hu : u = u' := (Term.esub_eq_esub_iff.mp heq).1; subst hu
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
        (insert x (insert y (u.fv ∪ s.fv ∪ t.fv ∪ (W.plug (.var y)).fv ∪ W.fv)))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨_, _, ⟨⟨⟨⟨hzu, hzs⟩, hzt⟩, hzWy⟩, hzW⟩⟩
      have htsw := esub_eq_swap_plug_var heq hzt hzWy
      have hWsw := weakCtx_swapVar_capturedVars hyW hdW hzu
      have hyu : y ∉ u.fv := Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)
      have hr₂ : Term.esub (Term.app t s) x u =
          Term.esub (Term.app ((W.swapVar y z).plug (.var z)) s) z u := by
        rw [← htsw]; conv_rhs => arg 1; rw [← Term.swapVar_eq_self_of_notMem_fv hxs hzs,
          ← Term.swapVar_app]
        exact Term.esub_eq_esub_swap (Or.inr (by simp [hzt, hzs]))
      refine ⟨.esub (.app ((W.swapVar y z).plug u) s) z u, ?_, ?_⟩
      · rw [hr₂]; exact we_root (rootExp_iff.mpr
          ⟨.appL (W.swapVar y z) s, z, u, trivial, by simpa using hWsw.1,
            by simpa using hWsw.2, by simp, by simp⟩)
      · rw [esub_weakCtx_plug_swap hyu hzu hzW]; exact StredApp.of_step (sa_root hzs)
    · exact ⟨.esub (.app t₁ s) x u, we_esubL x u (we_appL s ht₁), StredApp.of_step (sa_root hxs)⟩
    · exact ⟨.esub (.app t s) x u₁, we_esubR (.app t s) x hu₁, StredApp.of_step (sa_root hxs)⟩
  · exact ⟨.esub (.app t s₁) x u, we_esubL x u (we_appR t hs₁),
      StredApp.of_step (sa_root (fun hm => hxs (hs₁.fv_subset hm)))⟩

private theorem rootStredApp_bisim_stepWeakExp_right {r₁ r₂ t₂' : Term V}
    (hs : RootStredApp r₁ r₂) (he : StepWeakExp r₂ t₂') :
    ∃ t₁', StepWeakExp r₁ t₁' ∧ StredApp t₁' t₂' := by
  rcases rootStredApp_iff.mp hs with ⟨t, u, s, x, hxs, rfl, rfl⟩
  rcases stepWeakExp_esub_iff.mp he with hre | ⟨b₁, hb₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
  · rcases rootExp_iff.mp hre with ⟨W, y, u', _, hyW, hdW, heq, rfl⟩
    have hu : u = u' := (Term.esub_eq_esub_iff.mp heq).1; subst hu
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
      (insert x (insert y (u.fv ∪ s.fv ∪ t.fv ∪ (W.plug (.var y)).fv ∪ W.fv)))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    rcases hz with ⟨_, _, ⟨⟨⟨⟨hzu, hzs⟩, hzt⟩, hzWy⟩, hzW⟩⟩
    have hWsw := weakCtx_swapVar_capturedVars hyW hdW hzu
    have hts : Term.app (t.swapVar x z) s = (W.swapVar y z).plug (.var z) := by
      have h1 := esub_eq_swap_plug_var heq (by simp [hzt, hzs]) hzWy
      rw [Term.swapVar_app, Term.swapVar_eq_self_of_notMem_fv hxs hzs] at h1; exact h1
    have hyu : y ∉ u.fv := Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)
    have hW'u := esub_weakCtx_plug_swap hyu hzu hzW
    generalize hWz : W.swapVar y z = W' at hWsw hts hW'u
    cases W' with
    | hole | esubL _ _ _ | esubR _ _ _ => simp at hts
    | appR _ W₁ =>
      simp only [WeakCtx.capturedVars_appR, WeakCtx.plug_appR] at hWsw hts
      rcases Term.app_inj.mp hts with ⟨_, hsW₁⟩
      exact False.elim (hzs (s.ofv_subset_fv (hsW₁ ▸
        WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp) hWsw.1)))
    | appL W₁ s' =>
      simp only [WeakCtx.capturedVars_appL, WeakCtx.plug_appL] at hWsw hts hW'u
      rcases Term.app_inj.mp hts with ⟨htW₁, rfl⟩
      refine ⟨.app (.esub (W₁.plug u) z u) s, ?_, ?_⟩
      · have htx : Term.esub t x u = Term.esub (W₁.plug (.var z)) z u := by
          rw [← htW₁]; exact Term.esub_eq_esub_swap (Or.inr hzt)
        rw [htx]; exact we_appL s (we_root (rootExp_iff.mpr
          ⟨W₁, z, u, trivial, hWsw.1, hWsw.2, rfl, rfl⟩))
      · rw [hW'u]; exact StredApp.of_step (sa_root hzs)
  · rcases stepWeakExp_app_iff.mp hb₁ with ⟨t₁, ht₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
    · exact ⟨.app (.esub t₁ x u) s, we_appL s (we_esubL x u ht₁), StredApp.of_step (sa_root hxs)⟩
    · exact ⟨.app (.esub t x u) s₁, we_appR (.esub t x u) hs₁,
        StredApp.of_step (sa_root (fun hm => hxs (hs₁.fv_subset hm)))⟩
  · exact ⟨.app (.esub t x u₁) s, we_appL s (we_esubR t x hu₁), StredApp.of_step (sa_root hxs)⟩

/-- Left-to-right strong bisimulation of `StredApp` with respect to `StepWeakExp`. -/
theorem StredApp.bisim_stepWeakExp_left {t₁ t₂ t₁' : Term V}
    (hs : StredApp t₁ t₂) (he : StepWeakExp t₁ t₁') :
    ∃ t₂', StepWeakExp t₂ t₂' ∧ StredApp t₁' t₂' := by
  simpa only [stredApp_iff] using reflTransGen_bisim_left (fun _ _ _ h1 h2 => by
    rcases weakClosure_bisim_stepWeakExp (R := RootStredApp)
      (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_eq)
      (fun _ _ _ h1 h2 => let ⟨b', hb', h'⟩ := rootStredApp_bisim_stepWeakExp_left h1 h2
        ⟨b', hb', rtg_mono (fun _ _ h => stepStredApp_iff.mp h) (stredApp_iff.mp h')⟩)
      (fun W _ _ _ => weakCtx_plug_var_stepStredApp_fwd W)
      (stepStredApp_iff.mp h1) h2 with ⟨t₂', ht₂', hst⟩
    exact ⟨t₂', ht₂', rtg_mono (fun _ _ h => stepStredApp_iff.mpr h) hst⟩) (stredApp_iff.mp hs) he

/-- Right-to-left strong bisimulation of `StredApp` with respect to `StepWeakExp`. -/
theorem StredApp.bisim_stepWeakExp_right {t₁ t₂ t₂' : Term V}
    (hs : StredApp t₁ t₂) (he : StepWeakExp t₂ t₂') :
    ∃ t₁', StepWeakExp t₁ t₁' ∧ StredApp t₁' t₂' := by
  simpa only [stredApp_iff] using reflTransGen_bisim_right (fun _ _ _ h1 h2 => by
    rcases weakClosure_bisim_stepWeakExp (R := fun r' r => RootStredApp r r')
      (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_eq.symm)
      (fun _ _ _ h1 h2 => let ⟨a', ha', h'⟩ := rootStredApp_bisim_stepWeakExp_right h1 h2
        ⟨a', ha', reflTransGen_flip (rtg_mono (fun _ _ h => stepStredApp_flip_iff.mp h)
          (stredApp_iff.mp h'))⟩)
      (fun W _ _ _ => weakCtx_plug_var_stepStredApp_bwd W)
      (stepStredApp_flip_iff.mp h1) h2 with ⟨t₁', ht₁', hst⟩
    exact ⟨t₁', ht₁', reflTransGen_flip (rtg_mono (fun _ _ h => stepStredApp_flip_iff.mpr h) hst)⟩)
    (stredApp_iff.mp hs) he

/-- `StredApp` is a strong bisimulation for `StepWeakExp`. -/
theorem isStrongBisimulation_stredApp_stepWeakExp :
    Relation.IsStrongBisimulation (StredApp (V := V)) StepWeakExp :=
  Relation.isStrongBisimulation_iff.mpr
    ⟨fun _ _ _ s e => s.bisim_stepWeakExp_left e, fun _ _ _ s e => s.bisim_stepWeakExp_right e⟩

end StredAppExp

/-! ### 3. Strong Bisimulation for `StredAns` w.r.t. `StepWeakMult` -/

section StredAnsMult

variable {V : Type u} [DecidableEq V] [Infinite V]

/-- Left-to-right strong bisimulation of `StredAns` with respect to `StepWeakMult`. -/
theorem StredAns.bisim_stepWeakMult_left {t₁ t₂ t₁' : Term V}
    (hs : StredAns t₁ t₂) (hm : StepWeakMult t₁ t₁') :
    ∃ t₂', StepWeakMult t₂ t₂' ∧ StredAns t₁' t₂' := by
  cases stredAns_iff.mp hs with
  | refl => exact ⟨t₁', hm, StredAns.refl _⟩
  | single hstep =>
    rcases subClosure_bisim_stepWeakMult (R := RootStredAns) (fun _ _ _ h1 h2 => by
      rcases rootStredAns_iff.mp h1 with ⟨a, t, u, x, y, ha, hya, rfl, rfl⟩
      rcases stepWeakMult_esub_iff.mp h2 with ⟨_, ha₁, rfl⟩ | ⟨_, htu₁, rfl⟩
      · exact False.elim (isAnswer_not_stepWeakMult ha ha₁)
      · rcases stepWeakMult_esub_iff.mp htu₁ with ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
        · exact ⟨_, wm_esubL y u (wm_esubR a x ht₁), stepStredAns_iff.mp (sn_root ha hya)⟩
        · exact ⟨_, wm_esubR (.esub a x t) y hu₁, stepStredAns_iff.mp (sn_root ha hya)⟩)
      (stepStredAns_iff.mp hstep) hm with ⟨t₂', ht₂', hst⟩
    exact ⟨t₂', ht₂', StredAns.of_step (stepStredAns_iff.mpr hst)⟩

/-- Right-to-left strong bisimulation of `StredAns` with respect to `StepWeakMult`. -/
theorem StredAns.bisim_stepWeakMult_right {t₁ t₂ t₂' : Term V}
    (hs : StredAns t₁ t₂) (hm : StepWeakMult t₂ t₂') :
    ∃ t₁', StepWeakMult t₁ t₁' ∧ StredAns t₁' t₂' := by
  cases stredAns_iff.mp hs with
  | refl => exact ⟨t₂', hm, StredAns.refl _⟩
  | single hstep =>
    rcases subClosure_bisim_stepWeakMult (R := fun r' r => RootStredAns r r') (fun _ _ _ h1 h2 => by
      rcases rootStredAns_iff.mp h1 with ⟨a, t, u, x, y, ha, hya, rfl, rfl⟩
      rcases stepWeakMult_esub_iff.mp h2 with ⟨_, hat₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
      · rcases stepWeakMult_esub_iff.mp hat₁ with ⟨_, ha₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩
        · exact False.elim (isAnswer_not_stepWeakMult ha ha₁)
        · exact ⟨_, wm_esubR a x (wm_esubL y u ht₁), stepStredAns_flip_iff.mp (sn_root ha hya)⟩
      · exact ⟨_, wm_esubR a x (wm_esubR t y hu₁), stepStredAns_flip_iff.mp (sn_root ha hya)⟩)
      (stepStredAns_flip_iff.mp hstep) hm with ⟨t₁', ht₁', hst⟩
    exact ⟨t₁', ht₁', StredAns.of_step (stepStredAns_flip_iff.mpr hst)⟩

/-- `StredAns` is a strong bisimulation for `StepWeakMult`. -/
theorem isStrongBisimulation_stredAns_stepWeakMult :
    Relation.IsStrongBisimulation (StredAns (V := V)) StepWeakMult :=
  Relation.isStrongBisimulation_iff.mpr
    ⟨fun _ _ _ s m => s.bisim_stepWeakMult_left m, fun _ _ _ s m => s.bisim_stepWeakMult_right m⟩

end StredAnsMult

/-! ### 4. Strong Bisimulation for `StredAns` w.r.t. `StepWeakExp` -/

section StredAnsExp

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem weakCtx_plug_var_stepStredAns_fwd (W : WeakCtx V) {x : V} {U : Finset V}
    {b : Term V} (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    (h : SubClosure RootStredAns (W.plug (.var x)) b) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      b = W'.plug (.var x) ∧
      ∀ w : Term V, w.fv ⊆ U → SubClosure RootStredAns (W.plug w) (W'.plug w) :=
  weakCtx_plug_var_subClosure (R := RootStredAns)
    (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_subset)
    (fun _ _ hr => by rcases rootStredAns_iff.mp hr with ⟨_, _, _, _, _, _, _, he, _⟩; simp at he)
    (fun _ _ _ hr => by rcases rootStredAns_iff.mp hr with ⟨_, _, _, _, _, _, _, he, _⟩; simp at he)
    (fun W₀ x U b hxW hdW hr => by
      rcases rootStredAns_iff.mp hr with ⟨ans, t, s, x₁, y₁, hans, hy₁, heq, rfl⟩
      cases W₀ with
      | hole | appL _ _ | appR _ _ => simp at heq
      | esubL W₁ y u =>
        simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
          WeakCtx.plug_esubL] at hxW heq
        rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, hWa⟩ | ⟨_, _, hWa⟩
        · exact False.elim (isAnswer_not_weakCtx_var hans W₁ hxW.2 hWa.symm)
        · exact False.elim (isAnswer_not_weakCtx_var (hans.swapVar x₁ y) W₁ hxW.2 hWa.symm)
      | esubR p y W₁ =>
        simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW heq
        have hW₁ : W₁.plug (.var x) = Term.esub t y₁ s := (Term.esub_eq_esub_iff.mp heq).1
        cases W₁ with
        | hole | appL _ _ | appR _ _ => simp at hW₁
        | esubL W₂ z₀ s₀ =>
          simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
            Finset.disjoint_insert_left, WeakCtx.plug_esubL] at hxW hdW hW₁
          have hs₀ : s₀ = s := (Term.esub_eq_esub_iff.mp hW₁).1; subst s₀
          obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
            (insert x (insert y₁ (insert z₀ (U ∪ ans.fv ∪ t.fv ∪ (W₂.plug (.var x)).fv ∪ W₂.fv))))
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
          rcases hz with ⟨hzx, _, _, ⟨⟨⟨⟨hzU, hzans⟩, hzt⟩, hzW₂x⟩, hzW₂⟩⟩
          have ⟨htsw, hW₂'cap, hW₂'d⟩ :=
            weakCtx_esubL_swap_var hxW.1 hxW.2 hdW.2.1 hdW.2.2 hzx hzU hzt hzW₂x hW₁
          refine ⟨.esubL (.esubR ans x₁ (W₂.swapVar z₀ z)) z s, by simp [Ne.symm hzx, hW₂'cap],
            by simp [Finset.disjoint_insert_left, hdW.1, hzU, hW₂'d], ?_, fun w hw => ?_⟩
          · simp only [WeakCtx.plug_esubL, WeakCtx.plug_esubR, htsw]
            have hza : z ∉ (Term.esub ans x₁ t).fv := by
              simp only [Term.fv_esub, Finset.mem_union, Finset.mem_erase, not_or, not_and]
              exact ⟨fun _ => hzans, hzt⟩
            rw [Term.esub_eq_esub_swap (Or.inr hza), Term.swapVar_esub,
              esub_swap_outer_fresh hy₁ hzans]
          · simp only [WeakCtx.plug_esubR, WeakCtx.plug_esubL]
            rw [esub_eq_esub_replace_rhs heq (Term.esub (W₂.plug w) z₀ s),
              esub_eq_esub_replace_rhs (esub_weakCtx_plug_swap
                (fun hm => hdW.2.1 (hw hm)) (fun hm => hzU (hw hm)) hzW₂) s]
            exact stepStredAns_iff.mp (sn_root hans hzans)
        | esubR t₀ z₀ W₂ =>
          simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW hW₁
          have hs : W₂.plug (.var x) = s := (Term.esub_eq_esub_iff.mp hW₁).1
          refine ⟨.esubR (.esub ans x₁ t) y₁ W₂, by simpa using hxW, by simpa using hdW,
            by simp [hs], fun w _ => ?_⟩
          simp only [WeakCtx.plug_esubR]
          rw [esub_eq_esub_replace_rhs heq (Term.esub t₀ z₀ (W₂.plug w)),
            esub_eq_esub_replace_rhs hW₁ (W₂.plug w)]
          exact stepStredAns_iff.mp (sn_root hans hy₁))
    W hxW hdW h

private theorem weakCtx_plug_var_stepStredAns_bwd (W : WeakCtx V) {x : V} {U : Finset V}
    {a : Term V} (hxW : x ∉ W.capturedVars) (hdW : Disjoint (insert x W.capturedVars) U)
    (h : SubClosure (fun r' r => RootStredAns r r') (W.plug (.var x)) a) :
    ∃ W' : WeakCtx V, x ∉ W'.capturedVars ∧ Disjoint (insert x W'.capturedVars) U ∧
      a = W'.plug (.var x) ∧ ∀ w : Term V, w.fv ⊆ U →
        SubClosure (fun r' r => RootStredAns r r') (W.plug w) (W'.plug w) :=
  weakCtx_plug_var_subClosure (R := fun r' r => RootStredAns r r')
    (fun π _ _ h => h.perm π) (fun _ _ h => h.fv_eq.symm.subset)
    (fun _ _ hr => by rcases rootStredAns_iff.mp hr with ⟨_, _, _, _, _, _, _, _, he⟩; simp at he)
    (fun _ _ _ hr => by rcases rootStredAns_iff.mp hr with ⟨_, _, _, _, _, _, _, _, he⟩; simp at he)
    (fun W₀ x U a hxW hdW hr => by
      cases W₀ with
      | hole | appL _ _ | appR _ _ =>
        rcases rootStredAns_iff.mp hr with ⟨_, _, _, _, _, _, _, _, he⟩; simp at he
      | esubL W₁ y u =>
        simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
          Finset.disjoint_insert_left, WeakCtx.plug_esubL] at hxW hdW hr
        rcases rootStredAns_bwd_esub hr with ⟨ans, t, x₁, hans, hyans, hW₁, rfl⟩
        cases W₁ with
        | hole | appL _ _ | appR _ _ => simp at hW₁
        | esubL W₂ x₀ _ =>
          simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
            WeakCtx.plug_esubL] at hxW hW₁
          rcases (Term.esub_eq_esub_iff.mp hW₁).2 with ⟨_, hWa⟩ | ⟨_, _, hWa⟩
          · exact False.elim (isAnswer_not_weakCtx_var hans W₂ hxW.2.2 hWa.symm)
          · exact False.elim (isAnswer_not_weakCtx_var (hans.swapVar x₁ x₀) W₂ hxW.2.2 hWa.symm)
        | esubR ans₀ x₀ W₂ =>
          simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW hW₁
          have ht : W₂.plug (.var x) = t := (Term.esub_eq_esub_iff.mp hW₁).1
          refine ⟨.esubR ans x₁ (.esubL W₂ y u), by simp [hxW.1, hxW.2],
            by simp [Finset.disjoint_insert_left, hdW.1, hdW.2.1, hdW.2.2],
            by simp [ht], fun w _ => ?_⟩
          simp only [WeakCtx.plug_esubL, WeakCtx.plug_esubR]
          rw [esub_eq_esub_replace_rhs hW₁ (W₂.plug w)]
          exact stepStredAns_flip_iff.mp (sn_root hans hyans)
      | esubR p y W₁ =>
        simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hxW hdW hr
        rcases rootStredAns_bwd_esub hr with ⟨ans, t, x₁, hans, hyans, rfl, rfl⟩
        exact ⟨.esubR ans x₁ (.esubR t y W₁), by simpa using hxW, by simpa using hdW, by simp,
          fun w _ => stepStredAns_flip_iff.mp (by
            simpa only [WeakCtx.plug_esubR] using sn_root hans hyans)⟩)
    W hxW hdW h

private theorem rootStredAns_bisim_stepWeakExp_left {r₁ r₂ t₁' : Term V}
    (hs : RootStredAns r₁ r₂) (he : StepWeakExp r₁ t₁') :
    ∃ t₂', StepWeakExp r₂ t₂' ∧ StepStredAns t₁' t₂' := by
  rcases rootStredAns_iff.mp hs with ⟨a, t, u, x, y, ha, hya, rfl, rfl⟩
  rcases stepWeakExp_esub_iff.mp he with hre | ⟨a₁, ha₁, rfl⟩ | ⟨tu₁, htu₁, rfl⟩
  · have hx : x ∈ a.ofv := (exists_rootExp_esub_iff a x (.esub t y u)).mp ⟨t₁', hre⟩
    rw [ha.ofv_eq_empty] at hx; exact False.elim (Finset.notMem_empty x hx)
  · exact False.elim (isAnswer_not_stepWeakExp ha ha₁)
  · rcases stepWeakExp_esub_iff.mp htu₁ with hre | ⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
    · rcases rootExp_iff.mp hre with ⟨W, y₀, u', _, hy₀W, hdW, heq, rfl⟩
      have hu : u = u' := (Term.esub_eq_esub_iff.mp heq).1; subst hu
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
        (insert x (insert y (insert y₀ (a.fv ∪ u.fv ∪ t.fv ∪ (W.plug (.var y₀)).fv ∪ W.fv))))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨_, _, _, ⟨⟨⟨⟨hza, hzu⟩, hzt⟩, hzWy₀⟩, hzW⟩⟩
      have hWsw := weakCtx_swapVar_capturedVars hy₀W hdW hzu
      have htsw := esub_eq_swap_plug_var heq hzt hzWy₀
      have hy₀u : y₀ ∉ u.fv := Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)
      have hr₂ : Term.esub (Term.esub a x t) y u =
          Term.esub (Term.esub a x ((W.swapVar y₀ z).plug (.var z))) z u := by
        have hzat : z ∉ (Term.esub a x t).fv := by
          simp only [Term.fv_esub, Finset.mem_union, Finset.mem_erase, not_or, not_and]
          exact ⟨fun _ => hza, hzt⟩
        rw [Term.esub_eq_esub_swap (Or.inr hzat), Term.swapVar_esub, htsw,
          esub_swap_outer_fresh hya hza]
      refine ⟨.esub (.esub a x ((W.swapVar y₀ z).plug u)) z u, ?_, ?_⟩
      · rw [hr₂]; exact we_root (rootExp_iff.mpr
          ⟨.esubR a x (W.swapVar y₀ z), z, u, trivial, by simpa using hWsw.1,
            by simpa using hWsw.2, by simp, by simp⟩)
      · rw [esub_weakCtx_plug_swap hy₀u hzu hzW]; exact sn_root ha hza
    · exact ⟨.esub (.esub a x t₁) y u, we_esubL y u (we_esubR a x ht₁), sn_root ha hya⟩
    · exact ⟨.esub (.esub a x t) y u₁, we_esubR (.esub a x t) y hu₁, sn_root ha hya⟩

private theorem rootStredAns_bisim_stepWeakExp_right {r₁ r₂ t₂' : Term V}
    (hs : RootStredAns r₁ r₂) (he : StepWeakExp r₂ t₂') :
    ∃ t₁', StepWeakExp r₁ t₁' ∧ StepStredAns t₁' t₂' := by
  rcases rootStredAns_iff.mp hs with ⟨a, t, u, x, y, ha, hya, rfl, rfl⟩
  rcases stepWeakExp_esub_iff.mp he with hre | ⟨at₁, hat₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩
  · rcases rootExp_iff.mp hre with ⟨W, y₀, u', _, hy₀W, hdW, heq, rfl⟩
    have hu : u = u' := (Term.esub_eq_esub_iff.mp heq).1; subst hu
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
      (insert x (insert y (insert y₀ (a.fv ∪ u.fv ∪ t.fv ∪ (W.plug (.var y₀)).fv ∪ W.fv))))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    rcases hz with ⟨_, _, _, ⟨⟨⟨⟨hza, hzu⟩, hzt⟩, hzWy₀⟩, hzW⟩⟩
    have hWsw := weakCtx_swapVar_capturedVars hy₀W hdW hzu
    have hzat : z ∉ (Term.esub a x t).fv := by
      simp only [Term.fv_esub, Finset.mem_union, Finset.mem_erase, not_or, not_and]
      exact ⟨fun _ => hza, hzt⟩
    have hW'eq : Term.esub a x (t.swapVar y z) = (W.swapVar y₀ z).plug (.var z) := by
      have h1 := esub_eq_swap_plug_var heq hzat hzWy₀
      rw [Term.swapVar_esub, esub_swap_outer_fresh hya hza] at h1; exact h1
    have hy₀u : y₀ ∉ u.fv := Finset.disjoint_left.mp hdW (Finset.mem_insert_self _ _)
    have hW'u := esub_weakCtx_plug_swap hy₀u hzu hzW
    generalize hWz : W.swapVar y₀ z = W' at hWsw hW'eq hW'u
    cases W' with
    | hole | appL _ _ | appR _ _ => simp at hW'eq
    | esubL W₁ x₀ _ =>
      simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or,
        WeakCtx.plug_esubL] at hWsw hW'eq
      rcases (Term.esub_eq_esub_iff.mp hW'eq).2 with ⟨_, hWa⟩ | ⟨_, _, hWa⟩
      · exact False.elim (isAnswer_not_weakCtx_var ha W₁ hWsw.1.2 hWa)
      · exact False.elim (isAnswer_not_weakCtx_var (ha.swapVar x₀ x) W₁ hWsw.1.2 (by
          rw [hWa, Term.swapVar_apply, Term.swapVar_apply, ← Term.perm_mul,
            Equiv.swap_mul_self, Term.perm_one]))
    | esubR a₀ x₀ W₁ =>
      simp only [WeakCtx.capturedVars_esubR, WeakCtx.plug_esubR] at hWsw hW'eq hW'u
      have htW₁ : t.swapVar y z = W₁.plug (.var z) := (Term.esub_eq_esub_iff.mp hW'eq).1
      refine ⟨.esub a x (.esub (W₁.plug u) z u), ?_, ?_⟩
      · have htu : Term.esub t y u = Term.esub (W₁.plug (.var z)) z u := by
          rw [← htW₁]; exact Term.esub_eq_esub_swap (Or.inr hzt)
        rw [htu]; exact we_esubR a x (we_root (rootExp_iff.mpr
          ⟨W₁, z, u, trivial, hWsw.1, hWsw.2, rfl, rfl⟩))
      · rw [hW'u, ← esub_eq_esub_replace_rhs hW'eq (W₁.plug u)]; exact sn_root ha hza
  · rcases stepWeakExp_esub_iff.mp hat₁ with hre | ⟨a₁, ha₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩
    · have hx : x ∈ a.ofv := (exists_rootExp_esub_iff a x t).mp ⟨at₁, hre⟩
      rw [ha.ofv_eq_empty] at hx; exact False.elim (Finset.notMem_empty x hx)
    · exact False.elim (isAnswer_not_stepWeakExp ha ha₁)
    · exact ⟨.esub a x (.esub t₁ y u), we_esubR a x (we_esubL y u ht₁), sn_root ha hya⟩
  · exact ⟨.esub a x (.esub t y u₁), we_esubR a x (we_esubR t y hu₁), sn_root ha hya⟩

/-- Left-to-right strong bisimulation of `StredAns` with respect to `StepWeakExp`. -/
theorem StredAns.bisim_stepWeakExp_left {t₁ t₂ t₁' : Term V}
    (hs : StredAns t₁ t₂) (he : StepWeakExp t₁ t₁') :
    ∃ t₂', StepWeakExp t₂ t₂' ∧ StredAns t₁' t₂' := by
  cases stredAns_iff.mp hs with
  | refl => exact ⟨t₁', he, StredAns.refl _⟩
  | single hstep =>
    rcases subClosure_bisim_stepWeakExp (fun π _ _ h => h.perm π)
      (fun _ _ _ h1 h2 => by simpa only [stepStredAns_iff] using
        rootStredAns_bisim_stepWeakExp_left h1 h2)
      (fun W _ _ _ => weakCtx_plug_var_stepStredAns_fwd W)
      (stepStredAns_iff.mp hstep) he with ⟨t₂', ht₂', hst⟩
    exact ⟨t₂', ht₂', StredAns.of_step (stepStredAns_iff.mpr hst)⟩

/-- Right-to-left strong bisimulation of `StredAns` with respect to `StepWeakExp`. -/
theorem StredAns.bisim_stepWeakExp_right {t₁ t₂ t₂' : Term V}
    (hs : StredAns t₁ t₂) (he : StepWeakExp t₂ t₂') :
    ∃ t₁', StepWeakExp t₁ t₁' ∧ StredAns t₁' t₂' := by
  cases stredAns_iff.mp hs with
  | refl => exact ⟨t₂', he, StredAns.refl _⟩
  | single hstep =>
    rcases subClosure_bisim_stepWeakExp (R := fun r' r => RootStredAns r r')
      (fun π _ _ h => h.perm π)
      (fun _ _ _ h1 h2 => let ⟨a', ha', h'⟩ := rootStredAns_bisim_stepWeakExp_right h1 h2
        ⟨a', ha', stepStredAns_flip_iff.mp h'⟩)
      (fun W _ _ _ => weakCtx_plug_var_stepStredAns_bwd W)
      (stepStredAns_flip_iff.mp hstep) he with ⟨t₁', ht₁', hst⟩
    exact ⟨t₁', ht₁', StredAns.of_step (stepStredAns_flip_iff.mpr hst)⟩

/-- `StredAns` is a strong bisimulation for `StepWeakExp`. -/
theorem isStrongBisimulation_stredAns_stepWeakExp :
    Relation.IsStrongBisimulation (StredAns (V := V)) StepWeakExp :=
  Relation.isStrongBisimulation_iff.mpr
    ⟨fun _ _ _ s e => s.bisim_stepWeakExp_left e, fun _ _ _ s e => s.bisim_stepWeakExp_right e⟩

end StredAnsExp

/-! ### 5. Combined `Stred` and `StredStar` Bisimulations, Postponement, and Answer Invariance -/

section CombinedBisim

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem isStrongBisim_stred {R : Term V → Term V → Prop}
    (h1 : Relation.IsStrongBisimulation (StredApp (V := V)) R)
    (h2 : Relation.IsStrongBisimulation (StredAns (V := V)) R) :
    Relation.IsStrongBisimulation (Stred (V := V)) R := by
  rcases Relation.isStrongBisimulation_iff.mp h1 with ⟨l1, r1⟩
  rcases Relation.isStrongBisimulation_iff.mp h2 with ⟨l2, r2⟩
  refine Relation.isStrongBisimulation_iff.mpr ⟨fun _ _ _ hs hr => ?_, fun _ _ _ hs hr => ?_⟩
  · rcases stred_iff.mp hs with ⟨m, ha, hn⟩; rcases l1 _ _ _ ha hr with ⟨m', hm', ha'⟩
    rcases l2 _ _ _ hn hm' with ⟨b', hb', hn'⟩; exact ⟨b', hb', stred_iff.mpr ⟨m', ha', hn'⟩⟩
  · rcases stred_iff.mp hs with ⟨m, ha, hn⟩; rcases r2 _ _ _ hn hr with ⟨m', hm', hn'⟩
    rcases r1 _ _ _ ha hm' with ⟨a', ha', ha''⟩; exact ⟨a', ha', stred_iff.mpr ⟨m', ha'', hn'⟩⟩

private theorem isStrongBisim_stredStar {R : Term V → Term V → Prop}
    (h : Relation.IsStrongBisimulation (Stred (V := V)) R) :
    Relation.IsStrongBisimulation (StredStar (V := V)) R := by
  rcases Relation.isStrongBisimulation_iff.mp h with ⟨hl, hr⟩
  refine Relation.isStrongBisimulation_iff.mpr ⟨fun _ _ _ hs hR => ?_, fun _ _ _ hs hR => ?_⟩
  · simpa only [stredStar_iff] using reflTransGen_bisim_left
      (fun a b a' s r => let ⟨b', hb', s'⟩ := hl a b a' s r; ⟨b', hb', .single s'⟩)
      (stredStar_iff.mp hs) hR
  · simpa only [stredStar_iff] using reflTransGen_bisim_right
      (fun a b b' s r => let ⟨a', ha', s'⟩ := hr a b b' s r; ⟨a', ha', .single s'⟩)
      (stredStar_iff.mp hs) hR

private theorem isStrongBisim_nonGC {S : Term V → Term V → Prop}
    (hm : Relation.IsStrongBisimulation S StepWeakMult)
    (he : Relation.IsStrongBisimulation S StepWeakExp) :
    Relation.IsStrongBisimulation S StepWeakNonGC := by
  rcases Relation.isStrongBisimulation_iff.mp hm with ⟨ml, mr⟩
  rcases Relation.isStrongBisimulation_iff.mp he with ⟨el, er⟩
  refine Relation.isStrongBisimulation_iff.mpr ⟨fun _ _ _ hs h => ?_, fun _ _ _ hs h => ?_⟩
  · rcases stepWeakNonGC_iff.mp h with h' | h'
    · rcases ml _ _ _ hs h' with ⟨b', hb', s'⟩; exact ⟨b', stepWeakNonGC_iff.mpr (.inl hb'), s'⟩
    · rcases el _ _ _ hs h' with ⟨b', hb', s'⟩; exact ⟨b', stepWeakNonGC_iff.mpr (.inr hb'), s'⟩
  · rcases stepWeakNonGC_iff.mp h with h' | h'
    · rcases mr _ _ _ hs h' with ⟨a', ha', s'⟩; exact ⟨a', stepWeakNonGC_iff.mpr (.inl ha'), s'⟩
    · rcases er _ _ _ hs h' with ⟨a', ha', s'⟩; exact ⟨a', stepWeakNonGC_iff.mpr (.inr ha'), s'⟩

/-- `Stred` is a strong bisimulation for `StepWeakMult`. -/
theorem isStrongBisimulation_stred_stepWeakMult :
    Relation.IsStrongBisimulation (Stred (V := V)) StepWeakMult :=
  isStrongBisim_stred isStrongBisimulation_stredApp_stepWeakMult
    isStrongBisimulation_stredAns_stepWeakMult

/-- `Stred` is a strong bisimulation for `StepWeakExp`. -/
theorem isStrongBisimulation_stred_stepWeakExp :
    Relation.IsStrongBisimulation (Stred (V := V)) StepWeakExp :=
  isStrongBisim_stred isStrongBisimulation_stredApp_stepWeakExp
    isStrongBisimulation_stredAns_stepWeakExp

/-- `Stred` is a strong bisimulation for `StepWeakNonGC`. -/
theorem isStrongBisimulation_stred_stepWeakNonGC :
    Relation.IsStrongBisimulation (Stred (V := V)) StepWeakNonGC :=
  isStrongBisim_nonGC isStrongBisimulation_stred_stepWeakMult isStrongBisimulation_stred_stepWeakExp

/-- Left-to-right strong bisimulation of `Stred` with respect to `StepWeakMult`. -/
theorem Stred.bisim_stepWeakMult_left {t₁ t₂ t₁' : Term V}
    (hs : Stred t₁ t₂) (hm : StepWeakMult t₁ t₁') : ∃ t₂', StepWeakMult t₂ t₂' ∧ Stred t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stred_stepWeakMult).1 _ _ _ hs hm

/-- Right-to-left strong bisimulation of `Stred` with respect to `StepWeakMult`. -/
theorem Stred.bisim_stepWeakMult_right {t₁ t₂ t₂' : Term V}
    (hs : Stred t₁ t₂) (hm : StepWeakMult t₂ t₂') : ∃ t₁', StepWeakMult t₁ t₁' ∧ Stred t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stred_stepWeakMult).2 _ _ _ hs hm

/-- Left-to-right strong bisimulation of `Stred` with respect to `StepWeakExp`. -/
theorem Stred.bisim_stepWeakExp_left {t₁ t₂ t₁' : Term V}
    (hs : Stred t₁ t₂) (he : StepWeakExp t₁ t₁') : ∃ t₂', StepWeakExp t₂ t₂' ∧ Stred t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stred_stepWeakExp).1 _ _ _ hs he

/-- Right-to-left strong bisimulation of `Stred` with respect to `StepWeakExp`. -/
theorem Stred.bisim_stepWeakExp_right {t₁ t₂ t₂' : Term V}
    (hs : Stred t₁ t₂) (he : StepWeakExp t₂ t₂') : ∃ t₁', StepWeakExp t₁ t₁' ∧ Stred t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stred_stepWeakExp).2 _ _ _ hs he

/-- Left-to-right strong bisimulation of `Stred` with respect to `StepWeakNonGC`. -/
theorem Stred.bisim_stepWeakNonGC_left {t₁ t₂ t₁' : Term V}
    (hs : Stred t₁ t₂) (h : StepWeakNonGC t₁ t₁') : ∃ t₂', StepWeakNonGC t₂ t₂' ∧ Stred t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stred_stepWeakNonGC).1 _ _ _ hs h

/-- Right-to-left strong bisimulation of `Stred` with respect to `StepWeakNonGC`. -/
theorem Stred.bisim_stepWeakNonGC_right {t₁ t₂ t₂' : Term V}
    (hs : Stred t₁ t₂) (h : StepWeakNonGC t₂ t₂') : ∃ t₁', StepWeakNonGC t₁ t₁' ∧ Stred t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stred_stepWeakNonGC).2 _ _ _ hs h

/-- `StredStar` is a strong bisimulation for `StepWeakMult`. -/
theorem isStrongBisimulation_stredStar_stepWeakMult :
    Relation.IsStrongBisimulation (StredStar (V := V)) StepWeakMult :=
  isStrongBisim_stredStar isStrongBisimulation_stred_stepWeakMult

/-- `StredStar` is a strong bisimulation for `StepWeakExp`. -/
theorem isStrongBisimulation_stredStar_stepWeakExp :
    Relation.IsStrongBisimulation (StredStar (V := V)) StepWeakExp :=
  isStrongBisim_stredStar isStrongBisimulation_stred_stepWeakExp

/-- `StredStar` is a strong bisimulation for `StepWeakNonGC`. -/
theorem isStrongBisimulation_stredStar_stepWeakNonGC :
    Relation.IsStrongBisimulation (StredStar (V := V)) StepWeakNonGC :=
  isStrongBisim_stredStar isStrongBisimulation_stred_stepWeakNonGC

/-- Left-to-right strong bisimulation of `StredStar` with respect to `StepWeakMult`. -/
theorem StredStar.bisim_stepWeakMult_left {t₁ t₂ t₁' : Term V}
    (hs : StredStar t₁ t₂) (hm : StepWeakMult t₁ t₁') :
    ∃ t₂', StepWeakMult t₂ t₂' ∧ StredStar t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stredStar_stepWeakMult).1 _ _ _ hs hm

/-- Right-to-left strong bisimulation of `StredStar` with respect to `StepWeakMult`. -/
theorem StredStar.bisim_stepWeakMult_right {t₁ t₂ t₂' : Term V}
    (hs : StredStar t₁ t₂) (hm : StepWeakMult t₂ t₂') :
    ∃ t₁', StepWeakMult t₁ t₁' ∧ StredStar t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stredStar_stepWeakMult).2 _ _ _ hs hm

/-- Left-to-right strong bisimulation of `StredStar` with respect to `StepWeakExp`. -/
theorem StredStar.bisim_stepWeakExp_left {t₁ t₂ t₁' : Term V}
    (hs : StredStar t₁ t₂) (he : StepWeakExp t₁ t₁') :
    ∃ t₂', StepWeakExp t₂ t₂' ∧ StredStar t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stredStar_stepWeakExp).1 _ _ _ hs he

/-- Right-to-left strong bisimulation of `StredStar` with respect to `StepWeakExp`. -/
theorem StredStar.bisim_stepWeakExp_right {t₁ t₂ t₂' : Term V}
    (hs : StredStar t₁ t₂) (he : StepWeakExp t₂ t₂') :
    ∃ t₁', StepWeakExp t₁ t₁' ∧ StredStar t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stredStar_stepWeakExp).2 _ _ _ hs he

/-- Left-to-right strong bisimulation of `StredStar` with respect to `StepWeakNonGC`. -/
theorem StredStar.bisim_stepWeakNonGC_left {t₁ t₂ t₁' : Term V}
    (hs : StredStar t₁ t₂) (h : StepWeakNonGC t₁ t₁') :
    ∃ t₂', StepWeakNonGC t₂ t₂' ∧ StredStar t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stredStar_stepWeakNonGC).1 _ _ _ hs h

/-- Right-to-left strong bisimulation of `StredStar` with respect to `StepWeakNonGC`. -/
theorem StredStar.bisim_stepWeakNonGC_right {t₁ t₂ t₂' : Term V}
    (hs : StredStar t₁ t₂) (h : StepWeakNonGC t₂ t₂') :
    ∃ t₁', StepWeakNonGC t₁ t₁' ∧ StredStar t₁' t₂' :=
  (Relation.isStrongBisimulation_iff.mp isStrongBisimulation_stredStar_stepWeakNonGC).2 _ _ _ hs h

/-- Length-preserving postponement of `StredStar` across `Relation.RelPow StepWeakNonGC n`. -/
theorem StredStar.postpone_relPow_stepWeakNonGC {n : ℕ} {t₁ t₂ t₂' : Term V}
    (hs : StredStar t₁ t₂) (h : Relation.RelPow StepWeakNonGC n t₂ t₂') :
    ∃ t₁', Relation.RelPow StepWeakNonGC n t₁ t₁' ∧ StredStar t₁' t₂' :=
  isStrongBisimulation_stredStar_stepWeakNonGC.relPow_right hs h

/-- Postponement of `StredStar` across `Relation.ReflTransGen StepWeakNonGC`. -/
theorem StredStar.postpone_reflTransGen_stepWeakNonGC {t₁ t₂ t₂' : Term V}
    (hs : StredStar t₁ t₂) (h : Relation.ReflTransGen StepWeakNonGC t₂ t₂') :
    ∃ t₁', Relation.ReflTransGen StepWeakNonGC t₁ t₁' ∧ StredStar t₁' t₂' := by
  rcases Relation.reflTransGen_iff_exists_relPow.mp h with ⟨n, hn⟩
  rcases hs.postpone_relPow_stepWeakNonGC hn with ⟨t₁', hpow, hs'⟩
  exact ⟨t₁', hpow.reflTransGen, hs'⟩

/-- `StredStar` preserves and reflects answers (`IsAnswer`). -/
theorem StredStar.isAnswer_iff {t₁ t₂ : Term V} (hs : StredStar t₁ t₂) :
    IsAnswer t₁ ↔ IsAnswer t₂ := by
  constructor
  · intro ha₁
    refine (isNormalForm_stepWeakNonGC_iff_isAnswer (hs.ofv_eq.trans ha₁.ofv_eq_empty)).mp ?_
    intro t₂' hstep; rcases hs.bisim_stepWeakNonGC_right hstep with ⟨t₁', ht₁', _⟩
    exact ((isNormalForm_stepWeakNonGC_iff_isAnswer ha₁.ofv_eq_empty).mpr ha₁) t₁' ht₁'
  · intro ha₂
    refine (isNormalForm_stepWeakNonGC_iff_isAnswer (hs.ofv_eq.symm.trans ha₂.ofv_eq_empty)).mp ?_
    intro t₁' hstep; rcases hs.bisim_stepWeakNonGC_left hstep with ⟨t₂', ht₂', _⟩
    exact ((isNormalForm_stepWeakNonGC_iff_isAnswer ha₂.ofv_eq_empty).mpr ha₂) t₂' ht₂'

end CombinedBisim

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive witness on `V = ℕ`: `((λ0. 0)[1 ← 2]) 3` reduces via `StredApp` to
`((λ0. 0) 3)[1 ← 2]` and via `StepWeakMult` to `0[0 ← 3][1 ← 2]`, closing the strong bisimulation
square. -/
theorem exists_stredApp_stepWeakMult_bisim_witness :
    let t₁ : Term ℕ := .app (.esub (.lam 0 (.var 0)) 1 (.var 2)) (.var 3)
    let t₂ : Term ℕ := .esub (.app (.lam 0 (.var 0)) (.var 3)) 1 (.var 2)
    let t' : Term ℕ := .esub (.esub (.var 0) 0 (.var 3)) 1 (.var 2)
    StredApp t₁ t₂ ∧ StepWeakMult t₁ t' ∧ StepWeakMult t₂ t' ∧ StredApp t' t' := by
  refine ⟨StredApp.of_step (sa_root (by simp)), ?_, ?_, StredApp.refl _⟩
  · exact wm_root (rootMult_iff.mpr
      ⟨.esub .hole 1 (.var 2), 0, .var 0, .var 3, by simp, by simp, by simp⟩)
  · exact wm_esubL 1 (.var 2) (wm_root (rootMult_iff.mpr
      ⟨.hole, 0, .var 0, .var 3, by simp, by simp, by simp⟩))

/-- Concrete positive witness on `V = ℕ`: `(λ0. 0)[1 ← 2[2 ← 3]]` reduces via `StredAns` to
`((λ0. 0)[1 ← 2])[2 ← 3]` and via `StepWeakExp` to `(λ0. 0)[1 ← 3[2 ← 3]]`, closing the strong
bisimulation square via `StredAns`. -/
theorem exists_stredAns_stepWeakExp_bisim_witness :
    let t₁ : Term ℕ := .esub (.lam 0 (.var 0)) 1 (.esub (.var 2) 2 (.var 3))
    let t₂ : Term ℕ := .esub (.esub (.lam 0 (.var 0)) 1 (.var 2)) 2 (.var 3)
    let t₁' : Term ℕ := .esub (.lam 0 (.var 0)) 1 (.esub (.var 3) 2 (.var 3))
    let t₂' : Term ℕ := .esub (.esub (.lam 0 (.var 0)) 1 (.var 3)) 2 (.var 3)
    StredAns t₁ t₂ ∧ StepWeakExp t₁ t₁' ∧ StepWeakExp t₂ t₂' ∧ StredAns t₁' t₂' := by
  have hans : IsAnswer (.lam (0 : ℕ) (.var 0)) :=
    .val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩)
  refine ⟨StredAns.of_step (sn_root hans (by simp)), ?_, ?_,
    StredAns.of_step (sn_root hans (by simp))⟩
  · exact we_esubR (.lam 0 (.var 0)) 1 (we_root (rootExp_iff.mpr
      ⟨.hole, 2, .var 3, trivial, by simp, by simp, by simp, by simp⟩))
  · exact we_root (rootExp_iff.mpr
      ⟨.esubR (.lam 0 (.var 0)) 1 .hole, 2, .var 3, trivial, by simp, by simp, by simp, by simp⟩)

end Witnesses

end LinearSubstitutionCalculus
