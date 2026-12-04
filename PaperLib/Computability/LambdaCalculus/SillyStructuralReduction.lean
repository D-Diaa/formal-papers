module

public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus
public import PaperLib.Computability.LambdaCalculus.WeakSillyConfluence

/-!
# Structural Reductions for the Weak Silly Calculus

This module develops the two structural reductions `StredApp` (`→_{@l}*`) and `StredAns`
(`→_{ans}?`), their concatenation `Stred` (`→_{@l}* · →_{ans}?`), and its reflexive-transitive
closure `StredStar` (`→_{str}*`) for the weak Silly Substitution Calculus (`WeakSillyCalculus`),
using standard Lean axioms:

1. **Substitution-context closure**: `SubClosure` with context plugging, weak-context embedding,
   permutation equivariance, and free-variable preservation.
2. **Applicative structural reduction**: `RootStredApp`, `StepStredApp`, and `StredApp`, with
   equivariance, weak/substitution context plugging, exact free-variable and shallow free-variable
   invariance, and spine-pulling `StredApp.pull_esub_out_of_apps`.
3. **Answer structural reduction and combined structural reduction**: `RootStredAns`,
   `StepStredAns`, `StredAns`, `Stred`, and `StredStar`, with equivariance, substitution-context
   plugging, and exact free-variable and shallow free-variable invariance.
4. **Non-vacuity witnesses**: positive and negative witnesses on `V = ℕ`
   (`exists_rootStredApp_and_not_rootStredApp`, `exists_rootStredAns_and_not_rootStredAns`).
-/

public section

namespace LinearSubstitutionCalculus

universe u

/-! ### 1. Substitution-Context Closure and Structural Reductions -/

section SubClosureSection

variable {V : Type u} [DecidableEq V]

/-- Substitution-context closure of a root reduction relation `R` on terms. -/
def SubClosure (R : Term V → Term V → Prop) (t t' : Term V) : Prop :=
  ∃ (L : SubCtx V) (r r' : Term V), R r r' ∧ t = L.plug r ∧ t' = L.plug r'

/-- Definitional unfolding of `SubClosure`. -/
theorem subClosure_def (R : Term V → Term V → Prop) (t t' : Term V) :
    SubClosure R t t' =
      ∃ (L : SubCtx V) (r r' : Term V), R r r' ∧ t = L.plug r ∧ t' = L.plug r' := by rfl

/-- Characterization of `SubClosure`. -/
@[simp] theorem subClosure_iff {R : Term V → Term V → Prop} {t t' : Term V} :
    SubClosure R t t' ↔
      ∃ (L : SubCtx V) (r r' : Term V), R r r' ∧ t = L.plug r ∧ t' = L.plug r' := Iff.rfl

/-- Every root step is a substitution-context step. -/
theorem SubClosure.of_root {R : Term V → Term V → Prop} {r r' : Term V} (h : R r r') :
    SubClosure R r r' := ⟨.hole, r, r', h, by simp, by simp⟩

/-- Substitution-context closure is closed under plugging into any substitution context `L`. -/
theorem SubClosure.plug {R : Term V → Term V → Prop} (L : SubCtx V) {t t' : Term V}
    (h : SubClosure R t t') : SubClosure R (L.plug t) (L.plug t') := by
  rcases h with ⟨L', r, r', hr, rfl, rfl⟩
  exact ⟨L.comp L', r, r', hr, by simp, by simp⟩

/-- Substitution-context closure is closed under enclosing explicit substitutions. -/
theorem SubClosure.esub {R : Term V → Term V → Prop} {t t' : Term V} (x : V) (u : Term V)
    (h : SubClosure R t t') : SubClosure R (.esub t x u) (.esub t' x u) := by
  simpa using h.plug (.esub .hole x u)

/-- Every substitution-context step is a weak-context step. -/
theorem SubClosure.weakClosure {R : Term V → Term V → Prop} {t t' : Term V}
    (h : SubClosure R t t') : WeakClosure R t t' := by
  rcases h with ⟨L, r, r', hr, rfl, rfl⟩
  exact weakClosure_iff.mpr ⟨L.toWeakCtx, r, r', hr, by simp, by simp⟩

/-- Permutation equivariance of `SubClosure`. -/
theorem SubClosure.perm {R : Term V → Term V → Prop}
    (hR : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (π : Equiv.Perm V) {t t' : Term V} (h : SubClosure R t t') :
    SubClosure R (t.perm π) (t'.perm π) := by
  rcases h with ⟨L, r, r', hr, rfl, rfl⟩
  exact ⟨L.perm π, r.perm π, r'.perm π, hR π r r' hr, by simp, by simp⟩

end SubClosureSection

section Reductions

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem weakCtx_fv_plug_eq {W : WeakCtx V} {r r' : Term V} (h : r'.fv = r.fv) :
    (W.plug r').fv = (W.plug r).fv := by
  induction W with
  | hole => simpa using h
  | appL _ _ ih | appR _ _ ih | esubL _ _ _ ih | esubR _ _ _ ih => simp [ih]

private theorem weakCtx_ofv_plug_eq {W : WeakCtx V} {r r' : Term V} (h : r'.ofv = r.ofv) :
    (W.plug r').ofv = (W.plug r).ofv := by
  induction W with
  | hole => simpa using h
  | appL _ _ ih | appR _ _ ih | esubL _ _ _ ih | esubR _ _ _ ih => simp [ih]

/-- Free-variable preservation of `SubClosure`. -/
theorem SubClosure.fv_subset {R : Term V → Term V → Prop}
    (hR : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t t' : Term V} (h : SubClosure R t t') :
    t'.fv ⊆ t.fv := h.weakClosure.fv_subset hR

/-- Root applicative structural reduction `(t[x ← u]) s →_{@l} (t s)[x ← u]` (`x ∉ s.fv`). -/
def RootStredApp (r r' : Term V) : Prop :=
  ∃ (t u s : Term V) (x : V),
    x ∉ s.fv ∧ r = .app (.esub t x u) s ∧ r' = .esub (.app t s) x u

/-- Definitional unfolding of `RootStredApp`. -/
theorem rootStredApp_def (r r' : Term V) :
    RootStredApp r r' = ∃ (t u s : Term V) (x : V),
      x ∉ s.fv ∧ r = .app (.esub t x u) s ∧ r' = .esub (.app t s) x u := by rfl

/-- Characterization of `RootStredApp`. -/
@[simp] theorem rootStredApp_iff {r r' : Term V} :
    RootStredApp r r' ↔ ∃ (t u s : Term V) (x : V),
      x ∉ s.fv ∧ r = .app (.esub t x u) s ∧ r' = .esub (.app t s) x u := Iff.rfl

/-- `RootStredApp` is equivariant under variable permutations. -/
theorem RootStredApp.perm (π : Equiv.Perm V) {r r' : Term V} (h : RootStredApp r r') :
    RootStredApp (r.perm π) (r'.perm π) := by
  rcases h with ⟨t, u, s, x, hxs, rfl, rfl⟩
  exact ⟨t.perm π, u.perm π, s.perm π, π x, by simpa using hxs, by simp, by simp⟩

/-- `RootStredApp` preserves free variables exactly. -/
theorem RootStredApp.fv_eq {r r' : Term V} (h : RootStredApp r r') : r'.fv = r.fv := by
  rcases h with ⟨t, u, s, x, hxs, rfl, rfl⟩
  simp only [Term.fv_esub, Term.fv_app]
  ext z
  by_cases hzx : z = x <;> simp [hzx, hxs]; tauto

/-- `RootStredApp` preserves free variables. -/
theorem RootStredApp.fv_subset {r r' : Term V} (h : RootStredApp r r') : r'.fv ⊆ r.fv :=
  h.fv_eq.subset

/-- `RootStredApp` preserves shallow free variables exactly. -/
theorem RootStredApp.ofv_eq {r r' : Term V} (h : RootStredApp r r') : r'.ofv = r.ofv := by
  rcases h with ⟨t, u, s, x, hxs, rfl, rfl⟩
  have hxsofv : x ∉ s.ofv := fun hm => hxs (s.ofv_subset_fv hm)
  simp only [Term.ofv_esub, Term.ofv_app]
  ext z
  by_cases hzx : z = x <;> simp [hzx, hxsofv]; tauto

/-- Single weak-context applicative structural reduction step. -/
def StepStredApp (t t' : Term V) : Prop := WeakClosure RootStredApp t t'

/-- Definitional unfolding of `StepStredApp`. -/
theorem stepStredApp_def (t t' : Term V) :
    StepStredApp t t' = WeakClosure RootStredApp t t' := by rfl

/-- Characterization of `StepStredApp`. -/
@[simp] theorem stepStredApp_iff {t t' : Term V} :
    StepStredApp t t' ↔ WeakClosure RootStredApp t t' := Iff.rfl

/-- Every root applicative structural step is a `StepStredApp` step. -/
theorem StepStredApp.of_root {r r' : Term V} (h : RootStredApp r r') : StepStredApp r r' :=
  WeakClosure.of_root h

/-- `StepStredApp` is closed under plugging into any weak context `W`. -/
theorem StepStredApp.plug (W : WeakCtx V) {t t' : Term V} (h : StepStredApp t t') :
    StepStredApp (W.plug t) (W.plug t') := WeakClosure.plug W h

theorem StepStredApp.appL {t t' : Term V} (u : Term V) (h : StepStredApp t t') :
    StepStredApp (.app t u) (.app t' u) := WeakClosure.appL u h

theorem StepStredApp.appR (t : Term V) {u u' : Term V} (h : StepStredApp u u') :
    StepStredApp (.app t u) (.app t u') := WeakClosure.appR t h

theorem StepStredApp.esubL {t t' : Term V} (x : V) (u : Term V) (h : StepStredApp t t') :
    StepStredApp (.esub t x u) (.esub t' x u) := WeakClosure.esubL x u h

theorem StepStredApp.esubR (t : Term V) (x : V) {u u' : Term V} (h : StepStredApp u u') :
    StepStredApp (.esub t x u) (.esub t x u') := WeakClosure.esubR t x h

/-- `StepStredApp` is equivariant under variable permutations. -/
theorem StepStredApp.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepStredApp t t') :
    StepStredApp (t.perm π) (t'.perm π) :=
  WeakClosure.perm (fun π' _ _ hr => hr.perm π') π h

/-- `StepStredApp` preserves free variables exactly. -/
theorem StepStredApp.fv_eq {t t' : Term V} (h : StepStredApp t t') : t'.fv = t.fv := by
  rcases weakClosure_iff.mp h with ⟨W, r, r', hr, rfl, rfl⟩
  exact weakCtx_fv_plug_eq hr.fv_eq

/-- `StepStredApp` preserves free variables. -/
theorem StepStredApp.fv_subset {t t' : Term V} (h : StepStredApp t t') : t'.fv ⊆ t.fv :=
  h.fv_eq.subset

/-- `StepStredApp` preserves shallow free variables exactly. -/
theorem StepStredApp.ofv_eq {t t' : Term V} (h : StepStredApp t t') : t'.ofv = t.ofv := by
  rcases weakClosure_iff.mp h with ⟨W, r, r', hr, rfl, rfl⟩
  exact weakCtx_ofv_plug_eq hr.ofv_eq

/-- Applicative structural reduction `StredApp` (`→_{@l}*`), the reflexive-transitive closure of
`StepStredApp`. -/
def StredApp (t t' : Term V) : Prop := Relation.ReflTransGen StepStredApp t t'

/-- Definitional unfolding of `StredApp`. -/
theorem stredApp_def (t t' : Term V) :
    StredApp t t' = Relation.ReflTransGen StepStredApp t t' := by rfl

/-- Characterization of `StredApp`. -/
@[simp] theorem stredApp_iff {t t' : Term V} :
    StredApp t t' ↔ Relation.ReflTransGen StepStredApp t t' := Iff.rfl

/-- Reflexivity of `StredApp`. -/
theorem StredApp.refl (t : Term V) : StredApp t t := Relation.ReflTransGen.refl

/-- Transitivity of `StredApp`. -/
theorem StredApp.trans {t m u : Term V} (h₁ : StredApp t m) (h₂ : StredApp m u) :
    StredApp t u := Relation.ReflTransGen.trans h₁ h₂

/-- Every root step induces a `StredApp` reduction. -/
theorem StredApp.of_root {r r' : Term V} (h : RootStredApp r r') : StredApp r r' :=
  Relation.ReflTransGen.single (StepStredApp.of_root h)

/-- Every single step induces a `StredApp` reduction. -/
theorem StredApp.of_step {t t' : Term V} (h : StepStredApp t t') : StredApp t t' :=
  Relation.ReflTransGen.single h

/-- `StredApp` is closed under plugging into any weak context `W`. -/
theorem StredApp.weakCtx_plug (W : WeakCtx V) {t t' : Term V} (h : StredApp t t') :
    StredApp (W.plug t) (W.plug t') := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (StredApp.of_step (hbc.plug W))

/-- `StredApp` is closed under plugging into any substitution context `L`. -/
theorem StredApp.subCtx_plug (L : SubCtx V) {t t' : Term V} (h : StredApp t t') :
    StredApp (L.plug t) (L.plug t') := by
  simpa using h.weakCtx_plug L.toWeakCtx

theorem StredApp.appL {t t' : Term V} (u : Term V) (h : StredApp t t') :
    StredApp (.app t u) (.app t' u) := by
  simpa using h.weakCtx_plug (.appL .hole u)

theorem StredApp.appR (t : Term V) {u u' : Term V} (h : StredApp u u') :
    StredApp (.app t u) (.app t u') := by
  simpa using h.weakCtx_plug (.appR t .hole)

theorem StredApp.esubL {t t' : Term V} (x : V) (u : Term V) (h : StredApp t t') :
    StredApp (.esub t x u) (.esub t' x u) := by
  simpa using h.weakCtx_plug (.esubL .hole x u)

theorem StredApp.esubR (t : Term V) (x : V) {u u' : Term V} (h : StredApp u u') :
    StredApp (.esub t x u) (.esub t x u') := by
  simpa using h.weakCtx_plug (.esubR t x .hole)

/-- `StredApp` is equivariant under variable permutations. -/
theorem StredApp.perm (π : Equiv.Perm V) {t t' : Term V} (h : StredApp t t') :
    StredApp (t.perm π) (t'.perm π) := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (StredApp.of_step (hbc.perm π))

/-- `StredApp` preserves free variables. -/
theorem StredApp.fv_eq {t t' : Term V} (h : StredApp t t') : t'.fv = t.fv := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.fv_eq.trans ih

/-- `StredApp` preserves shallow free variables. -/
theorem StredApp.ofv_eq {t t' : Term V} (h : StredApp t t') : t'.ofv = t.ofv := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.ofv_eq.trans ih

private theorem stredApp_foldl_app {t t' : Term V} (h : StredApp t t') (args : List (Term V)) :
    StredApp (args.foldl Term.app t) (args.foldl Term.app t') := by
  induction args generalizing t t' with
  | nil => exact h
  | cons s rest ih => exact ih (h.appL s)

/-- Pulling an explicit substitution `[x ← u]` out of an application spine `args` whose elements
do not contain `x` free. -/
theorem StredApp.pull_esub_out_of_apps (x : V) (t u : Term V) (args : List (Term V))
    (hfresh : ∀ s ∈ args, x ∉ s.fv) :
    StredApp (args.foldl Term.app (.esub t x u)) (.esub (args.foldl Term.app t) x u) := by
  induction args generalizing t with
  | nil => exact StredApp.refl _
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hxs : x ∉ s.fv := hfresh s (by simp)
    have hstep : StredApp (.app (.esub t x u) s) (.esub (.app t s) x u) :=
      StredApp.of_root ⟨t, u, s, x, hxs, rfl, rfl⟩
    exact (stredApp_foldl_app hstep rest).trans
      (ih (.app t s) fun s' hs' => hfresh s' (by simp [hs']))

/-- Root answer structural reduction `a[x ← t[y ← u]] →_{ans} (a[x ← t])[y ← u]` when `a` is an
answer and `y ∉ a.fv`. -/
def RootStredAns (r r' : Term V) : Prop :=
  ∃ (a t u : Term V) (x y : V),
    IsAnswer a ∧ y ∉ a.fv ∧ r = .esub a x (.esub t y u) ∧ r' = .esub (.esub a x t) y u

/-- Definitional unfolding of `RootStredAns`. -/
theorem rootStredAns_def (r r' : Term V) :
    RootStredAns r r' = ∃ (a t u : Term V) (x y : V),
      IsAnswer a ∧ y ∉ a.fv ∧ r = .esub a x (.esub t y u) ∧ r' = .esub (.esub a x t) y u := by
  rfl

/-- Characterization of `RootStredAns`. -/
@[simp] theorem rootStredAns_iff {r r' : Term V} :
    RootStredAns r r' ↔ ∃ (a t u : Term V) (x y : V),
      IsAnswer a ∧ y ∉ a.fv ∧ r = .esub a x (.esub t y u) ∧ r' = .esub (.esub a x t) y u :=
  Iff.rfl

/-- `RootStredAns` is equivariant under variable permutations. -/
theorem RootStredAns.perm (π : Equiv.Perm V) {r r' : Term V} (h : RootStredAns r r') :
    RootStredAns (r.perm π) (r'.perm π) := by
  rcases h with ⟨a, t, u, x, y, ha, hya, rfl, rfl⟩
  exact ⟨a.perm π, t.perm π, u.perm π, π x, π y, ha.perm π, by simpa using hya,
    by simp, by simp⟩

/-- `RootStredAns` preserves free variables exactly. -/
theorem RootStredAns.fv_eq {r r' : Term V} (h : RootStredAns r r') : r'.fv = r.fv := by
  rcases h with ⟨a, t, u, x, y, _, hya, rfl, rfl⟩
  simp only [Term.fv_esub]
  ext z
  by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp [hzy, hzx, hya]; tauto

/-- `RootStredAns` preserves free variables. -/
theorem RootStredAns.fv_subset {r r' : Term V} (h : RootStredAns r r') : r'.fv ⊆ r.fv :=
  h.fv_eq.subset

/-- `RootStredAns` preserves shallow free variables exactly. -/
theorem RootStredAns.ofv_eq {r r' : Term V} (h : RootStredAns r r') : r'.ofv = r.ofv := by
  rcases h with ⟨a, t, u, x, y, ha, _, rfl, rfl⟩
  simp [ha.ofv_eq_empty]

/-- Single substitution-context answer structural reduction step. -/
def StepStredAns (t t' : Term V) : Prop := SubClosure RootStredAns t t'

/-- Definitional unfolding of `StepStredAns`. -/
theorem stepStredAns_def (t t' : Term V) :
    StepStredAns t t' = SubClosure RootStredAns t t' := by rfl

/-- Characterization of `StepStredAns`. -/
@[simp] theorem stepStredAns_iff {t t' : Term V} :
    StepStredAns t t' ↔ SubClosure RootStredAns t t' := Iff.rfl

/-- Every root answer structural step is a `StepStredAns` step. -/
theorem StepStredAns.of_root {r r' : Term V} (h : RootStredAns r r') : StepStredAns r r' :=
  SubClosure.of_root h

/-- `StepStredAns` is closed under plugging into any substitution context `L`. -/
theorem StepStredAns.subCtx_plug (L : SubCtx V) {t t' : Term V} (h : StepStredAns t t') :
    StepStredAns (L.plug t) (L.plug t') := SubClosure.plug L h

theorem StepStredAns.esub {t t' : Term V} (x : V) (u : Term V) (h : StepStredAns t t') :
    StepStredAns (.esub t x u) (.esub t' x u) := SubClosure.esub x u h

/-- Every `StepStredAns` step is a weak-context closure step of `RootStredAns`. -/
theorem StepStredAns.weakClosure {t t' : Term V} (h : StepStredAns t t') :
    WeakClosure RootStredAns t t' := SubClosure.weakClosure h

/-- `StepStredAns` is equivariant under variable permutations. -/
theorem StepStredAns.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepStredAns t t') :
    StepStredAns (t.perm π) (t'.perm π) :=
  SubClosure.perm (fun π' _ _ hr => hr.perm π') π h

/-- `StepStredAns` preserves free variables exactly. -/
theorem StepStredAns.fv_eq {t t' : Term V} (h : StepStredAns t t') : t'.fv = t.fv := by
  rcases weakClosure_iff.mp h.weakClosure with ⟨W, r, r', hr, rfl, rfl⟩
  exact weakCtx_fv_plug_eq hr.fv_eq

/-- `StepStredAns` preserves free variables. -/
theorem StepStredAns.fv_subset {t t' : Term V} (h : StepStredAns t t') : t'.fv ⊆ t.fv :=
  h.fv_eq.subset

/-- `StepStredAns` preserves shallow free variables exactly. -/
theorem StepStredAns.ofv_eq {t t' : Term V} (h : StepStredAns t t') : t'.ofv = t.ofv := by
  rcases weakClosure_iff.mp h.weakClosure with ⟨W, r, r', hr, rfl, rfl⟩
  exact weakCtx_ofv_plug_eq hr.ofv_eq

/-- Answer structural reduction `StredAns` (`→_{ans}?`), the reflexive closure of
`StepStredAns`. -/
def StredAns (t t' : Term V) : Prop := Relation.ReflGen StepStredAns t t'

/-- Definitional unfolding of `StredAns`. -/
theorem stredAns_def (t t' : Term V) :
    StredAns t t' = Relation.ReflGen StepStredAns t t' := by rfl

/-- Characterization of `StredAns`. -/
@[simp] theorem stredAns_iff {t t' : Term V} :
    StredAns t t' ↔ Relation.ReflGen StepStredAns t t' := Iff.rfl

/-- Reflexivity of `StredAns`. -/
theorem StredAns.refl (t : Term V) : StredAns t t := Relation.ReflGen.refl

/-- Every root answer structural step induces a `StredAns` step. -/
theorem StredAns.of_root {r r' : Term V} (h : RootStredAns r r') : StredAns r r' :=
  Relation.ReflGen.single (StepStredAns.of_root h)

/-- Every single step induces a `StredAns` reduction. -/
theorem StredAns.of_step {t t' : Term V} (h : StepStredAns t t') : StredAns t t' :=
  Relation.ReflGen.single h

/-- `StredAns` is closed under plugging into any substitution context `L`. -/
theorem StredAns.subCtx_plug (L : SubCtx V) {t t' : Term V} (h : StredAns t t') :
    StredAns (L.plug t) (L.plug t') := by
  cases h with
  | refl => exact StredAns.refl _
  | single hs => exact .single (hs.subCtx_plug L)

theorem StredAns.esub {t t' : Term V} (x : V) (u : Term V) (h : StredAns t t') :
    StredAns (.esub t x u) (.esub t' x u) := by
  simpa using h.subCtx_plug (.esub .hole x u)

/-- `StredAns` is equivariant under variable permutations. -/
theorem StredAns.perm (π : Equiv.Perm V) {t t' : Term V} (h : StredAns t t') :
    StredAns (t.perm π) (t'.perm π) := by
  cases h with
  | refl => exact StredAns.refl _
  | single hs => exact .single (hs.perm π)

/-- `StredAns` preserves free variables. -/
theorem StredAns.fv_eq {t t' : Term V} (h : StredAns t t') : t'.fv = t.fv := by
  cases h with | refl => rfl | single hs => exact hs.fv_eq

/-- `StredAns` preserves shallow free variables. -/
theorem StredAns.ofv_eq {t t' : Term V} (h : StredAns t t') : t'.ofv = t.ofv := by
  cases h with | refl => rfl | single hs => exact hs.ofv_eq

/-- Combined structural reduction `Stred` (`→_{@l}* · →_{ans}?`). -/
def Stred (t t' : Term V) : Prop := ∃ m, StredApp t m ∧ StredAns m t'

/-- Definitional unfolding of `Stred`. -/
theorem stred_def (t t' : Term V) : Stred t t' = ∃ m, StredApp t m ∧ StredAns m t' := by rfl

/-- Characterization of `Stred`. -/
@[simp] theorem stred_iff {t t' : Term V} :
    Stred t t' ↔ ∃ m, StredApp t m ∧ StredAns m t' := Iff.rfl

/-- Reflexive-transitive closure `StredStar` (`→_{str}*`) of the combined structural reduction. -/
def StredStar (t t' : Term V) : Prop := Relation.ReflTransGen Stred t t'

/-- Definitional unfolding of `StredStar`. -/
theorem stredStar_def (t t' : Term V) :
    StredStar t t' = Relation.ReflTransGen Stred t t' := by rfl

/-- Characterization of `StredStar`. -/
@[simp] theorem stredStar_iff {t t' : Term V} :
    StredStar t t' ↔ Relation.ReflTransGen Stred t t' := Iff.rfl

/-- Reflexivity of `Stred`. -/
theorem Stred.refl (t : Term V) : Stred t t := ⟨t, .refl t, .refl t⟩

/-- Embedding of `StredApp` into `Stred`. -/
theorem Stred.of_stredApp {t t' : Term V} (h : StredApp t t') : Stred t t' :=
  ⟨t', h, .refl t'⟩

/-- Embedding of `StredAns` into `Stred`. -/
theorem Stred.of_stredAns {t t' : Term V} (h : StredAns t t') : Stred t t' :=
  ⟨t, .refl t, h⟩

/-- `Stred` is closed under plugging into any substitution context `L`. -/
theorem Stred.subCtx_plug (L : SubCtx V) {t t' : Term V} (h : Stred t t') :
    Stred (L.plug t) (L.plug t') := by
  rcases h with ⟨m, h₁, h₂⟩
  exact ⟨L.plug m, h₁.subCtx_plug L, h₂.subCtx_plug L⟩

/-- `Stred` is equivariant under variable permutations. -/
theorem Stred.perm (π : Equiv.Perm V) {t t' : Term V} (h : Stred t t') :
    Stred (t.perm π) (t'.perm π) := by
  rcases h with ⟨m, h₁, h₂⟩
  exact ⟨m.perm π, h₁.perm π, h₂.perm π⟩

/-- `Stred` preserves free variables. -/
theorem Stred.fv_eq {t t' : Term V} (h : Stred t t') : t'.fv = t.fv := by
  rcases h with ⟨m, h₁, h₂⟩
  exact h₂.fv_eq.trans h₁.fv_eq

/-- `Stred` preserves shallow free variables. -/
theorem Stred.ofv_eq {t t' : Term V} (h : Stred t t') : t'.ofv = t.ofv := by
  rcases h with ⟨m, h₁, h₂⟩
  exact h₂.ofv_eq.trans h₁.ofv_eq

/-- Reflexivity of `StredStar`. -/
theorem StredStar.refl (t : Term V) : StredStar t t := Relation.ReflTransGen.refl

/-- Transitivity of `StredStar`. -/
theorem StredStar.trans {t m u : Term V} (h₁ : StredStar t m) (h₂ : StredStar m u) :
    StredStar t u := Relation.ReflTransGen.trans h₁ h₂

/-- Single-step embedding of `Stred` into `StredStar`. -/
theorem StredStar.single {t t' : Term V} (h : Stred t t') : StredStar t t' :=
  Relation.ReflTransGen.single h

/-- Embedding of `StredApp` into `StredStar`. -/
theorem StredStar.of_stredApp {t t' : Term V} (h : StredApp t t') : StredStar t t' :=
  StredStar.single (Stred.of_stredApp h)

/-- Embedding of `StredAns` into `StredStar`. -/
theorem StredStar.of_stredAns {t t' : Term V} (h : StredAns t t') : StredStar t t' :=
  StredStar.single (Stred.of_stredAns h)

/-- `StredStar` is closed under plugging into any substitution context `L`. -/
theorem StredStar.subCtx_plug (L : SubCtx V) {t t' : Term V} (h : StredStar t t') :
    StredStar (L.plug t) (L.plug t') := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (StredStar.single (hbc.subCtx_plug L))

/-- `StredStar` is equivariant under variable permutations. -/
theorem StredStar.perm (π : Equiv.Perm V) {t t' : Term V} (h : StredStar t t') :
    StredStar (t.perm π) (t'.perm π) := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (StredStar.single (hbc.perm π))

/-- `StredStar` preserves free variables. -/
theorem StredStar.fv_eq {t t' : Term V} (h : StredStar t t') : t'.fv = t.fv := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.fv_eq.trans ih

/-- `StredStar` preserves shallow free variables. -/
theorem StredStar.ofv_eq {t t' : Term V} (h : StredStar t t') : t'.ofv = t.ofv := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.ofv_eq.trans ih

end Reductions

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `RootStredApp` on `V = ℕ`:
`(0[0 ← 1]) 2 →_{@l} (0 2)[0 ← 1]`, whereas `0 1` has no `RootStredApp` redex. -/
theorem exists_rootStredApp_and_not_rootStredApp :
    RootStredApp (.app (.esub (.var (0 : ℕ)) 0 (.var 1)) (.var 2))
        (.esub (.app (.var 0) (.var 2)) 0 (.var 1)) ∧
      ¬ ∃ r', RootStredApp (.app (.var (0 : ℕ)) (.var 1)) r' := by
  refine ⟨⟨.var 0, .var 1, .var 2, 0, by simp, rfl, rfl⟩, ?_⟩
  rintro ⟨_, t, u, s, x, _, heq, _⟩
  exact Term.var_ne_esub 0 t x u (Term.app_inj.mp heq).1

/-- Positive and negative witnesses for `RootStredAns` on `V = ℕ`:
`(λ0. 0)[1 ← 2[3 ← 4]] →_{ans} ((λ0. 0)[1 ← 2])[3 ← 4]`, whereas a non-answer body
`0[1 ← 2[3 ← 4]]` has no `RootStredAns` redex. -/
theorem exists_rootStredAns_and_not_rootStredAns :
    RootStredAns (.esub (.lam (0 : ℕ) (.var 0)) 1 (.esub (.var 2) 3 (.var 4)))
        (.esub (.esub (.lam 0 (.var 0)) 1 (.var 2)) 3 (.var 4)) ∧
      ¬ ∃ r', RootStredAns (.esub (.var (0 : ℕ)) 1 (.esub (.var 2) 3 (.var 4))) r' := by
  refine ⟨⟨.lam 0 (.var 0), .var 2, .var 4, 1, 3,
    .val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩), by simp, rfl, rfl⟩, ?_⟩
  rintro ⟨_, a, t, u, x, y, ha, _, heq, _⟩
  have hvar : ∀ z : ℕ, ¬ IsAnswer (.var z) := by
    intro z hz
    rcases hz.exists_subCtx_lam with ⟨L, w, b, hLw⟩
    exact SubCtx.plug_lam_ne_var L w b z hLw.symm
  rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, h0a⟩ | ⟨_, _, h0a⟩
  · exact hvar 0 (h0a ▸ ha)
  · exact hvar 0 (h0a ▸ ha.swapVar x 1)

end Witnesses

end LinearSubstitutionCalculus
