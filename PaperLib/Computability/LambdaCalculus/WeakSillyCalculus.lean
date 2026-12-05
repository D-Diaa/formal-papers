module

public import PaperLib.Computability.LambdaCalculus.LinearSubstitutionContextVars
public import PaperLib.Computability.TermRewriting.AbstractRewriting

/-!
# Weak Silly Substitution Calculus: Rewriting, Normal Forms, and Local Termination

This module develops the weak Silly Substitution Calculus (SSC) over α-equivalence classes
`Term V` of Linear Substitution Calculus terms, using standard Lean axioms:

1. **Context and shallow free-variable helpers**: `SubCtx.plug_lam_ne_app`,
   `SubCtx.plug_lam_ne_var`, `SubCtx.fv_subset_plug`, `WeakCtx.fv_subset_plug`,
   `SubCtx.exists_disjoint_plug`, `Term.exists_weakCtx_disjoint_of_mem_ofv`, and
   `Term.mem_ofv_iff_exists_weakCtx`.
2. **Capture-avoiding root and weak reduction relations**: `WeakClosure`, `RootMult`, `RootExp`,
   `RootGCVal`, `RootGCName`, `StepWeakMult`, `StepWeakExp`, `StepWeakNonGC`, `StepWeakGCVal`,
   `StepWeakSSC`, `WeakSSCLabel`, `StepWeakSSCLabeled`, and `WeakSSCSeq`, with permutation
   equivariance, inversion, and free-variable/closedness preservation.
3. **Answers, strict answers, and weak normal forms**: `IsAnswer`, `IsStrictAnswer`,
   `IsWeakAnswer`, `IsInert`, `IsWeakNormal`, `isNormalForm_stepWeakNonGC_iff_isAnswer`,
   `isNormalForm_stepWeakSSC_iff_isWeakNormal`, and
   `IsAnswer.exists_stepWeakGCVal_to_isStrictAnswer`.
4. **Local termination**: `Relation.IsTerminating` for `StepWeakMult` and `StepWeakGCVal` via
   `Term.size`, and for `StepWeakExp` via `PreTerm.expWeight` and `Term.expWeight`.
5. **Non-vacuity witnesses**: positive and negative witnesses on `V = ℕ`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

namespace LinearSubstitutionCalculus

universe u

/-! ### 1. Context and Shallow Free-Variable Helpers -/

section ContextHelpers
variable {V : Type u} [DecidableEq V]

/-- Plugging a λ-abstraction into a substitution context never yields an application. -/
theorem SubCtx.plug_lam_ne_app (L : SubCtx V) (x : V) (t u₁ u₂ : Term V) :
    L.plug (.lam x t) ≠ .app u₁ u₂ := by cases L <;> simp

/-- Plugging a λ-abstraction into a substitution context never yields a variable. -/
theorem SubCtx.plug_lam_ne_var (L : SubCtx V) (x : V) (t : Term V) (y : V) :
    L.plug (.lam x t) ≠ .var y := by cases L <;> simp

private def SubCtx.depth : SubCtx V → ℕ
  | .hole => 0
  | .esub L _ _ => L.depth + 1

private theorem SubCtx.depth_perm (π : Equiv.Perm V) (L : SubCtx V) :
    (L.perm π).depth = L.depth := by
  induction L with | hole => simp [SubCtx.depth] | esub _ _ _ ih => simp [SubCtx.depth, ih]

variable [Infinite V]

/-- Free variables of a substitution context are contained in those of any plugged term. -/
theorem SubCtx.fv_subset_plug (L : SubCtx V) (t : Term V) : L.fv ⊆ (L.plug t).fv := by
  induction L with
  | hole => simp
  | esub _ x _ ih => simpa using Finset.union_subset_union_left (Finset.erase_subset_erase x ih)

/-- Free variables of a weak context are contained in those of any plugged term. -/
theorem WeakCtx.fv_subset_plug (W : WeakCtx V) (t : Term V) : W.fv ⊆ (W.plug t).fv := by
  induction W with
  | hole => simp
  | appL _ _ ih => simpa using Finset.union_subset_union_left ih
  | appR _ _ ih => simpa using Finset.union_subset_union_right ih
  | esubL _ x _ ih => simpa using Finset.union_subset_union_left (Finset.erase_subset_erase x ih)
  | esubR _ _ _ ih => simpa using Finset.union_subset_union_right ih

/-- Any substitution-context plugging `L.plug t` α-renames to `L'.plug (t.perm π)` whose
captured binders avoid any finite set `S`. -/
theorem SubCtx.exists_disjoint_plug (S : Finset V) (L : SubCtx V) (t : Term V) :
    ∃ (L' : SubCtx V) (π : Equiv.Perm V),
      Disjoint L'.capturedVars S ∧ L.plug t = L'.plug (t.perm π) := by
  suffices h : ∀ n (L : SubCtx V) (t : Term V), L.depth ≤ n →
      ∃ (L' : SubCtx V) (π : Equiv.Perm V),
        Disjoint L'.capturedVars S ∧ L.plug t = L'.plug (t.perm π) from h L.depth L t le_rfl
  intro n; induction n with
  | zero =>
    intro L t hd; cases L with
    | hole => exact ⟨.hole, 1, by simp, by simp⟩
    | esub _ _ _ => simp [SubCtx.depth] at hd
  | succ n ih =>
    intro L t hd; cases L with
    | hole => exact ⟨.hole, 1, by simp, by simp⟩
    | esub L₁ x u =>
      simp only [SubCtx.depth] at hd
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S ∪ (L₁.plug t).fv)
      have hzS : z ∉ S := fun h => hz (Finset.mem_union_left _ h)
      have hzfv : z ∉ (L₁.plug t).fv := fun h => hz (Finset.mem_union_right _ h)
      have hren : Term.esub (L₁.plug t) x u =
          Term.esub ((L₁.swapVar x z).plug (t.swapVar x z)) z u := by
        rw [SubCtx.plug_swapVar]; exact Term.esub_eq_esub_swap (Or.inr hzfv)
      have hd' : (L₁.swapVar x z).depth ≤ n := by
        rw [SubCtx.swapVar_apply, SubCtx.depth_perm]; omega
      obtain ⟨L₁', π₁, hdisj, hplug⟩ := ih (L₁.swapVar x z) (t.swapVar x z) hd'
      refine ⟨.esub L₁' z u, π₁ * Equiv.swap x z,
        by simpa [Finset.disjoint_insert_left] using ⟨hzS, hdisj⟩, ?_⟩
      simp only [SubCtx.plug_esub]; rw [hren, hplug, Term.perm_mul, Term.swapVar_apply]

/-- Every shallow free variable `x ∈ t.ofv` decomposes via a weak context `W` not capturing `x`
whose captured binders avoid any finite set `S`. -/
theorem Term.exists_weakCtx_disjoint_of_mem_ofv {t : Term V} {x : V} (S : Finset V)
    (hx : x ∈ t.ofv) :
    ∃ W : WeakCtx V, x ∉ W.capturedVars ∧ Disjoint W.capturedVars S ∧ t = W.plug (.var x) := by
  refine Term.induction_avoid (insert x S)
    (P := fun t => x ∈ t.ofv → ∃ W : WeakCtx V,
      x ∉ W.capturedVars ∧ Disjoint W.capturedVars S ∧ t = W.plug (.var x)) ?_ ?_ ?_ ?_ t hx
  · intro y hy; have hxy : x = y := by simpa using hy
    exact ⟨.hole, by simp, by simp, by simp [hxy]⟩
  · intro _ _ _ _ h; simp at h
  · intro t₁ t₂ ih₁ ih₂ h; rw [Term.ofv_app, Finset.mem_union] at h; rcases h with h₁ | h₂
    · rcases ih₁ h₁ with ⟨W, hxW, hdisj, rfl⟩; exact ⟨.appL W t₂, by simpa, by simpa, by simp⟩
    · rcases ih₂ h₂ with ⟨W, hxW, hdisj, rfl⟩; exact ⟨.appR t₁ W, by simpa, by simpa, by simp⟩
  · intro t₁ y u hy ih₁ ih₂ h
    have hyx : y ≠ x := fun heq => hy (by simp [heq])
    have hyS : y ∉ S := fun hm => hy (by simp [hm])
    rw [Term.ofv_esub, Finset.mem_union] at h; rcases h with h₁ | h₂
    · rcases ih₁ (Finset.mem_of_mem_erase h₁) with ⟨W, hxW, hdisj, rfl⟩
      exact ⟨.esubL W y u, by simpa using ⟨hyx.symm, hxW⟩,
        by simpa [Finset.disjoint_insert_left] using ⟨hyS, hdisj⟩, by simp⟩
    · rcases ih₂ h₂ with ⟨W, hxW, hdisj, rfl⟩; exact ⟨.esubR t₁ y W, by simpa, by simpa, by simp⟩

/-- `x ∈ t.ofv` iff `t = W.plug (.var x)` for a weak context `W` not capturing `x`. -/
theorem Term.mem_ofv_iff_exists_weakCtx {t : Term V} {x : V} :
    x ∈ t.ofv ↔ ∃ W : WeakCtx V, x ∉ W.capturedVars ∧ t = W.plug (.var x) :=
  ⟨fun hx => let ⟨W, hxW, _, h⟩ := Term.exists_weakCtx_disjoint_of_mem_ofv ∅ hx; ⟨W, hxW, h⟩,
   fun ⟨W, hxW, h⟩ => h ▸ W.mem_ofv_plug_of_notMem_capturedVars (by simp) hxW⟩

end ContextHelpers

/-! ### 2. Capture-Avoiding Root and Weak SSC Reduction Relations -/

section ReductionRelations
variable {V : Type u} [DecidableEq V]

private theorem disjoint_image_perm {S₁ S₂ : Finset V} (π : Equiv.Perm V)
    (h : Disjoint S₁ S₂) : Disjoint (S₁.image π) (S₂.image π) := by
  rw [Finset.disjoint_left] at h ⊢; intro z hz₁ hz₂
  rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨y, hy, hyx⟩
  exact h hx (π.injective hyx ▸ hy)

/-- Weak-context closure of a root reduction relation `R` on terms. -/
def WeakClosure (R : Term V → Term V → Prop) (t t' : Term V) : Prop :=
  ∃ (W : WeakCtx V) (r r' : Term V), R r r' ∧ t = W.plug r ∧ t' = W.plug r'

theorem weakClosure_def (R : Term V → Term V → Prop) (t t' : Term V) :
    WeakClosure R t t' =
      ∃ (W : WeakCtx V) (r r' : Term V), R r r' ∧ t = W.plug r ∧ t' = W.plug r' := by rfl

@[simp] theorem weakClosure_iff {R : Term V → Term V → Prop} {t t' : Term V} :
    WeakClosure R t t' ↔
      ∃ (W : WeakCtx V) (r r' : Term V), R r r' ∧ t = W.plug r ∧ t' = W.plug r' := Iff.rfl

/-- Every root step is a weak-context step. -/
theorem WeakClosure.of_root {R : Term V → Term V → Prop} {r r' : Term V} (h : R r r') :
    WeakClosure R r r' := ⟨.hole, r, r', h, by simp, by simp⟩

/-- Weak-context closure is closed under plugging into any weak context `W`. -/
theorem WeakClosure.plug {R : Term V → Term V → Prop} (W : WeakCtx V) {t t' : Term V}
    (h : WeakClosure R t t') : WeakClosure R (W.plug t) (W.plug t') := by
  rcases h with ⟨W', r, r', hr, rfl, rfl⟩; exact ⟨W.comp W', r, r', hr, by simp, by simp⟩

theorem WeakClosure.appL {R : Term V → Term V → Prop} {t t' : Term V} (u : Term V)
    (h : WeakClosure R t t') : WeakClosure R (.app t u) (.app t' u) := by
  simpa using h.plug (.appL .hole u)

theorem WeakClosure.appR {R : Term V → Term V → Prop} (t : Term V) {u u' : Term V}
    (h : WeakClosure R u u') : WeakClosure R (.app t u) (.app t u') := by
  simpa using h.plug (.appR t .hole)

theorem WeakClosure.esubL {R : Term V → Term V → Prop} {t t' : Term V} (x : V) (u : Term V)
    (h : WeakClosure R t t') : WeakClosure R (.esub t x u) (.esub t' x u) := by
  simpa using h.plug (.esubL .hole x u)

theorem WeakClosure.esubR {R : Term V → Term V → Prop} (t : Term V) (x : V) {u u' : Term V}
    (h : WeakClosure R u u') : WeakClosure R (.esub t x u) (.esub t x u') := by
  simpa using h.plug (.esubR t x .hole)

/-- Permutation equivariance of `WeakClosure`. -/
theorem WeakClosure.perm {R : Term V → Term V → Prop}
    (hR : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (π : Equiv.Perm V) {t t' : Term V} (h : WeakClosure R t t') :
    WeakClosure R (t.perm π) (t'.perm π) := by
  rcases h with ⟨W, r, r', hr, rfl, rfl⟩
  exact ⟨W.perm π, r.perm π, r'.perm π, hR π r r' hr, by simp, by simp⟩

/-- If `R` has no variable redexes, neither does `WeakClosure R`. -/
theorem WeakClosure.not_var {R : Term V → Term V → Prop}
    (hR : ∀ x r', ¬ R (.var x) r') (x : V) (t' : Term V) : ¬ WeakClosure R (.var x) t' := by
  rintro ⟨W, r, r', hr, heq, _⟩; cases W with
  | hole => exact hR x r' ((by simpa only [WeakCtx.plug_hole] using heq) ▸ hr)
  | appL _ _ => exact Term.var_ne_app _ _ _ (by simpa only [WeakCtx.plug_appL] using heq)
  | appR _ _ => exact Term.var_ne_app _ _ _ (by simpa only [WeakCtx.plug_appR] using heq)
  | esubL _ _ _ => exact Term.var_ne_esub _ _ _ _ (by simpa only [WeakCtx.plug_esubL] using heq)
  | esubR _ _ _ => exact Term.var_ne_esub _ _ _ _ (by simpa only [WeakCtx.plug_esubR] using heq)

/-- If `R` has no abstraction redexes, neither does `WeakClosure R`. -/
theorem WeakClosure.not_lam {R : Term V → Term V → Prop}
    (hR : ∀ x t r', ¬ R (.lam x t) r') (x : V) (t t' : Term V) :
    ¬ WeakClosure R (.lam x t) t' := by
  rintro ⟨W, r, r', hr, heq, _⟩; cases W with
  | hole => exact hR x t r' ((by simpa only [WeakCtx.plug_hole] using heq) ▸ hr)
  | appL _ _ => exact Term.lam_ne_app _ _ _ _ (by simpa only [WeakCtx.plug_appL] using heq)
  | appR _ _ => exact Term.lam_ne_app _ _ _ _ (by simpa only [WeakCtx.plug_appR] using heq)
  | esubL _ _ _ => exact Term.lam_ne_esub _ _ _ _ _ (by simpa only [WeakCtx.plug_esubL] using heq)
  | esubR _ _ _ => exact Term.lam_ne_esub _ _ _ _ _ (by simpa only [WeakCtx.plug_esubR] using heq)

/-- Inversion of `WeakClosure R` on an application `.app t u`. -/
theorem WeakClosure.app_iff {R : Term V → Term V → Prop} {t u t' : Term V} :
    WeakClosure R (.app t u) t' ↔
      R (.app t u) t' ∨ (∃ t₁, WeakClosure R t t₁ ∧ t' = .app t₁ u) ∨
      (∃ u₁, WeakClosure R u u₁ ∧ t' = .app t u₁) := by
  constructor
  · rintro ⟨W, r, r', hr, heq, rfl⟩; cases W with
    | hole =>
      simp only [WeakCtx.plug_hole] at heq ⊢; exact Or.inl (heq ▸ hr)
    | appL W₁ v =>
      simp only [WeakCtx.plug_appL] at heq ⊢
      rcases Term.app_inj.mp heq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨W₁.plug r', ⟨W₁, r, r', hr, rfl, rfl⟩, rfl⟩)
    | appR s W₁ =>
      simp only [WeakCtx.plug_appR] at heq ⊢
      rcases Term.app_inj.mp heq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨W₁.plug r', ⟨W₁, r, r', hr, rfl, rfl⟩, rfl⟩)
    | esubL _ _ _ =>
      exact False.elim (Term.app_ne_esub _ _ _ _ _ (by simpa only [WeakCtx.plug_esubL] using heq))
    | esubR _ _ _ =>
      exact False.elim (Term.app_ne_esub _ _ _ _ _ (by simpa only [WeakCtx.plug_esubR] using heq))
  · rintro (h | ⟨_, ht, rfl⟩ | ⟨_, hu, rfl⟩)
    · exact WeakClosure.of_root h
    · exact ht.appL u
    · exact hu.appR t

variable [Infinite V]

private theorem WeakCtx.fv_plug_mono (W : WeakCtx V) {r r' : Term V} (h : r'.fv ⊆ r.fv) :
    (W.plug r').fv ⊆ (W.plug r).fv := by
  induction W with
  | hole => simpa using h
  | appL _ _ ih => simpa using Finset.union_subset_union_left ih
  | appR _ _ ih => simpa using Finset.union_subset_union_right ih
  | esubL _ x _ ih => simpa using Finset.union_subset_union_left (Finset.erase_subset_erase x ih)
  | esubR _ _ _ ih => simpa using Finset.union_subset_union_right ih

private theorem WeakCtx.size_plug_lt (W : WeakCtx V) {r r' : Term V} (h : r'.size < r.size) :
    (W.plug r').size < (W.plug r).size := by
  induction W with
  | hole => simpa using h
  | appL _ _ ih | appR _ _ ih | esubL _ _ _ ih | esubR _ _ _ ih => simp; omega

/-- Free-variable preservation of `WeakClosure`. -/
theorem WeakClosure.fv_subset {R : Term V → Term V → Prop}
    (hR : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t t' : Term V} (h : WeakClosure R t t') :
    t'.fv ⊆ t.fv := by
  rcases h with ⟨W, r, r', hr, rfl, rfl⟩; exact W.fv_plug_mono (hR r r' hr)

/-- Strict size decrease lifts through `WeakClosure`. -/
theorem WeakClosure.size_lt {R : Term V → Term V → Prop}
    (hR : ∀ r r', R r r' → r'.size < r.size) {t t' : Term V} (h : WeakClosure R t t') :
    t'.size < t.size := by
  rcases h with ⟨W, r, r', hr, rfl, rfl⟩; exact W.size_plug_lt (hR r r' hr)

/-- Inversion of `WeakClosure R` on `.esub t x u` for equivariant `fv`-preserving `R`. -/
theorem WeakClosure.esub_iff {R : Term V → Term V → Prop}
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t u t' : Term V} {x : V} :
    WeakClosure R (.esub t x u) t' ↔
      R (.esub t x u) t' ∨ (∃ t₁, WeakClosure R t t₁ ∧ t' = .esub t₁ x u) ∨
      (∃ u₁, WeakClosure R u u₁ ∧ t' = .esub t x u₁) := by
  constructor
  · rintro ⟨W, r, r', hr, heq, rfl⟩; cases W with
    | hole => simp only [WeakCtx.plug_hole] at heq ⊢; exact Or.inl (heq ▸ hr)
    | appL _ _ =>
      exact False.elim (Term.esub_ne_app _ _ _ _ _ (by simpa only [WeakCtx.plug_appL] using heq))
    | appR _ _ =>
      exact False.elim (Term.esub_ne_app _ _ _ _ _ (by simpa only [WeakCtx.plug_appR] using heq))
    | esubL W₁ y v =>
      simp only [WeakCtx.plug_esubL] at heq ⊢
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hxW, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨W₁.plug r', ⟨W₁, r, r', hr, rfl, rfl⟩, rfl⟩)
      · have hxr' : x ∉ (W₁.plug r').fv := fun hm => hxW (W₁.fv_plug_mono (hfv r r' hr) hm)
        refine Or.inr (Or.inl ⟨(W₁.swapVar y x).plug (r'.swapVar y x),
          ⟨W₁.swapVar y x, r.swapVar y x, r'.swapVar y x,
            by simpa only [Term.swapVar_apply] using hperm (Equiv.swap y x) r r' hr,
            by simp, rfl⟩, ?_⟩)
        rw [WeakCtx.plug_swapVar]; exact Term.esub_eq_esub_swap (Or.inr hxr')
    | esubR s y W₁ =>
      simp only [WeakCtx.plug_esubR] at heq ⊢
      rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hxs, rfl⟩⟩
      · exact Or.inr (Or.inr ⟨W₁.plug r', ⟨W₁, r, r', hr, rfl, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨W₁.plug r', ⟨W₁, r, r', hr, rfl, rfl⟩,
          Term.esub_eq_esub_swap (Or.inr hxs)⟩)
  · rintro (h | ⟨_, ht, rfl⟩ | ⟨_, hu, rfl⟩)
    · exact WeakClosure.of_root h
    · exact ht.esubL x u
    · exact hu.esubR t x

/-- Capture-avoiding root multiplicative rule `L⟨⟨λx. t⟩⟩ u ↦ L⟨⟨t[x ← u]⟩⟩`. -/
def RootMult (r r' : Term V) : Prop :=
  ∃ (L : SubCtx V) (x : V) (t u : Term V),
    Disjoint L.capturedVars u.fv ∧ r = .app (L.plug (.lam x t)) u ∧ r' = L.plug (.esub t x u)

theorem rootMult_def (r r' : Term V) :
    RootMult r r' = ∃ (L : SubCtx V) (x : V) (t u : Term V),
      Disjoint L.capturedVars u.fv ∧ r = .app (L.plug (.lam x t)) u ∧
        r' = L.plug (.esub t x u) := by rfl

@[simp] theorem rootMult_iff {r r' : Term V} :
    RootMult r r' ↔ ∃ (L : SubCtx V) (x : V) (t u : Term V),
      Disjoint L.capturedVars u.fv ∧ r = .app (L.plug (.lam x t)) u ∧
        r' = L.plug (.esub t x u) := Iff.rfl

/-- `RootMult` is equivariant under variable permutations. -/
theorem RootMult.perm (π : Equiv.Perm V) {r r' : Term V} (h : RootMult r r') :
    RootMult (r.perm π) (r'.perm π) := by
  rcases h with ⟨L, x, t, u, hdisj, rfl, rfl⟩
  refine ⟨L.perm π, π x, t.perm π, u.perm π, ?_,
    by simp only [Term.perm_app, ← SubCtx.plug_perm, Term.perm_lam],
    by simp only [← SubCtx.plug_perm, Term.perm_esub]⟩
  rw [SubCtx.capturedVars_perm, Term.fv_perm]; exact disjoint_image_perm π hdisj

/-- `RootMult` preserves free variables. -/
theorem RootMult.fv_subset {r r' : Term V} (h : RootMult r r') : r'.fv ⊆ r.fv := by
  rcases h with ⟨L, x, t, u, hdisj, rfl, rfl⟩
  induction L with
  | hole => simp
  | esub L' y s ih =>
    simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hdisj
    simp only [SubCtx.plug_esub, Term.fv_esub, Term.fv_app]
    intro z hz; rcases Finset.mem_union.mp hz with hz' | hzs
    · rcases Finset.mem_erase.mp hz' with ⟨hzy, hzL⟩
      rcases Finset.mem_union.mp (by simpa only [Term.fv_app] using ih hdisj.2 hzL) with hz₁ | hzu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzy, hz₁⟩))
      · exact Finset.mem_union_right _ hzu
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzs)

/-- `RootMult` strictly decreases structural size. -/
theorem RootMult.size_lt {r r' : Term V} (h : RootMult r r') : r'.size < r.size := by
  rcases h with ⟨L, x, t, u, hdisj, rfl, rfl⟩; clear hdisj
  induction L with
  | hole => simp only [SubCtx.plug_hole, Term.size_esub, Term.size_app, Term.size_lam]; omega
  | esub L' y s ih => simp only [SubCtx.plug_esub, Term.size_esub, Term.size_app] at ih ⊢; omega

/-- An application `.app t u` has a `RootMult` redex iff `t = L.plug (.lam x b)`. -/
theorem exists_rootMult_app_iff (t u : Term V) :
    (∃ r', RootMult (.app t u) r') ↔
      ∃ (L : SubCtx V) (x : V) (b : Term V), t = L.plug (.lam x b) := by
  constructor
  · rintro ⟨_, L, x, b, _, _, heq, _⟩; exact ⟨L, x, b, (Term.app_inj.mp heq).1⟩
  · rintro ⟨L, x, b, rfl⟩
    obtain ⟨L', π, hdisj, heq⟩ := SubCtx.exists_disjoint_plug u.fv L (.lam x b)
    exact ⟨L'.plug (.esub (b.perm π) (π x) u), L', π x, b.perm π, u, hdisj, by simp [heq], rfl⟩

/-- Parametric capture-avoiding root exponential rule `W⟨⟨x⟩⟩[x ← u] ↦ W⟨⟨u⟩⟩[x ← u]`. -/
def RootExp (P : WeakCtx V → Prop) (r r' : Term V) : Prop :=
  ∃ (W : WeakCtx V) (x : V) (u : Term V),
    P W ∧ x ∉ W.capturedVars ∧ Disjoint (insert x W.capturedVars) u.fv ∧
      r = .esub (W.plug (.var x)) x u ∧ r' = .esub (W.plug u) x u

theorem rootExp_def (P : WeakCtx V → Prop) (r r' : Term V) :
    RootExp P r r' = ∃ (W : WeakCtx V) (x : V) (u : Term V),
      P W ∧ x ∉ W.capturedVars ∧ Disjoint (insert x W.capturedVars) u.fv ∧
        r = .esub (W.plug (.var x)) x u ∧ r' = .esub (W.plug u) x u := by rfl

@[simp] theorem rootExp_iff {P : WeakCtx V → Prop} {r r' : Term V} :
    RootExp P r r' ↔ ∃ (W : WeakCtx V) (x : V) (u : Term V),
      P W ∧ x ∉ W.capturedVars ∧ Disjoint (insert x W.capturedVars) u.fv ∧
        r = .esub (W.plug (.var x)) x u ∧ r' = .esub (W.plug u) x u := Iff.rfl

/-- `RootExp P` is equivariant under variable permutations preserving `P`. -/
theorem RootExp.perm {P : WeakCtx V → Prop} (π : Equiv.Perm V)
    (hP : ∀ W, P W → P (W.perm π)) {r r' : Term V} (h : RootExp P r r') :
    RootExp P (r.perm π) (r'.perm π) := by
  rcases h with ⟨W, x, u, hPW, hxW, hdisj, rfl, rfl⟩
  refine ⟨W.perm π, π x, u.perm π, hP W hPW, by simpa using hxW, ?_,
    by simp only [Term.perm_esub, ← WeakCtx.plug_perm, Term.perm_var],
    by simp only [Term.perm_esub, ← WeakCtx.plug_perm]⟩
  rw [WeakCtx.capturedVars_perm, Term.fv_perm, ← Finset.image_insert]
  exact disjoint_image_perm π hdisj

/-- `RootExp P` preserves free variables. -/
theorem RootExp.fv_subset {P : WeakCtx V → Prop} {r r' : Term V} (h : RootExp P r r') :
    r'.fv ⊆ r.fv := by
  rcases h with ⟨W, x, u, _, _, _, rfl, rfl⟩
  intro z hz; simp only [Term.fv_esub] at hz ⊢
  rcases Finset.mem_union.mp hz with hz' | hzu
  · rcases Finset.mem_erase.mp hz' with ⟨hzx, hzW⟩
    rcases Finset.mem_union.mp (W.fv_plug_subset u hzW) with hzu | hzW'
    · exact Finset.mem_union_right _ hzu
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, W.fv_subset_plug (.var x) hzW'⟩)
  · exact Finset.mem_union_right _ hzu

/-- `.esub t x u` has an unrestricted root exponential redex iff `x ∈ t.ofv`. -/
theorem exists_rootExp_esub_iff (t : Term V) (x : V) (u : Term V) :
    (∃ r', RootExp (fun _ => True) (.esub t x u) r') ↔ x ∈ t.ofv := by
  constructor
  · rintro ⟨_, W, y, _, _, hyW, _, heq, _⟩
    have hy : y ∈ (W.plug (.var y)).ofv := W.mem_ofv_plug_of_notMem_capturedVars (by simp) hyW
    rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
    · exact hy
    · simpa using hy
  · intro hx
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (t.fv ∪ u.fv)
    have hyt : y ∉ t.fv := fun h => hy (Finset.mem_union_left _ h)
    have hyu : y ∉ u.fv := fun h => hy (Finset.mem_union_right _ h)
    have hy_ofv : y ∈ (t.swapVar x y).ofv := by simpa using hx
    obtain ⟨W, hyW, hdisj, hplug⟩ := Term.exists_weakCtx_disjoint_of_mem_ofv u.fv hy_ofv
    refine ⟨.esub (W.plug u) y u, W, y, u, trivial, hyW,
      by simpa [Finset.disjoint_insert_left] using ⟨hyu, hdisj⟩, ?_, rfl⟩
    rw [← hplug]; exact Term.esub_eq_esub_swap (Or.inr hyt)

/-- Capture-avoiding root garbage collection by value `t[x ← L⟨⟨v⟩⟩] ↦ L⟨⟨t⟩⟩`. -/
def RootGCVal (r r' : Term V) : Prop :=
  ∃ (L : SubCtx V) (t v : Term V) (x : V),
    v.IsValue ∧ x ∉ t.fv ∧ Disjoint L.capturedVars t.fv ∧
      r = .esub t x (L.plug v) ∧ r' = L.plug t

theorem rootGCVal_def (r r' : Term V) :
    RootGCVal r r' = ∃ (L : SubCtx V) (t v : Term V) (x : V),
      v.IsValue ∧ x ∉ t.fv ∧ Disjoint L.capturedVars t.fv ∧
        r = .esub t x (L.plug v) ∧ r' = L.plug t := by rfl

@[simp] theorem rootGCVal_iff {r r' : Term V} :
    RootGCVal r r' ↔ ∃ (L : SubCtx V) (t v : Term V) (x : V),
      v.IsValue ∧ x ∉ t.fv ∧ Disjoint L.capturedVars t.fv ∧
        r = .esub t x (L.plug v) ∧ r' = L.plug t := Iff.rfl

/-- `RootGCVal` is equivariant under variable permutations. -/
theorem RootGCVal.perm (π : Equiv.Perm V) {r r' : Term V} (h : RootGCVal r r') :
    RootGCVal (r.perm π) (r'.perm π) := by
  rcases h with ⟨L, t, v, x, hv, hxt, hdisj, rfl, rfl⟩
  refine ⟨L.perm π, t.perm π, v.perm π, π x, (Term.isValue_perm π v).mpr hv, by simpa using hxt,
    ?_, by simp only [Term.perm_esub, ← SubCtx.plug_perm], by simp only [← SubCtx.plug_perm]⟩
  rw [SubCtx.capturedVars_perm, Term.fv_perm]; exact disjoint_image_perm π hdisj

/-- `RootGCVal` preserves free variables. -/
theorem RootGCVal.fv_subset {r r' : Term V} (h : RootGCVal r r') : r'.fv ⊆ r.fv := by
  rcases h with ⟨L, t, v, x, _, hxt, _, rfl, rfl⟩
  intro z hz; simp only [Term.fv_esub]
  rcases Finset.mem_union.mp (L.fv_plug_subset t hz) with hzt | hzL
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun hzx => hxt (hzx ▸ hzt), hzt⟩)
  · exact Finset.mem_union_right _ (L.fv_subset_plug v hzL)

/-- `RootGCVal` strictly decreases structural size. -/
theorem RootGCVal.size_lt {r r' : Term V} (h : RootGCVal r r') : r'.size < r.size := by
  rcases h with ⟨L, t, v, x, hv, hxt, hdisj, rfl, rfl⟩; clear hv hxt hdisj
  induction L with
  | hole => simp only [SubCtx.plug_hole, Term.size_esub]; omega
  | esub L' y s ih => simp only [SubCtx.plug_esub, Term.size_esub] at ih ⊢; omega

/-- `.esub t x u` has a `RootGCVal` redex iff `x ∉ t.fv` and `u = L.plug (.lam y b)`. -/
theorem exists_rootGCVal_esub_iff (t : Term V) (x : V) (u : Term V) :
    (∃ r', RootGCVal (.esub t x u) r') ↔
      x ∉ t.fv ∧ ∃ (L : SubCtx V) (y : V) (b : Term V), u = L.plug (.lam y b) := by
  constructor
  · rintro ⟨_, L, t₁, v, y, hv, hyt₁, _, heq, _⟩
    rcases (Term.isValue_iff v).mp hv with ⟨z, b, rfl⟩
    rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact ⟨hyt₁, L, z, b, rfl⟩
    · exact ⟨by simpa using hyt₁, L, z, b, rfl⟩
  · rintro ⟨hxt, L, y, b, rfl⟩
    obtain ⟨L', π, hdisj, heq⟩ := SubCtx.exists_disjoint_plug t.fv L (.lam y b)
    exact ⟨L'.plug t, L', t, .lam (π y) (b.perm π), x,
      (Term.isValue_iff _).mpr ⟨π y, b.perm π, rfl⟩, hxt, hdisj, by simp [heq], rfl⟩

/-- Root garbage collection by name `t[x ← u] ↦ t` when `x ∉ t.fv`. -/
def RootGCName (r r' : Term V) : Prop :=
  ∃ (t u : Term V) (x : V), x ∉ t.fv ∧ r = .esub t x u ∧ r' = t

theorem rootGCName_def (r r' : Term V) :
    RootGCName r r' = ∃ (t u : Term V) (x : V), x ∉ t.fv ∧ r = .esub t x u ∧ r' = t := by rfl

@[simp] theorem rootGCName_iff {r r' : Term V} :
    RootGCName r r' ↔ ∃ (t u : Term V) (x : V), x ∉ t.fv ∧ r = .esub t x u ∧ r' = t := Iff.rfl

/-- `RootGCName` is equivariant under variable permutations. -/
theorem RootGCName.perm (π : Equiv.Perm V) {r r' : Term V} (h : RootGCName r r') :
    RootGCName (r.perm π) (r'.perm π) := by
  rcases h with ⟨t, u, x, hxt, rfl, h'⟩; rw [h']
  exact ⟨t.perm π, u.perm π, π x, by simpa using hxt, by simp, rfl⟩

/-- `RootGCName` preserves free variables. -/
theorem RootGCName.fv_subset {r r' : Term V} (h : RootGCName r r') : r'.fv ⊆ r.fv := by
  rcases h with ⟨t, u, x, hxt, rfl, rfl⟩; intro z hz; simp only [Term.fv_esub]
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun hzx => hxt (hzx ▸ hz), hz⟩)

/-- Weak multiplicative reduction step. -/
def StepWeakMult (t t' : Term V) : Prop := WeakClosure RootMult t t'

theorem stepWeakMult_def (t t' : Term V) : StepWeakMult t t' = WeakClosure RootMult t t' := by rfl

@[simp] theorem stepWeakMult_iff {t t' : Term V} :
    StepWeakMult t t' ↔ WeakClosure RootMult t t' := Iff.rfl

/-- Weak exponential reduction step. -/
def StepWeakExp (t t' : Term V) : Prop := WeakClosure (RootExp fun _ => True) t t'

theorem stepWeakExp_def (t t' : Term V) :
    StepWeakExp t t' = WeakClosure (RootExp fun _ => True) t t' := by rfl

@[simp] theorem stepWeakExp_iff {t t' : Term V} :
    StepWeakExp t t' ↔ WeakClosure (RootExp fun _ => True) t t' := Iff.rfl

/-- Non-erasing weak SSC reduction step (`StepWeakMult ∨ StepWeakExp`). -/
def StepWeakNonGC (t t' : Term V) : Prop := StepWeakMult t t' ∨ StepWeakExp t t'

theorem stepWeakNonGC_def (t t' : Term V) :
    StepWeakNonGC t t' = (StepWeakMult t t' ∨ StepWeakExp t t') := by rfl

@[simp] theorem stepWeakNonGC_iff {t t' : Term V} :
    StepWeakNonGC t t' ↔ StepWeakMult t t' ∨ StepWeakExp t t' := Iff.rfl

/-- Weak garbage-collection-by-value reduction step. -/
def StepWeakGCVal (t t' : Term V) : Prop := WeakClosure RootGCVal t t'

theorem stepWeakGCVal_def (t t' : Term V) :
    StepWeakGCVal t t' = WeakClosure RootGCVal t t' := by rfl

@[simp] theorem stepWeakGCVal_iff {t t' : Term V} :
    StepWeakGCVal t t' ↔ WeakClosure RootGCVal t t' := Iff.rfl

/-- Weak SSC reduction step (`StepWeakMult ∨ StepWeakExp ∨ StepWeakGCVal`). -/
def StepWeakSSC (t t' : Term V) : Prop :=
  StepWeakMult t t' ∨ StepWeakExp t t' ∨ StepWeakGCVal t t'

theorem stepWeakSSC_def (t t' : Term V) :
    StepWeakSSC t t' = (StepWeakMult t t' ∨ StepWeakExp t t' ∨ StepWeakGCVal t t') := by rfl

@[simp] theorem stepWeakSSC_iff {t t' : Term V} :
    StepWeakSSC t t' ↔ StepWeakMult t t' ∨ StepWeakExp t t' ∨ StepWeakGCVal t t' := Iff.rfl

/-- Rule labels for weak SSC reduction steps. -/
inductive WeakSSCLabel : Type
  /-- Multiplicative step label. -/
  | mult
  /-- Exponential step label. -/
  | exp
  /-- Garbage collection by value label. -/
  | gcv
  deriving DecidableEq

/-- Labeled weak SSC reduction step. -/
def StepWeakSSCLabeled : WeakSSCLabel → Term V → Term V → Prop
  | .mult => StepWeakMult | .exp => StepWeakExp | .gcv => StepWeakGCVal

theorem stepWeakSSCLabeled_def (l : WeakSSCLabel) (t t' : Term V) :
    StepWeakSSCLabeled l t t' = match l with
      | .mult => StepWeakMult t t' | .exp => StepWeakExp t t' | .gcv => StepWeakGCVal t t' := by
  cases l <;> rfl

@[simp] theorem stepWeakSSCLabeled_mult (t t' : Term V) :
    StepWeakSSCLabeled .mult t t' ↔ StepWeakMult t t' := Iff.rfl

@[simp] theorem stepWeakSSCLabeled_exp (t t' : Term V) :
    StepWeakSSCLabeled .exp t t' ↔ StepWeakExp t t' := Iff.rfl

@[simp] theorem stepWeakSSCLabeled_gcv (t t' : Term V) :
    StepWeakSSCLabeled .gcv t t' ↔ StepWeakGCVal t t' := Iff.rfl

/-- Labeled weak SSC reduction sequences. -/
abbrev WeakSSCSeq (t t' : Term V) : Type u := Relation.LabeledSeq StepWeakSSCLabeled t t'

theorem weakSSCSeq_def (t t' : Term V) :
    WeakSSCSeq t t' = Relation.LabeledSeq StepWeakSSCLabeled t t' := by rfl

/-- Unlabeled weak SSC reduction coincides with existence of a labeled weak SSC step. -/
theorem stepWeakSSC_iff_exists_labeled {t t' : Term V} :
    StepWeakSSC t t' ↔ ∃ l, StepWeakSSCLabeled l t t' :=
  ⟨fun h => h.elim (fun hm => ⟨.mult, hm⟩) (fun h' => h'.elim (fun he => ⟨.exp, he⟩)
      (fun hg => ⟨.gcv, hg⟩)),
   fun ⟨l, h⟩ => by
     cases l with
     | mult => exact Or.inl h
     | exp => exact Or.inr (Or.inl h)
     | gcv => exact Or.inr (Or.inr h)⟩

theorem StepWeakMult.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepWeakMult t t') :
    StepWeakMult (t.perm π) (t'.perm π) := WeakClosure.perm (fun π' _ _ hr => hr.perm π') π h

theorem StepWeakExp.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepWeakExp t t') :
    StepWeakExp (t.perm π) (t'.perm π) :=
  WeakClosure.perm (fun π' _ _ hr => hr.perm π' fun _ _ => trivial) π h

theorem StepWeakNonGC.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepWeakNonGC t t') :
    StepWeakNonGC (t.perm π) (t'.perm π) :=
      h.elim (fun hm => Or.inl (hm.perm π)) (fun he => Or.inr (he.perm π))

theorem StepWeakGCVal.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepWeakGCVal t t') :
    StepWeakGCVal (t.perm π) (t'.perm π) := WeakClosure.perm (fun π' _ _ hr => hr.perm π') π h

theorem StepWeakSSC.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepWeakSSC t t') :
    StepWeakSSC (t.perm π) (t'.perm π) :=
  h.elim (fun hm => Or.inl (hm.perm π))
    (fun h' => h'.elim (fun he => Or.inr (Or.inl (he.perm π)))
      (fun hg => Or.inr (Or.inr (hg.perm π))))

theorem StepWeakSSCLabeled.perm (π : Equiv.Perm V) {l : WeakSSCLabel} {t t' : Term V}
    (h : StepWeakSSCLabeled l t t') : StepWeakSSCLabeled l (t.perm π) (t'.perm π) := by
  cases l with
  | mult => exact StepWeakMult.perm π h
  | exp => exact StepWeakExp.perm π h
  | gcv => exact StepWeakGCVal.perm π h

theorem StepWeakMult.fv_subset {t t' : Term V} (h : StepWeakMult t t') : t'.fv ⊆ t.fv :=
  WeakClosure.fv_subset (fun _ _ => RootMult.fv_subset) h

theorem StepWeakExp.fv_subset {t t' : Term V} (h : StepWeakExp t t') : t'.fv ⊆ t.fv :=
  WeakClosure.fv_subset (fun _ _ => RootExp.fv_subset) h

theorem StepWeakNonGC.fv_subset {t t' : Term V} (h : StepWeakNonGC t t') : t'.fv ⊆ t.fv :=
  h.elim StepWeakMult.fv_subset StepWeakExp.fv_subset

theorem StepWeakGCVal.fv_subset {t t' : Term V} (h : StepWeakGCVal t t') : t'.fv ⊆ t.fv :=
  WeakClosure.fv_subset (fun _ _ => RootGCVal.fv_subset) h

theorem StepWeakSSC.fv_subset {t t' : Term V} (h : StepWeakSSC t t') : t'.fv ⊆ t.fv :=
  h.elim StepWeakMult.fv_subset (fun h' => h'.elim StepWeakExp.fv_subset StepWeakGCVal.fv_subset)

private theorem isClosed_of_fv_subset {t t' : Term V} (h : t'.fv ⊆ t.fv) (hcl : t.IsClosed) :
    t'.IsClosed :=
  (Term.isClosed_iff _).mpr (Finset.subset_empty.mp ((Term.isClosed_iff _).mp hcl ▸ h))

theorem StepWeakMult.isClosed {t t' : Term V} (h : StepWeakMult t t') : t.IsClosed → t'.IsClosed :=
  isClosed_of_fv_subset h.fv_subset

theorem StepWeakExp.isClosed {t t' : Term V} (h : StepWeakExp t t') : t.IsClosed → t'.IsClosed :=
  isClosed_of_fv_subset h.fv_subset

theorem StepWeakNonGC.isClosed {t t' : Term V} (h : StepWeakNonGC t t') : t.IsClosed →
    t'.IsClosed :=
  isClosed_of_fv_subset h.fv_subset

theorem StepWeakGCVal.isClosed {t t' : Term V} (h : StepWeakGCVal t t') : t.IsClosed →
    t'.IsClosed :=
  isClosed_of_fv_subset h.fv_subset

theorem StepWeakSSC.isClosed {t t' : Term V} (h : StepWeakSSC t t') : t.IsClosed → t'.IsClosed :=
  isClosed_of_fv_subset h.fv_subset

end ReductionRelations

/-! ### 3. Answers, Strict Answers, Weak Answers, and Inert Terms -/

section AnswersAndNormalForms
variable {V : Type u} [DecidableEq V]

/-- Answers `a ::= v | a[x ← a']`: values enclosed in explicit substitutions of answers. -/
inductive IsAnswer : Term V → Prop
  /-- Every value is an answer. -/
  | val {v : Term V} : v.IsValue → IsAnswer v
  /-- Explicit substitution of an answer into an answer is an answer. -/
  | esub {a a' : Term V} (x : V) : IsAnswer a → IsAnswer a' → IsAnswer (.esub a x a')

theorem IsAnswer.perm (π : Equiv.Perm V) {a : Term V} (h : IsAnswer a) :
    IsAnswer (a.perm π) := by
  induction h with
  | val hv => exact .val ((Term.isValue_perm π _).mpr hv)
  | esub x _ _ ih₁ ih₂ => rw [Term.perm_esub]; exact .esub (π x) ih₁ ih₂

theorem IsAnswer.swapVar (x y : V) {a : Term V} (h : IsAnswer a) : IsAnswer (a.swapVar x y) := by
  rw [Term.swapVar_apply]; exact h.perm (Equiv.swap x y)

/-- Every answer has the shape `L.plug (.lam x b)`. -/
theorem IsAnswer.exists_subCtx_lam {a : Term V} (h : IsAnswer a) :
    ∃ (L : SubCtx V) (x : V) (b : Term V), a = L.plug (.lam x b) := by
  induction h with
  | val hv => rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩; exact ⟨.hole, x, b, by simp⟩
  | @esub _ a' y _ _ ih _ => rcases ih with ⟨L, x, b, rfl⟩; exact ⟨.esub L y a', x, b, by simp⟩

variable [Infinite V]

/-- Every answer has no shallow free variables. -/
theorem IsAnswer.ofv_eq_empty {a : Term V} (h : IsAnswer a) : a.ofv = ∅ := by
  induction h with
  | val hv => exact Term.ofv_eq_empty_of_isValue hv
  | esub _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Inversion of `IsAnswer` on an explicit substitution. -/
theorem IsAnswer.esub_inv {t u : Term V} {x : V} (h : IsAnswer (.esub t x u)) :
    IsAnswer t ∧ IsAnswer u := by
  generalize heq : Term.esub t x u = s at h
  cases h with
  | val hv =>
    rcases (Term.isValue_iff _).mp hv with ⟨y, b, hlam⟩
    exact False.elim (Term.esub_ne_lam _ _ _ _ _ (heq.trans hlam))
  | esub y ha ha' =>
    rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact ⟨ha, ha'⟩
    · exact ⟨by simpa using ha.swapVar y x, ha'⟩

/-- Every answer writes as `L.plug (.lam x b)` with `L.capturedVars` disjoint from `S`. -/
theorem IsAnswer.exists_subCtx_lam_disjoint (S : Finset V) {a : Term V} (h : IsAnswer a) :
    ∃ (L : SubCtx V) (x : V) (b : Term V), Disjoint L.capturedVars S ∧ a = L.plug (.lam x b) := by
  rcases h.exists_subCtx_lam with ⟨L, x, b, rfl⟩
  obtain ⟨L', π, hdisj, heq⟩ := SubCtx.exists_disjoint_plug S L (.lam x b)
  exact ⟨L', π x, b.perm π, hdisj, by simpa using heq⟩

/-- Strict answers `sa ::= v | sa[x ← sa']` with `x ∈ sa.fv`. -/
inductive IsStrictAnswer : Term V → Prop
  /-- Every value is a strict answer. -/
  | val {v : Term V} : v.IsValue → IsStrictAnswer v
  /-- Explicit substitution of a strict answer for a variable free in the body. -/
  | esub {a a' : Term V} (x : V) :
      IsStrictAnswer a → IsStrictAnswer a' → x ∈ a.fv → IsStrictAnswer (.esub a x a')

theorem IsStrictAnswer.perm (π : Equiv.Perm V) {a : Term V} (h : IsStrictAnswer a) :
    IsStrictAnswer (a.perm π) := by
  induction h with
  | val hv => exact .val ((Term.isValue_perm π _).mpr hv)
  | esub x _ _ hxfv ih₁ ih₂ => rw [Term.perm_esub]; exact .esub (π x) ih₁ ih₂ (by simpa using hxfv)

theorem IsStrictAnswer.swapVar (x y : V) {a : Term V} (h : IsStrictAnswer a) :
    IsStrictAnswer (a.swapVar x y) := by rw [Term.swapVar_apply]; exact h.perm (Equiv.swap x y)

theorem IsStrictAnswer.isAnswer {a : Term V} (h : IsStrictAnswer a) : IsAnswer a := by
  induction h with | val hv => exact .val hv | esub x _ _ _ ih₁ ih₂ => exact .esub x ih₁ ih₂

/-- Inversion of `IsStrictAnswer` on an explicit substitution. -/
theorem IsStrictAnswer.esub_inv {t u : Term V} {x : V} (h : IsStrictAnswer (.esub t x u)) :
    IsStrictAnswer t ∧ IsStrictAnswer u ∧ x ∈ t.fv := by
  generalize heq : Term.esub t x u = s at h
  cases h with
  | val hv =>
    rcases (Term.isValue_iff _).mp hv with ⟨y, b, hlam⟩
    exact False.elim (Term.esub_ne_lam _ _ _ _ _ (heq.trans hlam))
  | esub y ha ha' hy =>
    rcases Term.esub_eq_esub_iff.mp heq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact ⟨ha, ha', hy⟩
    · exact ⟨by simpa using ha.swapVar y x, ha', by simpa using hy⟩

private theorem not_rootMult_var (x : V) (r' : Term V) : ¬ RootMult (.var x) r' := by
  rintro ⟨_, _, _, _, _, heq, _⟩; exact Term.var_ne_app _ _ _ heq

private theorem not_rootMult_lam (x : V) (t r' : Term V) : ¬ RootMult (.lam x t) r' := by
  rintro ⟨_, _, _, _, _, heq, _⟩; exact Term.lam_ne_app _ _ _ _ heq

private theorem not_rootMult_esub (t : Term V) (x : V) (u r' : Term V) :
    ¬ RootMult (.esub t x u) r' := by
  rintro ⟨_, _, _, _, _, heq, _⟩; exact Term.esub_ne_app _ _ _ _ _ heq

private theorem not_rootExp_var {P : WeakCtx V → Prop} (x : V) (r' : Term V) :
    ¬ RootExp P (.var x) r' := by
  rintro ⟨_, _, _, _, _, _, heq, _⟩; exact Term.var_ne_esub _ _ _ _ heq

private theorem not_rootExp_lam {P : WeakCtx V → Prop} (x : V) (t r' : Term V) :
    ¬ RootExp P (.lam x t) r' := by
  rintro ⟨_, _, _, _, _, _, heq, _⟩; exact Term.lam_ne_esub _ _ _ _ _ heq

private theorem not_rootExp_app {P : WeakCtx V → Prop} (t u r' : Term V) :
    ¬ RootExp P (.app t u) r' := by
  rintro ⟨_, _, _, _, _, _, heq, _⟩; exact Term.app_ne_esub _ _ _ _ _ heq

private theorem not_rootGCVal_var (x : V) (r' : Term V) : ¬ RootGCVal (.var x) r' := by
  rintro ⟨_, _, _, _, _, _, _, heq, _⟩; exact Term.var_ne_esub _ _ _ _ heq

private theorem not_rootGCVal_lam (x : V) (t r' : Term V) : ¬ RootGCVal (.lam x t) r' := by
  rintro ⟨_, _, _, _, _, _, _, heq, _⟩; exact Term.lam_ne_esub _ _ _ _ _ heq

private theorem not_rootGCVal_app (t u r' : Term V) : ¬ RootGCVal (.app t u) r' := by
  rintro ⟨_, _, _, _, _, _, _, heq, _⟩; exact Term.app_ne_esub _ _ _ _ _ heq

private theorem stepWeakMult_esub_cases {t u t' : Term V} {x : V}
    (h : StepWeakMult (.esub t x u) t') :
    (∃ t₁, StepWeakMult t t₁) ∨ (∃ u₁, StepWeakMult u u₁) := by
  rw [stepWeakMult_iff,
    WeakClosure.esub_iff (fun π _ _ => RootMult.perm π) (fun _ _ => RootMult.fv_subset)] at h
  rcases h with hr | ⟨t₁, ht₁, _⟩ | ⟨u₁, hu₁, _⟩
  · exact False.elim (not_rootMult_esub t x u t' hr)
  · exact Or.inl ⟨t₁, ht₁⟩
  · exact Or.inr ⟨u₁, hu₁⟩

private theorem stepWeakExp_esub_cases {t u t' : Term V} {x : V} (h : StepWeakExp (.esub t x u) t')
    :
    x ∈ t.ofv ∨ (∃ t₁, StepWeakExp t t₁) ∨ (∃ u₁, StepWeakExp u u₁) := by
  rw [stepWeakExp_iff, WeakClosure.esub_iff (fun π _ _ hr => hr.perm π fun _ _ => trivial)
    (fun _ _ => RootExp.fv_subset)] at h
  rcases h with hr | ⟨t₁, ht₁, _⟩ | ⟨u₁, hu₁, _⟩
  · exact Or.inl ((exists_rootExp_esub_iff t x u).mp ⟨t', hr⟩)
  · exact Or.inr (Or.inl ⟨t₁, ht₁⟩)
  · exact Or.inr (Or.inr ⟨u₁, hu₁⟩)

private theorem stepWeakGCVal_esub_cases {t u t' : Term V} {x : V}
    (h : StepWeakGCVal (.esub t x u) t') :
    RootGCVal (.esub t x u) t' ∨ (∃ t₁, StepWeakGCVal t t₁) ∨ (∃ u₁, StepWeakGCVal u u₁) := by
  rw [stepWeakGCVal_iff,
    WeakClosure.esub_iff (fun π _ _ => RootGCVal.perm π) (fun _ _ => RootGCVal.fv_subset)] at h
  rcases h with hr | ⟨t₁, ht₁, _⟩ | ⟨u₁, hu₁, _⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl ⟨t₁, ht₁⟩)
  · exact Or.inr (Or.inr ⟨u₁, hu₁⟩)

/-- For a term `t` with `t.ofv = ∅`, `t` is `StepWeakNonGC`-normal iff `t` is an answer. -/
theorem isNormalForm_stepWeakNonGC_iff_isAnswer {t : Term V} (hofv : t.ofv = ∅) :
    Relation.IsNormalForm StepWeakNonGC t ↔ IsAnswer t := by
  constructor
  · intro hnf
    refine Term.induction (P := fun t => t.ofv = ∅ → Relation.IsNormalForm StepWeakNonGC t →
      IsAnswer t) ?_ ?_ ?_ ?_ t hofv hnf
    · intro x hx _; have : x ∈ (Term.var x).ofv := by simp
      simp [hx] at this
    · intro x b _ _ _; exact .val ((Term.isValue_iff _).mpr ⟨x, b, rfl⟩)
    · intro t₁ t₂ ih₁ _ hofv' hnf'
      have hofv₁ : t₁.ofv = ∅ := Finset.subset_empty.mp (hofv' ▸ by simp)
      have hnf₁ : Relation.IsNormalForm StepWeakNonGC t₁ := fun t₁' h =>
        hnf' (.app t₁' t₂) (h.elim (fun hm => Or.inl (hm.appL t₂)) (fun he => Or.inr (he.appL t₂)))
      rcases (exists_rootMult_app_iff t₁ t₂).mpr (ih₁ hofv₁ hnf₁).exists_subCtx_lam with ⟨r', hr'⟩
      exact False.elim (hnf' r' (Or.inl (WeakClosure.of_root hr')))
    · intro t₁ x u ih₁ ih₂ hofv' hnf'
      have hofv_u : u.ofv = ∅ := Finset.subset_empty.mp (hofv' ▸ by simp)
      have hxt₁ : x ∉ t₁.ofv := fun hm => by
        rcases (exists_rootExp_esub_iff t₁ x u).mpr hm with ⟨r', hr'⟩
        exact hnf' r' (Or.inr (WeakClosure.of_root hr'))
      have hofv₁ : t₁.ofv = ∅ := by
        have her : t₁.ofv.erase x = ∅ := Finset.subset_empty.mp (hofv' ▸ by simp)
        rwa [Finset.erase_eq_of_notMem hxt₁] at her
      have hnf₁ : Relation.IsNormalForm StepWeakNonGC t₁ := fun t₁' h =>
        hnf' (.esub t₁' x u)
          (h.elim (fun hm => Or.inl (hm.esubL x u)) (fun he => Or.inr (he.esubL x u)))
      have hnf_u : Relation.IsNormalForm StepWeakNonGC u := fun u' h =>
        hnf' (.esub t₁ x u')
          (h.elim (fun hm => Or.inl (hm.esubR t₁ x)) (fun he => Or.inr (he.esubR t₁ x)))
      exact .esub x (ih₁ hofv₁ hnf₁) (ih₂ hofv_u hnf_u)
  · intro ha; clear hofv
    induction ha with
    | val hv =>
      rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩
      rintro t' (hm | he)
      · exact WeakClosure.not_lam not_rootMult_lam x b t' hm
      · exact WeakClosure.not_lam not_rootExp_lam x b t' he
    | @esub a a' x ha _ ih₁ ih₂ =>
      rintro t' (hm | he)
      · rcases stepWeakMult_esub_cases hm with ⟨t₁, ht₁⟩ | ⟨u₁, hu₁⟩
        · exact ih₁ t₁ (Or.inl ht₁)
        · exact ih₂ u₁ (Or.inl hu₁)
      · rcases stepWeakExp_esub_cases he with hx | ⟨t₁, ht₁⟩ | ⟨u₁, hu₁⟩
        · simp [ha.ofv_eq_empty] at hx
        · exact ih₁ t₁ (Or.inr ht₁)
        · exact ih₂ u₁ (Or.inr hu₁)

mutual
/-- Weak answers in the grammar of weak SSC normal forms. -/
inductive IsWeakAnswer : Term V → Prop
  /-- Every value is a weak answer. -/
  | val {v : Term V} : v.IsValue → IsWeakAnswer v
  /-- Explicit substitution of an inert term for a variable not shallow-free in a weak answer. -/
  | esub_inert {a i : Term V} (x : V) :
      IsWeakAnswer a → IsInert i → x ∉ a.ofv → IsWeakAnswer (.esub a x i)
  /-- Explicit substitution of a weak answer for a variable free under abstraction. -/
  | esub_ans {a a' : Term V} (x : V) :
      IsWeakAnswer a → IsWeakAnswer a' → x ∈ a.fv → x ∉ a.ofv → IsWeakAnswer (.esub a x a')

/-- Inert terms in the grammar of weak SSC normal forms. -/
inductive IsInert : Term V → Prop
  /-- Every variable is inert. -/
  | var (x : V) : IsInert (.var x)
  /-- Applying an inert term to a weak normal term yields an inert term. -/
  | app {i n : Term V} : IsInert i → IsWeakNormal n → IsInert (.app i n)
  /-- Explicit substitution of an inert term for a variable not shallow-free in an inert body. -/
  | esub_inert {i i' : Term V} (x : V) :
      IsInert i → IsInert i' → x ∉ i.ofv → IsInert (.esub i x i')
  /-- Explicit substitution of a weak answer for a variable free under abstraction in an inert
  body. -/
  | esub_ans {i a : Term V} (x : V) :
      IsInert i → IsWeakAnswer a → x ∈ i.fv → x ∉ i.ofv → IsInert (.esub i x a)

/-- Weak normal terms of the weak SSC (`IsWeakAnswer ∨ IsInert`). -/
inductive IsWeakNormal : Term V → Prop
  /-- Every weak answer is weak normal. -/
  | ans {a : Term V} : IsWeakAnswer a → IsWeakNormal a
  /-- Every inert term is weak normal. -/
  | inert {i : Term V} : IsInert i → IsWeakNormal i
end

/-- A term is weak normal iff it is a weak answer or an inert term. -/
@[simp] theorem isWeakNormal_iff {t : Term V} : IsWeakNormal t ↔ IsWeakAnswer t ∨ IsInert t :=
  ⟨fun h => by cases h with | ans h => exact Or.inl h | inert h => exact Or.inr h,
   fun h => h.elim .ans .inert⟩

mutual
theorem IsWeakAnswer.perm (π : Equiv.Perm V) {a : Term V} (h : IsWeakAnswer a) :
    IsWeakAnswer (a.perm π) := by
  cases h with
  | val hv => exact .val ((Term.isValue_perm π _).mpr hv)
  | esub_inert x ha hi hx =>
    rw [Term.perm_esub]; exact .esub_inert (π x) (ha.perm π) (hi.perm π) (by simpa using hx)
  | esub_ans x ha ha' hfv hofv =>
    rw [Term.perm_esub]
    exact .esub_ans (π x) (ha.perm π) (ha'.perm π) (by simpa using hfv) (by simpa using hofv)
termination_by 2 * a.size
decreasing_by all_goals simp only [Term.size_esub]; omega

theorem IsInert.perm (π : Equiv.Perm V) {i : Term V} (h : IsInert i) :
    IsInert (i.perm π) := by
  cases h with
  | var x => rw [Term.perm_var]; exact .var (π x)
  | app hi hn => rw [Term.perm_app]; exact .app (hi.perm π) (hn.perm π)
  | esub_inert x hi hi' hx =>
    rw [Term.perm_esub]; exact .esub_inert (π x) (hi.perm π) (hi'.perm π) (by simpa using hx)
  | esub_ans x hi ha hfv hofv =>
    rw [Term.perm_esub]
    exact .esub_ans (π x) (hi.perm π) (ha.perm π) (by simpa using hfv) (by simpa using hofv)
termination_by 2 * i.size
decreasing_by all_goals simp only [Term.size_app, Term.size_esub]; omega

theorem IsWeakNormal.perm (π : Equiv.Perm V) {n : Term V} (h : IsWeakNormal n) :
    IsWeakNormal (n.perm π) := by
  match n, h with
  | _, .ans ha => exact .ans (ha.perm π)
  | _, .inert hi => exact .inert (hi.perm π)
termination_by 2 * n.size + 1
decreasing_by all_goals omega
end

theorem IsWeakAnswer.swapVar (x y : V) {a : Term V} (h : IsWeakAnswer a) :
    IsWeakAnswer (a.swapVar x y) := by rw [Term.swapVar_apply]; exact h.perm (Equiv.swap x y)

theorem IsInert.swapVar (x y : V) {i : Term V} (h : IsInert i) :
    IsInert (i.swapVar x y) := by rw [Term.swapVar_apply]; exact h.perm (Equiv.swap x y)

theorem IsWeakNormal.swapVar (x y : V) {n : Term V} (h : IsWeakNormal n) :
    IsWeakNormal (n.swapVar x y) := by rw [Term.swapVar_apply]; exact h.perm (Equiv.swap x y)

/-- Every weak answer has the shape `L.plug (.lam x b)`. -/
theorem IsWeakAnswer.exists_subCtx_lam {a : Term V} (h : IsWeakAnswer a) :
    ∃ (L : SubCtx V) (x : V) (b : Term V), a = L.plug (.lam x b) := by
  cases h with
  | val hv => rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩; exact ⟨.hole, x, b, by simp⟩
  | @esub_inert _ i y ha _ _ =>
    rcases ha.exists_subCtx_lam with ⟨L, x, b, rfl⟩; exact ⟨.esub L y i, x, b, by simp⟩
  | @esub_ans _ a' y ha _ _ _ =>
    rcases ha.exists_subCtx_lam with ⟨L, x, b, rfl⟩; exact ⟨.esub L y a', x, b, by simp⟩
termination_by a.size
decreasing_by all_goals simp only [Term.size_esub]; omega

/-- Every weak answer writes as `L.plug (.lam x b)` with `L.capturedVars` disjoint from `S`. -/
theorem IsWeakAnswer.exists_subCtx_lam_disjoint (S : Finset V) {a : Term V} (h : IsWeakAnswer a) :
    ∃ (L : SubCtx V) (x : V) (b : Term V), Disjoint L.capturedVars S ∧ a = L.plug (.lam x b) := by
  rcases h.exists_subCtx_lam with ⟨L, x, b, rfl⟩
  obtain ⟨L', π, hdisj, heq⟩ := SubCtx.exists_disjoint_plug S L (.lam x b)
  exact ⟨L', π x, b.perm π, hdisj, by simpa using heq⟩

/-- No inert term has the shape `L.plug (.lam x b)`. -/
theorem IsInert.ne_subCtx_lam {i : Term V} (h : IsInert i) :
    ∀ (L : SubCtx V) (x : V) (b : Term V), i ≠ L.plug (.lam x b) := by
  cases h with
  | var y => intro L x b heq; exact SubCtx.plug_lam_ne_var L x b y heq.symm
  | app _ _ => intro L x b heq; exact SubCtx.plug_lam_ne_app L x b _ _ heq.symm
  | esub_inert z hi _ _ | esub_ans z hi _ _ _ =>
    intro L x b heq; cases L with
    | hole => simp only [SubCtx.plug_hole] at heq; exact Term.esub_ne_lam _ _ _ _ _ heq
    | esub L' y u =>
      simp only [SubCtx.plug_esub] at heq
      rcases (Term.esub_eq_esub_iff.mp heq).2 with ⟨_, hbody⟩ | ⟨_, _, hbody⟩
      · exact hi.ne_subCtx_lam L' x b hbody
      · rw [← SubCtx.plug_swapVar, Term.swapVar_lam] at hbody
        exact hi.ne_subCtx_lam (L'.swapVar y z) _ _ hbody
termination_by i.size
decreasing_by all_goals simp only [Term.size_esub]; omega

/-- Every strict answer is a weak answer. -/
theorem IsStrictAnswer.isWeakAnswer {a : Term V} (h : IsStrictAnswer a) : IsWeakAnswer a := by
  induction h with
  | val hv => exact .val hv
  | esub x ha _ hxfv ih₁ ih₂ =>
    exact .esub_ans x ih₁ ih₂ hxfv (by simp [ha.isAnswer.ofv_eq_empty])

/-- Every strict answer is a weak normal term. -/
theorem IsStrictAnswer.isWeakNormal {a : Term V} (h : IsStrictAnswer a) : IsWeakNormal a :=
  .ans h.isWeakAnswer

private theorem stepWeakSSC_esub_norm {t u : Term V} {x : V}
    (hnt : Relation.IsNormalForm StepWeakSSC t) (hnu : Relation.IsNormalForm StepWeakSSC u)
    (hxofv : x ∉ t.ofv) (hgc : ∀ r', ¬ RootGCVal (.esub t x u) r') :
    Relation.IsNormalForm StepWeakSSC (.esub t x u) := by
  rintro t' (hm | he | hg)
  · rcases stepWeakMult_esub_cases hm with ⟨t₁, ht₁⟩ | ⟨u₁, hu₁⟩
    · exact hnt t₁ (Or.inl ht₁)
    · exact hnu u₁ (Or.inl hu₁)
  · rcases stepWeakExp_esub_cases he with hx | ⟨t₁, ht₁⟩ | ⟨u₁, hu₁⟩
    · exact hxofv hx
    · exact hnt t₁ (Or.inr (Or.inl ht₁))
    · exact hnu u₁ (Or.inr (Or.inl hu₁))
  · rcases stepWeakGCVal_esub_cases hg with hr | ⟨t₁, ht₁⟩ | ⟨u₁, hu₁⟩
    · exact hgc t' hr
    · exact hnt t₁ (Or.inr (Or.inr ht₁))
    · exact hnu u₁ (Or.inr (Or.inr hu₁))

mutual
private theorem isWeakAnswer_isNormalForm {a : Term V} (h : IsWeakAnswer a) :
    Relation.IsNormalForm StepWeakSSC a := by
  cases h with
  | val hv =>
    rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩
    rintro t' (hm | he | hg)
    · exact WeakClosure.not_lam not_rootMult_lam x b t' hm
    · exact WeakClosure.not_lam not_rootExp_lam x b t' he
    · exact WeakClosure.not_lam not_rootGCVal_lam x b t' hg
  | esub_inert x ha hi hx =>
    refine stepWeakSSC_esub_norm (isWeakAnswer_isNormalForm ha) (isInert_isNormalForm hi) hx
      fun r' hr => ?_
    rcases ((exists_rootGCVal_esub_iff _ x _).mp ⟨r', hr⟩).2 with ⟨L, y, b, heq⟩
    exact hi.ne_subCtx_lam L y b heq
  | esub_ans x ha ha' hfv hofv =>
    exact stepWeakSSC_esub_norm (isWeakAnswer_isNormalForm ha) (isWeakAnswer_isNormalForm ha') hofv
      fun r' hr => ((exists_rootGCVal_esub_iff _ x _).mp ⟨r', hr⟩).1 hfv
termination_by 2 * a.size
decreasing_by all_goals simp only [Term.size_esub]; omega

private theorem isInert_isNormalForm {i : Term V} (h : IsInert i) :
    Relation.IsNormalForm StepWeakSSC i := by
  cases h with
  | var x =>
    rintro t' (hm | he | hg)
    · exact WeakClosure.not_var not_rootMult_var x t' hm
    · exact WeakClosure.not_var not_rootExp_var x t' he
    · exact WeakClosure.not_var not_rootGCVal_var x t' hg
  | app hi hn =>
    rintro t' (hm | he | hg)
    · rw [stepWeakMult_iff, WeakClosure.app_iff] at hm
      rcases hm with hr | ⟨t₁, ht₁, _⟩ | ⟨u₁, hu₁, _⟩
      · rcases (exists_rootMult_app_iff _ _).mp ⟨t', hr⟩ with ⟨L, x, b, heq⟩
        exact hi.ne_subCtx_lam L x b heq
      · exact isInert_isNormalForm hi t₁ (Or.inl ht₁)
      · exact isWeakNormal_isNormalForm hn u₁ (Or.inl hu₁)
    · rw [stepWeakExp_iff, WeakClosure.app_iff] at he
      rcases he with hr | ⟨t₁, ht₁, _⟩ | ⟨u₁, hu₁, _⟩
      · exact not_rootExp_app _ _ t' hr
      · exact isInert_isNormalForm hi t₁ (Or.inr (Or.inl ht₁))
      · exact isWeakNormal_isNormalForm hn u₁ (Or.inr (Or.inl hu₁))
    · rw [stepWeakGCVal_iff, WeakClosure.app_iff] at hg
      rcases hg with hr | ⟨t₁, ht₁, _⟩ | ⟨u₁, hu₁, _⟩
      · exact not_rootGCVal_app _ _ t' hr
      · exact isInert_isNormalForm hi t₁ (Or.inr (Or.inr ht₁))
      · exact isWeakNormal_isNormalForm hn u₁ (Or.inr (Or.inr hu₁))
  | esub_inert x hi hi' hx =>
    refine stepWeakSSC_esub_norm (isInert_isNormalForm hi) (isInert_isNormalForm hi') hx
      fun r' hr => ?_
    rcases ((exists_rootGCVal_esub_iff _ x _).mp ⟨r', hr⟩).2 with ⟨L, y, b, heq⟩
    exact hi'.ne_subCtx_lam L y b heq
  | esub_ans x hi ha hfv hofv =>
    exact stepWeakSSC_esub_norm (isInert_isNormalForm hi) (isWeakAnswer_isNormalForm ha) hofv
      fun r' hr => ((exists_rootGCVal_esub_iff _ x _).mp ⟨r', hr⟩).1 hfv
termination_by 2 * i.size
decreasing_by all_goals simp only [Term.size_app, Term.size_esub]; omega

private theorem isWeakNormal_isNormalForm {n : Term V} (h : IsWeakNormal n) :
    Relation.IsNormalForm StepWeakSSC n := by
  match n, h with
  | _, .ans ha => exact isWeakAnswer_isNormalForm ha
  | _, .inert hi => exact isInert_isNormalForm hi
termination_by 2 * n.size + 1
decreasing_by all_goals omega
end

/-- A term `t` is normal for the weak SSC (`StepWeakSSC`) iff `t` is a weak normal term. -/
theorem isNormalForm_stepWeakSSC_iff_isWeakNormal {t : Term V} :
    Relation.IsNormalForm StepWeakSSC t ↔ IsWeakNormal t := by
  constructor
  · intro hnf
    refine Term.induction (P := fun t => Relation.IsNormalForm StepWeakSSC t → IsWeakNormal t)
      ?_ ?_ ?_ ?_ t hnf
    · intro x _; exact .inert (.var x)
    · intro x b _ _; exact .ans (.val ((Term.isValue_iff _).mpr ⟨x, b, rfl⟩))
    · intro t₁ t₂ ih₁ ih₂ hnf'
      have hnf₁ : Relation.IsNormalForm StepWeakSSC t₁ := fun t₁' h =>
        hnf' (.app t₁' t₂) (h.elim (fun hm => Or.inl (hm.appL t₂))
          (fun h' => h'.elim (fun he => Or.inr (Or.inl (he.appL t₂)))
            (fun hg => Or.inr (Or.inr (hg.appL t₂)))))
      have hnf₂ : Relation.IsNormalForm StepWeakSSC t₂ := fun t₂' h =>
        hnf' (.app t₁ t₂') (h.elim (fun hm => Or.inl (hm.appR t₁))
          (fun h' => h'.elim (fun he => Or.inr (Or.inl (he.appR t₁)))
            (fun hg => Or.inr (Or.inr (hg.appR t₁)))))
      cases ih₁ hnf₁ with
      | ans ha =>
        rcases (exists_rootMult_app_iff t₁ t₂).mpr ha.exists_subCtx_lam with ⟨r', hr'⟩
        exact False.elim (hnf' r' (Or.inl (WeakClosure.of_root hr')))
      | inert hi => exact .inert (.app hi (ih₂ hnf₂))
    · intro t₁ x u ih₁ ih₂ hnf'
      have hnf₁ : Relation.IsNormalForm StepWeakSSC t₁ := fun t₁' h =>
        hnf' (.esub t₁' x u) (h.elim (fun hm => Or.inl (hm.esubL x u))
          (fun h' => h'.elim (fun he => Or.inr (Or.inl (he.esubL x u)))
            (fun hg => Or.inr (Or.inr (hg.esubL x u)))))
      have hnf_u : Relation.IsNormalForm StepWeakSSC u := fun u' h =>
        hnf' (.esub t₁ x u') (h.elim (fun hm => Or.inl (hm.esubR t₁ x))
          (fun h' => h'.elim (fun he => Or.inr (Or.inl (he.esubR t₁ x)))
            (fun hg => Or.inr (Or.inr (hg.esubR t₁ x)))))
      have hxofv : x ∉ t₁.ofv := fun hm => by
        rcases (exists_rootExp_esub_iff t₁ x u).mpr hm with ⟨r', hr'⟩
        exact hnf' r' (Or.inr (Or.inl (WeakClosure.of_root hr')))
      cases ih₂ hnf_u with
      | inert hi_u =>
        cases ih₁ hnf₁ with
        | ans ha₁ => exact .ans (.esub_inert x ha₁ hi_u hxofv)
        | inert hi₁ => exact .inert (.esub_inert x hi₁ hi_u hxofv)
      | ans ha_u =>
        have hxfv : x ∈ t₁.fv := by
          by_contra hnot
          rcases (exists_rootGCVal_esub_iff t₁ x u).mpr ⟨hnot, ha_u.exists_subCtx_lam⟩
            with ⟨r', hr'⟩
          exact hnf' r' (Or.inr (Or.inr (WeakClosure.of_root hr')))
        cases ih₁ hnf₁ with
        | ans ha₁ => exact .ans (.esub_ans x ha₁ ha_u hxfv hxofv)
        | inert hi₁ => exact .inert (.esub_ans x hi₁ ha_u hxfv hxofv)
  · exact isWeakNormal_isNormalForm

/-- Every strict answer is a normal form of the weak SSC. -/
theorem IsStrictAnswer.isNormalForm_stepWeakSSC {a : Term V} (h : IsStrictAnswer a) :
    Relation.IsNormalForm StepWeakSSC a :=
  isNormalForm_stepWeakSSC_iff_isWeakNormal.mpr h.isWeakNormal

private theorem IsAnswer.plug_of_plug_lam {L : SubCtx V} {y : V} {b a : Term V}
    (hL : IsAnswer (L.plug (.lam y b))) (ha : IsAnswer a) : IsAnswer (L.plug a) := by
  induction L with
  | hole => simpa using ha
  | esub L' z u ih =>
    rcases IsAnswer.esub_inv (by simpa using hL) with ⟨hL', hu⟩
    simpa using IsAnswer.esub z (ih hL') hu

private theorem IsAnswer.isStrictAnswer_or_stepWeakGCVal {a : Term V} (ha : IsAnswer a) :
    IsStrictAnswer a ∨ ∃ a', StepWeakGCVal a a' ∧ IsAnswer a' := by
  induction ha with
  | val hv => exact Or.inl (.val hv)
  | @esub a₁ a₂ x ha₁ ha₂ ih₁ ih₂ =>
    rcases ih₁ with hsa₁ | ⟨a₁', hstep, ha₁'⟩
    · rcases ih₂ with hsa₂ | ⟨a₂', hstep, ha₂'⟩
      · by_cases hx : x ∈ a₁.fv
        · exact Or.inl (.esub x hsa₁ hsa₂ hx)
        · obtain ⟨L, y, b, hdisj, rfl⟩ := ha₂.exists_subCtx_lam_disjoint a₁.fv
          refine Or.inr ⟨L.plug a₁, WeakClosure.of_root ⟨L, a₁, .lam y b, x,
            (Term.isValue_iff _).mpr ⟨y, b, rfl⟩, hx, hdisj, rfl, rfl⟩,
            ha₂.plug_of_plug_lam ha₁⟩
      · exact Or.inr ⟨.esub a₁ x a₂', hstep.esubR a₁ x, .esub x ha₁ ha₂'⟩
    · exact Or.inr ⟨.esub a₁' x a₂, hstep.esubL x a₂, .esub x ha₁' ha₂⟩

/-- Every answer reduces via weak garbage collection by value to a strict answer. -/
theorem IsAnswer.exists_stepWeakGCVal_to_isStrictAnswer {a : Term V} (ha : IsAnswer a) :
    ∃ sa, Relation.ReflTransGen StepWeakGCVal a sa ∧ IsStrictAnswer sa := by
  suffices h : ∀ n (a : Term V), a.size ≤ n → IsAnswer a →
      ∃ sa, Relation.ReflTransGen StepWeakGCVal a sa ∧ IsStrictAnswer sa from h a.size a le_rfl ha
  intro n; induction n with
  | zero => intro a hle _; exact absurd (lt_of_lt_of_le a.size_pos hle) (Nat.not_lt_zero _)
  | succ n ih =>
    intro a hle ha
    rcases ha.isStrictAnswer_or_stepWeakGCVal with hsa | ⟨a', hstep, ha'⟩
    · exact ⟨a, .refl, hsa⟩
    · have hlt : a'.size < a.size := WeakClosure.size_lt (fun _ _ => RootGCVal.size_lt) hstep
      rcases ih a' (by omega) ha' with ⟨sa, hgc, hsa⟩; exact ⟨sa, .head hstep hgc, hsa⟩

end AnswersAndNormalForms

/-! ### 4. Local Termination -/

section LocalTermination
variable {V : Type u} [DecidableEq V]

/-- Environment-indexed exponential weight on pre-terms. -/
def PreTerm.expWeight (env : V → ℕ) : PreTerm V → ℕ
  | .var x => env x
  | .lam _ _ => 1
  | .app t u => t.expWeight env + u.expWeight env
  | .esub t x u =>
      let wu := u.expWeight env
      t.expWeight (Function.update env x (wu + 1)) + wu

theorem PreTerm.expWeight_def (env : V → ℕ) (e : PreTerm V) :
    e.expWeight env = match e with
      | .var x => env x | .lam _ _ => 1 | .app t u => t.expWeight env + u.expWeight env
      | .esub t x u =>
          let wu := u.expWeight env; t.expWeight (Function.update env x (wu + 1)) + wu := by
  cases e <;> rfl

@[simp] theorem PreTerm.expWeight_var (env : V → ℕ) (x : V) :
    (PreTerm.var x).expWeight env = env x := by rfl

@[simp] theorem PreTerm.expWeight_lam (env : V → ℕ) (x : V) (t : PreTerm V) :
    (PreTerm.lam x t).expWeight env = 1 := by rfl

@[simp] theorem PreTerm.expWeight_app (env : V → ℕ) (t u : PreTerm V) :
    (PreTerm.app t u).expWeight env = t.expWeight env + u.expWeight env := by rfl

@[simp] theorem PreTerm.expWeight_esub (env : V → ℕ) (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).expWeight env =
      t.expWeight (Function.update env x (u.expWeight env + 1)) + u.expWeight env := by rfl

/-- `PreTerm.expWeight` depends only on the values of `env` on shallow free variables. -/
theorem PreTerm.expWeight_eq_of_eqOn_ofv {e : PreTerm V} {env₁ env₂ : V → ℕ}
    (h : ∀ x ∈ e.ofv, env₁ x = env₂ x) : e.expWeight env₁ = e.expWeight env₂ := by
  induction e generalizing env₁ env₂ with
  | var x => exact h x (by simp)
  | lam _ _ => rfl
  | app _ _ iht ihu =>
    simp only [expWeight_app]
    rw [iht fun x hx => h x (by simp [hx]), ihu fun x hx => h x (by simp [hx])]
  | esub _ x _ iht ihu =>
    simp only [expWeight_esub, ihu fun y hy => h y (by simp [hy])]
    congr 1; refine iht fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]; exact h y (by simp [hyx, hy])

/-- `PreTerm.expWeight` transforms equivariantly under variable permutations. -/
theorem PreTerm.expWeight_perm (π : Equiv.Perm V) (env : V → ℕ) (e : PreTerm V) :
    (e.perm π).expWeight env = e.expWeight (env ∘ π) := by
  induction e generalizing env with
  | var _ => simp
  | lam _ _ => simp
  | app _ _ iht ihu => simp [iht, ihu]
  | esub _ x _ iht ihu =>
    simp only [perm_esub, expWeight_esub, ihu]; congr 1; rw [iht]; congr 1
    funext y; by_cases hyx : y = x
    · subst hyx; simp
    · have hpy : π y ≠ π x := fun h => hyx (π.injective h)
      simp [Function.update_of_ne hyx, Function.update_of_ne hpy]

variable [Infinite V]

/-- α-equivalent pre-terms have identical exponential weights under any environment. -/
theorem AlphaEq.expWeight_eq {e₁ e₂ : PreTerm V} (h : AlphaEq e₁ e₂) :
    ∀ env : V → ℕ, e₁.expWeight env = e₂.expWeight env := by
  induction h with
  | var _ | lam _ _ _ => intro _; rfl
  | app _ _ ih₁ ih₂ => intro env; simp [ih₁ env, ih₂ env]
  | @esub x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    intro env; simp only [PreTerm.expWeight_esub, ih₂ env]; congr 1
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (L ∪ t₁.ofv ∪ t₂.ofv ∪ {x₁, x₂})
    have hzL : z ∉ L := fun h' => hz (by simp [h'])
    have hzt₁ : z ∉ t₁.ofv := fun h' => hz (by simp [h'])
    have hzt₂ : z ∉ t₂.ofv := fun h' => hz (by simp [h'])
    set w := u₂.expWeight env + 1
    have hstep := ih₁ z hzL (Function.update env z w)
    rw [PreTerm.swapVar_apply, PreTerm.expWeight_perm,
      PreTerm.swapVar_apply, PreTerm.expWeight_perm] at hstep
    have heq : ∀ (x : V) (t : PreTerm V), z ∉ t.ofv →
        t.expWeight (Function.update env x w) =
          t.expWeight (Function.update env z w ∘ Equiv.swap x z) := by
      intro x t hzt; refine PreTerm.expWeight_eq_of_eqOn_ofv fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · have hyz : y ≠ z := fun h' => hzt (h' ▸ hy)
        simp [Function.update_of_ne hyx, Function.update_of_ne hyz,
          Equiv.swap_apply_of_ne_of_ne hyx hyz]
    rw [heq x₁ t₁ hzt₁, hstep, ← heq x₂ t₂ hzt₂]

/-- Environment-indexed exponential weight lifted to α-equivalence classes `Term V`. -/
def Term.expWeight (env : V → ℕ) : Term V → ℕ :=
  Quotient.lift (PreTerm.expWeight env)
    (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).expWeight_eq env)

theorem Term.expWeight_def (env : V → ℕ) :
    (Term.expWeight env : Term V → ℕ) =
      Quotient.lift (PreTerm.expWeight env)
        (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).expWeight_eq env) := by rfl

@[simp] theorem Term.expWeight_mk (env : V → ℕ) (e : PreTerm V) :
    (Term.mk e).expWeight env = e.expWeight env := by rw [Term.mk_def]; rfl

@[simp] theorem Term.expWeight_var (env : V → ℕ) (x : V) :
    (Term.var x).expWeight env = env x := by
  rw [← Term.mk_var, Term.expWeight_mk, PreTerm.expWeight_var]

@[simp] theorem Term.expWeight_lam (env : V → ℕ) (x : V) (t : Term V) :
    (Term.lam x t).expWeight env = 1 := by
  obtain ⟨e, rfl⟩ :=
    Term.mk_surjective t; rw [← Term.mk_lam, Term.expWeight_mk, PreTerm.expWeight_lam]

@[simp] theorem Term.expWeight_app (env : V → ℕ) (t u : Term V) :
    (Term.app t u).expWeight env = t.expWeight env + u.expWeight env := by
  obtain ⟨e₁, rfl⟩ := Term.mk_surjective t; obtain ⟨e₂, rfl⟩ := Term.mk_surjective u
  rw [← Term.mk_app, Term.expWeight_mk, PreTerm.expWeight_app, Term.expWeight_mk, Term.expWeight_mk]

@[simp] theorem Term.expWeight_esub (env : V → ℕ) (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).expWeight env =
      t.expWeight (Function.update env x (u.expWeight env + 1)) + u.expWeight env := by
  obtain ⟨e₁, rfl⟩ := Term.mk_surjective t; obtain ⟨e₂, rfl⟩ := Term.mk_surjective u
  rw [← Term.mk_esub, Term.expWeight_mk, PreTerm.expWeight_esub, Term.expWeight_mk,
    Term.expWeight_mk]

/-- `Term.expWeight` depends only on the values of `env` on shallow free variables. -/
theorem Term.expWeight_eq_of_eqOn_ofv {t : Term V} {env₁ env₂ : V → ℕ}
    (h : ∀ x ∈ t.ofv, env₁ x = env₂ x) : t.expWeight env₁ = t.expWeight env₂ := by
  obtain ⟨e, rfl⟩ := Term.mk_surjective t
  rw [Term.expWeight_mk, Term.expWeight_mk]
  exact PreTerm.expWeight_eq_of_eqOn_ofv fun x hx => h x (by simpa using hx)

/-- `Term.expWeight` transforms equivariantly under variable permutations. -/
theorem Term.expWeight_perm (π : Equiv.Perm V) (env : V → ℕ) (t : Term V) :
    (t.perm π).expWeight env = t.expWeight (env ∘ π) := by
  obtain ⟨e, rfl⟩ := Term.mk_surjective t
  rw [Term.perm_mk, Term.expWeight_mk, Term.expWeight_mk, PreTerm.expWeight_perm]

/-- `Term.expWeight` is pointwise monotone in the variable-weight environment. -/
theorem Term.expWeight_mono {t : Term V} {env₁ env₂ : V → ℕ} (h : ∀ x, env₁ x ≤ env₂ x) :
    t.expWeight env₁ ≤ t.expWeight env₂ := by
  refine Term.induction
    (P := fun t => ∀ env₁ env₂, (∀ x, env₁ x ≤ env₂ x) → t.expWeight env₁ ≤ t.expWeight env₂)
    ?_ ?_ ?_ ?_ t env₁ env₂ h
  · intro x _ _ h'; simp [h' x]
  · intro _ _ _ _ _ _; simp
  · intro _ _ ih₁ ih₂ _ _ h'; simp only [Term.expWeight_app]
    exact Nat.add_le_add (ih₁ _ _ h') (ih₂ _ _ h')
  · intro _ x _ iht ihu env₁' env₂' h'; simp only [Term.expWeight_esub]
    have hu := ihu env₁' env₂' h'
    refine Nat.add_le_add (iht _ _ fun y => ?_) hu
    by_cases hyx : y = x
    · subst hyx; simp; omega
    · simp only [Function.update_of_ne hyx]; exact h' y

private theorem WeakCtx.expWeight_plug_lt (W : WeakCtx V) {t₁ t₂ : Term V} {env : V → ℕ}
    (h : ∀ env' : V → ℕ, (∀ z, z ∉ W.capturedVars → env' z = env z) →
      t₂.expWeight env' < t₁.expWeight env') :
    (W.plug t₂).expWeight env < (W.plug t₁).expWeight env := by
  induction W generalizing env with
  | hole => simpa using h env fun _ _ => rfl
  | appL W₁ u ih =>
    simp only [WeakCtx.plug_appL, Term.expWeight_app]
    exact Nat.add_lt_add_right (ih fun env' ha => h env' (by simpa using ha)) _
  | appR s W₁ ih =>
    simp only [WeakCtx.plug_appR, Term.expWeight_app]
    exact Nat.add_lt_add_left (ih fun env' ha => h env' (by simpa using ha)) _
  | esubL W₁ y u ih =>
    simp only [WeakCtx.plug_esubL, Term.expWeight_esub]
    refine Nat.add_lt_add_right (ih fun env' ha => h env' fun z hz => ?_) _
    have hzy : z ≠ y := fun heq => hz (by simp [heq])
    have hzW₁ : z ∉ W₁.capturedVars := fun hm => hz (by simp [hm])
    rw [ha z hzW₁, Function.update_of_ne hzy]
  | esubR s y W₁ ih =>
    simp only [WeakCtx.plug_esubR, Term.expWeight_esub]
    have hlt := ih fun env' ha => h env' (by simpa using ha)
    refine Nat.add_lt_add_of_le_of_lt (Term.expWeight_mono fun z => ?_) hlt
    by_cases hzy : z = y
    · subst hzy; simp; omega
    · simp [Function.update_of_ne hzy]

/-- `StepWeakMult` strictly decreases structural size. -/
theorem StepWeakMult.size_lt {t t' : Term V} (h : StepWeakMult t t') : t'.size < t.size :=
  WeakClosure.size_lt (fun _ _ => RootMult.size_lt) h

/-- Weak multiplicative reduction is terminating. -/
theorem isTerminating_stepWeakMult : Relation.IsTerminating (StepWeakMult (V := V)) :=
  Relation.isTerminating_of_measure Term.size (fun _ _ => StepWeakMult.size_lt)

/-- `StepWeakGCVal` strictly decreases structural size. -/
theorem StepWeakGCVal.size_lt {t t' : Term V} (h : StepWeakGCVal t t') : t'.size < t.size :=
  WeakClosure.size_lt (fun _ _ => RootGCVal.size_lt) h

/-- Weak garbage collection by value is terminating. -/
theorem isTerminating_stepWeakGCVal : Relation.IsTerminating (StepWeakGCVal (V := V)) :=
  Relation.isTerminating_of_measure Term.size (fun _ _ => StepWeakGCVal.size_lt)

/-- `StepWeakExp` strictly decreases `Term.expWeight env` for every environment `env`. -/
theorem StepWeakExp.expWeight_lt (env : V → ℕ) {t t' : Term V} (h : StepWeakExp t t') :
    t'.expWeight env < t.expWeight env := by
  rcases h with ⟨W₀, r, r', hr, rfl, rfl⟩
  refine W₀.expWeight_plug_lt fun env₀ _ => ?_
  rcases hr with ⟨W, x, u, _, hxW, hdisj, rfl, rfl⟩
  simp only [Term.expWeight_esub]
  refine Nat.add_lt_add_right (W.expWeight_plug_lt fun env' hagree => ?_) _
  have hx : env' x = u.expWeight env₀ + 1 := by rw [hagree x hxW, Function.update_self]
  have hu : u.expWeight env' = u.expWeight env₀ := by
    refine Term.expWeight_eq_of_eqOn_ofv fun z hz => ?_
    have hnot : z ∉ insert x W.capturedVars := Finset.disjoint_right.mp hdisj (u.ofv_subset_fv hz)
    rw [hagree z (fun hm => hnot (by simp [hm])),
      Function.update_of_ne (fun heq => hnot (by simp [heq]))]
  simp only [Term.expWeight_var, hx, hu]; omega

/-- Weak exponential reduction is terminating. -/
theorem isTerminating_stepWeakExp : Relation.IsTerminating (StepWeakExp (V := V)) :=
  Relation.isTerminating_of_measure (Term.expWeight fun _ => 0)
    (fun _ _ => StepWeakExp.expWeight_lt fun _ => 0)

end LocalTermination

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsAnswer` on `V = ℕ`. -/
theorem exists_isAnswer_and_not_isAnswer :
    IsAnswer (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) ∧
      ¬ IsAnswer (.esub (.lam (0 : ℕ) (.var 0)) 1 (.var 2)) := by
  refine ⟨.esub 1 (.val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩))
      (.val ((Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩)), fun h => ?_⟩
  have hvar : IsAnswer (Term.var (2 : ℕ)) := (IsAnswer.esub_inv h).2
  generalize heq : Term.var (2 : ℕ) = s at hvar
  cases hvar with
  | val hv =>
    rcases (Term.isValue_iff _).mp hv with ⟨x, b, hlam⟩
    exact Term.var_ne_lam 2 x b (heq.trans hlam)
  | esub _ _ _ => exact Term.var_ne_esub 2 _ _ _ heq

/-- Positive and negative witnesses separating `IsStrictAnswer` from `IsAnswer` on `V = ℕ`. -/
theorem exists_isStrictAnswer_and_not_isStrictAnswer :
    IsStrictAnswer (.esub (.lam (0 : ℕ) (.var 1)) 1 (.lam 2 (.var 2))) ∧
      IsAnswer (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) ∧
      ¬ IsStrictAnswer (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) := by
  refine ⟨.esub 1 (.val ((Term.isValue_iff _).mpr ⟨0, .var 1, rfl⟩))
      (.val ((Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩)) (by simp),
    .esub 1 (.val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩))
      (.val ((Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩)), fun h => ?_⟩
  have hmem : (1 : ℕ) ∈ (Term.lam (0 : ℕ) (.var 0)).fv := (IsStrictAnswer.esub_inv h).2.2
  simp at hmem

/-- Positive and negative witnesses for `StepWeakMult` on `V = ℕ` (including weakness under λ). -/
theorem exists_stepWeakMult_and_not_stepWeakMult :
    StepWeakMult (.app (.lam (0 : ℕ) (.var 0)) (.var 1)) (.esub (.var 0) 0 (.var 1)) ∧
      ¬ ∃ t', StepWeakMult (.lam (0 : ℕ) (.app (.lam 1 (.var 1)) (.var 0))) t' := by
  refine ⟨WeakClosure.of_root ⟨.hole, 0, .var 0, .var 1, by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨t', h⟩; exact WeakClosure.not_lam not_rootMult_lam 0 _ t' h

/-- Positive and negative witnesses for `StepWeakExp` on `V = ℕ` (including shallowness under λ). -/
theorem exists_stepWeakExp_and_not_stepWeakExp :
    StepWeakExp (.esub (.var (0 : ℕ)) 0 (.var 1)) (.esub (.var 1) 0 (.var 1)) ∧
      ¬ ∃ t', StepWeakExp (.esub (.lam (0 : ℕ) (.var 1)) 1 (.var 2)) t' := by
  refine ⟨WeakClosure.of_root ⟨.hole, 0, .var 1, trivial, by simp, by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨t', h⟩
  rcases stepWeakExp_esub_cases h with h1 | ⟨t₁, ht₁⟩ | ⟨u₁, hu₁⟩
  · simp at h1
  · exact WeakClosure.not_lam not_rootExp_lam 0 _ t₁ ht₁
  · exact WeakClosure.not_var not_rootExp_var 2 u₁ hu₁

/-- Positive and negative witnesses for `StepWeakGCVal` on `V = ℕ`. -/
theorem exists_stepWeakGCVal_and_not_stepWeakGCVal :
    StepWeakGCVal (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) (.lam 0 (.var 0)) ∧
      ¬ ∃ t', StepWeakGCVal (.esub (.lam (0 : ℕ) (.var 0)) 1 (.var 2)) t' := by
  refine ⟨WeakClosure.of_root ⟨.hole, .lam 0 (.var 0), .lam 2 (.var 2), 1,
    (Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩, by simp, by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨t', h⟩
  have hwa : IsWeakAnswer (.esub (.lam (0 : ℕ) (.var 0)) 1 (.var 2)) :=
    .esub_inert 1 (.val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩)) (.var 2) (by simp)
  exact isNormalForm_stepWeakSSC_iff_isWeakNormal.mpr (.ans hwa) t' (Or.inr (Or.inr h))

end Witnesses

end LinearSubstitutionCalculus
