module

public import PaperLib.Logic.ProofTheory.TermComplexity.DerivationHeight

/-!
# Polymorphic Lexicographic Path Orders and Kruskal–Buchholz Termination

This module develops the unified polymorphic lexicographic path order on Mathlib's
`FirstOrder.Language.Term` (`FirstOrderTerm` / `GroundTerm`), its structural, strict-order,
relabelling, substitution, and rewrite-simulation properties, the Kruskal–Buchholz termination
theorem on accessible function symbols and well-founded signatures, and strong normalization of
oriented finite term rewriting systems:

1. **Polymorphic lexicographic path order (`LpoLT`, `ReducesUnderLpo`)**:
   unified recursive definition on `s.size + t.size` for arbitrary variable types `V` (specializing
   at `V = Empty` to `GroundTerm F ar`), kernel-reducible decidability (`LpoLT.instDecidableRel`),
   variable/function characterizations via `Relation.TupleLex` (`lpoLT_var_iff`, `lpoLT_func_iff`),
   and rule orientation for finite term rewriting systems (`ReducesUnderLpo`).
2. **Order, relabelling, substitution, and rewrite-simulation properties**: subterm dominance
   (`LpoLT.arg_lt`, `LpoLT.sub_of_lt_arg`), single-argument context monotonicity
   (`LpoLT.func_congr_arg_of_trans`, `LpoLT.func_congr_arg`), strict-order laws (`LpoLT.trans`,
   `LpoLT.irrefl`, `LpoLT.instIsTrans`, `LpoLT.instIsStrictOrder`), variable inclusion
   (`LpoLT.vars_subset`, `ReducesUnderLpo.isVarPreservingTRS`), polymorphic substitution stability
   (`LpoLT.subst_lt`), injective relabelling invariance (`LpoLT.relabel_iff`,
   `lpoLT_relabel_empty_iff`), and single-step rewrite simulation (`lpoLT_of_rewriteStep`).
3. **Kruskal–Buchholz termination**: accessibility closure under `f ∈ Relation.wellFoundedPart prec`
   (`mem_wellFoundedPart_lpoLT_func`), global well-foundedness (`wellFounded_lpoLT`), and strong
   normalization (`wellFounded_rewriteStep_of_reducesUnderLpo`,
   `isTerminating_rewriteStep_of_reducesUnderLpo`).

## Main declarations

- `LpoLT`, `lpoLT_def`, `LpoLT.instDecidableRel`, `lpoLT_var_iff`, `lpoLT_func_iff`, `LpoLT.trans`,
  `LpoLT.irrefl`, `LpoLT.instIsTrans`, `LpoLT.instIsStrictOrder`, `LpoLT.func_congr_arg`,
  `LpoLT.vars_subset`, `LpoLT.subst_lt`, `LpoLT.relabel_iff`, `lpoLT_relabel_empty_iff`,
  `ReducesUnderLpo`, `reducesUnderLpo_def`, `reducesUnderLpo_iff`
- `mem_wellFoundedPart_lpoLT_func`, `wellFounded_lpoLT`, `lpoLT_of_rewriteStep`,
  `wellFounded_rewriteStep_of_reducesUnderLpo`, `isTerminating_rewriteStep_of_reducesUnderLpo`
-/

@[expose] public section

private lemma term_size_ind {F : Type*} {ar : F → ℕ} {V : Type*}
    (P : FirstOrderTerm F ar V → Prop)
    (hstep : ∀ t, (∀ s : FirstOrderTerm F ar V, s.size < t.size → P s) → P t)
    (t : FirstOrderTerm F ar V) : P t :=
  (InvImage.wf FirstOrder.Language.Term.size wellFounded_lt).induction t hstep

private lemma term_pair_size_ind {F : Type*} {ar : F → ℕ} {V : Type*}
    (P : FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop)
    (hstep : ∀ s t, (∀ s' t', s'.size + t'.size < s.size + t.size → P s' t') → P s t)
    (s t : FirstOrderTerm F ar V) : P s t :=
  (InvImage.wf (fun p : FirstOrderTerm F ar V × FirstOrderTerm F ar V ↦ p.1.size + p.2.size)
    wellFounded_lt).induction (C := fun p ↦ P p.1 p.2) (s, t)
    fun ⟨u, v⟩ ih ↦ hstep u v fun s' t' hlt ↦ ih (s', t') hlt

private lemma term_triple_size_ind {F : Type*} {ar : F → ℕ} {V : Type*}
    (P : FirstOrderTerm F ar V → FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop)
    (hstep : ∀ u s t,
      (∀ u' s' t', u'.size + s'.size + t'.size < u.size + s.size + t.size → P u' s' t') →
      P u s t)
    (u s t : FirstOrderTerm F ar V) : P u s t :=
  (InvImage.wf
    (fun p : FirstOrderTerm F ar V × FirstOrderTerm F ar V × FirstOrderTerm F ar V ↦
      p.1.size + p.2.1.size + p.2.2.size)
    wellFounded_lt).induction (C := fun p ↦ P p.1 p.2.1 p.2.2) (u, s, t)
    fun ⟨x, y, z⟩ ih ↦ hstep x y z fun u' s' t' hlt ↦ ih (u', s', t') hlt

private lemma ofArity_size_lt_func {F : Type*} {ar : F → ℕ} {V : Type*} (f : F)
    (a : Fin (ar f) → FirstOrderTerm F ar V) (i : Fin (ar f)) :
    (a i).size < (FirstOrderTerm.func f a).size :=
  FirstOrder.Language.Term.size_lt_func (FirstOrder.Language.ofArityFunc f) a i

private lemma ofArity_func_inj {F : Type*} {ar : F → ℕ} {V : Type*} {g f : F}
    {b : Fin (ar g) → FirstOrderTerm F ar V} {a : Fin (ar f) → FirstOrderTerm F ar V}
    (h : FirstOrderTerm.func g b = FirstOrderTerm.func f a) :
    ∃ _ : g = f, HEq b a := by
  change FirstOrder.Language.Term.func (FirstOrder.Language.ofArityFunc g) b =
    FirstOrder.Language.Term.func (FirstOrder.Language.ofArityFunc f) a at h
  simp only [FirstOrder.Language.Term.func.injEq] at h
  rcases h with ⟨har, hfg, hba⟩
  have hgf : g = f := by
    have hval : ∀ {m n : ℕ} {x : {x : F // ar x = m}} {y : {y : F // ar y = n}},
        m = n → HEq x y → x.1 = y.1 := by
      rintro m _ x y rfl hxy
      exact congrArg Subtype.val (eq_of_heq hxy)
    exact hval har hfg
  exact ⟨hgf, hba⟩

private lemma term_relabel_eq_subst {L : FirstOrder.Language} {V W : Type*}
    (g : V → W) (t : L.Term V) :
    t.relabel g = t.subst (fun x ↦ .var (g x)) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.subst, ih]

section LexicographicPathOrder

variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Polymorphic lexicographic path order $s <_{\mathrm{lpo}} t$ on `FirstOrderTerm F ar V`
(specializing at `V = Empty` to `GroundTerm F ar`) induced by a precedence `prec : F → F → Prop`. -/
def LpoLT (prec : F → F → Prop) : FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop
  | _, .var _ => False
  | .var x, FirstOrder.Language.Term.func _ a =>
    ∃ i, FirstOrder.Language.Term.var x = a i ∨ LpoLT prec (.var x) (a i)
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    (∃ i, FirstOrder.Language.Term.func g b = a i ∨
      LpoLT prec (FirstOrder.Language.Term.func g b) (a i)) ∨
    (∃ hfg : f.1 = g.1,
      let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
      (∃ i,
        (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
        LpoLT prec (b (Fin.cast hl i)) (a i)) ∧
      ∀ j, LpoLT prec (b j) (FirstOrder.Language.Term.func f a)) ∨
    (prec g.1 f.1 ∧ ∀ j, LpoLT prec (b j) (FirstOrder.Language.Term.func f a))
termination_by s t => s.size + t.size
decreasing_by
  · exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func _ a i) _
  · exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func f a i) _
  · exact Nat.add_lt_add (FirstOrder.Language.Term.size_lt_func g b (Fin.cast hl i))
      (FirstOrder.Language.Term.size_lt_func f a i)
  · exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func g b j) _
  · exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func g b j) _

/-- Definitional unfolding equation for `LpoLT`. -/
theorem lpoLT_def (prec : F → F → Prop) (s t : FirstOrderTerm F ar V) :
    LpoLT prec s t = match s, t with
      | _, .var _ => False
      | .var x, FirstOrder.Language.Term.func _ a =>
        ∃ i, FirstOrder.Language.Term.var x = a i ∨ LpoLT prec (.var x) (a i)
      | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
        (∃ i, FirstOrder.Language.Term.func g b = a i ∨
          LpoLT prec (FirstOrder.Language.Term.func g b) (a i)) ∨
        (∃ hfg : f.1 = g.1,
          let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
          (∃ i,
            (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
            LpoLT prec (b (Fin.cast hl i)) (a i)) ∧
          ∀ j, LpoLT prec (b j) (FirstOrder.Language.Term.func f a)) ∨
        (prec g.1 f.1 ∧ ∀ j, LpoLT prec (b j) (FirstOrder.Language.Term.func f a)) := by
  cases s <;> cases t <;> conv_lhs => rw [LpoLT]

namespace LpoLT

/-- Kernel-reducible decidability of `LpoLT prec` under `[DecidableEq F] [DecidableEq V]
[DecidableRel prec]`. -/
@[instance_reducible]
def instDecidableRel [DecidableEq F] [DecidableEq V] (prec : F → F → Prop)
    [DecidableRel prec] : DecidableRel (LpoLT (ar := ar) (V := V) prec)
  | s, .var x => isFalse fun h ↦ by
      rw [lpoLT_def] at h
      cases s <;> exact h
  | .var x, FirstOrder.Language.Term.func f a =>
    let d1 := fun i ↦ instDecidableRel prec (.var x) (a i)
    let _ := d1
    decidable_of_iff _
      (Eq.to_iff (lpoLT_def prec (.var x) (FirstOrder.Language.Term.func f a))).symm
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    let d1 := fun i ↦ instDecidableRel prec (FirstOrder.Language.Term.func g b) (a i)
    let d2 := fun j ↦ instDecidableRel prec (b j) (FirstOrder.Language.Term.func f a)
    let d3 := fun (hfg : f.1 = g.1) i ↦
      instDecidableRel prec
        (b (Fin.cast (f.2.symm.trans ((congrArg ar hfg).trans g.2)) i)) (a i)
    let dlex : Decidable (∃ hfg : f.1 = g.1,
        let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
        (∃ i,
          (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
          LpoLT prec (b (Fin.cast hl i)) (a i)) ∧
        ∀ j, LpoLT prec (b j) (FirstOrder.Language.Term.func f a)) :=
      if hfg : f.1 = g.1 then
        let _ := d2; let _ := d3 hfg
        decidable_of_iff _ ⟨fun h ↦ ⟨hfg, h⟩, fun ⟨_, h⟩ ↦ h⟩
      else isFalse fun ⟨h, _⟩ ↦ hfg h
    let _ := d1; let _ := d2; let _ := dlex
    decidable_of_iff _
      (Eq.to_iff
        (lpoLT_def prec (FirstOrder.Language.Term.func g b)
          (FirstOrder.Language.Term.func f a))).symm
termination_by s t => s.size + t.size
decreasing_by
  · exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func f a i) _
  · exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func f a i) _
  · exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func g b j) _
  · exact Nat.add_lt_add
      (FirstOrder.Language.Term.size_lt_func g b
        (Fin.cast (f.2.symm.trans ((congrArg ar hfg).trans g.2)) i))
      (FirstOrder.Language.Term.size_lt_func f a i)

attribute [instance] instDecidableRel

end LpoLT

/-- No term precedes a variable under `LpoLT`. -/
@[simp, grind =]
theorem lpoLT_var_iff {prec : F → F → Prop} {s : FirstOrderTerm F ar V} {x : V} :
    LpoLT prec s (.var x) ↔ False := by
  cases s <;> exact Eq.to_iff (lpoLT_def prec _ (.var x))

/-- Three-clause characterization of `LpoLT prec s (FirstOrderTerm.func f a)`. -/
@[grind =]
theorem lpoLT_func_iff {prec : F → F → Prop} {s : FirstOrderTerm F ar V} {f : F}
    {a : Fin (ar f) → FirstOrderTerm F ar V} :
    LpoLT prec s (FirstOrderTerm.func f a) ↔
      (∃ i : Fin (ar f), s = a i ∨ LpoLT prec s (a i)) ∨
      (∃ b : Fin (ar f) → FirstOrderTerm F ar V, s = FirstOrderTerm.func f b ∧
        Relation.TupleLex (LpoLT prec) b a ∧
        ∀ j : Fin (ar f), LpoLT prec (b j) (FirstOrderTerm.func f a)) ∨
      (∃ (g : F) (b : Fin (ar g) → FirstOrderTerm F ar V), s = FirstOrderTerm.func g b ∧
        prec g f ∧ ∀ j : Fin (ar g), LpoLT prec (b j) (FirstOrderTerm.func f a)) := by
  cases s with
  | var x =>
    rw [lpoLT_def]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩)
    · exact h
    · cases heq
    · cases heq
  | func g b =>
    rcases g with ⟨g, rfl⟩
    rw [lpoLT_def]
    refine ⟨?_, ?_⟩
    · rintro (hsub | ⟨hfg, hlex, hall⟩ | ⟨hprec, hall⟩)
      · exact Or.inl hsub
      · cases hfg
        exact Or.inr (Or.inl ⟨b, rfl, Relation.tupleLex_iff.mpr hlex, hall⟩)
      · exact Or.inr (Or.inr ⟨g, b, rfl, hprec, hall⟩)
    · rintro (hsub | ⟨b', heq, hlex, hall⟩ | ⟨g', b', heq, hprec, hall⟩)
      · exact Or.inl hsub
      · obtain ⟨rfl, hba⟩ := ofArity_func_inj heq
        obtain rfl := eq_of_heq hba
        exact Or.inr (Or.inl ⟨rfl, Relation.tupleLex_iff.mp hlex, hall⟩)
      · obtain ⟨rfl, hba⟩ := ofArity_func_inj heq
        obtain rfl := eq_of_heq hba
        exact Or.inr (Or.inr ⟨hprec, hall⟩)

/-- Immediate subterm dominance for `LpoLT`: `LpoLT prec (a i) (FirstOrderTerm.func f a)`. -/
theorem LpoLT.arg_lt {prec : F → F → Prop} (f : F) (a : Fin (ar f) → FirstOrderTerm F ar V)
    (i : Fin (ar f)) : LpoLT prec (a i) (FirstOrderTerm.func f a) :=
  lpoLT_func_iff.mpr (Or.inl ⟨i, Or.inl rfl⟩)

/-- Strict subterm step for `LpoLT`:
`LpoLT prec s (a i)` implies `LpoLT prec s (FirstOrderTerm.func f a)`. -/
theorem LpoLT.sub_of_lt_arg {prec : F → F → Prop} {s : FirstOrderTerm F ar V} {f : F}
    {a : Fin (ar f) → FirstOrderTerm F ar V} (i : Fin (ar f)) (h : LpoLT prec s (a i)) :
    LpoLT prec s (FirstOrderTerm.func f a) :=
  lpoLT_func_iff.mpr (Or.inl ⟨i, Or.inr h⟩)

/-- If `LpoLT prec r l`, then `l` is a non-variable function application. -/
theorem LpoLT.exists_func_of_lt {prec : F → F → Prop} {r l : FirstOrderTerm F ar V}
    (h : LpoLT prec r l) :
    ∃ (f : F) (a : Fin (ar f) → FirstOrderTerm F ar V), l = FirstOrderTerm.func f a := by
  cases l with
  | var _ => exact False.elim (lpoLT_var_iff.mp h)
  | func f a =>
    rcases f with ⟨f, rfl⟩
    exact ⟨f, a, rfl⟩

/-- Transitivity of `LpoLT prec` on `FirstOrderTerm F ar V` when `prec` is transitive on `F`. -/
theorem LpoLT.trans {prec : F → F → Prop} (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    {u s t : FirstOrderTerm F ar V} (hus : LpoLT prec u s) (hst : LpoLT prec s t) :
    LpoLT prec u t := by
  refine term_triple_size_ind (fun u s t ↦ LpoLT prec u s → LpoLT prec s t → LpoLT prec u t)
    (fun u s t ih hus hst ↦ ?_) u s t hus hst
  cases t with
  | var _ => exact False.elim (lpoLT_var_iff.mp hst)
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoLT_func_iff.mp hst with
      ⟨i, rfl | hsai⟩ | ⟨b, rfl, hlex_ba, hbf⟩ | ⟨g, b, rfl, hgf, hbf⟩
    · exact LpoLT.sub_of_lt_arg i hus
    · exact LpoLT.sub_of_lt_arg i
        (ih u s (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hus hsai)
    · have hfb := lpoLT_func_iff.mpr (Or.inr (Or.inl ⟨b, rfl, hlex_ba, hbf⟩))
      rcases lpoLT_func_iff.mp hus with
        ⟨j, rfl | hubj⟩ | ⟨c, rfl, hlex_cb, hcb⟩ | ⟨k, c, rfl, hkf, hcb⟩
      · exact hbf j
      · exact ih u (b j) (FirstOrderTerm.func f a)
          (Nat.add_lt_add_right (Nat.add_lt_add_left (ofArity_size_lt_func f b j) _) _)
          hubj (hbf j)
      · refine lpoLT_func_iff.mpr (Or.inr (Or.inl ⟨c, rfl, ?_, fun j ↦
          ih (c j) (FirstOrderTerm.func f b) (FirstOrderTerm.func f a)
            (Nat.add_lt_add_right (Nat.add_lt_add_right (ofArity_size_lt_func f c j) _) _)
            (hcb j) hfb⟩))
        rcases Relation.tupleLex_iff.mp hlex_cb with ⟨i₁, hpre₁, hlt₁⟩
        rcases Relation.tupleLex_iff.mp hlex_ba with ⟨i₂, hpre₂, hlt₂⟩
        rw [Relation.tupleLex_iff]
        rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
        · exact ⟨i₁, fun m hm ↦ (hpre₁ m hm).trans (hpre₂ m (hm.trans h12)), hpre₂ i₁ h12 ▸ hlt₁⟩
        · exact ⟨i₁, fun m hm ↦ (hpre₁ m hm).trans (hpre₂ m hm),
            ih (c i₁) (b i₁) (a i₁)
              (Nat.add_lt_add
                (Nat.add_lt_add (ofArity_size_lt_func f c i₁) (ofArity_size_lt_func f b i₁))
                (ofArity_size_lt_func f a i₁))
              hlt₁ hlt₂⟩
        · exact ⟨i₂, fun m hm ↦ (hpre₁ m (hm.trans h21)).trans (hpre₂ m hm),
            (hpre₁ i₂ h21).symm ▸ hlt₂⟩
      · exact lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨k, c, rfl, hkf, fun j ↦
          ih (c j) (FirstOrderTerm.func f b) (FirstOrderTerm.func f a)
            (Nat.add_lt_add_right (Nat.add_lt_add_right (ofArity_size_lt_func k c j) _) _)
            (hcb j) hfb⟩))
    · have hgb := lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨g, b, rfl, hgf, hbf⟩))
      rcases lpoLT_func_iff.mp hus with
        ⟨j, rfl | hubj⟩ | ⟨c, rfl, _, hcb⟩ | ⟨k, c, rfl, hkg, hcb⟩
      · exact hbf j
      · exact ih u (b j) (FirstOrderTerm.func f a)
          (Nat.add_lt_add_right (Nat.add_lt_add_left (ofArity_size_lt_func g b j) _) _)
          hubj (hbf j)
      · exact lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨g, c, rfl, hgf, fun j ↦
          ih (c j) (FirstOrderTerm.func g b) (FirstOrderTerm.func f a)
            (Nat.add_lt_add_right (Nat.add_lt_add_right (ofArity_size_lt_func g c j) _) _)
            (hcb j) hgb⟩))
      · exact lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨k, c, rfl, htrans hkg hgf, fun j ↦
          ih (c j) (FirstOrderTerm.func g b) (FirstOrderTerm.func f a)
            (Nat.add_lt_add_right (Nat.add_lt_add_right (ofArity_size_lt_func k c j) _) _)
            (hcb j) hgb⟩))

/-- Irreflexivity of `LpoLT prec` on `FirstOrderTerm F ar V` when `prec` is irreflexive and
transitive on `F`. -/
theorem LpoLT.irrefl {prec : F → F → Prop} (hirr : ∀ f : F, ¬ prec f f)
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z) (t : FirstOrderTerm F ar V) :
    ¬ LpoLT prec t t := by
  refine term_size_ind (fun u ↦ ¬ LpoLT prec u u) (fun u ih htt ↦ ?_) t
  cases u with
  | var _ => exact lpoLT_var_iff.mp htt
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoLT_func_iff.mp htt with
      ⟨i, heq | hlt⟩ | ⟨b, heq, hlex, _⟩ | ⟨g, b, heq, hprec, _⟩
    · exact Nat.lt_irrefl _ (heq ▸ ofArity_size_lt_func f a i)
    · exact ih (a i) (ofArity_size_lt_func f a i)
        (LpoLT.trans htrans (LpoLT.arg_lt f a i) hlt)
    · obtain ⟨_, hba⟩ := ofArity_func_inj heq
      obtain rfl := eq_of_heq hba
      rcases Relation.tupleLex_iff.mp hlex with ⟨i, _, hlt⟩
      exact ih (a i) (ofArity_size_lt_func f a i) hlt
    · obtain ⟨rfl, _⟩ := ofArity_func_inj heq
      exact hirr f hprec

namespace LpoLT

/-- `IsTrans` instance for `LpoLT prec` when `prec` is transitive on `F`. -/
instance instIsTrans (prec : F → F → Prop) [IsTrans F prec] :
    IsTrans (FirstOrderTerm F ar V) (LpoLT prec) :=
  ⟨fun _ _ _ ↦ LpoLT.trans fun _ _ _ ↦ IsTrans.trans _ _ _⟩

/-- `IsStrictOrder` instance for `LpoLT prec` when `prec` is a strict partial order on `F`. -/
instance instIsStrictOrder (prec : F → F → Prop) [IsStrictOrder F prec] :
    IsStrictOrder (FirstOrderTerm F ar V) (LpoLT prec) where
  irrefl := LpoLT.irrefl _root_.irrefl fun _ _ _ ↦ IsTrans.trans _ _ _
  trans _ _ _ := LpoLT.trans fun _ _ _ ↦ IsTrans.trans _ _ _

end LpoLT

/-- Single-argument context monotonicity of `LpoLT` whenever `LpoLT prec` is transitive. -/
theorem LpoLT.func_congr_arg_of_trans {prec : F → F → Prop}
    (htrans : ∀ ⦃u s t : FirstOrderTerm F ar V⦄, LpoLT prec u s → LpoLT prec s t → LpoLT prec u t)
    (h : F) {b a : Fin (ar h) → FirstOrderTerm F ar V} (i : Fin (ar h))
    (hlt : LpoLT prec (b i) (a i)) (heq : ∀ j : Fin (ar h), j ≠ i → b j = a j) :
    LpoLT prec (FirstOrderTerm.func h b) (FirstOrderTerm.func h a) := by
  refine lpoLT_func_iff.mpr
    (Or.inr (Or.inl ⟨b, rfl, Relation.tupleLex_single_coord i hlt heq, fun j ↦ ?_⟩))
  by_cases hji : j = i
  · subst hji; exact htrans hlt (LpoLT.arg_lt h a j)
  · rw [heq j hji]; exact LpoLT.arg_lt h a j

/-- Single-argument context monotonicity of `LpoLT` when the precedence `prec` is transitive. -/
theorem LpoLT.func_congr_arg {prec : F → F → Prop}
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    (h : F) {b a : Fin (ar h) → FirstOrderTerm F ar V} (i : Fin (ar h))
    (hlt : LpoLT prec (b i) (a i)) (heq : ∀ j : Fin (ar h), j ≠ i → b j = a j) :
    LpoLT prec (FirstOrderTerm.func h b) (FirstOrderTerm.func h a) :=
  LpoLT.func_congr_arg_of_trans (fun _ _ _ ↦ LpoLT.trans htrans) h i hlt heq

/-- Variable inclusion under `LpoLT`: if `LpoLT prec r l`, then `r.vars ⊆ l.vars`. -/
theorem LpoLT.vars_subset {prec : F → F → Prop} {r l : FirstOrderTerm F ar V}
    (h : LpoLT prec r l) : r.vars ⊆ l.vars := by
  refine term_pair_size_ind (fun r l ↦ LpoLT prec r l → r.vars ⊆ l.vars)
    (fun r l ih hrl ↦ ?_) r l h
  cases l with
  | var _ => exact False.elim (lpoLT_var_iff.mp hrl)
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoLT_func_iff.mp hrl with
      ⟨i, rfl | hrai⟩ | ⟨b, rfl, _, hbf⟩ | ⟨g, b, rfl, _, hbf⟩
    · exact fun y hy ↦ Set.mem_iUnion.mpr ⟨i, hy⟩
    · exact (ih r (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hrai).trans
        fun y hy ↦ Set.mem_iUnion.mpr ⟨i, hy⟩
    · simp only [FirstOrder.Language.Term.vars_func, Set.iUnion_subset_iff]
      exact fun j ↦ ih (b j) (FirstOrderTerm.func f a)
        (Nat.add_lt_add_right (ofArity_size_lt_func f b j) _) (hbf j)
    · simp only [FirstOrder.Language.Term.vars_func, Set.iUnion_subset_iff]
      exact fun j ↦ ih (b j) (FirstOrderTerm.func f a)
        (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _) (hbf j)

/-- Stability of `LpoLT` under arbitrary term substitution `σ : V → FirstOrderTerm F ar W`
(specializing at `W = Empty` to ground substitutions). -/
theorem LpoLT.subst_lt {W : Type*} {prec : F → F → Prop} {r l : FirstOrderTerm F ar V}
    (h : LpoLT prec r l) (σ : V → FirstOrderTerm F ar W) :
    LpoLT prec (r.subst σ) (l.subst σ) := by
  refine term_pair_size_ind
    (fun r l ↦ LpoLT prec r l → LpoLT prec (r.subst σ) (l.subst σ))
    (fun r l ih hrl ↦ ?_) r l h
  cases l with
  | var _ => exact False.elim (lpoLT_var_iff.mp hrl)
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoLT_func_iff.mp hrl with
      ⟨i, rfl | hrai⟩ | ⟨b, rfl, hlex, hbf⟩ | ⟨g, b, rfl, hgf, hbf⟩
    · exact LpoLT.arg_lt f (fun k ↦ (a k).subst σ) i
    · exact LpoLT.sub_of_lt_arg i
        (ih r (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hrai)
    · refine lpoLT_func_iff.mpr
        (Or.inr (Or.inl ⟨fun k ↦ (b k).subst σ, rfl, ?_, fun j ↦ ?_⟩))
      · rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hlt⟩
        exact Relation.tupleLex_iff.mpr
          ⟨i, fun k hk ↦ congrArg (fun t : FirstOrderTerm F ar V ↦ t.subst σ) (hpre k hk),
            ih (b i) (a i)
              (Nat.add_lt_add (ofArity_size_lt_func f b i) (ofArity_size_lt_func f a i)) hlt⟩
      · exact ih (b j) (FirstOrderTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func f b j) _) (hbf j)
    · refine lpoLT_func_iff.mpr
        (Or.inr (Or.inr ⟨g, fun k ↦ (b k).subst σ, rfl, hgf, fun j ↦ ?_⟩))
      exact ih (b j) (FirstOrderTerm.func f a)
        (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _) (hbf j)

/-- Exact compatibility of `LpoLT` with injective variable relabelling `g : V → W`. -/
theorem LpoLT.relabel_iff {W : Type*} {prec : F → F → Prop} {g : V → W}
    (hg : Function.Injective g) {s t : FirstOrderTerm F ar V} :
    LpoLT prec (s.relabel g) (t.relabel g) ↔ LpoLT prec s t := by
  refine ⟨term_pair_size_ind
      (fun u v ↦ LpoLT prec (u.relabel g) (v.relabel g) → LpoLT prec u v)
      (fun u v ih huv ↦ ?_) s t,
    fun h ↦ by
      rw [term_relabel_eq_subst, term_relabel_eq_subst]
      exact h.subst_lt (fun x ↦ .var (g x))⟩
  cases v with
  | var _ => exact False.elim (lpoLT_var_iff.mp huv)
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoLT_func_iff.mp huv with
      ⟨i, heq | huai⟩ | ⟨b', heq, hlex, hbf⟩ | ⟨g', b', heq, hgf, hbf⟩
    · have hEq : u = a i := FirstOrder.Language.Term.relabel_injective hg heq
      subst hEq; exact LpoLT.arg_lt f a i
    · exact LpoLT.sub_of_lt_arg i
        (ih u (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) huai)
    · cases u with
      | var _ => cases heq
      | func k b =>
        rcases k with ⟨k, rfl⟩
        obtain ⟨rfl, hba⟩ := ofArity_func_inj heq
        obtain rfl := eq_of_heq hba
        refine lpoLT_func_iff.mpr (Or.inr (Or.inl ⟨b, rfl, ?_, fun j ↦
          ih (b j) (FirstOrderTerm.func k a)
            (Nat.add_lt_add_right (ofArity_size_lt_func k b j) _) (hbf j)⟩))
        rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hlt⟩
        exact Relation.tupleLex_iff.mpr
          ⟨i, fun m hm ↦ FirstOrder.Language.Term.relabel_injective hg (hpre m hm),
            ih (b i) (a i)
              (Nat.add_lt_add (ofArity_size_lt_func k b i) (ofArity_size_lt_func k a i)) hlt⟩
    · cases u with
      | var _ => cases heq
      | func k b =>
        rcases k with ⟨k, rfl⟩
        obtain ⟨rfl, hba⟩ := ofArity_func_inj heq
        obtain rfl := eq_of_heq hba
        exact lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨k, b, rfl, hgf, fun j ↦
          ih (b j) (FirstOrderTerm.func f a)
            (Nat.add_lt_add_right (ofArity_size_lt_func k b j) _) (hbf j)⟩))

/-- Exact compatibility of `LpoLT` with the canonical closed-term embedding
`FirstOrder.Language.Term.relabel Empty.elim : GroundTerm F ar → FirstOrderTerm F ar V`. -/
@[simp, grind =]
theorem lpoLT_relabel_empty_iff {prec : F → F → Prop} {s t : GroundTerm F ar} :
    LpoLT prec (s.relabel Empty.elim : FirstOrderTerm F ar V) (t.relabel Empty.elim) ↔
      LpoLT prec s t :=
  LpoLT.relabel_iff (Function.injective_of_subsingleton Empty.elim)

/-- Orientation predicate `ReducesUnderLpo prec R` (`∀ rule ∈ R, LpoLT prec rule.rhs rule.lhs`). -/
def ReducesUnderLpo (prec : F → F → Prop) (R : Finset (RewriteRule F ar V)) : Prop :=
  ∀ rule ∈ R, LpoLT prec rule.rhs rule.lhs

/-- Definitional unfolding of `ReducesUnderLpo`. -/
theorem reducesUnderLpo_def (prec : F → F → Prop) (R : Finset (RewriteRule F ar V)) :
    ReducesUnderLpo prec R = ∀ rule ∈ R, LpoLT prec rule.rhs rule.lhs := rfl

/-- Exact characterization of `ReducesUnderLpo prec R`. -/
@[simp, grind =]
theorem reducesUnderLpo_iff {prec : F → F → Prop} {R : Finset (RewriteRule F ar V)} :
    ReducesUnderLpo prec R ↔ ∀ rule ∈ R, LpoLT prec rule.rhs rule.lhs := Iff.rfl

/-- Every finite term rewriting system oriented under `LpoLT` is variable-preserving. -/
theorem ReducesUnderLpo.isVarPreservingTRS {prec : F → F → Prop}
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderLpo prec R) : IsVarPreservingTRS R :=
  isVarPreservingTRS_iff.mpr fun rule hrule ↦ (reducesUnderLpo_iff.mp hR rule hrule).vars_subset

/-- If `prec` is transitive on `F` and `R` is oriented under `LpoLT prec`, then every single
ground rewrite step `RewriteStep R t s` satisfies `LpoLT prec s t`. -/
theorem lpoLT_of_rewriteStep {prec : F → F → Prop}
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z) {R : Finset (RewriteRule F ar V)}
    (hR : ReducesUnderLpo prec R) {t s : GroundTerm F ar} (hst : RewriteStep R t s) :
    LpoLT prec s t := by
  induction hst with
  | root hrule σ => exact (reducesUnderLpo_iff.mp hR _ hrule).subst_lt σ
  | context f i _ heq ih =>
    exact LpoLT.func_congr_arg htrans f i ih fun j hj ↦ (heq j hj).symm

end LexicographicPathOrder

section LpoTermination

variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Accessibility closure of `Relation.wellFoundedPart (LpoLT prec)` under function application:
if `f ∈ Relation.wellFoundedPart prec` and every argument `a i` belongs to
`Relation.wellFoundedPart (LpoLT prec)`, then `FirstOrderTerm.func f a` belongs to
`Relation.wellFoundedPart (LpoLT prec)` without assuming global well-foundedness of `prec`. -/
theorem mem_wellFoundedPart_lpoLT_func {prec : F → F → Prop} {f : F}
    (hf : f ∈ Relation.wellFoundedPart prec) (a : Fin (ar f) → FirstOrderTerm F ar V)
    (ha : ∀ i : Fin (ar f), a i ∈ Relation.wellFoundedPart (LpoLT prec)) :
    FirstOrderTerm.func f a ∈ Relation.wellFoundedPart (LpoLT prec) := by
  have hacc : Acc prec f := Relation.mem_wellFoundedPart_iff.mp hf
  clear hf; revert a ha
  induction hacc with
  | intro f _ ih_prec =>
    intro a ha
    refine Relation.tupleLex_induction_on_wellFoundedPart (r := LpoLT prec)
      (P := fun c ↦ FirstOrderTerm.func f c ∈ Relation.wellFoundedPart (LpoLT prec))
      (fun c hc ih_lex ↦ Relation.mem_wellFoundedPart_iff_forall.mpr fun s ↦ ?_) a ha
    refine term_size_ind
      (fun u ↦ LpoLT prec u (FirstOrderTerm.func f c) →
        u ∈ Relation.wellFoundedPart (LpoLT prec))
      (fun u ih_sz huc ↦ ?_) s
    rcases lpoLT_func_iff.mp huc with
      ⟨i, rfl | huci⟩ | ⟨d, rfl, hlex, hdc⟩ | ⟨k, d, rfl, hkf, hdc⟩
    · exact hc i
    · exact Relation.mem_wellFoundedPart_of_rel (hc i) huci
    · exact ih_lex d (fun j ↦ ih_sz (d j) (ofArity_size_lt_func f d j) (hdc j)) hlex
    · exact ih_prec k hkf d fun j ↦ ih_sz (d j) (ofArity_size_lt_func k d j) (hdc j)

/-- Specialization of `mem_wellFoundedPart_lpoLT_func` when `prec` is globally well-founded. -/
theorem mem_wellFoundedPart_lpoLT_func_of_wellFounded {prec : F → F → Prop}
    (hwf : WellFounded prec) (f : F) (a : Fin (ar f) → FirstOrderTerm F ar V)
    (ha : ∀ i : Fin (ar f), a i ∈ Relation.wellFoundedPart (LpoLT prec)) :
    FirstOrderTerm.func f a ∈ Relation.wellFoundedPart (LpoLT prec) :=
  mem_wellFoundedPart_lpoLT_func (Relation.mem_wellFoundedPart_iff.mpr (hwf.apply f)) a ha

/-- **Kruskal–Buchholz Termination Theorem**: `WellFounded prec → WellFounded (LpoLT prec)` on
`FirstOrderTerm F ar V` (and in particular on `GroundTerm F ar` at `V = Empty`). -/
theorem wellFounded_lpoLT {prec : F → F → Prop} (hwf : WellFounded prec) :
    WellFounded (LpoLT (ar := ar) (V := V) prec) :=
  WellFounded.intro fun t ↦ by
    induction t with
    | var x =>
      exact Acc.intro (FirstOrder.Language.Term.var x) fun _ h ↦ False.elim (lpoLT_var_iff.mp h)
    | func f a ih =>
      rcases f with ⟨f, rfl⟩
      exact Relation.mem_wellFoundedPart_iff.mp
        (mem_wellFoundedPart_lpoLT_func_of_wellFounded hwf f a
          fun i ↦ Relation.mem_wellFoundedPart_iff.mpr (ih i))

end LpoTermination

section RewriteTerminationUnderLpo

variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Converse well-foundedness of `RewriteStep R` under transitive well-founded `prec`. -/
theorem wellFounded_rewriteStep_of_reducesUnderLpo {prec : F → F → Prop}
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z) (hwf : WellFounded prec)
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderLpo prec R) :
    WellFounded (fun s t ↦ RewriteStep R t s) :=
  WellFounded.intro fun t ↦ Relation.mem_wellFoundedPart_iff.mp
    (Relation.wellFoundedPart_anti (fun _ _ hsu ↦ lpoLT_of_rewriteStep htrans hR hsu)
      (Relation.mem_wellFoundedPart_iff.mpr ((wellFounded_lpoLT hwf).apply t)))

/-- Strong normalization (`Relation.IsTerminating (RewriteStep R)`) under `ReducesUnderLpo`. -/
theorem isTerminating_rewriteStep_of_reducesUnderLpo {prec : F → F → Prop}
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z) (hwf : WellFounded prec)
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderLpo prec R) :
    Relation.IsTerminating (RewriteStep R) :=
  Relation.isTerminating_iff.mpr (wellFounded_rewriteStep_of_reducesUnderLpo htrans hwf hR)

end RewriteTerminationUnderLpo

section NonVacuityWitnesses

private abbrev lpoFinAr : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private abbrev lpoZero : GroundTerm (Fin 3) lpoFinAr := GroundTerm.func 0 Fin.elim0

private abbrev lpoTop : GroundTerm (Fin 3) lpoFinAr := GroundTerm.func 2 Fin.elim0

private abbrev lpoSucc (t : GroundTerm (Fin 3) lpoFinAr) : GroundTerm (Fin 3) lpoFinAr :=
  GroundTerm.func 1 (fun _ ↦ t)

private lemma lpoZero_ne_lpoTop : lpoZero ≠ lpoTop := fun h ↦ by
  obtain ⟨h02, _⟩ := ofArity_func_inj h
  exact absurd h02 (by decide)

private lemma lpoZero_ne_lpoSucc (t : GroundTerm (Fin 3) lpoFinAr) : lpoZero ≠ lpoSucc t :=
  fun h ↦ by
    obtain ⟨h01, _⟩ := ofArity_func_inj h
    exact absurd h01 (by decide)

private instance instNontrivialGroundTermLpoFinAr : Nontrivial (GroundTerm (Fin 3) lpoFinAr) :=
  ⟨⟨lpoZero, lpoTop, lpoZero_ne_lpoTop⟩⟩

private instance instNontrivialFirstOrderTermLpoFinAr :
    Nontrivial (FirstOrderTerm (Fin 3) lpoFinAr ℕ) :=
  ⟨⟨.var 0, .var 1, nofun⟩⟩

private def lpoCollapseRule : RewriteRule (Fin 3) lpoFinAr ℕ :=
  ⟨FirstOrderTerm.func 1 (fun _ ↦ .var 0), .var 0⟩

private lemma not_lpoLT_lpoSucc_lpoZero :
    ¬ LpoLT (· < · : Fin 3 → Fin 3 → Prop) (lpoSucc lpoZero) lpoZero := by
  intro h
  rcases lpoLT_func_iff.mp h with ⟨i, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, heq, hprec, _⟩
  · exact i.elim0
  · obtain ⟨h10, _⟩ := ofArity_func_inj heq
    exact absurd h10 (by decide)
  · obtain ⟨rfl, _⟩ := ofArity_func_inj heq
    exact absurd hprec (by decide)

/-- Positive non-vacuity witness on `[Nontrivial]` ground-term carriers for `LpoLT`. -/
theorem exists_nontrivial_lpoLT :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (s t : GroundTerm F ar), s ≠ t ∧ LpoLT prec s t :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), lpoZero, lpoSucc lpoZero,
    lpoZero_ne_lpoSucc lpoZero, LpoLT.arg_lt (ar := lpoFinAr) 1 (fun _ ↦ lpoZero) 0⟩

/-- Negative non-tautology witness on `[Nontrivial]` ground-term carriers for `LpoLT`. -/
theorem exists_not_lpoLT :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (s t : GroundTerm F ar), s ≠ t ∧ ¬ LpoLT prec s t :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), lpoSucc lpoZero, lpoZero,
    (lpoZero_ne_lpoSucc lpoZero).symm, not_lpoLT_lpoSucc_lpoZero⟩

/-- Positive non-vacuity witness on `[Nontrivial]` open-term carriers for `LpoLT`. -/
theorem exists_nontrivial_open_lpoLT :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (FirstOrderTerm F ar ℕ))
      (prec : F → F → Prop) (r l : FirstOrderTerm F ar ℕ), r ≠ l ∧ LpoLT prec r l :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), .var 0,
    FirstOrderTerm.func 1 (fun _ ↦ .var 0), nofun,
    LpoLT.arg_lt (ar := lpoFinAr) 1 (fun _ ↦ .var 0) 0⟩

/-- Negative non-tautology witness on `[Nontrivial]` open-term carriers for `LpoLT`. -/
theorem exists_not_open_lpoLT :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (FirstOrderTerm F ar ℕ))
      (prec : F → F → Prop) (r l : FirstOrderTerm F ar ℕ), r ≠ l ∧ ¬ LpoLT prec r l :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), .var 0, .var 1, nofun,
    lpoLT_var_iff.mp⟩

/-- Positive non-vacuity witness on `[Nontrivial]` carriers for `ReducesUnderLpo`. -/
theorem exists_nontrivial_reducesUnderLpo :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (R : Finset (RewriteRule F ar ℕ)),
      R.Nonempty ∧ ReducesUnderLpo prec R := by
  refine ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), {lpoCollapseRule},
    Finset.singleton_nonempty _, reducesUnderLpo_iff.mpr fun rule hrule ↦ ?_⟩
  rw [Finset.mem_singleton] at hrule; subst hrule
  exact lpoLT_func_iff.mpr (Or.inl ⟨0, Or.inl rfl⟩)

/-- Negative non-tautology witness on `[Nontrivial]` carriers for `ReducesUnderLpo`. -/
theorem exists_not_reducesUnderLpo :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (R : Finset (RewriteRule F ar ℕ)),
      R.Nonempty ∧ ¬ ReducesUnderLpo prec R :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), {⟨.var 0, .var 1⟩},
    Finset.singleton_nonempty _,
    fun hR ↦ lpoLT_var_iff.mp (reducesUnderLpo_iff.mp hR _ (Finset.mem_singleton_self _))⟩

end NonVacuityWitnesses

end
