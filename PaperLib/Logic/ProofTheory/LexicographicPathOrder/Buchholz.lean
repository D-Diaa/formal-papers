/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ProofTheory.LexicographicPathOrder.Basic

/-!
# Buchholz's Finite Approximations to Lexicographic Path Orders

Under standard Lean axioms, this module develops Buchholz's depth-bounded finite approximations
`LpoApprox prec p` ($<_p$) to the ground lexicographic path order `LpoLT prec` on
`GroundTerm F ar`, together with bounded rewrite simulation for LPO-oriented finite term rewriting
systems and elementary predecessor cardinality bounds:

1. **Ground Buchholz approximations (`LpoApprox`)**:
   well-founded recursive definition on `s.size + t.size`, kernel-reducible decidability
   (`LpoApprox.instDecidableRelApprox`, genuinely distinct from the unbounded
   `LpoLT.instDecidableRel` because the depth bound `p` is enforced recursively at every subcall),
   three-clause characterization (`lpoApprox_func_iff`, `LpoApprox.elim_func`), depth bound
   (`LpoApprox.depth_le`), parameter monotonicity (`LpoApprox.mono_param`), inclusion and
   decidability bridges with `LpoLT` (`LpoApprox.lpoLT`, `LpoApprox.not_of_not_lpoLT`,
   `LpoApprox.decide_lpoLT_of_decide`, `LpoApprox.decide_eq_false_of_decide_lpoLT_eq_false`),
   union recovery (`lpoLT_iff_exists_lpoApprox`), well-foundedness (`wellFounded_lpoApprox`),
   subterm dominance (`LpoApprox.arg_lt`, `LpoApprox.sub_of_lt_arg`), and transitivity-free
   single-argument context closure (`LpoApprox.func_congr_arg`).
2. **Buchholz rewrite simulation**:
   ground substitution stability (`LpoLT.subst_lpoApprox`) and single-step ground rewrite
   simulation (`lpoApprox_of_rewriteStep`) without requiring transitivity of `prec`.
3. **Finite predecessor sets and elementary tower bounds (`lpoApproxPredecessors`)**:
   exact finset realization (`lpoApproxPredecessors`, `mem_lpoApproxPredecessors_iff`,
   `coe_lpoApproxPredecessors`, `finite_setOf_lpoApprox`, `toFinset_finite_setOf_lpoApprox`) and
   double-exponential upper bounds in terms of `t.depth + p` (`card_lpoApproxPredecessors_le`) and
   `t.size + p` (`card_lpoApproxPredecessors_le_of_size`), plus non-vacuity and separation witnesses
   (`exists_nontrivial_lpoApprox`, `exists_not_lpoApprox`, `exists_lpoApprox_one_and_not_zero`,
   `LpoApprox.exists_lpoLT_depth_le_and_not`).

## Main definitions

- `LpoApprox`, `LpoApprox.instDecidableRelApprox`, `lpoApproxPredecessors`

## Main results

- `lpoApprox_def`, `lpoApprox_func_iff`, `LpoApprox.depth_le`, `LpoApprox.elim_func`,
  `LpoApprox.mono_param`, `LpoApprox.lpoLT`, `LpoApprox.not_of_not_lpoLT`,
  `LpoApprox.decide_lpoLT_of_decide`, `LpoApprox.decide_eq_false_of_decide_lpoLT_eq_false`,
  `lpoLT_iff_exists_lpoApprox`, `wellFounded_lpoApprox`, `LpoApprox.arg_lt`,
  `LpoApprox.sub_of_lt_arg`, `LpoApprox.func_congr_arg`
- `LpoLT.subst_lpoApprox`, `lpoApprox_of_rewriteStep`
- `lpoApproxPredecessors_def`, `mem_lpoApproxPredecessors_iff`, `coe_lpoApproxPredecessors`,
  `finite_setOf_lpoApprox`, `toFinset_finite_setOf_lpoApprox`, `card_lpoApproxPredecessors_le`,
  `card_lpoApproxPredecessors_le_of_size`
- `exists_nontrivial_lpoApprox`, `exists_not_lpoApprox`, `exists_lpoApprox_one_and_not_zero`,
  `LpoApprox.exists_lpoLT_depth_le_and_not`

## References

- W. Buchholz, *Proof-theoretic analysis of termination proofs*, Annals of Pure and Applied Logic
  **75** (1995), 57–65, doi:10.1016/0168-0072(94)00056-9.
- N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation **3** (1987), 69–115,
  doi:10.1016/S0747-7171(87)80022-6.
-/

public section

private lemma term_pair_size_ind {F : Type*} {ar : F → ℕ} {V : Type*}
    (P : FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop)
    (hstep : ∀ s t, (∀ s' t', s'.size + t'.size < s.size + t.size → P s' t') → P s t)
    (s t : FirstOrderTerm F ar V) : P s t :=
  (InvImage.wf (fun p : FirstOrderTerm F ar V × FirstOrderTerm F ar V ↦ p.1.size + p.2.size)
    wellFounded_lt).induction (C := fun p ↦ P p.1 p.2) (s, t)
    fun ⟨u, v⟩ ih ↦ hstep u v fun s' t' hlt ↦ ih (s', t') hlt

private lemma ofArity_size_lt_func {F : Type*} {ar : F → ℕ} {V : Type*} (f : F)
    (a : Fin (ar f) → FirstOrderTerm F ar V) (i : Fin (ar f)) :
    (a i).size < (FirstOrderTerm.func f a).size :=
  FirstOrder.Language.Term.size_lt_func (FirstOrder.Language.ofArityFunc f) a i

private lemma ofArity_depth_lt_func {F : Type*} {ar : F → ℕ} {V : Type*} (f : F)
    (a : Fin (ar f) → FirstOrderTerm F ar V) (i : Fin (ar f)) :
    (a i).depth < (FirstOrderTerm.func f a).depth :=
  FirstOrder.Language.Term.depth_lt_func (FirstOrder.Language.ofArityFunc f) a i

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

section GroundBuchholzApproximation

variable {F : Type*} {ar : F → ℕ}

/-- Buchholz's `p`-bounded finite approximation `LpoApprox prec p s t` of `LpoLT prec` on
`GroundTerm F ar`. -/
@[expose] def LpoApprox (prec : F → F → Prop) (p : ℕ) : GroundTerm F ar → GroundTerm F ar → Prop
  | .var _, _ => False
  | _, .var _ => False
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    (FirstOrder.Language.Term.func g b).depth ≤
      (FirstOrder.Language.Term.func f a).depth + p ∧
    ((∃ i, FirstOrder.Language.Term.func g b = a i ∨
        LpoApprox prec p (FirstOrder.Language.Term.func g b) (a i)) ∨
      (∃ hfg : f.1 = g.1,
        let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
        (∃ i,
          (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
          LpoApprox prec p (b (Fin.cast hl i)) (a i)) ∧
        ∀ j, LpoApprox prec p (b j) (FirstOrder.Language.Term.func f a)) ∨
      (prec g.1 f.1 ∧ ∀ j, LpoApprox prec p (b j) (FirstOrder.Language.Term.func f a)))
termination_by s t => s.size + t.size
decreasing_by
  · exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func f a i) _
  · exact Nat.add_lt_add (FirstOrder.Language.Term.size_lt_func g b (Fin.cast hl i))
      (FirstOrder.Language.Term.size_lt_func f a i)
  · exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func g b j) _
  · exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func g b j) _

/-- Definitional unfolding equation for `LpoApprox`. -/
theorem lpoApprox_def (prec : F → F → Prop) (p : ℕ) (s t : GroundTerm F ar) :
    LpoApprox prec p s t = match s, t with
      | .var _, _ => False
      | _, .var _ => False
      | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
        (FirstOrder.Language.Term.func g b).depth ≤
          (FirstOrder.Language.Term.func f a).depth + p ∧
        ((∃ i, FirstOrder.Language.Term.func g b = a i ∨
            LpoApprox prec p (FirstOrder.Language.Term.func g b) (a i)) ∨
          (∃ hfg : f.1 = g.1,
            let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
            (∃ i,
              (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
              LpoApprox prec p (b (Fin.cast hl i)) (a i)) ∧
            ∀ j, LpoApprox prec p (b j) (FirstOrder.Language.Term.func f a)) ∨
          (prec g.1 f.1 ∧ ∀ j, LpoApprox prec p (b j) (FirstOrder.Language.Term.func f a))) := by
  cases s with
  | var x => exact Empty.elim x
  | func g b =>
    cases t with
    | var x => exact Empty.elim x
    | func f a => conv_lhs => rw [LpoApprox]

namespace LpoApprox

/-- Kernel-reducible decidability of Buchholz's depth-bounded approximation `LpoApprox prec p`
for decidable `F` and `prec`. Distinct from `LpoLT.instDecidableRel`, which decides the
unbounded polymorphic relation `LpoLT prec`: `LpoApprox prec p` enforces the depth bound `p`
recursively at every subcall, not merely at the top level. -/
@[expose, instance_reducible]
def instDecidableRelApprox [DecidableEq F] (prec : F → F → Prop) [DecidableRel prec] (p : ℕ) :
    DecidableRel (LpoApprox (ar := ar) prec p)
  | .var x, _ => Empty.elim x
  | _, .var x => Empty.elim x
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    let d1 := fun i ↦ instDecidableRelApprox prec p (FirstOrder.Language.Term.func g b) (a i)
    let d2 := fun j ↦ instDecidableRelApprox prec p (b j) (FirstOrder.Language.Term.func f a)
    let d3 := fun (hfg : f.1 = g.1) i ↦
      instDecidableRelApprox prec p
        (b (Fin.cast (f.2.symm.trans ((congrArg ar hfg).trans g.2)) i)) (a i)
    let dlex : Decidable (∃ hfg : f.1 = g.1,
        let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
        (∃ i,
          (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
          LpoApprox prec p (b (Fin.cast hl i)) (a i)) ∧
        ∀ j, LpoApprox prec p (b j) (FirstOrder.Language.Term.func f a)) :=
      if hfg : f.1 = g.1 then
        let _ := d2; let _ := d3 hfg
        decidable_of_iff _ ⟨fun h ↦ ⟨hfg, h⟩, fun ⟨_, h⟩ ↦ h⟩
      else isFalse fun ⟨h, _⟩ ↦ hfg h
    let _ := d1; let _ := d2; let _ := dlex
    decidable_of_iff _
      (Eq.to_iff
        (lpoApprox_def prec p (FirstOrder.Language.Term.func g b)
          (FirstOrder.Language.Term.func f a))).symm
termination_by s t => s.size + t.size
decreasing_by
  · exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func f a i) _
  · exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func g b j) _
  · exact Nat.add_lt_add
      (FirstOrder.Language.Term.size_lt_func g b
        (Fin.cast (f.2.symm.trans ((congrArg ar hfg).trans g.2)) i))
      (FirstOrder.Language.Term.size_lt_func f a i)

attribute [instance] instDecidableRelApprox

end LpoApprox

/-- Defining characterization of `LpoApprox prec p s (GroundTerm.func f a)`. -/
@[grind =]
theorem lpoApprox_func_iff {prec : F → F → Prop} {p : ℕ} {s : GroundTerm F ar} {f : F}
    {a : Fin (ar f) → GroundTerm F ar} :
    LpoApprox prec p s (GroundTerm.func f a) ↔
      s.depth ≤ (GroundTerm.func f a).depth + p ∧
      ((∃ i : Fin (ar f), s = a i ∨ LpoApprox prec p s (a i)) ∨
        (∃ b : Fin (ar f) → GroundTerm F ar, s = GroundTerm.func f b ∧
          Relation.TupleLex (LpoApprox prec p) b a ∧
          ∀ j : Fin (ar f), LpoApprox prec p (b j) (GroundTerm.func f a)) ∨
        (∃ (g : F) (b : Fin (ar g) → GroundTerm F ar), s = GroundTerm.func g b ∧
          prec g f ∧ ∀ j : Fin (ar g), LpoApprox prec p (b j) (GroundTerm.func f a))) := by
  cases s with
  | var x => exact Empty.elim x
  | func g b =>
    rcases g with ⟨g, rfl⟩
    rw [lpoApprox_def]
    refine and_congr_right' ⟨?_, ?_⟩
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

/-- Depth bound for `LpoApprox`: if `LpoApprox prec p s t`, then `s.depth ≤ t.depth + p`. -/
theorem LpoApprox.depth_le {prec : F → F → Prop} {p : ℕ} {s t : GroundTerm F ar}
    (h : LpoApprox prec p s t) : s.depth ≤ t.depth + p := by
  cases t with
  | var x => exact Empty.elim x
  | func f a =>
    rcases f with ⟨f, rfl⟩
    exact (lpoApprox_func_iff.mp h).1

/-- Three-clause elimination principle for `LpoApprox prec p s (GroundTerm.func f a)`. -/
theorem LpoApprox.elim_func {prec : F → F → Prop} {p : ℕ} {s : GroundTerm F ar} {f : F}
    {a : Fin (ar f) → GroundTerm F ar} (h : LpoApprox prec p s (GroundTerm.func f a)) :
    (∃ i : Fin (ar f), s = a i ∨ LpoApprox prec p s (a i)) ∨
    (∃ b : Fin (ar f) → GroundTerm F ar, s = GroundTerm.func f b ∧
      Relation.TupleLex (LpoApprox prec p) b a ∧
      ∀ j : Fin (ar f), LpoApprox prec p (b j) (GroundTerm.func f a)) ∨
    (∃ (g : F) (b : Fin (ar g) → GroundTerm F ar), s = GroundTerm.func g b ∧
      prec g f ∧ ∀ j : Fin (ar g), LpoApprox prec p (b j) (GroundTerm.func f a)) :=
  (lpoApprox_func_iff.mp h).2

/-- Monotonicity of `LpoApprox` with respect to the approximation parameter `p ≤ q`. -/
theorem LpoApprox.mono_param {prec : F → F → Prop} {p q : ℕ} (hpq : p ≤ q)
    {s t : GroundTerm F ar} (h : LpoApprox prec p s t) : LpoApprox prec q s t := by
  refine term_pair_size_ind (fun s t ↦ LpoApprox prec p s t → LpoApprox prec q s t)
    (fun s t ih hst ↦ ?_) s t h
  cases t with
  | var x => exact Empty.elim x
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoApprox_func_iff.mp hst with ⟨hd, hcases⟩
    refine lpoApprox_func_iff.mpr ⟨hd.trans (Nat.add_le_add_left hpq _), ?_⟩
    rcases hcases with ⟨i, rfl | hsai⟩ | ⟨b, rfl, hlex, hbf⟩ | ⟨g, b, rfl, hgf, hbf⟩
    · exact Or.inl ⟨i, Or.inl rfl⟩
    · exact Or.inl ⟨i, Or.inr
        (ih s (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hsai)⟩
    · refine Or.inr (Or.inl ⟨b, rfl, ?_, fun j ↦
        ih (b j) (GroundTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func f b j) _) (hbf j)⟩)
      rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hlt⟩
      exact Relation.tupleLex_iff.mpr
        ⟨i, hpre, ih (b i) (a i)
          (Nat.add_lt_add (ofArity_size_lt_func f b i) (ofArity_size_lt_func f a i)) hlt⟩
    · exact Or.inr (Or.inr ⟨g, b, rfl, hgf, fun j ↦
        ih (b j) (GroundTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _) (hbf j)⟩)

/-- Inclusion of `LpoApprox prec p` in `LpoLT prec`: `LpoApprox prec p s t → LpoLT prec s t`. -/
theorem LpoApprox.lpoLT {prec : F → F → Prop} {p : ℕ} {s t : GroundTerm F ar}
    (h : LpoApprox prec p s t) : LpoLT prec s t := by
  refine term_pair_size_ind (fun s t ↦ LpoApprox prec p s t → LpoLT prec s t)
    (fun s t ih hst ↦ ?_) s t h
  cases t with
  | var x => exact Empty.elim x
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases (lpoApprox_func_iff.mp hst).2 with
      ⟨i, rfl | hsai⟩ | ⟨b, rfl, hlex, hbf⟩ | ⟨g, b, rfl, hgf, hbf⟩
    · exact LpoLT.arg_lt f a i
    · exact LpoLT.sub_of_lt_arg i
        (ih s (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hsai)
    · refine lpoLT_func_iff.mpr (Or.inr (Or.inl ⟨b, rfl, ?_, fun j ↦
        ih (b j) (GroundTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func f b j) _) (hbf j)⟩))
      rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hlt⟩
      exact Relation.tupleLex_iff.mpr
        ⟨i, hpre, ih (b i) (a i)
          (Nat.add_lt_add (ofArity_size_lt_func f b i) (ofArity_size_lt_func f a i)) hlt⟩
    · exact lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨g, b, rfl, hgf, fun j ↦
        ih (b j) (GroundTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _) (hbf j)⟩))

/-- Contrapositive of `LpoApprox.lpoLT`: failure of `LpoLT prec s t` rules out
`LpoApprox prec p s t` for every depth bound `p`. -/
theorem LpoApprox.not_of_not_lpoLT {prec : F → F → Prop} {p : ℕ} {s t : GroundTerm F ar}
    (h : ¬ LpoLT prec s t) : ¬ LpoApprox prec p s t :=
  fun hp ↦ h hp.lpoLT

/-- Decidability bridge from `LpoApprox.instDecidableRelApprox` to `LpoLT.instDecidableRel`:
whenever `LpoApprox prec p s t` decides to `true`, `LpoLT prec s t` also decides to `true`. -/
theorem LpoApprox.decide_lpoLT_of_decide [DecidableEq F] {prec : F → F → Prop}
    [DecidableRel prec] {p : ℕ} {s t : GroundTerm F ar}
    (h : decide (LpoApprox prec p s t) = true) :
    decide (LpoLT prec s t) = true :=
  decide_eq_true (of_decide_eq_true h).lpoLT

/-- Decidability bridge from `LpoLT.instDecidableRel` to `LpoApprox.instDecidableRelApprox`:
whenever `LpoLT prec s t` decides to `false`, `LpoApprox prec p s t` decides to `false` for
every depth bound `p`. -/
theorem LpoApprox.decide_eq_false_of_decide_lpoLT_eq_false [DecidableEq F]
    {prec : F → F → Prop} [DecidableRel prec] {p : ℕ} {s t : GroundTerm F ar}
    (h : decide (LpoLT prec s t) = false) :
    decide (LpoApprox prec p s t) = false :=
  decide_eq_false (LpoApprox.not_of_not_lpoLT (of_decide_eq_false h))

/-- Union recovery of `LpoLT`: `LpoLT prec s t ↔ ∃ p : ℕ, LpoApprox prec p s t`. -/
theorem lpoLT_iff_exists_lpoApprox {prec : F → F → Prop} {s t : GroundTerm F ar} :
    LpoLT prec s t ↔ ∃ p : ℕ, LpoApprox prec p s t := by
  refine ⟨term_pair_size_ind (fun s t ↦ LpoLT prec s t → ∃ p : ℕ, LpoApprox prec p s t)
    (fun s t ih hst ↦ ?_) s t, fun ⟨_, hp⟩ ↦ hp.lpoLT⟩
  cases t with
  | var x => exact Empty.elim x
  | func f a =>
    rcases f with ⟨f, rfl⟩
    rcases lpoLT_func_iff.mp hst with
      ⟨i, rfl | hsai⟩ | ⟨b, rfl, hlex, hbf⟩ | ⟨g, b, rfl, hgf, hbf⟩
    · exact ⟨0, lpoApprox_func_iff.mpr
        ⟨(ofArity_depth_lt_func f a i).le.trans (Nat.le_add_right _ _), Or.inl ⟨i, Or.inl rfl⟩⟩⟩
    · obtain ⟨p₀, hp₀⟩ := ih s (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hsai
      exact ⟨p₀ + s.depth, lpoApprox_func_iff.mpr
        ⟨by omega, Or.inl ⟨i, Or.inr (hp₀.mono_param (by omega))⟩⟩⟩
    · rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hlt⟩
      obtain ⟨p₀, hp₀⟩ := ih (b i) (a i)
        (Nat.add_lt_add (ofArity_size_lt_func f b i) (ofArity_size_lt_func f a i)) hlt
      choose q hq using fun j : Fin (ar f) ↦
        ih (b j) (GroundTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func f b j) _) (hbf j)
      let P := max (p₀ + (FirstOrderTerm.func f b).depth)
        ((Finset.univ : Finset (Fin (ar f))).sup q)
      refine ⟨P, lpoApprox_func_iff.mpr ⟨by omega, Or.inr (Or.inl ⟨b, rfl,
        Relation.tupleLex_iff.mpr ⟨i, hpre, hp₀.mono_param (by omega)⟩,
        fun j ↦ (hq j).mono_param ?_⟩)⟩⟩
      exact (Finset.le_sup (f := q) (Finset.mem_univ j)).trans (le_max_right _ _)
    · choose q hq using fun j : Fin (ar g) ↦
        ih (b j) (GroundTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _) (hbf j)
      let P := max (FirstOrderTerm.func g b).depth ((Finset.univ : Finset (Fin (ar g))).sup q)
      refine ⟨P, lpoApprox_func_iff.mpr ⟨by omega, Or.inr (Or.inr ⟨g, b, rfl, hgf,
        fun j ↦ (hq j).mono_param ?_⟩)⟩⟩
      exact (Finset.le_sup (f := q) (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Well-foundedness of `LpoApprox prec p` for every `p : ℕ` whenever `prec` is well-founded. -/
theorem wellFounded_lpoApprox {prec : F → F → Prop} (hwf : WellFounded prec) (p : ℕ) :
    WellFounded (LpoApprox (ar := ar) prec p) :=
  WellFounded.intro fun t ↦ Relation.mem_wellFoundedPart_iff.mp
    (Relation.wellFoundedPart_anti (fun _ _ h ↦ h.lpoLT)
      (Relation.mem_wellFoundedPart_iff.mpr ((wellFounded_lpoLT hwf).apply t)))

/-- Immediate subterm dominance for `LpoApprox prec p`. -/
theorem LpoApprox.arg_lt {prec : F → F → Prop} {p : ℕ} (f : F) (a : Fin (ar f) → GroundTerm F ar)
    (i : Fin (ar f)) : LpoApprox prec p (a i) (GroundTerm.func f a) :=
  lpoApprox_func_iff.mpr
    ⟨(ofArity_depth_lt_func f a i).le.trans (Nat.le_add_right _ _), Or.inl ⟨i, Or.inl rfl⟩⟩

/-- Strict subterm step for `LpoApprox prec p`:
`LpoApprox prec p s (a i)` implies `LpoApprox prec p s (GroundTerm.func f a)`. -/
theorem LpoApprox.sub_of_lt_arg {prec : F → F → Prop} {p : ℕ} {s : GroundTerm F ar} {f : F}
    {a : Fin (ar f) → GroundTerm F ar} (i : Fin (ar f)) (h : LpoApprox prec p s (a i)) :
    LpoApprox prec p s (GroundTerm.func f a) :=
  lpoApprox_func_iff.mpr
    ⟨h.depth_le.trans (Nat.add_le_add_right (ofArity_depth_lt_func f a i).le p),
      Or.inl ⟨i, Or.inr h⟩⟩

/-- Single-argument context closure of `LpoApprox prec p` (without transitivity of `prec`). -/
theorem LpoApprox.func_congr_arg {prec : F → F → Prop} {p : ℕ} (h : F)
    {b a : Fin (ar h) → GroundTerm F ar} (i : Fin (ar h))
    (hlt : LpoApprox prec p (b i) (a i)) (heq : ∀ j : Fin (ar h), j ≠ i → b j = a j) :
    LpoApprox prec p (GroundTerm.func h b) (GroundTerm.func h a) := by
  have hbi_d := hlt.depth_le
  have hd : (GroundTerm.func h b).depth ≤ (GroundTerm.func h a).depth + p := by
    simp only [FirstOrder.Language.Term.depth_func]
    refine Finset.sup_le fun j _ ↦ ?_
    have haj := Finset.le_sup (f := fun k : Fin (ar h) ↦ (a k).depth + 1) (Finset.mem_univ j)
    by_cases hji : j = i
    · subst hji; omega
    · rw [heq j hji]; omega
  refine lpoApprox_func_iff.mpr ⟨hd, Or.inr (Or.inl ⟨b, rfl,
    Relation.tupleLex_single_coord i hlt heq, fun j ↦ ?_⟩)⟩
  by_cases hji : j = i
  · subst hji; exact LpoApprox.sub_of_lt_arg j hlt
  · rw [heq j hji]; exact LpoApprox.arg_lt h a j

end GroundBuchholzApproximation

section BuchholzRewriteSimulation

variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Ground substitution of an `LpoLT`-oriented pair `LpoLT prec r l` lands in
`LpoApprox prec p` for every `p ≥ r.depth` and every ground valuation `σ : V → GroundTerm F ar`. -/
theorem LpoLT.subst_lpoApprox {prec : F → F → Prop} {r l : FirstOrderTerm F ar V}
    (hrl : LpoLT prec r l) {p : ℕ} (hp : r.depth ≤ p) (σ : V → GroundTerm F ar) :
    LpoApprox prec p (r.subst σ) (l.subst σ) := by
  refine term_pair_size_ind
    (fun r l ↦ LpoLT prec r l → ∀ {p : ℕ}, r.depth ≤ p →
      LpoApprox prec p (r.subst σ) (l.subst σ))
    (fun r l ih hlt {p} hp ↦ ?_) r l hrl hp
  have hd_sub := FirstOrder.Language.Term.depth_subst_le (σ := σ) (t := r)
    (D := (l.subst σ).depth) fun x hx ↦
      FirstOrder.Language.Term.depth_apply_le_depth_subst (σ := σ) (hlt.vars_subset hx)
  cases l with
  | var _ => exact False.elim (lpoLT_var_iff.mp hlt)
  | func f a =>
    rcases f with ⟨f, rfl⟩
    have hd : (r.subst σ).depth ≤ (GroundTerm.func f fun i ↦ (a i).subst σ).depth + p :=
      hd_sub.trans (Nat.add_le_add_left hp _)
    refine lpoApprox_func_iff.mpr ⟨hd, ?_⟩
    rcases lpoLT_func_iff.mp hlt with
      ⟨i, rfl | hrai⟩ | ⟨b, rfl, hlex, hbf⟩ | ⟨g, b, rfl, hgf, hbf⟩
    · exact Or.inl ⟨i, Or.inl rfl⟩
    · exact Or.inl ⟨i, Or.inr
        (ih r (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _) hrai hp)⟩
    · refine Or.inr (Or.inl ⟨fun k ↦ (b k).subst σ, rfl, ?_, fun j ↦ ?_⟩)
      · rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hbi⟩
        exact Relation.tupleLex_iff.mpr
          ⟨i, fun k hk ↦ congrArg (fun t : FirstOrderTerm F ar V ↦ t.subst σ) (hpre k hk),
            ih (b i) (a i)
              (Nat.add_lt_add (ofArity_size_lt_func f b i) (ofArity_size_lt_func f a i))
              hbi ((ofArity_depth_lt_func f b i).le.trans hp)⟩
      · exact ih (b j) (FirstOrderTerm.func f a)
          (Nat.add_lt_add_right (ofArity_size_lt_func f b j) _)
          (hbf j) ((ofArity_depth_lt_func f b j).le.trans hp)
    · refine Or.inr (Or.inr ⟨g, fun k ↦ (b k).subst σ, rfl, hgf, fun j ↦ ?_⟩)
      exact ih (b j) (FirstOrderTerm.func f a)
        (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _)
        (hbf j) ((ofArity_depth_lt_func g b j).le.trans hp)

/-- **Buchholz's Rewrite Simulation**: for any finite TRS `R` oriented under `LpoLT prec`
(without requiring transitivity of `prec`), every single ground rewrite step `RewriteStep R t s`
satisfies `LpoApprox prec (maxRhsDepth R) s t`. -/
theorem lpoApprox_of_rewriteStep {prec : F → F → Prop} {R : Finset (RewriteRule F ar V)}
    (hR : ReducesUnderLpo prec R) {t s : GroundTerm F ar} (hst : RewriteStep R t s) :
    LpoApprox prec (maxRhsDepth R) s t := by
  induction hst with
  | root hrule σ =>
    exact (reducesUnderLpo_iff.mp hR _ hrule).subst_lpoApprox (depth_rhs_le_maxRhsDepth hrule) σ
  | context f i _ heq ih =>
    exact LpoApprox.func_congr_arg f i ih fun j hj ↦ (heq j hj).symm

end BuchholzRewriteSimulation

section BuchholzFinitePredecessors

variable {F : Type*} {ar : F → ℕ} [Fintype F]

/-- Finite set `{s : GroundTerm F ar | LpoApprox prec p s t}` of `<_p`-predecessors of `t`. -/
@[expose] noncomputable def lpoApproxPredecessors (prec : F → F → Prop) (p : ℕ)
    (t : GroundTerm F ar) : Finset (GroundTerm F ar) :=
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : DecidablePred (fun s ↦ LpoApprox prec p s t) := Classical.decPred _
  (groundTermsBoundedDepth (F := F) (ar := ar) (t.depth + p)).filter fun s ↦ LpoApprox prec p s t

/-- Definitional unfolding of `lpoApproxPredecessors`. -/
theorem lpoApproxPredecessors_def (prec : F → F → Prop) (p : ℕ) (t : GroundTerm F ar) :
    lpoApproxPredecessors prec p t =
      (let _ : DecidableEq F := Classical.typeDecidableEq F
        let _ : DecidablePred (fun s ↦ LpoApprox prec p s t) := Classical.decPred _
        (groundTermsBoundedDepth (F := F) (ar := ar) (t.depth + p)).filter
          fun s ↦ LpoApprox prec p s t) := rfl

/-- Exact membership characterization of `lpoApproxPredecessors`. -/
@[simp, grind =]
theorem mem_lpoApproxPredecessors_iff {prec : F → F → Prop} {p : ℕ} {t s : GroundTerm F ar} :
    s ∈ lpoApproxPredecessors prec p t ↔ LpoApprox prec p s t := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : DecidablePred (fun u ↦ LpoApprox prec p u t) := Classical.decPred _
  simp only [lpoApproxPredecessors, Finset.mem_filter, mem_groundTermsBoundedDepth_iff,
    and_iff_right_iff_imp]
  exact LpoApprox.depth_le

/-- Coercion of `lpoApproxPredecessors prec p t` to `Set` equals `{s | LpoApprox prec p s t}`. -/
@[simp, grind =]
theorem coe_lpoApproxPredecessors (prec : F → F → Prop) (p : ℕ) (t : GroundTerm F ar) :
    (lpoApproxPredecessors prec p t : Set (GroundTerm F ar)) =
      {s : GroundTerm F ar | LpoApprox prec p s t} := by
  ext s; simp only [Finset.mem_coe, mem_lpoApproxPredecessors_iff]; rfl

/-- Over `[Finite F]`, the set `{s : GroundTerm F ar | LpoApprox prec p s t}` is finite. -/
theorem finite_setOf_lpoApprox {G : Type*} {arG : G → ℕ} [Finite G]
    (prec : G → G → Prop) (p : ℕ) (t : GroundTerm G arG) :
    ({s : GroundTerm G arG | LpoApprox prec p s t}).Finite := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [← coe_lpoApproxPredecessors]; exact (lpoApproxPredecessors prec p t).finite_toSet

/-- `(finite_setOf_lpoApprox prec p t).toFinset` equals `lpoApproxPredecessors prec p t`. -/
@[simp]
theorem toFinset_finite_setOf_lpoApprox (prec : F → F → Prop) (p : ℕ) (t : GroundTerm F ar) :
    (finite_setOf_lpoApprox prec p t).toFinset = lpoApproxPredecessors prec p t := by
  ext s; simp only [Set.Finite.mem_toFinset, mem_lpoApproxPredecessors_iff]; rfl

/-- Elementary upper bound on `#(lpoApproxPredecessors prec p t)` in terms of `t.depth + p`. -/
theorem card_lpoApproxPredecessors_le (prec : F → F → Prop) (p : ℕ) (t : GroundTerm F ar) :
    (lpoApproxPredecessors prec p t).card ≤
      (1 + Fintype.card F) ^ ((2 + maxArity F ar) ^ (t.depth + p)) := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : DecidablePred (fun s ↦ LpoApprox prec p s t) := Classical.decPred _
  exact (Finset.card_filter_le _ _).trans (card_groundTermsBoundedDepth_le (t.depth + p))

/-- Elementary upper bound on `#(lpoApproxPredecessors prec p t)` in terms of `t.size + p`. -/
theorem card_lpoApproxPredecessors_le_of_size (prec : F → F → Prop) (p : ℕ)
    (t : GroundTerm F ar) :
    (lpoApproxPredecessors prec p t).card ≤
      (1 + Fintype.card F) ^ ((2 + maxArity F ar) ^ (t.size + p)) :=
  (card_lpoApproxPredecessors_le prec p t).trans
    (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right t.depth_le_size p)))

end BuchholzFinitePredecessors

section NonVacuityWitnesses

private lemma groundTerm_func_ne_of_ne {F : Type*} {ar : F → ℕ} {g f : F}
    {b : Fin (ar g) → GroundTerm F ar} {a : Fin (ar f) → GroundTerm F ar} (hne : g ≠ f) :
    GroundTerm.func g b ≠ GroundTerm.func f a :=
  fun h ↦ hne (ofArity_func_inj h).1

private lemma groundTerm_unary_depth_eq_one {F : Type*} {ar : F → ℕ} (f : F) (hf : ar f = 1)
    (c : GroundTerm F ar) (hc : c.depth = 0) :
    (GroundTerm.func f (fun _ ↦ c)).depth = 1 := by
  change (Finset.univ : Finset (Fin (ar f))).sup (fun _ ↦ c.depth + 1) = 1
  simp only [hc, zero_add]
  have hne : (Finset.univ : Finset (Fin (ar f))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin (ar f) ↦ 1) hne.choose_spec)

private abbrev lpoFinAr : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private abbrev lpoZero : GroundTerm (Fin 3) lpoFinAr := GroundTerm.func 0 Fin.elim0

private abbrev lpoTop : GroundTerm (Fin 3) lpoFinAr := GroundTerm.func 2 Fin.elim0

private abbrev lpoSucc (t : GroundTerm (Fin 3) lpoFinAr) : GroundTerm (Fin 3) lpoFinAr :=
  GroundTerm.func 1 (fun _ ↦ t)

private lemma lpoZero_ne_lpoTop : lpoZero ≠ lpoTop :=
  groundTerm_func_ne_of_ne (by decide)

private lemma lpoZero_ne_lpoSucc (t : GroundTerm (Fin 3) lpoFinAr) : lpoZero ≠ lpoSucc t :=
  groundTerm_func_ne_of_ne (by decide)

private lemma lpoSucc_ne_lpoTop (t : GroundTerm (Fin 3) lpoFinAr) : lpoSucc t ≠ lpoTop :=
  groundTerm_func_ne_of_ne (by decide)

private instance instNontrivialGroundTermLpoFinAr : Nontrivial (GroundTerm (Fin 3) lpoFinAr) :=
  ⟨⟨lpoZero, lpoTop, lpoZero_ne_lpoTop⟩⟩

private lemma not_lpoLT_lpoSucc_lpoZero :
    ¬ LpoLT (· < · : Fin 3 → Fin 3 → Prop) (lpoSucc lpoZero) lpoZero := by
  intro h
  rcases lpoLT_func_iff.mp h with ⟨i, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, heq, hprec, _⟩
  · exact i.elim0
  · obtain ⟨h10, _⟩ := ofArity_func_inj heq
    exact absurd h10 (by decide)
  · obtain ⟨rfl, _⟩ := ofArity_func_inj heq
    exact absurd hprec (by decide)

private lemma lpoZero_depth : lpoZero.depth = 0 := rfl

private lemma lpoTop_depth : lpoTop.depth = 0 := rfl

private lemma lpoSucc_lpoZero_depth : (lpoSucc lpoZero).depth = 1 :=
  groundTerm_unary_depth_eq_one 1 rfl lpoZero lpoZero_depth

/-- Positive non-vacuity witness on `[Nontrivial]` carriers for `LpoApprox`. -/
theorem exists_nontrivial_lpoApprox :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (s t : GroundTerm F ar), s ≠ t ∧ LpoApprox prec 0 s t :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), lpoZero, lpoSucc lpoZero,
    lpoZero_ne_lpoSucc lpoZero, LpoApprox.arg_lt (ar := lpoFinAr) 1 (fun _ ↦ lpoZero) 0⟩

/-- Negative non-tautology witness on `[Nontrivial]` carriers for `LpoApprox`. -/
theorem exists_not_lpoApprox :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (s t : GroundTerm F ar), s ≠ t ∧ ¬ LpoApprox prec 0 s t :=
  ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), lpoSucc lpoZero, lpoZero,
    (lpoZero_ne_lpoSucc lpoZero).symm, fun h ↦ not_lpoLT_lpoSucc_lpoZero h.lpoLT⟩

/-- Active parameter-separation witness on `[Nontrivial]` carriers: distinct ground terms `s, t`
satisfying `LpoApprox prec 1 s t` while failing `LpoApprox prec 0 s t`. -/
theorem exists_lpoApprox_one_and_not_zero :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (s t : GroundTerm F ar),
      s ≠ t ∧ LpoApprox prec 1 s t ∧ ¬ LpoApprox prec 0 s t := by
  have hzero_top : LpoApprox (· < · : Fin 3 → Fin 3 → Prop) 1 lpoZero lpoTop :=
    lpoApprox_func_iff.mpr ⟨by rw [lpoZero_depth, lpoTop_depth]; omega,
      Or.inr (Or.inr ⟨0, Fin.elim0, rfl, by decide, fun j ↦ j.elim0⟩)⟩
  have hsucc_top : LpoApprox (· < · : Fin 3 → Fin 3 → Prop) 1 (lpoSucc lpoZero) lpoTop :=
    lpoApprox_func_iff.mpr ⟨by rw [lpoSucc_lpoZero_depth, lpoTop_depth],
      Or.inr (Or.inr ⟨1, fun _ ↦ lpoZero, rfl, by decide, fun _ ↦ hzero_top⟩)⟩
  have hnot_zero : ¬ LpoApprox (· < · : Fin 3 → Fin 3 → Prop) 0 (lpoSucc lpoZero) lpoTop :=
    fun h ↦ by
      have hd := h.depth_le; rw [lpoSucc_lpoZero_depth, lpoTop_depth] at hd; omega
  exact ⟨Fin 3, inferInstance, lpoFinAr, inferInstance, (· < ·), lpoSucc lpoZero, lpoTop,
    lpoSucc_ne_lpoTop lpoZero, hsucc_top, hnot_zero⟩

private abbrev lpoSepAr : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

private abbrev lpoSepLow : GroundTerm (Fin 4) lpoSepAr := GroundTerm.func 1 Fin.elim0

private abbrev lpoSepHigh : GroundTerm (Fin 4) lpoSepAr := GroundTerm.func 3 Fin.elim0

private abbrev lpoSepS : GroundTerm (Fin 4) lpoSepAr := GroundTerm.func 2 (fun _ ↦ lpoSepLow)

private abbrev lpoSepT : GroundTerm (Fin 4) lpoSepAr := GroundTerm.func 0 (fun _ ↦ lpoSepHigh)

private lemma lpoSepLow_ne_lpoSepHigh : lpoSepLow ≠ lpoSepHigh :=
  groundTerm_func_ne_of_ne (by decide)

private lemma lpoSepS_ne_lpoSepT : lpoSepS ≠ lpoSepT :=
  groundTerm_func_ne_of_ne (by decide)

private lemma lpoSepS_ne_lpoSepHigh : lpoSepS ≠ lpoSepHigh :=
  groundTerm_func_ne_of_ne (by decide)

private instance instNontrivialGroundTermLpoSepAr : Nontrivial (GroundTerm (Fin 4) lpoSepAr) :=
  ⟨⟨lpoSepLow, lpoSepHigh, lpoSepLow_ne_lpoSepHigh⟩⟩

private lemma lpoSepLow_depth : lpoSepLow.depth = 0 := rfl

private lemma lpoSepHigh_depth : lpoSepHigh.depth = 0 := rfl

private lemma lpoSepS_depth : lpoSepS.depth = 1 :=
  groundTerm_unary_depth_eq_one 2 rfl lpoSepLow lpoSepLow_depth

private lemma lpoSepT_depth : lpoSepT.depth = 1 :=
  groundTerm_unary_depth_eq_one 0 rfl lpoSepHigh lpoSepHigh_depth

/-- Strict separation between `LpoApprox prec 0` and top-level depth-guarded `LpoLT prec`:
there exist distinct ground terms `s, t` with `s.depth ≤ t.depth + 0` and `LpoLT prec s t`
for which `¬ LpoApprox prec 0 s t`. This shows that Buchholz's recursive depth bound and its
decidability instance `LpoApprox.instDecidableRelApprox` are genuinely distinct from
`LpoLT.instDecidableRel` guarded by a top-level depth check. -/
theorem LpoApprox.exists_lpoLT_depth_le_and_not :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (prec : F → F → Prop) (s t : GroundTerm F ar),
      s ≠ t ∧ s.depth ≤ t.depth + 0 ∧ LpoLT prec s t ∧ ¬ LpoApprox prec 0 s t := by
  have hlow_high : LpoLT (· < · : Fin 4 → Fin 4 → Prop) lpoSepLow lpoSepHigh :=
    lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨1, Fin.elim0, rfl, by decide, fun j ↦ j.elim0⟩))
  have hs_high : LpoLT (· < · : Fin 4 → Fin 4 → Prop) lpoSepS lpoSepHigh :=
    lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨2, fun _ ↦ lpoSepLow, rfl, by decide,
      fun _ ↦ hlow_high⟩))
  have hs_t : LpoLT (· < · : Fin 4 → Fin 4 → Prop) lpoSepS lpoSepT :=
    LpoLT.sub_of_lt_arg (a := fun _ ↦ lpoSepHigh) (f := (0 : Fin 4)) 0 hs_high
  have hnot_approx : ¬ LpoApprox (· < · : Fin 4 → Fin 4 → Prop) 0 lpoSepS lpoSepT := by
    intro h
    rcases h.elim_func with ⟨_, heq | hsub⟩ | ⟨_, heq, _⟩ | ⟨_, _, heq, hprec, _⟩
    · exact lpoSepS_ne_lpoSepHigh heq
    · have hd := hsub.depth_le
      rw [lpoSepS_depth, lpoSepHigh_depth] at hd
      omega
    · obtain ⟨h20, _⟩ := ofArity_func_inj heq
      exact absurd h20 (by decide)
    · obtain ⟨rfl, _⟩ := ofArity_func_inj heq
      exact absurd hprec (by decide)
  exact ⟨Fin 4, inferInstance, lpoSepAr, inferInstance, (· < ·), lpoSepS, lpoSepT,
    lpoSepS_ne_lpoSepT, by rw [lpoSepS_depth, lpoSepT_depth], hs_t, hnot_approx⟩

end NonVacuityWitnesses

end
