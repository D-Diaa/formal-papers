/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Computability.TermRewriting.TermFlattening

/-!
# Canonical Flat Rewrite Systems and Commutative Disequation Inference

Existence and uniqueness of the reduced canonical flat-and-constant rewrite system `R_κ` for a
fixed total well-founded ordering on constants, normal-form decision of ground congruence closure,
finiteness of `R_κ` for finite equational presentations, and disequation elimination for
commutative binary function symbols inside `namespace FirstOrder.Language`, proved under standard
Lean axioms.

## Main definitions

* `FirstOrder.Language.constRep`: least constant in the congruence class of `c` under a
  well-founded linear order on constants.
* `FirstOrder.Language.canonicalFlatSystem`: canonical interreduced flat-and-constant rewrite
  system `R_κ` associated with ground congruence `κ`.
* `FirstOrder.Language.canonicalForm`: canonical normal form of a ground term under
  `canonicalFlatSystem κ`.
* `FirstOrder.Language.SatisfiesCommAt`: commutativity predicate for a binary function symbol in a
  first-order structure.

## Main results

* `FirstOrder.Language.canonicalFlatSystem_isOrientedBy`,
  `FirstOrder.Language.canonicalFlatSystem_isTerminating`,
  `FirstOrder.Language.canonicalFlatSystem_isReduced`,
  `FirstOrder.Language.canonicalFlatSystem_isConfluent`,
  `FirstOrder.Language.canonicalFlatSystem_distinct_lhs`: orientation, termination,
  interreduction, confluence, and left-hand-side uniqueness of `canonicalFlatSystem κ`.
* `FirstOrder.Language.groundCongruenceClosure_canonicalFlatSystem_eq`,
  `FirstOrder.Language.groundCongruenceClosure_iff_canonicalForm_eq`: equivalence with ground
  congruence closure and canonical-form decision procedure for flat-and-constant presentations.
* `FirstOrder.Language.eq_canonicalFlatSystem_of_isReduced_of_isOriented`: uniqueness of the
  reduced oriented flat-and-constant system generating `κ`.
* `FirstOrder.Language.canonicalFlatSystem_finite`: finiteness of `canonicalFlatSystem κ` for
  finite constant and flat presentations.
* `FirstOrder.Language.comm_funMap_ne`,
  `FirstOrder.Language.semanticCongruenceClosure_comm_not_mem`: disequation inference for
  commutative binary function symbols.

## References

* L. Bachmair, A. Tiwari, and L. Vigneron, *Abstract congruence closure*, Journal of Automated
  Reasoning **31** (2003), no. 2, 129–168, `doi:10.1023/b:jars.0000009518.26415.49`,
  `Zbl 1040.03006`.
* D. Kapur, *Shostak's congruence closure as completion*, Rewriting Techniques and Applications
  (RTA-97), Springer, 1997, 23–37, `doi:10.1007/3-540-62950-5_59`, `Zbl 1379.68196`.
* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  `ISBN 978-0-521-45520-6`, `Zbl 0948.68098`.
* G. Nelson and D. C. Oppen, *Fast decision procedures based on congruence closure*, J. ACM **27**
  (1980), 356–364, `doi:10.1145/322186.322198`, `Zbl 0441.68111`.
-/

public section

universe u v w

namespace FirstOrder.Language

section CanonicalFlatSystem

variable {F : Type u} {ar : F → ℕ} {C : Type v} [LinearOrder C] [WellFoundedLT C]

/-- Least constant in the `κ`-congruence class of `c` with respect to a well-founded total
ordering on `C`. -/
noncomputable def constRep
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) (c : C) : C :=
  WellFoundedLT.min {d : C | κ (constTerm c) (constTerm d)} ⟨c, κ.refl _⟩

/-- Definitional expansion of `constRep`. -/
theorem constRep_def
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) (c : C) :
    constRep κ c = WellFoundedLT.min {d : C | κ (constTerm c) (constTerm d)} ⟨c, κ.refl _⟩ := by
  rw [constRep]

/-- `constRep κ c` is `κ`-congruent to `c`. -/
theorem constRep_mem
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) (c : C) :
    κ (constTerm c) (constTerm (constRep κ c)) :=
  WellFounded.min_mem wellFounded_lt {d : C | κ (constTerm c) (constTerm d)} ⟨c, κ.refl _⟩

/-- `constRep κ c` is minimal among constants `κ`-congruent to `c`. -/
theorem constRep_le
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))} {c d : C}
    (h : κ (constTerm c) (constTerm d)) : constRep κ c ≤ d :=
  WellFoundedLT.min_le h

/-- Every constant satisfies `constRep κ c ≤ c`. -/
theorem constRep_le_self
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) (c : C) :
    constRep κ c ≤ c :=
  constRep_le (κ.refl _)

/-- Two constants have the same `constRep` if and only if they are `κ`-congruent. -/
theorem constRep_eq_iff
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))} {c₁ c₂ : C} :
    constRep κ c₁ = constRep κ c₂ ↔ κ (constTerm c₁) (constTerm c₂) := by
  refine ⟨fun h ↦ κ.trans (constRep_mem κ c₁) (h ▸ κ.symm (constRep_mem κ c₂)), fun h ↦ ?_⟩
  exact le_antisymm
    (constRep_le (κ.trans h (constRep_mem κ c₂)))
    (constRep_le (κ.trans (κ.symm h) (constRep_mem κ c₁)))

/-- `constRep` is idempotent. -/
@[simp] theorem constRep_idem
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) (c : C) :
    constRep κ (constRep κ c) = constRep κ c :=
  constRep_eq_iff.mpr (κ.symm (constRep_mem κ c))

/-- Canonical reduced flat-and-constant rewrite system `R_S` associated with congruence `κ` and
total well-founded constant ordering `<`. -/
def canonicalFlatSystem
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) : Set (FlatOrConstRule F ar C) :=
  {r | (∃ c d, r = .const c d ∧ d = constRep κ c ∧ d ≠ c) ∨
    (∃ a d, r = .flat a d ∧ (∀ i, constRep κ (a.args i) = a.args i) ∧
      constRep κ d = d ∧ κ a.toTerm (constTerm d))}

/-- Definitional expansion of `canonicalFlatSystem`. -/
theorem canonicalFlatSystem_def
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    canonicalFlatSystem κ =
      {r | (∃ c d, r = .const c d ∧ d = constRep κ c ∧ d ≠ c) ∨
        (∃ a d, r = .flat a d ∧ (∀ i, constRep κ (a.args i) = a.args i) ∧
          constRep κ d = d ∧ κ a.toTerm (constTerm d))} := by
  rw [canonicalFlatSystem]

/-- Membership characterization for `canonicalFlatSystem`. -/
@[simp] theorem mem_canonicalFlatSystem_iff
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))} {r : FlatOrConstRule F ar C} :
    r ∈ canonicalFlatSystem κ ↔
      (∃ c d, r = .const c d ∧ d = constRep κ c ∧ d ≠ c) ∨
      (∃ a d, r = .flat a d ∧ (∀ i, constRep κ (a.args i) = a.args i) ∧
        constRep κ d = d ∧ κ a.toTerm (constTerm d)) :=
  Iff.rfl

/-- `canonicalFlatSystem κ` is oriented by `<` on constants. -/
theorem canonicalFlatSystem_isOrientedBy
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    IsFlatSystemOrientedBy (· < ·) (canonicalFlatSystem κ) := by
  rw [isFlatSystemOrientedBy_iff]
  rintro r (⟨c, d, rfl, rfl, hne⟩ | ⟨a, d, rfl, _, _, _⟩)
  · rw [FlatOrConstRule.isOrientedBy_const]
    exact lt_of_le_of_ne (constRep_le_self κ c) hne
  · rw [FlatOrConstRule.isOrientedBy_flat]; trivial

/-- `canonicalFlatSystem κ` is terminating. -/
theorem canonicalFlatSystem_isTerminating
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    Relation.IsTerminating (TermRewriteStep (FlatOrConstRule.toPairs (canonicalFlatSystem κ))) :=
  isTerminating_flatOrConst (canonicalFlatSystem_isOrientedBy κ)

omit [LinearOrder C] [WellFoundedLT C] in
private lemma exists_const_rule_of_step_constTerm
    {R : Set (FlatOrConstRule F ar C)} {c : C}
    {t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))}
    (ht : TermRewriteStep (FlatOrConstRule.toPairs R) (constTerm c) t) :
    ∃ d, FlatOrConstRule.const c d ∈ R ∧ t = constTerm d := by
  rw [constTerm_def] at ht
  cases ht with
  | root hmem =>
    rw [FlatOrConstRule.mem_toPairs_iff] at hmem
    rcases hmem with ⟨r, hr, hpair⟩
    have hfst := congrArg Prod.fst hpair
    have hsnd := congrArg Prod.snd hpair
    rw [FlatOrConstRule.toPair_fst] at hfst
    rw [FlatOrConstRule.toPair_snd, FlatOrConstRule.rhs_def] at hsnd
    cases r with
    | const c' d' =>
      rw [FlatOrConstRule.lhs_const, ← constTerm_def, constTerm_inj] at hfst
      subst hfst
      rw [FlatOrConstRule.rhsConst_const] at hsnd
      exact ⟨d', hr, hsnd.symm⟩
    | flat a d' =>
      rw [FlatOrConstRule.lhs_flat, ← constTerm_def] at hfst
      exact absurd hfst (FlatApp.toTerm_ne_constTerm a c)
  | cong _ i _ _ => exact Fin.elim0 i

omit [LinearOrder C] [WellFoundedLT C] in
private lemma exists_flat_rule_of_root_mem
    {R : Set (FlatOrConstRule F ar C)} {a : FlatApp F ar C}
    {t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))}
    (hmem : (a.toTerm, t) ∈ FlatOrConstRule.toPairs R) :
    ∃ d, FlatOrConstRule.flat a d ∈ R ∧ t = constTerm d := by
  rw [FlatOrConstRule.mem_toPairs_iff] at hmem
  rcases hmem with ⟨r, hr, hpair⟩
  have hfst := congrArg Prod.fst hpair
  have hsnd := congrArg Prod.snd hpair
  rw [FlatOrConstRule.toPair_fst] at hfst
  rw [FlatOrConstRule.toPair_snd, FlatOrConstRule.rhs_def] at hsnd
  cases r with
  | const c' d' =>
    rw [FlatOrConstRule.lhs_const] at hfst
    exact absurd hfst.symm (FlatApp.toTerm_ne_constTerm a c')
  | flat a' d' =>
    rw [FlatOrConstRule.lhs_flat, FlatApp.toTerm_inj] at hfst
    subst hfst
    rw [FlatOrConstRule.rhsConst_flat] at hsnd
    exact ⟨d', hr, hsnd.symm⟩

private lemma isNormalForm_constTerm_of_constRep_eq
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))}
    {R : Set (FlatOrConstRule F ar C)}
    (hsub : R ⊆ canonicalFlatSystem κ) {c : C} (hc : constRep κ c = c) :
    Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R)) (constTerm c) := by
  rw [Relation.isNormalForm_iff]
  intro t ht
  rcases exists_const_rule_of_step_constTerm ht with ⟨d, hr, _⟩
  rcases (mem_canonicalFlatSystem_iff).mp (hsub hr) with
    ⟨c', d', hreq, rfl, hne⟩ | ⟨_, _, hreq, _, _, _⟩
  · injection hreq with hceq _
    exact hne (hceq ▸ hc)
  · cases hreq

/-- `canonicalFlatSystem κ` is reduced (`IsReducedTermSystem`). -/
theorem canonicalFlatSystem_isReduced
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    IsReducedTermSystem (FlatOrConstRule.toPairs (canonicalFlatSystem κ)) := by
  rw [isReducedTermSystem_iff]
  rintro p hp
  rw [FlatOrConstRule.mem_toPairs_iff] at hp
  rcases hp with ⟨r, hr, rfl⟩
  rw [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd, FlatOrConstRule.rhs_def]
  have hdiff : FlatOrConstRule.toPairs (canonicalFlatSystem κ) \ {r.toPair} =
      FlatOrConstRule.toPairs (canonicalFlatSystem κ \ {r}) := by
    ext q; simp only [Set.mem_sdiff, Set.mem_singleton_iff, FlatOrConstRule.mem_toPairs_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r', hr', rfl⟩, hne⟩
      exact ⟨r', ⟨hr', fun h ↦ hne (congrArg FlatOrConstRule.toPair h)⟩, rfl⟩
    · rintro ⟨r', ⟨hr', hne⟩, rfl⟩
      exact ⟨⟨r', hr', rfl⟩, fun h ↦ hne (FlatOrConstRule.toPair_injective h)⟩
  rw [hdiff]
  rcases (mem_canonicalFlatSystem_iff).mp hr with
    ⟨c, d, rfl, rfl, _⟩ | ⟨a, d, rfl, ha, hd, hk⟩
  · rw [FlatOrConstRule.rhsConst_const]
    refine ⟨?_, isNormalForm_constTerm_of_constRep_eq Set.sdiff_subset (constRep_idem κ c)⟩
    rw [FlatOrConstRule.lhs_const, Relation.isNormalForm_iff]
    intro t ht
    rcases exists_const_rule_of_step_constTerm ht with ⟨d', ⟨hr', hne'⟩, _⟩
    rcases (mem_canonicalFlatSystem_iff).mp hr' with
      ⟨c', d'', hreq, rfl, _⟩ | ⟨_, _, hreq, _, _, _⟩
    · injection hreq with hceq hdeq
      subst hceq hdeq
      exact hne' rfl
    · cases hreq
  · rw [FlatOrConstRule.rhsConst_flat]
    refine ⟨?_, isNormalForm_constTerm_of_constRep_eq Set.sdiff_subset hd⟩
    rw [FlatOrConstRule.lhs_flat, FlatApp.toTerm_def, Relation.isNormalForm_iff]
    intro t ht
    cases ht with
    | root hmem =>
      rw [← FlatApp.toTerm_def] at hmem
      rcases exists_flat_rule_of_root_mem hmem with ⟨d', ⟨hr', hne'⟩, _⟩
      rcases (mem_canonicalFlatSystem_iff).mp hr' with
        ⟨_, _, hreq, _, _⟩ | ⟨a', d'', hreq, _, hd', hk'⟩
      · cases hreq
      · injection hreq with haeq hdeq; subst haeq hdeq
        have hdd' : κ (constTerm d') (constTerm d) := κ.trans (κ.symm hk') hk
        have heqd := hd'.symm.trans ((constRep_eq_iff.mpr hdd').trans hd)
        subst heqd; exact hne' rfl
    | cong _ i hstep _ =>
      exact (Relation.isNormalForm_iff.mp
        (isNormalForm_constTerm_of_constRep_eq Set.sdiff_subset (ha i))) _ hstep

/-- `canonicalFlatSystem κ` is confluent. -/
theorem canonicalFlatSystem_isConfluent
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    Relation.IsConfluent (TermRewriteStep (FlatOrConstRule.toPairs (canonicalFlatSystem κ))) :=
  isConfluent_of_isReduced_flatOrConst (canonicalFlatSystem_isReduced κ)

/-- No two distinct rules in `canonicalFlatSystem κ` share the same left-hand side. -/
theorem canonicalFlatSystem_distinct_lhs
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))}
    {r₁ r₂ : FlatOrConstRule F ar C}
    (hr₁ : r₁ ∈ canonicalFlatSystem κ) (hr₂ : r₂ ∈ canonicalFlatSystem κ)
    (hlhs : r₁.lhs = r₂.lhs) : r₁ = r₂ := by
  rcases (mem_canonicalFlatSystem_iff).mp hr₁ with
    ⟨c₁, d₁, rfl, rfl, _⟩ | ⟨a₁, d₁, rfl, _, hd₁, hk₁⟩ <;>
  rcases (mem_canonicalFlatSystem_iff).mp hr₂ with
    ⟨c₂, d₂, rfl, rfl, _⟩ | ⟨a₂, d₂, rfl, _, hd₂, hk₂⟩
  · rw [FlatOrConstRule.lhs_const, FlatOrConstRule.lhs_const, constTerm_inj] at hlhs
    subst hlhs; rfl
  · rw [FlatOrConstRule.lhs_const, FlatOrConstRule.lhs_flat] at hlhs
    exact absurd hlhs.symm (FlatApp.toTerm_ne_constTerm a₂ c₁)
  · rw [FlatOrConstRule.lhs_flat, FlatOrConstRule.lhs_const] at hlhs
    exact absurd hlhs (FlatApp.toTerm_ne_constTerm a₁ c₂)
  · rw [FlatOrConstRule.lhs_flat, FlatOrConstRule.lhs_flat, FlatApp.toTerm_inj] at hlhs
    subst hlhs
    have heq : d₁ = d₂ :=
      hd₁.symm.trans ((constRep_eq_iff.mpr (κ.trans (κ.symm hk₁) hk₂)).trans hd₂)
    subst heq; rfl

/-- The ground congruence generated by `canonicalFlatSystem κ` is always contained in `κ`. -/
theorem groundCongruenceClosure_canonicalFlatSystem_le
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (FlatOrConstRule.toPairs (canonicalFlatSystem κ)) ≤ κ := by
  rw [Congruence.groundCongruenceClosure_le_iff]
  intro p hp
  rw [FlatOrConstRule.mem_toPairs_iff] at hp
  rcases hp with ⟨r, hr, rfl⟩
  rw [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd, FlatOrConstRule.rhs_def]
  rcases (mem_canonicalFlatSystem_iff).mp hr with
    ⟨c, d, rfl, rfl, _⟩ | ⟨a, d, rfl, _, _, hk⟩
  · rw [FlatOrConstRule.lhs_const, FlatOrConstRule.rhsConst_const]
    exact constRep_mem κ c
  · rw [FlatOrConstRule.lhs_flat, FlatOrConstRule.rhsConst_flat]
    exact hk

private lemma groundCongruenceClosure_canonicalFlatSystem_const_to_rep
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) (c : C) :
    Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (FlatOrConstRule.toPairs (canonicalFlatSystem κ)) (constTerm c)
      (constTerm (constRep κ c)) := by
  by_cases h : constRep κ c = c
  · rw [h]; exact Congruence.groundCongruenceClosure_refl _ _
  · have hmem : FlatOrConstRule.const (F := F) (ar := ar) c (constRep κ c) ∈
        canonicalFlatSystem κ :=
      (mem_canonicalFlatSystem_iff).mpr (Or.inl ⟨c, constRep κ c, rfl, rfl, h⟩)
    simpa only [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd, FlatOrConstRule.lhs_const,
      FlatOrConstRule.rhs_def, FlatOrConstRule.rhsConst_const] using
      Congruence.groundCongruenceClosure_of_mem
        ((FlatOrConstRule.mem_toPairs_iff).mpr
          ⟨.const c (constRep κ c), hmem, FlatOrConstRule.toPair_def _⟩)

/-- For any flat-and-constant equation set `flatConstPairs E_C E_F`, the ground congruence closure
of `canonicalFlatSystem κ` equals `κ`. -/
theorem groundCongruenceClosure_canonicalFlatSystem_eq
    (E_C : Set (C × C)) (E_F : Set (FlatEq F ar C)) :
    Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (FlatOrConstRule.toPairs (canonicalFlatSystem
          (Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            (flatConstPairs E_C E_F)))) =
      Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs E_C E_F) := by
  let κ := Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    (flatConstPairs E_C E_F)
  refine le_antisymm (groundCongruenceClosure_canonicalFlatSystem_le κ) ?_
  rw [Congruence.groundCongruenceClosure_le_iff]
  intro p hp
  rcases (mem_flatConstPairs_iff).mp hp with ⟨q, hq, rfl⟩ | ⟨e, he, rfl⟩
  · have hk : κ (constTerm q.1) (constTerm q.2) :=
      Congruence.groundCongruenceClosure_of_mem ((mem_flatConstPairs_iff).mpr (Or.inl ⟨q, hq, rfl⟩))
    have hrep := constRep_eq_iff.mpr hk
    exact Congruence.groundCongruenceClosure_trans
      (groundCongruenceClosure_canonicalFlatSystem_const_to_rep κ q.1)
      (hrep ▸ Congruence.groundCongruenceClosure_symm
        (groundCongruenceClosure_canonicalFlatSystem_const_to_rep κ q.2))
  · rw [FlatEq.toPair_fst, FlatEq.toPair_snd]
    let a' : FlatApp F ar C := ⟨e.1.sym, e.1.hpos, fun i ↦ constRep κ (e.1.args i)⟩
    have ha'_cong :
        Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (FlatOrConstRule.toPairs (canonicalFlatSystem κ)) e.1.toTerm a'.toTerm := by
      rw [FlatApp.toTerm_def, FlatApp.toTerm_def]
      exact Congruence.groundCongruenceClosure_fun_equiv
        (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        ⟨Sum.inl e.1.sym, rfl⟩
        fun i ↦ groundCongruenceClosure_canonicalFlatSystem_const_to_rep κ (e.1.args i)
    have hke : κ a'.toTerm (constTerm (constRep κ e.2)) := by
      have ha'k : κ e.1.toTerm a'.toTerm := by
        rw [FlatApp.toTerm_def, FlatApp.toTerm_def]
        exact κ.fun_equiv (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          ⟨Sum.inl e.1.sym, rfl⟩ fun i ↦ constRep_mem κ (e.1.args i)
      have hek : κ e.1.toTerm (constTerm e.2) :=
        Congruence.groundCongruenceClosure_of_mem
          ((mem_flatConstPairs_iff).mpr (Or.inr ⟨e, he, FlatEq.toPair_def e⟩))
      exact κ.trans (κ.symm ha'k) (κ.trans hek (constRep_mem κ e.2))
    have hrule : FlatOrConstRule.flat a' (constRep κ e.2) ∈ canonicalFlatSystem κ :=
      (mem_canonicalFlatSystem_iff).mpr
        (Or.inr ⟨a', constRep κ e.2, rfl, fun i ↦ constRep_idem κ _, constRep_idem κ _, hke⟩)
    have ha'_rhs :
        Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (FlatOrConstRule.toPairs (canonicalFlatSystem κ))
          a'.toTerm (constTerm (constRep κ e.2)) := by
      simpa only [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd, FlatOrConstRule.lhs_flat,
        FlatOrConstRule.rhs_def, FlatOrConstRule.rhsConst_flat] using
        Congruence.groundCongruenceClosure_of_mem
          ((FlatOrConstRule.mem_toPairs_iff).mpr
            ⟨.flat a' (constRep κ e.2), hrule, FlatOrConstRule.toPair_def _⟩)
    exact Congruence.groundCongruenceClosure_trans ha'_cong
      (Congruence.groundCongruenceClosure_trans ha'_rhs
        (Congruence.groundCongruenceClosure_symm
          (groundCongruenceClosure_canonicalFlatSystem_const_to_rep κ e.2)))

/-- Canonical signature (normal form) `t̂` of a ground term `t` under `canonicalFlatSystem κ`. -/
noncomputable def canonicalForm
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
    (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) :=
  (canonicalFlatSystem_isTerminating κ).normalForm t

/-- Definitional expansion of `canonicalForm`. -/
theorem canonicalForm_def
    (κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
    (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    canonicalForm κ t = (canonicalFlatSystem_isTerminating κ).normalForm t := by rfl

/-- **Canonical Form Decision Theorem**: two ground terms `g₁, g₂` are congruent modulo
`flatConstPairs E_C E_F` if and only if their canonical forms coincide (`g₁^ = g₂^`). -/
theorem groundCongruenceClosure_iff_canonicalForm_eq
    (E_C : Set (C × C)) (E_F : Set (FlatEq F ar C))
    (g₁ g₂ : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs E_C E_F) g₁ g₂ ↔
      canonicalForm
          (Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            (flatConstPairs E_C E_F)) g₁ =
        canonicalForm
          (Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            (flatConstPairs E_C E_F)) g₂ := by
  let κ := Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    (flatConstPairs E_C E_F)
  nth_rw 1 [← groundCongruenceClosure_canonicalFlatSystem_eq E_C E_F]
  rw [← eqvGen_termRewriteStep_iff_groundCongruenceClosure, canonicalForm_def, canonicalForm_def]
  exact (canonicalFlatSystem_isTerminating κ).eqvGen_iff_normalForm_eq
    (canonicalFlatSystem_isConfluent κ)

private lemma isNormalForm_constTerm_rep_of_oriented
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))}
    {R' : Set (FlatOrConstRule F ar C)}
    (horient : IsFlatSystemOrientedBy (· < ·) R')
    (hcong : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (FlatOrConstRule.toPairs R') = κ) (c : C) :
    Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R'))
      (constTerm (constRep κ c)) := by
  rw [Relation.isNormalForm_iff]
  intro t ht
  rcases exists_const_rule_of_step_constTerm ht with ⟨d', hr, _⟩
  have hlt : d' < constRep κ c := by
    simpa [FlatOrConstRule.isOrientedBy_const] using (isFlatSystemOrientedBy_iff.mp horient) _ hr
  have hk'' : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (FlatOrConstRule.toPairs R') (constTerm (constRep κ c)) (constTerm d') := by
    simpa only [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd, FlatOrConstRule.lhs_const,
      FlatOrConstRule.rhs_def, FlatOrConstRule.rhsConst_const] using
      Congruence.groundCongruenceClosure_of_mem
        ((FlatOrConstRule.mem_toPairs_iff).mpr ⟨.const _ _, hr, FlatOrConstRule.toPair_def _⟩)
  exact not_le_of_gt hlt (constRep_le (κ.trans (constRep_mem κ c) (hcong ▸ hk'')))

omit [WellFoundedLT C] in
private lemma isNormalForm_rhs_of_isReduced_of_isOriented
    {R' : Set (FlatOrConstRule F ar C)}
    (horient : IsFlatSystemOrientedBy (· < ·) R')
    (hred : IsReducedTermSystem (FlatOrConstRule.toPairs R'))
    {r : FlatOrConstRule F ar C} (hr : r ∈ R') :
    Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R')) r.rhs := by
  have hrhs := (isReducedTermSystem_iff.mp hred _
    ((FlatOrConstRule.mem_toPairs_iff).mpr ⟨r, hr, rfl⟩)).2
  rw [FlatOrConstRule.toPair_snd] at hrhs
  rw [FlatOrConstRule.rhs_def, Relation.isNormalForm_iff] at hrhs ⊢
  intro t ht
  refine hrhs t ?_
  rw [constTerm_def] at ht
  cases ht with
  | root hmem =>
    rw [FlatOrConstRule.mem_toPairs_iff] at hmem
    rcases hmem with ⟨r', hr', hpair⟩
    have hfst := congrArg Prod.fst hpair
    rw [FlatOrConstRule.toPair_fst] at hfst
    have hne : r'.toPair ≠ r.toPair := by
      intro heq
      have hrr := FlatOrConstRule.toPair_injective heq
      subst hrr
      cases r' with
      | const c d =>
        have hlt : d < c := by
          simpa [FlatOrConstRule.isOrientedBy_const] using
            (isFlatSystemOrientedBy_iff.mp horient) _ hr
        rw [FlatOrConstRule.lhs_const, FlatOrConstRule.rhsConst_const, ← constTerm_def,
          constTerm_inj] at hfst
        exact ne_of_lt hlt hfst.symm
      | flat a d =>
        rw [FlatOrConstRule.lhs_flat, FlatOrConstRule.rhsConst_flat, ← constTerm_def] at hfst
        exact FlatApp.toTerm_ne_constTerm a d hfst
    rw [← constTerm_def] at hpair
    exact TermRewriteStep.root
      ⟨(FlatOrConstRule.mem_toPairs_iff).mpr ⟨r', hr', hpair⟩, hpair ▸ hne⟩
  | cong _ i _ _ => exact Fin.elim0 i

/-- **Uniqueness of Reduced Canonical System**: for a fixed well-founded total ordering `<` on `C`,
any oriented, reduced flat-and-constant rewrite system `R'` generating congruence `κ` must equal
`canonicalFlatSystem κ`. -/
theorem eq_canonicalFlatSystem_of_isReduced_of_isOriented
    {κ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Congruence
      (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))}
    {R' : Set (FlatOrConstRule F ar C)}
    (horient : IsFlatSystemOrientedBy (· < ·) R')
    (hred : IsReducedTermSystem (FlatOrConstRule.toPairs R'))
    (hcong : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (FlatOrConstRule.toPairs R') = κ) :
    R' = canonicalFlatSystem κ := by
  -- Step 1: Characterize normal-form constants of `R'` via `constRep κ`.
  have hconf : Relation.IsConfluent (TermRewriteStep (FlatOrConstRule.toPairs R')) :=
    isConfluent_of_isReduced_flatOrConst hred
  have hnf_of_rep : ∀ c : C,
      Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R'))
        (constTerm (constRep κ c)) :=
    isNormalForm_constTerm_rep_of_oriented horient hcong
  have hnf_iff : ∀ c : C,
      Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R')) (constTerm c) ↔
        constRep κ c = c := by
    intro c
    refine ⟨fun hnf ↦ ?_, fun h ↦ h ▸ hnf_of_rep c⟩
    have hcc : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (FlatOrConstRule.toPairs R') (constTerm c) (constTerm (constRep κ c)) :=
      hcong.symm ▸ constRep_mem κ c
    exact ((constTerm_inj c (constRep κ c)).mp
      (eq_of_eqvGen_of_isNormalForm_of_isConfluent_term hconf hcc hnf (hnf_of_rep c))).symm
  have hdiff_nf : ∀ r ∈ R',
      Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R')) r.rhs :=
    fun _ hr ↦ isNormalForm_rhs_of_isReduced_of_isOriented horient hred hr
  -- Step 2: Show `R' ⊆ canonicalFlatSystem κ` using reducedness of `R'`.
  ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have hkr : κ r.lhs r.rhs := by
      rw [← hcong]
      simpa only [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd] using
        Congruence.groundCongruenceClosure_of_mem
          ((FlatOrConstRule.mem_toPairs_iff).mpr ⟨r, hr, FlatOrConstRule.toPair_def r⟩)
    have hrhs_rep : constRep κ r.rhsConst = r.rhsConst := by
      have hnf := hdiff_nf r hr; rw [FlatOrConstRule.rhs_def] at hnf
      exact (hnf_iff r.rhsConst).mp hnf
    cases r with
    | const c d =>
      have hlt : d < c := by
        simpa [FlatOrConstRule.isOrientedBy_const] using
          (isFlatSystemOrientedBy_iff.mp horient) _ hr
      rw [FlatOrConstRule.lhs_const, FlatOrConstRule.rhs_def,
        FlatOrConstRule.rhsConst_const] at hkr
      rw [FlatOrConstRule.rhsConst_const] at hrhs_rep
      exact (mem_canonicalFlatSystem_iff).mpr
        (Or.inl ⟨c, d, rfl, hrhs_rep.symm.trans (constRep_eq_iff.mpr (κ.symm hkr)), ne_of_lt hlt⟩)
    | flat a d =>
      rw [FlatOrConstRule.lhs_flat, FlatOrConstRule.rhs_def, FlatOrConstRule.rhsConst_flat] at hkr
      rw [FlatOrConstRule.rhsConst_flat] at hrhs_rep
      have ha : ∀ i, constRep κ (a.args i) = a.args i := by
        intro i; rw [← hnf_iff, Relation.isNormalForm_iff]; intro t ht
        have hlhs := (isReducedTermSystem_iff.mp hred _
          ((FlatOrConstRule.mem_toPairs_iff).mpr ⟨.flat a d, hr, rfl⟩)).1
        rw [FlatOrConstRule.toPair_fst, FlatOrConstRule.lhs_flat, FlatApp.toTerm_def,
          Relation.isNormalForm_iff] at hlhs
        let fn : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions (ar a.sym) :=
          ⟨Sum.inl a.sym, rfl⟩
        refine hlhs (Term.func fn (Function.update (fun j ↦ constTerm (a.args j)) i t))
          (TermRewriteStep.cong fn i ?_ fun j hj ↦ ?_)
        · rw [Function.update_self]; rw [constTerm_def] at ht
          cases ht with
          | root hmem =>
            have hne : (constTerm (a.args i), t) ≠ (FlatOrConstRule.flat a d).toPair := by
              intro heq; have h1 := congrArg Prod.fst heq
              rw [FlatOrConstRule.toPair_fst, FlatOrConstRule.lhs_flat] at h1
              exact (FlatApp.toTerm_ne_constTerm a (a.args i)) h1.symm
            rw [← constTerm_def] at hmem
            exact TermRewriteStep.root ⟨hmem, hne⟩
          | cong _ j _ _ => exact Fin.elim0 j
        · exact (Function.update_of_ne hj t (fun j ↦ constTerm (a.args j))).symm
      exact (mem_canonicalFlatSystem_iff).mpr (Or.inr ⟨a, d, rfl, ha, hrhs_rep, hkr⟩)
  -- Step 3: Show `canonicalFlatSystem κ ⊆ R'` by reducibility of canonical rule left-hand sides.
  · rcases (mem_canonicalFlatSystem_iff).mp hr with
      ⟨c, d, rfl, rfl, hne⟩ | ⟨a, d, rfl, ha, hd, hk⟩
    · have hnotnf : ¬ Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R'))
          (constTerm c) := by rw [hnf_iff]; exact hne
      rw [Relation.isNormalForm_iff, not_forall] at hnotnf
      rcases hnotnf with ⟨t, ht⟩; push Not at ht
      rcases exists_const_rule_of_step_constTerm ht with ⟨d', hr', _⟩
      have hdd' : constRep κ c = d' := by
        have hd'rep : constRep κ d' = d' := by
          rw [← hnf_iff]
          simpa [FlatOrConstRule.rhs_def, FlatOrConstRule.rhsConst_const] using hdiff_nf _ hr'
        have hk' : κ (constTerm c) (constTerm d') := by
          have hk'' : Congruence.groundCongruenceClosure
              (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
              (FlatOrConstRule.toPairs R') (constTerm c) (constTerm d') := by
            simpa only [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd,
              FlatOrConstRule.lhs_const, FlatOrConstRule.rhs_def,
              FlatOrConstRule.rhsConst_const] using
              Congruence.groundCongruenceClosure_of_mem
                ((FlatOrConstRule.mem_toPairs_iff).mpr
                  ⟨.const c d', hr', FlatOrConstRule.toPair_def _⟩)
          exact hcong ▸ hk''
        exact (constRep_eq_iff.mpr hk').trans hd'rep
      rwa [hdd']
    · have hnotnf : ¬ Relation.IsNormalForm (TermRewriteStep (FlatOrConstRule.toPairs R'))
          a.toTerm := by
        intro hnf
        have hcc : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            (FlatOrConstRule.toPairs R') a.toTerm (constTerm d) := hcong.symm ▸ hk
        exact FlatApp.toTerm_ne_constTerm a d
          (eq_of_eqvGen_of_isNormalForm_of_isConfluent_term hconf hcc hnf ((hnf_iff d).mpr hd))
      rw [Relation.isNormalForm_iff, not_forall] at hnotnf
      rcases hnotnf with ⟨t, ht⟩; push Not at ht; rw [FlatApp.toTerm_def] at ht
      cases ht with
      | root hmem =>
        rw [← FlatApp.toTerm_def] at hmem
        rcases exists_flat_rule_of_root_mem hmem with ⟨d', hr', _⟩
        have hd' : constRep κ d' = d' := by
          rw [← hnf_iff]
          simpa [FlatOrConstRule.rhs_def, FlatOrConstRule.rhsConst_flat] using hdiff_nf _ hr'
        have hk' : κ a.toTerm (constTerm d') := by
          have hk'' : Congruence.groundCongruenceClosure
              (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
              (FlatOrConstRule.toPairs R') a.toTerm (constTerm d') := by
            simpa only [FlatOrConstRule.toPair_fst, FlatOrConstRule.toPair_snd,
              FlatOrConstRule.lhs_flat, FlatOrConstRule.rhs_def,
              FlatOrConstRule.rhsConst_flat] using
              Congruence.groundCongruenceClosure_of_mem
                ((FlatOrConstRule.mem_toPairs_iff).mpr
                  ⟨.flat a d', hr', FlatOrConstRule.toPair_def _⟩)
          exact hcong ▸ hk''
        have hdd' : d = d' :=
          hd.symm.trans ((constRep_eq_iff.mpr (κ.trans (κ.symm hk) hk')).trans hd')
        rwa [hdd']
      | cong _ i hstep _ =>
        exact absurd hstep (Relation.isNormalForm_iff.mp ((hnf_iff (a.args i)).mpr (ha i)) _)

omit [LinearOrder C] [WellFoundedLT C] in
private lemma canonicalFlatSystem_flat_mem_image (E_C : Set (C × C)) (E_F : Set (FlatEq F ar C))
    {a : FlatApp F ar C} {d : C}
    (hk : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (flatConstPairs E_C E_F) a.toTerm (constTerm d)) :
    ∃ e ∈ E_F, ∃ hsym : e.1.sym = a.sym,
      (∀ i : Fin (ar e.1.sym),
        Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (flatConstPairs E_C E_F)
          (constTerm (a.args (Fin.cast (congrArg ar hsym) i)))
          (constTerm (e.1.args i))) ∧
      Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs E_C E_F) (constTerm e.2) (constTerm d) := by
  classical
  let κ := Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    (flatConstPairs E_C E_F)
  let inst : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Structure (Option κ.Quotient) :=
    { funMap := fun {n} fn args ↦ match fn with
        | ⟨Sum.inr c, _⟩ => some (κ.toQuotient (constTerm c))
        | ⟨Sum.inl h, hh⟩ =>
          if hex : ∃ e ∈ E_F, ∃ hsym : e.1.sym = h,
              ∀ i : Fin (ar e.1.sym),
                args (Fin.cast ((congrArg ar hsym).trans hh) i) =
                  some (κ.toQuotient (constTerm (e.1.args i)))
          then some (κ.toQuotient (Classical.choose hex).1.toTerm) else none
      RelMap := fun _ _ ↦ False }
  let _ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Structure (Option κ.Quotient) := inst
  have hMod : GroundModels (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (Option κ.Quotient) (flatConstPairs E_C E_F) := by
    rw [groundModels_iff]; intro p hp
    rcases (mem_flatConstPairs_iff).mp hp with ⟨q, hq, rfl⟩ | ⟨e, he, rfl⟩
    · rw [constTerm_def, constTerm_def, Term.realize_func, Term.realize_func]
      exact congrArg some (Congruence.toQuotient_eq_iff.mpr
        (Congruence.groundCongruenceClosure_of_mem
          ((mem_flatConstPairs_iff).mpr (Or.inl ⟨q, hq, rfl⟩))))
    · rw [FlatEq.toPair_fst, FlatEq.toPair_snd, FlatApp.toTerm_def, Term.realize_func,
        constTerm_def, Term.realize_func]
      have hex : ∃ e' ∈ E_F, ∃ hsym : e'.1.sym = e.1.sym,
          ∀ i : Fin (ar e'.1.sym),
            (@Term.realize (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) (Option κ.Quotient)
                inst Empty Empty.elim
                (constTerm (e.1.args (Fin.cast (congrArg ar hsym) i)))) =
              some (κ.toQuotient (constTerm (e'.1.args i))) :=
        ⟨e, he, rfl, fun i ↦ by rw [constTerm_def, Term.realize_func]; rfl⟩
      change (if hex' : ∃ e' ∈ E_F, ∃ hsym : e'.1.sym = e.1.sym,
          ∀ i : Fin (ar e'.1.sym),
            (@Term.realize (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) (Option κ.Quotient)
                inst Empty Empty.elim
                (constTerm (e.1.args (Fin.cast ((congrArg ar hsym).trans rfl) i)))) =
              some (κ.toQuotient (constTerm (e'.1.args i)))
        then some (κ.toQuotient (Classical.choose hex').1.toTerm) else none) =
          some (κ.toQuotient (constTerm e.2))
      split_ifs with hex'
      · refine congrArg some (Congruence.toQuotient_eq_iff.mpr ?_)
        rcases Classical.choose_spec hex' with ⟨he', hsym, hargs⟩
        generalize he'_eq : Classical.choose hex' = e' at he' hsym hargs ⊢
        have hek : κ e.1.toTerm (constTerm e.2) :=
          Congruence.groundCongruenceClosure_of_mem
            ((mem_flatConstPairs_iff).mpr (Or.inr ⟨e, he, FlatEq.toPair_def e⟩))
        have he'e : κ e'.1.toTerm e.1.toTerm := by
          have harg : ∀ i : Fin (ar e'.1.sym),
              κ (constTerm (e'.1.args i))
                (constTerm (e.1.args (Fin.cast (congrArg ar hsym) i))) := by
            intro i; have hi := hargs i; rw [constTerm_def, Term.realize_func] at hi
            exact κ.symm (Congruence.toQuotient_eq_iff.mp (Option.some.inj hi))
          rw [FlatApp.toTerm_def, FlatApp.toTerm_def]
          rcases e' with ⟨⟨s', hs', xs'⟩, d'⟩; rcases e with ⟨⟨s, hs, xs⟩, d₀⟩
          dsimp only at hsym harg ⊢; subst hsym
          exact κ.fun_equiv (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl s', rfl⟩ fun i ↦ harg i
        exact κ.trans he'e hek
      · exact absurd hex hex'
  have heq := groundRealize_eq_of_groundCongruenceClosure hMod hk
  rw [FlatApp.toTerm_def, Term.realize_func, constTerm_def, Term.realize_func] at heq
  change (if hex : ∃ e ∈ E_F, ∃ hsym : e.1.sym = a.sym,
      ∀ i : Fin (ar e.1.sym),
        (@Term.realize (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) (Option κ.Quotient)
            inst Empty Empty.elim
            (constTerm (a.args (Fin.cast ((congrArg ar hsym).trans rfl) i)))) =
          some (κ.toQuotient (constTerm (e.1.args i)))
    then some (κ.toQuotient (Classical.choose hex).1.toTerm) else none) =
      some (κ.toQuotient (constTerm d)) at heq
  split_ifs at heq with hex
  rcases Classical.choose_spec hex with ⟨he', hsym, hargs⟩
  let e' := Classical.choose hex
  have hkd : κ e'.1.toTerm (constTerm d) :=
    Congruence.toQuotient_eq_iff.mp (Option.some.inj heq)
  have he'k : κ e'.1.toTerm (constTerm e'.2) :=
    Congruence.groundCongruenceClosure_of_mem
      ((mem_flatConstPairs_iff).mpr (Or.inr ⟨e', he', FlatEq.toPair_def e'⟩))
  refine ⟨e', he', hsym, fun i ↦ ?_, κ.trans (κ.symm he'k) hkd⟩
  have hi := hargs i; rw [constTerm_def, Term.realize_func] at hi
  exact Congruence.toQuotient_eq_iff.mp (Option.some.inj hi)

omit [WellFoundedLT C] in
private lemma canonicalFlatSystem_const_mem_active (E_C : Set (C × C)) (E_F : Set (FlatEq F ar C))
    {c d : C} (hne : d ≠ c)
    (hk : Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (flatConstPairs E_C E_F) (constTerm c) (constTerm d)) :
    (∃ q ∈ E_C, q.1 = c ∨ q.2 = c) ∨ (∃ e ∈ E_F, e.2 = c ∨ ∃ i, e.1.args i = c) := by
  by_contra hnone; push Not at hnone; rcases hnone with ⟨hEC, hEF⟩; classical
  let inst : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Structure Bool :=
    { funMap := fun {_} fn _ ↦ match fn with
        | ⟨Sum.inr x, _⟩ => decide (x = c)
        | ⟨Sum.inl _, _⟩ => false
      RelMap := fun _ _ ↦ False }
  let _ : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Structure Bool := inst
  have hMod : GroundModels (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      Bool (flatConstPairs E_C E_F) := by
    rw [groundModels_iff]; intro p hp
    rcases (mem_flatConstPairs_iff).mp hp with ⟨q, hq, rfl⟩ | ⟨e, he, rfl⟩
    · rw [constTerm_def, constTerm_def, Term.realize_func, Term.realize_func]
      change decide (q.1 = c) = decide (q.2 = c)
      rw [decide_eq_false (hEC q hq).1, decide_eq_false (hEC q hq).2]
    · rw [FlatEq.toPair_fst, FlatEq.toPair_snd, FlatApp.toTerm_def, Term.realize_func,
        constTerm_def, Term.realize_func]
      change false = decide (e.2 = c); exact (decide_eq_false (hEF e he).1).symm
  have heq := groundRealize_eq_of_groundCongruenceClosure hMod hk
  rw [constTerm_def, constTerm_def, Term.realize_func, Term.realize_func] at heq
  change decide (c = c) = decide (d = c) at heq
  rw [decide_eq_true rfl, decide_eq_false hne] at heq; exact absurd heq (by decide)

/-- **Finiteness of `canonicalFlatSystem`**: when `E_C` and `E_F` are finite, the canonical
reduced rewrite system `canonicalFlatSystem` is finite. -/
theorem canonicalFlatSystem_finite {E_C : Set (C × C)} {E_F : Set (FlatEq F ar C)}
    (hEC : E_C.Finite) (hEF : E_F.Finite) :
    (canonicalFlatSystem
      (Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs E_C E_F))).Finite := by
  let κ := Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    (flatConstPairs E_C E_F)
  let constActive : Set C :=
    (Prod.fst '' E_C ∪ Prod.snd '' E_C) ∪ (Prod.snd '' E_F ∪ ⋃ e ∈ E_F, Set.range e.1.args)
  have hActiveFin : constActive.Finite :=
    ((hEC.image _).union (hEC.image _)).union
      ((hEF.image _).union (hEF.biUnion fun e _ ↦ Set.finite_range _))
  refine ((hActiveFin.image
      (fun c ↦ FlatOrConstRule.const (F := F) (ar := ar) c (constRep κ c))).union
    (hEF.image (fun e : FlatEq F ar C ↦
      FlatOrConstRule.flat ⟨e.1.sym, e.1.hpos, fun i ↦ constRep κ (e.1.args i)⟩
        (constRep κ e.2)))).subset fun r hr ↦ ?_
  rcases (mem_canonicalFlatSystem_iff).mp hr with
    ⟨c, d, rfl, rfl, hne⟩ | ⟨a, d, rfl, ha, hd, hk⟩
  · refine Or.inl ⟨c, ?_, rfl⟩
    rcases canonicalFlatSystem_const_mem_active E_C E_F hne (constRep_mem κ c) with
      ⟨q, hq, rfl | rfl⟩ | ⟨e, he, rfl | ⟨i, rfl⟩⟩
    · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
    · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
    · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inr (Set.mem_biUnion he ⟨i, rfl⟩))
  · rcases canonicalFlatSystem_flat_mem_image E_C E_F hk with ⟨e, he, hsym, hargs, hd'⟩
    refine Or.inr ⟨e, he, congrArg₂ FlatOrConstRule.flat ?_ ?_⟩
    · refine FlatApp.ext hsym fun i ↦ ?_
      exact (constRep_eq_iff.mpr (hargs i)).symm.trans (ha (Fin.cast (congrArg ar hsym) i))
    · exact (constRep_eq_iff.mpr hd').trans hd

end CanonicalFlatSystem

section CommutativeDisequations

/-- A binary function symbol `f : L.Functions 2` is commutative in structure `M`. -/
def SatisfiesCommAt {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (f : L.Functions 2) : Prop :=
  ∀ x y : M, Structure.funMap f ![x, y] = Structure.funMap f ![y, x]

/-- Definitional expansion of `SatisfiesCommAt`. -/
theorem satisfiesCommAt_def {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (f : L.Functions 2) :
    SatisfiesCommAt M f = (∀ x y : M, Structure.funMap f ![x, y] = Structure.funMap f ![y, x]) := by
  rfl

/-- Characterization of `SatisfiesCommAt`. -/
@[simp, grind =] theorem satisfiesCommAt_iff {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (f : L.Functions 2) :
    SatisfiesCommAt M f ↔ ∀ x y : M, Structure.funMap f ![x, y] = Structure.funMap f ![y, x] := by
  rfl

/-- Commutativity projection for `SatisfiesCommAt`. -/
theorem SatisfiesCommAt.comm {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {f : L.Functions 2} (hf : SatisfiesCommAt M f) (x y : M) :
    Structure.funMap f ![x, y] = Structure.funMap f ![y, x] :=
  hf x y

/-- Disequation elimination for a commutative binary symbol in any model: `f(a, b) ≠ f(c, d)`
implies `(a ≠ c ∨ b ≠ d) ∧ (b ≠ c ∨ a ≠ d)`. -/
theorem comm_funMap_ne {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {f : L.Functions 2} (hf : SatisfiesCommAt M f) {a b c d : M} :
    Structure.funMap f ![a, b] ≠ Structure.funMap f ![c, d] →
      (a ≠ c ∨ b ≠ d) ∧ (b ≠ c ∨ a ≠ d) := by
  intro hne; refine ⟨?_, ?_⟩
  · by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hne rfl
  · by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hne (hf.comm a b)

/-- **Commutative Disequation Inference**: if semantic congruence closure equates `f(x, y)` and
`f(y, x)` for ground terms, then `¬ f(a, b) ≡ f(c, d)` implies
`(¬ a ≡ c ∨ ¬ b ≡ d) ∧ (¬ b ≡ c ∨ ¬ a ≡ d)`. -/
theorem semanticCongruenceClosure_comm_not_mem {L : Language.{u, v}} (IE : Set L.FinEquation)
    (S : Set (L.Term Empty × L.Term Empty)) (f : L.Functions 2)
    (hcomm : ∀ s t : L.Term Empty,
      Congruence.semanticCongruenceClosure L IE S (Term.func f ![s, t]) (Term.func f ![t, s]))
    {a b c d : L.Term Empty}
    (hne : ¬ Congruence.semanticCongruenceClosure L IE S
      (Term.func f ![a, b]) (Term.func f ![c, d])) :
    (¬ Congruence.semanticCongruenceClosure L IE S a c ∨
        ¬ Congruence.semanticCongruenceClosure L IE S b d) ∧
      (¬ Congruence.semanticCongruenceClosure L IE S b c ∨
        ¬ Congruence.semanticCongruenceClosure L IE S a d) := by
  let κ := Congruence.semanticCongruenceClosure L IE S
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    refine hne (κ.fun_equiv f fun i ↦ ?_); fin_cases i <;> [exact h.1; exact h.2]
  · by_contra h; push Not at h
    refine hne (κ.trans (hcomm a b) (κ.fun_equiv f fun i ↦ ?_))
    fin_cases i <;> [exact h.1; exact h.2]

end CommutativeDisequations

section Witnesses

/-- Concrete finite constant equations over `Fin 4` (`3 = 1`). -/
def witnessCanonicalFlatEC : Set (Fin 4 × Fin 4) := {(3, 1)}

/-- Definitional expansion of `witnessCanonicalFlatEC`. -/
theorem witnessCanonicalFlatEC_def : witnessCanonicalFlatEC = {(3, 1)} := by rfl

/-- Concrete finite flat equations over `Fin 4` with unary `Unit` (`h(3) = 2`, `h(1) = 0`). -/
def witnessCanonicalFlatEF : Set (FlatEq Unit (fun _ ↦ 1) (Fin 4)) :=
  {(⟨(), Nat.zero_lt_one, fun _ ↦ 3⟩, 2), (⟨(), Nat.zero_lt_one, fun _ ↦ 1⟩, 0)}

/-- Definitional expansion of `witnessCanonicalFlatEF`. -/
theorem witnessCanonicalFlatEF_def :
    witnessCanonicalFlatEF =
      {(⟨(), Nat.zero_lt_one, fun _ ↦ 3⟩, 2), (⟨(), Nat.zero_lt_one, fun _ ↦ 1⟩, 0)} := by rfl

/-- **Non-Vacuity Witness for Canonical Flat Systems**: `witnessCanonicalFlatEC` and
`witnessCanonicalFlatEF` induce a finite, oriented, reduced, confluent, terminating, and unique
canonical rewrite system collapsing `h(3)` to `0` and equating `2` with `0`. -/
theorem exists_canonicalFlatSystem_finite_unique :
    ∃ (E_C : Set (Fin 4 × Fin 4)) (E_F : Set (FlatEq Unit (fun _ ↦ 1) (Fin 4)))
      (R : Set (FlatOrConstRule Unit (fun _ ↦ 1) (Fin 4))),
      E_C.Finite ∧ E_F.Finite ∧ R.Finite ∧ IsFlatSystemOrientedBy (· < ·) R ∧
        IsReducedTermSystem (FlatOrConstRule.toPairs R) ∧
        Relation.IsTerminating (TermRewriteStep (FlatOrConstRule.toPairs R)) ∧
        Relation.IsConfluent (TermRewriteStep (FlatOrConstRule.toPairs R)) ∧
        (∀ R' : Set (FlatOrConstRule Unit (fun _ ↦ 1) (Fin 4)),
          IsFlatSystemOrientedBy (· < ·) R' → IsReducedTermSystem (FlatOrConstRule.toPairs R') →
          Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (FlatOrConstRule.toPairs R') =
          Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs E_C E_F) → R' = R) ∧
        canonicalForm (Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs E_C E_F)) (constTerm (2 : Fin 4)) =
        canonicalForm (Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs E_C E_F)) (constTerm (0 : Fin 4)) := by
  let κ := Congruence.groundCongruenceClosure
    (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
    (flatConstPairs witnessCanonicalFlatEC witnessCanonicalFlatEF)
  have hEC : witnessCanonicalFlatEC.Finite := by
    rw [witnessCanonicalFlatEC_def]; exact Set.finite_singleton _
  have hEF : witnessCanonicalFlatEF.Finite := by
    rw [witnessCanonicalFlatEF_def]; exact (Set.finite_singleton _).insert _
  refine ⟨witnessCanonicalFlatEC, witnessCanonicalFlatEF, canonicalFlatSystem κ,
    hEC, hEF, canonicalFlatSystem_finite hEC hEF, canonicalFlatSystem_isOrientedBy κ,
    canonicalFlatSystem_isReduced κ, canonicalFlatSystem_isTerminating κ,
    canonicalFlatSystem_isConfluent κ,
    fun R' horient hred hcong ↦
      eq_canonicalFlatSystem_of_isReduced_of_isOriented horient hred hcong, ?_⟩
  rw [← groundCongruenceClosure_iff_canonicalForm_eq]
  have h31 : κ (constTerm 3) (constTerm 1) :=
    Congruence.groundCongruenceClosure_of_mem
      ((mem_flatConstPairs_iff).mpr (Or.inl ⟨(3, 1), rfl, rfl⟩))
  have hh32 : κ (⟨(), Nat.zero_lt_one, fun _ ↦ (3 : Fin 4)⟩ :
      FlatApp Unit (fun _ ↦ 1) (Fin 4)).toTerm (constTerm 2) :=
    Congruence.groundCongruenceClosure_of_mem
      ((mem_flatConstPairs_iff).mpr (Or.inr ⟨_, Or.inl rfl, FlatEq.toPair_def _⟩))
  have hh10 : κ (⟨(), Nat.zero_lt_one, fun _ ↦ (1 : Fin 4)⟩ :
      FlatApp Unit (fun _ ↦ 1) (Fin 4)).toTerm (constTerm 0) :=
    Congruence.groundCongruenceClosure_of_mem
      ((mem_flatConstPairs_iff).mpr (Or.inr ⟨_, Or.inr rfl, FlatEq.toPair_def _⟩))
  have hh31 : κ (⟨(), Nat.zero_lt_one, fun _ ↦ (3 : Fin 4)⟩ :
      FlatApp Unit (fun _ ↦ 1) (Fin 4)).toTerm
      (⟨(), Nat.zero_lt_one, fun _ ↦ (1 : Fin 4)⟩ : FlatApp Unit (fun _ ↦ 1) (Fin 4)).toTerm := by
    rw [FlatApp.toTerm_def, FlatApp.toTerm_def]
    exact κ.fun_equiv (L := ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
      ⟨Sum.inl (), rfl⟩ fun _ ↦ h31
  exact κ.trans (κ.symm hh32) (κ.trans hh31 hh10)

/-- **Ordering Separation Witness**: reversing the total well-founded ordering on `Fin 2` yields two
distinct canonical systems `const 1 0` vs. `const 0 1` for the same constant equation `{(0, 1)}`. -/
theorem exists_canonicalFlatSystem_order_separation :
    let E_C : Set (OrderDual (Fin 2) × OrderDual (Fin 2)) := {(0, 1)}
    let E_C' : Set (Fin 2 × Fin 2) := {(0, 1)}
    (FlatOrConstRule.const (F := Unit) (ar := fun _ ↦ 1) (1 : Fin 2) 0 ∈
        canonicalFlatSystem (Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 2) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs E_C' (∅ : Set (FlatEq Unit (fun _ ↦ 1) (Fin 2)))))) ∧
      (FlatOrConstRule.const (F := Unit) (ar := fun _ ↦ 1) (0 : OrderDual (Fin 2)) 1 ∈
        canonicalFlatSystem (Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ OrderDual (Fin 2)) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs E_C (∅ : Set (FlatEq Unit (fun _ ↦ 1) (OrderDual (Fin 2))))))) := by
  refine ⟨?_, ?_⟩
  · refine (mem_canonicalFlatSystem_iff).mpr (Or.inl ⟨1, 0, rfl, ?_, by decide⟩)
    symm; exact le_antisymm (constRep_le (Congruence.groundCongruenceClosure_symm
      (Congruence.groundCongruenceClosure_of_mem
        ((mem_flatConstPairs_iff).mpr (Or.inl ⟨(0, 1), rfl, rfl⟩))))) (Fin.zero_le _)
  · refine (mem_canonicalFlatSystem_iff).mpr
      (Or.inl ⟨(0 : OrderDual (Fin 2)), 1, rfl, ?_, by decide⟩)
    symm; apply le_antisymm
    · exact constRep_le (Congruence.groundCongruenceClosure_of_mem
        ((mem_flatConstPairs_iff).mpr (Or.inl ⟨(0, 1), rfl, rfl⟩)))
    · exact OrderDual.toDual_le_toDual.mpr (Fin.le_last _)

/-- Commutative binary structure on `Fin 3` interpreting the binary symbol as `max`. -/
@[instance_reducible]
def commWitnessStruct : (ofArity Unit (fun _ ↦ 2)).Structure (Fin 3) where
  funMap {_} fn args := max (args (Fin.cast fn.2 (0 : Fin 2))) (args (Fin.cast fn.2 (1 : Fin 2)))
  RelMap {_} r := Empty.elim r

/-- Evaluation of `commWitnessStruct` on the binary symbol. -/
@[simp] theorem commWitnessStruct_funMap (x y : Fin 3) :
    @Structure.funMap (ofArity Unit (fun _ ↦ 2)) (Fin 3) commWitnessStruct 2 ⟨(), rfl⟩ ![x, y] =
      max x y := by
  rw [commWitnessStruct]; rfl

/-- Non-commutative binary structure on `Fin 3` interpreting the binary symbol as left
projection. -/
@[instance_reducible]
def commWitnessNonCommStruct : (ofArity Unit (fun _ ↦ 2)).Structure (Fin 3) where
  funMap {_} fn args := args (Fin.cast fn.2 (0 : Fin 2))
  RelMap {_} r := Empty.elim r

/-- Evaluation of `commWitnessNonCommStruct` on the binary symbol. -/
@[simp] theorem commWitnessNonCommStruct_funMap (x y : Fin 3) :
    @Structure.funMap (ofArity Unit (fun _ ↦ 2)) (Fin 3) commWitnessNonCommStruct 2
      ⟨(), rfl⟩ ![x, y] = x := by
  rw [commWitnessNonCommStruct]; rfl

/-- Non-vacuity witness for `SatisfiesCommAt` and `comm_funMap_ne` on `Fin 3`. -/
theorem exists_satisfiesCommAt_witness :
    let L := ofArity Unit (fun _ ↦ 2)
    let f : L.Functions 2 := ⟨(), rfl⟩
    @SatisfiesCommAt L (Fin 3) commWitnessStruct f ∧
      (@Structure.funMap L (Fin 3) commWitnessStruct 2 f ![(0 : Fin 3), 2] ≠
        @Structure.funMap L (Fin 3) commWitnessStruct 2 f ![1, 2] →
        ((0 : Fin 3) ≠ 1 ∨ (2 : Fin 3) ≠ 2) ∧ ((2 : Fin 3) ≠ 1 ∨ (0 : Fin 3) ≠ 2)) := by
  intro L f
  let _ : L.Structure (Fin 3) := commWitnessStruct
  have hcomm : SatisfiesCommAt (Fin 3) f := by
    rw [satisfiesCommAt_iff]
    intro x y
    change @Structure.funMap L (Fin 3) commWitnessStruct 2 ⟨(), rfl⟩ ![x, y] =
      @Structure.funMap L (Fin 3) commWitnessStruct 2 ⟨(), rfl⟩ ![y, x]
    rw [commWitnessStruct_funMap, commWitnessStruct_funMap, max_comm]
  exact ⟨hcomm, comm_funMap_ne hcomm⟩

/-- Separation between commutative and non-commutative binary structures on `Fin 3`. -/
theorem exists_comm_vs_noncomm_separation :
    let L := ofArity Unit (fun _ ↦ 2)
    let f : L.Functions 2 := ⟨(), rfl⟩
    @SatisfiesCommAt L (Fin 3) commWitnessStruct f ∧
      ¬ @SatisfiesCommAt L (Fin 3) commWitnessNonCommStruct f := by
  intro L f
  refine ⟨exists_satisfiesCommAt_witness.1, fun h ↦ ?_⟩
  have h01 := (@SatisfiesCommAt.comm L (Fin 3) commWitnessNonCommStruct f h) 0 1
  change @Structure.funMap L (Fin 3) commWitnessNonCommStruct 2 ⟨(), rfl⟩ ![0, 1] =
    @Structure.funMap L (Fin 3) commWitnessNonCommStruct 2 ⟨(), rfl⟩ ![1, 0] at h01
  rw [commWitnessNonCommStruct_funMap, commWitnessNonCommStruct_funMap] at h01
  exact absurd h01 (by decide)

end Witnesses

end FirstOrder.Language

end
