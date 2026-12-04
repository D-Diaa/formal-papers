module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Substructures
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Iterated Henkin–Skolem Functional Expansions and Skolem Hulls

This module develops the classical `ω`-stage Henkin–Skolem functional expansion `(L^Sk, T^Sk)`,
conservative Skolemization, built-in Skolem functions, automatic elementarity of substructures,
and Skolem hulls with cardinality bounds `≤ max (max #A L.card) ℵ₀`, under standard Lean axioms.

## References

- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §3.3.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, §3.1.
- D. Marker, *Model Theory: An Introduction*, Springer, 2002, §3.1.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012, §5.1.
-/

public section

universe u v w u₁ u₂

namespace ModelTheory.SubstructureSkolemQuotient

open FirstOrder FirstOrder.Language
open scoped Cardinal

/-! ### Part 1: Iterated Henkin–Skolem Functional Expansion -/

/-- The `n`-th stage of the iterated Henkin–Skolem functional expansion of `L`.
Stage `0` lifts `L.Functions` into `Type (max u v)` so that every successor stage
`L_n ⊕ L_n.skolem₁` stays at the fixed universe level `Language.{max u v, v}`. -/
@[expose] def skolemStepLang (L : Language.{u, v}) : ℕ → Language.{max u v, v}
  | 0 => ⟨fun k ↦ ULift.{v} (L.Functions k), L.Relations⟩
  | n + 1 => (skolemStepLang L n).sum (skolemStepLang L n).skolem₁

/-- Canonical one-step language inclusion from stage `n` to stage `n + 1`. -/
@[expose] def skolemStepSuccLHom (L : Language.{u, v}) (n : ℕ) :
    skolemStepLang L n →ᴸ skolemStepLang L (n + 1) :=
  LHom.sumInl

/-- The full `ω`-stage Skolem expansion language `L^Sk`, adjoining one `k`-ary Skolem function
symbol for every `(k + 1)`-ary bounded formula at every finite stage `n : ℕ`. -/
@[expose] def skolemExpansionLanguage (L : Language.{u, v}) : Language.{max u v, v} where
  Functions k :=
    ULift.{v} (L.Functions k) ⊕
      (Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1))
  Relations k := L.Relations k

/-- The canonical embedding of the base language `L` into `skolemExpansionLanguage L`. -/
@[expose] def skolemBaseLHom (L : Language.{u, v}) : L →ᴸ skolemExpansionLanguage L where
  onFunction {_} f := Sum.inl (ULift.up f)
  onRelation {_} r := r

/-- The canonical embedding of the `n`-th stage `skolemStepLang L n` into
`skolemExpansionLanguage L`. -/
@[expose] def skolemStepToExpansionLHom (L : Language.{u, v}) :
    ∀ n : ℕ, skolemStepLang L n →ᴸ skolemExpansionLanguage L
  | 0 =>
    { onFunction := fun {_} f ↦ Sum.inl f
      onRelation := fun {_} r ↦ r }
  | n + 1 =>
    { onFunction := fun {_} f ↦
        match f with
        | Sum.inl g => (skolemStepToExpansionLHom L n).onFunction g
        | Sum.inr φ => Sum.inr ⟨n, φ⟩
      onRelation := fun {_} r ↦
        match r with
        | Sum.inl r₀ => (skolemStepToExpansionLHom L n).onRelation r₀
        | Sum.inr e => Empty.elim e }

/-- The base embedding `skolemBaseLHom L` is injective on function and relation symbols. -/
theorem skolemBaseLHom_injective (L : Language.{u, v}) : (skolemBaseLHom L).Injective where
  onFunction := by
    intro _ f₁ f₂ h
    exact ULift.up.inj (Sum.inl.inj h)
  onRelation := by
    intro _ r₁ r₂ h
    exact h

/-- Stage embeddings commute with the successor inclusion `skolemStepSuccLHom`. -/
@[simp]
theorem skolemStepToExpansionLHom_comp_succ (L : Language.{u, v}) (n : ℕ) :
    (skolemStepToExpansionLHom L (n + 1)).comp (skolemStepSuccLHom L n) =
      skolemStepToExpansionLHom L n := by
  ext <;> rfl

/-- Iterated inclusion from stage `m` to stage `n` whenever `m ≤ n`. -/
private def skolemStepLiftLHom (L : Language.{u, v}) :
    ∀ {m n : ℕ}, m ≤ n → (skolemStepLang L m →ᴸ skolemStepLang L n)
  | _, 0, h => by
    cases Nat.eq_zero_of_le_zero h
    exact LHom.id _
  | m, n + 1, h =>
    if hlt : m ≤ n then
      (skolemStepSuccLHom L n).comp (skolemStepLiftLHom L hlt)
    else by
      have hEq : m = n + 1 := by omega
      cases hEq
      exact LHom.id _

private theorem skolemStepToExpansionLHom_comp_lift (L : Language.{u, v}) :
    ∀ {m n : ℕ} (h : m ≤ n),
      (skolemStepToExpansionLHom L n).comp (skolemStepLiftLHom L h) =
        skolemStepToExpansionLHom L m
  | _, 0, h => by
    cases Nat.eq_zero_of_le_zero h
    ext <;> rfl
  | m, n + 1, h => by
    unfold skolemStepLiftLHom
    split_ifs with hlt
    · rw [← LHom.comp_assoc, skolemStepToExpansionLHom_comp_succ]
      exact skolemStepToExpansionLHom_comp_lift L hlt
    · have hEq : m = n + 1 := by omega
      cases hEq
      ext <;> rfl

private theorem skolemStepToExpansionLHom_onFunction_stage (L : Language.{u, v}) :
    ∀ (n k : ℕ) (f : (skolemStepLang L n).Functions k),
      (∃ g, (skolemStepToExpansionLHom L n).onFunction f = Sum.inl g) ∨
        ∃ m < n, ∃ ψ, (skolemStepToExpansionLHom L n).onFunction f = Sum.inr ⟨m, ψ⟩
  | 0, _, f => Or.inl ⟨f, rfl⟩
  | n + 1, k, Sum.inl f => by
    rcases skolemStepToExpansionLHom_onFunction_stage L n k f with ⟨g, hg⟩ | ⟨m, hm, ψ, hψ⟩
    · exact Or.inl ⟨g, hg⟩
    · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, ψ, hψ⟩
  | n + 1, _, Sum.inr φ => Or.inr ⟨n, Nat.lt_succ_self n, φ, rfl⟩

/-- Every stage embedding `skolemStepToExpansionLHom L n` is injective. -/
theorem skolemStepToExpansionLHom_injective (L : Language.{u, v}) :
    ∀ n : ℕ, (skolemStepToExpansionLHom L n).Injective
  | 0 =>
    { onFunction := by intro _ _ _ h; exact Sum.inl.inj h
      onRelation := by intro _ _ _ h; exact h }
  | n + 1 =>
    { onFunction := by
        intro k f₁ f₂ h
        cases f₁ with
        | inl g₁ =>
          cases f₂ with
          | inl g₂ =>
            exact congrArg Sum.inl ((skolemStepToExpansionLHom_injective L n).onFunction h)
          | inr φ₂ =>
            rcases skolemStepToExpansionLHom_onFunction_stage L n k g₁ with
              ⟨_, hg⟩ | ⟨m, hm, _, hmEq⟩
            · simp only [skolemStepToExpansionLHom, hg] at h
              cases h
            · simp only [skolemStepToExpansionLHom, hmEq] at h
              have hmn : m = n := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
              exact absurd hmn hm.ne
        | inr φ₁ =>
          cases f₂ with
          | inl g₂ =>
            rcases skolemStepToExpansionLHom_onFunction_stage L n k g₂ with
              ⟨_, hg⟩ | ⟨m, hm, _, hmEq⟩
            · simp only [skolemStepToExpansionLHom, hg] at h
              cases h
            · simp only [skolemStepToExpansionLHom, hmEq] at h
              have hnm : n = m := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
              exact absurd hnm.symm hm.ne
          | inr φ₂ =>
            exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
      onRelation := by
        intro k r₁ r₂ h
        cases r₁ with
        | inl r₁ =>
          cases r₂ with
          | inl r₂ =>
            exact congrArg Sum.inl ((skolemStepToExpansionLHom_injective L n).onRelation h)
          | inr e => exact Empty.elim e
        | inr e => exact Empty.elim e }

private theorem lhom_comp_onTerm_apply {L₁ L₂ L₃ : Language} (φ : L₂ →ᴸ L₃) (ψ : L₁ →ᴸ L₂)
    {α : Type*} (t : L₁.Term α) :
    (φ.comp ψ).onTerm t = φ.onTerm (ψ.onTerm t) :=
  congrFun (LHom.comp_onTerm φ ψ) t

private theorem lhom_comp_onBoundedFormula_apply {L₁ L₂ L₃ : Language} (φ : L₂ →ᴸ L₃)
    (ψ : L₁ →ᴸ L₂) {α : Type*} {k : ℕ} (f : L₁.BoundedFormula α k) :
    (φ.comp ψ).onBoundedFormula f = φ.onBoundedFormula (ψ.onBoundedFormula f) := by
  induction f with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, lhom_comp_onTerm_apply]
    rfl
  | rel r ts =>
    simp only [LHom.onBoundedFormula, LHom.comp_onRelation]
    congr 1
    funext i
    exact lhom_comp_onTerm_apply φ ψ (ts i)
  | imp f₁ f₂ ih₁ ih₂ => simp only [LHom.onBoundedFormula, ih₁, ih₂]
  | all f ih => simp only [LHom.onBoundedFormula, ih]

private theorem exists_stage_of_function (L : Language.{u, v}) {k : ℕ}
    (f : (skolemExpansionLanguage L).Functions k) :
    ∃ (n : ℕ) (f₀ : (skolemStepLang L n).Functions k),
      (skolemStepToExpansionLHom L n).onFunction f₀ = f := by
  cases f with
  | inl f₀ => exact ⟨0, f₀, rfl⟩
  | inr p => exact ⟨p.1 + 1, Sum.inr p.2, rfl⟩

private theorem exists_stage_of_relation (L : Language.{u, v}) {k : ℕ}
    (r : (skolemExpansionLanguage L).Relations k) :
    ∃ (n : ℕ) (r₀ : (skolemStepLang L n).Relations k),
      (skolemStepToExpansionLHom L n).onRelation r₀ = r :=
  ⟨0, r, rfl⟩

private theorem exists_stage_of_term (L : Language.{u, v}) {α : Type*} :
    ∀ (t : (skolemExpansionLanguage L).Term α),
      ∃ (n : ℕ) (t₀ : (skolemStepLang L n).Term α),
        (skolemStepToExpansionLHom L n).onTerm t₀ = t
  | Term.var a => ⟨0, Term.var a, rfl⟩
  | Term.func f ts => by
    obtain ⟨nf, f₀, hf⟩ := exists_stage_of_function L f
    have hts : ∀ i, ∃ (n : ℕ) (t₀ : (skolemStepLang L n).Term α),
        (skolemStepToExpansionLHom L n).onTerm t₀ = ts i :=
      fun i ↦ exists_stage_of_term L (ts i)
    choose ns t₀s hts_eq using hts
    let N : ℕ := max nf (Finset.univ.sup ns)
    have hnf : nf ≤ N := le_max_left _ _
    have hns : ∀ i, ns i ≤ N := fun i ↦
      (Finset.le_sup (f := ns) (Finset.mem_univ i)).trans (le_max_right _ _)
    refine ⟨N, Term.func ((skolemStepLiftLHom L hnf).onFunction f₀)
      (fun i ↦ (skolemStepLiftLHom L (hns i)).onTerm (t₀s i)), ?_⟩
    simp only [LHom.onTerm]
    congr 1
    · have hc := congrArg (fun φ ↦ φ.onFunction f₀) (skolemStepToExpansionLHom_comp_lift L hnf)
      simpa [LHom.comp_onFunction, hf] using hc
    · funext i
      rw [← lhom_comp_onTerm_apply, skolemStepToExpansionLHom_comp_lift L (hns i), hts_eq i]

/-- Every bounded formula in `skolemExpansionLanguage L` factors through a finite stage
`skolemStepLang L n`. -/
theorem exists_stage_of_boundedFormula (L : Language.{u, v}) {α : Type*} :
    ∀ {k : ℕ} (φ : (skolemExpansionLanguage L).BoundedFormula α k),
      ∃ (n : ℕ) (ψ : (skolemStepLang L n).BoundedFormula α k),
        (skolemStepToExpansionLHom L n).onBoundedFormula ψ = φ
  | _, BoundedFormula.falsum => ⟨0, BoundedFormula.falsum, rfl⟩
  | _, BoundedFormula.equal t₁ t₂ => by
    obtain ⟨n₁, s₁, hs₁⟩ := exists_stage_of_term L t₁
    obtain ⟨n₂, s₂, hs₂⟩ := exists_stage_of_term L t₂
    let N := max n₁ n₂
    refine ⟨N, BoundedFormula.equal ((skolemStepLiftLHom L (le_max_left _ _)).onTerm s₁)
      ((skolemStepLiftLHom L (le_max_right _ _)).onTerm s₂), ?_⟩
    simp only [LHom.onBoundedFormula, ← lhom_comp_onTerm_apply,
      skolemStepToExpansionLHom_comp_lift, hs₁, hs₂]
    rfl
  | _, BoundedFormula.rel r ts => by
    obtain ⟨nr, r₀, hr⟩ := exists_stage_of_relation L r
    have hts : ∀ i, ∃ (n : ℕ) (t₀ : (skolemStepLang L n).Term _),
        (skolemStepToExpansionLHom L n).onTerm t₀ = ts i :=
      fun i ↦ exists_stage_of_term L (ts i)
    choose ns t₀s hts_eq using hts
    let N := max nr (Finset.univ.sup ns)
    have hnr : nr ≤ N := le_max_left _ _
    have hns : ∀ i, ns i ≤ N := fun i ↦
      (Finset.le_sup (f := ns) (Finset.mem_univ i)).trans (le_max_right _ _)
    refine ⟨N, BoundedFormula.rel ((skolemStepLiftLHom L hnr).onRelation r₀)
      (fun i ↦ (skolemStepLiftLHom L (hns i)).onTerm (t₀s i)), ?_⟩
    simp only [LHom.onBoundedFormula]
    congr 1
    · have hc := congrArg (fun φ ↦ φ.onRelation r₀) (skolemStepToExpansionLHom_comp_lift L hnr)
      simpa [LHom.comp_onRelation, hr] using hc
    · funext i
      change (skolemStepToExpansionLHom L N).onTerm ((skolemStepLiftLHom L (hns i)).onTerm (t₀s i))
        = ts i
      rw [← lhom_comp_onTerm_apply, skolemStepToExpansionLHom_comp_lift L (hns i), hts_eq i]
  | _, BoundedFormula.imp φ₁ φ₂ => by
    obtain ⟨n₁, ψ₁, h₁⟩ := exists_stage_of_boundedFormula L φ₁
    obtain ⟨n₂, ψ₂, h₂⟩ := exists_stage_of_boundedFormula L φ₂
    let N := max n₁ n₂
    refine ⟨N, BoundedFormula.imp
      ((skolemStepLiftLHom L (le_max_left _ _)).onBoundedFormula ψ₁)
      ((skolemStepLiftLHom L (le_max_right _ _)).onBoundedFormula ψ₂), ?_⟩
    simp only [LHom.onBoundedFormula, ← lhom_comp_onBoundedFormula_apply,
      skolemStepToExpansionLHom_comp_lift, h₁, h₂]
  | _, BoundedFormula.all φ => by
    obtain ⟨n, ψ, h⟩ := exists_stage_of_boundedFormula L φ
    exact ⟨n, ψ.all, by simp only [LHom.onBoundedFormula, h]⟩

/-- The Skolem axiom sentence for a stage-`n` formula `ψ : (skolemStepLang L n).BoundedFormula
Empty (k + 1)` asserting `∀ x, (∃ y, φ(x, y)) → ∀ y, y = f_{n,ψ}(x) → φ(x, y)`. -/
def skolemAxiom (L : Language.{u, v}) (n : ℕ) {k : ℕ}
    (ψ : (skolemStepLang L n).BoundedFormula Empty (k + 1)) :
    (skolemExpansionLanguage L).Sentence :=
  let φ := (skolemStepToExpansionLHom L n).onBoundedFormula ψ
  let f : (skolemExpansionLanguage L).Functions k := Sum.inr ⟨n, ψ⟩
  let t : (skolemExpansionLanguage L).Term (Empty ⊕ Fin (k + 1)) :=
    Term.func f (fun i ↦ Term.var (Sum.inr i.castSucc))
  (φ.ex.imp ((((Term.var (Sum.inr (Fin.last k))).bdEqual t).imp φ).all)).alls

/-- The set of all Skolem axioms in `skolemExpansionLanguage L`. -/
def skolemAxioms (L : Language.{u, v}) : (skolemExpansionLanguage L).Theory :=
  { σ | ∃ (n k : ℕ) (ψ : (skolemStepLang L n).BoundedFormula Empty (k + 1)),
    σ = skolemAxiom L n ψ }

/-- The Skolemized theory `T^Sk` extending `T` with all Skolem axioms. -/
def skolemTheory (L : Language.{u, v}) (T : L.Theory) :
    (skolemExpansionLanguage L).Theory :=
  (skolemBaseLHom L).onTheory T ∪ skolemAxioms L

/-- Definitional equality for `skolemTheory`. -/
theorem skolemTheory_def (L : Language.{u, v}) (T : L.Theory) :
    skolemTheory L T = (skolemBaseLHom L).onTheory T ∪ skolemAxioms L := by
  rfl

/-- Characterization of models of `skolemTheory L T`. -/
@[simp]
theorem model_skolemTheory_iff (L : Language.{u, v}) (T : L.Theory) {M : Type w}
    [(skolemExpansionLanguage L).Structure M] :
    M ⊨ skolemTheory L T ↔
      M ⊨ (skolemBaseLHom L).onTheory T ∧ M ⊨ skolemAxioms L :=
  Theory.model_union_iff

/-- Semantic characterization of a single Skolem axiom `skolemAxiom L n ψ`. -/
theorem realize_skolemAxiom_iff (L : Language.{u, v}) {M : Type w}
    [(skolemExpansionLanguage L).Structure M] (n : ℕ) {k : ℕ}
    (ψ : (skolemStepLang L n).BoundedFormula Empty (k + 1)) :
    M ⊨ skolemAxiom L n ψ ↔
      ∀ x : Fin k → M,
        (∃ y : M, ((skolemStepToExpansionLHom L n).onBoundedFormula ψ).Realize
          Empty.elim (Fin.snoc x y)) →
        ((skolemStepToExpansionLHom L n).onBoundedFormula ψ).Realize
          Empty.elim (Fin.snoc x
            (@Structure.funMap (skolemExpansionLanguage L) M _ k (Sum.inr ⟨n, ψ⟩) x)) := by
  unfold skolemAxiom
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hdef]
  constructor
  · intro h x hx
    exact h x hx _ rfl
  · intro h x hx y hy
    subst hy
    exact h x hx

/-- Recursive stage-`n` Skolem structure on a nonempty `L`-structure `M`. -/
@[instance_reducible]
private noncomputable def skolemStepStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] : ∀ n : ℕ, (skolemStepLang L n).Structure M
  | 0 =>
    { funMap := fun {_} f x ↦ @Structure.funMap L M _ _ f.down x
      RelMap := fun {_} r x ↦ @Structure.RelMap L M _ _ r x }
  | n + 1 =>
    let _ : (skolemStepLang L n).Structure M := skolemStepStructure L M n
    @sumStructure (skolemStepLang L n) (skolemStepLang L n).skolem₁ M _ inferInstance

/-- The full `L^Sk`-structure on any nonempty `L`-structure `M` obtained by choosing Skolem
witnesses via `Classical.epsilon` at every stage. -/
@[instance_reducible]
private noncomputable def skolemExpansionStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] : (skolemExpansionLanguage L).Structure M where
  funMap {_} f x :=
    match f with
    | Sum.inl g => @Structure.funMap L M _ _ g.down x
    | Sum.inr ⟨n, ψ⟩ =>
      let _ : (skolemStepLang L n).Structure M := skolemStepStructure L M n
      Classical.epsilon fun a : M ↦ ψ.Realize Empty.elim (Fin.snoc x a)
  RelMap {_} r x := @Structure.RelMap L M _ _ r x

private theorem skolemStepToExpansionLHom_isExpansionOn (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    ∀ n : ℕ,
      @LHom.IsExpansionOn _ _ (skolemStepToExpansionLHom L n) M
        (skolemStepStructure L M n) (skolemExpansionStructure L M)
  | 0 => by
    let _ : (skolemStepLang L 0).Structure M := skolemStepStructure L M 0
    let _ : (skolemExpansionLanguage L).Structure M := skolemExpansionStructure L M
    exact
      { map_onFunction := fun _ _ ↦ rfl
        map_onRelation := fun _ _ ↦ rfl }
  | n + 1 => by
    let _ : (skolemStepLang L n).Structure M := skolemStepStructure L M n
    let _ : (skolemStepLang L (n + 1)).Structure M := skolemStepStructure L M (n + 1)
    let _ : (skolemExpansionLanguage L).Structure M := skolemExpansionStructure L M
    have ih := skolemStepToExpansionLHom_isExpansionOn L M n
    exact
      { map_onFunction := fun f x ↦ by
          cases f with
          | inl g => exact ih.map_onFunction g x
          | inr ψ =>
            change Classical.epsilon (fun a : M ↦ ψ.Realize Empty.elim (Fin.snoc x a)) =
              Classical.epsilon (fun a : M ↦ ψ.Realize default (Fin.snoc x a))
            have hdef : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
            rw [hdef]
        map_onRelation := fun r x ↦ by
          cases r with
          | inl r₀ => exact ih.map_onRelation r₀ x
          | inr e => exact Empty.elim e }

/-- Every nonempty `L`-structure `M` expands to a `(skolemExpansionLanguage L)`-structure
satisfying all Skolem axioms `skolemAxioms L`. -/
theorem exists_skolemExpansionStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    ∃ (S : (skolemExpansionLanguage L).Structure M),
      @LHom.IsExpansionOn _ _ (skolemBaseLHom L) M _ S ∧
        @Theory.Model _ M S (skolemAxioms L) := by
  let _ : (skolemExpansionLanguage L).Structure M := skolemExpansionStructure L M
  refine ⟨skolemExpansionStructure L M, ?_, ?_⟩
  · exact
      { map_onFunction := fun _ _ ↦ rfl
        map_onRelation := fun _ _ ↦ rfl }
  · refine ⟨fun σ hσ ↦ ?_⟩
    rcases hσ with ⟨n, k, ψ, rfl⟩
    rw [realize_skolemAxiom_iff]
    intro x hx
    let _ : (skolemStepLang L n).Structure M := skolemStepStructure L M n
    have _ : (skolemStepToExpansionLHom L n).IsExpansionOn M :=
      skolemStepToExpansionLHom_isExpansionOn L M n
    simp only [LHom.realize_onBoundedFormula] at hx ⊢
    exact Classical.epsilon_spec (p := fun a : M ↦ ψ.Realize Empty.elim (Fin.snoc x a)) hx

/-- Conservatism for satisfiability: `skolemTheory L T` is satisfiable if and only if `T` is. -/
theorem skolemTheory_isSatisfiable_iff (L : Language.{u, v}) (T : L.Theory) :
    (skolemTheory L T).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · intro h
    exact Theory.isSatisfiable_of_isSatisfiable_onTheory (skolemBaseLHom L)
      (h.mono Set.subset_union_left)
  · intro h
    obtain ⟨M⟩ := h
    obtain ⟨S, hExp, hAx⟩ := exists_skolemExpansionStructure L M
    have hT : @Theory.Model _ M S ((skolemBaseLHom L).onTheory T) := by
      let _ : (skolemExpansionLanguage L).Structure M := S
      have _ : (skolemBaseLHom L).IsExpansionOn M := hExp
      exact (LHom.onTheory_model (skolemBaseLHom L) T).2 inferInstance
    have hAll : @Theory.Model _ M S (skolemTheory L T) := by
      let _ : (skolemExpansionLanguage L).Structure M := S
      exact (Theory.model_union_iff).2 ⟨hT, hAx⟩
    let _ : (skolemExpansionLanguage L).Structure M := S
    exact Theory.Model.isSatisfiable M

/-- Conservatism for semantic consequence: `T ⊨ᵇ φ` iff `skolemTheory L T ⊨ᵇ φ` (embedded). -/
theorem skolemTheory_models_iff (L : Language.{u, v}) (T : L.Theory) (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ skolemTheory L T ⊨ᵇ (skolemBaseLHom L).onSentence φ := by
  rw [Theory.models_iff_not_satisfiable, Theory.models_iff_not_satisfiable]
  have hEq : skolemTheory L (T ∪ {φ.not}) =
      skolemTheory L T ∪ {((skolemBaseLHom L).onSentence φ).not} := by
    unfold skolemTheory
    ext σ
    simp only [Set.mem_union, Set.mem_singleton_iff, LHom.onTheory, Set.mem_image]
    constructor
    · rintro (⟨τ, hτ | rfl, rfl⟩ | hAx)
      · exact Or.inl (Or.inl ⟨τ, hτ, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr hAx)
    · rintro ((⟨τ, hτ, rfl⟩ | hAx) | rfl)
      · exact Or.inl ⟨τ, Or.inl hτ, rfl⟩
      · exact Or.inr hAx
      · exact Or.inl ⟨φ.not, Or.inr rfl, rfl⟩
  rw [← hEq, skolemTheory_isSatisfiable_iff]

private theorem card_skolemStepLang_le (L : Language.{u, v}) :
    ∀ n : ℕ, (skolemStepLang L n).card ≤ max L.card ℵ₀
  | 0 => by
    have hcard : (skolemStepLang L 0).card = L.card := by
      rw [Language.card_eq_card_functions_add_card_relations,
        Language.card_eq_card_functions_add_card_relations]
      congr 1
      · refine congrArg Cardinal.sum (funext fun k ↦ ?_)
        change Cardinal.lift.{v} #(ULift.{v} (L.Functions k)) = Cardinal.lift.{v} #(L.Functions k)
        simp only [Cardinal.mk_uLift, Cardinal.lift_lift]
      · refine congrArg Cardinal.sum (funext fun k ↦ ?_)
        change Cardinal.lift.{max u v} #(L.Relations k) = Cardinal.lift.{u} #(L.Relations k)
        rw [Cardinal.lift_umax.{v, u}]
    rw [hcard]
    exact le_max_left _ _
  | n + 1 => by
    have ih := card_skolemStepLang_le L n
    rw [skolemStepLang, Language.card_sum]
    have hsk : (skolemStepLang L n).skolem₁.card ≤ max ℵ₀ (skolemStepLang L n).card := by
      rw [Language.card_eq_card_functions_add_card_relations]
      have hrel : (Cardinal.sum fun l ↦ Cardinal.lift.{max u v}
          #((skolemStepLang L n).skolem₁.Relations l)) = 0 := by
        simp [Language.skolem₁]
      rw [hrel, add_zero]
      have hfun : (Cardinal.sum fun l ↦ Cardinal.lift.{0}
          #((skolemStepLang L n).skolem₁.Functions l)) =
          #(Σ l, (skolemStepLang L n).BoundedFormula Empty (l + 1)) := by
        simp [Language.skolem₁, Cardinal.mk_sigma]
      rw [hfun, ← card_functions_sum_skolem₁]
      exact card_functions_sum_skolem₁_le
    have hM : ℵ₀ ≤ max L.card ℵ₀ := le_max_right _ _
    have hsk' : (skolemStepLang L n).skolem₁.card ≤ max L.card ℵ₀ :=
      hsk.trans (max_le hM ih)
    have hl1 : Cardinal.lift.{max u v} (skolemStepLang L n).card =
        (skolemStepLang L n).card := Cardinal.lift_id'.{max u v, max u v} _
    have hl2 : Cardinal.lift.{max u v} (skolemStepLang L n).skolem₁.card =
        (skolemStepLang L n).skolem₁.card := Cardinal.lift_id'.{max u v, max u v} _
    rw [hl1, hl2]
    calc (skolemStepLang L n).card + (skolemStepLang L n).skolem₁.card
        ≤ max L.card ℵ₀ + max L.card ℵ₀ := add_le_add ih hsk'
      _ = max L.card ℵ₀ := by rw [Cardinal.add_eq_max hM, max_self]

/-- The iterated Skolem expansion `skolemExpansionLanguage L` has cardinality at most
`max L.card ℵ₀`. -/
theorem card_skolemExpansionLanguage_le (L : Language.{u, v}) :
    (skolemExpansionLanguage L).card ≤ max L.card ℵ₀ := by
  have hM : ℵ₀ ≤ max L.card ℵ₀ := le_max_right _ _
  rw [Language.card_eq_card_functions_add_card_relations]
  have hrel : (Cardinal.sum fun k ↦
      Cardinal.lift.{max u v} #((skolemExpansionLanguage L).Relations k)) ≤ L.card := by
    rw [Language.card_eq_card_functions_add_card_relations]
    have heq : (Cardinal.sum fun k ↦
        Cardinal.lift.{max u v} #((skolemExpansionLanguage L).Relations k)) =
        (Cardinal.sum fun k ↦ Cardinal.lift.{u} #(L.Relations k)) := by
      refine congrArg Cardinal.sum (funext fun k ↦ ?_)
      change Cardinal.lift.{max u v} #(L.Relations k) = Cardinal.lift.{u} #(L.Relations k)
      rw [Cardinal.lift_umax.{v, u}]
    rw [heq]
    exact le_add_left le_rfl
  have hfun : (Cardinal.sum fun k ↦
      Cardinal.lift.{v} #((skolemExpansionLanguage L).Functions k)) ≤ max L.card ℵ₀ := by
    have hsplit : (Cardinal.sum fun k ↦
        Cardinal.lift.{v} #((skolemExpansionLanguage L).Functions k)) =
        (Cardinal.sum fun k ↦ Cardinal.lift.{v} #(L.Functions k)) +
        (Cardinal.sum fun k ↦ #(Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1))) := by
      rw [← Cardinal.sum_add_distrib']
      refine congrArg Cardinal.sum (funext fun k ↦ ?_)
      change Cardinal.lift.{v, max u v} #(ULift.{v} (L.Functions k) ⊕
          Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1)) =
        Cardinal.lift.{v, u} #(L.Functions k) +
          #(Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1))
      rw [Cardinal.lift_id'.{v, max u v}, Cardinal.mk_sum, Cardinal.mk_uLift,
        Cardinal.lift_id, Cardinal.lift_id]
    rw [hsplit]
    have h1 : (Cardinal.sum fun k ↦ Cardinal.lift.{v} #(L.Functions k)) ≤ max L.card ℵ₀ := by
      refine le_trans ?_ (le_max_left _ _)
      rw [Language.card_eq_card_functions_add_card_relations]
      exact le_add_right le_rfl
    have h2 : (Cardinal.sum fun k ↦
        #(Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1))) ≤ max L.card ℵ₀ := by
      have hswap : (Cardinal.sum fun k ↦
          #(Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1))) =
          Cardinal.sum fun n : ℕ ↦
            #(Σ k : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1)) := by
        rw [← Cardinal.mk_sigma, ← Cardinal.mk_sigma]
        exact Cardinal.mk_congr
          { toFun := fun ⟨k, n, φ⟩ ↦ ⟨n, k, φ⟩
            invFun := fun ⟨n, k, φ⟩ ↦ ⟨k, n, φ⟩
            left_inv := fun ⟨_, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      rw [hswap]
      have hterm : ∀ n : ℕ,
          #(Σ k : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1)) ≤ max L.card ℵ₀ := by
        intro n
        rw [← card_functions_sum_skolem₁]
        exact card_functions_sum_skolem₁_le.trans (max_le hM (card_skolemStepLang_le L n))
      calc (Cardinal.sum fun n : ℕ ↦
              #(Σ k : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1)))
          ≤ Cardinal.lift.{max u v} #ℕ *
              ⨆ n : ℕ, #(Σ k : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1)) :=
            Cardinal.sum_le_lift_mk_mul_iSup _
        _ ≤ ℵ₀ * max L.card ℵ₀ := by
            rw [Cardinal.mk_nat, Cardinal.lift_aleph0]
            gcongr
            exact ciSup_le' hterm
        _ = max L.card ℵ₀ := by
            rw [Cardinal.mul_eq_max le_rfl hM, max_eq_right hM]
    calc (Cardinal.sum fun k ↦ Cardinal.lift.{v} #(L.Functions k)) +
          (Cardinal.sum fun k ↦ #(Σ n : ℕ, (skolemStepLang L n).BoundedFormula Empty (k + 1)))
        ≤ max L.card ℵ₀ + max L.card ℵ₀ := add_le_add h1 h2
      _ = max L.card ℵ₀ := by rw [Cardinal.add_eq_max hM, max_self]
  calc (Cardinal.sum fun k ↦ Cardinal.lift.{v} #((skolemExpansionLanguage L).Functions k)) +
        (Cardinal.sum fun k ↦ Cardinal.lift.{max u v} #((skolemExpansionLanguage L).Relations k))
      ≤ max L.card ℵ₀ + max L.card ℵ₀ := add_le_add hfun (hrel.trans (le_max_left _ _))
    _ = max L.card ℵ₀ := by rw [Cardinal.add_eq_max hM, max_self]

/-! ### Part 2: Built-in Skolem Functions and Skolem Hulls -/

/-- A structure `M` has built-in Skolem functions in `L` when every `(k + 1)`-ary bounded
formula `φ` without parameters is witnessed by a `k`-ary `L`-term `t`. -/
def HasBuiltInSkolem (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
    ∃ t : L.Term (Fin k),
      ∀ x : Fin k → M,
        (∃ y : M, φ.Realize Empty.elim (Fin.snoc x y)) →
          φ.Realize Empty.elim (Fin.snoc x (t.realize x))

/-- Definitional equality for `HasBuiltInSkolem`. -/
theorem hasBuiltInSkolem_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    HasBuiltInSkolem L M =
      (∀ (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
        ∃ t : L.Term (Fin k),
          ∀ x : Fin k → M,
            (∃ y : M, φ.Realize Empty.elim (Fin.snoc x y)) →
              φ.Realize Empty.elim (Fin.snoc x (t.realize x))) := by
  rfl

/-- Unfolding equivalence for `HasBuiltInSkolem`. -/
@[simp, grind =]
theorem hasBuiltInSkolem_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    HasBuiltInSkolem L M ↔
      ∀ (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
        ∃ t : L.Term (Fin k),
          ∀ x : Fin k → M,
            (∃ y : M, φ.Realize Empty.elim (Fin.snoc x y)) →
              φ.Realize Empty.elim (Fin.snoc x (t.realize x)) := by
  rfl

/-- Any model of `skolemAxioms L` has built-in Skolem functions in `skolemExpansionLanguage L`. -/
theorem hasBuiltInSkolem_of_models_skolemAxioms (L : Language.{u, v}) {M : Type w}
    [(skolemExpansionLanguage L).Structure M] [M ⊨ skolemAxioms L] :
    HasBuiltInSkolem (skolemExpansionLanguage L) M := by
  intro k φ
  obtain ⟨n, ψ, rfl⟩ := exists_stage_of_boundedFormula L φ
  refine ⟨Term.func ((Sum.inr ⟨n, ψ⟩) : (skolemExpansionLanguage L).Functions k) Term.var,
    fun x hx ↦ ?_⟩
  have hmod : M ⊨ skolemAxiom L n ψ :=
    Theory.realize_sentence_of_mem (skolemAxioms L) ⟨n, k, ψ, rfl⟩
  rw [realize_skolemAxiom_iff] at hmod
  simpa [Term.realize] using hmod x hx

/-- Every substructure of a structure with built-in Skolem functions is elementary. -/
theorem hasBuiltInSkolem_substructure_isElementary {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hSk : HasBuiltInSkolem L M) (S : L.Substructure M) :
    S.IsElementary := by
  apply S.isElementary_of_exists
  intro n φ x a ha
  obtain ⟨t, ht⟩ := hSk n φ
  have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hdef] at ha ⊢
  refine ⟨⟨t.realize (Subtype.val ∘ x),
    t.realize_mem (Subtype.val ∘ x) (fun i ↦ (x i).2)⟩, ?_⟩
  exact ht (Subtype.val ∘ x) ⟨a, ha⟩

/-- The reduct of an elementary substructure along a language expansion is elementary. -/
theorem isElementary_substructureReduct {L : Language.{u, v}} {L' : Language.{u₁, u₂}}
    {M : Type w} [L.Structure M] [Language.Structure L' M] (φ : L →ᴸ L') [φ.IsExpansionOn M]
    {S : L'.Substructure M} (hS : S.IsElementary) :
    (φ.substructureReduct S).IsElementary := by
  apply (φ.substructureReduct S).isElementary_of_exists
  intro n ψ x a ha
  let S_el : L'.ElementarySubstructure M := ⟨S, hS⟩
  let x' : Fin n → S_el := fun i ↦ ⟨(x i).1, (x i).2⟩
  have ha' : (φ.onBoundedFormula ψ).Realize default (Fin.snoc (Subtype.val ∘ x') a) := by
    rwa [LHom.realize_onBoundedFormula]
  have hex : (φ.onBoundedFormula ψ).ex.Realize (default : Empty → M) (Subtype.val ∘ x') := by
    rw [BoundedFormula.realize_ex]
    exact ⟨a, ha'⟩
  have hexS : (φ.onBoundedFormula ψ).ex.Realize (default : Empty → S_el) x' := by
    have h := S_el.subtype.map_boundedFormula (φ.onBoundedFormula ψ).ex default x'
    have hdef : ((S_el.subtype : S_el → M) ∘ (default : Empty → S_el)) = default :=
      Subsingleton.elim _ _
    rw [hdef] at h
    exact h.mp hex
  rw [BoundedFormula.realize_ex] at hexS
  obtain ⟨b, hb⟩ := hexS
  have hb' : (φ.onBoundedFormula ψ).Realize default (Fin.snoc (Subtype.val ∘ x) (b : M)) := by
    have h := S_el.subtype.map_boundedFormula (φ.onBoundedFormula ψ) default (Fin.snoc x' b)
    have hdef : ((S_el.subtype : S_el → M) ∘ (default : Empty → S_el)) = default :=
      Subsingleton.elim _ _
    have hsnoc : ((S_el.subtype : S_el → M) ∘ Fin.snoc x' b) =
        Fin.snoc (Subtype.val ∘ x) (b : M) := by
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp [x']
    rw [hdef, hsnoc] at h
    exact h.mpr hb
  exact ⟨⟨b.1, b.2⟩, (LHom.realize_onBoundedFormula φ ψ).mp hb'⟩

/-- The Skolem hull of `A : Set M` in a `(skolemExpansionLanguage L)`-structure `M`:
the `L^Sk`-substructure generated by `A`. -/
def skolemHull (L : Language.{u, v}) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (A : Set M) :
    (skolemExpansionLanguage L).Substructure M :=
  Substructure.closure (skolemExpansionLanguage L) A

/-- Definitional equality for `skolemHull`. -/
theorem skolemHull_def (L : Language.{u, v}) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (A : Set M) :
    skolemHull L M A = Substructure.closure (skolemExpansionLanguage L) A := by
  rfl

/-- Membership in `skolemHull L M A` is witnessed by an `L^Sk`-term over `A`. -/
theorem mem_skolemHull_iff {L : Language.{u, v}} {M : Type w}
    [(skolemExpansionLanguage L).Structure M] {A : Set M} {x : M} :
    x ∈ skolemHull L M A ↔
      ∃ t : (skolemExpansionLanguage L).Term A, t.realize ((↑) : A → M) = x :=
  Substructure.mem_closure_iff_exists_term

/-- Every element of `A` lies in `skolemHull L M A`. -/
theorem subset_skolemHull {L : Language.{u, v}} {M : Type w}
    [(skolemExpansionLanguage L).Structure M] (A : Set M) :
    A ⊆ skolemHull L M A :=
  Substructure.subset_closure

/-- In a model of `skolemAxioms L`, `skolemHull L M A` is an elementary `L^Sk`-substructure. -/
theorem skolemHull_isElementary (L : Language.{u, v}) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] [M ⊨ skolemAxioms L] (A : Set M) :
    (skolemHull L M A).IsElementary :=
  hasBuiltInSkolem_substructure_isElementary
    (hasBuiltInSkolem_of_models_skolemAxioms L) (skolemHull L M A)

/-- In a model of `skolemAxioms L` expanding an `L`-structure `M`, the `L`-reduct of
`skolemHull L M A` is an elementary `L`-substructure of `M`. -/
theorem skolemHull_reduct_isElementary (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] [M ⊨ skolemAxioms L] (A : Set M) :
    ((skolemBaseLHom L).substructureReduct (skolemHull L M A)).IsElementary :=
  isElementary_substructureReduct (skolemBaseLHom L) (skolemHull_isElementary L M A)

/-- Cardinality bound on the Skolem hull: `#(skolemHull L M A) ≤ max (max #A L.card) ℵ₀`
up to universe lifts. -/
theorem card_skolemHull_le (L : Language.{u, v}) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (A : Set M) :
    Cardinal.lift.{max u v, w} #(skolemHull L M A) ≤
      max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ := by
  have h1 := Substructure.lift_card_closure_le (L := skolemExpansionLanguage L) (s := A)
  have hfn : #(Σ i, (skolemExpansionLanguage L).Functions i) ≤ max L.card ℵ₀ := by
    have hle : #(Σ i, (skolemExpansionLanguage L).Functions i) ≤
        (skolemExpansionLanguage L).card := by
      rw [Language.card_eq_card_functions_add_card_relations, Cardinal.mk_sigma]
      have hsum : (Cardinal.sum fun i ↦ #((skolemExpansionLanguage L).Functions i)) =
          Cardinal.sum fun i ↦ Cardinal.lift.{v} #((skolemExpansionLanguage L).Functions i) := by
        refine congrArg Cardinal.sum (funext fun i ↦ ?_)
        rw [Cardinal.lift_id']
      rw [hsum]
      exact le_add_right le_rfl
    exact hle.trans (card_skolemExpansionLanguage_le L)
  have hM : ℵ₀ ≤ max (max (Cardinal.lift.{max u v, w} #A)
      (Cardinal.lift.{w, max u v} L.card)) ℵ₀ := le_max_right _ _
  have hfn' : Cardinal.lift.{w, max u v} #(Σ i, (skolemExpansionLanguage L).Functions i) ≤
      max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ := by
    calc Cardinal.lift.{w, max u v} #(Σ i, (skolemExpansionLanguage L).Functions i)
        ≤ Cardinal.lift.{w, max u v} (max L.card ℵ₀) := Cardinal.lift_le.2 hfn
      _ = max (Cardinal.lift.{w, max u v} L.card) ℵ₀ := by
          rw [Cardinal.lift_max, Cardinal.lift_aleph0]
      _ ≤ max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ :=
          max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  have hA' : Cardinal.lift.{max u v, w} #A ≤
      max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine h1.trans (max_le hM ?_)
  calc Cardinal.lift.{max u v, w} #A +
        Cardinal.lift.{w, max u v} #(Σ i, (skolemExpansionLanguage L).Functions i)
      ≤ max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ +
        max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ :=
      add_le_add hA' hfn'
    _ = max (max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} L.card)) ℵ₀ := by
      rw [Cardinal.add_eq_max hM, max_self]

/-- Non-vacuity witness: expanding `ℕ` in `Language.empty` via `exists_skolemExpansionStructure`
yields a structure with built-in Skolem functions whose Skolem hull of `{0}` has an elementary
`Language.empty`-reduct of cardinality at most `ℵ₀`. -/
theorem exists_skolemExpansion_nat_witness :
    ∃ (S : (skolemExpansionLanguage Language.empty).Structure ℕ)
      (hExp : @LHom.IsExpansionOn _ _ (skolemBaseLHom Language.empty) ℕ
        Language.emptyStructure S),
      @HasBuiltInSkolem (skolemExpansionLanguage Language.empty) ℕ S ∧
      (let _ : Language.empty.Structure ℕ := Language.emptyStructure
       let _ : (skolemExpansionLanguage Language.empty).Structure ℕ := S
       have _ : (skolemBaseLHom Language.empty).IsExpansionOn ℕ := hExp
       ((skolemBaseLHom Language.empty).substructureReduct
         (skolemHull Language.empty ℕ ({0} : Set ℕ))).IsElementary) ∧
      #(@skolemHull Language.empty ℕ S ({0} : Set ℕ)) ≤ ℵ₀ := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  obtain ⟨S, hExp, hAx⟩ := exists_skolemExpansionStructure Language.empty ℕ
  let _ : (skolemExpansionLanguage Language.empty).Structure ℕ := S
  have _ : (skolemBaseLHom Language.empty).IsExpansionOn ℕ := hExp
  have _ : ℕ ⊨ skolemAxioms Language.empty := hAx
  refine ⟨S, hExp, hasBuiltInSkolem_of_models_skolemAxioms Language.empty,
    skolemHull_reduct_isElementary Language.empty ℕ ({0} : Set ℕ), ?_⟩
  have hcard := card_skolemHull_le Language.empty ℕ ({0} : Set ℕ)
  simp only [Cardinal.lift_id, Cardinal.mk_singleton, Language.card_empty] at hcard
  exact hcard.trans (max_le (max_le Cardinal.one_le_aleph0 zero_le) le_rfl)

end ModelTheory.SubstructureSkolemQuotient
