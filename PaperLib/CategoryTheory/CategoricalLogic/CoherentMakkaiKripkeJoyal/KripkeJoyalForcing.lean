module

public import Mathlib.CategoryTheory.Sites.Canonical
public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.SyntacticCoherentSite

import Mathlib.Tactic.FinCases
import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.SyntacticFiniteLimits

/-!
# Kripke–Joyal Sheaf Forcing and Completeness via the Generic Model

We develop textbook Kripke–Joyal sheaf semantics for first-order coherent logic over arbitrary
Grothendieck sites `(C, J)`, construct the universal generic sheaf model over the subcanonical
syntactic coherent site `(SyntacticCoherentCat T, syntacticCoherentTopology T)`, and prove full
soundness and completeness of Kripke–Joyal forcing for coherent provability.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SheafStructure`: an internal `L`-structure in the topos
  `Sheaf J (Type w)` over a site `(C, J)`, with natural function interpretations and subsheaf
  relation interpretations.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SheafStructure.Forces`: the Kripke–Joyal sheaf forcing
  relation `U ⊩ φ(a)` for coherent formulas.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SheafTheoryInterp`: a `SheafStructure` validating all
  axioms of a coherent theory `T` under Kripke–Joyal forcing.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.genericSheafStructure`: the universal generic
  `L`-structure in `Sheaf (syntacticCoherentTopology T) (Type (max u v))`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.genericSheafTheoryInterp`: the universal generic
  `T`-model in `Sheaf (syntacticCoherentTopology T) (Type (max u v))`.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SheafStructure.forces_mono`: monotonicity of
  Kripke–Joyal forcing along site morphisms.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SheafStructure.forces_local`: local character
  (sheafiness) of Kripke–Joyal forcing along `J`-covering sieves.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SheafTheoryInterp.sound`: soundness of coherent
  provability with respect to Kripke–Joyal forcing in arbitrary sheaf `T`-models.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.genericSheafStructure_forces_iff`: Kripke–Joyal forcing
  in the universal generic structure corresponds exactly to factoring through syntactic subobject
  inclusions.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.kripkeJoyal_sheafForcing_soundComplete`: soundness and
  completeness of coherent provability with respect to Kripke–Joyal sheaf forcing.

## References

* Saunders Mac Lane and Ieke Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to
  Topos Theory*, Springer, 1992, Chapter VI.6 and Chapter X.3.
* Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 2, Oxford
  University Press, 2002, Sections D1.2, D1.4, and D3.1.
* Michael Makkai and Gonzalo E. Reyes, *First Order Categorical Logic*, Lecture Notes in
  Mathematics 611, Springer, 1977.
-/

universe u v u' v' w

open CategoryTheory Opposite FirstOrder FirstOrder.Language

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

/-! ### Internal Sheaf Structures and Kripke–Joyal Forcing -/

section SheafSemantics

variable {C : Type u'} [Category.{v'} C] (J : GrothendieckTopology C)

/-- An internal `L`-structure in the Grothendieck topos `Sheaf J (Type w)`: a carrier sheaf,
natural interpretations of function symbols, and subsheaf interpretations of relation symbols. -/
structure SheafStructure (L : FirstOrder.Language.{u, v}) where
  /-- The underlying carrier sheaf. -/
  carrier : Sheaf J (Type w)
  /-- Natural interpretation of `n`-ary function symbols on sections. -/
  interpFunc : ∀ {n : ℕ}, L.Functions n → ∀ (U : C),
    (Fin n → carrier.obj.obj (op U)) → carrier.obj.obj (op U)
  /-- Naturality of function interpretations under restriction maps. -/
  interpFunc_natural : ∀ {n : ℕ} (f : L.Functions n) {U V : C} (α : V ⟶ U)
    (a : Fin n → carrier.obj.obj (op U)),
    carrier.obj.map α.op (interpFunc f U a) =
      interpFunc f V (fun i ↦ carrier.obj.map α.op (a i))
  /-- Interpretation of `n`-ary relation symbols as subsets of `n`-tuples of sections. -/
  interpRel : ∀ {n : ℕ}, L.Relations n → ∀ (U : C), Set (Fin n → carrier.obj.obj (op U))
  /-- Functoriality (monotonicity) of relation subsheaves under restriction. -/
  interpRel_mono : ∀ {n : ℕ} (r : L.Relations n) {U V : C} (α : V ⟶ U)
    {a : Fin n → carrier.obj.obj (op U)},
    a ∈ interpRel r U → (fun i ↦ carrier.obj.map α.op (a i)) ∈ interpRel r V
  /-- Local character (sheafiness) of relation subsheaves along `J`-covering sieves. -/
  interpRel_local : ∀ {n : ℕ} (r : L.Relations n) {U : C} {S : Sieve U},
    S ∈ J U → ∀ {a : Fin n → carrier.obj.obj (op U)},
    (∀ ⦃V : C⦄ (α : V ⟶ U), S.arrows α →
      (fun i ↦ carrier.obj.map α.op (a i)) ∈ interpRel r V) →
    a ∈ interpRel r U

namespace SheafStructure

variable {J} {L : FirstOrder.Language.{u, v}} (M : SheafStructure.{u, v, u', v', w} J L)

/-- Restriction of a section along a site morphism `α : V ⟶ U`. -/
@[expose] def restrict {U V : C} (α : V ⟶ U) (x : M.carrier.obj.obj (op U)) :
    M.carrier.obj.obj (op V) :=
  M.carrier.obj.map α.op x

/-- Componentwise restriction of an `n`-tuple of sections along `α : V ⟶ U`. -/
@[expose] def restrictTuple {U V : C} (α : V ⟶ U) {n : ℕ}
    (a : Fin n → M.carrier.obj.obj (op U)) : Fin n → M.carrier.obj.obj (op V) :=
  fun i ↦ M.restrict α (a i)

@[simp]
theorem restrict_id {U : C} (x : M.carrier.obj.obj (op U)) :
    M.restrict (𝟙 U) x = x := by
  change (M.carrier.obj.map (𝟙 (op U))) x = x
  rw [M.carrier.obj.map_id]
  rfl

@[simp]
theorem restrict_comp {U V W : C} (β : W ⟶ V) (α : V ⟶ U) (x : M.carrier.obj.obj (op U)) :
    M.restrict (β ≫ α) x = M.restrict β (M.restrict α x) := by
  change (M.carrier.obj.map (α.op ≫ β.op)) x = _
  rw [M.carrier.obj.map_comp]
  rfl

@[simp]
theorem restrictTuple_id {U : C} {n : ℕ} (a : Fin n → M.carrier.obj.obj (op U)) :
    M.restrictTuple (𝟙 U) a = a := by
  funext i; exact M.restrict_id (a i)

@[simp]
theorem restrictTuple_comp {U V W : C} (β : W ⟶ V) (α : V ⟶ U) {n : ℕ}
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.restrictTuple (β ≫ α) a = M.restrictTuple β (M.restrictTuple α a) := by
  funext i; exact M.restrict_comp β α (a i)

theorem restrictTuple_snoc {U V : C} (α : V ⟶ U) {n : ℕ}
    (a : Fin n → M.carrier.obj.obj (op U)) (b : M.carrier.obj.obj (op U)) :
    M.restrictTuple α (Fin.snoc a b) = Fin.snoc (M.restrictTuple α a) (M.restrict α b) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [restrictTuple]
  · intro j; simp [restrictTuple]

/-- Interpretation of first-order terms on sections over `U`. -/
def interpTerm (U : C) {n : ℕ} : L.Term (Fin n) →
    (Fin n → M.carrier.obj.obj (op U)) → M.carrier.obj.obj (op U)
  | .var i, a => a i
  | .func f ts, a => M.interpFunc f U (fun i ↦ interpTerm U (ts i) a)

@[simp]
theorem interpTerm_var (U : C) {n : ℕ} (i : Fin n) (a : Fin n → M.carrier.obj.obj (op U)) :
    M.interpTerm U (.var i) a = a i := by rfl

@[simp]
theorem interpTerm_func (U : C) {n l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (Fin n))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.interpTerm U (.func f ts) a = M.interpFunc f U (fun i ↦ M.interpTerm U (ts i) a) := by rfl

theorem interpTerm_restrict {U V : C} (α : V ⟶ U) {n : ℕ} (t : L.Term (Fin n))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.restrict α (M.interpTerm U t a) = M.interpTerm V t (M.restrictTuple α a) := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    simp only [interpTerm_func, restrict, M.interpFunc_natural]
    congr 1; funext i; exact ih i

theorem interpTerm_subst (U : C) {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (t : L.Term (Fin m))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.interpTerm U (t.subst σ) a = M.interpTerm U t (fun i ↦ M.interpTerm U (σ i) a) := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    simp only [Term.subst, interpTerm_func]
    congr 1; funext i; exact ih i

theorem interpTerm_relabel (U : C) {m n : ℕ} (ρ : Fin m → Fin n) (t : L.Term (Fin m))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.interpTerm U (t.relabel ρ) a = M.interpTerm U t (a ∘ ρ) := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    simp only [Term.relabel, interpTerm_func]
    congr 1; funext i; exact ih i

/-- The Kripke–Joyal sheaf forcing relation `U ⊩[M] φ(a)` for coherent formulas over `(C, J)`. -/
def Forces : ∀ {n : ℕ} (U : C), CoherentFormula L n →
    (Fin n → M.carrier.obj.obj (op U)) → Prop
  | _, _, .top, _ => True
  | _, U, .bot, _ => ⊥ ∈ J U
  | _, U, .eq t₁ t₂, a => M.interpTerm U t₁ a = M.interpTerm U t₂ a
  | _, U, .rel r ts, a => (fun i ↦ M.interpTerm U (ts i) a) ∈ M.interpRel r U
  | _, U, .and φ ψ, a => Forces U φ a ∧ Forces U ψ a
  | _, U, .or φ ψ, a =>
      ∃ S : Sieve U, S ∈ J U ∧
        ∀ ⦃V : C⦄ (α : V ⟶ U), S.arrows α →
          Forces V φ (M.restrictTuple α a) ∨ Forces V ψ (M.restrictTuple α a)
  | _, U, .ex φ, a =>
      ∃ S : Sieve U, S ∈ J U ∧
        ∀ ⦃V : C⦄ (α : V ⟶ U), S.arrows α →
          ∃ b : M.carrier.obj.obj (op V), Forces V φ (Fin.snoc (M.restrictTuple α a) b)

@[simp]
theorem forces_top (U : C) {n : ℕ} (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U .top a ↔ True := by rw [Forces]

@[simp]
theorem forces_bot (U : C) {n : ℕ} (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U .bot a ↔ ⊥ ∈ J U := by rw [Forces]

@[simp]
theorem forces_eq (U : C) {n : ℕ} (t₁ t₂ : L.Term (Fin n))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (.eq t₁ t₂) a ↔ M.interpTerm U t₁ a = M.interpTerm U t₂ a := by rw [Forces]

@[simp]
theorem forces_rel (U : C) {n l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (Fin n))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (.rel r ts) a ↔ (fun i ↦ M.interpTerm U (ts i) a) ∈ M.interpRel r U := by
  rw [Forces]

@[simp]
theorem forces_and (U : C) {n : ℕ} (φ ψ : CoherentFormula L n)
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (.and φ ψ) a ↔ M.Forces U φ a ∧ M.Forces U ψ a := by rw [Forces]

theorem forces_or (U : C) {n : ℕ} (φ ψ : CoherentFormula L n)
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (.or φ ψ) a ↔
      ∃ S : Sieve U, S ∈ J U ∧
        ∀ ⦃V : C⦄ (α : V ⟶ U), S.arrows α →
          M.Forces V φ (M.restrictTuple α a) ∨ M.Forces V ψ (M.restrictTuple α a) := by
  rw [Forces]

theorem forces_ex (U : C) {n : ℕ} (φ : CoherentFormula L (n + 1))
    (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (.ex φ) a ↔
      ∃ S : Sieve U, S ∈ J U ∧
        ∀ ⦃V : C⦄ (α : V ⟶ U), S.arrows α →
          ∃ b : M.carrier.obj.obj (op V), M.Forces V φ (Fin.snoc (M.restrictTuple α a) b) := by
  rw [Forces]

/-- **Monotonicity of Kripke–Joyal forcing**: if `U ⊩ φ(a)` and `α : V ⟶ U`, then
`V ⊩ φ(a|_V)`. -/
theorem forces_mono {n : ℕ} {φ : CoherentFormula L n} {U V : C} (α : V ⟶ U)
    {a : Fin n → M.carrier.obj.obj (op U)} (h : M.Forces U φ a) :
    M.Forces V φ (M.restrictTuple α a) := by
  induction φ generalizing U V with
  | top => trivial
  | bot =>
    have hpb : (⊥ : Sieve U).pullback α ∈ J V := J.pullback_stable α h
    have hbot : (⊥ : Sieve U).pullback α = ⊥ := by ext W g; simp
    rwa [hbot] at hpb
  | eq t₁ t₂ =>
    simp only [forces_eq] at h ⊢
    rw [← M.interpTerm_restrict α t₁ a, ← M.interpTerm_restrict α t₂ a, h]
  | rel r ts =>
    simp only [forces_rel] at h ⊢
    have h1 := M.interpRel_mono r α h
    convert h1 using 1
    funext i
    exact (M.interpTerm_restrict α (ts i) a).symm
  | and φ ψ ih₁ ih₂ =>
    rw [forces_and] at h ⊢
    exact ⟨ih₁ α h.1, ih₂ α h.2⟩
  | or φ ψ _ _ =>
    rcases h with ⟨S, hS, hcov⟩
    refine ⟨S.pullback α, J.pullback_stable α hS, fun W β hβ ↦ ?_⟩
    simpa [restrictTuple_comp] using hcov (β ≫ α) hβ
  | ex φ _ =>
    rcases h with ⟨S, hS, hcov⟩
    refine ⟨S.pullback α, J.pullback_stable α hS, fun W β hβ ↦ ?_⟩
    simpa [restrictTuple_comp] using hcov (β ≫ α) hβ

/-- **Local character of Kripke–Joyal forcing**: if `φ(a|_V)` is forced along every arrow of a
`J`-covering sieve `S ∈ J U`, then `U ⊩ φ(a)`. -/
theorem forces_local {n : ℕ} {φ : CoherentFormula L n} {U : C} {S : Sieve U}
    (hS : S ∈ J U) {a : Fin n → M.carrier.obj.obj (op U)}
    (h : ∀ ⦃V : C⦄ (α : V ⟶ U), S.arrows α → M.Forces V φ (M.restrictTuple α a)) :
    M.Forces U φ a := by
  induction φ generalizing U S with
  | top => trivial
  | bot =>
    refine J.transitive hS ⊥ fun V α hα ↦ ?_
    have hbot : (⊥ : Sieve U).pullback α = ⊥ := by ext W g; simp
    rw [hbot]
    exact h α hα
  | eq t₁ t₂ =>
    rw [forces_eq]
    have hsh : Presieve.IsSheaf J M.carrier.obj :=
      (isSheaf_iff_isSheaf_of_type J M.carrier.obj).mp M.carrier.property
    refine (hsh.isSeparated S hS).ext fun V α hα ↦ ?_
    change M.restrict α (M.interpTerm U t₁ a) = M.restrict α (M.interpTerm U t₂ a)
    rw [M.interpTerm_restrict, M.interpTerm_restrict]
    exact (forces_eq M V t₁ t₂ _).mp (h α hα)
  | rel r ts =>
    rw [forces_rel]
    refine M.interpRel_local r hS fun V α hα ↦ ?_
    have hV := (forces_rel M V r ts _).mp (h α hα)
    convert hV using 1
    funext i
    exact M.interpTerm_restrict α (ts i) a
  | and φ ψ ih₁ ih₂ =>
    rw [forces_and]
    exact ⟨ih₁ hS fun V α hα ↦ ((forces_and M V φ ψ _).mp (h α hα)).1,
      ih₂ hS fun V α hα ↦ ((forces_and M V φ ψ _).mp (h α hα)).2⟩
  | or φ ψ _ _ =>
    let R : Sieve U :=
      { arrows := fun V γ ↦
          M.Forces V φ (M.restrictTuple γ a) ∨ M.Forces V ψ (M.restrictTuple γ a)
        downward_closed := fun {V W} {γ} hγ δ ↦ by
          rcases hγ with h1 | h2
          · exact Or.inl (by simpa [restrictTuple_comp] using M.forces_mono δ h1)
          · exact Or.inr (by simpa [restrictTuple_comp] using M.forces_mono δ h2) }
    refine ⟨R, J.transitive hS R fun V α hα ↦ ?_, fun V γ hγ ↦ hγ⟩
    rcases h α hα with ⟨S', hS', hcov'⟩
    refine J.superset_covering ?_ hS'
    intro W β hβ
    simpa [R, Sieve.pullback_apply, restrictTuple_comp] using hcov' β hβ
  | ex φ _ =>
    let R : Sieve U :=
      { arrows := fun V γ ↦
          ∃ b : M.carrier.obj.obj (op V), M.Forces V φ (Fin.snoc (M.restrictTuple γ a) b)
        downward_closed := fun {V W} {γ} ⟨b, hb⟩ δ ↦
          ⟨M.restrict δ b, by
            have h1 := M.forces_mono δ hb
            rwa [restrictTuple_snoc, ← restrictTuple_comp] at h1⟩ }
    refine ⟨R, J.transitive hS R fun V α hα ↦ ?_, fun V γ hγ ↦ hγ⟩
    rcases h α hα with ⟨S', hS', hcov'⟩
    refine J.superset_covering ?_ hS'
    intro W β hβ
    simpa [R, Sieve.pullback_apply, restrictTuple_comp] using hcov' β hβ

/-- **Substitution lemma for Kripke–Joyal forcing**. -/
theorem forces_subst {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (φ : CoherentFormula L m)
    (U : C) (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (φ.subst σ) a ↔ M.Forces U φ (fun i ↦ M.interpTerm U (σ i) a) := by
  induction φ generalizing n U with
  | top => simp
  | bot => simp
  | eq t₁ t₂ =>
    simp [CoherentFormula.subst_eq, interpTerm_subst]
  | rel r ts =>
    simp [CoherentFormula.subst_rel, interpTerm_subst]
  | and φ ψ ih₁ ih₂ =>
    simp [CoherentFormula.subst_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    rw [CoherentFormula.subst_or, forces_or, forces_or]
    have hnat : ∀ {V : C} (α : V ⟶ U),
        (fun i ↦ M.interpTerm V (σ i) (M.restrictTuple α a)) =
          M.restrictTuple α (fun i ↦ M.interpTerm U (σ i) a) := fun α ↦ by
      funext i; exact (M.interpTerm_restrict α (σ i) a).symm
    constructor
    · rintro ⟨S, hS, hcov⟩
      refine ⟨S, hS, fun V α hα ↦ ?_⟩
      rcases hcov α hα with h1 | h2
      · left; rw [ih₁] at h1; rwa [hnat α] at h1
      · right; rw [ih₂] at h2; rwa [hnat α] at h2
    · rintro ⟨S, hS, hcov⟩
      refine ⟨S, hS, fun V α hα ↦ ?_⟩
      rcases hcov α hα with h1 | h2
      · left; rw [ih₁, hnat α]; exact h1
      · right; rw [ih₂, hnat α]; exact h2
  | ex φ ih =>
    rw [CoherentFormula.subst_ex, forces_ex, forces_ex]
    have hsnoc : ∀ {V : C} (α : V ⟶ U) (b : M.carrier.obj.obj (op V)),
        (fun i ↦ M.interpTerm V (CoherentFormula.liftSubst σ i)
            (Fin.snoc (M.restrictTuple α a) b)) =
          Fin.snoc (M.restrictTuple α (fun i ↦ M.interpTerm U (σ i) a)) b := fun α b ↦ by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [CoherentFormula.liftSubst_last]
      · intro j
        simp only [CoherentFormula.liftSubst_castSucc, interpTerm_relabel, Fin.snoc_castSucc]
        have hc : Fin.snoc (M.restrictTuple α a) b ∘ Fin.castSucc = M.restrictTuple α a := by
          funext k; simp
        rw [hc]
        exact (M.interpTerm_restrict α (σ j) a).symm
    constructor
    · rintro ⟨S, hS, hcov⟩
      refine ⟨S, hS, fun V α hα ↦ ?_⟩
      rcases hcov α hα with ⟨b, hb⟩
      rw [ih] at hb
      exact ⟨b, by rwa [hsnoc α b] at hb⟩
    · rintro ⟨S, hS, hcov⟩
      refine ⟨S, hS, fun V α hα ↦ ?_⟩
      rcases hcov α hα with ⟨b, hb⟩
      exact ⟨b, by rw [ih, hsnoc α b]; exact hb⟩

theorem forces_relabel {m n : ℕ} (ρ : Fin m → Fin n) (φ : CoherentFormula L m)
    (U : C) (a : Fin n → M.carrier.obj.obj (op U)) :
    M.Forces U (φ.relabel ρ) a ↔ M.Forces U φ (a ∘ ρ) := by
  rw [CoherentFormula.relabel_def, forces_subst]; rfl

end SheafStructure

/-- An internal sheaf model of a coherent theory `T` in `Sheaf J (Type w)`. -/
structure SheafTheoryInterp {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
    extends SheafStructure.{u, v, u', v', w} J L where
  /-- Every axiom sequent of `T` is valid under Kripke–Joyal forcing. -/
  models_axiom : ∀ s ∈ T, ∀ (U : C) (a : Fin s.arity → carrier.obj.obj (op U)),
    toSheafStructure.Forces U s.antecedent a → toSheafStructure.Forces U s.consequent a

namespace SheafTheoryInterp

variable {J} {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}

/-- **Soundness of coherent provability for Kripke–Joyal sheaf forcing**: every `T`-provable
coherent sequent `φ ⊢_T ψ` is valid in every sheaf `T`-model over every Grothendieck site. -/
theorem sound (M : SheafTheoryInterp.{u, v, u', v', w} J T) {n : ℕ} {φ ψ : CoherentFormula L n}
    (hp : CoherentProvable T φ ψ) :
    ∀ (U : C) (a : Fin n → M.carrier.obj.obj (op U)),
      M.Forces U φ a → M.Forces U ψ a := by
  induction hp with
  | refl _ => intro _ _ h; exact h
  | trans _ _ ih₁ ih₂ => intro U a h; exact ih₂ U a (ih₁ U a h)
  | subst σ _ ih =>
    intro U a h
    rw [M.forces_subst] at h ⊢
    exact ih U _ h
  | axiom_mem hs => exact M.models_axiom _ hs
  | top_intro _ => intro _ _ _; trivial
  | bot_elim _ =>
    intro U a h
    exact M.forces_local h fun _ _ hbot ↦ False.elim hbot
  | and_intro _ _ ih₁ ih₂ =>
    intro U a h
    rw [SheafStructure.forces_and]
    exact ⟨ih₁ U a h, ih₂ U a h⟩
  | and_elim_left _ _ =>
    intro U a h; exact ((SheafStructure.forces_and _ U _ _ a).mp h).1
  | and_elim_right _ _ =>
    intro U a h; exact ((SheafStructure.forces_and _ U _ _ a).mp h).2
  | or_intro_left _ _ =>
    intro U a h
    rw [SheafStructure.forces_or]
    exact ⟨⊤, J.top_mem U, fun V α _ ↦ Or.inl (M.forces_mono α h)⟩
  | or_intro_right _ _ =>
    intro U a h
    rw [SheafStructure.forces_or]
    exact ⟨⊤, J.top_mem U, fun V α _ ↦ Or.inr (M.forces_mono α h)⟩
  | or_elim _ _ ih₁ ih₂ =>
    intro U a h
    rw [SheafStructure.forces_or] at h
    rcases h with ⟨S, hS, hcov⟩
    refine M.forces_local hS fun V α hα ↦ ?_
    rcases hcov α hα with h1 | h2
    · exact ih₁ V _ h1
    · exact ih₂ V _ h2
  | distrib _ _ _ =>
    intro U a h
    rw [SheafStructure.forces_and, SheafStructure.forces_or] at h
    rw [SheafStructure.forces_or]
    rcases h with ⟨hφ, S, hS, hcov⟩
    refine ⟨S, hS, fun V α hα ↦ ?_⟩
    rcases hcov α hα with h1 | h2
    · exact Or.inl ((SheafStructure.forces_and _ V _ _ _).mpr ⟨M.forces_mono α hφ, h1⟩)
    · exact Or.inr ((SheafStructure.forces_and _ V _ _ _).mpr ⟨M.forces_mono α hφ, h2⟩)
  | ex_intro φ t =>
    intro U a h
    rw [SheafStructure.forces_ex]
    refine ⟨⊤, J.top_mem U, fun V α _ ↦ ⟨M.interpTerm V t (M.restrictTuple α a), ?_⟩⟩
    have hm := M.forces_mono α h
    rw [M.forces_subst] at hm
    convert hm using 1
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  | ex_elim _ ih =>
    intro U a h
    rw [SheafStructure.forces_ex] at h
    rcases h with ⟨S, hS, hcov⟩
    refine M.forces_local hS fun V α hα ↦ ?_
    rcases hcov α hα with ⟨b, hb⟩
    have hψ := ih V (Fin.snoc (M.restrictTuple α a) b) hb
    rw [CoherentFormula.weaken_def, M.forces_relabel] at hψ
    have hc : Fin.snoc (M.restrictTuple α a) b ∘ Fin.castSucc = M.restrictTuple α a := by
      funext i; simp
    rwa [hc] at hψ
  | frobenius φ ψ =>
    intro U a h
    rw [SheafStructure.forces_and, SheafStructure.forces_ex] at h
    rw [SheafStructure.forces_ex]
    rcases h with ⟨⟨S, hS, hcov⟩, hψ⟩
    refine ⟨S, hS, fun V α hα ↦ ?_⟩
    rcases hcov α hα with ⟨b, hb⟩
    refine ⟨b, (SheafStructure.forces_and _ V _ _ _).mpr ⟨hb, ?_⟩⟩
    rw [CoherentFormula.weaken_def, M.forces_relabel]
    have hc : Fin.snoc (M.restrictTuple α a) b ∘ Fin.castSucc = M.restrictTuple α a := by
      funext i; simp
    rw [hc]
    exact M.forces_mono α hψ
  | eq_refl t => intro _ _ _; rw [SheafStructure.forces_eq]
  | eq_subst t₁ t₂ φ =>
    intro U a h
    rw [SheafStructure.forces_and, SheafStructure.forces_eq] at h
    rcases h with ⟨heq, hφ⟩
    rw [M.forces_subst] at hφ ⊢
    have hfn : (fun i ↦ M.interpTerm U
          (Fin.snoc (α := fun _ ↦ L.Term (Fin _)) Term.var t₁ i) a) =
        (fun i ↦ M.interpTerm U
          (Fin.snoc (α := fun _ ↦ L.Term (Fin _)) Term.var t₂ i) a) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simpa using heq
      · intro j; simp
    rwa [← hfn]

end SheafTheoryInterp

end SheafSemantics


/-! ### Universal Generic Sheaf Model and Kripke–Joyal Completeness -/

section GenericModel

variable {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)

/-- Unique morphism `U ⟶ powCtx n` whose `i`-th projection is `a i`. -/
noncomputable def tupleHom {U : SyntacticCoherentCat T} {n : ℕ}
    (a : Fin n → (U ⟶ SyntacticCoherentCat.sortObj)) :
    U ⟶ SyntacticCoherentCat.powCtx n :=
  (SyntacticCoherentCat.isLimitPowCtxFan T n).lift (Limits.Fan.mk U a)

private lemma tupleHom_comp_projHom {U : SyntacticCoherentCat T} {n : ℕ}
    (a : Fin n → (U ⟶ SyntacticCoherentCat.sortObj)) (i : Fin n) :
    tupleHom T a ≫ SyntacticCoherentCat.projHom i = a i :=
  (SyntacticCoherentCat.isLimitPowCtxFan T n).fac (Limits.Fan.mk U a) ⟨i⟩

private lemma powCtx_hom_ext {U : SyntacticCoherentCat T} {n : ℕ}
    {f g : U ⟶ SyntacticCoherentCat.powCtx n}
    (h : ∀ i : Fin n, f ≫ SyntacticCoherentCat.projHom i =
      g ≫ SyntacticCoherentCat.projHom i) : f = g :=
  (SyntacticCoherentCat.isLimitPowCtxFan T n).hom_ext fun ⟨i⟩ ↦ h i

private lemma comp_tupleHom {U V : SyntacticCoherentCat T} (α : V ⟶ U) {n : ℕ}
    (a : Fin n → (U ⟶ SyntacticCoherentCat.sortObj)) :
    α ≫ tupleHom T a = tupleHom T (fun i ↦ α ≫ a i) := by
  apply powCtx_hom_ext
  intro i
  rw [Category.assoc, tupleHom_comp_projHom, tupleHom_comp_projHom]

private lemma tupleHom_proj {U : SyntacticCoherentCat T} {n : ℕ}
    (g : U ⟶ SyntacticCoherentCat.powCtx n) :
    tupleHom T (fun i ↦ g ≫ SyntacticCoherentCat.projHom i) = g := by
  apply powCtx_hom_ext
  intro i
  rw [tupleHom_comp_projHom]

/-- Amalgamate unique local lifts through a monomorphism `inclHom h` along a covering sieve. -/
theorem exists_lift_of_cover {U : SyntacticCoherentCat T} {n : ℕ}
    {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ)
    {g : U ⟶ ⟨n, ψ⟩} {S : Sieve U} (hS : S ∈ syntacticCoherentTopology T U)
    (hloc : ∀ ⦃V : SyntacticCoherentCat T⦄ (α : V ⟶ U), S.arrows α →
      ∃ u : V ⟶ ⟨n, φ⟩, u ≫ SyntacticCoherentCat.inclHom h = α ≫ g) :
    ∃ u : U ⟶ ⟨n, φ⟩, u ≫ SyntacticCoherentCat.inclHom h = g := by
  choose lift hlift using hloc
  let fam : Presieve.FamilyOfElements (yoneda.obj (⟨n, φ⟩ : SyntacticCoherentCat T)) S.arrows :=
    fun _ α hα ↦ lift α hα
  have hcomp : fam.Compatible := by
    intro V₁ V₂ Z β₁ β₂ α₁ α₂ hα₁ hα₂ heq
    apply (cancel_mono (SyntacticCoherentCat.inclHom (T := T) h)).mp
    change (β₁ ≫ lift α₁ hα₁) ≫ SyntacticCoherentCat.inclHom h =
      (β₂ ≫ lift α₂ hα₂) ≫ SyntacticCoherentCat.inclHom h
    rw [Category.assoc, hlift α₁ hα₁, Category.assoc, hlift α₂ hα₂, ← Category.assoc,
      ← Category.assoc, heq]
  rcases isSheaf_yoneda_syntactic T ⟨n, φ⟩ S hS fam hcomp with ⟨u, hu, _⟩
  refine ⟨u, ?_⟩
  refine ((isSheaf_yoneda_syntactic T ⟨n, ψ⟩).isSeparated S hS).ext fun V α hα ↦ ?_
  change α ≫ u ≫ SyntacticCoherentCat.inclHom h = α ≫ g
  rw [← Category.assoc]
  have hua : α ≫ u = lift α hα := hu α hα
  rw [hua, hlift α hα]

/-- The universal generic internal `L`-structure in
`Sheaf (syntacticCoherentTopology T) (Type (max u v))`. -/
@[expose] noncomputable def genericSheafStructure :
    SheafStructure.{u, v, max u v, max u v, max u v} (syntacticCoherentTopology T) L where
  carrier :=
    ⟨yoneda.obj SyntacticCoherentCat.sortObj,
      (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_yoneda_syntactic T _)⟩
  interpFunc f _ a := tupleHom T a ≫ SyntacticCoherentCat.termHom (.func f Term.var)
  interpFunc_natural := fun {_} f {_ _} α a ↦ by
    change α ≫ tupleHom T a ≫ SyntacticCoherentCat.termHom (.func f Term.var) =
      tupleHom T (fun i ↦ α ≫ a i) ≫ SyntacticCoherentCat.termHom (.func f Term.var)
    rw [← Category.assoc, comp_tupleHom]
  interpRel r U :=
    { a | ∃ u : U ⟶ ⟨_, .rel r Term.var⟩,
        u ≫ SyntacticCoherentCat.subIncl (.rel r Term.var) = tupleHom T a }
  interpRel_mono := fun {_} r {_ _} α _ ↦ by
    rintro ⟨u, hu⟩
    exact ⟨α ≫ u, by rw [Category.assoc, hu, comp_tupleHom]; rfl⟩
  interpRel_local := fun {_} r {_ _} hS _ hloc ↦
    exists_lift_of_cover T (.top_intro _) hS fun V α hα ↦ by
      rcases hloc α hα with ⟨u, hu⟩
      exact ⟨u, by rw [hu]; exact (comp_tupleHom T α _).symm⟩

private lemma tupleHom_restrictTuple {U V : SyntacticCoherentCat T} (α : V ⟶ U) {n : ℕ}
    (a : Fin n → (genericSheafStructure T).carrier.obj.obj (op U)) :
    tupleHom T ((genericSheafStructure T).restrictTuple α a) = α ≫ tupleHom T a :=
  (comp_tupleHom T α a).symm

private lemma tupleHom_proj_generic {U : SyntacticCoherentCat T} {n : ℕ}
    (a : Fin n → (genericSheafStructure T).carrier.obj.obj (op U)) (i : Fin n) :
    tupleHom T a ≫ SyntacticCoherentCat.projHom i = a i :=
  tupleHom_comp_projHom T a i

private lemma genericSheafStructure_interpTerm {U : SyntacticCoherentCat T} {n : ℕ}
    (t : L.Term (Fin n)) (a : Fin n → (genericSheafStructure T).carrier.obj.obj (op U)) :
    (genericSheafStructure T).interpTerm U t a =
      tupleHom T a ≫ SyntacticCoherentCat.termHom t := by
  induction t with
  | var i =>
    rw [SheafStructure.interpTerm_var, SyntacticCoherentCat.termHom_var, tupleHom_proj_generic]
  | func f ts ih =>
    rw [SheafStructure.interpTerm_func]
    change tupleHom T (fun i ↦ (genericSheafStructure T).interpTerm U (ts i) a) ≫
        SyntacticCoherentCat.termHom (.func f Term.var) = _
    have hcomp : tupleHom T (fun i ↦ (genericSheafStructure T).interpTerm U (ts i) a) =
        tupleHom T a ≫ SyntacticCoherentCat.substHom ts := by
      apply powCtx_hom_ext
      intro i
      rw [tupleHom_proj_generic, Category.assoc, SyntacticCoherentCat.substHom_comp_projHom, ih i]
    rw [hcomp, Category.assoc, SyntacticCoherentCat.substHom_comp_termHom]
    have hsub : (Term.func f Term.var).subst ts = Term.func f ts := by
      simp [Term.subst]
    rw [hsub]

/-- **Generic Truth Lemma**: in the universal generic sheaf structure, Kripke–Joyal forcing
`U ⊩ φ(a)` holds if and only if the tuple morphism `tupleHom a : U ⟶ powCtx n` factors through
the syntactic subobject inclusion `subIncl φ : ⟨n, φ⟩ ⟶ powCtx n`. -/
theorem genericSheafStructure_forces_iff {n : ℕ} (φ : CoherentFormula L n)
    (U : SyntacticCoherentCat T)
    (a : Fin n → (genericSheafStructure T).carrier.obj.obj (op U)) :
    (genericSheafStructure T).Forces U φ a ↔
      ∃ u : U ⟶ ⟨n, φ⟩, u ≫ SyntacticCoherentCat.subIncl φ = tupleHom T a := by
  induction φ generalizing U with
  | top =>
    constructor
    · intro _; exact ⟨tupleHom T a, by
        rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_id, Category.comp_id]⟩
    · intro _; trivial
  | @bot n =>
    rw [SheafStructure.forces_bot]
    constructor
    · rintro ⟨k, B, θ, hf, hmem, hcov⟩
      have hk : k = 0 := by
        cases k with
        | zero => rfl
        | succ k' => exact False.elim (hmem ⟨0, Nat.zero_lt_succ k'⟩)
      subst hk
      rw [CoherentFormula.bigOr_zero] at hcov
      have hf_bot : IsFunctional T U.formula (.bot : CoherentFormula L n)
          ((.bot : CoherentFormula L (U.arity + n))) :=
        ⟨.bot_elim _, .trans hcov (.bot_elim _), .trans (.and_elim_left _ _) (.bot_elim _)⟩
      refine ⟨SyntacticCoherentCat.mkHom .bot hf_bot, ?_⟩
      induction h : tupleHom T a using Quotient.inductionOn with
      | h rt =>
        rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.comp_inclHom]
        change SyntacticCoherentCat.mkHom _ _ = SyntacticCoherentCat.mkHom rt.1 rt.2
        rw [SyntacticCoherentCat.mkHom_eq_iff]
        refine ⟨.bot_elim _, .trans (.trans rt.2.dom_cod (.and_elim_left _ _)) ?_⟩
        exact CoherentProvable.relabel (Fin.castAdd n) hcov
    · rintro ⟨u, _⟩
      induction u using Quotient.inductionOn with
      | h ru =>
        have hbot : CoherentProvable T U.formula .bot := by
          have h1 : CoherentProvable T ru.1
              ((CoherentFormula.bot : CoherentFormula L U.arity).relabel
              (Fin.castAdd n)) :=
            .trans (.trans ru.2.dom_cod (.and_elim_right _ _)) (.bot_elim _)
          exact .trans ru.2.total (CoherentProvable.exMany_elim h1)
        exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          by rwa [CoherentFormula.bigOr_zero]⟩
  | eq t₁ t₂ =>
    rw [SheafStructure.forces_eq, genericSheafStructure_interpTerm,
      genericSheafStructure_interpTerm]
    constructor
    · intro heq
      let s : Limits.Fork (SyntacticCoherentCat.termHom (T := T) t₁)
          (SyntacticCoherentCat.termHom (T := T) t₂) :=
        Limits.Fork.ofι (tupleHom T a) heq
      exact ⟨(SyntacticCoherentCat.isLimitEqFork T t₁ t₂).lift s,
        (SyntacticCoherentCat.isLimitEqFork T t₁ t₂).fac s Limits.WalkingParallelPair.zero⟩
    · rintro ⟨u, hu⟩
      rw [← hu, Category.assoc, Category.assoc, SyntacticCoherentCat.subIncl_eq_comp_termHom]
  | rel r ts =>
    rw [SheafStructure.forces_rel]
    have hcomp : tupleHom T (fun i ↦ (genericSheafStructure T).interpTerm U (ts i) a) =
        tupleHom T a ≫ SyntacticCoherentCat.substHom ts := by
      apply powCtx_hom_ext
      intro i
      rw [tupleHom_proj_generic, genericSheafStructure_interpTerm, Category.assoc,
        SyntacticCoherentCat.substHom_comp_projHom]
    have hpb := SyntacticCoherentCat.isPullback_subst T (.rel r Term.var) ts
    have hrel_eq : (CoherentFormula.rel r Term.var).subst ts = .rel r ts := by
      rw [CoherentFormula.subst_rel]; rfl
    have heq_sub : ∀ {m : ℕ} {ψ₁ ψ₂ : CoherentFormula L m} (heq : ψ₁ = ψ₂),
        eqToHom (congrArg (SyntacticCoherentCat.mk m) heq) ≫
          SyntacticCoherentCat.subIncl (T := T) ψ₂ =
        SyntacticCoherentCat.subIncl (T := T) ψ₁ := by
      rintro _ _ _ rfl; simp
    constructor
    · rintro ⟨v, hv⟩
      rw [hcomp] at hv
      have hlift := hpb.exists_lift v (tupleHom T a) hv
      rcases hlift with ⟨w, _, hw⟩
      exact ⟨w ≫ eqToHom (congrArg (SyntacticCoherentCat.mk _) hrel_eq), by
        rw [Category.assoc, heq_sub hrel_eq, hw]⟩
    · rintro ⟨u, hu⟩
      refine ⟨u ≫ eqToHom (congrArg (SyntacticCoherentCat.mk _) hrel_eq.symm) ≫
          SyntacticCoherentCat.termTupleHom ts (.refl _), ?_⟩
      rw [Category.assoc, Category.assoc, hpb.w, ← Category.assoc (eqToHom _),
        heq_sub hrel_eq.symm, ← Category.assoc, hu, hcomp]
  | and φ ψ ih₁ ih₂ =>
    rw [SheafStructure.forces_and, ih₁, ih₂]
    have hpb := SyntacticCoherentCat.isPullback_and T φ ψ
    constructor
    · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
      rcases hpb.exists_lift u₁ u₂ (hu₁.trans hu₂.symm) with ⟨w, hw₁, _⟩
      refine ⟨w, ?_⟩
      rw [SyntacticCoherentCat.subIncl_def,
        ← SyntacticCoherentCat.inclHom_comp (.and_elim_left φ ψ) (.top_intro φ),
        ← Category.assoc, hw₁, ← SyntacticCoherentCat.subIncl_def, hu₁]
    · rintro ⟨u, hu⟩
      refine ⟨⟨u ≫ SyntacticCoherentCat.inclHom (.and_elim_left φ ψ), ?_⟩,
        ⟨u ≫ SyntacticCoherentCat.inclHom (.and_elim_right φ ψ), ?_⟩⟩
      · rw [Category.assoc, SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_comp]
        exact hu
      · rw [Category.assoc, SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_comp]
        exact hu
  | @or n φ ψ ih₁ ih₂ =>
    rw [SheafStructure.forces_or]
    constructor
    · rintro ⟨S, hS, hcov⟩
      refine exists_lift_of_cover T (.top_intro (.or φ ψ)) hS fun V α hα ↦ ?_
      rcases hcov α hα with h1 | h2
      · rw [ih₁] at h1
        rcases h1 with ⟨u, hu⟩
        refine ⟨u ≫ SyntacticCoherentCat.inclHom (.or_intro_left φ ψ), ?_⟩
        rw [Category.assoc, SyntacticCoherentCat.inclHom_comp, ← SyntacticCoherentCat.subIncl_def,
          hu, tupleHom_restrictTuple]
      · rw [ih₂] at h2
        rcases h2 with ⟨u, hu⟩
        refine ⟨u ≫ SyntacticCoherentCat.inclHom (.or_intro_right φ ψ), ?_⟩
        rw [Category.assoc, SyntacticCoherentCat.inclHom_comp, ← SyntacticCoherentCat.subIncl_def,
          hu, tupleHom_restrictTuple]
    · rintro ⟨u, hu⟩
      induction u using Quotient.inductionOn with
      | h ru =>
        let ι₁ : SyntacticCoherentCat.FunctionalRep T (⟨n, φ⟩ : SyntacticCoherentCat T)
            ⟨n, .or φ ψ⟩ :=
          ⟨SyntacticCoherentCat.termTupleFormula φ Term.var,
            SyntacticCoherentCat.isFunctional_termTupleFormula Term.var
              (by rw [CoherentFormula.subst_var]; exact .or_intro_left φ ψ)⟩
        let ι₂ : SyntacticCoherentCat.FunctionalRep T (⟨n, ψ⟩ : SyntacticCoherentCat T)
            ⟨n, .or φ ψ⟩ :=
          ⟨SyntacticCoherentCat.termTupleFormula ψ Term.var,
            SyntacticCoherentCat.isFunctional_termTupleFormula Term.var
              (by rw [CoherentFormula.subst_var]; exact .or_intro_right φ ψ)⟩
        let p₁ := pullbackRelFst T ru.2 (θ := ι₁.1)
        let p₂ := pullbackRelFst T ru.2 (θ := ι₂.1)
        let Bobj : Fin 2 → SyntacticCoherentCat T
          | ⟨0, _⟩ => pullbackRelObj T ru.1 ι₁.1
          | ⟨1, _⟩ => pullbackRelObj T ru.1 ι₂.1
        let farr : ∀ i : Fin 2, Bobj i ⟶ U
          | ⟨0, _⟩ => p₁
          | ⟨1, _⟩ => p₂
        let S : Sieve U := Sieve.ofArrows Bobj farr
        have hS : S ∈ syntacticCoherentTopology T U := by
          refine ⟨2, Bobj,
            fun i ↦ match i with
              | ⟨0, _⟩ => SyntacticCoherentCat.termTupleFormula (pullbackRelFormula T ru.1 ι₁.1)
                  (Term.var ∘ Fin.castAdd n)
              | ⟨1, _⟩ => SyntacticCoherentCat.termTupleFormula (pullbackRelFormula T ru.1 ι₂.1)
                  (Term.var ∘ Fin.castAdd n),
            fun i ↦ match i with
              | ⟨0, _⟩ => SyntacticCoherentCat.isFunctional_termTupleFormula _
                  (by rw [← CoherentFormula.relabel_def]; exact pullbackRelFormula_le_left T ru.2)
              | ⟨1, _⟩ => SyntacticCoherentCat.isFunctional_termTupleFormula _
                  (by rw [← CoherentFormula.relabel_def]; exact pullbackRelFormula_le_left T ru.2),
            fun i ↦ ?_, ?_⟩
          · fin_cases i
            · rw [← pullbackRelFst_eq_mkHom]; exact Sieve.ofArrows_mk Bobj farr (0 : Fin 2)
            · rw [← pullbackRelFst_eq_mkHom]; exact Sieve.ofArrows_mk Bobj farr (1 : Fin 2)
          · have hφ_img : CoherentProvable T φ (CoherentFormula.exManyLeft n ι₁.1) := by
              have h0 : CoherentProvable T φ (ι₁.1.relabel (CoherentFormula.joinVec id id)) := by
                dsimp only [ι₁]
                rw [SyntacticCoherentCat.termTupleFormula_def, relabel_and,
                  CoherentFormula.relabel_relabel]
                have h1 : CoherentFormula.joinVec id id ∘ Fin.castAdd n = id := by
                  funext j; exact CoherentFormula.joinVec_castAdd id id j
                rw [h1, CoherentFormula.relabel_id]
                refine .and_intro (.refl _) ?_
                rw [eqVec_eq_bigAnd, CoherentFormula.relabel_bigAnd]
                refine CoherentProvable.bigAnd_intro fun j ↦ ?_
                rw [CoherentFormula.relabel_eq]
                simp only [Term.relabel, CoherentFormula.joinVec_castAdd,
                  CoherentFormula.joinVec_natAdd, id_eq]
                exact CoherentProvable.eq_refl' _ _
              have himg := CoherentProvable.relabel (CoherentFormula.joinVec id id)
                (exManyLeft_intro T ι₁.1)
              have h2 : CoherentFormula.joinVec id id ∘ Fin.natAdd n = id := by
                funext j; exact CoherentFormula.joinVec_natAdd id id j
              rw [CoherentFormula.relabel_relabel, h2, CoherentFormula.relabel_id] at himg
              exact .trans h0 himg
            have hψ_img : CoherentProvable T ψ (CoherentFormula.exManyLeft n ι₂.1) := by
              have h0 : CoherentProvable T ψ (ι₂.1.relabel (CoherentFormula.joinVec id id)) := by
                dsimp only [ι₂]
                rw [SyntacticCoherentCat.termTupleFormula_def, relabel_and,
                  CoherentFormula.relabel_relabel]
                have h1 : CoherentFormula.joinVec id id ∘ Fin.castAdd n = id := by
                  funext j; exact CoherentFormula.joinVec_castAdd id id j
                rw [h1, CoherentFormula.relabel_id]
                refine .and_intro (.refl _) ?_
                rw [eqVec_eq_bigAnd, CoherentFormula.relabel_bigAnd]
                refine CoherentProvable.bigAnd_intro fun j ↦ ?_
                rw [CoherentFormula.relabel_eq]
                simp only [Term.relabel, CoherentFormula.joinVec_castAdd,
                  CoherentFormula.joinVec_natAdd, id_eq]
                exact CoherentProvable.eq_refl' _ _
              have himg := CoherentProvable.relabel (CoherentFormula.joinVec id id)
                (exManyLeft_intro T ι₂.1)
              have h2 : CoherentFormula.joinVec id id ∘ Fin.natAdd n = id := by
                funext j; exact CoherentFormula.joinVec_natAdd id id j
              rw [CoherentFormula.relabel_relabel, h2, CoherentFormula.relabel_id] at himg
              exact .trans h0 himg
            have hstep : CoherentProvable T ru.1
                (.or (.and ru.1 ((CoherentFormula.exManyLeft n ι₁.1).relabel (Fin.natAdd U.arity)))
                  (.and ru.1 ((CoherentFormula.exManyLeft n ι₂.1).relabel
                    (Fin.natAdd U.arity)))) := by
              have hcod := CoherentProvable.or_mono hφ_img hψ_img
              have h1 := CoherentProvable.relabel (Fin.natAdd U.arity) hcod
              rw [relabel_or] at h1
              exact .trans (.and_intro (.refl _)
                (.trans (.trans ru.2.dom_cod (.and_elim_right _ _)) h1))
                (.distrib _ _ _)
            refine .trans ru.2.total (.trans (CoherentProvable.exMany_mono hstep) ?_)
            have hor2 : CoherentProvable T
                (CoherentFormula.exMany n
                  (.or (.and ru.1 ((CoherentFormula.exManyLeft n ι₁.1).relabel
                    (Fin.natAdd U.arity)))
                    (.and ru.1 ((CoherentFormula.exManyLeft n ι₂.1).relabel (Fin.natAdd U.arity)))))
                (.or (CoherentFormula.exMany n (.and ru.1
                    ((CoherentFormula.exManyLeft n ι₁.1).relabel (Fin.natAdd U.arity))))
                  (CoherentFormula.exMany n (.and ru.1
                    ((CoherentFormula.exManyLeft n ι₂.1).relabel (Fin.natAdd U.arity))))) := by
              refine CoherentProvable.exMany_elim ?_
              rw [relabel_or]
              exact .or_elim
                (.trans (exMany_weaken T _) (.or_intro_left _ _))
                (.trans (exMany_weaken T _) (.or_intro_right _ _))
            refine .trans hor2 ?_
            simp only [CoherentFormula.bigOr_succ, CoherentFormula.bigOr_zero]
            refine .or_elim ?_ ?_
            · refine .trans (pullbackRel_image T ru.1 ι₁.1) (.trans ?_ (.or_intro_left _ _))
              exact .or_intro_right _ _
            · exact .trans (pullbackRel_image T ru.1 ι₂.1) (.or_intro_right _ _)
        refine ⟨S, hS, fun V α hα ↦ ?_⟩
        rcases hα with ⟨_, β, _, ⟨idx⟩, rfl⟩
        fin_cases idx
        · left
          rw [ih₁]
          let β' : V ⟶ pullbackRelObj T ru.1 ι₁.1 := β
          refine ⟨β' ≫ pullbackRelSnd T ι₁.2, ?_⟩
          have hcm := pullbackRel_comm T ru.2 ι₁.2
          have hι₁ : SyntacticCoherentCat.mkHom ι₁.1 ι₁.2 =
              SyntacticCoherentCat.inclHom (.or_intro_left φ ψ) := by
            rw [SyntacticCoherentCat.inclHom_def, SyntacticCoherentCat.termTupleHom_eq_mkHom]
          rw [hι₁] at hcm
          have hsub : SyntacticCoherentCat.inclHom (.or_intro_left φ ψ) ≫
              SyntacticCoherentCat.subIncl (T := T) (.or φ ψ) =
              SyntacticCoherentCat.subIncl φ := by
            rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_comp]
          rw [tupleHom_restrictTuple, ← hu, Category.assoc, ← hsub,
            ← Category.assoc (pullbackRelSnd T ι₁.2), ← hcm, Category.assoc, Category.assoc]
          rfl
        · right
          rw [ih₂]
          let β' : V ⟶ pullbackRelObj T ru.1 ι₂.1 := β
          refine ⟨β' ≫ pullbackRelSnd T ι₂.2, ?_⟩
          have hcm := pullbackRel_comm T ru.2 ι₂.2
          have hι₂ : SyntacticCoherentCat.mkHom ι₂.1 ι₂.2 =
              SyntacticCoherentCat.inclHom (.or_intro_right φ ψ) := by
            rw [SyntacticCoherentCat.inclHom_def, SyntacticCoherentCat.termTupleHom_eq_mkHom]
          rw [hι₂] at hcm
          have hsub : SyntacticCoherentCat.inclHom (.or_intro_right φ ψ) ≫
              SyntacticCoherentCat.subIncl (T := T) (.or φ ψ) =
              SyntacticCoherentCat.subIncl ψ := by
            rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_comp]
          rw [tupleHom_restrictTuple, ← hu, Category.assoc, ← hsub,
            ← Category.assoc (pullbackRelSnd T ι₂.2), ← hcm, Category.assoc, Category.assoc]
          rfl
  | @ex n φ ih =>
    rw [SheafStructure.forces_ex]
    constructor
    · rintro ⟨S, hS, hcov⟩
      refine exists_lift_of_cover T (.top_intro (.ex φ)) hS fun V α hα ↦ ?_
      rcases hcov α hα with ⟨b, hb⟩
      rw [ih] at hb
      rcases hb with ⟨v, hv⟩
      refine ⟨v ≫ SyntacticCoherentCat.exProjHom φ, ?_⟩
      rw [Category.assoc]
      have hex : SyntacticCoherentCat.exProjHom (T := T) φ ≫
          SyntacticCoherentCat.subIncl (.ex φ) =
          SyntacticCoherentCat.subIncl φ ≫
            SyntacticCoherentCat.substHom (Term.var ∘ Fin.castSucc) :=
        (SyntacticCoherentCat.subIncl_comp_substHom_castSucc φ).symm
      rw [hex, ← Category.assoc, hv]
      apply powCtx_hom_ext
      intro i
      rw [Category.assoc, SyntacticCoherentCat.substHom_comp_projHom, Function.comp_apply,
        SyntacticCoherentCat.termHom_var]
      let a0 : Fin n → (V ⟶ SyntacticCoherentCat.sortObj) := fun j ↦ α ≫ a j
      let b' : V ⟶ SyntacticCoherentCat.sortObj := b
      let a' : Fin (n + 1) → (V ⟶ SyntacticCoherentCat.sortObj) := Fin.snoc a0 b'
      change tupleHom T a' ≫ SyntacticCoherentCat.projHom i.castSucc =
        (α ≫ tupleHom T a) ≫ SyntacticCoherentCat.projHom i
      rw [tupleHom_comp_projHom, Category.assoc, tupleHom_proj_generic]
      exact Fin.snoc_castSucc (α := fun _ ↦ (V ⟶ SyntacticCoherentCat.sortObj)) b' a0 i
    · rintro ⟨u, hu⟩
      induction u using Quotient.inductionOn with
      | h ru =>
        let exRep : SyntacticCoherentCat.FunctionalRep T (⟨n + 1, φ⟩ : SyntacticCoherentCat T)
            ⟨n, .ex φ⟩ :=
          ⟨SyntacticCoherentCat.termTupleFormula φ (Term.var ∘ Fin.castSucc),
            SyntacticCoherentCat.isFunctional_termTupleFormula (Term.var ∘ Fin.castSucc)
              (CoherentProvable.ex_weaken φ)⟩
        let p₁ := pullbackRelFst T ru.2 (θ := exRep.1)
        let S : Sieve U := Sieve.ofArrows _ (fun _ : Fin 1 ↦ p₁)
        have hS : S ∈ syntacticCoherentTopology T U := by
          refine ⟨1, fun _ ↦ pullbackRelObj T ru.1 exRep.1,
            fun _ ↦ SyntacticCoherentCat.termTupleFormula (pullbackRelFormula T ru.1 exRep.1)
              (Term.var ∘ Fin.castAdd (n + 1)),
            fun _ ↦ SyntacticCoherentCat.isFunctional_termTupleFormula _
              (by rw [← CoherentFormula.relabel_def]; exact pullbackRelFormula_le_left T ru.2),
            fun i ↦ by rw [← pullbackRelFst_eq_mkHom]; exact Sieve.ofArrows_mk _ _ i, ?_⟩
          have hex_img :
              CoherentProvable T (.ex φ) (CoherentFormula.exManyLeft (n + 1) exRep.1) := by
            refine .ex_elim ?_
            have h0 : CoherentProvable T φ
                (exRep.1.relabel (CoherentFormula.joinVec id Fin.castSucc)) := by
              dsimp only [exRep]
              rw [SyntacticCoherentCat.termTupleFormula_def, relabel_and,
                CoherentFormula.relabel_relabel]
              have h1 : CoherentFormula.joinVec id Fin.castSucc ∘ Fin.castAdd n = id := by
                funext j; exact CoherentFormula.joinVec_castAdd id Fin.castSucc j
              rw [h1, CoherentFormula.relabel_id]
              refine .and_intro (.refl _) ?_
              rw [eqVec_eq_bigAnd, CoherentFormula.relabel_bigAnd]
              refine CoherentProvable.bigAnd_intro fun j ↦ ?_
              rw [CoherentFormula.relabel_eq]
              simp only [Function.comp_apply, Term.relabel, CoherentFormula.joinVec_castAdd,
                CoherentFormula.joinVec_natAdd, id_eq]
              exact CoherentProvable.eq_refl' _ _
            have himg := CoherentProvable.relabel (CoherentFormula.joinVec id Fin.castSucc)
              (exManyLeft_intro T exRep.1)
            have h2 : CoherentFormula.joinVec id Fin.castSucc ∘ Fin.natAdd (n + 1) =
                Fin.castSucc := by
              funext j; exact CoherentFormula.joinVec_natAdd id Fin.castSucc j
            rw [CoherentFormula.relabel_relabel, h2, ← CoherentFormula.weaken_def] at himg
            exact .trans h0 himg
          rw [CoherentFormula.bigOr_succ]
          refine .trans ?_ (.or_intro_right _ _)
          refine .trans ru.2.total (.trans (CoherentProvable.exMany_mono (.and_intro (.refl _)
            (.trans (.trans ru.2.dom_cod (.and_elim_right _ _))
              (CoherentProvable.relabel _ hex_img)))) (pullbackRel_image T ru.1 exRep.1))
        refine ⟨S, hS, fun V α hα ↦ ?_⟩
        rcases hα with ⟨_, β, _, ⟨idx⟩, rfl⟩
        fin_cases idx
        let v : V ⟶ ⟨n + 1, φ⟩ := β ≫ pullbackRelSnd T exRep.2
        refine ⟨v ≫ SyntacticCoherentCat.subIncl φ ≫ SyntacticCoherentCat.projHom (Fin.last n), ?_⟩
        rw [ih]
        refine ⟨v, ?_⟩
        apply powCtx_hom_ext
        intro i
        let a' : Fin (n + 1) → (V ⟶ SyntacticCoherentCat.sortObj) :=
          Fin.snoc (fun j ↦ (β ≫ p₁) ≫ a j)
            (v ≫ SyntacticCoherentCat.subIncl φ ≫ SyntacticCoherentCat.projHom (Fin.last n))
        change (v ≫ SyntacticCoherentCat.subIncl φ) ≫ SyntacticCoherentCat.projHom i =
          tupleHom T a' ≫ SyntacticCoherentCat.projHom i
        rw [tupleHom_comp_projHom]
        refine Fin.lastCases ?_ ?_ i
        · simp [a', v]
        · intro j
          simp only [a', Fin.snoc_castSucc]
          have hcm := pullbackRel_comm T ru.2 exRep.2
          have hex_eq : SyntacticCoherentCat.mkHom exRep.1 exRep.2 =
              SyntacticCoherentCat.exProjHom φ := rfl
          rw [hex_eq] at hcm
          have hsub : SyntacticCoherentCat.subIncl (T := T) φ ≫
              SyntacticCoherentCat.projHom j.castSucc =
              SyntacticCoherentCat.exProjHom φ ≫ SyntacticCoherentCat.subIncl (.ex φ) ≫
                SyntacticCoherentCat.projHom j := by
            have h1 := congrArg (· ≫ SyntacticCoherentCat.projHom j)
              (SyntacticCoherentCat.subIncl_comp_substHom_castSucc (T := T) φ)
            simpa [Category.assoc, SyntacticCoherentCat.substHom_comp_projHom,
              SyntacticCoherentCat.termHom_var] using h1
          rw [Category.assoc]
          let aj : U ⟶ SyntacticCoherentCat.sortObj := a j
          have hru : SyntacticCoherentCat.mkHom ru.1 ru.2 = ⟦ru⟧ := rfl
          change (β ≫ pullbackRelSnd T exRep.2) ≫ SyntacticCoherentCat.subIncl φ ≫
            SyntacticCoherentCat.projHom j.castSucc = (β ≫ p₁) ≫ aj
          rw [hsub, Category.assoc, ← Category.assoc (pullbackRelSnd T exRep.2), ← hcm,
            Category.assoc, Category.assoc,
            ← Category.assoc (SyntacticCoherentCat.mkHom ru.1 ru.2), hru, hu,
            tupleHom_proj_generic]

/-- The universal generic sheaf model of a coherent theory `T` in
`Sheaf (syntacticCoherentTopology T) (Type (max u v))`. -/
@[expose] noncomputable def genericSheafTheoryInterp :
    SheafTheoryInterp.{u, v, max u v, max u v, max u v} (syntacticCoherentTopology T) T where
  toSheafStructure := genericSheafStructure T
  models_axiom s hs U a h := by
    rw [genericSheafStructure_forces_iff] at h ⊢
    rcases h with ⟨u, hu⟩
    refine ⟨u ≫ SyntacticCoherentCat.inclHom (.axiom_mem hs), ?_⟩
    rw [Category.assoc, SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_comp]
    exact hu

/-- The canonical generic tuple of sections of `genericSheafTheoryInterp T` over stage `⟨n, φ⟩`. -/
def genericTuple {n : ℕ} (φ : CoherentFormula L n) :
    Fin n → (genericSheafTheoryInterp T).carrier.obj.obj (op (⟨n, φ⟩ : SyntacticCoherentCat T)) :=
  fun i ↦ SyntacticCoherentCat.subIncl φ ≫ SyntacticCoherentCat.projHom i

private lemma tupleHom_genericTuple {n : ℕ} (φ : CoherentFormula L n) :
    tupleHom T (genericTuple T φ) = SyntacticCoherentCat.subIncl φ :=
  tupleHom_proj T (SyntacticCoherentCat.subIncl φ)

/-- In the universal generic sheaf model, a coherent sequent `φ ⊢_T ψ` is provable if and only if
stage `⟨n, φ⟩` forces `ψ` at the generic tuple. -/
theorem kripkeJoyal_sheafForcing_generic_iff {n : ℕ} {φ ψ : CoherentFormula L n} :
    CoherentProvable T φ ψ ↔
      (genericSheafTheoryInterp T).Forces (⟨n, φ⟩ : SyntacticCoherentCat T) ψ
        (genericTuple T φ) := by
  constructor
  · intro hp
    refine (genericSheafTheoryInterp T).sound hp ⟨n, φ⟩ (genericTuple T φ) ?_
    refine (genericSheafStructure_forces_iff T φ ⟨n, φ⟩ (genericTuple T φ)).mpr ⟨𝟙 _, ?_⟩
    rw [Category.id_comp, tupleHom_genericTuple]
  · intro h
    rcases (genericSheafStructure_forces_iff T ψ ⟨n, φ⟩ (genericTuple T φ)).mp h with ⟨u, hu⟩
    rw [tupleHom_genericTuple] at hu
    have hf_sub : IsFunctional T φ .top (SyntacticCoherentCat.termTupleFormula φ Term.var) :=
      SyntacticCoherentCat.isFunctional_termTupleFormula Term.var
        (by rw [CoherentFormula.subst_top]; exact .top_intro _)
    have hsub : SyntacticCoherentCat.subIncl (T := T) φ =
        SyntacticCoherentCat.mkHom (A := ⟨n, φ⟩) (B := SyntacticCoherentCat.powCtx n)
          (SyntacticCoherentCat.termTupleFormula φ Term.var) hf_sub := by
      rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_def]
      exact SyntacticCoherentCat.termTupleHom_eq_mkHom Term.var
        (by rw [CoherentFormula.subst_top]; exact .top_intro _)
    rw [hsub, SyntacticCoherentCat.subIncl_def] at hu
    have hfac := (SyntacticCoherentCat.inclHom_factors_iff hf_sub (.top_intro ψ)).mp ⟨u, hu⟩
    have hrel := CoherentProvable.relabel (CoherentFormula.joinVec id id) hfac
    have h1 : CoherentFormula.joinVec id id ∘ Fin.natAdd n = id := by
      funext i; exact CoherentFormula.joinVec_natAdd id id i
    rw [CoherentFormula.relabel_relabel, h1, CoherentFormula.relabel_id] at hrel
    refine .trans ?_ hrel
    rw [SyntacticCoherentCat.termTupleFormula_def, relabel_and, CoherentFormula.relabel_relabel]
    have h2 : CoherentFormula.joinVec id id ∘ Fin.castAdd n = id := by
      funext i; exact CoherentFormula.joinVec_castAdd id id i
    rw [h2, CoherentFormula.relabel_id]
    refine .and_intro (.refl _) ?_
    rw [eqVec_eq_bigAnd, CoherentFormula.relabel_bigAnd]
    refine CoherentProvable.bigAnd_intro fun i ↦ ?_
    rw [CoherentFormula.relabel_eq]
    simp only [Term.relabel, CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd,
      id_eq]
    exact CoherentProvable.eq_refl' _ _

/-- **Kripke–Joyal Sheaf Forcing Soundness and Completeness**:
a coherent sequent `φ ⊢_T ψ` is provable in `T` if and only if for every Grothendieck site
`(C, J)` and every sheaf `T`-model `M` in `Sheaf J (Type (max u v))`, Kripke–Joyal forcing
`U ⊩[M] φ(a)` entails `U ⊩[M] ψ(a)` at every stage `U : C` and tuple `a`. -/
theorem kripkeJoyal_sheafForcing_soundComplete {n : ℕ} {φ ψ : CoherentFormula L n} :
    CoherentProvable T φ ψ ↔
      ∀ (C : Type (max u v)) [Category.{max u v} C] (J : GrothendieckTopology C)
        (M : SheafTheoryInterp.{u, v, max u v, max u v, max u v} J T) (U : C)
        (a : Fin n → M.carrier.obj.obj (op U)),
        M.Forces U φ a → M.Forces U ψ a := by
  constructor
  · intro hp C _ J M U a h
    exact M.sound hp U a h
  · intro h
    rw [kripkeJoyal_sheafForcing_generic_iff]
    refine h (SyntacticCoherentCat T) (syntacticCoherentTopology T) (genericSheafTheoryInterp T)
      ⟨n, φ⟩ (genericTuple T φ) ?_
    refine (genericSheafStructure_forces_iff T φ ⟨n, φ⟩ (genericTuple T φ)).mpr ⟨𝟙 _, ?_⟩
    rw [Category.id_comp, tupleHom_genericTuple]

end GenericModel

/-- Non-vacuity witness: the empty coherent theory over the empty language has a non-degenerate
generic sheaf model validating Kripke–Joyal soundness and completeness. -/
example :
    CoherentProvable (∅ : CoherentTheory Language.empty)
      (.eq (.var (0 : Fin 2)) (.var 1)) (.eq (.var 1) (.var 0)) := by
  rw [kripkeJoyal_sheafForcing_soundComplete]
  intro C _ J M U a h
  exact h.symm

end PaperLib.Logic.KripkeJoyalGentzenBuchi

