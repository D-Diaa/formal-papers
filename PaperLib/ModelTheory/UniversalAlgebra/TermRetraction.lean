module

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.Algebra.Universal.ReesCongruence

import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Term.Substitution

/-!
# Term Retractions, Bounded-Depth Extensions, and Ideal Subdirect Decompositions

Idempotent endomorphism terms `p` on first-order structures (`IsIdempotentEndomorphismTermOn`),
their image substructures `hp.retractSubstructure` and retractions `hp.termRetractHom`, the
variety identity `HSP(p(M)) = {C ∈ HSP(M) | C ⊨ p(x) ≈ x}`, downward transfer of non-finite
basability from term retracts, upward finite-basis transfer for bounded-depth extensions in finite
binary signatures (`isFinitelyBased_of_bounded_depth_retract`) via term height, binary path
contexts (`BinPathContext`), shallow-term finitary bases, and forbidden non-ideal walks
(`ideal_bounded_depth_of_no_walk`), subdirect decomposition of ideal retractions via Rees
congruences (`IsIdealSubset`, `reesSubdirectEmbedding`, `classHSP_eq_pair_of_ideal_retract`), and
positive/negative witnesses over `binLanguage`.

## Main declarations

- `FirstOrder.Language.IsIdempotentEndomorphismTermOn`,
  `FirstOrder.Language.IsIdempotentEndomorphismTermOn.retractSubstructure`,
  `FirstOrder.Language.IsIdempotentEndomorphismTermOn.termRetractHom`,
  `FirstOrder.Language.classHSP_retract_eq`, `FirstOrder.Language.classHSP_retract_eq_ulift`,
  `FirstOrder.Language.not_isFinitelyBased_of_retract`: term retractions, image varieties, and
  downward transfer of non-finite basability.
- `FirstOrder.Language.Term.height`, `FirstOrder.Language.Term.card_varFinset_le_two_pow`,
  `FirstOrder.Language.BinPathContext`, `FirstOrder.Language.shallowTerms`,
  `FirstOrder.Language.isFinitelyBased_of_bounded_depth_retract`,
  `FirstOrder.Language.ideal_bounded_depth_of_no_walk`,
  `FirstOrder.Language.isFinitelyBased_of_inflation_retract`: bounded-depth extensions in finite
  binary signatures and upward finite-basis transfer.
- `FirstOrder.Language.IsIdealSubset`,
  `FirstOrder.Language.IsIdealSubset.isUnaryPolyOp_reesCongruenceRel`,
  `FirstOrder.Language.reesSubdirectEmbedding`,
  `FirstOrder.Language.reesSubdirectPiEmbedding`,
  `FirstOrder.Language.isSubdirect_reesSubdirectEmbedding`,
  `FirstOrder.Language.finEqTheory_eq_inter_of_ideal_retract`,
  `FirstOrder.Language.classHSP_eq_pair_of_ideal_retract`,
  `FirstOrder.Language.classHSP_eq_pair_of_ideal_retract_ulift`: ideal retractions and Rees
  subdirect decomposition.
- `FirstOrder.Language.boolAndBasis`, `FirstOrder.Language.isFinitelyBased_boolAnd`,
  `FirstOrder.Language.exists_ideal_retract_finitelyBased_binLanguage`,
  `FirstOrder.Language.not_isIdealSubset_boolXor`,
  `FirstOrder.Language.exists_not_isIdempotentEndomorphismTermOn`: domain-authentic positive and
  negative witnesses.
-/

public section

universe u v w w'

open FirstOrder
open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Term Retractions and Downward Transfer of Non-Finite Basability -/

section TermRetracts

/-- A unary term `p : L.Term (Fin 1)` defines an *idempotent endomorphism term* on an
`L`-structure `M` if `x ↦ p.realize ![x]` commutes with all fundamental operations of `L` and is
idempotent. -/
def IsIdempotentEndomorphismTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 1)) : Prop :=
  (∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M),
    p.realize ![Structure.funMap f x] = Structure.funMap f (fun i ↦ p.realize ![x i])) ∧
    (∀ x : M, p.realize ![(p.realize ![x])] = p.realize ![x])

/-- Definitional equality for `IsIdempotentEndomorphismTermOn`. -/
theorem isIdempotentEndomorphismTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 1)) :
    IsIdempotentEndomorphismTermOn L M p =
      ((∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M),
        p.realize ![Structure.funMap f x] = Structure.funMap f (fun i ↦ p.realize ![x i])) ∧
        (∀ x : M, p.realize ![(p.realize ![x])] = p.realize ![x])) := by
  rfl

/-- Characterization of `IsIdempotentEndomorphismTermOn`. -/
@[simp, grind =] theorem isIdempotentEndomorphismTermOn_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p : L.Term (Fin 1)} :
    IsIdempotentEndomorphismTermOn L M p ↔
      (∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M),
        p.realize ![Structure.funMap f x] = Structure.funMap f (fun i ↦ p.realize ![x i])) ∧
        (∀ x : M, p.realize ![(p.realize ![x])] = p.realize ![x]) := by
  rfl

namespace IsIdempotentEndomorphismTermOn

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {p : L.Term (Fin 1)}

/-- The unary term operation `x ↦ p.realize ![x]` commutes with every fundamental operation. -/
theorem map_fun_realize (hp : IsIdempotentEndomorphismTermOn L M p) {n : ℕ} (f : L.Functions n)
    (x : Fin n → M) :
    p.realize ![Structure.funMap f x] = Structure.funMap f (fun i ↦ p.realize ![x i]) :=
  hp.1 f x

/-- The unary term operation `x ↦ p.realize ![x]` is idempotent on `M`. -/
theorem realize_idem (hp : IsIdempotentEndomorphismTermOn L M p) (x : M) :
    p.realize ![(p.realize ![x])] = p.realize ![x] :=
  hp.2 x

/-- The unary term operation `x ↦ p.realize ![x]` commutes with arbitrary `L`-term realization. -/
theorem realize_term_comm (hp : IsIdempotentEndomorphismTermOn L M p) {α : Type*} (t : L.Term α)
    (v : α → M) :
    p.realize ![t.realize v] = t.realize (fun a ↦ p.realize ![v a]) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rw [Term.realize_func, hp.map_fun_realize, Term.realize_func]
    exact congrArg (Structure.funMap f) (funext ih)

/-- `IsIdempotentEndomorphismTermOn` transports across an `L`-isomorphism `e : M ≃[L] N`. -/
theorem of_langEquiv {N : Type w'} [L.Structure N] (e : M ≃[L] N)
    (hp : IsIdempotentEndomorphismTermOn L M p) : IsIdempotentEndomorphismTermOn L N p := by
  have he : ∀ (t : L.Term (Fin 1)) (z : N),
      e.symm (t.realize ![z]) = t.realize ![e.symm z] := fun t z ↦ by
    have hc : e.symm ∘ ![z] = ![e.symm z] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [← HomClass.realize_term e.symm, hc]
  refine ⟨fun {n} f x ↦ e.symm.injective ?_, fun y ↦ e.symm.injective ?_⟩
  · have hc : e.symm ∘ (fun i : Fin n ↦ p.realize ![x i]) =
        fun i : Fin n ↦ p.realize ![e.symm (x i)] := funext fun i ↦ he p (x i)
    rw [he p (Structure.funMap f x), e.symm.map_fun, hp.map_fun_realize, e.symm.map_fun, hc]
    rfl
  · rw [he p (p.realize ![y]), he p y, hp.realize_idem]

/-- `IsIdempotentEndomorphismTermOn` lifts to `ULift.{w'} M`. -/
theorem toULift (hp : IsIdempotentEndomorphismTermOn L M p) :
    IsIdempotentEndomorphismTermOn L (ULift.{w'} M) p :=
  hp.of_langEquiv (Equiv.ulift L M).symm

/-- The image `Set.range (fun x ↦ p.realize ![x])` is a subuniverse of `M`. -/
theorem isSubuniverse_range (hp : IsIdempotentEndomorphismTermOn L M p) :
    IsSubuniverse L M (Set.range fun x : M ↦ p.realize ![x]) := by
  rw [isSubuniverse_iff]
  intro n f x hx
  choose y hy using hx
  refine ⟨Structure.funMap f y, ?_⟩
  dsimp only
  rw [hp.map_fun_realize]
  exact congrArg (Structure.funMap f) (funext hy)

/-- The image retractSubstructure `p(M) ≤ M` of an idempotent endomorphism term `p`. -/
def retractSubstructure (hp : IsIdempotentEndomorphismTermOn L M p) : L.Substructure M :=
  hp.isSubuniverse_range.substructure

/-- Coercing `hp.retractSubstructure` to `Set M` yields `Set.range (fun x ↦ p.realize ![x])`. -/
@[simp] theorem coe_retractSubstructure (hp : IsIdempotentEndomorphismTermOn L M p) :
    (hp.retractSubstructure : Set M) = Set.range fun x : M ↦ p.realize ![x] :=
  hp.isSubuniverse_range.coe_substructure

/-- Membership in `hp.retractSubstructure` characterizes the image of `x ↦ p.realize ![x]`. -/
@[simp] theorem mem_retractSubstructure_iff (hp : IsIdempotentEndomorphismTermOn L M p) {y : M} :
    y ∈ hp.retractSubstructure ↔ ∃ x : M, p.realize ![x] = y := by
  rw [← SetLike.mem_coe, hp.coe_retractSubstructure, Set.mem_range]

/-- Elements of `hp.retractSubstructure` are fixed by `x ↦ p.realize ![x]`. -/
theorem realize_coe_retractSubstructure (hp : IsIdempotentEndomorphismTermOn L M p)
    (y : hp.retractSubstructure) : p.realize ![(y : M)] = y := by
  obtain ⟨x, hx⟩ := hp.mem_retractSubstructure_iff.mp y.2
  rw [← hx, hp.realize_idem]

/-- In an algebraic language, an idempotent endomorphism term induces a retraction homomorphism
`M →[L] hp.retractSubstructure`. -/
def termRetractHom [L.IsAlgebraic] (hp : IsIdempotentEndomorphismTermOn L M p) :
    M →[L] hp.retractSubstructure where
  toFun x := ⟨p.realize ![x], hp.mem_retractSubstructure_iff.mpr ⟨x, rfl⟩⟩
  map_fun' f x := Subtype.ext (hp.map_fun_realize f x)
  map_rel' r := isEmptyElim r

/-- Definitional unfolding of `termRetractHom`. -/
theorem termRetractHom_def [L.IsAlgebraic] (hp : IsIdempotentEndomorphismTermOn L M p) (x : M) :
    (hp.termRetractHom x : M) = p.realize ![x] := by
  rfl

/-- Coercing `hp.termRetractHom x` back to `M` yields `p.realize ![x]`. -/
@[simp, grind =] theorem coe_termRetractHom [L.IsAlgebraic]
    (hp : IsIdempotentEndomorphismTermOn L M p) (x : M) :
    (hp.termRetractHom x : M) = p.realize ![x] := by
  rfl

/-- `hp.termRetractHom` acts as the identity on `hp.retractSubstructure`. -/
@[simp] theorem termRetractHom_coe [L.IsAlgebraic] (hp : IsIdempotentEndomorphismTermOn L M p)
    (y : hp.retractSubstructure) : hp.termRetractHom (y : M) = y :=
  Subtype.ext (hp.realize_coe_retractSubstructure y)

/-- The retraction homomorphism `hp.termRetractHom` onto `hp.retractSubstructure` is surjective. -/
theorem termRetractHom_surjective [L.IsAlgebraic] (hp : IsIdempotentEndomorphismTermOn L M p) :
    Function.Surjective hp.termRetractHom :=
  fun y ↦ ⟨y, hp.termRetractHom_coe y⟩

end IsIdempotentEndomorphismTermOn

private lemma subst_var_zero_eq_self {L : Language.{u, v}} (p : L.Term (Fin 1)) :
    (p.subst fun _ : Fin 1 ↦ Term.var (0 : Fin 1)) = p := by
  have h : (fun _ : Fin 1 ↦ (Term.var (0 : Fin 1) : L.Term (Fin 1))) = Term.var :=
    funext fun i ↦ by rw [Fin.eq_zero i]
  rw [h, Term.subst_var]

private lemma realize_subst_var_zero_eq {L : Language.{u, v}} {C : Type*} [L.Structure C]
    (p : L.Term (Fin 1)) (v : Fin 1 → C) :
    (p.subst fun _ ↦ Term.var (0 : Fin 1)).realize v = p.realize ![v 0] := by
  rw [subst_var_zero_eq_self]
  exact congrArg p.realize (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)

private lemma substructure_satisfies_retract_eq {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p : L.Term (Fin 1)} (hp : IsIdempotentEndomorphismTermOn L M p) :
    SatisfiesEquation hp.retractSubstructure (p.subst fun _ ↦ Term.var (0 : Fin 1))
      (Term.var (0 : Fin 1)) := by
  intro v
  apply Subtype.ext
  change hp.retractSubstructure.subtype.toHom
      ((p.subst fun _ ↦ Term.var (0 : Fin 1)).realize v) =
    hp.retractSubstructure.subtype.toHom ((Term.var (0 : Fin 1)).realize v)
  rw [← HomClass.realize_term hp.retractSubstructure.subtype.toHom,
    ← HomClass.realize_term hp.retractSubstructure.subtype.toHom,
    realize_subst_var_zero_eq, Term.realize_var]
  exact hp.realize_coe_retractSubstructure (v 0)

/-- The variety generated by the term-retraction image `hp.retractSubstructure` consists exactly
of the algebras in `HSP(M)` satisfying `p(x) ≈ x`. -/
theorem classHSP_retract_eq {L : Language.{u, v}} [L.IsAlgebraic] {M : Type (max u w)}
    [L.Structure M] {p : L.Term (Fin 1)} (hp : IsIdempotentEndomorphismTermOn L M p) :
    classHSP ({Bundled.of (c := L.Structure) (hp.retractSubstructure : Type (max u w))} :
        Set (Bundled.{max u w} L.Structure)) =
      {C ∈ classHSP ({Bundled.of (c := L.Structure) M} :
          Set (Bundled.{max u w} L.Structure)) |
        SatisfiesEquation C (p.subst fun _ ↦ Term.var (0 : Fin 1)) (Term.var (0 : Fin 1))} := by
  ext C
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hC ↦ ⟨?_, ?_⟩, fun ⟨hCM, hCp⟩ ↦ ?_⟩
  · have hsub : Bundled.of (c := L.Structure) (hp.retractSubstructure : Type (max u w)) ∈
        classHSP ({Bundled.of (c := L.Structure) M} :
          Set (Bundled.{max u w} L.Structure)) :=
      subset_classH _
        ⟨Bundled.of (c := L.Structure) M, subset_classP _ (Set.mem_singleton _),
          ⟨hp.retractSubstructure.subtype⟩⟩
    exact (classHSP_idem ({Bundled.of (c := L.Structure) M} :
        Set (Bundled.{max u w} L.Structure))) ▸
      classHSP_mono (Set.singleton_subset_iff.mpr hsub) hC
  · have hmod := classHSP_subset_modelsFinEquations_finEquationalTheory _ hC
    exact (mem_modelsFinEquations_iff.mp hmod)
      ⟨1, p.subst fun _ ↦ Term.var (0 : Fin 1), Term.var (0 : Fin 1)⟩
      (fun _ hA ↦ by cases hA; exact substructure_satisfies_retract_eq hp)
  · rw [← modelsFinEquations_finEquationalTheory_eq_classHSP, mem_modelsFinEquations_iff]
    rintro ⟨n, s, t⟩ hst
    have hB : SatisfiesEquation hp.retractSubstructure s t := hst _ (Set.mem_singleton _)
    let σ : Fin n → L.Term (Fin n) := fun a ↦ p.relabel fun _ ↦ a
    have hM : (⟨n, s.subst σ, t.subst σ⟩ : L.FinEquation) ∈
        finEquationalTheory
          ({Bundled.of (c := L.Structure) M} : Set (Bundled.{max u w} L.Structure)) := by
      intro _ hA; cases hA
      rw [satisfiesEquation_iff]; intro v
      rw [Term.realize_subst, Term.realize_subst]
      have hσ : ∀ a : Fin n, (σ a).realize v = (hp.termRetractHom (v a) : M) := fun a ↦ by
        simp only [σ, Term.realize_relabel, IsIdempotentEndomorphismTermOn.coe_termRetractHom]
        exact congrArg p.realize (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
      simp_rw [hσ]
      change s.realize (hp.retractSubstructure.subtype.toHom ∘ (hp.termRetractHom ∘ v)) =
        t.realize (hp.retractSubstructure.subtype.toHom ∘ (hp.termRetractHom ∘ v))
      rw [HomClass.realize_term hp.retractSubstructure.subtype.toHom,
        HomClass.realize_term hp.retractSubstructure.subtype.toHom]
      exact congrArg Subtype.val (hB (hp.termRetractHom ∘ v))
    have hCmod := (mem_modelsFinEquations_iff.mp
      (classHSP_subset_modelsFinEquations_finEquationalTheory _ hCM)) _ hM
    rw [satisfiesEquation_iff] at hCmod ⊢; intro v
    have hv : ∀ a : Fin n, (σ a).realize v = v a := fun a ↦ by
      simp only [σ, Term.realize_relabel]
      have hsat := hCp (fun _ ↦ v a)
      rw [realize_subst_var_zero_eq, Term.realize_var] at hsat
      exact (congrArg p.realize (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)).trans hsat
    have hC' := hCmod v
    rwa [Term.realize_subst, Term.realize_subst, funext hv] at hC'

private noncomputable def uliftSubstructureEquiv {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p : L.Term (Fin 1)} (hp : IsIdempotentEndomorphismTermOn L M p) :
    ULift.{w'} hp.retractSubstructure ≃[L] (hp.toULift.{u, v, w, w'}).retractSubstructure where
  toFun y := ⟨ULift.up (y.down : M), by
    obtain ⟨x, hx⟩ := hp.mem_retractSubstructure_iff.mp y.down.2
    refine (hp.toULift.{u, v, w, w'}).mem_retractSubstructure_iff.mpr ⟨ULift.up x, ?_⟩
    have hc : ![ULift.up x] = (Equiv.ulift L M).symm ∘ ![x] :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [hc, HomClass.realize_term (Equiv.ulift L M).symm]
    exact congrArg ULift.up hx⟩
  invFun z := ULift.up ⟨z.1.down, by
    obtain ⟨⟨x⟩, hx⟩ := (hp.toULift.{u, v, w, w'}).mem_retractSubstructure_iff.mp z.2
    refine hp.mem_retractSubstructure_iff.mpr ⟨x, ?_⟩
    have hc : ![ULift.up x] = (Equiv.ulift L M).symm ∘ ![x] :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [hc, HomClass.realize_term (Equiv.ulift L M).symm] at hx
    exact congrArg ULift.down hx⟩
  left_inv y := by rcases y with ⟨⟨_, _⟩⟩; rfl
  right_inv z := by rcases z with ⟨⟨_⟩, _⟩; rfl
  map_fun' f x := Subtype.ext (congrArg ULift.up rfl)
  map_rel' r x := by
    change Structure.RelMap r (fun i ↦ ((x i).down : M)) ↔
      Structure.RelMap r (fun i ↦ ULift.up.{w'} ((x i).down : M))
    rw [ulift_relMap]
    rfl

private lemma classHSP_singleton_eq_of_equiv {L : Language.{u, v}}
    {A B : Type w} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    classHSP ({Bundled.of (c := L.Structure) A} : Set (Bundled.{w} L.Structure)) =
      classHSP ({Bundled.of (c := L.Structure) B} : Set (Bundled.{w} L.Structure)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← classHSP_idem ({Bundled.of (c := L.Structure) B} : Set (Bundled.{w} L.Structure))]
    exact classHSP_mono (Set.singleton_subset_iff.mpr
      (mem_classHSP_of_equiv (subset_classHSP _ (Set.mem_singleton _)) e.symm))
  · rw [← classHSP_idem ({Bundled.of (c := L.Structure) A} : Set (Bundled.{w} L.Structure))]
    exact classHSP_mono (Set.singleton_subset_iff.mpr
      (mem_classHSP_of_equiv (subset_classHSP _ (Set.mem_singleton _)) e))

/-- Universe-lifted version of `classHSP_retract_eq` for an `L`-structure `M : Type w` in any
universe. -/
theorem classHSP_retract_eq_ulift {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] {p : L.Term (Fin 1)} (hp : IsIdempotentEndomorphismTermOn L M p) :
    classHSP ({Bundled.of (c := L.Structure) (ULift.{u} hp.retractSubstructure)} :
        Set (Bundled.{max u w} L.Structure)) =
      {C ∈ classHSP ({Bundled.of (c := L.Structure) (ULift.{u} M)} :
          Set (Bundled.{max u w} L.Structure)) |
        SatisfiesEquation C (p.subst fun _ ↦ Term.var (0 : Fin 1)) (Term.var (0 : Fin 1))} := by
  rw [classHSP_singleton_eq_of_equiv (uliftSubstructureEquiv.{u, v, w, u} hp)]
  exact classHSP_retract_eq (hp.toULift.{u, v, w, u})

/-- Downward transfer: if `hp.retractSubstructure` is not finitely based, then neither is `M`. -/
theorem not_isFinitelyBased_of_retract {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] {p : L.Term (Fin 1)} (hp : IsIdempotentEndomorphismTermOn L M p)
    (hnot : ¬ IsFinitelyBased L hp.retractSubstructure) : ¬ IsFinitelyBased L M := by
  classical
  intro hM
  apply hnot
  obtain ⟨F, hF⟩ := (isFinitelyBased_ulift_iff.{u, v, w, u} M).mpr hM
  let eqP : L.FinEquation := ⟨1, p.subst fun _ ↦ Term.var (0 : Fin 1), Term.var (0 : Fin 1)⟩
  let F' : Finset L.FinEquation := insert eqP F
  have hmod : modelsFinEquations.{u, v, max u w} (F' : Set L.FinEquation) =
      classHSP ({Bundled.of (c := L.Structure) (ULift.{u} hp.retractSubstructure)} :
        Set (Bundled.{max u w} L.Structure)) := by
    rw [classHSP_retract_eq_ulift hp]
    ext C
    simp only [mem_modelsFinEquations_iff, Finset.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hC ↦ ⟨?_, hC eqP (Finset.mem_insert_self eqP F)⟩, fun ⟨hCM, hCp⟩ e he ↦ ?_⟩
    · rw [← modelsFinEquations_finEquationalTheory_eq_classHSP, mem_modelsFinEquations_iff]
      intro e he
      rw [← finEqTheory_eq_finEquationalTheory_singleton] at he
      exact (hF.2 e he).sound fun d hd ↦
        hC d (Finset.mem_insert_of_mem (Finset.mem_coe.mp hd))
    · simp only [F', Finset.mem_insert] at he
      rcases he with rfl | heF
      · exact hCp
      · have hCmod := classHSP_subset_modelsFinEquations_finEquationalTheory _ hCM
        exact (mem_modelsFinEquations_iff.mp hCmod) e
          ((finEqTheory_eq_finEquationalTheory_singleton (ULift.{u} M)).subset
            (hF.1 (Finset.mem_coe.mpr heF)))
  have hbasis := (isBasisFor_finEquationalTheory_iff_eq_classHSP (L := L)
    (K := {Bundled.of (c := L.Structure) (ULift.{u} hp.retractSubstructure)})
    (E := (F' : Set L.FinEquation))).mpr hmod
  rw [← finEqTheory_eq_finEquationalTheory_singleton] at hbasis
  exact (isFinitelyBased_ulift_iff.{u, v, w, u} hp.retractSubstructure).mp ⟨F', hbasis⟩

end TermRetracts

/-! ### Bounded-Depth Extensions in Finite Binary Signatures -/

section BoundedDepthExtensions

/-- Height (depth) of a first-order term: variables have height `0`, and `func f ts` has height
`1 + sup_i (ts i).height`. -/
def Term.height {L : Language.{u, v}} {α : Type*} : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => (Finset.univ.sup fun i ↦ (ts i).height) + 1

/-- Definitional unfolding of `Term.height`. -/
theorem Term.height_def {L : Language.{u, v}} {α : Type*} (t : L.Term α) :
    t.height = match t with
      | .var _ => 0
      | .func _ ts => (Finset.univ.sup fun i ↦ (ts i).height) + 1 := by
  cases t <;> rfl

/-- Variables have term height `0`. -/
@[simp, grind =] theorem Term.height_var {L : Language.{u, v}} {α : Type*} (a : α) :
    (Term.var a : L.Term α).height = 0 := by
  rfl

/-- Function application increases the maximum child height by `1`. -/
@[simp, grind =] theorem Term.height_func {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    (Term.func f ts).height = (Finset.univ.sup fun i ↦ (ts i).height) + 1 := by
  rfl

/-- Variable relabelling preserves term height. -/
@[simp] theorem Term.height_relabel {L : Language.{u, v}} {α β : Type*} (t : L.Term α)
    (g : α → β) : (t.relabel g).height = t.height := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Term.relabel, Term.height_func, ih]

/-- Variable restriction preserves term height. -/
@[simp] theorem Term.height_restrictVar {L : Language.{u, v}} {α β : Type*} [DecidableEq α]
    (t : L.Term α) (f : t.varFinset → β) : (t.restrictVar f).height = t.height := by
  induction t with
  | var _ => rfl
  | func g ts ih =>
    simp only [Term.restrictVar, Term.height_func]
    congr 1
    exact Finset.sup_congr rfl fun i _ ↦ ih i _

private lemma sup_univ_fin2 {f : Fin 2 → ℕ} : Finset.univ.sup f = max (f 0) (f 1) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hu, Finset.sup_insert, Finset.sup_singleton]

private lemma binLanguage_ne_two_empty : ∀ n, n ≠ 2 → IsEmpty (binLanguage.Functions n)
  | 2, hn => absurd rfl hn
  | 0, _ | 1, _ | _ + 3, _ => inferInstanceAs (IsEmpty Empty)

/-- In a purely binary signature, every term contains at least one variable. -/
theorem Term.varFinset_nonempty {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) {α : Type*} [DecidableEq α] (t : L.Term α) :
    t.varFinset.Nonempty := by
  induction t with
  | var a => exact ⟨a, by simp⟩
  | @func n f ts ih =>
    by_cases hn : n = 2
    · subst hn
      exact (ih 0).mono (Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset)
        (Finset.mem_univ (0 : Fin 2)))
    · exact (hbin n hn).elim f

/-- In a purely binary signature, a term of height at most `d` has at most `2 ^ d` distinct
variables. -/
theorem Term.card_varFinset_le_two_pow {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) {α : Type*} [DecidableEq α]
    {t : L.Term α} {d : ℕ} (ht : t.height ≤ d) : t.varFinset.card ≤ 2 ^ d := by
  induction t generalizing d with
  | var _ => simp [Nat.one_le_two_pow]
  | @func n f ts ih =>
    by_cases hn : n = 2
    · subst hn
      rw [Term.height_func] at ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hle : ∀ i : Fin 2, (ts i).height ≤ k := fun i ↦
        le_trans (Finset.le_sup (f := fun j ↦ (ts j).height) (Finset.mem_univ i)) (by omega)
      have hvar : (Term.func f ts).varFinset = (ts 0).varFinset ∪ (ts 1).varFinset := by
        ext a; simp [Fin.exists_fin_two]
      rw [hvar, Nat.pow_succ']
      have h0 := ih 0 (hle 0)
      have h1 := ih 1 (hle 1)
      exact (Finset.card_union_le _ _).trans (by omega)
    · exact (hbin n hn).elim f

/-- In a purely binary signature, for `1 ≤ d`, a term of height strictly less than `d` has at most
`2 ^ (d - 1)` distinct variables. -/
theorem Term.card_varFinset_le_two_pow_sub_one {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) {α : Type*} [DecidableEq α]
    {t : L.Term α} {d : ℕ} (hd : 1 ≤ d) (ht : t.height < d) :
    t.varFinset.card ≤ 2 ^ (d - 1) :=
  Term.card_varFinset_le_two_pow hbin (by omega)

/-- A binary root-to-leaf path context of depth `d`, recording at each step a binary operation
symbol and whether the distinguished path enters the right child (`true`) or left child
(`false`). -/
abbrev BinPathContext (L : Language.{u, v}) (d : ℕ) : Type u :=
  Fin d → L.Functions 2 × Bool

namespace BinPathContext

/-- Truncate the outermost step of a depth-`(d + 1)` binary path context. -/
@[expose] def ctxInit {L : Language.{u, v}} {d : ℕ} (C : BinPathContext L (d + 1)) :
    BinPathContext L d :=
  Fin.init C

/-- Definitional unfolding of `BinPathContext.ctxInit`. -/
theorem ctxInit_def {L : Language.{u, v}} {d : ℕ} (C : BinPathContext L (d + 1)) :
    C.ctxInit = Fin.init C := rfl

/-- Evaluation of `BinPathContext.ctxInit` at an index `i : Fin d`. -/
@[simp] theorem ctxInit_apply {L : Language.{u, v}} {d : ℕ} (C : BinPathContext L (d + 1))
    (i : Fin d) : C.ctxInit i = C i.castSucc := rfl

/-- Syntactic term over `Fin (d + 1)` realized by a depth-`d` binary path context, with endpoint
variable `0` and distinct sibling leaves `1, …, d`. -/
@[expose] def toBinTerm {L : Language.{u, v}} : ∀ {d : ℕ}, BinPathContext L d → L.Term (Fin (d + 1))
  | 0, _ => Term.var 0
  | d + 1, C =>
    let sub := (BinPathContext.ctxInit C).toBinTerm.relabel Fin.castSucc
    let sib : L.Term (Fin (d + 2)) := Term.var (Fin.last (d + 1))
    if (C (Fin.last d)).2 then Term.func (C (Fin.last d)).1 ![sib, sub]
    else Term.func (C (Fin.last d)).1 ![sub, sib]

/-- A depth-`d` binary path context `C` produces a term of exact height `d`. -/
@[simp] theorem height_toBinTerm {L : Language.{u, v}} :
    ∀ {d : ℕ} (C : BinPathContext L d), C.toBinTerm.height = d
  | 0, _ => rfl
  | d + 1, C => by
    have ih := height_toBinTerm (BinPathContext.ctxInit C)
    dsimp only [toBinTerm]
    split_ifs <;> simp [sup_univ_fin2, ih]

end BinPathContext

/-- Every term `t` of height at least `d` in a binary signature factors as `C.toBinTerm.subst σ`
for some depth-`d` binary path context `C` and variable-to-term map `σ`. -/
theorem exists_binPathContext_of_le_height {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) {α : Type*} :
    ∀ {d : ℕ} (t : L.Term α), d ≤ t.height →
      ∃ (C : BinPathContext L d) (σ : Fin (d + 1) → L.Term α), C.toBinTerm.subst σ = t
  | 0, t, _ => ⟨Fin.elim0, fun _ ↦ t, rfl⟩
  | d + 1, t, ht => by
    cases t with
    | var a => simp at ht
    | @func n f ts =>
      by_cases hn : n = 2
      · subst hn
        rw [Term.height_func] at ht
        have hsup : d ≤ Finset.univ.sup fun i ↦ (ts i).height := by omega
        have hmax : d ≤ (ts 0).height ∨ d ≤ (ts 1).height := by
          have hs : (Finset.univ.sup fun i : Fin 2 ↦ (ts i).height) =
              max (ts 0).height (ts 1).height := sup_univ_fin2
          rw [hs, le_max_iff] at hsup
          exact hsup
        rcases hmax with h0 | h1
        · obtain ⟨C₀, σ₀, hC₀⟩ := exists_binPathContext_of_le_height hbin (ts 0) h0
          let C : BinPathContext L (d + 1) := Fin.snoc C₀ (f, false)
          let σ : Fin (d + 2) → L.Term α := Fin.snoc σ₀ (ts 1)
          have hinit : BinPathContext.ctxInit C = C₀ := Fin.init_snoc _ _
          refine ⟨C, σ, ?_⟩
          dsimp only [BinPathContext.toBinTerm]
          have hgr : (C (Fin.last d)).2 = false := by simp [C]
          have hop : (C (Fin.last d)).1 = f := by simp [C]
          rw [hgr, hop, hinit]
          simp only [Bool.false_eq_true, ↓reduceIte, Term.subst]
          congr 1; funext i
          match i with
          | 0 =>
            change (C₀.toBinTerm.relabel Fin.castSucc).subst σ = ts 0
            rw [Term.subst_relabel]
            have hcomp : σ ∘ Fin.castSucc = σ₀ := funext fun j ↦ by simp [σ]
            rw [hcomp, hC₀]
          | 1 =>
            change (Term.var (Fin.last (d + 1))).subst σ = ts 1
            simp [σ]
        · obtain ⟨C₀, σ₀, hC₀⟩ := exists_binPathContext_of_le_height hbin (ts 1) h1
          let C : BinPathContext L (d + 1) := Fin.snoc C₀ (f, true)
          let σ : Fin (d + 2) → L.Term α := Fin.snoc σ₀ (ts 0)
          have hinit : BinPathContext.ctxInit C = C₀ := Fin.init_snoc _ _
          refine ⟨C, σ, ?_⟩
          dsimp only [BinPathContext.toBinTerm]
          have hgr : (C (Fin.last d)).2 = true := by simp [C]
          have hop : (C (Fin.last d)).1 = f := by simp [C]
          rw [hgr, hop, hinit]
          simp only [↓reduceIte, Term.subst]
          congr 1; funext i
          match i with
          | 0 =>
            change (Term.var (Fin.last (d + 1))).subst σ = ts 0
            simp [σ]
          | 1 =>
            change (C₀.toBinTerm.relabel Fin.castSucc).subst σ = ts 1
            rw [Term.subst_relabel]
            have hcomp : σ ∘ Fin.castSucc = σ₀ := funext fun j ↦ by simp [σ]
            rw [hcomp, hC₀]
      · exact (hbin n hn).elim f

private noncomputable def termsOfHeightLe (L : Language.{u, v}) [Fintype (L.Functions 2)]
    (k : ℕ) : ℕ → Finset (L.Term (Fin k))
  | 0 => by classical exact Finset.univ.image Term.var
  | h + 1 => by
    classical
    let prev := termsOfHeightLe L k h
    exact prev ∪ (Finset.univ : Finset (L.Functions 2)).biUnion fun f ↦
      prev.biUnion fun t₁ ↦ prev.image fun t₂ ↦ Term.func f ![t₁, t₂]

private lemma mem_termsOfHeightLe_iff {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) [Fintype (L.Functions 2)] {k : ℕ} :
    ∀ (h : ℕ) (t : L.Term (Fin k)), t ∈ termsOfHeightLe L k h ↔ t.height ≤ h
  | 0, t => by
    classical
    cases t with
    | var a => simp [termsOfHeightLe]
    | func f ts =>
      simp only [termsOfHeightLe, Finset.mem_image, Finset.mem_univ, true_and, Term.height_func]
      constructor
      · rintro ⟨_, ha⟩; exact nomatch ha
      · intro h; exact absurd h (Nat.not_succ_le_zero _)
  | h + 1, t => by
    classical
    simp only [termsOfHeightLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and]
    rw [mem_termsOfHeightLe_iff hbin h t]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · rcases ht with hle | ⟨f, t₁, ht₁, t₂, ht₂, rfl⟩
      · omega
      · rw [Term.height_func, sup_univ_fin2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mem_termsOfHeightLe_iff hbin h t₁] at ht₁
        rw [mem_termsOfHeightLe_iff hbin h t₂] at ht₂
        omega
    · cases t with
      | var a => left; simp
      | @func n f ts =>
        by_cases hn : n = 2
        · subst hn; right; rw [Term.height_func] at ht
          have h0 : (ts 0).height ≤ h := by
            have := Finset.le_sup (f := fun i : Fin 2 ↦ (ts i).height) (Finset.mem_univ 0); omega
          have h1 : (ts 1).height ≤ h := by
            have := Finset.le_sup (f := fun i : Fin 2 ↦ (ts i).height) (Finset.mem_univ 1); omega
          refine ⟨f, ts 0, (mem_termsOfHeightLe_iff hbin h (ts 0)).mpr h0,
            ts 1, (mem_termsOfHeightLe_iff hbin h (ts 1)).mpr h1, ?_⟩
          congr 1; ext i; fin_cases i <;> rfl
        · exact (hbin n hn).elim f

/-- Finite set of all `k`-variable `L`-terms of height strictly less than `d` in a finite binary
signature. -/
noncomputable def shallowTerms (L : Language.{u, v}) [Fintype (L.Functions 2)]
    (k d : ℕ) : Finset (L.Term (Fin k)) :=
  match d with
  | 0 => ∅
  | m + 1 => termsOfHeightLe L k m

/-- Membership in `shallowTerms L k d` characterizes terms of height `< d`. -/
theorem mem_shallowTerms_iff {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) [Fintype (L.Functions 2)]
    {k d : ℕ} {t : L.Term (Fin k)} :
    t ∈ shallowTerms L k d ↔ t.height < d := by
  cases d with
  | zero => simp [shallowTerms]
  | succ m =>
    simp only [shallowTerms]
    rw [mem_termsOfHeightLe_iff hbin m t, Nat.lt_succ_iff]

private lemma realize_eq_of_eqOn_varFinset {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} [DecidableEq α] (t : L.Term α) {v₁ v₂ : α → M}
    (hv : ∀ a ∈ t.varFinset, v₁ a = v₂ a) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var a => exact hv a (Finset.mem_singleton_self a)
  | func f ts ih =>
    simp only [Term.realize_func]
    refine congrArg (Structure.funMap f) (funext fun i ↦ ih i fun a ha ↦ hv a ?_)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩

private lemma exists_retract_fin_of_card_le {n k : ℕ} (hk : 0 < k) {S : Finset (Fin n)}
    (hSne : S.Nonempty) (hSc : S.card ≤ k) :
    ∃ (g : Fin n → Fin k) (h : Fin k → Fin n), ∀ a ∈ S, h (g a) = a := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let g : Fin n → Fin k := fun a ↦
    if ha : a ∈ S then Fin.castLE hSc (e ⟨a, ha⟩) else ⟨0, hk⟩
  let h : Fin k → Fin n := fun y ↦
    if hy : y.1 < S.card then (e.symm ⟨y.1, hy⟩).1 else hSne.choose
  refine ⟨g, h, fun a ha ↦ ?_⟩
  have hga : (g a).1 = (e ⟨a, ha⟩).1 := by simp [g, ha]
  have hlt : (g a).1 < S.card := by rw [hga]; exact (e ⟨a, ha⟩).2
  dsimp only [h]
  split_ifs
  have heq : (⟨(g a).1, hlt⟩ : Fin S.card) = e ⟨a, ha⟩ := Fin.ext hga
  rw [heq, e.symm_apply_apply]

private def pAp {L : Language.{u, v}} (p : L.Term (Fin 1)) {α : Type*} (t : L.Term α) :
    L.Term α :=
  p.subst fun _ ↦ t

private lemma pAp_relabel {L : Language.{u, v}} (p : L.Term (Fin 1)) {α β : Type*}
    (t : L.Term α) (g : α → β) : (pAp p t).relabel g = pAp p (t.relabel g) := by
  simp only [pAp, Term.relabel_subst]

private lemma pAp_subst {L : Language.{u, v}} (p : L.Term (Fin 1)) {α β : Type*}
    (t : L.Term α) (σ : α → L.Term β) : (pAp p t).subst σ = pAp p (t.subst σ) := by
  simp only [pAp, Term.subst_subst]

private lemma pAp_realize {L : Language.{u, v}} (p : L.Term (Fin 1)) {C : Type*} [L.Structure C]
    {α : Type*} (t : L.Term α) (v : α → C) :
    (pAp p t).realize v = p.realize ![t.realize v] := by
  simp only [pAp, Term.realize_subst]
  exact congrArg p.realize (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)

/-- **Upward Finite-Basis Transfer for Bounded-Depth Extensions**: in a finite algebraic binary
signature, if `p` is an idempotent endomorphism term on `M` such that every term of height `≥ d`
(`1 ≤ d`) evaluates inside `p(M)`, and `p(M)` is finitely based, then `M` is finitely based. -/
theorem isFinitelyBased_of_bounded_depth_retract {L : Language.{u, v}} [L.IsAlgebraic]
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) [Finite (L.Functions 2)]
    {M : Type w} [L.Structure M] {p : L.Term (Fin 1)}
    (hp : IsIdempotentEndomorphismTermOn L M p) {d : ℕ} (hd : 1 ≤ d)
    (hdepth : ∀ (α : Type) (t : L.Term α), d ≤ t.height →
      ∀ v : α → M, t.realize v ∈ Set.range fun x : M ↦ p.realize ![x])
    (hfb : IsFinitelyBased L hp.retractSubstructure) : IsFinitelyBased L M := by
  classical
  have : Fintype (L.Functions 2) := Fintype.ofFinite _
  obtain ⟨F₀, hF₀⟩ := hfb
  let eEndo : Finset L.FinEquation := (Finset.univ : Finset (L.Functions 2)).image fun f ↦
    ⟨2, pAp p (Term.func f ![Term.var 0, Term.var 1]),
      Term.func f ![pAp p (Term.var 0), pAp p (Term.var 1)]⟩
  let eIdem : L.FinEquation := ⟨1, pAp p (pAp p (Term.var 0)), pAp p (Term.var 0)⟩
  let f₀P : Finset L.FinEquation := F₀.image fun ⟨n, s, t⟩ ↦
    ⟨n, s.subst fun i ↦ pAp p (Term.var i), t.subst fun i ↦ pAp p (Term.var i)⟩
  let eCtx : Finset L.FinEquation := (Finset.univ : Finset (BinPathContext L d)).image fun C ↦
    ⟨d + 1, C.toBinTerm, pAp p C.toBinTerm⟩
  let shEq := shallowTerms L (2 ^ d) d
  let eShallowEq : Finset L.FinEquation :=
    ((shEq ×ˢ shEq).filter fun st ↦ SatisfiesEquation M st.1 st.2).image fun st ↦
      ⟨2 ^ d, st.1, st.2⟩
  let shP := shallowTerms L (2 ^ (d - 1)) d
  let eShallowP : Finset L.FinEquation :=
    (shP.filter fun t ↦ SatisfiesEquation M t (pAp p t)).image fun t ↦ ⟨2 ^ (d - 1), t, pAp p t⟩
  let E : Finset L.FinEquation :=
    eEndo ∪ insert eIdem (f₀P ∪ eCtx ∪ eShallowEq ∪ eShallowP)
  have hEM : (E : Set L.FinEquation) ⊆ finEqTheory L M := by
    intro e he
    simp only [E, Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at he
    rw [mem_finEqTheory_iff]
    rcases he with heEndo | rfl | heRest
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp heEndo
      intro v
      rw [pAp_realize, Term.realize_func, Term.realize_func, hp.map_fun_realize]
      congr 1; funext i
      match i with
      | 0 =>
        change p.realize ![v 0] = (pAp p (.var 0)).realize v
        rw [pAp_realize, Term.realize_var]
      | 1 =>
        change p.realize ![v 1] = (pAp p (.var 1)).realize v
        rw [pAp_realize, Term.realize_var]
    · intro v
      rw [pAp_realize, pAp_realize, Term.realize_var]
      exact hp.realize_idem (v 0)
    · rcases heRest with ((heF₀ | heCtx) | heShEq) | heShP
      · obtain ⟨⟨n, s, t⟩, hst, rfl⟩ := Finset.mem_image.mp heF₀
        have hsub : SatisfiesEquation hp.retractSubstructure s t :=
          mem_finEqTheory_iff.mp (hF₀.1 (Finset.mem_coe.mpr hst))
        intro v
        simp only [Term.realize_subst, pAp_realize, Term.realize_var]
        have hv : ∀ i : Fin n, p.realize ![v i] = (hp.termRetractHom (v i) : M) := fun _ ↦ rfl
        simp_rw [hv]
        change s.realize (hp.retractSubstructure.subtype.toHom ∘ (hp.termRetractHom ∘ v)) =
          t.realize (hp.retractSubstructure.subtype.toHom ∘ (hp.termRetractHom ∘ v))
        rw [HomClass.realize_term hp.retractSubstructure.subtype.toHom,
          HomClass.realize_term hp.retractSubstructure.subtype.toHom]
        exact congrArg Subtype.val (hsub (hp.termRetractHom ∘ v))
      · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp heCtx
        intro v
        obtain ⟨x, hx⟩ := hdepth (Fin (d + 1)) C.toBinTerm (by simp) v
        rw [pAp_realize, ← hx, hp.realize_idem]
      · obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.mp heShEq
        exact (Finset.mem_filter.mp hst).2
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp heShP
        exact (Finset.mem_filter.mp ht).2
  refine ⟨E, hEM, fun ⟨n, s, t⟩ hstM ↦ ?_⟩
  rw [mem_finEqTheory_iff] at hstM
  rw [derives_fin_iff_forall_modelsFinEquations.{u, v, w}]
  intro A hA
  have hAE : ∀ e ∈ E, SatisfiesEquation A e.2.1 e.2.2 := fun e he ↦
    (mem_modelsFinEquations_iff.mp hA) e (Finset.mem_coe.mpr he)
  have hpA : IsIdempotentEndomorphismTermOn L A p := by
    refine ⟨fun {m} f x ↦ ?_, fun y ↦ ?_⟩
    · by_cases hm : m = 2
      · subst hm
        have hf : (⟨2, pAp p (Term.func f ![Term.var 0, Term.var 1]),
            Term.func f ![pAp p (Term.var 0), pAp p (Term.var 1)]⟩ : L.FinEquation) ∈ E := by
          simp only [E, Finset.mem_union]
          left; exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
        have hsat := hAE _ hf ![x 0, x 1]
        rw [pAp_realize, Term.realize_func, Term.realize_func] at hsat
        have hvar : (fun i ↦ Term.realize ![x 0, x 1]
            ((![Term.var 0, Term.var 1] : Fin 2 → L.Term (Fin 2)) i)) = x :=
          funext fun i ↦ match i with | 0 => rfl | 1 => by simp
        rw [hvar] at hsat
        refine hsat.trans (congrArg (Structure.funMap f) (funext fun i ↦ ?_))
        match i with
        | 0 => simp [pAp_realize]
        | 1 => simp [pAp_realize]
      · exact (hbin m hm).elim f
    · have hid : eIdem ∈ E := by simp [E]
      have hsat := hAE _ hid (fun _ ↦ y)
      simpa only [eIdem, pAp_realize, Term.realize_var] using hsat
  have hsubA : ∀ e ∈ F₀, SatisfiesEquation hpA.retractSubstructure e.2.1 e.2.2 := by
    rintro ⟨k, u₁, u₂⟩ hmem v
    have heF : (⟨k, u₁.subst fun i ↦ pAp p (Term.var i),
        u₂.subst fun i ↦ pAp p (Term.var i)⟩ : L.FinEquation) ∈ E := by
      simp only [E, Finset.mem_union, Finset.mem_insert]
      right; right; left; left; left
      exact Finset.mem_image.mpr ⟨⟨k, u₁, u₂⟩, hmem, rfl⟩
    have hsat := hAE _ heF (fun i ↦ (v i : A))
    simp only [Term.realize_subst, pAp_realize, Term.realize_var,
      hpA.realize_coe_retractSubstructure] at hsat
    apply Subtype.ext
    change hpA.retractSubstructure.subtype.toHom (u₁.realize v) =
      hpA.retractSubstructure.subtype.toHom (u₂.realize v)
    rw [← HomClass.realize_term hpA.retractSubstructure.subtype.toHom,
      ← HomClass.realize_term hpA.retractSubstructure.subtype.toHom]
    exact hsat
  have hsubM : (⟨n, s, t⟩ : L.FinEquation) ∈ finEqTheory L hp.retractSubstructure :=
    finEqTheory_subset_of_embedding hp.retractSubstructure.subtype hstM
  have hp_eq : ∀ v : Fin n → A, p.realize ![s.realize v] = p.realize ![t.realize v] := fun v ↦ by
    have hd_sub := (hF₀.2 ⟨n, s, t⟩ hsubM).sound fun e he ↦ hsubA e (Finset.mem_coe.mp he)
    have h1 := hpA.realize_term_comm s v
    have h2 := hpA.realize_term_comm t v
    have hs_eq : s.realize (fun a ↦ p.realize ![v a]) =
        t.realize (fun a ↦ p.realize ![v a]) := by
      change s.realize (hpA.retractSubstructure.subtype.toHom ∘ (hpA.termRetractHom ∘ v)) =
        t.realize (hpA.retractSubstructure.subtype.toHom ∘ (hpA.termRetractHom ∘ v))
      rw [HomClass.realize_term hpA.retractSubstructure.subtype.toHom,
        HomClass.realize_term hpA.retractSubstructure.subtype.toHom]
      exact congrArg Subtype.val (hd_sub (hpA.termRetractHom ∘ v))
    exact h1.trans (hs_eq.trans h2.symm)
  have hdeepA : ∀ {m : ℕ} (u : L.Term (Fin m)), d ≤ u.height →
      ∀ v : Fin m → A, u.realize v = p.realize ![u.realize v] := fun {m} u hu v ↦ by
    obtain ⟨C, σ, rfl⟩ := exists_binPathContext_of_le_height hbin u hu
    have heC : (⟨d + 1, C.toBinTerm, pAp p C.toBinTerm⟩ : L.FinEquation) ∈ E := by
      simp only [E, Finset.mem_union, Finset.mem_insert]
      right; right; left; left; right
      exact Finset.mem_image.mpr ⟨C, Finset.mem_univ C, rfl⟩
    have hsat : SatisfiesEquation A C.toBinTerm (pAp p C.toBinTerm) := hAE _ heC
    have hsat' := (hsat.subst σ) v
    rw [pAp_subst, pAp_realize] at hsat'
    exact hsat'
  have hshallowA : ∀ (u : L.Term (Fin n)), u.height < d →
      SatisfiesEquation M u (pAp p u) → ∀ v : Fin n → A, u.realize v = p.realize ![u.realize v] :=
    fun u hu hMu v ↦ by
      have hcard : u.varFinset.card ≤ 2 ^ (d - 1) :=
        Term.card_varFinset_le_two_pow_sub_one hbin hd hu
      have hk : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
      obtain ⟨g, h, hhg⟩ :=
        exists_retract_fin_of_card_le hk (Term.varFinset_nonempty hbin u) hcard
      let u' := u.relabel g
      have hu' : u' ∈ shP := (mem_shallowTerms_iff hbin).mpr (by simpa [u'] using hu)
      have hMu' : SatisfiesEquation M u' (pAp p u') := by
        simpa only [u', pAp_relabel] using hMu.relabel g
      have heSh : (⟨2 ^ (d - 1), u', pAp p u'⟩ : L.FinEquation) ∈ E := by
        simp only [E, Finset.mem_union, Finset.mem_insert]
        right; right; right
        exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨hu', hMu'⟩, rfl⟩
      have hsat := ((hAE _ heSh).relabel h) v
      rw [pAp_relabel, Term.relabel_relabel, pAp_realize] at hsat
      have hre : (u.relabel (h ∘ g)).realize v = u.realize v := by
        rw [Term.realize_relabel]
        exact realize_eq_of_eqOn_varFinset u fun a ha ↦ congrArg v (hhg a ha)
      simpa only [hre] using hsat
  by_cases hs_deep : d ≤ s.height <;> by_cases ht_deep : d ≤ t.height
  · intro v
    exact (hdeepA s hs_deep v).trans ((hp_eq v).trans (hdeepA t ht_deep v).symm)
  · have ht_lt : t.height < d := Nat.lt_of_not_ge ht_deep
    have hMt : SatisfiesEquation M t (pAp p t) := fun v ↦ by
      rw [pAp_realize, ← hstM v]
      obtain ⟨x, hx⟩ := hdepth (Fin n) s hs_deep v
      rw [← hx, hp.realize_idem]
    intro v
    exact (hdeepA s hs_deep v).trans ((hp_eq v).trans (hshallowA t ht_lt hMt v).symm)
  · have hs_lt : s.height < d := Nat.lt_of_not_ge hs_deep
    have hMs : SatisfiesEquation M s (pAp p s) := fun v ↦ by
      rw [pAp_realize, hstM v]
      obtain ⟨x, hx⟩ := hdepth (Fin n) t ht_deep v
      rw [← hx, hp.realize_idem]
    intro v
    exact (hshallowA s hs_lt hMs v).trans ((hp_eq v).trans (hdeepA t ht_deep v).symm)
  · have hs_lt : s.height < d := Nat.lt_of_not_ge hs_deep
    have ht_lt : t.height < d := Nat.lt_of_not_ge ht_deep
    have hU : (s.varFinset ∪ t.varFinset).card ≤ 2 ^ d := by
      have hs_c := Term.card_varFinset_le_two_pow_sub_one hbin hd hs_lt
      have ht_c := Term.card_varFinset_le_two_pow_sub_one hbin hd ht_lt
      have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp [Nat.pow_succ']; omega
      exact (Finset.card_union_le _ _).trans (by omega)
    have hUne : (s.varFinset ∪ t.varFinset).Nonempty :=
      (Term.varFinset_nonempty hbin s).mono Finset.subset_union_left
    obtain ⟨g, h, hhg⟩ := exists_retract_fin_of_card_le (Nat.two_pow_pos d) hUne hU
    let s' := s.relabel g
    let t' := t.relabel g
    have hs' : s' ∈ shEq := (mem_shallowTerms_iff hbin).mpr (by simpa [s'] using hs_lt)
    have ht' : t' ∈ shEq := (mem_shallowTerms_iff hbin).mpr (by simpa [t'] using ht_lt)
    have hMst' : SatisfiesEquation M s' t' := hstM.relabel g
    have heSh : (⟨2 ^ d, s', t'⟩ : L.FinEquation) ∈ E := by
      simp only [E, Finset.mem_union, Finset.mem_insert]
      right; right; left; right
      exact Finset.mem_image.mpr ⟨(s', t'),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs', ht'⟩, hMst'⟩, rfl⟩
    have hsat := (hAE _ heSh).relabel h
    intro v
    have hsatv := hsat v
    simp only [s', t', Term.relabel_relabel, Term.realize_relabel] at hsatv
    have hrs : s.realize (v ∘ (h ∘ g)) = s.realize v :=
      realize_eq_of_eqOn_varFinset s fun a ha ↦ congrArg v (hhg a (Finset.mem_union_left _ ha))
    have hrt : t.realize (v ∘ (h ∘ g)) = t.realize v :=
      realize_eq_of_eqOn_varFinset t fun a ha ↦ congrArg v (hhg a (Finset.mem_union_right _ ha))
    rwa [hrs, hrt] at hsatv

private lemma exists_walk_of_not_mem_ideal {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) {M : Type w} [L.Structure M] (B : Set M)
    (hideal : ∀ (f : L.Functions 2) (a b : M), a ∈ B ∨ b ∈ B → Structure.funMap f ![a, b] ∈ B)
    {α : Type*} :
    ∀ {d : ℕ} (t : L.Term α) (v : α → M), d ≤ t.height → t.realize v ∉ B →
      ∃ a : Fin (d + 1) → M, a (Fin.last d) = t.realize v ∧ (∀ i, a i ∉ B) ∧
        ∀ i : Fin d, ∃ (f : L.Functions 2) (b : M),
          a i.succ = Structure.funMap f ![a i.castSucc, b] ∨
            a i.succ = Structure.funMap f ![b, a i.castSucc]
  | 0, t, v, _, htB => ⟨fun _ ↦ t.realize v, rfl, fun _ ↦ htB, fun i ↦ i.elim0⟩
  | d + 1, t, v, ht, htB => by
    cases t with
    | var a => simp at ht
    | @func n f ts =>
      by_cases hn : n = 2
      · subst hn
        have hfval : (Term.func f ts).realize v =
            Structure.funMap f ![(ts 0).realize v, (ts 1).realize v] := by
          rw [Term.realize_func]
          congr 1; ext i; fin_cases i <;> rfl
        have hnot0 : (ts 0).realize v ∉ B := fun h0 ↦ htB (hfval ▸ hideal f _ _ (.inl h0))
        have hnot1 : (ts 1).realize v ∉ B := fun h1 ↦ htB (hfval ▸ hideal f _ _ (.inr h1))
        rw [Term.height_func] at ht
        have hmax : d ≤ (ts 0).height ∨ d ≤ (ts 1).height := by
          have hsup : d ≤ Finset.univ.sup fun i : Fin 2 ↦ (ts i).height := by omega
          have hs : (Finset.univ.sup fun i : Fin 2 ↦ (ts i).height) =
              max (ts 0).height (ts 1).height := sup_univ_fin2
          rw [hs, le_max_iff] at hsup
          exact hsup
        have hstep_snoc : ∀ (a₀ : Fin (d + 1) → M) (hend : a₀ (Fin.last d) = (ts 0).realize v ∨
            a₀ (Fin.last d) = (ts 1).realize v) (ha₀ : ∀ i, a₀ i ∉ B)
            (hw : ∀ i : Fin d, ∃ (g : L.Functions 2) (b : M),
              a₀ i.succ = Structure.funMap g ![a₀ i.castSucc, b] ∨
                a₀ i.succ = Structure.funMap g ![b, a₀ i.castSucc]),
            ∃ a : Fin (d + 2) → M, a (Fin.last (d + 1)) = (Term.func f ts).realize v ∧
              (∀ i, a i ∉ B) ∧ ∀ i : Fin (d + 1), ∃ (g : L.Functions 2) (b : M),
                a i.succ = Structure.funMap g ![a i.castSucc, b] ∨
                  a i.succ = Structure.funMap g ![b, a i.castSucc] := by
          intro a₀ hend ha₀ hw
          let a : Fin (d + 2) → M := Fin.snoc a₀ ((Term.func f ts).realize v)
          refine ⟨a, by simp [a], fun i ↦ ?_, fun i ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun (j : Fin (d + 1)) ↦ ?_) i
            · simpa [a] using htB
            · simpa [a] using ha₀ j
          · refine Fin.lastCases ?_ (fun (j : Fin d) ↦ ?_) i
            · have hlast1 : a (Fin.last d).succ = (Term.func f ts).realize v := by
                rw [Fin.succ_last]
                simp [a]
              have hlast0 : a (Fin.castSucc (Fin.last d)) = a₀ (Fin.last d) := by simp [a]
              rw [hlast1, hlast0, hfval]
              rcases hend with h0 | h1
              · exact ⟨f, (ts 1).realize v, .inl (by rw [h0])⟩
              · exact ⟨f, (ts 0).realize v, .inr (by rw [h1])⟩
            · obtain ⟨g, b, hgb⟩ := hw j
              refine ⟨g, b, ?_⟩
              have hc1 : a (Fin.castSucc j).succ = a₀ j.succ := by
                rw [Fin.succ_castSucc]
                simp only [a, Fin.snoc_castSucc]
              have hc0 : a (Fin.castSucc (Fin.castSucc j)) = a₀ (Fin.castSucc j) := by
                simp only [a, Fin.snoc_castSucc]
              rwa [hc1, hc0]
        rcases hmax with h0 | h1
        · obtain ⟨a₀, hend, ha₀, hw⟩ :=
            exists_walk_of_not_mem_ideal hbin B hideal (ts 0) v h0 hnot0
          exact hstep_snoc a₀ (.inl hend) ha₀ hw
        · obtain ⟨a₀, hend, ha₀, hw⟩ :=
            exists_walk_of_not_mem_ideal hbin B hideal (ts 1) v h1 hnot1
          exact hstep_snoc a₀ (.inr hend) ha₀ hw
      · exact (hbin n hn).elim f

/-- **Ideal-Digraph Bounded-Depth Criterion**: if `B = p(M)` is a binary ideal in `M` and there is
no length-`d` sequence of elements outside `B` connected by single left/right binary multiplication
steps, then every term of height `≥ d` evaluates inside `B`. -/
theorem ideal_bounded_depth_of_no_walk {L : Language.{u, v}}
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) {M : Type w} [L.Structure M]
    (p : L.Term (Fin 1)) (d : ℕ)
    (hideal : ∀ (f : L.Functions 2) (a b : M),
      a ∈ (Set.range fun x : M ↦ p.realize ![x]) ∨
        b ∈ (Set.range fun x : M ↦ p.realize ![x]) →
      Structure.funMap f ![a, b] ∈ Set.range fun x : M ↦ p.realize ![x])
    (hnowalk : ¬ ∃ a : Fin (d + 1) → M,
      (∀ i, a i ∉ Set.range fun x : M ↦ p.realize ![x]) ∧
      ∀ i : Fin d, ∃ (f : L.Functions 2) (b : M),
        a i.succ = Structure.funMap f ![a i.castSucc, b] ∨
          a i.succ = Structure.funMap f ![b, a i.castSucc]) :
    ∀ (α : Type*) (t : L.Term α), d ≤ t.height →
      ∀ v : α → M, t.realize v ∈ Set.range fun x : M ↦ p.realize ![x] := by
  intro α t ht v
  by_contra hnot
  obtain ⟨a, _, ha, hw⟩ := exists_walk_of_not_mem_ideal hbin
    (Set.range fun x : M ↦ p.realize ![x]) hideal t v ht hnot
  exact hnowalk ⟨a, ha, hw⟩

/-- **Inflation Corollary (`d = 1`)**: if every binary operation product in `M` lands inside
`p(M)` and `p(M)` is finitely based, then `M` is finitely based. -/
theorem isFinitelyBased_of_inflation_retract {L : Language.{u, v}} [L.IsAlgebraic]
    (hbin : ∀ n, n ≠ 2 → IsEmpty (L.Functions n)) [Finite (L.Functions 2)]
    {M : Type w} [L.Structure M] {p : L.Term (Fin 1)}
    (hp : IsIdempotentEndomorphismTermOn L M p)
    (hinf : ∀ (f : L.Functions 2) (a b : M),
      Structure.funMap f ![a, b] ∈ Set.range fun x : M ↦ p.realize ![x])
    (hfb : IsFinitelyBased L hp.retractSubstructure) : IsFinitelyBased L M := by
  refine isFinitelyBased_of_bounded_depth_retract hbin hp le_rfl ?_ hfb
  intro α t ht v
  exact ideal_bounded_depth_of_no_walk hbin p 1 (fun f a b _ ↦ hinf f a b)
    (fun ⟨a, ha, hw⟩ ↦ by
      obtain ⟨f, b, h1 | h1⟩ := hw 0
      · exact ha 1 (h1 ▸ hinf f _ _)
      · exact ha 1 (h1 ▸ hinf f _ _)) α t ht v

end BoundedDepthExtensions

/-! ### Ideal Retractions and Rees Subdirect Decomposition -/

section IdealDecomposition

/-- A nonempty subset `I : Set M` is an *ideal* of an `L`-structure `M` if every fundamental
operation maps any tuple containing at least one coordinate in `I` back into `I`. -/
def IsIdealSubset (L : Language.{u, v}) (M : Type w) [L.Structure M] (I : Set M) : Prop :=
  I.Nonempty ∧ ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (∃ i, x i ∈ I) →
    Structure.funMap f x ∈ I

/-- Definitional unfolding of `IsIdealSubset`. -/
theorem isIdealSubset_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (I : Set M) :
    IsIdealSubset L M I =
      (I.Nonempty ∧ ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (∃ i, x i ∈ I) →
        Structure.funMap f x ∈ I) := by
  rfl

/-- Characterization of `IsIdealSubset`. -/
@[simp, grind =] theorem isIdealSubset_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {I : Set M} :
    IsIdealSubset L M I ↔
      I.Nonempty ∧ ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (∃ i, x i ∈ I) →
        Structure.funMap f x ∈ I := by
  rfl

namespace IsIdealSubset

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {I : Set M}

/-- An ideal subset is nonempty. -/
theorem ideal_nonempty (hI : IsIdealSubset L M I) : I.Nonempty := hI.1

/-- An ideal subset absorbs every fundamental operation whenever at least one argument lies in
`I`. -/
theorem funMap_mem_ideal (hI : IsIdealSubset L M I) {n : ℕ} (f : L.Functions n) (x : Fin n → M)
    (hx : ∃ i, x i ∈ I) : Structure.funMap f x ∈ I :=
  hI.2 f x hx

/-- Every unary polynomial operation preserves the binary Rees relation `(I × I) ∪ ω_M` whenever
`I` is an ideal subset of `M`. -/
theorem isUnaryPolyOp_reesCongruenceRel (hI : IsIdealSubset L M I) (p : M → M)
    (hp : IsUnaryPolyOp L p) (a : M) (ha : a ∈ I) (b : M) (hb : b ∈ I) :
    reesCongruenceRel I (p a) (p b) := by
  induction hp with
  | id => exact reesCongruenceRel_iff.mpr (.inl ⟨ha, hb⟩)
  | const d => exact reesCongruenceRel_iff.mpr (.inr rfl)
  | @funMap n f g _ ih =>
    classical
    by_cases hex : ∃ i, g i a ∈ I ∧ g i b ∈ I
    · obtain ⟨i, hia, hib⟩ := hex
      exact reesCongruenceRel_iff.mpr
        (.inl ⟨hI.funMap_mem_ideal f _ ⟨i, hia⟩, hI.funMap_mem_ideal f _ ⟨i, hib⟩⟩)
    · have heq : ∀ i, g i a = g i b := fun i ↦ by
        rcases reesCongruenceRel_iff.mp (ih i) with hmem | hEq
        · exact absurd ⟨i, hmem⟩ hex
        · exact hEq
      exact reesCongruenceRel_iff.mpr (.inr (congrArg (Structure.funMap f) (funext heq)))

end IsIdealSubset

/-- Subdirect product embedding `M ↪[L] h.range × M/ρ` induced by an idempotent endomorphism
`h : M →[L] M` whose image is an ideal subset of `M`. -/
def reesSubdirectEmbedding {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w} [L.Structure M]
    (h : M →[L] M) (hidem : ∀ x, h (h x) = h x) (hI : IsIdealSubset L M (Set.range h)) :
    M ↪[L]
      (h.range ×
        (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
          hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).Quotient) where
  toFun x := (⟨h x, x, rfl⟩, (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
    hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).quotMk x)
  inj' x y hxy := by
    let θ := reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
      hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb
    have hh : h x = h y := congrArg (fun z ↦ (z.1 : M)) hxy
    have hq : reesCongruenceRel (Set.range h) x y :=
      (reesRelCongruence_rel _ x y).mp (θ.quotMk_eq_iff.mp (congrArg Prod.snd hxy))
    rcases reesCongruenceRel_iff.mp hq with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | hxy'
    · rw [← ha, ← hb, ← hidem a, ← hidem b, ha, hb, hh]
    · exact hxy'
  map_fun' f x := Prod.ext (Subtype.ext (h.map_fun f x))
    ((reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
      hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).quotMk.map_fun f x)
  map_rel' r := isEmptyElim r

/-- Pointwise evaluation of `reesSubdirectEmbedding`. -/
@[simp] theorem reesSubdirectEmbedding_apply {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) (x : M) :
    reesSubdirectEmbedding h hidem hI x =
      (⟨h x, x, rfl⟩, (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
        hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).quotMk x) := by
  rfl

/-- The first projection of `reesSubdirectEmbedding` onto `h.range` is surjective. -/
theorem surjective_fst_reesSubdirectEmbedding {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    Function.Surjective (fun x ↦ (reesSubdirectEmbedding h hidem hI x).1) :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, by simp only [reesSubdirectEmbedding_apply]; exact Subtype.ext hx⟩

/-- The second projection of `reesSubdirectEmbedding` onto the Rees quotient is surjective. -/
theorem surjective_snd_reesSubdirectEmbedding {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    Function.Surjective (fun x ↦ (reesSubdirectEmbedding h hidem hI x).2) := by
  simpa only [reesSubdirectEmbedding_apply] using
    (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
      hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).quotMk_surjective

/-- Boolean-indexed subdirect embedding corresponding to `reesSubdirectEmbedding`. -/
def reesSubdirectPiEmbedding {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w} [L.Structure M]
    (h : M →[L] M) (hidem : ∀ x, h (h x) = h x) (hI : IsIdealSubset L M (Set.range h)) :
    M ↪[L]
      (∀ b : Bool,
        bif b then (h.range : Type w)
        else (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
          hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).Quotient) :=
  Equiv.prodEquivPiBool.toEmbedding.comp (reesSubdirectEmbedding h hidem hI)

/-- Definitional unfolding of `reesSubdirectPiEmbedding`. -/
theorem reesSubdirectPiEmbedding_def {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    reesSubdirectPiEmbedding h hidem hI =
      Equiv.prodEquivPiBool.toEmbedding.comp (reesSubdirectEmbedding h hidem hI) := by
  rfl

/-- Evaluation of `reesSubdirectPiEmbedding` at an element `x : M`. -/
@[simp] theorem reesSubdirectPiEmbedding_apply {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) (x : M) :
    reesSubdirectPiEmbedding h hidem hI x =
      Equiv.prodEquivPiBool (L := L) (reesSubdirectEmbedding h hidem hI x) := by
  rfl

/-- `reesSubdirectPiEmbedding` is a subdirect embedding of `M` into `h.range` and the Rees
quotient `M / ((h(M) × h(M)) ∪ ω_M)`. -/
theorem isSubdirect_reesSubdirectEmbedding {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    (reesSubdirectPiEmbedding h hidem hI).IsSubdirect := by
  intro b
  cases b with
  | true => exact surjective_fst_reesSubdirectEmbedding h hidem hI
  | false => exact surjective_snd_reesSubdirectEmbedding h hidem hI

/-- **Rees Subdirect Equational Intersection**: for an ideal idempotent endomorphism `h : M →[L] M`,
`Id(M) = Id(h(M)) ∩ Id(M / ρ_h)`. -/
theorem finEqTheory_eq_inter_of_ideal_retract {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    finEqTheory L M =
      finEqTheory L h.range ∩
        finEqTheory L
          (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
            hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).Quotient := by
  obtain ⟨y, x, rfl⟩ := hI.ideal_nonempty
  have : Nonempty h.range := ⟨⟨h x, x, rfl⟩⟩
  have : Nonempty M := ⟨x⟩
  let θ := reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
    hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb
  have : Nonempty θ.Quotient := ⟨θ.quotMk x⟩
  refine Set.Subset.antisymm (Set.subset_inter ?_ ?_) ?_
  · exact finEqTheory_subset_of_embedding h.range.subtype
  · exact finEqTheory_subset_of_surjective θ.quotMk θ.quotMk_surjective
  · rw [← finEqTheory_prod]
    exact finEqTheory_subset_of_embedding (reesSubdirectEmbedding h hidem hI)

/-- Variety decomposition of an ideal retraction: `HSP(M) = HSP({h(M), M / ρ_h})` when
`M : Type (max u w)`. -/
theorem classHSP_eq_pair_of_ideal_retract {L : Language.{u, v}} [L.IsAlgebraic]
    {M : Type (max u w)} [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    let Q := (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
      hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).Quotient
    classHSP ({Bundled.of (c := L.Structure) M} : Set (Bundled.{max u w} L.Structure)) =
      classHSP
        ({Bundled.of (c := L.Structure) (h.range : Type (max u w)),
          Bundled.of (c := L.Structure) Q} : Set (Bundled.{max u w} L.Structure)) := by
  intro Q
  obtain ⟨y, x, rfl⟩ := hI.ideal_nonempty
  have : Nonempty h.range := ⟨⟨h x, x, rfl⟩⟩
  have : Nonempty Q := ⟨(reesRelCongruence M (Set.range h) _).quotMk x⟩
  rw [← classHSP_singleton_prod, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← finEqTheory_eq_finEquationalTheory_singleton M,
    ← finEqTheory_eq_finEquationalTheory_singleton (h.range × Q),
    finEqTheory_eq_inter_of_ideal_retract h hidem hI, finEqTheory_prod]

/-- Universe-lifted variety decomposition of an ideal retraction for `M : Type w` in any
universe. -/
theorem classHSP_eq_pair_of_ideal_retract_ulift {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (h : M →[L] M) (hidem : ∀ x, h (h x) = h x)
    (hI : IsIdealSubset L M (Set.range h)) :
    let Q := (reesRelCongruence M (Set.range h) fun p hp a ha b hb ↦
      hI.isUnaryPolyOp_reesCongruenceRel p hp a ha b hb).Quotient
    classHSP ({Bundled.of (c := L.Structure) (ULift.{u} M)} :
        Set (Bundled.{max u w} L.Structure)) =
      classHSP
        ({Bundled.of (c := L.Structure) (ULift.{u} h.range),
          Bundled.of (c := L.Structure) (ULift.{u} Q)} :
          Set (Bundled.{max u w} L.Structure)) := by
  intro Q
  obtain ⟨y, x, rfl⟩ := hI.ideal_nonempty
  have : Nonempty (ULift.{u} h.range) := ⟨ULift.up ⟨h x, x, rfl⟩⟩
  have : Nonempty (ULift.{u} Q) :=
    ⟨ULift.up ((reesRelCongruence M (Set.range h) _).quotMk x)⟩
  rw [← classHSP_singleton_prod, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← finEqTheory_eq_finEquationalTheory_singleton (ULift.{u} M),
    ← finEqTheory_eq_finEquationalTheory_singleton (ULift.{u} h.range × ULift.{u} Q),
    finEqTheory_ulift, finEqTheory_prod, finEqTheory_ulift, finEqTheory_ulift,
    finEqTheory_eq_inter_of_ideal_retract h hidem hI]

end IdealDecomposition

/-! ### Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

private def binTermMul {α : Type*} (t₁ t₂ : binLanguage.Term α) : binLanguage.Term α :=
  Term.func binOp ![t₁, t₂]

private lemma binTermMul_realize {A : Type} [binLanguage.Structure A] {α : Type*}
    (t₁ t₂ : binLanguage.Term α) (v : α → A) :
    (binTermMul t₁ t₂).realize v =
      Structure.funMap (L := binLanguage) binOp ![t₁.realize v, t₂.realize v] := by
  dsimp only [binTermMul]; rw [Term.realize_func]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

/-- Finite three-equation semilattice basis `{assoc, comm, idemp}` for `BoolAnd` over
`binLanguage`. -/
noncomputable def boolAndBasis : Finset binLanguage.FinEquation := by
  classical
  exact {(⟨3, binTermMul (binTermMul (.var 0) (.var 1)) (.var 2),
      binTermMul (.var 0) (binTermMul (.var 1) (.var 2))⟩ : binLanguage.FinEquation),
    (⟨2, binTermMul (.var 0) (.var 1), binTermMul (.var 1) (.var 0)⟩ : binLanguage.FinEquation),
    (⟨1, binTermMul (.var 0) (.var 0), .var 0⟩ : binLanguage.FinEquation)}

/-- Membership characterization of `boolAndBasis`. -/
@[simp] theorem mem_boolAndBasis_iff {e : binLanguage.FinEquation} :
    e ∈ boolAndBasis ↔
      e = ⟨3, Term.func binOp ![Term.func binOp ![.var 0, .var 1], .var 2],
        Term.func binOp ![.var 0, Term.func binOp ![.var 1, .var 2] ]⟩ ∨
      e = ⟨2, Term.func binOp ![.var 0, .var 1], Term.func binOp ![.var 1, .var 0]⟩ ∨
      e = ⟨1, Term.func binOp ![.var 0, .var 0], .var 0⟩ := by
  classical
  simp [boolAndBasis, binTermMul]

/-- Definitional unfolding of `boolAndBasis` as a set of equations. -/
theorem boolAndBasis_def :
    (boolAndBasis : Set binLanguage.FinEquation) =
      {⟨3, Term.func binOp ![Term.func binOp ![.var 0, .var 1], .var 2],
        Term.func binOp ![.var 0, Term.func binOp ![.var 1, .var 2] ]⟩,
       ⟨2, Term.func binOp ![.var 0, .var 1], Term.func binOp ![.var 1, .var 0]⟩,
       ⟨1, Term.func binOp ![.var 0, .var 0], .var 0⟩} := by
  ext e; simp [mem_boolAndBasis_iff]

private lemma boolAnd_realize_eq_true_iff {α : Type*} [DecidableEq α]
    (t : binLanguage.Term α) (v : α → BoolAnd) :
    (t.realize v).toBool = true ↔ ∀ a ∈ t.varFinset, (v a).toBool = true := by
  induction t with
  | var a => simp
  | @func n f ts ih =>
    obtain rfl : n = 2 := by_contra fun hn ↦ (binLanguage_ne_two_empty n hn).elim f
    obtain rfl : f = binOp := by cases f; rfl
    rw [Term.realize_func, BoolAnd.funMap_binOp, Bool.and_eq_true, ih 0, ih 1]
    have hv : (Term.func binOp ts).varFinset = (ts 0).varFinset ∪ (ts 1).varFinset := by
      ext a; simp [Fin.exists_fin_two]
    rw [hv]
    exact ⟨fun ⟨h0, h1⟩ a ha ↦ (Finset.mem_union.mp ha).elim (h0 a) (h1 a),
      fun h ↦ ⟨fun a ha ↦ h a (Finset.mem_union_left _ ha),
        fun a ha ↦ h a (Finset.mem_union_right _ ha)⟩⟩

@[instance_reducible]
private def boolAndSemilatticeSup {A : Type} [binLanguage.Structure A]
    (hA : ∀ e ∈ boolAndBasis, SatisfiesEquation A e.2.1 e.2.2) : SemilatticeSup A :=
  let op : A → A → A := fun a b ↦ Structure.funMap (L := binLanguage) binOp ![a, b]
  have hassoc : ∀ a b c : A, op (op a b) c = op a (op b c) := fun a b c ↦ by
    let e : binLanguage.FinEquation :=
      ⟨3, binTermMul (binTermMul (.var 0) (.var 1)) (.var 2),
        binTermMul (.var 0) (binTermMul (.var 1) (.var 2))⟩
    have h := (satisfiesEquation_iff.mp (hA e (mem_boolAndBasis_iff.mpr (.inl rfl)))) ![a, b, c]
    dsimp only [e] at h
    simpa [binTermMul_realize, op] using h
  have hcomm : ∀ a b : A, op a b = op b a := fun a b ↦ by
    let e : binLanguage.FinEquation :=
      ⟨2, binTermMul (.var 0) (.var 1), binTermMul (.var 1) (.var 0)⟩
    have h := (satisfiesEquation_iff.mp
      (hA e (mem_boolAndBasis_iff.mpr (.inr (.inl rfl))))) ![a, b]
    dsimp only [e] at h
    simpa [binTermMul_realize, op] using h
  have hidem : ∀ a : A, op a a = a := fun a ↦ by
    let e : binLanguage.FinEquation := ⟨1, binTermMul (.var 0) (.var 0), .var 0⟩
    have h := (satisfiesEquation_iff.mp
      (hA e (mem_boolAndBasis_iff.mpr (.inr (.inr rfl))))) ![a]
    dsimp only [e] at h
    simpa [binTermMul_realize, op] using h
  { sup := op, le a b := op a b = b
    le_refl a := hidem a
    le_trans a b c hab hbc := by rw [← hbc, ← hassoc, hab]
    le_antisymm a b hab hba := by
      change op a b = b at hab; change op b a = a at hba; rw [← hab, hcomm, hba]
    le_sup_left a b := by rw [← hassoc, hidem]
    le_sup_right a b := by rw [hcomm b (op a b), hassoc, hidem]
    sup_le a b c hac hbc := by
      change op a c = c at hac; change op b c = c at hbc
      rw [hassoc, hbc, hac] }

private lemma models_boolAndBasis_realize {A : Type} [binLanguage.Structure A]
    (hA : ∀ e ∈ boolAndBasis, SatisfiesEquation A e.2.1 e.2.2) {n : ℕ}
    (t : binLanguage.Term (Fin n)) (v : Fin n → A) :
    t.realize v =
      @Finset.sup' _ _ (boolAndSemilatticeSup hA)
        t.varFinset (Term.varFinset_nonempty binLanguage_ne_two_empty t) v := by
  let S := boolAndSemilatticeSup hA
  change t.realize v = @Finset.sup' _ _ S t.varFinset _ v
  induction t with
  | var a => simp
  | @func m f ts ih =>
    obtain rfl : m = 2 := by_contra fun hn ↦ (binLanguage_ne_two_empty m hn).elim f
    obtain rfl : f = binOp := by cases f; rfl
    have hv : (Term.func binOp ts).varFinset = (ts 0).varFinset ∪ (ts 1).varFinset := by
      ext a; simp [Fin.exists_fin_two]
    have hsub : (Term.func binOp ts).realize v =
        S.sup ((ts 0).realize v) ((ts 1).realize v) := by
      rw [Term.realize_func]
      exact congrArg (Structure.funMap (L := binLanguage) binOp)
        (funext fun i ↦ match i with | 0 => rfl | 1 => rfl)
    rw [hsub, ih 0, ih 1]; simp only [hv]
    exact (@Finset.sup'_union A (Fin n) S inferInstance _ _
      (Term.varFinset_nonempty binLanguage_ne_two_empty (ts 0))
      (Term.varFinset_nonempty binLanguage_ne_two_empty (ts 1)) v).symm

/-- `boolAndBasis` is an equational basis for `BoolAnd` over `binLanguage`, hence `BoolAnd` is
finitely based. -/
theorem isFinitelyBased_boolAnd : IsFinitelyBased binLanguage BoolAnd := by
  classical
  refine ⟨boolAndBasis, fun e he ↦ ?_, fun ⟨n, s, t⟩ hst ↦ ?_⟩
  · rw [mem_finEqTheory_iff]
    simp only [Finset.mem_coe, mem_boolAndBasis_iff] at he
    rcases he with rfl | rfl | rfl <;> intro v <;> simp [Bool.and_assoc, Bool.and_comm]
  · rw [mem_finEqTheory_iff] at hst
    have hvars : s.varFinset = t.varFinset := by
      ext a
      have h1 : ∀ u₁ u₂ : binLanguage.Term (Fin n), SatisfiesEquation BoolAnd u₁ u₂ →
          a ∈ u₁.varFinset → a ∈ u₂.varFinset := fun u₁ u₂ hu ha ↦ by
        by_contra hnot
        let v : Fin n → BoolAnd := fun i ↦ ⟨decide (i ≠ a)⟩
        have h2 : (u₂.realize v).toBool = true :=
          (boolAnd_realize_eq_true_iff u₂ v).mpr fun b hb ↦ by
            simp [v, show b ≠ a from fun hba ↦ hnot (hba ▸ hb)]
        have h1' : (u₁.realize v).toBool = true := by simpa [hu v] using h2
        have hfalse := (boolAnd_realize_eq_true_iff u₁ v).mp h1' a ha
        simp [v] at hfalse
      exact ⟨h1 s t hst, h1 t s hst.symm⟩
    rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
    intro A hA v
    have hAb : ∀ e ∈ boolAndBasis, SatisfiesEquation A e.2.1 e.2.2 := fun e he ↦
      (mem_modelsFinEquations_iff.mp hA) e (Finset.mem_coe.mpr he)
    rw [models_boolAndBasis_realize hAb s v, models_boolAndBasis_realize hAb t v]
    congr 1

private abbrev optBoolAndVal : Option BoolAnd → BoolAnd
  | some a => a
  | none => ⟨true⟩

private local instance instStructureOptionBoolAnd : binLanguage.Structure (Option BoolAnd) where
  funMap {n} f x := match n, f with
    | 2, PUnit.unit => some (Structure.funMap binOp ![optBoolAndVal (x 0), optBoolAndVal (x 1)])
  RelMap {_} r _ := Empty.elim r

/-- **Positive Witness**: a three-element `binLanguage`-structure (`Option BoolAnd`) with a proper
ideal retraction `p(x) = x * x` onto `BoolAnd` that is finitely based via bounded-depth transfer. -/
theorem exists_ideal_retract_finitelyBased_binLanguage :
    ∃ (M : Type) (_ : binLanguage.Structure M) (p : binLanguage.Term (Fin 1)),
      IsIdempotentEndomorphismTermOn binLanguage M p ∧
      IsIdealSubset binLanguage M (Set.range fun x : M ↦ p.realize ![x]) ∧
        (∃ x : M, p.realize ![x] ≠ x) ∧ IsFinitelyBased binLanguage M := by
  let p : binLanguage.Term (Fin 1) := binTermMul (.var 0) (.var 0)
  have hp_eval : ∀ x : Option BoolAnd, p.realize ![x] = some (optBoolAndVal x) := fun x ↦ by
    rw [binTermMul_realize]
    cases x with
    | none => rfl
    | some a => change some (Structure.funMap binOp ![a, a]) = some a; simp [BoolAnd.funMap_binOp]
  have hp : IsIdempotentEndomorphismTermOn binLanguage (Option BoolAnd) p := by
    refine ⟨fun {n} f x ↦ ?_, fun x ↦ ?_⟩
    · obtain rfl : n = 2 := by_contra fun hn ↦ (binLanguage_ne_two_empty n hn).elim f
      obtain rfl : f = binOp := by cases f; rfl
      rw [hp_eval (Structure.funMap binOp x)]
      have hL : optBoolAndVal (Structure.funMap binOp x) =
          Structure.funMap binOp ![optBoolAndVal (x 0), optBoolAndVal (x 1)] := rfl
      have hR : Structure.funMap binOp (fun i ↦ p.realize ![x i]) =
          some (Structure.funMap binOp ![optBoolAndVal (x 0), optBoolAndVal (x 1)]) := by
        change some (Structure.funMap binOp
          ![optBoolAndVal (p.realize ![x 0]), optBoolAndVal (p.realize ![x 1])]) = _
        simp [hp_eval]
      rw [hL, hR]
    · rw [hp_eval, hp_eval]
  have hrange : ∀ y : Option BoolAnd, (y ∈ Set.range fun x ↦ p.realize ![x]) ↔ ∃ a, y = some a :=
    fun y ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨optBoolAndVal x, by dsimp only at hx; rw [← hx, hp_eval]⟩,
      fun ⟨a, ha⟩ ↦ ⟨some a, by dsimp only; rw [hp_eval, ha]⟩⟩
  have hI : IsIdealSubset binLanguage (Option BoolAnd) (Set.range fun x ↦ p.realize ![x]) :=
    ⟨⟨some ⟨true⟩, (hrange _).mpr ⟨⟨true⟩, rfl⟩⟩, fun {n} f x _ ↦ by
      match n, f with | 2, PUnit.unit => exact (hrange _).mpr ⟨_, rfl⟩⟩
  have eSub : hp.retractSubstructure ≃[binLanguage] BoolAnd :=
    { toFun y := optBoolAndVal y.1
      invFun a := ⟨some a, hp.mem_retractSubstructure_iff.mpr ⟨some a, hp_eval (some a)⟩⟩
      left_inv y := by
        obtain ⟨x, hx⟩ := hp.mem_retractSubstructure_iff.mp y.2
        apply Subtype.ext; dsimp only; rw [← hx, hp_eval]
      right_inv _ := rfl
      map_fun' {n} f x := by match n, f with | 2, PUnit.unit => rfl
      map_rel' r := Empty.elim r }
  have : Finite (binLanguage.Functions 2) := inferInstanceAs (Finite PUnit)
  have hfb : IsFinitelyBased binLanguage (Option BoolAnd) := by
    refine isFinitelyBased_of_inflation_retract binLanguage_ne_two_empty hp (fun f a b ↦ ?_)
      (eSub.isFinitelyBased_iff.mpr isFinitelyBased_boolAnd)
    match f with | PUnit.unit => exact (hrange _).mpr ⟨_, rfl⟩
  exact ⟨Option BoolAnd, inferInstance, p, hp, hI, ⟨none, by rw [hp_eval]; simp⟩, hfb⟩

/-- **Negative Ideal Witness**: over `BoolXor`, no singleton subset is an ideal subset. -/
theorem not_isIdealSubset_boolXor (a : BoolXor) :
    ¬ IsIdealSubset binLanguage BoolXor {a} := by
  intro hI
  have hmem := hI.funMap_mem_ideal binOp ![a, ⟨true⟩] ⟨0, rfl⟩
  rw [Set.mem_singleton_iff] at hmem
  have hval := congrArg BoolXor.toBool hmem
  rw [BoolXor.funMap_binOp] at hval
  cases ha : a.toBool <;> simp [ha] at hval

/-- **Negative Term-Retraction Witness**: over the binary NAND algebra on `Bool`, `p(x) = x * x` is
not an idempotent endomorphism term. -/
theorem exists_not_isIdempotentEndomorphismTermOn :
    ∃ (str : binLanguage.Structure Bool) (p : binLanguage.Term (Fin 1)),
      ¬ @IsIdempotentEndomorphismTermOn binLanguage Bool str p := by
  let str : binLanguage.Structure Bool :=
    ⟨fun {n} f x ↦ match n, f with | 2, PUnit.unit => !(x 0 && x 1), fun r ↦ Empty.elim r⟩
  let p : binLanguage.Term (Fin 1) := binTermMul (.var 0) (.var 0)
  refine ⟨str, p, fun hp ↦ ?_⟩
  have hidem := @IsIdempotentEndomorphismTermOn.realize_idem binLanguage Bool str p hp false
  have h0 : @Term.realize _ Bool str _ ![false] p = true := rfl
  have h1 : @Term.realize _ Bool str _ ![true] p = false := rfl
  rw [h0, h1] at hidem
  exact Bool.false_ne_true hidem

end Witnesses

end FirstOrder.Language
