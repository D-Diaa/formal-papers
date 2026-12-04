module

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Kleisli
public import Mathlib.Data.PFunctor.Univariate.M

/-!
# Mealy Machines and Coalgebraic Operational Semantics

This module develops stateful Mealy machines `PaperLib.PFunctor.Mealy P` over polynomial functors
`P : PFunctor.{uA, uB}` as final coalgebras, operational execution of free-monad interaction trees,
contravariant functoriality for Kleisli implementations, and coproduct structure:

- `PaperLib.PFunctor.Mealy.baseFunctor` and `PaperLib.PFunctor.Mealy`: final coalgebra realization
  via `PFunctor.M (Mealy.baseFunctor P)`, with `Mealy.step`, `Mealy.mk`, `Mealy.step_mk`,
  `Mealy.mk_step`, `Mealy.stepEquiv`, `Mealy.ext_step`, `Mealy.bisim`, and `Mealy.corec`
  (`Mealy.step_corec`, `Mealy.corec_unique`);
- `PaperLib.PFunctor.Mealy.sum`, `PaperLib.PFunctor.Mealy.sumFst`, `PaperLib.PFunctor.Mealy.sumSnd`,
  `PaperLib.PFunctor.Mealy.sigma`, and `PaperLib.PFunctor.Mealy.zero`: coproduct and empty-domain
  Mealy machines, left-inverse projections, injectivity (`Mealy.sum_injective`), boundary
  equivalences (`Mealy.sumEquivOfIsEmptyLeft`, `Mealy.sumEquivOfIsEmptyRight`,
  `Mealy.decoupledSumEquiv`), and `Mealy.instUniqueZero`;
- `PaperLib.PFunctor.Free.runMealy`: execution of interaction trees `Free P C` on Mealy machines;
- `PaperLib.PFunctor.Impl.toMealy`: contravariant action of `Impl P Q` on Mealy machines
  (`Free.runMealy_interpret`, `Impl.toMealy_id`, `Impl.toMealy_comp`, `Impl.toMealy_ofLens_step`,
  `Impl.toMealy_sum`);
- `PaperLib.PFunctor.Mealy.not_surjective_sum_bool`, `PaperLib.PFunctor.Mealy.not_surjective_sum`,
  `PaperLib.PFunctor.Mealy.not_nonempty_sumEquiv_cantor`, and
  `PaperLib.PFunctor.Mealy.not_nonempty_sumEquiv`: formal counterexamples showing `Mealy.sum` is
  not surjective and `Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q` fails in general.

## Main declarations

- `PaperLib.PFunctor.Mealy.baseFunctor`, `PaperLib.PFunctor.Mealy`, `PaperLib.PFunctor.Mealy.step`,
  `PaperLib.PFunctor.Mealy.mk`, `PaperLib.PFunctor.Mealy.step_mk`,
  `PaperLib.PFunctor.Mealy.mk_step`, `PaperLib.PFunctor.Mealy.stepEquiv`,
  `PaperLib.PFunctor.Mealy.ext_step`, `PaperLib.PFunctor.Mealy.bisim`,
  `PaperLib.PFunctor.Mealy.corec`, `PaperLib.PFunctor.Mealy.step_corec`,
  `PaperLib.PFunctor.Mealy.corec_unique`.
- `PaperLib.PFunctor.Mealy.sum`, `PaperLib.PFunctor.Mealy.sum_step_inl`,
  `PaperLib.PFunctor.Mealy.sum_step_inr`, `PaperLib.PFunctor.Mealy.sumFst`,
  `PaperLib.PFunctor.Mealy.sumSnd`, `PaperLib.PFunctor.Mealy.sumFst_sum`,
  `PaperLib.PFunctor.Mealy.sumSnd_sum`, `PaperLib.PFunctor.Mealy.sum_injective`,
  `PaperLib.PFunctor.Mealy.decoupledSumEquiv`, `PaperLib.PFunctor.Mealy.sumEquivOfIsEmptyLeft`,
  `PaperLib.PFunctor.Mealy.sumEquivOfIsEmptyRight`, `PaperLib.PFunctor.Mealy.sigma`,
  `PaperLib.PFunctor.Mealy.sigma_step`, `PaperLib.PFunctor.Mealy.zero`,
  `PaperLib.PFunctor.Mealy.instUniqueZero`, `PaperLib.PFunctor.Mealy.zeroEquiv`.
- `PaperLib.PFunctor.Free.runMealy`, `PaperLib.PFunctor.Free.runMealy_pure`,
  `PaperLib.PFunctor.Free.runMealy_callBind`, `PaperLib.PFunctor.Free.runMealy_call`,
  `PaperLib.PFunctor.Free.runMealy_bind`, `PaperLib.PFunctor.Free.runMealy_map`,
  `PaperLib.PFunctor.Free.runMealy_liftSumInl`, `PaperLib.PFunctor.Free.runMealy_liftSumInr`,
  `PaperLib.PFunctor.Free.runMealy_liftSigma`, `PaperLib.PFunctor.Free.runMealy_liftSigma_proj`.
- `PaperLib.PFunctor.Impl.toMealy`, `PaperLib.PFunctor.Impl.toMealy_step`,
  `PaperLib.PFunctor.Free.runMealy_interpret`, `PaperLib.PFunctor.Impl.toMealy_id`,
  `PaperLib.PFunctor.Impl.toMealy_id_fn`, `PaperLib.PFunctor.Impl.toMealy_comp`,
  `PaperLib.PFunctor.Impl.toMealy_ofLens_step`, `PaperLib.PFunctor.Impl.toMealy_sum`.
- `PaperLib.PFunctor.Mealy.not_surjective_sum_bool`, `PaperLib.PFunctor.Mealy.not_surjective_sum`,
  `PaperLib.PFunctor.Mealy.not_nonempty_sumEquiv_cantor`,
  `PaperLib.PFunctor.Mealy.not_nonempty_sumEquiv`.
-/

public section

namespace PaperLib.PFunctor

open _root_.PFunctor

universe uA uB uC uD uE uF v w

section MealyCoalgebra

/-- Base polynomial functor `X ↦ (∀ a : P.A, P.B a) × (P.A → X)` whose final coalgebra realizes
Mealy machines over `P : PFunctor.{uA, uB}`. -/
@[expose, implicit_reducible]
def Mealy.baseFunctor (P : _root_.PFunctor.{uA, uB}) : _root_.PFunctor.{max uA uB, uA} where
  A := ∀ a : P.A, P.B a
  B _ := P.A

@[simp, grind =] lemma Mealy.baseFunctor_A (P : _root_.PFunctor.{uA, uB}) :
    (Mealy.baseFunctor P).A = (∀ a : P.A, P.B a) := rfl

@[simp, grind =] lemma Mealy.baseFunctor_B (P : _root_.PFunctor.{uA, uB}) (f : ∀ a : P.A, P.B a) :
    (Mealy.baseFunctor P).B f = P.A := rfl

/-- A Mealy machine (causal stateful transition system) over `P : PFunctor.{uA, uB}`, realized
as an element of the final coalgebra `PFunctor.M (Mealy.baseFunctor P)`. -/
@[ext]
structure Mealy (P : _root_.PFunctor.{uA, uB}) : Type (max uA uB) where
  ofRaw ::
  /-- Underlying tree in the final coalgebra of `Mealy.baseFunctor P`. -/
  raw : _root_.PFunctor.M (Mealy.baseFunctor P)

namespace Mealy

variable {P : _root_.PFunctor.{uA, uB}}

/-- One-step transition of `m : Mealy P` on query `a : P.A`, returning an output in `P.B a` and
the updated successor state in `Mealy P`. -/
@[expose]
def step (m : Mealy P) (a : P.A) : P.B a × Mealy P :=
  (Obj.fst (_root_.PFunctor.M.dest m.raw) a, ⟨Obj.snd (_root_.PFunctor.M.dest m.raw) a⟩)

/-- Coinductive constructor assembling a Mealy machine `Mealy P` from a transition map
`f : ∀ a : P.A, P.B a × Mealy P`. -/
@[expose]
def mk (f : ∀ a : P.A, P.B a × Mealy P) : Mealy P where
  raw := _root_.PFunctor.M.mk (Obj.mk (fun a ↦ (f a).1) (fun a ↦ (f a).2.raw))

/-- Computation rule for `Mealy.step` applied to `Mealy.mk`. -/
@[simp, grind =] theorem step_mk (f : ∀ a : P.A, P.B a × Mealy P) (a : P.A) :
    (mk f).step a = f a := by
  dsimp only [step, mk]
  rw [_root_.PFunctor.M.dest_mk]
  rfl

/-- Eta expansion rule for `Mealy.mk` and `Mealy.step`. -/
@[simp, grind =] theorem mk_step (m : Mealy P) : mk m.step = m := by
  ext
  dsimp only [mk, step]
  exact _root_.PFunctor.M.mk_dest m.raw

variable (P) in
/-- Structure isomorphism identifying `Mealy P` with `(a : P.A) → P.B a × Mealy P`. -/
@[expose]
def stepEquiv : Mealy P ≃ ∀ a : P.A, P.B a × Mealy P where
  toFun := step
  invFun := mk
  left_inv := mk_step
  right_inv f := funext (step_mk f)

@[simp, grind =] lemma stepEquiv_apply (m : Mealy P) (a : P.A) :
    stepEquiv P m a = m.step a := rfl

@[simp, grind =] lemma stepEquiv_symm_apply (f : ∀ a : P.A, P.B a × Mealy P) :
    (stepEquiv P).symm f = mk f := rfl

/-- Stepwise extensionality: two machines in `Mealy P` are equal if their `step` transitions
agree on every query `a : P.A`. -/
@[ext]
theorem ext_step {m₁ m₂ : Mealy P} (h : ∀ a : P.A, m₁.step a = m₂.step a) : m₁ = m₂ := by
  calc m₁ = mk m₁.step := (mk_step m₁).symm
    _ = mk m₂.step := congrArg mk (funext h)
    _ = m₂ := mk_step m₂

/-- Coinduction (bisimulation) principle for `Mealy P`: any relation `R` preserved by `step`
(equal outputs and `R`-related successor states for all `a : P.A`) implies equality. -/
theorem bisim (R : Mealy P → Mealy P → Prop)
    (h : ∀ m₁ m₂, R m₁ m₂ → ∀ a : P.A,
      (m₁.step a).1 = (m₂.step a).1 ∧ R (m₁.step a).2 (m₂.step a).2) :
    ∀ m₁ m₂, R m₁ m₂ → m₁ = m₂ := by
  intro m₁ m₂ hm
  apply Mealy.ext
  refine _root_.PFunctor.M.bisim (fun x y ↦ R ⟨x⟩ ⟨y⟩) (fun x y hxy ↦ ?_) m₁.raw m₂.raw hm
  refine ⟨Obj.fst (_root_.PFunctor.M.dest x), Obj.snd (_root_.PFunctor.M.dest x),
    Obj.snd (_root_.PFunctor.M.dest y), rfl, ?_, fun a ↦ (h ⟨x⟩ ⟨y⟩ hxy a).2⟩
  have hfst : Obj.fst (_root_.PFunctor.M.dest x) = Obj.fst (_root_.PFunctor.M.dest y) :=
    funext fun a ↦ (h ⟨x⟩ ⟨y⟩ hxy a).1
  rw [hfst]
  exact (Obj.eta (_root_.PFunctor.M.dest y)).symm

/-- Corecursor (anamorphism) for `Mealy P` from state space `S : Type w` and transition map
`stepS : S → ∀ a : P.A, P.B a × S`. -/
@[expose]
def corec {S : Type w} (stepS : S → ∀ a : P.A, P.B a × S) (s : S) : Mealy P where
  raw := _root_.PFunctor.M.corec
    (fun s' ↦ Obj.mk (fun a ↦ (stepS s' a).1) (fun a ↦ (stepS s' a).2)) s

/-- Computation rule for `Mealy.step` applied to `Mealy.corec`. -/
@[simp, grind =] theorem step_corec {S : Type w}
    (stepS : S → ∀ a : P.A, P.B a × S) (s : S) (a : P.A) :
    (corec stepS s).step a = ((stepS s a).1, corec stepS (stepS s a).2) := by
  dsimp only [step, corec]
  rw [_root_.PFunctor.M.dest_corec, _root_.PFunctor.map_eq]
  rfl

/-- Universal property (uniqueness) of `Mealy.corec`. -/
theorem corec_unique {S : Type w} (stepS : S → ∀ a : P.A, P.B a × S) (f : S → Mealy P)
    (h : ∀ (s : S) (a : P.A), (f s).step a = ((stepS s a).1, f (stepS s a).2)) :
    f = corec stepS := by
  funext s
  apply bisim (fun m₁ m₂ ↦ ∃ s', m₁ = f s' ∧ m₂ = corec stepS s')
  · rintro _ _ ⟨s', rfl, rfl⟩ a
    rw [h s' a, step_corec]
    exact ⟨rfl, ⟨(stepS s' a).2, rfl, rfl⟩⟩
  · exact ⟨s, rfl, rfl⟩

end Mealy

end MealyCoalgebra

section MealyCoproducts

namespace Mealy

section SumMachines

variable {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}

/-- Coproduct (disjoint-query composition) of `m₁ : Mealy P` and `m₂ : Mealy Q`, routing
`Sum.inl a` to `m₁` and `Sum.inr c` to `m₂` while preserving the other component's state. -/
@[expose]
def sum (m₁ : Mealy P) (m₂ : Mealy Q) : Mealy (PFunctor.sum P Q) :=
  corec (S := Mealy P × Mealy Q)
    (fun p q ↦ match (q : P.A ⊕ Q.A) with
      | .inl a => ((p.1.step a).1, ((p.1.step a).2, p.2))
      | .inr c => ((p.2.step c).1, (p.1, (p.2.step c).2)))
    (m₁, m₂)

/-- Left transition rule for `Mealy.sum`. -/
@[simp, grind =] theorem sum_step_inl (m₁ : Mealy P) (m₂ : Mealy Q) (a : P.A) :
    (m₁.sum m₂).step (Sum.inl a) = ((m₁.step a).1, (m₁.step a).2.sum m₂) := by
  dsimp only [sum]
  exact step_corec (P := PFunctor.sum P Q) _ (m₁, m₂) (Sum.inl a)

/-- Right transition rule for `Mealy.sum`. -/
@[simp, grind =] theorem sum_step_inr (m₁ : Mealy P) (m₂ : Mealy Q) (c : Q.A) :
    (m₁.sum m₂).step (Sum.inr c) = ((m₂.step c).1, m₁.sum (m₂.step c).2) := by
  dsimp only [sum]
  exact step_corec (P := PFunctor.sum P Q) _ (m₁, m₂) (Sum.inr c)

/-- Left projection of `m : Mealy (PFunctor.sum P Q)` obtained by restricting to `Sum.inl`
queries. -/
@[expose]
def sumFst (m : Mealy (PFunctor.sum P Q)) : Mealy P :=
  corec (fun m' a ↦ ((m'.step (Sum.inl a)).1, (m'.step (Sum.inl a)).2)) m

/-- Right projection of `m : Mealy (PFunctor.sum P Q)` obtained by restricting to `Sum.inr`
queries. -/
@[expose]
def sumSnd (m : Mealy (PFunctor.sum P Q)) : Mealy Q :=
  corec (fun m' c ↦ ((m'.step (Sum.inr c)).1, (m'.step (Sum.inr c)).2)) m

@[simp, grind =] theorem sumFst_step (m : Mealy (PFunctor.sum P Q)) (a : P.A) :
    m.sumFst.step a = ((m.step (Sum.inl a)).1, (m.step (Sum.inl a)).2.sumFst) := by
  dsimp only [sumFst]
  exact step_corec _ m a

@[simp, grind =] theorem sumSnd_step (m : Mealy (PFunctor.sum P Q)) (c : Q.A) :
    m.sumSnd.step c = ((m.step (Sum.inr c)).1, (m.step (Sum.inr c)).2.sumSnd) := by
  dsimp only [sumSnd]
  exact step_corec _ m c

/-- Left retraction law: projecting `m₁.sum m₂` onto `P` recovers `m₁`. -/
@[simp, grind =] theorem sumFst_sum (m₁ : Mealy P) (m₂ : Mealy Q) :
    (m₁.sum m₂).sumFst = m₁ := by
  apply bisim (fun x y ↦ ∃ z : Mealy Q, x = (y.sum z).sumFst)
  · rintro _ y ⟨z, rfl⟩ a
    simp only [sumFst_step, sum_step_inl]
    exact ⟨trivial, ⟨z, rfl⟩⟩
  · exact ⟨m₂, rfl⟩

/-- Right retraction law: projecting `m₁.sum m₂` onto `Q` recovers `m₂`. -/
@[simp, grind =] theorem sumSnd_sum (m₁ : Mealy P) (m₂ : Mealy Q) :
    (m₁.sum m₂).sumSnd = m₂ := by
  apply bisim (fun x y ↦ ∃ z : Mealy P, x = (z.sum y).sumSnd)
  · rintro _ y ⟨z, rfl⟩ c
    simp only [sumSnd_step, sum_step_inr]
    exact ⟨trivial, ⟨z, rfl⟩⟩
  · exact ⟨m₁, rfl⟩

/-- Injectivity of `Mealy.sum` in both machine arguments. -/
theorem sum_injective {m₁ n₁ : Mealy P} {m₂ n₂ : Mealy Q}
    (h : m₁.sum m₂ = n₁.sum n₂) : m₁ = n₁ ∧ m₂ = n₂ :=
  ⟨by rw [← sumFst_sum m₁ m₂, h, sumFst_sum], by rw [← sumSnd_sum m₁ m₂, h, sumSnd_sum]⟩

variable (P Q) in
/-- Equivalence between decoupled sum Mealy machines and `Mealy P × Mealy Q`. -/
@[expose]
def decoupledSumEquiv :
    { m : Mealy (PFunctor.sum P Q) // m = m.sumFst.sum m.sumSnd } ≃ Mealy P × Mealy Q where
  toFun m := (m.1.sumFst, m.1.sumSnd)
  invFun p := ⟨p.1.sum p.2, by simp only [sumFst_sum, sumSnd_sum]⟩
  left_inv m := Subtype.ext m.2.symm
  right_inv p := Prod.ext (sumFst_sum p.1 p.2) (sumSnd_sum p.1 p.2)

@[simp, grind =] lemma decoupledSumEquiv_apply
    (m : { m : Mealy (PFunctor.sum P Q) // m = m.sumFst.sum m.sumSnd }) :
    decoupledSumEquiv P Q m = (m.1.sumFst, m.1.sumSnd) := rfl

@[simp, grind =] lemma decoupledSumEquiv_symm_apply (p : Mealy P × Mealy Q) :
    ((decoupledSumEquiv P Q).symm p).1 = p.1.sum p.2 := rfl

private theorem subsingleton_of_isEmpty {R : _root_.PFunctor.{uA, uB}} [IsEmpty R.A] :
    Subsingleton (Mealy R) :=
  ⟨fun _ _ ↦ ext_step (fun a ↦ isEmptyElim a)⟩

section
variable (P Q)

/-- Reconstruction of a sum Mealy machine from its projections when `P.A` is empty. -/
theorem sum_sumFst_sumSnd_of_isEmptyLeft [IsEmpty P.A] (m : Mealy (PFunctor.sum P Q)) :
    m.sumFst.sum m.sumSnd = m := by
  have hsub : Subsingleton (Mealy P) := subsingleton_of_isEmpty
  apply bisim (fun x y ↦ x = y.sumFst.sum y.sumSnd)
  · rintro _ y rfl q
    cases q with
    | inl a => exact isEmptyElim a
    | inr c =>
      simp only [sum_step_inr, sumSnd_step]
      refine ⟨trivial, ?_⟩
      rw [hsub.elim y.sumFst (y.step (Sum.inr c)).2.sumFst]
  · rfl

/-- Reconstruction of a sum Mealy machine from its projections when `Q.A` is empty. -/
theorem sum_sumFst_sumSnd_of_isEmptyRight [IsEmpty Q.A] (m : Mealy (PFunctor.sum P Q)) :
    m.sumFst.sum m.sumSnd = m := by
  have hsub : Subsingleton (Mealy Q) := subsingleton_of_isEmpty
  apply bisim (fun x y ↦ x = y.sumFst.sum y.sumSnd)
  · rintro _ y rfl q
    cases q with
    | inl a =>
      simp only [sum_step_inl, sumFst_step]
      refine ⟨trivial, ?_⟩
      rw [hsub.elim y.sumSnd (y.step (Sum.inl a)).2.sumSnd]
    | inr c => exact isEmptyElim c
  · rfl

/-- Canonical equivalence `Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q` when `IsEmpty P.A`. -/
@[expose]
def sumEquivOfIsEmptyLeft [IsEmpty P.A] : Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q where
  toFun m := (m.sumFst, m.sumSnd)
  invFun p := p.1.sum p.2
  left_inv := sum_sumFst_sumSnd_of_isEmptyLeft P Q
  right_inv p := Prod.ext (sumFst_sum p.1 p.2) (sumSnd_sum p.1 p.2)

@[simp, grind =] lemma sumEquivOfIsEmptyLeft_apply [IsEmpty P.A] (m : Mealy (PFunctor.sum P Q)) :
    sumEquivOfIsEmptyLeft P Q m = (m.sumFst, m.sumSnd) := rfl

@[simp, grind =] lemma sumEquivOfIsEmptyLeft_symm_apply [IsEmpty P.A] (p : Mealy P × Mealy Q) :
    (sumEquivOfIsEmptyLeft P Q).symm p = p.1.sum p.2 := rfl

/-- Canonical equivalence `Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q` when `IsEmpty Q.A`. -/
@[expose]
def sumEquivOfIsEmptyRight [IsEmpty Q.A] : Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q where
  toFun m := (m.sumFst, m.sumSnd)
  invFun p := p.1.sum p.2
  left_inv := sum_sumFst_sumSnd_of_isEmptyRight P Q
  right_inv p := Prod.ext (sumFst_sum p.1 p.2) (sumSnd_sum p.1 p.2)

@[simp, grind =] lemma sumEquivOfIsEmptyRight_apply [IsEmpty Q.A] (m : Mealy (PFunctor.sum P Q)) :
    sumEquivOfIsEmptyRight P Q m = (m.sumFst, m.sumSnd) := rfl

@[simp, grind =] lemma sumEquivOfIsEmptyRight_symm_apply [IsEmpty Q.A] (p : Mealy P × Mealy Q) :
    (sumEquivOfIsEmptyRight P Q).symm p = p.1.sum p.2 := rfl

end

end SumMachines

/-- Indexed product of a family `m : ∀ u : U, Mealy (P u)` into `Mealy (PFunctor.sigma U P)`,
updating only the queried component `u` at each step. -/
@[expose]
def sigma {U : Type w} [DecidableEq U] {P : U → _root_.PFunctor.{uA, uB}}
    (m : ∀ u : U, Mealy (P u)) : Mealy (PFunctor.sigma U P) :=
  corec (S := ∀ u : U, Mealy (P u))
    (fun m' ua ↦ ((m' ua.1).step ua.2 |>.1, Function.update m' ua.1 ((m' ua.1).step ua.2).2))
    m

/-- Step computation rule for `Mealy.sigma`. -/
@[simp, grind =] theorem sigma_step {U : Type w} [DecidableEq U] {P : U → _root_.PFunctor.{uA, uB}}
    (m : ∀ u : U, Mealy (P u)) (u : U) (a : (P u).A) :
    (sigma m).step (Sigma.mk u a) =
      (((m u).step a).1, sigma (Function.update m u ((m u).step a).2)) := by
  dsimp only [sigma]
  exact step_corec (P := PFunctor.sigma U P) _ m (Sigma.mk u a)

/-- The unique Mealy machine over the initial empty polynomial functor `PFunctor.zero`. -/
@[expose]
def zero : Mealy PFunctor.zero.{uA, uB} :=
  corec (S := Unit) (fun _ a ↦ PEmpty.elim a) ()

/-- Uniqueness instance for `Mealy PFunctor.zero`. -/
instance instUniqueZero : Unique (Mealy PFunctor.zero.{uA, uB}) where
  default := Mealy.zero.{uA, uB}
  uniq _ := ext_step (fun a ↦ PEmpty.elim a)

/-- Canonical equivalence identifying `Mealy PFunctor.zero` with `Unit`. -/
@[expose]
def zeroEquiv : Mealy PFunctor.zero.{uA, uB} ≃ Unit where
  toFun _ := ()
  invFun _ := Mealy.zero.{uA, uB}
  left_inv x := (Unique.eq_default x).symm
  right_inv _ := rfl

@[simp, grind =] lemma zeroEquiv_apply (m : Mealy PFunctor.zero.{uA, uB}) :
    zeroEquiv m = () := rfl

@[simp, grind =] lemma zeroEquiv_symm_apply (u : Unit) :
    (zeroEquiv.{uA, uB}).symm u = Mealy.zero.{uA, uB} := rfl

end Mealy

end MealyCoproducts

section FreeExecution

variable {P : _root_.PFunctor.{uA, uB}}

/-- Execute an interaction tree `x : Free P C` on a Mealy machine `m : Mealy P`, threading the
machine state through each call to return a leaf value in `C` and the updated Mealy machine. -/
@[expose]
def Free.runMealy {C : Type v} : Free P C → Mealy P → C × Mealy P
  | .pure c, m => (c, m)
  | .callBind a k, m => Free.runMealy (k (m.step a).1) (m.step a).2

@[simp, grind =] lemma Free.runMealy_pure {C : Type v} (c : C) (m : Mealy P) :
    Free.runMealy (.pure c) m = (c, m) := rfl

@[simp, grind =] lemma Free.runMealy_callBind {C : Type v}
    (a : P.A) (k : P.B a → Free P C) (m : Mealy P) :
    Free.runMealy (.callBind a k) m = Free.runMealy (k (m.step a).1) (m.step a).2 := rfl

@[simp, grind =] lemma Free.runMealy_call (a : P.A) (m : Mealy P) :
    Free.runMealy (Free.call a) m = m.step a := rfl

/-- Execution of interaction trees on a Mealy machine respects monadic `bind`. -/
@[simp, grind =] theorem Free.runMealy_bind {C : Type v} {D : Type w}
    (x : Free P C) (k : C → Free P D) (m : Mealy P) :
    Free.runMealy (x.bind k) m =
      Free.runMealy (k (Free.runMealy x m).1) (Free.runMealy x m).2 := by
  induction x generalizing m with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.callBind_bind, Free.runMealy_callBind, Free.runMealy_callBind]
    exact ih (m.step a).1 (m.step a).2

/-- Execution of `Free.map f x` applies `f` to the returned value with the same final state. -/
@[simp, grind =] theorem Free.runMealy_map {C : Type v} {D : Type w}
    (f : C → D) (x : Free P C) (m : Mealy P) :
    Free.runMealy (x.map f) m = (f (Free.runMealy x m).1, (Free.runMealy x m).2) := by
  induction x generalizing m with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.map_callBind, Free.runMealy_callBind, Free.runMealy_callBind]
    exact ih (m.step a).1 (m.step a).2

/-- Running `Free.liftSumInl x` on `m₁.sum m₂` advances only `m₁` and leaves `m₂` unchanged. -/
@[simp, grind =] theorem Free.runMealy_liftSumInl {Q : _root_.PFunctor.{uC, uB}} {C : Type v}
    (x : Free P C) (m₁ : Mealy P) (m₂ : Mealy Q) :
    Free.runMealy (Free.liftSumInl (Q := Q) x) (m₁.sum m₂) =
      ((Free.runMealy x m₁).1, (Free.runMealy x m₁).2.sum m₂) := by
  induction x generalizing m₁ with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.liftSumInl_callBind, Free.runMealy_callBind, Mealy.sum_step_inl,
      Free.runMealy_callBind]
    exact ih (m₁.step a).1 (m₁.step a).2

/-- Running `Free.liftSumInr y` on `m₁.sum m₂` advances only `m₂` and leaves `m₁` unchanged. -/
@[simp, grind =] theorem Free.runMealy_liftSumInr {Q : _root_.PFunctor.{uC, uB}} {C : Type v}
    (y : Free Q C) (m₁ : Mealy P) (m₂ : Mealy Q) :
    Free.runMealy (Free.liftSumInr (P := P) y) (m₁.sum m₂) =
      ((Free.runMealy y m₂).1, m₁.sum (Free.runMealy y m₂).2) := by
  induction y generalizing m₂ with
  | pure _ => rfl
  | callBind c cont ih =>
    rw [Free.liftSumInr_callBind, Free.runMealy_callBind, Mealy.sum_step_inr,
      Free.runMealy_callBind]
    exact ih (m₂.step c).1 (m₂.step c).2

omit P in
/-- Running `Free.liftSigma u x` on `Mealy.sigma m` updates only component `u` of `m`. -/
@[simp, grind =] theorem Free.runMealy_liftSigma {U : Type w} [DecidableEq U]
    {F : U → _root_.PFunctor.{uA, uB}} {C : Type v} (u : U) (x : Free (F u) C)
    (m : ∀ v : U, Mealy (F v)) :
    Free.runMealy (Free.liftSigma u x) (Mealy.sigma m) =
      ((Free.runMealy x (m u)).1,
        Mealy.sigma (Function.update m u (Free.runMealy x (m u)).2)) := by
  induction x generalizing m with
  | pure c =>
    simp only [Free.liftSigma_pure, Free.runMealy_pure, Function.update_eq_self]
  | callBind a cont ih =>
    rw [Free.liftSigma_callBind, Free.runMealy_callBind, Mealy.sigma_step, Free.runMealy_callBind]
    rw [ih ((m u).step a).1 (Function.update m u ((m u).step a).2)]
    simp only [Function.update_self, Function.update_idem]

end FreeExecution

section ImplFunctoriality

section

variable {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}

/-- Contravariant action of `f : Impl P Q` on Mealy machines, sending `m : Mealy Q` to
`f.toMealy m : Mealy P` by executing `f a` on `m`. -/
@[expose]
def Impl.toMealy (f : Impl P Q) : Mealy Q → Mealy P :=
  Mealy.corec (fun m a ↦ Free.runMealy (f a) m)

/-- One-step transition of `f.toMealy m` on query `a : P.A`. -/
@[simp, grind =] theorem Impl.toMealy_step (f : Impl P Q) (m : Mealy Q) (a : P.A) :
    (f.toMealy m).step a = ((Free.runMealy (f a) m).1, f.toMealy (Free.runMealy (f a) m).2) := by
  dsimp only [Impl.toMealy]
  exact Mealy.step_corec (fun m' a' ↦ Free.runMealy (f a') m') m a

/-- Execution of `x : Free P C` on `g.toMealy m` in terms of `x.interpret g` on `m`. -/
theorem Free.runMealy_interpret {C : Type v} (x : Free P C) (g : Impl P Q) (m : Mealy Q) :
    Free.runMealy x (g.toMealy m) =
      ((Free.runMealy (x.interpret g) m).1, g.toMealy (Free.runMealy (x.interpret g) m).2) := by
  induction x generalizing m with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.interpret_callBind, Free.runMealy_bind, Free.runMealy_callBind, Impl.toMealy_step]
    exact ih (Free.runMealy (g a) m).1 (Free.runMealy (g a) m).2

/-- Contravariant functoriality of `Impl.toMealy` with respect to `Impl.comp`. -/
@[simp, grind =] theorem Impl.toMealy_comp {R : _root_.PFunctor.{uE, uF}}
    (f : Impl P Q) (g : Impl Q R) (m : Mealy R) :
    (Impl.comp f g).toMealy m = f.toMealy (g.toMealy m) := by
  have h : (fun m' ↦ f.toMealy (g.toMealy m')) = (Impl.comp f g).toMealy := by
    refine Mealy.corec_unique _ (fun m' ↦ f.toMealy (g.toMealy m')) (fun m' a ↦ ?_)
    rw [Impl.toMealy_step, Impl.comp_apply, Free.runMealy_interpret]
  exact (congrFun h m).symm

/-- One-step transition of `(Impl.ofLens ℓ).toMealy m` for a lens `ℓ : Lens P Q`. -/
theorem Impl.toMealy_ofLens_step (ℓ : Lens P Q) (m : Mealy Q) (a : P.A) :
    ((Impl.ofLens ℓ).toMealy m).step a =
      (ℓ.bwd a (m.step (ℓ.fwd a)).1, (Impl.ofLens ℓ).toMealy (m.step (ℓ.fwd a)).2) := by
  rw [Impl.toMealy_step, Impl.ofLens_apply, Free.runMealy_callBind, Free.runMealy_pure]

end

/-- Pointwise identity law for `Impl.toMealy`. -/
@[simp, grind =] theorem Impl.toMealy_id (P : _root_.PFunctor.{uA, uB}) (m : Mealy P) :
    (Impl.id P).toMealy m = m := by
  have h : (_root_.id : Mealy P → Mealy P) = (Impl.id P).toMealy :=
    Mealy.corec_unique Mealy.step _root_.id (fun _ _ ↦ rfl)
  exact (congrFun h m).symm

/-- Function-level identity law for `Impl.toMealy`. -/
theorem Impl.toMealy_id_fn (P : _root_.PFunctor.{uA, uB}) :
    (Impl.id P).toMealy = _root_.id :=
  funext (Impl.toMealy_id P)

/-- Projection law for running `Free.liftSigma u x` on `Mealy (PFunctor.sigma U P)` without
decidable equality on `U`. -/
theorem Free.runMealy_liftSigma_proj {U : Type w} {P : U → _root_.PFunctor.{uA, uB}} {C : Type v}
    (u : U) (x : Free (P u) C) (m : Mealy (PFunctor.sigma U P)) :
    Prod.map id (Impl.toMealy (Impl.ofLens (sigma.inl u)))
        (Free.runMealy (Free.liftSigma u x) m) =
      Free.runMealy x (Impl.toMealy (Impl.ofLens (sigma.inl u)) m) := by
  induction x generalizing m with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.liftSigma_callBind, Free.runMealy_callBind, Free.runMealy_callBind,
      Impl.toMealy_ofLens_step]
    exact ih (m.step (Sigma.mk u a)).1 (m.step (Sigma.mk u a)).2

/-- Compatibility of `Impl.toMealy` with binary coproducts (`Impl.sum` and `Mealy.sum`). -/
@[simp, grind =] theorem Impl.toMealy_sum {P₁ : _root_.PFunctor.{uA, uB}}
    {P₂ : _root_.PFunctor.{uC, uB}} {Q₁ : _root_.PFunctor.{uD, uE}}
    {Q₂ : _root_.PFunctor.{uF, uE}}
    (f : Impl P₁ Q₁) (g : Impl P₂ Q₂) (m₁ : Mealy Q₁) (m₂ : Mealy Q₂) :
    (Impl.sum f g).toMealy (m₁.sum m₂) = (f.toMealy m₁).sum (g.toMealy m₂) := by
  apply Mealy.bisim (fun x y ↦
    ∃ (n₁ : Mealy Q₁) (n₂ : Mealy Q₂),
      x = (Impl.sum f g).toMealy (n₁.sum n₂) ∧ y = (f.toMealy n₁).sum (g.toMealy n₂))
  · rintro _ _ ⟨n₁, n₂, rfl, rfl⟩ q
    cases q with
    | inl a =>
      simp only [Impl.toMealy_step, Impl.sum_inl, Free.runMealy_liftSumInl,
        Mealy.sum_step_inl]
      exact ⟨trivial, ⟨(Free.runMealy (f a) n₁).2, n₂, rfl, rfl⟩⟩
    | inr c =>
      simp only [Impl.toMealy_step, Impl.sum_inr, Free.runMealy_liftSumInr,
        Mealy.sum_step_inr]
      exact ⟨trivial, ⟨n₁, (Free.runMealy (g c) n₂).2, rfl, rfl⟩⟩
  · exact ⟨m₁, m₂, rfl, rfl⟩

end ImplFunctoriality

section SumCounterexamples

/-- Explicit witness refuting surjectivity of `Mealy.sum`: for `P = ⟨PUnit, fun _ ↦ Bool⟩`,
there exists a coupled machine in `Mealy (PFunctor.sum P P)` whose `.inr ()` output flips after an
`.inl ()` query, which no decoupled machine `m₁.sum m₂` can exhibit. -/
theorem Mealy.not_surjective_sum_bool :
    let P : _root_.PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ Bool⟩
    ¬ Function.Surjective (fun p : Mealy P × Mealy P ↦ p.1.sum p.2) := by
  intro P hsurj
  let m : Mealy (PFunctor.sum P P) := Mealy.corec (S := Bool)
    (fun s q ↦ match (q : PUnit ⊕ PUnit) with | .inl _ => (true, true) | .inr _ => (s, s)) false
  obtain ⟨⟨m₁, m₂⟩, hm⟩ := hsurj m
  have h1 : (m.step (Sum.inr PUnit.unit)).1 = false := by dsimp only [m]; rw [Mealy.step_corec]
  have h2 : ((m.step (Sum.inl PUnit.unit)).2.step (Sum.inr PUnit.unit)).1 = true := by
    dsimp only [m]; rw [Mealy.step_corec, Mealy.step_corec]
  rw [← hm, Mealy.sum_step_inr] at h1
  rw [← hm, Mealy.sum_step_inl, Mealy.sum_step_inr] at h2
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Existential form of `Mealy.not_surjective_sum_bool` showing `Mealy.sum` is not surjective
in general. -/
theorem Mealy.not_surjective_sum :
    ∃ (P : _root_.PFunctor.{0, 0}) (Q : _root_.PFunctor.{0, 0}),
      ¬ Function.Surjective (fun p : Mealy P × Mealy Q ↦ p.1.sum p.2) :=
  ⟨⟨PUnit, fun _ ↦ Bool⟩, ⟨PUnit, fun _ ↦ Bool⟩, Mealy.not_surjective_sum_bool⟩

/-- Explicit witness refuting a product equivalence `Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q`:
for `P = ⟨PUnit, fun _ ↦ Bool⟩` and `Q = ⟨(ℕ → Bool) → Bool, fun _ ↦ PUnit⟩`,
`Mealy P × Mealy Q` injects into `ℕ → Bool` whereas `(ℕ → Bool) → Bool` injects into
`Mealy (PFunctor.sum P Q)`, contradicting Cantor's theorem. -/
theorem Mealy.not_nonempty_sumEquiv_cantor :
    let P : _root_.PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ Bool⟩
    let Q : _root_.PFunctor.{0, 0} := ⟨(ℕ → Bool) → Bool, fun _ ↦ PUnit⟩
    IsEmpty (Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q) := by
  intro P Q
  refine ⟨fun e ↦ ?_⟩
  classical
  let nthBit (m : Mealy P) (n : ℕ) : Bool :=
    ((Nat.iterate (fun x : Mealy P ↦ (x.step PUnit.unit).2) n m).step PUnit.unit).1
  have hnthInj : Function.Injective nthBit := by
    intro m₁ m₂ h
    apply Mealy.bisim (fun x y ↦ nthBit x = nthBit y)
    · intro x y hxy _
      refine ⟨congrFun hxy 0, funext fun n ↦ ?_⟩
      simpa [nthBit, Function.iterate_succ_apply] using congrFun hxy (n + 1)
    · exact h
  have hsubQ : ∀ n₁ n₂ : Mealy Q, n₁ = n₂ := fun _ _ ↦
    Mealy.ext_step (fun _ ↦ Prod.ext rfl
      (Mealy.bisim (fun _ _ ↦ True) (fun _ _ _ _ ↦ ⟨rfl, trivial⟩) _ _ trivial))
  let enc (f : Q.A → Bool) : Mealy (PFunctor.sum P Q) :=
    Mealy.corec (S := Option Q.A)
      (fun s q ↦ match s, (q : P.A ⊕ Q.A) with
        | none, .inl _ => (true, none)
        | none, .inr x => (PUnit.unit, some x)
        | some x, .inl _ => (f x, some x)
        | some x, .inr _ => (PUnit.unit, some x))
      none
  have hencInj : Function.Injective enc := by
    intro f₁ f₂ h
    funext (x : Q.A)
    have hstep :
        (((enc f₁).step (Sum.inr x : P.A ⊕ Q.A)).2.step (Sum.inl PUnit.unit : P.A ⊕ Q.A)).1 =
          (((enc f₂).step (Sum.inr x : P.A ⊕ Q.A)).2.step (Sum.inl PUnit.unit : P.A ⊕ Q.A)).1 :=
      congrArg (fun m ↦ ((m.step (Sum.inr x : P.A ⊕ Q.A)).2.step
        (Sum.inl PUnit.unit : P.A ⊕ Q.A)).1) h
    dsimp only [enc] at hstep
    rw [Mealy.step_corec, Mealy.step_corec, Mealy.step_corec, Mealy.step_corec] at hstep
    exact hstep
  let toPred : Set (ℕ → Bool) → (Q.A → Bool) :=
    fun S g ↦ decide (∃ a ∈ S, g = fun b ↦ decide (b = a))
  have htoPred : Function.Injective toPred := by
    intro S₁ S₂ hS
    have mem_of_eq :
        ∀ {T₁ T₂ : Set (ℕ → Bool)}, toPred T₁ = toPred T₂ → ∀ a, a ∈ T₁ → a ∈ T₂ := by
      intro T₁ T₂ hT a ha
      let g : Q.A := fun b ↦ decide (b = a)
      have h1 : toPred T₁ g = true := decide_eq_true ⟨a, ha, rfl⟩
      obtain ⟨a', ha', hga'⟩ := of_decide_eq_true ((congrFun hT g).symm.trans h1)
      have haa' : a = a' := of_decide_eq_true ((congrFun hga' a).symm.trans (decide_eq_true rfl))
      exact haa' ▸ ha'
    exact Set.ext (fun a ↦ ⟨mem_of_eq hS a, mem_of_eq hS.symm a⟩)
  let inj : Set (ℕ → Bool) → (ℕ → Bool) := fun S ↦ nthBit (e (enc (toPred S))).1
  have hinj : Function.Injective inj := by
    intro S₁ S₂ hS
    exact htoPred (hencInj (e.injective (Prod.ext (hnthInj hS) (hsubQ _ _))))
  exact Function.cantor_injective inj hinj

/-- Existential form of `Mealy.not_nonempty_sumEquiv_cantor` showing no equivalence
`Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q` exists in general. -/
theorem Mealy.not_nonempty_sumEquiv :
    ∃ (P : _root_.PFunctor.{0, 0}) (Q : _root_.PFunctor.{0, 0}),
      IsEmpty (Mealy (PFunctor.sum P Q) ≃ Mealy P × Mealy Q) :=
  ⟨⟨PUnit, fun _ ↦ Bool⟩, ⟨(ℕ → Bool) → Bool, fun _ ↦ PUnit⟩, Mealy.not_nonempty_sumEquiv_cantor⟩

end SumCounterexamples

end PaperLib.PFunctor
