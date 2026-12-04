module

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# First-Order Ring Interpretation Building Blocks

This module provides reusable parameterized first-order interpretation constructors in
`FirstOrder.Language.ring` (with parameters in `Set.univ`):
1. Parameterized ring term constructors (`rZero`, `rOne`, `rCon`, `rAdd`, `rMul`, `rNeg`, `rSub`,
   `rFinSum`) and ideal membership formulas (`spanMemFormula`) over `Set.univ`.
2. **Quotient ring interpretation** (`interpretable_quotient_of_fg`,
   `interpretable_quotient_of_isNoetherianRing`): every quotient `R ⧸ I` of a commutative ring `R`
   by a finitely generated ideal `I` is $1$-dimensionally interpretable with parameters in `R`.
3. **Finite overring interpretation** (`interpretable_overring_of_mul_subset`): if `S ↪ D` is an
   injective algebra map of integral domains with `S` Noetherian and `c · D ⊆ S` for some nonzero
   `c : S`, then `D` is $1$-dimensionally injectively interpretable with parameters in `S`.
4. **Quadratic norm-1 unit interpretation of `ℤ`** (`interpretable_int_of_quadNormOneGroup`):
   given a commutative ring `D`, parameters `a, b : D`, a commutative ring `B` freely generated
   over `D` by `1` and a root `α` of `X² + a X + b = 0`, and a unit `η : Bˣ` of infinite order
   whose powers `{η ^ n : n ∈ ℤ}` are cut out as `M`-th powers of norm-1 elements and satisfy
   `((η ^ m : Bˣ) - 1) ∣ ((η ^ n : Bˣ) - 1) ↔ m ∣ n`, the ring `ℤ` is $2$-dimensionally
   injectively interpretable with parameters in `D`.

## Main declarations

- `FirstOrder.Ring.rZero`, `FirstOrder.Ring.rOne`, `FirstOrder.Ring.rCon`,
  `FirstOrder.Ring.rAdd`, `FirstOrder.Ring.rMul`, `FirstOrder.Ring.rNeg`,
  `FirstOrder.Ring.rSub`, `FirstOrder.Ring.rFinSum`, `FirstOrder.Ring.spanMemFormula`
- `FirstOrder.Ring.interpretable_quotient_of_fg`,
  `FirstOrder.Ring.interpretable_quotient_of_isNoetherianRing`
- `FirstOrder.Ring.interpretable_overring_of_mul_subset`
- `FirstOrder.Ring.interpretable_int_of_quadNormOneGroup`
-/

@[expose] public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language
open scoped BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### 1. Parameterized ring terms over `Set.univ` -/

section ParamTerms

/-- Zero constant term in `Language.ring[[Set.univ]]`. -/
noncomputable def rZero {R α : Type*} : Language.ring[[(Set.univ : Set R)]].Term α :=
  Term.func (Sum.inl ringFunc.zero) ![]

/-- One constant term in `Language.ring[[Set.univ]]`. -/
noncomputable def rOne {R α : Type*} : Language.ring[[(Set.univ : Set R)]].Term α :=
  Term.func (Sum.inl ringFunc.one) ![]

/-- Parameter constant term naming `c : R` in `Language.ring[[Set.univ]]`. -/
noncomputable def rCon {R α : Type*} (c : R) : Language.ring[[(Set.univ : Set R)]].Term α :=
  (Language.ring.con (⟨c, Set.mem_univ c⟩ : (Set.univ : Set R))).term

/-- Addition of two terms in `Language.ring[[Set.univ]]`. -/
noncomputable def rAdd {R α : Type*}
    (t₁ t₂ : Language.ring[[(Set.univ : Set R)]].Term α) :
    Language.ring[[(Set.univ : Set R)]].Term α :=
  Term.func (Sum.inl ringFunc.add) ![t₁, t₂]

/-- Multiplication of two terms in `Language.ring[[Set.univ]]`. -/
noncomputable def rMul {R α : Type*}
    (t₁ t₂ : Language.ring[[(Set.univ : Set R)]].Term α) :
    Language.ring[[(Set.univ : Set R)]].Term α :=
  Term.func (Sum.inl ringFunc.mul) ![t₁, t₂]

/-- Negation of a term in `Language.ring[[Set.univ]]`. -/
noncomputable def rNeg {R α : Type*}
    (t : Language.ring[[(Set.univ : Set R)]].Term α) :
    Language.ring[[(Set.univ : Set R)]].Term α :=
  Term.func (Sum.inl ringFunc.neg) ![t]

/-- Subtraction `t₁ - t₂` in `Language.ring[[Set.univ]]`. -/
noncomputable def rSub {R α : Type*}
    (t₁ t₂ : Language.ring[[(Set.univ : Set R)]].Term α) :
    Language.ring[[(Set.univ : Set R)]].Term α :=
  rAdd t₁ (rNeg t₂)

/-- Finite sum of terms in `Language.ring[[Set.univ]]`. -/
noncomputable def rFinSum {R α : Type*} :
    {n : ℕ} → (Fin n → Language.ring[[(Set.univ : Set R)]].Term α) →
      Language.ring[[(Set.univ : Set R)]].Term α
  | 0, _ => rZero
  | n + 1, f => rAdd (rFinSum (fun i ↦ f (Fin.castSucc i))) (f (Fin.last n))

@[simp, grind =]
lemma realize_rZero {R α : Type*} [Ring R] (v : α → R) :
    (rZero (R := R) (α := α)).realize v = 0 := rfl

@[simp, grind =]
lemma realize_rOne {R α : Type*} [Ring R] (v : α → R) :
    (rOne (R := R) (α := α)).realize v = 1 := rfl

@[simp, grind =]
lemma realize_rCon {R α : Type*} [Ring R] (c : R) (v : α → R) :
    (rCon c : Language.ring[[(Set.univ : Set R)]].Term α).realize v = c := by
  simp [rCon]

@[simp, grind =]
lemma realize_rAdd {R α : Type*} [Ring R]
    (t₁ t₂ : Language.ring[[(Set.univ : Set R)]].Term α) (v : α → R) :
    (rAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := rfl

@[simp, grind =]
lemma realize_rMul {R α : Type*} [Ring R]
    (t₁ t₂ : Language.ring[[(Set.univ : Set R)]].Term α) (v : α → R) :
    (rMul t₁ t₂).realize v = t₁.realize v * t₂.realize v := rfl

@[simp, grind =]
lemma realize_rNeg {R α : Type*} [Ring R]
    (t : Language.ring[[(Set.univ : Set R)]].Term α) (v : α → R) :
    (rNeg t).realize v = -(t.realize v) := rfl

@[simp, grind =]
lemma realize_rSub {R α : Type*} [Ring R]
    (t₁ t₂ : Language.ring[[(Set.univ : Set R)]].Term α) (v : α → R) :
    (rSub t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  simp [rSub, sub_eq_add_neg]

@[simp, grind =]
lemma realize_rFinSum {R α : Type*} [Ring R] {n : ℕ}
    (f : Fin n → Language.ring[[(Set.univ : Set R)]].Term α) (v : α → R) :
    (rFinSum f).realize v = ∑ i : Fin n, (f i).realize v := by
  induction n with
  | zero => simp [rFinSum]
  | succ n ih => simp [rFinSum, ih, Fin.sum_univ_castSucc]

/-- Formula expressing `t ∈ Ideal.span (Set.range gens)` in `Language.ring[[Set.univ]]`. -/
noncomputable def spanMemFormula {R α : Type*} {n : ℕ} (gens : Fin n → R)
    (t : Language.ring[[(Set.univ : Set R)]].Term α) :
    Language.ring[[(Set.univ : Set R)]].Formula α :=
  (Term.equal (t.relabel Sum.inl)
    (rFinSum fun i : Fin n ↦ rMul (Term.var (Sum.inr i)) (rCon (gens i)))).iExs (Fin n)

@[simp, grind =]
lemma realize_spanMemFormula_iff {R α : Type*} [CommRing R] {n : ℕ} (gens : Fin n → R)
    (t : Language.ring[[(Set.univ : Set R)]].Term α) (v : α → R) :
    (spanMemFormula gens t).Realize v ↔ t.realize v ∈ Ideal.span (Set.range gens) := by
  rw [spanMemFormula, Formula.realize_iExs, Ideal.mem_span_range_iff_exists_fun]
  refine exists_congr fun c ↦ ?_
  simp only [Formula.realize_equal, Term.realize_relabel, realize_rFinSum, realize_rMul,
    Term.realize_var, Sum.elim_inr, realize_rCon, eq_comm]
  have hcomp : t.realize (Sum.elim v c ∘ Sum.inl) = t.realize v := by
    congr 1
  rw [hcomp]

end ParamTerms

/-! ### 2. Quotient ring interpretation for finitely generated ideals -/

section QuotientInterpretation

/-- Atomic ring-operation graph formulas for `R ⧸ Ideal.span (Set.range gens)` in `R`. -/
private noncomputable def quotFunFormula {R : Type*} {n : ℕ} (gens : Fin n → R) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(Set.univ : Set R)]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    spanMemFormula gens
      (rSub (rAdd (Term.var (Sum.inl (0, 0))) (Term.var (Sum.inl (1, 0))))
        (Term.var (Sum.inr 0)))
  | _, .mul =>
    spanMemFormula gens
      (rSub (rMul (Term.var (Sum.inl (0, 0))) (Term.var (Sum.inl (1, 0))))
        (Term.var (Sum.inr 0)))
  | _, .neg =>
    spanMemFormula gens
      (rSub (rNeg (Term.var (Sum.inl (0, 0)))) (Term.var (Sum.inr 0)))
  | _, .zero =>
    spanMemFormula gens (rSub rZero (Term.var (Sum.inr 0)))
  | _, .one =>
    spanMemFormula gens (rSub rOne (Term.var (Sum.inr 0)))

/-- Every quotient `R ⧸ I` of a commutative ring `R` by a finitely generated ideal `I` is
$1$-dimensionally interpretable with parameters in `R`. -/
theorem interpretable_quotient_of_fg {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    Interpretable Language.ring (R ⧸ I) Language.ring R := by
  obtain ⟨s, hs⟩ := hI
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let gens : Fin s.card → R := fun i ↦ (e i).1
  have hspan : Ideal.span (Set.range gens) = I := by
    rw [← hs]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [gens]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  refine ⟨Set.univ, ⟨?_⟩⟩
  refine Interpretation.ofAtomic 1
    (⊤ : Language.ring[[(Set.univ : Set R)]].Formula (Fin 1))
    (spanMemFormula gens (rSub (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))))
    (fun x ↦ Ideal.Quotient.mk I (x.1 0))
    (fun q ↦ ?_)
    (fun x y ↦ ?_)
    (quotFunFormula gens)
    (fun f x y ↦ ?_)
    (fun r ↦ Empty.elim r)
    (fun r ↦ Empty.elim r)
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨⟨![r], Formula.realize_top.mpr trivial⟩, rfl⟩
  · simp only [realize_spanMemFormula_iff, hspan, realize_rSub, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr]
    exact Ideal.Quotient.eq.symm
  · cases f with
    | add =>
      simp only [quotFunFormula, realize_spanMemFormula_iff, hspan, realize_rSub, realize_rAdd,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, CompatibleRing.funMap_add]
      rw [← map_add (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    | mul =>
      simp only [quotFunFormula, realize_spanMemFormula_iff, hspan, realize_rSub, realize_rMul,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, CompatibleRing.funMap_mul]
      rw [← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    | neg =>
      simp only [quotFunFormula, realize_spanMemFormula_iff, hspan, realize_rSub, realize_rNeg,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, CompatibleRing.funMap_neg]
      rw [← map_neg (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    | zero =>
      simp only [quotFunFormula, realize_spanMemFormula_iff, hspan, realize_rSub, realize_rZero,
        Term.realize_var, Sum.elim_inr, CompatibleRing.funMap_zero]
      rw [← map_zero (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    | one =>
      simp only [quotFunFormula, realize_spanMemFormula_iff, hspan, realize_rSub, realize_rOne,
        Term.realize_var, Sum.elim_inr, CompatibleRing.funMap_one]
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

/-- Every quotient `R ⧸ I` of a Noetherian commutative ring `R` is interpretable with parameters
in `R`. -/
theorem interpretable_quotient_of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    Interpretable Language.ring (R ⧸ I) Language.ring R :=
  interpretable_quotient_of_fg I (IsNoetherian.noetherian I)

end QuotientInterpretation

/-! ### 3. Finite overring interpretation via denominator clearing -/

section OverringInterpretation

private noncomputable def overringFunFormula {S : Type*} (c : S) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(Set.univ : Set S)]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    Term.equal (rAdd (Term.var (Sum.inl (0, 0))) (Term.var (Sum.inl (1, 0))))
      (Term.var (Sum.inr 0))
  | _, .mul =>
    Term.equal (rMul (Term.var (Sum.inl (0, 0))) (Term.var (Sum.inl (1, 0))))
      (rMul (rCon c) (Term.var (Sum.inr 0)))
  | _, .neg =>
    Term.equal (rNeg (Term.var (Sum.inl (0, 0)))) (Term.var (Sum.inr 0))
  | _, .zero =>
    Term.equal rZero (Term.var (Sum.inr 0))
  | _, .one =>
    Term.equal (rCon c) (Term.var (Sum.inr 0))

/-- If `S ↪ D` is an injective algebra map of integral domains with `S` Noetherian and `c : S`
nonzero such that `c · D ⊆ S`, then `D` is interpretable with parameters in `S`. -/
theorem interpretable_overring_of_mul_subset {S D : Type*} [CommRing S]
    [IsNoetherianRing S] [CommRing D] [IsDomain D] [Algebra S D]
    (hinj : Function.Injective (algebraMap S D)) {c : S} (hc : c ≠ 0)
    (hclear : ∀ d : D, ∃ s : S, algebraMap S D s = algebraMap S D c * d) :
    Interpretable Language.ring D Language.ring S := by
  have hcD : algebraMap S D c ≠ 0 := by
    intro h0
    exact hc (hinj (h0.trans (map_zero (algebraMap S D)).symm))
  let I : Ideal S :=
    { carrier := {s : S | ∃ d : D, algebraMap S D s = algebraMap S D c * d}
      add_mem' := by
        rintro a b ⟨da, ha⟩ ⟨db, hb⟩
        exact ⟨da + db, by rw [map_add, ha, hb, mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r a ⟨da, ha⟩
        exact ⟨algebraMap S D r * da, by
          simp only [smul_eq_mul, map_mul, ha]
          ring⟩ }
  obtain ⟨fin, hfin⟩ := IsNoetherian.noetherian I
  let e : Fin fin.card ≃ fin := (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  let gens : Fin fin.card → S := fun i ↦ (e i).1
  have hspan : Ideal.span (Set.range gens) = I := by
    rw [← hfin]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [gens]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  let domF : Language.ring[[(Set.univ : Set S)]].Formula (Fin 1) :=
    spanMemFormula gens (Term.var 0)
  have hdom_iff : ∀ v : Fin 1 → S,
      domF.Realize v ↔ ∃ d : D, algebraMap S D (v 0) = algebraMap S D c * d := fun v ↦ by
    simp only [domF, realize_spanMemFormula_iff, hspan, Term.realize_var]
    rfl
  let coord : {v : Fin 1 → S // domF.Realize v} → D := fun x ↦
    Classical.choose ((hdom_iff x.1).mp x.2)
  have hcoord : ∀ x : {v : Fin 1 → S // domF.Realize v},
      algebraMap S D (x.1 0) = algebraMap S D c * coord x := fun x ↦
    Classical.choose_spec ((hdom_iff x.1).mp x.2)
  refine ⟨Set.univ, ⟨?_⟩⟩
  refine Interpretation.ofAtomic 1 domF
    (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
    coord
    (fun d ↦ ?_)
    (fun x y ↦ ?_)
    (overringFunFormula c)
    (fun f x y ↦ ?_)
    (fun r ↦ Empty.elim r)
    (fun r ↦ Empty.elim r)
  · obtain ⟨s, hs⟩ := hclear d
    have hmem : domF.Realize ![s] := (hdom_iff ![s]).mpr ⟨d, hs⟩
    refine ⟨⟨![s], hmem⟩, ?_⟩
    exact mul_left_cancel₀ hcD ((hcoord ⟨![s], hmem⟩).symm.trans hs)
  · simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro heq
      exact mul_left_cancel₀ hcD
        ((hcoord x).symm.trans ((congrArg (algebraMap S D) heq).trans (hcoord y)))
    · intro heq
      exact hinj ((hcoord x).trans ((congrArg (algebraMap S D c * ·) heq).trans (hcoord y).symm))
  · cases f with
    | add =>
      simp only [overringFunFormula, Formula.realize_equal, realize_rAdd, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, CompatibleRing.funMap_add]
      constructor
      · intro h
        have h' := congrArg (algebraMap S D) h
        rw [map_add, hcoord (x 0), hcoord (x 1), hcoord y, ← mul_add] at h'
        exact mul_left_cancel₀ hcD h'
      · intro h
        apply hinj
        rw [map_add, hcoord (x 0), hcoord (x 1), hcoord y, ← mul_add, h]
    | mul =>
      simp only [overringFunFormula, Formula.realize_equal, realize_rMul, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, realize_rCon, CompatibleRing.funMap_mul]
      constructor
      · intro h
        have h' := congrArg (algebraMap S D) h
        rw [map_mul, map_mul, hcoord (x 0), hcoord (x 1), hcoord y] at h'
        have h'' : algebraMap S D c * (algebraMap S D c * (coord (x 0) * coord (x 1))) =
            algebraMap S D c * (algebraMap S D c * coord y) := by
          calc
            algebraMap S D c * (algebraMap S D c * (coord (x 0) * coord (x 1)))
                = algebraMap S D c * coord (x 0) * (algebraMap S D c * coord (x 1)) := by ring
            _ = algebraMap S D c * (algebraMap S D c * coord y) := h'
        exact mul_left_cancel₀ hcD (mul_left_cancel₀ hcD h'')
      · intro h
        apply hinj
        rw [map_mul, map_mul, hcoord (x 0), hcoord (x 1), hcoord y, ← h]
        ring
    | neg =>
      simp only [overringFunFormula, Formula.realize_equal, realize_rNeg, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, CompatibleRing.funMap_neg]
      constructor
      · intro h
        have h' := congrArg (algebraMap S D) h
        rw [map_neg, hcoord (x 0), hcoord y, ← mul_neg] at h'
        exact mul_left_cancel₀ hcD h'
      · intro h
        apply hinj
        rw [map_neg, hcoord (x 0), hcoord y, ← h, mul_neg]
    | zero =>
      simp only [overringFunFormula, Formula.realize_equal, realize_rZero, Term.realize_var,
        Sum.elim_inr, CompatibleRing.funMap_zero]
      constructor
      · intro h
        have h' := congrArg (algebraMap S D) h
        rw [map_zero, hcoord y, ← mul_zero (algebraMap S D c)] at h'
        exact mul_left_cancel₀ hcD h'
      · intro h
        apply hinj
        rw [map_zero, hcoord y, ← h, mul_zero]
    | one =>
      simp only [overringFunFormula, Formula.realize_equal, realize_rCon, Term.realize_var,
        Sum.elim_inr, CompatibleRing.funMap_one]
      constructor
      · intro h
        have h' := congrArg (algebraMap S D) h
        rw [hcoord y] at h'
        exact mul_left_cancel₀ hcD ((mul_one (algebraMap S D c)).trans h')
      · intro h
        apply hinj
        rw [hcoord y, ← h, mul_one]

end OverringInterpretation

/-! ### 4. Quadratic norm-1 unit interpretation of `ℤ` -/

section QuadNormOneInterpretation

private abbrev PairTerm (D α : Type*) :=
  Language.ring[[(Set.univ : Set D)]].Term α × Language.ring[[(Set.univ : Set D)]].Term α

private noncomputable def pairRelabel {D α β : Type*} (f : α → β) (p : PairTerm D α) :
    PairTerm D β :=
  (p.1.relabel f, p.2.relabel f)

private noncomputable def quadOne {D α : Type*} : PairTerm D α := (rOne, rZero)

private noncomputable def quadMul {D α : Type*} (a b : D) (p q : PairTerm D α) : PairTerm D α :=
  (rSub (rMul p.1 q.1) (rMul (rCon b) (rMul p.2 q.2)),
   rSub (rAdd (rMul p.1 q.2) (rMul p.2 q.1)) (rMul (rCon a) (rMul p.2 q.2)))

private noncomputable def quadPow {D α : Type*} (a b : D)
    (p : PairTerm D α) : ℕ → PairTerm D α
  | 0 => quadOne
  | n + 1 => quadMul a b (quadPow a b p n) p

private noncomputable def quadEq {D α : Type*} (p q : PairTerm D α) :
    Language.ring[[(Set.univ : Set D)]].Formula α :=
  Term.equal p.1 q.1 ⊓ Term.equal p.2 q.2

private noncomputable def quadNormOne {D α : Type*} (a b : D) (p : PairTerm D α) :
    Language.ring[[(Set.univ : Set D)]].Formula α :=
  Term.equal
    (rAdd (rSub (rMul p.1 p.1) (rMul (rCon a) (rMul p.1 p.2)))
      (rMul (rCon b) (rMul p.2 p.2)))
    rOne

private noncomputable def quadDomFormula {D : Type*} (a b : D) (M : ℕ) :
    Language.ring[[(Set.univ : Set D)]].Formula (Fin 2) :=
  let p0 : PairTerm D (Fin 2 ⊕ Fin 2) := (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
  let px : PairTerm D (Fin 2 ⊕ Fin 2) := (Term.var (Sum.inl 0), Term.var (Sum.inl 1))
  (quadNormOne a b p0 ⊓ quadEq (quadPow a b p0 M) px).iExs (Fin 2)

private noncomputable def quadSubOneDvd {D α : Type*} (a b : D) (p q : PairTerm D α) :
    Language.ring[[(Set.univ : Set D)]].Formula α :=
  let p' := pairRelabel (Sum.inl : α → α ⊕ Fin 2) p
  let q' := pairRelabel (Sum.inl : α → α ⊕ Fin 2) q
  let r' : PairTerm D (α ⊕ Fin 2) := (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
  (quadEq (quadMul a b (rSub p'.1 rOne, p'.2) r') (rSub q'.1 rOne, q'.2)).iExs (Fin 2)

private noncomputable def quadOblongFormula {D α : Type*} (a b : D) (M : ℕ)
    (ηu ηv : D) (pm pw : PairTerm D α) :
    Language.ring[[(Set.univ : Set D)]].Formula α :=
  let pη : PairTerm D α := (rCon ηu, rCon ηv)
  let pm' : PairTerm D (α ⊕ Fin 2) := pairRelabel Sum.inl pm
  let pw' : PairTerm D (α ⊕ Fin 2) := pairRelabel Sum.inl pw
  let pz : PairTerm D (α ⊕ Fin 2) := (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
  let pη' : PairTerm D (α ⊕ Fin 2) := (rCon ηu, rCon ηv)
  quadSubOneDvd a b pm pw ⊓
    quadSubOneDvd a b (quadMul a b pm pη) pw ⊓
    (((quadDomFormula a b M).relabel (Sum.inr : Fin 2 → α ⊕ Fin 2)).imp
      ((quadSubOneDvd a b pm' pz ⊓ quadSubOneDvd a b (quadMul a b pm' pη') pz).imp
        (quadSubOneDvd a b pw' pz))).iAlls (Fin 2) ⊓
    quadSubOneDvd a b (quadMul a b (quadMul a b pm pm) pη)
      (quadMul a b (quadMul a b (quadMul a b (quadMul a b pw pw) pw) pw) pη)

private noncomputable def quadIntFunFormula {D : Type*} (a b : D) (M : ℕ) (ηu ηv : D) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(Set.univ : Set D)]].Formula ((Fin l × Fin 2) ⊕ Fin 2)
  | _, .add =>
    quadEq
      (quadMul a b (Term.var (Sum.inl (0, 0)), Term.var (Sum.inl (0, 1)))
        (Term.var (Sum.inl (1, 0)), Term.var (Sum.inl (1, 1))))
      (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
  | _, .mul =>
    let lift : ((Fin 2 × Fin 2) ⊕ Fin 2) → (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) := Sum.inl
    let px : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
      (Term.var (lift (Sum.inl (0, 0))), Term.var (lift (Sum.inl (0, 1))))
    let py : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
      (Term.var (lift (Sum.inl (1, 0))), Term.var (lift (Sum.inl (1, 1))))
    let pz : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
      (Term.var (lift (Sum.inr 0)), Term.var (lift (Sum.inr 1)))
    let w0 : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
      (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
    let w1 : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
      (Term.var (Sum.inr 2), Term.var (Sum.inr 3))
    let w2 : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
      (Term.var (Sum.inr 4), Term.var (Sum.inr 5))
    ((quadDomFormula a b M).relabel (fun j : Fin 2 ↦ Sum.inr (Fin.castAdd 4 j)) ⊓
      (quadDomFormula a b M).relabel (fun j : Fin 2 ↦ Sum.inr ⟨j.1 + 2, by omega⟩) ⊓
      (quadDomFormula a b M).relabel (fun j : Fin 2 ↦ Sum.inr ⟨j.1 + 4, by omega⟩) ⊓
      quadOblongFormula a b M ηu ηv (quadMul a b px py) w0 ⊓
      quadOblongFormula a b M ηu ηv px w1 ⊓
      quadOblongFormula a b M ηu ηv py w2 ⊓
      quadEq w0 (quadMul a b (quadMul a b (quadMul a b w1 w2) pz) pz)).iExs (Fin 6)
  | _, .neg =>
    quadEq
      (quadMul a b (Term.var (Sum.inl (0, 0)), Term.var (Sum.inl (0, 1)))
        (Term.var (Sum.inr 0), Term.var (Sum.inr 1)))
      quadOne
  | _, .zero =>
    quadEq quadOne (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
  | _, .one =>
    quadEq (rCon ηu, rCon ηv) (Term.var (Sum.inr 0), Term.var (Sum.inr 1))

private lemma realize_quadMul_eval {D B α : Type*} [CommRing D] [CommRing B] [Algebra D B]
    {a b : D} {θ : B} (hθ : θ ^ 2 + algebraMap D B a * θ + algebraMap D B b = 0)
    (p q : PairTerm D α) (v : α → D) :
    algebraMap D B ((quadMul a b p q).1.realize v) +
        algebraMap D B ((quadMul a b p q).2.realize v) * θ =
      (algebraMap D B (p.1.realize v) + algebraMap D B (p.2.realize v) * θ) *
        (algebraMap D B (q.1.realize v) + algebraMap D B (q.2.realize v) * θ) := by
  simp only [quadMul, realize_rSub, realize_rAdd, realize_rMul, realize_rCon,
    map_sub, map_add, map_mul]
  linear_combination -(algebraMap D B (p.2.realize v) * algebraMap D B (q.2.realize v)) * hθ

private lemma realize_quadPow_eval {D B α : Type*} [CommRing D] [CommRing B] [Algebra D B]
    {a b : D} {θ : B} (hθ : θ ^ 2 + algebraMap D B a * θ + algebraMap D B b = 0)
    (p : PairTerm D α) (n : ℕ) (v : α → D) :
    algebraMap D B ((quadPow a b p n).1.realize v) +
        algebraMap D B ((quadPow a b p n).2.realize v) * θ =
      (algebraMap D B (p.1.realize v) + algebraMap D B (p.2.realize v) * θ) ^ n := by
  induction n with
  | zero => simp [quadPow, quadOne]
  | succ n ih =>
    rw [quadPow, realize_quadMul_eval hθ, ih, pow_succ]

/-- Given a commutative ring `D`, parameters `a, b : D`, a commutative ring `B` freely generated
over `D` by `1` and a root `θ` of `X² + a X + b = 0`, and a unit `η : Bˣ` of infinite order
whose integer powers are cut out as `M`-th powers of norm-1 elements of `B` and satisfy
`((η ^ m : Bˣ) - 1) ∣ ((η ^ n : Bˣ) - 1) ↔ m ∣ n`, the ring `ℤ` is interpretable in `D`. -/
theorem interpretable_int_of_quadNormOneGroup {D B : Type*} [CommRing D] [CommRing B]
    [Algebra D B] {a b : D} {θ : B}
    (hθ : θ ^ 2 + algebraMap D B a * θ + algebraMap D B b = 0)
    (hbasis : Function.Bijective (fun p : D × D ↦ algebraMap D B p.1 + algebraMap D B p.2 * θ))
    {M : ℕ} {η : Bˣ}
    (hdom : ∀ u v : D,
      (∃ u₀ v₀ : D, u₀ * u₀ - a * (u₀ * v₀) + b * (v₀ * v₀) = 1 ∧
        (algebraMap D B u₀ + algebraMap D B v₀ * θ) ^ M =
          algebraMap D B u + algebraMap D B v * θ) ↔
      ∃ n : ℤ, ((η ^ n : Bˣ) : B) = algebraMap D B u + algebraMap D B v * θ)
    (hinj : Function.Injective (fun n : ℤ ↦ ((η ^ n : Bˣ) : B)))
    (hdvd : ∀ m n : ℤ, (((η ^ m : Bˣ) : B) - 1) ∣ (((η ^ n : Bˣ) : B) - 1) ↔ m ∣ n) :
    Interpretable Language.ring ℤ Language.ring D := by
  let evalB : D × D → B := fun p ↦ algebraMap D B p.1 + algebraMap D B p.2 * θ
  have hevalB_inj : Function.Injective evalB := hbasis.1
  have hevalB_surj : Function.Surjective evalB := hbasis.2
  obtain ⟨⟨ηu, ηv⟩, hη_eq⟩ := hevalB_surj (η : B)
  have hη_eval : evalB (ηu, ηv) = (η : B) := hη_eq
  have hpairEq : ∀ {α : Type} (p q : PairTerm D α) (v : α → D),
      (quadEq p q).Realize v ↔
        evalB (p.1.realize v, p.2.realize v) = evalB (q.1.realize v, q.2.realize v) := by
    intro α p q v
    simp only [quadEq, Formula.realize_inf, Formula.realize_equal]
    constructor
    · rintro ⟨h1, h2⟩
      simp [evalB, h1, h2]
    · intro h
      have hp := hevalB_inj h
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have hdomReal : ∀ v : Fin 2 → D,
      (quadDomFormula a b M).Realize v ↔
        ∃ n : ℤ, ((η ^ n : Bˣ) : B) = evalB (v 0, v 1) := by
    intro v
    simp only [quadDomFormula, Formula.realize_iExs, Formula.realize_inf]
    rw [← hdom (v 0) (v 1)]
    constructor
    · rintro ⟨w, hnorm, hpow⟩
      refine ⟨w 0, w 1, ?_, ?_⟩
      · simpa [quadNormOne] using hnorm
      · have hp := (hpairEq _ _ (Sum.elim v w)).mp hpow
        simpa [evalB, realize_quadPow_eval hθ] using hp
    · rintro ⟨u₀, v₀, hnorm, hpow⟩
      refine ⟨![u₀, v₀], ?_, ?_⟩
      · simpa [quadNormOne] using hnorm
      · refine (hpairEq _ _ (Sum.elim v ![u₀, v₀])).mpr ?_
        simpa [evalB, realize_quadPow_eval hθ] using hpow
  have hsubDvdReal : ∀ {α : Type} (p q : PairTerm D α) (v : α → D) {m n : ℤ},
      evalB (p.1.realize v, p.2.realize v) = ((η ^ m : Bˣ) : B) →
      evalB (q.1.realize v, q.2.realize v) = ((η ^ n : Bˣ) : B) →
      ((quadSubOneDvd a b p q).Realize v ↔ m ∣ n) := by
    intro α p q v m n hp hq
    rw [quadSubOneDvd, Formula.realize_iExs, ← hdvd m n]
    constructor
    · rintro ⟨w, hw⟩
      have h := (hpairEq _ _ (Sum.elim v w)).mp hw
      refine ⟨evalB (w 0, w 1), ?_⟩
      have h1 : evalB ((quadMul a b
          (rSub (p.1.relabel Sum.inl) rOne, p.2.relabel Sum.inl)
          (Term.var (Sum.inr 0), Term.var (Sum.inr 1))).1.realize (Sum.elim v w),
          (quadMul a b
          (rSub (p.1.relabel Sum.inl) rOne, p.2.relabel Sum.inl)
          (Term.var (Sum.inr 0), Term.var (Sum.inr 1))).2.realize (Sum.elim v w)) =
          (((η ^ m : Bˣ) : B) - 1) * evalB (w 0, w 1) := by
        change algebraMap D B _ + algebraMap D B _ * θ = _
        rw [realize_quadMul_eval hθ]
        have hp' : algebraMap D B (p.1.realize v) + algebraMap D B (p.2.realize v) * θ =
            ((η ^ m : Bˣ) : B) := hp
        simp only [realize_rSub, Term.realize_relabel, realize_rOne, Term.realize_var,
          Sum.elim_inr, map_sub, map_one]
        have hc1 : p.1.realize (Sum.elim v w ∘ Sum.inl) = p.1.realize v := by congr 1
        have hc2 : p.2.realize (Sum.elim v w ∘ Sum.inl) = p.2.realize v := by congr 1
        rw [hc1, hc2]
        linear_combination (evalB (w 0, w 1)) * hp'
      have h2 : evalB ((rSub (q.1.relabel Sum.inl) rOne).realize (Sum.elim v w),
          (q.2.relabel Sum.inl).realize (Sum.elim v w)) = ((η ^ n : Bˣ) : B) - 1 := by
        have hq' : algebraMap D B (q.1.realize v) + algebraMap D B (q.2.realize v) * θ =
            ((η ^ n : Bˣ) : B) := hq
        simp only [evalB, realize_rSub, Term.realize_relabel, realize_rOne, map_sub, map_one]
        have hc1 : q.1.realize (Sum.elim v w ∘ Sum.inl) = q.1.realize v := by congr 1
        have hc2 : q.2.realize (Sum.elim v w ∘ Sum.inl) = q.2.realize v := by congr 1
        rw [hc1, hc2]
        linear_combination hq'
      exact h2.symm.trans (h.symm.trans h1)
    · rintro ⟨r, hr⟩
      obtain ⟨⟨r0, r1⟩, hr_eq⟩ := hevalB_surj r
      refine ⟨![r0, r1], (hpairEq _ _ (Sum.elim v ![r0, r1])).mpr ?_⟩
      change algebraMap D B _ + algebraMap D B _ * θ = _
      rw [realize_quadMul_eval hθ]
      have hp' : algebraMap D B (p.1.realize v) + algebraMap D B (p.2.realize v) * θ =
          ((η ^ m : Bˣ) : B) := hp
      have hq' : algebraMap D B (q.1.realize v) + algebraMap D B (q.2.realize v) * θ =
          ((η ^ n : Bˣ) : B) := hq
      simp only [evalB, pairRelabel, realize_rSub, Term.realize_relabel, realize_rOne,
        Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_one]
      have hc1 : p.1.realize (Sum.elim v ![r0, r1] ∘ Sum.inl) = p.1.realize v := by congr 1
      have hc2 : p.2.realize (Sum.elim v ![r0, r1] ∘ Sum.inl) = p.2.realize v := by congr 1
      have hd1 : q.1.realize (Sum.elim v ![r0, r1] ∘ Sum.inl) = q.1.realize v := by congr 1
      have hd2 : q.2.realize (Sum.elim v ![r0, r1] ∘ Sum.inl) = q.2.realize v := by congr 1
      rw [hc1, hc2, hd1, hd2]
      have hr' : algebraMap D B r0 + algebraMap D B r1 * θ = r := hr_eq
      linear_combination -hr + (algebraMap D B r0 + algebraMap D B r1 * θ) * hp' +
        (((η ^ m : Bˣ) : B) - 1) * hr' - hq'
  have hoblongReal : ∀ {α : Type} (pm pw : PairTerm D α) (v : α → D) {m w : ℤ},
      evalB (pm.1.realize v, pm.2.realize v) = ((η ^ m : Bˣ) : B) →
      evalB (pw.1.realize v, pw.2.realize v) = ((η ^ w : Bˣ) : B) →
      ((quadOblongFormula a b M ηu ηv pm pw).Realize v ↔ w = m * (m + 1)) := by
    intro α pm pw v m w hm hw
    have hm1 : evalB ((quadMul a b pm (rCon ηu, rCon ηv)).1.realize v,
        (quadMul a b pm (rCon ηu, rCon ηv)).2.realize v) = ((η ^ (m + 1) : Bˣ) : B) := by
      change algebraMap D B _ + algebraMap D B _ * θ = _
      rw [realize_quadMul_eval hθ]
      simp only [realize_rCon]
      change evalB (pm.1.realize v, pm.2.realize v) * evalB (ηu, ηv) = _
      rw [hm, hη_eval, zpow_add_one, Units.val_mul]
    have h2m1 : evalB ((quadMul a b (quadMul a b pm pm) (rCon ηu, rCon ηv)).1.realize v,
        (quadMul a b (quadMul a b pm pm) (rCon ηu, rCon ηv)).2.realize v) =
        ((η ^ (2 * m + 1) : Bˣ) : B) := by
      change algebraMap D B _ + algebraMap D B _ * θ = _
      rw [realize_quadMul_eval hθ, realize_quadMul_eval hθ]
      simp only [realize_rCon]
      change (evalB (pm.1.realize v, pm.2.realize v) * evalB (pm.1.realize v, pm.2.realize v)) *
          evalB (ηu, ηv) = _
      rw [hm, hη_eval, show (2 * m + 1 : ℤ) = m + m + 1 by ring, zpow_add, zpow_add, zpow_one,
        Units.val_mul, Units.val_mul]
    have h4w1 : evalB ((quadMul a b (quadMul a b (quadMul a b (quadMul a b pw pw) pw) pw)
        (rCon ηu, rCon ηv)).1.realize v,
        (quadMul a b (quadMul a b (quadMul a b (quadMul a b pw pw) pw) pw)
        (rCon ηu, rCon ηv)).2.realize v) = ((η ^ (4 * w + 1) : Bˣ) : B) := by
      change algebraMap D B _ + algebraMap D B _ * θ = _
      rw [realize_quadMul_eval hθ, realize_quadMul_eval hθ, realize_quadMul_eval hθ,
        realize_quadMul_eval hθ]
      simp only [realize_rCon]
      change (((evalB (pw.1.realize v, pw.2.realize v) * evalB (pw.1.realize v, pw.2.realize v)) *
          evalB (pw.1.realize v, pw.2.realize v)) * evalB (pw.1.realize v, pw.2.realize v)) *
          evalB (ηu, ηv) = _
      rw [hw, hη_eval, show (4 * w + 1 : ℤ) = w + w + w + w + 1 by ring]
      simp only [zpow_add, zpow_one, Units.val_mul, mul_assoc]
    rw [quadOblongFormula, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
      hsubDvdReal pm pw v hm hw, hsubDvdReal _ pw v hm1 hw, hsubDvdReal _ _ v h2m1 h4w1,
      Formula.realize_iAlls, BaumslagSolitarOne.eq_mul_add_one_iff]
    refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, fun z hmz hm1z ↦ ?_, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, fun gz ↦ ?_⟩, h4⟩⟩
    · obtain ⟨⟨z0, z1⟩, hz_eq⟩ := hevalB_surj ((η ^ z : Bˣ) : B)
      have hdom_z : ((quadDomFormula a b M).relabel (Sum.inr : Fin 2 → α ⊕ Fin 2)).Realize
          (Sum.elim v ![z0, z1]) := by
        rw [Formula.realize_relabel]
        exact (hdomReal ![z0, z1]).mpr ⟨z, hz_eq.symm⟩
      have hall := h3 ![z0, z1]
      rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_inf] at hall
      have hpm' :
          evalB ((pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).1.realize (Sum.elim v ![z0, z1]),
            (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).2.realize (Sum.elim v ![z0, z1])) =
          ((η ^ m : Bˣ) : B) := by
        simpa [pairRelabel, Term.realize_relabel, Function.comp_def] using hm
      have hpw' :
          evalB ((pairRelabel (Sum.inl : α → α ⊕ Fin 2) pw).1.realize (Sum.elim v ![z0, z1]),
            (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pw).2.realize (Sum.elim v ![z0, z1])) =
          ((η ^ w : Bˣ) : B) := by
        simpa [pairRelabel, Term.realize_relabel, Function.comp_def] using hw
      have hpm1' : evalB ((quadMul a b (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm)
          (rCon ηu, rCon ηv)).1.realize (Sum.elim v ![z0, z1]),
          (quadMul a b (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm)
          (rCon ηu, rCon ηv)).2.realize (Sum.elim v ![z0, z1])) =
          ((η ^ (m + 1) : Bˣ) : B) := by
        change algebraMap D B _ + algebraMap D B _ * θ = _
        rw [realize_quadMul_eval hθ]
        simp only [realize_rCon]
        have h1 :
            evalB ((pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).1.realize (Sum.elim v ![z0, z1]),
              (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).2.realize (Sum.elim v ![z0, z1])) *
            evalB (ηu, ηv) = ((η ^ (m + 1) : Bˣ) : B) := by
          rw [hpm', hη_eval, zpow_add_one, Units.val_mul]
        exact h1
      have hpz' : evalB ((Term.var (Sum.inr 0) :
          Language.ring[[(Set.univ : Set D)]].Term (α ⊕ Fin 2)).realize (Sum.elim v ![z0, z1]),
          (Term.var (Sum.inr 1) :
          Language.ring[[(Set.univ : Set D)]].Term (α ⊕ Fin 2)).realize (Sum.elim v ![z0, z1])) =
          ((η ^ z : Bˣ) : B) := hz_eq
      rw [hsubDvdReal _ _ _ hpm' hpz', hsubDvdReal _ _ _ hpm1' hpz',
        hsubDvdReal _ _ _ hpw' hpz'] at hall
      exact hall hdom_z ⟨hmz, hm1z⟩
    · rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_inf]
      intro hdom_gz
      rw [Formula.realize_relabel] at hdom_gz
      obtain ⟨z, hz⟩ := (hdomReal gz).mp (by simpa [Function.comp_def] using hdom_gz)
      have hpm' : evalB ((pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).1.realize (Sum.elim v gz),
          (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).2.realize (Sum.elim v gz)) =
          ((η ^ m : Bˣ) : B) := by
        simpa [pairRelabel, Term.realize_relabel, Function.comp_def] using hm
      have hpw' : evalB ((pairRelabel (Sum.inl : α → α ⊕ Fin 2) pw).1.realize (Sum.elim v gz),
          (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pw).2.realize (Sum.elim v gz)) =
          ((η ^ w : Bˣ) : B) := by
        simpa [pairRelabel, Term.realize_relabel, Function.comp_def] using hw
      have hpm1' : evalB ((quadMul a b (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm)
          (rCon ηu, rCon ηv)).1.realize (Sum.elim v gz),
          (quadMul a b (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm)
          (rCon ηu, rCon ηv)).2.realize (Sum.elim v gz)) =
          ((η ^ (m + 1) : Bˣ) : B) := by
        change algebraMap D B _ + algebraMap D B _ * θ = _
        rw [realize_quadMul_eval hθ]
        simp only [realize_rCon]
        have h1 : evalB ((pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).1.realize (Sum.elim v gz),
            (pairRelabel (Sum.inl : α → α ⊕ Fin 2) pm).2.realize (Sum.elim v gz)) *
            evalB (ηu, ηv) = ((η ^ (m + 1) : Bˣ) : B) := by
          rw [hpm', hη_eval, zpow_add_one, Units.val_mul]
        exact h1
      have hpz' : evalB ((Term.var (Sum.inr 0) :
          Language.ring[[(Set.univ : Set D)]].Term (α ⊕ Fin 2)).realize (Sum.elim v gz),
          (Term.var (Sum.inr 1) :
          Language.ring[[(Set.univ : Set D)]].Term (α ⊕ Fin 2)).realize (Sum.elim v gz)) =
          ((η ^ z : Bˣ) : B) := hz.symm
      rw [hsubDvdReal _ _ _ hpm' hpz', hsubDvdReal _ _ _ hpm1' hpz',
        hsubDvdReal _ _ _ hpw' hpz']
      exact fun ⟨hmz, hm1z⟩ ↦ h3 z hmz hm1z
  let coord : {v : Fin 2 → D // (quadDomFormula a b M).Realize v} → ℤ := fun x ↦
    Classical.choose ((hdomReal x.1).mp x.2)
  have hcoord : ∀ x : {v : Fin 2 → D // (quadDomFormula a b M).Realize v},
      ((η ^ (coord x) : Bˣ) : B) = evalB (x.1 0, x.1 1) := fun x ↦
    Classical.choose_spec ((hdomReal x.1).mp x.2)
  refine ⟨Set.univ, ⟨?_⟩⟩
  refine Interpretation.ofAtomic 2 (quadDomFormula a b M)
    (quadEq (Term.var (Sum.inl 0), Term.var (Sum.inl 1))
      (Term.var (Sum.inr 0), Term.var (Sum.inr 1)))
    coord
    (fun n ↦ ?_)
    (fun x y ↦ ?_)
    (quadIntFunFormula a b M ηu ηv)
    (fun f x y ↦ ?_)
    (fun r ↦ Empty.elim r)
    (fun r ↦ Empty.elim r)
  · obtain ⟨⟨u, v⟩, huv⟩ := hevalB_surj ((η ^ n : Bˣ) : B)
    have hmem : (quadDomFormula a b M).Realize ![u, v] := (hdomReal ![u, v]).mpr ⟨n, huv.symm⟩
    refine ⟨⟨![u, v], hmem⟩, ?_⟩
    exact hinj ((hcoord ⟨![u, v], hmem⟩).trans huv)
  · rw [hpairEq]
    simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr, ← hcoord x, ← hcoord y]
    exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩
  · cases f with
    | add =>
      simp only [quadIntFunFormula, CompatibleRing.funMap_add]
      rw [hpairEq]
      have hmul : evalB ((quadMul a b (Term.var (Sum.inl (0, 0)), Term.var (Sum.inl (0, 1)))
          (Term.var (Sum.inl (1, 0)), Term.var (Sum.inl (1, 1)))).1.realize
            (Sum.elim (fun p : Fin 2 × Fin 2 ↦ (x p.1).1 p.2) y.1),
          (quadMul a b (Term.var (Sum.inl (0, 0)), Term.var (Sum.inl (0, 1)))
          (Term.var (Sum.inl (1, 0)), Term.var (Sum.inl (1, 1)))).2.realize
            (Sum.elim (fun p : Fin 2 × Fin 2 ↦ (x p.1).1 p.2) y.1)) =
          ((η ^ (coord (x 0) + coord (x 1)) : Bˣ) : B) := by
        change algebraMap D B _ + algebraMap D B _ * θ = _
        rw [realize_quadMul_eval hθ]
        simp only [Term.realize_var, Sum.elim_inl]
        change evalB ((x 0).1 0, (x 0).1 1) * evalB ((x 1).1 0, (x 1).1 1) = _
        rw [← hcoord (x 0), ← hcoord (x 1), zpow_add, Units.val_mul]
      rw [hmul]
      simp only [Term.realize_var, Sum.elim_inr, ← hcoord y]
      exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩
    | neg =>
      simp only [quadIntFunFormula, CompatibleRing.funMap_neg]
      rw [hpairEq]
      have hmul : evalB ((quadMul a b (Term.var (Sum.inl (0, 0)), Term.var (Sum.inl (0, 1)))
          (Term.var (Sum.inr 0), Term.var (Sum.inr 1))).1.realize
            (Sum.elim (fun p : Fin 1 × Fin 2 ↦ (x p.1).1 p.2) y.1),
          (quadMul a b (Term.var (Sum.inl (0, 0)), Term.var (Sum.inl (0, 1)))
          (Term.var (Sum.inr 0), Term.var (Sum.inr 1))).2.realize
            (Sum.elim (fun p : Fin 1 × Fin 2 ↦ (x p.1).1 p.2) y.1)) =
          ((η ^ (coord (x 0) + coord y) : Bˣ) : B) := by
        change algebraMap D B _ + algebraMap D B _ * θ = _
        rw [realize_quadMul_eval hθ]
        simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]
        change evalB ((x 0).1 0, (x 0).1 1) * evalB (y.1 0, y.1 1) = _
        rw [← hcoord (x 0), ← hcoord y, zpow_add, Units.val_mul]
      rw [hmul]
      have hone : evalB ((quadOne (D := D)).1.realize
          (Sum.elim (fun p : Fin 1 × Fin 2 ↦ (x p.1).1 p.2) y.1),
          (quadOne (D := D)).2.realize
          (Sum.elim (fun p : Fin 1 × Fin 2 ↦ (x p.1).1 p.2) y.1)) =
          ((η ^ (0 : ℤ) : Bˣ) : B) := by
        simp [evalB, quadOne]
      rw [hone]
      constructor
      · intro h
        have h0 := hinj h
        omega
      · intro h
        have h0 : coord (x 0) + coord y = 0 := by omega
        rw [h0]
    | zero =>
      simp only [quadIntFunFormula, CompatibleRing.funMap_zero]
      rw [hpairEq]
      have hone : evalB ((quadOne (D := D)).1.realize
          (Sum.elim (fun p : Fin 0 × Fin 2 ↦ (x p.1).1 p.2) y.1),
          (quadOne (D := D)).2.realize
          (Sum.elim (fun p : Fin 0 × Fin 2 ↦ (x p.1).1 p.2) y.1)) =
          ((η ^ (0 : ℤ) : Bˣ) : B) := by
        simp [evalB, quadOne]
      rw [hone]
      simp only [Term.realize_var, Sum.elim_inr, ← hcoord y]
      exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩
    | one =>
      simp only [quadIntFunFormula, CompatibleRing.funMap_one]
      rw [hpairEq]
      have h1 : evalB ((rCon ηu : Language.ring[[(Set.univ : Set D)]].Term _).realize
          (Sum.elim (fun p : Fin 0 × Fin 2 ↦ (x p.1).1 p.2) y.1),
          (rCon ηv : Language.ring[[(Set.univ : Set D)]].Term _).realize
          (Sum.elim (fun p : Fin 0 × Fin 2 ↦ (x p.1).1 p.2) y.1)) =
          ((η ^ (1 : ℤ) : Bˣ) : B) := by
        simp only [realize_rCon, zpow_one]
        exact hη_eval
      rw [h1]
      simp only [Term.realize_var, Sum.elim_inr, ← hcoord y]
      exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩
    | mul =>
      simp only [quadIntFunFormula, CompatibleRing.funMap_mul, Formula.realize_iExs,
        Formula.realize_inf]
      let base := Sum.elim (fun p : Fin 2 × Fin 2 ↦ (x p.1).1 p.2) y.1
      let pxT : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
        (Term.var (Sum.inl (Sum.inl (0, 0))), Term.var (Sum.inl (Sum.inl (0, 1))))
      let pyT : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
        (Term.var (Sum.inl (Sum.inl (1, 0))), Term.var (Sum.inl (Sum.inl (1, 1))))
      let w0T : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
        (Term.var (Sum.inr 0), Term.var (Sum.inr 1))
      let w1T : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
        (Term.var (Sum.inr 2), Term.var (Sum.inr 3))
      let w2T : PairTerm D (((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ Fin 6) :=
        (Term.var (Sum.inr 4), Term.var (Sum.inr 5))
      constructor
      · rintro ⟨w, ⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hob0⟩, hob1⟩, hob2⟩, heq⟩⟩
        rw [Formula.realize_relabel] at hd0 hd1 hd2
        obtain ⟨k0, hk0⟩ := (hdomReal (fun j : Fin 2 ↦ w (Fin.castAdd 4 j))).mp
          (by simpa [Function.comp_def] using hd0)
        obtain ⟨k1, hk1⟩ := (hdomReal (fun j : Fin 2 ↦ w ⟨j.1 + 2, by omega⟩)).mp
          (by simpa [Function.comp_def] using hd1)
        obtain ⟨k2, hk2⟩ := (hdomReal (fun j : Fin 2 ↦ w ⟨j.1 + 4, by omega⟩)).mp
          (by simpa [Function.comp_def] using hd2)
        have hpx : evalB (pxT.1.realize (Sum.elim base w), pxT.2.realize (Sum.elim base w)) =
            ((η ^ (coord (x 0)) : Bˣ) : B) := (hcoord (x 0)).symm
        have hpy : evalB (pyT.1.realize (Sum.elim base w), pyT.2.realize (Sum.elim base w)) =
            ((η ^ (coord (x 1)) : Bˣ) : B) := (hcoord (x 1)).symm
        have hpxy : evalB ((quadMul a b pxT pyT).1.realize (Sum.elim base w),
            (quadMul a b pxT pyT).2.realize (Sum.elim base w)) =
            ((η ^ (coord (x 0) + coord (x 1)) : Bˣ) : B) := by
          change algebraMap D B _ + algebraMap D B _ * θ = _
          rw [realize_quadMul_eval hθ]
          change evalB ((x 0).1 0, (x 0).1 1) * evalB ((x 1).1 0, (x 1).1 1) = _
          rw [← hcoord (x 0), ← hcoord (x 1), zpow_add, Units.val_mul]
        have hw0 : evalB (w0T.1.realize (Sum.elim base w), w0T.2.realize (Sum.elim base w)) =
            ((η ^ k0 : Bˣ) : B) := hk0.symm
        have hw1 : evalB (w1T.1.realize (Sum.elim base w), w1T.2.realize (Sum.elim base w)) =
            ((η ^ k1 : Bˣ) : B) := hk1.symm
        have hw2 : evalB (w2T.1.realize (Sum.elim base w), w2T.2.realize (Sum.elim base w)) =
            ((η ^ k2 : Bˣ) : B) := hk2.symm
        have e0 := (hoblongReal (quadMul a b pxT pyT) w0T (Sum.elim base w) hpxy hw0).mp hob0
        have e1 := (hoblongReal pxT w1T (Sum.elim base w) hpx hw1).mp hob1
        have e2 := (hoblongReal pyT w2T (Sum.elim base w) hpy hw2).mp hob2
        have hprod := (hpairEq _ _ (Sum.elim base w)).mp heq
        have hrhs : evalB ((quadMul a b (quadMul a b (quadMul a b w1T w2T)
            (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1))))
            (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1)))).1.realize
              (Sum.elim base w),
            (quadMul a b (quadMul a b (quadMul a b w1T w2T)
            (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1))))
            (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1)))).2.realize
              (Sum.elim base w)) = ((η ^ (k1 + k2 + coord y + coord y) : Bˣ) : B) := by
          change algebraMap D B _ + algebraMap D B _ * θ = _
          rw [realize_quadMul_eval hθ, realize_quadMul_eval hθ, realize_quadMul_eval hθ]
          change ((evalB (w 2, w 3) * evalB (w 4, w 5)) * evalB (y.1 0, y.1 1)) *
              evalB (y.1 0, y.1 1) = _
          have hk1' : evalB (w 2, w 3) = ((η ^ k1 : Bˣ) : B) := hk1.symm
          have hk2' : evalB (w 4, w 5) = ((η ^ k2 : Bˣ) : B) := hk2.symm
          rw [hk1', hk2', ← hcoord y]
          simp only [zpow_add, Units.val_mul]
        have hk_eq : k0 = k1 + k2 + coord y + coord y := hinj (hw0.symm.trans (hprod.trans hrhs))
        have h2mul : 2 * (coord (x 0) * coord (x 1)) = 2 * coord y := by
          linarith
        linarith
      · intro hmul_eq
        let m0 := coord (x 0)
        let m1 := coord (x 1)
        let k0 := (m0 + m1) * (m0 + m1 + 1)
        let k1 := m0 * (m0 + 1)
        let k2 := m1 * (m1 + 1)
        obtain ⟨⟨a0, b0⟩, hab0⟩ := hevalB_surj ((η ^ k0 : Bˣ) : B)
        obtain ⟨⟨a1, b1⟩, hab1⟩ := hevalB_surj ((η ^ k1 : Bˣ) : B)
        obtain ⟨⟨a2, b2⟩, hab2⟩ := hevalB_surj ((η ^ k2 : Bˣ) : B)
        let w : Fin 6 → D := ![a0, b0, a1, b1, a2, b2]
        have hpx : evalB (pxT.1.realize (Sum.elim base w), pxT.2.realize (Sum.elim base w)) =
            ((η ^ m0 : Bˣ) : B) := (hcoord (x 0)).symm
        have hpy : evalB (pyT.1.realize (Sum.elim base w), pyT.2.realize (Sum.elim base w)) =
            ((η ^ m1 : Bˣ) : B) := (hcoord (x 1)).symm
        have hw0 : evalB (w0T.1.realize (Sum.elim base w), w0T.2.realize (Sum.elim base w)) =
            ((η ^ k0 : Bˣ) : B) := hab0
        have hw1 : evalB (w1T.1.realize (Sum.elim base w), w1T.2.realize (Sum.elim base w)) =
            ((η ^ k1 : Bˣ) : B) := hab1
        have hw2 : evalB (w2T.1.realize (Sum.elim base w), w2T.2.realize (Sum.elim base w)) =
            ((η ^ k2 : Bˣ) : B) := hab2
        refine ⟨w, ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [Formula.realize_relabel]
          exact (hdomReal _).mpr ⟨k0, hab0.symm⟩
        · rw [Formula.realize_relabel]
          exact (hdomReal _).mpr ⟨k1, hab1.symm⟩
        · rw [Formula.realize_relabel]
          exact (hdomReal _).mpr ⟨k2, hab2.symm⟩
        · have hpxy : evalB ((quadMul a b pxT pyT).1.realize (Sum.elim base w),
              (quadMul a b pxT pyT).2.realize (Sum.elim base w)) =
              ((η ^ (m0 + m1) : Bˣ) : B) := by
            change algebraMap D B _ + algebraMap D B _ * θ = _
            rw [realize_quadMul_eval hθ]
            change evalB ((x 0).1 0, (x 0).1 1) * evalB ((x 1).1 0, (x 1).1 1) = _
            rw [← hcoord (x 0), ← hcoord (x 1), zpow_add, Units.val_mul]
          exact (hoblongReal (quadMul a b pxT pyT) w0T (Sum.elim base w) hpxy hw0).mpr rfl
        · exact (hoblongReal pxT w1T (Sum.elim base w) hpx hw1).mpr rfl
        · exact (hoblongReal pyT w2T (Sum.elim base w) hpy hw2).mpr rfl
        · refine (hpairEq _ _ (Sum.elim base w)).mpr ?_
          have hrhs : evalB ((quadMul a b (quadMul a b (quadMul a b w1T w2T)
              (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1))))
              (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1)))).1.realize
                (Sum.elim base w),
              (quadMul a b (quadMul a b (quadMul a b w1T w2T)
              (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1))))
              (Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1)))).2.realize
                (Sum.elim base w)) = ((η ^ (k1 + k2 + coord y + coord y) : Bˣ) : B) := by
            change algebraMap D B _ + algebraMap D B _ * θ = _
            rw [realize_quadMul_eval hθ, realize_quadMul_eval hθ, realize_quadMul_eval hθ]
            change ((evalB (a1, b1) * evalB (a2, b2)) * evalB (y.1 0, y.1 1)) *
                evalB (y.1 0, y.1 1) = _
            rw [hab1, hab2, ← hcoord y]
            simp only [zpow_add, Units.val_mul]
          have heq_k : k0 = k1 + k2 + coord y + coord y := by
            dsimp only [k0, k1, k2, m0, m1]
            linarith
          change evalB (a0, b0) = _
          rw [hab0, hrhs, heq_k]

end QuadNormOneInterpretation

end FirstOrder.Ring
