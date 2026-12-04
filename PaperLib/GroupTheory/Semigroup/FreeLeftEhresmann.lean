module

import Mathlib.Order.BooleanAlgebra.Defs

public import PaperLib.GroupTheory.Semigroup.LeftEhresmann
public import PaperLib.GroupTheory.SemidirectProduct.IteratedSemidirect
public import PaperLib.GroupTheory.Semigroup.StarLeftEhresmann
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# $*$-Left Ehresmann Structure on $\mathcal{P}_\ell(T, X)$ and Free Left Ehresmann Monoids

This module endows Gomes--Gould iterated semidirect products $\mathcal{P}_\ell(T, X)$ with
their canonical $*$-left Ehresmann monoid structure, characterizes when $\mathcal{P}_\ell(T, X)$
is two-sided Ehresmann, constructs the free left Ehresmann monoid $\mathrm{FLE}(X)$ via
$(2, 1, 0)$-terms and left Ehresmann congruence, establishes Gomes--Gould's structure theorem
$\mathrm{FLE}(X) \simeq \mathcal{P}_\ell(X^*, E)$, and deduces that $\mathrm{FLE}(X)$ is
$*$-left Ehresmann (and in fact two-sided Ehresmann).

## Main declarations

- `PaperLib.Semigroup.PLell.instRightProj`, `PaperLib.Semigroup.PLell.instStarLeftEhresmannMonoid`,
  `PaperLib.Semigroup.PLell.instStarLeftEhresmannMonoid_toLeftEhresmannMonoid`,
  `PaperLib.Semigroup.PLell.rproj_ofT`, `PaperLib.Semigroup.PLell.rproj_ofX`,
  `PaperLib.Semigroup.PLell.rproj_ofT_mul_ofX`,
  `PaperLib.Semigroup.PLell.rproj_mem_range_ofX`,
  `PaperLib.Semigroup.PLell.sigmaCon_iff_collapse`:
  canonical $*$-left Ehresmann monoid structure on $\mathcal{P}_\ell(T, X)$.
- `PaperLib.Semigroup.PLell.exists_not_rightEhresmann`,
  `PaperLib.Semigroup.PLell.mul_rproj_of_mul_eq_one`,
  `PaperLib.Semigroup.PLell.ehresmannMonoidOfMulEqOne`: failure of the right Ehresmann identity in
  general $\mathcal{P}_\ell(T, X)$ (for `Multiplicative ℤ` acting trivially on `Bool`) and
  sufficiency of `∀ s t : T, s * t = 1 → s = 1`.
- `PaperLib.Semigroup.FreeLeftEhresmann.Term`, `PaperLib.Semigroup.FreeLeftEhresmann.TermRel`,
  `PaperLib.Semigroup.FreeLeftEhresmann`, `PaperLib.Semigroup.FreeLeftEhresmann.of`,
  `PaperLib.Semigroup.FreeLeftEhresmann.lift`, `PaperLib.Semigroup.FreeLeftEhresmann.hom_ext`:
  free left Ehresmann monoid on `X` and its universal property.
- `PaperLib.Semigroup.FreeLeftEhresmann.ofWord`,
  `PaperLib.Semigroup.FreeLeftEhresmann.toFreeMonoid`,
  `PaperLib.Semigroup.FreeLeftEhresmann.ofWord_injective`,
  `PaperLib.Semigroup.FreeLeftEhresmann.submonoidT`,
  `PaperLib.Semigroup.FreeLeftEhresmann.freeMonoidEquivSubmonoidT`,
  `PaperLib.Semigroup.FreeLeftEhresmann.equivPLell`,
  `PaperLib.Semigroup.FreeLeftEhresmann.isUniqueTNormalForm`,
  `PaperLib.Semigroup.FreeLeftEhresmann.instStarLeftEhresmannMonoid`,
  `PaperLib.Semigroup.FreeLeftEhresmann.ehresmannMonoid`,
  `PaperLib.Semigroup.FreeLeftEhresmann.equivPLellFreeMonoid`: Gomes--Gould isomorphism
  $\mathrm{FLE}(X) \simeq \mathcal{P}_\ell(X^*, E)$ and $*$-left / two-sided Ehresmann structure.

## References

- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Left adequate and left Ehresmann monoids*,
  Internat. J. Algebra Comput. (2011).
- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Left adequate and left Ehresmann
  monoids II*, J. Algebra (2011).
- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Ehresmann monoids*, J. Algebra (2015).
- V. Gould, *Restriction and Ehresmann Semigroups*, Proc. Int. Conf. Algebra 2010 (2011).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

universe u v w

namespace PaperLib
namespace Semigroup

/-! ### 1. Right-Ehresmann Criterion for Unique $T$-Normal Forms -/

section UniqueTNormalFormRightEhresmann

private lemma isUniqueTNormalForm_rproj_coe_submonoid_mul {M : Type*} [Monoid M]
    [LeftEhresmannMonoid M] {T : Submonoid M} (hU : LeftEhresmannMonoid.IsUniqueTNormalForm M T)
    (t : T) (x : M) : hU.rproj ((t : M) * x) = hU.rproj x := by
  have hev : (LeftEhresmannMonoid.TNormalForm.consT t (hU.normalForm x)).eval = (t : M) * x := by
    rw [LeftEhresmannMonoid.TNormalForm.eval_consT, hU.eval_normalForm]
  rw [hU.rproj_of_eval_eq hev, LeftEhresmannMonoid.TNormalForm.rproj_consT,
    hU.rproj_of_eval_eq (hU.eval_normalForm x)]

private lemma isUniqueTNormalForm_rproj_step_of_ne_one {M : Type*} [Monoid M]
    [LeftEhresmannMonoid M] {T : Submonoid M} (hU : LeftEhresmannMonoid.IsUniqueTNormalForm M T)
    (hunit : ∀ s t : T, s * t = 1 → s = 1) (e : LeftEhresmannMonoid.Projection M) {t : T}
    (ht : t ≠ 1) (nf : LeftEhresmannMonoid.TNormalForm M T) :
    hU.rproj ((e : M) * ((t : M) * nf.eval)) = nf.rproj := by
  let w : T := t * nf.head
  have hw : w ≠ 1 := fun h ↦ ht (hunit t nf.head h)
  have heval : (e : M) * ((t : M) * nf.eval) =
      (e : M) * ((w : M) * LeftEhresmannMonoid.evalTail nf.tail) := by
    rw [LeftEhresmannMonoid.TNormalForm.eval_def]
    dsimp only [w]
    rw [Submonoid.coe_mul, mul_assoc]
  rw [heval]
  let y : M := (w : M) * LeftEhresmannMonoid.evalTail nf.tail
  by_cases hle : LeftEhresmannMonoid.proj y ≤ e
  · have hcons : (LeftEhresmannMonoid.TNormalForm.consT t nf).eval = (e : M) * y := by
      calc (LeftEhresmannMonoid.TNormalForm.consT t nf).eval
          = (t : M) * ((nf.head : M) * LeftEhresmannMonoid.evalTail nf.tail) := by
            rw [LeftEhresmannMonoid.TNormalForm.eval_consT,
              LeftEhresmannMonoid.TNormalForm.eval_def]
        _ = y := by
            dsimp only [y, w]
            rw [Submonoid.coe_mul, mul_assoc]
        _ = (e : M) * y := (LeftEhresmannMonoid.coe_mul_eq_of_proj_le hle).symm
    rw [hU.rproj_of_eval_eq hcons, LeftEhresmannMonoid.TNormalForm.rproj_consT]
  · let e' : LeftEhresmannMonoid.Projection M := e ⊓ LeftEhresmannMonoid.proj y
    have hlt : e' < LeftEhresmannMonoid.proj y :=
      LeftEhresmannMonoid.Projection.mul_lt_right_of_not_le hle
    have hey : (e : M) * y = (e' : M) * y := by
      dsimp only [e']
      rw [LeftEhresmannMonoid.Projection.coe_inf, mul_assoc,
        LeftEhresmannMonoid.coe_proj, lproj_mul_self]
    rw [hey]
    cases htail : nf.tail with
    | nil =>
      have hy : y = (w : M) := by
        dsimp only [y]
        rw [htail, LeftEhresmannMonoid.evalTail_nil, mul_one]
      have hlt' : e' < LeftEhresmannMonoid.proj (w : M) := by rwa [← hy]
      have hsingle : (LeftEhresmannMonoid.TNormalForm.single 1 e' w hlt').eval = (e' : M) * y := by
        rw [LeftEhresmannMonoid.TNormalForm.eval_single, Submonoid.coe_one, one_mul, hy]
      rw [hU.rproj_of_eval_eq hsingle,
        LeftEhresmannMonoid.TNormalForm.rproj_single_ne_one 1 e' hw,
        LeftEhresmannMonoid.TNormalForm.rproj_of_tail_eq_nil htail]
    | cons p rest =>
      have hne : nf.tail ≠ [] := by rw [htail]; exact List.cons_ne_nil _ _
      have hdrop' : ∀ q ∈ ((e', w) :: nf.tail).dropLast, q.2 ≠ 1 := by
        intro q hq
        rw [List.dropLast_cons_of_ne_nil hne, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hw
        · exact nf.dropLast_snd_ne_one q hq'
      have hsuf' : LeftEhresmannMonoid.IsSuffixNormal ((e', w) :: nf.tail) := by
        rw [LeftEhresmannMonoid.isSuffixNormal_cons]
        exact ⟨hlt, nf.suffix_lt⟩
      let nf' : LeftEhresmannMonoid.TNormalForm M T :=
        ⟨1, (e', w) :: nf.tail, LeftEhresmannMonoid.proj_ne_one_of_isSuffixNormal hsuf',
          hdrop', hsuf'⟩
      have hnf' : nf'.eval = (e' : M) * y := by
        rw [LeftEhresmannMonoid.TNormalForm.eval_def]
        change ((1 : T) : M) * LeftEhresmannMonoid.evalTail ((e', w) :: nf.tail) = (e' : M) * y
        rw [Submonoid.coe_one, one_mul, LeftEhresmannMonoid.evalTail_cons, mul_assoc]
      have hne' : nf'.tail ≠ [] := List.cons_ne_nil _ _
      have hlast : nf'.tail.getLast hne' = nf.tail.getLast hne := by
        change ((e', w) :: nf.tail).getLast hne' = nf.tail.getLast hne
        exact List.getLast_cons hne
      by_cases hsnd : (nf.tail.getLast hne).2 = 1
      · have hsnd' : (nf'.tail.getLast hne').2 = 1 := by rw [hlast]; exact hsnd
        rw [hU.rproj_eq_getLast_of_snd_eq_one hnf' hne' hsnd',
          LeftEhresmannMonoid.TNormalForm.rproj_of_getLast_snd_eq_one hne hsnd, hlast]
      · have hsnd' : (nf'.tail.getLast hne').2 ≠ 1 := by rw [hlast]; exact hsnd
        rw [hU.rproj_eq_one_of_snd_ne_one hnf' hne' hsnd',
          LeftEhresmannMonoid.TNormalForm.rproj_of_getLast_snd_ne_one hne hsnd]

private lemma isUniqueTNormalForm_rproj_evalTail_mul {M : Type*} [Monoid M]
    [LeftEhresmannMonoid M] {T : Submonoid M} (hU : LeftEhresmannMonoid.IsUniqueTNormalForm M T)
    (hunit : ∀ s t : T, s * t = 1 → s = 1)
    (l : List (LeftEhresmannMonoid.Projection M × T)) (hl : ∀ p ∈ l, p.2 ≠ 1)
    (nf : LeftEhresmannMonoid.TNormalForm M T) :
    hU.rproj (LeftEhresmannMonoid.evalTail l * nf.eval) = nf.rproj := by
  induction l with
  | nil =>
    rw [LeftEhresmannMonoid.evalTail_nil, one_mul, hU.rproj_of_eval_eq rfl]
  | cons p rest ih =>
    rcases p with ⟨e, t⟩
    rw [LeftEhresmannMonoid.evalTail_cons, mul_assoc, mul_assoc]
    have hrest : hU.rproj (LeftEhresmannMonoid.evalTail rest * nf.eval) = nf.rproj :=
      ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    let nfRest := hU.normalForm (LeftEhresmannMonoid.evalTail rest * nf.eval)
    have hnfRest : nfRest.eval = LeftEhresmannMonoid.evalTail rest * nf.eval :=
      hU.eval_normalForm _
    rw [← hnfRest,
      isUniqueTNormalForm_rproj_step_of_ne_one hU hunit e (hl (e, t) List.mem_cons_self) nfRest]
    rw [← hU.rproj_def, hrest]

private lemma isUniqueTNormalForm_mul_rproj_of_mul_eq_one {M : Type*} [Monoid M]
    [LeftEhresmannMonoid M] {T : Submonoid M} (hU : LeftEhresmannMonoid.IsUniqueTNormalForm M T)
    (hunit : ∀ s t : T, s * t = 1 → s = 1) (a b : M) :
    hU.rproj (a * b) = hU.rproj (hU.rproj a * b) := by
  let nfA := hU.normalForm a
  let nfB := hU.normalForm b
  by_cases hne : nfA.tail = []
  · have ha : a = (nfA.head : M) := by
      have := hU.eval_normalForm a
      rw [← this, LeftEhresmannMonoid.TNormalForm.eval_def, hne,
        LeftEhresmannMonoid.evalTail_nil, mul_one]
    have hr : hU.rproj a = 1 :=
      hU.rproj_eq_one_of_tail_eq_nil (hU.eval_normalForm a) hne
    rw [hr, one_mul]
    conv_lhs => rw [ha]
    exact isUniqueTNormalForm_rproj_coe_submonoid_mul hU nfA.head b
  · set p := nfA.tail.getLast hne
    have hsplit : nfA.tail.dropLast ++ [p] = nfA.tail := List.dropLast_append_getLast hne
    by_cases hp2 : p.2 = 1
    · have hr : hU.rproj a = (p.1 : M) :=
        hU.rproj_eq_getLast_of_snd_eq_one (hU.eval_normalForm a) hne hp2
      have ha :
          a = (nfA.head : M) * LeftEhresmannMonoid.evalTail nfA.tail.dropLast * (p.1 : M) := by
        have hev := hU.eval_normalForm a
        change (nfA.head : M) * LeftEhresmannMonoid.evalTail nfA.tail = a at hev
        rw [← hsplit, LeftEhresmannMonoid.evalTail_append, LeftEhresmannMonoid.evalTail_cons,
          LeftEhresmannMonoid.evalTail_nil, hp2, Submonoid.coe_one, mul_one, mul_one,
          ← mul_assoc] at hev
        exact hev.symm
      rw [hr]
      let nfMid := hU.normalForm ((p.1 : M) * b)
      have hab : a * b =
          (nfA.head : M) * (LeftEhresmannMonoid.evalTail nfA.tail.dropLast * nfMid.eval) := by
        rw [ha, mul_assoc, mul_assoc, hU.eval_normalForm ((p.1 : M) * b)]
      rw [hab, isUniqueTNormalForm_rproj_coe_submonoid_mul hU nfA.head,
        isUniqueTNormalForm_rproj_evalTail_mul hU hunit nfA.tail.dropLast
          nfA.dropLast_snd_ne_one nfMid, ← hU.rproj_def]
    · have hr : hU.rproj a = 1 :=
        hU.rproj_eq_one_of_snd_ne_one (hU.eval_normalForm a) hne hp2
      have hne_tail : ∀ q ∈ nfA.tail, q.2 ≠ 1 := by
        intro q hq
        rw [← hsplit, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq' | rfl
        · exact nfA.dropLast_snd_ne_one q hq'
        · exact hp2
      have hab : a * b = (nfA.head : M) * (LeftEhresmannMonoid.evalTail nfA.tail * nfB.eval) := by
        have ha' := hU.eval_normalForm a
        have hb' := hU.eval_normalForm b
        rw [← ha', ← hb', LeftEhresmannMonoid.TNormalForm.eval_def, mul_assoc]
      rw [hr, one_mul, hab, isUniqueTNormalForm_rproj_coe_submonoid_mul hU nfA.head,
        isUniqueTNormalForm_rproj_evalTail_mul hU hunit nfA.tail hne_tail nfB,
        ← hU.rproj_def, hU.rproj_of_eval_eq (hU.eval_normalForm b)]

end UniqueTNormalFormRightEhresmann

/-! ### 2. $\mathcal{P}_\ell(T, X)$ as a $*$-Left Ehresmann Monoid -/

namespace PLell
section StarLeftEhresmann
variable {T : Type u} {X : Type v} [Monoid T] [SemilatticeInf X] [OrderTop X]
  [MulAction T X] [CovariantClass T X HSMul.hSMul LE.le]

/-- Canonical right projection on `PLell T X` induced by uniqueness of $\overline{T}$-normal
forms. -/
noncomputable instance instRightProj : RightProj (PLell T X) where
  rproj := (isUniqueTNormalForm (T := T) (X := X)).rproj

/-- Canonical $*$-left Ehresmann monoid structure on `PLell T X` induced by uniqueness of
$\overline{T}$-normal forms. -/
noncomputable instance instStarLeftEhresmannMonoid : StarLeftEhresmannMonoid (PLell T X) :=
  (isUniqueTNormalForm (T := T) (X := X)).toStarLeftEhresmannMonoid

private lemma rproj_def (a : PLell T X) :
    rproj a = (isUniqueTNormalForm (T := T) (X := X)).rproj a := rfl

/-- The underlying `LeftEhresmannMonoid` of `PLell.instStarLeftEhresmannMonoid` is definitionally
equal to `PLell.instLeftEhresmannMonoid`. -/
theorem instStarLeftEhresmannMonoid_toLeftEhresmannMonoid :
    (instStarLeftEhresmannMonoid (T := T) (X := X)).toLeftEhresmannMonoid =
      PLell.instLeftEhresmannMonoid := rfl

@[simp, grind =] theorem rproj_ofT (t : T) : rproj (ofT (X := X) t) = 1 :=
  (isUniqueTNormalForm (T := T) (X := X)).rproj_coe_submonoid ⟨ofT t, t, rfl⟩

@[simp, grind =] theorem rproj_ofX (x : X) : rproj (ofX (T := T) x) = ofX x :=
  (isUniqueTNormalForm (T := T) (X := X)).rproj_coe_projection (ofXOrderIsoProjection x)

@[simp, grind =] theorem rproj_ofT_mul_ofX (t : T) (x : X) :
    rproj (ofT t * ofX x) = ofX x :=
  (isUniqueTNormalForm (T := T) (X := X)).rproj_submonoid_mul_projection
    ⟨ofT t, t, rfl⟩ (ofXOrderIsoProjection x)

theorem rproj_mem_range_ofX (a : PLell T X) :
    rproj a ∈ Set.range (ofX (T := T) (X := X)) := by
  rw [← projections_eq_range_ofX]
  exact StarLeftEhresmannMonoid.rproj_mem_projections a

/-- Characterization of $\sigma$ on $\mathcal{P}_\ell(T, X)$ via the collapse map
`PLell.collapse`. -/
theorem sigmaCon_iff_collapse {a b : PLell T X} :
    LeftEhresmannMonoid.sigmaCon (PLell T X) a b ↔ collapse a = collapse b := by
  rw [← Con.eq (LeftEhresmannMonoid.sigmaCon (PLell T X)),
    ← (sigmaQuotientEquiv (T := T) (X := X)).injective.eq_iff,
    sigmaQuotientEquiv_mk, sigmaQuotientEquiv_mk]

/-- The right-Ehresmann congruence axiom $(xy)^* = (x^* y)^*$ holds in `PLell T X` whenever
`T` has no nontrivial left-inverses of `1` (`∀ s t : T, s * t = 1 → s = 1`). -/
theorem mul_rproj_of_mul_eq_one (hunit : ∀ s t : T, s * t = 1 → s = 1) (a b : PLell T X) :
    rproj (a * b) = rproj (rproj a * b) := by
  have hmrange : ∀ s t : MonoidHom.mrange (ofT (T := T) (X := X)), s * t = 1 → s = 1 := by
    intro s t h
    apply (ofTMrangeEquiv (T := T) (X := X)).symm.injective
    rw [map_one]
    exact hunit _ _ (by rw [← map_mul, h, map_one])
  exact isUniqueTNormalForm_mul_rproj_of_mul_eq_one
    (isUniqueTNormalForm (T := T) (X := X)) hmrange a b

/-- Under `∀ s t : T, s * t = 1 → s = 1`, `PLell T X` is a two-sided `EhresmannMonoid`. -/
@[expose, instance_reducible]
noncomputable def ehresmannMonoidOfMulEqOne
    (hunit : ∀ s t : T, s * t = 1 → s = 1) : EhresmannMonoid (PLell T X) where
  toLeftEhresmannMonoid := PLell.instLeftEhresmannMonoid
  toRightProj := PLell.instRightProj
  mul_rproj_self := StarLeftEhresmannSemigroup.mul_rproj_self
  rproj_mul_rproj := StarLeftEhresmannSemigroup.rproj_mul_rproj
  rproj_comm := StarLeftEhresmannSemigroup.rproj_comm
  mul_rproj := mul_rproj_of_mul_eq_one hunit
  lproj_rproj := StarLeftEhresmannSemigroup.lproj_rproj
  rproj_lproj := StarLeftEhresmannSemigroup.rproj_lproj

lemma ehresmannMonoidOfMulEqOne_toLeftEhresmannMonoid
    (hunit : ∀ s t : T, s * t = 1 → s = 1) :
    (ehresmannMonoidOfMulEqOne (T := T) (X := X) hunit).toLeftEhresmannMonoid =
      PLell.instLeftEhresmannMonoid := rfl

lemma ehresmannMonoidOfMulEqOne_toRightProj
    (hunit : ∀ s t : T, s * t = 1 → s = 1) :
    (ehresmannMonoidOfMulEqOne (T := T) (X := X) hunit).toRightProj =
      PLell.instRightProj := rfl

end StarLeftEhresmann

section Counterexample

/-- Failure of the right Ehresmann identity in `PLell (Multiplicative ℤ) Bool` under the trivial
action: `x = ofX false * ofT (ofAdd 1)` and `y = ofT (ofAdd (-1))` satisfy
`rproj (x * y) = ofX false ≠ 1 = rproj (rproj x * y)`. -/
theorem exists_not_rightEhresmann :
    ∃ (instAct : MulAction (Multiplicative ℤ) Bool)
      (instCov : CovariantClass (Multiplicative ℤ) Bool HSMul.hSMul LE.le),
      let _ := instAct
      let _ := instCov
      let x : PLell (Multiplicative ℤ) Bool := ofX false * ofT (Multiplicative.ofAdd 1)
      let y : PLell (Multiplicative ℤ) Bool := ofT (Multiplicative.ofAdd (-1))
      rproj (x * y) = ofX false ∧ rproj (rproj x * y) = 1 ∧
        rproj (x * y) ≠ rproj (rproj x * y) := by
  let instSMul : SMul (Multiplicative ℤ) Bool := ⟨fun _ b ↦ b⟩
  let instAct : MulAction (Multiplicative ℤ) Bool :=
    { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let instCov : CovariantClass (Multiplicative ℤ) Bool HSMul.hSMul LE.le :=
    ⟨fun _ _ _ h ↦ h⟩
  refine ⟨instAct, instCov, ?_⟩
  let x : PLell (Multiplicative ℤ) Bool := ofX false * ofT (Multiplicative.ofAdd 1)
  let y : PLell (Multiplicative ℤ) Bool := ofT (Multiplicative.ofAdd (-1))
  have hxy : x * y = ofX false := by
    dsimp only [x, y]
    rw [mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, mul_one]
  have hrxy : rproj (x * y) = ofX false := by rw [hxy, rproj_ofX]
  have ht1 : (⟨ofT (Multiplicative.ofAdd 1), Multiplicative.ofAdd 1, rfl⟩ :
      MonoidHom.mrange (ofT (T := Multiplicative ℤ) (X := Bool))) ≠ 1 := by
    intro h
    have h' : ofT (X := Bool) (Multiplicative.ofAdd (1 : ℤ)) = ofT 1 :=
      (congrArg Subtype.val h).trans (map_one _).symm
    have h1 : (Multiplicative.ofAdd (1 : ℤ)) = 1 := ofT_injective h'
    have h2 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
    omega
  have hlt : ofXOrderIsoProjection (T := Multiplicative ℤ) false <
      LeftEhresmannMonoid.proj (ofT (X := Bool) (Multiplicative.ofAdd (1 : ℤ))) := by
    have htop : (Multiplicative.ofAdd (1 : ℤ)) • (⊤ : Bool) = ⊤ := rfl
    have hproj1 : LeftEhresmannMonoid.proj (ofT (X := Bool) (Multiplicative.ofAdd (1 : ℤ))) =
        1 := by
      apply LeftEhresmannMonoid.Projection.coe_injective
      rw [LeftEhresmannMonoid.coe_proj, lproj_ofT, htop, ofX_top,
        LeftEhresmannMonoid.Projection.coe_one]
    change ofXOrderIsoProjection (T := Multiplicative ℤ) false <
      LeftEhresmannMonoid.proj (ofT (X := Bool) (Multiplicative.ofAdd (1 : ℤ)))
    rw [hproj1, ← LeftEhresmannMonoid.Projection.top_eq_one, ← ofXOrderIsoProjection_map_top]
    exact ofXOrderIsoProjection.lt_iff_lt.mpr (by decide)
  let t1 : MonoidHom.mrange (ofT (T := Multiplicative ℤ) (X := Bool)) :=
    ⟨ofT (Multiplicative.ofAdd 1), Multiplicative.ofAdd 1, rfl⟩
  let nf : LeftEhresmannMonoid.TNormalForm (PLell (Multiplicative ℤ) Bool)
      (MonoidHom.mrange (ofT (T := Multiplicative ℤ) (X := Bool))) :=
    LeftEhresmannMonoid.TNormalForm.single 1 (ofXOrderIsoProjection false) t1 hlt
  have hnf : nf.eval = x := by
    dsimp only [nf, x, t1]
    rw [LeftEhresmannMonoid.TNormalForm.eval_single, Submonoid.coe_one, one_mul,
      coe_ofXOrderIsoProjection]
  have hrx : rproj x = 1 := by
    rw [rproj_def, (isUniqueTNormalForm (T := Multiplicative ℤ) (X := Bool)).rproj_of_eval_eq hnf]
    exact LeftEhresmannMonoid.TNormalForm.rproj_single_ne_one 1 _ ht1 hlt
  have hrx_y : rproj (rproj x * y) = 1 := by
    rw [hrx, one_mul]
    exact rproj_ofT (Multiplicative.ofAdd (-1))
  have hne : ofX (T := Multiplicative ℤ) false ≠ 1 := by
    intro h
    rw [← ofX_top, ofX_inj] at h
    exact Bool.false_ne_true h
  exact ⟨hrxy, hrx_y, by rw [hrxy, hrx_y]; exact hne⟩

end Counterexample
end PLell

/-! ### 3. Free Left Ehresmann Monoid `FreeLeftEhresmann X` -/

namespace FreeLeftEhresmann

/-- Formal `(2, 1, 0)`-terms in the signature of left Ehresmann monoids over alphabet `X`. -/
inductive Term (X : Type u) : Type u
  | var (x : X) : Term X
  | one : Term X
  | mul (a b : Term X) : Term X
  | lproj (a : Term X) : Term X

namespace Term

/-- Evaluate a `(2, 1, 0)`-term over `X` in any monoid with `LeftProj`. -/
@[expose] def eval {X : Type u} {M : Type v} [Monoid M] [LeftProj M]
    (t : Term X) (f : X → M) : M :=
  match t with
  | .var x => f x
  | .one => 1
  | .mul a b => a.eval f * b.eval f
  | .lproj a => LeftProj.lproj (a.eval f)

@[simp, grind =] lemma eval_var {X : Type u} {M : Type v} [Monoid M] [LeftProj M]
    (f : X → M) (x : X) : (Term.var x).eval f = f x := rfl

@[simp, grind =] lemma eval_one {X : Type u} {M : Type v} [Monoid M] [LeftProj M]
    (f : X → M) : (Term.one : Term X).eval f = 1 := rfl

@[simp, grind =] lemma eval_mul {X : Type u} {M : Type v} [Monoid M] [LeftProj M]
    (f : X → M) (a b : Term X) : (Term.mul a b).eval f = a.eval f * b.eval f := rfl

@[simp, grind =] lemma eval_lproj {X : Type u} {M : Type v} [Monoid M] [LeftProj M]
    (f : X → M) (a : Term X) : (Term.lproj a).eval f = LeftProj.lproj (a.eval f) := rfl

/-- Collapse a `(2, 1, 0)`-term over `X` to `FreeMonoid X` by sending `lproj a ↦ 1`. -/
@[expose] def collapse {X : Type u} : Term X → FreeMonoid X
  | .var x => FreeMonoid.of x
  | .one => 1
  | .mul a b => a.collapse * b.collapse
  | .lproj _ => 1

@[simp, grind =] lemma collapse_var {X : Type u} (x : X) :
    (Term.var x).collapse = FreeMonoid.of x := rfl

@[simp, grind =] lemma collapse_one {X : Type u} : (Term.one : Term X).collapse = 1 := rfl

@[simp, grind =] lemma collapse_mul {X : Type u} (a b : Term X) :
    (Term.mul a b).collapse = a.collapse * b.collapse := rfl

@[simp, grind =] lemma collapse_lproj {X : Type u} (a : Term X) :
    (Term.lproj a).collapse = 1 := rfl

end Term

/-- Congruence on `Term X` generated by the monoid axioms and the four left Ehresmann
identities. -/
inductive TermRel {X : Type u} : Term X → Term X → Prop
  | refl (a : Term X) : TermRel a a
  | symm {a b : Term X} : TermRel a b → TermRel b a
  | trans {a b c : Term X} : TermRel a b → TermRel b c → TermRel a c
  | mul {a₁ a₂ b₁ b₂ : Term X} : TermRel a₁ a₂ → TermRel b₁ b₂ →
      TermRel (.mul a₁ b₁) (.mul a₂ b₂)
  | lproj {a b : Term X} : TermRel a b → TermRel (.lproj a) (.lproj b)
  | mul_assoc (a b c : Term X) : TermRel (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a : Term X) : TermRel (.mul .one a) a
  | mul_one (a : Term X) : TermRel (.mul a .one) a
  | lproj_mul_self (a : Term X) : TermRel (.mul (.lproj a) a) a
  | lproj_mul_lproj (a b : Term X) :
      TermRel (.lproj (.mul (.lproj a) (.lproj b))) (.mul (.lproj a) (.lproj b))
  | lproj_comm (a b : Term X) :
      TermRel (.mul (.lproj a) (.lproj b)) (.mul (.lproj b) (.lproj a))
  | lproj_mul (a b : Term X) :
      TermRel (.lproj (.mul a b)) (.lproj (.mul a (.lproj b)))

/-- Setoid on `Term X` given by `TermRel`. -/
@[expose] def termSetoid (X : Type u) : Setoid (Term X) where
  r := TermRel
  iseqv := ⟨TermRel.refl, TermRel.symm, TermRel.trans⟩

end FreeLeftEhresmann

/-- The free left Ehresmann monoid $\mathrm{FLE}(X)$ on a type `X`, constructed as the quotient
of `(2, 1, 0)`-terms `FreeLeftEhresmann.Term X` by the left Ehresmann congruence
`FreeLeftEhresmann.TermRel`. -/
@[expose] def FreeLeftEhresmann (X : Type u) : Type u :=
  Quotient (FreeLeftEhresmann.termSetoid X)

namespace FreeLeftEhresmann
section Presentation
variable {X : Type u}

lemma def_eq : FreeLeftEhresmann X = Quotient (termSetoid X) := rfl

/-- Canonical quotient map `Term X → FreeLeftEhresmann X`. -/
@[expose] def mk (t : Term X) : FreeLeftEhresmann X := Quotient.mk (termSetoid X) t

lemma mk_def (t : Term X) : mk t = Quotient.mk (termSetoid X) t := rfl

theorem surjective_mk : Function.Surjective (mk (X := X)) := Quotient.mk_surjective

lemma mk_eq_mk_iff {a b : Term X} : (mk a : FreeLeftEhresmann X) = mk b ↔ TermRel a b :=
  Quotient.eq (r := termSetoid X)

lemma mk_eq_mk_of_rel {a b : Term X} (h : TermRel a b) :
    (mk a : FreeLeftEhresmann X) = mk b :=
  Quotient.sound h

/-- Canonical insertion of generators `X → FreeLeftEhresmann X`. -/
@[expose] def of (x : X) : FreeLeftEhresmann X := mk (.var x)

lemma of_def (x : X) : of x = mk (.var x) := rfl

@[simp, grind =] lemma mk_var (x : X) : (mk (.var x) : FreeLeftEhresmann X) = of x := rfl

instance instOne : One (FreeLeftEhresmann X) := ⟨mk .one⟩

lemma one_def : (1 : FreeLeftEhresmann X) = mk .one := rfl

@[simp, grind =] lemma mk_one : (mk .one : FreeLeftEhresmann X) = 1 := rfl

instance instMul : Mul (FreeLeftEhresmann X) :=
  ⟨Quotient.map₂ Term.mul fun _ _ h₁ _ _ h₂ ↦ TermRel.mul h₁ h₂⟩

@[simp, grind =] lemma mk_mul (a b : Term X) :
    (mk (.mul a b) : FreeLeftEhresmann X) = mk a * mk b := rfl

instance instLeftProj : LeftProj (FreeLeftEhresmann X) :=
  ⟨Quotient.map Term.lproj fun _ _ h ↦ TermRel.lproj h⟩

@[simp, grind =] lemma mk_lproj (a : Term X) :
    (mk (.lproj a) : FreeLeftEhresmann X) = lproj (mk a) := rfl

instance instMonoid : Monoid (FreeLeftEhresmann X) where
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    mk_eq_mk_of_rel (TermRel.mul_assoc x y z)
  one_mul a := Quotient.inductionOn a fun x ↦ mk_eq_mk_of_rel (TermRel.one_mul x)
  mul_one a := Quotient.inductionOn a fun x ↦ mk_eq_mk_of_rel (TermRel.mul_one x)

instance instLeftEhresmannMonoid : LeftEhresmannMonoid (FreeLeftEhresmann X) where
  lproj_mul_self a := Quotient.inductionOn a fun x ↦
    mk_eq_mk_of_rel (TermRel.lproj_mul_self x)
  lproj_mul_lproj a b := Quotient.inductionOn₂ a b fun x y ↦
    mk_eq_mk_of_rel (TermRel.lproj_mul_lproj x y)
  lproj_comm a b := Quotient.inductionOn₂ a b fun x y ↦
    mk_eq_mk_of_rel (TermRel.lproj_comm x y)
  lproj_mul a b := Quotient.inductionOn₂ a b fun x y ↦
    mk_eq_mk_of_rel (TermRel.lproj_mul x y)

/-- Term-level induction principle on `FreeLeftEhresmann X`. -/
@[elab_as_elim]
protected theorem inductionOn_term {C : FreeLeftEhresmann X → Prop} (q : FreeLeftEhresmann X)
    (h : ∀ t : Term X, C (mk t)) : C q := Quotient.ind h q

/-- Structural induction principle on `FreeLeftEhresmann X` from `of`, `1`, `*`, and `lproj`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : FreeLeftEhresmann X → Prop} (q : FreeLeftEhresmann X)
    (of : ∀ x : X, C (FreeLeftEhresmann.of x)) (one : C 1)
    (mul : ∀ a b : FreeLeftEhresmann X, C a → C b → C (a * b))
    (lproj : ∀ a : FreeLeftEhresmann X, C a → C (lproj a)) : C q := by
  induction q using FreeLeftEhresmann.inductionOn_term with | h t =>
  induction t with
  | var x => exact of x
  | one => exact one
  | mul _ _ ha hb => exact mul _ _ ha hb
  | lproj _ ha => exact lproj _ ha

/-- Two `(2, 1, 0)`-homomorphisms out of `FreeLeftEhresmann X` agree iff they agree on `of x`. -/
theorem hom_ext {M : Type v} [Monoid M] [LeftEhresmannMonoid M] {f g : FreeLeftEhresmann X →* M}
    (hf : ∀ a : FreeLeftEhresmann X, f (lproj a) = lproj (f a))
    (hg : ∀ a : FreeLeftEhresmann X, g (lproj a) = lproj (g a))
    (hof : ∀ x : X, f (of x) = g (of x)) : f = g := by
  ext q
  induction q using FreeLeftEhresmann.inductionOn with
  | of x => exact hof x
  | one => rw [map_one, map_one]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  | lproj _ ha => rw [hf, hg, ha]

private lemma termRel_eval {M : Type v} [Monoid M] [LeftEhresmannMonoid M] (f : X → M)
    {a b : Term X} (h : TermRel a b) : a.eval f = b.eval f := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ => simp only [Term.eval_mul, ih₁, ih₂]
  | lproj _ ih => simp only [Term.eval_lproj, ih]
  | mul_assoc a b c => simp only [Term.eval_mul, mul_assoc]
  | one_mul a => simp only [Term.eval_mul, Term.eval_one, one_mul]
  | mul_one a => simp only [Term.eval_mul, Term.eval_one, mul_one]
  | lproj_mul_self a => simp only [Term.eval_mul, Term.eval_lproj, lproj_mul_self]
  | lproj_mul_lproj a b => simp only [Term.eval_lproj, Term.eval_mul, lproj_mul_lproj]
  | lproj_comm a b => simp only [Term.eval_mul, Term.eval_lproj, lproj_comm]
  | lproj_mul a b => simp only [Term.eval_lproj, Term.eval_mul]; exact lproj_mul _ _

/-- Universal `(2, 1, 0)`-lift of a map `f : X → M` into a left Ehresmann monoid `M`. -/
def lift {M : Type v} [Monoid M] [LeftEhresmannMonoid M] (f : X → M) :
    FreeLeftEhresmann X →* M where
  toFun q := Quotient.liftOn q (fun t ↦ t.eval f) fun _ _ h ↦ termRel_eval f h
  map_one' := rfl
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl

@[simp, grind =] theorem lift_mk {M : Type v} [Monoid M] [LeftEhresmannMonoid M] (f : X → M)
    (t : Term X) : lift f (mk t) = t.eval f := by rfl

@[simp, grind =] theorem lift_of {M : Type v} [Monoid M] [LeftEhresmannMonoid M] (f : X → M)
    (x : X) : lift f (of x) = f x := by rfl

@[simp, grind =] theorem lift_lproj {M : Type v} [Monoid M] [LeftEhresmannMonoid M] (f : X → M)
    (a : FreeLeftEhresmann X) : lift f (lproj a) = lproj (lift f a) := by
  induction a using FreeLeftEhresmann.inductionOn_term with | h t =>
    rw [← mk_lproj, lift_mk, Term.eval_lproj, lift_mk]

theorem lift_unique {M : Type v} [Monoid M] [LeftEhresmannMonoid M] {f : X → M}
    {g : FreeLeftEhresmann X →* M}
    (hg : ∀ a : FreeLeftEhresmann X, g (lproj a) = lproj (g a))
    (hof : ∀ x : X, g (of x) = f x) : g = lift f :=
  hom_ext hg (lift_lproj f) fun x ↦ by rw [hof, lift_of]

theorem comp_lift {M : Type v} {N : Type w} [Monoid M] [LeftEhresmannMonoid M]
    [Monoid N] [LeftEhresmannMonoid N]
    (g : M →* N) (hg : ∀ m : M, g (lproj m) = lproj (g m)) (f : X → M) :
    g.comp (lift f) = lift (g ∘ f) :=
  lift_unique (fun a ↦ by simp [hg]) fun x ↦ by simp

end Presentation

/-! ### 4. Embeddings, Collapse, and Gomes--Gould Isomorphism -/

section Structure
variable {X : Type u}

/-- Canonical monoid homomorphism `FreeMonoid X →* FreeLeftEhresmann X` extending `of`. -/
@[expose] def ofWord : FreeMonoid X →* FreeLeftEhresmann X :=
  FreeMonoid.lift of

lemma ofWord_def : (ofWord : FreeMonoid X →* FreeLeftEhresmann X) = FreeMonoid.lift of := rfl

@[simp, grind =] theorem ofWord_of (x : X) : ofWord (FreeMonoid.of x) = of x := rfl

private structure ReducedMonoidWrap (M : Type u) where
  val : M

private instance instMonoidReducedMonoidWrap {M : Type u} [Monoid M] :
    Monoid (ReducedMonoidWrap M) where
  mul a b := ⟨a.val * b.val⟩
  mul_assoc a b c := congrArg ReducedMonoidWrap.mk (mul_assoc a.val b.val c.val)
  one := ⟨1⟩
  one_mul a := congrArg ReducedMonoidWrap.mk (one_mul a.val)
  mul_one a := congrArg ReducedMonoidWrap.mk (mul_one a.val)

private instance instLeftProjReducedMonoidWrap {M : Type u} [Monoid M] :
    LeftProj (ReducedMonoidWrap M) where
  lproj _ := 1

private instance instLeftEhresmannMonoidReducedMonoidWrap {M : Type u} [Monoid M] :
    LeftEhresmannMonoid (ReducedMonoidWrap M) where
  lproj_mul_self _ := congrArg ReducedMonoidWrap.mk (one_mul _)
  lproj_mul_lproj _ _ := congrArg ReducedMonoidWrap.mk (one_mul _).symm
  lproj_comm _ _ := rfl
  lproj_mul _ _ := rfl

private lemma eval_reducedMonoidWrap (t : Term X) :
    (t.eval (fun x ↦ (⟨FreeMonoid.of x⟩ : ReducedMonoidWrap (FreeMonoid X)))).val =
      t.collapse := by
  induction t with
  | var _ => rfl
  | one => rfl
  | mul a b iha ihb =>
    rw [Term.eval_mul, Term.collapse_mul, ← iha, ← ihb]
    rfl
  | lproj _ _ => rfl

private lemma termRel_collapse {a b : Term X} (h : TermRel a b) : a.collapse = b.collapse := by
  rw [← eval_reducedMonoidWrap a, ← eval_reducedMonoidWrap b]
  exact congrArg ReducedMonoidWrap.val
    (termRel_eval (fun x ↦ (⟨FreeMonoid.of x⟩ : ReducedMonoidWrap (FreeMonoid X))) h)

/-- Canonical collapse homomorphism `FreeLeftEhresmann X →* FreeMonoid X` sending `of x` to
`FreeMonoid.of x` and every projection `lproj a` to `1`. -/
def toFreeMonoid : FreeLeftEhresmann X →* FreeMonoid X where
  toFun q := Quotient.liftOn q Term.collapse fun _ _ h ↦ termRel_collapse h
  map_one' := rfl
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl

@[simp, grind =] theorem toFreeMonoid_mk (t : Term X) :
    toFreeMonoid (mk t) = t.collapse := by rfl

@[simp, grind =] theorem toFreeMonoid_of (x : X) :
    toFreeMonoid (of x) = FreeMonoid.of x := by rfl

@[simp, grind =] theorem toFreeMonoid_lproj (a : FreeLeftEhresmann X) :
    toFreeMonoid (lproj a) = 1 := by
  induction a using FreeLeftEhresmann.inductionOn_term with | h t => rfl

@[simp] theorem toFreeMonoid_comp_ofWord :
    (toFreeMonoid (X := X)).comp (ofWord (X := X)) = MonoidHom.id (FreeMonoid X) := by
  apply FreeMonoid.hom_eq
  intro x
  simp only [MonoidHom.comp_apply, ofWord_of, toFreeMonoid_of, MonoidHom.id_apply]

@[simp, grind =] theorem toFreeMonoid_ofWord (w : FreeMonoid X) :
    toFreeMonoid (ofWord w) = w :=
  DFunLike.congr_fun toFreeMonoid_comp_ofWord w

/-- `FreeLeftEhresmann.ofWord` is injective: `FreeMonoid X` embeds into
`FreeLeftEhresmann X`. -/
theorem ofWord_injective : Function.Injective (ofWord (X := X)) :=
  Function.LeftInverse.injective toFreeMonoid_ofWord

@[simp] theorem ofWord_inj {w₁ w₂ : FreeMonoid X} : ofWord w₁ = ofWord w₂ ↔ w₁ = w₂ :=
  ofWord_injective.eq_iff

theorem of_injective : Function.Injective (of (X := X)) := by
  intro x y h
  exact FreeMonoid.of_injective (ofWord_injective h)

@[simp] theorem of_inj {x y : X} : (of x : FreeLeftEhresmann X) = of y ↔ x = y :=
  of_injective.eq_iff

/-- The canonical submonoid $T \le \mathrm{FLE}(X)$ generated by
`Set.range FreeLeftEhresmann.of`. -/
@[expose] def submonoidT (X : Type u) : Submonoid (FreeLeftEhresmann X) :=
  MonoidHom.mrange (ofWord (X := X))

lemma submonoidT_def (X : Type u) :
    submonoidT X = MonoidHom.mrange (ofWord (X := X)) := rfl

theorem mem_submonoidT_iff {a : FreeLeftEhresmann X} :
    a ∈ submonoidT X ↔ ∃ w : FreeMonoid X, ofWord w = a := Iff.rfl

theorem of_mem_submonoidT (x : X) : of x ∈ submonoidT X :=
  ⟨FreeMonoid.of x, rfl⟩

/-- Canonical monoid isomorphism `FreeMonoid X ≃* submonoidT X`. -/
@[expose] def freeMonoidEquivSubmonoidT : FreeMonoid X ≃* submonoidT X where
  toFun w := ⟨ofWord w, w, rfl⟩
  invFun y := toFreeMonoid (y : FreeLeftEhresmann X)
  left_inv w := toFreeMonoid_ofWord w
  right_inv y := by
    obtain ⟨w, hw⟩ := y.2
    apply Subtype.ext
    change ofWord (toFreeMonoid (y : FreeLeftEhresmann X)) = (y : FreeLeftEhresmann X)
    rw [← hw, toFreeMonoid_ofWord]
  map_mul' w₁ w₂ := Subtype.ext (map_mul ofWord w₁ w₂)

@[simp, grind =] lemma freeMonoidEquivSubmonoidT_apply (w : FreeMonoid X) :
    (freeMonoidEquivSubmonoidT w : FreeLeftEhresmann X) = ofWord w := rfl

@[simp, grind =] lemma freeMonoidEquivSubmonoidT_symm_apply (t : submonoidT X) :
    (freeMonoidEquivSubmonoidT.symm t : FreeMonoid X) = toFreeMonoid (t : FreeLeftEhresmann X) :=
  rfl

theorem freeMonoid_mul_eq_one (s t : FreeMonoid X) (h : s * t = 1) : s = 1 := by
  ext1
  have h' := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at h'
  exact h'.1

theorem submonoidT_mul_eq_one (s t : submonoidT X) (h : s * t = 1) : s = 1 := by
  apply (freeMonoidEquivSubmonoidT (X := X)).symm.injective
  rw [map_one]
  exact freeMonoid_mul_eq_one _ _ (by rw [← map_mul, h, map_one])

/-- `FreeLeftEhresmann X` is generated as a monoid by its projections and `submonoidT X`. -/
theorem closure_projections_union_submonoidT_eq_top :
    Submonoid.closure
      ((LeftEhresmannMonoid.projections (FreeLeftEhresmann X) : Set (FreeLeftEhresmann X)) ∪
        (submonoidT X : Set (FreeLeftEhresmann X))) = ⊤ := by
  refine eq_top_iff.mpr fun a ha ↦ ?_
  clear ha
  induction a using FreeLeftEhresmann.inductionOn with
  | of x => exact Submonoid.subset_closure (Or.inr (of_mem_submonoidT x))
  | one => exact Submonoid.one_mem _
  | mul _ _ ha hb => exact Submonoid.mul_mem _ ha hb
  | lproj a _ =>
    exact Submonoid.subset_closure (Or.inl (LeftEhresmannMonoid.lproj_mem_projections a))

/-- `FreeLeftEhresmann X` is generated as a semigroup by its projections and `submonoidT X`. -/
theorem subsemigroupClosure_projections_union_submonoidT_eq_top :
    Subsemigroup.closure
      ((LeftEhresmannMonoid.projections (FreeLeftEhresmann X) : Set (FreeLeftEhresmann X)) ∪
        (submonoidT X : Set (FreeLeftEhresmann X))) = ⊤ :=
  (LeftEhresmannMonoid.subsemigroupClosure_projections_union_eq_top_iff_submonoidClosure
    (submonoidT X)).mpr closure_projections_union_submonoidT_eq_top

private def toPLell (X : Type u) :
    FreeLeftEhresmann X →*
      PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :=
  lift fun x ↦ PLell.ofT ⟨of x, of_mem_submonoidT x⟩

private lemma toPLell_of (x : X) :
    toPLell X (of x) = PLell.ofT (freeMonoidEquivSubmonoidT (FreeMonoid.of x)) := by
  rw [toPLell, lift_of]; rfl

private lemma toPLell_lproj (a : FreeLeftEhresmann X) :
    toPLell X (lproj a) = lproj (toPLell X a) :=
  lift_lproj _ a

private lemma toPLell_ofWord (w : FreeMonoid X) :
    toPLell X (ofWord w) = PLell.ofT (freeMonoidEquivSubmonoidT w) := by
  have h : (toPLell X).comp (ofWord (X := X)) =
      PLell.ofT.comp (freeMonoidEquivSubmonoidT (X := X)).toMonoidHom := by
    apply FreeMonoid.hom_eq
    intro x
    rw [MonoidHom.comp_apply, ofWord_of, toPLell_of, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
  exact DFunLike.congr_fun h w

private lemma toPLell_coe_submonoidT (t : submonoidT X) :
    toPLell X (t : FreeLeftEhresmann X) = PLell.ofT t := by
  obtain ⟨w, hw⟩ := t.2
  have ht : t = freeMonoidEquivSubmonoidT w := Subtype.ext hw.symm
  rw [ht, freeMonoidEquivSubmonoidT_apply, toPLell_ofWord]

private lemma fromPLell_comp_toPLell (a : FreeLeftEhresmann X) :
    LeftEhresmannMonoid.fromPLell (submonoidT X) (toPLell X a) = a := by
  have h : (LeftEhresmannMonoid.fromPLell (submonoidT X)).comp (toPLell X) =
      MonoidHom.id (FreeLeftEhresmann X) := by
    apply hom_ext
    · intro x
      rw [MonoidHom.comp_apply, toPLell_lproj, LeftEhresmannMonoid.fromPLell_lproj]
      rfl
    · intro _; rfl
    · intro x
      rw [MonoidHom.comp_apply, toPLell_of, LeftEhresmannMonoid.fromPLell_ofT,
        freeMonoidEquivSubmonoidT_apply, ofWord_of, MonoidHom.id_apply]
  exact DFunLike.congr_fun h a

private lemma toPLell_coe_projection (e : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :
    toPLell X (e : FreeLeftEhresmann X) = PLell.ofX e := by
  obtain ⟨a, ha⟩ := e.coe_mem
  have he : (e : FreeLeftEhresmann X) = lproj a := ha.symm
  obtain ⟨e', he'⟩ := PLell.mem_projections_iff_exists_ofX.mp
    (LeftEhresmannMonoid.lproj_mem_projections (toPLell X a))
  have h1 : toPLell X (e : FreeLeftEhresmann X) = PLell.ofX e' := by
    rw [he, toPLell_lproj, he']
  have h2 := congrArg (LeftEhresmannMonoid.fromPLell (submonoidT X)) h1
  rw [fromPLell_comp_toPLell, LeftEhresmannMonoid.fromPLell_ofX] at h2
  have heq : e = e' := LeftEhresmannMonoid.Projection.coe_injective h2
  rw [← heq] at h1
  exact h1

private lemma toPLell_comp_fromPLell
    (q : PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) :
    toPLell X (LeftEhresmannMonoid.fromPLell (submonoidT X) q) = q := by
  induction q using PLell.inductionOn with
  | ofT t => rw [LeftEhresmannMonoid.fromPLell_ofT, toPLell_coe_submonoidT]
  | ofX e => rw [LeftEhresmannMonoid.fromPLell_ofX, toPLell_coe_projection]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb]

/-- Gomes--Gould structure isomorphism
`FreeLeftEhresmann X ≃* PLell (submonoidT X) (Projection (FreeLeftEhresmann X))` preserving
`lproj`. -/
def equivPLell :
    FreeLeftEhresmann X ≃*
      PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) where
  toFun := toPLell X
  invFun := LeftEhresmannMonoid.fromPLell (submonoidT X)
  left_inv := fromPLell_comp_toPLell
  right_inv := toPLell_comp_fromPLell
  map_mul' := map_mul (toPLell X)

@[simp, grind =] theorem equivPLell_symm_apply
    (q : PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) :
    (equivPLell (X := X)).symm q = LeftEhresmannMonoid.fromPLell (submonoidT X) q := by rfl

@[simp, grind =] theorem equivPLell_lproj (a : FreeLeftEhresmann X) :
    equivPLell (lproj a) = lproj (equivPLell a) :=
  toPLell_lproj a

@[simp, grind =] theorem equivPLell_of (x : X) :
    equivPLell (of x) = PLell.ofT (freeMonoidEquivSubmonoidT (FreeMonoid.of x)) :=
  toPLell_of x

@[simp, grind =] theorem equivPLell_ofWord (w : FreeMonoid X) :
    equivPLell (ofWord w) = PLell.ofT (freeMonoidEquivSubmonoidT w) :=
  toPLell_ofWord w

@[simp, grind =] theorem equivPLell_coe_submonoidT (t : submonoidT X) :
    equivPLell (t : FreeLeftEhresmann X) = PLell.ofT t :=
  toPLell_coe_submonoidT t

@[simp, grind =] theorem equivPLell_coe_projection
    (e : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :
    equivPLell (e : FreeLeftEhresmann X) = PLell.ofX e :=
  toPLell_coe_projection e

@[grind =] theorem equivPLell_symm_ofT (t : submonoidT X) :
    (equivPLell (X := X)).symm (PLell.ofT t) = (t : FreeLeftEhresmann X) := by
  rw [equivPLell_symm_apply, LeftEhresmannMonoid.fromPLell_ofT]

@[grind =] theorem equivPLell_symm_ofX
    (e : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :
    (equivPLell (X := X)).symm (PLell.ofX e) = (e : FreeLeftEhresmann X) := by
  rw [equivPLell_symm_apply, LeftEhresmannMonoid.fromPLell_ofX]

private lemma equivPLell_proj (a : FreeLeftEhresmann X) :
    (PLell.ofXOrderIsoProjection
      (T := submonoidT X) (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))
      (LeftEhresmannMonoid.proj a) =
      LeftEhresmannMonoid.proj (equivPLell a) := by
  apply LeftEhresmannMonoid.Projection.coe_injective
  rw [PLell.coe_ofXOrderIsoProjection, LeftEhresmannMonoid.coe_proj,
    ← equivPLell_coe_projection, LeftEhresmannMonoid.coe_proj, equivPLell_lproj]

private def mapTailPairPLell
    (p : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X) × submonoidT X) :
    LeftEhresmannMonoid.Projection
        (PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) ×
      MonoidHom.mrange
        (PLell.ofT (T := submonoidT X)
          (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) :=
  (PLell.ofXOrderIsoProjection p.1, ⟨PLell.ofT p.2, p.2, rfl⟩)

private lemma mapTailPairPLell_injective :
    Function.Injective (mapTailPairPLell (X := X)) := by
  rintro ⟨e₁, t₁⟩ ⟨e₂, t₂⟩ h
  simp only [mapTailPairPLell, Prod.mk.injEq] at h
  exact Prod.ext (PLell.ofXOrderIsoProjection.injective h.1)
    (PLell.ofT_injective (congrArg Subtype.val h.2))

private lemma dropLast_map_aux {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).dropLast = l.dropLast.map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at ih ⊢
      exact congrArg (f a :: ·) ih

private lemma evalTail_map_mapTailPairPLell
    (l : List (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X) × submonoidT X)) :
    LeftEhresmannMonoid.evalTail (l.map mapTailPairPLell) =
      equivPLell (LeftEhresmannMonoid.evalTail l) := by
  induction l with
  | nil => simp only [List.map_nil, LeftEhresmannMonoid.evalTail_nil, map_one]
  | cons p rest ih =>
    rcases p with ⟨e, t⟩
    rw [List.map_cons, LeftEhresmannMonoid.evalTail_cons, LeftEhresmannMonoid.evalTail_cons,
      map_mul, map_mul, ih]
    dsimp only [mapTailPairPLell]
    rw [PLell.coe_ofXOrderIsoProjection, equivPLell_coe_projection, equivPLell_coe_submonoidT]

private def pushTNormalForm
    (nf : LeftEhresmannMonoid.TNormalForm (FreeLeftEhresmann X) (submonoidT X)) :
    LeftEhresmannMonoid.TNormalForm
      (PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))
      (MonoidHom.mrange (PLell.ofT (T := submonoidT X)
        (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))) :=
  LeftEhresmannMonoid.TNormalForm.mkOfSuffix
    ⟨PLell.ofT nf.head, nf.head, rfl⟩
    (nf.tail.map mapTailPairPLell)
    (fun q hq ↦ by
      rw [dropLast_map_aux] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      intro h1
      apply nf.dropLast_snd_ne_one p hp
      have h1' : PLell.ofT (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) p.2 = 1 :=
        congrArg Subtype.val h1
      rw [← map_one (PLell.ofT (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))] at h1'
      exact PLell.ofT_injective h1')
    (by
      have hstep :
          ∀ l : List (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X) × submonoidT X),
            LeftEhresmannMonoid.IsSuffixNormal l →
            LeftEhresmannMonoid.IsSuffixNormal (l.map mapTailPairPLell) := by
        intro l hl
        induction l with
        | nil => trivial
        | cons p rest ih =>
          rcases p with ⟨e, t⟩
          rw [List.map_cons, LeftEhresmannMonoid.isSuffixNormal_cons]
          refine ⟨?_, ih hl.2⟩
          change PLell.ofXOrderIsoProjection e <
            LeftEhresmannMonoid.proj
              ((PLell.ofT t :
                PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) *
                LeftEhresmannMonoid.evalTail (rest.map mapTailPairPLell))
          rw [evalTail_map_mapTailPairPLell, ← equivPLell_coe_submonoidT, ← map_mul,
            ← equivPLell_proj]
          exact PLell.ofXOrderIsoProjection.lt_iff_lt.mpr hl.1
      exact hstep nf.tail nf.suffix_lt)

private lemma eval_pushTNormalForm
    (nf : LeftEhresmannMonoid.TNormalForm (FreeLeftEhresmann X) (submonoidT X)) :
    (pushTNormalForm nf).eval = equivPLell nf.eval := by
  rw [LeftEhresmannMonoid.TNormalForm.eval_def, LeftEhresmannMonoid.TNormalForm.eval_def, map_mul]
  change PLell.ofT nf.head * LeftEhresmannMonoid.evalTail (nf.tail.map mapTailPairPLell) =
    equivPLell (nf.head : FreeLeftEhresmann X) * equivPLell (LeftEhresmannMonoid.evalTail nf.tail)
  rw [evalTail_map_mapTailPairPLell, equivPLell_coe_submonoidT]

private lemma pushTNormalForm_injective :
    Function.Injective (pushTNormalForm (X := X)) := by
  intro nf₁ nf₂ h
  have h1 : PLell.ofT (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) nf₁.head =
      PLell.ofT nf₂.head :=
    congrArg (fun nf ↦ (nf.head :
      PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))) h
  have h2 := congrArg LeftEhresmannMonoid.TNormalForm.tail h
  exact LeftEhresmannMonoid.TNormalForm.ext (PLell.ofT_injective h1)
    (List.map_injective_iff.mpr mapTailPairPLell_injective h2)

/-- `FreeLeftEhresmann X` has uniqueness of `submonoidT X`-normal forms. -/
theorem isUniqueTNormalForm :
    LeftEhresmannMonoid.IsUniqueTNormalForm (FreeLeftEhresmann X) (submonoidT X) := by
  rw [LeftEhresmannMonoid.isUniqueTNormalForm_iff]
  refine ⟨closure_projections_union_submonoidT_eq_top, fun nf₁ nf₂ heq ↦ ?_⟩
  have hev : (pushTNormalForm nf₁).eval = (pushTNormalForm nf₂).eval := by
    rw [eval_pushTNormalForm, eval_pushTNormalForm, heq]
  have hPL :=
    (LeftEhresmannMonoid.isUniqueTNormalForm_iff.mp
      (PLell.isUniqueTNormalForm (T := submonoidT X)
        (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))).2 hev
  exact pushTNormalForm_injective hPL

/-- Canonical right projection on `FreeLeftEhresmann X` induced by uniqueness of
`submonoidT X`-normal forms. -/
noncomputable instance instRightProj : RightProj (FreeLeftEhresmann X) where
  rproj := (isUniqueTNormalForm (X := X)).rproj

/-- `FreeLeftEhresmann X` is a $*$-left Ehresmann monoid. -/
noncomputable instance instStarLeftEhresmannMonoid :
    StarLeftEhresmannMonoid (FreeLeftEhresmann X) :=
  (isUniqueTNormalForm (X := X)).toStarLeftEhresmannMonoid

lemma rproj_def (a : FreeLeftEhresmann X) :
    rproj a = (isUniqueTNormalForm (X := X)).rproj a := rfl

theorem instStarLeftEhresmannMonoid_toLeftEhresmannMonoid :
    (instStarLeftEhresmannMonoid (X := X)).toLeftEhresmannMonoid =
      FreeLeftEhresmann.instLeftEhresmannMonoid := rfl

theorem equivPLell_rproj (a : FreeLeftEhresmann X) :
    equivPLell (rproj a) = rproj (equivPLell a) := by
  have ha : (pushTNormalForm ((isUniqueTNormalForm (X := X)).normalForm a)).eval =
      equivPLell a := by
    rw [eval_pushTNormalForm, (isUniqueTNormalForm (X := X)).eval_normalForm]
  rw [PLell.rproj_def, (PLell.isUniqueTNormalForm (T := submonoidT X)
    (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))).rproj_of_eval_eq ha]
  set nf := (isUniqueTNormalForm (X := X)).normalForm a
  rw [rproj_def, (isUniqueTNormalForm (X := X)).rproj_def]
  by_cases hne : nf.tail = []
  · have hne' : (pushTNormalForm nf).tail = [] := by
      change nf.tail.map mapTailPairPLell = []
      rw [hne, List.map_nil]
    rw [LeftEhresmannMonoid.TNormalForm.rproj_of_tail_eq_nil hne,
      LeftEhresmannMonoid.TNormalForm.rproj_of_tail_eq_nil hne', map_one]
  · have hne' : (pushTNormalForm nf).tail ≠ [] := by
      change nf.tail.map mapTailPairPLell ≠ []
      exact mt List.map_eq_nil_iff.mp hne
    have hlast : (pushTNormalForm nf).tail.getLast hne' =
        mapTailPairPLell (nf.tail.getLast hne) := by
      change (nf.tail.map mapTailPairPLell).getLast hne' = _
      exact List.getLast_map hne'
    by_cases hsnd : (nf.tail.getLast hne).2 = 1
    · have hsnd' : ((pushTNormalForm nf).tail.getLast hne').2 = 1 := by
        rw [hlast]
        apply Subtype.ext
        change PLell.ofT (nf.tail.getLast hne).2 = 1
        rw [hsnd, map_one]
      rw [LeftEhresmannMonoid.TNormalForm.rproj_of_getLast_snd_eq_one hne hsnd,
        LeftEhresmannMonoid.TNormalForm.rproj_of_getLast_snd_eq_one hne' hsnd', hlast]
      change equivPLell ((nf.tail.getLast hne).1 : FreeLeftEhresmann X) =
        (PLell.ofXOrderIsoProjection (T := submonoidT X) (nf.tail.getLast hne).1 :
          PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))
      rw [PLell.coe_ofXOrderIsoProjection, equivPLell_coe_projection]
    · have hsnd' : ((pushTNormalForm nf).tail.getLast hne').2 ≠ 1 := by
        intro h1
        apply hsnd
        have h1' : PLell.ofT (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))
            (nf.tail.getLast hne).2 = 1 := by
          have := congrArg Subtype.val h1
          rw [hlast] at this
          exact this
        rw [← map_one (PLell.ofT (X := LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)))]
          at h1'
        exact PLell.ofT_injective h1'
      rw [LeftEhresmannMonoid.TNormalForm.rproj_of_getLast_snd_ne_one hne hsnd,
        LeftEhresmannMonoid.TNormalForm.rproj_of_getLast_snd_ne_one hne' hsnd', map_one]

theorem mul_rproj (a b : FreeLeftEhresmann X) :
    rproj (a * b) = rproj (rproj a * b) := by
  apply (equivPLell (X := X)).injective
  rw [equivPLell_rproj, map_mul, equivPLell_rproj, map_mul, equivPLell_rproj]
  exact PLell.mul_rproj_of_mul_eq_one submonoidT_mul_eq_one _ _

/-- `FreeLeftEhresmann X` is in fact a two-sided `EhresmannMonoid`, obtained by transporting
`PLell.ehresmannMonoidOfMulEqOne` along `equivPLell`. -/
@[expose, instance_reducible]
noncomputable def ehresmannMonoid : EhresmannMonoid (FreeLeftEhresmann X) where
  toLeftEhresmannMonoid := FreeLeftEhresmann.instLeftEhresmannMonoid
  toRightProj := FreeLeftEhresmann.instRightProj
  mul_rproj_self := StarLeftEhresmannSemigroup.mul_rproj_self
  rproj_mul_rproj := StarLeftEhresmannSemigroup.rproj_mul_rproj
  rproj_comm := StarLeftEhresmannSemigroup.rproj_comm
  mul_rproj := mul_rproj
  lproj_rproj := StarLeftEhresmannSemigroup.lproj_rproj
  rproj_lproj := StarLeftEhresmannSemigroup.rproj_lproj

lemma ehresmannMonoid_toLeftEhresmannMonoid :
    (ehresmannMonoid (X := X)).toLeftEhresmannMonoid =
      FreeLeftEhresmann.instLeftEhresmannMonoid := rfl

lemma ehresmannMonoid_toRightProj :
    (ehresmannMonoid (X := X)).toRightProj =
      FreeLeftEhresmann.instRightProj := rfl

/-- Left action of `FreeMonoid X` on `LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)`
induced along `ofWord`. -/
instance instMulActionFreeMonoidProjection :
    MulAction (FreeMonoid X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :=
  MulAction.compHom _ (ofWord (X := X))

@[grind =] lemma smul_freeMonoid_projection_def (w : FreeMonoid X)
    (e : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :
    w • e = (ofWord w) • e := rfl

instance instCovariantClassFreeMonoidProjection :
    CovariantClass (FreeMonoid X)
      (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) HSMul.hSMul LE.le where
  elim w _ _ h := LeftEhresmannMonoid.Projection.smul_mono_right (ofWord w) h

private def plSubmonoidTToFreeMonoid (X : Type u) :
    PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) →*
      PLell (FreeMonoid X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :=
  PLell.lift
    (PLell.ofT.comp (freeMonoidEquivSubmonoidT (X := X)).symm.toMonoidHom)
    PLell.ofXOrderIsoProjection
    PLell.ofXOrderIsoProjection_map_top
    PLell.ofXOrderIsoProjection_map_inf
    fun t e ↦ by
      apply LeftEhresmannMonoid.Projection.coe_injective
      rw [PLell.coe_ofXOrderIsoProjection, LeftEhresmannMonoid.coe_proj,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, PLell.coe_ofXOrderIsoProjection,
        PLell.lproj_ofT_mul_ofX, PLell.ofX_inj]
      change (t : FreeLeftEhresmann X) • e =
        (freeMonoidEquivSubmonoidT (X := X)).symm t • e
      rw [smul_freeMonoid_projection_def, ← freeMonoidEquivSubmonoidT_apply,
        MulEquiv.apply_symm_apply]

private def plFreeMonoidToSubmonoidT (X : Type u) :
    PLell (FreeMonoid X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) →*
      PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :=
  PLell.lift
    (PLell.ofT.comp (freeMonoidEquivSubmonoidT (X := X)).toMonoidHom)
    PLell.ofXOrderIsoProjection
    PLell.ofXOrderIsoProjection_map_top
    PLell.ofXOrderIsoProjection_map_inf
    fun w e ↦ by
      apply LeftEhresmannMonoid.Projection.coe_injective
      rw [PLell.coe_ofXOrderIsoProjection, LeftEhresmannMonoid.coe_proj,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, PLell.coe_ofXOrderIsoProjection,
        PLell.lproj_ofT_mul_ofX, PLell.ofX_inj]
      change w • e = (freeMonoidEquivSubmonoidT (X := X) w : FreeLeftEhresmann X) • e
      rw [smul_freeMonoid_projection_def, freeMonoidEquivSubmonoidT_apply]

private lemma plFreeMonoidToSubmonoidT_comp_plSubmonoidTToFreeMonoid (X : Type u)
    (q : PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) :
    plFreeMonoidToSubmonoidT X (plSubmonoidTToFreeMonoid X q) = q := by
  induction q using PLell.inductionOn with
  | ofT t =>
    rw [plSubmonoidTToFreeMonoid, PLell.lift_ofT, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      plFreeMonoidToSubmonoidT, PLell.lift_ofT, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
  | ofX e =>
    rw [plSubmonoidTToFreeMonoid, PLell.lift_ofX, PLell.coe_ofXOrderIsoProjection,
      plFreeMonoidToSubmonoidT, PLell.lift_ofX, PLell.coe_ofXOrderIsoProjection]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb]

private lemma plSubmonoidTToFreeMonoid_comp_plFreeMonoidToSubmonoidT (X : Type u)
    (q : PLell (FreeMonoid X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X))) :
    plSubmonoidTToFreeMonoid X (plFreeMonoidToSubmonoidT X q) = q := by
  induction q using PLell.inductionOn with
  | ofT w =>
    rw [plFreeMonoidToSubmonoidT, PLell.lift_ofT, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      plSubmonoidTToFreeMonoid, PLell.lift_ofT, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  | ofX e =>
    rw [plFreeMonoidToSubmonoidT, PLell.lift_ofX, PLell.coe_ofXOrderIsoProjection,
      plSubmonoidTToFreeMonoid, PLell.lift_ofX, PLell.coe_ofXOrderIsoProjection]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb]

private def plSubmonoidTEquivFreeMonoid (X : Type u) :
    PLell (submonoidT X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) ≃*
      PLell (FreeMonoid X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) where
  toFun := plSubmonoidTToFreeMonoid X
  invFun := plFreeMonoidToSubmonoidT X
  left_inv := plFreeMonoidToSubmonoidT_comp_plSubmonoidTToFreeMonoid X
  right_inv := plSubmonoidTToFreeMonoid_comp_plFreeMonoidToSubmonoidT X
  map_mul' := map_mul (plSubmonoidTToFreeMonoid X)

/-- Gomes--Gould structure isomorphism
`FreeLeftEhresmann X ≃* PLell (FreeMonoid X) (Projection (FreeLeftEhresmann X))` preserving
`lproj`. -/
noncomputable def equivPLellFreeMonoid :
    FreeLeftEhresmann X ≃*
      PLell (FreeMonoid X) (LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :=
  (equivPLell (X := X)).trans (plSubmonoidTEquivFreeMonoid X)

@[simp, grind =] theorem equivPLellFreeMonoid_lproj (a : FreeLeftEhresmann X) :
    equivPLellFreeMonoid (lproj a) = lproj (equivPLellFreeMonoid a) := by
  change plSubmonoidTToFreeMonoid X (equivPLell (lproj a)) =
    lproj (plSubmonoidTToFreeMonoid X (equivPLell a))
  rw [equivPLell_lproj, plSubmonoidTToFreeMonoid, PLell.lift_lproj]

@[simp, grind =] theorem equivPLellFreeMonoid_ofWord (w : FreeMonoid X) :
    equivPLellFreeMonoid (ofWord w) = PLell.ofT w := by
  change plSubmonoidTToFreeMonoid X (equivPLell (ofWord w)) = PLell.ofT w
  rw [equivPLell_ofWord, plSubmonoidTToFreeMonoid, PLell.lift_ofT, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

@[simp, grind =] theorem equivPLellFreeMonoid_of (x : X) :
    equivPLellFreeMonoid (of x) = PLell.ofT (FreeMonoid.of x) :=
  equivPLellFreeMonoid_ofWord (FreeMonoid.of x)

@[simp, grind =] theorem equivPLellFreeMonoid_coe_projection
    (e : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :
    equivPLellFreeMonoid (e : FreeLeftEhresmann X) = PLell.ofX e := by
  change plSubmonoidTToFreeMonoid X (equivPLell (e : FreeLeftEhresmann X)) = PLell.ofX e
  rw [equivPLell_coe_projection, plSubmonoidTToFreeMonoid, PLell.lift_ofX,
    PLell.coe_ofXOrderIsoProjection]

@[simp, grind =] theorem equivPLellFreeMonoid_symm_ofT (w : FreeMonoid X) :
    (equivPLellFreeMonoid (X := X)).symm (PLell.ofT w) = ofWord w := by
  rw [MulEquiv.symm_apply_eq, equivPLellFreeMonoid_ofWord]

@[simp, grind =] theorem equivPLellFreeMonoid_symm_ofX
    (e : LeftEhresmannMonoid.Projection (FreeLeftEhresmann X)) :
    (equivPLellFreeMonoid (X := X)).symm (PLell.ofX e) = (e : FreeLeftEhresmann X) := by
  rw [MulEquiv.symm_apply_eq, equivPLellFreeMonoid_coe_projection]

end Structure

/-! ### 5. Concrete `[Nontrivial]` Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `FreeLeftEhresmann Bool`: `FreeLeftEhresmann Bool` is
nontrivial, non-reduced (`lproj (of true) ≠ 1`), embeds `FreeMonoid Bool` injectively, and fails
the left ample identity (`of true * lproj (of false) ≠ lproj (of true * of false) * of true`),
detected via `equivPLell` and `PLell.actHom`. -/
private theorem bool_witness :
    Nontrivial (FreeLeftEhresmann Bool) ∧
      lproj (of true) ≠ 1 ∧
      ¬ LeftEhresmannMonoid.IsReduced (FreeLeftEhresmann Bool) ∧
      Function.Injective (ofWord (X := Bool)) ∧
      of true * lproj (of false) ≠ lproj (of true * of false) * of true := by
  let p₀ : PFunMonoid Bool := ⟨fun _ ↦ Part.none⟩
  have hp₀_ne_one : lproj p₀ ≠ 1 := by
    intro h
    have hmem : true ∈ (lproj p₀).toPFun true ↔ true ∈ (1 : PFunMonoid Bool).toPFun true := by
      rw [h]
    have h1 : true ∈ (1 : PFunMonoid Bool).toPFun true := by
      change true ∈ PFun.id Bool true
      simp
    have h0 : true ∈ (lproj p₀).toPFun true := hmem.mpr h1
    change true ∈ PFun.res id p₀.toPFun.Dom true at h0
    rw [PFun.mem_res] at h0
    obtain ⟨hdom, _⟩ := h0
    rw [PFun.mem_dom] at hdom
    obtain ⟨y, hy⟩ := hdom
    exact Part.notMem_none y hy
  have hlproj_true : lproj (of true) ≠ 1 := by
    intro h
    have h1 := congrArg (lift fun _ : Bool ↦ p₀) h
    rw [lift_lproj, lift_of, map_one] at h1
    exact hp₀_ne_one h1
  have hlproj_false : lproj (of false) ≠ 1 := by
    intro h
    have h1 := congrArg (lift fun _ : Bool ↦ p₀) h
    rw [lift_lproj, lift_of, map_one] at h1
    exact hp₀_ne_one h1
  have hof_true_ne_one : (of true : FreeLeftEhresmann Bool) ≠ 1 := by
    intro h
    have h1 := congrArg toFreeMonoid h
    rw [toFreeMonoid_of, map_one] at h1
    exact FreeMonoid.of_ne_one true h1
  have hnred : ¬ LeftEhresmannMonoid.IsReduced (FreeLeftEhresmann Bool) :=
    fun hred ↦ hlproj_true
      (LeftEhresmannMonoid.isReduced_iff_forall_lproj_eq_one.mp hred (of true))
  refine ⟨⟨⟨of true, 1, hof_true_ne_one⟩⟩, hlproj_true, hnred, ofWord_injective, ?_⟩
  intro hamp
  let T := submonoidT Bool
  let E := LeftEhresmannMonoid.Projection (FreeLeftEhresmann Bool)
  let tT : T := ⟨of true, of_mem_submonoidT true⟩
  let eF : E := LeftEhresmannMonoid.proj (of false)
  let eTF : E := LeftEhresmannMonoid.proj (of true * of false)
  have heF_lt : eF < ⊤ := by
    rw [LeftEhresmannMonoid.Projection.top_eq_one]
    refine lt_of_le_of_ne eF.le_one fun heq ↦ hlproj_false ?_
    have := congrArg LeftEhresmannMonoid.Projection.coe heq
    simpa only [eF, LeftEhresmannMonoid.coe_proj, LeftEhresmannMonoid.Projection.coe_one]
      using this
  have hnot_le : ¬ tT • (⊤ : E) ≤ eTF := by
    intro hle
    have h1 := LeftEhresmannMonoid.Projection.le_iff_coe_mul_eq.mp hle
    rw [Submonoid.smul_def, LeftEhresmannMonoid.Projection.coe_smul,
      LeftEhresmannMonoid.Projection.coe_top, mul_one] at h1
    have hcoe : lproj (of true) * lproj (of true * of false) = lproj (of true) := h1
    let g : Bool → PFunMonoid Bool := fun b ↦ if b then 1 else p₀
    have hg := congrArg (lift g) hcoe
    simp only [map_mul, lift_lproj, lift_of, g, ↓reduceIte, LeftEhresmannMonoid.lproj_one,
      one_mul] at hg
    exact hp₀_ne_one hg
  let e' : E := eTF ⊓ (tT • (⊤ : E))
  have he'_lt : e' < tT • (⊤ : E) := by
    refine lt_of_le_of_ne inf_le_right fun heq ↦ hnot_le ?_
    calc tT • (⊤ : E) = eTF ⊓ (tT • (⊤ : E)) := heq.symm
      _ ≤ eTF := inf_le_left
  let s₁ : NormSeq T E :=
    ⟨tT, [(eF, 1)], by simp, ⟨by simpa only [NormSeq.evalPlus_nil, one_smul] using heF_lt,
      trivial⟩⟩
  let s₂ : NormSeq T E :=
    ⟨1, [(e', tT)], by simp, ⟨by simpa only [NormSeq.evalPlus_nil] using he'_lt, trivial⟩⟩
  have htT : freeMonoidEquivSubmonoidT (FreeMonoid.of true) = tT := rfl
  have hL : equivPLell (of true * lproj (of false)) = PLell.evalNormSeq s₁ := by
    rw [map_mul, equivPLell_of, htT, ← LeftEhresmannMonoid.coe_proj (of false),
      equivPLell_coe_projection, PLell.evalNormSeq_def]
    change PLell.ofT tT * PLell.ofX eF =
      PLell.ofT tT * PLell.evalTailNormSeq [(eF, 1)]
    rw [PLell.evalTailNormSeq_cons, PLell.evalTailNormSeq_nil, map_one, mul_one, mul_one]
  have hR : equivPLell (lproj (of true * of false) * of true) = PLell.evalNormSeq s₂ := by
    rw [map_mul, ← LeftEhresmannMonoid.coe_proj (of true * of false), equivPLell_coe_projection,
      equivPLell_of, htT]
    change PLell.ofX eTF * PLell.ofT tT = PLell.evalNormSeq s₂
    calc PLell.ofX eTF * PLell.ofT tT
        = PLell.ofX eTF * (PLell.ofX (tT • (⊤ : E)) * PLell.ofT tT) := by
          rw [PLell.ofX_smul_top_mul_ofT]
      _ = (PLell.ofX eTF * PLell.ofX (tT • (⊤ : E))) * PLell.ofT tT := (mul_assoc _ _ _).symm
      _ = PLell.ofX e' * PLell.ofT tT := by rw [← PLell.ofX_inf]
      _ = PLell.evalNormSeq s₂ := by
          rw [PLell.evalNormSeq_def]
          change PLell.ofX e' * PLell.ofT tT =
            PLell.ofT 1 * PLell.evalTailNormSeq [(e', tT)]
          rw [PLell.evalTailNormSeq_cons, PLell.evalTailNormSeq_nil, map_one, one_mul, mul_one]
  have hact := congrArg (fun a ↦ (PLell.actHom (equivPLell a) NormSeq.one).head) hamp
  rw [hL, hR, PLell.actHom_evalNormSeq_one, PLell.actHom_evalNormSeq_one] at hact
  exact hof_true_ne_one (congrArg Subtype.val hact)

end Witnesses
end FreeLeftEhresmann
end Semigroup
end PaperLib
