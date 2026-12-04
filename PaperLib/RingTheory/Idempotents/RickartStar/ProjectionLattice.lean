module

public import PaperLib.Algebra.Star.VeryProper
public import PaperLib.RingTheory.CoreInverse.Basic
public import PaperLib.RingTheory.Idempotents.RickartStar.Basic
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.Semisimple.Homological

import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.RingTheory.Semisimple.Star

/-!
# Projection Lattices, Regularity, and Baer $*$-Rings

This module establishes Berberian's projection lattice theorem on
`PaperLib.StarRing.StarProjection A` for any Rickart $*$-ring $A$, characterizes von Neumann
regular elements via Moore–Penrose, $\{1,3\}$-, and $\{1,4\}$-invertibility together with explicit
left/right projection formulas for Penrose and core inverses, proves the converse that every von
Neumann regular $*$-ring with proper involution is a Rickart $*$-ring, introduces Baer $*$-rings
(`PaperLib.StarRing.IsBaerStarRing`), and proves Berberian's completeness theorem and the left
Artinian proper $*$-ring theorem with concrete matrix and domain archetypes. All results are proved
under standard Lean axioms.

## Main definitions

- `PaperLib.StarRing.StarProjection.supProj`, `PaperLib.StarRing.StarProjection.infProj`,
  `PaperLib.StarRing.StarProjection.instLattice`: Berberian's explicit join
  $q + \mathrm{RP}(p(1 - q))$, meet, and bounded orthomodular `Lattice` structure on
  `PaperLib.StarRing.StarProjection A`.
- `PaperLib.StarRing.moorePenroseLeftProj`, `PaperLib.StarRing.moorePenroseRightProj`: bundled
  Moore–Penrose $*$-projections $a a^\dagger$ and $a^\dagger a$ in a regular Rickart $*$-ring.
- `PaperLib.StarRing.IsBaerStarRing`, `PaperLib.StarRing.StarProjection.sSupProj`,
  `PaperLib.StarRing.StarProjection.sInfProj`,
  `PaperLib.StarRing.StarProjection.instCompleteLattice`: Baer $*$-ring class and the induced
  `CompleteLattice` structure on `PaperLib.StarRing.StarProjection A`.

## Main results

- `PaperLib.StarRing.StarProjection.coe_sup`, `PaperLib.StarRing.StarProjection.coe_sup'`,
  `PaperLib.StarRing.StarProjection.coe_inf`, `PaperLib.StarRing.StarProjection.compl_sup`,
  `PaperLib.StarRing.StarProjection.compl_inf`,
  `PaperLib.StarRing.StarProjection.inf_eq_compl_sup_compl`,
  `PaperLib.StarRing.StarProjection.inf_compl_eq_sdiffOfLE`,
  `PaperLib.StarRing.StarProjection.sup_inf_compl_of_le`,
  `PaperLib.StarRing.StarProjection.mul_sup_eq_zero`,
  `PaperLib.StarRing.StarProjection.sup_mul_eq_zero`,
  `PaperLib.StarRing.StarProjection.sup_mul_self_eq_mul_right`,
  `PaperLib.StarRing.StarProjection.sup_mul_self_eq_mul_left`,
  `PaperLib.StarRing.StarProjection.inf_mul_self_eq_mul_right`,
  `PaperLib.StarRing.StarProjection.inf_mul_self_eq_mul_left`,
  `PaperLib.StarRing.StarProjection.commute_sup`, `PaperLib.StarRing.StarProjection.commute_inf`:
  Berberian's lattice formulas, De Morgan and orthomodular laws, and binary semi-invariance and
  commutativity corollaries.
- `PaperLib.IsInnerInverse.moorePenroseInverse_eq_rightProj_mul_leftProj`,
  `PaperLib.IsVonNeumannRegularElem.span_right_eq_span_leftProj`,
  `PaperLib.IsVonNeumannRegularElem.span_left_eq_span_rightProj`,
  `PaperLib.StarRing.isVonNeumannRegularElem_iff_isMoorePenroseInvertible`,
  `PaperLib.StarRing.isOneThreeInvertible_iff_isVonNeumannRegularElem`,
  `PaperLib.StarRing.isOneFourInvertible_iff_isVonNeumannRegularElem`,
  `PaperLib.StarRing.isVonNeumannRegularElem_rickart_tfae`,
  `PaperLib.StarRing.IsMoorePenroseInvertible.mul_moorePenroseInverse_eq_leftProj`,
  `PaperLib.StarRing.IsMoorePenroseInvertible.moorePenroseInverse_mul_eq_rightProj`,
  `PaperLib.IsVonNeumannRegularElem.mul_moorePenroseInverse_eq_leftProj`,
  `PaperLib.IsVonNeumannRegularElem.moorePenroseInverse_mul_eq_rightProj`,
  `PaperLib.StarRing.IsCoreInvertible.mul_coreInverse_eq_leftProj`,
  `PaperLib.StarRing.IsDualCoreInvertible.dualCoreInverse_mul_eq_rightProj`,
  `PaperLib.StarRing.isMoorePenroseInvertible`, `PaperLib.StarRing.mul_moorePenroseInverse`,
  `PaperLib.StarRing.moorePenroseInverse_mul`,
  `PaperLib.StarRing.StarProjection.coe_sup_of_isVonNeumannRegular`,
  `PaperLib.StarRing.StarProjection.coe_inf_of_isVonNeumannRegular`,
  `PaperLib.StarRing.isRickartStarRing_of_forall_isMoorePenroseInvertible`,
  `PaperLib.StarRing.isMoorePenroseInvertible_of_isVonNeumannRegular_of_isProperStar`,
  `PaperLib.StarRing.isRickartStarRing_of_isVonNeumannRegular_of_isProperStar`: von Neumann
  regularity, Moore–Penrose invertibility, core/dual-core projection formulas, and the
  proper-involution converse.
- `PaperLib.StarRing.isBaerStarRing_iff_leftAnnihilator`,
  `PaperLib.StarRing.IsBaerStarRing.toIsRickartStarRing`,
  `PaperLib.StarRing.isBaerStarRing_iff_isRickartStarRing_and_forall_exists_isLUB`,
  `PaperLib.StarRing.rightAnnihilator_eq_span_one_sub_iSup_rightProj`,
  `PaperLib.StarRing.leftAnnihilator_eq_span_one_sub_iSup_leftProj`,
  `PaperLib.StarRing.isBaerStarRing_of_isArtinianRing_of_isProperStar`,
  `PaperLib.Matrix.isProperStar_fin_two_zmod_three`,
  `PaperLib.Matrix.isVonNeumannRegular_fin_two_zmod_three`,
  `PaperLib.Matrix.isBaerStarRing_fin_two_zmod_three`,
  `PaperLib.Matrix.isVonNeumannRegular_of_field`,
  `PaperLib.Matrix.instIsBaerStarRingOfIsVeryProperStar`,
  `PaperLib.StarRing.IsBaerStarRing.of_noZeroDivisors`, `PaperLib.Int.instIsBaerStarRing`,
  `PaperLib.Int.isBaerStarRing_and_not_isVonNeumannRegular`: Berberian's completeness theorem, left
  Artinian proper $*$-rings, and concrete matrix and domain witnesses.

## Implementation notes

- All public declarations live inside `namespace PaperLib` with plain `public section`. Only the
  computational projection and lattice constructors (`supProj`, `infProj`, `moorePenroseLeftProj`,
  `moorePenroseRightProj`, `sSupProj`, `sInfProj`) carry `@[expose]`, while
  `PaperLib.StarRing.IsBaerStarRing` remains unexposed behind `isBaerStarRing_iff` and
  `isBaerStarRing_def`.
- The finite-matrix instances on `Matrix (Fin 2) (Fin 2) (ZMod 3)` are `scoped` to
  `PaperLib.StarRing` to avoid polluting global typeclass search.

## References

- I. Kaplansky, *Rings of Operators*, University of Chicago lecture notes (1956); W. A. Benjamin,
  1968.
- S. K. Berberian, *Baer $*$-Rings*, Grundlehren der mathematischen Wissenschaften 195, Springer,
  1972, doi:10.1007/978-3-642-15071-5.
- K. R. Goodearl, *Von Neumann Regular Rings*, Pitman, 1979.
-/

public section

namespace PaperLib

/-! ### Part 1: Berberian's Projection Lattice -/

namespace StarRing.StarProjection

section Lattice

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsRickartStarRing A]

/-- Orthogonality $q \cdot \mathrm{RP}(p(1 - q)) = 0$ of $q$ with the Peirce corner projection. -/
theorem mul_rightProj_mul_one_sub_eq_zero (p q : StarProjection A) :
    (q : A) * (StarRing.rightProj ((p : A) * (1 - (q : A))) : A) = 0 := by
  have hpq : ((p : A) * (1 - (q : A))) * (q : A) = 0 := by
    rw [mul_assoc, q.isStarProjection.one_sub_mul_self, mul_zero]
  have hrq := StarRing.mul_eq_zero_iff_rightProj_mul_eq_zero.mp hpq
  simpa only [star_mul, q.star_coe, (StarRing.rightProj _).star_coe, star_zero] using
    congrArg star hrq

/-- Explicit binary join $q + \mathrm{RP}(p(1 - q))$ of two bundled $*$-projections in a Rickart
$*$-ring $A$. -/
@[expose] noncomputable def supProj (p q : StarProjection A) : StarProjection A :=
  q.orthAdd (StarRing.rightProj ((p : A) * (1 - (q : A))))
    (mul_rightProj_mul_one_sub_eq_zero p q)

/-- Definitional unfolding of `PaperLib.StarRing.StarProjection.supProj`. -/
theorem supProj_def (p q : StarProjection A) :
    supProj p q =
      q.orthAdd (StarRing.rightProj ((p : A) * (1 - (q : A))))
        (mul_rightProj_mul_one_sub_eq_zero p q) := rfl

@[simp, grind =] theorem coe_supProj (p q : StarProjection A) :
    ((supProj p q : StarProjection A) : A) =
      (q : A) + (StarRing.rightProj ((p : A) * (1 - (q : A))) : A) := rfl

/-- Left upper-bound law $p \le \mathrm{supProj}(p, q)$. -/
theorem le_supProj_left (p q : StarProjection A) : p ≤ supProj p q := by
  let r := StarRing.rightProj ((p : A) * (1 - (q : A)))
  have hqr : (q : A) * (r : A) = 0 := mul_rightProj_mul_one_sub_eq_zero p q
  have h1 : (1 - (q : A)) * (1 - (r : A)) = 1 - ((q : A) + (r : A)) := by
    calc (1 - (q : A)) * (1 - (r : A))
        = 1 - (q : A) - (r : A) + (q : A) * (r : A) := by noncomm_ring
      _ = 1 - ((q : A) + (r : A)) := by rw [hqr, add_zero, sub_sub]
  have h0 : (p : A) * (1 - (supProj p q : A)) = 0 := by
    calc (p : A) * (1 - (supProj p q : A))
        = (p : A) * ((1 - (q : A)) * (1 - (r : A))) := by rw [coe_supProj, ← h1]
      _ = ((p : A) * (1 - (q : A))) * (1 - (r : A)) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [mul_sub, mul_one, StarRing.mul_rightProj, sub_self]
  rw [mul_sub, mul_one, sub_eq_zero] at h0
  exact le_iff_mul_eq_left.mpr h0.symm

/-- Right upper-bound law $q \le \mathrm{supProj}(p, q)$. -/
theorem le_supProj_right (p q : StarProjection A) : q ≤ supProj p q :=
  le_orthAdd_left q _ _

/-- Least-upper-bound universal property of `PaperLib.StarRing.StarProjection.supProj`. -/
theorem supProj_le {p q u : StarProjection A} (hp : p ≤ u) (hq : q ≤ u) :
    supProj p q ≤ u := by
  refine orthAdd_le _ hq (StarRing.mul_coe_eq_self_iff_rightProj_le.mp ?_)
  calc ((p : A) * (1 - (q : A))) * (u : A)
      = (p : A) * (u : A) - (p : A) * ((q : A) * (u : A)) := by noncomm_ring
    _ = (p : A) - (p : A) * (q : A) := by
        rw [le_iff_mul_eq_left.mp hp, le_iff_mul_eq_left.mp hq]
    _ = (p : A) * (1 - (q : A)) := by noncomm_ring

/-- Explicit binary meet $(q^{\mathrm{c}} \vee p^{\mathrm{c}})^{\mathrm{c}}$ of two bundled
$*$-projections in a Rickart $*$-ring $A$. -/
@[expose] noncomputable def infProj (p q : StarProjection A) : StarProjection A :=
  (supProj qᶜ pᶜ)ᶜ

/-- Definitional unfolding of `PaperLib.StarRing.StarProjection.infProj`. -/
theorem infProj_def (p q : StarProjection A) : infProj p q = (supProj qᶜ pᶜ)ᶜ := rfl

/-- Left lower-bound law $\mathrm{infProj}(p, q) \le p$. -/
theorem infProj_le_left (p q : StarProjection A) : infProj p q ≤ p := by
  rw [infProj_def, ← compl_le_compl_iff, compl_compl]; exact le_supProj_right qᶜ pᶜ

/-- Right lower-bound law $\mathrm{infProj}(p, q) \le q$. -/
theorem infProj_le_right (p q : StarProjection A) : infProj p q ≤ q := by
  rw [infProj_def, ← compl_le_compl_iff, compl_compl]; exact le_supProj_left qᶜ pᶜ

/-- Greatest-lower-bound universal property of `PaperLib.StarRing.StarProjection.infProj`. -/
theorem le_infProj {u p q : StarProjection A} (hp : u ≤ p) (hq : u ≤ q) : u ≤ infProj p q := by
  rw [infProj_def, ← compl_le_compl_iff, compl_compl]
  exact supProj_le (compl_le_compl_iff.mpr hq) (compl_le_compl_iff.mpr hp)

@[simp, grind =] theorem coe_infProj (p q : StarProjection A) :
    ((infProj p q : StarProjection A) : A) =
      (p : A) - (StarRing.leftProj ((p : A) * (1 - (q : A))) : A) := by
  have hst : (1 - (q : A)) * (1 - (1 - (p : A))) = star ((p : A) * (1 - (q : A))) := by
    rw [sub_sub_cancel, star_mul, star_sub, star_one, p.star_coe, q.star_coe]
  rw [infProj_def, coe_compl, coe_supProj, coe_compl, coe_compl, hst, StarRing.rightProj_star]; abel

/-- **Berberian's projection lattice theorem**: in any Rickart $*$-ring $A$, the poset
`PaperLib.StarRing.StarProjection A` of $*$-projections is a lattice. -/
noncomputable instance instLattice : Lattice (StarProjection A) where
  __ := (inferInstance : PartialOrder (StarProjection A))
  sup := supProj
  le_sup_left := le_supProj_left
  le_sup_right := le_supProj_right
  sup_le _ _ _ := supProj_le
  inf := infProj
  inf_le_left := infProj_le_left
  inf_le_right := infProj_le_right
  le_inf _ _ _ := le_infProj

/-- Underlying ring formula $p \vee q = q + \mathrm{RP}(p(1 - q))$ in
`PaperLib.StarRing.StarProjection A`. -/
theorem coe_sup (p q : StarProjection A) :
    ((p ⊔ q : StarProjection A) : A) =
      (q : A) + (StarRing.rightProj ((p : A) * (1 - (q : A))) : A) := rfl

/-- Symmetric ring formula $p \vee q = p + \mathrm{RP}(q(1 - p))$ in
`PaperLib.StarRing.StarProjection A`. -/
theorem coe_sup' (p q : StarProjection A) :
    ((p ⊔ q : StarProjection A) : A) =
      (p : A) + (StarRing.rightProj ((q : A) * (1 - (p : A))) : A) := by rw [sup_comm, coe_sup]

/-- Underlying ring formula $p \wedge q = p - \mathrm{LP}(p(1 - q))$ in
`PaperLib.StarRing.StarProjection A`. -/
theorem coe_inf (p q : StarProjection A) :
    ((p ⊓ q : StarProjection A) : A) =
      (p : A) - (StarRing.leftProj ((p : A) * (1 - (q : A))) : A) := coe_infProj p q

/-- De Morgan expression $p \wedge q = (p^{\mathrm{c}} \vee q^{\mathrm{c}})^{\mathrm{c}}$. -/
theorem inf_eq_compl_sup_compl (p q : StarProjection A) : p ⊓ q = (pᶜ ⊔ qᶜ)ᶜ := by
  change (qᶜ ⊔ pᶜ)ᶜ = (pᶜ ⊔ qᶜ)ᶜ; rw [sup_comm]

@[simp] theorem compl_inf (p q : StarProjection A) : (p ⊓ q)ᶜ = pᶜ ⊔ qᶜ := by
  rw [inf_eq_compl_sup_compl, compl_compl]

@[simp] theorem compl_sup (p q : StarProjection A) : (p ⊔ q)ᶜ = pᶜ ⊓ qᶜ := by
  rw [inf_eq_compl_sup_compl, compl_compl, compl_compl]

/-- For orthogonal $*$-projections ($p q = 0$), $p \vee q$ agrees with `p.orthAdd q h`. -/
theorem sup_eq_orthAdd {p q : StarProjection A} (h : (p : A) * (q : A) = 0) :
    p ⊔ q = p.orthAdd q h :=
  le_antisymm (sup_le (le_orthAdd_left p q h) (le_orthAdd_right p q h))
    (orthAdd_le h le_sup_left le_sup_right)

/-- For orthogonal $*$-projections ($p q = 0$), $(p \vee q : A) = p + q$. -/
theorem coe_sup_of_mul_eq_zero {p q : StarProjection A} (h : (p : A) * (q : A) = 0) :
    ((p ⊔ q : StarProjection A) : A) = (p : A) + (q : A) := by rw [sup_eq_orthAdd h, coe_orthAdd]

/-- When $p \le q$, the meet $q \wedge p^{\mathrm{c}}$ equals `sdiffOfLE h`. -/
theorem inf_compl_eq_sdiffOfLE {p q : StarProjection A} (h : p ≤ q) : q ⊓ pᶜ = sdiffOfLE h := by
  refine le_antisymm ?_ (le_inf (sdiffOfLE_le h)
    (le_compl_iff_mul_eq_zero.mpr (sdiffOfLE_mul_eq_zero h)))
  have h1 := le_iff_mul_eq_left.mp (inf_le_left (a := q) (b := pᶜ))
  have h2 := le_compl_iff_mul_eq_zero.mp (inf_le_right (a := q) (b := pᶜ))
  exact le_iff_mul_eq_left.mpr (by rw [coe_sdiffOfLE, mul_sub, h1, h2, sub_zero])

/-- When $p \le q$ in `PaperLib.StarRing.StarProjection A`,
$(q \wedge p^{\mathrm{c}} : A) = q - p$. -/
theorem coe_inf_compl_of_le {p q : StarProjection A} (h : p ≤ q) :
    ((q ⊓ pᶜ : StarProjection A) : A) = (q : A) - (p : A) := by
  rw [inf_compl_eq_sdiffOfLE h, coe_sdiffOfLE]

/-- **Orthomodular law** in `PaperLib.StarRing.StarProjection A`: if $p \le q$, then
$p \vee (q \wedge p^{\mathrm{c}}) = q$. -/
theorem sup_inf_compl_of_le {p q : StarProjection A} (h : p ≤ q) :
    p ⊔ (q ⊓ pᶜ) = q := by
  rw [inf_compl_eq_sdiffOfLE h, sup_eq_orthAdd (mul_sdiffOfLE_eq_zero h)]; ext; simp

/-- Right annihilation by binary joins: if $y p = 0$ and $y q = 0$, then $y (p \vee q) = 0$. -/
theorem mul_sup_eq_zero {p q : StarProjection A} {y : A}
    (hp : y * (p : A) = 0) (hq : y * (q : A) = 0) :
    y * ((p ⊔ q : StarProjection A) : A) = 0 :=
  mul_coe_eq_zero_of_isLUB isLUB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Left annihilation by binary joins: if $p y = 0$ and $q y = 0$, then $(p \vee q) y = 0$. -/
theorem sup_mul_eq_zero {p q : StarProjection A} {y : A}
    (hp : (p : A) * y = 0) (hq : (q : A) * y = 0) :
    ((p ⊔ q : StarProjection A) : A) * y = 0 :=
  coe_mul_eq_zero_of_isLUB isLUB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Right semi-invariance under binary joins: if $p x p = x p$ and $q x q = x q$, then
$(p \vee q) x (p \vee q) = x (p \vee q)$. -/
theorem sup_mul_self_eq_mul_right {p q : StarProjection A} {x : A}
    (hp : (p : A) * x * p = x * p) (hq : (q : A) * x * q = x * q) :
    ((p ⊔ q : StarProjection A) : A) * x * ((p ⊔ q : StarProjection A) : A) =
      x * ((p ⊔ q : StarProjection A) : A) :=
  mul_self_eq_mul_right_of_isLUB isLUB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Left semi-invariance under binary joins: if $p x p = p x$ and $q x q = q x$, then
$(p \vee q) x (p \vee q) = (p \vee q) x$. -/
theorem sup_mul_self_eq_mul_left {p q : StarProjection A} {x : A}
    (hp : (p : A) * x * p = p * x) (hq : (q : A) * x * q = q * x) :
    ((p ⊔ q : StarProjection A) : A) * x * ((p ⊔ q : StarProjection A) : A) =
      ((p ⊔ q : StarProjection A) : A) * x :=
  mul_self_eq_mul_left_of_isLUB isLUB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Right semi-invariance under binary meets: if $p x p = x p$ and $q x q = x q$, then
$(p \wedge q) x (p \wedge q) = x (p \wedge q)$. -/
theorem inf_mul_self_eq_mul_right {p q : StarProjection A} {x : A}
    (hp : (p : A) * x * p = x * p) (hq : (q : A) * x * q = x * q) :
    ((p ⊓ q : StarProjection A) : A) * x * ((p ⊓ q : StarProjection A) : A) =
      x * ((p ⊓ q : StarProjection A) : A) :=
  mul_self_eq_mul_right_of_isGLB isGLB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Left semi-invariance under binary meets: if $p x p = p x$ and $q x q = q x$, then
$(p \wedge q) x (p \wedge q) = (p \wedge q) x$. -/
theorem inf_mul_self_eq_mul_left {p q : StarProjection A} {x : A}
    (hp : (p : A) * x * p = p * x) (hq : (q : A) * x * q = q * x) :
    ((p ⊓ q : StarProjection A) : A) * x * ((p ⊓ q : StarProjection A) : A) =
      ((p ⊓ q : StarProjection A) : A) * x :=
  mul_self_eq_mul_left_of_isGLB isGLB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Commutativity with $x \in A$ is preserved under binary joins in
`PaperLib.StarRing.StarProjection A`. -/
theorem commute_sup {p q : StarProjection A} {x : A}
    (hp : Commute (p : A) x) (hq : Commute (q : A) x) :
    Commute ((p ⊔ q : StarProjection A) : A) x :=
  commute_of_isLUB isLUB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

/-- Commutativity with $x \in A$ is preserved under binary meets in
`PaperLib.StarRing.StarProjection A`. -/
theorem commute_inf {p q : StarProjection A} {x : A}
    (hp : Commute (p : A) x) (hq : Commute (q : A) x) :
    Commute ((p ⊓ q : StarProjection A) : A) x :=
  commute_of_isGLB isGLB_pair (by rintro r (rfl | rfl); exacts [hp, hq])

end Lattice

end StarRing.StarProjection

/-! ### Part 2: Von Neumann Regularity and Moore–Penrose Invertibility -/

section RegularRickartProjections

variable {A : Type*} [Ring A] [_root_.StarRing A] [StarRing.IsRickartStarRing A]

private lemma mul_inner_mul_leftProj {a x : A} (hx : IsInnerInverse a x) :
    a * (x * (StarRing.leftProj a : A)) = (StarRing.leftProj a : A) := by
  have h0 : (1 - a * x) * a = 0 := by rw [sub_mul, one_mul, hx.eq, sub_self]
  have hlp := StarRing.mul_eq_zero_iff_leftProj_mul_eq_zero.mp h0
  rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at hlp; exact hlp.symm

private lemma rightProj_mul_inner_mul {a x : A} (hx : IsInnerInverse a x) :
    ((StarRing.rightProj a : A) * x) * a = (StarRing.rightProj a : A) := by
  have h0 : a * (1 - x * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hx.eq, sub_self]
  have hrp := StarRing.mul_eq_zero_iff_rightProj_mul_eq_zero.mp h0
  rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at hrp; exact hrp.symm

/-- In a Rickart $*$-ring, if $x$ is an inner inverse of $a$, then $x \cdot \mathrm{LP}(a)$ is a
$\{1,3\}$-inverse of $a$. -/
theorem IsInnerInverse.isOneThreeInverse_mul_leftProj {a x : A} (hx : IsInnerInverse a x) :
    _root_.StarRing.IsOneThreeInverse a (x * (StarRing.leftProj a : A)) := by
  rw [_root_.StarRing.isOneThreeInverse_iff, mul_inner_mul_leftProj hx]
  exact ⟨StarRing.leftProj_mul a, (StarRing.leftProj a).star_coe⟩

/-- In a Rickart $*$-ring, if $x$ is an inner inverse of $a$, then $\mathrm{RP}(a) \cdot x$ is a
$\{1,4\}$-inverse of $a$. -/
theorem IsInnerInverse.isOneFourInverse_rightProj_mul {a x : A} (hx : IsInnerInverse a x) :
    _root_.StarRing.IsOneFourInverse a ((StarRing.rightProj a : A) * x) := by
  have hmul := rightProj_mul_inner_mul hx
  rw [_root_.StarRing.isOneFourInverse_iff, hmul]
  exact ⟨by rw [mul_assoc, hmul, StarRing.mul_rightProj], (StarRing.rightProj a).star_coe⟩

/-- In a Rickart $*$-ring, if $x$ is an inner inverse of $a$, then
$\mathrm{RP}(a) x a x \mathrm{LP}(a)$ is the Moore–Penrose inverse of $a$. -/
theorem IsInnerInverse.isMoorePenroseInverse_rightProj_mul_leftProj {a x : A}
    (hx : IsInnerInverse a x) :
    _root_.StarRing.IsMoorePenroseInverse a
      ((StarRing.rightProj a : A) * x * a * x * (StarRing.leftProj a : A)) := by
  simpa only [mul_assoc] using _root_.StarRing.isMoorePenroseInverse_mul_of_oneFour_of_oneThree
    (IsInnerInverse.isOneThreeInverse_mul_leftProj hx)
    (IsInnerInverse.isOneFourInverse_rightProj_mul hx)

/-- Explicit formula $a^\dagger = \mathrm{RP}(a) x a x \mathrm{LP}(a)$ for the Moore–Penrose
inverse of $a$ from any inner inverse $x$ in a Rickart $*$-ring. -/
theorem IsInnerInverse.moorePenroseInverse_eq_rightProj_mul_leftProj {a x : A}
    (hx : IsInnerInverse a x) :
    _root_.StarRing.moorePenroseInverse a =
      (StarRing.rightProj a : A) * x * a * x * (StarRing.leftProj a : A) :=
  (IsInnerInverse.isMoorePenroseInverse_rightProj_mul_leftProj
    hx).eq_moorePenroseInverse.symm

/-- In a Rickart $*$-ring, every von Neumann regular element $a$ generates the same principal right
ideal as its left projection: $a A = \mathrm{LP}(a) A$. -/
theorem IsVonNeumannRegularElem.span_right_eq_span_leftProj {a : A}
    (ha : IsVonNeumannRegularElem a) :
    Submodule.span Aᵐᵒᵖ ({a} : Set A) =
      Submodule.span Aᵐᵒᵖ ({(StarRing.leftProj a : A)} : Set A) := by
  obtain ⟨x, hx⟩ := ha
  have h13 := IsInnerInverse.isOneThreeInverse_mul_leftProj hx
  rw [h13.isInnerInverse.span_right_eq_span_mul_right, mul_inner_mul_leftProj hx]

/-- In a Rickart $*$-ring, every von Neumann regular element $a$ generates the same principal left
ideal as its right projection: $A a = A \cdot \mathrm{RP}(a)$. -/
theorem IsVonNeumannRegularElem.span_left_eq_span_rightProj {a : A}
    (ha : IsVonNeumannRegularElem a) :
    Submodule.span A ({a} : Set A) =
      Submodule.span A ({(StarRing.rightProj a : A)} : Set A) := by
  obtain ⟨x, hx⟩ := ha
  rw [(IsInnerInverse.isOneFourInverse_rightProj_mul hx).isInnerInverse.span_left_eq_span_mul_left,
    rightProj_mul_inner_mul hx]

end RegularRickartProjections

namespace StarRing

section RickartRegularPenrose

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsRickartStarRing A]

/-- In a Rickart $*$-ring, an element is von Neumann regular if and only if it is Moore–Penrose
invertible. -/
theorem isVonNeumannRegularElem_iff_isMoorePenroseInvertible {a : A} :
    IsVonNeumannRegularElem a ↔ _root_.StarRing.IsMoorePenroseInvertible a :=
  ⟨fun ⟨_, hx⟩ ↦
      (IsInnerInverse.isMoorePenroseInverse_rightProj_mul_leftProj hx).isMoorePenroseInvertible,
    fun ⟨_, hy⟩ ↦ hy.isOneThreeInverse.isOneThreeInvertible.isVonNeumannRegularElem⟩

/-- In a Rickart $*$-ring, an element is $\{1,3\}$-invertible if and only if it is von Neumann
regular. -/
theorem isOneThreeInvertible_iff_isVonNeumannRegularElem {a : A} :
    _root_.StarRing.IsOneThreeInvertible a ↔ IsVonNeumannRegularElem a :=
  ⟨_root_.StarRing.IsOneThreeInvertible.isVonNeumannRegularElem,
    fun ⟨_, hx⟩ ↦ (IsInnerInverse.isOneThreeInverse_mul_leftProj hx).isOneThreeInvertible⟩

/-- In a Rickart $*$-ring, an element is $\{1,4\}$-invertible if and only if it is von Neumann
regular. -/
theorem isOneFourInvertible_iff_isVonNeumannRegularElem {a : A} :
    _root_.StarRing.IsOneFourInvertible a ↔ IsVonNeumannRegularElem a :=
  ⟨_root_.StarRing.IsOneFourInvertible.isVonNeumannRegularElem,
    fun ⟨_, hx⟩ ↦ (IsInnerInverse.isOneFourInverse_rightProj_mul hx).isOneFourInvertible⟩

/-- Four-way `List.TFAE` equivalence in any Rickart $*$-ring between von Neumann regularity,
$\{1,3\}$-invertibility, $\{1,4\}$-invertibility, and Moore–Penrose invertibility. -/
theorem isVonNeumannRegularElem_rickart_tfae (a : A) :
    List.TFAE [IsVonNeumannRegularElem a, _root_.StarRing.IsOneThreeInvertible a,
      _root_.StarRing.IsOneFourInvertible a, _root_.StarRing.IsMoorePenroseInvertible a] := by
  tfae_have 2 ↔ 1 := isOneThreeInvertible_iff_isVonNeumannRegularElem
  tfae_have 3 ↔ 1 := isOneFourInvertible_iff_isVonNeumannRegularElem
  tfae_have 1 ↔ 4 := isVonNeumannRegularElem_iff_isMoorePenroseInvertible
  tfae_finish

/-- For any $\{1,3\}$-inverse $y$ of $a$ in a Rickart $*$-ring, $a y = \mathrm{LP}(a)$. -/
theorem IsOneThreeInverse.mul_eq_leftProj {a y : A} (hy : _root_.StarRing.IsOneThreeInverse a y) :
    a * y = (leftProj a : A) :=
  (hy.mul_eq_mul (IsInnerInverse.isOneThreeInverse_mul_leftProj hy.isInnerInverse)).trans
    (mul_inner_mul_leftProj hy.isInnerInverse)

/-- For any $\{1,4\}$-inverse $y$ of $a$ in a Rickart $*$-ring, $y a = \mathrm{RP}(a)$. -/
theorem IsOneFourInverse.mul_eq_rightProj {a y : A} (hy : _root_.StarRing.IsOneFourInverse a y) :
    y * a = (rightProj a : A) :=
  (hy.mul_eq_mul (IsInnerInverse.isOneFourInverse_rightProj_mul hy.isInnerInverse)).trans
    (rightProj_mul_inner_mul hy.isInnerInverse)

/-- For a Moore–Penrose invertible element $a$ in a Rickart $*$-ring,
$a a^\dagger = \mathrm{LP}(a)$. -/
theorem IsMoorePenroseInvertible.mul_moorePenroseInverse_eq_leftProj {a : A}
    (ha : _root_.StarRing.IsMoorePenroseInvertible a) :
    a * _root_.StarRing.moorePenroseInverse a = (leftProj a : A) :=
  IsOneThreeInverse.mul_eq_leftProj
    ha.isMoorePenroseInverse_moorePenroseInverse.isOneThreeInverse

/-- For a Moore–Penrose invertible element $a$ in a Rickart $*$-ring,
$a^\dagger a = \mathrm{RP}(a)$. -/
theorem IsMoorePenroseInvertible.moorePenroseInverse_mul_eq_rightProj {a : A}
    (ha : _root_.StarRing.IsMoorePenroseInvertible a) :
    _root_.StarRing.moorePenroseInverse a * a = (rightProj a : A) :=
  IsOneFourInverse.mul_eq_rightProj
    ha.isMoorePenroseInverse_moorePenroseInverse.isOneFourInverse

/-- For a core-invertible element $a$ in a Rickart $*$-ring, $a a^{\#⃝} = \mathrm{LP}(a)$. -/
theorem IsCoreInvertible.mul_coreInverse_eq_leftProj {a : A}
    (ha : _root_.StarRing.IsCoreInvertible a) :
    a * _root_.StarRing.coreInverse a = (leftProj a : A) :=
  IsOneThreeInverse.mul_eq_leftProj ha.isCoreInverseOf_coreInverse.isOneThreeInverse

/-- For a dual-core-invertible element $a$ in a Rickart $*$-ring, $a_{\#⃝} a = \mathrm{RP}(a)$. -/
theorem IsDualCoreInvertible.dualCoreInverse_mul_eq_rightProj {a : A}
    (ha : _root_.StarRing.IsDualCoreInvertible a) :
    _root_.StarRing.dualCoreInverse a * a = (rightProj a : A) :=
  IsOneFourInverse.mul_eq_rightProj ha.isDualCoreInverseOf_dualCoreInverse.isOneFourInverse

end RickartRegularPenrose

end StarRing

section RegularElemMoorePenroseFormulas

variable {A : Type*} [Ring A] [_root_.StarRing A] [StarRing.IsRickartStarRing A]

/-- For a von Neumann regular element $a$ in a Rickart $*$-ring, $a a^\dagger = \mathrm{LP}(a)$. -/
theorem IsVonNeumannRegularElem.mul_moorePenroseInverse_eq_leftProj {a : A}
    (ha : IsVonNeumannRegularElem a) :
    a * _root_.StarRing.moorePenroseInverse a = (StarRing.leftProj a : A) :=
  StarRing.IsMoorePenroseInvertible.mul_moorePenroseInverse_eq_leftProj
    (StarRing.isVonNeumannRegularElem_iff_isMoorePenroseInvertible.mp ha)

/-- For a von Neumann regular element $a$ in a Rickart $*$-ring, $a^\dagger a = \mathrm{RP}(a)$. -/
theorem IsVonNeumannRegularElem.moorePenroseInverse_mul_eq_rightProj {a : A}
    (ha : IsVonNeumannRegularElem a) :
    _root_.StarRing.moorePenroseInverse a * a = (StarRing.rightProj a : A) :=
  StarRing.IsMoorePenroseInvertible.moorePenroseInverse_mul_eq_rightProj
    (StarRing.isVonNeumannRegularElem_iff_isMoorePenroseInvertible.mp ha)

end RegularElemMoorePenroseFormulas

namespace StarRing

section RegularRickartRing

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsRickartStarRing A]
  [_root_.Ring.IsVonNeumannRegular A]

/-- Every element of a von Neumann regular Rickart $*$-ring is Moore–Penrose invertible. -/
theorem isMoorePenroseInvertible (a : A) : _root_.StarRing.IsMoorePenroseInvertible a :=
  isVonNeumannRegularElem_iff_isMoorePenroseInvertible.mp
    (_root_.Ring.IsVonNeumannRegular.exists_mul_self a)

/-- In a von Neumann regular Rickart $*$-ring, $a a^\dagger = \mathrm{LP}(a)$ for all $a \in A$. -/
@[simp, grind =] theorem mul_moorePenroseInverse (a : A) :
    a * _root_.StarRing.moorePenroseInverse a = (leftProj a : A) :=
  IsMoorePenroseInvertible.mul_moorePenroseInverse_eq_leftProj (isMoorePenroseInvertible a)

/-- In a von Neumann regular Rickart $*$-ring, $a^\dagger a = \mathrm{RP}(a)$ for all $a \in A$. -/
@[simp, grind =] theorem moorePenroseInverse_mul (a : A) :
    _root_.StarRing.moorePenroseInverse a * a = (rightProj a : A) :=
  IsMoorePenroseInvertible.moorePenroseInverse_mul_eq_rightProj (isMoorePenroseInvertible a)

/-- The bundled $*$-projection $a a^\dagger \in E(A)$ in a von Neumann regular Rickart $*$-ring. -/
@[expose] noncomputable def moorePenroseLeftProj (a : A) : StarProjection A :=
  ⟨a * _root_.StarRing.moorePenroseInverse a,
    (isMoorePenroseInvertible a).isMoorePenroseInverse_moorePenroseInverse
      |>.isOneThreeInverse.isStarProjection_mul⟩

@[simp, grind =] theorem coe_moorePenroseLeftProj (a : A) :
    ((moorePenroseLeftProj a : StarProjection A) : A) =
      a * _root_.StarRing.moorePenroseInverse a := rfl

/-- In a von Neumann regular Rickart $*$-ring, the bundled $*$-projection $a a^\dagger$ equals
`PaperLib.StarRing.leftProj a`. -/
theorem moorePenroseLeftProj_eq_leftProj (a : A) :
    moorePenroseLeftProj a = leftProj a :=
  StarProjection.ext (mul_moorePenroseInverse a)

/-- The bundled $*$-projection $a^\dagger a \in E(A)$ in a von Neumann regular Rickart $*$-ring. -/
@[expose] noncomputable def moorePenroseRightProj (a : A) : StarProjection A :=
  ⟨_root_.StarRing.moorePenroseInverse a * a,
    (isMoorePenroseInvertible a).isMoorePenroseInverse_moorePenroseInverse
      |>.isOneFourInverse.isStarProjection_mul⟩

@[simp, grind =] theorem coe_moorePenroseRightProj (a : A) :
    ((moorePenroseRightProj a : StarProjection A) : A) =
      _root_.StarRing.moorePenroseInverse a * a := rfl

/-- In a von Neumann regular Rickart $*$-ring, the bundled $*$-projection $a^\dagger a$ equals
`PaperLib.StarRing.rightProj a`. -/
theorem moorePenroseRightProj_eq_rightProj (a : A) :
    moorePenroseRightProj a = rightProj a :=
  StarProjection.ext (moorePenroseInverse_mul a)

end RegularRickartRing

end StarRing

namespace StarRing.StarProjection

section RegularLatticeFormulas

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsRickartStarRing A]
  [_root_.Ring.IsVonNeumannRegular A]

/-- In a von Neumann regular Rickart $*$-ring,
$p \vee q = q + (p(1 - q))^\dagger p(1 - q)$. -/
theorem coe_sup_of_isVonNeumannRegular (p q : StarProjection A) :
    ((p ⊔ q : StarProjection A) : A) =
      (q : A) + _root_.StarRing.moorePenroseInverse ((p : A) * (1 - (q : A))) *
        ((p : A) * (1 - (q : A))) := by rw [coe_sup, ← StarRing.moorePenroseInverse_mul]

/-- In a von Neumann regular Rickart $*$-ring,
$p \wedge q = p - p(1 - q)(p(1 - q))^\dagger$. -/
theorem coe_inf_of_isVonNeumannRegular (p q : StarProjection A) :
    ((p ⊓ q : StarProjection A) : A) =
      (p : A) - ((p : A) * (1 - (q : A))) *
        _root_.StarRing.moorePenroseInverse ((p : A) * (1 - (q : A))) := by
  rw [coe_inf, ← StarRing.mul_moorePenroseInverse]

end RegularLatticeFormulas

end StarRing.StarProjection

namespace StarRing

section ConverseProperRegular

variable {A : Type*} [Ring A] [_root_.StarRing A]

/-- A unital $*$-ring in which every element is Moore–Penrose invertible is a Rickart $*$-ring. -/
theorem isRickartStarRing_of_forall_isMoorePenroseInvertible
    (h : ∀ a : A, _root_.StarRing.IsMoorePenroseInvertible a) : IsRickartStarRing A := by
  rw [isRickartStarRing_iff]; intro a
  have h13 := (h a).isMoorePenroseInverse_moorePenroseInverse.isOneThreeInverse
  refine ⟨a * _root_.StarRing.moorePenroseInverse a, h13.isStarProjection_mul, ?_⟩
  rw [← _root_.Ring.leftAnnihilator_mul_of_isInnerInverse h13.isInnerInverse,
    h13.isStarProjection_mul.isIdempotentElem.leftAnnihilator_eq_span_one_sub]

private lemma isOneThreeInvertible_of_isVonNeumannRegular_of_isProperStar
    [_root_.Ring.IsVonNeumannRegular A] [IsProperStar A] (b : A) :
    _root_.StarRing.IsOneThreeInvertible b := by
  let g : A := star b * b
  obtain ⟨y, hy⟩ := _root_.Ring.IsVonNeumannRegular.exists_mul_self g
  have hyst : g * star y * g = g := by
    have hg : star g = g := by simp [g]
    simpa only [star_mul, hg, mul_assoc] using congrArg star hy
  let d : A := b - b * star y * g
  have hd : star d * d = 0 := by
    have hsd : star d = star b - g * y * star b := by
      simp only [d, g, star_sub, star_mul, star_star, mul_assoc]
    calc star d * d = (star b - g * y * star b) * (b - b * star y * g) := by rw [hsd]
      _ = (star b * b) - (star b * b) * star y * g - g * y * (star b * b) +
            (g * y * (star b * b)) * star y * g := by noncomm_ring
      _ = g - (g * star y * g) - (g * y * g) + (g * y * g) * star y * g := rfl
      _ = 0 := by rw [hy, hyst]; abel
  have hb : b = (b * star y) * star b * b := by
    simpa only [d, g, sub_eq_zero, mul_assoc] using star_mul_self_eq_zero.mp hd
  exact (_root_.StarRing.isOneThreeInverse_star_of_eq_mul_star_self hb).isOneThreeInvertible

/-- Every element of a von Neumann regular unital $*$-ring with proper involution is Moore–Penrose
invertible. -/
theorem isMoorePenroseInvertible_of_isVonNeumannRegular_of_isProperStar
    [_root_.Ring.IsVonNeumannRegular A] [IsProperStar A] (a : A) :
    _root_.StarRing.IsMoorePenroseInvertible a :=
  _root_.StarRing.isMoorePenroseInvertible_iff_oneThree_and_oneFour.mpr
    ⟨isOneThreeInvertible_of_isVonNeumannRegular_of_isProperStar a,
      _root_.StarRing.isOneFourInvertible_iff_isOneThreeInvertible_star.mpr
        (isOneThreeInvertible_of_isVonNeumannRegular_of_isProperStar (star a))⟩

/-- Every von Neumann regular unital $*$-ring with proper involution is a Rickart $*$-ring. -/
theorem isRickartStarRing_of_isVonNeumannRegular_of_isProperStar
    [_root_.Ring.IsVonNeumannRegular A] [IsProperStar A] : IsRickartStarRing A :=
  isRickartStarRing_of_forall_isMoorePenroseInvertible
    isMoorePenroseInvertible_of_isVonNeumannRegular_of_isProperStar

end ConverseProperRegular

end StarRing

/-! ### Part 3: Baer $*$-Rings, Berberian's Completeness Theorem, and Concrete Archetypes -/

namespace StarRing

/-- A unital $*$-ring $A$ is a *Baer $*$-ring* if for every subset $S \subseteq A$, the right
annihilator $\mathrm{rann}_A(S)$ is generated as a right ideal by a $*$-projection $p \in A$. -/
class IsBaerStarRing (A : Type*) [Ring A] [_root_.StarRing A] : Prop where
  /-- Every subset right annihilator $\mathrm{rann}_A(S)$ has the form $p A$ for a
  $*$-projection $p \in A$. -/
  exists_isStarProjection_rightAnnihilator :
    ∀ S : Set A, ∃ p : A, IsStarProjection p ∧
      _root_.Ring.rightAnnihilator S = Submodule.span Aᵐᵒᵖ ({p} : Set A)

/-- Unfolding equivalence for `PaperLib.StarRing.IsBaerStarRing`. -/
@[grind =] theorem isBaerStarRing_iff {A : Type*} [Ring A] [_root_.StarRing A] :
    IsBaerStarRing A ↔
      ∀ S : Set A, ∃ p : A, IsStarProjection p ∧
        _root_.Ring.rightAnnihilator S = Submodule.span Aᵐᵒᵖ ({p} : Set A) :=
  ⟨fun h ↦ h.exists_isStarProjection_rightAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `PaperLib.StarRing.IsBaerStarRing`. -/
theorem isBaerStarRing_def (A : Type*) [Ring A] [_root_.StarRing A] :
    IsBaerStarRing A =
      (∀ S : Set A, ∃ p : A, IsStarProjection p ∧
        _root_.Ring.rightAnnihilator S = Submodule.span Aᵐᵒᵖ ({p} : Set A)) :=
  propext isBaerStarRing_iff

private lemma rightAnnihilator_eq_span_iff_leftAnnihilator_star {A : Type*} [Ring A]
    [_root_.StarRing A] {S : Set A} {p : A} (hp : IsStarProjection p) :
    _root_.Ring.rightAnnihilator S = Submodule.span Aᵐᵒᵖ ({p} : Set A) ↔
      _root_.Ring.leftAnnihilator (star '' S) = Submodule.span A ({p} : Set A) := by
  have hmemL : ∀ y : A,
      y ∈ _root_.Ring.leftAnnihilator (star '' S) ↔
        star y ∈ _root_.Ring.rightAnnihilator S := fun y ↦ by
    simp only [_root_.Ring.mem_leftAnnihilator, _root_.Ring.mem_rightAnnihilator,
      Set.forall_mem_image]
    exact forall₂_congr fun s _ ↦ by rw [← star_eq_zero, star_mul, star_star]
  have hmemS : ∀ y : A,
      y ∈ Submodule.span A ({p} : Set A) ↔ star y ∈ Submodule.span Aᵐᵒᵖ ({p} : Set A) := fun y ↦ by
    rw [mem_span_singleton_left_iff, mem_span_singleton_right_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨star r, by
        simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hr⟩,
      fun ⟨q, hq⟩ ↦ ⟨star q, by
        simpa only [star_mul, star_star, hp.isSelfAdjoint.star_eq] using congrArg star hq⟩⟩
  simp only [SetLike.ext_iff, hmemL, hmemS]
  exact ⟨fun h y ↦ h (star y), fun h x ↦ by simpa only [star_star] using h (star x)⟩

/-- Left–right symmetry of the Baer $*$-ring axiom: $A$ is a Baer $*$-ring if and only if every
subset left annihilator $\mathrm{lann}_A(S)$ has the form $A p$ for a $*$-projection $p \in A$. -/
theorem isBaerStarRing_iff_leftAnnihilator {A : Type*} [Ring A] [_root_.StarRing A] :
    IsBaerStarRing A ↔
      ∀ S : Set A, ∃ p : A, IsStarProjection p ∧
        _root_.Ring.leftAnnihilator S = Submodule.span A ({p} : Set A) := by
  rw [isBaerStarRing_iff]
  have himg : ∀ S : Set A, star '' (star '' S) = S := fun S ↦ by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and, star_star, exists_eq_right]
  refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
  · obtain ⟨p, hp, hspan⟩ := h (star '' S)
    have h1 := (rightAnnihilator_eq_span_iff_leftAnnihilator_star hp).mp hspan
    exact ⟨p, hp, by rwa [himg] at h1⟩
  · obtain ⟨p, hp, hspan⟩ := h (star '' S)
    exact ⟨p, hp, (rightAnnihilator_eq_span_iff_leftAnnihilator_star hp).mpr hspan⟩

/-- Every Baer $*$-ring is a Rickart $*$-ring. -/
instance IsBaerStarRing.toIsRickartStarRing {A : Type*} [Ring A] [_root_.StarRing A]
    [IsBaerStarRing A] : IsRickartStarRing A := by
  rw [isRickartStarRing_iff_rightAnnihilator]
  intro a
  obtain ⟨e, he, hspan⟩ := IsBaerStarRing.exists_isStarProjection_rightAnnihilator ({a} : Set A)
  refine ⟨1 - e, he.one_sub, ?_⟩
  rw [sub_sub_cancel, ← hspan]; ext x; simp

section BaerUniqueness

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsBaerStarRing A]

/-- In a Baer $*$-ring, every subset $S \subseteq A$ has a unique bundled $*$-projection $p$
generating $\mathrm{rann}_A(S) = p A$. -/
theorem existsUnique_rightAnnihilator_starProjection (S : Set A) :
    ∃! p : StarProjection A,
      _root_.Ring.rightAnnihilator S = Submodule.span Aᵐᵒᵖ ({(p : A)} : Set A) := by
  obtain ⟨p₀, hp₀, hspan₀⟩ := IsBaerStarRing.exists_isStarProjection_rightAnnihilator S
  refine ⟨⟨p₀, hp₀⟩, hspan₀, fun q hq ↦ StarProjection.ext ?_⟩
  exact _root_.StarRing.eq_of_isStarProjection_of_span_right_eq q.isStarProjection hp₀
    (hq.symm.trans hspan₀)

/-- In a Baer $*$-ring, every subset $S \subseteq A$ has a unique bundled $*$-projection $p$
generating $\mathrm{lann}_A(S) = A p$. -/
theorem existsUnique_leftAnnihilator_starProjection (S : Set A) :
    ∃! p : StarProjection A,
      _root_.Ring.leftAnnihilator S = Submodule.span A ({(p : A)} : Set A) := by
  obtain ⟨p₀, hp₀, hspan₀⟩ :=
    isBaerStarRing_iff_leftAnnihilator.mp (inferInstance : IsBaerStarRing A) S
  refine ⟨⟨p₀, hp₀⟩, hspan₀, fun q hq ↦ StarProjection.ext ?_⟩
  exact _root_.StarRing.eq_of_isStarProjection_of_span_left_eq q.isStarProjection hp₀
    (hq.symm.trans hspan₀)

end BaerUniqueness

end StarRing

private lemma StarRingEquiv.isBaerStarRing {A B : Type*} [Ring A] [_root_.StarRing A] [Ring B]
    [_root_.StarRing B] [StarRing.IsBaerStarRing A] (e : A ≃⋆+* B) : StarRing.IsBaerStarRing B where
  exists_isStarProjection_rightAnnihilator S := by
    obtain ⟨p, hp, hspan⟩ :=
      StarRing.IsBaerStarRing.exists_isStarProjection_rightAnnihilator (e.symm '' S)
    refine ⟨e p, hp.map e, ?_⟩
    ext y
    rw [_root_.Ring.mem_rightAnnihilator, mem_span_singleton_right_iff]
    have hy : (∀ b ∈ S, b * y = 0) ↔ e.symm y ∈ _root_.Ring.rightAnnihilator (e.symm '' S) := by
      rw [_root_.Ring.mem_rightAnnihilator, Set.forall_mem_image]
      refine forall₂_congr fun b _ ↦ ?_
      rw [← map_mul, map_eq_zero_iff e.symm e.symm.injective]
    rw [hy, hspan, mem_span_singleton_right_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, by rw [← map_mul, hr, e.apply_symm_apply]⟩,
      fun ⟨s, hs⟩ ↦ ⟨e.symm s, by rw [← hs, map_mul, e.symm_apply_apply]⟩⟩

/-- Invariance of `PaperLib.StarRing.IsBaerStarRing` under $*$-ring equivalence. -/
theorem StarRingEquiv.isBaerStarRing_iff {A B : Type*} [Ring A] [_root_.StarRing A] [Ring B]
    [_root_.StarRing B] (e : A ≃⋆+* B) :
    StarRing.IsBaerStarRing A ↔ StarRing.IsBaerStarRing B :=
  ⟨fun _ ↦ StarRingEquiv.isBaerStarRing e, fun _ ↦ StarRingEquiv.isBaerStarRing e.symm⟩

namespace StarRing.StarProjection

section CompleteLattice

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsBaerStarRing A]

/-- Arbitrary supremum $\bigvee P$ in `PaperLib.StarRing.StarProjection A` for a Baer $*$-ring $A$,
defined as the orthocomplement of the unique $*$-projection generating $\mathrm{rann}_A(P)$. -/
@[expose] noncomputable def sSupProj (P : Set (StarProjection A)) : StarProjection A :=
  ((StarRing.existsUnique_rightAnnihilator_starProjection
    (((↑) : StarProjection A → A) '' P)).choose)ᶜ

/-- Definitional unfolding of `PaperLib.StarRing.StarProjection.sSupProj`. -/
theorem sSupProj_def (P : Set (StarProjection A)) :
    sSupProj P =
      ((StarRing.existsUnique_rightAnnihilator_starProjection
        (((↑) : StarProjection A → A) '' P)).choose)ᶜ := rfl

private lemma rightAnnihilator_image_eq_span_one_sub_sSupProj (P : Set (StarProjection A)) :
    _root_.Ring.rightAnnihilator (((↑) : StarProjection A → A) '' P) =
      Submodule.span Aᵐᵒᵖ ({1 - (sSupProj P : A)} : Set A) := by
  rw [sSupProj_def, coe_compl, sub_sub_cancel]
  exact (StarRing.existsUnique_rightAnnihilator_starProjection
    (((↑) : StarProjection A → A) '' P)).choose_spec.1

/-- Least-upper-bound property of `PaperLib.StarRing.StarProjection.sSupProj` in a Baer
$*$-ring. -/
theorem isLUB_sSupProj (P : Set (StarProjection A)) : IsLUB P (sSupProj P) := by
  have hspan := rightAnnihilator_image_eq_span_one_sub_sSupProj P
  refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
  · have hmem : 1 - (sSupProj P : A) ∈
        _root_.Ring.rightAnnihilator (((↑) : StarProjection A → A) '' P) := by
      rw [hspan]; exact mem_span_singleton_right_iff.mpr ⟨1, mul_one _⟩
    have hp0 := _root_.Ring.mem_rightAnnihilator.mp hmem (p : A) ⟨p, hp, rfl⟩
    rw [mul_sub, mul_one, sub_eq_zero] at hp0
    exact le_iff_mul_eq_left.mpr hp0.symm
  · have hu_mem : 1 - (u : A) ∈
        _root_.Ring.rightAnnihilator (((↑) : StarProjection A → A) '' P) := by
      refine _root_.Ring.mem_rightAnnihilator.mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_sub, mul_one, le_iff_mul_eq_left.mp (hu hp), sub_self]
    rw [hspan, mem_span_singleton_right_iff] at hu_mem
    obtain ⟨r, hr⟩ := hu_mem
    have hs0 : (sSupProj P : A) * (1 - (u : A)) = 0 := by
      calc (sSupProj P : A) * (1 - (u : A))
          = (sSupProj P : A) * ((1 - (sSupProj P : A)) * r) := by rw [← hr]
        _ = ((sSupProj P : A) * (1 - (sSupProj P : A))) * r := (mul_assoc _ _ _).symm
        _ = 0 := by rw [(sSupProj P).isStarProjection.mul_one_sub_self, zero_mul]
    rw [mul_sub, mul_one, sub_eq_zero] at hs0
    exact le_iff_mul_eq_left.mpr hs0.symm

/-- Arbitrary infimum $\bigwedge P := (\bigvee \{p^{\mathrm{c}} \mid p \in P\})^{\mathrm{c}}$ in
`PaperLib.StarRing.StarProjection A` for a Baer $*$-ring $A$. -/
@[expose] noncomputable def sInfProj (P : Set (StarProjection A)) : StarProjection A :=
  (sSupProj (Compl.compl '' P))ᶜ

/-- Definitional unfolding of `PaperLib.StarRing.StarProjection.sInfProj`. -/
theorem sInfProj_def (P : Set (StarProjection A)) :
    sInfProj P = (sSupProj (Compl.compl '' P))ᶜ := rfl

/-- Greatest-lower-bound property of `PaperLib.StarRing.StarProjection.sInfProj` in a Baer
$*$-ring. -/
theorem isGLB_sInfProj (P : Set (StarProjection A)) : IsGLB P (sInfProj P) := by
  refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
  · rw [sInfProj_def, ← compl_le_compl_iff, compl_compl]
    exact (isLUB_sSupProj (Compl.compl '' P)).1 ⟨p, hp, rfl⟩
  · rw [sInfProj_def, ← compl_le_compl_iff, compl_compl]
    refine (isLUB_sSupProj (Compl.compl '' P)).2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact compl_le_compl_iff.mpr (hu hp)

/-- In any Baer $*$-ring $A$, the projection lattice `PaperLib.StarRing.StarProjection A` is a
complete lattice extending its canonical `Lattice` and `BoundedOrder` structures. -/
noncomputable instance instCompleteLattice : CompleteLattice (StarProjection A) where
  __ := (inferInstance : Lattice (StarProjection A))
  __ := (inferInstance : BoundedOrder (StarProjection A))
  sSup := sSupProj
  isLUB_sSup := isLUB_sSupProj
  sInf := sInfProj
  isGLB_sInf := isGLB_sInfProj

@[simp] theorem compl_sInf (P : Set (StarProjection A)) :
    (sInf P)ᶜ = sSup (Compl.compl '' P) := by
  change (sSupProj (Compl.compl '' P))ᶜᶜ = sSupProj (Compl.compl '' P)
  exact compl_compl _

@[simp] theorem compl_sSup (P : Set (StarProjection A)) :
    (sSup P)ᶜ = sInf (Compl.compl '' P) := by
  apply compl_injective
  rw [compl_sInf, compl_compl]
  congr 1; ext p
  simp only [Set.mem_image, exists_exists_and_eq_and, compl_compl, exists_eq_right]

end CompleteLattice

end StarRing.StarProjection

namespace StarRing

section BerberianCompleteness

private lemma rightAnnihilator_eq_span_one_sub_of_isLUB {A : Type*} [Ring A] [_root_.StarRing A]
    [IsRickartStarRing A] {S : Set A} {u : StarProjection A}
    (hu : IsLUB (rightProj '' S) u) :
    _root_.Ring.rightAnnihilator S = Submodule.span Aᵐᵒᵖ ({1 - (u : A)} : Set A) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have hux : (u : A) * x = 0 := by
      refine StarProjection.coe_mul_eq_zero_of_isLUB hu ?_
      rintro _ ⟨s, hs, rfl⟩
      exact mul_eq_zero_iff_rightProj_mul_eq_zero.mp
        (_root_.Ring.mem_rightAnnihilator.mp hx s hs)
    exact mem_span_singleton_right_iff.mpr ⟨x, by rw [sub_mul, one_mul, hux, sub_zero]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine _root_.Ring.mem_rightAnnihilator.mpr fun s hs ↦ ?_
    rw [mul_eq_zero_iff_rightProj_mul_eq_zero, mul_sub, mul_one,
      StarProjection.le_iff_mul_eq_left.mp (hu.1 ⟨s, hs, rfl⟩), sub_self]

/-- **Berberian's completeness theorem**: a unital $*$-ring $A$ is a Baer $*$-ring if and only if
$A$ is a Rickart $*$-ring and every subset of `PaperLib.StarRing.StarProjection A` admits a least
upper bound. -/
theorem isBaerStarRing_iff_isRickartStarRing_and_forall_exists_isLUB {A : Type*} [Ring A]
    [_root_.StarRing A] :
    IsBaerStarRing A ↔
      IsRickartStarRing A ∧ ∀ P : Set (StarProjection A), ∃ s : StarProjection A, IsLUB P s := by
  refine ⟨fun h ↦ ?_, fun ⟨hR, hLUB⟩ ↦ ?_⟩
  · let _ := h
    exact ⟨inferInstance, fun P ↦ ⟨sSup P, isLUB_sSup P⟩⟩
  · let _ := hR
    refine ⟨fun S ↦ ?_⟩
    obtain ⟨u, hu⟩ := hLUB (rightProj '' S)
    exact ⟨1 - (u : A), u.isStarProjection.one_sub, rightAnnihilator_eq_span_one_sub_of_isLUB hu⟩

end BerberianCompleteness

section BaerAnnihilatorAndArtinian

/-- In a Baer $*$-ring $A$, the right annihilator of $S \subseteq A$ is generated by
$1 - \bigvee \{ \mathrm{RP}(a) \mid a \in S \}$. -/
theorem rightAnnihilator_eq_span_one_sub_sSup_rightProj {A : Type*} [Ring A] [_root_.StarRing A]
    [IsBaerStarRing A] (S : Set A) :
    _root_.Ring.rightAnnihilator S =
      Submodule.span Aᵐᵒᵖ ({1 - ((sSup (rightProj '' S) : StarProjection A) : A)} : Set A) :=
  rightAnnihilator_eq_span_one_sub_of_isLUB (isLUB_sSup (rightProj '' S))

/-- In a Baer $*$-ring $A$, the left annihilator of $S \subseteq A$ is generated by
$1 - \bigvee \{ \mathrm{LP}(a) \mid a \in S \}$. -/
theorem leftAnnihilator_eq_span_one_sub_sSup_leftProj {A : Type*} [Ring A] [_root_.StarRing A]
    [IsBaerStarRing A] (S : Set A) :
    _root_.Ring.leftAnnihilator S =
      Submodule.span A ({1 - ((sSup (leftProj '' S) : StarProjection A) : A)} : Set A) := by
  have himg : star '' (star '' S) = S := by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and, star_star, exists_eq_right]
  have hrp : rightProj '' (star '' S) = leftProj '' S := by
    ext p; simp only [Set.mem_image, exists_exists_and_eq_and, rightProj_star]
  have h1 := rightAnnihilator_eq_span_one_sub_sSup_rightProj (star '' S)
  rw [hrp] at h1
  have h2 := (rightAnnihilator_eq_span_iff_leftAnnihilator_star
    (sSup (leftProj '' S)).isStarProjection.one_sub).mp h1
  rwa [himg] at h2

/-- Indexed-join right annihilator formula in a Baer $*$-ring:
$\mathrm{rann}_A(S) = (1 - \bigvee_{a \in S} \mathrm{RP}(a)) A$. -/
theorem rightAnnihilator_eq_span_one_sub_iSup_rightProj {A : Type*} [Ring A] [_root_.StarRing A]
    [IsBaerStarRing A] (S : Set A) :
    _root_.Ring.rightAnnihilator S =
      Submodule.span Aᵐᵒᵖ
        ({1 - ((⨆ a ∈ S, rightProj a : StarProjection A) : A)} : Set A) := by
  rw [← sSup_image, rightAnnihilator_eq_span_one_sub_sSup_rightProj]

/-- Indexed-join left annihilator formula in a Baer $*$-ring:
$\mathrm{lann}_A(S) = A (1 - \bigvee_{a \in S} \mathrm{LP}(a))$. -/
theorem leftAnnihilator_eq_span_one_sub_iSup_leftProj {A : Type*} [Ring A] [_root_.StarRing A]
    [IsBaerStarRing A] (S : Set A) :
    _root_.Ring.leftAnnihilator S =
      Submodule.span A ({1 - ((⨆ a ∈ S, leftProj a : StarProjection A) : A)} : Set A) := by
  rw [← sSup_image, leftAnnihilator_eq_span_one_sub_sSup_leftProj]

/-- Every left Artinian unital $*$-ring $A$ with proper involution has vanishing Jacobson radical
$J(A) = \bot$. -/
theorem jacobson_eq_bot_of_isArtinianRing_of_isProperStar (A : Type*) [Ring A] [_root_.StarRing A]
    [IsArtinianRing A] [IsProperStar A] : _root_.Ring.jacobson A = ⊥ := by
  let _ : IsSemisimpleRing A := TauCeti.isSemisimpleRing_of_isProperStar A
  exact _root_.Ring.IsVonNeumannRegular.jacobson_eq_bot

/-- Every left Artinian unital $*$-ring $A$ with proper involution is von Neumann regular. -/
theorem isVonNeumannRegular_of_isArtinianRing_of_isProperStar (A : Type*) [Ring A]
    [_root_.StarRing A] [IsArtinianRing A] [IsProperStar A] :
    _root_.Ring.IsVonNeumannRegular A := by
  let _ : IsSemisimpleRing A := TauCeti.isSemisimpleRing_of_isProperStar A; infer_instance

/-- Every left Artinian unital $*$-ring $A$ with proper involution is a Baer $*$-ring. -/
theorem isBaerStarRing_of_isArtinianRing_of_isProperStar {A : Type*} [Ring A] [_root_.StarRing A]
    [IsArtinianRing A] [IsProperStar A] : IsBaerStarRing A := by
  let _ : IsSemisimpleRing A := TauCeti.isSemisimpleRing_of_isProperStar A
  let _ : IsRickartStarRing A := isRickartStarRing_of_isVonNeumannRegular_of_isProperStar
  refine isBaerStarRing_iff_leftAnnihilator.mpr fun S ↦ ?_
  obtain ⟨e, he, hspan⟩ :=
    IsSemisimpleRing.ideal_eq_span_idempotent (_root_.Ring.leftAnnihilator S)
  exact ⟨(rightProj e : A), (rightProj e).isStarProjection,
    hspan.trans (IsVonNeumannRegularElem.span_left_eq_span_rightProj he.isVonNeumannRegularElem)⟩

/-- Every $*$-ring without zero divisors is a Baer $*$-ring (with projection lattice
$\{\bot, \top\}$). -/
theorem IsBaerStarRing.of_noZeroDivisors {A : Type*} [Ring A] [_root_.StarRing A]
    [NoZeroDivisors A] : IsBaerStarRing A := by
  let _ : IsRickartStarRing A := .of_noZeroDivisors
  refine isBaerStarRing_iff_isRickartStarRing_and_forall_exists_isLUB.mpr
    ⟨inferInstance, fun P ↦ ?_⟩
  classical
  have hbot_or_top : ∀ p : StarProjection A, p = ⊥ ∨ p = ⊤ := fun p ↦ by
    rcases mul_eq_zero.mp p.isStarProjection.mul_one_sub_self with hp0 | hp1
    · exact Or.inl (StarProjection.ext hp0)
    · exact Or.inr (StarProjection.ext (sub_eq_zero.mp hp1).symm)
  by_cases htop : ⊤ ∈ P
  · exact ⟨⊤, fun _ _ ↦ le_top, fun _ hu ↦ hu htop⟩
  · refine ⟨⊥, fun p hp ↦ ?_, fun _ _ ↦ bot_le⟩
    rcases hbot_or_top p with rfl | rfl
    · exact le_rfl
    · exact absurd hp htop

private lemma zmod_three_add_mul_self_eq_zero {u v : ZMod 3} (h : u * u + v * v = 0) :
    u = 0 ∧ v = 0 := by revert u v; decide

/-- Scoped proper $*$-involution on $M_2(\mathbb{Z}/3\mathbb{Z})$ under transpose. -/
scoped instance instIsProperStarMatrixFinTwoZModThree :
    IsProperStar (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) where
  eq_zero_of_star_mul_self_eq_zero {X} hX := by
    ext i j
    have hdiag : X 0 j * X 0 j + X 1 j * X 1 j = 0 := by
      simpa only [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.star_eq_conjTranspose,
        _root_.Matrix.conjTranspose_apply, star_trivial, _root_.Matrix.zero_apply] using
        congrFun (congrFun hX j) j
    have h01 := zmod_three_add_mul_self_eq_zero hdiag
    fin_cases i
    · exact h01.1
    · exact h01.2

/-- Scoped von Neumann regularity instance on $M_2(\mathbb{Z}/3\mathbb{Z})$. -/
scoped instance instIsVonNeumannRegularMatrixFinTwoZModThree :
    _root_.Ring.IsVonNeumannRegular (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  isVonNeumannRegular_of_isArtinianRing_of_isProperStar _

/-- Scoped Baer $*$-ring instance on $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution. -/
scoped instance instIsBaerStarRingMatrixFinTwoZModThree :
    IsBaerStarRing (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  isBaerStarRing_of_isArtinianRing_of_isProperStar

end BaerAnnihilatorAndArtinian

end StarRing

/-! ### Concrete Matrix and Domain Archetypes -/

section Archetypes

open scoped _root_.PaperLib.StarRing in
/-- The $2 \times 2$ matrix ring $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution has a
proper $*$-involution. -/
theorem Matrix.isProperStar_fin_two_zmod_three :
    IsProperStar (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) := inferInstance

/-- $M_2(\mathbb{Z}/3\mathbb{Z})$ is von Neumann regular. -/
theorem Matrix.isVonNeumannRegular_fin_two_zmod_three :
    _root_.Ring.IsVonNeumannRegular (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  open scoped _root_.PaperLib.StarRing in exact inferInstance

open scoped _root_.PaperLib.StarRing in
/-- $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution is a Baer $*$-ring. -/
theorem Matrix.isBaerStarRing_fin_two_zmod_three :
    StarRing.IsBaerStarRing (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) := inferInstance

/-- For any field $K$ and finite index type $n$, the matrix ring $M_n(K)$ is von Neumann regular. -/
theorem Matrix.isVonNeumannRegular_of_field {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] : _root_.Ring.IsVonNeumannRegular (_root_.Matrix n n K) := inferInstance

/-- For any very proper $*$-field $K$ (such as $\mathbb{R}$ or $\mathbb{C}$) and finite index type
$n$, the matrix ring $M_n(K)$ with conjugate-transpose involution is a Baer $*$-ring. -/
instance Matrix.instIsBaerStarRingOfIsVeryProperStar {K n : Type*} [Field K] [_root_.StarRing K]
    [IsVeryProperStar K] [Fintype n] [DecidableEq n] :
    StarRing.IsBaerStarRing (_root_.Matrix n n K) := by
  let _ : IsProperStar (_root_.Matrix n n K) :=
    IsVeryProperStar.toIsProperStar (_root_.Matrix n n K)
  exact StarRing.isBaerStarRing_of_isArtinianRing_of_isProperStar

/-- Non-commutativity of $(n + 2) \times (n + 2)$ matrix rings over any nontrivial semiring,
witnessed by elementary matrices $E_{0,1}$ and $E_{1,0}$. -/
theorem Matrix.exists_mul_ne_mul_fin_succ_succ {R : Type*} [Semiring R] [Nontrivial R] (n : ℕ) :
    ∃ X Y : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R, X * Y ≠ Y * X := by
  let i₀ : Fin (n + 2) := ⟨0, by omega⟩
  let i₁ : Fin (n + 2) := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := fun heq ↦ by simpa [i₀, i₁] using congrArg Fin.val heq
  refine ⟨_root_.Matrix.single i₀ i₁ 1, _root_.Matrix.single i₁ i₀ 1, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h i₀) i₀
  rw [_root_.Matrix.single_mul_single_same, mul_one, _root_.Matrix.single_mul_single_same, mul_one,
    _root_.Matrix.single_apply_same, _root_.Matrix.single_apply_of_row_ne hne] at h00
  exact one_ne_zero h00

/-- The ring of integers $\mathbb{Z}$ with the trivial involution is a Baer $*$-ring. -/
instance Int.instIsBaerStarRing : StarRing.IsBaerStarRing ℤ := .of_noZeroDivisors

/-- Separation witness: $\mathbb{Z}$ is a commutative Baer $*$-ring that is not von Neumann
regular. -/
theorem Int.isBaerStarRing_and_not_isVonNeumannRegular :
    StarRing.IsBaerStarRing ℤ ∧ ¬ _root_.Ring.IsVonNeumannRegular ℤ :=
  ⟨Int.instIsBaerStarRing, _root_.Int.not_isVonNeumannRegular⟩

end Archetypes

end PaperLib
