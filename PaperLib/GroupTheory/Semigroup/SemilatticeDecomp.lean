/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Schein
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Regular
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

/-!
# Semilattice Congruences, Left Regular Bands, Putcha Semigroups, and Separativity

This module develops semilattice congruences, the least semilattice congruence $\eta_S$,
semilattice indecomposability, left regular bands, archimedean and Putcha semigroups,
$\mathcal{L}$-commutative and right weakly commutative semigroups, the equivalence relations
$\tau_S$ and $\sigma_S$, and separativity properties of semigroups under standard Lean axioms,
extending `Semigroup.IsSemilattice` from
`PaperLib.GroupTheory.FinitelyPresentedSemigroup.Schein`.

## Main definitions

- `PaperLib.Con.IsSemilatticeCon`: predicate that `c.Quotient` is a semilattice semigroup.
- `PaperLib.Con.IsSemilatticeCon.classSubsemigroup`: congruence class `{x : S | c x a}` as a
  subsemigroup of `S`.
- `PaperLib.Semigroup.IsSemilattice.semilatticeInf`,
  `PaperLib.Con.IsSemilatticeCon.semilatticeInf`,
  `PaperLib.Con.IsSemilatticeCon.semilatticeDecomp`: induced meet-semilattice order and full
  semilattice decomposition on `S / c`.
- `PaperLib.Semigroup.leastSemilatticeCon`: the least semilattice congruence $\eta_S$.
- `PaperLib.Semigroup.IsSemilatticeIndecomposable`: semigroups whose only semilattice congruence
  is `⊤`.
- `PaperLib.Semigroup.IsArchimedean`, `PaperLib.Semigroup.IsPutcha`,
  `PaperLib.Semigroup.IsLCommutative`, `PaperLib.Semigroup.IsRightWeaklyCommutative`:
  archimedean, Putcha, $\mathcal{L}$-commutative, and right weakly commutative semigroups.
- `PaperLib.Semigroup.tauRel`, `PaperLib.Semigroup.sigmaRel`: canonical power-absorption
  equivalence relations $\tau_S$ and $\sigma_S$.
- `PaperLib.Semigroup.IsLeftSeparative`, `PaperLib.Semigroup.IsRightSeparative`,
  `PaperLib.Semigroup.IsWeaklySeparative`: left, right, and weak separativity predicates.

## Main results

- `PaperLib.Con.isSemilatticeCon_sInf`, `PaperLib.Con.isSemilatticeCon_top`,
  `PaperLib.Semigroup.isSemilatticeCon_leastSemilatticeCon`,
  `PaperLib.Semigroup.leastSemilatticeCon_eq_iff`: closure of semilattice congruences under
  arbitrary meets and universal property of $\eta_S$.
- `PaperLib.Semigroup.leastSemilatticeCon_iff_of_isLeftRegularBand`,
  `PaperLib.Semigroup.isLeftRegularBand_iff_exists_semilatticeCon_leftZero`,
  `PaperLib.Semigroup.isLeftRegularBand_iff_exists_semilatticeDecomp_leftZero`:
  characterization of left regular bands as semilattices of left-zero semigroups.
- `PaperLib.Semigroup.IsLCommutative.isRightWeaklyCommutative`,
  `PaperLib.Semigroup.IsRightWeaklyCommutative.isPutcha`,
  `PaperLib.Semigroup.IsPutcha.leastSemilatticeCon_iff`,
  `PaperLib.Semigroup.IsPutcha.isSemilatticeIndecomposable_iff_isArchimedean`,
  `PaperLib.Semigroup.isPutcha_iff_exists_semilatticeCon_isArchimedean`,
  `PaperLib.Semigroup.isPutcha_iff_exists_semilatticeDecomp_isArchimedean`:
  Putcha's semilattice decomposition theorem into archimedean components.
- `PaperLib.Semigroup.equivalence_tauRel`, `PaperLib.Semigroup.equivalence_sigmaRel`,
  `PaperLib.Semigroup.IsLeftSeparative.isWeaklySeparative`,
  `PaperLib.Semigroup.IsRightSeparative.isWeaklySeparative`,
  `PaperLib.Semigroup.IsLeftZeroSemigroup.not_isLeftSeparative_of_nontrivial`,
  `PaperLib.Semigroup.IsRightZeroSemigroup.not_isRightSeparative_of_nontrivial`:
  equivalence of $\tau_S$ and $\sigma_S$ and implications among separativity conditions.

## References

- M. S. Putcha, *Semilattice decompositions of semigroups*, Semigroup Forum 6 (1973), 12–34,
  doi:10.1007/bf02389104.
- T. Tamura and N. Kimura, *On decompositions of a commutative semigroup*, Kodai Math. Sem. Rep.
  6 (1954), 109–112, doi:10.2996/kmj/1138843534.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*, Mathematical
  Surveys 7, American Mathematical Society, 1961, doi:10.1090/surv/007.1.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001, ISBN 0-19-851194-9.

## Tags

semigroup, semilattice congruence, left regular band, Putcha semigroup, archimedean, separativity
-/

open Semigroup

public section

namespace PaperLib

universe u

namespace Semigroup

/-! ### 1. Semilattices (as Semigroups) and Left Regular Bands -/

section SemilatticesAndLeftRegularBands

/-- Every element of a semilattice semigroup is idempotent. -/
theorem IsSemilattice.mul_self {S : Type*} [Semigroup S] (hS : IsSemilattice S) (a : S) :
    a * a = a :=
  hS.isBand a

/-- Order-theoretic `SemilatticeInf` structure on a semilattice semigroup ($a \le b \iff a b = a$,
$a \sqcap b = a b$). -/
@[expose, instance_reducible]
def IsSemilattice.semilatticeInf {S : Type*} [Semigroup S] (hS : IsSemilattice S) :
    SemilatticeInf S where
  le a b := a * b = a
  le_refl a := IsSemilattice.mul_self hS a
  le_trans _ _ _ hab hbc := by rw [← hab, mul_assoc, hbc]
  le_antisymm a b hab hba := hab.symm.trans ((hS.mul_comm a b).trans hba)
  inf a b := a * b
  inf_le_left a b := by
    rw [mul_assoc, hS.mul_comm b a, ← mul_assoc, IsSemilattice.mul_self hS a]
  inf_le_right _ b := by rw [mul_assoc, IsSemilattice.mul_self hS b]
  le_inf _ _ _ hab hac := by rw [← mul_assoc, hab, hac]

/-- Order characterization for `PaperLib.Semigroup.IsSemilattice.semilatticeInf`. -/
theorem IsSemilattice.semilatticeInf_le_iff {S : Type*} [Semigroup S] (hS : IsSemilattice S)
    {a b : S} : @LE.le _ (IsSemilattice.semilatticeInf hS).toLE a b ↔ a * b = a :=
  Iff.rfl

/-- Meet formula for `PaperLib.Semigroup.IsSemilattice.semilatticeInf`. -/
theorem IsSemilattice.semilatticeInf_inf_eq {S : Type*} [Semigroup S] (hS : IsSemilattice S)
    (a b : S) : @Min.min _ (IsSemilattice.semilatticeInf hS).toMin a b = a * b :=
  rfl

/-- The order-theoretic semilattice `Semigroup.InfSemigroup Y` is a semilattice semigroup. -/
theorem InfSemigroup.isSemilattice (Y : Type*) [SemilatticeInf Y] :
    IsSemilattice (InfSemigroup Y) :=
  ⟨fun a ↦ a.isIdempotentElem.eq, mul_comm⟩

/-- Absorption identity $a b a = a b$ in a left regular band. -/
theorem IsLeftRegularBand.mul_mul_left {S : Type*} [Semigroup S] (hS : IsLeftRegularBand S)
    (a b : S) : a * b * a = a * b :=
  hS.2 a b

/-- Every left-zero semigroup is a left regular band. -/
theorem IsLeftZeroSemigroup.isLeftRegularBand {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) : IsLeftRegularBand S :=
  ⟨fun a ↦ hS a a, fun a b ↦ by rw [hS a b, hS a a]⟩

/-- Every semilattice semigroup is a left regular band. -/
theorem IsSemilattice.isLeftRegularBand {S : Type*} [Semigroup S] (hS : IsSemilattice S) :
    IsLeftRegularBand S :=
  ⟨hS.isBand, fun a b ↦ by
    rw [mul_assoc, hS.mul_comm b a, ← mul_assoc, IsSemilattice.mul_self hS a]⟩

/-- The direct product of two left regular bands is a left regular band. -/
theorem IsLeftRegularBand.prod {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : IsLeftRegularBand S) (hT : IsLeftRegularBand T) : IsLeftRegularBand (S × T) :=
  ⟨fun x ↦ Prod.ext (hS.1 x.1) (hT.1 x.2),
   fun a b ↦ Prod.ext (hS.2 a.1 b.1) (hT.2 a.2 b.2)⟩

end SemilatticesAndLeftRegularBands

end Semigroup

namespace MulEquiv

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsSemilattice`. -/
theorem isSemilattice_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsSemilattice S ↔ IsSemilattice T :=
  mulEquiv_isSemilattice_iff e

private lemma isLeftRegularBand_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    (hS : IsLeftRegularBand S) : IsLeftRegularBand T :=
  ⟨fun y ↦ by rw [← e.apply_symm_apply y, ← map_mul, hS.isBand (e.symm y)],
   fun a b ↦ by
     calc a * b * a = e (e.symm a) * e (e.symm b) * e (e.symm a) := by
            rw [e.apply_symm_apply, e.apply_symm_apply]
       _ = e (e.symm a * e.symm b * e.symm a) := by rw [← map_mul, ← map_mul]
       _ = e (e.symm a * e.symm b) :=
            congrArg e (PaperLib.Semigroup.IsLeftRegularBand.mul_mul_left hS _ _)
       _ = e (e.symm a) * e (e.symm b) := map_mul e _ _
       _ = a * b := by rw [e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftRegularBand`. -/
theorem isLeftRegularBand_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsLeftRegularBand S ↔ IsLeftRegularBand T :=
  ⟨isLeftRegularBand_of_mulEquiv e, isLeftRegularBand_of_mulEquiv e.symm⟩

end MulEquiv

/-! ### 2. Semilattice Congruences, $\eta_S$, and the `SemilatticeDecomp` Bridge -/

namespace Con

section SemilatticeCongruences

variable {S : Type*} [Semigroup S]

/-- A congruence $c$ on $S$ is a *semilattice congruence* if $S / c$ is a semilattice semigroup. -/
def IsSemilatticeCon (c : Con S) : Prop :=
  IsSemilattice c.Quotient

/-- Characterization of `PaperLib.Con.IsSemilatticeCon` via the quotient semilattice
predicate. -/
@[simp, grind =] theorem isSemilatticeCon_iff {c : Con S} :
    IsSemilatticeCon c ↔ IsSemilattice c.Quotient :=
  Iff.rfl

/-- Elementwise characterization: $c$ is a semilattice congruence iff $c(a^2, a)$ and
$c(a b, b a)$ hold for all $a, b \in S$. -/
theorem isSemilatticeCon_iff_forall {c : Con S} :
    IsSemilatticeCon c ↔ (∀ a : S, c (a * a) a) ∧ (∀ a b : S, c (a * b) (b * a)) :=
  ⟨fun hc ↦ ⟨fun a ↦ c.eq.mp (PaperLib.Semigroup.IsSemilattice.mul_self hc (a : c.Quotient)),
      fun a b ↦ c.eq.mp (hc.mul_comm (a : c.Quotient) (b : c.Quotient))⟩,
   fun ⟨hidem, hcomm⟩ ↦ ⟨fun q ↦ Con.induction_on q fun a ↦ c.eq.mpr (hidem a),
      fun p q ↦ Con.induction_on₂ p q fun a b ↦ c.eq.mpr (hcomm a b)⟩⟩

/-- The universal congruence `⊤` is a semilattice congruence. -/
theorem isSemilatticeCon_top : IsSemilatticeCon (⊤ : Con S) :=
  isSemilatticeCon_iff_forall.mpr ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Any infimum of a set of semilattice congruences is a semilattice congruence. -/
theorem isSemilatticeCon_sInf {𝒞 : Set (Con S)} (h : ∀ c ∈ 𝒞, IsSemilatticeCon c) :
    IsSemilatticeCon (sInf 𝒞) :=
  isSemilatticeCon_iff_forall.mpr
    ⟨fun a c hc ↦ (isSemilatticeCon_iff_forall.mp (h c hc)).1 a,
     fun a b c hc ↦ (isSemilatticeCon_iff_forall.mp (h c hc)).2 a b⟩

/-- Any indexed infimum of semilattice congruences is a semilattice congruence. -/
theorem isSemilatticeCon_iInf {ι : Sort*} {c : ι → Con S} (h : ∀ i, IsSemilatticeCon (c i)) :
    IsSemilatticeCon (⨅ i, c i) :=
  isSemilatticeCon_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ h i

/-- Every congruence coarser than a semilattice congruence is a semilattice congruence. -/
theorem IsSemilatticeCon.mono {c d : Con S} (hc : IsSemilatticeCon c) (hcd : c ≤ d) :
    IsSemilatticeCon d :=
  let ⟨hidem, hcomm⟩ := isSemilatticeCon_iff_forall.mp hc
  isSemilatticeCon_iff_forall.mpr ⟨fun a ↦ hcd (hidem a), fun a b ↦ hcd (hcomm a b)⟩

/-- Idempotency relation $c(a^2, a)$ for a semilattice congruence $c$. -/
theorem IsSemilatticeCon.mul_self {c : Con S} (hc : IsSemilatticeCon c) (a : S) :
    c (a * a) a :=
  (isSemilatticeCon_iff_forall.mp hc).1 a

/-- Commutativity relation $c(a b, b a)$ for a semilattice congruence $c$. -/
theorem IsSemilatticeCon.mul_comm {c : Con S} (hc : IsSemilatticeCon c) (a b : S) :
    c (a * b) (b * a) :=
  (isSemilatticeCon_iff_forall.mp hc).2 a b

/-- Positive powers stay in the same class of a semilattice congruence: $c(a^n, a)$. -/
theorem IsSemilatticeCon.ppow_rel {c : Con S} (hc : IsSemilatticeCon c) (a : S) (n : ℕ+) :
    c (ppow a n) a := by
  induction n using PNat.recOn with
  | one => exact c.refl a
  | succ _ ih => rw [ppow_succ]; exact c.trans (c.mul ih (c.refl a)) (hc.mul_self a)

/-- If $a \le_{\mathcal{J}} b$ and $c$ is a semilattice congruence, then $c(a b, a)$. -/
theorem IsSemilatticeCon.mul_rel_left_of_greenJLE {c : Con S} (hc : IsSemilatticeCon c)
    {a b : S} (hab : GreenJLE a b) : c (a * b) a := by
  have hq : IsSemilattice c.Quotient := isSemilatticeCon_iff.mp hc
  obtain ⟨u, v, huv⟩ := hab
  cases u with
  | one =>
    cases v with
    | one => rw [one_mul, mul_one, WithOne.coe_inj] at huv; subst huv; exact hc.mul_self b
    | coe t =>
      rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      subst huv
      exact c.eq.mp <| by
        change (b : c.Quotient) * (t : c.Quotient) * (b : c.Quotient) =
          (b : c.Quotient) * (t : c.Quotient)
        rw [mul_assoc, hq.mul_comm (t : c.Quotient) (b : c.Quotient), ← mul_assoc,
          PaperLib.Semigroup.IsSemilattice.mul_self hq (b : c.Quotient)]
  | coe s =>
    cases v with
    | one =>
      rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      subst huv
      exact c.eq.mp <| by
        change (s : c.Quotient) * (b : c.Quotient) * (b : c.Quotient) =
          (s : c.Quotient) * (b : c.Quotient)
        rw [mul_assoc, PaperLib.Semigroup.IsSemilattice.mul_self hq (b : c.Quotient)]
    | coe t =>
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      subst huv
      exact c.eq.mp <| by
        change (s : c.Quotient) * (b : c.Quotient) * (t : c.Quotient) * (b : c.Quotient) =
          (s : c.Quotient) * (b : c.Quotient) * (t : c.Quotient)
        rw [mul_assoc _ (t : c.Quotient),
          hq.mul_comm (t : c.Quotient) (b : c.Quotient),
          ← mul_assoc, mul_assoc (s : c.Quotient),
          PaperLib.Semigroup.IsSemilattice.mul_self hq (b : c.Quotient)]

/-- The congruence class $\{x \in S \mid c(x, a)\}$ as a subsemigroup of $S$. -/
@[expose]
def IsSemilatticeCon.classSubsemigroup {c : Con S} (hc : IsSemilatticeCon c) (a : S) :
    Subsemigroup S where
  carrier := {x : S | c x a}
  mul_mem' hx hy := c.trans (c.mul hx hy) (hc.mul_self a)

/-- Carrier set of `PaperLib.Con.IsSemilatticeCon.classSubsemigroup`. -/
@[simp, grind =] theorem IsSemilatticeCon.coe_classSubsemigroup {c : Con S}
    (hc : IsSemilatticeCon c) (a : S) :
    (hc.classSubsemigroup a : Set S) = {x : S | c x a} :=
  rfl

/-- Membership characterization for `PaperLib.Con.IsSemilatticeCon.classSubsemigroup`. -/
@[simp, grind =] theorem IsSemilatticeCon.mem_classSubsemigroup_iff {c : Con S}
    (hc : IsSemilatticeCon c) {a x : S} : x ∈ hc.classSubsemigroup a ↔ c x a :=
  Iff.rfl

/-- Meet-semilattice structure on `c.Quotient` induced by `hc : IsSemilatticeCon c`, with
$a \le b \iff a b = a$ and $a \sqcap b = a b$. -/
@[expose, instance_reducible]
def IsSemilatticeCon.semilatticeInf {c : Con S} (hc : IsSemilatticeCon c) :
    SemilatticeInf c.Quotient :=
  PaperLib.Semigroup.IsSemilattice.semilatticeInf (isSemilatticeCon_iff.mp hc)

/-- Order characterization for `PaperLib.Con.IsSemilatticeCon.semilatticeInf`. -/
theorem IsSemilatticeCon.semilatticeInf_le_iff {c : Con S} (hc : IsSemilatticeCon c)
    {p q : c.Quotient} : @LE.le _ hc.semilatticeInf.toLE p q ↔ p * q = p :=
  Iff.rfl

/-- Meet formula for `PaperLib.Con.IsSemilatticeCon.semilatticeInf`. -/
theorem IsSemilatticeCon.semilatticeInf_inf_eq {c : Con S} (hc : IsSemilatticeCon c)
    (p q : c.Quotient) : @Min.min _ hc.semilatticeInf.toMin p q = p * q :=
  rfl

/-- Canonical semilattice decomposition of $S$ over `(c.Quotient, hc.semilatticeInf)`. -/
@[expose]
def IsSemilatticeCon.semilatticeDecomp {c : Con S} (hc : IsSemilatticeCon c) :
    @SemilatticeDecomp S c.Quotient _ hc.semilatticeInf :=
  let _ : SemilatticeInf c.Quotient := hc.semilatticeInf
  { toInf := { toFun := fun s ↦ ⟨c.mkMulHom s⟩, map_mul' := fun _ _ ↦ rfl } }

/-- Underlying quotient element of the canonical semilattice decomposition map. -/
@[simp, grind =] theorem IsSemilatticeCon.semilatticeDecomp_toInf_val {c : Con S}
    (hc : IsSemilatticeCon c) (s : S) :
    (@SemilatticeDecomp.toInf S c.Quotient _ hc.semilatticeInf
      hc.semilatticeDecomp s).val = (s : c.Quotient) :=
  rfl

/-- The canonical semilattice decomposition associated with a semilattice congruence is full. -/
theorem IsSemilatticeCon.isFull_semilatticeDecomp {c : Con S} (hc : IsSemilatticeCon c) :
    @SemilatticeDecomp.IsFull S c.Quotient _ hc.semilatticeInf hc.semilatticeDecomp := by
  let _ : SemilatticeInf c.Quotient := hc.semilatticeInf
  rintro ⟨q⟩
  obtain ⟨s, hs⟩ := Quotient.mk''_surjective q
  exact ⟨s, InfSemigroup.ext hs⟩

/-- The kernel of `hc.semilatticeDecomp.toInf` recovers `c`. -/
theorem IsSemilatticeCon.ker_semilatticeDecomp_toInf {c : Con S} (hc : IsSemilatticeCon c) :
    let _ : SemilatticeInf c.Quotient := hc.semilatticeInf
    Con.ker hc.semilatticeDecomp.toInf = c := by
  let _ : SemilatticeInf c.Quotient := hc.semilatticeInf
  exact Con.ext fun _ _ ↦ InfSemigroup.ext_iff.trans c.eq

/-- The fiber of `hc.semilatticeDecomp` over `(a : c.Quotient)` equals `hc.classSubsemigroup a`. -/
theorem IsSemilatticeCon.fiber_semilatticeDecomp_coe {c : Con S} (hc : IsSemilatticeCon c)
    (a : S) :
    @SemilatticeDecomp.fiber S c.Quotient _ hc.semilatticeInf hc.semilatticeDecomp
      (a : c.Quotient) = hc.classSubsemigroup a :=
  Subsemigroup.ext fun _ ↦ c.eq

end SemilatticeCongruences

end Con

namespace Semigroup

section LeastSemilatticeCon

/-- The kernel congruence of any `Semigroup.SemilatticeDecomp` is a semilattice congruence. -/
theorem SemilatticeDecomp.isSemilatticeCon_ker {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    (d : SemilatticeDecomp S Y) : PaperLib.Con.IsSemilatticeCon (Con.ker d.toInf) :=
  PaperLib.Con.isSemilatticeCon_iff_forall.mpr
    ⟨fun a ↦ by rw [Con.ker_rel, map_mul, (d.toInf a).isIdempotentElem.eq],
     fun a b ↦ by rw [Con.ker_rel, map_mul, map_mul, mul_comm]⟩

/-- The least semilattice congruence $\eta_S$ on a semigroup $S$. -/
def leastSemilatticeCon (S : Type*) [Semigroup S] : Con S :=
  sInf {c : Con S | PaperLib.Con.IsSemilatticeCon c}

/-- `PaperLib.Semigroup.leastSemilatticeCon S` is itself a semilattice congruence. -/
theorem isSemilatticeCon_leastSemilatticeCon (S : Type*) [Semigroup S] :
    PaperLib.Con.IsSemilatticeCon (leastSemilatticeCon S) :=
  PaperLib.Con.isSemilatticeCon_sInf fun _ hc ↦ hc

/-- `PaperLib.Semigroup.leastSemilatticeCon S` lies below every semilattice congruence on $S$. -/
theorem leastSemilatticeCon_le_of_isSemilatticeCon {S : Type*} [Semigroup S] {c : Con S}
    (hc : PaperLib.Con.IsSemilatticeCon c) : leastSemilatticeCon S ≤ c :=
  sInf_le hc

/-- Universal characterization of `PaperLib.Semigroup.leastSemilatticeCon S`. -/
theorem leastSemilatticeCon_eq_iff {S : Type*} [Semigroup S] {c : Con S} :
    leastSemilatticeCon S = c ↔
      PaperLib.Con.IsSemilatticeCon c ∧ ∀ d : Con S, PaperLib.Con.IsSemilatticeCon d → c ≤ d :=
  ⟨fun h ↦ h ▸ ⟨isSemilatticeCon_leastSemilatticeCon S,
      fun _ hd ↦ leastSemilatticeCon_le_of_isSemilatticeCon hd⟩,
   fun ⟨hc, hmin⟩ ↦ le_antisymm (leastSemilatticeCon_le_of_isSemilatticeCon hc)
      (hmin _ (isSemilatticeCon_leastSemilatticeCon S))⟩

/-- A semigroup $S$ is *semilattice indecomposable* if its only semilattice congruence is `⊤`. -/
def IsSemilatticeIndecomposable (S : Type*) [Semigroup S] : Prop :=
  ∀ c : Con S, PaperLib.Con.IsSemilatticeCon c → c = ⊤

/-- Equivalence characterization of `PaperLib.Semigroup.IsSemilatticeIndecomposable`. -/
theorem isSemilatticeIndecomposable_iff {S : Type*} [Semigroup S] :
    IsSemilatticeIndecomposable S ↔ ∀ c : Con S, PaperLib.Con.IsSemilatticeCon c → c = ⊤ :=
  Iff.rfl

/-- A semigroup $S$ is semilattice indecomposable iff `leastSemilatticeCon S = ⊤`. -/
theorem isSemilatticeIndecomposable_iff_leastSemilatticeCon_eq_top {S : Type*} [Semigroup S] :
    IsSemilatticeIndecomposable S ↔ leastSemilatticeCon S = ⊤ :=
  ⟨fun h ↦ h _ (isSemilatticeCon_leastSemilatticeCon S),
   fun htop _ hc ↦ top_le_iff.mp (htop ▸ leastSemilatticeCon_le_of_isSemilatticeCon hc)⟩

/-- Every left-zero semigroup is semilattice indecomposable. -/
theorem IsLeftZeroSemigroup.isSemilatticeIndecomposable {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) : IsSemilatticeIndecomposable S :=
  fun _ hc ↦ top_le_iff.mp fun a b _ ↦ by
    have hcomm := hc.mul_comm a b
    rwa [hS a b, hS b a] at hcomm

end LeastSemilatticeCon

/-! ### 3. Semilattice Decomposition of Left Regular Bands -/

section LeftRegularBandDecomp

private def leftRegularCon {B : Type*} [Semigroup B] (hB : IsLeftRegularBand B) : Con B where
  r a b := a * b = a ∧ b * a = b
  iseqv :=
    ⟨fun a ↦ ⟨hB.isBand a, hB.isBand a⟩, fun h ↦ ⟨h.2, h.1⟩,
     fun hab hbc ↦ ⟨by rw [← hab.1, mul_assoc, hbc.1], by rw [← hbc.2, mul_assoc, hab.2]⟩⟩
  mul' {a a' b b'} ha hb :=
    have aux : ∀ {x x' y y' : B}, x * x' = x → y * y' = y → (x * y) * (x' * y') = x * y :=
      fun {x x' y y'} hx hy ↦ by
        calc (x * y) * (x' * y') = (((x * x') * y) * x') * y' := by rw [hx, ← mul_assoc]
          _ = (x * (x' * y * x')) * y' := by simp only [mul_assoc]
          _ = (x * (x' * y)) * y' := by rw [IsLeftRegularBand.mul_mul_left hB x' y]
          _ = (x * y) * y' := by rw [← mul_assoc x, hx]
          _ = x * y := by rw [mul_assoc, hy]
    ⟨aux ha.1 hb.1, aux ha.2 hb.2⟩

/-- In a left regular band $B$, $\eta_B(a, b) \iff a b = a \land b a = b$. -/
theorem leastSemilatticeCon_iff_of_isLeftRegularBand {B : Type*} [Semigroup B]
    (hB : IsLeftRegularBand B) {a b : B} :
    leastSemilatticeCon B a b ↔ a * b = a ∧ b * a = b := by
  have heq : leastSemilatticeCon B = leftRegularCon hB := by
    refine leastSemilatticeCon_eq_iff.mpr
      ⟨PaperLib.Con.isSemilatticeCon_iff_forall.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x
      exact ⟨by rw [hB.isBand x, hB.isBand x], by rw [hB.isBand x, hB.isBand x]⟩
    · intro x y
      exact ⟨by rw [mul_assoc, ← mul_assoc y, hB.isBand y, ← mul_assoc,
          IsLeftRegularBand.mul_mul_left hB x y],
        by rw [mul_assoc, ← mul_assoc x, hB.isBand x, ← mul_assoc,
          IsLeftRegularBand.mul_mul_left hB y x]⟩
    · intro d hd x y ⟨hxy, hyx⟩
      have hcomm := hd.mul_comm x y
      rwa [hxy, hyx] at hcomm
  rw [heq]
  rfl

/-- Every $\eta_B$-class in a left regular band $B$ is a left-zero subsemigroup. -/
theorem IsLeftRegularBand.isLeftZeroSemigroup_classSubsemigroup {B : Type*} [Semigroup B]
    (hB : IsLeftRegularBand B) (a : B) :
    IsLeftZeroSemigroup ((isSemilatticeCon_leastSemilatticeCon B).classSubsemigroup a) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact Subtype.ext ((leastSemilatticeCon_iff_of_isLeftRegularBand hB).mp
    ((leastSemilatticeCon B).trans hx ((leastSemilatticeCon B).symm hy))).1

/-- Every fiber of the canonical semilattice decomposition of a left regular band is left-zero. -/
theorem IsLeftRegularBand.isLeftZeroSemigroup_fiber {B : Type*} [Semigroup B]
    (hB : IsLeftRegularBand B) (q : (leastSemilatticeCon B).Quotient) :
    IsLeftZeroSemigroup
      (@SemilatticeDecomp.fiber B (leastSemilatticeCon B).Quotient _
        (isSemilatticeCon_leastSemilatticeCon B).semilatticeInf
        (isSemilatticeCon_leastSemilatticeCon B).semilatticeDecomp q) := by
  refine Con.induction_on q fun a ↦ ?_
  rw [(isSemilatticeCon_leastSemilatticeCon B).fiber_semilatticeDecomp_coe a]
  exact IsLeftRegularBand.isLeftZeroSemigroup_classSubsemigroup hB a

/-- A semigroup $B$ is a left regular band iff it admits a semilattice congruence whose classes
are left-zero subsemigroups. -/
theorem isLeftRegularBand_iff_exists_semilatticeCon_leftZero (B : Type*) [Semigroup B] :
    IsLeftRegularBand B ↔
      ∃ (c : Con B) (hc : PaperLib.Con.IsSemilatticeCon c),
        ∀ a : B, IsLeftZeroSemigroup (hc.classSubsemigroup a) := by
  refine ⟨fun hB ↦ ⟨leastSemilatticeCon B, isSemilatticeCon_leastSemilatticeCon B,
      IsLeftRegularBand.isLeftZeroSemigroup_classSubsemigroup hB⟩, fun ⟨c, hc, hlz⟩ ↦ ?_⟩
  have hmul : ∀ {x y : B}, c x y → x * y = x := fun {x y} hxy ↦
    congrArg Subtype.val (hlz y ⟨x, hxy⟩ ⟨y, c.refl y⟩)
  have hband : IsBand B := fun a ↦ hmul (c.refl a)
  refine ⟨hband, fun a b ↦ ?_⟩
  have haba_rel : c (a * b * a) (a * b) := c.eq.mp <| by
    have hq := PaperLib.Con.isSemilatticeCon_iff.mp hc
    change (a : c.Quotient) * (b : c.Quotient) * (a : c.Quotient) =
      (a : c.Quotient) * (b : c.Quotient)
    rw [mul_assoc, hq.mul_comm (b : c.Quotient) (a : c.Quotient), ← mul_assoc,
      IsSemilattice.mul_self hq (a : c.Quotient)]
  have h1 : (a * b * a) * (a * b) = a * b * a := hmul haba_rel
  have h2 : (a * b * a) * (a * b) = a * b := by
    calc (a * b * a) * (a * b) = (a * b) * ((a * a) * b) := by simp only [mul_assoc]
      _ = (a * b) * (a * b) := by rw [hband a]
      _ = a * b := hband (a * b)
  exact h1.symm.trans h2

/-- A semigroup $B$ is a left regular band iff it admits a semilattice decomposition whose fibers
are left-zero subsemigroups. -/
theorem isLeftRegularBand_iff_exists_semilatticeDecomp_leftZero (B : Type u) [Semigroup B] :
    IsLeftRegularBand B ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (d : SemilatticeDecomp B Y),
        ∀ y : Y, IsLeftZeroSemigroup (d.fiber y) := by
  refine ⟨fun hB ↦ ⟨(leastSemilatticeCon B).Quotient,
      (isSemilatticeCon_leastSemilatticeCon B).semilatticeInf,
      (isSemilatticeCon_leastSemilatticeCon B).semilatticeDecomp,
      IsLeftRegularBand.isLeftZeroSemigroup_fiber hB⟩, fun ⟨Y, _, d, hlz⟩ ↦ ?_⟩
  refine (isLeftRegularBand_iff_exists_semilatticeCon_leftZero B).mpr
    ⟨Con.ker d.toInf, SemilatticeDecomp.isSemilatticeCon_ker d, fun a ↦ ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  have hx' : x ∈ d.fiber (d.toInf a).val :=
    congrArg InfSemigroup.val ((Con.ker_rel d.toInf).mp hx)
  have hy' : y ∈ d.fiber (d.toInf a).val :=
    congrArg InfSemigroup.val ((Con.ker_rel d.toInf).mp hy)
  exact congrArg (Subtype.val : d.fiber (d.toInf a).val → B)
    (hlz (d.toInf a).val ⟨x, hx'⟩ ⟨y, hy'⟩)

end LeftRegularBandDecomp

/-! ### 4. Archimedean, Putcha, $\mathcal{L}$-Commutative, and Right Weakly Commutative -/

section ArchimedeanPutchaWeaklyComm

private lemma exists_coe_mul_eq_coe {S : Type*} [Semigroup S] (a : S) (u : WithOne S) :
    ∃ x : S, (a : WithOne S) * u = (x : WithOne S) :=
  WithOne.cases_on u ⟨a, mul_one _⟩ fun s ↦ ⟨a * s, (WithOne.coe_mul a s).symm⟩

private lemma exists_mul_coe_eq_coe {S : Type*} [Semigroup S] (v : WithOne S) (a : S) :
    ∃ y : S, v * (a : WithOne S) = (y : WithOne S) :=
  WithOne.cases_on v ⟨a, one_mul _⟩ fun t ↦ ⟨t * a, (WithOne.coe_mul t a).symm⟩

private lemma ppow_eq_mul_mul_of_le {S : Type*} [Semigroup S] {a b x y : S} {m n : ℕ+}
    (h : ppow a m = x * b * y) (hmn : m ≤ n) : ∃ x' y' : S, ppow a n = x' * b * y' := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact ⟨x, y, h⟩
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let d : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hmd : m + d = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    exact ⟨x, y * ppow a d, by rw [← hmd, ppow_add, h, mul_assoc]⟩

private lemma greenJLE_ppow_of_le {S : Type*} [Semigroup S] (a : S) {m n : ℕ+} (hmn : m ≤ n) :
    GreenJLE (ppow a n) (ppow a m) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact GreenJLE.refl _
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let d : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hmd : m + d = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    rw [← hmd, ppow_add]
    exact greenJLE_mul_right _ _

/-- Power divisibility via explicit two-sided factors in $S$ is equivalent to Green's
$\le_{\mathcal{J}}$ divisibility of some positive power. -/
theorem exists_ppow_eq_mul_mul_iff_exists_greenJLE {S : Type*} [Semigroup S] (a b : S) :
    (∃ (n : ℕ+) (x y : S), ppow a n = x * b * y) ↔ ∃ n : ℕ+, GreenJLE (ppow a n) b := by
  refine ⟨fun ⟨n, x, y, h⟩ ↦ ⟨n, x, y, by rw [← WithOne.coe_mul, ← WithOne.coe_mul, h]⟩,
    fun ⟨n, u, v, huv⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_coe_mul_eq_coe a u
  obtain ⟨y, hy⟩ := exists_mul_coe_eq_coe v a
  refine ⟨1 + n + 1, x, y, WithOne.coe_inj.mp ?_⟩
  calc ((ppow a (1 + n + 1) : S) : WithOne S)
      = (a : WithOne S) * (ppow a n : S) * (a : WithOne S) := by
        rw [ppow_succ, ppow_add, ppow_one, WithOne.coe_mul, WithOne.coe_mul]
    _ = ((a : WithOne S) * u) * (b : WithOne S) * (v * (a : WithOne S)) := by
        rw [← huv]
        simp only [mul_assoc]
    _ = ((x * b * y : S) : WithOne S) := by rw [hx, hy, WithOne.coe_mul, WithOne.coe_mul]

/-- A semigroup $S$ is *archimedean* if for all $a, b \in S$ there exist $n \in \mathbb{N}_+$ and
$x, y \in S$ with $a^n = x b y$. -/
def IsArchimedean (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ (n : ℕ+) (x y : S), ppow a n = x * b * y

/-- Equivalence characterization of `PaperLib.Semigroup.IsArchimedean`. -/
theorem isArchimedean_iff {S : Type*} [Semigroup S] :
    IsArchimedean S ↔ ∀ a b : S, ∃ (n : ℕ+) (x y : S), ppow a n = x * b * y :=
  Iff.rfl

/-- Characterization of `PaperLib.Semigroup.IsArchimedean` via `Semigroup.GreenJLE`. -/
theorem isArchimedean_iff_greenJLE {S : Type*} [Semigroup S] :
    IsArchimedean S ↔ ∀ a b : S, ∃ n : ℕ+, GreenJLE (ppow a n) b :=
  forall_congr' fun a ↦ forall_congr' fun b ↦ exists_ppow_eq_mul_mul_iff_exists_greenJLE a b

/-- Symmetric common-exponent characterization of `PaperLib.Semigroup.IsArchimedean`. -/
theorem isArchimedean_iff_symm {S : Type*} [Semigroup S] :
    IsArchimedean S ↔
      ∀ a b : S, ∃ n : ℕ+, (∃ x y : S, ppow a n = x * b * y) ∧ (∃ u v : S, ppow b n = u * a * v) :=
  ⟨fun hS a b ↦ let ⟨m, _, _, hm⟩ := hS a b; let ⟨k, _, _, hk⟩ := hS b a
     ⟨max m k, ppow_eq_mul_mul_of_le hm (le_max_left m k),
       ppow_eq_mul_mul_of_le hk (le_max_right m k)⟩,
   fun h a b ↦ let ⟨n, ⟨x, y, hn⟩, _⟩ := h a b; ⟨n, x, y, hn⟩⟩

private lemma semilatticeCon_mul_eq_left_of_ppow_eq {S : Type*} [Semigroup S] {c : Con S}
    (hc : PaperLib.Con.IsSemilatticeCon c) {a b x y : S} {n : ℕ+} (h : ppow a n = x * b * y) :
    (a : c.Quotient) * (b : c.Quotient) = (a : c.Quotient) := by
  have hq := PaperLib.Con.isSemilatticeCon_iff.mp hc
  have ha : (a : c.Quotient) = (x : c.Quotient) * (b : c.Quotient) * (y : c.Quotient) := by
    calc (a : c.Quotient) = ((ppow a n : S) : c.Quotient) := (c.eq.mpr (hc.ppow_rel a n)).symm
      _ = ((x * b * y : S) : c.Quotient) := congrArg ((↑) : S → c.Quotient) h
      _ = (x : c.Quotient) * (b : c.Quotient) * (y : c.Quotient) := rfl
  calc (a : c.Quotient) * (b : c.Quotient)
      = ((x : c.Quotient) * (b : c.Quotient) * (y : c.Quotient)) * (b : c.Quotient) := by rw [ha]
    _ = (x : c.Quotient) * ((b : c.Quotient) * (b : c.Quotient)) * (y : c.Quotient) := by
        rw [mul_assoc, hq.mul_comm (y : c.Quotient) (b : c.Quotient)]
        simp only [mul_assoc]
    _ = (a : c.Quotient) := by rw [IsSemilattice.mul_self hq (b : c.Quotient), ← ha]

/-- Every archimedean semigroup is semilattice indecomposable. -/
theorem IsArchimedean.isSemilatticeIndecomposable {S : Type*} [Semigroup S]
    (hS : IsArchimedean S) : IsSemilatticeIndecomposable S :=
  fun c hc ↦ top_le_iff.mp fun a b _ ↦ by
    obtain ⟨n, x, y, hn⟩ := hS a b
    obtain ⟨m, u, v, hm⟩ := hS b a
    exact c.eq.mp <| (semilatticeCon_mul_eq_left_of_ppow_eq hc hn).symm.trans
      (((PaperLib.Con.isSemilatticeCon_iff.mp hc).mul_comm (a : c.Quotient) (b : c.Quotient)).trans
        (semilatticeCon_mul_eq_left_of_ppow_eq hc hm))

/-- A semigroup $S$ is a *Putcha semigroup* if $a \le_{\mathcal{J}} b$ implies
$a^m \le_{\mathcal{J}} b^2$ for some $m \in \mathbb{N}_+$. -/
def IsPutcha (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, GreenJLE a b → ∃ m : ℕ+, GreenJLE (ppow a m) (b * b)

/-- Equivalence characterization of `PaperLib.Semigroup.IsPutcha`. -/
theorem isPutcha_iff {S : Type*} [Semigroup S] :
    IsPutcha S ↔ ∀ a b : S, GreenJLE a b → ∃ m : ℕ+, GreenJLE (ppow a m) (b * b) :=
  Iff.rfl

/-- A semigroup $S$ is *$\mathcal{L}$-commutative* if $\exists x \in S^1,\; a b = x (b a)$ for all
$a, b \in S$. -/
def IsLCommutative (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ x : WithOne S, (↑(a * b) : WithOne S) = x * ↑(b * a)

/-- Equivalence characterization of `PaperLib.Semigroup.IsLCommutative`. -/
theorem isLCommutative_iff {S : Type*} [Semigroup S] :
    IsLCommutative S ↔ ∀ a b : S, ∃ x : WithOne S, (↑(a * b) : WithOne S) = x * ↑(b * a) :=
  Iff.rfl

/-- A semigroup is $\mathcal{L}$-commutative iff $a b \mathrel{\mathcal{L}} b a$ for all
$a, b \in S$. -/
theorem isLCommutative_iff_greenL {S : Type*} [Semigroup S] :
    IsLCommutative S ↔ ∀ a b : S, GreenL (a * b) (b * a) :=
  ⟨fun h a b ↦ ⟨let ⟨x, hx⟩ := h a b; ⟨x, hx.symm⟩, let ⟨x, hx⟩ := h b a; ⟨x, hx.symm⟩⟩,
   fun h a b ↦ let ⟨x, hx⟩ := (h a b).1; ⟨x, hx.symm⟩⟩

/-- Every left-zero semigroup is $\mathcal{L}$-commutative. -/
theorem IsLeftZeroSemigroup.isLCommutative {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) : IsLCommutative S :=
  fun a b ↦ ⟨a, by rw [← WithOne.coe_mul, hS a b, hS a (b * a)]⟩

/-- Every commutative semigroup is $\mathcal{L}$-commutative. -/
theorem isLCommutative_of_commSemigroup (S : Type*) [CommSemigroup S] : IsLCommutative S :=
  fun a b ↦ ⟨1, by rw [one_mul, mul_comm]⟩

/-- A semigroup $S$ is *right weakly commutative* if $\forall a, b \in S,\; \exists x \in S,\;
n \in \mathbb{N}_+,\; (a b)^n = x a$. -/
def IsRightWeaklyCommutative (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ (x : S) (n : ℕ+), ppow (a * b) n = x * a

/-- Equivalence characterization of `PaperLib.Semigroup.IsRightWeaklyCommutative`. -/
theorem isRightWeaklyCommutative_iff {S : Type*} [Semigroup S] :
    IsRightWeaklyCommutative S ↔ ∀ a b : S, ∃ (x : S) (n : ℕ+), ppow (a * b) n = x * a :=
  Iff.rfl

/-- Every $\mathcal{L}$-commutative semigroup is right weakly commutative. -/
theorem IsLCommutative.isRightWeaklyCommutative {S : Type*} [Semigroup S]
    (hS : IsLCommutative S) : IsRightWeaklyCommutative S := fun a b ↦ by
  obtain ⟨u, hu⟩ := hS a b
  cases u with
  | one => rw [one_mul, WithOne.coe_inj] at hu; exact ⟨b, 1, by rw [ppow_one, hu]⟩
  | coe s =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
    exact ⟨s * b, 1, by rw [ppow_one, hu, mul_assoc]⟩

private lemma ppow_mul_succ {S : Type*} [Semigroup S] (x y : S) (n : ℕ+) :
    ppow (x * y) (n + 1) = x * ppow (y * x) n * y := by
  induction n using PNat.recOn with
  | one => rw [ppow_succ, ppow_one, ppow_one]; simp only [mul_assoc]
  | succ _ ih => rw [ppow_succ, ih, ppow_succ]; simp only [mul_assoc]

/-- Every right weakly commutative semigroup is a Putcha semigroup. -/
theorem IsRightWeaklyCommutative.isPutcha {S : Type*} [Semigroup S]
    (hS : IsRightWeaklyCommutative S) : IsPutcha S := by
  rintro a b ⟨u, v, huv⟩
  cases u with
  | one =>
    cases v with
    | one =>
      rw [one_mul, mul_one, WithOne.coe_inj] at huv
      subst huv
      exact ⟨1 + 1, by rw [ppow_succ, ppow_one]⟩
    | coe t =>
      rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      subst huv
      obtain ⟨x, n, hn⟩ := hS b t
      refine ⟨n + 1, x, t, ?_⟩
      rw [ppow_succ, hn, ← WithOne.coe_mul, ← WithOne.coe_mul]
      simp only [mul_assoc]
  | coe s =>
    cases v with
    | one =>
      rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      subst huv
      obtain ⟨x, n, hn⟩ := hS b s
      refine ⟨n + 1, s * x, 1, ?_⟩
      rw [mul_one, ppow_mul_succ, hn, ← WithOne.coe_mul]
      exact congrArg ((↑) : S → WithOne S) (by simp only [mul_assoc])
    | coe t =>
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      subst huv
      obtain ⟨x, n, hn⟩ := hS b (t * s)
      refine ⟨n + 1, s * x, t, ?_⟩
      have hassoc : s * b * t = s * (b * t) := mul_assoc s b t
      rw [hassoc, ppow_mul_succ, mul_assoc b t s, hn, ← WithOne.coe_mul, ← WithOne.coe_mul]
      exact congrArg ((↑) : S → WithOne S) (by simp only [mul_assoc])

section PutchaTheorem

variable {S : Type*} [Semigroup S]

private lemma IsPutcha.exists_ppow_greenJLE_ppow_two_pow (hS : IsPutcha S) {a b : S}
    (hab : GreenJLE a b) :
    ∀ t : ℕ, ∃ m : ℕ+, GreenJLE (ppow a m) (ppow b (⟨2 ^ t, Nat.two_pow_pos t⟩ : ℕ+))
  | 0 => ⟨1, hab⟩
  | t + 1 => by
    obtain ⟨m₁, hm₁⟩ := hS.exists_ppow_greenJLE_ppow_two_pow hab t
    obtain ⟨m₂, hm₂⟩ := hS _ _ hm₁
    let p : ℕ+ := ⟨2 ^ t, Nat.two_pow_pos t⟩
    let q : ℕ+ := ⟨2 ^ (t + 1), Nat.two_pow_pos (t + 1)⟩
    have hpow : ppow b p * ppow b p = ppow b q := by
      rw [← ppow_add]
      exact congrArg (ppow b) (PNat.eq (by
        rw [PNat.add_coe]; change 2 ^ t + 2 ^ t = 2 ^ (t + 1); rw [pow_succ, mul_two]))
    rw [← ppow_mul, hpow] at hm₂
    exact ⟨m₁ * m₂, hm₂⟩

private lemma IsPutcha.exists_ppow_greenJLE_ppow (hS : IsPutcha S) {a b : S}
    (hab : GreenJLE a b) (k : ℕ+) : ∃ m : ℕ+, GreenJLE (ppow a m) (ppow b k) := by
  obtain ⟨m, hm⟩ := hS.exists_ppow_greenJLE_ppow_two_pow hab (k : ℕ)
  exact ⟨m, hm.trans (greenJLE_ppow_of_le b ((PNat.coe_le_coe _ _).mp Nat.lt_two_pow_self.le))⟩

private def powDiv (a b : S) : Prop :=
  ∃ n : ℕ+, GreenJLE (ppow a n) b

private lemma powDiv_refl (a : S) : powDiv a a :=
  ⟨1, GreenJLE.refl a⟩

private lemma IsPutcha.powDiv_trans (hS : IsPutcha S) {a b c : S}
    (hab : powDiv a b) (hbc : powDiv b c) : powDiv a c := by
  obtain ⟨n, hn⟩ := hab
  obtain ⟨k, hk⟩ := hbc
  obtain ⟨m, hm⟩ := hS.exists_ppow_greenJLE_ppow hn k
  exact ⟨n * m, by rw [ppow_mul]; exact hm.trans hk⟩

private lemma IsPutcha.powDiv_mul_middle (hS : IsPutcha S) (b w c : S) :
    powDiv (b * w * c) (b * c) := by
  have h1 : GreenJLE (ppow (b * w * c) (1 + 1)) (c * b) := by
    refine ⟨b * w, w * c, ?_⟩
    rw [ppow_succ, ppow_one, ← WithOne.coe_mul, ← WithOne.coe_mul]
    exact congrArg ((↑) : S → WithOne S) (by simp only [mul_assoc])
  obtain ⟨r, hr⟩ := hS _ _ h1
  have h2 : GreenJLE ((c * b) * (c * b)) (b * c) :=
    ⟨c, b, by
      rw [← WithOne.coe_mul, ← WithOne.coe_mul]
      exact congrArg ((↑) : S → WithOne S) (by simp only [mul_assoc])⟩
  exact ⟨(1 + 1) * r, by rw [ppow_mul]; exact hr.trans h2⟩

private lemma IsPutcha.powDiv_mul_right (hS : IsPutcha S) {a b : S} (hab : powDiv a b) (c : S) :
    powDiv (a * c) (b * c) := by
  obtain ⟨n, hn⟩ := hab
  obtain ⟨m, hm⟩ := hS.exists_ppow_greenJLE_ppow (greenJLE_mul_right a c) n
  obtain ⟨u, v, huv⟩ := hm.trans hn
  obtain ⟨w, hw⟩ := exists_mul_coe_eq_coe v a
  have hstep : GreenJLE (ppow (a * c) (m + 1)) (b * w * c) := by
    refine ⟨u, 1, ?_⟩
    rw [mul_one]
    calc u * ((b * w * c : S) : WithOne S)
        = u * ((b : WithOne S) * (v * (a : WithOne S)) * (c : WithOne S)) := by
          rw [WithOne.coe_mul, WithOne.coe_mul, hw]
      _ = (u * (b : WithOne S) * v) * ((a : WithOne S) * (c : WithOne S)) := by
          simp only [mul_assoc]
      _ = ((ppow (a * c) m : S) : WithOne S) * ((a * c : S) : WithOne S) := by
          rw [huv, ← WithOne.coe_mul]
      _ = ((ppow (a * c) (m + 1) : S) : WithOne S) := by rw [← WithOne.coe_mul, ← ppow_succ]
  exact hS.powDiv_trans ⟨m + 1, hstep⟩ (hS.powDiv_mul_middle b w c)

private lemma IsPutcha.powDiv_mul_left (hS : IsPutcha S) (c : S) {a b : S} (hab : powDiv a b) :
    powDiv (c * a) (c * b) := by
  obtain ⟨n, hn⟩ := hab
  obtain ⟨m, hm⟩ := hS.exists_ppow_greenJLE_ppow (greenJLE_mul_left c a) n
  obtain ⟨u, v, huv⟩ := hm.trans hn
  obtain ⟨w, hw⟩ := exists_coe_mul_eq_coe a u
  have hstep : GreenJLE (ppow (c * a) (m + 1)) (c * w * b) := by
    refine ⟨1, v, ?_⟩
    rw [one_mul]
    calc ((c * w * b : S) : WithOne S) * v
        = (c : WithOne S) * ((a : WithOne S) * u) * (b : WithOne S) * v := by
          rw [WithOne.coe_mul, WithOne.coe_mul, hw]
      _ = ((c : WithOne S) * (a : WithOne S)) * (u * (b : WithOne S) * v) := by
          simp only [mul_assoc]
      _ = ((c * a : S) : WithOne S) * ((ppow (c * a) m : S) : WithOne S) := by
          rw [huv, ← WithOne.coe_mul]
      _ = ((ppow (c * a) (m + 1) : S) : WithOne S) := by
          rw [← WithOne.coe_mul, add_comm m 1, ppow_add, ppow_one]
  exact hS.powDiv_trans ⟨m + 1, hstep⟩ (hS.powDiv_mul_middle c w b)

private def putchaCon (hS : IsPutcha S) : Con S where
  r a b := powDiv a b ∧ powDiv b a
  iseqv :=
    ⟨fun a ↦ ⟨powDiv_refl a, powDiv_refl a⟩, fun h ↦ ⟨h.2, h.1⟩,
     fun hab hbc ↦ ⟨hS.powDiv_trans hab.1 hbc.1, hS.powDiv_trans hbc.2 hab.2⟩⟩
  mul' {a₁ a₂ b₁ b₂} ha hb :=
    ⟨hS.powDiv_trans (hS.powDiv_mul_right ha.1 b₁) (hS.powDiv_mul_left a₂ hb.1),
     hS.powDiv_trans (hS.powDiv_mul_right ha.2 b₂) (hS.powDiv_mul_left a₁ hb.2)⟩

private lemma putchaCon_eq_leastSemilatticeCon (hS : IsPutcha S) :
    leastSemilatticeCon S = putchaCon hS := by
  refine leastSemilatticeCon_eq_iff.mpr
    ⟨PaperLib.Con.isSemilatticeCon_iff_forall.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a
    exact ⟨⟨1, greenJLE_mul_right a a⟩, ⟨1 + 1, by rw [ppow_succ, ppow_one]⟩⟩
  · intro a b
    have hba : ∀ x y : S, powDiv (x * y) (y * x) := fun x y ↦
      ⟨1 + 1, x, y, by
        rw [ppow_succ, ppow_one, ← WithOne.coe_mul, ← WithOne.coe_mul]
        exact congrArg ((↑) : S → WithOne S) (by simp only [mul_assoc])⟩
    exact ⟨hba a b, hba b a⟩
  · intro d hd a b ⟨hab, hba⟩
    obtain ⟨n, x, y, hn⟩ := (exists_ppow_eq_mul_mul_iff_exists_greenJLE a b).mpr hab
    obtain ⟨m, u, v, hm⟩ := (exists_ppow_eq_mul_mul_iff_exists_greenJLE b a).mpr hba
    exact d.eq.mp <| (semilatticeCon_mul_eq_left_of_ppow_eq hd hn).symm.trans
      (((PaperLib.Con.isSemilatticeCon_iff.mp hd).mul_comm
        (a : d.Quotient) (b : d.Quotient)).trans
        (semilatticeCon_mul_eq_left_of_ppow_eq hd hm))

/-- **Putcha's Theorem (congruence characterization)**: on a Putcha semigroup $S$, two elements
are $\eta_S$-equivalent iff some common positive power of each is a two-sided multiple of the
other. -/
theorem IsPutcha.leastSemilatticeCon_iff (hS : IsPutcha S) {a b : S} :
    leastSemilatticeCon S a b ↔
      ∃ n : ℕ+, (∃ x y : S, ppow a n = x * b * y) ∧ (∃ u v : S, ppow b n = u * a * v) := by
  rw [putchaCon_eq_leastSemilatticeCon hS]
  change (∃ n : ℕ+, GreenJLE (ppow a n) b) ∧ (∃ n : ℕ+, GreenJLE (ppow b n) a) ↔ _
  rw [← exists_ppow_eq_mul_mul_iff_exists_greenJLE a b,
    ← exists_ppow_eq_mul_mul_iff_exists_greenJLE b a]
  refine ⟨fun ⟨⟨m, _, _, hm⟩, ⟨k, _, _, hk⟩⟩ ↦
      ⟨max m k, ppow_eq_mul_mul_of_le hm (le_max_left m k),
        ppow_eq_mul_mul_of_le hk (le_max_right m k)⟩,
    fun ⟨n, ⟨x, y, hx⟩, ⟨u, v, hu⟩⟩ ↦ ⟨⟨n, x, y, hx⟩, ⟨n, u, v, hu⟩⟩⟩

/-- **Putcha's Theorem (indecomposability)**: a Putcha semigroup is semilattice indecomposable if
and only if it is archimedean. -/
theorem IsPutcha.isSemilatticeIndecomposable_iff_isArchimedean (hS : IsPutcha S) :
    IsSemilatticeIndecomposable S ↔ IsArchimedean S := by
  refine ⟨fun hind a b ↦ ?_, IsArchimedean.isSemilatticeIndecomposable⟩
  have hrel : leastSemilatticeCon S a b := by
    rw [isSemilatticeIndecomposable_iff_leastSemilatticeCon_eq_top.mp hind]
    trivial
  obtain ⟨n, ⟨x, y, hn⟩, _⟩ := hS.leastSemilatticeCon_iff.mp hrel
  exact ⟨n, x, y, hn⟩

/-- **Putcha's Theorem (archimedean classes)**: every $\eta_S$-class of a Putcha semigroup $S$ is
an archimedean subsemigroup. -/
theorem IsPutcha.isArchimedean_classSubsemigroup (hS : IsPutcha S) (a : S) :
    IsArchimedean ((isSemilatticeCon_leastSemilatticeCon S).classSubsemigroup a) := by
  let c := leastSemilatticeCon S
  have hc : PaperLib.Con.IsSemilatticeCon c := isSemilatticeCon_leastSemilatticeCon S
  have hq : IsSemilattice c.Quotient := PaperLib.Con.isSemilatticeCon_iff.mp hc
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have huv : c u v := c.trans hu (c.symm hv)
  obtain ⟨n, ⟨x, y, hn⟩, _⟩ := hS.leastSemilatticeCon_iff.mp huv
  have hu_eq : (u : c.Quotient) = (x : c.Quotient) * (u : c.Quotient) * (y : c.Quotient) := by
    calc (u : c.Quotient) = ((ppow u n : S) : c.Quotient) := (c.eq.mpr (hc.ppow_rel u n)).symm
      _ = ((x * v * y : S) : c.Quotient) := congrArg ((↑) : S → c.Quotient) hn
      _ = (x : c.Quotient) * (u : c.Quotient) * (y : c.Quotient) := by
          change (x : c.Quotient) * (v : c.Quotient) * (y : c.Quotient) = _
          rw [c.eq.mpr huv]
  have hux : c (u * x) a := by
    refine c.trans (c.eq.mp ?_) hu
    calc ((u * x : S) : c.Quotient)
        = ((x : c.Quotient) * (u : c.Quotient) * (y : c.Quotient)) * (x : c.Quotient) :=
          congrArg (· * (x : c.Quotient)) hu_eq
      _ = (x : c.Quotient) * ((x : c.Quotient) * (u : c.Quotient)) * (y : c.Quotient) := by
          rw [mul_assoc, hq.mul_comm (y : c.Quotient) (x : c.Quotient), ← mul_assoc,
            mul_assoc (x : c.Quotient), hq.mul_comm (u : c.Quotient) (x : c.Quotient)]
      _ = (u : c.Quotient) := by
          rw [← mul_assoc (x : c.Quotient), IsSemilattice.mul_self hq (x : c.Quotient), ← hu_eq]
  have hyu : c (y * u) a := by
    refine c.trans (c.eq.mp ?_) hu
    calc ((y * u : S) : c.Quotient)
        = (y : c.Quotient) * ((x : c.Quotient) * (u : c.Quotient) * (y : c.Quotient)) :=
          congrArg ((y : c.Quotient) * ·) hu_eq
      _ = (x : c.Quotient) * (u : c.Quotient) * ((y : c.Quotient) * (y : c.Quotient)) := by
          rw [hq.mul_comm (y : c.Quotient), mul_assoc]
      _ = (u : c.Quotient) := by rw [IsSemilattice.mul_self hq (y : c.Quotient), ← hu_eq]
  refine ⟨1 + n + 1, ⟨u * x, hux⟩, ⟨y * u, hyu⟩, Subtype.ext ?_⟩
  rw [coe_ppow, ppow_succ, ppow_add, ppow_one, hn]
  change u * (x * v * y) * u = (u * x) * v * (y * u)
  simp only [mul_assoc]

/-- Every fiber of the canonical semilattice decomposition of a Putcha semigroup $S$ is an
archimedean subsemigroup. -/
theorem IsPutcha.isArchimedean_fiber (hS : IsPutcha S) (q : (leastSemilatticeCon S).Quotient) :
    IsArchimedean
      (@SemilatticeDecomp.fiber S (leastSemilatticeCon S).Quotient _
        (isSemilatticeCon_leastSemilatticeCon S).semilatticeInf
        (isSemilatticeCon_leastSemilatticeCon S).semilatticeDecomp q) := by
  refine Con.induction_on q fun a ↦ ?_
  rw [(isSemilatticeCon_leastSemilatticeCon S).fiber_semilatticeDecomp_coe a]
  exact hS.isArchimedean_classSubsemigroup a

end PutchaTheorem

/-- **Putcha's characterization**: a semigroup $S$ is a Putcha semigroup iff it admits a
semilattice congruence whose classes are archimedean subsemigroups. -/
theorem isPutcha_iff_exists_semilatticeCon_isArchimedean (S : Type*) [Semigroup S] :
    IsPutcha S ↔
      ∃ (c : Con S) (hc : PaperLib.Con.IsSemilatticeCon c),
        ∀ a : S, IsArchimedean (hc.classSubsemigroup a) := by
  refine ⟨fun hS ↦ ⟨leastSemilatticeCon S, isSemilatticeCon_leastSemilatticeCon S,
      hS.isArchimedean_classSubsemigroup⟩, fun ⟨c, hc, harch⟩ a b hab ↦ ?_⟩
  have hab_rel : c (a * b) a := hc.mul_rel_left_of_greenJLE hab
  have habb_rel : c (a * (b * b)) a := by
    rw [← mul_assoc]
    exact c.trans (c.mul hab_rel (c.refl b)) hab_rel
  obtain ⟨m, x, y, hm⟩ := harch a ⟨a, c.refl a⟩ ⟨a * (b * b), habb_rel⟩
  have hval := congrArg Subtype.val hm
  rw [coe_ppow] at hval
  change ppow a m = x.1 * (a * (b * b)) * y.1 at hval
  refine ⟨m, x.1 * a, y.1, ?_⟩
  rw [← WithOne.coe_mul, ← WithOne.coe_mul, hval]
  exact congrArg ((↑) : S → WithOne S) (by simp only [mul_assoc])

/-- A semigroup $S$ is a Putcha semigroup iff it admits a semilattice decomposition whose fibers
are archimedean subsemigroups. -/
theorem isPutcha_iff_exists_semilatticeDecomp_isArchimedean (S : Type u) [Semigroup S] :
    IsPutcha S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (d : SemilatticeDecomp S Y),
        ∀ y : Y, IsArchimedean (d.fiber y) := by
  refine ⟨fun hS ↦ ⟨(leastSemilatticeCon S).Quotient,
      (isSemilatticeCon_leastSemilatticeCon S).semilatticeInf,
      (isSemilatticeCon_leastSemilatticeCon S).semilatticeDecomp,
      hS.isArchimedean_fiber⟩, fun ⟨Y, _, d, harch⟩ ↦ ?_⟩
  refine (isPutcha_iff_exists_semilatticeCon_isArchimedean S).mpr
    ⟨Con.ker d.toInf, SemilatticeDecomp.isSemilatticeCon_ker d, fun a ↦ ?_⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u ∈ d.fiber (d.toInf a).val :=
    congrArg InfSemigroup.val ((Con.ker_rel d.toInf).mp hu)
  have hv' : v ∈ d.fiber (d.toInf a).val :=
    congrArg InfSemigroup.val ((Con.ker_rel d.toInf).mp hv)
  obtain ⟨n, ⟨x, hx⟩, ⟨y, hy⟩, hn⟩ := harch (d.toInf a).val ⟨u, hu'⟩ ⟨v, hv'⟩
  refine ⟨n, ⟨x, InfSemigroup.ext hx⟩, ⟨y, InfSemigroup.ext hy⟩, Subtype.ext ?_⟩
  have hval := congrArg (Subtype.val : d.fiber (d.toInf a).val → S) hn
  rw [coe_ppow] at hval
  change ppow u n = x * v * y at hval
  rw [coe_ppow]
  exact hval

end ArchimedeanPutchaWeaklyComm

/-! ### 5. Equivalence Relations $\tau_S$, $\sigma_S$, and Separativity -/

section TauSigmaAndSeparativity

/-- The relation $\tau_S$ on $S$: $\exists n \in \mathbb{N}_+,\; a^n b = a^{n + 1} \land
b^n a = b^{n + 1}$. -/
def tauRel {S : Type*} [Semigroup S] (a b : S) : Prop :=
  ∃ n : ℕ+, ppow a n * b = ppow a (n + 1) ∧ ppow b n * a = ppow b (n + 1)

/-- Equivalence characterization of `PaperLib.Semigroup.tauRel`. -/
theorem tauRel_iff {S : Type*} [Semigroup S] {a b : S} :
    tauRel a b ↔
      ∃ n : ℕ+, ppow a n * b = ppow a (n + 1) ∧ ppow b n * a = ppow b (n + 1) :=
  Iff.rfl

/-- The relation $\sigma_S$ on $S$: $\exists n \in \mathbb{N}_+,\; b a^n = a^{n + 1} \land
a b^n = b^{n + 1}$. -/
def sigmaRel {S : Type*} [Semigroup S] (a b : S) : Prop :=
  ∃ n : ℕ+, b * ppow a n = ppow a (n + 1) ∧ a * ppow b n = ppow b (n + 1)

/-- Equivalence characterization of `PaperLib.Semigroup.sigmaRel`. -/
theorem sigmaRel_iff {S : Type*} [Semigroup S] {a b : S} :
    sigmaRel a b ↔
      ∃ n : ℕ+, b * ppow a n = ppow a (n + 1) ∧ a * ppow b n = ppow b (n + 1) :=
  Iff.rfl

private lemma ppow_add_mul_eq_of_tau {S : Type*} [Semigroup S] {a b : S} {n : ℕ+}
    (h : ppow a n * b = ppow a (n + 1)) (k : ℕ+) :
    ppow a (n + k) * b = ppow a (n + k + 1) := by
  calc ppow a (n + k) * b = ppow a k * (ppow a n * b) := by rw [add_comm n k, ppow_add, mul_assoc]
    _ = ppow a (k + (n + 1)) := by rw [h, ← ppow_add]
    _ = ppow a (n + k + 1) :=
        congrArg (ppow a) (by rw [add_comm k, add_assoc, add_comm 1 k, ← add_assoc])

private lemma ppow_mul_ppow_eq_of_tau {S : Type*} [Semigroup S] {a b : S} {n : ℕ+}
    (h : ppow a n * b = ppow a (n + 1)) (k : ℕ+) : ppow a n * ppow b k = ppow a (n + k) := by
  induction k using PNat.recOn with
  | one => exact h
  | succ m ih => rw [ppow_succ, ← mul_assoc, ih, ppow_add_mul_eq_of_tau h m, add_assoc]

/-- The relation `PaperLib.Semigroup.tauRel` is an equivalence relation on any semigroup $S$. -/
theorem equivalence_tauRel (S : Type*) [Semigroup S] : Equivalence (tauRel (S := S)) where
  refl _ := ⟨1, rfl, rfl⟩
  symm := fun ⟨n, h1, h2⟩ ↦ ⟨n, h2, h1⟩
  trans := fun ⟨n, hab, hba⟩ ⟨m, hbc, hcb⟩ ↦
    ⟨n + m,
     by rw [← ppow_mul_ppow_eq_of_tau hab m, mul_assoc, hbc, ppow_mul_ppow_eq_of_tau hab (m + 1),
       add_assoc],
     by rw [add_comm n m, ← ppow_mul_ppow_eq_of_tau hcb n, mul_assoc, hba,
       ppow_mul_ppow_eq_of_tau hcb (n + 1), add_assoc]⟩

private lemma ppow_op {S : Type*} [Semigroup S] (a : S) (n : ℕ+) :
    ppow (MulOpposite.op a) n = MulOpposite.op (ppow a n) := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih => rw [ppow_succ, ih, ← MulOpposite.op_mul, add_comm k 1, ppow_add, ppow_one]

/-- Passing to the opposite semigroup identifies `PaperLib.Semigroup.sigmaRel` with
`PaperLib.Semigroup.tauRel`. -/
theorem sigmaRel_iff_tauRel_op {S : Type*} [Semigroup S] {a b : S} :
    sigmaRel a b ↔ tauRel (MulOpposite.op a) (MulOpposite.op b) := by
  refine exists_congr fun n ↦ and_congr ?_ ?_ <;>
    rw [ppow_op, ppow_op, ← MulOpposite.op_mul, MulOpposite.op_inj]

/-- The relation `PaperLib.Semigroup.sigmaRel` is an equivalence relation on any semigroup $S$. -/
theorem equivalence_sigmaRel (S : Type*) [Semigroup S] : Equivalence (sigmaRel (S := S)) where
  refl a := sigmaRel_iff_tauRel_op.mpr ((equivalence_tauRel Sᵐᵒᵖ).refl (MulOpposite.op a))
  symm h :=
    sigmaRel_iff_tauRel_op.mpr ((equivalence_tauRel Sᵐᵒᵖ).symm (sigmaRel_iff_tauRel_op.mp h))
  trans h₁ h₂ := sigmaRel_iff_tauRel_op.mpr ((equivalence_tauRel Sᵐᵒᵖ).trans
    (sigmaRel_iff_tauRel_op.mp h₁) (sigmaRel_iff_tauRel_op.mp h₂))

/-- A semigroup $S$ is *left separative* if $a^2 = a b$ and $b^2 = b a$ imply $a = b$. -/
def IsLeftSeparative (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, a * a = a * b ∧ b * b = b * a → a = b

/-- Equivalence characterization of `PaperLib.Semigroup.IsLeftSeparative`. -/
theorem isLeftSeparative_iff {S : Type*} [Semigroup S] :
    IsLeftSeparative S ↔ ∀ a b : S, a * a = a * b ∧ b * b = b * a → a = b :=
  Iff.rfl

/-- A semigroup $S$ is *right separative* if $a^2 = b a$ and $b^2 = a b$ imply $a = b$. -/
def IsRightSeparative (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, a * a = b * a ∧ b * b = a * b → a = b

/-- Equivalence characterization of `PaperLib.Semigroup.IsRightSeparative`. -/
theorem isRightSeparative_iff {S : Type*} [Semigroup S] :
    IsRightSeparative S ↔ ∀ a b : S, a * a = b * a ∧ b * b = a * b → a = b :=
  Iff.rfl

/-- A semigroup $S$ is *weakly separative* if $a^2 = a b = b^2$ implies $a = b$. -/
def IsWeaklySeparative (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, a * a = a * b ∧ a * b = b * b → a = b

/-- Equivalence characterization of `PaperLib.Semigroup.IsWeaklySeparative`. -/
theorem isWeaklySeparative_iff {S : Type*} [Semigroup S] :
    IsWeaklySeparative S ↔ ∀ a b : S, a * a = a * b ∧ a * b = b * b → a = b :=
  Iff.rfl

private lemma sq_and_swap_mul_eq {S : Type*} [Semigroup S] {a b : S}
    (h1 : a * a = a * b) (h2 : a * b = b * b) :
    let x := a * a
    let y := b * a
    x * x = x * y ∧ y * y = y * x ∧ x * x = y * x ∧ y * y = x * y := by
  have h12 : a * a = b * b := h1.trans h2
  have h3 : a * (a * a) = b * (b * b) := by
    calc a * (a * a) = (a * b) * b := by rw [h12, mul_assoc]
      _ = b * (b * b) := by rw [h2, mul_assoc]
  have hyx : (b * a) * (a * a) = (a * a) * (a * a) := by
    rw [mul_assoc, h3, ← mul_assoc, h12]
  have hxy : (a * a) * (b * a) = (a * a) * (a * a) := by
    calc (a * a) * (b * a) = (a * (a * b)) * a := by simp only [mul_assoc]
      _ = (b * (b * b)) * a := by rw [← h1, h3]
      _ = (b * a) * (a * a) := by rw [mul_assoc, ← h12, mul_assoc, mul_assoc]
      _ = (a * a) * (a * a) := hyx
  have hyy : (b * a) * (b * a) = (a * a) * (a * a) := by
    calc (b * a) * (b * a) = b * ((a * a) * a) := by rw [mul_assoc b, ← mul_assoc a, ← h1]
      _ = (b * a) * (a * a) := by rw [mul_assoc a, mul_assoc]
      _ = (a * a) * (a * a) := hyx
  exact ⟨hxy.symm, hyy.trans hyx.symm, hyx.symm, hyy.trans hxy.symm⟩

/-- Every left separative semigroup is weakly separative. -/
theorem IsLeftSeparative.isWeaklySeparative {S : Type*} [Semigroup S]
    (hS : IsLeftSeparative S) : IsWeaklySeparative S := fun a b ⟨h1, h2⟩ ↦ by
  have hxy := sq_and_swap_mul_eq h1 h2
  have hba : a * a = b * a := hS (a * a) (b * a) ⟨hxy.1, hxy.2.1⟩
  exact hS a b ⟨h1, (h1.trans h2).symm.trans hba⟩

/-- Every right separative semigroup is weakly separative. -/
theorem IsRightSeparative.isWeaklySeparative {S : Type*} [Semigroup S]
    (hS : IsRightSeparative S) : IsWeaklySeparative S := fun a b ⟨h1, h2⟩ ↦ by
  have hxy := sq_and_swap_mul_eq h1 h2
  have hba : a * a = b * a := hS (a * a) (b * a) ⟨hxy.2.2.1, hxy.2.2.2⟩
  exact hS a b ⟨hba, h2.symm⟩

/-- Symmetric four-way equality characterization of `PaperLib.Semigroup.IsWeaklySeparative`:
$a^2 = a b = b^2 \implies a = b$ is equivalent to $a^2 = a b = b a = b^2 \implies a = b$. -/
theorem isWeaklySeparative_iff_all_eq {S : Type*} [Semigroup S] :
    IsWeaklySeparative S ↔
      ∀ a b : S, a * a = a * b ∧ a * b = b * a ∧ b * a = b * b → a = b := by
  refine ⟨fun hS a b ⟨h1, h2, h3⟩ ↦ hS a b ⟨h1, h2.trans h3⟩, fun h a b ⟨h1, h2⟩ ↦ ?_⟩
  have hxy := sq_and_swap_mul_eq h1 h2
  have hba : a * a = b * a :=
    h (a * a) (b * a) ⟨hxy.1, hxy.1.symm.trans hxy.2.2.1, hxy.2.1.symm⟩
  exact h a b ⟨h1, h1.symm.trans hba, hba.symm.trans (h1.trans h2)⟩

/-- Every band is weakly separative. -/
theorem IsBand.isWeaklySeparative {S : Type*} [Semigroup S] (hS : IsBand S) :
    IsWeaklySeparative S := fun a b ⟨h1, h2⟩ ↦
  (hS a).symm.trans ((h1.trans h2).trans (hS b))

/-- Every left-zero semigroup is weakly separative. -/
theorem IsLeftZeroSemigroup.isWeaklySeparative {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) : IsWeaklySeparative S :=
  IsBand.isWeaklySeparative (IsLeftZeroSemigroup.isLeftRegularBand hS).isBand

/-- Every left-zero semigroup is right separative. -/
theorem IsLeftZeroSemigroup.isRightSeparative {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) : IsRightSeparative S :=
  fun a b ⟨h1, _⟩ ↦ by rwa [hS a a, hS b a] at h1

/-- No nontrivial left-zero semigroup is left separative. -/
theorem IsLeftZeroSemigroup.not_isLeftSeparative_of_nontrivial {S : Type*} [Semigroup S]
    [Nontrivial S] (hS : IsLeftZeroSemigroup S) : ¬ IsLeftSeparative S := fun hsep ↦
  let ⟨a, b, hab⟩ := exists_pair_ne S
  hab (hsep a b ⟨by rw [hS a a, hS a b], by rw [hS b b, hS b a]⟩)

/-- Every right-zero semigroup is weakly separative. -/
theorem IsRightZeroSemigroup.isWeaklySeparative {S : Type*} [Semigroup S]
    (hS : IsRightZeroSemigroup S) : IsWeaklySeparative S :=
  IsBand.isWeaklySeparative hS.isRectangularBand.isBand

/-- Every right-zero semigroup is left separative. -/
theorem IsRightZeroSemigroup.isLeftSeparative {S : Type*} [Semigroup S]
    (hS : IsRightZeroSemigroup S) : IsLeftSeparative S :=
  fun a b ⟨h1, _⟩ ↦ by rwa [hS a a, hS a b] at h1

/-- No nontrivial right-zero semigroup is right separative. -/
theorem IsRightZeroSemigroup.not_isRightSeparative_of_nontrivial {S : Type*} [Semigroup S]
    [Nontrivial S] (hS : IsRightZeroSemigroup S) : ¬ IsRightSeparative S := fun hsep ↦
  let ⟨a, b, hab⟩ := exists_pair_ne S
  hab (hsep a b ⟨by rw [hS a a, hS b a], by rw [hS b b, hS a b]⟩)

end TauSigmaAndSeparativity

/-! ### 6. Concrete `[Nontrivial]` Positive, Negative, and Sharpness Examples -/

section Examples

private structure Fin4RWC where
  val : Fin 4
  deriving DecidableEq

private instance : Nontrivial Fin4RWC :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

private instance : Semigroup Fin4RWC where
  mul a b := ⟨if a.val = 1 ∧ b.val = 2 then 3 else 0⟩
  mul_assoc a b c := by
    apply congrArg Fin4RWC.mk
    change (if (if a.val = 1 ∧ b.val = 2 then (3 : Fin 4) else 0) = 1 ∧ c.val = 2 then 3 else 0) =
      if a.val = 1 ∧ (if b.val = 1 ∧ c.val = 2 then (3 : Fin 4) else 0) = 2 then 3 else 0
    split_ifs <;> simp_all

private structure BrandtFive where
  val : Option (Bool × Bool)
  deriving DecidableEq

private instance : Nontrivial BrandtFive :=
  ⟨⟨⟨none⟩, ⟨some (true, true)⟩, fun h ↦ by cases h⟩⟩

private def brandtMul : Option (Bool × Bool) → Option (Bool × Bool) → Option (Bool × Bool)
  | some (i, j), some (k, l) => if j = k then some (i, l) else none
  | _, _ => none

private instance : Semigroup BrandtFive where
  mul a b := ⟨brandtMul a.val b.val⟩
  mul_assoc a b c := by
    apply congrArg BrandtFive.mk
    change brandtMul (brandtMul a.val b.val) c.val = brandtMul a.val (brandtMul b.val c.val)
    rcases a with ⟨_ | p⟩ <;> rcases b with ⟨_ | q⟩ <;> rcases c with ⟨_ | r⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [brandtMul]; split_ifs <;> rfl
    · simp only [brandtMul]; split_ifs <;> simp_all

/- Concrete `[Nontrivial]` examples separating semilattices, left-zero semigroups, proper left
regular bands, $\mathcal{L}$-commutative, right weakly commutative, Putcha, archimedean, and
semilattice-indecomposable semigroups (including the $5$-element Brandt sharpness example for
Putcha's theorem). -/
example :
    (IsLeftRegularBand (InfSemigroup Bool × LeftZeroSemigroup Bool) ∧
        Nontrivial (InfSemigroup Bool × LeftZeroSemigroup Bool) ∧
        ¬ IsSemilattice (InfSemigroup Bool × LeftZeroSemigroup Bool) ∧
        ¬ IsLeftZeroSemigroup (InfSemigroup Bool × LeftZeroSemigroup Bool)) ∧
      (IsLeftZeroSemigroup (LeftZeroSemigroup Bool) ∧
        IsLCommutative (LeftZeroSemigroup Bool) ∧
        IsArchimedean (LeftZeroSemigroup Bool) ∧
        IsSemilatticeIndecomposable (LeftZeroSemigroup Bool)) ∧
      (IsPutcha (RightZeroSemigroup Bool) ∧
        ¬ IsRightWeaklyCommutative (RightZeroSemigroup Bool) ∧
        ¬ IsLCommutative (RightZeroSemigroup Bool)) ∧
      (∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧
        IsRightWeaklyCommutative S ∧ ¬ IsLCommutative S) ∧
      (∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧
        IsSemilatticeIndecomposable S ∧ ¬ IsArchimedean S ∧ ¬ IsPutcha S) := by
  have hLRB : IsLeftRegularBand (InfSemigroup Bool × LeftZeroSemigroup Bool) :=
    IsLeftRegularBand.prod
      (IsSemilattice.isLeftRegularBand (InfSemigroup.isSemilattice Bool))
      (IsLeftZeroSemigroup.isLeftRegularBand (LeftZeroSemigroup.isLeftZeroSemigroup Bool))
  have hLZ := LeftZeroSemigroup.isLeftZeroSemigroup Bool
  have hRZ := RightZeroSemigroup.isRightZeroSemigroup Bool
  refine ⟨⟨hLRB, inferInstance, fun hS ↦ ?_, fun hL ↦ ?_⟩,
    ⟨hLZ, IsLeftZeroSemigroup.isLCommutative hLZ,
      fun a b ↦ ⟨1, a, a, by rw [ppow_one, hLZ a b, hLZ a a]⟩,
      IsLeftZeroSemigroup.isSemilatticeIndecomposable hLZ⟩,
    ⟨fun a b _ ↦ ⟨1, 1, a, by rw [ppow_one, one_mul, ← WithOne.coe_mul, hRZ b b, hRZ b a]⟩,
      fun hRWC ↦ ?_, fun hLC ↦ ?_⟩,
    ⟨Fin4RWC, inferInstance, inferInstance, ?_, ?_⟩,
    ⟨BrandtFive, inferInstance, inferInstance, ?_, ?_, ?_⟩⟩
  · exact Bool.false_ne_true (congrArg (fun p : InfSemigroup Bool × LeftZeroSemigroup Bool ↦
      p.2.val) (hS.mul_comm (⟨true⟩, ⟨true⟩) (⟨true⟩, ⟨false⟩))).symm
  · exact Bool.false_ne_true (congrArg (fun p : InfSemigroup Bool × LeftZeroSemigroup Bool ↦
      p.1.val) (hL (⟨true⟩, ⟨true⟩) (⟨false⟩, ⟨true⟩)))
  · obtain ⟨x, n, hn⟩ := hRWC (⟨true⟩ : RightZeroSemigroup Bool) ⟨false⟩
    have hpow : ∀ k : ℕ+, ppow (⟨false⟩ : RightZeroSemigroup Bool) k = ⟨false⟩ :=
      fun k ↦ IsIdempotentElem.ppow_eq (hRZ ⟨false⟩ ⟨false⟩) k
    rw [hRZ ⟨true⟩ ⟨false⟩, hpow n, hRZ x ⟨true⟩] at hn
    exact Bool.false_ne_true (congrArg RightZeroSemigroup.val hn)
  · obtain ⟨u, hu⟩ := hLC (⟨true⟩ : RightZeroSemigroup Bool) ⟨false⟩
    rw [hRZ ⟨true⟩ ⟨false⟩, hRZ ⟨false⟩ ⟨true⟩] at hu
    cases u with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hu
      exact Bool.false_ne_true (congrArg RightZeroSemigroup.val hu)
    | coe s =>
      rw [← WithOne.coe_mul, hRZ s ⟨true⟩, WithOne.coe_inj] at hu
      exact Bool.false_ne_true (congrArg RightZeroSemigroup.val hu)
  · intro a b
    refine ⟨(⟨0⟩ : Fin4RWC), 1 + 1 + 1, ?_⟩
    apply congrArg Fin4RWC.mk
    change (if (if (if a.val = 1 ∧ b.val = 2 then (3 : Fin 4) else 0) = 1 ∧
        (if a.val = 1 ∧ b.val = 2 then (3 : Fin 4) else 0) = 2 then (3 : Fin 4) else 0) = 1 ∧
        (if a.val = 1 ∧ b.val = 2 then (3 : Fin 4) else 0) = 2 then (3 : Fin 4) else 0) =
      if (0 : Fin 4) = 1 ∧ a.val = 2 then 3 else 0
    split_ifs <;> simp_all
  · intro hLC
    obtain ⟨u, hu⟩ := hLC ⟨1⟩ ⟨2⟩
    have h12 : (⟨1⟩ : Fin4RWC) * ⟨2⟩ = ⟨3⟩ := rfl
    have h21 : (⟨2⟩ : Fin4RWC) * ⟨1⟩ = ⟨0⟩ := rfl
    rw [h12, h21] at hu
    cases u with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hu
      exact absurd (congrArg Fin4RWC.val hu) (by decide)
    | coe s =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have hs0 : s * (⟨0⟩ : Fin4RWC) = ⟨0⟩ := by
        apply congrArg Fin4RWC.mk
        change (if s.val = 1 ∧ (0 : Fin 4) = 2 then (3 : Fin 4) else 0) = 0
        split_ifs with h
        · exact absurd h.2 (by decide)
        · rfl
      rw [hs0] at hu
      exact absurd (congrArg Fin4RWC.val hu) (by decide)
  · intro c hc
    let eTF : BrandtFive := ⟨some (true, false)⟩
    let eFT : BrandtFive := ⟨some (false, true)⟩
    let z : BrandtFive := ⟨none⟩
    have htf : c z eTF := hc.mul_self eTF
    have hft : c z eFT := hc.mul_self eFT
    have hall : ∀ x : BrandtFive, c z x := fun x ↦ by
      rcases x with ⟨_ | ⟨i, j⟩⟩
      · exact c.refl z
      · cases i <;> cases j
        · exact c.mul hft htf
        · exact hft
        · exact htf
        · exact c.mul htf hft
    exact top_le_iff.mp fun x y _ ↦ c.trans (c.symm (hall x)) (hall y)
  · intro harch
    obtain ⟨n, x, y, hn⟩ := harch ⟨some (true, true)⟩ ⟨none⟩
    have hpow : ppow (⟨some (true, true)⟩ : BrandtFive) n = ⟨some (true, true)⟩ :=
      IsIdempotentElem.ppow_eq (show IsIdempotentElem (⟨some (true, true)⟩ : BrandtFive) from rfl) n
    have hzero : x * (⟨none⟩ : BrandtFive) * y = ⟨none⟩ := by
      apply congrArg BrandtFive.mk
      change brandtMul (brandtMul x.val none) y.val = none
      cases x.val <;> rfl
    rw [hpow, hzero] at hn
    exact Option.some_ne_none _ (congrArg BrandtFive.val hn)
  · intro hputcha
    have hle : GreenJLE (⟨some (true, true)⟩ : BrandtFive) ⟨some (true, false)⟩ :=
      ⟨1, ((⟨some (false, true)⟩ : BrandtFive) : WithOne BrandtFive), rfl⟩
    obtain ⟨m, u, v, hmv⟩ := hputcha ⟨some (true, true)⟩ ⟨some (true, false)⟩ hle
    have hpow : ppow (⟨some (true, true)⟩ : BrandtFive) m = ⟨some (true, true)⟩ :=
      IsIdempotentElem.ppow_eq (show IsIdempotentElem (⟨some (true, true)⟩ : BrandtFive) from rfl) m
    have hsq : (⟨some (true, false)⟩ : BrandtFive) * ⟨some (true, false)⟩ = ⟨none⟩ := rfl
    rw [hpow, hsq] at hmv
    let z : WithOne BrandtFive := WithOne.coe ⟨none⟩
    have hnoneL : ∀ w : WithOne BrandtFive, w * z = z := fun w ↦
      WithOne.cases_on w (one_mul _) fun s ↦ by
        change WithOne.coe s * WithOne.coe (⟨none⟩ : BrandtFive) =
          WithOne.coe (⟨none⟩ : BrandtFive)
        rw [← WithOne.coe_mul]
        apply congrArg WithOne.coe
        apply congrArg BrandtFive.mk
        cases s.val <;> rfl
    have hnoneR : ∀ w : WithOne BrandtFive, z * w = z := fun w ↦
      WithOne.cases_on w (mul_one _) fun s ↦ by
        change WithOne.coe (⟨none⟩ : BrandtFive) * WithOne.coe s =
          WithOne.coe (⟨none⟩ : BrandtFive)
        rw [← WithOne.coe_mul]
        rfl
    change u * z * v = WithOne.coe (⟨some (true, true)⟩ : BrandtFive) at hmv
    rw [hnoneL u, hnoneR v] at hmv
    exact Option.some_ne_none _ (congrArg BrandtFive.val (WithOne.coe_inj.mp hmv)).symm

/- Concrete `[Nontrivial]` separation examples for left separativity, right separativity, weak
separativity, and $\tau_S / \sigma_S$ across `InfSemigroup Bool`, `LeftZeroSemigroup Bool`,
`RightZeroSemigroup Bool`, `LeftZeroSemigroup Bool × RightZeroSemigroup Bool`, and
`FinMonogenic 2 1`. -/
example :
    (IsLeftSeparative (InfSemigroup Bool) ∧ IsRightSeparative (InfSemigroup Bool) ∧
        IsWeaklySeparative (InfSemigroup Bool)) ∧
      (IsRightSeparative (LeftZeroSemigroup Bool) ∧
        IsWeaklySeparative (LeftZeroSemigroup Bool) ∧
        ¬ IsLeftSeparative (LeftZeroSemigroup Bool) ∧
        tauRel (⟨true⟩ : LeftZeroSemigroup Bool) ⟨false⟩ ∧
        ¬ sigmaRel (⟨true⟩ : LeftZeroSemigroup Bool) ⟨false⟩) ∧
      (IsLeftSeparative (RightZeroSemigroup Bool) ∧
        IsWeaklySeparative (RightZeroSemigroup Bool) ∧
        ¬ IsRightSeparative (RightZeroSemigroup Bool) ∧
        sigmaRel (⟨true⟩ : RightZeroSemigroup Bool) ⟨false⟩ ∧
        ¬ tauRel (⟨true⟩ : RightZeroSemigroup Bool) ⟨false⟩) ∧
      (IsWeaklySeparative (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) ∧
        ¬ IsLeftSeparative (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) ∧
        ¬ IsRightSeparative (LeftZeroSemigroup Bool × RightZeroSemigroup Bool)) ∧
      (Nontrivial (FinMonogenic 2 1) ∧ ¬ IsWeaklySeparative (FinMonogenic 2 1)) := by
  have hLZ := LeftZeroSemigroup.isLeftZeroSemigroup Bool
  have hRZ := RightZeroSemigroup.isRightZeroSemigroup Bool
  have hInfL : IsLeftSeparative (InfSemigroup Bool) := fun a b ⟨h1, h2⟩ ↦ by
    rw [a.isIdempotentElem.eq] at h1
    rw [b.isIdempotentElem.eq] at h2
    exact h1.trans ((mul_comm a b).trans h2.symm)
  have hInfR : IsRightSeparative (InfSemigroup Bool) := fun a b ⟨h1, h2⟩ ↦ by
    rw [a.isIdempotentElem.eq] at h1
    rw [b.isIdempotentElem.eq] at h2
    exact h1.trans ((mul_comm b a).trans h2.symm)
  refine ⟨⟨hInfL, hInfR, hInfL.isWeaklySeparative⟩,
    ⟨IsLeftZeroSemigroup.isRightSeparative hLZ,
      IsLeftZeroSemigroup.isWeaklySeparative hLZ,
      IsLeftZeroSemigroup.not_isLeftSeparative_of_nontrivial hLZ,
      ⟨1, rfl, rfl⟩, fun ⟨n, h1, _⟩ ↦ ?_⟩,
    ⟨IsRightZeroSemigroup.isLeftSeparative hRZ,
      IsRightZeroSemigroup.isWeaklySeparative hRZ,
      IsRightZeroSemigroup.not_isRightSeparative_of_nontrivial hRZ,
      ⟨1, rfl, rfl⟩, fun ⟨n, h1, _⟩ ↦ ?_⟩,
    ⟨IsBand.isWeaklySeparative (isRectangularBand_prod hLZ hRZ).isBand,
      fun hL ↦ ?_, fun hR ↦ ?_⟩,
    ⟨nontrivial_finMonogenic_two_one, fun hW ↦ ?_⟩⟩
  · have hpow : ∀ k : ℕ+, ppow (⟨true⟩ : LeftZeroSemigroup Bool) k = ⟨true⟩ :=
      fun k ↦ IsIdempotentElem.ppow_eq (hLZ ⟨true⟩ ⟨true⟩) k
    rw [hpow n, hpow (n + 1), hLZ ⟨false⟩ ⟨true⟩] at h1
    exact Bool.false_ne_true (congrArg LeftZeroSemigroup.val h1)
  · have hpow : ∀ k : ℕ+, ppow (⟨true⟩ : RightZeroSemigroup Bool) k = ⟨true⟩ :=
      fun k ↦ IsIdempotentElem.ppow_eq (hRZ ⟨true⟩ ⟨true⟩) k
    rw [hpow n, hpow (n + 1), hRZ ⟨true⟩ ⟨false⟩] at h1
    exact Bool.false_ne_true (congrArg RightZeroSemigroup.val h1)
  · exact Bool.false_ne_true (congrArg (fun p : LeftZeroSemigroup Bool ×
      RightZeroSemigroup Bool ↦ p.1.val) (hL (⟨true⟩, ⟨true⟩) (⟨false⟩, ⟨true⟩) ⟨rfl, rfl⟩)).symm
  · exact Bool.false_ne_true (congrArg (fun p : LeftZeroSemigroup Bool ×
      RightZeroSemigroup Bool ↦ p.2.val) (hR (⟨true⟩, ⟨true⟩) (⟨true⟩, ⟨false⟩) ⟨rfl, rfl⟩)).symm
  · have _ : Nontrivial (FinMonogenic 2 1) := nontrivial_finMonogenic_two_one
    obtain ⟨_, hz⟩ := isNullSemigroup_finMonogenic_two_one
    obtain ⟨a, b, hab⟩ := exists_pair_ne (FinMonogenic 2 1)
    exact hab (hW a b ⟨(hz a a).trans (hz a b).symm, (hz a b).trans (hz b b).symm⟩)

end Examples

end Semigroup

end PaperLib
