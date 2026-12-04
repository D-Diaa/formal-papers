module

public import PaperLib.GroupTheory.Semigroup.LeftEhresmann

/-!
# $*$-Left Ehresmann Monoids and Right Adequacy from Unique $T$-Normal Forms

This module develops the theory of $*$-left Ehresmann semigroups and monoids: biunary algebras
$(M, \cdot, +, *)$ that are left Ehresmann with respect to $+$ and satisfy the right-star
identities with respect to $*$ together with the projection compatibility laws $(x^*)^+ = x^*$ and
$(x^+)^* = x^+$.

## Main declarations

- `PaperLib.Semigroup.StarLeftEhresmannSemigroup`, `PaperLib.Semigroup.StarLeftEhresmannMonoid`,
  `PaperLib.Semigroup.StarLeftEhresmannSemigroup.ofInjective`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.ofInjective`,
  `PaperLib.Semigroup.EhresmannSemigroup.toStarLeftEhresmannSemigroup`,
  `PaperLib.Semigroup.EhresmannMonoid.toStarLeftEhresmannMonoid`: typeclasses, injective pullbacks,
  and instances from two-sided Ehresmann algebras.
- `PaperLib.Semigroup.RightStarIdentities`, `PaperLib.Semigroup.rightStarIdentities_iff`,
  `PaperLib.Semigroup.rightStarIdentities_of_least_right_id`: characterization of the four
  right-star identities in terms of a commutative submonoid of idempotents giving least right
  identities.
- `PaperLib.Semigroup.StarLeftEhresmannMonoid.range_rproj_eq_projections`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.rprojProj`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.mul_eq_self_iff_rprojProj_le`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.rprojProj_mul_le_right`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.rprojProj_mul_rproj_eq_of_le`: projection semilattice
  API.
- `PaperLib.Semigroup.StarLeftEhresmannMonoid.sigmaCon_rproj`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.instStarLeftEhresmannMonoidSigmaQuotient`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.rproj_quotient_eq_one`,
  `PaperLib.Semigroup.StarLeftEhresmannSemigroup.ofBiunarySubsemigroup`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.monoidOfBiunarySubsemigroup`,
  `PaperLib.Semigroup.StarLeftEhresmannMonoid.ofBiunarySubsemigroup`: $\sigma$-quotient and biunary
  subsemigroup constructions (including local identity elements).
- `PaperLib.Semigroup.LeftEhresmannMonoid.TNormalForm.rproj`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsUniqueTNormalForm.rproj`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsUniqueTNormalForm.rightAdequate`: every left Ehresmann
  monoid with uniqueness of $T$-normal forms carries a canonical $*$-left Ehresmann monoid
  structure.

## References

- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Left adequate and left Ehresmann monoids*,
  Internat. J. Algebra Comput. (2011).
- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Left adequate and left Ehresmann
  monoids II*, J. Algebra (2011).
- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Ehresmann monoids*, J. Algebra (2015).
- G. M. S. Gomes and V. Gould, *Fundamental Ehresmann semigroups*, Semigroup Forum (2001).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

namespace PaperLib
namespace Semigroup

/-! ### 1. $*$-Left Ehresmann Typeclasses, Pullbacks, and Ehresmann Instances -/

/-- A $*$-left Ehresmann semigroup $(S, \cdot, +, *)$: a left Ehresmann semigroup equipped with
a right projection $x \mapsto x^*$ satisfying the four right-star identities and the compatibility
laws $(x^*)^+ = x^*$ and $(x^+)^* = x^+$. -/
class StarLeftEhresmannSemigroup (S : Type*) [Semigroup S] extends
    LeftEhresmannSemigroup S, RightProj S where
  mul_rproj_self (x : S) : x * rproj x = x
  rproj_rproj (x : S) : rproj (rproj x) = rproj x
  rproj_comm (x y : S) : rproj x * rproj y = rproj y * rproj x
  mul_rproj_rproj_right (x y : S) : rproj (x * rproj y) * rproj y = rproj (x * rproj y)
  lproj_rproj (x : S) : lproj (rproj x) = rproj x
  rproj_lproj (x : S) : rproj (lproj x) = lproj x

/-- A $*$-left Ehresmann monoid $(M, \cdot, 1, +, *)$. -/
class StarLeftEhresmannMonoid (M : Type*) [Monoid M] extends
    LeftEhresmannMonoid M, StarLeftEhresmannSemigroup M

/-- Pull back `StarLeftEhresmannSemigroup` along an injective semigroup homomorphism preserving
both `lproj` and `rproj`. -/
@[expose, instance_reducible]
def StarLeftEhresmannSemigroup.ofInjective {S T : Type*} [Semigroup S] [LeftProj S] [RightProj S]
    [Semigroup T] [StarLeftEhresmannSemigroup T] (f : S →ₙ* T) (hf : Function.Injective f)
    (hl : ∀ x : S, f (lproj x) = lproj (f x)) (hr : ∀ x : S, f (rproj x) = rproj (f x)) :
    StarLeftEhresmannSemigroup S :=
  let hL := LeftEhresmannSemigroup.ofInjective f hf hl
  { lproj_mul_self := hL.lproj_mul_self
    lproj_mul_lproj := hL.lproj_mul_lproj
    lproj_comm := hL.lproj_comm
    lproj_mul := hL.lproj_mul
    mul_rproj_self x := hf <| by rw [map_mul, hr, StarLeftEhresmannSemigroup.mul_rproj_self]
    rproj_rproj x := hf <| by rw [hr, hr, StarLeftEhresmannSemigroup.rproj_rproj]
    rproj_comm x y := hf <| by
      rw [map_mul, map_mul, hr, hr, StarLeftEhresmannSemigroup.rproj_comm]
    mul_rproj_rproj_right x y := hf <| by
      rw [map_mul, hr, map_mul, hr, StarLeftEhresmannSemigroup.mul_rproj_rproj_right]
    lproj_rproj x := hf <| by rw [hl, hr, StarLeftEhresmannSemigroup.lproj_rproj]
    rproj_lproj x := hf <| by rw [hr, hl, StarLeftEhresmannSemigroup.rproj_lproj] }

/-- Pull back `StarLeftEhresmannMonoid` along an injective monoid homomorphism preserving both
`lproj` and `rproj`. -/
@[expose, instance_reducible]
def StarLeftEhresmannMonoid.ofInjective {M N : Type*} [Monoid M] [LeftProj M] [RightProj M]
    [Monoid N] [StarLeftEhresmannMonoid N] (f : M →* N) (hf : Function.Injective f)
    (hl : ∀ x : M, f (lproj x) = lproj (f x)) (hr : ∀ x : M, f (rproj x) = rproj (f x)) :
    StarLeftEhresmannMonoid M :=
  let hL := LeftEhresmannMonoid.ofInjective f hf hl
  let hS := StarLeftEhresmannSemigroup.ofInjective f.toMulHom hf hl hr
  { lproj_mul_self := hL.lproj_mul_self
    lproj_mul_lproj := hL.lproj_mul_lproj
    lproj_comm := hL.lproj_comm
    lproj_mul := hL.lproj_mul
    mul_rproj_self := hS.mul_rproj_self
    rproj_rproj := hS.rproj_rproj
    rproj_comm := hS.rproj_comm
    mul_rproj_rproj_right := hS.mul_rproj_rproj_right
    lproj_rproj := hS.lproj_rproj
    rproj_lproj := hS.rproj_lproj }

/-- Every two-sided Ehresmann semigroup is canonically a $*$-left Ehresmann semigroup. -/
instance EhresmannSemigroup.toStarLeftEhresmannSemigroup (S : Type*) [Semigroup S]
    [EhresmannSemigroup S] : StarLeftEhresmannSemigroup S where
  mul_rproj_self := mul_rproj_self
  rproj_rproj := rproj_rproj
  rproj_comm := rproj_comm
  mul_rproj_rproj_right x y := by rw [rproj_mul_rproj_right, mul_assoc, rproj_mul_rproj_self]
  lproj_rproj := EhresmannSemigroup.lproj_rproj
  rproj_lproj := EhresmannSemigroup.rproj_lproj

/-- Every two-sided Ehresmann monoid is canonically a $*$-left Ehresmann monoid. -/
instance EhresmannMonoid.toStarLeftEhresmannMonoid (M : Type*) [Monoid M] [EhresmannMonoid M] :
    StarLeftEhresmannMonoid M where

/-! ### 2. Semigroup API, `RightStarIdentities`, and Monoid API -/

namespace StarLeftEhresmannSemigroup
section Basic
variable {S : Type*} [Semigroup S] [StarLeftEhresmannSemigroup S]

attribute [simp, grind =] mul_rproj_self rproj_rproj mul_rproj_rproj_right lproj_rproj rproj_lproj

@[simp, grind =] theorem rproj_mul_rproj_self (x : S) : rproj x * rproj x = rproj x := by
  conv_lhs => arg 2; rw [← rproj_rproj x]
  exact mul_rproj_self (rproj x)

theorem rproj_isIdempotentElem (x : S) : IsIdempotentElem (rproj x) :=
  rproj_mul_rproj_self x

@[simp, grind =] theorem rproj_mul_rproj (x y : S) :
    rproj (rproj x * rproj y) = rproj x * rproj y := by
  calc rproj (rproj x * rproj y)
      = rproj (lproj (rproj x) * lproj (rproj y)) := by rw [lproj_rproj, lproj_rproj]
    _ = rproj (lproj (lproj (rproj x) * lproj (rproj y))) := by rw [lproj_mul_lproj]
    _ = lproj (lproj (rproj x) * lproj (rproj y)) := rproj_lproj _
    _ = rproj x * rproj y := by rw [lproj_mul_lproj, lproj_rproj, lproj_rproj]

end Basic
end StarLeftEhresmannSemigroup

/-- The four right-star identities on a monoid with right projection `rproj`:
$x x^* = x$, $(x^*)^* = x^*$, $x^* y^* = y^* x^*$, and $(x y^*)^* y^* = (x y^*)^*$. -/
@[expose]
def RightStarIdentities (M : Type*) [Monoid M] [RightProj M] : Prop :=
  (∀ x : M, x * rproj x = x) ∧
  (∀ x : M, rproj (rproj x) = rproj x) ∧
  (∀ x y : M, rproj x * rproj y = rproj y * rproj x) ∧
  (∀ x y : M, rproj (x * rproj y) * rproj y = rproj (x * rproj y))

lemma rightStarIdentities_def (M : Type*) [Monoid M] [RightProj M] :
    RightStarIdentities M =
      ((∀ x : M, x * rproj x = x) ∧
      (∀ x : M, rproj (rproj x) = rproj x) ∧
      (∀ x y : M, rproj x * rproj y = rproj y * rproj x) ∧
      (∀ x y : M, rproj (x * rproj y) * rproj y = rproj (x * rproj y))) := rfl

theorem rightStarIdentities_iff_identities (M : Type*) [Monoid M] [RightProj M] :
    RightStarIdentities M ↔
      (∀ x : M, x * rproj x = x) ∧
      (∀ x : M, rproj (rproj x) = rproj x) ∧
      (∀ x y : M, rproj x * rproj y = rproj y * rproj x) ∧
      (∀ x y : M, rproj (x * rproj y) * rproj y = rproj (x * rproj y)) := Iff.rfl

private theorem rproj_mul_rproj_of_rightStar {M : Type*} [Monoid M] [RightProj M]
    (h : RightStarIdentities M) (a b : M) : rproj a * rproj b = rproj (rproj a * rproj b) := by
  obtain ⟨h1, _, h3, h4⟩ := h
  calc rproj a * rproj b
      = (rproj a * rproj b) * rproj (rproj a * rproj b) := (h1 _).symm
    _ = rproj a * (rproj b * rproj (rproj a * rproj b)) := mul_assoc _ _ _
    _ = rproj a * (rproj (rproj a * rproj b) * rproj b) := by rw [h3 b]
    _ = rproj a * rproj (rproj a * rproj b) := by rw [h4]
    _ = rproj (rproj a * rproj b) * rproj a := h3 _ _
    _ = rproj (rproj b * rproj a) * rproj a := by rw [h3 a b]
    _ = rproj (rproj b * rproj a) := h4 _ _
    _ = rproj (rproj a * rproj b) := by rw [h3 b a]

/-- Sufficient criterion for `RightStarIdentities M` when `rproj` takes idempotent commuting
values giving the least right identity from `Set.range rproj` for every element. -/
theorem rightStarIdentities_of_least_right_id {M : Type*} [Monoid M] [RightProj M]
    (hidem : ∀ a : M, rproj a * rproj a = rproj a)
    (hcomm : ∀ a b : M, rproj a * rproj b = rproj b * rproj a)
    (hrself : ∀ a : M, a * rproj a = a)
    (hleast : ∀ a : M, ∀ f ∈ Set.range (rproj (M := M)), a * f = a → rproj a * f = rproj a) :
    RightStarIdentities M := by
  refine ⟨hrself, fun x ↦ ?_, hcomm, fun x y ↦ ?_⟩
  · have hl : rproj (rproj x) * rproj x = rproj (rproj x) :=
      hleast (rproj x) (rproj x) ⟨x, rfl⟩ (hidem x)
    calc rproj (rproj x) = rproj (rproj x) * rproj x := hl.symm
      _ = rproj x * rproj (rproj x) := hcomm _ _
      _ = rproj x := hrself (rproj x)
  · refine hleast (x * rproj y) (rproj y) ⟨y, rfl⟩ ?_
    rw [mul_assoc, hidem y]

/-- Characterization of the four right-star identities in a monoid: they hold if and only if
`Set.range rproj` is a commutative submonoid of idempotents and `rproj a` is the least right
identity of `a` from `Set.range rproj` for every `a`. -/
theorem rightStarIdentities_iff (M : Type*) [Monoid M] [RightProj M] :
    RightStarIdentities M ↔
      (1 : M) ∈ Set.range (rproj (M := M)) ∧
      (∀ a b : M, rproj a * rproj b ∈ Set.range (rproj (M := M))) ∧
      (∀ a : M, rproj a * rproj a = rproj a) ∧
      (∀ a b : M, rproj a * rproj b = rproj b * rproj a) ∧
      (∀ a : M, a * rproj a = a) ∧
      (∀ a : M, ∀ f ∈ Set.range (rproj (M := M)), a * f = a → rproj a * f = rproj a) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hidem, hcomm, hrself, hleast⟩ ↦
    rightStarIdentities_of_least_right_id hidem hcomm hrself hleast⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨1, by simpa only [one_mul] using h1 1⟩,
    fun a b ↦ ⟨rproj a * rproj b, (rproj_mul_rproj_of_rightStar ⟨h1, h2, h3, h4⟩ a b).symm⟩,
    fun a ↦ ?_, h3, h1, ?_⟩
  · conv_lhs => arg 2; rw [← h2 a]
    exact h1 (rproj a)
  · rintro a f ⟨y, rfl⟩ haf
    calc rproj a * rproj y = rproj (a * rproj y) * rproj y := by rw [haf]
      _ = rproj (a * rproj y) := h4 a y
      _ = rproj a := by rw [haf]

namespace StarLeftEhresmannMonoid
section Basic
variable {M : Type*} [Monoid M] [StarLeftEhresmannMonoid M]

@[grind =] theorem rproj_one : rproj (1 : M) = 1 := by
  simpa only [one_mul] using StarLeftEhresmannSemigroup.mul_rproj_self (1 : M)

theorem rightStarIdentities : RightStarIdentities M :=
  ⟨StarLeftEhresmannSemigroup.mul_rproj_self, StarLeftEhresmannSemigroup.rproj_rproj,
    StarLeftEhresmannSemigroup.rproj_comm, StarLeftEhresmannSemigroup.mul_rproj_rproj_right⟩

theorem rproj_mem_projections (a : M) : rproj a ∈ LeftEhresmannMonoid.projections M :=
  ⟨rproj a, StarLeftEhresmannSemigroup.lproj_rproj a⟩

@[simp] theorem rproj_eq_self {e : M} (he : e ∈ LeftEhresmannMonoid.projections M) :
    rproj e = e := by
  obtain ⟨a, rfl⟩ := he
  exact StarLeftEhresmannSemigroup.rproj_lproj a

theorem mem_projections_iff_rproj_eq {e : M} :
    e ∈ LeftEhresmannMonoid.projections M ↔ rproj e = e :=
  ⟨rproj_eq_self, fun h ↦ h ▸ rproj_mem_projections e⟩

theorem range_rproj_eq_projections :
    Set.range (rproj (M := M)) = (LeftEhresmannMonoid.projections M : Set M) := by
  ext e
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ rproj_mem_projections a, fun he ↦ ⟨e, rproj_eq_self he⟩⟩

/-- The canonical map $a \mapsto a^*$ landing in `LeftEhresmannMonoid.Projection M`. -/
@[expose] def rprojProj (a : M) : LeftEhresmannMonoid.Projection M :=
  ⟨rproj a, rproj_mem_projections a⟩

lemma rprojProj_def (a : M) : rprojProj a = ⟨rproj a, rproj_mem_projections a⟩ := rfl

@[simp, norm_cast, grind =] theorem coe_rprojProj (a : M) :
    ((rprojProj a : LeftEhresmannMonoid.Projection M) : M) = rproj a := rfl

@[simp] theorem rprojProj_one : rprojProj (1 : M) = 1 :=
  LeftEhresmannMonoid.Projection.ext rproj_one

@[simp] theorem rprojProj_coe (e : LeftEhresmannMonoid.Projection M) : rprojProj (e : M) = e :=
  LeftEhresmannMonoid.Projection.ext (rproj_eq_self e.coe_mem)

/-- Characterization of projection right identities: $a e = a \iff a^* \le e$. -/
theorem mul_eq_self_iff_rprojProj_le {a : M} {e : LeftEhresmannMonoid.Projection M} :
    a * (e : M) = a ↔ rprojProj a ≤ e := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [LeftEhresmannMonoid.Projection.le_iff_coe_mul_eq, coe_rprojProj]
    calc rproj a * (e : M)
        = rproj (a * (e : M)) * rproj (e : M) := by rw [h, rproj_eq_self e.coe_mem]
      _ = rproj (a * rproj (e : M)) * rproj (e : M) := by rw [rproj_eq_self e.coe_mem]
      _ = rproj (a * rproj (e : M)) := StarLeftEhresmannSemigroup.mul_rproj_rproj_right a (e : M)
      _ = rproj a := by rw [rproj_eq_self e.coe_mem, h]
  · rw [LeftEhresmannMonoid.Projection.le_iff_coe_mul_eq, coe_rprojProj] at h
    calc a * (e : M) = (a * rproj a) * (e : M) := by rw [StarLeftEhresmannSemigroup.mul_rproj_self]
      _ = a * (rproj a * (e : M)) := mul_assoc _ _ _
      _ = a * rproj a := by rw [h]
      _ = a := StarLeftEhresmannSemigroup.mul_rproj_self a

theorem coe_mul_eq_of_rprojProj_le {a : M} {e : LeftEhresmannMonoid.Projection M}
    (h : rprojProj a ≤ e) : a * (e : M) = a :=
  mul_eq_self_iff_rprojProj_le.mpr h

theorem rprojProj_le_rprojProj_of_mul_eq {a b : M} (h : a * rproj b = a) :
    rprojProj a ≤ rprojProj b :=
  mul_eq_self_iff_rprojProj_le.mp h

theorem rprojProj_mul_le_right (a b : M) : rprojProj (a * b) ≤ rprojProj b :=
  mul_eq_self_iff_rprojProj_le.mp <| by
    rw [mul_assoc, coe_rprojProj, StarLeftEhresmannSemigroup.mul_rproj_self]

theorem rprojProj_mul_rproj_eq_of_le {a b : M} (h : rprojProj a ≤ rprojProj b) :
    rprojProj (a * rproj b) = rprojProj a := by
  rw [← coe_rprojProj b, coe_mul_eq_of_rprojProj_le h]

theorem rprojProj_mul_coe_eq_of_le {a : M} {e : LeftEhresmannMonoid.Projection M}
    (h : rprojProj a ≤ e) : rprojProj (a * (e : M)) = rprojProj a := by
  rw [coe_mul_eq_of_rprojProj_le h]

@[simp] theorem rprojProj_rproj_mul_rproj (a b : M) :
    rprojProj (rproj a * rproj b) = rprojProj a * rprojProj b :=
  LeftEhresmannMonoid.Projection.ext (StarLeftEhresmannSemigroup.rproj_mul_rproj a b)

end Basic

/-! ### 3. Congruence $\sigma$ Quotient and Biunary Subsemigroups -/

section Sigma
variable {M : Type*} [Monoid M] [StarLeftEhresmannMonoid M]

theorem sigmaCon_rproj_rproj (a b : M) :
    LeftEhresmannMonoid.sigmaCon M (rproj a) (rproj b) :=
  Monoid.mem_sigmaCon_of_mem (rproj_mem_projections a) (rproj_mem_projections b)

theorem sigmaCon_rproj {a b : M} :
    LeftEhresmannMonoid.sigmaCon M a b →
      LeftEhresmannMonoid.sigmaCon M (rproj a) (rproj b) :=
  fun _ ↦ sigmaCon_rproj_rproj a b

instance instRightProjSigmaQuotient : RightProj (LeftEhresmannMonoid.sigmaCon M).Quotient where
  rproj q := Quotient.liftOn' q
    (fun a ↦ ((rproj a : M) : (LeftEhresmannMonoid.sigmaCon M).Quotient))
    fun a b _ ↦ (Con.eq (LeftEhresmannMonoid.sigmaCon M)).mpr (sigmaCon_rproj_rproj a b)

@[simp, grind =] theorem rproj_quotient_mk (a : M) :
    rproj (a : (LeftEhresmannMonoid.sigmaCon M).Quotient) =
      ((rproj a : M) : (LeftEhresmannMonoid.sigmaCon M).Quotient) := rfl

instance instStarLeftEhresmannMonoidSigmaQuotient :
    StarLeftEhresmannMonoid (LeftEhresmannMonoid.sigmaCon M).Quotient where
  mul_rproj_self q := Con.induction_on q fun a ↦ by simp [← Con.coe_mul]
  rproj_rproj q := Con.induction_on q fun a ↦ by simp
  rproj_comm q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by
    simp [← Con.coe_mul, StarLeftEhresmannSemigroup.rproj_comm]
  mul_rproj_rproj_right q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by
    simp [← Con.coe_mul]
  lproj_rproj q := Con.induction_on q fun a ↦ by
    rw [rproj_quotient_mk, LeftEhresmannMonoid.lproj_quotient_mk,
      StarLeftEhresmannSemigroup.lproj_rproj]
  rproj_lproj q := Con.induction_on q fun a ↦ by
    rw [LeftEhresmannMonoid.lproj_quotient_mk, rproj_quotient_mk,
      StarLeftEhresmannSemigroup.rproj_lproj]

@[simp] theorem rproj_quotient_eq_one (q : (LeftEhresmannMonoid.sigmaCon M).Quotient) :
    rproj q = 1 := by
  induction q using Con.induction_on with
  | _ a =>
    rw [rproj_quotient_mk, ← Con.coe_one, Con.eq (LeftEhresmannMonoid.sigmaCon M)]
    exact LeftEhresmannMonoid.sigmaCon_mem_projections_one (rproj_mem_projections a)

end Sigma
end StarLeftEhresmannMonoid

namespace StarLeftEhresmannSemigroup

/-- A subsemigroup `S` of a $*$-left Ehresmann semigroup `M` closed under `lproj` and `rproj`
inherits a canonical `StarLeftEhresmannSemigroup` structure. -/
@[expose, instance_reducible]
def ofBiunarySubsemigroup {M : Type*} [Semigroup M] [StarLeftEhresmannSemigroup M]
    (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S) (hr : ∀ x ∈ S, rproj x ∈ S) :
    StarLeftEhresmannSemigroup S where
  lproj x := ⟨lproj x.1, hl x.1 x.2⟩
  rproj x := ⟨rproj x.1, hr x.1 x.2⟩
  lproj_mul_self x := Subtype.ext (lproj_mul_self x.1)
  lproj_mul_lproj x y := Subtype.ext (lproj_mul_lproj x.1 y.1)
  lproj_comm x y := Subtype.ext (lproj_comm x.1 y.1)
  lproj_mul x y := Subtype.ext (lproj_mul x.1 y.1)
  mul_rproj_self x := Subtype.ext (mul_rproj_self x.1)
  rproj_rproj x := Subtype.ext (rproj_rproj x.1)
  rproj_comm x y := Subtype.ext (rproj_comm x.1 y.1)
  mul_rproj_rproj_right x y := Subtype.ext (mul_rproj_rproj_right x.1 y.1)
  lproj_rproj x := Subtype.ext (lproj_rproj x.1)
  rproj_lproj x := Subtype.ext (rproj_lproj x.1)

@[simp] theorem coe_lproj_ofBiunarySubsemigroup {M : Type*} [Semigroup M]
    [StarLeftEhresmannSemigroup M] (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S)
    (hr : ∀ x ∈ S, rproj x ∈ S) (x : S) :
    ((@lproj S (ofBiunarySubsemigroup S hl hr).toLeftProj x : S) : M) = lproj (x : M) := rfl

@[simp] theorem coe_rproj_ofBiunarySubsemigroup {M : Type*} [Semigroup M]
    [StarLeftEhresmannSemigroup M] (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S)
    (hr : ∀ x ∈ S, rproj x ∈ S) (x : S) :
    ((@rproj S (ofBiunarySubsemigroup S hl hr).toRightProj x : S) : M) = rproj (x : M) := rfl

end StarLeftEhresmannSemigroup

namespace StarLeftEhresmannMonoid

/-- The canonical `Monoid` structure on a subsemigroup `S` of `M` possessing a two-sided
identity `u ∈ S`. -/
@[expose, instance_reducible]
def monoidOfBiunarySubsemigroup {M : Type*} [Semigroup M] (S : Subsemigroup M)
    (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x) (hmul_u : ∀ x ∈ S, x * u = x) :
    Monoid S where
  one := ⟨u, hu⟩
  one_mul x := Subtype.ext (hu_mul x.1 x.2)
  mul_one x := Subtype.ext (hmul_u x.1 x.2)

/-- A biunary subsemigroup `S` of a $*$-left Ehresmann monoid `M` possessing a two-sided identity
`u ∈ S` (not necessarily `1 : M`) carries a canonical `StarLeftEhresmannMonoid` structure with
identity `⟨u, hu⟩`. -/
@[expose, instance_reducible]
def ofBiunarySubsemigroup {M : Type*} [Monoid M] [StarLeftEhresmannMonoid M]
    (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S) (hr : ∀ x ∈ S, rproj x ∈ S)
    (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x) (hmul_u : ∀ x ∈ S, x * u = x) :
    @StarLeftEhresmannMonoid S (monoidOfBiunarySubsemigroup S u hu hu_mul hmul_u) :=
  let _ : Monoid S := monoidOfBiunarySubsemigroup S u hu hu_mul hmul_u
  let hS := StarLeftEhresmannSemigroup.ofBiunarySubsemigroup S hl hr
  { lproj := hS.lproj
    rproj := hS.rproj
    lproj_mul_self := hS.lproj_mul_self
    lproj_mul_lproj := hS.lproj_mul_lproj
    lproj_comm := hS.lproj_comm
    lproj_mul := hS.lproj_mul
    mul_rproj_self := hS.mul_rproj_self
    rproj_rproj := hS.rproj_rproj
    rproj_comm := hS.rproj_comm
    mul_rproj_rproj_right := hS.mul_rproj_rproj_right
    lproj_rproj := hS.lproj_rproj
    rproj_lproj := hS.rproj_lproj }

@[simp] theorem coe_one_ofBiunarySubsemigroup {M : Type*} [Semigroup M]
    (S : Subsemigroup M) (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x)
    (hmul_u : ∀ x ∈ S, x * u = x) :
    ((@One.one S
      (monoidOfBiunarySubsemigroup S u hu hu_mul hmul_u).toOne : S) : M) = u := rfl

@[simp] theorem coe_lproj_ofBiunarySubsemigroup {M : Type*} [Monoid M]
    [StarLeftEhresmannMonoid M] (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S)
    (hr : ∀ x ∈ S, rproj x ∈ S) (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x)
    (hmul_u : ∀ x ∈ S, x * u = x) (x : S) :
    ((@lproj S
      (ofBiunarySubsemigroup S hl hr u hu hu_mul hmul_u).toLeftProj x : S) : M) =
      lproj (x : M) := rfl

@[simp] theorem coe_rproj_ofBiunarySubsemigroup {M : Type*} [Monoid M]
    [StarLeftEhresmannMonoid M] (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S)
    (hr : ∀ x ∈ S, rproj x ∈ S) (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x)
    (hmul_u : ∀ x ∈ S, x * u = x) (x : S) :
    ((@rproj S
      (ofBiunarySubsemigroup S hl hr u hu hu_mul hmul_u).toRightProj x : S) : M) =
      rproj (x : M) := rfl

theorem mem_projections_ofBiunarySubsemigroup_iff {M : Type*} [Monoid M]
    [StarLeftEhresmannMonoid M] (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S)
    (hr : ∀ x ∈ S, rproj x ∈ S) (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x)
    (hmul_u : ∀ x ∈ S, x * u = x) (e : S) :
    e ∈ @LeftEhresmannMonoid.projections S (monoidOfBiunarySubsemigroup S u hu hu_mul hmul_u)
      (ofBiunarySubsemigroup S hl hr u hu hu_mul hmul_u).toLeftEhresmannMonoid ↔
      (e : M) ∈ LeftEhresmannMonoid.projections M := by
  let _ := monoidOfBiunarySubsemigroup S u hu hu_mul hmul_u
  let _ := ofBiunarySubsemigroup S hl hr u hu hu_mul hmul_u
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact LeftEhresmannMonoid.lproj_mem_projections (x : M)
  · intro he
    exact ⟨e, Subtype.ext (LeftEhresmannMonoid.lproj_eq_self he)⟩

theorem image_coe_projections_ofBiunarySubsemigroup {M : Type*} [Monoid M]
    [StarLeftEhresmannMonoid M] (S : Subsemigroup M) (hl : ∀ x ∈ S, lproj x ∈ S)
    (hr : ∀ x ∈ S, rproj x ∈ S) (u : M) (hu : u ∈ S) (hu_mul : ∀ x ∈ S, u * x = x)
    (hmul_u : ∀ x ∈ S, x * u = x) :
    Subtype.val '' (@LeftEhresmannMonoid.projections S
      (monoidOfBiunarySubsemigroup S u hu hu_mul hmul_u)
      (ofBiunarySubsemigroup S hl hr u hu hu_mul hmul_u).toLeftEhresmannMonoid : Set S) =
      (S : Set M) ∩ (LeftEhresmannMonoid.projections M : Set M) := by
  ext m
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.2, (mem_projections_ofBiunarySubsemigroup_iff S hl hr u hu hu_mul hmul_u e).mp he⟩
  · rintro ⟨hmS, hmE⟩
    exact ⟨⟨m, hmS⟩, (mem_projections_ofBiunarySubsemigroup_iff
      S hl hr u hu hu_mul hmul_u ⟨m, hmS⟩).mpr hmE, rfl⟩

end StarLeftEhresmannMonoid


/-! ### 4. Right Adequacy from Unique $T$-Normal Forms -/

namespace LeftEhresmannMonoid

namespace TNormalForm
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M] {T : Submonoid M}

/-- Canonical right projection read off from a $T$-normal form: the final projection $e_n$ when
`nf.tail` is nonempty with final $T$-component $1$, and $1$ otherwise. -/
@[expose] noncomputable def rproj (nf : TNormalForm M T) : M :=
  have := Classical.propDecidable (nf.tail = [])
  if hne : nf.tail = [] then 1
  else
    have := Classical.propDecidable ((nf.tail.getLast hne).2 = 1)
    if (nf.tail.getLast hne).2 = 1 then ((nf.tail.getLast hne).1 : M) else 1

lemma rproj_def (nf : TNormalForm M T) :
    nf.rproj =
      have := Classical.propDecidable (nf.tail = [])
      if hne : nf.tail = [] then 1
      else
        have := Classical.propDecidable ((nf.tail.getLast hne).2 = 1)
        if (nf.tail.getLast hne).2 = 1 then ((nf.tail.getLast hne).1 : M) else 1 := rfl

@[simp] theorem rproj_of_tail_eq_nil {nf : TNormalForm M T} (h : nf.tail = []) :
    nf.rproj = 1 := by
  classical
  dsimp only [rproj]; split_ifs; rfl

theorem rproj_of_getLast_snd_eq_one {nf : TNormalForm M T} (hne : nf.tail ≠ [])
    (ht : (nf.tail.getLast hne).2 = 1) : nf.rproj = ((nf.tail.getLast hne).1 : M) := by
  classical
  dsimp only [rproj]; split_ifs <;> first | rfl | contradiction

theorem rproj_of_getLast_snd_ne_one {nf : TNormalForm M T} (hne : nf.tail ≠ [])
    (ht : (nf.tail.getLast hne).2 ≠ 1) : nf.rproj = 1 := by
  classical
  dsimp only [rproj]; split_ifs <;> rfl

private lemma rproj_eq_of_tail_eq {nf₁ nf₂ : TNormalForm M T} (h : nf₁.tail = nf₂.tail) :
    nf₁.rproj = nf₂.rproj := by
  rcases nf₁ with ⟨h₁, t₁, a₁, b₁, c₁⟩
  rcases nf₂ with ⟨h₂, t₂, a₂, b₂, c₂⟩
  dsimp only at h; subst h; rfl

@[simp] theorem rproj_ofSubmonoid (t : T) : (ofSubmonoid (M := M) t).rproj = 1 :=
  rproj_of_tail_eq_nil rfl

@[simp] theorem rproj_single_one (t₀ : T) (e₁ : Projection M)
    (h : e₁ < proj ((1 : T) : M)) : (single t₀ e₁ 1 h).rproj = (e₁ : M) :=
  rproj_of_getLast_snd_eq_one (List.cons_ne_nil _ _) rfl

theorem rproj_single_ne_one (t₀ : T) (e₁ : Projection M) {t₁ : T} (ht₁ : t₁ ≠ 1)
    (h : e₁ < proj (t₁ : M)) : (single t₀ e₁ t₁ h).rproj = 1 :=
  rproj_of_getLast_snd_ne_one (List.cons_ne_nil _ _) ht₁

@[simp] theorem rproj_consT (t : T) (nf : TNormalForm M T) : (consT t nf).rproj = nf.rproj :=
  rproj_eq_of_tail_eq (tail_consT t nf)

theorem rproj_mem_projections (nf : TNormalForm M T) : nf.rproj ∈ projections M := by
  classical
  dsimp only [rproj]; split_ifs
  · exact (projections M).one_mem
  · exact (nf.tail.getLast _).1.coe_mem
  · exact (projections M).one_mem

end TNormalForm

namespace IsUniqueTNormalForm
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M] {T : Submonoid M}
  (hU : IsUniqueTNormalForm M T)

private lemma getLast_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁ = l₂) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst heq; rfl

/-- The canonical right projection on `M` induced by uniqueness of $T$-normal forms: for `a` in
normal form $t_0 e_1 t_1 \cdots e_n t_n$, returns $e_n$ if $n \ge 1$ and $t_n = 1$, and $1$
otherwise. -/
@[expose] noncomputable def rproj (a : M) : M :=
  (hU.normalForm a).rproj

lemma rproj_def (a : M) : hU.rproj a = (hU.normalForm a).rproj := rfl

theorem rproj_of_eval_eq {nf : TNormalForm M T} {a : M} (h : nf.eval = a) :
    hU.rproj a = nf.rproj := by
  rw [rproj_def, ← hU.eq_normalForm_of_eval_eq h]

theorem rproj_eq_one_of_tail_eq_nil {nf : TNormalForm M T} {a : M} (h : nf.eval = a)
    (htail : nf.tail = []) : hU.rproj a = 1 := by
  rw [hU.rproj_of_eval_eq h, TNormalForm.rproj_of_tail_eq_nil htail]

theorem rproj_eq_getLast_of_snd_eq_one {nf : TNormalForm M T} {a : M} (h : nf.eval = a)
    (hne : nf.tail ≠ []) (hsnd : (nf.tail.getLast hne).2 = 1) :
    hU.rproj a = ((nf.tail.getLast hne).1 : M) := by
  rw [hU.rproj_of_eval_eq h, TNormalForm.rproj_of_getLast_snd_eq_one hne hsnd]

theorem rproj_eq_one_of_snd_ne_one {nf : TNormalForm M T} {a : M} (h : nf.eval = a)
    (hne : nf.tail ≠ []) (hsnd : (nf.tail.getLast hne).2 ≠ 1) : hU.rproj a = 1 := by
  rw [hU.rproj_of_eval_eq h, TNormalForm.rproj_of_getLast_snd_ne_one hne hsnd]

@[simp] theorem rproj_coe_submonoid (t : T) : hU.rproj (t : M) = 1 := by
  rw [hU.rproj_of_eval_eq (TNormalForm.eval_ofSubmonoid t), TNormalForm.rproj_ofSubmonoid]

@[simp] theorem rproj_submonoid_mul_projection (t : T) (e : Projection M) :
    hU.rproj ((t : M) * (e : M)) = (e : M) := by
  classical
  by_cases he : e = 1
  · subst he; simp only [Projection.coe_one, mul_one, rproj_coe_submonoid]
  · have hlt : e < proj ((1 : T) : M) := by
      simpa only [Submonoid.coe_one, proj_one] using lt_of_le_of_ne e.le_one he
    have hev : (TNormalForm.single t e 1 hlt).eval = (t : M) * (e : M) := by
      simp only [TNormalForm.eval_single, Submonoid.coe_one, mul_one]
    rw [hU.rproj_of_eval_eq hev, TNormalForm.rproj_single_one]

@[simp] theorem rproj_coe_projection (e : Projection M) : hU.rproj (e : M) = (e : M) := by
  simpa only [Submonoid.coe_one, one_mul] using hU.rproj_submonoid_mul_projection 1 e

theorem rproj_mem_projections (a : M) : hU.rproj a ∈ projections M :=
  (hU.normalForm a).rproj_mem_projections

theorem mul_rproj_self (a : M) : a * hU.rproj a = a := by
  classical
  have ha : (hU.normalForm a).eval = a := hU.eval_normalForm a
  by_cases hne : (hU.normalForm a).tail = []
  · rw [hU.rproj_eq_one_of_tail_eq_nil ha hne, mul_one]
  · by_cases hsnd : ((hU.normalForm a).tail.getLast hne).2 = 1
    · rw [hU.rproj_eq_getLast_of_snd_eq_one ha hne hsnd]
      set p := (hU.normalForm a).tail.getLast hne
      have hsplit : (hU.normalForm a).tail.dropLast ++ [p] = (hU.normalForm a).tail :=
        List.dropLast_append_getLast hne
      conv_lhs => rw [← ha, TNormalForm.eval_def, ← hsplit]
      rw [evalTail_append, evalTail_cons, evalTail_nil, hsnd, Submonoid.coe_one, mul_one, mul_one,
        mul_assoc, mul_assoc, Projection.coe_mul_self, ← mul_assoc]
      calc ((hU.normalForm a).head : M) * evalTail (hU.normalForm a).tail.dropLast * (p.1 : M)
          = ((hU.normalForm a).head : M) *
              (evalTail (hU.normalForm a).tail.dropLast * ((p.1 : M) * 1 * 1)) := by
              simp only [mul_one, mul_assoc]
        _ = ((hU.normalForm a).head : M) * evalTail ((hU.normalForm a).tail.dropLast ++ [p]) := by
              rw [evalTail_append, evalTail_cons, evalTail_nil, hsnd, Submonoid.coe_one]
        _ = a := by rw [hsplit, ← TNormalForm.eval_def, ha]
    · rw [hU.rproj_eq_one_of_snd_ne_one ha hne hsnd, mul_one]

theorem rproj_mul_eq_self_of_mul_eq {a f : M} (hf : f ∈ projections M) (haf : a * f = a) :
    hU.rproj a * f = hU.rproj a := by
  classical
  by_cases hf1 : f = 1
  · subst hf1; exact mul_one _
  · let fP : Projection M := ⟨f, hf⟩
    have hlt_one : fP < proj ((1 : T) : M) := by
      simpa only [Submonoid.coe_one, proj_one] using
        lt_of_le_of_ne fP.le_one fun h ↦ hf1 (congrArg Projection.coe h)
    have ha : (hU.normalForm a).eval = a := hU.eval_normalForm a
    by_cases hne : (hU.normalForm a).tail = []
    · exfalso
      have hev : (TNormalForm.single (hU.normalForm a).head fP 1 hlt_one).eval = a := by
        rw [TNormalForm.eval_single, Submonoid.coe_one, mul_one]
        have ha' : ((hU.normalForm a).head : M) = a := by
          simpa [TNormalForm.eval_def, hne] using ha
        rw [ha']; change a * f = a; exact haf
      have htail := congrArg TNormalForm.tail (hU.eq_normalForm_of_eval_eq hev)
      rw [TNormalForm.tail_single, hne] at htail
      exact List.cons_ne_nil _ _ htail
    · by_cases hsnd : ((hU.normalForm a).tail.getLast hne).2 = 1
      · rw [hU.rproj_eq_getLast_of_snd_eq_one ha hne hsnd]
        set p := (hU.normalForm a).tail.getLast hne
        have hsplit : (hU.normalForm a).tail.dropLast ++ [p] = (hU.normalForm a).tail :=
          List.dropLast_append_getLast hne
        let tail' : List (Projection M × T) :=
          (hU.normalForm a).tail.dropLast ++ [(p.1 ⊓ fP, 1)]
        have hne' : tail' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hlast' : tail'.getLast hne' = (p.1 ⊓ fP, 1) := by
          dsimp only [tail']; exact List.getLast_append_singleton _
        have hp_ne : p.1 ≠ 1 := (hU.normalForm a).tail_proj_ne_one p (List.getLast_mem hne)
        have hlt' : (tail'.getLast hne').1 < proj ((tail'.getLast hne').2 : M) := by
          rw [hlast']
          simpa only [Submonoid.coe_one, proj_one] using
            lt_of_le_of_lt inf_le_left (lt_of_le_of_ne p.1.le_one hp_ne)
        have hev' : (TNormalForm.reduce (hU.normalForm a).head tail').eval = a := by
          rw [TNormalForm.eval_reduce]
          calc ((hU.normalForm a).head : M) * evalTail tail'
              = ((hU.normalForm a).head : M) *
                  (evalTail (hU.normalForm a).tail.dropLast * ((p.1 : M) * f)) := by
                  simp only [tail', evalTail_append, evalTail_cons, evalTail_nil,
                    Projection.coe_inf, Submonoid.coe_one, mul_one]; rfl
            _ = (((hU.normalForm a).head : M) *
                  (evalTail (hU.normalForm a).tail.dropLast * ((p.1 : M) * (p.2 : M) * 1))) *
                  f := by
                  rw [hsnd, Submonoid.coe_one, mul_one, mul_one]; simp only [mul_assoc]
            _ = ((hU.normalForm a).head : M) *
                  evalTail ((hU.normalForm a).tail.dropLast ++ [p]) * f := by
                  rw [evalTail_append, evalTail_cons, evalTail_nil, mul_assoc]
            _ = a * f := by rw [hsplit, ← TNormalForm.eval_def, ha]
            _ = a := haf
        obtain ⟨hne'', _, hle⟩ :=
          TNormalForm.reduce_getLast_of_lt (hU.normalForm a).head hne' hlt'
        have hnf : TNormalForm.reduce (hU.normalForm a).head tail' = hU.normalForm a :=
          hU.eq_normalForm_of_eval_eq hev'
        rw [hlast'] at hle
        have hget : ((TNormalForm.reduce (hU.normalForm a).head tail').tail.getLast hne'').1 =
            p.1 :=
          congrArg Prod.fst (getLast_eq_of_list_eq hne'' hne (congrArg TNormalForm.tail hnf))
        have hle_p : p.1 ≤ p.1 ⊓ fP := hget ▸ hle
        exact Projection.le_iff_coe_mul_eq.mp (hle_p.trans inf_le_right)
      · exfalso
        let tail' : List (Projection M × T) := (hU.normalForm a).tail ++ [(fP, 1)]
        have hne' : tail' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hlast' : tail'.getLast hne' = (fP, 1) := by
          dsimp only [tail']; exact List.getLast_append_singleton _
        have hlt' : (tail'.getLast hne').1 < proj ((tail'.getLast hne').2 : M) := by
          rw [hlast']; exact hlt_one
        have hev' : (TNormalForm.reduce (hU.normalForm a).head tail').eval = a := by
          rw [TNormalForm.eval_reduce]
          calc ((hU.normalForm a).head : M) * evalTail tail'
              = ((hU.normalForm a).head : M) * evalTail (hU.normalForm a).tail * f := by
                  simp only [tail', evalTail_append, evalTail_cons, evalTail_nil,
                    Submonoid.coe_one, mul_one, mul_assoc]; rfl
            _ = a * f := by rw [← TNormalForm.eval_def, ha]
            _ = a := haf
        obtain ⟨hne'', hsnd'', _⟩ :=
          TNormalForm.reduce_getLast_of_lt (hU.normalForm a).head hne' hlt'
        have hnf : TNormalForm.reduce (hU.normalForm a).head tail' = hU.normalForm a :=
          hU.eq_normalForm_of_eval_eq hev'
        have hget : ((TNormalForm.reduce (hU.normalForm a).head tail').tail.getLast hne'').2 =
            ((hU.normalForm a).tail.getLast hne).2 :=
          congrArg Prod.snd (getLast_eq_of_list_eq hne'' hne (congrArg TNormalForm.tail hnf))
        have hsnd_eq : ((hU.normalForm a).tail.getLast hne).2 = 1 := by
          rw [← hget, hsnd'', hlast']
        exact hsnd hsnd_eq

theorem rightStarIdentities_rproj :
    @RightStarIdentities M inferInstance ⟨hU.rproj⟩ :=
  @rightStarIdentities_of_least_right_id M inferInstance ⟨hU.rproj⟩
    (fun a ↦ (isIdempotentElem_of_mem_projections (hU.rproj_mem_projections a)).eq)
    (fun a b ↦ mul_comm_of_mem_projections (hU.rproj_mem_projections a)
      (hU.rproj_mem_projections b))
    hU.mul_rproj_self
    (fun _ _ ⟨y, hy⟩ haf ↦ hU.rproj_mul_eq_self_of_mul_eq
      (hy ▸ hU.rproj_mem_projections y) haf)

/-- Endow a left Ehresmann monoid `M` with uniqueness of $T$-normal forms with its canonical
$*$-left Ehresmann monoid structure extending the ambient `LeftEhresmannMonoid M` via
`hU.rproj`. -/
@[expose, instance_reducible] noncomputable def toStarLeftEhresmannMonoid :
    StarLeftEhresmannMonoid M where
  toLeftEhresmannMonoid := inferInstance
  rproj := hU.rproj
  mul_rproj_self := hU.rightStarIdentities_rproj.1
  rproj_rproj := hU.rightStarIdentities_rproj.2.1
  rproj_comm := hU.rightStarIdentities_rproj.2.2.1
  mul_rproj_rproj_right := hU.rightStarIdentities_rproj.2.2.2
  lproj_rproj x := lproj_eq_self (hU.rproj_mem_projections x)
  rproj_lproj x := hU.rproj_coe_projection (proj x)

/-- Every left Ehresmann monoid with uniqueness of $T$-normal forms admits a $*$-left Ehresmann
monoid structure extending its ambient `LeftEhresmannMonoid` structure with `rproj = hU.rproj`. -/
theorem rightAdequate :
    ∃ inst : StarLeftEhresmannMonoid M,
      inst.toLeftEhresmannMonoid = ‹LeftEhresmannMonoid M› ∧
        ∀ a : M, @RightProj.rproj M inst.toRightProj a = hU.rproj a :=
  ⟨hU.toStarLeftEhresmannMonoid, rfl, fun _ ↦ rfl⟩

end IsUniqueTNormalForm
end LeftEhresmannMonoid

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

namespace StarLeftEhresmannMonoid
section Witnesses

private theorem exists_nontrivial_infinite_reduced :
    ∃ (M : Type) (mon : Monoid M) (inst : @StarLeftEhresmannMonoid M mon),
      Nontrivial M ∧ Infinite M ∧
        @LeftEhresmannMonoid.IsReduced M mon inst.toLeftEhresmannMonoid := by
  let inst : StarLeftEhresmannMonoid (Multiplicative ℤ) :=
    { lproj := fun _ ↦ 1, rproj := fun _ ↦ 1
      lproj_mul_self := one_mul, lproj_mul_lproj := fun _ _ ↦ by simp
      lproj_comm := fun _ _ ↦ rfl, lproj_mul := fun _ _ ↦ rfl
      mul_rproj_self := mul_one, rproj_rproj := fun _ ↦ rfl
      rproj_comm := fun _ _ ↦ rfl, mul_rproj_rproj_right := fun _ _ ↦ mul_one 1
      lproj_rproj := fun _ ↦ rfl, rproj_lproj := fun _ ↦ rfl }
  exact ⟨Multiplicative ℤ, inferInstance, inst, inferInstance, inferInstance,
    (@LeftEhresmannMonoid.isReduced_iff_forall_lproj_eq_one _ _
      inst.toLeftEhresmannMonoid).mpr fun _ ↦ rfl⟩

private theorem exists_nontrivial_not_isReduced :
    ∃ (M : Type) (mon : Monoid M) (inst : @StarLeftEhresmannMonoid M mon),
      Nontrivial M ∧ ¬ @LeftEhresmannMonoid.IsReduced M mon inst.toLeftEhresmannMonoid := by
  have hne : (⟨∅⟩ : RelMonoid Bool) ≠ 1 := by
    intro h
    have hmem : (true, true) ∈ (⟨∅⟩ : RelMonoid Bool).toRel ↔
        (true, true) ∈ (1 : RelMonoid Bool).toRel := by rw [h]
    simp at hmem
  exact ⟨RelMonoid Bool, inferInstance, inferInstance, ⟨⟨⟨∅⟩, 1, hne⟩⟩, RelMonoid.not_isReduced⟩

private theorem exists_nontrivial_pFun_not_rightRestriction :
    ∃ (M : Type) (mon : Monoid M) (inst : @StarLeftEhresmannMonoid M mon),
      Nontrivial M ∧ ¬ @LeftEhresmannMonoid.IsReduced M mon inst.toLeftEhresmannMonoid ∧
        ¬ ∀ f g : M, @rproj M inst.toRightProj g * f =
          f * @rproj M inst.toRightProj (g * f) := by
  have hne : (⟨fun _ ↦ Part.none⟩ : PFunMonoid Bool) ≠ 1 := by
    intro h
    have hmem : true ∈ (⟨fun _ ↦ Part.none⟩ : PFunMonoid Bool).toPFun true ↔
        true ∈ (1 : PFunMonoid Bool).toPFun true := by rw [h]
    simp at hmem
  have hnred : ¬ LeftEhresmannMonoid.IsReduced (PFunMonoid Bool) := by
    intro hred
    have h1 := hred ⟨fun _ ↦ Part.none⟩ ⟨⟨fun _ ↦ Part.none⟩, by
      ext a b; change b ∈ PFun.res id (PFun.Dom fun _ ↦ Part.none) a ↔ b ∈ Part.none
      simp [PFun.mem_res]⟩
    exact hne h1
  exact ⟨PFunMonoid Bool, inferInstance, inferInstance, ⟨⟨⟨fun _ ↦ Part.none⟩, 1, hne⟩⟩, hnred,
    PFunMonoid.not_rightAmple⟩

private theorem exists_nontrivial_not_isReduced_isUniqueTNormalForm :
    ∃ (M : Type) (mon : Monoid M) (instL : @LeftEhresmannMonoid M mon) (T : Submonoid M)
      (hU : @LeftEhresmannMonoid.IsUniqueTNormalForm M mon instL T),
      Nontrivial M ∧
        ¬ @LeftEhresmannMonoid.IsReduced M mon
          (@LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid
            M mon instL T hU).toLeftEhresmannMonoid ∧
        ∃ a : M, @rproj M
          (@LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid
            M mon instL T hU).toRightProj a ≠ 1 := by
  obtain ⟨M, mon, instL, T, hnt, hnred, hU⟩ :=
    Semigroup.exists_nontrivial_not_isReduced_isUniqueTNormalForm.{0}
  let inst :=
    @LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid M mon instL T hU
  refine ⟨M, mon, instL, T, hU, hnt, hnred, ?_⟩
  rw [@LeftEhresmannMonoid.isReduced_iff_forall_lproj_eq_one M mon instL] at hnred
  push Not at hnred
  obtain ⟨a, ha⟩ := hnred
  refine ⟨@lproj M instL.toLeftProj a, ?_⟩
  have hr : @rproj M inst.toRightProj (@lproj M instL.toLeftProj a) =
      @lproj M instL.toLeftProj a :=
    @StarLeftEhresmannSemigroup.rproj_lproj M mon.toSemigroup inst.toStarLeftEhresmannSemigroup a
  rwa [hr]

private theorem exists_bool_toStarLeftEhresmannMonoid :
    ∃ (mon : Monoid Bool) (instL : @LeftEhresmannMonoid Bool mon)
      (hU : @LeftEhresmannMonoid.IsUniqueTNormalForm Bool mon instL ⊥),
      Nontrivial Bool ∧
        ¬ @LeftEhresmannMonoid.IsReduced Bool mon
          (@LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid
            Bool mon instL ⊥ hU).toLeftEhresmannMonoid ∧
        @rproj Bool (@LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid
          Bool mon instL ⊥ hU).toRightProj false = false ∧
        @rproj Bool (@LeftEhresmannMonoid.IsUniqueTNormalForm.toStarLeftEhresmannMonoid
          Bool mon instL ⊥ hU).toRightProj true = true := by
  let mon : Monoid Bool :=
    { mul := and, mul_assoc := Bool.and_assoc, one := true,
      one_mul := Bool.true_and, mul_one := Bool.and_true }
  let instL : @LeftEhresmannMonoid Bool mon :=
    { lproj := id, lproj_mul_self := Bool.and_self,
      lproj_mul_lproj := fun _ _ ↦ rfl, lproj_comm := Bool.and_comm, lproj_mul := fun _ _ ↦ rfl }
  have hU : @LeftEhresmannMonoid.IsUniqueTNormalForm Bool mon instL ⊥ := by
    intro a
    let _ := mon
    have hsub : ∀ p : (⊥ : Submonoid Bool), p = 1 := fun p ↦ Subtype.ext p.2
    cases a with
    | true =>
      refine ⟨@LeftEhresmannMonoid.TNormalForm.ofSubmonoid Bool mon instL ⊥ 1,
        by dsimp; rw [LeftEhresmannMonoid.TNormalForm.eval_ofSubmonoid]; rfl, ?_⟩
      rintro ⟨head, tail, hne1, _, _⟩ hev
      have hhd : head = 1 := hsub head
      cases tail with
      | nil => exact LeftEhresmannMonoid.TNormalForm.ext hhd rfl
      | cons p rest =>
        exfalso; rcases p with ⟨e, t⟩; have ht := hsub t
        rw [LeftEhresmannMonoid.TNormalForm.eval_def, LeftEhresmannMonoid.evalTail_cons] at hev
        dsimp only at hev
        have hev' : ((head : Bool) && (((e : Bool) && (t : Bool)) &&
            @LeftEhresmannMonoid.evalTail Bool mon instL ⊥ rest)) = true := hev
        rw [hhd, ht] at hev'
        exact hne1 (e, t) List.mem_cons_self (by
          ext; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp hev').2).1).1)
    | false =>
      let fProj : @LeftEhresmannMonoid.Projection Bool mon instL := ⟨false, ⟨false, rfl⟩⟩
      have hlt : fProj < @LeftEhresmannMonoid.proj Bool mon instL (1 : Bool) :=
        lt_of_le_of_ne
          (by rw [@LeftEhresmannMonoid.Projection.le_iff_coe_mul_eq Bool mon instL]; rfl)
          fun heq ↦ Bool.false_ne_true (congrArg LeftEhresmannMonoid.Projection.coe heq)
      refine ⟨@LeftEhresmannMonoid.TNormalForm.single Bool mon instL ⊥ 1 fProj 1 hlt, rfl, ?_⟩
      rintro ⟨head, tail, hne1, hdrop, _⟩ hev
      have hhd : head = 1 := hsub head
      cases tail with
      | nil =>
        exfalso
        rw [LeftEhresmannMonoid.TNormalForm.eval_def,
          LeftEhresmannMonoid.evalTail_nil, mul_one] at hev
        have hfalse : (head : Bool) = false := hev
        rw [hhd] at hfalse; exact Bool.false_ne_true hfalse.symm
      | cons p rest =>
        cases rest with
        | nil =>
          rcases p with ⟨e, t⟩; have ht := hsub t
          have heeq : e = fProj := by
            ext; exact Bool.eq_false_iff.mpr fun heq ↦
              hne1 (e, t) List.mem_cons_self (by ext; exact heq)
          exact LeftEhresmannMonoid.TNormalForm.ext hhd (by simp [heeq, ht])
        | cons _ _ => exact absurd (hdrop p (by simp) (hsub p.2)) False.elim
  refine ⟨mon, instL, hU, inferInstance, fun hred ↦ Bool.false_ne_true (hred false ⟨false, rfl⟩),
    ?_, ?_⟩
  · exact @LeftEhresmannMonoid.IsUniqueTNormalForm.rproj_coe_projection Bool mon instL ⊥ hU
      ⟨false, ⟨false, rfl⟩⟩
  · exact @LeftEhresmannMonoid.IsUniqueTNormalForm.rproj_coe_submonoid Bool mon instL ⊥ hU 1

/-- Finite 6-element $*$-left Ehresmann monoid $T \sqcup (T \times T)$ ($T \cong C_2$) that is
neither reduced nor right Ehresmann, separating `StarLeftEhresmannMonoid` from `EhresmannMonoid`. -/
theorem exists_nontrivial_not_rightEhresmann.{u} :
    ∃ (M : Type u) (mon : Monoid M) (inst : @StarLeftEhresmannMonoid M mon),
      Nontrivial M ∧ ¬ @LeftEhresmannMonoid.IsReduced M mon inst.toLeftEhresmannMonoid ∧
        ¬ ∀ x y : M, @rproj M inst.toRightProj (x * y) =
          @rproj M inst.toRightProj (@rproj M inst.toRightProj x * y) := by
  let mul0 : Bool ⊕ Bool × Bool → Bool ⊕ Bool × Bool → Bool ⊕ Bool × Bool
    | .inl s, .inl t => .inl (xor s t)
    | .inl s, .inr (t₀, t₁) => .inr (xor s t₀, t₁)
    | .inr (t₀, t₁), .inl s => .inr (t₀, xor t₁ s)
    | .inr (t₀, t₁), .inr (s₀, s₁) => .inr (xor (xor t₀ t₁) s₀, s₁)
  let lproj0 : Bool ⊕ Bool × Bool → Bool ⊕ Bool × Bool
    | .inl _ => .inl false
    | .inr _ => .inr (false, false)
  let rproj0 : Bool ⊕ Bool × Bool → Bool ⊕ Bool × Bool
    | .inl _ => .inl false
    | .inr (_, t₁) => if t₁ then .inl false else .inr (false, false)
  let one0 : Bool ⊕ Bool × Bool := .inl false
  have hmul_assoc0 : ∀ x y z, mul0 (mul0 x y) z = mul0 x (mul0 y z) := by decide
  have hone_mul0 : ∀ x, mul0 one0 x = x := by decide
  have hmul_one0 : ∀ x, mul0 x one0 = x := by decide
  have hl_self0 : ∀ x, mul0 (lproj0 x) x = x := by decide
  have hl_l0 : ∀ x y, lproj0 (mul0 (lproj0 x) (lproj0 y)) = mul0 (lproj0 x) (lproj0 y) := by
    decide
  have hl_comm0 : ∀ x y, mul0 (lproj0 x) (lproj0 y) = mul0 (lproj0 y) (lproj0 x) := by decide
  have hl_mul0 : ∀ x y, lproj0 (mul0 x y) = lproj0 (mul0 x (lproj0 y)) := by decide
  have hr_self0 : ∀ x, mul0 x (rproj0 x) = x := by decide
  have hr_r0 : ∀ x, rproj0 (rproj0 x) = rproj0 x := by decide
  have hr_comm0 : ∀ x y, mul0 (rproj0 x) (rproj0 y) = mul0 (rproj0 y) (rproj0 x) := by decide
  have hr_rr0 : ∀ x y, mul0 (rproj0 (mul0 x (rproj0 y))) (rproj0 y) =
      rproj0 (mul0 x (rproj0 y)) := by decide
  have hlr0 : ∀ x, lproj0 (rproj0 x) = rproj0 x := by decide
  have hrl0 : ∀ x, rproj0 (lproj0 x) = lproj0 x := by decide
  let mon : Monoid (ULift.{u} (Bool ⊕ Bool × Bool)) :=
    { mul := fun a b ↦ ⟨mul0 a.down b.down⟩, one := ⟨one0⟩,
      mul_assoc := fun a b c ↦ congrArg ULift.up (hmul_assoc0 a.down b.down c.down),
      one_mul := fun a ↦ congrArg ULift.up (hone_mul0 a.down),
      mul_one := fun a ↦ congrArg ULift.up (hmul_one0 a.down) }
  let inst : @StarLeftEhresmannMonoid (ULift.{u} (Bool ⊕ Bool × Bool)) mon :=
    { lproj := fun a ↦ ⟨lproj0 a.down⟩, rproj := fun a ↦ ⟨rproj0 a.down⟩,
      lproj_mul_self := fun a ↦ congrArg ULift.up (hl_self0 a.down),
      lproj_mul_lproj := fun a b ↦ congrArg ULift.up (hl_l0 a.down b.down),
      lproj_comm := fun a b ↦ congrArg ULift.up (hl_comm0 a.down b.down),
      lproj_mul := fun a b ↦ congrArg ULift.up (hl_mul0 a.down b.down),
      mul_rproj_self := fun a ↦ congrArg ULift.up (hr_self0 a.down),
      rproj_rproj := fun a ↦ congrArg ULift.up (hr_r0 a.down),
      rproj_comm := fun a b ↦ congrArg ULift.up (hr_comm0 a.down b.down),
      mul_rproj_rproj_right := fun a b ↦ congrArg ULift.up (hr_rr0 a.down b.down),
      lproj_rproj := fun a ↦ congrArg ULift.up (hlr0 a.down),
      rproj_lproj := fun a ↦ congrArg ULift.up (hrl0 a.down) }
  refine ⟨ULift.{u} (Bool ⊕ Bool × Bool), mon, inst,
    ⟨⟨⟨.inl false⟩, ⟨.inl true⟩, by simp⟩⟩, ?_, ?_⟩
  · intro hred
    have h0 := congrArg ULift.down
      (hred ⟨.inr (false, false)⟩ ⟨⟨.inr (false, false)⟩, rfl⟩)
    simp [mon] at h0
  · intro h
    have h0 := congrArg ULift.down (h ⟨.inr (false, true)⟩ ⟨.inl true⟩)
    change Sum.inr (false, false) = Sum.inl false at h0
    cases h0

end Witnesses
end StarLeftEhresmannMonoid
end Semigroup
end PaperLib
