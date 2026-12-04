module

public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import PaperLib.GroupTheory.Semigroup.LeftEhresmann

/-!
# Ehresmann Semigroups and Restriction Semigroups

Reusable algebraic and order-theoretic infrastructure for Ehresmann semigroups, Ehresmann monoids,
their projection semilattices (`PaperLib.EhresmannSemigroup.Projection`), algebraic orders
(`leR`, `leL`, `le`), morphisms and isomorphisms (`PaperLib.IsEhresmannHom`,
`PaperLib.EhresmannHom`, `PaperLib.EhresmannEquiv`), deterministic and bideterministic elements,
restriction semigroups (`PaperLib.IsRestrictionSemigroup`), canonical embeddings from
`InverseSemigroup` and `Monoid`, canonical bridges to `PaperLib.Semigroup.EhresmannSemigroup` /
`PaperLib.Semigroup.EhresmannMonoid` / `PaperLib.Semigroup.RestrictionMonoid`, and `[Nontrivial]`
witnesses on `Semigroup.BicyclicMonoid` and a 3-element monoid.

## Main declarations

- `PaperLib.EhresmannSemigroup`, `PaperLib.EhresmannMonoid`, `PaperLib.EhresmannSemigroup.ext`,
  `PaperLib.EhresmannSemigroup.projections`, `PaperLib.EhresmannSemigroup.ofSubset`,
  `PaperLib.EhresmannSemigroup.projections_ofSubset`,
  `PaperLib.EhresmannSemigroup.one_mem_projections`,
  `PaperLib.EhresmannSemigroup.starOp_one`, `PaperLib.EhresmannSemigroup.plusOp_one`,
  `PaperLib.EhresmannSemigroup.Projection`,
  `PaperLib.EhresmannSemigroup.Projection.instCommSemigroup`,
  `PaperLib.EhresmannSemigroup.Projection.instSemilatticeInf`,
  `PaperLib.EhresmannSemigroup.projLE`, `PaperLib.EhresmannSemigroup.starOp_smallest`,
  `PaperLib.EhresmannSemigroup.plusOp_smallest`, `PaperLib.EhresmannSemigroup.starOp_mul_le`,
  `PaperLib.EhresmannSemigroup.plusOp_mul_le`,
  `PaperLib.EhresmannSemigroup.starOp_eq_iff_eq_of_isRightZero`,
  `PaperLib.EhresmannSemigroup.plusOp_eq_iff_eq_of_isLeftZero`.
- `PaperLib.EhresmannSemigroup.leR`, `PaperLib.EhresmannSemigroup.leL`,
  `PaperLib.EhresmannSemigroup.le`, `PaperLib.EhresmannSemigroup.leR_iff_eq_plusOp_mul`,
  `PaperLib.EhresmannSemigroup.leL_iff_eq_mul_starOp`,
  `PaperLib.IsEhresmannHom`, `PaperLib.EhresmannHom`, `PaperLib.EhresmannEquiv`,
  `PaperLib.EhresmannHom.projectionsMulHom`, `PaperLib.EhresmannEquiv.projectionsMulEquiv`,
  `PaperLib.EhresmannEquiv.projectionsOrderIso`.
- `PaperLib.EhresmannSemigroup.IsDeterministic`, `PaperLib.EhresmannSemigroup.IsCodeterministic`,
  `PaperLib.EhresmannSemigroup.IsBideterministic`, `PaperLib.IsRestrictionSemigroup`,
  `PaperLib.EhresmannSemigroup.leL_iff_leR`, `PaperLib.EhresmannSemigroup.le.mul_mono`,
  `PaperLib.EhresmannSemigroup.exists_le_restricted_mul_of_le`,
  `PaperLib.EhresmannSemigroup.mem_projections_of_le`,
  `PaperLib.EhresmannSemigroup.eq_of_le_of_starOp_eq`,
  `PaperLib.EhresmannSemigroup.eq_of_le_of_plusOp_eq`,
  `PaperLib.EhresmannSemigroup.starOp_mono_of_le`,
  `PaperLib.EhresmannSemigroup.plusOp_mono_of_le`.
- `PaperLib.InverseSemigroup.toEhresmannSemigroup`,
  `PaperLib.InverseSemigroup.projections_toEhresmannSemigroup`,
  `PaperLib.InverseSemigroup.isRestrictionSemigroup`,
  `PaperLib.InverseMonoid.toEhresmannMonoid`, `PaperLib.Monoid.reducedEhresmannSemigroup`,
  `PaperLib.Monoid.reducedEhresmannMonoid`.
- `PaperLib.EhresmannSemigroup.toSemigroupEhresmannSemigroup`,
  `PaperLib.EhresmannSemigroup.ofSemigroupEhresmannSemigroup`,
  `PaperLib.EhresmannSemigroup.equivSemigroupEhresmannSemigroup`,
  `PaperLib.EhresmannMonoid.toSemigroupEhresmannMonoid`,
  `PaperLib.EhresmannMonoid.ofSemigroupEhresmannMonoid`,
  `PaperLib.EhresmannMonoid.equivSemigroupEhresmannMonoid`,
  `PaperLib.EhresmannMonoid.projections_eq_leftEhresmannMonoid_projections`,
  `PaperLib.EhresmannSemigroup.isDeterministic_forall_iff_rightRestriction`,
  `PaperLib.EhresmannSemigroup.isCodeterministic_forall_iff_leftRestriction`,
  `PaperLib.IsRestrictionSemigroup.toSemigroupRestrictionMonoid`,
  `PaperLib.InverseMonoid.toSemigroupEhresmannMonoid_toEhresmannMonoid`.
- `PaperLib.EhresmannSemigroup.exists_nontrivial_noncommutative_restrictionMonoid`,
  `PaperLib.EhresmannSemigroup.exists_nontrivial_ehresmannMonoid_not_isRestrictionSemigroup`.

## References

- G. M. S. Gomes and V. Gould, *Fundamental Ehresmann semigroups*, Semigroup Forum **63** (2001),
  no. 1, 11–33.
- V. Gould, *Restriction and Ehresmann Semigroups*, Proc. Int. Conf. Algebra 2010, World
  Scientific (2011), 265–288.
- C. Hollings, *From right PP monoids to restriction semigroups: a survey*, Eur. J. Pure Appl.
  Math. **2** (2009), no. 1, 21–57.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
- M. V. Lawson, *Semigroups and ordered categories. I. The reduced case*, J. Algebra **141**
  (1991), no. 2, 422–462.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

universe u v

namespace PaperLib

/-! ### 1. Core Typeclasses (`EhresmannSemigroup`, `EhresmannMonoid`) -/

/-- An *Ehresmann semigroup* is a semigroup `S` equipped with unary operations `starOp` ($a^*$)
and `plusOp` ($a^+$) satisfying the $(2, 1, 1)$-algebra axioms equivalent to `(ES1)–(ES4)`. -/
class EhresmannSemigroup (S : Type u) [_root_.Semigroup S] where
  /-- The domain-like projection operation $a \mapsto a^*$. -/
  starOp : S → S
  /-- The codomain-like projection operation $a \mapsto a^+$. -/
  plusOp : S → S
  /-- Every $a^*$ is fixed by `plusOp`: $(a^*)^+ = a^*$. -/
  plusOp_starOp : ∀ a : S, plusOp (starOp a) = starOp a
  /-- Every $a^+$ is fixed by `starOp`: $(a^+)^* = a^+$. -/
  starOp_plusOp : ∀ a : S, starOp (plusOp a) = plusOp a
  /-- Images of `starOp` commute: $a^* b^* = b^* a^*$. -/
  starOp_mul_comm : ∀ a b : S, starOp a * starOp b = starOp b * starOp a
  /-- Products of `starOp`-images are fixed by `starOp`: $(a^* b^*)^* = a^* b^*$. -/
  starOp_mul_closed : ∀ a b : S, starOp (starOp a * starOp b) = starOp a * starOp b
  /-- Right absorption of `starOp`: $a a^* = a$. -/
  mul_starOp : ∀ a : S, a * starOp a = a
  /-- Left absorption of `plusOp`: $a^+ a = a$. -/
  plusOp_mul : ∀ a : S, plusOp a * a = a
  /-- Left congruence law for `starOp`: $(a^* b)^* = (a b)^*$. -/
  starOp_starOp_mul : ∀ a b : S, starOp (starOp a * b) = starOp (a * b)
  /-- Right congruence law for `plusOp`: $(a b^+)^+ = (a b)^+$. -/
  plusOp_mul_plusOp : ∀ a b : S, plusOp (a * plusOp b) = plusOp (a * b)

attribute [simp, grind =] EhresmannSemigroup.plusOp_starOp EhresmannSemigroup.starOp_plusOp
  EhresmannSemigroup.mul_starOp EhresmannSemigroup.plusOp_mul

/-- An *Ehresmann monoid* is a monoid that is simultaneously an Ehresmann semigroup with the
same multiplication. -/
class EhresmannMonoid (M : Type u) [_root_.Monoid M] extends EhresmannSemigroup M

namespace EhresmannSemigroup

/-! ### 2. Projections, Unary Identities, `ofSubset`, and Monoid Properties -/

/-- Extensionality for `EhresmannSemigroup S`: structures sharing `starOp` and `plusOp` agree. -/
@[ext] theorem ext {S : Type u} [_root_.Semigroup S] {E₁ E₂ : EhresmannSemigroup S}
    (hstar : E₁.starOp = E₂.starOp) (hplus : E₁.plusOp = E₂.plusOp) : E₁ = E₂ := by
  cases E₁; cases E₂; simp only at hstar hplus; subst hstar hplus; rfl

/-- The set of *projections* $U = \{e \in S \mid e^* = e\}$ of an Ehresmann semigroup `S`. -/
@[expose] def projections (S : Type u) [_root_.Semigroup S] [EhresmannSemigroup S] : Set S :=
  {e : S | starOp e = e}
lemma projections_def (S : Type u) [_root_.Semigroup S] [EhresmannSemigroup S] :
    projections S = {e : S | starOp e = e} := rfl

section CoreAPI
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]
@[simp, grind =] theorem starOp_starOp (a : S) : starOp (starOp a) = starOp a := by
  rw [← plusOp_starOp a, starOp_plusOp, plusOp_starOp]
@[simp, grind =] theorem plusOp_plusOp (a : S) : plusOp (plusOp a) = plusOp a := by
  rw [← starOp_plusOp a, plusOp_starOp, starOp_plusOp]
@[simp, grind =] theorem mem_projections_iff {e : S} : e ∈ projections S ↔ starOp e = e := Iff.rfl
/-- Characterization of `projections S` via fixed points of `plusOp`. -/
theorem mem_projections_iff_plusOp_eq {e : S} : e ∈ projections S ↔ plusOp e = e :=
  ⟨fun h ↦ by rw [mem_projections_iff] at h; rw [← h, plusOp_starOp],
    fun h ↦ by rw [mem_projections_iff, ← h, starOp_plusOp]⟩
/-- Characterization of `projections S` as the range of `starOp`. -/
theorem mem_projections_iff_mem_range_starOp {e : S} :
    e ∈ projections S ↔ e ∈ Set.range (starOp : S → S) :=
  ⟨fun h ↦ ⟨e, h⟩, fun ⟨a, ha⟩ ↦ ha ▸ starOp_starOp a⟩
/-- Characterization of `projections S` as the range of `plusOp`. -/
theorem mem_projections_iff_mem_range_plusOp {e : S} :
    e ∈ projections S ↔ e ∈ Set.range (plusOp : S → S) :=
  ⟨fun h ↦ ⟨e, mem_projections_iff_plusOp_eq.mp h⟩, fun ⟨a, ha⟩ ↦ ha ▸ starOp_plusOp a⟩
/-- For every $a \in S$, $a^* \in U$. -/
theorem starOp_mem_projections (a : S) : starOp a ∈ projections S := starOp_starOp a
/-- For every $a \in S$, $a^+ \in U$. -/
theorem plusOp_mem_projections (a : S) : plusOp a ∈ projections S := starOp_plusOp a
/-- Every projection is fixed by `starOp`. -/
theorem starOp_of_mem_projections {e : S} (he : e ∈ projections S) : starOp e = e := he
/-- Every projection is fixed by `plusOp`. -/
theorem plusOp_of_mem_projections {e : S} (he : e ∈ projections S) : plusOp e = e :=
  mem_projections_iff_plusOp_eq.mp he
/-- Every projection in an Ehresmann semigroup is an idempotent element. -/
theorem isIdempotentElem_of_mem_projections {e : S} (he : e ∈ projections S) :
    IsIdempotentElem e := by
  change e * e = e; conv_lhs => rhs; rw [← starOp_of_mem_projections he]
  exact mul_starOp e
/-- Any two projections in an Ehresmann semigroup commute. -/
theorem mul_comm_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    e * f = f * e := by
  rw [← starOp_of_mem_projections he, ← starOp_of_mem_projections hf]
  exact EhresmannSemigroup.starOp_mul_comm e f
/-- The set of projections is closed under multiplication. -/
theorem mul_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    e * f ∈ projections S := by
  rw [mem_projections_iff, ← starOp_of_mem_projections he, ← starOp_of_mem_projections hf]
  exact EhresmannSemigroup.starOp_mul_closed e f
/-- Images of `plusOp` commute: $a^+ b^+ = b^+ a^+$. -/
theorem plusOp_mul_comm (a b : S) : plusOp a * plusOp b = plusOp b * plusOp a :=
  mul_comm_of_mem_projections (plusOp_mem_projections a) (plusOp_mem_projections b)
/-- Images of `starOp` and `plusOp` commute: $a^* b^+ = b^+ a^*$. -/
theorem starOp_mul_plusOp_comm (a b : S) : starOp a * plusOp b = plusOp b * starOp a :=
  mul_comm_of_mem_projections (starOp_mem_projections a) (plusOp_mem_projections b)
/-- Products of `plusOp`-images are fixed by `plusOp`: $(a^+ b^+)^+ = a^+ b^+$. -/
theorem plusOp_mul_closed (a b : S) : plusOp (plusOp a * plusOp b) = plusOp a * plusOp b :=
  plusOp_of_mem_projections
    (mul_mem_projections (plusOp_mem_projections a) (plusOp_mem_projections b))
end CoreAPI

/-- Construct an `EhresmannSemigroup S` from a distinguished commutative subsemigroup of
projections `U : Set S` and maps `toStar, toPlus : S → U` satisfying `(ES1)–(ES4)`.
(Idempotency of `U` follows automatically from `e * toStar e = e` and `toStar e = e`.) -/
@[expose, instance_reducible]
def ofSubset {S : Type u} [_root_.Semigroup S] (U : Set S) (toStar toPlus : S → U)
    (hMul : ∀ ⦃e f : S⦄, e ∈ U → f ∈ U → e * f ∈ U)
    (hComm : ∀ ⦃e f : S⦄, e ∈ U → f ∈ U → e * f = f * e)
    (hStarId : ∀ ⦃e : S⦄, e ∈ U → (toStar e : S) = e)
    (hPlusId : ∀ ⦃e : S⦄, e ∈ U → (toPlus e : S) = e)
    (hMulStar : ∀ a : S, a * (toStar a : S) = a) (hPlusMul : ∀ a : S, (toPlus a : S) * a = a)
    (hStarMul : ∀ a b : S, toStar ((toStar a : S) * b) = toStar (a * b))
    (hPlusMul' : ∀ a b : S, toPlus (a * (toPlus b : S)) = toPlus (a * b)) :
    EhresmannSemigroup S :=
  { starOp := fun a ↦ (toStar a : S), plusOp := fun a ↦ (toPlus a : S),
    plusOp_starOp := fun a ↦ hPlusId (toStar a).2, starOp_plusOp := fun a ↦ hStarId (toPlus a).2,
    starOp_mul_comm := fun a b ↦ hComm (toStar a).2 (toStar b).2,
    starOp_mul_closed := fun a b ↦ hStarId (hMul (toStar a).2 (toStar b).2),
    mul_starOp := hMulStar, plusOp_mul := hPlusMul,
    starOp_starOp_mul := fun a b ↦ congrArg Subtype.val (hStarMul a b),
    plusOp_mul_plusOp := fun a b ↦ congrArg Subtype.val (hPlusMul' a b) }

/-- The set of projections of `EhresmannSemigroup.ofSubset U ...` equals `U`. -/
theorem projections_ofSubset {S : Type u} [_root_.Semigroup S] (U : Set S) (toStar toPlus : S → U)
    (hMul : ∀ ⦃e f : S⦄, e ∈ U → f ∈ U → e * f ∈ U)
    (hComm : ∀ ⦃e f : S⦄, e ∈ U → f ∈ U → e * f = f * e)
    (hStarId : ∀ ⦃e : S⦄, e ∈ U → (toStar e : S) = e)
    (hPlusId : ∀ ⦃e : S⦄, e ∈ U → (toPlus e : S) = e)
    (hMulStar : ∀ a : S, a * (toStar a : S) = a) (hPlusMul : ∀ a : S, (toPlus a : S) * a = a)
    (hStarMul : ∀ a b : S, toStar ((toStar a : S) * b) = toStar (a * b))
    (hPlusMul' : ∀ a b : S, toPlus (a * (toPlus b : S)) = toPlus (a * b)) :
    @projections S _
      (ofSubset U toStar toPlus hMul hComm hStarId hPlusId hMulStar hPlusMul hStarMul hPlusMul') =
      U := by
  let _ :=
    ofSubset U toStar toPlus hMul hComm hStarId hPlusId hMulStar hPlusMul hStarMul hPlusMul'
  ext e; exact ⟨fun he ↦ (he : (toStar e : S) = e) ▸ (toStar e).2, fun he ↦ hStarId he⟩

/-- In any Ehresmann semigroup, a left identity element is fixed by `starOp`. -/
theorem starOp_eq_self_of_leftIdentity {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]
    {e : S} (he : ∀ a : S, e * a = a) : starOp e = e := (he (starOp e)).symm.trans (mul_starOp e)
/-- In any Ehresmann semigroup, a right identity element is fixed by `plusOp`. -/
theorem plusOp_eq_self_of_rightIdentity {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]
    {e : S} (he : ∀ a : S, a * e = a) : plusOp e = e := (he (plusOp e)).symm.trans (plusOp_mul e)

section MonoidProperties
variable {M : Type u} [_root_.Monoid M] [EhresmannMonoid M]
@[simp, grind =] theorem starOp_one : starOp (1 : M) = 1 := starOp_eq_self_of_leftIdentity one_mul
@[simp, grind =] theorem plusOp_one : plusOp (1 : M) = 1 := plusOp_eq_self_of_rightIdentity mul_one
/-- In an Ehresmann monoid, the identity element `1` is a projection. -/
theorem one_mem_projections : (1 : M) ∈ projections M := starOp_one
end MonoidProperties

/-! ### 3. Projection Semilattice, Smallest Projections, and Basic Identities -/

/-- Dedicated wrapper type for the projection meet-semilattice $U = \{e \in S \mid e^* = e\}$
ordered by $e \le f \iff e f = e$. -/
@[ext]
structure Projection (S : Type u) [_root_.Semigroup S] [EhresmannSemigroup S] where
  /-- The underlying element of `S`. -/
  val : S
  /-- Proof that `val` lies in `projections S`. -/
  mem : val ∈ projections S

namespace Projection
section SemigroupOps
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]

/-- Coercion from `Projection S` to the ambient semigroup `S`. -/
@[expose, coe] def coe (e : Projection S) : S := e.val
instance instCoeOut : CoeOut (Projection S) S := ⟨coe⟩
@[simp, grind =] theorem coe_mk (x : S) (hx : x ∈ projections S) :
    ((⟨x, hx⟩ : Projection S) : S) = x := rfl
theorem coe_mem (e : Projection S) : (e : S) ∈ projections S := e.mem
theorem coe_injective : Function.Injective (coe (S := S)) := fun _ _ h ↦ Projection.ext h
@[simp] theorem coe_inj {e f : Projection S} : (e : S) = (f : S) ↔ e = f := coe_injective.eq_iff

variable (S) in
/-- Canonical equivalence between `Projection S` and the subtype `↥(projections S)`. -/
@[expose] def equivSubtype : Projection S ≃ ↥(projections S) where
  toFun e := ⟨e.val, e.mem⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_coe (e : Projection S) :
    ((equivSubtype S e : ↥(projections S)) : S) = e := rfl
@[simp, grind =] theorem equivSubtype_symm_coe (e : ↥(projections S)) :
    ((equivSubtype S |>.symm e : Projection S) : S) = e.1 := rfl

/-- Multiplication on `Projection S`. -/
instance instMul : Mul (Projection S) :=
  ⟨fun e f ↦ ⟨(e : S) * (f : S), mul_mem_projections e.mem f.mem⟩⟩

@[simp, norm_cast, grind =] theorem coe_mul (e f : Projection S) :
    ((e * f : Projection S) : S) = (e : S) * (f : S) := rfl

/-- Commutative semigroup structure on `Projection S`. -/
instance instCommSemigroup : CommSemigroup (Projection S) where
  mul_assoc e f g := Projection.ext (mul_assoc (e : S) (f : S) (g : S))
  mul_comm e f := Projection.ext (mul_comm_of_mem_projections e.mem f.mem)

@[simp] theorem mul_self (e : Projection S) : e * e = e :=
  Projection.ext (isIdempotentElem_of_mem_projections e.mem).eq
@[simp] theorem coe_mul_self (e : Projection S) : (e : S) * (e : S) = (e : S) :=
  (isIdempotentElem_of_mem_projections e.mem).eq

/-- Meet-semilattice structure on `Projection S` with $e \le f \iff e f = e$ and
$e \sqcap f = e f$. -/
instance instSemilatticeInf : SemilatticeInf (Projection S) where
  le e f := (e : S) * (f : S) = (e : S)
  le_refl e := coe_mul_self e
  le_trans _ _ _ hef hfg := by
    change _ = _ at hef hfg ⊢
    rw [← hef, mul_assoc, hfg]
  le_antisymm e f hef hfe := Projection.ext <| by
    change _ = _ at hef hfe
    exact hef.symm.trans ((mul_comm_of_mem_projections e.mem f.mem).trans hfe)
  inf e f := e * f
  inf_le_left e f := by
    have h : e * f * e = e * f := by rw [mul_assoc, mul_comm f e, ← mul_assoc, mul_self]
    exact congrArg Projection.coe h
  inf_le_right e f := by
    have h : e * f * f = e * f := by rw [mul_assoc, mul_self]
    exact congrArg Projection.coe h
  le_inf e f g hef heg := by
    change (e : S) * (f : S) = (e : S) at hef
    change (e : S) * (g : S) = (e : S) at heg
    rw [coe_mul, ← mul_assoc, hef, heg]

lemma le_def (e f : Projection S) : (e ≤ f) = ((e : S) * (f : S) = (e : S)) := rfl
@[simp, grind =] theorem le_iff {e f : Projection S} :
    e ≤ f ↔ (e : S) * (f : S) = (e : S) := Iff.rfl
@[simp, grind =] theorem inf_eq_mul (e f : Projection S) : e ⊓ f = e * f := rfl
@[simp, norm_cast, grind =] theorem coe_inf (e f : Projection S) :
    ((e ⊓ f : Projection S) : S) = (e : S) * (f : S) := rfl
end SemigroupOps

section MonoidOps
variable {M : Type u} [_root_.Monoid M] [EhresmannMonoid M]
instance instOne : One (Projection M) := ⟨⟨1, one_mem_projections⟩⟩
@[simp, norm_cast, grind =] theorem coe_one : ((1 : Projection M) : M) = 1 := rfl
theorem le_one_coe_mul (e : Projection M) : (e : M) * 1 = (e : M) := mul_one (e : M)
theorem le_one (e : Projection M) : e ≤ 1 := by
  change (e : M) * ((1 : Projection M) : M) = (e : M)
  rw [coe_one, mul_one]
end MonoidOps
end Projection

section ProjectionsOrder
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]

/-- The natural partial order on projections of `S`: $x \le y$ iff $x, y \in U$ and $x y = x$. -/
@[expose] def projLE (x y : S) : Prop := x ∈ projections S ∧ y ∈ projections S ∧ x * y = x
lemma projLE_def (x y : S) : projLE x y = (x ∈ projections S ∧ y ∈ projections S ∧ x * y = x) := rfl
@[grind =] theorem projLE_iff {x y : S} :
    projLE x y ↔ x ∈ projections S ∧ y ∈ projections S ∧ x * y = x := Iff.rfl
/-- Agreement between `projLE` and the `SemilatticeInf` order on `Projection S`. -/
theorem projLE_iff_projection_le {e f : Projection S} : projLE (e : S) (f : S) ↔ e ≤ f :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨e.mem, f.mem, h⟩⟩
/-- Reflexivity of `projLE` on projections. -/
theorem projLE_refl {e : S} (he : e ∈ projections S) : projLE e e :=
  ⟨he, he, (isIdempotentElem_of_mem_projections he).eq⟩
/-- Transitivity of `projLE`. -/
theorem projLE_trans {x y z : S} (hxy : projLE x y) (hyz : projLE y z) : projLE x z :=
  ⟨hxy.1, hyz.2.1, by rw [← hxy.2.2, mul_assoc, hyz.2.2]⟩
/-- Antisymmetry of `projLE`. -/
theorem projLE_antisymm {x y : S} (hxy : projLE x y) (hyx : projLE y x) : x = y :=
  hxy.2.2.symm.trans ((mul_comm_of_mem_projections hxy.1 hxy.2.1).trans hyx.2.2)

/-- `a *` fixes a projection `e` iff `starOp a *` fixes `e`. -/
theorem starOp_smallest {a e : S} (he : e ∈ projections S) : a * e = a ↔ starOp a * e = starOp a :=
  ⟨fun h ↦ by
      rw [← starOp_of_mem_projections (mul_mem_projections (starOp_mem_projections a) he),
        EhresmannSemigroup.starOp_starOp_mul, h],
    fun h ↦ by rw [← mul_starOp a, mul_assoc, h, mul_starOp]⟩
/-- Dual minimality for `plusOp`: a projection `e` left-fixes `a` iff it left-fixes `plusOp a`. -/
theorem plusOp_smallest {a e : S} (he : e ∈ projections S) : e * a = a ↔ e * plusOp a = plusOp a :=
  ⟨fun h ↦ by
      rw [← plusOp_of_mem_projections (mul_mem_projections he (plusOp_mem_projections a)),
        EhresmannSemigroup.plusOp_mul_plusOp, h],
    fun h ↦ by rw [← plusOp_mul a, ← mul_assoc, h, plusOp_mul]⟩
/-- For any projection `e`, `projLE (starOp a) e ↔ a * e = a`. -/
theorem projLE_starOp_iff {a e : S} (he : e ∈ projections S) : projLE (starOp a) e ↔ a * e = a :=
  ⟨fun h ↦ (starOp_smallest he).mpr h.2.2,
    fun h ↦ ⟨starOp_mem_projections a, he, (starOp_smallest he).mp h⟩⟩
/-- For any projection `e`, `projLE (plusOp a) e ↔ e * a = a`. -/
theorem projLE_plusOp_iff {a e : S} (he : e ∈ projections S) : projLE (plusOp a) e ↔ e * a = a :=
  ⟨fun h ↦ (plusOp_smallest he).mpr
      ((mul_comm_of_mem_projections he (plusOp_mem_projections a)).trans h.2.2),
    fun h ↦ ⟨plusOp_mem_projections a, he,
      (mul_comm_of_mem_projections (plusOp_mem_projections a) he).trans
        ((plusOp_smallest he).mp h)⟩⟩
/-- For all $a, b \in S$, $(a b)^* b^* = (a b)^*$ (i.e. $(a b)^* \le b^*$). -/
theorem starOp_mul_le (a b : S) : starOp (a * b) * starOp b = starOp (a * b) :=
  (starOp_smallest (starOp_mem_projections b)).mp (by rw [mul_assoc, mul_starOp])
/-- Projection-order form: `projLE (starOp (a * b)) (starOp b)`. -/
theorem projLE_starOp_mul (a b : S) : projLE (starOp (a * b)) (starOp b) :=
  ⟨starOp_mem_projections _, starOp_mem_projections _, starOp_mul_le a b⟩
/-- For all $a, b \in S$, $(a b)^+ a^+ = (a b)^+$ (i.e. $(a b)^+ \le a^+$). -/
theorem plusOp_mul_le (a b : S) : plusOp (a * b) * plusOp a = plusOp (a * b) := by
  rw [mul_comm_of_mem_projections (plusOp_mem_projections (a * b)) (plusOp_mem_projections a)]
  exact (plusOp_smallest (plusOp_mem_projections a)).mp (by rw [← mul_assoc, plusOp_mul])
/-- Projection-order form: `projLE (plusOp (a * b)) (plusOp a)`. -/
theorem projLE_plusOp_mul (a b : S) : projLE (plusOp (a * b)) (plusOp a) :=
  ⟨plusOp_mem_projections _, plusOp_mem_projections _, plusOp_mul_le a b⟩
/-- If `z` is a projection and a right zero of `S`, then `a = z ↔ starOp a = z`. -/
theorem starOp_eq_iff_eq_of_isRightZero {z : S} (hz : z ∈ projections S)
    (hright : ∀ x : S, x * z = z) (a : S) : a = z ↔ starOp a = z :=
  ⟨fun h ↦ by rw [h]; exact starOp_of_mem_projections hz,
    fun h ↦ by rw [← mul_starOp a, h, hright a]⟩
/-- If `z` is a projection and a left zero of `S`, then `a = z ↔ plusOp a = z`. -/
theorem plusOp_eq_iff_eq_of_isLeftZero {z : S} (hz : z ∈ projections S)
    (hleft : ∀ x : S, z * x = z) (a : S) : a = z ↔ plusOp a = z :=
  ⟨fun h ↦ by rw [h]; exact plusOp_of_mem_projections hz,
    fun h ↦ by rw [← plusOp_mul a, h, hleft a]⟩
end ProjectionsOrder

/-! ### 4. Ehresmann Orders (`leR`, `leL`, `le`) -/

section EhresmannOrders
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]

/-- The right Ehresmann order: $x \le_r y$ iff $x = e y$ for some projection $e \in U$. -/
@[expose] def leR (x y : S) : Prop := ∃ e ∈ projections S, x = e * y
lemma leR_def (x y : S) : leR x y = ∃ e ∈ projections S, x = e * y := rfl
@[grind =] theorem leR_iff {x y : S} : leR x y ↔ ∃ e ∈ projections S, x = e * y := Iff.rfl
/-- The left Ehresmann order: $x \le_l y$ iff $x = y f$ for some projection $f \in U$. -/
@[expose] def leL (x y : S) : Prop := ∃ f ∈ projections S, x = y * f
lemma leL_def (x y : S) : leL x y = ∃ f ∈ projections S, x = y * f := rfl
@[grind =] theorem leL_iff {x y : S} : leL x y ↔ ∃ f ∈ projections S, x = y * f := Iff.rfl
/-- The two-sided Ehresmann order: $x \le y \iff x \le_l y \land x \le_r y$. -/
@[expose] def le (x y : S) : Prop := leL x y ∧ leR x y
lemma le_def (x y : S) : le x y = (leL x y ∧ leR x y) := rfl
@[grind =] theorem le_iff {x y : S} : le x y ↔ leL x y ∧ leR x y := Iff.rfl

/-- Characterization of `leR`: $x \le_r y \iff x = x^+ y$. -/
theorem leR_iff_eq_plusOp_mul {x y : S} : leR x y ↔ x = plusOp x * y := by
  refine ⟨fun ⟨e, he, hxy⟩ ↦ ?_, fun h ↦ ⟨plusOp x, plusOp_mem_projections x, h⟩⟩
  subst hxy
  have he_plus : e * plusOp (e * y) = plusOp (e * y) :=
    (plusOp_smallest he).mp (by rw [← mul_assoc, (isIdempotentElem_of_mem_projections he).eq])
  conv_lhs => rw [← plusOp_mul (e * y), ← mul_assoc,
    mul_comm_of_mem_projections (plusOp_mem_projections _) he, he_plus]

/-- Characterization of `leL`: $x \le_l y \iff x = y x^*$. -/
theorem leL_iff_eq_mul_starOp {x y : S} : leL x y ↔ x = y * starOp x := by
  refine ⟨fun ⟨f, hf, hxy⟩ ↦ ?_, fun h ↦ ⟨starOp x, starOp_mem_projections x, h⟩⟩
  subst hxy
  have hf_star : starOp (y * f) * f = starOp (y * f) :=
    (starOp_smallest hf).mp (by rw [mul_assoc, (isIdempotentElem_of_mem_projections hf).eq])
  conv_lhs => rw [← mul_starOp (y * f), mul_assoc,
    mul_comm_of_mem_projections hf (starOp_mem_projections _), hf_star]

/-- Characterization of `le`: $x \le y \iff x = y x^* \land x = x^+ y$. -/
theorem le_iff_eq_plusOp_mul_and_mul_starOp {x y : S} :
    le x y ↔ x = y * starOp x ∧ x = plusOp x * y :=
  and_congr leL_iff_eq_mul_starOp leR_iff_eq_plusOp_mul

/-- If $x \le_r y$, then `plusOp x` lies below `plusOp y` in `projLE`. -/
theorem leR.plusOp_projLE {x y : S} (h : leR x y) : projLE (plusOp x) (plusOp y) := by
  obtain ⟨e, he, rfl⟩ := h
  have hplus : plusOp (e * y) = e * plusOp y := by
    rw [← EhresmannSemigroup.plusOp_mul_plusOp e y]
    exact plusOp_of_mem_projections (mul_mem_projections he (plusOp_mem_projections y))
  exact ⟨plusOp_mem_projections _, plusOp_mem_projections _, by
    rw [hplus, mul_assoc, (isIdempotentElem_of_mem_projections (plusOp_mem_projections y)).eq]⟩

/-- If $x \le_l y$, then `starOp x` lies below `starOp y` in `projLE`. -/
theorem leL.starOp_projLE {x y : S} (h : leL x y) : projLE (starOp x) (starOp y) := by
  obtain ⟨f, hf, rfl⟩ := h
  have hstar : starOp (y * f) = starOp y * f := by
    rw [← EhresmannSemigroup.starOp_starOp_mul y f]
    exact starOp_of_mem_projections (mul_mem_projections (starOp_mem_projections y) hf)
  refine ⟨starOp_mem_projections _, starOp_mem_projections _, ?_⟩
  rw [hstar, mul_assoc, mul_comm_of_mem_projections hf (starOp_mem_projections y), ← mul_assoc,
    (isIdempotentElem_of_mem_projections (starOp_mem_projections y)).eq]

@[refl] theorem leR_refl (x : S) : leR x x :=
  ⟨plusOp x, plusOp_mem_projections x, (plusOp_mul x).symm⟩
/-- Transitivity of `leR`. -/
theorem leR_trans {x y z : S} (hxy : leR x y) (hyz : leR y z) : leR x z := by
  obtain ⟨e, he, rfl⟩ := hxy; obtain ⟨f, hf, rfl⟩ := hyz
  exact ⟨e * f, mul_mem_projections he hf, (mul_assoc e f z).symm⟩
/-- Antisymmetry of `leR`. -/
theorem leR_antisymm {x y : S} (hxy : leR x y) (hyx : leR y x) : x = y := by
  rw [leR_iff_eq_plusOp_mul.mp hxy, projLE_antisymm hxy.plusOp_projLE hyx.plusOp_projLE, plusOp_mul]
@[refl] theorem leL_refl (x : S) : leL x x :=
  ⟨starOp x, starOp_mem_projections x, (mul_starOp x).symm⟩
/-- Transitivity of `leL`. -/
theorem leL_trans {x y z : S} (hxy : leL x y) (hyz : leL y z) : leL x z := by
  obtain ⟨f, hf, rfl⟩ := hxy; obtain ⟨g, hg, rfl⟩ := hyz
  exact ⟨g * f, mul_mem_projections hg hf, mul_assoc z g f⟩
/-- Antisymmetry of `leL`. -/
theorem leL_antisymm {x y : S} (hxy : leL x y) (hyx : leL y x) : x = y := by
  rw [leL_iff_eq_mul_starOp.mp hxy, projLE_antisymm hxy.starOp_projLE hyx.starOp_projLE, mul_starOp]
@[refl] theorem le_refl (x : S) : le x x := ⟨leL_refl x, leR_refl x⟩
/-- Transitivity of `le`. -/
theorem le_trans {x y z : S} (hxy : le x y) (hyz : le y z) : le x z :=
  ⟨leL_trans hxy.1 hyz.1, leR_trans hxy.2 hyz.2⟩
/-- Antisymmetry of `le`. -/
theorem le_antisymm {x y : S} (hxy : le x y) (hyx : le y x) : x = y := leL_antisymm hxy.1 hyx.1

/-- Right multiplication preserves `leR`. -/
theorem leR_mul_right {x y : S} (h : leR x y) (z : S) : leR (x * z) (y * z) := by
  obtain ⟨e, he, rfl⟩ := h; exact ⟨e, he, mul_assoc e y z⟩
/-- Left multiplication preserves `leL`. -/
theorem leL_mul_left {x y : S} (h : leL x y) (z : S) : leL (z * x) (z * y) := by
  obtain ⟨f, hf, rfl⟩ := h; exact ⟨f, hf, (mul_assoc z y f).symm⟩
/-- Left multiplication by a projection is decreasing for `leR`. -/
theorem leR_projection_mul {e : S} (he : e ∈ projections S) (x : S) : leR (e * x) x := ⟨e, he, rfl⟩
/-- Right multiplication by a projection is decreasing for `leL`. -/
theorem leL_mul_projection (x : S) {f : S} (hf : f ∈ projections S) : leL (x * f) x := ⟨f, hf, rfl⟩

/-- On projections, `leR` agrees with `projLE`. -/
theorem leR_iff_projLE {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    leR e f ↔ projLE e f :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨he, hf, by rw [h, mul_assoc, (isIdempotentElem_of_mem_projections hf).eq]⟩,
    fun h ↦ ⟨e, he, h.2.2.symm⟩⟩
/-- On projections, `leL` agrees with `projLE`. -/
theorem leL_iff_projLE {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    leL e f ↔ projLE e f :=
  ⟨fun ⟨_, hg, h⟩ ↦ ⟨he, hf, by
      rw [h, mul_comm_of_mem_projections hf hg, mul_assoc,
        (isIdempotentElem_of_mem_projections hf).eq, mul_comm_of_mem_projections hg hf]⟩,
    fun h ↦ ⟨e, he, h.2.2.symm.trans (mul_comm_of_mem_projections he hf)⟩⟩
/-- On projections, `le` agrees with `projLE`. -/
theorem le_iff_projLE {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    le e f ↔ projLE e f :=
  ⟨fun h ↦ (leL_iff_projLE he hf).mp h.1,
    fun h ↦ ⟨(leL_iff_projLE he hf).mpr h, (leR_iff_projLE he hf).mpr h⟩⟩
/-- On projections, `leR` and `leL` coincide. -/
theorem leR_iff_leL_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    leR e f ↔ leL e f := (leR_iff_projLE he hf).trans (leL_iff_projLE he hf).symm
/-- On projections, `le` and `leR` coincide. -/
theorem le_iff_leR_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    le e f ↔ leR e f := (le_iff_projLE he hf).trans (leR_iff_projLE he hf).symm
/-- On projections, `le` and `leL` coincide. -/
theorem le_iff_leL_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    le e f ↔ leL e f := (le_iff_projLE he hf).trans (leL_iff_projLE he hf).symm
/-- If $x \le_r y$, then $x^+ \le y^+$ in `EhresmannSemigroup.le`. -/
theorem leR.plusOp_le {x y : S} (h : leR x y) : le (plusOp x) (plusOp y) :=
  (le_iff_projLE (plusOp_mem_projections x) (plusOp_mem_projections y)).mpr h.plusOp_projLE
/-- If $x \le_l y$, then $x^* \le y^*$ in `EhresmannSemigroup.le`. -/
theorem leL.starOp_le {x y : S} (h : leL x y) : le (starOp x) (starOp y) :=
  (le_iff_projLE (starOp_mem_projections x) (starOp_mem_projections y)).mpr h.starOp_projLE
end EhresmannOrders
end EhresmannSemigroup

/-! ### 5. Morphisms and Equivalences (`IsEhresmannHom`, `EhresmannHom`, `EhresmannEquiv`) -/

section Morphisms

/-- Predicate asserting that `f : S → T` is a $(2, 1, 1)$-algebra morphism of Ehresmann
semigroups, preserving `*`, `starOp`, and `plusOp`. -/
@[expose] def IsEhresmannHom {S : Type u} {T : Type v} [_root_.Semigroup S] [_root_.Semigroup T]
    [EhresmannSemigroup S] [EhresmannSemigroup T] (f : S → T) : Prop :=
  (∀ a b : S, f (a * b) = f a * f b) ∧
    (∀ a : S, f (EhresmannSemigroup.starOp a) = EhresmannSemigroup.starOp (f a)) ∧
    (∀ a : S, f (EhresmannSemigroup.plusOp a) = EhresmannSemigroup.plusOp (f a))
lemma isEhresmannHom_def {S : Type u} {T : Type v} [_root_.Semigroup S] [_root_.Semigroup T]
    [EhresmannSemigroup S] [EhresmannSemigroup T] (f : S → T) :
    IsEhresmannHom f =
      ((∀ a b : S, f (a * b) = f a * f b) ∧
        (∀ a : S, f (EhresmannSemigroup.starOp a) = EhresmannSemigroup.starOp (f a)) ∧
        (∀ a : S, f (EhresmannSemigroup.plusOp a) = EhresmannSemigroup.plusOp (f a))) := rfl
@[grind =] theorem isEhresmannHom_iff {S : Type u} {T : Type v} [_root_.Semigroup S]
    [_root_.Semigroup T] [EhresmannSemigroup S] [EhresmannSemigroup T] {f : S → T} :
    IsEhresmannHom f ↔
      (∀ a b : S, f (a * b) = f a * f b) ∧
        (∀ a : S, f (EhresmannSemigroup.starOp a) = EhresmannSemigroup.starOp (f a)) ∧
        (∀ a : S, f (EhresmannSemigroup.plusOp a) = EhresmannSemigroup.plusOp (f a)) := Iff.rfl

namespace IsEhresmannHom
section Basic
variable {S : Type u} {T : Type v} [_root_.Semigroup S] [_root_.Semigroup T]
  [EhresmannSemigroup S] [EhresmannSemigroup T] {f : S → T}
lemma map_mul (hf : IsEhresmannHom f) (a b : S) : f (a * b) = f a * f b := hf.1 a b
lemma map_starOp (hf : IsEhresmannHom f) (a : S) :
    f (EhresmannSemigroup.starOp a) = EhresmannSemigroup.starOp (f a) := hf.2.1 a
lemma map_plusOp (hf : IsEhresmannHom f) (a : S) :
    f (EhresmannSemigroup.plusOp a) = EhresmannSemigroup.plusOp (f a) := hf.2.2 a
/-- An Ehresmann homomorphism maps projections to projections. -/
theorem map_mem_projections (hf : IsEhresmannHom f) {e : S}
    (he : e ∈ EhresmannSemigroup.projections S) : f e ∈ EhresmannSemigroup.projections T := by
  rw [EhresmannSemigroup.mem_projections_iff, ← hf.map_starOp,
    EhresmannSemigroup.starOp_of_mem_projections he]
/-- An Ehresmann homomorphism preserves `EhresmannSemigroup.leR`. -/
theorem map_leR (hf : IsEhresmannHom f) {x y : S} (h : EhresmannSemigroup.leR x y) :
    EhresmannSemigroup.leR (f x) (f y) := by
  obtain ⟨e, he, rfl⟩ := h; exact ⟨f e, hf.map_mem_projections he, hf.map_mul e y⟩
/-- An Ehresmann homomorphism preserves `EhresmannSemigroup.leL`. -/
theorem map_leL (hf : IsEhresmannHom f) {x y : S} (h : EhresmannSemigroup.leL x y) :
    EhresmannSemigroup.leL (f x) (f y) := by
  obtain ⟨e, he, rfl⟩ := h; exact ⟨f e, hf.map_mem_projections he, hf.map_mul y e⟩
/-- An Ehresmann homomorphism preserves `EhresmannSemigroup.le`. -/
theorem map_le (hf : IsEhresmannHom f) {x y : S} (h : EhresmannSemigroup.le x y) :
    EhresmannSemigroup.le (f x) (f y) := ⟨hf.map_leL h.1, hf.map_leR h.2⟩
/-- An Ehresmann homomorphism preserves `EhresmannSemigroup.projLE`. -/
theorem map_projLE (hf : IsEhresmannHom f) {e f' : S} (h : EhresmannSemigroup.projLE e f') :
    EhresmannSemigroup.projLE (f e) (f f') :=
  ⟨hf.map_mem_projections h.1, hf.map_mem_projections h.2.1, by rw [← hf.map_mul, h.2.2]⟩
end Basic
/-- The identity map is an Ehresmann homomorphism. -/
theorem id (S : Type u) [_root_.Semigroup S] [EhresmannSemigroup S] :
    IsEhresmannHom (_root_.id : S → S) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- The composition of Ehresmann homomorphisms is an Ehresmann homomorphism. -/
theorem comp {S : Type u} {T : Type v} {U : Type*}
    [_root_.Semigroup S] [_root_.Semigroup T] [_root_.Semigroup U]
    [EhresmannSemigroup S] [EhresmannSemigroup T] [EhresmannSemigroup U]
    {g : T → U} {f : S → T} (hg : IsEhresmannHom g) (hf : IsEhresmannHom f) :
    IsEhresmannHom (g ∘ f) :=
  ⟨fun a b ↦ by simp only [Function.comp_apply, hf.map_mul, hg.map_mul],
    fun a ↦ by simp only [Function.comp_apply, hf.map_starOp, hg.map_starOp],
    fun a ↦ by simp only [Function.comp_apply, hf.map_plusOp, hg.map_plusOp]⟩
end IsEhresmannHom

/-- Bundled homomorphism of Ehresmann semigroups preserving `*`, `starOp`, and `plusOp`. -/
structure EhresmannHom (S : Type u) (T : Type v) [_root_.Semigroup S] [_root_.Semigroup T]
    [EhresmannSemigroup S] [EhresmannSemigroup T] where
  /-- The underlying multiplicative semigroup homomorphism. -/
  toMulHom : S →ₙ* T
  /-- Commutation with `starOp`. -/
  map_starOp' : ∀ a : S, toMulHom (EhresmannSemigroup.starOp a) =
    EhresmannSemigroup.starOp (toMulHom a)
  /-- Commutation with `plusOp`. -/
  map_plusOp' : ∀ a : S, toMulHom (EhresmannSemigroup.plusOp a) =
    EhresmannSemigroup.plusOp (toMulHom a)

namespace EhresmannHom
section Ops
variable {S : Type u} {T : Type v} {U : Type*} {V : Type*}
  [_root_.Semigroup S] [_root_.Semigroup T] [_root_.Semigroup U] [_root_.Semigroup V]
  [EhresmannSemigroup S] [EhresmannSemigroup T] [EhresmannSemigroup U] [EhresmannSemigroup V]

/-- `FunLike` instance for `EhresmannHom`. -/
instance instFunLike : FunLike (EhresmannHom S T) S T where
  coe f := f.toMulHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `MulHomClass` instance for `EhresmannHom`. -/
@[expose] instance instMulHomClass : MulHomClass (EhresmannHom S T) S T where
  map_mul f := map_mul f.toMulHom

@[ext] theorem ext {f g : EhresmannHom S T} (h : ∀ a : S, f a = g a) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_toMulHom (f : EhresmannHom S T) : ⇑f.toMulHom = f := rfl
@[simp, grind =] theorem map_starOp (f : EhresmannHom S T) (a : S) :
    f (EhresmannSemigroup.starOp a) = EhresmannSemigroup.starOp (f a) := f.map_starOp' a
@[simp, grind =] theorem map_plusOp (f : EhresmannHom S T) (a : S) :
    f (EhresmannSemigroup.plusOp a) = EhresmannSemigroup.plusOp (f a) := f.map_plusOp' a
/-- The underlying function of an `EhresmannHom` satisfies `IsEhresmannHom`. -/
theorem isEhresmannHom (f : EhresmannHom S T) : IsEhresmannHom (f : S → T) :=
  ⟨fun a b ↦ map_mul f a b, f.map_starOp, f.map_plusOp⟩
/-- Every `EhresmannHom` maps projections to projections. -/
theorem map_mem_projections (f : EhresmannHom S T) {e : S}
    (he : e ∈ EhresmannSemigroup.projections S) : f e ∈ EhresmannSemigroup.projections T :=
  f.isEhresmannHom.map_mem_projections he
variable (S) in
/-- Identity Ehresmann homomorphism on `S`. -/
@[expose] protected def id : EhresmannHom S S := ⟨MulHom.id S, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instInhabited : Inhabited (EhresmannHom S S) := ⟨EhresmannHom.id S⟩
@[simp] theorem coe_id : (EhresmannHom.id S : S → S) = _root_.id := rfl
@[simp, grind =] theorem id_apply (a : S) : EhresmannHom.id S a = a := rfl
/-- Composition of Ehresmann homomorphisms. -/
@[expose] def comp (g : EhresmannHom T U) (f : EhresmannHom S T) : EhresmannHom S U :=
  ⟨g.toMulHom.comp f.toMulHom,
    fun a ↦ by simp only [MulHom.comp_apply, coe_toMulHom, map_starOp],
    fun a ↦ by simp only [MulHom.comp_apply, coe_toMulHom, map_plusOp]⟩
@[simp] theorem coe_comp (g : EhresmannHom T U) (f : EhresmannHom S T) :
    (g.comp f : S → U) = g ∘ f := rfl
@[simp, grind =] theorem comp_apply (g : EhresmannHom T U) (f : EhresmannHom S T) (a : S) :
    g.comp f a = g (f a) := rfl
@[simp] theorem comp_assoc (h : EhresmannHom U V) (g : EhresmannHom T U) (f : EhresmannHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] theorem comp_id (f : EhresmannHom S T) : f.comp (EhresmannHom.id S) = f := ext fun _ ↦ rfl
@[simp] theorem id_comp (f : EhresmannHom S T) : (EhresmannHom.id T).comp f = f := ext fun _ ↦ rfl
/-- Induced semigroup homomorphism on `EhresmannSemigroup.Projection`. -/
@[expose] def projectionsMulHom (f : EhresmannHom S T) :
    EhresmannSemigroup.Projection S →ₙ* EhresmannSemigroup.Projection T :=
  ⟨fun e ↦ ⟨f (e : S), f.map_mem_projections e.mem⟩,
    fun e₁ e₂ ↦ EhresmannSemigroup.Projection.ext (map_mul f (e₁ : S) (e₂ : S))⟩
@[simp, grind =] theorem projectionsMulHom_coe (f : EhresmannHom S T)
    (e : EhresmannSemigroup.Projection S) :
    ((f.projectionsMulHom e : EhresmannSemigroup.Projection T) : T) = f (e : S) := rfl
end Ops
end EhresmannHom

/-- Promote a map satisfying `IsEhresmannHom` to a bundled `EhresmannHom`. -/
@[expose] def IsEhresmannHom.toEhresmannHom {S : Type u} {T : Type v}
    [_root_.Semigroup S] [_root_.Semigroup T]
    [EhresmannSemigroup S] [EhresmannSemigroup T] {f : S → T} (hf : IsEhresmannHom f) :
    EhresmannHom S T := ⟨⟨f, hf.1⟩, hf.2.1, hf.2.2⟩
@[simp, grind =] theorem IsEhresmannHom.coe_toEhresmannHom {S : Type u} {T : Type v}
    [_root_.Semigroup S] [_root_.Semigroup T] [EhresmannSemigroup S] [EhresmannSemigroup T]
    {f : S → T} (hf : IsEhresmannHom f) : ⇑hf.toEhresmannHom = f := rfl

/-- Bundled isomorphism of Ehresmann semigroups (`MulEquiv` preserving `starOp` and `plusOp`). -/
structure EhresmannEquiv (S : Type u) (T : Type v) [_root_.Semigroup S] [_root_.Semigroup T]
    [EhresmannSemigroup S] [EhresmannSemigroup T] where
  /-- The underlying multiplicative semigroup isomorphism. -/
  toMulEquiv : S ≃* T
  /-- Commutation with `starOp`. -/
  map_starOp' : ∀ a : S, toMulEquiv (EhresmannSemigroup.starOp a) =
    EhresmannSemigroup.starOp (toMulEquiv a)
  /-- Commutation with `plusOp`. -/
  map_plusOp' : ∀ a : S, toMulEquiv (EhresmannSemigroup.plusOp a) =
    EhresmannSemigroup.plusOp (toMulEquiv a)

namespace EhresmannEquiv
section Ops
variable {S : Type u} {T : Type v} {U : Type*}
  [_root_.Semigroup S] [_root_.Semigroup T] [_root_.Semigroup U]
  [EhresmannSemigroup S] [EhresmannSemigroup T] [EhresmannSemigroup U]

/-- `EquivLike` instance for `EhresmannEquiv`. -/
instance instEquivLike : EquivLike (EhresmannEquiv S T) S T where
  coe e := e.toMulEquiv; inv e := e.toMulEquiv.symm
  left_inv e := e.toMulEquiv.left_inv; right_inv e := e.toMulEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁
/-- `MulEquivClass` instance for `EhresmannEquiv`. -/
@[expose] instance instMulEquivClass : MulEquivClass (EhresmannEquiv S T) S T where
  map_mul e := map_mul e.toMulEquiv

@[ext] theorem ext {e₁ e₂ : EhresmannEquiv S T} (h : ∀ a : S, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem coe_toMulEquiv (e : EhresmannEquiv S T) : ⇑e.toMulEquiv = e := rfl
@[simp, grind =] theorem map_starOp (e : EhresmannEquiv S T) (a : S) :
    e (EhresmannSemigroup.starOp a) = EhresmannSemigroup.starOp (e a) := e.map_starOp' a
@[simp, grind =] theorem map_plusOp (e : EhresmannEquiv S T) (a : S) :
    e (EhresmannSemigroup.plusOp a) = EhresmannSemigroup.plusOp (e a) := e.map_plusOp' a
/-- View an `EhresmannEquiv` as an `EhresmannHom`. -/
@[expose] def toEhresmannHom (e : EhresmannEquiv S T) : EhresmannHom S T :=
  ⟨e.toMulEquiv.toMulHom, e.map_starOp, e.map_plusOp⟩
@[simp, grind =] theorem coe_toEhresmannHom (e : EhresmannEquiv S T) : ⇑e.toEhresmannHom = e := rfl
/-- The underlying function of an `EhresmannEquiv` satisfies `IsEhresmannHom`. -/
theorem isEhresmannHom (e : EhresmannEquiv S T) : IsEhresmannHom (e : S → T) :=
  e.toEhresmannHom.isEhresmannHom
/-- An `EhresmannEquiv` maps projections to projections. -/
theorem map_mem_projections (e : EhresmannEquiv S T) {p : S}
    (hp : p ∈ EhresmannSemigroup.projections S) : e p ∈ EhresmannSemigroup.projections T :=
  e.isEhresmannHom.map_mem_projections hp
variable (S) in
/-- Identity Ehresmann equivalence on `S`. -/
@[expose] def refl : EhresmannEquiv S S := ⟨MulEquiv.refl S, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instInhabited : Inhabited (EhresmannEquiv S S) := ⟨refl S⟩
@[simp, grind =] theorem refl_apply (a : S) : refl S a = a := rfl
/-- Inverse of an `EhresmannEquiv`. -/
@[expose] def symm (e : EhresmannEquiv S T) : EhresmannEquiv T S :=
  ⟨e.toMulEquiv.symm,
    fun b ↦ e.toMulEquiv.injective <| by
      simpa only [MulEquiv.apply_symm_apply] using (e.map_starOp' (e.toMulEquiv.symm b)).symm,
    fun b ↦ e.toMulEquiv.injective <| by
      simpa only [MulEquiv.apply_symm_apply] using (e.map_plusOp' (e.toMulEquiv.symm b)).symm⟩
@[simp, grind =] theorem symm_apply_apply (e : EhresmannEquiv S T) (a : S) : e.symm (e a) = a :=
  e.toMulEquiv.left_inv a
@[simp, grind =] theorem apply_symm_apply (e : EhresmannEquiv S T) (b : T) : e (e.symm b) = b :=
  e.toMulEquiv.right_inv b
@[simp] theorem symm_symm (e : EhresmannEquiv S T) : e.symm.symm = e := rfl
@[simp] theorem refl_symm : (refl S).symm = refl S := rfl
/-- Composition of Ehresmann equivalences. -/
@[expose] def trans (e₁ : EhresmannEquiv S T) (e₂ : EhresmannEquiv T U) : EhresmannEquiv S U :=
  ⟨e₁.toMulEquiv.trans e₂.toMulEquiv,
    fun a ↦ by simp only [MulEquiv.trans_apply, coe_toMulEquiv, map_starOp],
    fun a ↦ by simp only [MulEquiv.trans_apply, coe_toMulEquiv, map_plusOp]⟩
@[simp, grind =] theorem trans_apply (e₁ : EhresmannEquiv S T) (e₂ : EhresmannEquiv T U) (a : S) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl
/-- An `EhresmannEquiv` preserves and reflects membership in `projections`. -/
@[grind =] theorem map_mem_projections_iff (e : EhresmannEquiv S T) {p : S} :
    e p ∈ EhresmannSemigroup.projections T ↔ p ∈ EhresmannSemigroup.projections S :=
  ⟨fun h ↦ by simpa only [symm_apply_apply] using e.symm.map_mem_projections h,
    e.map_mem_projections⟩
/-- Induced multiplicative isomorphism between projection semilattices. -/
@[expose] def projectionsMulEquiv (e : EhresmannEquiv S T) :
    EhresmannSemigroup.Projection S ≃* EhresmannSemigroup.Projection T :=
  { toFun := fun p ↦ ⟨e (p : S), e.map_mem_projections p.mem⟩,
    invFun := fun q ↦ ⟨e.symm (q : T), e.symm.map_mem_projections q.mem⟩,
    left_inv := fun p ↦ EhresmannSemigroup.Projection.ext (e.symm_apply_apply (p : S)),
    right_inv := fun q ↦ EhresmannSemigroup.Projection.ext (e.apply_symm_apply (q : T)),
    map_mul' := fun p q ↦ EhresmannSemigroup.Projection.ext (map_mul e (p : S) (q : S)) }
@[simp, grind =] theorem projectionsMulEquiv_coe (e : EhresmannEquiv S T)
    (p : EhresmannSemigroup.Projection S) :
    ((e.projectionsMulEquiv p : EhresmannSemigroup.Projection T) : T) = e (p : S) := rfl
@[simp, grind =] theorem projectionsMulEquiv_symm_coe (e : EhresmannEquiv S T)
    (q : EhresmannSemigroup.Projection T) :
    ((e.projectionsMulEquiv.symm q : EhresmannSemigroup.Projection S) : S) = e.symm (q : T) := rfl
/-- Induced order isomorphism between projection meet-semilattices. -/
@[expose] def projectionsOrderIso (e : EhresmannEquiv S T) :
    EhresmannSemigroup.Projection S ≃o EhresmannSemigroup.Projection T :=
  { toEquiv := e.projectionsMulEquiv.toEquiv,
    map_rel_iff' := fun {p q} ↦ by
      change ((e.projectionsMulEquiv p : EhresmannSemigroup.Projection T) : T) *
        ((e.projectionsMulEquiv q : EhresmannSemigroup.Projection T) : T) =
        ((e.projectionsMulEquiv p : EhresmannSemigroup.Projection T) : T) ↔
        (p : S) * (q : S) = (p : S)
      simp only [projectionsMulEquiv_coe]
      rw [← map_mul e, (EquivLike.injective e).eq_iff] }
@[simp, grind =] theorem projectionsOrderIso_coe (e : EhresmannEquiv S T)
    (p : EhresmannSemigroup.Projection S) :
    ((e.projectionsOrderIso p : EhresmannSemigroup.Projection T) : T) = e (p : S) := rfl
@[simp, grind =] theorem projectionsOrderIso_symm_coe (e : EhresmannEquiv S T)
    (q : EhresmannSemigroup.Projection T) :
    ((e.projectionsOrderIso.symm q : EhresmannSemigroup.Projection S) : S) = e.symm (q : T) := rfl
end Ops
end EhresmannEquiv
end Morphisms

/-! ### 6. Deterministic, Codeterministic, Bideterministic, and Restriction Semigroups -/

namespace EhresmannSemigroup
section DeterministicPredicates
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]
/-- An element $a \in S$ is *deterministic* if $e a = a (e a)^*$ for every $e \in U$. -/
@[expose] def IsDeterministic (a : S) : Prop := ∀ e ∈ projections S, e * a = a * starOp (e * a)
lemma isDeterministic_def (a : S) :
    IsDeterministic a = ∀ e ∈ projections S, e * a = a * starOp (e * a) := rfl
@[grind =] theorem isDeterministic_iff {a : S} :
    IsDeterministic a ↔ ∀ e ∈ projections S, e * a = a * starOp (e * a) := Iff.rfl
/-- An element $a \in S$ is *codeterministic* if $a e = (a e)^+ a$ for every $e \in U$. -/
@[expose] def IsCodeterministic (a : S) : Prop := ∀ e ∈ projections S, a * e = plusOp (a * e) * a
lemma isCodeterministic_def (a : S) :
    IsCodeterministic a = ∀ e ∈ projections S, a * e = plusOp (a * e) * a := rfl
@[grind =] theorem isCodeterministic_iff {a : S} :
    IsCodeterministic a ↔ ∀ e ∈ projections S, a * e = plusOp (a * e) * a := Iff.rfl
/-- An element $a \in S$ is *bideterministic* if it is both deterministic and codeterministic. -/
@[expose] def IsBideterministic (a : S) : Prop := IsDeterministic a ∧ IsCodeterministic a
lemma isBideterministic_def (a : S) :
    IsBideterministic a = (IsDeterministic a ∧ IsCodeterministic a) := rfl
@[grind =] theorem isBideterministic_iff {a : S} :
    IsBideterministic a ↔ IsDeterministic a ∧ IsCodeterministic a := Iff.rfl
end DeterministicPredicates
end EhresmannSemigroup
/-- A *restriction semigroup* is an Ehresmann semigroup in which every element is
bideterministic. -/
class IsRestrictionSemigroup (S : Type u) [_root_.Semigroup S] [EhresmannSemigroup S] : Prop where
  /-- Every element of a restriction semigroup is bideterministic. -/
  bideterministic : ∀ a : S, EhresmannSemigroup.IsBideterministic a
namespace EhresmannSemigroup
section GeneralOrderProperties
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S]
/-- Any element below a projection in `leR` is itself a projection. -/
theorem mem_projections_of_leR {a e : S} (hae : leR a e) (he : e ∈ projections S) :
    a ∈ projections S := by obtain ⟨f, hf, rfl⟩ := hae; exact mul_mem_projections hf he
/-- Any element below a projection in `le` is itself a projection. -/
theorem mem_projections_of_le {a e : S} (hae : le a e) (he : e ∈ projections S) :
    a ∈ projections S := mem_projections_of_leR hae.2 he
/-- Elements below a common upper bound with equal `starOp` are equal. -/
theorem eq_of_le_of_starOp_eq {a b c : S} (ha : le a c) (hb : le b c)
    (hstar : starOp a = starOp b) : a = b := by
  rw [leL_iff_eq_mul_starOp.mp ha.1, leL_iff_eq_mul_starOp.mp hb.1, hstar]
/-- Elements below a common upper bound with equal `plusOp` are equal. -/
theorem eq_of_le_of_plusOp_eq {a b c : S} (ha : le a c) (hb : le b c)
    (hplus : plusOp a = plusOp b) : a = b := by
  rw [leR_iff_eq_plusOp_mul.mp ha.2, leR_iff_eq_plusOp_mul.mp hb.2, hplus]
/-- Monotonicity of `starOp` with respect to `le`. -/
theorem starOp_mono_of_le {a b : S} (h : le a b) : le (starOp a) (starOp b) := h.1.starOp_le
/-- Monotonicity of `plusOp` with respect to `le`. -/
theorem plusOp_mono_of_le {a b : S} (h : le a b) : le (plusOp a) (plusOp b) := h.2.plusOp_le
end GeneralOrderProperties

section RestrictionSemigroups
variable {S : Type u} [_root_.Semigroup S] [EhresmannSemigroup S] [IsRestrictionSemigroup S]
/-- In a restriction semigroup, every element is bideterministic. -/
theorem isBideterministic (a : S) : IsBideterministic a := IsRestrictionSemigroup.bideterministic a
/-- In a restriction semigroup, every element is deterministic. -/
theorem isDeterministic (a : S) : IsDeterministic a := (isBideterministic a).1
/-- In a restriction semigroup, every element is codeterministic. -/
theorem isCodeterministic (a : S) : IsCodeterministic a := (isBideterministic a).2
/-- In a restriction semigroup, the left and right Ehresmann orders coincide. -/
theorem leL_iff_leR {a b : S} : leL a b ↔ leR a b :=
  ⟨fun ⟨f, hf, hab⟩ ↦
      ⟨plusOp (b * f), plusOp_mem_projections _, hab.trans (isCodeterministic b f hf)⟩,
    fun ⟨e, he, hab⟩ ↦
      ⟨starOp (e * b), starOp_mem_projections _, hab.trans (isDeterministic b e he)⟩⟩
/-- In a restriction semigroup, `le` coincides with `leL`. -/
theorem le_iff_leL {a b : S} : le a b ↔ leL a b := ⟨And.left, fun h ↦ ⟨h, leL_iff_leR.mp h⟩⟩
/-- In a restriction semigroup, `le` coincides with `leR`. -/
theorem le_iff_leR {a b : S} : le a b ↔ leR a b := ⟨And.right, fun h ↦ ⟨leL_iff_leR.mpr h, h⟩⟩
/-- In a restriction semigroup, multiplication is monotone in both arguments for `le`. -/
theorem le.mul_mono {a b c d : S} (hab : le a b) (hcd : le c d) : le (a * c) (b * d) :=
  le_trans (le_iff_leR.mpr (leR_mul_right hab.2 c)) (le_iff_leL.mpr (leL_mul_left hcd.1 b))
/-- Restricted factorization below a product in a restriction semigroup: if $a \le b c$, then
$a = b' c'$ for some $b' \le b$ and $c' \le c$ with $(b')^* = (c')^+$. -/
theorem exists_le_restricted_mul_of_le {a b c : S} (h : le a (b * c)) :
    ∃ b' c', le b' b ∧ le c' c ∧ starOp b' = plusOp c' ∧ a = b' * c' := by
  let e : S := starOp (plusOp a * b) * plusOp c
  have he : e ∈ projections S :=
    mul_mem_projections (starOp_mem_projections _) (plusOp_mem_projections c)
  let b' : S := (plusOp a * b) * e; let c' : S := e * c
  refine ⟨b', c', le_trans (le_iff_leL.mpr (leL_mul_projection _ he))
      (le_iff_leR.mpr (leR_projection_mul (plusOp_mem_projections a) b)),
    le_iff_leR.mpr (leR_projection_mul he c), ?_, ?_⟩
  · rw [← EhresmannSemigroup.starOp_starOp_mul _ e,
      starOp_of_mem_projections (mul_mem_projections (starOp_mem_projections _) he),
      ← mul_assoc, (isIdempotentElem_of_mem_projections (starOp_mem_projections _)).eq]
    rw [← EhresmannSemigroup.plusOp_mul_plusOp e c,
      plusOp_of_mem_projections (mul_mem_projections he (plusOp_mem_projections c)),
      mul_assoc, (isIdempotentElem_of_mem_projections (plusOp_mem_projections c)).eq]
  · calc a = plusOp a * (b * c) := leR_iff_eq_plusOp_mul.mp h.2
      _ = ((plusOp a * b) * starOp (plusOp a * b)) * (plusOp c * c) := by
        rw [← mul_assoc, mul_starOp, plusOp_mul]
      _ = b' * c' := by
        rw [show ((plusOp a * b) * starOp (plusOp a * b)) * (plusOp c * c) =
            (plusOp a * b) * ((e * e) * c) by
          rw [(isIdempotentElem_of_mem_projections he).eq]; simp only [e, mul_assoc]]
        simp only [b', c', mul_assoc]
end RestrictionSemigroups
end EhresmannSemigroup

/-! ### 7. Canonical Instances (`InverseSemigroup`, `Monoid`) -/

namespace InverseSemigroup
/-- Canonical Ehresmann semigroup structure on an `InverseSemigroup`, with $a^* = a^{-1} a$ and
$a^+ = a a^{-1}$. -/
@[expose, instance_reducible]
def toEhresmannSemigroup (S : Type u) [_root_.InverseSemigroup S] : EhresmannSemigroup S :=
  { starOp := fun s ↦ star s * s, plusOp := fun s ↦ s * star s,
    plusOp_starOp := fun s ↦ by
      rw [star_mul, star_star]; exact _root_.InverseSemigroup.star_mul_self_mem_idempotents s,
    starOp_plusOp := fun s ↦ by
      rw [star_mul, star_star]; exact _root_.InverseSemigroup.mul_star_self_mem_idempotents s,
    starOp_mul_comm := fun a b ↦ _root_.InverseSemigroup.comm_of_idempotent
      (_root_.InverseSemigroup.star_mul_self_mem_idempotents a)
      (_root_.InverseSemigroup.star_mul_self_mem_idempotents b),
    starOp_mul_closed := fun a b ↦ by
      have hab := _root_.InverseSemigroup.mul_mem_idempotents
        (_root_.InverseSemigroup.star_mul_self_mem_idempotents a)
        (_root_.InverseSemigroup.star_mul_self_mem_idempotents b)
      rw [_root_.InverseSemigroup.star_eq_self_of_mem_idempotents hab]
      exact _root_.InverseSemigroup.mem_idempotents_iff.mp hab,
    mul_starOp := fun a ↦
      (mul_assoc a (star a) a).symm.trans (_root_.InverseSemigroup.mul_star_mul_self a),
    plusOp_mul := _root_.InverseSemigroup.mul_star_mul_self,
    starOp_starOp_mul := fun a b ↦ by
      have ha := _root_.InverseSemigroup.star_mul_self_mem_idempotents a
      calc star (star a * a * b) * (star a * a * b)
          = star b * ((star a * a) * (star a * a)) * b := by
            rw [star_mul, _root_.InverseSemigroup.star_eq_self_of_mem_idempotents ha]
            simp only [mul_assoc]
        _ = star (a * b) * (a * b) := by
            rw [_root_.InverseSemigroup.mem_idempotents_iff.mp ha, star_mul]; simp only [mul_assoc],
    plusOp_mul_plusOp := fun a b ↦ by
      have hb := _root_.InverseSemigroup.mul_star_self_mem_idempotents b
      calc (a * (b * star b)) * star (a * (b * star b))
          = a * ((b * star b) * (b * star b)) * star a := by
            rw [star_mul, _root_.InverseSemigroup.star_eq_self_of_mem_idempotents hb]
            simp only [mul_assoc]
        _ = (a * b) * star (a * b) := by
            rw [_root_.InverseSemigroup.mem_idempotents_iff.mp hb, star_mul]
            simp only [mul_assoc] }

@[simp, grind =] theorem starOp_toEhresmannSemigroup {S : Type u} [_root_.InverseSemigroup S]
    (s : S) :
    @EhresmannSemigroup.starOp S _ (toEhresmannSemigroup S) s = star s * s := rfl
@[simp, grind =] theorem plusOp_toEhresmannSemigroup {S : Type u} [_root_.InverseSemigroup S]
    (s : S) :
    @EhresmannSemigroup.plusOp S _ (toEhresmannSemigroup S) s = s * star s := rfl
/-- The projections of `InverseSemigroup.toEhresmannSemigroup S` are the idempotents of `S`. -/
theorem projections_toEhresmannSemigroup (S : Type u) [_root_.InverseSemigroup S] :
    @EhresmannSemigroup.projections S _ (toEhresmannSemigroup S) =
      _root_.InverseSemigroup.idempotents S := by
  let _ := toEhresmannSemigroup S; ext e
  exact ⟨fun he ↦ (he : star e * e = e) ▸ _root_.InverseSemigroup.star_mul_self_mem_idempotents e,
    fun he ↦ by
      change star e * e = e
      rw [_root_.InverseSemigroup.star_eq_self_of_mem_idempotents he,
        _root_.InverseSemigroup.mem_idempotents_iff.mp he]⟩
/-- Every inverse semigroup is a restriction semigroup under `toEhresmannSemigroup`. -/
theorem isRestrictionSemigroup (S : Type u) [_root_.InverseSemigroup S] :
    @IsRestrictionSemigroup S _ (toEhresmannSemigroup S) := by
  let _ := toEhresmannSemigroup S
  refine ⟨fun a ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
  · rw [projections_toEhresmannSemigroup] at he
    calc e * a = a * (star a * (e * e) * a) := by
          rw [_root_.InverseSemigroup.mem_idempotents_iff.mp he]
          exact _root_.InverseSemigroup.idempotent_mul_eq_mul_conj a he
      _ = a * (star (e * a) * (e * a)) := by
          rw [star_mul, _root_.InverseSemigroup.star_eq_self_of_mem_idempotents he]
          simp only [mul_assoc]
  · rw [projections_toEhresmannSemigroup] at he
    calc a * e = a * ((e * e) * (star a * a)) := by
          conv_lhs => rw [← _root_.InverseSemigroup.mul_star_mul_self a,
            mul_assoc a (star a) a, mul_assoc]
          rw [_root_.InverseSemigroup.comm_of_idempotent
            (_root_.InverseSemigroup.star_mul_self_mem_idempotents a) he,
            _root_.InverseSemigroup.mem_idempotents_iff.mp he]
      _ = ((a * e) * star (a * e)) * a := by
          rw [star_mul, _root_.InverseSemigroup.star_eq_self_of_mem_idempotents he]
          simp only [mul_assoc]
/-- Under `InverseSemigroup.toEhresmannSemigroup`, `le` coincides with `NaturalLE`. -/
theorem le_toEhresmannSemigroup_iff_naturalLE {S : Type u} [_root_.InverseSemigroup S] {s t : S} :
    @EhresmannSemigroup.le S _ (toEhresmannSemigroup S) s t ↔
      _root_.InverseSemigroup.NaturalLE s t := by
  let _ := toEhresmannSemigroup S; let _ := isRestrictionSemigroup S
  rw [EhresmannSemigroup.le_iff_leL, EhresmannSemigroup.leL_iff,
    projections_toEhresmannSemigroup, _root_.InverseSemigroup.exists_mul_idempotent_iff,
    _root_.InverseSemigroup.naturalLE_iff]
end InverseSemigroup

namespace InverseMonoid
/-- Canonical Ehresmann monoid structure on an `InverseMonoid`, sharing the same multiplication. -/
@[expose, instance_reducible]
def toEhresmannMonoid (M : Type u) [_root_.InverseMonoid M] : EhresmannMonoid M :=
  let i := InverseSemigroup.toEhresmannSemigroup M
  { starOp := i.starOp, plusOp := i.plusOp, plusOp_starOp := i.plusOp_starOp,
    starOp_plusOp := i.starOp_plusOp, starOp_mul_comm := i.starOp_mul_comm,
    starOp_mul_closed := i.starOp_mul_closed, mul_starOp := i.mul_starOp,
    plusOp_mul := i.plusOp_mul, starOp_starOp_mul := i.starOp_starOp_mul,
    plusOp_mul_plusOp := i.plusOp_mul_plusOp }
end InverseMonoid

namespace Monoid
/-- The reduced Ehresmann monoid structure on `M`, with `starOp _ = 1` and `plusOp _ = 1`. -/
@[expose, instance_reducible]
def reducedEhresmannMonoid (M : Type u) [_root_.Monoid M] : EhresmannMonoid M :=
  { starOp := fun _ ↦ 1, plusOp := fun _ ↦ 1, plusOp_starOp := fun _ ↦ rfl,
    starOp_plusOp := fun _ ↦ rfl, starOp_mul_comm := fun _ _ ↦ rfl,
    starOp_mul_closed := fun _ _ ↦ (one_mul (1 : M)).symm, mul_starOp := mul_one,
    plusOp_mul := one_mul, starOp_starOp_mul := fun _ _ ↦ rfl, plusOp_mul_plusOp := fun _ _ ↦ rfl }
/-- The reduced Ehresmann semigroup structure on `M`, with `starOp _ = 1` and `plusOp _ = 1`. -/
@[expose, instance_reducible]
def reducedEhresmannSemigroup (M : Type u) [_root_.Monoid M] : EhresmannSemigroup M :=
  (reducedEhresmannMonoid M).toEhresmannSemigroup
@[simp, grind =] theorem starOp_reducedEhresmannSemigroup {M : Type u} [_root_.Monoid M] (a : M) :
    @EhresmannSemigroup.starOp M _ (reducedEhresmannSemigroup M) a = 1 := rfl
@[simp, grind =] theorem plusOp_reducedEhresmannSemigroup {M : Type u} [_root_.Monoid M] (a : M) :
    @EhresmannSemigroup.plusOp M _ (reducedEhresmannSemigroup M) a = 1 := rfl
/-- In `Monoid.reducedEhresmannSemigroup M`, the sole projection is `1`. -/
theorem projections_reducedEhresmannSemigroup (M : Type u) [_root_.Monoid M] :
    @EhresmannSemigroup.projections M _ (reducedEhresmannSemigroup M) = {(1 : M)} := by
  let _ := reducedEhresmannSemigroup M; ext e; exact ⟨fun he ↦ he.symm, fun he ↦ he.symm⟩
/-- Every monoid equipped with `Monoid.reducedEhresmannSemigroup` is a restriction semigroup. -/
theorem isRestrictionSemigroup_reduced (M : Type u) [_root_.Monoid M] :
    @IsRestrictionSemigroup M _ (reducedEhresmannSemigroup M) := by
  let _ := reducedEhresmannSemigroup M
  refine ⟨fun a ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
  · rw [projections_reducedEhresmannSemigroup, Set.mem_singleton_iff] at he; subst he
    simp only [one_mul, starOp_reducedEhresmannSemigroup, mul_one]
  · rw [projections_reducedEhresmannSemigroup, Set.mem_singleton_iff] at he; subst he
    simp only [mul_one, plusOp_reducedEhresmannSemigroup, one_mul]
end Monoid

/-! ### 8. Canonical Bridges to `PaperLib.Semigroup.LeftEhresmann` -/

section LeftEhresmannBridges

private theorem semigroupEhresmannSemigroup_ext {S : Type u} [_root_.Semigroup S]
    {E₁ E₂ : Semigroup.EhresmannSemigroup S}
    (hl : @Semigroup.lproj S E₁.toLeftProj = @Semigroup.lproj S E₂.toLeftProj)
    (hr : @Semigroup.rproj S E₁.toRightProj = @Semigroup.rproj S E₂.toRightProj) :
    E₁ = E₂ := by
  match E₁, E₂ with
  | { toLeftEhresmannSemigroup := { toLeftProj := ⟨l₁⟩, .. },
      toRightEhresmannSemigroup := { toRightProj := ⟨r₁⟩, .. }, .. },
    { toLeftEhresmannSemigroup := { toLeftProj := ⟨l₂⟩, .. },
      toRightEhresmannSemigroup := { toRightProj := ⟨r₂⟩, .. }, .. } =>
    change l₁ = l₂ at hl
    change r₁ = r₂ at hr
    subst hl hr
    rfl

private theorem semigroupEhresmannMonoid_ext {M : Type u} [_root_.Monoid M]
    {E₁ E₂ : Semigroup.EhresmannMonoid M}
    (hl : @Semigroup.lproj M E₁.toLeftProj = @Semigroup.lproj M E₂.toLeftProj)
    (hr : @Semigroup.rproj M E₁.toRightProj = @Semigroup.rproj M E₂.toRightProj) :
    E₁ = E₂ := by
  match E₁, E₂ with
  | { toLeftEhresmannMonoid := { toLeftEhresmannSemigroup := { toLeftProj := ⟨l₁⟩, .. } },
      toRightEhresmannMonoid := { toRightEhresmannSemigroup := { toRightProj := ⟨r₁⟩, .. } }, .. },
    { toLeftEhresmannMonoid := { toLeftEhresmannSemigroup := { toLeftProj := ⟨l₂⟩, .. } },
      toRightEhresmannMonoid := { toRightEhresmannSemigroup := { toRightProj :=
        ⟨r₂⟩, .. } }, .. } =>
    change l₁ = l₂ at hl
    change r₁ = r₂ at hr
    subst hl hr
    rfl

namespace EhresmannSemigroup

/-- Convert a `PaperLib.EhresmannSemigroup S` into a `PaperLib.Semigroup.EhresmannSemigroup S`
with `lproj = plusOp` and `rproj = starOp`. -/
@[expose, instance_reducible]
def toSemigroupEhresmannSemigroup (S : Type u) [_root_.Semigroup S] [EhresmannSemigroup S] :
    Semigroup.EhresmannSemigroup S :=
  let _ : Semigroup.LeftProj S := ⟨plusOp⟩
  let _ : Semigroup.RightProj S := ⟨starOp⟩
  let _ : Semigroup.LeftEhresmannSemigroup S :=
    { lproj_mul_self := plusOp_mul
      lproj_mul_lproj := plusOp_mul_closed
      lproj_comm := plusOp_mul_comm
      lproj_mul := fun x y ↦ (plusOp_mul_plusOp x y).symm }
  let _ : Semigroup.RightEhresmannSemigroup S :=
    { mul_rproj_self := mul_starOp
      rproj_mul_rproj := starOp_mul_closed
      rproj_comm := starOp_mul_comm
      mul_rproj := fun x y ↦ (starOp_starOp_mul x y).symm }
  { lproj_rproj := plusOp_starOp
    rproj_lproj := starOp_plusOp }

@[simp, grind =] theorem lproj_toSemigroupEhresmannSemigroup {S : Type u} [_root_.Semigroup S]
    [EhresmannSemigroup S] (a : S) :
    @Semigroup.lproj S (toSemigroupEhresmannSemigroup S).toLeftProj a = plusOp a := rfl

@[simp, grind =] theorem rproj_toSemigroupEhresmannSemigroup {S : Type u} [_root_.Semigroup S]
    [EhresmannSemigroup S] (a : S) :
    @Semigroup.rproj S (toSemigroupEhresmannSemigroup S).toRightProj a = starOp a := rfl

/-- Convert a `PaperLib.Semigroup.EhresmannSemigroup S` into a `PaperLib.EhresmannSemigroup S`
with `starOp = rproj` and `plusOp = lproj`. -/
@[expose, instance_reducible]
def ofSemigroupEhresmannSemigroup (S : Type u) [_root_.Semigroup S]
    (E : Semigroup.EhresmannSemigroup S) : EhresmannSemigroup S :=
  let _ := E
  { starOp := Semigroup.rproj
    plusOp := Semigroup.lproj
    plusOp_starOp := Semigroup.EhresmannSemigroup.lproj_rproj
    starOp_plusOp := Semigroup.EhresmannSemigroup.rproj_lproj
    starOp_mul_comm := Semigroup.RightEhresmannSemigroup.rproj_comm
    starOp_mul_closed := Semigroup.RightEhresmannSemigroup.rproj_mul_rproj
    mul_starOp := Semigroup.RightEhresmannSemigroup.mul_rproj_self
    plusOp_mul := Semigroup.LeftEhresmannSemigroup.lproj_mul_self
    starOp_starOp_mul := fun a b ↦ (Semigroup.RightEhresmannSemigroup.mul_rproj a b).symm
    plusOp_mul_plusOp := fun a b ↦ (Semigroup.LeftEhresmannSemigroup.lproj_mul a b).symm }

@[simp, grind =] theorem starOp_ofSemigroupEhresmannSemigroup {S : Type u} [_root_.Semigroup S]
    (E : Semigroup.EhresmannSemigroup S) (a : S) :
    @starOp S _ (ofSemigroupEhresmannSemigroup S E) a = @Semigroup.rproj S E.toRightProj a := rfl

@[simp, grind =] theorem plusOp_ofSemigroupEhresmannSemigroup {S : Type u} [_root_.Semigroup S]
    (E : Semigroup.EhresmannSemigroup S) (a : S) :
    @plusOp S _ (ofSemigroupEhresmannSemigroup S E) a = @Semigroup.lproj S E.toLeftProj a := rfl

@[simp] theorem ofSemigroupEhresmannSemigroup_toSemigroupEhresmannSemigroup (S : Type u)
    [_root_.Semigroup S] [E : EhresmannSemigroup S] :
    ofSemigroupEhresmannSemigroup S (toSemigroupEhresmannSemigroup S) = E :=
  EhresmannSemigroup.ext rfl rfl

@[simp] theorem toSemigroupEhresmannSemigroup_ofSemigroupEhresmannSemigroup (S : Type u)
    [_root_.Semigroup S] (E : Semigroup.EhresmannSemigroup S) :
    @toSemigroupEhresmannSemigroup S _ (ofSemigroupEhresmannSemigroup S E) = E :=
  semigroupEhresmannSemigroup_ext rfl rfl

/-- Canonical equivalence between `PaperLib.EhresmannSemigroup S` and
`PaperLib.Semigroup.EhresmannSemigroup S`. -/
@[expose] def equivSemigroupEhresmannSemigroup (S : Type u) [_root_.Semigroup S] :
    EhresmannSemigroup S ≃ Semigroup.EhresmannSemigroup S where
  toFun E := @toSemigroupEhresmannSemigroup S _ E
  invFun E := ofSemigroupEhresmannSemigroup S E
  left_inv _ := EhresmannSemigroup.ext rfl rfl
  right_inv _ := by
    apply semigroupEhresmannSemigroup_ext <;> rfl

theorem isDeterministic_forall_iff_rightRestriction (S : Type u) [_root_.Semigroup S]
    [EhresmannSemigroup S] :
    (∀ a : S, IsDeterministic a) ↔
      ∃ hR : Semigroup.RightRestrictionSemigroup S,
        hR.toRightEhresmannSemigroup =
          (toSemigroupEhresmannSemigroup S).toRightEhresmannSemigroup := by
  refine ⟨fun hdet ↦ ?_, fun ⟨hR, heq⟩ a e he ↦ ?_⟩
  · refine ⟨@Semigroup.RightRestrictionSemigroup.mk S _
      (toSemigroupEhresmannSemigroup S).toRightEhresmannSemigroup fun a b ↦ ?_, rfl⟩
    have h := hdet a (starOp b) (starOp_mem_projections b)
    change starOp b * a = a * starOp (starOp b * a) at h
    rw [starOp_starOp_mul] at h
    exact h
  · have h := @Semigroup.RightRestrictionSemigroup.rproj_ample S _ hR a e
    have hr : @Semigroup.rproj S hR.toRightProj = starOp := congrArg (fun E ↦ E.rproj) heq
    rw [hr, starOp_of_mem_projections he] at h
    exact h

theorem isCodeterministic_forall_iff_leftRestriction (S : Type u) [_root_.Semigroup S]
    [EhresmannSemigroup S] :
    (∀ a : S, IsCodeterministic a) ↔
      ∃ hL : Semigroup.LeftRestrictionSemigroup S,
        hL.toLeftEhresmannSemigroup =
          (toSemigroupEhresmannSemigroup S).toLeftEhresmannSemigroup := by
  refine ⟨fun hcod ↦ ?_, fun ⟨hL, heq⟩ a e he ↦ ?_⟩
  · refine ⟨@Semigroup.LeftRestrictionSemigroup.mk S _
      (toSemigroupEhresmannSemigroup S).toLeftEhresmannSemigroup fun a b ↦ ?_, rfl⟩
    have h := hcod a (plusOp b) (plusOp_mem_projections b)
    change a * plusOp b = plusOp (a * plusOp b) * a at h
    rw [plusOp_mul_plusOp] at h
    exact h
  · have h := @Semigroup.LeftRestrictionSemigroup.lproj_ample S _ hL a e
    have hl : @Semigroup.lproj S hL.toLeftProj = plusOp := congrArg (fun E ↦ E.lproj) heq
    rw [hl, plusOp_of_mem_projections he] at h
    exact h

end EhresmannSemigroup

namespace EhresmannMonoid

/-- Convert a `PaperLib.EhresmannMonoid M` into a `PaperLib.Semigroup.EhresmannMonoid M` with
`lproj = plusOp` and `rproj = starOp`. -/
@[expose, instance_reducible]
def toSemigroupEhresmannMonoid (M : Type u) [_root_.Monoid M] [EhresmannMonoid M] :
    Semigroup.EhresmannMonoid M :=
  let hS := EhresmannSemigroup.toSemigroupEhresmannSemigroup M
  let _ : Semigroup.LeftEhresmannMonoid M := ⟨⟩
  let _ : Semigroup.RightEhresmannMonoid M := ⟨⟩
  { lproj_rproj := hS.lproj_rproj
    rproj_lproj := hS.rproj_lproj }

/-- Convert a `PaperLib.Semigroup.EhresmannMonoid M` into a `PaperLib.EhresmannMonoid M` with
`starOp = rproj` and `plusOp = lproj`. -/
@[expose, instance_reducible]
def ofSemigroupEhresmannMonoid (M : Type u) [_root_.Monoid M] (E : Semigroup.EhresmannMonoid M) :
    EhresmannMonoid M :=
  let hS := EhresmannSemigroup.ofSemigroupEhresmannSemigroup M E.toEhresmannSemigroup
  { starOp := hS.starOp
    plusOp := hS.plusOp
    plusOp_starOp := hS.plusOp_starOp
    starOp_plusOp := hS.starOp_plusOp
    starOp_mul_comm := hS.starOp_mul_comm
    starOp_mul_closed := hS.starOp_mul_closed
    mul_starOp := hS.mul_starOp
    plusOp_mul := hS.plusOp_mul
    starOp_starOp_mul := hS.starOp_starOp_mul
    plusOp_mul_plusOp := hS.plusOp_mul_plusOp }

@[simp] theorem ofSemigroupEhresmannMonoid_toSemigroupEhresmannMonoid (M : Type u)
    [_root_.Monoid M] [E : EhresmannMonoid M] :
    ofSemigroupEhresmannMonoid M (toSemigroupEhresmannMonoid M) = E := by
  cases E
  exact congrArg (fun S ↦ @EhresmannMonoid.mk M _ S) (EhresmannSemigroup.ext rfl rfl)

@[simp] theorem toSemigroupEhresmannMonoid_ofSemigroupEhresmannMonoid (M : Type u)
    [_root_.Monoid M] (E : Semigroup.EhresmannMonoid M) :
    @toSemigroupEhresmannMonoid M _ (ofSemigroupEhresmannMonoid M E) = E :=
  semigroupEhresmannMonoid_ext rfl rfl

/-- Canonical equivalence between `PaperLib.EhresmannMonoid M` and
`PaperLib.Semigroup.EhresmannMonoid M`. -/
@[expose] def equivSemigroupEhresmannMonoid (M : Type u) [_root_.Monoid M] :
    EhresmannMonoid M ≃ Semigroup.EhresmannMonoid M where
  toFun E := @toSemigroupEhresmannMonoid M _ E
  invFun E := ofSemigroupEhresmannMonoid M E
  left_inv E := @ofSemigroupEhresmannMonoid_toSemigroupEhresmannMonoid M _ E
  right_inv E := toSemigroupEhresmannMonoid_ofSemigroupEhresmannMonoid M E

theorem projections_eq_leftEhresmannMonoid_projections (M : Type u) [_root_.Monoid M]
    [EhresmannMonoid M] :
    EhresmannSemigroup.projections M =
      (@Semigroup.LeftEhresmannMonoid.projections M _
        (toSemigroupEhresmannMonoid M).toLeftEhresmannMonoid : Set M) := by
  ext e
  change e ∈ EhresmannSemigroup.projections M ↔
    e ∈ @Semigroup.LeftEhresmannMonoid.projections M _
      (toSemigroupEhresmannMonoid M).toLeftEhresmannMonoid
  rw [EhresmannSemigroup.mem_projections_iff_plusOp_eq,
    @Semigroup.LeftEhresmannMonoid.mem_projections_iff_lproj_eq M _
      (toSemigroupEhresmannMonoid M).toLeftEhresmannMonoid]
  rfl

end EhresmannMonoid

namespace IsRestrictionSemigroup

/-- Convert a restriction monoid in the `PaperLib.EhresmannMonoid` sense into a
`PaperLib.Semigroup.RestrictionMonoid`. -/
@[expose, instance_reducible]
def toSemigroupRestrictionMonoid {M : Type u} [_root_.Monoid M] [EhresmannMonoid M]
    [IsRestrictionSemigroup M] : Semigroup.RestrictionMonoid M :=
  @Semigroup.RestrictionMonoid.mk M _ (EhresmannMonoid.toSemigroupEhresmannMonoid M)
    (fun x y ↦ by
      have h := EhresmannSemigroup.isCodeterministic x (EhresmannSemigroup.plusOp y)
        (EhresmannSemigroup.plusOp_mem_projections y)
      change x * EhresmannSemigroup.plusOp y =
        EhresmannSemigroup.plusOp (x * EhresmannSemigroup.plusOp y) * x at h
      rwa [EhresmannSemigroup.plusOp_mul_plusOp] at h)
    (fun x y ↦ by
      have h := EhresmannSemigroup.isDeterministic x (EhresmannSemigroup.starOp y)
        (EhresmannSemigroup.starOp_mem_projections y)
      change EhresmannSemigroup.starOp y * x =
        x * EhresmannSemigroup.starOp (EhresmannSemigroup.starOp y * x) at h
      rwa [EhresmannSemigroup.starOp_starOp_mul] at h)

theorem toSemigroupRestrictionMonoid_toEhresmannMonoid {M : Type u} [_root_.Monoid M]
    [EhresmannMonoid M] [IsRestrictionSemigroup M] :
    (toSemigroupRestrictionMonoid (M := M)).toEhresmannMonoid =
      EhresmannMonoid.toSemigroupEhresmannMonoid M := rfl

theorem isRestrictionSemigroup_iff_nonempty_restrictionMonoid (M : Type u) [_root_.Monoid M]
    [EhresmannMonoid M] :
    IsRestrictionSemigroup M ↔
      ∃ hR : Semigroup.RestrictionMonoid M,
        hR.toEhresmannMonoid = EhresmannMonoid.toSemigroupEhresmannMonoid M :=
  ⟨fun _ ↦ ⟨toSemigroupRestrictionMonoid, rfl⟩, fun ⟨hR, heq⟩ ↦ by
    refine ⟨fun a ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
    · have h := @Semigroup.RestrictionMonoid.rproj_ample M _ hR a e
      have hr : @Semigroup.rproj M hR.toRightProj = EhresmannSemigroup.starOp :=
        congrArg (fun E ↦ E.rproj) heq
      rw [hr, EhresmannSemigroup.starOp_of_mem_projections he] at h
      exact h
    · have h := @Semigroup.RestrictionMonoid.lproj_ample M _ hR a e
      have hl : @Semigroup.lproj M hR.toLeftProj = EhresmannSemigroup.plusOp :=
        congrArg (fun E ↦ E.lproj) heq
      rw [hl, EhresmannSemigroup.plusOp_of_mem_projections he] at h
      exact h⟩

end IsRestrictionSemigroup

namespace InverseMonoid

theorem toSemigroupEhresmannMonoid_toEhresmannMonoid {M : Type u} [_root_.InverseMonoid M] :
    @EhresmannMonoid.toSemigroupEhresmannMonoid M _ (toEhresmannMonoid M) =
      PaperLib.InverseMonoid.instEhresmannMonoid :=
  semigroupEhresmannMonoid_ext rfl rfl

end InverseMonoid

end LeftEhresmannBridges

/-! ### 9. Concrete `[Nontrivial]` Witnesses -/

namespace EhresmannSemigroup
/-- Canonical Ehresmann monoid structure on `Semigroup.BicyclicMonoid`. -/
@[expose, instance_reducible]
def bicyclicEhresmannMonoid : EhresmannMonoid _root_.Semigroup.BicyclicMonoid :=
  InverseMonoid.toEhresmannMonoid _root_.Semigroup.BicyclicMonoid
/-- Evaluation of `starOp` on `Semigroup.BicyclicMonoid`. -/
@[grind =] theorem bicyclic_starOp (x : _root_.Semigroup.BicyclicMonoid) :
    @starOp _root_.Semigroup.BicyclicMonoid _ bicyclicEhresmannMonoid.toEhresmannSemigroup x =
      _root_.Semigroup.BicyclicMonoid.idem x.right :=
  _root_.Semigroup.BicyclicMonoid.star_mul_self x
/-- Evaluation of `plusOp` on `Semigroup.BicyclicMonoid`. -/
@[grind =] theorem bicyclic_plusOp (x : _root_.Semigroup.BicyclicMonoid) :
    @plusOp _root_.Semigroup.BicyclicMonoid _ bicyclicEhresmannMonoid.toEhresmannSemigroup x =
      _root_.Semigroup.BicyclicMonoid.idem x.left :=
  _root_.Semigroup.BicyclicMonoid.mul_star_self x
/-- Positive `[Nontrivial]` witness: `Semigroup.BicyclicMonoid` is a non-commutative
restriction monoid. -/
theorem exists_nontrivial_noncommutative_restrictionMonoid :
    ∃ (M : Type) (mon : _root_.Monoid M) (E : @EhresmannMonoid M mon) (_ : Nontrivial M),
      @IsRestrictionSemigroup M mon.toSemigroup E.toEhresmannSemigroup ∧
        ∃ a b : M, a * b ≠ b * a :=
  ⟨_root_.Semigroup.BicyclicMonoid, inferInstance, bicyclicEhresmannMonoid, inferInstance,
    InverseSemigroup.isRestrictionSemigroup _root_.Semigroup.BicyclicMonoid,
    _root_.Semigroup.BicyclicMonoid.p, _root_.Semigroup.BicyclicMonoid.q,
    _root_.Semigroup.BicyclicMonoid.not_comm⟩

private def threeRightZeroMul (x y : Option Bool) : Option Bool :=
  match x, y with | none, y => y | x, none => x | some _, some y => some y
private def threeRightZeroStar (x : Option Bool) : Option Bool :=
  match x with | none => none | some false => some false | some true => none
private def threeRightZeroPlus (x : Option Bool) : Option Bool :=
  match x with | none => none | some _ => some false
@[instance_reducible]
private def threeRightZeroMonoid : _root_.Monoid (Option Bool) :=
  { mul := threeRightZeroMul, one := none, mul_assoc := by decide, one_mul := by decide,
    mul_one := by decide }
@[instance_reducible]
private def threeRightZeroEhresmannMonoid :
    @EhresmannMonoid (Option Bool) threeRightZeroMonoid :=
  let _ := threeRightZeroMonoid
  { starOp := threeRightZeroStar, plusOp := threeRightZeroPlus,
    plusOp_starOp := by decide, starOp_plusOp := by decide, starOp_mul_comm := by decide,
    starOp_mul_closed := by decide, mul_starOp := by decide, plusOp_mul := by decide,
    starOp_starOp_mul := by decide, plusOp_mul_plusOp := by decide }
/-- Negative `[Nontrivial]` witness: the 3-element monoid obtained by adjoining an identity
`none` to the 2-element right-zero band `Bool` (with projections `{none, some false}`) is a
finite nontrivial Ehresmann monoid that is not a restriction semigroup (and on which `leL` and
`leR` differ). -/
theorem exists_nontrivial_ehresmannMonoid_not_isRestrictionSemigroup :
    ∃ (M : Type) (mon : _root_.Monoid M) (E : @EhresmannMonoid M mon)
      (_ : Finite M) (_ : Nontrivial M),
      ¬ @IsRestrictionSemigroup M mon.toSemigroup E.toEhresmannSemigroup ∧
        ∃ x y : M, @leL M mon.toSemigroup E.toEhresmannSemigroup x y ∧
          ¬ @leR M mon.toSemigroup E.toEhresmannSemigroup x y := by
  let _ := threeRightZeroMonoid
  refine ⟨Option Bool, threeRightZeroMonoid, threeRightZeroEhresmannMonoid,
    inferInstance, inferInstance, fun hRestr ↦ ?_, some false, some true,
    ⟨some false, rfl, rfl⟩, ?_⟩
  · exact absurd ((@isCodeterministic (Option Bool) threeRightZeroMonoid.toSemigroup
      threeRightZeroEhresmannMonoid.toEhresmannSemigroup hRestr (some true)) (some false) rfl)
      (by decide)
  · rintro ⟨e, _, heq⟩
    cases e with
    | none => exact absurd heq (by decide)
    | some b => cases b <;> exact absurd heq (by decide)
end EhresmannSemigroup

end PaperLib
