module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.ShiftCalculus
public import Mathlib.Algebra.Order.Hom.Monoid

import TauCeti.Analysis.CStarAlgebra.Quotient
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Cuntz Semigroup $\mathrm{Cu}(A)$, Way-Below Relation, and Divisibility Properties

Constructs the stabilized Cuntz semigroup $\mathrm{Cu}(A) = (\mathcal{K} \otimes A)_+ /
{\sim_{\mathrm{Cu}}}$ of a complex $C^*$-algebra `A`, equips it with its partial order and
orthogonal direct-sum ordered commutative monoid structure via the coordinate-shift calculus from
`ShiftCalculus`, proves covariant functoriality, develops the way-below relation $\ll$ via Rørdam
cut-downs, and formalizes almost unperforatedness and almost divisibility while refuting almost
divisibility on $\mathcal{K}(H)$ for nontrivial $H$.

## Main declarations

- `CStarAlgebra.CuntzSemigroup`, `CStarAlgebra.CuntzSemigroup.{of, ofStarMulSelf, ofProjection,
  ofElem, induction_on, of_eq_of_iff, le_of_iff, instPartialOrder, instAddCommMonoid,
  instIsOrderedAddMonoid, map, mapEquiv}`: ordered monoid structure and functoriality.
- `CStarAlgebra.CuntzSemigroup.{WayBelow, wayBelow_iff_exists_cutDown, WayBelow.le,
  wayBelow_cutDown, WayBelow.mono, WayBelow.add, WayBelow.interpolant, wayBelow_ofProjection,
  le_of_forall_wayBelow}`: way-below calculus and projection compactness.
- `CStarAlgebra.{IsAlmostUnperforated, isAlmostUnperforated_iff_succ, IsAlmostDivisible,
  not_isAlmostDivisible_compactTwoSidedIdeal}`: almost unperforatedness, almost divisibility, and
  failure of almost divisibility on $\mathcal{K}(H)$.
-/

public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace lp

namespace CStarAlgebra

private lemma sqrt_mul_self_mul_sqrt {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {x : E} (hx : 0 ≤ x) : CFC.sqrt x * x * CFC.sqrt x = x * x := by
  have h := CFC.sqrt_mul_sqrt_self x hx
  calc CFC.sqrt x * x * CFC.sqrt x
      = CFC.sqrt x * (CFC.sqrt x * CFC.sqrt x) * CFC.sqrt x := by rw [h]
    _ = (CFC.sqrt x * CFC.sqrt x) * (CFC.sqrt x * CFC.sqrt x) := by simp only [mul_assoc]
    _ = x * x := by rw [h]

private lemma disjoint_range_trans_right (f : ℕ ↪ ℕ) {g₁ g₂ : ℕ ↪ ℕ}
    (h : Disjoint (Set.range g₁) (Set.range g₂)) :
    Disjoint (Set.range (g₁.trans f)) (Set.range (g₂.trans f)) := by
  rw [Set.disjoint_left] at h ⊢; rintro _ ⟨m, rfl⟩ ⟨n, hmn⟩; exact h ⟨m, rfl⟩ ⟨n, f.injective hmn⟩

private lemma disjoint_range_trans_left (g : ℕ ↪ ℕ) {f₁ f₂ : ℕ ↪ ℕ}
    (h : Disjoint (Set.range f₁) (Set.range f₂)) :
    Disjoint (Set.range (g.trans f₁)) (Set.range f₂) := by
  rw [Set.disjoint_left] at h ⊢; rintro _ ⟨m, rfl⟩ ⟨n, hmn⟩; exact h ⟨g m, rfl⟩ ⟨n, hmn⟩

open CompactStabilization in
private lemma cuntzSubequiv_shiftHom_add₃ {A : Type*} [NonUnitalCStarAlgebra A]
    {f₁ f₂ f₃ g₁ g₂ g₃ : ℕ ↪ ℕ}
    (hf12 : Disjoint (Set.range f₁) (Set.range f₂))
    (hf13 : Disjoint (Set.range f₁) (Set.range f₃))
    (hf23 : Disjoint (Set.range f₂) (Set.range f₃))
    (hg12 : Disjoint (Set.range g₁) (Set.range g₂))
    (hg13 : Disjoint (Set.range g₁) (Set.range g₃))
    (hg23 : Disjoint (Set.range g₂) (Set.range g₃))
    {a b c : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    CuntzSubequiv
      (shiftHom f₁ a + shiftHom f₂ b + shiftHom f₃ c)
      (shiftHom g₁ a + shiftHom g₂ b + shiftHom g₃ c) := by
  let d := shiftLMap g₁ f₁ (CFC.sqrt a) + shiftLMap g₂ f₂ (CFC.sqrt b) +
    shiftLMap g₃ f₃ (CFC.sqrt c)
  have hd_eq : star d * (shiftHom g₁ a + shiftHom g₂ b + shiftHom g₃ c) * d =
      shiftHom f₁ (a * a) + shiftHom f₂ (b * b) + shiftHom f₃ (c * c) := by
    simp only [d, star_add, star_shiftLMap, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq,
      shiftHom_apply, add_mul, mul_add, shiftLMap_mul_eq_zero hg12, shiftLMap_mul_eq_zero hg12.symm,
      shiftLMap_mul_eq_zero hg13, shiftLMap_mul_eq_zero hg13.symm, shiftLMap_mul_eq_zero hg23,
      shiftLMap_mul_eq_zero hg23.symm, shiftLMap_mul, add_zero, zero_add,
      sqrt_mul_self_mul_sqrt ha, sqrt_mul_self_mul_sqrt hb, sqrt_mul_self_mul_sqrt hc]
  have h1 : CuntzSubequiv (shiftHom f₁ a + shiftHom f₂ b + shiftHom f₃ c)
      (shiftHom f₁ (a * a) + shiftHom f₂ (b * b) + shiftHom f₃ (c * c)) := fun ε hε ↦ by
    obtain ⟨d₁, hd₁⟩ := (cuntzEquiv_mul_self ha).subequiv_left (ε / 3) (by positivity)
    obtain ⟨d₂, hd₂⟩ := (cuntzEquiv_mul_self hb).subequiv_left (ε / 3) (by positivity)
    obtain ⟨d₃, hd₃⟩ := (cuntzEquiv_mul_self hc).subequiv_left (ε / 3) (by positivity)
    let w := shiftHom f₁ d₁ + shiftHom f₂ d₂ + shiftHom f₃ d₃
    refine ⟨w, ?_⟩
    rw [show star w * (shiftHom f₁ (a * a) + shiftHom f₂ (b * b) + shiftHom f₃ (c * c)) * w -
        (shiftHom f₁ a + shiftHom f₂ b + shiftHom f₃ c) =
        shiftHom f₁ (star d₁ * (a * a) * d₁ - a) + shiftHom f₂ (star d₂ * (b * b) * d₂ - b) +
        shiftHom f₃ (star d₃ * (c * c) * d₃ - c) by
      simp only [w, star_add, add_mul, mul_add, ← map_star, ← map_mul, shiftHom_mul_eq_zero hf12,
        shiftHom_mul_eq_zero hf12.symm, shiftHom_mul_eq_zero hf13, shiftHom_mul_eq_zero hf13.symm,
        shiftHom_mul_eq_zero hf23, shiftHom_mul_eq_zero hf23.symm, add_zero, zero_add, map_sub]
      abel]
    have h12 := norm_add_le (shiftHom f₁ (star d₁ * (a * a) * d₁ - a))
      (shiftHom f₂ (star d₂ * (b * b) * d₂ - b))
    have h123 := (norm_add_le _ (shiftHom f₃ (star d₃ * (c * c) * d₃ - c))).trans
      (add_le_add h12 le_rfl)
    rw [norm_shiftHom, norm_shiftHom, norm_shiftHom] at h123; linarith
  exact h1.trans (hd_eq ▸ cuntzSubequiv_star_mul_mul _ d)

/-! ### The Stabilized Cuntz Semigroup $\mathrm{Cu}(A)$ and Ordered Monoid Structure -/

/-- The stabilized Cuntz semigroup $\mathrm{Cu}(A) = (\mathcal{K} \otimes A)_+ /
{\sim_{\mathrm{Cu}}}$ of a (possibly non-unital) complex $C^*$-algebra `A`. -/
structure CuntzSemigroup (A : Type*) [NonUnitalCStarAlgebra A] : Type _ where
  /-- Underlying Cuntz-equivalence quotient class in `(\mathcal{K} \otimes A)_+ / \sim`. -/
  toQuot : Quotient (cuntzPositiveSetoid (CompactStabilization A))

namespace CuntzSemigroup

section Carrier

open CompactStabilization (evenEmb oddEmb evenEmb_apply oddEmb_apply
  disjoint_range_evenEmb_oddEmb shiftLMap shiftLMap_refl shiftLMap_mul shiftLMap_mul_eq_zero
  star_shiftLMap shiftHom shiftHom_apply shiftHom_nonneg shiftHom_comp shiftHom_single
  map_comp_shiftHom cutDown_shiftHom_add_shiftHom cuntzEquiv_shiftHom
  cuntzSubequiv_shiftHom_add_shiftHom cuntzEquiv_shiftHom_add_shiftHom)

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Canonical quotient class $[a] \in \mathrm{Cu}(A)$ of $a \in (\mathcal{K} \otimes A)_+$. -/
def of (a : CompactStabilization A) (ha : 0 ≤ a) : CuntzSemigroup A :=
  ⟨Quotient.mk (cuntzPositiveSetoid (CompactStabilization A)) ⟨a, ha⟩⟩

/-- Class $[x^* x] \in \mathrm{Cu}(A)$ associated to any $x \in \mathcal{K} \otimes A$. -/
def ofStarMulSelf (x : CompactStabilization A) : CuntzSemigroup A :=
  of (star x * x) (star_mul_self_nonneg x)

/-- Class $[p] \in \mathrm{Cu}(A)$ for a $*$-projection
$p \in \mathcal{P}(\mathcal{K} \otimes A)$. -/
def ofProjection (p : CompactStabilization A) (hp : IsStarProjection p) : CuntzSemigroup A :=
  of p hp.nonneg

/-- Class $[a \otimes e_{00}] \in \mathrm{Cu}(A)$ associated to $a \in A_+$. -/
def ofElem [PartialOrder A] [StarOrderedRing A] (a : A) (ha : 0 ≤ a) : CuntzSemigroup A :=
  of (CompactStabilization.cornerToCompact A a)
    (map_nonneg (CompactStabilization.cornerToCompact A) ha)

/-- Eliminator / induction principle for elements of `CuntzSemigroup A`. -/
@[induction_eliminator]
lemma induction_on {motive : CuntzSemigroup A → Prop} (x : CuntzSemigroup A)
    (h : ∀ (a : CompactStabilization A) (ha : 0 ≤ a), motive (of a ha)) : motive x := by
  rcases x with ⟨q⟩; induction q using Quotient.inductionOn with | h p => exact h p.1 p.2

/-- Equality criterion in `CuntzSemigroup A`: $[a] = [b] \iff a \sim_{\mathrm{Cu}} b$. -/
@[simp] lemma of_eq_of_iff {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of a ha = of b hb ↔ CuntzEquiv a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg CuntzSemigroup.mk (Quotient.sound
    (s := cuntzPositiveSetoid (CompactStabilization A)) ((cuntzPositiveSetoid_rel_iff).mpr h))⟩
  let P : Quotient (cuntzPositiveSetoid (CompactStabilization A)) → Prop :=
    Quotient.lift (fun x ↦ CuntzEquiv a x.1) (fun _ _ hxy ↦ propext
      ⟨fun hax ↦ hax.trans ((cuntzPositiveSetoid_rel_iff).mp hxy),
       fun hay ↦ hay.trans ((cuntzPositiveSetoid_rel_iff).mp hxy).symm⟩)
  change P (of b hb).toQuot; rw [← h]; exact CuntzEquiv.refl ha

instance instPartialOrder : PartialOrder (CuntzSemigroup A) where
  le x y := ∃ (a : CompactStabilization A) (ha : 0 ≤ a)
    (b : CompactStabilization A) (hb : 0 ≤ b), x = of a ha ∧ y = of b hb ∧ CuntzSubequiv a b
  le_refl x := by induction x with | h a ha => exact ⟨a, ha, a, ha, rfl, rfl, .refl ha⟩
  le_trans _ _ _ hxy hyz := by
    rcases hxy with ⟨a, ha, b, hb, rfl, hby, hab⟩
    rcases hyz with ⟨b', hb', c, hc, hb'y, rfl, hbc⟩
    exact ⟨a, ha, c, hc, rfl, rfl,
      hab.trans (((of_eq_of_iff hb hb').mp (hby.symm.trans hb'y)).subequiv_left.trans hbc)⟩
  le_antisymm _ _ hxy hyx := by
    rcases hxy with ⟨a, ha, b, hb, rfl, rfl, hab⟩
    rcases hyx with ⟨b', hb', a', ha', hbb', haa', hba⟩
    exact (of_eq_of_iff ha hb).mpr ⟨hab, ((of_eq_of_iff hb hb').mp hbb').subequiv_left.trans
      (hba.trans ((of_eq_of_iff ha' ha).mp haa'.symm).subequiv_left)⟩

/-- Order characterization in `CuntzSemigroup A`:
$[a] \le [b] \iff a \precsim_{\mathrm{Cu}} b$. -/
@[simp] lemma le_of_iff {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of a ha ≤ of b hb ↔ CuntzSubequiv a b := by
  refine ⟨?_, fun h ↦ ⟨a, ha, b, hb, rfl, rfl, h⟩⟩; rintro ⟨a', ha', b', hb', haa', hbb', hab'⟩
  exact ((of_eq_of_iff ha ha').mp haa').subequiv_left.trans
    (hab'.trans ((of_eq_of_iff hb' hb).mp hbb'.symm).subequiv_left)

/-- Canonical zero element $0 = [0] \in \mathrm{Cu}(A)$. -/
instance instZero : Zero (CuntzSemigroup A) := ⟨of 0 le_rfl⟩

/-- Definitional unfolding of `0 : CuntzSemigroup A`. -/
lemma zero_def : (0 : CuntzSemigroup A) = of 0 le_rfl := by rfl

/-- The quotient class of $0 \in (\mathcal{K} \otimes A)_+$ is $0 \in \mathrm{Cu}(A)$. -/
@[simp] lemma of_zero (ha : 0 ≤ (0 : CompactStabilization A)) : of 0 ha = 0 := by rfl

/-- Zero-class characterization: $[a] = 0 \iff a = 0$. -/
@[simp] lemma of_eq_zero_iff {a : CompactStabilization A} (ha : 0 ≤ a) : of a ha = 0 ↔ a = 0 := by
  rw [zero_def, of_eq_of_iff, cuntzEquiv_iff]
  exact ⟨fun h ↦ cuntzSubequiv_zero_right_iff.mp h.1, fun h ↦ by subst h; simp⟩

/-- Every element of `CuntzSemigroup A` is nonnegative: $0 \le x$. -/
@[simp] lemma zero_le (x : CuntzSemigroup A) : (0 : CuntzSemigroup A) ≤ x := by
  induction x with | h a ha => rw [zero_def, le_of_iff]; exact cuntzSubequiv_zero_left a

/-- Least-element (`OrderBot`) structure on `CuntzSemigroup A`, with `⊥ = 0`. -/
instance instOrderBot : OrderBot (CuntzSemigroup A) where bot := 0; bot_le := zero_le

/-- Agreement of `⊥` and `0` in `CuntzSemigroup A`. -/
@[simp] lemma bot_eq_zero : (⊥ : CuntzSemigroup A) = 0 := by rfl

/-- Orthogonal direct sum operation on `CuntzSemigroup A`. -/
def add (x y : CuntzSemigroup A) : CuntzSemigroup A :=
  Quotient.liftOn₂ x.toQuot y.toQuot (fun a b ↦ of (shiftHom evenEmb a.1 + shiftHom oddEmb b.1)
      (add_nonneg (shiftHom_nonneg _ a.2) (shiftHom_nonneg _ b.2))) fun _ _ _ _ ha hb ↦ by
    change (cuntzPositiveSetoid (CompactStabilization A)).r _ _ at ha hb
    rw [cuntzPositiveSetoid_rel_iff] at ha hb; rw [of_eq_of_iff, cuntzEquiv_iff]
    exact ⟨cuntzSubequiv_shiftHom_add_shiftHom disjoint_range_evenEmb_oddEmb ha.1 hb.1,
      cuntzSubequiv_shiftHom_add_shiftHom disjoint_range_evenEmb_oddEmb ha.2 hb.2⟩

/-- Orthogonal direct sum on `CuntzSemigroup A`. -/
instance instAdd : Add (CuntzSemigroup A) := ⟨add⟩

/-- Representative formula for orthogonal direct sum in `CuntzSemigroup A`. -/
@[simp] lemma of_add_of (a b : CompactStabilization A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of a ha + of b hb = of (shiftHom evenEmb a + shiftHom oddEmb b)
      (add_nonneg (shiftHom_nonneg _ ha) (shiftHom_nonneg _ hb)) := by rfl

instance instAddCommMonoid : AddCommMonoid (CuntzSemigroup A) where
  zero_add x := by
    induction x with | h a ha =>
    rw [zero_def, of_add_of, of_eq_of_iff, map_zero, zero_add]
    exact cuntzEquiv_shiftHom oddEmb ha
  add_zero x := by
    induction x with | h a ha =>
    rw [zero_def, of_add_of, of_eq_of_iff, map_zero, add_zero]
    exact cuntzEquiv_shiftHom evenEmb ha
  add_comm x y := by
    induction x with | h a ha => induction y with | h b hb =>
    rw [of_add_of, of_add_of, of_eq_of_iff]; have heq := cuntzEquiv_shiftHom_add_shiftHom
      disjoint_range_evenEmb_oddEmb disjoint_range_evenEmb_oddEmb.symm ha hb
    rwa [add_comm (shiftHom oddEmb a)] at heq
  add_assoc x y z := by
    induction x with | h a ha => induction y with | h b hb => induction z with | h c hc =>
    rw [of_add_of, of_add_of, of_add_of, of_add_of, of_eq_of_iff]
    simp only [map_add, shiftHom_comp]; let d := disjoint_range_evenEmb_oddEmb
    have h1 := cuntzSubequiv_shiftHom_add₃ (disjoint_range_trans_right evenEmb d)
      (disjoint_range_trans_left evenEmb d) (disjoint_range_trans_left oddEmb d)
      (disjoint_range_trans_left evenEmb d.symm).symm
      (disjoint_range_trans_left oddEmb d.symm).symm
      (disjoint_range_trans_right oddEmb d) ha hb hc
    have h2 := cuntzSubequiv_shiftHom_add₃ (disjoint_range_trans_left evenEmb d.symm).symm
      (disjoint_range_trans_left oddEmb d.symm).symm (disjoint_range_trans_right oddEmb d)
      (disjoint_range_trans_right evenEmb d) (disjoint_range_trans_left evenEmb d)
      (disjoint_range_trans_left oddEmb d) ha hb hc
    rw [add_assoc (shiftHom evenEmb a)] at h1 h2; exact ⟨h1, h2⟩
  nsmul := nsmulRec

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CuntzSemigroup A) where
  add_le_add_left x₁ x₂ hx y := by
    induction x₁ with | h a₁ ha₁ => induction x₂ with | h a₂ ha₂ => induction y with | h b hb =>
    rw [of_add_of, of_add_of, le_of_iff]; rw [le_of_iff] at hx
    exact cuntzSubequiv_shiftHom_add_shiftHom disjoint_range_evenEmb_oddEmb hx (.refl hb)

/-- Simultaneous order compatibility of addition in `CuntzSemigroup A`. -/
lemma add_le_add {x₁ x₂ y₁ y₂ : CuntzSemigroup A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ + y₁ ≤ x₂ + y₂ := (add_le_add_left hx y₁).trans (add_le_add_right hy x₂)

/-- Monotonicity of natural scalar multiplication in both arguments on `CuntzSemigroup A`. -/
lemma nsmul_le_nsmul {n m : ℕ} {x y : CuntzSemigroup A} (hnm : n ≤ m) (hxy : x ≤ y) :
    n • x ≤ m • y := by
  have hmono (k : ℕ) : k • x ≤ k • y := by
    induction k with
    | zero => simp | succ k ih => rw [succ_nsmul, succ_nsmul]; exact add_le_add ih hxy
  obtain ⟨k, rfl⟩ := Nat.le.dest hnm
  exact (hmono n).trans (by rw [add_nsmul]; exact le_add_of_nonneg_right (zero_le _))

/-- Monotonicity of `n • (-)` on `CuntzSemigroup A`. -/
lemma nsmul_le_nsmul_left {x y : CuntzSemigroup A} (h : x ≤ y) (n : ℕ) : n • x ≤ n • y :=
  nsmul_le_nsmul le_rfl h

/-- Order lifting from Cuntz subequivalence to `CuntzSemigroup A`. -/
lemma of_le_of_le {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    of a ha ≤ of b hb := (le_of_iff ha hb).mpr (CuntzSubequiv.of_le ha hab)

/-- Loewner monotonicity on $A_+$ induces order on `ofElem` in `CuntzSemigroup A`. -/
lemma ofElem_nonneg_le [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) :
    ofElem a ha ≤ ofElem b (ha.trans hab) :=
  of_le_of_le _ _ (OrderHomClass.mono (CompactStabilization.cornerToCompact A) hab)

/-- Adjoint symmetry $[x^* x] = [x x^*]$ in `CuntzSemigroup A`. -/
lemma ofStarMulSelf_comm (x : CompactStabilization A) :
    ofStarMulSelf x = ofStarMulSelf (star x) := by
  rw [ofStarMulSelf, ofStarMulSelf, of_eq_of_iff]
  simpa only [star_star] using cuntzEquiv_star_mul_self_comm x

/-- Square invariance $[a^2] = [a]$ in `CuntzSemigroup A`. -/
lemma of_mul_self {a : CompactStabilization A} (ha : 0 ≤ a) :
    of (a * a) (ha.isSelfAdjoint.mul_self_nonneg) = of a ha :=
  (of_eq_of_iff _ _).mpr (cuntzEquiv_mul_self ha).symm

/-- Fractional power invariance $[a^r] = [a]$ in `CuntzSemigroup A` for $r > 0$. -/
lemma of_rpow {a : CompactStabilization A} (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) :
    of (cfcₙ (fun t : ℝ ↦ max t 0 ^ r) a)
      (cfcₙ_nonneg fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) r) = of a ha :=
  (of_eq_of_iff _ _).mpr (cuntzEquiv_rpow ha hr).symm

/-- Nonzero scalar scaling invariance $[\|c\|^2 \cdot a] = [a]$ in `CuntzSemigroup A`. -/
lemma of_norm_sq_smul {a : CompactStabilization A} (ha : 0 ≤ a) {c : ℂ} (hc : c ≠ 0) :
    of ((‖c‖ ^ 2 : ℝ) • a) (smul_nonneg (sq_nonneg ‖c‖) ha) = of a ha :=
  (of_eq_of_iff _ _).mpr (cuntzEquiv_norm_sq_smul ha hc).symm

private lemma sqrt_mul_eq_zero_of_mul_eq_zero {x y : CompactStabilization A} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x * y = 0) : CFC.sqrt x * y = 0 := by
  rw [← norm_eq_zero]
  have h0 : star (CFC.sqrt x * y) * (CFC.sqrt x * y) = 0 := by
    rw [star_mul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, hy.isSelfAdjoint.star_eq]
    calc y * CFC.sqrt x * (CFC.sqrt x * y) = y * (CFC.sqrt x * CFC.sqrt x) * y := by noncomm_ring
      _ = y * (x * y) := by rw [CFC.sqrt_mul_sqrt_self x hx, mul_assoc]
      _ = 0 := by rw [hxy, mul_zero]
  nlinarith [norm_nonneg (CFC.sqrt x * y), show ‖CFC.sqrt x * y‖ * ‖CFC.sqrt x * y‖ = 0 by
    rw [← CStarRing.norm_star_mul_self, h0, norm_zero]]

/-- Orthogonal sum property: if $a, b \in (\mathcal{K} \otimes A)_+$ satisfy $a b = 0$, then
$[a + b] = [a] + [b]$ in `CuntzSemigroup A`. -/
theorem of_add_of_mul_eq_zero {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) : of (a + b) (add_nonneg ha hb) = of a ha + of b hb := by
  have flip {u v : CompactStabilization A} (hu : IsSelfAdjoint u) (hv : IsSelfAdjoint v)
      (h : u * v = 0) : v * u = 0 := by
    simpa [star_mul, hu.star_eq, hv.star_eq] using congrArg star h
  have hba := flip ha.isSelfAdjoint hb.isSelfAdjoint hab
  have hsa := sqrt_mul_eq_zero_of_mul_eq_zero ha hb hab
  have hsb := sqrt_mul_eq_zero_of_mul_eq_zero hb ha hba
  have has := flip (CFC.sqrt_nonneg b).isSelfAdjoint ha.isSelfAdjoint hsb
  have hba_s := flip (CFC.sqrt_nonneg a).isSelfAdjoint hb.isSelfAdjoint hsa
  rw [of_add_of, of_eq_of_iff, cuntzEquiv_iff]; refine ⟨?_, ?_⟩
  · let d := shiftLMap evenEmb (Function.Embedding.refl ℕ) (CFC.sqrt a) +
      shiftLMap oddEmb (Function.Embedding.refl ℕ) (CFC.sqrt b)
    have hconj : star d * (shiftHom evenEmb a + shiftHom oddEmb b) * d = (a + b) * (a + b) := by
      simp only [d, star_add, star_shiftLMap, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
        (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, shiftHom_apply, add_mul, mul_add,
        shiftLMap_mul_eq_zero disjoint_range_evenEmb_oddEmb,
        shiftLMap_mul_eq_zero disjoint_range_evenEmb_oddEmb.symm, shiftLMap_mul, add_zero, zero_add]
      rw [sqrt_mul_self_mul_sqrt ha, sqrt_mul_self_mul_sqrt hb, shiftLMap_refl, shiftLMap_refl,
        hab, hba, add_zero, zero_add]
    exact (cuntzEquiv_mul_self (add_nonneg ha hb)).subequiv_left.trans
      (hconj ▸ cuntzSubequiv_star_mul_mul _ d)
  · let r := Function.Embedding.refl ℕ
    let sa := shiftLMap r evenEmb (CFC.sqrt a); let sb := shiftLMap r oddEmb (CFC.sqrt b)
    have hr1 : shiftLMap evenEmb r (CFC.sqrt a) * (a + b) * sa = shiftHom evenEmb (a * a) := by
      conv_lhs => enter [1, 2]; rw [← shiftLMap_refl a, ← shiftLMap_refl b]
      rw [mul_add, shiftLMap_mul, shiftLMap_mul, hsa, map_zero, add_zero, shiftLMap_mul,
        sqrt_mul_self_mul_sqrt ha, shiftHom_apply]
    have hr2 : shiftLMap oddEmb r (CFC.sqrt b) * (a + b) * sb = shiftHom oddEmb (b * b) := by
      conv_lhs => enter [1, 2]; rw [← shiftLMap_refl a, ← shiftLMap_refl b]
      rw [mul_add, shiftLMap_mul, shiftLMap_mul, hsb, map_zero, zero_add, shiftLMap_mul,
        sqrt_mul_self_mul_sqrt hb, shiftHom_apply]
    have h12 : shiftLMap evenEmb r (CFC.sqrt a) * (a + b) * sb = 0 := by
      conv_lhs => enter [1, 2]; rw [← shiftLMap_refl a, ← shiftLMap_refl b]
      rw [mul_add, shiftLMap_mul, shiftLMap_mul, add_mul, shiftLMap_mul, shiftLMap_mul,
        mul_assoc (CFC.sqrt a) a, has, mul_zero, map_zero, zero_add, hsa, zero_mul, map_zero]
    have h21 : shiftLMap oddEmb r (CFC.sqrt b) * (a + b) * sa = 0 := by
      conv_lhs => enter [1, 2]; rw [← shiftLMap_refl a, ← shiftLMap_refl b]
      rw [mul_add, shiftLMap_mul, shiftLMap_mul, add_mul, shiftLMap_mul, shiftLMap_mul, hsb,
        zero_mul, map_zero, zero_add, mul_assoc (CFC.sqrt b) b, hba_s, mul_zero, map_zero]
    have hconj : star (sa + sb) * (a + b) * (sa + sb) =
        shiftHom evenEmb (a * a) + shiftHom oddEmb (b * b) := by
      rw [star_add, star_shiftLMap, star_shiftLMap, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
        (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, add_mul, mul_add, add_mul, add_mul,
        hr1, hr2, h12, h21, add_zero, zero_add]
    exact (cuntzSubequiv_shiftHom_add_shiftHom disjoint_range_evenEmb_oddEmb
      (cuntzEquiv_mul_self ha).subequiv_left (cuntzEquiv_mul_self hb).subequiv_left).trans
      (hconj ▸ cuntzSubequiv_star_mul_mul (a + b) (sa + sb))

private lemma of_add_le_add {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of (a + b) (add_nonneg ha hb) ≤ of a ha + of b hb := by
  rw [of_add_of, le_of_iff]; intro ε hε
  let δ := ε / 5; have hδ : 0 < δ := by positivity
  let f : ℝ → ℝ := ratSatFun δ; have hf_c : Continuous f := continuous_ratSatFun hδ
  have hf0 : f 0 = 0 := ratSatFun_zero δ; let e₁ := cfcₙ f a; let e₂ := cfcₙ f b
  have he₁ : IsSelfAdjoint e₁ := .cfcₙ; have he₂ : IsSelfAdjoint e₂ := .cfcₙ
  have happrox (x : CompactStabilization A) (hx : 0 ≤ x) :
      ‖star (cfcₙ f x) * x * cfcₙ f x - x‖ ≤ 2 * δ := by
    rw [(IsSelfAdjoint.cfcₙ : IsSelfAdjoint (cfcₙ f x)).star_eq]
    conv_lhs => enter [1, 1, 1, 2]; rw [← cfcₙ_id' ℝ x hx.isSelfAdjoint]
    conv_lhs => enter [1, 2]; rw [← cfcₙ_id' ℝ x hx.isSelfAdjoint]
    rw [← cfcₙ_mul f (fun t : ℝ ↦ t) x hf_c.continuousOn hf0 continuousOn_id rfl,
      ← cfcₙ_mul (fun t ↦ f t * t) f x (hf_c.mul continuous_id).continuousOn (by simp [hf0])
        hf_c.continuousOn hf0, ← cfcₙ_sub (fun t ↦ (f t * t) * f t) (fun t : ℝ ↦ t) x
        ((hf_c.mul continuous_id).mul hf_c).continuousOn (by simp [hf0]) continuousOn_id rfl]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg x hx t ht
    have hden : 0 < t + δ := by positivity
    rw [show (f t * t) * f t - t = -(δ * t * (2 * t + δ) / (t + δ) ^ 2) by
        simp only [f, ratSatFun_apply, max_eq_left ht0]; field_simp; ring,
      norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ δ * δ * (3 * t + 2 * δ) by positivity]
  let d := shiftLMap evenEmb (Function.Embedding.refl ℕ) e₁ +
    shiftLMap oddEmb (Function.Embedding.refl ℕ) e₂; refine ⟨d, ?_⟩
  rw [show star d * (shiftHom evenEmb a + shiftHom oddEmb b) * d - (a + b) =
      (star e₁ * a * e₁ - a) + (star e₂ * b * e₂ - b) by
    simp only [d, star_add, star_shiftLMap, he₁.star_eq, he₂.star_eq, shiftHom_apply, add_mul,
      mul_add, shiftLMap_mul_eq_zero disjoint_range_evenEmb_oddEmb,
      shiftLMap_mul_eq_zero disjoint_range_evenEmb_oddEmb.symm, shiftLMap_mul, add_zero, zero_add,
      shiftLMap_refl]; abel]
  have h1 := happrox a ha; have h2 := happrox b hb
  dsimp only [δ] at h1 h2; exact (norm_add_le _ _).trans_lt (by linarith)

section Functoriality

variable {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Covariant functoriality $\mathrm{Cu}(\varphi) : \mathrm{Cu}(A) \to_+ \mathrm{Cu}(B)$ of a
non-unital $*$-homomorphism $\varphi : A \to^{\star} B$. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : CuntzSemigroup A →+ CuntzSemigroup B where
  toFun x := Quotient.liftOn x.toQuot
    (fun a ↦ of (CompactStabilization.map φ a.1) (map_nonneg (CompactStabilization.map φ) a.2))
    fun _ _ hab ↦ (of_eq_of_iff _ _).mpr ((cuntzPositiveSetoid_rel_iff.mp hab).map _)
  map_zero' := by rw [zero_def]; change of (CompactStabilization.map φ 0) _ = 0; simp
  map_add' x y := by
    induction x with | h a ha => induction y with | h b hb =>
    change of (CompactStabilization.map φ (shiftHom _ a + shiftHom _ b)) _ =
      of (CompactStabilization.map φ a) _ + of (CompactStabilization.map φ b) _
    rw [of_add_of, of_eq_of_iff, map_add, ← NonUnitalStarAlgHom.comp_apply,
      ← NonUnitalStarAlgHom.comp_apply, map_comp_shiftHom, map_comp_shiftHom]
    exact CuntzEquiv.refl (add_nonneg
      (shiftHom_nonneg _ (map_nonneg (CompactStabilization.map φ) ha))
      (shiftHom_nonneg _ (map_nonneg (CompactStabilization.map φ) hb)))

/-- Evaluation of `CuntzSemigroup.map φ` on a quotient class `of a ha`. -/
@[simp] lemma map_of (φ : A →⋆ₙₐ[ℂ] B) (a : CompactStabilization A) (ha : 0 ≤ a) :
    map φ (of a ha) =
      of (CompactStabilization.map φ a) (map_nonneg (CompactStabilization.map φ) ha) := by rfl

/-- Evaluation of `CuntzSemigroup.map φ` on an algebra element class `ofElem a ha`. -/
@[simp] lemma map_ofElem [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
    [StarOrderedRing B] (φ : A →⋆ₙₐ[ℂ] B) (a : A) (ha : 0 ≤ a) :
    map φ (ofElem a ha) = ofElem (φ a) (map_nonneg φ ha) := by
  simp only [ofElem, map_of, of_eq_of_iff]
  rw [← NonUnitalStarAlgHom.comp_apply, CompactStabilization.map_comp_cornerToCompact]
  exact CuntzEquiv.refl (map_nonneg (CompactStabilization.cornerToCompact B) (map_nonneg φ ha))

/-- Evaluation of `CuntzSemigroup.map φ` on a projection class `ofProjection p hp`. -/
@[simp] lemma map_ofProjection (φ : A →⋆ₙₐ[ℂ] B) (p : CompactStabilization A)
    (hp : IsStarProjection p) :
    map φ (ofProjection p hp) =
      ofProjection (CompactStabilization.map φ p) (hp.map (CompactStabilization.map φ)) := by rfl

/-- `CuntzSemigroup.map φ` is monotone. -/
lemma map_mono (φ : A →⋆ₙₐ[ℂ] B) : Monotone (map φ) := by
  intro x y hxy; induction x with | h a ha => induction y with | h b hb =>
  rw [map_of, map_of, le_of_iff]; rw [le_of_iff] at hxy
  exact hxy.map (CompactStabilization.map φ)

/-- Functoriality on identity: `map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id _`. -/
@[simp] lemma map_id :
    map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (CuntzSemigroup A) := by
  ext x; induction x with | h a ha => simp [CompactStabilization.map_id]

/-- Functoriality on composition: `map (ψ.comp φ) = (map ψ).comp (map φ)`. -/
@[simp] lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext x; induction x with | h a ha => simp [CompactStabilization.map_comp]

private lemma map_comp_symm_eq {e : A ≃⋆ₐ[ℂ] B} (x : CuntzSemigroup A) :
    map e.symm.toNonUnitalStarAlgHom (map e.toNonUnitalStarAlgHom x) = x := by
  have hc := congrFun (congrArg DFunLike.coe
    (map_comp e.symm.toNonUnitalStarAlgHom e.toNonUnitalStarAlgHom)) x
  have hid : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ A := NonUnitalStarAlgHom.ext fun a ↦ by simp
  simpa [hid] using hc.symm

/-- Order-additive isomorphism $\mathrm{Cu}(e) : \mathrm{Cu}(A) \simeq_{+o} \mathrm{Cu}(B)$
induced by a $*$-isomorphism $e : A \simeq_{\star a} B$. -/
def mapEquiv (e : A ≃⋆ₐ[ℂ] B) : CuntzSemigroup A ≃+o CuntzSemigroup B where
  toFun := map e.toNonUnitalStarAlgHom; invFun := map e.symm.toNonUnitalStarAlgHom
  left_inv := map_comp_symm_eq; right_inv := map_comp_symm_eq (e := e.symm)
  map_add' := map_add (map e.toNonUnitalStarAlgHom)
  map_le_map_iff' {x y} := ⟨fun h ↦ by
    simpa only [map_comp_symm_eq] using map_mono e.symm.toNonUnitalStarAlgHom h,
    fun h ↦ map_mono e.toNonUnitalStarAlgHom h⟩

/-- Evaluation formula for `CuntzSemigroup.mapEquiv e`. -/
@[simp] lemma mapEquiv_apply (e : A ≃⋆ₐ[ℂ] B) (x : CuntzSemigroup A) :
    mapEquiv e x = map e.toNonUnitalStarAlgHom x := by rfl

/-- Symmetry of `CuntzSemigroup.mapEquiv`. -/
@[simp] lemma mapEquiv_symm (e : A ≃⋆ₐ[ℂ] B) : (mapEquiv e).symm = mapEquiv e.symm :=
  DFunLike.coe_injective rfl

end Functoriality

end Carrier

/-! ### The Way-Below Relation $\ll$, Compactness of Projections, and Continuity -/

section WayBelowSection

open CompactStabilization (disjoint_range_evenEmb_oddEmb shiftHom shiftHom_nonneg
  cutDown_shiftHom_add_shiftHom)

variable {A : Type*} [NonUnitalCStarAlgebra A]

private lemma map_cutDown {C D : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
    (ψ : C →⋆ₙₐ[ℂ] D) {a : CompactStabilization C} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    CompactStabilization.map ψ (cutDown ε a) = cutDown ε (CompactStabilization.map ψ a) := by
  rw [cutDown_def, cutDown_def]
  exact (CompactStabilization.map ψ).map_cfcₙ (cutFun ε) a (continuous_cutFun ε).continuousOn
    (cutFun_zero_of_nonneg hε) (map_continuous _) ha.isSelfAdjoint (map_nonneg _ ha).isSelfAdjoint

private lemma cutDown_cuntzSubequiv_of_inr_sub_le {E : Type*} [NonUnitalCStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {x y : E} (hx : 0 ≤ x) {δ ε : ℝ} (hδ : 0 < δ)
    (hδε : δ < ε) (hxy : (x : Unitization ℂ E) - δ • (1 : Unitization ℂ E) ≤ y) :
    CuntzSubequiv (cutDown ε x) y := by
  have hε : 0 < ε := hδ.trans hδε
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (cutFun ε t / max (t - δ) (ε - δ))
  have hden (t : ℝ) : 0 < max (t - δ) (ε - δ) := lt_of_lt_of_le (sub_pos.mpr hδε) (le_max_right _ _)
  have hf_c : Continuous f := Real.continuous_sqrt.comp <| Continuous.div (continuous_cutFun ε)
    ((continuous_id.sub continuous_const).max continuous_const) fun t ↦ ne_of_gt (hden t)
  have hf0 : f 0 = 0 := by dsimp [f]; rw [cutFun_zero_of_nonneg hε.le, zero_div, Real.sqrt_zero]
  let c : E := cfcₙ f x; have hc : 0 ≤ c := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hconj_eq : (c : Unitization ℂ E) * ((x : Unitization ℂ E) - δ • (1 : Unitization ℂ E)) *
      (c : Unitization ℂ E) = ((cutDown ε x : E) : Unitization ℂ E) := by
    have hx1_sa : IsSelfAdjoint (x : Unitization ℂ E) := hx.isSelfAdjoint.inr ℂ
    dsimp only [c]; rw [Unitization.real_cfcₙ_eq_cfc_inr x f hf0,
      show δ • (1 : Unitization ℂ E) = cfc (fun _ : ℝ ↦ δ) (x : Unitization ℂ E) by
        rw [cfc_const δ (x : Unitization ℂ E) hx1_sa, Algebra.algebraMap_eq_smul_one]]
    conv_rhs => rw [cutDown_def, Unitization.real_cfcₙ_eq_cfc_inr x (cutFun ε)
      (cutFun_zero_of_nonneg hε.le)]
    conv_lhs => enter [1, 2, 1]; rw [← cfc_id' ℝ (x : Unitization ℂ E) hx1_sa]
    rw [← cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ δ) (x : Unitization ℂ E) continuousOn_id
        continuousOn_const, ← cfc_mul f (fun t ↦ t - δ) (x : Unitization ℂ E) hf_c.continuousOn
        (continuous_id.sub continuous_const).continuousOn,
      ← cfc_mul (fun t ↦ f t * (t - δ)) f (x : Unitization ℂ E)
        (hf_c.mul (continuous_id.sub continuous_const)).continuousOn hf_c.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    rw [show f t * (t - δ) * f t = (f t * f t) * (t - δ) by ring,
      Real.mul_self_sqrt (div_nonneg (cutFun_nonneg ε t) (hden t).le)]
    by_cases htε : t ≤ ε
    · rw [cutFun_apply, max_eq_right (sub_nonpos.mpr htε), zero_div, zero_mul]
    · push Not at htε; rw [max_eq_left (show ε - δ ≤ t - δ by linarith), cutFun_apply,
        max_eq_left (show 0 ≤ t - ε by linarith), div_mul_cancel₀ _ (ne_of_gt (by linarith))]
  have hle_inr : ((cutDown ε x : E) : Unitization ℂ E) ≤
      ((star c * y * c : E) : Unitization ℂ E) := by
    have hconj := (hc.isSelfAdjoint.inr ℂ).conjugate_le_conjugate hxy; rw [hconj_eq] at hconj
    simpa [Unitization.inr_mul, Unitization.inr_star, hc.isSelfAdjoint.star_eq] using hconj
  exact (CuntzSubequiv.of_le (cutDown_nonneg ε x)
    (Unitization.inr_le_inr_iff.mp hle_inr)).trans (cuntzSubequiv_star_mul_mul y c)

private lemma cutDown_cuntzSubequiv_of_norm_sub_lt {E : Type*} [NonUnitalCStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {ε : ℝ} (hxy : ‖x - y‖ < ε) : CuntzSubequiv (cutDown ε x) y := by
  let δ := (‖x - y‖ + ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [norm_nonneg (x - y), hxy]
  have h1 := ((hx.isSelfAdjoint.sub hy.isSelfAdjoint).inr ℂ).le_algebraMap_norm_self
  rw [Unitization.norm_inr, Unitization.inr_sub, Algebra.algebraMap_eq_smul_one] at h1
  have hle1 := h1.trans (smul_le_smul_of_nonneg_right (show ‖x - y‖ ≤ δ by dsimp [δ]; linarith)
    zero_le_one)
  exact cutDown_cuntzSubequiv_of_inr_sub_le hx hδ (by dsimp [δ]; linarith)
    (sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hle1).trans_eq (add_comm _ _)))

private lemma cutDown_cuntzSubequiv_of_cuntzSubequiv {b b' : CompactStabilization A}
    (hb' : 0 ≤ b') (hbb' : CuntzSubequiv b b') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ CuntzSubequiv (cutDown ε b) (cutDown δ b') := by
  obtain ⟨d, hd⟩ := hbb' (ε / 2) (half_pos hε)
  let δ := ε / (4 * (‖d‖ ^ 2 + 1)); have hδ : 0 < δ := by positivity
  have hne : ‖d‖ ^ 2 + 1 ≠ 0 := by positivity
  have hterm : ‖star d * (b' - cutDown δ b') * d‖ ≤ ε / 4 :=
    calc ‖star d * (b' - cutDown δ b') * d‖ ≤ ‖star d‖ * ‖b' - cutDown δ b'‖ * ‖d‖ := norm_mul₃_le
      _ = ‖d‖ ^ 2 * ‖cutDown δ b' - b'‖ := by rw [norm_star, norm_sub_rev]; ring
      _ ≤ (‖d‖ ^ 2 + 1) * δ := mul_le_mul (by linarith)
          (norm_cutDown_sub_self_le hb' hδ.le) (norm_nonneg _) (by positivity)
      _ = ε / 4 := by dsimp [δ]; field_simp
  have hdist : ‖b - star d * cutDown δ b' * d‖ < ε := by
    rw [show b - star d * cutDown δ b' * d =
        (b - star d * b' * d) + star d * (b' - cutDown δ b') * d by simp [mul_sub, sub_mul]]
    exact (norm_add_le _ _).trans_lt (by rw [norm_sub_rev b (star d * b' * d)]; linarith)
  exact ⟨δ, hδ, (cutDown_cuntzSubequiv_of_norm_sub_lt (hbb'.nonneg_left hb')
    (star_left_conjugate_nonneg (cutDown_nonneg δ b') d) hdist).trans
    (cuntzSubequiv_star_mul_mul (cutDown δ b') d)⟩

/-- Compact-containment (way-below) relation $x \ll y$ in $\mathrm{Cu}(A)$: for every positive
representative $b \in (\mathcal{K} \otimes A)_+$ with $[b] = y$, there exists $\varepsilon > 0$
such that $x \le [(b - \varepsilon)_+]$. -/
@[expose] def WayBelow (x y : CuntzSemigroup A) : Prop :=
  ∀ (b : CompactStabilization A) (hb : 0 ≤ b), of b hb = y →
    ∃ ε : ℝ, 0 < ε ∧ x ≤ of (cutDown ε b) (cutDown_nonneg ε b)

/-- Definitional unfolding of `CuntzSemigroup.WayBelow`. -/
lemma wayBelow_def (x y : CuntzSemigroup A) : WayBelow x y = ∀ (b : CompactStabilization A)
    (hb : 0 ≤ b), of b hb = y → ∃ ε : ℝ, 0 < ε ∧ x ≤ of (cutDown ε b) (cutDown_nonneg ε b) := rfl

/-- Characterization of `CuntzSemigroup.WayBelow`. -/
lemma wayBelow_iff {x y : CuntzSemigroup A} : WayBelow x y ↔ ∀ (b : CompactStabilization A)
    (hb : 0 ≤ b), of b hb = y → ∃ ε : ℝ, 0 < ε ∧ x ≤ of (cutDown ε b) (cutDown_nonneg ε b) :=
  Iff.rfl

/-- Representative-independent characterization of $x \ll [b]$ via cut-downs of a single fixed
representative $b \in (\mathcal{K} \otimes A)_+$. -/
theorem wayBelow_iff_exists_cutDown {x : CuntzSemigroup A} {b : CompactStabilization A}
    (hb : 0 ≤ b) :
    WayBelow x (of b hb) ↔ ∃ ε : ℝ, 0 < ε ∧ x ≤ of (cutDown ε b) (cutDown_nonneg ε b) := by
  refine ⟨fun h ↦ h b hb rfl, fun ⟨ε, hε, hx⟩ b' hb' hbb' ↦ ?_⟩
  obtain ⟨δ, hδ, hcut⟩ := cutDown_cuntzSubequiv_of_cuntzSubequiv hb'
    ((of_eq_of_iff hb' hb).mp hbb').subequiv_right hε
  exact ⟨δ, hδ, hx.trans ((le_of_iff _ _).mpr hcut)⟩

/-- Compact containment implies order: $x \ll y \implies x \le y$. -/
theorem WayBelow.le {x y : CuntzSemigroup A} (h : WayBelow x y) : x ≤ y := by
  induction y with | h b hb =>
  obtain ⟨ε, hε, hle⟩ := h b hb rfl
  exact hle.trans ((le_of_iff _ _).mpr (cuntzSubequiv_cutDown hb hε.le))

/-- Every strict cut-down $[(a - \varepsilon)_+]$ is way below $[a]$. -/
theorem wayBelow_cutDown (a : CompactStabilization A) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    WayBelow (of (cutDown ε a) (cutDown_nonneg ε a)) (of a ha) :=
  (wayBelow_iff_exists_cutDown ha).mpr ⟨ε, hε, le_rfl⟩

/-- Order compatibility of `WayBelow`: $x' \le x \ll y \le y' \implies x' \ll y'$. -/
theorem WayBelow.mono {x' x y y' : CuntzSemigroup A} (hx : x' ≤ x) (hxy : WayBelow x y)
    (hy : y ≤ y') : WayBelow x' y' := by
  induction y with | h b hb => induction y' with | h b' hb' =>
  obtain ⟨ε, hε, hle⟩ := (wayBelow_iff_exists_cutDown hb).mp hxy; rw [le_of_iff] at hy
  obtain ⟨δ, hδ, hcut⟩ := cutDown_cuntzSubequiv_of_cuntzSubequiv hb' hy hε
  exact (wayBelow_iff_exists_cutDown hb').mpr
    ⟨δ, hδ, hx.trans (hle.trans ((le_of_iff _ _).mpr hcut))⟩

/-- Zero is way below every element: $0 \ll y$. -/
lemma WayBelow.zero_left (y : CuntzSemigroup A) : WayBelow 0 y := by
  induction y with | h b hb => exact (wayBelow_iff_exists_cutDown hb).mpr ⟨1, one_pos, zero_le _⟩

/-- Additivity of `WayBelow`:
$x_1 \ll y_1 \land x_2 \ll y_2 \implies x_1 + x_2 \ll y_1 + y_2$. -/
theorem WayBelow.add {x₁ x₂ y₁ y₂ : CuntzSemigroup A}
    (h₁ : WayBelow x₁ y₁) (h₂ : WayBelow x₂ y₂) : WayBelow (x₁ + x₂) (y₁ + y₂) := by
  induction y₁ with | h b₁ hb₁ => induction y₂ with | h b₂ hb₂ =>
  obtain ⟨ε₁, hε₁, hx₁⟩ := (wayBelow_iff_exists_cutDown hb₁).mp h₁
  obtain ⟨ε₂, hε₂, hx₂⟩ := (wayBelow_iff_exists_cutDown hb₂).mp h₂
  let ε := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
  have hcut (b : CompactStabilization A) {ε' : ℝ} (hε' : ε ≤ ε') :
      of (cutDown ε' b) (cutDown_nonneg ε' b) ≤ of (cutDown ε b) (cutDown_nonneg ε b) := by
    rw [le_of_iff, show cutDown ε' b = cutDown (ε' - ε) (cutDown ε b) by
      rw [cutDown_cutDown b hε.le (sub_nonneg.mpr hε'), add_sub_cancel]]
    exact cuntzSubequiv_cutDown (cutDown_nonneg ε b) (sub_nonneg.mpr hε')
  rw [of_add_of, wayBelow_iff_exists_cutDown
    (add_nonneg (shiftHom_nonneg _ hb₁) (shiftHom_nonneg _ hb₂))]
  refine ⟨ε, hε, (add_le_add (hx₁.trans (hcut b₁ (min_le_left _ _)))
    (hx₂.trans (hcut b₂ (min_le_right _ _)))).trans ?_⟩
  rw [of_add_of, le_of_iff,
    cutDown_shiftHom_add_shiftHom disjoint_range_evenEmb_oddEmb hb₁ hb₂ hε.le]
  exact CuntzSubequiv.refl (add_nonneg (shiftHom_nonneg _ (cutDown_nonneg _ _))
    (shiftHom_nonneg _ (cutDown_nonneg _ _)))

/-- Interpolation property for `WayBelow`:
$x \ll y \implies \exists z,\, x \ll z \land z \ll y$. -/
theorem WayBelow.interpolant {x y : CuntzSemigroup A} (h : WayBelow x y) :
    ∃ z : CuntzSemigroup A, WayBelow x z ∧ WayBelow z y := by
  induction y with | h b hb =>
  obtain ⟨ε, hε, hx⟩ := (wayBelow_iff_exists_cutDown hb).mp h
  refine ⟨of (cutDown (ε / 2) b) (cutDown_nonneg (ε / 2) b), ?_,
    wayBelow_cutDown b hb (half_pos hε)⟩
  rw [wayBelow_iff_exists_cutDown (cutDown_nonneg (ε / 2) b)]
  refine ⟨ε / 2, half_pos hε, hx.trans_eq ?_⟩
  rw [of_eq_of_iff, cutDown_cutDown b (half_pos hε).le (half_pos hε).le, add_halves]
  exact CuntzEquiv.refl (cutDown_nonneg ε b)

/-- Every projection class $[p]$ is compact in $\mathrm{Cu}(A)$: $[p] \ll [p]$. -/
theorem wayBelow_ofProjection (p : CompactStabilization A) (hp : IsStarProjection p) :
    WayBelow (ofProjection p hp) (ofProjection p hp) := by
  rw [ofProjection, wayBelow_iff_exists_cutDown hp.nonneg]; refine ⟨1 / 2, by norm_num, ?_⟩
  have hcut : cutDown (1 / 2) p = ((2⁻¹ : ℝ) • p) := by
    rw [cutDown_def, ← cfcₙ_const_mul_id (2⁻¹ : ℝ) p hp.isSelfAdjoint]
    refine cfcₙ_congr fun t ht ↦ ?_
    rcases hp.isIdempotentElem.quasispectrum_subset ℝ ht with ht0 | ht1
    · rw [Set.mem_singleton_iff.mp ht0, cutFun_zero_of_nonneg (by norm_num), mul_zero]
    · rw [Set.mem_singleton_iff.mp ht1, cutFun_apply]; norm_num
  have hnorm : ((2⁻¹ : ℝ) • p) = (‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 : ℝ) • p := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]
  have hne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := by
    simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  exact (show of (cutDown (1 / 2) p) (cutDown_nonneg (1 / 2) p) = of p hp.nonneg by
    rw [of_eq_of_iff, hcut, hnorm]; exact (cuntzEquiv_norm_sq_smul hp.nonneg hne).symm).ge

/-- Order detection by compact containment: $(\forall x' \ll x,\, x' \le y) \implies x \le y$. -/
theorem le_of_forall_wayBelow {x y : CuntzSemigroup A}
    (h : ∀ x' : CuntzSemigroup A, WayBelow x' x → x' ≤ y) : x ≤ y := by
  induction x with | h a ha => induction y with | h b hb =>
  rw [le_of_iff]; exact cuntzSubequiv_of_forall_cutDown ha fun ε hε ↦
    (le_of_iff _ _).mp (h _ (wayBelow_cutDown a ha hε))

/-- Covariant preservation of `WayBelow` by non-unital $*$-homomorphisms. -/
theorem map_wayBelow {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    {x y : CuntzSemigroup A} (h : WayBelow x y) : WayBelow (map φ x) (map φ y) := by
  induction x with | h a ha => induction y with | h b hb =>
  obtain ⟨ε, hε, hx⟩ := (wayBelow_iff_exists_cutDown hb).mp h
  rw [map_of, map_of, wayBelow_iff_exists_cutDown (map_nonneg (CompactStabilization.map φ) hb)]
  refine ⟨ε, hε, ?_⟩; have hmap := map_mono φ hx; rw [map_of, map_of] at hmap
  simpa only [map_cutDown φ hb hε.le] using hmap

/-- $*$-isomorphisms preserve and reflect `WayBelow`. -/
lemma mapEquiv_wayBelow_iff {B : Type*} [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B)
    {x y : CuntzSemigroup A} : WayBelow (mapEquiv e x) (mapEquiv e y) ↔ WayBelow x y :=
  ⟨fun h ↦ by
      simpa only [← mapEquiv_apply, ← mapEquiv_symm, OrderAddMonoidIso.symm_apply_apply]
        using map_wayBelow e.symm.toNonUnitalStarAlgHom h,
    fun h ↦ map_wayBelow e.toNonUnitalStarAlgHom h⟩

end WayBelowSection

end CuntzSemigroup

/-! ### Almost Unperforatedness, Almost Divisibility, and Failure on $\mathcal{K}(H)$ -/

section DivisibilityAndUnperforation

open CompactStabilization (evenEmb oddEmb evenEmb_apply oddEmb_apply disjoint_range_evenEmb_oddEmb
  shiftHom shiftHom_nonneg shiftHom_single cutDown_shiftHom_add_shiftHom)

/-- Almost unperforatedness of a non-unital $C^*$-algebra `A`: whenever $k, n \in \mathbb{N}$
satisfy $n < k$ and $k x \le n y$ in $\mathrm{Cu}(A)$, one has $x \le y$. -/
@[expose] def IsAlmostUnperforated (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (k n : ℕ), n < k → ∀ x y : CuntzSemigroup A, k • x ≤ n • y → x ≤ y

/-- Definitional unfolding of `IsAlmostUnperforated`. -/
lemma isAlmostUnperforated_def (A : Type*) [NonUnitalCStarAlgebra A] : IsAlmostUnperforated A =
    ∀ (k n : ℕ), n < k → ∀ x y : CuntzSemigroup A, k • x ≤ n • y → x ≤ y := rfl

/-- Characterization of `IsAlmostUnperforated`. -/
lemma isAlmostUnperforated_iff {A : Type*} [NonUnitalCStarAlgebra A] : IsAlmostUnperforated A ↔
    ∀ (k n : ℕ), n < k → ∀ x y : CuntzSemigroup A, k • x ≤ n • y → x ≤ y := Iff.rfl

/-- Successor characterization of almost unperforatedness:
`IsAlmostUnperforated A ↔ ∀ k x y, (k + 1) • x ≤ k • y → x ≤ y`. -/
theorem isAlmostUnperforated_iff_succ {A : Type*} [NonUnitalCStarAlgebra A] :
    IsAlmostUnperforated A ↔ ∀ (k : ℕ) (x y : CuntzSemigroup A), (k + 1) • x ≤ k • y → x ≤ y :=
  ⟨fun h k x y hxy ↦ h (k + 1) k (Nat.lt_succ_self k) x y hxy, fun h _ n hnk x y hxy ↦
    h n x y ((CuntzSemigroup.nsmul_le_nsmul (Nat.succ_le_of_lt hnk) le_rfl).trans hxy)⟩

private lemma denseRange_compactStabilization_map {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Surjective φ) :
    DenseRange (CompactStabilization.map φ) := by
  classical
  rw [denseRange_iff_closure_range]; refine Set.eq_univ_of_univ_subset
    ((CompactStabilization.denseRange_ofFinMat B).closure_eq.symm ▸ closure_mono ?_)
  rintro _ ⟨Y, rfl⟩; let g : B → A := fun b ↦ if b = 0 then 0 else Function.surjInv hφ b
  have hφg (b : B) : φ (g b) = b := by by_cases hb : b = 0 <;> simp [g, hb, Function.surjInv_eq]
  refine ⟨∑ p ∈ Y.toFinsupp.support, CompactStabilization.single A p.1 p.2 (g (Y.toFinsupp p)),
    ?_⟩
  rw [map_sum]; conv_rhs => rw [FinMat.sum_single Y, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    (CompactStabilization.map_single φ p.1 p.2 (g (Y.toFinsupp p))).trans (by rw [hφg]; rfl)

private lemma exists_cutDown_nsmul {A : Type*} [NonUnitalCStarAlgebra A] (k : ℕ)
    (a : CompactStabilization A) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ak : CompactStabilization A) (hak : 0 ≤ ak),
      k • CuntzSemigroup.of a ha = CuntzSemigroup.of ak hak ∧
      k • CuntzSemigroup.of (cutDown ε a) (cutDown_nonneg ε a) =
        CuntzSemigroup.of (cutDown ε ak) (cutDown_nonneg ε ak) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨ak, hak, hk1, hk2⟩
    refine ⟨shiftHom evenEmb ak + shiftHom oddEmb a, add_nonneg (shiftHom_nonneg _ hak)
      (shiftHom_nonneg _ ha), by rw [succ_nsmul, hk1, CuntzSemigroup.of_add_of], ?_⟩
    rw [succ_nsmul, hk2, CuntzSemigroup.of_add_of, CuntzSemigroup.of_eq_of_iff,
      cutDown_shiftHom_add_shiftHom disjoint_range_evenEmb_oddEmb hak ha hε.le]
    exact CuntzEquiv.refl (add_nonneg (shiftHom_nonneg _ (cutDown_nonneg _ _))
      (shiftHom_nonneg _ (cutDown_nonneg _ _)))

private lemma cutDown_le_add_ker_of_surjective {C D : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] [NonUnitalCStarAlgebra D] (ψ : C →⋆ₙₐ[ℂ] D)
    (hψ : Function.Surjective ψ) {u v : C} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : CuntzSubequiv (ψ u) (ψ v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : C) (_ : 0 ≤ k) (d : C),
      ψ k = 0 ∧ CuntzSubequiv (cutDown ε u) (star d * v * d + k) := by
  obtain ⟨d', hd'⟩ := huv (ε / 2) (half_pos hε); obtain ⟨d, rfl⟩ := hψ d'
  let w : C := u - star d * v * d
  have hw_sa : IsSelfAdjoint w :=
    hu.isSelfAdjoint.sub (star_left_conjugate_nonneg hv d).isSelfAdjoint
  let q := TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker ψ) w
  have hnorm_q : ‖q‖ < ε / 2 := by
    have hiso : ‖ψ.quotientKerHom q‖ = ‖q‖ := by
      simpa [dist_zero_right] using (NonUnitalStarAlgHom.isometry_quotientKerHom ψ).dist_eq q 0
    rw [← hiso, NonUnitalStarAlgHom.quotientKerHom_mk ψ w]
    simpa [w, map_sub, map_mul, map_star, norm_sub_rev] using hd'
  obtain ⟨m, hm_mk, hm_norm⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt q (sub_pos.mpr hnorm_q)
  let k0 : C := w - m; have hk0_ker : ψ k0 = 0 := (TwoSidedIdeal.mem_ker ψ).mp
    (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (by simp only [k0, map_sub, hm_mk, q, sub_self]))
  let k1 : C := ((2⁻¹ : ℝ) : ℂ) • (k0 + star k0)
  have hk1_ker : ψ k1 = 0 := by simp [k1, hk0_ker, map_star]
  have hk1_sa : IsSelfAdjoint k1 := by
    rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
      star_add, star_star, add_comm]
  have hnorm_wk1 : ‖w - k1‖ < ε := by
    have h2 : w = ((2⁻¹ : ℝ) : ℂ) • (w + star w) := by
      rw [hw_sa.star_eq, ← two_smul ℂ w, smul_smul]; norm_num
    rw [show w - k1 = ((2⁻¹ : ℝ) : ℂ) • (m + star m) by
        nth_rw 1 [h2]; simp only [k1, k0, star_sub, smul_add, smul_sub]; abel,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    calc (2⁻¹ : ℝ) * ‖m + star m‖ ≤ (2⁻¹ : ℝ) * (‖m‖ + ‖star m‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖m‖ := by rw [norm_star]; ring
      _ < ε := (hm_norm.trans_eq (add_sub_cancel _ _)).trans (half_lt_self hε)
  let k : C := cfcₙ (fun t : ℝ ↦ max t 0) k1; have hk1_le_k : k1 ≤ k := by
    conv_lhs => rw [← cfcₙ_id' ℝ k1 hk1_sa]
    exact cfcₙ_mono (fun t _ ↦ le_max_left t 0) continuousOn_id
      (continuous_id.max continuous_const).continuousOn rfl (by simp)
  let δ := (‖w - k1‖ + ε) / 2; have hδ : 0 < δ := by positivity
  have h1 := ((hw_sa.sub hk1_sa).inr ℂ).le_algebraMap_norm_self
  rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one] at h1
  have h2 : (u : Unitization ℂ C) - ((star d * v * d + k1 : C) : Unitization ℂ C) ≤
      δ • (1 : Unitization ℂ C) := by
    rw [show (u : Unitization ℂ C) - ((star d * v * d + k1 : C) : Unitization ℂ C) =
        ((w - k1 : C) : Unitization ℂ C) by
      simp only [w, Unitization.inr_sub, Unitization.inr_add]; abel]
    exact h1.trans (smul_le_smul_of_nonneg_right (by dsimp [δ]; linarith) zero_le_one)
  refine ⟨k, cfcₙ_nonneg fun t _ ↦ le_max_right t 0, d, ?_,
    CuntzSemigroup.cutDown_cuntzSubequiv_of_inr_sub_le hu hδ (by dsimp [δ]; linarith)
      ((sub_le_iff_le_add.mpr (add_comm _ (δ • (1 : Unitization ℂ C)) ▸
        sub_le_iff_le_add.mp h2)).trans
        (Unitization.inr_le_inr_iff.mpr (add_le_add_right hk1_le_k (star d * v * d))))⟩
  rw [ψ.map_cfcₙ (fun t : ℝ ↦ max t 0) k1 (continuous_id.max continuous_const).continuousOn
    (by simp) (map_continuous ψ) hk1_sa (by simp [hk1_ker]), hk1_ker, cfcₙ_apply_zero]

/-- Surjective non-unital $*$-homomorphisms preserve almost unperforatedness. -/
theorem IsAlmostUnperforated.of_surjective_map {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (hA : IsAlmostUnperforated A) (φ : A →⋆ₙₐ[ℂ] B)
    (hφ : Function.Surjective φ) : IsAlmostUnperforated B := by
  intro k n hnk x y hxy; by_cases hn0 : n = 0
  · subst hn0; exact (one_nsmul x ▸ (CuntzSemigroup.nsmul_le_nsmul hnk le_rfl).trans
      (by simpa using hxy)).trans (CuntzSemigroup.zero_le y)
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0; let ψ := CompactStabilization.map φ
    have hψ_surj : Function.Surjective ψ :=
      NonUnitalStarAlgHom.surjective_of_denseRange (denseRange_compactStabilization_map φ hφ)
    have lift_elem (z : CuntzSemigroup B) : ∃ zt, CuntzSemigroup.map φ zt = z := by
      induction z with | h c hc =>
      obtain ⟨r, hr⟩ := hψ_surj (CFC.sqrt c)
      refine ⟨CuntzSemigroup.of (star r * r) (star_mul_self_nonneg r), ?_⟩
      rw [CuntzSemigroup.map_of, CuntzSemigroup.of_eq_of_iff, show ψ (star r * r) = c by
        rw [map_mul, map_star, hr, (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq,
          CFC.sqrt_mul_sqrt_self c hc]]; exact CuntzEquiv.refl hc
    obtain ⟨xtilde, rfl⟩ := lift_elem x; obtain ⟨ytilde, rfl⟩ := lift_elem y
    induction xtilde with | h a ha => induction ytilde with | h b hb =>
    refine CuntzSemigroup.le_of_forall_wayBelow fun x' hx' ↦ ?_
    obtain ⟨ε, hε, hx'le⟩ := (CuntzSemigroup.wayBelow_iff_exists_cutDown
      (map_nonneg ψ ha)).mp (by simpa [CuntzSemigroup.map_of] using hx')
    refine hx'le.trans ?_; obtain ⟨ak, hak, hka, hcut_ka⟩ := exists_cutDown_nsmul k a ha hε
    obtain ⟨bn, hbn, hnb, _⟩ := exists_cutDown_nsmul n b hb hε
    have hsub_B : CuntzSubequiv (ψ ak) (ψ bn) := by
      have h1 : CuntzSemigroup.map φ (CuntzSemigroup.of ak hak) ≤
          CuntzSemigroup.map φ (CuntzSemigroup.of bn hbn) := by
        rw [← hka, ← hnb, map_nsmul, map_nsmul]; exact hxy
      simpa [CuntzSemigroup.map_of] using h1
    obtain ⟨k0, hk0, d, hk0_ker, hcut_sub⟩ :=
      cutDown_le_add_ker_of_surjective ψ hψ_surj hak hbn hsub_B hε
    have hle_k0 : CuntzSemigroup.of k0 hk0 ≤ n • CuntzSemigroup.of k0 hk0 := by
      simpa only [one_nsmul] using CuntzSemigroup.nsmul_le_nsmul hn_pos le_rfl
    have hle_A : k • CuntzSemigroup.of (cutDown ε a) (cutDown_nonneg ε a) ≤
        n • (CuntzSemigroup.of b hb + CuntzSemigroup.of k0 hk0) := by
      rw [hcut_ka]; calc CuntzSemigroup.of (cutDown ε ak) (cutDown_nonneg ε ak)
          ≤ CuntzSemigroup.of (star d * bn * d + k0) _ :=
            (CuntzSemigroup.le_of_iff _ _).mpr hcut_sub
        _ ≤ CuntzSemigroup.of (star d * bn * d) (star_left_conjugate_nonneg hbn d) +
              CuntzSemigroup.of k0 hk0 := CuntzSemigroup.of_add_le_add _ hk0
        _ ≤ n • CuntzSemigroup.of b hb + CuntzSemigroup.of k0 hk0 := by
            rw [hnb]; exact CuntzSemigroup.add_le_add
              ((CuntzSemigroup.le_of_iff _ _).mpr (cuntzSubequiv_star_mul_mul bn d)) le_rfl
        _ ≤ n • (CuntzSemigroup.of b hb + CuntzSemigroup.of k0 hk0) := by
            rw [nsmul_add]; exact CuntzSemigroup.add_le_add le_rfl hle_k0
    have hmap := CuntzSemigroup.map_mono φ (hA k n hnk _ _ hle_A)
    rw [map_add, CuntzSemigroup.map_of, CuntzSemigroup.map_of, CuntzSemigroup.map_of,
      show CuntzSemigroup.of (CompactStabilization.map φ k0) (map_nonneg _ hk0) = 0 from
        (CuntzSemigroup.of_eq_zero_iff _).mpr hk0_ker, add_zero] at hmap
    change CuntzSemigroup.of (cutDown ε (CompactStabilization.map φ a)) _ ≤
      CuntzSemigroup.map φ (CuntzSemigroup.of b hb)
    rw [CuntzSemigroup.map_of]; simpa only [← CuntzSemigroup.map_cutDown φ ha hε.le] using hmap

/-- Invariance of almost unperforatedness under $*$-isomorphisms. -/
theorem isAlmostUnperforated_iff_of_starAlgEquiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    IsAlmostUnperforated A ↔ IsAlmostUnperforated B :=
  ⟨fun h ↦ h.of_surjective_map e.toNonUnitalStarAlgHom e.surjective,
   fun h ↦ h.of_surjective_map e.symm.toNonUnitalStarAlgHom e.symm.surjective⟩

/-- Almost divisibility of a non-unital $C^*$-algebra `A`: whenever $x' \ll x$ in
$\mathrm{Cu}(A)$ and $n \ge 1$, there exists $y \in \mathrm{Cu}(A)$ with $n y \le x$ and
$x' \le (n + 1) y$. -/
@[expose] def IsAlmostDivisible (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ x' x : CuntzSemigroup A, CuntzSemigroup.WayBelow x' x → ∀ n : ℕ, 0 < n →
    ∃ y : CuntzSemigroup A, n • y ≤ x ∧ x' ≤ (n + 1) • y

/-- Definitional unfolding of `IsAlmostDivisible`. -/
lemma isAlmostDivisible_def (A : Type*) [NonUnitalCStarAlgebra A] : IsAlmostDivisible A =
    ∀ x' x : CuntzSemigroup A, CuntzSemigroup.WayBelow x' x → ∀ n : ℕ, 0 < n →
      ∃ y : CuntzSemigroup A, n • y ≤ x ∧ x' ≤ (n + 1) • y := rfl

/-- Characterization of `IsAlmostDivisible`. -/
lemma isAlmostDivisible_iff {A : Type*} [NonUnitalCStarAlgebra A] : IsAlmostDivisible A ↔
    ∀ x' x : CuntzSemigroup A, CuntzSemigroup.WayBelow x' x → ∀ n : ℕ, 0 < n →
      ∃ y : CuntzSemigroup A, n • y ≤ x ∧ x' ≤ (n + 1) • y := Iff.rfl

private lemma isAlmostDivisible_of_starAlgEquiv {C D : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D] (f : C ≃⋆ₐ[ℂ] D) (hC : IsAlmostDivisible C) :
    IsAlmostDivisible D := by
  intro x' x hwb n hn; let E := CuntzSemigroup.mapEquiv f
  have hwb0 : CuntzSemigroup.WayBelow (E.symm x') (E.symm x) := by
    rw [← CuntzSemigroup.mapEquiv_wayBelow_iff f]
    simpa only [E, OrderAddMonoidIso.apply_symm_apply] using hwb
  obtain ⟨y0, hny, hx'y⟩ := hC (E.symm x') (E.symm x) hwb0 n hn
  exact ⟨E y0, by simpa [map_nsmul] using OrderHomClass.mono E hny,
    by simpa [map_nsmul] using OrderHomClass.mono E hx'y⟩

/-- Invariance of almost divisibility under $*$-isomorphisms. -/
theorem isAlmostDivisible_iff_of_starAlgEquiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) : IsAlmostDivisible A ↔ IsAlmostDivisible B :=
  ⟨isAlmostDivisible_of_starAlgEquiv e, isAlmostDivisible_of_starAlgEquiv e.symm⟩

private abbrev L2Seq (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℕ ↦ H) 2

private abbrev l2Single {H : Type*} [NormedAddCommGroup H] (k : ℕ) (v : H) : L2Seq H :=
  lp.single (E := fun _ : ℕ ↦ H) 2 k v

private abbrev CompactOps (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ContinuousLinearMap.compactTwoSidedIdeal ℂ H

section L2Rep

open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def blockOp (i j : ℕ) (T : H →L[ℂ] H) : L2Seq H →L[ℂ] L2Seq H :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i).comp
    (T.comp (lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 j))

private lemma blockOp_apply (i j : ℕ) (T : H →L[ℂ] H) (v : L2Seq H) :
    blockOp i j T v = l2Single i (T (v j)) := rfl

private lemma blockOp_zero (i j : ℕ) : blockOp i j (0 : H →L[ℂ] H) = 0 :=
  ContinuousLinearMap.ext fun _ ↦ lp.ext (funext fun _ ↦ by simp [blockOp_apply])

private lemma blockOp_sum {ι : Type*} (s : Finset ι) (i l : ℕ) (f : ι → H →L[ℂ] H) :
    blockOp i l (∑ j ∈ s, f j) = ∑ j ∈ s, blockOp i l (f j) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_; rw [sum_apply]
  change (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i) ((∑ j ∈ s, f j) (v l)) =
    ∑ j ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i) (f j (v l))
  rw [sum_apply, map_sum]

private lemma blockOp_mul (i j k l : ℕ) (T₁ T₂ : H →L[ℂ] H) :
    blockOp i j T₁ * blockOp k l T₂ = if j = k then blockOp i l (T₁ * T₂) else 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_; change blockOp i j T₁ (blockOp k l T₂ v) = _
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact lp.ext (funext fun _ ↦ by simp [blockOp_apply, lp.single_apply])
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
    exact lp.ext (funext fun _ ↦ by simp [blockOp_apply, lp.single_apply, Ne.symm hjk])

private lemma hasFiniteRange_rankOne (u v : H) :
    ((rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hfactor : ((rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (ContinuousLinearMap.toSpanSingleton ℂ u).toLinearMap ∘ₗ (innerSL ℂ v).toLinearMap := rfl
  rw [hfactor]; exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

private lemma blockOp_rankOne_diag (e : H) (k : ℕ) :
    blockOp k k (rankOne ℂ e e) = rankOne ℂ (l2Single k e) (l2Single k e) := by
  refine ContinuousLinearMap.ext fun z ↦ lp.ext (funext fun _ ↦ ?_)
  have hin : ⟪e, (z : L2Seq H) k⟫_ℂ = ⟪l2Single k e, z⟫_ℂ :=
    (lp.inner_single_left (i := k) (a := e) (f := z)).symm
  simp [blockOp_apply, rankOne_apply, lp.single_apply, hin]

variable [CompleteSpace H]

private lemma star_blockOp (i j : ℕ) (T : H →L[ℂ] H) :
    star (blockOp i j T) = blockOp j i (star T) := by
  refine ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℂ fun _ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    blockOp_apply, blockOp_apply, lp.inner_single_left, lp.inner_single_right,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint]

private def coeMatHom (N : ℕ) :
    CStarMatrix (Fin N) (Fin N) (CompactOps H) →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) (H →L[ℂ] H) :=
  { toFun := fun M ↦ M.map Subtype.val, map_zero' := by ext i j; rfl,
    map_add' := fun _ _ ↦ by ext i j; rfl, map_smul' := fun _ _ ↦ by ext i j; rfl,
    map_star' := fun _ ↦ by ext i j; simp [CStarMatrix.star_apply, TwoSidedIdeal.coe_star],
    map_mul' := fun _ _ ↦ by ext i j; simp [CStarMatrix.mul_apply] }

private def cstarMatL2Hom (N : ℕ) :
    CStarMatrix (Fin N) (Fin N) (H →L[ℂ] H) →⋆ₙₐ[ℂ] (L2Seq H →L[ℂ] L2Seq H) where
  toFun M := ∑ i : Fin N, ∑ j : Fin N, blockOp i.1 j.1 (M i j)
  map_zero' := by simp [blockOp_zero]
  map_add' _ _ := by
    simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [blockOp_apply, lp.single_add]
  map_smul' _ _ := by
    simp_rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      ContinuousLinearMap.ext fun _ ↦ lp.ext (funext fun _ ↦ by
        simp [blockOp_apply, CStarMatrix.smul_apply, lp.single_apply])
  map_star' M := by
    simp_rw [CStarMatrix.star_apply]; rw [Finset.sum_comm, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (star_blockOp j.1 i.1 (M j i)).symm
  map_mul' M₁ M₂ := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, blockOp_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ j : Fin N, ∑ l : Fin N, blockOp i.1 l.1 (M₁ i j * M₂ j l)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [CStarMatrix.mul_apply, blockOp_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; symm
      exact (Finset.sum_eq_single j (fun k _ hkj ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [show j.1 ≠ k.1 from fun h ↦ hkj (Fin.ext h).symm])
        (fun h0 ↦ (h0 (Finset.mem_univ j)).elim)).trans (Finset.sum_congr rfl fun _ _ ↦ by simp)

private lemma cstarMatL2Hom_injective (N : ℕ) : Function.Injective (cstarMatL2Hom (H := H) N) := by
  intro M₁ M₂ hM; ext i j w
  have heval (M : CStarMatrix (Fin N) (Fin N) (H →L[ℂ] H)) :
      (cstarMatL2Hom (H := H) N M (l2Single j.1 w)) i.1 = M i j w := by
    simp only [cstarMatL2Hom, NonUnitalStarAlgHom.coe_mk, sum_apply, lp.coeFn_sum,
      Finset.sum_apply, blockOp_apply, lp.single_apply]
    rw [Finset.sum_eq_single i _ (fun h0 ↦ (h0 (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single j (fun _ _ hj ↦ by simp [show j.1 ≠ _ from fun h ↦
          hj (Fin.ext h).symm]) (fun h0 ↦ (h0 (Finset.mem_univ _)).elim)]; simp
    · intro i₁ _ hi₁; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [show i.1 ≠ i₁.1 from fun h ↦ hi₁ (Fin.ext h).symm]
  exact (heval M₁).symm.trans ((congrArg (fun T : L2Seq H →L[ℂ] L2Seq H ↦
    (T (l2Single j.1 w)) i.1) hM).trans (heval M₂))

private def finMatL2Add (X : FinMat (CompactOps H)) : L2Seq H →L[ℂ] L2Seq H :=
  cstarMatL2Hom (H := H) X.bound (coeMatHom (H := H) X.bound (X.toMatrix X.bound))

private lemma cstarMatL2Hom_toMatrix_eq_sum (X : FinMat (CompactOps H)) {M : ℕ} (hM : X.bound ≤ M) :
    cstarMatL2Hom (H := H) M (coeMatHom (H := H) M (X.toMatrix M)) =
      ∑ p ∈ X.toFinsupp.support, blockOp p.1 p.2 (X.toFinsupp p).1 := by
  simp only [cstarMatL2Hom, coeMatHom, NonUnitalStarAlgHom.coe_mk, CStarMatrix.map_apply,
    FinMat.toMatrix_apply]
  have hin (i : ℕ) : (∑ j : Fin M, blockOp i j.1 (X.toFinsupp (i, j.1)).1) =
      ∑ j ∈ Finset.range M, blockOp i j (X.toFinsupp (i, j)).1 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ blockOp i j (X.toFinsupp (i, j)).1) M
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin M, blockOp i j.1 (X.toFinsupp (i, j)).1) M]
  simp_rw [hin, ← Finset.sum_product']; symm
  refine Finset.sum_subset (fun p hp ↦ ?_) fun p _ hp ↦ ?_
  · have hlt := FinMat.lt_bound_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hlt.1.trans_le hM),
      Finset.mem_range.mpr (hlt.2.trans_le hM)⟩
  · rw [Finsupp.notMem_support_iff.mp hp]; exact blockOp_zero _ _

private lemma cstarMatL2Hom_toMatrix (X : FinMat (CompactOps H)) {N : ℕ} (hN : X.bound ≤ N) :
    cstarMatL2Hom (H := H) N (coeMatHom (H := H) N (X.toMatrix N)) = finMatL2Add X :=
  (cstarMatL2Hom_toMatrix_eq_sum X hN).trans (cstarMatL2Hom_toMatrix_eq_sum X le_rfl).symm

private def finMatL2Hom : FinMat (CompactOps H) →⋆ₙₐ[ℂ] (L2Seq H →L[ℂ] L2Seq H) where
  toFun := finMatL2Add; map_zero' := by simp [finMatL2Add, FinMat.bound_zero, cstarMatL2Hom]
  map_add' X Y := by
    rw [← cstarMatL2Hom_toMatrix (X + Y) (FinMat.bound_add_le X Y), ← cstarMatL2Hom_toMatrix X
      (le_max_left _ _), ← cstarMatL2Hom_toMatrix Y (le_max_right _ _), FinMat.toMatrix_add,
      map_add, map_add]
  map_smul' c X := by
    rw [← cstarMatL2Hom_toMatrix (c • X) (FinMat.bound_smul_le c X),
      ← cstarMatL2Hom_toMatrix X le_rfl, FinMat.toMatrix_smul, map_smul, map_smul]; rfl
  map_star' X := by
    rw [← cstarMatL2Hom_toMatrix (star X) (FinMat.bound_star X), ← cstarMatL2Hom_toMatrix X le_rfl,
      FinMat.toMatrix_star, map_star, map_star]
  map_mul' X Y := by
    rw [← cstarMatL2Hom_toMatrix (X * Y) (FinMat.bound_mul_le X Y), ← cstarMatL2Hom_toMatrix X
      (le_max_left _ _), ← cstarMatL2Hom_toMatrix Y (le_max_right _ _),
      FinMat.toMatrix_mul (le_max_left _ _) (le_max_right _ _), map_mul, map_mul]

private def compactL2Hom : CompactStabilization (CompactOps H) →⋆ₙₐ[ℂ] (L2Seq H →L[ℂ] L2Seq H) :=
  CompactStabilization.lift (finMatL2Hom (H := H))

private lemma compactL2Hom_single (i j : ℕ) (T : CompactOps H) :
    compactL2Hom (H := H) (CompactStabilization.single _ i j T) = blockOp i j T.1 := by
  let X := FinMat.single i j T
  rw [compactL2Hom, show CompactStabilization.single _ i j T = CompactStabilization.ofFinMat _ X by
    rfl, CompactStabilization.lift_ofFinMat]; change finMatL2Add X = blockOp i j T.1
  rw [finMatL2Add, cstarMatL2Hom_toMatrix_eq_sum X le_rfl]
  by_cases hT : T = 0 <;>
    simp [X, FinMat.single_toFinsupp, hT, Finsupp.support_single, blockOp_zero]

private lemma compactL2Hom_isometry : Isometry (compactL2Hom (H := H)) := by
  let K := CompactOps H
  let _ : PartialOrder K := CStarAlgebra.spectralOrder K
  let _ : StarOrderedRing K := CStarAlgebra.spectralOrderedRing K
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder (H →L[ℂ] H)
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)
  let _ : PartialOrder (L2Seq H →L[ℂ] L2Seq H) := CStarAlgebra.spectralOrder (L2Seq H →L[ℂ] L2Seq H)
  let _ : StarOrderedRing (L2Seq H →L[ℂ] L2Seq H) :=
    CStarAlgebra.spectralOrderedRing (L2Seq H →L[ℂ] L2Seq H)
  refine AddMonoidHomClass.isometry_of_norm (compactL2Hom (H := H)) fun x ↦ ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_norm.comp (map_continuous (compactL2Hom (H := H))))
      continuous_norm
  | ih X =>
    let N := X.bound
    have heq : compactL2Hom (H := H) (CompactStabilization.ofFinMat K X) =
        cstarMatL2Hom (H := H) N (coeMatHom (H := H) N (X.toMatrix N)) := by
      rw [compactL2Hom, CompactStabilization.lift_ofFinMat]; rfl
    calc ‖compactL2Hom (H := H) (CompactStabilization.ofFinMat K X)‖
        = ‖cstarMatL2Hom (H := H) N (coeMatHom (H := H) N (X.toMatrix N))‖ := congrArg norm heq
      _ = ‖coeMatHom (H := H) N (X.toMatrix N)‖ :=
          NonUnitalStarAlgHom.norm_map _ (cstarMatL2Hom_injective (H := H) N) _
      _ = ‖X.toMatrix N‖ :=
          NonUnitalStarAlgHom.norm_map _ (CStarMatrix.map_injective Subtype.val_injective) _
      _ = ‖CompactStabilization.cornerMat K N (X.toMatrix N)‖ := by
          simpa [dist_zero_right] using
            ((CompactStabilization.cornerMat_isometry K N).dist_eq (X.toMatrix N) 0).symm
      _ = ‖CompactStabilization.ofFinMat K X‖ := by
          change ‖CompactStabilization.ofFinMat K (FinMat.ofMatrix N (X.toMatrix N))‖ = _
          rw [FinMat.ofMatrix_toMatrix le_rfl]

private lemma compactL2Hom_exists_conj_eq_rankOne (e : H)
    {b : CompactStabilization (CompactOps H)} (hb : 0 ≤ b) (hb_ne : b ≠ 0) :
    ∃ Dhat : CompactStabilization (CompactOps H),
      compactL2Hom (H := H) (star Dhat * b * Dhat) = rankOne ℂ (l2Single 0 e) (l2Single 0 e) := by
  let K := CompactOps H; let Θ := compactL2Hom (H := H); let r := CFC.sqrt b
  have hr_ne : Θ r ≠ 0 := fun hr0 ↦ hb_ne ((compactL2Hom_isometry (H := H)).injective <| by
    rw [(CFC.sqrt_mul_sqrt_self b hb).symm, map_mul, hr0, mul_zero, map_zero])
  obtain ⟨w, hw⟩ : ∃ w : L2Seq H, Θ r w ≠ 0 := by
    by_contra hall; push Not at hall; exact hr_ne (ContinuousLinearMap.ext hall)
  have htend : Tendsto (fun N ↦ Θ r (∑ k ∈ Finset.range N, l2Single k (w k))) atTop (𝓝 (Θ r w)) :=
    (Θ r).continuous.continuousAt.tendsto.comp (lp.hasSum_single (by norm_num) w).tendsto_sum_nat
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Θ r (∑ k ∈ Finset.range N, l2Single k (w k)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hw (tendsto_nhds_unique htend (tendsto_const_nhds.congr fun N ↦ (hall N).symm))
  let wN : L2Seq H := ∑ k ∈ Finset.range N, l2Single k (w k)
  let α : ℂ := ((‖Θ r wN‖⁻¹ : ℝ) : ℂ); let u : L2Seq H := α • wN
  have hnorm_r_u : ‖Θ r u‖ = 1 := by
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN)
  have hinner_u : ⟪u, Θ b u⟫_ℂ = 1 := by
    calc ⟪u, Θ b u⟫_ℂ = ⟪u, (star (Θ r) * Θ r) u⟫_ℂ := by
          rw [← map_star, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, ← map_mul,
            CFC.sqrt_mul_sqrt_self b hb]
      _ = ⟪Θ r u, Θ r u⟫_ℂ := by rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm_r_u]; norm_num
  have hmem (k : ℕ) : rankOne ℂ (α • w k) e ∈ K :=
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
      (hasFiniteRange_rankOne (α • w k) e).isCompactOperator
  let Dhat : CompactStabilization K := ∑ k ∈ Finset.range N,
    CompactStabilization.single K k 0 ⟨rankOne ℂ (α • w k) e, hmem k⟩
  have hΘDhat : Θ Dhat = rankOne ℂ u (l2Single 0 e) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_; dsimp only [Dhat]; rw [map_sum, sum_apply]
    have hterm (k : ℕ) : Θ (CompactStabilization.single K k 0
          ⟨rankOne ℂ (α • w k) e, hmem k⟩) z = ⟪l2Single 0 e, z⟫_ℂ • (α • l2Single k (w k)) := by
      rw [compactL2Hom_single, blockOp_apply, rankOne_apply,
        (lp.inner_single_left (i := 0) (a := e) (f := z)).symm]
      change (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 k)
        (⟪l2Single 0 e, z⟫_ℂ • (α • w k)) = _; rw [map_smul, map_smul]; rfl
    simp_rw [hterm]; simp only [← Finset.smul_sum]; rfl
  refine ⟨Dhat, ?_⟩; rw [map_mul, map_mul, map_star, hΘDhat]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
    rankOne_apply, rankOne_apply, map_smul (Θ b), inner_smul_right, hinner_u, mul_one]
  exact (rankOne_apply (l2Single 0 e) (l2Single 0 e) z).symm

private lemma norm_sub_rankOne_ge_one {e : H} (he : ‖e‖ = 1) (W : L2Seq H →L[ℂ] L2Seq H) :
    1 ≤ ‖star W * rankOne ℂ (l2Single 0 e) (l2Single 0 e) * W -
      (rankOne ℂ (l2Single 0 e) (l2Single 0 e) + rankOne ℂ (l2Single 1 e) (l2Single 1 e))‖ := by
  let e₀ : L2Seq H := l2Single 0 e; let e₁ : L2Seq H := l2Single 1 e
  let P₀ : L2Seq H →L[ℂ] L2Seq H := rankOne ℂ e₀ e₀
  let Q₂ : L2Seq H →L[ℂ] L2Seq H := P₀ + rankOne ℂ e₁ e₁
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single, he]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single, he]
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, lp.inner_single_left, lp.single_apply]
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, lp.inner_single_left, lp.single_apply]
  have hQ₂_e0 : Q₂ e₀ = e₀ := by
    simp [Q₂, P₀, rankOne_apply, h10, inner_self_eq_norm_sq_to_K, he0_norm]
  have hQ₂_e1 : Q₂ e₁ = e₁ := by
    simp [Q₂, P₀, rankOne_apply, h01, inner_self_eq_norm_sq_to_K, he1_norm]
  have hex_z : ∃ z : L2Seq H, ‖z‖ = 1 ∧ Q₂ z = z ∧ P₀ (W z) = 0 := by
    by_cases h00 : ⟪e₀, W e₀⟫_ℂ = 0
    · exact ⟨e₀, he0_norm, hQ₂_e0, by simp [P₀, rankOne_apply, h00]⟩
    · let z₀ := ⟪e₀, W e₁⟫_ℂ • e₀ - ⟪e₀, W e₀⟫_ℂ • e₁
      have hz₀_ne : z₀ ≠ 0 := by
        intro h0; have hin := congrArg (fun u ↦ ⟪e₁, u⟫_ℂ) h0
        have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he1_norm]; norm_num
        simp only [z₀, inner_sub_right, inner_smul_right, h10, h11, mul_zero, mul_one, zero_sub,
          inner_zero_right, neg_eq_zero] at hin; exact h00 hin
      let z := ((‖z₀‖⁻¹ : ℝ) : ℂ) • z₀
      refine ⟨z, by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)],
        by simp only [z, z₀, map_smul, map_sub, hQ₂_e0, hQ₂_e1], ?_⟩
      simp [P₀, rankOne_apply, show ⟪e₀, W z⟫_ℂ = 0 by
        simp only [z, z₀, map_smul, map_sub, inner_smul_right, inner_sub_right]; ring]
  obtain ⟨z, hz_norm, hQ₂z, hPWz⟩ := hex_z
  have hcontra : (star W * P₀ * W - Q₂) z = -z := by
    simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hPWz, map_zero, hQ₂z, zero_sub]
  calc (1 : ℝ) = ‖-z‖ := by rw [norm_neg, hz_norm]
    _ = ‖(star W * P₀ * W - Q₂) z‖ := congrArg norm hcontra.symm
    _ ≤ ‖star W * P₀ * W - Q₂‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖star W * P₀ * W - Q₂‖ := by rw [hz_norm, mul_one]

end L2Rep

/-- On every nontrivial complex Hilbert space $H$, the compact operator algebra $\mathcal{K}(H)$
is not almost divisible. -/
theorem not_isAlmostDivisible_compactTwoSidedIdeal (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ IsAlmostDivisible (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) := by
  intro hdiv; let K := CompactOps H; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let e : H := (‖v₀‖⁻¹ : ℂ) • v₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)
  let p₀₀ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e e
  have hp₀₀_proj : IsStarProjection p₀₀ := InnerProductSpace.isStarProjection_rankOne_self he
  let p₀ : K := ⟨p₀₀, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
    (hasFiniteRange_rankOne e e).isCompactOperator⟩
  have hp₀ : IsStarProjection p₀ := by
    rw [isStarProjection_iff, IsIdempotentElem, isSelfAdjoint_iff]
    exact ⟨Subtype.ext hp₀₀_proj.isIdempotentElem.eq, Subtype.ext hp₀₀_proj.isSelfAdjoint.star_eq⟩
  let p : CompactStabilization K := CompactStabilization.cornerToCompact K p₀
  have hp : IsStarProjection p := hp₀.map (CompactStabilization.cornerToCompact K)
  obtain ⟨y, h2y, hx3y⟩ := hdiv (CuntzSemigroup.ofProjection p hp)
    (CuntzSemigroup.ofProjection p hp) (CuntzSemigroup.wayBelow_ofProjection p hp) 2 (by norm_num)
  induction y with | h b hb =>
  let e₀ : L2Seq H := l2Single 0 e
  let P₀ : L2Seq H →L[ℂ] L2Seq H := InnerProductSpace.rankOne ℂ e₀ e₀
  have hΘp : compactL2Hom (H := H) p = P₀ := by
    rw [show p = CompactStabilization.single K 0 0 p₀ from
      CompactStabilization.cornerToCompact_apply p₀, compactL2Hom_single]
    exact blockOp_rankOne_diag e 0
  have hb_ne : b ≠ 0 := by
    intro hb0; subst hb0; rw [CuntzSemigroup.of_zero hb, nsmul_zero] at hx3y
    have hP0 : P₀ = 0 := by
      rw [← hΘp, (CuntzSemigroup.of_eq_zero_iff hp.nonneg).mp
        (le_antisymm hx3y (CuntzSemigroup.zero_le _)), map_zero]
    have hn : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single, he]
    have he0 : P₀ e₀ = e₀ := by
      simp [P₀, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hn]
    rw [show e₀ = 0 by rw [← he0, hP0, zero_apply], norm_zero] at hn; exact one_ne_zero hn.symm
  obtain ⟨Dhat, hDhat⟩ := compactL2Hom_exists_conj_eq_rankOne e hb hb_ne
  have hxp : CuntzSemigroup.ofProjection p hp ≤ CuntzSemigroup.of b hb := by
    change CuntzSemigroup.of p hp.nonneg ≤ CuntzSemigroup.of b hb
    rw [CuntzSemigroup.le_of_iff,
      ← (compactL2Hom_isometry (H := H)).injective (hDhat.trans hΘp.symm)]
    exact cuntzSubequiv_star_mul_mul b Dhat
  have h2le : CuntzSemigroup.ofProjection p hp + CuntzSemigroup.ofProjection p hp ≤
      CuntzSemigroup.ofProjection p hp := by
    simpa only [two_nsmul] using (CuntzSemigroup.nsmul_le_nsmul_left hxp 2).trans h2y
  rw [CuntzSemigroup.ofProjection, CuntzSemigroup.of_add_of, CuntzSemigroup.le_of_iff] at h2le
  obtain ⟨d, hd⟩ := h2le 1 zero_lt_one
  have hΘ_2p : compactL2Hom (H := H) (shiftHom evenEmb p + shiftHom oddEmb p) =
      P₀ + InnerProductSpace.rankOne ℂ (l2Single 1 e) (l2Single 1 e) := by
    rw [show p = CompactStabilization.single K 0 0 p₀ from
      CompactStabilization.cornerToCompact_apply p₀, map_add, shiftHom_single, shiftHom_single,
      evenEmb_apply, oddEmb_apply, mul_zero, compactL2Hom_single, compactL2Hom_single,
      blockOp_rankOne_diag e 0, blockOp_rankOne_diag e 1]
  have hW_lt : ‖star (compactL2Hom (H := H) d) * P₀ * compactL2Hom (H := H) d -
      (P₀ + InnerProductSpace.rankOne ℂ (l2Single 1 e) (l2Single 1 e))‖ < 1 := by
    rw [← hΘ_2p, ← hΘp, ← map_star (compactL2Hom (H := H)) d,
      ← map_mul (compactL2Hom (H := H)) (star d) p,
      ← map_mul (compactL2Hom (H := H)) (star d * p) d, ← map_sub (compactL2Hom (H := H))]
    exact (NonUnitalStarAlgHom.norm_apply_le (compactL2Hom (H := H)) _).trans_lt hd
  linarith [norm_sub_rankOne_ge_one he (compactL2Hom (H := H) d)]

end DivisibilityAndUnperforation

end CStarAlgebra
