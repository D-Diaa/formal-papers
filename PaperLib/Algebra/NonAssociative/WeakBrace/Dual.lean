module

public import PaperLib.Algebra.NonAssociative.WeakBrace.Basic
public import PaperLib.Algebra.YangBaxter.QuasiBijective
import PaperLib.GroupTheory.Semigroup.StrongSemilattice
import Mathlib.Tactic.Ring

/-!
# Dual Weak Left Braces, Quasi-Non-Degeneracy, and Deformed Solutions

This module develops the theory of **dual weak left braces**—weak left braces whose multiplicative
inverse semigroup is also Clifford ($a \cdot a^* = a^* \cdot a$)—on top of
`PaperLib.Algebra.NonAssociative.WeakBrace.Basic` and `PaperLib.Algebra.YangBaxter.QuasiBijective`.

## Main declarations

- `PaperLib.WeakLeftBrace.idempotent_mul_eq_add`, `PaperLib.WeakLeftBrace.lambdaFun_mul_star`,
  `PaperLib.WeakLeftBrace.lambdaFun_star_mul`,
  `PaperLib.WeakLeftBrace.isQuasiBijective_toBraidSolution`.
- `PaperLib.WeakLeftBrace.DualWeakLeftBrace`, `PaperLib.WeakLeftBrace.toDualWeakLeftBrace`,
  `PaperLib.WeakLeftBrace.DualWeakLeftBrace.isCliffordSemigroup`,
  `PaperLib.SkewLeftBrace.AsWeakBrace.instDualWeakLeftBrace`,
  `PaperLib.TrivialWeakLeftBrace.dualWeakLeftBrace`,
  `PaperLib.AlmostTrivialWeakLeftBrace.dualWeakLeftBrace`,
  `PaperLib.OppositeWeakLeftBrace.instDualWeakLeftBrace`.
- `PaperLib.WeakLeftBrace.DualWeakLeftBrace.isQuasiNondegenerate_toBraidSolution`.
- `PaperLib.WeakLeftBrace.DualWeakLeftBrace.deformedDistributiveSet`,
  `PaperLib.WeakLeftBrace.DualWeakLeftBrace.idempotents_subset_deformedDistributiveSet`,
  `PaperLib.WeakLeftBrace.DualWeakLeftBrace.deformedSolution`,
  `PaperLib.WeakLeftBrace.DualWeakLeftBrace.deformedSolution_of_mem_idempotents`,
  `PaperLib.WeakLeftBrace.DualWeakLeftBrace.isYBESolution_deformedSolution_iff`.
- Concrete separation theorems (in `PaperLib.WeakLeftBrace` / `DualWeakLeftBrace`):
  `exists_nontrivial_strongSemilattice_dualWeakLeftBrace`,
  `exists_nontrivial_deformedDistributiveSet_strict_between`,
  `brandtFiveWeakBrace_quasiBijective_not_quasiLeftNondegenerate`.

All proofs use only standard Lean axioms.
-/

public section

namespace PaperLib

/-! ### 1. Additional `WeakLeftBrace` Calculus and Quasi-Bijectivity -/

namespace WeakLeftBrace
section ExtraLemmas
variable {S : Type*} [WeakLeftBrace S]

/-- Left multiplication by an idempotent coincides with left addition in any weak left brace. -/
theorem idempotent_mul_eq_add {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    e * a = e + a := by
  have he_m : e * e = e := InverseSemigroup.mem_idempotents_iff.mp he
  have he_a : e ∈ AddInverseSemigroup.idempotents S :=
    mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have he_add : e + e = e := AddInverseSemigroup.mem_idempotents_iff.mp he_a
  have he_neg : -e = e := AddInverseSemigroup.neg_eq_self_of_mem_idempotents he_a
  have he_comm : ∀ x : S, e + x = x + e :=
    AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) e he_add
  have h1 : e * (e + a) = e * a := by
    rw [mul_add, he_m, AddInverseSemigroup.sub_eq_add_neg, he_neg, he_add,
      mul_eq_add_lambdaFun e a, ← add_assoc, he_add]
  have hu : (e + a) * star (e + a) = e * (a * star a) := by
    rw [mul_star_self, AddInverseSemigroup.neg_add_rev, he_neg, add_assoc (-a) e (e + a),
      ← add_assoc e e a, he_add, ← add_assoc (-a) e a, ← he_comm (-a), add_assoc,
      ← mul_star_self, add_eq_mul_of_mem_idempotents he
        (InverseSemigroup.mul_star_self_mem_idempotents a)]
  have h2 : e * (e + a) = e + a := by
    calc e * (e + a)
      _ = e * ((e + a) * star (e + a) * (e + a)) := by rw [InverseSemigroup.mul_star_mul_self]
      _ = (e * ((e + a) * star (e + a))) * (e + a) := (mul_assoc _ _ _).symm
      _ = ((e + a) * star (e + a)) * (e + a) := by rw [hu, ← mul_assoc, he_m]
      _ = e + a := InverseSemigroup.mul_star_mul_self (e + a)
  exact h1.symm.trans h2

/-- Action of $\lambda_{a \cdot a^*}$ as left addition by $-a + a$. -/
theorem lambdaFun_mul_star (a b : S) : lambdaFun (a * star a) b = (-a + a) + b := by
  have hId := InverseSemigroup.mul_star_self_mem_idempotents a
  have hId_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr hId
  rw [lambdaFun_apply, idempotent_mul_eq_add hId,
    AddInverseSemigroup.neg_eq_self_of_mem_idempotents hId_a, ← add_assoc,
    AddInverseSemigroup.mem_idempotents_iff.mp hId_a, mul_star_self]

/-- Action of $\lambda_{a^* \cdot a}$ as left addition by $a^* \cdot a$. -/
theorem lambdaFun_star_mul (a b : S) : lambdaFun (star a * a) b = (star a * a) + b := by
  have hId := InverseSemigroup.star_mul_self_mem_idempotents a
  have hId_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr hId
  rw [lambdaFun_apply, idempotent_mul_eq_add hId,
    AddInverseSemigroup.neg_eq_self_of_mem_idempotents hId_a, ← add_assoc,
    AddInverseSemigroup.mem_idempotents_iff.mp hId_a]

/-- The braid solution of any weak left brace is quasi-bijective, with commuting Yang--Baxter
inverse `WeakLeftBrace.toBraidSolutionOp S`. -/
theorem isQuasiBijective_toBraidSolution :
    YangBaxter.IsQuasiBijective (toBraidSolution S) :=
  (YangBaxter.isQuasiBijective_iff _).mpr
    ⟨toBraidSolutionOp S, isYBESolution_toBraidSolutionOp,
      (YangBaxter.isCommInverse_iff _ _).mpr
        ⟨toBraidSolution_comp_op_comp_self, op_comp_toBraidSolution_comp_op,
          toBraidSolution_comp_op_comm⟩⟩

end ExtraLemmas
end WeakLeftBrace

/-! ### 2. `WeakLeftBrace.DualWeakLeftBrace` Class and Canonical Bridges -/

namespace WeakLeftBrace

/-- A **dual weak left brace** is a weak left brace whose multiplicative inverse semigroup is
Clifford, equivalently satisfying $a \cdot a^* = a^* \cdot a$ for all $a \in S$. -/
class DualWeakLeftBrace (S : Type*) extends PaperLib.WeakLeftBrace S where
  /-- Multiplicative Clifford condition $a \cdot a^* = a^* \cdot a$. -/
  mul_star_eq_star_mul : ∀ a : S, a * star a = star a * a

/-- Promote a weak left brace whose multiplicative semigroup is Clifford to a
`WeakLeftBrace.DualWeakLeftBrace`. -/
@[expose, instance_reducible]
def toDualWeakLeftBrace {S : Type*} [PaperLib.WeakLeftBrace S]
    (hC : Semigroup.IsCliffordSemigroup S) : DualWeakLeftBrace S where
  mul_star_eq_star_mul := hC.mul_star_eq_star_mul

/-- The multiplicative semigroup of any dual weak left brace is a Clifford semigroup. -/
theorem DualWeakLeftBrace.isCliffordSemigroup (S : Type*) [DualWeakLeftBrace S] :
    Semigroup.IsCliffordSemigroup S :=
  ((Semigroup.isCliffordSemigroup_tfae S).out 1 2 :
    Semigroup.IsCliffordSemigroup S ↔ ∀ x : S, x * star x = star x * x).mpr
    DualWeakLeftBrace.mul_star_eq_star_mul

end WeakLeftBrace

/-- Every skew left brace yields a dual weak left brace via `SkewLeftBrace.AsWeakBrace`. -/
instance SkewLeftBrace.AsWeakBrace.instDualWeakLeftBrace {A : Type*} [SkewLeftBrace A] :
    WeakLeftBrace.DualWeakLeftBrace (SkewLeftBrace.AsWeakBrace A) where
  mul_star_eq_star_mul a := SkewLeftBrace.AsWeakBrace.ext <| by
    change a.val * a.val⁻¹ = a.val⁻¹ * a.val
    rw [mul_inv_cancel, inv_mul_cancel]

/-- Trivial `WeakLeftBrace.DualWeakLeftBrace` structure on any multiplicative Clifford
semigroup $S$. -/
@[expose, instance_reducible]
def TrivialWeakLeftBrace.dualWeakLeftBrace {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    WeakLeftBrace.DualWeakLeftBrace (TrivialWeakLeftBrace S) :=
  { toWeakLeftBrace := TrivialWeakLeftBrace.weakLeftBrace hC
    mul_star_eq_star_mul := fun a ↦ TrivialWeakLeftBrace.ext (hC.mul_star_eq_star_mul a.val) }

/-- Almost trivial `WeakLeftBrace.DualWeakLeftBrace` structure on any multiplicative Clifford
semigroup $S$. -/
@[expose, instance_reducible]
def AlmostTrivialWeakLeftBrace.dualWeakLeftBrace {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    WeakLeftBrace.DualWeakLeftBrace (AlmostTrivialWeakLeftBrace S) :=
  { toWeakLeftBrace := AlmostTrivialWeakLeftBrace.weakLeftBrace hC
    mul_star_eq_star_mul := fun a ↦
      AlmostTrivialWeakLeftBrace.ext (hC.mul_star_eq_star_mul a.val) }

/-- The opposite weak left brace of a dual weak left brace is again a dual weak left brace. -/
instance OppositeWeakLeftBrace.instDualWeakLeftBrace {S : Type*}
    [WeakLeftBrace.DualWeakLeftBrace S] :
    WeakLeftBrace.DualWeakLeftBrace (OppositeWeakLeftBrace S) where
  mul_star_eq_star_mul a :=
    OppositeWeakLeftBrace.ext (WeakLeftBrace.DualWeakLeftBrace.mul_star_eq_star_mul a.val)

/-! ### 3. Quasi-Non-Degeneracy and Deformed Yang--Baxter Solutions -/

namespace WeakLeftBrace
namespace DualWeakLeftBrace

section DualProperties
variable {S : Type*} [DualWeakLeftBrace S]

private lemma sub_eq (x y : S) : x - y = x + -y := AddInverseSemigroup.sub_eq_add_neg x y

private lemma neg_rev (x y : S) : -(x + y) = -y + -x := AddInverseSemigroup.neg_add_rev x y

private lemma msm (x : S) : x * star x * x = x := InverseSemigroup.mul_star_mul_self x

private lemma add_idem {e : S} (he : e ∈ AddInverseSemigroup.idempotents S) : e + e = e :=
  AddInverseSemigroup.mem_idempotents_iff.mp he

private lemma mul_idem {e : S} (he : e ∈ InverseSemigroup.idempotents S) : e * e = e :=
  InverseSemigroup.mem_idempotents_iff.mp he

private lemma mId (a : S) : a * star a ∈ InverseSemigroup.idempotents S :=
  InverseSemigroup.mul_star_self_mem_idempotents a

private lemma ms_aId (a : S) : a * star a ∈ AddInverseSemigroup.idempotents S :=
  mem_add_idempotents_iff_mem_mul_idempotents.mpr (mId a)

private lemma neg_aId {e : S} (he : e ∈ AddInverseSemigroup.idempotents S) : -e = e :=
  AddInverseSemigroup.neg_eq_self_of_mem_idempotents he

private lemma star_mId {e : S} (he : e ∈ InverseSemigroup.idempotents S) : star e = e :=
  InverseSemigroup.star_eq_self_of_mem_idempotents he

private lemma add_neg_eq_neg_add (a : S) : a + -a = -a + a :=
  (AddInverseSemigroup.idem_eq_add_neg a).symm.trans (WeakLeftBrace.idem_eq_neg_add a)

private lemma idempotent_add_comm {e : S} (he : e ∈ AddInverseSemigroup.idempotents S) (x : S) :
    e + x = x + e :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (WeakLeftBrace.isAddCliffordSemigroup S) e
    (add_idem he) x

private lemma mul_neg_add_eq (a b c : S) : a * (-b + c) = a - a * b + a * c := by
  rw [WeakLeftBrace.mul_add, WeakLeftBrace.mul_neg, sub_eq, sub_eq,
    add_assoc (a + -(a * b)) a (-a), add_assoc (a + -(a * b)) (a + -a) (a * c),
    ← AddInverseSemigroup.idem_eq_add_neg, WeakLeftBrace.mul_eq_add_lambdaFun a c,
    ← add_assoc (AddInverseSemigroup.idem a) a, AddInverseSemigroup.idem_add_self,
    ← WeakLeftBrace.mul_eq_add_lambdaFun, ← sub_eq]

private lemma eq_of_sandwich {T : Type*} [InverseSemigroup T] {L R M₁ M₂ : T}
    (hprod : L * M₁ * R = L * M₂ * R) (h1L : (star L * L) * M₁ = M₁)
    (h1R : M₁ * (R * star R) = M₁) (h2L : (star L * L) * M₂ = M₂)
    (h2R : M₂ * (R * star R) = M₂) : M₁ = M₂ := by
  calc M₁ = star L * (L * M₁ * R) * star R := by
        conv_lhs => rw [← h1L, ← h1R]
        simp only [mul_assoc]
    _ = M₂ := by
        rw [hprod]
        conv_rhs => rw [← h2L, ← h2R]
        simp only [mul_assoc]

private lemma idem_mul_comm {e : S} (he : e ∈ InverseSemigroup.idempotents S) (x : S) :
    e * x = x * e :=
  (isCliffordSemigroup S) e (InverseSemigroup.mem_idempotents_iff.mp he) x

private lemma ms_comm (a x : S) : (a * star a) * x = x * (a * star a) :=
  idem_mul_comm (mId a) x

private lemma ms_idem (a : S) : (a * star a) * (a * star a) = a * star a :=
  mul_idem (mId a)

private lemma ms_mul_idem (a x : S) : (a * star a) * ((a * star a) * x) = (a * star a) * x := by
  rw [← mul_assoc, ms_idem]

private lemma mul_idem_mul_left {e : S} (he : e ∈ InverseSemigroup.idempotents S) (x : S) :
    e * (e * x) = e * x := by rw [← mul_assoc, mul_idem he]

private lemma ms_mul (a b : S) : (a * b) * star (a * b) = (a * star a) * (b * star b) :=
  (isCliffordSemigroup S).mul_star_mul a b

private lemma ms_add (a b : S) : (a + b) * star (a + b) = (a * star a) * (b * star b) := by
  have he := ms_aId a
  rw [mul_star_self, mul_star_self, mul_star_self, neg_rev, add_assoc, ← add_assoc (-a) a b,
    ← mul_star_self a, idempotent_add_comm he b, ← add_assoc (-b) b (a * star a),
    ← mul_star_self b, add_eq_mul_of_mem_idempotents (mId b) (mId a), ms_comm b]

private lemma ms_neg (a : S) : (-a) * star (-a) = a * star a := by
  rw [mul_star_self, neg_neg, add_neg_eq_neg_add, ← mul_star_self]

private lemma mul_idem_absorb {e x : S} (_he : e ∈ InverseSemigroup.idempotents S)
    (h : x * star x = e * (x * star x)) : e * x = x := by
  calc e * x = e * (x * star x * x) := by rw [msm]
    _ = (e * (x * star x)) * x := (mul_assoc _ _ _).symm
    _ = x := by rw [← h, msm]

private lemma add_idem_absorb {e x : S} (he : e ∈ InverseSemigroup.idempotents S)
    (h : x * star x = e * (x * star x)) : e + x = x := by
  rw [← idempotent_mul_eq_add he, mul_idem_absorb he h]

private lemma add_idem_absorb_neg {e x : S} (he : e ∈ InverseSemigroup.idempotents S)
    (h : x * star x = e * (x * star x)) : e + (-x) = -x := by
  have he_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have h1 := congrArg Neg.neg (add_idem_absorb he h)
  rwa [neg_rev, neg_aId he_a, ← idempotent_add_comm he_a (-x)] at h1

/-- For every dual weak left brace $S$, `WeakLeftBrace.toBraidSolution S` is
quasi-non-degenerate, with commuting semigroup inverses $\lambda_{a^*}$ and $\rho_{b^*}$. -/
theorem isQuasiNondegenerate_toBraidSolution :
    YangBaxter.IsQuasiNondegenerate (toBraidSolution S) := by
  rw [YangBaxter.isQuasiNondegenerate_iff, YangBaxter.isQuasiLeftNondegenerate_iff,
    YangBaxter.isQuasiRightNondegenerate_iff]
  refine ⟨fun a ↦ ⟨lambdaFun (star a), ?_, fun y ↦ ?_⟩,
    fun b ↦ ⟨rhoFun (star b), ?_, fun y ↦ ?_⟩⟩
  · rw [YangBaxter.isCommInverse_iff]
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
      simp only [Function.comp_apply, ybeLeft_toBraidSolution]
    · rw [← lambdaFun_mul, ← lambdaFun_mul, msm]
    · rw [← lambdaFun_mul, ← lambdaFun_mul, InverseSemigroup.star_mul_self_mul_star]
    · rw [← lambdaFun_mul, ← lambdaFun_mul, mul_star_eq_star_mul]
  · ext x
    have ha := mId a; have hy := ms_aId y
    have hlam : lambdaFun y (a * star a) = (y * star y) + (a * star a) := by
      rw [lambdaFun_apply, ← idem_mul_comm ha y, idempotent_mul_eq_add ha, ← add_assoc,
        ← idempotent_add_comm (ms_aId a) (-y), add_assoc, ← mul_star_self,
        idempotent_add_comm (ms_aId a)]
    have hy_abs : ∀ u : S, (y * star y) + lambdaFun y u = lambdaFun y u := fun u ↦ by
      rw [mul_star_self, lambdaFun_apply, ← add_assoc, AddInverseSemigroup.neg_add_add_self]
    simp only [Function.comp_apply, ybeLeft_toBraidSolution]
    rw [← lambdaFun_mul a (star a), ← lambdaFun_mul a (star a), lambdaFun_mul_star,
      lambdaFun_mul_star, ← mul_star_self, lambdaFun_add, hlam,
      idempotent_add_comm hy (a * star a), add_assoc (a * star a), hy_abs]
  · rw [YangBaxter.isCommInverse_iff]
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
      simp only [Function.comp_apply, ybeRight_toBraidSolution, ← rhoFun_mul]
    · rw [msm]
    · rw [InverseSemigroup.star_mul_self_mul_star]
    · rw [mul_star_eq_star_mul]
  · ext x
    simp only [Function.comp_apply, ybeRight_toBraidSolution, ← rhoFun_mul,
      mul_assoc y (star b) b, ← mul_star_eq_star_mul b, ms_comm b y]

end DualProperties

section DeformedSolutions
variable {S : Type*} [DualWeakLeftBrace S]

variable (S) in
/-- The **deformed distributive set**
$\{z \in S \mid \forall a, b \in S,\; (a + b) \cdot z = a \cdot z - z + b \cdot z\}$. -/
def deformedDistributiveSet : Set S :=
  {z : S | ∀ a b : S, (a + b) * z = a * z - z + b * z}

variable (S) in
/-- Definitional equality for `DualWeakLeftBrace.deformedDistributiveSet`. -/
theorem deformedDistributiveSet_def :
    deformedDistributiveSet S = {z : S | ∀ a b : S, (a + b) * z = a * z - z + b * z} := by rfl

/-- Membership characterization for `DualWeakLeftBrace.deformedDistributiveSet`. -/
@[grind =] theorem mem_deformedDistributiveSet_iff {z : S} :
    z ∈ deformedDistributiveSet S ↔ ∀ a b : S, (a + b) * z = a * z - z + b * z := by rfl

private lemma idem_add_mid {e : S} (he : e ∈ InverseSemigroup.idempotents S) (x y : S) :
    (e + x) + (e + y) = e + (x + y) := by
  have he_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [← add_assoc (e + x) e y, add_assoc e x e, ← idempotent_add_comm he_a x,
    ← add_assoc e e x, add_idem he_a, add_assoc]

/-- Every idempotent $e \in E(S)$ belongs to `DualWeakLeftBrace.deformedDistributiveSet S`. -/
theorem idempotents_subset_deformedDistributiveSet :
    InverseSemigroup.idempotents S ⊆ deformedDistributiveSet S := fun e he a b ↦ by
  have he_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [← idem_mul_comm he (a + b), ← idem_mul_comm he a, ← idem_mul_comm he b,
    idempotent_mul_eq_add he, idempotent_mul_eq_add he, idempotent_mul_eq_add he,
    sub_eq, neg_aId he_a, add_assoc (e + a), ← add_assoc e e b,
    add_idem he_a, idem_add_mid he]

/-- The **deformed map**
$r_z(a, b) = (-(a z) + a b z,\; (-(a z) + a b z)^* \cdot a b)$ associated to $z \in S$. -/
def deformedSolution (z : S) : S × S → S × S :=
  fun p ↦ (-(p.1 * z) + p.1 * p.2 * z, star (-(p.1 * z) + p.1 * p.2 * z) * p.1 * p.2)

/-- Definitional equality for `DualWeakLeftBrace.deformedSolution`. -/
theorem deformedSolution_def (z : S) : deformedSolution z =
    fun p ↦ (-(p.1 * z) + p.1 * p.2 * z, star (-(p.1 * z) + p.1 * p.2 * z) * p.1 * p.2) := by rfl

/-- Evaluation of `DualWeakLeftBrace.deformedSolution` on a pair $(a, b)$. -/
@[simp, grind =] theorem deformedSolution_apply (z a b : S) :
    deformedSolution z (a, b) = (-(a * z) + a * b * z, star (-(a * z) + a * b * z) * a * b) := by
  rfl

/-- Left component map of `DualWeakLeftBrace.deformedSolution`. -/
@[grind =] theorem ybeLeft_deformedSolution (z a b : S) :
    YangBaxter.ybeLeft (deformedSolution z) a b = -(a * z) + a * b * z := by rfl

/-- Right component map of `DualWeakLeftBrace.deformedSolution`. -/
@[grind =] theorem ybeRight_deformedSolution (z b a : S) :
    YangBaxter.ybeRight (deformedSolution z) b a = star (-(a * z) + a * b * z) * a * b := by rfl

/-- When $z \in E(S)$, `deformedSolution z` multiplies both components of `toBraidSolution S` by
$z$. -/
theorem deformedSolution_of_mem_idempotents {z : S} (hz : z ∈ InverseSemigroup.idempotents S)
    (a b : S) : deformedSolution z (a, b) = (z * lambdaFun a b, z * rhoFun b a) := by
  have hz_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr hz
  have h1 : -(a * z) + a * b * z = z * lambdaFun a b := by
    rw [← idem_mul_comm hz a, ← idem_mul_comm hz (a * b), idempotent_mul_eq_add hz,
      idempotent_mul_eq_add hz, neg_rev, neg_aId hz_a,
      add_assoc (-a) z (z + a * b), ← add_assoc z z (a * b), add_idem hz_a,
      ← add_assoc (-a) z (a * b), ← idempotent_add_comm hz_a (-a), add_assoc,
      ← lambdaFun_apply, ← idempotent_mul_eq_add hz]
  rw [deformedSolution_apply]; refine Prod.ext h1 ?_; dsimp only
  rw [h1, star_mul, star_mId hz, rhoFun_apply, ← idem_mul_comm hz (star (lambdaFun a b))]
  simp only [mul_assoc]

private lemma ms_zz_idem (z w : S) :
    (w * z) * star (w * z) = (z * star z) * ((w * z) * star (w * z)) := by
  rw [ms_mul w z, ← ms_comm z (w * star w), ms_mul_idem z (w * star w)]

private lemma ms_mul_eq_z (z w : S) : (z * star z) * (w * z) = w * z :=
  mul_idem_absorb (mId z) (ms_zz_idem z w)

private lemma ms_add_z (z w : S) : (z * star z) + w * z = w * z :=
  add_idem_absorb (mId z) (ms_zz_idem z w)

private lemma ms_add_neg_z (z w : S) : (z * star z) + -(w * z) = -(w * z) :=
  add_idem_absorb_neg (mId z) (ms_zz_idem z w)

private lemma ms_mul_cancel_left (p q r : S) :
    (p * r) * star (p * r) * ((p * q * r * r) * star (p * q * r * r)) =
      (p * q * r * r) * star (p * q * r * r) := by
  simp only [ms_mul]
  calc (p * star p * (r * star r)) * (p * star p * (q * star q) * (r * star r) * (r * star r))
      = p * star p * ((r * star r) * (p * star p * (q * star q) * (r * star r) * (r * star r))) :=
        mul_assoc _ _ _
    _ = p * star p *
        ((p * star p * (q * star q) * (r * star r) * (r * star r)) * (r * star r)) := by
        rw [ms_comm r]
    _ = p * star p *
        (p * star p * (q * star q) * (r * star r) * ((r * star r) * (r * star r))) := by
        simp only [mul_assoc]
    _ = p * star p * (p * star p * (q * star q) * (r * star r) * (r * star r)) := by
        rw [ms_idem r]
    _ = (p * star p * (p * star p)) * (q * star q) * (r * star r) * (r * star r) := by
        simp only [mul_assoc]
    _ = p * star p * (q * star q) * (r * star r) * (r * star r) := by
        rw [ms_idem p]

private def dL (z a b : S) : S := -(a * z) + a * b * z

private def dR (z b a : S) : S := star (dL z a b) * a * b

private lemma dL_def (z a b : S) : dL z a b = -(a * z) + a * b * z := rfl

private lemma dR_def (z b a : S) : dR z b a = star (dL z a b) * a * b := rfl

private lemma dL_mul_star (z a b : S) :
    dL z a b * star (dL z a b) = (z * star z) * ((a * b) * star (a * b)) := by
  rw [dL_def, ms_add, ms_neg, ms_mul, ms_mul, ms_mul, mul_assoc (a * star a) (z * star z),
    ← mul_assoc (z * star z), ms_comm z (a * star a * (b * star b)), mul_assoc _ (z * star z),
    ms_idem z, ← mul_assoc (a * star a), ← mul_assoc (a * star a) (a * star a), ms_idem a,
    ← ms_mul a b, ← ms_comm z ((a * b) * star (a * b))]

private lemma dL_mul_dR (z a b : S) : dL z a b * dR z b a = (z * star z) * (a * b) := by
  rw [dR_def, mul_assoc (star (dL z a b)), ← mul_assoc (dL z a b), dL_mul_star, mul_assoc, msm]

private lemma dR_mul_star (z a b : S) :
    dR z b a * star (dR z b a) = (z * star z) * ((a * b) * star (a * b)) := by
  calc dR z b a * star (dR z b a)
      = (star (dL z a b) * ((a * b) * star (a * b))) * dL z a b := by
        rw [dR_def, mul_assoc (star (dL z a b)) a b, star_mul, star_star]; simp only [mul_assoc]
    _ = ((a * b) * star (a * b)) * (dL z a b * star (dL z a b)) := by
        rw [← ms_comm (a * b) (star (dL z a b)), mul_assoc, mul_star_eq_star_mul (dL z a b)]
    _ = (z * star z) * ((a * b) * star (a * b)) := by
        rw [dL_mul_star, ← mul_assoc, ← ms_comm z ((a * b) * star (a * b)), mul_assoc,
          ms_idem (a * b)]

private lemma dL_mul_dL (z a b c : S) : dL z a b * dL z (dR z b a) c = dL z a (b * c) := by
  have h1 : dL z a b * dL z (dR z b a) c = dL z a b - (a * b) * z + (a * b) * c * z := by
    rw [dL_def z (dR z b a) c, mul_neg_add_eq]; simp only [← mul_assoc]
    rw [dL_mul_dR, mul_assoc (z * star z) (a * b) c, mul_assoc (z * star z) ((a * b) * c) z,
      ms_mul_eq_z, mul_assoc (z * star z) (a * b) z, ms_mul_eq_z]
  have habcz : (a * b * c * z) * star (a * b * c * z) =
      ((a * b * z) * star (a * b * z)) * ((a * b * c * z) * star (a * b * c * z)) := by
    rw [ms_mul (a * b * c) z, ms_mul (a * b) c, ms_mul (a * b) z]
    calc ((a * b) * star (a * b)) * (c * star c) * (z * star z)
        = (((a * b) * star (a * b)) * ((a * b) * star (a * b))) * (c * star c) *
            ((z * star z) * (z * star z)) := by rw [ms_idem (a * b), ms_idem z]
      _ = ((a * b) * star (a * b)) * (((a * b) * star (a * b)) * (c * star c) * (z * star z)) *
            (z * star z) := by simp only [mul_assoc]
      _ = ((a * b) * star (a * b)) * ((z * star z) * (((a * b) * star (a * b)) * (c * star c) *
            (z * star z))) := by rw [mul_assoc ((a * b) * star (a * b)), ← ms_comm z]
      _ = (((a * b) * star (a * b)) * (z * star z)) *
            (((a * b) * star (a * b)) * (c * star c) * (z * star z)) := by simp only [mul_assoc]
  rw [h1, dL_def, dL_def]; simp only [sub_eq, add_assoc]
  rw [← add_assoc (a * b * z) (-(a * b * z)), add_neg_eq_neg_add,
    ← mul_star_self, add_idem_absorb (mId (a * b * z)) habcz, mul_assoc a b c]

private lemma dR_mul (z a b c : S) : dR z (b * c) a = dR z c (dR z b a) := by
  rw [dR_def z (b * c) a, ← dL_mul_dL, star_mul, dR_def z c (dR z b a), dR_def z b a]
  simp only [mul_assoc]

private lemma dR_idem_mul (z a w : S) : dR z ((z * star z) * w) a = dR z w a := by
  have h1 : dL z a ((z * star z) * w) = dL z a w := by
    rw [dL_def, dL_def, ← mul_assoc a (z * star z) w, ← ms_comm z a, mul_assoc (z * star z) a w,
      mul_assoc (z * star z) (a * w) z, ms_mul_eq_z]
  rw [dR_def z ((z * star z) * w) a, h1, dR_def z w a,
    mul_assoc (star (dL z a w)) a ((z * star z) * w), ← mul_assoc a (z * star z) w, ← ms_comm z a,
    mul_assoc (z * star z) a w, ← mul_assoc (star (dL z a w)) (z * star z) (a * w),
    ← ms_comm z (star (dL z a w)), mul_assoc (z * star z), ← mul_assoc (star (dL z a w)) a w]
  exact mul_idem_absorb (mId z) (by rw [← dR_def, dR_mul_star, ms_mul_idem])

private lemma neg_add_mul_eq_of_mem_deformed {z : S} (hz : z ∈ deformedDistributiveSet S)
    (x y : S) : (-x + y) * z = z - x * z + y * z := by
  rw [mem_deformedDistributiveSet_iff.mp hz (-x) y]
  have hnx : (-x) * z = z - x * z + z := by
    have h1 := mem_deformedDistributiveSet_iff.mp hz (-x) x
    have hx := mId x; have hx_a := ms_aId x
    have hnyz : (x * star x) + -(x * z) = -(x * z) :=
      add_idem_absorb_neg hx (by rw [ms_mul, ms_mul_idem])
    have hl : (-x + x) * z + (-(x * z) + z) = z - x * z + z := by
      rw [← mul_star_self, idempotent_mul_eq_add hx, add_assoc (x * star x),
        idempotent_add_comm hx_a (z + _), add_assoc z,
        ← idempotent_add_comm hx_a, ← add_assoc (x * star x), hnyz, ← add_assoc, ← sub_eq]
    have hr : ((-x) * z - z + x * z) + (-(x * z) + z) = (-x) * z := by
      have hxz := mId ((-x) * z)
      have hid : ((-x) * z) * star ((-x) * z) = (x * z) * star (x * z) := by
        rw [ms_mul, ms_mul, ms_neg]
      rw [sub_eq, add_assoc ((-x) * z + -z), ← add_assoc (x * z) (-(x * z)) z,
        add_neg_eq_neg_add, ← mul_star_self (x * z), ← hid, add_assoc ((-x) * z) (-z),
        idempotent_add_comm (mem_add_idempotents_iff_mem_mul_idempotents.mpr hxz) z,
        ← add_assoc (-z) z, ← mul_star_self z, add_eq_mul_of_mem_idempotents (mId z) hxz,
        ← ms_zz_idem z (-x),
        ← idempotent_add_comm (mem_add_idempotents_iff_mem_mul_idempotents.mpr hxz),
        ← idempotent_mul_eq_add hxz, msm]
    exact hr.symm.trans ((congrArg (· + (-(x * z) + z)) h1.symm).trans hl)
  rw [hnx, sub_eq, sub_eq, add_assoc (z + -(x * z)) z (-z),
    add_neg_eq_neg_add, ← mul_star_self z, add_assoc (z + -(x * z)), ms_add_z, ← sub_eq]

private lemma sub_add_mul_eq_of_mem_deformed {z : S} (hz : z ∈ deformedDistributiveSet S)
    (x y w : S) : (x - y + w) * z = x * z - y * z + w * z := by
  rw [sub_eq, add_assoc x (-y) w, mem_deformedDistributiveSet_iff.mp hz x (-y + w),
    neg_add_mul_eq_of_mem_deformed hz y w]
  simp only [sub_eq, add_assoc]
  rw [← add_assoc (-z) z, ← mul_star_self z, ← add_assoc (z * star z) (-(y * z)), ms_add_neg_z]

private lemma ybe_of_mem_deformedDistributiveSet {z : S} (hz : z ∈ deformedDistributiveSet S) :
    YangBaxter.IsYBESolution (deformedSolution z) := by
  rw [YangBaxter.isYBESolution_iff_forall]; intro a b c
  simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, deformedSolution_apply]
  change (dL z (dL z a b) (dL z (dR z b a) c),
    dR z (dL z (dR z b a) c) (dL z a b), dR z c (dR z b a)) =
    (dL z a (dL z b c), dL z (dR z (dL z b c) a) (dR z c b), dR z (dR z c b) (dR z (dL z b c) a))
  have h1 : dL z (dL z a b) (dL z (dR z b a) c) = dL z a (dL z b c) := by
    have hazz : (a * z * z) * star (a * z * z) = (a * z) * star (a * z) := by
      rw [ms_mul, ms_mul, mul_assoc (a * star a), ms_idem z]
    have h_abz : (a * z) * star (a * z) + -(a * b * z * z) = -(a * b * z * z) :=
      add_idem_absorb_neg (mId (a * z))
        (by simpa only [← mul_assoc] using (ms_mul_cancel_left a b z).symm)
    have h_azz : (a * z * z) * star (a * z * z) + a * b * c * z * z = a * b * c * z * z :=
      add_idem_absorb (mId (a * z * z))
        (by rw [hazz]; simpa only [← mul_assoc] using (ms_mul_cancel_left a (b * c) z).symm)
    have hlhs : dL z (dL z a b) (dL z (dR z b a) c) = -(a * b * z * z) + a * b * c * z * z := by
      rw [dL_def z (dL z a b), dL_mul_dL, dL_def z a b, dL_def z a (b * c),
        neg_add_mul_eq_of_mem_deformed hz, neg_add_mul_eq_of_mem_deformed hz]
      simp only [sub_eq, neg_rev, neg_neg, add_assoc, ← mul_assoc]
      rw [← add_assoc (-z) z, ← mul_star_self z, ← add_assoc (z * star z),
        ms_add_neg_z z (a * z), ← add_assoc (a * z * z), add_neg_eq_neg_add,
        ← mul_star_self (a * z * z), h_azz]
    have hrhs : dL z a (dL z b c) = -(a * b * z * z) + a * b * c * z * z := by
      rw [dL_def z a, dL_def z b c, mul_neg_add_eq, sub_add_mul_eq_of_mem_deformed hz]
      simp only [sub_eq, add_assoc, ← mul_assoc]
      rw [← add_assoc (-(a * z)) (a * z), ← mul_star_self (a * z),
        ← add_assoc ((a * z) * star (a * z)), h_abz]
    exact hlhs.trans hrhs.symm
  have h3 : dR z c (dR z b a) = dR z (dR z c b) (dR z (dL z b c) a) := by
    rw [← dR_mul z a b c, ← dR_mul z a (dL z b c) (dR z c b), dL_mul_dR, dR_idem_mul]
  let L := dL z a (dL z b c); let R := dR z c (dR z b a)
  let M₁ := dR z (dL z (dR z b a) c) (dL z a b); let M₂ := dL z (dR z (dL z b c) a) (dR z c b)
  have hLz : (z * star z) * L = L := mul_idem_absorb (mId z) (by
    dsimp only [L]; rw [dL_mul_star, ms_mul_idem])
  have hprod : L * M₁ * R = L * M₂ * R := by
    dsimp only [L, R, M₁, M₂]
    calc dL z a (dL z b c) * M₁ * dR z c (dR z b a)
        = dL z a (b * c) * dR z (b * c) a := by
          rw [← h1, dL_mul_dR, dL_mul_dL, ← dR_mul z a b c]
          congr 1; exact mul_idem_absorb (mId z) (by rw [dL_mul_star, ms_mul_idem])
      _ = (z * star z) * (a * (dL z b c * dR z c b)) := by
          rw [dL_mul_dR, dL_mul_dR, ← mul_assoc a (z * star z), ← ms_comm z a,
            mul_assoc (z * star z), ms_mul_idem]
      _ = dL z a (dL z b c) * (dR z (dL z b c) a * dR z c b) := by
          rw [← mul_assoc (dL z a (dL z b c)), dL_mul_dR z a (dL z b c),
            mul_assoc (z * star z), mul_assoc a, dL_mul_dR z b c]
      _ = dL z a (dL z b c) * M₂ * dR z c (dR z b a) := by
          have hLm : dL z a (dL z b c) * (z * star z) = dL z a (dL z b c) := by
            rw [← ms_comm z]; exact hLz
          conv_lhs => lhs; rw [← hLm]
          rw [mul_assoc _ (z * star z), ← dL_mul_dR, ← mul_assoc, h3]
  have hM₁_left : (star L * L) * M₁ = M₁ := by
    dsimp only [L, M₁]; rw [← h1, dR_def z (dL z (dR z b a) c) (dL z a b),
      ← mul_assoc (star _ * _), ← mul_assoc (star _ * _), InverseSemigroup.star_mul_self_mul_star]
  have hM₁_right : M₁ * (R * star R) = M₁ := by
    have hM₁ : M₁ = star L * dL z a (b * c) := by
      dsimp only [L, M₁]; rw [← h1, dR_def z (dL z (dR z b a) c) (dL z a b), mul_assoc (star _),
        dL_mul_dL]
    have hR : R * star R = star (dL z a (b * c)) * dL z a (b * c) := by
      dsimp only [R]; rw [← dR_mul z a b c, dR_mul_star, ← dL_mul_star, mul_star_eq_star_mul]
    rw [hM₁, hR, mul_assoc, ← mul_assoc (dL z a (b * c)), msm]
  have hM₂_left : (star L * L) * M₂ = M₂ := by
    let p := dR z (dL z b c) a
    have hp : star L * L = p * star p := by
      dsimp only [L, p]; rw [dR_mul_star, ← dL_mul_star, mul_star_eq_star_mul]
    rw [hp, idempotent_mul_eq_add (mId p)]
    dsimp only [M₂]; rw [dL_def z p, ← add_assoc, add_idem_absorb_neg (mId p) (by
      rw [ms_mul p z, ms_mul_idem])]
  have hM₂_right : M₂ * (R * star R) = M₂ := by
    have hR : R * star R = star M₂ * M₂ := by
      dsimp only [R, M₂]; rw [h3, dR_mul_star, ← dL_mul_star, mul_star_eq_star_mul]
    rw [hR, ← mul_assoc, msm]
  exact Prod.ext h1 (Prod.ext (eq_of_sandwich hprod hM₁_left hM₁_right hM₂_left hM₂_right) h3)

private lemma mem_deformedDistributiveSet_of_ybe {z : S}
    (hYBE : YangBaxter.IsYBESolution (deformedSolution z)) : z ∈ deformedDistributiveSet S := by
  rw [YangBaxter.isYBESolution_iff_forall] at hYBE
  have hz := mId z; have hz_a := ms_aId z
  have hEq_star : ∀ b c : S,
      -z + (-(b * z) + b * c * z) * z = -((-z + b * z) * z) + (-z + b * c * z) * z := fun b c ↦ by
    have h1 := congrArg (fun t : S × S × S ↦ t.1) (hYBE (z * star z) b c)
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, deformedSolution_apply] at h1
    change dL z (dL z (z * star z) b) (dL z (dR z b (z * star z)) c) =
      dL z (z * star z) (dL z b c) at h1
    rw [dL_def z (dL z (z * star z) b), dL_mul_dL] at h1; simp only [dL_def] at h1
    have hez : ∀ w : S, (z * star z) * w * z = w * z := fun w ↦ by
      rw [mul_assoc (z * star z) w z, ms_mul_eq_z]
    rw [msm, hez b, hez (b * c), hez (-(b * z) + b * c * z)] at h1; exact h1.symm
  intro x y
  let e : S := (x * star x) * (y * star y)
  have he := InverseSemigroup.mul_mem_idempotents (mId x) (mId y)
  have he_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  let x' : S := e + x; let y' : S := e + y
  have he_idem : e * star e = e := by rw [star_mId he, mul_idem he]
  have hx'e : x' * star x' = e := by
    rw [show x' = e + x from rfl, ← idempotent_mul_eq_add he, ms_mul, he_idem]
    dsimp only [e]; rw [mul_assoc, ms_comm y (x * star x), ← mul_assoc, ms_idem x]
  have hy'e : y' * star y' = e := by
    rw [show y' = e + y from rfl, ← idempotent_mul_eq_add he, ms_mul, he_idem]
    dsimp only [e]; rw [mul_assoc, ms_idem y]
  have hxy_mul : (x' + y') * z = (x + y) * z := by
    rw [show x' + y' = e * (x + y) by rw [idempotent_mul_eq_add he, idem_add_mid he], mul_assoc]
    have hRHS : ((x + y) * z) * star ((x + y) * z) = e * (z * star z) := by
      rw [ms_mul (x + y) z, ms_add]
    exact mul_idem_absorb he (by rw [hRHS, mul_idem_mul_left he])
  have hxy_rhs : x' * z - z + y' * z = x * z - z + y * z := by
    have hx'z : x' * z = e + x * z := by
      rw [show x' = e + x from rfl, ← idempotent_mul_eq_add he, mul_assoc, idempotent_mul_eq_add he]
    have hy'z : y' * z = e + y * z := by
      rw [show y' = e + y from rfl, ← idempotent_mul_eq_add he, mul_assoc, idempotent_mul_eq_add he]
    have h_idem_rhs : (x * z - z + y * z) * star (x * z - z + y * z) = e * (z * star z) := by
      rw [sub_eq, ms_add, ms_add, ms_neg, ms_mul, ms_mul,
        mul_assoc (x * star x) (z * star z), ms_idem z, mul_assoc (x * star x) (z * star z),
        ← mul_assoc (z * star z), ms_comm z (y * star y), ← mul_assoc (x * star x),
        ← mul_assoc (x * star x), mul_assoc e (z * star z), ms_idem z]
    rw [hx'z, hy'z, sub_eq, add_assoc e (x * z) (-z), idem_add_mid he, ← sub_eq]
    exact add_idem_absorb he (by rw [h_idem_rhs, mul_idem_mul_left he])
  have hMain : ∀ u v : S, u * star u = e → v * star v = e →
      -z + (u + v) * z = -((-z - u) * z) + (-z + v) * z := by
    intro u v hu hv
    let b : S := (-u) * star z; let c : S := z * star (-u) * v * star z
    have hbz : b * z = (-u) + (z * star z) := by
      rw [show b = (-u) * star z from rfl, mul_assoc, ← mul_star_eq_star_mul z,
        ← idem_mul_comm hz (-u), idempotent_mul_eq_add hz, ← idempotent_add_comm hz_a (-u)]
    have hbcz : b * c * z = v + (z * star z) := by
      have he_v : e * v = v := by rw [← hv, msm]
      calc b * c * z = ((-u) * (star z * z)) * star (-u) * v * (star z * z) := by
            simp only [b, c, mul_assoc]
        _ = (e * v) * (z * star z) := by
            rw [← mul_star_eq_star_mul z, mul_assoc (-u) (z * star z), ms_comm z (star (-u)),
              ← mul_assoc (-u) (star (-u)), ms_neg, hu, mul_assoc e (z * star z) v, ms_comm z v,
              ← mul_assoc e v, mul_assoc (e * v), ms_idem z]
        _ = v + (z * star z) := by
            rw [he_v, ← idem_mul_comm hz v, idempotent_mul_eq_add hz,
              ← idempotent_add_comm hz_a v]
    have hlhs : (-(b * z) + b * c * z) * z = (u + v) * z := by
      rw [hbz, hbcz, neg_rev, neg_aId hz_a, neg_neg,
        add_assoc (z * star z) u, ← add_assoc u v (z * star z),
        ← idempotent_add_comm hz_a (u + v), ← add_assoc (z * star z),
        add_idem hz_a, ← idempotent_mul_eq_add hz, mul_assoc, ms_mul_eq_z]
    have hzz_neg : -z + z * star z = -z := by
      rw [← idempotent_add_comm hz_a (-z), mul_star_self, AddInverseSemigroup.neg_add_add_self]
    have h := hEq_star b c
    rwa [hlhs, show -z + b * z = -z - u by
      rw [hbz, ← idempotent_add_comm hz_a (-u), ← add_assoc, hzz_neg, sub_eq],
      show -z + b * c * z = -z + v by
        rw [hbcz, ← idempotent_add_comm hz_a v, ← add_assoc, hzz_neg]] at h
  have hL := hMain x' e hx'e he_idem; have hR := hMain e y' he_idem hy'e
  rw [(idempotent_add_comm he_a x').symm.trans (by
    rw [show x' = e + x from rfl, ← add_assoc, add_idem he_a])] at hL
  rw [show e + y' = y' by
    rw [show y' = e + y from rfl, ← add_assoc, add_idem he_a], sub_eq, neg_aId he_a] at hR
  have h_sum_rhs : (-z + x' * z) + (-z + y' * z) = -((-z - x') * z) + (-z + y') * z := by
    have hC_idem : ((-z + e) * z) * star ((-z + e) * z) = e * (z * star z) := by
      rw [ms_mul, ms_add, ms_neg, he_idem, idem_mul_comm hz e, mul_assoc e (z * star z), ms_idem z]
    have hCy_idem : ((-z + y') * z) * star ((-z + y') * z) = e * (z * star z) := by
      rw [ms_mul, ms_add, ms_neg, hy'e, idem_mul_comm hz e, mul_assoc e (z * star z), ms_idem z]
    rw [hL, hR]; simp only [add_assoc]
    rw [← add_assoc ((-z + e) * z) (-((-z + e) * z)), add_neg_eq_neg_add,
      ← mul_star_self ((-z + e) * z), hC_idem]
    congr 1; exact add_idem_absorb (InverseSemigroup.mul_mem_idempotents he hz) (by
      rw [hCy_idem, mul_idem (InverseSemigroup.mul_mem_idempotents he hz)])
  have h_mid : -z + (x' + y') * z = (-z + x' * z) + (-z + y' * z) :=
    (hMain x' y' hx'e hy'e).trans h_sum_rhs.symm
  have hfinal : (x' + y') * z = x' * z - z + y' * z := by
    have h_add_z := congrArg (z + ·) h_mid
    have hlhs_z : z + (-z + (x' + y') * z) = (x' + y') * z := by
      rw [← add_assoc, add_neg_eq_neg_add, ← mul_star_self z, ms_add_z]
    have hrhs_z : z + ((-z + x' * z) + (-z + y' * z)) = x' * z - z + y' * z := by
      rw [← add_assoc z (-z + x' * z), ← add_assoc z (-z) (x' * z), add_neg_eq_neg_add,
        ← mul_star_self z, ms_add_z, ← add_assoc (x' * z) (-z) (y' * z), ← sub_eq]
    exact hlhs_z.symm.trans (h_add_z.trans hrhs_z)
  rwa [hxy_mul, hxy_rhs] at hfinal

/-- Characterization of deformed Yang--Baxter solutions: in a dual weak left brace $S$,
`deformedSolution z` satisfies the Yang--Baxter equation iff `z ∈ deformedDistributiveSet S`. -/
theorem isYBESolution_deformedSolution_iff {z : S} :
    YangBaxter.IsYBESolution (deformedSolution z) ↔ z ∈ deformedDistributiveSet S :=
  ⟨mem_deformedDistributiveSet_of_ybe, ybe_of_mem_deformedDistributiveSet⟩

end DeformedSolutions

/-! ### 4. Concrete Witnesses and Separation Theorems -/

section Witnesses

private def witnessFiber : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Equiv.Perm (Fin 3)

private instance instGroupWitnessFiber (α : Bool) : Group (witnessFiber α) := by
  cases α <;> [exact inferInstanceAs (Group (Multiplicative (ZMod 2)));
    exact inferInstanceAs (Group (Equiv.Perm (Fin 3)))]

/-- Concrete nontrivial non-group, non-abelian `DualWeakLeftBrace` via
`AlmostTrivialWeakLeftBrace` on a varying-fiber `Semigroup.StrongSemilattice` over `Bool`. -/
theorem exists_nontrivial_strongSemilattice_dualWeakLeftBrace :
    ∃ (S : Type) (inst : DualWeakLeftBrace S),
      Nontrivial S ∧ @Semigroup.IsCliffordSemigroup S inst.toInverseSemigroup ∧
        (∃ e f : S, e ∈ @InverseSemigroup.idempotents S inst.toSemigroup ∧
          f ∈ @InverseSemigroup.idempotents S inst.toSemigroup ∧ e ≠ f) ∧
        (∃ a b : S, a * b ≠ a + b) := by
  let B : Semigroup.StrongSemilatticeBundle Bool witnessFiber :=
    { map := fun {α β} h ↦ match α, β with
        | false, false => MulHom.id _ | true, true => MulHom.id _
        | true, false => { toFun := fun _ ↦ (1 : witnessFiber false)
                           map_mul' := fun _ _ ↦ (mul_one (1 : witnessFiber false)).symm }
        | false, true => absurd h (by decide)
      map_refl := fun α x ↦ by cases α <;> rfl
      map_comp := fun {α β γ} h₁ h₂ x ↦ by
        cases α <;> cases β <;> cases γ <;>
          first | rfl | exact absurd h₁ (by decide) | exact absurd h₂ (by decide) }
  let S := AlmostTrivialWeakLeftBrace (Semigroup.StrongSemilattice B.toGroupInverse)
  let instD := AlmostTrivialWeakLeftBrace.dualWeakLeftBrace
    (Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B)
  let _ := instD
  let e : S := ⟨⟨false, ⟨(1 : witnessFiber false)⟩⟩⟩
  let f : S := ⟨⟨true, ⟨(1 : witnessFiber true)⟩⟩⟩
  let a : S := ⟨⟨true, ⟨Equiv.swap 0 1⟩⟩⟩; let b : S := ⟨⟨true, ⟨Equiv.swap 1 2⟩⟩⟩
  refine ⟨S, instD, ⟨⟨e, f, fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ x.val.idx) h)⟩⟩,
    DualWeakLeftBrace.isCliffordSemigroup S, ⟨e, f, ?_, ?_, fun h ↦
      Bool.false_ne_true (congrArg (fun x ↦ x.val.idx) h)⟩, ⟨a, b, fun h ↦ ?_⟩⟩
  · apply AlmostTrivialWeakLeftBrace.ext; dsimp only [e]
    rw [AlmostTrivialWeakLeftBrace.val_mul, Semigroup.StrongSemilattice.mk_mul_mk]
    exact congrArg (fun u ↦ (⟨false, ⟨u⟩⟩ : Semigroup.StrongSemilattice B.toGroupInverse))
      (mul_one _)
  · apply AlmostTrivialWeakLeftBrace.ext; dsimp only [f]
    rw [AlmostTrivialWeakLeftBrace.val_mul, Semigroup.StrongSemilattice.mk_mul_mk]
    exact congrArg (fun u ↦ (⟨true, ⟨u⟩⟩ : Semigroup.StrongSemilattice B.toGroupInverse))
      (mul_one _)
  · have h' := Semigroup.StrongSemilattice.mk_inj_iff.mp
      (congrArg AlmostTrivialWeakLeftBrace.val h)
    have h0 := congrArg (fun x : Semigroup.GroupAsInverseSemigroup (witnessFiber true) ↦
      (show Equiv.Perm (Fin 3) from x.val) 0) h'
    revert h0; decide

/-- Witness on `SkewLeftBrace.AsWeakBrace ZMod4LeftBrace`: `⟨ZMod4LeftBrace.mk 1⟩` is a
non-idempotent element of `deformedDistributiveSet` yielding a deformed Yang--Baxter solution. -/
private theorem zmod4LeftBrace_deformedDistributiveSet_witness :
    let z : SkewLeftBrace.AsWeakBrace ZMod4LeftBrace := ⟨ZMod4LeftBrace.mk 1⟩
    Nontrivial (SkewLeftBrace.AsWeakBrace ZMod4LeftBrace) ∧
      z ∉ InverseSemigroup.idempotents (SkewLeftBrace.AsWeakBrace ZMod4LeftBrace) ∧
      z ∈ deformedDistributiveSet (SkewLeftBrace.AsWeakBrace ZMod4LeftBrace) ∧
      YangBaxter.IsYBESolution (deformedSolution z) := by
  let z : SkewLeftBrace.AsWeakBrace ZMod4LeftBrace := ⟨ZMod4LeftBrace.mk 1⟩
  have hz : z ∈ deformedDistributiveSet (SkewLeftBrace.AsWeakBrace ZMod4LeftBrace) := fun a b ↦ by
    apply SkewLeftBrace.AsWeakBrace.ext; apply ZMod4LeftBrace.ext
    simp only [SkewLeftBrace.AsWeakBrace.val_add, SkewLeftBrace.AsWeakBrace.val_mul,
      SkewLeftBrace.AsWeakBrace.val_sub, ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_mul,
      ZMod4LeftBrace.val_sub]; ring
  refine ⟨inferInstance, fun hid ↦ ?_, hz, isYBESolution_deformedSolution_iff.mpr hz⟩
  have h := congrArg (fun x : SkewLeftBrace.AsWeakBrace ZMod4LeftBrace ↦ x.val.val)
    (InverseSemigroup.mem_idempotents_iff.mp hid)
  revert h; decide

@[ext] private structure S3Brace where
  fst : Fin 3
  snd : Fin 2
  deriving DecidableEq

private def s3Equiv : S3Brace ≃ Fin 3 × Fin 2 :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private instance instFintypeS3Brace : Fintype S3Brace :=
  Fintype.ofEquiv (Fin 3 × Fin 2) s3Equiv.symm

private def s3Mul (x y : S3Brace) : S3Brace :=
  ⟨x.fst + (if x.snd = 0 then y.fst else -y.fst), x.snd + y.snd⟩

private instance instAddGroupS3Brace : AddGroup S3Brace :=
  { zero := ⟨0, 0⟩, add := fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩
    neg := fun x ↦ ⟨-x.fst, -x.snd⟩, sub := fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩
    nsmul := fun n x ↦ ⟨n • x.fst, n • x.snd⟩, nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun n x ↦ S3Brace.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
    zsmul := fun n x ↦ ⟨n • x.fst, n • x.snd⟩, zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun n x ↦ S3Brace.ext (SubNegMonoid.zsmul_succ' n x.fst)
      (SubNegMonoid.zsmul_succ' n x.snd)
    zsmul_neg' := fun n x ↦ S3Brace.ext (SubNegMonoid.zsmul_neg' n x.fst)
      (SubNegMonoid.zsmul_neg' n x.snd)
    add_assoc := by decide, zero_add := by decide, add_zero := by decide
    neg_add_cancel := by decide, sub_eq_add_neg := by decide }

private instance instGroupS3Brace : Group S3Brace :=
  { one := ⟨0, 0⟩, mul := s3Mul, inv := fun x ↦ ⟨if x.snd = 0 then -x.fst else x.fst, -x.snd⟩
    npow := fun n x ↦ Nat.rec ⟨0, 0⟩ (fun _ acc ↦ s3Mul acc x) n
    npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl
    mul_assoc := by decide, one_mul := by decide, mul_one := by decide
    inv_mul_cancel := by decide }

private instance instSkewLeftBraceS3Brace : SkewLeftBrace S3Brace where
  mul_add := by decide

/-- Strict-inclusion separation witness for `deformedDistributiveSet` and both directions of
`isYBESolution_deformedSolution_iff` on the 6-element non-abelian skew brace $S_3$. -/
theorem exists_nontrivial_deformedDistributiveSet_strict_between :
    ∃ (S : Type) (inst : DualWeakLeftBrace S),
      Nontrivial S ∧ ∃ z w : S,
        z ∈ @deformedDistributiveSet S inst ∧
        z ∉ @InverseSemigroup.idempotents S inst.toSemigroup ∧
        w ∉ @deformedDistributiveSet S inst ∧
        YangBaxter.IsYBESolution (@deformedSolution S inst z) ∧
        ¬ YangBaxter.IsYBESolution (@deformedSolution S inst w) := by
  let S := SkewLeftBrace.AsWeakBrace S3Brace
  let z : S := ⟨⟨0, 1⟩⟩; let w : S := ⟨⟨1, 0⟩⟩
  have hz_mem : z ∈ deformedDistributiveSet S := by
    rintro ⟨a⟩ ⟨b⟩; apply SkewLeftBrace.AsWeakBrace.ext
    change s3Mul ⟨a.fst + b.fst, a.snd + b.snd⟩ ⟨0, 1⟩ =
      ⟨(s3Mul a ⟨0, 1⟩).fst - (0 : Fin 3) + (s3Mul b ⟨0, 1⟩).fst,
       (s3Mul a ⟨0, 1⟩).snd - (1 : Fin 2) + (s3Mul b ⟨0, 1⟩).snd⟩
    revert a b; decide
  have hw_not_mem : w ∉ deformedDistributiveSet S := fun hw ↦ by
    have h := congrArg SkewLeftBrace.AsWeakBrace.val (hw ⟨⟨0, 1⟩⟩ ⟨⟨0, 1⟩⟩)
    change s3Mul ⟨(0 : Fin 3) + 0, (1 : Fin 2) + 1⟩ ⟨1, 0⟩ =
      ⟨(s3Mul ⟨0, 1⟩ ⟨1, 0⟩).fst - (1 : Fin 3) + (s3Mul ⟨0, 1⟩ ⟨1, 0⟩).fst,
       (s3Mul ⟨0, 1⟩ ⟨1, 0⟩).snd - (0 : Fin 2) + (s3Mul ⟨0, 1⟩ ⟨1, 0⟩).snd⟩ at h
    revert h; decide
  refine ⟨S, inferInstance, ⟨⟨z, w, fun h ↦ by cases congrArg (fun x : S ↦ x.val.fst) h⟩⟩,
    z, w, hz_mem, fun hz_id ↦ ?_, hw_not_mem, isYBESolution_deformedSolution_iff.mpr hz_mem,
    fun hybe ↦ hw_not_mem (isYBESolution_deformedSolution_iff.mp hybe)⟩
  have h := congrArg SkewLeftBrace.AsWeakBrace.val (InverseSemigroup.mem_idempotents_iff.mp hz_id)
  change s3Mul ⟨0, 1⟩ ⟨0, 1⟩ = ⟨0, 1⟩ at h; revert h; decide

end Witnesses

end DualWeakLeftBrace
end WeakLeftBrace

namespace WeakLeftBrace

/-- Separation witness on `BrandtFiveWeakBrace`: its braid solution is a quasi-bijective
Yang--Baxter solution that is neither quasi-left- nor quasi-right-non-degenerate. -/
theorem brandtFiveWeakBrace_quasiBijective_not_quasiLeftNondegenerate :
    Nontrivial BrandtFiveWeakBrace ∧
      YangBaxter.IsYBESolution (toBraidSolution BrandtFiveWeakBrace) ∧
      YangBaxter.IsQuasiBijective (toBraidSolution BrandtFiveWeakBrace) ∧
      ¬ YangBaxter.IsQuasiLeftNondegenerate (toBraidSolution BrandtFiveWeakBrace) ∧
      ¬ YangBaxter.IsQuasiRightNondegenerate (toBraidSolution BrandtFiveWeakBrace) ∧
      ¬ YangBaxter.IsQuasiNondegenerate (toBraidSolution BrandtFiveWeakBrace) := by
  have hnotL : ¬ YangBaxter.IsQuasiLeftNondegenerate (toBraidSolution BrandtFiveWeakBrace) := by
    intro hL
    obtain ⟨f, hcomm, -⟩ := (YangBaxter.isQuasiLeftNondegenerate_iff _).mp hL ⟨3⟩
    rw [ybeLeft_toBraidSolution, YangBaxter.isCommInverse_iff] at hcomm
    exact BrandtFiveWeakBrace.not_memSubgroup_lambdaFun_three <|
      Semigroup.memSubgroup_iff_exists_comm_inverse.mpr ⟨f, hcomm.1, hcomm.2.1, hcomm.2.2⟩
  have hnotR : ¬ YangBaxter.IsQuasiRightNondegenerate (toBraidSolution BrandtFiveWeakBrace) := by
    intro hR
    obtain ⟨g, hcomm, -⟩ := (YangBaxter.isQuasiRightNondegenerate_iff _).mp hR ⟨3⟩
    rw [ybeRight_toBraidSolution, YangBaxter.isCommInverse_iff] at hcomm
    exact BrandtFiveWeakBrace.not_memSubgroup_rhoFun_three <|
      Semigroup.memSubgroup_iff_exists_comm_inverse.mpr ⟨g, hcomm.1, hcomm.2.1, hcomm.2.2⟩
  exact ⟨inferInstance, isYBESolution_toBraidSolution, isQuasiBijective_toBraidSolution,
    hnotL, hnotR, fun hN ↦ hnotL ((YangBaxter.isQuasiNondegenerate_iff _).mp hN).1⟩

end WeakLeftBrace

end PaperLib
