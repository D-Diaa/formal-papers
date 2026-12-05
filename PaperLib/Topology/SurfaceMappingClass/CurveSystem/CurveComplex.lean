module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusIsotopy
public import PaperLib.Topology.SurfaceMappingClass.Torus
public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy

import PaperLib.Topology.Circle.MapDegree
import PaperLib.Topology.SurfaceMappingClass.TorusPants
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Projective Farey Rigidity and Unconditional Curve-Complex Rigidity on $T^2$ and $S^2$

Under standard Lean axioms, finite rigidity of `projectiveFareyGraph` under `GL (Fin 2) ℤ`, exact
geometric
intersection formula and classification `EssentialCurveClass (Circle × Circle) ≃ ProjectiveSlope`,
and unconditional curve/Farey complex finite rigidity on `Circle × Circle` and $S^2$.

## Main declarations

- `GL₂(ℤ)` action: `gl2ActProjectiveSlope`, `instMulActionGL2ProjectiveSlope`,
  `projectiveSlopeIntersection_gl2_smul`, `projectiveSlopeIntersection_eq_zero_iff`,
  `gl2ToProjectiveFareyAut`.
- Farey rigidity: `fareySlopeZero`, `fareySlopeInf`, `fareySlopeOne`, `fareyStdTriangle`,
  `isNClique_fareyStdTriangle`, `exists_unique_two_common_neighbors_of_farey_adj`,
  `exists_gl2_smul_eq_of_fareyTriangle`, `eq_one_of_fix_fareyStdTriangle`,
  `gl2ToProjectiveFareyAut_surjective`, `mem_ker_gl2ToProjectiveFareyAut_iff`,
  `ker_gl2ToProjectiveFareyAut_eq_closure`, `natCard_ker_gl2ToProjectiveFareyAut`,
  `existsUnique_aut_projectiveFareyGraph_of_maps_fareyStdTriangle`,
  `exists_gl2_smul_eq_of_maps_fareyStdTriangle`.
- Torus rigidity: `torusSlopeCurveClass`, `congr_torusHomeomorph_torusSlopeCurveClass`,
  `geomIntersectionNum_torusSlopeCurveClass`, `torusSlopeCurveClass_bijective`,
  `torusCurveEquivProjectiveSlope`, `torusCurveEquivProjectiveSlope_smul`, `torusFareyGraph`,
  `torusFareyGraphIsoProjectiveFareyGraph`, `torusMCGToFareyAut`, `torusHyperellipticInvolution`,
  `torusMCGToFareyAut_surjective`, `mem_ker_torusMCGToFareyAut_iff`,
  `ker_torusMCGToFareyAut_eq_closure`, `natCard_ker_torusMCGToFareyAut`, `torusDiagonalClass`,
  `torusStdRigidSet`, `torusStdRigidSet_finite_rigidity`, `torus_finite_rigidity`.
- Two-sphere rigidity: `sphere_two_curveGraph_aut_subsingleton`,
  `sphere_two_curveGraph_finite_rigidity`.

## Source correspondence

(`\label{subsec:smc-farey-torus-rigidity}`):
- `\label{thm:smc-farey-rigidity}`: `gl2ToProjectiveFareyAut`, `fareyStdTriangle`,
  `exists_unique_two_common_neighbors_of_farey_adj`, `gl2ToProjectiveFareyAut_surjective`,
  `natCard_ker_gl2ToProjectiveFareyAut`,
  `existsUnique_aut_projectiveFareyGraph_of_maps_fareyStdTriangle`.
- `\label{thm:smc-torus-sphere-rigidity}`: `torusCurveEquivProjectiveSlope`, `torusFareyGraph`,
  `torusFareyGraphIsoProjectiveFareyGraph`, `torusMCGToFareyAut_surjective`,
  `natCard_ker_torusMCGToFareyAut`, `torusStdRigidSet_finite_rigidity`, `torus_finite_rigidity`,
  `sphere_two_curveGraph_finite_rigidity`.
-/

public section

open Real Set Topology
open scoped MatrixGroups unitInterval

namespace TopologicalSpace

/-! ### 1. `GL₂(ℤ)` Action on `ProjectiveSlope` and Farey Automorphisms -/

section GL2Action

/-- Decidable equality on `ProjectiveSlope` inherited from `ℤ × ℤ`. -/
instance instDecidableEqProjectiveSlope : DecidableEq ProjectiveSlope :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

private lemma gl2_det_eq_one_or_neg_one (A : GL (Fin 2) ℤ) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 ∨ A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = -1 := by
  have hu : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  rw [Matrix.det_fin_two] at hu; exact Int.isUnit_iff.mp hu

/-- Multiplication by `A : GL (Fin 2) ℤ` preserves coprimality of integer pairs `(p, q)`. -/
theorem gl2_mul_gcd_eq_one (A : GL (Fin 2) ℤ) (p q : ℤ) (hgcd : Int.gcd p q = 1) :
    Int.gcd (A.1 0 0 * p + A.1 0 1 * q) (A.1 1 0 * p + A.1 1 1 * q) = 1 := by
  let x := A.1 0 0 * p + A.1 0 1 * q; let y := A.1 1 0 * p + A.1 1 1 * q
  have hdv : ∀ d : ℤ, A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = d →
      (Int.gcd x y : ℤ) ∣ d * p ∧ (Int.gcd x y : ℤ) ∣ d * q := fun d hd ↦
    ⟨(show d * p = A.1 1 1 * x - A.1 0 1 * y by dsimp [x, y]; linear_combination -p * hd) ▸
      dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) _),
     (show d * q = (-A.1 1 0) * x + A.1 0 0 * y by dsimp [x, y]; linear_combination -q * hd) ▸
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) _)⟩
  have hdvd : (Int.gcd x y : ℤ) ∣ p ∧ (Int.gcd x y : ℤ) ∣ q := by
    rcases gl2_det_eq_one_or_neg_one A with h | h
    · simpa using hdv 1 h
    · obtain ⟨h1, h2⟩ := hdv (-1) h
      exact ⟨dvd_neg.mp (by simpa using h1), dvd_neg.mp (by simpa using h2)⟩
  have h1 : Int.gcd x y ∣ Int.gcd p q := Int.dvd_gcd hdvd.1 hdvd.2
  rw [hgcd] at h1; exact Nat.eq_one_of_dvd_one h1

/-- Left projective action of `GL (Fin 2) ℤ` on `ProjectiveSlope`. -/
def gl2ActProjectiveSlope (A : GL (Fin 2) ℤ) (v : ProjectiveSlope) : ProjectiveSlope :=
  ProjectiveSlope.ofPrimitive
    ⟨(A.1 0 0 * v.p + A.1 0 1 * v.q, A.1 1 0 * v.p + A.1 1 1 * v.q),
      gl2_mul_gcd_eq_one A v.p v.q v.gcd_eq_one⟩

/-- Canonical `MulAction (GL (Fin 2) ℤ) ProjectiveSlope`. -/
instance instMulActionGL2ProjectiveSlope : MulAction (GL (Fin 2) ℤ) ProjectiveSlope where
  smul := gl2ActProjectiveSlope
  one_smul v := by
    change gl2ActProjectiveSlope 1 v = v
    rw [gl2ActProjectiveSlope,
      show (⟨((1 : GL (Fin 2) ℤ).1 0 0 * v.p + (1 : GL (Fin 2) ℤ).1 0 1 * v.q,
        (1 : GL (Fin 2) ℤ).1 1 0 * v.p + (1 : GL (Fin 2) ℤ).1 1 1 * v.q),
        gl2_mul_gcd_eq_one 1 v.p v.q v.gcd_eq_one⟩ : PrimitiveSlope) = ⟨v.1, v.2.1⟩ by
        ext <;> (simp [Units.val_one]; rfl),
      ProjectiveSlope.ofPrimitive_self]
  mul_smul A B v := by
    change gl2ActProjectiveSlope (A * B) v = gl2ActProjectiveSlope A (gl2ActProjectiveSlope B v)
    obtain ⟨s, hs, hsp, hsq⟩ := ProjectiveSlope.exists_sign_ofPrimitive
      ⟨(B.1 0 0 * v.p + B.1 0 1 * v.q, B.1 1 0 * v.p + B.1 1 1 * v.q),
        gl2_mul_gcd_eq_one B v.p v.q v.gcd_eq_one⟩
    refine ProjectiveSlope.ofPrimitive_eq_of_sign hs ?_ ?_ <;>
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, gl2ActProjectiveSlope,
        hsp, hsq] <;> rcases hs with rfl | rfl <;> ring

/-- Definitional unfolding of the `GL (Fin 2) ℤ` action on `ProjectiveSlope`. -/
theorem gl2_smul_def (A : GL (Fin 2) ℤ) (v : ProjectiveSlope) :
    A • v = gl2ActProjectiveSlope A v := by rfl

/-- The negative identity matrix `-1 : GL (Fin 2) ℤ` acts trivially on `ProjectiveSlope`. -/
@[simp, grind =] theorem neg_one_gl2_smul (v : ProjectiveSlope) : (-1 : GL (Fin 2) ℤ) • v = v := by
  rw [gl2_smul_def, gl2ActProjectiveSlope]
  conv_rhs => rw [← ProjectiveSlope.ofPrimitive_self v]
  refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := -1) (Or.inr rfl) ?_ ?_ <;>
    (simp [Units.val_neg, Units.val_one]; rfl)

/-- The `GL (Fin 2) ℤ` action preserves `projectiveSlopeIntersection`. -/
@[simp, grind =]
theorem projectiveSlopeIntersection_gl2_smul (A : GL (Fin 2) ℤ) (x y : ProjectiveSlope) :
    projectiveSlopeIntersection (A • x) (A • y) = projectiveSlopeIntersection x y := by
  rw [gl2_smul_def, gl2_smul_def, gl2ActProjectiveSlope, gl2ActProjectiveSlope,
    projectiveSlopeIntersection_ofPrimitive, projectiveSlopeIntersection_def,
    show (A.1 0 0 * x.p + A.1 0 1 * x.q) * (A.1 1 0 * y.p + A.1 1 1 * y.q) -
        (A.1 1 0 * x.p + A.1 1 1 * x.q) * (A.1 0 0 * y.p + A.1 0 1 * y.q) =
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * (x.1.1 * y.1.2 - x.1.2 * y.1.1) by
      change _ = _ * (x.p * y.q - x.q * y.p); ring, Int.natAbs_mul]
  rcases gl2_det_eq_one_or_neg_one A with h | h <;> rw [h] <;> simp

/-- Two projective slopes have intersection number `0` iff they are equal. -/
@[simp, grind =]
theorem projectiveSlopeIntersection_eq_zero_iff (u v : ProjectiveSlope) :
    projectiveSlopeIntersection u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, projectiveSlopeIntersection_self]⟩
  rw [projectiveSlopeIntersection_def, Int.natAbs_eq_zero] at h
  have heq : u.p * v.q = u.q * v.p := by change u.1.1 * v.1.2 = u.1.2 * v.1.1; omega
  by_cases hu0 : u.q = 0
  · have hup := u.p_eq_one_of_q_eq_zero hu0
    have hv0 : v.q = 0 := by rw [hu0, hup, one_mul, zero_mul] at heq; exact heq
    exact ProjectiveSlope.ext (hup.trans (v.p_eq_one_of_q_eq_zero hv0).symm) (hu0.trans hv0.symm)
  · by_cases hv0 : v.q = 0
    · have hvp := v.p_eq_one_of_q_eq_zero hv0
      exact absurd (by rw [hv0, hvp, mul_zero, mul_one] at heq; exact heq.symm) hu0
    · have hcop : ∀ w : ProjectiveSlope, IsCoprime w.q w.p := fun w ↦ by
        have h1 := Int.gcd_eq_gcd_ab w.p w.q; rw [w.gcd_eq_one, Nat.cast_one] at h1
        exact ⟨Int.gcdB w.p w.q, Int.gcdA w.p w.q, by linarith⟩
      have hqeq : u.q = v.q := Int.dvd_antisymm u.q_nonneg v.q_nonneg
        ((hcop u).dvd_of_dvd_mul_left ⟨v.p, by linarith⟩)
        ((hcop v).dvd_of_dvd_mul_left ⟨u.p, by linarith⟩)
      exact ProjectiveSlope.ext (mul_right_cancel₀ hv0 (by rw [heq, hqeq, mul_comm])) hqeq

/-- Adjacency in `projectiveFareyGraph` is invariant under `GL (Fin 2) ℤ`. -/
@[grind =] theorem projectiveFareyGraph_adj_gl2_smul (A : GL (Fin 2) ℤ) {u v : ProjectiveSlope} :
    projectiveFareyGraph.Adj (A • u) (A • v) ↔ projectiveFareyGraph.Adj u v := by
  simp [projectiveFareyGraph_adj]

/-- Homomorphism `GL (Fin 2) ℤ →* SimpleGraph.Aut projectiveFareyGraph`. -/
def gl2ToProjectiveFareyAut : GL (Fin 2) ℤ →* SimpleGraph.Aut projectiveFareyGraph where
  toFun A :=
    { toEquiv := MulAction.toPerm A
      map_rel_iff' := by intro u v; exact projectiveFareyGraph_adj_gl2_smul A }
  map_one' := RelIso.ext fun v ↦ one_smul (GL (Fin 2) ℤ) v
  map_mul' A B := RelIso.ext fun v ↦ mul_smul A B v

/-- Evaluation of `gl2ToProjectiveFareyAut A` on a projective slope `x`. -/
@[simp, grind =] theorem gl2ToProjectiveFareyAut_apply (A : GL (Fin 2) ℤ) (x : ProjectiveSlope) :
    gl2ToProjectiveFareyAut A x = A • x := by rfl

private lemma natCard_subgroup_of_mem_iff_pair {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g ≠ 1) (hH : ∀ x : G, x ∈ H ↔ x = 1 ∨ x = g) : Nat.card H = 2 := by
  let e : Bool ≃ H :=
    { toFun := fun b ↦ if b then ⟨g, (hH g).mpr (Or.inr rfl)⟩ else ⟨1, (hH 1).mpr (Or.inl rfl)⟩
      invFun := fun x ↦ by classical exact decide (x.1 = g)
      left_inv := fun b ↦ by cases b <;> simp [hg.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by rcases (hH x).mp hx with rfl | rfl <;> simp [hg.symm] }
  rw [← Nat.card_congr e]; simp

end GL2Action

/-! ### 2. Standard Farey Triangle, Common Neighbors, and Unconditional Farey Rigidity -/

section FareyRigidity

/-- First standard Farey triangle vertex `(1, 0)` (meridian slope). -/
def fareySlopeZero : ProjectiveSlope := ProjectiveSlope.ofPrimitive ⟨(1, 0), by decide⟩

/-- Second standard Farey triangle vertex `(0, 1)` (longitude slope). -/
def fareySlopeInf : ProjectiveSlope := ProjectiveSlope.ofPrimitive ⟨(0, 1), by decide⟩

/-- Third standard Farey triangle vertex `(1, 1)` (diagonal slope). -/
def fareySlopeOne : ProjectiveSlope := ProjectiveSlope.ofPrimitive ⟨(1, 1), by decide⟩

/-- The standard Farey triangle `{(1, 0), (0, 1), (1, 1)}` in `ProjectiveSlope`. -/
def fareyStdTriangle : Finset ProjectiveSlope := {fareySlopeZero, fareySlopeInf, fareySlopeOne}

/-- Numerator coordinate of `fareySlopeZero` is `1`. -/
@[simp, grind =] theorem fareySlopeZero_p : fareySlopeZero.p = 1 := by
  change (ProjectiveSlope.ofPrimitive ⟨(1, 0), by decide⟩).1.1 = 1
  simp [ProjectiveSlope.ofPrimitive_def]

/-- Denominator coordinate of `fareySlopeZero` is `0`. -/
@[simp, grind =] theorem fareySlopeZero_q : fareySlopeZero.q = 0 := by
  change (ProjectiveSlope.ofPrimitive ⟨(1, 0), by decide⟩).1.2 = 0
  simp [ProjectiveSlope.ofPrimitive_def]

/-- Numerator coordinate of `fareySlopeInf` is `0`. -/
@[simp, grind =] theorem fareySlopeInf_p : fareySlopeInf.p = 0 := by
  change (ProjectiveSlope.ofPrimitive ⟨(0, 1), by decide⟩).1.1 = 0
  simp [ProjectiveSlope.ofPrimitive_def]

/-- Denominator coordinate of `fareySlopeInf` is `1`. -/
@[simp, grind =] theorem fareySlopeInf_q : fareySlopeInf.q = 1 := by
  change (ProjectiveSlope.ofPrimitive ⟨(0, 1), by decide⟩).1.2 = 1
  simp [ProjectiveSlope.ofPrimitive_def]

/-- Numerator coordinate of `fareySlopeOne` is `1`. -/
@[simp, grind =] theorem fareySlopeOne_p : fareySlopeOne.p = 1 := by
  change (ProjectiveSlope.ofPrimitive ⟨(1, 1), by decide⟩).1.1 = 1
  simp [ProjectiveSlope.ofPrimitive_def]

/-- Denominator coordinate of `fareySlopeOne` is `1`. -/
@[simp, grind =] theorem fareySlopeOne_q : fareySlopeOne.q = 1 := by
  change (ProjectiveSlope.ofPrimitive ⟨(1, 1), by decide⟩).1.2 = 1
  simp [ProjectiveSlope.ofPrimitive_def]

/-- `fareySlopeZero` and `fareySlopeInf` are adjacent in `projectiveFareyGraph`. -/
theorem farey_adj_zero_inf : projectiveFareyGraph.Adj fareySlopeZero fareySlopeInf := by
  rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
  change (fareySlopeZero.p * fareySlopeInf.q - fareySlopeZero.q * fareySlopeInf.p).natAbs = 1; simp

/-- `fareySlopeInf` and `fareySlopeOne` are adjacent in `projectiveFareyGraph`. -/
theorem farey_adj_inf_one : projectiveFareyGraph.Adj fareySlopeInf fareySlopeOne := by
  rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
  change (fareySlopeInf.p * fareySlopeOne.q - fareySlopeInf.q * fareySlopeOne.p).natAbs = 1; simp

/-- `fareySlopeZero` and `fareySlopeOne` are adjacent in `projectiveFareyGraph`. -/
theorem farey_adj_zero_one : projectiveFareyGraph.Adj fareySlopeZero fareySlopeOne := by
  rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
  change (fareySlopeZero.p * fareySlopeOne.q - fareySlopeZero.q * fareySlopeOne.p).natAbs = 1; simp

/-- The standard Farey triangle has cardinality `3`. -/
@[simp] theorem fareyStdTriangle_card : fareyStdTriangle.card = 3 := by
  simp [fareyStdTriangle, projectiveFareyGraph.ne_of_adj farey_adj_zero_inf,
    projectiveFareyGraph.ne_of_adj farey_adj_zero_one,
    projectiveFareyGraph.ne_of_adj farey_adj_inf_one]

/-- The standard Farey triangle is a 3-clique in `projectiveFareyGraph`. -/
theorem isNClique_fareyStdTriangle : projectiveFareyGraph.IsNClique 3 fareyStdTriangle := by
  refine ⟨fun x hx y hy hne ↦ ?_, fareyStdTriangle_card⟩
  simp only [Finset.mem_coe, fareyStdTriangle, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | exact farey_adj_zero_inf | exact farey_adj_zero_inf.symm |
      exact farey_adj_zero_one | exact farey_adj_zero_one.symm |
      exact farey_adj_inf_one | exact farey_adj_inf_one.symm

private def fareySlopeNegOne : ProjectiveSlope := ProjectiveSlope.ofPrimitive ⟨(-1, 1), by decide⟩

private lemma fareySlopeNegOne_p : fareySlopeNegOne.p = -1 := by
  change (ProjectiveSlope.ofPrimitive ⟨(-1, 1), by decide⟩).1.1 = -1
  simp [ProjectiveSlope.ofPrimitive_def]

private lemma fareySlopeNegOne_q : fareySlopeNegOne.q = 1 := by
  change (ProjectiveSlope.ofPrimitive ⟨(-1, 1), by decide⟩).1.2 = 1
  simp [ProjectiveSlope.ofPrimitive_def]

private lemma farey_common_neighbors_std (z : ProjectiveSlope) :
    projectiveFareyGraph.Adj fareySlopeZero z ∧ projectiveFareyGraph.Adj fareySlopeInf z ↔
      z = fareySlopeOne ∨ z = fareySlopeNegOne := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
  · rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def] at h0 h1
    have hq_abs : z.q.natAbs = 1 := by
      change (fareySlopeZero.p * z.q - fareySlopeZero.q * z.p).natAbs = 1 at h0; simpa using h0
    have hp_abs : z.p.natAbs = 1 := by
      change (fareySlopeInf.p * z.q - fareySlopeInf.q * z.p).natAbs = 1 at h1; simpa using h1
    have hq : z.q = 1 := by
      have := z.q_nonneg; rcases Int.natAbs_eq_iff.mp hq_abs with h | h <;> omega
    rcases Int.natAbs_eq_iff.mp hp_abs with hp | hp
    · exact Or.inl (ProjectiveSlope.ext (by simpa using hp) (by simpa using hq))
    · exact Or.inr (ProjectiveSlope.ext (by rw [fareySlopeNegOne_p]; exact hp)
        (by rw [fareySlopeNegOne_q]; exact hq))
  · rintro (rfl | rfl)
    · exact ⟨farey_adj_zero_one, farey_adj_inf_one⟩
    · refine ⟨?_, ?_⟩ <;> rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
      · change (fareySlopeZero.p * fareySlopeNegOne.q -
          fareySlopeZero.q * fareySlopeNegOne.p).natAbs = 1
        simp [fareySlopeNegOne_p, fareySlopeNegOne_q]
      · change (fareySlopeInf.p * fareySlopeNegOne.q -
          fareySlopeInf.q * fareySlopeNegOne.p).natAbs = 1
        simp [fareySlopeNegOne_p, fareySlopeNegOne_q]

private lemma exists_gl2_smul_edge {x y : ProjectiveSlope} (hxy : projectiveFareyGraph.Adj x y) :
    ∃ A : GL (Fin 2) ℤ, A • fareySlopeZero = x ∧ A • fareySlopeInf = y := by
  let A : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![x.p, y.p], ![x.q, y.q]]) <|
    by
      rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def] at hxy
      rw [Matrix.det_fin_two_of, Int.isUnit_iff_natAbs_eq]
      change (x.1.1 * y.1.2 - y.1.1 * x.1.2).natAbs = 1
      simpa [mul_comm] using hxy
  refine ⟨A, ?_, ?_⟩
  · rw [gl2_smul_def, gl2ActProjectiveSlope]
    conv_rhs => rw [← ProjectiveSlope.ofPrimitive_self x]
    refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := 1) (Or.inl rfl) ?_ ?_ <;> (simp [A]; rfl)
  · rw [gl2_smul_def, gl2ActProjectiveSlope]
    conv_rhs => rw [← ProjectiveSlope.ofPrimitive_self y]
    refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := 1) (Or.inl rfl) ?_ ?_ <;> (simp [A]; rfl)

/-- **Farey edge unique common neighbors**: every adjacent pair `x, y` in `projectiveFareyGraph`
has exactly two distinct common neighbors `z₁ ≠ z₂`. -/
theorem exists_unique_two_common_neighbors_of_farey_adj {x y : ProjectiveSlope}
    (hxy : projectiveFareyGraph.Adj x y) :
    ∃ z₁ z₂ : ProjectiveSlope, z₁ ≠ z₂ ∧
      projectiveFareyGraph.Adj x z₁ ∧ projectiveFareyGraph.Adj y z₁ ∧
      projectiveFareyGraph.Adj x z₂ ∧ projectiveFareyGraph.Adj y z₂ ∧
      ∀ z : ProjectiveSlope,
        projectiveFareyGraph.Adj x z → projectiveFareyGraph.Adj y z → z = z₁ ∨ z = z₂ := by
  obtain ⟨A, hA0, hA1⟩ := exists_gl2_smul_edge hxy
  have hneg := (farey_common_neighbors_std fareySlopeNegOne).mpr (Or.inr rfl)
  refine ⟨A • fareySlopeOne, A • fareySlopeNegOne, fun heq ↦ by
      have hp := congrArg ProjectiveSlope.p (MulAction.injective A heq)
      rw [fareySlopeOne_p, fareySlopeNegOne_p] at hp; omega,
    by rw [← hA0, projectiveFareyGraph_adj_gl2_smul]; exact farey_adj_zero_one,
    by rw [← hA1, projectiveFareyGraph_adj_gl2_smul]; exact farey_adj_inf_one,
    by rw [← hA0, projectiveFareyGraph_adj_gl2_smul]; exact hneg.1,
    by rw [← hA1, projectiveFareyGraph_adj_gl2_smul]; exact hneg.2, fun z hxz hyz ↦ ?_⟩
  have hz0 : projectiveFareyGraph.Adj fareySlopeZero (A⁻¹ • z) := by
    rw [← projectiveFareyGraph_adj_gl2_smul A, hA0, smul_inv_smul]; exact hxz
  have hz1 : projectiveFareyGraph.Adj fareySlopeInf (A⁻¹ • z) := by
    rw [← projectiveFareyGraph_adj_gl2_smul A, hA1, smul_inv_smul]; exact hyz
  rcases (farey_common_neighbors_std (A⁻¹ • z)).mp ⟨hz0, hz1⟩ with h | h
  · exact Or.inl (by rw [← h, smul_inv_smul])
  · exact Or.inr (by rw [← h, smul_inv_smul])

/-- **Transitivity of `GL (Fin 2) ℤ` on ordered Farey triangles**. -/
theorem exists_gl2_smul_eq_of_fareyTriangle {u v w : ProjectiveSlope}
    (huv : projectiveFareyGraph.Adj u v) (hvw : projectiveFareyGraph.Adj v w)
    (huw : projectiveFareyGraph.Adj u w) :
    ∃ A : GL (Fin 2) ℤ,
      A • fareySlopeZero = u ∧ A • fareySlopeInf = v ∧ A • fareySlopeOne = w := by
  obtain ⟨A₀, h0, h1⟩ := exists_gl2_smul_edge huv
  have hw0 : projectiveFareyGraph.Adj fareySlopeZero (A₀⁻¹ • w) := by
    rw [← projectiveFareyGraph_adj_gl2_smul A₀, h0, smul_inv_smul]; exact huw
  have hw1 : projectiveFareyGraph.Adj fareySlopeInf (A₀⁻¹ • w) := by
    rw [← projectiveFareyGraph_adj_gl2_smul A₀, h1, smul_inv_smul]; exact hvw
  rcases (farey_common_neighbors_std (A₀⁻¹ • w)).mp ⟨hw0, hw1⟩ with hw | hw
  · exact ⟨A₀, h0, h1, by rw [← hw, smul_inv_smul]⟩
  · let D : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![1, 0], ![0, -1]])
      (by rw [Matrix.det_fin_two_of]; norm_num)
    have hD0 : D • fareySlopeZero = fareySlopeZero := by
      rw [gl2_smul_def, gl2ActProjectiveSlope]
      conv_rhs => rw [← ProjectiveSlope.ofPrimitive_self fareySlopeZero]
      refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := 1) (Or.inl rfl)
        (by change _ = 1 * fareySlopeZero.p; simp [D])
        (by change _ = 1 * fareySlopeZero.q; simp [D])
    have hD1 : D • fareySlopeInf = fareySlopeInf := by
      rw [gl2_smul_def, gl2ActProjectiveSlope]
      conv_rhs => rw [← ProjectiveSlope.ofPrimitive_self fareySlopeInf]
      refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := -1) (Or.inr rfl)
        (by change _ = -1 * fareySlopeInf.p; simp [D])
        (by change _ = -1 * fareySlopeInf.q; simp [D])
    have hD2 : D • fareySlopeOne = fareySlopeNegOne := by
      rw [gl2_smul_def, gl2ActProjectiveSlope, fareySlopeNegOne]
      refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := -1) (Or.inr rfl) ?_ ?_ <;> simp [D]
    exact ⟨A₀ * D, by rw [mul_smul, hD0, h0], by rw [mul_smul, hD1, h1],
      by rw [mul_smul, hD2, ← hw, smul_inv_smul]⟩

private lemma aut_fix_other_common_neighbor (f : SimpleGraph.Aut projectiveFareyGraph)
    {x y z₁ z₂ : ProjectiveSlope} (hxy : projectiveFareyGraph.Adj x y) (hne : z₁ ≠ z₂)
    (hxz₁ : projectiveFareyGraph.Adj x z₁) (hyz₁ : projectiveFareyGraph.Adj y z₁)
    (hxz₂ : projectiveFareyGraph.Adj x z₂) (hyz₂ : projectiveFareyGraph.Adj y z₂)
    (hfx : f x = x) (hfy : f y = y) (hfz₁ : f z₁ = z₁) : f z₂ = z₂ := by
  obtain ⟨w₁, w₂, -, -, -, -, -, hall⟩ := exists_unique_two_common_neighbors_of_farey_adj hxy
  have hf_x : projectiveFareyGraph.Adj x (f z₂) := by rw [← hfx]; exact f.map_rel_iff.mpr hxz₂
  have hf_y : projectiveFareyGraph.Adj y (f z₂) := by rw [← hfy]; exact f.map_rel_iff.mpr hyz₂
  have hfz₂_ne : f z₂ ≠ z₁ := fun h ↦ hne (f.injective (hfz₁.trans h.symm))
  rcases hall z₁ hxz₁ hyz₁ with rfl | rfl <;> rcases hall z₂ hxz₂ hyz₂ with rfl | rfl <;>
    rcases hall (f z₂) hf_x hf_y with h | h <;>
    first | exact (hne rfl).elim | exact (hfz₂_ne h).elim | exact h

private def intSlope (n : ℤ) : ProjectiveSlope := ⟨(n, 1), by simp, Or.inl zero_lt_one⟩

private lemma intSlope_adj_zero (n : ℤ) : projectiveFareyGraph.Adj fareySlopeZero (intSlope n) := by
  rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
  change (fareySlopeZero.p * 1 - fareySlopeZero.q * n).natAbs = 1; simp

private lemma intSlope_adj_succ (n : ℤ) :
    projectiveFareyGraph.Adj (intSlope n) (intSlope (n + 1)) := by
  rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
  change (n * 1 - 1 * (n + 1)).natAbs = 1; simp

private lemma int_gcd_eq_one_of_linear_comb {a b x y : ℤ} (h : x * a + y * b = 1) :
    Int.gcd a b = 1 := Nat.eq_one_of_dvd_one <| Int.natCast_dvd_natCast.mp <| by
  rw [Nat.cast_one, ← h]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) x)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) y)

/-- **Triviality of the pointwise stabilizer of `fareyStdTriangle`** in
`SimpleGraph.Aut projectiveFareyGraph`. -/
theorem eq_one_of_fix_fareyStdTriangle (f : SimpleGraph.Aut projectiveFareyGraph)
    (h0 : f fareySlopeZero = fareySlopeZero) (h1 : f fareySlopeInf = fareySlopeInf)
    (h2 : f fareySlopeOne = fareySlopeOne) : f = 1 := by
  have hstep_up : ∀ n : ℤ, f (intSlope n) = intSlope n →
      f (intSlope (n + 1)) = intSlope (n + 1) → f (intSlope (n + 2)) = intSlope (n + 2) :=
    fun n hn hn1 ↦ aut_fix_other_common_neighbor f (intSlope_adj_zero (n + 1))
      (fun h ↦ by have hp : n = n + 2 := congrArg ProjectiveSlope.p h; omega)
      (intSlope_adj_zero n) (intSlope_adj_succ n).symm (intSlope_adj_zero (n + 2))
      (by simpa [add_assoc] using intSlope_adj_succ (n + 1)) h0 hn1 hn
  have hstep_down : ∀ n : ℤ, f (intSlope n) = intSlope n →
      f (intSlope (n - 1)) = intSlope (n - 1) → f (intSlope (n - 2)) = intSlope (n - 2) :=
    fun n hn hn1 ↦ aut_fix_other_common_neighbor f (intSlope_adj_zero (n - 1))
      (fun h ↦ by have hp : n = n - 2 := congrArg ProjectiveSlope.p h; omega)
      (intSlope_adj_zero n) (by simpa [sub_add_cancel] using intSlope_adj_succ (n - 1))
      (intSlope_adj_zero (n - 2))
      (by simpa [show n - 2 + 1 = n - 1 by omega] using (intSlope_adj_succ (n - 2)).symm) h0 hn1 hn
  have hint0 : f (intSlope 0) = intSlope 0 := by
    rwa [show intSlope 0 = fareySlopeInf from ProjectiveSlope.ext fareySlopeInf_p.symm
      fareySlopeInf_q.symm]
  have hint1 : f (intSlope 1) = intSlope 1 := by
    rwa [show intSlope 1 = fareySlopeOne from ProjectiveSlope.ext fareySlopeOne_p.symm
      fareySlopeOne_q.symm]
  have hnat_pos : ∀ k : ℕ, f (intSlope k) = intSlope k ∧
      f (intSlope (k + 1)) = intSlope (k + 1) := fun k ↦ by
    induction k with
    | zero => exact ⟨hint0, by simpa using hint1⟩
    | succ k ih =>
      have h := hstep_up k ih.1 ih.2
      exact ⟨ih.2, by simpa [Nat.cast_add, add_assoc, show (1 : ℤ) + 1 = 2 by rfl] using h⟩
  have hnat_neg : ∀ k : ℕ, f (intSlope (1 - k)) = intSlope (1 - k) ∧
      f (intSlope (-(k : ℤ))) = intSlope (-(k : ℤ)) := fun k ↦ by
    induction k with
    | zero => exact ⟨by simpa using hint1, by simpa using hint0⟩
    | succ k ih =>
      refine ⟨by simpa [Nat.cast_add, sub_eq_add_neg] using ih.2, ?_⟩
      have h := hstep_down (1 - k) ih.1 (by simpa [sub_sub] using ih.2)
      rwa [show (1 - (k : ℤ)) - 2 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have hfix_all : ∀ n : ℕ, ∀ v : ProjectiveSlope, v.q.toNat ≤ n → f v = v := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hle; have hvnn := v.q_nonneg
      by_cases hq0 : v.q = 0
      · have hv0 : v = fareySlopeZero := ProjectiveSlope.ext
          (by rw [fareySlopeZero_p]; exact v.p_eq_one_of_q_eq_zero hq0)
          (by rw [fareySlopeZero_q]; exact hq0)
        rw [hv0, h0]
      · by_cases hq1 : v.q = 1
        · rw [show v = intSlope v.p from ProjectiveSlope.ext rfl hq1]
          rcases Int.eq_nat_or_neg v.p with ⟨k, hk | hk⟩ <;> rw [hk]
          · exact (hnat_pos k).1
          · exact (hnat_neg k).2
        · let p : ℤ := v.p; let q : ℤ := v.q
          have hbez : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
            have h := Int.gcd_eq_gcd_ab p q; rw [v.gcd_eq_one, Nat.cast_one] at h; linarith
          let b₀ : ℤ := Int.gcdA p q; let qL : ℤ := b₀ % q
          let pL : ℤ := -Int.gcdB p q - p * (b₀ / q)
          have hdetL : p * qL - q * pL = 1 := by
            have hmod : qL = b₀ - q * (b₀ / q) := by have := Int.emod_add_mul_ediv b₀ q; linarith
            dsimp only [pL, b₀] at *; rw [hmod]; linarith
          have hqL_nn : 0 ≤ qL := Int.emod_nonneg b₀ (by omega)
          have hqL_lt : qL < q := by
            simpa [Int.natAbs_of_nonneg (by omega : 0 ≤ q)] using
              Int.emod_lt b₀ (show q ≠ 0 by omega)
          have hqL_pos : 0 < qL := by
            by_contra hle0; have h0' : qL = 0 := by omega
            rw [h0', mul_zero, zero_sub] at hdetL
            have := Nat.eq_one_of_dvd_one
              (Int.natAbs_dvd_natAbs.mpr (⟨-pL, by linarith⟩ : q ∣ 1)); omega
          let pR : ℤ := p - pL; let qR : ℤ := q - qL
          have hdetLR : pR * qL - qR * pL = 1 := by dsimp only [pR, qR]; linarith
          let uL : ProjectiveSlope := ⟨(pL, qL),
            int_gcd_eq_one_of_linear_comb (x := -q) (y := p) (by linarith), Or.inl hqL_pos⟩
          let uR : ProjectiveSlope := ⟨(pR, qR),
            int_gcd_eq_one_of_linear_comb (x := q) (y := -p) (by linarith), Or.inl (by omega)⟩
          let w : ProjectiveSlope := ProjectiveSlope.ofPrimitive
            ⟨(pL - pR, qL - qR), int_gcd_eq_one_of_linear_comb (x := -qR) (y := pR) (by linarith)⟩
          have hw_q : w.q < v.q := by
            obtain ⟨s, hs, -, hsq⟩ := ProjectiveSlope.exists_sign_ofPrimitive
              ⟨(pL - pR, qL - qR),
                int_gcd_eq_one_of_linear_comb (x := -qR) (y := pR) (by linarith)⟩
            have hw_nn := w.q_nonneg; dsimp only at hsq
            rcases hs with rfl | rfl <;> (change w.q = _ at hsq; omega)
          have huL_q : uL.q < v.q := hqL_lt
          have huR_q : uR.q < v.q := by change qR < q; omega
          exact aut_fix_other_common_neighbor f
            (by rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
                change (pL * qR - qL * pR).natAbs = 1
                rw [show pL * qR - qL * pR = -(pR * qL - qR * pL) by ring, hdetLR]; rfl)
            (fun heq ↦ by rw [heq] at hw_q; exact lt_irrefl _ hw_q)
            (by rw [projectiveFareyGraph_adj, ← ProjectiveSlope.ofPrimitive_self uL,
                  projectiveSlopeIntersection_ofPrimitive]
                change (pL * (qL - qR) - qL * (pL - pR)).natAbs = 1
                rw [show pL * (qL - qR) - qL * (pL - pR) = pR * qL - qR * pL by ring, hdetLR]; rfl)
            (by rw [projectiveFareyGraph_adj, ← ProjectiveSlope.ofPrimitive_self uR,
                  projectiveSlopeIntersection_ofPrimitive]
                change (pR * (qL - qR) - qR * (pL - pR)).natAbs = 1
                rw [show pR * (qL - qR) - qR * (pL - pR) = pR * qL - qR * pL by ring, hdetLR]; rfl)
            (by rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
                change (pL * q - qL * p).natAbs = 1
                rw [show pL * q - qL * p = -(p * qL - q * pL) by ring, hdetL]; rfl)
            (by rw [projectiveFareyGraph_adj, projectiveSlopeIntersection_def]
                change (pR * q - qR * p).natAbs = 1
                rw [show pR * q - qR * p = 1 by dsimp only [pR, qR]; linarith]; rfl)
            (ih uL.q.toNat (by omega) uL le_rfl) (ih uR.q.toNat (by omega) uR le_rfl)
            (ih w.q.toNat (by omega) w le_rfl)
  exact RelIso.ext fun v ↦ hfix_all v.q.toNat v le_rfl

/-- Surjectivity of `gl2ToProjectiveFareyAut`. -/
theorem gl2ToProjectiveFareyAut_surjective : Function.Surjective gl2ToProjectiveFareyAut := by
  intro f
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl2_smul_eq_of_fareyTriangle
    (f.map_rel_iff.mpr farey_adj_zero_inf) (f.map_rel_iff.mpr farey_adj_inf_one)
    (f.map_rel_iff.mpr farey_adj_zero_one)
  refine ⟨A, inv_mul_eq_one.mp (eq_one_of_fix_fareyStdTriangle ((gl2ToProjectiveFareyAut A)⁻¹ * f)
    ((gl2ToProjectiveFareyAut A).symm_apply_eq.mpr hA0.symm)
    ((gl2ToProjectiveFareyAut A).symm_apply_eq.mpr hA1.symm)
    ((gl2ToProjectiveFareyAut A).symm_apply_eq.mpr hA2.symm))⟩

private lemma exists_sign_gl2_smul_eq (A : GL (Fin 2) ℤ) {v w : ProjectiveSlope} (h : A • v = w) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      w.p = s * (A.1 0 0 * v.p + A.1 0 1 * v.q) ∧ w.q = s * (A.1 1 0 * v.p + A.1 1 1 * v.q) := by
  obtain ⟨s, hs, hp, hq⟩ := ProjectiveSlope.exists_sign_ofPrimitive
    ⟨(A.1 0 0 * v.p + A.1 0 1 * v.q, A.1 1 0 * v.p + A.1 1 1 * v.q),
      gl2_mul_gcd_eq_one A v.p v.q v.gcd_eq_one⟩
  rw [gl2_smul_def, gl2ActProjectiveSlope] at h; rw [h] at hp hq; exact ⟨s, hs, hp, hq⟩

/-- Exact kernel characterization: `A ∈ gl2ToProjectiveFareyAut.ker ↔ A = 1 ∨ A = -1`. -/
theorem mem_ker_gl2ToProjectiveFareyAut_iff (A : GL (Fin 2) ℤ) :
    A ∈ gl2ToProjectiveFareyAut.ker ↔ A = 1 ∨ A = -1 := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rw [MonoidHom.mem_ker] at hA
    obtain ⟨s₀, hs₀, h0p, h0q⟩ := exists_sign_gl2_smul_eq A (by
      simpa using congrArg (fun f : SimpleGraph.Aut projectiveFareyGraph ↦ f fareySlopeZero) hA)
    obtain ⟨s₁, hs₁, h1p, h1q⟩ := exists_sign_gl2_smul_eq A (by
      simpa using congrArg (fun f : SimpleGraph.Aut projectiveFareyGraph ↦ f fareySlopeInf) hA)
    obtain ⟨s₂, hs₂, h2p, h2q⟩ := exists_sign_gl2_smul_eq A (by
      simpa using congrArg (fun f : SimpleGraph.Aut projectiveFareyGraph ↦ f fareySlopeOne) hA)
    simp only [fareySlopeZero_p, fareySlopeZero_q, mul_one, mul_zero, add_zero] at h0p h0q
    simp only [fareySlopeInf_p, fareySlopeInf_q, mul_one, mul_zero, zero_add] at h1p h1q
    simp only [fareySlopeOne_p, fareySlopeOne_q, mul_one] at h2p h2q
    have ha00 : A.1 0 0 = s₀ := by rcases hs₀ with rfl | rfl <;> omega
    have ha10 : A.1 1 0 = 0 := by rcases hs₀ with rfl | rfl <;> omega
    have ha01 : A.1 0 1 = 0 := by rcases hs₁ with rfl | rfl <;> omega
    have ha11 : A.1 1 1 = s₁ := by rcases hs₁ with rfl | rfl <;> omega
    have hs01 : s₀ = s₁ := by
      rw [ha00, ha01] at h2p; rw [ha10, ha11] at h2q
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;>
        rcases hs₂ with rfl | rfl <;> omega
    rcases hs₀ with rfl | rfl
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha10, ha11, ← hs01]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha10, ha11, ← hs01]
  · rintro (rfl | rfl)
    · exact map_one gl2ToProjectiveFareyAut
    · rw [MonoidHom.mem_ker]; exact RelIso.ext fun v ↦ neg_one_gl2_smul v

/-- The kernel of `gl2ToProjectiveFareyAut` is generated by `-1`. -/
theorem ker_gl2ToProjectiveFareyAut_eq_closure :
    gl2ToProjectiveFareyAut.ker = Subgroup.closure {(-1 : GL (Fin 2) ℤ)} := by
  refine le_antisymm (fun A hA ↦ ?_) ((Subgroup.closure_le _).mpr
    (Set.singleton_subset_iff.mpr ((mem_ker_gl2ToProjectiveFareyAut_iff (-1)).mpr (Or.inr rfl))))
  rcases (mem_ker_gl2ToProjectiveFareyAut_iff A).mp hA with rfl | rfl
  · exact one_mem _
  · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- The kernel of `gl2ToProjectiveFareyAut` has exact order `2`. -/
theorem natCard_ker_gl2ToProjectiveFareyAut : Nat.card gl2ToProjectiveFareyAut.ker = 2 :=
  natCard_subgroup_of_mem_iff_pair
    (fun h ↦ by
      have h0 := congrArg (fun M : GL (Fin 2) ℤ ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
      norm_num at h0)
    mem_ker_gl2ToProjectiveFareyAut_iff

/-- **Unconditional Farey triangle finite rigidity (automorphisms)**: every `Adj`-preserving map
on `fareyStdTriangle` extends to a unique `f : SimpleGraph.Aut projectiveFareyGraph`. -/
theorem existsUnique_aut_projectiveFareyGraph_of_maps_fareyStdTriangle
    (φ : ProjectiveSlope → ProjectiveSlope)
    (hφ : ∀ x ∈ fareyStdTriangle, ∀ y ∈ fareyStdTriangle,
      projectiveFareyGraph.Adj x y → projectiveFareyGraph.Adj (φ x) (φ y)) :
    ∃! f : SimpleGraph.Aut projectiveFareyGraph, ∀ x ∈ fareyStdTriangle, f x = φ x := by
  have h0m : fareySlopeZero ∈ fareyStdTriangle := by simp [fareyStdTriangle]
  have h1m : fareySlopeInf ∈ fareyStdTriangle := by simp [fareyStdTriangle]
  have h2m : fareySlopeOne ∈ fareyStdTriangle := by simp [fareyStdTriangle]
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl2_smul_eq_of_fareyTriangle
    (hφ _ h0m _ h1m farey_adj_zero_inf) (hφ _ h1m _ h2m farey_adj_inf_one)
    (hφ _ h0m _ h2m farey_adj_zero_one)
  refine ⟨gl2ToProjectiveFareyAut A, fun x hx ↦ ?_, fun f hf ↦ (inv_mul_eq_one.mp
    (eq_one_of_fix_fareyStdTriangle ((gl2ToProjectiveFareyAut A)⁻¹ * f)
      ((gl2ToProjectiveFareyAut A).symm_apply_eq.mpr ((hf _ h0m).trans hA0.symm))
      ((gl2ToProjectiveFareyAut A).symm_apply_eq.mpr ((hf _ h1m).trans hA1.symm))
      ((gl2ToProjectiveFareyAut A).symm_apply_eq.mpr ((hf _ h2m).trans hA2.symm)))).symm⟩
  simp only [fareyStdTriangle, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- **Unconditional Farey triangle finite rigidity (`GL₂(ℤ)` lifts)**: every `Adj`-preserving map
on `fareyStdTriangle` extends to `A : GL (Fin 2) ℤ`, unique up to `{1, -1}`. -/
theorem exists_gl2_smul_eq_of_maps_fareyStdTriangle
    (φ : ProjectiveSlope → ProjectiveSlope)
    (hφ : ∀ x ∈ fareyStdTriangle, ∀ y ∈ fareyStdTriangle,
      projectiveFareyGraph.Adj x y → projectiveFareyGraph.Adj (φ x) (φ y)) :
    ∃ A : GL (Fin 2) ℤ,
      (∀ x ∈ fareyStdTriangle, A • x = φ x) ∧
      ∀ B : GL (Fin 2) ℤ, (∀ x ∈ fareyStdTriangle, B • x = φ x) ↔ B = A ∨ B = -A := by
  obtain ⟨f, hf, huniq⟩ := existsUnique_aut_projectiveFareyGraph_of_maps_fareyStdTriangle φ hφ
  obtain ⟨A, rfl⟩ := gl2ToProjectiveFareyAut_surjective f
  refine ⟨A, hf, fun B ↦ ⟨fun hB ↦ ?_, ?_⟩⟩
  · have hker : A⁻¹ * B ∈ gl2ToProjectiveFareyAut.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, huniq (gl2ToProjectiveFareyAut B) hB, inv_mul_cancel]
    rcases (mem_ker_gl2ToProjectiveFareyAut_iff (A⁻¹ * B)).mp hker with h | h
    · exact Or.inl (inv_mul_eq_one.mp h).symm
    · exact Or.inr ((inv_mul_eq_iff_eq_mul.mp h).trans (by simp))
  · rintro (rfl | rfl) x hx
    · exact hf x hx
    · rw [show (-A : GL (Fin 2) ℤ) = A * (-1) by simp, mul_smul, neg_one_gl2_smul]; exact hf x hx

end FareyRigidity

/-! ### 3. Unconditional standard Lean axioms Torus Curve Classification and Rigidity -/

section TorusCurveRigidity

private lemma torusLinearCurve_eq_of_sign {u w : PrimitiveSlope} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (h1 : u.1.1 = s * w.1.1) (h2 : u.1.2 = s * w.1.2) :
    torusLinearCurve u = torusLinearCurve w := by
  ext p; simp only [mem_torusLinearCurve_iff]
  rcases hs with rfl | rfl
  · simp [h1, h2]
  · exact ⟨fun ⟨a, ha⟩ ↦ ⟨a⁻¹, by simpa [h1, h2, zpow_neg] using ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a⁻¹, by simpa [h1, h2, zpow_neg] using ha⟩⟩

/-- Negating a primitive slope yields the same linear torus curve subset. -/
theorem torusLinearCurve_neg (v : PrimitiveSlope) :
    torusLinearCurve ⟨(-v.1.1, -v.1.2), by simpa using v.2⟩ = torusLinearCurve v :=
  torusLinearCurve_eq_of_sign (s := -1) (Or.inr rfl) (by simp) (by simp)

/-- Negating a primitive slope yields the same ambient-isotopy class on `Circle × Circle`. -/
theorem torusLinearCurveClass_neg (v : PrimitiveSlope) :
    torusLinearCurveClass ⟨(-v.1.1, -v.1.2), by simpa using v.2⟩ = torusLinearCurveClass v := by
  rw [torusLinearCurveClass_def, torusLinearCurveClass_def, EssentialCurveClass.mk_eq_mk_iff,
    torusLinearCurve_neg]; exact .refl _

/-- Essential simple closed curve class on `Circle × Circle` associated to `v : ProjectiveSlope`. -/
noncomputable def torusSlopeCurveClass (v : ProjectiveSlope) :
    EssentialCurveClass (Circle × Circle) := torusLinearCurveClass ⟨v.1, v.2.1⟩

/-- Definitional unfolding of `torusSlopeCurveClass`. -/
theorem torusSlopeCurveClass_def (v : ProjectiveSlope) :
    torusSlopeCurveClass v = torusLinearCurveClass ⟨v.1, v.2.1⟩ := by rfl

/-- `torusSlopeCurveClass` descends from `torusLinearCurveClass` via `ofPrimitive`. -/
@[simp, grind =] theorem torusSlopeCurveClass_ofPrimitive (v : PrimitiveSlope) :
    torusSlopeCurveClass (ProjectiveSlope.ofPrimitive v) = torusLinearCurveClass v := by
  obtain ⟨s, hs, hsp, hsq⟩ := ProjectiveSlope.exists_sign_ofPrimitive v
  rw [torusSlopeCurveClass_def, torusLinearCurveClass_def, torusLinearCurveClass_def,
    EssentialCurveClass.mk_eq_mk_iff, torusLinearCurve_eq_of_sign hs hsp hsq]; exact .refl _

/-- `torusSlopeCurveClass fareySlopeZero` is `torusMeridianClass`. -/
@[simp, grind =] theorem torusSlopeCurveClass_fareySlopeZero :
    torusSlopeCurveClass fareySlopeZero = torusMeridianClass := by
  rw [fareySlopeZero, torusSlopeCurveClass_ofPrimitive, torusLinearCurveClass_def,
    torusMeridianClass_def, EssentialCurveClass.mk_eq_mk_iff,
    show torusLinearCurve ⟨(1, 0), by decide⟩ = torusMeridianCurve by
      ext ⟨a, b⟩; simp [mem_torusLinearCurve_iff, mem_torusMeridianCurve_iff, eq_comm]]
  exact .refl _

/-- `torusSlopeCurveClass fareySlopeInf` is `torusLongitudeClass`. -/
@[simp, grind =] theorem torusSlopeCurveClass_fareySlopeInf :
    torusSlopeCurveClass fareySlopeInf = torusLongitudeClass := by
  rw [fareySlopeInf, torusSlopeCurveClass_ofPrimitive, torusLinearCurveClass_def,
    torusLongitudeClass_def, EssentialCurveClass.mk_eq_mk_iff,
    show torusLinearCurve ⟨(0, 1), by decide⟩ = torusLongitudeCurve by
      ext ⟨a, b⟩; simp [mem_torusLinearCurve_iff, mem_torusLongitudeCurve_iff, eq_comm]]
  exact .refl _

/-- Equivariance of `torusSlopeCurveClass` under `GL (Fin 2) ℤ` monomial torus homeomorphisms. -/
@[simp, grind =]
theorem congr_torusHomeomorph_torusSlopeCurveClass (A : GL (Fin 2) ℤ) (v : ProjectiveSlope) :
    EssentialCurveClass.congr A.torusHomeomorph (torusSlopeCurveClass v) =
      torusSlopeCurveClass (A • v) := by
  rw [gl2_smul_def, gl2ActProjectiveSlope, torusSlopeCurveClass_ofPrimitive,
    torusSlopeCurveClass_def, torusLinearCurveClass_def, torusLinearCurveClass_def,
    EssentialCurveClass.congr_mk, EssentialCurveClass.mk_eq_mk_iff]
  have himg : A.torusHomeomorph '' torusLinearCurve ⟨v.1, v.2.1⟩ =
      torusLinearCurve ⟨(A.1 0 0 * v.p + A.1 0 1 * v.q, A.1 1 0 * v.p + A.1 1 1 * v.q),
        gl2_mul_gcd_eq_one A v.p v.q v.gcd_eq_one⟩ := by
    have hpt : ∀ a : Circle,
        A.torusHomeomorph (a ^ v.1.1, a ^ v.1.2) =
          (a ^ (A.1 0 0 * v.p + A.1 0 1 * v.q), a ^ (A.1 1 0 * v.p + A.1 1 1 * v.q)) := fun a ↦ by
      rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply]
      refine Prod.ext ?_ ?_
      · change (a ^ v.p) ^ A.1 0 0 * (a ^ v.q) ^ A.1 0 1 = a ^ (A.1 0 0 * v.p + A.1 0 1 * v.q)
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm v.p, mul_comm v.q]
      · change (a ^ v.p) ^ A.1 1 0 * (a ^ v.q) ^ A.1 1 1 = a ^ (A.1 1 0 * v.p + A.1 1 1 * v.q)
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm v.p, mul_comm v.q]
    ext z; simp only [mem_image, mem_torusLinearCurve_iff]
    exact ⟨fun ⟨_, ⟨a, rfl⟩, hza⟩ ↦ ⟨a, (hpt a).symm.trans hza⟩,
      fun ⟨a, hza⟩ ↦ ⟨(a ^ v.1.1, a ^ v.1.2), ⟨a, rfl⟩, (hpt a).trans hza⟩⟩
  rw [himg]; exact .refl _

private lemma injective_torusLinearParam (v : PrimitiveSlope) :
    Function.Injective (fun a : Circle ↦ (a ^ v.1.1, a ^ v.1.2)) := fun a b hab ↦ by
  have h1 : a ^ v.1.1 = b ^ v.1.1 := congrArg Prod.fst hab
  have h2 : a ^ v.1.2 = b ^ v.1.2 := congrArg Prod.snd hab
  have hbez : v.1.1 * Int.gcdA v.1.1 v.1.2 + v.1.2 * Int.gcdB v.1.1 v.1.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab v.1.1 v.1.2; rw [v.2, Nat.cast_one] at h; linarith
  calc a = (a ^ v.1.1) ^ Int.gcdA v.1.1 v.1.2 * (a ^ v.1.2) ^ Int.gcdB v.1.1 v.1.2 := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, hbez, zpow_one]
    _ = b := by rw [h1, h2, ← zpow_mul, ← zpow_mul, ← zpow_add, hbez, zpow_one]

private lemma geomIntersectionNum_meridian_torusSlopeCurveClass (y : ProjectiveSlope) :
    geomIntersectionNum torusMeridianClass (torusSlopeCurveClass y) = (y.q.natAbs : ℕ∞) := by
  have hyq_nn : 0 ≤ y.q := y.q_nonneg
  by_cases hy0 : y.q = 0
  · have hy_eq : y = fareySlopeZero := ProjectiveSlope.ext
      (by rw [fareySlopeZero_p]; exact y.p_eq_one_of_q_eq_zero hy0)
      (by rw [fareySlopeZero_q]; exact hy0)
    rw [hy_eq, torusSlopeCurveClass_fareySlopeZero, geomIntersectionNum_torusMeridian_self]; simp
  · let q : ℕ := y.q.natAbs
    have hq_cast : (q : ℤ) = y.q := Int.natAbs_of_nonneg hyq_nn
    have hq_real_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    refine le_antisymm ?_ ?_
    · let f : Fin q → Circle × Circle :=
        fun k ↦ ((Circle.exp (2 * π * (k.1 : ℝ) / (q : ℝ))) ^ y.p, (1 : Circle))
      have hsub : torusMeridianCurve ∩ torusLinearCurve ⟨y.1, y.2.1⟩ ⊆ Set.range f := by
        rintro ⟨z₁, z₂⟩ ⟨hzM, a, ha_eq⟩; rw [mem_torusMeridianCurve_iff] at hzM
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
        have hexp1 : Circle.exp ((y.q : ℝ) * θ) = 1 := by
          rw [← Circle.zpowContinuousMap_exp, Circle.zpowContinuousMap_apply]
          exact (congrArg Prod.snd ha_eq).trans hzM
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp1
        let r : ℤ := m % (q : ℤ)
        have hr_nn : 0 ≤ r := Int.emod_nonneg m (by omega)
        have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos m (by omega)
        let k : Fin q := ⟨r.toNat, by omega⟩
        have hθ_eq : Circle.exp θ = Circle.exp (2 * π * (k.1 : ℝ) / (q : ℝ)) := by
          rw [Circle.exp_eq_exp]; refine ⟨m / (q : ℤ), ?_⟩
          have hdiv : m = (k.1 : ℤ) + (q : ℤ) * (m / (q : ℤ)) := by
            have := Int.emod_add_mul_ediv m (q : ℤ); have := Int.toNat_of_nonneg hr_nn; linarith
          have hθ_val : θ = (m : ℝ) * (2 * π) / (q : ℝ) := by
            rw [show (y.q : ℝ) = (q : ℝ) by exact_mod_cast hq_cast.symm] at hm
            exact (eq_div_iff hq_real_pos.ne').mpr (by linarith)
          rw [hθ_val, show (m : ℝ) = (k.1 : ℝ) + (q : ℝ) * ((m / (q : ℤ) : ℤ) : ℝ) by
            exact_mod_cast hdiv]
          field_simp [hq_real_pos.ne']
        exact ⟨k, Prod.ext (by dsimp [f]; rw [← hθ_eq]; exact congrArg Prod.fst ha_eq) hzM.symm⟩
      calc geomIntersectionNum torusMeridianClass (torusSlopeCurveClass y)
          ≤ (torusMeridianCurve ∩ torusLinearCurve ⟨y.1, y.2.1⟩).encard :=
            geomIntersectionNum_le_encard rfl rfl
        _ ≤ (Set.range f).encard := Set.encard_le_encard hsub
        _ ≤ (q : ℕ∞) := by
            rw [← Set.image_univ]; exact (Set.encard_image_le f Set.univ).trans (by simp)
    · refine le_iInf fun C₁ ↦ le_iInf fun ⟨h₁, hα⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨h₂, hβ⟩ ↦ ?_
      rw [torusMeridianClass_def, EssentialCurveClass.mk_eq_mk_iff] at hα
      rw [torusSlopeCurveClass_def, torusLinearCurveClass_def,
        EssentialCurveClass.mk_eq_mk_iff] at hβ
      obtain ⟨Φ₁, hΦ₁⟩ := hα.symm; obtain ⟨Φ₂, hΦ₂⟩ := hβ.symm
      let Ψ : TauCeti.AmbientIsotopy (Circle × Circle) := Φ₂.trans Φ₁.symm
      let g : C(Circle, Circle) :=
        ⟨fun a ↦ (Ψ.finalHomeomorph (a ^ y.p, a ^ y.q)).2, by fun_prop⟩
      have hg_hom : g.Homotopic (Circle.zpowContinuousMap y.q) :=
        ContinuousMap.Homotopic.symm ⟨⟨⟨fun p ↦
          (Ψ.toContinuousMap (p.1, (p.2 ^ y.p, p.2 ^ y.q))).2, by fun_prop⟩, fun a ↦ by
            rw [Circle.zpowContinuousMap_apply]
            change (Ψ.toContinuousMap (0, (a ^ y.p, a ^ y.q))).2 = a ^ y.q; rw [Ψ.map_zero_left],
          fun a ↦ by
            change (Ψ.toContinuousMap (1, (a ^ y.p, a ^ y.q))).2 = g a
            rw [← TauCeti.AmbientIsotopy.final_apply,
              ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
            rfl⟩⟩
      obtain ⟨F, hF⟩ := g.exists_isCircleLift
      let m : ℤ := ⌈F 0 / (2 * π)⌉
      have hm_le : F 0 ≤ (m : ℝ) * (2 * π) := (div_le_iff₀ h2pi_pos).mp (Int.le_ceil _)
      have hm_lt : (m : ℝ) * (2 * π) < F 0 + 2 * π := by
        have hlt : (m : ℝ) - 1 < F 0 / (2 * π) := by linarith [Int.ceil_lt_add_one (F 0 / (2 * π))]
        linarith [(lt_div_iff₀ h2pi_pos).mp hlt]
      have hF_2pi : F (2 * π) = F 0 + (q : ℝ) * (2 * π) := by
        have h := hF.add_two_pi 0
        rw [zero_add, ContinuousMap.circleDegree_eq_of_homotopic hg_hom,
          ContinuousMap.circleDegree_zpowContinuousMap] at h
        rwa [show (y.q : ℝ) = (q : ℝ) by exact_mod_cast hq_cast.symm] at h
      have hex_t : ∀ j : Fin q,
          ∃ t ∈ Set.Ico (0 : ℝ) (2 * π), F t = ((m + j.1 : ℤ) : ℝ) * (2 * π) := fun j ↦ by
        have hj_ge : F 0 ≤ ((m + j.1 : ℤ) : ℝ) * (2 * π) := by
          have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; push_cast; nlinarith
        have hj_lt : ((m + j.1 : ℤ) : ℝ) * (2 * π) < F (2 * π) := by
          have : ((j.1 : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast j.2
          rw [hF_2pi]; push_cast; nlinarith
        obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc h2pi_pos.le
          hF.continuous.continuousOn ⟨hj_ge, hj_lt.le⟩
        exact ⟨t, ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 fun hEq ↦ hj_lt.ne (hEq ▸ ht_eq).symm⟩, ht_eq⟩
      choose τ hτ_mem hτ_eq using hex_t
      let ι : Fin q → Circle × Circle := fun j ↦
        Φ₁.finalHomeomorph (Ψ.finalHomeomorph ((Circle.exp (τ j)) ^ y.p, (Circle.exp (τ j)) ^ y.q))
      have hι_inj : Function.Injective ι := fun j₁ j₂ hEq ↦ by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (injective_torusLinearParam ⟨y.1, y.2.1⟩
          (Ψ.finalHomeomorph.injective (Φ₁.finalHomeomorph.injective hEq)))
        have hk0 : k = 0 := by
          have h1 := (hτ_mem j₁).1; have h2 := (hτ_mem j₁).2
          have h3 := (hτ_mem j₂).1; have h4 := (hτ_mem j₂).2
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith
        have hF_eq : ((m + j₁.1 : ℤ) : ℝ) * (2 * π) = ((m + j₂.1 : ℤ) : ℝ) * (2 * π) := by
          rw [← hτ_eq j₁, ← hτ_eq j₂, hk, hk0]; simp
        have hj_int : (m + j₁.1 : ℤ) = (m + j₂.1 : ℤ) := by
          exact_mod_cast mul_right_cancel₀ h2pi_pos.ne' hF_eq
        exact Fin.ext (by omega)
      have hι_sub : Set.range ι ⊆ C₁ ∩ C₂ := by
        rintro _ ⟨j, rfl⟩; refine ⟨?_, ?_⟩
        · rw [← hΦ₁]
          refine ⟨Ψ.finalHomeomorph ((Circle.exp (τ j)) ^ y.p, (Circle.exp (τ j)) ^ y.q), ?_, rfl⟩
          rw [mem_torusMeridianCurve_iff]; change g (Circle.exp (τ j)) = 1
          rw [← hF.exp_eq (τ j), hτ_eq j, Circle.exp_int_mul_two_pi]
        · rw [← hΦ₂]
          exact ⟨((Circle.exp (τ j)) ^ y.p, (Circle.exp (τ j)) ^ y.q), ⟨Circle.exp (τ j), rfl⟩,
            by simp [ι, Ψ, TauCeti.AmbientIsotopy.finalHomeomorph_trans,
              TauCeti.AmbientIsotopy.finalHomeomorph_symm]⟩
      calc (q : ℕ∞) = (Set.range ι).encard := by rw [hι_inj.encard_range]; simp
        _ ≤ (C₁ ∩ C₂).encard := Set.encard_le_encard hι_sub

/-- **Exact geometric intersection formula on `Circle × Circle`**:
`geomIntersectionNum (torusSlopeCurveClass x) (torusSlopeCurveClass y) =
(projectiveSlopeIntersection x y : ℕ∞)`. -/
theorem geomIntersectionNum_torusSlopeCurveClass (x y : ProjectiveSlope) :
    geomIntersectionNum (torusSlopeCurveClass x) (torusSlopeCurveClass y) =
      (projectiveSlopeIntersection x y : ℕ∞) := by
  let A : GL (Fin 2) ℤ :=
    Matrix.GeneralLinearGroup.mk''
      (Matrix.of ![![x.p, -Int.gcdB x.p x.q], ![x.q, Int.gcdA x.p x.q]]) <| by
      have h := Int.gcd_eq_gcd_ab x.p x.q; rw [x.gcd_eq_one, Nat.cast_one] at h
      rw [Matrix.det_fin_two_of,
        show x.p * Int.gcdA x.p x.q - (-Int.gcdB x.p x.q) * x.q = 1 by linarith]
      exact isUnit_one
  have hA0 : A • fareySlopeZero = x := by
    rw [gl2_smul_def, gl2ActProjectiveSlope]
    conv_rhs => rw [← ProjectiveSlope.ofPrimitive_self x]
    refine ProjectiveSlope.ofPrimitive_eq_of_sign (s := 1) (Or.inl rfl) ?_ ?_ <;> (simp [A]; rfl)
  have h1 : geomIntersectionNum (torusSlopeCurveClass x) (torusSlopeCurveClass y) =
      geomIntersectionNum torusMeridianClass (torusSlopeCurveClass (A⁻¹ • y)) := by
    conv_lhs => rw [← hA0, ← smul_inv_smul A y]
    rw [← congr_torusHomeomorph_torusSlopeCurveClass, ← congr_torusHomeomorph_torusSlopeCurveClass,
      geomIntersectionNum_congr, torusSlopeCurveClass_fareySlopeZero]
  have h2 : projectiveSlopeIntersection x y = (A⁻¹ • y).q.natAbs := by
    rw [← hA0, ← projectiveSlopeIntersection_gl2_smul A⁻¹ (A • fareySlopeZero) y, inv_smul_smul,
      projectiveSlopeIntersection_def]
    change (fareySlopeZero.p * (A⁻¹ • y).q - fareySlopeZero.q * (A⁻¹ • y).p).natAbs = _; simp
  rw [h1, h2, geomIntersectionNum_meridian_torusSlopeCurveClass]

/-- Injectivity of `torusSlopeCurveClass`. -/
theorem torusSlopeCurveClass_injective : Function.Injective torusSlopeCurveClass := fun x y hxy ↦
  (projectiveSlopeIntersection_eq_zero_iff x y).mp <| by
    have h0 : (projectiveSlopeIntersection x y : ℕ∞) = 0 := by
      rw [← geomIntersectionNum_torusSlopeCurveClass, hxy,
        geomIntersectionNum_torusSlopeCurveClass, projectiveSlopeIntersection_self]; rfl
    exact_mod_cast h0

/-- Surjectivity of `torusSlopeCurveClass`. -/
theorem torusSlopeCurveClass_surjective : Function.Surjective torusSlopeCurveClass := fun α ↦ by
  obtain ⟨v, rfl⟩ := surjective_torusLinearCurveClass α
  exact ⟨ProjectiveSlope.ofPrimitive v, torusSlopeCurveClass_ofPrimitive v⟩

/-- Bijectivity of `torusSlopeCurveClass`. -/
theorem torusSlopeCurveClass_bijective : Function.Bijective torusSlopeCurveClass :=
  ⟨torusSlopeCurveClass_injective, torusSlopeCurveClass_surjective⟩

/-- Canonical (under standard Lean axioms) classification `EssentialCurveClass (Circle × Circle) ≃
ProjectiveSlope`. -/
noncomputable def torusCurveEquivProjectiveSlope :
    EssentialCurveClass (Circle × Circle) ≃ ProjectiveSlope :=
  (Equiv.ofBijective torusSlopeCurveClass torusSlopeCurveClass_bijective).symm

/-- Inverse evaluation of `torusCurveEquivProjectiveSlope` is `torusSlopeCurveClass`. -/
@[simp, grind =] theorem torusCurveEquivProjectiveSlope_symm_apply (v : ProjectiveSlope) :
    torusCurveEquivProjectiveSlope.symm v = torusSlopeCurveClass v := by rfl

/-- Applying `torusCurveEquivProjectiveSlope` to `torusSlopeCurveClass v` recovers `v`. -/
@[simp, grind =] theorem torusCurveEquivProjectiveSlope_torusSlopeCurveClass (v : ProjectiveSlope) :
    torusCurveEquivProjectiveSlope (torusSlopeCurveClass v) = v :=
  torusCurveEquivProjectiveSlope.apply_symm_apply v

/-- `MappingClassGroup (Circle × Circle)`-equivariance of `torusCurveEquivProjectiveSlope` with
respect to the unconditional Dehn–Nielsen–Baer isomorphism. -/
theorem torusCurveEquivProjectiveSlope_smul
    (g : Homeomorph.MappingClassGroup (Circle × Circle))
    (α : EssentialCurveClass (Circle × Circle)) :
    torusCurveEquivProjectiveSlope (g • α) =
      (Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv
        Homeomorph.torusDehnNielsenBaerProperty_zfc g) • torusCurveEquivProjectiveSlope α := by
  obtain ⟨v, rfl⟩ := torusSlopeCurveClass_surjective α
  let e := Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv
    Homeomorph.torusDehnNielsenBaerProperty_zfc
  have hg : g = Matrix.GeneralLinearGroup.torusMappingClassHom (e g) := by
    rw [← Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv_symm_apply
      Homeomorph.torusDehnNielsenBaerProperty_zfc]; exact (e.symm_apply_apply g).symm
  rw [torusCurveEquivProjectiveSlope_torusSlopeCurveClass]; conv_lhs => rw [hg]
  rw [Matrix.GeneralLinearGroup.torusMappingClassHom_apply, EssentialCurveClass.smul_eq_congr,
    congr_torusHomeomorph_torusSlopeCurveClass, torusCurveEquivProjectiveSlope_torusSlopeCurveClass]

/-- The **torus Farey graph** on `EssentialCurveClass (Circle × Circle)`: adjacency is
`geomIntersectionNum α β = 1`. -/
noncomputable def torusFareyGraph : SimpleGraph (EssentialCurveClass (Circle × Circle)) where
  Adj α β := geomIntersectionNum α β = 1
  symm := ⟨fun _ _ h ↦ (geomIntersectionNum_symm _ _).symm.trans h⟩
  loopless := ⟨fun α h ↦ by
    obtain ⟨v, rfl⟩ := torusSlopeCurveClass_surjective α
    rw [geomIntersectionNum_torusSlopeCurveClass, projectiveSlopeIntersection_self] at h
    exact zero_ne_one h⟩

/-- Adjacency characterization for `torusFareyGraph`. -/
@[simp, grind =] theorem torusFareyGraph_adj {α β : EssentialCurveClass (Circle × Circle)} :
    torusFareyGraph.Adj α β ↔ geomIntersectionNum α β = 1 := Iff.rfl

/-- Canonical (under standard Lean axioms) graph isomorphism `torusFareyGraph ≃g
projectiveFareyGraph`. -/
noncomputable def torusFareyGraphIsoProjectiveFareyGraph :
    torusFareyGraph ≃g projectiveFareyGraph where
  toEquiv := torusCurveEquivProjectiveSlope
  map_rel_iff' := fun {α β} ↦ by
    obtain ⟨u, rfl⟩ := torusSlopeCurveClass_surjective α
    obtain ⟨v, rfl⟩ := torusSlopeCurveClass_surjective β
    simp only [torusCurveEquivProjectiveSlope_torusSlopeCurveClass,
      projectiveFareyGraph_adj, torusFareyGraph_adj, geomIntersectionNum_torusSlopeCurveClass]
    rw [← Nat.cast_one (R := ℕ∞), Nat.cast_inj]

/-- Forward evaluation of `torusFareyGraphIsoProjectiveFareyGraph`. -/
@[simp, grind =] theorem torusFareyGraphIsoProjectiveFareyGraph_apply
    (α : EssentialCurveClass (Circle × Circle)) :
    torusFareyGraphIsoProjectiveFareyGraph α = torusCurveEquivProjectiveSlope α := by rfl

/-- Inverse evaluation of `torusFareyGraphIsoProjectiveFareyGraph`. -/
@[simp, grind =] theorem torusFareyGraphIsoProjectiveFareyGraph_symm_apply (v : ProjectiveSlope) :
    torusFareyGraphIsoProjectiveFareyGraph.symm v = torusSlopeCurveClass v := by rfl

/-- Action homomorphism `MappingClassGroup (Circle × Circle) →* SimpleGraph.Aut torusFareyGraph`. -/
noncomputable def torusMCGToFareyAut :
    Homeomorph.MappingClassGroup (Circle × Circle) →* SimpleGraph.Aut torusFareyGraph where
  toFun g :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := by intro α β; simp [torusFareyGraph_adj] }
  map_one' := RelIso.ext fun α ↦ one_smul (Homeomorph.MappingClassGroup (Circle × Circle)) α
  map_mul' g₁ g₂ := RelIso.ext fun α ↦ mul_smul g₁ g₂ α

/-- Evaluation of `torusMCGToFareyAut g` on a curve class `α`. -/
@[simp, grind =] theorem torusMCGToFareyAut_apply
    (g : Homeomorph.MappingClassGroup (Circle × Circle))
    (α : EssentialCurveClass (Circle × Circle)) : torusMCGToFareyAut g α = g • α := by rfl

/-- The hyperelliptic involution `[-I]` in `Homeomorph.MappingClassGroup (Circle × Circle)`. -/
noncomputable def torusHyperellipticInvolution :
    Homeomorph.MappingClassGroup (Circle × Circle) :=
  Matrix.GeneralLinearGroup.torusMappingClassHom (-1)

/-- Definitional unfolding of `torusHyperellipticInvolution`. -/
theorem torusHyperellipticInvolution_def :
    torusHyperellipticInvolution = Matrix.GeneralLinearGroup.torusMappingClassHom (-1) := by rfl

/-- The hyperelliptic involution is nontrivial. -/
theorem torusHyperellipticInvolution_ne_one : torusHyperellipticInvolution ≠ 1 := fun h ↦ by
  have h1 := congrArg Homeomorph.MappingClassGroup.torusGLHom h
  rw [torusHyperellipticInvolution_def,
    Homeomorph.MappingClassGroup.leftInverse_torusGLHom_torusMappingClassHom, map_one] at h1
  have h0 := congrArg (fun M : GL (Fin 2) ℤ ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
  norm_num at h0

/-- The hyperelliptic involution has order `2`. -/
@[simp] theorem torusHyperellipticInvolution_sq : torusHyperellipticInvolution ^ 2 = 1 := by
  rw [torusHyperellipticInvolution_def, ← map_pow]
  simp only [even_two, Even.neg_pow, one_pow, map_one]

private noncomputable def torusFareyAutConjEquiv :
    SimpleGraph.Aut torusFareyGraph ≃* SimpleGraph.Aut projectiveFareyGraph where
  toFun f := (torusFareyGraphIsoProjectiveFareyGraph.symm.trans f).trans
    torusFareyGraphIsoProjectiveFareyGraph
  invFun f := (torusFareyGraphIsoProjectiveFareyGraph.trans f).trans
    torusFareyGraphIsoProjectiveFareyGraph.symm
  left_inv f := RelIso.ext fun α ↦ by
    change torusSlopeCurveClass (torusCurveEquivProjectiveSlope
      (f (torusSlopeCurveClass (torusCurveEquivProjectiveSlope α)))) = f α
    simp [← torusCurveEquivProjectiveSlope_symm_apply]
  right_inv f := RelIso.ext fun v ↦ by
    change torusCurveEquivProjectiveSlope (torusSlopeCurveClass
      (f (torusCurveEquivProjectiveSlope (torusSlopeCurveClass v)))) = f v; simp
  map_mul' f g := RelIso.ext fun v ↦ by
    change torusCurveEquivProjectiveSlope (f (g (torusSlopeCurveClass v))) =
      torusCurveEquivProjectiveSlope
        (f (torusSlopeCurveClass (torusCurveEquivProjectiveSlope (g (torusSlopeCurveClass v)))))
    simp [← torusCurveEquivProjectiveSlope_symm_apply]

private lemma torusFareyAutConjEquiv_torusMCGToFareyAut
    (g : Homeomorph.MappingClassGroup (Circle × Circle)) :
    torusFareyAutConjEquiv (torusMCGToFareyAut g) =
      gl2ToProjectiveFareyAut (Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv
        Homeomorph.torusDehnNielsenBaerProperty_zfc g) :=
  RelIso.ext fun v ↦ by
    change torusCurveEquivProjectiveSlope (g • torusSlopeCurveClass v) = _
    rw [torusCurveEquivProjectiveSlope_smul, torusCurveEquivProjectiveSlope_torusSlopeCurveClass,
      gl2ToProjectiveFareyAut_apply]

/-- Surjectivity of `torusMCGToFareyAut`. -/
theorem torusMCGToFareyAut_surjective : Function.Surjective torusMCGToFareyAut := fun f ↦ by
  obtain ⟨A, hA⟩ := gl2ToProjectiveFareyAut_surjective (torusFareyAutConjEquiv f)
  let e := Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv
    Homeomorph.torusDehnNielsenBaerProperty_zfc
  exact ⟨e.symm A, torusFareyAutConjEquiv.injective
    (by rw [torusFareyAutConjEquiv_torusMCGToFareyAut, e.apply_symm_apply, hA])⟩

/-- Exact kernel characterization: `g ∈ torusMCGToFareyAut.ker ↔ g = 1 ∨ g = [-I]`. -/
theorem mem_ker_torusMCGToFareyAut_iff (g : Homeomorph.MappingClassGroup (Circle × Circle)) :
    g ∈ torusMCGToFareyAut.ker ↔ g = 1 ∨ g = torusHyperellipticInvolution := by
  let e := Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv
    Homeomorph.torusDehnNielsenBaerProperty_zfc
  have hiff : g ∈ torusMCGToFareyAut.ker ↔ e g ∈ gl2ToProjectiveFareyAut.ker := by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← torusFareyAutConjEquiv_torusMCGToFareyAut]
    exact ⟨fun h ↦ by rw [h, map_one],
      fun h ↦ torusFareyAutConjEquiv.injective (h.trans (map_one _).symm)⟩
  rw [hiff, mem_ker_gl2ToProjectiveFareyAut_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inl (e.injective (h.trans (map_one e).symm))
    · rw [torusHyperellipticInvolution_def,
        ← Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv_symm_apply
          Homeomorph.torusDehnNielsenBaerProperty_zfc]
      exact Or.inr (e.symm_apply_eq.mpr h.symm).symm
  · rintro (rfl | rfl)
    · exact Or.inl (map_one e)
    · rw [torusHyperellipticInvolution_def,
        ← Homeomorph.TorusDehnNielsenBaerProperty.torusMappingClassMulEquiv_symm_apply
          Homeomorph.torusDehnNielsenBaerProperty_zfc]
      exact Or.inr (e.apply_symm_apply (-1))

/-- The kernel of `torusMCGToFareyAut` is generated by `torusHyperellipticInvolution`. -/
theorem ker_torusMCGToFareyAut_eq_closure :
    torusMCGToFareyAut.ker = Subgroup.closure {torusHyperellipticInvolution} := by
  refine le_antisymm (fun g hg ↦ ?_) ((Subgroup.closure_le _).mpr
    (Set.singleton_subset_iff.mpr ((mem_ker_torusMCGToFareyAut_iff _).mpr (Or.inr rfl))))
  rcases (mem_ker_torusMCGToFareyAut_iff g).mp hg with rfl | rfl
  · exact one_mem _
  · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- The kernel of `torusMCGToFareyAut` has exact order `2`. -/
theorem natCard_ker_torusMCGToFareyAut : Nat.card torusMCGToFareyAut.ker = 2 :=
  natCard_subgroup_of_mem_iff_pair torusHyperellipticInvolution_ne_one
    mem_ker_torusMCGToFareyAut_iff

/-- The diagonal `(1, 1)` essential simple closed curve class on `Circle × Circle`. -/
noncomputable def torusDiagonalClass : EssentialCurveClass (Circle × Circle) :=
  torusSlopeCurveClass fareySlopeOne

/-- The standard 3-element finite rigid curve set `{meridian, longitude, (1, 1)}` on `T²`. -/
noncomputable def torusStdRigidSet : Finset (EssentialCurveClass (Circle × Circle)) :=
  fareyStdTriangle.map torusCurveEquivProjectiveSlope.symm.toEmbedding

private lemma mem_torusStdRigidSet_of_mem_fareyStdTriangle {v : ProjectiveSlope}
    (hv : v ∈ fareyStdTriangle) : torusSlopeCurveClass v ∈ torusStdRigidSet :=
  Finset.mem_map.mpr ⟨v, hv, rfl⟩

/-- Membership characterization for `torusStdRigidSet`. -/
@[simp, grind =] theorem mem_torusStdRigidSet_iff {α : EssentialCurveClass (Circle × Circle)} :
    α ∈ torusStdRigidSet ↔
      α = torusMeridianClass ∨ α = torusLongitudeClass ∨ α = torusDiagonalClass := by
  simp only [torusStdRigidSet, Finset.mem_map, fareyStdTriangle, Finset.mem_insert,
    Finset.mem_singleton, Equiv.coe_toEmbedding, torusCurveEquivProjectiveSlope_symm_apply]
  refine ⟨fun ⟨v, hv, hveq⟩ ↦ ?_, ?_⟩
  · rcases hv with rfl | rfl | rfl
    · exact Or.inl (hveq.symm.trans torusSlopeCurveClass_fareySlopeZero)
    · exact Or.inr (Or.inl (hveq.symm.trans torusSlopeCurveClass_fareySlopeInf))
    · exact Or.inr (Or.inr hveq.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨fareySlopeZero, Or.inl rfl, torusSlopeCurveClass_fareySlopeZero⟩
    · exact ⟨fareySlopeInf, Or.inr (Or.inl rfl), torusSlopeCurveClass_fareySlopeInf⟩
    · exact ⟨fareySlopeOne, Or.inr (Or.inr rfl), rfl⟩

/-- `torusStdRigidSet` has cardinality `3`. -/
@[simp] theorem torusStdRigidSet_card : torusStdRigidSet.card = 3 := by
  rw [torusStdRigidSet, Finset.card_map, fareyStdTriangle_card]

/-- `torusStdRigidSet` is a 3-clique in `torusFareyGraph`. -/
theorem isNClique_torusStdRigidSet : torusFareyGraph.IsNClique 3 torusStdRigidSet := by
  refine ⟨fun α hα β hβ hne ↦ ?_, torusStdRigidSet_card⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hα; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hβ
  exact torusFareyGraphIsoProjectiveFareyGraph.map_rel_iff.mp
    (by simpa using isNClique_fareyStdTriangle.1 hu hv fun h ↦ hne (congrArg _ h))

/-- Pointwise stabilizer characterization for `torusStdRigidSet`. -/
theorem pointwise_stabilizer_torusStdRigidSet_iff
    (g : Homeomorph.MappingClassGroup (Circle × Circle)) :
    (∀ α ∈ torusStdRigidSet, g • α = α) ↔ g ∈ torusMCGToFareyAut.ker := by
  refine ⟨fun hg ↦ ?_, fun hg α _ ↦ by
    rw [MonoidHom.mem_ker] at hg
    simpa using congrArg (fun f : SimpleGraph.Aut torusFareyGraph ↦ f α) hg⟩
  rw [MonoidHom.mem_ker]; refine torusFareyAutConjEquiv.injective ?_; rw [map_one]
  refine eq_one_of_fix_fareyStdTriangle _ ?_ ?_ ?_ <;>
  · change torusCurveEquivProjectiveSlope (g • torusSlopeCurveClass _) = _
    rw [hg _ (mem_torusStdRigidSet_of_mem_fareyStdTriangle (by simp [fareyStdTriangle])),
      torusCurveEquivProjectiveSlope_torusSlopeCurveClass]

/-- **Unconditional (under standard Lean axioms) finite rigidity for `torusStdRigidSet` on `Circle ×
Circle`**. -/
theorem torusStdRigidSet_finite_rigidity
    (φ : EssentialCurveClass (Circle × Circle) → EssentialCurveClass (Circle × Circle))
    (hφ : ∀ α ∈ torusStdRigidSet, ∀ β ∈ torusStdRigidSet,
      torusFareyGraph.Adj α β → torusFareyGraph.Adj (φ α) (φ β)) :
    (∃ h : Homeomorph.MappingClassGroup (Circle × Circle),
      (∀ α ∈ torusStdRigidSet, h • α = φ α) ∧
      (∀ h' : Homeomorph.MappingClassGroup (Circle × Circle),
        (∀ α ∈ torusStdRigidSet, h' • α = φ α) ↔
          h⁻¹ * h' ∈ Subgroup.closure {torusHyperellipticInvolution})) ∧
    (∃! f : SimpleGraph.Aut torusFareyGraph, ∀ α ∈ torusStdRigidSet, f α = φ α) := by
  let ψ : ProjectiveSlope → ProjectiveSlope :=
    fun v ↦ torusCurveEquivProjectiveSlope (φ (torusSlopeCurveClass v))
  have hψ : ∀ x ∈ fareyStdTriangle, ∀ y ∈ fareyStdTriangle,
      projectiveFareyGraph.Adj x y → projectiveFareyGraph.Adj (ψ x) (ψ y) := fun x hx y hy hxy ↦
    torusFareyGraphIsoProjectiveFareyGraph.map_rel_iff.mpr
      (hφ _ (mem_torusStdRigidSet_of_mem_fareyStdTriangle hx) _
        (mem_torusStdRigidSet_of_mem_fareyStdTriangle hy)
        (torusFareyGraphIsoProjectiveFareyGraph.map_rel_iff.mp (by simpa using hxy)))
  obtain ⟨f₀, hf₀, hf₀_uniq⟩ :=
    existsUnique_aut_projectiveFareyGraph_of_maps_fareyStdTriangle ψ hψ
  let f : SimpleGraph.Aut torusFareyGraph := torusFareyAutConjEquiv.symm f₀
  have hf : ∀ α ∈ torusStdRigidSet, f α = φ α := fun α hα ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hα
    change torusSlopeCurveClass (f₀ (torusCurveEquivProjectiveSlope (torusSlopeCurveClass v))) = _
    rw [torusCurveEquivProjectiveSlope_torusSlopeCurveClass, hf₀ v hv]
    exact torusCurveEquivProjectiveSlope.symm_apply_apply _
  have hf_uniq : ∀ f' : SimpleGraph.Aut torusFareyGraph,
      (∀ α ∈ torusStdRigidSet, f' α = φ α) → f' = f := fun f' hf' ↦
    torusFareyAutConjEquiv.injective <| by
      rw [torusFareyAutConjEquiv.apply_symm_apply]
      exact hf₀_uniq _ fun v hv ↦ by
        change torusCurveEquivProjectiveSlope (f' (torusSlopeCurveClass v)) = ψ v
        rw [hf' _ (mem_torusStdRigidSet_of_mem_fareyStdTriangle hv)]
  obtain ⟨h, hh⟩ := torusMCGToFareyAut_surjective f
  refine ⟨⟨h, fun α hα ↦ by rw [← torusMCGToFareyAut_apply, hh]; exact hf α hα, fun h' ↦ ?_⟩,
    ⟨f, hf, hf_uniq⟩⟩
  rw [← ker_torusMCGToFareyAut_eq_closure, ← pointwise_stabilizer_torusStdRigidSet_iff]
  refine ⟨fun hh' α hα ↦ by
      rw [mul_smul, hh' α hα, ← hf α hα, ← hh, torusMCGToFareyAut_apply, inv_smul_smul],
    fun hstab α hα ↦ ?_⟩
  have h1 := hstab α hα; rw [mul_smul] at h1
  rw [show h' • α = h • α by simpa using congrArg (h • ·) h1, ← torusMCGToFareyAut_apply, hh]
  exact hf α hα

/-- **Unconditional finite rigidity on `Circle × Circle`**: there exists a 3-element finite
set `X` whose pointwise stabilizer is the order-2 hyperelliptic subgroup, such that every
`torusFareyGraph`-preserving map on `X` extends to a mapping class unique up to that subgroup and
induces a unique automorphism of `torusFareyGraph`. -/
theorem torus_finite_rigidity :
    ∃ X : Finset (EssentialCurveClass (Circle × Circle)), X.card = 3 ∧
      (∃ H : Subgroup (Homeomorph.MappingClassGroup (Circle × Circle)),
        (∀ g, g ∈ H ↔ ∀ α ∈ X, g • α = α) ∧
        H = Subgroup.closure {torusHyperellipticInvolution} ∧ Nat.card H = 2) ∧
      ∀ φ : EssentialCurveClass (Circle × Circle) → EssentialCurveClass (Circle × Circle),
        (∀ α ∈ X, ∀ β ∈ X, torusFareyGraph.Adj α β → torusFareyGraph.Adj (φ α) (φ β)) →
        (∃ h : Homeomorph.MappingClassGroup (Circle × Circle),
          (∀ α ∈ X, h • α = φ α) ∧
          (∀ h' : Homeomorph.MappingClassGroup (Circle × Circle),
            (∀ α ∈ X, h' • α = φ α) ↔
              h⁻¹ * h' ∈ Subgroup.closure {torusHyperellipticInvolution})) ∧
        (∃! f : SimpleGraph.Aut torusFareyGraph, ∀ α ∈ X, f α = φ α) :=
  ⟨torusStdRigidSet, torusStdRigidSet_card,
    ⟨torusMCGToFareyAut.ker, fun g ↦ (pointwise_stabilizer_torusStdRigidSet_iff g).symm,
      ker_torusMCGToFareyAut_eq_closure, natCard_ker_torusMCGToFareyAut⟩,
    torusStdRigidSet_finite_rigidity⟩

end TorusCurveRigidity

/-! ### 4. Unconditional Curve-Graph Finite Rigidity on $S^2$ -/

section SphereTwoRigidity

/-- On $S^2 \subset \mathbb{R}^3$, `SimpleGraph.Aut (curveGraph S²)` is a subsingleton. -/
theorem sphere_two_curveGraph_aut_subsingleton :
    Subsingleton
      (SimpleGraph.Aut (curveGraph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  ⟨fun _ _ ↦ RelIso.ext fun α ↦ isEmpty_essentialCurveClass_sphere_two.elim α⟩

/-- **Unconditional $S^2$ finite rigidity**: `EssentialCurveClass S²` is empty, so `∅` is finite
rigid with unique identity automorphism in `SimpleGraph.Aut (curveGraph S²)`. -/
theorem sphere_two_curveGraph_finite_rigidity :
    IsEmpty (EssentialCurveClass (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∀ φ : EssentialCurveClass (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          EssentialCurveClass (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ∃! f : SimpleGraph.Aut (curveGraph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
          f = 1 ∧ ∀ α ∈ (∅ : Finset _), f α = φ α :=
  ⟨isEmpty_essentialCurveClass_sphere_two, fun _ ↦
    ⟨1, ⟨rfl, fun α hα ↦ (Finset.notMem_empty α hα).elim⟩, fun _ hf ↦ hf.1⟩⟩

end SphereTwoRigidity

end TopologicalSpace
