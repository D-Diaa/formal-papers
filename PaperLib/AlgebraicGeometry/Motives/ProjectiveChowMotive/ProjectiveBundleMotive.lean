module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.ManinDecomposition
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Grothendieck–Manin Projective Bundle Motive Decomposition

Following Manin's *Correspondences, Motifs and Monoidal Transformations* (§7) and Fulton's
*Intersection Theory* (§3.2–3.3), this module constructs the explicit Horner dual basis
$(\eta_{c, i})_{0 \le i < r}$ for the tautological powers $(\xi_c^j)_{0 \le j < r}$ in
Grothendieck's projective bundle algebra $A_c = R[X]/(P_c(X))$, proves unimodularity of the
Poincaré trace pairing $(u, v) \mapsto \pi_*(u \cdot v)$ and complete mutual orthogonality of the
projectors $E_{c, i}(z) = \pi_*(\eta_{c, i} \cdot z)\,\xi_c^i$, establishes the categorical split
biproduct and spherical quantum-dimension formulas, and specializes to twisted Leray–Hirsch modules
$A_c \otimes_R M$ and `TauCeti.AlgebraicGeometry.Chow.ChowGroup`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.ProjectiveBundle.chernPolyCoeff`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerDualPoly`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerDualClass`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerProjector`:
  Chern polynomial coefficients, Horner dual polynomials and classes, and projective-bundle
  projector endomorphisms.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerDualCoordEquiv`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerDualBasis`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.poincareTraceBilin`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.poincareTraceDualEquiv`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.projectiveBundleDiag`:
  Horner dual free $R$-basis, unimodular symmetric Poincaré trace pairing, dual-module equivalence,
  and diagonal class.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.tautologicalPowSpanEquiv`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerProjectorRangeEquiv`:
  rank-one line and projector-image identifications with $R$.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.lerayHirschIncl`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerTensorProj`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.chowLerayHirschIncl`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.chowHornerTensorProj`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.intTwistedRankTwoChern`:
  twisted module and Chow-group Leray–Hirsch maps and rank-two integral Chern witness.

## Main results

* `PaperLib.AlgebraicGeometry.ProjectiveBundle.X_pow_mul_hornerDualPoly`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.relPushforward_hornerDualClass_mul_pow`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.relPushforward_hornerDualClass_zero`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.relPushforward_hornerDualClass_zero_mul_pow`:
  upper-tail division identity, exact Kronecker duality pairing, and top excess Horner formulas.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.isSymm_poincareTraceBilin`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.nondegenerate_poincareTraceBilin`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isSymmetricFrobeniusFunctional_relPushforward`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.rid_lTensor_poincareTrace_projectiveBundleDiag`:
  Poincaré trace nondegeneracy, symmetric Frobenius functional bridge, and diagonal contraction.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.isCompleteOrthogonalProjectors_hornerProjector`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.trace_hornerProjector`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.trace_id_grothendieckChernPoly`,
  `PaperLib.CategoryTheory.quantumDim_tensorPow`,
  `PaperLib.CategoryTheory.IsSplitBiproductDecomp.quantumDim_eq_sum_of_iso_tensorPow`,
  `PaperLib.CategoryTheory.IsCovariantYonedaDecomp.quantumDim_eq_sum_of_iso_tensorPow`:
  complete orthogonal projectors, algebraic traces, and spherical quantum-dimension formulas.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.isSplitBiproductDecomp_lerayHirsch`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isCompleteOrthogonalProjectors_horner_rTensor`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isSplitBiproductDecomp_chowLerayHirsch`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hornerDualClass_intTwistedChern_zero_ne`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.specRatTwistedChowZeroNeUntwisted`:
  twisted module and Chow-group decompositions and rank-two positive/negative witnesses
  (including `not_isCompleteOrthogonalProjectors_untwisted_intTwistedRankTwoChern`).

## References

* Yu. I. Manin, *Correspondences, motifs and monoidal transformations*, Mathematics of the
  USSR-Sbornik **6** (1968), no. 4, 439–470, DOI: `10.1070/sm1968v006n04abeh001070`.
* W. Fulton, *Intersection Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer,
  1998, DOI: `10.1007/978-1-4612-1700-8`.
* A. J. Scholl, *Classical motives*, in *Motives (Seattle, WA, 1991), Part 1*, Proceedings of
  Symposia in Pure Mathematics, American Mathematical Society, 1994,
  DOI: `10.1090/pspum/055.1/1265529`.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Colloquium Publications, American Mathematical Society, 2008, DOI: `10.1090/coll/056`.
* J. P. Murre, J. Nagel, and C. A. M. Peters, *Lectures on the Theory of Pure Motives*,
  University Lecture Series, American Mathematical Society, 2013, DOI: `10.1090/ulect/061`.

## Tags

projective bundle, Grothendieck ring, Horner dual basis, Poincaré duality, Frobenius functional,
orthogonal projectors, Leray–Hirsch theorem, Chow motives, spherical category
-/

public section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveBundle
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open PaperLib.CategoryTheory

namespace PaperLib.AlgebraicGeometry.ProjectiveBundle

/-! ### 1. Horner dual basis and Chern-polynomial projectors -/

section HornerDefs

open Polynomial

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Ascending degree-$j$ coefficient $a_j(c) = (-1)^{r - j} c_{r - 1 - j}$ ($0 \le j < r$) of
Grothendieck's Chern polynomial $P_c(X) = X^r + \sum_{j=0}^{r-1} a_j(c) X^j$. -/
@[expose] def chernPolyCoeff (c : Fin r → R) (j : Fin r) : R :=
  (-1 : R) ^ (r - (j : ℕ)) * c j.rev

/-- Evaluation formula for `chernPolyCoeff`. -/
@[simp, grind =] lemma chernPolyCoeff_apply (c : Fin r → R) (j : Fin r) :
    chernPolyCoeff c j = (-1 : R) ^ (r - (j : ℕ)) * c j.rev := rfl

/-- All lower Chern polynomial coefficients vanish when the Chern tuple is zero. -/
@[grind =] lemma chernPolyCoeff_zero (j : Fin r) :
    chernPolyCoeff (0 : Fin r → R) j = 0 := by simp

/-- The $i$-th Horner dual polynomial
$Q_{c, i}(X) = X^{r - 1 - i} + \sum_{j = i + 1}^{r - 1} a_j(c) X^{j - 1 - i} \in R[X]$ obtained by
dividing the upper tail of $P_c(X)$ above degree $i$ by $X^{i + 1}$. -/
@[expose] noncomputable def hornerDualPoly (c : Fin r → R) (i : Fin r) : R[X] :=
  X ^ (r - 1 - (i : ℕ)) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
      C (chernPolyCoeff c j) * X ^ ((j : ℕ) - 1 - (i : ℕ))

/-- Defining formula for `hornerDualPoly`. -/
lemma hornerDualPoly_def (c : Fin r → R) (i : Fin r) :
    hornerDualPoly c i =
      X ^ (r - 1 - (i : ℕ)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
          C (chernPolyCoeff c j) * X ^ ((j : ℕ) - 1 - (i : ℕ)) := rfl

/-- Fundamental Horner polynomial division identity in $R[X]$:
$X^{i + 1} Q_{c, i}(X) = P_c(X) - \sum_{j \le i} a_j(c) X^j$. -/
theorem X_pow_mul_hornerDualPoly (c : Fin r → R) (i : Fin r) :
    X ^ ((i : ℕ) + 1) * hornerDualPoly c i =
      grothendieckChernPoly c -
        ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ i),
          C (chernPolyCoeff c j) * X ^ (j : ℕ) := by
  have hi : (i : ℕ) < r := i.isLt
  rw [hornerDualPoly_def, mul_add, ← pow_add, show (i : ℕ) + 1 + (r - 1 - (i : ℕ)) = r by omega,
    Finset.mul_sum, grothendieckChernPoly_eq_sum_rev, eq_sub_iff_add_eq]
  have hmul : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        X ^ ((i : ℕ) + 1) * (C (chernPolyCoeff c j) * X ^ ((j : ℕ) - 1 - (i : ℕ))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        C (chernPolyCoeff c j) * X ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
    rw [← mul_assoc, mul_comm (X ^ ((i : ℕ) + 1)), mul_assoc, ← pow_add,
      show (i : ℕ) + 1 + ((j : ℕ) - 1 - (i : ℕ)) = (j : ℕ) by omega]
  rw [hmul, add_assoc]
  congr 1
  simpa only [chernPolyCoeff_apply, not_lt] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ i < j)
      (fun j : Fin r ↦ C (chernPolyCoeff c j) * X ^ (j : ℕ)))

/-- For untwisted projective space ($c = 0$), the $i$-th Horner dual polynomial is the monomial
$X^{r - 1 - i}$. -/
@[simp, grind =] theorem hornerDualPoly_zero (i : Fin r) :
    hornerDualPoly (0 : Fin r → R) i = X ^ (r - 1 - (i : ℕ)) := by simp [hornerDualPoly_def]

/-- The $i$-th Horner dual class $\eta_{c, i} = Q_{c, i}(\xi_c)$ in Grothendieck's projective bundle
algebra $\mathrm{AdjoinRoot}(P_c)$. -/
@[expose] noncomputable def hornerDualClass (c : Fin r → R) (i : Fin r) :
    AdjoinRoot (grothendieckChernPoly c) :=
  AdjoinRoot.mk (grothendieckChernPoly c) (hornerDualPoly c i)

/-- Defining formula for `hornerDualClass`. -/
lemma hornerDualClass_def (c : Fin r → R) (i : Fin r) :
    hornerDualClass c i = AdjoinRoot.mk (grothendieckChernPoly c) (hornerDualPoly c i) := rfl

/-- Expansion $\eta_{c, i} = \xi_c^{r - 1 - i} + \sum_{j > i} a_j(c)\,\xi_c^{j - 1 - i}$ of the
$i$-th Horner dual class in the tautological basis of $\mathrm{AdjoinRoot}(P_c)$. -/
theorem hornerDualClass_eq (c : Fin r → R) (i : Fin r) :
    hornerDualClass c i =
      tautologicalClass c ^ (r - 1 - (i : ℕ)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
          chernPolyCoeff c j • tautologicalClass c ^ ((j : ℕ) - 1 - (i : ℕ)) := by
  rw [hornerDualClass_def, hornerDualPoly_def, map_add, map_pow, AdjoinRoot.mk_X,
    ← tautologicalClass_def, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, Algebra.smul_def, map_pow,
    AdjoinRoot.mk_X, tautologicalClass_def]

/-- For untwisted projective space ($c = 0$), $\eta_{0, i} = \xi_0^{r - 1 - i}$. -/
@[simp, grind =] theorem hornerDualClass_zero (i : Fin r) :
    hornerDualClass (0 : Fin r → R) i =
      tautologicalClass (0 : Fin r → R) ^ (r - 1 - (i : ℕ)) := by
  rw [hornerDualClass_def, hornerDualPoly_zero, map_pow, AdjoinRoot.mk_X, tautologicalClass_def]

/-- At the top index $i = r - 1$, the Horner dual class is the unit $1 \in A_c$. -/
@[simp, grind =] theorem hornerDualClass_last (c : Fin r → R) (hr : 1 ≤ r) :
    hornerDualClass c ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 1 := by
  rw [hornerDualClass_eq]
  have hemp : Finset.univ.filter
      (fun j : Fin r ↦ (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r) < j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ by change ¬ (r - 1 < (j : ℕ)); have := j.isLt; omega
  rw [hemp, Finset.sum_empty, add_zero, Nat.sub_self, pow_zero]

/-- The $i$-th projective-bundle projector operator $E_{c, i} \in \mathrm{End}_R(A_c)$ sending
$z \mapsto \pi_*(\eta_{c, i} \cdot z)\,\xi_c^i$. -/
@[expose] noncomputable def hornerProjector [NeZero r] (c : Fin r → R) (i : Fin r) :
    Module.End R (AdjoinRoot (grothendieckChernPoly c)) where
  toFun z := relPushforward c (hornerDualClass c i * z) • tautologicalClass c ^ (i : ℕ)
  map_add' u v := by rw [mul_add, map_add, add_smul]
  map_smul' a u := by rw [mul_smul_comm, map_smul, smul_assoc]; rfl

/-- Defining formula for `hornerProjector`. -/
lemma hornerProjector_def [NeZero r] (c : Fin r → R) (i : Fin r) : hornerProjector c i =
    { toFun := fun z ↦ relPushforward c (hornerDualClass c i * z) • tautologicalClass c ^ (i : ℕ)
      map_add' := (hornerProjector c i).map_add'
      map_smul' := (hornerProjector c i).map_smul' } := rfl

/-- Evaluation formula for `hornerProjector`. -/
@[simp, grind =] lemma hornerProjector_apply [NeZero r] (c : Fin r → R) (i : Fin r)
    (z : AdjoinRoot (grothendieckChernPoly c)) : hornerProjector c i z =
      relPushforward c (hornerDualClass c i * z) • tautologicalClass c ^ (i : ℕ) := rfl

end HornerDefs

/-! ### 2. Exact Kronecker pairing, unimodular Poincaré duality, and diagonal contraction -/

section PoincareDuality

open Polynomial TensorProduct

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The `j`-th Grothendieck coordinate of the `i`-th power of the tautological class is `1`
for `i = j` and `0` otherwise. -/
lemma grothendieckCoordEquiv_tautologicalClass_pow (c : Fin r → R) (i j : Fin r) :
    grothendieckCoordEquiv c (tautologicalClass c ^ (i : ℕ)) j = if i = j then 1 else 0 := by
  rw [← grothendieckBasis_apply c i,
    ← Module.Basis.ofEquivFun_repr_apply (grothendieckCoordEquiv c),
    ← grothendieckBasis_def, Module.Basis.repr_self, Finsupp.single_apply]

/-- Exact Kronecker duality pairing $\pi_*(\eta_{c, i} \cdot \xi_c^j) = \delta_{i, j}$ between
Horner dual classes and tautological powers in $\mathrm{AdjoinRoot}(P_c)$. -/
theorem relPushforward_hornerDualClass_mul_pow [NeZero r] (c : Fin r → R) (i j : Fin r) :
    relPushforward c (hornerDualClass c i * tautologicalClass c ^ (j : ℕ)) =
      if i = j then 1 else 0 := by
  have hi : (i : ℕ) < r := i.isLt
  have hj : (j : ℕ) < r := j.isLt
  rcases lt_trichotomy j i with hji | hji | hij
  · have hji_val : (j : ℕ) < (i : ℕ) := hji
    rw [ite_eq_right (ne_of_gt hji), hornerDualClass_eq, add_mul, Finset.sum_mul, map_add,
      ← pow_add, relPushforward_tautologicalClass_pow_of_lt c (by omega), zero_add, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have him : (i : ℕ) < (m : ℕ) := (Finset.mem_filter.mp hm).2
    have hm_lt : (m : ℕ) < r := m.isLt
    rw [smul_mul_assoc, map_smul, ← pow_add,
      relPushforward_tautologicalClass_pow_of_lt c (by omega), smul_zero]
  · subst hji
    rw [ite_eq_left rfl, hornerDualClass_eq, add_mul, Finset.sum_mul, map_add, ← pow_add,
      show r - 1 - (j : ℕ) + (j : ℕ) = r - 1 by omega,
      relPushforward_tautologicalClass_pow_pred, map_sum,
      Finset.sum_eq_zero (fun m hm ↦ ?_), add_zero]
    have hjm : (j : ℕ) < (m : ℕ) := (Finset.mem_filter.mp hm).2
    have hm_lt : (m : ℕ) < r := m.isLt
    rw [smul_mul_assoc, map_smul, ← pow_add,
      relPushforward_tautologicalClass_pow_of_lt c (by omega), smul_zero]
  · have hij_val : (i : ℕ) < (j : ℕ) := hij
    rw [ite_eq_right (ne_of_lt hij)]
    let s : ℕ := (j : ℕ) - ((i : ℕ) + 1)
    have hjs : (j : ℕ) = ((i : ℕ) + 1) + s := by omega
    have hpoly := congr_arg (fun p ↦ AdjoinRoot.mk (grothendieckChernPoly c) (p * X ^ s))
      (X_pow_mul_hornerDualPoly c i)
    have hlhs : AdjoinRoot.mk (grothendieckChernPoly c)
          (X ^ ((i : ℕ) + 1) * hornerDualPoly c i * X ^ s) =
        hornerDualClass c i * tautologicalClass c ^ (j : ℕ) := by
      rw [map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_X, ← tautologicalClass_def,
        ← hornerDualClass_def, mul_comm (tautologicalClass c ^ ((i : ℕ) + 1)), mul_assoc,
        ← pow_add, ← hjs]
    rw [← hlhs, hpoly, sub_mul, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, zero_sub,
      Finset.sum_mul, map_neg, map_sum, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmi : (m : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hm).2
    rw [mul_assoc, ← pow_add, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
      ← Algebra.smul_def, map_smul, map_pow, AdjoinRoot.mk_X, ← tautologicalClass_def,
      relPushforward_tautologicalClass_pow_of_lt c (by omega), smul_zero]

/-- Diagonal Kronecker pairing $\pi_*(\eta_{c, i} \cdot \xi_c^i) = 1$. -/
@[simp, grind =] lemma relPushforward_hornerDualClass_mul_pow_self [NeZero r] (c : Fin r → R)
    (i : Fin r) : relPushforward c (hornerDualClass c i * tautologicalClass c ^ (i : ℕ)) = 1 := by
  rw [relPushforward_hornerDualClass_mul_pow, ite_eq_left rfl]

/-- Off-diagonal Kronecker pairing $\pi_*(\eta_{c, i} \cdot \xi_c^j) = 0$ for $i \ne j$. -/
@[simp, grind =] lemma relPushforward_hornerDualClass_mul_pow_of_ne [NeZero r] (c : Fin r → R)
    {i j : Fin r} (hij : i ≠ j) :
    relPushforward c (hornerDualClass c i * tautologicalClass c ^ (j : ℕ)) = 0 := by
  rw [relPushforward_hornerDualClass_mul_pow, ite_eq_right hij]

/-- Commuted Kronecker duality pairing $\pi_*(\xi_c^j \cdot \eta_{c, i}) = \delta_{i, j}$. -/
theorem relPushforward_pow_mul_hornerDualClass [NeZero r] (c : Fin r → R) (j i : Fin r) :
    relPushforward c (tautologicalClass c ^ (j : ℕ) * hornerDualClass c i) =
      if i = j then 1 else 0 := by
  rw [mul_comm, relPushforward_hornerDualClass_mul_pow]

/-- Top excess Horner class normalization: at index $i = 0$ ($r \ge 1$), the excess class
$\epsilon_c = \eta_{c, 0}$ has relative pushforward $\pi_*(\eta_{c, 0}) = 1$. -/
@[simp, grind =] theorem relPushforward_hornerDualClass_zero [NeZero r] (c : Fin r → R) :
    relPushforward c (hornerDualClass c 0) = 1 := by
  simpa using relPushforward_hornerDualClass_mul_pow_self c 0

/-- Top excess Horner class orthogonality: for $1 \le s < r$, $\pi_*(\eta_{c, 0} \cdot \xi_c^s)
= 0$. -/
theorem relPushforward_hornerDualClass_zero_mul_pow [NeZero r] (c : Fin r → R) {s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < r) :
    relPushforward c (hornerDualClass c 0 * tautologicalClass c ^ s) = 0 := by
  have hne : (0 : Fin r) ≠ ⟨s, hs₂⟩ := Fin.ne_of_val_ne (ne_of_lt hs₁)
  exact relPushforward_hornerDualClass_mul_pow_of_ne c hne

/-- The $i$-th Leray–Hirsch coordinate of any $z \in A_c$ equals $\pi_*(\eta_{c, i} \cdot z)$. -/
theorem grothendieckCoordEquiv_apply_eq_relPushforward [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) (i : Fin r) :
    grothendieckCoordEquiv c z i = relPushforward c (hornerDualClass c i * z) := by
  have hlin : LinearMap.proj i ∘ₗ (grothendieckCoordEquiv c).toLinearMap =
      (relPushforward c).comp (LinearMap.mulLeft R (hornerDualClass c i)) := by
    apply (grothendieckBasis c).ext
    intro j
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
      grothendieckBasis_apply, grothendieckCoordEquiv_tautologicalClass_pow, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, relPushforward_hornerDualClass_mul_pow]; simp only [eq_comm]
  exact LinearMap.congr_fun hlin z

/-- Primal basis expansion $z = \sum_{i=0}^{r-1} \pi_*(\eta_{c, i} \cdot z)\,\xi_c^i$ in
$\mathrm{AdjoinRoot}(P_c)$. -/
theorem eq_sum_relPushforward_hornerDualClass [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) :
    z =
      ∑ i : Fin r, relPushforward c (hornerDualClass c i * z) • tautologicalClass c ^ (i : ℕ) := by
  conv_lhs =>
    rw [← (grothendieckCoordEquiv c).symm_apply_apply z, grothendieckCoordEquiv_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [grothendieckCoordEquiv_apply_eq_relPushforward]

/-- Dual coordinate $R$-linear isomorphism $\mathrm{AdjoinRoot}(P_c) \simeq_R R^r$ sending
$z \mapsto (\pi_*(z \cdot \xi_c^i))_{0 \le i < r}$ with inverse
$w \mapsto \sum_i w_i\,\eta_{c, i}$. -/
@[expose] noncomputable def hornerDualCoordEquiv [NeZero r] (c : Fin r → R) :
    AdjoinRoot (grothendieckChernPoly c) ≃ₗ[R] (Fin r → R) where
  toFun z j := relPushforward c (z * tautologicalClass c ^ (j : ℕ))
  map_add' u v := funext fun j ↦ by rw [add_mul, map_add]; rfl
  map_smul' a u := funext fun j ↦ by rw [smul_mul_assoc, map_smul]; rfl
  invFun w := ∑ i : Fin r, w i • hornerDualClass c i
  right_inv w := funext fun j ↦ by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul,
      relPushforward_hornerDualClass_mul_pow]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij, smul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  left_inv z := by
    let f : AdjoinRoot (grothendieckChernPoly c) →ₗ[R] (Fin r → R) :=
      LinearMap.pi fun j ↦
        (relPushforward c).comp (LinearMap.mulRight R (tautologicalClass c ^ (j : ℕ)))
    let g : (Fin r → R) →ₗ[R] AdjoinRoot (grothendieckChernPoly c) :=
      ∑ i : Fin r,
        (LinearMap.toSpanSingleton R (AdjoinRoot (grothendieckChernPoly c))
          (hornerDualClass c i)).comp (LinearMap.proj i)
    have hfg : f.comp g = LinearMap.id := by
      apply LinearMap.ext; intro w; ext j
      simp only [f, g, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.proj_apply, map_sum, LinearMap.mulRight_apply,
        map_smul, LinearMap.id_apply, relPushforward_hornerDualClass_mul_pow]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij, smul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    let e := grothendieckCoordEquiv c
    let b : Module.Basis (Fin r) R (Fin r → R) := Pi.basisFun R (Fin r)
    let matEquiv : ((Fin r → R) →ₗ[R] (Fin r → R)) ≃ₗ[R] Matrix (Fin r) (Fin r) R :=
      LinearMap.toMatrix b b
    have hM : matEquiv (f.comp e.symm.toLinearMap) * matEquiv (e.toLinearMap.comp g) = 1 := by
      dsimp only [matEquiv]
      rw [← LinearMap.toMatrix_comp b b b,
        show (f.comp e.symm.toLinearMap).comp (e.toLinearMap.comp g) = f.comp g from by
          ext x; simp,
        hfg, LinearMap.toMatrix_id]
    have hgf_e : (e.toLinearMap.comp g).comp (f.comp e.symm.toLinearMap) = LinearMap.id := by
      apply matEquiv.injective
      dsimp only [matEquiv]
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_id]
      exact mul_eq_one_comm.mp hM
    apply e.injective
    have hz := LinearMap.congr_fun hgf_e (e z)
    simpa [f, g, LinearMap.comp_apply, LinearMap.sum_apply] using hz

/-- Forward coordinate evaluation of `hornerDualCoordEquiv`. -/
@[simp, grind =] lemma hornerDualCoordEquiv_apply [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) (i : Fin r) :
    hornerDualCoordEquiv c z i = relPushforward c (z * tautologicalClass c ^ (i : ℕ)) := rfl

/-- Inverse evaluation of `hornerDualCoordEquiv`. -/
@[simp, grind =] lemma hornerDualCoordEquiv_symm_apply [NeZero r] (c : Fin r → R) (w : Fin r → R) :
    (hornerDualCoordEquiv c).symm w = ∑ i : Fin r, w i • hornerDualClass c i := rfl

/-- Dual basis expansion $z = \sum_{i=0}^{r-1} \pi_*(z \cdot \xi_c^i)\,\eta_{c, i}$ in
$\mathrm{AdjoinRoot}(P_c)$. -/
theorem eq_sum_relPushforward_tautologicalPow [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) :
    z =
      ∑ i : Fin r, relPushforward c (z * tautologicalClass c ^ (i : ℕ)) • hornerDualClass c i :=
  ((hornerDualCoordEquiv c).symm_apply_apply z).symm

/-- Free $R$-basis $(\eta_{c, 0}, \dots, \eta_{c, r-1})$ of $\mathrm{AdjoinRoot}(P_c)$ dual to
`grothendieckBasis` under the relative pushforward intersection pairing. -/
@[expose] noncomputable def hornerDualBasis [NeZero r] (c : Fin r → R) :
    Module.Basis (Fin r) R (AdjoinRoot (grothendieckChernPoly c)) :=
  Module.Basis.ofEquivFun (hornerDualCoordEquiv c)

/-- Defining formula for `hornerDualBasis`. -/
lemma hornerDualBasis_def [NeZero r] (c : Fin r → R) :
    hornerDualBasis c = Module.Basis.ofEquivFun (hornerDualCoordEquiv c) := rfl

/-- The `i`-th basis vector of `hornerDualBasis c` is `hornerDualClass c i`. -/
@[simp, grind =] lemma hornerDualBasis_apply [NeZero r] (c : Fin r → R) (i : Fin r) :
    hornerDualBasis c i = hornerDualClass c i := by
  rw [hornerDualBasis_def, Module.Basis.coe_ofEquivFun]; dsimp only
  rw [hornerDualCoordEquiv_symm_apply, Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Pi.single_eq_of_ne hj, zero_smul]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- Coordinates of `z` in `hornerDualBasis c` are given by `relPushforward c (z * ξ_c ^ i)`. -/
@[simp, grind =] lemma hornerDualBasis_repr_apply [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) (i : Fin r) :
    (hornerDualBasis c).repr z i = relPushforward c (z * tautologicalClass c ^ (i : ℕ)) := by
  rw [hornerDualBasis_def, Module.Basis.ofEquivFun_repr_apply, hornerDualCoordEquiv_apply]

/-- Symmetric $R$-bilinear Poincaré intersection pairing $(u, v) \mapsto \pi_*(u \cdot v)$ on
$\mathrm{AdjoinRoot}(P_c)$. -/
@[expose] noncomputable def poincareTraceBilin [NeZero r] (c : Fin r → R) :
    LinearMap.BilinForm R (AdjoinRoot (grothendieckChernPoly c)) :=
  (LinearMap.mul R (AdjoinRoot (grothendieckChernPoly c))).compr₂ (relPushforward c)

/-- Defining formula for `poincareTraceBilin`. -/
lemma poincareTraceBilin_def [NeZero r] (c : Fin r → R) : poincareTraceBilin c =
    (LinearMap.mul R (AdjoinRoot (grothendieckChernPoly c))).compr₂ (relPushforward c) := rfl

/-- Evaluation formula for `poincareTraceBilin`. -/
@[simp, grind =] lemma poincareTraceBilin_apply [NeZero r] (c : Fin r → R)
    (u v : AdjoinRoot (grothendieckChernPoly c)) :
    poincareTraceBilin c u v = relPushforward c (u * v) := rfl

/-- The Poincaré intersection pairing on $\mathrm{AdjoinRoot}(P_c)$ is symmetric. -/
theorem isSymm_poincareTraceBilin [NeZero r] (c : Fin r → R) :
    (poincareTraceBilin c).IsSymm :=
  ⟨fun u v ↦ by simp [mul_comm]⟩

/-- Explicit $R$-linear unimodularity isomorphism
$\mathrm{AdjoinRoot}(P_c) \simeq_R \mathrm{Hom}_R(\mathrm{AdjoinRoot}(P_c), R)$ induced by the
Poincaré trace pairing, with inverse $\alpha \mapsto \sum_i \alpha(\xi_c^i)\,\eta_{c, i}$. -/
@[expose] noncomputable def poincareTraceDualEquiv [NeZero r] (c : Fin r → R) :
    AdjoinRoot (grothendieckChernPoly c) ≃ₗ[R]
      Module.Dual R (AdjoinRoot (grothendieckChernPoly c)) where
  toFun u := poincareTraceBilin c u
  map_add' u v := map_add (poincareTraceBilin c) u v
  map_smul' a u := map_smul (poincareTraceBilin c) a u
  invFun α := ∑ i : Fin r, α (tautologicalClass c ^ (i : ℕ)) • hornerDualClass c i
  left_inv u := (eq_sum_relPushforward_tautologicalPow c u).symm
  right_inv α := LinearMap.ext fun z ↦ by
    rw [poincareTraceBilin_apply, Finset.sum_mul, map_sum]
    conv_rhs => rw [eq_sum_relPushforward_hornerDualClass c z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Forward evaluation of `poincareTraceDualEquiv`. -/
@[simp, grind =] lemma poincareTraceDualEquiv_apply [NeZero r] (c : Fin r → R)
    (u v : AdjoinRoot (grothendieckChernPoly c)) :
    poincareTraceDualEquiv c u v = relPushforward c (u * v) := rfl

/-- Inverse evaluation of `poincareTraceDualEquiv`. -/
@[simp, grind =] lemma poincareTraceDualEquiv_symm_apply [NeZero r] (c : Fin r → R)
    (α : Module.Dual R (AdjoinRoot (grothendieckChernPoly c))) :
    (poincareTraceDualEquiv c).symm α =
      ∑ i : Fin r, α (tautologicalClass c ^ (i : ℕ)) • hornerDualClass c i := rfl

/-- The Poincaré intersection pairing on $\mathrm{AdjoinRoot}(P_c)$ is nondegenerate over any
commutative ring $R$ ($r \ge 1$). -/
theorem nondegenerate_poincareTraceBilin [NeZero r] (c : Fin r → R) :
    (poincareTraceBilin c).Nondegenerate :=
  ⟨fun u hu ↦ (poincareTraceDualEquiv c).injective (LinearMap.ext fun v ↦ by simpa using hu v),
    fun v hv ↦ (poincareTraceDualEquiv c).injective
      (LinearMap.ext fun u ↦ by simpa [mul_comm] using hv u)⟩

/-- The relative pushforward $\pi_* : \mathrm{AdjoinRoot}(P_c) \to_R R$ is a Frobenius functional
(`LinearMap.IsFrobeniusFunctional`). -/
theorem isFrobeniusFunctional_relPushforward [NeZero r] (c : Fin r → R) :
    (relPushforward c).IsFrobeniusFunctional :=
  LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun a ha ↦ (nondegenerate_poincareTraceBilin c).1 a ha,
      fun b hb ↦ (nondegenerate_poincareTraceBilin c).2 b hb⟩

/-- The relative pushforward $\pi_* : \mathrm{AdjoinRoot}(P_c) \to_R R$ is a symmetric Frobenius
functional (`LinearMap.IsSymmetricFrobeniusFunctional`). -/
theorem isSymmetricFrobeniusFunctional_relPushforward [NeZero r] (c : Fin r → R) :
    (relPushforward c).IsSymmetricFrobeniusFunctional :=
  ⟨isFrobeniusFunctional_relPushforward c, fun a b ↦ by rw [mul_comm]⟩

/-- Projective-bundle diagonal class
$\Delta_c = \sum_{i=0}^{r-1} \xi_c^i \otimes \eta_{c, i} \in A_c \otimes_R A_c$. -/
@[expose] noncomputable def projectiveBundleDiag (c : Fin r → R) :
    AdjoinRoot (grothendieckChernPoly c) ⊗[R] AdjoinRoot (grothendieckChernPoly c) :=
  ∑ i : Fin r, (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R] hornerDualClass c i

/-- Defining formula for `projectiveBundleDiag`. -/
lemma projectiveBundleDiag_def (c : Fin r → R) :
    projectiveBundleDiag c =
      ∑ i : Fin r, (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R] hornerDualClass c i := rfl

/-- Right contraction of the diagonal class $\Delta_c$ against any $z \in A_c$ via
$\mathrm{id}_{A_c} \otimes \pi_*(- \cdot z)$ recovers $z \otimes 1$ in $A_c \otimes_R R$. -/
theorem lTensor_poincareTrace_projectiveBundleDiag [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) :
    LinearMap.lTensor (AdjoinRoot (grothendieckChernPoly c)) (poincareTraceDualEquiv c z)
      (projectiveBundleDiag c) = z ⊗ₜ[R] (1 : R) := by
  rw [projectiveBundleDiag_def, map_sum]
  calc
    ∑ i : Fin r, (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R]
        poincareTraceDualEquiv c z (hornerDualClass c i)
      = ∑ i : Fin r,
          (relPushforward c (hornerDualClass c i * z) • tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R]
            (1 : R) := Finset.sum_congr rfl fun i _ ↦ by
          rw [poincareTraceDualEquiv_apply, mul_comm z, ← TensorProduct.smul_tmul',
            ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
    _ = (∑ i : Fin r,
          relPushforward c (hornerDualClass c i * z) • tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R]
            (1 : R) := (TensorProduct.sum_tmul _ _ (1 : R)).symm
    _ = z ⊗ₜ[R] (1 : R) := by rw [← eq_sum_relPushforward_hornerDualClass c z]

/-- Scalar-eliminated diagonal contraction identity:
$(\mathrm{id}_{A_c} \otimes \pi_*(- \cdot z))(\Delta_c) = z$ under `TensorProduct.rid`. -/
@[simp, grind =] theorem rid_lTensor_poincareTrace_projectiveBundleDiag [NeZero r]
    (c : Fin r → R) (z : AdjoinRoot (grothendieckChernPoly c)) :
    TensorProduct.rid R (AdjoinRoot (grothendieckChernPoly c))
      (LinearMap.lTensor (AdjoinRoot (grothendieckChernPoly c)) (poincareTraceDualEquiv c z)
        (projectiveBundleDiag c)) = z := by
  rw [lTensor_poincareTrace_projectiveBundleDiag, TensorProduct.rid_tmul, one_smul]

end PoincareDuality

/-! ### 3. Complete orthogonal projectors, rank-one images, and algebraic traces on `A_c` -/

section HornerProjectors

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Composition law $E_{c, j} \circ E_{c, i} = \delta_{j, i}\,E_{c, i}$ for the Horner projectors
in $\mathrm{End}_R(A_c)$. -/
theorem hornerProjector_comp_hornerProjector [NeZero r] (c : Fin r → R) (j i : Fin r) :
    (hornerProjector c j).comp (hornerProjector c i) =
      if j = i then hornerProjector c i else 0 := by
  ext z
  rw [LinearMap.comp_apply, hornerProjector_apply, hornerProjector_apply, mul_smul_comm, map_smul,
    relPushforward_hornerDualClass_mul_pow, smul_assoc]
  split_ifs with hji
  · subst hji; simp
  · simp

/-- Idempotency $E_{c, i} \circ E_{c, i} = E_{c, i}$ of each Horner projector. -/
@[simp, grind =] theorem hornerProjector_comp_self [NeZero r] (c : Fin r → R) (i : Fin r) :
    (hornerProjector c i).comp (hornerProjector c i) = hornerProjector c i := by
  rw [hornerProjector_comp_hornerProjector, ite_eq_left rfl]

/-- Pairwise orthogonality $E_{c, j} \circ E_{c, i} = 0$ ($j \ne i$) of the Horner projectors. -/
@[simp, grind =] theorem hornerProjector_comp_of_ne [NeZero r] (c : Fin r → R) {j i : Fin r}
    (hji : j ≠ i) : (hornerProjector c j).comp (hornerProjector c i) = 0 := by
  rw [hornerProjector_comp_hornerProjector, ite_eq_right hji]

/-- Completeness $\sum_{i=0}^{r-1} E_{c, i} = \mathrm{id}_{A_c}$ of the Horner projectors. -/
@[simp, grind =] theorem sum_hornerProjector_eq_id [NeZero r] (c : Fin r → R) :
    ∑ i : Fin r, hornerProjector c i = LinearMap.id := by
  ext z
  simpa [LinearMap.sum_apply] using (eq_sum_relPushforward_hornerDualClass c z).symm

/-- In `ModuleCat R`, the endomorphisms `ModuleCat.ofHom (hornerProjector c i)` form a complete
mutually orthogonal projector family (`PaperLib.CategoryTheory.IsCompleteOrthogonalProjectors`). -/
theorem isCompleteOrthogonalProjectors_hornerProjector [NeZero r] (c : Fin r → R) :
    IsCompleteOrthogonalProjectors
      (fun i : Fin r ↦ ModuleCat.ofHom (hornerProjector c i)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [← ModuleCat.ofHom_comp, hornerProjector_comp_self]
  · rw [← ModuleCat.ofHom_comp, hornerProjector_comp_of_ne c hij.symm, ModuleCat.ofHom_zero]
  · ext z
    simp only [ModuleCat.hom_sum, ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.sum_apply,
      LinearMap.id_apply, hornerProjector_apply]
    exact (eq_sum_relPushforward_hornerDualClass c z).symm

/-- Evaluation of $E_{c, i}$ on tautological basis powers: $E_{c, i}(\xi_c^j) = \delta_{i, j}
\xi_c^i$. -/
@[grind =] theorem hornerProjector_tautologicalPow [NeZero r] (c : Fin r → R) (i j : Fin r) :
    hornerProjector c i (tautologicalClass c ^ (j : ℕ)) =
      if i = j then tautologicalClass c ^ (i : ℕ) else 0 := by
  rw [hornerProjector_apply, relPushforward_hornerDualClass_mul_pow]
  split_ifs <;> simp

/-- The image of $E_{c, i}$ is the $R$-submodule $R \cdot \xi_c^i \subseteq A_c$. -/
theorem range_hornerProjector [NeZero r] (c : Fin r → R) (i : Fin r) :
    LinearMap.range (hornerProjector c i) =
      Submodule.span R {tautologicalClass c ^ (i : ℕ)} := by
  refine le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.mpr
    ⟨tautologicalClass c ^ (i : ℕ), by simp⟩)
  rintro _ ⟨z, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Explicit $R$-linear isomorphism $R \simeq_R R \cdot \xi_c^i$ identifying the $i$-th tautological
line in $A_c$ with $R$. -/
@[expose] noncomputable def tautologicalPowSpanEquiv [NeZero r] (c : Fin r → R) (i : Fin r) :
    R ≃ₗ[R] Submodule.span R ({tautologicalClass c ^ (i : ℕ)} :
      Set (AdjoinRoot (grothendieckChernPoly c))) where
  toFun a := ⟨a • tautologicalClass c ^ (i : ℕ), Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' a b := Subtype.ext (mul_smul a b _)
  invFun x := relPushforward c (hornerDualClass c i * (x : AdjoinRoot (grothendieckChernPoly c)))
  left_inv a := by
    dsimp only
    rw [mul_smul_comm, map_smul, relPushforward_hornerDualClass_mul_pow_self, smul_eq_mul, mul_one]
  right_inv x := by
    obtain ⟨z, hz⟩ := x
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    apply Subtype.ext; dsimp only
    rw [mul_smul_comm, map_smul, relPushforward_hornerDualClass_mul_pow_self, smul_eq_mul, mul_one]

/-- Coerced forward evaluation of `tautologicalPowSpanEquiv`. -/
@[simp, grind =] lemma tautologicalPowSpanEquiv_apply_coe [NeZero r] (c : Fin r → R) (i : Fin r)
    (a : R) : (tautologicalPowSpanEquiv c i a : AdjoinRoot (grothendieckChernPoly c)) =
      a • tautologicalClass c ^ (i : ℕ) := rfl

/-- Inverse evaluation of `tautologicalPowSpanEquiv`. -/
@[simp, grind =] lemma tautologicalPowSpanEquiv_symm_apply [NeZero r] (c : Fin r → R) (i : Fin r)
    (x : Submodule.span R ({tautologicalClass c ^ (i : ℕ)} :
      Set (AdjoinRoot (grothendieckChernPoly c)))) :
    (tautologicalPowSpanEquiv c i).symm x =
      relPushforward c (hornerDualClass c i * (x : AdjoinRoot (grothendieckChernPoly c))) := rfl

/-- Explicit $R$-linear isomorphism $\mathrm{im}(E_{c, i}) \simeq_R R$ sending $E_{c, i}(z)$ to
$\pi_*(\eta_{c, i} \cdot z)$. -/
@[expose] noncomputable def hornerProjectorRangeEquiv [NeZero r] (c : Fin r → R) (i : Fin r) :
    LinearMap.range (hornerProjector c i) ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ (range_hornerProjector c i)).trans (tautologicalPowSpanEquiv c i).symm

/-- Forward evaluation of `hornerProjectorRangeEquiv`. -/
@[simp, grind =] lemma hornerProjectorRangeEquiv_apply [NeZero r] (c : Fin r → R) (i : Fin r)
    (x : LinearMap.range (hornerProjector c i)) : hornerProjectorRangeEquiv c i x =
      relPushforward c (hornerDualClass c i * (x : AdjoinRoot (grothendieckChernPoly c))) := rfl

/-- Coerced inverse evaluation of `hornerProjectorRangeEquiv`. -/
@[simp, grind =] lemma hornerProjectorRangeEquiv_symm_apply_coe [NeZero r] (c : Fin r → R)
    (i : Fin r) (a : R) :
    ((hornerProjectorRangeEquiv c i).symm a : AdjoinRoot (grothendieckChernPoly c)) =
      a • tautologicalClass c ^ (i : ℕ) := rfl

/-- Each projective-bundle projector $E_{c, i}$ has algebraic $R$-linear trace
$\mathrm{tr}_R(E_{c, i}) = 1$. -/
@[simp, grind =] theorem trace_hornerProjector [NeZero r] (c : Fin r → R) (i : Fin r) :
    LinearMap.trace R (AdjoinRoot (grothendieckChernPoly c)) (hornerProjector c i) = 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (grothendieckBasis c), Matrix.trace,
    Finset.sum_eq_single i]
  · simp [Matrix.diag, LinearMap.toMatrix_apply,
      show (grothendieckBasis c).repr (tautologicalClass c ^ (i : ℕ)) i = 1 from by
        rw [← grothendieckBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]]
  · intro j _ hji
    simp [Matrix.diag, LinearMap.toMatrix_apply,
      relPushforward_hornerDualClass_mul_pow_of_ne c hji.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- The identity endomorphism of $\mathrm{AdjoinRoot}(P_c)$ has algebraic $R$-linear trace
$\mathrm{tr}_R(\mathrm{id}_{A_c}) = r$ over any commutative ring $R$. -/
theorem trace_id_grothendieckChernPoly (c : Fin r → R) :
    LinearMap.trace R (AdjoinRoot (grothendieckChernPoly c)) LinearMap.id = (r : R) := by
  rcases eq_or_ne r 0 with rfl | hr
  · classical rw [LinearMap.trace_eq_matrix_trace R (grothendieckBasis c), Matrix.trace]; simp
  · have : NeZero r := ⟨hr⟩; rw [← sum_hornerProjector_eq_id c, map_sum]; simp

end HornerProjectors

end PaperLib.AlgebraicGeometry.ProjectiveBundle

/-! ### 4. Categorical projective-bundle decomposition and spherical quantum dimensions -/

namespace PaperLib.CategoryTheory

section SphericalProjectiveBundle

variable {M : Type*} [Category* M]

/-- In any spherical pivotal monoidal category, the quantum dimension of a tensor power
`TauCeti.tensorPow L n` equals the $n$-th endomorphism-monoid power of `TauCeti.quantumDim L` in
`End (𝟙_ M)`. -/
@[simp, grind =] theorem quantumDim_tensorPow [MonoidalCategory M] [RigidCategory M]
    [TauCeti.PivotalCategory M] [TauCeti.SphericalCategory M] (L : M) (n : ℕ) :
    TauCeti.quantumDim (TauCeti.tensorPow L n) =
      ((End.of (TauCeti.quantumDim L)) ^ n).asHom := by
  induction n with
  | zero => rw [TauCeti.tensorPow_zero, TauCeti.quantumDim_unit, pow_zero, End.one_asHom]
  | succ n ih =>
    rw [TauCeti.tensorPow_succ, TauCeti.quantumDim_tensor, ih, pow_succ, End.mul_asHom]

namespace IsSplitBiproductDecomp

variable [Preadditive M] {I : Type*} [Fintype I] {B : I → M} {P : M}
  {ψ : ∀ i : I, B i ⟶ P} {φ : ∀ i : I, P ⟶ B i}

/-- Additivity of spherical quantum dimension across any split biproduct system `(ψ, φ)`:
`dim(P) = ∑ i, dim(B_i)`. -/
theorem quantumDim_eq_sum [MonoidalCategory M] [MonoidalPreadditive M] [RigidCategory M]
    [TauCeti.PivotalCategory M] [TauCeti.SphericalCategory M] (h : IsSplitBiproductDecomp ψ φ) :
    TauCeti.quantumDim P = ∑ i : I, TauCeti.quantumDim (B i) := by
  have : HasBiproduct B := h.hasBiproduct
  rw [← TauCeti.quantumDim_congr h.biproductIso, TauCeti.quantumDim_biproduct]

/-- Projective-bundle quantum dimension formula in a spherical pivotal monoidal preadditive
category: if `(ψ, φ)` is a split biproduct system on `P` indexed by `Fin r` whose summands satisfy
`B i ≅ X ⊗ L^{\otimes i}`, then `dim(P) = ∑_{i=0}^{r-1} dim(X) ≫ (dim(L))^i`. -/
theorem quantumDim_eq_sum_of_iso_tensorPow [MonoidalCategory M] [MonoidalPreadditive M]
    [RigidCategory M] [TauCeti.PivotalCategory M] [TauCeti.SphericalCategory M] {r : ℕ}
    {B : Fin r → M} {P : M} {ψ : ∀ i : Fin r, B i ⟶ P} {φ : ∀ i : Fin r, P ⟶ B i}
    (h : IsSplitBiproductDecomp ψ φ) {X L : M}
    (e : ∀ i : Fin r, B i ≅ X ⊗ TauCeti.tensorPow L (i : ℕ)) :
    TauCeti.quantumDim P =
      ∑ i : Fin r, TauCeti.quantumDim X ≫ ((End.of (TauCeti.quantumDim L)) ^ (i : ℕ)).asHom := by
  rw [h.quantumDim_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.quantumDim_congr (e i), TauCeti.quantumDim_tensor, quantumDim_tensorPow]

end IsSplitBiproductDecomp

/-- Universal covariant Yoneda version of the projective-bundle spherical quantum dimension formula:
when `ψ : ∀ i : Fin r, B i ⟶ P` induces a universal covariant Yoneda decomposition and
`B i ≅ X ⊗ L^{\otimes i}`, `dim(P) = ∑_{i=0}^{r-1} dim(X) ≫ (dim(L))^i`. -/
theorem IsCovariantYonedaDecomp.quantumDim_eq_sum_of_iso_tensorPow [Preadditive M]
    [MonoidalCategory M] [MonoidalPreadditive M] [RigidCategory M] [TauCeti.PivotalCategory M]
    [TauCeti.SphericalCategory M] {r : ℕ} {B : Fin r → M} {P : M}
    {ψ : ∀ i : Fin r, B i ⟶ P} (hψ : IsCovariantYonedaDecomp ψ) {X L : M}
    (e : ∀ i : Fin r, B i ≅ X ⊗ TauCeti.tensorPow L (i : ℕ)) :
    TauCeti.quantumDim P =
      ∑ i : Fin r, TauCeti.quantumDim X ≫ ((End.of (TauCeti.quantumDim L)) ^ (i : ℕ)).asHom :=
  hψ.proj_spec.quantumDim_eq_sum_of_iso_tensorPow e

end SphericalProjectiveBundle

end PaperLib.CategoryTheory

/-! ### 5. Twisted Chow-module projective bundle decomposition -/

namespace PaperLib.AlgebraicGeometry.ProjectiveBundle

section TwistedModuleDecomp

open TensorProduct

universe u v

variable {R : Type u} [CommRing R] {r : ℕ}

/-- Leray–Hirsch $i$-th summand inclusion $\psi_i : M \to_R A_c \otimes_R M$ sending
$m \mapsto \xi_c^i \otimes m$. -/
@[expose] noncomputable def lerayHirschIncl (c : Fin r → R) (M : Type*) [AddCommGroup M]
    [Module R M] (i : Fin r) : M →ₗ[R] AdjoinRoot (grothendieckChernPoly c) ⊗[R] M :=
  TensorProduct.mk R (AdjoinRoot (grothendieckChernPoly c)) M (tautologicalClass c ^ (i : ℕ))

/-- Defining formula for `lerayHirschIncl`. -/
lemma lerayHirschIncl_def (c : Fin r → R) (M : Type*) [AddCommGroup M] [Module R M] (i : Fin r) :
    lerayHirschIncl c M i =
      TensorProduct.mk R (AdjoinRoot (grothendieckChernPoly c)) M
        (tautologicalClass c ^ (i : ℕ)) := rfl

/-- Evaluation formula for `lerayHirschIncl`. -/
@[simp, grind =] lemma lerayHirschIncl_apply (c : Fin r → R) {M : Type*} [AddCommGroup M]
    [Module R M] (i : Fin r) (m : M) :
    lerayHirschIncl c M i m = (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R] m := rfl

/-- Horner tensor projection $\varphi_i : A_c \otimes_R M \to_R M$ sending pure tensors
$z \otimes m \mapsto \pi_*(\eta_{c, i} \cdot z) \cdot m$. -/
@[expose] noncomputable def hornerTensorProj [NeZero r] (c : Fin r → R) (M : Type*) [AddCommGroup M]
    [Module R M] (i : Fin r) : AdjoinRoot (grothendieckChernPoly c) ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp
    (LinearMap.rTensor M ((relPushforward c).comp (LinearMap.mulLeft R (hornerDualClass c i))))

/-- Defining formula for `hornerTensorProj`. -/
lemma hornerTensorProj_def [NeZero r] (c : Fin r → R) (M : Type*) [AddCommGroup M] [Module R M]
    (i : Fin r) : hornerTensorProj c M i = (TensorProduct.lid R M).toLinearMap.comp
      (LinearMap.rTensor M
        ((relPushforward c).comp (LinearMap.mulLeft R (hornerDualClass c i)))) := rfl

/-- Evaluation of `hornerTensorProj` on pure tensors. -/
@[simp, grind =] lemma hornerTensorProj_tmul [NeZero r] (c : Fin r → R) {M : Type*}
    [AddCommGroup M] [Module R M] (i : Fin r) (z : AdjoinRoot (grothendieckChernPoly c)) (m : M) :
    hornerTensorProj c M i (z ⊗ₜ[R] m) = relPushforward c (hornerDualClass c i * z) • m := rfl

/-- Kronecker retraction identity $\varphi_i \circ \psi_j = \delta_{i, j}\,\mathrm{id}_M$ on any
$R$-module $M$. -/
theorem hornerTensorProj_comp_lerayHirschIncl [NeZero r] (c : Fin r → R) (M : Type*)
    [AddCommGroup M] [Module R M] (i j : Fin r) :
    (hornerTensorProj c M i).comp (lerayHirschIncl c M j) =
      if i = j then LinearMap.id else 0 := by
  ext m
  rw [LinearMap.comp_apply, lerayHirschIncl_apply, hornerTensorProj_tmul,
    relPushforward_hornerDualClass_mul_pow]
  split_ifs <;> simp

/-- Diagonal retraction identity $\varphi_i \circ \psi_i = \mathrm{id}_M$. -/
@[simp, grind =] lemma hornerTensorProj_comp_lerayHirschIncl_self [NeZero r] (c : Fin r → R)
    (M : Type*) [AddCommGroup M] [Module R M] (i : Fin r) :
    (hornerTensorProj c M i).comp (lerayHirschIncl c M i) = LinearMap.id := by
  rw [hornerTensorProj_comp_lerayHirschIncl, ite_eq_left rfl]

/-- Off-diagonal orthogonality $\varphi_i \circ \psi_j = 0$ for $i \ne j$. -/
@[simp, grind =] lemma hornerTensorProj_comp_lerayHirschIncl_of_ne [NeZero r] (c : Fin r → R)
    (M : Type*) [AddCommGroup M] [Module R M] {i j : Fin r} (hij : i ≠ j) :
    (hornerTensorProj c M i).comp (lerayHirschIncl c M j) = 0 := by
  rw [hornerTensorProj_comp_lerayHirschIncl, ite_eq_right hij]

/-- Each composite $\psi_i \circ \varphi_i$ on $A_c \otimes_R M$ equals the tensored projector
$E_{c, i} \otimes \mathrm{id}_M = \mathrm{rTensor}_M(E_{c, i})$. -/
theorem lerayHirschIncl_comp_hornerTensorProj [NeZero r] (c : Fin r → R) (M : Type*)
    [AddCommGroup M] [Module R M] (i : Fin r) :
    (lerayHirschIncl c M i).comp (hornerTensorProj c M i) =
      LinearMap.rTensor M (hornerProjector c i) := by
  apply TensorProduct.ext'; intro z m
  rw [LinearMap.comp_apply, hornerTensorProj_tmul, lerayHirschIncl_apply,
    LinearMap.rTensor_tmul, hornerProjector_apply, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

/-- Completeness $\sum_{i=0}^{r-1} \psi_i \circ \varphi_i = \mathrm{id}_{A_c \otimes_R M}$. -/
theorem sum_lerayHirschIncl_comp_hornerTensorProj [NeZero r] (c : Fin r → R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    ∑ i : Fin r, (lerayHirschIncl c M i).comp (hornerTensorProj c M i) = LinearMap.id := by
  simp_rw [lerayHirschIncl_comp_hornerTensorProj]
  apply TensorProduct.ext'; intro z m
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  calc
    ∑ i : Fin r, LinearMap.rTensor M (hornerProjector c i) (z ⊗ₜ[R] m)
      = (∑ i : Fin r, hornerProjector c i z) ⊗ₜ[R] m := by
          simp_rw [LinearMap.rTensor_tmul]
          exact (TensorProduct.sum_tmul _ _ m).symm
    _ = z ⊗ₜ[R] m := by
          have h := LinearMap.congr_fun (sum_hornerProjector_eq_id c) z
          rw [LinearMap.sum_apply, LinearMap.id_apply] at h; rw [h]

/-- In `ModuleCat R`, the Leray–Hirsch inclusions and Horner tensor projections form a split
biproduct system (`PaperLib.CategoryTheory.IsSplitBiproductDecomp`) on $A_c \otimes_R M$. -/
theorem isSplitBiproductDecomp_lerayHirsch [NeZero r] (c : Fin r → R) (M : Type (max u v))
    [AddCommGroup M] [Module R M] :
    IsSplitBiproductDecomp
      (fun i : Fin r ↦ ModuleCat.ofHom (lerayHirschIncl c M i))
      (fun i : Fin r ↦ ModuleCat.ofHom (hornerTensorProj c M i)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [← ModuleCat.ofHom_comp, hornerTensorProj_comp_lerayHirschIncl_self, ModuleCat.ofHom_id]
  · rw [← ModuleCat.ofHom_comp, hornerTensorProj_comp_lerayHirschIncl_of_ne c M hij.symm,
      ModuleCat.ofHom_zero]
  · apply ModuleCat.hom_ext
    have hsum := sum_lerayHirschIncl_comp_hornerTensorProj c M
    apply TensorProduct.ext'; intro z m
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hsum (z ⊗ₜ[R] m)

/-- The tensored Horner projectors $E_{c, i} \otimes \mathrm{id}_M$ form a complete mutually
orthogonal projector family on $A_c \otimes_R M$ in `ModuleCat R`. -/
theorem isCompleteOrthogonalProjectors_horner_rTensor [NeZero r] (c : Fin r → R)
    (M : Type (max u v)) [AddCommGroup M] [Module R M] :
    IsCompleteOrthogonalProjectors
      (fun i : Fin r ↦ ModuleCat.ofHom (LinearMap.rTensor M (hornerProjector c i))) := by
  convert (isSplitBiproductDecomp_lerayHirsch c M).isCompleteOrthogonalProjectors using 1
  funext i
  rw [← ModuleCat.ofHom_comp, lerayHirschIncl_comp_hornerTensorProj]

/-- Untwisted projective-space specialization ($c = 0$) of `hornerTensorProj` on pure tensors:
$\varphi_i(z \otimes m) = \pi_*(\xi_0^{r - 1 - i} \cdot z) \cdot m$. -/
@[grind =] theorem hornerTensorProj_zero_tmul [NeZero r] {M : Type*} [AddCommGroup M]
    [Module R M] (i : Fin r) (z : AdjoinRoot (grothendieckChernPoly (0 : Fin r → R))) (m : M) :
    hornerTensorProj (0 : Fin r → R) M i (z ⊗ₜ[R] m) =
      relPushforward (0 : Fin r → R)
        (tautologicalClass (0 : Fin r → R) ^ (r - 1 - (i : ℕ)) * z) • m := by
  rw [hornerTensorProj_tmul, hornerDualClass_zero]

end TwistedModuleDecomp

section ChowGroupDecomp

open TensorProduct TauCeti.AlgebraicGeometry.Chow

universe u

variable {r : ℕ}

/-- Scheme-grounded Leray–Hirsch inclusion
$\psi_i : \mathrm{CH}_k(X) \to_{\mathbb{Z}} A_c \otimes_{\mathbb{Z}} \mathrm{CH}_k(X)$ on the
dimension-$k$ Chow group of any locally Noetherian scheme $X$. -/
@[expose] noncomputable def chowLerayHirschIncl (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ)
    (c : Fin r → ℤ) (i : Fin r) :
    ChowGroup X k →ₗ[ℤ] AdjoinRoot (grothendieckChernPoly c) ⊗[ℤ] ChowGroup X k :=
  lerayHirschIncl c (ChowGroup X k) i

/-- Defining formula for `chowLerayHirschIncl`. -/
lemma chowLerayHirschIncl_def (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ) (c : Fin r → ℤ)
    (i : Fin r) : chowLerayHirschIncl X k c i = lerayHirschIncl c (ChowGroup X k) i := rfl

/-- Evaluation formula for `chowLerayHirschIncl`. -/
@[simp, grind =] lemma chowLerayHirschIncl_apply (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ)
    (c : Fin r → ℤ) (i : Fin r) (γ : ChowGroup X k) :
    chowLerayHirschIncl X k c i γ = (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[ℤ] γ := rfl

/-- Scheme-grounded Horner Chow projection
$\varphi_i : A_c \otimes_{\mathbb{Z}} \mathrm{CH}_k(X) \to_{\mathbb{Z}} \mathrm{CH}_k(X)$ on the
dimension-$k$ Chow group of any locally Noetherian scheme $X$. -/
@[expose] noncomputable def chowHornerTensorProj [NeZero r] (X : Scheme.{u}) [IsLocallyNoetherian X]
    (k : ℤ) (c : Fin r → ℤ) (i : Fin r) :
    AdjoinRoot (grothendieckChernPoly c) ⊗[ℤ] ChowGroup X k →ₗ[ℤ] ChowGroup X k :=
  hornerTensorProj c (ChowGroup X k) i

/-- Defining formula for `chowHornerTensorProj`. -/
lemma chowHornerTensorProj_def [NeZero r] (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ)
    (c : Fin r → ℤ) (i : Fin r) :
    chowHornerTensorProj X k c i = hornerTensorProj c (ChowGroup X k) i := rfl

/-- Evaluation of `chowHornerTensorProj` on pure tensors. -/
@[simp, grind =] lemma chowHornerTensorProj_tmul [NeZero r] (X : Scheme.{u})
    [IsLocallyNoetherian X] (k : ℤ) (c : Fin r → ℤ) (i : Fin r)
    (z : AdjoinRoot (grothendieckChernPoly c)) (γ : ChowGroup X k) :
    chowHornerTensorProj X k c i (z ⊗ₜ[ℤ] γ) =
      relPushforward c (hornerDualClass c i * z) • γ := rfl

/-- On any locally Noetherian scheme $X$, `chowLerayHirschIncl` and `chowHornerTensorProj` form a
split biproduct system on $A_c \otimes_{\mathbb{Z}} \mathrm{CH}_k(X)$ in `ModuleCat.{u} ℤ`. -/
theorem isSplitBiproductDecomp_chowLerayHirsch [NeZero r] (X : Scheme.{u})
    [IsLocallyNoetherian X] (k : ℤ) (c : Fin r → ℤ) :
    IsSplitBiproductDecomp
      (fun i : Fin r ↦ ModuleCat.ofHom (chowLerayHirschIncl X k c i))
      (fun i : Fin r ↦ ModuleCat.ofHom (chowHornerTensorProj X k c i)) :=
  isSplitBiproductDecomp_lerayHirsch.{0, u} c (ChowGroup X k)

/-- Complete mutually orthogonal Horner projectors on $A_c \otimes_{\mathbb{Z}} \mathrm{CH}_k(X)$
in `ModuleCat.{u} ℤ` for any locally Noetherian scheme $X$. -/
theorem isCompleteOrthogonalProjectors_chowHorner [NeZero r] (X : Scheme.{u})
    [IsLocallyNoetherian X] (k : ℤ) (c : Fin r → ℤ) :
    IsCompleteOrthogonalProjectors
      (fun i : Fin r ↦
        ModuleCat.ofHom (LinearMap.rTensor (ChowGroup X k) (hornerProjector c i))) :=
  isCompleteOrthogonalProjectors_horner_rTensor.{0, u} c (ChowGroup X k)

end ChowGroupDecomp

/-! ### 6. Rank-two formulas and domain-authentic twisted witnesses -/

section RankTwoAndWitnesses

open Polynomial TensorProduct TauCeti.AlgebraicGeometry.Chow

/-- In rank two ($r = 2$) over any commutative ring $R$, the zeroth Horner dual class is
$\eta_{(c_0, c_1), 0} = \xi_c - c_0$. -/
theorem hornerDualClass_fin_two_zero {R : Type*} [CommRing R] (c : Fin 2 → R) :
    hornerDualClass c 0 =
      tautologicalClass c - c 0 • (1 : AdjoinRoot (grothendieckChernPoly c)) := by
  have hfilter : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  rw [hornerDualClass_eq, hfilter, Finset.sum_singleton]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero, chernPolyCoeff_apply]
  have hrev : (1 : Fin 2).rev = 0 := by decide
  rw [hrev, neg_one_mul, neg_smul, sub_eq_add_neg]

/-- In rank two ($r = 2$) over any commutative ring $R$, the first Horner dual class is
$\eta_{(c_0, c_1), 1} = 1$. -/
@[simp, grind =] theorem hornerDualClass_fin_two_one {R : Type*} [CommRing R] (c : Fin 2 → R) :
    hornerDualClass c 1 = 1 :=
  hornerDualClass_last c (by decide : 1 ≤ 2)

/-- Concrete rank-two integral Chern class family $c = (3, 2) \in \mathbb{Z}^2$ with nonzero first
and second Chern classes. -/
@[expose] def intTwistedRankTwoChern : Fin 2 → ℤ := ![3, 2]

/-- Defining formula for `intTwistedRankTwoChern`. -/
lemma intTwistedRankTwoChern_def : intTwistedRankTwoChern = ![3, 2] := rfl

/-- First Chern class entry `intTwistedRankTwoChern 0 = 3`. -/
@[simp, grind =] lemma intTwistedRankTwoChern_zero : intTwistedRankTwoChern 0 = 3 := rfl

/-- Second Chern class entry `intTwistedRankTwoChern 1 = 2`. -/
@[simp, grind =] lemma intTwistedRankTwoChern_one : intTwistedRankTwoChern 1 = 2 := rfl

/-- Explicit zeroth Horner dual class $\eta_{(3, 2), 0} = \xi_{(3, 2)} - 3$ over $\mathbb{Z}$. -/
theorem hornerDualClass_intTwistedRankTwoChern_zero :
    hornerDualClass intTwistedRankTwoChern 0 = tautologicalClass intTwistedRankTwoChern - 3 := by
  rw [hornerDualClass_fin_two_zero, intTwistedRankTwoChern_zero, zsmul_one]; rfl

/-- Explicit first Horner dual class $\eta_{(3, 2), 1} = 1$ over $\mathbb{Z}$. -/
@[grind =] theorem hornerDualClass_intTwistedRankTwoChern_one :
    hornerDualClass intTwistedRankTwoChern 1 = 1 :=
  hornerDualClass_fin_two_one intTwistedRankTwoChern

/-- Separation from untwisted projective space $\mathbb{P}^1$: for $c = (3, 2) \in \mathbb{Z}^2$,
$\eta_{c, 0} = \xi_c - 3 \ne \xi_c$ since $\pi_*(\eta_{c, 0} \cdot \xi_c) = 0$ and
$\pi_*(\xi_c^2) = 3$. -/
theorem hornerDualClass_intTwistedChern_zero_ne :
    hornerDualClass intTwistedRankTwoChern 0 ≠ tautologicalClass intTwistedRankTwoChern := by
  intro h
  have hpush := congr_arg
    (fun u ↦ relPushforward intTwistedRankTwoChern (u * tautologicalClass intTwistedRankTwoChern)) h
  have h0 := relPushforward_hornerDualClass_mul_pow_of_ne intTwistedRankTwoChern
    (i := 0) (j := 1) (by decide)
  simp only [Fin.val_one, pow_one] at h0
  rw [h0, ← sq, relPushforward_tautologicalClass_sq_fin_two, intTwistedRankTwoChern_zero] at hpush
  omega

/-- Non-vacuity and twist-sensitivity witness on $\mathrm{CH}_0(\mathrm{Spec}(\mathbb{Q}))$:
the carrier $A_{(3, 2)} \otimes_{\mathbb{Z}} \mathrm{CH}_0(\mathrm{Spec}(\mathbb{Q}))$ is
`Nontrivial`, `(chowLerayHirschIncl, chowHornerTensorProj)` is a split biproduct system on it, and
the zeroth Horner Chow projection on $\xi \otimes [\mathrm{Spec}(\mathbb{Q})]$ vanishes whereas
naive untwisted $\xi$-multiplication pushforward yields $3\,[\mathrm{Spec}(\mathbb{Q})] \ne 0$. -/
theorem specRatTwistedChowZeroNeUntwisted :
    Nontrivial (AdjoinRoot (grothendieckChernPoly intTwistedRankTwoChern) ⊗[ℤ]
        ChowGroup (Spec (.of ℚ)) 0) ∧
      IsSplitBiproductDecomp
        (fun i : Fin 2 ↦
          ModuleCat.ofHom (chowLerayHirschIncl (Spec (.of ℚ)) 0 intTwistedRankTwoChern i))
        (fun i : Fin 2 ↦
          ModuleCat.ofHom (chowHornerTensorProj (Spec (.of ℚ)) 0 intTwistedRankTwoChern i)) ∧
      ∃ γ : ChowGroup (Spec (.of ℚ)) 0,
        chowHornerTensorProj (Spec (.of ℚ)) 0 intTwistedRankTwoChern 0
            (tautologicalClass intTwistedRankTwoChern ⊗ₜ[ℤ] γ) = 0 ∧
          relPushforward intTwistedRankTwoChern
            (tautologicalClass intTwistedRankTwoChern *
              tautologicalClass intTwistedRankTwoChern) • γ ≠ 0 := by
  have hNontriv : Nontrivial (AdjoinRoot (grothendieckChernPoly intTwistedRankTwoChern) ⊗[ℤ]
      ChowGroup (Spec (.of ℚ)) 0) :=
    have : Nontrivial (Fin 2 → ChowGroup (Spec (.of ℚ)) 0) :=
      nontrivial_pi_chowGroup_zero_of_unique (Spec (.of ℚ))
    (chowLerayHirschEquiv (Spec (.of ℚ)) 0 intTwistedRankTwoChern).symm.toEquiv.nontrivial
  refine ⟨hNontriv,
    isSplitBiproductDecomp_chowLerayHirsch (Spec (.of ℚ)) 0 intTwistedRankTwoChern, ?_⟩
  let γ₀ : ChowGroup (Spec (.of ℚ)) 0 := (ChowGroup.equivIntOfUnique (Spec (.of ℚ))).symm 1
  refine ⟨γ₀, ?_, ?_⟩
  · rw [chowHornerTensorProj_tmul]
    have h0 := relPushforward_hornerDualClass_mul_pow_of_ne intTwistedRankTwoChern
      (i := 0) (j := 1) (by decide)
    simp only [Fin.val_one, pow_one] at h0
    rw [h0, zero_smul]
  · rw [← sq, relPushforward_tautologicalClass_sq_fin_two, intTwistedRankTwoChern_zero]
    intro hzero
    have heval := congr_arg (ChowGroup.equivIntOfUnique (Spec (.of ℚ))) hzero
    rw [map_zsmul, map_zero, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one] at heval; omega

/-- Negative witness on the nontrivial twisted Grothendieck algebra `A_{(3, 2)}`: replacing the
Horner dual classes $\eta_{c, i}$ by the naive untwisted monomials $\xi_c^{1 - i}$ fails
`IsCompleteOrthogonalProjectors` because the resulting operators are not mutually orthogonal. -/
theorem not_isCompleteOrthogonalProjectors_untwisted_intTwistedRankTwoChern :
    Nontrivial (AdjoinRoot (grothendieckChernPoly intTwistedRankTwoChern)) ∧
      ¬ IsCompleteOrthogonalProjectors (fun i : Fin 2 ↦
        ModuleCat.ofHom (LinearMap.smulRight
          ((relPushforward intTwistedRankTwoChern).comp
            (LinearMap.mulLeft ℤ (tautologicalClass intTwistedRankTwoChern ^ (1 - (i : ℕ)))))
          (tautologicalClass intTwistedRankTwoChern ^ (i : ℕ)))) := by
  refine ⟨(grothendieckCoordEquiv intTwistedRankTwoChern).toEquiv.nontrivial, fun hp ↦ ?_⟩
  have horth := hp.comp_of_ne (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide)
  have heval := congr_arg
    (fun f : ModuleCat.of ℤ (AdjoinRoot (grothendieckChernPoly intTwistedRankTwoChern)) ⟶
        ModuleCat.of ℤ (AdjoinRoot (grothendieckChernPoly intTwistedRankTwoChern)) ↦
      grothendieckCoordEquiv intTwistedRankTwoChern
        (f.hom (tautologicalClass intTwistedRankTwoChern)) 0)
    horth
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.smulRight_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, Fin.val_one,
    Fin.val_zero, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, one_mul,
    relPushforward_tautologicalClass_fin_two, one_smul, ← sq,
    relPushforward_tautologicalClass_sq_fin_two, intTwistedRankTwoChern_zero, map_zsmul, map_zero,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
  have h1 : grothendieckCoordEquiv intTwistedRankTwoChern 1 0 = 1 := by
    simpa using grothendieckCoordEquiv_tautologicalClass_pow intTwistedRankTwoChern 0 0
  rw [h1, mul_one] at heval
  omega

end RankTwoAndWitnesses

end PaperLib.AlgebraicGeometry.ProjectiveBundle
