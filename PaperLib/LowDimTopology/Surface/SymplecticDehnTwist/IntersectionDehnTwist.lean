module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.GroupTheory.SurfaceGroup.Abelianization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection

import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Intersection Form and Algebraic Dehn Twists in $\mathrm{Sp}_{2g}(\mathbb{Z})$

This module develops the standard rank-$2g$ unimodular symplectic homology lattice
$(H_1(\Sigma_g; \mathbb{Z}), \omega)$, algebraic Dehn-twist transvections $T_a$, and the
Humphries--Lickorish $2g + 1$ generator theorem for $\mathrm{Sp}_{2g}(\mathbb{Z})$ under
standard Lean axioms:

1. **Unimodular symplectic intersection pairing**:
   - `sympIntersectionForm g` and `sympIntersectionAlt g` define the standard alternating
     bilinear pairing $\omega(x, y) = (J_{\mathrm{fin}}(g, \mathbb{Z}) *ᵥ x) \cdot y$ on
     $\mathbb{Z}^{2g}$, together with `surfaceHomologyIntersectionForm g` on
     `Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0))` via
     `surfaceHomologyAddEquiv g` (transported from
     `TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv g`).
   - Symplectic basis identities on `meridianClass g i` ($a_i$) and `longitudeClass g j` ($b_j$),
     nondegeneracy, unimodular dual representation, and primitivity `IsPrimitiveClass g a`.
2. **Algebraic Dehn-twist transvections**:
   - `algebraicDehnTwist a` ($T_a \in \mathrm{Sp}_{2g}(\mathbb{Z})$), `algebraicDehnTwistSp a`
     (in `Matrix.symplecticGroup (Fin g) ℤ`), and `algebraicDehnTwistEquiv a`.
   - Action $T_a(x) = x + \omega(x, a) a$, preservation of $\omega$, sign invariance $T_{-a} = T_a$,
     inverse and integer power laws, conjugation $f T_a f^{-1} = T_{f(a)}$, commutativity
     characterization $T_a T_b = T_b T_a \iff \omega(a, b) = 0$, and the Artin braid relation
     $T_a T_b T_a = T_b T_a T_b$ whenever $|\omega(a, b)| = 1$.
3. **Humphries--Lickorish $2g + 1$ curves and generation of $\mathrm{Sp}_{2g}(\mathbb{Z})$**:
   - `HumphriesCurveIndex g` (of cardinality $2g + 1$ for $g \ge 2$) and
     `humphriesHomologyClass g`, with primitivity, injectivity, and $E_{2g}$ intersection graph
     braid/commutativity relations.
   - Surjective generation of `TauCeti.GLSymplecticFin g ℤ` and
     `Matrix.symplecticGroup (Fin g) ℤ`, together with the surjectivity criterion for symplectic
     representations, packaged in `dehnTwists_braidRelation_generateSp2g` along with explicit
     witnesses for $g = 1, 2, 3$.

## References

* B. Farb, D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2011),
  ISBN 978-1-4008-3904-9, doi:10.1515/9781400839049.
* S. P. Humphries, *Generators for the mapping class group*, Topology of Low-Dimensional
  Manifolds, Lecture Notes in Mathematics, Springer Berlin Heidelberg (1979), 44–47,
  doi:10.1007/bfb0063188.
* W. B. R. Lickorish, *A finite set of generators for the homeotopy group of a 2-manifold*,
  Math. Proc. Cambridge Philos. Soc. 60 (1964), no. 4, 769–778, doi:10.1017/s030500410003824x.
-/

public section

open Matrix Finset

namespace PaperLib.LowDimTopology.Surface

/-! ### 1. Unimodular Symplectic Homology Lattice $(H_1(\Sigma_g; \mathbb{Z}), \omega)$ -/

/-- The standard symplectic intersection form $\omega(x, y) = (J_g x) \cdot y$ on
$\mathbb{Z}^{2g}$. -/
@[expose]
def sympIntersectionForm (g : ℕ) : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ where
  toFun x :=
    { toFun := fun y ↦ (TauCeti.JFin g ℤ *ᵥ x) ⬝ᵥ y
      map_add' := fun y₁ y₂ ↦ dotProduct_add _ y₁ y₂
      map_smul' := fun c y ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mulVec_add, add_dotProduct]
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, mulVec_smul, smul_dotProduct]

/-- Evaluation of `sympIntersectionForm g` on two vectors. -/
theorem sympIntersectionForm_apply (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympIntersectionForm g x y = (TauCeti.JFin g ℤ *ᵥ x) ⬝ᵥ y := rfl

/-- Alternative dot-product expression $\omega(x, y) = -(x \cdot (J_g y))$. -/
theorem sympIntersectionForm_eq_neg_dotProduct_mulVec (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympIntersectionForm g x y = -(x ⬝ᵥ (TauCeti.JFin g ℤ *ᵥ y)) := by
  rw [sympIntersectionForm_apply, dotProduct_comm (TauCeti.JFin g ℤ *ᵥ x) y]
  exact TauCeti.dotProduct_JFin_mulVec_eq_neg x y

/-- Alternating property $\omega(x, x) = 0$. -/
@[simp]
theorem sympIntersectionForm_self (g : ℕ) (x : Fin (g + g) → ℤ) :
    sympIntersectionForm g x x = 0 := by
  rw [sympIntersectionForm_eq_neg_dotProduct_mulVec, TauCeti.dotProduct_JFin_mulVec_self, neg_zero]

/-- Skew-symmetry $\omega(x, y) = -\omega(y, x)$. -/
theorem sympIntersectionForm_skew (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympIntersectionForm g x y = -sympIntersectionForm g y x := by
  rw [sympIntersectionForm_eq_neg_dotProduct_mulVec, sympIntersectionForm_eq_neg_dotProduct_mulVec,
    TauCeti.dotProduct_JFin_mulVec_eq_neg y x, neg_neg]

/-- The standard symplectic intersection form packaged as an `AlternatingMap`. -/
@[expose]
def sympIntersectionAlt (g : ℕ) : (Fin (g + g) → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ where
  toFun v := sympIntersectionForm g (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' := by
    intro _ v i c x
    obtain rfl : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> dsimp
    · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [map_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> dsimp at h hij ⊢
    · exact absurd rfl hij
    · rw [h]; exact sympIntersectionForm_self g _
    · rw [← h]; exact sympIntersectionForm_self g _
    · exact absurd rfl hij

/-- Evaluation of `sympIntersectionAlt g` on a pair of vectors. -/
@[simp]
theorem sympIntersectionAlt_apply (g : ℕ) (v : Fin 2 → (Fin (g + g) → ℤ)) :
    sympIntersectionAlt g v = sympIntersectionForm g (v 0) (v 1) := rfl

/-- The $i$-th standard meridian homology class $a_i \in \mathbb{Z}^{2g}$. -/
@[expose]
def meridianClass (g : ℕ) (i : Fin g) : Fin (g + g) → ℤ :=
  Pi.single (finSumFinEquiv (Sum.inl i)) 1

/-- The $i$-th standard longitude homology class $b_i \in \mathbb{Z}^{2g}$. -/
@[expose]
def longitudeClass (g : ℕ) (i : Fin g) : Fin (g + g) → ℤ :=
  Pi.single (finSumFinEquiv (Sum.inr i)) 1

/-- Definitional unfolding of `meridianClass`. -/
theorem meridianClass_def (g : ℕ) (i : Fin g) :
    meridianClass g i = Pi.single (finSumFinEquiv (Sum.inl i)) 1 := rfl

/-- Definitional unfolding of `longitudeClass`. -/
theorem longitudeClass_def (g : ℕ) (i : Fin g) :
    longitudeClass g i = Pi.single (finSumFinEquiv (Sum.inr i)) 1 := rfl

private lemma jfin_mulVec_meridian (g : ℕ) (i : Fin g) :
    TauCeti.JFin g ℤ *ᵥ meridianClass g i = longitudeClass g i := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rw [meridianClass, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
    TauCeti.JFin_eq_submatrix, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    longitudeClass, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  cases s <;> simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

private lemma jfin_mulVec_longitude (g : ℕ) (i : Fin g) :
    TauCeti.JFin g ℤ *ᵥ longitudeClass g i = -meridianClass g i := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rw [longitudeClass, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
    TauCeti.JFin_eq_submatrix, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    meridianClass, Pi.neg_apply, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  cases s <;> simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

/-- Canonical symplectic pairing $\omega(a_i, b_j) = \delta_{ij}$. -/
@[simp]
theorem sympIntersectionForm_meridian_longitude (g : ℕ) (i j : Fin g) :
    sympIntersectionForm g (meridianClass g i) (longitudeClass g j) = if i = j then 1 else 0 := by
  rw [sympIntersectionForm_apply, jfin_mulVec_meridian, longitudeClass, longitudeClass,
    dotProduct_single, mul_one, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, eq_comm]

/-- Skew symplectic pairing $\omega(b_i, a_j) = -\delta_{ij}$. -/
@[simp]
theorem sympIntersectionForm_longitude_meridian (g : ℕ) (i j : Fin g) :
    sympIntersectionForm g (longitudeClass g i) (meridianClass g j) = if i = j then -1 else 0 := by
  rw [sympIntersectionForm_skew, sympIntersectionForm_meridian_longitude]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact neg_zero

/-- Meridians are pairwise Lagrangian: $\omega(a_i, a_j) = 0$. -/
@[simp]
theorem sympIntersectionForm_meridian_meridian (g : ℕ) (i j : Fin g) :
    sympIntersectionForm g (meridianClass g i) (meridianClass g j) = 0 := by
  rw [sympIntersectionForm_apply, jfin_mulVec_meridian, longitudeClass, meridianClass,
    dotProduct_single, mul_one, Pi.single_apply, ite_eq_right_iff]
  intro h
  exact absurd (finSumFinEquiv.injective h) Sum.inl_ne_inr

/-- Longitudes are pairwise Lagrangian: $\omega(b_i, b_j) = 0$. -/
@[simp]
theorem sympIntersectionForm_longitude_longitude (g : ℕ) (i j : Fin g) :
    sympIntersectionForm g (longitudeClass g i) (longitudeClass g j) = 0 := by
  rw [sympIntersectionForm_apply, jfin_mulVec_longitude, neg_dotProduct, meridianClass,
    longitudeClass, dotProduct_single, mul_one, Pi.single_apply, neg_eq_zero, ite_eq_right_iff]
  intro h
  exact absurd (finSumFinEquiv.injective h).symm Sum.inl_ne_inr

/-- Nondegeneracy of $\omega$: if $\omega(x, y) = 0$ for all $y$, then $x = 0$. -/
theorem sympIntersectionForm_nondegenerate (g : ℕ) {x : Fin (g + g) → ℤ}
    (hx : ∀ y, sympIntersectionForm g x y = 0) : x = 0 := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rcases s with i | i
  · have h := hx (longitudeClass g i)
    rw [sympIntersectionForm_eq_neg_dotProduct_mulVec, jfin_mulVec_longitude, dotProduct_neg,
      neg_neg, meridianClass, dotProduct_single, mul_one] at h
    exact h
  · have h := hx (meridianClass g i)
    rw [sympIntersectionForm_eq_neg_dotProduct_mulVec, jfin_mulVec_meridian, longitudeClass,
      dotProduct_single, mul_one, neg_eq_zero] at h
    exact h

private lemma sympIntersectionForm_dual_witness (g : ℕ) (φ : (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ)
    (x : Fin (g + g) → ℤ) :
    sympIntersectionForm g x (TauCeti.JFin g ℤ *ᵥ fun k ↦ φ (Pi.single k 1)) = φ x := by
  rw [sympIntersectionForm_eq_neg_dotProduct_mulVec, mulVec_mulVec, TauCeti.JFin_mul_self,
    neg_mulVec, one_mulVec, dotProduct_neg, neg_neg]
  have hx : x = ∑ k : Fin (g + g), x k • Pi.single k (1 : ℤ) := by
    ext j; simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]

/-- Unimodularity of $\omega$: every linear functional $\varphi : \mathbb{Z}^{2g} \to \mathbb{Z}$
is represented by a unique vector $y \in \mathbb{Z}^{2g}$ via $\omega(\cdot, y)$. -/
theorem sympIntersectionForm_dual_exists (g : ℕ) (φ : (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ) :
    ∃! y : Fin (g + g) → ℤ, ∀ x, sympIntersectionForm g x y = φ x := by
  refine ⟨TauCeti.JFin g ℤ *ᵥ fun k ↦ φ (Pi.single k 1),
    sympIntersectionForm_dual_witness g φ, fun y hy ↦ ?_⟩
  rw [← sub_eq_zero]
  apply sympIntersectionForm_nondegenerate g
  intro x
  rw [map_sub, LinearMap.sub_apply, sympIntersectionForm_skew g y x,
    sympIntersectionForm_skew g (TauCeti.JFin g ℤ *ᵥ fun k ↦ φ (Pi.single k 1)) x,
    hy x, sympIntersectionForm_dual_witness g φ x, sub_self]

/-- A homology class $a \in \mathbb{Z}^{2g}$ is **primitive** if it pairs to $1$ with some
integral class $y \in \mathbb{Z}^{2g}$ under $\omega$. -/
@[expose]
def IsPrimitiveClass (g : ℕ) (a : Fin (g + g) → ℤ) : Prop :=
  ∃ y : Fin (g + g) → ℤ, sympIntersectionForm g y a = 1

/-- Definitional unfolding of `IsPrimitiveClass`. -/
theorem isPrimitiveClass_iff (g : ℕ) (a : Fin (g + g) → ℤ) :
    IsPrimitiveClass g a ↔ ∃ y : Fin (g + g) → ℤ, sympIntersectionForm g y a = 1 := Iff.rfl

/-- Primitivity is equivalent to pairing to $1$ on the right: $\exists y, \omega(a, y) = 1$. -/
theorem isPrimitiveClass_iff_exists_right (g : ℕ) (a : Fin (g + g) → ℤ) :
    IsPrimitiveClass g a ↔ ∃ y : Fin (g + g) → ℤ, sympIntersectionForm g a y = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    rw [map_neg, sympIntersectionForm_skew, hy, neg_neg]
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    rw [map_neg, LinearMap.neg_apply, sympIntersectionForm_skew, hy, neg_neg]

/-- A primitive homology class is nonzero. -/
theorem IsPrimitiveClass.ne_zero {g : ℕ} {a : Fin (g + g) → ℤ} (ha : IsPrimitiveClass g a) :
    a ≠ 0 := by
  rintro rfl
  rcases ha with ⟨y, hy⟩
  simp at hy

/-- Negation preserves primitivity. -/
theorem IsPrimitiveClass.neg {g : ℕ} {a : Fin (g + g) → ℤ} (ha : IsPrimitiveClass g a) :
    IsPrimitiveClass g (-a) := by
  rcases ha with ⟨y, hy⟩
  exact ⟨-y, by simp [hy]⟩

/-- Every standard meridian class $a_i$ is primitive. -/
theorem isPrimitiveClass_meridian (g : ℕ) (i : Fin g) :
    IsPrimitiveClass g (meridianClass g i) :=
  ⟨-longitudeClass g i, by simp⟩

/-- Every standard longitude class $b_i$ is primitive. -/
theorem isPrimitiveClass_longitude (g : ℕ) (i : Fin g) :
    IsPrimitiveClass g (longitudeClass g i) :=
  ⟨meridianClass g i, by simp⟩

/-- The difference $a_i - a_j$ of two distinct meridians is primitive. -/
theorem isPrimitiveClass_meridian_sub {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    IsPrimitiveClass g (meridianClass g i - meridianClass g j) := by
  refine ⟨-longitudeClass g i, ?_⟩
  simp [hij]

/-- Canonical additive abelianization isomorphism
$H_1(S^+(g, 0); \mathbb{Z}) = \mathrm{Additive}(S^+(g, 0)^{\mathrm{ab}}) \simeq^+ \mathbb{Z}^{2g}$
sending $[a_i] \mapsto a_i$ and $[b_i] \mapsto b_i$. -/
@[expose]
def surfaceHomologyAddEquiv (g : ℕ) :
    Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0)) ≃+
      (Fin (g + g) → ℤ) where
  toFun x :=
    (TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv g x.toMul).toAdd ∘
      finSumFinEquiv.symm
  invFun v :=
    Additive.ofMul
      ((TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv g).symm
        (Multiplicative.ofAdd (v ∘ finSumFinEquiv)))
  left_inv x := by
    apply Additive.toMul.injective
    apply (TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv g).injective
    apply Multiplicative.toAdd.injective
    ext s
    simp
  right_inv v := by
    ext k
    simp
  map_add' x y := by
    ext k
    simp

/-- Evaluation of `surfaceHomologyAddEquiv g` on the meridian homology class $[a_i]$. -/
@[simp]
theorem surfaceHomologyAddEquiv_ofMul_of_a (g : ℕ) (i : Fin g) :
    surfaceHomologyAddEquiv g
      (Additive.ofMul (Group.Abelianization.of (TauCeti.SurfaceGroup.Orientable.a g 0 i))) =
      meridianClass g i := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  change ((TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv g
    (Group.Abelianization.of (TauCeti.SurfaceGroup.Orientable.a g 0 i))).toAdd
      (finSumFinEquiv.symm (finSumFinEquiv s))) = meridianClass g i (finSumFinEquiv s)
  simp only [Equiv.symm_apply_apply,
    TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv_of_a, toAdd_ofAdd, meridianClass,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Evaluation of `surfaceHomologyAddEquiv g` on the longitude homology class $[b_i]$. -/
@[simp]
theorem surfaceHomologyAddEquiv_ofMul_of_b (g : ℕ) (i : Fin g) :
    surfaceHomologyAddEquiv g
      (Additive.ofMul (Group.Abelianization.of (TauCeti.SurfaceGroup.Orientable.b g 0 i))) =
      longitudeClass g i := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  change ((TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv g
    (Group.Abelianization.of (TauCeti.SurfaceGroup.Orientable.b g 0 i))).toAdd
      (finSumFinEquiv.symm (finSumFinEquiv s))) = longitudeClass g i (finSumFinEquiv s)
  simp only [Equiv.symm_apply_apply,
    TauCeti.SurfaceGroup.Orientable.closedAbelianizationEquiv_of_b, toAdd_ofAdd, longitudeClass,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The transported symplectic intersection form on the first homology group
$H_1(\Sigma_g; \mathbb{Z}) \simeq \mathrm{Additive}(S^+(g, 0)^{\mathrm{ab}})$ of the closed
orientable surface group of genus $g$. -/
@[expose]
def surfaceHomologyIntersectionForm (g : ℕ) :
    Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0)) →ₗ[ℤ]
      Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0)) →ₗ[ℤ] ℤ :=
  let e := (surfaceHomologyAddEquiv g).toAddMonoidHom.toIntLinearMap
  (LinearMap.compl₂ (sympIntersectionForm g) e).comp e

/-- Evaluation of `surfaceHomologyIntersectionForm g` via `surfaceHomologyAddEquiv g`. -/
@[simp]
theorem surfaceHomologyIntersectionForm_apply (g : ℕ)
    (x y : Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0))) :
    surfaceHomologyIntersectionForm g x y =
      sympIntersectionForm g (surfaceHomologyAddEquiv g x) (surfaceHomologyAddEquiv g y) := rfl

/-- Alternating property of `surfaceHomologyIntersectionForm g`. -/
theorem surfaceHomologyIntersectionForm_self (g : ℕ)
    (x : Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0))) :
    surfaceHomologyIntersectionForm g x x = 0 :=
  sympIntersectionForm_self g _

/-- Skew-symmetry of `surfaceHomologyIntersectionForm g`. -/
theorem surfaceHomologyIntersectionForm_skew (g : ℕ)
    (x y : Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0))) :
    surfaceHomologyIntersectionForm g x y = -surfaceHomologyIntersectionForm g y x :=
  sympIntersectionForm_skew g _ _

/-- Canonical pairing of surface group homology generators $[a_i]$ and $[b_j]$. -/
theorem surfaceHomologyIntersectionForm_a_b (g : ℕ) (i j : Fin g) :
    surfaceHomologyIntersectionForm g
      (Additive.ofMul (Group.Abelianization.of (TauCeti.SurfaceGroup.Orientable.a g 0 i)))
      (Additive.ofMul (Group.Abelianization.of (TauCeti.SurfaceGroup.Orientable.b g 0 j))) =
      if i = j then 1 else 0 := by
  rw [surfaceHomologyIntersectionForm_apply, surfaceHomologyAddEquiv_ofMul_of_a,
    surfaceHomologyAddEquiv_ofMul_of_b, sympIntersectionForm_meridian_longitude]

/-- Nondegeneracy of `surfaceHomologyIntersectionForm g`. -/
theorem surfaceHomologyIntersectionForm_nondegenerate (g : ℕ)
    {x : Additive (Group.Abelianization (TauCeti.SurfaceGroup.Orientable g 0))}
    (hx : ∀ y, surfaceHomologyIntersectionForm g x y = 0) : x = 0 := by
  apply (surfaceHomologyAddEquiv g).injective
  rw [map_zero]
  apply sympIntersectionForm_nondegenerate g
  intro y
  simpa using hx ((surfaceHomologyAddEquiv g).symm y)

/-! ### 2. Algebraic Dehn-Twist Transvections $T_a(x) = x + \omega(x, a) a$ -/

/-- The **algebraic Dehn twist** $T_a \in \mathrm{Sp}_{2g}(\mathbb{Z})$ along a homology class
$a \in \mathbb{Z}^{2g}$, defined as the parameter-$1$ symplectic transvection $\tau_{a, 1}$. -/
@[expose]
def algebraicDehnTwist {g : ℕ} (a : Fin (g + g) → ℤ) : TauCeti.GLSymplecticFin g ℤ :=
  TauCeti.GLSymplecticFin.symplecticTransvection a 1

/-- Definitional unfolding of `algebraicDehnTwist`. -/
theorem algebraicDehnTwist_def {g : ℕ} (a : Fin (g + g) → ℤ) :
    algebraicDehnTwist a = TauCeti.GLSymplecticFin.symplecticTransvection a 1 := rfl

/-- Action of the algebraic Dehn twist $T_a$ on $\mathbb{Z}^{2g}$:
$T_a(x) = x + \omega(x, a) a$. -/
theorem algebraicDehnTwist_mulVec {g : ℕ} (a x : Fin (g + g) → ℤ) :
    (((algebraicDehnTwist a : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x =
      x + sympIntersectionForm g x a • a := by
  rw [algebraicDehnTwist, TauCeti.GLSymplecticFin.coe_symplecticTransvection_mulVec, one_mul,
    dotProduct_comm, sympIntersectionForm_apply]

/-- Every symplectic matrix $f \in \mathrm{Sp}_{2g}(\mathbb{Z})$ preserves $\omega$. -/
theorem symplectic_mulVec_preserves_form {g : ℕ} (f : TauCeti.GLSymplecticFin g ℤ)
    (x y : Fin (g + g) → ℤ) :
    sympIntersectionForm g
      ((((f : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x)
      ((((f : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y) =
      sympIntersectionForm g x y := by
  set M : Matrix (Fin (g + g)) (Fin (g + g)) ℤ :=
    ((f : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ).val
  have hf : Mᵀ * TauCeti.JFin g ℤ * M = TauCeti.JFin g ℤ :=
    TauCeti.GLSymplecticFin.mem_iff'.mp f.2
  rw [sympIntersectionForm_apply, sympIntersectionForm_apply,
    dotProduct_comm (TauCeti.JFin g ℤ *ᵥ (M *ᵥ x)) (M *ᵥ y),
    dotProduct_mulVec, vecMul_mulVec, dotProduct_mulVec, vecMul_vecMul, hf,
    ← dotProduct_mulVec, dotProduct_comm y (TauCeti.JFin g ℤ *ᵥ x)]

/-- The algebraic Dehn twist $T_a$ preserves the symplectic intersection form $\omega$. -/
theorem algebraicDehnTwist_preserves_form {g : ℕ} (a x y : Fin (g + g) → ℤ) :
    sympIntersectionForm g
      ((((algebraicDehnTwist a : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x)
      ((((algebraicDehnTwist a : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y) =
      sympIntersectionForm g x y :=
  symplectic_mulVec_preserves_form (algebraicDehnTwist a) x y

/-- Reversing the orientation of $a$ leaves the algebraic Dehn twist unchanged: $T_{-a} = T_a$. -/
@[simp]
theorem algebraicDehnTwist_neg {g : ℕ} (a : Fin (g + g) → ℤ) :
    algebraicDehnTwist (-a) = algebraicDehnTwist a := by
  rw [algebraicDehnTwist, algebraicDehnTwist, show (-a : Fin (g + g) → ℤ) = (-1 : ℤ) • a by simp,
    TauCeti.GLSymplecticFin.symplecticTransvection_smul]
  norm_num

/-- The Dehn twist along $0$ is the identity. -/
@[simp]
theorem algebraicDehnTwist_zero (g : ℕ) :
    algebraicDehnTwist (0 : Fin (g + g) → ℤ) = 1 :=
  TauCeti.GLSymplecticFin.symplecticTransvection_zero_left 1

/-- Action of the inverse algebraic Dehn twist $T_a^{-1}$:
$T_a^{-1}(x) = x - \omega(x, a) a$. -/
theorem algebraicDehnTwist_inv_mulVec {g : ℕ} (a x : Fin (g + g) → ℤ) :
    ((((algebraicDehnTwist a)⁻¹ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x =
      x - sympIntersectionForm g x a • a := by
  rw [algebraicDehnTwist, TauCeti.GLSymplecticFin.symplecticTransvection_inv,
    TauCeti.GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_comm,
    sympIntersectionForm_apply, neg_one_mul, neg_smul, ← sub_eq_add_neg]

/-- Integer powers of $T_a$ are parameter-$k$ symplectic transvections:
$T_a^k = \tau_{a, k}$. -/
theorem algebraicDehnTwist_zpow {g : ℕ} (a : Fin (g + g) → ℤ) (k : ℤ) :
    (algebraicDehnTwist a) ^ k = TauCeti.GLSymplecticFin.symplecticTransvection a k := by
  have h := map_zpow (TauCeti.GLSymplecticFin.symplecticTransvectionHom a)
    (Multiplicative.ofAdd (1 : ℤ)) k
  simpa [algebraicDehnTwist, ← ofAdd_zsmul] using h.symm

/-- Action of integer powers $T_a^k$ on $\mathbb{Z}^{2g}$:
$T_a^k(x) = x + (k\,\omega(x, a)) a$. -/
theorem algebraicDehnTwist_zpow_mulVec {g : ℕ} (a x : Fin (g + g) → ℤ) (k : ℤ) :
    ((((algebraicDehnTwist a) ^ k : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x =
      x + (k * sympIntersectionForm g x a) • a := by
  rw [algebraicDehnTwist_zpow, TauCeti.GLSymplecticFin.coe_symplecticTransvection_mulVec,
    dotProduct_comm, sympIntersectionForm_apply]

/-- **Conjugation law for algebraic Dehn twists**: for any $f \in \mathrm{Sp}_{2g}(\mathbb{Z})$,
$f T_a f^{-1} = T_{f(a)}$. -/
theorem conj_algebraicDehnTwist {g : ℕ} (f : TauCeti.GLSymplecticFin g ℤ)
    (a : Fin (g + g) → ℤ) :
    f * algebraicDehnTwist a * f⁻¹ =
      algebraicDehnTwist
        ((((f : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ a) :=
  TauCeti.GLSymplecticFin.mul_symplecticTransvection_mul_inv f a 1

/-- The algebraic Dehn twist transported into Mathlib's `Matrix.symplecticGroup (Fin g) ℤ`. -/
@[expose]
def algebraicDehnTwistSp {g : ℕ} (a : Fin (g + g) → ℤ) : Matrix.symplecticGroup (Fin g) ℤ :=
  TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ
    (TauCeti.GLSymplecticFin.mulEquivGLSymplectic g ℤ (algebraicDehnTwist a))

/-- Definitional unfolding of `algebraicDehnTwistSp`. -/
theorem algebraicDehnTwistSp_def {g : ℕ} (a : Fin (g + g) → ℤ) :
    algebraicDehnTwistSp a =
      TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ
        (TauCeti.GLSymplecticFin.mulEquivGLSymplectic g ℤ (algebraicDehnTwist a)) := rfl

/-- The algebraic Dehn twist as a $\mathbb{Z}$-linear automorphism of $\mathbb{Z}^{2g}$. -/
@[expose]
def algebraicDehnTwistEquiv {g : ℕ} (a : Fin (g + g) → ℤ) :
    (Fin (g + g) → ℤ) ≃ₗ[ℤ] (Fin (g + g) → ℤ) where
  toFun x := x + sympIntersectionForm g x a • a
  invFun x := x - sympIntersectionForm g x a • a
  left_inv x := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      sympIntersectionForm_self, smul_zero, add_zero, add_sub_cancel_right]
  right_inv x := by
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      sympIntersectionForm_self, smul_zero, sub_zero, sub_add_cancel]
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul]

/-- Evaluation of `algebraicDehnTwistEquiv a`. -/
@[simp]
theorem algebraicDehnTwistEquiv_apply {g : ℕ} (a x : Fin (g + g) → ℤ) :
    algebraicDehnTwistEquiv a x = x + sympIntersectionForm g x a • a := rfl

/-- Inverse evaluation of `algebraicDehnTwistEquiv a`. -/
@[simp]
theorem algebraicDehnTwistEquiv_symm_apply {g : ℕ} (a x : Fin (g + g) → ℤ) :
    (algebraicDehnTwistEquiv a).symm x = x - sympIntersectionForm g x a • a := rfl

/-- Agreement of `algebraicDehnTwistEquiv a` with matrix-vector multiplication by
`algebraicDehnTwist a`. -/
theorem algebraicDehnTwistEquiv_eq_mulVec {g : ℕ} (a x : Fin (g + g) → ℤ) :
    algebraicDehnTwistEquiv a x =
      (((algebraicDehnTwist a : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x :=
  (algebraicDehnTwist_mulVec a x).symm

/-- **Commutativity characterization**: two algebraic Dehn twists commute if and only if their
homology classes have zero algebraic intersection number: $T_a T_b = T_b T_a \iff \omega(a, b) = 0$.
-/
theorem algebraicDehnTwist_comm_iff {g : ℕ} (a b : Fin (g + g) → ℤ) :
    algebraicDehnTwist a * algebraicDehnTwist b =
        algebraicDehnTwist b * algebraicDehnTwist a ↔
      sympIntersectionForm g a b = 0 := by
  constructor
  · intro hcomm
    by_contra hab
    have hzero : ∀ x : Fin (g + g) → ℤ, sympIntersectionForm g x a = 0 := by
      intro x
      have hvec :
          (((algebraicDehnTwist a * algebraicDehnTwist b : TauCeti.GLSymplecticFin g ℤ) :
              GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x =
            (((algebraicDehnTwist b * algebraicDehnTwist a : TauCeti.GLSymplecticFin g ℤ) :
              GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x := by
        rw [hcomm]
      simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec,
        algebraicDehnTwist_mulVec] at hvec
      have hpair := congrArg (fun v ↦ sympIntersectionForm g v a) hvec
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        sympIntersectionForm_self, smul_eq_mul] at hpair
      have hba : sympIntersectionForm g b a = -sympIntersectionForm g a b :=
        sympIntersectionForm_skew g b a
      have hsq : sympIntersectionForm g x a * (sympIntersectionForm g a b) ^ 2 = 0 := by
        linear_combination hpair + sympIntersectionForm g x a * sympIntersectionForm g a b * hba
      rcases mul_eq_zero.mp hsq with hx | hsq0
      · exact hx
      · exact absurd (sq_eq_zero_iff.mp hsq0) hab
    have ha0 : a = 0 := sympIntersectionForm_nondegenerate g fun y ↦ by
      rw [sympIntersectionForm_skew, hzero y, neg_zero]
    subst ha0
    simp at hab
  · intro hab
    have hba : sympIntersectionForm g b a = 0 := by
      rw [sympIntersectionForm_skew, hab, neg_zero]
    have hconj := conj_algebraicDehnTwist (algebraicDehnTwist a) b
    rw [algebraicDehnTwist_mulVec, hba, zero_smul, add_zero] at hconj
    exact mul_inv_eq_iff_eq_mul.mp hconj

/-- **Artin braid relation**: if $|\omega(a, b)| = 1$ (equivalently $\omega(a, b) = \pm 1$), then
$T_a T_b T_a = T_b T_a T_b$. -/
theorem algebraicDehnTwist_braid {g : ℕ} {a b : Fin (g + g) → ℤ}
    (hab : |sympIntersectionForm g a b| = 1) :
    algebraicDehnTwist a * algebraicDehnTwist b * algebraicDehnTwist a =
      algebraicDehnTwist b * algebraicDehnTwist a * algebraicDehnTwist b := by
  have hsq : (sympIntersectionForm g a b) ^ 2 = 1 := by
    rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hab with h | h <;> rw [h] <;> norm_num
  have hact :
      (((algebraicDehnTwist a * algebraicDehnTwist b : TauCeti.GLSymplecticFin g ℤ) :
          GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ a =
        sympIntersectionForm g a b • b := by
    simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, algebraicDehnTwist_mulVec]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      sympIntersectionForm_self, smul_eq_mul, zero_add]
    rw [sympIntersectionForm_skew g b a, mul_neg, ← sq, hsq]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hconj := conj_algebraicDehnTwist (algebraicDehnTwist a * algebraicDehnTwist b) a
  rw [hact] at hconj
  rw [algebraicDehnTwist_def (sympIntersectionForm g a b • b),
    TauCeti.GLSymplecticFin.symplecticTransvection_smul, hsq, one_mul,
    ← algebraicDehnTwist_def] at hconj
  rw [mul_inv_eq_iff_eq_mul.mp hconj, mul_assoc]

/-- Variant of `algebraicDehnTwist_braid` stated with explicit disjunction
$\omega(a, b) = 1 \vee \omega(a, b) = -1$. -/
theorem algebraicDehnTwist_braid_of_eq_one_or_neg_one {g : ℕ} {a b : Fin (g + g) → ℤ}
    (hab : sympIntersectionForm g a b = 1 ∨ sympIntersectionForm g a b = -1) :
    algebraicDehnTwist a * algebraicDehnTwist b * algebraicDehnTwist a =
      algebraicDehnTwist b * algebraicDehnTwist a * algebraicDehnTwist b :=
  algebraicDehnTwist_braid ((abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr hab)

/-! ### 3. Humphries--Lickorish $2g + 1$ Curves and Generation of $\mathrm{Sp}_{2g}(\mathbb{Z})$ -/

/-- Index type for the Humphries--Lickorish generating curves of a closed orientable surface
of genus $g$:
- `Sum.inl i` ($i \in \mathrm{Fin}(\min(2, g))$): meridians $a_0, a_1$;
- `Sum.inr (Sum.inl j)` ($j \in \mathrm{Fin}\; g$): longitudes $b_0, \dots, b_{g-1}$;
- `Sum.inr (Sum.inr k)` ($k \in \mathrm{Fin}(g - 1)$): separating differences $c_k = a_k - a_{k+1}$.
-/
abbrev HumphriesCurveIndex (g : ℕ) : Type :=
  Fin (min 2 g) ⊕ Fin g ⊕ Fin (g - 1)

/-- For $g \ge 2$, there are exactly $2g + 1$ Humphries--Lickorish curves. -/
theorem card_humphriesCurveIndex {g : ℕ} (hg : 2 ≤ g) :
    Fintype.card (HumphriesCurveIndex g) = 2 * g + 1 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For $g = 0$, the Humphries curve index type is empty. -/
theorem card_humphriesCurveIndex_zero : Fintype.card (HumphriesCurveIndex 0) = 0 := by
  decide

/-- For $g = 1$, there are $2$ Humphries curves ($a_0$ and $b_0$). -/
theorem card_humphriesCurveIndex_one : Fintype.card (HumphriesCurveIndex 1) = 2 := by
  decide

/-- The homology class in $\mathbb{Z}^{2g}$ associated to each Humphries--Lickorish curve index. -/
@[expose]
def humphriesHomologyClass (g : ℕ) : HumphriesCurveIndex g → (Fin (g + g) → ℤ)
  | Sum.inl i => meridianClass g ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right 2 g)⟩
  | Sum.inr (Sum.inl j) => longitudeClass g j
  | Sum.inr (Sum.inr k) =>
      meridianClass g ⟨k.val, by have hk := k.isLt; omega⟩ -
        meridianClass g ⟨k.val + 1, by have hk := k.isLt; omega⟩

/-- Evaluation of `humphriesHomologyClass` on $a_i$ ($i < \min(2, g)$). -/
@[simp]
theorem humphriesHomologyClass_inl (g : ℕ) (i : Fin (min 2 g)) :
    humphriesHomologyClass g (Sum.inl i) =
      meridianClass g ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right 2 g)⟩ := rfl

/-- Evaluation of `humphriesHomologyClass` on $b_j$ ($j < g$). -/
@[simp]
theorem humphriesHomologyClass_inr_inl (g : ℕ) (j : Fin g) :
    humphriesHomologyClass g (Sum.inr (Sum.inl j)) = longitudeClass g j := rfl

/-- Evaluation of `humphriesHomologyClass` on $c_k = a_k - a_{k+1}$ ($k < g - 1$). -/
@[simp]
theorem humphriesHomologyClass_inr_inr (g : ℕ) (k : Fin (g - 1)) :
    humphriesHomologyClass g (Sum.inr (Sum.inr k)) =
      meridianClass g ⟨k.val, by have hk := k.isLt; omega⟩ -
        meridianClass g ⟨k.val + 1, by have hk := k.isLt; omega⟩ := rfl

/-- Every Humphries--Lickorish homology class is primitive. -/
theorem isPrimitiveClass_humphriesHomologyClass (g : ℕ) (idx : HumphriesCurveIndex g) :
    IsPrimitiveClass g (humphriesHomologyClass g idx) := by
  rcases idx with i | j | k
  · exact isPrimitiveClass_meridian g _
  · exact isPrimitiveClass_longitude g j
  · exact isPrimitiveClass_meridian_sub (fun h ↦ by have := Fin.mk.inj h; omega)

private lemma meridianClass_apply_inl (g : ℕ) (i j : Fin g) :
    meridianClass g i (finSumFinEquiv (Sum.inl j)) = if i = j then 1 else 0 := by
  rw [meridianClass, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, eq_comm]

private lemma meridianClass_apply_inl_self (g : ℕ) (i : Fin g) :
    meridianClass g i (finSumFinEquiv (Sum.inl i)) = 1 := by
  rw [meridianClass_apply_inl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma meridianClass_apply_inl_ne {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    meridianClass g i (finSumFinEquiv (Sum.inl j)) = 0 := by
  rw [meridianClass_apply_inl, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

private lemma meridianClass_apply_inr (g : ℕ) (i j : Fin g) :
    meridianClass g i (finSumFinEquiv (Sum.inr j)) = 0 := by
  rw [meridianClass, Pi.single_apply, ite_eq_right_iff]
  exact fun h ↦ absurd (finSumFinEquiv.injective h).symm Sum.inl_ne_inr

private lemma longitudeClass_apply_inl (g : ℕ) (i j : Fin g) :
    longitudeClass g i (finSumFinEquiv (Sum.inl j)) = 0 := by
  rw [longitudeClass, Pi.single_apply, ite_eq_right_iff]
  exact fun h ↦ absurd (finSumFinEquiv.injective h) Sum.inl_ne_inr

private lemma longitudeClass_apply_inr (g : ℕ) (i j : Fin g) :
    longitudeClass g i (finSumFinEquiv (Sum.inr j)) = if i = j then 1 else 0 := by
  rw [longitudeClass, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, eq_comm]

private lemma longitudeClass_apply_inr_self (g : ℕ) (i : Fin g) :
    longitudeClass g i (finSumFinEquiv (Sum.inr i)) = 1 :=
  (longitudeClass_apply_inr g i i).trans (ite_eq_left_iff.mpr (fun h ↦ absurd rfl h))

private lemma longitudeClass_apply_inr_ne {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    longitudeClass g i (finSumFinEquiv (Sum.inr j)) = 0 :=
  (longitudeClass_apply_inr g i j).trans (ite_eq_right_iff.mpr (fun h ↦ absurd h hij))

private lemma meridianClass_eq_zero_or_one (g : ℕ) (i : Fin g) (x : Fin (g + g)) :
    meridianClass g i x = 0 ∨ meridianClass g i x = 1 := by
  rw [meridianClass, Pi.single_apply]
  split_ifs <;> simp

private lemma meridianClass_sub_eq_one_iff {g : ℕ} {a b c : Fin g}
    (h : meridianClass g a (finSumFinEquiv (Sum.inl c)) -
      meridianClass g b (finSumFinEquiv (Sum.inl c)) = 1) : a = c := by
  rcases meridianClass_eq_zero_or_one g a (finSumFinEquiv (Sum.inl c)) with ha | ha <;>
    rcases meridianClass_eq_zero_or_one g b (finSumFinEquiv (Sum.inl c)) with hb | hb <;>
    try omega
  by_contra hac
  rw [meridianClass_apply_inl_ne hac] at ha
  omega

/-- Distinct Humphries--Lickorish indices represent distinct homology classes. -/
theorem humphriesHomologyClass_injective (g : ℕ) :
    Function.Injective (humphriesHomologyClass g) := by
  rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) h
  · have hv := congrFun h (finSumFinEquiv (Sum.inl ⟨i₁.val, lt_of_lt_of_le i₁.isLt
      (min_le_right 2 g)⟩))
    rw [humphriesHomologyClass_inl, humphriesHomologyClass_inl,
      meridianClass_apply_inl_self] at hv
    by_cases h12 : (⟨i₁.val, lt_of_lt_of_le i₁.isLt (min_le_right 2 g)⟩ : Fin g) =
        ⟨i₂.val, lt_of_lt_of_le i₂.isLt (min_le_right 2 g)⟩
    · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj h12))
    · rw [meridianClass_apply_inl_ne (Ne.symm h12)] at hv; exact absurd hv (by decide)
  · have hv := congrFun h (finSumFinEquiv (Sum.inl ⟨i₁.val, lt_of_lt_of_le i₁.isLt
      (min_le_right 2 g)⟩))
    rw [humphriesHomologyClass_inl, humphriesHomologyClass_inr_inl, meridianClass_apply_inl_self,
      longitudeClass_apply_inl] at hv
    exact absurd hv (by decide)
  · have hk₂ := k₂.isLt
    let idx : Fin g := ⟨k₂.val + 1, by omega⟩
    have hne : (⟨k₂.val, by omega⟩ : Fin g) ≠ idx := fun h ↦ by have := Fin.mk.inj h; omega
    have hv := congrFun h (finSumFinEquiv (Sum.inl idx))
    rw [humphriesHomologyClass_inl, humphriesHomologyClass_inr_inr, Pi.sub_apply,
      meridianClass_apply_inl_ne hne, meridianClass_apply_inl_self, zero_sub] at hv
    rcases meridianClass_eq_zero_or_one g
        ⟨i₁.val, lt_of_lt_of_le i₁.isLt (min_le_right 2 g)⟩
        (finSumFinEquiv (Sum.inl idx)) with h0 | h1 <;> omega
  · have hv := congrFun h (finSumFinEquiv (Sum.inr j₁))
    rw [humphriesHomologyClass_inr_inl, humphriesHomologyClass_inl, longitudeClass_apply_inr_self,
      meridianClass_apply_inr] at hv
    exact absurd hv (by decide)
  · have hv := congrFun h (finSumFinEquiv (Sum.inr j₁))
    rw [humphriesHomologyClass_inr_inl, humphriesHomologyClass_inr_inl,
      longitudeClass_apply_inr_self] at hv
    by_cases h12 : j₁ = j₂
    · exact congrArg (Sum.inr ∘ Sum.inl) h12
    · rw [longitudeClass_apply_inr_ne (Ne.symm h12)] at hv; exact absurd hv (by decide)
  · have hv := congrFun h (finSumFinEquiv (Sum.inr j₁))
    rw [humphriesHomologyClass_inr_inl, humphriesHomologyClass_inr_inr, Pi.sub_apply,
      longitudeClass_apply_inr_self, meridianClass_apply_inr, meridianClass_apply_inr,
      sub_zero] at hv
    exact absurd hv (by decide)
  · have hk₁ := k₁.isLt
    let idx : Fin g := ⟨k₁.val + 1, by omega⟩
    have hne : (⟨k₁.val, by omega⟩ : Fin g) ≠ idx := fun h ↦ by have := Fin.mk.inj h; omega
    have hv := congrFun h (finSumFinEquiv (Sum.inl idx))
    rw [humphriesHomologyClass_inr_inr, humphriesHomologyClass_inl, Pi.sub_apply,
      meridianClass_apply_inl_ne hne, meridianClass_apply_inl_self, zero_sub] at hv
    rcases meridianClass_eq_zero_or_one g
        ⟨i₂.val, lt_of_lt_of_le i₂.isLt (min_le_right 2 g)⟩
        (finSumFinEquiv (Sum.inl idx)) with h0 | h1 <;> omega
  · have hv := congrFun h (finSumFinEquiv (Sum.inr j₂))
    rw [humphriesHomologyClass_inr_inr, humphriesHomologyClass_inr_inl, Pi.sub_apply,
      meridianClass_apply_inr, meridianClass_apply_inr, longitudeClass_apply_inr_self,
      sub_zero] at hv
    exact absurd hv (by decide)
  · have hk₁ := k₁.isLt
    let idx : Fin g := ⟨k₁.val, by omega⟩
    have hne : idx ≠ ⟨k₁.val + 1, by omega⟩ := fun h ↦ by have := Fin.mk.inj h; omega
    have hv := congrFun h (finSumFinEquiv (Sum.inl idx))
    rw [humphriesHomologyClass_inr_inr, humphriesHomologyClass_inr_inr, Pi.sub_apply,
      Pi.sub_apply, meridianClass_apply_inl_self, meridianClass_apply_inl_ne hne.symm,
      sub_zero] at hv
    exact congrArg (Sum.inr ∘ Sum.inr)
      (Fin.ext (Fin.mk.inj (meridianClass_sub_eq_one_iff hv.symm).symm))

/-- Adjacency in the $E_{2g}$ Humphries intersection graph: two Humphries curves are adjacent
iff their algebraic intersection number has absolute value $1$. -/
@[expose]
def HumphriesAdjacent (g : ℕ) (u v : HumphriesCurveIndex g) : Prop :=
  |sympIntersectionForm g (humphriesHomologyClass g u) (humphriesHomologyClass g v)| = 1

/-- Definitional unfolding of `HumphriesAdjacent`. -/
theorem humphriesAdjacent_iff (g : ℕ) (u v : HumphriesCurveIndex g) :
    HumphriesAdjacent g u v ↔
      |sympIntersectionForm g (humphriesHomologyClass g u) (humphriesHomologyClass g v)| = 1 :=
  Iff.rfl

/-- Symmetry of `HumphriesAdjacent`. -/
theorem humphriesAdjacent_symm {g : ℕ} {u v : HumphriesCurveIndex g}
    (h : HumphriesAdjacent g u v) : HumphriesAdjacent g v u := by
  rw [HumphriesAdjacent, sympIntersectionForm_skew, abs_neg]
  exact h

/-- Irreflexivity of `HumphriesAdjacent`. -/
theorem humphriesAdjacent_irrefl (g : ℕ) (u : HumphriesCurveIndex g) :
    ¬ HumphriesAdjacent g u u := by
  simp [HumphriesAdjacent]

/-- Every pair of Humphries curves has algebraic intersection number in $\{-1, 0, 1\}$. -/
theorem sympIntersectionForm_humphries_mem (g : ℕ) (u v : HumphriesCurveIndex g) :
    sympIntersectionForm g (humphriesHomologyClass g u) (humphriesHomologyClass g v) = -1 ∨
      sympIntersectionForm g (humphriesHomologyClass g u) (humphriesHomologyClass g v) = 0 ∨
      sympIntersectionForm g (humphriesHomologyClass g u) (humphriesHomologyClass g v) = 1 := by
  rcases u with i₁ | j₁ | k₁ <;> rcases v with i₂ | j₂ | k₂
  · simp
  · simp only [humphriesHomologyClass_inl, humphriesHomologyClass_inr_inl,
      sympIntersectionForm_meridian_longitude]
    split_ifs <;> omega
  · simp
  · simp only [humphriesHomologyClass_inr_inl, humphriesHomologyClass_inl,
      sympIntersectionForm_longitude_meridian]
    split_ifs <;> omega
  · simp
  · simp only [humphriesHomologyClass_inr_inl, humphriesHomologyClass_inr_inr, map_sub,
      sympIntersectionForm_longitude_meridian]
    split_ifs <;> omega
  · simp
  · simp only [humphriesHomologyClass_inr_inr, humphriesHomologyClass_inr_inl, map_sub,
      LinearMap.sub_apply, sympIntersectionForm_meridian_longitude]
    split_ifs <;> omega
  · simp

/-- Non-adjacent Humphries curves have zero algebraic intersection number. -/
theorem sympIntersectionForm_eq_zero_of_not_humphriesAdjacent {g : ℕ}
    {u v : HumphriesCurveIndex g} (h : ¬ HumphriesAdjacent g u v) :
    sympIntersectionForm g (humphriesHomologyClass g u) (humphriesHomologyClass g v) = 0 := by
  rcases sympIntersectionForm_humphries_mem g u v with h1 | h0 | h1
  · exact absurd (by simp [HumphriesAdjacent, h1]) h
  · exact h0
  · exact absurd (by simp [HumphriesAdjacent, h1]) h

/-- Adjacent Humphries curves satisfy the Artin braid relation $T_u T_v T_u = T_v T_u T_v$. -/
theorem algebraicDehnTwist_humphries_braid {g : ℕ} {u v : HumphriesCurveIndex g}
    (h : HumphriesAdjacent g u v) :
    algebraicDehnTwist (humphriesHomologyClass g u) *
        algebraicDehnTwist (humphriesHomologyClass g v) *
        algebraicDehnTwist (humphriesHomologyClass g u) =
      algebraicDehnTwist (humphriesHomologyClass g v) *
        algebraicDehnTwist (humphriesHomologyClass g u) *
        algebraicDehnTwist (humphriesHomologyClass g v) :=
  algebraicDehnTwist_braid h

/-- Non-adjacent Humphries curves commute: $T_u T_v = T_v T_u$. -/
theorem algebraicDehnTwist_humphries_comm {g : ℕ} {u v : HumphriesCurveIndex g}
    (h : ¬ HumphriesAdjacent g u v) :
    algebraicDehnTwist (humphriesHomologyClass g u) *
        algebraicDehnTwist (humphriesHomologyClass g v) =
      algebraicDehnTwist (humphriesHomologyClass g v) *
        algebraicDehnTwist (humphriesHomologyClass g u) :=
  (algebraicDehnTwist_comm_iff _ _).mpr
    (sympIntersectionForm_eq_zero_of_not_humphriesAdjacent h)

/-- $a_i$ is adjacent to $b_i$ ($i < \min(2, g)$) in the Humphries graph. -/
theorem humphriesAdjacent_a_b (g : ℕ) (i : Fin (min 2 g)) :
    HumphriesAdjacent g (Sum.inl i)
      (Sum.inr (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right 2 g)⟩)) := by
  simp [HumphriesAdjacent]

/-- $c_k = a_k - a_{k+1}$ is adjacent to $b_k$ ($k < g - 1$) in the Humphries graph. -/
theorem humphriesAdjacent_c_b_left (g : ℕ) (k : Fin (g - 1)) :
    HumphriesAdjacent g (Sum.inr (Sum.inr k))
      (Sum.inr (Sum.inl ⟨k.val, by have hk := k.isLt; omega⟩)) := by
  have hk := k.isLt
  have hne : (⟨k.val + 1, by omega⟩ : Fin g) ≠ ⟨k.val, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; omega
  simp [HumphriesAdjacent, hne]

/-- $c_k = a_k - a_{k+1}$ is adjacent to $b_{k+1}$ ($k < g - 1$) in the Humphries graph. -/
theorem humphriesAdjacent_c_b_right (g : ℕ) (k : Fin (g - 1)) :
    HumphriesAdjacent g (Sum.inr (Sum.inr k))
      (Sum.inr (Sum.inl ⟨k.val + 1, by have hk := k.isLt; omega⟩)) := by
  have hk := k.isLt
  have hne : (⟨k.val, by omega⟩ : Fin g) ≠ ⟨k.val + 1, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; omega
  simp [HumphriesAdjacent, hne]

section GenerationProof

private lemma sp_mul_mulVec {g : ℕ} (A B : TauCeti.GLSymplecticFin g ℤ) (x : Fin (g + g) → ℤ) :
    (((A * B : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x =
      (((A : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ
        ((((B : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x) := by
  simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]

private lemma sp_inv_mulVec_eq {g : ℕ} (A : TauCeti.GLSymplecticFin g ℤ)
    {x y : Fin (g + g) → ℤ}
    (h : (((A : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x = y) :
    (((A⁻¹ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y = x := by
  rw [← h, ← sp_mul_mulVec, inv_mul_cancel, Subgroup.coe_one, Units.val_one, one_mulVec]

private lemma twist_act_pos {g : ℕ} (v x y : Fin (g + g) → ℤ)
    (h : sympIntersectionForm g x v = 1) (hy : x + v = y) :
    (((algebraicDehnTwist v : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x = y := by
  rw [algebraicDehnTwist_mulVec, h, one_smul, hy]

private lemma twist_act_neg {g : ℕ} (v x y : Fin (g + g) → ℤ)
    (h : sympIntersectionForm g x v = -1) (hy : x - v = y) :
    (((algebraicDehnTwist v : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x = y := by
  rw [algebraicDehnTwist_mulVec, h, neg_one_smul, ← sub_eq_add_neg, hy]

private lemma twist_inv_act_pos {g : ℕ} (v x y : Fin (g + g) → ℤ)
    (h : sympIntersectionForm g x v = 1) (hy : x - v = y) :
    ((((algebraicDehnTwist v)⁻¹ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x = y := by
  rw [algebraicDehnTwist_inv_mulVec, h, one_smul, hy]

private lemma twist_inv_act_neg {g : ℕ} (v x y : Fin (g + g) → ℤ)
    (h : sympIntersectionForm g x v = -1) (hy : x + v = y) :
    ((((algebraicDehnTwist v)⁻¹ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x = y := by
  rw [algebraicDehnTwist_inv_mulVec, h, neg_one_smul, sub_neg_eq_add, hy]

private lemma twist_mem_of_common_image {g : ℕ} {S : Set (TauCeti.GLSymplecticFin g ℤ)}
    {f₁ f₂ : TauCeti.GLSymplecticFin g ℤ} {x y : Fin (g + g) → ℤ} (z : Fin (g + g) → ℤ)
    (hf₁ : f₁ ∈ Subgroup.closure S) (hf₂ : f₂ ∈ Subgroup.closure S)
    (hy : algebraicDehnTwist y ∈ Subgroup.closure S)
    (h₁ : (((f₁ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x = z)
    (h₂ : (((f₂ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y = z) :
    algebraicDehnTwist x ∈ Subgroup.closure S := by
  have h12 : (((f₁⁻¹ * f₂ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y = x := by
    rw [sp_mul_mulVec, h₂, sp_inv_mulVec_eq f₁ h₁]
  rw [← h12, ← conj_algebraicDehnTwist]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hf₁) hf₂) hy)
    (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hf₁) hf₂))

private lemma humphries_shift_fwd {g : ℕ} {k₀ k₁ k₂ : Fin g}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    let T := @algebraicDehnTwist g
    (((((T (meridianClass g k₁ - meridianClass g k₂))⁻¹ * (T (longitudeClass g k₁))⁻¹ *
        (T (longitudeClass g k₀))⁻¹ * (T (meridianClass g k₀ - meridianClass g k₁))⁻¹) *
       (T (meridianClass g k₁) * T (longitudeClass g k₁) *
        T (meridianClass g k₁ - meridianClass g k₂) * T (longitudeClass g k₂)) :
        TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ meridianClass g k₂ =
      -meridianClass g k₀ + longitudeClass g k₀ + meridianClass g k₂ + longitudeClass g k₂ := by
  dsimp only
  set a₀ := meridianClass g k₀; set a₁ := meridianClass g k₁; set a₂ := meridianClass g k₂
  set b₀ := longitudeClass g k₀; set b₁ := longitudeClass g k₁; set b₂ := longitudeClass g k₂
  have s1 := twist_act_pos b₂ a₂ (a₂ + b₂) (by simp [a₂, b₂]) rfl
  have s2 := twist_act_pos (a₁ - a₂) (a₂ + b₂) (a₁ + b₂)
    (by simp [a₁, a₂, b₂, h12.symm]) (by abel)
  have s3 := twist_act_pos b₁ (a₁ + b₂) (a₁ + b₁ + b₂) (by simp [a₁, b₁, b₂]) (by abel)
  have s4 := twist_act_neg a₁ (a₁ + b₁ + b₂) (b₁ + b₂)
    (by simp [a₁, b₁, b₂, h12.symm]) (by abel)
  have s5 := twist_inv_act_pos (a₀ - a₁) (b₁ + b₂) (-a₀ + a₁ + b₁ + b₂)
    (by simp [a₀, a₁, b₁, b₂, h01.symm, h02.symm, h12.symm]) (by abel)
  have s6 := twist_inv_act_neg b₀ (-a₀ + a₁ + b₁ + b₂) (-a₀ + b₀ + a₁ + b₁ + b₂)
    (by simp [a₀, a₁, b₀, b₁, b₂, h01.symm]) (by abel)
  have s7 := twist_inv_act_pos b₁ (-a₀ + b₀ + a₁ + b₁ + b₂) (-a₀ + b₀ + a₁ + b₂)
    (by simp [a₀, a₁, b₀, b₁, b₂, h01]) (by abel)
  have s8 := twist_inv_act_pos (a₁ - a₂) (-a₀ + b₀ + a₁ + b₂) (-a₀ + b₀ + a₂ + b₂)
    (by simp [a₀, a₁, a₂, b₀, b₂, h01, h02, h12.symm]) (by abel)
  simp only [sp_mul_mulVec]
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

private lemma humphries_shift_bwd {g : ℕ} {k₀ k₁ k₂ : Fin g}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    let T := @algebraicDehnTwist g
    ((((T (meridianClass g k₀ - meridianClass g k₁) * T (longitudeClass g k₂) *
        T (longitudeClass g k₁) * T (meridianClass g k₁ - meridianClass g k₂)) *
       (T (meridianClass g k₁) * T (longitudeClass g k₁) *
        T (meridianClass g k₀ - meridianClass g k₁) * T (longitudeClass g k₀)) :
        TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ meridianClass g k₀ =
      -meridianClass g k₀ + longitudeClass g k₀ + meridianClass g k₂ + longitudeClass g k₂ := by
  dsimp only
  set a₀ := meridianClass g k₀; set a₁ := meridianClass g k₁; set a₂ := meridianClass g k₂
  set b₀ := longitudeClass g k₀; set b₁ := longitudeClass g k₁; set b₂ := longitudeClass g k₂
  have s1 := twist_act_pos b₀ a₀ (a₀ + b₀) (by simp [a₀, b₀]) rfl
  have s2 := twist_act_neg (a₀ - a₁) (a₀ + b₀) (a₁ + b₀) (by simp [a₀, a₁, b₀, h01]) (by abel)
  have s3 := twist_act_pos b₁ (a₁ + b₀) (a₁ + b₁ + b₀) (by simp [a₁, b₀, b₁]) (by abel)
  have s4 := twist_act_neg a₁ (a₁ + b₁ + b₀) (b₁ + b₀) (by simp [a₁, b₀, b₁, h01]) (by abel)
  have s5 := twist_act_neg (a₁ - a₂) (b₁ + b₀) (b₀ - a₁ + b₁ + a₂)
    (by simp [a₁, a₂, b₀, b₁, h01, h02, h12]) (by abel)
  have s6 := twist_act_neg b₁ (b₀ - a₁ + b₁ + a₂) (b₀ - a₁ + a₂)
    (by simp [a₁, a₂, b₀, b₁, h12.symm]) (by abel)
  have s7 := twist_act_pos b₂ (b₀ - a₁ + a₂) (b₀ - a₁ + a₂ + b₂)
    (by simp [a₁, a₂, b₀, b₂, h12]) rfl
  have s8 := twist_act_neg (a₀ - a₁) (b₀ - a₁ + a₂ + b₂) (-a₀ + b₀ + a₂ + b₂)
    (by simp [a₀, a₁, a₂, b₀, b₂, h01, h02.symm, h12.symm]) (by abel)
  simp only [sp_mul_mulVec]
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

private lemma humphriesGenerator_mem (g : ℕ) (idx : HumphriesCurveIndex g) :
    algebraicDehnTwist (humphriesHomologyClass g idx) ∈
      Subgroup.closure
        (Set.range fun idx : HumphriesCurveIndex g ↦
          algebraicDehnTwist (humphriesHomologyClass g idx)) :=
  Subgroup.subset_closure ⟨idx, rfl⟩

private lemma meridian_mem_humphries (g : ℕ) :
    ∀ n : ℕ, ∀ hn : n < g,
      algebraicDehnTwist (meridianClass g ⟨n, hn⟩) ∈
        Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦
            algebraicDehnTwist (humphriesHomologyClass g idx)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hmem := humphriesGenerator_mem g
    by_cases hn2 : n < 2
    · exact hmem (Sum.inl ⟨n, lt_min hn2 hn⟩)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have : 1 ≤ k := by omega
      let k₀ : Fin g := ⟨k - 1, by omega⟩
      let k₁ : Fin g := ⟨k, by omega⟩
      let k₂ : Fin g := ⟨k + 1, hn⟩
      let T := @algebraicDehnTwist g
      let a := meridianClass g
      let b := longitudeClass g
      have ha₀ := ih (k - 1) (by omega) (by omega)
      have ha₁ := ih k (by omega) (by omega)
      have hb₀ := hmem (Sum.inr (Sum.inl k₀))
      have hb₁ := hmem (Sum.inr (Sum.inl k₁))
      have hb₂ := hmem (Sum.inr (Sum.inl k₂))
      have hc₀ :
          T (a k₀ - a k₁) ∈ Subgroup.closure
            (Set.range fun idx : HumphriesCurveIndex g ↦ T (humphriesHomologyClass g idx)) := by
        have hidx := hmem (Sum.inr (Sum.inr ⟨k - 1, by omega⟩))
        have heq : humphriesHomologyClass g (Sum.inr (Sum.inr ⟨k - 1, by omega⟩)) =
            a k₀ - a k₁ := by
          simp only [humphriesHomologyClass_inr_inr, a, k₀, k₁]
          congr 2
          exact Fin.ext (by dsimp; omega)
        rwa [heq] at hidx
      have hc₁ := hmem (Sum.inr (Sum.inr ⟨k, by omega⟩))
      have h01 : k₀ ≠ k₁ := fun h ↦ by have := Fin.mk.inj h; omega
      have h02 : k₀ ≠ k₂ := fun h ↦ by have := Fin.mk.inj h; omega
      have h12 : k₁ ≠ k₂ := fun h ↦ by have := Fin.mk.inj h; omega
      let f₁ := ((T (a k₁ - a k₂))⁻¹ * (T (b k₁))⁻¹ * (T (b k₀))⁻¹ * (T (a k₀ - a k₁))⁻¹) *
        (T (a k₁) * T (b k₁) * T (a k₁ - a k₂) * T (b k₂))
      let f₂ := (T (a k₀ - a k₁) * T (b k₂) * T (b k₁) * T (a k₁ - a k₂)) *
        (T (a k₁) * T (b k₁) * T (a k₀ - a k₁) * T (b k₀))
      have hf₁ : f₁ ∈ Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦ T (humphriesHomologyClass g idx)) := by
        repeat first | apply Subgroup.mul_mem | apply Subgroup.inv_mem | assumption
      have hf₂ : f₂ ∈ Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦ T (humphriesHomologyClass g idx)) := by
        repeat first | apply Subgroup.mul_mem | assumption
      exact twist_mem_of_common_image (-a k₀ + b k₀ + a k₂ + b k₂) hf₁ hf₂ ha₀
        (humphries_shift_fwd h01 h02 h12) (humphries_shift_bwd h01 h02 h12)

private lemma humphries_sub_bridge1 {g : ℕ} {i m k₂ : Fin g}
    (him : i ≠ m) (hik : i ≠ k₂) (hmk : m ≠ k₂) :
    let T := @algebraicDehnTwist g
    (((T (meridianClass g m - meridianClass g k₂) * T (longitudeClass g m) *
        T (meridianClass g i - meridianClass g m) * T (longitudeClass g i) :
        TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ (meridianClass g i - meridianClass g k₂) =
      longitudeClass g i + longitudeClass g m := by
  dsimp only
  set aᵢ := meridianClass g i; set aₘ := meridianClass g m; set aₖ := meridianClass g k₂
  set bᵢ := longitudeClass g i; set bₘ := longitudeClass g m
  have s1 := twist_act_pos bᵢ (aᵢ - aₖ) (aᵢ + bᵢ - aₖ)
    (by simp [aᵢ, aₖ, bᵢ, hik.symm]) (by abel)
  have s2 := twist_act_neg (aᵢ - aₘ) (aᵢ + bᵢ - aₖ) (bᵢ + aₘ - aₖ)
    (by simp [aᵢ, aₘ, aₖ, bᵢ, him]) (by abel)
  have s3 := twist_act_pos bₘ (bᵢ + aₘ - aₖ) (bᵢ + aₘ + bₘ - aₖ)
    (by simp [aₘ, aₖ, bᵢ, bₘ, hmk.symm]) (by abel)
  have s4 := twist_act_neg (aₘ - aₖ) (bᵢ + aₘ + bₘ - aₖ) (bᵢ + bₘ)
    (by simp [aₘ, aₖ, bᵢ, bₘ, him, hik, hmk]) (by abel)
  rw [sp_mul_mulVec, sp_mul_mulVec, sp_mul_mulVec, s1, s2, s3, s4]

private lemma humphries_sub_bridge2 {g : ℕ} {i m : Fin g} (him : i ≠ m) :
    let T := @algebraicDehnTwist g
    (((T (meridianClass g m) * T (longitudeClass g m) *
        T (meridianClass g i - meridianClass g m) * T (longitudeClass g i) :
        TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
      Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ meridianClass g i =
      longitudeClass g i + longitudeClass g m := by
  dsimp only
  set aᵢ := meridianClass g i; set aₘ := meridianClass g m
  set bᵢ := longitudeClass g i; set bₘ := longitudeClass g m
  have s1 := twist_act_pos bᵢ aᵢ (aᵢ + bᵢ) (by simp [aᵢ, bᵢ]) rfl
  have s2 := twist_act_neg (aᵢ - aₘ) (aᵢ + bᵢ) (bᵢ + aₘ)
    (by simp [aᵢ, aₘ, bᵢ, him]) (by abel)
  have s3 := twist_act_pos bₘ (bᵢ + aₘ) (bᵢ + aₘ + bₘ) (by simp [aₘ, bᵢ, bₘ]) rfl
  have s4 := twist_act_neg aₘ (bᵢ + aₘ + bₘ) (bᵢ + bₘ)
    (by simp [aₘ, bᵢ, bₘ, him]) (by abel)
  rw [sp_mul_mulVec, sp_mul_mulVec, sp_mul_mulVec, s1, s2, s3, s4]

private lemma meridian_sub_mem_humphries_of_lt {g : ℕ} (i : Fin g) :
    ∀ k : ℕ, ∀ hk : k < g, i.val < k →
      algebraicDehnTwist (meridianClass g i - meridianClass g ⟨k, hk⟩) ∈
        Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦
            algebraicDehnTwist (humphriesHomologyClass g idx)) := by
  intro k
  induction k with
  | zero => intro hk hik; omega
  | succ m ih =>
    intro hm hik
    have hmem := humphriesGenerator_mem g
    by_cases him : i.val = m
    · have hidx := hmem (Sum.inr (Sum.inr ⟨m, by omega⟩))
      have heq : humphriesHomologyClass g (Sum.inr (Sum.inr ⟨m, by omega⟩)) =
          meridianClass g i - meridianClass g ⟨m + 1, hm⟩ := by
        simp only [humphriesHomologyClass_inr_inr]
        congr 1
        exact congrArg (meridianClass g) (Fin.ext him.symm)
      rwa [heq] at hidx
    · have him_lt : i.val < m := by omega
      let mFin : Fin g := ⟨m, by omega⟩
      let kFin : Fin g := ⟨m + 1, hm⟩
      let T := @algebraicDehnTwist g
      let a := meridianClass g
      let b := longitudeClass g
      have hd := ih (by omega) him_lt
      have haᵢ := meridian_mem_humphries g i.val i.isLt
      have haₘ := meridian_mem_humphries g m (by omega)
      have hbᵢ := hmem (Sum.inr (Sum.inl i))
      have hbₘ := hmem (Sum.inr (Sum.inl mFin))
      have hcₘ := hmem (Sum.inr (Sum.inr ⟨m, by omega⟩))
      have him' : i ≠ mFin := fun h ↦ by have := Fin.mk.inj h; omega
      have hik' : i ≠ kFin := fun h ↦ by have := Fin.mk.inj h; omega
      have hmk' : mFin ≠ kFin := fun h ↦ by have := Fin.mk.inj h; omega
      let f₁ := T (a mFin - a kFin) * T (b mFin) * T (a i - a mFin) * T (b i)
      let f₂ := T (a mFin) * T (b mFin) * T (a i - a mFin) * T (b i)
      have hf₁ : f₁ ∈ Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦ T (humphriesHomologyClass g idx)) := by
        repeat first | apply Subgroup.mul_mem | assumption
      have hf₂ : f₂ ∈ Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦ T (humphriesHomologyClass g idx)) := by
        repeat first | apply Subgroup.mul_mem | assumption
      exact twist_mem_of_common_image (b i + b mFin) hf₁ hf₂ haᵢ
        (humphries_sub_bridge1 him' hik' hmk') (humphries_sub_bridge2 him')

private lemma meridian_add_longitude_mem_humphries {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    algebraicDehnTwist (meridianClass g i + longitudeClass g j) ∈
      Subgroup.closure
        (Set.range fun idx : HumphriesCurveIndex g ↦
          algebraicDehnTwist (humphriesHomologyClass g idx)) := by
  have hsub :
      algebraicDehnTwist (meridianClass g i - meridianClass g j) ∈
        Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦
            algebraicDehnTwist (humphriesHomologyClass g idx)) := by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact meridian_sub_mem_humphries_of_lt i j.val j.isLt hlt
    · exact absurd (Fin.ext heq) hij
    · have h := meridian_sub_mem_humphries_of_lt j i.val i.isLt hgt
      rwa [show meridianClass g j - meridianClass g i =
        -(meridianClass g i - meridianClass g j) by abel, algebraicDehnTwist_neg] at h
  have haⱼ := meridian_mem_humphries g j.val j.isLt
  have hbⱼ := humphriesGenerator_mem g (Sum.inr (Sum.inl j))
  let f := (algebraicDehnTwist (meridianClass g j))⁻¹ *
    (algebraicDehnTwist (longitudeClass g j))⁻¹
  have hf := Subgroup.mul_mem _ (Subgroup.inv_mem _ haⱼ) (Subgroup.inv_mem _ hbⱼ)
  have hact :
      (((f : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ (meridianClass g i - meridianClass g j) =
        meridianClass g i + longitudeClass g j := by
    dsimp only [f]
    have s1 := twist_inv_act_neg (longitudeClass g j) (meridianClass g i - meridianClass g j)
      (meridianClass g i - meridianClass g j + longitudeClass g j) (by simp [hij]) (by abel)
    have s2 := twist_inv_act_neg (meridianClass g j)
      (meridianClass g i - meridianClass g j + longitudeClass g j)
      (meridianClass g i + longitudeClass g j) (by simp) (by abel)
    rw [sp_mul_mulVec, s1, s2]
  rw [← hact, ← conj_algebraicDehnTwist]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hf hsub) (Subgroup.inv_mem _ hf)

end GenerationProof

/-- **Humphries--Lickorish generation of $\mathrm{Sp}_{2g}(\mathbb{Z})$**: for every genus
$g \ge 0$, the integral symplectic group `TauCeti.GLSymplecticFin g ℤ` is generated by the
algebraic Dehn twists along the Humphries--Lickorish curves. -/
theorem closure_humphriesDehnTwists_eq_top (g : ℕ) :
    Subgroup.closure
        (Set.range fun idx : HumphriesCurveIndex g ↦
          algebraicDehnTwist (humphriesHomologyClass g idx)) = ⊤ := by
  rw [eq_top_iff, ← TauCeti.GLSymplecticFin.closure_elementaryTransvectionSet_eq_top g,
    Subgroup.closure_le]
  intro A hA
  rw [TauCeti.GLSymplecticFin.mem_elementaryTransvectionSet_iff] at hA
  rcases hA with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact meridian_mem_humphries g i.val i.isLt
  · exact Subgroup.subset_closure ⟨Sum.inr (Sum.inl i), rfl⟩
  · exact meridian_add_longitude_mem_humphries hij

/-- Canonical multiplicative equivalence between `TauCeti.GLSymplecticFin g ℤ` and Mathlib's
`Matrix.symplecticGroup (Fin g) ℤ`. -/
@[expose]
def glSymplecticFinMulEquivSymplecticGroup (g : ℕ) :
    TauCeti.GLSymplecticFin g ℤ ≃* Matrix.symplecticGroup (Fin g) ℤ :=
  (TauCeti.GLSymplecticFin.mulEquivGLSymplectic g ℤ).trans
    (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ)

/-- Compatibility of `algebraicDehnTwistSp` with `glSymplecticFinMulEquivSymplecticGroup`. -/
@[simp]
theorem algebraicDehnTwistSp_eq_mulEquiv (g : ℕ) (a : Fin (g + g) → ℤ) :
    algebraicDehnTwistSp a = glSymplecticFinMulEquivSymplecticGroup g (algebraicDehnTwist a) :=
  rfl

/-- **Humphries--Lickorish generation in Mathlib's `Matrix.symplecticGroup (Fin g) ℤ`**: for
every genus $g \ge 0$, the symplectic group `Matrix.symplecticGroup (Fin g) ℤ` is generated by
the algebraic Dehn twists along the Humphries--Lickorish curves. -/
theorem closure_humphriesDehnTwistsSp_eq_top (g : ℕ) :
    Subgroup.closure
        (Set.range fun idx : HumphriesCurveIndex g ↦
          algebraicDehnTwistSp (humphriesHomologyClass g idx)) = ⊤ := by
  let e := glSymplecticFinMulEquivSymplecticGroup g
  have hrange :
      (Set.range fun idx : HumphriesCurveIndex g ↦
          algebraicDehnTwistSp (humphriesHomologyClass g idx)) =
        e.toMonoidHom '' Set.range fun idx : HumphriesCurveIndex g ↦
          algebraicDehnTwist (humphriesHomologyClass g idx) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, ← MonoidHom.map_closure, closure_humphriesDehnTwists_eq_top g, eq_top_iff]
  intro y _
  exact ⟨e.symm y, Subgroup.mem_top _, e.apply_symm_apply y⟩

/-- **Humphries--Lickorish Braid-Relation and $\mathrm{Sp}_{2g}(\mathbb{Z})$-Generation Theorem**:
For every genus $g \ge 2$, the $2g + 1$ Humphries--Lickorish curves have distinct primitive
homology classes in $(H_1(\Sigma_g; \mathbb{Z}), \omega)$, their algebraic Dehn twists satisfy
the Artin braid relation $T_u T_v T_u = T_v T_u T_v$ along adjacent pairs in the $E_{2g}$
intersection graph and commute along non-adjacent pairs, and they generate the full integral
symplectic group $\mathrm{Sp}_{2g}(\mathbb{Z})$ (both in `TauCeti.GLSymplecticFin g ℤ` and in
`Matrix.symplecticGroup (Fin g) ℤ`). -/
theorem dehnTwists_braidRelation_generateSp2g (g : ℕ) (hg : 2 ≤ g) :
    Fintype.card (HumphriesCurveIndex g) = 2 * g + 1 ∧
      (∀ idx : HumphriesCurveIndex g, IsPrimitiveClass g (humphriesHomologyClass g idx)) ∧
      Function.Injective (humphriesHomologyClass g) ∧
      (∀ u v : HumphriesCurveIndex g,
        (HumphriesAdjacent g u v →
          algebraicDehnTwist (humphriesHomologyClass g u) *
              algebraicDehnTwist (humphriesHomologyClass g v) *
              algebraicDehnTwist (humphriesHomologyClass g u) =
            algebraicDehnTwist (humphriesHomologyClass g v) *
              algebraicDehnTwist (humphriesHomologyClass g u) *
              algebraicDehnTwist (humphriesHomologyClass g v)) ∧
        (¬ HumphriesAdjacent g u v →
          algebraicDehnTwist (humphriesHomologyClass g u) *
              algebraicDehnTwist (humphriesHomologyClass g v) =
            algebraicDehnTwist (humphriesHomologyClass g v) *
              algebraicDehnTwist (humphriesHomologyClass g u))) ∧
      Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦
            algebraicDehnTwist (humphriesHomologyClass g idx)) = ⊤ ∧
      Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex g ↦
            algebraicDehnTwistSp (humphriesHomologyClass g idx)) = ⊤ :=
  ⟨card_humphriesCurveIndex hg,
   isPrimitiveClass_humphriesHomologyClass g,
   humphriesHomologyClass_injective g,
   fun _ _ ↦ ⟨algebraicDehnTwist_humphries_braid, algebraicDehnTwist_humphries_comm⟩,
   closure_humphriesDehnTwists_eq_top g,
   closure_humphriesDehnTwistsSp_eq_top g⟩

/-! ### 4. Non-Vacuity Witnesses for Genera $g = 1, 2, 3$ -/

/-- Non-vacuity witness for genus $g = 1$: the $2$ Humphries twists $T_{a_0}, T_{b_0}$ are
primitive, non-commuting, satisfy the Artin braid relation $T_{a_0} T_{b_0} T_{a_0} =
T_{b_0} T_{a_0} T_{b_0}$, and generate $\mathrm{Sp}_2(\mathbb{Z})$. -/
theorem dehnTwist_witness_genus_one :
    Fintype.card (HumphriesCurveIndex 1) = 2 ∧
      IsPrimitiveClass 1 (meridianClass 1 0) ∧
      IsPrimitiveClass 1 (longitudeClass 1 0) ∧
      algebraicDehnTwist (meridianClass 1 0) * algebraicDehnTwist (longitudeClass 1 0) ≠
        algebraicDehnTwist (longitudeClass 1 0) * algebraicDehnTwist (meridianClass 1 0) ∧
      algebraicDehnTwist (meridianClass 1 0) * algebraicDehnTwist (longitudeClass 1 0) *
          algebraicDehnTwist (meridianClass 1 0) =
        algebraicDehnTwist (longitudeClass 1 0) * algebraicDehnTwist (meridianClass 1 0) *
          algebraicDehnTwist (longitudeClass 1 0) ∧
      Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex 1 ↦
            algebraicDehnTwist (humphriesHomologyClass 1 idx)) = ⊤ := by
  refine ⟨card_humphriesCurveIndex_one, isPrimitiveClass_meridian 1 0,
    isPrimitiveClass_longitude 1 0, ?_, ?_, closure_humphriesDehnTwists_eq_top 1⟩
  · rw [ne_eq, algebraicDehnTwist_comm_iff, sympIntersectionForm_meridian_longitude]
    decide
  · refine algebraicDehnTwist_braid ?_
    rw [sympIntersectionForm_meridian_longitude]
    decide

/-- Non-vacuity witness for genus $g = 2$: the $5 = 2(2) + 1$ Humphries curves
$a_0, a_1, b_0, b_1, c_0 = a_0 - a_1$ are distinct and primitive, $T_{c_0}$ braids with both
$T_{b_0}$ and $T_{b_1}$, $T_{a_0}$ commutes with $T_{b_1}$, and the $5$ twists generate
$\mathrm{Sp}_4(\mathbb{Z})$. -/
theorem dehnTwist_witness_genus_two :
    Fintype.card (HumphriesCurveIndex 2) = 5 ∧
      IsPrimitiveClass 2 (meridianClass 2 0 - meridianClass 2 1) ∧
      algebraicDehnTwist (meridianClass 2 0 - meridianClass 2 1) *
          algebraicDehnTwist (longitudeClass 2 1) *
          algebraicDehnTwist (meridianClass 2 0 - meridianClass 2 1) =
        algebraicDehnTwist (longitudeClass 2 1) *
          algebraicDehnTwist (meridianClass 2 0 - meridianClass 2 1) *
          algebraicDehnTwist (longitudeClass 2 1) ∧
      algebraicDehnTwist (meridianClass 2 0) * algebraicDehnTwist (longitudeClass 2 1) =
        algebraicDehnTwist (longitudeClass 2 1) * algebraicDehnTwist (meridianClass 2 0) ∧
      Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex 2 ↦
            algebraicDehnTwist (humphriesHomologyClass 2 idx)) = ⊤ := by
  refine ⟨by decide, isPrimitiveClass_meridian_sub (by decide), ?_, ?_,
    closure_humphriesDehnTwists_eq_top 2⟩
  · refine algebraicDehnTwist_braid ?_
    rw [map_sub, LinearMap.sub_apply, sympIntersectionForm_meridian_longitude,
      sympIntersectionForm_meridian_longitude]
    decide
  · rw [algebraicDehnTwist_comm_iff, sympIntersectionForm_meridian_longitude]
    decide

/-- Non-vacuity witness for genus $g = 3$: the $7 = 2(3) + 1$ Humphries curves
$a_0, a_1, b_0, b_1, b_2, c_0, c_1$ are distinct and primitive, $T_{c_1}$ braids with $T_{b_2}$
and commutes with $T_{b_0}$, the non-generator meridian twist $T_{a_2}$ lies in the generated
subgroup, and the $7$ twists generate $\mathrm{Sp}_6(\mathbb{Z})$. -/
theorem dehnTwist_witness_genus_three :
    Fintype.card (HumphriesCurveIndex 3) = 7 ∧
      IsPrimitiveClass 3 (meridianClass 3 1 - meridianClass 3 2) ∧
      algebraicDehnTwist (meridianClass 3 1 - meridianClass 3 2) *
          algebraicDehnTwist (longitudeClass 3 2) *
          algebraicDehnTwist (meridianClass 3 1 - meridianClass 3 2) =
        algebraicDehnTwist (longitudeClass 3 2) *
          algebraicDehnTwist (meridianClass 3 1 - meridianClass 3 2) *
          algebraicDehnTwist (longitudeClass 3 2) ∧
      algebraicDehnTwist (meridianClass 3 1 - meridianClass 3 2) *
          algebraicDehnTwist (longitudeClass 3 0) =
        algebraicDehnTwist (longitudeClass 3 0) *
          algebraicDehnTwist (meridianClass 3 1 - meridianClass 3 2) ∧
      algebraicDehnTwist (meridianClass 3 2) ∈
        Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex 3 ↦
            algebraicDehnTwist (humphriesHomologyClass 3 idx)) ∧
      Subgroup.closure
          (Set.range fun idx : HumphriesCurveIndex 3 ↦
            algebraicDehnTwist (humphriesHomologyClass 3 idx)) = ⊤ := by
  refine ⟨by decide, isPrimitiveClass_meridian_sub (by decide), ?_, ?_,
    meridian_mem_humphries 3 2 (by decide), closure_humphriesDehnTwists_eq_top 3⟩
  · refine algebraicDehnTwist_braid ?_
    rw [map_sub, LinearMap.sub_apply, sympIntersectionForm_meridian_longitude,
      sympIntersectionForm_meridian_longitude]
    decide
  · rw [algebraicDehnTwist_comm_iff, map_sub, LinearMap.sub_apply,
      sympIntersectionForm_meridian_longitude, sympIntersectionForm_meridian_longitude]
    decide

end PaperLib.LowDimTopology.Surface

end
