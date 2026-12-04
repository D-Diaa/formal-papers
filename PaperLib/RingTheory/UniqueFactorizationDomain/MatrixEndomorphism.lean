module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Endomorphisms of Matrix Rings over Unique Factorization Domains

Over a unique factorization domain $R$ (and more generally any GCD domain $R$) and for any finite
index type $m$ (including $m = \emptyset$), every unital ring endomorphism
$\varphi : \mathrm{M}_m(R) \to \mathrm{M}_m(R)$ decomposes as entrywise application of a scalar
ring endomorphism $\varphi_c : R \to R$ followed by inner conjugation by an invertible matrix
$G \in \mathrm{GL}_m(R)$:
$$\varphi(A) = G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}.$$
When $m$ is nonempty, $\varphi_c$ is uniquely determined and $G$ is uniquely determined up to
multiplication by scalar units $u \in R^\times$ (projective uniqueness in $\mathrm{PGL}_m(R)$), and
for every $m$ the trace satisfies $\mathrm{tr}(\varphi(A)) = \varphi_c(\mathrm{tr}(A))$.

When $R$ is a commutative $k$-algebra, every $k$-algebra endomorphism of $\mathrm{M}_m(R)$ induces
a $k$-algebra endomorphism $\psi_c : R \to R$ and acts by pure inner conjugation on matrices with
entries from $k$. Transporting across a finite $R$-basis of an $R$-module $M$ yields the
corresponding structure theorem for $k$-algebra endomorphisms of $\mathrm{End}_R(M)$, including
preservation of the center $R \cdot \mathrm{id}_M$, pure inner conjugation on $k$-rational
operators, and trace compatibility $\mathrm{Tr}_{M/R}(\Phi(f)) = \psi_c(\mathrm{Tr}_{M/R}(f))$.

When unique factorization (and the GCD property) fails, non-free rank-$1$ projective $R$-modules
$P$ satisfying $P \oplus P \simeq R^2$ produce idempotents in $\mathrm{M}_2(R)$ that are not
conjugate to $E_{0,0}$, giving rise to $\mathbb{Z}[\sqrt{-5}]$-algebra automorphisms of
$\mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$ that are not of the form
$A \mapsto G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}$.

## Main declarations

- `PaperLib.Matrix.trace_units_conj_map`, `PaperLib.Matrix.trace_eq_of_units_conj_map`: trace
  equivariance $\mathrm{tr}(G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}) =
  \varphi_c(\mathrm{tr}(A))$ over any commutative ring.
- `PaperLib.Matrix.units_eq_scalar_mul_iff_val_eq_smul`,
  `PaperLib.Matrix.ringHom_eq_of_units_conj_map_eq`,
  `PaperLib.Matrix.exists_units_smul_of_units_conj_map_eq`,
  `PaperLib.Matrix.units_conj_map_eq_iff`,
  `PaperLib.Matrix.units_conj_map_eq_iff_units_scalar`: uniqueness of $\varphi_c$, projective
  uniqueness of $G$ up to $R^\times$, and exact `iff` characterization for equality of conjugated
  entrywise endomorphisms when $m$ is nonempty.
- `PaperLib.Matrix.exists_ringHom_conj_of_conj_single`,
  `PaperLib.Matrix.exists_primitive_fixed_vec_of_isGCDMonoid`: centralizer extraction of
  $\varphi_c$ from conjugated matrix units over any commutative ring, and existence of a primitive
  fixed vector in $R^m$ for any nonzero idempotent matrix over a GCD domain.
- `PaperLib.Matrix.exists_units_ringHom_conj_of_isGCDMonoid`,
  `PaperLib.Matrix.exists_units_ringHom_conj_of_uniqueFactorizationMonoid`: inner-entrywise
  decomposition of every ring endomorphism of $\mathrm{M}_m(R)$ over GCD domains and unique
  factorization domains for arbitrary finite index types $m$.
- `PaperLib.Matrix.map_algHom_map_algebraMap`,
  `PaperLib.Matrix.map_algHom_eq_self_of_mem_range`,
  `PaperLib.Matrix.exists_units_algHom_conj_of_isGCDMonoid`,
  `PaperLib.Matrix.exists_units_algHom_conj_of_uniqueFactorizationMonoid`: $k$-algebra refinement
  and pure inner conjugation on $k$-rational matrices.
- `PaperLib.Module.End.exists_units_algHom_conj_of_isGCDMonoid`,
  `PaperLib.Module.End.exists_units_algHom_conj_of_uniqueFactorizationMonoid`: finite-free module
  endomorphism bridge via `LinearMap.toMatrixAlgEquiv` with scalar-action, $k$-rational
  conjugation, and `LinearMap.trace` compatibility.
- `PaperLib.Matrix.polyShiftRingHom`, `PaperLib.Matrix.polyShearUnit`,
  `PaperLib.Matrix.polyShearShiftEnd`,
  `PaperLib.Matrix.exists_nontrivial_units_ringHom_conj_polynomial_int`: explicit nontrivial
  non-scalar, non-identity witness over $\mathbb{Z}[X]$.
- `PaperLib.Zsqrtd.isDomain_of_neg`, `PaperLib.Zsqrtd.instIsDomainNegFive`,
  `PaperLib.Matrix.zsqrtdNegFiveMatrixUnit`, `PaperLib.Matrix.zsqrtdNegFiveMatAlgEquiv`,
  `PaperLib.Matrix.not_exists_units_ringHom_conj_zsqrtdNegFive`,
  `PaperLib.Zsqrtd.not_isGCDMonoid_neg_five`,
  `PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_neg_five`: explicit
  $\mathbb{Z}[\sqrt{-5}]$-algebra automorphism of $\mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$ refuting
  inner-entrywise decomposition when the UFD/GCD hypothesis is dropped.
-/

public section

namespace PaperLib

namespace Matrix

open _root_.Matrix

/-! ### 1. Trace equivariance and projective uniqueness over commutative rings -/

section TraceAndUniqueness
variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

private lemma map_scalar_ringHom {S : Type*} [Semiring S] (f : R →+* S) (r : R) :
    (Matrix.scalar m r).map f = Matrix.scalar m (f r) := by
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite f]

private lemma algebraMap_eq_scalar {k : Type*} [CommRing k] [Algebra k R] (c : k) :
    algebraMap k (Matrix m m R) c = Matrix.scalar m (algebraMap k R c) := by
  ext i j
  simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply]

/-- **Trace invariance under conjugated entrywise endomorphisms**: conjugating
$A.\mathrm{map}(\varphi_c)$ by $G \in \mathrm{M}_m(R)^\times$ transforms the trace via
$\varphi_c$. -/
@[grind =]
theorem trace_units_conj_map (G : (Matrix m m R)ˣ) (φ_c : R →+* R) (A : Matrix m m R) :
    ((G : Matrix m m R) * A.map φ_c * (↑G⁻¹ : Matrix m m R)).trace = φ_c A.trace := by
  rw [trace_units_conj, ← AddMonoidHom.map_trace]

/-- If $\varphi(A) = G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}$, then
$\mathrm{tr}(\varphi(A)) = \varphi_c(\mathrm{tr}(A))$. -/
theorem trace_eq_of_units_conj_map {φ : Matrix m m R →+* Matrix m m R}
    {G : (Matrix m m R)ˣ} {φ_c : R →+* R} {A : Matrix m m R}
    (hA : φ A = (G : Matrix m m R) * A.map φ_c * (↑G⁻¹ : Matrix m m R)) :
    (φ A).trace = φ_c A.trace := by
  rw [hA, trace_units_conj_map]

/-- Left multiplication of $G_1 \in \mathrm{M}_m(R)^\times$ by the scalar matrix unit of
$u \in R^\times$ is equivalent to scaling the underlying matrix by $(u : R)$. -/
theorem units_eq_scalar_mul_iff_val_eq_smul {G₁ G₂ : (Matrix m m R)ˣ} {u : Rˣ} :
    G₂ = Units.map (Matrix.scalar m).toMonoidHom u * G₁ ↔
      (G₂ : Matrix m m R) = (u : R) • (G₁ : Matrix m m R) := by
  rw [Units.ext_iff]
  simp only [Units.val_mul, Units.coe_map]
  have hsc : Matrix.scalar m (u : R) * (G₁ : Matrix m m R) = (u : R) • (G₁ : Matrix m m R) := by
    ext i j
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  exact Iff.of_eq (congrArg ((G₂ : Matrix m m R) = ·) hsc)

/-- **Uniqueness of the scalar ring endomorphism**: when $m$ is nonempty, if $(G_1, \varphi_1)$ and
$(G_2, \varphi_2)$ induce the same endomorphism on $\mathrm{M}_m(R)$, then
$\varphi_1 = \varphi_2$. -/
theorem ringHom_eq_of_units_conj_map_eq [Nonempty m]
    {G₁ G₂ : (Matrix m m R)ˣ} {φ₁ φ₂ : R →+* R}
    (h : ∀ A : Matrix m m R,
      (G₁ : Matrix m m R) * A.map φ₁ * (↑G₁⁻¹ : Matrix m m R) =
        (G₂ : Matrix m m R) * A.map φ₂ * (↑G₂⁻¹ : Matrix m m R)) :
    φ₁ = φ₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  ext r
  have htr := congrArg trace (h (single i₀ i₀ r))
  have hsingle : (single i₀ i₀ r).trace = r := by simp [trace]
  rwa [trace_units_conj_map, trace_units_conj_map, hsingle] at htr

/-- **Projective uniqueness of the conjugating unit**: if $(G_1, \varphi_c)$ and $(G_2, \varphi_c)$
induce the same endomorphism on $\mathrm{M}_m(R)$, then $G_2 = u \cdot G_1$ for some
$u \in R^\times$. -/
theorem exists_units_smul_of_units_conj_map_eq
    {G₁ G₂ : (Matrix m m R)ˣ} {φ_c : R →+* R}
    (h : ∀ A : Matrix m m R,
      (G₁ : Matrix m m R) * A.map φ_c * (↑G₁⁻¹ : Matrix m m R) =
        (G₂ : Matrix m m R) * A.map φ_c * (↑G₂⁻¹ : Matrix m m R)) :
    ∃ u : Rˣ, (G₂ : Matrix m m R) = (u : R) • (G₁ : Matrix m m R) := by
  let H : (Matrix m m R)ˣ := G₁⁻¹ * G₂
  have hcomm_single : ∀ i j : m, Commute (single i j (1 : R)) (H : Matrix m m R) := fun i j ↦ by
    rw [Commute, SemiconjBy]
    have hij := h (single i j 1)
    rw [map_single, map_one] at hij
    have hmul := congrArg (fun X ↦ (↑G₁⁻¹ : Matrix m m R) * X * (G₂ : Matrix m m R)) hij
    change single i j (1 : R) * ((↑G₁⁻¹ : Matrix m m R) * (G₂ : Matrix m m R)) =
      ((↑G₁⁻¹ : Matrix m m R) * (G₂ : Matrix m m R)) * single i j 1
    calc
      single i j (1 : R) * ((↑G₁⁻¹ : Matrix m m R) * (G₂ : Matrix m m R))
        = ((↑G₁⁻¹ : Matrix m m R) * (G₁ : Matrix m m R)) * single i j 1 *
            ((↑G₁⁻¹ : Matrix m m R) * (G₂ : Matrix m m R)) := by rw [Units.inv_mul, Matrix.one_mul]
      _ = (↑G₁⁻¹ : Matrix m m R) * ((G₁ : Matrix m m R) * single i j 1 *
            (↑G₁⁻¹ : Matrix m m R)) * (G₂ : Matrix m m R) := by simp only [Matrix.mul_assoc]
      _ = (↑G₁⁻¹ : Matrix m m R) * ((G₂ : Matrix m m R) * single i j 1 *
            (↑G₂⁻¹ : Matrix m m R)) * (G₂ : Matrix m m R) := hmul
      _ = ((↑G₁⁻¹ : Matrix m m R) * (G₂ : Matrix m m R)) * single i j 1 *
            ((↑G₂⁻¹ : Matrix m m R) * (G₂ : Matrix m m R)) := by simp only [Matrix.mul_assoc]
      _ = ((↑G₁⁻¹ : Matrix m m R) * (G₂ : Matrix m m R)) * single i j 1 := by
            rw [Units.inv_mul, Matrix.mul_one]
  have hmem : H ∈ Subgroup.center (GL m R) := by
    rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    exact mem_range_scalar_iff_commute_single'.mpr hcomm_single
  rw [GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, units_eq_scalar_mul_iff_val_eq_smul.mp ?_⟩
  have hG₂ : G₂ = G₁ * H := by simp [H]
  rw [hG₂, ← hu]
  ext i j
  simp only [Units.val_mul, Units.coe_map]
  exact congrFun (congrFun
    (Matrix.scalar_comm (u : R) (Commute.all _) (G₁ : Matrix m m R)).symm i) j

/-- **Exact characterization of equal conjugated entrywise endomorphisms**: for nonempty finite $m$,
$(G_1, \varphi_1)$ and $(G_2, \varphi_2)$ induce the same endomorphism of $\mathrm{M}_m(R)$ if and
only if $\varphi_1 = \varphi_2$ and $G_2 = u \cdot G_1$ for some $u \in R^\times$. -/
theorem units_conj_map_eq_iff [Nonempty m]
    {G₁ G₂ : (Matrix m m R)ˣ} {φ₁ φ₂ : R →+* R} :
    (∀ A : Matrix m m R,
      (G₁ : Matrix m m R) * A.map φ₁ * (↑G₁⁻¹ : Matrix m m R) =
        (G₂ : Matrix m m R) * A.map φ₂ * (↑G₂⁻¹ : Matrix m m R)) ↔
      φ₁ = φ₂ ∧ ∃ u : Rˣ, (G₂ : Matrix m m R) = (u : R) • (G₁ : Matrix m m R) := by
  constructor
  · intro h
    have hφ : φ₁ = φ₂ := ringHom_eq_of_units_conj_map_eq h
    subst hφ
    exact ⟨rfl, exists_units_smul_of_units_conj_map_eq h⟩
  · rintro ⟨rfl, u, hu⟩ A
    have hG₂_inv : (↑G₂⁻¹ : Matrix m m R) = (↑u⁻¹ : R) • (↑G₁⁻¹ : Matrix m m R) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, Units.mul_inv, one_smul]
    rw [hu, hG₂_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul,
      one_smul]

/-- Multiplicative unit-group formulation of `PaperLib.Matrix.units_conj_map_eq_iff` via
`Units.map (Matrix.scalar m).toMonoidHom`. -/
theorem units_conj_map_eq_iff_units_scalar [Nonempty m]
    {G₁ G₂ : (Matrix m m R)ˣ} {φ₁ φ₂ : R →+* R} :
    (∀ A : Matrix m m R,
      (G₁ : Matrix m m R) * A.map φ₁ * (↑G₁⁻¹ : Matrix m m R) =
        (G₂ : Matrix m m R) * A.map φ₂ * (↑G₂⁻¹ : Matrix m m R)) ↔
      φ₁ = φ₂ ∧ ∃ u : Rˣ, G₂ = Units.map (Matrix.scalar m).toMonoidHom u * G₁ := by
  rw [units_conj_map_eq_iff]
  simp_rw [units_eq_scalar_mul_iff_val_eq_smul]

/-- **Centralizer extraction of the scalar endomorphism**: over any commutative ring $R$ and
nonempty finite index type $m$, if a ring endomorphism $\varphi$ of $\mathrm{M}_m(R)$ sends every
matrix unit $E_{i,j}$ to $G \cdot E_{i,j} \cdot G^{-1}$, then $\varphi$ preserves the center and
admits a scalar endomorphism $\varphi_c : R \to R$ such that
$\varphi(A) = G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}$ for all $A \in \mathrm{M}_m(R)$. -/
theorem exists_ringHom_conj_of_conj_single [Nonempty m]
    {φ : Matrix m m R →+* Matrix m m R} {G : (Matrix m m R)ˣ}
    (hF_conj : ∀ i j : m,
      φ (single i j 1) = (G : Matrix m m R) * single i j 1 * (↑G⁻¹ : Matrix m m R)) :
    ∃ φ_c : R →+* R,
      ∀ A : Matrix m m R, φ A = (G : Matrix m m R) * A.map φ_c * (↑G⁻¹ : Matrix m m R) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let ψ : R →+* Matrix m m R :=
    { toFun := fun r ↦ (↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) * (G : Matrix m m R)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [map_mul]
        calc
          (↑G⁻¹ : Matrix m m R) * (φ (Matrix.scalar m x) * φ (Matrix.scalar m y)) *
              (G : Matrix m m R)
            = (↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m x) *
                ((G : Matrix m m R) * (↑G⁻¹ : Matrix m m R)) *
                φ (Matrix.scalar m y) * (G : Matrix m m R) := by
                simp only [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc]
          _ = ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m x) * (G : Matrix m m R)) *
                ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m y) * (G : Matrix m m R)) := by
                simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul] }
  have hψ_scalar : ∀ r : R, ψ r ∈ Set.range (Matrix.scalar m) := fun r ↦ by
    rw [mem_range_scalar_iff_commute_single']
    intro i j
    rw [Commute, SemiconjBy]
    have hφ_comm : φ (Matrix.scalar m r) * φ (single i j 1) =
        φ (single i j 1) * φ (Matrix.scalar m r) := by
      rw [← map_mul, ← map_mul, Matrix.scalar_comm r (Commute.all r) (single i j 1)]
    rw [hF_conj i j] at hφ_comm
    change single i j (1 : R) * ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) *
        (G : Matrix m m R)) =
      ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) * (G : Matrix m m R)) * single i j 1
    calc
      single i j (1 : R) * ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) * (G : Matrix m m R))
        = (↑G⁻¹ : Matrix m m R) * ((G : Matrix m m R) * single i j 1 *
            (↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r)) * (G : Matrix m m R) := by
            simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (↑G⁻¹ : Matrix m m R) * (φ (Matrix.scalar m r) * ((G : Matrix m m R) * single i j 1 *
            (↑G⁻¹ : Matrix m m R))) * (G : Matrix m m R) := by rw [hφ_comm]
      _ = ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) * (G : Matrix m m R)) *
            single i j 1 := by simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hψ_eq : ∀ r : R, ψ r = Matrix.scalar m (ψ r i₀ i₀) := fun r ↦ by
    obtain ⟨c, hc⟩ := hψ_scalar r
    have hc0 : ψ r i₀ i₀ = c := by rw [← hc, scalar_apply, diagonal_apply_eq]
    rw [hc0, hc]
  let φ_c : R →+* R :=
    { toFun := fun r ↦ ψ r i₀ i₀
      map_one' := by rw [ψ.map_one, one_apply_eq]
      map_mul' := fun x y ↦ by
        have hm : Matrix.scalar m (ψ (x * y) i₀ i₀) =
            Matrix.scalar m (ψ x i₀ i₀ * ψ y i₀ i₀) := by
          rw [← hψ_eq (x * y), ψ.map_mul, map_mul, ← hψ_eq x, ← hψ_eq y]
        simpa using congrFun (congrFun hm i₀) i₀
      map_zero' := by rw [ψ.map_zero, Matrix.zero_apply]
      map_add' := fun x y ↦ by rw [ψ.map_add, Matrix.add_apply] }
  have hφ_scalar : ∀ r : R,
      φ (Matrix.scalar m r) =
        (G : Matrix m m R) * Matrix.scalar m (φ_c r) * (↑G⁻¹ : Matrix m m R) := fun r ↦ by
    have h1 : (↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) * (G : Matrix m m R) =
        Matrix.scalar m (φ_c r) := hψ_eq r
    calc
      φ (Matrix.scalar m r)
        = (G : Matrix m m R) * ((↑G⁻¹ : Matrix m m R) * φ (Matrix.scalar m r) *
            (G : Matrix m m R)) * (↑G⁻¹ : Matrix m m R) := by
            simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (↑G⁻¹ : Matrix m m R),
              Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (G : Matrix m m R) * Matrix.scalar m (φ_c r) * (↑G⁻¹ : Matrix m m R) := by rw [h1]
  refine ⟨φ_c, fun A ↦ ?_⟩
  have hA_single : ∀ i j : m, ∀ r : R,
      φ (single i j r) = (G : Matrix m m R) * (single i j r).map φ_c * (↑G⁻¹ : Matrix m m R) := by
    intro i j r
    have hsr : single i j r = Matrix.scalar m r * single i j 1 := by
      ext a b
      rw [scalar_apply, diagonal_mul, single_apply, single_apply]
      split_ifs <;> simp
    rw [hsr, map_mul, Matrix.map_mul, hφ_scalar r, hF_conj i j, map_scalar_ringHom, map_single,
      map_one]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  change φ A = (G : Matrix m m R) * φ_c.mapMatrix A * (↑G⁻¹ : Matrix m m R)
  conv_lhs => rw [matrix_eq_sum_single A]
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hA_single i j (A i j)

end TraceAndUniqueness

/-! ### 2. Existence of inner-entrywise decomposition over GCD and unique factorization domains -/

section GCDAndUFDExistence
variable {m R : Type*} [Fintype m] [CommRing R] [IsDomain R]

/-- **Primitive fixed column of a nonzero idempotent over a GCD domain**: for any nonempty finite
index type $m$ and nonzero idempotent matrix $E \in \mathrm{M}_m(R)$ over a GCD domain $R$, there
exists a vector $r : m \to R$ fixed by $E$ whose coordinates have no non-unit common divisor. -/
theorem exists_primitive_fixed_vec_of_isGCDMonoid [IsGCDMonoid R] [Nonempty m]
    {E : Matrix m m R} (hE_idem : E * E = E) (hE_ne : E ≠ 0) :
    ∃ r : m → R, E *ᵥ r = r ∧ ∀ u : R, (∀ l : m, u ∣ r l) → IsUnit u := by
  classical
  obtain ⟨hnorm⟩ := nonempty_normalizedGCDMonoid_iff_isGCDMonoid.mpr ‹IsGCDMonoid R›
  have hex : ∃ i j : m, E i j ≠ 0 := by
    by_contra! hall
    exact hE_ne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨a₀, j₀, haj₀⟩ := hex
  let c : m → R := fun i ↦ E i j₀
  have hc_idem : E *ᵥ c = c := Matrix.ext_iff.mpr hE_idem |> fun h ↦
    funext fun i ↦ by simpa [mulVec, dotProduct, Matrix.mul_apply, c] using h i j₀
  obtain ⟨r, hcr, hr_gcd⟩ :=
    @Finset.extract_gcd R m _ hnorm Finset.univ c Finset.univ_nonempty
  set d : R := @Finset.gcd R m _ hnorm Finset.univ c
  have hd_ne : d ≠ 0 := fun hd0 ↦ haj₀ <| by
    have hca := hcr a₀ (Finset.mem_univ a₀)
    rwa [hd0, zero_mul] at hca
  have hc_eq : c = d • r := funext fun i ↦ hcr i (Finset.mem_univ i)
  have hr_fixed : E *ᵥ r = r := by
    have h1 : d • (E *ᵥ r) = d • r := by rw [← mulVec_smul, ← hc_eq, hc_idem, hc_eq]
    exact funext fun i ↦ mul_left_cancel₀ hd_ne (congrFun h1 i)
  refine ⟨r, hr_fixed, fun u hu ↦ ?_⟩
  have hu_dvd : u ∣ @Finset.gcd R m _ hnorm Finset.univ r :=
    @Finset.dvd_gcd R m _ hnorm Finset.univ r u fun l _ ↦ hu l
  rw [hr_gcd] at hu_dvd
  exact isUnit_of_dvd_one hu_dvd

variable [DecidableEq m]

private theorem exists_units_conj_single_of_isGCDMonoid [IsGCDMonoid R] [Nonempty m]
    (φ : Matrix m m R →+* Matrix m m R) :
    ∃ G : (Matrix m m R)ˣ,
      ∀ i j : m, φ (single i j 1) = (G : Matrix m m R) * single i j 1 * (↑G⁻¹ : Matrix m m R) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨hgcd⟩ := ‹IsGCDMonoid R›
  let F : m → m → Matrix m m R := fun i j ↦ φ (single i j 1)
  have hF_mul_same : ∀ i j l : m, F i j * F j l = F i l := fun i j l ↦ by
    dsimp only [F]; rw [← map_mul, single_mul_single_same, mul_one]
  have hF_mul_ne : ∀ {i j p q : m}, j ≠ p → F i j * F p q = 0 := fun hjp ↦ by
    dsimp only [F]; rw [← map_mul]; simp [hjp]
  have hFi₀_ne : F i₀ i₀ ≠ 0 := fun h0 ↦ by
    have hall : ∀ i : m, F i i = 0 := fun i ↦ by
      rw [← hF_mul_same i i₀ i, ← hF_mul_same i₀ i₀ i, h0, zero_mul, mul_zero]
    have h10 : (1 : Matrix m m R) = 0 := by
      rw [← φ.map_one, ← sum_single_one, map_sum, Finset.sum_eq_zero fun i _ ↦ hall i]
    have h10_entry : (1 : R) = 0 := by simpa using congrFun (congrFun h10 i₀) i₀
    exact one_ne_zero h10_entry
  obtain ⟨r, hr_fixed, hr_prim⟩ :=
    exists_primitive_fixed_vec_of_isGCDMonoid (hF_mul_same i₀ i₀ i₀) hFi₀_ne
  let v : m → m → R := fun j ↦ F j i₀ *ᵥ r
  have hFv_same : ∀ i j : m, F i j *ᵥ v j = v i := fun i j ↦ by
    dsimp only [v]; rw [mulVec_mulVec, hF_mul_same]
  have hFv_ne : ∀ {i j l : m}, j ≠ l → F i j *ᵥ v l = 0 := fun hjl ↦ by
    dsimp only [v]; rw [mulVec_mulVec, hF_mul_ne hjl, zero_mulVec]
  have hF_sum_eval : ∀ (g : m → R) (j : m), F i₀ j *ᵥ ∑ l : m, g l • v l = g j • r := fun g j ↦ by
    rw [mulVec_sum, Finset.sum_eq_single j]
    · rw [mulVec_smul, hFv_same, show v i₀ = r from hr_fixed]
    · intro b _ hbj; rw [mulVec_smul, hFv_ne hbj.symm, smul_zero]
    · intro hj_abs; exact False.elim (hj_abs (Finset.mem_univ j))
  let G₀ : Matrix m m R := (of v)ᵀ
  have hlin : LinearIndependent R G₀.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hact : g j • r = 0 := by
      rw [← hF_sum_eval g j, show (∑ l : m, g l • v l) = 0 from hg, mulVec_zero]
    by_contra hgj
    have hr0 : ∀ l : m, r l = 0 := fun l ↦ (mul_eq_zero.mp (congrFun hact l)).resolve_left hgj
    exact not_isUnit_zero (hr_prim 0 fun l ↦ by rw [hr0 l])
  have hdet_ne : G₀.det ≠ 0 :=
    nonsingular_iff_det_ne_zero.mp (Nonsingular.of_linearIndependent_col hlin)
  have hadj_dvd : ∀ j k : m, G₀.det ∣ G₀.adjugate j k := fun j k ↦ by
    let w : m → R := fun l ↦ G₀.adjugate l k
    have hsum_v : ∑ l : m, w l • v l = G₀.det • Pi.single k 1 := by
      ext i
      have hentry := congrFun (congrFun (mul_adjugate G₀) i) k
      simpa [G₀, mulVec, dotProduct, Matrix.mul_apply, w, Pi.single_apply, Matrix.one_apply,
        mul_comm, eq_comm] using hentry
    have hact : w j • r = G₀.det • (F i₀ j *ᵥ Pi.single k 1) := by
      rw [← hF_sum_eval w j, hsum_v, mulVec_smul]
    set u : R := @GCDMonoid.gcd R _ hgcd G₀.det (w j)
    obtain ⟨d', hd'⟩ : u ∣ G₀.det := @GCDMonoid.gcd_dvd_left R _ hgcd G₀.det (w j)
    obtain ⟨w', hw'⟩ : u ∣ w j := @GCDMonoid.gcd_dvd_right R _ hgcd G₀.det (w j)
    have hu_ne : u ≠ 0 := fun hu0 ↦ hdet_ne (by rw [hd', hu0, zero_mul])
    have hd'_rel : IsRelPrime d' w' := fun c hcd hcw ↦ by
      obtain ⟨z, hz⟩ : u * c ∣ u := @GCDMonoid.dvd_gcd R _ hgcd (u * c) (w j) G₀.det
        (hd' ▸ mul_dvd_mul_left u hcd) (hw' ▸ mul_dvd_mul_left u hcw)
      exact .of_mul_eq_one z (mul_left_cancel₀ hu_ne (by linear_combination -hz))
    have hd'_dvd_r : ∀ l : m, d' ∣ r l := fun l ↦ by
      have hl := congrFun hact l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      rw [hw', hd', mul_assoc, mul_assoc] at hl
      exact hd'_rel.dvd_of_dvd_mul_left ⟨_, mul_left_cancel₀ hu_ne hl⟩
    obtain ⟨u', hu'⟩ := (hr_prim d' hd'_dvd_r).exists_right_inv
    have hdet_dvd_u : G₀.det ∣ u := ⟨u', by rw [hd', mul_assoc, hu', mul_one]⟩
    exact hdet_dvd_u.trans ⟨w', hw'⟩
  choose H hH using hadj_dvd
  let H₀ : Matrix m m R := of H
  have hGH : G₀ * H₀ = 1 := by
    have hadj_eq : G₀.adjugate = G₀.det • H₀ := Matrix.ext fun j k ↦ hH j k
    have h1 : G₀.det • (G₀ * H₀) = G₀.det • (1 : Matrix m m R) := by
      rw [← Matrix.mul_smul, ← hadj_eq, mul_adjugate]
    exact Matrix.ext fun i j ↦ mul_left_cancel₀ hdet_ne (congrFun (congrFun h1 i) j)
  let G : (Matrix m m R)ˣ := ⟨G₀, H₀, hGH, mul_eq_one_comm.mp hGH⟩
  refine ⟨G, fun i j ↦ ?_⟩
  have h_eq_G : F i j * G₀ = G₀ * single i j 1 := Matrix.ext fun a b ↦ by
    have h_lhs : (F i j * G₀) a b = (F i j *ᵥ v b) a := by
      simp [G₀, Matrix.mul_apply, mulVec, dotProduct]
    rw [h_lhs]
    by_cases hjb : j = b
    · subst hjb; rw [hFv_same, mul_single_apply_same, mul_one]; rfl
    · rw [hFv_ne hjb, Pi.zero_apply]
      exact (mul_single_apply_of_ne (1 : R) i j a b (Ne.symm hjb) G₀).symm
  calc
    F i j = F i j * (G₀ * H₀) := by rw [hGH, Matrix.mul_one]
    _ = (G₀ * single i j 1) * H₀ := by rw [← Matrix.mul_assoc, h_eq_G]
    _ = (G : Matrix m m R) * single i j 1 * (↑G⁻¹ : Matrix m m R) := rfl

/-- **Inner-entrywise structure of matrix ring endomorphisms over GCD domains**: for any GCD domain
$R$ and any finite index type $m$ (allowing $m$ to be empty), every ring endomorphism
$\varphi : \mathrm{M}_m(R) \to \mathrm{M}_m(R)$ has the form
$\varphi(A) = G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}$ for some unit matrix
$G \in \mathrm{M}_m(R)^\times$ and ring endomorphism $\varphi_c : R \to R$. -/
theorem exists_units_ringHom_conj_of_isGCDMonoid [IsGCDMonoid R]
    (φ : Matrix m m R →+* Matrix m m R) :
    ∃ (G : (Matrix m m R)ˣ) (φ_c : R →+* R),
      ∀ A : Matrix m m R, φ A = (G : Matrix m m R) * A.map φ_c * (↑G⁻¹ : Matrix m m R) := by
  cases isEmpty_or_nonempty m with
  | inl hEmp => exact ⟨1, RingHom.id R, fun A ↦ Subsingleton.elim _ _⟩
  | inr hne =>
    obtain ⟨G, hG⟩ := @exists_units_conj_single_of_isGCDMonoid m R _ _ _ _ _ hne φ
    obtain ⟨φ_c, hφ_c⟩ := @exists_ringHom_conj_of_conj_single m R _ _ _ hne φ G hG
    exact ⟨G, φ_c, hφ_c⟩

/-- **Inner-entrywise structure of matrix ring endomorphisms over unique factorization domains**:
for any unique factorization domain $R$ and any finite index type $m$ (including $m = \emptyset$),
every ring endomorphism $\varphi : \mathrm{M}_m(R) \to \mathrm{M}_m(R)$ has the form
$\varphi(A) = G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}$ for some invertible matrix
$G \in \mathrm{M}_m(R)^\times$ and scalar ring endomorphism $\varphi_c : R \to R$. -/
theorem exists_units_ringHom_conj_of_uniqueFactorizationMonoid [UniqueFactorizationMonoid R]
    (φ : Matrix m m R →+* Matrix m m R) :
    ∃ (G : (Matrix m m R)ˣ) (φ_c : R →+* R),
      ∀ A : Matrix m m R, φ A = (G : Matrix m m R) * A.map φ_c * (↑G⁻¹ : Matrix m m R) :=
  exists_units_ringHom_conj_of_isGCDMonoid φ

end GCDAndUFDExistence

/-! ### 3. Algebra endomorphisms of matrix rings and finite free module endomorphism algebras -/

section AlgebraEndomorphisms
variable {k R m : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Entrywise application of a $k$-algebra endomorphism $\psi_c : R \to R$ fixes any matrix pushed
forward from $\mathrm{M}_m(k)$ along `algebraMap k R`. -/
@[grind =]
theorem map_algHom_map_algebraMap (ψ_c : R →ₐ[k] R) (B : Matrix m m k) :
    (B.map (algebraMap k R)).map ψ_c = B.map (algebraMap k R) := by
  ext i j
  simp

/-- Entrywise application of a $k$-algebra endomorphism $\psi_c : R \to R$ fixes any matrix
$A \in \mathrm{M}_m(R)$ whose entries lie in the image of `algebraMap k R`. -/
theorem map_algHom_eq_self_of_mem_range (ψ_c : R →ₐ[k] R) {A : Matrix m m R}
    (hA : ∀ i j : m, A i j ∈ Set.range (algebraMap k R)) :
    A.map ψ_c = A := by
  ext i j
  obtain ⟨c, hc⟩ := hA i j
  rw [map_apply, ← hc, ψ_c.commutes]

variable [Fintype m] [DecidableEq m] [IsDomain R]

/-- **$k$-Algebra Matrix Endomorphisms over GCD Domains**: for any commutative $k$-algebra $R$ that
is a GCD domain and any finite index type $m$, every $k$-algebra endomorphism
$\psi : \mathrm{M}_m(R) \to \mathrm{M}_m(R)$ has the form
$\psi(A) = G \cdot A.\mathrm{map}(\psi_c) \cdot G^{-1}$ for some $G \in \mathrm{M}_m(R)^\times$ and
$k$-algebra endomorphism $\psi_c : R \to R$; in particular, $\psi$ acts by pure inner conjugation by
$G$ on every matrix $B.\mathrm{map}(\mathrm{algebraMap}\;k\;R)$ with entries from $k$. -/
theorem exists_units_algHom_conj_of_isGCDMonoid [IsGCDMonoid R]
    (ψ : Matrix m m R →ₐ[k] Matrix m m R) :
    ∃ (G : (Matrix m m R)ˣ) (ψ_c : R →ₐ[k] R),
      (∀ A : Matrix m m R, ψ A = (G : Matrix m m R) * A.map ψ_c * (↑G⁻¹ : Matrix m m R)) ∧
        ∀ B : Matrix m m k,
          ψ (B.map (algebraMap k R)) =
            (G : Matrix m m R) * B.map (algebraMap k R) * (↑G⁻¹ : Matrix m m R) := by
  cases isEmpty_or_nonempty m with
  | inl hEmp =>
    exact ⟨1, AlgHom.id k R, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    obtain ⟨G, φ_c, hφ⟩ := exists_units_ringHom_conj_of_isGCDMonoid ψ.toRingHom
    have hψ_eq : ∀ A : Matrix m m R,
        ψ A = (G : Matrix m m R) * A.map φ_c * (↑G⁻¹ : Matrix m m R) := hφ
    have hcomm : ∀ c : k, φ_c (algebraMap k R c) = algebraMap k R c := fun c ↦ by
      have hlhs : ψ (Matrix.scalar m (algebraMap k R c)) = Matrix.scalar m (algebraMap k R c) := by
        rw [← algebraMap_eq_scalar, ψ.commutes]
      have hrhs : ψ (Matrix.scalar m (algebraMap k R c)) =
          Matrix.scalar m (φ_c (algebraMap k R c)) := by
        rw [hψ_eq, map_scalar_ringHom,
          ← Matrix.scalar_comm (φ_c (algebraMap k R c)) (Commute.all _) (G : Matrix m m R),
          Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      simpa using congrFun (congrFun (hrhs.symm.trans hlhs) i₀) i₀
    let ψ_c : R →ₐ[k] R := { φ_c with commutes' := hcomm }
    refine ⟨G, ψ_c, hψ_eq, fun B ↦ ?_⟩
    rw [hψ_eq (B.map (algebraMap k R)), show (B.map (algebraMap k R)).map φ_c =
      B.map (algebraMap k R) from map_algHom_map_algebraMap ψ_c B]

/-- **$k$-Algebra Matrix Endomorphisms over Unique Factorization Domains**: for any commutative
$k$-algebra $R$ that is a unique factorization domain and any finite index type $m$, every
$k$-algebra endomorphism $\psi : \mathrm{M}_m(R) \to \mathrm{M}_m(R)$ has the form
$\psi(A) = G \cdot A.\mathrm{map}(\psi_c) \cdot G^{-1}$ for some $G \in \mathrm{M}_m(R)^\times$ and
$k$-algebra endomorphism $\psi_c : R \to R$, and acts by pure inner conjugation on matrices pushed
forward from $\mathrm{M}_m(k)$. -/
theorem exists_units_algHom_conj_of_uniqueFactorizationMonoid [UniqueFactorizationMonoid R]
    (ψ : Matrix m m R →ₐ[k] Matrix m m R) :
    ∃ (G : (Matrix m m R)ˣ) (ψ_c : R →ₐ[k] R),
      (∀ A : Matrix m m R, ψ A = (G : Matrix m m R) * A.map ψ_c * (↑G⁻¹ : Matrix m m R)) ∧
        ∀ B : Matrix m m k,
          ψ (B.map (algebraMap k R)) =
            (G : Matrix m m R) * B.map (algebraMap k R) * (↑G⁻¹ : Matrix m m R) :=
  exists_units_algHom_conj_of_isGCDMonoid ψ

end AlgebraEndomorphisms

end Matrix

namespace Module.End

open _root_.Module

section FiniteFreeBridge
variable {k R M m : Type*} [CommRing k] [CommRing R] [IsDomain R] [Algebra k R]
variable [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable [Fintype m] [DecidableEq m]

/-- **Structure of $k$-Algebra Endomorphisms of $\mathrm{End}_R(M)$ over GCD Domains**: given a
finite $R$-basis $b$ of $M$ indexed by $m$ and a $k$-algebra endomorphism
$\Phi : \mathrm{End}_R(M) \to \mathrm{End}_R(M)$ over a GCD domain $R$, there exist an invertible
operator $G \in \mathrm{End}_R(M)^\times$ and a $k$-algebra endomorphism $\psi_c : R \to R$ such
that:
1. $\Phi(f) = G \cdot \mathrm{toLin}_b((\mathrm{toMatrix}_b(f)).\mathrm{map}(\psi_c)) \cdot G^{-1}$
   for every $f \in \mathrm{End}_R(M)$;
2. $\Phi(\mathrm{algebraMap}\;R\;\mathrm{End}_R(M)\;r) =
   \mathrm{algebraMap}\;R\;\mathrm{End}_R(M)\;(\psi_c(r))$ for every $r \in R$;
3. $\Phi(f) = G \cdot f \cdot G^{-1}$ whenever all entries of $\mathrm{toMatrix}_b(f)$ lie in
   $\mathrm{Set.range}(\mathrm{algebraMap}\;k\;R)$; and
4. $\mathrm{Tr}_{M/R}(\Phi(f)) = \psi_c(\mathrm{Tr}_{M/R}(f))$ for every $f \in \mathrm{End}_R(M)$.
-/
theorem exists_units_algHom_conj_of_isGCDMonoid [IsGCDMonoid R]
    (b : Module.Basis m R M) (Φ : Module.End R M →ₐ[k] Module.End R M) :
    ∃ (G : (Module.End R M)ˣ) (ψ_c : R →ₐ[k] R),
      (∀ f : Module.End R M,
        Φ f = (G : Module.End R M) *
          Matrix.toLin b b ((LinearMap.toMatrix b b f).map ψ_c) * (↑G⁻¹ : Module.End R M)) ∧
      (∀ r : R,
        Φ (algebraMap R (Module.End R M) r) = algebraMap R (Module.End R M) (ψ_c r)) ∧
      (∀ f : Module.End R M,
        (∀ i j : m, LinearMap.toMatrix b b f i j ∈ Set.range (algebraMap k R)) →
          Φ f = (G : Module.End R M) * f * (↑G⁻¹ : Module.End R M)) ∧
      ∀ f : Module.End R M, LinearMap.trace R M (Φ f) = ψ_c (LinearMap.trace R M f) := by
  have : IsScalarTower k R (Module.End R M) :=
    ⟨fun c r f ↦ LinearMap.ext fun x ↦ smul_assoc c r (f x)⟩
  have : IsScalarTower k R (Matrix m m R) :=
    ⟨fun c r A ↦ Matrix.ext fun i j ↦ smul_assoc c r (A i j)⟩
  let eR : Module.End R M ≃ₐ[R] Matrix m m R := LinearMap.toMatrixAlgEquiv b
  let ek : Module.End R M ≃ₐ[k] Matrix m m R := eR.restrictScalars k
  let ψ : Matrix m m R →ₐ[k] Matrix m m R := (ek.toAlgHom.comp Φ).comp ek.symm.toAlgHom
  obtain ⟨G_mat, ψ_c, hψ, _⟩ := Matrix.exists_units_algHom_conj_of_isGCDMonoid ψ
  let G : (Module.End R M)ˣ := Units.map eR.symm.toRingHom.toMonoidHom G_mat
  have heR_apply : ∀ f : Module.End R M, eR f = LinearMap.toMatrix b b f := fun _ ↦ rfl
  have heR_G : eR (G : Module.End R M) = (G_mat : Matrix m m R) :=
    eR.apply_symm_apply (G_mat : Matrix m m R)
  have heR_G_inv : eR (↑G⁻¹ : Module.End R M) = (↑G_mat⁻¹ : Matrix m m R) :=
    eR.apply_symm_apply (↑G_mat⁻¹ : Matrix m m R)
  have hΦ_mat : ∀ f : Module.End R M,
      eR (Φ f) = (G_mat : Matrix m m R) * (eR f).map ψ_c * (↑G_mat⁻¹ : Matrix m m R) := fun f ↦ by
    have h1 : ψ (eR f) = eR (Φ f) := by simp [ψ, ek]
    rw [← h1, hψ (eR f)]
  have hΦ_full : ∀ f : Module.End R M,
      Φ f = (G : Module.End R M) *
        Matrix.toLin b b ((LinearMap.toMatrix b b f).map ψ_c) * (↑G⁻¹ : Module.End R M) := fun f ↦
    eR.injective <| by
      rw [hΦ_mat f, map_mul, map_mul, heR_G, heR_G_inv, heR_apply, heR_apply,
        LinearMap.toMatrix_toLin]
  refine ⟨G, ψ_c, hΦ_full, ?_, ?_, ?_⟩
  · intro r
    apply eR.injective
    rw [hΦ_mat, eR.commutes, eR.commutes, Matrix.algebraMap_eq_scalar, Matrix.algebraMap_eq_scalar]
    have hmap_sc : (Matrix.scalar m r).map ψ_c = Matrix.scalar m (ψ_c r) :=
      Matrix.map_scalar_ringHom ψ_c.toRingHom r
    change (G_mat : Matrix m m R) * (Matrix.scalar m r).map ψ_c * (↑G_mat⁻¹ : Matrix m m R) =
      Matrix.scalar m (ψ_c r)
    rw [hmap_sc, ← Matrix.scalar_comm (ψ_c r) (Commute.all _) (G_mat : Matrix m m R),
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · intro f hf
    rw [hΦ_full f, Matrix.map_algHom_eq_self_of_mem_range ψ_c hf, Matrix.toLin_toMatrix]
  · intro f
    rw [LinearMap.trace_eq_matrix_trace R b (Φ f), LinearMap.trace_eq_matrix_trace R b f,
      ← heR_apply (Φ f), ← heR_apply f, hΦ_mat f]
    exact Matrix.trace_units_conj_map G_mat ψ_c.toRingHom (eR f)

/-- **Structure of $k$-Algebra Endomorphisms of $\mathrm{End}_R(M)$ over Unique Factorization
Domains**: given a finite $R$-basis $b$ of $M$ indexed by $m$ and a $k$-algebra endomorphism
$\Phi : \mathrm{End}_R(M) \to \mathrm{End}_R(M)$ over a unique factorization domain $R$, there exist
an invertible operator $G \in \mathrm{End}_R(M)^\times$ and a $k$-algebra endomorphism
$\psi_c : R \to R$ intertwining scalar $R$-endomorphisms, conjugating $k$-rational operators in the
basis $b$, and intertwining `LinearMap.trace R M` with $\psi_c$. -/
theorem exists_units_algHom_conj_of_uniqueFactorizationMonoid [UniqueFactorizationMonoid R]
    (b : Module.Basis m R M) (Φ : Module.End R M →ₐ[k] Module.End R M) :
    ∃ (G : (Module.End R M)ˣ) (ψ_c : R →ₐ[k] R),
      (∀ f : Module.End R M,
        Φ f = (G : Module.End R M) *
          Matrix.toLin b b ((LinearMap.toMatrix b b f).map ψ_c) * (↑G⁻¹ : Module.End R M)) ∧
      (∀ r : R,
        Φ (algebraMap R (Module.End R M) r) = algebraMap R (Module.End R M) (ψ_c r)) ∧
      (∀ f : Module.End R M,
        (∀ i j : m, LinearMap.toMatrix b b f i j ∈ Set.range (algebraMap k R)) →
          Φ f = (G : Module.End R M) * f * (↑G⁻¹ : Module.End R M)) ∧
      ∀ f : Module.End R M, LinearMap.trace R M (Φ f) = ψ_c (LinearMap.trace R M f) :=
  exists_units_algHom_conj_of_isGCDMonoid b Φ

end FiniteFreeBridge

end Module.End

/-! ### 4. Nontrivial witness over $\mathbb{Z}[X]$ and sharpness counterexample over
$\mathbb{Z}[\sqrt{-5}]$ -/

namespace Matrix

open _root_.Matrix

section PolynomialWitness

/-- Translation ring endomorphism $p(X) \mapsto p(X + 1)$ of the unique factorization domain
$\mathbb{Z}[X]$. -/
noncomputable def polyShiftRingHom : Polynomial ℤ →+* Polynomial ℤ :=
  (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℤ)).toRingHom

theorem polyShiftRingHom_def :
    polyShiftRingHom = (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℤ)).toRingHom := by rfl

@[simp, grind =]
theorem polyShiftRingHom_X : polyShiftRingHom Polynomial.X = Polynomial.X + 1 := by
  simp [polyShiftRingHom]

@[grind =]
theorem polyShiftRingHom_C (n : ℤ) : polyShiftRingHom (Polynomial.C n) = Polynomial.C n := by
  simp

/-- Invertible upper-triangular shear matrix $\begin{pmatrix} 1 & X \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{M}_2(\mathbb{Z}[X])^\times$. -/
noncomputable def polyShearUnit : (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))ˣ where
  val := 1 + single 0 1 Polynomial.X
  inv := 1 - single 0 1 Polynomial.X
  val_inv := by
    have hsq : (single 0 1 Polynomial.X : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) *
        single 0 1 Polynomial.X = 0 := by simp
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq,
      sub_zero, Matrix.one_mul, sub_add_cancel]
  inv_val := by
    have hsq : (single 0 1 Polynomial.X : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) *
        single 0 1 Polynomial.X = 0 := by simp
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq,
      add_zero, Matrix.one_mul, add_sub_cancel_right]

theorem polyShearUnit_def :
    (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) = 1 + single 0 1 Polynomial.X := by rfl

@[simp, grind =]
theorem polyShearUnit_val :
    (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) = 1 + single 0 1 Polynomial.X := by rfl

@[grind =]
theorem polyShearUnit_inv_val :
    (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) = 1 - single 0 1 Polynomial.X := by
  rfl

/-- Explicit ring endomorphism of $\mathrm{M}_2(\mathbb{Z}[X])$ combining entrywise polynomial
translation $X \mapsto X + 1$ with conjugation by the non-scalar shear `polyShearUnit`. -/
noncomputable def polyShearShiftEnd :
    Matrix (Fin 2) (Fin 2) (Polynomial ℤ) →+* Matrix (Fin 2) (Fin 2) (Polynomial ℤ) where
  toFun A :=
    (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) * A.map polyShiftRingHom *
      (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
  map_one' := by rw [← RingHom.mapMatrix_apply, map_one, Matrix.mul_one, Units.mul_inv]
  map_mul' A B := by
    rw [Matrix.map_mul]
    calc
      (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) *
          (A.map polyShiftRingHom * B.map polyShiftRingHom) *
          (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
        = (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) * A.map polyShiftRingHom *
            ((↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) *
              (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))) *
            B.map polyShiftRingHom *
            (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) := by
            simp only [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) * A.map polyShiftRingHom *
            (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))) *
            ((polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) * B.map polyShiftRingHom *
              (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))) := by
            simp only [Matrix.mul_assoc]
  map_zero' := by rw [← RingHom.mapMatrix_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' A B := by
    rw [← RingHom.mapMatrix_apply, map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      Matrix.mul_add, Matrix.add_mul]

theorem polyShearShiftEnd_def (A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) :
    polyShearShiftEnd A =
      (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) * A.map polyShiftRingHom *
        (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) := by rfl

@[simp, grind =]
theorem polyShearShiftEnd_apply (A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) :
    polyShearShiftEnd A =
      (polyShearUnit : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) * A.map polyShiftRingHom *
        (↑polyShearUnit⁻¹ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) := by rfl

/-- **Active non-vacuity witness over $\mathbb{Z}[X]$**: on the nontrivial matrix ring
$\mathrm{M}_2(\mathbb{Z}[X])$ over the non-PID unique factorization domain $\mathbb{Z}[X]$,
`polyShearShiftEnd` admits an inner-entrywise decomposition, and every such decomposition has
non-identity scalar endomorphism $\varphi_c = \mathrm{polyShiftRingHom} \ne \mathrm{id}$ and
non-scalar conjugating matrix $G \notin \mathrm{range}(\mathrm{scalar})$. -/
theorem exists_nontrivial_units_ringHom_conj_polynomial_int :
    Nontrivial (Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ∧
      (∃ (G : (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))ˣ)
          (φ_c : Polynomial ℤ →+* Polynomial ℤ),
        ∀ A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ),
          polyShearShiftEnd A = (G : Matrix _ _ _) * A.map φ_c * (↑G⁻¹ : Matrix _ _ _)) ∧
      ∀ (G : (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))ˣ)
        (φ_c : Polynomial ℤ →+* Polynomial ℤ),
        (∀ A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ),
          polyShearShiftEnd A = (G : Matrix _ _ _) * A.map φ_c * (↑G⁻¹ : Matrix _ _ _)) →
        φ_c ≠ RingHom.id (Polynomial ℤ) ∧
          (G : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  refine ⟨inferInstance,
    exists_units_ringHom_conj_of_uniqueFactorizationMonoid polyShearShiftEnd, ?_⟩
  intro G φ_c hG
  have heq : ∀ A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ),
      (polyShearUnit : Matrix _ _ _) * A.map polyShiftRingHom *
        (↑polyShearUnit⁻¹ : Matrix _ _ _) =
        (G : Matrix _ _ _) * A.map φ_c * (↑G⁻¹ : Matrix _ _ _) := fun A ↦ by
    rw [← polyShearShiftEnd_apply, hG A]
  obtain ⟨hφ, u, hu⟩ := units_conj_map_eq_iff.mp heq
  subst hφ
  refine ⟨?_, ?_⟩
  · intro hid
    have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) (RingHom.congr_fun hid Polynomial.X)
    simp at h0
  · rintro ⟨c, hc⟩
    have h01 : (G : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) 0 1 = 0 := by
      rw [← hc, scalar_apply, diagonal_apply_ne _ (by decide)]
    rw [hu, Matrix.smul_apply, polyShearUnit_val, Matrix.add_apply,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, single_apply_same, smul_eq_mul,
      mul_eq_zero] at h01
    exact h01.elim u.ne_zero Polynomial.X_ne_zero

end PolynomialWitness

end Matrix

namespace Zsqrtd

open _root_.Zsqrtd

/-- For any negative integer $d < 0$, the quadratic order $\mathbb{Z}[\sqrt{d}]$ is an integral
domain. -/
theorem isDomain_of_neg {d : ℤ} (hd : d < 0) : IsDomain (Zsqrtd d) :=
  have : NoZeroDivisors (Zsqrtd d) :=
    ⟨fun {a b} hab ↦ by
      have hnorm : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
      exact (mul_eq_zero.mp hnorm).imp (norm_eq_zero_iff hd a).mp (norm_eq_zero_iff hd b).mp⟩
  NoZeroDivisors.to_isDomain _

/-- Integral domain instance on $\mathbb{Z}[\sqrt{-5}]$. -/
scoped instance instIsDomainNegFive : IsDomain (Zsqrtd (-5)) := isDomain_of_neg (by omega)

end Zsqrtd

namespace Matrix

open _root_.Matrix
open scoped PaperLib.Zsqrtd

section ZsqrtdCounterexample

private lemma norm_ne_two_neg_five (z : Zsqrtd (-5)) : z.norm ≠ 2 := by
  rw [Zsqrtd.norm_def]
  intro h
  by_cases him : z.im = 0
  · rw [him, mul_zero, sub_zero] at h
    have hcases : z.re ≤ -2 ∨ (z.re = -1 ∨ z.re = 0 ∨ z.re = 1) ∨ 2 ≤ z.re := by omega
    rcases hcases with hle | (h1 | h0 | h1') | hge
    · have : 4 ≤ z.re * z.re := by nlinarith
      omega
    · rw [h1] at h; omega
    · rw [h0] at h; omega
    · rw [h1'] at h; omega
    · have : 4 ≤ z.re * z.re := by nlinarith
      omega
  · have him2 : 1 ≤ z.im * z.im := by
      rcases (by omega : z.im ≤ -1 ∨ 1 ≤ z.im) with hle | hge <;> nlinarith
    have : 0 ≤ z.re * z.re := mul_self_nonneg z.re
    nlinarith

private def matEqBool (A B : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) : Bool :=
  decide ((A 0 0 = B 0 0 ∧ A 0 1 = B 0 1) ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1)

private lemma of_matEqBool {A B : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))}
    (h : matEqBool A B = true) : A = B :=
  Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr (of_decide_eq_true h).1,
     Fin.forall_fin_two.mpr (of_decide_eq_true h).2⟩

private def forallFin2Bool (p : Fin 2 → Bool) : Bool := p 0 && p 1

private lemma of_forallFin2Bool {p : Fin 2 → Bool} (h : forallFin2Bool p = true) :
    ∀ i : Fin 2, p i = true :=
  Fin.forall_fin_two.mpr (Bool.and_eq_true_iff.mp h)

private lemma of_matEqBool₂ {f g : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))}
    (h : forallFin2Bool (fun i ↦ forallFin2Bool (fun j ↦ matEqBool (f i j) (g i j))) = true) :
    ∀ i j : Fin 2, f i j = g i j := fun i j ↦
  of_matEqBool (of_forallFin2Bool (of_forallFin2Bool h i) j)

private lemma of_matEqBool₄
    {f g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))}
    (h : forallFin2Bool (fun i ↦ forallFin2Bool (fun j ↦
      forallFin2Bool (fun k ↦ forallFin2Bool (fun l ↦ matEqBool (f i j k l) (g i j k l))))) =
      true) :
    ∀ i j k l : Fin 2, f i j k l = g i j k l := fun i j k l ↦
  of_matEqBool
    (of_forallFin2Bool (of_forallFin2Bool (of_forallFin2Bool (of_forallFin2Bool h i) j) k) l)

/-- Explicit non-inner matrix units $F_{i,j} \in \mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$ associated
to the non-principal rank-$1$ projective ideal $(2, 1 + \sqrt{-5})$. -/
def zsqrtdNegFiveMatrixUnit (i j : Fin 2) : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) :=
  let ω : Zsqrtd (-5) := Zsqrtd.sqrtd
  if i = 0 then
    if j = 0 then
      of fun r c ↦ if r = 0 then (if c = 0 then 3 else 1 + ω) else (if c = 0 then -1 + ω else -2)
    else
      of fun r c ↦
        if r = 0 then (if c = 0 then -1 - ω else 2 - ω) else (if c = 0 then 2 else 1 + ω)
  else
    if j = 0 then
      of fun r c ↦
        if r = 0 then (if c = 0 then 1 - ω else 2) else (if c = 0 then 2 + ω else -1 + ω)
    else
      of fun r c ↦ if r = 0 then (if c = 0 then -2 else -1 - ω) else (if c = 0 then 1 - ω else 3)

theorem zsqrtdNegFiveMatrixUnit_def (i j : Fin 2) :
    zsqrtdNegFiveMatrixUnit i j =
      let ω : Zsqrtd (-5) := Zsqrtd.sqrtd
      if i = 0 then
        if j = 0 then
          of fun r c ↦
            if r = 0 then (if c = 0 then 3 else 1 + ω) else (if c = 0 then -1 + ω else -2)
        else
          of fun r c ↦
            if r = 0 then (if c = 0 then -1 - ω else 2 - ω) else (if c = 0 then 2 else 1 + ω)
      else
        if j = 0 then
          of fun r c ↦
            if r = 0 then (if c = 0 then 1 - ω else 2) else (if c = 0 then 2 + ω else -1 + ω)
        else
          of fun r c ↦
            if r = 0 then (if c = 0 then -2 else -1 - ω) else (if c = 0 then 1 - ω else 3) := by
  rfl

@[simp, grind =]
theorem zsqrtdNegFiveMatrixUnit_zero_zero_apply (r c : Fin 2) :
    zsqrtdNegFiveMatrixUnit 0 0 r c =
      if r = 0 then (if c = 0 then 3 else 1 + Zsqrtd.sqrtd)
      else (if c = 0 then -1 + Zsqrtd.sqrtd else -2) := by rfl

/-- Matrix-unit multiplication relations $F_{i,j} F_{k,l} = \delta_{j,k} F_{i,l}$ in
$\mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$. -/
theorem zsqrtdNegFiveMatrixUnit_mul (i j k l : Fin 2) :
    zsqrtdNegFiveMatrixUnit i j * zsqrtdNegFiveMatrixUnit k l =
      if j = k then zsqrtdNegFiveMatrixUnit i l else 0 := by
  revert i j k l; exact of_matEqBool₄ (by decide)

/-- Completeness relation $F_{0,0} + F_{1,1} = I_2$ in $\mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$. -/
theorem zsqrtdNegFiveMatrixUnit_add_diag :
    zsqrtdNegFiveMatrixUnit 0 0 + zsqrtdNegFiveMatrixUnit 1 1 = 1 :=
  of_matEqBool (by decide)

private def zsqrtdNegFiveFwdLinear :
    Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) →ₗ[Zsqrtd (-5)]
      Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) where
  toFun A := ∑ i : Fin 2, ∑ j : Fin 2, A i j • zsqrtdNegFiveMatrixUnit i j
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private def zsqrtdNegFiveInvLinear :
    Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) →ₗ[Zsqrtd (-5)]
      Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) where
  toFun A := ∑ i : Fin 2, ∑ j : Fin 2, A i j • (zsqrtdNegFiveMatrixUnit i j).map star
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private lemma zsqrtdNegFiveFwdLinear_single_one (i j : Fin 2) :
    zsqrtdNegFiveFwdLinear (single i j 1) = zsqrtdNegFiveMatrixUnit i j := by
  revert i j; exact of_matEqBool₂ (by decide)

private lemma zsqrtdNegFiveInvLinear_unit (i j : Fin 2) :
    zsqrtdNegFiveInvLinear (zsqrtdNegFiveMatrixUnit i j) = single i j 1 := by
  revert i j; exact of_matEqBool₂ (by decide)

private lemma zsqrtdNegFiveInvLinear_single_one (i j : Fin 2) :
    zsqrtdNegFiveInvLinear (single i j 1) = (zsqrtdNegFiveMatrixUnit i j).map star := by
  revert i j; exact of_matEqBool₂ (by decide)

private lemma zsqrtdNegFiveFwdLinear_star_unit (i j : Fin 2) :
    zsqrtdNegFiveFwdLinear ((zsqrtdNegFiveMatrixUnit i j).map star) = single i j 1 := by
  revert i j; exact of_matEqBool₂ (by decide)

private lemma matrix_eq_sum_smul_single_one {R : Type*} [Semiring R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A = ∑ i : Fin 2, ∑ j : Fin 2, A i j • single i j 1 := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_single, smul_eq_mul, mul_one]

/-- Explicit $\mathbb{Z}[\sqrt{-5}]$-algebra automorphism of
$\mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$ sending $E_{i,j}$ to `zsqrtdNegFiveMatrixUnit i j`, with
explicit inverse given by replacing `zsqrtdNegFiveMatrixUnit i j` with its entrywise Galois
conjugate `(zsqrtdNegFiveMatrixUnit i j).map star`. -/
def zsqrtdNegFiveMatAlgEquiv :
    Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) ≃ₐ[Zsqrtd (-5)]
      Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) where
  toFun A := ∑ i : Fin 2, ∑ j : Fin 2, A i j • zsqrtdNegFiveMatrixUnit i j
  invFun A := ∑ i : Fin 2, ∑ j : Fin 2, A i j • (zsqrtdNegFiveMatrixUnit i j).map star
  left_inv A := by
    change zsqrtdNegFiveInvLinear (zsqrtdNegFiveFwdLinear A) = A
    conv_lhs => rw [matrix_eq_sum_smul_single_one A]
    simp only [map_sum, map_smul, zsqrtdNegFiveFwdLinear_single_one, zsqrtdNegFiveInvLinear_unit]
    exact (matrix_eq_sum_smul_single_one A).symm
  right_inv A := by
    change zsqrtdNegFiveFwdLinear (zsqrtdNegFiveInvLinear A) = A
    conv_lhs => rw [matrix_eq_sum_smul_single_one A]
    simp only [map_sum, map_smul, zsqrtdNegFiveInvLinear_single_one,
      zsqrtdNegFiveFwdLinear_star_unit]
    exact (matrix_eq_sum_smul_single_one A).symm
  map_mul' A B := by
    change zsqrtdNegFiveFwdLinear (A * B) =
      zsqrtdNegFiveFwdLinear A * zsqrtdNegFiveFwdLinear B
    conv_lhs => rw [matrix_eq_sum_smul_single_one A, matrix_eq_sum_smul_single_one B]
    conv_rhs => rw [matrix_eq_sum_smul_single_one A, matrix_eq_sum_smul_single_one B]
    conv_lhs => rw [Matrix.sum_mul, map_sum]
    conv_rhs => rw [map_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [Matrix.sum_mul, map_sum]
    conv_rhs => rw [map_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [Matrix.mul_sum, map_sum]
    conv_rhs => rw [map_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [Matrix.mul_sum, map_sum]
    conv_rhs => rw [map_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, map_smul, map_smul, map_smul, map_smul,
      Matrix.smul_mul, Matrix.mul_smul, zsqrtdNegFiveFwdLinear_single_one,
      zsqrtdNegFiveFwdLinear_single_one, zsqrtdNegFiveMatrixUnit_mul]
    by_cases hjk : j = k
    · subst hjk; simp [zsqrtdNegFiveFwdLinear_single_one]
    · simp [hjk]
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    change zsqrtdNegFiveFwdLinear (algebraMap _ _ r) = algebraMap _ _ r
    have h1 : zsqrtdNegFiveFwdLinear 1 = 1 := by
      have h1_sum : (1 : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) =
          single (0 : Fin 2) (0 : Fin 2) 1 + single (1 : Fin 2) (1 : Fin 2) 1 :=
        of_matEqBool (by decide)
      conv_lhs => rw [h1_sum]
      rw [map_add, zsqrtdNegFiveFwdLinear_single_one, zsqrtdNegFiveFwdLinear_single_one,
        zsqrtdNegFiveMatrixUnit_add_diag]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]

theorem zsqrtdNegFiveMatAlgEquiv_def (A : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) :
    zsqrtdNegFiveMatAlgEquiv A = ∑ i : Fin 2, ∑ j : Fin 2, A i j • zsqrtdNegFiveMatrixUnit i j := by
  rfl

theorem zsqrtdNegFiveMatAlgEquiv_apply (A : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) :
    zsqrtdNegFiveMatAlgEquiv A = ∑ i : Fin 2, ∑ j : Fin 2, A i j • zsqrtdNegFiveMatrixUnit i j := by
  rfl

theorem zsqrtdNegFiveMatAlgEquiv_symm_apply (A : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) :
    zsqrtdNegFiveMatAlgEquiv.symm A =
      ∑ i : Fin 2, ∑ j : Fin 2, A i j • (zsqrtdNegFiveMatrixUnit i j).map star := by rfl

@[simp, grind =]
theorem zsqrtdNegFiveMatAlgEquiv_single_one (i j : Fin 2) :
    zsqrtdNegFiveMatAlgEquiv (single i j 1) = zsqrtdNegFiveMatrixUnit i j :=
  zsqrtdNegFiveFwdLinear_single_one i j

/-- **Sharpness of the UFD/GCD hypothesis**: over the integral domain $\mathbb{Z}[\sqrt{-5}]$, the
explicit $\mathbb{Z}[\sqrt{-5}]$-algebra automorphism
`PaperLib.Matrix.zsqrtdNegFiveMatAlgEquiv` of $\mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])$ cannot be
written in the form $A \mapsto G \cdot A.\mathrm{map}(\varphi_c) \cdot G^{-1}$ for any invertible
matrix $G \in \mathrm{M}_2(\mathbb{Z}[\sqrt{-5}])^\times$ and ring endomorphism
$\varphi_c : \mathbb{Z}[\sqrt{-5}] \to \mathbb{Z}[\sqrt{-5}]$. -/
theorem not_exists_units_ringHom_conj_zsqrtdNegFive :
    ¬ ∃ (G : (Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)))ˣ)
        (φ_c : Zsqrtd (-5) →+* Zsqrtd (-5)),
        ∀ A : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)),
          zsqrtdNegFiveMatAlgEquiv A =
            (G : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) * A.map φ_c *
              (↑G⁻¹ : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) := by
  rintro ⟨G, φ_c, hconj⟩
  have hE := hconj (single 0 0 1)
  rw [zsqrtdNegFiveMatAlgEquiv_single_one, map_single, map_one] at hE
  let G_val : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) := G
  let G_inv : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) := ↑G⁻¹
  have hmul_single : ∀ r c : Fin 2,
      (G_val * single (0 : Fin 2) (0 : Fin 2) (1 : Zsqrtd (-5)) * G_inv) r c =
        G_val r 0 * G_inv 0 c := fun r c ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two, single_apply]
  let α : Zsqrtd (-5) := G_val 0 0
  let γ : Zsqrtd (-5) := G_val 1 0
  let δ : Zsqrtd (-5) := G_inv 0 0
  let β : Zsqrtd (-5) := G_inv 0 1
  have h00 : (3 : Zsqrtd (-5)) = α * δ := (congrFun (congrFun hE 0) 0).trans (hmul_single 0 0)
  have h01 : (1 + Zsqrtd.sqrtd : Zsqrtd (-5)) = α * β :=
    (congrFun (congrFun hE 0) 1).trans (hmul_single 0 1)
  have h11 : (-2 : Zsqrtd (-5)) = γ * β := (congrFun (congrFun hE 1) 1).trans (hmul_single 1 1)
  have hnorm9 : α.norm * δ.norm = 9 := by
    have h := congrArg Zsqrtd.norm h00.symm; rw [Zsqrtd.norm_mul] at h; exact h.trans (by decide)
  have hnorm6 : α.norm * β.norm = 6 := by
    have h := congrArg Zsqrtd.norm h01.symm; rw [Zsqrtd.norm_mul] at h; exact h.trans (by decide)
  have hnorm4 : γ.norm * β.norm = 4 := by
    have h := congrArg Zsqrtd.norm h11.symm; rw [Zsqrtd.norm_mul] at h; exact h.trans (by decide)
  have hsub : (α.norm - γ.norm) * β.norm = 2 := by linear_combination hnorm6 - hnorm4
  have hb0 : 0 ≤ β.norm := Zsqrtd.norm_nonneg (by omega) β
  have hb_le : β.norm ≤ 2 := by
    by_contra! hb3
    have hpos : 0 < α.norm - γ.norm := by nlinarith
    nlinarith
  have hb_ne0 : β.norm ≠ 0 := fun hb ↦ by rw [hb, mul_zero] at hnorm4; omega
  have hb2 : β.norm ≠ 2 := norm_ne_two_neg_five β
  have hb1 : β.norm = 1 := by omega
  rw [hb1, mul_one] at hnorm6
  rw [hnorm6] at hnorm9
  omega

end ZsqrtdCounterexample

end Matrix

namespace Zsqrtd

open _root_.Zsqrtd

/-- The integral domain $\mathbb{Z}[\sqrt{-5}]$ does not admit a GCD monoid structure, as witnessed
by the non-inner matrix algebra automorphism `PaperLib.Matrix.zsqrtdNegFiveMatAlgEquiv`. -/
theorem not_isGCDMonoid_neg_five : ¬ IsGCDMonoid (Zsqrtd (-5)) := fun hgcd ↦
  Matrix.not_exists_units_ringHom_conj_zsqrtdNegFive
    (@Matrix.exists_units_ringHom_conj_of_isGCDMonoid (Fin 2) (Zsqrtd (-5)) _ _ _ _ hgcd
      Matrix.zsqrtdNegFiveMatAlgEquiv.toAlgHom.toRingHom)

/-- The integral domain $\mathbb{Z}[\sqrt{-5}]$ is not a unique factorization monoid. -/
theorem not_uniqueFactorizationMonoid_neg_five : ¬ UniqueFactorizationMonoid (Zsqrtd (-5)) :=
  fun hufd ↦ Matrix.not_exists_units_ringHom_conj_zsqrtdNegFive
    (@Matrix.exists_units_ringHom_conj_of_uniqueFactorizationMonoid
      (Fin 2) (Zsqrtd (-5)) _ _ _ _ hufd Matrix.zsqrtdNegFiveMatAlgEquiv.toAlgHom.toRingHom)

end Zsqrtd

end PaperLib

end
