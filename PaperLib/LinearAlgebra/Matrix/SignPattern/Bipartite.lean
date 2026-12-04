module

public import PaperLib.LinearAlgebra.Matrix.SignPattern.Basic

import PaperLib.LinearAlgebra.Matrix.SignPattern.Spectrum

/-!
# Bipartite Negation Duality and Signature Rigidity on Trees

This module develops bipartite signed-edge negation `PaperLib.Matrix.SignPattern.bipartiteNeg`
and its associated real-matrix bijection `PaperLib.Matrix.SignPattern.bipartiteNegRealMap`,
establishing the duality between unique inertia and consistency under bipartite edge negation,
existence of bipartitions on zero-diagonal bipartite and tree sign patterns, and signature
rigidity on trees.

## Main declarations

- `PaperLib.Matrix.SignPattern.bipartiteNeg`,
  `PaperLib.Matrix.SignPattern.bipartiteNegRealMap`: bipartite signed-edge negation on sign
  patterns and the corresponding real-matrix transformation.
- `PaperLib.Matrix.SignPattern.bipartiteNeg_isZeroDiag`,
  `PaperLib.Matrix.SignPattern.bipartiteNeg_isCombinatoriallySymmetric`,
  `PaperLib.Matrix.SignPattern.bipartiteNeg_graph`,
  `PaperLib.Matrix.SignPattern.bipartiteNeg_edgeSign`: preservation of zero diagonal,
  combinatorial symmetry, and underlying graph, and reversal of edge signs.
- `PaperLib.Matrix.SignPattern.bipartiteNegRealMap_mem_qualitativeClass`,
  `PaperLib.Matrix.SignPattern.abs_bipartiteNegRealMap`,
  `PaperLib.Matrix.SignPattern.bipartiteNegRealMap_bijOn`: entry-norm-preserving bijection
  between qualitative classes.
- `PaperLib.Matrix.SignPattern.charpoly_bipartiteNegRealMap`,
  `PaperLib.Matrix.SignPattern.bipartiteNegRealMap_realEigCount`,
  `PaperLib.Matrix.SignPattern.bipartiteNegRealMap_zeroRealPartEigCount`,
  `PaperLib.Matrix.SignPattern.bipartiteNeg_requiresUniqueInertia_iff`,
  `PaperLib.Matrix.SignPattern.bipartiteNeg_isConsistent_iff`: characteristic polynomial rotation
  identity and duality between unique inertia and consistency.
- `PaperLib.Matrix.SignPattern.isBipartite_exists_bipartition`,
  `PaperLib.Matrix.SignPattern.isTree_exists_bipartition`,
  `PaperLib.Matrix.SignPattern.exists_sigSim_eq_of_isTree_edgeSign_eq`: existence of vertex
  bipartitions and signature rigidity on zero-diagonal tree sign patterns.

## References

- Richard A. Brualdi and Bryan L. Shader, *Matrices of Sign-Solvable Linear Systems*, Cambridge
  University Press, 1995, `doi:10.1017/cbo9780511574733`.
- Carolyn A. Eschenbach and Charles R. Johnson, *Sign patterns that require real, nonreal or
  pure imaginary eigenvalues*, Linear and Multilinear Algebra (1991),
  `doi:10.1080/03081089108818079`.
- Frank J. Hall and Zhongshan Li, *Sign Pattern Matrices*, in *Handbook of Linear Algebra*,
  Chapman & Hall/CRC, 2006, `doi:10.1201/9781420010572.ch33`.
-/

public section

open Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

namespace SignPattern

/-! ### Bipartite negation on sign patterns and real matrices -/

section BipartiteNegation

variable {ι : Type*}

/-- The bipartite signed-edge negation `P.bipartiteNeg X` negating entries from `X` to `Xᶜ` and
leaving all other entries unchanged. -/
noncomputable def bipartiteNeg (X : Set ι) (P : SignPattern ι) : SignPattern ι :=
  Matrix.of fun u v ↦ @ite SignType (u ∈ X ∧ v ∉ X) (Classical.propDecidable _) (-P u v) (P u v)

theorem bipartiteNeg_def (X : Set ι) (P : SignPattern ι) :
    bipartiteNeg X P =
      Matrix.of fun u v ↦
        @ite SignType (u ∈ X ∧ v ∉ X) (Classical.propDecidable _) (-P u v) (P u v) := by rfl

@[grind =]
theorem bipartiteNeg_apply (X : Set ι) (P : SignPattern ι) (u v : ι) :
    bipartiteNeg X P u v =
      @ite SignType (u ∈ X ∧ v ∉ X) (Classical.propDecidable _) (-P u v) (P u v) := by rfl

/-- Applying bipartite negation twice with respect to the same subset `X` recovers `P`. -/
@[simp]
theorem bipartiteNeg_bipartiteNeg (X : Set ι) (P : SignPattern ι) :
    (P.bipartiteNeg X).bipartiteNeg X = P := by
  ext u v
  simp only [bipartiteNeg_apply]
  by_cases huv : u ∈ X ∧ v ∉ X
  · simp [huv]
  · simp [huv]

theorem bipartiteNeg_eq_zero_iff (X : Set ι) (P : SignPattern ι) (u v : ι) :
    P.bipartiteNeg X u v = 0 ↔ P u v = 0 := by
  rw [bipartiteNeg_apply]
  by_cases huv : u ∈ X ∧ v ∉ X
  · simp [huv]
  · simp [huv]

/-- Bipartite negation preserves the zero-diagonal property. -/
theorem bipartiteNeg_isZeroDiag_iff (X : Set ι) (P : SignPattern ι) :
    (P.bipartiteNeg X).IsZeroDiag ↔ P.IsZeroDiag := by
  simp only [isZeroDiag_def, bipartiteNeg_apply]
  refine forall_congr' fun u ↦ ?_
  have hnot : ¬ (u ∈ X ∧ u ∉ X) := fun ⟨h₁, h₂⟩ ↦ h₂ h₁
  rw [ite_eq_right hnot]

/-- Bipartite negation preserves `IsZeroDiag`. -/
theorem bipartiteNeg_isZeroDiag (X : Set ι) {P : SignPattern ι} (hzd : P.IsZeroDiag) :
    (P.bipartiteNeg X).IsZeroDiag :=
  (bipartiteNeg_isZeroDiag_iff X P).mpr hzd

/-- Bipartite negation preserves combinatorial symmetry. -/
theorem bipartiteNeg_isCombinatoriallySymmetric_iff (X : Set ι) (P : SignPattern ι) :
    (P.bipartiteNeg X).IsCombinatoriallySymmetric ↔ P.IsCombinatoriallySymmetric := by
  simp only [isCombinatoriallySymmetric_def, ne_eq, bipartiteNeg_eq_zero_iff]

/-- Bipartite negation preserves `IsCombinatoriallySymmetric`. -/
theorem bipartiteNeg_isCombinatoriallySymmetric (X : Set ι) {P : SignPattern ι}
    (hsym : P.IsCombinatoriallySymmetric) :
    (P.bipartiteNeg X).IsCombinatoriallySymmetric :=
  (bipartiteNeg_isCombinatoriallySymmetric_iff X P).mpr hsym

/-- Bipartite negation preserves the underlying undirected simple graph. -/
@[simp]
theorem bipartiteNeg_graph (X : Set ι) (P : SignPattern ι) :
    (P.bipartiteNeg X).graph = P.graph := by
  ext u v
  simp only [graph_adj, ne_eq, bipartiteNeg_eq_zero_iff]

/-- Bipartite negation preserves the tree property of a sign pattern. -/
theorem bipartiteNeg_isTree_iff (X : Set ι) (P : SignPattern ι) :
    (P.bipartiteNeg X).IsTree ↔ P.IsTree := by
  simp only [isTree_def, bipartiteNeg_isCombinatoriallySymmetric_iff, bipartiteNeg_graph]

/-- For a sign pattern with bipartition `X`, bipartite negation reverses every edge sign. -/
theorem bipartiteNeg_edgeSign {X : Set ι} {P : SignPattern ι}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0) (u v : ι) :
    (P.bipartiteNeg X).edgeSign u v = -P.edgeSign u v := by
  rw [edgeSign_apply, edgeSign_apply, bipartiteNeg_apply, bipartiteNeg_apply]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · have hPuv : P u v = 0 := hbip u v (by simp [hu, hv])
    have hPvu : P v u = 0 := hbip v u (by simp [hu, hv])
    simp [hu, hv, hPuv, hPvu]
  · simp [hu, hv, neg_mul]
  · simp [hu, hv, mul_neg]
  · have hPuv : P u v = 0 := hbip u v (by simp [hu, hv])
    have hPvu : P v u = 0 := hbip v u (by simp [hu, hv])
    simp [hu, hv, hPuv, hPvu]

/-- The real matrix map `Φ(B)` associated with a bipartition `X`, negating entries from `X` to
`Xᶜ`, retaining entries from `Xᶜ` to `X`, and zeroing entries within the same part. -/
noncomputable def bipartiteNegRealMap (X : Set ι) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun u v ↦
    @ite ℝ (u ∈ X ∧ v ∉ X) (Classical.propDecidable _) (-B u v)
      (@ite ℝ (u ∉ X ∧ v ∈ X) (Classical.propDecidable _) (B u v) 0)

theorem bipartiteNegRealMap_def (X : Set ι) (B : Matrix ι ι ℝ) :
    bipartiteNegRealMap X B =
      Matrix.of fun u v ↦
        @ite ℝ (u ∈ X ∧ v ∉ X) (Classical.propDecidable _) (-B u v)
          (@ite ℝ (u ∉ X ∧ v ∈ X) (Classical.propDecidable _) (B u v) 0) := by rfl

@[grind =]
theorem bipartiteNegRealMap_apply (X : Set ι) (B : Matrix ι ι ℝ) (u v : ι) :
    bipartiteNegRealMap X B u v =
      @ite ℝ (u ∈ X ∧ v ∉ X) (Classical.propDecidable _) (-B u v)
        (@ite ℝ (u ∉ X ∧ v ∈ X) (Classical.propDecidable _) (B u v) 0) := by rfl

/-- Applying `bipartiteNegRealMap X` twice recovers any real matrix vanishing within each part of
the bipartition `X`. -/
theorem bipartiteNegRealMap_bipartiteNegRealMap {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) :
    bipartiteNegRealMap X (bipartiteNegRealMap X B) = B := by
  ext u v
  simp only [bipartiteNegRealMap_apply]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · simp [hu, hv, hbip u v (by simp [hu, hv])]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv, hbip u v (by simp [hu, hv])]

/-- `bipartiteNegRealMap X` preserves entry absolute values for matrices supported between `X` and
`Xᶜ`. -/
theorem abs_bipartiteNegRealMap {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) (u v : ι) :
    |bipartiteNegRealMap X B u v| = |B u v| := by
  rw [bipartiteNegRealMap_apply]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · simp [hu, hv, hbip u v (by simp [hu, hv])]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv, hbip u v (by simp [hu, hv])]

/-- `bipartiteNegRealMap X` maps `Q(P)` into `Q(P.bipartiteNeg X)` when `X` is a bipartition of
`P`. -/
theorem bipartiteNegRealMap_mem_qualitativeClass {X : Set ι} {P : SignPattern ι}
    {B : Matrix ι ι ℝ} (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0)
    (hB : B ∈ P.qualitativeClass) :
    bipartiteNegRealMap X B ∈ (P.bipartiteNeg X).qualitativeClass := by
  intro u v
  rw [bipartiteNegRealMap_apply, bipartiteNeg_apply]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · have hP : P u v = 0 := hbip u v (by simp [hu, hv])
    simp [hu, hv, hP]
  · simp [hu, hv, Left.sign_neg, hB u v]
  · simp [hu, hv, hB u v]
  · have hP : P u v = 0 := hbip u v (by simp [hu, hv])
    simp [hu, hv, hP]

/-- `bipartiteNegRealMap X` restricts to a bijection from `Q(P)` onto `Q(P.bipartiteNeg X)`
whenever `X` is a bipartition of `P`. -/
theorem bipartiteNegRealMap_bijOn {X : Set ι} {P : SignPattern ι}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0) :
    Set.BijOn (bipartiteNegRealMap X) P.qualitativeClass (P.bipartiteNeg X).qualitativeClass := by
  have hbip_neg : ∀ u v, (u ∈ X ↔ v ∈ X) → P.bipartiteNeg X u v = 0 := fun u v huv ↦ by
    rw [bipartiteNeg_eq_zero_iff]
    exact hbip u v huv
  have hzero_of_P : ∀ {B : Matrix ι ι ℝ}, B ∈ P.qualitativeClass →
      ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0 := fun hB u v huv ↦
    sign_eq_zero_iff.mp (by rw [hB u v, hbip u v huv])
  have hzero_of_neg : ∀ {C : Matrix ι ι ℝ}, C ∈ (P.bipartiteNeg X).qualitativeClass →
      ∀ u v, (u ∈ X ↔ v ∈ X) → C u v = 0 := fun hC u v huv ↦
    sign_eq_zero_iff.mp (by rw [hC u v, hbip_neg u v huv])
  refine ⟨fun _ hB ↦ bipartiteNegRealMap_mem_qualitativeClass hbip hB, ?_, ?_⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    have h₁ := bipartiteNegRealMap_bipartiteNegRealMap (hzero_of_P hB₁)
    have h₂ := bipartiteNegRealMap_bipartiteNegRealMap (hzero_of_P hB₂)
    rw [← h₁, ← h₂, heq]
  · intro C hC
    refine ⟨bipartiteNegRealMap X C, ?_, bipartiteNegRealMap_bipartiteNegRealMap (hzero_of_neg hC)⟩
    have hC' := bipartiteNegRealMap_mem_qualitativeClass hbip_neg hC
    rwa [bipartiteNeg_bipartiteNeg] at hC'

/-! ### Spectral duality under bipartite negation -/

section SpectralDuality

variable [Fintype ι] [DecidableEq ι]

private lemma countP_map_eq_of_iff {α β : Type*} (f : α → β) {p : β → Prop} {q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p (f x) ↔ q x) :
    @Multiset.countP β p dp (s.map f) = @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : p (f a) ↔ q a := h a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, @Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq,
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]
    by_cases hqa : q a
    · rw [ite_eq_left (ha.mpr hqa), ite_eq_left hqa]
    · rw [ite_eq_right (mt ha.mp hqa), ite_eq_right hqa]

private lemma charpoly_smul_complex (c : ℂ) (M : Matrix ι ι ℂ) :
    (c • M).charpoly = M.charpoly.scaleRoots c := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, charpoly_zero, scaleRoots_zero, charpoly_natDegree_eq_dim]
    rw [M.charpoly_monic.leadingCoeff, one_smul]
  · have hcharmat : (c • M).charmatrix =
        (C c • (1 : Matrix ι ι ℂ[X])) * ((compRingHom (C c⁻¹ * X)).mapMatrix M.charmatrix) := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i
        (fun k _ hki ↦ by simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hki)])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply]
      by_cases hij : i = j
      · subst hij
        rw [charmatrix_apply_eq, charmatrix_apply_eq]
        have hcc : C c * C c⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
        simp only [Matrix.smul_apply, smul_eq_mul, sub_comp, X_comp, C_comp, map_mul]
        calc
          X - C c * C (M i i) = (C c * C c⁻¹) * X - C c * C (M i i) := by rw [hcc, one_mul]
          _ = C c * (C c⁻¹ * X - C (M i i)) := by ring
      · rw [charmatrix_apply_ne _ _ _ hij, charmatrix_apply_ne _ _ _ hij]
        simp only [Matrix.smul_apply, smul_eq_mul, neg_comp, C_comp, map_mul]; ring
    have hdet : (c • M).charpoly = C (c ^ Fintype.card ι) * M.charpoly.comp (C c⁻¹ * X) := by
      have hmap_det : (((compRingHom (C c⁻¹ * X)).mapMatrix M.charmatrix).det) =
          M.charpoly.comp (C c⁻¹ * X) := by
        rw [← RingHom.map_det, charpoly, coe_compRingHom_apply]
      rw [charpoly, hcharmat, det_mul, det_smul, det_one, mul_one, hmap_det, map_pow]
    ext k
    rw [hdet, coeff_C_mul, Polynomial.coeff_scaleRoots, M.charpoly_natDegree_eq_dim]
    have hcomp_coeff : (M.charpoly.comp (C c⁻¹ * X)).coeff k = M.charpoly.coeff k * c⁻¹ ^ k := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum]
      simp only [Polynomial.coeff_C_mul, mul_pow, ← C_pow]
      rw [Polynomial.sum_def, Finset.sum_eq_single k
        (fun b _ hbk ↦ by simp [Polynomial.coeff_X_pow, hbk.symm])
        (fun hk' ↦ by simp [Polynomial.notMem_support_iff.mp hk'])]
      simp
    rw [hcomp_coeff]
    by_cases hk : k ≤ Fintype.card ι
    · have hpow : c ^ Fintype.card ι * c⁻¹ ^ k = c ^ (Fintype.card ι - k) := by
        rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ c hc hk, div_eq_mul_inv]
      rw [← mul_assoc, mul_comm (c ^ Fintype.card ι), mul_assoc, hpow]
    · have hcoeff0 : M.charpoly.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [M.charpoly_natDegree_eq_dim]; omega)
      simp [hcoeff0]

private lemma charpoly_bipartiteNegRealMap_scaleRoots {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) :
    (bipartiteNegRealMap X B).charpoly.map (algebraMap ℝ ℂ) =
      (B.charpoly.map (algebraMap ℝ ℂ)).scaleRoots Complex.I := by
  let D : Matrix ι ι ℂ :=
    Matrix.diagonal fun u ↦ @ite ℂ (u ∈ X) (Classical.propDecidable _) 1 Complex.I
  let Dinv : Matrix ι ι ℂ :=
    Matrix.diagonal fun u ↦ @ite ℂ (u ∈ X) (Classical.propDecidable _) 1 (-Complex.I)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hu : u ∈ X <;> simp [hu]
    · simp [huv]
  have hconj : (bipartiteNegRealMap X B).map (algebraMap ℝ ℂ) =
      Dinv * (Complex.I • B.map (algebraMap ℝ ℂ)) * D := by
    ext u v
    simp only [D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, bipartiteNegRealMap_apply]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simp [hu, hv, hbip u v (by simp [hu, hv])]
    · simp only [hu, hv, and_self, ↓reduceIte, not_false_eq_true, Complex.coe_algebraMap]
      calc
        ((-B u v : ℝ) : ℂ) = (-1 : ℂ) * (B u v : ℂ) := by push_cast; ring
        _ = (1 : ℂ) * (Complex.I * (B u v : ℂ)) * Complex.I := by
          rw [one_mul, mul_right_comm Complex.I _ Complex.I, Complex.I_mul_I]
    · simp only [hu, hv, not_false_eq_true, and_self, ↓reduceIte, false_and,
        Complex.coe_algebraMap]
      calc
        (B u v : ℂ) = (-Complex.I * Complex.I) * (B u v : ℂ) := by simp
        _ = -Complex.I * (Complex.I * (B u v : ℂ)) * 1 := by ring
    · simp [hu, hv, hbip u v (by simp [hu, hv])]
  rw [← Matrix.charpoly_map, hconj, Matrix.charpoly_mul_comm, ← mul_assoc, hDD, one_mul,
    charpoly_smul_complex, Matrix.charpoly_map]

private lemma complexRoots_bipartiteNegRealMap {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) :
    complexRoots (bipartiteNegRealMap X B) = (complexRoots B).map (fun z ↦ Complex.I * z) := by
  rw [complexRoots_def, complexRoots_def, charpoly_bipartiteNegRealMap_scaleRoots hbip,
    Polynomial.roots_scaleRoots _ (isUnit_iff_ne_zero.mpr Complex.I_ne_zero)]

/-- Characteristic polynomial identity for `bipartiteNegRealMap X B`:
`χ_{Φ(B)}(x) = i^n χ_B(-i x)` in `ℂ[X]`. -/
theorem charpoly_bipartiteNegRealMap {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) :
    (bipartiteNegRealMap X B).charpoly.map (algebraMap ℝ ℂ) =
      C (Complex.I ^ Fintype.card ι) *
        (B.charpoly.map (algebraMap ℝ ℂ)).comp (C (-Complex.I) * Polynomial.X) := by
  rw [charpoly_bipartiteNegRealMap_scaleRoots hbip]
  ext k
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_C_mul]
  have hdeg : (B.charpoly.map (algebraMap ℝ ℂ)).natDegree = Fintype.card ι := by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, charpoly_natDegree_eq_dim]
  rw [hdeg]
  have hcomp :
      ((B.charpoly.map (algebraMap ℝ ℂ)).comp (C (-Complex.I) * Polynomial.X)).coeff k =
        (B.charpoly.map (algebraMap ℝ ℂ)).coeff k * (-Complex.I) ^ k := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum]
    simp only [Polynomial.coeff_C_mul, mul_pow, ← C_pow]
    rw [Polynomial.sum_def, Finset.sum_eq_single k
      (fun b _ hbk ↦ by simp [Polynomial.coeff_X_pow, hbk.symm])
      (fun hk' ↦ by simp [Polynomial.notMem_support_iff.mp hk'])]
    simp
  rw [hcomp]
  by_cases hk : k ≤ Fintype.card ι
  · have hpow : Complex.I ^ Fintype.card ι * (-Complex.I) ^ k =
        Complex.I ^ (Fintype.card ι - k) := by
      have hinv : (-Complex.I) = Complex.I⁻¹ := by simp
      rw [hinv, inv_pow, ← div_eq_mul_inv, pow_sub₀ _ Complex.I_ne_zero hk, div_eq_mul_inv]
    rw [← mul_assoc, mul_comm (Complex.I ^ Fintype.card ι), mul_assoc, hpow]
  · have hcoeff0 : (B.charpoly.map (algebraMap ℝ ℂ)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
    simp [hcoeff0]

/-- `bipartiteNegRealMap X B` turns eigenvalues with zero real part into real eigenvalues. -/
theorem bipartiteNegRealMap_realEigCount {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) :
    realEigCount (bipartiteNegRealMap X B) = zeroRealPartEigCount B := by
  rw [realEigCount_def, zeroRealPartEigCount_def, complexRoots_bipartiteNegRealMap hbip]
  exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp

/-- `bipartiteNegRealMap X B` turns real eigenvalues into eigenvalues with zero real part. -/
theorem bipartiteNegRealMap_zeroRealPartEigCount {X : Set ι} {B : Matrix ι ι ℝ}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0) :
    zeroRealPartEigCount (bipartiteNegRealMap X B) = realEigCount B := by
  rw [zeroRealPartEigCount_def, realEigCount_def, complexRoots_bipartiteNegRealMap hbip]
  exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp

/-- **Bipartite negation duality (unique inertia to consistency)**: if `X` is a bipartition of
`P`, then `P` requires a unique inertia if and only if `P.bipartiteNeg X` is consistent. -/
theorem bipartiteNeg_requiresUniqueInertia_iff {X : Set ι} {P : SignPattern ι}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0) :
    P.RequiresUniqueInertia ↔ (P.bipartiteNeg X).IsConsistent := by
  rw [requiresUniqueInertia_iff_zeroRealPartEigCount_const, isConsistent_def]
  simp_rw [isKConsistent_def]
  have hbij := bipartiteNegRealMap_bijOn hbip
  have hzero_P : ∀ {B : Matrix ι ι ℝ}, B ∈ P.qualitativeClass →
      ∀ u v, (u ∈ X ↔ v ∈ X) → B u v = 0 := fun hB u v huv ↦
    sign_eq_zero_iff.mp (by rw [hB u v, hbip u v huv])
  refine exists_congr fun c ↦ ⟨fun hc C hC ↦ ?_, fun hc B hB ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := hbij.surjOn hC
    rw [bipartiteNegRealMap_realEigCount (hzero_P hB)]
    exact hc B hB
  · rw [← bipartiteNegRealMap_realEigCount (hzero_P hB)]
    exact hc (bipartiteNegRealMap X B) (hbij.mapsTo hB)

/-- **Bipartite negation duality (consistency to unique inertia)**: if `X` is a bipartition of
`P`, then `P` is consistent if and only if `P.bipartiteNeg X` requires a unique inertia. -/
theorem bipartiteNeg_isConsistent_iff {X : Set ι} {P : SignPattern ι}
    (hbip : ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0) :
    P.IsConsistent ↔ (P.bipartiteNeg X).RequiresUniqueInertia := by
  have hbip_neg : ∀ u v, (u ∈ X ↔ v ∈ X) → P.bipartiteNeg X u v = 0 := fun u v huv ↦ by
    rw [bipartiteNeg_eq_zero_iff]
    exact hbip u v huv
  have hiff := (bipartiteNeg_requiresUniqueInertia_iff hbip_neg).symm
  rwa [bipartiteNeg_bipartiteNeg] at hiff

end SpectralDuality

/-! ### Bipartitions and signature rigidity on trees -/

/-- Every zero-diagonal combinatorially symmetric sign pattern whose underlying simple graph is
bipartite admits a bipartition `X` such that `P u v = 0` whenever `u` and `v` lie on the same
side of `(X, Xᶜ)`. -/
theorem isBipartite_exists_bipartition {P : SignPattern ι} (hzd : P.IsZeroDiag)
    (hsym : P.IsCombinatoriallySymmetric) (hbip : P.graph.IsBipartite) :
    ∃ X : Set ι, ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0 := by
  rw [isZeroDiag_def] at hzd
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  refine ⟨s, fun u v huv ↦ ?_⟩
  by_cases heq : u = v
  · subst heq; exact hzd u
  · by_contra hne
    have hadj : P.graph.Adj u v :=
      (graph_adj_of_isCombinatoriallySymmetric hsym u v).mpr ⟨heq, hne⟩
    rcases hst.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · exact Set.disjoint_left.mp hst.disjoint (huv.mp hus) hvt
    · exact Set.disjoint_left.mp hst.disjoint (huv.mpr hvs) hut

/-- Every zero-diagonal tree sign pattern admits a bipartition `X` such that `P u v = 0` whenever
`u` and `v` lie on the same side of `(X, Xᶜ)`. -/
theorem isTree_exists_bipartition {P : SignPattern ι} (hzd : P.IsZeroDiag) (htree : P.IsTree) :
    ∃ X : Set ι, ∀ u v, (u ∈ X ↔ v ∈ X) → P u v = 0 := by
  obtain ⟨hsym, htreeG⟩ := (isTree_def P).mp htree
  exact isBipartite_exists_bipartition hzd hsym htreeG.isBipartite

private def walkSignProd (P Q : SignPattern ι) : ∀ {u v : ι}, P.graph.Walk u v → SignType
  | _, _, .nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ rest => P u w * Q u w * walkSignProd P Q rest

private lemma walkSignProd_ne_zero {P Q : SignPattern ι} (hgraph : P.graph = Q.graph)
    {u v : ι} (w : P.graph.Walk u v) : walkSignProd P Q w ≠ 0 := by
  induction w with
  | nil => simp [walkSignProd]
  | @cons a b c hadj rest ih =>
    have hP : P a b ≠ 0 := ((graph_adj P a b).mp hadj).2.1
    have hadjQ : Q.graph.Adj a b := hgraph ▸ hadj
    have hQ : Q a b ≠ 0 := ((graph_adj Q a b).mp hadjQ).2.1
    simp only [walkSignProd, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨hP, hQ⟩, ih⟩

private lemma walkSignProd_concat {P Q : SignPattern ι} {u v w : ι}
    (p : P.graph.Walk u v) (hadj : P.graph.Adj v w) :
    walkSignProd P Q (p.concat hadj) = walkSignProd P Q p * (P v w * Q v w) := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.concat_nil]
    simp [walkSignProd, mul_one, one_mul]
  | @cons a b c hab rest ih =>
    rw [SimpleGraph.Walk.concat_cons]
    simp only [walkSignProd]
    rw [ih]
    exact (mul_assoc _ _ _).symm

private lemma signType_mul_self_of_ne_zero {x : SignType} (hx : x ≠ 0) : x * x = 1 := by
  cases x <;> simp at hx ⊢

/-- **Signature rigidity on trees**: if `P` and `Q` are zero-diagonal tree sign patterns with the
same underlying graph and identical edge signs, then `P` and `Q` are signature-similar. -/
theorem exists_sigSim_eq_of_isTree_edgeSign_eq {P Q : SignPattern ι}
    (hPzd : P.IsZeroDiag) (hQzd : Q.IsZeroDiag) (hPtree : P.IsTree) (hQtree : Q.IsTree)
    (hgraph : P.graph = Q.graph)
    (hedge : ∀ u v, P.graph.Adj u v → P.edgeSign u v = Q.edgeSign u v) :
    ∃ s : ι → Bool, P.sigSim s = Q := by
  classical
  rw [isZeroDiag_def] at hPzd hQzd
  obtain ⟨hPsym, hPtreeG⟩ := (isTree_def P).mp hPtree
  obtain ⟨hQsym, _⟩ := (isTree_def Q).mp hQtree
  let r : ι := hPtreeG.connected.nonempty.some
  let p : ∀ v, P.graph.Path r v := fun v ↦ (hPtreeG.connected r v).some.toPath
  let s : ι → Bool := fun v ↦ decide (walkSignProd P Q (p v).val = 1)
  have hs_val : ∀ v, sigDiag s v = walkSignProd P Q (p v).val := by
    intro v
    have hnz : walkSignProd P Q (p v).val ≠ 0 := walkSignProd_ne_zero hgraph (p v).val
    rw [sigDiag_apply]
    cases h : walkSignProd P Q (p v).val <;> simp [s, h] at hnz ⊢
  refine ⟨s, ?_⟩
  ext u v
  rw [sigSim_apply, hs_val u, hs_val v]
  by_cases heq : u = v
  · subst heq
    rw [hPzd u, hQzd u]
    simp
  · by_cases hadj : P.graph.Adj u v
    · have hadjQ : Q.graph.Adj u v := hgraph ▸ hadj
      have hPnz : P u v ≠ 0 := ((graph_adj P u v).mp hadj).2.1
      have hstep : walkSignProd P Q (p v).val = walkSignProd P Q (p u).val * (P u v * Q u v) := by
        by_cases hu : u ∈ (p v).val.support
        · have hcon := hPtreeG.isAcyclic.path_concat (p u).isPath (p v).isPath hadj hu
          rw [hcon, walkSignProd_concat]
        · have hpath : ((p v).val.concat hadj.symm).IsPath := (p v).isPath.concat hu hadj.symm
          have hsub := hPtreeG.isAcyclic.subsingleton_path r u
          have heq_path : (p u).val = (p v).val.concat hadj.symm :=
            congrArg Subtype.val (hsub.elim (p u) ⟨_, hpath⟩)
          rw [heq_path, walkSignProd_concat]
          have hQvu : Q v u ≠ 0 := ((graph_adj Q u v).mp hadjQ).2.2
          have hQnz : Q u v ≠ 0 := ((graph_adj Q u v).mp hadjQ).2.1
          have hed : P u v * P v u = Q u v * Q v u := by
            simpa [edgeSign_apply] using hedge u v hadj
          have heq_step : P v u * Q v u = P u v * Q u v := by
            calc
              P v u * Q v u = (P u v * P u v) * (P v u * Q v u) := by
                rw [signType_mul_self_of_ne_zero hPnz, one_mul]
              _ = (P u v * P v u) * (P u v * Q v u) := by ac_rfl
              _ = (Q u v * Q v u) * (P u v * Q v u) := by rw [hed]
              _ = (Q v u * Q v u) * (P u v * Q u v) := by ac_rfl
              _ = P u v * Q u v := by
                rw [signType_mul_self_of_ne_zero hQvu, one_mul]
          rw [heq_step]
          calc
            walkSignProd P Q (p v).val =
                walkSignProd P Q (p v).val * ((P u v * P u v) * (Q u v * Q u v)) := by
              rw [signType_mul_self_of_ne_zero hPnz, signType_mul_self_of_ne_zero hQnz,
                one_mul, mul_one]
            _ = walkSignProd P Q (p v).val * (P u v * Q u v) * (P u v * Q u v) := by ac_rfl
      rw [hstep]
      calc
        walkSignProd P Q (p u).val * P u v * (walkSignProd P Q (p u).val * (P u v * Q u v))
            = (walkSignProd P Q (p u).val * walkSignProd P Q (p u).val) *
                (P u v * P u v) * Q u v := by ac_rfl
        _ = Q u v := by
          rw [signType_mul_self_of_ne_zero (walkSignProd_ne_zero hgraph (p u).val),
            signType_mul_self_of_ne_zero hPnz, one_mul, one_mul]
    · have hPuv : P u v = 0 := by
        by_contra hnz
        exact hadj ((graph_adj_of_isCombinatoriallySymmetric hPsym u v).mpr ⟨heq, hnz⟩)
      have hadjQ : ¬ Q.graph.Adj u v := hgraph ▸ hadj
      have hQuv : Q u v = 0 := by
        by_contra hnz
        exact hadjQ ((graph_adj_of_isCombinatoriallySymmetric hQsym u v).mpr ⟨heq, hnz⟩)
      rw [hPuv, hQuv]
      simp

end BipartiteNegation

end SignPattern

end PaperLib.Matrix
