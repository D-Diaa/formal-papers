/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearForm.BinaryPolarSpace

import PaperLib.LinearAlgebra.BilinearForm.IsotropicCount
import Mathlib.FieldTheory.Finiteness

/-!
# Binary Symplectic Subquotients, Lagrangian `1`-Ovoids, and Elliptic Quadrics

Combinatorial and projective geometry of binary symplectic polar spaces `W(2n - 1, 2)` and elliptic
quadrics `Q^-(2n - 1, 2)` over `ZMod 2`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Symplectic Subquotient (`LinearMap.BilinForm.OrthoSubquotient`)**: induced nondegenerate
   alternating form `orthoSubquotientForm`, order isomorphism `isotropicContainingEquiv`,
   Lagrangian bijection `lagrangianContainingEquiv`, and Lagrangian counts
   `natCard_isLagrangian_eq` and `natCard_isLagrangian_mem_eq`.
2. **Pairwise Non-Orthogonal Sets and Lagrangian `1`-Ovoids (`IsLagrangianOvoid`)**: rank bound
   `card_pairwise_nonortho_le` (`≤ 2 * n + 1`), ovoid cardinality `2 ^ n + 1`, nonexistence for
   `3 ≤ n` (`not_exists_isLagrangianOvoid_of_three_le`), and the `n = 2` elliptic ovoid
   `isLagrangianOvoid_ellipticQuadric_two`.
3. **Universal Linear Extension on Elliptic Quadrics**: unique extension of orthogonally additive
   maps on the zero locus of an elliptic quadratic refinement for `3 ≤ n`
   (`existsUnique_dual_extending_ellipticQuadric`), with sharpness counterexample at `n = 2`
   (`exists_not_extendable_ellipticQuadric_two`).

## Main definitions

* `LinearMap.BilinForm.OrthoSubquotient`: the symplectic subquotient `v^\perp / span{v}` at `v`.
* `LinearMap.BilinForm.orthoSubquotientForm`: the induced alternating bilinear form on
  `OrthoSubquotient B v`.
* `LinearMap.BilinForm.isotropicContainingEquiv`: order isomorphism between `B`-isotropic subspaces
  containing `v` and isotropic subspaces of `OrthoSubquotient B v`.
* `LinearMap.BilinForm.lagrangianContainingEquiv`: bijection between Lagrangian subspaces
  containing `v ≠ 0` and Lagrangians of `OrthoSubquotient B v`.
* `LinearMap.BilinForm.IsLagrangianOvoid`: predicate for a Lagrangian `1`-ovoid `O ⊆ V \ {0}`.

## Main results

* `LinearMap.BilinForm.isAlt_orthoSubquotientForm`,
  `LinearMap.BilinForm.nondegenerate_orthoSubquotientForm`,
  `LinearMap.BilinForm.finrank_orthoSubquotient_add_two`,
  `LinearMap.BilinForm.finrank_isotropicContainingEquiv`,
  `LinearMap.BilinForm.isLagrangian_isotropicContainingEquiv_iff`,
  `LinearMap.BilinForm.IsIsotropic.exists_le_isLagrangian`,
  `LinearMap.BilinForm.natCard_isLagrangian_eq`, `LinearMap.BilinForm.natCard_isLagrangian_mem_eq`.
* `LinearMap.BilinForm.finrank_span_pairwise_nonortho_eq_of_even`,
  `LinearMap.BilinForm.card_sub_one_le_finrank_span_pairwise_nonortho`,
  `LinearMap.BilinForm.card_pairwise_nonortho_le`,
  `LinearMap.BilinForm.IsLagrangianOvoid.apply_eq_one_of_ne`,
  `LinearMap.BilinForm.IsLagrangianOvoid.ncard_eq`,
  `LinearMap.BilinForm.not_exists_isLagrangianOvoid_of_three_le`,
  `LinearMap.BilinForm.isLagrangianOvoid_ellipticQuadric_two`.
* `LinearMap.BilinForm.existsUnique_dual_extending_ellipticQuadric`,
  `LinearMap.BilinForm.exists_not_extendable_ellipticQuadric_two`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Sigma Series in Pure Mathematics 9,
  Heldermann Verlag, Berlin.
* L. C. Grove, *Classical Groups and Geometric Algebra* (2002), Graduate Studies in Mathematics 39,
  American Mathematical Society, doi:10.1090/gsm/039.
* P. Delsarte and J.-M. Goethals, "Alternating bilinear forms over GF(q)" (1975),
  *Journal of Combinatorial Theory, Series A* **19**, 26–50, doi:10.1016/0097-3165(75)90090-4.

## Tags

symplectic polar space, elliptic quadric, Lagrangian ovoid, subquotient reduction, ZMod 2
-/

public section

namespace LinearMap.BilinForm

open scoped BigOperators

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by rw [← one_smul (ZMod 2) x, ← add_smul, zmod2_add_self, zero_smul]

private lemma zmod2_symm_of_isAlt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (x y : V) : B x y = B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  exact (zmod2_add_eq_zero_iff.mp h).symm

private def stdBasisFst (n : ℕ) (i : Fin n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (Pi.single i 1, 0)

private def stdBasisSnd (n : ℕ) (i : Fin n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (0, Pi.single i 1)

private lemma stdBinarySymplecticForm_fst_right (n : ℕ)
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    stdBinarySymplecticForm n u (stdBasisFst n i) = u.2 i := by
  classical simp [stdBasisFst, Pi.single_apply]

private lemma stdBinarySymplecticForm_snd_right (n : ℕ)
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    stdBinarySymplecticForm n u (stdBasisSnd n i) = u.1 i := by
  classical simp [stdBasisSnd, Pi.single_apply]

private lemma stdBinarySymplecticForm_fst_fst (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisFst n i) (stdBasisFst n j) = 0 :=
  stdBinarySymplecticForm_fst_right n _ j

private lemma stdBinarySymplecticForm_snd_snd (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisSnd n i) (stdBasisSnd n j) = 0 :=
  stdBinarySymplecticForm_snd_right n _ j

private lemma stdBinarySymplecticForm_fst_snd (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisFst n i) (stdBasisSnd n j) = if j = i then 1 else 0 := by
  classical rw [stdBinarySymplecticForm_snd_right]; simp [stdBasisFst, Pi.single_apply]

private lemma stdBinarySymplecticForm_snd_fst (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisSnd n i) (stdBasisFst n j) = if j = i then 1 else 0 := by
  classical rw [stdBinarySymplecticForm_fst_right]; simp [stdBasisSnd, Pi.single_apply]

private lemma stdPlane_ortho {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a₁ b₁ a₂ b₂ : ZMod 2) :
    stdBinarySymplecticForm n (a₁ • stdBasisFst n i + b₁ • stdBasisSnd n i)
      (a₂ • stdBasisFst n j + b₂ • stdBasisSnd n j) = 0 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    stdBinarySymplecticForm_fst_fst, stdBinarySymplecticForm_snd_snd,
    stdBinarySymplecticForm_fst_snd, stdBinarySymplecticForm_snd_fst, Ne.symm hij, ↓reduceIte,
    mul_zero, add_zero]

private lemma sum_stdPlanes (n : ℕ) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (∑ i : Fin n, (v.1 i • stdBasisFst n i + v.2 i • stdBasisSnd n i)) = v := by
  classical ext i <;> simp [Prod.fst_sum, Prod.snd_sum, stdBasisFst, stdBasisSnd, Pi.single_apply]

private def stdDual {n : ℕ} (a b : Fin n → ZMod 2) :
    Module.Dual (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun v := ∑ i : Fin n, (v.1 i * a i + v.2 i * b i)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r v := by rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp

@[simp] private lemma stdDual_fst {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    stdDual a b (stdBasisFst n i) = a i := by
  classical simp [stdDual, stdBasisFst, Pi.single_apply]

@[simp] private lemma stdDual_snd {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    stdDual a b (stdBasisSnd n i) = b i := by
  classical simp [stdDual, stdBasisSnd, Pi.single_apply]

/-! ### 1. Symplectic Subquotient, Lagrangian Enumeration, and `1`-Ovoids -/

section SubquotientAndOvoids

open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian
  isIsotropic_iff_forall isIsotropic_span_iff maximal_isIsotropic_iff_isLagrangian)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The symplectic subquotient `v^\perp / span{v}` attached to a vector `v : V`. -/
abbrev OrthoSubquotient (B : LinearMap.BilinForm (ZMod 2) V) (v : V) : Type _ :=
  ↥(B.orthogonal (Submodule.span (ZMod 2) {v})) ⧸
    (Submodule.span (ZMod 2) {v}).comap (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype

private lemma mem_orthogonal_span_singleton_iff {B : LinearMap.BilinForm (ZMod 2) V} (v x : V) :
    x ∈ B.orthogonal (Submodule.span (ZMod 2) {v}) ↔ B v x = 0 := by
  rw [mem_orthogonal_iff]; refine ⟨fun h ↦ h v (Submodule.subset_span rfl), fun h y hy ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h, mul_zero]

private lemma span_singleton_le_orthogonal {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (v : V) :
    Submodule.span (ZMod 2) {v} ≤ B.orthogonal (Submodule.span (ZMod 2) {v}) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr ((mem_orthogonal_span_singleton_iff v v).mpr (hB v))

/-- The induced alternating bilinear form on `OrthoSubquotient B v`. -/
noncomputable def orthoSubquotientForm {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    (v : V) : LinearMap.BilinForm (ZMod 2) (OrthoSubquotient B v) :=
  ((Submodule.span (ZMod 2) {v}).comap (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype).liftQ
    { toFun := fun x ↦
        ((Submodule.span (ZMod 2) {v}).comap
            (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype).liftQ
          (B.comp (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype
            (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype x)
          fun y hy ↦ by
            rw [LinearMap.mem_ker]; change B x.1 y.1 = 0
            rw [zmod2_symm_of_isAlt hB]; exact (mem_orthogonal_iff.mp x.2) y.1 hy
      map_add' := fun _ _ ↦ LinearMap.ext fun z ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun z ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp }
    fun x hx ↦ LinearMap.ext fun z ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact (mem_orthogonal_iff.mp w.2) x.1 hx

/-- Unfolding identity for `orthoSubquotientForm`. -/
theorem orthoSubquotientForm_def {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (v : V) :
    orthoSubquotientForm hB v =
      ((Submodule.span (ZMod 2) {v}).comap
          (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype).liftQ
        { toFun := fun x ↦
            ((Submodule.span (ZMod 2) {v}).comap
                (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype).liftQ
              (B.comp (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype
                (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype x)
              fun y hy ↦ by
                rw [LinearMap.mem_ker]; change B x.1 y.1 = 0
                rw [zmod2_symm_of_isAlt hB]; exact (mem_orthogonal_iff.mp x.2) y.1 hy
          map_add' := fun _ _ ↦ LinearMap.ext fun z ↦ by
            obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun z ↦ by
            obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp }
        (fun x hx ↦ LinearMap.ext fun z ↦ by
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          exact (mem_orthogonal_iff.mp w.2) x.1 hx) := by rfl

@[simp, grind =]
theorem orthoSubquotientForm_mk {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (v : V)
    (x y : ↥(B.orthogonal (Submodule.span (ZMod 2) {v}))) :
    orthoSubquotientForm hB v (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x.1 y.1 := by
  rw [orthoSubquotientForm_def]; rfl

/-- `orthoSubquotientForm hB v` is alternating. -/
theorem isAlt_orthoSubquotientForm {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (v : V) :
    (orthoSubquotientForm hB v).IsAlt := fun z ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z; exact hB x.1

/-- `orthoSubquotientForm hB v` is nondegenerate when `V` is finite-dimensional and `B` is
nondegenerate. -/
theorem nondegenerate_orthoSubquotientForm [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) (v : V) :
    (orthoSubquotientForm hB v).Nondegenerate := by
  have hleft : (orthoSubquotientForm hB v).SeparatingLeft := fun z hz ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    suffices hmem : (x : V) ∈ B.orthogonal (B.orthogonal (Submodule.span (ZMod 2) {v})) by
      rwa [B.orthogonal_orthogonal hnd hB.isRefl _] at hmem
    exact mem_orthogonal_iff.mpr fun y hy ↦ by
      rw [zmod2_symm_of_isAlt hB]; exact hz (Submodule.Quotient.mk ⟨y, hy⟩)
  exact ⟨hleft, fun z hz ↦ hleft z fun w ↦ by
    rw [zmod2_symm_of_isAlt (isAlt_orthoSubquotientForm hB v) z w]; exact hz w⟩

private lemma finrank_sub_comap_span {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    {v : V} (hv : v ≠ 0) :
    Module.finrank (ZMod 2)
        ((Submodule.span (ZMod 2) {v}).comap
          (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype) = 1 := by
  rw [← Submodule.finrank_map_subtype_eq _ _, Submodule.map_comap_subtype,
    inf_eq_right.mpr (span_singleton_le_orthogonal hB v), finrank_span_singleton hv]

/-- For `v ≠ 0`, `finrank (OrthoSubquotient B v) + 2 = finrank V`. -/
theorem finrank_orthoSubquotient_add_two [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {v : V}
    (hv : v ≠ 0) :
    Module.finrank (ZMod 2) (OrthoSubquotient B v) + 2 = Module.finrank (ZMod 2) V := by
  let P := B.orthogonal (Submodule.span (ZMod 2) {v})
  let K := (Submodule.span (ZMod 2) {v}).comap P.subtype
  have hP := B.finrank_add_finrank_orthogonal hB.isRefl (Submodule.span (ZMod 2) {v})
  rw [B.orthogonal_top_eq_bot hnd, inf_bot_eq, finrank_bot, add_zero,
    finrank_span_singleton hv] at hP
  change 1 + Module.finrank (ZMod 2) ↥P = Module.finrank (ZMod 2) V at hP
  have hQ := Submodule.finrank_quotient_add_finrank K
  have hK : Module.finrank (ZMod 2) K = 1 := finrank_sub_comap_span hB hv
  change Module.finrank (ZMod 2) (↥P ⧸ K) + 2 = Module.finrank (ZMod 2) V; omega

private lemma isotropic_mem_le_and_comap {B : LinearMap.BilinForm (ZMod 2) V} {v : V}
    (U : {U : Submodule (ZMod 2) V // IsIsotropic B U ∧ v ∈ U}) :
    U.1 ≤ B.orthogonal (Submodule.span (ZMod 2) {v}) ∧
      (Submodule.span (ZMod 2) {v}).comap (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype ≤
        U.1.comap (B.orthogonal (Submodule.span (ZMod 2) {v})).subtype :=
  ⟨fun x hx ↦ (mem_orthogonal_span_singleton_iff v x).mpr
      (isIsotropic_iff_forall.mp U.2.1 v U.2.2 x hx),
    fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, hr⟩
      have hr' : r • v = x.1 := hr
      change x.1 ∈ U.1; rw [← hr']; exact U.1.smul_mem r U.2.2⟩

/-- Order isomorphism between `B`-isotropic subspaces containing `v` and isotropic subspaces of
`OrthoSubquotient B v`. -/
noncomputable def isotropicContainingEquiv {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    (v : V) :
    {U : Submodule (ZMod 2) V // IsIsotropic B U ∧ v ∈ U} ≃o
      {W : Submodule (ZMod 2) (OrthoSubquotient B v) //
        IsIsotropic (orthoSubquotientForm hB v) W} where
  toFun U :=
    let P := B.orthogonal (Submodule.span (ZMod 2) {v})
    let K := (Submodule.span (ZMod 2) {v}).comap P.subtype
    ⟨(U.1.comap P.subtype).map K.mkQ, isIsotropic_iff_forall.mpr fun _ ⟨x₁, hx₁, h₁⟩ _
      ⟨x₂, hx₂, h₂⟩ ↦ h₁ ▸ h₂ ▸ isIsotropic_iff_forall.mp U.2.1 x₁.1 hx₁ x₂.1 hx₂⟩
  invFun W :=
    let P := B.orthogonal (Submodule.span (ZMod 2) {v})
    let K := (Submodule.span (ZMod 2) {v}).comap P.subtype
    ⟨(W.1.comap K.mkQ).map P.subtype,
      ⟨isIsotropic_iff_forall.mpr fun _ ⟨y₁, hy₁, h₁⟩ _ ⟨y₂, hy₂, h₂⟩ ↦
        h₁ ▸ h₂ ▸ isIsotropic_iff_forall.mp W.2 (K.mkQ y₁) hy₁ (K.mkQ y₂) hy₂,
      ⟨⟨v, span_singleton_le_orthogonal hB v (Submodule.subset_span rfl)⟩, by
        change K.mkQ ⟨v, _⟩ ∈ W.1; rw [Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span rfl)]
        exact W.1.zero_mem, rfl⟩⟩⟩
  left_inv U := Subtype.ext <| by
    have ⟨hUP, hKU⟩ := isotropic_mem_le_and_comap U
    change (((U.1.comap _).map _).comap _).map _ = U.1
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hKU,
      Submodule.map_comap_subtype, inf_eq_right.mpr hUP]
  right_inv W := Subtype.ext <| by
    change (((W.1.comap _).map _).comap _).map _ = W.1
    rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
  map_rel_iff' := fun {U₁ U₂} ↦
    ⟨fun h x hx ↦ by
      rcases h ⟨⟨x, (isotropic_mem_le_and_comap U₁).1 hx⟩, hx, rfl⟩ with ⟨y, hy, hxy⟩
      have hsub := (isotropic_mem_le_and_comap U₂).2 ((Submodule.Quotient.eq _).mp hxy)
      change x ∈ U₂.1; simpa [sub_sub_cancel] using U₂.1.sub_mem hy hsub,
    fun h ↦ Submodule.map_mono (Submodule.comap_mono h)⟩

/-- `isotropicContainingEquiv` drops `finrank` by `1` for `v ≠ 0`. -/
theorem finrank_isotropicContainingEquiv [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) {v : V} (hv : v ≠ 0)
    (U : {U : Submodule (ZMod 2) V // IsIsotropic B U ∧ v ∈ U}) :
    Module.finrank (ZMod 2) (isotropicContainingEquiv hB v U).1 + 1 =
      Module.finrank (ZMod 2) U.1 := by
  let P := B.orthogonal (Submodule.span (ZMod 2) {v})
  let K := (Submodule.span (ZMod 2) {v}).comap P.subtype
  have ⟨hUP, hKU⟩ := isotropic_mem_le_and_comap U
  have hrk := LinearMap.finrank_range_add_finrank_ker (K.mkQ.domRestrict (U.1.comap P.subtype))
  rw [show LinearMap.range (K.mkQ.domRestrict (U.1.comap P.subtype)) =
      (isotropicContainingEquiv hB v U).1 from
      Submodule.ext fun z ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨⟨x, hx⟩, hxz⟩⟩,
    show LinearMap.ker (K.mkQ.domRestrict (U.1.comap P.subtype)) =
      K.comap (U.1.comap P.subtype).subtype from by ext x; simp [LinearMap.mem_ker],
    show Module.finrank (ZMod 2) (K.comap (U.1.comap P.subtype).subtype) = 1 by
      rw [← Submodule.finrank_map_subtype_eq _ _, Submodule.map_comap_subtype,
        inf_eq_right.mpr hKU, finrank_sub_comap_span hB hv],
    show Module.finrank (ZMod 2) (U.1.comap P.subtype) = Module.finrank (ZMod 2) U.1 by
      rw [← Submodule.finrank_map_subtype_eq P _, Submodule.map_comap_subtype,
        inf_eq_right.mpr hUP]] at hrk
  exact hrk

/-- `isotropicContainingEquiv` preserves and reflects Lagrangian subspaces. -/
theorem isLagrangian_isotropicContainingEquiv_iff [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {v : V}
    (hv : v ≠ 0) (U : {U : Submodule (ZMod 2) V // IsIsotropic B U ∧ v ∈ U}) :
    IsLagrangian (orthoSubquotientForm hB v) (isotropicContainingEquiv hB v U).1 ↔
      IsLagrangian B U.1 := by
  have hQdim := finrank_orthoSubquotient_add_two hB hnd hv
  have hUdim := finrank_isotropicContainingEquiv hB hv U
  have hQnd := nondegenerate_orthoSubquotientForm hB hnd v
  exact ⟨fun hW ↦ U.2.1.isLagrangian_of_two_mul_finrank_eq hnd
      (by have := hW.two_mul_finrank hQnd; omega),
    fun hU ↦ (isotropicContainingEquiv hB v U).2.isLagrangian_of_two_mul_finrank_eq hQnd
      (by have := hU.two_mul_finrank hnd; omega)⟩

/-- Bijection between Lagrangian subspaces containing `v ≠ 0` and Lagrangians of
`OrthoSubquotient B v`. -/
noncomputable def lagrangianContainingEquiv [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {v : V}
    (hv : v ≠ 0) :
    {L : Submodule (ZMod 2) V // IsLagrangian B L ∧ v ∈ L} ≃
      {W : Submodule (ZMod 2) (OrthoSubquotient B v) //
        IsLagrangian (orthoSubquotientForm hB v) W} where
  toFun L := ⟨(isotropicContainingEquiv hB v ⟨L.1, L.2.1.isIsotropic, L.2.2⟩).1,
    (isLagrangian_isotropicContainingEquiv_iff hB hnd hv
      ⟨L.1, L.2.1.isIsotropic, L.2.2⟩).mpr L.2.1⟩
  invFun W :=
    let U := (isotropicContainingEquiv hB v).symm ⟨W.1, W.2.isIsotropic⟩
    ⟨U.1, (isLagrangian_isotropicContainingEquiv_iff hB hnd hv U).mp (by simpa [U] using W.2),
      U.2.2⟩
  left_inv L := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((isotropicContainingEquiv hB v).symm_apply_apply ⟨L.1, L.2.1.isIsotropic, L.2.2⟩)
  right_inv W := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((isotropicContainingEquiv hB v).apply_symm_apply ⟨W.1, W.2.isIsotropic⟩)

/-- Every isotropic subspace of a finite-dimensional alternating `ZMod 2`-space is contained in a
Lagrangian subspace. -/
theorem IsIsotropic.exists_le_isLagrangian [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) {U : Submodule (ZMod 2) V}
    (hU : IsIsotropic B U) : ∃ L : Submodule (ZMod 2) V, IsLagrangian B L ∧ U ≤ L := by
  let S : Set ℕ := (fun W : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) W) ''
    {W | IsIsotropic B W ∧ U ≤ W}
  have hne : S.Nonempty := ⟨Module.finrank (ZMod 2) U, U, ⟨hU, le_rfl⟩, rfl⟩
  have hbdd : BddAbove S :=
    ⟨Module.finrank (ZMod 2) V, by rintro _ ⟨W, -, rfl⟩; exact Submodule.finrank_le W⟩
  obtain ⟨L, ⟨hL, hUL⟩, hLmax⟩ := Nat.sSup_mem hne hbdd
  refine ⟨L, (maximal_isIsotropic_iff_isLagrangian hB).mp ⟨hL, fun W hW hLW ↦ ?_⟩, hUL⟩
  have hle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) L := by
    change _ ≤ (fun W : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) W) L
    rw [hLmax]; exact le_csSup hbdd ⟨W, ⟨hW, hUL.trans hLW⟩, rfl⟩
  exact le_of_eq (Submodule.eq_of_le_of_finrank_le hLW hle).symm

/-- Number of Lagrangian subspaces in a `2 * n`-dimensional binary symplectic space:
`∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1)`. -/
theorem natCard_isLagrangian_eq [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) :
    Nat.card {L : Submodule (ZMod 2) V | IsLagrangian B L} =
      ∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1) := by
  have heq : {L : Submodule (ZMod 2) V | IsLagrangian B L} =
      {L : Submodule (ZMod 2) V | IsIsotropic B L ∧ Module.finrank (ZMod 2) L = n} :=
    Set.ext fun L ↦ ⟨fun hL ↦ ⟨hL.isIsotropic, by have := hL.two_mul_finrank hnd; omega⟩,
      fun ⟨hiso, hd⟩ ↦ hiso.isLagrangian_of_two_mul_finrank_eq hnd (by omega)⟩
  rw [heq, natCard_isotropicSubspace_eq hB hnd hdim n, isotropicSubspaceCount_def, Nat.card_zmod,
    Nat.mul_div_cancel_left n (by decide : 0 < 2), qBinom_self, one_mul]

/-- Number of Lagrangian subspaces containing a fixed nonzero vector `v ≠ 0` (`1 ≤ n`):
`∏ j ∈ Finset.range (n - 1), (2 ^ (j + 1) + 1)`. -/
theorem natCard_isLagrangian_mem_eq [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {v : V} (hv : v ≠ 0) :
    Nat.card {L : Submodule (ZMod 2) V | IsLagrangian B L ∧ v ∈ L} =
      ∏ j ∈ Finset.range (n - 1), (2 ^ (j + 1) + 1) := by
  have hQdim : Module.finrank (ZMod 2) (OrthoSubquotient B v) = 2 * (n - 1) := by
    have := finrank_orthoSubquotient_add_two hB hnd hv; omega
  exact (Nat.card_congr (lagrangianContainingEquiv hB hnd hv)).trans
    (natCard_isLagrangian_eq (isAlt_orthoSubquotientForm hB v)
      (nondegenerate_orthoSubquotientForm hB hnd v) hQdim)

/-- A pairwise non-orthogonal finite set of even cardinality in an alternating `ZMod 2`-space is
linearly independent, so its span has rank equal to its cardinality. -/
theorem finrank_span_pairwise_nonortho_eq_of_even {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) {S : Finset V} (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B x y = 1)
    (heven : Even S.card) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set V)) = S.card := by
  classical
  have hli : LinearIndependent (ZMod 2) (fun x : S ↦ (x : V)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcoeff : ∀ y : S, c y = ∑ x : S, c x := fun y ↦ by
      have h0 : B y.1 (∑ x : S, c x • x.1) = 0 := by rw [hc, map_zero]
      rw [map_sum, ← Finset.add_sum_erase Finset.univ (fun x : S ↦ B y.1 (c x • x.1))
          (Finset.mem_univ y), map_smul, smul_eq_mul, hB y.1, mul_zero, zero_add] at h0
      have h1 : (∑ x ∈ Finset.univ.erase y, B y.1 (c x • x.1)) = ∑ x ∈ Finset.univ.erase y, c x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [map_smul, smul_eq_mul, hpair y.1 y.2 x.1 x.2
            (fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h.symm)), mul_one]
      have h2 : (∑ x ∈ Finset.univ.erase y, c x) = (∑ x : S, c x) + c y := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ y), add_comm (c y), add_assoc,
          zmod2_add_self, add_zero]
      rw [h1, h2] at h0; exact (zmod2_add_eq_zero_iff.mp h0).symm
    have hsum0 : (∑ x : S, c x) = 0 := by
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨y₀, hy₀⟩
      · simp
      · obtain ⟨k, hk⟩ := heven
        calc (∑ x : S, c x) = ∑ _ : S, c ⟨y₀, hy₀⟩ :=
              Finset.sum_congr rfl fun x _ ↦ (hcoeff x).trans (hcoeff ⟨y₀, hy₀⟩).symm
          _ = ((k + k : ℕ) : ZMod 2) * c ⟨y₀, hy₀⟩ := by
              simp [Finset.sum_const, nsmul_eq_mul, hk]
          _ = 0 := by push_cast; simp [zmod2_add_self]
    intro y; rw [hcoeff y, hsum0]
  have hcard := finrank_span_eq_card hli
  rwa [show Set.range (fun x : S ↦ (x : V)) = (S : Set V) by ext; simp, Fintype.card_coe] at hcard

/-- Any pairwise non-orthogonal finite set `S` satisfies `S.card - 1 ≤ finrank (span S)`. -/
theorem card_sub_one_le_finrank_span_pairwise_nonortho {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) {S : Finset V} (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B x y = 1) :
    S.card - 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set V)) := by
  classical
  rcases Nat.even_or_odd S.card with heven | hodd
  · rw [finrank_span_pairwise_nonortho_eq_of_even hB hpair heven]; omega
  · obtain ⟨x₀, hx₀⟩ : S.Nonempty := Finset.card_pos.mp (by obtain ⟨k, hk⟩ := hodd; omega)
    have hTeven : Even (S.erase x₀).card := by
      rw [Finset.card_erase_of_mem hx₀]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    have : FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) (S : Set V)) :=
      FiniteDimensional.span_of_finite (ZMod 2) S.finite_toSet
    calc S.card - 1 = (S.erase x₀).card := (Finset.card_erase_of_mem hx₀).symm
      _ = _ := (finrank_span_pairwise_nonortho_eq_of_even hB (fun x hx y hy ↦
          hpair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) hTeven).symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr
          (Finset.erase_subset x₀ S)))

/-- In a `2 * n`-dimensional alternating `ZMod 2`-space, any pairwise non-orthogonal finite set
has cardinality at most `2 * n + 1`. -/
theorem card_pairwise_nonortho_le [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) {S : Finset V}
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B x y = 1) : S.card ≤ 2 * n + 1 := by
  have := card_sub_one_le_finrank_span_pairwise_nonortho hB hpair
  have := Submodule.finrank_le (Submodule.span (ZMod 2) (S : Set V)); omega

/-- A Lagrangian `1`-ovoid is a set `O ⊆ V \ {0}` meeting every Lagrangian subspace in exactly
one point. -/
def IsLagrangianOvoid (B : LinearMap.BilinForm (ZMod 2) V) (O : Set V) : Prop :=
  0 ∉ O ∧ ∀ L : Submodule (ZMod 2) V, IsLagrangian B L → (O ∩ (L : Set V)).ncard = 1

/-- Unfolding identity for `IsLagrangianOvoid`. -/
theorem isLagrangianOvoid_def (B : LinearMap.BilinForm (ZMod 2) V) (O : Set V) :
    B.IsLagrangianOvoid O =
      (0 ∉ O ∧ ∀ L : Submodule (ZMod 2) V, IsLagrangian B L → (O ∩ (L : Set V)).ncard = 1) := by
  rfl

/-- Characterization of `IsLagrangianOvoid`. -/
theorem isLagrangianOvoid_iff {B : LinearMap.BilinForm (ZMod 2) V} {O : Set V} :
    B.IsLagrangianOvoid O ↔
      0 ∉ O ∧ ∀ L : Submodule (ZMod 2) V, IsLagrangian B L → (O ∩ (L : Set V)).ncard = 1 :=
  Iff.rfl

/-- Distinct points of a Lagrangian `1`-ovoid are non-orthogonal. -/
theorem IsLagrangianOvoid.apply_eq_one_of_ne [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) {O : Set V}
    (hO : B.IsLagrangianOvoid O) {x y : V} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y) :
    B x y = 1 := by
  by_contra hne
  have h0 : B x y = 0 := (zmod2_eq_zero_or_one (B x y)).resolve_right hne
  have hiso : IsIsotropic B (Submodule.span (ZMod 2) ({x, y} : Set V)) :=
    isIsotropic_span_iff.mpr fun a ha b hb ↦ by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        [exact hB _; exact h0; (rw [zmod2_symm_of_isAlt hB]; exact h0); exact hB _]
  obtain ⟨L, hL, hspanL⟩ := LinearMap.BilinForm.IsIsotropic.exists_le_isLagrangian hB hiso
  have hsub : ({x, y} : Set V) ⊆ O ∩ (L : Set V) := fun z hz ↦ by
    rcases hz with rfl | rfl <;> exact ⟨‹_›, hspanL (Submodule.subset_span (by simp))⟩
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have h2 : 2 ≤ (O ∩ (L : Set V)).ncard :=
    (Set.ncard_pair hxy).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  have := hO.2 L hL; omega

/-- Every Lagrangian `1`-ovoid in a `2 * n`-dimensional binary symplectic space (`1 ≤ n`) has
cardinality `2 ^ n + 1`. -/
theorem IsLagrangianOvoid.ncard_eq [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {O : Set V}
    (hO : B.IsLagrangianOvoid O) : O.ncard = 2 ^ n + 1 := by
  classical
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let Lag := {L : Submodule (ZMod 2) V // IsLagrangian B L}
  let Of : Finset V := (Set.toFinite O).toFinset
  have hOf_mem : ∀ z : V, z ∈ Of ↔ z ∈ O := fun _ ↦ Set.Finite.mem_toFinset _
  let I : Type _ := {p : Of × Lag // p.1.1 ∈ p.2.1}
  -- Step 1: Projecting the incidence set `I` onto `Lag` is a bijection.
  have hI_right : Nat.card I = Nat.card Lag := by
    have huniq : ∀ L : Lag, ∃! x : Of, x.1 ∈ L.1 := fun L ↦ by
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hO.2 L.1 L.2)
      have hxO : x ∈ O ∩ (L.1 : Set V) := hx ▸ Set.mem_singleton x
      exact ⟨⟨x, (hOf_mem x).mpr hxO.1⟩, hxO.2, fun y hy ↦ Subtype.ext
        (Set.mem_singleton_iff.mp (hx ▸ ⟨(hOf_mem y.1).mp y.2, hy⟩))⟩
    exact Nat.card_congr
      { toFun := fun p ↦ p.1.2, invFun := fun L ↦ ⟨((huniq L).choose, L), (huniq L).choose_spec.1⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext ((huniq p.1.2).choose_spec.2 p.1.1 p.2).symm rfl)
        right_inv := fun _ ↦ rfl }
  -- Step 2: Projecting `I` onto `Of` decomposes `I` into constant-size Lagrangian fibers.
  have hI_left : Nat.card I = Of.card * ∏ j ∈ Finset.range (n - 1), (2 ^ (j + 1) + 1) := by
    let fib : Of → Type _ := fun x ↦ {L : Submodule (ZMod 2) V // IsLagrangian B L ∧ x.1 ∈ L}
    have he : Nat.card I = ∑ x : Of, Nat.card (fib x) :=
      (Nat.card_congr
        { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
          invFun := fun q ↦ ⟨(q.1, ⟨q.2.1, q.2.2.1⟩), q.2.2.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans Nat.card_sigma
    have hfib : ∀ x : Of, Nat.card (fib x) = ∏ j ∈ Finset.range (n - 1), (2 ^ (j + 1) + 1) :=
      fun x ↦ natCard_isLagrangian_mem_eq hB hnd hdim hn fun h0 ↦ hO.1 (h0 ▸ (hOf_mem x.1).mp x.2)
    rw [he, Finset.sum_congr rfl fun x _ ↦ hfib x, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_coe]
  -- Step 3: Cancel the nonzero fiber product factor against the total Lagrangian count.
  have hLag_card : Nat.card Lag =
      (2 ^ n + 1) * ∏ j ∈ Finset.range (n - 1), (2 ^ (j + 1) + 1) := by
    rw [show Nat.card Lag = ∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1) from
      natCard_isLagrangian_eq hB hnd hdim]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    rw [Finset.prod_range_succ, Nat.succ_sub_one, mul_comm]
  rw [← Set.Finite.coe_toFinset (Set.toFinite O), Set.ncard_coe_finset]
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)
    (by rw [← hI_left, hI_right, hLag_card])

/-- No Lagrangian `1`-ovoid exists in a `2 * n`-dimensional binary symplectic space for `3 ≤ n`. -/
theorem not_exists_isLagrangianOvoid_of_three_le [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 3 ≤ n) :
    ¬ ∃ O : Set V, B.IsLagrangianOvoid O := by
  rintro ⟨O, hO⟩
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let Of : Finset V := (Set.toFinite O).toFinset
  have hcard : Of.card = 2 ^ n + 1 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hO.ncard_eq hB hnd hdim (by omega)
  have hle : Of.card ≤ 2 * n + 1 := card_pairwise_nonortho_le hB hdim fun x hx y hy hxy ↦
    hO.apply_eq_one_of_ne hB ((Set.Finite.mem_toFinset _).mp hx)
      ((Set.Finite.mem_toFinset _).mp hy) hxy
  have hpow : 2 * n < 2 ^ n := by
    clear * - hn; induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  omega

/-- At `n = 2`, the `5`-element nonzero zero locus of `stdEllipticRefinement 2` is a Lagrangian
`1`-ovoid. -/
theorem isLagrangianOvoid_ellipticQuadric_two :
    (stdBinarySymplecticForm 2).IsLagrangianOvoid
      {x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) | x ≠ 0 ∧ stdEllipticRefinement 2 x = 0} := by
  refine ⟨fun h ↦ h.1 rfl, fun L hL ↦ ?_⟩
  let W := (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)
  let hq := isModTwoRefinement_stdEllipticRefinement 2
  let K : Submodule (ZMod 2) W :=
    Submodule.map L.subtype (LinearMap.ker (hq.toLinearOnIsotropic hL.isIsotropic))
  have hKdim : Module.finrank (ZMod 2) K = 1 :=
    finrank_ker_on_lagrangian_of_wittIndex_sub_one (isAlt_stdBinarySymplecticForm 2)
      (nondegenerate_stdBinarySymplecticForm 2) (finrank_stdBinarySymplecticSpace 2) (by decide) hq
      (refinementWittIndex_stdEllipticRefinement (by decide)) hL
  have hKncard : (K : Set W).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, show Nat.card ↥(K : Set W) = Nat.card ↥K from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hKdim]
    decide
  let S : Set W := {x : W | x ≠ 0 ∧ stdEllipticRefinement 2 x = 0} ∩ (L : Set W)
  have hsplit : (K : Set W) = insert 0 S := by
    ext x; rw [coe_map_ker_toLinearOnIsotropic hq hL.isIsotropic]
    simp only [S, Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
    by_cases hx : x = 0
    · subst hx; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨L.zero_mem, hq.map_zero⟩⟩
    · exact ⟨fun ⟨hxL, hqx⟩ ↦ Or.inr ⟨⟨hx, hqx⟩, hxL⟩,
        fun h ↦ h.elim (fun h0 ↦ absurd h0 hx) fun ⟨⟨_, hqx⟩, hxL⟩ ↦ ⟨hxL, hqx⟩⟩
  have hins := Set.ncard_insert_of_notMem (fun h : (0 : W) ∈ S ↦ h.1.1 rfl) (Set.toFinite S)
  change S.ncard = 1; rw [← hsplit, hKncard] at hins; omega

end SubquotientAndOvoids

/-! ### 2. Elliptic Quadric Universal Linear Extension -/

section EllipticLinearExtension

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma stdEllipticRefinement_add (n : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    stdEllipticRefinement n (x + y) =
      stdEllipticRefinement n x + stdEllipticRefinement n y + stdBinarySymplecticForm n x y :=
  isModTwoRefinement_iff.mp (isModTwoRefinement_stdEllipticRefinement n) x y

private lemma stdElliptic_plane0 {n : ℕ} (hn : 0 < n) (a b : ZMod 2) :
    stdEllipticRefinement n (a • stdBasisFst n ⟨0, hn⟩ + b • stdBasisSnd n ⟨0, hn⟩) =
      a * b + a + b := by
  classical
  simp only [stdEllipticRefinement_apply, hn, ↓reduceDIte, AlgebraicGeometry.arfInvariant_apply,
    stdBasisFst, stdBasisSnd, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma stdElliptic_plane_ne0 {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩)
    (a b : ZMod 2) :
    stdEllipticRefinement n (a • stdBasisFst n i + b • stdBasisSnd n i) = a * b := by
  classical
  have h0i : (⟨0, hn⟩ : Fin n) ≠ i := hi.symm
  simp [stdEllipticRefinement_apply, hn, AlgebraicGeometry.arfInvariant_apply, stdBasisFst,
    stdBasisSnd, Pi.single_apply, ite_mul, Finset.sum_ite_eq', h0i]

private lemma stdElliptic_fst_ne0 {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    stdEllipticRefinement n (stdBasisFst n i) = 0 := by
  simpa using stdElliptic_plane_ne0 hn hi 1 0

private lemma stdElliptic_snd_ne0 {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    stdEllipticRefinement n (stdBasisSnd n i) = 0 := by
  simpa using stdElliptic_plane_ne0 hn hi 0 1

private lemma stdElliptic_fst_add_snd_ne0 {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    stdEllipticRefinement n (stdBasisFst n i + stdBasisSnd n i) = 1 := by
  simpa using stdElliptic_plane_ne0 hn hi 1 1

private lemma stdElliptic_plane0_ne_zero {n : ℕ} (hn : 0 < n) (a b : ZMod 2)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    stdEllipticRefinement n (a • stdBasisFst n ⟨0, hn⟩ + b • stdBasisSnd n ⟨0, hn⟩) = 1 := by
  rw [stdElliptic_plane0 hn]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> [simp at hab; decide; decide; decide]

private lemma stdElliptic_plane0_add_diag {n : ℕ} (hn : 0 < n) (a b : ZMod 2)
    (hab : a ≠ 0 ∨ b ≠ 0) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    stdEllipticRefinement n
      (a • stdBasisFst n ⟨0, hn⟩ + b • stdBasisSnd n ⟨0, hn⟩ +
        (stdBasisFst n i + stdBasisSnd n i)) = 0 := by
  rw [stdEllipticRefinement_add n, stdElliptic_plane0_ne_zero hn a b hab,
    stdElliptic_fst_add_snd_ne0 hn hi,
    show stdBinarySymplecticForm n (a • stdBasisFst n ⟨0, hn⟩ + b • stdBasisSnd n ⟨0, hn⟩)
        (stdBasisFst n i + stdBasisSnd n i) = 0 by
      simpa using stdPlane_ortho hi.symm a b 1 1]
  decide

private lemma stdElliptic_two_planes {n : ℕ} (hn : 0 < n) {i j : Fin n} (hi : i ≠ ⟨0, hn⟩)
    (hj : j ≠ ⟨0, hn⟩) (hij : i ≠ j) :
    stdEllipticRefinement n
      (stdBasisFst n i + stdBasisSnd n i + (stdBasisFst n j + stdBasisSnd n j)) = 0 := by
  rw [stdEllipticRefinement_add n, stdElliptic_fst_add_snd_ne0 hn hi,
    stdElliptic_fst_add_snd_ne0 hn hj,
    show stdBinarySymplecticForm n (stdBasisFst n i + stdBasisSnd n i)
        (stdBasisFst n j + stdBasisSnd n j) = 0 by
      simpa using stdPlane_ortho hij 1 1 1 1]
  decide

private lemma elliptic_quadric_diag_zero {n : ℕ} (hn : 3 ≤ n)
    {g : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ZMod 2} (hg0 : g 0 = 0)
    (hadd : ∀ ⦃x y⦄, stdEllipticRefinement n x = 0 → stdEllipticRefinement n y = 0 →
      stdBinarySymplecticForm n x y = 0 → g (x + y) = g x + g y)
    (he : ∀ i : Fin n, i.1 ≠ 0 → g (stdBasisFst n i) = 0)
    (hf : ∀ i : Fin n, i.1 ≠ 0 → g (stdBasisSnd n i) = 0)
    (he0 : g (stdBasisFst n ⟨0, by omega⟩ + stdBasisFst n ⟨1, by omega⟩ +
        stdBasisSnd n ⟨1, by omega⟩) = 0)
    (hf0 : g (stdBasisSnd n ⟨0, by omega⟩ + stdBasisFst n ⟨1, by omega⟩ +
        stdBasisSnd n ⟨1, by omega⟩) = 0) :
    ∀ (a b : ZMod 2) (S : Finset (Fin n)), (∀ i ∈ S, i ≠ ⟨0, by omega⟩) →
      stdEllipticRefinement n (a • stdBasisFst n ⟨0, by omega⟩ + b • stdBasisSnd n ⟨0, by omega⟩ +
        ∑ i ∈ S, (stdBasisFst n i + stdBasisSnd n i)) = 0 →
      g (a • stdBasisFst n ⟨0, by omega⟩ + b • stdBasisSnd n ⟨0, by omega⟩ +
        ∑ i ∈ S, (stdBasisFst n i + stdBasisSnd n i)) = 0 := by
  classical
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩; let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  let e := stdBasisFst n; let f := stdBasisSnd n
  -- Step 1: Establish vanishing on two-plane diagonals `e i + f i + e j + f j` and plane swaps.
  have hgpair : ∀ {i j : Fin n}, i ≠ i₀ → j ≠ i₀ → i ≠ j → g (e i + f i + (e j + f j)) = 0 :=
    fun {i j} hi hj hij ↦ by
      have h12 : stdBinarySymplecticForm n (e i + e j) (f i + f j) = 0 := by
        simp only [e, f, map_add, LinearMap.add_apply, stdBinarySymplecticForm_fst_snd, ↓reduceIte,
          hij, hij.symm, add_zero, zero_add, zmod2_add_self]
      have h1 : stdEllipticRefinement n (e i + e j) = 0 := by
        rw [stdEllipticRefinement_add n, stdElliptic_fst_ne0 hn0 hi, stdElliptic_fst_ne0 hn0 hj,
          stdBinarySymplecticForm_fst_fst]; decide
      have h2 : stdEllipticRefinement n (f i + f j) = 0 := by
        rw [stdEllipticRefinement_add n, stdElliptic_snd_ne0 hn0 hi, stdElliptic_snd_ne0 hn0 hj,
          stdBinarySymplecticForm_snd_snd]; decide
      rw [show e i + f i + (e j + f j) = (e i + e j) + (f i + f j) by abel, hadd h1 h2 h12,
        hadd (stdElliptic_fst_ne0 hn0 hi) (stdElliptic_fst_ne0 hn0 hj)
          (stdBinarySymplecticForm_fst_fst n i j),
        hadd (stdElliptic_snd_ne0 hn0 hi) (stdElliptic_snd_ne0 hn0 hj)
          (stdBinarySymplecticForm_snd_snd n i j),
        he i (Fin.val_ne_of_ne hi), he j (Fin.val_ne_of_ne hj), hf i (Fin.val_ne_of_ne hi),
        hf j (Fin.val_ne_of_ne hj)]; decide
  have hswap : ∀ (a b : ZMod 2) {i j : Fin n}, (a ≠ 0 ∨ b ≠ 0) → i ≠ i₀ → j ≠ i₀ →
      g (a • e i₀ + b • f i₀ + (e i + f i)) = 0 →
      g (a • e i₀ + b • f i₀ + (e j + f j)) = 0 := fun a b {i j} hab hi hj hgi ↦ by
    by_cases hij : i = j
    · subst hij; exact hgi
    · have hp : stdBinarySymplecticForm n (a • e i₀ + b • f i₀ + (e i + f i))
          (e i + f i + (e j + f j)) = 0 := by
        rw [LinearMap.map_add₂, map_add (stdBinarySymplecticForm n _),
          show stdBinarySymplecticForm n (a • e i₀ + b • f i₀) (e i + f i) = 0 by
            simpa [e, f] using stdPlane_ortho hi.symm a b 1 1,
          show stdBinarySymplecticForm n (a • e i₀ + b • f i₀) (e j + f j) = 0 by
            simpa [e, f] using stdPlane_ortho hj.symm a b 1 1,
          map_add, isAlt_stdBinarySymplecticForm,
          show stdBinarySymplecticForm n (e i + f i) (e j + f j) = 0 by
            simpa [e, f] using stdPlane_ortho hij 1 1 1 1]; decide
      rw [show a • e i₀ + b • f i₀ + (e j + f j) =
          (a • e i₀ + b • f i₀ + (e i + f i)) + (e i + f i + (e j + f j)) by
            rw [add_assoc (a • e i₀ + b • f i₀) (e i + f i), ← add_assoc (e i + f i) (e i + f i),
              zmod2_vec_add_self, zero_add],
        hadd (stdElliptic_plane0_add_diag hn0 a b hab hi) (stdElliptic_two_planes hn0 hi hj hij) hp,
        hgi, hgpair hi hj hij, add_zero]
  -- Step 2: Strong induction on `S.card`, reducing `k ≥ 2` by peeling off a pair `{i, j}`.
  intro a b S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hS hqS
    by_cases h2 : 2 ≤ k
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let T := (S.erase i).erase j
      have hT : ∀ r ∈ T, r ≠ i₀ := fun r hr ↦
        hS r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      have hSsplit : ∑ r ∈ S, (e r + f r) =
          (∑ r ∈ T, (e r + f r)) + (e i + f i + (e j + f j)) := by
        rw [← Finset.add_sum_erase S _ hi,
          ← Finset.add_sum_erase (S.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)]; abel
      let y := a • e i₀ + b • f i₀ + ∑ r ∈ T, (e r + f r)
      have hpo : ∀ r, r ≠ i → r ≠ j → ∀ c d : ZMod 2,
          stdBinarySymplecticForm n (c • e r + d • f r) (e i + f i + (e j + f j)) = 0 :=
        fun r hri hrj c d ↦ by
          rw [map_add, show stdBinarySymplecticForm n (c • e r + d • f r) (e i + f i) = 0 by
              simpa [e, f] using stdPlane_ortho hri c d 1 1,
            show stdBinarySymplecticForm n (c • e r + d • f r) (e j + f j) = 0 by
              simpa [e, f] using stdPlane_ortho hrj c d 1 1, add_zero]
      have horth_y : stdBinarySymplecticForm n y (e i + f i + (e j + f j)) = 0 := by
        dsimp [y]; rw [LinearMap.map_add₂, hpo i₀ (hS i hi).symm (hS j hj).symm a b, zero_add,
          LinearMap.map_sum₂]
        exact Finset.sum_eq_zero fun r hr ↦ by
          simpa only [one_smul] using hpo r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr))
            (Finset.ne_of_mem_erase hr) 1 1
      have hqp := stdElliptic_two_planes hn0 (hS i hi) (hS j hj) hij
      have hqy : stdEllipticRefinement n y = 0 := by
        rw [hSsplit, ← add_assoc, stdEllipticRefinement_add n, hqp, horth_y,
          add_zero, add_zero] at hqS; exact hqS
      have hTcard : T.card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
          Finset.card_erase_of_mem hi, hcard]; omega
      rw [hSsplit, ← add_assoc, hadd hqy hqp horth_y, hgpair (hS i hi) (hS j hj) hij, add_zero]
      exact ih (k - 2) (by omega) T hTcard hT hqy
    · rcases k with _ | _
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hS0; simp only [Finset.sum_empty, add_zero] at hqS ⊢
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl
        · simpa using hg0
        · exact absurd (hqS.symm.trans (stdElliptic_plane0_ne_zero hn0 0 1 (Or.inr one_ne_zero)))
            zero_ne_one
        · exact absurd (hqS.symm.trans (stdElliptic_plane0_ne_zero hn0 1 0 (Or.inl one_ne_zero)))
            zero_ne_one
        · exact absurd (hqS.symm.trans (stdElliptic_plane0_ne_zero hn0 1 1 (Or.inl one_ne_zero)))
            zero_ne_one
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        have hi0 := hS i (Finset.mem_singleton_self i)
        have hi₁0 : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
        have hi₂0 : i₂ ≠ i₀ := by simp [i₂, i₀, Fin.ext_iff]
        have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
        simp only [Finset.sum_singleton] at hqS ⊢
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl
        · simp only [zero_smul, add_zero, zero_add] at hqS
          exact absurd (hqS.symm.trans (stdElliptic_fst_add_snd_ne0 hn0 hi0)) zero_ne_one
        · exact hswap 0 1 (Or.inr one_ne_zero) hi₁0 hi0 (by simpa [add_assoc] using hf0)
        · exact hswap 1 0 (Or.inl one_ne_zero) hi₁0 hi0 (by simpa [add_assoc] using he0)
        · have hgf02 : g (f i₀ + (e i₂ + f i₂)) = 0 := by
            simpa using hswap 0 1 (Or.inr one_ne_zero) hi₁0 hi₂0 (by simpa [add_assoc] using hf0)
          have hqf02 : stdEllipticRefinement n (f i₀ + (e i₂ + f i₂)) = 0 := by
            simpa [e, f] using stdElliptic_plane0_add_diag hn0 0 1 (Or.inr one_ne_zero) hi₂0
          have horth_fe1 : stdBinarySymplecticForm n (f i₀ + (e i₂ + f i₂)) (e i₁) = 0 := by
            rw [stdBinarySymplecticForm_fst_right]
            simp [e, f, stdBasisFst, stdBasisSnd, hi₁0, h12]
          have hqr : stdEllipticRefinement n (f i₀ + (e i₂ + f i₂) + e i₁) = 0 := by
            rw [stdEllipticRefinement_add n, hqf02, stdElliptic_fst_ne0 hn0 hi₁0, horth_fe1]
            decide
          have hgr : g (f i₀ + (e i₂ + f i₂) + e i₁) = 0 := by
            rw [hadd hqf02 (stdElliptic_fst_ne0 hn0 hi₁0) horth_fe1, hgf02,
              he i₁ (Fin.val_ne_of_ne hi₁0), add_zero]
          have horth_pr : stdBinarySymplecticForm n (e i₀ + (e i₁ + f i₁))
              (f i₀ + (e i₂ + f i₂) + e i₁) = 0 := by
            simp only [map_add, LinearMap.add_apply, e, f, stdBinarySymplecticForm_fst_fst,
              stdBinarySymplecticForm_snd_snd, stdBinarySymplecticForm_fst_snd,
              stdBinarySymplecticForm_snd_fst, hi₁0.symm, hi₂0, h12.symm, ↓reduceIte, zero_add,
              add_zero, zmod2_add_self]
          have horth_f1 : stdBinarySymplecticForm n
              (e i₀ + f i₀ + (e i₂ + f i₂)) (f i₁) = 0 := by
            rw [stdBinarySymplecticForm_snd_right]
            simp [e, f, stdBasisFst, stdBasisSnd, hi₁0, h12]
          have h1 := hadd
            (by simpa [e, f] using stdElliptic_plane0_add_diag hn0 1 0 (Or.inl one_ne_zero) hi₁0)
            hqr horth_pr
          rw [show (e i₀ + (e i₁ + f i₁)) + (f i₀ + (e i₂ + f i₂) + e i₁) =
              (e i₀ + f i₀ + (e i₂ + f i₂)) + f i₁ by
                calc _ = e i₀ + f i₀ + (e i₂ + f i₂) + f i₁ + (e i₁ + e i₁) := by abel
                  _ = _ := by rw [zmod2_vec_add_self, add_zero],
            hadd
              (by simpa [e, f] using
                stdElliptic_plane0_add_diag hn0 1 1 (Or.inl one_ne_zero) hi₂0)
              (stdElliptic_snd_ne0 hn0 hi₁0) horth_f1,
            hf i₁ (Fin.val_ne_of_ne hi₁0), add_zero,
            show g (e i₀ + (e i₁ + f i₁)) = 0 by simpa [add_assoc] using he0, hgr,
            add_zero] at h1
          exact hswap 1 1 (Or.inl one_ne_zero) hi₂0 hi0 (by simpa using h1)

private lemma elliptic_quadric_zero_of_eq_zero_on_std {n : ℕ} (hn : 3 ≤ n)
    {g : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ZMod 2} (hg0 : g 0 = 0)
    (hadd : ∀ ⦃x y⦄, stdEllipticRefinement n x = 0 → stdEllipticRefinement n y = 0 →
      stdBinarySymplecticForm n x y = 0 → g (x + y) = g x + g y)
    (he : ∀ i : Fin n, i.1 ≠ 0 → g (stdBasisFst n i) = 0)
    (hf : ∀ i : Fin n, i.1 ≠ 0 → g (stdBasisSnd n i) = 0)
    (he0 : g (stdBasisFst n ⟨0, by omega⟩ + stdBasisFst n ⟨1, by omega⟩ +
        stdBasisSnd n ⟨1, by omega⟩) = 0)
    (hf0 : g (stdBasisSnd n ⟨0, by omega⟩ + stdBasisFst n ⟨1, by omega⟩ +
        stdBasisSnd n ⟨1, by omega⟩) = 0) :
    ∀ x, stdEllipticRefinement n x = 0 → g x = 0 := by
  classical
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  let e := stdBasisFst n; let f := stdBasisSnd n
  let bad : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → Finset (Fin n) :=
    fun y ↦ Finset.univ.filter fun i : Fin n ↦ i ≠ i₀ ∧ y.1 i ≠ y.2 i
  intro x hqx
  suffices ∀ m : ℕ, ∀ y, (bad y).card = m → stdEllipticRefinement n y = 0 → g y = 0 from
    this (bad x).card x rfl hqx
  intro m; induction m with
  | zero =>
    -- Step 1: When all `i ≠ 0` planes are diagonal (`y.1 i = y.2 i`), apply the diagonal lemma.
    intro y hm hqy
    let S := Finset.univ.filter fun i : Fin n ↦ i ≠ i₀ ∧ y.1 i = 1
    have hy_eq : y = y.1 i₀ • e i₀ + y.2 i₀ • f i₀ + ∑ i ∈ S, (e i + f i) := by
      have hsame : ∀ i, i ≠ i₀ → y.1 i = y.2 i := fun i hi ↦ by
        by_contra hne; exact Finset.notMem_empty i
          (Finset.card_eq_zero.mp hm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hne⟩)
      have hsum := (sum_stdPlanes n y).symm
      rw [← Finset.insert_erase (Finset.mem_univ i₀),
        Finset.sum_insert (Finset.notMem_erase i₀ _)] at hsum
      conv_lhs => rw [hsum]
      change y.1 i₀ • e i₀ + y.2 i₀ • f i₀ + _ = _; congr 1
      rw [show S = (Finset.univ.erase i₀).filter fun i ↦ y.1 i = 1 by
        ext i; simp [S, Finset.mem_erase], Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hsame i (Finset.ne_of_mem_erase hi)]
      rcases zmod2_eq_zero_or_one (y.1 i) with hy0 | hy1 <;> [simp [hy0]; simp [hy1, e, f]]
    rw [hy_eq] at hqy ⊢
    exact elliptic_quadric_diag_zero hn hg0 hadd he hf he0 hf0 (y.1 i₀) (y.2 i₀) S
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hqy
  | succ m ih =>
    -- Step 2: Peel off one mismatched coordinate `i ≠ 0` by adding `f i` or `e i`.
    intro y hm hqy
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (bad y).card)
    have ⟨hi0, hne⟩ := (Finset.mem_filter.mp hi).2
    have peel : ∀ w, stdEllipticRefinement n w = 0 → g w = 0 →
        stdBinarySymplecticForm n y w = 0 → bad (y + w) = (bad y).erase i → g y = 0 :=
      fun w hqw hgw horth hbad' ↦ by
        have hq' : stdEllipticRefinement n (y + w) = 0 := by
          rw [stdEllipticRefinement_add n, hqy, hqw, horth]; decide
        have hstep := hadd hqy hqw horth; rw [hgw, add_zero] at hstep; rw [← hstep]
        exact ih (y + w) (by rw [hbad', Finset.card_erase_of_mem hi, hm]; rfl) hq'
    rcases zmod2_eq_zero_or_one (y.1 i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (y.2 i) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · refine peel (f i) (stdElliptic_snd_ne0 hn0 hi0) (hf i (Fin.val_ne_of_ne hi0))
        (by rw [stdBinarySymplecticForm_snd_right, h1]) ?_
      ext j; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i <;> simp [hji, f, stdBasisSnd, h1, h2, zmod2_add_self]
    · refine peel (e i) (stdElliptic_fst_ne0 hn0 hi0) (he i (Fin.val_ne_of_ne hi0))
        (by rw [stdBinarySymplecticForm_fst_right, h2]) ?_
      ext j; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i <;> simp [hji, e, stdBasisFst, h1, h2, zmod2_add_self]
    · exact absurd (h1.trans h2.symm) hne

/-- **Universal Linear Extension on Elliptic Quadrics (`3 ≤ n`)**: every map `f : V → ZMod 2`
vanishing at `0` that is orthogonally additive on the zero locus of an elliptic refinement extends
uniquely to a linear functional `α : Module.Dual (ZMod 2) V`. -/
theorem existsUnique_dual_extending_ellipticQuadric [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 3 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) (hw : B.refinementWittIndex q = n - 1) {f : V → ZMod 2}
    (hf0 : f 0 = 0)
    (hf : ∀ ⦃x y : V⦄, q x = 0 → q y = 0 → B x y = 0 → f (x + y) = f x + f y) :
    ∃! α : Module.Dual (ZMod 2) V, ∀ x : V, q x = 0 → α x = f x := by
  classical
  -- Step 1: Transport `q` along a symplectic isometry to `stdEllipticRefinement n`.
  obtain ⟨⟨φ, hφ⟩⟩ :=
    (refinementWittIndex_eq_sub_one_iff_nonempty_isometryEquiv hB hnd hdim (by omega) hq).mp hw
  have hφs : ∀ y, φ (φ.symm y) = y := φ.toLinearEquiv.apply_symm_apply
  have hsφ : ∀ x, φ.symm (φ x) = x := φ.toLinearEquiv.symm_apply_apply
  let F := f ∘ φ.symm
  have hF : ∀ ⦃x y⦄, stdEllipticRefinement n x = 0 → stdEllipticRefinement n y = 0 →
      stdBinarySymplecticForm n x y = 0 → F (x + y) = F x + F y := fun x y hx hy hxy ↦ by
    simpa [F, map_add] using hf (by rw [hφ, hφs]; exact hx) (by rw [hφ, hφs]; exact hy)
      (by rw [← φ.map_app, hφs, hφs]; exact hxy)
  -- Step 2: Construct the candidate dual `α₀` on standard coordinates and show `α₀ = F` on `q = 0`.
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₁0 : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
  let e := stdBasisFst n; let fs := stdBasisSnd n
  let a : Fin n → ZMod 2 := fun i ↦
    if i = i₀ then F (e i₀ + e i₁ + fs i₁) + F (e i₁) + F (fs i₁) else F (e i)
  let b : Fin n → ZMod 2 := fun i ↦
    if i = i₀ then F (fs i₀ + e i₁ + fs i₁) + F (e i₁) + F (fs i₁) else F (fs i)
  let α₀ := stdDual a b
  have hα₀_eq : ∀ x, stdEllipticRefinement n x = 0 → α₀ x = F x := fun x hx ↦ by
    have hg := elliptic_quadric_zero_of_eq_zero_on_std hn (g := fun y ↦ F y + α₀ y)
      (by simp [F, hf0]) (fun u v hu hv huv ↦ by rw [hF hu hv huv, map_add]; ring)
      (fun i hi ↦ by
        have hne : i ≠ i₀ := fun h ↦ hi (by simp [h, i₀])
        change F (stdBasisFst n i) + α₀ (stdBasisFst n i) = 0
        rw [stdDual_fst]; simp [a, hne, e, zmod2_add_self])
      (fun i hi ↦ by
        have hne : i ≠ i₀ := fun h ↦ hi (by simp [h, i₀])
        change F (stdBasisSnd n i) + α₀ (stdBasisSnd n i) = 0
        rw [stdDual_snd]; simp [b, hne, fs, zmod2_add_self])
      (by change F (stdBasisFst n i₀ + stdBasisFst n i₁ + stdBasisSnd n i₁) +
              α₀ (stdBasisFst n i₀ + stdBasisFst n i₁ + stdBasisSnd n i₁) = 0
          rw [map_add, map_add, stdDual_fst, stdDual_fst, stdDual_snd]
          simp [a, b, hi₁0, e, fs]; ring_nf; simp [zmod2_two])
      (by change F (stdBasisSnd n i₀ + stdBasisFst n i₁ + stdBasisSnd n i₁) +
              α₀ (stdBasisSnd n i₀ + stdBasisFst n i₁ + stdBasisSnd n i₁) = 0
          rw [map_add, map_add, stdDual_snd, stdDual_fst, stdDual_snd]
          simp [a, b, hi₁0, e, fs]; ring_nf; simp [zmod2_two]) x hx
    exact (zmod2_add_eq_zero_iff.mp hg).symm
  -- Step 3: Pull `α₀` back via `φ` and prove uniqueness by killing `δ` on all basis planes.
  refine ⟨α₀.comp (φ : V ≃ₗ[ZMod 2] _).toLinearMap, fun x hx ↦ ?_, fun β hβ ↦ ?_⟩
  · have h := hα₀_eq (φ x) (hφ x ▸ hx)
    change α₀ (φ x) = f (φ.symm (φ x)) at h; rwa [hsφ] at h
  · let δ : Module.Dual (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
      (β - α₀.comp (φ : V ≃ₗ[ZMod 2] _).toLinearMap).comp (φ.symm : _ ≃ₗ[ZMod 2] V).toLinearMap
    have hδ : ∀ y, stdEllipticRefinement n y = 0 → δ y = 0 := fun y hy ↦ by
      have hqy : q (φ.symm y) = 0 := by rw [hφ, hφs]; exact hy
      change β (φ.symm y) - α₀ (φ (φ.symm y)) = 0
      rw [hφs, hβ (φ.symm y) hqy, hα₀_eq y hy]; exact sub_self _
    have hqe1 : stdEllipticRefinement n (e i₁) = 0 := stdElliptic_fst_ne0 hn0 hi₁0
    have hqf1 : stdEllipticRefinement n (fs i₁) = 0 := stdElliptic_snd_ne0 hn0 hi₁0
    have hq_ef1 : stdEllipticRefinement n (e i₁ + fs i₁) = 1 :=
      stdElliptic_fst_add_snd_ne0 hn0 hi₁0
    have h0_trick : ∀ z, stdEllipticRefinement n z = 1 →
        stdBinarySymplecticForm n z (e i₁ + fs i₁) = 0 → δ z = 0 := fun z hqz horth ↦ by
      have h1 := hδ (z + (e i₁ + fs i₁)) (by
        rw [stdEllipticRefinement_add n, hqz, hq_ef1, horth]; decide)
      rwa [map_add, map_add, hδ _ hqe1, hδ _ hqf1, add_zero, add_zero] at h1
    have hde : ∀ i : Fin n, δ (e i) = 0 := fun i ↦ by
      by_cases hi : i = i₀
      · exact hi ▸ h0_trick _ (by simpa [e] using stdElliptic_plane0 hn0 1 0)
          (by simpa [e, fs] using stdPlane_ortho hi₁0.symm 1 0 1 1)
      · exact hδ _ (stdElliptic_fst_ne0 hn0 hi)
    have hdf : ∀ i : Fin n, δ (fs i) = 0 := fun i ↦ by
      by_cases hi : i = i₀
      · exact hi ▸ h0_trick _ (by simpa [fs] using stdElliptic_plane0 hn0 0 1)
          (by simpa [e, fs] using stdPlane_ortho hi₁0.symm 0 1 1 1)
      · exact hδ _ (stdElliptic_snd_ne0 hn0 hi)
    have hδ0 : δ = 0 := LinearMap.ext fun y ↦ by
      rw [← sum_stdPlanes n y, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_add, map_smul, map_smul, hde i, hdf i]; simp
    refine LinearMap.ext fun x ↦ ?_
    have hx0 := DFunLike.congr_fun hδ0 (φ x)
    change β (φ.symm (φ x)) - α₀ (φ (φ.symm (φ x))) = 0 at hx0
    rwa [hsφ, sub_eq_zero] at hx0

/-- Sharpness at `n = 2`: there exists `f` vanishing at `0` and orthogonally additive on the zero
locus of `stdEllipticRefinement 2` that admits no extension to `Module.Dual (ZMod 2)`. -/
theorem exists_not_extendable_ellipticQuadric_two :
    ∃ f : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) → ZMod 2,
      f 0 = 0 ∧
      (∀ ⦃x y⦄, stdEllipticRefinement 2 x = 0 → stdEllipticRefinement 2 y = 0 →
        stdBinarySymplecticForm 2 x y = 0 → f (x + y) = f x + f y) ∧
      ¬ ∃ α : Module.Dual (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)),
        ∀ x, stdEllipticRefinement 2 x = 0 → α x = f x := by
  classical
  let e1 := stdBasisFst 2 1
  let f : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ if x = e1 then 1 else 0
  have he1_ne : e1 ≠ 0 := by decide
  refine ⟨f, ite_eq_right_iff.mpr fun h ↦ absurd h.symm he1_ne, fun x y hx hy hxy ↦ ?_, ?_⟩
  · by_cases hx0 : x = 0; · subst hx0; simp [f, he1_ne.symm]
    by_cases hy0 : y = 0; · subst hy0; simp [f, he1_ne.symm]
    by_cases heq : x = y
    · subst heq; rw [zmod2_vec_add_self, zmod2_add_self]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm he1_ne
    · exact absurd (isLagrangianOvoid_ellipticQuadric_two.apply_eq_one_of_ne
        (isAlt_stdBinarySymplecticForm 2) ⟨hx0, hx⟩ ⟨hy0, hy⟩ heq |>.symm.trans hxy) one_ne_zero
  · rintro ⟨α, hα⟩
    have hn0 : 0 < 2 := Nat.zero_lt_two; have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    let v1 := stdBasisFst 2 1; let v2 := stdBasisSnd 2 1
    let v3 := stdBasisFst 2 0 + (stdBasisFst 2 1 + stdBasisSnd 2 1)
    let v4 := stdBasisSnd 2 0 + (stdBasisFst 2 1 + stdBasisSnd 2 1)
    let v5 := (stdBasisFst 2 0 + stdBasisSnd 2 0) + (stdBasisFst 2 1 + stdBasisSnd 2 1)
    have hq1 : stdEllipticRefinement 2 v1 = 0 := stdElliptic_fst_ne0 hn0 h10
    have hq2 : stdEllipticRefinement 2 v2 = 0 := stdElliptic_snd_ne0 hn0 h10
    have hq3 : stdEllipticRefinement 2 v3 = 0 := by
      simpa [v3] using stdElliptic_plane0_add_diag hn0 1 0 (Or.inl one_ne_zero) h10
    have hq4 : stdEllipticRefinement 2 v4 = 0 := by
      simpa [v4] using stdElliptic_plane0_add_diag hn0 0 1 (Or.inr one_ne_zero) h10
    have hq5 : stdEllipticRefinement 2 v5 = 0 := by
      simpa [v5] using stdElliptic_plane0_add_diag hn0 1 1 (Or.inl one_ne_zero) h10
    have hαsum : α (v1 + v2 + v3 + v4 + v5) = f v1 + f v2 + f v3 + f v4 + f v5 := by
      simp only [map_add, hα _ hq1, hα _ hq2, hα _ hq3, hα _ hq4, hα _ hq5]
    rw [show v1 + v2 + v3 + v4 + v5 = 0 by decide, map_zero] at hαsum
    exact zero_ne_one (hαsum.trans <| by
      simp [f, v1, e1, show v2 ≠ e1 by decide, show v3 ≠ e1 by decide, show v4 ≠ e1 by decide,
        show v5 ≠ e1 by decide])

end EllipticLinearExtension

end LinearMap.BilinForm
