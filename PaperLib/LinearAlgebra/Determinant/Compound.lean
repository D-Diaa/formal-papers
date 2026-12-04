module

public import PaperLib.LinearAlgebra.Matrix.Adjugate

import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The Sylvester–Franke Theorem, Adjugate Powers, and Tensor-Product Determinants

This file establishes the universal Sylvester–Franke determinant law for compound matrices and
exterior-power endomorphisms over arbitrary commutative rings, together with iterated adjugate
determinant formulas and the determinant and unit characterizations of tensor-product endomorphisms
on finitely generated free modules.

Over any commutative ring `R`, the order-`k` compound matrix `Matrix.compound k A` of
`A : Matrix (Fin m) (Fin m) R` represents the `k`-th exterior power of `A.mulVecLin`. Without
eigenvalue splitting or division-by-zero assumptions, we prove `(Matrix.compound k A).det =
A.det ^ (m - 1).choose (k - 1)` for `1 ≤ k` by grading the `k`-element subsets of `Fin m` by the
sum of their indices so that upper-triangular matrices induce block-triangular compound matrices
with diagonal blocks, deducing the identity over fields from diagonal-and-transvection generation,
and specializing from the generic polynomial matrix over `MvPolynomial (Fin m × Fin m) ℤ` via its
fraction field.

## Main declarations

* `Matrix.compound_zero`, `Matrix.det_compound_zero`, `Matrix.det_compound_of_gt`,
  `Matrix.det_compound_self`, `Matrix.det_compound_one`: boundary-degree compound matrix identities
  and determinant formulas (`k = 0`, `m < k`, `k = m`, and `k = 1`).
* `Matrix.map_compound`, `Matrix.det_compound_of_isUpperTriangular`,
  `Matrix.det_compound_transvection`, `Matrix.det_compound`, `Matrix.isUnit_compound_iff`:
  ring-homomorphism naturality, upper-triangular and transvection compound determinants, the
  universal Sylvester–Franke theorem `(compound k A).det = A.det ^ (m - 1).choose (k - 1)`, and
  compound matrix unit equivalence when `1 ≤ k ≤ m`.
* `Module.Basis.det_exteriorPower_map_of_zero`, `Module.Basis.det_exteriorPower_map_of_gt`,
  `Module.Basis.det_exteriorPower_map_self`, `Module.Basis.det_exteriorPower_map_one`,
  `Module.Basis.det_exteriorPower_map`, `Module.Basis.isUnit_exteriorPower_map_iff`,
  `LinearMap.det_exteriorPower_map_of_zero`, `LinearMap.det_exteriorPower_map_of_gt`,
  `LinearMap.det_exteriorPower_map`, `LinearMap.isUnit_exteriorPower_map_iff`: coordinate-free and
  basis-free exterior-power determinant formulas and unit characterizations.
* `Matrix.det_adjugate_of_isEmpty`, `Matrix.det_adjugate_iterate`: empty-index adjugate
  determinant and `r`-fold iterated adjugate determinant
  `(adjugate^[r] A).det = A.det ^ ((Fintype.card I - 1) ^ r)` (complementing `Matrix.det_adjugate`
  and `Matrix.adjugate_adjugate` from `Mathlib.LinearAlgebra.Matrix.Adjugate`).
* `Module.Basis.det_tensorProduct_map`, `Module.Basis.isUnit_tensorProduct_map_iff`,
  `LinearMap.det_tensorProduct_map`, `LinearMap.isUnit_tensorProduct_map_iff`: determinant and unit
  characterizations of `TensorProduct.map f g` on finite free `R`-modules.
* `Matrix.det_compound_two_diagonal_int_witness`, `Matrix.det_adjugate_iterate_int_witness`,
  `LinearMap.det_exteriorPower_two_int_witness`, `LinearMap.tensorProduct_map_int_witnesses`:
  concrete non-vacuity witnesses over `ℤ`.
-/

@[expose] public section

namespace Matrix

/-! ### Boundary degrees and ring-homomorphism naturality for compound matrices -/

section CompoundBoundary

variable {R : Type*} [CommRing R]

/-- In degree `0`, the compound matrix `compound 0 A` of `A : Matrix (Fin m) (Fin m) R` on the
one-element index type `Fin (m.choose 0)` is the identity matrix `1`. -/
@[simp]
theorem compound_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    compound 0 A = 1 := by
  ext r c
  have h1 : m.choose 0 = 1 := Nat.choose_zero_right m
  have hr : r.val < 1 := h1 ▸ r.isLt
  have hc : c.val < 1 := h1 ▸ c.isLt
  have hrc : r = c := Fin.ext (by omega)
  subst hrc
  rw [compound_apply, det_isEmpty, one_apply_eq]

/-- In degree `0`, the compound matrix `compound 0 A` of any `m × m` matrix `A` has determinant
`1`. -/
theorem det_compound_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (compound 0 A).det = 1 := by
  rw [compound_zero, det_one]

/-- When the exterior degree `k` strictly exceeds `m`, the index type `Fin (m.choose k)` is empty
and `(compound k A).det = 1`. -/
theorem det_compound_of_gt {k m : ℕ} (h : m < k) (A : Matrix (Fin m) (Fin m) R) :
    (compound k A).det = 1 := by
  have h0 : m.choose k = 0 := Nat.choose_eq_zero_of_lt h
  have : IsEmpty (Fin (m.choose k)) := by rw [h0]; infer_instance
  exact det_isEmpty

/-- In the top degree `m`, the compound matrix `compound m A` of `A : Matrix (Fin m) (Fin m) R`
has determinant `A.det`. -/
@[simp]
theorem det_compound_self {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (compound m A).det = A.det := by
  rw [compound_self, det_smul, det_one, Fintype.card_fin, Nat.choose_self, pow_one, mul_one]

/-- In degree `1`, the compound matrix `compound 1 A` of `A : Matrix (Fin m) (Fin m) R` has
determinant `A.det` for every `m : ℕ` (including `m = 0`). -/
@[simp]
theorem det_compound_one {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (compound 1 A).det = A.det := by
  rw [compound_def, LinearMap.det_toMatrix']
  let e : (Fin m → R) ≃ₗ[R] (Fin (m.choose 1) → R) := (exteriorPower.piOneEquiv m).symm
  have hconj : A.mulVecLin.exteriorPowerCoords 1 =
      e.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun v ↦ e.symm.injective ?_
    simp [e]
  rw [hconj, LinearMap.det_conj, ← Matrix.toLin'_apply', LinearMap.det_toLin']

/-- Entrywise application of a ring homomorphism `φ : R →+* S` commutes with
`Matrix.compound`. -/
theorem map_compound {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    (compound k A).map φ = compound k (A.map φ) := by
  ext r c
  rw [map_apply, compound_apply, compound_apply, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

end CompoundBoundary

/-! ### Upper-triangular blocks and the Sylvester–Franke theorem for compound matrices -/

section SylvesterFranke

variable {R : Type*} [CommRing R]

private lemma det_submatrix_eq_zero_of_isUpperTriangular {k m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : T.IsUpperTriangular)
    {s t : Set.powersetCard (Fin m) k}
    (hne_or_gt :
      (∑ i ∈ (t : Finset (Fin m)), (i : ℕ)) < ∑ i ∈ (s : Finset (Fin m)), (i : ℕ) ∨
      ((∑ i ∈ (t : Finset (Fin m)), (i : ℕ)) =
        ∑ i ∈ (s : Finset (Fin m)), (i : ℕ) ∧ s ≠ t)) :
    (T.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
      (Set.powersetCard.ofFinEmbEquiv.symm t)).det = 0 := by
  classical
  let α : Fin k ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm s
  let β : Fin k ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm t
  change (T.submatrix α β).det = 0
  rw [det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hzero : ∏ p : Fin k, T (α (σ p)) (β p) = 0 by simp [hzero]
  by_contra hprod
  have hle : ∀ p : Fin k, (α (σ p) : ℕ) ≤ (β p : ℕ) := by
    intro p
    have hp : T (α (σ p)) (β p) ≠ 0 :=
      fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ p) h0)
    by_contra hlt
    push Not at hlt
    exact hp (hT (Fin.lt_def.mpr hlt))
  have hsum_α : ∑ p : Fin k, (α (σ p) : ℕ) = ∑ i ∈ (s : Finset (Fin m)), (i : ℕ) := by
    rw [Equiv.sum_comp σ (fun p ↦ (α p : ℕ))]
    exact Set.powersetCard.sum_comp_ofFinEmbEquiv_symm s (fun i : Fin m ↦ (i : ℕ))
  have hsum_β : ∑ p : Fin k, (β p : ℕ) = ∑ i ∈ (t : Finset (Fin m)), (i : ℕ) :=
    Set.powersetCard.sum_comp_ofFinEmbEquiv_symm t (fun i : Fin m ↦ (i : ℕ))
  have hsum_le : ∑ p : Fin k, (α (σ p) : ℕ) ≤ ∑ p : Fin k, (β p : ℕ) :=
    Finset.sum_le_sum fun p _ ↦ hle p
  rcases hne_or_gt with hlt_sum | ⟨heq_sum, hst⟩
  · omega
  · have hsum_eq : ∑ p : Fin k, (α (σ p) : ℕ) = ∑ p : Fin k, (β p : ℕ) := by omega
    have hall : ∀ p : Fin k, α (σ p) = β p := by
      have hall_nat := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun p _ ↦ hle p)).mp hsum_eq
      intro p
      exact Fin.ext (hall_nat p (Finset.mem_univ p))
    apply hst
    apply SetLike.ext
    intro x
    rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    change x ∈ Set.range α ↔ x ∈ Set.range β
    simp only [Set.mem_range]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨σ.symm q, by rw [← hall, σ.apply_symm_apply, hq]⟩,
      fun ⟨p, hp⟩ ↦ ⟨σ p, by rw [hall, hp]⟩⟩

private lemma det_principal_submatrix_of_isUpperTriangular {k m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : T.IsUpperTriangular)
    (s : Set.powersetCard (Fin m) k) :
    (T.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
      (Set.powersetCard.ofFinEmbEquiv.symm s)).det = ∏ i ∈ (s : Finset (Fin m)), T.diag i := by
  let α : Fin k ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm s
  have hup : (T.submatrix α α).IsUpperTriangular := fun i j hij ↦ hT (α.strictMono hij)
  rw [det_of_isUpperTriangular hup]
  exact Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s T.diag

private lemma card_filter_mem_powersetCard {m k : ℕ} (hk : 1 ≤ k) (i : Fin m) :
    ((Finset.univ : Finset (Fin m)).powersetCard k |>.filter (fun s ↦ i ∈ s)).card =
      (m - 1).choose (k - 1) := by
  let U : Finset (Fin m) := Finset.univ.erase i
  have hUcard : U.card = m - 1 := by simp [U]
  rw [← hUcard, ← Finset.card_powersetCard (k - 1) U]
  refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hs.2, hs.1.2]⟩
    rw [Finset.mem_erase] at hx
    exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ x⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_filter] at hs₁ hs₂
    rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, heq]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hnot : i ∉ t := fun hi ↦ (Finset.mem_erase.mp (ht.1 hi)).1 rfl
    refine ⟨insert i t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnot, ht.2]; omega⟩,
      Finset.mem_insert_self i t⟩, Finset.erase_insert hnot⟩

/-- For an upper-triangular matrix `T : Matrix (Fin m) (Fin m) R` over a commutative ring and any
`1 ≤ k`, the compound matrix `compound k T` has determinant `T.det ^ (m - 1).choose (k - 1)`. -/
theorem det_compound_of_isUpperTriangular {k m : ℕ} (hk : 1 ≤ k)
    {T : Matrix (Fin m) (Fin m) R} (hT : T.IsUpperTriangular) :
    (compound k T).det = T.det ^ (m - 1).choose (k - 1) := by
  classical
  let e := Set.powersetCard.finChooseEquiv m k
  let b : Fin (m.choose k) → ℕ := fun r ↦
    ∑ i ∈ ((e.symm r : Set.powersetCard (Fin m) k) : Finset (Fin m)), (i : ℕ)
  have hBT : (compound k T).BlockTriangular b := by
    intro r c hrc
    rw [compound_apply]
    exact det_submatrix_eq_zero_of_isUpperTriangular hT (Or.inl hrc)
  rw [hBT.det]
  have hblocks : ∀ a ∈ Finset.univ.image b,
      ((compound k T).toSquareBlock b a).det =
        ∏ r ∈ Finset.univ.filter (fun r : Fin (m.choose k) ↦ b r = a), compound k T r r := by
    intro a _
    have hdiag : (compound k T).toSquareBlock b a =
        diagonal (fun u ↦ compound k T u.1 u.1) := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp [toSquareBlock_def]
      · rw [diagonal_apply_ne _ huv]
        change compound k T u.1 v.1 = 0
        rw [compound_apply]
        exact det_submatrix_eq_zero_of_isUpperTriangular hT
          (Or.inr ⟨v.2.trans u.2.symm, e.symm.injective.ne (Subtype.coe_ne_coe.mpr huv)⟩)
    rw [hdiag, det_diagonal, ← Finset.prod_subtype (Finset.univ.filter fun r ↦ b r = a)
      (fun _ ↦ Finset.mem_filter_univ _) (fun r ↦ compound k T r r)]
  rw [Finset.prod_congr rfl hblocks,
    Finset.prod_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem b), ← e.prod_comp]
  have hdiag_val : (∏ s : Set.powersetCard (Fin m) k, compound k T (e s) (e s)) =
      ∏ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ s, T.diag i := by
    have h1 : (∏ s : Set.powersetCard (Fin m) k, compound k T (e s) (e s)) =
        ∏ s : Set.powersetCard (Fin m) k, ∏ i ∈ (s : Finset (Fin m)), T.diag i := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [compound_apply, e.symm_apply_apply]
      exact det_principal_submatrix_of_isUpperTriangular hT s
    rw [h1]
    symm
    refine Finset.prod_bij
      (fun s hs ↦ (⟨s, (Finset.mem_powersetCard.mp hs).2⟩ : Set.powersetCard (Fin m) k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun t _ ↦
        ⟨t.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.2⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hdiag_val]
  have hprod_swap :
      (∏ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ s, T.diag i) =
      ∏ i : Fin m, (T.diag i) ^ (m - 1).choose (k - 1) := by
    calc
      (∏ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ s, T.diag i)
        = ∏ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ∏ i : Fin m, (if i ∈ s then T.diag i else 1) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
      _ = ∏ i : Fin m, ∏ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            (if i ∈ s then T.diag i else 1) := Finset.prod_comm
      _ = ∏ i : Fin m, (T.diag i) ^ (m - 1).choose (k - 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            card_filter_mem_powersetCard hk i]
  rw [hprod_swap, Finset.prod_pow, det_of_isUpperTriangular hT]
  rfl

/-- For any elementary transvection `transvection i j c` with `i ≠ j` over a commutative ring and
any `k : ℕ`, the compound matrix `compound k (transvection i j c)` has determinant `1`. -/
theorem det_compound_transvection (k : ℕ) {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    (compound k (transvection i j c)).det = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact det_compound_zero _
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hup : (transvection i j c).IsUpperTriangular := blockTriangular_transvection hlt.le c
      rw [det_compound_of_isUpperTriangular hk hup, det_transvection_of_ne i j hij, one_pow]
    · have htr : transpose (transvection i j c) = transvection j i c := by
        simp [transvection, transpose_add, transpose_one]
      have hup : (transvection j i c).IsUpperTriangular := blockTriangular_transvection hgt.le c
      rw [← det_transpose, ← compound_transpose, htr, det_compound_of_isUpperTriangular hk hup,
        det_transvection_of_ne j i hij.symm, one_pow]

private theorem det_compound_field {K : Type*} [Field K] {k m : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin m) (Fin m) K) :
    (compound k A).det = A.det ^ (m - 1).choose (k - 1) := by
  refine diagonal_transvection_induction
    (fun M ↦ (compound k M).det = M.det ^ (m - 1).choose (k - 1)) A
    (fun d _ ↦ det_compound_of_isUpperTriangular hk (blockTriangular_diagonal d))
    (fun t ↦ ?_) (fun X Y hX hY ↦ ?_)
  · rw [TransvectionStruct.det, one_pow]
    exact det_compound_transvection k t.hij t.c
  · rw [compound_mul, det_mul, hX, hY, det_mul, mul_pow]

/-- **Sylvester–Franke theorem for compound matrices.** Over any commutative ring `R`, for any
`m, k : ℕ` with `1 ≤ k` (including both `k ≤ m` and `m < k`, where
`(m - 1).choose (k - 1) = 0` for `1 ≤ m < k` and `det A = 1` for `m = 0`) and any
`A : Matrix (Fin m) (Fin m) R`,
`(compound k A).det = A.det ^ (m - 1).choose (k - 1)`. -/
theorem det_compound {k m : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin m) (Fin m) R) :
    (compound k A).det = A.det ^ (m - 1).choose (k - 1) := by
  let P := MvPolynomial (Fin m × Fin m) ℤ
  let K := FractionRing P
  let U : Matrix (Fin m) (Fin m) P := mvPolynomialX (Fin m) (Fin m) ℤ
  have hU_K := det_compound_field (K := K) hk (U.map (algebraMap P K))
  have hU_P : (compound k U).det = U.det ^ (m - 1).choose (k - 1) := by
    apply IsFractionRing.injective P K
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_compound, map_pow, RingHom.map_det,
      RingHom.mapMatrix_apply, hU_K]
  let ε : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij ↦ A ij.1 ij.2)
  have hUA : U.map ε = A := mvPolynomialX_map_eval₂ (Int.castRingHom R) A
  have h := congrArg ε hU_P
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_compound, map_pow, RingHom.map_det,
    RingHom.mapMatrix_apply, hUA] at h

/-- When `1 ≤ k` and `k ≤ m`, the order-`k` compound matrix `compound k A` of
`A : Matrix (Fin m) (Fin m) R` is an invertible matrix unit if and only if `A` is an invertible
matrix unit. -/
theorem isUnit_compound_iff {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (A : Matrix (Fin m) (Fin m) R) :
    IsUnit (compound k A) ↔ IsUnit A := by
  have hchoose_pos : 0 < (m - 1).choose (k - 1) := Nat.choose_pos (by omega)
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_compound hk,
    isUnit_pow_iff hchoose_pos.ne']

end SylvesterFranke

/-! ### Iterated adjugate and double-adjugate determinant laws -/

section AdjugatePowers

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- On an empty index type `I`, the adjugate of `A : Matrix I I R` has determinant `1`. -/
@[simp]
theorem det_adjugate_of_isEmpty [IsEmpty I] (A : Matrix I I R) :
    A.adjugate.det = 1 :=
  det_isEmpty

/-- **Iterated adjugate determinant law.** Over any commutative ring `R` and any finite index type
`I` (satisfying `(Fintype.card I - 1) ^ r` for `1 ≤ Fintype.card I`, and `0 ^ r` when `I` is empty
with `A.det = 1`), the `r`-fold iterated adjugate of `A : Matrix I I R` satisfies
`(adjugate^[r] A).det = A.det ^ ((Fintype.card I - 1) ^ r)`. -/
theorem det_adjugate_iterate (r : ℕ) (A : Matrix I I R) :
    (adjugate^[r] A).det = A.det ^ ((Fintype.card I - 1) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', det_adjugate, ih, ← pow_mul, pow_succ]

end AdjugatePowers

end Matrix

/-! ### Coordinate-free and basis-free exterior-power determinants -/

namespace Module.Basis

section ExteriorPower

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I]

private theorem det_exteriorPower_map_eq_det_compound (b : Basis I R M)
    (f : Module.End R M) (k : ℕ) :
    LinearMap.det (exteriorPower.map k f) =
      (Matrix.compound k (LinearMap.toMatrix (b.reindex (Fintype.equivFin I))
        (b.reindex (Fintype.equivFin I)) f)).det := by
  classical
  let m := Fintype.card I
  let b₀ : Basis (Fin m) R M := b.reindex (Fintype.equivFin I)
  let A : Matrix (Fin m) (Fin m) R := LinearMap.toMatrix b₀ b₀ f
  change LinearMap.det (exteriorPower.map k f) = (Matrix.compound k A).det
  have hmat : LinearMap.toMatrix (b₀.exteriorPower k) (b₀.exteriorPower k)
      (exteriorPower.map k f) =
      (Matrix.compound k A).submatrix (Set.powersetCard.finChooseEquiv m k)
        (Set.powersetCard.finChooseEquiv m k) := by
    ext s t
    rw [toMatrix_exteriorPower_map, Matrix.submatrix_apply, Matrix.compound_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Matrix.det_transpose]
    rfl
  rw [← LinearMap.det_toMatrix (b₀.exteriorPower k), hmat,
    Matrix.det_submatrix_equiv_self (Set.powersetCard.finChooseEquiv m k)]

omit [Fintype I] in
/-- Given a finite `R`-basis `b : Basis I R M`, the degree-`0` exterior power
`exteriorPower.map 0 f` of any endomorphism `f : Module.End R M` has determinant `1`. -/
theorem det_exteriorPower_map_of_zero [Finite I] (b : Basis I R M) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map 0 f) = 1 := by
  cases nonempty_fintype I
  rw [det_exteriorPower_map_eq_det_compound b f 0, Matrix.det_compound_zero]

/-- Given a finite `R`-basis `b : Basis I R M` and `Fintype.card I < k`, the exterior-power
endomorphism `exteriorPower.map k f` has determinant `1`. -/
theorem det_exteriorPower_map_of_gt (b : Basis I R M) {k : ℕ} (hk : Fintype.card I < k)
    (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) = 1 := by
  rw [det_exteriorPower_map_eq_det_compound b f k, Matrix.det_compound_of_gt hk]

/-- Given a finite `R`-basis `b : Basis I R M`, the top-degree exterior-power endomorphism
`exteriorPower.map (Fintype.card I) f` has determinant `LinearMap.det f`. -/
theorem det_exteriorPower_map_self (b : Basis I R M) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map (Fintype.card I) f) = LinearMap.det f := by
  classical
  rw [det_exteriorPower_map_eq_det_compound b f (Fintype.card I), Matrix.det_compound_self,
    LinearMap.det_toMatrix]

omit [Fintype I] in
/-- Given a finite `R`-basis `b : Basis I R M`, the degree-`1` exterior-power endomorphism
`exteriorPower.map 1 f` has determinant `LinearMap.det f`. -/
theorem det_exteriorPower_map_one [Finite I] (b : Basis I R M) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map 1 f) = LinearMap.det f := by
  cases nonempty_fintype I
  classical
  rw [det_exteriorPower_map_eq_det_compound b f 1, Matrix.det_compound_one,
    LinearMap.det_toMatrix]

/-- **Coordinate-free Sylvester–Franke theorem (basis-indexed).** Given a finite `R`-basis
`b : Basis I R M` over any commutative ring `R`, an endomorphism `f : Module.End R M`, and
`1 ≤ k`, `LinearMap.det (exteriorPower.map k f) =
LinearMap.det f ^ (Fintype.card I - 1).choose (k - 1)`. -/
theorem det_exteriorPower_map (b : Basis I R M) {k : ℕ} (hk : 1 ≤ k) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) =
      LinearMap.det f ^ (Fintype.card I - 1).choose (k - 1) := by
  classical
  rw [det_exteriorPower_map_eq_det_compound b f k, Matrix.det_compound hk, LinearMap.det_toMatrix]

/-- Given a finite `R`-basis `b : Basis I R M` and `1 ≤ k ≤ Fintype.card I`, the exterior-power
endomorphism `exteriorPower.map k f` is a unit in `Module.End R (⋀[R]^k M)` if and only if `f` is
a unit in `Module.End R M`. -/
theorem isUnit_exteriorPower_map_iff (b : Basis I R M) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card I) (f : Module.End R M) :
    IsUnit (exteriorPower.map k f) ↔ IsUnit f := by
  classical
  let b₀ : Basis (Fin (Fintype.card I)) R M := b.reindex (Fintype.equivFin I)
  have hFreeM : Module.Free R M := Module.Free.of_basis b₀
  have hFinM : Module.Finite R M := Module.Finite.of_basis b₀
  have hFreeExt : Module.Free R (⋀[R]^k M) := Module.Free.of_basis (b₀.exteriorPower k)
  have hFinExt : Module.Finite R (⋀[R]^k M) := Module.Finite.of_basis (b₀.exteriorPower k)
  have hchoose_pos : 0 < (Fintype.card I - 1).choose (k - 1) := Nat.choose_pos (by omega)
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_isUnit_det,
    b.det_exteriorPower_map hk f, isUnit_pow_iff hchoose_pos.ne']

end ExteriorPower

/-! ### Coordinate-free tensor-product endomorphism determinants (basis-indexed) -/

section TensorProduct

variable {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype I] [Fintype J]

/-- **Determinant of a tensor-product endomorphism (basis-indexed).** Given finite `R`-bases
`bM : Basis I R M` and `bN : Basis J R N` over any commutative ring `R`, for any endomorphisms
`f : Module.End R M` and `g : Module.End R N`,
`LinearMap.det (TensorProduct.map f g) =
  LinearMap.det f ^ Fintype.card J * LinearMap.det g ^ Fintype.card I`. -/
theorem det_tensorProduct_map (bM : Basis I R M) (bN : Basis J R N)
    (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (TensorProduct.map f g) =
      LinearMap.det f ^ Fintype.card J * LinearMap.det g ^ Fintype.card I := by
  classical
  rw [← LinearMap.det_toMatrix (bM.tensorProduct bN), TensorProduct.toMatrix_map,
    Matrix.det_kronecker, LinearMap.det_toMatrix bM, LinearMap.det_toMatrix bN]

omit [Fintype I] [Fintype J] in
/-- **Invertibility of a tensor-product endomorphism (basis-indexed).** Given finite nonempty
`R`-bases `bM : Basis I R M` and `bN : Basis J R N` over any commutative ring `R`, the
tensor-product endomorphism `TensorProduct.map f g` is a unit if and only if both `f` and `g` are
units. -/
theorem isUnit_tensorProduct_map_iff [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (bM : Basis I R M) (bN : Basis J R N)
    (f : Module.End R M) (g : Module.End R N) :
    IsUnit (TensorProduct.map f g) ↔ IsUnit f ∧ IsUnit g := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  have hFreeM : Module.Free R M := Module.Free.of_basis bM
  have hFinM : Module.Finite R M := Module.Finite.of_basis bM
  have hFreeN : Module.Free R N := Module.Free.of_basis bN
  have hFinN : Module.Finite R N := Module.Finite.of_basis bN
  have hFreeMN : Module.Free R (TensorProduct R M N) :=
    Module.Free.of_basis (bM.tensorProduct bN)
  have hFinMN : Module.Finite R (TensorProduct R M N) :=
    Module.Finite.of_basis (bM.tensorProduct bN)
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_isUnit_det, det_tensorProduct_map bM bN f g, IsUnit.mul_iff,
    isUnit_pow_iff Fintype.card_ne_zero, isUnit_pow_iff Fintype.card_ne_zero]

end TensorProduct

end Module.Basis

/-! ### Basis-free exterior-power and tensor-product endomorphism determinants -/

namespace LinearMap

section ExteriorPowerFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On any finitely generated free `R`-module `M`, the degree-`0` exterior-power endomorphism
`exteriorPower.map 0 f` has determinant `1`. -/
@[simp]
theorem det_exteriorPower_map_of_zero [Module.Free R M] [Module.Finite R M]
    (f : Module.End R M) :
    LinearMap.det (exteriorPower.map 0 f) = 1 := by
  classical
  exact (Module.Free.chooseBasis R M).det_exteriorPower_map_of_zero f

/-- On a finitely generated free `R`-module `M`, if `Module.finrank R M < k`, then
`LinearMap.det (exteriorPower.map k f) = 1`. -/
theorem det_exteriorPower_map_of_gt [Module.Free R M] [Module.Finite R M] {k : ℕ}
    (hk : Module.finrank R M < k) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have hk' : Fintype.card (Fin (Module.finrank R M)) < k := by simpa using hk
    exact (Module.finBasis R M).det_exteriorPower_map_of_gt hk' f

/-- **Basis-free Sylvester–Franke theorem.** Over a nontrivial commutative ring `R`, for any
finitely generated free `R`-module `M`, any `f : Module.End R M`, and any `1 ≤ k`,
`LinearMap.det (exteriorPower.map k f) =
  LinearMap.det f ^ (Module.finrank R M - 1).choose (k - 1)`. -/
theorem det_exteriorPower_map [Nontrivial R] [Module.Free R M] [Module.Finite R M]
    {k : ℕ} (hk : 1 ≤ k) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) =
      LinearMap.det f ^ (Module.finrank R M - 1).choose (k - 1) := by
  simpa using (Module.finBasis R M).det_exteriorPower_map hk f

/-- On a finitely generated free `R`-module `M` with `1 ≤ k ≤ Module.finrank R M`, the
exterior-power endomorphism `exteriorPower.map k f` is a unit if and only if `f` is a unit. -/
theorem isUnit_exteriorPower_map_iff [Module.Free R M] [Module.Finite R M]
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Module.finrank R M) (f : Module.End R M) :
    IsUnit (exteriorPower.map k f) ↔ IsUnit f := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton (⋀[R]^k M) := Module.subsingleton R (⋀[R]^k M)
    exact ⟨fun _ ↦ isUnit_of_subsingleton _, fun _ ↦ isUnit_of_subsingleton _⟩
  · have hkm' : k ≤ Fintype.card (Fin (Module.finrank R M)) := by simpa using hkm
    exact (Module.finBasis R M).isUnit_exteriorPower_map_iff hk hkm' f

end ExteriorPowerFree

section TensorProductFree

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- **Basis-free tensor-product endomorphism determinant.** Over any commutative ring `R`,
for finitely generated free `R`-modules `M` and `N` and endomorphisms `f : Module.End R M` and
`g : Module.End R N`,
`LinearMap.det (TensorProduct.map f g) =
  LinearMap.det f ^ Module.finrank R N * LinearMap.det g ^ Module.finrank R M`. -/
theorem det_tensorProduct_map [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (TensorProduct.map f g) =
      LinearMap.det f ^ Module.finrank R N * LinearMap.det g ^ Module.finrank R M := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · simpa using (Module.finBasis R M).det_tensorProduct_map (Module.finBasis R N) f g

/-- **Basis-free invertibility of tensor-product endomorphisms.** On finitely generated free
`R`-modules `M` and `N` of positive finite ranks (`1 ≤ Module.finrank R M` and
`1 ≤ Module.finrank R N`), `TensorProduct.map f g` is a unit if and only if both `f` and `g` are
units. -/
theorem isUnit_tensorProduct_map_iff [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    (hM : 1 ≤ Module.finrank R M) (hN : 1 ≤ Module.finrank R N)
    (f : Module.End R M) (g : Module.End R N) :
    IsUnit (TensorProduct.map f g) ↔ IsUnit f ∧ IsUnit g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton R N
    have : Subsingleton (TensorProduct R M N) := Module.subsingleton R (TensorProduct R M N)
    exact ⟨fun _ ↦ ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩,
      fun _ ↦ isUnit_of_subsingleton _⟩
  · let bM := Module.finBasis R M
    let bN := Module.finBasis R N
    have : Nonempty (Fin (Module.finrank R M)) := ⟨⟨0, hM⟩⟩
    have : Nonempty (Fin (Module.finrank R N)) := ⟨⟨0, hN⟩⟩
    exact bM.isUnit_tensorProduct_map_iff bN f g

end TensorProductFree

end LinearMap

/-! ### Concrete non-vacuity witnesses over `ℤ` -/

section Witnesses

namespace Matrix

/-- Concrete `3 × 3` Sylvester–Franke witness over `ℤ`: `diagonal ![2, 3, 5]` has determinant
`30` and order-`2` compound determinant `30 ^ 2 = 900`, and is not a matrix unit over `ℤ`. -/
theorem det_compound_two_diagonal_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![2, 3, 5]
    A.det = 30 ∧ (compound 2 A).det = 900 ∧ ¬ IsUnit (compound 2 A) := by
  intro A
  have hdet : A.det = 30 := by
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num [A]
  have hcomp : (compound 2 A).det = 900 := by
    rw [det_compound (by decide : 1 ≤ 2) A, hdet]
    norm_num
  have hnot : ¬ IsUnit (compound 2 A) := by
    rw [isUnit_iff_isUnit_det, hcomp, Int.isUnit_iff]
    omega
  exact ⟨hdet, hcomp, hnot⟩

/-- Concrete `3 × 3` iterated-adjugate witness over `ℤ`: `diagonal ![2, 1, 1]` has determinant
`2`, double adjugate `2 • diagonal ![2, 1, 1]`, and `3`-fold iterated adjugate determinant
`2 ^ 8 = 256`. -/
theorem det_adjugate_iterate_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![2, 1, 1]
    A.det = 2 ∧ adjugate (adjugate A) = (2 : ℤ) • A ∧ (adjugate^[3] A).det = 256 := by
  intro A
  have hdet : A.det = 2 := by
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num [A]
  have hadj2 : adjugate (adjugate A) = (2 : ℤ) • A := by
    rw [adjugate_adjugate A (by simp), hdet, Fintype.card_fin]
    simp
  have hiter : (adjugate^[3] A).det = 256 := by
    rw [det_adjugate_iterate 3 A, hdet, Fintype.card_fin]
    norm_num
  exact ⟨hdet, hadj2, hiter⟩

end Matrix

namespace LinearMap

/-- Concrete exterior-square witness on `Fin 4 → ℤ`: scaling by `2` has determinant `16` and
acts on `⋀[ℤ]^2 (Fin 4 → ℤ)` with determinant `16 ^ 3 = 4096`. -/
theorem det_exteriorPower_two_int_witness :
    let f : Module.End ℤ (Fin 4 → ℤ) := (2 : ℤ) • 1
    LinearMap.det f = 16 ∧ LinearMap.det (exteriorPower.map 2 f) = 4096 ∧
      ¬ IsUnit (exteriorPower.map 2 f) := by
  intro f
  have hdet : LinearMap.det f = 16 := by
    change LinearMap.det ((2 : ℤ) • (LinearMap.id : Module.End ℤ (Fin 4 → ℤ))) = 16
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
    norm_num
  have hext : LinearMap.det (exteriorPower.map 2 f) = 4096 := by
    rw [det_exteriorPower_map (by decide : 1 ≤ 2) f, hdet, Module.finrank_fin_fun]
    norm_num
  have hnot : ¬ IsUnit (exteriorPower.map 2 f) := by
    rw [isUnit_exteriorPower_map_iff (by decide : 1 ≤ 2) (by simp) f, isUnit_iff_isUnit_det,
      hdet, Int.isUnit_iff]
    omega
  exact ⟨hdet, hext, hnot⟩

/-- Concrete positive and negative tensor-product endomorphism witnesses on
`(Fin 2 → ℤ) ⊗[ℤ] (Fin 3 → ℤ)`: exhibiting an invertible pair `(1, -1)` whose tensor
product is a unit of determinant `1` and a non-invertible pair `(2 • 1, 1)` whose tensor
product is a non-unit of determinant `64`. -/
theorem tensorProduct_map_int_witnesses :
    (∃ (f : Module.End ℤ (Fin 2 → ℤ)) (g : Module.End ℤ (Fin 3 → ℤ)),
      IsUnit (TensorProduct.map f g) ∧ LinearMap.det (TensorProduct.map f g) = 1) ∧
    (∃ (f : Module.End ℤ (Fin 2 → ℤ)) (g : Module.End ℤ (Fin 3 → ℤ)),
      ¬ IsUnit (TensorProduct.map f g) ∧ LinearMap.det (TensorProduct.map f g) = 64) := by
  let id₂ : Module.End ℤ (Fin 2 → ℤ) := 1
  let neg₃ : Module.End ℤ (Fin 3 → ℤ) := (-1 : ℤ) • 1
  let dbl₂ : Module.End ℤ (Fin 2 → ℤ) := (2 : ℤ) • 1
  let id₃ : Module.End ℤ (Fin 3 → ℤ) := 1
  refine ⟨⟨id₂, neg₃, ?_⟩, ⟨dbl₂, id₃, ?_⟩⟩
  · have hdet1 : LinearMap.det id₂ = 1 := LinearMap.det_id
    have hdet2 : LinearMap.det neg₃ = -1 := by
      change LinearMap.det ((-1 : ℤ) • (LinearMap.id : Module.End ℤ (Fin 3 → ℤ))) = -1
      rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
      norm_num
    have hdet_tp : LinearMap.det (TensorProduct.map id₂ neg₃) = 1 := by
      rw [det_tensorProduct_map, hdet1, hdet2, Module.finrank_fin_fun, Module.finrank_fin_fun]
      norm_num
    have hneg : neg₃ = -1 := by simp [neg₃]
    have hunit : IsUnit (TensorProduct.map id₂ neg₃) := by
      rw [isUnit_tensorProduct_map_iff (by simp) (by simp), hneg]
      exact ⟨isUnit_one, IsUnit.neg isUnit_one⟩
    exact ⟨hunit, hdet_tp⟩
  · have hdet1 : LinearMap.det dbl₂ = 4 := by
      change LinearMap.det ((2 : ℤ) • (LinearMap.id : Module.End ℤ (Fin 2 → ℤ))) = 4
      rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
      norm_num
    have hdet2 : LinearMap.det id₃ = 1 := LinearMap.det_id
    have hdet_tp : LinearMap.det (TensorProduct.map dbl₂ id₃) = 64 := by
      rw [det_tensorProduct_map, hdet1, hdet2, Module.finrank_fin_fun, Module.finrank_fin_fun]
      norm_num
    have hnot : ¬ IsUnit (TensorProduct.map dbl₂ id₃) := by
      rw [isUnit_tensorProduct_map_iff (by simp) (by simp), not_and_or]
      left
      rw [isUnit_iff_isUnit_det, hdet1, Int.isUnit_iff]
      omega
    exact ⟨hnot, hdet_tp⟩

end LinearMap

end Witnesses
