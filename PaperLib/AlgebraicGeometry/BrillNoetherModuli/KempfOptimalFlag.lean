module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Perfect

/-!
# Kempf Optimal Flags, Galois Descent, and Levi Semistability

Constructs the Kempf optimal flag and parabolic block decomposition for a nonzero Plücker vector
`ω : PluckerIdx (r₁ * r₂) s → K` over a characteristic-zero field `K`, combining weight
triangularity, rational convex-hull closest-point uniqueness, Galois descent from
`AlgebraicClosure K`, and unified block-diagonal Levi semistability.

## Main declarations

* `TauCeti.AlgebraicGeometry.KempfFlag.pluckerWeight`, `isWeightUpperTriangular`,
  `weightDiagPart`, `blockWeight`, `isWeightUpperTriangular_inv`, `diagBlock_inv_of_blockWeight`,
  `compoundMatrix_kron_weightUpperTriangular`: weight triangularity, diagonal blocks, and
  Kronecker compound-matrix compatibility.
* `TauCeti.AlgebraicGeometry.KempfFlag.centeredWeight`, `sum_centeredWeight_inl`,
  `sum_centeredWeight_inr`, `qDot_centeredWeight_of_sum_zero`, `qDot_centeredWeight_int`:
  centered rational Plücker weights and dot-product identities.
* `TauCeti.AlgebraicGeometry.KempfFlag.galois_descent_submodule`: Galois descent for
  `Gal(AlgebraicClosure K / K)`-invariant subspaces in characteristic zero.
* `TauCeti.AlgebraicGeometry.KempfFlag.exists_kempf_optimal_blocks`: unified Kempf optimal
  parabolic block decomposition and Levi semistability over characteristic-zero fields.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TauCeti.AlgebraicGeometry.KempfFlag

universe u

/-! ### Section 1: Weight Triangularity, Diagonal Parts, and Compound Matrices -/

/-- Total weight of a Plücker index `I` under weights `(α, β)` on `Fin r₁` and `Fin r₂`. -/
def pluckerWeight {r₁ r₂ s : ℕ} (α : Fin r₁ → ℤ) (β : Fin r₂ → ℤ)
    (I : PluckerIdx (r₁ * r₂) s) : ℤ :=
  ∑ k : Fin s, (α (finProdFinEquiv.symm (I.emb k)).1 + β (finProdFinEquiv.symm (I.emb k)).2)

/-- Unfolding lemma for `pluckerWeight`. -/
lemma pluckerWeight_def {r₁ r₂ s : ℕ} (α : Fin r₁ → ℤ) (β : Fin r₂ → ℤ)
    (I : PluckerIdx (r₁ * r₂) s) : pluckerWeight α β I =
      ∑ k : Fin s, (α (finProdFinEquiv.symm (I.emb k)).1 + β (finProdFinEquiv.symm (I.emb k)).2) :=
  rfl

/-- The Plücker weight of zero weight functions is zero. -/
@[simp] lemma pluckerWeight_zero {r₁ r₂ s : ℕ} (I : PluckerIdx (r₁ * r₂) s) :
    pluckerWeight (0 : Fin r₁ → ℤ) (0 : Fin r₂ → ℤ) I = 0 := by simp [pluckerWeight]

/-- Additivity of `pluckerWeight` in the weight functions. -/
lemma pluckerWeight_add {r₁ r₂ s : ℕ} (α₁ α₂ : Fin r₁ → ℤ) (β₁ β₂ : Fin r₂ → ℤ)
    (I : PluckerIdx (r₁ * r₂) s) :
    pluckerWeight (α₁ + α₂) (β₁ + β₂) I = pluckerWeight α₁ β₁ I + pluckerWeight α₂ β₂ I := by
  simp only [pluckerWeight, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A matrix `M` is weight-upper-triangular for `w` if `M p q ≠ 0` implies `w q ≤ w p`. -/
def isWeightUpperTriangular {R : Type*} [Zero R] {r : ℕ} (w : Fin r → ℤ)
    (M : Matrix (Fin r) (Fin r) R) : Prop :=
  ∀ p q, M p q ≠ 0 → w q ≤ w p

/-- Characterization of `isWeightUpperTriangular`. -/
lemma isWeightUpperTriangular_iff {R : Type*} [Zero R] {r : ℕ} (w : Fin r → ℤ)
    (M : Matrix (Fin r) (Fin r) R) :
    isWeightUpperTriangular w M ↔ ∀ p q, M p q ≠ 0 → w q ≤ w p := Iff.rfl

/-- Positive witness: `1` is weight-upper-triangular for every weight `w`. -/
lemma isWeightUpperTriangular_one {R : Type*} [Zero R] [One R] {r : ℕ} (w : Fin r → ℤ) :
    isWeightUpperTriangular w (1 : Matrix (Fin r) (Fin r) R) := fun p q h ↦ by
  by_cases hpq : p = q; · subst hpq; exact le_rfl
  · exact absurd (by simp [hpq]) h

/-- Negative witness: the elementary lower-triangular `2 × 2` matrix fails
`isWeightUpperTriangular` for `![1, 0]`. -/
lemma not_isWeightUpperTriangular_lower :
    ¬ isWeightUpperTriangular (![1, 0] : Fin 2 → ℤ)
        (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0) :=
  fun h ↦ by have := h 1 0 (by simp); norm_num at this

/-- The weight-diagonal part of `M`, keeping only entries `M p q` with `w p = w q`. -/
def weightDiagPart {R : Type*} [Zero R] {r : ℕ} (w : Fin r → ℤ)
    (M : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  fun p q ↦ if w p = w q then M p q else 0

/-- Entrywise evaluation of `weightDiagPart`. -/
@[simp] lemma weightDiagPart_apply {R : Type*} [Zero R] {r : ℕ} (w : Fin r → ℤ)
    (M : Matrix (Fin r) (Fin r) R) (p q : Fin r) :
    weightDiagPart w M p q = if w p = w q then M p q else 0 := rfl

/-- The weight-diagonal part of the identity matrix is the identity matrix. -/
@[simp] lemma weightDiagPart_one {R : Type*} [Zero R] [One R] {r : ℕ} (w : Fin r → ℤ) :
    weightDiagPart w (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext p q; simp only [weightDiagPart_apply, Matrix.one_apply]; by_cases hpq : p = q <;> simp [hpq]

/-- Block-constant weight vector on `Fin r` obtained from `α : Fin a → ℤ` via `blockEquiv`. -/
def blockWeight {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) (α : Fin a → ℤ) : Fin r → ℤ :=
  fun p ↦ α ((blockEquiv n hn).symm p).1

/-- Pointwise evaluation of `blockWeight`. -/
lemma blockWeight_apply {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    (α : Fin a → ℤ) (p : Fin r) : blockWeight hn α p = α ((blockEquiv n hn).symm p).1 := rfl

/-- For strictly decreasing block weights `α`, weight-upper-triangularity is equivalent to
block-upper-triangularity (`block(p) ≤ block(q)`). -/
theorem isWeightUpperTriangular_blockWeight_iff {R : Type*} [Zero R] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) {α : Fin a → ℤ} (hα : StrictAnti α) (M : Matrix (Fin r) (Fin r) R) :
    isWeightUpperTriangular (blockWeight hn α) M ↔
      ∀ p q, M p q ≠ 0 → ((blockEquiv n hn).symm p).1 ≤ ((blockEquiv n hn).symm q).1 :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ hα.le_iff_ge

/-- For strictly decreasing block weights `α`, the weight-diagonal part of `M` equals its
block-diagonal assembly `blockDiagMat hn (diagBlock hn M)`. -/
theorem weightDiagPart_blockWeight_eq {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) {α : Fin a → ℤ} (hα : StrictAnti α) (M : Matrix (Fin r) (Fin r) R) :
    weightDiagPart (blockWeight hn α) M = blockDiagMat hn (diagBlock hn M) := by
  ext p q; obtain ⟨⟨i, x⟩, rfl⟩ := (blockEquiv n hn).surjective p
  obtain ⟨⟨j, y⟩, rfl⟩ := (blockEquiv n hn).surjective q
  change (if α ((blockEquiv n hn).symm _).1 = α ((blockEquiv n hn).symm _).1 then M _ _ else 0) =
    Matrix.blockDiagonal' (diagBlock hn M) ((blockEquiv n hn).symm _) ((blockEquiv n hn).symm _)
  simp only [Equiv.symm_apply_apply, hα.injective.eq_iff, Matrix.blockDiagonal'_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ↓reduceDIte, cast_eq]; rfl
  · simp [hij]

private lemma weightDiagPart_mul {R : Type*} [CommRing R] {r : ℕ} {w : Fin r → ℤ}
    {A B : Matrix (Fin r) (Fin r) R}
    (hA : isWeightUpperTriangular w A) (hB : isWeightUpperTriangular w B) :
    weightDiagPart w (A * B) = weightDiagPart w A * weightDiagPart w B := by
  ext p q; simp only [Matrix.mul_apply, weightDiagPart_apply]
  split_ifs with hpq
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hpk hkq hkq'
    · rfl
    · exact absurd (hpk.symm.trans hpq) hkq
    · exact absurd (hpq.trans hkq'.symm) hpk
    · rw [zero_mul]; by_cases hlt : w p < w k
      · rw [show A p k = 0 from by by_contra h; exact not_le_of_gt hlt (hA p k h), zero_mul]
      · rw [show B k q = 0 from by by_contra h; exact not_le_of_gt (by omega) (hB k q h), mul_zero]
  · symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hpk hkq <;> first | exact absurd (hpk.trans hkq) hpq | simp

/-- The inverse of a weight-upper-triangular invertible matrix over a field is again
weight-upper-triangular, and its weight-diagonal part is the left inverse of that of `g`. -/
theorem isWeightUpperTriangular_inv {F : Type*} [Field F] {r : ℕ} (w : Fin r → ℤ)
    (g : GL (Fin r) F) (hg : isWeightUpperTriangular w (g : Matrix (Fin r) (Fin r) F)) :
    isWeightUpperTriangular w ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) ∧
      weightDiagPart w ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) *
        weightDiagPart w (g : Matrix (Fin r) (Fin r) F) = 1 := by
  let W : ℤ → Submodule F (Fin r → F) := fun t ↦
    { carrier := {u | ∀ p, w p < t → u p = 0}
      add_mem' := fun hu hv p hp ↦ by simp [hu p hp, hv p hp]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hu p hp ↦ by simp [hu p hp] }
  have hmaps : ∀ t : ℤ, ∀ u ∈ W t, (g : Matrix (Fin r) (Fin r) F) *ᵥ u ∈ W t := by
    intro t u hu p hp; simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hne : (g : Matrix (Fin r) (Fin r) F) p q = 0
    · rw [hne, zero_mul]
    · rw [hu q (lt_of_le_of_lt (hg p q hne) hp), mul_zero]
  have hinv_maps : ∀ t : ℤ, ∀ u ∈ W t,
      ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) *ᵥ u ∈ W t := fun t u hu ↦ by
    let φ : W t →ₗ[F] W t :=
      { toFun := fun x ↦ ⟨(g : Matrix (Fin r) (Fin r) F) *ᵥ x.1, hmaps t x.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul _ c x.1) }
    have hinj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <| by
      have h' : (g : Matrix (Fin r) (Fin r) F) *ᵥ x.1 = (g : Matrix (Fin r) (Fin r) F) *ᵥ y.1 :=
        congrArg Subtype.val hxy
      simpa [Matrix.mulVec_mulVec] using
        congrArg (((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) *ᵥ ·) h'
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨u, hu⟩
    have hv' : (g : Matrix (Fin r) (Fin r) F) *ᵥ v.1 = u := congrArg Subtype.val hv
    exact (show ((g⁻¹ : GL (Fin r) F) : Matrix _ _ F) *ᵥ u = v.1 by
      rw [← hv', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]) ▸ v.2
  have hinv_tri :
      isWeightUpperTriangular w ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) := by
    intro p q hne; by_contra hlt; push Not at hlt
    have hcol : (((g⁻¹ : GL (Fin r) F) : Matrix _ _ F) *ᵥ Pi.single q 1) p =
        ((g⁻¹ : GL (Fin r) F) : Matrix _ _ F) p q := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact hne (hcol ▸ hinv_maps (w q) (Pi.single q 1)
      (fun _ hi ↦ Pi.single_eq_of_ne (fun h ↦ lt_irrefl _ (h ▸ hi)) _) p hlt)
  exact ⟨hinv_tri, by rw [← weightDiagPart_mul hinv_tri hg, Units.inv_mul, weightDiagPart_one]⟩

/-- Diagonal-block invertibility corollary of `isWeightUpperTriangular_inv` for strictly decreasing
block weights `α`. -/
theorem diagBlock_inv_of_blockWeight {F : Type*} [Field F] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) {α : Fin a → ℤ} (hα : StrictAnti α) (g : GL (Fin r) F)
    (hg : isWeightUpperTriangular (blockWeight hn α) (g : Matrix (Fin r) (Fin r) F))
    (i : Fin a) :
    diagBlock hn ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i *
        diagBlock hn (g : Matrix (Fin r) (Fin r) F) i = 1 ∧
      IsUnit (diagBlock hn (g : Matrix (Fin r) (Fin r) F) i).det ∧
      diagBlock hn ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i =
        (diagBlock hn (g : Matrix (Fin r) (Fin r) F) i)⁻¹ := by
  have hdiag := (isWeightUpperTriangular_inv (blockWeight hn α) g hg).2
  rw [weightDiagPart_blockWeight_eq hn hα, weightDiagPart_blockWeight_eq hn hα,
    ← blockDiagMat_mul] at hdiag
  have h1 : diagBlock hn (1 : Matrix (Fin r) (Fin r) F) i = 1 := by
    ext x y; change (1 : Matrix _ _ F) (blockEquiv n hn ⟨i, x⟩) (blockEquiv n hn ⟨i, y⟩) = _
    simp [Matrix.one_apply]
  have hmul : diagBlock hn ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i *
      diagBlock hn (g : Matrix (Fin r) (Fin r) F) i = 1 := by
    have h := congrArg (fun M ↦ diagBlock hn M i) hdiag; rwa [diagBlock_blockDiagMat, h1] at h
  have hdet : IsUnit (diagBlock hn (g : Matrix (Fin r) (Fin r) F) i).det :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ zero_ne_one <| by
      have h' := congrArg Matrix.det hmul; rwa [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h'
  exact ⟨hmul, hdet, (Matrix.inv_eq_left_inv hmul).symm⟩

private lemma compoundMatrix_kron_ordered_le {R G : Type*} [CommRing R]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {r₁ r₂ s : ℕ}
    {w₁ w₁' : Fin r₁ → G} {w₂ w₂' : Fin r₂ → G}
    {M₁ : Matrix (Fin r₁) (Fin r₁) R} {M₂ : Matrix (Fin r₂) (Fin r₂) R}
    (h₁ : ∀ p q, M₁ p q ≠ 0 → w₁ q ≤ w₁' p) (h₂ : ∀ p q, M₂ p q ≠ 0 → w₂ q ≤ w₂' p)
    (I J : PluckerIdx (r₁ * r₂) s)
    (hne : compoundMatrix s (kronMatrix M₁ M₂) I J ≠ 0) :
    ∑ k : Fin s, (w₁ (finProdFinEquiv.symm (J.emb k)).1 +
        w₂ (finProdFinEquiv.symm (J.emb k)).2) ≤
      ∑ k : Fin s, (w₁' (finProdFinEquiv.symm (I.emb k)).1 +
        w₂' (finProdFinEquiv.symm (I.emb k)).2) := by
  change ((kronMatrix M₁ M₂).submatrix I.emb J.emb).det ≠ 0 at hne; rw [Matrix.det_apply] at hne
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hprod : ∀ k : Fin s,
      M₁ (finProdFinEquiv.symm (I.emb (σ k))).1 (finProdFinEquiv.symm (J.emb k)).1 *
      M₂ (finProdFinEquiv.symm (I.emb (σ k))).2 (finProdFinEquiv.symm (J.emb k)).2 ≠ 0 :=
    fun k h0 ↦ hσ <| by
      change Equiv.Perm.sign σ • ∏ j : Fin s, _ = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, smul_zero]
  calc _ ≤ ∑ k : Fin s, (w₁' (finProdFinEquiv.symm (I.emb (σ k))).1 +
          w₂' (finProdFinEquiv.symm (I.emb (σ k))).2) := Finset.sum_le_sum fun k _ ↦
        add_le_add (h₁ _ _ (left_ne_zero_of_mul (hprod k)))
          (h₂ _ _ (right_ne_zero_of_mul (hprod k)))
    _ = _ := Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Compound matrix of a Kronecker product of weight-upper-triangular matrices is
weight-upper-triangular for `pluckerWeight α β`, and its weight-diagonal entries agree with those
of the Kronecker product of the weight-diagonal parts. -/
theorem compoundMatrix_kron_weightUpperTriangular {R : Type*} [CommRing R] {r₁ r₂ s : ℕ}
    {α : Fin r₁ → ℤ} {β : Fin r₂ → ℤ}
    {M₁ : Matrix (Fin r₁) (Fin r₁) R} {M₂ : Matrix (Fin r₂) (Fin r₂) R}
    (h₁ : isWeightUpperTriangular α M₁) (h₂ : isWeightUpperTriangular β M₂)
    (I J : PluckerIdx (r₁ * r₂) s) :
    (compoundMatrix s (kronMatrix M₁ M₂) I J ≠ 0 →
      pluckerWeight α β J ≤ pluckerWeight α β I) ∧
    (pluckerWeight α β I = pluckerWeight α β J →
      compoundMatrix s (kronMatrix M₁ M₂) I J =
        compoundMatrix s (kronMatrix (weightDiagPart α M₁) (weightDiagPart β M₂)) I J) := by
  refine ⟨fun hne ↦ compoundMatrix_kron_ordered_le h₁ h₂ I J hne, fun heq ↦ ?_⟩
  change ((kronMatrix M₁ M₂).submatrix I.emb J.emb).det =
    ((kronMatrix (weightDiagPart α M₁) (weightDiagPart β M₂)).submatrix I.emb J.emb).det
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  by_cases hall : ∀ k : Fin s,
      α (finProdFinEquiv.symm (I.emb (σ k))).1 = α (finProdFinEquiv.symm (J.emb k)).1 ∧
      β (finProdFinEquiv.symm (I.emb (σ k))).2 = β (finProdFinEquiv.symm (J.emb k)).2
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    change M₁ _ _ * M₂ _ _ = weightDiagPart α M₁ _ _ * weightDiagPart β M₂ _ _
    simp only [weightDiagPart_apply, (hall k).1, (hall k).2, ↓reduceIte]
  · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
    have hrhs : ∏ k : Fin s, ((kronMatrix (weightDiagPart α M₁)
        (weightDiagPart β M₂)).submatrix I.emb J.emb) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) <| by
        change weightDiagPart α M₁ _ _ * weightDiagPart β M₂ _ _ = 0
        by_cases hα : α (finProdFinEquiv.symm (I.emb (σ k₀))).1 =
            α (finProdFinEquiv.symm (J.emb k₀)).1
        · simp only [weightDiagPart_apply, hk₀ hα, ↓reduceIte, mul_zero]
        · simp only [weightDiagPart_apply, hα, ↓reduceIte, zero_mul]
    have hlhs : ∏ k : Fin s, ((kronMatrix M₁ M₂).submatrix I.emb J.emb) (σ k) k = 0 := by
      by_contra hne
      have hle : ∀ k : Fin s,
          α (finProdFinEquiv.symm (J.emb k)).1 ≤ α (finProdFinEquiv.symm (I.emb (σ k))).1 ∧
          β (finProdFinEquiv.symm (J.emb k)).2 ≤ β (finProdFinEquiv.symm (I.emb (σ k))).2 := fun k ↦
        have hk : M₁ (finProdFinEquiv.symm (I.emb (σ k))).1 (finProdFinEquiv.symm (J.emb k)).1 *
            M₂ (finProdFinEquiv.symm (I.emb (σ k))).2 (finProdFinEquiv.symm (J.emb k)).2 ≠ 0 :=
          fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ k) h0)
        ⟨h₁ _ _ (left_ne_zero_of_mul hk), h₂ _ _ (right_ne_zero_of_mul hk)⟩
      have hstrict : α (finProdFinEquiv.symm (J.emb k₀)).1 + β (finProdFinEquiv.symm (J.emb k₀)).2 <
          α (finProdFinEquiv.symm (I.emb (σ k₀))).1 +
            β (finProdFinEquiv.symm (I.emb (σ k₀))).2 := by
        have := (hle k₀).1; have := (hle k₀).2
        by_cases hα : α (finProdFinEquiv.symm (I.emb (σ k₀))).1 =
            α (finProdFinEquiv.symm (J.emb k₀)).1
        · have := hk₀ hα; omega
        · omega
      have hlt : pluckerWeight α β J < pluckerWeight α β I :=
        (Finset.sum_lt_sum (fun k _ ↦ add_le_add (hle k).1 (hle k).2)
          ⟨k₀, Finset.mem_univ k₀, hstrict⟩).trans_eq (Fintype.sum_equiv σ _ _ fun _ ↦ rfl)
      exact lt_irrefl _ (heq ▸ hlt)
    rw [hlhs, hrhs]

/-! ### Section 2: Centered Plücker Weights and Closest-Point Variational Theory -/

/-- Centered rational Plücker weight vector in `Fin r₁ ⊕ Fin r₂ → ℚ`, whose sum over each
summand vanishes when `0 < r₁` and `0 < r₂`. -/
def centeredWeight (r₁ r₂ s : ℕ) (I : PluckerIdx (r₁ * r₂) s) : Fin r₁ ⊕ Fin r₂ → ℚ :=
  Sum.elim
    (fun p ↦ (∑ k : Fin s, if (finProdFinEquiv.symm (I.emb k)).1 = p then (1 : ℚ) else 0) -
      (s : ℚ) / (r₁ : ℚ))
    (fun q ↦ (∑ k : Fin s, if (finProdFinEquiv.symm (I.emb k)).2 = q then (1 : ℚ) else 0) -
      (s : ℚ) / (r₂ : ℚ))

/-- Left-block evaluation of `centeredWeight`. -/
@[simp] lemma centeredWeight_inl (r₁ r₂ s : ℕ) (I : PluckerIdx (r₁ * r₂) s) (p : Fin r₁) :
    centeredWeight r₁ r₂ s I (Sum.inl p) =
      (∑ k : Fin s, if (finProdFinEquiv.symm (I.emb k)).1 = p then (1 : ℚ) else 0) -
        (s : ℚ) / (r₁ : ℚ) := rfl

/-- Right-block evaluation of `centeredWeight`. -/
@[simp] lemma centeredWeight_inr (r₁ r₂ s : ℕ) (I : PluckerIdx (r₁ * r₂) s) (q : Fin r₂) :
    centeredWeight r₁ r₂ s I (Sum.inr q) =
      (∑ k : Fin s, if (finProdFinEquiv.symm (I.emb k)).2 = q then (1 : ℚ) else 0) -
        (s : ℚ) / (r₂ : ℚ) := rfl

private lemma sum_indicator_sub_avg {r s : ℕ} (hr : 0 < r) (f : Fin s → Fin r) :
    ∑ p : Fin r, ((∑ k : Fin s, if f k = p then (1 : ℚ) else 0) - (s : ℚ) / (r : ℚ)) = 0 := by
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp [hr_ne]; ring

/-- The left block sum of `centeredWeight` vanishes when `0 < r₁`. -/
lemma sum_centeredWeight_inl {r₁ r₂ s : ℕ} (hr₁ : 0 < r₁) (I : PluckerIdx (r₁ * r₂) s) :
    ∑ p : Fin r₁, centeredWeight r₁ r₂ s I (Sum.inl p) = 0 :=
  sum_indicator_sub_avg hr₁ fun k ↦ (finProdFinEquiv.symm (I.emb k)).1

/-- The right block sum of `centeredWeight` vanishes when `0 < r₂`. -/
lemma sum_centeredWeight_inr {r₁ r₂ s : ℕ} (hr₂ : 0 < r₂) (I : PluckerIdx (r₁ * r₂) s) :
    ∑ q : Fin r₂, centeredWeight r₁ r₂ s I (Sum.inr q) = 0 :=
  sum_indicator_sub_avg hr₂ fun k ↦ (finProdFinEquiv.symm (I.emb k)).2

/-- Dot product of `centeredWeight` with any trace-zero rational vector `(w₁, w₂)`. -/
lemma qDot_centeredWeight_of_sum_zero {r₁ r₂ s : ℕ} (I : PluckerIdx (r₁ * r₂) s)
    {w₁ : Fin r₁ → ℚ} {w₂ : Fin r₂ → ℚ}
    (hw₁ : ∑ p : Fin r₁, w₁ p = 0) (hw₂ : ∑ q : Fin r₂, w₂ q = 0) :
    qDot (centeredWeight r₁ r₂ s I) (Sum.elim w₁ w₂) =
      ∑ k : Fin s, (w₁ (finProdFinEquiv.symm (I.emb k)).1 +
        w₂ (finProdFinEquiv.symm (I.emb k)).2) := by
  change ∑ x : Fin r₁ ⊕ Fin r₂, centeredWeight r₁ r₂ s I x * Sum.elim w₁ w₂ x = _
  rw [Fintype.sum_sum_type]; simp only [centeredWeight_inl, centeredWeight_inr, Sum.elim_inl,
    Sum.elim_inr, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁, hw₂, mul_zero, sub_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin r₂)))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]

/-- Dot product of `centeredWeight` with trace-zero integer weights equals `pluckerWeight`. -/
lemma qDot_centeredWeight_int {r₁ r₂ s : ℕ} (I : PluckerIdx (r₁ * r₂) s)
    {α : Fin r₁ → ℤ} {β : Fin r₂ → ℤ}
    (hα : ∑ p : Fin r₁, α p = 0) (hβ : ∑ q : Fin r₂, β q = 0) :
    qDot (centeredWeight r₁ r₂ s I) (Sum.elim (fun p ↦ (α p : ℚ)) (fun q ↦ (β q : ℚ))) =
      (pluckerWeight α β I : ℚ) := by
  rw [qDot_centeredWeight_of_sum_zero I (by exact_mod_cast hα) (by exact_mod_cast hβ)]
  simp [pluckerWeight]

/-! ### Section 3: Closest-Point Optimality and Global Uniqueness of Kempf Flags -/
private noncomputable def closestPt {r₁ r₂ s : ℕ} (S : Finset (PluckerIdx (r₁ * r₂) s))
    (hS : S.Nonempty) : Fin r₁ ⊕ Fin r₂ → ℚ :=
  Classical.choose (exists_closest_point_qConvHull (hS.image (centeredWeight r₁ r₂ s)))

private lemma closestPt_spec {r₁ r₂ s : ℕ} (S : Finset (PluckerIdx (r₁ * r₂) s))
    (hS : S.Nonempty) : closestPt S hS ∈ qConvHull (S.image (centeredWeight r₁ r₂ s)) ∧
    (∀ I ∈ S, qNormSq (closestPt S hS) ≤ qDot (closestPt S hS) (centeredWeight r₁ r₂ s I)) :=
  have h := Classical.choose_spec
    (exists_closest_point_qConvHull (hS.image (centeredWeight r₁ r₂ s)))
  ⟨h.1, fun _ hI ↦ h.2.2.1 _ (Finset.mem_image_of_mem _ hI)⟩

private lemma closestPt_sum_zero {r₁ r₂ s : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (S : Finset (PluckerIdx (r₁ * r₂) s)) (hS : S.Nonempty) :
    (∑ p : Fin r₁, closestPt S hS (Sum.inl p) = 0) ∧
    (∑ q : Fin r₂, closestPt S hS (Sum.inr q) = 0) := by
  obtain ⟨c, _, _, hp⟩ := (closestPt_spec S hS).1
  have hsum : ∀ {ι : Type} [Fintype ι] (f : ι → Fin r₁ ⊕ Fin r₂),
      (∀ I ∈ S, ∑ i : ι, centeredWeight r₁ r₂ s I (f i) = 0) →
      ∑ i : ι, closestPt S hS (f i) = 0 := fun f hf ↦ by
    rw [hp]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hx; rw [← Finset.mul_sum, hf I hIS, mul_zero]
  exact ⟨hsum Sum.inl fun I _ ↦ sum_centeredWeight_inl hr₁ I,
    hsum Sum.inr fun I _ ↦ sum_centeredWeight_inr hr₂ I⟩

private lemma closestPt_var_bound {r₁ r₂ s : ℕ} (S : Finset (PluckerIdx (r₁ * r₂) s))
    (hS : S.Nonempty) (v : Fin r₁ ⊕ Fin r₂ → ℚ) (m : ℚ) (hm : 0 ≤ m)
    (hdot : ∀ I ∈ S, m ≤ qDot (centeredWeight r₁ r₂ s I) v) :
    m ≤ qDot (closestPt S hS) v ∧
    m ^ 2 ≤ qNormSq (closestPt S hS) * qNormSq v ∧
    (0 < m → m ^ 2 = qNormSq (closestPt S hS) * qNormSq v →
      v = (m / qNormSq (closestPt S hS)) • closestPt S hS) := by
  obtain ⟨c, hc0, hc1, hp⟩ := (closestPt_spec S hS).1
  have hge : m ≤ qDot (closestPt S hS) v := by
    rw [hp, qDot_sum_left, show m = ∑ x ∈ S.image (centeredWeight r₁ r₂ s), c x * m by
      rw [← Finset.sum_mul, hc1, one_mul]]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hx
    rw [qDot_smul_left]; exact mul_le_mul_of_nonneg_left (hdot I hIS) (hc0 _ hx)
  have hcs := qDot_sq_le (closestPt S hS) v
  refine ⟨hge, by nlinarith, fun hm_pos heq ↦ ?_⟩
  have hp_pos : 0 < qNormSq (closestPt S hS) := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (qNormSq_nonneg _), zero_mul] at heq; nlinarith
  have hdoteq : qDot (closestPt S hS) v = m := by nlinarith
  obtain ⟨t, ht⟩ := (qDot_sq_eq_iff ((qNormSq_pos_iff _).mp hp_pos)).mp
    (by rw [qDot_comm, hdoteq, mul_comm, heq])
  have h1 : qDot (closestPt S hS) v = t * qNormSq (closestPt S hS) := by
    rw [ht, qDot_smul_right]; rfl
  exact (show t = m / qNormSq (closestPt S hS) by rw [eq_div_iff hp_pos.ne']; linarith) ▸ ht

private lemma closestPt_exists_attaining {r₁ r₂ s : ℕ}
    (S : Finset (PluckerIdx (r₁ * r₂) s)) (hS : S.Nonempty) :
    ∃ I ∈ S, qDot (centeredWeight r₁ r₂ s I) (closestPt S hS) = qNormSq (closestPt S hS) := by
  obtain ⟨⟨c, hc0, hc1, hp_eq⟩, hp_var⟩ := closestPt_spec S hS
  by_contra hnone; push Not at hnone
  have hstrict : ∀ x ∈ S.image (centeredWeight r₁ r₂ s),
      qNormSq (closestPt S hS) < qDot x (closestPt S hS) := fun x hx ↦ by
    obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hx
    have hle := hp_var I hIS; rw [qDot_comm] at hle
    exact lt_of_le_of_ne hle (Ne.symm (hnone I hIS))
  obtain ⟨x₀, hx₀, hc₀_pos⟩ : ∃ x ∈ S.image (centeredWeight r₁ r₂ s), 0 < c x := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun x hx ↦ le_antisymm (hall x hx) (hc0 x hx)]
  have hlt : qNormSq (closestPt S hS) <
      ∑ x ∈ S.image (centeredWeight r₁ r₂ s), c x * qDot x (closestPt S hS) :=
    (show qNormSq (closestPt S hS) =
        ∑ x ∈ S.image (centeredWeight r₁ r₂ s), c x * qNormSq (closestPt S hS) by
      rw [← Finset.sum_mul, hc1, one_mul]).trans_lt <| Finset.sum_lt_sum
      (fun x hx ↦ mul_le_mul_of_nonneg_left (hstrict x hx).le (hc0 x hx))
      ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hstrict x₀ hx₀) hc₀_pos⟩
  have hself : qNormSq (closestPt S hS) =
      ∑ x ∈ S.image (centeredWeight r₁ r₂ s), c x * qDot x (closestPt S hS) := by
    change qDot (closestPt S hS) (closestPt S hS) = _; conv_lhs => arg 1; rw [hp_eq]
    rw [qDot_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ qDot_smul_left _ _ _
  linarith

private lemma sum_blockEquiv {M : Type*} [AddCommMonoid M] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) (f : Fin r → M) :
    ∑ p : Fin r, f p = ∑ i : Fin a, ∑ x : Fin (n i), f (blockEquiv n hn ⟨i, x⟩) := by
  rw [← Fintype.sum_equiv (blockEquiv n hn) _ f fun _ ↦ rfl]
  exact Fintype.sum_sigma (fun s : Σ i, Fin (n i) ↦ f (blockEquiv n hn s))

private lemma sum_blockEquiv_const {M : Type*} [AddCommMonoid M] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) (g : Fin a → M) :
    ∑ p : Fin r, g ((blockEquiv n hn).symm p).1 = ∑ i : Fin a, n i • g i := by
  rw [sum_blockEquiv hn]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_blockWeight {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) (α : Fin a → ℤ) :
    ∑ p : Fin r, blockWeight hn α p = ∑ i : Fin a, (n i : ℤ) * α i := by
  simpa [blockWeight, nsmul_eq_mul] using sum_blockEquiv_const hn α

private lemma blockExp_apply {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    {α : Type*} (μ : ∀ i : Fin a, Fin (n i) → α) (i : Fin a) (x : Fin (n i)) :
    μ ((blockEquiv n hn).symm (blockEquiv n hn ⟨i, x⟩)).1
      ((blockEquiv n hn).symm (blockEquiv n hn ⟨i, x⟩)).2 = μ i x := by
  have h : (blockEquiv n hn).symm (blockEquiv n hn ⟨i, x⟩) = ⟨i, x⟩ := Equiv.symm_apply_apply _ _
  generalize (blockEquiv n hn).symm (blockEquiv n hn ⟨i, x⟩) = s at h; subst h; rfl

private def shiftW {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) (c₁ c₂ : ℤ)
    (μ : ∀ i : Fin a, Fin (n i) → ℤ) : Fin r → ℤ :=
  let e : Fin r → ℤ := fun p ↦ μ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2
  fun p ↦ c₁ * e p - c₂ * ∑ q, e q

private lemma sum_shiftW {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) (c : ℤ)
    (μ : ∀ i : Fin a, Fin (n i) → ℤ) : ∑ p : Fin r, shiftW hn ((r : ℤ) * c) c μ p = 0 := by
  simp [shiftW, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma gl_inv_coe {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F) :
    ((g : Matrix (Fin r) (Fin r) F))⁻¹ = ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) :=
  Matrix.inv_eq_left_inv (Units.inv_mul g)

private def mapGL {R S : Type*} [CommRing R] [CommRing S] {r : ℕ} (f : R →+* S)
    (g : GL (Fin r) R) : GL (Fin r) S :=
  ⟨(g : Matrix (Fin r) (Fin r) R).map f, ((g⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R).map f,
   by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one f (map_zero f) (map_one f)],
   by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one f (map_zero f) (map_one f)]⟩

private lemma mapGL_inv {R S : Type*} [CommRing R] [CommRing S] {r : ℕ} (f : R →+* S)
    (g : GL (Fin r) R) :
    (((mapGL f g)⁻¹ : GL (Fin r) S) : Matrix (Fin r) (Fin r) S) =
      ((g⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R).map f := rfl

private def blockDiagGL {F : Type*} [Field F] {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    (h : ∀ i : Fin a, GL (Fin (n i)) F) : GL (Fin r) F :=
  ⟨blockDiagMat hn (fun i ↦ (((h i)⁻¹ : GL (Fin (n i)) F) : Matrix _ _ F)),
   blockDiagMat hn (fun i ↦ (h i : Matrix _ _ F)),
   by rw [← blockDiagMat_mul]; simp, by rw [← blockDiagMat_mul]; simp⟩

private lemma sum_block_rat {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) (f : Fin a → ℚ) :
    ∑ p : Fin r, f ((blockEquiv n hn).symm p).1 = ∑ i : Fin a, (n i : ℚ) * f i := by
  simpa [nsmul_eq_mul] using sum_blockEquiv_const hn f

private lemma mem_span_comp {K F : Type*} [Field K] [Field F] {r : ℕ} (f : K →+* F)
    {S : Set (Fin r → K)} {W : Submodule F (Fin r → F)}
    (hS : ∀ u ∈ S, f ∘ u ∈ W) {u : Fin r → K} (hu : u ∈ Submodule.span K S) : f ∘ u ∈ W :=
  Submodule.span_induction (p := fun y _ ↦ f ∘ y ∈ W) hS
    ((show f ∘ (0 : Fin r → K) = 0 from funext fun _ ↦ map_zero f) ▸ W.zero_mem)
    (fun x y _ _ hx hy ↦
      (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ ↦ map_add f _ _) ▸ W.add_mem hx hy)
    (fun c x _ hx ↦
      (show f ∘ (c • x) = f c • (f ∘ x) from funext fun _ ↦ map_mul f _ _) ▸ W.smul_mem _ hx) hu

private noncomputable def glOfBasis {F : Type*} [Field F] {r : ℕ}
    (v : Module.Basis (Fin r) F (Fin r → F)) : GL (Fin r) F :=
  ⟨Matrix.of fun i j ↦ v j i, Matrix.of fun i j ↦ v.equivFun (Pi.single j 1) i,
   by ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hval := congrFun (v.sum_repr (Pi.single j 1)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hval
      rw [← hval]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
   by ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hv : v j = ∑ k : Fin r, v j k • Pi.single k (1 : F) := by ext m; simp [Pi.single_apply]
      have hrep : v.equivFun (v j) i = ∑ k : Fin r, v j k * v.equivFun (Pi.single k 1) i := by
        conv_lhs => rw [hv]
        simp [map_sum, Finset.sum_apply, smul_eq_mul]
      rw [← show v.equivFun (v j) i = if i = j then 1 else 0 by
        simp [Module.Basis.equivFun_self, eq_comm], hrep]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩

private noncomputable def basisOfGL {F : Type*} [Field F] {r : ℕ}
    (g : GL (Fin r) F) : Module.Basis (Fin r) F (Fin r → F) :=
  (Pi.basisFun F (Fin r)).map
    { toFun := fun u ↦ (g : Matrix (Fin r) (Fin r) F) *ᵥ u
      map_add' := Matrix.mulVec_add _
      map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul]
      invFun := fun u ↦ ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) *ᵥ u
      left_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec] }

private lemma basisOfGL_apply {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F) (j : Fin r) :
    basisOfGL g j = (g : Matrix (Fin r) (Fin r) F).col j := by
  ext i; simp [basisOfGL, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col]

private lemma finrank_span_basis_image {F : Type*} [Field F] {r : ℕ}
    (v : Module.Basis (Fin r) F (Fin r → F)) (S : Finset (Fin r)) :
    Module.finrank F (Submodule.span F (v '' (S : Set (Fin r)))) = S.card := by
  let V := Submodule.span F (v '' (S : Set (Fin r))); have hlin : LinearIndependent F
      (fun s : S ↦ (⟨v s.1, Submodule.subset_span ⟨s.1, s.2, rfl⟩⟩ : V)) :=
    LinearIndependent.of_comp V.subtype
      (v.linearIndependent.comp (fun s : S ↦ s.1) Subtype.val_injective)
  have hspan : ⊤ ≤ Submodule.span F (Set.range fun s : S ↦
      (⟨v s.1, Submodule.subset_span ⟨s.1, s.2, rfl⟩⟩ : V)) := by
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : V) ∈ _) ?_
      (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) hx
    rintro _ ⟨k, hk, rfl⟩; exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hlin hspan), Fintype.card_coe]

private def weightSubspace {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F)
    (w : Fin r → ℚ) (t : ℚ) : Submodule F (Fin r → F) :=
  Submodule.span F ((fun p ↦ (g : Matrix (Fin r) (Fin r) F).col p) '' {p : Fin r | t ≤ w p})

private lemma exists_decreasing_values {r : ℕ} (hr : 0 < r) (w : Fin r → ℚ) :
    ∃ (a : ℕ) (t : Fin a → ℚ), 0 < a ∧ StrictAnti t ∧
      (∀ p : Fin r, ∃ i : Fin a, w p = t i) ∧ (∀ i : Fin a, ∃ p : Fin r, w p = t i) := by
  classical
  let vals : Finset ℚ := Finset.univ.image w; let emb : Fin vals.card ↪o ℚ := vals.orderEmbOfFin rfl
  have hrange : Set.range emb = (vals : Set ℚ) := Finset.range_orderEmbOfFin vals rfl
  refine ⟨vals.card, fun i ↦ emb i.rev,
    Finset.card_pos.mpr ⟨w ⟨0, hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    fun _ _ hij ↦ emb.strictMono (Fin.rev_lt_rev.mpr hij), fun p ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, hj⟩ : w p ∈ Set.range emb :=
      hrange.symm ▸ Finset.mem_image_of_mem w (Finset.mem_univ p)
    exact ⟨j.rev, by simp [hj]⟩
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hrange ▸ Set.mem_range_self i.rev))
    exact ⟨p, hp⟩

private lemma flagOfWeight {F : Type*} [Field F] {r a : ℕ} (ha : 0 < a)
    (g : GL (Fin r) F) (w : Fin r → ℚ) (t : Fin a → ℚ) (ht : StrictAnti t)
    (hvals : ∀ p : Fin r, ∃ i : Fin a, w p = t i) :
    ∃ A : Flag F r a, ∀ i : Fin a, A.sub i.succ = weightSubspace g w (t i) := by
  let sub : Fin (a + 1) → Submodule F (Fin r → F) := fun k ↦
    if h : k.1 = 0 then ⊥ else weightSubspace g w (t ⟨k.1 - 1, by omega⟩)
  have hsucc : ∀ i : Fin a, sub i.succ = weightSubspace g w (t i) := fun i ↦ by simp [sub]
  have htop : sub (Fin.last a) = ⊤ := by
    rw [show Fin.last a = (⟨a - 1, by omega⟩ : Fin a).succ from Fin.ext (by simp; omega), hsucc]
    apply eq_top_iff.mpr; have hall : {p : Fin r | t ⟨a - 1, by omega⟩ ≤ w p} = Set.univ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := hvals p; rw [hi]
      exact ht.antitone (show i ≤ ⟨a - 1, by omega⟩ from Nat.le_sub_one_of_lt i.2)
    rw [weightSubspace, hall, Set.image_univ,
      show Set.range (fun p ↦ (g : Matrix (Fin r) (Fin r) F).col p) = Set.range (basisOfGL g) by
        congr 1; funext p; exact (basisOfGL_apply g p).symm, (basisOfGL g).span_eq]
  have hmono : Monotone sub := fun k₁ k₂ hle ↦ by
    by_cases h1 : k₁.1 = 0
    · simp only [sub, h1, ↓reduceDIte, bot_le]
    · have h2 : k₂.1 ≠ 0 := by omega
      simp only [sub, h1, h2, ↓reduceDIte]
      exact Submodule.span_mono (Set.image_mono fun _ hp ↦
        le_trans (ht.antitone (show (⟨k₁.1 - 1, by omega⟩ : Fin a) ≤ ⟨k₂.1 - 1, by omega⟩ from
          by change k₁.1 - 1 ≤ k₂.1 - 1; omega)) hp)
  exact ⟨⟨sub, by simp [sub], htop, hmono⟩, hsucc⟩

private lemma weightSubspace_transfer {F : Type*} [Field F] {r a : ℕ} {t : Fin a → ℚ}
    (ht : StrictAnti t) (g₁ g₂ : GL (Fin r) F) {w₁ w₂ : Fin r → ℚ}
    (hw₁ : ∀ p, ∃ i, w₁ p = t i) (hw₂ : ∀ p, ∃ i, w₂ p = t i)
    (heq : ∀ i : Fin a, weightSubspace g₁ w₁ (t i) = weightSubspace g₂ w₂ (t i)) :
    (∀ i, (Finset.univ.filter fun p : Fin r ↦ w₁ p = t i).card =
          (Finset.univ.filter fun p : Fin r ↦ w₂ p = t i).card) ∧
    (∀ f : ℚ → ℚ, ∑ p : Fin r, f (w₁ p) = ∑ p : Fin r, f (w₂ p)) ∧
    (∀ p q, (((g₁⁻¹ * g₂ : GL (Fin r) F) : Matrix _ _ F) p q ≠ 0 → w₂ q ≤ w₁ p)) ∧
    (∀ s : ℚ, weightSubspace g₁ w₁ s = weightSubspace g₂ w₂ s) := by
  classical
  have hge : ∀ i : Fin a, (Finset.univ.filter fun p : Fin r ↦ t i ≤ w₁ p).card =
      (Finset.univ.filter fun p : Fin r ↦ t i ≤ w₂ p).card := fun i ↦ by
    have hsp : ∀ (g : GL (Fin r) F) (w : Fin r → ℚ),
        Module.finrank F (weightSubspace g w (t i)) =
        (Finset.univ.filter fun p : Fin r ↦ t i ≤ w p).card := fun g w ↦ by
      rw [← show Submodule.span F (basisOfGL g '' ((Finset.univ.filter fun p : Fin r ↦
          t i ≤ w p : Finset (Fin r)) : Set (Fin r))) = weightSubspace g w (t i) by
        congr 1; ext x; simp [basisOfGL_apply], finrank_span_basis_image]
    rw [← hsp g₁ w₁, ← hsp g₂ w₂, heq i]
  have hcard : ∀ i : Fin a, (Finset.univ.filter fun p : Fin r ↦ w₁ p = t i).card =
      (Finset.univ.filter fun p : Fin r ↦ w₂ p = t i).card := fun i ↦ by
    have hsp : ∀ (v : Fin r → ℚ), (Finset.univ.filter fun p : Fin r ↦ t i ≤ v p).card =
        (Finset.univ.filter fun p : Fin r ↦ v p = t i).card +
        (Finset.univ.filter fun p : Fin r ↦ t i < v p).card := fun v ↦ by
      rw [show Finset.univ.filter (fun p : Fin r ↦ t i ≤ v p) =
          (Finset.univ.filter fun p : Fin r ↦ v p = t i) ∪
          (Finset.univ.filter fun p : Fin r ↦ t i < v p) by
        ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.eq_or_lt.elim (fun h1 ↦ Or.inl h1.symm) Or.inr,
          fun h ↦ h.elim (fun h1 ↦ h1.ge) le_of_lt⟩,
        Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith)]
    have hgt : (Finset.univ.filter fun p : Fin r ↦ t i < w₁ p).card =
        (Finset.univ.filter fun p : Fin r ↦ t i < w₂ p).card := by
      by_cases hi0 : i.1 = 0
      · have h0 : ∀ (v : Fin r → ℚ), (∀ p, ∃ j, v p = t j) →
            Finset.univ.filter (fun p : Fin r ↦ t i < v p) = ∅ := fun v hv ↦ by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          obtain ⟨j, hj⟩ := hv p; exact hj ▸ ht.antitone (show i.1 ≤ j.1 by omega)
        rw [h0 w₁ hw₁, h0 w₂ hw₂]
      · let j : Fin a := ⟨i.1 - 1, by omega⟩
        have hfilt : ∀ (v : Fin r → ℚ), (∀ p, ∃ k, v p = t k) →
            Finset.univ.filter (fun p : Fin r ↦ t i < v p) =
            Finset.univ.filter (fun p : Fin r ↦ t j ≤ v p) := fun v hv ↦ by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨k, hk⟩ := hv p; rw [hk, ht.lt_iff_gt, ht.le_iff_ge]
          change k.1 < i.1 ↔ k.1 ≤ i.1 - 1; omega
        rw [hfilt w₁ hw₁, hfilt w₂ hw₂, hge j]
    have := hsp w₁; have := hsp w₂; have := hge i; omega
  have hfib : ∀ (f : ℚ → ℚ) (v : Fin r → ℚ), (∀ p, ∃ i, v p = t i) → ∑ p : Fin r, f (v p) =
      ∑ i : Fin a, ((Finset.univ.filter fun p : Fin r ↦ v p = t i).card : ℚ) * f (t i) := by
    intro f v hv; let idx : Fin r → Fin a := fun p ↦ Classical.choose (hv p)
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Finset.univ.filter (fun p : Fin r ↦ idx p = i) =
        Finset.univ.filter (fun p : Fin r ↦ v p = t i) by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Classical.choose_spec (hv p), ht.injective.eq_iff], ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  refine ⟨hcard, fun f ↦ by
      rw [hfib f w₁ hw₁, hfib f w₂ hw₂]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcard i],
    fun p q hne ↦ ?_, fun s ↦ ?_⟩
  · by_contra hlt; push Not at hlt; obtain ⟨i, hi⟩ := hw₂ q
    have hmem : (g₂ : Matrix (Fin r) (Fin r) F).col q ∈
        Submodule.span F (basisOfGL g₁ '' {k : Fin r | t i ≤ w₁ k}) := by
      have h1 : (g₂ : Matrix (Fin r) (Fin r) F).col q ∈ weightSubspace g₂ w₂ (t i) :=
        Submodule.subset_span ⟨q, show t i ≤ w₂ q from hi.ge, rfl⟩
      rw [← heq i, weightSubspace] at h1
      rwa [show (fun k ↦ (g₁ : Matrix (Fin r) (Fin r) F).col k) = basisOfGL g₁ from
        funext fun k ↦ (basisOfGL_apply g₁ k).symm] at h1
    have hrep0 : (basisOfGL g₁).repr ((g₂ : Matrix (Fin r) (Fin r) F).col q) p = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ (basisOfGL g₁).repr y p = 0) ?_
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hmem
      rintro _ ⟨k, hk, rfl⟩; rw [(basisOfGL g₁).repr_self, Finsupp.single_apply]
      have hkp : k ≠ p := fun he ↦ not_le.mpr hlt (hi ▸ he ▸ hk); simp [hkp]
    exact hne ((show (((g₁⁻¹ * g₂ : GL (Fin r) F) : Matrix _ _ F) p q) =
      (basisOfGL g₁).repr ((g₂ : Matrix _ _ F).col q) p by
        simp [basisOfGL, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]).trans hrep0)
  · by_cases hex : ∃ i : Fin a, s ≤ t i
    · let Si : Finset (Fin a) := Finset.univ.filter fun i ↦ s ≤ t i
      have hSne : Si.Nonempty :=
        let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ : Fin a := Si.max' hSne
      have hset : ∀ (v : Fin r → ℚ), (∀ p, ∃ i, v p = t i) →
          {p : Fin r | s ≤ v p} = {p : Fin r | t i₀ ≤ v p} := fun v hv ↦ by
        ext p; change s ≤ v p ↔ t i₀ ≤ v p; obtain ⟨i, hi⟩ := hv p; rw [hi]
        exact ⟨fun hs ↦ ht.antitone (Si.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩)),
          le_trans (Finset.mem_filter.mp (Si.max'_mem hSne)).2⟩
      rw [weightSubspace, weightSubspace, hset w₁ hw₁, hset w₂ hw₂]; exact heq i₀
    · push Not at hex
      have hmt : ∀ (v : Fin r → ℚ), (∀ p, ∃ i, v p = t i) → {p : Fin r | s ≤ v p} = ∅ :=
        fun v hv ↦ Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          let ⟨i, hi⟩ := hv p; not_lt.mpr (hi ▸ hp) (hex i)
      rw [weightSubspace, weightSubspace, hmt w₁ hw₁, hmt w₂ hw₂, Set.image_empty, Set.image_empty]

private lemma adapted_basis_weight_transfer {F : Type*} [Field F] {r a : ℕ} (ha : 0 < a)
    (g : GL (Fin r) F) (w : Fin r → ℚ) (t : Fin a → ℚ) (ht : StrictAnti t)
    (hvals : ∀ p : Fin r, ∃ i : Fin a, w p = t i)
    (A : Flag F r a) (hA : ∀ i : Fin a, A.sub i.succ = weightSubspace g w (t i))
    (v : Module.Basis (Fin r) F (Fin r → F))
    (hv : ∀ k : Fin (a + 1), A.sub k = Submodule.span F (v '' {p : Fin r | v p ∈ A.sub k})) :
    ∃ w_v : Fin r → ℚ,
      (∀ s : ℚ, weightSubspace (glOfBasis v) w_v s = weightSubspace g w s) ∧
      (∑ p : Fin r, w_v p = ∑ p : Fin r, w p) ∧
      (∑ p : Fin r, (w_v p) ^ 2 = ∑ p : Fin r, (w p) ^ 2) ∧
      (∀ p q : Fin r,
        (((glOfBasis v)⁻¹ * g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) p q ≠ 0 →
        w q ≤ w_v p) := by
  classical
  have hex : ∀ p : Fin r, (Finset.univ.filter fun k : Fin a ↦ v p ∈ A.sub k.succ).Nonempty :=
    fun p ↦ ⟨⟨a - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hlast : (⟨a - 1, by omega⟩ : Fin a).succ = Fin.last a := Fin.ext (by simp; omega)
      rw [hlast, A.top_eq]; exact Submodule.mem_top⟩⟩
  let kOf : Fin r → Fin a := fun p ↦ (Finset.univ.filter fun k ↦ v p ∈ A.sub k.succ).min' (hex p)
  let w_v : Fin r → ℚ := fun p ↦ t (kOf p)
  have heq : ∀ i : Fin a, weightSubspace (glOfBasis v) w_v (t i) = weightSubspace g w (t i) := by
    intro i; rw [← hA i, hv i.succ, weightSubspace]
    have hset : {p : Fin r | t i ≤ w_v p} = {p : Fin r | v p ∈ A.sub i.succ} := by
      ext p; change t i ≤ t (kOf p) ↔ v p ∈ A.sub i.succ; rw [ht.le_iff_ge]
      exact ⟨fun hle ↦ A.mono (Fin.succ_le_succ_iff.mpr hle)
          (Finset.mem_filter.mp (Finset.min'_mem _ (hex p))).2,
        fun hmem ↦ Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)⟩
    rw [hset]; rfl
  have htr := weightSubspace_transfer ht (glOfBasis v) g (fun p ↦ ⟨kOf p, rfl⟩) hvals heq
  exact ⟨w_v, htr.2.2.2, htr.2.1 id, htr.2.1 (· ^ 2), htr.2.2.1⟩

private def orbitVec {F : Type*} [Field F] {r₁ r₂ s : ℕ}
    (ω : PluckerIdx (r₁ * r₂) s → F) (g₁ : GL (Fin r₁) F) (g₂ : GL (Fin r₂) F) :
    PluckerIdx (r₁ * r₂) s → F :=
  compoundMatrix s (kronMatrix ((g₁⁻¹ : GL (Fin r₁) F) : Matrix (Fin r₁) (Fin r₁) F)
    ((g₂⁻¹ : GL (Fin r₂) F) : Matrix (Fin r₂) (Fin r₂) F)) *ᵥ ω

private lemma orbitVec_map {R S : Type*} [Field R] [Field S] {r₁ r₂ s : ℕ} (f : R →+* S)
    (ω : PluckerIdx (r₁ * r₂) s → R) (g₁ : GL (Fin r₁) R) (g₂ : GL (Fin r₂) R) :
    f ∘ orbitVec ω g₁ g₂ = orbitVec (f ∘ ω) (mapGL f g₁) (mapGL f g₂) := by
  have hi : ∀ {r : ℕ} (g : GL (Fin r) R),
      (((mapGL f g)⁻¹ : GL (Fin r) S) : Matrix (Fin r) (Fin r) S) =
        ((g⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R).map f := fun _ ↦ rfl
  funext I; simp only [orbitVec, hi, ← kronMatrix_map, ← compoundMatrix_map, Matrix.mulVec,
    dotProduct, Function.comp_apply, map_sum, map_mul, Matrix.map_apply]

private lemma orbitVec_change_basis {F : Type*} [Field F] {r₁ r₂ s : ℕ}
    (ω : PluckerIdx (r₁ * r₂) s → F) (g₁ h₁ : GL (Fin r₁) F) (g₂ h₂ : GL (Fin r₂) F) :
    orbitVec ω h₁ h₂ = compoundMatrix s (kronMatrix
        (((h₁⁻¹ * g₁ : GL (Fin r₁) F) : Matrix (Fin r₁) (Fin r₁) F))
        (((h₂⁻¹ * g₂ : GL (Fin r₂) F) : Matrix (Fin r₂) (Fin r₂) F))) *ᵥ orbitVec ω g₁ g₂ := by
  simp only [orbitVec, Matrix.mulVec_mulVec, ← compoundMatrix_mul, ← kronMatrix_mul]
  congr 3 <;> rw [Units.val_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private noncomputable def orbitSupp {F : Type*} [Field F] {r₁ r₂ s : ℕ}
    (ω : PluckerIdx (r₁ * r₂) s → F) (g₁ : GL (Fin r₁) F) (g₂ : GL (Fin r₂) F) :
    Finset (PluckerIdx (r₁ * r₂) s) := by
  classical exact Finset.univ.filter fun I ↦ orbitVec ω g₁ g₂ I ≠ 0

private lemma orbitSupp_nonempty {F : Type*} [Field F] {r₁ r₂ s : ℕ}
    {ω : PluckerIdx (r₁ * r₂) s → F} (hω : ω ≠ 0) (g₁ : GL (Fin r₁) F) (g₂ : GL (Fin r₂) F) :
    (orbitSupp ω g₁ g₂).Nonempty := by
  classical
  have hne : orbitVec ω g₁ g₂ ≠ 0 := fun h0 ↦ hω <| by
    have h1 := orbitVec_change_basis ω g₁ 1 g₂ 1
    rw [h0, Matrix.mulVec_zero] at h1; simpa [orbitVec] using h1
  obtain ⟨I, hI⟩ : ∃ I, orbitVec ω g₁ g₂ I ≠ 0 := Function.ne_iff.mp hne
  exact ⟨I, by simp [orbitSupp, hI]⟩

private lemma transfer_closestPt {F : Type*} [Field F] {r₁ r₂ s : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {ω : PluckerIdx (r₁ * r₂) s → F} (hω : ω ≠ 0)
    {M : ℚ} (hM_pos : 0 < M)
    (hM_max : ∀ h₁ h₂, qNormSq (closestPt (orbitSupp ω h₁ h₂) (orbitSupp_nonempty hω h₁ h₂)) ≤ M)
    (u₁ H₁ : GL (Fin r₁) F) (u₂ H₂ : GL (Fin r₂) F) (v₁ : Fin r₁ → ℚ) (v₂ : Fin r₂ → ℚ)
    (hq_M : qNormSq (closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂)) = M)
    (hv₁_sum : ∑ i, v₁ i =
      ∑ i, closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂) (Sum.inl i))
    (hv₁_sq : ∑ i, (v₁ i) ^ 2 =
      ∑ i, (closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂) (Sum.inl i)) ^ 2)
    (hv₂_sum : ∑ j, v₂ j =
      ∑ j, closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂) (Sum.inr j))
    (hv₂_sq : ∑ j, (v₂ j) ^ 2 =
      ∑ j, (closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂) (Sum.inr j)) ^ 2)
    (ht₁ : ∀ i k, (((H₁⁻¹ * u₁ : GL (Fin r₁) F) : Matrix _ _ F) i k ≠ 0 →
      closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂) (Sum.inl k) ≤ v₁ i))
    (ht₂ : ∀ j k, (((H₂⁻¹ * u₂ : GL (Fin r₂) F) : Matrix _ _ F) j k ≠ 0 →
      closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂) (Sum.inr k) ≤ v₂ j)) :
    Sum.elim v₁ v₂ = closestPt (orbitSupp ω H₁ H₂) (orbitSupp_nonempty hω H₁ H₂) ∧
    (∀ I ∈ orbitSupp ω H₁ H₂, M ≤ qDot (centeredWeight r₁ r₂ s I) (Sum.elim v₁ v₂)) := by
  classical
  let q := closestPt (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂)
  let qH := closestPt (orbitSupp ω H₁ H₂) (orbitSupp_nonempty hω H₁ H₂)
  have hq_zero := closestPt_sum_zero hr₁ hr₂ (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂)
  have hnorm : qNormSq (Sum.elim v₁ v₂) = M := by
    have hsq : ∀ f : Fin r₁ ⊕ Fin r₂ → ℚ,
        qNormSq f = ∑ i, (f (Sum.inl i)) ^ 2 + ∑ j, (f (Sum.inr j)) ^ 2 := fun f ↦ by
      change ∑ x : Fin r₁ ⊕ Fin r₂, f x * f x = _; rw [Fintype.sum_sum_type]; simp [sq]
    simpa [hsq, hv₁_sq, hv₂_sq] using hq_M
  have hdot_H : ∀ I ∈ orbitSupp ω H₁ H₂, M ≤ qDot (centeredWeight r₁ r₂ s I) (Sum.elim v₁ v₂) := by
    intro I hI; have hI_ne : orbitVec ω H₁ H₂ I ≠ 0 := (Finset.mem_filter.mp hI).2
    rw [orbitVec_change_basis ω u₁ H₁ u₂ H₂] at hI_ne
    simp only [Matrix.mulVec, dotProduct] at hI_ne
    obtain ⟨J, _, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI_ne
    have hJ_var : M ≤ qDot (centeredWeight r₁ r₂ s J) q := by
      have hv := (closestPt_spec (orbitSupp ω u₁ u₂) (orbitSupp_nonempty hω u₁ u₂)).2 J
        (Finset.mem_filter.mpr ⟨Finset.mem_univ J, right_ne_zero_of_mul hJ⟩)
      rwa [hq_M, qDot_comm] at hv
    rw [qDot_centeredWeight_of_sum_zero I (hv₁_sum.trans hq_zero.1) (hv₂_sum.trans hq_zero.2)]
    rw [show q = Sum.elim (fun i ↦ q (Sum.inl i)) (fun j ↦ q (Sum.inr j)) by ext x; cases x <;> rfl,
      qDot_centeredWeight_of_sum_zero J hq_zero.1 hq_zero.2] at hJ_var
    exact le_trans hJ_var (compoundMatrix_kron_ordered_le ht₁ ht₂ I J (left_ne_zero_of_mul hJ))
  have hvb := closestPt_var_bound (orbitSupp ω H₁ H₂) (orbitSupp_nonempty hω H₁ H₂)
    (Sum.elim v₁ v₂) M hM_pos.le hdot_H
  have hqH_eq : qNormSq qH = M := by
    have hle := hM_max H₁ H₂; have hsq := hvb.2.1; rw [hnorm] at hsq; nlinarith
  have hvec := hvb.2.2 hM_pos (by rw [hqH_eq, hnorm]; ring)
  rw [hqH_eq, div_self hM_pos.ne', one_smul] at hvec; exact ⟨hvec, hdot_H⟩

private lemma kempf_weightSubspace_unique {F : Type*} [Field F] {r₁ r₂ s : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {ω : PluckerIdx (r₁ * r₂) s → F} (hω : ω ≠ 0)
    {M : ℚ} (hM_pos : 0 < M)
    (hM_max : ∀ h₁ h₂, qNormSq (closestPt (orbitSupp ω h₁ h₂) (orbitSupp_nonempty hω h₁ h₂)) ≤ M)
    (g₁ g₁' : GL (Fin r₁) F) (g₂ g₂' : GL (Fin r₂) F)
    (hg : qNormSq (closestPt (orbitSupp ω g₁ g₂) (orbitSupp_nonempty hω g₁ g₂)) = M)
    (hg' : qNormSq (closestPt (orbitSupp ω g₁' g₂') (orbitSupp_nonempty hω g₁' g₂')) = M) :
    let p := closestPt (orbitSupp ω g₁ g₂) (orbitSupp_nonempty hω g₁ g₂)
    let p' := closestPt (orbitSupp ω g₁' g₂') (orbitSupp_nonempty hω g₁' g₂')
    (∀ t : ℚ, weightSubspace g₁ (fun i ↦ p (Sum.inl i)) t =
      weightSubspace g₁' (fun i ↦ p' (Sum.inl i)) t) ∧
    (∀ t : ℚ, weightSubspace g₂ (fun j ↦ p (Sum.inr j)) t =
      weightSubspace g₂' (fun j ↦ p' (Sum.inr j)) t) := by
  intro p p'; have hpair : ∀ {r : ℕ} (hr : 0 < r) (u u' : GL (Fin r) F) (w w' : Fin r → ℚ),
      ∃ (H : GL (Fin r) F) (wH w'H : Fin r → ℚ),
        (∀ t, weightSubspace H wH t = weightSubspace u w t) ∧
        (∀ t, weightSubspace H w'H t = weightSubspace u' w' t) ∧
        (∑ i, wH i = ∑ i, w i) ∧ (∑ i, (wH i) ^ 2 = ∑ i, (w i) ^ 2) ∧
        (∑ i, w'H i = ∑ i, w' i) ∧ (∑ i, (w'H i) ^ 2 = ∑ i, (w' i) ^ 2) ∧
        (∀ i j, (((H⁻¹ * u : GL (Fin r) F) : Matrix _ _ F) i j ≠ 0 → w j ≤ wH i)) ∧
        (∀ i j, (((H⁻¹ * u' : GL (Fin r) F) : Matrix _ _ F) i j ≠ 0 → w' j ≤ w'H i)) := by
    intro r hr u u' w w'; obtain ⟨a, t, ha, ht, hvals, _⟩ := exists_decreasing_values hr w
    obtain ⟨a', t', ha', ht', hvals', _⟩ := exists_decreasing_values hr w'
    obtain ⟨A, hA⟩ := flagOfWeight ha u w t ht hvals
    obtain ⟨A', hA'⟩ := flagOfWeight ha' u' w' t' ht' hvals'
    obtain ⟨v, hvA, hvA'⟩ := exists_common_adapted_basis A A'
    obtain ⟨wH, h1, h2, h3, h4⟩ := adapted_basis_weight_transfer ha u w t ht hvals A hA v hvA
    obtain ⟨w'H, h1', h2', h3', h4'⟩ :=
      adapted_basis_weight_transfer ha' u' w' t' ht' hvals' A' hA' v hvA'
    exact ⟨glOfBasis v, wH, w'H, h1, h1', h2, h3, h2', h3', h4, h4'⟩
  obtain ⟨H₁, w₁H, w₁'H, h1_sub, h1'_sub, h1_sum, h1_sq, h1'_sum, h1'_sq, h1_tri, h1'_tri⟩ :=
    hpair hr₁ g₁ g₁' (fun i ↦ p (Sum.inl i)) (fun i ↦ p' (Sum.inl i))
  obtain ⟨H₂, w₂H, w₂'H, h2_sub, h2'_sub, h2_sum, h2_sq, h2'_sum, h2'_sq, h2_tri, h2'_tri⟩ :=
    hpair hr₂ g₂ g₂' (fun j ↦ p (Sum.inr j)) (fun j ↦ p' (Sum.inr j))
  have hsame := (transfer_closestPt hr₁ hr₂ hω hM_pos hM_max g₁ H₁ g₂ H₂ w₁H w₂H hg
    h1_sum h1_sq h2_sum h2_sq h1_tri h2_tri).1.trans
    (transfer_closestPt hr₁ hr₂ hω hM_pos hM_max g₁' H₁ g₂' H₂ w₁'H w₂'H hg'
      h1'_sum h1'_sq h2'_sum h2'_sq h1'_tri h2'_tri).1.symm
  exact ⟨fun t ↦ by
      rw [← h1_sub t, show w₁H = w₁'H from funext fun i ↦ congrFun hsame (Sum.inl i), h1'_sub t],
    fun t ↦ by
      rw [← h2_sub t, show w₂H = w₂'H from funext fun j ↦ congrFun hsame (Sum.inr j), h2'_sub t]⟩

/-! ### Section 4: Galois Descent and Unified Levi Semistability -/

/-- Galois descent for subspaces of `Fin r → AlgebraicClosure K` in characteristic zero:
every `Gal(AlgebraicClosure K / K)`-invariant subspace is spanned by its `K`-rational points. -/
theorem galois_descent_submodule {K : Type u} [Field K] [CharZero K] {r : ℕ}
    (V : Submodule (AlgebraicClosure K) (Fin r → AlgebraicClosure K))
    (hV : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (u : Fin r → AlgebraicClosure K), u ∈ V → (σ ∘ u) ∈ V) :
    V = Submodule.span (AlgebraicClosure K)
      ((fun u : Fin r → K ↦ algebraMap K (AlgebraicClosure K) ∘ u) ''
        {u : Fin r → K | algebraMap K (AlgebraicClosure K) ∘ u ∈ V}) := by
  classical
  let F := AlgebraicClosure K
  let W : Submodule F (Fin r → F) := Submodule.span F
    ((fun u : Fin r → K ↦ algebraMap K F ∘ u) '' {u : Fin r → K | algebraMap K F ∘ u ∈ V})
  have hWV : W ≤ V := Submodule.span_le.mpr fun _ ⟨_, hu, h⟩ ↦ h ▸ hu
  apply le_antisymm _ hWV; by_contra hnot
  have hex : ∃ n : ℕ, ∃ v ∈ V, v ∉ W ∧ (Finset.univ.filter fun i : Fin r ↦ v i ≠ 0).card = n := by
    obtain ⟨v, hvV, hvW⟩ : ∃ v ∈ V, v ∉ W := by by_contra h; push Not at h; exact hnot h
    exact ⟨_, v, hvV, hvW, rfl⟩
  let n : ℕ := Nat.find hex; obtain ⟨v, hvV, hvW, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ u ∈ V, (Finset.univ.filter fun i : Fin r ↦ u i ≠ 0).card < n → u ∈ W :=
    fun u huV hlt ↦ by by_contra huW; exact Nat.find_min hex hlt ⟨u, huV, huW, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, v i₀ ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ hvW (h0 ▸ W.zero_mem)
  let v' : Fin r → F := (v i₀)⁻¹ • v; have hv'V : v' ∈ V := V.smul_mem _ hvV
  have hv'W : v' ∉ W := fun h ↦ hvW <| by
    rw [show v = v i₀ • v' by simp [v', smul_smul, mul_inv_cancel₀ hi₀]]; exact W.smul_mem _ h
  have hv'i₀ : v' i₀ = 1 := inv_mul_cancel₀ hi₀
  have hcard' : (Finset.univ.filter fun i : Fin r ↦ v' i ≠ 0).card = n :=
    (show Finset.univ.filter (fun i : Fin r ↦ v' i ≠ 0) =
      Finset.univ.filter (fun i : Fin r ↦ v i ≠ 0) by ext i; simp [v', inv_ne_zero hi₀]) ▸ hcard
  have hfixed : ∀ (σ : F ≃ₐ[K] F) (i : Fin r), σ (v' i) = v' i := by
    intro σ; let d : Fin r → F := (σ ∘ v') - v'
    have hd_sub : Finset.univ.filter (fun i : Fin r ↦ d i ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin r ↦ v' i ≠ 0).erase i₀ := fun i hi ↦ by
      have hdi : σ (v' i) - v' i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hdi (by rw [heq, hv'i₀, map_one, sub_self]),
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ hdi (by rw [h0, map_zero, sub_self])⟩⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin r ↦ v' i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by rw [hv'i₀]; exact one_ne_zero⟩
    have hdW : d ∈ W := hmin d (V.sub_mem (hV σ v' hv'V) hv'V) <| by
      have h1 := Finset.card_le_card hd_sub; rw [Finset.card_erase_of_mem hi₀_mem, hcard'] at h1
      have hpos : 0 < n := hcard' ▸ Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩; omega
    have hd0 : d = 0 := by
      by_contra hd_ne
      obtain ⟨j, hj⟩ : ∃ j : Fin r, d j ≠ 0 := Function.ne_iff.mp hd_ne
      have hj_mem : j ∈ Finset.univ.filter (fun i : Fin r ↦ v' i ≠ 0) :=
        Finset.mem_of_mem_erase (hd_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      let v'' : Fin r → F := v' - (v' j * (d j)⁻¹) • d
      have hv''W : v'' ∉ W := fun h ↦ hv'W <|
        (show v' = v'' + (v' j * (d j)⁻¹) • d by simp [v'']) ▸ W.add_mem h (W.smul_mem _ hdW)
      have hv''_sub : Finset.univ.filter (fun i : Fin r ↦ v'' i ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin r ↦ v' i ≠ 0).erase j := fun i hi ↦ by
        have hne := (Finset.mem_filter.mp hi).2
        refine Finset.mem_erase.mpr
          ⟨fun heq ↦ hne (by simp [v'', heq, mul_assoc, inv_mul_cancel₀ hj]),
           Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ hne ?_⟩⟩
        have hdi0 : d i = 0 := by_contra fun hdi ↦ (Finset.mem_filter.mp
          (Finset.mem_of_mem_erase (hd_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)))).2 h0
        simp [v'', h0, hdi0]
      exact hv''W (hmin v'' (V.sub_mem hv'V (V.smul_mem _ (hWV hdW))) <| by
        have h1 := Finset.card_le_card hv''_sub; rw [Finset.card_erase_of_mem hj_mem, hcard'] at h1
        have hpos : 0 < n := hcard' ▸ Finset.card_pos.mpr ⟨j, hj_mem⟩; omega)
    exact fun i ↦ sub_eq_zero.mp (congrFun hd0 i)
  have hGal : IsGalois K F :=
    isGalois_iff.mpr ⟨inferInstance, { splits' := fun _ ↦ IsAlgClosed.splits _ }⟩
  have hrat : ∀ i : Fin r, ∃ c : K, algebraMap K F c = v' i := fun i ↦
    (@InfiniteGalois.mem_range_algebraMap_iff_fixed K F _ _ _ hGal (v' i)).mpr fun σ ↦ hfixed σ i
  let u : Fin r → K := fun i ↦ Classical.choose (hrat i)
  have hu_eq : algebraMap K F ∘ u = v' := funext fun i ↦ Classical.choose_spec (hrat i)
  exact hv'W (Submodule.subset_span ⟨u, show algebraMap K F ∘ u ∈ V from hu_eq.symm ▸ hv'V, hu_eq⟩)

private lemma exists_K_flag_basis {K : Type u} [Field K] {r a : ℕ} (ha : 0 < a) (FK : Flag K r a) :
    ∃ (n : Fin a → ℕ) (hn : ∑ i, n i = r) (bK : Module.Basis (Fin r) K (Fin r → K)),
      ∀ i : Fin a, FK.sub i.succ =
        Submodule.span K (bK '' {p : Fin r | ((blockEquiv n hn).symm p).1 ≤ i}) := by
  classical
  obtain ⟨vK, hvK, _⟩ := exists_common_adapted_basis FK FK
  have hex_k : ∀ p : Fin r, (Finset.univ.filter fun k : Fin a ↦ vK p ∈ FK.sub k.succ).Nonempty :=
    fun p ↦ ⟨⟨a - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hlast : (⟨a - 1, by omega⟩ : Fin a).succ = Fin.last a := Fin.ext (by simp; omega)
      rw [hlast, FK.top_eq]; exact Submodule.mem_top⟩⟩
  let blk : Fin r → Fin a := fun p ↦
    (Finset.univ.filter fun k ↦ vK p ∈ FK.sub k.succ).min' (hex_k p)
  have hblk_iff : ∀ (p : Fin r) (i : Fin a), blk p ≤ i ↔ vK p ∈ FK.sub i.succ := fun p i ↦
    ⟨fun hle ↦ FK.mono (Fin.succ_le_succ_iff.mpr hle)
      (Finset.mem_filter.mp (Finset.min'_mem _ (hex_k p))).2,
     fun hmem ↦ Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)⟩
  let n : Fin a → ℕ := fun i ↦ Fintype.card { p : Fin r // blk p = i }
  have hn : ∑ i : Fin a, n i = r := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv blk)
    simpa [n, Fintype.card_sigma, Fintype.card_fin] using h
  let e : (Σ i : Fin a, Fin (n i)) ≃ Fin r :=
    (Equiv.sigmaCongrRight fun i ↦ (Fintype.equivFin { p : Fin r // blk p = i }).symm).trans
      (Equiv.sigmaFiberEquiv blk)
  have hblk_e : ∀ s : Σ i : Fin a, Fin (n i), blk (e s) = s.1 := fun ⟨i, x⟩ ↦
    ((Fintype.equivFin { p : Fin r // blk p = i }).symm x).2
  let bK : Module.Basis (Fin r) K (Fin r → K) := vK.reindex (e.symm.trans (blockEquiv n hn))
  refine ⟨n, hn, bK, fun i ↦ ?_⟩
  rw [hvK i.succ]; congr 1; ext x; constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨blockEquiv n hn (e.symm q), ?_, by simp [bK, Module.Basis.reindex_apply]⟩
    change ((blockEquiv n hn).symm (blockEquiv n hn (e.symm q))).1 ≤ i
    rw [Equiv.symm_apply_apply, ← hblk_e (e.symm q), Equiv.apply_symm_apply]
    exact (hblk_iff q i).mpr hq
  · rintro ⟨p, hp, rfl⟩
    refine ⟨e ((blockEquiv n hn).symm p), ?_, by simp [bK, Module.Basis.reindex_apply]⟩
    exact (hblk_iff _ i).mp (by rw [hblk_e]; exact hp)

private lemma exists_adapted_K_basis {K : Type u} [Field K] [CharZero K] {r : ℕ} (hr : 0 < r)
    (g_star : GL (Fin r) (AlgebraicClosure K)) (w_star : Fin r → ℚ)
    (hinv : ∀ (t : ℚ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (u : Fin r → AlgebraicClosure K),
      u ∈ weightSubspace g_star w_star t → (σ ∘ u) ∈ weightSubspace g_star w_star t) :
    ∃ (a : ℕ) (t : Fin a → ℚ) (n : Fin a → ℕ) (hn : ∑ i, n i = r) (g : GL (Fin r) K),
      0 < a ∧ StrictAnti t ∧ (∀ i, 0 < n i) ∧
      (∑ i : Fin a, (n i : ℚ) * t i = ∑ p : Fin r, w_star p) ∧
      (∑ i : Fin a, (n i : ℚ) * (t i) ^ 2 = ∑ p : Fin r, (w_star p) ^ 2) ∧
      (∀ p q : Fin r,
        (((mapGL (algebraMap K (AlgebraicClosure K)) g)⁻¹ * g_star :
          GL (Fin r) (AlgebraicClosure K)) : Matrix (Fin r) (Fin r) (AlgebraicClosure K)) p q ≠ 0 →
        w_star q ≤ t ((blockEquiv n hn).symm p).1) := by
  classical
  let F := AlgebraicClosure K
  obtain ⟨a, t, ha, ht, hvals, hsurj⟩ := exists_decreasing_values hr w_star
  obtain ⟨A, hA⟩ := flagOfWeight ha g_star w_star t ht hvals
  have hA_inv : ∀ (k : Fin (a + 1)) (σ : F ≃ₐ[K] F) (u : Fin r → F),
      u ∈ A.sub k → (σ ∘ u) ∈ A.sub k := fun k σ u hu ↦ by
    revert hu; refine Fin.cases ?_ (fun i hi ↦ by rw [hA i] at hi ⊢; exact hinv (t i) σ u hi) k
    intro h0; rw [A.bot_eq] at h0 ⊢; rw [(Submodule.mem_bot F).mp h0]
    exact (Submodule.mem_bot F).mpr (funext fun _ ↦ map_zero σ)
  let φK : (Fin r → K) →ₗ[K] (Fin r → F) :=
    { toFun := fun u ↦ algebraMap K F ∘ u
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def] }
  let FK : Flag K r a :=
    { sub := fun k ↦ ((A.sub k).restrictScalars K).comap φK
      bot_eq := eq_bot_iff.mpr fun u hu ↦ (Submodule.mem_bot K).mpr (funext fun i ↦
        (algebraMap K F).injective <| by
          have h0 : algebraMap K F ∘ u = 0 :=
            (Submodule.mem_bot F).mp (A.bot_eq ▸ (hu : algebraMap K F ∘ u ∈ A.sub 0))
          simpa using congrFun h0 i)
      top_eq := eq_top_iff.mpr fun _ _ ↦ show algebraMap K F ∘ _ ∈ A.sub (Fin.last a) from
        A.top_eq ▸ Submodule.mem_top
      mono := fun _ _ hle _ hu ↦ A.mono hle hu }
  obtain ⟨n, hn, bK, hbK⟩ := exists_K_flag_basis ha FK
  let g : GL (Fin r) K := glOfBasis bK; let g_F : GL (Fin r) F := mapGL (algebraMap K F) g
  let w_blk : Fin r → ℚ := fun p ↦ t ((blockEquiv n hn).symm p).1
  have hcol_F : ∀ p : Fin r, (g_F : Matrix (Fin r) (Fin r) F).col p = algebraMap K F ∘ bK p :=
    fun _ ↦ by ext _; rfl
  have hspan_F : ∀ i : Fin a,
      weightSubspace g_F w_blk (t i) = weightSubspace g_star w_star (t i) := by
    intro i; rw [← hA i]; apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [hcol_F p]
      exact (hbK i ▸ Submodule.subset_span ⟨p, ht.le_iff_ge.mp hp, rfl⟩ : bK p ∈ FK.sub i.succ)
    · rw [galois_descent_submodule (A.sub i.succ) (hA_inv i.succ), Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      refine mem_span_comp (algebraMap K F) ?_ (by rw [← hbK i]; exact hu)
      rintro _ ⟨p, hp, rfl⟩; rw [← hcol_F p]
      exact Submodule.subset_span ⟨p, ht.le_iff_ge.mpr hp, rfl⟩
  have htr := weightSubspace_transfer ht g_F g_star
    (fun p ↦ ⟨((blockEquiv n hn).symm p).1, rfl⟩) hvals hspan_F
  have hn_pos : ∀ i : Fin a, 0 < n i := fun i ↦ by
    have hcard : (Finset.univ.filter fun p : Fin r ↦ w_blk p = t i).card = n i := by
      have h1 : (Finset.univ.filter fun p : Fin r ↦ w_blk p = t i).card =
          ∑ p : Fin r, if ((blockEquiv n hn).symm p).1 = i then 1 else 0 := by
        simp only [Finset.card_filter, w_blk, ht.injective.eq_iff]
      rw [h1, sum_blockEquiv_const hn (fun j ↦ if j = i then 1 else 0)]; simp [mul_ite]
    rw [← hcard, htr.1 i]; obtain ⟨p, hp⟩ := hsurj i
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have hsum_blk : ∀ f : ℚ → ℚ, ∑ i : Fin a, (n i : ℚ) * f (t i) = ∑ p : Fin r, f (w_star p) :=
    fun f ↦ (sum_block_rat hn (fun i ↦ f (t i))).symm.trans (htr.2.1 f)
  exact ⟨a, t, n, hn, g, ha, ht, hn_pos, hsum_blk id, hsum_blk (· ^ 2),
    fun p q hne ↦ htr.2.2.1 p q hne⟩

private lemma levi_ineq_of_shifted_ineq {a b r₁ r₂ s : ℕ}
    {n : Fin a → ℕ} {m : Fin b → ℕ} (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    {α : Fin a → ℤ} {β : Fin b → ℤ}
    (hα_sum : ∑ i : Fin a, (n i : ℤ) * α i = 0) (hβ_sum : ∑ j : Fin b, (m j : ℤ) * β j = 0)
    (μ₀ : ℤ) (N : ℕ) (μ₁ : ∀ i : Fin a, Fin (n i) → ℤ) (μ₂ : ∀ j : Fin b, Fin (m j) → ℤ)
    (I : PluckerIdx (r₁ * r₂) s)
    (hle : (N : ℤ) * pluckerWeight (shiftW hn ((r₁ : ℤ) * r₂) r₂ μ₁)
        (shiftW hm ((r₁ : ℤ) * r₂) r₁ μ₂) I ≤
      μ₀ * (∑ p : Fin r₁, blockWeight hn α p * shiftW hn ((r₁ : ℤ) * r₂) r₂ μ₁ p +
        ∑ q : Fin r₂, blockWeight hm β q * shiftW hm ((r₁ : ℤ) * r₂) r₁ μ₂ q)) :
    ((N * r₁ * r₂ : ℕ) : ℤ) * pluckerWeight
      (fun p ↦ μ₁ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2)
      (fun p ↦ μ₂ ((blockEquiv m hm).symm p).1 ((blockEquiv m hm).symm p).2) I ≤
      (∑ i : Fin a, ((N : ℤ) * s * r₂ + μ₀ * r₁ * r₂ * α i) * ∑ x : Fin (n i), μ₁ i x) +
      (∑ j : Fin b, ((N : ℤ) * s * r₁ + μ₀ * r₁ * r₂ * β j) * ∑ y : Fin (m j), μ₂ j y) := by
  set e₁ : Fin r₁ → ℤ := fun p ↦ μ₁ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2
  set e₂ : Fin r₂ → ℤ := fun q ↦ μ₂ ((blockEquiv m hm).symm q).1 ((blockEquiv m hm).symm q).2
  have hT : ∀ {k r : ℕ} {sz : Fin k → ℕ} (hsz : ∑ i, sz i = r) (μ : ∀ i, Fin (sz i) → ℤ),
      ∑ p : Fin r, μ ((blockEquiv sz hsz).symm p).1 ((blockEquiv sz hsz).symm p).2 =
      ∑ i : Fin k, ∑ x : Fin (sz i), μ i x := fun hsz μ ↦ by
    rw [sum_blockEquiv hsz]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ blockExp_apply hsz μ i x
  have hpw : pluckerWeight (shiftW hn ((r₁ : ℤ) * r₂) r₂ μ₁)
      (shiftW hm ((r₁ : ℤ) * r₂) r₁ μ₂) I =
      (r₁ : ℤ) * r₂ * pluckerWeight e₁ e₂ I -
      (s : ℤ) * r₂ * (∑ i, ∑ x, μ₁ i x) - (s : ℤ) * r₁ * (∑ j, ∑ y, μ₂ j y) := by
    have hsp : pluckerWeight (shiftW hn ((r₁ : ℤ) * r₂) r₂ μ₁)
        (shiftW hm ((r₁ : ℤ) * r₂) r₁ μ₂) I =
        ∑ k : Fin s, ((r₁ : ℤ) * r₂ * (e₁ (finProdFinEquiv.symm (I.emb k)).1 +
          e₂ (finProdFinEquiv.symm (I.emb k)).2) -
          ((r₂ : ℤ) * ∑ q, e₁ q + (r₁ : ℤ) * ∑ p, e₂ p)) :=
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [shiftW, e₁, e₂]; ring
    rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hT hn μ₁, hT hm μ₂]
    dsimp only [pluckerWeight]; ring
  have hdot : ∀ {k r : ℕ} {sz : Fin k → ℕ} (hsz : ∑ i, sz i = r) (γ : Fin k → ℤ)
      (hγ : ∑ i, (sz i : ℤ) * γ i = 0) (μ : ∀ i, Fin (sz i) → ℤ) (c₂ : ℤ),
      ∑ p : Fin r, blockWeight hsz γ p * shiftW hsz ((r₁ : ℤ) * r₂) c₂ μ p =
      (r₁ : ℤ) * r₂ * ∑ i : Fin k, γ i * ∑ x : Fin (sz i), μ i x := fun {k r sz} hsz γ hγ μ c₂ ↦ by
    simp only [shiftW, mul_sub, Finset.sum_sub_distrib]
    have h0 : ∑ p : Fin r, blockWeight hsz γ p *
        (c₂ * ∑ q, μ ((blockEquiv sz hsz).symm q).1 ((blockEquiv sz hsz).symm q).2) = 0 := by
      rw [← Finset.sum_mul, sum_blockWeight hsz γ, hγ, zero_mul]
    rw [h0, sub_zero, sum_blockEquiv hsz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [blockExp_apply hsz μ i x]; simp [blockWeight]; ring
  rw [hpw, hdot hn α hα_sum μ₁ r₂, hdot hm β hβ_sum μ₂ r₁] at hle
  have hrhs : ∀ {k : ℕ} {sz : Fin k → ℕ} (γ : Fin k → ℤ) (μ : ∀ i, Fin (sz i) → ℤ) (A : ℤ),
      ∑ i : Fin k, (A + μ₀ * r₁ * r₂ * γ i) * ∑ x : Fin (sz i), μ i x =
      A * (∑ i : Fin k, ∑ x : Fin (sz i), μ i x) +
      μ₀ * r₁ * r₂ * ∑ i : Fin k, γ i * ∑ x : Fin (sz i), μ i x := fun γ μ A ↦ by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs α μ₁ _, hrhs β μ₂ _]; push_cast; linarith

private lemma kempf_levi_perturbation {K : Type u} [Field K] {a b r₁ r₂ s : ℕ}
    {n : Fin a → ℕ} {m : Fin b → ℕ} (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    {g₁ : GL (Fin r₁) K} {g₂ : GL (Fin r₂) K} {α : Fin a → ℤ} {β : Fin b → ℤ}
    (hα_sum : ∑ i : Fin a, (n i : ℤ) * α i = 0) (hβ_sum : ∑ j : Fin b, (m j : ℤ) * β j = 0)
    {μ₀ : ℤ} (hμ₀_pos : 0 < μ₀) {N : ℕ} (hN_pos : 0 < N)
    (hN_exp : (N : ℤ) = ∑ p : Fin r₁, (blockWeight hn α p) ^ 2 +
      ∑ q : Fin r₂, (blockWeight hm β q) ^ 2)
    {ω : PluckerIdx (r₁ * r₂) s → K} (hω : ω ≠ 0)
    (hω₀_ne : (fun I ↦ if pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀ then
      orbitVec ω g₁ g₂ I else 0) ≠ 0)
    (hω'_ge : ∀ I, orbitVec ω g₁ g₂ I ≠ 0 →
      μ₀ ≤ pluckerWeight (blockWeight hn α) (blockWeight hm β) I)
    (hM_max : ∀ (h₁ : GL (Fin r₁) (AlgebraicClosure K)) (h₂ : GL (Fin r₂) (AlgebraicClosure K)),
      qNormSq (closestPt (orbitSupp (algebraMap K (AlgebraicClosure K) ∘ ω) h₁ h₂)
        (orbitSupp_nonempty (fun h0 ↦ hω (funext fun I ↦
          (algebraMap K (AlgebraicClosure K)).injective
            (by simpa using congrFun h0 I))) h₁ h₂)) ≤ (μ₀ : ℚ) ^ 2 / (N : ℚ))
    (h₁ : ∀ i : Fin a, GL (Fin (n i)) (AlgebraicClosure K))
    (h₂ : ∀ j : Fin b, GL (Fin (m j)) (AlgebraicClosure K))
    (μ₁ : ∀ i : Fin a, Fin (n i) → ℤ) (μ₂ : ∀ j : Fin b, Fin (m j) → ℤ) :
    let ω₀ := fun I ↦ if pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀ then
      orbitVec ω g₁ g₂ I else 0
    ∃ I : PluckerIdx (r₁ * r₂) s,
      (compoundMatrix s (kronMatrix
        (blockDiagMat hn (fun i ↦ (h₁ i : Matrix _ _ (AlgebraicClosure K))))
        (blockDiagMat hm (fun j ↦ (h₂ j : Matrix _ _ (AlgebraicClosure K))))) *ᵥ
        (algebraMap K (AlgebraicClosure K) ∘ ω₀)) I ≠ 0 ∧
      ((N * r₁ * r₂ : ℕ) : ℤ) * pluckerWeight
        (fun p ↦ μ₁ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2)
        (fun p ↦ μ₂ ((blockEquiv m hm).symm p).1 ((blockEquiv m hm).symm p).2) I ≤
        (∑ i : Fin a, ((N : ℤ) * s * r₂ + μ₀ * r₁ * r₂ * α i) * ∑ x : Fin (n i), μ₁ i x) +
        (∑ j : Fin b, ((N : ℤ) * s * r₁ + μ₀ * r₁ * r₂ * β j) * ∑ y : Fin (m j), μ₂ j y) := by
  classical
  intro ω₀; let F := AlgebraicClosure K
  let ω_F : PluckerIdx (r₁ * r₂) s → F := algebraMap K F ∘ ω
  have hω_F : ω_F ≠ 0 := fun h0 ↦ hω (funext fun I ↦
    (algebraMap K F).injective (by simpa [ω_F] using congrFun h0 I))
  let g₁_F := mapGL (algebraMap K F) g₁; let g₂_F := mapGL (algebraMap K F) g₂
  let H₁_gl := blockDiagGL hn h₁; let H₂_gl := blockDiagGL hm h₂
  let H₁_mat : Matrix (Fin r₁) (Fin r₁) F := ((H₁_gl⁻¹ : GL (Fin r₁) F) : Matrix _ _ F)
  let H₂_mat : Matrix (Fin r₂) (Fin r₂) F := ((H₂_gl⁻¹ : GL (Fin r₂) F) : Matrix _ _ F)
  have hH_pres : ∀ {k r : ℕ} {sz : Fin k → ℕ} (hsz : ∑ i, sz i = r) (γ : Fin k → ℤ)
      (M : ∀ i, GL (Fin (sz i)) F) (p q : Fin r),
      blockDiagMat hsz (fun i ↦ (M i : Matrix _ _ F)) p q ≠ 0 →
      blockWeight hsz γ p = blockWeight hsz γ q := fun {k r sz} hsz γ M p q hne ↦ by
    change Matrix.blockDiagonal' (fun i ↦ (M i : Matrix _ _ F))
      ((blockEquiv sz hsz).symm p) ((blockEquiv sz hsz).symm q) ≠ 0 at hne
    rw [Matrix.blockDiagonal'_apply] at hne; split_ifs at hne with hblk
    · exact congrArg γ hblk
    · exact absurd rfl hne
  have hC_pres : ∀ I J : PluckerIdx (r₁ * r₂) s,
      compoundMatrix s (kronMatrix H₁_mat H₂_mat) I J ≠ 0 →
      pluckerWeight (blockWeight hn α) (blockWeight hm β) I =
      pluckerWeight (blockWeight hn α) (blockWeight hm β) J := fun I J hne ↦ by
    have h1 := compoundMatrix_kron_ordered_le (fun p q h ↦ (hH_pres hn α h₁ p q h).ge)
      (fun p q h ↦ (hH_pres hm β h₂ p q h).ge) I J hne
    have h2 := compoundMatrix_kron_ordered_le (w₁ := -blockWeight hn α) (w₁' := -blockWeight hn α)
      (w₂ := -blockWeight hm β) (w₂' := -blockWeight hm β)
      (fun p q h ↦ by simp [hH_pres hn α h₁ p q h])
      (fun p q h ↦ by simp [hH_pres hm β h₂ p q h]) I J hne
    have hneg : ∀ K : PluckerIdx (r₁ * r₂) s, ∑ k : Fin s,
        ((-blockWeight hn α) (finProdFinEquiv.symm (K.emb k)).1 +
         (-blockWeight hm β) (finProdFinEquiv.symm (K.emb k)).2) =
        -pluckerWeight (blockWeight hn α) (blockWeight hm β) K := fun K ↦ by
      simp only [pluckerWeight, Pi.neg_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg, hneg] at h2; exact le_antisymm (by linarith) h1
  have hω''_eq : orbitVec ω_F (g₁_F * H₁_gl) (g₂_F * H₂_gl) =
      compoundMatrix s (kronMatrix H₁_mat H₂_mat) *ᵥ (algebraMap K F ∘ orbitVec ω g₁ g₂) := by
    rw [orbitVec_map, orbitVec_change_basis ω_F g₁_F (g₁_F * H₁_gl) g₂_F (g₂_F * H₂_gl)]
    congr 3 <;> rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  let ω₀'' := compoundMatrix s (kronMatrix H₁_mat H₂_mat) *ᵥ (algebraMap K F ∘ ω₀)
  have hω₀''_ne : ω₀'' ≠ 0 := fun h0 ↦ hω₀_ne <| by
    have hinv := congrArg (compoundMatrix s (kronMatrix (H₁_gl : Matrix _ _ F)
      (H₂_gl : Matrix _ _ F)) *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, ← compoundMatrix_mul, ← kronMatrix_mul,
      Units.mul_inv, Units.mul_inv, kronMatrix_one, compoundMatrix_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact funext fun I ↦ (algebraMap K F).injective <| by
      have hI := congrFun hinv I
      simp only [Function.comp_apply, Pi.zero_apply] at hI; exact hI.trans (map_zero _).symm
  let S₀ : Finset (PluckerIdx (r₁ * r₂) s) := Finset.univ.filter fun I ↦ ω₀'' I ≠ 0
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨I, hI⟩ : ∃ I, ω₀'' I ≠ 0 := by by_contra h; push Not at h; exact hω₀''_ne (funext h)
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩⟩
  let S'' := orbitSupp ω_F (g₁_F * H₁_gl) (g₂_F * H₂_gl)
  have hS''_ne : S''.Nonempty := orbitSupp_nonempty hω_F _ _
  have hS''_ge : ∀ I ∈ S'', μ₀ ≤ pluckerWeight (blockWeight hn α) (blockWeight hm β) I := by
    intro I hI
    have hne : orbitVec ω_F (g₁_F * H₁_gl) (g₂_F * H₂_gl) I ≠ 0 := (Finset.mem_filter.mp hI).2
    rw [hω''_eq] at hne; simp only [Matrix.mulVec, dotProduct] at hne
    obtain ⟨J, _, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [hC_pres I J (left_ne_zero_of_mul hJ)]
    exact hω'_ge J fun h0 ↦ right_ne_zero_of_mul hJ (by simp [h0])
  let μt₁ := shiftW hn ((r₁ : ℤ) * r₂) r₂ μ₁; let μt₂ := shiftW hm ((r₁ : ℤ) * r₂) r₁ μ₂
  have hμt₁ : ∑ p, μt₁ p = 0 := sum_shiftW hn r₂ μ₁
  have hμt₂ : ∑ q, μt₂ q = 0 := by have h := sum_shiftW hm r₁ μ₂; rwa [mul_comm (r₂ : ℤ) r₁] at h
  obtain ⟨I_min, hI_min_mem, hI_min_le⟩ := Finset.exists_min_image S₀ (pluckerWeight μt₁ μt₂) hS₀_ne
  obtain ⟨I_all, _, hI_all_le⟩ := Finset.exists_min_image S'' (pluckerWeight μt₁ μt₂) hS''_ne
  let m₀ := pluckerWeight μt₁ μt₂ I_min; let m_all := pluckerWeight μt₁ μt₂ I_all
  let L : ℤ := ∑ p, blockWeight hn α p * μt₁ p + ∑ q, blockWeight hm β q * μt₂ q
  let R : ℤ := ∑ p, (μt₁ p) ^ 2 + ∑ q, (μt₂ q) ^ 2
  have hmain : (N : ℤ) * m₀ ≤ μ₀ * L := by
    by_contra hgt; push Not at hgt
    let t : ℕ := (max (m₀ - m_all) (max (1 - m₀) (μ₀ ^ 2 * R + 1))).toNat + 1
    have ht1 : m₀ - m_all ≤ (t : ℤ) := (by omega); have ht2 : 1 - m₀ ≤ (t : ℤ) := by omega
    have ht3 : μ₀ ^ 2 * R + 1 ≤ (t : ℤ) := by omega
    let ν₁ : Fin r₁ → ℤ := fun p ↦ (t : ℤ) * blockWeight hn α p + μt₁ p
    let ν₂ : Fin r₂ → ℤ := fun q ↦ (t : ℤ) * blockWeight hm β q + μt₂ q
    have hν₁ : ∑ p, ν₁ p = 0 := by
      simp [ν₁, Finset.sum_add_distrib, ← Finset.mul_sum, sum_blockWeight hn α, hα_sum, hμt₁]
    have hν₂ : ∑ q, ν₂ q = 0 := by
      simp [ν₂, Finset.sum_add_distrib, ← Finset.mul_sum, sum_blockWeight hm β, hβ_sum, hμt₂]
    let νQ : Fin r₁ ⊕ Fin r₂ → ℚ := Sum.elim (fun p ↦ (ν₁ p : ℚ)) (fun q ↦ (ν₂ q : ℚ))
    have hmt_pos : (0 : ℤ) < (t : ℤ) * μ₀ + m₀ := by nlinarith
    have hdot_S'' : ∀ I ∈ S'', (((t : ℤ) * μ₀ + m₀ : ℤ) : ℚ) ≤
        qDot (centeredWeight r₁ r₂ s I) νQ := fun I hI ↦ by
      rw [qDot_centeredWeight_int I hν₁ hν₂]
      have hpw_ν : pluckerWeight ν₁ ν₂ I =
          (t : ℤ) * pluckerWeight (blockWeight hn α) (blockWeight hm β) I +
          pluckerWeight μt₁ μt₂ I := by
        simp only [pluckerWeight, ν₁, ν₂, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpw_ν]; have hZ : (t : ℤ) * μ₀ + m₀ ≤
          (t : ℤ) * pluckerWeight (blockWeight hn α) (blockWeight hm β) I +
          pluckerWeight μt₁ μt₂ I := by
        rcases (hS''_ge I hI).eq_or_lt with heq | hlt
        · have hIS₀ : I ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ I, by
            have h1 : (compoundMatrix s (kronMatrix H₁_mat H₂_mat) *ᵥ
                (algebraMap K F ∘ orbitVec ω g₁ g₂)) I = ω₀'' I := by
              simp only [ω₀'', Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun J _ ↦ ?_
              by_cases hC : compoundMatrix s (kronMatrix H₁_mat H₂_mat) I J = 0
              · simp [hC]
              · simp [ω₀, (hC_pres I J hC).symm.trans heq.symm]
            rw [← h1, ← hω''_eq]; exact (Finset.mem_filter.mp hI).2⟩
          have := hI_min_le I hIS₀; rw [← heq]; linarith
        · have := hI_all_le I hI; nlinarith
      exact_mod_cast hZ
    have hvb := closestPt_var_bound S'' hS''_ne νQ (((t : ℤ) * μ₀ + m₀ : ℤ) : ℚ)
      (by exact_mod_cast hmt_pos.le) hdot_S''
    have hnorm_Z : ∑ p, (ν₁ p) ^ 2 + ∑ q, (ν₂ q) ^ 2 =
        (t : ℤ) ^ 2 * (N : ℤ) + 2 * (t : ℤ) * L + R := by
      have hexp : ∀ {k : ℕ} (u v : Fin k → ℤ), ∑ i, ((t : ℤ) * u i + v i) ^ 2 =
          (t : ℤ) ^ 2 * ∑ i, (u i) ^ 2 + 2 * (t : ℤ) * ∑ i, u i * v i + ∑ i, (v i) ^ 2 :=
        fun u v ↦ by simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                     exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hN_exp, hexp (blockWeight hn α) μt₁, hexp (blockWeight hm β) μt₂]; simp only [L, R]; ring
    have hνQ_norm : qNormSq νQ = (((t : ℤ) ^ 2 * (N : ℤ) + 2 * (t : ℤ) * L + R : ℤ) : ℚ) := by
      change ∑ x : Fin r₁ ⊕ Fin r₂, νQ x * νQ x = _; rw [Fintype.sum_sum_type, ← hnorm_Z]
      simp [νQ, sq]
    have hN_qpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
    have hq_mul : (N : ℚ) * ((((t : ℤ) * μ₀ + m₀ : ℤ) : ℚ)) ^ 2 ≤
        (μ₀ : ℚ) ^ 2 * (((t : ℤ) ^ 2 * (N : ℤ) + 2 * (t : ℤ) * L + R : ℤ) : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hvb.2.1
        (mul_le_mul_of_nonneg_right (hM_max (g₁_F * H₁_gl) (g₂_F * H₂_gl)) (qNormSq_nonneg νQ)))
        hN_qpos.le
      rwa [hνQ_norm, ← mul_assoc, mul_div_cancel₀ _ hN_qpos.ne'] at h1
    have hz : (N : ℤ) * ((t : ℤ) * μ₀ + m₀) ^ 2 ≤
        μ₀ ^ 2 * ((t : ℤ) ^ 2 * (N : ℤ) + 2 * (t : ℤ) * L + R) := by exact_mod_cast hq_mul
    have hdiff : 1 ≤ μ₀ * ((N : ℤ) * m₀ - μ₀ * L) := (by nlinarith); nlinarith [sq_nonneg m₀]
  exact ⟨I_min, (Finset.mem_filter.mp hI_min_mem).2,
    levi_ineq_of_shifted_ineq hn hm hα_sum hβ_sum μ₀ N μ₁ μ₂ I_min hmain⟩

private lemma kempf_optimal_blocks_unstable {K : Type u} [Field K] [CharZero K]
    {r₁ r₂ s : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {ω : PluckerIdx (r₁ * r₂) s → K} (hω_F : (algebraMap K (AlgebraicClosure K) ∘ ω) ≠ 0)
    (g₁s : GL (Fin r₁) (AlgebraicClosure K)) (g₂s : GL (Fin r₂) (AlgebraicClosure K))
    {M : ℚ} (hM_eq : M = qNormSq (closestPt
      (orbitSupp (algebraMap K (AlgebraicClosure K) ∘ ω) g₁s g₂s)
      (orbitSupp_nonempty hω_F g₁s g₂s))) (hM_pos : 0 < M)
    (hM_max : ∀ h₁ h₂, qNormSq (closestPt (orbitSupp (algebraMap K (AlgebraicClosure K) ∘ ω)
      h₁ h₂) (orbitSupp_nonempty hω_F h₁ h₂)) ≤ M) :
    ∃ (a b : ℕ) (n : Fin a → ℕ) (m : Fin b → ℕ) (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
      (g₁ : GL (Fin r₁) K) (g₂ : GL (Fin r₂) K) (α : Fin a → ℤ) (β : Fin b → ℤ)
      (μ₀ : ℤ) (N : ℕ),
      0 < a ∧ 0 < b ∧ (∀ i, 0 < n i) ∧ (∀ j, 0 < m j) ∧ StrictAnti α ∧ StrictAnti β ∧
      (∑ i, (n i : ℤ) * α i = 0) ∧ (∑ j, (m j : ℤ) * β j = 0) ∧ 0 < μ₀ ∧ 0 < N ∧
      ((N : ℤ) = ∑ p, (blockWeight hn α p) ^ 2 + ∑ q, (blockWeight hm β q) ^ 2) ∧
      M = (μ₀ : ℚ) ^ 2 / (N : ℚ) ∧
      (fun I ↦ if pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀ then
        orbitVec ω g₁ g₂ I else 0) ≠ 0 ∧
      (∀ I, orbitVec ω g₁ g₂ I ≠ 0 →
        μ₀ ≤ pluckerWeight (blockWeight hn α) (blockWeight hm β) I) := by
  classical
  subst hM_eq; let F := AlgebraicClosure K; let ω_F := algebraMap K F ∘ ω
  let pstar := closestPt (orbitSupp ω_F g₁s g₂s) (orbitSupp_nonempty hω_F g₁s g₂s)
  have hgal_supp : ∀ σ : F ≃ₐ[K] F,
      orbitSupp ω_F (mapGL σ.toRingHom g₁s) (mapGL σ.toRingHom g₂s) = orbitSupp ω_F g₁s g₂s := by
    intro σ; have hvec : orbitVec ω_F (mapGL σ.toRingHom g₁s) (mapGL σ.toRingHom g₂s) =
        σ.toRingHom ∘ orbitVec ω_F g₁s g₂s := by
      rw [orbitVec_map σ.toRingHom ω_F g₁s g₂s,
        show σ.toRingHom ∘ ω_F = ω_F from funext fun J ↦ σ.commutes (ω J)]
    ext I; simp only [orbitSupp, Finset.mem_filter, Finset.mem_univ, true_and, hvec,
      Function.comp_apply, ne_eq]; exact not_congr (map_eq_zero_iff _ σ.injective)
  have hgal_inv : ∀ (σ : F ≃ₐ[K] F) (t : ℚ),
      (∀ u ∈ weightSubspace g₁s (fun i ↦ pstar (Sum.inl i)) t,
        (σ ∘ u) ∈ weightSubspace g₁s (fun i ↦ pstar (Sum.inl i)) t) ∧
      (∀ u ∈ weightSubspace g₂s (fun j ↦ pstar (Sum.inr j)) t,
        (σ ∘ u) ∈ weightSubspace g₂s (fun j ↦ pstar (Sum.inr j)) t) := fun σ t ↦ by
    have hpt_eq : closestPt (orbitSupp (algebraMap K (AlgebraicClosure K) ∘ ω)
        (mapGL σ.toRingHom g₁s) (mapGL σ.toRingHom g₂s)) (orbitSupp_nonempty hω_F _ _) = pstar := by
      change closestPt (orbitSupp ω_F _ _) _ = _; simp only [pstar, closestPt, hgal_supp σ]
    have huniq := kempf_weightSubspace_unique hr₁ hr₂ hω_F hM_pos hM_max
      g₁s (mapGL σ.toRingHom g₁s) g₂s (mapGL σ.toRingHom g₂s) rfl (by rw [hpt_eq])
    have hmap : ∀ {r : ℕ} (g : GL (Fin r) F) (w : Fin r → ℚ) (u : Fin r → F),
        u ∈ weightSubspace g w t → (σ ∘ u) ∈ weightSubspace (mapGL σ.toRingHom g) w t :=
      fun g w u ↦ mem_span_comp σ.toRingHom <| by
        rintro _ ⟨p, hp, rfl⟩; exact Submodule.subset_span ⟨p, hp, rfl⟩
    have h1 := huniq.1 t; have h2 := huniq.2 t; simp only [hpt_eq] at h1 h2
    exact ⟨fun u hu ↦ h1.symm ▸ hmap _ _ u hu, fun u hu ↦ h2.symm ▸ hmap _ _ u hu⟩
  obtain ⟨a, t₁, n, hn, g₁, ha, ht₁, hn_pos, ht₁_sum, ht₁_sq, hg₁_tri⟩ :=
    exists_adapted_K_basis hr₁ g₁s (fun i ↦ pstar (Sum.inl i)) fun t σ u hu ↦ (hgal_inv σ t).1 u hu
  obtain ⟨b, t₂, m, hm, g₂, hb, ht₂, hm_pos, ht₂_sum, ht₂_sq, hg₂_tri⟩ :=
    exists_adapted_K_basis hr₂ g₂s (fun j ↦ pstar (Sum.inr j)) fun t σ u hu ↦ (hgal_inv σ t).2 u hu
  let g₁_F := mapGL (algebraMap K F) g₁; let g₂_F := mapGL (algebraMap K F) g₂
  let w₁_blk : Fin r₁ → ℚ := fun p ↦ t₁ ((blockEquiv n hn).symm p).1
  let w₂_blk : Fin r₂ → ℚ := fun q ↦ t₂ ((blockEquiv m hm).symm q).1
  have htr := transfer_closestPt hr₁ hr₂ hω_F hM_pos hM_max g₁s g₁_F g₂s g₂_F w₁_blk w₂_blk rfl
    ((sum_block_rat hn t₁).trans ht₁_sum) ((sum_block_rat hn (fun i ↦ (t₁ i) ^ 2)).trans ht₁_sq)
    ((sum_block_rat hm t₂).trans ht₂_sum) ((sum_block_rat hm (fun j ↦ (t₂ j) ^ 2)).trans ht₂_sq)
    hg₁_tri hg₂_tri
  obtain ⟨I_att, hI_att_mem, hI_att_eq⟩ :=
    closestPt_exists_attaining (orbitSupp ω_F g₁_F g₂_F) (orbitSupp_nonempty hω_F g₁_F g₂_F)
  have hps_sq : ∑ i, (n i : ℚ) * (t₁ i) ^ 2 + ∑ j, (m j : ℚ) * (t₂ j) ^ 2 = qNormSq pstar := by
    rw [ht₁_sq, ht₂_sq]; change _ = ∑ x : Fin r₁ ⊕ Fin r₂, pstar x * pstar x
    rw [Fintype.sum_sum_type]; simp [sq]
  have hblk_norm : qNormSq (Sum.elim w₁_blk w₂_blk) = qNormSq pstar := by
    rw [← hps_sq]; change ∑ x : Fin r₁ ⊕ Fin r₂, _ * _ = _; rw [Fintype.sum_sum_type]; congr 1
    · simpa [w₁_blk, ← sq] using sum_block_rat hn (fun i ↦ t₁ i * t₁ i)
    · simpa [w₂_blk, ← sq] using sum_block_rat hm (fun j ↦ t₂ j * t₂ j)
  rw [← htr.1, hblk_norm] at hI_att_eq
  let D : ℕ := (∏ i : Fin a, (t₁ i).den) * (∏ j : Fin b, (t₂ j).den)
  have hD_q : (0 : ℚ) < D := Nat.cast_pos.mpr <|
    mul_pos (Finset.prod_pos fun i _ ↦ (t₁ i).pos) (Finset.prod_pos fun j _ ↦ (t₂ j).pos)
  let α : Fin a → ℤ := fun i ↦ (t₁ i).num * ((D / (t₁ i).den : ℕ) : ℤ)
  let β : Fin b → ℤ := fun j ↦ (t₂ j).num * ((D / (t₂ j).den : ℕ) : ℤ)
  have hclear : ∀ (x : ℚ), x.den ∣ D →
      ((x.num * ((D / x.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * x := fun x hdvd ↦ by
    have hmul : ((D / x.den : ℕ) : ℚ) * x.den = D := by exact_mod_cast Nat.div_mul_cancel hdvd
    conv_rhs => rw [← Rat.num_div_den x]
    rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc', eq_div_iff (Nat.cast_pos.mpr x.pos).ne']
    linear_combination (x.num : ℚ) * hmul
  have hα_cast : ∀ i, (α i : ℚ) = (D : ℚ) * t₁ i := fun i ↦
    hclear (t₁ i) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  have hβ_cast : ∀ j, (β j : ℚ) = (D : ℚ) * t₂ j := fun j ↦
    hclear (t₂ j) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hpstar_zero := closestPt_sum_zero hr₁ hr₂ (orbitSupp ω_F g₁s g₂s)
    (orbitSupp_nonempty hω_F g₁s g₂s)
  have hsum_clear : ∀ {k : ℕ} (sz : Fin k → ℕ) (γ : Fin k → ℤ) (u : Fin k → ℚ),
      (∀ i, (γ i : ℚ) = (D : ℚ) * u i) → ∑ i, (sz i : ℚ) * u i = 0 →
      ∑ i, (sz i : ℤ) * γ i = 0 := fun sz γ u hcast h0 ↦ by
    exact_mod_cast (show ((∑ i, (sz i : ℤ) * γ i : ℤ) : ℚ) = 0 by
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hcast, mul_left_comm _ (D : ℚ),
        ← Finset.mul_sum, h0, mul_zero])
  have hα_sum := hsum_clear n α t₁ hα_cast (ht₁_sum.trans hpstar_zero.1)
  have hβ_sum := hsum_clear m β t₂ hβ_cast (ht₂_sum.trans hpstar_zero.2)
  have hpw_cast : ∀ I : PluckerIdx (r₁ * r₂) s,
      (pluckerWeight (blockWeight hn α) (blockWeight hm β) I : ℚ) =
      (D : ℚ) * qDot (centeredWeight r₁ r₂ s I) (Sum.elim w₁_blk w₂_blk) := fun I ↦ by
    rw [← qDot_centeredWeight_int I ((sum_blockWeight hn α).trans hα_sum)
      ((sum_blockWeight hm β).trans hβ_sum), ← qDot_smul_right]
    congr 1; ext (p | q) <;> simp [w₁_blk, w₂_blk, blockWeight, hα_cast, hβ_cast]
  let μ₀ : ℤ := pluckerWeight (blockWeight hn α) (blockWeight hm β) I_att
  have hμ₀_cast : (μ₀ : ℚ) = (D : ℚ) * qNormSq pstar := by rw [hpw_cast I_att, hI_att_eq]
  have hμ₀_pos : 0 < μ₀ := by exact_mod_cast (hμ₀_cast ▸ mul_pos hD_q hM_pos : (0 : ℚ) < μ₀)
  let N : ℕ := ∑ i : Fin a, n i * (α i).natAbs ^ 2 + ∑ j : Fin b, m j * (β j).natAbs ^ 2
  have hN_cast : (N : ℚ) = (D : ℚ) ^ 2 * qNormSq pstar := by
    simp only [N, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs,
      Int.cast_abs, sq_abs, hα_cast, hβ_cast, ← hps_sq, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hN_pos : 0 < N := by
    exact_mod_cast show (0 : ℚ) < N from hN_cast ▸ mul_pos (sq_pos_of_pos hD_q) hM_pos
  have hN_exp : (N : ℤ) = ∑ p : Fin r₁, (blockWeight hn α p) ^ 2 +
      ∑ q : Fin r₂, (blockWeight hm β q) ^ 2 := by
    simp only [N, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]
    congr 1
    · simpa [blockWeight, nsmul_eq_mul] using (sum_blockEquiv_const hn (fun i ↦ (α i) ^ 2)).symm
    · simpa [blockWeight, nsmul_eq_mul] using (sum_blockEquiv_const hm (fun j ↦ (β j) ^ 2)).symm
  have hω₀_ne : (fun I ↦ if pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀ then
      orbitVec ω g₁ g₂ I else 0) ≠ 0 := fun h0 ↦ by
    have hI := congrFun h0 I_att; simp only [μ₀, ↓reduceIte, Pi.zero_apply] at hI
    exact (Finset.mem_filter.mp hI_att_mem).2
      (by rw [← orbitVec_map (algebraMap K F) ω g₁ g₂, Function.comp_apply, hI, map_zero])
  have hω'_ge : ∀ I, orbitVec ω g₁ g₂ I ≠ 0 →
      μ₀ ≤ pluckerWeight (blockWeight hn α) (blockWeight hm β) I := fun I hne ↦ by
    have hF_ne : orbitVec ω_F g₁_F g₂_F I ≠ 0 := fun h0 ↦ hne ((algebraMap K F).injective <| by
      rw [← orbitVec_map (algebraMap K F) ω g₁ g₂] at h0; exact h0.trans (map_zero _).symm)
    exact_mod_cast (show (μ₀ : ℚ) ≤ (pluckerWeight (blockWeight hn α) (blockWeight hm β) I : ℚ) by
      rw [hpw_cast I, hμ₀_cast]; exact mul_le_mul_of_nonneg_left
        (htr.2 I (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hF_ne⟩)) (Nat.cast_nonneg D))
  have hM_ratio : qNormSq pstar = (μ₀ : ℚ) ^ 2 / (N : ℚ) := by
    rw [hμ₀_cast, hN_cast, eq_div_iff (mul_pos (sq_pos_of_pos hD_q) hM_pos).ne']; ring
  have hanti : ∀ {k : ℕ} {γ : Fin k → ℤ} {u : Fin k → ℚ}, StrictAnti u →
      (∀ i, (γ i : ℚ) = (D : ℚ) * u i) → StrictAnti γ := fun {_ γ _} hu hcast i j hij ↦ by
    exact_mod_cast (show (γ j : ℚ) < (γ i : ℚ) by
      rw [hcast, hcast]; exact mul_lt_mul_of_pos_left (hu hij) hD_q)
  exact ⟨a, b, n, m, hn, hm, g₁, g₂, α, β, μ₀, N, ha, hb, hn_pos, hm_pos,
    hanti ht₁ hα_cast, hanti ht₂ hβ_cast, hα_sum, hβ_sum, hμ₀_pos, hN_pos, hN_exp, hM_ratio,
    hω₀_ne, hω'_ge⟩

/-- Unified Kempf optimal parabolic block decomposition and Levi semistability theorem over a
characteristic-zero field `K`: every nonzero Plücker vector `ω` admits `K`-rational bases
`(g₁, g₂)` and strictly decreasing block weights `(α, β)` with minimal weight `μ₀ ≥ 0` whose
initial form `ω₀ ≠ 0` is semistable under the block-diagonal Levi subgroup over
`AlgebraicClosure K`. -/
theorem exists_kempf_optimal_blocks {K : Type u} [Field K] [CharZero K]
    {r₁ r₂ s : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hs : 0 < s)
    (ω : PluckerIdx (r₁ * r₂) s → K) (hω : ω ≠ 0) :
    ∃ (a b : ℕ) (n : Fin a → ℕ) (m : Fin b → ℕ)
      (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
      (g₁ : GL (Fin r₁) K) (g₂ : GL (Fin r₂) K)
      (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ) (N : ℕ),
      0 < a ∧ 0 < b ∧ (∀ i, 0 < n i) ∧ (∀ j, 0 < m j) ∧
      StrictAnti α ∧ StrictAnti β ∧
      (∑ i : Fin a, (n i : ℤ) * α i = 0) ∧
      (∑ j : Fin b, (m j : ℤ) * β j = 0) ∧
      0 ≤ μ₀ ∧ 0 < N ∧
      let ω' : PluckerIdx (r₁ * r₂) s → K :=
        compoundMatrix s (kronMatrix (g₁⁻¹ : Matrix (Fin r₁) (Fin r₁) K)
          (g₂⁻¹ : Matrix (Fin r₂) (Fin r₂) K)) *ᵥ ω
      let α_exp : Fin r₁ → ℤ := blockWeight hn α
      let β_exp : Fin r₂ → ℤ := blockWeight hm β
      let ω₀ : PluckerIdx (r₁ * r₂) s → K :=
        fun I ↦ if pluckerWeight α_exp β_exp I = μ₀ then ω' I else 0
      let q : ℕ := N * r₁ * r₂
      let c : Fin a → ℤ := fun i ↦ (N : ℤ) * s * r₂ + μ₀ * r₁ * r₂ * α i
      let d : Fin b → ℤ := fun j ↦ (N : ℤ) * s * r₁ + μ₀ * r₁ * r₂ * β j
      ω₀ ≠ 0 ∧
      (∀ I, pluckerWeight α_exp β_exp I < μ₀ → ω' I = 0) ∧
      (∀ (h₁ : ∀ i : Fin a, GL (Fin (n i)) (AlgebraicClosure K))
         (h₂ : ∀ j : Fin b, GL (Fin (m j)) (AlgebraicClosure K))
         (μ₁ : ∀ i : Fin a, Fin (n i) → ℤ)
         (μ₂ : ∀ j : Fin b, Fin (m j) → ℤ),
         ∃ I : PluckerIdx (r₁ * r₂) s,
           (compoundMatrix s (kronMatrix
             (blockDiagMat hn (fun i ↦ (h₁ i : Matrix _ _ (AlgebraicClosure K))))
             (blockDiagMat hm (fun j ↦ (h₂ j : Matrix _ _ (AlgebraicClosure K))))) *ᵥ
             (algebraMap K (AlgebraicClosure K) ∘ ω₀)) I ≠ 0 ∧
           (q : ℤ) * pluckerWeight
             (fun p ↦ μ₁ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2)
             (fun p ↦ μ₂ ((blockEquiv m hm).symm p).1 ((blockEquiv m hm).symm p).2) I ≤
             (∑ i : Fin a, c i * ∑ x : Fin (n i), μ₁ i x) +
             (∑ j : Fin b, d j * ∑ y : Fin (m j), μ₂ j y)) := by
  classical
  let F := AlgebraicClosure K; let ω_F : PluckerIdx (r₁ * r₂) s → F := algebraMap K F ∘ ω
  have hω_F : ω_F ≠ 0 := fun h0 ↦ hω (funext fun I ↦
    (algebraMap K F).injective (by simpa [ω_F] using congrFun h0 I))
  let Occ : Finset (Finset (PluckerIdx (r₁ * r₂) s)) :=
    Finset.univ.filter fun S ↦ ∃ (g₁ : GL (Fin r₁) F) (g₂ : GL (Fin r₂) F), orbitSupp ω_F g₁ g₂ = S
  let scoreOf : Finset (PluckerIdx (r₁ * r₂) s) → ℚ := fun S ↦
    if hS : S.Nonempty then qNormSq (closestPt S hS) else 0
  obtain ⟨S_max, hS_max_occ, hS_max_ge⟩ := Finset.exists_max_image Occ scoreOf
    ⟨orbitSupp ω_F 1 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, 1, rfl⟩⟩
  obtain ⟨g₁s, g₂s, hS_max_eq⟩ := (Finset.mem_filter.mp hS_max_occ).2
  let M : ℚ := qNormSq (closestPt (orbitSupp ω_F g₁s g₂s) (orbitSupp_nonempty hω_F g₁s g₂s))
  have hM_max : ∀ (h₁ : GL (Fin r₁) F) (h₂ : GL (Fin r₂) F),
      qNormSq (closestPt (orbitSupp ω_F h₁ h₂) (orbitSupp_nonempty hω_F h₁ h₂)) ≤ M := by
    intro h₁ h₂; have hge := hS_max_ge (orbitSupp ω_F h₁ h₂)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, rfl⟩)
    simpa [scoreOf, M, ← hS_max_eq, orbitSupp_nonempty hω_F] using hge
  rcases (qNormSq_nonneg _ : 0 ≤ M).eq_or_lt with hM0 | hM_pos
  · have hn : ∑ _ : Fin 1, r₁ = r₁ := (by simp); have hm : ∑ _ : Fin 1, r₂ = r₂ := by simp
    have hω₀_id : (fun I ↦ if pluckerWeight (blockWeight hn fun _ ↦ 0) (blockWeight hm fun _ ↦ 0) I
        = 0 then (compoundMatrix s (kronMatrix ((1 : GL (Fin r₁) K)⁻¹ : Matrix _ _ K)
          ((1 : GL (Fin r₂) K)⁻¹ : Matrix _ _ K)) *ᵥ ω) I else 0) = ω :=
      funext fun I ↦ by simp [pluckerWeight, blockWeight]
    refine ⟨1, 1, fun _ ↦ r₁, fun _ ↦ r₂, hn, hm, 1, 1, fun _ ↦ 0, fun _ ↦ 0, 0, s,
      zero_lt_one, zero_lt_one, fun _ ↦ hr₁, fun _ ↦ hr₂,
      fun _ _ hij ↦ absurd hij (by omega), fun _ _ hij ↦ absurd hij (by omega),
      by simp, by simp, le_rfl, hs, hω₀_id.symm ▸ hω,
      fun I hlt ↦ by simp [pluckerWeight, blockWeight] at hlt, fun h₁ h₂ μ₁ μ₂ ↦ ?_⟩
    rw [hω₀_id]; let H₁ := blockDiagGL hn h₁; let H₂ := blockDiagGL hm h₂
    let μt₁ := shiftW hn ((r₁ : ℤ) * r₂) r₂ μ₁; let μt₂ := shiftW hm ((r₁ : ℤ) * r₂) r₁ μ₂
    have hμt₁ : ∑ p, μt₁ p = 0 := sum_shiftW hn r₂ μ₁
    have hμt₂ : ∑ q, μt₂ q = 0 := by have h := sum_shiftW hm r₁ μ₂; rwa [mul_comm (r₂ : ℤ) r₁] at h
    let SH := orbitSupp ω_F H₁ H₂; have hSH := orbitSupp_nonempty hω_F H₁ H₂
    obtain ⟨I₀, hI₀, hI₀_min⟩ := Finset.exists_min_image SH (pluckerWeight μt₁ μt₂) hSH
    have hm₀ : pluckerWeight μt₁ μt₂ I₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      let v : Fin r₁ ⊕ Fin r₂ → ℚ := Sum.elim (fun p ↦ (μt₁ p : ℚ)) (fun q ↦ (μt₂ q : ℚ))
      have hvb := closestPt_var_bound SH hSH v (pluckerWeight μt₁ μt₂ I₀ : ℚ)
        (by exact_mod_cast hpos.le) fun I hI ↦ by
          rw [qDot_centeredWeight_int I hμt₁ hμt₂]; exact_mod_cast hI₀_min I hI
      have h0 : qNormSq (closestPt SH hSH) = 0 :=
        le_antisymm (hM0.symm ▸ hM_max H₁ H₂) (qNormSq_nonneg _)
      have := hvb.2.1; rw [h0, zero_mul] at this
      nlinarith [(by exact_mod_cast hpos : (0 : ℚ) < pluckerWeight μt₁ μt₂ I₀)]
    exact ⟨I₀, (Finset.mem_filter.mp hI₀).2,
      levi_ineq_of_shifted_ineq hn hm (by simp) (by simp) 0 s μ₁ μ₂ I₀
        (by simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) hm₀)⟩
  · obtain ⟨a, b, n, m, hn, hm, g₁, g₂, α, β, μ₀, N, ha, hb, hn_pos, hm_pos, hα_anti, hβ_anti,
        hα_sum, hβ_sum, hμ₀_pos, hN_pos, hN_exp, hM_ratio, hω₀_ne, hω'_ge⟩ :=
      kempf_optimal_blocks_unstable hr₁ hr₂ hω_F g₁s g₂s rfl hM_pos hM_max
    refine ⟨a, b, n, m, hn, hm, g₁, g₂, α, β, μ₀, N, ha, hb, hn_pos, hm_pos, hα_anti, hβ_anti,
      hα_sum, hβ_sum, hμ₀_pos.le, hN_pos, ?_, ?_, ?_⟩
    · simpa only [gl_inv_coe, orbitVec] using hω₀_ne
    · intro I hlt; by_contra hne; rw [gl_inv_coe, gl_inv_coe] at hne
      exact not_le_of_gt hlt (hω'_ge I hne)
    · intro h₁ h₂ μ₁ μ₂
      simpa only [gl_inv_coe, orbitVec] using kempf_levi_perturbation hn hm hα_sum hβ_sum hμ₀_pos
        hN_pos hN_exp hω hω₀_ne hω'_ge (fun u₁ u₂ ↦ hM_ratio ▸ hM_max u₁ u₂) h₁ h₂ μ₁ μ₂

end TauCeti.AlgebraicGeometry.KempfFlag
