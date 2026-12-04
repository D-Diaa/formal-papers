module

public import PaperLib.Combinatorics.Matroid.QMatroid
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear and Matrix Representability of q-Matroids

This module develops linear and matrix representations of `q`-matroids: `q`-matroids induced by
`K`-linear maps (`ofLinearMap`), extension-field linear maps and spanned `E`-submodules associated
with generator matrices (`toExtLinMap`, `toExtSubmodule`), matrix-induced `q`-matroids
(`ofMatrix`), explicit rank and independence formulas in terms of matrix rank and determinants
(`ofMatrix_rk_eq_matrixRank`, `ofMatrix_isIndep_iff_matrixRank`,
`ofMatrix_isIndep_iff_det_ne_zero`), representability predicates over a fixed extension field
`E` or over an arbitrary extension field (`IsRepresentableOver`, `IsRepresentable`), and the
bridge to classical vector matroids and linear representability (`toMatroid`,
`ofLinearMap_toMatroid`, `ofMatrix_toMatroid`,
`IsRepresentableOver.toMatroid_isRepresentableOver`).

## Distinction from classical matroid representability

`Matroid.QMatroid.IsRepresentableOver E M` is mathematically distinct from the classical predicate
`Matroid.IsRepresentableOver K N` in `PaperLib.Combinatorics.Matroid.Representable`: the
classical predicate applies to a set-based matroid `N : Matroid α` over a division ring `K`
(`N = vectorMatroid K v N.E`), whereas `Matroid.QMatroid.IsRepresentableOver E M` applies to a
`q`-matroid `M : QMatroid K V` on the subspace lattice `Submodule K V` over a field extension
`E / K`, requiring a single generator matrix `G : Matrix ι (Fin m) E` to reproduce the rank of
every `K`-subspace of `V`. Section 4 bridges the two notions by associating to any `q`-matroid `M`
and vector family `v : α → V` on a ground set `E₀ : Set α` the classical finitary, rank-finite
matroid `M.toMatroid v E₀ : Matroid α`, and proving that `M.IsRepresentableOver E` implies
`(M.toMatroid v E₀).IsRepresentableOver E` in the canonical sense of
`PaperLib.Combinatorics.Matroid.Representable`.

## Main declarations

- `QMatroid.ofLinearMap`, `QMatroid.ofLinearMap_rk`, `QMatroid.ofLinearMap_isIndep_iff`,
  `QMatroid.ofLinearMap_id`, `QMatroid.ofLinearMap_zero`: `q`-matroids induced by `K`-linear maps.
- `QMatroid.toExtLinMap`, `QMatroid.toExtLinMap_apply`, `QMatroid.toExtSubmodule`,
  `QMatroid.toExtSubmodule_def`, `QMatroid.ofMatrix`, `QMatroid.ofMatrix_rk`:
  extension-field linear map, spanned `E`-subspace, and matrix-induced `q`-matroid `ofMatrix K G`.
- `QMatroid.ofMatrix_rk_eq_matrixRank`, `QMatroid.ofMatrix_isIndep_iff_matrixRank`,
  `QMatroid.ofMatrix_isIndep_iff_det_ne_zero`: rank and independence criteria via matrix rank and
  determinants.
- `QMatroid.IsRepresentableOver`, `QMatroid.isRepresentableOver_def`,
  `QMatroid.IsRepresentable`, `QMatroid.isRepresentable_def`,
  `QMatroid.ofMatrix_isRepresentableOver`, `QMatroid.ofMatrix_isRepresentable`,
  `QMatroid.free_isRepresentableOver`, `QMatroid.free_isRepresentable`,
  `QMatroid.loopy_isRepresentableOver`, `QMatroid.loopy_isRepresentable`:
  `E`-representability, representability, and canonical representable examples.
- `QMatroid.toMatroid`, `QMatroid.toMatroid_ground`, `QMatroid.toMatroid_indep_iff`,
  `QMatroid.instRankFiniteToMatroid`, `QMatroid.toMatroid_rk`, `QMatroid.ofLinearMap_toMatroid`,
  `QMatroid.ofMatrix_toMatroid`, `QMatroid.ofMatrix_toMatroid_basisFun`,
  `QMatroid.IsRepresentableOver.toMatroid_isRepresentableOver`,
  `QMatroid.IsRepresentable.exists_toMatroid_isRepresentableOver`:
  classical matroid induced by a `q`-matroid along a vector family and representability bridge
  to `Matroid.IsRepresentableOver`.
-/

@[expose] public section

open Set Finset Submodule Module Matrix

universe u v w

namespace Matroid

namespace QMatroid

/-! ### 1. Linear-Map and Matrix-Induced q-Matroids -/

section LinearMapInduced

variable {K : Type u} {V : Type v} {W : Type w} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- The `q`-matroid on `V` induced by a `K`-linear map `f : V →ₗ[K] W`, assigning rank
`Module.finrank K ↥(A.map f)` to each subspace `A ≤ V`. -/
noncomputable def ofLinearMap (f : V →ₗ[K] W) : QMatroid K V where
  rk A := Module.finrank K ↥(A.map f)
  rk_le_finrank A := Submodule.finrank_map_le f A
  rk_mono _ _ hAB := Submodule.finrank_mono (Submodule.map_mono hAB)
  rk_submod A B := by
    have hsup : (A ⊔ B).map f = A.map f ⊔ B.map f := Submodule.map_sup A B f
    have hinf : (A ⊓ B).map f ≤ A.map f ⊓ B.map f := Submodule.map_inf_le f
    have hfin_inf : Module.finrank K ↥((A ⊓ B).map f) ≤ Module.finrank K ↥(A.map f ⊓ B.map f) :=
      Submodule.finrank_mono hinf
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A.map f) (B.map f)
    rw [hsup]
    omega

/-- In `ofLinearMap f`, the rank of a subspace `A ≤ V` is `Module.finrank K ↥(A.map f)`. -/
@[simp]
lemma ofLinearMap_rk (f : V →ₗ[K] W) (A : Submodule K V) :
    (ofLinearMap f).rk A = Module.finrank K ↥(A.map f) := rfl

/-- A subspace `A ≤ V` is independent in `ofLinearMap f` if and only if `A` is disjoint from
`LinearMap.ker f`. -/
theorem ofLinearMap_isIndep_iff (f : V →ₗ[K] W) (A : Submodule K V) :
    (ofLinearMap f).IsIndep A ↔ Disjoint A (LinearMap.ker f) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  have hrange : LinearMap.range (f.domRestrict A) = A.map f := by
    ext y
    simp
  rw [isIndep_def, ofLinearMap_rk, ← hrange]
  refine ⟨fun hfin ↦ ?_, fun hdisj ↦ ?_⟩
  · have hker0 : Module.finrank K ↥(LinearMap.ker (f.domRestrict A)) = 0 := by omega
    have hker_bot : LinearMap.ker (f.domRestrict A) = ⊥ := Submodule.finrank_eq_zero.mp hker0
    rw [Submodule.disjoint_def]
    intro x hxA hxker
    have hmem : (⟨x, hxA⟩ : A) ∈ LinearMap.ker (f.domRestrict A) := hxker
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · have hker_bot : LinearMap.ker (f.domRestrict A) = ⊥ := by
      ext ⟨x, hxA⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot]
      refine ⟨fun hfx ↦ Subtype.ext (Submodule.disjoint_def.mp hdisj x hxA hfx), fun hx0 ↦ ?_⟩
      have hxval : x = 0 := congrArg Subtype.val hx0
      simp [hxval]
    rw [hker_bot, finrank_bot, add_zero] at hrk
    exact hrk

/-- The identity linear map induces the free `q`-matroid `free K V`. -/
@[simp]
lemma ofLinearMap_id : ofLinearMap (LinearMap.id : V →ₗ[K] V) = free K V := by
  ext A
  rw [ofLinearMap_rk, Submodule.map_id, free_rk]

/-- The zero linear map induces the loopy `q`-matroid `loopy K V`. -/
@[simp]
lemma ofLinearMap_zero : ofLinearMap (0 : V →ₗ[K] W) = loopy K V := by
  ext A
  rw [ofLinearMap_rk, Submodule.map_zero, finrank_bot, loopy_rk]

end LinearMapInduced

section MatrixInduced

variable {ι : Type*} {m : ℕ} {E : Type w}

/-- The `K`-linear map `(Fin m → K) →ₗ[K] (ι → E)` induced by a matrix `G : Matrix ι (Fin m) E`
over an extension field `E` of `K`, sending `v` to `G.mulVec (fun j ↦ algebraMap K E (v j))`. -/
noncomputable def toExtLinMap (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) : (Fin m → K) →ₗ[K] (ι → E) where
  toFun v := G.mulVec (fun j ↦ algebraMap K E (v j))
  map_add' v₁ v₂ := by
    have harg : (fun j ↦ algebraMap K E ((v₁ + v₂) j)) =
        (fun j ↦ algebraMap K E (v₁ j)) + (fun j ↦ algebraMap K E (v₂ j)) := by
      ext j
      simp [map_add]
    rw [harg, G.mulVec_add]
  map_smul' c v := by
    have harg : (fun j ↦ algebraMap K E ((c • v) j)) =
        c • (fun j ↦ algebraMap K E (v j)) := by
      ext j
      simp [Algebra.smul_def]
    rw [harg, RingHom.id_apply, G.mulVec_smul]

/-- Evaluation formula for `QMatroid.toExtLinMap`. -/
@[simp]
lemma toExtLinMap_apply (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) (v : Fin m → K) :
    toExtLinMap K G v = G.mulVec (fun j ↦ algebraMap K E (v j)) := rfl

/-- The `E`-subspace of `ι → E` spanned by the image of a `K`-subspace `A ≤ (Fin m → K)` under
`toExtLinMap K G`. -/
noncomputable def toExtSubmodule (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) (A : Submodule K (Fin m → K)) : Submodule E (ι → E) :=
  Submodule.span E ((toExtLinMap K G) '' (A : Set (Fin m → K)))

/-- Definitional unfolding of `QMatroid.toExtSubmodule`. -/
lemma toExtSubmodule_def (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) (A : Submodule K (Fin m → K)) :
    toExtSubmodule K G A = Submodule.span E ((toExtLinMap K G) '' (A : Set (Fin m → K))) := rfl

/-- Monotonicity of `toExtSubmodule K G` with respect to subspace inclusion. -/
lemma toExtSubmodule_mono (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) : Monotone (toExtSubmodule K G) := fun _ _ hAB ↦
  Submodule.span_mono (Set.image_mono hAB)

/-- Join preservation for `toExtSubmodule K G`. -/
lemma toExtSubmodule_sup (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) (A B : Submodule K (Fin m → K)) :
    toExtSubmodule K G (A ⊔ B) = toExtSubmodule K G A ⊔ toExtSubmodule K G B := by
  apply le_antisymm
  · rw [toExtSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩)
      (Submodule.subset_span ⟨b, hb, rfl⟩)
  · exact sup_le (toExtSubmodule_mono K G le_sup_left) (toExtSubmodule_mono K G le_sup_right)

/-- The matrix-induced `q`-matroid `ofMatrix K G` on `Fin m → K` determined by a generator matrix
`G : Matrix ι (Fin m) E` over an extension field `E` of `K`, with rank function
`rk A = Module.finrank E ↥(toExtSubmodule K G A)`. -/
noncomputable def ofMatrix (K : Type u) [Field K] [Field E] [Algebra K E] [Fintype ι]
    (G : Matrix ι (Fin m) E) : QMatroid K (Fin m → K) where
  rk A := Module.finrank E ↥(toExtSubmodule K G A)
  rk_le_finrank A := by
    classical
    let d := Module.finrank K ↥A
    let b : Module.Basis (Fin d) K ↥A := Module.finBasis K ↥A
    let S : Submodule E (ι → E) :=
      Submodule.span E (Set.range fun i : Fin d ↦ toExtLinMap K G (b i))
    have hsub : toExtSubmodule K G A ≤ S := by
      rw [toExtSubmodule_def, Submodule.span_le]
      rintro _ ⟨v, hvA, rfl⟩
      have hrepr : (⟨v, hvA⟩ : A) = ∑ i : Fin d, b.repr ⟨v, hvA⟩ i • b i :=
        (b.sum_repr ⟨v, hvA⟩).symm
      have hv_eq : v = ∑ i : Fin d, b.repr ⟨v, hvA⟩ i • (b i : Fin m → K) := by
        have hval := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem S fun i _ ↦ ?_
      rw [map_smul, Algebra.smul_def]
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hcard : (Set.range fun i : Fin d ↦ toExtLinMap K G (b i)).toFinset.card ≤ d := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    calc
      Module.finrank E ↥(toExtSubmodule K G A) ≤ Module.finrank E ↥S := Submodule.finrank_mono hsub
      _ ≤ (Set.range fun i : Fin d ↦ toExtLinMap K G (b i)).toFinset.card :=
        finrank_span_le_card _
      _ ≤ d := hcard
  rk_mono _ _ hAB := Submodule.finrank_mono (toExtSubmodule_mono K G hAB)
  rk_submod A B := by
    have hsup := toExtSubmodule_sup K G A B
    have hinf : toExtSubmodule K G (A ⊓ B) ≤ toExtSubmodule K G A ⊓ toExtSubmodule K G B :=
      le_inf (toExtSubmodule_mono K G inf_le_left) (toExtSubmodule_mono K G inf_le_right)
    have hfin_inf : Module.finrank E ↥(toExtSubmodule K G (A ⊓ B)) ≤
        Module.finrank E ↥(toExtSubmodule K G A ⊓ toExtSubmodule K G B) :=
      Submodule.finrank_mono hinf
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (toExtSubmodule K G A) (toExtSubmodule K G B)
    rw [hsup]
    omega

/-- In `ofMatrix K G`, the rank of a subspace `A ≤ (Fin m → K)` is
`Module.finrank E ↥(toExtSubmodule K G A)`. -/
@[simp]
lemma ofMatrix_rk (K : Type u) [Field K] [Field E] [Algebra K E] [Fintype ι]
    (G : Matrix ι (Fin m) E) (A : Submodule K (Fin m → K)) :
    (ofMatrix K G).rk A = Module.finrank E ↥(toExtSubmodule K G A) := rfl

end MatrixInduced

/-! ### 2. Matrix-Rank and Determinant Criteria for Rank and Independence -/

section RankAndDeterminant

variable {ι : Type*} {m : ℕ} {E : Type w}

private lemma mul_transpose_map_col_eq (K : Type u) [Field K] [Field E] [Algebra K E]
    (G : Matrix ι (Fin m) E) {d : ℕ} (X : Matrix (Fin d) (Fin m) K) (r : Fin d) :
    (G * (X.map (algebraMap K E))ᵀ).col r = toExtLinMap K G (X.row r) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, toExtLinMap_apply]

/-- **Rank formula for matrix-represented `q`-matroids**: if `A ≤ (Fin m → K)` is the row space
`Submodule.span K (Set.range X.row)` of `X : Matrix (Fin d) (Fin m) K`, then
`(ofMatrix K G).rk A = (G * (X.map (algebraMap K E))ᵀ).rank`. -/
theorem ofMatrix_rk_eq_matrixRank (K : Type u) [Field K] [Field E] [Algebra K E] [Fintype ι]
    (G : Matrix ι (Fin m) E) {d : ℕ} {X : Matrix (Fin d) (Fin m) K}
    {A : Submodule K (Fin m → K)} (hspan : Submodule.span K (Set.range X.row) = A) :
    (ofMatrix K G).rk A = (G * (X.map (algebraMap K E))ᵀ).rank := by
  let M : Matrix ι (Fin d) E := G * (X.map (algebraMap K E))ᵀ
  have hcol : Set.range M.col = Set.range (fun r : Fin d ↦ toExtLinMap K G (X.row r)) := by
    ext y
    simp only [Set.mem_range]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, (mul_transpose_map_col_eq K G X r).symm.trans hr⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, (mul_transpose_map_col_eq K G X r).trans hr⟩⟩
  have hsub_eq : toExtSubmodule K G A = Submodule.span E (Set.range M.col) := by
    rw [hcol]
    apply le_antisymm
    · rw [toExtSubmodule_def, Submodule.span_le]
      rintro _ ⟨v, hvA, rfl⟩
      rw [← hspan] at hvA
      induction hvA using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨r, rfl⟩
        exact Submodule.subset_span ⟨r, rfl⟩
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [map_smul, Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hrA : X.row r ∈ A := hspan ▸ Submodule.subset_span ⟨r, rfl⟩
      exact Submodule.subset_span ⟨X.row r, hrA, rfl⟩
  rw [ofMatrix_rk, hsub_eq, Matrix.rank_eq_finrank_span_cols]

/-- **Matrix-rank independence criterion**: if the rows of `X : Matrix (Fin d) (Fin m) K` form a
`K`-basis of `A ≤ (Fin m → K)`, then `A` is independent in `ofMatrix K G` if and only if
`(G * (X.map (algebraMap K E))ᵀ).rank = d`. -/
theorem ofMatrix_isIndep_iff_matrixRank (K : Type u) [Field K] [Field E] [Algebra K E] [Fintype ι]
    (G : Matrix ι (Fin m) E) {d : ℕ} {X : Matrix (Fin d) (Fin m) K}
    {A : Submodule K (Fin m → K)}
    (hli : LinearIndependent K X.row) (hspan : Submodule.span K (Set.range X.row) = A) :
    (ofMatrix K G).IsIndep A ↔ (G * (X.map (algebraMap K E))ᵀ).rank = d := by
  have hfin : Module.finrank K ↥A = d := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  rw [isIndep_def, ofMatrix_rk_eq_matrixRank K G hspan, hfin]

private lemma square_matrix_rank_eq_iff_det_ne_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) E)
    [Field E] : M.rank = k ↔ M.det ≠ 0 := by
  refine ⟨fun hrk ↦ ?_, fun hdet ↦ ?_⟩
  · have hsurj : Function.Surjective M.mulVecLin :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrk)
    have hinj : Function.Injective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    let e : (Fin k → E) ≃ₗ[E] (Fin k → E) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
    let B : Matrix (Fin k) (Fin k) E := LinearMap.toMatrix' e.symm.toLinearMap
    have hMB : M * B = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_apply',
        Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro w
      exact e.apply_symm_apply w
    exact Matrix.det_ne_zero_of_right_inverse hMB
  · simpa using Matrix.rank_of_det_ne_zero hdet

/-- **Determinant independence criterion**: when `G : Matrix (Fin k) (Fin m) E` has `k` rows and
the rows of `X : Matrix (Fin k) (Fin m) K` form a `K`-basis of `A ≤ (Fin m → K)`, `A` is
independent in `ofMatrix K G` if and only if `(G * (X.map (algebraMap K E))ᵀ).det ≠ 0`. -/
theorem ofMatrix_isIndep_iff_det_ne_zero (K : Type u) [Field K] [Field E] [Algebra K E]
    {k : ℕ} (G : Matrix (Fin k) (Fin m) E) {X : Matrix (Fin k) (Fin m) K}
    {A : Submodule K (Fin m → K)}
    (hli : LinearIndependent K X.row) (hspan : Submodule.span K (Set.range X.row) = A) :
    (ofMatrix K G).IsIndep A ↔ (G * (X.map (algebraMap K E))ᵀ).det ≠ 0 :=
  (ofMatrix_isIndep_iff_matrixRank K G hli hspan).trans
    (square_matrix_rank_eq_iff_det_ne_zero _)

end RankAndDeterminant

/-! ### 3. Representability Predicates and Canonical Examples -/

section Representability

variable {K : Type u} {V : Type v} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A `q`-matroid `M` on `V` is *`E`-representable* (or *representable over `E`*) if there exist
a coordinate basis `b : Module.Basis (Fin m) K V` and a finite-row matrix
`G : Matrix ι (Fin m) E` such that `M.rk A = (ofMatrix K G).rk (A.map b.equivFun.toLinearMap)`
for every subspace `A ≤ V`.

This `q`-matroid predicate on the subspace lattice `Submodule K V` over a field extension `E / K`
is mathematically distinct from the classical set-matroid predicate `Matroid.IsRepresentableOver`
in `PaperLib.Combinatorics.Matroid.Representable`; see
`QMatroid.IsRepresentableOver.toMatroid_isRepresentableOver` for the induced classical
representability bridge. -/
def IsRepresentableOver (E : Type w) [Field E] [Algebra K E] (M : QMatroid K V) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) K V) (ι : Type u) (_ : Fintype ι) (G : Matrix ι (Fin m) E),
    ∀ A : Submodule K V, M.rk A = (ofMatrix K G).rk (A.map b.equivFun.toLinearMap)

/-- Definitional unfolding of `QMatroid.IsRepresentableOver`. -/
lemma isRepresentableOver_def (E : Type w) [Field E] [Algebra K E] (M : QMatroid K V) :
    M.IsRepresentableOver E ↔
      ∃ (m : ℕ) (b : Module.Basis (Fin m) K V) (ι : Type u) (_ : Fintype ι)
        (G : Matrix ι (Fin m) E),
        ∀ A : Submodule K V, M.rk A = (ofMatrix K G).rk (A.map b.equivFun.toLinearMap) :=
  Iff.rfl

/-- A `q`-matroid `M` on `V` is *representable* if there exists a field extension `E` of `K` such
that `M` is representable over `E`. -/
def IsRepresentable (M : QMatroid K V) : Prop :=
  ∃ (E : Type (max u v)) (_ : Field E) (_ : Algebra K E), M.IsRepresentableOver E

/-- Definitional unfolding of `QMatroid.IsRepresentable`. -/
lemma isRepresentable_def (M : QMatroid K V) :
    M.IsRepresentable ↔
      ∃ (E : Type (max u v)) (_ : Field E) (_ : Algebra K E), M.IsRepresentableOver E :=
  Iff.rfl

/-- Every matrix-induced `q`-matroid `ofMatrix K G` with `G : Matrix ι (Fin m) E` is
representable over `E`. -/
theorem ofMatrix_isRepresentableOver {ι : Type u} [Fintype ι] {m : ℕ}
    {E : Type w} [Field E] [Algebra K E] (G : Matrix ι (Fin m) E) :
    (ofMatrix K G).IsRepresentableOver E := by
  refine ⟨m, Pi.basisFun K (Fin m), ι, ‹Fintype ι›, G, fun A ↦ ?_⟩
  have hlin : (Pi.basisFun K (Fin m)).equivFun.toLinearMap = LinearMap.id := by
    rw [Pi.basisFun_equivFun]
    rfl
  rw [hlin, Submodule.map_id]

/-- Every matrix-induced `q`-matroid `ofMatrix K G` with `G : Matrix ι (Fin m) E` (`E : Type u`)
is representable. -/
theorem ofMatrix_isRepresentable {ι : Type u} [Fintype ι] {m : ℕ}
    {E : Type u} [Field E] [Algebra K E] (G : Matrix ι (Fin m) E) :
    (ofMatrix K G).IsRepresentable := by
  refine ⟨E, ‹Field E›, ‹Algebra K E›, m, Pi.basisFun K (Fin m), ι, ‹Fintype ι›, G, fun A ↦ ?_⟩
  have hlin : (Pi.basisFun K (Fin m)).equivFun.toLinearMap = LinearMap.id := by
    rw [Pi.basisFun_equivFun]
    rfl
  rw [hlin, Submodule.map_id]

private lemma ofMatrix_id_ulift_eq_free (m : ℕ) :
    ofMatrix K (Matrix.of fun (i : ULift.{u} (Fin m)) (j : Fin m) ↦
      if i.down = j then (1 : K) else 0) = free K (Fin m → K) := by
  let G : Matrix (ULift.{u} (Fin m)) (Fin m) K :=
    Matrix.of fun i j ↦ if i.down = j then 1 else 0
  ext A
  have hlin : toExtLinMap K G =
      (LinearEquiv.funCongrLeft K K Equiv.ulift).toLinearMap := by
    ext v i
    simp [G, toExtLinMap_apply, Matrix.mulVec, dotProduct]
  have hsub : toExtSubmodule K G A =
      A.map (LinearEquiv.funCongrLeft K K Equiv.ulift).toLinearMap := by
    rw [toExtSubmodule_def, hlin, ← Submodule.map_coe, Submodule.span_eq]
  rw [ofMatrix_rk, hsub, free_rk]
  exact ((Submodule.equivMapOfInjective
    (LinearEquiv.funCongrLeft K K Equiv.ulift).toLinearMap
    (LinearEquiv.funCongrLeft K K Equiv.ulift).injective A).finrank_eq).symm

private lemma ofMatrix_zero_ulift_eq_loopy (m : ℕ) :
    ofMatrix K (0 : Matrix (ULift.{u} (Fin 0)) (Fin m) K) = loopy K (Fin m → K) := by
  ext A
  have hlin : toExtLinMap K (0 : Matrix (ULift.{u} (Fin 0)) (Fin m) K) = 0 := by
    ext v i
    exact Fin.elim0 i.down
  have hsub : toExtSubmodule K (0 : Matrix (ULift.{u} (Fin 0)) (Fin m) K) A = ⊥ := by
    rw [toExtSubmodule_def, hlin, Submodule.span_eq_bot]
    rintro _ ⟨v, _, rfl⟩
    rfl
  rw [ofMatrix_rk, hsub, finrank_bot, loopy_rk]

/-- The free `q`-matroid `free K V` is representable over `K`. -/
theorem free_isRepresentableOver : (free K V).IsRepresentableOver K := by
  let m := Module.finrank K V
  let b : Module.Basis (Fin m) K V := Module.finBasis K V
  let G : Matrix (ULift.{u} (Fin m)) (Fin m) K :=
    Matrix.of fun i j ↦ if i.down = j then 1 else 0
  refine ⟨m, b, ULift.{u} (Fin m), inferInstance, G, fun A ↦ ?_⟩
  rw [ofMatrix_id_ulift_eq_free, free_rk, free_rk]
  exact (Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective A).finrank_eq

/-- The free `q`-matroid `free K V` is representable. -/
theorem free_isRepresentable : (free K V).IsRepresentable := by
  let m := Module.finrank K V
  let b : Module.Basis (Fin m) K V := Module.finBasis K V
  let E := ULift.{v} K
  let G : Matrix (ULift.{u} (Fin m)) (Fin m) E :=
    Matrix.of fun i j ↦ if i.down = j then (1 : E) else 0
  refine ⟨E, inferInstance, inferInstance, m, b, ULift.{u} (Fin m), inferInstance, G, fun A ↦ ?_⟩
  let B : Submodule K (Fin m → K) := A.map b.equivFun.toLinearMap
  let d := Module.finrank K ↥B
  let bB : Module.Basis (Fin d) K ↥B := Module.finBasis K ↥B
  let w : Fin d → (ULift.{u} (Fin m) → E) :=
    fun r i ↦ ULift.up ((bB r : Fin m → K) i.down)
  have hlin_apply : ∀ v : Fin m → K,
      toExtLinMap K G v = fun i ↦ ULift.up (v i.down) := by
    intro v
    ext i
    simp [G, toExtLinMap_apply, Matrix.mulVec, dotProduct]
    rfl
  have hspan_eq : toExtSubmodule K G B = Submodule.span E (Set.range w) := by
    apply le_antisymm
    · rw [toExtSubmodule_def, Submodule.span_le]
      rintro _ ⟨v, hvB, rfl⟩
      have hrepr : (⟨v, hvB⟩ : B) = ∑ r : Fin d, bB.repr ⟨v, hvB⟩ r • bB r :=
        (bB.sum_repr ⟨v, hvB⟩).symm
      have hv_eq : v = ∑ r : Fin d, bB.repr ⟨v, hvB⟩ r • (bB r : Fin m → K) := by
        have hval := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      rw [map_smul, Algebra.smul_def, hlin_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine Submodule.subset_span ⟨(bB r : Fin m → K), (bB r).2, ?_⟩
      rw [hlin_apply]
  have hw_li : LinearIndependent E w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcK : ∑ r : Fin d, (c r).down • bB r = 0 := by
      apply Subtype.ext
      ext j
      have h0 : (∑ r : Fin d, c r • w r) (ULift.up j) = 0 := congrFun hc (ULift.up j)
      rw [Finset.sum_apply] at h0
      have hdown : ULift.moduleEquiv (R := K) (∑ r : Fin d, (c r • w r) (ULift.up j)) = 0 := by
        rw [h0, map_zero]
      rw [map_sum] at hdown
      have hsum_eq :
          (∑ r : Fin d, ULift.moduleEquiv (R := K) ((c r • w r) (ULift.up j))) =
            ∑ r : Fin d, (c r).down • (bB r : Fin m → K) j :=
        Finset.sum_congr rfl fun r _ ↦ rfl
      rw [hsum_eq] at hdown
      simpa [Finset.sum_apply] using hdown
    intro r
    have hcr : (c r).down = 0 := by
      simpa using Fintype.linearIndependent_iff.mp bB.linearIndependent (fun r ↦ (c r).down) hcK r
    exact ULift.ext hcr
  have hfinB : Module.finrank K ↥A = d :=
    (Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective A).finrank_eq
  rw [free_rk, ofMatrix_rk, hspan_eq, finrank_span_eq_card hw_li, Fintype.card_fin, hfinB]

/-- The loopy `q`-matroid `loopy K V` is representable over `K`. -/
theorem loopy_isRepresentableOver : (loopy K V).IsRepresentableOver K := by
  let m := Module.finrank K V
  let b : Module.Basis (Fin m) K V := Module.finBasis K V
  refine ⟨m, b, ULift.{u} (Fin 0), inferInstance,
    (0 : Matrix (ULift.{u} (Fin 0)) (Fin m) K), fun A ↦ ?_⟩
  rw [ofMatrix_zero_ulift_eq_loopy, loopy_rk, loopy_rk]

/-- The loopy `q`-matroid `loopy K V` is representable. -/
theorem loopy_isRepresentable : (loopy K V).IsRepresentable := by
  let m := Module.finrank K V
  let b : Module.Basis (Fin m) K V := Module.finBasis K V
  let E := ULift.{v} K
  refine ⟨E, inferInstance, inferInstance, m, b, ULift.{u} (Fin 0), inferInstance,
    (0 : Matrix (ULift.{u} (Fin 0)) (Fin m) E), fun A ↦ ?_⟩
  have hsub : toExtSubmodule K (0 : Matrix (ULift.{u} (Fin 0)) (Fin m) E)
      (A.map b.equivFun.toLinearMap) = ⊥ := by
    rw [toExtSubmodule_def, Submodule.span_eq_bot]
    rintro _ ⟨v, _, rfl⟩
    ext i
    exact Fin.elim0 i.down
  rw [loopy_rk, ofMatrix_rk, hsub, finrank_bot]

end Representability

/-! ### 4. Bridge to Classical Matroids and Linear Representability -/

section ClassicalMatroidBridge

private lemma rk_sup_span_eq_of_forall_mem {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : QMatroid K V) (A : Submodule K V) (S : Set V)
    (hS : ∀ w ∈ S, M.rk (A ⊔ Submodule.span K {w}) = M.rk A) :
    M.rk (A ⊔ Submodule.span K S) = M.rk A := by
  classical
  let W : Submodule K V := Submodule.span K S
  let b : Module.Basis (Fin (Module.finrank K ↥W)) K ↥W := Module.finBasis K ↥W
  have hfin_mem : ∀ i : Fin (Module.finrank K ↥W),
      ∃ s : Finset V, (s : Set V) ⊆ S ∧ (b i : V) ∈ Submodule.span K (s : Set V) := fun i ↦
    Submodule.mem_span_finite_of_mem_span (b i).2
  choose s hsS hbi using hfin_mem
  let t : Finset V := Finset.univ.biUnion s
  have htS : (t : Set V) ⊆ S := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hxi⟩
    exact hsS i (Finset.mem_coe.mpr hxi)
  have hspan_eq : Submodule.span K (t : Set V) = W := by
    apply le_antisymm (Submodule.span_mono htS)
    intro x hxW
    have hrepr : (⟨x, hxW⟩ : W) = ∑ i, b.repr ⟨x, hxW⟩ i • b i := (b.sum_repr ⟨x, hxW⟩).symm
    have hx_eq : x = ∑ i, b.repr ⟨x, hxW⟩ i • (b i : V) := by
      have hval := congrArg Subtype.val hrepr
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.span_mono (by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hy⟩) (hbi i)
  rw [show Submodule.span K S = Submodule.span K (t : Set V) from hspan_eq.symm]
  revert htS
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert w u _ ih =>
    intro htS
    have hwS : w ∈ S := htS (Finset.mem_coe.mpr (Finset.mem_insert_self w u))
    have huS : (u : Set V) ⊆ S := fun y hy ↦
      htS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
    have hspan_ins : Submodule.span K ((insert w u : Finset V) : Set V) =
        Submodule.span K {w} ⊔ Submodule.span K (u : Set V) := by
      rw [Finset.coe_insert, Set.insert_eq, Submodule.span_union]
    have hsup_eq : A ⊔ Submodule.span K ((insert w u : Finset V) : Set V) =
        (A ⊔ Submodule.span K {w}) ⊔ (A ⊔ Submodule.span K (u : Set V)) := by
      rw [hspan_ins, sup_sup_distrib_left]
    have hsubmod := M.rk_submod (A ⊔ Submodule.span K {w}) (A ⊔ Submodule.span K (u : Set V))
    have hinf : M.rk A ≤ M.rk ((A ⊔ Submodule.span K {w}) ⊓ (A ⊔ Submodule.span K (u : Set V))) :=
      M.rk_mono (le_inf le_sup_left le_sup_left)
    have hge : M.rk A ≤ M.rk (A ⊔ Submodule.span K ((insert w u : Finset V) : Set V)) :=
      M.rk_mono le_sup_left
    have hw_rk := hS w hwS
    have hu_rk := ih huS
    rw [hsup_eq] at hge ⊢
    omega

private lemma indep_insert_of_rk_lt {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {α : Type*} (M : QMatroid K V) (v : α → V) {I : Set α} {x : α}
    (hli : LinearIndepOn K v I) (hM : M.IsIndep (Submodule.span K (v '' I)))
    (hlt : M.rk (Submodule.span K (v '' I)) <
      M.rk (Submodule.span K (v '' I) ⊔ Submodule.span K {v x})) :
    x ∉ I ∧ LinearIndepOn K v (insert x I) ∧ M.IsIndep (Submodule.span K (v '' insert x I)) := by
  have hx_not_span : v x ∉ Submodule.span K (v '' I) := by
    intro hx
    have hle : Submodule.span K {v x} ≤ Submodule.span K (v '' I) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hx
    rw [sup_eq_left.mpr hle] at hlt
    exact lt_irrefl _ hlt
  have hxI : x ∉ I := fun hx ↦ hx_not_span (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hli' : LinearIndepOn K v (insert x I) := (linearIndepOn_insert hxI).mpr ⟨hli, hx_not_span⟩
  have hspan_eq : Submodule.span K (v '' insert x I) =
      Submodule.span K (v '' I) ⊔ Submodule.span K {v x} := by
    rw [Set.image_insert_eq, Set.insert_eq, Submodule.span_union]
    exact _root_.sup_comm _ _
  have hfin : Module.finrank K ↥(Submodule.span K (v '' I) ⊔ Submodule.span K {v x}) =
      Module.finrank K ↥(Submodule.span K (v '' I)) + 1 :=
    Submodule.finrank_sup_span_singleton hx_not_span
  have hM' : M.IsIndep (Submodule.span K (v '' insert x I)) := by
    rw [isIndep_def, hspan_eq]
    rw [isIndep_def] at hM
    have hle := M.rk_le_finrank (Submodule.span K (v '' I) ⊔ Submodule.span K {v x})
    omega
  exact ⟨hxI, hli', hM'⟩

private lemma finite_of_linearIndepOn {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {α : Type*} {v : α → V} {I : Set α} (hli : LinearIndepOn K v I) : I.Finite := by
  have : Finite I := hli.finite
  exact Set.toFinite I

/-- The classical matroid on ground set `E₀ : Set α` induced by a `q`-matroid `M : QMatroid K V`
along a vector family `v : α → V`: a subset `I ⊆ E₀` is independent if and only if `v` is
`K`-linearly independent on `I` and `Submodule.span K (v '' I)` is independent in `M`. -/
def toMatroid {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : QMatroid K V) {α : Type*} (v : α → V) (E₀ : Set α) : Matroid α :=
  (IndepMatroid.ofFinitary E₀
    (fun I ↦ I ⊆ E₀ ∧ LinearIndepOn K v I ∧ M.IsIndep (Submodule.span K (v '' I)))
    ⟨empty_subset E₀, linearIndepOn_empty K v, by simp [M.isIndep_bot]⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.1.mono hIJ,
      hJ.2.2.mono (Submodule.span_mono (Set.image_mono hIJ))⟩)
    (by
      intro I B hI hImax hBmax
      obtain ⟨e, heI, hins⟩ := exists_insert_of_not_maximal
        (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.1.mono hIJ,
          hJ.2.2.mono (Submodule.span_mono (Set.image_mono hIJ))⟩) hI hImax
      have hB_max_rk : ∀ x ∈ E₀,
          M.rk (Submodule.span K (v '' B) ⊔ Submodule.span K {v x}) =
            M.rk (Submodule.span K (v '' B)) := by
        intro x hxE
        apply le_antisymm ?_ (M.rk_mono le_sup_left)
        by_contra hlt
        push Not at hlt
        obtain ⟨hxB, hliB, hMB⟩ := indep_insert_of_rk_lt M v hBmax.1.2.1 hBmax.1.2.2 hlt
        exact hBmax.not_prop_of_ssuperset (ssubset_insert hxB)
          ⟨insert_subset hxE hBmax.1.1, hliB, hMB⟩
      have hB_span : M.rk (Submodule.span K (v '' E₀)) = M.rk (Submodule.span K (v '' B)) := by
        have hsup := rk_sup_span_eq_of_forall_mem M (Submodule.span K (v '' B)) (v '' E₀)
          (by rintro _ ⟨x, hxE, rfl⟩; exact hB_max_rk x hxE)
        have hle : Submodule.span K (v '' B) ≤ Submodule.span K (v '' E₀) :=
          Submodule.span_mono (Set.image_mono hBmax.1.1)
        rwa [sup_eq_right.mpr hle] at hsup
      have hI_lt_ins : M.rk (Submodule.span K (v '' I)) <
          M.rk (Submodule.span K (v '' insert e I)) := by
        have he_not_span : v e ∉ Submodule.span K (v '' I) :=
          ((linearIndepOn_insert heI).mp hins.2.1).2
        have hspan_eq : Submodule.span K (v '' insert e I) =
            Submodule.span K (v '' I) ⊔ Submodule.span K {v e} := by
          rw [Set.image_insert_eq, Set.insert_eq, Submodule.span_union]
          exact _root_.sup_comm _ _
        rw [hI.2.2, hins.2.2, hspan_eq, Submodule.finrank_sup_span_singleton he_not_span]
        omega
      have hI_lt_sup : M.rk (Submodule.span K (v '' I)) <
          M.rk (Submodule.span K (v '' I) ⊔ Submodule.span K (v '' B)) := by
        have h1 : M.rk (Submodule.span K (v '' insert e I)) ≤ M.rk (Submodule.span K (v '' E₀)) :=
          M.rk_mono (Submodule.span_mono (Set.image_mono hins.1))
        have h2 : M.rk (Submodule.span K (v '' B)) ≤
            M.rk (Submodule.span K (v '' I) ⊔ Submodule.span K (v '' B)) :=
          M.rk_mono le_sup_right
        omega
      have hex : ∃ x ∈ B, M.rk (Submodule.span K (v '' I)) <
          M.rk (Submodule.span K (v '' I) ⊔ Submodule.span K {v x}) := by
        by_contra hAll
        push Not at hAll
        have hEq := rk_sup_span_eq_of_forall_mem M (Submodule.span K (v '' I)) (v '' B)
          (by
            rintro _ ⟨x, hxB, rfl⟩
            exact le_antisymm (hAll x hxB) (M.rk_mono le_sup_left))
        omega
      obtain ⟨x, hxB, hlt⟩ := hex
      obtain ⟨hxI, hliI, hMI⟩ := indep_insert_of_rk_lt M v hI.2.1 hI.2.2 hlt
      exact ⟨x, ⟨hxB, hxI⟩, insert_subset (hBmax.1.1 hxB) hI.1, hliI, hMI⟩)
    (fun I hfin ↦ by
      have hIE : I ⊆ E₀ := fun x hx ↦
        (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).1 rfl
      have hli : LinearIndepOn K v I :=
        linearIndepOn_of_finite I fun J hJI hJfin ↦ (hfin J hJI hJfin).2.1
      have hIfin : I.Finite := finite_of_linearIndepOn hli
      exact ⟨hIE, hli, (hfin I Subset.rfl hIfin).2.2⟩)
    (fun _ hI ↦ hI.1)).matroid

/-- The ground set of `M.toMatroid v E₀` is `E₀`. -/
@[simp]
theorem toMatroid_ground {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : QMatroid K V) {α : Type*} (v : α → V) (E₀ : Set α) :
    (M.toMatroid v E₀).E = E₀ := rfl

/-- Characterization of independence in `M.toMatroid v E₀`. -/
@[simp]
theorem toMatroid_indep_iff {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : QMatroid K V) {α : Type*} {v : α → V} {E₀ I : Set α} :
    (M.toMatroid v E₀).Indep I ↔
      I ⊆ E₀ ∧ LinearIndepOn K v I ∧ M.IsIndep (Submodule.span K (v '' I)) := Iff.rfl

/-- Every classical matroid induced by a `q`-matroid on a finite-dimensional space has finite
rank. -/
instance instRankFiniteToMatroid {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : QMatroid K V) {α : Type*} (v : α → V) (E₀ : Set α) :
    Matroid.RankFinite (M.toMatroid v E₀) := by
  obtain ⟨B, hB⟩ := (M.toMatroid v E₀).exists_isBase
  have hBfin : B.Finite := finite_of_linearIndepOn ((toMatroid_indep_iff M).mp hB.indep).2.1
  exact hB.rankFinite_of_finite hBfin

/-- Rank formula for `M.toMatroid v E₀`: the classical matroid rank of `X` equals the `q`-matroid
rank of `Submodule.span K (v '' (X ∩ E₀))`. -/
theorem toMatroid_rk {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : QMatroid K V) {α : Type*} (v : α → V) (E₀ X : Set α) :
    (M.toMatroid v E₀).rk X = M.rk (Submodule.span K (v '' (X ∩ E₀))) := by
  classical
  obtain ⟨I, hI⟩ := (M.toMatroid v E₀).exists_isBasis (X ∩ E₀)
  have hIind := (toMatroid_indep_iff M).mp hI.indep
  have hIfin : I.Finite := finite_of_linearIndepOn hIind.2.1
  have hI_max : ∀ x ∈ X ∩ E₀,
      M.rk (Submodule.span K (v '' I) ⊔ Submodule.span K {v x}) =
        M.rk (Submodule.span K (v '' I)) := by
    intro x hx
    apply le_antisymm ?_ (M.rk_mono le_sup_left)
    by_contra hlt
    push Not at hlt
    obtain ⟨hxI, hli', hM'⟩ := indep_insert_of_rk_lt M v hIind.2.1 hIind.2.2 hlt
    have hins_ind : (M.toMatroid v E₀).Indep (insert x I) :=
      (toMatroid_indep_iff M).mpr ⟨insert_subset hx.2 hIind.1, hli', hM'⟩
    have hins_sub : insert x I ⊆ X ∩ E₀ := insert_subset hx hI.subset
    have heq := hI.eq_of_subset_indep hins_ind (subset_insert x I) hins_sub
    exact hxI (heq ▸ mem_insert x I)
  have hspan_rk : M.rk (Submodule.span K (v '' (X ∩ E₀))) =
      M.rk (Submodule.span K (v '' I)) := by
    have hsup := rk_sup_span_eq_of_forall_mem M (Submodule.span K (v '' I)) (v '' (X ∩ E₀))
      (by rintro _ ⟨x, hx, rfl⟩; exact hI_max x hx)
    have hle : Submodule.span K (v '' I) ≤ Submodule.span K (v '' (X ∩ E₀)) :=
      Submodule.span_mono (Set.image_mono hI.subset)
    rwa [sup_eq_right.mpr hle] at hsup
  have : Fintype I := hIfin.fintype
  have hrange : Set.range (fun x : I ↦ v x) = v '' I := by
    ext y
    simp
  have hfin_I : Module.finrank K ↥(Submodule.span K (v '' I)) = I.ncard := by
    rw [← hrange, finrank_span_eq_card hIind.2.1, Set.ncard_eq_toFinset_card' I]
    exact (Set.toFinset_card I).symm
  have hrk_eq : (M.toMatroid v E₀).rk X = I.ncard := by
    rw [← Matroid.rk_inter_ground, toMatroid_ground]
    exact hI.rk_eq_ncard
  have hI_rk : M.rk (Submodule.span K (v '' I)) = Module.finrank K ↥(Submodule.span K (v '' I)) :=
    hIind.2.2
  rw [hrk_eq, ← hfin_I, ← hI_rk, hspan_rk]

/-- For a `K`-linear map `f : V →ₗ[K] W`, the classical matroid induced by `ofLinearMap f` along
`v : α → V` is the canonical vector matroid `Matroid.vectorMatroid K (f ∘ v) E₀`. -/
theorem ofLinearMap_toMatroid {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) {α : Type*} (v : α → V) (E₀ : Set α) :
    (ofLinearMap f).toMatroid v E₀ = Matroid.vectorMatroid K (f ∘ v) E₀ := by
  refine Matroid.ext_indep rfl fun I hIE ↦ ?_
  rw [toMatroid_ground] at hIE
  rw [toMatroid_indep_iff, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right hIE, and_iff_right hIE, ofLinearMap_isIndep_iff]
  have hmap_lc : ∀ l : α →₀ K,
      f (Finsupp.linearCombination K v l) = Finsupp.linearCombination K (f ∘ v) l := fun l ↦ by
    simp [Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
  constructor
  · rintro ⟨hli, hdisj⟩
    rw [linearIndepOn_iff] at hli ⊢
    intro l hl hsum
    have hfv : f (Finsupp.linearCombination K v l) = 0 := (hmap_lc l).trans hsum
    have hmem_span : Finsupp.linearCombination K v l ∈ Submodule.span K (v '' I) := by
      rw [Finsupp.mem_span_image_iff_linearCombination]
      exact ⟨l, hl, rfl⟩
    have hv0 : Finsupp.linearCombination K v l = 0 :=
      Submodule.disjoint_def.mp hdisj _ hmem_span hfv
    exact hli l hl hv0
  · intro hli_f
    refine ⟨?_, ?_⟩
    · rw [linearIndepOn_iff] at hli_f ⊢
      intro l hl hsum
      apply hli_f l hl
      rw [← hmap_lc, hsum, map_zero]
    · rw [Submodule.disjoint_def]
      intro x hx_span hx_ker
      rw [Finsupp.mem_span_image_iff_linearCombination] at hx_span
      rcases hx_span with ⟨l, hl, rfl⟩
      have hsum : Finsupp.linearCombination K (f ∘ v) l = 0 := (hmap_lc l).symm.trans hx_ker
      have hl0 : l = 0 := (linearIndepOn_iff.mp hli_f) l hl hsum
      simp [hl0]

private lemma toExtSubmodule_span_image (K : Type u) [Field K] {ι : Type*} {m : ℕ}
    {E : Type w} [Field E] [Algebra K E] (G : Matrix ι (Fin m) E)
    {α : Type*} (v : α → (Fin m → K)) (I : Set α) :
    toExtSubmodule K G (Submodule.span K (v '' I)) =
      Submodule.span E ((fun a ↦ toExtLinMap K G (v a)) '' I) := by
  apply le_antisymm
  · rw [toExtSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, haI, rfl⟩
      exact Submodule.subset_span ⟨a, haI, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [map_smul, Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · rw [toExtSubmodule_def, Submodule.span_le]
    rintro _ ⟨a, haI, rfl⟩
    exact Submodule.subset_span ⟨v a, Submodule.subset_span ⟨a, haI, rfl⟩, rfl⟩

/-- For a generator matrix `G : Matrix ι (Fin m) E` over a field extension `E / K`, the classical
matroid induced by `ofMatrix K G` along `v : α → (Fin m → K)` is the canonical `E`-vector matroid
`Matroid.vectorMatroid E (fun a ↦ toExtLinMap K G (v a)) E₀`. -/
theorem ofMatrix_toMatroid (K : Type u) [Field K] {ι : Type*} [Fintype ι] {m : ℕ}
    {E : Type w} [Field E] [Algebra K E] (G : Matrix ι (Fin m) E)
    {α : Type*} (v : α → (Fin m → K)) (E₀ : Set α) :
    (ofMatrix K G).toMatroid v E₀ =
      Matroid.vectorMatroid E (fun a ↦ toExtLinMap K G (v a)) E₀ := by
  classical
  let w : α → (ι → E) := fun a ↦ toExtLinMap K G (v a)
  refine Matroid.ext_indep rfl fun I hIE ↦ ?_
  rw [toMatroid_ground] at hIE
  rw [toMatroid_indep_iff, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right hIE, and_iff_right hIE]
  have hsub : toExtSubmodule K G (Submodule.span K (v '' I)) = Submodule.span E (w '' I) :=
    toExtSubmodule_span_image K G v I
  constructor
  · rintro ⟨hli, hM⟩
    have hIfin : I.Finite := finite_of_linearIndepOn hli
    have : Fintype I := hIfin.fintype
    have hrange_v : Set.range (fun x : I ↦ v x) = v '' I := by ext y; simp
    have hrange_w : Set.range (fun x : I ↦ w x) = w '' I := by ext y; simp
    have hfin_v : Module.finrank K ↥(Submodule.span K (v '' I)) = Fintype.card I := by
      rw [← hrange_v, finrank_span_eq_card hli]
    have hM_rk : (ofMatrix K G).rk (Submodule.span K (v '' I)) =
        Module.finrank K ↥(Submodule.span K (v '' I)) := hM
    have hfin_w : Module.finrank E ↥(Submodule.span E (Set.range fun x : I ↦ w x)) =
        Fintype.card I := by
      rw [hrange_w, ← hsub, ← ofMatrix_rk K G, hM_rk, hfin_v]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hfin_w.symm
  · intro hli_w
    have : Finite I := hli_w.finite
    have hIfin : I.Finite := Set.toFinite I
    have : Fintype I := hIfin.fintype
    have hli_v : LinearIndepOn K v I := by
      rw [LinearIndepOn, Fintype.linearIndependent_iff]
      intro c hc
      have hcE : ∑ x : I, algebraMap K E (c x) • w x = 0 := by
        have h0 : toExtLinMap K G (∑ x : I, c x • v x) = 0 := by rw [hc, map_zero]
        rw [map_sum] at h0
        have hterm : (∑ x : I, toExtLinMap K G (c x • v x)) =
            ∑ x : I, algebraMap K E (c x) • w x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_smul]
          ext i
          simp [Algebra.smul_def, w]
        exact hterm.symm.trans h0
      intro x
      exact (algebraMap K E).injective
        ((Fintype.linearIndependent_iff.mp hli_w (fun y ↦ algebraMap K E (c y)) hcE x).trans
          (map_zero (algebraMap K E)).symm)
    refine ⟨hli_v, ?_⟩
    have hrange_v : Set.range (fun x : I ↦ v x) = v '' I := by ext y; simp
    have hrange_w : Set.range (fun x : I ↦ w x) = w '' I := by ext y; simp
    rw [isIndep_def, ofMatrix_rk, hsub, ← hrange_v, ← hrange_w,
      finrank_span_eq_card hli_w, finrank_span_eq_card hli_v]

/-- On the standard coordinate basis `Pi.basisFun K (Fin m)`, the classical matroid induced by
`ofMatrix K G` is the column vector matroid `Matroid.vectorMatroid E G.col Set.univ`. -/
theorem ofMatrix_toMatroid_basisFun (K : Type u) [Field K] {ι : Type*} [Fintype ι] {m : ℕ}
    {E : Type w} [Field E] [Algebra K E] (G : Matrix ι (Fin m) E) :
    (ofMatrix K G).toMatroid (Pi.basisFun K (Fin m)) Set.univ =
      Matroid.vectorMatroid E G.col Set.univ := by
  rw [ofMatrix_toMatroid]
  refine Matroid.vectorMatroid_congr fun j _ ↦ ?_
  ext i
  simp [toExtLinMap_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]

/-- **Representability bridge to `Matroid.IsRepresentableOver`**: if a `q`-matroid `M` on `V` is
representable over an extension field `E / K` (`QMatroid.IsRepresentableOver E M`), then every
classical matroid `M.toMatroid v E₀` induced by `M` along a vector family `v : α → V` is linearly
representable over `E` in the canonical sense of `PaperLib.Combinatorics.Matroid.Representable`
(`Matroid.IsRepresentableOver E (M.toMatroid v E₀)`). -/
theorem IsRepresentableOver.toMatroid_isRepresentableOver
    {K : Type u} {V : Type v} {E : Type w} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Field E] [Algebra K E] {M : QMatroid K V} (hM : M.IsRepresentableOver E)
    {α : Type*} (v : α → V) (E₀ : Set α) :
    (M.toMatroid v E₀).IsRepresentableOver E := by
  obtain ⟨m, b, ι, hfin, G, hG⟩ := hM
  have hmat_eq : M.toMatroid v E₀ = (ofMatrix K G).toMatroid (b.equivFun ∘ v) E₀ := by
    refine Matroid.ext_indep rfl fun I hIE ↦ ?_
    rw [toMatroid_ground] at hIE
    rw [toMatroid_indep_iff, toMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
    have hli_iff : LinearIndepOn K v I ↔ LinearIndepOn K (b.equivFun ∘ v) I := by
      have hcomp : (fun x : I ↦ (b.equivFun ∘ v) x) = b.equivFun.toLinearMap ∘ fun x : I ↦ v x :=
        rfl
      rw [LinearIndepOn, LinearIndepOn, hcomp,
        LinearMap.linearIndependent_iff b.equivFun.toLinearMap
          (LinearMap.ker_eq_bot.mpr b.equivFun.injective)]
    have hmap : (Submodule.span K (v '' I)).map b.equivFun.toLinearMap =
        Submodule.span K ((b.equivFun ∘ v) '' I) := by
      rw [Submodule.map_span, Set.image_comp]
      rfl
    have hfin_eq : Module.finrank K ↥(Submodule.span K (v '' I)) =
        Module.finrank K ↥(Submodule.span K ((b.equivFun ∘ v) '' I)) := by
      rw [← hmap]
      exact (Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective _).finrank_eq
    have hind_iff : M.IsIndep (Submodule.span K (v '' I)) ↔
        (ofMatrix K G).IsIndep (Submodule.span K ((b.equivFun ∘ v) '' I)) := by
      rw [isIndep_def, isIndep_def, hG, hmap, hfin_eq]
    exact and_congr hli_iff hind_iff
  rw [hmat_eq, ofMatrix_toMatroid]
  exact Matroid.vectorMatroid_isRepresentableOver E _ E₀

/-- If a `q`-matroid `M` on `V` is representable (`QMatroid.IsRepresentable M`), then there exists
an extension field `E / K` over which every induced classical matroid `M.toMatroid v E₀` is
linearly representable (`Matroid.IsRepresentableOver E (M.toMatroid v E₀)`). -/
theorem IsRepresentable.exists_toMatroid_isRepresentableOver
    {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {M : QMatroid K V} (hM : M.IsRepresentable)
    {α : Type*} (v : α → V) (E₀ : Set α) :
    ∃ (E : Type (max u v)) (_ : Field E) (_ : Algebra K E),
      (M.toMatroid v E₀).IsRepresentableOver E := by
  obtain ⟨E, hF, hA, hrep⟩ := hM
  exact ⟨E, hF, hA, hrep.toMatroid_isRepresentableOver v E₀⟩

end ClassicalMatroidBridge

end QMatroid

end Matroid
