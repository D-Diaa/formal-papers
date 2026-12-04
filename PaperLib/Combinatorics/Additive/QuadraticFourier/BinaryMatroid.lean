module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-!
# Binary-Matroid Hyperplanes, Minimal Row-Space Vectors, and Matrix Averages

Develops generalized hypercube averages $\mathbb{E}_A(f)$ associated with binary matrices
$A \in \mathrm{Mat}_{t \times T}(\mathbb{F}_2)$, row-space submatrix reduction, and binary-matroid
duality between minimal nonzero row-space vectors and column hyperplanes:

1. **Generalized matrix averages**: `PaperLib.QuadraticFourier.f2MatrixAvg`, invariance under
   invertible left row operations $\mathrm{GL}_t(\mathbb{F}_2)$ and column permutations, and
   row-basis submatrix reduction preserving $\mathbb{E}_A(f)$ and the row space.
2. **Binary matroid duality**: column-spanning sets `PaperLib.QuadraticFourier.IsColSpanning`,
   column hyperplanes `PaperLib.QuadraticFourier.IsColHyperplane`, and minimal nonzero row-space
   vectors `PaperLib.QuadraticFourier.IsMinimalRowVec`, proving that $v$ is minimal nonzero in
   $\mathrm{rowSpace}(A)$ iff $(\mathrm{supp}\,v)^{\mathrm{c}}$ is a column hyperplane of $A$, and
   that $\mathrm{rowSpace}(A)$ is spanned by its minimal nonzero vectors.

## Main definitions

* `PaperLib.QuadraticFourier.f2MatrixAvg`: generalized binary-matrix average $\mathbb{E}_A(f)$.
* `PaperLib.QuadraticFourier.rowSpace`, `PaperLib.QuadraticFourier.HasFullRowRank`: the
  $\mathbb{F}_2$-row space of $A$ and the full-row-rank predicate.
* `PaperLib.QuadraticFourier.vecSupport`, `PaperLib.QuadraticFourier.IsMinimalRowVec`: binary
  vector support and minimal nonzero row-space vectors.
* `PaperLib.QuadraticFourier.IsColSpanning`, `PaperLib.QuadraticFourier.IsColHyperplane`:
  column-spanning subsets and column hyperplanes of $A$.

## Main results

* `PaperLib.QuadraticFourier.f2MatrixAvg_eq_filter`,
  `PaperLib.QuadraticFourier.f2MatrixAvg_submatrix_col_equiv`,
  `PaperLib.QuadraticFourier.f2MatrixAvg_units_mul`: subset-sum representation, column-permutation
  invariance, and left $\mathrm{GL}_t(\mathbb{F}_2)$-invariance of $\mathbb{E}_A(f)$.
* `PaperLib.QuadraticFourier.exists_submatrix_hasFullRowRank_f2MatrixAvg_eq`: row-basis submatrix
  reduction preserving `rowSpace` and `f2MatrixAvg`.
* `PaperLib.QuadraticFourier.isMinimalRowVec_iff_compl_isColHyperplane`: binary-matroid duality
  between minimal nonzero row-space vectors and column hyperplanes.
* `PaperLib.QuadraticFourier.rowSpace_eq_span_minimalRowVec`: spanning of $\mathrm{rowSpace}(A)$ by
  minimal nonzero row-space vectors.

## References

* A. Samorodnitsky, *Low-degree tests at large distances*, Proceedings of the 39th Annual ACM
  Symposium on Theory of Computing (STOC 2007), 506–515. DOI: 10.1145/1250790.1250864.
* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011.
  DOI: 10.1093/acprof:oso/9780198566946.001.0001.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.QuadraticFourier

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma f2Vec_add_self {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

/-! ### 1. Generalized Binary-Matrix Averages and Row/Column Symmetries -/

/-- Generalized average $\mathbb{E}_A(f) = \mathbb{E}_{y_1, \dots, y_t \in \mathbb{F}_2^n}
\prod_{j=1}^T f(\sum_{i=1}^t A_{ij} y_i)$ associated with a binary matrix
$A \in \mathrm{Mat}_{t \times T}(\mathrm{ZMod}\,2)$. -/
@[expose] noncomputable def f2MatrixAvg {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  𝔼 y : Fin t → Fin n → ZMod 2, ∏ j : Fin T, f (∑ i : Fin t, A i j • y i)

/-- Definitional unfolding of `PaperLib.QuadraticFourier.f2MatrixAvg`. -/
lemma f2MatrixAvg_def {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg A f =
      𝔼 y : Fin t → Fin n → ZMod 2, ∏ j : Fin T, f (∑ i : Fin t, A i j • y i) := rfl

/-- Combinatorial subset-sum representation of `f2MatrixAvg`:
$\sum_i A_{ij} y_i = \sum_{i : A_{ij} = 1} y_i$. -/
theorem f2MatrixAvg_eq_filter {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg A f =
      𝔼 y : Fin t → Fin n → ZMod 2,
        ∏ j : Fin T, f (∑ i ∈ Finset.univ.filter (fun i ↦ A i j = 1), y i) := by
  dsimp [f2MatrixAvg]
  refine Finset.expect_congr rfl fun y _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (A i j) with h | h <;> simp [h]

/-- Reindexing the columns of $A$ by any permutation $\sigma$ leaves `f2MatrixAvg A f`
unchanged. -/
theorem f2MatrixAvg_submatrix_col_equiv {t T T' n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (σ : Fin T' ≃ Fin T) (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg (A.submatrix id σ) f = f2MatrixAvg A f := by
  dsimp [f2MatrixAvg]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- **Left $\mathrm{GL}_t(\mathbb{F}_2)$-Invariance**: multiplying $A$ on the left by an invertible
$t \times t$ matrix $P$ preserves `f2MatrixAvg`. -/
theorem f2MatrixAvg_units_mul {t T n : ℕ} (P : (Matrix (Fin t) (Fin t) (ZMod 2))ˣ)
    (A : Matrix (Fin t) (Fin T) (ZMod 2)) (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg ((P : Matrix (Fin t) (Fin t) (ZMod 2)) * A) f = f2MatrixAvg A f := by
  let Pmat : Matrix (Fin t) (Fin t) (ZMod 2) := P.val
  let Qmat : Matrix (Fin t) (Fin t) (ZMod 2) := P⁻¹.val
  have hPQ : Pmat * Qmat = 1 := P.val_inv
  have hQP : Qmat * Pmat = 1 := P.inv_val
  let eqv : (Fin t → Fin n → ZMod 2) ≃ (Fin t → Fin n → ZMod 2) :=
    { toFun := fun y k ↦ ∑ i : Fin t, Pmat i k • y i
      invFun := fun z i ↦ ∑ k : Fin t, Qmat k i • z k
      left_inv := fun y ↦ by
        ext i m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        have hswap : (∑ k : Fin t, ∑ i' : Fin t, Qmat k i * (Pmat i' k * y i' m)) =
            ∑ i' : Fin t, (∑ k : Fin t, Pmat i' k * Qmat k i) * y i' m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hswap]
        have hentry : ∀ i' : Fin t,
            (∑ k : Fin t, Pmat i' k * Qmat k i) = (1 : Matrix _ _ _) i' i :=
          fun i' ↦ by rw [← hPQ]; rfl
        simp_rw [hentry, Matrix.one_apply]
        simp
      right_inv := fun z ↦ by
        ext k m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        have hswap : (∑ i : Fin t, ∑ k' : Fin t, Pmat i k * (Qmat k' i * z k' m)) =
            ∑ k' : Fin t, (∑ i : Fin t, Qmat k' i * Pmat i k) * z k' m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hswap]
        have hentry : ∀ k' : Fin t,
            (∑ i : Fin t, Qmat k' i * Pmat i k) = (1 : Matrix _ _ _) k' k :=
          fun k' ↦ by rw [← hQP]; rfl
        simp_rw [hentry, Matrix.one_apply]
        simp }
  dsimp [f2MatrixAvg]
  refine Fintype.expect_equiv eqv _ _ fun y ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  ext m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, eqv, Equiv.coe_fn_mk,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### 2. Row Space, Binary-Matroid Hyperplanes, and Minimal Row-Space Vectors -/

/-- The row space of $A \in \mathrm{Mat}_{t \times T}(\mathbb{F}_2)$ inside $\mathbb{F}_2^T$. -/
@[expose] def rowSpace {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) :
    Submodule (ZMod 2) (Fin T → ZMod 2) :=
  LinearMap.range (Matrix.vecMulLinear A)

/-- Membership in `rowSpace A`:
$v \in \mathrm{rowSpace}(A) \iff \exists c,\, c^{\mathrm{T}} A = v$. -/
lemma mem_rowSpace_iff {t T : ℕ} {A : Matrix (Fin t) (Fin T) (ZMod 2)} {v : Fin T → ZMod 2} :
    v ∈ rowSpace A ↔ ∃ c : Fin t → ZMod 2, A.vecMul c = v := Iff.rfl

/-- Full row rank predicate: `c ↦ A.vecMul c` is injective (rows of $A$ are linearly
independent). -/
@[expose] def HasFullRowRank {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) : Prop :=
  Function.Injective (Matrix.vecMulLinear A)

/-- Support `{j | v j ≠ 0}` of a binary vector $v \in \mathbb{F}_2^T$. -/
@[expose] def vecSupport {T : ℕ} (v : Fin T → ZMod 2) : Finset (Fin T) :=
  Finset.univ.filter fun j ↦ v j ≠ 0

@[simp]
lemma mem_vecSupport_iff {T : ℕ} {v : Fin T → ZMod 2} {j : Fin T} :
    j ∈ vecSupport v ↔ v j ≠ 0 := by simp [vecSupport]

lemma mem_vecSupport_iff_eq_one {T : ℕ} {v : Fin T → ZMod 2} {j : Fin T} :
    j ∈ vecSupport v ↔ v j = 1 := by
  rw [mem_vecSupport_iff]
  rcases zmod2_eq_zero_or_one (v j) with h | h <;> simp [h]

/-- Vectors in `Fin T → ZMod 2` are uniquely determined by their support `vecSupport`. -/
lemma eq_of_vecSupport_eq {T : ℕ} {v w : Fin T → ZMod 2} (h : vecSupport v = vecSupport w) :
    v = w := by
  ext j
  have hj := Finset.ext_iff.mp h j
  rw [mem_vecSupport_iff_eq_one, mem_vecSupport_iff_eq_one] at hj
  rcases zmod2_eq_zero_or_one (v j) with hv0 | hv1 <;>
    rcases zmod2_eq_zero_or_one (w j) with hw0 | hw1
  · rw [hv0, hw0]
  · exfalso; exact absurd (hj.mpr hw1) (by rw [hv0]; decide)
  · exfalso; exact absurd (hj.mp hv1) (by rw [hw0]; decide)
  · rw [hv1, hw1]

/-- The support of the zero binary vector is empty. -/
@[simp]
lemma vecSupport_zero {T : ℕ} : vecSupport (0 : Fin T → ZMod 2) = ∅ := by
  simp [vecSupport]

@[simp]
lemma vecSupport_eq_empty_iff {T : ℕ} {v : Fin T → ZMod 2} :
    vecSupport v = ∅ ↔ v = 0 := by
  constructor
  · intro h
    exact eq_of_vecSupport_eq (h.trans vecSupport_zero.symm)
  · rintro rfl; exact vecSupport_zero

/-- Over `ZMod 2`, when `vecSupport w ⊆ vecSupport v`, the support of `v + w` equals the set
difference `vecSupport v \ vecSupport w`. -/
lemma vecSupport_add_of_subset {T : ℕ} {v w : Fin T → ZMod 2}
    (hsub : vecSupport w ⊆ vecSupport v) :
    vecSupport (v + w) = vecSupport v \ vecSupport w := by
  ext j
  simp only [Finset.mem_sdiff, mem_vecSupport_iff_eq_one, Pi.add_apply]
  constructor
  · intro hsum
    rcases zmod2_eq_zero_or_one (v j) with hv0 | hv1
    · rw [hv0, zero_add] at hsum
      exact absurd (hsub (mem_vecSupport_iff_eq_one.mpr hsum))
        (by rw [mem_vecSupport_iff_eq_one, hv0]; decide)
    · rcases zmod2_eq_zero_or_one (w j) with hw0 | hw1
      · exact ⟨hv1, by rw [hw0]; decide⟩
      · rw [hv1, hw1] at hsum; exact absurd hsum (by decide)
  · rintro ⟨hv1, hwn1⟩
    rcases zmod2_eq_zero_or_one (w j) with hw0 | hw1
    · rw [hv1, hw0, add_zero]
    · exact absurd hw1 hwn1

/-- Minimal nonzero row-space vector predicate: $v \in \mathrm{rowSpace}(A) \setminus \{0\}$ and no
nonzero $w \in \mathrm{rowSpace}(A)$ has support strictly contained in $\mathrm{supp}(v)$. -/
@[expose] def IsMinimalRowVec {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (v : Fin T → ZMod 2) : Prop :=
  v ∈ rowSpace A ∧ v ≠ 0 ∧
    ∀ w ∈ rowSpace A, w ≠ 0 → ¬ (vecSupport w ⊂ vecSupport v)

/-- Column-spanning predicate: the columns of $A$ indexed by $S \subseteq \mathrm{Fin}\,T$ span
$\mathbb{F}_2^t$. -/
@[expose] def IsColSpanning {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) (S : Finset (Fin T)) :
    Prop :=
  Submodule.span (ZMod 2) ((fun j i ↦ A i j) '' (S : Set (Fin T))) = ⊤

/-- Column hyperplane predicate: $H \subseteq \mathrm{Fin}\,T$ is a maximal non-spanning subset of
column indices of $A$. -/
@[expose] def IsColHyperplane {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) (H : Finset (Fin T)) :
    Prop :=
  ¬ IsColSpanning A H ∧ ∀ S : Finset (Fin T), H ⊂ S → IsColSpanning A S

private lemma not_isColSpanning_iff {t T : ℕ} {A : Matrix (Fin t) (Fin T) (ZMod 2)}
    (hfull : HasFullRowRank A) (S : Finset (Fin T)) :
    ¬ IsColSpanning A S ↔
      ∃ v ∈ rowSpace A, v ≠ 0 ∧ S ⊆ (vecSupport v)ᶜ := by
  let W : Submodule (ZMod 2) (Fin t → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun j i ↦ A i j) '' (S : Set (Fin T)))
  constructor
  · intro hnot
    have hne_top : W ≠ ⊤ := hnot
    have hex_out : ∃ z : Fin t → ZMod 2, z ∉ W := by
      by_contra hall
      apply hne_top
      rw [Submodule.eq_top_iff']
      intro z; by_contra hz; exact hall ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hex_out
    obtain ⟨Q, hQ⟩ := W.exists_isCompl
    let πQ : (Fin t → ZMod 2) →ₗ[ZMod 2] Q :=
      (LinearMap.snd (ZMod 2) W Q).comp (W.prodEquivOfIsCompl Q hQ).symm.toLinearMap
    have hπQ_W : ∀ u ∈ W, πQ u = 0 := by
      intro u hu
      have hpair : (W.prodEquivOfIsCompl Q hQ) (⟨u, hu⟩, 0) = u := by simp
      have h1 := LinearEquiv.symm_apply_apply (W.prodEquivOfIsCompl Q hQ) (⟨u, hu⟩, 0)
      rw [hpair] at h1
      exact congrArg Prod.snd h1
    have hπQ_z : πQ z ≠ 0 := by
      intro h0
      let p := (W.prodEquivOfIsCompl Q hQ).symm z
      have hp2 : p.2 = 0 := h0
      have hz_eq : z = (W.prodEquivOfIsCompl Q hQ) (p.1, 0) := by
        have h1 : (p.1, (0 : Q)) = p := by ext <;> simp [hp2]
        rw [h1, LinearEquiv.apply_symm_apply]
      have hz_mem : z ∈ W := by rw [hz_eq]; simp [p.1.2]
      exact hz hz_mem
    have hval_ne : ((πQ z : Q) : Fin t → ZMod 2) ≠ 0 := fun h ↦ hπQ_z (Subtype.ext h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hval_ne
    let φ : (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u ↦ ((πQ u : Q) : Fin t → ZMod 2) i₀
        map_add' := fun u₁ u₂ ↦ by simp
        map_smul' := fun r u ↦ by simp }
    let c : Fin t → ZMod 2 := fun i ↦ φ (Pi.single i 1)
    have hφ_dot : ∀ u : Fin t → ZMod 2, dotProduct c u = φ u := by
      intro u
      have hexp : u = ∑ i : Fin t, u i • Pi.single i 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum]
      dsimp [dotProduct, c]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h0 : φ z = 0 := by rw [← hφ_dot z, hc0, zero_dotProduct]
      exact hi₀ h0
    let v : Fin T → ZMod 2 := A.vecMul c
    have hv_ne : v ≠ 0 := fun hv0 ↦ hc_ne (hfull (by simpa [v] using hv0))
    refine ⟨v, ⟨c, rfl⟩, hv_ne, ?_⟩
    intro j hjS
    rw [Finset.mem_compl, mem_vecSupport_iff, not_not]
    have hcolW : (fun i ↦ A i j) ∈ W :=
      Submodule.subset_span ⟨j, Finset.mem_coe.mpr hjS, rfl⟩
    have hvj : v j = dotProduct c (fun i ↦ A i j) := rfl
    rw [hvj, hφ_dot]
    dsimp [φ]
    rw [hπQ_W _ hcolW]
    rfl
  · rintro ⟨v, ⟨c, rfl⟩, hv_ne, hsub⟩ hspan
    have hc_ne : c ≠ 0 := fun hc0 ↦ hv_ne (by simp [hc0])
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    let Lc : (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u ↦ dotProduct c u
        map_add' := fun u₁ u₂ ↦ dotProduct_add c u₁ u₂
        map_smul' := fun r u ↦ by simp [dotProduct_smul] }
    have hker : W ≤ LinearMap.ker Lc := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hjS, rfl⟩
      have hjc := hsub (Finset.mem_coe.mp hjS)
      rw [Finset.mem_compl, mem_vecSupport_iff, not_not] at hjc
      exact hjc
    have he_mem : Pi.single i₀ (1 : ZMod 2) ∈ W := by dsimp [W]; rw [hspan]; trivial
    have h0 : Lc (Pi.single i₀ 1) = 0 := hker he_mem
    have h1 : Lc (Pi.single i₀ 1) = c i₀ := by simp [Lc]
    exact hi₀ (h1.symm.trans h0)

/-- **Binary-Matroid Hyperplane Duality**: when $A$ has full row rank, $v \in \mathbb{F}_2^T$
is a minimal nonzero vector in `rowSpace A` if and only if $(\mathrm{supp}\,v)^{\mathrm{c}}$ is a
column hyperplane of $A$. -/
theorem isMinimalRowVec_iff_compl_isColHyperplane {t T : ℕ}
    {A : Matrix (Fin t) (Fin T) (ZMod 2)} (hfull : HasFullRowRank A) (v : Fin T → ZMod 2) :
    IsMinimalRowVec A v ↔ IsColHyperplane A (vecSupport v)ᶜ := by
  constructor
  · rintro ⟨hv_mem, hv_ne, hv_min⟩
    refine ⟨(not_isColSpanning_iff hfull _).mpr ⟨v, hv_mem, hv_ne, Finset.Subset.refl _⟩, ?_⟩
    intro S hS_ssub
    by_contra hnot
    rcases (not_isColSpanning_iff hfull S).mp hnot with ⟨w, hw_mem, hw_ne, hw_sub⟩
    have hssub_w : vecSupport w ⊂ vecSupport v := by
      have hsub1 : (vecSupport v)ᶜ ⊂ (vecSupport w)ᶜ := lt_of_lt_of_le hS_ssub hw_sub
      rw [Finset.compl_ssubset_compl] at hsub1
      exact hsub1
    exact hv_min w hw_mem hw_ne hssub_w
  · rintro ⟨hnot_span, hmax⟩
    rcases (not_isColSpanning_iff hfull (vecSupport v)ᶜ).mp hnot_span with
      ⟨w, hw_mem, hw_ne, hw_sub⟩
    have hw_not_span : ¬ IsColSpanning A (vecSupport w)ᶜ :=
      (not_isColSpanning_iff hfull _).mpr ⟨w, hw_mem, hw_ne, Finset.Subset.refl _⟩
    have hcompl_eq : (vecSupport v)ᶜ = (vecSupport w)ᶜ := by
      rcases eq_or_lt_of_le hw_sub with heq | hlt
      · exact heq
      · exact absurd (hmax _ hlt) hw_not_span
    have hsupp_eq : vecSupport v = vecSupport w := by
      simpa using congrArg Compl.compl hcompl_eq
    have hvw : v = w := eq_of_vecSupport_eq hsupp_eq
    subst hvw
    refine ⟨hw_mem, hw_ne, ?_⟩
    intro u hu_mem hu_ne hssub
    have hcompl_lt : (vecSupport v)ᶜ ⊂ (vecSupport u)ᶜ :=
      Finset.compl_ssubset_compl.mpr hssub
    have hu_span : IsColSpanning A (vecSupport u)ᶜ := hmax _ hcompl_lt
    exact (not_isColSpanning_iff hfull _).mpr ⟨u, hu_mem, hu_ne, Finset.Subset.refl _⟩ hu_span

/-- **Spanning by Minimal Row-Space Vectors**: the row space of any binary matrix $A$ equals the
`ZMod 2`-span of its minimal nonzero row-space vectors. -/
theorem rowSpace_eq_span_minimalRowVec {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) :
    Submodule.span (ZMod 2) {v : Fin T → ZMod 2 | IsMinimalRowVec A v} = rowSpace A := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    exact hv.1
  · have hind : ∀ s : ℕ, ∀ v ∈ rowSpace A, #(vecSupport v) ≤ s →
        v ∈ Submodule.span (ZMod 2) {u : Fin T → ZMod 2 | IsMinimalRowVec A u} := by
      intro s
      induction s with
      | zero =>
        intro v _ hcard
        have hv0 : v = 0 := vecSupport_eq_empty_iff.mp (Finset.card_eq_zero.mp (by omega))
        rw [hv0]; exact Submodule.zero_mem _
      | succ s ih =>
        intro v hv_mem hcard
        by_cases hv0 : v = 0
        · rw [hv0]; exact Submodule.zero_mem _
        by_cases hmin : IsMinimalRowVec A v
        · exact Submodule.subset_span hmin
        · have hex_w : ∃ w ∈ rowSpace A, w ≠ 0 ∧ vecSupport w ⊂ vecSupport v := by
            by_contra hall
            apply hmin
            refine ⟨hv_mem, hv0, fun w hw_mem hw_ne hssub ↦ hall ⟨w, hw_mem, hw_ne, hssub⟩⟩
          obtain ⟨w, hw_mem, hw_ne, hssub⟩ := hex_w
          have hw_card : #(vecSupport w) < #(vecSupport v) := Finset.card_lt_card hssub
          have hvw_supp : vecSupport (v + w) = vecSupport v \ vecSupport w :=
            vecSupport_add_of_subset hssub.subset
          have hw_pos : 0 < #(vecSupport w) :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
              (mt vecSupport_eq_empty_iff.mp hw_ne))
          have hvw_card : #(vecSupport (v + w)) ≤ s := by
            rw [hvw_supp, Finset.card_sdiff_of_subset hssub.subset]
            omega
          have hw_span := ih w hw_mem (by omega)
          have hvw_span := ih (v + w) ((rowSpace A).add_mem hv_mem hw_mem) hvw_card
          have hv_eq : v = w + (v + w) := by
            calc v = (w + w) + v := by rw [f2Vec_add_self, zero_add]
              _ = w + (v + w) := by abel
          rw [hv_eq]
          exact Submodule.add_mem _ hw_span hvw_span
    intro v hv
    exact hind #(vecSupport v) v hv le_rfl

/-! ### 3. Row-Basis Reduction and Minimal-Vector Cauchy–Schwarz Doubling -/

private lemma f2MatrixAvg_submatrix_of_rowSpace_eq {t T : ℕ}
    (A : Matrix (Fin t) (Fin T) (ZMod 2)) (I : Finset (Fin t))
    (eI : Fin #I ≃ I)
    (hrow_eq : rowSpace (A.submatrix (fun a ↦ (eI a).1) id) = rowSpace A)
    {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg (A.submatrix (fun a ↦ (eI a).1) id) f = f2MatrixAvg A f := by
  classical
  let r := #I
  let ι : Fin r ↪ Fin t := ⟨fun a ↦ (eI a).1, fun a₁ a₂ h ↦ eI.injective (Subtype.ext h)⟩
  let A_I : Matrix (Fin r) (Fin T) (ZMod 2) := A.submatrix ι id
  -- Express every outside row `k ∈ Iᶜ` as a linear combination `C k` of rows in `I`.
  let J : Finset (Fin t) := Iᶜ
  let q := #J
  let eJ : Fin q ≃ J := J.equivFin.symm
  let κ : Fin q ↪ Fin t :=
    ⟨fun b ↦ (eJ b).1, fun b₁ b₂ h ↦ eJ.injective (Subtype.ext h)⟩
  have hrow_J : ∀ b : Fin q, ∃ cb : Fin r → ZMod 2,
      A_I.vecMul cb = fun j ↦ A (κ b) j := by
    intro b
    have hmem : (fun j ↦ A (κ b) j) ∈ rowSpace A :=
      ⟨Pi.single (κ b) 1, by ext j; simp [Matrix.vecMul]⟩
    rwa [← hrow_eq] at hmem
  let C : Fin q → Fin r → ZMod 2 := fun b ↦ Classical.choose (hrow_J b)
  have hC_spec : ∀ (b : Fin q) (j : Fin T),
      ∑ a : Fin r, C b a * A (ι a) j = A (κ b) j := fun b j ↦
    congrFun (Classical.choose_spec (hrow_J b)) j
  -- Bijection `(Fin r → _) × (Fin q → _) ≃ (Fin t → _)`:
  let sumIdx : Fin r ⊕ Fin q ≃ Fin t :=
    { toFun := Sum.elim (fun a ↦ ι a) (fun b ↦ κ b)
      invFun := fun i ↦ if hi : i ∈ I then Sum.inl (eI.symm ⟨i, hi⟩)
        else Sum.inr (eJ.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      left_inv := fun s ↦ by
        have hι_val : ∀ a, ι a = (eI a).1 := fun _ ↦ rfl
        have hκ_val : ∀ b, κ b = (eJ b).1 := fun _ ↦ rfl
        rcases s with a | b
        · have ha : (eI a).1 ∈ I := (eI a).2
          simp only [Sum.elim_inl, hι_val, ha, ↓reduceDIte]
          exact congrArg Sum.inl (eI.symm_apply_apply a)
        · have hb : (eJ b).1 ∉ I := Finset.mem_compl.mp (eJ b).2
          simp only [Sum.elim_inr, hκ_val, hb, ↓reduceDIte]
          exact congrArg Sum.inr (eJ.symm_apply_apply b)
      right_inv := fun i ↦ by
        have hι_val : ∀ a, ι a = (eI a).1 := fun _ ↦ rfl
        have hκ_val : ∀ b, κ b = (eJ b).1 := fun _ ↦ rfl
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte, Sum.elim_inl, hι_val]
          exact congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)
        · simp only [hi, ↓reduceDIte, Sum.elim_inr, hκ_val]
          exact congrArg Subtype.val (eJ.apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩) }
  let prodEquiv : ((Fin r → Fin n → ZMod 2) × (Fin q → Fin n → ZMod 2)) ≃
      (Fin t → Fin n → ZMod 2) :=
    { toFun := fun p i ↦ Sum.elim p.1 p.2 (sumIdx.symm i)
      invFun := fun y ↦ (fun a ↦ y (ι a), fun b ↦ y (κ b))
      left_inv := fun ⟨yI, yJ⟩ ↦ by
        ext a m
        · dsimp only
          have h1 : sumIdx (Sum.inl a) = ι a := rfl
          rw [← h1, sumIdx.symm_apply_apply]; rfl
        · dsimp only
          have h2 : sumIdx (Sum.inr a) = κ a := rfl
          rw [← h2, sumIdx.symm_apply_apply]; rfl
      right_inv := fun y ↦ by
        ext i m
        dsimp only
        rcases h : sumIdx.symm i with a | b
        · have hi : i = ι a := by
            simpa [sumIdx] using (sumIdx.apply_symm_apply i).symm.trans (congrArg sumIdx h)
          rw [hi]; rfl
        · have hi : i = κ b := by
            simpa [sumIdx] using (sumIdx.apply_symm_apply i).symm.trans (congrArg sumIdx h)
          rw [hi]; rfl }
  rw [f2MatrixAvg_def, f2MatrixAvg_def]
  rw [← Fintype.expect_equiv prodEquiv
    (fun p ↦ ∏ j : Fin T, f (∑ i : Fin t, A i j • prodEquiv p i))
    (fun y ↦ ∏ j : Fin T, f (∑ i : Fin t, A i j • y i)) (fun _ ↦ rfl)]
  -- Swap to `𝔼 yJ, 𝔼 yI` and translate `yI`:
  have hinner : ∀ yJ : Fin q → Fin n → ZMod 2,
      (𝔼 yI : Fin r → Fin n → ZMod 2,
        ∏ j : Fin T, f (∑ i : Fin t, A i j • prodEquiv (yI, yJ) i)) =
      𝔼 yI : Fin r → Fin n → ZMod 2,
        ∏ j : Fin T, f (∑ a : Fin r, A_I a j • yI a) := by
    intro yJ
    let shift : Fin r → Fin n → ZMod 2 := fun a ↦ ∑ b : Fin q, C b a • yJ b
    have hsum_split : ∀ (yI : Fin r → Fin n → ZMod 2) (j : Fin T),
        (∑ i : Fin t, A i j • prodEquiv (yI, yJ) i) =
          ∑ a : Fin r, A_I a j • (yI + shift) a := by
      intro yI j
      rw [← Fintype.sum_equiv sumIdx _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have hl : ∀ a : Fin r, prodEquiv (yI, yJ) (sumIdx (Sum.inl a)) = yI a := by
        intro a; dsimp [prodEquiv]; rw [sumIdx.symm_apply_apply]; rfl
      have hr : ∀ b : Fin q, prodEquiv (yI, yJ) (sumIdx (Sum.inr b)) = yJ b := by
        intro b; dsimp [prodEquiv]; rw [sumIdx.symm_apply_apply]; rfl
      simp_rw [hl, hr]
      dsimp [sumIdx, A_I, shift]
      ext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hrew : (∑ b : Fin q, A (κ b) j * yJ b m) =
          ∑ a : Fin r, A (ι a) j * ∑ b : Fin q, C b a * yJ b m := by
        simp_rw [← hC_spec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hrew, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hsum_split]
    exact Fintype.expect_equiv (Equiv.addRight shift) _ _ fun _ ↦ rfl
  have hprod_expect :
      (𝔼 p : (Fin r → Fin n → ZMod 2) × (Fin q → Fin n → ZMod 2),
        ∏ j : Fin T, f (∑ i : Fin t, A i j • prodEquiv p i)) =
      𝔼 yJ : Fin q → Fin n → ZMod 2, 𝔼 yI : Fin r → Fin n → ZMod 2,
        ∏ j : Fin T, f (∑ i : Fin t, A i j • prodEquiv (yI, yJ) i) := by
    simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← Finset.sum_div, div_div]
  rw [hprod_expect]
  simp_rw [hinner]
  simp only [Finset.expect_const Finset.univ_nonempty]
  rfl


/-- **Row-Basis Submatrix Reduction**: for any binary matrix $A \in \mathrm{Mat}_{t \times T}
(\mathbb{F}_2)$, there exists a subset of row indices $\iota : \mathrm{Fin}\,r \hookrightarrow
\mathrm{Fin}\,t$ such that $A_\iota$ has full row rank $r$, $\mathrm{rowSpace}(A_\iota) =
\mathrm{rowSpace}(A)$, and $\mathbb{E}_{A_\iota}(f) = \mathbb{E}_A(f)$ for every $f$. -/
theorem exists_submatrix_hasFullRowRank_f2MatrixAvg_eq {t T : ℕ}
    (A : Matrix (Fin t) (Fin T) (ZMod 2)) :
    ∃ (r : ℕ) (ι : Fin r ↪ Fin t),
      HasFullRowRank (A.submatrix ι id) ∧
      rowSpace (A.submatrix ι id) = rowSpace A ∧
      ∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℝ),
        f2MatrixAvg (A.submatrix ι id) f = f2MatrixAvg A f := by
  classical
  let rowFn : Fin t → (Fin T → ZMod 2) := fun i j ↦ A i j
  obtain ⟨B, hB_sub, hB_span, hB_lin⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range rowFn)
  let idx : B → Fin t := fun b ↦ (hB_sub b.2).choose
  have hidx_spec : ∀ b : B, rowFn (idx b) = b.1 := fun b ↦ (hB_sub b.2).choose_spec
  have hidx_inj : Function.Injective idx := fun b₁ b₂ h ↦
    Subtype.ext (by rw [← hidx_spec b₁, ← hidx_spec b₂, h])
  let S_set : Set (Fin t) := Set.range idx
  have himg_eq : rowFn '' S_set = B := by
    ext v; constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; rw [hidx_spec]; exact b.2
    · intro hv; exact ⟨idx ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hidx_spec ⟨v, hv⟩⟩
  have hS_span : Submodule.span (ZMod 2) (rowFn '' S_set) =
      Submodule.span (ZMod 2) (Set.range rowFn) := by
    rw [himg_eq]; exact hB_span
  let eBS : B ≃ S_set := Equiv.ofInjective idx hidx_inj
  have hcomp_eq : (fun s : S_set ↦ rowFn s.1) = ((↑) : B → _) ∘ eBS.symm := by
    ext s j
    have hs : eBS (eBS.symm s) = s := eBS.apply_symm_apply s
    have hval : idx (eBS.symm s) = s.1 := congrArg Subtype.val hs
    rw [Function.comp_apply, ← hidx_spec (eBS.symm s), hval]
  have hS_lin : LinearIndependent (ZMod 2) (fun s : S_set ↦ rowFn s.1) := by
    rw [hcomp_eq]
    exact hB_lin.comp eBS.symm eBS.symm.injective
  let I : Finset (Fin t) := Finset.univ.filter fun i ↦ i ∈ S_set
  let r := #I
  let eI : Fin r ≃ I := I.equivFin.symm
  let ι : Fin r ↪ Fin t :=
    ⟨fun a ↦ (eI a).1, fun a₁ a₂ h ↦ eI.injective (Subtype.ext h)⟩
  let A_I : Matrix (Fin r) (Fin T) (ZMod 2) := A.submatrix ι id
  let hS_equiv : Fin r ≃ S_set :=
    { toFun := fun a ↦ ⟨(eI a).1, (Finset.mem_filter.mp (eI a).2).2⟩
      invFun := fun s ↦ eI.symm ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
      left_inv := fun a ↦ by simp
      right_inv := fun s ↦ by simp }
  have hfn_r : ((fun s : S_set ↦ rowFn s.1) ∘ hS_equiv) = (fun a j ↦ A (ι a) j) := by
    ext a j; rfl
  have hlin_r : LinearIndependent (ZMod 2) (fun a : Fin r ↦ fun j : Fin T ↦ A (ι a) j) := by
    rw [← hfn_r]
    exact hS_lin.comp hS_equiv hS_equiv.injective
  have hfull : HasFullRowRank A_I := by
    intro c₁ c₂ hc
    have hdiff : A_I.vecMul (c₁ - c₂) = 0 := by
      rw [← Matrix.vecMulLinear_apply, map_sub, hc, sub_self]
    have hsum0 : ∑ a : Fin r, (c₁ - c₂) a • (fun j : Fin T ↦ A (ι a) j) = 0 := by
      ext j
      simpa [Matrix.vecMul, dotProduct, A_I, Finset.sum_apply, smul_eq_mul] using
        congrFun hdiff j
    have hc0 : ∀ a : Fin r, (c₁ - c₂) a = 0 := Fintype.linearIndependent_iff.mp hlin_r _ hsum0
    ext a
    exact sub_eq_zero.mp (hc0 a)
  have hrow_eq : rowSpace A_I = rowSpace A := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨fun i ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ ι a = i), c a, ?_⟩
      rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply]
      ext j
      rw [Matrix.vecMul_apply, Matrix.vecMul_apply, dotProduct, dotProduct]
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    · rintro _ ⟨c, rfl⟩
      have hrows_mem : ∀ k : Fin t, (fun j : Fin T ↦ A k j) ∈ rowSpace A_I := by
        intro k
        have hk_span : (fun j : Fin T ↦ A k j) ∈
            Submodule.span (ZMod 2) ((fun i j ↦ A i j) '' S_set) := by
          rw [hS_span]
          exact Submodule.subset_span ⟨k, rfl⟩
        refine Submodule.span_induction ?_ (rowSpace A_I).zero_mem
          (fun _ _ _ _ ↦ (rowSpace A_I).add_mem) (fun a _ _ ↦ (rowSpace A_I).smul_mem a) hk_span
        rintro _ ⟨i, hiS, rfl⟩
        let a₀ : Fin r := hS_equiv.symm ⟨i, hiS⟩
        refine ⟨Pi.single a₀ 1, ?_⟩
        rw [Matrix.vecMulLinear_apply]
        ext j
        have ha₀ : ι a₀ = i :=
          congrArg Subtype.val
            (eI.apply_symm_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩⟩)
        simp [Matrix.vecMul, A_I, ha₀]
      have hvec : A.vecMul c = ∑ k : Fin t, c k • (fun j : Fin T ↦ A k j) := by
        ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul]
      rw [Matrix.vecMulLinear_apply, hvec]
      exact Submodule.sum_mem (rowSpace A_I) fun k _ ↦ (rowSpace A_I).smul_mem (c k) (hrows_mem k)
  refine ⟨r, ι, hfull, hrow_eq, fun f ↦ ?_⟩
  exact f2MatrixAvg_submatrix_of_rowSpace_eq A I eI hrow_eq f

end PaperLib.QuadraticFourier
