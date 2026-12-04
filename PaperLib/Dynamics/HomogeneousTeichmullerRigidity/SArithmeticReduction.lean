module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticAdeles
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.LocalField.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# $S$-Arithmetic Iwasawa Decomposition and Hermite–Minkowski Reduction

Under standard Lean axioms, reduction theory over a number field $F$ with a finite set of places
$S$ containing all
archimedean places:

1. Block matrix embeddings `blockEmbedMat` / `blockEmbedGL` and an explicit norm bound for the
   inverse of an upper unitriangular matrix (`norm_inv_upperUnitriangular_le`).
2. Archimedean unitary subgroups `archUnitarySubgroup`, unified local maximal compact subgroups
   `localCompactSubgroup`, and unified local Iwasawa decompositions `exists_iwasawa_local`.
3. Unimodular column completion over a principal ideal domain
   (`exists_gl_mulVec_single_zero_eq_of_isPrincipalIdealRing`).
4. Inductive Hermite–Minkowski reduction (`exists_hermite_minkowski_reduction`) over
   $\mathcal{O}_{F, S}$ when $\mathcal{O}_{F, S}$ is a principal ideal domain.
-/

open Filter Function IsDedekindDomain NumberField Set ValuativeRel
open scoped Matrix MatrixGroups Pointwise

namespace Dynamics

@[expose] public section

/-! ### 1. Block embeddings and inverse upper-unitriangular entry bounds -/

section BlockEmbedAndUnitriangular

/-- Embed an $n \times n$ matrix into the lower-right block of an $(n+1) \times (n+1)$ matrix with
$1$ in the $(0, 0)$ entry. -/
def blockEmbedMat {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

@[simp] lemma blockEmbedMat_zero_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : blockEmbedMat M 0 0 = 1 := rfl

@[simp] lemma blockEmbedMat_zero_succ {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) : blockEmbedMat M 0 j.succ = 0 := rfl

@[simp] lemma blockEmbedMat_succ_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : blockEmbedMat M i.succ 0 = 0 := rfl

@[simp] lemma blockEmbedMat_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) : blockEmbedMat M i.succ j.succ = M i j := rfl

lemma blockEmbedMat_one {R : Type*} [CommRing R] {n : ℕ} :
    blockEmbedMat (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero j').symm]
  · simp [Fin.succ_ne_zero i']
  · simp [Matrix.one_apply]

lemma blockEmbedMat_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    blockEmbedMat (A * B) = blockEmbedMat A * blockEmbedMat B := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma blockEmbedMat_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (blockEmbedMat M).map f = blockEmbedMat (M.map f) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

lemma blockEmbedMat_conjTranspose {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    (blockEmbedMat M)ᴴ = blockEmbedMat Mᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Group embedding $\mathrm{GL}_n(R) \to^* \mathrm{GL}_{n+1}(R)$ into the lower-right block. -/
def blockEmbedGL {R : Type*} [CommRing R] {n : ℕ} : GL (Fin n) R →* GL (Fin (n + 1)) R where
  toFun g :=
    { val := blockEmbedMat (g : Matrix (Fin n) (Fin n) R)
      inv := blockEmbedMat ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
      val_inv := by rw [← blockEmbedMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        blockEmbedMat_one]
      inv_val := by rw [← blockEmbedMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        blockEmbedMat_one] }
  map_one' := Units.ext blockEmbedMat_one
  map_mul' a b := Units.ext (blockEmbedMat_mul _ _)

@[simp] lemma coe_blockEmbedGL {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    (blockEmbedGL g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      blockEmbedMat (g : Matrix (Fin n) (Fin n) R) := rfl

lemma map_blockEmbedGL {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (g : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (blockEmbedGL g) =
      blockEmbedGL (Matrix.GeneralLinearGroup.map f g) := by
  apply Units.ext
  exact blockEmbedMat_map f (g : Matrix (Fin n) (Fin n) R)

lemma blockEmbedGL_mem_glIntSubgroup {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {k : GL (Fin n) K} (hk : k ∈ glIntSubgroup K n) :
    blockEmbedGL k ∈ glIntSubgroup K (n + 1) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp
    · simp
    · exact hk.1 i' j'
  · have hinv : ((blockEmbedGL k)⁻¹ : GL (Fin (n + 1)) K) = blockEmbedGL k⁻¹ :=
      (map_inv blockEmbedGL k).symm
    rw [hinv, coe_blockEmbedGL]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp
    · simp
    · exact hk.2 i' j'

lemma blockEmbedGL_mem_unitarySubgroup {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {k : GL (Fin n) 𝕜} (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜)) :
    blockEmbedGL k ∈ unitarySubgroup (GL (Fin (n + 1)) 𝕜) := by
  rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose, coe_blockEmbedGL, blockEmbedMat_conjTranspose,
    ← blockEmbedMat_mul]
  have hk' : (k : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (k : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp
      (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk)
  rw [hk', blockEmbedMat_one]

private lemma sum_geom_telescoping (M : ℝ) :
    ∀ t : ℕ, ∑ r ∈ Finset.range t, M * (1 + M) ^ r = (1 + M) ^ t - 1
  | 0 => by simp
  | t + 1 => by
      rw [Finset.sum_range_succ, sum_geom_telescoping M t]
      ring

private lemma norm_inv_upperUnitriangular_le_aux {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    {u : GL (Fin n) 𝕜} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M) :
    ∀ d : ℕ, ∀ i j : Fin n, i < j → j.1 - i.1 = d →
      ‖((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M * (1 + M) ^ (d - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hij hd
    have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
    have huinv_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
    have hmul0 : ((u : Matrix (Fin n) (Fin n) 𝕜) *
        ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) i j = 0 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hij.ne]
    rw [Matrix.mul_apply] at hmul0
    let S_mid : Finset (Fin n) := Finset.univ.filter fun k ↦ i < k ∧ k < j
    have hsplit : ∑ k : Fin n, (u : Matrix (Fin n) (Fin n) 𝕜) i k *
        ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j =
        ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i j +
        (u : Matrix (Fin n) (Fin n) 𝕜) i j +
        ∑ k ∈ S_mid, (u : Matrix (Fin n) (Fin n) 𝕜) i k *
          ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j := by
      have hi_not_mid : i ∉ S_mid := by simp [S_mid]
      have hj_not_mid : j ∉ S_mid := by simp [S_mid]
      have hsub : insert i (insert j S_mid) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [hij.ne, hi_not_mid]),
          Finset.sum_insert hj_not_mid, hu_tri.apply_diag i, one_mul,
          huinv_tri.apply_diag j, mul_one, add_assoc]
      · intro k _ hk
        simp only [Finset.mem_insert, S_mid, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and] at hk
        rcases lt_or_gt_of_ne hk.1 with hki | hik
        · rw [hu_tri.isUpperTriangular hki, zero_mul]
        · have hjk : j < k := lt_of_le_of_ne (not_lt.mp (hk.2.2 hik)) (Ne.symm hk.2.1)
          rw [huinv_tri.isUpperTriangular hjk, mul_zero]
    have hneg : ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i j =
        -((u : Matrix (Fin n) (Fin n) 𝕜) i j +
          ∑ k ∈ S_mid, (u : Matrix (Fin n) (Fin n) 𝕜) i k *
            ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j) := by
      rw [hsplit] at hmul0
      exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hmul0)
    rw [hneg, norm_neg]
    have hsum_bound : ‖∑ k ∈ S_mid, (u : Matrix (Fin n) (Fin n) 𝕜) i k *
        ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j‖ ≤
        ∑ r ∈ Finset.range (d - 1), M * (M * (1 + M) ^ r) := by
      have htri := norm_sum_le S_mid fun k ↦ (u : Matrix (Fin n) (Fin n) 𝕜) i k *
        ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j
      refine htri.trans ?_
      have hterm : ∀ k ∈ S_mid, ‖(u : Matrix (Fin n) (Fin n) 𝕜) i k *
          ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j‖ ≤
          M * (M * (1 + M) ^ (j.1 - k.1 - 1)) := by
        intro k hk
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [norm_mul]
        have hlt : j.1 - k.1 < d := by omega
        exact mul_le_mul (hb i k hk.1) (ih (j.1 - k.1) hlt k j hk.2 rfl)
          (norm_nonneg _) hM
      refine (Finset.sum_le_sum hterm).trans ?_
      let idx : Fin n → ℕ := fun k ↦ j.1 - k.1 - 1
      have hinj : Set.InjOn idx (S_mid : Set (Fin n)) := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
          at hk₁ hk₂
        exact Fin.ext (by dsimp [idx] at heq; omega)
      rw [← Finset.sum_image (f := fun r ↦ M * (M * (1 + M) ^ r)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun r _ _ ↦ ?_)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (by dsimp [idx]; omega)
      · exact mul_nonneg hM (mul_nonneg hM (pow_nonneg (by linarith) _))
    calc ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j +
            ∑ k ∈ S_mid, (u : Matrix (Fin n) (Fin n) 𝕜) i k *
              ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j‖
        ≤ ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ +
          ‖∑ k ∈ S_mid, (u : Matrix (Fin n) (Fin n) 𝕜) i k *
            ((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) k j‖ := norm_add_le _ _
      _ ≤ M + ∑ r ∈ Finset.range (d - 1), M * (M * (1 + M) ^ r) :=
          add_le_add (hb i j hij) hsum_bound
      _ = M + M * ∑ r ∈ Finset.range (d - 1), M * (1 + M) ^ r := by
          rw [Finset.mul_sum]
      _ = M * (1 + M) ^ (d - 1) := by
          rw [sum_geom_telescoping]
          ring

/-- Every strictly upper-triangular entry of the inverse of an upper unitriangular matrix $u$
whose strictly upper-triangular entries have norm $\le M$ has norm $\le (1 + M)^n$. -/
theorem norm_inv_upperUnitriangular_le {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    {u : GL (Fin n) 𝕜} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M) :
    ∀ i j : Fin n, i < j →
      ‖((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ (1 + M) ^ n := by
  intro i j hij
  have h1 := norm_inv_upperUnitriangular_le_aux hu hM hb (j.1 - i.1) i j hij rfl
  have hpos : 1 ≤ 1 + M := by linarith
  have hle_n : j.1 - i.1 ≤ n := by omega
  have hge1 : 1 ≤ j.1 - i.1 := by omega
  calc ‖((u⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i j‖
      ≤ M * (1 + M) ^ (j.1 - i.1 - 1) := h1
    _ ≤ (1 + M) * (1 + M) ^ (j.1 - i.1 - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    _ = (1 + M) ^ (j.1 - i.1) := by
        rw [← pow_succ', Nat.sub_add_cancel hge1]
    _ ≤ (1 + M) ^ n := pow_le_pow_right₀ hpos hle_n

end BlockEmbedAndUnitriangular

/-! ### 2. Archimedean and unified local Iwasawa decompositions -/

section LocalIwasawa

/-- Unitary matrices over an `RCLike` field preserve the Euclidean $2$-norm. -/
lemma norm_l2_mulVec_of_mem_unitarySubgroup {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {k : GL (Fin n) 𝕜} (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜)) (x : Fin n → 𝕜) :
    ‖(WithLp.equiv 2 (Fin n → 𝕜)).symm ((k : Matrix (Fin n) (Fin n) 𝕜).mulVec x)‖ =
      ‖(WithLp.equiv 2 (Fin n → 𝕜)).symm x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  apply RCLike.ofReal_injective (K := 𝕜)
  have hsq (y : Fin n → 𝕜) :
      ((‖(WithLp.equiv 2 (Fin n → 𝕜)).symm y‖ ^ 2 : ℝ) : 𝕜) =
        dotProduct (star y) y := by
    rw [PiLp.norm_sq_eq_of_L2, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((‖y i‖ ^ 2 : ℝ) : 𝕜) = star (y i) * y i
    rw [RCLike.star_def, RCLike.conj_mul]
    simp
  rw [hsq, hsq]
  have hk' : (k : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (k : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp
      (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hk', Matrix.vecMul_one]

/-- Archimedean maximal compact subgroup $K_w \le \mathrm{GL}_n(F_w)$ at an infinite place $w$,
defined as the preimage of `unitarySubgroup` under the canonical ring isomorphism
$F_w \simeq \mathbb{R}$ or $F_w \simeq \mathbb{C}$. -/
noncomputable def archUnitarySubgroup {F : Type*} [Field F] (w : InfinitePlace F) (n : ℕ) :
    Subgroup (GL (Fin n) w.Completion) := by
  classical
  exact if hw : w.IsReal then
    (unitarySubgroup (GL (Fin n) ℝ)).comap
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw : w.Completion →+* ℝ))
  else
    (unitarySubgroup (GL (Fin n) ℂ)).comap
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp hw) : w.Completion →+* ℂ))

lemma mem_archUnitarySubgroup_of_isReal {F : Type*} [Field F] {w : InfinitePlace F}
    (hw : w.IsReal) {n : ℕ} {k : GL (Fin n) w.Completion} :
    k ∈ archUnitarySubgroup w n ↔
      Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw : w.Completion →+* ℝ) k ∈
          unitarySubgroup (GL (Fin n) ℝ) := by
  classical
  simp [archUnitarySubgroup, hw]

lemma mem_archUnitarySubgroup_of_isComplex {F : Type*} [Field F] {w : InfinitePlace F}
    (hw : w.IsComplex) {n : ℕ} {k : GL (Fin n) w.Completion} :
    k ∈ archUnitarySubgroup w n ↔
      Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw : w.Completion →+* ℂ) k ∈
          unitarySubgroup (GL (Fin n) ℂ) := by
  classical
  have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [archUnitarySubgroup, hnr]

lemma blockEmbedGL_mem_archUnitarySubgroup {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    {k : GL (Fin n) w.Completion} (hk : k ∈ archUnitarySubgroup w n) :
    blockEmbedGL k ∈ archUnitarySubgroup w (n + 1) := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [mem_archUnitarySubgroup_of_isReal hw] at hk ⊢
    rw [map_blockEmbedGL]
    exact blockEmbedGL_mem_unitarySubgroup hk
  · rw [mem_archUnitarySubgroup_of_isComplex hw] at hk ⊢
    rw [map_blockEmbedGL]
    exact blockEmbedGL_mem_unitarySubgroup hk

/-- Diagonal matrices over `w.Completion` with unit-norm entries lie in
`archUnitarySubgroup w n`. -/
lemma diagGL_mem_archUnitarySubgroup {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    (d : Fin n → w.Completionˣ) (hd : ∀ i, ‖(d i : w.Completion)‖ = 1) :
    TauCeti.diagGL d ∈ archUnitarySubgroup w n := by
  have hunit {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜)
      (he_norm : ∀ x : w.Completion, ‖e x‖ = ‖x‖) :
      Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) (TauCeti.diagGL d) ∈
        unitarySubgroup (GL (Fin n) 𝕜) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff',
      Matrix.star_eq_conjTranspose, Matrix.GeneralLinearGroup.val_map_apply,
      TauCeti.diagGL_coe, Matrix.diagonal_map (map_zero _), Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
      simp [he_norm, hd i]
    · rfl
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [mem_archUnitarySubgroup_of_isReal hw]
    refine hunit (InfinitePlace.Completion.ringEquivRealOfIsReal hw) fun x ↦ ?_
    let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
    change ‖he x‖ = ‖x‖
    simpa only [dist_zero_right, h0] using he.isometry.dist_eq x 0
  · rw [mem_archUnitarySubgroup_of_isComplex hw]
    refine hunit (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) fun x ↦ ?_
    let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
    change ‖he x‖ = ‖x‖
    simpa only [dist_zero_right, h0] using he.isometry.dist_eq x 0

/-- Matrices in `archUnitarySubgroup w n` preserve the Euclidean $2$-norm on
`Fin n → w.Completion`. -/
lemma norm_l2_mulVec_of_mem_archUnitarySubgroup {F : Type*} [Field F] (w : InfinitePlace F)
    {n : ℕ} {k : GL (Fin n) w.Completion} (hk : k ∈ archUnitarySubgroup w n)
    (x : Fin n → w.Completion) :
    ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm
        ((k : Matrix (Fin n) (Fin n) w.Completion).mulVec x)‖ =
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ := by
  have haux {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜)
      (he_norm : ∀ z : w.Completion, ‖e z‖ = ‖z‖)
      (hk' : Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) k ∈
        unitarySubgroup (GL (Fin n) 𝕜)) :
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm
          ((k : Matrix (Fin n) (Fin n) w.Completion).mulVec x)‖ =
        ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ := by
    have hl2 (y : Fin n → w.Completion) :
        ‖(WithLp.equiv 2 (Fin n → 𝕜)).symm (e ∘ y)‖ =
          ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖e (y i)‖ ^ 2 = ‖y i‖ ^ 2
      rw [he_norm]
    have hcomp : e ∘ (k : Matrix (Fin n) (Fin n) w.Completion).mulVec x =
        ((Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) k :
          Matrix (Fin n) (Fin n) 𝕜).mulVec (e ∘ x)) := by
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [← hl2, hcomp, norm_l2_mulVec_of_mem_unitarySubgroup hk', hl2]
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · refine haux (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (fun z ↦ ?_)
      ((mem_archUnitarySubgroup_of_isReal hw).mp hk)
    let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
    change ‖he z‖ = ‖z‖
    simpa only [dist_zero_right, h0] using he.isometry.dist_eq z 0
  · refine haux (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) (fun z ↦ ?_)
      ((mem_archUnitarySubgroup_of_isComplex hw).mp hk)
    let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
    change ‖he z‖ = ‖z‖
    simpa only [dist_zero_right, h0] using he.isometry.dist_eq z 0

/-- **Archimedean Iwasawa decomposition** over `w.Completion`: every $h \in \mathrm{GL}_n(F_w)$
factors as $h = k \cdot \mathrm{diag}(r_i) \cdot u$ with $k \in K_w$, $r_i > 0$, and $u$ upper
unitriangular. -/
theorem exists_iwasawa_arch {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    (h : GL (Fin n) w.Completion) :
    ∃ (k : GL (Fin n) w.Completion) (r : Fin n → ℝ) (u : GL (Fin n) w.Completion),
      k ∈ archUnitarySubgroup w n ∧
      (∀ i, 0 < r i) ∧
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) w.Completion ∧
      (h : Matrix (Fin n) (Fin n) w.Completion) =
        (k : Matrix (Fin n) (Fin n) w.Completion) *
          Matrix.diagonal (fun i ↦ realScale w (r i)) *
          (u : Matrix (Fin n) (Fin n) w.Completion) := by
  have haux {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜)
      (hscale : ∀ t : ℝ, e.symm (algebraMap ℝ 𝕜 t) = realScale w t)
      (hK : ∀ k₀ : GL (Fin n) 𝕜, k₀ ∈ unitarySubgroup (GL (Fin n) 𝕜) →
        Matrix.GeneralLinearGroup.map (e.symm : 𝕜 →+* w.Completion) k₀ ∈
          archUnitarySubgroup w n) :
      ∃ (k : GL (Fin n) w.Completion) (r : Fin n → ℝ) (u : GL (Fin n) w.Completion),
        k ∈ archUnitarySubgroup w n ∧
        (∀ i, 0 < r i) ∧
        u ∈ TauCeti.upperUnitriangularGroup (Fin n) w.Completion ∧
        (h : Matrix (Fin n) (Fin n) w.Completion) =
          (k : Matrix (Fin n) (Fin n) w.Completion) *
            Matrix.diagonal (fun i ↦ realScale w (r i)) *
            (u : Matrix (Fin n) (Fin n) w.Completion) := by
    let h𝕜 : GL (Fin n) 𝕜 := Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) h
    obtain ⟨⟨⟨k₀, hk₀⟩, ⟨a₀, ha₀⟩, ⟨u₀, hu₀⟩⟩, hfac, -⟩ :=
      Matrix.GeneralLinearGroup.existsUnique_iwasawa h𝕜
    obtain ⟨r, hr_pos, ha₀_eq⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ha₀
    let k := Matrix.GeneralLinearGroup.map (e.symm : 𝕜 →+* w.Completion) k₀
    let u := Matrix.GeneralLinearGroup.map (e.symm : 𝕜 →+* w.Completion) u₀
    have hu_mem : u ∈ TauCeti.upperUnitriangularGroup (Fin n) w.Completion := by
      rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.isUpperUnitriangular_def]
      have hu₀' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₀
      refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
      · simp [hu₀'.isUpperTriangular hji]
      · simp [hu₀'.apply_diag i]
    refine ⟨k, r, u, hK k₀ hk₀, hr_pos, hu_mem, ?_⟩
    have hback := congrArg
      (fun g : GL (Fin n) 𝕜 ↦ (Matrix.GeneralLinearGroup.map (e.symm : 𝕜 →+* w.Completion) g :
        Matrix (Fin n) (Fin n) w.Completion)) hfac.symm
    have hlhs : (Matrix.GeneralLinearGroup.map (e.symm : 𝕜 →+* w.Completion) h𝕜 :
        Matrix (Fin n) (Fin n) w.Completion) = h := by
      apply Matrix.ext
      intro i j
      simp [h𝕜]
    rw [hlhs, map_mul, map_mul, Units.val_mul, Units.val_mul] at hback
    rw [hback]
    congr 2
    apply Matrix.ext
    intro i j
    simp only [Matrix.GeneralLinearGroup.val_map_apply, ha₀_eq, Matrix.map_apply,
      Matrix.diagonal_apply]
    split_ifs with hij
    · exact hscale (r i)
    · simp
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    refine haux e (fun t ↦ ?_) (fun k₀ hk₀ ↦ ?_)
    · rw [realScale_of_isReal hw]; rfl
    · rw [mem_archUnitarySubgroup_of_isReal hw]
      have hback : Matrix.GeneralLinearGroup.map (e : w.Completion →+* ℝ)
          (Matrix.GeneralLinearGroup.map (e.symm : ℝ →+* w.Completion) k₀) = k₀ := by
        apply Units.ext; apply Matrix.ext; intro i j; simp
      rwa [hback]
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    refine haux e (fun t ↦ ?_) (fun k₀ hk₀ ↦ ?_)
    · rw [realScale_of_isComplex hw]; rfl
    · rw [mem_archUnitarySubgroup_of_isComplex hw]
      have hback : Matrix.GeneralLinearGroup.map (e : w.Completion →+* ℂ)
          (Matrix.GeneralLinearGroup.map (e.symm : ℂ →+* w.Completion) k₀) = k₀ := by
        apply Units.ext; apply Matrix.ext; intro i j; simp
      rwa [hback]

/-- Unified local maximal compact subgroup $K_v \le \mathrm{GL}_n(F_v)$ at any place $v$ of $F$:
`archUnitarySubgroup w n` at infinite places and `glIntSubgroup (p.adicCompletion F) n` at finite
places. -/
noncomputable def localCompactSubgroup {F : Type*} [Field F] [NumberField F] :
    (v : NumberFieldPlace F) → (n : ℕ) → Subgroup (GL (Fin n) (NumberFieldCompletion F v))
  | .inl w, n => archUnitarySubgroup w n
  | .inr p, n => glIntSubgroup (p.adicCompletion F) n

private lemma localVecNorm_mulVec_arch {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    {k : GL (Fin n) w.Completion} (hk : k ∈ archUnitarySubgroup w n)
    (x : Fin n → w.Completion) :
    ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm
        ((k : Matrix (Fin n) (Fin n) w.Completion).mulVec x)‖ ^ w.mult =
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ^ w.mult := by
  rw [norm_l2_mulVec_of_mem_archUnitarySubgroup w hk x]

/-- Local maximal compact elements preserve `localVecNorm v`. -/
lemma localVecNorm_mulVec_of_mem_localCompactSubgroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (v : NumberFieldPlace F) {k : GL (Fin n) (NumberFieldCompletion F v)}
    (hk : k ∈ localCompactSubgroup v n) (x : Fin n → NumberFieldCompletion F v) :
    localVecNorm v ((k : Matrix (Fin n) (Fin n) _).mulVec x) = localVecNorm v x := by
  cases v with
  | inl w => exact localVecNorm_mulVec_arch w hk x
  | inr p => exact norm_mulVec_of_mem_glIntSubgroup p hk x

lemma blockEmbedGL_mem_localCompactSubgroup {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : NumberFieldPlace F) {k : GL (Fin n) (NumberFieldCompletion F v)}
    (hk : k ∈ localCompactSubgroup v n) :
    blockEmbedGL k ∈ localCompactSubgroup v (n + 1) := by
  cases v with
  | inl w => exact blockEmbedGL_mem_archUnitarySubgroup w hk
  | inr p => exact blockEmbedGL_mem_glIntSubgroup hk

/-- Predicate asserting that at an infinite place `w`, every entry of a diagonal vector
`d : Fin n → (NumberFieldCompletion F v)ˣ` is a positive real scalar `realScale w r` ($r > 0$). -/
def IsPosArchDiag {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    (v : NumberFieldPlace F) → (Fin n → (NumberFieldCompletion F v)ˣ) → Prop
  | .inl w => fun (d : Fin n → w.Completionˣ) ↦
      ∀ i, ∃ r : ℝ, 0 < r ∧ (d i : w.Completion) = realScale w r
  | .inr _ => fun _ ↦ True

lemma isPosArchDiag_cons {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : NumberFieldPlace F) {d₀ : (NumberFieldCompletion F v)ˣ}
    {d : Fin n → (NumberFieldCompletion F v)ˣ}
    (h0 : IsPosArchDiag v (fun _ : Fin 1 ↦ d₀)) (hd : IsPosArchDiag v d) :
    IsPosArchDiag v (Fin.cons d₀ d) := by
  cases v with
  | inl w => exact fun i ↦ Fin.cases (h0 0) (fun i' ↦ hd i') i
  | inr p => trivial

private lemma isPosArchDiag_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : NumberFieldPlace F) {d : Fin (n + 1) → (NumberFieldCompletion F v)ˣ}
    (hd : IsPosArchDiag v d) :
    IsPosArchDiag v (fun _ : Fin 1 ↦ d 0) := by
  cases v with
  | inl w => exact fun _ ↦ hd 0
  | inr p => trivial

private lemma exists_iwasawa_local_inf {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    (h : GL (Fin n) w.Completion) :
    ∃ (k : GL (Fin n) w.Completion) (d : Fin n → w.Completionˣ) (u : GL (Fin n) w.Completion),
      k ∈ archUnitarySubgroup w n ∧
      (∀ i, ∃ r : ℝ, 0 < r ∧ (d i : w.Completion) = realScale w r) ∧
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) w.Completion ∧
      (h : Matrix (Fin n) (Fin n) w.Completion) =
        (k : Matrix (Fin n) (Fin n) w.Completion) *
          Matrix.diagonal (fun i ↦ (d i : w.Completion)) *
          (u : Matrix (Fin n) (Fin n) w.Completion) := by
  obtain ⟨k, r, u, hk, hr, hu, hfac⟩ := exists_iwasawa_arch w h
  let d : Fin n → w.Completionˣ := fun i ↦ Units.mk0 (realScale w (r i))
    (realScale_ne_zero w (hr i).ne')
  exact ⟨k, d, u, hk, fun i ↦ ⟨r i, hr i, rfl⟩, hu, hfac⟩

private lemma exists_iwasawa_local_fin {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ}
    (h : GL (Fin n) (p.adicCompletion F)) :
    ∃ (k : GL (Fin n) (p.adicCompletion F)) (d : Fin n → (p.adicCompletion F)ˣ)
      (u : GL (Fin n) (p.adicCompletion F)),
      k ∈ glIntSubgroup (p.adicCompletion F) n ∧
      True ∧
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) (p.adicCompletion F) ∧
      (h : Matrix (Fin n) (Fin n) (p.adicCompletion F)) =
        (k : Matrix (Fin n) (Fin n) (p.adicCompletion F)) *
          Matrix.diagonal (fun i ↦ (d i : p.adicCompletion F)) *
          (u : Matrix (Fin n) (Fin n) (p.adicCompletion F)) := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have _ : IsNonarchimedeanLocalField (p.adicCompletion F) := ⟨⟩
  obtain ⟨k, d, u, hk, hu, hfac⟩ := exists_iwasawa_nonarch h
  exact ⟨k, d, u, hk, trivial, hu, hfac⟩

/-- **Unified local Iwasawa decomposition** at any place $v$ of a number field $F$. -/
theorem exists_iwasawa_local {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : NumberFieldPlace F) (h : GL (Fin n) (NumberFieldCompletion F v)) :
    ∃ (k : GL (Fin n) (NumberFieldCompletion F v))
      (d : Fin n → (NumberFieldCompletion F v)ˣ)
      (u : GL (Fin n) (NumberFieldCompletion F v)),
      k ∈ localCompactSubgroup v n ∧
      IsPosArchDiag v d ∧
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) (NumberFieldCompletion F v) ∧
      (h : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v)) =
        (k : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v)) *
          Matrix.diagonal (fun i ↦ (d i : NumberFieldCompletion F v)) *
          (u : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v)) := by
  cases v with
  | inl w => exact exists_iwasawa_local_inf w h
  | inr p => exact exists_iwasawa_local_fin p h

end LocalIwasawa

/-! ### 3. Unimodular column completion over a principal ideal domain -/

section PIDUnimodularCompletion

/-- **Unimodular column completion over a PID**: any vector $y \in R^{k+1}$ admitting a linear
combination $\sum_i a_i y_i = 1$ over a principal ideal domain $R$ is the first column of a matrix
$\gamma \in \mathrm{GL}_{k+1}(R)$. -/
theorem exists_gl_mulVec_single_zero_eq_of_isPrincipalIdealRing
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {k : ℕ}
    (y a : Fin (k + 1) → R) (hsum : ∑ i : Fin (k + 1), a i * y i = 1) :
    ∃ γ : GL (Fin (k + 1)) R,
      (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) R).mulVec (Pi.single 0 1) = y := by
  let f : (Fin (k + 1) → R) →ₗ[R] R :=
    { toFun := fun v ↦ ∑ i : Fin (k + 1), a i * v i
      map_add' := fun v w ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hfy : f y = 1 := hsum
  let e : (Fin (k + 1) → R) ≃ₗ[R] R × LinearMap.ker f :=
    { toFun := fun v ↦ (f v, ⟨v - f v • y, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hfy, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p ↦ p.1 • y + p.2.1
      map_add' := fun v w ↦ by
        ext
        · exact map_add f v w
        · simp [map_add, add_smul]
          abel
      map_smul' := fun r v ↦ by
        ext
        · exact map_smul f r v
        · simp [map_smul, mul_smul, smul_sub]
      left_inv := fun v ↦ by
        simp
      right_inv := fun ⟨r, ⟨w, hw⟩⟩ ↦ by
        have hfw : f w = 0 := LinearMap.mem_ker.mp hw
        have hf_rw : f (r • y + w) = r := by
          rw [map_add, map_smul, hfy, hfw, smul_eq_mul, mul_one, add_zero]
        ext
        · exact hf_rw
        · simp [hf_rw] }
  have _ : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective (LinearMap.snd R R (LinearMap.ker f) ∘ₗ e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  have _ : Module.Free R (LinearMap.ker f) := Module.free_of_finite_type_torsion_free'
  have hfin : Module.finrank R (LinearMap.ker f) = k := by
    have heq := e.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at heq
    omega
  let b : Module.Basis (Fin k) R (LinearMap.ker f) :=
    Module.finBasisOfFinrankEq R (LinearMap.ker f) hfin
  let headTail : (Fin (k + 1) → R) ≃ₗ[R] R × (Fin k → R) :=
    { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨r, w⟩ ↦ by
        ext
        · rfl
        · rfl }
  let Φ : (Fin (k + 1) → R) ≃ₗ[R] (Fin (k + 1) → R) :=
    headTail.trans ((LinearEquiv.refl R R).prodCongr b.equivFun.symm) |>.trans e.symm
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R := LinearMap.toMatrix' Φ.toLinearMap
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R := LinearMap.toMatrix' Φ.symm.toLinearMap
  let γ : GL (Fin (k + 1)) R :=
    { val := M
      inv := N
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  refine ⟨γ, ?_⟩
  change (LinearMap.toMatrix' Φ.toLinearMap).mulVec (Pi.single 0 1) = y
  rw [LinearMap.toMatrix'_mulVec]
  have hht : headTail (Pi.single 0 1) = (1, 0) := by
    ext
    · simp [headTail]
    · simp [headTail, Fin.succ_ne_zero]
  change e.symm (1, b.equivFun.symm (headTail (Pi.single 0 1)).2) = y
  rw [hht]
  simp [e]

/-- Over a PID $\mathcal{O}_{F, S}$, any nonzero $x_0 \in \mathcal{O}_{F, S}^{k+1}$ can be divided
by its gcd to a unimodular first column of some $\gamma \in \mathrm{GL}_{k+1}(\mathcal{O}_{F, S})$
with height $\le \mathrm{sHeight}(h, x_0)$. -/
theorem exists_gl_mulVec_single_zero_le_sHeight {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
    {k : ℕ}
    (h : ∀ v : S, GL (Fin (k + 1)) (NumberFieldCompletion F v.1))
    (x₀ : Fin (k + 1) → (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)
    (hx₀ : x₀ ≠ 0) :
    ∃ γ : GL (Fin (k + 1)) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F),
      sHeight h (fun i ↦ ((γ : Matrix (Fin (k + 1)) (Fin (k + 1))
        ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)).mulVec
        (Pi.single 0 1) i : F)) ≤
        sHeight h (fun i ↦ (x₀ i : F)) := by
  classical
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let I : Ideal R := Ideal.span (Set.range x₀)
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hx₀
    funext i
    have hi : x₀ i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hg, hg0, Ideal.submodule_span_eq, Ideal.span_singleton_zero, Ideal.mem_bot] at hi
    exact hi
  have hdvd : ∀ i : Fin (k + 1), g ∣ x₀ i := fun i ↦ by
    have hi : x₀ i ∈ Ideal.span ({g} : Set R) := by
      rw [← Ideal.submodule_span_eq, ← hg]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mp hi
  choose y hy using hdvd
  have hg_mem : g ∈ Ideal.span (Set.range x₀) := by
    change g ∈ I
    rw [hg]
    exact Submodule.subset_span (Set.mem_singleton g)
  rw [Ideal.mem_span_range_iff_exists_fun] at hg_mem
  obtain ⟨a, ha⟩ := hg_mem
  have hsum_y : ∑ i : Fin (k + 1), a i * y i = 1 := by
    have hmul : g * ∑ i : Fin (k + 1), a i * y i = g * 1 := by
      calc g * ∑ i : Fin (k + 1), a i * y i
          = ∑ i : Fin (k + 1), g * (a i * y i) := Finset.mul_sum _ _ _
        _ = ∑ i : Fin (k + 1), a i * x₀ i := Finset.sum_congr rfl fun i _ ↦ by
            rw [hy i]; ring
        _ = g := ha
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  obtain ⟨γ, hγ⟩ := exists_gl_mulVec_single_zero_eq_of_isPrincipalIdealRing y a hsum_y
  refine ⟨γ, ?_⟩
  rw [hγ]
  have hx₀_smul : (fun i ↦ (x₀ i : F)) = (g : F) • (fun i ↦ (y i : F)) := by
    funext i
    simp [hy i]
  rw [hx₀_smul, sHeight_smul]
  have hprod_ge : 1 ≤ ∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 (g : F)) :=
    one_le_prod_localScalarNorm_of_mem_sInteger hS g.2 (fun h0 ↦ hg_ne (Subtype.ext h0))
  calc sHeight h (fun i ↦ (y i : F))
      = 1 * sHeight h (fun i ↦ (y i : F)) := (one_mul _).symm
    _ ≤ (∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 (g : F))) *
        sHeight h (fun i ↦ (y i : F)) :=
      mul_le_mul_of_nonneg_right hprod_ge (sHeight_nonneg h _)

end PIDUnimodularCompletion

/-! ### 4. Inductive Hermite–Minkowski reduction -/

section HermiteMinkowskiReduction

/-- Pad a length-2 vector with zeros to length $m + 2$. -/
private def padTwo {α : Type*} [Zero α] {m : ℕ} (z : Fin 2 → α) : Fin (m + 2) → α :=
  fun i ↦ if hi : i.1 < 2 then z ⟨i.1, hi⟩ else 0

private lemma padTwo_zero {α : Type*} [Zero α] {m : ℕ} (z : Fin 2 → α) :
    padTwo (m := m) z 0 = z 0 := by simp [padTwo]

private lemma padTwo_one {α : Type*} [Zero α] {m : ℕ} (z : Fin 2 → α) :
    padTwo (m := m) z ⟨1, by omega⟩ = z 1 := by simp [padTwo]

private lemma padTwo_of_ge_two {α : Type*} [Zero α] {m : ℕ} (z : Fin 2 → α)
    {i : Fin (m + 2)} (hi : 2 ≤ i.1) : padTwo (m := m) z i = 0 := by
  simp [padTwo, not_lt.mpr hi]

private lemma localVecNorm_padTwo_inf {F : Type*} [Field F] (w : InfinitePlace F) {m : ℕ}
    (z : Fin 2 → w.Completion) :
    ‖(WithLp.equiv 2 (Fin (m + 2) → w.Completion)).symm (padTwo z)‖ ^ w.mult =
      ‖(WithLp.equiv 2 (Fin 2 → w.Completion)).symm z‖ ^ w.mult := by
  congr 1
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  have hrest : ∑ i : Fin m, ‖(padTwo (m := m) z) i.succ.succ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [padTwo_of_ge_two z (by simp), norm_zero, zero_pow (by norm_num)]
  change ‖padTwo (m := m) z 0‖ ^ 2 +
      (‖padTwo (m := m) z ⟨1, by omega⟩‖ ^ 2 +
        ∑ i : Fin m, ‖padTwo (m := m) z i.succ.succ‖ ^ 2) =
    ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2
  rw [padTwo_zero, padTwo_one, hrest, add_zero]

private lemma localVecNorm_padTwo_fin {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {m : ℕ} (z : Fin 2 → p.adicCompletion F) :
    ‖padTwo (m := m) z‖ = ‖z‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    by_cases hi : i.1 < 2
    · have h1 : padTwo (m := m) z i = z ⟨i.1, hi⟩ := by simp [padTwo, hi]
      rw [h1]
      exact Finset.le_sup (f := fun j : Fin 2 ↦ ‖z j‖₊) (Finset.mem_univ (⟨i.1, hi⟩ : Fin 2))
    · rw [padTwo_of_ge_two z (not_lt.mp hi), nnNorm_zero]
      exact bot_le
  · refine Finset.sup_le fun j _ ↦ ?_
    have hj : (⟨j.1, by omega⟩ : Fin (m + 2)).1 < 2 := j.2
    have h1 : padTwo (m := m) z ⟨j.1, by omega⟩ = z j := by simp [padTwo, hj]
    rw [← h1]
    exact Finset.le_sup (f := fun i : Fin (m + 2) ↦ ‖padTwo (m := m) z i‖₊)
      (Finset.mem_univ (⟨j.1, by omega⟩ : Fin (m + 2)))

private lemma localVecNorm_padTwo {F : Type*} [Field F] [NumberField F] {m : ℕ}
    (v : NumberFieldPlace F) (z : Fin 2 → NumberFieldCompletion F v) :
    localVecNorm v (padTwo (m := m) z) = localVecNorm v z := by
  cases v with
  | inl w => exact localVecNorm_padTwo_inf w z
  | inr p => exact localVecNorm_padTwo_fin p z

/-- Lift an upper unitriangular matrix $u_2 \in \mathrm{GL}_n(K)$ with an extra top row
$w_{\mathrm{row}}$ to an upper unitriangular matrix in $\mathrm{GL}_{n+1}(K)$. -/
private noncomputable def upperUnitriangularLift {K : Type*} [Field K] {n : ℕ}
    (w_row : Fin n → K) (u₂ : GL (Fin n) K)
    (hu₂ : u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) K) :
    { u : GL (Fin (n + 1)) K //
      u ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) K ∧
      (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 = 1 ∧
      (∀ j : Fin n, (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j.succ = w_row j) ∧
      (∀ i : Fin n, (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.succ 0 = 0) ∧
      (∀ i j : Fin n, (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.succ j.succ =
        (u₂ : Matrix (Fin n) (Fin n) K) i j) } := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : K) w_row j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ (u₂ : Matrix (Fin n) (Fin n) K) i' j') j) i
  have hM : M.IsUpperUnitriangular := by
    have hu₂' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₂
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.cases (fun h ↦ (Fin.not_lt_zero j h).elim) (fun i' hji' ↦ ?_) i hji
      refine Fin.cases (fun _ ↦ rfl) (fun j' hji'' ↦ ?_) j hji'
      exact hu₂'.isUpperTriangular (Fin.succ_lt_succ_iff.mp hji'')
    · refine Fin.cases rfl (fun i' ↦ hu₂'.apply_diag i') i
  refine ⟨hM.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM, ?_⟩
  simp only [Matrix.IsUpperUnitriangular.coe_toGL]
  exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Extract the lower-right $n \times n$ block of an upper unitriangular matrix in
$\mathrm{GL}_{n+1}(K)$. -/
private noncomputable def upperUnitriangularTail {K : Type*} [Field K] {n : ℕ}
    (u : GL (Fin (n + 1)) K) (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) K) :
    { u₂ : GL (Fin n) K //
      u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) K ∧
      ∀ i j : Fin n, (u₂ : Matrix (Fin n) (Fin n) K) i j =
        (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.succ j.succ } := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦
    (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.succ j.succ
  have hM : M.IsUpperUnitriangular := by
    have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hji ↦ hu'.isUpperTriangular (Fin.succ_lt_succ_iff.mpr hji),
      fun i ↦ hu'.apply_diag i.succ⟩
  exact ⟨hM.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM,
    fun i j ↦ by simp [M, Matrix.IsUpperUnitriangular.coe_toGL]⟩

/-- Construct an invertible $2 \times 2$ upper-triangular matrix from diagonal entries `d₀, d₁` and
superdiagonal entry `c`. -/
private noncomputable def upperTwoGL {K : Type*} [Field K] (d₀ d₁ : Kˣ) (c : K) :
    GL (Fin 2) K :=
  TauCeti.diagGL (Fin.cons d₀ (fun _ : Fin 1 ↦ d₁)) *
    (show (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : K) else if i = 0 ∧ j = 1 then c else 0).IsUpperUnitriangular by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp⟩
      fin_cases i <;> fin_cases j <;> simp_all).toGL

private lemma coe_upperTwoGL {K : Type*} [Field K] (d₀ d₁ : Kˣ) (c : K) :
    (upperTwoGL d₀ d₁ c : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (d₀ : K) else (d₀ : K) * c)
        else (if j = 0 then 0 else (d₁ : K)) := by
  ext i j
  simp only [upperTwoGL, Units.val_mul, TauCeti.diagGL_coe,
    Matrix.IsUpperUnitriangular.coe_toGL, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

private lemma det_upperTwoGL {K : Type*} [Field K] (d₀ d₁ : Kˣ) (c : K) :
    (upperTwoGL d₀ d₁ c : Matrix (Fin 2) (Fin 2) K).det = (d₀ : K) * (d₁ : K) := by
  rw [coe_upperTwoGL, Matrix.det_fin_two]
  simp

private lemma exists_hermite_minkowski_reduction_aux {F : Type*} [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
    {C_mink2 : ℝ} (hC2_pos : 0 < C_mink2)
    (hMink2 : ∀ h : ∀ v : S, GL (Fin 2) (NumberFieldCompletion F v.1),
      ∃ x : Fin 2 → (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        x ≠ 0 ∧ sHeight h (fun i ↦ (x i : F)) ≤ C_mink2 * (sDetNorm h) ^ (1 / (2 : ℝ))) :
    ∀ (m : ℕ) (h : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1)),
      ∃ (γ : GL (Fin (m + 1)) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F))
        (k : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1))
        (d : ∀ v : S, Fin (m + 1) → (NumberFieldCompletion F v.1)ˣ)
        (u : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1)),
        (∀ v : S, k v ∈ localCompactSubgroup v.1 (m + 1)) ∧
        (∀ v : S, IsPosArchDiag v.1 (d v)) ∧
        (∀ v : S, u v ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1))
          (NumberFieldCompletion F v.1)) ∧
        (∀ v : S, ((h v * Matrix.GeneralLinearGroup.map
            ((toNumberFieldCompletion F v.1).comp
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ :
            GL (Fin (m + 1)) (NumberFieldCompletion F v.1)) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) _) =
          (k v : Matrix (Fin (m + 1)) (Fin (m + 1)) _) *
            Matrix.diagonal (fun i ↦ (d v i : NumberFieldCompletion F v.1)) *
            (u v : Matrix (Fin (m + 1)) (Fin (m + 1)) _)) ∧
        (∀ (i : ℕ) (hi : i + 1 < m + 1),
          sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1))
            ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
          C_mink2 ^ 2 *
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) ⟨i + 1, hi⟩)
  | 0, h => by
      choose k d u hk hd hu hfac using fun v : S ↦ exists_iwasawa_local v.1 (h v)
      refine ⟨1, k, d, u, hk, hd, hu, fun v ↦ ?_, fun i hi ↦ (Nat.not_lt_zero i (by omega)).elim⟩
      simpa using hfac v
  | m + 1, h => by
      classical
      let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
      let emb (v : S) : R →+* NumberFieldCompletion F v.1 :=
        (toNumberFieldCompletion F v.1).comp R.subtype
      -- Step 1: minimize `sHeight h` and complete its primitive multiple to `γ₁ ∈ GL_{m+2}(R)`.
      obtain ⟨x₀, hx₀_ne, hx₀_min⟩ := exists_min_sHeight_sInteger (n := m + 2) (by omega) F S hS h
      obtain ⟨γ₁, hγ₁_le⟩ := exists_gl_mulVec_single_zero_le_sHeight hS h x₀ hx₀_ne
      let h₁ : ∀ v : S, GL (Fin (m + 2)) (NumberFieldCompletion F v.1) :=
        fun v ↦ h v * Matrix.GeneralLinearGroup.map (emb v) γ₁
      have hmin_e0 : ∀ z : Fin (m + 2) → R, z ≠ 0 →
          sHeight h₁ (Pi.single 0 (1 : F)) ≤ sHeight h₁ (fun i ↦ (z i : F)) := by
        intro z hz
        let γ₁F : GL (Fin (m + 2)) F := Matrix.GeneralLinearGroup.map R.subtype γ₁
        have hsH (w : Fin (m + 2) → R) :
            sHeight h₁ (fun i ↦ (w i : F)) =
              sHeight h (fun i ↦
                (((γ₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) R).mulVec w) i : F)) := by
          have heq : sHeight h₁ (fun i ↦ (w i : F)) =
              sHeight (fun v ↦ h v *
                Matrix.GeneralLinearGroup.map (toNumberFieldCompletion F v.1) γ₁F)
                (fun i ↦ (w i : F)) := rfl
          rw [heq, sHeight_mul_gl]
          congr 1; funext i
          simp [γ₁F, Matrix.mulVec, dotProduct]
        have he0_coe : (Pi.single 0 (1 : F) : Fin (m + 2) → F) =
            fun i ↦ ((Pi.single 0 (1 : R) : Fin (m + 2) → R) i : F) := by
          funext i
          by_cases hi : i = 0
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi]
        have hγz_ne : (γ₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) R).mulVec z ≠ 0 := by
          intro h0
          exact hz (Matrix.mulVec_injective_of_isUnit γ₁.isUnit
            (h0.trans (Matrix.mulVec_zero _).symm))
        rw [he0_coe, hsH, hsH]
        exact hγ₁_le.trans (hx₀_min _ hγz_ne)
      -- Step 2: unified local Iwasawa decomposition of `h₁`.
      choose k₁ d₁ u₁ hk₁ hd₁ hu₁ hfac₁ using fun v : S ↦ exists_iwasawa_local v.1 (h₁ v)
      -- Step 3: extract lower-right `(m+1) × (m+1)` block `B` and apply the IH.
      let u₁_sub (v : S) := upperUnitriangularTail (u₁ v) (hu₁ v)
      let B : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1) := fun v ↦
        TauCeti.diagGL (fun j : Fin (m + 1) ↦ d₁ v j.succ) * (u₁_sub v).1
      obtain ⟨γ₂, k₂, d₂, u₂, hk₂, hd₂, hu₂, hfac₂, hratio₂⟩ :=
        exists_hermite_minkowski_reduction_aux S hS hC2_pos hMink2 m B
      -- Step 4: assemble `γ = γ₁ * blockEmbedGL γ₂` and explicit Iwasawa factors `(k, d, u)`.
      let γ : GL (Fin (m + 2)) R := γ₁ * blockEmbedGL γ₂
      let k : ∀ v : S, GL (Fin (m + 2)) (NumberFieldCompletion F v.1) :=
        fun v ↦ k₁ v * blockEmbedGL (k₂ v)
      let d : ∀ v : S, Fin (m + 2) → (NumberFieldCompletion F v.1)ˣ :=
        fun v ↦ Fin.cons (d₁ v 0) (d₂ v)
      let b₁ (v : S) : Matrix (Fin (m + 2)) (Fin (m + 2)) (NumberFieldCompletion F v.1) :=
        Matrix.diagonal (fun i ↦ (d₁ v i : NumberFieldCompletion F v.1)) *
          (u₁ v : Matrix (Fin (m + 2)) (Fin (m + 2)) _)
      let g₂Mat (v : S) : Matrix (Fin (m + 2)) (Fin (m + 2)) (NumberFieldCompletion F v.1) :=
        blockEmbedMat ((Matrix.GeneralLinearGroup.map (emb v) γ₂ :
          GL (Fin (m + 1)) (NumberFieldCompletion F v.1)) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) _)
      let w_row (v : S) : Fin (m + 1) → NumberFieldCompletion F v.1 := fun j ↦
        ((d₁ v 0 : NumberFieldCompletion F v.1)⁻¹) * (b₁ v * g₂Mat v) 0 j.succ
      let u_pack (v : S) := upperUnitriangularLift (w_row v) (u₂ v) (hu₂ v)
      let u : ∀ v : S, GL (Fin (m + 2)) (NumberFieldCompletion F v.1) := fun v ↦ (u_pack v).1
      have hk_mem : ∀ v : S, k v ∈ localCompactSubgroup v.1 (m + 2) := fun v ↦
        mul_mem (hk₁ v) (blockEmbedGL_mem_localCompactSubgroup v.1 (hk₂ v))
      have hd_pos : ∀ v : S, IsPosArchDiag v.1 (d v) := fun v ↦
        isPosArchDiag_cons v.1 (isPosArchDiag_zero v.1 (hd₁ v)) (hd₂ v)
      have hu_mem : ∀ v : S, u v ∈ TauCeti.upperUnitriangularGroup (Fin (m + 2))
          (NumberFieldCompletion F v.1) := fun v ↦ (u_pack v).2.1
      have hfac_b : ∀ v : S,
          b₁ v * g₂Mat v =
          (blockEmbedGL (k₂ v) : Matrix (Fin (m + 2)) (Fin (m + 2)) _) *
            Matrix.diagonal (fun i ↦ (d v i : NumberFieldCompletion F v.1)) *
            (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) := by
        intro v
        have hu₁_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu₁ v)
        have hb₁_00 : b₁ v 0 0 = (d₁ v 0 : NumberFieldCompletion F v.1) := by
          simp [b₁, Matrix.diagonal_mul, hu₁_tri.apply_diag 0]
        have hb₁_s0 : ∀ i' : Fin (m + 1), b₁ v i'.succ 0 = 0 := fun i' ↦ by
          simp only [b₁, Matrix.diagonal_mul, mul_eq_zero]
          exact Or.inr (hu₁_tri.isUpperTriangular (Fin.succ_pos i'))
        have hb₁_ss : ∀ i' j' : Fin (m + 1), b₁ v i'.succ j'.succ =
            (B v : Matrix (Fin (m + 1)) (Fin (m + 1)) _) i' j' := fun i' j' ↦ by
          simp [b₁, B, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, (u₁_sub v).2.2]
        apply Matrix.ext
        intro i j
        let k₂M : Matrix (Fin (m + 2)) (Fin (m + 2)) (NumberFieldCompletion F v.1) :=
          blockEmbedMat (k₂ v : Matrix (Fin (m + 1)) (Fin (m + 1)) _)
        change (b₁ v * g₂Mat v) i j =
          ((k₂M * Matrix.diagonal (fun l ↦ (d v l : NumberFieldCompletion F v.1))) *
            (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) (NumberFieldCompletion F v.1))) i j
        rw [Matrix.mul_apply (M := k₂M * Matrix.diagonal _)]
        simp only [Matrix.mul_diagonal]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [Matrix.mul_apply, Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          simp [g₂Mat, k₂M, hb₁_00, d, u, (u_pack v).2.2.1]
        · have hne0 : (d₁ v 0 : NumberFieldCompletion F v.1) ≠ 0 := (d₁ v 0).ne_zero
          rw [Fin.sum_univ_succ]
          simp only [k₂M, blockEmbedMat_zero_zero, blockEmbedMat_zero_succ, one_mul, zero_mul,
            Finset.sum_const_zero, add_zero, d, Fin.cons_zero, u, (u_pack v).2.2.2.1, w_row,
            mul_inv_cancel_left₀ hne0]
        · rw [Matrix.mul_apply, Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          simp [g₂Mat, k₂M, hb₁_s0, d, u, (u_pack v).2.2.2.2.1]
        · have hblock := congrFun (congrFun (hfac₂ v) i') j'
          rw [Units.val_mul, Matrix.mul_apply] at hblock
          conv at hblock => rhs; rw [Matrix.mul_apply]
          simp only [Matrix.mul_diagonal] at hblock
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          simp only [g₂Mat, k₂M, blockEmbedMat_zero_succ, blockEmbedMat_succ_zero,
            blockEmbedMat_succ_succ, zero_mul, mul_zero, zero_add, hb₁_ss, d, Fin.cons_succ, u,
            (u_pack v).2.2.2.2.2]
          exact hblock
      have hfac : ∀ v : S,
          ((h v * Matrix.GeneralLinearGroup.map (emb v) γ :
            GL (Fin (m + 2)) (NumberFieldCompletion F v.1)) :
            Matrix (Fin (m + 2)) (Fin (m + 2)) _) =
          (k v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) *
            Matrix.diagonal (fun i ↦ (d v i : NumberFieldCompletion F v.1)) *
            (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) := by
        intro v
        have hmul : h v * Matrix.GeneralLinearGroup.map (emb v) γ =
            h₁ v * blockEmbedGL (Matrix.GeneralLinearGroup.map (emb v) γ₂) := by
          dsimp [γ, h₁]
          rw [map_mul, ← mul_assoc, map_blockEmbedGL]
        calc ((h v * Matrix.GeneralLinearGroup.map (emb v) γ :
                GL (Fin (m + 2)) (NumberFieldCompletion F v.1)) :
                Matrix (Fin (m + 2)) (Fin (m + 2)) _)
            = (h₁ v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) * g₂Mat v := by
              rw [hmul, Units.val_mul, coe_blockEmbedGL]
          _ = (k₁ v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) * (b₁ v * g₂Mat v) := by
              rw [hfac₁ v]
              simp only [b₁, Matrix.mul_assoc]
          _ = (k v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) *
                Matrix.diagonal (fun i ↦ (d v i : NumberFieldCompletion F v.1)) *
                (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) := by
              rw [hfac_b v]
              simp only [k, Units.val_mul, Matrix.mul_assoc]
      refine ⟨γ, k, d, u, hk_mem, hd_pos, hu_mem, hfac, fun i hi ↦ ?_⟩
      -- Step 5: check adjacent ratios `sDiagNorm d i ≤ C_mink2 ^ 2 * sDiagNorm d (i + 1)`.
      cases i with
      | succ i' =>
        have hi' : i' + 1 < m + 1 := by omega
        exact hratio₂ i' hi'
      | zero =>
        -- Apply 2D Minkowski (`hMink2`) to the top-left `2 × 2` block `T` of `diag(d) * u`.
        let T : ∀ v : S, GL (Fin 2) (NumberFieldCompletion F v.1) := fun v ↦
          upperTwoGL (d v 0) (d v ⟨1, by omega⟩)
            ((u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) 0 ⟨1, by omega⟩)
        obtain ⟨z₂, hz₂_ne, hz₂_le⟩ := hMink2 T
        let z : Fin (m + 2) → R := padTwo z₂
        have hz_ne : z ≠ 0 := by
          intro hz0
          apply hz₂_ne
          funext j
          fin_cases j
          · simpa [z, padTwo_zero] using congrFun hz0 0
          · change z₂ 1 = 0
            rw [← padTwo_one (m := m) z₂]
            exact congrFun hz0 ⟨1, by omega⟩
        -- Express `sHeight h₁ (Pi.single 0 1)` as `sDiagNorm d 0`.
        have hsH_e0 : sHeight h₁ (Pi.single 0 (1 : F)) =
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hu₁_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu₁ v)
          have hvec : (h₁ v : Matrix (Fin (m + 2)) (Fin (m + 2)) _).mulVec
              (toSAdeleVec (m + 2) F S (Pi.single 0 1) v) =
              (k₁ v : Matrix (Fin (m + 2)) (Fin (m + 2)) _).mulVec
                (Pi.single 0 (d₁ v 0 : NumberFieldCompletion F v.1)) := by
            rw [hfac₁ v, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            congr 1
            have hsingle : toSAdeleVec (m + 2) F S (Pi.single 0 (1 : F)) v = Pi.single 0 1 := by
              funext j
              by_cases hj : j = 0
              · subst hj; simp [toSAdeleVec_apply]
              · simp [toSAdeleVec_apply, Pi.single_eq_of_ne hj]
            funext j
            rw [hsingle, ← Matrix.mulVec_mulVec, Matrix.mulVec_single, Matrix.mulVec_diagonal]
            by_cases hj : j = 0
            · subst hj; simp [hu₁_tri.apply_diag 0]
            · have hpos : (0 : Fin (m + 2)) < j := Fin.pos_of_ne_zero hj
              simp [hu₁_tri.isUpperTriangular hpos, Pi.single_eq_of_ne hj]
          rw [hvec, localVecNorm_mulVec_of_mem_localCompactSubgroup v.1 (hk₁ v),
            localVecNorm_single]
          rfl
        -- Relate `sHeight h₁ ((blockEmbedGL γ₂).mulVec z)` to `sHeight T z₂`.
        have hsH_z : sHeight h₁ (fun i ↦ (((blockEmbedGL γ₂ : Matrix _ _ R).mulVec z) i : F)) =
            sHeight T (fun j ↦ (z₂ j : F)) := by
          let h_all : ∀ v : S, GL (Fin (m + 2)) (NumberFieldCompletion F v.1) :=
            fun v ↦ h v * Matrix.GeneralLinearGroup.map (emb v) γ
          have hstep1 : sHeight h₁ (fun i ↦ (((blockEmbedGL γ₂ : Matrix _ _ R).mulVec z) i : F)) =
              sHeight h_all (fun i ↦ (z i : F)) := by
            let γ₂F : GL (Fin (m + 2)) F :=
              Matrix.GeneralLinearGroup.map R.subtype (blockEmbedGL γ₂)
            have hh_all : ∀ v : S, h_all v =
                h₁ v * Matrix.GeneralLinearGroup.map (toNumberFieldCompletion F v.1) γ₂F := by
              intro v
              dsimp [h_all, h₁, γ, γ₂F, emb]
              rw [map_mul, map_mul, ← mul_assoc]
            have heq : sHeight h_all (fun i ↦ (z i : F)) =
                sHeight (fun v ↦ h₁ v *
                  Matrix.GeneralLinearGroup.map (toNumberFieldCompletion F v.1) γ₂F)
                  (fun i ↦ (z i : F)) := by
              congr 1; funext v; exact hh_all v
            rw [heq, sHeight_mul_gl]
            congr 1; funext i
            simp [γ₂F, Matrix.mulVec, dotProduct]
          rw [hstep1]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu_mem v)
          have hvec : (h_all v : Matrix (Fin (m + 2)) (Fin (m + 2)) _).mulVec
              (toSAdeleVec (m + 2) F S (fun i ↦ (z i : F)) v) =
              (k v : Matrix (Fin (m + 2)) (Fin (m + 2)) _).mulVec
                (padTwo ((T v : Matrix (Fin 2) (Fin 2) _).mulVec
                  (toSAdeleVec 2 F S (fun j ↦ (z₂ j : F)) v))) := by
            rw [hfac v, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            congr 1
            funext r
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
            have hcol : ∀ c : Fin (m + 2), 2 ≤ c.1 →
                toSAdeleVec (m + 2) F S (fun i ↦ (z i : F)) v c = 0 := fun c hc ↦ by
              simp [toSAdeleVec_apply, z, padTwo_of_ge_two z₂ hc]
            have hsum_cut : ((u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _).mulVec
                (toSAdeleVec (m + 2) F S (fun i ↦ (z i : F)) v)) r =
                (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) r 0 *
                  toSAdeleVec 2 F S (fun j ↦ (z₂ j : F)) v 0 +
                (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) r ⟨1, by omega⟩ *
                  toSAdeleVec 2 F S (fun j ↦ (z₂ j : F)) v 1 := by
              rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
              have htail : ∑ c : Fin m,
                  (u v : Matrix (Fin (m + 2)) (Fin (m + 2)) _) r c.succ.succ *
                    toSAdeleVec (m + 2) F S (fun i ↦ (z i : F)) v c.succ.succ = 0 :=
                Finset.sum_eq_zero fun c _ ↦ by rw [hcol c.succ.succ (by simp), mul_zero]
              have h0 : toSAdeleVec (m + 2) F S (fun i ↦ (z i : F)) v 0 =
                  toSAdeleVec 2 F S (fun j ↦ (z₂ j : F)) v 0 := by
                simp [toSAdeleVec_apply, z, padTwo_zero]
              have h1 : toSAdeleVec (m + 2) F S (fun i ↦ (z i : F)) v (Fin.succ 0) =
                  toSAdeleVec 2 F S (fun j ↦ (z₂ j : F)) v 1 := by
                rw [toSAdeleVec_apply, toSAdeleVec_apply]
                exact congrArg (toNumberFieldCompletion F v.1)
                  (congrArg Subtype.val (padTwo_one (m := m) z₂))
              rw [htail, add_zero, h0, h1]
              rfl
            rw [hsum_cut]
            by_cases hr0 : r = 0
            · subst hr0
              rw [padTwo_zero, hu_tri.apply_diag 0, one_mul, Matrix.mulVec, dotProduct,
                Fin.sum_univ_two, coe_upperTwoGL]
              simp [d]
              ring
            · by_cases hr1 : r = ⟨1, by omega⟩
              · subst hr1
                have hu10 : (u v : Matrix (Fin (m + 2)) (Fin (m + 2))
                    (NumberFieldCompletion F v.1)) ⟨1, by omega⟩ 0 = 0 :=
                  hu_tri.isUpperTriangular (show (0 : Fin (m + 2)) < ⟨1, by omega⟩ from
                    Fin.lt_def.mpr Nat.zero_lt_one)
                rw [padTwo_one, hu10, zero_mul, zero_add,
                  hu_tri.apply_diag ⟨1, by omega⟩, one_mul, Matrix.mulVec, dotProduct,
                  Fin.sum_univ_two, coe_upperTwoGL]
                simp [d]
              · have hr2 : 2 ≤ r.1 := by
                  have hne0 : r.1 ≠ 0 := fun h0 ↦ hr0 (Fin.ext h0)
                  have hne1 : r.1 ≠ 1 := fun h1 ↦ hr1 (Fin.ext h1)
                  omega
                have hur0 : (u v : Matrix (Fin (m + 2)) (Fin (m + 2))
                    (NumberFieldCompletion F v.1)) r 0 = 0 :=
                  hu_tri.isUpperTriangular (show (0 : Fin (m + 2)) < r from
                    Fin.lt_def.mpr (show (0 : ℕ) < r.1 by omega))
                have hur1 : (u v : Matrix (Fin (m + 2)) (Fin (m + 2))
                    (NumberFieldCompletion F v.1)) r ⟨1, by omega⟩ = 0 :=
                  hu_tri.isUpperTriangular (show (⟨1, by omega⟩ : Fin (m + 2)) < r from
                    Fin.lt_def.mpr (show (1 : ℕ) < r.1 by omega))
                rw [padTwo_of_ge_two _ hr2, hur0, hur1, zero_mul, zero_mul, add_zero, mul_zero]
          rw [hvec, localVecNorm_mulVec_of_mem_localCompactSubgroup v.1 (hk_mem v),
            localVecNorm_padTwo v.1]
        -- Combine the height inequality with `sDetNorm T = sDiagNorm d 0 * sDiagNorm d 1`.
        have hdetT : sDetNorm T =
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 *
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) ⟨1, by omega⟩ := by
          change (∏ v : S, localScalarNorm v.1
              (T v : Matrix (Fin 2) (Fin 2) (NumberFieldCompletion F v.1)).det) =
            (∏ v : S, localScalarNorm v.1 (d v 0 : NumberFieldCompletion F v.1)) *
            (∏ v : S, localScalarNorm v.1 (d v ⟨1, by omega⟩ : NumberFieldCompletion F v.1))
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [det_upperTwoGL, localScalarNorm_mul]
        have hγ₂z_ne : ((blockEmbedGL γ₂ : GL (Fin (m + 2)) R) :
            Matrix (Fin (m + 2)) (Fin (m + 2)) R).mulVec z ≠ 0 := fun h0 ↦
          hz_ne (Matrix.mulVec_injective_of_isUnit (blockEmbedGL γ₂).isUnit
            (h0.trans (Matrix.mulVec_zero _).symm))
        have hD0_pos : 0 < sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 :=
          Finset.prod_pos fun v _ ↦ localScalarNorm_pos (d v 0).ne_zero
        have hD1_pos : 0 < sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1))
            ⟨1, by omega⟩ :=
          Finset.prod_pos fun v _ ↦ localScalarNorm_pos (d v ⟨1, by omega⟩).ne_zero
        have hineq : sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 ≤
            C_mink2 * (sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 *
              sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1))
                ⟨1, by omega⟩) ^ (1 / (2 : ℝ)) := by
          calc sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0
              = sHeight h₁ (Pi.single 0 (1 : F)) := hsH_e0.symm
            _ ≤ sHeight h₁ (fun i ↦ (((blockEmbedGL γ₂ : Matrix _ _ R).mulVec z) i : F)) :=
                hmin_e0 _ hγ₂z_ne
            _ = sHeight T (fun j ↦ (z₂ j : F)) := hsH_z
            _ ≤ C_mink2 * (sDetNorm T) ^ (1 / (2 : ℝ)) := hz₂_le
            _ = _ := by rw [hdetT]
        have hsq := pow_le_pow_left₀ hD0_pos.le hineq 2
        rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / (2 : ℝ))),
          ← Real.rpow_mul (mul_pos hD0_pos hD1_pos).le] at hsq
        norm_num at hsq
        have hsq' : sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 ^ 2 ≤
            C_mink2 ^ 2 *
              (sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 *
                sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) ⟨1, by omega⟩) :=
          hsq
        have hmul_le : sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 *
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 ≤
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) 0 *
              (C_mink2 ^ 2 *
                sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) ⟨1, by omega⟩) := by
          nlinarith
        exact le_of_mul_le_mul_left hmul_le hD0_pos

/-- **Inductive Hermite–Minkowski reduction over a PID $\mathcal{O}_{F, S}$**: there is a constant
$C_{\mathrm{hm}} > 0$ depending only on $(F, S)$ such that every
$h \in \prod_{v \in S} \mathrm{GL}_{m+1}(F_v)$ can be right-multiplied by some
$\gamma \in \mathrm{GL}_{m+1}(\mathcal{O}_{F, S})$ into Iwasawa form
$k \cdot \mathrm{diag}(d) \cdot u$ with bounded consecutive global diagonal ratios
$\prod_{v \in S} |d_{v,i}|_v \le C_{\mathrm{hm}} \prod_{v \in S} |d_{v,i+1}|_v$. -/
theorem exists_hermite_minkowski_reduction {F : Type*} [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
    (m : ℕ) :
    ∃ C_hm : ℝ, 0 < C_hm ∧
      ∀ h : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1),
        ∃ (γ : GL (Fin (m + 1)) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F))
          (k : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1))
          (d : ∀ v : S, Fin (m + 1) → (NumberFieldCompletion F v.1)ˣ)
          (u : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1)),
          (∀ v : S, k v ∈ localCompactSubgroup v.1 (m + 1)) ∧
          (∀ v : S, IsPosArchDiag v.1 (d v)) ∧
          (∀ v : S, u v ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1))
            (NumberFieldCompletion F v.1)) ∧
          (∀ v : S, ((h v * Matrix.GeneralLinearGroup.map
              ((toNumberFieldCompletion F v.1).comp
                ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ :
              GL (Fin (m + 1)) (NumberFieldCompletion F v.1)) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) _) =
            (k v : Matrix (Fin (m + 1)) (Fin (m + 1)) _) *
              Matrix.diagonal (fun i ↦ (d v i : NumberFieldCompletion F v.1)) *
              (u v : Matrix (Fin (m + 1)) (Fin (m + 1)) _)) ∧
          (∀ (i : ℕ) (hi : i + 1 < m + 1),
            sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1))
              ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
            C_hm *
              sDiagNorm (fun v j ↦ (d v j : NumberFieldCompletion F v.1)) ⟨i + 1, hi⟩) := by
  obtain ⟨C_mink2, hC2_pos, hMink2⟩ := exists_nonzero_sHeight_le (n := 2) (by omega) F S hS
  exact ⟨C_mink2 ^ 2, sq_pos_of_pos hC2_pos,
    exists_hermite_minkowski_reduction_aux S hS hC2_pos hMink2 m⟩

end HermiteMinkowskiReduction

end

end Dynamics
