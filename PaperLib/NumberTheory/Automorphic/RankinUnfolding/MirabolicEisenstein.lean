module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# All-Rank Mirabolic Subgroup Geometry, Epstein–Eisenstein Series, and Equal-Rank Unfolding

Classical all-rank $\mathrm{GL}_n$ ($n \ge 1$) mirabolic subgroup geometry, rectangular block
embeddings and unipotent radical decompositions, Gaussian-decaying mirabolic Epstein–Eisenstein
series on $P_n(\mathbb{Z}) \backslash \mathrm{GL}_n(\mathbb{Z})$, and equal-rank Whittaker
unfolding on vertical half-planes, following H. Jacquet and J. A. Shalika (1981), *Amer. J. Math.*
103, 499–558 (§1–§4), and J. W. Cogdell (2004), *Fields Inst. Monogr.* 20, 1–96 (Lectures 1–2).
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped Matrix

namespace NumberTheory.Automorphic.RectangularRankin

/-! ### 1. Mirabolic, Upper-Unipotent, and Rectangular Radical Subgroups of $\mathrm{GL}_n$ -/

/-- Bottom basis row vector $e_n^T \in R^n$, equal to $1$ at index $n - 1$ and $0$ elsewhere. -/
def bottomBasisVec (R : Type*) [Zero R] [One R] (n : ℕ) : Fin n → R :=
  fun j ↦ if j.val + 1 = n then 1 else 0
@[scoped simp] lemma bottomBasisVec_succ_last (R : Type*) [Zero R] [One R] (r : ℕ) :
    bottomBasisVec R (r + 1) (Fin.last r) = 1 := by simp [bottomBasisVec]
@[scoped simp] lemma bottomBasisVec_succ_castSucc (R : Type*) [Zero R] [One R] (r : ℕ) (j : Fin r) :
    bottomBasisVec R (r + 1) j.castSucc = 0 := by simp [bottomBasisVec, ne_of_lt j.isLt]
private lemma vecMul_bottomBasisVec_succ {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (j : Fin (r + 1)) :
    Matrix.vecMul (bottomBasisVec R (r + 1)) M j = M (Fin.last r) j := by
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
  simp [bottomBasisVec_succ_castSucc, bottomBasisVec_succ_last]
/-- The mirabolic subgroup $P_n(R) = \{g \in \mathrm{GL}_n(R) \mid e_n^T g = e_n^T\}$. -/
def mirabolicSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | Matrix.vecMul (bottomBasisVec R n) g.val = bottomBasisVec R n}
  one_mem' := Matrix.vecMul_one (bottomBasisVec R n)
  mul_mem' {a b} ha hb := by
    change Matrix.vecMul (bottomBasisVec R n) (a.val * b.val) = bottomBasisVec R n
    rw [← Matrix.vecMul_vecMul, ha, hb]
  inv_mem' {g} hg := by
    change Matrix.vecMul (bottomBasisVec R n) (g⁻¹).val = bottomBasisVec R n
    rw [← hg, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, hg]
theorem mem_mirabolicSubgroup_succ_iff {R : Type*} [CommRing R] {r : ℕ} (g : GL (Fin (r + 1)) R) :
    g ∈ mirabolicSubgroup R (r + 1) ↔
      (∀ j : Fin r, g.val (Fin.last r) j.castSucc = 0) ∧ g.val (Fin.last r) (Fin.last r) = 1 := by
  change Matrix.vecMul (bottomBasisVec R (r + 1)) g.val = bottomBasisVec R (r + 1) ↔ _
  rw [funext_iff, Fin.forall_fin_succ']
  simp [vecMul_bottomBasisVec_succ, bottomBasisVec_succ_castSucc, bottomBasisVec_succ_last]
/-- Predicate that $M \in M_n(R)$ is upper-triangular with unit diagonal. -/
def IsUpperUnipotent {R : Type*} [Zero R] [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ ∀ i j : Fin n, j < i → M i j = 0
theorem isUpperUnipotent_one (R : Type*) [Zero R] [One R] (n : ℕ) :
    IsUpperUnipotent (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hij ↦ Matrix.one_apply_ne (ne_of_gt hij)⟩
theorem IsUpperUnipotent.det_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperUnipotent M) : M.det = 1 :=
  (Matrix.det_of_isUpperTriangular (M := M) fun _ _ h ↦ hM.2 _ _ h).trans
    (prod_eq_one fun i _ ↦ hM.1 i)
theorem IsUpperUnipotent.mul {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnipotent A) (hB : IsUpperUnipotent B) :
    IsUpperUnipotent (A * B) :=
  ⟨fun i ↦ by
    rw [Matrix.mul_apply, sum_eq_single i]
    · rw [hA.1 i, hB.1 i, mul_one]
    · exact fun k _ hki ↦ (lt_or_gt_of_ne hki).elim (fun h ↦ by rw [hA.2 i k h, zero_mul])
        (fun h ↦ by rw [hB.2 k i h, mul_zero])
    · exact fun hi ↦ absurd (mem_univ i) hi,
   fun i j hij ↦ by
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun k _ ↦ (lt_or_ge k i).elim (fun h ↦ by rw [hA.2 i k h, zero_mul])
      (fun h ↦ by rw [hB.2 k j (lt_of_lt_of_le hij h), mul_zero])⟩
private noncomputable def IsUpperUnipotent.toGL {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperUnipotent M) : GL (Fin n) R :=
  Matrix.GeneralLinearGroup.mk'' M (hM.det_eq_one ▸ isUnit_one)
theorem IsUpperUnipotent.inv_gl {R : Type*} [CommRing R] {n : ℕ}
    {g : GL (Fin n) R} (hg : IsUpperUnipotent g.val) : IsUpperUnipotent (g⁻¹).val := by
  have hmul : g.val * (g⁻¹).val = 1 := Units.mul_inv g
  have hlow : ∀ d : ℕ, ∀ i j : Fin n, n - i.val ≤ d → j < i → (g⁻¹).val i j = 0 := fun d ↦ by
    induction d with
    | zero => exact fun i _ _ _ ↦ absurd i.isLt (by omega)
    | succ d ih =>
      intro i j hd hij
      have h0 : (g.val * (g⁻¹).val) i j = 0 := hmul ▸ Matrix.one_apply_ne (ne_of_gt hij)
      rw [Matrix.mul_apply, ← add_sum_erase univ (fun k ↦ g.val i k * (g⁻¹).val k j) (mem_univ i),
        hg.1 i, one_mul] at h0
      have hrest : ∑ k ∈ univ.erase i, g.val i k * (g⁻¹).val k j = 0 := sum_eq_zero fun k hk ↦
        (lt_or_gt_of_ne (mem_erase.mp hk).1).elim (fun h ↦ by rw [hg.2 i k h, zero_mul])
          (fun h ↦ by
            have hv : i.val < k.val := h
            rw [ih k j (by omega) (lt_trans hij h), mul_zero])
      rwa [hrest, add_zero] at h0
  have hbelow : ∀ i j : Fin n, j < i → (g⁻¹).val i j = 0 := fun i j ↦ hlow (n - i.val) i j le_rfl
  refine ⟨fun i ↦ ?_, hbelow⟩
  have h1 : (g.val * (g⁻¹).val) i i = 1 := hmul ▸ Matrix.one_apply_eq i
  rw [Matrix.mul_apply, sum_eq_single i] at h1
  · rwa [hg.1 i, one_mul] at h1
  · exact fun k _ hki ↦ (lt_or_gt_of_ne hki).elim (fun h ↦ by rw [hg.2 i k h, zero_mul])
      (fun h ↦ by rw [hbelow k i h, mul_zero])
  · exact fun hi ↦ absurd (mem_univ i) hi
/-- Upper-triangular unipotent subgroup $N_n(R) \le \mathrm{GL}_n(R)$. -/
def upperUnipotentSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | IsUpperUnipotent g.val}
  one_mem' := isUpperUnipotent_one R n
  mul_mem' ha hb := ha.mul hb
  inv_mem' hg := hg.inv_gl
theorem upperUnipotentSubgroup_le_mirabolicSubgroup (R : Type*) [CommRing R] (n : ℕ) :
    upperUnipotentSubgroup R n ≤ mirabolicSubgroup R n := fun g hg ↦ funext fun j ↦ by
  rcases n with _ | r
  · exact Fin.elim0 j
  · rw [vecMul_bottomBasisVec_succ]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simpa [bottomBasisVec_succ_castSucc] using hg.2 (Fin.last r) j'.castSucc j'.castSucc_lt_last
    · simpa [bottomBasisVec_succ_last] using hg.1 (Fin.last r)
/-- Superdiagonal trace $\tau_n(M) = \sum_{i + 1 < n} M_{i, i+1}$ and Whittaker character. -/
def superdiagTrace {R : Type*} [AddCommMonoid R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, if h : i.val + 1 < n then M i ⟨i.val + 1, h⟩ else 0
@[scoped simp] lemma superdiagTrace_one (R : Type*) [AddCommMonoidWithOne R] (n : ℕ) :
    superdiagTrace (1 : Matrix (Fin n) (Fin n) R) = 0 := sum_eq_zero fun i _ ↦ by
  split_ifs with h
  · exact Matrix.one_apply_ne (show i ≠ ⟨i.val + 1, h⟩ from
      Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val)))
  · rfl
theorem superdiagTrace_mul_of_isUpperUnipotent {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnipotent A) (hB : IsUpperUnipotent B) :
    superdiagTrace (A * B) = superdiagTrace A + superdiagTrace B := by
  rw [superdiagTrace, superdiagTrace, superdiagTrace, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · let j : Fin n := ⟨i.val + 1, h⟩
    rw [Matrix.mul_apply, ← sum_subset (subset_univ ({i, j} : Finset (Fin n)))]
    · rw [sum_pair (show i ≠ j from Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))),
        hA.1 i, one_mul, hB.1 j, mul_one, add_comm]
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      exact (lt_or_gt_of_ne hk.1).elim (fun hki ↦ by rw [hA.2 i k hki, zero_mul]) fun hik ↦ by
        rw [hB.2 k j (Fin.lt_def.mpr (Nat.lt_of_le_of_ne hik fun hv ↦ hk.2 (Fin.ext hv.symm))),
          mul_zero]
  · simp
/-- Generic Whittaker character $\psi_{N_n}(u) = \psi(\tau_n(u))$ on $N_n(R)$. -/
def whittakerChar {R : Type*} [CommRing R] (n : ℕ) (ψ : AddChar R ℂ) :
    upperUnipotentSubgroup R n →* ℂ where
  toFun u := ψ (superdiagTrace u.1.val)
  map_one' := by
    change ψ (superdiagTrace (1 : Matrix (Fin n) (Fin n) R)) = 1
    rw [superdiagTrace_one, AddChar.map_zero_eq_one]
  map_mul' u₁ u₂ := by
    change ψ (superdiagTrace (u₁.1.val * u₂.1.val)) = _
    rw [superdiagTrace_mul_of_isUpperUnipotent u₁.2 u₂.2, AddChar.map_add_eq_mul]
private lemma sum_fin_lt_of_ge_zero {M : Type*} [AddCommMonoid M] {n m : ℕ} (hmn : m ≤ n)
    (f : Fin n → M) (hz : ∀ k : Fin n, ¬ k.val < m → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin m, f (Fin.castLE hmn k) := by
  rw [← sum_subset (subset_univ (univ.image (Fin.castLE hmn))),
    sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)]
  exact fun k _ hkn ↦ hz k fun hlt ↦ hkn (mem_image.mpr ⟨⟨k.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
/-- Rectangular block-diagonal matrix $\mathrm{diag}(A, I_{n-m}) \in M_n(R)$. -/
def rectDiagMatrix {R : Type*} [Zero R] [One R] (n : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if hi : i.val < m then (if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
    else if i = j then 1 else 0
private lemma rectDiagMatrix_mul_apply {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (rectDiagMatrix n A * M) i j =
      if hi : i.val < m then ∑ k : Fin m, A ⟨i.val, hi⟩ k * M (Fin.castLE hmn k) j else M i j := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val < m
  · simp only [hi, ↓reduceDIte]
    rw [sum_fin_lt_of_ge_zero hmn _ (fun k hk ↦ by simp [rectDiagMatrix, hi, hk])]
    exact sum_congr rfl fun k _ ↦ by simp [rectDiagMatrix, hi, k.isLt]
  · simp only [hi, ↓reduceDIte]
    rw [sum_eq_single i]
    · simp [rectDiagMatrix, hi]
    · exact fun k _ hki ↦ by simp [rectDiagMatrix, hi, Ne.symm hki]
    · exact fun hm ↦ absurd (mem_univ i) hm
lemma mul_rectDiagMatrix_apply {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin m) (Fin m) R) (i j : Fin n) :
    (M * rectDiagMatrix n A) i j =
      if hj : j.val < m then ∑ k : Fin m, M i (Fin.castLE hmn k) * A k ⟨j.val, hj⟩ else M i j := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val < m
  · simp only [hj, ↓reduceDIte]
    rw [sum_fin_lt_of_ge_zero hmn _ (fun k hk ↦ by
      simp [rectDiagMatrix, hk, show k ≠ j from fun heq ↦ hk (heq ▸ hj)])]
    exact sum_congr rfl fun k _ ↦ by simp [rectDiagMatrix, k.isLt, hj]
  · simp only [hj, ↓reduceDIte]
    rw [sum_eq_single j]
    · simp [rectDiagMatrix, hj]
    · intro k _ hkj
      by_cases hk : k.val < m
      · simp [rectDiagMatrix, hk, hj]
      · simp [rectDiagMatrix, hk, hkj]
    · exact fun hm ↦ absurd (mem_univ j) hm
@[scoped simp] lemma rectDiagMatrix_one (R : Type*) [Zero R] [One R] (n m : ℕ) :
    rectDiagMatrix n (1 : Matrix (Fin m) (Fin m) R) = 1 := Matrix.ext fun i j ↦ by
  rw [Matrix.one_apply]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rcases eq_or_ne i j with rfl | hij
      · simp [rectDiagMatrix, hi]
      · simp [rectDiagMatrix, hi, hj, hij, Matrix.one_apply, Fin.val_ne_of_ne hij]
    · simp [rectDiagMatrix, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [rectDiagMatrix, hi]
lemma rectDiagMatrix_mul {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (A B : Matrix (Fin m) (Fin m) R) :
    rectDiagMatrix n (A * B) = rectDiagMatrix n A * rectDiagMatrix n B := Matrix.ext fun i j ↦ by
  rw [rectDiagMatrix_mul_apply hmn]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · simp [rectDiagMatrix, hi, hj, Matrix.mul_apply]
    · simp [rectDiagMatrix, hi, hj]
  · simp [rectDiagMatrix, hi]
/-- Rectangular block embedding $\iota_{n,m} : \mathrm{GL}_m(R) \to \mathrm{GL}_n(R)$. -/
def rectEmbed {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n) : GL (Fin m) R →* GL (Fin n) R where
  toFun h := ⟨rectDiagMatrix n h.val, rectDiagMatrix n (h⁻¹).val,
    by rw [← rectDiagMatrix_mul hmn, Units.mul_inv, rectDiagMatrix_one],
    by rw [← rectDiagMatrix_mul hmn, Units.inv_mul, rectDiagMatrix_one]⟩
  map_one' := Units.ext (rectDiagMatrix_one R n m)
  map_mul' a b := Units.ext (rectDiagMatrix_mul hmn a.val b.val)
private lemma val_rectEmbed {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n) (h : GL (Fin m) R) :
    (rectEmbed hmn h).val = rectDiagMatrix n h.val := rfl
@[scoped simp] lemma rectEmbed_refl {R : Type*} [CommRing R] {m : ℕ} (h : GL (Fin m) R) :
    rectEmbed le_rfl h = h := Units.ext (Matrix.ext fun _ _ ↦ by
  simp [val_rectEmbed, rectDiagMatrix])
theorem rectEmbed_injective {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n) :
    Function.Injective (rectEmbed (R := R) hmn) := fun a b hab ↦
  Units.ext (Matrix.ext fun _ _ ↦ by
    simpa [val_rectEmbed, rectDiagMatrix] using
      congrArg (fun g : GL (Fin n) R ↦ g.val (Fin.castLE hmn _) (Fin.castLE hmn _)) hab)
theorem rectEmbed_comp {R : Type*} [CommRing R] {n ℓ m : ℕ} (hmℓ : m ≤ ℓ) (hℓn : ℓ ≤ n)
    (h : GL (Fin m) R) : rectEmbed hℓn (rectEmbed hmℓ h) = rectEmbed (le_trans hmℓ hℓn) h :=
  Units.ext (Matrix.ext fun i j ↦ by
    simp only [val_rectEmbed, rectDiagMatrix, Matrix.of_apply]
    by_cases hiℓ : i.val < ℓ
    · by_cases hjℓ : j.val < ℓ
      · by_cases him : i.val < m
        · simp [hiℓ, hjℓ, him]
        · rcases eq_or_ne i j with rfl | hij
          · simp [hiℓ, him]
          · simp [hiℓ, hjℓ, him, hij, Fin.val_ne_of_ne hij]
      · by_cases him : i.val < m
        · simp [hiℓ, hjℓ, him, show ¬ j.val < m from fun h' ↦ hjℓ (lt_of_lt_of_le h' hmℓ)]
        · simp [hiℓ, hjℓ, him, show i ≠ j from fun heq ↦ hjℓ (heq ▸ hiℓ)]
    · simp [hiℓ, show ¬ i.val < m from fun h' ↦ hiℓ (lt_of_lt_of_le h' hmℓ)])
private lemma det_rectDiagMatrix {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) : (rectDiagMatrix n A).det = A.det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsub : (rectDiagMatrix (m + k) A).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin k) (Fin k) R) := Matrix.ext fun i j ↦ by
    rcases i with i₁ | i₂
    · rcases j with j₁ | j₂
      · simp [rectDiagMatrix, i₁.isLt, j₁.isLt]
      · simp [rectDiagMatrix, i₁.isLt]
    · rcases j with j₁ | j₂
      · have hne : Fin.natAdd m i₂ ≠ Fin.castAdd k j₁ :=
          Fin.ne_of_val_ne (Nat.ne_of_gt (lt_of_lt_of_le j₁.isLt (Nat.le_add_right m i₂.val)))
        simp [rectDiagMatrix, hne]
      · rcases eq_or_ne i₂ j₂ with rfl | hij
        · simp [rectDiagMatrix]
        · simp [rectDiagMatrix, hij]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]
theorem det_rectEmbed {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n) (h : GL (Fin m) R) :
    Matrix.GeneralLinearGroup.det (rectEmbed hmn h) = Matrix.GeneralLinearGroup.det h :=
  Units.ext (det_rectDiagMatrix hmn h.val)
theorem rectEmbed_mem_mirabolicSubgroup {R : Type*} [CommRing R] {n m : ℕ} (hmn : m < n)
    (h : GL (Fin m) R) : rectEmbed (Nat.le_of_lt hmn) h ∈ mirabolicSubgroup R n := by
  rcases n with _ | r
  · exact absurd hmn (Nat.not_lt_zero m)
  · rw [mem_mirabolicSubgroup_succ_iff]
    have hnot : ¬ (r < m) := by omega
    exact ⟨fun j ↦ by simp [val_rectEmbed, rectDiagMatrix, hnot, (Fin.castSucc_ne_last j).symm],
      by simp [val_rectEmbed, rectDiagMatrix, hnot]⟩
/-- Rectangular unipotent radical $U_{n,m}(R)$ and horospherical radical $V_{n,r}(R)$. -/
def IsRectRadical {R : Type*} [Zero R] [One R] (n m : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  IsUpperUnipotent M ∧ ∀ i j : Fin n, i.val < m → j.val < m → M i j = if i = j then 1 else 0
theorem isRectRadical_one (R : Type*) [Zero R] [One R] (n m : ℕ) :
    IsRectRadical n m (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨isUpperUnipotent_one R n, fun _ _ _ _ ↦ Matrix.one_apply⟩
/-- Subgroup $U_{n,m}(R) \le \mathrm{GL}_n(R)$ of $(n, m)$-rectangular unipotent radical
  matrices. -/
def rectRadicalSubgroup (R : Type*) [CommRing R] (n m : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | IsRectRadical n m g.val}
  one_mem' := isRectRadical_one R n m
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, fun i j hi hj ↦ by
    change (a.val * b.val) i j = if i = j then 1 else 0
    rw [Matrix.mul_apply, sum_eq_single j]
    · rw [ha.2 i j hi hj, hb.1.1 j, mul_one]
    · intro k _ hkj
      by_cases hk : k.val < m
      · simp [hb.2 k j hk hj, hkj]
      · rw [hb.1.2 k j (Fin.lt_def.mpr (lt_of_lt_of_le hj (le_of_not_gt hk))), mul_zero]
    · exact fun hm ↦ absurd (mem_univ j) hm⟩
  inv_mem' {g} hg := ⟨hg.1.inv_gl, fun i j hi hj ↦ by
    have hrow : (g.val * (g⁻¹).val) i j = if i = j then 1 else 0 := by
      rw [Units.mul_inv, Matrix.one_apply]
    rw [Matrix.mul_apply, sum_eq_single i] at hrow
    · rwa [hg.1.1 i, one_mul] at hrow
    · intro k _ hki
      by_cases hk : k.val < m
      · simp [hg.2 i k hi hk, Ne.symm hki]
      · rw [hg.1.inv_gl.2 k j (Fin.lt_def.mpr (lt_of_lt_of_le hj (le_of_not_gt hk))), mul_zero]
    · exact fun hm ↦ absurd (mem_univ i) hm⟩
/-- Predicate cutting out the horospherical radical $V_{n,r}(R)$ at split $r$. -/
def IsHorosphericalRadical {R : Type*} [Zero R] [One R] (n r : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ¬ (i.val < r ∧ r ≤ j.val) → M i j = if i = j then 1 else 0
theorem isHorosphericalRadical_one (R : Type*) [Zero R] [One R] (n r : ℕ) :
    IsHorosphericalRadical n r (1 : Matrix (Fin n) (Fin n) R) := fun _ _ _ ↦ Matrix.one_apply
/-- Matrix in $V_{n,r}(R)$ with prescribed upper-right $r \times (n - r)$ block $B$. -/
def horosphericalMat {R : Type*} [Zero R] [One R] (n r : ℕ)
    (X : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val < r ∧ r ≤ j.val then X i j else if i = j then 1 else 0
theorem isHorosphericalRadical_horosphericalMat {R : Type*} [Zero R] [One R] (n r : ℕ)
    (X : Fin n → Fin n → R) : IsHorosphericalRadical n r (horosphericalMat n r X) :=
  fun i j h ↦ by simp [horosphericalMat, h]
theorem IsHorosphericalRadical.isUpperUnipotent {R : Type*} [Zero R] [One R] {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsHorosphericalRadical n r M) : IsUpperUnipotent M :=
  ⟨fun i ↦ by simpa using hM i i (by omega), fun i j hij ↦ by
    have hv : j.val < i.val := hij
    simpa [ne_of_gt hij] using hM i j (by omega)⟩
theorem IsHorosphericalRadical.isRectRadical {R : Type*} [Zero R] [One R] {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsHorosphericalRadical n m M) : IsRectRadical n m M :=
  ⟨hM.isUpperUnipotent, fun i j hi hj ↦ hM i j (by omega)⟩
/-- Horospherical unipotent radical subgroup $V_{n,r}(R) \le \mathrm{GL}_n(R)$. -/
def horosphericalSubgroup (R : Type*) [CommRing R] (n r : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | IsHorosphericalRadical n r g.val}
  one_mem' := isHorosphericalRadical_one R n r
  mul_mem' {a b} ha hb := fun i j hij ↦ by
    by_cases hi : i.val < r
    · exact ((rectRadicalSubgroup R n r).mul_mem ha.isRectRadical hb.isRectRadical).2 i j hi
        (by omega)
    · change (a.val * b.val) i j = if i = j then 1 else 0
      rw [Matrix.mul_apply, sum_eq_single i]
      · simp [ha i i (by omega), hb i j (by omega)]
      · exact fun k _ hki ↦ by simp [ha i k (by omega), Ne.symm hki]
      · exact fun hm ↦ absurd (mem_univ i) hm
  inv_mem' {g} hg := fun i j hij ↦ by
    by_cases hi : i.val < r
    · exact ((rectRadicalSubgroup R n r).inv_mem hg.isRectRadical).2 i j hi (by omega)
    · have hrow : (g.val * (g⁻¹).val) i j = if i = j then 1 else 0 := by
        rw [Units.mul_inv, Matrix.one_apply]
      rw [Matrix.mul_apply, sum_eq_single i] at hrow
      · simpa [hg i i (by omega)] using hrow
      · exact fun k _ hki ↦ by simp [hg i k (by omega), Ne.symm hki]
      · exact fun hm ↦ absurd (mem_univ i) hm
theorem horosphericalSubgroup_le_rectRadicalSubgroup (R : Type*) [CommRing R] (n m : ℕ) :
    horosphericalSubgroup R n m ≤ rectRadicalSubgroup R n m := fun _ hg ↦ hg.isRectRadical
theorem rectRadicalSubgroup_le_upperUnipotentSubgroup (R : Type*) [CommRing R] (n m : ℕ) :
    rectRadicalSubgroup R n m ≤ upperUnipotentSubgroup R n := fun _ hg ↦ hg.1
theorem rectRadicalSubgroup_self_eq_bot (R : Type*) [CommRing R] (n : ℕ) :
    rectRadicalSubgroup R n n = ⊥ := Subgroup.ext fun g ↦ by
  rw [Subgroup.mem_bot]
  exact ⟨fun hg ↦ Units.ext (Matrix.ext fun i j ↦ by
    simpa [Matrix.one_apply] using hg.2 i j i.isLt j.isLt), fun h ↦ h ▸ one_mem _⟩
theorem rectRadicalSubgroup_eq_upperUnipotent_of_le_one (R : Type*) [CommRing R] (n : ℕ)
    {m : ℕ} (hm : m ≤ 1) : rectRadicalSubgroup R n m = upperUnipotentSubgroup R n :=
  Subgroup.ext fun _ ↦ ⟨fun hg ↦ hg.1, fun hg ↦ ⟨hg, fun i j hi hj ↦ by
    obtain rfl : i = j := Fin.ext (by omega)
    simp [hg.1 i]⟩⟩
lemma conj_rectEmbed_val_apply {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (h : GL (Fin m) R) {u : Matrix (Fin n) (Fin n) R} (hu : IsRectRadical n m u) (i j : Fin n) :
    (rectDiagMatrix n h.val * u * rectDiagMatrix n (h⁻¹).val) i j =
      if hi : i.val < m then
        if j.val < m then (if i = j then 1 else 0)
        else ∑ k : Fin m, h.val ⟨i.val, hi⟩ k * u (Fin.castLE hmn k) j
      else u i j := by
  rw [mul_rectDiagMatrix_apply hmn]
  by_cases hj : j.val < m
  · simp only [hj, ↓reduceDIte, ↓reduceIte]
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      have h1 : ∀ k : Fin m, (rectDiagMatrix n h.val * u) i (Fin.castLE hmn k) =
          h.val ⟨i.val, hi⟩ k := fun k ↦ by
        rw [rectDiagMatrix_mul_apply hmn]
        simp only [hi, ↓reduceDIte]
        rw [sum_eq_single k]
        · simp [hu.1.1]
        · exact fun s _ hsk ↦ by simp [hu.2 (Fin.castLE hmn s) (Fin.castLE hmn k) s.isLt k.isLt,
            (Fin.castLE_injective hmn).ne hsk]
        · exact fun hm ↦ absurd (mem_univ k) hm
      have hinv : ∑ k : Fin m, h.val ⟨i.val, hi⟩ k * (h⁻¹).val k ⟨j.val, hj⟩ =
          (1 : Matrix (Fin m) (Fin m) R) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        rw [← Matrix.mul_apply, Units.mul_inv]
      simp_rw [h1]
      rw [hinv, Matrix.one_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, Fin.ext_iff, Fin.val_ne_of_ne hij]
    · simp only [hi, ↓reduceDIte]
      rw [hu.1.2 i j (Fin.lt_def.mpr (lt_of_lt_of_le hj (le_of_not_gt hi)))]
      refine sum_eq_zero fun k _ ↦ ?_
      rw [rectDiagMatrix_mul_apply hmn]
      simp [hi, hu.1.2 i (Fin.castLE hmn k) (Fin.lt_def.mpr (lt_of_lt_of_le k.isLt
        (le_of_not_gt hi)))]
  · simp [hj, rectDiagMatrix_mul_apply hmn]
theorem rectEmbed_conj_mem_rectRadicalSubgroup {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (h : GL (Fin m) R) {u : GL (Fin n) R} (hu : u ∈ rectRadicalSubgroup R n m) :
    MulAut.conj (rectEmbed hmn h) u ∈ rectRadicalSubgroup R n m := by
  change IsRectRadical n m (rectDiagMatrix n h.val * u.val * rectDiagMatrix n (h⁻¹).val)
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i j hi hj ↦ ?_⟩
  · rw [conj_rectEmbed_val_apply hmn h hu i i]
    by_cases hi : i.val < m
    · simp [hi]
    · simp [hi, hu.1.1 i]
  · rw [conj_rectEmbed_val_apply hmn h hu i j]
    by_cases hi : i.val < m
    · simp [hi, lt_trans (Fin.lt_def.mp hij) hi, ne_of_gt hij]
    · simp [hi, hu.1.2 i j hij]
  · rw [conj_rectEmbed_val_apply hmn h hu i j]
    simp [hi, hj]
lemma rectEmbed_mem_upperUnipotentSubgroup {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (nm : upperUnipotentSubgroup R m) : rectEmbed hmn nm.1 ∈ upperUnipotentSubgroup R n := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i.val < m
    · simp [val_rectEmbed, rectDiagMatrix, hi, nm.2.1 ⟨i.val, hi⟩]
    · simp [val_rectEmbed, rectDiagMatrix, hi]
  · by_cases hi : i.val < m
    · have hj : j.val < m := lt_trans (Fin.lt_def.mp hij) hi
      simp [val_rectEmbed, rectDiagMatrix, hi, hj,
        nm.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hij))]
    · simp [val_rectEmbed, rectDiagMatrix, hi, ne_of_gt hij]
/-- Unique factorization $N_n(R) = U_{n,m}(R) \rtimes \iota_{n,m}(N_m(R))$ ($m \le n$). -/
theorem existsUnique_upperUnipotent_mul_decomp {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (g : upperUnipotentSubgroup R n) :
    ∃! p : rectRadicalSubgroup R n m × upperUnipotentSubgroup R m,
      p.1.1 * rectEmbed hmn p.2.1 = g.1 := by
  have htop : IsUpperUnipotent (Matrix.of fun i j : Fin m ↦
      g.1.val (Fin.castLE hmn i) (Fin.castLE hmn j)) :=
    ⟨fun _ ↦ g.2.1 _, fun _ _ hij ↦ g.2.2 _ _ (Fin.lt_def.mpr hij)⟩
  let nm : upperUnipotentSubgroup R m := ⟨htop.toGL, htop⟩
  let u_gl := g.1 * (rectEmbed hmn nm.1)⁻¹
  have hu_mem : u_gl ∈ rectRadicalSubgroup R n m := ⟨(upperUnipotentSubgroup R n).mul_mem g.2
    ((upperUnipotentSubgroup R n).inv_mem (rectEmbed_mem_upperUnipotentSubgroup hmn nm)),
    fun i j hi hj ↦ by
      change (g.1.val * rectDiagMatrix n (nm.1⁻¹).val) i j = _
      rw [mul_rectDiagMatrix_apply hmn]
      simp only [hj, ↓reduceDIte]
      have hinv : ∑ k : Fin m, g.1.val i (Fin.castLE hmn k) * (nm.1⁻¹).val k ⟨j.val, hj⟩ =
          (1 : Matrix (Fin m) (Fin m) R) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        change ∑ k : Fin m, nm.1.val ⟨i.val, hi⟩ k * (nm.1⁻¹).val k ⟨j.val, hj⟩ = _
        rw [← Matrix.mul_apply, Units.mul_inv]
      rw [hinv, Matrix.one_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, Fin.ext_iff, Fin.val_ne_of_ne hij]⟩
  refine ⟨(⟨u_gl, hu_mem⟩, nm), by simp [u_gl], fun ⟨u', nm'⟩ hprod ↦ ?_⟩
  have hnm_eq : nm' = nm := Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    have h1 := congrArg (fun x : GL (Fin n) R ↦ x.val (Fin.castLE hmn i) (Fin.castLE hmn j)) hprod
    simp only [Units.val_mul, val_rectEmbed, mul_rectDiagMatrix_apply hmn, Fin.val_castLE,
      j.isLt, ↓reduceDIte] at h1
    rw [sum_eq_single i] at h1
    · rwa [u'.2.1.1, one_mul] at h1
    · exact fun k _ hki ↦ by simp [u'.2.2 (Fin.castLE hmn i) (Fin.castLE hmn k) i.isLt k.isLt,
        (Fin.castLE_injective hmn).ne (Ne.symm hki)]
    · exact fun hm ↦ absurd (mem_univ i) hm))
  subst hnm_eq
  exact Prod.ext (Subtype.ext (by simp [u_gl, ← hprod])) rfl
theorem superdiagTrace_rectRadical_mul_rectEmbed {R : Type*} [CommRing R] {n m : ℕ}
    (hmn : m ≤ n) (u : rectRadicalSubgroup R n m) (nm : upperUnipotentSubgroup R m) :
    superdiagTrace (u.1.val * (rectEmbed hmn nm.1).val) =
      superdiagTrace u.1.val + superdiagTrace nm.1.val := by
  rw [superdiagTrace_mul_of_isUpperUnipotent u.2.1 (rectEmbed_mem_upperUnipotentSubgroup hmn nm)]
  congr 1
  unfold superdiagTrace
  rw [sum_fin_lt_of_ge_zero hmn _ (fun i hge ↦ by
    split_ifs with hlt
    · have hne : i ≠ ⟨i.val + 1, hlt⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))
      simp [val_rectEmbed, rectDiagMatrix, hge, hne]
    · rfl)]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val + 1 < m
  · simp [val_rectEmbed, rectDiagMatrix, i.isLt, hi, lt_of_lt_of_le hi hmn]
  · split_ifs
    · simp [val_rectEmbed, rectDiagMatrix, i.isLt, hi]
    · rfl
theorem whittakerChar_rectRadical_mul_rectEmbed {R : Type*} [CommRing R] {n m : ℕ}
    (hmn : m ≤ n) (ψ : AddChar R ℂ) (u : rectRadicalSubgroup R n m)
    (nm : upperUnipotentSubgroup R m) :
    whittakerChar n ψ ⟨u.1 * rectEmbed hmn nm.1,
      (upperUnipotentSubgroup R n).mul_mem u.2.1 (rectEmbed_mem_upperUnipotentSubgroup hmn nm)⟩ =
      whittakerChar n ψ ⟨u.1, u.2.1⟩ * whittakerChar m ψ nm := by
  change ψ (superdiagTrace (u.1.val * (rectEmbed hmn nm.1).val)) =
    ψ (superdiagTrace u.1.val) * ψ (superdiagTrace nm.1.val)
  rw [superdiagTrace_rectRadical_mul_rectEmbed hmn u nm, AddChar.map_add_eq_mul]
/-- Column unipotent radical element $u_m(v) = \begin{pmatrix} I_m & v \\ 0 & 1 \end{pmatrix}$. -/
def mirabolicRadMat {R : Type*} [Zero R] [One R] {m : ℕ} (v : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  horosphericalMat (m + 1) m (fun i _ ↦ if hi : i.val < m then v ⟨i.val, hi⟩ else 0)
private lemma mirabolicRadMat_apply_mul {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin (m + 1)) :
    (mirabolicRadMat v * M) i j =
      if hi : i.val < m then M i j + v ⟨i.val, hi⟩ * M (Fin.last m) j else M i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · simp only [Fin.val_castSucc, i'.isLt, ↓reduceDIte]
    rw [sum_eq_single i']
    · simp [mirabolicRadMat, horosphericalMat, not_le_of_gt i'.isLt]
    · exact fun k _ hki ↦ by simp [mirabolicRadMat, horosphericalMat, not_le_of_gt k.isLt,
        Fin.castSucc_inj.not.mpr (Ne.symm hki)]
    · exact fun hm ↦ absurd (mem_univ _) hm
  · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
    rw [sum_eq_zero fun x _ ↦ by simp [mirabolicRadMat, horosphericalMat,
      (Fin.castSucc_ne_last x).symm], zero_add]
    simp [mirabolicRadMat, horosphericalMat]
@[scoped simp] lemma mirabolicRadMat_zero (R : Type*) [Zero R] [One R] (m : ℕ) :
    mirabolicRadMat (0 : Fin m → R) = 1 := Matrix.ext fun i j ↦ by
  rw [Matrix.one_apply]
  by_cases h : i.val < m ∧ m ≤ j.val
  · simp [mirabolicRadMat, horosphericalMat, h.1, h.2,
      show i ≠ j from Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le h.1 h.2))]
  · simp [mirabolicRadMat, horosphericalMat, h]
lemma mirabolicRadMat_mul {R : Type*} [CommRing R] {m : ℕ} (v w : Fin m → R) :
    mirabolicRadMat v * mirabolicRadMat w = mirabolicRadMat (v + w) := Matrix.ext fun i j ↦ by
  rw [mirabolicRadMat_apply_mul]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [i'.isLt, mirabolicRadMat, horosphericalMat, not_le_of_gt j'.isLt,
        (Fin.castSucc_ne_last j').symm]
    · simp [i'.isLt, mirabolicRadMat, horosphericalMat, add_comm]
  · simp [mirabolicRadMat, horosphericalMat]
/-- Elementary mirabolic radical element $\nu_m(v) \in \mathrm{GL}_{m+1}(R)$ for $v \in R^m$. -/
def mirabolicRadVec {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) : GL (Fin (m + 1)) R :=
  ⟨mirabolicRadMat v, mirabolicRadMat (-v),
    by rw [mirabolicRadMat_mul, add_neg_cancel, mirabolicRadMat_zero],
    by rw [mirabolicRadMat_mul, neg_add_cancel, mirabolicRadMat_zero]⟩
@[scoped simp] lemma mirabolicRadVec_add {R : Type*} [CommRing R] {m : ℕ} (v w : Fin m → R) :
    mirabolicRadVec (v + w) = mirabolicRadVec v * mirabolicRadVec w :=
  Units.ext (mirabolicRadMat_mul v w).symm
@[scoped simp] lemma mirabolicRadVec_zero (R : Type*) [CommRing R] (m : ℕ) :
    mirabolicRadVec (0 : Fin m → R) = 1 := Units.ext (mirabolicRadMat_zero R m)
theorem mirabolicRadVec_mem_rectRadicalSubgroup {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    mirabolicRadVec v ∈ rectRadicalSubgroup R (m + 1) m :=
  (isHorosphericalRadical_horosphericalMat (m + 1) m _).isRectRadical
theorem superdiagTrace_mirabolicRadVec {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    superdiagTrace (mirabolicRadVec v).val = dotProduct (bottomBasisVec R m) v := by
  change ∑ i : Fin (m + 1),
      (if h : i.val + 1 < m + 1 then mirabolicRadMat v i ⟨i.val + 1, h⟩ else 0) =
    ∑ i : Fin m, bottomBasisVec R m i * v i
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi1 : i.castSucc.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
  simp only [hi1, ↓reduceDIte]
  dsimp only [mirabolicRadMat, horosphericalMat, Matrix.of_apply]
  by_cases him : i.val + 1 = m
  · simp [Fin.val_castSucc, bottomBasisVec, him, i.isLt]
  · have hlt := i.isLt
    have hnot : ¬ (m ≤ i.val + 1) := by omega
    simp [Fin.val_castSucc, bottomBasisVec, him, i.isLt, hnot, Fin.ext_iff]
theorem rectEmbed_conj_mirabolicRadVec {R : Type*} [CommRing R] {m : ℕ}
    (h : GL (Fin m) R) (v : Fin m → R) :
    MulAut.conj (rectEmbed (Nat.le_succ m) h) (mirabolicRadVec v) =
      mirabolicRadVec (Matrix.mulVec h.val v) := Units.ext (Matrix.ext fun i j ↦ by
  change (rectDiagMatrix (m + 1) h.val * (mirabolicRadVec v).val *
    rectDiagMatrix (m + 1) (h⁻¹).val) i j = mirabolicRadMat (Matrix.mulVec h.val v) i j
  rw [conj_rectEmbed_val_apply (Nat.le_succ m) h (mirabolicRadVec_mem_rectRadicalSubgroup v)]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rcases eq_or_ne i' j' with rfl | hij
      · simp [i'.isLt, mirabolicRadMat, horosphericalMat]
      · simp [i'.isLt, j'.isLt, hij, mirabolicRadMat, horosphericalMat]
    · simp [i'.isLt, mirabolicRadVec, mirabolicRadMat, horosphericalMat, Matrix.mulVec, dotProduct]
  · simp [mirabolicRadVec, mirabolicRadMat, horosphericalMat])
theorem mirabolic_eq_radVec_mul_rectEmbed {R : Type*} [CommRing R] {m : ℕ}
    {p : GL (Fin (m + 1)) R} (hp : p ∈ mirabolicSubgroup R (m + 1)) :
    ∃! q : (Fin m → R) × GL (Fin m) R,
      mirabolicRadVec q.1 * rectEmbed (Nat.le_succ m) q.2 = p := by
  have hp_inv := (mem_mirabolicSubgroup_succ_iff p⁻¹).mp ((mirabolicSubgroup R (m + 1)).inv_mem hp)
  rw [mem_mirabolicSubgroup_succ_iff] at hp
  let topBlk : Matrix (Fin (m + 1)) (Fin (m + 1)) R → Matrix (Fin m) (Fin m) R :=
    fun M ↦ Matrix.of fun i j ↦ M i.castSucc j.castSucc
  have hmul_blk : ∀ (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      (∀ j : Fin m, N (Fin.last m) j.castSucc = 0) → M * N = 1 → topBlk M * topBlk N = 1 :=
    fun M N hN hMN ↦ Matrix.ext fun i j ↦ by
      simpa [topBlk, Matrix.mul_apply, Fin.sum_univ_castSucc, hN j, Matrix.one_apply,
        Fin.castSucc_inj] using congrArg (fun X ↦ X i.castSucc j.castSucc) hMN
  let h : GL (Fin m) R := ⟨topBlk p.val, topBlk (p⁻¹).val,
    hmul_blk _ _ hp_inv.1 (Units.mul_inv p), hmul_blk _ _ hp.1 (Units.inv_mul p)⟩
  let v : Fin m → R := fun i ↦ p.val i.castSucc (Fin.last m)
  refine ⟨(v, h), Units.ext (Matrix.ext fun i j ↦ ?_), fun ⟨v', h'⟩ hq ↦ ?_⟩
  · change (mirabolicRadMat v * rectDiagMatrix (m + 1) h.val) i j = p.val i j
    rw [mirabolicRadMat_apply_mul]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [i'.isLt, j'.isLt, rectDiagMatrix, (Fin.castSucc_ne_last j').symm, h, topBlk]
      · simp [i'.isLt, rectDiagMatrix, v]
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [rectDiagMatrix, (Fin.castSucc_ne_last j').symm, hp.1 j']
      · simp [rectDiagMatrix, hp.2]
  · refine Prod.ext (funext fun i ↦ ?_) (Units.ext (Matrix.ext fun i j ↦ ?_))
    · simpa [Units.val_mul, val_rectEmbed, mirabolicRadVec, mirabolicRadMat_apply_mul,
        rectDiagMatrix, i.isLt] using
        congrArg (fun g : GL (Fin (m + 1)) R ↦ g.val i.castSucc (Fin.last m)) hq
    · have h1 := congrArg (fun g : GL (Fin (m + 1)) R ↦ g.val i.castSucc j.castSucc) hq
      change (mirabolicRadMat v' * rectDiagMatrix (m + 1) h'.val) i.castSucc j.castSucc =
        h.val i j at h1
      rw [mirabolicRadMat_apply_mul] at h1
      simpa [rectDiagMatrix, i.isLt, j.isLt, Fin.castSucc_ne_last j,
        (Fin.castSucc_ne_last j).symm] using h1
theorem exists_gl_bottomRow_eq_of_ne_zero {F : Type*} [Field F] {k : ℕ}
    {ξ : Fin k → F} (hξ : ξ ≠ 0) :
    ∃ γ : GL (Fin k) F, Matrix.vecMul (bottomBasisVec F k) γ.val = ξ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  rcases k with _ | r
  · exact Fin.elim0 j₀
  · let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap j₀ (Fin.last r)
    let M₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
      Matrix.of fun i j ↦ if i = Fin.last r then ξ (σ j) else if i = j then 1 else 0
    have hM₀_low : M₀.IsLowerTriangular := fun i j hij ↦ by
      have hij' : i < j := hij
      simp [M₀, ne_of_lt (lt_of_lt_of_le hij' (Fin.le_last j)), ne_of_lt hij']
    have hM₀_det : M₀.det = ξ j₀ := by
      rw [Matrix.det_of_isLowerTriangular M₀ hM₀_low, Fin.prod_univ_castSucc,
        prod_eq_one (fun i _ ↦ by simp [M₀, Fin.castSucc_ne_last]), one_mul]
      simp [M₀, σ]
    let γ₀ : GL (Fin (r + 1)) F := Matrix.GeneralLinearGroup.mk'' M₀ (hM₀_det ▸ Ne.isUnit hj₀)
    have hP_sq : (Matrix.of fun a b : Fin (r + 1) ↦ if a = σ b then (1 : F) else 0) *
        (Matrix.of fun a b : Fin (r + 1) ↦ if a = σ b then (1 : F) else 0) = 1 :=
      Matrix.ext fun a b ↦ by
        rw [Matrix.mul_apply, Matrix.one_apply, sum_eq_single (σ a)]
        · simp [σ, Equiv.swap_apply_self]
        · exact fun c _ hca ↦ by simp [show a ≠ σ c from fun heq ↦
            hca (heq ▸ (Equiv.swap_apply_self j₀ (Fin.last r) c).symm)]
        · exact fun hm ↦ absurd (mem_univ _) hm
    let Pσ : GL (Fin (r + 1)) F := ⟨_, _, hP_sq, hP_sq⟩
    refine ⟨γ₀ * Pσ, funext fun j ↦ ?_⟩
    change Matrix.vecMul (bottomBasisVec F (r + 1)) (M₀ * Pσ.val) j = ξ j
    rw [vecMul_bottomBasisVec_succ, Matrix.mul_apply, sum_eq_single (σ j)]
    · simp [M₀, Pσ, σ]
    · exact fun c _ hcj ↦ by simp [Pσ, hcj]
    · exact fun hm ↦ absurd (mem_univ _) hm
theorem mirabolicSubgroup_two_noncomm : ∃ a b : mirabolicSubgroup ℤ 2, a * b ≠ b * a := by
  let a_gl : GL (Fin 2) ℤ := mirabolicRadVec (fun _ ↦ (1 : ℤ))
  have h_inv : (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℤ)) * (Matrix.of fun _ _ ↦ (-1 : ℤ)) = 1 :=
    Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
  let b_gl : GL (Fin 2) ℤ := rectEmbed (Nat.le_succ 1) ⟨_, _, h_inv, h_inv⟩
  refine ⟨⟨a_gl, upperUnipotentSubgroup_le_mirabolicSubgroup ℤ 2
    (rectRadicalSubgroup_le_upperUnipotentSubgroup ℤ 2 1 (mirabolicRadVec_mem_rectRadicalSubgroup
      _))⟩, ⟨b_gl, rectEmbed_mem_mirabolicSubgroup (by norm_num : 1 < 2) _⟩, fun hc ↦ ?_⟩
  have h01 := congrArg (fun x : mirabolicSubgroup ℤ 2 ↦ x.1.val 0 1) hc
  simp [a_gl, b_gl, val_rectEmbed, mirabolicRadVec, mirabolicRadMat, horosphericalMat,
    rectDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01
theorem upperUnipotentSubgroup_three_noncomm :
    ∃ u v : upperUnipotentSubgroup ℤ 3, u * v ≠ v * u := by
  let E01 := horosphericalMat 3 1 (fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0)
  let E12 := horosphericalMat 3 2 (fun i j : Fin 3 ↦ if i = 1 ∧ j = 2 then (1 : ℤ) else 0)
  have h01 := (isHorosphericalRadical_horosphericalMat 3 1
    (fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0)).isUpperUnipotent
  have h12 := (isHorosphericalRadical_horosphericalMat 3 2
    (fun i j : Fin 3 ↦ if i = 1 ∧ j = 2 then (1 : ℤ) else 0)).isUpperUnipotent
  refine ⟨⟨h01.toGL, h01⟩, ⟨h12.toGL, h12⟩, fun hcomm ↦ ?_⟩
  have h02 := congrArg (fun x : upperUnipotentSubgroup ℤ 3 ↦ x.1.val 0 2) hcomm
  change (E01 * E12) 0 2 = (E12 * E01) 0 2 at h02
  simp [E01, E12, horosphericalMat, Matrix.mul_apply, Fin.sum_univ_three] at h02
theorem exists_sl2_not_mem_mirabolicSubgroup :
    ∃ w : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Matrix.SpecialLinearGroup.toGL w ∉ mirabolicSubgroup ℤ 2 := by
  let W : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 1 then -1 else 0) else (if j = 0 then 1 else 0)
  refine ⟨⟨W, by simp [W, Matrix.det_fin_two]⟩, ?_⟩
  rw [mem_mirabolicSubgroup_succ_iff]
  exact fun ⟨h0, _⟩ ↦ one_ne_zero (h0 0)

/-- Bijection $R^r \simeq U_{r+1,r}(R)$ sending $v \mapsto \nu_r(v)$. -/
noncomputable def mirabolicRadVecEquiv (R : Type*) [CommRing R] (r : ℕ) :
    (Fin r → R) ≃ rectRadicalSubgroup R (r + 1) r :=
  Equiv.ofBijective (fun v ↦ ⟨mirabolicRadVec v, mirabolicRadVec_mem_rectRadicalSubgroup v⟩) ⟨by
    intro v₁ v₂ heq
    ext i
    simpa [mirabolicRadVec, mirabolicRadMat, horosphericalMat, i.isLt] using
      congrArg (fun u : rectRadicalSubgroup R (r + 1) r ↦ u.1.val i.castSucc (Fin.last r)) heq, by
    intro u
    obtain ⟨⟨v, h⟩, hvh, _⟩ := mirabolic_eq_radVec_mul_rectEmbed
      (upperUnipotentSubgroup_le_mirabolicSubgroup R (r + 1) u.2.1)
    have hh1 : h = 1 := Units.ext (Matrix.ext fun i j ↦ by
      have h1 := congrArg (fun g : GL (Fin (r + 1)) R ↦ g.val i.castSucc j.castSucc) hvh
      change (mirabolicRadMat v * rectDiagMatrix (r + 1) h.val) i.castSucc j.castSucc =
        u.1.val i.castSucc j.castSucc at h1
      rw [mirabolicRadMat_apply_mul, u.2.2 i.castSucc j.castSucc i.isLt j.isLt] at h1
      simpa [rectDiagMatrix, i.isLt, j.isLt, (Fin.castSucc_ne_last j).symm, Matrix.one_apply,
        Fin.castSucc_inj] using h1)
    exact ⟨v, Subtype.ext (by simpa [hh1] using hvh)⟩⟩
/-- Step decomposition $U_{n, r+1}(R) \times R^r \simeq U_{n, r}(R)$ for $r + 1 \le n$. -/
noncomputable def rectRadicalStepEquiv (R : Type*) [CommRing R] {n r : ℕ}
    (hrn : r + 1 ≤ n) :
    rectRadicalSubgroup R n (r + 1) × (Fin r → R) ≃ rectRadicalSubgroup R n r :=
  Equiv.ofBijective (fun p ↦ ⟨p.1.1 * rectEmbed hrn (mirabolicRadVec p.2), by
    refine ⟨(upperUnipotentSubgroup R n).mul_mem p.1.2.1
      (rectEmbed_mem_upperUnipotentSubgroup hrn ⟨mirabolicRadVec p.2,
        (mirabolicRadVec_mem_rectRadicalSubgroup p.2).1⟩), fun i j hi hj ↦ ?_⟩
    change (p.1.1.val * rectDiagMatrix n (mirabolicRadMat p.2)) i j = _
    have hj1 : j.val < r + 1 := Nat.lt_succ_of_lt hj
    rw [mul_rectDiagMatrix_apply hrn]
    simp only [hj1, ↓reduceDIte]
    rw [sum_eq_single ⟨i.val, Nat.lt_succ_of_lt hi⟩]
    · have hci : Fin.castLE hrn ⟨i.val, Nat.lt_succ_of_lt hi⟩ = i := Fin.ext rfl
      rw [hci, p.1.2.2 i i (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi)]
      simp [mirabolicRadMat, horosphericalMat, not_le_of_gt hj, Fin.ext_iff]
    · exact fun k _ hki ↦ by simp [p.1.2.2 i (Fin.castLE hrn k) (Nat.lt_succ_of_lt hi) k.isLt,
        show i ≠ Fin.castLE hrn k from fun heq ↦
          hki (Fin.ext (by simpa using (congrArg Fin.val heq).symm))]
    · exact fun hm ↦ absurd (mem_univ _) hm⟩) ⟨by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have hm1 := (upperUnipotentSubgroup R n).mul_mem u₁.2.1
      (rectEmbed_mem_upperUnipotentSubgroup hrn ⟨mirabolicRadVec v₁,
        (mirabolicRadVec_mem_rectRadicalSubgroup v₁).1⟩)
    let p₁ : rectRadicalSubgroup R n (r + 1) × upperUnipotentSubgroup R (r + 1) :=
      (u₁, ⟨mirabolicRadVec v₁, (mirabolicRadVec_mem_rectRadicalSubgroup v₁).1⟩)
    let p₂ : rectRadicalSubgroup R n (r + 1) × upperUnipotentSubgroup R (r + 1) :=
      (u₂, ⟨mirabolicRadVec v₂, (mirabolicRadVec_mem_rectRadicalSubgroup v₂).1⟩)
    have hp₂ : p₂.1.1 * rectEmbed hrn p₂.2.1 = u₁.1 * rectEmbed hrn (mirabolicRadVec v₁) :=
      (congrArg Subtype.val heq).symm
    have hpair := (existsUnique_upperUnipotent_mul_decomp hrn ⟨_, hm1⟩).unique
      (y₁ := p₁) (y₂ := p₂) rfl hp₂
    have hu_eq : u₁ = u₂ := congrArg Prod.fst hpair
    have hv_eq : v₁ = v₂ :=
      (mirabolicRadVecEquiv R r).injective (Subtype.ext (congrArg (fun q ↦ q.2.1) hpair))
    exact Prod.ext hu_eq hv_eq, by
    intro u
    obtain ⟨⟨u', nr1⟩, hprod, _⟩ := existsUnique_upperUnipotent_mul_decomp hrn ⟨u.1, u.2.1⟩
    have hnr1_rad : nr1.1 ∈ rectRadicalSubgroup R (r + 1) r := ⟨nr1.2, fun i j hi hj ↦ by
      have h1 := congrArg (fun g : GL (Fin n) R ↦ g.val (Fin.castLE hrn i) (Fin.castLE hrn j)) hprod
      simp only [Units.val_mul, val_rectEmbed, mul_rectDiagMatrix_apply hrn, Fin.val_castLE,
        j.isLt, ↓reduceDIte] at h1
      rw [sum_eq_single i] at h1
      · rw [u'.2.1.1, one_mul, u.2.2 _ _ hi hj] at h1
        simpa [Fin.castLE_inj] using h1
      · exact fun k _ hki ↦ by simp [u'.2.2 (Fin.castLE hrn i) (Fin.castLE hrn k) i.isLt k.isLt,
          (Fin.castLE_injective hrn).ne (Ne.symm hki)]
      · exact fun hm ↦ absurd (mem_univ i) hm⟩
    let v := (mirabolicRadVecEquiv R r).symm ⟨nr1.1, hnr1_rad⟩
    have hv : mirabolicRadVec v = nr1.1 :=
      congrArg Subtype.val ((mirabolicRadVecEquiv R r).apply_symm_apply ⟨nr1.1, hnr1_rad⟩)
    refine ⟨(u', v), Subtype.ext ?_⟩
    change u'.1 * rectEmbed hrn (mirabolicRadVec v) = u.1
    rw [hv, hprod]⟩

/-! ### 2. Mirabolic Epstein–Eisenstein Series and Equal-Rank Whittaker Unfolding -/

/-- Gaussian rapid decay condition $\|\Phi(x)\| \le C \exp(-a \sum_i x_i^2)$ on $\mathbb{R}^n$. -/
def HasGaussianDecay {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℝ, 0 < a ∧ ∀ x : Fin n → ℝ,
    ‖Φ x‖ ≤ C * Real.exp (-a * ∑ i : Fin n, (x i) ^ 2)
/-- Standard Gaussian probe $\Phi_{\mathrm{std}}(x) = \exp(-\pi \sum_i x_i^2)$ on $\mathbb{R}^n$. -/
noncomputable def stdGaussianSection (n : ℕ) (x : Fin n → ℝ) : ℂ :=
  (Real.exp (-Real.pi * ∑ i : Fin n, (x i) ^ 2) : ℝ)
theorem hasGaussianDecay_stdGaussianSection (n : ℕ) : HasGaussianDecay (stdGaussianSection n) :=
  ⟨1, zero_le_one, Real.pi, Real.pi_pos, fun x ↦ by
    rw [stdGaussianSection, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]⟩
theorem hasGaussianDecay_zero (n : ℕ) : HasGaussianDecay (0 : (Fin n → ℝ) → ℂ) :=
  ⟨0, le_rfl, 1, zero_lt_one, fun _ ↦ by simp⟩
theorem hasGaussianDecay_smul {n : ℕ} {Φ : (Fin n → ℝ) → ℂ} (c : ℂ)
    (hΦ : HasGaussianDecay Φ) : HasGaussianDecay (fun x ↦ c * Φ x) := by
  obtain ⟨C, hC, a, ha, hbd⟩ := hΦ
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, a, ha, fun x ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg c)
/-- Scalar-extension homomorphism $\mathrm{GL}_n(\mathbb{Z}) \to \mathrm{GL}_n(\mathbb{R})$. -/
noncomputable def glIntToReal (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℝ :=
  Units.map (RingHom.mapMatrix (Int.castRingHom ℝ)).toMonoidHom
private lemma abs_det_glIntToReal (n : ℕ) (γ : GL (Fin n) ℤ) :
    |(glIntToReal n γ).val.det| = 1 := by
  have hcast : (glIntToReal n γ).val.det = (γ.val.det : ℝ) := by
    simpa [glIntToReal] using (RingHom.map_det (Int.castRingHom ℝ) γ.val).symm
  rcases Int.isUnit_iff.mp γ.det.isUnit with h1 | hm1
  · have h1' : γ.val.det = 1 := h1
    simp [hcast, h1']
  · have hm1' : γ.val.det = -1 := hm1
    simp [hcast, hm1']
/-- Mirabolic Eisenstein seed section $|\det g|^s \Phi(e_n^T g)$ on $\mathrm{GL}_n(\mathbb{R})$. -/
noncomputable def mirabolicSeedSection {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    (g : GL (Fin n) ℝ) : ℂ :=
  ((|g.val.det| : ℝ) : ℂ) ^ s * Φ (Matrix.vecMul (bottomBasisVec ℝ n) g.val)
private lemma cast_vecMul_bottomBasisVec {n : ℕ} (γ : GL (Fin n) ℤ) :
    Matrix.vecMul (bottomBasisVec ℝ n) (glIntToReal n γ).val =
      fun j ↦ ((Matrix.vecMul (bottomBasisVec ℤ n) γ.val j : ℤ) : ℝ) := funext fun j ↦ by
  simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val + 1 = n
  · simp [bottomBasisVec, hi, glIntToReal]
  · simp [bottomBasisVec, hi]
theorem mirabolicSeedSection_left_inv {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    {γ : GL (Fin n) ℤ} (hγ : γ ∈ mirabolicSubgroup ℤ n) (g : GL (Fin n) ℝ) :
    mirabolicSeedSection Φ s (glIntToReal n γ * g) = mirabolicSeedSection Φ s g := by
  unfold mirabolicSeedSection
  have hdet : |(glIntToReal n γ * g).val.det| = |g.val.det| := by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_glIntToReal, one_mul]
  have hvec : Matrix.vecMul (bottomBasisVec ℝ n) (glIntToReal n γ).val = bottomBasisVec ℝ n := by
    rw [cast_vecMul_bottomBasisVec, hγ]
    exact funext fun j ↦ by
      by_cases hj : j.val + 1 = n
      · simp [bottomBasisVec, hj]
      · simp [bottomBasisVec, hj]
  rw [hdet, Units.val_mul, ← Matrix.vecMul_vecMul, hvec]
/-- Mirabolic Epstein series $|\det g|^s \sum_{v \in \mathbb{Z}^n \setminus \{0\}} \Phi(v^T g)$. -/
noncomputable def mirabolicEpsteinSeries {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    (g : GL (Fin n) ℝ) : ℂ :=
  ((|g.val.det| : ℝ) : ℂ) ^ s *
    ∑' v : {v : Fin n → ℤ // v ≠ 0}, Φ (Matrix.vecMul (fun i ↦ (v.1 i : ℝ)) g.val)
/-- Left-$P_n(\mathbb{Z})$ coset equivalence on $\mathrm{GL}_n(\mathbb{Z})$ via bottom-row
  equality. -/
def mirabolicRightSetoid (n : ℕ) : Setoid (GL (Fin n) ℤ) where
  r γ₁ γ₂ := Matrix.vecMul (bottomBasisVec ℤ n) γ₁.val = Matrix.vecMul (bottomBasisVec ℤ n) γ₂.val
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Coset quotient $P_n(\mathbb{Z}) \backslash \mathrm{GL}_n(\mathbb{Z})$. -/
abbrev MirabolicCoset (n : ℕ) : Type := Quotient (mirabolicRightSetoid n)
/-- Well-defined mirabolic Eisenstein summand on $P_n(\mathbb{Z}) \backslash
  \mathrm{GL}_n(\mathbb{Z})$. -/
noncomputable def mirabolicCosetTerm {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    (g : GL (Fin n) ℝ) (c : MirabolicCoset n) : ℂ :=
  Quotient.liftOn c (fun γ ↦ mirabolicSeedSection Φ s (glIntToReal n γ * g)) fun γ₁ γ₂ hrel ↦ by
    have hmem : γ₁ * γ₂⁻¹ ∈ mirabolicSubgroup ℤ n := by
      change Matrix.vecMul (bottomBasisVec ℤ n) (γ₁.val * (γ₂⁻¹).val) = bottomBasisVec ℤ n
      rw [← Matrix.vecMul_vecMul, hrel, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    have hsplit : glIntToReal n γ₁ * g = glIntToReal n (γ₁ * γ₂⁻¹) * (glIntToReal n γ₂ * g) := by
      simp [map_mul, mul_assoc]
    rw [hsplit, mirabolicSeedSection_left_inv Φ s hmem]
/-- Mirabolic Eisenstein series $\sum_{[\gamma] \in P_n(\mathbb{Z}) \backslash
  \mathrm{GL}_n(\mathbb{Z})} f_{\Phi, s}(\gamma g)$. -/
noncomputable def mirabolicEisensteinSeries {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    (g : GL (Fin n) ℝ) : ℂ := ∑' c : MirabolicCoset n, mirabolicCosetTerm Φ s g c
private lemma summable_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℤ ↦ Real.exp (-b * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun m : ℕ ↦ Real.exp (-b * (m : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)))
    rw [← Real.exp_nat_mul, mul_comm (m : ℝ)]
    refine Real.exp_le_exp.mpr ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
      nlinarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ)) (by linarith : 0 ≤ (m : ℝ) - 1)]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
private lemma summable_lattice_gaussian (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fun v : Fin n → ℤ ↦ Real.exp (-b * ∑ i : Fin n, (v i : ℝ) ^ 2)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have hn1 : Summable (fun w : Fin n → ℤ ↦ ‖Real.exp (-b * ∑ i : Fin n, (w i : ℝ) ^ 2)‖) := by
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using ih
    have hn2 : Summable (fun k : ℤ ↦ ‖Real.exp (-b * (k : ℝ) ^ 2)‖) := by
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using summable_exp_neg_mul_sq hb
    let e : (Fin (n + 1) → ℤ) ≃ (Fin n → ℤ) × ℤ :=
      ⟨fun v ↦ (v ∘ Fin.castSucc, v (Fin.last n)),
       fun p i ↦ if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2,
       fun v ↦ funext fun i ↦ (Fin.eq_castSucc_or_eq_last i).elim
         (fun ⟨i', hi⟩ ↦ by simp [hi, i'.isLt]) (fun hi ↦ by simp [hi]),
       fun _ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp)⟩
    rw [← e.symm.summable_iff]
    refine (summable_mul_of_summable_norm hn1 hn2).congr fun p ↦ ?_
    change Real.exp (-b * ∑ i : Fin n, (p.1 i : ℝ) ^ 2) * Real.exp (-b * (p.2 : ℝ) ^ 2) =
      Real.exp (-b * ∑ i : Fin (n + 1),
        ((if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 : ℤ) : ℝ) ^ 2)
    rw [← Real.exp_add, Fin.sum_univ_castSucc, show ∑ i : Fin n,
      ((if h : i.castSucc.val < n then p.1 ⟨i.castSucc.val, h⟩ else p.2 : ℤ) : ℝ) ^ 2 =
      ∑ i : Fin n, (p.1 i : ℝ) ^ 2 from sum_congr rfl fun i _ ↦ by simp [i.isLt]]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    ring_nf
private lemma lattice_vecMul_sq_lower_bound {n : ℕ} (g : GL (Fin n) ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      c * ∑ i : Fin n, (x i) ^ 2 ≤ ∑ j : Fin n, (Matrix.vecMul x g.val j) ^ 2 := by
  let M : ℝ := 1 + ∑ j : Fin n, ∑ i : Fin n, ((g⁻¹).val j i) ^ 2
  have hM_pos : 0 < M := by
    nlinarith [sum_nonneg fun j (_ : j ∈ univ) ↦ sum_nonneg fun i (_ : i ∈ univ) ↦
      sq_nonneg ((g⁻¹).val j i)]
  let K : ℝ := 2 * (n : ℝ) * M + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨1 / K, by positivity, fun x ↦ ?_⟩
  let y : Fin n → ℝ := Matrix.vecMul x g.val
  have hx_eq : ∀ i : Fin n, x i = ∑ j : Fin n, y j * (g⁻¹).val j i := fun i ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun (show x = Matrix.vecMul y (g⁻¹).val by
      rw [show y = Matrix.vecMul x g.val from rfl, Matrix.vecMul_vecMul, Units.mul_inv,
        Matrix.vecMul_one]) i
  have hcoord : ∀ i : Fin n, (x i) ^ 2 ≤ 2 * (n : ℝ) * ∑ j : Fin n, (y j) ^ 2 *
      ((g⁻¹).val j i) ^ 2 := fun i ↦ by
    let f : Fin n → ℝ := fun j ↦ y j * (g⁻¹).val j i
    calc (x i) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, f j * f k := by rw [hx_eq i, sq, sum_mul_sum]
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, (f j ^ 2 + f k ^ 2) :=
          sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (f j - f k)]
      _ = 2 * (n : ℝ) * ∑ j : Fin n, (y j) ^ 2 * ((g⁻¹).val j i) ^ 2 := by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_sum, f, mul_pow]
          ring
  have hsum : ∑ i : Fin n, (x i) ^ 2 ≤ K * ∑ j : Fin n, (y j) ^ 2 := by
    calc ∑ i : Fin n, (x i) ^ 2
        ≤ 2 * (n : ℝ) * ∑ j : Fin n, (y j) ^ 2 * ∑ i : Fin n, ((g⁻¹).val j i) ^ 2 := by
          refine (sum_le_sum fun i _ ↦ hcoord i).trans ?_
          rw [← mul_sum, sum_comm]
          simp_rw [← mul_sum]
          exact le_rfl
      _ ≤ 2 * (n : ℝ) * ∑ j : Fin n, (y j) ^ 2 * M := by
          gcongr with j
          linarith [single_le_sum (f := fun r ↦ ∑ i : Fin n, ((g⁻¹).val r i) ^ 2)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ j)]
      _ ≤ K * ∑ j : Fin n, (y j) ^ 2 := by
          rw [← sum_mul]
          nlinarith [sum_nonneg fun j (_ : j ∈ univ) ↦ sq_nonneg (y j)]
  rwa [div_mul_eq_mul_div, div_le_iff₀ hK_pos, one_mul, mul_comm _ K]
theorem summable_mirabolicEpstein {n : ℕ} {Φ : (Fin n → ℝ) → ℂ} (hΦ : HasGaussianDecay Φ)
    (g : GL (Fin n) ℝ) :
    Summable (fun v : {v : Fin n → ℤ // v ≠ 0} ↦
      ‖Φ (Matrix.vecMul (fun i ↦ (v.1 i : ℝ)) g.val)‖) := by
  obtain ⟨C, _, a, ha, hbd⟩ := hΦ
  obtain ⟨c, hc, hlow⟩ := lattice_vecMul_sq_lower_bound g
  have hfull : Summable (fun v : Fin n → ℤ ↦ ‖Φ (Matrix.vecMul (fun i ↦ (v i : ℝ)) g.val)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
      ((summable_lattice_gaussian n (mul_pos ha hc)).mul_left C)
    refine (hbd _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
    nlinarith [hlow (fun i ↦ (v i : ℝ))]
  exact hfull.comp_injective Subtype.val_injective
lemma vecMul_gl_ne_zero {R : Type*} [CommRing R] {n : ℕ} {v : Fin n → R} (hv : v ≠ 0)
    (γ : GL (Fin n) R) : Matrix.vecMul v γ.val ≠ 0 := fun hz ↦
  hv (by rw [← Matrix.vecMul_one v, ← Units.mul_inv γ, ← Matrix.vecMul_vecMul, hz,
    Matrix.zero_vecMul])
theorem summable_mirabolicEisenstein {n : ℕ} (hn : 1 ≤ n) {Φ : (Fin n → ℝ) → ℂ}
    (hΦ : HasGaussianDecay Φ) (s : ℂ) (g : GL (Fin n) ℝ) :
    Summable (fun c : MirabolicCoset n ↦ ‖mirabolicCosetTerm Φ s g c‖) := by
  have hb_ne : bottomBasisVec ℤ n ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f ↦ f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) h0
    simp [bottomBasisVec, Nat.sub_add_cancel hn] at h1
  let orb : MirabolicCoset n → {v : Fin n → ℤ // v ≠ 0} :=
    Quotient.lift (fun γ ↦ ⟨Matrix.vecMul (bottomBasisVec ℤ n) γ.val, vecMul_gl_ne_zero hb_ne γ⟩)
      (fun _ _ hrel ↦ Subtype.ext hrel)
  have horb_inj : Function.Injective orb := fun c₁ c₂ heq ↦
    Quotient.inductionOn₂ c₁ c₂ (fun _ _ h ↦ Quotient.sound (congrArg Subtype.val h)) heq
  refine (((summable_mirabolicEpstein hΦ g).mul_left
    ‖((|g.val.det| : ℝ) : ℂ) ^ s‖).comp_injective horb_inj).congr fun c ↦
      Quotient.inductionOn c fun γ ↦ ?_
  change ‖((|g.val.det| : ℝ) : ℂ) ^ s‖ *
      ‖Φ (Matrix.vecMul (fun i ↦ ((Matrix.vecMul (bottomBasisVec ℤ n) γ.val i : ℤ) : ℝ)) g.val)‖ =
    ‖mirabolicSeedSection Φ s (glIntToReal n γ * g)‖
  unfold mirabolicSeedSection
  have hdet : |(glIntToReal n γ * g).val.det| = |g.val.det| := by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_glIntToReal, one_mul]
  rw [norm_mul, hdet, Units.val_mul, ← Matrix.vecMul_vecMul, cast_vecMul_bottomBasisVec]
theorem mirabolicEpsteinSeries_left_inv {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    (γ₀ : GL (Fin n) ℤ) (g : GL (Fin n) ℝ) :
    mirabolicEpsteinSeries Φ s (glIntToReal n γ₀ * g) = mirabolicEpsteinSeries Φ s g := by
  unfold mirabolicEpsteinSeries
  have hdet : |(glIntToReal n γ₀ * g).val.det| = |g.val.det| := by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_glIntToReal, one_mul]
  rw [hdet]
  congr 1
  let e : {v : Fin n → ℤ // v ≠ 0} ≃ {v : Fin n → ℤ // v ≠ 0} :=
    ⟨fun v ↦ ⟨Matrix.vecMul v.1 γ₀.val, vecMul_gl_ne_zero v.2 γ₀⟩,
     fun v ↦ ⟨Matrix.vecMul v.1 (γ₀⁻¹).val, vecMul_gl_ne_zero v.2 γ₀⁻¹⟩,
     fun v ↦ Subtype.ext (by
       change Matrix.vecMul (Matrix.vecMul v.1 γ₀.val) (γ₀⁻¹).val = v.1
       rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]),
     fun v ↦ Subtype.ext (by
       change Matrix.vecMul (Matrix.vecMul v.1 (γ₀⁻¹).val) γ₀.val = v.1
       rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one])⟩
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun v ↦ congrArg Φ ?_
  rw [Units.val_mul, ← Matrix.vecMul_vecMul]
  exact congrArg (Matrix.vecMul · g.val) (funext fun j ↦ by simp [e, Matrix.vecMul, dotProduct,
    glIntToReal])
theorem mirabolicEisensteinSeries_left_inv {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) (s : ℂ)
    (γ₀ : GL (Fin n) ℤ) (g : GL (Fin n) ℝ) :
    mirabolicEisensteinSeries Φ s (glIntToReal n γ₀ * g) = mirabolicEisensteinSeries Φ s g := by
  unfold mirabolicEisensteinSeries
  let e : MirabolicCoset n ≃ MirabolicCoset n :=
    { toFun := Quotient.map (fun γ ↦ γ * γ₀) fun a b hab ↦ by
        change Matrix.vecMul (bottomBasisVec ℤ n) (a.val * γ₀.val) =
          Matrix.vecMul (bottomBasisVec ℤ n) (b.val * γ₀.val)
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hab]
      invFun := Quotient.map (fun γ ↦ γ * γ₀⁻¹) fun a b hab ↦ by
        change Matrix.vecMul (bottomBasisVec ℤ n) (a.val * (γ₀⁻¹).val) =
          Matrix.vecMul (bottomBasisVec ℤ n) (b.val * (γ₀⁻¹).val)
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hab]
      left_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ Quotient.sound (by simp)
      right_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ Quotient.sound (by simp) }
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun c ↦ Quotient.inductionOn c fun γ ↦ ?_
  change mirabolicSeedSection Φ s (glIntToReal n γ * (glIntToReal n γ₀ * g)) =
    mirabolicSeedSection Φ s (glIntToReal n (γ * γ₀) * g)
  rw [map_mul, mul_assoc]
theorem integrable_halfPlane_of_det_le_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {G : X → ℂ} {δ : X → ℝ} {σ₀ : ℝ} {s : ℂ}
    (hδ_pos : ∀ x, 0 < δ x) (hδ_le : ∀ x, δ x ≤ 1) (hs : σ₀ ≤ s.re)
    (hmeas : AEStronglyMeasurable (fun x ↦ G x * ((δ x : ℂ) ^ s)) μ)
    (hint : Integrable (fun x ↦ ‖G x‖ * (δ x) ^ σ₀) μ) :
    Integrable (fun x ↦ G x * ((δ x : ℂ) ^ s)) μ := by
  refine hint.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hδ_pos x) s]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hδ_pos x) (hδ_le x) hs) (norm_nonneg _)
/-- Equal-rank ($n = m$) dominated coset–Whittaker unfolding on vertical half-planes
$\mathrm{Re}(s) \ge \sigma_0$ (Jacquet–Shalika 1981, §4, Cogdell 2004, Lecture 2). -/
theorem equalRank_coset_whittaker_unfolding {X U ι : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [Countable ι] (μ : Measure X) (ν : Measure U)
    (F₁ F₂ : U → X → ℂ) (W₁ W₂ : X → ℂ) (H : ι → X → ℂ) (δ : X → ℝ)
    {σ₀ : ℝ} {s : ℂ} (hδ_pos : ∀ x, 0 < δ x) (hδ_le : ∀ x, δ x ≤ 1) (hs : σ₀ ≤ s.re)
    (hwhitt : ∀ x, ∫ u, F₁ u x * F₂ u x ∂ν = W₁ x * W₂ x)
    (hmeas : ∀ i, AEStronglyMeasurable
      (fun x ↦ (∫ u, F₁ u x * F₂ u x ∂ν) * (H i x * ((δ x : ℂ) ^ s))) μ)
    (hint₀ : ∀ i, Integrable
      (fun x ↦ ‖(∫ u, F₁ u x * F₂ u x ∂ν) * H i x‖ * (δ x) ^ σ₀) μ)
    (hsum₀ : Summable (fun i ↦ ∫ x,
      ‖(∫ u, F₁ u x * F₂ u x ∂ν) * H i x‖ * (δ x) ^ σ₀ ∂μ)) :
    ∫ x, (∫ u, F₁ u x * F₂ u x ∂ν) * (∑' i, H i x * ((δ x : ℂ) ^ s)) ∂μ =
      ∑' i, ∫ x, W₁ x * W₂ x * H i x * ((δ x : ℂ) ^ s) ∂μ := by
  let Term : ι → X → ℂ := fun i x ↦ (∫ u, F₁ u x * F₂ u x ∂ν) * H i x * ((δ x : ℂ) ^ s)
  have hTerm_int : ∀ i, Integrable (Term i) μ := fun i ↦
    integrable_halfPlane_of_det_le_one μ hδ_pos hδ_le hs
      (by simpa [Term, mul_assoc] using hmeas i) (hint₀ i)
  have hTerm_sum : Summable (fun i ↦ ∫ x, ‖Term i x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ integral_mono (hTerm_int i).norm (hint₀ i) fun x ↦ ?_) hsum₀
    dsimp only [Term]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hδ_pos x) s]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hδ_pos x) (hδ_le x) hs) (norm_nonneg _)
  have htsum_mul : ∀ x, (∫ u, F₁ u x * F₂ u x ∂ν) * (∑' i, H i x * ((δ x : ℂ) ^ s)) =
      ∑' i, Term i x := fun x ↦ by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring
  simp_rw [htsum_mul]
  rw [← integral_tsum_of_summable_integral_norm hTerm_int hTerm_sum]
  refine tsum_congr fun i ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Term]
  rw [hwhitt x]

end NumberTheory.Automorphic.RectangularRankin

end
