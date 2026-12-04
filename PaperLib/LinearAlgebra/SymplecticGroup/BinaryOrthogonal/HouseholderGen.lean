module

public import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc

/-!
# Generation of Binary Orthogonal Groups by Householder Reflections

This module develops binary Householder reflections $h_a = I_N + a a^{\mathsf{T}}$ over
$\mathbb{F}_2$ and proves that even-parity reflections generate the binary orthogonal group
$\mathrm{O}(N, \mathbb{F}_2)$:

1. Elementary properties of `householderBinMat a` and `householderBin a ha` in
   `Matrix.orthogonalGroup (Fin N) (ZMod 2)`: symmetry, involutivity, conjugation action, and
   action on vectors.
2. **Two-Householder transitivity**: any two vectors $v, w \in \mathbb{F}_2^N \setminus
   \{0, \mathbf{1}_N\}$ of equal parity are mapped to one another by a product of at most two
   commuting even-parity Householder reflections.
3. **Generation of $\mathrm{O}(N, \mathbb{F}_2)$**: even-parity Householder reflections generate
   $\mathrm{O}(N, \mathbb{F}_2)$ for all $N \in \mathbb{N}$, and in even dimension $N = 2n$ the
   reflections of Hamming weight $2$ or $4$ already generate $\mathrm{O}(2n, \mathbb{F}_2)$.
4. **Dimension-$2$ base-case witnesses**: for $N = 2$, excluding $a = \mathbf{1}_2$ leaves an
   empty generating set (`⊥ ≠ ⊤`), whereas $h_{\mathbf{1}_2} \ne 1$.

## Main declarations

* `Matrix.SymplecticGroup.householderBinMat`, `Matrix.SymplecticGroup.householderBin`: rank-one
  binary Householder reflections on $\mathbb{F}_2^N$ and in $\mathrm{O}(N, \mathbb{F}_2)$.
* `Matrix.SymplecticGroup.exists_two_householderBin_mulVec_eq`: two-Householder transitivity on
  vectors of equal parity in $\mathbb{F}_2^N \setminus \{0, \mathbf{1}_N\}$.
* `Matrix.SymplecticGroup.closure_householderBin_eq_top`: generation of
  $\mathrm{O}(N, \mathbb{F}_2)$ by all even-parity binary Householder reflections.
* `Matrix.SymplecticGroup.closure_householderBin_weight_two_four_eq_top`: generation of
  $\mathrm{O}(2n, \mathbb{F}_2)$ by binary Householder reflections of Hamming weight $2$ or $4$.
* `Matrix.SymplecticGroup.allOnes_two_householderBin_ne_one`,
  `Matrix.SymplecticGroup.not_closure_householderBin_weight_two_four_ne_allOnes_two`: sharp
  dimension-$2$ witnesses showing necessity of the $a = \mathbf{1}_2$ reflection.
-/

public section

namespace Matrix.SymplecticGroup

/-- Local commutative star structure on `ZMod 2`. -/
private local instance instStarRingZModTwo : StarRing (ZMod 2) := starRingOfComm

private lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmodTwo_neg_eq (x : ZMod 2) : -x = x := by revert x; decide

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-! ### Part 1: Binary Householder Reflections -/

section HouseholderDefinitions

/-- The rank-one perturbation matrix $I_N + a a^{\mathsf{T}}$ over $\mathbb{F}_2$. -/
def householderBinMat {N : ℕ} (a : Fin N → ZMod 2) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  1 + Matrix.vecMulVec a a

/-- Definitional unfolding of `householderBinMat`. -/
theorem householderBinMat_def {N : ℕ} (a : Fin N → ZMod 2) :
    householderBinMat a = 1 + Matrix.vecMulVec a a := by rfl

/-- Entry evaluation of `householderBinMat`. -/
@[simp, grind =]
theorem householderBinMat_apply {N : ℕ} (a : Fin N → ZMod 2) (i j : Fin N) :
    householderBinMat a i j = (if i = j then 1 else 0) + a i * a j := by
  simp [householderBinMat_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- `householderBinMat 0` is the identity matrix. -/
@[simp]
theorem householderBinMat_zero (N : ℕ) :
    householderBinMat (0 : Fin N → ZMod 2) = 1 := by
  simp [householderBinMat_def]

/-- Every `householderBinMat a` is symmetric. -/
@[simp]
theorem transpose_householderBinMat {N : ℕ} (a : Fin N → ZMod 2) :
    (householderBinMat a)ᵀ = householderBinMat a := by
  simp [householderBinMat_def, Matrix.transpose_add, Matrix.transpose_vecMulVec]

/-- Action of `householderBinMat a` on vectors: $h_a v = v + (a \cdot v) a$. -/
theorem householderBinMat_mulVec {N : ℕ} (a v : Fin N → ZMod 2) :
    householderBinMat a *ᵥ v = v + (a ⬝ᵥ v) • a := by
  rw [householderBinMat_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

private lemma householderBinMat_eq_one_sub {N : ℕ} (a : Fin N → ZMod 2) :
    householderBinMat a = 1 - Matrix.vecMulVec a a := by
  rw [householderBinMat_def, sub_eq_add_neg]
  congr 1; ext i j; rw [Matrix.neg_apply, Matrix.vecMulVec_apply]; exact (zmodTwo_neg_eq _).symm

/-- For an even-parity vector $a$ (`parity a = 0`), `householderBinMat a` is an involution. -/
@[simp]
theorem householderBinMat_mul_self {N : ℕ} {a : Fin N → ZMod 2} (ha : parity a = 0) :
    householderBinMat a * householderBinMat a = 1 := by
  have hdot : a ⬝ᵥ a = (1 : ZMod 2) + 1 := by rw [← parity_def, ha]; decide
  rw [householderBinMat_eq_one_sub, TauCeti.one_sub_vecMulVec_mul_self (1 : ZMod 2) hdot]
  simp

/-- For an even-parity vector $a$ (`parity a = 0`), `householderBinMat a` is orthogonal. -/
theorem householderBinMat_mem_orthogonalGroup {N : ℕ} {a : Fin N → ZMod 2} (ha : parity a = 0) :
    householderBinMat a ∈ Matrix.orthogonalGroup (Fin N) (ZMod 2) := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin N) (ZMod 2), transpose_householderBinMat]
  exact householderBinMat_mul_self ha

/-- The binary Householder reflection $h_a \in \mathrm{O}(N, \mathbb{F}_2)$ associated to an
even-parity vector $a$ (`parity a = 0`). -/
def householderBin {N : ℕ} (a : Fin N → ZMod 2) (ha : parity a = 0) :
    Matrix.orthogonalGroup (Fin N) (ZMod 2) :=
  ⟨householderBinMat a, householderBinMat_mem_orthogonalGroup ha⟩

/-- Definitional unfolding of `householderBin`. -/
theorem householderBin_def {N : ℕ} (a : Fin N → ZMod 2) (ha : parity a = 0) :
    householderBin a ha =
      ⟨householderBinMat a, householderBinMat_mem_orthogonalGroup ha⟩ := by rfl

/-- Underlying matrix of `householderBin a ha`. -/
@[simp, grind =]
theorem coe_householderBin {N : ℕ} (a : Fin N → ZMod 2) (ha : parity a = 0) :
    ((householderBin a ha : Matrix.orthogonalGroup (Fin N) (ZMod 2)) :
      Matrix (Fin N) (Fin N) (ZMod 2)) = householderBinMat a := by rfl

/-- `householderBin 0` is the identity element of `Matrix.orthogonalGroup (Fin N) (ZMod 2)`. -/
@[simp]
theorem householderBin_zero (N : ℕ) :
    householderBin (0 : Fin N → ZMod 2) (parity_zero N) = 1 :=
  Subtype.ext (householderBinMat_zero N)

/-- `householderBin a ha` has order dividing `2`: $h_a^2 = 1$. -/
@[simp]
theorem householderBin_sq {N : ℕ} (a : Fin N → ZMod 2) (ha : parity a = 0) :
    householderBin a ha ^ 2 = 1 := by
  rw [sq]
  exact Subtype.ext (householderBinMat_mul_self ha)

/-- `householderBin a ha` is its own inverse. -/
@[simp]
theorem householderBin_inv {N : ℕ} (a : Fin N → ZMod 2) (ha : parity a = 0) :
    (householderBin a ha)⁻¹ = householderBin a ha :=
  Subtype.ext (by
    rw [orthogonalGroup_inv_eq_transpose, coe_householderBin, transpose_householderBinMat])

/-- Conjugating a binary Householder reflection by $B \in \mathrm{O}(N, \mathbb{F}_2)$
yields the Householder reflection along $B a$. -/
theorem conj_householderBin {N : ℕ} (B : Matrix.orthogonalGroup (Fin N) (ZMod 2))
    (a : Fin N → ZMod 2) (ha : parity a = 0) :
    B * householderBin a ha * B⁻¹ =
      householderBin ((B : Matrix (Fin N) (Fin N) (ZMod 2)) *ᵥ a)
        (by rw [parity_mulVec_of_mem_orthogonalGroup B.2, ha]) := by
  refine Subtype.ext ?_
  have hBBt : (B : Matrix (Fin N) (Fin N) (ZMod 2)) * (B : Matrix (Fin N) (Fin N) (ZMod 2))ᵀ =
      1 := (Matrix.mem_orthogonalGroup_iff (Fin N) (ZMod 2)).mp B.2
  simp only [UnitaryGroup.mul_val, orthogonalGroup_inv_eq_transpose, coe_householderBin,
    householderBinMat_def]
  rw [mul_add, add_mul, Matrix.mul_one, hBBt, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

end HouseholderDefinitions

/-! ### Part 2: Two-Householder Transitivity and Full Generation -/

section FullGeneration

private lemma exists_common_partner_for_two_householders {N : ℕ} {v w : Fin N → ZMod 2}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvj : v ≠ allOnes N) (hwj : w ≠ allOnes N)
    (hp : parity v = parity w) (hvw : v ⬝ᵥ w = parity v) :
    ∃ u : Fin N → ZMod 2,
      u ⬝ᵥ allOnes N = parity v ∧ u ⬝ᵥ v = 1 + parity v ∧ u ⬝ᵥ w = 1 + parity v := by
  let L : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun u ↦ ![u ⬝ᵥ allOnes N, u ⬝ᵥ v, u ⬝ᵥ w]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [smul_dotProduct, smul_eq_mul] }
  let y : Fin 3 → ZMod 2 := ![parity v, 1 + parity v, 1 + parity v]
  by_contra hnone
  have hy_notMem : y ∉ LinearMap.range L := by
    rintro ⟨u, hu⟩
    apply hnone
    exact ⟨u, congrFun hu 0, congrFun hu 1, congrFun hu 2⟩
  obtain ⟨f, hfy, hfker⟩ := Submodule.exists_le_ker_of_notMem hy_notMem
  let c₀ : ZMod 2 := f (Pi.single 0 1)
  let c₁ : ZMod 2 := f (Pi.single 1 1)
  let c₂ : ZMod 2 := f (Pi.single 2 1)
  have hf_apply (z : Fin 3 → ZMod 2) : f z = c₀ * z 0 + c₁ * z 1 + c₂ * z 2 := by
    have hz : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 + z 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
    change z 0 * c₀ + z 1 * c₁ + z 2 * c₂ = c₀ * z 0 + c₁ * z 1 + c₂ * z 2
    ring
  have hlin : c₀ • allOnes N + c₁ • v + c₂ • w = 0 := by
    ext i
    have hi : f (L (Pi.single i 1)) = 0 := hfker (LinearMap.mem_range_self L _)
    rw [hf_apply] at hi
    simpa [L, single_dotProduct, mul_comm] using hi
  have hval : c₀ * parity v + c₁ * (1 + parity v) + c₂ * (1 + parity v) ≠ 0 := by
    simpa [hf_apply y, y] using hfy
  rcases zmodTwo_eq_zero_or_one c₀ with hc0 | hc0 <;>
    rcases zmodTwo_eq_zero_or_one c₁ with hc1 | hc1 <;>
    rcases zmodTwo_eq_zero_or_one c₂ with hc2 | hc2 <;>
    simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_mul, one_mul, zero_add, add_zero]
      at hlin hval
  · exact hval rfl
  · exact hw0 hlin
  · exact hv0 hlin
  · exact hval (zmodTwo_add_self _)
  · have hN0 : allOnes N = 0 := hlin
    rw [allOnes_eq_zero_iff] at hN0
    subst hN0
    exact hv0 (Subsingleton.elim _ _)
  · exact hwj (by
      ext i; have hi := congrFun hlin i
      rcases zmodTwo_eq_zero_or_one (w i) with hw | hw <;> simp [hw] at hi ⊢)
  · exact hvj (by
      ext i; have hi := congrFun hlin i
      rcases zmodTwo_eq_zero_or_one (v i) with hv | hv <;> simp [hv] at hi ⊢)
  · have hw_eq : w = allOnes N + v := by
      ext i; have hi := congrFun hlin i
      rcases zmodTwo_eq_zero_or_one (v i) with hv | hv <;>
        rcases zmodTwo_eq_zero_or_one (w i) with hw | hw <;>
        simp only [Pi.add_apply, Pi.zero_apply, allOnes_apply, hv, hw] at hi ⊢ <;>
        first | rfl | exact absurd hi (by decide)
    have hdot0 : v ⬝ᵥ w = 0 := by
      rw [hw_eq, dotProduct_add, ← parity_def, ← parity_eq_dotProduct_allOnes,
        zmodTwo_add_self]
    rw [hdot0] at hvw; rw [← hvw] at hval; exact hval (by decide)

/-- **Two-Householder transitivity**: any two binary vectors `v, w` of equal parity with
$v, w \notin \{0, \mathbf{1}_N\}$ can be mapped to one another by a product of at most two
commuting even-parity Householder reflections ($a \cdot b = 0$). -/
theorem exists_two_householderBin_mulVec_eq {N : ℕ} {v w : Fin N → ZMod 2}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvj : v ≠ allOnes N) (hwj : w ≠ allOnes N)
    (hp : parity v = parity w) :
    ∃ a b : Fin N → ZMod 2, parity a = 0 ∧ parity b = 0 ∧
      a ⬝ᵥ b = 0 ∧ (householderBinMat b * householderBinMat a) *ᵥ v = w := by
  by_cases hvw : v = w
  · subst hvw
    exact ⟨0, 0, parity_zero N, parity_zero N, by simp, by simp⟩
  · by_cases hdot : parity v + v ⬝ᵥ w = 1
    · have ha : parity (v + w) = 0 := by rw [parity_add, hp, zmodTwo_add_self]
      have hdot_a : (v + w) ⬝ᵥ v = 1 := by
        rw [add_dotProduct, ← parity_def, dotProduct_comm w v, hdot]
      refine ⟨v + w, 0, ha, parity_zero N, by simp, ?_⟩
      rw [householderBinMat_zero, Matrix.one_mul, householderBinMat_mulVec, hdot_a, one_smul]
      ext i; rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmodTwo_add_self, zero_add]
    · have hdot' : v ⬝ᵥ w = parity v := by
        rcases zmodTwo_eq_zero_or_one (parity v) with hpv | hpv <;>
          rcases zmodTwo_eq_zero_or_one (v ⬝ᵥ w) with hvd | hvd <;> simp_all
      obtain ⟨u, hu_p, hu_v, hu_w⟩ :=
        exists_common_partner_for_two_householders hv0 hw0 hvj hwj hp hdot'
      have hpu : parity u = parity v := by rw [parity_eq_dotProduct_allOnes, hu_p]
      have ha : parity (v + u) = 0 := by rw [parity_add, hpu, zmodTwo_add_self]
      have hb : parity (u + w) = 0 := by rw [parity_add, hpu, hp, zmodTwo_add_self]
      have hab : (v + u) ⬝ᵥ (u + w) = 0 := by
        simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u, hu_v, hdot',
          ← parity_def, hpu, hu_w]
        rcases zmodTwo_eq_zero_or_one (parity v) with hpv | hpv <;> (rw [hpv]; decide)
      have hscal : parity v + (1 + parity v) = 1 := by
        rcases zmodTwo_eq_zero_or_one (parity v) with hpv | hpv <;> (rw [hpv]; decide)
      have h1 : householderBinMat (v + u) *ᵥ v = u := by
        rw [householderBinMat_mulVec, add_dotProduct, ← parity_def, hu_v, hscal, one_smul]
        ext i; rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmodTwo_add_self, zero_add]
      have h2 : householderBinMat (u + w) *ᵥ u = w := by
        rw [householderBinMat_mulVec, add_dotProduct, ← parity_def, hpu, dotProduct_comm w u,
          hu_w, hscal, one_smul]
        ext i; rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmodTwo_add_self, zero_add]
      refine ⟨v + u, u + w, ha, hb, hab, ?_⟩
      rw [← Matrix.mulVec_mulVec, h1, h2]

private lemma blockSucc_householderBinMat {m : ℕ} (a : Fin m → ZMod 2) :
    Matrix.blockSucc (householderBinMat a) = householderBinMat (Fin.snoc a 0) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.blockSucc_last_last]
    | cast j => simp [Matrix.blockSucc_last_castSucc, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.blockSucc_castSucc_last, (Fin.castSucc_lt_last i).ne]
    | cast j => simp [Matrix.blockSucc_castSucc_castSucc, Fin.castSucc_inj]

private lemma parity_snoc_zero {m : ℕ} (a : Fin m → ZMod 2) :
    parity (Fin.snoc a 0) = parity a := by
  rw [parity_eq_dotProduct_allOnes, parity_eq_dotProduct_allOnes, dotProduct, dotProduct,
    Fin.sum_univ_castSucc]
  simp [allOnes_apply]

/-- **Generation of $\mathrm{O}(N, \mathbb{F}_2)$ by binary Householder reflections**: for every
$N \in \mathbb{N}$, the even-parity Householder reflections generate all of
`Matrix.orthogonalGroup (Fin N) (ZMod 2)`. -/
theorem closure_householderBin_eq_top (N : ℕ) :
    Subgroup.closure
        {A : Matrix.orthogonalGroup (Fin N) (ZMod 2) |
          ∃ (a : Fin N → ZMod 2) (ha : parity a = 0), A = householderBin a ha} = ⊤ := by
  suffices ∀ (N : ℕ) (A : Matrix.orthogonalGroup (Fin N) (ZMod 2)),
      A ∈ Subgroup.closure
        {C : Matrix.orthogonalGroup (Fin N) (ZMod 2) |
          ∃ (a : Fin N → ZMod 2) (ha : parity a = 0), C = householderBin a ha} by
    rw [eq_top_iff]
    intro A _
    exact this N A
  intro N
  induction N with
  | zero =>
    intro A
    have hA : A = 1 := Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
    rw [hA]
    exact Subgroup.one_mem _
  | succ m ih =>
    intro A
    cases m with
    | zero =>
      have hA : A = 1 := by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        fin_cases i; fin_cases j
        have h1 := congrFun
          (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 1) (ZMod 2)).mp A.2) 0) 0
        simp only [Matrix.mul_apply, Fin.isValue, Matrix.transpose_apply,
          Matrix.one_apply_eq] at h1
        rcases zmodTwo_eq_zero_or_one ((A : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0) with h | h
        · simp [h] at h1
        · exact h
      rw [hA]
      exact Subgroup.one_mem _
    | succ k =>
      let n : ℕ := k + 1
      let eLast : Fin (n + 1) → ZMod 2 := Pi.single (Fin.last n) 1
      let w : Fin (n + 1) → ZMod 2 :=
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) *ᵥ eLast
      have he0 : eLast ≠ 0 := fun h0 ↦ by
        have := congrFun h0 (Fin.last n); simp [eLast] at this
      have hej : eLast ≠ allOnes (n + 1) := fun hj ↦ by
        have h0 := congrFun hj 0
        simp [eLast] at h0
      have hw0 : w ≠ 0 := fun h0 ↦ by
        have hAt := congrArg ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))ᵀ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) (ZMod 2)).mp A.2,
          Matrix.one_mulVec, Matrix.mulVec_zero] at hAt
        exact he0 hAt
      have hwj : w ≠ allOnes (n + 1) := fun hj ↦ by
        have hAt : (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))ᵀ *ᵥ w =
            (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))ᵀ *ᵥ allOnes (n + 1) :=
          congrArg _ hj
        rw [Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) (ZMod 2)).mp A.2,
          Matrix.one_mulVec,
          mulVec_allOnes_eq_of_mem_orthogonalGroup
            (Matrix.transpose_mem_unitaryGroup_iff.mpr A.2)] at hAt
        exact hej hAt
      have hpw : parity w = parity eLast := parity_mulVec_of_mem_orthogonalGroup A.2 eLast
      obtain ⟨a, b, ha, hb, _, hab⟩ :=
        exists_two_householderBin_mulVec_eq hw0 he0 hwj hej hpw
      let B : Matrix.orthogonalGroup (Fin (n + 1)) (ZMod 2) :=
        householderBin b hb * householderBin a ha * A
      have hBfix : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) *ᵥ eLast = eLast := by
        change (householderBinMat b * householderBinMat a *
          (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))) *ᵥ eLast = eLast
        rw [← Matrix.mulVec_mulVec]
        exact hab
      obtain ⟨B', hB'⟩ :=
        (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single (ZMod 2) n B).mpr hBfix
      let H := Subgroup.closure
        {C : Matrix.orthogonalGroup (Fin (n + 1)) (ZMod 2) |
          ∃ (c : Fin (n + 1) → ZMod 2) (hc : parity c = 0), C = householderBin c hc}
      change A ∈ H
      have hB'_mem : B' ∈ Subgroup.closure
          {C : Matrix.orthogonalGroup (Fin n) (ZMod 2) |
            ∃ (c : Fin n → ZMod 2) (hc : parity c = 0), C = householderBin c hc} := ih B'
      have hlift_all (X : Matrix.orthogonalGroup (Fin n) (ZMod 2))
          (hX : X ∈ Subgroup.closure
            {C : Matrix.orthogonalGroup (Fin n) (ZMod 2) |
              ∃ (c : Fin n → ZMod 2) (hc : parity c = 0), C = householderBin c hc}) :
          TauCeti.orthogonalBlockSucc (ZMod 2) n X ∈ H := by
        induction hX using Subgroup.closure_induction with
        | mem C hC =>
          obtain ⟨c, hc, rfl⟩ := hC
          have hc' : parity (Fin.snoc c 0) = 0 := by rw [parity_snoc_zero, hc]
          have hlift : TauCeti.orthogonalBlockSucc (ZMod 2) n (householderBin c hc) =
              householderBin (Fin.snoc c 0) hc' := by
            refine Subtype.ext ?_
            rw [TauCeti.coe_orthogonalBlockSucc, coe_householderBin, coe_householderBin,
              blockSucc_householderBinMat]
          rw [hlift]
          exact Subgroup.subset_closure ⟨Fin.snoc c 0, hc', rfl⟩
        | one => rw [map_one]; exact Subgroup.one_mem _
        | mul _ _ _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
        | inv _ _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
      have hB_mem : B ∈ H := by rw [← hB']; exact hlift_all B' hB'_mem
      have ha_mem : householderBin a ha ∈ H := Subgroup.subset_closure ⟨a, ha, rfl⟩
      have hb_mem : householderBin b hb ∈ H := Subgroup.subset_closure ⟨b, hb, rfl⟩
      have hA_eq : A = householderBin a ha * householderBin b hb * B := by
        have hsq (x : Fin (n + 1) → ZMod 2) (hx : parity x = 0) :
            householderBin x hx * householderBin x hx = 1 := by rw [← sq, householderBin_sq]
        simp only [B, ← mul_assoc]
        rw [mul_assoc (householderBin a ha), hsq b hb, mul_one, hsq a ha, one_mul]
      rw [hA_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha_mem hb_mem) hB_mem

end FullGeneration

/-! ### Part 3: Weight-2 and Weight-4 Generation in Even Dimension -/

section WeightTwoFourGeneration

private lemma hammingWeight_add_of_three_one {N : ℕ} {a b : Fin N → ZMod 2}
    (hb : hammingWeight b = 4)
    (hsub : (Finset.univ.filter fun i ↦ b i = 1 ∧ a i = 1).card = 3) :
    hammingWeight (a + b) + 2 = hammingWeight a := by
  let Sa := Finset.univ.filter fun i : Fin N ↦ a i = 1
  let Sb := Finset.univ.filter fun i : Fin N ↦ b i = 1
  have hSab : (Sb ∩ Sa).card = 3 := by
    convert hsub using 2
    ext i; simp [Sa, Sb]
  have hdiff : hammingWeight (a + b) = (Sa \ Sb).card + (Sb \ Sa).card := by
    rw [hammingWeight_def]
    have hflt : (Finset.univ.filter fun i : Fin N ↦ (a + b) i = 1) = (Sa \ Sb) ∪ (Sb \ Sa) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union,
        Finset.mem_sdiff, Sa, Sb]
      rcases zmodTwo_eq_zero_or_one (a i) with ha | ha <;>
        rcases zmodTwo_eq_zero_or_one (b i) with hb | hb <;> simp [ha, hb]
    rw [hflt, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hSa_split : (Sa \ Sb).card + (Sb ∩ Sa).card = Sa.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter Sa Sb
  have hSb_split : (Sb \ Sa).card + (Sb ∩ Sa).card = Sb.card :=
    Finset.card_sdiff_add_card_inter Sb Sa
  have hSb4 : Sb.card = 4 := by rw [← hammingWeight_def, hb]
  have hSa_val : Sa.card = hammingWeight a := (hammingWeight_def a).symm
  omega

private lemma householderBin_mem_weight_two_four_of_ne_allOnes {n : ℕ}
    (a : Fin (2 * n) → ZMod 2) (ha : parity a = 0) (hne : a ≠ allOnes (2 * n)) :
    householderBin a ha ∈ Subgroup.closure
      {A : Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2) |
        ∃ (c : Fin (2 * n) → ZMod 2) (hc : parity c = 0),
          (hammingWeight c = 2 ∨ hammingWeight c = 4) ∧ A = householderBin c hc} := by
  let H := Subgroup.closure
    {A : Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2) |
      ∃ (c : Fin (2 * n) → ZMod 2) (hc : parity c = 0),
        (hammingWeight c = 2 ∨ hammingWeight c = 4) ∧ A = householderBin c hc}
  suffices ∀ k : ℕ, ∀ (a : Fin (2 * n) → ZMod 2) (ha : parity a = 0),
      a ≠ allOnes (2 * n) → hammingWeight a = k → householderBin a ha ∈ H from
    this (hammingWeight a) a ha hne rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a ha hne hwt
    have heven : Even (hammingWeight a) := (parity_eq_zero_iff_even_hammingWeight a).mp ha
    by_cases hk0 : k = 0
    · subst hk0
      have ha0 : a = 0 := (hammingWeight_eq_zero_iff a).mp hwt
      subst ha0; rw [householderBin_zero]; exact Subgroup.one_mem _
    · by_cases hk2 : k = 2
      · subst hk2; exact Subgroup.subset_closure ⟨a, ha, Or.inl hwt, rfl⟩
      · by_cases hk4 : k = 4
        · subst hk4; exact Subgroup.subset_closure ⟨a, ha, Or.inr hwt, rfl⟩
        · have hk_ge6 : 6 ≤ k := by rcases heven with ⟨r, hr⟩; omega
          let Sa := Finset.univ.filter fun i : Fin (2 * n) ↦ a i = 1
          have hSa_card : 6 ≤ Sa.card := by rw [← hammingWeight_def]; omega
          obtain ⟨s, hs_sub, hs_card⟩ :=
            Finset.exists_subset_card_eq (by omega : 3 ≤ Sa.card)
          have hnot_all : ∃ j : Fin (2 * n), j ∉ Sa := by
            by_contra! hall
            exact hne (funext fun i ↦ by
              rw [allOnes_apply]
              exact (Finset.mem_filter.mp (hall i)).2)
          obtain ⟨j, hj⟩ := hnot_all
          have hj_not_s : j ∉ s := fun hjs ↦ hj (hs_sub hjs)
          let S := insert j s
          have hS_card : S.card = 4 := by
            rw [Finset.card_insert_of_notMem hj_not_s, hs_card]
          let b : Fin (2 * n) → ZMod 2 := fun i ↦ if i ∈ S then 1 else 0
          have hb_wt : hammingWeight b = 4 := by
            rw [hammingWeight_def]
            have hflt : (Finset.univ.filter fun i ↦ b i = 1) = S := by ext i; simp [b]
            rw [hflt, hS_card]
          have hb_par : parity b = 0 :=
            (parity_eq_zero_iff_even_hammingWeight b).mpr (by rw [hb_wt]; exact ⟨2, rfl⟩)
          have hSb_inter : (Finset.univ.filter fun i ↦ b i = 1 ∧ a i = 1) = s := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, S, Finset.mem_insert]
            constructor
            · rintro ⟨hiS, hai⟩
              by_cases his : i ∈ s
              · exact his
              · by_cases hij : i = j
                · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩) (hij ▸ hj)
                · simp [hij, his] at hiS
            · intro his
              exact ⟨ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr his) h),
                (Finset.mem_filter.mp (hs_sub his)).2⟩
          have hdot : b ⬝ᵥ a = 1 := by
            rw [dotProduct]
            have hterm : ∀ i : Fin (2 * n), b i * a i = if i ∈ s then 1 else 0 := fun i ↦ by
              by_cases his : i ∈ s
              · have hia : a i = 1 := (Finset.mem_filter.mp (hs_sub his)).2
                simp [b, S, his, hia]
              · by_cases hij : i = j
                · subst hij
                  have hia : a i = 0 := (zmodTwo_eq_zero_or_one (a i)).resolve_right
                    fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                  simp [his, hia]
                · simp [b, S, his, hij]
            rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter,
              show Finset.univ.filter (· ∈ s) = s from by ext i; simp,
              Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
            decide
          have ha'_par : parity (a + b) = 0 := by rw [parity_add, ha, hb_par, add_zero]
          have ha'_wt_add : hammingWeight (a + b) + 2 = hammingWeight a :=
            hammingWeight_add_of_three_one hb_wt (by rw [hSb_inter, hs_card])
          have ha'_ne : a + b ≠ allOnes (2 * n) := by
            intro heq
            have hwt1 := congrArg hammingWeight heq
            rw [(hammingWeight_eq_iff_eq_allOnes (allOnes (2 * n))).mpr rfl] at hwt1
            have hle := hammingWeight_le a
            omega
          have ha'_mem : householderBin (a + b) ha'_par ∈ H :=
            ih (hammingWeight (a + b)) (by omega) (a + b) ha'_par ha'_ne rfl
          have hb_mem : householderBin b hb_par ∈ H :=
            Subgroup.subset_closure ⟨b, hb_par, Or.inr hb_wt, rfl⟩
          have hconj := conj_householderBin (householderBin b hb_par) (a + b) ha'_par
          have hmul_ab : (householderBin b hb_par : Matrix _ _ (ZMod 2)) *ᵥ (a + b) = a := by
            rw [coe_householderBin, householderBinMat_mulVec, dotProduct_add,
              dotProduct_comm b a, dotProduct_comm a b, hdot, ← parity_def, hb_par, add_zero,
              one_smul]
            ext i; rw [Pi.add_apply, Pi.add_apply, add_assoc, zmodTwo_add_self, add_zero]
          have hha :
              householderBin ((householderBin b hb_par : Matrix _ _ (ZMod 2)) *ᵥ (a + b))
                (by rw [parity_mulVec_of_mem_orthogonalGroup (householderBin b hb_par).2,
                  ha'_par]) =
              householderBin a ha := by
            refine Subtype.ext ?_
            rw [coe_householderBin, coe_householderBin]
            exact congrArg householderBinMat hmul_ab
          rw [← hha, ← hconj]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hb_mem ha'_mem)
            (Subgroup.inv_mem _ hb_mem)

private lemma snoc_zero_last {k : ℕ} (c : Fin k → ZMod 2) :
    Fin.snoc (α := fun _ ↦ ZMod 2) c 0 (Fin.last k) = 0 := by simp

private lemma orthogonalBlockSucc_mem_weight_two_four (m : ℕ)
    {X : Matrix.orthogonalGroup (Fin (2 * m + 5)) (ZMod 2)}
    (hX : X ∈ Subgroup.closure
      {C : Matrix.orthogonalGroup (Fin (2 * m + 5)) (ZMod 2) |
        ∃ (c : Fin (2 * m + 5) → ZMod 2) (hc : parity c = 0),
          C = householderBin c hc}) :
    (TauCeti.orthogonalBlockSucc (ZMod 2) (2 * m + 5) X :
        Matrix.orthogonalGroup (Fin (2 * (m + 3))) (ZMod 2)) ∈ Subgroup.closure
      {A : Matrix.orthogonalGroup (Fin (2 * (m + 3))) (ZMod 2) |
        ∃ (c : Fin (2 * (m + 3)) → ZMod 2) (hc : parity c = 0),
          (hammingWeight c = 2 ∨ hammingWeight c = 4) ∧ A = householderBin c hc} := by
  let H : Subgroup (Matrix.orthogonalGroup (Fin ((2 * m + 5) + 1)) (ZMod 2)) :=
    Subgroup.closure
      {A : Matrix.orthogonalGroup (Fin ((2 * m + 5) + 1)) (ZMod 2) |
        ∃ (c : Fin ((2 * m + 5) + 1) → ZMod 2) (hc : parity c = 0),
          (hammingWeight c = 2 ∨ hammingWeight c = 4) ∧ A = householderBin c hc}
  change TauCeti.orthogonalBlockSucc (ZMod 2) (2 * m + 5) X ∈ H
  induction hX using Subgroup.closure_induction with
  | mem C hC =>
    obtain ⟨c, hc, rfl⟩ := hC
    have hc' : parity (Fin.snoc c (0 : ZMod 2)) = 0 := by rw [parity_snoc_zero, hc]
    have hc'_ne : (Fin.snoc c (0 : ZMod 2) : Fin (2 * (m + 3)) → ZMod 2) ≠
        allOnes (2 * (m + 3)) := fun h ↦ by
      have h' := congrFun h (Fin.last (2 * m + 5))
      rw [allOnes_apply] at h'
      exact zero_ne_one ((snoc_zero_last c).symm.trans h')
    have hlift : TauCeti.orthogonalBlockSucc (ZMod 2) (2 * m + 5) (householderBin c hc) =
        householderBin (Fin.snoc c (0 : ZMod 2)) hc' := by
      refine Subtype.ext ?_
      rw [TauCeti.coe_orthogonalBlockSucc, coe_householderBin, coe_householderBin,
        blockSucc_householderBinMat]
    rw [hlift]
    exact householderBin_mem_weight_two_four_of_ne_allOnes (n := m + 3)
      (Fin.snoc c (0 : ZMod 2)) hc' hc'_ne
  | one => rw [map_one]; exact H.one_mem
  | mul _ _ _ _ hx hy => rw [map_mul]; exact H.mul_mem hx hy
  | inv _ _ hx => rw [map_inv]; exact H.inv_mem hx

/-- **Weight-2 and weight-4 generation in even dimension**: for every $n \in \mathbb{N}$, the
binary Householder reflections of Hamming weight $2$ or $4$ generate all of
$\mathrm{O}(2n, \mathbb{F}_2)$. -/
theorem closure_householderBin_weight_two_four_eq_top (n : ℕ) :
    Subgroup.closure
        {A : Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2) |
          ∃ (a : Fin (2 * n) → ZMod 2) (ha : parity a = 0),
            (hammingWeight a = 2 ∨ hammingWeight a = 4) ∧ A = householderBin a ha} = ⊤ := by
  rw [eq_top_iff, ← closure_householderBin_eq_top (2 * n), Subgroup.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  by_cases hne : a = allOnes (2 * n)
  · subst hne
    rcases n with _ | _ | _ | m
    · have h0 : householderBin (allOnes (2 * 0)) ha = 1 :=
        Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
      rw [h0]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure
        ⟨allOnes 2, ha, Or.inl ((hammingWeight_eq_iff_eq_allOnes _).mpr rfl), rfl⟩
    · exact Subgroup.subset_closure
        ⟨allOnes 4, ha, Or.inr ((hammingWeight_eq_iff_eq_allOnes _).mpr rfl), rfl⟩
    · let i₀ : Fin (2 * (m + 3)) := ⟨0, by omega⟩
      let i₁ : Fin (2 * (m + 3)) := ⟨1, by omega⟩
      let i₂ : Fin (2 * (m + 3)) := ⟨2, by omega⟩
      let i₃ : Fin (2 * (m + 3)) := ⟨3, by omega⟩
      let iL : Fin (2 * (m + 3)) := Fin.last (2 * m + 5)
      let e₀ : Fin (2 * (m + 3)) → ZMod 2 := Pi.single i₀ 1
      let e₁ : Fin (2 * (m + 3)) → ZMod 2 := Pi.single i₁ 1
      let e₂ : Fin (2 * (m + 3)) → ZMod 2 := Pi.single i₂ 1
      let eL : Fin (2 * (m + 3)) → ZMod 2 := Pi.single iL 1
      let u : Fin (2 * (m + 3)) → ZMod 2 := allOnes (2 * (m + 3)) + e₀ + e₁
      let v : Fin (2 * (m + 3)) → ZMod 2 := e₀ + e₁ + e₂ + eL
      let w : Fin (2 * (m + 3)) → ZMod 2 := e₂ + eL
      have hz2 : (1 : ZMod 2) + 1 = 0 := by decide
      have hu_p : parity u = 0 := by
        simp only [u, e₀, e₁, parity_add, parity_single]
        rw [parity_allOnes_two_mul, zero_add, hz2]
      have hv_p : parity v = 0 := by
        simp only [v, e₀, e₁, e₂, eL, parity_add, parity_single]; rw [hz2, zero_add, hz2]
      have hw_p : parity w = 0 := by
        simp only [w, e₂, eL, parity_add, parity_single]; exact hz2
      have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
      have h02 : i₀ ≠ i₂ := by simp [Fin.ext_iff, i₀, i₂]
      have h12 : i₁ ≠ i₂ := by simp [Fin.ext_iff, i₁, i₂]
      have h0L : i₀ ≠ iL := by simp [Fin.ext_iff, i₀, iL]
      have h1L : i₁ ≠ iL := by simp [Fin.ext_iff, i₁, iL]
      have h2L : i₂ ≠ iL := by simp [Fin.ext_iff, i₂, iL]
      have hu_ne : u ≠ allOnes (2 * (m + 3)) := fun h ↦ by
        have hi := congrFun h i₀
        simp only [u, Pi.add_apply, allOnes_apply, e₀, e₁, Pi.single_eq_same,
          Pi.single_eq_of_ne h01] at hi
        rw [hz2, zero_add] at hi; exact zero_ne_one hi
      have hv_ne : v ≠ allOnes (2 * (m + 3)) := fun h ↦ by
        have hi := congrFun h i₃
        have h03 : i₀ ≠ i₃ := by simp [Fin.ext_iff, i₀, i₃]
        have h13 : i₁ ≠ i₃ := by simp [Fin.ext_iff, i₁, i₃]
        have h23 : i₂ ≠ i₃ := by simp [Fin.ext_iff, i₂, i₃]
        have h3L : i₃ ≠ iL := by simp [Fin.ext_iff, i₃, iL]
        simp only [v, Pi.add_apply, allOnes_apply, e₀, e₁, e₂, eL,
          Pi.single_eq_of_ne h03.symm, Pi.single_eq_of_ne h13.symm,
          Pi.single_eq_of_ne h23.symm, Pi.single_eq_of_ne h3L] at hi
        simp at hi
      have hw_ne : w ≠ allOnes (2 * (m + 3)) := fun h ↦ by
        have hi := congrFun h i₀
        simp only [w, Pi.add_apply, allOnes_apply, e₂, eL, Pi.single_eq_of_ne h02,
          Pi.single_eq_of_ne h0L] at hi
        simp at hi
      have h_all : householderBinMat (allOnes (2 * (m + 3))) *ᵥ eL =
          eL + allOnes (2 * (m + 3)) := by
        rw [householderBinMat_mulVec, dotProduct_single, mul_one, allOnes_apply, one_smul]
      have h_u : householderBinMat u *ᵥ (eL + allOnes (2 * (m + 3))) = e₀ + e₁ + eL := by
        have hdot : u ⬝ᵥ (eL + allOnes (2 * (m + 3))) = 1 := by
          simp only [u, add_dotProduct, dotProduct_add, ← parity_def]
          rw [parity_allOnes_two_mul, zero_add]
          simp only [e₀, e₁, eL, dotProduct_single, single_dotProduct, mul_one, allOnes_apply,
            Pi.single_eq_of_ne h0L.symm, Pi.single_eq_of_ne h1L.symm, add_zero]
          rw [← add_assoc, hz2, zero_add]
        rw [householderBinMat_mulVec, hdot, one_smul]
        ext i; simp only [Pi.add_apply, u]
        rw [show eL i + allOnes (2 * (m + 3)) i + (allOnes (2 * (m + 3)) i + e₀ i + e₁ i) =
            e₀ i + e₁ i + eL i + (allOnes (2 * (m + 3)) i + allOnes (2 * (m + 3)) i) by ring,
          zmodTwo_add_self, add_zero]
      have h_v : householderBinMat v *ᵥ (e₀ + e₁ + eL) = e₂ := by
        have hdot : v ⬝ᵥ (e₀ + e₁ + eL) = 1 := by
          simp only [v, add_dotProduct, e₀, e₁, e₂, eL, single_dotProduct, Pi.add_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h01,
            Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm,
            Pi.single_eq_of_ne h0L.symm, Pi.single_eq_of_ne h1L.symm,
            Pi.single_eq_of_ne h2L, Pi.single_eq_of_ne h0L, Pi.single_eq_of_ne h1L]
          simp [hz2]
        rw [householderBinMat_mulVec, hdot, one_smul]
        ext i; simp only [Pi.add_apply, v]
        rw [show e₀ i + e₁ i + eL i + (e₀ i + e₁ i + e₂ i + eL i) =
            e₂ i + ((e₀ i + e₀ i) + (e₁ i + e₁ i) + (eL i + eL i)) by ring]
        simp only [zmodTwo_add_self, add_zero]
      have h_w : householderBinMat w *ᵥ e₂ = eL := by
        have hdot : w ⬝ᵥ e₂ = 1 := by
          simp only [w, e₂, eL, dotProduct_single, mul_one, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h2L, add_zero]
        rw [householderBinMat_mulVec, hdot, one_smul]
        ext i; simp only [Pi.add_apply, w, ← add_assoc, zmodTwo_add_self, zero_add]
      let B : Matrix.orthogonalGroup (Fin (2 * (m + 3))) (ZMod 2) :=
        householderBin w hw_p * householderBin v hv_p * householderBin u hu_p *
          householderBin (allOnes (2 * (m + 3))) ha
      have hBfix :
          (B : Matrix (Fin (2 * (m + 3))) (Fin (2 * (m + 3))) (ZMod 2)) *ᵥ eL = eL := by
        change (householderBinMat w * householderBinMat v * householderBinMat u *
          householderBinMat (allOnes (2 * (m + 3)))) *ᵥ eL = eL
        simp only [← Matrix.mulVec_mulVec, h_all, h_u, h_v, h_w]
      obtain ⟨B', hB'⟩ := (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single (ZMod 2)
        (2 * m + 5) B).mpr hBfix
      have hB_mem : B ∈ Subgroup.closure
          {A : Matrix.orthogonalGroup (Fin (2 * (m + 3))) (ZMod 2) |
            ∃ (c : Fin (2 * (m + 3)) → ZMod 2) (hc : parity c = 0),
              (hammingWeight c = 2 ∨ hammingWeight c = 4) ∧ A = householderBin c hc} := by
        rw [← hB']
        exact orthogonalBlockSucc_mem_weight_two_four m
          (by rw [closure_householderBin_eq_top (2 * m + 5)]; trivial)
      have h_eq : householderBin (allOnes (2 * (m + 3))) ha =
          householderBin u hu_p * householderBin v hv_p * householderBin w hw_p * B := by
        have hsq (x : Fin (2 * (m + 3)) → ZMod 2) (hx : parity x = 0) :
            householderBin x hx * householderBin x hx = 1 := by rw [← sq, householderBin_sq]
        have hid : householderBin u hu_p * householderBin v hv_p * householderBin w hw_p *
            (householderBin w hw_p * householderBin v hv_p * householderBin u hu_p) = 1 := by
          calc
            householderBin u hu_p * householderBin v hv_p * householderBin w hw_p *
                (householderBin w hw_p * householderBin v hv_p * householderBin u hu_p)
                = householderBin u hu_p * (householderBin v hv_p *
                    ((householderBin w hw_p * householderBin w hw_p) *
                      householderBin v hv_p)) * householderBin u hu_p := by
                  simp only [mul_assoc]
            _ = 1 := by rw [hsq w hw_p, one_mul, hsq v hv_p, mul_one, hsq u hu_p]
        have hB : B =
            (householderBin w hw_p * householderBin v hv_p * householderBin u hu_p) *
              householderBin (allOnes (2 * (m + 3))) ha := rfl
        rw [hB, ← mul_assoc, hid, one_mul]
      rw [h_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (householderBin_mem_weight_two_four_of_ne_allOnes u hu_p hu_ne)
        (householderBin_mem_weight_two_four_of_ne_allOnes v hv_p hv_ne))
        (householderBin_mem_weight_two_four_of_ne_allOnes w hw_p hw_ne)) hB_mem
  · exact householderBin_mem_weight_two_four_of_ne_allOnes a ha hne

/-- In dimension `2`, the Householder reflection along `allOnes 2` is not the identity
element of `Matrix.orthogonalGroup (Fin 2) (ZMod 2)`. -/
theorem allOnes_two_householderBin_ne_one :
    householderBin (allOnes 2) (parity_allOnes_two_mul 1) ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun (congrArg
    (fun A : Matrix.orthogonalGroup (Fin 2) (ZMod 2) ↦
      (A : Matrix (Fin 2) (Fin 2) (ZMod 2))) h) 0) 1
  simp [coe_householderBin, householderBinMat_apply] at h01

/-- In dimension `2` (`n = 1`), binary Householder reflections of Hamming weight `2` or `4`
with `a ≠ allOnes 2` have empty generating set (`⊥`) and therefore do not generate
`Matrix.orthogonalGroup (Fin 2) (ZMod 2)`. -/
theorem not_closure_householderBin_weight_two_four_ne_allOnes_two :
    Subgroup.closure
        {A : Matrix.orthogonalGroup (Fin 2) (ZMod 2) |
          ∃ (a : Fin 2 → ZMod 2) (ha : parity a = 0),
            (hammingWeight a = 2 ∨ hammingWeight a = 4) ∧ a ≠ allOnes 2 ∧
              A = householderBin a ha} ≠ ⊤ := by
  have hempty :
      {A : Matrix.orthogonalGroup (Fin 2) (ZMod 2) |
        ∃ (a : Fin 2 → ZMod 2) (ha : parity a = 0),
          (hammingWeight a = 2 ∨ hammingWeight a = 4) ∧ a ≠ allOnes 2 ∧
            A = householderBin a ha} = ∅ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro a _ (hwt | hwt) hne _
    · exact hne ((hammingWeight_eq_iff_eq_allOnes a).mp hwt)
    · have hle := hammingWeight_le a
      omega
  rw [hempty, Subgroup.closure_empty]
  intro htop
  have hmem : householderBin (allOnes 2) (parity_allOnes_two_mul 1) ∈
      (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 2) (ZMod 2))) := htop ▸ Subgroup.mem_top _
  exact allOnes_two_householderBin_ne_one (Subgroup.mem_bot.mp hmem)

end WeightTwoFourGeneration

end Matrix.SymplecticGroup
