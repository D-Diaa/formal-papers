module

public import TauCeti.GroupTheory.FreeGroup.PingPong
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Rank-One Transvections, Ping-Pong Dynamics, and Word Growth

Given a column vector `u : α → R` and a row functional `v : α → R` with vanishing pairing
`v ⬝ᵥ u = 0`, the rank-one perturbation `1 - vecMulVec u v` defines a unipotent linear automorphism
`PaperLib.Matrix.transvectionByVec u v h : GL α R`. Over an arbitrary ring `R`, its nilpotent
rank-one part `vecMulVec u v` squares to zero, so natural and integer powers rescale the rank-one
term linearly: `(transvectionByVec u v h ^ m : Matrix α α R) = 1 - m • vecMulVec u v`. Over a
commutative ring, `transvectionByVec u v h` has determinant `1`, acts on vectors by subtracting
`(v ⬝ᵥ x) • u`, preserves the hyperplane functional `v ⬝ᵥ ·`, and transforms equivariantly under
conjugation in `GL α R`.

Over a strict linearly ordered commutative ring, pairs of rank-one transvections whose mutual
pairings satisfy `2 ≤ |v₂ ⬝ᵥ u₁|` and `2 ≤ |v₁ ⬝ᵥ u₂|` play cyclic ping-pong on the disjoint open
cones `{x | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|}` and `{x | |v₂ ⬝ᵥ x| < |v₁ ⬝ᵥ x|}`, freely generating a rank-two
free subgroup of `GL α R` and yielding free subgroups of arbitrary rank from conjugate families.
Any two elements `a, b ∈ H` of a subgroup `H ≤ G` that freely generate a free group of rank two
induce injective positive-word maps `PaperLib.Subgroup.boolWord a b ha hb L : (Fin L → Bool) → H`,
giving exact `2 ^ L` positive-word growth at every length `L : ℕ`.

## Main declarations

- `PaperLib.Matrix.transvectionByVec`, `PaperLib.Matrix.transvectionByVec_def`,
  `PaperLib.Matrix.coe_transvectionByVec`, `PaperLib.Matrix.coe_transvectionByVec_inv`: rank-one
  vector transvection `1 - vecMulVec u v` in `GL α R` for `v ⬝ᵥ u = 0`, together with its matrix
  and inverse matrix coercions.
- `PaperLib.Matrix.vecMulVec_sq_eq_zero_of_dotProduct_eq_zero`,
  `PaperLib.Matrix.coe_transvectionByVec_sub_one_sq`, `PaperLib.Matrix.coe_transvectionByVec_pow`,
  `PaperLib.Matrix.coe_transvectionByVec_zpow`, `PaperLib.Matrix.transvectionByVec_comm`:
  unipotency, linear power formulas, and commutation under vanishing cross-pairings.
- `PaperLib.Matrix.det_transvectionByVec`, `PaperLib.Matrix.transvectionByVec_smul`,
  `PaperLib.Matrix.transvectionByVec_zpow_smul`,
  `PaperLib.Matrix.dotProduct_transvectionByVec_zpow_smul_self`,
  `PaperLib.Matrix.dotProduct_transpose_inv_mulVec_mulVec`,
  `PaperLib.Matrix.conj_transvectionByVec`: determinant, vector action, functional invariance, and
  `GL α R`-conjugation equivariance.
- `PaperLib.Matrix.transvectionByVec_zpow_smul_cone_subset`,
  `PaperLib.Matrix.injective_freeGroup_lift_transvectionByVec_pair`,
  `PaperLib.Matrix.injective_freeGroup_lift_conj_transvectionByVec`,
  `PaperLib.Matrix.injective_freeGroup_lift_transvectionByVec_conj`,
  `PaperLib.Matrix.injective_freeGroup_lift_conj_transvectionByVec_conj`: higher-dimensional cone
  ping-pong dynamics and free-subgroup criteria for transvection pairs and conjugates.
- `PaperLib.Subgroup.boolWord`, `PaperLib.Subgroup.injective_boolWord_of_injective_freeGroup_lift`,
  `PaperLib.Subgroup.boolWordEmbedding`, `PaperLib.Subgroup.natCard_range_boolWord`,
  `PaperLib.Matrix.injective_freeGroup_lift_transvectionByVec_fin_two_two`,
  `PaperLib.Matrix.not_injective_freeGroup_lift_orthogonal_transvectionByVec`: positive-word
  embeddings, `2 ^ L` word growth in subgroups, the Sanov free-subgroup example in `GL (Fin 2) ℤ`,
  and a commuting counterexample in `GL (Fin 4) ℤ`.
-/

public section

open scoped Pointwise
open Matrix

namespace PaperLib.Matrix

section VecMulVecRing

variable {R α : Type*} [Fintype α] [Ring R]

/-- When the pairing `v ⬝ᵥ u` vanishes, the rank-one matrix `vecMulVec u v` squares to zero. -/
theorem vecMulVec_sq_eq_zero_of_dotProduct_eq_zero {u v : α → R} (h : v ⬝ᵥ u = 0) :
    vecMulVec u v * vecMulVec u v = 0 := by
  rw [vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero]

end VecMulVecRing

section Ring

variable {R α : Type*} [Fintype α] [DecidableEq α] [Ring R]

/-- The rank-one transvection `1 - vecMulVec u v` as an element of `GL α R` when `v ⬝ᵥ u = 0`. -/
@[expose]
def transvectionByVec (u v : α → R) (h : v ⬝ᵥ u = 0) : GL α R :=
  TauCeti.oneSubVecMulVecGL (-1) u v (by simp [h])

/-- Definitional expansion of `PaperLib.Matrix.transvectionByVec` in terms of
`TauCeti.oneSubVecMulVecGL`. -/
lemma transvectionByVec_def (u v : α → R) (h : v ⬝ᵥ u = 0) :
    transvectionByVec u v h = TauCeti.oneSubVecMulVecGL (-1) u v (by simp [h]) :=
  rfl

/-- The matrix underlying `PaperLib.Matrix.transvectionByVec u v h` is `1 - vecMulVec u v`. -/
@[simp, grind =]
theorem coe_transvectionByVec (u v : α → R) (h : v ⬝ᵥ u = 0) :
    (transvectionByVec u v h : Matrix α α R) = 1 - vecMulVec u v := by
  rw [transvectionByVec_def, TauCeti.coe_oneSubVecMulVecGL]

/-- The matrix underlying the inverse of `PaperLib.Matrix.transvectionByVec u v h` is
`1 + vecMulVec u v`. -/
@[simp, grind =]
theorem coe_transvectionByVec_inv (u v : α → R) (h : v ⬝ᵥ u = 0) :
    (↑(transvectionByVec u v h)⁻¹ : Matrix α α R) = 1 + vecMulVec u v := by
  simp [transvectionByVec, sub_eq_add_neg]

/-- A rank-one transvection is unipotent of order two: subtracting the identity matrix yields a
square-zero matrix. -/
theorem coe_transvectionByVec_sub_one_sq (u v : α → R) (h : v ⬝ᵥ u = 0) :
    ((transvectionByVec u v h : Matrix α α R) - 1) ^ 2 = 0 := by
  rw [coe_transvectionByVec, sub_sub_cancel_left, sq, neg_mul_neg,
    vecMulVec_sq_eq_zero_of_dotProduct_eq_zero h]

/-- The `n`-th natural power of `PaperLib.Matrix.transvectionByVec u v h` has underlying matrix
`1 - n • vecMulVec u v`. -/
theorem coe_transvectionByVec_pow (u v : α → R) (h : v ⬝ᵥ u = 0) (n : ℕ) :
    ((transvectionByVec u v h ^ n : GL α R) : Matrix α α R) = 1 - n • vecMulVec u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, coe_transvectionByVec, sub_mul, one_mul, mul_sub, mul_one,
      smul_mul_assoc, vecMulVec_sq_eq_zero_of_dotProduct_eq_zero h, smul_zero, sub_zero,
      succ_nsmul]
    abel

/-- The `m`-th integer power of `PaperLib.Matrix.transvectionByVec u v h` has underlying matrix
`1 - m • vecMulVec u v`. -/
@[simp]
theorem coe_transvectionByVec_zpow (u v : α → R) (h : v ⬝ᵥ u = 0) (m : ℤ) :
    ((transvectionByVec u v h ^ m : GL α R) : Matrix α α R) = 1 - m • vecMulVec u v := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, coe_transvectionByVec_pow, natCast_zsmul]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hneg : (-v) ⬝ᵥ u = 0 := by rw [neg_dotProduct, h, neg_zero]
    have hinv : (transvectionByVec u v h)⁻¹ = transvectionByVec u (-v) hneg := by
      ext1
      rw [coe_transvectionByVec_inv, coe_transvectionByVec, vecMulVec_neg, sub_neg_eq_add]
    rw [hinv, coe_transvectionByVec_pow, vecMulVec_neg, smul_neg, sub_neg_eq_add, negSucc_zsmul,
      sub_neg_eq_add]

/-- Two rank-one transvections commute in `GL α R` when both mutual pairings vanish. -/
theorem transvectionByVec_comm {u₁ v₁ u₂ v₂ : α → R} (h₁ : v₁ ⬝ᵥ u₁ = 0) (h₂ : v₂ ⬝ᵥ u₂ = 0)
    (h₁₂ : v₁ ⬝ᵥ u₂ = 0) (h₂₁ : v₂ ⬝ᵥ u₁ = 0) :
    Commute (transvectionByVec u₁ v₁ h₁) (transvectionByVec u₂ v₂ h₂) := by
  rw [commute_iff_eq]
  ext1
  simpa only [Units.val_mul, coe_transvectionByVec] using
    TauCeti.one_sub_vecMulVec_mul_comm h₁₂ h₂₁

end Ring

section CommRing

variable {R α : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- Over a commutative ring, every rank-one transvection has determinant `1`. -/
theorem det_transvectionByVec (u v : α → R) (h : v ⬝ᵥ u = 0) :
    (transvectionByVec u v h : Matrix α α R).det = 1 := by
  rw [coe_transvectionByVec, TauCeti.det_one_sub_vecMulVec, h, sub_zero]

/-- Acting on a column vector `x : α → R`, `PaperLib.Matrix.transvectionByVec u v h` subtracts
`(v ⬝ᵥ x) • u` from `x`. -/
@[simp]
theorem transvectionByVec_smul (u v : α → R) (h : v ⬝ᵥ u = 0) (x : α → R) :
    transvectionByVec u v h • x = x - (v ⬝ᵥ x) • u := by
  rw [Units.smul_def, smul_eq_mulVec, coe_transvectionByVec, sub_mulVec, one_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul]

/-- Acting on a column vector `x : α → R`, the `m`-th integer power of
`PaperLib.Matrix.transvectionByVec u v h` subtracts `(m • (v ⬝ᵥ x)) • u` from `x`. -/
@[simp]
theorem transvectionByVec_zpow_smul (u v : α → R) (h : v ⬝ᵥ u = 0) (m : ℤ) (x : α → R) :
    (transvectionByVec u v h ^ m) • x = x - (m • (v ⬝ᵥ x)) • u := by
  rw [Units.smul_def, smul_eq_mulVec, coe_transvectionByVec_zpow, sub_mulVec, one_mulVec,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, ← smul_assoc]

/-- Integer powers of `PaperLib.Matrix.transvectionByVec u v h` preserve the linear functional
`v ⬝ᵥ ·`. -/
theorem dotProduct_transvectionByVec_zpow_smul_self (u v : α → R) (h : v ⬝ᵥ u = 0) (m : ℤ)
    (x : α → R) :
    v ⬝ᵥ ((transvectionByVec u v h ^ m) • x) = v ⬝ᵥ x := by
  rw [transvectionByVec_zpow_smul, dotProduct_sub, dotProduct_smul, h, smul_zero, sub_zero]

/-- The contragredient action `(g⁻¹)ᵀ *ᵥ v` on row functionals and the standard action `g *ᵥ u` on
column vectors preserve the dot-product pairing `v ⬝ᵥ u`. -/
lemma dotProduct_transpose_inv_mulVec_mulVec (g : GL α R) (u v : α → R) :
    ((↑g⁻¹ : Matrix α α R)ᵀ *ᵥ v) ⬝ᵥ ((g : Matrix α α R) *ᵥ u) = v ⬝ᵥ u := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec, vecMul_vecMul,
    Units.inv_mul, vecMul_one]

/-- Conjugating `PaperLib.Matrix.transvectionByVec u v h` by `g : GL α R` transports the direction
vector `u` by `g` and the functional `v` contragrediently by `(g⁻¹)ᵀ`. -/
theorem conj_transvectionByVec (g : GL α R) (u v : α → R) (h : v ⬝ᵥ u = 0) :
    g * transvectionByVec u v h * g⁻¹ =
      transvectionByVec ((g : Matrix α α R) *ᵥ u) ((↑g⁻¹ : Matrix α α R)ᵀ *ᵥ v)
        ((dotProduct_transpose_inv_mulVec_mulVec g u v).trans h) := by
  ext1
  rw [Units.val_mul, Units.val_mul, coe_transvectionByVec, coe_transvectionByVec,
    mul_sub, mul_one, sub_mul, Units.mul_inv, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose]

end CommRing

section OrderedRing

variable {R α : Type*} [Fintype α] [DecidableEq α] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- Over a strict linearly ordered commutative ring, every nonzero integer power of
`PaperLib.Matrix.transvectionByVec u₁ v₁ h₁` maps the open cone `{x | |v₂ ⬝ᵥ x| < |v₁ ⬝ᵥ x|}`
into the opposite open cone `{x | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|}` whenever `2 ≤ |v₂ ⬝ᵥ u₁|`. -/
theorem transvectionByVec_zpow_smul_cone_subset {u₁ v₁ v₂ : α → R}
    (h₁ : v₁ ⬝ᵥ u₁ = 0) (hc : 2 ≤ |v₂ ⬝ᵥ u₁|) {m : ℤ} (hm : m ≠ 0) :
    (transvectionByVec u₁ v₁ h₁ ^ m) • {x : α → R | |v₂ ⬝ᵥ x| < |v₁ ⬝ᵥ x|} ⊆
      {x : α → R | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|} := by
  rintro _ ⟨x, hx, rfl⟩
  change |v₂ ⬝ᵥ x| < |v₁ ⬝ᵥ x| at hx
  change |v₁ ⬝ᵥ ((transvectionByVec u₁ v₁ h₁ ^ m) • x)| <
    |v₂ ⬝ᵥ ((transvectionByVec u₁ v₁ h₁ ^ m) • x)|
  rw [dotProduct_transvectionByVec_zpow_smul_self, transvectionByVec_zpow_smul,
    dotProduct_sub, dotProduct_smul, zsmul_eq_mul, smul_eq_mul]
  have hm1 : (1 : R) ≤ |(m : R)| := by exact_mod_cast Int.one_le_abs hm
  have hprod : 2 ≤ |(m : R)| * |v₂ ⬝ᵥ u₁| := by nlinarith [abs_nonneg (v₂ ⬝ᵥ u₁)]
  have h2 : 2 * |v₁ ⬝ᵥ x| ≤ |(m : R) * (v₁ ⬝ᵥ x) * (v₂ ⬝ᵥ u₁)| := by
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (v₁ ⬝ᵥ x)]
  have h3 : |(m : R) * (v₁ ⬝ᵥ x) * (v₂ ⬝ᵥ u₁)| ≤
      |v₂ ⬝ᵥ x| + |v₂ ⬝ᵥ x - (m : R) * (v₁ ⬝ᵥ x) * (v₂ ⬝ᵥ u₁)| := by
    have hsub := abs_sub_le ((m : R) * (v₁ ⬝ᵥ x) * (v₂ ⬝ᵥ u₁)) (v₂ ⬝ᵥ x) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at hsub
    linarith
  linarith

/-- Two rank-one transvections whose mutual pairings satisfy `2 ≤ |v₂ ⬝ᵥ u₁|` and `2 ≤ |v₁ ⬝ᵥ u₂|`
freely generate a free subgroup of rank two in `GL α R`. -/
theorem injective_freeGroup_lift_transvectionByVec_pair {u₁ v₁ u₂ v₂ : α → R}
    (h₁ : v₁ ⬝ᵥ u₁ = 0) (h₂ : v₂ ⬝ᵥ u₂ = 0)
    (hc₁ : 2 ≤ |v₂ ⬝ᵥ u₁|) (hc₂ : 2 ≤ |v₁ ⬝ᵥ u₂|) :
    Function.Injective
      (FreeGroup.lift ![transvectionByVec u₁ v₁ h₁, transvectionByVec u₂ v₂ h₂]) := by
  have hne : {x : α → R | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|}.Nonempty :=
    ⟨u₁, by
      simp only [Set.mem_ofPred_eq, h₁, abs_zero]
      linarith⟩
  have hdisj :
      Disjoint {x : α → R | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|} {x : α → R | |v₂ ⬝ᵥ x| < |v₁ ⬝ᵥ x|} :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm hx₁ hx₂
  exact FreeGroup.injective_lift_of_ping_pong_pair hne hdisj
    (fun _ hm ↦ transvectionByVec_zpow_smul_cone_subset h₁ hc₁ hm)
    (fun _ hm ↦ transvectionByVec_zpow_smul_cone_subset h₂ hc₂ hm)

/-- Given two ping-pong rank-one transvections with `2 ≤ |v₂ ⬝ᵥ u₁|` and `2 ≤ |v₁ ⬝ᵥ u₂|` and an
injective family of integer exponents `k : ι → ℤ`, the conjugates of the first transvection by the
`k i`-th powers of the second freely generate a free subgroup of `GL α R`. -/
theorem injective_freeGroup_lift_conj_transvectionByVec {ι : Type*} {k : ι → ℤ}
    (hk : Function.Injective k) {u₁ v₁ u₂ v₂ : α → R}
    (h₁ : v₁ ⬝ᵥ u₁ = 0) (h₂ : v₂ ⬝ᵥ u₂ = 0)
    (hc₁ : 2 ≤ |v₂ ⬝ᵥ u₁|) (hc₂ : 2 ≤ |v₁ ⬝ᵥ u₂|) :
    Function.Injective (FreeGroup.lift fun i ↦
      transvectionByVec u₂ v₂ h₂ ^ k i * transvectionByVec u₁ v₁ h₁ *
        (transvectionByVec u₂ v₂ h₂ ^ k i)⁻¹) := by
  have hne : {x : α → R | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|}.Nonempty :=
    ⟨u₁, by
      simp only [Set.mem_ofPred_eq, h₁, abs_zero]
      linarith⟩
  have hdisj :
      Disjoint {x : α → R | |v₁ ⬝ᵥ x| < |v₂ ⬝ᵥ x|} {x : α → R | |v₂ ⬝ᵥ x| < |v₁ ⬝ᵥ x|} :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm hx₁ hx₂
  exact FreeGroup.injective_lift_conj_zpow_of_ping_pong hne hdisj
    (fun _ hm ↦ transvectionByVec_zpow_smul_cone_subset h₁ hc₁ hm)
    (fun _ hm ↦ transvectionByVec_zpow_smul_cone_subset h₂ hc₂ hm) hk

/-- A rank-one transvection `T = transvectionByVec u v h` and its `GL α R`-conjugate `g * T * g⁻¹`
freely generate a free subgroup of rank two whenever `2 ≤ |v ⬝ᵥ (g *ᵥ u)|` and
`2 ≤ |v ⬝ᵥ (g⁻¹ *ᵥ u)|`. -/
theorem injective_freeGroup_lift_transvectionByVec_conj {u v : α → R}
    (h : v ⬝ᵥ u = 0) {g : GL α R}
    (hg₁ : 2 ≤ |v ⬝ᵥ ((g : Matrix α α R) *ᵥ u)|)
    (hg₂ : 2 ≤ |v ⬝ᵥ ((↑g⁻¹ : Matrix α α R) *ᵥ u)|) :
    Function.Injective
      (FreeGroup.lift ![transvectionByVec u v h, g * transvectionByVec u v h * g⁻¹]) := by
  rw [conj_transvectionByVec]
  refine injective_freeGroup_lift_transvectionByVec_pair h _ ?_ hg₁
  rwa [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec]

/-- Under the conjugate ping-pong pairings `2 ≤ |v ⬝ᵥ (g *ᵥ u)|` and `2 ≤ |v ⬝ᵥ (g⁻¹ *ᵥ u)|`,
conjugating `T = transvectionByVec u v h` by distinct integer powers `k i` of `g * T * g⁻¹` yields
a free basis of a free subgroup of `GL α R`. -/
theorem injective_freeGroup_lift_conj_transvectionByVec_conj {ι : Type*} {k : ι → ℤ}
    (hk : Function.Injective k) {u v : α → R} (h : v ⬝ᵥ u = 0) {g : GL α R}
    (hg₁ : 2 ≤ |v ⬝ᵥ ((g : Matrix α α R) *ᵥ u)|)
    (hg₂ : 2 ≤ |v ⬝ᵥ ((↑g⁻¹ : Matrix α α R) *ᵥ u)|) :
    Function.Injective (FreeGroup.lift fun i ↦
      (g * transvectionByVec u v h * g⁻¹) ^ k i * transvectionByVec u v h *
        ((g * transvectionByVec u v h * g⁻¹) ^ k i)⁻¹) := by
  have hconj := conj_transvectionByVec g u v h
  simp only [hconj]
  refine injective_freeGroup_lift_conj_transvectionByVec hk h _ ?_ hg₁
  rwa [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec]

end OrderedRing

section Examples

/-- Sanov-type example in `GL (Fin 2) ℤ`: the elementary rank-one transvections with parameters
`2` along the two coordinate axes freely generate a free subgroup of rank two. -/
theorem injective_freeGroup_lift_transvectionByVec_fin_two_two :
    Function.Injective (FreeGroup.lift
      ![transvectionByVec (Pi.single (0 : Fin 2) (1 : ℤ)) (Pi.single 1 2) (by simp),
        transvectionByVec (Pi.single (1 : Fin 2) (1 : ℤ)) (Pi.single 0 2) (by simp)]) := by
  refine injective_freeGroup_lift_transvectionByVec_pair _ _ ?_ ?_ <;> norm_num

/-- Commuting counterexample in `GL (Fin 4) ℤ`: two rank-one transvections supported on disjoint
coordinate pairs commute, so `FreeGroup.lift` on the pair is not injective. -/
theorem not_injective_freeGroup_lift_orthogonal_transvectionByVec :
    ¬ Function.Injective (FreeGroup.lift
      ![transvectionByVec (Pi.single (0 : Fin 4) (1 : ℤ)) (Pi.single 1 1) (by decide),
        transvectionByVec (Pi.single (2 : Fin 4) (1 : ℤ)) (Pi.single 3 1) (by decide)]) := by
  intro hinj
  let T₁ : GL (Fin 4) ℤ :=
    transvectionByVec (Pi.single (0 : Fin 4) (1 : ℤ)) (Pi.single 1 1) (by decide)
  let T₂ : GL (Fin 4) ℤ :=
    transvectionByVec (Pi.single (2 : Fin 4) (1 : ℤ)) (Pi.single 3 1) (by decide)
  have hcomm : Commute T₁ T₂ :=
    transvectionByVec_comm _ _ (by decide) (by decide)
  have heq :
      FreeGroup.lift ![T₁, T₂] (FreeGroup.of 0 * FreeGroup.of 1) =
        FreeGroup.lift ![T₁, T₂] (FreeGroup.of 1 * FreeGroup.of 0) := by
    simp only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hcomm.eq
  have hfg := hinj heq
  have hword := congrArg FreeGroup.toWord hfg
  revert hword
  decide

end Examples

end PaperLib.Matrix

open Subgroup

namespace PaperLib.Subgroup

section BoolWord

variable {G : Type*} [Group G]

/-- The positive word of length `L` in two subgroup elements `a, b ∈ H` encoded by a Boolean string
`w : Fin L → Bool` (`false` selects `a` and `true` selects `b`). -/
@[expose]
def boolWord {H : Subgroup G} (a b : G) (ha : a ∈ H) (hb : b ∈ H) (L : ℕ)
    (w : Fin L → Bool) : H :=
  (List.ofFn fun i : Fin L ↦ if w i then (⟨b, hb⟩ : H) else ⟨a, ha⟩).prod

/-- Definitional expansion of `PaperLib.Subgroup.boolWord`. -/
lemma boolWord_def {H : Subgroup G} (a b : G) (ha : a ∈ H) (hb : b ∈ H) (L : ℕ)
    (w : Fin L → Bool) :
    boolWord a b ha hb L w =
      (List.ofFn fun i : Fin L ↦ if w i then (⟨b, hb⟩ : H) else ⟨a, ha⟩).prod :=
  rfl

/-- Coercing `PaperLib.Subgroup.boolWord a b ha hb L w` to the ambient group `G` evaluates the
corresponding positive word in `a` and `b`. -/
@[simp, grind =]
theorem coe_boolWord {H : Subgroup G} (a b : G) (ha : a ∈ H) (hb : b ∈ H) (L : ℕ)
    (w : Fin L → Bool) :
    (boolWord a b ha hb L w : G) =
      (List.ofFn fun i : Fin L ↦ if w i then b else a).prod := by
  rw [boolWord_def, ← H.subtype_apply, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- At length `0`, `PaperLib.Subgroup.boolWord` evaluates to the identity element of `H`. -/
@[simp, grind =]
theorem boolWord_zero {H : Subgroup G} (a b : G) (ha : a ∈ H) (hb : b ∈ H)
    (w : Fin 0 → Bool) :
    boolWord a b ha hb 0 w = 1 := by
  simp [boolWord_def]

private def freePosWord : List Bool → FreeGroup (Fin 2)
  | [] => 1
  | c :: cs => FreeGroup.of (if c then 1 else 0) * freePosWord cs

private lemma toWord_freePosWord (l : List Bool) :
    (freePosWord l).toWord = l.map fun c ↦ (if c then (1 : Fin 2) else 0, true) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [freePosWord, FreeGroup.of, FreeGroup.toWord_mk_mul_eq, ih]
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [List.map_cons, List.head?_cons, Bool.not_true, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false, ↓reduceIte]

private lemma freePosWord_injective : Function.Injective freePosWord := by
  intro l₁ l₂ h
  have hw := congrArg FreeGroup.toWord h
  rw [toWord_freePosWord, toWord_freePosWord] at hw
  refine List.map_injective_iff.mpr ?_ hw
  intro c₁ c₂ hc
  cases c₁ <;> cases c₂ <;> simp at hc <;> rfl

private lemma lift_freePosWord (a b : G) (l : List Bool) :
    FreeGroup.lift ![a, b] (freePosWord l) =
      (l.map fun c ↦ if c then b else a).prod := by
  induction l with
  | nil => simp [freePosWord]
  | cons c cs ih =>
    rw [freePosWord, map_mul, FreeGroup.lift_apply_of, ih, List.map_cons, List.prod_cons]
    cases c <;> simp

/-- If `a, b ∈ H` freely generate a rank-two free subgroup of `G`, then positive words of fixed
length `L` in `a` and `b` define an injective map `(Fin L → Bool) → H`. -/
theorem injective_boolWord_of_injective_freeGroup_lift {H : Subgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) (hinj : Function.Injective (FreeGroup.lift ![a, b])) (L : ℕ) :
    Function.Injective (boolWord a b ha hb L) := by
  intro w₁ w₂ hw
  have hcoe : (boolWord a b ha hb L w₁ : G) = (boolWord a b ha hb L w₂ : G) :=
    congrArg Subtype.val hw
  simp only [coe_boolWord] at hcoe
  have hmap : ∀ w : Fin L → Bool,
      (List.ofFn fun i : Fin L ↦ if w i then b else a) =
        (List.ofFn w).map fun c ↦ if c then b else a := by
    intro w
    rw [List.map_ofFn]
    rfl
  rw [hmap w₁, hmap w₂, ← lift_freePosWord, ← lift_freePosWord] at hcoe
  exact List.ofFn_injective (freePosWord_injective (hinj hcoe))

/-- Bundled embedding `(Fin L → Bool) ↪ H` sending each Boolean string of length `L` to the
corresponding positive word in `a, b ∈ H`. -/
@[expose]
def boolWordEmbedding {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (hinj : Function.Injective (FreeGroup.lift ![a, b])) (L : ℕ) : (Fin L → Bool) ↪ H :=
  ⟨boolWord a b ha hb L, injective_boolWord_of_injective_freeGroup_lift ha hb hinj L⟩

/-- Definitional expansion of `PaperLib.Subgroup.boolWordEmbedding`. -/
lemma boolWordEmbedding_def {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (hinj : Function.Injective (FreeGroup.lift ![a, b])) (L : ℕ) :
    boolWordEmbedding ha hb hinj L =
      ⟨boolWord a b ha hb L, injective_boolWord_of_injective_freeGroup_lift ha hb hinj L⟩ :=
  rfl

/-- Applying `PaperLib.Subgroup.boolWordEmbedding` evaluates `PaperLib.Subgroup.boolWord`. -/
@[simp, grind =]
theorem boolWordEmbedding_apply {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (hinj : Function.Injective (FreeGroup.lift ![a, b])) (L : ℕ) (w : Fin L → Bool) :
    boolWordEmbedding ha hb hinj L w = boolWord a b ha hb L w :=
  rfl

/-- Exponential positive-word growth: if `a, b ∈ H` freely generate a rank-two free subgroup of `G`,
then the set of positive words of length `L` in `a` and `b` inside `H` has cardinality `2 ^ L`. -/
theorem natCard_range_boolWord {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (hinj : Function.Injective (FreeGroup.lift ![a, b])) (L : ℕ) :
    Nat.card (Set.range (boolWord a b ha hb L)) = 2 ^ L := by
  rw [Nat.card_range_of_injective (injective_boolWord_of_injective_freeGroup_lift ha hb hinj L),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end BoolWord

end PaperLib.Subgroup
