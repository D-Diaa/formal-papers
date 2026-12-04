module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Tensor-Product Classical Yang–Baxter Equation, Enveloping-Algebra Legs, and Cobrackets

This module develops the intrinsic tensor-product formulation of the classical Yang–Baxter equation
(CYBE) over arbitrary commutative rings, its Poincaré–Birkhoff–Witt faithfulness in the third tensor
power of the universal enveloping algebra, and the coboundary $1$-cocycle map:

1. **Swap involution, dual pairings, and skew-symmetric $r$-matrices**:
   - `PaperLib.LieAlgebra.rTensorSwap`: the tensor flip $r \mapsto r^{21}$ on $L \otimes_R L$.
   - `PaperLib.LieAlgebra.IsSkewSymmRMatrix`: skew-symmetry $r^{21} = -r$, together with the
     characterization $r = t - t^{21}$ when $2$ is invertible in $R$.
   - `PaperLib.LieAlgebra.pairDualEval` and `PaperLib.LieAlgebra.tripleDualEval`: factorized linear
     functional pairings $\langle \alpha \otimes \beta, r \rangle$ on $L \otimes_R L$ and
     $\langle \alpha \otimes \beta \otimes \gamma, \Omega \rangle$ on
     $L \otimes_R (L \otimes_R L)$.
2. **Intrinsic $3$-tensor Classical Yang–Baxter operator and modified CYBE**:
   - `PaperLib.LieAlgebra.cybeBracket1213`, `PaperLib.LieAlgebra.cybeBracket1223`,
     `PaperLib.LieAlgebra.cybeBracket1323`, and `PaperLib.LieAlgebra.cybeTensor`: the three leg
     brackets $[r_{12}, r_{13}]$, $[r_{12}, r_{23}]$, $[r_{13}, r_{23}]$ and their sum in
     $L \otimes_R (L \otimes_R L)$.
   - `PaperLib.LieAlgebra.SatisfiesCYBE` and `PaperLib.LieAlgebra.SatisfiesModifiedCYBE`: classical
     and modified Yang–Baxter predicates, functoriality along Lie algebra homomorphisms, and
     nonzero scalar invariance.
3. **Universal enveloping algebra leg formulation and PBW faithfulness**:
   - `PaperLib.LieAlgebra.ueaLeg12`, `PaperLib.LieAlgebra.ueaLeg13`,
     `PaperLib.LieAlgebra.ueaLeg23`, and `PaperLib.LieAlgebra.ueaCYBETensor`: the three leg
     embeddings in $U(L)^{\otimes 3}$ and their associative commutator sum.
   - `PaperLib.LieAlgebra.ueaCYBETensor_eq_map_cybeTensor` and
     `PaperLib.LieAlgebra.ueaCYBETensor_eq_zero_iff_satisfiesCYBE`: exact equivalence between the
     enveloping-algebra leg commutator identity and `PaperLib.LieAlgebra.SatisfiesCYBE` for any
     $R$-free Lie algebra $L$.
4. **Coboundary $1$-cocycle map**:
   - `PaperLib.LieAlgebra.rMatrixCobracket`: $\delta_r(x) = [x \otimes 1 + 1 \otimes x, r]$, its
     $1$-cocycle derivation law, preservation of skew-symmetry, and compatibility with
     $U(L) \otimes_R U(L)$.

## Main definitions

- `PaperLib.LieAlgebra.rTensorSwap`, `PaperLib.LieAlgebra.IsSkewSymmRMatrix`
- `PaperLib.LieAlgebra.pairDualEval`, `PaperLib.LieAlgebra.tripleDualEval`
- `PaperLib.LieAlgebra.cybeBracket1213`, `PaperLib.LieAlgebra.cybeBracket1223`,
  `PaperLib.LieAlgebra.cybeBracket1323`, `PaperLib.LieAlgebra.cybeTensor`,
  `PaperLib.LieAlgebra.SatisfiesCYBE`, `PaperLib.LieAlgebra.SatisfiesModifiedCYBE`
- `PaperLib.LieAlgebra.ueaLeg12`, `PaperLib.LieAlgebra.ueaLeg13`,
  `PaperLib.LieAlgebra.ueaLeg23`, `PaperLib.LieAlgebra.ueaCYBETensor`
- `PaperLib.LieAlgebra.rMatrixCobracket`

## Main results

- `PaperLib.LieAlgebra.isSkewSymmRMatrix_iff_exists_sub_rTensorSwap`
- `PaperLib.LieAlgebra.ueaCYBETensor_eq_map_cybeTensor`,
  `PaperLib.LieAlgebra.triple_iota_map_injective_of_free`,
  `PaperLib.LieAlgebra.ueaCYBETensor_eq_zero_iff_satisfiesCYBE`
- `PaperLib.LieAlgebra.rMatrixCobracket_lie`,
  `PaperLib.LieAlgebra.uea_comm_rMatrix_eq_map_rMatrixCobracket`
- `PaperLib.LieAlgebra.exists_nontrivial_satisfiesCYBE_affineLine`,
  `PaperLib.LieAlgebra.exists_skewSymm_satisfiesModifiedCYBE_not_satisfiesCYBE_heisenberg`

## References

- C. Bai, *A unified algebraic approach to the classical Yang–Baxter equation*, J. Phys. A 40
  (2007), no. 36, 11073–11082. `doi:10.1088/1751-8113/40/36/007`
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, Vol. 155, Springer, 1995.
  `doi:10.1007/978-1-4612-0783-2`
- M. A. Semenov-Tian-Shansky, *What is a classical $r$-matrix?*, Funct. Anal. Appl. 17 (1983),
  no. 4, 259–272. `doi:10.1007/bf01076717`
-/

public section

open scoped TensorProduct

namespace PaperLib

namespace LieAlgebra

/-! ### 1. Tensor Flip Involution, Dual Pairings, and Skew-Symmetric $r$-Matrices -/

section SkewSymmetry

variable (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]

/-- The tensor-factor swap linear map $r \mapsto r^{21}$ on $L \otimes_R L$. -/
def rTensorSwap : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) :=
  (TensorProduct.comm R L L).toLinearMap

/-- Definitional unfolding of `PaperLib.LieAlgebra.rTensorSwap`. -/
theorem rTensorSwap_def :
    rTensorSwap R L = (TensorProduct.comm R L L).toLinearMap := by rfl

variable {R L}

/-- Action of `PaperLib.LieAlgebra.rTensorSwap` on a pure tensor $x \otimes y$. -/
@[simp, grind =]
theorem rTensorSwap_tmul (x y : L) :
    rTensorSwap R L (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := by rfl

/-- Applying `PaperLib.LieAlgebra.rTensorSwap` twice is the identity on elements of
$L \otimes_R L$. -/
@[simp, grind =]
theorem rTensorSwap_rTensorSwap (r : L ⊗[R] L) :
    rTensorSwap R L (rTensorSwap R L r) = r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- `PaperLib.LieAlgebra.rTensorSwap` is a linear involution on $L \otimes_R L$. -/
theorem rTensorSwap_comp_self :
    (rTensorSwap R L).comp (rTensorSwap R L) = LinearMap.id := by
  ext x y; simp

/-- Factorized scalar pairing $\langle \alpha \otimes \beta, r \rangle$ of two linear functionals
with a $2$-tensor $r \in L \otimes_R L$. -/
def pairDualEval (α β : Module.Dual R L) : (L ⊗[R] L) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm β ∘ₗ α)

/-- Definitional unfolding of `PaperLib.LieAlgebra.pairDualEval` on pure tensors. -/
theorem pairDualEval_def (α β : Module.Dual R L) (x y : L) :
    pairDualEval α β (x ⊗ₜ[R] y) = α x * β y := by
  simp [pairDualEval]

/-- Evaluation of `PaperLib.LieAlgebra.pairDualEval` on a pure tensor $x \otimes y$. -/
@[simp, grind =]
theorem pairDualEval_tmul (α β : Module.Dual R L) (x y : L) :
    pairDualEval α β (x ⊗ₜ[R] y) = α x * β y :=
  pairDualEval_def α β x y

/-- Pairing $\alpha \otimes \beta$ with $r^{21}$ equals pairing $\beta \otimes \alpha$ with $r$. -/
theorem pairDualEval_rTensorSwap (α β : Module.Dual R L) (r : L ⊗[R] L) :
    pairDualEval α β (rTensorSwap R L r) = pairDualEval β α r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- Factorized scalar pairing $\langle \alpha \otimes \beta \otimes \gamma, \Omega \rangle$ of
three linear functionals with a $3$-tensor $\Omega \in L \otimes_R (L \otimes_R L)$. -/
def tripleDualEval (α β γ : Module.Dual R L) : (L ⊗[R] (L ⊗[R] L)) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm (pairDualEval β γ) ∘ₗ α)

/-- Definitional unfolding of `PaperLib.LieAlgebra.tripleDualEval` on pure $3$-tensors. -/
theorem tripleDualEval_def (α β γ : Module.Dual R L) (x y z : L) :
    tripleDualEval α β γ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = α x * (β y * γ z) := by
  simp [tripleDualEval]

/-- Evaluation of `PaperLib.LieAlgebra.tripleDualEval` on a pure $3$-tensor
$x \otimes (y \otimes z)$. -/
@[simp, grind =]
theorem tripleDualEval_tmul (α β γ : Module.Dual R L) (x y z : L) :
    tripleDualEval α β γ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = α x * (β y * γ z) :=
  tripleDualEval_def α β γ x y z

/-- A $2$-tensor $r \in L \otimes_R L$ is *skew-symmetric* if $r^{21} = -r$. -/
def IsSkewSymmRMatrix (r : L ⊗[R] L) : Prop :=
  rTensorSwap R L r = -r

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsSkewSymmRMatrix`. -/
theorem isSkewSymmRMatrix_def (r : L ⊗[R] L) :
    IsSkewSymmRMatrix r = (rTensorSwap R L r = -r) := by rfl

/-- Characterization of `PaperLib.LieAlgebra.IsSkewSymmRMatrix` via $r^{21} = -r$. -/
@[simp, grind =]
theorem isSkewSymmRMatrix_iff {r : L ⊗[R] L} :
    IsSkewSymmRMatrix r ↔ rTensorSwap R L r = -r := by rfl

/-- Equivalent sum-to-zero characterization $r + r^{21} = 0$ of skew-symmetry. -/
theorem isSkewSymmRMatrix_iff_add_swap_eq_zero {r : L ⊗[R] L} :
    IsSkewSymmRMatrix r ↔ r + rTensorSwap R L r = 0 := by
  rw [isSkewSymmRMatrix_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- The zero $2$-tensor is skew-symmetric. -/
theorem isSkewSymmRMatrix_zero : IsSkewSymmRMatrix (0 : L ⊗[R] L) := by
  simp [IsSkewSymmRMatrix]

/-- Negation preserves skew-symmetry of $2$-tensors. -/
theorem IsSkewSymmRMatrix.neg {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r) :
    IsSkewSymmRMatrix (-r) := by
  rw [isSkewSymmRMatrix_iff, map_neg, hr, neg_neg]

/-- Addition preserves skew-symmetry of $2$-tensors. -/
theorem IsSkewSymmRMatrix.add {r s : L ⊗[R] L}
    (hr : IsSkewSymmRMatrix r) (hs : IsSkewSymmRMatrix s) :
    IsSkewSymmRMatrix (r + s) := by
  rw [isSkewSymmRMatrix_iff, map_add, hr, hs, neg_add]

/-- Scalar multiplication preserves skew-symmetry of $2$-tensors. -/
theorem IsSkewSymmRMatrix.smul (c : R) {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r) :
    IsSkewSymmRMatrix (c • r) := by
  rw [isSkewSymmRMatrix_iff, map_smul, hr, smul_neg]

/-- Dual-pairing skew-symmetry $\langle \alpha \otimes \beta, r \rangle =
-\langle \beta \otimes \alpha, r \rangle$ for skew-symmetric $r$. -/
theorem IsSkewSymmRMatrix.pairDualEval_swap {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r)
    (α β : Module.Dual R L) :
    pairDualEval α β r = -pairDualEval β α r := by
  rw [← pairDualEval_rTensorSwap, hr, map_neg]

/-- Every antisymmetrized tensor $t - t^{21}$ is skew-symmetric. -/
theorem isSkewSymmRMatrix_sub_rTensorSwap (t : L ⊗[R] L) :
    IsSkewSymmRMatrix (t - rTensorSwap R L t) := by
  rw [isSkewSymmRMatrix_iff, map_sub, rTensorSwap_rTensorSwap, neg_sub]

/-- When $2$ is invertible in $R$, a tensor $r \in L \otimes_R L$ is skew-symmetric if and only if
it is of the form $t - t^{21}$ for some $t \in L \otimes_R L$. -/
theorem isSkewSymmRMatrix_iff_exists_sub_rTensorSwap [Invertible (2 : R)] (r : L ⊗[R] L) :
    IsSkewSymmRMatrix r ↔ ∃ t : L ⊗[R] L, r = t - rTensorSwap R L t := by
  refine ⟨fun hr ↦ ⟨(⅟(2 : R)) • r, ?_⟩, ?_⟩
  · rw [map_smul, hr, smul_neg, sub_neg_eq_add, ← add_smul, invOf_two_add_invOf_two, one_smul]
  · rintro ⟨t, rfl⟩
    exact isSkewSymmRMatrix_sub_rTensorSwap t

end SkewSymmetry

/-! ### 2. Intrinsic $3$-Tensor Classical Yang–Baxter Operator and Modified CYBE -/

section IntrinsicCYBE

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bilinear leg bracket $(r, s) \mapsto [r_{12}, s_{13}] \in L \otimes_R (L \otimes_R L)$, sending
$(a \otimes b, c \otimes d)$ to $[a, c] \otimes (b \otimes d)$. -/
def cybeBracket1213 : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] (L ⊗[R] (L ⊗[R] L)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun c d ↦ ⁅a, c⁆ ⊗ₜ[R] (b ⊗ₜ[R] d))
      (fun _ _ _ ↦ by simp [lie_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [lie_smul, TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ by ext; simp [add_lie, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext; simp [smul_lie, TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])

/-- Definitional unfolding of `PaperLib.LieAlgebra.cybeBracket1213` on pure tensors. -/
theorem cybeBracket1213_def (a b c d : L) :
    cybeBracket1213 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = ⁅a, c⁆ ⊗ₜ[R] (b ⊗ₜ[R] d) := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.cybeBracket1213` on pure tensors. -/
@[simp, grind =]
theorem cybeBracket1213_tmul (a b c d : L) :
    cybeBracket1213 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = ⁅a, c⁆ ⊗ₜ[R] (b ⊗ₜ[R] d) := by rfl

/-- Bilinear leg bracket $(r, s) \mapsto [r_{12}, s_{23}] \in L \otimes_R (L \otimes_R L)$, sending
$(a \otimes b, c \otimes d)$ to $a \otimes ([b, c] \otimes d)$. -/
def cybeBracket1223 : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] (L ⊗[R] (L ⊗[R] L)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun c d ↦ a ⊗ₜ[R] (⁅b, c⁆ ⊗ₜ[R] d))
      (fun _ _ _ ↦ by simp [lie_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [lie_smul, TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by ext; simp [add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext; simp [smul_lie, TensorProduct.smul_tmul])

/-- Definitional unfolding of `PaperLib.LieAlgebra.cybeBracket1223` on pure tensors. -/
theorem cybeBracket1223_def (a b c d : L) :
    cybeBracket1223 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (⁅b, c⁆ ⊗ₜ[R] d) := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.cybeBracket1223` on pure tensors. -/
@[simp, grind =]
theorem cybeBracket1223_tmul (a b c d : L) :
    cybeBracket1223 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (⁅b, c⁆ ⊗ₜ[R] d) := by rfl

/-- Bilinear leg bracket $(r, s) \mapsto [r_{13}, s_{23}] \in L \otimes_R (L \otimes_R L)$, sending
$(a \otimes b, c \otimes d)$ to $a \otimes (c \otimes [b, d])$. -/
def cybeBracket1323 : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] (L ⊗[R] (L ⊗[R] L)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun c d ↦ a ⊗ₜ[R] (c ⊗ₜ[R] ⁅b, d⁆))
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by rw [lie_add, TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [lie_smul, TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by ext; simp [add_lie, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext; simp [smul_lie, TensorProduct.tmul_smul])

/-- Definitional unfolding of `PaperLib.LieAlgebra.cybeBracket1323` on pure tensors. -/
theorem cybeBracket1323_def (a b c d : L) :
    cybeBracket1323 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] ⁅b, d⁆) := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.cybeBracket1323` on pure tensors. -/
@[simp, grind =]
theorem cybeBracket1323_tmul (a b c d : L) :
    cybeBracket1323 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] ⁅b, d⁆) := by rfl

/-- The intrinsic classical Yang–Baxter $3$-tensor
$\mathrm{CYBE}(r) = [r_{12}, r_{13}] + [r_{12}, r_{23}] + [r_{13}, r_{23}] \in
L \otimes_R (L \otimes_R L)$. -/
def cybeTensor (r : L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) :=
  cybeBracket1213 r r + cybeBracket1223 r r + cybeBracket1323 r r

/-- Definitional unfolding of `PaperLib.LieAlgebra.cybeTensor`. -/
theorem cybeTensor_def (r : L ⊗[R] L) :
    cybeTensor r = cybeBracket1213 r r + cybeBracket1223 r r + cybeBracket1323 r r := by rfl

/-- The classical Yang–Baxter $3$-tensor of $0$ vanishes. -/
@[simp, grind =]
theorem cybeTensor_zero : cybeTensor (0 : L ⊗[R] L) = 0 := by
  simp [cybeTensor]

/-- Quadratic homogeneity $\mathrm{CYBE}(c \cdot r) = c^2 \cdot \mathrm{CYBE}(r)$ of the CYBE
operator under scalar multiplication. -/
theorem cybeTensor_smul (c : R) (r : L ⊗[R] L) :
    cybeTensor (c • r) = (c * c) • cybeTensor r := by
  simp [cybeTensor, smul_add, mul_smul]

/-- Negating $r$ leaves `PaperLib.LieAlgebra.cybeTensor` unchanged. -/
@[simp, grind =]
theorem cybeTensor_neg (r : L ⊗[R] L) : cybeTensor (-r) = cybeTensor r := by
  simp [cybeTensor]

/-- Explicit expansion of `PaperLib.LieAlgebra.cybeTensor` on a sum $r + s$. -/
theorem cybeTensor_add (r s : L ⊗[R] L) :
    cybeTensor (r + s) =
      cybeTensor r + cybeTensor s +
        (cybeBracket1213 r s + cybeBracket1213 s r +
          cybeBracket1223 r s + cybeBracket1223 s r +
          cybeBracket1323 r s + cybeBracket1323 s r) := by
  simp only [cybeTensor, map_add, LinearMap.add_apply]
  abel

/-- Explicit expansion of `PaperLib.LieAlgebra.cybeTensor` on a pure tensor $a \otimes b$. -/
theorem cybeTensor_tmul (a b : L) :
    cybeTensor (a ⊗ₜ[R] b) = a ⊗ₜ[R] (⁅b, a⁆ ⊗ₜ[R] b) := by
  simp [cybeTensor]

private lemma bilin_tensor_eq {M : Type*} [AddCommGroup M] [Module R M]
    (B₁ B₂ : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] M)
    (h : ∀ a b c d : L, B₁ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = B₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d))
    (u v : L ⊗[R] L) : B₁ u v = B₂ u v := by
  have hEq : B₁ = B₂ := by ext a b c d; exact h a b c d
  rw [hEq]

/-- Functoriality of `PaperLib.LieAlgebra.cybeTensor` under a Lie algebra homomorphism
$\varphi : L \to L'$. -/
theorem map_cybeTensor {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (φ : L →ₗ⁅R⁆ L') (r : L ⊗[R] L) :
    TensorProduct.map φ.toLinearMap (TensorProduct.map φ.toLinearMap φ.toLinearMap) (cybeTensor r) =
      cybeTensor (TensorProduct.map φ.toLinearMap φ.toLinearMap r) := by
  let Φ₂ := TensorProduct.map φ.toLinearMap φ.toLinearMap
  let Φ₃ := TensorProduct.map φ.toLinearMap Φ₂
  have h12_13 : Φ₃ (cybeBracket1213 r r) = cybeBracket1213 (Φ₂ r) (Φ₂ r) :=
    bilin_tensor_eq (LinearMap.compr₂ cybeBracket1213 Φ₃)
      ((cybeBracket1213.comp Φ₂).compl₂ Φ₂) (fun a b c d ↦ by simp [Φ₂, Φ₃]) r r
  have h12_23 : Φ₃ (cybeBracket1223 r r) = cybeBracket1223 (Φ₂ r) (Φ₂ r) :=
    bilin_tensor_eq (LinearMap.compr₂ cybeBracket1223 Φ₃)
      ((cybeBracket1223.comp Φ₂).compl₂ Φ₂) (fun a b c d ↦ by simp [Φ₂, Φ₃]) r r
  have h13_23 : Φ₃ (cybeBracket1323 r r) = cybeBracket1323 (Φ₂ r) (Φ₂ r) :=
    bilin_tensor_eq (LinearMap.compr₂ cybeBracket1323 Φ₃)
      ((cybeBracket1323.comp Φ₂).compl₂ Φ₂) (fun a b c d ↦ by simp [Φ₂, Φ₃]) r r
  simp only [cybeTensor, map_add, h12_13, h12_23, h13_23, Φ₂, Φ₃]

/-- Evaluation of `tripleDualEval` against `cybeTensor r` via the three leg brackets. -/
theorem tripleDualEval_cybeTensor (α β γ : Module.Dual R L) (r : L ⊗[R] L) :
    tripleDualEval α β γ (cybeTensor r) =
      tripleDualEval α β γ (cybeBracket1213 r r) +
        tripleDualEval α β γ (cybeBracket1223 r r) +
        tripleDualEval α β γ (cybeBracket1323 r r) := by
  simp [cybeTensor, map_add]

/-- A $2$-tensor $r \in L \otimes_R L$ satisfies the *classical Yang–Baxter equation* (CYBE) if
$\mathrm{CYBE}(r) = 0$ in $L \otimes_R (L \otimes_R L)$. -/
def SatisfiesCYBE (r : L ⊗[R] L) : Prop :=
  cybeTensor r = 0

/-- Definitional unfolding of `PaperLib.LieAlgebra.SatisfiesCYBE`. -/
theorem satisfiesCYBE_def (r : L ⊗[R] L) :
    SatisfiesCYBE r = (cybeTensor r = 0) := by rfl

/-- Characterization of `PaperLib.LieAlgebra.SatisfiesCYBE` by vanishing of `cybeTensor`. -/
@[simp, grind =]
theorem satisfiesCYBE_iff {r : L ⊗[R] L} :
    SatisfiesCYBE r ↔ cybeTensor r = 0 := by rfl

/-- The zero $2$-tensor satisfies CYBE. -/
theorem satisfiesCYBE_zero : SatisfiesCYBE (0 : L ⊗[R] L) := by
  simp [SatisfiesCYBE]

/-- Any scalar multiple of a solution of CYBE is again a solution of CYBE. -/
theorem SatisfiesCYBE.smul (c : R) {r : L ⊗[R] L} (hr : SatisfiesCYBE r) :
    SatisfiesCYBE (c • r) := by
  rw [satisfiesCYBE_iff, cybeTensor_smul, hr, smul_zero]

/-- Negation preserves solutions of CYBE. -/
@[grind =]
theorem satisfiesCYBE_neg_iff {r : L ⊗[R] L} :
    SatisfiesCYBE (-r) ↔ SatisfiesCYBE r := by
  simp [SatisfiesCYBE]

/-- Over a field, scaling by a nonzero constant $c \neq 0$ preserves and reflects solutions of
CYBE. -/
theorem satisfiesCYBE_smul_iff {K M : Type*} [Field K] [LieRing M] [LieAlgebra K M]
    {c : K} (hc : c ≠ 0) (r : M ⊗[K] M) :
    SatisfiesCYBE (c • r) ↔ SatisfiesCYBE r := by
  rw [satisfiesCYBE_iff, satisfiesCYBE_iff, cybeTensor_smul, smul_eq_zero]
  simp [mul_ne_zero hc hc]

/-- Lie algebra homomorphisms push forward solutions of CYBE. -/
theorem SatisfiesCYBE.map_lieHom {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (φ : L →ₗ⁅R⁆ L') {r : L ⊗[R] L} (hr : SatisfiesCYBE r) :
    SatisfiesCYBE (TensorProduct.map φ.toLinearMap φ.toLinearMap r) := by
  rw [satisfiesCYBE_iff, ← map_cybeTensor φ r, hr, map_zero]

/-- On an abelian Lie algebra, every $2$-tensor satisfies CYBE. -/
theorem satisfiesCYBE_of_isLieAbelian [IsLieAbelian L] (r : L ⊗[R] L) :
    SatisfiesCYBE r := by
  have h₁ : cybeBracket1213 r r = 0 :=
    bilin_tensor_eq cybeBracket1213 0
      (fun a b c d ↦ by simp [LieModule.IsTrivial.trivial]) r r
  have h₂ : cybeBracket1223 r r = 0 :=
    bilin_tensor_eq cybeBracket1223 0
      (fun a b c d ↦ by simp [LieModule.IsTrivial.trivial]) r r
  have h₃ : cybeBracket1323 r r = 0 :=
    bilin_tensor_eq cybeBracket1323 0
      (fun a b c d ↦ by simp [LieModule.IsTrivial.trivial]) r r
  simp [SatisfiesCYBE, cybeTensor, h₁, h₂, h₃]

/-- A $2$-tensor $r \in L \otimes_R L$ satisfies the *modified classical Yang–Baxter equation* if
$\mathrm{CYBE}(r)$ is $\mathrm{ad}$-invariant under the diagonal Lie action on
$L \otimes_R (L \otimes_R L)$, i.e.
$[x \otimes 1 \otimes 1 + 1 \otimes x \otimes 1 + 1 \otimes 1 \otimes x, \mathrm{CYBE}(r)] = 0$
for all $x \in L$. -/
def SatisfiesModifiedCYBE (r : L ⊗[R] L) : Prop :=
  ∀ x : L, ⁅x, cybeTensor r⁆ = 0

/-- Definitional unfolding of `PaperLib.LieAlgebra.SatisfiesModifiedCYBE`. -/
theorem satisfiesModifiedCYBE_def (r : L ⊗[R] L) :
    SatisfiesModifiedCYBE r = ∀ x : L, ⁅x, cybeTensor r⁆ = 0 := by rfl

/-- Characterization of `PaperLib.LieAlgebra.SatisfiesModifiedCYBE` via vanishing diagonal Lie
action. -/
@[grind =]
theorem satisfiesModifiedCYBE_iff {r : L ⊗[R] L} :
    SatisfiesModifiedCYBE r ↔ ∀ x : L, ⁅x, cybeTensor r⁆ = 0 := by rfl

/-- Explicit diagonal $3$-leg formula for the Lie action on a pure $3$-tensor in
$L \otimes_R (L \otimes_R L)$. -/
theorem lie_triple_tmul (x a b c : L) :
    ⁅x, a ⊗ₜ[R] (b ⊗ₜ[R] c)⁆ =
      ⁅x, a⁆ ⊗ₜ[R] (b ⊗ₜ[R] c) + a ⊗ₜ[R] (⁅x, b⁆ ⊗ₜ[R] c) + a ⊗ₜ[R] (b ⊗ₜ[R] ⁅x, c⁆) := by
  rw [TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right,
    TensorProduct.tmul_add, add_assoc]

/-- Every solution of CYBE satisfies the modified CYBE. -/
theorem SatisfiesCYBE.satisfiesModifiedCYBE {r : L ⊗[R] L} (hr : SatisfiesCYBE r) :
    SatisfiesModifiedCYBE r := by
  intro x
  rw [satisfiesCYBE_iff.mp hr, lie_zero]

end IntrinsicCYBE

/-! ### 3. Universal Enveloping Algebra Formulation and PBW Faithfulness -/

section UniversalEnvelopingCYBE

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- First-and-second-leg embedding $r \mapsto r_{12} \in U(L) \otimes_R (U(L) \otimes_R U(L))$,
sending $a \otimes b$ to $\iota(a) \otimes (\iota(b) \otimes 1)$. -/
def ueaLeg12 : (L ⊗[R] L) →ₗ[R]
    UniversalEnvelopingAlgebra R L ⊗[R]
      (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦
      UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
        (UniversalEnvelopingAlgebra.ι R b ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L)))
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul])

/-- Definitional unfolding of `PaperLib.LieAlgebra.ueaLeg12` on pure tensors. -/
theorem ueaLeg12_def (a b : L) :
    ueaLeg12 (a ⊗ₜ[R] b) =
      UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
        (UniversalEnvelopingAlgebra.ι R b ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L)) := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.ueaLeg12` on pure tensors. -/
@[simp, grind =]
theorem ueaLeg12_tmul (a b : L) :
    ueaLeg12 (a ⊗ₜ[R] b) =
      UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
        (UniversalEnvelopingAlgebra.ι R b ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L)) := by rfl

/-- First-and-third-leg embedding $r \mapsto r_{13} \in U(L) \otimes_R (U(L) \otimes_R U(L))$,
sending $a \otimes b$ to $\iota(a) \otimes (1 \otimes \iota(b))$. -/
def ueaLeg13 : (L ⊗[R] L) →ₗ[R]
    UniversalEnvelopingAlgebra R L ⊗[R]
      (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦
      UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
        ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b))
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul])

/-- Definitional unfolding of `PaperLib.LieAlgebra.ueaLeg13` on pure tensors. -/
theorem ueaLeg13_def (a b : L) :
    ueaLeg13 (a ⊗ₜ[R] b) =
      UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
        ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b) := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.ueaLeg13` on pure tensors. -/
@[simp, grind =]
theorem ueaLeg13_tmul (a b : L) :
    ueaLeg13 (a ⊗ₜ[R] b) =
      UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
        ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b) := by rfl

/-- Second-and-third-leg embedding $r \mapsto r_{23} \in U(L) \otimes_R (U(L) \otimes_R U(L))$,
sending $a \otimes b$ to $1 \otimes (\iota(a) \otimes \iota(b))$. -/
def ueaLeg23 : (L ⊗[R] L) →ₗ[R]
    UniversalEnvelopingAlgebra R L ⊗[R]
      (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦
      (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        (UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b))
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul])
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul])

/-- Definitional unfolding of `PaperLib.LieAlgebra.ueaLeg23` on pure tensors. -/
theorem ueaLeg23_def (a b : L) :
    ueaLeg23 (a ⊗ₜ[R] b) =
      (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        (UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b) := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.ueaLeg23` on pure tensors. -/
@[simp, grind =]
theorem ueaLeg23_tmul (a b : L) :
    ueaLeg23 (a ⊗ₜ[R] b) =
      (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        (UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b) := by rfl

/-- The universal-enveloping-algebra classical Yang–Baxter commutator sum
$[r_{12}, r_{13}] + [r_{12}, r_{23}] + [r_{13}, r_{23}] \in
U(L) \otimes_R (U(L) \otimes_R U(L))$. -/
def ueaCYBETensor (r : L ⊗[R] L) :
    UniversalEnvelopingAlgebra R L ⊗[R]
      (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  (ueaLeg12 r * ueaLeg13 r - ueaLeg13 r * ueaLeg12 r) +
    (ueaLeg12 r * ueaLeg23 r - ueaLeg23 r * ueaLeg12 r) +
    (ueaLeg13 r * ueaLeg23 r - ueaLeg23 r * ueaLeg13 r)

/-- Definitional unfolding of `PaperLib.LieAlgebra.ueaCYBETensor`. -/
theorem ueaCYBETensor_def (r : L ⊗[R] L) :
    ueaCYBETensor r =
      (ueaLeg12 r * ueaLeg13 r - ueaLeg13 r * ueaLeg12 r) +
        (ueaLeg12 r * ueaLeg23 r - ueaLeg23 r * ueaLeg12 r) +
        (ueaLeg13 r * ueaLeg23 r - ueaLeg23 r * ueaLeg13 r) := by rfl

private lemma uea_iota_comm (x y : L) :
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
        UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x =
      UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ :=
  ((UniversalEnvelopingAlgebra.ι R).map_lie x y).symm

/-- Unconditional identity matching the enveloping-algebra commutator sum `ueaCYBETensor r` with
the canonical image $(\iota \otimes (\iota \otimes \iota))(\mathrm{CYBE}(r))$. -/
theorem ueaCYBETensor_eq_map_cybeTensor (r : L ⊗[R] L) :
    ueaCYBETensor r =
      TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
        (TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
          (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap)
        (cybeTensor r) := by
  let ιL : L →ₗ[R] UniversalEnvelopingAlgebra R L :=
    (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
  let Φ₃ := TensorProduct.map ιL (TensorProduct.map ιL ιL)
  let commBilin (f g : (L ⊗[R] L) →ₗ[R]
      UniversalEnvelopingAlgebra R L ⊗[R]
        (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L)) :
      (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R]
        UniversalEnvelopingAlgebra R L ⊗[R]
          (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
    (LinearMap.mul R _).compl₁₂ f g - ((LinearMap.mul R _).flip).compl₁₂ f g
  have h12_13 : ueaLeg12 r * ueaLeg13 r - ueaLeg13 r * ueaLeg12 r = Φ₃ (cybeBracket1213 r r) :=
    bilin_tensor_eq (commBilin ueaLeg12 ueaLeg13) (LinearMap.compr₂ cybeBracket1213 Φ₃)
      (fun a b c d ↦ by
        simp only [commBilin, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.flip_apply, LinearMap.compr₂_apply, ueaLeg12_tmul, ueaLeg13_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.sub_tmul,
          uea_iota_comm, cybeBracket1213_tmul, Φ₃, ιL, TensorProduct.map_tmul,
          LieHom.coe_toLinearMap]) r r
  have h12_23 : ueaLeg12 r * ueaLeg23 r - ueaLeg23 r * ueaLeg12 r = Φ₃ (cybeBracket1223 r r) :=
    bilin_tensor_eq (commBilin ueaLeg12 ueaLeg23) (LinearMap.compr₂ cybeBracket1223 Φ₃)
      (fun a b c d ↦ by
        simp only [commBilin, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.flip_apply, LinearMap.compr₂_apply, ueaLeg12_tmul, ueaLeg23_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.tmul_sub,
          ← TensorProduct.sub_tmul, uea_iota_comm, cybeBracket1223_tmul, Φ₃, ιL,
          TensorProduct.map_tmul, LieHom.coe_toLinearMap]) r r
  have h13_23 : ueaLeg13 r * ueaLeg23 r - ueaLeg23 r * ueaLeg13 r = Φ₃ (cybeBracket1323 r r) :=
    bilin_tensor_eq (commBilin ueaLeg13 ueaLeg23) (LinearMap.compr₂ cybeBracket1323 Φ₃)
      (fun a b c d ↦ by
        simp only [commBilin, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.flip_apply, LinearMap.compr₂_apply, ueaLeg13_tmul, ueaLeg23_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.tmul_sub,
          uea_iota_comm, cybeBracket1323_tmul, Φ₃, ιL, TensorProduct.map_tmul,
          LieHom.coe_toLinearMap]) r r
  simp only [ueaCYBETensor, cybeTensor, map_add, h12_13, h12_23, h13_23, Φ₃, ιL]

private lemma exists_linear_retraction_iota_of_basis {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι R L) :
    ∃ π : UniversalEnvelopingAlgebra R L →ₗ[R] L,
      π.comp (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap = LinearMap.id := by
  classical
  let g : (ι →₀ ℕ) → L := fun n ↦
    if h : ∃ i : ι, n = Finsupp.single i 1 then b h.choose else 0
  refine ⟨b.pbwBasis.constr R g, b.ext fun i ↦ ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap, LinearMap.id_apply]
  have h1 : UniversalEnvelopingAlgebra.ι R (b i) = b.pbwBasis (Finsupp.single i 1) := by
    simp
  rw [h1, Module.Basis.constr_basis]
  dsimp only [g]
  split_ifs with hex
  · rw [(Finsupp.single_left_inj one_ne_zero).mp hex.choose_spec.symm]
  · exact absurd ⟨i, rfl⟩ hex

/-- **Poincaré–Birkhoff–Witt linear retraction**: when $L$ is a free $R$-module, the canonical
map $\iota : L \to U(L)$ admits an $R$-linear left inverse $\pi : U(L) \to L$. -/
theorem exists_linear_retraction_iota [Module.Free R L] :
    ∃ π : UniversalEnvelopingAlgebra R L →ₗ[R] L,
      π.comp (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap = LinearMap.id :=
  @exists_linear_retraction_iota_of_basis R L _ _ _ (Module.Free.ChooseBasisIndex R L)
    (IsWellOrder.linearOrder WellOrderingRel) (Module.Free.chooseBasis R L)

/-- **Poincaré–Birkhoff–Witt injectivity**: when $L$ is a free $R$-module, the canonical Lie
algebra map $\iota : L \to U(L)$ is injective. -/
theorem iota_injective_of_free [Module.Free R L] :
    Function.Injective (UniversalEnvelopingAlgebra.ι R : L → UniversalEnvelopingAlgebra R L) := by
  obtain ⟨π, hπ⟩ := exists_linear_retraction_iota (R := R) (L := L)
  exact Function.LeftInverse.injective fun x ↦ LinearMap.congr_fun hπ x

/-- When $L$ is a free $R$-module, the triple enveloping-algebra map
$\iota \otimes (\iota \otimes \iota) : L \otimes_R (L \otimes_R L) \to
U(L) \otimes_R (U(L) \otimes_R U(L))$ is injective. -/
theorem triple_iota_map_injective_of_free [Module.Free R L] :
    Function.Injective
      (TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
        (TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
          (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap)) := by
  obtain ⟨π, hπ⟩ := exists_linear_retraction_iota (R := R) (L := L)
  have hcomp :
      (TensorProduct.map π (TensorProduct.map π π)).comp
          (TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
            (TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
              (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap)) =
        LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hπ, TensorProduct.map_id,
      TensorProduct.map_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z

/-- **Equivalence of Enveloping-Algebra and Lie-Tensor CYBE**: for any $R$-free Lie algebra $L$
(in particular, every Lie algebra over a field), the associative commutator sum
$[r_{12}, r_{13}] + [r_{12}, r_{23}] + [r_{13}, r_{23}]$ vanishes in
$U(L) \otimes_R (U(L) \otimes_R U(L))$ if and only if $r$ satisfies
`PaperLib.LieAlgebra.SatisfiesCYBE`. -/
theorem ueaCYBETensor_eq_zero_iff_satisfiesCYBE [Module.Free R L] (r : L ⊗[R] L) :
    ueaCYBETensor r = 0 ↔ SatisfiesCYBE r := by
  rw [ueaCYBETensor_eq_map_cybeTensor, satisfiesCYBE_iff]
  exact ⟨fun h ↦ triple_iota_map_injective_of_free (by simpa using h),
    fun h ↦ by rw [h, map_zero]⟩

end UniversalEnvelopingCYBE

/-! ### 4. Coboundary Lie Bialgebra Cobracket $\delta_r(x) = [x \otimes 1 + 1 \otimes x, r]$ -/

section Cobracket

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The $1$-coboundary linear map $\delta_r : L \to L \otimes_R L$ associated to a $2$-tensor
$r \in L \otimes_R L$, defined by $\delta_r(x) = [x \otimes 1 + 1 \otimes x, r]$ via the diagonal
adjoint Lie action on $L \otimes_R L$. -/
def rMatrixCobracket (r : L ⊗[R] L) : L →ₗ[R] (L ⊗[R] L) where
  toFun x := ⁅x, r⁆
  map_add' x y := add_lie x y r
  map_smul' c x := smul_lie c x r

/-- Definitional unfolding of `PaperLib.LieAlgebra.rMatrixCobracket`. -/
theorem rMatrixCobracket_def (r : L ⊗[R] L) (x : L) :
    rMatrixCobracket r x = ⁅x, r⁆ := by rfl

/-- Evaluation of `PaperLib.LieAlgebra.rMatrixCobracket` on $x \in L$. -/
@[simp, grind =]
theorem rMatrixCobracket_apply (r : L ⊗[R] L) (x : L) :
    rMatrixCobracket r x = ⁅x, r⁆ := by rfl

/-- Explicit action of `PaperLib.LieAlgebra.rMatrixCobracket` on a pure tensor $a \otimes b$. -/
theorem rMatrixCobracket_tmul (a b x : L) :
    rMatrixCobracket (a ⊗ₜ[R] b) x = ⁅x, a⁆ ⊗ₜ[R] b + a ⊗ₜ[R] ⁅x, b⁆ := by
  exact TensorProduct.LieModule.lie_tmul_right x a b

/-- **The $1$-cocycle derivation law** for $\delta_r(x) = [x, r]$:
$\delta_r([x, y]) = [x, \delta_r(y)] - [y, \delta_r(x)]$. -/
theorem rMatrixCobracket_lie (r : L ⊗[R] L) (x y : L) :
    rMatrixCobracket r ⁅x, y⁆ = ⁅x, rMatrixCobracket r y⁆ - ⁅y, rMatrixCobracket r x⁆ := by
  exact lie_lie x y r

/-- If $r \in L \otimes_R L$ is skew-symmetric, then $\delta_r(x)$ is skew-symmetric for every
$x \in L$. -/
theorem IsSkewSymmRMatrix.rMatrixCobracket {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r) (x : L) :
    IsSkewSymmRMatrix (rMatrixCobracket r x) := by
  have hswap : ∀ t : L ⊗[R] L, rTensorSwap R L ⁅x, t⁆ = ⁅x, rTensorSwap R L t⁆ := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [add_comm]
    | add t₁ t₂ ht₁ ht₂ => simp [lie_add, map_add, ht₁, ht₂]
  rw [isSkewSymmRMatrix_iff, rMatrixCobracket_apply, hswap, hr, lie_neg]

/-- Compatibility of `LieAlgebra.rMatrixCobracket` with the associative commutator
$[\iota(x) \otimes 1 + 1 \otimes \iota(x), (\iota \otimes \iota)(r)]$ in $U(L) \otimes_R U(L)$. -/
theorem uea_comm_rMatrix_eq_map_rMatrixCobracket (r : L ⊗[R] L) (x : L) :
    let u : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L :=
      UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x
    let ιL : L →ₗ[R] UniversalEnvelopingAlgebra R L :=
      (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
    let rU := TensorProduct.map ιL ιL r
    u * rU - rU * u = TensorProduct.map ιL ιL (rMatrixCobracket r x) := by
  dsimp only
  rw [rMatrixCobracket_apply]
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add]
    simp only [TensorProduct.map_tmul, LieHom.coe_toLinearMap, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    calc
      (UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R a) ⊗ₜ[R]
            UniversalEnvelopingAlgebra.ι R b +
          UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
            (UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R b) -
        ((UniversalEnvelopingAlgebra.ι R a * UniversalEnvelopingAlgebra.ι R x) ⊗ₜ[R]
            UniversalEnvelopingAlgebra.ι R b +
          UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
            (UniversalEnvelopingAlgebra.ι R b * UniversalEnvelopingAlgebra.ι R x))
        = (UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R a -
              UniversalEnvelopingAlgebra.ι R a * UniversalEnvelopingAlgebra.ι R x) ⊗ₜ[R]
            UniversalEnvelopingAlgebra.ι R b +
          UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R]
            (UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R b -
              UniversalEnvelopingAlgebra.ι R b * UniversalEnvelopingAlgebra.ι R x) := by
            rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
      _ = UniversalEnvelopingAlgebra.ι R ⁅x, a⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b +
            UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, b⁆ := by
            rw [uea_iota_comm, uea_iota_comm]
  | add r₁ r₂ hr₁ hr₂ =>
    simp only [map_add, lie_add, mul_add, add_mul, ← hr₁, ← hr₂]; abel

end Cobracket

/-! ### 5. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

open TauCeti.LieAlgebra

/-- On the $2$-dimensional non-abelian affine-line Lie algebra `AffineLine K` over any nontrivial
commutative ring $K$, $r^+ = e_1 \otimes e_2 - e_2 \otimes e_1$ is a nonzero skew-symmetric
solution of CYBE with nonzero cobracket, whereas $r^- = e_1 \otimes e_2$ is neither skew-symmetric
nor a solution of CYBE. -/
theorem exists_nontrivial_satisfiesCYBE_affineLine (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ rPos rNeg : AffineLine K ⊗[K] AffineLine K,
      rPos ≠ 0 ∧ IsSkewSymmRMatrix rPos ∧ SatisfiesCYBE rPos ∧ rMatrixCobracket rPos ≠ 0 ∧
      ¬ IsSkewSymmRMatrix rNeg ∧ ¬ SatisfiesCYBE rNeg := by
  let e₁ : AffineLine K := AffineLine.dilation K
  let e₂ : AffineLine K := AffineLine.translation K
  let α₁ : Module.Dual K (AffineLine K) := LinearMap.fst K K K
  let α₂ : Module.Dual K (AffineLine K) := LinearMap.snd K K K
  have h12 : ⁅e₁, e₂⁆ = e₂ := AffineLine.lie_dilation_translation
  have h21 : ⁅e₂, e₁⁆ = -e₂ := by rw [← lie_skew, h12]
  refine ⟨e₁ ⊗ₜ[K] e₂ - e₂ ⊗ₜ[K] e₁, e₁ ⊗ₜ[K] e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (pairDualEval α₁ α₂) h0
    simp [α₁, α₂, e₁, e₂] at hval
  · exact isSkewSymmRMatrix_sub_rTensorSwap (e₁ ⊗ₜ[K] e₂)
  · rw [satisfiesCYBE_iff]
    simp only [cybeTensor, map_sub, LinearMap.sub_apply, cybeBracket1213_tmul,
      cybeBracket1223_tmul, cybeBracket1323_tmul, lie_self, h12, h21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    module
  · intro h0
    have hval := congrArg (fun f ↦ pairDualEval α₁ α₂ (f e₁)) h0
    simp [α₁, α₂, e₁, e₂] at hval
  · intro hskew
    have hval := congrArg (pairDualEval α₁ α₂) hskew
    simp [α₁, α₂, e₁, e₂] at hval
  · intro hcybe
    have hval := congrArg (tripleDualEval α₁ α₂ α₂) hcybe
    simp [cybeTensor_tmul, h21, α₁, α₂, e₁, e₂] at hval

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- On the $3$-dimensional Heisenberg Lie algebra `TauCeti.heisenberg K` over any nontrivial
commutative ring $K$, $r = X \otimes Y - Y \otimes X$ is skew-symmetric and satisfies the modified
CYBE while failing the classical CYBE. -/
theorem exists_skewSymm_satisfiesModifiedCYBE_not_satisfiesCYBE_heisenberg
    (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ r : TauCeti.heisenberg K ⊗[K] TauCeti.heisenberg K,
      IsSkewSymmRMatrix r ∧ SatisfiesModifiedCYBE r ∧ ¬ SatisfiesCYBE r := by
  let X : TauCeti.heisenberg K := TauCeti.heisenbergX K
  let Y : TauCeti.heisenberg K := TauCeti.heisenbergY K
  let Z : TauCeti.heisenberg K := TauCeti.heisenbergZ K
  let r : TauCeti.heisenberg K ⊗[K] TauCeti.heisenberg K := X ⊗ₜ[K] Y - Y ⊗ₜ[K] X
  have hXY : ⁅X, Y⁆ = Z := TauCeti.lie_heisenbergX_heisenbergY
  have hYX : ⁅Y, X⁆ = -Z := TauCeti.lie_heisenbergY_heisenbergX
  have hcybe : cybeTensor r =
      -(Z ⊗ₜ[K] (Y ⊗ₜ[K] X)) + Z ⊗ₜ[K] (X ⊗ₜ[K] Y) -
        X ⊗ₜ[K] (Z ⊗ₜ[K] Y) + Y ⊗ₜ[K] (Z ⊗ₜ[K] X) +
        X ⊗ₜ[K] (Y ⊗ₜ[K] Z) - Y ⊗ₜ[K] (X ⊗ₜ[K] Z) := by
    simp only [r, cybeTensor, map_sub, LinearMap.sub_apply, cybeBracket1213_tmul,
      cybeBracket1223_tmul, cybeBracket1323_tmul, lie_self, hXY, hYX,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    module
  refine ⟨r, isSkewSymmRMatrix_sub_rTensorSwap (X ⊗ₜ[K] Y), ?_, ?_⟩
  · rw [satisfiesModifiedCYBE_iff]
    intro A
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A, hcybe]
    simp only [add_lie, smul_lie, lie_add, lie_sub, lie_neg, lie_triple_tmul, X, Y, Z,
      lie_self, TauCeti.lie_heisenbergX_heisenbergY, TauCeti.lie_heisenbergY_heisenbergX,
      TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  · intro h0
    let φX : Module.Dual K (TauCeti.heisenberg K) :=
      { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) K) 0 1,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let φY : Module.Dual K (TauCeti.heisenberg K) :=
      { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) K) 1 2,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let φZ : Module.Dual K (TauCeti.heisenberg K) :=
      { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) K) 0 2,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hval := congrArg (tripleDualEval φX φY φZ) (h0.symm.trans hcybe)
    simp only [map_sub, map_add, map_neg, map_zero, tripleDualEval_tmul] at hval
    change (0 : K) =
      -((Z : Matrix (Fin 3) (Fin 3) K) 0 1 *
            ((Y : Matrix (Fin 3) (Fin 3) K) 1 2 * (X : Matrix (Fin 3) (Fin 3) K) 0 2)) +
          (Z : Matrix (Fin 3) (Fin 3) K) 0 1 *
            ((X : Matrix (Fin 3) (Fin 3) K) 1 2 * (Y : Matrix (Fin 3) (Fin 3) K) 0 2) -
          (X : Matrix (Fin 3) (Fin 3) K) 0 1 *
            ((Z : Matrix (Fin 3) (Fin 3) K) 1 2 * (Y : Matrix (Fin 3) (Fin 3) K) 0 2) +
          (Y : Matrix (Fin 3) (Fin 3) K) 0 1 *
            ((Z : Matrix (Fin 3) (Fin 3) K) 1 2 * (X : Matrix (Fin 3) (Fin 3) K) 0 2) +
          (X : Matrix (Fin 3) (Fin 3) K) 0 1 *
            ((Y : Matrix (Fin 3) (Fin 3) K) 1 2 * (Z : Matrix (Fin 3) (Fin 3) K) 0 2) -
          (Y : Matrix (Fin 3) (Fin 3) K) 0 1 *
            ((X : Matrix (Fin 3) (Fin 3) K) 1 2 * (Z : Matrix (Fin 3) (Fin 3) K) 0 2) at hval
    simp [X, Y, Z] at hval

end NontrivialWitnesses

end LieAlgebra

end PaperLib
