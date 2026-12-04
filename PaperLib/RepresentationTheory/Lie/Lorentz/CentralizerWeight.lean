module

public import PaperLib.RepresentationTheory.Lie.Lorentz.Sl2Spinor
public import Mathlib.Algebra.Polynomial.Eval.SMul

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Centralizer Structure, $\mathfrak{sl}_2$-Weight Shearing, and Conjugacy Rigidity

This module develops the $\mathrm{ad}(\mathfrak{sl}_2)$-module decomposition of
$\mathfrak{so}(d + 2, 1; R)$ and its algebraic consequences for unipotent shearing and rigidity:

1. **Adjoint $\mathfrak{sl}_2$-invariant splitting $\mathfrak{so}(d + 2, 1; R) =
   \mathfrak{sl}_2 \oplus V^\perp$**: for $n = d + 2 \ge 2$, the orthogonal complement
   $V^\perp$ decomposes explicitly as $d$ copies of the $3$-dimensional adjoint weight-$2$
   $\mathfrak{sl}_2$-module (spanned for each $i \in \mathrm{Fin}\,d$ by
   $v_0^{(i)} = X_+(e_i)$, $v_1^{(i)} = 2\,\iota_{\mathfrak{m}}(E_{d, i} - E_{i, d})$,
   $v_2^{(i)} = X_-(e_i)$, satisfying $U \cdot v_k = (k + 1) v_{k+1}$ and
   $Y_n \cdot v_k = (1 - k) v_k$) plus the trivial $\mathfrak{sl}_2$-module
   $\mathfrak{so}(d; R)$.
2. **Centralizer decomposition $C_{\mathfrak{g}}(U) = R U \oplus V^\perp_C$**: explicit
   identification of $C_{\mathfrak{g}}(U)$ as $\mathfrak{so}(d; R) \oplus \mathfrak{g}_{-1}$
   and group-level centralizer identities: $\exp(C_{\mathfrak{g}}(U))$ commutes with
   $u^s = \exp(s U)$ and $\exp(v U + w) = u^v \exp(w)$ for $w \in V^\perp_C$.
3. **Lie endomorphism rigidity on $\mathfrak{sl}_2$**:
   any Lie algebra endomorphism $d\Phi$ of $\mathfrak{so}(d + 2, 1; R)$ fixing $U$ and
   satisfying $d\Phi(\tilde{U}) - \tilde{U} \in C_{\mathfrak{g}}(U)$ fixes $Y_n$, $\tilde{U}$,
   and hence every element of $\mathfrak{sl}_2$.
4. **$\mathfrak{sl}_2(\mathbb{R})$ weight-basis polynomial shearing**:
   - The `Prop` predicate `PaperLib.LieAlgebra.IsSl2WeightBasis` on a family
     `v : Fin (ς + 1) → V`, expressing $U \cdot v_k = (k + 1) v_{k+1}$ (with $U \cdot v_\varsigma
     = 0$) and $Y \cdot v_k = \frac{\varsigma - 2 k}{2} v_k$.
   - Exact polynomial shearing formula
     $\exp(s\,\mathrm{ad}\,U)\bigl(\sum_{k=0}^{\varsigma} b_k v_k\bigr) =
     \sum_{m=0}^{\varsigma} \bigl(\sum_{k=0}^{m} b_k \binom{m}{k} s^{m - k}\bigr) v_m$
     and geodesic scaling
     $\exp(\omega\,\mathrm{ad}\,Y)\bigl(\sum_{k=0}^{\varsigma} b_k v_k\bigr) =
     \sum_{k=0}^{\varsigma} b_k e^{(\varsigma - 2 k) \omega / 2} v_k$.
   - Concrete instantiation of `PaperLib.LieAlgebra.IsSl2WeightBasis` on every weight-$2$ summand
     ($i \in \mathrm{Fin}\,d$) and every weight-$0$ summand ($\mathfrak{so}(d; \mathbb{R})$) inside
     $V^\perp \le \mathfrak{so}(d + 2, 1; \mathbb{R})$.

## Main definitions

- `PaperLib.LieAlgebra.lorentzSoExtend`, `PaperLib.LieAlgebra.lorentzTrivialSoEmbed`: embedding
  of $\mathfrak{so}(d; R)$ into $\mathfrak{so}(d + 2, 1; R)$ commuting with $\mathfrak{sl}_2$.
- `PaperLib.LieAlgebra.lorentzWeightTwoVec0`, `PaperLib.LieAlgebra.lorentzWeightTwoVec1`,
  `PaperLib.LieAlgebra.lorentzWeightTwoVec2`, `PaperLib.LieAlgebra.lorentzWeightTwoFamily`:
  explicit weight-$2$ basis vectors inside $V^\perp$.
- `PaperLib.LieAlgebra.lorentzSl2Complement`, `PaperLib.LieAlgebra.lorentzSl2ComplementEquiv`:
  the $\mathrm{ad}(\mathfrak{sl}_2)$-invariant complement $V^\perp \le \mathfrak{so}(d + 2, 1; R)$
  and explicit linear equivalence $\mathfrak{so}(d + 2, 1; R) \simeq_R \mathfrak{sl}_2(R) \times
  (\mathfrak{so}(d; R) \times (R^d)^3)$.
- `PaperLib.LieAlgebra.lorentzCentralizerU`, `PaperLib.LieAlgebra.lorentzComplementCentralizerU`:
  $C_{\mathfrak{g}}(U)$ and $V^\perp_C = V^\perp \cap C_{\mathfrak{g}}(U)$, with explicit
  parametrization `PaperLib.LieAlgebra.lorentzCentralizerParam` by
  $\mathfrak{so}(d; R) \times R^{d+1}$.
- `PaperLib.LieAlgebra.IsSl2WeightBasis`: algebraic `Prop` predicate for an
  $\mathfrak{sl}_2(\mathbb{R})$ weight chain $v_0, \dots, v_\varsigma$ under $(U, Y)$ (without
  requiring linear independence).

## Main results

- `PaperLib.LieAlgebra.isCompl_lorentzSl2_complement`: direct-sum complementarity `IsCompl` for
  $\mathfrak{sl}_2 \oplus V^\perp$ inside $\mathfrak{so}(d + 2, 1; R)$.
- `PaperLib.LieAlgebra.mem_lorentzCentralizerU_iff_exists`,
  `PaperLib.LieAlgebra.exists_unique_decomp_lorentzCentralizerU`: characterization of
  $C_{\mathfrak{g}}(U)$ and direct-sum splitting $C_{\mathfrak{g}}(U) = R U \oplus V^\perp_C$.
- `PaperLib.LieAlgebra.exp_add_eq_lorentzHorocycle_mul_exp`,
  `PaperLib.LieAlgebra.lorentzExp_comm_horocycle_of_mem_centralizer`,
  `PaperLib.LieAlgebra.lorentzCentralizer_exp_orbit_eq_horocycle_mul_exp`: group-level
  commutation and factorization $\exp(t U + w) = u^t \exp(w)$ for $w \in C_{\mathfrak{g}}(U)$
  (and along orbits for $w \in V^\perp_C$).
- `PaperLib.LieAlgebra.map_lorentzCartanGen_of_sub_mem_centralizer`,
  `PaperLib.LieAlgebra.map_lorentzNilpotentUTilde_of_sub_mem_centralizer`,
  `PaperLib.LieAlgebra.map_eq_self_of_mem_lorentzSl2Subalgebra`:
  Lie endomorphism rigidity on $\mathfrak{sl}_2$.
- `PaperLib.LieAlgebra.exp_smul_linearComb_of_isSl2WeightBasis`,
  `PaperLib.LieAlgebra.exp_smul_geodesic_of_isSl2WeightBasis`: exact binomial shearing polynomial
  expansion and geodesic diagonal scaling.
- `PaperLib.LieAlgebra.isSl2WeightBasis_lorentzWeightTwo`,
  `PaperLib.LieAlgebra.isSl2WeightBasis_lorentzWeightZero`: concrete weight-chain instantiations
  on $V^\perp \le \mathfrak{so}(d + 2, 1; \mathbb{R})$.

## References

- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, 2002. ISBN: 9780817642594.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 222, Springer, Cham, 2015. DOI: 10.1007/978-3-319-13467-3.
-/

public section

open Matrix NormedSpace

namespace PaperLib.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Adjoint $\mathfrak{sl}_2$-invariant complement $V^\perp$ and centralizer
$C_{\mathfrak{g}}(U)$ -/

section ComplementAndCentralizer

variable (d : ℕ) (R : Type*) [CommRing R]

private lemma so_coe_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LieAlgebra.Orthogonal.so (Fin m) R) (x y : Fin m) :
    ((∑ i ∈ s, f i : LieAlgebra.Orthogonal.so (Fin m) R) : Matrix (Fin m) (Fin m) R) x y =
      ∑ i ∈ s, (f i : Matrix (Fin m) (Fin m) R) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubmonoid.coe_add, Matrix.add_apply, ih]

private lemma lorentzLieAlgebra_coe_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → lorentzLieAlgebra n R) (x y : Fin n ⊕ Unit) :
    ((∑ i ∈ s, f i : lorentzLieAlgebra n R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) x y =
      ∑ i ∈ s, (f i : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubmonoid.coe_add, Matrix.add_apply, ih]

/-- Block-diagonal extension $\mathfrak{so}(d; R) \hookrightarrow \mathfrak{so}(d + 1; R)$ into
the first $d$ coordinates. -/
def lorentzSoExtend :
    LieAlgebra.Orthogonal.so (Fin d) R →ₗ⁅R⁆ LieAlgebra.Orthogonal.so (Fin (d + 1)) R where
  toFun A :=
    ⟨Matrix.of fun i j ↦
      if hi : i.1 < d then
        if hj : j.1 < d then (A : Matrix (Fin d) (Fin d) R) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0, by
      rw [LieAlgebra.Orthogonal.mem_so]
      have hA := (LieAlgebra.Orthogonal.mem_so (Fin d) R A).mp A.2
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
      · simp only [hi, hj, ↓reduceDIte]
        exact congrFun (congrFun hA ⟨i.1, hi⟩) ⟨j.1, hj⟩
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]⟩
  map_add' A B := by
    ext i j; by_cases hi : i.1 < d <;> by_cases hj : j.1 < d <;> simp [hi, hj]
  map_smul' r A := by
    ext i j; by_cases hi : i.1 < d <;> by_cases hj : j.1 < d <;> simp [hi, hj]
  map_lie' {A B} := by
    ext i j
    change (Matrix.of _ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) i j =
      ((Matrix.of _ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) *
        (Matrix.of _ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) -
       (Matrix.of _ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) *
        (Matrix.of _ : Matrix (Fin (d + 1)) (Fin (d + 1)) R)) i j
    by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
    · simp only [Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_self_iff_false,
        mul_zero, add_zero]
      rfl
    · simp [Matrix.mul_apply, hi, hj]
    · simp [Matrix.mul_apply, hi, hj]
    · simp [Matrix.mul_apply, hi, hj]

/-- Embedding $\mathfrak{so}(d; R) \hookrightarrow \mathfrak{so}(d + 2, 1; R)$ into the first $d$
spatial coordinates, commuting with the entire $\mathfrak{sl}_2$-triple $\{U, Y_n, \tilde{U}\}$. -/
def lorentzTrivialSoEmbed :
    LieAlgebra.Orthogonal.so (Fin d) R →ₗ⁅R⁆ lorentzLieAlgebra (d + 2) R :=
  (lorentzCompactMEmbed (d + 1) R).comp (lorentzSoExtend d R)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzTrivialSoEmbed`. -/
theorem lorentzTrivialSoEmbed_def (A : LieAlgebra.Orthogonal.so (Fin d) R) :
    lorentzTrivialSoEmbed d R A = lorentzCompactMEmbed (d + 1) R (lorentzSoExtend d R A) := by
  rw [lorentzTrivialSoEmbed]; rfl

/-- Every element of $\mathfrak{so}(d; R) \hookrightarrow \mathfrak{so}(d + 2, 1; R)$ commutes
with $Y_n$. -/
theorem lie_lorentzCartanGen_trivialSo (A : LieAlgebra.Orthogonal.so (Fin d) R) :
    ⁅lorentzCartanGen (d + 1) R, lorentzTrivialSoEmbed d R A⁆ = 0 :=
  lie_lorentzCartanGen_compactM (d + 1) R _

/-- Every element of $\mathfrak{so}(d; R) \hookrightarrow \mathfrak{so}(d + 2, 1; R)$ commutes
with $U$. -/
theorem lie_lorentzNilpotentU_trivialSo (A : LieAlgebra.Orthogonal.so (Fin d) R) :
    ⁅lorentzNilpotentU d R, lorentzTrivialSoEmbed d R A⁆ = 0 := by
  rw [← lie_skew, lorentzNilpotentU_def, lorentzTrivialSoEmbed_def,
    lie_lorentzCompactMEmbed_negRoot, neg_eq_zero]
  convert map_zero (lorentzNegRootMap (d + 1) R) using 2
  funext i
  simp [lorentzSoExtend, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.val_last]

/-- Every element of $\mathfrak{so}(d; R) \hookrightarrow \mathfrak{so}(d + 2, 1; R)$ commutes
with $\tilde{U}$. -/
theorem lie_lorentzNilpotentUTilde_trivialSo (A : LieAlgebra.Orthogonal.so (Fin d) R) :
    ⁅lorentzNilpotentUTilde d R, lorentzTrivialSoEmbed d R A⁆ = 0 := by
  rw [← lie_skew, lorentzNilpotentUTilde_def, lorentzTrivialSoEmbed_def,
    lie_lorentzCompactMEmbed_posRoot, neg_eq_zero]
  convert map_zero (lorentzPosRootMap (d + 1) R) using 2
  funext i
  simp [lorentzSoExtend, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.val_last]

/-- Weight-$2$ basis vector $v_0^{(i)} = X_+(e_i) \in \mathfrak{g}_1$ (for $i \in
\mathrm{Fin}\,d$): initial vector of the $\mathrm{ad}(U)$-chain, with highest $Y_n$-eigenvalue
$[Y_n, v_0^{(i)}] = +v_0^{(i)}$. -/
noncomputable def lorentzWeightTwoVec0 (i : Fin d) : lorentzLieAlgebra (d + 2) R :=
  lorentzPosRootMap (d + 1) R (Pi.single i.castSucc 1)

/-- Weight-$2$ basis vector $v_1^{(i)} = 2 \iota_{\mathfrak{m}}(E_{d, i} - E_{i, d}) \in
\mathfrak{m}$ (for $i \in \mathrm{Fin}\,d$): middle vector in the $\mathrm{ad}(U)$-chain with
$[U, v_0^{(i)}] = v_1^{(i)}$ and $[Y_n, v_1^{(i)}] = 0$. -/
noncomputable def lorentzWeightTwoVec1 (i : Fin d) : lorentzLieAlgebra (d + 2) R :=
  (2 : R) • lorentzCompactMEmbed (d + 1) R
    ⟨Matrix.single (Fin.last d) i.castSucc (1 : R) - Matrix.single i.castSucc (Fin.last d) (1 : R),
      by
        rw [LieAlgebra.Orthogonal.mem_so]
        simp only [Matrix.transpose_sub, Matrix.transpose_single, neg_sub]⟩

/-- Weight-$2$ basis vector $v_2^{(i)} = X_-(e_i) \in \mathfrak{g}_{-1}$ (for $i \in
\mathrm{Fin}\,d$): terminal vector of the $\mathrm{ad}(U)$-chain, with lowest $Y_n$-eigenvalue
$[Y_n, v_2^{(i)}] = -v_2^{(i)}$, satisfying $[U, v_1^{(i)}] = 2 v_2^{(i)}$ and
$[U, v_2^{(i)}] = 0$. -/
noncomputable def lorentzWeightTwoVec2 (i : Fin d) : lorentzLieAlgebra (d + 2) R :=
  lorentzNegRootMap (d + 1) R (Pi.single i.castSucc 1)

theorem lorentzWeightTwoVec0_def (i : Fin d) :
    lorentzWeightTwoVec0 d R i = lorentzPosRootMap (d + 1) R (Pi.single i.castSucc 1) := by
  rw [lorentzWeightTwoVec0]

theorem lorentzWeightTwoVec2_def (i : Fin d) :
    lorentzWeightTwoVec2 d R i = lorentzNegRootMap (d + 1) R (Pi.single i.castSucc 1) := by
  rw [lorentzWeightTwoVec2]

/-- Weight-$2$ $\mathrm{ad}(U)$-chain step $[U, v_0^{(i)}] = v_1^{(i)}$. -/
theorem lie_lorentzNilpotentU_weightTwoVec0 (i : Fin d) :
    ⁅lorentzNilpotentU d R, lorentzWeightTwoVec0 d R i⁆ = lorentzWeightTwoVec1 d R i := by
  rw [lorentzNilpotentU_def, lorentzWeightTwoVec0_def, lie_lorentzNegRootMap_lorentzPosRootMap]
  have hdot : ∑ k : Fin (d + 1),
      (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) k *
        (Pi.single i.castSucc (1 : R) : Fin (d + 1) → R) k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = Fin.last d
    · subst hk; simp [(Fin.castSucc_ne_last i).symm]
    · simp [Pi.single_apply, hk]
  rw [hdot, mul_zero, zero_smul, zero_add, lorentzWeightTwoVec1, ← map_smul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, SetLike.val_smul, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.single, Pi.single_apply, smul_eq_mul]
  by_cases ha1 : a = Fin.last d <;> by_cases ha2 : a = i.castSucc <;>
    by_cases hb1 : b = Fin.last d <;> by_cases hb2 : b = i.castSucc <;>
    simp [ha1, ha2, hb1, hb2, eq_comm]

/-- Weight-$2$ $\mathrm{ad}(U)$-chain step $[U, v_1^{(i)}] = 2 v_2^{(i)}$. -/
theorem lie_lorentzNilpotentU_weightTwoVec1 (i : Fin d) :
    ⁅lorentzNilpotentU d R, lorentzWeightTwoVec1 d R i⁆ =
      (2 : R) • lorentzWeightTwoVec2 d R i := by
  rw [lorentzWeightTwoVec1, lie_smul, ← lie_skew, lorentzNilpotentU_def,
    lie_lorentzCompactMEmbed_negRoot, lorentzWeightTwoVec2_def, ← map_neg]
  congr 2
  funext a
  by_cases ha : a = i.castSucc
  · subst ha
    simp [Function.swap, Matrix.single, Fin.castSucc_ne_last i]
  · simp [Function.swap, Matrix.single, ha, Ne.symm ha]

/-- Terminal annihilation along the weight-$2$ $\mathrm{ad}(U)$-chain: $[U, v_2^{(i)}] = 0$
(where $v_2^{(i)}$ has lowest $Y_n$-eigenvalue $-1$). -/
theorem lie_lorentzNilpotentU_weightTwoVec2 (i : Fin d) :
    ⁅lorentzNilpotentU d R, lorentzWeightTwoVec2 d R i⁆ = 0 := by
  rw [lorentzNilpotentU_def, lorentzWeightTwoVec2_def, lie_lorentzNegRootMap]

/-- Cartan eigenvalues on the weight-$2$ basis: $[Y_n, v_0^{(i)}] = v_0^{(i)}$,
$[Y_n, v_1^{(i)}] = 0$, $[Y_n, v_2^{(i)}] = -v_2^{(i)}$. -/
theorem lie_lorentzCartanGen_weightTwoVec0 (i : Fin d) :
    ⁅lorentzCartanGen (d + 1) R, lorentzWeightTwoVec0 d R i⁆ = lorentzWeightTwoVec0 d R i :=
  lie_lorentzCartanGen_posRoot (d + 1) R _

theorem lie_lorentzCartanGen_weightTwoVec1 (i : Fin d) :
    ⁅lorentzCartanGen (d + 1) R, lorentzWeightTwoVec1 d R i⁆ = 0 := by
  rw [lorentzWeightTwoVec1, lie_smul, lie_lorentzCartanGen_compactM, smul_zero]

theorem lie_lorentzCartanGen_weightTwoVec2 (i : Fin d) :
    ⁅lorentzCartanGen (d + 1) R, lorentzWeightTwoVec2 d R i⁆ = -lorentzWeightTwoVec2 d R i :=
  lie_lorentzCartanGen_negRoot (d + 1) R _

/-- The centralizer $C_{\mathfrak{g}}(U) = \{X \in \mathfrak{so}(d + 2, 1; R) \mid [U, X] = 0\}$. -/
def lorentzCentralizerU : LieSubalgebra R (lorentzLieAlgebra (d + 2) R) where
  carrier := {X | ⁅lorentzNilpotentU d R, X⁆ = 0}
  add_mem' {X Y} hX hY := by
    change ⁅lorentzNilpotentU d R, X + Y⁆ = 0
    rw [lie_add, hX, hY, add_zero]
  zero_mem' := by simp
  smul_mem' r {X} hX := by
    change ⁅lorentzNilpotentU d R, r • X⁆ = 0
    rw [lie_smul, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change ⁅lorentzNilpotentU d R, ⁅X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCentralizerU`. -/
theorem lorentzCentralizerU_def :
    (lorentzCentralizerU d R : Set (lorentzLieAlgebra (d + 2) R)) =
      {X | ⁅lorentzNilpotentU d R, X⁆ = 0} := by
  rw [lorentzCentralizerU]; rfl

@[simp, grind =]
theorem mem_lorentzCentralizerU_iff (X : lorentzLieAlgebra (d + 2) R) :
    X ∈ lorentzCentralizerU d R ↔ ⁅lorentzNilpotentU d R, X⁆ = 0 :=
  Iff.rfl

/-- Explicit parametrization of the centralizer $C_{\mathfrak{g}}(U)$ by
$\mathfrak{so}(d; R) \times R^{d+1}$ via $(A, u) \mapsto \iota_{\mathrm{triv}}(A) + X_-(u)$. -/
noncomputable def lorentzCentralizerParam :
    (LieAlgebra.Orthogonal.so (Fin d) R × (Fin (d + 1) → R)) →ₗ[R]
      lorentzLieAlgebra (d + 2) R where
  toFun p := lorentzTrivialSoEmbed d R p.1 + lorentzNegRootMap (d + 1) R p.2
  map_add' p q := by simp [map_add]; abel
  map_smul' r p := by simp [map_smul]

/-- Every element in the image of `lorentzCentralizerParam` commutes with $U$. -/
theorem lorentzCentralizerParam_mem (p : LieAlgebra.Orthogonal.so (Fin d) R × (Fin (d + 1) → R)) :
    lorentzCentralizerParam d R p ∈ lorentzCentralizerU d R := by
  rw [mem_lorentzCentralizerU_iff, lorentzCentralizerParam, LinearMap.coe_mk, AddHom.coe_mk,
    lie_add, lie_lorentzNilpotentU_trivialSo, lorentzNilpotentU_def, lie_lorentzNegRootMap,
    add_zero]

/-- Exact characterization of $C_{\mathfrak{g}}(U)$: when `2` is invertible,
$X \in C_{\mathfrak{g}}(U)$ if and only if $X = \iota_{\mathrm{triv}}(A) + X_-(u)$ for some
$A \in \mathfrak{so}(d; R)$ and $u \in R^{d+1}$. -/
theorem mem_lorentzCentralizerU_iff_exists [Invertible (2 : R)]
    (X : lorentzLieAlgebra (d + 2) R) :
    X ∈ lorentzCentralizerU d R ↔
      ∃ (A : LieAlgebra.Orthogonal.so (Fin d) R) (u : Fin (d + 1) → R),
        X = lorentzTrivialSoEmbed d R A + lorentzNegRootMap (d + 1) R u := by
  constructor
  · intro hX
    rw [mem_lorentzCentralizerU_iff] at hX
    rw [← (lorentzRootEquiv (d + 1) R).symm_apply_apply X] at hX ⊢
    rcases hq : lorentzRootEquiv (d + 1) R X with ⟨u, M, c, v⟩
    rw [hq] at hX
    rw [lorentzRootEquiv_symm_apply] at hX ⊢
    dsimp only at hX ⊢
    simp only [lie_add, lie_smul] at hX
    have hneg0 : ⁅lorentzNilpotentU d R, lorentzNegRootMap (d + 1) R u⁆ = 0 := by
      simpa [lorentzNilpotentU_def] using lie_lorentzNegRootMap (d + 1) R _ u
    have hM_br : ⁅lorentzNilpotentU d R, lorentzCompactMEmbed (d + 1) R M⁆ =
        lorentzNegRootMap (d + 1) R (-Matrix.mulVec M.1 (Pi.single (Fin.last d) 1)) := by
      rw [← lie_skew, lorentzNilpotentU_def, lie_lorentzCompactMEmbed_negRoot, map_neg]
    have hY_br : ⁅lorentzNilpotentU d R, lorentzCartanGen (d + 1) R⁆ =
        lorentzNilpotentU d R := by
      rw [← lie_skew, lie_lorentzCartanGen_lorentzNilpotentU, neg_neg]
    have hv_br := lie_lorentzNegRootMap_lorentzPosRootMap (d + 1) R (Pi.single (Fin.last d) 1) v
    rw [hneg0, zero_add, hM_br, hY_br, lorentzNilpotentU_def, hv_br] at hX
    -- Apply `lorentzRootEquiv` to `hX = 0` to extract the 4 root-space components!
    let Mv : LieAlgebra.Orthogonal.so (Fin (d + 1)) R :=
      ⟨Matrix.of fun a b ↦ (2 : R) *
        ((Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) a * v b -
         v a * (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) b), by
        rw [LieAlgebra.Orthogonal.mem_so]; ext a b; simp [Matrix.of_apply]; ring⟩
    let q0 : (Fin (d + 1) → R) × LieAlgebra.Orthogonal.so (Fin (d + 1)) R × R ×
        (Fin (d + 1) → R) :=
      (-Matrix.mulVec M.1 (Pi.single (Fin.last d) 1) + c • Pi.single (Fin.last d) 1,
       Mv,
       -(2 : R) * ∑ i : Fin (d + 1),
         (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) i * v i,
       0)
    have hroot : q0 = 0 := by
      rw [← (lorentzRootEquiv (d + 1) R).apply_symm_apply q0, lorentzRootEquiv_symm_apply]
      have hsum0 : lorentzNegRootMap (d + 1) R q0.1 + lorentzCompactMEmbed (d + 1) R q0.2.1 +
          q0.2.2.1 • lorentzCartanGen (d + 1) R + lorentzPosRootMap (d + 1) R q0.2.2.2 = 0 := by
        dsimp only [q0, Mv]
        rw [map_add, map_smul, map_zero, add_zero, ← hX]
        abel
      rw [hsum0, map_zero]
    have hcomp_neg : -Matrix.mulVec M.1 (Pi.single (Fin.last d) 1) +
        c • Pi.single (Fin.last d) 1 = 0 := congrArg Prod.fst hroot
    have hcomp_M : Mv = 0 := congrArg (fun q ↦ q.2.1) hroot
    have hcomp_a : -(2 : R) * ∑ i : Fin (d + 1),
        (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) i * v i = 0 :=
      congrArg (fun q ↦ q.2.2.1) hroot
    -- Extract `v = 0` from `hcomp_a` and `hcomp_M`.
    have hv_zero : v = 0 := by
      funext a
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · have hsum : ∑ k : Fin (d + 1),
            (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) k * v k = v (Fin.last d) := by
          simp [Pi.single_apply]
        rw [hsum] at hcomp_a
        have := congrArg (fun r ↦ -(⅟(2 : R)) * r) hcomp_a
        simpa [← mul_assoc] using this
      · have hMval := congrFun (congrFun (congrArg Subtype.val hcomp_M) (Fin.last d)) i.castSucc
        simp only [Mv, Matrix.of_apply, Pi.single_eq_same, one_mul, Pi.single_eq_of_ne
          (Fin.castSucc_ne_last i), mul_zero, sub_zero, ZeroMemClass.coe_zero,
          Matrix.zero_apply] at hMval
        have := congrArg (fun r ↦ ⅟(2 : R) * r) hMval
        simpa [← mul_assoc] using this
    -- Extract `c = 0` and last column of `M` is `0` from `hcomp_neg`.
    have hM_diag : M.1 (Fin.last d) (Fin.last d) = 0 := by
      have hM := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R M).mp M.2
      have hdd := congrFun (congrFun hM (Fin.last d)) (Fin.last d)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdd
      have h2 : (2 : R) * M.1 (Fin.last d) (Fin.last d) = 0 := by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hdd
      have := congrArg (fun r ↦ ⅟(2 : R) * r) h2
      simpa [← mul_assoc] using this
    have hc_zero : c = 0 := by
      have hlast := congrFun hcomp_neg (Fin.last d)
      simpa [hM_diag] using hlast
    have hM_col : ∀ a : Fin (d + 1), M.1 a (Fin.last d) = 0 := fun a ↦ by
      have ha := congrFun hcomp_neg a
      simpa [hc_zero] using ha
    have hM_row : ∀ b : Fin (d + 1), M.1 (Fin.last d) b = 0 := fun b ↦ by
      have hM := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R M).mp M.2
      have hbd := congrFun (congrFun hM b) (Fin.last d)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hbd
      rw [hbd, hM_col b, neg_zero]
    let A : LieAlgebra.Orthogonal.so (Fin d) R :=
      ⟨Matrix.of fun a b ↦ M.1 a.castSucc b.castSucc, by
        rw [LieAlgebra.Orthogonal.mem_so]
        have hM := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R M).mp M.2
        ext a b
        exact congrFun (congrFun hM a.castSucc) b.castSucc⟩
    refine ⟨A, u, ?_⟩
    rw [hv_zero, map_zero, add_zero, hc_zero, zero_smul, add_zero,
      add_comm (lorentzNegRootMap (d + 1) R u)]
    congr 1
    rw [lorentzTrivialSoEmbed_def]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [lorentzSoExtend, hM_diag]
    · simp [lorentzSoExtend, hM_row b.castSucc]
    · simp [lorentzSoExtend, hM_col a.castSucc]
    · simp [lorentzSoExtend, A]
  · rintro ⟨A, u, rfl⟩
    exact lorentzCentralizerParam_mem d R (A, u)

/-- The $\mathrm{ad}(\mathfrak{sl}_2)$-invariant complement $V^\perp \le
\mathfrak{so}(d + 2, 1; R)$, parametrized by $\mathfrak{so}(d; R) \times (R^d)^3$ (the trivial
$\mathfrak{so}(d)$ summand plus $d$ weight-$2$ $\mathfrak{sl}_2$-triples). -/
noncomputable def lorentzSl2ComplementParam :
    (LieAlgebra.Orthogonal.so (Fin d) R × (Fin d → R) × (Fin d → R) × (Fin d → R)) →ₗ[R]
      lorentzLieAlgebra (d + 2) R where
  toFun q :=
    lorentzTrivialSoEmbed d R q.1 +
      ∑ i : Fin d, (q.2.1 i • lorentzWeightTwoVec0 d R i +
        q.2.2.1 i • lorentzWeightTwoVec1 d R i +
        q.2.2.2 i • lorentzWeightTwoVec2 d R i)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_smul]
    have hsum : ∀ i : Fin d,
        ((p.2.1 i • lorentzWeightTwoVec0 d R i + q.2.1 i • lorentzWeightTwoVec0 d R i) +
          (p.2.2.1 i • lorentzWeightTwoVec1 d R i + q.2.2.1 i • lorentzWeightTwoVec1 d R i) +
          (p.2.2.2 i • lorentzWeightTwoVec2 d R i + q.2.2.2 i • lorentzWeightTwoVec2 d R i)) =
        (p.2.1 i • lorentzWeightTwoVec0 d R i + p.2.2.1 i • lorentzWeightTwoVec1 d R i +
          p.2.2.2 i • lorentzWeightTwoVec2 d R i) +
        (q.2.1 i • lorentzWeightTwoVec0 d R i + q.2.2.1 i • lorentzWeightTwoVec1 d R i +
          q.2.2.2 i • lorentzWeightTwoVec2 d R i) := fun _ ↦ by abel
    simp_rw [hsum, Finset.sum_add_distrib]
    abel
  map_smul' r q := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul]

/-- The $\mathrm{ad}(\mathfrak{sl}_2)$-invariant subspace
$V^\perp \le \mathfrak{so}(d + 2, 1; R)$. -/
noncomputable def lorentzSl2Complement : Submodule R (lorentzLieAlgebra (d + 2) R) :=
  LinearMap.range (lorentzSl2ComplementParam d R)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzSl2Complement`. -/
theorem lorentzSl2Complement_def :
    lorentzSl2Complement d R = LinearMap.range (lorentzSl2ComplementParam d R) := by
  rw [lorentzSl2Complement]

/-- The complement centralizer $V^\perp_C = V^\perp \cap C_{\mathfrak{g}}(U)$. -/
noncomputable def lorentzComplementCentralizerU : Submodule R (lorentzLieAlgebra (d + 2) R) :=
  lorentzSl2Complement d R ⊓ (lorentzCentralizerU d R).toSubmodule

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzComplementCentralizerU`. -/
theorem lorentzComplementCentralizerU_def :
    lorentzComplementCentralizerU d R =
      lorentzSl2Complement d R ⊓ (lorentzCentralizerU d R).toSubmodule := by
  rw [lorentzComplementCentralizerU]

@[simp, grind =]
theorem mem_lorentzComplementCentralizerU_iff (X : lorentzLieAlgebra (d + 2) R) :
    X ∈ lorentzComplementCentralizerU d R ↔
      X ∈ lorentzSl2Complement d R ∧ X ∈ lorentzCentralizerU d R :=
  Iff.rfl

/-- Every element of $V^\perp_C$ commutes with $U$. -/
theorem lie_lorentzNilpotentU_of_mem_complementCentralizerU {w : lorentzLieAlgebra (d + 2) R}
    (hw : w ∈ lorentzComplementCentralizerU d R) :
    ⁅lorentzNilpotentU d R, w⁆ = 0 :=
  (mem_lorentzCentralizerU_iff d R w).mp hw.2

/-- Direct-sum splitting $C_{\mathfrak{g}}(U) = R U \oplus V^\perp_C$: every
$X \in C_{\mathfrak{g}}(U)$ decomposes uniquely as $t U + w$ with $w \in V^\perp_C$ (when `2` is
invertible). -/
theorem exists_unique_decomp_lorentzCentralizerU [Invertible (2 : R)]
    {X : lorentzLieAlgebra (d + 2) R} (hX : X ∈ lorentzCentralizerU d R) :
    ∃! p : R × lorentzComplementCentralizerU d R,
      X = p.1 • lorentzNilpotentU d R + p.2.1 := by
  obtain ⟨A, u, rfl⟩ := (mem_lorentzCentralizerU_iff_exists d R X).mp hX
  let t : R := u (Fin.last d)
  let w : lorentzLieAlgebra (d + 2) R :=
    lorentzTrivialSoEmbed d R A +
      ∑ i : Fin d, u i.castSucc • lorentzWeightTwoVec2 d R i
  have hw_comp : w ∈ lorentzSl2Complement d R := by
    refine ⟨(A, 0, 0, fun i ↦ u i.castSucc), ?_⟩
    dsimp only [lorentzSl2ComplementParam, LinearMap.coe_mk, AddHom.coe_mk, w]
    simp only [Pi.zero_apply, zero_smul, zero_add]
  have hw_cent : w ∈ lorentzCentralizerU d R := by
    rw [mem_lorentzCentralizerU_iff]
    simp only [w, lie_add, lie_lorentzNilpotentU_trivialSo, zero_add, lie_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [lie_smul, lie_lorentzNilpotentU_weightTwoVec2, smul_zero]
  have hsum : lorentzTrivialSoEmbed d R A + lorentzNegRootMap (d + 1) R u =
      t • lorentzNilpotentU d R + w := by
    have hu : u = t • Pi.single (Fin.last d) (1 : R) +
        ∑ i : Fin d, u i.castSucc • Pi.single i.castSucc (1 : R) := by
      funext a
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp [t, Finset.sum_apply, (Fin.castSucc_ne_last _).symm]
      · simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_ne_last]
    have hneg_eq : lorentzNegRootMap (d + 1) R u =
        t • lorentzNilpotentU d R +
          ∑ i : Fin d, u i.castSucc • lorentzWeightTwoVec2 d R i := by
      conv_lhs => rw [hu]
      rw [map_add, map_smul, map_sum, ← lorentzNilpotentU_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, lorentzWeightTwoVec2_def]
    rw [hneg_eq]
    dsimp only [w]
    abel
  refine ⟨(t, ⟨w, hw_comp, hw_cent⟩), hsum, ?_⟩
  rintro ⟨t', ⟨w', hw'_comp, hw'_cent⟩⟩ hEq
  -- Compare the `((Fin.last d).castSucc, inr ())` entry (which vanishes on `V^⊥`!)
  have hU_entry : (lorentzNilpotentU d R).1
      (Sum.inl (Fin.last d).castSucc) (Sum.inr ()) = 1 := by
    simp [lorentzNilpotentU_def]
  have hw_entry : ∀ Z ∈ lorentzSl2Complement d R,
      Z.1 (Sum.inl (Fin.last d).castSucc) (Sum.inr ()) = 0 := by
    rintro Z ⟨⟨B, f0, f1, f2⟩, rfl⟩
    change (lorentzTrivialSoEmbed d R B +
      ∑ i : Fin d, (f0 i • lorentzWeightTwoVec0 d R i + f1 i • lorentzWeightTwoVec1 d R i +
        f2 i • lorentzWeightTwoVec2 d R i)).1
      (Sum.inl (Fin.last d).castSucc) (Sum.inr ()) = 0
    have htriv : (lorentzTrivialSoEmbed d R B).1
        (Sum.inl (Fin.last d).castSucc) (Sum.inr ()) = 0 := rfl
    have hsum0 : (∑ i : Fin d, (f0 i • lorentzWeightTwoVec0 d R i +
        f1 i • lorentzWeightTwoVec1 d R i + f2 i • lorentzWeightTwoVec2 d R i)).1
        (Sum.inl (Fin.last d).castSucc) (Sum.inr ()) = 0 := by
      rw [lorentzLieAlgebra_coe_sum R]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [lorentzWeightTwoVec0_def, lorentzWeightTwoVec1, lorentzWeightTwoVec2_def,
        (Fin.castSucc_ne_last i).symm]
    rw [AddSubmonoid.coe_add, Matrix.add_apply, htriv, hsum0, add_zero]
  dsimp only at hEq
  have hdiff : (t - t') • lorentzNilpotentU d R = w' - w := by
    have := hsum.symm.trans hEq
    exact eq_sub_of_add_eq (by
      calc (t - t') • lorentzNilpotentU d R + w
          = (t • lorentzNilpotentU d R + w) - t' • lorentzNilpotentU d R := by
            rw [sub_smul]; abel
        _ = (t' • lorentzNilpotentU d R + w') - t' • lorentzNilpotentU d R := by
            rw [this]
        _ = w' := by abel)
  have hval := congrFun (congrFun (congrArg Subtype.val hdiff)
    (Sum.inl (Fin.last d).castSucc)) (Sum.inr ())
  have hww' : (w' - w : lorentzLieAlgebra (d + 2) R) ∈ lorentzSl2Complement d R :=
    Submodule.sub_mem _ hw'_comp hw_comp
  rw [SetLike.val_smul, Matrix.smul_apply, hU_entry, smul_eq_mul, mul_one,
    hw_entry _ hww'] at hval
  have ht : t' = t := (sub_eq_zero.mp hval).symm
  subst ht
  have hw_eq : w' = w := by
    have := hsum.symm.trans hEq
    exact (add_left_cancel this).symm
  exact Prod.ext rfl (Subtype.ext hw_eq)

/-- Projection from the restricted root-space parameters onto
$\mathfrak{sl}_2(R) \times (\mathfrak{so}(d; R) \times (R^d)^3)$. -/
noncomputable def lorentzSl2ComplementFwdAux [Invertible (2 : R)]
    (q : (Fin (d + 1) → R) × LieAlgebra.Orthogonal.so (Fin (d + 1)) R ×
      R × (Fin (d + 1) → R)) :
    LieAlgebra.SpecialLinear.sl (Fin 2) R ×
      (LieAlgebra.Orthogonal.so (Fin d) R × (Fin d → R) × (Fin d → R) × (Fin d → R)) :=
  (⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ⅟(2 : R) * q.2.2.1
      | 0, 1 => q.2.2.2 (Fin.last d)
      | 1, 0 => q.1 (Fin.last d)
      | 1, 1 => -(⅟(2 : R) * q.2.2.1), by
      change Matrix.traceLinearMap (Fin 2) R R _ = 0
      simp [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two]⟩,
   ⟨Matrix.of fun a b ↦ (q.2.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) a.castSucc b.castSucc, by
      rw [LieAlgebra.Orthogonal.mem_so]
      have hM := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R q.2.1).mp q.2.1.2
      ext a b; exact congrFun (congrFun hM a.castSucc) b.castSucc⟩,
   fun i ↦ q.2.2.2 i.castSucc,
   fun i ↦ ⅟(2 : R) * (q.2.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (Fin.last d) i.castSucc,
   fun i ↦ q.1 i.castSucc)

/-- Forward projection $\mathfrak{so}(d + 2, 1; R) \to \mathfrak{sl}_2(R) \times
(\mathfrak{so}(d; R) \times (R^d)^3)$. -/
noncomputable def lorentzSl2ComplementFwd [Invertible (2 : R)]
    (X : lorentzLieAlgebra (d + 2) R) :
    LieAlgebra.SpecialLinear.sl (Fin 2) R ×
      (LieAlgebra.Orthogonal.so (Fin d) R × (Fin d → R) × (Fin d → R) × (Fin d → R)) :=
  lorentzSl2ComplementFwdAux d R (lorentzRootEquiv (d + 1) R X)

theorem lorentzSl2Complement_right_inv [Invertible (2 : R)]
    (X : lorentzLieAlgebra (d + 2) R) :
    ((sl2ToLorentzLieHom d R).toLinearMap.coprod (lorentzSl2ComplementParam d R))
      (lorentzSl2ComplementFwd d R X) = X := by
  rw [LinearMap.coprod_apply]
  change sl2ToLorentzLieHom d R (lorentzSl2ComplementFwd d R X).1 +
    lorentzSl2ComplementParam d R (lorentzSl2ComplementFwd d R X).2 = X
  conv_rhs => rw [← (lorentzRootEquiv (d + 1) R).symm_apply_apply X]
  unfold lorentzSl2ComplementFwd
  rcases lorentzRootEquiv (d + 1) R X with ⟨u, M, c, v⟩
  unfold lorentzSl2ComplementFwdAux
  rw [sl2ToLorentzLieHom_def, lorentzRootEquiv_symm_apply]
  dsimp only [lorentzSl2ComplementParam, LinearMap.coe_mk, AddHom.coe_mk]
  have h2c : (2 : R) * (⅟(2 : R) * c) = c := by rw [← mul_assoc, mul_invOf_self, one_mul]
  have hu_eq : lorentzNegRootMap (d + 1) R u =
      u (Fin.last d) • lorentzNilpotentU d R +
        ∑ i : Fin d, u i.castSucc • lorentzWeightTwoVec2 d R i := by
    have hu : u = u (Fin.last d) • Pi.single (Fin.last d) (1 : R) +
        ∑ i : Fin d, u i.castSucc • Pi.single i.castSucc (1 : R) := by
      funext a
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp [Finset.sum_apply, (Fin.castSucc_ne_last _).symm]
      · simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_ne_last]
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_sum, ← lorentzNilpotentU_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, lorentzWeightTwoVec2_def]
  have hv_eq : lorentzPosRootMap (d + 1) R v =
      v (Fin.last d) • lorentzNilpotentUTilde d R +
        ∑ i : Fin d, v i.castSucc • lorentzWeightTwoVec0 d R i := by
    have hv : v = v (Fin.last d) • Pi.single (Fin.last d) (1 : R) +
        ∑ i : Fin d, v i.castSucc • Pi.single i.castSucc (1 : R) := by
      funext a
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp [Finset.sum_apply, (Fin.castSucc_ne_last _).symm]
      · simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_ne_last]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_sum, ← lorentzNilpotentUTilde_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, lorentzWeightTwoVec0_def]
  have hM_eq : lorentzCompactMEmbed (d + 1) R M =
      lorentzTrivialSoEmbed d R
        ⟨Matrix.of fun a b ↦ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) a.castSucc b.castSucc, by
          rw [LieAlgebra.Orthogonal.mem_so]
          have hM := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R M).mp M.2
          ext a b; exact congrFun (congrFun hM a.castSucc) b.castSucc⟩ +
        ∑ i : Fin d,
          (⅟(2 : R) * (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (Fin.last d) i.castSucc) •
            lorentzWeightTwoVec1 d R i := by
    simp only [lorentzWeightTwoVec1, smul_smul,
      show ∀ r : R, ⅟(2 : R) * r * 2 = r from fun r ↦ by
        rw [mul_comm (⅟(2 : R) * r), ← mul_assoc, mul_invOf_self, one_mul],
      ← map_smul, ← map_sum, lorentzTrivialSoEmbed_def, ← map_add]
    congr 1
    have hM := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R M).mp M.2
    ext x y
    rw [AddSubmonoid.coe_add, Matrix.add_apply, so_coe_sum R]
    refine Fin.lastCases ?_ (fun a ↦ ?_) x <;> refine Fin.lastCases ?_ (fun b ↦ ?_) y
    · have hdd := congrFun (congrFun hM (Fin.last d)) (Fin.last d)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdd
      have h2 : (2 : R) * M.1 (Fin.last d) (Fin.last d) = 0 := by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hdd
      have h0 : (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (Fin.last d) (Fin.last d) = 0 := by
        have := congrArg (fun r ↦ ⅟(2 : R) * r) h2
        simpa [← mul_assoc] using this
      simp [lorentzSoExtend, h0, Matrix.single, Fin.castSucc_ne_last]
    · simp [lorentzSoExtend, Matrix.single, Fin.castSucc_ne_last, Finset.sum_ite_eq']
    · simp only [lorentzSoExtend, LieHom.coe_mk, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt,
        Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_add, SetLike.val_smul,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.single, Fin.castSucc_ne_last, and_true,
        smul_eq_mul]
      have had := congrFun (congrFun hM (Fin.last d)) a.castSucc
      simpa [Matrix.transpose_apply, Matrix.neg_apply, (Fin.castSucc_ne_last _).symm,
        Finset.sum_ite_eq'] using had
    · simp [lorentzSoExtend, Matrix.single, (Fin.castSucc_ne_last _).symm]
  simp only [Matrix.of_apply, h2c, hu_eq, hv_eq, hM_eq, Finset.sum_add_distrib]
  abel

theorem lorentzSl2Complement_left_inv [Invertible (2 : R)]
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R ×
      (LieAlgebra.Orthogonal.so (Fin d) R × (Fin d → R) × (Fin d → R) × (Fin d → R))) :
    lorentzSl2ComplementFwd d R
      (((sl2ToLorentzLieHom d R).toLinearMap.coprod (lorentzSl2ComplementParam d R)) p) = p := by
  rw [LinearMap.coprod_apply]
  rcases p with ⟨S, A, f0, f1, f2⟩
  have htr : S.1 0 0 + S.1 1 1 = 0 := by
    have hker : Matrix.traceLinearMap (Fin 2) R R S.1 = 0 := S.2
    simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using hker
  have hS11 : S.1 1 1 = -S.1 0 0 := eq_neg_of_add_eq_zero_right htr
  let E₁ : Fin d → LieAlgebra.Orthogonal.so (Fin (d + 1)) R := fun i ↦
    ⟨Matrix.single (Fin.last d) i.castSucc (1 : R) -
      Matrix.single i.castSucc (Fin.last d) (1 : R), by
      rw [LieAlgebra.Orthogonal.mem_so]
      simp only [Matrix.transpose_sub, Matrix.transpose_single, neg_sub]⟩
  have hsymm :
      (lorentzRootEquiv (d + 1) R).symm
        (S.1 1 0 • Pi.single (Fin.last d) 1 + ∑ i : Fin d, f2 i • Pi.single i.castSucc 1,
         lorentzSoExtend d R A + ∑ i : Fin d, ((2 : R) * f1 i) • E₁ i,
         (2 : R) * S.1 0 0,
         S.1 0 1 • Pi.single (Fin.last d) 1 + ∑ i : Fin d, f0 i • Pi.single i.castSucc 1) =
      (sl2ToLorentzLieHom d R).toLinearMap S +
        lorentzSl2ComplementParam d R (A, f0, f1, f2) := by
    change (lorentzRootEquiv (d + 1) R).symm _ =
      sl2ToLorentzLieHom d R S + lorentzSl2ComplementParam d R (A, f0, f1, f2)
    rw [lorentzRootEquiv_symm_apply, sl2ToLorentzLieHom_def]
    dsimp only [lorentzSl2ComplementParam, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_add, map_smul, map_sum, ← lorentzNilpotentU_def,
      ← lorentzNilpotentUTilde_def, lorentzWeightTwoVec0_def, lorentzWeightTwoVec1,
      lorentzWeightTwoVec2_def, lorentzTrivialSoEmbed_def,
      Finset.sum_add_distrib, smul_smul, mul_comm (2 : R)]
    dsimp only [E₁]
    abel
  have hq : lorentzRootEquiv (d + 1) R
      ((sl2ToLorentzLieHom d R).toLinearMap S +
        lorentzSl2ComplementParam d R (A, f0, f1, f2)) =
      (S.1 1 0 • Pi.single (Fin.last d) 1 + ∑ i : Fin d, f2 i • Pi.single i.castSucc 1,
       lorentzSoExtend d R A + ∑ i : Fin d, ((2 : R) * f1 i) • E₁ i,
       (2 : R) * S.1 0 0,
       S.1 0 1 • Pi.single (Fin.last d) 1 + ∑ i : Fin d, f0 i • Pi.single i.castSucc 1) := by
    rw [← hsymm, LinearEquiv.apply_symm_apply]
  unfold lorentzSl2ComplementFwd
  rw [hq]
  unfold lorentzSl2ComplementFwdAux
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [← mul_assoc]
    · simp [Finset.sum_apply, (Fin.castSucc_ne_last _).symm]
    · simp [Finset.sum_apply, (Fin.castSucc_ne_last _).symm]
    · simp [← mul_assoc, hS11]
  · ext a b
    dsimp only
    rw [Matrix.of_apply, AddSubmonoid.coe_add, Matrix.add_apply, so_coe_sum R]
    have hE : ∑ i : Fin d, (((2 : R) * f1 i) • E₁ i).1 a.castSucc b.castSucc = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [E₁, Matrix.single, (Fin.castSucc_ne_last _).symm]
    rw [hE, add_zero]
    simp [lorentzSoExtend]
  · funext i
    simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_ne_last]
  · funext i
    dsimp only
    rw [AddSubmonoid.coe_add, Matrix.add_apply, so_coe_sum R]
    have hM0 : (lorentzSoExtend d R A : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
        (Fin.last d) i.castSucc = 0 := by
      simp [lorentzSoExtend]
    have hE : ∑ j : Fin d, (((2 : R) * f1 j) • E₁ j).1 (Fin.last d) i.castSucc =
        (2 : R) * f1 i := by
      simp [E₁, Matrix.single, Fin.castSucc_ne_last, Finset.sum_ite_eq']
    rw [hM0, zero_add, hE, ← mul_assoc, invOf_mul_self, one_mul]
  · funext i
    simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_ne_last]

/-- Direct-sum equivalence $\mathfrak{so}(d + 2, 1; R) \simeq_R \mathfrak{sl}_2(R) \times
(\mathfrak{so}(d; R) \times (R^d)^3)$ when `2` is invertible. -/
noncomputable def lorentzSl2ComplementEquiv [Invertible (2 : R)] :
    lorentzLieAlgebra (d + 2) R ≃ₗ[R]
      LieAlgebra.SpecialLinear.sl (Fin 2) R ×
        (LieAlgebra.Orthogonal.so (Fin d) R × (Fin d → R) × (Fin d → R) × (Fin d → R)) :=
  (LinearEquiv.ofBijective
    ((sl2ToLorentzLieHom d R).toLinearMap.coprod (lorentzSl2ComplementParam d R))
    ⟨Function.LeftInverse.injective (lorentzSl2Complement_left_inv d R),
     Function.RightInverse.surjective (lorentzSl2Complement_right_inv d R)⟩).symm

@[simp, grind =]
theorem lorentzSl2ComplementEquiv_symm_apply [Invertible (2 : R)]
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R ×
      (LieAlgebra.Orthogonal.so (Fin d) R × (Fin d → R) × (Fin d → R) × (Fin d → R))) :
    (lorentzSl2ComplementEquiv d R).symm p =
      sl2ToLorentzLieHom d R p.1 + lorentzSl2ComplementParam d R p.2 := by
  rw [lorentzSl2ComplementEquiv]; rfl

/-- Direct-sum complementarity `IsCompl` for $\mathfrak{sl}_2 \oplus V^\perp$ inside
$\mathfrak{so}(d + 2, 1; R)$ when `2` is invertible. -/
theorem isCompl_lorentzSl2_complement [Invertible (2 : R)] :
    IsCompl (lorentzSl2Subalgebra d R).toSubmodule (lorentzSl2Complement d R) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro X ⟨h1, h2⟩
    obtain ⟨S, rfl⟩ := (LieHom.mem_range (sl2ToLorentzLieHom d R) X).mp h1
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp h2
    have heq : (lorentzSl2ComplementEquiv d R).symm (S, 0) =
        (lorentzSl2ComplementEquiv d R).symm (0, q) := by
      simp [lorentzSl2ComplementEquiv_symm_apply, hq]
    have hS0 : S = 0 := congrArg Prod.fst ((lorentzSl2ComplementEquiv d R).symm.injective heq)
    rw [hS0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [Submodule.mem_sup]
    let p := lorentzSl2ComplementEquiv d R X
    refine ⟨sl2ToLorentzLieHom d R p.1, (LieHom.mem_range _ _).mpr ⟨p.1, rfl⟩,
      lorentzSl2ComplementParam d R p.2, LinearMap.mem_range_self _ _, ?_⟩
    have h := (lorentzSl2ComplementEquiv d R).symm_apply_apply X
    rwa [lorentzSl2ComplementEquiv_symm_apply] at h

/-- Group-level centralizer factorization: if $w \in C_{\mathfrak{g}}(U)$, then
$\exp(t U + w) = u^t \exp(w)$ in $\mathrm{SO}(d + 2, 1; \mathbb{R})$. -/
theorem exp_add_eq_lorentzHorocycle_mul_exp {w : lorentzLieAlgebra (d + 2) ℝ}
    (hw : w ∈ lorentzCentralizerU d ℝ) (t : ℝ) :
    lorentzExp (t • lorentzNilpotentU d ℝ + w) = lorentzHorocycleFlow d t * lorentzExp w := by
  open scoped Matrix.Norms.Operator in
  have hcomm : Commute (t • (lorentzNilpotentU d ℝ).1) w.1 := by
    have hbr : (lorentzNilpotentU d ℝ).1 * w.1 - w.1 * (lorentzNilpotentU d ℝ).1 = 0 :=
      congrArg Subtype.val ((mem_lorentzCentralizerU_iff d ℝ w).mp hw)
    exact Commute.smul_left (sub_eq_zero.mp hbr) t
  open scoped Matrix.Norms.Operator in
  · apply Subtype.ext
    apply Subtype.ext
    change NormedSpace.exp (t • (lorentzNilpotentU d ℝ).1 + w.1) =
      NormedSpace.exp (t • (lorentzNilpotentU d ℝ).1) * NormedSpace.exp w.1
    exact Matrix.exp_add_of_commute _ _ hcomm

/-- Centralizer commutation at the group level: $\exp(w)$ commutes with $u^s$ for every
$w \in C_{\mathfrak{g}}(U)$ and $s \in \mathbb{R}$. -/
theorem lorentzExp_comm_horocycle_of_mem_centralizer {w : lorentzLieAlgebra (d + 2) ℝ}
    (hw : w ∈ lorentzCentralizerU d ℝ) (s : ℝ) :
    lorentzExp w * lorentzHorocycleFlow d s = lorentzHorocycleFlow d s * lorentzExp w := by
  open scoped Matrix.Norms.Operator in
  have hcomm : Commute w.1 (s • (lorentzNilpotentU d ℝ).1) := by
    have hbr : (lorentzNilpotentU d ℝ).1 * w.1 - w.1 * (lorentzNilpotentU d ℝ).1 = 0 :=
      congrArg Subtype.val ((mem_lorentzCentralizerU_iff d ℝ w).mp hw)
    exact Commute.smul_right (sub_eq_zero.mp hbr).symm s
  open scoped Matrix.Norms.Operator in
  · apply Subtype.ext
    apply Subtype.ext
    change NormedSpace.exp w.1 * NormedSpace.exp (s • (lorentzNilpotentU d ℝ).1) =
      NormedSpace.exp (s • (lorentzNilpotentU d ℝ).1) * NormedSpace.exp w.1
    rw [← Matrix.exp_add_of_commute _ _ hcomm, add_comm w.1,
      Matrix.exp_add_of_commute _ _ hcomm.symm]

/-- Orbit centralizer factorization: along any orbit map $g \mapsto x_0(g)$ with
$w \in V^\perp_C$, $\exp(v(x_0(g)) U + w) = u^{v(x_0(g))} \exp(w)$. -/
theorem lorentzCentralizer_exp_orbit_eq_horocycle_mul_exp {X G : Type*}
    (v : X → ℝ) (x₀ : G → X) {w : lorentzLieAlgebra (d + 2) ℝ}
    (hw : w ∈ lorentzComplementCentralizerU d ℝ) (g : G) :
    lorentzExp (v (x₀ g) • lorentzNilpotentU d ℝ + w) =
      lorentzHorocycleFlow d (v (x₀ g)) * lorentzExp w :=
  exp_add_eq_lorentzHorocycle_mul_exp d hw.2 (v (x₀ g))

end ComplementAndCentralizer

/-! ### 2. Lie algebra endomorphism rigidity on $\mathfrak{sl}_2$ -/

section Sl2EndomorphismRigidity

variable (d : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- If a Lie endomorphism $d\Phi$ of $\mathfrak{so}(d + 2, 1; R)$ fixes $U$ and satisfies
$d\Phi(\tilde{U}) - \tilde{U} \in C_{\mathfrak{g}}(U)$, then $d\Phi(Y_n) = Y_n$. -/
theorem map_lorentzCartanGen_of_sub_mem_centralizer
    (dPhi : lorentzLieAlgebra (d + 2) R →ₗ⁅R⁆ lorentzLieAlgebra (d + 2) R)
    (hfU : dPhi (lorentzNilpotentU d R) = lorentzNilpotentU d R)
    (hfUt : dPhi (lorentzNilpotentUTilde d R) - lorentzNilpotentUTilde d R ∈
      lorentzCentralizerU d R) :
    dPhi (lorentzCartanGen (d + 1) R) = lorentzCartanGen (d + 1) R := by
  have h2Y : (2 : R) • dPhi (lorentzCartanGen (d + 1) R) =
      (2 : R) • lorentzCartanGen (d + 1) R := by
    rw [← map_smul, ← lie_lorentzNilpotentUTilde_lorentzNilpotentU d R, LieHom.map_lie, hfU]
    have hdiff : dPhi (lorentzNilpotentUTilde d R) =
        lorentzNilpotentUTilde d R + (dPhi (lorentzNilpotentUTilde d R) -
          lorentzNilpotentUTilde d R) := (add_sub_cancel _ _).symm
    have hcomm : ⁅dPhi (lorentzNilpotentUTilde d R) - lorentzNilpotentUTilde d R,
        lorentzNilpotentU d R⁆ = 0 := by
      rw [← lie_skew, (mem_lorentzCentralizerU_iff d R _).mp hfUt, neg_zero]
    rw [hdiff, add_lie, hcomm, add_zero]
  have := congrArg (fun Z ↦ ⅟(2 : R) • Z) h2Y
  simpa [smul_smul] using this

/-- If a Lie endomorphism $d\Phi$ of $\mathfrak{so}(d + 2, 1; R)$ fixes $U$ and satisfies
$d\Phi(\tilde{U}) - \tilde{U} \in C_{\mathfrak{g}}(U)$, then $d\Phi(\tilde{U}) = \tilde{U}$. -/
theorem map_lorentzNilpotentUTilde_of_sub_mem_centralizer
    (dPhi : lorentzLieAlgebra (d + 2) R →ₗ⁅R⁆ lorentzLieAlgebra (d + 2) R)
    (hfU : dPhi (lorentzNilpotentU d R) = lorentzNilpotentU d R)
    (hfUt : dPhi (lorentzNilpotentUTilde d R) - lorentzNilpotentUTilde d R ∈
      lorentzCentralizerU d R) :
    dPhi (lorentzNilpotentUTilde d R) = lorentzNilpotentUTilde d R := by
  have hY := map_lorentzCartanGen_of_sub_mem_centralizer d R dPhi hfU hfUt
  set Δ := dPhi (lorentzNilpotentUTilde d R) - lorentzNilpotentUTilde d R
  -- Since `[Y_n, dPhi(Ũ)] = dPhi([Y_n, Ũ]) = dPhi(Ũ)`, we get `[Y_n, Δ] = Δ`.
  have hYΔ : ⁅lorentzCartanGen (d + 1) R, Δ⁆ = Δ := by
    have h1 : ⁅lorentzCartanGen (d + 1) R, dPhi (lorentzNilpotentUTilde d R)⁆ =
        dPhi (lorentzNilpotentUTilde d R) := by
      rw [← hY, ← LieHom.map_lie, lie_lorentzCartanGen_lorentzNilpotentUTilde]
    rw [show Δ = dPhi (lorentzNilpotentUTilde d R) - lorentzNilpotentUTilde d R from rfl,
      lie_sub, h1, lie_lorentzCartanGen_lorentzNilpotentUTilde]
  -- On the other hand `Δ ∈ C_g(U)` implies `Δ = ι_triv(A) + X_-(u)`, so `[Y_n, Δ] = -X_-(u)`.
  obtain ⟨A, u, hΔ⟩ := (mem_lorentzCentralizerU_iff_exists d R Δ).mp hfUt
  have hYΔ' : ⁅lorentzCartanGen (d + 1) R, Δ⁆ = -lorentzNegRootMap (d + 1) R u := by
    rw [hΔ, lie_add, lie_lorentzCartanGen_trivialSo, zero_add, lie_lorentzCartanGen_negRoot]
  have hEq : lorentzTrivialSoEmbed d R A + (2 : R) • lorentzNegRootMap (d + 1) R u = 0 := by
    have h1 := hYΔ.symm.trans hYΔ'
    rw [hΔ] at h1
    have hadd := congrArg (· + lorentzNegRootMap (d + 1) R u) h1
    simp only [neg_add_cancel] at hadd
    rw [two_smul, ← add_assoc]
    exact hadd
  -- Project via `lorentzRootEquiv` to conclude `A = 0` and `u = 0`.
  have hzero : Δ = 0 := by
    have hu_zero : (2 : R) • u = 0 := by
      have hroot := congrArg (fun Z ↦ (lorentzRootEquiv (d + 1) R Z).1) hEq
      have hlhs : (lorentzRootEquiv (d + 1) R
          (lorentzTrivialSoEmbed d R A + (2 : R) • lorentzNegRootMap (d + 1) R u)).1 =
          (2 : R) • u := by
        rw [lorentzTrivialSoEmbed_def, ← map_smul]
        have hsymm :
            lorentzCompactMEmbed (d + 1) R (lorentzSoExtend d R A) +
              lorentzNegRootMap (d + 1) R ((2 : R) • u) =
            (lorentzRootEquiv (d + 1) R).symm
              ((2 : R) • u, lorentzSoExtend d R A, 0, 0) := by
          rw [lorentzRootEquiv_symm_apply]; simp [add_comm]
        rw [hsymm, LinearEquiv.apply_symm_apply]
      rw [hlhs, map_zero] at hroot
      exact hroot
    have hu : u = 0 := by
      have := congrArg (fun w ↦ ⅟(2 : R) • w) hu_zero
      simpa [smul_smul] using this
    rw [hu, map_zero, smul_zero, add_zero] at hEq
    rw [hΔ, hu, map_zero, add_zero, hEq]
  exact sub_eq_zero.mp hzero

/-- Rigidity on all of $\mathfrak{sl}_2$: any Lie endomorphism $d\Phi$ of
$\mathfrak{so}(d + 2, 1; R)$ fixing $U$ and satisfying
$d\Phi(\tilde{U}) - \tilde{U} \in C_{\mathfrak{g}}(U)$ fixes every element of
`lorentzSl2Subalgebra d R`. -/
theorem map_eq_self_of_mem_lorentzSl2Subalgebra
    (dPhi : lorentzLieAlgebra (d + 2) R →ₗ⁅R⁆ lorentzLieAlgebra (d + 2) R)
    (hfU : dPhi (lorentzNilpotentU d R) = lorentzNilpotentU d R)
    (hfUt : dPhi (lorentzNilpotentUTilde d R) - lorentzNilpotentUTilde d R ∈
      lorentzCentralizerU d R)
    {v : lorentzLieAlgebra (d + 2) R} (hv : v ∈ lorentzSl2Subalgebra d R) :
    dPhi v = v := by
  obtain ⟨S, rfl⟩ := (LieHom.mem_range (sl2ToLorentzLieHom d R) v).mp hv
  rw [sl2ToLorentzLieHom_def, map_add, map_add, map_smul, map_smul, map_smul,
    map_lorentzCartanGen_of_sub_mem_centralizer d R dPhi hfU hfUt,
    map_lorentzNilpotentUTilde_of_sub_mem_centralizer d R dPhi hfU hfUt, hfU]

end Sl2EndomorphismRigidity

/-! ### 3. $\mathfrak{sl}_2(\mathbb{R})$ weight-basis polynomial shearing -/

section Sl2WeightShearing

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Algebraic weight-chain predicate for a finite family `v : Fin (ς + 1) → V` of weight `ς`
under endomorphisms `(adU, adY)` on `V`:
- `adU (v k) = (k + 1) • v (k + 1)` for `k < ς`, and `adU (v ς) = 0`;
- `adY (v k) = ((ς - 2 k) / 2) • v k` for all `k ≤ ς`.

This encodes only the linear-algebraic chain and Cartan eigenvalue laws (without requiring linear
independence or non-vanishing, so the zero family satisfies it); these relations alone suffice
for the polynomial shearing and geodesic scaling formulas. -/
def IsSl2WeightBasis (adU adY : V →ₗ[ℝ] V) (ς : ℕ) (v : Fin (ς + 1) → V) : Prop :=
  (∀ (k : Fin (ς + 1)) (hk : k.1 < ς),
    adU (v k) = ((k.1 + 1 : ℕ) : ℝ) • v ⟨k.1 + 1, Nat.add_lt_add_right hk 1⟩) ∧
  adU (v (Fin.last ς)) = 0 ∧
  (∀ k : Fin (ς + 1), adY (v k) = (((ς : ℝ) - 2 * (k.1 : ℝ)) / 2) • v k)

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsSl2WeightBasis`. -/
theorem isSl2WeightBasis_def (adU adY : V →ₗ[ℝ] V) (ς : ℕ) (v : Fin (ς + 1) → V) :
  IsSl2WeightBasis adU adY ς v =
    ((∀ (k : Fin (ς + 1)) (hk : k.1 < ς),
        adU (v k) = ((k.1 + 1 : ℕ) : ℝ) • v ⟨k.1 + 1, Nat.add_lt_add_right hk 1⟩) ∧
      adU (v (Fin.last ς)) = 0 ∧
      (∀ k : Fin (ς + 1), adY (v k) = (((ς : ℝ) - 2 * (k.1 : ℝ)) / 2) • v k)) := by
  rw [IsSl2WeightBasis]

@[grind =]
theorem isSl2WeightBasis_iff (adU adY : V →ₗ[ℝ] V) (ς : ℕ) (v : Fin (ς + 1) → V) :
    IsSl2WeightBasis adU adY ς v ↔
      (∀ (k : Fin (ς + 1)) (hk : k.1 < ς),
        adU (v k) = ((k.1 + 1 : ℕ) : ℝ) • v ⟨k.1 + 1, Nat.add_lt_add_right hk 1⟩) ∧
      adU (v (Fin.last ς)) = 0 ∧
      (∀ k : Fin (ς + 1), adY (v k) = (((ς : ℝ) - 2 * (k.1 : ℝ)) / 2) • v k) :=
  Iff.rfl

/-- Iterated action of `adU` on a weight-chain vector `v k`:
`(adU ^ r) (v k) = (k + r)! / k! • v (k + r)` when `k + r ≤ ς`, and `0` when `ς < k + r`. -/
theorem pow_adU_apply_of_isSl2WeightBasis {adU adY : V →ₗ[ℝ] V} {ς : ℕ}
    {v : Fin (ς + 1) → V} (hv : IsSl2WeightBasis adU adY ς v) (k : Fin (ς + 1)) (r : ℕ) :
    (adU ^ r) (v k) =
      if h : k.1 + r ≤ ς then
        ((Nat.choose (k.1 + r) k.1 * r.factorial : ℕ) : ℝ) • v ⟨k.1 + r, Nat.lt_succ_of_le h⟩
      else 0 := by
  induction r with
  | zero =>
    have hk : k.1 ≤ ς := Nat.le_of_lt_succ k.2
    simp only [add_zero, hk, ↓reduceDIte, pow_zero, one_apply_eq_self, Nat.choose_self,
      Nat.factorial_zero, mul_one, Nat.cast_one, one_smul, Fin.eta]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases h1 : k.1 + r ≤ ς
    · simp only [h1, ↓reduceDIte, map_smul]
      by_cases h2 : k.1 + (r + 1) ≤ ς
      · have hlt : k.1 + r < ς := by omega
        have hstep := hv.1 ⟨k.1 + r, Nat.lt_succ_of_le h1⟩ hlt
        simp only [h2, ↓reduceDIte, hstep, smul_smul]
        congr 1
        · norm_cast
          have hfact : Nat.choose (k.1 + r) k.1 * r.factorial * (k.1 + r + 1) =
              Nat.choose (k.1 + (r + 1)) k.1 * (r + 1).factorial := by
            have h1' := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k.1 r)
            have h2' := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k.1 (r + 1))
            simp only [Nat.add_sub_cancel_left] at h1' h2'
            have h3 : (k.1 + (r + 1)).factorial = (k.1 + r + 1) * (k.1 + r).factorial := by
              rw [← add_assoc, Nat.factorial_succ]
            have h4 : Nat.choose (k.1 + (r + 1)) k.1 * (r + 1).factorial * k.1.factorial =
                Nat.choose (k.1 + r) k.1 * r.factorial * (k.1 + r + 1) * k.1.factorial := by
              calc Nat.choose (k.1 + (r + 1)) k.1 * (r + 1).factorial * k.1.factorial
                  = Nat.choose (k.1 + (r + 1)) k.1 * k.1.factorial * (r + 1).factorial := by ring
                _ = (k.1 + (r + 1)).factorial := h2'
                _ = (k.1 + r + 1) * (k.1 + r).factorial := h3
                _ = (k.1 + r + 1) * (Nat.choose (k.1 + r) k.1 * k.1.factorial * r.factorial) := by
                    rw [h1']
                _ = Nat.choose (k.1 + r) k.1 * r.factorial * (k.1 + r + 1) * k.1.factorial := by
                    ring
            exact (Nat.mul_right_cancel (Nat.factorial_pos k.1) h4).symm
          simpa [mul_comm, mul_left_comm, mul_assoc] using hfact
      · have heq : k.1 + r = ς := by omega
        have hlast : (⟨k.1 + r, Nat.lt_succ_of_le h1⟩ : Fin (ς + 1)) = Fin.last ς :=
          Fin.ext heq
        rw [hlast, hv.2.1, smul_zero]
        simp [h2]
    · have h2 : ¬ k.1 + (r + 1) ≤ ς := by omega
      simp [h1, h2]

/-- The finite exponential sum $\sum_{r=0}^{\varsigma} \frac{s^r}{r!} (\mathrm{ad}\,U)^r$
applied to a linear combination $\sum_{k=0}^\varsigma b_k v_k$ equals the binomial polynomial
expansion $\sum_{m=0}^\varsigma \bigl(\sum_{k=0}^m b_k \binom{m}{k} s^{m-k}\bigr) v_m$. -/
theorem finiteExp_linearComb_of_isSl2WeightBasis {adU adY : V →ₗ[ℝ] V} {ς : ℕ}
    {v : Fin (ς + 1) → V} (hv : IsSl2WeightBasis adU adY ς v) (b : Fin (ς + 1) → ℝ) (s : ℝ) :
    ∑ r ∈ Finset.range (ς + 1), ((s ^ r / (r.factorial : ℝ)) • (adU ^ r)
        (∑ k : Fin (ς + 1), b k • v k)) =
      ∑ m : Fin (ς + 1),
        (∑ k : Fin (ς + 1), if k ≤ m then b k * (Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1)
          else 0) • v m := by
  have hsingle : ∀ k : Fin (ς + 1),
      ∑ r ∈ Finset.range (ς + 1), (s ^ r / (r.factorial : ℝ)) • (adU ^ r) (v k) =
        ∑ m : Fin (ς + 1),
          (if k ≤ m then (Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1) else 0) • v m := fun k ↦ by
    have hlhs : ∀ r ∈ Finset.range (ς + 1),
        (s ^ r / (r.factorial : ℝ)) • (adU ^ r) (v k) =
          if h : k.1 + r ≤ ς then
            ((Nat.choose (k.1 + r) k.1 : ℝ) * s ^ r) • v ⟨k.1 + r, Nat.lt_succ_of_le h⟩
          else 0 := fun r _ ↦ by
      rw [pow_adU_apply_of_isSl2WeightBasis hv k r]
      split_ifs with h
      · rw [smul_smul]
        congr 1
        have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        push_cast
        field_simp [hfac]
      · simp
    rw [Finset.sum_congr rfl hlhs]
    -- Reindex the `r` sum over `{r ∈ range (ς+1) | k + r ≤ ς}` against `{m : Fin (ς+1) | k ≤ m}`.
    have hlhs_filt :
        (∑ r ∈ Finset.range (ς + 1),
          if h : k.1 + r ≤ ς then
            ((Nat.choose (k.1 + r) k.1 : ℝ) * s ^ r) • v ⟨k.1 + r, Nat.lt_succ_of_le h⟩
          else 0) =
        ∑ r ∈ (Finset.range (ς + 1)).filter (fun r ↦ k.1 + r ≤ ς),
          (if h : k.1 + r ≤ ς then
            ((Nat.choose (k.1 + r) k.1 : ℝ) * s ^ r) • v ⟨k.1 + r, Nat.lt_succ_of_le h⟩
          else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : k.1 + r ≤ ς <;> simp [h]
    rw [hlhs_filt]
    have hrhs_eq :
        ∑ m : Fin (ς + 1),
          (if k ≤ m then (Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1) else 0) • v m =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (ς + 1) ↦ k ≤ m),
          ((Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1)) • v m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [hrhs_eq]
    refine Finset.sum_bij (fun r hr ↦ ⟨k.1 + r, Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        omega)
      (fun r₁ _ r₂ _ h ↦ by
        have hv' := congrArg Fin.val h
        dsimp only at hv'
        omega)
      (fun m hm ↦ ⟨m.1 - k.1, by
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val] at hm ⊢
        omega, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hm
        ext; dsimp only; omega⟩)
      (fun r hr ↦ by
        have hle : k.1 + r ≤ ς := (Finset.mem_filter.mp hr).2
        simp [hle])
  calc ∑ r ∈ Finset.range (ς + 1), (s ^ r / (r.factorial : ℝ)) • (adU ^ r)
          (∑ k : Fin (ς + 1), b k • v k)
      = ∑ r ∈ Finset.range (ς + 1), ∑ k : Fin (ς + 1),
          b k • ((s ^ r / (r.factorial : ℝ)) • (adU ^ r) (v k)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_comm]
    _ = ∑ k : Fin (ς + 1), b k •
          (∑ r ∈ Finset.range (ς + 1), (s ^ r / (r.factorial : ℝ)) • (adU ^ r) (v k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.smul_sum]
    _ = ∑ k : Fin (ς + 1), ∑ m : Fin (ς + 1),
          (if k ≤ m then b k * (Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1) else 0) • v m := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsingle k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp [smul_smul, mul_assoc]
    _ = ∑ m : Fin (ς + 1),
          (∑ k : Fin (ς + 1),
            if k ≤ m then b k * (Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1) else 0) • v m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_smul]

/-- Banach-space exponential polynomial shearing: for a continuous endomorphism
`adU` on a real Banach space `E` with a weight basis `v` of weight `ς`,
$\exp(s\,\mathrm{ad}\,U)\bigl(\sum_{k=0}^\varsigma b_k v_k\bigr) =
\sum_{m=0}^\varsigma \bigl(\sum_{k=0}^m b_k \binom{m}{k} s^{m-k}\bigr) v_m$. -/
theorem exp_smul_linearComb_of_isSl2WeightBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {adU adY : E →L[ℝ] E} {ς : ℕ} {v : Fin (ς + 1) → E}
    (hv : IsSl2WeightBasis adU.toLinearMap adY.toLinearMap ς v) (b : Fin (ς + 1) → ℝ) (s : ℝ) :
    (NormedSpace.exp (s • adU)) (∑ k : Fin (ς + 1), b k • v k) =
      ∑ m : Fin (ς + 1),
        (∑ k : Fin (ς + 1), if k ≤ m then b k * (Nat.choose m.1 k.1 : ℝ) * s ^ (m.1 - k.1)
          else 0) • v m := by
  let x : E := ∑ k : Fin (ς + 1), b k • v k
  have hpow_clm : ∀ (r : ℕ) (y : E), (adU ^ r) y = ((adU.toLinearMap) ^ r) y := fun r y ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  have hvanish : ∀ r : ℕ, ς + 1 ≤ r → ((s • adU) ^ r) x = 0 := fun r hr ↦ by
    rw [smul_pow, smul_apply, map_sum]
    refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k _ ↦ ?_))
    rw [map_smul, hpow_clm r (v k), pow_adU_apply_of_isSl2WeightBasis hv k r]
    have hgt : ¬ k.1 + r ≤ ς := by omega
    simp [hgt]
  have hexp_sum : NormedSpace.exp (s • adU) x =
      ∑ r ∈ Finset.range (ς + 1), (s ^ r / (r.factorial : ℝ)) • (adU.toLinearMap ^ r) x := by
    have hhas := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • adU)
    have hclm : Continuous (fun T : E →L[ℝ] E ↦ T x) :=
      (ContinuousLinearMap.apply ℝ E x).continuous
    have hhas_x := hhas.map (ContinuousLinearMap.apply ℝ E x).toAddMonoidHom hclm
    have htsum : NormedSpace.exp (s • adU) x =
        ∑' r : ℕ, ((r.factorial : ℝ)⁻¹ • ((s • adU) ^ r)) x := hhas_x.tsum_eq.symm
    rw [htsum, tsum_eq_sum (s := Finset.range (ς + 1)) fun r hr ↦ by
      have hr' : ς + 1 ≤ r := by simpa [Finset.mem_range] using hr
      simp [hvanish r hr']]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_pow, smul_apply, smul_apply, smul_smul, hpow_clm r x, div_eq_inv_mul]
  rw [hexp_sum]
  exact finiteExp_linearComb_of_isSl2WeightBasis hv b s

/-- Geodesic diagonal scaling on a weight basis:
$\exp(\omega\,\mathrm{ad}\,Y)\bigl(\sum_{k=0}^\varsigma b_k v_k\bigr) =
\sum_{k=0}^\varsigma b_k e^{(\varsigma - 2 k) \omega / 2} v_k$. -/
theorem exp_smul_geodesic_of_isSl2WeightBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {adU adY : E →L[ℝ] E} {ς : ℕ} {v : Fin (ς + 1) → E}
    (hv : IsSl2WeightBasis adU.toLinearMap adY.toLinearMap ς v) (b : Fin (ς + 1) → ℝ) (ω : ℝ) :
    (NormedSpace.exp (ω • adY)) (∑ k : Fin (ς + 1), b k • v k) =
      ∑ k : Fin (ς + 1), (b k * Real.exp (((ς : ℝ) - 2 * (k.1 : ℝ)) * ω / 2)) • v k := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set μk : ℝ := ((ς : ℝ) - 2 * (k.1 : ℝ)) / 2
  have heig : ∀ r : ℕ, ((ω • adY) ^ r) (v k) = (ω * μk) ^ r • v k := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, smul_apply]
      have hvk : adY (v k) = μk • v k := hv.2.2 k
      rw [hvk, smul_smul, smul_smul, pow_succ']
      ring_nf
  have hhas := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ω • adY)
  have hclm : Continuous (fun T : E →L[ℝ] E ↦ T (v k)) :=
    (ContinuousLinearMap.apply ℝ E (v k)).continuous
  have hhas_vk := hhas.map (ContinuousLinearMap.apply ℝ E (v k)).toAddMonoidHom hclm
  have hhas_vk' : HasSum (fun r : ℕ ↦ ((r.factorial : ℝ)⁻¹ * (ω * μk) ^ r) • v k)
      (NormedSpace.exp (ω • adY) (v k)) := by
    refine hhas_vk.congr_fun fun r ↦ ?_
    change ((r.factorial : ℝ)⁻¹ * (ω * μk) ^ r) • v k =
      ((r.factorial : ℝ)⁻¹ • ((ω • adY) ^ r)) (v k)
    rw [smul_apply, heig r, smul_smul]
  have hreal : HasSum (fun r : ℕ ↦ ((r.factorial : ℝ)⁻¹ * (ω * μk) ^ r) • v k)
      (Real.exp (ω * μk) • v k) := by
    have h1 : HasSum (fun r : ℕ ↦ (r.factorial : ℝ)⁻¹ * (ω * μk) ^ r) (Real.exp (ω * μk)) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ω * μk)
    exact h1.smul_const (v k)
  have hEq : NormedSpace.exp (ω • adY) (v k) = Real.exp (ω * μk) • v k :=
    hhas_vk'.unique hreal
  rw [map_smul, hEq, smul_smul,
    show ω * μk = ((ς : ℝ) - 2 * (k.1 : ℝ)) * ω / 2 by simp only [μk]; ring]

/-- Concrete weight-$2$ basis family `Fin 3 → lorentzLieAlgebra (d + 2) ℝ` for each
$i \in \mathrm{Fin}\,d$ inside $V^\perp$. -/
noncomputable def lorentzWeightTwoFamily (d : ℕ) (i : Fin d) :
    Fin 3 → lorentzLieAlgebra (d + 2) ℝ
  | 0 => lorentzWeightTwoVec0 d ℝ i
  | 1 => lorentzWeightTwoVec1 d ℝ i
  | 2 => lorentzWeightTwoVec2 d ℝ i

/-- Concrete instantiation of `IsSl2WeightBasis` on each weight-$2$ summand of $V^\perp \le
\mathfrak{so}(d + 2, 1; \mathbb{R})$. -/
theorem isSl2WeightBasis_lorentzWeightTwo (d : ℕ) (i : Fin d) :
    IsSl2WeightBasis
      (LieAlgebra.ad ℝ (lorentzLieAlgebra (d + 2) ℝ) (lorentzNilpotentU d ℝ))
      (LieAlgebra.ad ℝ (lorentzLieAlgebra (d + 2) ℝ) (lorentzCartanGen (d + 1) ℝ))
      2 (lorentzWeightTwoFamily d i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    fin_cases k
    · simpa [lorentzWeightTwoFamily] using lie_lorentzNilpotentU_weightTwoVec0 d ℝ i
    · simpa [lorentzWeightTwoFamily] using lie_lorentzNilpotentU_weightTwoVec1 d ℝ i
    · simp at hk
  · simpa [lorentzWeightTwoFamily] using lie_lorentzNilpotentU_weightTwoVec2 d ℝ i
  · intro k
    fin_cases k
    · simpa [lorentzWeightTwoFamily] using lie_lorentzCartanGen_weightTwoVec0 d ℝ i
    · simpa [lorentzWeightTwoFamily] using lie_lorentzCartanGen_weightTwoVec1 d ℝ i
    · change ⁅lorentzCartanGen (d + 1) ℝ, lorentzWeightTwoVec2 d ℝ i⁆ =
        (((2 : ℝ) - 2 * (2 : ℝ)) / 2) • lorentzWeightTwoVec2 d ℝ i
      rw [lie_lorentzCartanGen_weightTwoVec2]
      norm_num

/-- Concrete instantiation of `IsSl2WeightBasis` on each trivial (weight-$0$) vector
$\iota_{\mathrm{triv}}(A) \in \mathfrak{so}(d; \mathbb{R}) \subseteq V^\perp$. -/
theorem isSl2WeightBasis_lorentzWeightZero (d : ℕ) (A : LieAlgebra.Orthogonal.so (Fin d) ℝ) :
    IsSl2WeightBasis
      (LieAlgebra.ad ℝ (lorentzLieAlgebra (d + 2) ℝ) (lorentzNilpotentU d ℝ))
      (LieAlgebra.ad ℝ (lorentzLieAlgebra (d + 2) ℝ) (lorentzCartanGen (d + 1) ℝ))
      0 (fun _ ↦ lorentzTrivialSoEmbed d ℝ A) := by
  refine ⟨fun k hk ↦ by omega, ?_, fun k ↦ ?_⟩
  · simpa using lie_lorentzNilpotentU_trivialSo d ℝ A
  · fin_cases k
    simpa using lie_lorentzCartanGen_trivialSo d ℝ A

/-- `[Nontrivial]` positive witness for `IsSl2WeightBasis` on the nontrivial Lie algebra
$\mathfrak{so}(3, 1; \mathbb{R})$ (`d = 1`, weight `ς = 2`). -/
theorem exists_isSl2WeightBasis_lorentz :
    ∃ v : Fin 3 → lorentzLieAlgebra 3 ℝ,
      IsSl2WeightBasis
        (LieAlgebra.ad ℝ (lorentzLieAlgebra 3 ℝ) (lorentzNilpotentU 1 ℝ))
        (LieAlgebra.ad ℝ (lorentzLieAlgebra 3 ℝ) (lorentzCartanGen 2 ℝ))
        2 v :=
  ⟨lorentzWeightTwoFamily 1 0, isSl2WeightBasis_lorentzWeightTwo 1 0⟩

/-- `[Nontrivial]` negative witness for `IsSl2WeightBasis`: placing the nonzero Cartan element
$Y_3 \in \mathfrak{so}(3, 1; \mathbb{R})$ in a weight-$0$ family violates $[U, Y_3] = 0$. -/
theorem exists_not_isSl2WeightBasis_lorentz :
    ∃ v : Fin 1 → lorentzLieAlgebra 3 ℝ,
      ¬ IsSl2WeightBasis
        (LieAlgebra.ad ℝ (lorentzLieAlgebra 3 ℝ) (lorentzNilpotentU 1 ℝ))
        (LieAlgebra.ad ℝ (lorentzLieAlgebra 3 ℝ) (lorentzCartanGen 2 ℝ))
        0 v := by
  refine ⟨fun _ ↦ lorentzCartanGen 2 ℝ, fun h ↦ ?_⟩
  have hU0 : ⁅lorentzNilpotentU 1 ℝ, lorentzCartanGen 2 ℝ⁆ = 0 := h.2.1
  rw [← lie_skew, lie_lorentzCartanGen_lorentzNilpotentU, neg_neg] at hU0
  have hval := congrFun (congrFun (congrArg Subtype.val hU0)
    (Sum.inl (Fin.last 1).castSucc)) (Sum.inr ())
  rw [lorentzNilpotentU_def, lorentzNegRootMap_apply_castSucc_inr] at hval
  simp at hval

end Sl2WeightShearing

end PaperLib.LieAlgebra
