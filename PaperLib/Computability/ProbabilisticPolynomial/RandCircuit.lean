module

public import PaperLib.Computability.ProbabilisticPolynomial.Basic
public import PaperLib.Computability.Circuit.MultiOutput
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathbb{F}_2$-Linear / Extension Gadgets and Fair-Coin-Flip Randomized Circuits

This module develops explicit gate-size bounds for linear, bilinear, and finite-extension
multiplication maps over $\mathbb{Z}/2\mathbb{Z}$, together with fair-coin-flip randomized
multi-output De Morgan circuits (`HasRandMultiCircuitSize`, `HasPointwiseRandMultiCircuitSize`)
and Chernoff--Hoeffding majority-vote amplification:

- Exact Boolean-to-$\mathbb{Z}/2\mathbb{Z}$ bit correspondence (`zmod2ToBool`), dot-product and
  matrix-vector circuits over $\mathbb{Z}/2\mathbb{Z}$ (`zmodTwoDotCircuit`,
  `zmodTwoLinearCircuit`, `zmodTwoBilinearCircuit`), and linear and multiplication circuits over
  any finite-dimensional $\mathbb{Z}/2\mathbb{Z}$-algebra with an explicit `Fin r`-basis
  (`algebraLinearCircuit`, `algebraMulCircuit`).
- Fair-coin-flip randomized multi-output De Morgan circuits (`HasRandMultiCircuitSize`,
  `HasPointwiseRandMultiCircuitSize`, `HasRandCircuitSize`), deterministic collapse at error $0$
  (`hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize`), pre/post-composition with
  deterministic circuits, independent coin-block union bounds
  (`HasRandMultiCircuitSize.prod_union`, `HasRandMultiCircuitSize.finTuple_union`), and
  coordinatewise odd-majority amplification (`HasPointwiseRandMultiCircuitSize.amplify_majority`).

## Main declarations

- `Computability.zmod2ToBool`, `Computability.zmodTwoDotCircuit`,
  `Computability.zmodTwoLinearCircuit`, `Computability.zmodTwoBilinearCircuit`,
  `Computability.algebraLinearCircuit`, `Computability.algebraMulCircuit`.
- `Computability.HasRandMultiCircuitSize`, `Computability.HasPointwiseRandMultiCircuitSize`,
  `Computability.HasRandCircuitSize`,
  `Computability.hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize`,
  `Computability.HasRandMultiCircuitSize.prod_union`,
  `Computability.HasRandMultiCircuitSize.finTuple_union`,
  `Computability.HasPointwiseRandMultiCircuitSize.amplify_majority`,
  `Computability.exists_hasRandCircuitSize_and_not`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Computability

/-! ### $\mathbb{Z}/2\mathbb{Z}$ and Finite-Extension Linear / Bilinear Circuits -/

/-- Maps $x \in \mathbb{Z}/2\mathbb{Z}$ to its Boolean bit `(ZMod.val x == 1)`. -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  ZMod.val x == 1

/-- Definitional unfolding of `zmod2ToBool`. -/
lemma zmod2ToBool_def (x : ZMod 2) : zmod2ToBool x = (ZMod.val x == 1) := by rfl

/-- `zmod2ToBool 0 = false`. -/
@[simp] lemma zmod2ToBool_zero : zmod2ToBool 0 = false := by rfl

/-- `zmod2ToBool 1 = true`. -/
@[simp] lemma zmod2ToBool_one : zmod2ToBool 1 = true := by rfl

/-- Left-inverse law `zmod2ToBool (boolBit (ZMod 2) b) = b`. -/
@[simp] lemma zmod2ToBool_boolBit (b : Bool) : zmod2ToBool (boolBit (ZMod 2) b) = b := by
  cases b <;> simp

/-- Right-inverse law `boolBit (ZMod 2) (zmod2ToBool x) = x`. -/
@[simp] lemma boolBit_zmod2ToBool (x : ZMod 2) : boolBit (ZMod 2) (zmod2ToBool x) = x := by
  fin_cases x
  · exact boolBit_false (ZMod 2)
  · exact boolBit_true (ZMod 2)

/-- `zmod2ToBool` converts addition in `ZMod 2` to Boolean parity `bne`. -/
lemma zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = bne (zmod2ToBool x) (zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- `zmod2ToBool` converts multiplication in `ZMod 2` to Boolean conjunction `&&`. -/
lemma zmod2ToBool_mul (x y : ZMod 2) :
    zmod2ToBool (x * y) = (zmod2ToBool x && zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Combines two single-output circuits via `BooleanCircuit.xorCircuit` in `C₁.size + C₂.size + 4`
gates. -/
def xorCombineCircuit {α : Type*} (C₁ C₂ : BooleanCircuit.Circuit α) :
    BooleanCircuit.Circuit α :=
  ((BooleanCircuit.MultiCircuit.ofCircuitFamily ![C₁, C₂]).comp
    (BooleanCircuit.MultiCircuit.ofCircuit BooleanCircuit.xorCircuit)).toCircuit ()

/-- `xorCombineCircuit C₁ C₂` has gate size `C₁.size + C₂.size + 4`. -/
lemma size_xorCombineCircuit {α : Type*} (C₁ C₂ : BooleanCircuit.Circuit α) :
    (xorCombineCircuit C₁ C₂).size = C₁.size + C₂.size + 4 := by
  simp only [xorCombineCircuit, BooleanCircuit.MultiCircuit.size_toCircuit,
    BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.MultiCircuit.size_ofCircuit, BooleanCircuit.size_xorCircuit,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- `xorCombineCircuit C₁ C₂` evaluates to `bne (C₁.eval v) (C₂.eval v)`. -/
lemma eval_xorCombineCircuit {α : Type*} (C₁ C₂ : BooleanCircuit.Circuit α)
    (v : α → Bool) :
    (xorCombineCircuit C₁ C₂).eval v = bne (C₁.eval v) (C₂.eval v) := by
  rw [xorCombineCircuit, BooleanCircuit.MultiCircuit.eval_toCircuit,
    BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit,
    BooleanCircuit.computes_xorCircuit]
  simp

/-- Straight-line De Morgan circuit computing the $\mathbb{Z}/2\mathbb{Z}$ inner product
`v ↦ zmod2ToBool (∑ j, w j * boolBit (ZMod 2) (v j))` in at most $4 q$ gates. -/
def zmodTwoDotCircuit : {q : ℕ} → (w : Fin q → ZMod 2) → BooleanCircuit.Circuit (Fin q)
  | 0, _ => BooleanCircuit.Circuit.const false
  | q + 1, w =>
    let C_prev := (zmodTwoDotCircuit (fun j : Fin q ↦ w j.castSucc)).mapInput Fin.castSucc
    if zmod2ToBool (w (Fin.last q)) then
      xorCombineCircuit C_prev (BooleanCircuit.Circuit.var (Fin.last q))
    else C_prev

/-- `zmodTwoDotCircuit w` has gate size at most $4 q$. -/
lemma size_zmodTwoDotCircuit_le : {q : ℕ} → (w : Fin q → ZMod 2) →
    (zmodTwoDotCircuit w).size ≤ 4 * q
  | 0, _ => by simp [zmodTwoDotCircuit]
  | q + 1, w => by
    simp only [zmodTwoDotCircuit]
    have hprev := size_zmodTwoDotCircuit_le (fun j : Fin q ↦ w j.castSucc)
    by_cases hw : zmod2ToBool (w (Fin.last q)) = true
    · simp only [hw, ↓reduceIte, size_xorCombineCircuit, BooleanCircuit.Circuit.size_mapInput,
        BooleanCircuit.Circuit.size_var, add_zero]
      omega
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, BooleanCircuit.Circuit.size_mapInput]
      omega

/-- `zmodTwoDotCircuit w` computes `zmod2ToBool (∑ j, w j * boolBit (ZMod 2) (v j))`. -/
lemma eval_zmodTwoDotCircuit : {q : ℕ} → (w : Fin q → ZMod 2) → (v : Fin q → Bool) →
    (zmodTwoDotCircuit w).eval v =
      zmod2ToBool (∑ j : Fin q, w j * boolBit (ZMod 2) (v j))
  | 0, _, _ => by simp [zmodTwoDotCircuit]
  | q + 1, w, v => by
    rw [Fin.sum_univ_castSucc, zmod2ToBool_add]
    simp only [zmodTwoDotCircuit]
    have hih := eval_zmodTwoDotCircuit (fun j : Fin q ↦ w j.castSucc) (v ∘ Fin.castSucc)
    have hmul : zmod2ToBool (w (Fin.last q) * boolBit (ZMod 2) (v (Fin.last q))) =
        (zmod2ToBool (w (Fin.last q)) && v (Fin.last q)) := by
      rw [zmod2ToBool_mul, zmod2ToBool_boolBit]
    rw [hmul]
    cases hw : zmod2ToBool (w (Fin.last q))
    · simp only [Bool.false_eq_true, ↓reduceIte, BooleanCircuit.Circuit.eval_mapInput,
        Bool.false_and, Bool.bne_false]
      exact hih
    · simp only [↓reduceIte, eval_xorCombineCircuit, BooleanCircuit.Circuit.eval_mapInput,
        BooleanCircuit.Circuit.eval_var, Bool.true_and]
      rw [hih]
      rfl

/-- Multi-output De Morgan circuit computing the matrix-vector product
`i ↦ zmod2ToBool (∑ j, M i j * boolBit (ZMod 2) (v j))` over $\mathbb{Z}/2\mathbb{Z}$ in at most
$4 p q$ gates. -/
def zmodTwoLinearCircuit {p q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    BooleanCircuit.MultiCircuit (Fin q) (Fin p) :=
  BooleanCircuit.MultiCircuit.ofCircuitFamily fun i ↦ zmodTwoDotCircuit (M i)

/-- `zmodTwoLinearCircuit M` has gate size at most $4 p q$. -/
lemma size_zmodTwoLinearCircuit_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    (zmodTwoLinearCircuit M).size ≤ 4 * p * q := by
  rw [zmodTwoLinearCircuit, BooleanCircuit.MultiCircuit.size_ofCircuitFamily]
  calc ∑ i : Fin p, (zmodTwoDotCircuit (M i)).size
      ≤ ∑ _i : Fin p, 4 * q := Finset.sum_le_sum fun i _ ↦ size_zmodTwoDotCircuit_le (M i)
    _ = p * (4 * q) := by simp
    _ = 4 * p * q := by ring

/-- `zmodTwoLinearCircuit M` evaluates row $i$ to
`zmod2ToBool (∑ j, M i j * boolBit (ZMod 2) (v j))`. -/
@[simp] lemma eval_zmodTwoLinearCircuit {p q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2))
    (v : Fin q → Bool) (i : Fin p) :
    (zmodTwoLinearCircuit M).eval v i =
      zmod2ToBool (∑ j : Fin q, M i j * boolBit (ZMod 2) (v j)) := by
  simp [zmodTwoLinearCircuit, eval_zmodTwoDotCircuit]

/-- Pairwise conjunction layer followed by a $\mathbb{Z}/2\mathbb{Z}$-linear combination, computing
any bilinear map `(vx, vy) ↦ (k ↦ zmod2ToBool (∑ i, ∑ j, T k i j * vx_i * vy_j))` in at most
$p q + 4 t p q$ De Morgan gates. -/
noncomputable def zmodTwoBilinearCircuit {p q t : ℕ} (T : Fin t → Fin p → Fin q → ZMod 2) :
    BooleanCircuit.MultiCircuit (Fin p ⊕ Fin q) (Fin t) :=
  (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx ↦
    (BooleanCircuit.Circuit.var (Sum.inl (finProdFinEquiv.symm idx).1)).inf
      (BooleanCircuit.Circuit.var (Sum.inr (finProdFinEquiv.symm idx).2))).comp
    (zmodTwoLinearCircuit (Matrix.of fun k idx ↦
      T k (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))

/-- `zmodTwoBilinearCircuit T` has gate size at most $p q + 4 t p q$. -/
lemma size_zmodTwoBilinearCircuit_le {p q t : ℕ} (T : Fin t → Fin p → Fin q → ZMod 2) :
    (zmodTwoBilinearCircuit T).size ≤ p * q + 4 * t * (p * q) := by
  simp only [zmodTwoBilinearCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily, BooleanCircuit.Circuit.size_inf,
    BooleanCircuit.Circuit.size_var, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hlin := size_zmodTwoLinearCircuit_le (Matrix.of fun k idx ↦
    T k (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
  omega

/-- `zmodTwoBilinearCircuit T` evaluates output $k$ to the exact bilinear form over
$\mathbb{Z}/2\mathbb{Z}$. -/
lemma eval_zmodTwoBilinearCircuit {p q t : ℕ} (T : Fin t → Fin p → Fin q → ZMod 2)
    (vx : Fin p → Bool) (vy : Fin q → Bool) (k : Fin t) :
    (zmodTwoBilinearCircuit T).eval (Sum.elim vx vy) k =
      zmod2ToBool (∑ i : Fin p, ∑ j : Fin q,
        T k i j * boolBit (ZMod 2) (vx i) * boolBit (ZMod 2) (vy j)) := by
  simp only [zmodTwoBilinearCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    eval_zmodTwoLinearCircuit, Matrix.of_apply, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
    BooleanCircuit.Circuit.eval_inf, BooleanCircuit.Circuit.eval_var, Sum.elim_inl, Sum.elim_inr,
    Bool.inf_eq_band, boolBit_and]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm
    (fun idx ↦ T k (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 *
      (boolBit (ZMod 2) (vx (finProdFinEquiv.symm idx).1) *
       boolBit (ZMod 2) (vy (finProdFinEquiv.symm idx).2)))
    (fun ij ↦ T k ij.1 ij.2 * boolBit (ZMod 2) (vx ij.1) * boolBit (ZMod 2) (vy ij.2))
    fun idx ↦ ?_
  ring

/-- Reconstructs an element of a $\mathbb{Z}/2\mathbb{Z}$-module $K$ from its Boolean coordinate
vector relative to a `Fin r`-indexed basis `B`. -/
noncomputable def basisVecToElem {r : ℕ} {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (v : Fin r → Bool) : K :=
  ∑ i : Fin r, boolBit (ZMod 2) (v i) • B i

/-- Extracts the Boolean coordinate vector of $x \in K$ relative to a `Fin r`-indexed
$\mathbb{Z}/2\mathbb{Z}$-basis `B`. -/
noncomputable def elemToBasisVec {r : ℕ} {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (x : K) : Fin r → Bool :=
  fun i ↦ zmod2ToBool (B.equivFun x i)

/-- Definitional unfolding of `Computability.elemToBasisVec`. -/
lemma elemToBasisVec_def {r : ℕ} {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (x : K) (i : Fin r) :
    elemToBasisVec B x i = zmod2ToBool (B.equivFun x i) := rfl

/-- `basisVecToElem B (elemToBasisVec B x) = x`. -/
@[simp] lemma basisVecToElem_elemToBasisVec {r : ℕ} {K : Type*} [AddCommGroup K]
    [Module (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K) (x : K) :
    basisVecToElem B (elemToBasisVec B x) = x := by
  simp only [basisVecToElem, elemToBasisVec, boolBit_zmod2ToBool, Module.Basis.equivFun_apply]
  exact B.sum_repr x

/-- `elemToBasisVec B (basisVecToElem B v) = v`. -/
@[simp] lemma elemToBasisVec_basisVecToElem {r : ℕ} {K : Type*} [AddCommGroup K]
    [Module (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K) (v : Fin r → Bool) :
    elemToBasisVec B (basisVecToElem B v) = v := by
  ext i
  simp only [elemToBasisVec, basisVecToElem, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    Module.Basis.equivFun_self, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, zmod2ToBool_boolBit]

/-- Multi-output De Morgan circuit implementing any $\mathbb{Z}/2\mathbb{Z}$-linear map
$L : (\mathrm{Fin}\, m \to K) \to_{\mathbb{Z}/2\mathbb{Z}} (\mathrm{Fin}\, p \to K)$ in coordinate
bits relative to basis `B`, using at most $4 p m r^2$ gates. -/
noncomputable def algebraLinearCircuit {r m p : ℕ} {K : Type*} [AddCommGroup K]
    [Module (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K)
    (L : (Fin m → K) →ₗ[ZMod 2] (Fin p → K)) :
    BooleanCircuit.MultiCircuit (Fin m × Fin r) (Fin p × Fin r) :=
  ((zmodTwoLinearCircuit (Matrix.of fun outIdx inIdx ↦
      B.equivFun (L (Pi.single (finProdFinEquiv.symm inIdx).1 (B (finProdFinEquiv.symm inIdx).2))
        (finProdFinEquiv.symm outIdx).1) (finProdFinEquiv.symm outIdx).2)).mapInput
      finProdFinEquiv.symm).mapOutput finProdFinEquiv

/-- `algebraLinearCircuit B L` has gate size at most $4 p m r^2$. -/
lemma size_algebraLinearCircuit_le {r m p : ℕ} {K : Type*} [AddCommGroup K]
    [Module (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K)
    (L : (Fin m → K) →ₗ[ZMod 2] (Fin p → K)) :
    (algebraLinearCircuit B L).size ≤ 4 * p * m * r ^ 2 := by
  simp only [algebraLinearCircuit, BooleanCircuit.MultiCircuit.size_mapOutput,
    BooleanCircuit.MultiCircuit.size_mapInput]
  calc (zmodTwoLinearCircuit _).size ≤ 4 * (p * r) * (m * r) := size_zmodTwoLinearCircuit_le _
    _ = 4 * p * m * r ^ 2 := by ring

/-- `algebraLinearCircuit B L` computes
`elemToBasisVec B (L (fun i ↦ basisVecToElem B (v i)) j)`. -/
lemma eval_algebraLinearCircuit {r m p : ℕ} {K : Type*} [AddCommGroup K]
    [Module (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K)
    (L : (Fin m → K) →ₗ[ZMod 2] (Fin p → K))
    (v : Fin m × Fin r → Bool) (j : Fin p) (u : Fin r) :
    (algebraLinearCircuit B L).eval v (j, u) =
      elemToBasisVec B (L (fun i ↦ basisVecToElem B (fun t ↦ v (i, t))) j) u := by
  simp only [algebraLinearCircuit, BooleanCircuit.MultiCircuit.eval_mapOutput,
    BooleanCircuit.MultiCircuit.eval_mapInput, eval_zmodTwoLinearCircuit, Matrix.of_apply,
    Equiv.symm_apply_apply, elemToBasisVec]
  congr 1
  have hvec : (fun i : Fin m ↦ basisVecToElem B (fun t ↦ v (i, t))) =
      ∑ i : Fin m, ∑ t : Fin r, boolBit (ZMod 2) (v (i, t)) • Pi.single i (B t) := by
    ext i'
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i']
    · simp [basisVecToElem]
    · intro i _ hii'
      exact Finset.sum_eq_zero fun t _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hii')]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i'))
  rw [hvec, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
  have hinner : ∀ i : Fin m,
      B.equivFun (L (∑ t : Fin r, boolBit (ZMod 2) (v (i, t)) • Pi.single i (B t)) j) u =
        ∑ t : Fin r, B.equivFun (L (Pi.single i (B t)) j) u * boolBit (ZMod 2) (v (i, t)) := by
    intro i
    rw [map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm
    (fun inIdx ↦ B.equivFun (L (Pi.single (finProdFinEquiv.symm inIdx).1
      (B (finProdFinEquiv.symm inIdx).2)) j) u *
      boolBit (ZMod 2) (v (finProdFinEquiv.symm inIdx)))
    (fun it ↦ B.equivFun (L (Pi.single it.1 (B it.2)) j) u * boolBit (ZMod 2) (v (it.1, it.2)))
    fun idx ↦ ?_
  simp only [Prod.mk.eta]

/-- Multi-output De Morgan circuit computing multiplication `(x, y) ↦ x * y` in any commutative
$\mathbb{Z}/2\mathbb{Z}$-algebra $K$ with a `Fin r`-basis `B`, using at most $r^2 + 4 r^3$ gates. -/
noncomputable def algebraMulCircuit {r : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) :
    BooleanCircuit.MultiCircuit (Fin r ⊕ Fin r) (Fin r) :=
  zmodTwoBilinearCircuit fun k i j ↦ B.equivFun (B i * B j) k

/-- `algebraMulCircuit B` has gate size at most $r^2 + 4 r^3$. -/
lemma size_algebraMulCircuit_le {r : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) :
    (algebraMulCircuit B).size ≤ r ^ 2 + 4 * r ^ 3 := by
  calc (algebraMulCircuit B).size ≤ r * r + 4 * r * (r * r) := size_zmodTwoBilinearCircuit_le _
    _ = r ^ 2 + 4 * r ^ 3 := by ring

/-- `algebraMulCircuit B` computes
`elemToBasisVec B (basisVecToElem B vx * basisVecToElem B vy)`. -/
lemma eval_algebraMulCircuit {r : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (vx vy : Fin r → Bool) (k : Fin r) :
    (algebraMulCircuit B).eval (Sum.elim vx vy) k =
      elemToBasisVec B (basisVecToElem B vx * basisVecToElem B vy) k := by
  rw [algebraMulCircuit, eval_zmodTwoBilinearCircuit, elemToBasisVec]
  congr 1
  simp only [basisVecToElem, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : boolBit (ZMod 2) (vx i) • B i * boolBit (ZMod 2) (vy j) • B j =
      (boolBit (ZMod 2) (vx i) * boolBit (ZMod 2) (vy j)) • (B i * B j) := by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  rw [hmul, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Fair-Coin-Flip Randomized Multi-Output De Morgan Circuits and Amplification -/

/-- Joint fair-coin-flip randomized De Morgan circuit complexity: $f$ has randomized multi-circuit
size at most $G$ with joint error at most $\varepsilon \ge 0$ if there exist $m \in \mathbb{N}$ and
`C : MultiCircuit (α ⊕ Fin m) β` of size at most $G$ such that on every input $x$, the outer
measure under `uniformPMF (Fin m → Bool)` of `{r | C.eval (Sum.elim x r) ≠ f x}` has real value at
most $\varepsilon$. -/
def HasRandMultiCircuitSize {α β : Type*} (f : (α → Bool) → (β → Bool))
    (G : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ (m : ℕ) (C : BooleanCircuit.MultiCircuit (α ⊕ Fin m) β),
    C.size ≤ G ∧ ∀ x : α → Bool,
      ((uniformPMF (Fin m → Bool)).toOuterMeasure
        {r | C.eval (Sum.elim x r) ≠ f x}).toReal ≤ ε

/-- Coordinatewise fair-coin-flip randomized De Morgan circuit complexity: on every input $x$ and
every individual output coordinate $b \in \beta$, `C.eval (Sum.elim x r) b ≠ f x b` has probability
at most $\varepsilon \ge 0$ over `uniformPMF (Fin m → Bool)`. -/
def HasPointwiseRandMultiCircuitSize {α β : Type*} (f : (α → Bool) → (β → Bool))
    (G : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ (m : ℕ) (C : BooleanCircuit.MultiCircuit (α ⊕ Fin m) β),
    C.size ≤ G ∧ ∀ (x : α → Bool) (b : β),
      ((uniformPMF (Fin m → Bool)).toOuterMeasure
        {r | C.eval (Sum.elim x r) b ≠ f x b}).toReal ≤ ε

/-- Single-output specialization of `HasRandMultiCircuitSize`. -/
def HasRandCircuitSize {α : Type*} (f : (α → Bool) → Bool) (G : ℕ) (ε : ℝ) : Prop :=
  HasRandMultiCircuitSize (fun x (_ : Unit) ↦ f x) G ε

/-- Definitional unfolding of `Computability.HasRandCircuitSize`. -/
lemma hasRandCircuitSize_def {α : Type*} (f : (α → Bool) → Bool) (G : ℕ) (ε : ℝ) :
    HasRandCircuitSize f G ε = HasRandMultiCircuitSize (fun x (_ : Unit) ↦ f x) G ε := rfl

/-- Finite-cardinality formula for the `toReal` outer measure of any event $S$ under
`uniformPMF (Fin m → Bool)`. -/
lemma toReal_toOuterMeasure_uniformCoin (m : ℕ) (S : Set (Fin m → Bool))
    [DecidablePred (· ∈ S)] :
    ((uniformPMF (Fin m → Bool)).toOuterMeasure S).toReal =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) / (2 ^ m : ℝ) := by
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum : (∑ r : Fin m → Bool, S.indicator (uniformPMF (Fin m → Bool)) r) =
      ((Finset.univ.filter (· ∈ S)).card : ℝ≥0∞) * ((Fintype.card (Fin m → Bool) : ℝ≥0∞)⁻¹) := by
    have hind : ∀ r : Fin m → Bool,
        S.indicator (uniformPMF (Fin m → Bool)) r =
          if r ∈ S then (Fintype.card (Fin m → Bool) : ℝ≥0∞)⁻¹ else 0 := by
      intro r
      by_cases hr : r ∈ S <;> simp [Set.indicator, hr, uniformPMF_apply]
    simp_rw [hind]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_mul_inv]

/-- Monotonicity of `HasRandMultiCircuitSize` in both gate size and error bound. -/
lemma HasRandMultiCircuitSize.mono {α β : Type*} {f : (α → Bool) → (β → Bool)}
    {G₁ G₂ : ℕ} {ε₁ ε₂ : ℝ} (h : HasRandMultiCircuitSize f G₁ ε₁)
    (hG : G₁ ≤ G₂) (hε : ε₁ ≤ ε₂) : HasRandMultiCircuitSize f G₂ ε₂ := by
  rcases h with ⟨hε₁, m, C, hsize, herr⟩
  exact ⟨hε₁.trans hε, m, C, hsize.trans hG, fun x ↦ (herr x).trans hε⟩

/-- Joint randomized circuit complexity implies coordinatewise randomized circuit complexity with
the same gate size and error bound. -/
lemma HasRandMultiCircuitSize.to_pointwise {α β : Type*} {f : (α → Bool) → (β → Bool)}
    {G : ℕ} {ε : ℝ} (h : HasRandMultiCircuitSize f G ε) :
    HasPointwiseRandMultiCircuitSize f G ε := by
  classical
  rcases h with ⟨hε, m, C, hs, herr⟩
  refine ⟨hε, m, C, hs, fun x b ↦ ( ?_ : _ ≤ _ ).trans (herr x)⟩
  rw [toReal_toOuterMeasure_uniformCoin, toReal_toOuterMeasure_uniformCoin]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun r hr ↦ ?_))
    (by positivity)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hr ⊢
  intro heq
  exact hr (congrFun heq b)

/-- Every deterministic `MultiCircuit` of size at most $G$ gives a zero-error randomized circuit of
size at most $G$. -/
lemma HasRandMultiCircuitSize.of_det {α β : Type*} {f : (α → Bool) → (β → Bool)} {G : ℕ}
    (h : BooleanCircuit.HasMultiCircuitSize f G) : HasRandMultiCircuitSize f G 0 := by
  classical
  rcases h with ⟨C, hs, hc⟩
  refine ⟨le_rfl, 0, C.mapInput Sum.inl, (C.size_mapInput Sum.inl).trans_le hs, fun x ↦ ?_⟩
  rw [toReal_toOuterMeasure_uniformCoin]
  have hempty : (Finset.univ.filter fun r : Fin 0 → Bool ↦
      (C.mapInput Sum.inl).eval (Sum.elim x r) ≠ f x) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    ext b
    rw [BooleanCircuit.MultiCircuit.eval_mapInput]
    exact congrFun (hc x) b
  change ((Finset.univ.filter fun r : Fin 0 → Bool ↦
    (C.mapInput Sum.inl).eval (Sum.elim x r) ≠ f x).card : ℝ) / (2 ^ 0 : ℝ) ≤ 0
  rw [hempty]
  simp

/-- Zero-error collapse: `HasRandMultiCircuitSize f G 0` holds if and only if `f` has a
deterministic `MultiCircuit` of gate size at most $G$. -/
theorem hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize {α β : Type*}
    (f : (α → Bool) → (β → Bool)) (G : ℕ) :
    HasRandMultiCircuitSize f G 0 ↔ BooleanCircuit.HasMultiCircuitSize f G := by
  constructor
  · rintro ⟨_, m, C, hsize, herr⟩
    classical
    let C₀ : BooleanCircuit.MultiCircuit α β :=
      ((BooleanCircuit.MultiCircuit.relabel id).pair
        (BooleanCircuit.MultiCircuit.constBool fun _ : Fin m ↦ false)).comp C
    refine ⟨C₀, by simpa [C₀] using hsize, fun x ↦ ?_⟩
    have h0 := herr x
    rw [toReal_toOuterMeasure_uniformCoin] at h0
    have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    let Bad := Finset.univ.filter fun r : Fin m → Bool ↦
      r ∈ ({r | C.eval (Sum.elim x r) ≠ f x} : Set (Fin m → Bool))
    have hcard_le : (Bad.card : ℝ) ≤ 0 := by
      have hdiv := (div_le_iff₀ hpos).mp h0
      linarith
    have hempty : Bad = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hcard_le))
    have hnot : (fun _ : Fin m ↦ false) ∉ Bad := by
      rw [hempty]; exact Finset.notMem_empty _
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred, not_not] at hnot
    ext b
    simp only [C₀, BooleanCircuit.MultiCircuit.eval_comp]
    have heval : ((BooleanCircuit.MultiCircuit.relabel id).pair
        (BooleanCircuit.MultiCircuit.constBool fun _ : Fin m ↦ false)).eval x =
        Sum.elim x (fun _ : Fin m ↦ false) := by
      ext s
      cases s with
      | inl a => simp
      | inr j => simp
    rw [heval, hnot]
  · exact HasRandMultiCircuitSize.of_det

/-- Post-composing a randomized multi-circuit with a deterministic `MultiCircuit` adds gate sizes
and preserves the error bound. -/
lemma HasRandMultiCircuitSize.comp_det_right {α β γ : Type*}
    {f : (α → Bool) → (β → Bool)} {G : ℕ} {ε : ℝ}
    (hf : HasRandMultiCircuitSize f G ε) (C₂ : BooleanCircuit.MultiCircuit β γ) :
    HasRandMultiCircuitSize (fun x ↦ C₂.eval (f x)) (G + C₂.size) ε := by
  classical
  rcases hf with ⟨hε, m, C₁, hs₁, herr⟩
  refine ⟨hε, m, C₁.comp C₂, by simp only [BooleanCircuit.MultiCircuit.size_comp]; omega,
    fun x ↦ ( ?_ : _ ≤ _ ).trans (herr x)⟩
  rw [toReal_toOuterMeasure_uniformCoin, toReal_toOuterMeasure_uniformCoin]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun r hr ↦ ?_))
    (by positivity)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hr ⊢
  intro heq
  apply hr
  ext c
  rw [BooleanCircuit.MultiCircuit.eval_comp, heq]

/-- Pre-composing a randomized multi-circuit with a deterministic `MultiCircuit` adds gate sizes
and preserves the error bound. -/
lemma HasRandMultiCircuitSize.comp_det_left {α₀ α β : Type*}
    {f : (α → Bool) → (β → Bool)} {G : ℕ} {ε : ℝ}
    (C₀ : BooleanCircuit.MultiCircuit α₀ α) (hf : HasRandMultiCircuitSize f G ε) :
    HasRandMultiCircuitSize (fun x ↦ f (C₀.eval x)) (C₀.size + G) ε := by
  rcases hf with ⟨hε, m, C₁, hs₁, herr⟩
  let C_in : BooleanCircuit.MultiCircuit (α₀ ⊕ Fin m) (α ⊕ Fin m) :=
    ((C₀.mapInput Sum.inl).pair (BooleanCircuit.MultiCircuit.relabel Sum.inr))
  refine ⟨hε, m, C_in.comp C₁, ?_, fun x ↦ ?_⟩
  · simp only [BooleanCircuit.MultiCircuit.size_comp, C_in, BooleanCircuit.MultiCircuit.size_pair,
      BooleanCircuit.MultiCircuit.size_mapInput, BooleanCircuit.MultiCircuit.size_relabel, add_zero]
    omega
  · have hrewrite : {r : Fin m → Bool | (C_in.comp C₁).eval (Sum.elim x r) ≠ f (C₀.eval x)} =
        {r : Fin m → Bool | C₁.eval (Sum.elim (C₀.eval x) r) ≠ f (C₀.eval x)} := by
      ext r
      simp only [Set.mem_ofPred]
      have hev : (C_in.comp C₁).eval (Sum.elim x r) = C₁.eval (Sum.elim (C₀.eval x) r) := by
        ext b
        rw [BooleanCircuit.MultiCircuit.eval_comp]
        congr 1; ext s
        cases s with
        | inl a => simp [C_in]
        | inr j => simp [C_in]
      rw [hev]
    rw [hrewrite]
    exact herr (C₀.eval x)

/-- Splits a `(m₁ + m₂)`-bit coin tape into its `m₁`-bit prefix and `m₂`-bit suffix. -/
def splitCoinsEquiv (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) where
  toFun r := (fun i ↦ r (Fin.castAdd m₂ i), fun j ↦ r (Fin.natAdd m₁ j))
  invFun p k := if hk : k.val < m₁ then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m₁, by omega⟩
  left_inv r := by
    ext k
    by_cases hk : k.val < m₁
    · simp [hk, Fin.castAdd]
    · simp only [hk, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
  right_inv p := by
    rcases p with ⟨r₁, r₂⟩
    ext i
    · simp [Fin.castAdd]
    · have hnot : ¬ m₁ + i.val < m₁ := by omega
      simp [Fin.natAdd, hnot]

/-- Parallel product union bound: running two randomized multi-circuits on disjoint coin blocks sums
their gate sizes and sums their error bounds. -/
theorem HasRandMultiCircuitSize.prod_union {α β₁ β₂ : Type*}
    {f₁ : (α → Bool) → (β₁ → Bool)} {f₂ : (α → Bool) → (β₂ → Bool)}
    {G₁ G₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h₁ : HasRandMultiCircuitSize f₁ G₁ ε₁) (h₂ : HasRandMultiCircuitSize f₂ G₂ ε₂) :
    HasRandMultiCircuitSize (fun x ↦ Sum.elim (f₁ x) (f₂ x)) (G₁ + G₂) (ε₁ + ε₂) := by
  classical
  rcases h₁ with ⟨hε₁, m₁, C₁, hs₁, herr₁⟩
  rcases h₂ with ⟨hε₂, m₂, C₂, hs₂, herr₂⟩
  let C : BooleanCircuit.MultiCircuit (α ⊕ Fin (m₁ + m₂)) (β₁ ⊕ β₂) :=
    (C₁.mapInput (Sum.map id (Fin.castAdd m₂))).pair
      (C₂.mapInput (Sum.map id (Fin.natAdd m₁)))
  refine ⟨by linarith, m₁ + m₂, C, ?_, fun x ↦ ?_⟩
  · simp only [C, BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapInput]
    omega
  · rw [toReal_toOuterMeasure_uniformCoin]
    let S₁ : Set (Fin m₁ → Bool) := {r₁ | C₁.eval (Sum.elim x r₁) ≠ f₁ x}
    let S₂ : Set (Fin m₂ → Bool) := {r₂ | C₂.eval (Sum.elim x r₂) ≠ f₂ x}
    let Bad₁ : Finset (Fin m₁ → Bool) := Finset.univ.filter (· ∈ S₁)
    let Bad₂ : Finset (Fin m₂ → Bool) := Finset.univ.filter (· ∈ S₂)
    let BadAll : Finset (Fin (m₁ + m₂) → Bool) :=
      Finset.univ.filter (· ∈ ({r | C.eval (Sum.elim x r) ≠ Sum.elim (f₁ x) (f₂ x)} : Set _))
    have hsub : BadAll.card ≤ Bad₁.card * 2 ^ m₂ + 2 ^ m₁ * Bad₂.card := by
      let U : Finset ((Fin m₁ → Bool) × (Fin m₂ → Bool)) :=
        (Bad₁ ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Bad₂)
      have hinj : BadAll.map (splitCoinsEquiv m₁ m₂).toEmbedding ⊆ U := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨r, hr, rfl⟩
        dsimp only [Equiv.toEmbedding_apply]
        have hne : C.eval (Sum.elim x r) ≠ Sum.elim (f₁ x) (f₂ x) :=
          (Finset.mem_filter.mp hr).2
        by_contra hnot
        simp only [U, Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and, and_true,
          not_or, Bad₁, Bad₂, S₁, S₂, Finset.mem_filter, Set.mem_ofPred, not_not] at hnot
        apply hne
        ext s
        cases s with
        | inl b₁ =>
          simp only [C, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
            BooleanCircuit.MultiCircuit.eval_mapInput]
          have hcomp₁ : Sum.elim x r ∘ Sum.map id (Fin.castAdd m₂) =
              Sum.elim x (splitCoinsEquiv m₁ m₂ r).1 := by
            ext z; cases z <;> rfl
          rw [hcomp₁, hnot.1]
        | inr b₂ =>
          simp only [C, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
            BooleanCircuit.MultiCircuit.eval_mapInput]
          have hcomp₂ : Sum.elim x r ∘ Sum.map id (Fin.natAdd m₁) =
              Sum.elim x (splitCoinsEquiv m₁ m₂ r).2 := by
            ext z; cases z <;> rfl
          rw [hcomp₂, hnot.2]
      calc BadAll.card
          = (BadAll.map (splitCoinsEquiv m₁ m₂).toEmbedding).card := (Finset.card_map _).symm
        _ ≤ U.card := Finset.card_le_card hinj
        _ ≤ (Bad₁ ×ˢ (Finset.univ : Finset (Fin m₂ → Bool))).card +
              ((Finset.univ : Finset (Fin m₁ → Bool)) ×ˢ Bad₂).card := Finset.card_union_le _ _
        _ = Bad₁.card * 2 ^ m₂ + 2 ^ m₁ * Bad₂.card := by simp [Finset.card_product]
    have hb₁ := herr₁ x
    have hb₂ := herr₂ x
    rw [toReal_toOuterMeasure_uniformCoin] at hb₁ hb₂
    have hpow₁ : (2 : ℝ) ^ m₁ ≠ 0 := by positivity
    have hpow₂ : (2 : ℝ) ^ m₂ ≠ 0 := by positivity
    change (BadAll.card : ℝ) / (2 ^ (m₁ + m₂) : ℝ) ≤ ε₁ + ε₂
    calc (BadAll.card : ℝ) / (2 ^ (m₁ + m₂) : ℝ)
        ≤ ((Bad₁.card * 2 ^ m₂ + 2 ^ m₁ * Bad₂.card : ℕ) : ℝ) / (2 ^ (m₁ + m₂) : ℝ) := by
          gcongr
      _ = (Bad₁.card : ℝ) / (2 ^ m₁ : ℝ) + (Bad₂.card : ℝ) / (2 ^ m₂ : ℝ) := by
          push_cast
          rw [pow_add, add_div, mul_div_mul_right _ _ hpow₂, mul_div_mul_left _ _ hpow₁]
      _ ≤ ε₁ + ε₂ := add_le_add hb₁ hb₂

/-- Indexed tuple union bound: bundling `k` randomized multi-circuits on independent coin blocks
sums their gate sizes and sums their error bounds. -/
theorem HasRandMultiCircuitSize.finTuple_union {α β : Type*} :
    {k : ℕ} → {F : Fin k → (α → Bool) → (β → Bool)} → {G : Fin k → ℕ} → {ε : Fin k → ℝ} →
    (∀ i, HasRandMultiCircuitSize (F i) (G i) (ε i)) →
    HasRandMultiCircuitSize (fun x (p : Fin k × β) ↦ F p.1 x p.2)
      (∑ i : Fin k, G i) (∑ i : Fin k, ε i)
  | 0, F, _, _, _ => by
    classical
    let C₀ : BooleanCircuit.MultiCircuit (α ⊕ Fin 0) (Fin 0 × β) :=
      BooleanCircuit.MultiCircuit.ofWireMap fun p ↦ Fin.elim0 p.1
    refine ⟨by simp, 0, C₀, by simp [C₀], fun x ↦ ?_⟩
    rw [toReal_toOuterMeasure_uniformCoin]
    have hempty : (Finset.univ.filter fun r : Fin 0 → Bool ↦
        C₀.eval (Sum.elim x r) ≠ (fun p : Fin 0 × β ↦ F p.1 x p.2)) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      ext p; exact Fin.elim0 p.1
    change ((Finset.univ.filter fun r : Fin 0 → Bool ↦
      C₀.eval (Sum.elim x r) ≠ (fun p : Fin 0 × β ↦ F p.1 x p.2)).card : ℝ) / (2 ^ 0 : ℝ) ≤ 0
    rw [hempty]; simp
  | k + 1, F, G, ε, hF => by
    have hprev := HasRandMultiCircuitSize.finTuple_union (fun i : Fin k ↦ hF i.castSucc)
    have hlast := hF (Fin.last k)
    have hprod := hprev.prod_union hlast
    let C_reidx : BooleanCircuit.MultiCircuit ((Fin k × β) ⊕ β) (Fin (k + 1) × β) :=
      (BooleanCircuit.MultiCircuit.relabel id).mapOutput fun p : Fin (k + 1) × β ↦
        if h : p.1.val < k then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2
    have hcomp := hprod.comp_det_right C_reidx
    have hfun : (fun x ↦ C_reidx.eval
        (Sum.elim (fun p : Fin k × β ↦ F p.1.castSucc x p.2) (F (Fin.last k) x))) =
        (fun x (p : Fin (k + 1) × β) ↦ F p.1 x p.2) := by
      ext x ⟨i, b⟩
      simp only [C_reidx, BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_relabel, Function.comp_apply, id_eq]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte, Sum.elim_inl]
        have heq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [heq]
      · have hilast : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        simp only [hi, ↓reduceDIte, Sum.elim_inr]
        rw [hilast]
    rw [hfun] at hcomp
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact hcomp.mono (by simp [C_reidx]) le_rfl

private lemma finset_card_filter_add_not {ι : Type*} (s : Finset ι)
    (P : ι → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter fun i ↦ ¬ P i).card = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    by_cases hP : P a
    · have ha1 : a ∉ u.filter P := fun hm ↦ ha (Finset.mem_filter.mp hm).1
      simp only [Finset.filter_insert, hP, not_true_eq_false, ↓reduceIte,
        Finset.card_insert_of_notMem ha1]
      omega
    · have ha2 : a ∉ u.filter (fun i ↦ ¬ P i) := fun hm ↦ ha (Finset.mem_filter.mp hm).1
      simp only [Finset.filter_insert, hP, not_false_eq_true, ↓reduceIte,
        Finset.card_insert_of_notMem ha2]
      omega

private lemma majority_bad_card_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Bad : Finset Ω) (hBad : 3 * Bad.card ≤ Fintype.card Ω) (t : ℕ) :
    10 ^ (t + 1) *
      (Finset.univ.filter fun ω : Fin (2 * t + 1) → Ω ↦
        t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) ↦ ω i ∈ Bad).card).card ≤
      9 ^ (t + 1) * (Fintype.card Ω) ^ (2 * t + 1) := by
  let L := 2 * t + 1
  let wt : Ω → ℕ := fun a ↦ if a ∈ Bad then 5 else 3
  have hwt_sum : 3 * (∑ a : Ω, wt a) ≤ 11 * Fintype.card Ω := by
    have hsplit : (∑ a : Ω, wt a) =
        5 * Bad.card + 3 * (Finset.univ.filter fun a : Ω ↦ a ∉ Bad).card := by
      dsimp only [wt]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hfilt : (Finset.univ.filter fun a : Ω ↦ a ∈ Bad) = Bad := by ext a; simp
      rw [hfilt]; ring
    have hpart := finset_card_filter_add_not (Finset.univ : Finset Ω) (fun a ↦ a ∈ Bad)
    have hfilt : (Finset.univ.filter fun a : Ω ↦ a ∈ Bad) = Bad := by ext a; simp
    rw [hfilt, Finset.card_univ] at hpart
    omega
  let MajBad := Finset.univ.filter fun ω : Fin L → Ω ↦
    t + 1 ≤ (Finset.univ.filter fun i : Fin L ↦ ω i ∈ Bad).card
  have hwt_low : ∀ ω ∈ MajBad, 5 * 15 ^ t ≤ ∏ i : Fin L, wt (ω i) := by
    intro ω hω
    have hk : t + 1 ≤ (Finset.univ.filter fun i : Fin L ↦ ω i ∈ Bad).card :=
      (Finset.mem_filter.mp hω).2
    let k := (Finset.univ.filter fun i : Fin L ↦ ω i ∈ Bad).card
    have hpart := finset_card_filter_add_not (Finset.univ : Finset (Fin L))
      (fun i ↦ ω i ∈ Bad)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hprod : (∏ i : Fin L, wt (ω i)) =
        5 ^ k * 3 ^ (Finset.univ.filter fun i : Fin L ↦ ω i ∉ Bad).card := by
      dsimp only [wt, k]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    rw [hprod]
    have hrem : (Finset.univ.filter fun i : Fin L ↦ ω i ∉ Bad).card = L - k := by
      omega
    rw [hrem]
    have hk_decomp : k = (t + 1) + (k - (t + 1)) := by omega
    calc 5 * 15 ^ t
        = 5 ^ (t + 1) * 3 ^ t := by
            rw [show (15 : ℕ) = 5 * 3 by norm_num, mul_pow]; ring
      _ = 5 ^ (t + 1) * (3 ^ (k - (t + 1)) * 3 ^ (L - k)) := by
            rw [← pow_add]
            congr 2
            omega
      _ ≤ 5 ^ (t + 1) * (5 ^ (k - (t + 1)) * 3 ^ (L - k)) := by
            gcongr; omega
      _ = 5 ^ k * 3 ^ (L - k) := by
            rw [← mul_assoc, ← pow_add, ← hk_decomp]
  have hmgf : (5 * 15 ^ t) * MajBad.card ≤ (∑ a : Ω, wt a) ^ L := by
    calc (5 * 15 ^ t) * MajBad.card
        = ∑ _ω ∈ MajBad, 5 * 15 ^ t := by simp [mul_comm]
      _ ≤ ∑ ω ∈ MajBad, ∏ i : Fin L, wt (ω i) := Finset.sum_le_sum hwt_low
      _ ≤ ∑ ω : Fin L → Ω, ∏ i : Fin L, wt (ω i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = (∏ _i : Fin L, ∑ a : Ω, wt a) := (Fintype.prod_sum (fun _ a ↦ wt a)).symm
      _ = (∑ a : Ω, wt a) ^ L := by simp
  have hscale : 15 * 135 ^ t * MajBad.card ≤ 11 * 121 ^ t * (Fintype.card Ω) ^ L := by
    have h3 : 3 ^ L * ((5 * 15 ^ t) * MajBad.card) = 15 * 135 ^ t * MajBad.card := by
      dsimp only [L]
      rw [pow_add, pow_mul, show 3 ^ 2 = 9 by norm_num, pow_one]
      have h9 : 9 ^ t * 15 ^ t = 135 ^ t := by rw [← mul_pow]; norm_num
      calc 9 ^ t * 3 * (5 * 15 ^ t * MajBad.card)
          = 15 * (9 ^ t * 15 ^ t) * MajBad.card := by ring
        _ = 15 * 135 ^ t * MajBad.card := by rw [h9]
    have h11 : (11 * Fintype.card Ω) ^ L = 11 * 121 ^ t * (Fintype.card Ω) ^ L := by
      rw [mul_pow]
      have h11p : 11 ^ L = 11 * 121 ^ t := by
        dsimp only [L]
        rw [pow_add, pow_mul, show 11 ^ 2 = 121 by norm_num, pow_one, mul_comm]
      rw [h11p]
    calc 15 * 135 ^ t * MajBad.card
        = 3 ^ L * ((5 * 15 ^ t) * MajBad.card) := h3.symm
      _ ≤ 3 ^ L * (∑ a : Ω, wt a) ^ L := Nat.mul_le_mul_left _ hmgf
      _ = (3 * ∑ a : Ω, wt a) ^ L := (mul_pow _ _ _).symm
      _ ≤ (11 * Fintype.card Ω) ^ L := Nat.pow_le_pow_left hwt_sum L
      _ = 11 * 121 ^ t * (Fintype.card Ω) ^ L := h11
  have h10 : 10 ^ (t + 1) * (11 * 121 ^ t) ≤ 9 ^ (t + 1) * (15 * 135 ^ t) := by
    rw [pow_succ', pow_succ']
    have hbase : 10 * 11 ≤ 9 * 15 := by norm_num
    have hstep : (10 * 121) ^ t ≤ (9 * 135) ^ t := Nat.pow_le_pow_left (by norm_num) t
    calc 10 * 10 ^ t * (11 * 121 ^ t)
        = (10 * 11) * (10 ^ t * 121 ^ t) := by ring
      _ = (10 * 11) * (10 * 121) ^ t := by rw [mul_pow]
      _ ≤ (9 * 15) * (9 * 135) ^ t := Nat.mul_le_mul hbase hstep
      _ = (9 * 15) * (9 ^ t * 135 ^ t) := by rw [mul_pow]
      _ = 9 * 9 ^ t * (15 * 135 ^ t) := by ring
  have hpos15 : 0 < 15 * 135 ^ t := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos15
  calc (15 * 135 ^ t) * (10 ^ (t + 1) * MajBad.card)
      = 10 ^ (t + 1) * (15 * 135 ^ t * MajBad.card) := by ring
    _ ≤ 10 ^ (t + 1) * (11 * 121 ^ t * (Fintype.card Ω) ^ L) :=
          Nat.mul_le_mul_left _ hscale
    _ = (10 ^ (t + 1) * (11 * 121 ^ t)) * (Fintype.card Ω) ^ L := by ring
    _ ≤ (9 ^ (t + 1) * (15 * 135 ^ t)) * (Fintype.card Ω) ^ L :=
          Nat.mul_le_mul_right _ h10
    _ = (15 * 135 ^ t) * (9 ^ (t + 1) * (Fintype.card Ω) ^ L) := by ring

/-- Coordinatewise majority-vote amplification: if $f$ has coordinatewise randomized circuit size
at most $G$ with single-trial error at most $1/3$, then running $2 t + 1$ independent copies and
taking coordinatewise majority votes yields a **joint** randomized multi-circuit for $f$ of gate
size at most $(2 t + 1) G + 2 |\beta| (2 t + 2)^2$ with joint error at most
$|\beta| \cdot (9 / 10)^{t+1}$. -/
theorem HasPointwiseRandMultiCircuitSize.amplify_majority {α β : Type*} [Fintype β]
    {f : (α → Bool) → (β → Bool)} {G : ℕ} {p_err : ℝ}
    (hf : HasPointwiseRandMultiCircuitSize f G p_err) (hp : p_err ≤ 1 / 3) (t : ℕ) :
    HasRandMultiCircuitSize f
      ((2 * t + 1) * G + 2 * Fintype.card β * (2 * t + 2) ^ 2)
      ((Fintype.card β : ℝ) * (9 / 10 : ℝ) ^ (t + 1)) := by
  classical
  rcases hf with ⟨_, m, C, hs, herr⟩
  let L := 2 * t + 1
  let eqCoins : Fin L × Fin m ≃ Fin (L * m) := finProdFinEquiv
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let trials : BooleanCircuit.MultiCircuit (α ⊕ Fin (L * m)) (Fin L × β) :=
    BooleanCircuit.MultiCircuit.finTuple fun i : Fin L ↦
      C.mapInput (Sum.map id (fun j : Fin m ↦ eqCoins (i, j)))
  let vote : BooleanCircuit.MultiCircuit (Fin L × β) β :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (Fintype.card β) ↦
      (BooleanCircuit.atLeastCircuit L (t + 1)).mapInput
        (fun i : Fin L ↦ (i, eβ.symm idx))).mapOutput eβ
  let C_amp : BooleanCircuit.MultiCircuit (α ⊕ Fin (L * m)) β := trials.comp vote
  refine ⟨by positivity, L * m, C_amp, ?_, fun x ↦ ?_⟩
  · simp only [C_amp, BooleanCircuit.MultiCircuit.size_comp, trials,
      BooleanCircuit.MultiCircuit.size_finTuple, BooleanCircuit.MultiCircuit.size_mapInput,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, vote,
      BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
      BooleanCircuit.Circuit.size_mapInput]
    have hvote : Fintype.card β * (BooleanCircuit.atLeastCircuit L (t + 1)).size ≤
        2 * Fintype.card β * (2 * t + 2) ^ 2 := by
      calc Fintype.card β * (BooleanCircuit.atLeastCircuit L (t + 1)).size
          ≤ Fintype.card β * (2 * (L + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (BooleanCircuit.size_atLeastCircuit_le L (t + 1))
        _ = 2 * Fintype.card β * (2 * t + 2) ^ 2 := by dsimp only [L]; ring
    have htr : L * C.size ≤ (2 * t + 1) * G := Nat.mul_le_mul_left L hs
    omega
  · rw [toReal_toOuterMeasure_uniformCoin]
    let unflatten : (Fin (L * m) → Bool) ≃ (Fin L → (Fin m → Bool)) :=
      { toFun := fun r i j ↦ r (eqCoins (i, j))
        invFun := fun ω k ↦ ω (eqCoins.symm k).1 (eqCoins.symm k).2
        left_inv := fun r ↦ by ext k; simp
        right_inv := fun ω ↦ by ext i j; simp }
    let BadSet : β → Set (Fin m → Bool) := fun b ↦ {r₀ | C.eval (Sum.elim x r₀) b ≠ f x b}
    let Bad : β → Finset (Fin m → Bool) := fun b ↦ Finset.univ.filter (· ∈ BadSet b)
    have hBad3 : ∀ b : β, 3 * (Bad b).card ≤ Fintype.card (Fin m → Bool) := by
      intro b
      have hb := (herr x b).trans hp
      rw [toReal_toOuterMeasure_uniformCoin] at hb
      have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hdiv : ((Bad b).card : ℝ) / (2 ^ m : ℝ) ≤ 1 / 3 := hb
      have hreal : 3 * ((Bad b).card : ℝ) ≤ (2 ^ m : ℝ) := by
        have hm := (div_le_iff₀ hpos).mp hdiv
        linarith
      have hnat : 3 * (Bad b).card ≤ 2 ^ m := by exact_mod_cast hreal
      simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hnat
    let MajBad : β → Finset (Fin L → (Fin m → Bool)) := fun b ↦
      Finset.univ.filter fun ω ↦
        t + 1 ≤ (Finset.univ.filter fun i : Fin L ↦ ω i ∈ Bad b).card
    let ErrAll : Finset (Fin (L * m) → Bool) :=
      Finset.univ.filter (· ∈ ({r | C_amp.eval (Sum.elim x r) ≠ f x} : Set _))
    have hsub : ErrAll.map unflatten.toEmbedding ⊆ Finset.univ.biUnion MajBad := by
      intro ω hω
      rcases Finset.mem_map.mp hω with ⟨r, hr, rfl⟩
      dsimp only [Equiv.toEmbedding_apply]
      have hne : C_amp.eval (Sum.elim x r) ≠ f x := (Finset.mem_filter.mp hr).2
      obtain ⟨b, hb_ne⟩ : ∃ b : β, C_amp.eval (Sum.elim x r) b ≠ f x b := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩
      let bits : Fin L → Bool := fun i ↦ C.eval (Sum.elim x (unflatten r i)) b
      have heval_b : C_amp.eval (Sum.elim x r) b =
          (BooleanCircuit.atLeastCircuit L (t + 1)).eval bits := by
        simp only [C_amp, BooleanCircuit.MultiCircuit.eval_comp, vote,
          BooleanCircuit.MultiCircuit.eval_mapOutput,
          BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
          BooleanCircuit.Circuit.eval_mapInput, Equiv.symm_apply_apply]
        congr 1; ext i
        simp only [Function.comp_apply, trials, BooleanCircuit.MultiCircuit.eval_finTuple,
          BooleanCircuit.MultiCircuit.eval_mapInput]
        congr 1; ext s; cases s <;> rfl
      rw [heval_b] at hb_ne
      cases hfx : f x b
      · rw [hfx] at hb_ne
        have htrue : (BooleanCircuit.atLeastCircuit L (t + 1)).eval bits = true := by
          cases h : (BooleanCircuit.atLeastCircuit L (t + 1)).eval bits
          · exact False.elim (hb_ne h)
          · rfl
        have hhw := (BooleanCircuit.eval_atLeastCircuit_eq_true_iff L (t + 1) bits).mp htrue
        refine hhw.trans (Finset.card_le_card fun i hi ↦ ?_)
        have hbi : bits i = true := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            change C.eval (Sum.elim x (unflatten r i)) b ≠ f x b
            rw [hfx]; dsimp only [bits] at hbi; rw [hbi]; simp⟩⟩
      · rw [hfx] at hb_ne
        have hlt : BooleanCircuit.hammingWeight bits < t + 1 := by
          by_contra hge
          exact hb_ne ((BooleanCircuit.eval_atLeastCircuit_eq_true_iff L (t + 1) bits).mpr
            (Nat.not_lt.mp hge))
        have hpart := finset_card_filter_add_not (Finset.univ : Finset (Fin L))
          (fun i ↦ bits i = true)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hhw_def : BooleanCircuit.hammingWeight bits =
            (Finset.univ.filter fun i : Fin L ↦ bits i = true).card := rfl
        rw [hhw_def] at hlt
        have hge_false : t + 1 ≤ (Finset.univ.filter fun i : Fin L ↦ ¬ bits i = true).card := by
          change (Finset.univ.filter fun i : Fin L ↦ bits i = true).card +
            (Finset.univ.filter fun i : Fin L ↦ ¬ bits i = true).card = 2 * t + 1 at hpart
          omega
        refine hge_false.trans (Finset.card_le_card fun i hi ↦ ?_)
        have hbi : bits i ≠ true := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            change C.eval (Sum.elim x (unflatten r i)) b ≠ f x b
            rw [hfx]; exact hbi⟩⟩
    have hcard_all :
        10 ^ (t + 1) * ErrAll.card ≤ Fintype.card β * (9 ^ (t + 1) * 2 ^ (L * m)) := by
      calc 10 ^ (t + 1) * ErrAll.card
          = 10 ^ (t + 1) * (ErrAll.map unflatten.toEmbedding).card := by rw [Finset.card_map]
        _ ≤ 10 ^ (t + 1) * (Finset.univ.biUnion MajBad).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ 10 ^ (t + 1) * ∑ b : β, (MajBad b).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ b : β, 10 ^ (t + 1) * (MajBad b).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _b : β, 9 ^ (t + 1) * (Fintype.card (Fin m → Bool)) ^ L :=
              Finset.sum_le_sum fun b _ ↦ majority_bad_card_le (Bad b) (hBad3 b) t
        _ = Fintype.card β * (9 ^ (t + 1) * 2 ^ (L * m)) := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm m L]
    have hreal : (10 ^ (t + 1) : ℝ) * (ErrAll.card : ℝ) ≤
        (Fintype.card β : ℝ) * ((9 ^ (t + 1) : ℝ) * (2 ^ (L * m) : ℝ)) := by
      exact_mod_cast hcard_all
    have hpos₁ : (0 : ℝ) < (2 ^ (L * m) : ℝ) := by positivity
    have hpos₂ : (0 : ℝ) < (10 ^ (t + 1) : ℝ) := by positivity
    change (ErrAll.card : ℝ) / (2 ^ (L * m) : ℝ) ≤
      (Fintype.card β : ℝ) * (9 / 10 : ℝ) ^ (t + 1)
    rw [div_le_iff₀ hpos₁]
    calc (ErrAll.card : ℝ)
        = ((10 ^ (t + 1) : ℝ) * (ErrAll.card : ℝ)) / (10 ^ (t + 1) : ℝ) := by
            rw [mul_div_cancel_left₀ _ hpos₂.ne']
      _ ≤ ((Fintype.card β : ℝ) * ((9 ^ (t + 1) : ℝ) * (2 ^ (L * m) : ℝ))) /
            (10 ^ (t + 1) : ℝ) := div_le_div_of_nonneg_right hreal hpos₂.le
      _ = (Fintype.card β : ℝ) * (9 / 10 : ℝ) ^ (t + 1) * (2 ^ (L * m) : ℝ) := by
            rw [div_pow]; ring

/-- Non-vacuity separation witness for `HasRandCircuitSize`: two-variable parity on `Fin 2 → Bool`
has zero-error randomized circuit size $4$ and does not have zero-error randomized circuit size
$0$. -/
lemma exists_hasRandCircuitSize_and_not :
    ∃ f : (Fin 2 → Bool) → Bool, HasRandCircuitSize f 4 0 ∧ ¬ HasRandCircuitSize f 0 0 := by
  refine ⟨fun v ↦ bne (v 0) (v 1), ?_, ?_⟩
  · rw [HasRandCircuitSize, hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize,
      BooleanCircuit.hasMultiCircuitSize_unit_iff_hasCircuitSize]
    exact ⟨BooleanCircuit.xorCircuit, BooleanCircuit.size_xorCircuit.le,
      BooleanCircuit.computes_xorCircuit⟩
  · rw [HasRandCircuitSize, hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize,
      BooleanCircuit.hasMultiCircuitSize_unit_iff_hasCircuitSize]
    exact BooleanCircuit.not_hasCircuitSize_xor_zero

end Computability
