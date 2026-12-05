module

public import PaperLib.LinearAlgebra.QuantumInformation.BarencoDecomposition

/-!
# Computational Basis Matrix Bridge, Takahashi Adder, and Gidney Increment Circuit

1. Big-endian computational basis equivalence `qubitIndexEquiv n : (Fin n → Bool) ≃ Fin (2 ^ n)`,
   isometry `qubitSpaceEquivFin n : QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))`,
   and matrix bridge `qubitOpToMatrix`.
2. Takahashi's 0-ancilla $2k$-qubit ripple-carry modular adder `takahashiAddCircuit k`
   ($\le 5k$ $\mathrm{CX}$, $\le 2k$ Toffoli, $0$ $H/Z/X$ gates).
3. Gidney's 1-dirty-ancilla $(n + 1)$-qubit increment circuit `incrementCircuit n` and its
   reverse `decrementCircuit n` (size and depth $\le 300 n$, exact dirty-ancilla invariance,
   and exact modular arithmetic semantics).

## References
- Y. Takahashi, S. Tani, and N. Kunihiro, *Quantum addition circuits and unbounded fan-out*,
  Quantum Inf. Comput. **10** (2010), 872–890.
- C. Gidney, *Constructing large increment gates* (2015); *Halving the cost of quantum addition*,
  Quantum **2** (2018), 74.
-/

public section

open scoped Matrix InnerProductSpace

namespace QuantumInformation

section BasisAndMatrixBridge

private def bigEndianVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.1) else 0

private lemma bigEndianVal_succ (n : ℕ) (x : Fin (n + 1) → Bool) :
    bigEndianVal (n + 1) x =
      2 * bigEndianVal n (fun i ↦ x i.castSucc) + (if x (Fin.last n) then 1 else 0) := by
  rw [bigEndianVal, Fin.sum_univ_castSucc, bigEndianVal, Finset.mul_sum]
  simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : n - i.1 = (n - 1 - i.1) + 1 := by omega
  cases x i.castSucc <;> simp [hi, pow_succ']

private lemma bigEndianVal_lt (n : ℕ) (x : Fin n → Bool) : bigEndianVal n x < 2 ^ n := by
  induction n with
  | zero => simp [bigEndianVal]
  | succ n ih =>
    rw [bigEndianVal_succ, pow_succ']; have hlt := ih (fun i ↦ x i.castSucc)
    cases x (Fin.last n) <;> simp <;> omega

private lemma bigEndianVal_testBit (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (bigEndianVal n x).testBit (n - 1 - i.1) = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [bigEndianVal_succ]; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
      cases x (Fin.last n) <;> simp [Nat.add_mod]
    · rw [show n + 1 - 1 - j.castSucc.1 = (n - 1 - j.1) + 1 by simp [Fin.val_castSucc]; omega,
        Nat.testBit_succ]
      have hdiv : (2 * bigEndianVal n (fun k ↦ x k.castSucc) +
          if x (Fin.last n) then 1 else 0) / 2 = bigEndianVal n (fun k ↦ x k.castSucc) := by
        cases x (Fin.last n) <;> simp; omega
      rw [hdiv]; exact ih (fun k ↦ x k.castSucc) j

private lemma bigEndianVal_of_testBit (n k : ℕ) (hk : k < 2 ^ n) :
    bigEndianVal n (fun i ↦ k.testBit (n - 1 - i.1)) = k := by
  induction n generalizing k with
  | zero => simp only [pow_zero] at hk; simp [bigEndianVal]; omega
  | succ n ih =>
    rw [bigEndianVal_succ]
    have hfun : (fun i : Fin n ↦ k.testBit (n + 1 - 1 - i.castSucc.1)) =
        (fun i : Fin n ↦ (k / 2).testBit (n - 1 - i.1)) := by
      ext i; rw [show n + 1 - 1 - i.castSucc.1 = (n - 1 - i.1) + 1 by
        simp [Fin.val_castSucc]; omega, Nat.testBit_succ]
    rw [hfun, ih (k / 2) (by rw [pow_succ'] at hk; omega)]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

/-- Big-endian computational basis encoding `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
def qubitIndexEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bigEndianVal n x, bigEndianVal_lt n x⟩
  invFun k i := k.1.testBit (n - 1 - i.1)
  left_inv x := funext fun i ↦ bigEndianVal_testBit n x i
  right_inv k := Fin.ext (bigEndianVal_of_testBit n k.1 k.isLt)

lemma qubitIndexEquiv_def (n : ℕ) (x : Fin n → Bool) :
    (qubitIndexEquiv n x).1 = ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.1) else 0 := by rfl

@[simp] lemma qubitIndexEquiv_symm_testBit (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    (qubitIndexEquiv n).symm k i = k.1.testBit (n - 1 - i.1) := by rfl

/-- Canonical linear isometric equivalence `QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))`. -/
noncomputable def qubitSpaceEquivFin (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitIndexEquiv n)

lemma qubitSpaceEquivFin_def (n : ℕ) :
    qubitSpaceEquivFin n = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitIndexEquiv n) := by rfl

@[simp] lemma qubitSpaceEquivFin_apply (n : ℕ) (ψ : QubitSpace n) (k : Fin (2 ^ n)) :
    (qubitSpaceEquivFin n ψ).ofLp k = ψ.ofLp ((qubitIndexEquiv n).symm k) := by rfl

@[simp] lemma qubitSpaceEquivFin_symm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin (2 ^ n)))
    (x : Fin n → Bool) : ((qubitSpaceEquivFin n).symm v).ofLp x = v.ofLp (qubitIndexEquiv n x) := by
  rw [qubitSpaceEquivFin_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

@[simp] lemma qubitSpaceEquivFin_ket (n : ℕ) (x : Fin n → Bool) :
    qubitSpaceEquivFin n (ket x) = EuclideanSpace.single (qubitIndexEquiv n x) 1 := by
  ext k; simp [ket_apply, EuclideanSpace.single, PiLp.single_apply, Equiv.symm_apply_eq]

/-- Matrix representation of a linear operator `T : QubitSpace n →ₗ[ℂ] QubitSpace n`. -/
noncomputable def qubitOpToMatrix {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦ (T (ket ((qubitIndexEquiv n).symm j))).ofLp ((qubitIndexEquiv n).symm i)

lemma qubitOpToMatrix_def {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpToMatrix T = Matrix.of fun i j ↦
      (T (ket ((qubitIndexEquiv n).symm j))).ofLp ((qubitIndexEquiv n).symm i) := by rfl

@[simp] lemma qubitOpToMatrix_apply {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (i j : Fin (2 ^ n)) : qubitOpToMatrix T i j =
      (T (ket ((qubitIndexEquiv n).symm j))).ofLp ((qubitIndexEquiv n).symm i) := by rfl

@[simp] lemma qubitOpToMatrix_id (n : ℕ) :
    qubitOpToMatrix (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n) = 1 := by
  ext i j; simp [Matrix.one_apply, ket_apply, (qubitIndexEquiv n).symm.injective.eq_iff]

@[simp] lemma qubitOpToMatrix_add {n : ℕ} (S T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpToMatrix (S + T) = qubitOpToMatrix S + qubitOpToMatrix T := by ext i j; simp

@[simp] lemma qubitOpToMatrix_smul {n : ℕ} (c : ℂ) (T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpToMatrix (c • T) = c • qubitOpToMatrix T := by ext i j; simp

lemma qubitOpToMatrix_comp {n : ℕ} (S T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpToMatrix (S ∘ₗ T) = qubitOpToMatrix S * qubitOpToMatrix T := by
  ext i j
  have hv : T (ket ((qubitIndexEquiv n).symm j)) = ∑ k : Fin (2 ^ n),
      (T (ket ((qubitIndexEquiv n).symm j))).ofLp ((qubitIndexEquiv n).symm k) •
        ket ((qubitIndexEquiv n).symm k) := by
    rw [Fintype.sum_equiv (qubitIndexEquiv n).symm _
      (fun y ↦ (T (ket ((qubitIndexEquiv n).symm j))).ofLp y • ket y) (fun _ ↦ rfl)]
    ext z; simp [ket_apply]
  rw [qubitOpToMatrix_apply, LinearMap.comp_apply]; conv_lhs => rw [hv]
  simp [map_sum, map_smul, Matrix.mul_apply, mul_comm]

lemma qubitOpToMatrix_symm {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    qubitOpToMatrix U.symm.toLinearMap = (qubitOpToMatrix U.toLinearMap)ᴴ := by
  ext i j
  change (U.symm (ket ((qubitIndexEquiv n).symm j))).ofLp ((qubitIndexEquiv n).symm i) =
    starRingEnd ℂ ((U (ket ((qubitIndexEquiv n).symm i))).ofLp ((qubitIndexEquiv n).symm j))
  rw [← inner_ket_left, ← inner_ket_left (x := (qubitIndexEquiv n).symm j),
    ← U.inner_map_eq_flip, inner_conj_symm]

lemma qubitOpToMatrix_unitary_mem_unitaryGroup {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    qubitOpToMatrix U.toLinearMap ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change qubitOpToMatrix U.toLinearMap * (qubitOpToMatrix U.toLinearMap)ᴴ = 1
  rw [← qubitOpToMatrix_symm, ← qubitOpToMatrix_comp,
    show U.toLinearMap ∘ₗ U.symm.toLinearMap = LinearMap.id by ext ψ; simp, qubitOpToMatrix_id]

lemma qubitOpToMatrix_ket_inner {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (x y : Fin n → Bool) :
    ⟪ket x, T (ket y)⟫_ℂ = qubitOpToMatrix T (qubitIndexEquiv n x) (qubitIndexEquiv n y) := by
  rw [inner_ket_left, qubitOpToMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end BasisAndMatrixBridge

section TakahashiAdder

private abbrev takA (k j : ℕ) (hj : j < k) : Fin (2 * k) := ⟨j, by omega⟩

private abbrev takB (k j : ℕ) (hj : j < k) : Fin (2 * k) := ⟨k + j, by omega⟩

private def takCXAB (k start : ℕ) : (m : ℕ) → m ≤ k → List (ElementaryGate (2 * k))
  | 0, _ => []
  | m + 1, hm => takCXAB k start m (by omega) ++
      if start ≤ m then [.cx (takA k m (by omega)) (takB k m (by omega))
        (by simp [Fin.ext_iff]; omega)] else []

private def takStage2 (k : ℕ) : (m : ℕ) → m ≤ k → List (ElementaryGate (2 * k))
  | 0, _ | 1, _ | 2, _ => []
  | m + 3, hm => [.cx (takA k (m + 1) (by omega)) (takA k (m + 2) (by omega))
      (by simp [Fin.ext_iff])] ++ takStage2 k (m + 2) (by omega)

private def takStage3 (k : ℕ) : (m : ℕ) → m ≤ k → List (ElementaryGate (2 * k))
  | 0, _ | 1, _ => []
  | m + 2, hm => takStage3 k (m + 1) (by omega) ++
      [.toffoli (takA k m (by omega)) (takB k m (by omega)) (takA k (m + 1) (by omega))
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)]

private def takStage4 (k : ℕ) : (m : ℕ) → m ≤ k → List (ElementaryGate (2 * k))
  | 0, _ | 1, _ => []
  | m + 2, hm =>
    [.cx (takA k (m + 1) (by omega)) (takB k (m + 1) (by omega)) (by simp [Fin.ext_iff]; omega),
      .toffoli (takA k m (by omega)) (takB k m (by omega)) (takA k (m + 1) (by omega))
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)] ++ takStage4 k (m + 1) (by omega)

/-- Takahashi 0-ancilla $2k$-qubit quantum ripple-carry modular adder on qubits `0..k-1`
(addend $A$, LSB-first) and `k..2k-1` (accumulator $B$, LSB-first). -/
def takahashiAddCircuit (k : ℕ) : List (ElementaryGate (2 * k)) :=
  takCXAB k 1 k le_rfl ++ takStage2 k k le_rfl ++ takStage3 k k le_rfl ++
    takStage4 k k le_rfl ++ (takStage2 k k le_rfl).reverse ++ takCXAB k 0 k le_rfl

private lemma takCXAB_counts (k start m : ℕ) (hm : m ≤ k) :
    elemCountH (takCXAB k start m hm) = 0 ∧ elemCountZ (takCXAB k start m hm) = 0 ∧
      elemCountX (takCXAB k start m hm) = 0 ∧ elemCountCX (takCXAB k start m hm) ≤ m ∧
      elemCountToffoli (takCXAB k start m hm) = 0 := by
  match m with
  | 0 => simp [takCXAB]
  | m + 1 =>
    have ih := takCXAB_counts k start m (by omega); simp [takCXAB]; split_ifs <;> simp <;> omega

private lemma takStage2_counts (k m : ℕ) (hm : m ≤ k) :
    elemCountH (takStage2 k m hm) = 0 ∧ elemCountZ (takStage2 k m hm) = 0 ∧
      elemCountX (takStage2 k m hm) = 0 ∧ elemCountCX (takStage2 k m hm) ≤ m ∧
      elemCountToffoli (takStage2 k m hm) = 0 := by
  match m with
  | 0 | 1 | 2 => simp [takStage2]
  | m + 3 => have ih := takStage2_counts k (m + 2) (by omega); simp [takStage2]; omega

private lemma takStage3_counts (k m : ℕ) (hm : m ≤ k) :
    elemCountH (takStage3 k m hm) = 0 ∧ elemCountZ (takStage3 k m hm) = 0 ∧
      elemCountX (takStage3 k m hm) = 0 ∧ elemCountCX (takStage3 k m hm) = 0 ∧
      elemCountToffoli (takStage3 k m hm) ≤ m := by
  match m with
  | 0 | 1 => simp [takStage3]
  | m + 2 => have ih := takStage3_counts k (m + 1) (by omega); simp [takStage3]; omega

private lemma takStage4_counts (k m : ℕ) (hm : m ≤ k) :
    elemCountH (takStage4 k m hm) = 0 ∧ elemCountZ (takStage4 k m hm) = 0 ∧
      elemCountX (takStage4 k m hm) = 0 ∧ elemCountCX (takStage4 k m hm) ≤ m ∧
      elemCountToffoli (takStage4 k m hm) ≤ m := by
  match m with
  | 0 | 1 => simp [takStage4]
  | m + 2 => have ih := takStage4_counts k (m + 1) (by omega); simp [takStage4]; omega

lemma takahashiAddCircuit_countH (k : ℕ) : elemCountH (takahashiAddCircuit k) = 0 := by
  rw [takahashiAddCircuit]; simp [(takCXAB_counts k 1 k le_rfl).1,
    (takCXAB_counts k 0 k le_rfl).1, (takStage2_counts k k le_rfl).1,
    (takStage3_counts k k le_rfl).1, (takStage4_counts k k le_rfl).1]

lemma takahashiAddCircuit_countZ (k : ℕ) : elemCountZ (takahashiAddCircuit k) = 0 := by
  rw [takahashiAddCircuit]; simp [(takCXAB_counts k 1 k le_rfl).2.1,
    (takCXAB_counts k 0 k le_rfl).2.1, (takStage2_counts k k le_rfl).2.1,
    (takStage3_counts k k le_rfl).2.1, (takStage4_counts k k le_rfl).2.1]

lemma takahashiAddCircuit_countX (k : ℕ) : elemCountX (takahashiAddCircuit k) = 0 := by
  rw [takahashiAddCircuit]; simp [(takCXAB_counts k 1 k le_rfl).2.2.1,
    (takCXAB_counts k 0 k le_rfl).2.2.1, (takStage2_counts k k le_rfl).2.2.1,
    (takStage3_counts k k le_rfl).2.2.1, (takStage4_counts k k le_rfl).2.2.1]

lemma takahashiAddCircuit_countCX_le (k : ℕ) : elemCountCX (takahashiAddCircuit k) ≤ 5 * k := by
  have h1 := (takCXAB_counts k 1 k le_rfl).2.2.2.1; have h6 := (takCXAB_counts k 0 k le_rfl).2.2.2.1
  have h2 := (takStage2_counts k k le_rfl).2.2.2.1; have h3 := (takStage3_counts k k le_rfl).2.2.2.1
  have h4 := (takStage4_counts k k le_rfl).2.2.2.1
  rw [takahashiAddCircuit]; simp only [elemCountCX_append, elemCountCX_reverse]; omega

lemma takahashiAddCircuit_countToffoli_le (k : ℕ) :
    elemCountToffoli (takahashiAddCircuit k) ≤ 2 * k := by
  have h1 := (takCXAB_counts k 1 k le_rfl).2.2.2.2; have h6 := (takCXAB_counts k 0 k le_rfl).2.2.2.2
  have h2 := (takStage2_counts k k le_rfl).2.2.2.2; have h3 := (takStage3_counts k k le_rfl).2.2.2.2
  have h4 := (takStage4_counts k k le_rfl).2.2.2.2
  rw [takahashiAddCircuit]; simp only [elemCountToffoli_append, elemCountToffoli_reverse]; omega

lemma takahashiAddCircuit_length_le (k : ℕ) : (takahashiAddCircuit k).length ≤ 7 * k := by
  have hsum := elemCount_sum_eq_length (takahashiAddCircuit k)
  have hcx := takahashiAddCircuit_countCX_le k; have hccx := takahashiAddCircuit_countToffoli_le k
  rw [takahashiAddCircuit_countH, takahashiAddCircuit_countZ, takahashiAddCircuit_countX] at hsum
  omega

theorem takahashiAddCircuit_isClassical (k : ℕ) : elemCircuitIsClassical (takahashiAddCircuit k) :=
  (elemCircuitIsClassical_iff_countH_countZ _).mpr
    ⟨takahashiAddCircuit_countH k, takahashiAddCircuit_countZ k⟩

private lemma testBit_eq_div_mod (n m : ℕ) : n.testBit m = decide ((n / 2 ^ m) % 2 = 1) := by
  induction m generalizing n with
  | zero => simp [Nat.testBit_zero]
  | succ m ih => rw [Nat.testBit_succ, ih (n / 2), Nat.div_div_eq_div_mul, pow_succ']

private lemma littleEndianVal_testBit (k n : ℕ) :
    (∑ j : Fin k, if n.testBit j.1 then 2 ^ j.1 else 0) = n % 2 ^ k := by
  have h1 : (∑ j : Fin k, if n.testBit j.1 then 2 ^ j.1 else 0) =
      bigEndianVal k (fun j ↦ (n % 2 ^ k).testBit (k - 1 - j.1)) := by
    rw [bigEndianVal]; refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp [Fin.rev, show k - 1 - (k - (j.1 + 1)) = j.1 by omega, Nat.testBit_mod_two_pow, j.isLt]
  rw [h1, bigEndianVal_of_testBit k (n % 2 ^ k) (Nat.mod_lt _ (by positivity))]

private lemma mod_pow_succ (x m : ℕ) :
    x % 2 ^ (m + 1) = x % 2 ^ m + (if x.testBit m then 2 ^ m else 0) := by
  rw [← littleEndianVal_testBit (m + 1) x, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]; rw [littleEndianVal_testBit]

private lemma littleEndianVal_eq_testBit (k : ℕ) (f : Fin k → Bool) (i : Fin k) :
    (∑ j : Fin k, if f j then 2 ^ j.1 else 0).testBit i.1 = f i := by
  let x : Fin k → Bool := fun j ↦ f ⟨k - 1 - j.1, by omega⟩
  have hsum : (∑ j : Fin k, if f j then 2 ^ j.1 else 0) = bigEndianVal k x := by
    rw [bigEndianVal]; refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp [x, Fin.rev, show k - 1 - (k - (j.1 + 1)) = j.1 by omega]
  rw [hsum]; simpa [x, show k - 1 - (k - 1 - i.1) = i.1 by omega] using
    bigEndianVal_testBit k x ⟨k - 1 - i.1, by omega⟩

private def takCarry (a b j : ℕ) : Bool := decide (2 ^ j ≤ a % 2 ^ j + b % 2 ^ j)

private lemma takCarry_zero (a b : ℕ) : takCarry a b 0 = false := by simp [takCarry, Nat.mod_one]

private lemma takCarry_succ (a b m : ℕ) :
    takCarry a b (m + 1) = ((b.testBit m && takCarry a b m) ^^
      (a.testBit m && b.testBit m) ^^ (a.testBit m && takCarry a b m)) := by
  simp only [takCarry, mod_pow_succ a m, mod_pow_succ b m]
  have ha := Nat.mod_lt a (by positivity : 0 < 2 ^ m)
  have hb := Nat.mod_lt b (by positivity : 0 < 2 ^ m)
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  cases a.testBit m <;> cases b.testBit m <;>
    by_cases hc : 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m <;> simp [hc, hp] <;> omega

private lemma takSum_bit (a b m : ℕ) :
    xor (xor (b.testBit m) (a.testBit m)) (takCarry a b m) = (a + b).testBit m := by
  simp only [takCarry, testBit_eq_div_mod]
  have hp : 0 < 2 ^ m := by positivity
  have ha := Nat.mod_lt a hp; have hb := Nat.mod_lt b hp
  have hdiv : (a + b) / 2 ^ m =
      a / 2 ^ m + b / 2 ^ m + (if 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m then 1 else 0) := by
    have hsplit : a + b = 2 ^ m * (a / 2 ^ m + b / 2 ^ m) + (a % 2 ^ m + b % 2 ^ m) := by
      rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
    split_ifs with hc
    · have hrem : a % 2 ^ m + b % 2 ^ m - 2 ^ m < 2 ^ m := by omega
      have hmul : 2 ^ m * (a / 2 ^ m + b / 2 ^ m + 1) =
          2 ^ m * (a / 2 ^ m + b / 2 ^ m) + 2 ^ m := Nat.mul_succ _ _
      rw [show a + b = 2 ^ m * (a / 2 ^ m + b / 2 ^ m + 1) +
        (a % 2 ^ m + b % 2 ^ m - 2 ^ m) by omega, Nat.mul_add_div hp, Nat.div_eq_of_lt hrem]
    · have hrem : a % 2 ^ m + b % 2 ^ m < 2 ^ m := by omega
      rw [hsplit, Nat.mul_add_div hp, Nat.div_eq_of_lt hrem, add_zero]
  rw [hdiv, Nat.add_mod, Nat.add_mod (a / 2 ^ m)]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ m) with ha_m | ha_m <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ m) with hb_m | hb_m <;>
    by_cases hc : 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m <;> simp [ha_m, hb_m, hc]

private lemma cx_update {N : ℕ} (c t : Fin N) (hc : c ≠ t) (x : Fin N → Bool) :
    elemGateEquiv (.cx c t hc) x = Function.update x t (xor (x t) (x c)) := by
  ext q; by_cases hq : q = t
  · subst hq; cases hxc : x c <;> cases hxq : x q <;> simp [hxc, hxq]
  · cases hxc : x c <;> simp [hxc, bitFlip_apply, hq]

private lemma toffoli_update {N : ℕ} (c₁ c₂ t : Fin N) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (x : Fin N → Bool) : elemGateEquiv (.toffoli c₁ c₂ t h₁ h₂) x =
      Function.update x t (xor (x t) (x c₁ && x c₂)) := by
  ext q; by_cases hq : q = t
  · subst hq; cases hc₁ : x c₁ <;> cases hc₂ : x c₂ <;> cases hxq : x q <;> simp [hc₁, hc₂, hxq]
  · cases hc₁ : x c₁ <;> cases hc₂ : x c₂ <;> simp [hc₁, hc₂, bitFlip_apply, hq]

private lemma takCXAB_equiv (k start m : ℕ) (hm : m ≤ k) (x : Fin (2 * k) → Bool) :
    elemCircuitEquiv (takCXAB k start m hm) x = fun q ↦
      if k ≤ q.1 ∧ start ≤ q.1 - k ∧ q.1 - k < m then
        xor (x q) (x ⟨q.1 - k, by omega⟩) else x q := by
  match m with
  | 0 => ext q; simp [takCXAB]
  | m + 1 =>
    rw [takCXAB, elemCircuitEquiv_append, Equiv.trans_apply, takCXAB_equiv k start m (by omega) x]
    by_cases hs : start ≤ m
    · simp only [hs, ↓reduceIte, elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl,
        cx_update]
      ext q; by_cases hq : q = takB k m (by omega)
      · subst hq; simp [show ¬ (k ≤ m) by omega, hs]
      · rw [Function.update_of_ne hq]
        have hne : ¬ (k ≤ q.1 ∧ q.1 - k = m) := fun ⟨_, h⟩ ↦ hq (Fin.ext (by simp; omega))
        simp only [show (k ≤ q.1 ∧ start ≤ q.1 - k ∧ q.1 - k < m + 1) ↔
          (k ≤ q.1 ∧ start ≤ q.1 - k ∧ q.1 - k < m) by omega]
    · simp only [hs, ↓reduceIte, elemCircuitEquiv_nil, Equiv.refl_apply]
      ext q; simp only [show (k ≤ q.1 ∧ start ≤ q.1 - k ∧ q.1 - k < m + 1) ↔
        (k ≤ q.1 ∧ start ≤ q.1 - k ∧ q.1 - k < m) by omega]

private lemma takStage2_equiv (k m a : ℕ) (hm : m ≤ k) (x : Fin (2 * k) → Bool)
    (hx : ∀ j (p : j < 2 * k), j < m → x ⟨j, p⟩ = a.testBit j) :
    elemCircuitEquiv (takStage2 k m hm) x =
      fun q ↦ if 2 ≤ q.1 ∧ q.1 < m then xor (a.testBit q.1) (a.testBit (q.1 - 1)) else x q := by
  match m with
  | 0 => ext q; simp [takStage2]
  | 1 | 2 => ext q; simp [takStage2]; omega
  | m + 3 =>
    rw [takStage2, elemCircuitEquiv_append, Equiv.trans_apply, elemCircuitEquiv_cons,
      elemCircuitEquiv_nil, Equiv.trans_refl, cx_update]
    let x' := Function.update x (takA k (m + 2) (by omega))
      (xor (x (takA k (m + 2) (by omega))) (x (takA k (m + 1) (by omega))))
    have hx' : ∀ j (p : j < 2 * k), j < m + 2 → x' ⟨j, p⟩ = a.testBit j := fun j p hj ↦ by
      rw [show x' ⟨j, p⟩ = x ⟨j, p⟩ from Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _]
      exact hx j p (by omega)
    rw [takStage2_equiv k (m + 2) a (by omega) x' hx']
    ext q; by_cases hq : q = takA k (m + 2) (by omega)
    · subst hq; simp [x', hx (m + 2) _ (by omega), hx (m + 1) _ (by omega)]
    · have hne : q.1 ≠ m + 2 := fun h ↦ hq (Fin.ext (by simp; omega))
      simp [x', Function.update_of_ne hq, show (q.1 < m + 3) ↔ (q.1 < m + 2) by omega]

private def takS3 (k m a b : ℕ) (q : Fin (2 * k)) : Bool :=
  if q.1 < k then
    if q.1 = 0 then a.testBit 0
    else if q.1 < m then xor (a.testBit q.1) (takCarry a b q.1)
    else if 2 ≤ q.1 then xor (a.testBit q.1) (a.testBit (q.1 - 1)) else a.testBit q.1
  else if 1 ≤ q.1 - k ∧ q.1 - k < k then xor (b.testBit (q.1 - k)) (a.testBit (q.1 - k))
  else b.testBit (q.1 - k)

private lemma takStage3_equiv (k m a b : ℕ) (hm : m ≤ k) :
    elemCircuitEquiv (takStage3 k m hm)
      (fun q : Fin (2 * k) ↦ if q.1 < k then
          if 2 ≤ q.1 then xor (a.testBit q.1) (a.testBit (q.1 - 1)) else a.testBit q.1
        else if 1 ≤ q.1 - k ∧ q.1 - k < k then xor (b.testBit (q.1 - k)) (a.testBit (q.1 - k))
        else b.testBit (q.1 - k)) = takS3 k m a b := by
  match m with
  | 0 => ext q; by_cases hq0 : q.1 = 0 <;> simp [takStage3, takS3, hq0]
  | 1 => ext q; by_cases hq0 : q.1 = 0 <;> simp [takStage3, takS3, hq0]
  | m + 2 =>
    rw [takStage3, elemCircuitEquiv_append, Equiv.trans_apply,
      takStage3_equiv k (m + 1) a b (by omega), elemCircuitEquiv_cons, elemCircuitEquiv_nil,
      Equiv.trans_refl, toffoli_update]
    ext q; by_cases hq : q = takA k (m + 1) (by omega)
    · subst hq
      have hA : ∀ p, takS3 k (m + 1) a b ⟨m, p⟩ = xor (a.testBit m) (takCarry a b m) := fun p ↦ by
        by_cases hm0 : m = 0
        · subst hm0; simp [takS3, show 0 < k by omega, takCarry_zero]
        · simp [takS3, hm0, show m < k by omega]
      have hB : ∀ p, takS3 k (m + 1) a b ⟨k + m, p⟩ =
          if m = 0 then b.testBit 0 else xor (b.testBit m) (a.testBit m) := fun p ↦ by
        by_cases hm0 : m = 0
        · subst hm0; simp [takS3]
        · simp [takS3, hm0, show ¬ (k + m < k) by omega, show m < k by omega]
      have hT : ∀ p, takS3 k (m + 1) a b ⟨m + 1, p⟩ =
          if m = 0 then a.testBit 1 else xor (a.testBit (m + 1)) (a.testBit m) := fun p ↦ by
        by_cases hm0 : m = 0
        · subst hm0; simp [takS3, show 1 < k by omega]
        · simp [takS3, hm0, show m + 1 < k by omega]
      rw [Function.update_self, hA, hB, hT]
      simp only [takS3, show m + 1 < k by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, show m + 1 < m + 2 by omega]
      by_cases hm0 : m = 0
      · simp [hm0, takCarry_succ, takCarry_zero]
      · simp only [hm0, ↓reduceIte]; rw [takCarry_succ a b m]
        cases a.testBit m <;> cases b.testBit m <;> cases takCarry a b m <;> simp
    · rw [Function.update_of_ne hq]; by_cases h1 : q.1 < k
      · have hne : q.1 ≠ m + 1 := fun h ↦ hq (Fin.ext (by simp; omega))
        simp [takS3, h1, show (q.1 < m + 2) ↔ (q.1 < m + 1) by omega]
      · simp [takS3, h1]

private lemma takStage4_equiv (k m a b : ℕ) (hm : m ≤ k) (x : Fin (2 * k) → Bool)
    (hxA : ∀ j (p : j < 2 * k), j < m → x ⟨j, p⟩ = xor (a.testBit j) (takCarry a b j))
    (hxB0 : ∀ p, 0 < m → x ⟨k, p⟩ = b.testBit 0)
    (hxB : ∀ j (p : k + j < 2 * k), 1 ≤ j → j < m →
      x ⟨k + j, p⟩ = xor (b.testBit j) (a.testBit j)) :
    elemCircuitEquiv (takStage4 k m hm) x = fun q ↦
      if q.1 < k then
        if 2 ≤ q.1 ∧ q.1 < m then xor (a.testBit q.1) (a.testBit (q.1 - 1))
        else if q.1 < m then a.testBit q.1 else x q
      else if 1 ≤ q.1 - k ∧ q.1 - k < m then xor (b.testBit (q.1 - k)) (takCarry a b (q.1 - k))
      else x q := by
  match m with
  | 0 => ext q; simp [takStage4]
  | 1 =>
    ext q; simp only [takStage4, elemCircuitEquiv_nil, Equiv.refl_apply]
    by_cases h1 : q.1 < k
    · by_cases h0 : q.1 = 0
      · have h0k : 0 < 2 * k := by omega
        have hk0 : 0 < k := by omega
        have hq : q = ⟨0, h0k⟩ := Fin.ext h0
        simp only [h0, hk0, ↓reduceIte, show ¬ (2 ≤ 0) by omega, show (0 : ℕ) < 1 by omega,
          false_and]
        simpa [hq, takCarry_zero] using hxA 0 h0k (by omega)
      · simp [h1, show ¬ (q.1 < 1) by omega]
    · simp [h1]; omega
  | m + 2 =>
    rw [takStage4, elemCircuitEquiv_append, Equiv.trans_apply, elemCircuitEquiv_cons,
      elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl, Equiv.trans_apply,
      cx_update, toffoli_update]
    let x1 := Function.update x (takB k (m + 1) (by omega))
      (xor (x (takB k (m + 1) (by omega))) (x (takA k (m + 1) (by omega))))
    let x2 := Function.update x1 (takA k (m + 1) (by omega))
      (xor (x1 (takA k (m + 1) (by omega)))
        (x1 (takA k m (by omega)) && x1 (takB k m (by omega))))
    have hx2_ne : ∀ {q : Fin (2 * k)}, q ≠ takA k (m + 1) (by omega) →
        q ≠ takB k (m + 1) (by omega) → x2 q = x q := fun h1 h2 ↦ by
      simp [x2, x1, Function.update_of_ne h1, Function.update_of_ne h2]
    have hAm : ∀ p, x1 ⟨m, p⟩ = xor (a.testBit m) (takCarry a b m) := fun p ↦ by
      rw [show x1 ⟨m, p⟩ = x ⟨m, p⟩ from Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _]
      exact hxA m p (by omega)
    have hBm : ∀ p, x1 ⟨k + m, p⟩ =
        if m = 0 then b.testBit 0 else xor (b.testBit m) (a.testBit m) := fun p ↦ by
      rw [show x1 ⟨k + m, p⟩ = x ⟨k + m, p⟩ from Function.update_of_ne (by simp [Fin.ext_iff]) _ _]
      by_cases hm0 : m = 0
      · subst hm0; simpa using hxB0 p (by omega)
      · simp [hm0, hxB m p (by omega) (by omega)]
    have hAx : x2 (takA k (m + 1) (by omega)) =
        if m = 0 then a.testBit 1 else xor (a.testBit (m + 1)) (a.testBit m) := by
      dsimp only [x2]; rw [Function.update_self, hAm, hBm]
      rw [show x1 ⟨m + 1, _⟩ = x ⟨m + 1, _⟩ from
        Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _, hxA (m + 1) _ (by omega)]
      by_cases hm0 : m = 0
      · subst hm0; simp [takCarry_succ, takCarry_zero]
      · simp only [hm0, ↓reduceIte]; rw [takCarry_succ a b m]
        cases a.testBit m <;> cases b.testBit m <;> cases takCarry a b m <;> simp
    have hBx : x2 (takB k (m + 1) (by omega)) = xor (b.testBit (m + 1)) (takCarry a b (m + 1)) := by
      rw [show x2 (takB k (m + 1) (by omega)) = x1 (takB k (m + 1) (by omega)) from
        Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _]
      dsimp only [x1]; rw [Function.update_self, hxB (m + 1) _ (by omega) (by omega),
        hxA (m + 1) _ (by omega)]
      cases b.testBit (m + 1) <;> cases a.testBit (m + 1) <;> cases takCarry a b (m + 1) <;> simp
    rw [takStage4_equiv k (m + 1) a b (by omega) x2
      (fun j p hj ↦ by rw [hx2_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
        hxA j p (by omega)])
      (fun p _ ↦ by rw [hx2_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]),
        hxB0 p (by omega)])
      (fun j p hj1 hj ↦ by rw [hx2_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
        hxB j p hj1 (by omega)])]
    ext q; by_cases hqA : q = takA k (m + 1) (by omega)
    · subst hqA; simp only [show m + 1 < k by omega, ↓reduceIte, lt_self_iff_false,
        show m + 1 < m + 2 by omega]
      by_cases hm0 : m = 0
      · subst hm0; simpa using hAx
      · have h2m : 2 ≤ m + 1 := by omega
        simp only [hm0, ↓reduceIte] at hAx
        simp only [h2m, and_false, and_true, ↓reduceIte, add_tsub_cancel_right]
        exact hAx
    · by_cases hqB : q = takB k (m + 1) (by omega)
      · subst hqB; simp [show ¬ (k + (m + 1) < k) by omega,
          show 1 ≤ m + 1 ∧ m + 1 < m + 2 by omega, hBx]
      · have hneA : q.1 ≠ m + 1 := fun h ↦ hqA (Fin.ext (by simp; omega))
        have hneB : ¬ (1 ≤ q.1 - k ∧ q.1 - k = m + 1) := fun ⟨_, h⟩ ↦ hqB (Fin.ext (by simp; omega))
        by_cases h1 : q.1 < k
        · simp [h1, hx2_ne hqA hqB, show (q.1 < m + 2) ↔ (q.1 < m + 1) by omega]
        · simp [h1, hx2_ne hqA hqB, show (q.1 - k < m + 2) ↔ (q.1 - k < m + 1) by omega]

private lemma takahashiAddCircuit_equiv_bits (k : ℕ) (x : Fin (2 * k) → Bool) :
    let a := ∑ j : Fin k, if x ⟨j.1, by omega⟩ then 2 ^ j.1 else 0
    let b := ∑ j : Fin k, if x ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0
    elemCircuitEquiv (takahashiAddCircuit k) x =
      fun q ↦ if q.1 < k then a.testBit q.1 else (a + b).testBit (q.1 - k) := by
  intro a b
  have hx0 : x = fun q : Fin (2 * k) ↦ if q.1 < k then a.testBit q.1 else b.testBit (q.1 - k) := by
    ext q; by_cases hq : q.1 < k
    · simpa [hq] using (littleEndianVal_eq_testBit k (fun j ↦ x ⟨j.1, by omega⟩) ⟨q.1, hq⟩).symm
    · simp only [hq, ↓reduceIte]
      simpa [show k + (q.1 - k) = q.1 by omega] using
        (littleEndianVal_eq_testBit k (fun j ↦ x ⟨k + j.1, by omega⟩) ⟨q.1 - k, by omega⟩).symm
  conv_lhs => rw [hx0, takahashiAddCircuit]
  simp only [elemCircuitEquiv_append, Equiv.trans_apply]; rw [takCXAB_equiv k 1 k le_rfl]
  have hs2 : (fun q : Fin (2 * k) ↦
      if k ≤ q.1 ∧ 1 ≤ q.1 - k ∧ q.1 - k < k then
        (if q.1 < k then a.testBit q.1 else b.testBit (q.1 - k)) ^^
          (if q.1 - k < k then a.testBit (q.1 - k) else b.testBit (q.1 - k - k))
      else if q.1 < k then a.testBit q.1 else b.testBit (q.1 - k)) =
      fun q : Fin (2 * k) ↦ if q.1 < k then a.testBit q.1
        else if 1 ≤ q.1 - k ∧ q.1 - k < k then xor (b.testBit (q.1 - k)) (a.testBit (q.1 - k))
        else b.testBit (q.1 - k) := by
    ext q; by_cases h1 : q.1 < k <;> simp [h1, show k ≤ q.1 ↔ ¬ q.1 < k by omega]
    by_cases hlt : 1 ≤ q.1 - k ∧ q.1 - k < k <;> simp [hlt]
  rw [hs2, takStage2_equiv k k a le_rfl _ (fun j p hj ↦ by simp [hj])]
  have hs3 : (fun q : Fin (2 * k) ↦ if 2 ≤ q.1 ∧ q.1 < k then
      xor (a.testBit q.1) (a.testBit (q.1 - 1)) else if q.1 < k then a.testBit q.1
      else if 1 ≤ q.1 - k ∧ q.1 - k < k then xor (b.testBit (q.1 - k)) (a.testBit (q.1 - k))
      else b.testBit (q.1 - k)) =
      fun q : Fin (2 * k) ↦ if q.1 < k then
          if 2 ≤ q.1 then xor (a.testBit q.1) (a.testBit (q.1 - 1)) else a.testBit q.1
        else if 1 ≤ q.1 - k ∧ q.1 - k < k then xor (b.testBit (q.1 - k)) (a.testBit (q.1 - k))
        else b.testBit (q.1 - k) := by
    ext q; by_cases h1 : q.1 < k <;> by_cases h2 : 2 ≤ q.1 <;> simp [h1, h2]
  rw [hs3, takStage3_equiv k k a b le_rfl]
  rw [takStage4_equiv k k a b le_rfl _
    (fun j p hj ↦ by
      by_cases hj0 : j = 0 <;> simp [takS3, hj, hj0, show 0 < k by omega, takCarry_zero])
    (fun p hk ↦ by simp [takS3, show 0 < k by omega])
    (fun j p hj1 hj ↦ by simp [takS3, hj1, hj, show ¬ (k + j < k) by omega])]
  let s5_out : Fin (2 * k) → Bool := fun q ↦
    if q.1 < k then a.testBit q.1 else xor (b.testBit (q.1 - k)) (takCarry a b (q.1 - k))
  have hs5 : (elemCircuitEquiv (takStage2 k k le_rfl).reverse) (fun q : Fin (2 * k) ↦
      if q.1 < k then
        if 2 ≤ q.1 ∧ q.1 < k then a.testBit q.1 ^^ a.testBit (q.1 - 1)
        else if q.1 < k then a.testBit q.1 else takS3 k k a b q
      else if 1 ≤ q.1 - k ∧ q.1 - k < k then b.testBit (q.1 - k) ^^ takCarry a b (q.1 - k)
      else takS3 k k a b q) = s5_out := by
    rw [elemCircuitEquiv_reverse, Equiv.symm_apply_eq,
      takStage2_equiv k k a le_rfl s5_out (fun j p hj ↦ by simp [s5_out, hj])]
    ext q; by_cases h1 : q.1 < k
    · simp [s5_out, h1]
    · simp only [s5_out, h1, ↓reduceIte, takS3]
      by_cases hq0 : q.1 - k = 0
      · simp [hq0, takCarry_zero]
      · have hlt : q.1 - k < k := by omega
        simp [hlt, show 1 ≤ q.1 - k by omega]
  rw [hs5, takCXAB_equiv k 0 k le_rfl]
  ext q; have hqk := q.isLt; by_cases h1 : q.1 < k
  · simp [s5_out, h1, show ¬ (k ≤ q.1) by omega]
  · have hk1 : k ≤ q.1 := by omega
    have hlt : q.1 - k < k := by omega
    simp only [s5_out, h1, ↓reduceIte, hk1, zero_le, hlt, true_and]; rw [← takSum_bit]
    cases b.testBit (q.1 - k) <;> cases a.testBit (q.1 - k) <;> cases takCarry a b (q.1 - k) <;> rfl

/-- Classical correctness of Takahashi's 0-ancilla $2k$-qubit ripple-carry adder. -/
theorem takahashiAddCircuit_equiv (k : ℕ) (x : Fin (2 * k) → Bool) :
    let y := elemCircuitEquiv (takahashiAddCircuit k) x
    let valA := ∑ j : Fin k, if x ⟨j.1, by omega⟩ then 2 ^ j.1 else 0
    let valB := ∑ j : Fin k, if x ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0
    (∀ i : Fin k, y ⟨i.1, by omega⟩ = x ⟨i.1, by omega⟩) ∧
      (∑ j : Fin k, if y ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0) = (valA + valB) % 2 ^ k := by
  intro y valA valB; have hy := takahashiAddCircuit_equiv_bits k x
  constructor
  · intro i; have hi := congrFun hy ⟨i.1, by omega⟩; simp only [i.isLt, ↓reduceIte] at hi
    exact hi.trans (littleEndianVal_eq_testBit k (fun j ↦ x ⟨j.1, by omega⟩) i)
  · have hb : ∀ j : Fin k, y ⟨k + j.1, by omega⟩ = (valA + valB).testBit j.1 := fun j ↦ by
      have hj := congrFun hy ⟨k + j.1, by omega⟩; simpa [show ¬ (k + j.1 < k) by omega] using hj
    simp only [hb, littleEndianVal_testBit]

/-- Unitary action of `takahashiAddCircuit k` on a computational basis ket. -/
theorem takahashiAddCircuit_ket (k : ℕ) (x : Fin (2 * k) → Bool) :
    elemCircuitUnitary (takahashiAddCircuit k) (ket x) =
      ket (elemCircuitEquiv (takahashiAddCircuit k) x) :=
  elemCircuitUnitary_ket_of_isClassical (takahashiAddCircuit_isClassical k) x

end TakahashiAdder

section GidneyIncrement

private def xList {N : ℕ} : (m : ℕ) → m ≤ N → List (ElementaryGate N)
  | 0, _ => []
  | m + 1, hm => xList m (by omega) ++ [.x ⟨m, by omega⟩]

private def cxList {N : ℕ} (g : Fin N) (off : ℕ) : (m : ℕ) → off + m ≤ N →
    (∀ j < m, g.1 ≠ off + j) → List (ElementaryGate N)
  | 0, _, _ => []
  | m + 1, hm, hg => cxList g off m (by omega) (fun j hj ↦ hg j (by omega)) ++
      [.cx g ⟨off + m, by omega⟩ (Fin.ne_of_val_ne (by dsimp only; exact hg m (by omega)))]

private def takEmbed (n l : ℕ) (hl : 2 * l ≤ n) : Fin (2 * l) ↪ Fin (n + 1) where
  toFun i := if hi : i.1 < l then ⟨l + i.1, by omega⟩ else ⟨l - 1 - (i.1 - l), by omega⟩
  inj' a b h := by
    dsimp only at h; split_ifs at h <;> simp only [Fin.ext_iff] at h <;> exact Fin.ext (by omega)

private def lowEmbed (n r : ℕ) (hr : r ≤ n) : Fin (r + 1) ↪ Fin (n + 1) where
  toFun i := if hi : i.1 < r then ⟨(n - r) + i.1, by omega⟩ else ⟨n, by omega⟩
  inj' a b h := by
    dsimp only at h; split_ifs at h <;> simp only [Fin.ext_iff] at h <;> exact Fin.ext (by omega)

private lemma takEmbed_lt (n l : ℕ) (hl : 2 * l ≤ n) {i : Fin (2 * l)} (hi : i.1 < l) :
    takEmbed n l hl i = ⟨l + i.1, by omega⟩ := by
  change (if _ : i.1 < l then (⟨l + i.1, by omega⟩ : Fin (n + 1)) else _) = _
  simp only [hi, ↓reduceDIte]

private lemma takEmbed_ge (n l : ℕ) (hl : 2 * l ≤ n) {i : Fin (2 * l)} (hi : l ≤ i.1) :
    takEmbed n l hl i = ⟨l - 1 - (i.1 - l), by omega⟩ := by
  change (if _ : i.1 < l then _ else (⟨l - 1 - (i.1 - l), by omega⟩ : Fin (n + 1))) = _
  simp only [show ¬ i.1 < l by omega, ↓reduceDIte]

private lemma lowEmbed_lt (n r : ℕ) (hr : r ≤ n) {i : Fin (r + 1)} (hi : i.1 < r) :
    lowEmbed n r hr i = ⟨(n - r) + i.1, by omega⟩ := by
  change (if _ : i.1 < r then (⟨(n - r) + i.1, by omega⟩ : Fin (n + 1)) else _) = _
  simp only [hi, ↓reduceDIte]

private lemma lowEmbed_last (n r : ℕ) (hr : r ≤ n) :
    lowEmbed n r hr ⟨r, Nat.lt_succ_self r⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
  change (if _ : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).1 < r then _
    else (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))) = _
  simp only [lt_self_iff_false, ↓reduceDIte]

private def mcxList (n : ℕ) (hn : 3 ≤ n) : List (ElementaryGate (n + 1)) :=
  let l := n / 2; let r := n - l; let g : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  if hr : r = 2 then [.toffoli ⟨l, by omega⟩ ⟨l + 1, by omega⟩ g
    (Fin.ne_of_val_ne (by dsimp only [g]; omega)) (Fin.ne_of_val_ne (by dsimp only [g]; omega))]
  else barencoVChain (List.ofFn fun j : Fin r ↦ (⟨l + j.1, by omega⟩ : Fin (n + 1))) g
    (List.ofFn fun j : Fin (r - 2) ↦ (⟨j.1, by omega⟩ : Fin (n + 1)))

private def cIncBlk (n : ℕ) (hn : 3 ≤ n) : List (ElementaryGate (n + 1)) :=
  let l := n / 2; let g : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  cxList g l l (by omega) (fun j _ ↦ by dsimp only [g]; omega) ++
    cxList g 0 l (by omega) (fun j _ ↦ by dsimp only [g]; omega) ++
    embedElemCircuit (takEmbed n l (by omega)) (takahashiAddCircuit l) ++
    cxList g l l (by omega) (fun j _ ↦ by dsimp only [g]; omega) ++
    cxList g 0 l (by omega) (fun j _ ↦ by dsimp only [g]; omega)

private def cIncHigh (n : ℕ) (hn : 3 ≤ n) : List (ElementaryGate (n + 1)) :=
  let l := n / 2; let g : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let xL := xList l (by omega)
  let cxL := cxList g 0 l (by omega) (fun j _ ↦ by dsimp only [g]; omega)
  let blk := cIncBlk n hn; let mcx := mcxList n hn
  xL ++ cxL ++ blk ++ mcx ++ xL ++ blk ++ xL ++ mcx ++ cxL ++ xL

/-- Gidney's 1-dirty-ancilla $(n + 1)$-qubit increment circuit on register `0..n-1` (big-endian)
and dirty ancilla `n`. -/
def incrementCircuit : (n : ℕ) → List (ElementaryGate (n + 1))
  | 0 => []
  | 1 => [.x ⟨0, by omega⟩]
  | 2 => [.cx ⟨1, by omega⟩ ⟨0, by omega⟩ (Fin.ne_of_val_ne (by decide)), .x ⟨1, by omega⟩]
  | n + 3 =>
    let m := n + 3; let r := m - m / 2
    cIncHigh m (by omega) ++ embedElemCircuit (lowEmbed m r (by omega)) (incrementCircuit r)

/-- Gidney's 1-dirty-ancilla $(n + 1)$-qubit decrement circuit `(incrementCircuit n).reverse`. -/
def decrementCircuit (n : ℕ) : List (ElementaryGate (n + 1)) := (incrementCircuit n).reverse

lemma decrementCircuit_def (n : ℕ) : decrementCircuit n = (incrementCircuit n).reverse := by rfl

private lemma xList_counts {N : ℕ} : ∀ (m : ℕ) (hm : m ≤ N),
    elemCountH (xList (N := N) m hm) = 0 ∧ elemCountZ (xList (N := N) m hm) = 0 ∧
      (xList (N := N) m hm).length = m
  | 0, _ => by simp [xList]
  | m + 1, hm => by
    obtain ⟨hH, hZ, hL⟩ := @xList_counts N m (by omega)
    simp only [xList, elemCountH_append, elemCountZ_append, elemCountH_cons_x, elemCountH_nil,
      elemCountZ_cons_x, elemCountZ_nil, List.length_append, List.length_singleton, hH, hZ, hL,
      add_zero]
    exact ⟨trivial, trivial, trivial⟩

private lemma cxList_counts {N : ℕ} (g : Fin N) (off : ℕ) :
    ∀ (m : ℕ) (hm : off + m ≤ N) (hg : ∀ j < m, g.1 ≠ off + j),
    elemCountH (cxList g off m hm hg) = 0 ∧ elemCountZ (cxList g off m hm hg) = 0 ∧
      (cxList g off m hm hg).length = m
  | 0, _, _ => by simp [cxList]
  | m + 1, hm, hg => by
    obtain ⟨hH, hZ, hL⟩ := cxList_counts g off m (by omega) (fun j hj ↦ hg j (by omega))
    simp only [cxList, elemCountH_append, elemCountZ_append, elemCountH_cons_cx, elemCountH_nil,
      elemCountZ_cons_cx, elemCountZ_nil, List.length_append, List.length_singleton, hH, hZ, hL,
      add_zero]
    exact ⟨trivial, trivial, trivial⟩

private lemma mcxList_counts (n : ℕ) (hn : 3 ≤ n) :
    elemCountH (mcxList n hn) = 0 ∧ elemCountZ (mcxList n hn) = 0 ∧
      (mcxList n hn).length ≤ 4 * (n - n / 2) := by
  dsimp only [mcxList]; split_ifs with h
  · simp; omega
  · have hb := barencoVChain_counts (List.ofFn fun j : Fin (n - n / 2) ↦
        (⟨n / 2 + j.1, by omega⟩ : Fin (n + 1))) ⟨n, Nat.lt_succ_self n⟩
      (List.ofFn fun j : Fin (n - n / 2 - 2) ↦ (⟨j.1, by omega⟩ : Fin (n + 1)))
    have hsum := elemCount_sum_eq_length (barencoVChain
      (List.ofFn fun j : Fin (n - n / 2) ↦ (⟨n / 2 + j.1, by omega⟩ : Fin (n + 1)))
      ⟨n, Nat.lt_succ_self n⟩
      (List.ofFn fun j : Fin (n - n / 2 - 2) ↦ (⟨j.1, by omega⟩ : Fin (n + 1))))
    simp only [List.length_ofFn] at hb
    refine ⟨hb.1, hb.2.1, ?_⟩; omega

private lemma cIncHigh_counts (n : ℕ) (hn : 3 ≤ n) :
    elemCountH (cIncHigh n hn) = 0 ∧ elemCountZ (cIncHigh n hn) = 0 ∧
      (cIncHigh n hn).length ≤ 28 * (n / 2) + 8 * (n - n / 2) := by
  have hx := xList_counts (N := n + 1) (n / 2) (by omega)
  have hcxL := cxList_counts ⟨n,
    Nat.lt_succ_self n⟩ 0 (n / 2) (by omega) (fun j _ ↦ by dsimp; omega)
  have hcxA := cxList_counts ⟨n, Nat.lt_succ_self n⟩ (n / 2) (n / 2) (by omega)
    (fun j _ ↦ by dsimp; omega)
  have hm := mcxList_counts n hn
  have had := takahashiAddCircuit_length_le (n / 2)
  have hadH := takahashiAddCircuit_countH (n / 2)
  have hadZ := takahashiAddCircuit_countZ (n / 2)
  dsimp only [cIncHigh, cIncBlk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [elemCountH_append, elemCountH_embedElemCircuit, hx.1, hcxL.1, hcxA.1, hm.1, hadH]
  · simp only [elemCountZ_append, elemCountZ_embedElemCircuit, hx.2.1, hcxL.2.1, hcxA.2.1, hm.2.1,
      hadZ]
  · simp only [List.length_append, embedElemCircuit_def, List.length_map, hx.2.2, hcxL.2.2,
      hcxA.2.2]
    omega

private lemma incrementCircuit_counts : ∀ n : ℕ,
    elemCountH (incrementCircuit n) = 0 ∧ elemCountZ (incrementCircuit n) = 0 ∧
      (incrementCircuit n).length ≤ 300 * n
  | 0 => by simp [incrementCircuit]
  | 1 => by simp [incrementCircuit]
  | 2 => by simp [incrementCircuit]
  | n + 3 => by
    have hhi := cIncHigh_counts (n + 3) (by omega)
    have ih := incrementCircuit_counts (n + 3 - (n + 3) / 2)
    rw [incrementCircuit]
    refine ⟨?_, ?_, ?_⟩
    · simp only [elemCountH_append, elemCountH_embedElemCircuit, hhi.1, ih.1]
    · simp only [elemCountZ_append, elemCountZ_embedElemCircuit, hhi.2.1, ih.2.1]
    · simp only [List.length_append, embedElemCircuit_def, List.length_map]; omega
termination_by n => n
decreasing_by omega

lemma incrementCircuit_countH (n : ℕ) : elemCountH (incrementCircuit n) = 0 :=
  (incrementCircuit_counts n).1

lemma incrementCircuit_countZ (n : ℕ) : elemCountZ (incrementCircuit n) = 0 :=
  (incrementCircuit_counts n).2.1

lemma incrementCircuit_length_le (n : ℕ) : (incrementCircuit n).length ≤ 300 * n :=
  (incrementCircuit_counts n).2.2

lemma incrementCircuit_countX_le (n : ℕ) : elemCountX (incrementCircuit n) ≤ 300 * n := by
  have := elemCount_sum_eq_length (incrementCircuit n); have := incrementCircuit_length_le n; omega

lemma incrementCircuit_countCX_le (n : ℕ) : elemCountCX (incrementCircuit n) ≤ 300 * n := by
  have := elemCount_sum_eq_length (incrementCircuit n); have := incrementCircuit_length_le n; omega

lemma incrementCircuit_countToffoli_le (n : ℕ) :
    elemCountToffoli (incrementCircuit n) ≤ 300 * n := by
  have := elemCount_sum_eq_length (incrementCircuit n); have := incrementCircuit_length_le n; omega

theorem incrementCircuit_depth_le (n : ℕ) : elemCircuitDepth (incrementCircuit n) ≤ 300 * n :=
  (elemCircuitDepth_le_length _).trans (incrementCircuit_length_le n)

theorem incrementCircuit_isClassical (n : ℕ) : elemCircuitIsClassical (incrementCircuit n) :=
  (elemCircuitIsClassical_iff_countH_countZ _).mpr
    ⟨incrementCircuit_countH n, incrementCircuit_countZ n⟩

lemma decrementCircuit_countH (n : ℕ) : elemCountH (decrementCircuit n) = 0 := by
  rw [decrementCircuit_def, elemCountH_reverse, incrementCircuit_countH]

lemma decrementCircuit_countZ (n : ℕ) : elemCountZ (decrementCircuit n) = 0 := by
  rw [decrementCircuit_def, elemCountZ_reverse, incrementCircuit_countZ]

lemma decrementCircuit_length_le (n : ℕ) : (decrementCircuit n).length ≤ 300 * n := by
  rw [decrementCircuit_def, List.length_reverse]; exact incrementCircuit_length_le n

lemma decrementCircuit_countX_le (n : ℕ) : elemCountX (decrementCircuit n) ≤ 300 * n := by
  rw [decrementCircuit_def, elemCountX_reverse]; exact incrementCircuit_countX_le n

lemma decrementCircuit_countCX_le (n : ℕ) : elemCountCX (decrementCircuit n) ≤ 300 * n := by
  rw [decrementCircuit_def, elemCountCX_reverse]; exact incrementCircuit_countCX_le n

lemma decrementCircuit_countToffoli_le (n : ℕ) :
    elemCountToffoli (decrementCircuit n) ≤ 300 * n := by
  rw [decrementCircuit_def, elemCountToffoli_reverse]; exact incrementCircuit_countToffoli_le n

theorem decrementCircuit_depth_le (n : ℕ) : elemCircuitDepth (decrementCircuit n) ≤ 300 * n :=
  (elemCircuitDepth_le_length _).trans (decrementCircuit_length_le n)

theorem decrementCircuit_isClassical (n : ℕ) : elemCircuitIsClassical (decrementCircuit n) :=
  (elemCircuitIsClassical_iff_countH_countZ _).mpr
    ⟨decrementCircuit_countH n, decrementCircuit_countZ n⟩

private lemma xList_equiv {N : ℕ} : ∀ (m : ℕ) (hm : m ≤ N) (x : Fin N → Bool),
    elemCircuitEquiv (xList (N := N) m hm) x = fun q ↦ if q.1 < m then !x q else x q
  | 0, _, x => by ext q; simp [xList]
  | m + 1, hm, x => by
    rw [xList, elemCircuitEquiv_append, Equiv.trans_apply, xList_equiv m (by omega) x,
      elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl, elemGateEquiv_x]
    ext q; by_cases hq : q = ⟨m, by omega⟩
    · subst hq; simp
    · have hne : q.1 ≠ m := fun h ↦ hq (Fin.ext h)
      simp [bitFlip_apply, hq, show q.1 < m + 1 ↔ q.1 < m by omega]

private lemma cxList_equiv {N : ℕ} (g : Fin N) (off : ℕ) :
    ∀ (m : ℕ) (hm : off + m ≤ N) (hg : ∀ j < m, g.1 ≠ off + j) (x : Fin N → Bool),
    elemCircuitEquiv (cxList g off m hm hg) x = fun q ↦
      if off ≤ q.1 ∧ q.1 < off + m then xor (x q) (x g) else x q
  | 0, _, _, x => by ext q; simp [cxList]
  | m + 1, hm, hg, x => by
    rw [cxList, elemCircuitEquiv_append, Equiv.trans_apply,
      cxList_equiv g off m (by omega) (fun j hj ↦ hg j (by omega)) x,
      elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl, cx_update]
    have hg_not : ¬ (off ≤ g.1 ∧ g.1 < off + m) :=
      fun ⟨h1, h2⟩ ↦ hg (g.1 - off) (by omega) (by omega)
    ext q; by_cases hq : q = ⟨off + m, by omega⟩
    · subst hq; simp [hg_not]
    · rw [Function.update_of_ne hq]
      have hne : q.1 ≠ off + m := fun h ↦ hq (Fin.ext h)
      simp only [show (off ≤ q.1 ∧ q.1 < off + (m + 1)) ↔ (off ≤ q.1 ∧ q.1 < off + m) by omega]

private lemma mcxList_equiv (n : ℕ) (hn : 3 ≤ n) (x : Fin (n + 1) → Bool) :
    elemCircuitEquiv (mcxList n hn) x = Function.update x ⟨n, Nat.lt_succ_self n⟩
      (xor (x ⟨n, Nat.lt_succ_self n⟩)
        (decide (∀ j : Fin (n - n / 2), x ⟨n / 2 + j.1, by omega⟩ = true))) := by
  let l := n / 2; let r := n - l; let g : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  dsimp only [mcxList]; split_ifs with hr
  · rw [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl, toffoli_update]
    have hc : (x ⟨l, by omega⟩ && x ⟨l + 1, by omega⟩) =
        decide (∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true) := by
      have h2 : (∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true) ↔
          (x ⟨l, by omega⟩ = true ∧ x ⟨l + 1, by omega⟩ = true) := by
        constructor
        · intro h; exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩
        · rintro ⟨h0, h1⟩ ⟨j, hj⟩; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          exacts [h0, h1]
      cases h0 : x ⟨l, by omega⟩ <;> cases h1 : x ⟨l + 1, by omega⟩ <;> simp [h2, h0, h1]
    rw [hc]
  · let cs : List (Fin (n + 1)) := List.ofFn fun j : Fin r ↦ ⟨l + j.1, by omega⟩
    let ancs : List (Fin (n + 1)) := List.ofFn fun j : Fin (r - 2) ↦ ⟨j.1, by omega⟩
    have hbe := barencoVChain_elemCircuitEquiv (cs := cs) (t := g) (ancs := ancs)
      (by simp [cs]; omega) (by simp [cs, ancs])
      (List.nodup_ofFn.mpr fun a b h ↦
        Fin.ext (by have hab := congrArg Fin.val h; dsimp only at hab; omega))
      (by simp [cs, g, Fin.ext_iff]; omega) (by simp [ancs, g, Fin.ext_iff]; omega)
      (by simp [cs, ancs, Fin.ext_iff]; omega) x
    rw [hbe]
    have hc : (∀ c ∈ cs, x c = true) ↔ (∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true) := by
      simp [cs]
    ext q; dsimp only [r, l] at hc; by_cases hq : q = g
    · subst hq; by_cases h : ∀ j : Fin (n - n / 2), x ⟨n / 2 + j.1, by omega⟩ = true <;>
        simp [hc, h, g]
    · by_cases h : ∀ j : Fin (n - n / 2), x ⟨n / 2 + j.1, by omega⟩ = true
      · simp [hc, h, g, hq, bitFlip_apply]
      · simp [hc, h, g, hq]

private lemma bigEndianVal_not (l : ℕ) (y : Fin l → Bool) :
    bigEndianVal l (fun i ↦ !y i) = 2 ^ l - 1 - bigEndianVal l y := by
  have hsum : bigEndianVal l (fun i ↦ !y i) + bigEndianVal l y = 2 ^ l - 1 := by
    rw [bigEndianVal, bigEndianVal, ← Finset.sum_add_distrib]
    have h1 : (∑ i : Fin l, ((if !y i then 2 ^ (l - 1 - i.1) else 0) +
        (if y i then 2 ^ (l - 1 - i.1) else 0))) = ∑ i : Fin l, 2 ^ (l - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by cases y i <;> simp
    rw [h1, Fintype.sum_equiv Fin.revPerm _ (fun i : Fin l ↦ 2 ^ i.1)
      (fun i ↦ by simp [Fin.rev, show l - 1 - i.1 = l - (i.1 + 1) by omega])]
    clear h1 y; induction l with
    | zero => simp
    | succ l ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ']; have h2 : 1 ≤ 2 ^ l := Nat.one_le_two_pow; omega
  omega

private lemma zmod_not_val (l : ℕ) (y : Fin l → Bool) :
    ((bigEndianVal l (fun i ↦ !y i) : ℕ) : ZMod (2 ^ l)) =
      -1 - ((bigEndianVal l y : ℕ) : ZMod (2 ^ l)) := by
  rw [bigEndianVal_not]
  have hlt : bigEndianVal l y < 2 ^ l := bigEndianVal_lt l y
  have hsub : ((2 ^ l - 1 - bigEndianVal l y : ℕ) : ZMod (2 ^ l)) +
      ((bigEndianVal l y : ℕ) : ZMod (2 ^ l)) + 1 = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    calc ((2 ^ l - 1 : ℕ) : ZMod (2 ^ l)) + 1
        = ((2 ^ l - 1 : ℕ) : ZMod (2 ^ l)) + ((1 : ℕ) : ZMod (2 ^ l)) := by rw [Nat.cast_one]
      _ = ((2 ^ l - 1 + 1 : ℕ) : ZMod (2 ^ l)) := by rw [← Nat.cast_add]
      _ = ((2 ^ l : ℕ) : ZMod (2 ^ l)) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
      _ = 0 := ZMod.natCast_self _
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]; exact hsub

private noncomputable def uVal {n : ℕ} (l : ℕ) (hl : l ≤ n + 1) (x : Fin (n + 1) → Bool) :
    ZMod (2 ^ l) :=
  ((bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) : ℕ) : ZMod (2 ^ l))

private noncomputable def aVal {n : ℕ} (l : ℕ) (hl : 2 * l ≤ n + 1) (x : Fin (n + 1) → Bool) :
    ZMod (2 ^ l) :=
  ((∑ j : Fin l, if x ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0 : ℕ) : ZMod (2 ^ l))

private lemma cIncBlk_equiv (n : ℕ) (hn : 3 ≤ n) (x : Fin (n + 1) → Bool) :
    let l := n / 2; let g : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let y := elemCircuitEquiv (cIncBlk n hn) x
    (∀ q : Fin (n + 1), l ≤ q.1 → y q = x q) ∧
      uVal l (by omega) y = uVal l (by omega) x + aVal l (by omega) x + (if x g then 1 else 0) := by
  intro l g y
  let f := takEmbed n l (by omega)
  let x1 := elemCircuitEquiv (cxList g l l (by omega) (fun j _ ↦ by dsimp [g]; omega)) x
  let x2 := elemCircuitEquiv (cxList g 0 l (by omega) (fun j _ ↦ by dsimp [g]; omega)) x1
  let x3 := elemCircuitEquiv (embedElemCircuit f (takahashiAddCircuit l)) x2
  let x4 := elemCircuitEquiv (cxList g l l (by omega) (fun j _ ↦ by dsimp [g]; omega)) x3
  have hy : y = elemCircuitEquiv (cxList g 0 l (by omega) (fun j _ ↦ by dsimp [g]; omega)) x4 := by
    dsimp only [y, cIncBlk, x4, x3, x2, x1, f, g, l]
    simp only [elemCircuitEquiv_append, Equiv.trans_apply]
  have hx1_eq : x1 = fun q ↦ if l ≤ q.1 ∧ q.1 < l + l then xor (x q) (x g) else x q :=
    cxList_equiv g l l (by omega) _ x
  have hx1g : x1 g = x g := by
    rw [hx1_eq]; dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hx2_eq : x2 = fun q ↦ if q.1 < l then xor (x1 q) (x g) else x1 q := by
    simpa [hx1g] using cxList_equiv g 0 l (by omega) (fun j _ ↦ by dsimp [g]; omega) x1
  have hx2g : x2 g = x g := by
    rw [hx2_eq]; dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hx1g]
  have hx3_eq : x3 = Function.extend f (elemCircuitEquiv (takahashiAddCircuit l) (x2 ∘ f)) x2 :=
    elemCircuitEquiv_embedElemCircuit f (takahashiAddCircuit l) x2
  have htak := takahashiAddCircuit_equiv l (x2 ∘ f)
  have hx3_ge : ∀ q : Fin (n + 1), l ≤ q.1 → x3 q = x2 q := fun q hq ↦ by
    rw [hx3_eq]; by_cases hlt : q.1 < 2 * l
    · have hqf : q = f ⟨q.1 - l, by omega⟩ := by
        dsimp only [f]; rw [takEmbed_lt n l (by omega) (by dsimp only; omega)]
        exact Fin.ext (by dsimp only; omega)
      rw [hqf, f.injective.extend_apply]; exact htak.1 ⟨q.1 - l, by omega⟩
    · refine Function.extend_apply' _ _ _ fun ⟨⟨i, hi⟩, h⟩ ↦ ?_
      dsimp only [f] at h; by_cases hil : i < l
      · have hti := takEmbed_lt n l (by omega) (i := ⟨i, hi⟩) hil
        rw [hti, Fin.ext_iff] at h; dsimp only at h; omega
      · have hti := takEmbed_ge n l (by omega) (i := ⟨i, hi⟩) (by dsimp only; omega)
        rw [hti, Fin.ext_iff] at h; dsimp only at h; omega
  have hx3g : x3 g = x g := (hx3_ge g (Nat.div_le_self n 2)).trans hx2g
  have hx4_eq : x4 = fun q ↦ if l ≤ q.1 ∧ q.1 < l + l then xor (x3 q) (x g) else x3 q := by
    simpa [hx3g] using cxList_equiv g l l (by omega) (fun j _ ↦ by dsimp [g]; omega) x3
  have hx4g : x4 g = x g := by
    rw [hx4_eq]; dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hx3g]
  have hy_eq : y = fun q ↦ if q.1 < l then xor (x4 q) (x g) else x4 q := by
    rw [hy]; simpa [hx4g] using cxList_equiv g 0 l (by omega) (fun j _ ↦ by dsimp [g]; omega) x4
  have hfix : ∀ q : Fin (n + 1), l ≤ q.1 → y q = x q := fun q hq ↦ by
    have hnotlt : ¬ q.1 < l := by omega
    rw [hy_eq]; dsimp only
    simp only [hnotlt, ↓reduceIte, hx4_eq, hx3_ge q hq, hx2_eq, hx1_eq]
    by_cases h1 : l ≤ q.1 ∧ q.1 < l + l <;> simp [h1]
  refine ⟨hfix, ?_⟩
  have hx2L : ∀ i : Fin l, x2 ⟨i.1, by omega⟩ =
      if x g then !x ⟨i.1, by omega⟩ else x ⟨i.1, by omega⟩ := fun i ↦ by
    simp only [hx2_eq, i.isLt, ↓reduceIte, hx1_eq, show ¬ (l ≤ i.1 ∧ i.1 < l + l) by omega]
    cases x g <;> simp
  have hx3L : bigEndianVal l (fun i : Fin l ↦ x3 ⟨i.1, by omega⟩) =
      (bigEndianVal l (fun i : Fin l ↦ x2 ⟨i.1, by omega⟩) +
        ∑ j : Fin l, if x1 ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0) % 2 ^ l := by
    have hL : bigEndianVal l (fun i : Fin l ↦ x3 ⟨i.1, by omega⟩) =
        ∑ j : Fin l, if elemCircuitEquiv (takahashiAddCircuit l) (x2 ∘ f)
            ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0 := by
      rw [bigEndianVal]; refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      have hi : (⟨i.1, by omega⟩ : Fin (n + 1)) = f ⟨l + (Fin.revPerm i).1, by omega⟩ := by
        dsimp only [f]; rw [takEmbed_ge n l (by omega) (by dsimp only; omega)]
        exact Fin.ext (by simp [Fin.val_rev]; omega)
      rw [hx3_eq, hi, f.injective.extend_apply]; simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [show l - 1 - i.1 = l - (i.1 + 1) by omega]
    rw [hL, htak.2]
    have hvA : (∑ j : Fin l, if (x2 ∘ f) ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) =
        ∑ j : Fin l, if x1 ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hf : f ⟨j.1, by omega⟩ = ⟨l + j.1, by omega⟩ := by
          dsimp only [f]; exact takEmbed_lt n l (by omega) j.isLt
        have hjlt : ¬ (l + j.1 < l) := by have := j.isLt; omega
        simp only [Function.comp_apply, hf, hx2_eq, hjlt, ↓reduceIte]
    have hvB : (∑ j : Fin l, if (x2 ∘ f) ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0) =
        bigEndianVal l (fun i : Fin l ↦ x2 ⟨i.1, by omega⟩) := by
      rw [bigEndianVal]; refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      have hf : f ⟨l + i.1, by omega⟩ = ⟨(Fin.revPerm i).1, by omega⟩ := by
        dsimp only [f]; rw [takEmbed_ge n l (by omega) (by dsimp only; omega)]
        exact Fin.ext (by simp [Fin.val_rev]; omega)
      rw [Function.comp_apply, hf]; simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [show l - 1 - (l - (i.1 + 1)) = i.1 by omega]
    rw [hvA, hvB, Nat.add_comm]
  have hyL : ∀ i : Fin l, y ⟨i.1, by omega⟩ =
      if x g then !x3 ⟨i.1, by omega⟩ else x3 ⟨i.1, by omega⟩ := fun i ↦ by
    simp only [hy_eq, i.isLt, ↓reduceIte, hx4_eq, show ¬ (l ≤ i.1 ∧ i.1 < l + l) by omega]
    cases x g <;> simp
  have hx1A : ∀ j : Fin l, x1 ⟨l + j.1, by omega⟩ =
      if x g then !x ⟨l + j.1, by omega⟩ else x ⟨l + j.1, by omega⟩ := fun j ↦ by
    simp only [hx1_eq, show l ≤ l + j.1 ∧ l + j.1 < l + l by omega]
    cases x g <;> simp
  have hu3 : uVal l (by omega) x3 = uVal l (by omega) x2 +
      ((∑ j : Fin l, if x1 ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0 : ℕ) : ZMod (2 ^ l)) := by
    dsimp only [uVal]; rw [hx3L, ZMod.natCast_mod, Nat.cast_add]
  by_cases hg : x g
  · have ha1 : ((∑ j : Fin l, if x1 ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0 : ℕ) : ZMod (2 ^ l)) =
        -1 - aVal l (by omega) x := by
      have hr1 : (∑ j : Fin l, if x1 ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0) =
          bigEndianVal l (fun i : Fin l ↦ !x ⟨l + (l - 1 - i.1), by omega⟩) := by
        rw [bigEndianVal]; refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
        simp [hx1A, hg, Fin.rev, show l - 1 - (l - (j.1 + 1)) = j.1 by omega]
      have hr2 : aVal l (by omega) x =
          ((bigEndianVal l (fun i : Fin l ↦ x ⟨l + (l - 1 - i.1), by omega⟩) : ℕ) :
            ZMod (2 ^ l)) := by
        dsimp only [aVal]; congr 1; rw [bigEndianVal]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
        simp [Fin.rev, show l - 1 - (l - (j.1 + 1)) = j.1 by omega]
      rw [hr1, zmod_not_val, ← hr2]
    have hu2 : uVal l (by omega) x2 = -1 - uVal l (by omega) x := by
      dsimp only [uVal]; rw [show (fun i : Fin l ↦ x2 ⟨i.1, by omega⟩) =
        (fun i : Fin l ↦ !x ⟨i.1, by omega⟩) from funext fun i ↦ by simp [hx2L, hg], zmod_not_val]
    have huy : uVal l (by omega) y = -1 - uVal l (by omega) x3 := by
      dsimp only [uVal]; rw [show (fun i : Fin l ↦ y ⟨i.1, by omega⟩) =
        (fun i : Fin l ↦ !x3 ⟨i.1, by omega⟩) from funext fun i ↦ by simp [hyL, hg], zmod_not_val]
    simp only [huy, hu3, ha1, hu2, hg, ↓reduceIte]; ring
  · have ha1 : ((∑ j : Fin l, if x1 ⟨l + j.1, by omega⟩ then 2 ^ j.1 else 0 : ℕ) : ZMod (2 ^ l)) =
        aVal l (by omega) x := by
      dsimp only [aVal]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [hx1A, hg]
    have hu2 : uVal l (by omega) x2 = uVal l (by omega) x := by
      dsimp only [uVal]; congr 2; ext i; simp [hx2L, hg]
    have huy : uVal l (by omega) y = uVal l (by omega) x3 := by
      dsimp only [uVal]; congr 2; ext i; simp [hyL, hg]
    simp only [huy, hu3, ha1, hu2, hg, Bool.false_eq_true, ↓reduceIte]; ring

private lemma cIncHigh_equiv (n : ℕ) (hn : 3 ≤ n) (x : Fin (n + 1) → Bool) :
    let l := n / 2; let c := decide (∀ j : Fin (n - l), x ⟨l + j.1, by omega⟩ = true)
    let y := elemCircuitEquiv (cIncHigh n hn) x
    (∀ q : Fin (n + 1), l ≤ q.1 → y q = x q) ∧
      uVal l (by omega) y = uVal l (by omega) x + (if c then 1 else 0) := by
  intro l c y
  let g : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let xL : List (ElementaryGate (n + 1)) := xList l (by omega)
  let cxL := cxList g 0 l (by omega) (fun j _ ↦ by dsimp [g]; omega)
  let blk := cIncBlk n hn; let mcx := mcxList n hn
  have hstep : ∀ z : Fin (n + 1) → Bool,
      (∀ q : Fin (n + 1), l ≤ q.1 → elemCircuitEquiv xL z q = z q) ∧
      uVal l (by omega) (elemCircuitEquiv xL z) = -1 - uVal l (by omega) z := fun z ↦ by
    have hx := xList_equiv (N := n + 1) l (by omega) z
    refine ⟨fun q hq ↦ by dsimp only [xL]; rw [hx]; simp [show ¬ (q.1 < l) by omega], ?_⟩
    dsimp only [uVal]; rw [show (fun i : Fin l ↦ elemCircuitEquiv xL z ⟨i.1, by omega⟩) =
      (fun i : Fin l ↦ !z ⟨i.1, by omega⟩) from funext fun i ↦ by
        dsimp only [xL]; rw [hx]; simp [i.isLt], zmod_not_val]
  have hcstep : ∀ z : Fin (n + 1) → Bool,
      (∀ q : Fin (n + 1), l ≤ q.1 → elemCircuitEquiv cxL z q = z q) ∧
      uVal l (by omega) (elemCircuitEquiv cxL z) =
        if z g then -1 - uVal l (by omega) z else uVal l (by omega) z := fun z ↦ by
    have hcx := cxList_equiv g 0 l (by omega) (fun j _ ↦ by dsimp [g]; omega) z
    refine ⟨fun q hq ↦ by
      dsimp only [cxL]; rw [hcx]; simp [show ¬ q.1 < l by omega], ?_⟩
    dsimp only [uVal]; by_cases hzg : z g
    · simp only [hzg, ↓reduceIte]
      rw [show (fun i : Fin l ↦ elemCircuitEquiv cxL z ⟨i.1, by omega⟩) =
        (fun i : Fin l ↦ !z ⟨i.1, by omega⟩) from funext fun i ↦ by
          dsimp only [cxL]; rw [hcx]; simp [i.isLt, hzg], zmod_not_val]
    · simp only [hzg, Bool.false_eq_true, ↓reduceIte]; congr 2; ext i
      dsimp only [cxL]; rw [hcx]; simp [i.isLt, hzg]
  have hmstep : ∀ z : Fin (n + 1) → Bool, (∀ q : Fin (n + 1), l ≤ q.1 → q ≠ g → z q = x q) →
      (∀ q : Fin (n + 1), l ≤ q.1 → q ≠ g → elemCircuitEquiv mcx z q = x q) ∧
      elemCircuitEquiv mcx z g = xor (z g) c ∧
      uVal l (by omega) (elemCircuitEquiv mcx z) = uVal l (by omega) z ∧
      aVal l (by omega) (elemCircuitEquiv mcx z) = aVal l (by omega) z := fun z hz ↦ by
    have hm := mcxList_equiv n hn z
    have hc_eq : decide (∀ j : Fin (n - l), z ⟨l + j.1, by omega⟩ = true) = c := by
      congr 1; exact propext ⟨fun h j ↦ hz ⟨l + j.1, by omega⟩ (Nat.le_add_right _ _)
        (Fin.ne_of_val_ne (by dsimp only [g]; omega)) ▸ h j,
        fun h j ↦ (hz ⟨l + j.1, by omega⟩ (Nat.le_add_right _ _)
          (Fin.ne_of_val_ne (by dsimp only [g]; omega))).trans (h j)⟩
    rw [hc_eq] at hm
    refine ⟨fun q hq hqg ↦ by rw [hm, Function.update_of_ne hqg]; exact hz q hq hqg,
      by rw [hm, Function.update_self],
      by dsimp only [uVal]; congr 2; ext i
         rw [hm, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [g]; omega))],
      by dsimp only [aVal]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
         rw [hm, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [g]; omega))]⟩
  let z1 := elemCircuitEquiv xL x; let z2 := elemCircuitEquiv cxL z1
  let z3 := elemCircuitEquiv blk z2; let z4 := elemCircuitEquiv mcx z3
  let z5 := elemCircuitEquiv xL z4; let z6 := elemCircuitEquiv blk z5
  let z7 := elemCircuitEquiv xL z6; let z8 := elemCircuitEquiv mcx z7
  let z9 := elemCircuitEquiv cxL z8
  have hy : y = elemCircuitEquiv xL z9 := by
    dsimp only [y, cIncHigh, xL, cxL, blk, mcx, z9, z8, z7, z6, z5, z4, z3, z2, z1, l, g]
    simp only [elemCircuitEquiv_append, Equiv.trans_apply]
  have h1 : (∀ q : Fin (n + 1), l ≤ q.1 → z1 q = x q) ∧
      uVal l (by omega) z1 = -1 - uVal l (by omega) x := hstep x
  have h2 : (∀ q : Fin (n + 1), l ≤ q.1 → z2 q = z1 q) ∧
      uVal l (by omega) z2 = if z1 g then -1 - uVal l (by omega) z1 else uVal l (by omega) z1 :=
    hcstep z1
  have h3 : (∀ q : Fin (n + 1), l ≤ q.1 → z3 q = z2 q) ∧
      uVal l (by omega) z3 = uVal l (by omega) z2 + aVal l (by omega) z2 +
        (if z2 g then 1 else 0) := cIncBlk_equiv n hn z2
  have h123 : ∀ q : Fin (n + 1), l ≤ q.1 → z3 q = x q := fun q hq ↦
    (h3.1 q hq).trans ((h2.1 q hq).trans (h1.1 q hq))
  have h4 : (∀ q : Fin (n + 1), l ≤ q.1 → q ≠ g → z4 q = x q) ∧ z4 g = xor (z3 g) c ∧
      uVal l (by omega) z4 = uVal l (by omega) z3 ∧
      aVal l (by omega) z4 = aVal l (by omega) z3 := hmstep z3 (fun q hq _ ↦ h123 q hq)
  have h5 : (∀ q : Fin (n + 1), l ≤ q.1 → z5 q = z4 q) ∧
      uVal l (by omega) z5 = -1 - uVal l (by omega) z4 := hstep z4
  have h6 : (∀ q : Fin (n + 1), l ≤ q.1 → z6 q = z5 q) ∧
      uVal l (by omega) z6 = uVal l (by omega) z5 + aVal l (by omega) z5 +
        (if z5 g then 1 else 0) := cIncBlk_equiv n hn z5
  have h7 : (∀ q : Fin (n + 1), l ≤ q.1 → z7 q = z6 q) ∧
      uVal l (by omega) z7 = -1 - uVal l (by omega) z6 := hstep z6
  have h567 : ∀ q : Fin (n + 1), l ≤ q.1 → z7 q = z4 q := fun q hq ↦
    (h7.1 q hq).trans ((h6.1 q hq).trans (h5.1 q hq))
  have h8 : (∀ q : Fin (n + 1), l ≤ q.1 → q ≠ g → z8 q = x q) ∧ z8 g = xor (z7 g) c ∧
      uVal l (by omega) z8 = uVal l (by omega) z7 ∧
      aVal l (by omega) z8 = aVal l (by omega) z7 :=
    hmstep z7 (fun q hq hqg ↦ (h567 q hq).trans (h4.1 q hq hqg))
  have h9 : (∀ q : Fin (n + 1), l ≤ q.1 → z9 q = z8 q) ∧
      uVal l (by omega) z9 = if z8 g then -1 - uVal l (by omega) z8 else uVal l (by omega) z8 :=
    hcstep z8
  have h10 : (∀ q : Fin (n + 1), l ≤ q.1 → y q = z9 q) ∧
      uVal l (by omega) y = -1 - uVal l (by omega) z9 := by
    rw [hy]; exact hstep z9
  have hfix : ∀ q : Fin (n + 1), l ≤ q.1 → y q = x q := fun q hq ↦ by
    rw [h10.1 q hq, h9.1 q hq]
    by_cases hqg : q = g
    · subst hqg; rw [h8.2.1, h567 g hq, h4.2.1, h123 g hq]; cases x g <;> cases c <;> simp
    · exact h8.1 q hq hqg
  refine ⟨hfix, ?_⟩
  have ha2 : aVal l (by omega) z2 = aVal l (by omega) x := by
    dsimp only [aVal]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h2.1 _ (Nat.le_add_right _ _), h1.1 _ (Nat.le_add_right _ _)]
  have ha5 : aVal l (by omega) z5 = aVal l (by omega) x := by
    dsimp only [aVal]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h5.1 _ (Nat.le_add_right _ _),
      h4.1 _ (Nat.le_add_right _ _) (Fin.ne_of_val_ne (by dsimp only [g]; omega))]
  have hg1 : z1 g = x g := h1.1 g (Nat.div_le_self n 2)
  have hg2 : z2 g = x g := (h2.1 g (Nat.div_le_self n 2)).trans hg1
  have hg3 : z3 g = x g := (h3.1 g (Nat.div_le_self n 2)).trans hg2
  have hg5 : z5 g = xor (x g) c := (h5.1 g (Nat.div_le_self n 2)).trans (hg3 ▸ h4.2.1)
  have hg8 : z8 g = x g := by
    rw [h8.2.1, h567 g (Nat.div_le_self n 2), h4.2.1, h123 g (Nat.div_le_self n 2)]
    cases x g <;> cases c <;> simp
  rw [h10.2, h9.2, hg8, h8.2.2.1, h7.2, h6.2, ha5, hg5, h5.2, h4.2.2.1, h3.2, ha2, hg2, h2.2,
    hg1, h1.2]
  by_cases hxg : x g <;> by_cases hxc : c <;> simp [hxg, hxc] <;> ring

private lemma bigEndianVal_split (m l r : ℕ) (hm : l + r = m) (x : Fin m → Bool) :
    bigEndianVal m x = 2 ^ r * bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) +
      bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) := by
  subst hm; rw [bigEndianVal, Fin.sum_univ_add, bigEndianVal, bigEndianVal, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (Fin.castAdd r i : Fin (l + r)) = ⟨i.1, by omega⟩ := rfl
    rw [h1]; cases x ⟨i.1, by omega⟩ <;>
      simp [show l + r - 1 - i.1 = l - 1 - i.1 + r by omega, pow_add, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : (Fin.natAdd l j : Fin (l + r)) = ⟨l + j.1, by omega⟩ := rfl
    rw [h2]; simp [show l + r - 1 - (l + j.1) = r - 1 - j.1 by omega]

private lemma bigEndianVal_eq_max_iff (r : ℕ) (y : Fin r → Bool) :
    bigEndianVal r y = 2 ^ r - 1 ↔ ∀ j : Fin r, y j = true := by
  have hlt : bigEndianVal r y < 2 ^ r := bigEndianVal_lt r y
  constructor
  · intro h j; by_contra hj
    have hge : 1 ≤ bigEndianVal r (fun i ↦ !y i) := by
      have hle : 2 ^ (r - 1 - j.1) ≤ bigEndianVal r (fun i ↦ !y i) :=
        (Finset.single_le_sum (f := fun i : Fin r ↦ if !y i then 2 ^ (r - 1 - i.1) else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq' (by simp [hj])
      exact (Nat.one_le_two_pow).trans hle
    have := bigEndianVal_not r y; omega
  · intro h
    have h0 : bigEndianVal r (fun i ↦ !y i) = 0 := by simp [bigEndianVal, h]
    rw [bigEndianVal_not] at h0; omega

private lemma incrementCircuit_ancilla_and_equiv : ∀ (n : ℕ) (x : Fin (n + 1) → Bool),
    elemCircuitEquiv (incrementCircuit n) x ⟨n, Nat.lt_succ_self n⟩ = x ⟨n, Nat.lt_succ_self n⟩ ∧
    (qubitIndexEquiv n (fun i : Fin n ↦
      elemCircuitEquiv (incrementCircuit n) x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 =
    ((qubitIndexEquiv n (fun i : Fin n ↦ x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 + 1) % 2 ^ n
  | 0, x => by simp [incrementCircuit]
  | 1, x => by
    rw [incrementCircuit, elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl,
      elemGateEquiv_x]
    refine ⟨by simp [bitFlip_apply], ?_⟩
    simp only [qubitIndexEquiv_def, Fin.sum_univ_one, Fin.val_zero, Nat.sub_self, pow_zero,
      bitFlip_apply]
    cases h0 : x 0 <;> simp [h0]
  | 2, x => by
    rw [incrementCircuit, elemCircuitEquiv_cons, elemCircuitEquiv_cons, elemCircuitEquiv_nil,
      Equiv.trans_refl, Equiv.trans_apply, cx_update, elemGateEquiv_x]
    refine ⟨by simp [bitFlip_apply], ?_⟩
    simp only [qubitIndexEquiv_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceSub,
      pow_one, pow_zero, bitFlip_apply, Function.update_apply, Fin.ext_iff]
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  | n + 3, x => by
    let m := n + 3; let l := m / 2; let r := m - l
    have hhi := cIncHigh_equiv m (by omega) x
    set z := elemCircuitEquiv (cIncHigh m (by omega)) x
    have ih := incrementCircuit_ancilla_and_equiv r (z ∘ lowEmbed m r (by omega))
    have hres : elemCircuitEquiv (incrementCircuit m) x =
        Function.extend (lowEmbed m r (by omega))
          (elemCircuitEquiv (incrementCircuit r) (z ∘ lowEmbed m r (by omega))) z := by
      rw [incrementCircuit, elemCircuitEquiv_append, Equiv.trans_apply]
      exact elemCircuitEquiv_embedElemCircuit _ _ z
    have hanc : elemCircuitEquiv (incrementCircuit m) x ⟨m, Nat.lt_succ_self m⟩ =
        x ⟨m, Nat.lt_succ_self m⟩ := by
      have hm_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) =
          lowEmbed m r (by omega) ⟨r, Nat.lt_succ_self r⟩ := (lowEmbed_last m r (by omega)).symm
      rw [hres, hm_eq, (lowEmbed m r (by omega)).injective.extend_apply]
      refine ih.1.trans ?_
      dsimp only [Function.comp_apply]; rw [← hm_eq]
      exact hhi.1 ⟨m, Nat.lt_succ_self m⟩ (Nat.div_le_self m 2)
    refine ⟨hanc, ?_⟩
    have hpre_U : ∀ i : Fin l, elemCircuitEquiv (incrementCircuit m) x ⟨i.1, by omega⟩ =
        z ⟨i.1, by omega⟩ := fun i ↦ by
      rw [hres]; refine Function.extend_apply' _ _ _ fun ⟨⟨j, hj⟩, h⟩ ↦ ?_
      by_cases hjr : j < r
      · have hlj := lowEmbed_lt m r (by omega) (i := ⟨j, hj⟩) hjr
        rw [hlj, Fin.ext_iff] at h; dsimp only at h; omega
      · have hj_eq : (⟨j, hj⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hj_eq, lowEmbed_last m r (by omega), Fin.ext_iff] at h; dsimp only at h; omega
    have hpre_V : ∀ j : Fin r, elemCircuitEquiv (incrementCircuit m) x ⟨l + j.1, by omega⟩ =
        elemCircuitEquiv (incrementCircuit r) (z ∘ lowEmbed m r (by omega)) ⟨j.1, by omega⟩ :=
      fun j ↦ by
        have hlj : (⟨l + j.1, by omega⟩ : Fin (m + 1)) =
            lowEmbed m r (by omega) ⟨j.1, by omega⟩ := by
          rw [lowEmbed_lt m r (by omega) j.isLt]; exact Fin.ext (by dsimp only; omega)
        rw [hres, hlj, (lowEmbed m r (by omega)).injective.extend_apply]
    have hval_U : (bigEndianVal l fun i : Fin l ↦ z ⟨i.1, by omega⟩) =
        (bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) +
          if ∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true then 1 else 0) % 2 ^ l := by
      have hz2 := congrArg ZMod.val hhi.2
      have hcast : ((bigEndianVal l fun i : Fin l ↦ x ⟨i.1, by omega⟩ : ℕ) : ZMod (2 ^ l)) +
          (if decide (∀ j : Fin (m - l), x ⟨l + j.1, by omega⟩ = true) = true then 1 else 0) =
          (((bigEndianVal l fun i : Fin l ↦ x ⟨i.1, by omega⟩) +
            if ∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true then 1 else 0 : ℕ) : ZMod (2 ^ l)) := by
        by_cases hc : ∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true <;> simp [hc, r]
      rw [uVal, ZMod.val_natCast_of_lt (bigEndianVal_lt _ _), uVal] at hz2
      change bigEndianVal l (fun i : Fin l ↦ z ⟨i.1, by omega⟩) = _ at hz2
      rw [hz2, hcast, ZMod.val_natCast]
    have hval_V : bigEndianVal r (fun j : Fin r ↦
          elemCircuitEquiv (incrementCircuit r) (z ∘ lowEmbed m r (by omega)) ⟨j.1, by omega⟩) =
        (bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) + 1) % 2 ^ r := by
      have ih2 := ih.2
      simp only [qubitIndexEquiv_def] at ih2
      change bigEndianVal r (fun j : Fin r ↦
        elemCircuitEquiv (incrementCircuit r) (z ∘ lowEmbed m r (by omega)) ⟨j.1, by omega⟩) =
        (bigEndianVal r (fun j : Fin r ↦ (z ∘ lowEmbed m r (by omega)) ⟨j.1, by omega⟩) + 1) %
          2 ^ r at ih2
      have hzV : ∀ j : Fin r, (z ∘ lowEmbed m r (by omega)) ⟨j.1, by omega⟩ =
          x ⟨l + j.1, by omega⟩ := fun j ↦ by
        have hlj : lowEmbed m r (by omega) ⟨j.1, by omega⟩ = ⟨l + j.1, by omega⟩ := by
          rw [lowEmbed_lt m r (by omega) j.isLt]; exact Fin.ext (by dsimp only; omega)
        rw [Function.comp_apply, hlj]
        exact hhi.1 ⟨l + j.1, by omega⟩ (Nat.le_add_right _ _)
      rw [ih2]; congr 2; congr 1; exact funext hzV
    have hU_lt : bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) < 2 ^ l := bigEndianVal_lt _ _
    have hV_lt : bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) < 2 ^ r :=
      bigEndianVal_lt _ _
    simp only [qubitIndexEquiv_def]
    change bigEndianVal m (fun i : Fin m ↦
      elemCircuitEquiv (incrementCircuit m) x ⟨i.1, by omega⟩) =
      (bigEndianVal m (fun i : Fin m ↦ x ⟨i.1, by omega⟩) + 1) % 2 ^ m
    rw [bigEndianVal_split m l r (by omega), bigEndianVal_split m l r (by omega)]
    rw [show (fun i : Fin l ↦ elemCircuitEquiv (incrementCircuit m) x ⟨i.1, by omega⟩) =
        (fun i : Fin l ↦ z ⟨i.1, by omega⟩) from funext hpre_U,
      show (fun j : Fin r ↦ elemCircuitEquiv (incrementCircuit m) x ⟨l + j.1, by omega⟩) =
        (fun j : Fin r ↦ elemCircuitEquiv (incrementCircuit r) (z ∘ lowEmbed m r (by omega))
          ⟨j.1, by omega⟩) from funext hpre_V,
      hval_U, hval_V, show (2 ^ m : ℕ) = 2 ^ (l + r) from congrArg (2 ^ ·) (by omega),
      pow_add, mul_comm (2 ^ l) (2 ^ r)]
    by_cases hc : ∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true
    · have hVmax := (bigEndianVal_eq_max_iff r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩)).mpr hc
      have hVp : (bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) + 1) % 2 ^ r = 0 := by
        rw [hVmax, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mod_self]
      have hite : (if ∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hc h
      rw [hite, hVp, add_zero, ← Nat.mul_mod_mul_left,
        show 2 ^ r * (bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) + 1) =
          2 ^ r * bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) +
            bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) + 1 by
          rw [mul_add, mul_one, hVmax]; have := Nat.one_le_two_pow (n := r); omega]
    · have hVlt1 : bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) + 1 < 2 ^ r := by
        have hne : bigEndianVal r (fun j : Fin r ↦ x ⟨l + j.1, by omega⟩) ≠ 2 ^ r - 1 :=
          mt (bigEndianVal_eq_max_iff r _).mp hc
        omega
      have hite : (if ∀ j : Fin r, x ⟨l + j.1, by omega⟩ = true then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hc
      rw [hite, add_zero, Nat.mod_eq_of_lt hU_lt, Nat.mod_eq_of_lt hVlt1]
      refine (Nat.mod_eq_of_lt ?_).symm
      have hU_le : bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) ≤ 2 ^ l - 1 :=
        Nat.le_sub_one_of_lt hU_lt
      have hmul : 2 ^ r * bigEndianVal l (fun i : Fin l ↦ x ⟨i.1, by omega⟩) ≤
          2 ^ r * (2 ^ l - 1) := Nat.mul_le_mul_left _ hU_le
      have h2l : 2 ^ r * (2 ^ l - 1) + 2 ^ r = 2 ^ r * 2 ^ l := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel Nat.one_le_two_pow]
      omega
termination_by n => n
decreasing_by omega

/-- Dirty ancilla `n` is invariant under `incrementCircuit n` for every initial state. -/
theorem incrementCircuit_ancilla_invariant (n : ℕ) (x : Fin (n + 1) → Bool) :
    elemCircuitEquiv (incrementCircuit n) x ⟨n, Nat.lt_succ_self n⟩ = x ⟨n, Nat.lt_succ_self n⟩ :=
  (incrementCircuit_ancilla_and_equiv n x).1

/-- Classical modular increment semantics of `incrementCircuit n` on register `0..n-1`. -/
theorem incrementCircuit_equiv (n : ℕ) (x : Fin (n + 1) → Bool) :
    qubitIndexEquiv n
      (fun i : Fin n ↦ elemCircuitEquiv (incrementCircuit n) x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
    ⟨((qubitIndexEquiv n (fun i : Fin n ↦ x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 + 1) % 2 ^ n,
      Nat.mod_lt _ (Nat.two_pow_pos n)⟩ :=
  Fin.ext (incrementCircuit_ancilla_and_equiv n x).2

/-- Unitary ket action of `incrementCircuit n` on computational basis states. -/
theorem incrementCircuit_ket (n : ℕ) (k : Fin (2 ^ n)) (g : Bool) :
    let x : Fin (n + 1) → Bool := fun q ↦
      if h : q.1 < n then (qubitIndexEquiv n).symm k ⟨q.1, h⟩ else g
    let k' : Fin (2 ^ n) := ⟨(k.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    elemCircuitUnitary (incrementCircuit n) (ket x) =
      ket (fun q ↦ if h : q.1 < n then (qubitIndexEquiv n).symm k' ⟨q.1, h⟩ else g) := by
  intro x k'
  rw [elemCircuitUnitary_ket_of_isClassical (incrementCircuit_isClassical n)]
  congr 1; ext q; by_cases h : q.1 < n
  · have he := congrArg (qubitIndexEquiv n).symm (incrementCircuit_equiv n x)
    have hpre : (fun i : Fin n ↦ x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) = (qubitIndexEquiv n).symm k :=
      funext fun i ↦ by dsimp only [x]; simp [i.isLt]
    rw [Equiv.symm_apply_apply, hpre, Equiv.apply_symm_apply] at he
    simp only [h, ↓reduceDIte]; exact congrFun he ⟨q.1, h⟩
  · have hqn : q = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show q.1 = n by have := q.isLt; omega)
    simp only [h, ↓reduceDIte]; rw [hqn, incrementCircuit_ancilla_invariant]; simp [x]

/-- Dirty ancilla `n` is invariant under `decrementCircuit n` for every initial state. -/
theorem decrementCircuit_ancilla_invariant (n : ℕ) (x : Fin (n + 1) → Bool) :
    elemCircuitEquiv (decrementCircuit n) x ⟨n, Nat.lt_succ_self n⟩ =
      x ⟨n, Nat.lt_succ_self n⟩ := by
  rw [decrementCircuit_def, elemCircuitEquiv_reverse]
  let y := (elemCircuitEquiv (incrementCircuit n)).symm x
  have hy : elemCircuitEquiv (incrementCircuit n) y = x := Equiv.apply_symm_apply _ x
  exact (hy ▸ (incrementCircuit_ancilla_invariant n y)).symm

/-- Classical modular decrement semantics of `decrementCircuit n` on register `0..n-1`. -/
theorem decrementCircuit_equiv (n : ℕ) (x : Fin (n + 1) → Bool) :
    qubitIndexEquiv n
      (fun i : Fin n ↦ elemCircuitEquiv (decrementCircuit n) x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
    ⟨((qubitIndexEquiv n (fun i : Fin n ↦ x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 +
        (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
  rw [decrementCircuit_def, elemCircuitEquiv_reverse]
  let y := (elemCircuitEquiv (incrementCircuit n)).symm x
  have hy : elemCircuitEquiv (incrementCircuit n) y = x := Equiv.apply_symm_apply _ x
  have heq := incrementCircuit_equiv n y
  rw [hy] at heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  change (qubitIndexEquiv n (fun i : Fin n ↦ x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 =
    ((qubitIndexEquiv n (fun i : Fin n ↦ y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 + 1) % 2 ^ n at hval
  have hlt := (qubitIndexEquiv n (fun i : Fin n ↦ y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).isLt
  change (qubitIndexEquiv n (fun i : Fin n ↦ y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 = _
  dsimp only
  rw [hval, Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' Nat.one_le_two_pow,
    Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Unitary ket action of `decrementCircuit n` on computational basis states. -/
theorem decrementCircuit_ket (n : ℕ) (k : Fin (2 ^ n)) (g : Bool) :
    let x : Fin (n + 1) → Bool := fun q ↦
      if h : q.1 < n then (qubitIndexEquiv n).symm k ⟨q.1, h⟩ else g
    let k' : Fin (2 ^ n) := ⟨(k.1 + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    elemCircuitUnitary (decrementCircuit n) (ket x) =
      ket (fun q ↦ if h : q.1 < n then (qubitIndexEquiv n).symm k' ⟨q.1, h⟩ else g) := by
  intro x k'
  rw [elemCircuitUnitary_ket_of_isClassical (decrementCircuit_isClassical n)]
  congr 1; ext q; by_cases h : q.1 < n
  · have he := congrArg (qubitIndexEquiv n).symm (decrementCircuit_equiv n x)
    have hpre : (fun i : Fin n ↦ x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) = (qubitIndexEquiv n).symm k :=
      funext fun i ↦ by dsimp only [x]; simp [i.isLt]
    rw [Equiv.symm_apply_apply, hpre, Equiv.apply_symm_apply] at he
    simp only [h, ↓reduceDIte]; exact congrFun he ⟨q.1, h⟩
  · have hqn : q = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show q.1 = n by have := q.isLt; omega)
    simp only [h, ↓reduceDIte]; rw [hqn, decrementCircuit_ancilla_invariant]; simp [x]

/-- Non-degenerate finite witness for `takahashiAddCircuit 2`: $3 + 2 \equiv 1 \pmod 4$. -/
theorem takahashiAddCircuit_fin_two_witness :
    let x : Fin 4 → Bool := ![true, true, false, true]
    let y := elemCircuitEquiv (takahashiAddCircuit 2) x
    elemCircuitIsClassical (takahashiAddCircuit 2) ∧
      y ⟨0, by omega⟩ = true ∧ y ⟨1, by omega⟩ = true ∧
      (∑ j : Fin 2, if y ⟨2 + j.1, by omega⟩ then 2 ^ j.1 else 0) = 1 := by
  intro x y; have h := takahashiAddCircuit_equiv 2 x
  refine ⟨takahashiAddCircuit_isClassical 2, ?_, ?_, ?_⟩
  · simpa [x] using h.1 0
  · simpa [x] using h.1 1
  · rw [h.2]; simp [Fin.sum_univ_two, x]

/-- Non-degenerate finite witness for `incrementCircuit 4` ($7 \mapsto 8$ and $15 \mapsto 0$
with dirty ancilla `true` and `false` preserved). -/
theorem incrementCircuit_fin_four_witness :
    let x₁ : Fin 5 → Bool := ![false, true, true, true, true]
    let x₂ : Fin 5 → Bool := ![true, true, true, true, false]
    elemCircuitIsClassical (incrementCircuit 4) ∧
      elemCircuitEquiv (incrementCircuit 4) x₁ ⟨4, by omega⟩ = true ∧
      (qubitIndexEquiv 4 fun i : Fin 4 ↦
        elemCircuitEquiv (incrementCircuit 4) x₁ ⟨i.1, by omega⟩).1 = 8 ∧
      elemCircuitEquiv (incrementCircuit 4) x₂ ⟨4, by omega⟩ = false ∧
      (qubitIndexEquiv 4 fun i : Fin 4 ↦
        elemCircuitEquiv (incrementCircuit 4) x₂ ⟨i.1, by omega⟩).1 = 0 := by
  intro x₁ x₂
  refine ⟨incrementCircuit_isClassical 4,
    by simpa [x₁] using incrementCircuit_ancilla_invariant 4 x₁, ?_,
    by simpa [x₂] using incrementCircuit_ancilla_invariant 4 x₂, ?_⟩
  · rw [congrArg Fin.val (incrementCircuit_equiv 4 x₁), qubitIndexEquiv_def, Fin.sum_univ_four]
    simp [x₁]
  · rw [congrArg Fin.val (incrementCircuit_equiv 4 x₂), qubitIndexEquiv_def, Fin.sum_univ_four]
    simp [x₂]

end GidneyIncrement

end QuantumInformation
