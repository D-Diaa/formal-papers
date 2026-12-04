module

public import PaperLib.LinearAlgebra.QuantumInformation.SparseBlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates

/-!
# Elementary Gate Complexity, Bitmask Operators, Block Encodings, and the Hadamard Test

This module formalizes elementary `{U₁, CX}` quantum circuits and gate counts, bitmask-flip
permutation unitaries, an explicit two-qubit `(1, 1)`-block-encoding circuit for `|0⟩⟨1|`, and the
general Hadamard test circuit for estimating transition matrix elements $\langle \psi, O \varphi
\rangle$:

1. **Universal `{U₁, CX}` gate set (`ElementaryGateOp`)**: single-qubit unitaries
   `U ∈ unitaryGroup Bool ℂ` and controlled-NOT (`CX`) gates on `n` qubits, gate counters
   `singleQubitCount`, `cnotCount`, and `elemGateCount`, matrix semantics `singleQubitMatrix`,
   `cxMatrix`, `elemGateMatrix`, and `elemCircuitMatrix`, unitarity theorems, and agreement with
   `QuantumInformation.cnotOp` on `QubitSpace n`.
2. **Bitmask-flip permutation unitaries**: `bitMaskFlipOp` ($V_j |k\rangle = |k \oplus j\rangle$)
   and its realization `bitMaskFlipCircuit` using at most `n` single-qubit `pauliXBool` gates and
   `0` `CX` gates.
3. **Explicit two-qubit `(1, 1)`-block-encoding of `|0⟩⟨1|`**: `zeroKetBraOneCircuit` with
   `1` single-qubit gate, `1` `CX` gate, and total gate count `2`, yielding an exact
   `IsExactBlockEncoding false 1` of `Matrix.single false true (1 : ℂ)` along `finTwoBoolEquiv`.
4. **Hadamard test circuit and transition amplitudes**: `phaseThetaBool`, `hadamardTestOp`, and
   `hadamardTestProb`, proving unitarity (`hadamardTestOp_mem_unitaryGroup`), the exact
   probability formula `hadamardTestProb_eq`, real/imaginary-part extraction at `θ = 0` and
   `θ = -π / 2`, and the approximation bound `norm_scale_mul_hadamardTest_sub_inner_le`
   for any `(scale, ε')`-block-encoding of `O`.
5. **Concrete examples**: separation of `|0⟩⟨1|` from `|1⟩⟨0|` for `zeroKetBraOneCircuit`,
   Hadamard test evaluation at identity operators for `θ = 0` and `θ = π`, and a single-qubit
   `rotYBool` gate circuit example.

## Main declarations

- `QuantumInformation.ElementaryGateOp`, `QuantumInformation.singleQubitCount`,
  `QuantumInformation.cnotCount`, `QuantumInformation.elemGateCount`,
  `QuantumInformation.elemGateCount_eq_singleQubitCount_add_cnotCount`,
  `QuantumInformation.singleQubitMatrix`, `QuantumInformation.cxMatrix`,
  `QuantumInformation.elemGateMatrix`, `QuantumInformation.elemCircuitMatrix`.
- `QuantumInformation.bitMaskFlipOp`, `QuantumInformation.bitMaskFlipCircuit`,
  `QuantumInformation.elemCircuitMatrix_bitMaskFlipCircuit`.
- `QuantumInformation.finTwoBoolEquiv`, `QuantumInformation.zeroKetBraOneCircuit`,
  `QuantumInformation.zeroKetBraOneCircuit_isExactBlockEncoding`.
- `QuantumInformation.phaseThetaBool`, `QuantumInformation.hadamardTestOp`,
  `QuantumInformation.hadamardTestOp_mem_unitaryGroup`, `QuantumInformation.hadamardTestProb`,
  `QuantumInformation.hadamardTestProb_eq`,
  `QuantumInformation.two_mul_hadamardTestProb_zero_sub_one`,
  `QuantumInformation.two_mul_hadamardTestProb_neg_half_pi_sub_one`,
  `QuantumInformation.norm_scale_mul_hadamardTest_sub_inner_le`.

## References

- A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. A. Smolin, and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A
  **52** (1995), 3457–3467.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniv. ed.,
  Cambridge University Press (2010), §4.5–4.7.
- A. Gilyén, Y. Su, G. H. Low, and N. Wiebe, *Quantum singular value transformation and beyond*,
  Proc. 51st ACM STOC (2019), 193–204.
-/

public section

open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator

namespace QuantumInformation

/-! ### 1. Universal `{U₁, CX}` elementary gate circuits and matrix semantics -/

section ElementaryGateSet

/-- Elementary quantum gate operations on an `n`-qubit register in the `{U₁, CX}` gate set. -/
inductive ElementaryGateOp (n : ℕ) : Type
  /-- Single-qubit unitary gate `U ∈ unitaryGroup Bool ℂ` acting on qubit `target`. -/
  | single (target : Fin n) (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
      ElementaryGateOp n
  /-- Controlled-NOT (`CX`) gate with control `ctrl` and target `target ≠ ctrl`. -/
  | cx (ctrl target : Fin n) (h : ctrl ≠ target) : ElementaryGateOp n

/-- Number of single-qubit gates in an elementary gate circuit. -/
def singleQubitCount {n : ℕ} : List (ElementaryGateOp n) → ℕ
  | [] => 0
  | .single _ _ _ :: gs => singleQubitCount gs + 1
  | .cx _ _ _ :: gs => singleQubitCount gs

/-- Definitional expansion of `singleQubitCount`. -/
lemma singleQubitCount_def {n : ℕ} (gs : List (ElementaryGateOp n)) :
    singleQubitCount gs = match gs with
      | [] => 0
      | .single _ _ _ :: gs' => singleQubitCount gs' + 1
      | .cx _ _ _ :: gs' => singleQubitCount gs' := by
  cases gs with
  | nil => rfl
  | cons g gs' => cases g <;> rfl

/-- `singleQubitCount` of the empty circuit is `0`. -/
@[simp, grind =]
lemma singleQubitCount_nil (n : ℕ) :
    singleQubitCount ([] : List (ElementaryGateOp n)) = 0 := by
  rfl

/-- `singleQubitCount` increments by `1` on a `.single` gate. -/
@[simp, grind =]
lemma singleQubitCount_cons_single {n : ℕ} (t : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (gs : List (ElementaryGateOp n)) :
    singleQubitCount (.single t U hU :: gs) = singleQubitCount gs + 1 := by
  rfl

/-- `singleQubitCount` is unchanged by prepending a `.cx` gate. -/
@[simp, grind =]
lemma singleQubitCount_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (gs : List (ElementaryGateOp n)) :
    singleQubitCount (.cx c t h :: gs) = singleQubitCount gs := by
  rfl

/-- `singleQubitCount` is additive under circuit concatenation. -/
@[simp, grind =]
lemma singleQubitCount_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGateOp n)) :
    singleQubitCount (gs₁ ++ gs₂) = singleQubitCount gs₁ + singleQubitCount gs₂ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih => cases g <;> simp [ih]; omega

/-- Number of controlled-NOT (`CX`) gates in an elementary gate circuit. -/
def cnotCount {n : ℕ} : List (ElementaryGateOp n) → ℕ
  | [] => 0
  | .single _ _ _ :: gs => cnotCount gs
  | .cx _ _ _ :: gs => cnotCount gs + 1

/-- Definitional expansion of `cnotCount`. -/
lemma cnotCount_def {n : ℕ} (gs : List (ElementaryGateOp n)) :
    cnotCount gs = match gs with
      | [] => 0
      | .single _ _ _ :: gs' => cnotCount gs'
      | .cx _ _ _ :: gs' => cnotCount gs' + 1 := by
  cases gs with
  | nil => rfl
  | cons g gs' => cases g <;> rfl

/-- `cnotCount` of the empty circuit is `0`. -/
@[simp, grind =]
lemma cnotCount_nil (n : ℕ) :
    cnotCount ([] : List (ElementaryGateOp n)) = 0 := by
  rfl

/-- `cnotCount` is unchanged by prepending a `.single` gate. -/
@[simp, grind =]
lemma cnotCount_cons_single {n : ℕ} (t : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (gs : List (ElementaryGateOp n)) :
    cnotCount (.single t U hU :: gs) = cnotCount gs := by
  rfl

/-- `cnotCount` increments by `1` on a `.cx` gate. -/
@[simp, grind =]
lemma cnotCount_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (gs : List (ElementaryGateOp n)) :
    cnotCount (.cx c t h :: gs) = cnotCount gs + 1 := by
  rfl

/-- `cnotCount` is additive under circuit concatenation. -/
@[simp, grind =]
lemma cnotCount_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGateOp n)) :
    cnotCount (gs₁ ++ gs₂) = cnotCount gs₁ + cnotCount gs₂ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih => cases g <;> simp [ih]; omega

/-- Total number of elementary gates in a circuit. -/
def elemGateCount {n : ℕ} (gs : List (ElementaryGateOp n)) : ℕ :=
  gs.length

/-- Definitional expansion of `elemGateCount`. -/
lemma elemGateCount_def {n : ℕ} (gs : List (ElementaryGateOp n)) :
    elemGateCount gs = gs.length := by
  rfl

/-- `elemGateCount` of the empty circuit is `0`. -/
@[simp, grind =]
lemma elemGateCount_nil (n : ℕ) :
    elemGateCount ([] : List (ElementaryGateOp n)) = 0 := by
  rfl

/-- `elemGateCount` increments by `1` on a `.single` gate. -/
@[simp, grind =]
lemma elemGateCount_cons_single {n : ℕ} (t : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (gs : List (ElementaryGateOp n)) :
    elemGateCount (.single t U hU :: gs) = elemGateCount gs + 1 := by
  rfl

/-- `elemGateCount` increments by `1` on a `.cx` gate. -/
@[simp, grind =]
lemma elemGateCount_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (gs : List (ElementaryGateOp n)) :
    elemGateCount (.cx c t h :: gs) = elemGateCount gs + 1 := by
  rfl

/-- `elemGateCount` is additive under circuit concatenation. -/
@[simp, grind =]
lemma elemGateCount_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGateOp n)) :
    elemGateCount (gs₁ ++ gs₂) = elemGateCount gs₁ + elemGateCount gs₂ :=
  List.length_append

/-- Total gate count decomposes as single-qubit gate count plus `CX` gate count. -/
theorem elemGateCount_eq_singleQubitCount_add_cnotCount {n : ℕ}
    (gs : List (ElementaryGateOp n)) :
    elemGateCount gs = singleQubitCount gs + cnotCount gs := by
  induction gs with
  | nil => simp
  | cons g gs ih => cases g <;> (simp [ih]; omega)

/-- Embedding of a single-qubit matrix `U : Matrix Bool Bool ℂ` acting on coordinate `target`
of an `n`-qubit register and as the identity on all other coordinates `i ≠ target`. -/
def singleQubitMatrix {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if (∀ i : Fin n, i ≠ target → x i = y i) then U (x target) (y target) else 0

/-- Definitional expansion of `singleQubitMatrix`. -/
lemma singleQubitMatrix_def {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ) :
    singleQubitMatrix target U =
      Matrix.of fun x y ↦
        if (∀ i : Fin n, i ≠ target → x i = y i) then U (x target) (y target) else 0 := by
  rfl

/-- Entrywise evaluation of `singleQubitMatrix`. -/
@[simp, grind =]
lemma singleQubitMatrix_apply {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    singleQubitMatrix target U x y =
      if (∀ i : Fin n, i ≠ target → x i = y i) then U (x target) (y target) else 0 := by
  rfl

/-- Applying `singleQubitMatrix` to the single-qubit identity yields the multi-qubit identity. -/
@[simp]
lemma singleQubitMatrix_one {n : ℕ} (target : Fin n) :
    singleQubitMatrix target (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp
  · have hne : (∃ i : Fin n, i ≠ target ∧ x i ≠ y i) ∨
        ((∀ i : Fin n, i ≠ target → x i = y i) ∧ x target ≠ y target) := by
      by_cases hall : ∀ i : Fin n, i ≠ target → x i = y i
      · exact Or.inr ⟨hall, fun ht ↦ h (funext fun i ↦
          if hi : i = target then hi ▸ ht else hall i hi)⟩
      · push Not at hall; exact Or.inl hall
    rcases hne with ⟨i, hi, hxy⟩ | ⟨hall, ht⟩
    · have hnot : ¬ (∀ j : Fin n, j ≠ target → x j = y j) := fun f ↦ hxy (f i hi)
      simp [h, hnot]
    · simp [h, ht]

/-- Conjugate transposition commutes with `singleQubitMatrix`. -/
@[simp]
lemma singleQubitMatrix_conjTranspose {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ) :
    (singleQubitMatrix target U)ᴴ = singleQubitMatrix target Uᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, singleQubitMatrix_apply, singleQubitMatrix_apply]
  by_cases h : ∀ i : Fin n, i ≠ target → x i = y i
  · have h' : ∀ i : Fin n, i ≠ target → y i = x i := fun i hi ↦ (h i hi).symm
    simp only [eq_true h, eq_true h', ↓reduceIte]
    rfl
  · have h' : ¬ (∀ i : Fin n, i ≠ target → y i = x i) := fun f ↦ h fun i hi ↦ (f i hi).symm
    simp only [h, h', ↓reduceIte, star_zero]

/-- Matrix multiplication of two single-qubit gates on the same `target` multiplies their
`2 × 2` matrices. -/
lemma singleQubitMatrix_mul {n : ℕ} (target : Fin n) (U V : Matrix Bool Bool ℂ) :
    singleQubitMatrix target U * singleQubitMatrix target V =
      singleQubitMatrix target (U * V) := by
  ext x y
  rw [Matrix.mul_apply, singleQubitMatrix_apply]
  by_cases hxy : ∀ i : Fin n, i ≠ target → x i = y i
  · simp only [eq_true hxy, ↓reduceIte]
    have hsupp : ∀ z : Fin n → Bool,
        z ≠ Function.update x target false → z ≠ Function.update x target true →
          singleQubitMatrix target U x z * singleQubitMatrix target V z y = 0 := by
      intro z hz1 hz2
      have hne : ¬ (∀ i : Fin n, i ≠ target → x i = z i) := by
        intro hall
        have hEq : z = Function.update x target (z target) := by
          ext i
          by_cases hi : i = target
          · subst hi; simp
          · simp [Function.update_of_ne hi, hall i hi]
        cases hzt : z target
        · exact hz1 (hzt ▸ hEq)
        · exact hz2 (hzt ▸ hEq)
      simp [hne]
    have hdisj : Function.update x target false ≠ Function.update x target true := by
      intro heq
      have ht := congrFun heq target
      simp at ht
    rw [Finset.sum_eq_add_of_mem (Function.update x target false) (Function.update x target true)
      (Finset.mem_univ _) (Finset.mem_univ _) hdisj (fun z _ hz ↦ hsupp z hz.1 hz.2)]
    have hf : ∀ i : Fin n, i ≠ target → x i = Function.update x target false i := fun i hi ↦ by
      simp [Function.update_of_ne hi]
    have ht : ∀ i : Fin n, i ≠ target → x i = Function.update x target true i := fun i hi ↦ by
      simp [Function.update_of_ne hi]
    have hfy : ∀ i : Fin n, i ≠ target → Function.update x target false i = y i := fun i hi ↦ by
      rw [Function.update_of_ne hi, hxy i hi]
    have hty : ∀ i : Fin n, i ≠ target → Function.update x target true i = y i := fun i hi ↦ by
      rw [Function.update_of_ne hi, hxy i hi]
    simp [eq_true hf, eq_true ht, eq_true hfy, eq_true hty, Matrix.mul_apply]
    ring
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : ∀ i : Fin n, i ≠ target → x i = z i
    · have hzy : ¬ (∀ i : Fin n, i ≠ target → z i = y i) :=
        fun h2 ↦ hxy fun i hi ↦ (hxz i hi).trans (h2 i hi)
      simp [hzy]
    · simp [hxz]

/-- `singleQubitMatrix target U` is unitary whenever `U ∈ Matrix.unitaryGroup Bool ℂ`. -/
theorem singleQubitMatrix_mem_unitaryGroup {n : ℕ} (target : Fin n) {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    singleQubitMatrix target U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [singleQubitMatrix_conjTranspose, singleQubitMatrix_mul, hU, singleQubitMatrix_one]

/-- Action of `singleQubitMatrix target U` on a computational basis vector `Pi.single x 1`. -/
lemma singleQubitMatrix_mulVec_single {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ)
    (x : Fin n → Bool) :
    singleQubitMatrix target U *ᵥ Pi.single x 1 =
      U (x target) (x target) • Pi.single x 1 +
        U (!(x target)) (x target) • Pi.single (bitFlip target x) 1 := by
  ext y
  rw [Matrix.mulVec_single_one, Matrix.col_apply, singleQubitMatrix_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hy : ∀ i : Fin n, i ≠ target → y i = x i
  · simp only [eq_true hy, ↓reduceIte]
    by_cases hyt : y target = x target
    · have hyx : y = x := funext fun i ↦ if hi : i = target then hi ▸ hyt else hy i hi
      have hne : x ≠ bitFlip target x := fun h ↦ by
        have ht := congrFun h target
        rw [bitFlip_same] at ht
        cases x target <;> simp at ht
      simp [hyx, hne]
    · have hyb : y = bitFlip target x := by
        ext i
        by_cases hi : i = target
        · subst hi; rw [bitFlip_same]; cases hxt : x i <;> cases hyt' : y i <;> simp_all
        · rw [bitFlip_ne x hi]; exact hy i hi
      have hne : bitFlip target x ≠ x := fun h ↦ hyt (congrFun (hyb ▸ h) target)
      simp [hyb, hne, bitFlip_same]
  · have hne₁ : y ≠ x := fun h ↦ hy fun i _ ↦ congrFun h i
    have hne₂ : y ≠ bitFlip target x := fun h ↦ hy fun i hi ↦ by
      rw [h, bitFlip_ne x hi]
    simp [hy, hne₁, hne₂]

/-- Action of `singleQubitMatrix target U` on a computational basis ket `(ket x).ofLp`. -/
theorem singleQubitMatrix_mulVec_ket {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ)
    (x : Fin n → Bool) :
    singleQubitMatrix target U *ᵥ (ket x).ofLp =
      U (x target) (x target) • (ket x).ofLp +
        U (!(x target)) (x target) • (ket (bitFlip target x)).ofLp := by
  simpa [ket_def] using singleQubitMatrix_mulVec_single target U x

/-- Action of `(singleQubitMatrix target U).toEuclideanLin` on `ket x : QubitSpace n`. -/
theorem toEuclideanLin_singleQubitMatrix_ket {n : ℕ} (target : Fin n) (U : Matrix Bool Bool ℂ)
    (x : Fin n → Bool) :
    (singleQubitMatrix target U).toEuclideanLin (ket x) =
      U (x target) (x target) • ket x + U (!(x target)) (x target) • ket (bitFlip target x) := by
  ext y
  have h := congrFun (singleQubitMatrix_mulVec_ket target U x) y
  simpa [Matrix.toLpLin_apply] using h

/-- Applying `singleQubitMatrix target pauliXBool` flips qubit `target` on basis vectors. -/
lemma singleQubitMatrix_pauliXBool_mulVec_single {n : ℕ} (target : Fin n)
    (x : Fin n → Bool) :
    singleQubitMatrix target pauliXBool *ᵥ Pi.single x 1 = Pi.single (bitFlip target x) 1 := by
  rw [singleQubitMatrix_mulVec_single]
  cases x target <;> simp

/-- Two-qubit controlled-NOT (`CX`) matrix on `Fin n → Bool` with control `c` and target
`t ≠ c`, flipping coordinate `t` if and only if coordinate `c` is `true`. -/
def cxMatrix {n : ℕ} {c t : Fin n} (_h : c ≠ t) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = (if y c then bitFlip t y else y) then 1 else 0

/-- Definitional expansion of `cxMatrix`. -/
lemma cxMatrix_def {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    cxMatrix h = Matrix.of fun x y ↦ if x = (if y c then bitFlip t y else y) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `cxMatrix`. -/
@[simp, grind =]
lemma cxMatrix_apply {n : ℕ} {c t : Fin n} (h : c ≠ t) (x y : Fin n → Bool) :
    cxMatrix h x y = if x = (if y c then bitFlip t y else y) then 1 else 0 := by
  rfl

private lemma cnotStep_involutive {n : ℕ} {c t : Fin n} (h : c ≠ t) (x : Fin n → Bool) :
    (let y := if x c then bitFlip t x else x; if y c then bitFlip t y else y) = x := by
  by_cases hc : x c = true
  · simp [hc, bitFlip_ne x h]
  · simp [hc]

private lemma cnotStep_eq_iff {n : ℕ} {c t : Fin n} (h : c ≠ t) (x y : Fin n → Bool) :
    (x = if y c then bitFlip t y else y) ↔ (y = if x c then bitFlip t x else x) := by
  constructor <;> intro heq <;> subst heq <;> exact (cnotStep_involutive h _).symm

/-- `cxMatrix h` is Hermitian (and symmetric). -/
@[simp]
lemma cxMatrix_conjTranspose {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (cxMatrix h)ᴴ = cxMatrix h := by
  ext x y
  rw [Matrix.conjTranspose_apply, cxMatrix_apply, cxMatrix_apply]
  simp only [cnotStep_eq_iff h y x]
  split_ifs <;> simp

/-- `cxMatrix h` is an involution: `(cxMatrix h) * (cxMatrix h) = 1`. -/
@[simp]
theorem cxMatrix_mul_self {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    cxMatrix h * cxMatrix h = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ z : Fin n → Bool,
      cxMatrix h x z * cxMatrix h z y =
        if z = (if x c then bitFlip t x else x) then (if x = y then 1 else 0) else 0 := by
    intro z
    rw [cxMatrix_apply, cxMatrix_apply]
    simp only [cnotStep_eq_iff h x z]
    by_cases hz : z = (if x c then bitFlip t x else x)
    · subst hz
      have hinj :
          ((if x c then bitFlip t x else x) = if y c then bitFlip t y else y) ↔ x = y := by
        rw [cnotStep_eq_iff h, cnotStep_involutive h, eq_comm]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hinj, hxy]
    · simp [hz]
  simp_rw [hterm]
  simp

/-- `cxMatrix h` belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem cxMatrix_mem_unitaryGroup {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    cxMatrix h ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cxMatrix_conjTranspose,
    cxMatrix_mul_self]

/-- Action of `cxMatrix h` on a computational basis vector `Pi.single x 1`. -/
theorem cxMatrix_mulVec_single {n : ℕ} {c t : Fin n} (h : c ≠ t) (x : Fin n → Bool) :
    cxMatrix h *ᵥ Pi.single x 1 = Pi.single (if x c then bitFlip t x else x) 1 := by
  ext y
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, cxMatrix_apply, Pi.single_apply]

/-- On `QubitSpace n`, `(cxMatrix h).toEuclideanLin` acts on basis kets identically to
`cnotOp h`. -/
lemma toEuclideanLin_cxMatrix_ket {n : ℕ} {c t : Fin n} (h : c ≠ t) (x : Fin n → Bool) :
    (cxMatrix h).toEuclideanLin (ket x) = cnotOp h (ket x) := by
  rw [cnotOp_ket]
  ext y
  simp [Matrix.toLpLin_apply, ket_def]

/-- The Euclidean linear map induced by `cxMatrix h` coincides with `cnotOp h` on
`QubitSpace n`. -/
theorem toEuclideanLin_cxMatrix_eq_cnotOp {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (cxMatrix h).toEuclideanLin = (cnotOp h).toLinearMap := by
  refine LinearMap.ext fun ψ ↦ ?_
  have hsum : ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by
    ext y
    simp [Finset.sum_apply, ket_apply]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, map_smul, toEuclideanLin_cxMatrix_ket]
  rfl

/-- Matrix semantics of a single `ElementaryGateOp n`. -/
def elemGateMatrix {n : ℕ} :
    ElementaryGateOp n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | .single t U _ => singleQubitMatrix t U
  | .cx _ _ h => cxMatrix h

/-- Definitional expansion of `elemGateMatrix`. -/
lemma elemGateMatrix_def {n : ℕ} (g : ElementaryGateOp n) :
    elemGateMatrix g = match g with
      | .single t U _ => singleQubitMatrix t U
      | .cx _ _ h => cxMatrix h := by
  cases g <;> rfl

/-- Evaluation of `elemGateMatrix` on a single-qubit gate. -/
@[simp, grind =]
lemma elemGateMatrix_single {n : ℕ} (t : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    elemGateMatrix (.single t U hU) = singleQubitMatrix t U := by
  rfl

/-- Evaluation of `elemGateMatrix` on a `CX` gate. -/
@[simp, grind =]
lemma elemGateMatrix_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    elemGateMatrix (.cx c t h) = cxMatrix h := by
  rfl

/-- Every `ElementaryGateOp n` defines a unitary matrix on `Fin n → Bool`. -/
theorem elemGateMatrix_mem_unitaryGroup {n : ℕ} (g : ElementaryGateOp n) :
    elemGateMatrix g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  cases g with
  | single t U hU => exact singleQubitMatrix_mem_unitaryGroup t hU
  | cx c t h => exact cxMatrix_mem_unitaryGroup h

/-- Matrix semantics of a sequence `List (ElementaryGateOp n)` applied in list order (the head
gate acts first on the input vector, so `g :: gs` acts as
`elemCircuitMatrix gs * elemGateMatrix g`). -/
def elemCircuitMatrix {n : ℕ} :
    List (ElementaryGateOp n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | g :: gs => elemCircuitMatrix gs * elemGateMatrix g

/-- Definitional expansion of `elemCircuitMatrix`. -/
lemma elemCircuitMatrix_def {n : ℕ} (gs : List (ElementaryGateOp n)) :
    elemCircuitMatrix gs = match gs with
      | [] => 1
      | g :: gs' => elemCircuitMatrix gs' * elemGateMatrix g := by
  cases gs <;> rfl

/-- `elemCircuitMatrix` of the empty gate list is the identity matrix. -/
@[simp, grind =]
lemma elemCircuitMatrix_nil (n : ℕ) :
    elemCircuitMatrix ([] : List (ElementaryGateOp n)) = 1 := by
  rfl

/-- `elemCircuitMatrix` on `g :: gs` applies `elemGateMatrix g` first and `elemCircuitMatrix gs`
second. -/
@[simp, grind =]
lemma elemCircuitMatrix_cons {n : ℕ} (g : ElementaryGateOp n)
    (gs : List (ElementaryGateOp n)) :
    elemCircuitMatrix (g :: gs) = elemCircuitMatrix gs * elemGateMatrix g := by
  rfl

/-- `elemCircuitMatrix` distributes contravariantly over list concatenation. -/
@[simp, grind =]
lemma elemCircuitMatrix_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGateOp n)) :
    elemCircuitMatrix (gs₁ ++ gs₂) = elemCircuitMatrix gs₂ * elemCircuitMatrix gs₁ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih => simp [ih, Matrix.mul_assoc]

/-- Every elementary gate circuit compiles to a unitary matrix on `Fin n → Bool`. -/
theorem elemCircuitMatrix_mem_unitaryGroup {n : ℕ} (gs : List (ElementaryGateOp n)) :
    elemCircuitMatrix gs ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  induction gs with
  | nil => simp
  | cons g gs ih => exact mul_mem ih (elemGateMatrix_mem_unitaryGroup g)

end ElementaryGateSet

/-! ### 2. Bitmask-flip permutation unitaries and `X`-gate circuit synthesis -/

section BitMaskFlip

/-- Bitmask-flip permutation matrix $V_j$ on `Fin n → Bool` sending $|k\rangle \mapsto
|k \oplus j\rangle$. -/
def bitMaskFlipOp {n : ℕ} (j : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = (fun i ↦ xor (y i) (j i)) then 1 else 0

/-- Definitional expansion of `bitMaskFlipOp`. -/
lemma bitMaskFlipOp_def {n : ℕ} (j : Fin n → Bool) :
    bitMaskFlipOp j = Matrix.of fun x y ↦ if x = (fun i ↦ xor (y i) (j i)) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `bitMaskFlipOp`. -/
@[simp, grind =]
lemma bitMaskFlipOp_apply {n : ℕ} (j x y : Fin n → Bool) :
    bitMaskFlipOp j x y = if x = (fun i ↦ xor (y i) (j i)) then 1 else 0 := by
  rfl

private lemma bitMaskFlipOp_eq_iff {n : ℕ} (j x y : Fin n → Bool) :
    (x = fun i ↦ xor (y i) (j i)) ↔ (y = fun i ↦ xor (x i) (j i)) := by
  constructor <;> intro h <;> subst h <;> ext i <;> simp

/-- `bitMaskFlipOp j` is Hermitian. -/
@[simp]
lemma bitMaskFlipOp_conjTranspose {n : ℕ} (j : Fin n → Bool) :
    (bitMaskFlipOp j)ᴴ = bitMaskFlipOp j := by
  ext x y
  rw [Matrix.conjTranspose_apply, bitMaskFlipOp_apply, bitMaskFlipOp_apply]
  simp only [bitMaskFlipOp_eq_iff j y x]
  split_ifs <;> simp

/-- `bitMaskFlipOp j` is an involution: `bitMaskFlipOp j * bitMaskFlipOp j = 1`. -/
@[simp]
theorem bitMaskFlipOp_mul_self {n : ℕ} (j : Fin n → Bool) :
    bitMaskFlipOp j * bitMaskFlipOp j = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ z : Fin n → Bool,
      bitMaskFlipOp j x z * bitMaskFlipOp j z y =
        if z = (fun i ↦ xor (x i) (j i)) then (if x = y then 1 else 0) else 0 := by
    intro z
    rw [bitMaskFlipOp_apply, bitMaskFlipOp_apply]
    simp only [bitMaskFlipOp_eq_iff j x z]
    by_cases hz : z = fun i ↦ xor (x i) (j i)
    · subst hz
      have hinj : ((fun i ↦ xor (x i) (j i)) = fun i ↦ xor (y i) (j i)) ↔ x = y :=
        ⟨fun h ↦ funext fun i ↦ by simpa using congrArg (fun f ↦ xor (f i) (j i)) h,
          fun h ↦ h ▸ rfl⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hinj, hxy]
    · simp [hz]
  simp_rw [hterm]
  simp

/-- `bitMaskFlipOp j` belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem bitMaskFlipOp_mem_unitaryGroup {n : ℕ} (j : Fin n → Bool) :
    bitMaskFlipOp j ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, bitMaskFlipOp_conjTranspose,
    bitMaskFlipOp_mul_self]

/-- Action of `bitMaskFlipOp j` on a computational basis vector `Pi.single y 1`. -/
theorem bitMaskFlipOp_mulVec_single {n : ℕ} (j y : Fin n → Bool) :
    bitMaskFlipOp j *ᵥ Pi.single y 1 = Pi.single (fun i ↦ xor (y i) (j i)) 1 := by
  ext x
  simp [Matrix.mulVec_single, Pi.single_apply]

/-- Elementary circuit realizing `bitMaskFlipOp j` as a list of single-qubit `pauliXBool` gates
at those coordinates `i : Fin n` where `j i = true`. -/
def bitMaskFlipCircuit {n : ℕ} (j : Fin n → Bool) : List (ElementaryGateOp n) :=
  ((List.finRange n).filter fun i ↦ j i).map
    fun i ↦ ElementaryGateOp.single i pauliXBool pauliXBool_mem_unitaryGroup

/-- Definitional expansion of `bitMaskFlipCircuit`. -/
lemma bitMaskFlipCircuit_def {n : ℕ} (j : Fin n → Bool) :
    bitMaskFlipCircuit j =
      ((List.finRange n).filter fun i ↦ j i).map
        fun i ↦ ElementaryGateOp.single i pauliXBool pauliXBool_mem_unitaryGroup := by
  rfl

private def listMask {n : ℕ} : List (Fin n) → Fin n → Bool
  | [] => fun _ ↦ false
  | i :: is => fun k ↦ xor (listMask is k) (decide (k = i))

private lemma elemCircuitMatrix_map_pauliX {n : ℕ} (l : List (Fin n)) :
    elemCircuitMatrix
        (l.map fun i ↦ ElementaryGateOp.single i pauliXBool pauliXBool_mem_unitaryGroup) =
      bitMaskFlipOp (listMask l) := by
  induction l with
  | nil =>
    ext x y
    simp [listMask, Matrix.one_apply]
  | cons i is ih =>
    ext x y
    have hmul :
        elemCircuitMatrix
            ((i :: is).map fun k ↦
              ElementaryGateOp.single k pauliXBool pauliXBool_mem_unitaryGroup) *ᵥ
            Pi.single y 1 =
          bitMaskFlipOp (listMask (i :: is)) *ᵥ Pi.single y 1 := by
      rw [List.map_cons, elemCircuitMatrix_cons, elemGateMatrix_single, ih,
        ← Matrix.mulVec_mulVec, singleQubitMatrix_pauliXBool_mulVec_single,
        bitMaskFlipOp_mulVec_single, bitMaskFlipOp_mulVec_single]
      congr 1
      ext k
      by_cases hki : k = i
      · subst hki; simp [listMask, bitFlip_same]
      · simp [listMask, bitFlip_ne y hki, hki]
    have hx := congrFun hmul x
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hx

private lemma listMask_eq_mem_of_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) (k : Fin n) :
    listMask l k = decide (k ∈ l) := by
  induction l with
  | nil => simp [listMask]
  | cons i is ih =>
    rw [List.nodup_cons] at hl
    have hmem : listMask is k = decide (k ∈ is) := ih hl.2
    simp only [listMask, hmem, List.mem_cons]
    by_cases hki : k = i
    · subst hki; simp [hl.1]
    · simp [hki]

/-- `bitMaskFlipCircuit j` compiles exactly to `bitMaskFlipOp j`. -/
@[simp, grind =]
theorem elemCircuitMatrix_bitMaskFlipCircuit {n : ℕ} (j : Fin n → Bool) :
    elemCircuitMatrix (bitMaskFlipCircuit j) = bitMaskFlipOp j := by
  rw [bitMaskFlipCircuit_def, elemCircuitMatrix_map_pauliX]
  congr 1
  ext k
  have hnodup : ((List.finRange n).filter fun i ↦ j i).Nodup :=
    (List.nodup_finRange n).filter _
  rw [listMask_eq_mem_of_nodup hnodup k]
  simp

private lemma cnotCount_map_single {n : ℕ} (l : List (Fin n)) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    cnotCount (l.map fun i ↦ ElementaryGateOp.single i U hU) = 0 := by
  induction l with
  | nil => simp
  | cons i is ih => simp [ih]

private lemma singleQubitCount_map_single {n : ℕ} (l : List (Fin n)) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    singleQubitCount (l.map fun i ↦ ElementaryGateOp.single i U hU) = l.length := by
  induction l with
  | nil => simp
  | cons i is ih => simp [ih]

/-- `bitMaskFlipCircuit j` uses `0` `CX` gates. -/
@[simp, grind =]
theorem cnotCount_bitMaskFlipCircuit {n : ℕ} (j : Fin n → Bool) :
    cnotCount (bitMaskFlipCircuit j) = 0 := by
  rw [bitMaskFlipCircuit_def, cnotCount_map_single]

/-- `bitMaskFlipCircuit j` uses at most `n` single-qubit gates. -/
theorem singleQubitCount_bitMaskFlipCircuit_le {n : ℕ} (j : Fin n → Bool) :
    singleQubitCount (bitMaskFlipCircuit j) ≤ n := by
  rw [bitMaskFlipCircuit_def, singleQubitCount_map_single]
  exact (List.length_filter_le _ _).trans_eq (List.length_finRange)

end BitMaskFlip

/-! ### 3. Explicit two-qubit `(1, 1)`-block-encoding circuit for `|0⟩⟨1|` -/

section ZeroKetBraOne

/-- Equivalence `(Fin 2 → Bool) ≃ Bool × Bool` sending a two-qubit bitstring `f` to `(f 0, f 1)`.
-/
def finTwoBoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Definitional expansion of `finTwoBoolEquiv`. -/
lemma finTwoBoolEquiv_def :
    finTwoBoolEquiv =
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl } := by
  rfl

/-- Forward evaluation of `finTwoBoolEquiv`. -/
@[simp, grind =]
lemma finTwoBoolEquiv_apply (f : Fin 2 → Bool) :
    finTwoBoolEquiv f = (f 0, f 1) := by
  rfl

/-- Inverse evaluation of `finTwoBoolEquiv`. -/
@[simp, grind =]
lemma finTwoBoolEquiv_symm_apply (p : Bool × Bool) (i : Fin 2) :
    finTwoBoolEquiv.symm p i = if i = 0 then p.1 else p.2 := by
  rfl

/-- Reindexing `cxMatrix` with control `0` and target `1` along `finTwoBoolEquiv` agrees with
`controlledNot (· = true)`. -/
theorem cxMatrix_reindex_eq_controlledNot :
    (cxMatrix (by decide : (0 : Fin 2) ≠ 1)).reindex finTwoBoolEquiv finTwoBoolEquiv =
      controlledNot (fun b : Bool ↦ b = true) := by
  have hflip : ∀ a b : Bool,
      bitFlip (1 : Fin 2) (finTwoBoolEquiv.symm (a, b)) = finTwoBoolEquiv.symm (a, !b) := by
    intro a b; ext i; fin_cases i <;> simp [bitFlip_eval]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, cxMatrix_apply,
    controlledNot_def, controlledGate_apply]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [finTwoBoolEquiv_symm_apply, hflip, finTwoBoolEquiv.symm.injective.eq_iff]

/-- Explicit two-qubit circuit realizing a `(1, 1)`-block-encoding of `|0⟩⟨1|`: first apply
`pauliXBool` to qubit `1`, then apply `CX` with control `1` and target `0`. -/
def zeroKetBraOneCircuit : List (ElementaryGateOp 2) :=
  [ElementaryGateOp.single 1 pauliXBool pauliXBool_mem_unitaryGroup,
    ElementaryGateOp.cx 1 0 (by decide)]

/-- Definitional expansion of `zeroKetBraOneCircuit`. -/
lemma zeroKetBraOneCircuit_def :
    zeroKetBraOneCircuit =
      [ElementaryGateOp.single 1 pauliXBool pauliXBool_mem_unitaryGroup,
        ElementaryGateOp.cx 1 0 (by decide)] := by
  rfl

/-- `zeroKetBraOneCircuit` uses exactly `1` single-qubit gate. -/
theorem zeroKetBraOneCircuit_singleQubitCount :
    singleQubitCount zeroKetBraOneCircuit = 1 := by
  simp [zeroKetBraOneCircuit_def]

/-- `zeroKetBraOneCircuit` uses exactly `1` `CX` gate. -/
theorem zeroKetBraOneCircuit_cnotCount :
    cnotCount zeroKetBraOneCircuit = 1 := by
  simp [zeroKetBraOneCircuit_def]

/-- `zeroKetBraOneCircuit` has total elementary gate count `2`. -/
theorem zeroKetBraOneCircuit_elemGateCount :
    elemGateCount zeroKetBraOneCircuit = 2 := by
  simp [zeroKetBraOneCircuit_def]

/-- `elemCircuitMatrix zeroKetBraOneCircuit` is unitary. -/
theorem zeroKetBraOneCircuit_mem_unitaryGroup :
    elemCircuitMatrix zeroKetBraOneCircuit ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  elemCircuitMatrix_mem_unitaryGroup zeroKetBraOneCircuit

/-- Action of `zeroKetBraOneCircuit` on `|0⟩_sig ⊗ |0⟩_sys`: maps `|00⟩` to `|11⟩`. -/
theorem elemCircuitMatrix_zeroKetBraOneCircuit_mulVec_zero_zero :
    elemCircuitMatrix zeroKetBraOneCircuit *ᵥ Pi.single (finTwoBoolEquiv.symm (false, false)) 1 =
      Pi.single (finTwoBoolEquiv.symm (true, true)) 1 := by
  rw [zeroKetBraOneCircuit_def, elemCircuitMatrix_cons, elemCircuitMatrix_cons,
    elemCircuitMatrix_nil, Matrix.one_mul, elemGateMatrix_cx, elemGateMatrix_single,
    ← Matrix.mulVec_mulVec, singleQubitMatrix_pauliXBool_mulVec_single, cxMatrix_mulVec_single]
  have h1 : bitFlip 1 (finTwoBoolEquiv.symm (false, false)) =
      finTwoBoolEquiv.symm (false, true) := by
    ext i; fin_cases i <;> simp [bitFlip_eval]
  rw [h1]
  have hc : finTwoBoolEquiv.symm (false, true) 1 = true := rfl
  simp only [hc, ↓reduceIte]
  congr 1
  ext i; fin_cases i <;> simp [bitFlip_eval]

/-- Action of `zeroKetBraOneCircuit` on `|0⟩_sig ⊗ |1⟩_sys`: maps `|01⟩` to `|00⟩`. -/
theorem elemCircuitMatrix_zeroKetBraOneCircuit_mulVec_zero_one :
    elemCircuitMatrix zeroKetBraOneCircuit *ᵥ Pi.single (finTwoBoolEquiv.symm (false, true)) 1 =
      Pi.single (finTwoBoolEquiv.symm (false, false)) 1 := by
  rw [zeroKetBraOneCircuit_def, elemCircuitMatrix_cons, elemCircuitMatrix_cons,
    elemCircuitMatrix_nil, Matrix.one_mul, elemGateMatrix_cx, elemGateMatrix_single,
    ← Matrix.mulVec_mulVec, singleQubitMatrix_pauliXBool_mulVec_single, cxMatrix_mulVec_single]
  have h1 : bitFlip 1 (finTwoBoolEquiv.symm (false, true)) =
      finTwoBoolEquiv.symm (false, false) := by
    ext i; fin_cases i <;> simp [bitFlip_eval]
  rw [h1]
  have hc : finTwoBoolEquiv.symm (false, false) 1 = false := rfl
  simp [hc]

/-- Reindexing `elemCircuitMatrix zeroKetBraOneCircuit` along `finTwoBoolEquiv` yields an exact
`(1, 0)`-block-encoding of `|0⟩⟨1| = Matrix.single false true (1 : ℂ)` on ancilla `false`. -/
theorem zeroKetBraOneCircuit_isExactBlockEncoding :
    IsExactBlockEncoding false 1
      ((elemCircuitMatrix zeroKetBraOneCircuit).reindex finTwoBoolEquiv finTwoBoolEquiv)
      (Matrix.single false true (1 : ℂ)) := by
  refine isExactBlockEncoding_of_entry_eq zero_le_one
    ((reindex_mem_unitaryGroup_iff finTwoBoolEquiv _).mpr
      zeroKetBraOneCircuit_mem_unitaryGroup) ?_
  have h00 := congrFun elemCircuitMatrix_zeroKetBraOneCircuit_mulVec_zero_zero
  have h01 := congrFun elemCircuitMatrix_zeroKetBraOneCircuit_mulVec_zero_one
  intro i j
  rw [Complex.ofReal_one, one_mul, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases j
  · have := h00 (finTwoBoolEquiv.symm (false, i))
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [this]
    have hne : finTwoBoolEquiv.symm (false, i) ≠ finTwoBoolEquiv.symm (true, true) := by
      intro h; have h0 := congrFun h 0; simp at h0
    cases i <;> simp [hne]
  · have := h01 (finTwoBoolEquiv.symm (false, i))
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [this]
    cases i
    · simp
    · have hne : finTwoBoolEquiv.symm (false, true) ≠ finTwoBoolEquiv.symm (false, false) := by
        intro h; have h1 := congrFun h 1; simp at h1
      simp [hne]

end ZeroKetBraOne

/-! ### 4. Hadamard test circuit and transition matrix-element probabilities -/

section HadamardTest

/-- Single-qubit phase shift gate $\mathrm{diag}(1, e^{i\theta})$ on `Bool`. -/
noncomputable def phaseThetaBool (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * θ) else 1

/-- Definitional expansion of `phaseThetaBool`. -/
lemma phaseThetaBool_def (θ : ℝ) :
    phaseThetaBool θ = Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * θ) else 1 := by
  rfl

/-- Entrywise evaluation of `phaseThetaBool`. -/
@[simp, grind =]
lemma phaseThetaBool_apply (θ : ℝ) (a b : Bool) :
    phaseThetaBool θ a b =
      if a = b then (if a then Complex.exp (Complex.I * θ) else 1) else 0 := by
  simp [phaseThetaBool_def, Matrix.diagonal_apply]

/-- Relation between `phaseThetaBool` and the symmetric `Z`-rotation `phaseZBool`:
`phaseThetaBool θ = e^{i θ / 2} • phaseZBool (-(θ / 2))`. -/
theorem phaseThetaBool_eq_smul_phaseZBool (θ : ℝ) :
    phaseThetaBool θ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • phaseZBool (-(θ / 2)) := by
  ext a b
  cases a <;> cases b <;>
    simp [phaseThetaBool_apply, phaseZBool_apply, ← Complex.exp_add]; ring_nf

/-- `phaseThetaBool θ` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem phaseThetaBool_mem_unitaryGroup (θ : ℝ) :
    phaseThetaBool θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, ← Complex.exp_conj, Complex.conj_ofReal, ← Complex.exp_add]

/-- Hadamard test unitary operator on `Bool × (α × β)` measuring `⟨ψ | U_O | φ⟩` with state
preparation unitaries `U_ψ`, `U_φ`, block-encoding unitary `U_O`, and phase angle `θ`. -/
noncomputable def hadamardTestOp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ) :
    Matrix (Bool × (α × β)) (Bool × (α × β)) ℂ :=
  (hadamardBool ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) *
    (phaseThetaBool θ ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) *
    controlledGate (· = true) U_O *
    controlledGate (· = true) ((1 : Matrix α α ℂ) ⊗ₖ U_φ) *
    controlledGate (· = false) ((1 : Matrix α α ℂ) ⊗ₖ U_ψ) *
    (hadamardBool ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ))

/-- Definitional expansion of `hadamardTestOp`. -/
lemma hadamardTestOp_def {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ) :
    hadamardTestOp U_ψ U_φ U_O θ =
      (hadamardBool ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) *
        (phaseThetaBool θ ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) *
        controlledGate (· = true) U_O *
        controlledGate (· = true) ((1 : Matrix α α ℂ) ⊗ₖ U_φ) *
        controlledGate (· = false) ((1 : Matrix α α ℂ) ⊗ₖ U_ψ) *
        (hadamardBool ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) := by
  rfl

private lemma kronecker_mem_unitaryGroup_left_right {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- `hadamardTestOp U_ψ U_φ U_O θ` is unitary whenever `U_ψ`, `U_φ`, and `U_O` are unitary. -/
theorem hadamardTestOp_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {U_ψ U_φ : Matrix β β ℂ} {U_O : Matrix (α × β) (α × β) ℂ}
    (hψ : U_ψ ∈ Matrix.unitaryGroup β ℂ) (hφ : U_φ ∈ Matrix.unitaryGroup β ℂ)
    (hO : U_O ∈ Matrix.unitaryGroup (α × β) ℂ) (θ : ℝ) :
    hadamardTestOp U_ψ U_φ U_O θ ∈ Matrix.unitaryGroup (Bool × (α × β)) ℂ := by
  rw [hadamardTestOp_def]
  have h1αβ := OneMemClass.one_mem (Matrix.unitaryGroup (α × β) ℂ)
  have h1α := OneMemClass.one_mem (Matrix.unitaryGroup α ℂ)
  have hH := kronecker_mem_unitaryGroup_left_right hadamardBool_mem_unitaryGroup h1αβ
  have hP := kronecker_mem_unitaryGroup_left_right (phaseThetaBool_mem_unitaryGroup θ) h1αβ
  have hCO := controlledGate_mem_unitaryGroup (· = true) hO
  have hCφ := controlledGate_mem_unitaryGroup (· = true)
    (kronecker_mem_unitaryGroup_left_right h1α hφ)
  have hCψ := controlledGate_mem_unitaryGroup (· = false)
    (kronecker_mem_unitaryGroup_left_right h1α hψ)
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hH hP) hCO) hCφ) hCψ) hH

private lemma phaseThetaBool_mul_proj0Bool (θ : ℝ) :
    phaseThetaBool θ * proj0Bool = proj0Bool := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

private lemma phaseThetaBool_mul_proj1Bool (θ : ℝ) :
    phaseThetaBool θ * proj1Bool = Complex.exp (Complex.I * θ) • proj1Bool := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

private lemma hadamard_mul_proj0Bool_mul_hadamard :
    hadamardBool * proj0Bool * hadamardBool = Matrix.of fun _ _ : Bool ↦ (1 / 2 : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
      one_div]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, h2]

private lemma hadamard_mul_proj1Bool_mul_hadamard :
    hadamardBool * proj1Bool * hadamardBool =
      Matrix.of fun a b : Bool ↦ if a = b then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
      one_div]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, h2]

private lemma hadamardTestOp_eq_kronecker_sum {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ)
    (θ : ℝ) :
    hadamardTestOp U_ψ U_φ U_O θ =
      (hadamardBool * proj0Bool * hadamardBool) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ U_ψ) +
        (hadamardBool * proj1Bool * hadamardBool) ⊗ₖ
          (Complex.exp (Complex.I * θ) • (U_O * ((1 : Matrix α α ℂ) ⊗ₖ U_φ))) := by
  let V_ψ : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ U_ψ
  let V_φ : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ U_φ
  let I : Matrix (α × β) (α × β) ℂ := 1
  have hctrl1 :
      controlledGate (· = true) V_φ * controlledGate (· = false) V_ψ =
        proj0Bool ⊗ₖ V_ψ + proj1Bool ⊗ₖ V_φ := by
    rw [controlledGate_true_eq, controlledGate_false_eq, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    simp_rw [← Matrix.mul_kronecker_mul]
    simp only [proj1Bool_mul_proj0Bool, proj1Bool_mul_self, proj0Bool_mul_self,
      proj0Bool_mul_proj1Bool, Matrix.zero_kronecker, Matrix.one_mul, Matrix.mul_one,
      zero_add, add_comm]
  have hctrl2 :
      controlledGate (· = true) U_O * (proj0Bool ⊗ₖ V_ψ + proj1Bool ⊗ₖ V_φ) =
        proj0Bool ⊗ₖ V_ψ + proj1Bool ⊗ₖ (U_O * V_φ) := by
    rw [controlledGate_true_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp_rw [← Matrix.mul_kronecker_mul]
    simp only [proj1Bool_mul_proj0Bool, proj1Bool_mul_self, proj0Bool_mul_self,
      proj0Bool_mul_proj1Bool, Matrix.zero_kronecker, Matrix.one_mul, zero_add, add_comm]
  have hphase :
      (phaseThetaBool θ ⊗ₖ I) * (proj0Bool ⊗ₖ V_ψ + proj1Bool ⊗ₖ (U_O * V_φ)) =
        proj0Bool ⊗ₖ V_ψ + proj1Bool ⊗ₖ (Complex.exp (Complex.I * θ) • (U_O * V_φ)) := by
    rw [Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      phaseThetaBool_mul_proj0Bool, phaseThetaBool_mul_proj1Bool, Matrix.one_mul, Matrix.one_mul,
      Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [hadamardTestOp_def]
  change (hadamardBool ⊗ₖ I) * (phaseThetaBool θ ⊗ₖ I) *
      controlledGate (· = true) U_O * controlledGate (· = true) V_φ *
      controlledGate (· = false) V_ψ * (hadamardBool ⊗ₖ I) = _
  rw [Matrix.mul_assoc _ (controlledGate (· = true) V_φ) _, hctrl1,
    Matrix.mul_assoc _ (controlledGate (· = true) U_O) _, hctrl2,
    Matrix.mul_assoc _ (phaseThetaBool θ ⊗ₖ I) _, hphase,
    Matrix.mul_assoc (hadamardBool ⊗ₖ I)]
  dsimp only [I]
  simp_rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

/-- Entrywise evaluation of `hadamardTestOp`. -/
@[simp, grind =]
lemma hadamardTestOp_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ) (a₁ a₂ : Bool)
    (p₁ p₂ : α × β) :
    hadamardTestOp U_ψ U_φ U_O θ (a₁, p₁) (a₂, p₂) =
      (1 / 2 : ℂ) * (((1 : Matrix α α ℂ) ⊗ₖ U_ψ) p₁ p₂ +
        (if a₁ = a₂ then (1 : ℂ) else -1) * Complex.exp (Complex.I * θ) *
          (U_O * ((1 : Matrix α α ℂ) ⊗ₖ U_φ)) p₁ p₂) := by
  rw [hadamardTestOp_eq_kronecker_sum, Matrix.add_apply,
    Matrix.kronecker_apply (hadamardBool * proj0Bool * hadamardBool),
    Matrix.kronecker_apply (hadamardBool * proj1Bool * hadamardBool),
    hadamard_mul_proj0Bool_mul_hadamard, hadamard_mul_proj1Bool_mul_hadamard]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Top-left (`false`) ancilla block of `hadamardTestOp`. -/
theorem topLeftBlock_hadamardTestOp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ) :
    topLeftBlock false (hadamardTestOp U_ψ U_φ U_O θ) =
      (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ U_ψ +
        Complex.exp (Complex.I * θ) • (U_O * ((1 : Matrix α α ℂ) ⊗ₖ U_φ))) := by
  ext p₁ p₂
  simp

/-- Ancilla-`false` measurement probability of the Hadamard test circuit initialized on
`|false⟩ ⊗ |a₀, b₀⟩`. -/
noncomputable def hadamardTestProb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ)
    (a₀ : α) (b₀ : β) : ℝ :=
  ∑ p : α × β,
    ‖(hadamardTestOp U_ψ U_φ U_O θ *ᵥ Pi.single (false, (a₀, b₀)) 1) (false, p)‖ ^ 2

/-- Definitional expansion of `hadamardTestProb`. -/
lemma hadamardTestProb_def {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ) :
    hadamardTestProb U_ψ U_φ U_O θ = fun a₀ b₀ ↦
      ∑ p : α × β,
        ‖(hadamardTestOp U_ψ U_φ U_O θ *ᵥ Pi.single (false, (a₀, b₀)) 1) (false, p)‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `hadamardTestProb`. -/
@[simp, grind =]
lemma hadamardTestProb_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (U_ψ U_φ : Matrix β β ℂ) (U_O : Matrix (α × β) (α × β) ℂ) (θ : ℝ)
    (a₀ : α) (b₀ : β) :
    hadamardTestProb U_ψ U_φ U_O θ a₀ b₀ =
      ∑ p : α × β,
        ‖(hadamardTestOp U_ψ U_φ U_O θ *ᵥ Pi.single (false, (a₀, b₀)) 1) (false, p)‖ ^ 2 := by
  rfl

private lemma one_kronecker_mulVec_single {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (U : Matrix β β ℂ) (a₀ : α) (b₀ : β) :
    ((1 : Matrix α α ℂ) ⊗ₖ U) *ᵥ Pi.single (a₀, b₀) 1 =
      ancillaLiftVec a₀ (U *ᵥ Pi.single b₀ 1) := by
  ext ⟨a, b⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.kronecker_apply, Matrix.one_apply,
    ancillaLiftVec_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases ha : a = a₀ <;> simp [ha]

private lemma norm_toLp_mulVec_single_eq_one {β : Type*} [Fintype β] [DecidableEq β]
    {U : Matrix β β ℂ} (hU : U ∈ Matrix.unitaryGroup β ℂ) (b₀ : β) :
    ‖WithLp.toLp 2 (U *ᵥ Pi.single b₀ 1)‖ = 1 := by
  let e : EuclideanSpace ℂ β := WithLp.toLp 2 (Pi.single b₀ 1)
  have he : ‖e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [e]
  simpa [Matrix.toLpLin_apply, he, e] using norm_toEuclideanLin_eq_of_mem_unitaryGroup hU e

/-- Inner product of an ancilla-lifted vector with `U_O` applied to an ancilla-lifted vector
equals the inner product with the compressed top-left block
`(topLeftBlock a₀ U_O).toEuclideanLin`. -/
theorem inner_ancillaLiftVec_mulVec {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (a₀ : α) (U_O : Matrix (α × β) (α × β) ℂ) (ψ φ : EuclideanSpace ℂ β) :
    ⟪WithLp.toLp 2 (ancillaLiftVec a₀ ψ.ofLp),
        WithLp.toLp 2 (U_O *ᵥ ancillaLiftVec a₀ φ.ofLp)⟫_ℂ =
      ⟪ψ, (topLeftBlock a₀ U_O).toEuclideanLin φ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [RCLike.inner_apply, ancillaLiftVec_apply, ha])
    (by simp)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [RCLike.inner_apply, ancillaLiftVec_apply, ↓reduceIte]
  rw [ancillaLiftVec_def, topLeftBlock_mulVec_eq]
  rfl

/-- **Exact Hadamard test probability formula**: when `U_ψ`, `U_φ`, and `U_O` are unitary,
`hadamardTestProb U_ψ U_φ U_O θ a₀ b₀ = (1 + (exp (i θ) * z).re) / 2`, where `z = ⟪u, w⟫_ℂ`. -/
theorem hadamardTestProb_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U_ψ U_φ : Matrix β β ℂ} {U_O : Matrix (α × β) (α × β) ℂ}
    (hψ : U_ψ ∈ Matrix.unitaryGroup β ℂ) (hφ : U_φ ∈ Matrix.unitaryGroup β ℂ)
    (hO : U_O ∈ Matrix.unitaryGroup (α × β) ℂ) (θ : ℝ) (a₀ : α) (b₀ : β) :
    let ψ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_ψ *ᵥ Pi.single b₀ 1)
    let φ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_φ *ᵥ Pi.single b₀ 1)
    let u : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (ancillaLiftVec a₀ ψ.ofLp)
    let w : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (U_O *ᵥ ancillaLiftVec a₀ φ.ofLp)
    let z : ℂ := ⟪u, w⟫_ℂ
    hadamardTestProb U_ψ U_φ U_O θ a₀ b₀ = (1 + (Complex.exp (Complex.I * θ) * z).re) / 2 := by
  intro ψ φ u w z
  let c : ℂ := Complex.exp (Complex.I * θ)
  have hvec : ∀ p : α × β,
      (hadamardTestOp U_ψ U_φ U_O θ *ᵥ Pi.single (false, (a₀, b₀)) 1) (false, p) =
        ((1 / 2 : ℂ) • (u + c • w)).ofLp p := by
    intro p
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hadamardTestOp_apply]
    simp only [↓reduceIte, one_mul, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, u, w, c]
    have h1 := congrFun (one_kronecker_mulVec_single U_ψ a₀ b₀) p
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h1
    have h3 : (U_O * ((1 : Matrix α α ℂ) ⊗ₖ U_φ)) p (a₀, b₀) =
        (U_O *ᵥ ancillaLiftVec a₀ φ.ofLp) p := by
      have hmul : (U_O * ((1 : Matrix α α ℂ) ⊗ₖ U_φ)) *ᵥ Pi.single (a₀, b₀) 1 =
          U_O *ᵥ ancillaLiftVec a₀ φ.ofLp := by
        rw [← Matrix.mulVec_mulVec, one_kronecker_mulVec_single]
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hmul p
    rw [h1, h3]
  rw [hadamardTestProb_apply]
  simp_rw [hvec]
  rw [← EuclideanSpace.norm_sq_eq, norm_smul, mul_pow]
  have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  have hu : ‖u‖ = 1 := by
    rw [norm_toLp_ancillaLiftVec]
    exact norm_toLp_mulVec_single_eq_one hψ b₀
  have hφnorm : ‖WithLp.toLp 2 (ancillaLiftVec a₀ φ.ofLp)‖ = 1 := by
    rw [norm_toLp_ancillaLiftVec]
    exact norm_toLp_mulVec_single_eq_one hφ b₀
  have hw : ‖w‖ = 1 := by
    simpa [w, Matrix.toLpLin_apply, hφnorm] using
      norm_toEuclideanLin_eq_of_mem_unitaryGroup hO (WithLp.toLp 2 (ancillaLiftVec a₀ φ.ofLp))
  have hc : ‖c‖ = 1 := by
    simp [c]
  have hsq : ‖u + c • w‖ ^ 2 = 2 + 2 * (c * z).re := by
    rw [@norm_add_sq ℂ, hu, norm_smul, hc, hw, one_mul, one_pow, inner_smul_right]
    simp only [RCLike.re_to_complex]
    ring
  rw [hhalf, hsq]
  ring

/-- Extracting the real part $\mathrm{Re}\langle u, w \rangle$ via the Hadamard test at
$\theta = 0$. -/
theorem two_mul_hadamardTestProb_zero_sub_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U_ψ U_φ : Matrix β β ℂ} {U_O : Matrix (α × β) (α × β) ℂ}
    (hψ : U_ψ ∈ Matrix.unitaryGroup β ℂ) (hφ : U_φ ∈ Matrix.unitaryGroup β ℂ)
    (hO : U_O ∈ Matrix.unitaryGroup (α × β) ℂ) (a₀ : α) (b₀ : β) :
    let ψ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_ψ *ᵥ Pi.single b₀ 1)
    let φ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_φ *ᵥ Pi.single b₀ 1)
    let u : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (ancillaLiftVec a₀ ψ.ofLp)
    let w : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (U_O *ᵥ ancillaLiftVec a₀ φ.ofLp)
    2 * hadamardTestProb U_ψ U_φ U_O 0 a₀ b₀ - 1 = (⟪u, w⟫_ℂ).re := by
  have h := hadamardTestProb_eq hψ hφ hO 0 a₀ b₀
  dsimp only at h ⊢
  rw [h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  ring

/-- Extracting the imaginary part $\mathrm{Im}\langle u, w \rangle$ via the Hadamard test at
$\theta = -\pi / 2$. -/
theorem two_mul_hadamardTestProb_neg_half_pi_sub_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U_ψ U_φ : Matrix β β ℂ} {U_O : Matrix (α × β) (α × β) ℂ}
    (hψ : U_ψ ∈ Matrix.unitaryGroup β ℂ) (hφ : U_φ ∈ Matrix.unitaryGroup β ℂ)
    (hO : U_O ∈ Matrix.unitaryGroup (α × β) ℂ) (a₀ : α) (b₀ : β) :
    let ψ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_ψ *ᵥ Pi.single b₀ 1)
    let φ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_φ *ᵥ Pi.single b₀ 1)
    let u : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (ancillaLiftVec a₀ ψ.ofLp)
    let w : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (U_O *ᵥ ancillaLiftVec a₀ φ.ofLp)
    2 * hadamardTestProb U_ψ U_φ U_O (-(Real.pi / 2)) a₀ b₀ - 1 = (⟪u, w⟫_ℂ).im := by
  have h := hadamardTestProb_eq hψ hφ hO (-(Real.pi / 2)) a₀ b₀
  dsimp only at h ⊢
  rw [h]
  have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    have hmul : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp]
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re]
  ring

/-- Error bound for estimating $\langle \psi, O \varphi \rangle$ from a `(scale, ε')`-block
encoding `U_O` of `O`: `‖(scale : ℂ) * z - ⟪ψ, O.toEuclideanLin φ⟫_ℂ‖ ≤ ε'`. -/
theorem norm_scale_mul_hadamardTest_sub_inner_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U_ψ U_φ : Matrix β β ℂ} {U_O : Matrix (α × β) (α × β) ℂ}
    {O : Matrix β β ℂ} {scale ε' : ℝ} (hψ : U_ψ ∈ Matrix.unitaryGroup β ℂ)
    (hφ : U_φ ∈ Matrix.unitaryGroup β ℂ) (a₀ : α) (b₀ : β)
    (hBE : IsBlockEncoding a₀ scale ε' U_O O) :
    let ψ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_ψ *ᵥ Pi.single b₀ 1)
    let φ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_φ *ᵥ Pi.single b₀ 1)
    let u : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (ancillaLiftVec a₀ ψ.ofLp)
    let w : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (U_O *ᵥ ancillaLiftVec a₀ φ.ofLp)
    let z : ℂ := ⟪u, w⟫_ℂ
    ‖(scale : ℂ) * z - ⟪ψ, O.toEuclideanLin φ⟫_ℂ‖ ≤ ε' := by
  intro ψ φ u w z
  rcases (isBlockEncoding_iff a₀ scale ε' U_O O).mp hBE with ⟨_, _, _, herr⟩
  have hz : z = ⟪ψ, (topLeftBlock a₀ U_O).toEuclideanLin φ⟫_ℂ :=
    inner_ancillaLiftVec_mulVec a₀ U_O ψ φ
  have hdiff :
      (scale : ℂ) * z - ⟪ψ, O.toEuclideanLin φ⟫_ℂ =
        -⟪ψ, (O - (scale : ℂ) • topLeftBlock a₀ U_O).toEuclideanLin φ⟫_ℂ := by
    rw [hz, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right]
    ring
  have hψn : ‖ψ‖ = 1 := norm_toLp_mulVec_single_eq_one hψ b₀
  have hφn : ‖φ‖ = 1 := norm_toLp_mulVec_single_eq_one hφ b₀
  have hlin :
      ‖(O - (scale : ℂ) • topLeftBlock a₀ U_O).toEuclideanLin φ‖ ≤
        ‖O - (scale : ℂ) • topLeftBlock a₀ U_O‖ * ‖φ‖ := by
    rw [Matrix.toLpLin_apply]
    exact (O - (scale : ℂ) • topLeftBlock a₀ U_O).l2_opNorm_mulVec φ
  rw [hdiff, norm_neg]
  calc
    ‖⟪ψ, (O - (scale : ℂ) • topLeftBlock a₀ U_O).toEuclideanLin φ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖(O - (scale : ℂ) • topLeftBlock a₀ U_O).toEuclideanLin φ‖ :=
          norm_inner_le_norm _ _
    _ ≤ 1 * (‖O - (scale : ℂ) • topLeftBlock a₀ U_O‖ * 1) := by
          rw [hφn] at hlin
          rw [hψn]
          exact mul_le_mul_of_nonneg_left hlin zero_le_one
    _ ≤ ε' := by simpa using herr

/-- End-to-end Hadamard test estimation bound directly combining the `θ = 0` and `θ = -π / 2`
measurement probabilities. -/
theorem norm_scale_mul_hadamardTestProb_sub_inner_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U_ψ U_φ : Matrix β β ℂ} {U_O : Matrix (α × β) (α × β) ℂ}
    {O : Matrix β β ℂ} {scale ε' : ℝ} (hψ : U_ψ ∈ Matrix.unitaryGroup β ℂ)
    (hφ : U_φ ∈ Matrix.unitaryGroup β ℂ) (a₀ : α) (b₀ : β)
    (hBE : IsBlockEncoding a₀ scale ε' U_O O) :
    let ψ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_ψ *ᵥ Pi.single b₀ 1)
    let φ : EuclideanSpace ℂ β := WithLp.toLp 2 (U_φ *ᵥ Pi.single b₀ 1)
    let est : ℂ :=
      ((2 * hadamardTestProb U_ψ U_φ U_O 0 a₀ b₀ - 1 : ℝ) : ℂ) +
        Complex.I * ((2 * hadamardTestProb U_ψ U_φ U_O (-(Real.pi / 2)) a₀ b₀ - 1 : ℝ) : ℂ)
    ‖(scale : ℂ) * est - ⟪ψ, O.toEuclideanLin φ⟫_ℂ‖ ≤ ε' := by
  have hO : U_O ∈ Matrix.unitaryGroup (α × β) ℂ :=
    ((isBlockEncoding_iff a₀ scale ε' U_O O).mp hBE).2.2.1
  have hre := two_mul_hadamardTestProb_zero_sub_one hψ hφ hO a₀ b₀
  have him := two_mul_hadamardTestProb_neg_half_pi_sub_one hψ hφ hO a₀ b₀
  have hmain := norm_scale_mul_hadamardTest_sub_inner_le hψ hφ a₀ b₀ hBE
  dsimp only at hre him hmain ⊢
  have hest :
      ((2 * hadamardTestProb U_ψ U_φ U_O 0 a₀ b₀ - 1 : ℝ) : ℂ) +
          Complex.I * ((2 * hadamardTestProb U_ψ U_φ U_O (-(Real.pi / 2)) a₀ b₀ - 1 : ℝ) : ℂ) =
        ⟪WithLp.toLp 2 (ancillaLiftVec a₀ (WithLp.toLp 2 (U_ψ *ᵥ Pi.single b₀ 1)).ofLp),
          WithLp.toLp 2 (U_O *ᵥ ancillaLiftVec a₀
            (WithLp.toLp 2 (U_φ *ᵥ Pi.single b₀ 1)).ofLp)⟫_ℂ := by
    rw [hre, him, mul_comm Complex.I]
    exact Complex.re_add_im _
  rwa [hest]

end HadamardTest

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness for `zeroKetBraOneCircuit`: its reindexed circuit unitary
is an exact `(1, 0)`-block-encoding of `|0⟩⟨1|` and not of `|1⟩⟨0|`. -/
theorem zeroKetBraOneCircuit_witness :
    IsExactBlockEncoding false 1
        ((elemCircuitMatrix zeroKetBraOneCircuit).reindex finTwoBoolEquiv finTwoBoolEquiv)
        (Matrix.single false true (1 : ℂ)) ∧
      ¬ IsExactBlockEncoding false 1
        ((elemCircuitMatrix zeroKetBraOneCircuit).reindex finTwoBoolEquiv finTwoBoolEquiv)
        (Matrix.single true false (1 : ℂ)) := by
  refine ⟨zeroKetBraOneCircuit_isExactBlockEncoding, fun hfalse ↦ ?_⟩
  have htrue := zeroKetBraOneCircuit_isExactBlockEncoding.entry_eq false true
  have hflip := hfalse.entry_eq false true
  rw [htrue] at hflip
  simp at hflip

/-- Non-vacuity witness for `hadamardTestProb`: when `U_ψ = 1`, `U_φ = 1`, and `U_O = 1`,
`θ = 0` yields outcome probability `1` and `θ = π` yields outcome probability `0`. -/
theorem hadamardTestProb_one_witness {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (a₀ : α) (b₀ : β) :
    hadamardTestProb (1 : Matrix β β ℂ) (1 : Matrix β β ℂ)
        (1 : Matrix (α × β) (α × β) ℂ) 0 a₀ b₀ = 1 ∧
      hadamardTestProb (1 : Matrix β β ℂ) (1 : Matrix β β ℂ)
        (1 : Matrix (α × β) (α × β) ℂ) Real.pi a₀ b₀ = 0 := by
  have h1β : (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup β ℂ := OneMemClass.one_mem _
  have h1αβ : (1 : Matrix (α × β) (α × β) ℂ) ∈ Matrix.unitaryGroup (α × β) ℂ :=
    OneMemClass.one_mem _
  have hz :
      ⟪WithLp.toLp 2
          (ancillaLiftVec a₀ (WithLp.toLp 2 ((1 : Matrix β β ℂ) *ᵥ Pi.single b₀ 1)).ofLp),
        WithLp.toLp 2 ((1 : Matrix (α × β) (α × β) ℂ) *ᵥ
          ancillaLiftVec a₀
            (WithLp.toLp 2 ((1 : Matrix β β ℂ) *ᵥ Pi.single b₀ 1)).ofLp)⟫_ℂ = 1 := by
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    have hnorm : ‖WithLp.toLp 2 (ancillaLiftVec a₀ (Pi.single b₀ (1 : ℂ) : β → ℂ))‖ = 1 := by
      have h := norm_toLp_ancillaLiftVec a₀ (WithLp.toLp 2 (Pi.single b₀ (1 : ℂ) : β → ℂ))
      have h1 : ‖WithLp.toLp 2 (Pi.single b₀ (1 : ℂ) : β → ℂ)‖ = 1 := by
        simp
      exact h.trans h1
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  constructor
  · have h := hadamardTestProb_eq h1β h1β h1αβ 0 a₀ b₀
    dsimp only at h
    rw [hz] at h
    simpa using h
  · have h := hadamardTestProb_eq h1β h1β h1αβ Real.pi a₀ b₀
    dsimp only at h
    rw [hz, mul_one, mul_comm Complex.I, Complex.exp_pi_mul_I] at h
    simpa using h

/-- Concrete single-qubit rotation circuit witness reusing `rotYBool` inside
`ElementaryGateOp.single`. -/
theorem rotYBool_elementaryGate_witness (v : ℝ) (hv₁ : -1 ≤ v) (hv₂ : v ≤ 1) :
    let g : ElementaryGateOp 1 :=
      ElementaryGateOp.single 0 (rotYBool (2 * Real.arccos v)) (rotYBool_mem_unitaryGroup _)
    elemCircuitMatrix [g] ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ ∧
      (elemCircuitMatrix [g]).toEuclideanLin (ket (fun _ ↦ false)) =
        (v : ℂ) • ket (fun _ ↦ false) +
          (Real.sqrt (1 - v ^ 2) : ℂ) • ket (fun _ ↦ true) := by
  intro g
  refine ⟨elemCircuitMatrix_mem_unitaryGroup [g], ?_⟩
  rw [elemCircuitMatrix_cons, elemCircuitMatrix_nil, Matrix.one_mul, elemGateMatrix_single,
    toEuclideanLin_singleQubitMatrix_ket]
  have hhalf : 2 * Real.arccos v / 2 = Real.arccos v := by ring
  have hflip : bitFlip (0 : Fin 1) (fun _ ↦ false) = fun _ ↦ true := by
    ext i; fin_cases i; simp [bitFlip_same]
  rw [hflip]
  simp [hhalf, Real.cos_arccos hv₁ hv₂, Real.sin_arccos]

end Witnesses

end QuantumInformation
