module

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.Complex.Circle

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multi-Qubit Stabilizer States, Clifford Unitaries, and the $W_n$ Non-Stabilizer Theorem

This module develops multi-qubit Pauli stabilizer subgroups, stabilizer states, the $n$-qubit
Clifford group, Clifford preparability, and the $n$-qubit $W_n$ state on `QubitSpace n` under
standard Lean axioms (Gottesman 1997; Nielsen & Chuang, §10.5; Bravyi & Gosset, *Phys. Rev. Lett.*
116, 250501 (2016)). We prove Clifford invariance of stabilizer states, show that $W_2$ is
Clifford-preparable and a stabilizer state, and prove that for $n \ge 3$ the Pauli stabilizer of
$W_n$ has order $2$ ($\{+I, -Z^{\otimes n}\}$), so $W_n$ is neither a stabilizer state nor
Clifford-preparable.

## Main declarations

- `QuantumInformation.oneHotBitstring`, `QuantumInformation.oneHotKet`,
  `QuantumInformation.wState`, `QuantumInformation.card_filter_oneHotBitstring`,
  `QuantumInformation.wState_apply_oneHotBitstring`,
  `QuantumInformation.wState_apply_of_ne_oneHotBitstring`, `QuantumInformation.wState_apply_eq_ite`,
  `QuantumInformation.isNormalizedState_wState`,
  `QuantumInformation.bornProb_wState_oneHotBitstring`,
  `QuantumInformation.bornProb_wState_of_ne_oneHotBitstring`,
  `QuantumInformation.bornProb_wState_eq_ite`: one-hot bitstrings, kets, and $W_n$.
- `QuantumInformation.toEuclideanLin_pauliNMat_apply`, `QuantumInformation.pauliStabilizer`,
  `QuantumInformation.IsStabilizerState`,
  `QuantumInformation.two_pow_le_natCard_pauliStabilizer_of_isStabilizerState`,
  `QuantumInformation.IsCliffordUnitary`,
  `QuantumInformation.isCliffordUnitary_iff_forall_exists_circle_smul`,
  `QuantumInformation.isCliffordUnitary_of_pauliSite`, `QuantumInformation.cliffordQubitGroup`,
  `QuantumInformation.pauliQubitGroup_le_cliffordQubitGroup`,
  `QuantumInformation.IsCliffordPreparable`: Pauli stabilizers, stabilizer states, and
  $\mathrm{Cl}_n$.
- `QuantumInformation.isStabilizerState_ket_false`,
  `QuantumInformation.isCliffordPreparable_ket_false`,
  `QuantumInformation.IsStabilizerState.clifford_smul`,
  `QuantumInformation.IsCliffordPreparable.isStabilizerState`,
  `QuantumInformation.pauliXX_mem_pauliStabilizer_wState_two`,
  `QuantumInformation.pauliYY_mem_pauliStabilizer_wState_two`,
  `QuantumInformation.isCliffordPreparable_wState_two`,
  `QuantumInformation.isStabilizerState_wState_two`,
  `QuantumInformation.mem_pauliStabilizer_wState_iff`,
  `QuantumInformation.natCard_pauliStabilizer_wState`,
  `QuantumInformation.not_isStabilizerState_wState`,
  `QuantumInformation.not_isCliffordPreparable_wState`: Clifford invariance, $W_2$ preparability,
  and the $n \ge 3$ non-stabilizer theorem for $W_n$.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix MatrixGroups

namespace QuantumInformation

section OneHotAndWState

/-- The $k$-th one-hot computational-basis bitstring $e_k : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def oneHotBitstring {n : ℕ} (k : Fin n) : Fin n → Bool := fun j ↦ decide (j = k)

/-- Definitional expansion of `oneHotBitstring`. -/
lemma oneHotBitstring_def {n : ℕ} (k : Fin n) : oneHotBitstring k = fun j ↦ decide (j = k) := rfl

/-- Coordinate evaluation of `oneHotBitstring`. -/
@[simp, grind =] lemma oneHotBitstring_apply {n : ℕ} (k j : Fin n) :
    oneHotBitstring k j = decide (j = k) := rfl

/-- The assignment $k \mapsto e_k$ of one-hot bitstrings is injective. -/
theorem oneHotBitstring_injective {n : ℕ} : Function.Injective (oneHotBitstring (n := n)) := by
  intro k₁ k₂ h; simpa using (congrFun h k₁).symm

/-- Equality of one-hot bitstrings holds if and only if their active indices coincide. -/
@[simp, grind =] lemma oneHotBitstring_inj {n : ℕ} {k₁ k₂ : Fin n} :
    oneHotBitstring k₁ = oneHotBitstring k₂ ↔ k₁ = k₂ := oneHotBitstring_injective.eq_iff

/-- A bitstring $x$ has Hamming weight $1$ iff $x = \mathrm{oneHotBitstring}\,k$ for some $k$. -/
theorem card_filter_eq_one_iff_exists_oneHotBitstring {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun j ↦ x j).card = 1 ↔ ∃ k : Fin n, x = oneHotBitstring k := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, funext fun j ↦ ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by subst hk; ext j; simp⟩⟩
  have hmem := Finset.ext_iff.mp hk j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem
  exact Bool.eq_iff_iff.mpr (hmem.trans decide_eq_true_iff.symm)

/-- Every one-hot bitstring $e_k$ has Hamming weight $1$. -/
theorem card_filter_oneHotBitstring {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ oneHotBitstring k j).card = 1 :=
  (card_filter_eq_one_iff_exists_oneHotBitstring (oneHotBitstring k)).mpr ⟨k, rfl⟩

/-- The $k$-th one-hot computational-basis ket $|e_k\rangle \in \mathrm{QubitSpace}(n)$. -/
noncomputable def oneHotKet {n : ℕ} (k : Fin n) : QubitSpace n := ket (oneHotBitstring k)

/-- Definitional representation of `oneHotKet k` as `ket (oneHotBitstring k)`. -/
lemma oneHotKet_def {n : ℕ} (k : Fin n) : oneHotKet k = ket (oneHotBitstring k) := rfl

/-- Coordinate evaluation of `oneHotKet k`. -/
@[simp, grind =] lemma oneHotKet_apply {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    (oneHotKet k).ofLp x = if x = oneHotBitstring k then 1 else 0 := by
  rw [oneHotKet_def, ket_apply]

/-- Every one-hot ket $|e_k\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_oneHotKet {n : ℕ} (k : Fin n) : IsNormalizedState (oneHotKet k) :=
  isNormalizedState_ket (oneHotBitstring k)

/-- Orthonormality of one-hot kets: $\langle e_{k_1}, e_{k_2} \rangle_{\mathbb{C}} = \delta$. -/
theorem inner_oneHotKet_oneHotKet {n : ℕ} (k₁ k₂ : Fin n) :
    ⟪oneHotKet k₁, oneHotKet k₂⟫_ℂ = if k₁ = k₂ then 1 else 0 := by
  simp [oneHotKet_def, inner_ket_ket]

/-- The $n$-qubit $W_n$ state $\frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} |e_k\rangle$. -/
noncomputable def wState (n : ℕ) : QubitSpace n :=
  ((Real.sqrt n : ℝ) : ℂ)⁻¹ • ∑ k : Fin n, oneHotKet k

/-- Definitional expansion of `wState n`. -/
lemma wState_def (n : ℕ) : wState n = ((Real.sqrt n : ℝ) : ℂ)⁻¹ • ∑ k : Fin n, oneHotKet k := rfl

/-- Coordinate evaluation of `wState n`. -/
@[simp, grind =] lemma wState_apply {n : ℕ} (x : Fin n → Bool) :
    (wState n).ofLp x =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ k : Fin n, if x = oneHotBitstring k then 1 else 0 := by
  simp [wState_def]

/-- Coordinate evaluation of `wState n` at a one-hot bitstring $e_k$. -/
theorem wState_apply_oneHotBitstring {n : ℕ} (k : Fin n) :
    (wState n).ofLp (oneHotBitstring k) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by simp

/-- Coordinate evaluation of `wState n` outside the one-hot bitstrings. -/
theorem wState_apply_of_ne_oneHotBitstring {n : ℕ} {x : Fin n → Bool}
    (hx : ∀ k : Fin n, x ≠ oneHotBitstring k) : (wState n).ofLp x = 0 := by
  rw [wState_apply,
    Finset.sum_eq_zero (fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hx k)), mul_zero]

/-- Hamming-weight piecewise amplitude formula for `wState n`. -/
theorem wState_apply_eq_ite {n : ℕ} (x : Fin n → Bool) :
    (wState n).ofLp x =
      if (Finset.univ.filter fun j : Fin n ↦ x j).card = 1 then
        ((Real.sqrt n : ℝ) : ℂ)⁻¹
      else 0 := by
  split_ifs with hx
  · obtain ⟨k, rfl⟩ := (card_filter_eq_one_iff_exists_oneHotBitstring x).mp hx
    exact wState_apply_oneHotBitstring k
  · exact wState_apply_of_ne_oneHotBitstring fun k hk ↦
      hx ((card_filter_eq_one_iff_exists_oneHotBitstring x).mpr ⟨k, hk⟩)

/-- Born-rule probability of `wState n` at `oneHotBitstring k` equals $n^{-1}$. -/
theorem bornProb_wState_oneHotBitstring {n : ℕ} (k : Fin n) :
    bornProb (wState n) (oneHotBitstring k) = (n : ℝ)⁻¹ := by
  rw [bornProb_apply, wState_apply_oneHotBitstring, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Born-rule probability of `wState n` vanishes outside one-hot bitstrings. -/
theorem bornProb_wState_of_ne_oneHotBitstring {n : ℕ} {x : Fin n → Bool}
    (hx : ∀ k : Fin n, x ≠ oneHotBitstring k) : bornProb (wState n) x = 0 := by
  rw [bornProb_apply, wState_apply_of_ne_oneHotBitstring hx, norm_zero, sq, zero_mul]

/-- Hamming-weight piecewise Born-rule distribution for `wState n`. -/
theorem bornProb_wState_eq_ite {n : ℕ} (x : Fin n → Bool) :
    bornProb (wState n) x =
      if (Finset.univ.filter fun j : Fin n ↦ x j).card = 1 then (n : ℝ)⁻¹ else 0 := by
  split_ifs with hx
  · obtain ⟨k, rfl⟩ := (card_filter_eq_one_iff_exists_oneHotBitstring x).mp hx
    exact bornProb_wState_oneHotBitstring k
  · exact bornProb_wState_of_ne_oneHotBitstring fun k hk ↦
      hx ((card_filter_eq_one_iff_exists_oneHotBitstring x).mpr ⟨k, hk⟩)

/-- For every $n > 0$, the $n$-qubit state `wState n` is normalized ($\|W_n\| = 1$). -/
theorem isNormalizedState_wState {n : ℕ} (hn : 0 < n) : IsNormalizedState (wState n) := by
  rw [← isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨bornProb_nonneg (wState n), ?_⟩
  have hite : ∀ x : Fin n → Bool, bornProb (wState n) x =
      if x ∈ Finset.univ.image (oneHotBitstring (n := n)) then (n : ℝ)⁻¹ else 0 := fun x ↦ by
    split_ifs with hx
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact bornProb_wState_oneHotBitstring k
    · exact bornProb_wState_of_ne_oneHotBitstring fun k hk ↦
        hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
  simp_rw [hite]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.card_image_of_injective _ oneHotBitstring_injective, Finset.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

end OneHotAndWState

section StabilizerAndClifford

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) : Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext a; exact congrFun (Matrix.one_mulVec ψ.ofLp) a

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (A * B) ψ = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext a; exact (congrFun (Matrix.mulVec_mulVec ψ.ofLp A B) a).symm

private lemma norm_toEuclideanLin_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (U : Matrix ι ι ℂ) ψ‖ = ‖ψ‖ := by
  have hinner : ⟪Matrix.toEuclideanLin (U : Matrix ι ι ℂ) ψ,
      Matrix.toEuclideanLin (U : Matrix ι ι ℂ) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp U.2, toEuclideanLin_one_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

private lemma pauliBitMat_apply_finTwoEquiv_symm (xb zb ai bi : Bool) :
    pauliBitMat xb zb (finTwoEquiv.symm ai) (finTwoEquiv.symm bi) =
      if bi = xor ai xb then
        (if xb ∧ zb then -Complex.I else 1) * (if zb then (bitSpin ai : ℂ) else 1)
      else 0 := by
  cases xb <;> cases zb <;> cases ai <;> cases bi <;> simp [finTwoEquiv]

/-- Coordinate evaluation of `Matrix.toEuclideanLin (pauliNMat k x z)` on `QubitSpace n`. -/
theorem toEuclideanLin_pauliNMat_apply {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool)
    (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat k x z) ψ).ofLp a =
      pauliPhase k *
        (∏ i : Fin n,
          (if x i ∧ z i then -Complex.I else 1) * (if z i then (bitSpin (a i) : ℂ) else 1)) *
        ψ.ofLp (fun i ↦ xor (a i) (x i)) := by
  classical
  change (pauliNMat k x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun i ↦ xor (a i) (x i))]
  · rw [pauliNMat_def]; congr 1; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [pauliBitMat_apply_finTwoEquiv_symm, ↓reduceIte]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    rw [pauliNMat_def, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [pauliBitMat_apply_finTwoEquiv_symm, ite_eq_right_iff.mpr fun h ↦ absurd h hi]),
      mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Pauli stabilizer subgroup $\{g \in P_n \mid g\psi = \psi\} \le P_n$ of $\psi$. -/
noncomputable def pauliStabilizer {n : ℕ} (ψ : QubitSpace n) : Subgroup (pauliQubitGroup n) where
  carrier := {g : pauliQubitGroup n | Matrix.toEuclideanLin g.1.1 ψ = ψ}
  one_mem' := by ext a; exact congrFun (Matrix.one_mulVec ψ.ofLp) a
  mul_mem' {g h} hg hh := by
    have hmul : Matrix.toEuclideanLin (g.1.1 * h.1.1) ψ =
        Matrix.toEuclideanLin g.1.1 (Matrix.toEuclideanLin h.1.1 ψ) := by
      ext a; exact (congrFun (Matrix.mulVec_mulVec ψ.ofLp g.1.1 h.1.1) a).symm
    change Matrix.toEuclideanLin (g.1.1 * h.1.1) ψ = ψ; rw [hmul, hh, hg]
  inv_mem' {g} hg := by
    change Matrix.toEuclideanLin (g⁻¹).1.1 ψ = ψ
    have h1 : (g⁻¹).1.1 * g.1.1 = 1 :=
      congrArg (fun u : pauliQubitGroup n ↦ u.1.1) (inv_mul_cancel g)
    have hmul : Matrix.toEuclideanLin ((g⁻¹).1.1 * g.1.1) ψ =
        Matrix.toEuclideanLin (g⁻¹).1.1 (Matrix.toEuclideanLin g.1.1 ψ) := by
      ext a; exact (congrFun (Matrix.mulVec_mulVec ψ.ofLp (g⁻¹).1.1 g.1.1) a).symm
    calc Matrix.toEuclideanLin (g⁻¹).1.1 ψ
        = Matrix.toEuclideanLin (g⁻¹).1.1 (Matrix.toEuclideanLin g.1.1 ψ) := by rw [hg]
      _ = Matrix.toEuclideanLin 1 ψ := by rw [← hmul, h1]
      _ = ψ := by ext a; exact congrFun (Matrix.one_mulVec ψ.ofLp) a

/-- Membership characterization of `pauliStabilizer ψ`. -/
@[simp, grind =] theorem mem_pauliStabilizer_iff {n : ℕ} {ψ : QubitSpace n}
    {g : pauliQubitGroup n} : g ∈ pauliStabilizer ψ ↔ Matrix.toEuclideanLin g.1.1 ψ = ψ := Iff.rfl

/-- An $n$-qubit state $\psi$ is a *stabilizer state* if $\|\psi\| = 1$ and $\psi$ is fixed by a
commutative subgroup $S \le P_n$ of cardinality $2^n$. -/
def IsStabilizerState {n : ℕ} (ψ : QubitSpace n) : Prop :=
  IsNormalizedState ψ ∧ ∃ S : Subgroup (pauliQubitGroup n),
    IsMulCommutative S ∧ Nat.card S = 2 ^ n ∧ ∀ g ∈ S, Matrix.toEuclideanLin g.1.1 ψ = ψ

/-- Definitional expansion of `IsStabilizerState`. -/
lemma isStabilizerState_def {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ = (IsNormalizedState ψ ∧ ∃ S : Subgroup (pauliQubitGroup n),
      IsMulCommutative S ∧ Nat.card S = 2 ^ n ∧ ∀ g ∈ S, Matrix.toEuclideanLin g.1.1 ψ = ψ) := rfl

/-- Logical equivalence characterization of `IsStabilizerState`. -/
lemma isStabilizerState_iff {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ ↔ IsNormalizedState ψ ∧ ∃ S : Subgroup (pauliQubitGroup n),
      IsMulCommutative S ∧ Nat.card S = 2 ^ n ∧ ∀ g ∈ S, Matrix.toEuclideanLin g.1.1 ψ = ψ :=
  Iff.rfl

/-- Every $n$-qubit stabilizer state $\psi$ has full Pauli stabilizer of size at least $2^n$. -/
theorem two_pow_le_natCard_pauliStabilizer_of_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : 2 ^ n ≤ Nat.card (pauliStabilizer ψ) := by
  obtain ⟨_, S, _, hcard, hfix⟩ := hψ
  have : Finite ↥(pauliQubitGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_pauliQubitGroup]; positivity)
  exact hcard ▸ Subgroup.card_le_of_le fun g hg ↦ hfix g hg

/-- Every element of the $n$-qubit Pauli group `pauliQubitGroup n` has order dividing $4$. -/
theorem pow_four_eq_one_of_mem_pauliQubitGroup {n : ℕ}
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hP : P ∈ pauliQubitGroup n) : P ^ 4 = 1 := by
  obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hP
  have hsq : ∀ m : ZMod 4, ∀ x' z' : Fin n → Bool,
      pauliNUnitary m x' z' ^ 2 = pauliNUnitary (m + m) (fun _ ↦ false) (fun _ ↦ false) := by
    intro m x' z'; rw [sq, pauliNUnitary_mul]
    simp_rw [pauliMulPhase_self, Finset.sum_const_zero, add_zero, Bool.xor_self]
  have h4 : (k + k) + (k + k) = (0 : ZMod 4) := by
    match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, hsq, h4, pauliNUnitary_zero_false_false]

/-- A unitary matrix $U \in \mathrm{U}(2^n)$ is a *Clifford unitary* if conjugation by $U$
normalizes `pauliQubitGroup n`. -/
def IsCliffordUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ pauliQubitGroup n

/-- Definitional expansion of `IsCliffordUnitary`. -/
lemma isCliffordUnitary_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsCliffordUnitary U = ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ pauliQubitGroup n := rfl

/-- Logical equivalence characterization of `IsCliffordUnitary`. -/
lemma isCliffordUnitary_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsCliffordUnitary U ↔ ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ pauliQubitGroup n := Iff.rfl

/-- Phase-up-to-$\mathrm{U}(1)$ characterization of Clifford unitaries. -/
theorem isCliffordUnitary_iff_forall_exists_circle_smul {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsCliffordUnitary U ↔
      ∀ P ∈ pauliQubitGroup n, ∃ c : Circle, ∃ Q ∈ pauliQubitGroup n,
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
          (c : ℂ) • (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  refine ⟨fun hU P hP ↦
      ⟨1, U * P * U⁻¹, hU P hP, by simp [Matrix.star_eq_conjTranspose, mul_assoc]⟩,
    fun h P hP ↦ ?_⟩
  obtain ⟨c, Q, hQ, hcQ⟩ := h P hP
  have hconj : ((U * P * U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (c : ℂ) • (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simpa [Matrix.star_eq_conjTranspose, mul_assoc] using hcQ
  have hpowL : (U * P * U⁻¹) ^ 4 = 1 := by
    rw [← MulAut.conj_apply, ← map_pow, pow_four_eq_one_of_mem_pauliQubitGroup hP, map_one]
  have hmat4 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((c : ℂ) ^ 4) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        = (((U * P * U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ^ 4 := by
            rw [← SubmonoidClass.coe_pow, hpowL, OneMemClass.coe_one]
      _ = ((c : ℂ) ^ 4) • (((Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ^ 4) := by
            rw [hconj, smul_pow]
      _ = ((c : ℂ) ^ 4) • 1 := by
            rw [← SubmonoidClass.coe_pow, pow_four_eq_one_of_mem_pauliQubitGroup hQ,
              OneMemClass.coe_one]
  have hc4 : (c : ℂ) ^ 4 = 1 := by
    simpa using (congrFun (congrFun hmat4 (fun _ ↦ false)) (fun _ ↦ false)).symm
  have hfac :
      ((c : ℂ) - 1) * ((c : ℂ) + 1) * ((c : ℂ) - Complex.I) * ((c : ℂ) + Complex.I) = 0 := by
    calc ((c : ℂ) - 1) * ((c : ℂ) + 1) * ((c : ℂ) - Complex.I) * ((c : ℂ) + Complex.I)
        = ((c : ℂ) ^ 2 - 1) * ((c : ℂ) ^ 2 - Complex.I ^ 2) := by ring
      _ = (c : ℂ) ^ 4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := sub_eq_zero.mpr hc4
  have hm : ∃ m : ZMod 4, (c : ℂ) = pauliPhase m := by
    rcases mul_eq_zero.mp hfac with h123 | h4'
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact ⟨0, (sub_eq_zero.mp h1).trans pauliPhase_zero.symm⟩
        · exact ⟨2, (eq_neg_of_add_eq_zero_left h2).trans pauliPhase_two.symm⟩
      · exact ⟨1, (sub_eq_zero.mp h3).trans pauliPhase_one.symm⟩
    · exact ⟨3, (eq_neg_of_add_eq_zero_left h4').trans pauliPhase_three.symm⟩
  obtain ⟨m, hm⟩ := hm; obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hQ
  have hsmul : U * P * U⁻¹ = pauliNUnitary (m + k) x z := by
    apply Subtype.ext; rw [hconj, hm, coe_pauliNUnitary, coe_pauliNUnitary]
    ext a b; simp [pauliNMat_def, pauliPhase_add, mul_assoc]
  exact hsmul ▸ pauliNUnitary_mem_pauliQubitGroup _ _ _

/-- Sitewise generator criterion for Clifford unitaries via conjugation of $X_i$ and $Z_i$. -/
theorem isCliffordUnitary_of_pauliSite {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hX : ∀ i : Fin n, U * pauliSiteX i * U⁻¹ ∈ pauliQubitGroup n)
    (hZ : ∀ i : Fin n, U * pauliSiteZ i * U⁻¹ ∈ pauliQubitGroup n) : IsCliffordUnitary U := by
  have hscalar : ∀ m : ZMod 4,
      U * pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false) * U⁻¹ ∈ pauliQubitGroup n := fun m ↦ by
    have hmat : pauliNMat (n := n) m (fun _ ↦ false) (fun _ ↦ false) =
        pauliPhase m • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      rw [← pauliNMat_zero_false_false]
      ext a b
      rw [pauliNMat_def, Matrix.smul_apply, pauliNMat_def, pauliPhase_zero, one_mul, smul_eq_mul]
    have hcomm : U * pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false) * U⁻¹ =
        pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false) := Subtype.ext (by
      change (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliNMat m _ _ *
        ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat m _ _
      rw [hmat, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        show (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 from
          congrArg Subtype.val (mul_inv_cancel U)])
    rw [hcomm]
    exact pauliNUnitary_mem_pauliQubitGroup _ _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro P hP; obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hP
    rw [show x = fun _ ↦ false from funext fun i ↦ i.elim0,
      show z = fun _ ↦ false from funext fun i ↦ i.elim0]
    exact hscalar k
  · change pauliQubitGroup n ≤ (pauliQubitGroup n).comap (MulAut.conj U).toMonoidHom
    conv_lhs => rw [pauliQubitGroup_eq_closure_sites hn]
    rw [Subgroup.closure_le]
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hX i
    · have hY : pauliSiteY i =
          pauliNUnitary 3 (fun _ ↦ false) (fun _ ↦ false) * pauliSiteZ i * pauliSiteX i := by
        simp only [pauliSiteY_def, pauliSiteZ_def, pauliSiteX_def, pauliNUnitary_mul,
          pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]
        have hph : ∀ j : Fin n,
            pauliMulPhase false (Function.update (fun _ ↦ false) i true j)
              (Function.update (fun _ ↦ false) i true j) false =
              if j = i then (1 : ZMod 4) else 0 := fun j ↦ by by_cases hj : j = i <;> simp [hj]
        simp_rw [hph, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [show (3 : ZMod 4) + 1 = 0 from rfl]
        congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      rw [hY]
      exact ((pauliQubitGroup n).comap (MulAut.conj U).toMonoidHom).mul_mem
        (((pauliQubitGroup n).comap (MulAut.conj U).toMonoidHom).mul_mem (hscalar 3) (hZ i)) (hX i)
    · exact hZ i

/-- The $n$-qubit Clifford group $\mathrm{Cl}_n = N_{\mathrm{U}(2^n)}(P_n) \le \mathrm{U}(2^n)$. -/
def cliffordQubitGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {U | IsCliffordUnitary U}
  one_mem' P hP := by simpa using hP
  mul_mem' {U V} hU hV P hP := by simpa [mul_assoc] using hU (V * P * V⁻¹) (hV P hP)
  inv_mem' {U} hU P hP := by
    have : Finite ↥(pauliQubitGroup n) :=
      Nat.finite_of_card_ne_zero (by rw [natCard_pauliQubitGroup]; positivity)
    let f : ↥(pauliQubitGroup n) → ↥(pauliQubitGroup n) := fun Q ↦ ⟨U * Q.1 * U⁻¹, hU Q.1 Q.2⟩
    have hinj : Function.Injective f := fun Q₁ Q₂ h ↦ Subtype.ext (by
      have hval : U * Q₁.1 * U⁻¹ = U * Q₂.1 * U⁻¹ := congrArg Subtype.val h
      calc Q₁.1 = U⁻¹ * (U * Q₁.1 * U⁻¹) * U := by group
        _ = U⁻¹ * (U * Q₂.1 * U⁻¹) * U := by rw [hval]
        _ = Q₂.1 := by group)
    obtain ⟨Q, hQ⟩ := Finite.surjective_of_injective hinj ⟨P, hP⟩
    have hUP : U * Q.1 * U⁻¹ = P := congrArg Subtype.val hQ
    have hinv : U⁻¹ * P * (U⁻¹)⁻¹ = Q.1 := by rw [← hUP]; group
    exact hinv ▸ Q.2

/-- Membership characterization of `cliffordQubitGroup n`. -/
@[simp, grind =] theorem mem_cliffordQubitGroup_iff {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordQubitGroup n ↔ IsCliffordUnitary U := Iff.rfl

/-- Every $n$-qubit Pauli unitary belongs to the $n$-qubit Clifford group. -/
theorem pauliQubitGroup_le_cliffordQubitGroup (n : ℕ) : pauliQubitGroup n ≤ cliffordQubitGroup n :=
  fun _ hU _ hP ↦ (pauliQubitGroup n).mul_mem ((pauliQubitGroup n).mul_mem hU hP)
    ((pauliQubitGroup n).inv_mem hU)

/-- An $n$-qubit state $\psi$ is *Clifford-preparable* if $\psi = c \cdot U|0^n\rangle$ for some
$c \in \mathrm{U}(1)$ and $U \in \mathrm{Cl}_n$. -/
def IsCliffordPreparable {n : ℕ} (ψ : QubitSpace n) : Prop :=
  ∃ (c : Circle) (U : cliffordQubitGroup n),
    ψ = (c : ℂ) • Matrix.toEuclideanLin U.1.1 (ket (fun _ ↦ false))

/-- Definitional expansion of `IsCliffordPreparable`. -/
lemma isCliffordPreparable_def {n : ℕ} (ψ : QubitSpace n) :
    IsCliffordPreparable ψ = ∃ (c : Circle) (U : cliffordQubitGroup n),
      ψ = (c : ℂ) • Matrix.toEuclideanLin U.1.1 (ket (fun _ ↦ false)) := rfl

/-- Logical equivalence characterization of `IsCliffordPreparable`. -/
lemma isCliffordPreparable_iff {n : ℕ} (ψ : QubitSpace n) :
    IsCliffordPreparable ψ ↔ ∃ (c : Circle) (U : cliffordQubitGroup n),
      ψ = (c : ℂ) • Matrix.toEuclideanLin U.1.1 (ket (fun _ ↦ false)) := Iff.rfl

end StabilizerAndClifford

section CliffordInvariance

/-- The computational-basis state $|0^n\rangle$ is an $n$-qubit stabilizer state. -/
theorem isStabilizerState_ket_false (n : ℕ) :
    IsStabilizerState (ket (fun _ : Fin n ↦ false)) := by
  refine ⟨isNormalizedState_ket _, ?_⟩
  let emb : (Fin n → Bool) → ↥(pauliQubitGroup n) :=
    fun z ↦ ⟨pauliNUnitary 0 (fun _ ↦ false) z, pauliNUnitary_mem_pauliQubitGroup 0 _ z⟩
  have hemb_mul : ∀ z₁ z₂ : Fin n → Bool, emb z₁ * emb z₂ = emb (fun i ↦ xor (z₁ i) (z₂ i)) := by
    intro z₁ z₂; apply Subtype.ext
    change pauliNUnitary 0 _ z₁ * pauliNUnitary 0 _ z₂ = pauliNUnitary 0 _ _
    rw [pauliNUnitary_mul]
    have hph : ∀ i : Fin n, pauliMulPhase false (z₁ i) false (z₂ i) = 0 :=
      fun i ↦ by cases z₁ i <;> cases z₂ i <;> rfl
    simp_rw [hph, Finset.sum_const_zero, add_zero, Bool.false_xor]
  let S : Subgroup (pauliQubitGroup n) :=
    { carrier := Set.range emb
      one_mem' := ⟨fun _ ↦ false, Subtype.ext pauliNUnitary_zero_false_false⟩
      mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨_, (hemb_mul z₁ z₂).symm⟩
      inv_mem' := by
        rintro _ ⟨z, rfl⟩; refine ⟨z, Subtype.ext ?_⟩
        change pauliNUnitary 0 _ z = (pauliNUnitary 0 _ z)⁻¹; rw [pauliNUnitary_inv, neg_zero] }
  have hcomm : IsMulCommutative S := ⟨⟨by
    rintro ⟨_, ⟨z₁, rfl⟩⟩ ⟨_, ⟨z₂, rfl⟩⟩; apply Subtype.ext
    change emb z₁ * emb z₂ = emb z₂ * emb z₁; simp_rw [hemb_mul, Bool.xor_comm]⟩⟩
  have hequiv : (Fin n → Bool) ≃ S := Equiv.ofBijective (fun z ↦ ⟨emb z, ⟨z, rfl⟩⟩)
    ⟨fun z₁ z₂ h ↦ congrArg (fun p ↦ p.2.2) (@pauliNUnitary_injective n (0, fun _ ↦ false, z₁)
      (0, fun _ ↦ false, z₂) (congrArg (fun x : S ↦ x.1.1) h)),
     fun ⟨_, ⟨z, rfl⟩⟩ ↦ ⟨z, rfl⟩⟩
  have hcard : Nat.card S = 2 ^ n := by
    rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  refine ⟨S, hcomm, hcard, ?_⟩
  rintro _ ⟨z, rfl⟩; ext a
  rw [show (emb z).1.1 = pauliNMat 0 (fun _ ↦ false) z from rfl, toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_zero, Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false,
    ket_apply]
  by_cases ha : a = fun _ ↦ false
  · subst ha; simp
  · simp [ha]

/-- The computational-basis state $|0^n\rangle$ is Clifford-preparable. -/
theorem isCliffordPreparable_ket_false (n : ℕ) :
    IsCliffordPreparable (ket (fun _ : Fin n ↦ false)) := by
  refine ⟨1, 1, ?_⟩
  ext a
  change (ket (fun _ : Fin n ↦ false)).ofLp a =
    ((1 : ℂ) * ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
      (ket (fun _ : Fin n ↦ false)).ofLp) a)
  simp

/-- Acting on a stabilizer state by $U \in \mathrm{Cl}_n$ and $c \in \mathrm{U}(1)$ yields a
stabilizer state. -/
theorem IsStabilizerState.clifford_smul {n : ℕ} {ψ : QubitSpace n} (hψ : IsStabilizerState ψ)
    (c : Circle) (U : cliffordQubitGroup n) :
    IsStabilizerState ((c : ℂ) • Matrix.toEuclideanLin U.1.1 ψ) := by
  obtain ⟨hnorm, S, hcomm, hcard, hfix⟩ := hψ
  refine ⟨by rw [isNormalizedState_iff, norm_smul, Circle.norm_coe, one_mul,
    norm_toEuclideanLin_unitary, hnorm.norm_eq_one], ?_⟩
  let conjHom : pauliQubitGroup n →* pauliQubitGroup n :=
    { toFun := fun g ↦ ⟨U.1 * g.1 * U.1⁻¹, U.2 g.1 g.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hinj : Function.Injective conjHom := fun g₁ g₂ h ↦ Subtype.ext (by
    have hval : U.1 * g₁.1 * U.1⁻¹ = U.1 * g₂.1 * U.1⁻¹ := congrArg Subtype.val h
    calc g₁.1 = U.1⁻¹ * (U.1 * g₁.1 * U.1⁻¹) * U.1 := by group
      _ = U.1⁻¹ * (U.1 * g₂.1 * U.1⁻¹) * U.1 := by rw [hval]
      _ = g₂.1 := by group)
  let S' : Subgroup (pauliQubitGroup n) := S.map conjHom
  let e : S ≃* S' := S.equivMapOfInjective conjHom hinj
  refine ⟨S', e.surjective.isMulCommutative, by rw [← Nat.card_congr e.toEquiv, hcard], ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rw [map_smul, ← toEuclideanLin_mul_apply]
  have hcancel : (conjHom g).1.1 * U.1.1 = U.1.1 * g.1.1 := by
    change (U.1.1 * g.1.1 * (U.1⁻¹).1) * U.1.1 = U.1.1 * g.1.1
    rw [mul_assoc (U.1.1 * g.1.1),
      show (U.1⁻¹).1 * U.1.1 = 1 from congrArg Subtype.val (inv_mul_cancel U.1), mul_one]
  rw [hcancel, toEuclideanLin_mul_apply, hfix g hg]

/-- Every Clifford-preparable $n$-qubit state is a stabilizer state. -/
theorem IsCliffordPreparable.isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsCliffordPreparable ψ) : IsStabilizerState ψ := by
  obtain ⟨c, U, rfl⟩ := hψ; exact (isStabilizerState_ket_false n).clifford_smul c U

end CliffordInvariance

section WStateTwoAndNonStabilizer

/-- The parity operator $-Z^{\otimes n}$ stabilizes `wState n` for every $n \in \mathbb{N}$. -/
theorem negAllZPauli_mem_pauliStabilizer_wState (n : ℕ) :
    ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ false) (fun _ ↦ true)⟩ ∈
      pauliStabilizer (wState n) := by
  rw [mem_pauliStabilizer_iff]; ext a
  rw [show (pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true) :
      Matrix.unitaryGroup (Fin n → Bool) ℂ).1 = pauliNMat 2 (fun _ ↦ false) (fun _ ↦ true) from rfl,
    toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_two, Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false]
  by_cases ha : ∃ k : Fin n, a = oneHotBitstring k
  · obtain ⟨k, rfl⟩ := ha
    have hprod : (∏ i : Fin n, (bitSpin (oneHotBitstring k i) : ℂ)) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : (∏ i ∈ Finset.univ.erase k, (bitSpin (oneHotBitstring k i) : ℂ)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hrest]; simp
    rw [hprod]; ring
  · push Not at ha; rw [wState_apply_of_ne_oneHotBitstring ha, mul_zero]

private def mkTwoBits (b₀ b₁ : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then b₀ else b₁

private lemma fin_two_bool_eq_mk (a : Fin 2 → Bool) : a = mkTwoBits (a 0) (a 1) := by
  ext i; fin_cases i <;> rfl

/-- The two-qubit Pauli operator $+X_0 X_1$ stabilizes `wState 2`. -/
theorem pauliXX_mem_pauliStabilizer_wState_two :
    ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false),
      pauliNUnitary_mem_pauliQubitGroup 0 (fun _ ↦ true) (fun _ ↦ false)⟩ ∈
      pauliStabilizer (wState 2) := by
  rw [mem_pauliStabilizer_iff]; ext a
  rw [show (pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false) :
      Matrix.unitaryGroup (Fin 2 → Bool) ℂ).1 = pauliNMat 0 (fun _ ↦ true) (fun _ ↦ false) from rfl,
    toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_zero, Bool.false_eq_true, and_false, ↓reduceIte, mul_one, one_mul,
    Bool.xor_true]
  rw [fin_two_bool_eq_mk a, wState_apply, wState_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases ha0 : a 0 <;> rcases ha1 : a 1 <;>
    simp [mkTwoBits, oneHotBitstring_def, funext_iff, Fin.forall_fin_two]

/-- The two-qubit Pauli operator $+Y_0 Y_1$ stabilizes `wState 2`. -/
theorem pauliYY_mem_pauliStabilizer_wState_two :
    ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 0 (fun _ ↦ true) (fun _ ↦ true)⟩ ∈
      pauliStabilizer (wState 2) := by
  rw [mem_pauliStabilizer_iff]; ext a
  rw [show (pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ true) :
      Matrix.unitaryGroup (Fin 2 → Bool) ℂ).1 = pauliNMat 0 (fun _ ↦ true) (fun _ ↦ true) from rfl,
    toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_zero, ↓reduceIte, one_mul, Bool.xor_true, Fin.prod_univ_two, Fin.isValue]
  rw [fin_two_bool_eq_mk a, wState_apply, wState_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases ha0 : a 0 <;> rcases ha1 : a 1 <;>
    simp [mkTwoBits, oneHotBitstring_def, funext_iff, Fin.forall_fin_two]

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ a : Fin 2 → Bool, f a) = f (mkTwoBits false false) + f (mkTwoBits false true) +
      f (mkTwoBits true false) + f (mkTwoBits true true) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun a ↦ (a 0, a 1), invFun := fun p ↦ mkTwoBits p.1 p.2
      left_inv := fun a ↦ (fin_two_bool_eq_mk a).symm, right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f (mkTwoBits p.1 p.2))
    (fun a ↦ congrArg f (fin_two_bool_eq_mk a)),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  abel

private lemma matrix_fin_two_bool_ext {A B : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ}
    (h : ∀ a₀ a₁ b₀ b₁ : Bool,
      A (mkTwoBits a₀ a₁) (mkTwoBits b₀ b₁) = B (mkTwoBits a₀ a₁) (mkTwoBits b₀ b₁)) : A = B := by
  ext a b; rw [fin_two_bool_eq_mk a, fin_two_bool_eq_mk b]; exact h (a 0) (a 1) (b 0) (b 1)

private def wTwoSignMat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun r c ↦ if xor (r 0) (r 1) = !(c 1) then if r 0 && c 0 then -1 else 1 else 0

/-- At $n = 2$, the state $W_2 = \frac{1}{\sqrt{2}}(|10\rangle + |01\rangle)$ is
Clifford-preparable from $|00\rangle$ via $\mathrm{CNOT}_{0,1}(H_0 \otimes X_1)$. -/
theorem isCliffordPreparable_wState_two : IsCliffordPreparable (wState 2) := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs_mul : star s * s * 2 = 1 := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    rw [show star s = s by simp [s]]
    calc s * s * 2 = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ * 2 := by simp [s]
      _ = 1 := by rw [hsq, inv_mul_cancel₀ two_ne_zero]
  have hsign_unit : wTwoSignMat * wTwoSignMatᴴ = (2 : ℂ) • 1 := by
    apply matrix_fin_two_bool_ext; intro a₀ a₁ b₀ b₁
    cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
      simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, funext_iff,
        Fin.forall_fin_two] <;> norm_num
  have hmemU : s • wTwoSignMat ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (s • wTwoSignMat) * (s • wTwoSignMat)ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsign_unit,
      smul_smul, hs_mul, one_smul]
  let U₀ : Matrix.unitaryGroup (Fin 2 → Bool) ℂ := ⟨s • wTwoSignMat, hmemU⟩
  have hcliff : IsCliffordUnitary U₀ := by
    have hconj_eq : ∀ (P Q : Matrix.unitaryGroup (Fin 2 → Bool) ℂ),
        wTwoSignMat * P.1 = Q.1 * wTwoSignMat → U₀ * P * U₀⁻¹ = Q := fun P Q hPQ ↦ by
      rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
      change (s • wTwoSignMat) * P.1 = Q.1 * (s • wTwoSignMat)
      rw [Matrix.smul_mul, Matrix.mul_smul, hPQ]
    refine isCliffordUnitary_of_pauliSite (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i
      · rw [hconj_eq _ (pauliSiteZ 0) (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
          simp_rw [pauliSiteX_def, pauliSiteZ_def, coe_pauliNUnitary]
          cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
            simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
              Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliSiteZ_mem_pauliQubitGroup 0
      · rw [hconj_eq _ (pauliSiteX 1) (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
          simp_rw [pauliSiteX_def, coe_pauliNUnitary]
          cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
            simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
              Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliSiteX_mem_pauliQubitGroup 1
    · fin_cases i
      · rw [hconj_eq _ (pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false))
          (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
            simp_rw [pauliSiteZ_def, coe_pauliNUnitary]
            cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
              simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
                Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliNUnitary_mem_pauliQubitGroup _ _ _
      · rw [hconj_eq _ (pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true))
          (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
            simp_rw [pauliSiteZ_def, coe_pauliNUnitary]
            cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
              simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
                Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliNUnitary_mem_pauliQubitGroup _ _ _
  refine ⟨1, ⟨U₀, hcliff⟩, ?_⟩
  ext a; rw [fin_two_bool_eq_mk a]
  change (wState 2).ofLp (mkTwoBits (a 0) (a 1)) =
    (1 : ℂ) * ((s • wTwoSignMat) *ᵥ (ket (fun _ : Fin 2 ↦ false)).ofLp) (mkTwoBits (a 0) (a 1))
  rw [wState_apply, Fin.sum_univ_two]
  rcases a 0 <;> rcases a 1 <;>
    simp [Matrix.mulVec, dotProduct, sum_fin_two_bool, wTwoSignMat, mkTwoBits, s,
      oneHotBitstring_def, funext_iff, Fin.forall_fin_two]

/-- At $n = 2$, the two-qubit state `wState 2` is a stabilizer state. -/
theorem isStabilizerState_wState_two : IsStabilizerState (wState 2) :=
  isCliffordPreparable_wState_two.isStabilizerState

/-- For every $n \ge 3$, the Pauli stabilizer of `wState n` consists solely of $+I$ and
$-Z^{\otimes n}$. -/
theorem mem_pauliStabilizer_wState_iff {n : ℕ} (hn : 3 ≤ n) (g : pauliQubitGroup n) :
    g ∈ pauliStabilizer (wState n) ↔
      g = 1 ∨ g = ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
        pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ false) (fun _ ↦ true)⟩ := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨k, x, z, hkxz⟩ := mem_pauliQubitGroup_iff.mp g.2
    rw [mem_pauliStabilizer_iff] at hg
    have hact : ∀ a : Fin n → Bool,
        pauliPhase k *
          (∏ i : Fin n,
            (if x i ∧ z i then -Complex.I else 1) * (if z i then (bitSpin (a i) : ℂ) else 1)) *
          (wState n).ofLp (fun i ↦ xor (a i) (x i)) = (wState n).ofLp a := fun a ↦ by
      have ha := congrArg (fun ψ : QubitSpace n ↦ ψ.ofLp a) hg
      rwa [show g.1.1 = pauliNMat k x z from congrArg Subtype.val hkxz,
        toEuclideanLin_pauliNMat_apply] at ha
    have hcoef_ne : ∀ a : Fin n → Bool, pauliPhase k *
        (∏ i : Fin n, (if x i ∧ z i then -Complex.I else 1) *
          (if z i then (bitSpin (a i) : ℂ) else 1)) ≠ 0 := fun a ↦
      mul_ne_zero (pauliPhase_ne_zero k) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        mul_ne_zero (by split_ifs <;> simp [Complex.I_ne_zero])
          (by by_cases hzi : z i <;> simp [hzi, bitSpin_ne_zero]))
    have hamp_ne : (((Real.sqrt n : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne')
    have hsupp : ∀ a : Fin n → Bool,
        (∃ j : Fin n, (fun i ↦ xor (a i) (x i)) = oneHotBitstring j) ↔
          (∃ j : Fin n, a = oneHotBitstring j) := fun a ↦ by
      have hiff : (wState n).ofLp (fun i ↦ xor (a i) (x i)) ≠ 0 ↔ (wState n).ofLp a ≠ 0 :=
        ⟨fun hne h0 ↦ mul_ne_zero (hcoef_ne a) hne (by rw [hact a, h0]),
         fun hne h0 ↦ hne (by rw [← hact a, h0, mul_zero])⟩
      have hchar : ∀ b : Fin n → Bool, (wState n).ofLp b ≠ 0 ↔ ∃ j : Fin n, b = oneHotBitstring j :=
        fun b ↦ ⟨fun hne ↦ by
          by_contra hno; push Not at hno; exact hne (wState_apply_of_ne_oneHotBitstring hno),
          fun ⟨j, hj⟩ ↦ hj ▸ (wState_apply_oneHotBitstring j).symm ▸ hamp_ne⟩
      rwa [hchar, hchar] at hiff
    have hx : x = fun _ ↦ false := by
      funext i₀; by_contra hxi₀
      have hxi₀_true : x i₀ = true := by cases hx0 : x i₀ <;> simp_all
      have hx_not_oh : ¬ ∃ j : Fin n, x = oneHotBitstring j := by
        simpa using (hsupp (fun _ ↦ false)).not.mpr fun ⟨j, hj⟩ ↦ by simpa using congrFun hj j
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (show x ≠ oneHotBitstring i₀ from fun h ↦
        hx_not_oh ⟨i₀, h⟩)
      have hi₁_ne_i₀ : i₁ ≠ i₀ := fun h ↦ hi₁ (by subst h; simp [hxi₀_true])
      have hxi₁_true : x i₁ = true := by
        simp only [oneHotBitstring_apply, hi₁_ne_i₀, decide_false] at hi₁
        cases hx1 : x i₁ <;> simp_all
      obtain ⟨k₁, hk₁⟩ := (hsupp (oneHotBitstring i₀)).mpr ⟨i₀, rfl⟩
      have hk₁_eq : i₁ = k₁ := by
        have hval := congrFun hk₁ i₁
        simp only [oneHotBitstring_apply, hi₁_ne_i₀, decide_false, hxi₁_true,
          Bool.false_xor] at hval
        exact of_decide_eq_true hval.symm
      rw [← hk₁_eq] at hk₁
      have hcard_erase : 0 < ((Finset.univ.erase i₀).erase i₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁_ne_i₀, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hcard_erase
      have hi₂_ne_i₁ : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
      have hi₂_ne_i₀ : i₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1
      have hxi₂_false : x i₂ = false := by simpa [hi₂_ne_i₀, hi₂_ne_i₁] using congrFun hk₁ i₂
      obtain ⟨k₂, hk₂⟩ := (hsupp (oneHotBitstring i₂)).mpr ⟨i₂, rfl⟩
      have hi₀_eq_k₂ : i₀ = k₂ := of_decide_eq_true (by
        simpa [hi₂_ne_i₀.symm, hxi₀_true] using (congrFun hk₂ i₀).symm)
      have hi₁_eq_k₂ : i₁ = k₂ := of_decide_eq_true (by
        simpa [hi₂_ne_i₁.symm, hxi₁_true] using (congrFun hk₂ i₁).symm)
      exact hi₁_ne_i₀ (hi₁_eq_k₂.trans hi₀_eq_k₂.symm)
    subst hx
    have hspin_eq : ∀ j : Fin n, pauliPhase k * (bitSpin (z j) : ℂ) = 1 := fun j ↦ by
      have hj := hact (oneHotBitstring j)
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false,
        wState_apply_oneHotBitstring] at hj
      have hprod : (∏ i : Fin n,
          if z i then (bitSpin (oneHotBitstring j i) : ℂ) else 1) = (bitSpin (z j) : ℂ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : (∏ i ∈ Finset.univ.erase j,
            if z i then (bitSpin (oneHotBitstring j i) : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest, mul_one]; cases z j <;> simp
      rw [hprod] at hj
      exact mul_right_cancel₀ hamp_ne (hj.trans (one_mul _).symm)
    let j₀ : Fin n := ⟨0, by omega⟩
    rcases hzj₀ : z j₀ with _ | _
    · left
      have hk0 : k = 0 := pauliPhase_injective (by simpa [hzj₀, pauliPhase_zero] using hspin_eq j₀)
      have hz0 : z = fun _ ↦ false := funext fun j ↦ by
        have h := hspin_eq j; rw [hk0, pauliPhase_zero, one_mul] at h
        cases hzj : z j <;> simp [hzj] at h ⊢; norm_num at h
      subst hk0 hz0; exact Subtype.ext (hkxz.trans pauliNUnitary_zero_false_false)
    · right
      have hk2 : k = 2 := pauliPhase_injective (by
        have h := hspin_eq j₀; rw [hzj₀, bitSpin_true] at h; push_cast at h
        have h' : pauliPhase k = -1 := by linear_combination -h
        rwa [pauliPhase_two])
      have hz1 : z = fun _ ↦ true := funext fun j ↦ by
        have h := hspin_eq j; rw [hk2, pauliPhase_two] at h
        cases hzj : z j <;> simp [hzj] at h ⊢; norm_num at h
      subst hk2 hz1; exact Subtype.ext hkxz
  · rintro (rfl | rfl)
    · exact (pauliStabilizer (wState n)).one_mem
    · exact negAllZPauli_mem_pauliStabilizer_wState n

/-- For every $n \ge 3$, the Pauli stabilizer subgroup of `wState n` has cardinality $2$. -/
theorem natCard_pauliStabilizer_wState {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (pauliStabilizer (wState n)) = 2 := by
  let g₁ : pauliQubitGroup n :=
    ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ false) (fun _ ↦ true)⟩
  have hne : (1 : pauliQubitGroup n) ≠ g₁ := fun h ↦ by
    have hval : pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) =
        pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true) :=
      pauliNUnitary_zero_false_false.trans (congrArg Subtype.val h)
    have hk0 : (0 : ZMod 4) = 2 := congrArg Prod.fst
      (@pauliNUnitary_injective n (0, fun _ ↦ false, fun _ ↦ false)
        (2, fun _ ↦ false, fun _ ↦ true) hval)
    exact absurd hk0 (by decide)
  let e : Bool ≃ pauliStabilizer (wState n) := Equiv.ofBijective
    (fun b ↦ if b then ⟨g₁, negAllZPauli_mem_pauliStabilizer_wState n⟩
      else ⟨1, (pauliStabilizer (wState n)).one_mem⟩)
    ⟨fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd (congrArg Subtype.val hb) hne
      · exact absurd (congrArg Subtype.val hb).symm hne
      · rfl,
     fun ⟨g, hg⟩ ↦ by
      rcases (mem_pauliStabilizer_wState_iff hn g).mp hg with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For every $n \ge 3$, the $n$-qubit $W_n$ state is *not* a stabilizer state. -/
theorem not_isStabilizerState_wState {n : ℕ} (hn : 3 ≤ n) : ¬ IsStabilizerState (wState n) := by
  intro hstab
  have hle := two_pow_le_natCard_pauliStabilizer_of_isStabilizerState hstab
  rw [natCard_pauliStabilizer_wState hn] at hle
  have hpow : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  omega

/-- For every $n \ge 3$, the $n$-qubit $W_n$ state is *not* Clifford-preparable. -/
theorem not_isCliffordPreparable_wState {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCliffordPreparable (wState n) :=
  fun h ↦ not_isStabilizerState_wState hn h.isStabilizerState

end WStateTwoAndNonStabilizer

end QuantumInformation
