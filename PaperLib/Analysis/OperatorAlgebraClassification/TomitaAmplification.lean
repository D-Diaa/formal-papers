module

public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaLyapunov

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# $2 \times 2$ Amplification and Spectral Scaling for Tomita's Theorem

This module provides the $2 \times 2$ Rieffel–van Daele amplification construction and spectral
scaling identities used in the proof of Tomita's conjugation theorem (`TomitaConjugation`).

## Main declarations

* `VonNeumannAlgebra.AmpH`, `VonNeumannAlgebra.ampProj`, `VonNeumannAlgebra.ampIncl`,
  `VonNeumannAlgebra.leftMatOp`, `VonNeumannAlgebra.rightMatOp`, `VonNeumannAlgebra.diagMatOp`:
  $2 \times 2$ block operators on $\tilde H = \ell^2(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2, H)$.
* `VonNeumannAlgebra.ampVec`, `VonNeumannAlgebra.ampVNA`, `VonNeumannAlgebra.mem_ampVNA_iff`,
  `VonNeumannAlgebra.mem_ampVNA_commutant_iff`, `VonNeumannAlgebra.isCyclicVector_ampVec`,
  `VonNeumannAlgebra.isSeparatingVector_ampVec`: the amplified von Neumann algebra $M_2(M)$, its
  commutant, and its cyclic-separating vector $\tilde\Omega_\mu = \mathrm{diag}(\Omega, \mu\Omega)$.
* `VonNeumannAlgebra.scaleFn`, `VonNeumannAlgebra.scaleOp_props`,
  `VonNeumannAlgebra.sqrt_mul_two_sub_sq`: spectral scaling $R_\lambda = f_\lambda(R)$ and
  algebraic square-root identities.
* `VonNeumannAlgebra.modUnitary_diagMatOp`: block-diagonal factorization of the bounded modular
  unitary group.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter

namespace VonNeumannAlgebra

section AmpOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $2 \times 2$ amplified Hilbert space $\tilde H = \ell^2(\mathrm{Fin}\,2 \times
\mathrm{Fin}\,2, H)$. -/
abbrev AmpH (H : Type*) := PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ H)

/-- Coordinate projection from `AmpH H` onto entry `p : Fin 2 × Fin 2`. -/
def ampProj (p : Fin 2 × Fin 2) : AmpH H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : Fin 2 × Fin 2 ↦ H) p

/-- Coordinate inclusion from `H` into entry `p : Fin 2 × Fin 2` of `AmpH H`. -/
def ampIncl (p : Fin 2 × Fin 2) : H →L[ℂ] AmpH H :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 × Fin 2 ↦ H)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin 2 × Fin 2 ↦ H) p)

/-- Evaluation of the coordinate projection `ampProj p` on `AmpH H`. -/
@[simp] theorem ampProj_apply (p : Fin 2 × Fin 2) (v : AmpH H) :
    ampProj p v = v p := by rfl

/-- Evaluation of the coordinate inclusion `ampIncl p` into `AmpH H`. -/
@[simp] theorem ampIncl_apply (p : Fin 2 × Fin 2) (x : H) :
    ampIncl p x = PiLp.single 2 p x := by
  ext q
  simp [ampIncl, PiLp.single_apply]

/-- Left matrix multiplication on `AmpH H`: $(L(a) v)_{i,j} = \sum_k a_{i,k} v_{k,j}$. -/
def leftMatOp (a : Fin 2 → Fin 2 → H →L[ℂ] H) : AmpH H →L[ℂ] AmpH H :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    (ampIncl (i, j)).comp ((a i k).comp (ampProj (k, j)))

/-- Right matrix multiplication on `AmpH H`: $(R(b) v)_{i,j} = \sum_k b_{k,j} v_{i,k}$. -/
def rightMatOp (b : Fin 2 → Fin 2 → H →L[ℂ] H) : AmpH H →L[ℂ] AmpH H :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    (ampIncl (i, j)).comp ((b k j).comp (ampProj (i, k)))

/-- Block-diagonal operator on `AmpH H`: $(\mathrm{diag}(D) v)_p = D_p (v_p)$. -/
def diagMatOp (D : Fin 2 × Fin 2 → H →L[ℂ] H) : AmpH H →L[ℂ] AmpH H :=
  ∑ p : Fin 2 × Fin 2, (ampIncl p).comp ((D p).comp (ampProj p))

/-- Coordinate formula for left matrix multiplication `leftMatOp a`. -/
@[simp] theorem leftMatOp_apply (a : Fin 2 → Fin 2 → H →L[ℂ] H) (v : AmpH H) (i j : Fin 2) :
    (leftMatOp a v) (i, j) = ∑ k : Fin 2, a i k (v (k, j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [leftMatOp, Fin.sum_univ_two]

/-- Coordinate formula for right matrix multiplication `rightMatOp b`. -/
@[simp] theorem rightMatOp_apply (b : Fin 2 → Fin 2 → H →L[ℂ] H) (v : AmpH H)
    (i j : Fin 2) :
    (rightMatOp b v) (i, j) = ∑ k : Fin 2, b k j (v (i, k)) := by
  fin_cases i <;> fin_cases j <;>
    simp [rightMatOp, Fin.sum_univ_two]

/-- Coordinate formula for the block-diagonal operator `diagMatOp D`. -/
@[simp] theorem diagMatOp_apply (D : Fin 2 × Fin 2 → H →L[ℂ] H) (v : AmpH H)
    (p : Fin 2 × Fin 2) :
    (diagMatOp D v) p = D p (v p) := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [diagMatOp, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Injectivity of `leftMatOp`: equal left matrix operators have equal matrix entries. -/
theorem leftMatOp_ext {a c : Fin 2 → Fin 2 → H →L[ℂ] H}
    (h : leftMatOp a = leftMatOp c) : a = c := by
  funext i k
  ext x
  have h1 := congrArg (fun T : AmpH H →L[ℂ] AmpH H ↦ (T (PiLp.single 2 (k, 0) x)) (i, 0)) h
  simp only [leftMatOp_apply, PiLp.single_apply, Prod.mk.injEq, and_true] at h1
  fin_cases k <;> simpa using h1

private lemma leftMatOp_mul (a c : Fin 2 → Fin 2 → H →L[ℂ] H) :
    leftMatOp a * leftMatOp c = leftMatOp (fun i l ↦ ∑ k : Fin 2, a i k * c k l) := by
  ext v ⟨i, j⟩
  simp only [mul_apply_eq_comp, leftMatOp_apply, sum_apply, map_sum]
  rw [Finset.sum_comm]

private lemma leftMatOp_one :
    leftMatOp (fun i j : Fin 2 ↦ if i = j then (1 : H →L[ℂ] H) else 0) = 1 := by
  ext v ⟨i, j⟩
  fin_cases i <;> simp [leftMatOp_apply]

private lemma leftMatOp_add (a c : Fin 2 → Fin 2 → H →L[ℂ] H) :
    leftMatOp a + leftMatOp c = leftMatOp (fun i j ↦ a i j + c i j) := by
  ext v ⟨i, j⟩
  simp [leftMatOp_apply, Finset.sum_add_distrib]

private lemma leftMatOp_zero :
    leftMatOp (fun _ _ : Fin 2 ↦ (0 : H →L[ℂ] H)) = 0 := by
  ext v ⟨i, j⟩
  simp [leftMatOp_apply]

private lemma leftMatOp_smul (z : ℂ) (a : Fin 2 → Fin 2 → H →L[ℂ] H) :
    z • leftMatOp a = leftMatOp (fun i j ↦ z • a i j) := by
  ext v ⟨i, j⟩
  simp [leftMatOp_apply]

/-- The diagonal cyclic-separating vector $\tilde\Omega_\mu = \mathrm{diag}(\Omega, \mu\Omega)$
in `AmpH H`. -/
def ampVec (Ω : H) (μ : ℝ) : AmpH H :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    if p = (0, 0) then Ω else if p = (1, 1) then (μ : ℂ) • Ω else 0

/-- Coordinate formula for the diagonal vector `ampVec Ω μ`. -/
@[simp] theorem ampVec_apply (Ω : H) (μ : ℝ) (p : Fin 2 × Fin 2) :
    ampVec Ω μ p = if p = (0, 0) then Ω else if p = (1, 1) then (μ : ℂ) • Ω else 0 := by rfl

/-- Multiplication of block-diagonal operators acts entrywise. -/
theorem diagMatOp_mul (D E : Fin 2 × Fin 2 → H →L[ℂ] H) :
    diagMatOp D * diagMatOp E = diagMatOp (fun p ↦ D p * E p) := by
  ext v p; simp [mul_apply_eq_comp]

private lemma diagMatOp_one : diagMatOp (fun _ : Fin 2 × Fin 2 ↦ (1 : H →L[ℂ] H)) = 1 := by
  ext v p; simp

private lemma diagMatOp_add (D E : Fin 2 × Fin 2 → H →L[ℂ] H) :
    diagMatOp D + diagMatOp E = diagMatOp (fun p ↦ D p + E p) := by
  ext v p; simp

private lemma diagMatOp_smul (c : ℂ) (D : Fin 2 × Fin 2 → H →L[ℂ] H) :
    c • diagMatOp D = diagMatOp (fun p ↦ c • D p) := by
  ext v p; simp

end AmpOps

section AmpVNA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint of a left matrix operator is the conjugate transpose. -/
theorem leftMatOp_star (a : Fin 2 → Fin 2 → H →L[ℂ] H) :
    star (leftMatOp a) = leftMatOp (fun i j ↦ star (a j i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [leftMatOp_apply, Fintype.sum_prod_type, inner_sum, sum_inner]
  have h1 : ∀ i j k : Fin 2,
      ⟪star (a k i) (v (k, j)), w (i, j)⟫_ℂ = ⟪v (k, j), a k i (w (i, j))⟫_ℂ :=
    fun i j k ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  calc ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ⟪star (a k i) (v (k, j)), w (i, j)⟫_ℂ
      = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ⟪v (k, j), a k i (w (i, j))⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ h1 i j k
    _ = ∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2, ⟪v (k, j), a k i (w (i, j))⟫_ℂ := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]

/-- Adjoint of a right matrix operator is the conjugate transpose. -/
theorem rightMatOp_star (b : Fin 2 → Fin 2 → H →L[ℂ] H) :
    star (rightMatOp b) = rightMatOp (fun i j ↦ star (b j i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [rightMatOp_apply, Fintype.sum_prod_type, inner_sum, sum_inner]
  have h1 : ∀ i j k : Fin 2,
      ⟪star (b j k) (v (i, k)), w (i, j)⟫_ℂ = ⟪v (i, k), b j k (w (i, j))⟫_ℂ :=
    fun i j k ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  calc ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ⟪star (b j k) (v (i, k)), w (i, j)⟫_ℂ
      = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ⟪v (i, k), b j k (w (i, j))⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ h1 i j k
    _ = ∑ i : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2, ⟪v (i, k), b j k (w (i, j))⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private lemma leftMatOp_comm_rightMatOp {M : VonNeumannAlgebra H}
    {a b : Fin 2 → Fin 2 → H →L[ℂ] H} (ha : ∀ i j, a i j ∈ M)
    (hb : ∀ i j, b i j ∈ M.commutant) :
    leftMatOp a * rightMatOp b = rightMatOp b * leftMatOp a := by
  ext v ⟨i, j⟩
  simp only [mul_apply_eq_comp, leftMatOp_apply, rightMatOp_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm := mem_commutant_iff.mp (hb l j) (a i k) (ha i k)
  exact DFunLike.congr_fun hcomm (v (k, l))

private lemma centralizer_leftMatOp (M : VonNeumannAlgebra H) :
    ({T : AmpH H →L[ℂ] AmpH H | ∃ a : Fin 2 → Fin 2 → H →L[ℂ] H,
      (∀ i j, a i j ∈ M) ∧ T = leftMatOp a}).centralizer =
    {T : AmpH H →L[ℂ] AmpH H | ∃ b : Fin 2 → Fin 2 → H →L[ℂ] H,
      (∀ i j, b i j ∈ M.commutant) ∧ T = rightMatOp b} := by
  ext T
  constructor
  · intro hT
    let t (i j k l : Fin 2) : H →L[ℂ] H := (ampProj (i, j)).comp (T.comp (ampIncl (k, l)))
    have hite (P : Prop) [Decidable P] (y : H) :
        (if P then (1 : H →L[ℂ] H) else 0) y = if P then y else 0 := by
      split_ifs <;> simp
    have hE (p q : Fin 2) :
        leftMatOp (fun i j : Fin 2 ↦ if i = p ∧ j = q then (1 : H →L[ℂ] H) else 0) ∈
          {S : AmpH H →L[ℂ] AmpH H | ∃ a, (∀ i j, a i j ∈ M) ∧ S = leftMatOp a} :=
      ⟨_, fun i j ↦ by split_ifs; exacts [M.one_mem, M.zero_mem], rfl⟩
    have hcommE (p q i j l : Fin 2) (x : H) :
        (if i = p then t q j q l x else 0) = t i j p l x := by
      have hc := hT _ (hE p q)
      have h1 := congrArg (fun S : AmpH H →L[ℂ] AmpH H ↦
        (S (PiLp.single 2 (q, l) x)) (i, j)) hc
      simp only [mul_apply_eq_comp, leftMatOp_apply, hite] at h1
      have hL : (∑ k : Fin 2, if i = p ∧ k = q then
          (T (PiLp.single 2 (q, l) x)) (k, j) else 0) =
          if i = p then t q j q l x else 0 := by
        by_cases hip : i = p
        · simp [hip, t]
        · simp [hip]
      have hR : (T (leftMatOp (fun i j : Fin 2 ↦
            if i = p ∧ j = q then (1 : H →L[ℂ] H) else 0) (PiLp.single 2 (q, l) x))) (i, j) =
          t i j p l x := by
        have hvec : leftMatOp (fun i j : Fin 2 ↦
              if i = p ∧ j = q then (1 : H →L[ℂ] H) else 0) (PiLp.single 2 (q, l) x) =
            PiLp.single 2 (p, l) x := by
          ext ⟨r, s⟩
          simp only [leftMatOp_apply, PiLp.single_apply, Prod.mk.injEq, hite]
          fin_cases q <;> by_cases hrp : r = p <;> by_cases hsl : s = l <;> simp [hrp, hsl]
        rw [hvec]; simp [t]
      rw [hL] at h1
      exact h1.trans hR
    let b (l j : Fin 2) : H →L[ℂ] H := t 0 j 0 l
    have hT_eq : T = rightMatOp b := by
      ext v ⟨i, j⟩
      have hv : v = ∑ p : Fin 2, ∑ q : Fin 2, PiLp.single 2 (p, q) (v (p, q)) := by
        ext ⟨r, s⟩
        fin_cases r <;> fin_cases s <;>
          simp [Fin.sum_univ_two]
      conv_lhs => rw [hv]
      simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, rightMatOp_apply]
      have hsum : ∀ p q : Fin 2, (T (PiLp.single 2 (p, q) (v (p, q)))) (i, j) =
          if i = p then b q j (v (p, q)) else 0 := fun p q ↦ by
        have ht : (T (PiLp.single 2 (p, q) (v (p, q)))) (i, j) = t i j p q (v (p, q)) := by
          simp [t]
        rw [ht, ← hcommE p 0 i j q (v (p, q))]
      simp_rw [hsum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [Finset.sum_ite_eq]
    refine ⟨b, fun l j ↦ ?_, hT_eq⟩
    rw [mem_commutant_iff]
    intro a ha
    have hdiag : leftMatOp (fun i j : Fin 2 ↦ if i = j then a else 0) ∈
        {S : AmpH H →L[ℂ] AmpH H | ∃ c, (∀ i j, c i j ∈ M) ∧ S = leftMatOp c} :=
      ⟨_, fun i j ↦ by split_ifs; exacts [ha, M.zero_mem], rfl⟩
    have hc := hT _ hdiag
    rw [hT_eq] at hc
    ext x
    have h1 := congrArg (fun S : AmpH H →L[ℂ] AmpH H ↦
      (S (PiLp.single 2 (0, l) x)) (0, j)) hc
    simp only [mul_apply_eq_comp, leftMatOp_apply, rightMatOp_apply, PiLp.single_apply,
      Prod.mk.injEq] at h1
    fin_cases l <;> simpa [mul_apply_eq_comp] using h1
  · rintro ⟨b, hb, rfl⟩ S ⟨a, ha, rfl⟩
    exact leftMatOp_comm_rightMatOp ha hb

private lemma centralizer_rightMatOp (M : VonNeumannAlgebra H) :
    ({T : AmpH H →L[ℂ] AmpH H | ∃ b : Fin 2 → Fin 2 → H →L[ℂ] H,
      (∀ i j, b i j ∈ M.commutant) ∧ T = rightMatOp b}).centralizer =
    {T : AmpH H →L[ℂ] AmpH H | ∃ a : Fin 2 → Fin 2 → H →L[ℂ] H,
      (∀ i j, a i j ∈ M) ∧ T = leftMatOp a} := by
  ext T
  constructor
  · intro hT
    let t (i j k l : Fin 2) : H →L[ℂ] H := (ampProj (i, j)).comp (T.comp (ampIncl (k, l)))
    have hite (P : Prop) [Decidable P] (y : H) :
        (if P then (1 : H →L[ℂ] H) else 0) y = if P then y else 0 := by
      split_ifs <;> simp
    have hF (p q : Fin 2) :
        rightMatOp (fun i j : Fin 2 ↦ if i = p ∧ j = q then (1 : H →L[ℂ] H) else 0) ∈
          {S : AmpH H →L[ℂ] AmpH H |
            ∃ b, (∀ i j, b i j ∈ M.commutant) ∧ S = rightMatOp b} :=
      ⟨_, fun i j ↦ by split_ifs; exacts [M.commutant.one_mem, M.commutant.zero_mem], rfl⟩
    have hcommF (p q i j k : Fin 2) (x : H) :
        (if j = q then t i p k p x else 0) = t i j k q x := by
      have hc := hT _ (hF p q)
      have h1 := congrArg (fun S : AmpH H →L[ℂ] AmpH H ↦
        (S (PiLp.single 2 (k, p) x)) (i, j)) hc
      simp only [mul_apply_eq_comp, rightMatOp_apply, hite] at h1
      have hL : (∑ r : Fin 2, if r = p ∧ j = q then
          (T (PiLp.single 2 (k, p) x)) (i, r) else 0) =
          if j = q then t i p k p x else 0 := by
        by_cases hjq : j = q
        · simp [hjq, t]
        · simp [hjq]
      have hR : (T (rightMatOp (fun r s : Fin 2 ↦
            if r = p ∧ s = q then (1 : H →L[ℂ] H) else 0) (PiLp.single 2 (k, p) x))) (i, j) =
          t i j k q x := by
        have hvec : rightMatOp (fun r s : Fin 2 ↦
              if r = p ∧ s = q then (1 : H →L[ℂ] H) else 0) (PiLp.single 2 (k, p) x) =
            PiLp.single 2 (k, q) x := by
          ext ⟨r, s⟩
          simp only [rightMatOp_apply, PiLp.single_apply, Prod.mk.injEq, hite]
          fin_cases p <;> by_cases hrk : r = k <;> by_cases hsq : s = q <;> simp [hrk, hsq]
        rw [hvec]; simp [t]
      rw [hL] at h1
      exact h1.trans hR
    let a (i k : Fin 2) : H →L[ℂ] H := t i 0 k 0
    have hT_eq : T = leftMatOp a := by
      ext v ⟨i, j⟩
      have hv : v = ∑ p : Fin 2, ∑ q : Fin 2, PiLp.single 2 (p, q) (v (p, q)) := by
        ext ⟨r, s⟩
        fin_cases r <;> fin_cases s <;>
          simp [Fin.sum_univ_two]
      conv_lhs => rw [hv]
      simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, leftMatOp_apply]
      have hsum : ∀ p q : Fin 2, (T (PiLp.single 2 (p, q) (v (p, q)))) (i, j) =
          if j = q then a i p (v (p, q)) else 0 := fun p q ↦ by
        have ht : (T (PiLp.single 2 (p, q) (v (p, q)))) (i, j) = t i j p q (v (p, q)) := by
          simp [t]
        rw [ht, ← hcommF 0 q i j p (v (p, q))]
      simp_rw [hsum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [Finset.sum_ite_eq]
    refine ⟨a, fun i k ↦ ?_, hT_eq⟩
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro b hb
    have hdiag : rightMatOp (fun r s : Fin 2 ↦ if r = s then b else 0) ∈
        {S : AmpH H →L[ℂ] AmpH H |
          ∃ d, (∀ r s, d r s ∈ M.commutant) ∧ S = rightMatOp d} :=
      ⟨_, fun r s ↦ by split_ifs; exacts [hb, M.commutant.zero_mem], rfl⟩
    have hc := hT _ hdiag
    rw [hT_eq] at hc
    ext x
    have h1 := congrArg (fun S : AmpH H →L[ℂ] AmpH H ↦
      (S (PiLp.single 2 (k, 0) x)) (i, 0)) hc
    simp only [mul_apply_eq_comp, leftMatOp_apply, rightMatOp_apply, PiLp.single_apply,
      Prod.mk.injEq] at h1
    fin_cases k <;> simpa [mul_apply_eq_comp] using h1
  · rintro ⟨a, ha, rfl⟩ S ⟨b, hb, rfl⟩
    exact (leftMatOp_comm_rightMatOp ha hb).symm

/-- The $2 \times 2$ amplified von Neumann algebra $\tilde M = M_2(M)$ acting by left
multiplication on `AmpH H`. -/
def ampVNA (M : VonNeumannAlgebra H) : VonNeumannAlgebra (AmpH H) where
  toStarSubalgebra :=
    { carrier := {T | ∃ a : Fin 2 → Fin 2 → H →L[ℂ] H,
        (∀ i j, a i j ∈ M) ∧ T = leftMatOp a}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
        exact ⟨_, fun i l ↦ sum_mem fun k _ ↦ mul_mem (ha i k) (hc k l), leftMatOp_mul a c⟩
      one_mem' :=
        ⟨_, fun i j ↦ by split_ifs; exacts [M.one_mem, M.zero_mem], leftMatOp_one.symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
        exact ⟨_, fun i j ↦ add_mem (ha i j) (hc i j), leftMatOp_add a c⟩
      zero_mem' := ⟨_, fun _ _ ↦ M.zero_mem, leftMatOp_zero.symm⟩
      algebraMap_mem' := fun z ↦
        ⟨fun i j ↦ if i = j then algebraMap ℂ (H →L[ℂ] H) z else 0,
          fun i j ↦ by dsimp only; split_ifs; exacts [M.algebraMap_mem z, M.zero_mem],
          by
            rw [Algebra.algebraMap_eq_smul_one, ← leftMatOp_one, leftMatOp_smul]
            congr 1; funext i j; split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, fun i j ↦ star_mem (ha j i), leftMatOp_star a⟩ }
  centralizer_centralizer' := by
    let S : Set (AmpH H →L[ℂ] AmpH H) :=
      {T | ∃ a : Fin 2 → Fin 2 → H →L[ℂ] H, (∀ i j, a i j ∈ M) ∧ T = leftMatOp a}
    change S.centralizer.centralizer = S
    dsimp only [S]
    rw [centralizer_leftMatOp M, centralizer_rightMatOp M]

/-- Membership characterization for the amplified von Neumann algebra `ampVNA M`. -/
theorem mem_ampVNA_iff {M : VonNeumannAlgebra H} {T : AmpH H →L[ℂ] AmpH H} :
    T ∈ ampVNA M ↔
      ∃ a : Fin 2 → Fin 2 → H →L[ℂ] H, (∀ i j, a i j ∈ M) ∧ T = leftMatOp a :=
  Iff.rfl

/-- Membership characterization for the commutant `(ampVNA M).commutant`. -/
theorem mem_ampVNA_commutant_iff {M : VonNeumannAlgebra H} {T : AmpH H →L[ℂ] AmpH H} :
    T ∈ (ampVNA M).commutant ↔
      ∃ b : Fin 2 → Fin 2 → H →L[ℂ] H,
        (∀ i j, b i j ∈ M.commutant) ∧ T = rightMatOp b := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant]
  let S : Set (AmpH H →L[ℂ] AmpH H) :=
    {T | ∃ a : Fin 2 → Fin 2 → H →L[ℂ] H, (∀ i j, a i j ∈ M) ∧ T = leftMatOp a}
  change T ∈ S.centralizer ↔ _
  dsimp only [S]
  rw [centralizer_leftMatOp M]; rfl

/-- If `Ω` is cyclic for `M` and `μ > 0`, then `ampVec Ω μ` is cyclic for `ampVNA M`. -/
theorem isCyclicVector_ampVec {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) {μ : ℝ} (hμ : 0 < μ) :
    (ampVNA M).IsCyclicVector (ampVec Ω μ) := by
  change (ampVNA M).cyclicSubspace (ampVec Ω μ) = ⊤
  rw [eq_top_iff]
  intro v _
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_cyclicSubspace, Metric.mem_closure_iff]
  intro ε hε
  have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hdense' (w : H) (η : ℝ) (hη : 0 < η) : ∃ b ∈ M, ‖b Ω - w‖ < η := by
    have hd : Dense ((fun b : H →L[ℂ] H ↦ b Ω) '' (M : Set (H →L[ℂ] H))) := by
      rw [dense_iff_closure_eq, ← M.coe_cyclicSubspace Ω, hcyc, Submodule.top_coe]
    obtain ⟨_, ⟨b, hbM, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hd w) η hη
    exact ⟨b, hbM, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  obtain ⟨b00, hb00, hd00⟩ := hdense' (v (0, 0)) (ε / 4) (by positivity)
  obtain ⟨b01, hb01, hd01⟩ :=
    hdense' ((μ : ℂ)⁻¹ • v (0, 1)) (ε / (4 * μ)) (by positivity)
  obtain ⟨b10, hb10, hd10⟩ := hdense' (v (1, 0)) (ε / 4) (by positivity)
  obtain ⟨b11, hb11, hd11⟩ :=
    hdense' ((μ : ℂ)⁻¹ • v (1, 1)) (ε / (4 * μ)) (by positivity)
  let b : Fin 2 → Fin 2 → H →L[ℂ] H := fun i j ↦
    if i = 0 then (if j = 0 then b00 else b01) else (if j = 0 then b10 else b11)
  have hbM : ∀ i j, b i j ∈ M := fun i j ↦ by
    dsimp only [b]; split_ifs <;> assumption
  refine ⟨leftMatOp b (ampVec Ω μ),
    ⟨leftMatOp b, mem_ampVNA_iff.mpr ⟨b, hbM, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖leftMatOp b (ampVec Ω μ) - v‖ ≤
      ∑ p : Fin 2 × Fin 2, ‖(leftMatOp b (ampVec Ω μ) - v) p‖ := by
    rw [PiLp.norm_eq_of_L2]
    have hsq : ∑ p : Fin 2 × Fin 2, ‖(leftMatOp b (ampVec Ω μ) - v) p‖ ^ 2 ≤
        (∑ p : Fin 2 × Fin 2, ‖(leftMatOp b (ampVec Ω μ) - v) p‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hcol1 (x y : H) (hx : ‖x - (μ : ℂ)⁻¹ • y‖ < ε / (4 * μ)) :
      ‖(μ : ℂ) • x - y‖ < ε / 4 := by
    have heq : (μ : ℂ) • x - y = (μ : ℂ) • (x - (μ : ℂ)⁻¹ • y) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμne, one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    calc μ * ‖x - (μ : ℂ)⁻¹ • y‖ < μ * (ε / (4 * μ)) :=
          mul_lt_mul_of_pos_left hx hμ
      _ = ε / 4 := by field_simp [hμ.ne']
  have hcoord : ∑ p : Fin 2 × Fin 2, ‖(leftMatOp b (ampVec Ω μ) - v) p‖ < ε := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00' : ‖(leftMatOp b (ampVec Ω μ) - v) (0, 0)‖ < ε / 4 := by
      simpa [b, leftMatOp_apply, Fin.sum_univ_two] using hd00
    have h01' : ‖(leftMatOp b (ampVec Ω μ) - v) (0, 1)‖ < ε / 4 := by
      have : (leftMatOp b (ampVec Ω μ) - v) (0, 1) = (μ : ℂ) • b01 Ω - v (0, 1) := by
        simp [b, leftMatOp_apply, Fin.sum_univ_two]
      rw [this]; exact hcol1 _ _ hd01
    have h10' : ‖(leftMatOp b (ampVec Ω μ) - v) (1, 0)‖ < ε / 4 := by
      simpa [b, leftMatOp_apply, Fin.sum_univ_two] using hd10
    have h11' : ‖(leftMatOp b (ampVec Ω μ) - v) (1, 1)‖ < ε / 4 := by
      have : (leftMatOp b (ampVec Ω μ) - v) (1, 1) = (μ : ℂ) • b11 Ω - v (1, 1) := by
        simp [b, leftMatOp_apply, Fin.sum_univ_two]
      rw [this]; exact hcol1 _ _ hd11
    linarith
  exact hle.trans_lt hcoord

/-- If `Ω` is separating for `M` and `μ > 0`, then `ampVec Ω μ` is separating for `ampVNA M`. -/
theorem isSeparatingVector_ampVec {M : VonNeumannAlgebra H} {Ω : H}
    (hsep : M.IsSeparatingVector Ω) {μ : ℝ} (hμ : 0 < μ) :
    (ampVNA M).IsSeparatingVector (ampVec Ω μ) := by
  intro T hT hT0
  obtain ⟨a, ha, rfl⟩ := mem_ampVNA_iff.mp hT
  have ha0 : ∀ i j, a i j = 0 := fun i j ↦ by
    have hcoord := congrArg (fun v : AmpH H ↦ v (i, j)) hT0
    simp only [leftMatOp_apply, Fin.sum_univ_two, ampVec_apply, PiLp.zero_apply] at hcoord
    fin_cases j
    · have h0 : a i 0 Ω = 0 := by simpa using hcoord
      exact hsep (ha i 0) h0
    · have h1 : (μ : ℂ) • a i 1 Ω = 0 := by simpa using hcoord
      exact hsep (ha i 1) ((smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hμ.ne'))
  ext v ⟨i, j⟩
  simp [leftMatOp_apply, ha0]

/-- Spectral scaling function
$f_\lambda(r) = \frac{2\lambda r}{\max((2-r)+\lambda r, \min(1,\lambda))}$. -/
@[expose] def scaleFn (lam r : ℝ) : ℝ :=
  (2 * lam * r) / max ((2 - r) + lam * r) (min 1 lam)

/-- Definitional equation for the spectral scaling function `scaleFn`. -/
theorem scaleFn_def (lam r : ℝ) :
    scaleFn lam r = (2 * lam * r) / max ((2 - r) + lam * r) (min 1 lam) := rfl

private lemma continuous_scaleFn {lam : ℝ} (hlam : 0 < lam) : Continuous (scaleFn lam) := by
  rw [funext (scaleFn_def lam)]
  have hmin : 0 < min 1 lam := lt_min zero_lt_one hlam
  refine (continuous_const.mul continuous_id).div
    (((continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)).max
      continuous_const) fun r ↦ (lt_of_lt_of_le hmin (le_max_right _ _)).ne'

private lemma scaleDen_ge {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    min 1 lam ≤ (2 - r) + lam * r := by
  by_cases h1 : lam ≤ 1
  · rw [min_eq_right h1]; nlinarith
  · push Not at h1; rw [min_eq_left h1.le]; nlinarith

/-- Positivity, bounds, injectivity, and algebraic scaling identities for `cfc (scaleFn lam) R`. -/
theorem scaleOp_props {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    {lam : ℝ} (hlam : 0 < lam) :
    let Rlam := cfc (scaleFn lam) R
    let Hlam := ((2 : H →L[ℂ] H) - R) + (lam : ℂ) • R
    0 ≤ Rlam ∧ Rlam ≤ 2 ∧ Function.Injective Rlam ∧
      Function.Injective ((2 : H →L[ℂ] H) - Rlam) ∧
      Function.Injective Hlam ∧
      Hlam * Rlam = ((2 * lam : ℝ) : ℂ) • R ∧
      Hlam * ((2 : H →L[ℂ] H) - Rlam) = (2 : ℂ) • ((2 : H →L[ℂ] H) - R) ∧
      Hlam * CFC.sqrt (Rlam * ((2 : H →L[ℂ] H) - Rlam)) =
        ((2 * Real.sqrt lam : ℝ) : ℂ) • CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) := by
  intro Rlam Hlam
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have h2R : (2 : H →L[ℂ] H) - R = cfc (fun r : ℝ ↦ 2 - r) R := by
    rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun r : ℝ ↦ r) R,
      cfc_id' ℝ R, cfc_const (2 : ℝ) R, map_ofNat]
  have hHlam_cfc : Hlam = cfc (fun r : ℝ ↦ (2 - r) + lam * r) R := by
    have hlamR : (lam : ℂ) • R = cfc (fun r : ℝ ↦ lam * r) R := by
      rw [show (lam : ℂ) • R = lam • R from Complex.coe_smul lam R,
        cfc_const_mul lam (fun r : ℝ ↦ r) R, cfc_id' ℝ R]
    dsimp only [Hlam]
    rw [h2R, hlamR, ← cfc_add (a := R) (fun r : ℝ ↦ 2 - r) (fun r : ℝ ↦ lam * r)]
  have hRlam0 : 0 ≤ Rlam := by
    refine cfc_nonneg fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    have hden : 0 < max ((2 - r) + lam * r) (min 1 lam) :=
      lt_of_lt_of_le (lt_min zero_lt_one hlam) (le_max_right _ _)
    rw [scaleFn_def]; positivity
  have h2Rlam : (2 : H →L[ℂ] H) - Rlam = cfc (fun r : ℝ ↦ 2 - scaleFn lam r) R := by
    dsimp only [Rlam]
    rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (scaleFn lam) R
      continuous_const.continuousOn (continuous_scaleFn hlam).continuousOn,
      cfc_const (2 : ℝ) R, map_ofNat]
  have hRlam2 : Rlam ≤ 2 := by
    rw [← sub_nonneg, h2Rlam]
    refine cfc_nonneg fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    have hden_eq : max ((2 - r) + lam * r) (min 1 lam) = (2 - r) + lam * r :=
      max_eq_left (scaleDen_ge hlam hr0 hr2)
    have hden_pos : 0 < (2 - r) + lam * r :=
      lt_of_lt_of_le (lt_min zero_lt_one hlam) (scaleDen_ge hlam hr0 hr2)
    rw [scaleFn_def, hden_eq, sub_nonneg, div_le_iff₀ hden_pos]
    nlinarith
  have hHlam_inj : Function.Injective Hlam := by
    have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
    have hge : ((min 1 lam : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤ Hlam := by
      rw [← sub_nonneg, hHlam_cfc,
        show ((min 1 lam : ℝ) : ℂ) • (1 : H →L[ℂ] H) = cfc (fun _ : ℝ ↦ min 1 lam) R by
          rw [cfc_const (min 1 lam) R, Algebra.algebraMap_eq_smul_one, Complex.coe_smul],
        ← cfc_sub (fun r : ℝ ↦ (2 - r) + lam * r) (fun _ : ℝ ↦ min 1 lam) R
          ((continuous_const.sub continuous_id).add
            (continuous_const.mul continuous_id)).continuousOn continuous_const.continuousOn]
      refine cfc_nonneg fun r hr ↦ ?_
      obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
      linarith [scaleDen_ge hlam hr0 hr2]
    intro x y hxy
    have h0 : Hlam (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hinner := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hge))
      |>.re_inner_nonneg_right (x - y)
    simp only [sub_apply, h0, smul_apply, one_apply_eq_self, zero_sub, inner_neg_right,
      inner_smul_right, RCLike.re_to_complex, Complex.neg_re, Complex.re_ofReal_mul] at hinner
    have hre : (⟪x - y, x - y⟫_ℂ).re = ‖x - y‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x - y)).symm
    rw [hre] at hinner
    have hnorm : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hHR : Hlam * Rlam = ((2 * lam : ℝ) : ℂ) • R := by
    dsimp only [Rlam]
    rw [hHlam_cfc, ← cfc_mul (fun r : ℝ ↦ (2 - r) + lam * r) (scaleFn lam) R
        ((continuous_const.sub continuous_id).add
          (continuous_const.mul continuous_id)).continuousOn (continuous_scaleFn hlam).continuousOn,
      show ((2 * lam : ℝ) : ℂ) • R = cfc (fun r : ℝ ↦ (2 * lam) * r) R by
        rw [show ((2 * lam : ℝ) : ℂ) • R = (2 * lam) • R from
              Complex.coe_smul (2 * lam) R,
          cfc_const_mul (2 * lam) (fun r : ℝ ↦ r) R, cfc_id' ℝ R]]
    refine cfc_congr fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    have hden_eq : max ((2 - r) + lam * r) (min 1 lam) = (2 - r) + lam * r :=
      max_eq_left (scaleDen_ge hlam hr0 hr2)
    have hden_pos : 0 < (2 - r) + lam * r :=
      lt_of_lt_of_le (lt_min zero_lt_one hlam) (scaleDen_ge hlam hr0 hr2)
    rw [scaleFn_def, hden_eq, mul_div_cancel₀ _ hden_pos.ne']
  have hH2R : Hlam * ((2 : H →L[ℂ] H) - Rlam) = (2 : ℂ) • ((2 : H →L[ℂ] H) - R) := by
    have hRHS : (2 : ℂ) • ((2 : H →L[ℂ] H) - R) = cfc (fun r : ℝ ↦ 2 * (2 - r)) R := by
      rw [show (2 : ℂ) • ((2 : H →L[ℂ] H) - R) = (2 : ℝ) • ((2 : H →L[ℂ] H) - R) by
            rw [← Complex.coe_smul]; norm_cast,
        h2R, ← cfc_const_mul (2 : ℝ) (fun r : ℝ ↦ 2 - r) R]
    rw [hHlam_cfc, h2Rlam, hRHS,
      ← cfc_mul (fun r : ℝ ↦ (2 - r) + lam * r) (fun r : ℝ ↦ 2 - scaleFn lam r) R
        ((continuous_const.sub continuous_id).add
          (continuous_const.mul continuous_id)).continuousOn
        (continuous_const.sub (continuous_scaleFn hlam)).continuousOn]
    refine cfc_congr fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    have hden_eq : max ((2 - r) + lam * r) (min 1 lam) = (2 - r) + lam * r :=
      max_eq_left (scaleDen_ge hlam hr0 hr2)
    have hden_pos : 0 < (2 - r) + lam * r :=
      lt_of_lt_of_le (lt_min zero_lt_one hlam) (scaleDen_ge hlam hr0 hr2)
    rw [scaleFn_def, hden_eq, mul_sub, mul_div_cancel₀ _ hden_pos.ne']; ring
  have hRlam_inj : Function.Injective Rlam := by
    intro x y hxy
    have h1 : (((2 * lam : ℝ) : ℂ) • R) x = (((2 * lam : ℝ) : ℂ) • R) y := by
      rw [← hHR, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
    simp only [smul_apply] at h1
    exact hRinj (smul_right_injective H
      (Complex.ofReal_ne_zero.mpr (by positivity : (2 * lam : ℝ) ≠ 0)) h1)
  have h2Rlam_inj : Function.Injective ((2 : H →L[ℂ] H) - Rlam) := by
    intro x y hxy
    have h1 : ((2 : ℂ) • ((2 : H →L[ℂ] H) - R)) x =
        ((2 : ℂ) • ((2 : H →L[ℂ] H) - R)) y := by
      rw [← hH2R, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
    simp only [smul_apply] at h1
    exact h2Rinj (smul_right_injective H two_ne_zero h1)
  have hsqrt_id (S : H →L[ℂ] H) (hS0 : 0 ≤ S) (hS2 : S ≤ 2) :
      CFC.sqrt (S * ((2 : H →L[ℂ] H) - S)) =
        cfc (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) S := by
    have hSsa : IsSelfAdjoint S := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).isSelfAdjoint
    have hS2S_eq : S * ((2 : H →L[ℂ] H) - S) = cfc (fun r : ℝ ↦ r * (2 - r)) S := by
      rw [cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ 2 - r) S,
        cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun r : ℝ ↦ r) S,
        cfc_id' ℝ S, cfc_const (2 : ℝ) S, map_ofNat]
    refine CFC.sqrt_unique ?_ (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    rw [← cfc_mul (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) S
        (Real.continuous_sqrt.comp (continuous_id.mul
          (continuous_const.sub continuous_id))).continuousOn
        (Real.continuous_sqrt.comp (continuous_id.mul
          (continuous_const.sub continuous_id))).continuousOn,
      hS2S_eq]
    refine cfc_congr fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hS0 hS2 r hr
    exact Real.mul_self_sqrt (mul_nonneg hr0 (sub_nonneg.mpr hr2))
  have hHsqrt : Hlam * CFC.sqrt (Rlam * ((2 : H →L[ℂ] H) - Rlam)) =
      ((2 * Real.sqrt lam : ℝ) : ℂ) • CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) := by
    rw [hsqrt_id Rlam hRlam0 hRlam2, hsqrt_id R hR0 hR2, hHlam_cfc]
    have hcomp : cfc (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) Rlam =
        cfc (fun r : ℝ ↦ Real.sqrt (scaleFn lam r * (2 - scaleFn lam r))) R := by
      dsimp only [Rlam]
      rw [← cfc_comp' (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) (scaleFn lam) R
        (Real.continuous_sqrt.comp (continuous_id.mul
          (continuous_const.sub continuous_id))).continuousOn
        (continuous_scaleFn hlam).continuousOn]
    rw [hcomp,
      ← cfc_mul (fun r : ℝ ↦ (2 - r) + lam * r)
        (fun r : ℝ ↦ Real.sqrt (scaleFn lam r * (2 - scaleFn lam r))) R
        ((continuous_const.sub continuous_id).add
          (continuous_const.mul continuous_id)).continuousOn
        (Real.continuous_sqrt.comp ((continuous_scaleFn hlam).mul
          (continuous_const.sub (continuous_scaleFn hlam)))).continuousOn,
      show ((2 * Real.sqrt lam : ℝ) : ℂ) • cfc (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) R =
          cfc (fun r : ℝ ↦ (2 * Real.sqrt lam) * Real.sqrt (r * (2 - r))) R by
        rw [show ((2 * Real.sqrt lam : ℝ) : ℂ) •
              cfc (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) R =
              (2 * Real.sqrt lam) • cfc (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) R from
            Complex.coe_smul _ _,
          ← cfc_const_mul (2 * Real.sqrt lam) (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) R
            (Real.continuous_sqrt.comp
              (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn]]
    refine cfc_congr fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    have hden_eq : max ((2 - r) + lam * r) (min 1 lam) = (2 - r) + lam * r :=
      max_eq_left (scaleDen_ge hlam hr0 hr2)
    have hden_pos : 0 < (2 - r) + lam * r :=
      lt_of_lt_of_le (lt_min zero_lt_one hlam) (scaleDen_ge hlam hr0 hr2)
    have hprod : scaleFn lam r * (2 - scaleFn lam r) =
        (4 * lam * (r * (2 - r))) / ((2 - r) + lam * r) ^ 2 := by
      rw [scaleFn_def, hden_eq]; field_simp [hden_pos.ne']; ring
    rw [hprod,
      Real.sqrt_div (mul_nonneg (by positivity) (mul_nonneg hr0 (sub_nonneg.mpr hr2))),
      Real.sqrt_sq hden_pos.le, Real.sqrt_mul (by positivity : 0 ≤ 4 * lam),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_div_cancel₀ _ hden_pos.ne']
  exact ⟨hRlam0, hRlam2, hRlam_inj, h2Rlam_inj, hHlam_inj, hHR, hH2R, hHsqrt⟩

private lemma cfc_diagMatOp {D : Fin 2 × Fin 2 → H →L[ℂ] H}
    (hD0 : ∀ p, 0 ≤ D p) (hD2 : ∀ p, D p ≤ 2)
    (h0 : 0 ≤ diagMatOp D) (h2 : diagMatOp D ≤ 2)
    {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f (diagMatOp D) = diagMatOp (fun p ↦ cfc f (D p)) := by
  have hDsa : ∀ p, IsSelfAdjoint (D p) := fun p ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (hD0 p)).isSelfAdjoint
  have hDiag_sa : IsSelfAdjoint (diagMatOp D) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).isSelfAdjoint
  have hDpow : ∀ k : ℕ, (diagMatOp D) ^ k = diagMatOp (fun p ↦ (D p) ^ k) := by
    intro k
    induction k with
    | zero => simpa using diagMatOp_one.symm
    | succ k ih => rw [pow_succ, ih, diagMatOp_mul]; simp only [pow_succ]
  have hpoly : ∀ P : Polynomial ℝ,
      cfc (fun r : ℝ ↦ P.eval r) (diagMatOp D) =
        diagMatOp (fun p ↦ cfc (fun r : ℝ ↦ P.eval r) (D p)) := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ h₁ h₂
      have heq : (fun r : ℝ ↦ (P₁ + P₂).eval r) = fun r ↦ P₁.eval r + P₂.eval r :=
        funext fun r ↦ Polynomial.eval_add
      rw [heq, cfc_add (a := diagMatOp D) (fun r ↦ P₁.eval r) (fun r ↦ P₂.eval r)
          P₁.continuous.continuousOn P₂.continuous.continuousOn, h₁, h₂, diagMatOp_add]
      congr 1; funext p
      rw [cfc_add (a := D p) (fun r ↦ P₁.eval r) (fun r ↦ P₂.eval r)
        P₁.continuous.continuousOn P₂.continuous.continuousOn]
    · intro n a
      have heq : (fun r : ℝ ↦ (Polynomial.monomial n a).eval r) = fun r ↦ a * r ^ n :=
        funext fun r ↦ Polynomial.eval_monomial
      rw [heq]
      have hpow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
          cfc (fun r : ℝ ↦ a * r ^ n) T = (a : ℂ) • T ^ n := by
        rw [cfc_const_mul a (fun r : ℝ ↦ r ^ n) T (continuous_pow n).continuousOn,
          cfc_pow_id (R := ℝ) T n, Complex.coe_smul]
      have hpowD : cfc (fun r : ℝ ↦ a * r ^ n) (diagMatOp D) = (a : ℂ) • (diagMatOp D) ^ n := by
        rw [cfc_const_mul a (fun r : ℝ ↦ r ^ n) (diagMatOp D) (continuous_pow n).continuousOn,
          cfc_pow_id (R := ℝ) (diagMatOp D) n, Complex.coe_smul]
      rw [hpowD, hDpow n, diagMatOp_smul]
      congr 1; funext p; exact (hpow (D p) (hDsa p)).symm
  suffices hnorm : ∀ ε > 0, ‖cfc f (diagMatOp D) - diagMatOp (fun p ↦ cfc f (D p))‖ ≤ 5 * ε by
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
    by_contra hpos
    push Not at hpos
    linarith [hnorm (‖cfc f (diagMatOp D) - diagMatOp (fun p ↦ cfc f (D p))‖ / 10) (by positivity)]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 2 f hf.continuousOn ε hε
  have h1 : ‖cfc f (diagMatOp D) - cfc (fun r ↦ P.eval r) (diagMatOp D)‖ ≤ ε := by
    rw [← cfc_sub f (fun r ↦ P.eval r) (diagMatOp D) hf.continuousOn P.continuous.continuousOn]
    refine norm_cfc_le hε.le fun r hr ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hP r (spectrum_subset_Icc_two h0 h2 r hr)).le
  have h2p (p : Fin 2 × Fin 2) :
      ‖cfc (fun r ↦ P.eval r) (D p) - cfc f (D p)‖ ≤ ε := by
    rw [← cfc_sub (fun r ↦ P.eval r) f (D p) P.continuous.continuousOn hf.continuousOn]
    refine norm_cfc_le hε.le fun r hr ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hP r (spectrum_subset_Icc_two (hD0 p) (hD2 p) r hr)).le
  have hdiag_norm (E : Fin 2 × Fin 2 → H →L[ℂ] H) :
      ‖diagMatOp E‖ ≤ ∑ p : Fin 2 × Fin 2, ‖E p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
    have hle : ‖diagMatOp E v‖ ≤ ∑ p : Fin 2 × Fin 2, ‖(diagMatOp E v) p‖ := by
      rw [PiLp.norm_eq_of_L2]
      exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    refine hle.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [diagMatOp_apply]
    exact ((E p).le_opNorm (v p)).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v p) (norm_nonneg _))
  have hdiff : diagMatOp (fun p ↦ cfc (fun r ↦ P.eval r) (D p)) -
      diagMatOp (fun p ↦ cfc f (D p)) =
      diagMatOp (fun p ↦ cfc (fun r ↦ P.eval r) (D p) - cfc f (D p)) := by
    ext v p; simp
  calc ‖cfc f (diagMatOp D) - diagMatOp (fun p ↦ cfc f (D p))‖
      = ‖(cfc f (diagMatOp D) - cfc (fun r ↦ P.eval r) (diagMatOp D)) +
          (diagMatOp (fun p ↦ cfc (fun r ↦ P.eval r) (D p)) -
            diagMatOp (fun p ↦ cfc f (D p)))‖ := by rw [hpoly P, sub_add_sub_cancel]
    _ ≤ ‖cfc f (diagMatOp D) - cfc (fun r ↦ P.eval r) (diagMatOp D)‖ +
          ‖diagMatOp (fun p ↦ cfc (fun r ↦ P.eval r) (D p) - cfc f (D p))‖ := by
        rw [← hdiff]; exact norm_add_le _ _
    _ ≤ ε + ∑ p : Fin 2 × Fin 2, ‖cfc (fun r ↦ P.eval r) (D p) - cfc f (D p)‖ :=
        add_le_add h1 (hdiag_norm _)
    _ ≤ ε + ∑ _p : Fin 2 × Fin 2, ε :=
        add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ h2p p)
    _ = 5 * ε := by simp; ring

/-- Block-diagonal factorization of `modUnitary` on `diagMatOp D`. -/
theorem modUnitary_diagMatOp {D : Fin 2 × Fin 2 → H →L[ℂ] H}
    (hD0 : ∀ p, 0 ≤ D p) (hD2 : ∀ p, D p ≤ 2)
    (hDinj : ∀ p, Function.Injective (D p))
    (h2Dinj : ∀ p, Function.Injective ((2 : H →L[ℂ] H) - D p))
    (h0 : 0 ≤ diagMatOp D) (h2 : diagMatOp D ≤ 2)
    (hinj : Function.Injective (diagMatOp D))
    (h2inj : Function.Injective ((2 : AmpH H →L[ℂ] AmpH H) - diagMatOp D))
    (t : ℝ) :
    modUnitary (diagMatOp D) h0 h2 hinj h2inj t =
      diagMatOp (fun p ↦ modUnitary (D p) (hD0 p) (hD2 p) (hDinj p) (h2Dinj p) t) := by
  have hpow (A : Fin 2 × Fin 2 → H →L[ℂ] H) (n : ℕ) :
      (diagMatOp A) ^ n = diagMatOp (fun p ↦ (A p) ^ n) := by
    induction n with
    | zero => simpa using diagMatOp_one.symm
    | succ n ih => rw [pow_succ, ih, diagMatOp_mul]; simp only [pow_succ]
  have hregExp (ε : ℝ) (hε : 0 < ε) :
      regExp (diagMatOp D) ε t = diagMatOp (fun p ↦ regExp (D p) ε t) := by
    rw [regExp_eq_exp, regLog_eq_cfc, cfc_diagMatOp hD0 hD2 h0 h2 (continuous_regLogFn hε)]
    let A : Fin 2 × Fin 2 → H →L[ℂ] H :=
      fun p ↦ ((t : ℂ) * Complex.I) • regLog (D p) ε
    have hsmul : ((t : ℂ) * Complex.I) • diagMatOp (fun p ↦ cfc (regLogFn ε) (D p)) =
        diagMatOp A := by
      rw [diagMatOp_smul]; rfl
    rw [hsmul]
    let L (p : Fin 2 × Fin 2) : (H →L[ℂ] H) →L[ℂ] (AmpH H →L[ℂ] AmpH H) :=
      (ContinuousLinearMap.compL ℂ (AmpH H) H (AmpH H) (ampIncl p)).comp
        ((ContinuousLinearMap.compL ℂ (AmpH H) H H).flip (ampProj p))
    have hterm (p : Fin 2 × Fin 2) :
        HasSum (fun n : ℕ ↦ L p ((n.factorial : ℂ)⁻¹ • (A p) ^ n))
          (L p (NormedSpace.exp (A p))) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (A p)).map
        (L p).toAddMonoidHom (L p).continuous
    have hsum1 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (diagMatOp A) ^ n)
        (diagMatOp (fun p ↦ NormedSpace.exp (A p))) := by
      have h4 := ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))
      convert h4 using 1
      · funext n
        rw [hpow]
        ext v ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [L]
      · ext v ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [L]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (diagMatOp A)).unique hsum1
  ext v p
  have hL : Tendsto (fun n : ℕ ↦ ampProj p (regExp (diagMatOp D) ((n + 1 : ℝ)⁻¹) t v))
      atTop (𝓝 (ampProj p (modUnitary (diagMatOp D) h0 h2 hinj h2inj t v))) :=
    ((ampProj p).continuous.tendsto _).comp
      (tendsto_regExp_modUnitary h0 h2 hinj h2inj t v)
  have hR := tendsto_regExp_modUnitary (hD0 p) (hD2 p) (hDinj p) (h2Dinj p) t (v p)
  have hEq : (fun n : ℕ ↦ ampProj p (regExp (diagMatOp D) ((n + 1 : ℝ)⁻¹) t v)) =
      fun n : ℕ ↦ regExp (D p) ((n + 1 : ℝ)⁻¹) t (v p) := by
    funext n
    rw [hregExp _ (by positivity), ampProj_apply, diagMatOp_apply]
  rw [hEq] at hL
  simpa [ampProj_apply, diagMatOp_apply] using tendsto_nhds_unique hL hR

/-- Square identity `CFC.sqrt (T * (2 - T)) * CFC.sqrt (T * (2 - T)) = T * (2 - T)`
for `0 ≤ T ≤ 2`. -/
theorem sqrt_mul_two_sub_sq {T : H →L[ℂ] H} (hT0 : 0 ≤ T) (hT2 : T ≤ 2) :
    CFC.sqrt (T * ((2 : H →L[ℂ] H) - T)) * CFC.sqrt (T * ((2 : H →L[ℂ] H) - T)) =
      T * ((2 : H →L[ℂ] H) - T) := by
  have hTsa : IsSelfAdjoint T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  refine CFC.sqrt_mul_sqrt_self _ ?_
  have h1 : T * ((2 : H →L[ℂ] H) - T) = cfc (fun r : ℝ ↦ r * (2 - r)) T := by
    rw [cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ 2 - r) T
        continuous_id.continuousOn (continuous_const.sub continuous_id).continuousOn,
      cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun r : ℝ ↦ r) T
        continuous_const.continuousOn continuous_id.continuousOn,
      cfc_id' ℝ T, cfc_const (2 : ℝ) T, map_ofNat]
  rw [h1]
  exact cfc_nonneg fun r hr ↦ by
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hT0 hT2 r hr
    exact mul_nonneg hr0 (sub_nonneg.mpr hr2)

end AmpVNA

end VonNeumannAlgebra

end
