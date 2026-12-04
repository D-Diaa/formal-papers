/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBEScalar

/-!
# The Dynamical Yang--Baxter Equation for the $A_{N-1}^{(1)}$ Elliptic Dynamical $R$-Matrix

This module constructs the three-fold $R$-matrix embeddings (`rBar12`, `rBar13`, `rBar23`,
`rBar12Shifted`, `rBar13Shifted`, `rBar23Shifted`), the braid-form embeddings (`rCheck12`,
`rCheck23Shifted`), and scalar-dressed matrices (`rMatrixDressed`).

Constructing an explicit fiber-wise three-index IRF gauge cocycle intertwining the symmetric
Jimbo--Miwa--Okado braid operators `jmoCheckR ε` ($\varepsilon \in \{1, -1\}$) from
`PaperLib.QuantumGroups.EllipticDynamicalRMatrix.DYBEScalar` with $\check{R}(u, s)$, we
prove the unconditional dynamical Yang--Baxter equation (DYBE) in both additive-difference form
and Konno's three-parameter form for arbitrary $N \in \mathbb{N}$, arbitrary field $K$ (including
characteristic $2$), and arbitrary `IsOddRiemannTheta θ`, together with the equivalent braid-type
DYBE, the scalar-dressed DYBE, unitarity, transpose-negation symmetry, and a concrete non-vacuity
witness on $\mathbb{Q}$ at $N = 3$.

## Main declarations

* `EllipticDynamicalRMatrix.rBar12`, `EllipticDynamicalRMatrix.rBar13`,
  `EllipticDynamicalRMatrix.rBar23`, `EllipticDynamicalRMatrix.rBar12Shifted`,
  `EllipticDynamicalRMatrix.rBar13Shifted`, `EllipticDynamicalRMatrix.rBar23Shifted`:
  three-fold tensor embeddings of $\overline{R}(u, s)$ with dynamical shifts $s + h^{(l)}$.
* `EllipticDynamicalRMatrix.rCheck12`, `EllipticDynamicalRMatrix.rCheck23Shifted`:
  three-fold tensor embeddings of the braid matrix $\check{R}(u, s) = P\,\overline{R}(u, s)$.
* `EllipticDynamicalRMatrix.rMatrixDressed`: scalar-dressed elliptic dynamical $R$-matrix
  $\rho(u)\,\overline{R}(u, s)$.
* `EllipticDynamicalRMatrix.rMatrixBarCheck_dybe_add`,
  `EllipticDynamicalRMatrix.rMatrixBarCheck_dybe`: braid-type dynamical Yang--Baxter equation.
* `EllipticDynamicalRMatrix.rMatrixBar_dybe_add`, `EllipticDynamicalRMatrix.rMatrixBar_dybe`:
  unconditional dynamical Yang--Baxter equation for $\overline{R}(u, s)$.
* `EllipticDynamicalRMatrix.rMatrixDressed_dybe`,
  `EllipticDynamicalRMatrix.rMatrixDressed_unitarity`,
  `EllipticDynamicalRMatrix.rMatrixDressed_transpose`: DYBE, unitarity, and transpose-negation
  symmetry for scalar-dressed $R$-matrices.
* `EllipticDynamicalRMatrix.rMatrixBar_dybe_rat_three_witness`: explicit non-vacuity witness
  for the DYBE over $\mathbb{Q}$ at $N = 3$ in the rational limit $\theta = \mathrm{id}$.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace EllipticDynamicalRMatrix

/-! ### 1. $R$-matrix three-fold tensor embeddings and scalar dressing -/

section RMatrixEmbeddings

variable {K : Type*} [Field K]

/-- Unshifted $(1, 2)$-leg embedding $\overline{R}^{(12)}(u, s)$ on
$K^N \otimes K^N \otimes K^N$. -/
def rBar12 (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed12 (rMatrixBar θ N u s)

/-- Unshifted $(1, 3)$-leg embedding $\overline{R}^{(13)}(u, s)$ on
$K^N \otimes K^N \otimes K^N$. -/
def rBar13 (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed13 (rMatrixBar θ N u s)

/-- Unshifted $(2, 3)$-leg embedding $\overline{R}^{(23)}(u, s)$ on
$K^N \otimes K^N \otimes K^N$. -/
def rBar23 (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed23 (rMatrixBar θ N u s)

/-- Dynamically shifted $(1, 2)$-leg embedding $\overline{R}^{(12)}(u, s + h^{(3)})$ on
$K^N \otimes K^N \otimes K^N$. -/
def rBar12Shifted (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed12Shifted (fun μ ↦ rMatrixBar θ N u (dynShift s μ))

/-- Dynamically shifted $(1, 3)$-leg embedding $\overline{R}^{(13)}(u, s + h^{(2)})$ on
$K^N \otimes K^N \otimes K^N$. -/
def rBar13Shifted (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed13Shifted (fun μ ↦ rMatrixBar θ N u (dynShift s μ))

/-- Dynamically shifted $(2, 3)$-leg embedding $\overline{R}^{(23)}(u, s + h^{(1)})$ on
$K^N \otimes K^N \otimes K^N$. -/
def rBar23Shifted (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed23Shifted (fun μ ↦ rMatrixBar θ N u (dynShift s μ))

/-- Unshifted $(1, 2)$-leg braid embedding $\check{R}^{(12)}(u, s)$ on
$K^N \otimes K^N \otimes K^N$. -/
def rCheck12 (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed12 (rMatrixBarCheck θ N u s)

/-- Dynamically shifted $(2, 3)$-leg braid embedding $\check{R}^{(23)}(u, s + h^{(1)})$ on
$K^N \otimes K^N \otimes K^N$. -/
def rCheck23Shifted (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed23Shifted (fun μ ↦ rMatrixBarCheck θ N u (dynShift s μ))

/-- Scalar-dressed elliptic dynamical $R$-matrix $\rho(u)\,\overline{R}(u, s)$. -/
def rMatrixDressed (ρ : K → K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  ρ u • rMatrixBar θ N u s

theorem rBar12_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar12 θ N u s = embed12 (rMatrixBar θ N u s) := rfl

theorem rBar13_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar13 θ N u s = embed13 (rMatrixBar θ N u s) := rfl

theorem rBar23_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar23 θ N u s = embed23 (rMatrixBar θ N u s) := rfl

theorem rBar12Shifted_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar12Shifted θ N u s = embed12Shifted (fun μ ↦ rMatrixBar θ N u (dynShift s μ)) := rfl

theorem rBar13Shifted_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar13Shifted θ N u s = embed13Shifted (fun μ ↦ rMatrixBar θ N u (dynShift s μ)) := rfl

theorem rBar23Shifted_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar23Shifted θ N u s = embed23Shifted (fun μ ↦ rMatrixBar θ N u (dynShift s μ)) := rfl

theorem rCheck12_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rCheck12 θ N u s = embed12 (rMatrixBarCheck θ N u s) := rfl

theorem rCheck23Shifted_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rCheck23Shifted θ N u s =
      embed23Shifted (fun μ ↦ rMatrixBarCheck θ N u (dynShift s μ)) := rfl

theorem rMatrixDressed_def (ρ : K → K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rMatrixDressed ρ θ N u s = ρ u • rMatrixBar θ N u s := rfl

@[simp, grind =]
theorem rBar12_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rBar12 θ N u s p q =
      if p.2.2 = q.2.2 then rMatrixBar θ N u s (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

@[simp, grind =]
theorem rBar13_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rBar13 θ N u s p q =
      if p.2.1 = q.2.1 then rMatrixBar θ N u s (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

@[simp, grind =]
theorem rBar23_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rBar23 θ N u s p q =
      if p.1 = q.1 then rMatrixBar θ N u s (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := rfl

@[simp, grind =]
theorem rBar12Shifted_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rBar12Shifted θ N u s p q =
      if p.2.2 = q.2.2 then rMatrixBar θ N u (dynShift s p.2.2) (p.1, p.2.1) (q.1, q.2.1)
      else 0 := rfl

@[simp, grind =]
theorem rBar13Shifted_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rBar13Shifted θ N u s p q =
      if p.2.1 = q.2.1 then rMatrixBar θ N u (dynShift s p.2.1) (p.1, p.2.2) (q.1, q.2.2)
      else 0 := rfl

@[simp, grind =]
theorem rBar23Shifted_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rBar23Shifted θ N u s p q =
      if p.1 = q.1 then rMatrixBar θ N u (dynShift s p.1) (p.2.1, p.2.2) (q.2.1, q.2.2)
      else 0 := rfl

@[simp, grind =]
theorem rCheck12_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rCheck12 θ N u s p q =
      if p.2.2 = q.2.2 then rMatrixBarCheck θ N u s (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

@[simp, grind =]
theorem rCheck23Shifted_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N × Fin N) :
    rCheck23Shifted θ N u s p q =
      if p.1 = q.1 then rMatrixBarCheck θ N u (dynShift s p.1) (p.2.1, p.2.2) (q.2.1, q.2.2)
      else 0 := rfl

@[simp, grind =]
theorem rMatrixDressed_apply (ρ : K → K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N) :
    rMatrixDressed ρ θ N u s p q = ρ u * rMatrixBar θ N u s p q := rfl

end RMatrixEmbeddings

/-! ### 2. Three-space permutation algebra relating Konno and braid forms -/

section PermutationAlgebra

variable {K : Type*} [Semiring K]

private theorem perm12_mul_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed12 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (b, a, c) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)]
  · simp [embed12_apply, flipMatrix_apply]
  · intro r _ hr
    have h0 : embed12 (flipMatrix N : Matrix _ _ K) (a, b, c) r = 0 := by
      simp only [embed12_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext rfl (Prod.ext rfl h1.symm))
      · rfl
      · rfl
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem perm23_mul_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed23 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (a, c, b) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)]
  · simp [embed23_apply, flipMatrix_apply]
  · intro r _ hr
    have h0 : embed23 (flipMatrix N : Matrix _ _ K) (a, b, c) r = 0 := by
      simp only [embed23_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext h1.symm (Prod.ext rfl rfl))
      · rfl
      · rfl
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem perm13_mul_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed13 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (c, b, a) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c, b, a)]
  · simp [embed13_apply, flipMatrix_apply]
  · intro r _ hr
    have h0 : embed13 (flipMatrix N : Matrix _ _ K) (a, b, c) r = 0 := by
      simp only [embed13_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext rfl (Prod.ext h1.symm rfl))
      · rfl
      · rfl
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_perm12_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (p : Fin N × Fin N × Fin N) (a b c : Fin N) :
    (M * embed12 (flipMatrix N : Matrix _ _ K)) p (a, b, c) = M p (b, a, c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)]
  · simp [embed12_apply, flipMatrix_apply]
  · intro r _ hr
    have h0 : embed12 (flipMatrix N : Matrix _ _ K) r (a, b, c) = 0 := by
      simp only [embed12_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext rfl (Prod.ext rfl h1))
      · rfl
      · rfl
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_perm23_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (p : Fin N × Fin N × Fin N) (a b c : Fin N) :
    (M * embed23 (flipMatrix N : Matrix _ _ K)) p (a, b, c) = M p (a, c, b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)]
  · simp [embed23_apply, flipMatrix_apply]
  · intro r _ hr
    have h0 : embed23 (flipMatrix N : Matrix _ _ K) r (a, b, c) = 0 := by
      simp only [embed23_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext h1 (Prod.ext rfl rfl))
      · rfl
      · rfl
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem perm13_mul_self (N : ℕ) :
    embed13 (flipMatrix N : Matrix _ _ K) * embed13 (flipMatrix N : Matrix _ _ K) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [perm13_mul_apply, embed13_apply, flipMatrix_apply, Matrix.one_apply]
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : a = d ∧ b = e ∧ c = f
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact (h ⟨h2.2, h1, h2.1⟩).elim
    · rfl
    · rfl

private theorem perm13_eq_perm23_mul_perm12_mul_perm23 (N : ℕ) :
    embed13 (flipMatrix N : Matrix _ _ K) =
      embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed23 (flipMatrix N) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, embed23_apply, embed13_apply,
    flipMatrix_apply, flipMatrix_apply]
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hb : b = e <;> by_cases ha : a = f <;> by_cases hc : c = d <;> simp [hb, ha, hc]

private theorem perm13_eq_perm12_mul_perm23_mul_perm12 (N : ℕ) :
    embed13 (flipMatrix N : Matrix _ _ K) =
      embed12 (flipMatrix N) * embed23 (flipMatrix N) * embed12 (flipMatrix N) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, embed12_apply, embed13_apply,
    flipMatrix_apply, flipMatrix_apply]
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hb : b = e <;> by_cases ha : a = f <;> by_cases hc : c = d <;> simp [hb, ha, hc]

/-- Left multiplication by $P^{(13)}$ transforms the left-hand side of Konno's DYBE into the
left-hand side of the braid-type DYBE. -/
private theorem perm13_mul_lhs_eq_braid {N : ℕ}
    (F12 F23 : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (M13 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 (flipMatrix N) * (embed12Shifted F12 * embed13 M13 * embed23Shifted F23) =
      embed23Shifted (fun μ ↦ flipMatrix N * F12 μ) * embed12 (flipMatrix N * M13) *
        embed23Shifted (fun μ ↦ flipMatrix N * F23 μ) := by
  have h1 : embed12 (flipMatrix N) * embed23 (flipMatrix N) * embed12Shifted F12 =
      embed23Shifted F12 * (embed12 (flipMatrix N) * embed23 (flipMatrix N)) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, ← Matrix.mul_assoc,
      mul_perm23_apply, mul_perm12_apply]
    simp [embed12Shifted_apply, embed23Shifted_apply]
  have h2 : embed12 (flipMatrix N) * embed23 (flipMatrix N) * embed13 M13 =
      embed12 (flipMatrix N * M13) * embed23 (flipMatrix N) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, mul_perm23_apply]
    simp [embed13_apply, embed12_apply]
  have h3 : ∀ F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed23 (flipMatrix N) * embed23Shifted F =
        embed23Shifted (fun μ ↦ flipMatrix N * F μ) := fun F ↦ by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [perm23_mul_apply]
    simp [embed23Shifted_apply]
  calc
    embed13 (flipMatrix N) * (embed12Shifted F12 * embed13 M13 * embed23Shifted F23)
      = embed23 (flipMatrix N) * ((embed12 (flipMatrix N) * embed23 (flipMatrix N)) *
          embed12Shifted F12) * embed13 M13 * embed23Shifted F23 := by
        rw [perm13_eq_perm23_mul_perm12_mul_perm23]
        simp only [Matrix.mul_assoc]
    _ = (embed23 (flipMatrix N) * embed23Shifted F12) *
          ((embed12 (flipMatrix N) * embed23 (flipMatrix N)) * embed13 M13) *
          embed23Shifted F23 := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = embed23Shifted (fun μ ↦ flipMatrix N * F12 μ) * embed12 (flipMatrix N * M13) *
          (embed23 (flipMatrix N) * embed23Shifted F23) := by
        rw [h2, h3 F12]; simp only [Matrix.mul_assoc]
    _ = embed23Shifted (fun μ ↦ flipMatrix N * F12 μ) * embed12 (flipMatrix N * M13) *
          embed23Shifted (fun μ ↦ flipMatrix N * F23 μ) := by
        rw [h3 F23]

/-- Left multiplication by $P^{(13)}$ transforms the right-hand side of Konno's DYBE into the
right-hand side of the braid-type DYBE. -/
private theorem perm13_mul_rhs_eq_braid {N : ℕ}
    (M23 M12 : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (F13 : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 (flipMatrix N) * (embed23 M23 * embed13Shifted F13 * embed12 M12) =
      embed12 (flipMatrix N * M23) * embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) *
        embed12 (flipMatrix N * M12) := by
  have h1 : embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed23 M23 =
      embed12 M23 * (embed23 (flipMatrix N) * embed12 (flipMatrix N)) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, ← Matrix.mul_assoc,
      mul_perm12_apply, mul_perm23_apply]
    simp [embed23_apply, embed12_apply]
  have h2 : embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed13Shifted F13 =
      embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) * embed12 (flipMatrix N) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, mul_perm12_apply]
    simp [embed13Shifted_apply, embed23Shifted_apply]
  have h3 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed12 (flipMatrix N) * embed12 M = embed12 (flipMatrix N * M) := fun M ↦ by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [perm12_mul_apply]
    simp [embed12_apply]
  calc
    embed13 (flipMatrix N) * (embed23 M23 * embed13Shifted F13 * embed12 M12)
      = embed12 (flipMatrix N) * ((embed23 (flipMatrix N) * embed12 (flipMatrix N)) *
          embed23 M23) * embed13Shifted F13 * embed12 M12 := by
        rw [perm13_eq_perm12_mul_perm23_mul_perm12]
        simp only [Matrix.mul_assoc]
    _ = (embed12 (flipMatrix N) * embed12 M23) *
          ((embed23 (flipMatrix N) * embed12 (flipMatrix N)) * embed13Shifted F13) *
          embed12 M12 := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = embed12 (flipMatrix N * M23) * embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) *
          (embed12 (flipMatrix N) * embed12 M12) := by
        rw [h2, h3 M23]; simp only [Matrix.mul_assoc]
    _ = embed12 (flipMatrix N * M23) * embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) *
          embed12 (flipMatrix N * M12) := by
        rw [h3 M12]

end PermutationAlgebra

/-! ### 3. Fiber-wise IRF gauge cocycle relating `jmoCheckR ε` to `rMatrixBarCheck` -/

section GaugeCocycle

variable {K : Type*} [Field K]

/-- Elementary two-index gauge factor $E_\varepsilon(s)_{a, b}$ equal to
$\theta(s_b - s_a - \varepsilon) / \theta(s_b - s_a)$ when $b < a$ and $1$ when $a \le b$. -/
private def gaugeEntry (ε : K) (θ : K → K) {N : ℕ} (s : Fin N → K) (a b : Fin N) : K :=
  if b < a then θ (s b - s a - ε) / θ (s b - s a) else 1

/-- Three-index diagonal gauge cocycle $G_\varepsilon(s)_{a, b, c}$ intertwining the symmetric
JMO braid operators with Konno's braid operators on every multiset fiber. -/
private def gauge3 (ε : K) (θ : K → K) {N : ℕ} (s : Fin N → K)
    (p : Fin N × Fin N × Fin N) : K :=
  gaugeEntry ε θ s p.1 p.2.1 *
    gaugeEntry ε θ (dynShift s p.1) p.2.1 p.2.2 *
    gaugeEntry ε θ (if p.2.1 < p.1 then dynShift s p.2.1 else s) p.1 p.2.2

private theorem gaugeEntry_eq_of_le (ε : K) (θ : K → K) {N : ℕ} (s : Fin N → K)
    {a b : Fin N} (h : a ≤ b) : gaugeEntry ε θ s a b = 1 := by
  simp [gaugeEntry, not_lt.mpr h]

private theorem gaugeEntry_dynShift_of_ne (ε : K) (θ : K → K) {N : ℕ} (s : Fin N → K)
    {μ a b : Fin N} (ha : a ≠ μ) (hb : b ≠ μ) :
    gaugeEntry ε θ (dynShift s μ) a b = gaugeEntry ε θ s a b := by
  simp only [gaugeEntry, dynShift_sub_of_ne s hb ha]

/-- Exact $(1, 2)$-cocycle property of `gauge3`. -/
private theorem gauge3_swap12 (ε : K) (θ : K → K) {N : ℕ} (s : Fin N → K)
    (a b c : Fin N) :
    gauge3 ε θ s (a, b, c) * gaugeEntry ε θ s b a =
      gauge3 ε θ s (b, a, c) * gaugeEntry ε θ s a b := by
  simp only [gauge3]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hn : ¬ b < a := not_lt_of_gt hab
    simp only [hab, hn, ↓reduceIte]
    have hEq : gaugeEntry ε θ (dynShift s b) a c = gaugeEntry ε θ s a c := by
      by_cases hca : c < a
      · exact gaugeEntry_dynShift_of_ne ε θ s (ne_of_lt hab) (ne_of_lt (hca.trans hab))
      · simp [gaugeEntry, hca]
    rw [hEq]; ring
  · ring
  · have hn : ¬ a < b := not_lt_of_gt hba
    simp only [hba, hn, ↓reduceIte]
    have hEq : gaugeEntry ε θ (dynShift s a) b c = gaugeEntry ε θ s b c := by
      by_cases hcb : c < b
      · exact gaugeEntry_dynShift_of_ne ε θ s (ne_of_lt hba) (ne_of_lt (hcb.trans hba))
      · simp [gaugeEntry, hcb]
    rw [hEq]; ring

/-- Exact $(2, 3)$-cocycle property of `gauge3`. -/
private theorem gauge3_swap23 (ε : K) (θ : K → K) {N : ℕ} (s : Fin N → K)
    (a b c : Fin N) :
    gauge3 ε θ s (a, b, c) * gaugeEntry ε θ (dynShift s a) c b =
      gauge3 ε θ s (a, c, b) * gaugeEntry ε θ (dynShift s a) b c := by
  simp only [gauge3]
  suffices h : gaugeEntry ε θ s a b * gaugeEntry ε θ (if b < a then dynShift s b else s) a c =
      gaugeEntry ε θ s a c * gaugeEntry ε θ (if c < a then dynShift s c else s) a b by
    linear_combination gaugeEntry ε θ (dynShift s a) b c *
      gaugeEntry ε θ (dynShift s a) c b * h
  rcases lt_trichotomy b c with hbc | rfl | hcb
  · by_cases hba : b < a
    · by_cases hca : c < a
      · simp only [hba, hca, ↓reduceIte]
        rw [gaugeEntry_dynShift_of_ne ε θ s (ne_of_gt hba) (ne_of_gt hbc),
          gaugeEntry_dynShift_of_ne ε θ s (ne_of_gt hca) (ne_of_lt hbc), mul_comm]
      · simp only [hba, hca, ↓reduceIte, gaugeEntry_eq_of_le _ _ _ (not_lt.mp hca),
          mul_one, one_mul]
    · have hca : ¬ c < a := fun h ↦ hba (hbc.trans h)
      simp only [hba, hca, ↓reduceIte, gaugeEntry_eq_of_le _ _ _ (not_lt.mp hba),
        gaugeEntry_eq_of_le _ _ _ (not_lt.mp hca), mul_one]
  · rfl
  · by_cases hca : c < a
    · by_cases hba : b < a
      · simp only [hba, hca, ↓reduceIte]
        rw [gaugeEntry_dynShift_of_ne ε θ s (ne_of_gt hba) (ne_of_lt hcb),
          gaugeEntry_dynShift_of_ne ε θ s (ne_of_gt hca) (ne_of_gt hcb), mul_comm]
      · simp only [hba, hca, ↓reduceIte, gaugeEntry_eq_of_le _ _ _ (not_lt.mp hba),
          mul_one, one_mul]
    · have hba : ¬ b < a := fun h ↦ hca (hcb.trans h)
      simp only [hba, hca, ↓reduceIte, gaugeEntry_eq_of_le _ _ _ (not_lt.mp hba),
        gaugeEntry_eq_of_le _ _ _ (not_lt.mp hca), mul_one]

/-- Entrywise gauge relation between `jmoCheckR ε` and `rMatrixBarCheck`. -/
private theorem rMatrixBarCheck_eq_gauge_jmoCheckR {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {ε u : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    {p q : Fin N × Fin N}
    (hp : gaugeEntry ε θ s p.1 p.2 ≠ 0) (hq : gaugeEntry ε θ s q.1 q.2 ≠ 0) :
    rMatrixBarCheck θ N u s p q =
      gaugeEntry ε θ s p.1 p.2 * jmoCheckR ε θ N u s p q * (gaugeEntry ε θ s q.1 q.2)⁻¹ := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    rw [mul_comm (gaugeEntry ε θ s a b), mul_assoc, mul_inv_cancel₀ hp, mul_one,
      rMatrixBarCheck_apply, Prod.swap_prod_mk]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [rMatrixBar_apply_swap_gt _ _ _ _ hab, jmoCheckR_apply_diag _ _ _ _ _ (ne_of_lt hab)]
      simp only [rCoeffCBar_def, jmoC_def]
      have e1 : s b - s a = -(s a - s b) := by ring
      have e2 : -(s a - s b) + u = -(s a - s b - u) := by ring
      rw [e1, e2, hθ.neg, hθ.neg]; ring
    · simp
    · rw [rMatrixBar_apply_swap_lt _ _ _ _ hba, jmoCheckR_apply_diag _ _ _ _ _ (ne_of_gt hba)]
      simp only [rCoeffC_def, jmoC_def]; ring
  · by_cases hsw : (a, b) = (c, d).swap
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      rw [rMatrixBarCheck_apply, Prod.swap_prod_mk]
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [rMatrixBar_apply_diag_gt _ _ _ _ hab, jmoCheckR_apply_swap _ _ _ _ _ (ne_of_lt hab),
          gaugeEntry_eq_of_le _ _ _ (le_of_lt hab), one_mul]
        simp only [gaugeEntry, hab, ↓reduceIte, rCoeffBBar_def, jmoB_def] at hq ⊢
        have hnum : θ (s a - s b - ε) ≠ 0 := fun h0 ↦ hq (by simp [h0])
        have hden : θ (s a - s b) ≠ 0 := fun h0 ↦ hq (by simp [h0])
        have e1 : s b - s a = -(s a - s b) := by ring
        have e2 : -(s a - s b) + ε = -(s a - s b - ε) := by ring
        rw [e1, e2, hθ.neg, hθ.neg]
        field_simp [hnum, hden]
      · exact (hdiag rfl).elim
      · rw [rMatrixBar_apply_diag_lt _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ (ne_of_gt hba),
          gaugeEntry_eq_of_le _ _ _ (le_of_lt hba), inv_one, mul_one]
        simp only [gaugeEntry, hba, ↓reduceIte, rCoeffB_def, jmoB_def]
        rcases hε with rfl | rfl
        · ring
        · have e1 : s b - s a - -1 = s b - s a + 1 := by ring
          have e2 : s b - s a + -1 = s b - s a - 1 := by ring
          rw [e1, e2]; ring
    · rw [rMatrixBarCheck_apply,
        rMatrixBar_apply_eq_zero _ _ _ _ (fun h ↦ hsw (by rw [← Prod.swap_swap (a, b), h]))
          (fun h ↦ hdiag (Prod.swap_injective h)),
        jmoCheckR_apply_eq_zero _ _ _ _ _ hdiag hsw, mul_zero, zero_mul]

/-- Entrywise gauge relation for $(1, 2)$-leg braid matrices. -/
private theorem rCheck12_eq_gauge_jmo {θ : K → K} [IsOddRiemannTheta θ]
    {N : ℕ} {ε u : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    {p q : Fin N × Fin N × Fin N}
    (hp : gauge3 ε θ s p ≠ 0) (hq : gauge3 ε θ s q ≠ 0) :
    rCheck12 θ N u s p q =
      gauge3 ε θ s p * embed12 (jmoCheckR ε θ N u s) p q * (gauge3 ε θ s q)⁻¹ := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩
  simp only [rCheck12_apply, embed12_apply]
  by_cases hcf : c = f
  · subst hcf
    simp only [↓reduceIte]
    have hp1 : gaugeEntry ε θ s a b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have hq1 : gaugeEntry ε θ s d e ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hq)
    rw [rMatrixBarCheck_eq_gauge_jmoCheckR hε hp1 hq1]
    by_cases hdiag : (a, b) = (d, e)
    · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
      field_simp [hp, hp1]
    · by_cases hsw : (a, b) = (e, d)
      · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
        have hcoc := gauge3_swap12 ε θ s a b c
        field_simp [hp, hq, hp1, hq1]
        linear_combination -jmoCheckR ε θ N u s (a, b) (b, a) * hcoc
      · rw [jmoCheckR_apply_eq_zero _ _ _ _ _ hdiag hsw]; ring
  · simp [hcf]

/-- Entrywise gauge relation for shifted $(2, 3)$-leg braid matrices. -/
private theorem rCheck23Shifted_eq_gauge_jmo {θ : K → K} [IsOddRiemannTheta θ]
    {N : ℕ} {ε u : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    {p q : Fin N × Fin N × Fin N}
    (hp : gauge3 ε θ s p ≠ 0) (hq : gauge3 ε θ s q ≠ 0) :
    rCheck23Shifted θ N u s p q =
      gauge3 ε θ s p * embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) p q *
        (gauge3 ε θ s q)⁻¹ := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩
  simp only [rCheck23Shifted_apply, embed23Shifted_apply]
  by_cases had : a = d
  · subst had
    simp only [↓reduceIte]
    have hp2 : gaugeEntry ε θ (dynShift s a) b c ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have hq2 : gaugeEntry ε θ (dynShift s a) e f ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hq)
    rw [rMatrixBarCheck_eq_gauge_jmoCheckR hε hp2 hq2]
    by_cases hdiag : (b, c) = (e, f)
    · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
      field_simp [hp, hp2]
    · by_cases hsw : (b, c) = (f, e)
      · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
        have hcoc := gauge3_swap23 ε θ s a b c
        field_simp [hp, hq, hp2, hq2]
        linear_combination -jmoCheckR ε θ N u (dynShift s a) (b, c) (c, b) * hcoc
      · rw [jmoCheckR_apply_eq_zero _ _ _ _ _ hdiag hsw]; ring
  · simp [had]

/-- Triple matrix product respects fiber-wise diagonal gauge conjugation on multiset-preserving
operators. -/
private theorem triple_mul_fiber_conj {N : ℕ}
    {A B C A' B' C' : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K}
    (hA : ∀ p q, A p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    (hB : ∀ p q, B p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    (hA' : ∀ p q, A' p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    (hB' : ∀ p q, B' p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    (g : Fin N × Fin N × Fin N → K) (p0 q0 : Fin N × Fin N × Fin N)
    (hfib : tripleMultiset p0 = tripleMultiset q0)
    (hg : ∀ r, tripleMultiset r = tripleMultiset p0 → g r ≠ 0)
    (hcA : ∀ p q, tripleMultiset p = tripleMultiset p0 → tripleMultiset q = tripleMultiset p0 →
      A' p q = g p * A p q * (g q)⁻¹)
    (hcB : ∀ p q, tripleMultiset p = tripleMultiset p0 → tripleMultiset q = tripleMultiset p0 →
      B' p q = g p * B p q * (g q)⁻¹)
    (hcC : ∀ p q, tripleMultiset p = tripleMultiset p0 → tripleMultiset q = tripleMultiset p0 →
      C' p q = g p * C p q * (g q)⁻¹) :
    (A' * B' * C') p0 q0 = g p0 * (A * B * C) p0 q0 * (g q0)⁻¹ := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r2 _ ↦ Finset.sum_congr rfl fun r1 _ ↦ ?_
  by_cases hr1 : tripleMultiset r1 = tripleMultiset p0
  · by_cases hr2 : tripleMultiset r2 = tripleMultiset p0
    · rw [hcA p0 r1 rfl hr1, hcB r1 r2 hr1 hr2, hcC r2 q0 hr2 hfib.symm]
      have h1 := hg r1 hr1
      have h2 := hg r2 hr2
      field_simp [h1, h2]
    · have hB0 : B r1 r2 = 0 := by_contra fun h ↦ hr2 ((hB r1 r2 h).symm.trans hr1)
      have hB'0 : B' r1 r2 = 0 := by_contra fun h ↦ hr2 ((hB' r1 r2 h).symm.trans hr1)
      simp [hB0, hB'0]
  · have hA0 : A p0 r1 = 0 := by_contra fun h ↦ hr1 (hA p0 r1 h).symm
    have hA'0 : A' p0 r1 = 0 := by_contra fun h ↦ hr1 (hA' p0 r1 h).symm
    simp [hA0, hA'0]

/-- Nonvanishing of `gauge3` on every multiset fiber for an appropriate choice of
$\varepsilon \in \{1, -1\}$. -/
private theorem exists_eps_gauge3_ne_zero {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {s : Fin N → K}
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0)
    (p0 : Fin N × Fin N × Fin N) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      ∀ r, tripleMultiset r = tripleMultiset p0 → gauge3 ε θ s r ≠ 0 := by
  have hs_sub : ∀ a b : Fin N, a ≠ b → θ (s a - s b - 1) ≠ 0 := fun a b hab ↦ by
    have e : s a - s b - 1 = -(s b - s a + 1) := by ring
    rw [e, hθ.neg]
    exact neg_ne_zero.mpr (hs_shift b a hab.symm)
  by_cases hxyy : ∃ x y : Fin N, x < y ∧ tripleMultiset p0 = tripleMultiset (x, y, y)
  · rcases hxyy with ⟨x, y, hxy, hmp⟩
    refine ⟨-1, Or.inr rfl, fun ⟨a, b, c⟩ hr ↦ ?_⟩
    have hne : x ≠ y := ne_of_lt hxy
    have hnot : ¬ y < x := not_lt_of_gt hxy
    have hfib : tripleMultiset (y, y, x) = tripleMultiset (a, b, c) :=
      ((tripleMultiset_swap23 y y x).trans (tripleMultiset_swap12 y x y)).trans
        (hmp.symm.trans hr.symm)
    rcases tripleMultiset_eq_two hne.symm hfib with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [ha, hb, hc]
      simp only [gauge3, gaugeEntry, hxy, lt_irrefl, ↓reduceIte, one_mul,
        dynShift_sub_right s hne, sub_neg_eq_add, sub_add_cancel]
      exact mul_ne_zero (div_ne_zero (hs x y hne) (hs_sub x y hne))
        (div_ne_zero (hs_shift x y hne) (hs x y hne))
    · rw [ha, hb, hc]
      simp only [gauge3, gaugeEntry, hxy, hnot, lt_irrefl, ↓reduceIte, mul_one, sub_neg_eq_add]
      exact div_ne_zero (hs_shift x y hne) (hs x y hne)
    · rw [ha, hb, hc]
      simp [gauge3, gaugeEntry, hnot]
  · refine ⟨1, Or.inl rfl, fun ⟨a, b, c⟩ hr ↦ ?_⟩
    simp only [gauge3]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · simp only [gaugeEntry]
      split_ifs with hba
      · exact div_ne_zero (hs_sub b a (ne_of_lt hba)) (hs b a (ne_of_lt hba))
      · exact one_ne_zero
    · simp only [gaugeEntry]
      split_ifs with hcb
      · by_cases hab : a = b
        · exfalso
          subst hab
          exact hxyy ⟨c, a, hcb,
            hr.symm.trans ((tripleMultiset_swap23 a a c).trans (tripleMultiset_swap12 a c a))⟩
        · by_cases hac : a = c
          · subst hac
            rw [dynShift_sub_left s (ne_of_lt hcb), add_sub_cancel_right]
            exact div_ne_zero (hs a b (ne_of_lt hcb)) (hs_shift a b (ne_of_lt hcb))
          · rw [dynShift_sub_of_ne s (Ne.symm hac) (Ne.symm hab)]
            exact div_ne_zero (hs_sub c b (ne_of_lt hcb)) (hs c b (ne_of_lt hcb))
      · exact one_ne_zero
    · simp only [gaugeEntry]
      split_ifs with hca hba
      · by_cases hbc : b = c
        · subst hbc
          rw [dynShift_sub_left s (ne_of_lt hca), add_sub_cancel_right]
          exact div_ne_zero (hs b a (ne_of_lt hca)) (hs_shift b a (ne_of_lt hca))
        · rw [dynShift_sub_of_ne s (Ne.symm hbc) (ne_of_gt hba)]
          exact div_ne_zero (hs_sub c a (ne_of_lt hca)) (hs c a (ne_of_lt hca))
      · exact div_ne_zero (hs_sub c a (ne_of_lt hca)) (hs c a (ne_of_lt hca))
      · exact one_ne_zero

end GaugeCocycle

/-! ### 4. Unconditional Dynamical Yang--Baxter Equations and Corollaries -/

section MainTheorems

variable {K : Type*} [Field K]

section OddDYBE

variable {θ : K → K} [IsOddRiemannTheta θ]

/-- Braid-type dynamical Yang--Baxter equation in additive-difference form for
$\check{R}(u, s) = P\,\overline{R}(u, s)$:
$\check{R}^{(23)}(u, s + h^{(1)})\,\check{R}^{(12)}(u + v, s)\,\check{R}^{(23)}(v, s + h^{(1)})
= \check{R}^{(12)}(v, s)\,\check{R}^{(23)}(u + v, s + h^{(1)})\,\check{R}^{(12)}(u, s)$. -/
theorem rMatrixBarCheck_dybe_add {N : ℕ} {u v : K} {s : Fin N → K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0) :
    rCheck23Shifted θ N u s * rCheck12 θ N (u + v) s * rCheck23Shifted θ N v s =
      rCheck12 θ N v s * rCheck23Shifted θ N (u + v) s * rCheck12 θ N u s := by
  have hCheckIce : ∀ (w : K) (s' : Fin N → K) (p q : Fin N × Fin N),
      p ≠ q → p ≠ q.swap → rMatrixBarCheck θ N w s' p q = 0 := fun w s' p q h1 h2 ↦ by
    rw [rMatrixBarCheck_apply]
    exact rMatrixBar_apply_eq_zero _ _ _ _ (fun h ↦ h2 (by rw [← Prod.swap_swap p, h]))
      (fun h ↦ h1 (Prod.swap_injective h))
  ext p0 q0
  by_cases hfib : tripleMultiset p0 = tripleMultiset q0
  · rcases exists_eps_gauge3_ne_zero (θ := θ) hs hs_shift p0 with ⟨ε, hε, hg⟩
    have hjmo := jmoCheckR_braid_dybe (θ := θ) (N := N) hε hu hv huv hs hs_shift
    have hL := triple_mul_fiber_conj
      (A := embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)))
      (B := embed12 (jmoCheckR ε θ N (u + v) s))
      (C := embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ)))
      (A' := rCheck23Shifted θ N u s) (B' := rCheck12 θ N (u + v) s)
      (C' := rCheck23Shifted θ N v s)
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun _ _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun μ _ _ ↦ hCheckIce u (dynShift s μ) _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ hCheckIce (u + v) s _ _) h)
      (gauge3 ε θ s) p0 q0 hfib hg
      (fun p q hp hq ↦ rCheck23Shifted_eq_gauge_jmo hε (hg p hp) (hg q hq))
      (fun p q hp hq ↦ rCheck12_eq_gauge_jmo hε (hg p hp) (hg q hq))
      (fun p q hp hq ↦ rCheck23Shifted_eq_gauge_jmo hε (hg p hp) (hg q hq))
    have hR := triple_mul_fiber_conj
      (A := embed12 (jmoCheckR ε θ N v s))
      (B := embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)))
      (C := embed12 (jmoCheckR ε θ N u s))
      (A' := rCheck12 θ N v s) (B' := rCheck23Shifted θ N (u + v) s)
      (C' := rCheck12 θ N u s)
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun _ _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ hCheckIce v s _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun μ _ _ ↦ hCheckIce (u + v) (dynShift s μ) _ _) h)
      (gauge3 ε θ s) p0 q0 hfib hg
      (fun p q hp hq ↦ rCheck12_eq_gauge_jmo hε (hg p hp) (hg q hq))
      (fun p q hp hq ↦ rCheck23Shifted_eq_gauge_jmo hε (hg p hp) (hg q hq))
      (fun p q hp hq ↦ rCheck12_eq_gauge_jmo hε (hg p hp) (hg q hq))
    rw [hL, hR, hjmo]
  · rw [triple_mul_eq_zero_of_ne_multiset
        (rCheck23Shifted θ N u s) (rCheck12 θ N (u + v) s) (rCheck23Shifted θ N v s)
        (fun _ _ h ↦ multiset_eq_of_ice23 (fun μ _ _ ↦ hCheckIce u (dynShift s μ) _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ hCheckIce (u + v) s _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice23 (fun μ _ _ ↦ hCheckIce v (dynShift s μ) _ _) h) hfib,
      triple_mul_eq_zero_of_ne_multiset
        (rCheck12 θ N v s) (rCheck23Shifted θ N (u + v) s) (rCheck12 θ N u s)
        (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ hCheckIce v s _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice23 (fun μ _ _ ↦ hCheckIce (u + v) (dynShift s μ) _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ hCheckIce u s _ _) h) hfib]

/-- Braid-type dynamical Yang--Baxter equation in three-parameter form:
$\check{R}^{(23)}(u_1 - u_2, s + h^{(1)})\,\check{R}^{(12)}(u_1 - u_3, s)\,
\check{R}^{(23)}(u_2 - u_3, s + h^{(1)}) =
\check{R}^{(12)}(u_2 - u_3, s)\,\check{R}^{(23)}(u_1 - u_3, s + h^{(1)})\,
\check{R}^{(12)}(u_1 - u_2, s)$. -/
theorem rMatrixBarCheck_dybe {N : ℕ} {u₁ u₂ u₃ : K} {s : Fin N → K}
    (hu12 : θ (u₁ - u₂ + 1) ≠ 0) (hu13 : θ (u₁ - u₃ + 1) ≠ 0) (hu23 : θ (u₂ - u₃ + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0) :
    rCheck23Shifted θ N (u₁ - u₂) s * rCheck12 θ N (u₁ - u₃) s *
        rCheck23Shifted θ N (u₂ - u₃) s =
      rCheck12 θ N (u₂ - u₃) s * rCheck23Shifted θ N (u₁ - u₃) s *
        rCheck12 θ N (u₁ - u₂) s := by
  have heq : (u₁ - u₂) + (u₂ - u₃) = u₁ - u₃ := by ring
  rw [← heq]
  exact rMatrixBarCheck_dybe_add hu12 hu23 (by rwa [heq]) hs hs_shift

/-- Unconditional dynamical Yang--Baxter equation in additive-difference form for
$\overline{R}(u, s)$:
$\overline{R}^{(12)}(u, s + h^{(3)})\,\overline{R}^{(13)}(u + v, s)\,
\overline{R}^{(23)}(v, s + h^{(1)}) =
\overline{R}^{(23)}(v, s)\,\overline{R}^{(13)}(u + v, s + h^{(2)})\,
\overline{R}^{(12)}(u, s)$. -/
theorem rMatrixBar_dybe_add {N : ℕ} {u v : K} {s : Fin N → K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0) :
    rBar12Shifted θ N u s * rBar13 θ N (u + v) s * rBar23Shifted θ N v s =
      rBar23 θ N v s * rBar13Shifted θ N (u + v) s * rBar12 θ N u s := by
  have hbraid := rMatrixBarCheck_dybe_add (θ := θ) (N := N) hu hv huv hs hs_shift
  have hL := perm13_mul_lhs_eq_braid
    (fun μ ↦ rMatrixBar θ N u (dynShift s μ))
    (fun μ ↦ rMatrixBar θ N v (dynShift s μ))
    (rMatrixBar θ N (u + v) s)
  have hR := perm13_mul_rhs_eq_braid
    (rMatrixBar θ N v s)
    (rMatrixBar θ N u s)
    (fun μ ↦ rMatrixBar θ N (u + v) (dynShift s μ))
  have hmul : embed13 (flipMatrix N : Matrix _ _ K) *
        (rBar12Shifted θ N u s * rBar13 θ N (u + v) s * rBar23Shifted θ N v s) =
      embed13 (flipMatrix N : Matrix _ _ K) *
        (rBar23 θ N v s * rBar13Shifted θ N (u + v) s * rBar12 θ N u s) := by
    rw [rBar12Shifted_def, rBar13_def, rBar23Shifted_def, rBar23_def, rBar13Shifted_def,
      rBar12_def, hL, hR]
    exact hbraid
  calc
    rBar12Shifted θ N u s * rBar13 θ N (u + v) s * rBar23Shifted θ N v s
      = embed13 (flipMatrix N) * (embed13 (flipMatrix N) *
          (rBar12Shifted θ N u s * rBar13 θ N (u + v) s * rBar23Shifted θ N v s)) := by
        rw [← Matrix.mul_assoc, perm13_mul_self, Matrix.one_mul]
    _ = embed13 (flipMatrix N) * (embed13 (flipMatrix N) *
          (rBar23 θ N v s * rBar13Shifted θ N (u + v) s * rBar12 θ N u s)) := by
        rw [hmul]
    _ = rBar23 θ N v s * rBar13Shifted θ N (u + v) s * rBar12 θ N u s := by
        rw [← Matrix.mul_assoc, perm13_mul_self, Matrix.one_mul]

/-- Unconditional dynamical Yang--Baxter equation for the $A_{N-1}^{(1)}$ elliptic dynamical
$R$-matrix $\overline{R}(u, s)$ over an arbitrary field $K$ and arbitrary `IsOddRiemannTheta θ`:
$\overline{R}^{(12)}(u_1 - u_2, s + h^{(3)})\,\overline{R}^{(13)}(u_1 - u_3, s)\,
\overline{R}^{(23)}(u_2 - u_3, s + h^{(1)}) =
\overline{R}^{(23)}(u_2 - u_3, s)\,\overline{R}^{(13)}(u_1 - u_3, s + h^{(2)})\,
\overline{R}^{(12)}(u_1 - u_2, s)$. -/
theorem rMatrixBar_dybe {N : ℕ} {u₁ u₂ u₃ : K} {s : Fin N → K}
    (hu12 : θ (u₁ - u₂ + 1) ≠ 0) (hu13 : θ (u₁ - u₃ + 1) ≠ 0) (hu23 : θ (u₂ - u₃ + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0) :
    rBar12Shifted θ N (u₁ - u₂) s * rBar13 θ N (u₁ - u₃) s *
        rBar23Shifted θ N (u₂ - u₃) s =
      rBar23 θ N (u₂ - u₃) s * rBar13Shifted θ N (u₁ - u₃) s *
        rBar12 θ N (u₁ - u₂) s := by
  have heq : (u₁ - u₂) + (u₂ - u₃) = u₁ - u₃ := by ring
  rw [← heq]
  exact rMatrixBar_dybe_add hu12 hu23 (by rwa [heq]) hs hs_shift

/-- Scalar-dressed dynamical Yang--Baxter equation: for any scalar dressing function
$\rho : K \to K$, $R_\rho(u, s) = \rho(u)\,\overline{R}(u, s)$ satisfies the same DYBE. -/
theorem rMatrixDressed_dybe (ρ : K → K) {N : ℕ} {u₁ u₂ u₃ : K} {s : Fin N → K}
    (hu12 : θ (u₁ - u₂ + 1) ≠ 0) (hu13 : θ (u₁ - u₃ + 1) ≠ 0) (hu23 : θ (u₂ - u₃ + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0) :
    embed12Shifted (fun μ ↦ rMatrixDressed ρ θ N (u₁ - u₂) (dynShift s μ)) *
        embed13 (rMatrixDressed ρ θ N (u₁ - u₃) s) *
        embed23Shifted (fun μ ↦ rMatrixDressed ρ θ N (u₂ - u₃) (dynShift s μ)) =
      embed23 (rMatrixDressed ρ θ N (u₂ - u₃) s) *
        embed13Shifted (fun μ ↦ rMatrixDressed ρ θ N (u₁ - u₃) (dynShift s μ)) *
        embed12 (rMatrixDressed ρ θ N (u₁ - u₂) s) := by
  simp only [rMatrixDressed_def, embed12Shifted_smul, embed13Shifted_smul, embed23Shifted_smul,
    embed12_smul, embed13_smul, embed23_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscalar : ρ (u₂ - u₃) * (ρ (u₁ - u₃) * ρ (u₁ - u₂)) =
      ρ (u₁ - u₂) * (ρ (u₁ - u₃) * ρ (u₂ - u₃)) := by ring
  rw [hscalar]
  exact congrArg ((ρ (u₁ - u₂) * (ρ (u₁ - u₃) * ρ (u₂ - u₃))) • ·)
    (rMatrixBar_dybe (θ := θ) hu12 hu13 hu23 hs hs_shift)

/-- Transpose-negation symmetry for a scalar-dressed $R$-matrix:
$(\rho(u)\,\overline{R}(u, s))^{\mathsf{T}} = \rho(u)\,\overline{R}(u, -s)$. -/
theorem rMatrixDressed_transpose (ρ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    (rMatrixDressed ρ θ N u s)ᵀ = rMatrixDressed ρ θ N u (-s) := by
  rw [rMatrixDressed_def, rMatrixDressed_def, Matrix.transpose_smul, rMatrixBar_transpose]

/-- Unitarity for a pair of scalar-dressed $R$-matrices whose prefactors satisfy
$\rho_1(u)\,\rho_2(-u) = 1$. -/
theorem rMatrixDressed_unitarity {ρ₁ ρ₂ : K → K} {N : ℕ} {u : K} {s : Fin N → K}
    (hρ : ρ₁ u * ρ₂ (-u) = 1)
    (hu_pos : θ (u + 1) ≠ 0) (hu_neg : θ (1 - u) ≠ 0)
    (hs : ∀ a b : Fin N, a < b → θ (s a - s b) ≠ 0) :
    rMatrixDressed ρ₁ θ N u s * swapLeg (rMatrixDressed ρ₂ θ N (-u) s) = 1 := by
  rw [rMatrixDressed_def, rMatrixDressed_def, swapLeg_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hρ, one_smul]
  exact rMatrixBar_unitarity (θ := θ) hu_pos hu_neg hs

end OddDYBE

/-- Non-vacuity witness for the dynamical Yang--Baxter equation on $\mathbb{Q}$ at $N = 3$ in
the rational limit $\theta = \mathrm{id}$, with $(u_1, u_2, u_3) = (5, 2, 0)$ and
$s = (0, 2, 5)$. -/
theorem rMatrixBar_dybe_rat_three_witness :
    let s : Fin 3 → ℚ := ![0, 2, 5]
    rBar12Shifted (id : ℚ → ℚ) 3 (5 - 2) s * rBar13 (id : ℚ → ℚ) 3 (5 - 0) s *
        rBar23Shifted (id : ℚ → ℚ) 3 (2 - 0) s =
      rBar23 (id : ℚ → ℚ) 3 (2 - 0) s * rBar13Shifted (id : ℚ → ℚ) 3 (5 - 0) s *
        rBar12 (id : ℚ → ℚ) 3 (5 - 2) s := by
  intro s
  refine rMatrixBar_dybe (θ := (id : ℚ → ℚ)) (u₁ := 5) (u₂ := 2) (u₃ := 0) (s := s)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [s]
    all_goals norm_num
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [s]
    all_goals norm_num

end MainTheorems

end EllipticDynamicalRMatrix
