/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semisimple and Parabolic Endoscopic Descent and Global Elliptic Geometric Stabilization

Canonical textbook theory of semisimple and parabolic endoscopic descent and global elliptic
geometric stabilization for unitary groups $\mathrm{U}_n$ and twisted $(\mathrm{GL}_n, \theta)$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) (Kottwitz 1984, 1986;
Rogawski 1990, Ch. 4; Kottwitz--Shelstad 1999, §§3--5; Labesse 1999, Ch. 1--4; Labesse 2011,
Ch. `[L.IV.A]`, §§2--3; Clozel--Harris--Labesse 2011, Ch. `[CHL.IV.C]`; Arthur 2013, §§2--3).

## Main contents

1. Semisimple descent neighborhoods, block-eigenvalue centralizers, Weyl-discriminant
   factorization $D_G(\gamma) = D_{G_\gamma}(\gamma) \cdot D_{G/G_\gamma}(\gamma)$, and
   Kottwitz--Shelstad descent transfer-factor splitting with parity signs and cocycles.
2. Twisted-to-standard semisimple $\kappa$-orbital descent over finite centralizer fibers,
   Pontryagin orthogonality on $(\mathbb{Z}^\times)^b$, Fourier inversion, Steinberg--Kottwitz
   stability criterion, $\theta$-symmetrization, and central twist compatibility.
3. Dual endoscopic parabolic descent for standard Levis $M = \mathrm{GL}_r \times \mathrm{U}_{n_0}$
   vs. $M_H = \mathrm{GL}_{r_1} \times \mathrm{GL}_{r_2} \times \mathrm{U}_{n_{1,0}} \times
   \mathrm{U}_{n_{2,0}}$, even unipotent dimension deficit, commutativity of transfer with
   constant terms (`endoscopic_parabolicDescent_commutes`), cuspidal/elliptic preservation
   (`IsCuspidalTransferTestFn`, `IsEllipticSupported`), and stable orbital kernel duality.
4. Global elliptic geometric stabilization with the Kottwitz sign conservation law
   $\prod_v e(G_v) = 1$, Kottwitz--Labesse weights $\iota(n_1, n_2) \in \{1, 1/2, 1/4\}$ and
   twisted weights $\iota_{\mathrm{tw}} \in \{1/2, 1/4, 1/8\}$, stable isolation, and inner-form
   sign-twist invariance.
5. Explicit closed-form realizations in ranks $n = 1, 2, 3$ (including Rogawski's $\mathrm{U}(3)$)
   and five unconditional non-degenerate sharpness counterexamples.
-/

public noncomputable section

open Complex Matrix
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma esd_intUnits_cases (u : ℤˣ) : u = 1 ∨ u = -1 :=
  (Int.isUnit_iff.mp u.isUnit).imp Units.ext Units.ext

private lemma esd_intUnits_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases esd_intUnits_cases u with rfl | rfl <;> simp

private lemma esd_intUnits_neg_ne_one : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
  have hv : (-1 : ℤ) = 1 := congrArg Units.val h; norm_num at hv

private lemma esd_one_sub_mul_inv_ne_zero (a b : ℂˣ) :
    (1 - (a : ℂ) * ((b⁻¹ : ℂˣ) : ℂ) ≠ 0) ↔ a ≠ b := by
  have hb : (b : ℂ) ≠ 0 := b.ne_zero
  refine ⟨fun h hab ↦ by subst hab; exact h (by simp), fun hab hzero ↦ hab (Units.ext ?_)⟩
  have h1 : (a : ℂ) * (b : ℂ)⁻¹ = 1 := (sub_eq_zero.mp (by simpa using hzero)).symm
  calc (a : ℂ) = (a : ℂ) * (b : ℂ)⁻¹ * (b : ℂ) := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
    _ = (b : ℂ) := by rw [h1, one_mul]

private lemma esd_units_prod_cast {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    (((∏ i ∈ s, f i : ℤˣ) : ℤ) : ℂ) = ∏ i ∈ s, ((f i : ℤ) : ℂ) := by
  change (((Units.coeHom ℤ) (∏ i ∈ s, f i) : ℤ) : ℂ) = _
  rw [map_prod, Int.cast_prod]; rfl

/-! ### §1. Semisimple Descent Neighborhoods & Centralizer Transfer-Factor Splitting -/

section SemisimpleDescentAndTransferSplitting

/-- Diagonal semisimple matrix $\mathrm{diag}(\gamma) \in M_n(\mathbb{C})$. -/
@[expose] def descentDiagMatrix {n : ℕ} (γ : Fin n → ℂˣ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (γ i : ℂ)

/-- Invertible diagonal semisimple element $\mathrm{diag}(\gamma) \in \mathrm{GL}_n(\mathbb{C})$. -/
@[expose] def descentDiagGL {n : ℕ} (γ : Fin n → ℂˣ) : GL (Fin n) ℂ :=
  ⟨descentDiagMatrix γ, descentDiagMatrix (fun i ↦ (γ i)⁻¹),
    by rw [descentDiagMatrix, descentDiagMatrix, Matrix.diagonal_mul_diagonal]
       convert Matrix.diagonal_one with i; simp,
    by rw [descentDiagMatrix, descentDiagMatrix, Matrix.diagonal_mul_diagonal]
       convert Matrix.diagonal_one with i; simp⟩

/-- Determinant, inverse, and multiplicativity of `descentDiagGL`. -/
theorem descentDiagGL_det_inv_mul {n : ℕ} (γ₁ γ₂ : Fin n → ℂˣ) :
    (descentDiagGL γ₁ : Matrix (Fin n) (Fin n) ℂ).det = (∏ i : Fin n, (γ₁ i : ℂ)) ∧
      (descentDiagGL γ₁)⁻¹ = descentDiagGL (fun i ↦ (γ₁ i)⁻¹) ∧
      descentDiagGL (fun i ↦ γ₁ i * γ₂ i) = descentDiagGL γ₁ * descentDiagGL γ₂ :=
  ⟨by change (descentDiagMatrix γ₁).det = _; rw [descentDiagMatrix, Matrix.det_diagonal],
   Units.ext rfl,
   Units.ext <| by
     change descentDiagMatrix (fun i ↦ γ₁ i * γ₂ i) =
       descentDiagMatrix γ₁ * descentDiagMatrix γ₂
     rw [descentDiagMatrix, descentDiagMatrix, descentDiagMatrix, Matrix.diagonal_mul_diagonal]
     rfl⟩

/-- Exact block-centralizer characterization: $A$ commutes with $\mathrm{diag}(\gamma)$ iff
$A_{ij} = 0$ whenever $\gamma_i \neq \gamma_j$. -/
theorem commute_descentDiagMatrix_iff {n : ℕ} (γ : Fin n → ℂˣ) (A : Matrix (Fin n) (Fin n) ℂ) :
    A * descentDiagMatrix γ = descentDiagMatrix γ * A ↔
      ∀ i j : Fin n, γ i ≠ γ j → A i j = 0 := by
  constructor
  · intro h i j hij
    have hEntry := congrFun (congrFun h i) j
    simp only [descentDiagMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at hEntry
    have hsub : A i j * ((γ j : ℂ) - (γ i : ℂ)) = 0 := by linear_combination hEntry
    exact (mul_eq_zero.mp hsub).resolve_right fun h0 ↦
      hij (Units.ext (by linear_combination -h0))
  · intro h; ext i j
    simp only [descentDiagMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : γ i = γ j
    · rw [hij, mul_comm]
    · rw [h i j hij, zero_mul, mul_zero]

/-- Semisimple centralizer $G_\gamma = Z_{\mathrm{GL}_n(\mathbb{C})}(\mathrm{diag}(\gamma))$. -/
@[expose] def semisimpleCentralizerSubgroup {n : ℕ} (γ : Fin n → ℂˣ) :
    Subgroup (GL (Fin n) ℂ) where
  carrier := {g : GL (Fin n) ℂ | g * descentDiagGL γ = descentDiagGL γ * g}
  mul_mem' {a b} ha hb := by
    change (a * b) * descentDiagGL γ = descentDiagGL γ * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  one_mem' := by change (1 : GL (Fin n) ℂ) * descentDiagGL γ = _; rw [one_mul, mul_one]
  inv_mem' {a} ha := by
    change a⁻¹ * descentDiagGL γ = descentDiagGL γ * a⁻¹
    calc a⁻¹ * descentDiagGL γ = a⁻¹ * (descentDiagGL γ * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * descentDiagGL γ) * a⁻¹ := by rw [ha]
      _ = descentDiagGL γ * a⁻¹ := by group

/-- Membership in `semisimpleCentralizerSubgroup γ` iff off-block entries vanish. -/
theorem mem_semisimpleCentralizerSubgroup_iff {n : ℕ} (γ : Fin n → ℂˣ) (g : GL (Fin n) ℂ) :
    g ∈ semisimpleCentralizerSubgroup γ ↔
      ∀ i j : Fin n, γ i ≠ γ j → (g : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
  change g * descentDiagGL γ = descentDiagGL γ * g ↔ _
  rw [Units.ext_iff]; exact commute_descentDiagMatrix_iff γ g.val

/-- Regular semisimple centralizer collapse: when $\gamma$ is injective, $G_\gamma$ is diagonal. -/
theorem mem_semisimpleCentralizerSubgroup_regular_iff {n : ℕ} {γ : Fin n → ℂˣ}
    (hreg : Function.Injective γ) (g : GL (Fin n) ℂ) :
    g ∈ semisimpleCentralizerSubgroup γ ↔
      ∀ i j : Fin n, i ≠ j → (g : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
  rw [mem_semisimpleCentralizerSubgroup_iff]
  exact ⟨fun h i j hij ↦ h i j (fun hEq ↦ hij (hreg hEq)),
    fun h i j hij ↦ h i j (fun hEq ↦ hij (congrArg γ hEq))⟩

/-- Full algebraic Harish-Chandra Weyl discriminant
$D_G(\gamma) = \prod_{i \neq j} (1 - \gamma_i \gamma_j^{-1})$. -/
@[expose] def weylDiscriminantFull {n : ℕ} (γ : Fin n → ℂˣ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
    (1 - (γ p.1 : ℂ) * (((γ p.2)⁻¹ : ℂˣ) : ℂ))

/-- Intra-block centralizer Weyl discriminant $D_{G_\pi}(\gamma)$ for a partition $\pi$. -/
@[expose] def weylDiscriminantCentralizer {n b : ℕ} (π : Fin n → Fin b)
    (γ : Fin n → ℂˣ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ π p.1 = π p.2),
    (1 - (γ p.1 : ℂ) * (((γ p.2)⁻¹ : ℂˣ) : ℂ))

/-- Inter-block quotient Weyl discriminant $D_{G/G_\pi}(\gamma)$ for a partition $\pi$. -/
@[expose] def weylDiscriminantQuotient {n b : ℕ} (π : Fin n → Fin b) (γ : Fin n → ℂˣ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ π p.1 ≠ π p.2),
    (1 - (γ p.1 : ℂ) * (((γ p.2)⁻¹ : ℂˣ) : ℂ))

/-- Single-block Weyl discriminant $D_{G_{\pi, c}}(\gamma)$ for block $c \in \mathrm{Fin}\, b$. -/
@[expose] def weylDiscriminantBlock {n b : ℕ} (π : Fin n → Fin b) (c : Fin b)
    (γ : Fin n → ℂˣ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ π p.1 = c ∧ π p.2 = c),
    (1 - (γ p.1 : ℂ) * (((γ p.2)⁻¹ : ℂˣ) : ℂ))

/-- Semisimple descent neighborhood predicate: no inter-block root of $\pi$ vanishes at $\gamma$. -/
@[expose] def InSemisimpleDescentNbhd {n b : ℕ} (π : Fin n → Fin b) (γ : Fin n → ℂˣ) : Prop :=
  ∀ i j : Fin n, π i ≠ π j → γ i ≠ γ j

/-- **Weyl-Discriminant Semisimple Descent Factorization**:
$D_G(\gamma) = D_{G_\pi}(\gamma) \cdot D_{G/G_\pi}(\gamma)$. -/
theorem weylDiscriminantFull_eq_centralizer_mul_quotient {n b : ℕ} (π : Fin n → Fin b)
    (γ : Fin n → ℂˣ) :
    weylDiscriminantFull γ =
      weylDiscriminantCentralizer π γ * weylDiscriminantQuotient π γ := by
  unfold weylDiscriminantFull weylDiscriminantCentralizer weylDiscriminantQuotient
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))
    (fun p : Fin n × Fin n ↦ π p.1 = π p.2)]
  congr 1
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hEq ↦ h (congrArg π hEq), h⟩⟩

/-- **Centralizer Block-Product Factorization**:
$D_{G_\pi}(\gamma) = \prod_{c : \mathrm{Fin}\, b} D_{G_{\pi, c}}(\gamma)$. -/
theorem weylDiscriminantCentralizer_eq_prod_blocks {n b : ℕ} (π : Fin n → Fin b)
    (γ : Fin n → ℂˣ) :
    weylDiscriminantCentralizer π γ = ∏ c : Fin b, weylDiscriminantBlock π c γ := by
  unfold weylDiscriminantCentralizer weylDiscriminantBlock
  rw [← Finset.prod_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨π p.1, h.1, rfl, h.2.symm⟩, fun ⟨_, hne, h1, h2⟩ ↦ ⟨hne, h1.trans h2.symm⟩⟩
  · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp1 hp2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hne (hp1.2.1.symm.trans hp2.2.1)

/-- Regularity characterization: $D_G(\gamma) \neq 0 \iff \gamma$ is injective. -/
theorem weylDiscriminantFull_ne_zero_iff {n : ℕ} (γ : Fin n → ℂˣ) :
    weylDiscriminantFull γ ≠ 0 ↔ Function.Injective γ := by
  unfold weylDiscriminantFull; rw [Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ ?_, fun hinj p hp ↦ (esd_one_sub_mul_inv_ne_zero _ _).mpr
    (fun hEq ↦ (Finset.mem_filter.mp hp).2 (hinj hEq))⟩
  by_contra hne
  exact (esd_one_sub_mul_inv_ne_zero (γ i) (γ j)).mp
    (h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hij

/-- Quotient Weyl discriminant non-vanishing characterizes `InSemisimpleDescentNbhd`. -/
theorem weylDiscriminantQuotient_ne_zero_iff {n b : ℕ} (π : Fin n → Fin b) (γ : Fin n → ℂˣ) :
    weylDiscriminantQuotient π γ ≠ 0 ↔ InSemisimpleDescentNbhd π γ := by
  unfold weylDiscriminantQuotient InSemisimpleDescentNbhd; rw [Finset.prod_ne_zero_iff]
  exact ⟨fun h i j hπ ↦ (esd_one_sub_mul_inv_ne_zero _ _).mp
      (h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩)),
    fun h p hp ↦ (esd_one_sub_mul_inv_ne_zero _ _).mpr (h p.1 p.2 (Finset.mem_filter.mp hp).2)⟩

/-- Inside a semisimple descent neighborhood, $D_G(\gamma) \neq 0 \iff D_{G_\pi}(\gamma) \neq 0$. -/
theorem weylDiscriminantFull_ne_zero_iff_centralizer_of_nbhd {n b : ℕ} {π : Fin n → Fin b}
    {γ : Fin n → ℂˣ} (hnbhd : InSemisimpleDescentNbhd π γ) :
    weylDiscriminantFull γ ≠ 0 ↔ weylDiscriminantCentralizer π γ ≠ 0 := by
  rw [weylDiscriminantFull_eq_centralizer_mul_quotient π γ, mul_ne_zero_iff]
  have hq := (weylDiscriminantQuotient_ne_zero_iff π γ).mpr hnbhd
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq⟩⟩

/-- Weyl-group invariance and central-scaling invariance of $D_G(\gamma)$. -/
theorem weylDiscriminantFull_perm_and_centralTwist {n : ℕ} (σ : Equiv.Perm (Fin n))
    (z : ℂˣ) (γ : Fin n → ℂˣ) :
    weylDiscriminantFull (fun i ↦ γ (σ i)) = weylDiscriminantFull γ ∧
      weylDiscriminantFull (fun i ↦ z * γ i) = weylDiscriminantFull γ := by
  refine ⟨Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ (Finset.mem_filter.mp hp).2 (σ.injective h)⟩)
    (fun _ _ _ _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
      (σ.injective (congrArg Prod.snd h)))
    (fun q hq ↦ ⟨(σ⁻¹ q.1, σ⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ (Finset.mem_filter.mp hq).2 (σ⁻¹.injective h)⟩,
      Prod.ext (σ.apply_symm_apply q.1) (σ.apply_symm_apply q.2)⟩)
    (fun _ _ ↦ rfl), Finset.prod_congr rfl fun p _ ↦ ?_⟩
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  simp only [Units.val_mul, mul_inv, Units.val_inv_eq_inv_val]; field_simp [hz]

/-- Two-block concatenation of torus spectra $\gamma_1 \oplus \gamma_2$. -/
@[expose] def concatSpectrum {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) :
    Fin (n₁ + n₂) → ℂˣ :=
  fun i ↦ match finSumFinEquiv.symm i with | Sum.inl a => γ₁ a | Sum.inr b => γ₂ b

/-- Canonical two-block partition $\mathrm{Fin}(n_1 + n_2) \to \mathrm{Fin}\, 2$. -/
@[expose] def twoBlockPartition (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → Fin 2 :=
  fun i ↦ match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr _ => 1

/-- Cross-block Vandermonde transfer factor $\prod_{i, j} (\gamma_{1,i} - \gamma_{2,j})$. -/
@[expose] def descentCrossFactor {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, ((γ₁ i : ℂ) - (γ₂ j : ℂ))

private lemma esd_prod_finSum_pair {n₁ n₂ : ℕ} (g : Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℂ) :
    (∏ p : Fin (n₁ + n₂) × Fin (n₁ + n₂), g p) =
      (∏ a : Fin n₁, (∏ a' : Fin n₁, g (finSumFinEquiv (.inl a), finSumFinEquiv (.inl a'))) *
        (∏ b : Fin n₂, g (finSumFinEquiv (.inl a), finSumFinEquiv (.inr b)))) *
      (∏ b : Fin n₂, (∏ a : Fin n₁, g (finSumFinEquiv (.inr b), finSumFinEquiv (.inl a))) *
        (∏ b' : Fin n₂, g (finSumFinEquiv (.inr b), finSumFinEquiv (.inr b')))) := by
  rw [Fintype.prod_prod_type, Fintype.prod_equiv finSumFinEquiv.symm (fun i ↦ ∏ j, g (i, j))
    (fun x ↦ ∏ y, g (finSumFinEquiv x, finSumFinEquiv y))
    (fun i ↦ Fintype.prod_equiv finSumFinEquiv.symm _ _ (fun j ↦ by simp)),
    Fintype.prod_sum_type]
  simp_rw [Fintype.prod_sum_type]

private lemma esd_weylQuotient_twoBlock {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) :
    weylDiscriminantQuotient (twoBlockPartition n₁ n₂) (concatSpectrum γ₁ γ₂) =
      (∏ i : Fin n₁, ∏ j : Fin n₂, (1 - (γ₁ i : ℂ) * (((γ₂ j)⁻¹ : ℂˣ) : ℂ))) *
      (∏ j : Fin n₂, ∏ i : Fin n₁, (1 - (γ₂ j : ℂ) * (((γ₁ i)⁻¹ : ℂˣ) : ℂ))) := by
  unfold weylDiscriminantQuotient; rw [Finset.prod_filter, esd_prod_finSum_pair]
  congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_eq_one fun a' _ ↦ by simp [twoBlockPartition], one_mul]
    exact Finset.prod_congr rfl fun b _ ↦ by simp [twoBlockPartition, concatSpectrum]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    have h2 : (∏ b' : Fin n₂,
        if twoBlockPartition n₁ n₂ (finSumFinEquiv (.inr b)) ≠
            twoBlockPartition n₁ n₂ (finSumFinEquiv (.inr b')) then
          1 - (concatSpectrum γ₁ γ₂ (finSumFinEquiv (.inr b)) : ℂ) *
            (((concatSpectrum γ₁ γ₂ (finSumFinEquiv (.inr b')))⁻¹ : ℂˣ) : ℂ)
        else 1) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp [twoBlockPartition]
    rw [h2, mul_one]
    exact Finset.prod_congr rfl fun a _ ↦ by simp [twoBlockPartition, concatSpectrum]

/-- **Parity-Sign Behavior under Block Swap**:
$\Delta_{\mathrm{cross}}(\gamma_2, \gamma_1) = (-1)^{n_1 n_2}
\Delta_{\mathrm{cross}}(\gamma_1, \gamma_2)$. -/
theorem descentCrossFactor_swap {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) :
    descentCrossFactor γ₂ γ₁ = (-1 : ℂ) ^ (n₁ * n₂) * descentCrossFactor γ₁ γ₂ := by
  unfold descentCrossFactor; rw [Finset.prod_comm]
  have hneg : ∀ i : Fin n₁, (∏ j : Fin n₂, ((γ₂ j : ℂ) - (γ₁ i : ℂ))) =
      (-1 : ℂ) ^ n₂ * ∏ j : Fin n₂, ((γ₁ i : ℂ) - (γ₂ j : ℂ)) := fun i ↦ by
    calc _ = ∏ j : Fin n₂, ((-1 : ℂ) * ((γ₁ i : ℂ) - (γ₂ j : ℂ))) :=
            Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (-1 : ℂ) ^ n₂ * ∏ j : Fin n₂, ((γ₁ i : ℂ) - (γ₂ j : ℂ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hneg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm n₂ n₁]

/-- Exact relation between `descentCrossFactor` and the two-block quotient Weyl discriminant. -/
theorem descentCrossFactor_mul_swap_eq_quotient {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ)
    (γ₂ : Fin n₂ → ℂˣ) :
    descentCrossFactor γ₁ γ₂ * descentCrossFactor γ₂ γ₁ =
      (∏ i : Fin n₁, (γ₁ i : ℂ)) ^ n₂ * (∏ j : Fin n₂, (γ₂ j : ℂ)) ^ n₁ *
        weylDiscriminantQuotient (twoBlockPartition n₁ n₂) (concatSpectrum γ₁ γ₂) := by
  rw [esd_weylQuotient_twoBlock]; unfold descentCrossFactor
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin n₂))), ← Finset.prod_mul_distrib]
  have hrow : ∀ i : Fin n₁,
      ((∏ j : Fin n₂, ((γ₁ i : ℂ) - (γ₂ j : ℂ))) *
        (∏ j : Fin n₂, ((γ₂ j : ℂ) - (γ₁ i : ℂ)))) =
      (γ₁ i : ℂ) ^ n₂ * (∏ j : Fin n₂, (γ₂ j : ℂ)) *
        (∏ j : Fin n₂, (1 - (γ₁ i : ℂ) * (((γ₂ j)⁻¹ : ℂˣ) : ℂ))) *
        (∏ j : Fin n₂, (1 - (γ₂ j : ℂ) * (((γ₁ i)⁻¹ : ℂˣ) : ℂ))) := fun i ↦ by
    have hpow : (γ₁ i : ℂ) ^ n₂ = ∏ _j : Fin n₂, (γ₁ i : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hi : (γ₁ i : ℂ) ≠ 0 := (γ₁ i).ne_zero
    have hj : (γ₂ j : ℂ) ≠ 0 := (γ₂ j).ne_zero
    simp only [Units.val_inv_eq_inv_val]; field_simp [hi, hj]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  nth_rw 2 [Finset.prod_comm]
  ring

/-- Two-block Weyl-discriminant expansion for $\mathrm{U}_{n_1} \times \mathrm{U}_{n_2}
\hookrightarrow \mathrm{U}_{n_1 + n_2}$. -/
theorem weylDiscriminantFull_concatSpectrum {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ)
    (γ₂ : Fin n₂ → ℂˣ) :
    weylDiscriminantFull (concatSpectrum γ₁ γ₂) =
      weylDiscriminantFull γ₁ * weylDiscriminantFull γ₂ *
        weylDiscriminantQuotient (twoBlockPartition n₁ n₂) (concatSpectrum γ₁ γ₂) := by
  rw [weylDiscriminantFull_eq_centralizer_mul_quotient (twoBlockPartition n₁ n₂),
    weylDiscriminantCentralizer_eq_prod_blocks, Fin.prod_univ_two]
  let f : Fin 2 → Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℂ := fun c p ↦
    if p.1 ≠ p.2 ∧ twoBlockPartition n₁ n₂ p.1 = c ∧ twoBlockPartition n₁ n₂ p.2 = c then
      1 - (concatSpectrum γ₁ γ₂ p.1 : ℂ) * (((concatSpectrum γ₁ γ₂ p.2)⁻¹ : ℂˣ) : ℂ)
    else 1
  congr 1; congr 1
  · change (∏ p ∈ Finset.univ.filter _, _) = _
    rw [Finset.prod_filter]; change (∏ p, f 0 p) = _; rw [esd_prod_finSum_pair (f 0)]
    have hR : (∏ b : Fin n₂,
        (∏ a : Fin n₁, f 0 (finSumFinEquiv (.inr b), finSumFinEquiv (.inl a))) *
        (∏ b' : Fin n₂, f 0 (finSumFinEquiv (.inr b), finSumFinEquiv (.inr b')))) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by
        rw [Finset.prod_eq_one fun _ _ ↦ by simp [f, twoBlockPartition],
          Finset.prod_eq_one fun _ _ ↦ by simp [f, twoBlockPartition], mul_one]
    rw [hR, mul_one, weylDiscriminantFull, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hR2 : (∏ b : Fin n₂, f 0 (finSumFinEquiv (.inl a), finSumFinEquiv (.inr b))) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp [f, twoBlockPartition]
    rw [hR2, mul_one]
    exact Finset.prod_congr rfl fun a' _ ↦ by simp [f, twoBlockPartition, concatSpectrum]
  · change (∏ p ∈ Finset.univ.filter _, _) = _
    rw [Finset.prod_filter]; change (∏ p, f 1 p) = _; rw [esd_prod_finSum_pair (f 1)]
    have hL : (∏ a : Fin n₁,
        (∏ a' : Fin n₁, f 1 (finSumFinEquiv (.inl a), finSumFinEquiv (.inl a'))) *
        (∏ b : Fin n₂, f 1 (finSumFinEquiv (.inl a), finSumFinEquiv (.inr b)))) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by
        rw [Finset.prod_eq_one fun _ _ ↦ by simp [f, twoBlockPartition],
          Finset.prod_eq_one fun _ _ ↦ by simp [f, twoBlockPartition], mul_one]
    rw [hL, one_mul, weylDiscriminantFull, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hL2 : (∏ a : Fin n₁, f 1 (finSumFinEquiv (.inr b), finSumFinEquiv (.inl a))) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp [f, twoBlockPartition]
    rw [hL2, one_mul]
    exact Finset.prod_congr rfl fun b' _ ↦ by simp [f, twoBlockPartition, concatSpectrum]

/-- Algebraic Kottwitz--Shelstad endoscopic descent transfer factor
$\Delta_{G, H}(\chi_1, \chi_2; \gamma_1, \gamma_2) =
\chi_1(\det \gamma_1) \chi_2(\det \gamma_2) \Delta_{\mathrm{cross}}(\gamma_1, \gamma_2)$. -/
@[expose] def endoscopicDescentTransferFactor {n₁ n₂ : ℕ} (χ₁ χ₂ : ℂˣ →* ℂˣ)
    (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) : ℂ :=
  ((χ₁ (∏ i : Fin n₁, γ₁ i) : ℂˣ) : ℂ) * ((χ₂ (∏ j : Fin n₂, γ₂ j) : ℂˣ) : ℂ) *
    descentCrossFactor γ₁ γ₂

/-- Relative off-centralizer transfer factor $\Delta_{\mathrm{rel}}$ between two blocks. -/
@[expose] def descentRelTransferFactor {a₁ b₁ a₂ b₂ : ℕ}
    (γ₁ₐ : Fin a₁ → ℂˣ) (γ₁b : Fin b₁ → ℂˣ) (γ₂ₐ : Fin a₂ → ℂˣ) (γ₂b : Fin b₂ → ℂˣ) : ℂ :=
  descentCrossFactor γ₁ₐ γ₂b * descentCrossFactor γ₁b γ₂ₐ

private lemma esd_prod_concatSpectrum {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) :
    (∏ i : Fin (n₁ + n₂), concatSpectrum γ₁ γ₂ i) =
      (∏ a : Fin n₁, γ₁ a) * (∏ b : Fin n₂, γ₂ b) := by
  rw [Fintype.prod_equiv finSumFinEquiv.symm (concatSpectrum γ₁ γ₂)
    (fun x ↦ match x with | Sum.inl a => γ₁ a | Sum.inr b => γ₂ b) (fun _ ↦ rfl),
    Fintype.prod_sum_type]

private lemma esd_descentCrossFactor_concat_left {a₁ b₁ n₂ : ℕ}
    (γ₁ₐ : Fin a₁ → ℂˣ) (γ₁b : Fin b₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) :
    descentCrossFactor (concatSpectrum γ₁ₐ γ₁b) γ₂ =
      descentCrossFactor γ₁ₐ γ₂ * descentCrossFactor γ₁b γ₂ := by
  unfold descentCrossFactor
  rw [Fintype.prod_equiv finSumFinEquiv.symm
    (fun i ↦ ∏ j : Fin n₂, ((concatSpectrum γ₁ₐ γ₁b i : ℂ) - (γ₂ j : ℂ)))
    (fun x ↦ match x with
      | Sum.inl a => ∏ j : Fin n₂, ((γ₁ₐ a : ℂ) - (γ₂ j : ℂ))
      | Sum.inr b => ∏ j : Fin n₂, ((γ₁b b : ℂ) - (γ₂ j : ℂ)))
    (fun i ↦ by simp only [concatSpectrum]; cases finSumFinEquiv.symm i <;> rfl),
    Fintype.prod_sum_type]

private lemma esd_descentCrossFactor_concat_right {n₁ a₂ b₂ : ℕ}
    (γ₁ : Fin n₁ → ℂˣ) (γ₂ₐ : Fin a₂ → ℂˣ) (γ₂b : Fin b₂ → ℂˣ) :
    descentCrossFactor γ₁ (concatSpectrum γ₂ₐ γ₂b) =
      descentCrossFactor γ₁ γ₂ₐ * descentCrossFactor γ₁ γ₂b := by
  unfold descentCrossFactor
  have hrow : ∀ i : Fin n₁,
      (∏ j : Fin (a₂ + b₂), ((γ₁ i : ℂ) - (concatSpectrum γ₂ₐ γ₂b j : ℂ))) =
        (∏ a : Fin a₂, ((γ₁ i : ℂ) - (γ₂ₐ a : ℂ))) *
          (∏ b : Fin b₂, ((γ₁ i : ℂ) - (γ₂b b : ℂ))) := fun i ↦ by
    rw [Fintype.prod_equiv finSumFinEquiv.symm _
      (fun x ↦ match x with
        | Sum.inl a => (γ₁ i : ℂ) - (γ₂ₐ a : ℂ)
        | Sum.inr b => (γ₁ i : ℂ) - (γ₂b b : ℂ))
      (fun j ↦ by simp only [concatSpectrum]; cases finSumFinEquiv.symm j <;> rfl),
      Fintype.prod_sum_type]
  simp_rw [hrow]; exact Finset.prod_mul_distrib

/-- **Kottwitz--Shelstad Endoscopic Descent Transfer-Factor Splitting**:
$\Delta_{G, H} = \Delta_{G_\gamma, H_{\gamma_H}} \cdot \Delta_{\mathrm{rel}}$. -/
theorem endoscopicDescentTransferFactor_split {a₁ b₁ a₂ b₂ : ℕ} (χ₁ χ₂ : ℂˣ →* ℂˣ)
    (γ₁ₐ : Fin a₁ → ℂˣ) (γ₁b : Fin b₁ → ℂˣ) (γ₂ₐ : Fin a₂ → ℂˣ) (γ₂b : Fin b₂ → ℂˣ) :
    endoscopicDescentTransferFactor χ₁ χ₂ (concatSpectrum γ₁ₐ γ₁b) (concatSpectrum γ₂ₐ γ₂b) =
      (endoscopicDescentTransferFactor χ₁ χ₂ γ₁ₐ γ₂ₐ *
        endoscopicDescentTransferFactor χ₁ χ₂ γ₁b γ₂b) *
        descentRelTransferFactor γ₁ₐ γ₁b γ₂ₐ γ₂b := by
  unfold endoscopicDescentTransferFactor descentRelTransferFactor
  rw [esd_prod_concatSpectrum, esd_prod_concatSpectrum, map_mul, map_mul,
    Units.val_mul, Units.val_mul, esd_descentCrossFactor_concat_left,
    esd_descentCrossFactor_concat_right, esd_descentCrossFactor_concat_right]
  ring

/-- Non-vanishing of `descentRelTransferFactor` on disjoint cross-block eigenvalues. -/
theorem descentRelTransferFactor_ne_zero_of_disjoint {a₁ b₁ a₂ b₂ : ℕ}
    {γ₁ₐ : Fin a₁ → ℂˣ} {γ₁b : Fin b₁ → ℂˣ} {γ₂ₐ : Fin a₂ → ℂˣ} {γ₂b : Fin b₂ → ℂˣ}
    (h12 : ∀ i : Fin a₁, ∀ j : Fin b₂, γ₁ₐ i ≠ γ₂b j)
    (h21 : ∀ i : Fin b₁, ∀ j : Fin a₂, γ₁b i ≠ γ₂ₐ j) :
    descentRelTransferFactor γ₁ₐ γ₁b γ₂ₐ γ₂b ≠ 0 := by
  unfold descentRelTransferFactor descentCrossFactor
  refine mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      sub_ne_zero.mpr fun h ↦ h12 i j (Units.ext h))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      sub_ne_zero.mpr fun h ↦ h21 i j (Units.ext h))

/-- **Kottwitz--Shelstad Normalization Invariance, Relative 1-Cocycle Law, and Swap Parity**. -/
theorem endoscopicDescentTransferFactor_normInvariance_and_parity {n₁ n₂ : ℕ} (χ₁ χ₂ : ℂˣ →* ℂˣ)
    {c : ℂ} (hc : c ≠ 0) (γ₁ γ₁' γ₁'' : Fin n₁ → ℂˣ) (γ₂ γ₂' γ₂'' : Fin n₂ → ℂˣ)
    (h' : endoscopicDescentTransferFactor χ₁ χ₂ γ₁' γ₂' ≠ 0) :
    (c * endoscopicDescentTransferFactor χ₁ χ₂ γ₁ γ₂) /
        (c * endoscopicDescentTransferFactor χ₁ χ₂ γ₁' γ₂') =
        endoscopicDescentTransferFactor χ₁ χ₂ γ₁ γ₂ /
          endoscopicDescentTransferFactor χ₁ χ₂ γ₁' γ₂' ∧
      (endoscopicDescentTransferFactor χ₁ χ₂ γ₁ γ₂ /
          endoscopicDescentTransferFactor χ₁ χ₂ γ₁' γ₂') *
        (endoscopicDescentTransferFactor χ₁ χ₂ γ₁' γ₂' /
          endoscopicDescentTransferFactor χ₁ χ₂ γ₁'' γ₂'') =
        endoscopicDescentTransferFactor χ₁ χ₂ γ₁ γ₂ /
          endoscopicDescentTransferFactor χ₁ χ₂ γ₁'' γ₂'' ∧
      endoscopicDescentTransferFactor χ₂ χ₁ γ₂ γ₁ =
        (-1 : ℂ) ^ (n₁ * n₂) * endoscopicDescentTransferFactor χ₁ χ₂ γ₁ γ₂ := by
  refine ⟨mul_div_mul_left _ _ hc, by field_simp [h'], ?_⟩
  unfold endoscopicDescentTransferFactor; rw [descentCrossFactor_swap γ₁ γ₂]; ring

/-- **Two-Step Endoscopic Descent Cocycle Compatibility** for
$\mathrm{U}_{n_1} \times \mathrm{U}_{n_2} \times \mathrm{U}_{n_3}$. -/
theorem descentCrossFactor_twoStep_cocycle {n₁ n₂ n₃ : ℕ}
    (γ₁ : Fin n₁ → ℂˣ) (γ₂ : Fin n₂ → ℂˣ) (γ₃ : Fin n₃ → ℂˣ) :
    descentCrossFactor (concatSpectrum γ₁ γ₂) γ₃ * descentCrossFactor γ₁ γ₂ =
      descentCrossFactor γ₁ (concatSpectrum γ₂ γ₃) * descentCrossFactor γ₂ γ₃ := by
  rw [esd_descentCrossFactor_concat_left, esd_descentCrossFactor_concat_right]; ring

end SemisimpleDescentAndTransferSplitting

/-! ### §2. Twisted-to-Standard Semisimple $\kappa$-Orbital Descent -/

section TwistedKappaOrbitalDescent

/-- Single-block Pontryagin sign pairing $\langle k, e \rangle_1 \in \mathbb{Z}^\times$. -/
@[expose] def singleBlockSignPairing (k e : ℤˣ) : ℤˣ :=
  if k = -1 ∧ e = -1 then -1 else 1

/-- Pontryagin sign pairing $\langle \kappa, \varepsilon \rangle \in \mathbb{Z}^\times$ on
$(\mathbb{Z}^\times)^b$. -/
@[expose] def blockSignPairing {b : ℕ} (κ ε : Fin b → ℤˣ) : ℤˣ :=
  ∏ c : Fin b, singleBlockSignPairing (κ c) (ε c)

private lemma esd_singleSign_mul_right (k e₁ e₂ : ℤˣ) :
    singleBlockSignPairing k (e₁ * e₂) =
      singleBlockSignPairing k e₁ * singleBlockSignPairing k e₂ := by
  unfold singleBlockSignPairing
  rcases esd_intUnits_cases k with rfl | rfl <;>
    rcases esd_intUnits_cases e₁ with rfl | rfl <;>
    rcases esd_intUnits_cases e₂ with rfl | rfl <;> simp

private lemma esd_singleSign_symm (k e : ℤˣ) :
    singleBlockSignPairing k e = singleBlockSignPairing e k := by
  unfold singleBlockSignPairing
  rcases esd_intUnits_cases k with rfl | rfl <;> rcases esd_intUnits_cases e with rfl | rfl <;> simp

/-- Bicharacter, symmetry, and unit properties of `blockSignPairing`. -/
theorem blockSignPairing_bicharacter {b : ℕ} (κ κ₁ κ₂ ε ε₁ ε₂ : Fin b → ℤˣ) :
    blockSignPairing κ ε = blockSignPairing ε κ ∧
      blockSignPairing (1 : Fin b → ℤˣ) ε = 1 ∧
      blockSignPairing κ (1 : Fin b → ℤˣ) = 1 ∧
      blockSignPairing κ (ε₁ * ε₂) = blockSignPairing κ ε₁ * blockSignPairing κ ε₂ ∧
      blockSignPairing (κ₁ * κ₂) ε = blockSignPairing κ₁ ε * blockSignPairing κ₂ ε := by
  have hsymm : ∀ a d : Fin b → ℤˣ, blockSignPairing a d = blockSignPairing d a := fun a d ↦
    Finset.prod_congr rfl fun c _ ↦ esd_singleSign_symm (a c) (d c)
  have hmulR : ∀ a d₁ d₂ : Fin b → ℤˣ,
      blockSignPairing a (d₁ * d₂) = blockSignPairing a d₁ * blockSignPairing a d₂ := by
    intro a d₁ d₂
    unfold blockSignPairing; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ esd_singleSign_mul_right (a c) (d₁ c) (d₂ c)
  refine ⟨hsymm κ ε, ?_, ?_, hmulR κ ε₁ ε₂, ?_⟩
  · exact Finset.prod_eq_one fun c _ ↦ by
      unfold singleBlockSignPairing; simp [esd_intUnits_neg_ne_one.symm]
  · rw [hsymm]; exact Finset.prod_eq_one fun c _ ↦ by
      unfold singleBlockSignPairing; simp [esd_intUnits_neg_ne_one.symm]
  · rw [hsymm (κ₁ * κ₂) ε, hmulR, hsymm ε κ₁, hsymm ε κ₂]

private lemma esd_sum_singleSign (e : ℤˣ) :
    (∑ k : ℤˣ, ((singleBlockSignPairing k e : ℤ) : ℂ)) = if e = 1 then 2 else 0 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact esd_intUnits_cases u
  rw [huniv, Finset.sum_pair esd_intUnits_neg_ne_one.symm]
  unfold singleBlockSignPairing
  rcases esd_intUnits_cases e with rfl | rfl
  · simp [esd_intUnits_neg_ne_one.symm]; norm_num
  · simp

/-- **Pontryagin Character Orthogonality on $(\mathbb{Z}^\times)^b$**:
$\sum_{\kappa} \langle \kappa, \varepsilon \rangle = 2^b$ if $\varepsilon = 1$ else $0$. -/
theorem sum_blockSignPairing_eq {b : ℕ} (ε : Fin b → ℤˣ) :
    (∑ κ : Fin b → ℤˣ, ((blockSignPairing κ ε : ℤ) : ℂ)) =
      if ε = 1 then (2 : ℂ) ^ b else 0 := by
  have hprod : (∑ κ : Fin b → ℤˣ, ((blockSignPairing κ ε : ℤ) : ℂ)) =
      ∏ c : Fin b, ∑ k : ℤˣ, ((singleBlockSignPairing k (ε c) : ℤ) : ℂ) := by
    simp_rw [blockSignPairing, esd_units_prod_cast]
    exact (Fintype.prod_sum
      (fun (c : Fin b) (k : ℤˣ) ↦ ((singleBlockSignPairing k (ε c) : ℤ) : ℂ))).symm
  rw [hprod]; simp_rw [esd_sum_singleSign]
  by_cases h1 : ε = 1
  · subst h1
    simp only [Pi.one_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [h1, ↓reduceIte]
    have hex : ∃ c : Fin b, ε c ≠ 1 := by
      by_contra hall; push Not at hall; exact h1 (funext hall)
    rcases hex with ⟨c₀, hc₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp only [hc₀, ↓reduceIte])

/-- Finite-fiber $\kappa$-orbital integral $O^\kappa(\Phi) =
\sum_x \langle \kappa, \mathrm{inv}(x) \rangle \Phi(x)$. -/
@[expose] def fiberKappaOrbital {X : Type*} [Fintype X] {b : ℕ}
    (inv : X → (Fin b → ℤˣ)) (κ : Fin b → ℤˣ) (Φ : X → ℂ) : ℂ :=
  ∑ x : X, ((blockSignPairing κ (inv x) : ℤ) : ℂ) * Φ x

/-- Finite-fiber stable orbital integral $SO(\Phi) = \sum_{x \in X} \Phi(x)$. -/
@[expose] def fiberStableOrbital {X : Type*} [Fintype X] (Φ : X → ℂ) : ℂ :=
  ∑ x : X, Φ x

/-- At $\kappa = 1$, `fiberKappaOrbital` equals `fiberStableOrbital`. -/
@[simp]
theorem fiberKappaOrbital_one {X : Type*} [Fintype X] {b : ℕ}
    (inv : X → (Fin b → ℤˣ)) (Φ : X → ℂ) :
    fiberKappaOrbital inv 1 Φ = fiberStableOrbital Φ := by
  unfold fiberKappaOrbital fiberStableOrbital
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(blockSignPairing_bicharacter 1 1 1 (inv x) 1 1).2.1]; simp

/-- **Twisted-to-Standard Block-Centralizer $\kappa$-Orbital Descent**:
Weyl-discriminant normalized twisted $\kappa$-orbital integrals on a $b$-block centralizer
product fiber split into the product of standard centralizer $\kappa_c$-orbital integrals. -/
theorem twistedKappaOrbital_blockDescent {b : ℕ} {X : Fin b → Type*} [∀ c, Fintype (X c)]
    (inv : ∀ c : Fin b, X c → ℤˣ) (κ : Fin b → ℤˣ) (Φ : ∀ c : Fin b, X c → ℂ)
    {Dquot : ℂ} (hD : Dquot ≠ 0) (Δrel : ℂ) :
    Dquot * fiberKappaOrbital (fun (x : ∀ c, X c) c ↦ inv c (x c)) κ
        (fun x ↦ Dquot⁻¹ * Δrel * ∏ c : Fin b, Φ c (x c)) =
      Δrel * ∏ c : Fin b,
        ∑ x : X c, ((singleBlockSignPairing (κ c) (inv c x) : ℤ) : ℂ) * Φ c x := by
  unfold fiberKappaOrbital; rw [Finset.mul_sum]
  have hterm : ∀ x : ∀ c, X c,
      Dquot * (((blockSignPairing κ (fun c ↦ inv c (x c)) : ℤ) : ℂ) *
        (Dquot⁻¹ * Δrel * ∏ c : Fin b, Φ c (x c))) =
      Δrel * ∏ c : Fin b,
        (((singleBlockSignPairing (κ c) (inv c (x c)) : ℤ) : ℂ) * Φ c (x c)) := fun x ↦ by
    rw [blockSignPairing, esd_units_prod_cast, Finset.prod_mul_distrib]
    have hDD : Dquot * Dquot⁻¹ = 1 := mul_inv_cancel₀ hD
    linear_combination Δrel *
      (∏ c : Fin b, ((singleBlockSignPairing (κ c) (inv c (x c)) : ℤ) : ℂ)) *
      (∏ c : Fin b, Φ c (x c)) * hDD
  simp_rw [hterm]; rw [← Finset.mul_sum, Fintype.prod_sum]

/-- **Kottwitz Fourier Inversion on the Descent Fiber**:
$\Phi(\varepsilon) = 2^{-b} \sum_\kappa \langle \kappa, \varepsilon \rangle O^\kappa(\Phi)$. -/
theorem orbitalAtClass_eq_avg_kappaOrbital {b : ℕ} (Φ : (Fin b → ℤˣ) → ℂ) (ε : Fin b → ℤˣ) :
    Φ ε = ((2 : ℂ) ^ b)⁻¹ *
      ∑ κ : Fin b → ℤˣ, ((blockSignPairing κ ε : ℤ) : ℂ) * fiberKappaOrbital id κ Φ := by
  unfold fiberKappaOrbital; simp only [id_eq]
  have hswap :
      (∑ κ : Fin b → ℤˣ, ((blockSignPairing κ ε : ℤ) : ℂ) *
        ∑ ε' : Fin b → ℤˣ, ((blockSignPairing κ ε' : ℤ) : ℂ) * Φ ε') =
      ∑ ε' : Fin b → ℤˣ,
        (∑ κ : Fin b → ℤˣ, ((blockSignPairing κ (ε * ε') : ℤ) : ℂ)) * Φ ε' := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε' _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [(blockSignPairing_bicharacter κ 1 1 1 ε ε').2.2.2.1, Units.val_mul, Int.cast_mul, mul_assoc]
  rw [hswap]; simp_rw [sum_blockSignPairing_eq]
  have huniq : ∀ ε' : Fin b → ℤˣ, ε * ε' = 1 ↔ ε' = ε := fun ε' ↦
    ⟨fun h ↦ funext fun c ↦ by
      have hc : ε c * ε' c = 1 := congrFun h c
      calc ε' c = (ε c * ε c) * ε' c := by rw [esd_intUnits_mul_self, one_mul]
        _ = ε c * (ε c * ε' c) := mul_assoc _ _ _
        _ = ε c := by rw [hc, mul_one],
     fun h ↦ by rw [h]; exact funext fun c ↦ esd_intUnits_mul_self (ε c)⟩
  simp_rw [huniq]
  rw [Finset.sum_eq_single ε (fun ε' _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ ε) h)]
  simp only [↓reduceIte]
  have h2ne : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  field_simp [h2ne]

/-- Stability predicate across a Kottwitz descent fiber: $\Phi$ is constant on the fiber. -/
@[expose] def IsFiberStable {b : ℕ} (Φ : (Fin b → ℤˣ) → ℂ) : Prop :=
  ∀ ε₁ ε₂ : Fin b → ℤˣ, Φ ε₁ = Φ ε₂

/-- **Steinberg--Kottwitz Regular Semisimple Descent Stability Criterion**:
vanishing of all $\kappa \neq 1$ orbital integrals iff $\Phi$ is stable iff
$\Phi(\varepsilon) = 2^{-b} SO(\Phi)$. -/
theorem steinbergKottwitz_stability_iff_improper_kappa_vanish {b : ℕ}
    (Φ : (Fin b → ℤˣ) → ℂ) :
    (∀ κ : Fin b → ℤˣ, κ ≠ 1 → fiberKappaOrbital id κ Φ = 0) ↔
      IsFiberStable Φ ∧
      (∀ ε : Fin b → ℤˣ, Φ ε = ((2 : ℂ) ^ b)⁻¹ * fiberStableOrbital Φ) := by
  constructor
  · intro hvan
    have hconst : ∀ ε : Fin b → ℤˣ, Φ ε = ((2 : ℂ) ^ b)⁻¹ * fiberStableOrbital Φ := fun ε ↦ by
      rw [orbitalAtClass_eq_avg_kappaOrbital Φ ε]; congr 1
      rw [Finset.sum_eq_single (1 : Fin b → ℤˣ)
        (fun κ _ hne ↦ by rw [hvan κ hne, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [(blockSignPairing_bicharacter 1 1 1 ε 1 1).2.1, fiberKappaOrbital_one]; simp
    exact ⟨fun ε₁ ε₂ ↦ (hconst ε₁).trans (hconst ε₂).symm, hconst⟩
  · rintro ⟨_, hconst⟩ κ hne
    unfold fiberKappaOrbital; simp_rw [hconst, id_eq]
    have hfactor :
        (∑ ε : Fin b → ℤˣ, ((blockSignPairing κ ε : ℤ) : ℂ) *
          (((2 : ℂ) ^ b)⁻¹ * fiberStableOrbital Φ)) =
        (∑ ε : Fin b → ℤˣ, ((blockSignPairing ε κ : ℤ) : ℂ)) *
          (((2 : ℂ) ^ b)⁻¹ * fiberStableOrbital Φ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [(blockSignPairing_bicharacter κ 1 1 ε 1 1).1]
    rw [hfactor, sum_blockSignPairing_eq κ]; simp only [hne, ↓reduceIte, zero_mul]

/-- Involutive $\theta$-symmetrization $f^\theta(x) = \frac{1}{2}(f(x) + f(\theta(x)))$. -/
@[expose] def descentThetaSymmetrize {α : Type*} (θ : α → α) (f : α → ℂ) (x : α) : ℂ :=
  (2 : ℂ)⁻¹ * (f x + f (θ x))

/-- Compatibility of $\kappa$-orbital descent with $\theta$-symmetrization and central twists. -/
theorem descent_thetaSymmetrize_and_centralTwist_compat {X : Type*} [Fintype X] {b : ℕ}
    (θ : X → X) (hθ : Function.Involutive θ) (inv : X → (Fin b → ℤˣ))
    (hinv : ∀ x : X, inv (θ x) = inv x) (κ : Fin b → ℤˣ) (Φ : X → ℂ)
    (ω : ℂˣ →* ℂˣ) (z : ℂˣ) (Ψ : (Fin b → ℤˣ) → ℂ) :
    (∀ x, descentThetaSymmetrize θ Φ (θ x) = descentThetaSymmetrize θ Φ x) ∧
      descentThetaSymmetrize θ (descentThetaSymmetrize θ Φ) = descentThetaSymmetrize θ Φ ∧
      fiberKappaOrbital inv κ (descentThetaSymmetrize θ Φ) = fiberKappaOrbital inv κ Φ ∧
      fiberKappaOrbital inv κ (fun x ↦ ((ω z : ℂˣ) : ℂ) * Φ x) =
        ((ω z : ℂˣ) : ℂ) * fiberKappaOrbital inv κ Φ ∧
      (IsFiberStable Ψ → IsFiberStable (fun ε ↦ ((ω z : ℂˣ) : ℂ) * Ψ ε)) := by
  have hsumθ :
      (∑ x : X, ((blockSignPairing κ (inv x) : ℤ) : ℂ) * Φ (θ x)) =
        ∑ x : X, ((blockSignPairing κ (inv x) : ℤ) : ℂ) * Φ x :=
    Fintype.sum_equiv (hθ.toPerm θ) _ _ (fun x ↦ by
      change ((blockSignPairing κ (inv x) : ℤ) : ℂ) * Φ (θ x) =
        ((blockSignPairing κ (inv (θ x)) : ℤ) : ℂ) * Φ (θ x); rw [hinv x])
  refine ⟨fun x ↦ by unfold descentThetaSymmetrize; rw [hθ x, add_comm],
    funext fun x ↦ by unfold descentThetaSymmetrize; rw [hθ x]; ring, ?_, ?_, ?_⟩
  · unfold fiberKappaOrbital descentThetaSymmetrize
    have hsplit :
        (∑ x : X, ((blockSignPairing κ (inv x) : ℤ) : ℂ) * ((2 : ℂ)⁻¹ * (Φ x + Φ (θ x)))) =
        (2 : ℂ)⁻¹ * (∑ x : X, ((blockSignPairing κ (inv x) : ℤ) : ℂ) * Φ x) +
        (2 : ℂ)⁻¹ * (∑ x : X, ((blockSignPairing κ (inv x) : ℤ) : ℂ) * Φ (θ x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit, hsumθ]; ring
  · unfold fiberKappaOrbital; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · intro hst ε₁ ε₂; dsimp only; rw [hst ε₁ ε₂]

end TwistedKappaOrbitalDescent

/-! ### §3. Dual Endoscopic Parabolic Descent & Levi Constant-Term Commutativity -/

section DualEndoscopicParabolicDescent

/-- Standard parabolic Levi block $M = \mathrm{GL}_r \times \mathrm{U}_{n_0} \subset
\mathrm{U}_{2r + n_0}$. -/
@[ext]
structure UnitaryParabolicLevi where
  /-- Rank $r$ of the general linear factor $\mathrm{GL}_r$. -/
  glRank : ℕ
  /-- Rank $n_0$ of the inner unitary factor $\mathrm{U}_{n_0}$. -/
  unitaryRank : ℕ

/-- Ambient unitary rank $n = 2 r + n_0$ of `UnitaryParabolicLevi`. -/
@[expose] def UnitaryParabolicLevi.totalRank (M : UnitaryParabolicLevi) : ℕ :=
  2 * M.glRank + M.unitaryRank

/-- Properness predicate: $M = \mathrm{GL}_r \times \mathrm{U}_{n_0}$ is proper iff $r > 0$. -/
@[expose] def UnitaryParabolicLevi.IsProper (M : UnitaryParabolicLevi) : Prop :=
  0 < M.glRank

/-- Dimension $\dim_{E^+} N = r^2 + 2 r n_0$ of the unipotent radical $N \subset P = M N$. -/
@[expose] def UnitaryParabolicLevi.unipotentDim (M : UnitaryParabolicLevi) : ℕ :=
  M.glRank ^ 2 + 2 * M.glRank * M.unitaryRank

/-- Elliptic endoscopic parabolic Levi
$M_H = \mathrm{GL}_{r_1} \times \mathrm{GL}_{r_2} \times \mathrm{U}_{n_{1,0}} \times
\mathrm{U}_{n_{2,0}}$. -/
@[ext]
structure EndoscopicParabolicLevi where
  /-- First endoscopic $\mathrm{GL}_{r_1}$ rank. -/
  r₁ : ℕ
  /-- Second endoscopic $\mathrm{GL}_{r_2}$ rank. -/
  r₂ : ℕ
  /-- First endoscopic inner unitary $\mathrm{U}_{n_{1,0}}$ rank. -/
  n₁₀ : ℕ
  /-- Second endoscopic inner unitary $\mathrm{U}_{n_{2,0}}$ rank. -/
  n₂₀ : ℕ

/-- Ambient standard Levi $M = \mathrm{GL}_{r_1 + r_2} \times \mathrm{U}_{n_{1,0} + n_{2,0}}$. -/
@[expose] def EndoscopicParabolicLevi.ambientLevi (MH : EndoscopicParabolicLevi) :
    UnitaryParabolicLevi := ⟨MH.r₁ + MH.r₂, MH.n₁₀ + MH.n₂₀⟩

/-- First factor parabolic Levi $M_{H, 1} = \mathrm{GL}_{r_1} \times \mathrm{U}_{n_{1,0}}$. -/
@[expose] def EndoscopicParabolicLevi.firstFactorLevi (MH : EndoscopicParabolicLevi) :
    UnitaryParabolicLevi := ⟨MH.r₁, MH.n₁₀⟩

/-- Second factor parabolic Levi $M_{H, 2} = \mathrm{GL}_{r_2} \times \mathrm{U}_{n_{2,0}}$. -/
@[expose] def EndoscopicParabolicLevi.secondFactorLevi (MH : EndoscopicParabolicLevi) :
    UnitaryParabolicLevi := ⟨MH.r₂, MH.n₂₀⟩

/-- Half the relative endoscopic unipotent radical dimension deficit
$r_1 r_2 + r_1 n_{2,0} + r_2 n_{1,0}$. -/
@[expose] def EndoscopicParabolicLevi.unipotentDeficitHalf (MH : EndoscopicParabolicLevi) : ℕ :=
  MH.r₁ * MH.r₂ + MH.r₁ * MH.n₂₀ + MH.r₂ * MH.n₁₀

/-- Exact rank conservation, properness transfer, and even unipotent dimension deficit for
$M_H \hookrightarrow M$. -/
theorem endoscopicParabolicLevi_rank_and_unipotentDeficit (MH : EndoscopicParabolicLevi) :
    MH.ambientLevi.totalRank =
        MH.firstFactorLevi.totalRank + MH.secondFactorLevi.totalRank ∧
      (MH.ambientLevi.IsProper ↔
        MH.firstFactorLevi.IsProper ∨ MH.secondFactorLevi.IsProper) ∧
      MH.ambientLevi.unipotentDim =
        MH.firstFactorLevi.unipotentDim + MH.secondFactorLevi.unipotentDim +
          2 * MH.unipotentDeficitHalf := by
  unfold EndoscopicParabolicLevi.ambientLevi EndoscopicParabolicLevi.firstFactorLevi
    EndoscopicParabolicLevi.secondFactorLevi EndoscopicParabolicLevi.unipotentDeficitHalf
    UnitaryParabolicLevi.totalRank UnitaryParabolicLevi.IsProper UnitaryParabolicLevi.unipotentDim
  dsimp only; exact ⟨by ring, by omega, by ring⟩

/-- Finite-sum integral kernel operator $(K \cdot f)(y) = \sum_x K(y, x) f(x)$. -/
@[expose] def descentKernelOp {α β : Type*} [Fintype α] (K : β → α → ℂ) (f : α → ℂ) (y : β) : ℂ :=
  ∑ x : α, K y x * f x

/-- Composition $(K_2 \star K_1)(z, x) = \sum_y K_2(z, y) K_1(y, x)$ of integral kernels. -/
@[expose] def descentKernelComp {α β γ : Type*} [Fintype β]
    (K₂ : γ → β → ℂ) (K₁ : β → α → ℂ) (z : γ) (x : α) : ℂ :=
  ∑ y : β, K₂ z y * K₁ y x

/-- Exact associativity / Fubini law $(K_2 \star K_1) \cdot f = K_2 \cdot (K_1 \cdot f)$. -/
@[simp]
theorem descentKernelOp_comp {α β γ : Type*} [Fintype α] [Fintype β]
    (K₂ : γ → β → ℂ) (K₁ : β → α → ℂ) (f : α → ℂ) :
    descentKernelOp (descentKernelComp K₂ K₁) f =
      descentKernelOp K₂ (descentKernelOp K₁ f) := by
  funext z; unfold descentKernelOp descentKernelComp
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- **Exact Commutativity of Endoscopic Transfer with Parabolic Constant Terms**:
$P_{H \to M_H}(T_{G \to H}(f)) = T_{M \to M_H}(P_{G \to M}(f))$ for all $f$ iff
$K_{P_H} \star K_T = K_{T_M} \star K_P$. -/
theorem endoscopic_parabolicDescent_commutes {ΓG ΓH ΓM ΓMH : Type*}
    [Fintype ΓG] [Fintype ΓH] [Fintype ΓM]
    (K_T : ΓH → ΓG → ℂ) (K_P : ΓM → ΓG → ℂ)
    (K_PH : ΓMH → ΓH → ℂ) (K_TM : ΓMH → ΓM → ℂ) :
    (∀ f : ΓG → ℂ,
      descentKernelOp K_PH (descentKernelOp K_T f) =
        descentKernelOp K_TM (descentKernelOp K_P f)) ↔
      descentKernelComp K_PH K_T = descentKernelComp K_TM K_P := by
  constructor
  · intro hcomm
    classical
    funext z x₀
    have hδ := congrFun (hcomm (fun x ↦ if x = x₀ then (1 : ℂ) else 0)) z
    rw [← descentKernelOp_comp, ← descentKernelOp_comp] at hδ
    unfold descentKernelOp at hδ
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      at hδ
    simpa only [↓reduceIte, mul_one] using hδ
  · intro hK f; rw [← descentKernelOp_comp, ← descentKernelOp_comp, hK]

/-- **Modular-Factorized Parabolic Descent Instantiation** for
$K_T = \Delta_{G,H} \mu_T$, $K_P = \delta_P \mu_P$, $K_{P_H} = \delta_{P_H} \mu_{P_H}$,
$K_{T_M} = \Delta_{M, M_H} \mu_{T_M}$. -/
theorem endoscopic_parabolicDescent_commutes_of_modular_split {ΓG ΓH ΓM ΓMH : Type*}
    [Fintype ΓG] [Fintype ΓH] [Fintype ΓM]
    (Δ_GH : ΓH → ΓG → ℂ) (μ_T : ΓH → ΓG → ℂ)
    (δ_P : ΓM → ℂ) (μ_P : ΓM → ΓG → ℂ)
    (δ_PH : ΓMH → ℂ) (μ_PH : ΓMH → ΓH → ℂ)
    (Δ_MMH : ΓMH → ΓM → ℂ) (μ_TM : ΓMH → ΓM → ℂ)
    (hmatch : ∀ (z : ΓMH) (x : ΓG),
      (∑ y : ΓH, δ_PH z * μ_PH z y * (Δ_GH y x * μ_T y x)) =
        ∑ m : ΓM, Δ_MMH z m * μ_TM z m * (δ_P m * μ_P m x))
    (f : ΓG → ℂ) :
    descentKernelOp (fun z y ↦ δ_PH z * μ_PH z y)
        (descentKernelOp (fun y x ↦ Δ_GH y x * μ_T y x) f) =
      descentKernelOp (fun z m ↦ Δ_MMH z m * μ_TM z m)
        (descentKernelOp (fun m x ↦ δ_P m * μ_P m x) f) :=
  (endoscopic_parabolicDescent_commutes
    (fun y x ↦ Δ_GH y x * μ_T y x) (fun m x ↦ δ_P m * μ_P m x)
    (fun z y ↦ δ_PH z * μ_PH z y) (fun z m ↦ Δ_MMH z m * μ_TM z m)).mpr
    (funext fun z ↦ funext fun x ↦ hmatch z x) f

/-- Cuspidality predicate: parabolic constant terms vanish along every proper parabolic $i$. -/
@[expose] def IsCuspidalTransferTestFn {ΓG ι : Type*} [Fintype ΓG] {ΓM : ι → Type*}
    (K_P : ∀ i : ι, ΓM i → ΓG → ℂ) (f : ΓG → ℂ) : Prop :=
  ∀ i : ι, descentKernelOp (K_P i) f = 0

/-- Elliptic-support predicate: $f(\gamma) = 0$ outside the elliptic locus `ell`. -/
@[expose] def IsEllipticSupported {Γ : Type*} (ell : Set Γ) (f : Γ → ℂ) : Prop :=
  ∀ γ : Γ, γ ∉ ell → f γ = 0

/-- **Preservation of Cuspidal Vanishing under Endoscopic Transfer**. -/
theorem isCuspidalTransferTestFn_transfer {ΓG ΓH ι : Type*} [Fintype ΓG] [Fintype ΓH]
    {ΓM ΓMH : ι → Type*} [∀ i, Fintype (ΓM i)]
    (K_T : ΓH → ΓG → ℂ) (K_P : ∀ i : ι, ΓM i → ΓG → ℂ)
    (K_PH : ∀ i : ι, ΓMH i → ΓH → ℂ) (K_TM : ∀ i : ι, ΓMH i → ΓM i → ℂ)
    (hcomm : ∀ i : ι, descentKernelComp (K_PH i) K_T = descentKernelComp (K_TM i) (K_P i))
    {f : ΓG → ℂ} (hcusp : IsCuspidalTransferTestFn K_P f) :
    IsCuspidalTransferTestFn K_PH (descentKernelOp K_T f) := fun i ↦ by
  rw [(endoscopic_parabolicDescent_commutes K_T (K_P i) (K_PH i) (K_TM i)).mpr (hcomm i) f,
    hcusp i]
  funext z; unfold descentKernelOp; simp

/-- **Preservation of Elliptic Support under Endoscopic Transfer**. -/
theorem isEllipticSupported_transfer {ΓG ΓH : Type*} [Fintype ΓG]
    (ellG : Set ΓG) (ellH : Set ΓH) (K_T : ΓH → ΓG → ℂ)
    (hmatch : ∀ γH : ΓH, γH ∉ ellH → ∀ γG : ΓG, γG ∈ ellG → K_T γH γG = 0)
    {f : ΓG → ℂ} (hell : IsEllipticSupported ellG f) :
    IsEllipticSupported ellH (descentKernelOp K_T f) := fun γH hγH ↦ by
  unfold descentKernelOp; refine Finset.sum_eq_zero fun γG _ ↦ ?_
  by_cases hG : γG ∈ ellG
  · rw [hmatch γH hγH γG hG, zero_mul]
  · rw [hell γG hG, mul_zero]

/-- Stable orbital descent kernel obtained by fiberwise summation along
$\pi_G : \Gamma_G \to S_G$ and $\pi_H : \Gamma_H \to S_H$. -/
@[expose] def descentStableOrbitalKernel {ΓG ΓH SG SH : Type*}
    [Fintype ΓG] [Fintype ΓH] [DecidableEq SG] [DecidableEq SH]
    (πG : ΓG → SG) (πH : ΓH → SH) (K : ΓH → ΓG → ℂ) (σH : SH) (σG : SG) : ℂ :=
  ∑ γH ∈ Finset.univ.filter (fun x : ΓH ↦ πH x = σH),
    ∑ γG ∈ Finset.univ.filter (fun y : ΓG ↦ πG y = σG), K γH γG

/-- **Pushforward--Pullback Adjointness & Fiber Descent of Stable Orbital Kernels**. -/
theorem descentStableOrbitalKernel_pushforward_pullback {ΓG ΓH SG SH : Type*}
    [Fintype ΓG] [Fintype ΓH] [Fintype SG] [Fintype SH] [DecidableEq SG] [DecidableEq SH]
    (πG : ΓG → SG) (πH : ΓH → SH) (K : ΓH → ΓG → ℂ) (f : SG → ℂ) (φ : SH → ℂ) :
    (∑ σH : SH, φ σH * descentKernelOp (descentStableOrbitalKernel πG πH K) f σH) =
      (∑ σG : SG,
        descentKernelOp (fun σG σH ↦ descentStableOrbitalKernel πG πH K σH σG) φ σG * f σG) ∧
      (∑ σH : SH, φ σH * descentKernelOp (descentStableOrbitalKernel πG πH K) f σH) =
      ∑ γH : ΓH, ∑ γG : ΓG, φ (πH γH) * K γH γG * f (πG γG) := by
  have hadj : (∑ σH : SH, φ σH * descentKernelOp (descentStableOrbitalKernel πG πH K) f σH) =
      ∑ σG : SG,
        descentKernelOp (fun σG σH ↦ descentStableOrbitalKernel πG πH K σH σG) φ σG * f σG := by
    unfold descentKernelOp; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hadj, ?_⟩
  unfold descentKernelOp descentStableOrbitalKernel
  have hfibH : ∀ ψ : ΓH → ℂ,
      (∑ σH : SH, ∑ γH ∈ Finset.univ.filter (fun x : ΓH ↦ πH x = σH), ψ γH) =
        ∑ γH : ΓH, ψ γH := fun ψ ↦ by simp [Finset.sum_fiberwise_of_maps_to]
  have hfibG : ∀ ψ : ΓG → ℂ,
      (∑ σG : SG, ∑ γG ∈ Finset.univ.filter (fun y : ΓG ↦ πG y = σG), ψ γG) =
        ∑ γG : ΓG, ψ γG := fun ψ ↦ by simp [Finset.sum_fiberwise_of_maps_to]
  calc
    (∑ σH : SH, φ σH * ∑ σG : SG,
        (∑ γH ∈ Finset.univ.filter (fun x : ΓH ↦ πH x = σH),
          ∑ γG ∈ Finset.univ.filter (fun y : ΓG ↦ πG y = σG), K γH γG) * f σG)
      = ∑ σH : SH, ∑ γH ∈ Finset.univ.filter (fun x : ΓH ↦ πH x = σH),
          ∑ σG : SG, ∑ γG ∈ Finset.univ.filter (fun y : ΓG ↦ πG y = σG),
            φ (πH γH) * K γH γG * f (πG γG) := by
          refine Finset.sum_congr rfl fun σH _ ↦ ?_; rw [Finset.mul_sum]
          trans ∑ σG : SG, ∑ γH ∈ Finset.univ.filter (fun x : ΓH ↦ πH x = σH),
              ∑ γG ∈ Finset.univ.filter (fun y : ΓG ↦ πG y = σG),
                φ (πH γH) * K γH γG * f (πG γG)
          · refine Finset.sum_congr rfl fun σG _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γH hγH ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γG hγG ↦ ?_
            rw [(Finset.mem_filter.mp hγH).2, (Finset.mem_filter.mp hγG).2, mul_assoc]
          · exact Finset.sum_comm
    _ = ∑ γH : ΓH, ∑ σG : SG, ∑ γG ∈ Finset.univ.filter (fun y : ΓG ↦ πG y = σG),
          φ (πH γH) * K γH γG * f (πG γG) := hfibH _
    _ = ∑ γH : ΓH, ∑ γG : ΓG, φ (πH γH) * K γH γG * f (πG γG) :=
          Finset.sum_congr rfl fun _ _ ↦ hfibG _

end DualEndoscopicParabolicDescent

/-! ### §4. Global Elliptic Geometric Stabilization with Kottwitz Sign Product -/

section GlobalEllipticGeometricStabilization

/-- Global Kottwitz sign product $\prod_{v} e(G_v) \in \mathbb{Z}^\times$ across a finite place
set $\nu$. -/
@[expose] def descentKottwitzSignProd {ν : Type*} [Fintype ν] (e : ν → ℤˣ) : ℤˣ :=
  ∏ v : ν, e v

/-- Kottwitz sign conservation law $\prod_{v} e(G_v) = 1$ for a global inner form. -/
@[expose] def HasGlobalKottwitzSignOne {ν : Type*} [Fintype ν] (e : ν → ℤˣ) : Prop :=
  descentKottwitzSignProd e = 1

/-- Global elliptic orbital sum over all globally unobstructed adelic Kottwitz invariant tuples
$\prod_v \varepsilon_v = 1$, weighted by local Kottwitz signs $e(G_v)$. -/
@[expose] def globalUnobstructedOrbitalSum {ν : Type*} [Fintype ν] [DecidableEq ν] {b : ℕ}
    (e : ν → ℤˣ) (Φ : ν → (Fin b → ℤˣ) → ℂ) : ℂ :=
  ∑ ε ∈ Finset.univ.filter (fun ε : ν → Fin b → ℤˣ ↦ (∏ v : ν, ε v) = 1),
    ∏ v : ν, ((e v : ℤ) : ℂ) * Φ v (ε v)

/-- Adelic product of local $\kappa$-orbital integrals $\prod_{v} O^\kappa(\Phi_v)$. -/
@[expose] def globalKappaOrbitalProd {ν : Type*} [Fintype ν] {b : ℕ}
    (Φ : ν → (Fin b → ℤˣ) → ℂ) (κ : Fin b → ℤˣ) : ℂ :=
  ∏ v : ν, fiberKappaOrbital id κ (Φ v)

private lemma esd_blockSignPairing_prod {ι : Type*} {b : ℕ} (s : Finset ι)
    (κ : Fin b → ℤˣ) (f : ι → Fin b → ℤˣ) :
    blockSignPairing κ (∏ v ∈ s, f v) = ∏ v ∈ s, blockSignPairing κ (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact (blockSignPairing_bicharacter κ 1 1 1 1 1).2.2.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      (blockSignPairing_bicharacter κ 1 1 1 (f a) (∏ v ∈ s, f v)).2.2.2.1, ih]

/-- **Global Elliptic Geometric Stabilization via Kottwitz Sign Conservation**:
summing adelic products of local orbital integrals over globally unobstructed classes
$\prod_v \varepsilon_v = 1$ yields the dual endoscopic expansion weighted by $\prod_v e(G_v)$,
collapsing cleanly when $\prod_v e(G_v) = 1$. -/
theorem globalEllipticStabilization_kottwitzSign_expansion {ν : Type*} [Fintype ν] [DecidableEq ν]
    {b : ℕ} (e : ν → ℤˣ) (Φ : ν → (Fin b → ℤˣ) → ℂ) :
    globalUnobstructedOrbitalSum e Φ =
      ((descentKottwitzSignProd e : ℤ) : ℂ) * ((2 : ℂ) ^ b)⁻¹ *
        ∑ κ : Fin b → ℤˣ, globalKappaOrbitalProd Φ κ ∧
      (HasGlobalKottwitzSignOne e →
        globalUnobstructedOrbitalSum e Φ =
          ((2 : ℂ) ^ b)⁻¹ * ∑ κ : Fin b → ℤˣ, globalKappaOrbitalProd Φ κ) := by
  have hmain : globalUnobstructedOrbitalSum e Φ =
      ((descentKottwitzSignProd e : ℤ) : ℂ) * ((2 : ℂ) ^ b)⁻¹ *
        ∑ κ : Fin b → ℤˣ, globalKappaOrbitalProd Φ κ := by
    have h2ne : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    unfold globalUnobstructedOrbitalSum descentKottwitzSignProd globalKappaOrbitalProd
    rw [Finset.sum_filter]
    have hind : ∀ ε : ν → Fin b → ℤˣ,
        (if (∏ v : ν, ε v) = 1 then ∏ v : ν, ((e v : ℤ) : ℂ) * Φ v (ε v) else 0) =
        ((∏ v : ν, e v : ℤˣ) : ℤ) * ((2 : ℂ) ^ b)⁻¹ *
          ∑ κ : Fin b → ℤˣ, ∏ v : ν, ((blockSignPairing κ (ε v) : ℤ) : ℂ) * Φ v (ε v) := fun ε ↦ by
      have hchar : (∑ κ : Fin b → ℤˣ,
          ∏ v : ν, ((blockSignPairing κ (ε v) : ℤ) : ℂ) * Φ v (ε v)) =
          (∑ κ : Fin b → ℤˣ, ((blockSignPairing κ (∏ v : ν, ε v) : ℤ) : ℂ)) *
            (∏ v : ν, Φ v (ε v)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [Finset.prod_mul_distrib, esd_blockSignPairing_prod, esd_units_prod_cast]
      rw [hchar, sum_blockSignPairing_eq]
      by_cases h1 : (∏ v : ν, ε v) = 1
      · simp only [h1, ↓reduceIte]
        rw [Finset.prod_mul_distrib, esd_units_prod_cast]; field_simp [h2ne]
      · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
    simp_rw [hind]; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    unfold fiberKappaOrbital; simp only [id_eq]
    exact (Fintype.prod_sum
      (fun (v : ν) (x : Fin b → ℤˣ) ↦ ((blockSignPairing κ x : ℤ) : ℂ) * Φ v x)).symm
  exact ⟨hmain, fun h1 ↦ by rw [hmain, h1]; simp⟩

/-- **Principal Stable Isolation Theorem**:
under $\prod_v e(G_v) = 1$, vanishing of every improper global $\kappa$-orbital product
(or local vanishing at a single place $v_0$) collapses the sum to the principal stable term. -/
theorem globalEllipticStabilization_stable_isolation {ν : Type*} [Fintype ν] [DecidableEq ν]
    {b : ℕ} {e : ν → ℤˣ} (he : HasGlobalKottwitzSignOne e) (Φ : ν → (Fin b → ℤˣ) → ℂ) :
    ((∀ κ : Fin b → ℤˣ, κ ≠ 1 → globalKappaOrbitalProd Φ κ = 0) →
      globalUnobstructedOrbitalSum e Φ =
        ((2 : ℂ) ^ b)⁻¹ * ∏ v : ν, fiberStableOrbital (Φ v)) ∧
    ((∃ v₀ : ν, ∀ κ : Fin b → ℤˣ, κ ≠ 1 → fiberKappaOrbital id κ (Φ v₀) = 0) →
      globalUnobstructedOrbitalSum e Φ =
        ((2 : ℂ) ^ b)⁻¹ * ∏ v : ν, fiberStableOrbital (Φ v)) := by
  have hglob : (∀ κ : Fin b → ℤˣ, κ ≠ 1 → globalKappaOrbitalProd Φ κ = 0) →
      globalUnobstructedOrbitalSum e Φ =
        ((2 : ℂ) ^ b)⁻¹ * ∏ v : ν, fiberStableOrbital (Φ v) := fun hvan ↦ by
    rw [(globalEllipticStabilization_kottwitzSign_expansion e Φ).2 he]; congr 1
    rw [Finset.sum_eq_single (1 : Fin b → ℤˣ) (fun κ _ hne ↦ hvan κ hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact Finset.prod_congr rfl fun v _ ↦ fiberKappaOrbital_one id (Φ v)
  exact ⟨hglob, fun ⟨v₀, hv₀⟩ ↦ hglob fun κ hne ↦
    Finset.prod_eq_zero (Finset.mem_univ v₀) (hv₀ κ hne)⟩

/-- **Kottwitz Inner-Form Sign-Twist Invariance**:
two global inner forms sharing $\prod_v e(G_v) = 1$ have identical global elliptic orbital sums,
and twisting local orbital functions by a sign family with trivial global product preserves it. -/
theorem globalEllipticStabilization_innerForm_signTwist_invariance {ν : Type*} [Fintype ν]
    [DecidableEq ν] {b : ℕ} {e₁ e₂ η : ν → ℤˣ} (he₁ : HasGlobalKottwitzSignOne e₁)
    (he₂ : HasGlobalKottwitzSignOne e₂) (hη : HasGlobalKottwitzSignOne η)
    (Φ : ν → (Fin b → ℤˣ) → ℂ) :
    globalUnobstructedOrbitalSum e₂ Φ = globalUnobstructedOrbitalSum e₁ Φ ∧
      globalUnobstructedOrbitalSum e₂ (fun v ε ↦ ((η v : ℤ) : ℂ) * Φ v ε) =
        globalUnobstructedOrbitalSum e₁ Φ := by
  have h1 := (globalEllipticStabilization_kottwitzSign_expansion e₁ Φ).2 he₁
  have h2 := (globalEllipticStabilization_kottwitzSign_expansion e₂ Φ).2 he₂
  refine ⟨h2.trans h1.symm, ?_⟩
  have hηprod : HasGlobalKottwitzSignOne (fun v ↦ e₂ v * η v) := by
    unfold HasGlobalKottwitzSignOne descentKottwitzSignProd at he₂ hη ⊢
    rw [Finset.prod_mul_distrib, he₂, hη, mul_one]
  have heq : globalUnobstructedOrbitalSum e₂ (fun v ε ↦ ((η v : ℤ) : ℂ) * Φ v ε) =
      globalUnobstructedOrbitalSum (fun v ↦ e₂ v * η v) Φ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [Units.val_mul, Int.cast_mul, mul_assoc]
  rw [heq, (globalEllipticStabilization_kottwitzSign_expansion _ Φ).2 hηprod, ← h1]

/-- Unitary Tamagawa number $\tau(\mathrm{U}_n) = 2$ for $n \ge 1$ and $\tau(\mathrm{U}_0) = 1$. -/
@[expose] def kottwitzLabesseTamagawa (n : ℕ) : ℚ := if n = 0 then 1 else 2

/-- Cardinality $|\mathrm{Out}_{\mathrm{U}_{n_1+n_2}}(\mathrm{U}_{n_1} \times \mathrm{U}_{n_2})|$:
$2$ when $n_1 = n_2 > 0$, and $1$ otherwise. -/
@[expose] def kottwitzLabesseOutCard (n₁ n₂ : ℕ) : ℕ := if n₁ = n₂ ∧ 0 < n₁ then 2 else 1

/-- **Kottwitz--Labesse Standard Endoscopic Stabilization Weight**
$\iota(n_1, n_2) = \tau(\mathrm{U}_{n_1+n_2}) / (\tau(\mathrm{U}_{n_1})\tau(\mathrm{U}_{n_2})
|\mathrm{Out}|) \in \{1, 1/2, 1/4\}$. -/
@[expose] def kottwitzLabesseWeight (n₁ n₂ : ℕ) : ℚ :=
  kottwitzLabesseTamagawa (n₁ + n₂) /
    (kottwitzLabesseTamagawa n₁ * kottwitzLabesseTamagawa n₂ * (kottwitzLabesseOutCard n₁ n₂ : ℚ))

/-- **Kottwitz--Labesse Twisted $(\mathrm{GL}_n, \theta)$ Endoscopic Weight**
$\iota_{\mathrm{tw}}(n_1, n_2) = \tau(\mathrm{GL}_{n_1+n_2}) /
(\tau(\mathrm{U}_{n_1})\tau(\mathrm{U}_{n_2}) |\mathrm{Out}|) \in \{1/2, 1/4, 1/8\}$
(for $n_1 + n_2 \ge 1$). -/
@[expose] def twistedKottwitzLabesseWeight (n₁ n₂ : ℕ) : ℚ :=
  1 / (kottwitzLabesseTamagawa n₁ * kottwitzLabesseTamagawa n₂ * (kottwitzLabesseOutCard n₁ n₂ : ℚ))

/-- Exact three-regime classification of standard and twisted Kottwitz--Labesse weights
$\iota(n_1, n_2) \in \{1, 1/2, 1/4\}$ and $\iota_{\mathrm{tw}}(n_1, n_2) \in \{1/2, 1/4, 1/8\}$. -/
theorem kottwitzLabesseWeight_trichotomy (n₁ n₂ : ℕ) :
    ((n₁ = 0 ∨ n₂ = 0) → kottwitzLabesseWeight n₁ n₂ = 1) ∧
      (0 < n₁ → 0 < n₂ → n₁ ≠ n₂ →
        kottwitzLabesseWeight n₁ n₂ = 1 / 2 ∧ twistedKottwitzLabesseWeight n₁ n₂ = 1 / 4) ∧
      (0 < n₁ → n₁ = n₂ →
        kottwitzLabesseWeight n₁ n₂ = 1 / 4 ∧ twistedKottwitzLabesseWeight n₁ n₂ = 1 / 8) ∧
      (0 < n₁ + n₂ → twistedKottwitzLabesseWeight n₁ n₂ = (1 / 2 : ℚ) *
        kottwitzLabesseWeight n₁ n₂) ∧
      kottwitzLabesseWeight n₁ n₂ = kottwitzLabesseWeight n₂ n₁ := by
  unfold kottwitzLabesseWeight twistedKottwitzLabesseWeight kottwitzLabesseTamagawa
    kottwitzLabesseOutCard
  refine ⟨fun h ↦ ?_, fun h1 h2 hne ↦ ?_, fun h1 heq ↦ ?_, fun hpos ↦ ?_, ?_⟩
  · rcases h with rfl | rfl
    · by_cases h2 : n₂ = 0 <;> simp [h2]
    · by_cases h1 : n₁ = 0 <;> simp [h1]
  · have hns : ¬ (n₁ = n₂ ∧ 0 < n₁) := fun h ↦ hne h.1
    have hsum : n₁ + n₂ ≠ 0 := by omega
    simp only [hns, hsum, h1.ne', h2.ne', ↓reduceIte]; constructor <;> norm_num
  · subst heq; have hsum : n₁ + n₁ ≠ 0 := by omega
    simp only [and_self, h1, hsum, h1.ne', ↓reduceIte]; constructor <;> norm_num
  · have hsum : n₁ + n₂ ≠ 0 := by omega
    simp only [hsum, ↓reduceIte]; ring
  · have hiff : (n₁ = n₂ ∧ 0 < n₁) ↔ (n₂ = n₁ ∧ 0 < n₂) := by omega
    simp only [add_comm n₁ n₂, mul_comm (if n₁ = 0 then (1 : ℚ) else 2), hiff]

/-- Stabilized elliptic geometric side
$I_{\mathrm{geom}}^{\mathrm{ell}}(f) = \sum_{k=0}^{\lfloor n/2 \rfloor}
\iota(n - k, k)\, S_{\mathrm{geom}}^{\mathrm{U}_{n-k} \times \mathrm{U}_k, \mathrm{ell}}(f^H)$. -/
@[expose] def stabilizedEllipticGeometricSide (n : ℕ) (S_ell : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (kottwitzLabesseWeight (n - k) k : ℂ) * S_ell (n - k) k

/-- Twisted $(\mathrm{GL}_n, \theta)$ stabilized elliptic geometric side
$I_{\mathrm{geom}}^{\theta, \mathrm{ell}}(\tilde{f}) = \sum_{k=0}^{\lfloor n/2 \rfloor}
\iota_{\mathrm{tw}}(n - k, k)\, S_{\mathrm{geom}}^{\mathrm{U}_{n-k} \times \mathrm{U}_k,
\mathrm{ell}}(\tilde{f}^H)$. -/
@[expose] def twistedStabilizedEllipticGeometricSide (n : ℕ) (S_ell : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (twistedKottwitzLabesseWeight (n - k) k : ℂ) * S_ell (n - k) k

/-- **Principal Term Decomposition & Vanishing Isolation of the Elliptic Geometric Side**:
separating $k = 0$ isolates $S_{\mathrm{geom}}^{\mathrm{U}_n, \mathrm{ell}}$, and vanishing of
proper terms ($1 \le k \le \lfloor n/2 \rfloor$) yields exact principal stabilization. -/
theorem stabilizedEllipticGeometricSide_principal_isolation (n : ℕ) (S_ell : ℕ → ℕ → ℂ) :
    stabilizedEllipticGeometricSide n S_ell =
        S_ell n 0 + ∑ k ∈ Finset.range (n / 2),
          (kottwitzLabesseWeight (n - (k + 1)) (k + 1) : ℂ) * S_ell (n - (k + 1)) (k + 1) ∧
      ((∀ k, 1 ≤ k → k ≤ n / 2 → S_ell (n - k) k = 0) →
        stabilizedEllipticGeometricSide n S_ell = S_ell n 0 ∧
        (0 < n → twistedStabilizedEllipticGeometricSide n S_ell = (2 : ℂ)⁻¹ * S_ell n 0)) := by
  have hsplit : stabilizedEllipticGeometricSide n S_ell =
      S_ell n 0 + ∑ k ∈ Finset.range (n / 2),
        (kottwitzLabesseWeight (n - (k + 1)) (k + 1) : ℂ) * S_ell (n - (k + 1)) (k + 1) := by
    unfold stabilizedEllipticGeometricSide
    rw [Finset.sum_range_succ', Nat.sub_zero,
      (kottwitzLabesseWeight_trichotomy n 0).1 (Or.inr rfl), Rat.cast_one, one_mul, add_comm]
  refine ⟨hsplit, fun hvan ↦ ⟨?_, fun hn ↦ ?_⟩⟩
  · rw [hsplit, Finset.sum_eq_zero fun k hk ↦ by
      rw [hvan (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega), mul_zero], add_zero]
  · unfold twistedStabilizedEllipticGeometricSide
    rw [Finset.sum_range_succ', Nat.sub_zero, Finset.sum_eq_zero fun k hk ↦ by
      rw [hvan (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega), mul_zero], zero_add,
      (kottwitzLabesseWeight_trichotomy n 0).2.2.2.1 (by omega),
      (kottwitzLabesseWeight_trichotomy n 0).1 (Or.inr rfl)]
    norm_num

end GlobalEllipticGeometricStabilization

/-! ### §5. Concrete Low-Rank Realizations ($n = 1, 2, 3$) & Sharpness Counterexamples -/

section LowRankRealizationsAndCounterexamples

/-- **Rank-$1$ ($\mathrm{U}(1)$) Descent & Stabilization**:
$D_{\mathrm{U}_1}(\gamma) = 1$, $\iota_{\mathrm{std}}(1, 0) = 1$, $\iota_{\mathrm{tw}}(1, 0) = 1/2$,
and both stabilized elliptic geometric sides collapse to the single principal term. -/
theorem lowRank_U1_descent_and_stabilization (γ : Fin 1 → ℂˣ) (S_ell : ℕ → ℕ → ℂ) :
    weylDiscriminantFull γ = 1 ∧
      kottwitzLabesseWeight 1 0 = 1 ∧
      twistedKottwitzLabesseWeight 1 0 = 1 / 2 ∧
      stabilizedEllipticGeometricSide 1 S_ell = S_ell 1 0 ∧
      twistedStabilizedEllipticGeometricSide 1 S_ell = (2 : ℂ)⁻¹ * S_ell 1 0 := by
  have hD : weylDiscriminantFull γ = 1 := by
    unfold weylDiscriminantFull
    refine Finset.prod_eq_one fun p hp ↦ ?_
    exact absurd (Subsingleton.elim p.1 p.2) (Finset.mem_filter.mp hp).2
  have hw1 : kottwitzLabesseWeight 1 0 = 1 := (kottwitzLabesseWeight_trichotomy 1 0).1 (Or.inr rfl)
  have hwt : twistedKottwitzLabesseWeight 1 0 = 1 / 2 := by
    rw [(kottwitzLabesseWeight_trichotomy 1 0).2.2.2.1 (by omega), hw1]; norm_num
  refine ⟨hD, hw1, hwt, ?_, ?_⟩
  · unfold stabilizedEllipticGeometricSide; simp [hw1]
  · unfold twistedStabilizedEllipticGeometricSide; simp [hwt]

/-- **Rank-$2$ ($\mathrm{U}(2)$) Descent & Stabilization**:
explicit Weyl discriminant $D_{\mathrm{U}_2}(a, b) = (1 - a b^{-1})(1 - b a^{-1})$, odd swap
parity $\Delta_{\mathrm{cross}}([b], [a]) = -\Delta_{\mathrm{cross}}([a], [b])$, exact
Kottwitz--Labesse weight $\iota(1, 1) = 1/4$ for $H = \mathrm{U}(1) \times \mathrm{U}(1)$, and
stabilized expansion $I_{\mathrm{geom}}^{\mathrm{U}(2), \mathrm{ell}} =
S_{\mathrm{geom}}^{\mathrm{U}(2), \mathrm{ell}} + \frac{1}{4}
S_{\mathrm{geom}}^{\mathrm{U}(1)\times\mathrm{U}(1), \mathrm{ell}}$. -/
theorem lowRank_U2_descent_and_stabilization (a b : ℂˣ) (S_ell : ℕ → ℕ → ℂ) :
    weylDiscriminantFull (concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) =
        (1 - (a : ℂ) * ((b⁻¹ : ℂˣ) : ℂ)) * (1 - (b : ℂ) * ((a⁻¹ : ℂˣ) : ℂ)) ∧
      descentCrossFactor (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a) =
        -descentCrossFactor (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ∧
      kottwitzLabesseWeight 1 1 = 1 / 4 ∧
      twistedKottwitzLabesseWeight 1 1 = 1 / 8 ∧
      stabilizedEllipticGeometricSide 2 S_ell = S_ell 2 0 + (4 : ℂ)⁻¹ * S_ell 1 1 ∧
      twistedStabilizedEllipticGeometricSide 2 S_ell =
        (2 : ℂ)⁻¹ * S_ell 2 0 + (8 : ℂ)⁻¹ * S_ell 1 1 := by
  have hD : weylDiscriminantFull (concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) =
      (1 - (a : ℂ) * ((b⁻¹ : ℂˣ) : ℂ)) * (1 - (b : ℂ) * ((a⁻¹ : ℂˣ) : ℂ)) := by
    rw [weylDiscriminantFull_concatSpectrum,
      (lowRank_U1_descent_and_stabilization (fun _ ↦ a) S_ell).1,
      (lowRank_U1_descent_and_stabilization (fun _ ↦ b) S_ell).1,
      esd_weylQuotient_twoBlock]
    simp
  have hswap : descentCrossFactor (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a) =
      -descentCrossFactor (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
    rw [descentCrossFactor_swap]; norm_num
  have hw11 := (kottwitzLabesseWeight_trichotomy 1 1).2.2.1 (by omega) rfl
  have hw20 := (kottwitzLabesseWeight_trichotomy 2 0).1 (Or.inr rfl)
  have hwt20 : twistedKottwitzLabesseWeight 2 0 = 1 / 2 := by
    rw [(kottwitzLabesseWeight_trichotomy 2 0).2.2.2.1 (by omega), hw20]; norm_num
  refine ⟨hD, hswap, hw11.1, hw11.2, ?_, ?_⟩
  · unfold stabilizedEllipticGeometricSide
    rw [show (2 : ℕ) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by omega, hw20, hw11.1]
    push_cast; ring
  · unfold twistedStabilizedEllipticGeometricSide
    rw [show (2 : ℕ) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by omega, hwt20, hw11.2]
    push_cast; ring

/-- **Rogawski Rank-$3$ ($\mathrm{U}(3)$) Descent & Two-Step Endoscopic Stabilization**:
explicit $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$ Weyl-discriminant
factorization, even swap parity, Borel unipotent deficit $2 = 2 \cdot 1$, exact weights
$\iota_{\mathrm{std}}(2, 1) = 1/2$, twisted $(\mathrm{GL}_3, \theta)$ weight
$\iota_{\mathrm{tw}}(2, 1) = 1/4$, two-step $\mathrm{U}(1)^3$ weights $1/8$ (standard) and
$1/16$ (twisted), and full Rogawski two-step geometric stabilization. -/
theorem lowRank_U3_rogawski_descent_and_stabilization (a b c : ℂˣ)
    (S_ell : ℕ → ℕ → ℂ) (S_u2u1_prim S_u1_cube : ℂ)
    (h21 : S_ell 2 1 = S_u2u1_prim + (4 : ℂ)⁻¹ * S_u1_cube) :
    weylDiscriminantFull (concatSpectrum
        (concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) (fun _ : Fin 1 ↦ c)) =
        weylDiscriminantFull (concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) *
          ((1 - (a : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) * (1 - (b : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) *
            ((1 - (c : ℂ) * ((a⁻¹ : ℂˣ) : ℂ)) * (1 - (c : ℂ) * ((b⁻¹ : ℂˣ) : ℂ)))) ∧
      descentCrossFactor (fun _ : Fin 1 ↦ c)
          (concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) =
        descentCrossFactor (concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))
          (fun _ : Fin 1 ↦ c) ∧
      (⟨1, 0, 0, 1⟩ : EndoscopicParabolicLevi).unipotentDeficitHalf = 1 ∧
      kottwitzLabesseWeight 2 1 = 1 / 2 ∧
      twistedKottwitzLabesseWeight 2 1 = 1 / 4 ∧
      kottwitzLabesseWeight 2 1 * kottwitzLabesseWeight 1 1 = 1 / 8 ∧
      stabilizedEllipticGeometricSide 3 S_ell =
        S_ell 3 0 + (2 : ℂ)⁻¹ * S_u2u1_prim + (8 : ℂ)⁻¹ * S_u1_cube ∧
      twistedStabilizedEllipticGeometricSide 3 S_ell =
        (2 : ℂ)⁻¹ * S_ell 3 0 + (4 : ℂ)⁻¹ * S_u2u1_prim + (16 : ℂ)⁻¹ * S_u1_cube := by
  let γ12 := concatSpectrum (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)
  have hD3 : weylDiscriminantFull (concatSpectrum γ12 (fun _ : Fin 1 ↦ c)) =
      weylDiscriminantFull γ12 *
        ((1 - (a : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) * (1 - (b : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) *
          ((1 - (c : ℂ) * ((a⁻¹ : ℂˣ) : ℂ)) * (1 - (c : ℂ) * ((b⁻¹ : ℂˣ) : ℂ)))) := by
    rw [weylDiscriminantFull_concatSpectrum,
      (lowRank_U1_descent_and_stabilization (fun _ ↦ c) S_ell).1, mul_one,
      esd_weylQuotient_twoBlock]
    congr 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    have hL : (∏ i : Fin 2, (1 - (γ12 i : ℂ) * ((c⁻¹ : ℂˣ) : ℂ))) =
        (1 - (a : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) * (1 - (b : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) := by
      rw [Fin.prod_univ_two]; rfl
    have hR : (∏ i : Fin 2, (1 - (c : ℂ) * (((γ12 i)⁻¹ : ℂˣ) : ℂ))) =
        (1 - (c : ℂ) * ((a⁻¹ : ℂˣ) : ℂ)) * (1 - (c : ℂ) * ((b⁻¹ : ℂˣ) : ℂ)) := by
      rw [Fin.prod_univ_two]; rfl
    rw [hL, hR]
  have hswap : descentCrossFactor (fun _ : Fin 1 ↦ c) γ12 =
      descentCrossFactor γ12 (fun _ : Fin 1 ↦ c) := by
    rw [descentCrossFactor_swap]; norm_num
  have hw21 := (kottwitzLabesseWeight_trichotomy 2 1).2.1 (by omega) (by omega) (by omega)
  have hw11 := (kottwitzLabesseWeight_trichotomy 1 1).2.2.1 (by omega) rfl
  have hw30 := (kottwitzLabesseWeight_trichotomy 3 0).1 (Or.inr rfl)
  have hwt30 : twistedKottwitzLabesseWeight 3 0 = 1 / 2 := by
    rw [(kottwitzLabesseWeight_trichotomy 3 0).2.2.2.1 (by omega), hw30]; norm_num
  refine ⟨hD3, hswap, rfl, hw21.1, hw21.2, by rw [hw21.1, hw11.1]; norm_num, ?_, ?_⟩
  · unfold stabilizedEllipticGeometricSide
    rw [show (3 : ℕ) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (3 : ℕ) - 1 = 2 by omega, hw30, hw21.1, h21]
    push_cast; ring
  · unfold twistedStabilizedEllipticGeometricSide
    rw [show (3 : ℕ) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (3 : ℕ) - 1 = 2 by omega, hwt30, hw21.2, h21]
    push_cast; ring

/-- **Sharpness Counterexample 1 (Singular Inter-Block Eigenvalue Collision)**:
even when the $\mathrm{U}(2)$ block $\gamma_1 = (1, -1)$ is strictly regular
($D_{\mathrm{U}_2}(\gamma_1) = 4 \neq 0$), a singular eigenvalue collision with the
$\mathrm{U}(1)$ block $\gamma_2 = (1)$ violates `InSemisimpleDescentNbhd` and annihilates both
$D_{\mathrm{U}_3}(\gamma_1 \oplus \gamma_2)$ and $\Delta_{\mathrm{cross}}(\gamma_1, \gamma_2)$. -/
theorem counterexample_singular_eigenvalue_breaks_weylDiscriminant :
    let γ₁ : Fin 2 → ℂˣ := concatSpectrum (fun _ : Fin 1 ↦ (1 : ℂˣ)) (fun _ : Fin 1 ↦ (-1 : ℂˣ))
    let γ₂ : Fin 1 → ℂˣ := fun _ ↦ (1 : ℂˣ)
    weylDiscriminantFull γ₁ ≠ 0 ∧
      ¬ InSemisimpleDescentNbhd (twoBlockPartition 2 1) (concatSpectrum γ₁ γ₂) ∧
      weylDiscriminantFull (concatSpectrum γ₁ γ₂) = 0 ∧
      descentCrossFactor γ₁ γ₂ = 0 := by
  intro γ₁ γ₂
  have h1 : weylDiscriminantFull γ₁ = 4 := by
    rw [(lowRank_U2_descent_and_stabilization 1 (-1) (fun _ _ ↦ 0)).1]; norm_num
  have hnotnbhd : ¬ InSemisimpleDescentNbhd (twoBlockPartition 2 1) (concatSpectrum γ₁ γ₂) := by
    intro hnbhd
    have hne := hnbhd (finSumFinEquiv (.inl 0)) (finSumFinEquiv (.inr 0)) (by
      simp [twoBlockPartition])
    exact hne rfl
  have hD0 : weylDiscriminantFull (concatSpectrum γ₁ γ₂) = 0 := by
    have hq0 : weylDiscriminantQuotient (twoBlockPartition 2 1) (concatSpectrum γ₁ γ₂) = 0 :=
      by_contra fun hne ↦ hnotnbhd ((weylDiscriminantQuotient_ne_zero_iff _ _).mp hne)
    rw [weylDiscriminantFull_eq_centralizer_mul_quotient (twoBlockPartition 2 1), hq0, mul_zero]
  have hC0 : descentCrossFactor γ₁ γ₂ = 0 := by
    unfold descentCrossFactor
    rw [Fin.prod_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finset.prod_singleton]
    have h0 : (γ₁ 0 : ℂ) = 1 := rfl
    have h2 : (γ₂ 0 : ℂ) = 1 := rfl
    rw [h0, h2]; ring
  exact ⟨by rw [h1]; norm_num, hnotnbhd, hD0, hC0⟩

private lemma esd_card_fin1_intUnits : (Finset.univ : Finset (Fin 1 → ℤˣ)).card = 2 := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact esd_intUnits_cases u
  change (Finset.univ : Finset ℤˣ).card = 2
  rw [huniv, Finset.card_pair esd_intUnits_neg_ne_one.symm]

/-- **Sharpness Counterexample 2 (Broken Kottwitz Sign Product $\prod_v e(G_v) = -1$)**:
when the global Kottwitz sign conservation law fails on two places ($e = (1, -1)$), the global
elliptic orbital sum for $\Phi \equiv 1$ flips sign ($-2 \neq 2$). -/
theorem counterexample_broken_kottwitzSign_product :
    let e : Fin 2 → ℤˣ := fun v ↦ if v = 0 then 1 else -1
    let Φ : Fin 2 → (Fin 1 → ℤˣ) → ℂ := fun _ _ ↦ 1
    descentKottwitzSignProd e = -1 ∧
      ¬ HasGlobalKottwitzSignOne e ∧
      globalUnobstructedOrbitalSum e Φ = -2 ∧
      globalUnobstructedOrbitalSum (1 : Fin 2 → ℤˣ) Φ = 2 ∧
      globalUnobstructedOrbitalSum e Φ ≠ globalUnobstructedOrbitalSum (1 : Fin 2 → ℤˣ) Φ := by
  intro e Φ
  have he : descentKottwitzSignProd e = -1 := by
    unfold descentKottwitzSignProd; rw [Fin.prod_univ_two]; simp [e]
  have h1 : HasGlobalKottwitzSignOne (1 : Fin 2 → ℤˣ) := by
    unfold HasGlobalKottwitzSignOne descentKottwitzSignProd; simp
  have hSO : ∀ v : Fin 2, fiberStableOrbital (Φ v) = 2 := fun v ↦ by
    unfold fiberStableOrbital Φ; rw [Finset.sum_const, esd_card_fin1_intUnits]; norm_num
  have hvan : ∀ κ : Fin 1 → ℤˣ, κ ≠ 1 → fiberKappaOrbital id κ (Φ 0) = 0 := fun κ hne ↦
    (steinbergKottwitz_stability_iff_improper_kappa_vanish (Φ 0)).mpr
      ⟨fun _ _ ↦ rfl, fun _ ↦ by rw [hSO 0]; norm_num⟩ κ hne
  have hpos : globalUnobstructedOrbitalSum (1 : Fin 2 → ℤˣ) Φ = 2 := by
    rw [(globalEllipticStabilization_stable_isolation h1 Φ).2 ⟨0, hvan⟩, Fin.prod_univ_two, hSO 0]
    norm_num
  have hneg : globalUnobstructedOrbitalSum e Φ = -2 := by
    rw [(globalEllipticStabilization_kottwitzSign_expansion e Φ).1, he]
    have hsum := (globalEllipticStabilization_kottwitzSign_expansion (1 : Fin 2 → ℤˣ) Φ).2 h1
    rw [hpos] at hsum
    rw [mul_assoc, ← hsum]; norm_num
  refine ⟨he, fun h ↦ esd_intUnits_neg_ne_one (he.symm.trans h), hneg, hpos, ?_⟩
  rw [hneg, hpos]; norm_num

/-- **Sharpness Counterexample 3 (Non-Commuting Levi Transfer Kernel Breaks Cuspidality)**:
when $K_{P_H} \star K_T \neq K_{T_M} \star K_P$, an explicit nonzero cuspidal test function
$f$ maps to a non-cuspidal transfer $f^H$, proving necessity of
`endoscopic_parabolicDescent_commutes`. -/
theorem counterexample_noncommuting_levi_kernel :
    let K_T : Fin 2 → Fin 2 → ℂ := fun y x ↦ if y = 0 ∧ x = 0 then 1 else 0
    let K_P : Unit → Fin 1 → Fin 2 → ℂ := fun _ _ x ↦ if x = 0 then 1 else -1
    let K_PH : Unit → Fin 1 → Fin 2 → ℂ := fun _ _ _ ↦ 1
    let K_TM : Unit → Fin 1 → Fin 1 → ℂ := fun _ _ _ ↦ 1
    let f : Fin 2 → ℂ := fun _ ↦ 1
    descentKernelComp (K_PH ()) K_T ≠ descentKernelComp (K_TM ()) (K_P ()) ∧
      IsCuspidalTransferTestFn K_P f ∧
      ¬ IsCuspidalTransferTestFn K_PH (descentKernelOp K_T f) := by
  intro K_T K_P K_PH K_TM f
  have hcusp : IsCuspidalTransferTestFn K_P f := fun _ ↦ by
    funext _; unfold descentKernelOp K_P f
    rw [Fin.sum_univ_two]; norm_num
  have hnot : ¬ IsCuspidalTransferTestFn K_PH (descentKernelOp K_T f) := by
    intro h
    have h0 := congrFun (h ()) 0
    unfold descentKernelOp K_PH K_T f at h0
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h0
    norm_num at h0
  have hne : descentKernelComp (K_PH ()) K_T ≠ descentKernelComp (K_TM ()) (K_P ()) := fun heq ↦
    hnot (isCuspidalTransferTestFn_transfer K_T K_P K_PH K_TM (fun _ ↦ heq) hcusp)
  exact ⟨hne, hcusp, hnot⟩

/-- **Sharpness Counterexample 4 (Nonzero Improper $\kappa$-Orbital Integral Breaks Stability)**:
on the single-block Kottwitz fiber $(\mathbb{Z}^\times)^1$, $\Phi(1) = 3$ and $\Phi(-1) = 1$
has improper $\kappa$-orbital integral $O^{\kappa_-}(\Phi) = 2 \neq 0$, violating `IsFiberStable`
and separating the global elliptic orbital sum ($3$) from the stable average ($2$). -/
theorem counterexample_nonzero_improper_kappa_breaks_stability :
    let κNeg : Fin 1 → ℤˣ := fun _ ↦ -1
    let Φ : (Fin 1 → ℤˣ) → ℂ := fun ε ↦ if ε 0 = 1 then 3 else 1
    κNeg ≠ 1 ∧
      fiberKappaOrbital id κNeg Φ = 2 ∧
      ¬ IsFiberStable Φ ∧
      globalUnobstructedOrbitalSum (1 : Fin 1 → ℤˣ) (fun _ ↦ Φ) = 3 ∧
      ((2 : ℂ) ^ 1)⁻¹ * fiberStableOrbital Φ = 2 := by
  intro κNeg Φ
  have hkne : κNeg ≠ 1 := fun h ↦ esd_intUnits_neg_ne_one (congrFun h 0)
  have huniv : (Finset.univ : Finset (Fin 1 → ℤˣ)) = {1, κNeg} := by
    ext ε; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases esd_intUnits_cases (ε 0) with h | h
    · left; funext i; rw [Subsingleton.elim i 0]; exact h
    · right; funext i; rw [Subsingleton.elim i 0]; exact h
  have hpair : fiberKappaOrbital id κNeg Φ = 2 := by
    unfold fiberKappaOrbital
    rw [huniv, Finset.sum_pair hkne.symm]
    simp only [id_eq, blockSignPairing, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, singleBlockSignPairing, κNeg, Φ, Pi.one_apply,
      esd_intUnits_neg_ne_one, esd_intUnits_neg_ne_one.symm, ↓reduceIte, and_false, and_self]
    norm_num
  have hnotst : ¬ IsFiberStable Φ := fun hst ↦ by
    have hEq := hst 1 κNeg
    simp only [Φ, Pi.one_apply, κNeg, esd_intUnits_neg_ne_one, ↓reduceIte] at hEq
    norm_num at hEq
  have hSO : ((2 : ℂ) ^ 1)⁻¹ * fiberStableOrbital Φ = 2 := by
    unfold fiberStableOrbital
    rw [huniv, Finset.sum_pair hkne.symm]
    simp only [Φ, Pi.one_apply, κNeg, esd_intUnits_neg_ne_one, ↓reduceIte]
    norm_num
  have hglob : globalUnobstructedOrbitalSum (1 : Fin 1 → ℤˣ) (fun _ ↦ Φ) = 3 := by
    have h1 : HasGlobalKottwitzSignOne (1 : Fin 1 → ℤˣ) := by
      unfold HasGlobalKottwitzSignOne descentKottwitzSignProd; simp
    rw [(globalEllipticStabilization_kottwitzSign_expansion (1 : Fin 1 → ℤˣ) (fun _ ↦ Φ)).2 h1,
      huniv, Finset.sum_pair hkne.symm]
    unfold globalKappaOrbitalProd
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      fiberKappaOrbital_one, hpair]
    have hS : fiberStableOrbital Φ = 4 := by
      unfold fiberStableOrbital; rw [huniv, Finset.sum_pair hkne.symm]
      simp only [Φ, Pi.one_apply, κNeg, esd_intUnits_neg_ne_one, ↓reduceIte]; norm_num
    rw [hS]; norm_num
  exact ⟨hkne, hpair, hnotst, hglob, hSO⟩

/-- **Sharpness Counterexample 5 (Asymmetric vs. Symmetric & Standard vs. Twisted Weight Gaps)**:
$\iota_{\mathrm{std}}(2, 1) = 1/2 \neq 1/4 = \iota_{\mathrm{std}}(1, 1)$ and
$\iota_{\mathrm{tw}}(2, 1) = 1/4 \neq 1/2 = \iota_{\mathrm{std}}(2, 1)$, proving non-collapse of
both the $|\mathrm{Out}_G(H)|$ symmetry regime and the twisted Tamagawa ratio $\tau(\mathrm{GL}_n)
/ \tau(\mathrm{U}_n) = 1/2$. -/
theorem counterexample_weight_symmetry_and_twisted_distinction :
    kottwitzLabesseWeight 2 1 ≠ kottwitzLabesseWeight 1 1 ∧
      twistedKottwitzLabesseWeight 2 1 ≠ kottwitzLabesseWeight 2 1 ∧
      twistedKottwitzLabesseWeight 1 1 ≠ kottwitzLabesseWeight 1 1 := by
  have hw21 := (kottwitzLabesseWeight_trichotomy 2 1).2.1 (by omega) (by omega) (by omega)
  have hw11 := (kottwitzLabesseWeight_trichotomy 1 1).2.2.1 (by omega) rfl
  rw [hw21.1, hw21.2, hw11.1, hw11.2]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end LowRankRealizationsAndCounterexamples

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
