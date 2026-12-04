/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Complex.RealForm
public import PaperLib.LinearAlgebra.Matrix.IndefiniteUnitary.Basic
public import PaperLib.RepresentationTheory.Lie.IndefiniteSymplectic.Group

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# General-Signature Indefinite Unitary Groups $\mathrm{U}(p, q)$ and Harish-Chandra Splitting

This module develops the general-signature indefinite unitary groups $\mathrm{U}(p, q)$ and
their maximal compact subgroups and Harish-Chandra Lie algebra decompositions under standard Lean
axioms:

1. **General-signature indefinite unitary groups $\mathrm{U}(p, q)$**: signature matrix
   `UnitaryHoweDuality.sigMatrix`, group `UnitaryHoweDuality.indefiniteUnitaryGroup` with
   `Group` and `IsTopologicalGroup` instances, maximal compact subgroup
   `UnitaryHoweDuality.maximalCompactSubgroup`, topological group isomorphism
   `maximalCompactContinuousMulEquivProd : K_{p,q} ≃ₜ* U(p) × U(q)`, and `CompactSpace`.
2. **Cayley equivalence**: the Cayley involution `UnitaryHoweDuality.cayleySigMatrix` and group
   isomorphism `UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary` from
   $\mathrm{U}(n, n)$ to `PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ`, intertwining maximal
   compact subgroups.
3. **Harish-Chandra decomposition, Cartan involution, and real form $\mathfrak{u}(p, q)$**:
   the complexified Lie algebra splitting $\mathfrak{gl}_{p+q}(\mathbb{C}) =
   \mathfrak{k}_{\mathbb{C}} \oplus \mathfrak{p}^+ \oplus \mathfrak{p}^-$
   (`DirectSum.IsInternal (harishChandraPiece p q)`), the conjugate-linear Cartan involution
   `UnitaryHoweDuality.sigConjLieInvolution` as a `starRingEnd ℂ`-semilinear map with
   `UnitaryHoweDuality.sigConjRealLieEquiv`, and the real form Lie subalgebra
   `UnitaryHoweDuality.indefiniteUnitaryLieSubalgebra` verified via
   `UnitaryHoweDuality.isBaseChange_indefiniteUnitaryLieSubalgebra`.

## Main declarations

* `UnitaryHoweDuality.sigMatrix`, `UnitaryHoweDuality.indefiniteUnitaryGroup`,
  `UnitaryHoweDuality.maximalCompactSubgroup`, `UnitaryHoweDuality.maximalCompactMulEquivProd`,
  `UnitaryHoweDuality.maximalCompactContinuousMulEquivProd`.
* `UnitaryHoweDuality.cayleySigMatrix`,
  `UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary`,
  `UnitaryHoweDuality.mem_maximalCompactSubgroup_iff_mem_hyperbolicCompactSubgroup`.
* `UnitaryHoweDuality.compactLieSubalgebra`, `UnitaryHoweDuality.holomorphicTangentSubmodule`,
  `UnitaryHoweDuality.antiholomorphicTangentSubmodule`,
  `UnitaryHoweDuality.harishChandraPiece`,
  `UnitaryHoweDuality.directSum_isInternal_harishChandra`,
  `UnitaryHoweDuality.sigConjLieInvolution`,
  `UnitaryHoweDuality.sigConjRealLieEquiv`,
  `UnitaryHoweDuality.indefiniteUnitaryLieSubalgebra`,
  `UnitaryHoweDuality.isBaseChange_indefiniteUnitaryLieSubalgebra`.
-/

public section

open Matrix LieAlgebra
open scoped ComplexOrder ComplexConjugate Matrix DirectSum

namespace UnitaryHoweDuality

/-! ### 1. General Signature Unitary Group `U(p, q)` -/

section IndefiniteUnitaryGroup

/-- The diagonal signature matrix $\Sigma_{p,q} = \mathrm{diag}(I_p, -I_q)$ on `Fin p ⊕ Fin q`. -/
def sigMatrix (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.diagonal (PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign p q)

/-- Definitional unfolding of `UnitaryHoweDuality.sigMatrix`. -/
theorem sigMatrix_def (p q : ℕ) :
    sigMatrix p q = Matrix.diagonal (PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign p q) := by
  rfl

@[simp, grind =]
theorem sigMatrix_apply (p q : ℕ) (a b : Fin p ⊕ Fin q) :
    sigMatrix p q a b =
      if a = b then PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign p q a else 0 := by
  rw [sigMatrix_def, Matrix.diagonal_apply]

/-- Block form `fromBlocks 1 0 0 (-1)` of `sigMatrix p q`. -/
theorem sigMatrix_eq_fromBlocks (p q : ℕ) :
    sigMatrix p q =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0
        (-1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext a b
  rcases a with i | j <;> rcases b with i' | j' <;>
    simp only [sigMatrix_apply, PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inl,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte];
    split_ifs <;> ring

@[simp, grind =]
theorem sigMatrix_conjTranspose (p q : ℕ) : (sigMatrix p q)ᴴ = sigMatrix p q := by
  rw [sigMatrix_def, Matrix.diagonal_conjTranspose]
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [h]

@[simp, grind =]
theorem sigMatrix_transpose (p q : ℕ) : (sigMatrix p q)ᵀ = sigMatrix p q := by
  rw [sigMatrix_def, Matrix.diagonal_transpose]

@[simp, grind =]
theorem sigMatrix_mul_self (p q : ℕ) : sigMatrix p q * sigMatrix p q = 1 := by
  rw [sigMatrix_def, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [h]

@[simp]
theorem sigMatrix_mul_cancel_left (p q : ℕ)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    sigMatrix p q * (sigMatrix p q * A) = A := by
  rw [← Matrix.mul_assoc, sigMatrix_mul_self, Matrix.one_mul]

@[simp]
theorem sigMatrix_mul_cancel_right (p q : ℕ)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    A * sigMatrix p q * sigMatrix p q = A := by
  rw [Matrix.mul_assoc, sigMatrix_mul_self, Matrix.mul_one]

/-- The determinant of `sigMatrix p q` is `(-1) ^ q`. -/
@[simp, grind =]
theorem det_sigMatrix (p q : ℕ) : (sigMatrix p q).det = (-1 : ℂ) ^ q := by
  rw [sigMatrix_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_neg, Fintype.card_fin, Matrix.det_one, mul_one]

/-- The indefinite unitary group $\mathrm{U}(p, q)$ as the submonoid of matrices preserving
$\Sigma_{p,q}$: $g^{\mathrm{H}} \Sigma_{p,q} g = \Sigma_{p,q}$. -/
def indefiniteUnitaryGroup (p q : ℕ) :
    Submonoid (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) where
  carrier := {g | gᴴ * sigMatrix p q * g = sigMatrix p q}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_mul] at *
    calc hᴴ * gᴴ * sigMatrix p q * (g * h)
        = hᴴ * (gᴴ * sigMatrix p q * g) * h := by simp only [Matrix.mul_assoc]
      _ = hᴴ * sigMatrix p q * h := by rw [hg]
      _ = sigMatrix p q := hh

/-- Definitional carrier characterization of `UnitaryHoweDuality.indefiniteUnitaryGroup`. -/
theorem indefiniteUnitaryGroup_def (p q : ℕ) :
    (indefiniteUnitaryGroup p q : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) =
      {g | gᴴ * sigMatrix p q * g = sigMatrix p q} := by
  rfl

@[simp, grind =]
theorem mem_indefiniteUnitaryGroup_iff {p q : ℕ}
    {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    g ∈ indefiniteUnitaryGroup p q ↔ gᴴ * sigMatrix p q * g = sigMatrix p q := by
  rfl

/-- Left-inverse identity $(\Sigma_{p,q} g^{\mathrm{H}} \Sigma_{p,q}) g = 1$ for
$g \in \mathrm{U}(p, q)$. -/
theorem indefiniteInv_mul_eq_one {p q : ℕ}
    {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hg : g ∈ indefiniteUnitaryGroup p q) :
    (sigMatrix p q * gᴴ * sigMatrix p q) * g = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ,
    mem_indefiniteUnitaryGroup_iff.mp hg, sigMatrix_mul_self]

/-- Right-inverse identity $g (\Sigma_{p,q} g^{\mathrm{H}} \Sigma_{p,q}) = 1$ for
$g \in \mathrm{U}(p, q)$. -/
theorem mul_indefiniteInv_eq_one {p q : ℕ}
    {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hg : g ∈ indefiniteUnitaryGroup p q) :
    g * (sigMatrix p q * gᴴ * sigMatrix p q) = 1 :=
  mul_eq_one_comm.mp (indefiniteInv_mul_eq_one hg)

/-- Row and column characterizations of $\mathrm{U}(p, q)$ coincide:
$g^{\mathrm{H}} \Sigma_{p,q} g = \Sigma_{p,q} \iff g \Sigma_{p,q} g^{\mathrm{H}} = \Sigma_{p,q}$. -/
theorem mem_indefiniteUnitaryGroup_iff' {p q : ℕ}
    {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    g ∈ indefiniteUnitaryGroup p q ↔ g * sigMatrix p q * gᴴ = sigMatrix p q := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · calc g * sigMatrix p q * gᴴ
        = g * (sigMatrix p q * gᴴ * sigMatrix p q) * sigMatrix p q := by
          simp only [Matrix.mul_assoc, sigMatrix_mul_self, Matrix.mul_one]
      _ = sigMatrix p q := by rw [mul_indefiniteInv_eq_one hg, Matrix.one_mul]
  · have hright : g * (sigMatrix p q * gᴴ * sigMatrix p q) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, sigMatrix_mul_self]
    calc gᴴ * sigMatrix p q * g
        = sigMatrix p q * ((sigMatrix p q * gᴴ * sigMatrix p q) * g) := by
          simp only [← Matrix.mul_assoc, sigMatrix_mul_self, Matrix.one_mul]
      _ = sigMatrix p q := by rw [mul_eq_one_comm.mp hright, Matrix.mul_one]

/-- Conjugate-transpose invariance of `UnitaryHoweDuality.indefiniteUnitaryGroup`. -/
theorem conjTranspose_mem_indefiniteUnitaryGroup_iff {p q : ℕ}
    {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    gᴴ ∈ indefiniteUnitaryGroup p q ↔ g ∈ indefiniteUnitaryGroup p q := by
  rw [mem_indefiniteUnitaryGroup_iff, Matrix.conjTranspose_conjTranspose,
    ← mem_indefiniteUnitaryGroup_iff']

theorem sigMatrix_mem_indefiniteUnitaryGroup (p q : ℕ) :
    sigMatrix p q ∈ indefiniteUnitaryGroup p q := by
  rw [mem_indefiniteUnitaryGroup_iff, sigMatrix_conjTranspose,
    sigMatrix_mul_self, Matrix.one_mul]

/-- Inversion $g \mapsto \Sigma_{p,q} g^{\mathrm{H}} \Sigma_{p,q}$ on
`UnitaryHoweDuality.indefiniteUnitaryGroup`. -/
instance instInvIndefiniteUnitaryGroup (p q : ℕ) : Inv (indefiniteUnitaryGroup p q) where
  inv g := ⟨sigMatrix p q * g.1ᴴ * sigMatrix p q,
    mul_mem (mul_mem (sigMatrix_mem_indefiniteUnitaryGroup p q)
      (conjTranspose_mem_indefiniteUnitaryGroup_iff.mpr g.2))
      (sigMatrix_mem_indefiniteUnitaryGroup p q)⟩

/-- Group structure on `UnitaryHoweDuality.indefiniteUnitaryGroup`. -/
instance instGroupIndefiniteUnitaryGroup (p q : ℕ) : Group (indefiniteUnitaryGroup p q) where
  inv_mul_cancel g := Subtype.ext (indefiniteInv_mul_eq_one g.2)

instance instCoeFunIndefiniteUnitaryGroup (p q : ℕ) :
    CoeFun (indefiniteUnitaryGroup p q)
      (fun _ ↦ (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → ℂ) where
  coe g := g.1

@[ext]
theorem indefiniteUnitaryGroup_ext {p q : ℕ} {g h : indefiniteUnitaryGroup p q}
    (H : ∀ i j, g i j = h i j) : g = h :=
  Subtype.ext (Matrix.ext H)

@[simp, grind =]
theorem coe_indefiniteUnitaryGroup_inv {p q : ℕ} (g : indefiniteUnitaryGroup p q) :
    ((g⁻¹ : indefiniteUnitaryGroup p q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
      sigMatrix p q * (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ * sigMatrix p q := by
  rfl

@[simp, grind =]
theorem coe_indefiniteUnitaryGroup_mul {p q : ℕ} (g h : indefiniteUnitaryGroup p q) :
    ((g * h : indefiniteUnitaryGroup p q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
      (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *
        (h : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by
  rfl

theorem coe_indefiniteUnitaryGroup_one (p q : ℕ) :
    ((1 : indefiniteUnitaryGroup p q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 := by
  rfl

instance instContinuousInvIndefiniteUnitaryGroup (p q : ℕ) :
    ContinuousInv (indefiniteUnitaryGroup p q) where
  continuous_inv := continuous_induced_rng.mpr <| by
    change Continuous fun g : indefiniteUnitaryGroup p q ↦
      sigMatrix p q * (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ * sigMatrix p q
    fun_prop

instance instIsTopologicalGroupIndefiniteUnitaryGroup (p q : ℕ) :
    IsTopologicalGroup (indefiniteUnitaryGroup p q) where

/-- `indefiniteUnitaryGroup p q` is closed in the matrix space. -/
theorem isClosed_indefiniteUnitaryGroup (p q : ℕ) :
    IsClosed (indefiniteUnitaryGroup p q :
      Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) := by
  have : T1Space (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :=
    inferInstanceAs (T1Space ((Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → ℂ))
  exact isClosed_singleton.preimage
    (f := fun g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ ↦ gᴴ * sigMatrix p q * g)
    (by fun_prop)

instance instLocallyCompactSpaceIndefiniteUnitaryGroup (p q : ℕ) :
    LocallyCompactSpace (indefiniteUnitaryGroup p q) := by
  have : LocallyCompactSpace (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :=
    inferInstanceAs (LocallyCompactSpace ((Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → ℂ))
  exact (isClosed_indefiniteUnitaryGroup p q).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance instSecondCountableTopologyIndefiniteUnitaryGroup (p q : ℕ) :
    SecondCountableTopology (indefiniteUnitaryGroup p q) := by
  have : SecondCountableTopology (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :=
    inferInstanceAs (SecondCountableTopology ((Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The maximal compact subgroup $K_{p,q} = \mathrm{U}(p, q) \cap \mathrm{U}(p + q)$ inside
`UnitaryHoweDuality.indefiniteUnitaryGroup p q`. -/
def maximalCompactSubgroup (p q : ℕ) : Subgroup (indefiniteUnitaryGroup p q) where
  carrier := {g : indefiniteUnitaryGroup p q | g.1 ∈ Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ}
  one_mem' := one_mem (Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ)
  mul_mem' {g h} hg hh := by
    change g.1 * h.1 ∈ Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ
    exact mul_mem hg hh
  inv_mem' {g} hg := by
    have hmul : g.1 * (g⁻¹ : indefiniteUnitaryGroup p q).1 = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    have hunit : g.1ᴴ * g.1 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hg
    have hinv : (g⁻¹ : indefiniteUnitaryGroup p q).1 = g.1ᴴ := by
      calc (g⁻¹ : indefiniteUnitaryGroup p q).1
          = (g.1ᴴ * g.1) * (g⁻¹ : indefiniteUnitaryGroup p q).1 := by rw [hunit, Matrix.one_mul]
        _ = g.1ᴴ * (g.1 * (g⁻¹ : indefiniteUnitaryGroup p q).1) := by rw [Matrix.mul_assoc]
        _ = g.1ᴴ := by rw [hmul, Matrix.mul_one]
    change (g⁻¹ : indefiniteUnitaryGroup p q).1 ∈ Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ
    rw [hinv, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hunit

/-- Definitional carrier characterization of `UnitaryHoweDuality.maximalCompactSubgroup`. -/
theorem maximalCompactSubgroup_def (p q : ℕ) :
    (maximalCompactSubgroup p q : Set (indefiniteUnitaryGroup p q)) =
      {g : indefiniteUnitaryGroup p q |
        (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈
          Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ} := by
  rfl

@[simp, grind =]
theorem mem_maximalCompactSubgroup_iff {p q : ℕ} {g : indefiniteUnitaryGroup p q} :
    g ∈ maximalCompactSubgroup p q ↔
      (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈
        Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ := by
  rfl

private theorem commute_sigMatrix_of_mem_maximalCompact {p q : ℕ}
    {g : indefiniteUnitaryGroup p q} (hg : g ∈ maximalCompactSubgroup p q) :
    Commute (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (sigMatrix p q) := by
  have hU : g.1 * g.1ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (mem_maximalCompactSubgroup_iff.mp hg)
  rw [commute_iff_eq]
  calc g.1 * sigMatrix p q
      = g.1 * (g.1ᴴ * sigMatrix p q * g.1) := by rw [mem_indefiniteUnitaryGroup_iff.mp g.2]
    _ = (g.1 * g.1ᴴ) * sigMatrix p q * g.1 := by simp only [Matrix.mul_assoc]
    _ = sigMatrix p q * g.1 := by rw [hU, Matrix.one_mul]

private theorem offDiag_zero_of_commute_sigMatrix {p q : ℕ}
    {M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hcomm : Commute M (sigMatrix p q)) :
    M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0 := by
  have heq := hcomm.eq
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    have h := congrFun (congrFun heq (.inl i)) (.inr j)
    simp only [Matrix.mul_apply, sigMatrix_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inl,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inr] at h
    have h2 : (2 : ℂ) * M (.inl i) (.inr j) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h21 : M.toBlocks₂₁ = 0 := by
    ext j i
    have h := congrFun (congrFun heq (.inr j)) (.inl i)
    simp only [Matrix.mul_apply, sigMatrix_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inl,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inr] at h
    have h2 : (2 : ℂ) * M (.inr j) (.inl i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨h12, h21⟩

/-- Every $k \in K_{p,q}$ is block-diagonal $\mathrm{fromBlocks}\,u\,0\,0\,v$ with $u \in
\mathrm{U}(p)$ and $v \in \mathrm{U}(q)$. -/
theorem mem_maximalCompactSubgroup_iff_blocks {p q : ℕ} {g : indefiniteUnitaryGroup p q} :
    g ∈ maximalCompactSubgroup p q ↔
      ∃ (u : Matrix.unitaryGroup (Fin p) ℂ) (v : Matrix.unitaryGroup (Fin q) ℂ),
        (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
          Matrix.fromBlocks (u : Matrix (Fin p) (Fin p) ℂ) 0 0
            (v : Matrix (Fin q) (Fin q) ℂ) := by
  refine ⟨fun hk ↦ ?_, fun ⟨u, v, heq⟩ ↦ ?_⟩
  · obtain ⟨h12, h21⟩ := offDiag_zero_of_commute_sigMatrix
      (commute_sigMatrix_of_mem_maximalCompact hk)
    have hg_eq : g.1 = Matrix.fromBlocks g.1.toBlocks₁₁ 0 0 g.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g.1, h12, h21]
    have hU : g.1 * g.1ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (mem_maximalCompactSubgroup_iff.mp hk)
    rw [hg_eq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hU
    refine ⟨⟨g.1.toBlocks₁₁, Matrix.mem_unitaryGroup_iff.mpr
        (by simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_zero, Matrix.zero_mul,
          add_zero] using hU.1)⟩,
      ⟨g.1.toBlocks₂₂, Matrix.mem_unitaryGroup_iff.mpr
        (by simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_zero, Matrix.zero_mul,
          zero_add] using hU.2.2.2)⟩, hg_eq⟩
  · rw [mem_maximalCompactSubgroup_iff, heq, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    have hu : (u : Matrix (Fin p) (Fin p) ℂ) * (u : Matrix (Fin p) (Fin p) ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
    have hv : (v : Matrix (Fin q) (Fin q) ℂ) * (v : Matrix (Fin q) (Fin q) ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp v.2
    refine ⟨by simpa using hu, by simp, by simp, by simpa using hv⟩

private theorem fromBlocks_mem_indefiniteUnitaryGroup_of_unitary {p q : ℕ}
    (u : Matrix.unitaryGroup (Fin p) ℂ) (v : Matrix.unitaryGroup (Fin q) ℂ) :
    Matrix.fromBlocks (u : Matrix (Fin p) (Fin p) ℂ) 0 0
        (v : Matrix (Fin q) (Fin q) ℂ) ∈ indefiniteUnitaryGroup p q := by
  rw [mem_indefiniteUnitaryGroup_iff, sigMatrix_eq_fromBlocks, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  have hu : (u : Matrix (Fin p) (Fin p) ℂ)ᴴ * (u : Matrix (Fin p) (Fin p) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
  have hv : (v : Matrix (Fin q) (Fin q) ℂ)ᴴ * (v : Matrix (Fin q) (Fin q) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp v.2
  refine ⟨by simpa using hu, by simp, by simp, by simpa using hv⟩

/-- Canonical group isomorphism $K_{p,q} \simeq^* \mathrm{U}(p) \times \mathrm{U}(q)$. -/
noncomputable def maximalCompactMulEquivProd (p q : ℕ) :
    maximalCompactSubgroup p q ≃*
      Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ where
  toFun k :=
    have hU : k.1.1.toBlocks₁₁ ∈ Matrix.unitaryGroup (Fin p) ℂ ∧
        k.1.1.toBlocks₂₂ ∈ Matrix.unitaryGroup (Fin q) ℂ := by
      obtain ⟨u, v, heq⟩ := mem_maximalCompactSubgroup_iff_blocks.mp k.2
      rw [heq, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
      exact ⟨u.2, v.2⟩
    (⟨k.1.1.toBlocks₁₁, hU.1⟩, ⟨k.1.1.toBlocks₂₂, hU.2⟩)
  invFun uv :=
    ⟨⟨Matrix.fromBlocks uv.1.1 0 0 uv.2.1,
      fromBlocks_mem_indefiniteUnitaryGroup_of_unitary uv.1 uv.2⟩,
      mem_maximalCompactSubgroup_iff_blocks.mpr ⟨uv.1, uv.2, rfl⟩⟩
  left_inv k := by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨u, v, heq⟩ := mem_maximalCompactSubgroup_iff_blocks.mp k.2
    change Matrix.fromBlocks k.1.1.toBlocks₁₁ 0 0 k.1.1.toBlocks₂₂ = k.1.1
    rw [heq, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  right_inv uv := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_mul' k₁ k₂ := by
    obtain ⟨u₁, v₁, h₁⟩ := mem_maximalCompactSubgroup_iff_blocks.mp k₁.2
    obtain ⟨u₂, v₂, h₂⟩ := mem_maximalCompactSubgroup_iff_blocks.mp k₂.2
    have hmul : ((k₁ * k₂ : maximalCompactSubgroup p q) : indefiniteUnitaryGroup p q).1 =
        Matrix.fromBlocks (u₁.1 * u₂.1) 0 0 (v₁.1 * v₂.1) := by
      change k₁.1.1 * k₂.1.1 = _
      rw [h₁, h₂, Matrix.fromBlocks_multiply]
      simp
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ((k₁ * k₂ : maximalCompactSubgroup p q) : indefiniteUnitaryGroup p q).1.toBlocks₁₁ =
        k₁.1.1.toBlocks₁₁ * k₂.1.1.toBlocks₁₁
      rw [hmul, h₁, h₂]; simp
    · change ((k₁ * k₂ : maximalCompactSubgroup p q) : indefiniteUnitaryGroup p q).1.toBlocks₂₂ =
        k₁.1.1.toBlocks₂₂ * k₂.1.1.toBlocks₂₂
      rw [hmul, h₁, h₂]; simp

/-- Definitional unfolding of `UnitaryHoweDuality.maximalCompactMulEquivProd`. -/
theorem maximalCompactMulEquivProd_def (p q : ℕ) (k : maximalCompactSubgroup p q) :
    ((maximalCompactMulEquivProd p q k).1 : Matrix (Fin p) (Fin p) ℂ) =
      (k : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).toBlocks₁₁ ∧
    ((maximalCompactMulEquivProd p q k).2 : Matrix (Fin q) (Fin q) ℂ) =
      (k : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).toBlocks₂₂ := by
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem coe_maximalCompactMulEquivProd_symm {p q : ℕ}
    (uv : Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) :
    (((maximalCompactMulEquivProd p q).symm uv : maximalCompactSubgroup p q) :
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
      Matrix.fromBlocks (uv.1 : Matrix (Fin p) (Fin p) ℂ) 0 0
        (uv.2 : Matrix (Fin q) (Fin q) ℂ) := by
  rfl

/-- Topological group isomorphism $K_{p,q} \simeqₜ^* \mathrm{U}(p) \times \mathrm{U}(q)$. -/
noncomputable def maximalCompactContinuousMulEquivProd (p q : ℕ) :
    maximalCompactSubgroup p q ≃ₜ*
      Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ where
  __ := maximalCompactMulEquivProd p q
  continuous_toFun := by
    have hM : Continuous (fun k : maximalCompactSubgroup p q ↦ k.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h11 := continuous_matrix fun i j ↦ hM.matrix_elem (Sum.inl i) (Sum.inl j)
    have h22 := continuous_matrix fun i j ↦ hM.matrix_elem (Sum.inr i) (Sum.inr j)
    exact Continuous.prodMk (h11.subtype_mk _) (h22.subtype_mk _)
  continuous_invFun := by
    have hU : Continuous (fun uv :
        Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ ↦ uv.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hV : Continuous (fun uv :
        Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ ↦ uv.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact ((Continuous.matrix_fromBlocks hU continuous_const continuous_const hV).subtype_mk
      _).subtype_mk _

/-- Definitional unfolding of `UnitaryHoweDuality.maximalCompactContinuousMulEquivProd`. -/
theorem maximalCompactContinuousMulEquivProd_def (p q : ℕ) :
    (maximalCompactContinuousMulEquivProd p q :
      maximalCompactSubgroup p q ≃*
        Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) =
      maximalCompactMulEquivProd p q := by
  rfl

@[simp, grind =]
theorem maximalCompactContinuousMulEquivProd_apply (p q : ℕ)
    (k : maximalCompactSubgroup p q) :
    maximalCompactContinuousMulEquivProd p q k = maximalCompactMulEquivProd p q k := by
  rfl

@[simp, grind =]
theorem maximalCompactContinuousMulEquivProd_symm_apply (p q : ℕ)
    (uv : Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) :
    (maximalCompactContinuousMulEquivProd p q).symm uv =
      (maximalCompactMulEquivProd p q).symm uv := by
  rfl

/-- `maximalCompactSubgroup p q` is compact, being homeomorphic to `U(p) × U(q)`. -/
instance instCompactSpaceMaximalCompactSubgroup (p q : ℕ) :
    CompactSpace (maximalCompactSubgroup p q) :=
  (maximalCompactContinuousMulEquivProd p q).toHomeomorph.symm.compactSpace

end IndefiniteUnitaryGroup

/-! ### 2. Cayley Equivalence Between `U(n, n)` and `hyperbolicUnitaryGroup n ℂ` -/

section CayleyEquivalence

/-- The unitary involution matrix $C_n = \frac{1}{\sqrt{2}} \begin{pmatrix} I_n & I_n \\
I_n & -I_n \end{pmatrix}$ conjugating $\Sigma_{n,n}$ to the split hyperbolic form $\sigma_n$. -/
noncomputable def cayleySigMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 1 1 (-1)

/-- Definitional unfolding of `UnitaryHoweDuality.cayleySigMatrix`. -/
theorem cayleySigMatrix_def (n : ℕ) :
    cayleySigMatrix n =
      ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 1 1 (-1) := by
  rfl

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← mul_inv, hs]

@[simp, grind =]
theorem cayleySigMatrix_conjTranspose (n : ℕ) :
    (cayleySigMatrix n)ᴴ = cayleySigMatrix n := by
  rw [cayleySigMatrix_def, Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hstar]
  simp

@[simp, grind =]
theorem cayleySigMatrix_mul_self (n : ℕ) : cayleySigMatrix n * cayleySigMatrix n = 1 := by
  rw [cayleySigMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_inv_sqrt_two, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_neg, Matrix.mul_one, neg_neg, add_neg_cancel,
    ← two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ)]
  rw [show Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 ((2 : ℂ) • 1) =
      (2 : ℂ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero],
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

theorem cayleySigMatrix_mem_unitaryGroup (n : ℕ) :
    cayleySigMatrix n ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cayleySigMatrix_conjTranspose,
    cayleySigMatrix_mul_self]

/-- Cayley conjugation identity $C_n \Sigma_{n,n} C_n = \sigma_n$. -/
@[simp, grind =]
theorem cayleySigMatrix_conj_sigMatrix (n : ℕ) :
    cayleySigMatrix n * sigMatrix n n * cayleySigMatrix n =
      PaperLib.Matrix.splitHyperbolicForm n ℂ := by
  rw [cayleySigMatrix_def, sigMatrix_eq_fromBlocks, PaperLib.Matrix.splitHyperbolicForm_def,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_sqrt_two_mul_inv_sqrt_two, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, neg_neg,
    add_neg_cancel]
  rw [← two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ),
    show Matrix.fromBlocks (0 : Matrix _ _ ℂ) ((2 : ℂ) • 1) ((2 : ℂ) • 1) 0 =
      (2 : ℂ) • Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℂ) 1 0 by
    rw [Matrix.fromBlocks_smul, smul_zero],
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- Dual Cayley conjugation identity $C_n \sigma_n C_n = \Sigma_{n,n}$. -/
@[simp, grind =]
theorem cayleySigMatrix_conj_splitHyperbolicForm (n : ℕ) :
    cayleySigMatrix n * PaperLib.Matrix.splitHyperbolicForm n ℂ * cayleySigMatrix n =
      sigMatrix n n := by
  rw [← cayleySigMatrix_conj_sigMatrix n]
  calc cayleySigMatrix n * (cayleySigMatrix n * sigMatrix n n * cayleySigMatrix n) *
        cayleySigMatrix n
      = (cayleySigMatrix n * cayleySigMatrix n) * sigMatrix n n *
          (cayleySigMatrix n * cayleySigMatrix n) := by simp only [Matrix.mul_assoc]
    _ = sigMatrix n n := by rw [cayleySigMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

private theorem cayley_conj_mul_cancel {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    cayleySigMatrix n * (cayleySigMatrix n * M * cayleySigMatrix n) * cayleySigMatrix n = M := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cayleySigMatrix n) (cayleySigMatrix n), cayleySigMatrix_mul_self,
    Matrix.one_mul, Matrix.mul_one]

private theorem cayley_mem_hyperbolicUnitaryGroup (n : ℕ)
    (g : indefiniteUnitaryGroup n n) :
    cayleySigMatrix n * g.1 * cayleySigMatrix n ∈ PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ := by
  rw [PaperLib.Matrix.mem_hyperbolicUnitaryGroup_iff', Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, cayleySigMatrix_conjTranspose]
  have hg : g.1ᴴ * sigMatrix n n * g.1 = sigMatrix n n := g.2
  have h1 : cayleySigMatrix n * (g.1ᴴ * cayleySigMatrix n) *
      PaperLib.Matrix.splitHyperbolicForm n ℂ *
      (cayleySigMatrix n * g.1 * cayleySigMatrix n) =
      cayleySigMatrix n * (g.1ᴴ *
        (cayleySigMatrix n * PaperLib.Matrix.splitHyperbolicForm n ℂ * cayleySigMatrix n) * g.1) *
        cayleySigMatrix n := by
    simp only [Matrix.mul_assoc]
  rw [h1, cayleySigMatrix_conj_splitHyperbolicForm, hg, cayleySigMatrix_conj_sigMatrix]

private theorem cayley_mem_indefiniteUnitaryGroup (n : ℕ)
    (h : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    cayleySigMatrix n * h.1 * cayleySigMatrix n ∈ indefiniteUnitaryGroup n n := by
  rw [mem_indefiniteUnitaryGroup_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    cayleySigMatrix_conjTranspose]
  have hh : h.1ᴴ * PaperLib.Matrix.splitHyperbolicForm n ℂ * h.1 =
      PaperLib.Matrix.splitHyperbolicForm n ℂ :=
    PaperLib.Matrix.mem_hyperbolicUnitaryGroup_iff'.mp h.2
  have h1 : cayleySigMatrix n * (h.1ᴴ * cayleySigMatrix n) * sigMatrix n n *
      (cayleySigMatrix n * h.1 * cayleySigMatrix n) =
      cayleySigMatrix n * (h.1ᴴ * (cayleySigMatrix n * sigMatrix n n * cayleySigMatrix n) * h.1) *
        cayleySigMatrix n := by
    simp only [Matrix.mul_assoc]
  rw [h1, cayleySigMatrix_conj_sigMatrix, hh, cayleySigMatrix_conj_splitHyperbolicForm]

/-- Group isomorphism $\mathrm{U}(n, n) \simeq^* \mathrm{U}_{\mathrm{hyp}}(n, n; \mathbb{C})$
conjugating by `cayleySigMatrix n`. -/
noncomputable def indefiniteUnitaryEquivHyperbolicUnitary (n : ℕ) :
    indefiniteUnitaryGroup n n ≃* PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ where
  toFun g := ⟨cayleySigMatrix n * g.1 * cayleySigMatrix n, cayley_mem_hyperbolicUnitaryGroup n g⟩
  invFun h := ⟨cayleySigMatrix n * h.1 * cayleySigMatrix n, cayley_mem_indefiniteUnitaryGroup n h⟩
  left_inv g := Subtype.ext (cayley_conj_mul_cancel g.1)
  right_inv h := Subtype.ext (cayley_conj_mul_cancel h.1)
  map_mul' g₁ g₂ := Subtype.ext <| by
    change cayleySigMatrix n * (g₁.1 * g₂.1) * cayleySigMatrix n =
      (cayleySigMatrix n * g₁.1 * cayleySigMatrix n) *
        (cayleySigMatrix n * g₂.1 * cayleySigMatrix n)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cayleySigMatrix n) (cayleySigMatrix n) (g₂.1 * cayleySigMatrix n),
      cayleySigMatrix_mul_self, Matrix.one_mul]

/-- Definitional formula for `UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary`. -/
theorem indefiniteUnitaryEquivHyperbolicUnitary_def (n : ℕ)
    (g : indefiniteUnitaryGroup n n) :
    (indefiniteUnitaryEquivHyperbolicUnitary n g :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      cayleySigMatrix n * (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * cayleySigMatrix n := by
  rfl

/-- `indefiniteUnitaryEquivHyperbolicUnitary` intertwines `maximalCompactSubgroup n n` with
`PaperLib.Matrix.hyperbolicCompactSubgroup n ℂ`. -/
theorem mem_maximalCompactSubgroup_iff_mem_hyperbolicCompactSubgroup (n : ℕ)
    (g : indefiniteUnitaryGroup n n) :
    g ∈ maximalCompactSubgroup n n ↔
      indefiniteUnitaryEquivHyperbolicUnitary n g ∈
        PaperLib.Matrix.hyperbolicCompactSubgroup n ℂ := by
  have hc := cayleySigMatrix_mem_unitaryGroup n
  rw [mem_maximalCompactSubgroup_iff, PaperLib.Matrix.mem_hyperbolicCompactSubgroup_iff]
  change g.1 ∈ Matrix.unitaryGroup _ ℂ ↔
    cayleySigMatrix n * g.1 * cayleySigMatrix n ∈ Matrix.unitaryGroup _ ℂ
  refine ⟨fun hg ↦ mul_mem (mul_mem hc hg) hc, fun hcg ↦ ?_⟩
  have hback := mul_mem (mul_mem hc hcg) hc
  have heq : cayleySigMatrix n * (cayleySigMatrix n * g.1 * cayleySigMatrix n) *
      cayleySigMatrix n = g.1 := by
    calc cayleySigMatrix n * (cayleySigMatrix n * g.1 * cayleySigMatrix n) * cayleySigMatrix n
        = (cayleySigMatrix n * cayleySigMatrix n) * g.1 *
            (cayleySigMatrix n * cayleySigMatrix n) := by simp only [Matrix.mul_assoc]
      _ = g.1 := by rw [cayleySigMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hback

end CayleyEquivalence

/-! ### 3. Harish-Chandra Lie Algebra Decomposition and Cartan Involution -/

section HarishChandraLie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complexified compact subalgebra $\mathfrak{k}_{\mathbb{C}} = \mathfrak{gl}_p(\mathbb{C})
\oplus \mathfrak{gl}_q(\mathbb{C})$ inside $\mathfrak{gl}_{p+q}(\mathbb{C})$. -/
def compactLieSubalgebra (p q : ℕ) :
    LieSubalgebra ℂ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) where
  carrier := {X | (∀ i j, X (.inl i) (.inr j) = 0) ∧ (∀ j i, X (.inr j) (.inl i) = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {X Y} hX hY := ⟨fun i j ↦ by simp [hX.1 i j, hY.1 i j],
    fun j i ↦ by simp [hX.2 j i, hY.2 j i]⟩
  smul_mem' c {X} hX := ⟨fun i j ↦ by simp [hX.1 i j], fun j i ↦ by simp [hX.2 j i]⟩
  lie_mem' {X Y} hX hY := by
    refine ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩
    · change (X * Y - Y * X) (.inl i) (.inr j) = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hX.1, hY.1]
    · change (X * Y - Y * X) (.inr j) (.inl i) = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hX.2, hY.2]

/-- Definitional carrier characterization of `UnitaryHoweDuality.compactLieSubalgebra`. -/
theorem compactLieSubalgebra_def (p q : ℕ) :
    (compactLieSubalgebra p q : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) =
      {X | (∀ i j, X (.inl i) (.inr j) = 0) ∧ (∀ j i, X (.inr j) (.inl i) = 0)} := by
  rfl

@[simp, grind =]
theorem mem_compactLieSubalgebra_iff {p q : ℕ}
    {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    X ∈ compactLieSubalgebra p q ↔
      (∀ i j, X (.inl i) (.inr j) = 0) ∧ (∀ j i, X (.inr j) (.inl i) = 0) := by
  rfl

/-- The holomorphic tangent subspace $\mathfrak{p}^+ = \mathrm{Hom}(\mathbb{C}^q, \mathbb{C}^p)$
(upper-right block) inside $\mathfrak{gl}_{p+q}(\mathbb{C})$. -/
def holomorphicTangentSubmodule (p q : ℕ) :
    Submodule ℂ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) where
  carrier := {X | (∀ i₁ i₂, X (.inl i₁) (.inl i₂) = 0) ∧
    (∀ j₁ j₂, X (.inr j₁) (.inr j₂) = 0) ∧ (∀ j i, X (.inr j) (.inl i) = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {X Y} hX hY := ⟨fun _ _ ↦ by simp [hX.1, hY.1],
    fun _ _ ↦ by simp [hX.2.1, hY.2.1], fun _ _ ↦ by simp [hX.2.2, hY.2.2]⟩
  smul_mem' c {X} hX := ⟨fun _ _ ↦ by simp [hX.1],
    fun _ _ ↦ by simp [hX.2.1], fun _ _ ↦ by simp [hX.2.2]⟩

/-- Definitional carrier characterization of `UnitaryHoweDuality.holomorphicTangentSubmodule`. -/
theorem holomorphicTangentSubmodule_def (p q : ℕ) :
    (holomorphicTangentSubmodule p q : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) =
      {X | (∀ i₁ i₂, X (.inl i₁) (.inl i₂) = 0) ∧
        (∀ j₁ j₂, X (.inr j₁) (.inr j₂) = 0) ∧ (∀ j i, X (.inr j) (.inl i) = 0)} := by
  rfl

@[simp, grind =]
theorem mem_holomorphicTangentSubmodule_iff {p q : ℕ}
    {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    X ∈ holomorphicTangentSubmodule p q ↔
      (∀ i₁ i₂, X (.inl i₁) (.inl i₂) = 0) ∧
        (∀ j₁ j₂, X (.inr j₁) (.inr j₂) = 0) ∧ (∀ j i, X (.inr j) (.inl i) = 0) := by
  rfl

/-- The antiholomorphic tangent subspace $\mathfrak{p}^- = \mathrm{Hom}(\mathbb{C}^p,
\mathbb{C}^q)$ (lower-left block) inside $\mathfrak{gl}_{p+q}(\mathbb{C})$. -/
def antiholomorphicTangentSubmodule (p q : ℕ) :
    Submodule ℂ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) where
  carrier := {X | (∀ i₁ i₂, X (.inl i₁) (.inl i₂) = 0) ∧
    (∀ j₁ j₂, X (.inr j₁) (.inr j₂) = 0) ∧ (∀ i j, X (.inl i) (.inr j) = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {X Y} hX hY := ⟨fun _ _ ↦ by simp [hX.1, hY.1],
    fun _ _ ↦ by simp [hX.2.1, hY.2.1], fun _ _ ↦ by simp [hX.2.2, hY.2.2]⟩
  smul_mem' c {X} hX := ⟨fun _ _ ↦ by simp [hX.1],
    fun _ _ ↦ by simp [hX.2.1], fun _ _ ↦ by simp [hX.2.2]⟩

/-- Definitional carrier characterization of `UnitaryHoweDuality.antiholomorphicTangentSubmodule`.
-/
theorem antiholomorphicTangentSubmodule_def (p q : ℕ) :
    (antiholomorphicTangentSubmodule p q : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) =
      {X | (∀ i₁ i₂, X (.inl i₁) (.inl i₂) = 0) ∧
        (∀ j₁ j₂, X (.inr j₁) (.inr j₂) = 0) ∧ (∀ i j, X (.inl i) (.inr j) = 0)} := by
  rfl

@[simp, grind =]
theorem mem_antiholomorphicTangentSubmodule_iff {p q : ℕ}
    {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    X ∈ antiholomorphicTangentSubmodule p q ↔
      (∀ i₁ i₂, X (.inl i₁) (.inl i₂) = 0) ∧
        (∀ j₁ j₂, X (.inr j₁) (.inr j₂) = 0) ∧ (∀ i j, X (.inl i) (.inr j) = 0) := by
  rfl

theorem lie_mem_holomorphicTangent_of_mem_compact {p q : ℕ}
    {K X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hK : K ∈ compactLieSubalgebra p q) (hX : X ∈ holomorphicTangentSubmodule p q) :
    ⁅K, X⁆ ∈ holomorphicTangentSubmodule p q := by
  refine ⟨fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_, fun j i ↦ ?_⟩ <;>
    · change (K * X - X * K) _ _ = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hK.1, hK.2, hX.1, hX.2.1, hX.2.2]

theorem lie_mem_antiholomorphicTangent_of_mem_compact {p q : ℕ}
    {K X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hK : K ∈ compactLieSubalgebra p q) (hX : X ∈ antiholomorphicTangentSubmodule p q) :
    ⁅K, X⁆ ∈ antiholomorphicTangentSubmodule p q := by
  refine ⟨fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_, fun i j ↦ ?_⟩ <;>
    · change (K * X - X * K) _ _ = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hK.1, hK.2, hX.1, hX.2.1, hX.2.2]

theorem lie_eq_zero_of_mem_holomorphicTangent {p q : ℕ}
    {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hX : X ∈ holomorphicTangentSubmodule p q) (hY : Y ∈ holomorphicTangentSubmodule p q) :
    ⁅X, Y⁆ = 0 := by
  ext a b
  change (X * Y - Y * X) a b = 0
  rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]

theorem lie_eq_zero_of_mem_antiholomorphicTangent {p q : ℕ}
    {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hX : X ∈ antiholomorphicTangentSubmodule p q)
    (hY : Y ∈ antiholomorphicTangentSubmodule p q) :
    ⁅X, Y⁆ = 0 := by
  ext a b
  change (X * Y - Y * X) a b = 0
  rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]

theorem lie_mem_compact_of_mem_holomorphic_antiholomorphic {p q : ℕ}
    {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hX : X ∈ holomorphicTangentSubmodule p q)
    (hY : Y ∈ antiholomorphicTangentSubmodule p q) :
    ⁅X, Y⁆ ∈ compactLieSubalgebra p q := by
  refine ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩ <;>
    · change (X * Y - Y * X) _ _ = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]

/-- The three-piece Harish-Chandra submodules `(k_C, p^+, p^-)` indexed by `Fin 3`. -/
def harishChandraPiece (p q : ℕ) :
    Fin 3 → Submodule ℂ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
  | 0 => (compactLieSubalgebra p q).toSubmodule
  | 1 => holomorphicTangentSubmodule p q
  | 2 => antiholomorphicTangentSubmodule p q

/-- Definitional unfolding of `UnitaryHoweDuality.harishChandraPiece`. -/
theorem harishChandraPiece_def (p q : ℕ) :
    harishChandraPiece p q = fun k : Fin 3 ↦ match k with
      | 0 => (compactLieSubalgebra p q).toSubmodule
      | 1 => holomorphicTangentSubmodule p q
      | 2 => antiholomorphicTangentSubmodule p q := by
  ext k x; fin_cases k <;> rfl

/-- Internal direct sum decomposition $\mathfrak{gl}_{p+q}(\mathbb{C}) =
\mathfrak{k}_{\mathbb{C}} \oplus \mathfrak{p}^+ \oplus \mathfrak{p}^-$. -/
theorem directSum_isInternal_harishChandra (p q : ℕ) :
    DirectSum.IsInternal (harishChandraPiece p q) := by
  change Function.Bijective (DirectSum.coeLinearMap (harishChandraPiece p q))
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hdiff : DirectSum.coeLinearMap (harishChandraPiece p q) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    suffices hzero : ∀ z : ⨁ k : Fin 3, harishChandraPiece p q k,
        DirectSum.coeLinearMap (harishChandraPiece p q) z = 0 → z = 0 from
      sub_eq_zero.mp (hzero (x - y) hdiff)
    intro z hz
    have hsum : (z 0 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) +
        (z 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) +
        (z 2 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 0 := by
      simpa [DirectSum.coeLinearMap_eq_dfinsuppSum, Fin.sum_univ_three, add_assoc] using hz
    have hz0 : z 0 = 0 := by
      ext a b
      rcases a with i | j <;> rcases b with i' | j'
      · have h := congrFun (congrFun hsum (.inl i)) (.inl i')
        have h1 := (z 1).2.1 i i'
        have h2 := (z 2).2.1 i i'
        simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢
        rw [h1, h2, add_zero, add_zero] at h
        exact h
      · exact (z 0).2.1 i j'
      · exact (z 0).2.2 j i'
      · have h := congrFun (congrFun hsum (.inr j)) (.inr j')
        have h1 := (z 1).2.2.1 j j'
        have h2 := (z 2).2.2.1 j j'
        simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢
        rw [h1, h2, add_zero, add_zero] at h
        exact h
    have hz1 : z 1 = 0 := by
      ext a b
      rcases a with i | j <;> rcases b with i' | j'
      · exact (z 1).2.1 i i'
      · have h := congrFun (congrFun hsum (.inl i)) (.inr j')
        have h0 := (z 0).2.1 i j'
        have h2 := (z 2).2.2.2 i j'
        simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢
        rw [h0, h2, zero_add, add_zero] at h
        exact h
      · exact (z 1).2.2.2 j i'
      · exact (z 1).2.2.1 j j'
    have hz2 : z 2 = 0 := by
      ext a b
      rcases a with i | j <;> rcases b with i' | j'
      · exact (z 2).2.1 i i'
      · exact (z 2).2.2.2 i j'
      · have h := congrFun (congrFun hsum (.inr j)) (.inl i')
        have h0 := (z 0).2.2 j i'
        have h1 := (z 1).2.2.2 j i'
        simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢
        rw [h0, h1, zero_add, zero_add] at h
        exact h
      · exact (z 2).2.2.1 j j'
    ext k; fin_cases k <;> simp [hz0, hz1, hz2]
  · intro X
    let X0 : harishChandraPiece p q 0 :=
      ⟨Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂, by simp [harishChandraPiece]⟩
    let X1 : harishChandraPiece p q 1 :=
      ⟨Matrix.fromBlocks 0 X.toBlocks₁₂ 0 0, by simp [harishChandraPiece]⟩
    let X2 : harishChandraPiece p q 2 :=
      ⟨Matrix.fromBlocks 0 0 X.toBlocks₂₁ 0, by simp [harishChandraPiece]⟩
    refine ⟨DirectSum.of (fun k ↦ harishChandraPiece p q k) 0 X0 +
      DirectSum.of (fun k ↦ harishChandraPiece p q k) 1 X1 +
      DirectSum.of (fun k ↦ harishChandraPiece p q k) 2 X2, ?_⟩
    simp only [map_add, DirectSum.coeLinearMap_of]
    ext a b
    rcases a with i | j <;> rcases b with i' | j' <;>
      simp [X0, X1, X2, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- The indefinite conjugate-linear Cartan involution
$\theta_{p,q}(X) = -\Sigma_{p,q} X^{\mathrm{H}} \Sigma_{p,q}$ on $\mathfrak{gl}_{p+q}(\mathbb{C})$,
represented canonically as a `starRingEnd ℂ`-semilinear map whose fixed real form is
$\mathfrak{u}(p, q)$. -/
noncomputable def sigConjLieInvolution (p q : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ →ₛₗ[starRingEnd ℂ]
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ where
  toFun X := -sigMatrix p q * Xᴴ * sigMatrix p q
  map_add' X Y := by
    simp only [Matrix.conjTranspose_add, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.conjTranspose_smul, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_neg, Complex.star_def]

/-- Definitional expansion of `UnitaryHoweDuality.sigConjLieInvolution`. -/
theorem sigConjLieInvolution_def (p q : ℕ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    sigConjLieInvolution p q X = -sigMatrix p q * Xᴴ * sigMatrix p q := by
  rfl

/-- `UnitaryHoweDuality.sigConjLieInvolution` preserves the matrix Lie bracket. -/
theorem sigConjLieInvolution_map_lie (p q : ℕ)
    (X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    sigConjLieInvolution p q ⁅X, Y⁆ =
      ⁅sigConjLieInvolution p q X, sigConjLieInvolution p q Y⁆ := by
  change -sigMatrix p q * (X * Y - Y * X)ᴴ * sigMatrix p q =
    (-sigMatrix p q * Xᴴ * sigMatrix p q) * (-sigMatrix p q * Yᴴ * sigMatrix p q) -
      (-sigMatrix p q * Yᴴ * sigMatrix p q) * (-sigMatrix p q * Xᴴ * sigMatrix p q)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (sigMatrix p q) (sigMatrix p q), sigMatrix_mul_self,
    Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, neg_sub]

/-- `UnitaryHoweDuality.sigConjLieInvolution` is an involution. -/
theorem sigConjLieInvolution_involutive (p q : ℕ) :
    Function.Involutive (sigConjLieInvolution p q) := by
  intro X
  change -sigMatrix p q * (-sigMatrix p q * Xᴴ * sigMatrix p q)ᴴ * sigMatrix p q = X
  simp only [Matrix.neg_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    sigMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.mul_neg, neg_neg, sigMatrix_mul_cancel_left, sigMatrix_mul_self, Matrix.mul_one]

/-- `UnitaryHoweDuality.sigConjLieInvolution` viewed as an $\mathbb{R}$-linear Lie algebra
automorphism of $\mathfrak{gl}_{p+q}(\mathbb{C})$. -/
noncomputable def sigConjRealLieEquiv (p q : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ ≃ₗ⁅ℝ⁆
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  { toFun := sigConjLieInvolution p q
    invFun := sigConjLieInvolution p q
    left_inv := sigConjLieInvolution_involutive p q
    right_inv := sigConjLieInvolution_involutive p q
    map_add' := fun X Y ↦ (sigConjLieInvolution p q).map_add X Y
    map_smul' := fun r X ↦ by
      change sigConjLieInvolution p q ((r : ℂ) • X) = (r : ℂ) • sigConjLieInvolution p q X
      rw [(sigConjLieInvolution p q).map_smulₛₗ, Complex.conj_ofReal]
    map_lie' := fun {X Y} ↦ sigConjLieInvolution_map_lie p q X Y }

/-- Definitional unfolding of `UnitaryHoweDuality.sigConjRealLieEquiv`. -/
theorem sigConjRealLieEquiv_apply (p q : ℕ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    sigConjRealLieEquiv p q X = sigConjLieInvolution p q X := by
  rfl

/-- The indefinite unitary Lie subalgebra
$\mathfrak{u}(p, q) = \{ X \in \mathfrak{gl}_{p+q}(\mathbb{C}) \mid
\Sigma_{p,q} X + X^{\mathrm{H}} \Sigma_{p,q} = 0 \}$ as a real Lie subalgebra. -/
def indefiniteUnitaryLieSubalgebra (p q : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) where
  carrier := {X | sigMatrix p q * X + Xᴴ * sigMatrix p q = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
      at hX hY ⊢
    rw [add_add_add_comm, hX, hY, add_zero]
  smul_mem' r {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change sigMatrix p q * ((r : ℂ) • X) + ((r : ℂ) • X)ᴴ * sigMatrix p q = 0
    simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Complex.star_def, Complex.conj_ofReal, ← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    change sigMatrix p q * (X * Y - Y * X) + (X * Y - Y * X)ᴴ * sigMatrix p q = 0
    have hX' : Xᴴ * sigMatrix p q = -(sigMatrix p q * X) := eq_neg_of_add_eq_zero_right hX
    have hY' : Yᴴ * sigMatrix p q = -(sigMatrix p q * Y) := eq_neg_of_add_eq_zero_right hY
    calc
      sigMatrix p q * (X * Y - Y * X) + (X * Y - Y * X)ᴴ * sigMatrix p q
        = sigMatrix p q * (X * Y) - sigMatrix p q * (Y * X) +
            (Yᴴ * (Xᴴ * sigMatrix p q) - Xᴴ * (Yᴴ * sigMatrix p q)) := by
          simp only [Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
            Matrix.sub_mul, Matrix.mul_assoc]
      _ = sigMatrix p q * (X * Y) - sigMatrix p q * (Y * X) +
            (Yᴴ * (-(sigMatrix p q * X)) - Xᴴ * (-(sigMatrix p q * Y))) := by
          rw [hX', hY']
      _ = sigMatrix p q * (X * Y) - sigMatrix p q * (Y * X) +
            (-((Yᴴ * sigMatrix p q) * X) + ((Xᴴ * sigMatrix p q) * Y)) := by
          simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
      _ = sigMatrix p q * (X * Y) - sigMatrix p q * (Y * X) +
            (-(-(sigMatrix p q * Y) * X) + (-(sigMatrix p q * X) * Y)) := by
          rw [hX', hY']
      _ = 0 := by
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
          abel

/-- Membership criterion for `UnitaryHoweDuality.indefiniteUnitaryLieSubalgebra`. -/
theorem mem_indefiniteUnitaryLieSubalgebra_iff (p q : ℕ)
    {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    X ∈ indefiniteUnitaryLieSubalgebra p q ↔ sigMatrix p q * X + Xᴴ * sigMatrix p q = 0 :=
  Iff.rfl

/-- Fixed-point characterization
$\mathfrak{u}(p, q) = \mathfrak{gl}_{p+q}(\mathbb{C})^{\theta_{p,q}}$. -/
theorem mem_indefiniteUnitaryLieSubalgebra_iff_sigConj (p q : ℕ)
    {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} :
    X ∈ indefiniteUnitaryLieSubalgebra p q ↔ sigConjLieInvolution p q X = X := by
  rw [mem_indefiniteUnitaryLieSubalgebra_iff, sigConjLieInvolution_def]
  constructor
  · intro h
    have hX : Xᴴ * sigMatrix p q = -(sigMatrix p q * X) := eq_neg_of_add_eq_zero_right h
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, hX, Matrix.mul_neg, neg_neg,
      ← Matrix.mul_assoc, sigMatrix_mul_self, Matrix.one_mul]
  · intro h
    have h1 : -(Xᴴ * sigMatrix p q) = sigMatrix p q * X := by
      have h0 := congrArg (sigMatrix p q * ·) h
      simpa only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, sigMatrix_mul_self,
        Matrix.one_mul] using h0
    rw [← h1, neg_add_cancel]

/-- Real-form property: $\mathbb{C} \otimes_{\mathbb{R}} \mathfrak{u}(p, q) \cong
\mathfrak{gl}_{p+q}(\mathbb{C})$ via `TauCeti`'s `LinearMap.isBaseChange_complex_of_conj`. -/
theorem isBaseChange_indefiniteUnitaryLieSubalgebra (p q : ℕ) :
    IsBaseChange ℂ (indefiniteUnitaryLieSubalgebra p q).subtype := by
  refine LinearMap.isBaseChange_complex_of_conj (indefiniteUnitaryLieSubalgebra p q).subtype
    (K := sigConjLieInvolution p q) (sigConjLieInvolution_involutive p q)
    Subtype.val_injective ?_ ?_
  · intro X
    exact (mem_indefiniteUnitaryLieSubalgebra_iff_sigConj p q).mp X.2
  · intro X hX
    exact ⟨⟨X, (mem_indefiniteUnitaryLieSubalgebra_iff_sigConj p q).mpr hX⟩, rfl⟩

@[simp, grind =]
theorem sigConjLieInvolution_single (p q : ℕ) (a b : Fin p ⊕ Fin q) (c : ℂ) :
    sigConjLieInvolution p q (Matrix.single a b c) =
      -(PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign p q a *
        PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign p q b * star c) •
          Matrix.single b a (1 : ℂ) := by
  rw [sigConjLieInvolution_def]
  ext x y
  simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply, sigMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      by_cases hba : b = x ∧ a = y
      · rcases hba with ⟨rfl, rfl⟩
        simp [mul_assoc, mul_comm]
      · have hnot : ¬ (a = y ∧ b = x) := fun h ↦ hba ⟨h.2, h.1⟩
        simp [hba, hnot]
    · intro z _ hzx
      simp [hzx.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro x₁ _ hx₁y
    simp [hx₁y]
  · intro hy; exact absurd (Finset.mem_univ y) hy

end HarishChandraLie

/-! ### 4. Non-Vacuity Witness in `U(1, 1)` -/

section Witness

private noncomputable def boostMatrixOneOne : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℂ))

private lemma boostMatrixOneOne_mem :
    boostMatrixOneOne ∈ indefiniteUnitaryGroup 1 1 := by
  rw [mem_indefiniteUnitaryGroup_iff, sigMatrix_eq_fromBlocks]
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext a b
  rcases a with i | j <;> rcases b with i' | j'
  · fin_cases i; fin_cases i'
    simp [boostMatrixOneOne, Matrix.mul_apply, Fintype.sum_sum_type, hsqrt]
    norm_num
  · fin_cases i; fin_cases j'
    simp [boostMatrixOneOne, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases j; fin_cases i'
    simp [boostMatrixOneOne, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases j; fin_cases j'
    simp [boostMatrixOneOne, Matrix.mul_apply, Fintype.sum_sum_type, hsqrt]
    norm_num

/-- Non-vacuity witness for `UnitaryHoweDuality.indefiniteUnitaryGroup`: `U(1, 1)` contains a
non-compact boost element outside `maximalCompactSubgroup 1 1`. -/
theorem witness_indefiniteUnitaryGroup_not_compact_one_one :
    ∃ g : indefiniteUnitaryGroup 1 1, g ∉ maximalCompactSubgroup 1 1 := by
  refine ⟨⟨boostMatrixOneOne, boostMatrixOneOne_mem⟩, fun hk ↦ ?_⟩
  obtain ⟨u, v, heq⟩ := mem_maximalCompactSubgroup_iff_blocks.mp hk
  have h01 := congrFun (congrFun heq (.inl 0)) (.inr 0)
  simp [boostMatrixOneOne] at h01

end Witness

end UnitaryHoweDuality
