/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.JointHarmonicDecomposition
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.SignedWeightBijection
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Lowest $K$-Type Howe Duality for $(\mathrm{U}(p, q), \mathrm{U}(r, s))$

This module constructs the explicit joint-harmonic highest-weight vectors and compact Casimir
identities for the reductive dual pair $(\mathrm{U}(p, q), \mathrm{U}(r, s))$ on
`MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ` under standard Lean axioms:

1. **Explicit joint-harmonic highest-weight vector**: the minor-product polynomial
   `howeHighestWeightPoly` built from `blockMinor`, proved nonzero, homogeneous of exact particle
   degree, annihilated by all four contraction Laplacians (`jointHarmonicsSubmodule`), and a
   simultaneous `TauCeti.IsGlHighestWeightVector` for all four compact factors $\mathfrak{gl}_p$,
   $\mathfrak{gl}_q$, $\mathfrak{gl}_r$, $\mathfrak{gl}_s$ with explicit `TauCeti.glCasimir`
   eigenvalues.
2. **Non-vacuity witnesses**: explicit verification on $(\mathrm{U}(2, 0), \mathrm{U}(1, 1))$ and
   $(\mathrm{U}(2, 1), \mathrm{U}(2, 1))$.

## Main declarations

* `UnitaryHoweDuality.blockMinor`, `UnitaryHoweDuality.howeHighestWeightPoly`,
  `UnitaryHoweDuality.howeHighestWeightPoly_ne_zero`,
  `UnitaryHoweDuality.howeHighestWeightPoly_mem_particleSector`,
  `UnitaryHoweDuality.howeHighestWeightPoly_mem_jointHarmonicsSubmodule`.
* `UnitaryHoweDuality.weilPQPosLieHom`, `UnitaryHoweDuality.weilPQNegLieHom`,
  `UnitaryHoweDuality.weilRSPosLieHom`, `UnitaryHoweDuality.weilRSNegLieHom`.
* `UnitaryHoweDuality.isGlHighestWeightVector_howeHighestWeightPoly_pqPos`,
  `UnitaryHoweDuality.isGlHighestWeightVector_howeHighestWeightPoly_pqNeg`,
  `UnitaryHoweDuality.isGlHighestWeightVector_howeHighestWeightPoly_rsPos`,
  `UnitaryHoweDuality.isGlHighestWeightVector_howeHighestWeightPoly_rsNeg`.
* `UnitaryHoweDuality.howeCasimirPQPos_eigenvalue`,
  `UnitaryHoweDuality.howeCasimirPQNeg_eigenvalue`,
  `UnitaryHoweDuality.howeCasimirRSPos_eigenvalue`,
  `UnitaryHoweDuality.howeCasimirRSNeg_eigenvalue`.
-/

public section

namespace UnitaryHoweDuality

open WeylAlgebra
open scoped InnerProductSpace ComplexOrder Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Explicit Joint-Harmonic Highest-Weight Vector and Casimir Eigenvalues -/

section HighestWeightVector

/-- Minor determinant $\det(z_{\rho(a), \kappa(b)})_{1 \le a, b \le k}$ inside
`MvPolynomial (ModeIndex p q r s) ℂ`. -/
noncomputable def blockMinor {p q r s : ℕ} {σ₁ σ₂ : Type*} (k : ℕ)
    (row : Fin k ↪ σ₁) (col : Fin k ↪ σ₂)
    (pair : σ₁ → σ₂ → ModeIndex p q r s) : MvPolynomial (ModeIndex p q r s) ℂ :=
  Matrix.det (Matrix.of fun a b : Fin k ↦ MvPolynomial.X (pair (row a) (col b)))

theorem blockMinor_def {p q r s : ℕ} {σ₁ σ₂ : Type*} (k : ℕ)
    (row : Fin k ↪ σ₁) (col : Fin k ↪ σ₂) (pair : σ₁ → σ₂ → ModeIndex p q r s) :
    blockMinor k row col pair =
      Matrix.det (Matrix.of fun a b : Fin k ↦ MvPolynomial.X (pair (row a) (col b))) := by rfl

@[simp]
theorem blockMinor_zero {p q r s : ℕ} {σ₁ σ₂ : Type*}
    (row : Fin 0 ↪ σ₁) (col : Fin 0 ↪ σ₂) (pair : σ₁ → σ₂ → ModeIndex p q r s) :
    blockMinor 0 row col pair = 1 := by
  rw [blockMinor_def, Matrix.det_fin_zero]

private lemma isHomogeneous_prod_X {σ : Type*} {ι : Type*} (s : Finset ι) (f : ι → σ) :
    (∏ t ∈ s, (MvPolynomial.X (f t) : MvPolynomial σ ℂ)).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (MvPolynomial.isHomogeneous_X (R := ℂ) (f a)).mul ih

theorem blockMinor_isHomogeneous {p q r s : ℕ} {σ₁ σ₂ : Type*} (k : ℕ)
    (row : Fin k ↪ σ₁) (col : Fin k ↪ σ₂) (pair : σ₁ → σ₂ → ModeIndex p q r s) :
    (blockMinor k row col pair).IsHomogeneous k := by
  rw [blockMinor_def, Matrix.det_apply]
  change (∑ π : Equiv.Perm (Fin k), _) ∈ MvPolynomial.homogeneousSubmodule _ ℂ k
  refine Submodule.sum_mem _ fun π _ ↦ ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  refine Submodule.smul_mem _ _ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa [Matrix.of_apply] using
    isHomogeneous_prod_X Finset.univ fun t : Fin k ↦ pair (row (π t)) (col t)

theorem vars_blockMinor_subset {p q r s : ℕ} {σ₁ σ₂ : Type*} (k : ℕ)
    (row : Fin k ↪ σ₁) (col : Fin k ↪ σ₂) (pair : σ₁ → σ₂ → ModeIndex p q r s)
    {m : ModeIndex p q r s} (hm : m ∈ (blockMinor k row col pair).vars) :
    ∃ a b : Fin k, m = pair (row a) (col b) := by
  rw [blockMinor_def, Matrix.det_apply] at hm
  have hsum := MvPolynomial.vars_sum_subset (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun π : Equiv.Perm (Fin k) ↦
      Equiv.Perm.sign π • ∏ t : Fin k, MvPolynomial.X (pair (row (π t)) (col t))) hm
  rcases Finset.mem_biUnion.mp hsum with ⟨π, _, hπ⟩
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, MvPolynomial.smul_eq_C_mul] at hπ
  have hmul := MvPolynomial.vars_mul _ _ hπ
  rcases Finset.mem_union.mp hmul with hC | hprod
  · rw [MvPolynomial.vars_C] at hC
    exact absurd hC (Finset.notMem_empty _)
  · have hp := MvPolynomial.vars_prod
      (fun t : Fin k ↦ (MvPolynomial.X (pair (row (π t)) (col t)) :
        MvPolynomial (ModeIndex p q r s) ℂ)) hprod
    rcases Finset.mem_biUnion.mp hp with ⟨t, _, ht⟩
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at ht
    exact ⟨π t, t, ht⟩

private def topEmb {k n : ℕ} (hk : k ≤ n) : Fin k ↪ Fin n :=
  ⟨Fin.castLE hk, Fin.castLE_injective hk⟩

private def botEmb {k n : ℕ} (hk : k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun a ↦ Fin.rev (Fin.castLE hk a), Fin.rev_injective.comp (Fin.castLE_injective hk)⟩

private noncomputable def topMinorProd {p q r s : ℕ} {m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s) : MvPolynomial (ModeIndex p q r s) ℂ :=
  ∏ c : Fin (μ.rowLen 0),
    blockMinor (μ.colLen c)
      (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm))
      (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hn)) pair

private noncomputable def botMinorProd {p q r s : ℕ} {m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s) : MvPolynomial (ModeIndex p q r s) ℂ :=
  ∏ c : Fin (μ.rowLen 0),
    blockMinor (μ.colLen c)
      (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm))
      (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hn)) pair

private lemma sum_colLen_eq_card (μ : YoungDiagram) :
    (∑ c : Fin (μ.rowLen 0), μ.colLen c) = μ.card := by
  have h := sum_rowLen_eq_card μ.transpose (by rw [YoungDiagram.colLen_transpose])
  simp only [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] at h
  exact_mod_cast h

private lemma isHomogeneous_prod_fin {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℂ) (d : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (d i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma topMinorProd_isHomogeneous {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s) :
    (topMinorProd μ hm hn pair).IsHomogeneous μ.card := by
  rw [topMinorProd, ← sum_colLen_eq_card μ]
  exact isHomogeneous_prod_fin Finset.univ _ _ fun c _ ↦ blockMinor_isHomogeneous _ _ _ _

private lemma botMinorProd_isHomogeneous {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s) :
    (botMinorProd μ hm hn pair).IsHomogeneous μ.card := by
  rw [botMinorProd, ← sum_colLen_eq_card μ]
  exact isHomogeneous_prod_fin Finset.univ _ _ fun c _ ↦ blockMinor_isHomogeneous _ _ _ _

private lemma mem_vars_topMinorProd {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s)
    {v : ModeIndex p q r s} (hv : v ∈ (topMinorProd μ hm hn pair).vars) :
    ∃ i : Fin m, ∃ j : Fin n, i.1 < μ.colLen 0 ∧ j.1 < μ.colLen 0 ∧ v = pair i j := by
  have hp := MvPolynomial.vars_prod _ hv
  rcases Finset.mem_biUnion.mp hp with ⟨c, _, hc⟩
  rcases vars_blockMinor_subset _ _ _ _ hc with ⟨a, b, rfl⟩
  have hcol : μ.colLen c ≤ μ.colLen 0 := μ.colLen_anti 0 c (Nat.zero_le _)
  exact ⟨(topEmb _ a), (topEmb _ b), by dsimp [topEmb]; omega, by dsimp [topEmb]; omega, rfl⟩

private lemma mem_vars_botMinorProd {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s)
    {v : ModeIndex p q r s} (hv : v ∈ (botMinorProd μ hm hn pair).vars) :
    ∃ i : Fin m, ∃ j : Fin n,
      (Fin.rev i).1 < μ.colLen 0 ∧ (Fin.rev j).1 < μ.colLen 0 ∧ v = pair i j := by
  have hp := MvPolynomial.vars_prod _ hv
  rcases Finset.mem_biUnion.mp hp with ⟨c, _, hc⟩
  rcases vars_blockMinor_subset _ _ _ _ hc with ⟨a, b, rfl⟩
  have hcol : μ.colLen c ≤ μ.colLen 0 := μ.colLen_anti 0 c (Nat.zero_le _)
  refine ⟨(botEmb _ a), (botEmb _ b), ?_, ?_, rfl⟩ <;>
    · simp only [botEmb, Function.Embedding.coeFn_mk, Fin.rev_rev, Fin.val_castLE]
      omega

/-- Explicit minor-product joint-harmonic highest-weight polynomial for
`w : AdmissibleKWeights p q r s` inside `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`. -/
noncomputable def howeHighestWeightPoly (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ :=
  MvPolynomial.FischerSpace.toFischer
    (topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _) w.posPos_colLen_le
        (fun i α ↦ (.inl i, .inl α)) *
      botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _) w.posNeg_colLen_le
        (fun i β ↦ (.inl i, .inr β)) *
      botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _) w.negPos_colLen_le
        (fun j α ↦ (.inr j, .inl α)) *
      topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _) w.negNeg_colLen_le
        (fun j β ↦ (.inr j, .inr β)))

private lemma howeHighestWeightPoly_eq (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeHighestWeightPoly p q r s w = MvPolynomial.FischerSpace.toFischer
      (topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _) w.posPos_colLen_le
          (fun i α ↦ (.inl i, .inl α)) *
        botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _) w.posNeg_colLen_le
          (fun i β ↦ (.inl i, .inr β)) *
        botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _) w.negPos_colLen_le
          (fun j α ↦ (.inr j, .inl α)) *
        topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _) w.negNeg_colLen_le
          (fun j β ↦ (.inr j, .inr β))) := by rfl

theorem howeHighestWeightPoly_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeHighestWeightPoly p q r s w = MvPolynomial.FischerSpace.toFischer
      ((∏ c : Fin ((posPart w.posWeight).rowLen 0),
          blockMinor ((posPart w.posWeight).colLen c)
            ⟨Fin.castLE (le_trans ((posPart w.posWeight).colLen_anti 0 c (Nat.zero_le _))
              (posPart_colLen_zero_le _)),
              Fin.castLE_injective _⟩
            ⟨Fin.castLE (le_trans ((posPart w.posWeight).colLen_anti 0 c (Nat.zero_le _))
              w.posPos_colLen_le),
              Fin.castLE_injective _⟩
            (fun i α ↦ (.inl i, .inl α))) *
        (∏ c : Fin ((negPart w.posWeight).rowLen 0),
          blockMinor ((negPart w.posWeight).colLen c)
            ⟨fun a ↦ Fin.rev (Fin.castLE
              (le_trans ((negPart w.posWeight).colLen_anti 0 c (Nat.zero_le _))
                (negPart_colLen_zero_le _)) a),
              Fin.rev_injective.comp (Fin.castLE_injective _)⟩
            ⟨fun a ↦ Fin.rev (Fin.castLE
              (le_trans ((negPart w.posWeight).colLen_anti 0 c (Nat.zero_le _))
                w.posNeg_colLen_le) a),
              Fin.rev_injective.comp (Fin.castLE_injective _)⟩
            (fun i β ↦ (.inl i, .inr β))) *
        (∏ c : Fin ((negPart w.negWeight).rowLen 0),
          blockMinor ((negPart w.negWeight).colLen c)
            ⟨fun a ↦ Fin.rev (Fin.castLE
              (le_trans ((negPart w.negWeight).colLen_anti 0 c (Nat.zero_le _))
                (negPart_colLen_zero_le _)) a),
              Fin.rev_injective.comp (Fin.castLE_injective _)⟩
            ⟨fun a ↦ Fin.rev (Fin.castLE
              (le_trans ((negPart w.negWeight).colLen_anti 0 c (Nat.zero_le _))
                w.negPos_colLen_le) a),
              Fin.rev_injective.comp (Fin.castLE_injective _)⟩
            (fun j α ↦ (.inr j, .inl α))) *
        (∏ c : Fin ((posPart w.negWeight).rowLen 0),
          blockMinor ((posPart w.negWeight).colLen c)
            ⟨Fin.castLE (le_trans ((posPart w.negWeight).colLen_anti 0 c (Nat.zero_le _))
              (posPart_colLen_zero_le _)),
              Fin.castLE_injective _⟩
            ⟨Fin.castLE (le_trans ((posPart w.negWeight).colLen_anti 0 c (Nat.zero_le _))
              w.negNeg_colLen_le),
              Fin.castLE_injective _⟩
            (fun j β ↦ (.inr j, .inr β)))) := by rfl

private lemma eval_blockMinor_topEmb {p q r s m n : ℕ} (φ : ModeIndex p q r s → ℂ)
    (k : ℕ) (hm : k ≤ m) (hn : k ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s)
    (hφ : ∀ a b : Fin k, φ (pair (topEmb hm a) (topEmb hn b)) = if a = b then 1 else 0) :
    MvPolynomial.eval φ (blockMinor k (topEmb hm) (topEmb hn) pair) = 1 := by
  rw [blockMinor_def, RingHom.map_det]
  have hmat : (MvPolynomial.eval φ).mapMatrix
      (Matrix.of fun a b : Fin k ↦ MvPolynomial.X (pair (topEmb hm a) (topEmb hn b))) = 1 := by
    ext a b
    simp [Matrix.one_apply, hφ a b]
  rw [hmat, Matrix.det_one]

private lemma eval_blockMinor_botEmb {p q r s m n : ℕ} (φ : ModeIndex p q r s → ℂ)
    (k : ℕ) (hm : k ≤ m) (hn : k ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s)
    (hφ : ∀ a b : Fin k, φ (pair (botEmb hm a) (botEmb hn b)) = if a = b then 1 else 0) :
    MvPolynomial.eval φ (blockMinor k (botEmb hm) (botEmb hn) pair) = 1 := by
  rw [blockMinor_def, RingHom.map_det]
  have hmat : (MvPolynomial.eval φ).mapMatrix
      (Matrix.of fun a b : Fin k ↦ MvPolynomial.X (pair (botEmb hm a) (botEmb hn b))) = 1 := by
    ext a b
    simp [Matrix.one_apply, hφ a b]
  rw [hmat, Matrix.det_one]

/-- Nonvanishing of `howeHighestWeightPoly` via diagonal minor evaluation. -/
theorem howeHighestWeightPoly_ne_zero (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeHighestWeightPoly p q r s w ≠ 0 := by
  let φ : ModeIndex p q r s → ℂ := fun m ↦ match m.1, m.2 with
    | .inl i, .inl α => if i.1 = α.1 then 1 else 0
    | .inl i, .inr β => if (Fin.rev i).1 = (Fin.rev β).1 then 1 else 0
    | .inr j, .inl α => if (Fin.rev j).1 = (Fin.rev α).1 then 1 else 0
    | .inr j, .inr β => if j.1 = β.1 then 1 else 0
  intro h0
  have hev := congrArg (fun x ↦ MvPolynomial.eval φ (MvPolynomial.FischerSpace.ofFischer x)) h0
  have hf0 : MvPolynomial.FischerSpace.ofFischer
      (0 : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) = 0 := by
    rw [← MvPolynomial.FischerSpace.toFischer_zero, MvPolynomial.FischerSpace.ofFischer_toFischer]
  rw [howeHighestWeightPoly, MvPolynomial.FischerSpace.ofFischer_toFischer, hf0, map_zero] at hev
  have htop1 : MvPolynomial.eval φ (topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _)
      w.posPos_colLen_le (fun i α ↦ (.inl i, .inl α))) = 1 := by
    rw [topMinorProd, map_prod]
    exact Finset.prod_eq_one fun c _ ↦ eval_blockMinor_topEmb φ _ _ _ _ fun a b ↦ by
      simp [φ, topEmb, Fin.ext_iff]
  have hbot1 : MvPolynomial.eval φ (botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _)
      w.posNeg_colLen_le (fun i β ↦ (.inl i, .inr β))) = 1 := by
    rw [botMinorProd, map_prod]
    exact Finset.prod_eq_one fun c _ ↦ eval_blockMinor_botEmb φ _ _ _ _ fun a b ↦ by
      simp only [φ, botEmb, Function.Embedding.coeFn_mk, Fin.rev_rev, Fin.val_castLE]
      simp [Fin.ext_iff]
  have hbot2 : MvPolynomial.eval φ (botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _)
      w.negPos_colLen_le (fun j α ↦ (.inr j, .inl α))) = 1 := by
    rw [botMinorProd, map_prod]
    exact Finset.prod_eq_one fun c _ ↦ eval_blockMinor_botEmb φ _ _ _ _ fun a b ↦ by
      simp only [φ, botEmb, Function.Embedding.coeFn_mk, Fin.rev_rev, Fin.val_castLE]
      simp [Fin.ext_iff]
  have htop2 : MvPolynomial.eval φ (topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _)
      w.negNeg_colLen_le (fun j β ↦ (.inr j, .inr β))) = 1 := by
    rw [topMinorProd, map_prod]
    exact Finset.prod_eq_one fun c _ ↦ eval_blockMinor_topEmb φ _ _ _ _ fun a b ↦ by
      simp [φ, topEmb, Fin.ext_iff]
  simp only [map_mul, htop1, hbot1, hbot2, htop2, mul_one] at hev
  exact one_ne_zero hev

/-- Exact particle-number degree of `howeHighestWeightPoly`. -/
theorem howeHighestWeightPoly_mem_particleSector (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    howeHighestWeightPoly p q r s w ∈ particleSector (ModeIndex p q r s)
      ((posPart w.posWeight).card + (negPart w.posWeight).card +
        (negPart w.negWeight).card + (posPart w.negWeight).card) := by
  rw [mem_particleSector_iff, howeHighestWeightPoly, MvPolynomial.FischerSpace.ofFischer_toFischer]
  exact (((topMinorProd_isHomogeneous _ _ _ _).mul
      (botMinorProd_isHomogeneous _ _ _ _)).mul
      (botMinorProd_isHomogeneous _ _ _ _)).mul
      (topMinorProd_isHomogeneous _ _ _ _)

private lemma notMem_topMinorProd_of {p q r s m n : ℕ} {μ : YoungDiagram}
    {hm : μ.colLen 0 ≤ m} {hn : μ.colLen 0 ≤ n} {pair : Fin m → Fin n → ModeIndex p q r s}
    {v : ModeIndex p q r s} (hp : ∀ i j, i.1 < μ.colLen 0 → j.1 < μ.colLen 0 → v ≠ pair i j) :
    v ∉ (topMinorProd μ hm hn pair).vars := fun hv ↦ by
  obtain ⟨i, j, hi, hj, rfl⟩ := mem_vars_topMinorProd _ _ _ _ hv
  exact hp i j hi hj rfl

private lemma notMem_botMinorProd_of {p q r s m n : ℕ} {μ : YoungDiagram}
    {hm : μ.colLen 0 ≤ m} {hn : μ.colLen 0 ≤ n} {pair : Fin m → Fin n → ModeIndex p q r s}
    {v : ModeIndex p q r s}
    (hp : ∀ i j, (Fin.rev i).1 < μ.colLen 0 → (Fin.rev j).1 < μ.colLen 0 → v ≠ pair i j) :
    v ∉ (botMinorProd μ hm hn pair).vars := fun hv ↦ by
  obtain ⟨i, j, hi, hj, rfl⟩ := mem_vars_botMinorProd _ _ _ _ hv
  exact hp i j hi hj rfl

private lemma notMem_vars_howePoly_of_disjoint {p q r s : ℕ} (w : AdmissibleKWeights p q r s) :
    (∀ i : Fin p, ∀ α : Fin r, ¬(α.1 < (posPart w.posWeight).colLen 0) →
        (.inl i, .inl α) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ i : Fin p, ∀ β : Fin s, ¬((Fin.rev β).1 < (negPart w.posWeight).colLen 0) →
        (.inl i, .inr β) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ j : Fin q, ∀ α : Fin r, ¬((Fin.rev α).1 < (negPart w.negWeight).colLen 0) →
        (.inr j, .inl α) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ j : Fin q, ∀ β : Fin s, ¬(β.1 < (posPart w.negWeight).colLen 0) →
        (.inr j, .inr β) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ i : Fin p, ∀ α : Fin r, ¬(i.1 < (posPart w.posWeight).colLen 0) →
        (.inl i, .inl α) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ i : Fin p, ∀ β : Fin s, ¬((Fin.rev i).1 < (negPart w.posWeight).colLen 0) →
        (.inl i, .inr β) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ j : Fin q, ∀ α : Fin r, ¬((Fin.rev j).1 < (negPart w.negWeight).colLen 0) →
        (.inr j, .inl α) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) ∧
    (∀ j : Fin q, ∀ β : Fin s, ¬(j.1 < (posPart w.negWeight).colLen 0) →
        (.inr j, .inr β) ∉ (howeHighestWeightPoly p q r s w).ofFischer.vars) := by
  have hdisj : ∀ {A B C D : MvPolynomial (ModeIndex p q r s) ℂ} {v : ModeIndex p q r s},
      v ∉ A.vars → v ∉ B.vars → v ∉ C.vars → v ∉ D.vars → v ∉ (A * B * C * D).vars := by
    intro A B C D v hA hB hC hD hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hABC | hD'
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hABC) with hAB | hC'
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hAB) with hA' | hB'
        · exact hA hA'
        · exact hB hB'
      · exact hC hC'
    · exact hD hD'
  simp only [howeHighestWeightPoly, MvPolynomial.FischerSpace.ofFischer_toFischer]
  refine ⟨
    fun i α h ↦ hdisj
      (notMem_topMinorProd_of fun _ _ _ h1 heq ↦ h (Sum.inl.inj (Prod.mk.inj heq).2 ▸ h1))
      (notMem_botMinorProd_of (by simp)) (notMem_botMinorProd_of (by simp))
      (notMem_topMinorProd_of (by simp)),
    fun i β h ↦ hdisj
      (notMem_topMinorProd_of (by simp))
      (notMem_botMinorProd_of fun _ _ _ h1 heq ↦ h (Sum.inr.inj (Prod.mk.inj heq).2 ▸ h1))
      (notMem_botMinorProd_of (by simp)) (notMem_topMinorProd_of (by simp)),
    fun j α h ↦ hdisj
      (notMem_topMinorProd_of (by simp)) (notMem_botMinorProd_of (by simp))
      (notMem_botMinorProd_of fun _ _ _ h1 heq ↦ h (Sum.inl.inj (Prod.mk.inj heq).2 ▸ h1))
      (notMem_topMinorProd_of (by simp)),
    fun j β h ↦ hdisj
      (notMem_topMinorProd_of (by simp)) (notMem_botMinorProd_of (by simp))
      (notMem_botMinorProd_of (by simp))
      (notMem_topMinorProd_of fun _ _ _ h1 heq ↦ h (Sum.inr.inj (Prod.mk.inj heq).2 ▸ h1)),
    fun i α h ↦ hdisj
      (notMem_topMinorProd_of fun _ _ h0 _ heq ↦ h (Sum.inl.inj (Prod.mk.inj heq).1 ▸ h0))
      (notMem_botMinorProd_of (by simp)) (notMem_botMinorProd_of (by simp))
      (notMem_topMinorProd_of (by simp)),
    fun i β h ↦ hdisj
      (notMem_topMinorProd_of (by simp))
      (notMem_botMinorProd_of fun _ _ h0 _ heq ↦ h (Sum.inl.inj (Prod.mk.inj heq).1 ▸ h0))
      (notMem_botMinorProd_of (by simp)) (notMem_topMinorProd_of (by simp)),
    fun j α h ↦ hdisj
      (notMem_topMinorProd_of (by simp)) (notMem_botMinorProd_of (by simp))
      (notMem_botMinorProd_of fun _ _ h0 _ heq ↦ h (Sum.inr.inj (Prod.mk.inj heq).1 ▸ h0))
      (notMem_topMinorProd_of (by simp)),
    fun j β h ↦ hdisj
      (notMem_topMinorProd_of (by simp)) (notMem_botMinorProd_of (by simp))
      (notMem_botMinorProd_of (by simp))
      (notMem_topMinorProd_of fun _ _ h0 _ heq ↦ h (Sum.inr.inj (Prod.mk.inj heq).1 ▸ h0))⟩

private lemma fockRep_D_mul_D_eq_zero_of_disjoint {σ : Type*} {a b : σ}
    {P : MvPolynomial.FischerSpace σ ℂ} (h : a ∉ P.ofFischer.vars ∨ b ∉ P.ofFischer.vars) :
    fockRep σ (D ℂ a * D ℂ b) P = 0 := by
  rw [map_mul, mul_apply_eq_comp, fockRep_D, fockRep_D,
    MvPolynomial.FischerSpace.ofFischer_toFischer]
  rcases h with ha | hb
  · rw [MvPolynomial.pderiv_comm, MvPolynomial.pderiv_eq_zero_of_notMem_vars ha,
      map_zero, MvPolynomial.FischerSpace.toFischer_zero]
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hb, map_zero,
      MvPolynomial.FischerSpace.toFischer_zero]

/-- **Joint harmonicity**: `howeHighestWeightPoly p q r s w` is annihilated by all four
contraction Laplacians. -/
theorem howeHighestWeightPoly_mem_jointHarmonicsSubmodule (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    howeHighestWeightPoly p q r s w ∈ jointHarmonicsSubmodule p q r s := by
  have hd := notMem_vars_howePoly_of_disjoint w
  rw [mem_jointHarmonicsSubmodule_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun α β ↦ ?_, fun α β ↦ ?_⟩
  · rw [contractionLaplacianPQPos_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ fockRep_D_mul_D_eq_zero_of_disjoint ?_
    by_cases hα : α.1 < (posPart w.posWeight).colLen 0
    · exact Or.inr (hd.2.2.1 j α (by have := w.colLen_sum_pos_le; rw [Fin.val_rev]; omega))
    · exact Or.inl (hd.1 i α hα)
  · rw [contractionLaplacianPQNeg_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun β _ ↦ fockRep_D_mul_D_eq_zero_of_disjoint ?_
    by_cases hβ : β.1 < (posPart w.negWeight).colLen 0
    · exact Or.inl (hd.2.1 i β (by have := w.colLen_sum_neg_le; rw [Fin.val_rev]; omega))
    · exact Or.inr (hd.2.2.2.1 j β hβ)
  · rw [contractionLaplacianRSPos_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ fockRep_D_mul_D_eq_zero_of_disjoint ?_
    by_cases hi : i.1 < (posPart w.posWeight).colLen 0
    · refine Or.inr (hd.2.2.2.2.2.1 i β ?_)
      have := posPart_negPart_colLen_sum_le w.posWeight; rw [Fin.val_rev]; omega
    · exact Or.inl (hd.2.2.2.2.1 i α hi)
  · rw [contractionLaplacianRSNeg_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ fockRep_D_mul_D_eq_zero_of_disjoint ?_
    by_cases hj : j.1 < (posPart w.negWeight).colLen 0
    · refine Or.inl (hd.2.2.2.2.2.2.1 j α ?_)
      have := posPart_negPart_colLen_sum_le w.negWeight; rw [Fin.val_rev]; omega
    · exact Or.inr (hd.2.2.2.2.2.2.2 j β hj)

private def blockInlLieHom (p q : ℕ) :
    Matrix (Fin p) (Fin p) ℂ →ₗ⁅ℂ⁆ Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ where
  toFun A := Matrix.fromBlocks A 0 0 0
  map_add' A B := by ext (_ | _) (_ | _) <;> simp
  map_smul' c A := by ext (_ | _) (_ | _) <;> simp
  map_lie' {A B} := by
    simp only [Ring.lie_def, Matrix.fromBlocks_multiply]
    ext (_ | _) (_ | _) <;> simp

private def blockInrLieHom (p q : ℕ) :
    Matrix (Fin q) (Fin q) ℂ →ₗ⁅ℂ⁆ Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ where
  toFun B := Matrix.fromBlocks 0 0 0 B
  map_add' A B := by ext (_ | _) (_ | _) <;> simp
  map_smul' c A := by ext (_ | _) (_ | _) <;> simp
  map_lie' {A B} := by
    simp only [Ring.lie_def, Matrix.fromBlocks_multiply]
    ext (_ | _) (_ | _) <;> simp

/-- Lie homomorphism $\mathfrak{gl}_p(\mathbb{C}) \to \mathrm{End}_{\mathbb{C}}(\mathcal{F})$
given by `fockRep ∘ weilLieHomPQ ∘ blockInlLieHom`. -/
noncomputable def weilPQPosLieHom (p q r s : ℕ) :
    Matrix (Fin p) (Fin p) ℂ →ₗ⁅ℂ⁆
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ →ₗ[ℂ]
        MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  ((fockRep (ModeIndex p q r s)).toLieHom).comp ((weilLieHomPQ p q r s).comp (blockInlLieHom p q))

/-- Lie homomorphism $\mathfrak{gl}_q(\mathbb{C}) \to \mathrm{End}_{\mathbb{C}}(\mathcal{F})$
given by `fockRep ∘ weilLieHomPQ ∘ blockInrLieHom`. -/
noncomputable def weilPQNegLieHom (p q r s : ℕ) :
    Matrix (Fin q) (Fin q) ℂ →ₗ⁅ℂ⁆
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ →ₗ[ℂ]
        MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  ((fockRep (ModeIndex p q r s)).toLieHom).comp ((weilLieHomPQ p q r s).comp (blockInrLieHom p q))

/-- Lie homomorphism $\mathfrak{gl}_r(\mathbb{C}) \to \mathrm{End}_{\mathbb{C}}(\mathcal{F})$
given by `fockRep ∘ weilLieHomRS ∘ blockInlLieHom`. -/
noncomputable def weilRSPosLieHom (p q r s : ℕ) :
    Matrix (Fin r) (Fin r) ℂ →ₗ⁅ℂ⁆
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ →ₗ[ℂ]
        MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  ((fockRep (ModeIndex p q r s)).toLieHom).comp ((weilLieHomRS p q r s).comp (blockInlLieHom r s))

/-- Lie homomorphism $\mathfrak{gl}_s(\mathbb{C}) \to \mathrm{End}_{\mathbb{C}}(\mathcal{F})$
given by `fockRep ∘ weilLieHomRS ∘ blockInrLieHom`. -/
noncomputable def weilRSNegLieHom (p q r s : ℕ) :
    Matrix (Fin s) (Fin s) ℂ →ₗ⁅ℂ⁆
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ →ₗ[ℂ]
        MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  ((fockRep (ModeIndex p q r s)).toLieHom).comp ((weilLieHomRS p q r s).comp (blockInrLieHom r s))

@[simp]
theorem weilPQPosLieHom_apply (p q r s : ℕ) (A : Matrix (Fin p) (Fin p) ℂ) :
    weilPQPosLieHom p q r s A =
      fockRep (ModeIndex p q r s) (weilLieHomPQ p q r s (Matrix.fromBlocks A 0 0 0)) := by
  simp [weilPQPosLieHom, blockInlLieHom]

@[simp]
theorem weilPQNegLieHom_apply (p q r s : ℕ) (B : Matrix (Fin q) (Fin q) ℂ) :
    weilPQNegLieHom p q r s B =
      fockRep (ModeIndex p q r s) (weilLieHomPQ p q r s (Matrix.fromBlocks 0 0 0 B)) := by
  simp [weilPQNegLieHom, blockInrLieHom]

@[simp]
theorem weilRSPosLieHom_apply (p q r s : ℕ) (C : Matrix (Fin r) (Fin r) ℂ) :
    weilRSPosLieHom p q r s C =
      fockRep (ModeIndex p q r s) (weilLieHomRS p q r s (Matrix.fromBlocks C 0 0 0)) := by
  simp [weilRSPosLieHom, blockInlLieHom]

@[simp]
theorem weilRSNegLieHom_apply (p q r s : ℕ) (D : Matrix (Fin s) (Fin s) ℂ) :
    weilRSNegLieHom p q r s D =
      fockRep (ModeIndex p q r s) (weilLieHomRS p q r s (Matrix.fromBlocks 0 0 0 D)) := by
  simp [weilRSNegLieHom, blockInrLieHom]

/-- Explicit non-global `LieRingModule` wrapper for $\mathfrak{gl}_p(\mathbb{C})$ on Fock space. -/
@[instance_reducible]
noncomputable def howeLieRingModulePQPos (p q r s : ℕ) :
    LieRingModule (Matrix (Fin p) (Fin p) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  LieRingModule.compLieHom _ (weilPQPosLieHom p q r s)

/-- Explicit non-global `LieModule` wrapper for $\mathfrak{gl}_p(\mathbb{C})$ on Fock space. -/
theorem howeLieModulePQPos (p q r s : ℕ) :
    @LieModule ℂ (Matrix (Fin p) (Fin p) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
      _ _ _ _ _ (howeLieRingModulePQPos p q r s) :=
  LieModule.compLieHom _ (weilPQPosLieHom p q r s)

/-- Explicit non-global `LieRingModule` wrapper for $\mathfrak{gl}_q(\mathbb{C})$ on Fock space. -/
@[instance_reducible]
noncomputable def howeLieRingModulePQNeg (p q r s : ℕ) :
    LieRingModule (Matrix (Fin q) (Fin q) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  LieRingModule.compLieHom _ (weilPQNegLieHom p q r s)

/-- Explicit non-global `LieModule` wrapper for $\mathfrak{gl}_q(\mathbb{C})$ on Fock space. -/
theorem howeLieModulePQNeg (p q r s : ℕ) :
    @LieModule ℂ (Matrix (Fin q) (Fin q) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
      _ _ _ _ _ (howeLieRingModulePQNeg p q r s) :=
  LieModule.compLieHom _ (weilPQNegLieHom p q r s)

/-- Explicit non-global `LieRingModule` wrapper for $\mathfrak{gl}_r(\mathbb{C})$ on Fock space. -/
@[instance_reducible]
noncomputable def howeLieRingModuleRSPos (p q r s : ℕ) :
    LieRingModule (Matrix (Fin r) (Fin r) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  LieRingModule.compLieHom _ (weilRSPosLieHom p q r s)

/-- Explicit non-global `LieModule` wrapper for $\mathfrak{gl}_r(\mathbb{C})$ on Fock space. -/
theorem howeLieModuleRSPos (p q r s : ℕ) :
    @LieModule ℂ (Matrix (Fin r) (Fin r) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
      _ _ _ _ _ (howeLieRingModuleRSPos p q r s) :=
  LieModule.compLieHom _ (weilRSPosLieHom p q r s)

/-- Explicit non-global `LieRingModule` wrapper for $\mathfrak{gl}_s(\mathbb{C})$ on Fock space. -/
@[instance_reducible]
noncomputable def howeLieRingModuleRSNeg (p q r s : ℕ) :
    LieRingModule (Matrix (Fin s) (Fin s) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  LieRingModule.compLieHom _ (weilRSNegLieHom p q r s)

/-- Explicit non-global `LieModule` wrapper for $\mathfrak{gl}_s(\mathbb{C})$ on Fock space. -/
theorem howeLieModuleRSNeg (p q r s : ℕ) :
    @LieModule ℂ (Matrix (Fin s) (Fin s) ℂ) (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
      _ _ _ _ _ (howeLieRingModuleRSNeg p q r s) :=
  LieModule.compLieHom _ (weilRSNegLieHom p q r s)

theorem howeLieRingModulePQPos_bracket (p q r s : ℕ) (A : Matrix (Fin p) (Fin p) ℂ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    @Bracket.bracket _ _ (howeLieRingModulePQPos p q r s).toBracket A P =
      weilPQPosLieHom p q r s A P := by rfl

theorem howeLieRingModulePQNeg_bracket (p q r s : ℕ) (B : Matrix (Fin q) (Fin q) ℂ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    @Bracket.bracket _ _ (howeLieRingModulePQNeg p q r s).toBracket B P =
      weilPQNegLieHom p q r s B P := by rfl

theorem howeLieRingModuleRSPos_bracket (p q r s : ℕ) (C : Matrix (Fin r) (Fin r) ℂ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    @Bracket.bracket _ _ (howeLieRingModuleRSPos p q r s).toBracket C P =
      weilRSPosLieHom p q r s C P := by rfl

theorem howeLieRingModuleRSNeg_bracket (p q r s : ℕ) (D : Matrix (Fin s) (Fin s) ℂ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    @Bracket.bracket _ _ (howeLieRingModuleRSNeg p q r s).toBracket D P =
      weilRSNegLieHom p q r s D P := by rfl

namespace PQPos
end PQPos
namespace PQNeg
end PQNeg
namespace RSPos
end RSPos
namespace RSNeg
end RSNeg

scoped[UnitaryHoweDuality.PQPos] attribute [instance]
  UnitaryHoweDuality.howeLieRingModulePQPos UnitaryHoweDuality.howeLieModulePQPos
scoped[UnitaryHoweDuality.PQNeg] attribute [instance]
  UnitaryHoweDuality.howeLieRingModulePQNeg UnitaryHoweDuality.howeLieModulePQNeg
scoped[UnitaryHoweDuality.RSPos] attribute [instance]
  UnitaryHoweDuality.howeLieRingModuleRSPos UnitaryHoweDuality.howeLieModuleRSPos
scoped[UnitaryHoweDuality.RSNeg] attribute [instance]
  UnitaryHoweDuality.howeLieRingModuleRSNeg UnitaryHoweDuality.howeLieModuleRSNeg

private noncomputable def pairDiffOp {σ α β : Type*} [Fintype β]
    (pair : α → β → σ) (a₁ a₂ : α) : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  ∑ b : β, (LinearMap.mulLeft ℂ (MvPolynomial.X (pair a₁ b))).comp
    (MvPolynomial.pderiv (pair a₂ b)).toLinearMap

private lemma pairDiffOp_apply {σ α β : Type*} [Fintype β]
    (pair : α → β → σ) (a₁ a₂ : α) (f : MvPolynomial σ ℂ) :
    pairDiffOp pair a₁ a₂ f =
      ∑ b : β, MvPolynomial.X (pair a₁ b) * MvPolynomial.pderiv (pair a₂ b) f := by
  simp only [pairDiffOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe]

private lemma pairDiffOp_mul {σ α β : Type*} [Fintype β] (pair : α → β → σ) (a₁ a₂ : α)
    (f g : MvPolynomial σ ℂ) :
    pairDiffOp pair a₁ a₂ (f * g) =
      pairDiffOp pair a₁ a₂ f * g + f * pairDiffOp pair a₁ a₂ g := by
  simp only [pairDiffOp_apply, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma pairDiffOp_eq_zero_of_notMem_vars {σ α β : Type*} [Fintype β]
    (pair : α → β → σ) (a₁ a₂ : α) {f : MvPolynomial σ ℂ}
    (hf : ∀ b : β, pair a₂ b ∉ f.vars) : pairDiffOp pair a₁ a₂ f = 0 := by
  rw [pairDiffOp_apply]
  exact Finset.sum_eq_zero fun b _ ↦ by
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hf b), mul_zero]

private lemma leibniz_prod_smul {ι R : Type*} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (δ : R →ₗ[ℂ] R)
    (hL : ∀ f g : R, δ (f * g) = δ f * g + f * δ g) (s : Finset ι)
    (f : ι → R) (c : ι → ℂ) (hf : ∀ i ∈ s, δ (f i) = c i • f i) :
    δ (∏ i ∈ s, f i) = (∑ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  have h1 : δ 1 = 0 := by
    have h0 : δ 1 + δ 1 = δ 1 + 0 := by simpa [one_mul, add_zero] using (hL 1 1).symm
    exact add_left_cancel h0
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hL,
      hf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      smul_mul_assoc, mul_smul_comm, add_smul]

private lemma leibniz_prod_zero {ι R : Type*} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (δ : R →ₗ[ℂ] R)
    (hL : ∀ f g : R, δ (f * g) = δ f * g + f * δ g) (s : Finset ι)
    (f : ι → R) (hf : ∀ i ∈ s, δ (f i) = 0) : δ (∏ i ∈ s, f i) = 0 := by
  have h := leibniz_prod_smul δ hL s f (fun _ ↦ 0) fun i hi ↦ by rw [hf i hi, zero_smul]
  simpa using h

private lemma derivation_det_eq_sum_updateRow {R : Type*} [CommRing R] [Module ℂ R]
    (δ : R →ₗ[ℂ] R) (hL : ∀ f g : R, δ (f * g) = δ f * g + f * δ g) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) :
    δ M.det = ∑ x : Fin k, (M.updateRow x fun y ↦ δ (M x y)).det := by
  have hcol : ∀ (N : Matrix (Fin k) (Fin k) R),
      δ N.det = ∑ y : Fin k, (N.updateCol y fun x ↦ δ (N x y)).det := fun N ↦ by
    rw [Matrix.det_apply, map_sum]
    have hterm : ∀ π : Equiv.Perm (Fin k),
        δ (Equiv.Perm.sign π • ∏ y : Fin k, N (π y) y) =
          ∑ y : Fin k, Equiv.Perm.sign π •
            ∏ t : Fin k, (N.updateCol y fun x ↦ δ (N x y)) (π t) t := fun π ↦ by
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, map_smul]
      have hdprod : δ (∏ t : Fin k, N (π t) t) =
          ∑ y : Fin k, ∏ t : Fin k, (N.updateCol y fun x ↦ δ (N x y)) (π t) t := by
        have h1 : δ 1 = 0 := by
          have h0 : δ 1 + δ 1 = δ 1 + 0 := by simpa [one_mul, add_zero] using (hL 1 1).symm
          exact add_left_cancel h0
        have hind : ∀ s : Finset (Fin k),
            δ (∏ t ∈ s, N (π t) t) =
              ∑ y ∈ s, ∏ t ∈ s, if t = y then δ (N (π t) t) else N (π t) t := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp [h1]
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, hL, ih, Finset.sum_insert ha, Finset.mul_sum,
              Finset.prod_insert ha]
            simp only [ite_true]
            have hleft : (∏ t ∈ s, if t = a then δ (N (π t) t) else N (π t) t) =
                ∏ t ∈ s, N (π t) t :=
              Finset.prod_congr rfl fun t ht ↦ by simp [ne_of_mem_of_not_mem ht ha]
            rw [hleft]
            congr 1
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hya : a ≠ y := fun hay ↦ ha (hay ▸ hy)
            rw [Finset.prod_insert ha]
            simp [hya]
        rw [hind Finset.univ]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
        by_cases hty : t = y
        · subst hty; simp [Matrix.updateCol_self]
        · simp [hty]
      rw [hdprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Int.cast_smul_eq_zsmul ℂ, ← Units.smul_def]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Matrix.det_apply]
  rw [← Matrix.det_transpose M, hcol Mᵀ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Matrix.det_transpose (M.updateRow x fun y ↦ δ (M x y))]
  congr 1
  ext a b
  by_cases hb : b = x
  · subst hb; simp [Matrix.updateCol_self, Matrix.updateRow_self]
  · simp [Matrix.updateCol_ne hb, Matrix.updateRow_ne hb]

private lemma pairDiffOp_blockMinor {p q r s k : ℕ} {σ₁ σ₂ : Type*} [Fintype σ₂]
    [DecidableEq σ₁] (pair : σ₁ → σ₂ → ModeIndex p q r s)
    (hpair : ∀ a₁ a₂ b₁ b₂, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (row : Fin k ↪ σ₁) (col : Fin k ↪ σ₂) (a₁ a₂ : σ₁) :
    (a₁ = a₂ → pairDiffOp pair a₁ a₁ (blockMinor k row col pair) =
      (if a₁ ∈ Set.range row then (1 : ℂ) else 0) • blockMinor k row col pair) ∧
    (a₁ ≠ a₂ → (a₂ ∈ Set.range row → a₁ ∈ Set.range row) →
      pairDiffOp pair a₁ a₂ (blockMinor k row col pair) = 0) := by
  classical
  have hsingle : ∀ x y : Fin k, pairDiffOp pair a₁ a₂ (MvPolynomial.X (pair (row x) (col y))) =
      if row x = a₂ then MvPolynomial.X (pair a₁ (col y)) else 0 := fun x y ↦ by
    rw [pairDiffOp_apply]
    by_cases hrx : row x = a₂
    · simp only [hrx, ite_true]
      have hzero : ∀ b : σ₂, b ≠ col y →
          MvPolynomial.X (pair a₁ b) *
            MvPolynomial.pderiv (pair a₂ b) (MvPolynomial.X (pair a₂ (col y))) = 0 :=
        fun b hb ↦ by
          rw [MvPolynomial.pderiv_X_of_ne (R := ℂ)
            (fun heq ↦ hb (hpair a₂ a₂ (col y) b heq).2.symm), mul_zero]
      rw [Finset.sum_eq_single (col y) (fun b _ hb ↦ hzero b hb)
        (fun hc ↦ absurd (Finset.mem_univ _) hc)]
      rw [MvPolynomial.pderiv_X_self, mul_one]
    · simp only [hrx, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [MvPolynomial.pderiv_X_of_ne (fun heq ↦ hrx (hpair (row x) a₂ (col y) b heq).1),
        mul_zero]
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (ModeIndex p q r s) ℂ) :=
    Matrix.of fun x y ↦ MvPolynomial.X (pair (row x) (col y))
  have hdet : pairDiffOp pair a₁ a₂ (blockMinor k row col pair) =
      ∑ x : Fin k, (M.updateRow x fun y ↦
        if row x = a₂ then MvPolynomial.X (pair a₁ (col y)) else 0).det := by
    rw [blockMinor_def, derivation_det_eq_sum_updateRow _ (pairDiffOp_mul pair a₁ a₂)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; ext x' y'
    by_cases hx : x' = x
    · subst hx; simp [M, hsingle x' y']
    · simp [M, Matrix.updateRow_ne hx]
  constructor
  · rintro rfl
    rw [hdet]
    by_cases hr : a₁ ∈ Set.range row
    · rcases hr with ⟨x₀, hx₀⟩
      simp only [show a₁ ∈ Set.range row from ⟨x₀, hx₀⟩, ite_true]
      rw [one_smul, Finset.sum_eq_single x₀
        (fun x _ hx ↦ Matrix.det_eq_zero_of_row_eq_zero x fun y ↦ by
          have hne : row x ≠ a₁ := fun h ↦ hx (row.injective (h.trans hx₀.symm))
          simp [Matrix.updateRow_self, hne])
        (fun hmem ↦ absurd (Finset.mem_univ x₀) hmem)]
      congr 1; ext x y
      by_cases hx : x = x₀
      · subst hx; simp [M, Matrix.updateRow_self, hx₀]
      · simp [M, Matrix.updateRow_ne hx]
    · simp only [hr, ite_false, zero_smul]
      exact Finset.sum_eq_zero fun x _ ↦ Matrix.det_eq_zero_of_row_eq_zero x fun y ↦ by
        have hne : row x ≠ a₁ := fun h ↦ hr ⟨x, h⟩
        simp [Matrix.updateRow_self, hne]
  · intro hne himp
    rw [hdet]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hrx : row x = a₂
    · rcases himp ⟨x, hrx⟩ with ⟨x₁, hx₁⟩
      have hxne : x₁ ≠ x := fun h ↦ hne (hx₁.symm.trans (congrArg row h) |>.trans hrx)
      exact Matrix.det_zero_of_row_eq hxne (funext fun y ↦ by
        simp [M, hrx, hx₁, Matrix.updateRow_ne hxne, Matrix.updateRow_self])
    · exact Matrix.det_eq_zero_of_row_eq_zero x fun y ↦ by simp [Matrix.updateRow_self, hrx]

private lemma blockMinor_transpose_eq {p q r s k : ℕ} {σ₁ σ₂ : Type*}
    (row : Fin k ↪ σ₁) (col : Fin k ↪ σ₂) (pair : σ₁ → σ₂ → ModeIndex p q r s) :
    blockMinor k row col pair = blockMinor k col row (fun b a ↦ pair a b) := by
  rw [blockMinor_def, blockMinor_def, ← Matrix.det_transpose]
  rfl

private lemma fockRep_X_mul_D_toFischer {σ : Type*} (a b : σ) (Q : MvPolynomial σ ℂ) :
    fockRep σ (X ℂ a * D ℂ b) (MvPolynomial.FischerSpace.toFischer Q) =
      MvPolynomial.FischerSpace.toFischer (MvPolynomial.X a * MvPolynomial.pderiv b Q) := by
  rw [map_mul, mul_apply_eq_comp, fockRep_D, fockRep_X,
    MvPolynomial.FischerSpace.ofFischer_toFischer, MvPolynomial.FischerSpace.ofFischer_toFischer]

private lemma fockRep_D_mul_X_toFischer {σ : Type*} [DecidableEq σ] (a b : σ)
    (Q : MvPolynomial σ ℂ) :
    fockRep σ (D ℂ a * X ℂ b) (MvPolynomial.FischerSpace.toFischer Q) =
      MvPolynomial.FischerSpace.toFischer
        (MvPolynomial.X b * MvPolynomial.pderiv a Q + if a = b then Q else 0) := by
  rw [map_mul, mul_apply_eq_comp, fockRep_X, fockRep_D,
    MvPolynomial.FischerSpace.ofFischer_toFischer, MvPolynomial.FischerSpace.ofFischer_toFischer,
    MvPolynomial.pderiv_mul]
  by_cases hab : a = b
  · subst hab
    simp [add_comm]
  · simp [hab]

private lemma toFischer_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    MvPolynomial.FischerSpace.toFischer (∑ i ∈ s, f i) =
      ∑ i ∈ s, MvPolynomial.FischerSpace.toFischer (f i) :=
  map_sum (MvPolynomial.FischerSpace.equiv (σ := σ) (𝕜 := ℂ)).toLinearMap f s

private lemma sum_ite_lt_fin (M K : ℕ) (hKM : K ≤ M) :
    (∑ c : Fin M, if c.1 < K then (1 : ℂ) else 0) = (K : ℂ) := by
  have heqv := Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hKM))
    (fun c : Fin (K + (M - K)) ↦ if c.1 < K then (1 : ℂ) else 0)
    (fun c : Fin M ↦ if c.1 < K then (1 : ℂ) else 0) (fun _ ↦ rfl)
  rw [← heqv, Fin.sum_univ_add]
  have h1 : (∑ c : Fin K, if (Fin.castAdd (M - K) c).1 < K then (1 : ℂ) else 0) = (K : ℂ) := by
    have : ∀ c : Fin K, (Fin.castAdd (M - K) c).1 < K := fun c ↦ c.isLt
    simp
  have h2 : (∑ c : Fin (M - K),
      if (Fin.natAdd K c).1 < K then (1 : ℂ) else 0) = 0 := by
    have : ∀ c : Fin (M - K), ¬((Fin.natAdd K c).1 < K) := fun c ↦ by
      simp [Fin.val_natAdd]
    simp
  rw [h1, h2, add_zero]

private lemma pairDiffOp_topMinorProd {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s)
    (hpair : ∀ a₁ a₂ b₁ b₂, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (∀ i : Fin m, pairDiffOp pair i i (topMinorProd μ hm hn pair) =
      (μ.rowLen i.1 : ℂ) • topMinorProd μ hm hn pair) ∧
    (∀ i i' : Fin m, i < i' → pairDiffOp pair i i' (topMinorProd μ hm hn pair) = 0) := by
  have heig : ∀ i : Fin m, pairDiffOp pair i i (topMinorProd μ hm hn pair) =
      (μ.rowLen i.1 : ℂ) • topMinorProd μ hm hn pair := fun i ↦ by
    rw [topMinorProd, leibniz_prod_smul _ (pairDiffOp_mul pair i i) Finset.univ _
      (fun c ↦ if i.1 < μ.colLen c.1 then (1 : ℂ) else 0)]
    · have hle : μ.rowLen i.1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 i.1 (Nat.zero_le _)
      have hiff : ∀ c : Fin (μ.rowLen 0), i.1 < μ.colLen c.1 ↔ c.1 < μ.rowLen i.1 := fun c ↦
        (YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen)
      simp_rw [hiff]
      rw [sum_ite_lt_fin (μ.rowLen 0) (μ.rowLen i.1) hle]
    · intro c _
      have hbm := (pairDiffOp_blockMinor pair hpair
        (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm))
        (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hn)) i i).1 rfl
      have hrng : i ∈ Set.range (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm)) ↔
          i.1 < μ.colLen c.1 := by
        refine ⟨?_, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
        rintro ⟨a, rfl⟩
        exact a.isLt
      simpa [hrng] using hbm
  refine ⟨heig, fun i i' hii' ↦ ?_⟩
  rw [topMinorProd]
  refine leibniz_prod_zero _ (pairDiffOp_mul pair i i') Finset.univ _ fun c _ ↦ ?_
  refine (pairDiffOp_blockMinor pair hpair
    (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm))
    (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hn)) i i').2
    (Fin.ne_of_lt hii') ?_
  rintro ⟨a, rfl⟩
  have hlt : i.1 < (topEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm) a).1 := hii'
  exact ⟨⟨i.1, lt_trans hlt a.isLt⟩, Fin.ext rfl⟩

private lemma pairDiffOp_botMinorProd {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (pair : Fin m → Fin n → ModeIndex p q r s)
    (hpair : ∀ a₁ a₂ b₁ b₂, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (∀ i : Fin m, pairDiffOp pair i i (botMinorProd μ hm hn pair) =
      (μ.rowLen (Fin.rev i).1 : ℂ) • botMinorProd μ hm hn pair) ∧
    (∀ i i' : Fin m, i < i' → pairDiffOp pair i' i (botMinorProd μ hm hn pair) = 0) := by
  have heig : ∀ i : Fin m, pairDiffOp pair i i (botMinorProd μ hm hn pair) =
      (μ.rowLen (Fin.rev i).1 : ℂ) • botMinorProd μ hm hn pair := fun i ↦ by
    rw [botMinorProd, leibniz_prod_smul _ (pairDiffOp_mul pair i i) Finset.univ _
      (fun c ↦ if (Fin.rev i).1 < μ.colLen c.1 then (1 : ℂ) else 0)]
    · have hle : μ.rowLen (Fin.rev i).1 ≤ μ.rowLen 0 :=
        μ.rowLen_anti 0 (Fin.rev i).1 (Nat.zero_le _)
      have hiff : ∀ c : Fin (μ.rowLen 0),
          (Fin.rev i).1 < μ.colLen c.1 ↔ c.1 < μ.rowLen (Fin.rev i).1 := fun c ↦
        (YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen)
      simp_rw [hiff]
      rw [sum_ite_lt_fin (μ.rowLen 0) (μ.rowLen (Fin.rev i).1) hle]
    · intro c _
      have hbm := (pairDiffOp_blockMinor pair hpair
        (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm))
        (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hn)) i i).1 rfl
      have hrng : i ∈ Set.range (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm)) ↔
          (Fin.rev i).1 < μ.colLen c.1 := by
        refine ⟨?_, fun hi ↦ ⟨⟨(Fin.rev i).1, hi⟩, Fin.ext (by simp [botEmb]; omega)⟩⟩
        rintro ⟨a, rfl⟩
        simp [botEmb]
      simpa [hrng] using hbm
  refine ⟨heig, fun i i' hii' ↦ ?_⟩
  rw [botMinorProd]
  refine leibniz_prod_zero _ (pairDiffOp_mul pair i' i) Finset.univ _ fun c _ ↦ ?_
  refine (pairDiffOp_blockMinor pair hpair
    (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hm))
    (botEmb (le_trans (μ.colLen_anti 0 c (Nat.zero_le _)) hn)) i' i).2
    (Fin.ne_of_gt hii') ?_
  rintro ⟨a, ha⟩
  have hlt : (Fin.rev i').1 < (Fin.rev i).1 := by
    rw [Fin.val_rev, Fin.val_rev]
    have := Fin.lt_def.mp hii'
    omega
  have ha_lt : (Fin.rev i).1 < μ.colLen c.1 := by
    rw [← ha]
    simp [botEmb]
  exact ⟨⟨(Fin.rev i').1, lt_trans hlt ha_lt⟩, Fin.ext (by simp [botEmb]; omega)⟩

private lemma fockRep_ite_smul_one {σ : Type*} {P : Prop} [Decidable P] (c : ℂ)
    (Q : MvPolynomial σ ℂ) :
    fockRep σ (if P then c • (1 : WeylAlgebra ℂ σ) else 0)
      (MvPolynomial.FischerSpace.toFischer Q) =
      MvPolynomial.FischerSpace.toFischer (if P then c • Q else 0) := by
  split_ifs <;> simp [MvPolynomial.FischerSpace.toFischer_zero,
    MvPolynomial.FischerSpace.toFischer_smul]

open scoped UnitaryHoweDuality.PQPos in
private lemma bracket_pqPos_toFischer (p q r s : ℕ) (i i' : Fin p)
    (Q : MvPolynomial (ModeIndex p q r s) ℂ) :
    ⁅(Matrix.single i i' (1 : ℂ) : Matrix (Fin p) (Fin p) ℂ),
        MvPolynomial.FischerSpace.toFischer Q⁆ =
      MvPolynomial.FischerSpace.toFischer
        (pairDiffOp (fun a α ↦ ((.inl a, .inl α) : ModeIndex p q r s)) i i' Q -
          pairDiffOp (fun a β ↦ ((.inl a, .inr β) : ModeIndex p q r s)) i' i Q +
          if i = i' then (((r : ℂ) - s) / 2) • Q else 0) := by
  change fockRep _ (weilLieHomPQ p q r s (blockInlLieHom p q (Matrix.single i i' 1))) _ = _
  have hsingle : blockInlLieHom p q (Matrix.single i i' 1) =
    Matrix.single (.inl i) (.inl i') 1 := by
    ext (_ | _) (_ | _) <;> simp [blockInlLieHom, Matrix.single_apply]
  rw [hsingle, weilLieHomPQ_single_inl_inl, map_add, map_sub]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
    fockRep_X_mul_D_toFischer, fockRep_D_mul_X_toFischer, ← toFischer_sum]
  rw [fockRep_ite_smul_one, ← MvPolynomial.FischerSpace.toFischer_sub,
    ← MvPolynomial.FischerSpace.toFischer_add]
  congr 1
  simp only [pairDiffOp_apply, Prod.mk.injEq, Sum.inl.injEq, and_true, Finset.sum_add_distrib]
  by_cases hii : i = i'
  · subst hii
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hc : (((r : ℂ) + s) / 2) • Q - (s : ℂ) • Q = (((r : ℂ) - s) / 2) • Q := by
      rw [← sub_smul]; congr 1; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← hc]
    abel
  · simp [hii]

open scoped UnitaryHoweDuality.PQNeg in
private lemma bracket_pqNeg_toFischer (p q r s : ℕ) (j j' : Fin q)
    (Q : MvPolynomial (ModeIndex p q r s) ℂ) :
    ⁅(Matrix.single j j' (1 : ℂ) : Matrix (Fin q) (Fin q) ℂ),
        MvPolynomial.FischerSpace.toFischer Q⁆ =
      MvPolynomial.FischerSpace.toFischer
        (pairDiffOp (fun b β ↦ ((.inr b, .inr β) : ModeIndex p q r s)) j j' Q -
          pairDiffOp (fun b α ↦ ((.inr b, .inl α) : ModeIndex p q r s)) j' j Q +
          if j = j' then (((s : ℂ) - r) / 2) • Q else 0) := by
  change fockRep _ (weilLieHomPQ p q r s (blockInrLieHom p q (Matrix.single j j' 1))) _ = _
  have hsingle : blockInrLieHom p q (Matrix.single j j' 1) =
    Matrix.single (.inr j) (.inr j') 1 := by
    ext (_ | _) (_ | _) <;> simp [blockInrLieHom, Matrix.single_apply]
  rw [hsingle, weilLieHomPQ_single_inr_inr, map_add, map_add, map_neg]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, map_sum, LinearMap.sum_apply,
    fockRep_X_mul_D_toFischer, fockRep_D_mul_X_toFischer, ← toFischer_sum]
  rw [fockRep_ite_smul_one, ← MvPolynomial.FischerSpace.toFischer_neg,
    ← MvPolynomial.FischerSpace.toFischer_add, ← MvPolynomial.FischerSpace.toFischer_add]
  congr 1
  simp only [pairDiffOp_apply, Prod.mk.injEq, Sum.inr.injEq, and_true, Finset.sum_add_distrib]
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hc : (((r : ℂ) + s) / 2) • Q - (r : ℂ) • Q = (((s : ℂ) - r) / 2) • Q := by
      rw [← sub_smul]; congr 1; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← hc]
    abel
  · simp [hjj]; abel

open scoped UnitaryHoweDuality.RSPos in
private lemma bracket_rsPos_toFischer (p q r s : ℕ) (α α' : Fin r)
    (Q : MvPolynomial (ModeIndex p q r s) ℂ) :
    ⁅(Matrix.single α α' (1 : ℂ) : Matrix (Fin r) (Fin r) ℂ),
        MvPolynomial.FischerSpace.toFischer Q⁆ =
      MvPolynomial.FischerSpace.toFischer
        (pairDiffOp (fun c i ↦ ((.inl i, .inl c) : ModeIndex p q r s)) α α' Q -
          pairDiffOp (fun c j ↦ ((.inr j, .inl c) : ModeIndex p q r s)) α' α Q +
          if α = α' then (((p : ℂ) - q) / 2) • Q else 0) := by
  change fockRep _ (weilLieHomRS p q r s (blockInlLieHom r s (Matrix.single α α' 1))) _ = _
  have hsingle : blockInlLieHom r s (Matrix.single α α' 1) =
    Matrix.single (.inl α) (.inl α') 1 := by
    ext (_ | _) (_ | _) <;> simp [blockInlLieHom, Matrix.single_apply]
  rw [hsingle, weilLieHomRS_single_inl_inl, map_add, map_sub]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
    fockRep_X_mul_D_toFischer, fockRep_D_mul_X_toFischer, ← toFischer_sum]
  rw [fockRep_ite_smul_one, ← MvPolynomial.FischerSpace.toFischer_sub,
    ← MvPolynomial.FischerSpace.toFischer_add]
  congr 1
  simp only [pairDiffOp_apply, Prod.mk.injEq, Sum.inl.injEq, true_and, Finset.sum_add_distrib]
  by_cases hα : α = α'
  · subst hα
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hc : (((p : ℂ) + q) / 2) • Q - (q : ℂ) • Q = (((p : ℂ) - q) / 2) • Q := by
      rw [← sub_smul]; congr 1; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← hc]
    abel
  · simp [hα]

open scoped UnitaryHoweDuality.RSNeg in
private lemma bracket_rsNeg_toFischer (p q r s : ℕ) (β β' : Fin s)
    (Q : MvPolynomial (ModeIndex p q r s) ℂ) :
    ⁅(Matrix.single β β' (1 : ℂ) : Matrix (Fin s) (Fin s) ℂ),
        MvPolynomial.FischerSpace.toFischer Q⁆ =
      MvPolynomial.FischerSpace.toFischer
        (pairDiffOp (fun d j ↦ ((.inr j, .inr d) : ModeIndex p q r s)) β β' Q -
          pairDiffOp (fun d i ↦ ((.inl i, .inr d) : ModeIndex p q r s)) β' β Q +
          if β = β' then (((q : ℂ) - p) / 2) • Q else 0) := by
  change fockRep _ (weilLieHomRS p q r s (blockInrLieHom r s (Matrix.single β β' 1))) _ = _
  have hsingle : blockInrLieHom r s (Matrix.single β β' 1) =
    Matrix.single (.inr β) (.inr β') 1 := by
    ext (_ | _) (_ | _) <;> simp [blockInrLieHom, Matrix.single_apply]
  rw [hsingle, weilLieHomRS_single_inr_inr, map_add, map_add, map_neg]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, map_sum, LinearMap.sum_apply,
    fockRep_X_mul_D_toFischer, fockRep_D_mul_X_toFischer, ← toFischer_sum]
  rw [fockRep_ite_smul_one, ← MvPolynomial.FischerSpace.toFischer_neg,
    ← MvPolynomial.FischerSpace.toFischer_add, ← MvPolynomial.FischerSpace.toFischer_add]
  congr 1
  simp only [pairDiffOp_apply, Prod.mk.injEq, Sum.inr.injEq, true_and, Finset.sum_add_distrib]
  by_cases hβ : β = β'
  · subst hβ
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hc : (((p : ℂ) + q) / 2) • Q - (p : ℂ) • Q = (((q : ℂ) - p) / 2) • Q := by
      rw [← sub_smul]; congr 1; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← hc]
    abel
  · simp [hβ]; abel

private lemma pairDiffOp_four_of_inl_inl {p q r s : ℕ}
    (A B C D : MvPolynomial (ModeIndex p q r s) ℂ)
    (hB : ∀ v ∈ B.vars, ∃ i β, v = (.inl i, .inr β))
    (hC : ∀ v ∈ C.vars, ∃ j α, v = (.inr j, .inl α))
    (hD : ∀ v ∈ D.vars, ∃ j β, v = (.inr j, .inr β))
    {α β : Type*} [Fintype β] (pair : α → β → ModeIndex p q r s)
    (hp : ∀ x y, ∃ i a, pair x y = (.inl i, .inl a)) (x₁ x₂ : α) :
    pairDiffOp pair x₁ x₂ (A * B * C * D) = pairDiffOp pair x₁ x₂ A * B * C * D := by
  have h0B : pairDiffOp pair x₁ x₂ B = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hB _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0C : pairDiffOp pair x₁ x₂ C = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hC _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0D : pairDiffOp pair x₁ x₂ D = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hD _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  simp only [pairDiffOp_mul, h0B, h0C, h0D, mul_zero, add_zero]

private lemma pairDiffOp_four_of_inl_inr {p q r s : ℕ}
    (A B C D : MvPolynomial (ModeIndex p q r s) ℂ)
    (hA : ∀ v ∈ A.vars, ∃ i α, v = (.inl i, .inl α))
    (hC : ∀ v ∈ C.vars, ∃ j α, v = (.inr j, .inl α))
    (hD : ∀ v ∈ D.vars, ∃ j β, v = (.inr j, .inr β))
    {α β : Type*} [Fintype β] (pair : α → β → ModeIndex p q r s)
    (hp : ∀ x y, ∃ i b, pair x y = (.inl i, .inr b)) (x₁ x₂ : α) :
    pairDiffOp pair x₁ x₂ (A * B * C * D) = A * pairDiffOp pair x₁ x₂ B * C * D := by
  have h0A : pairDiffOp pair x₁ x₂ A = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hA _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0C : pairDiffOp pair x₁ x₂ C = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hC _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0D : pairDiffOp pair x₁ x₂ D = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hD _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  simp only [pairDiffOp_mul, h0A, h0C, h0D, zero_mul, mul_zero, zero_add, add_zero]

private lemma pairDiffOp_four_of_inr_inl {p q r s : ℕ}
    (A B C D : MvPolynomial (ModeIndex p q r s) ℂ)
    (hA : ∀ v ∈ A.vars, ∃ i α, v = (.inl i, .inl α))
    (hB : ∀ v ∈ B.vars, ∃ i β, v = (.inl i, .inr β))
    (hD : ∀ v ∈ D.vars, ∃ j β, v = (.inr j, .inr β))
    {α β : Type*} [Fintype β] (pair : α → β → ModeIndex p q r s)
    (hp : ∀ x y, ∃ j a, pair x y = (.inr j, .inl a)) (x₁ x₂ : α) :
    pairDiffOp pair x₁ x₂ (A * B * C * D) = A * B * pairDiffOp pair x₁ x₂ C * D := by
  have h0A : pairDiffOp pair x₁ x₂ A = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hA _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0B : pairDiffOp pair x₁ x₂ B = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hB _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0D : pairDiffOp pair x₁ x₂ D = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hD _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  simp only [pairDiffOp_mul, h0A, h0B, h0D, zero_mul, mul_zero, zero_add, add_zero]

private lemma pairDiffOp_four_of_inr_inr {p q r s : ℕ}
    (A B C D : MvPolynomial (ModeIndex p q r s) ℂ)
    (hA : ∀ v ∈ A.vars, ∃ i α, v = (.inl i, .inl α))
    (hB : ∀ v ∈ B.vars, ∃ i β, v = (.inl i, .inr β))
    (hC : ∀ v ∈ C.vars, ∃ j α, v = (.inr j, .inl α))
    {α β : Type*} [Fintype β] (pair : α → β → ModeIndex p q r s)
    (hp : ∀ x y, ∃ j b, pair x y = (.inr j, .inr b)) (x₁ x₂ : α) :
    pairDiffOp pair x₁ x₂ (A * B * C * D) = A * B * C * pairDiffOp pair x₁ x₂ D := by
  have h0A : pairDiffOp pair x₁ x₂ A = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hA _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0B : pairDiffOp pair x₁ x₂ B = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hB _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  have h0C : pairDiffOp pair x₁ x₂ C = 0 := pairDiffOp_eq_zero_of_notMem_vars _ _ _ fun y hv ↦ by
    obtain ⟨_, _, h⟩ := hC _ hv; obtain ⟨_, _, h'⟩ := hp x₂ y; simp [h'] at h
  simp only [pairDiffOp_mul, h0A, h0B, h0C, zero_mul, mul_zero, zero_add]

private lemma topMinorProd_transpose_eq {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s) :
    topMinorProd μ hm hn pair = topMinorProd μ hn hm (fun b a ↦ pair a b) := by
  rw [topMinorProd, topMinorProd]
  exact Finset.prod_congr rfl fun c _ ↦ blockMinor_transpose_eq _ _ _

private lemma botMinorProd_transpose_eq {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s) :
    botMinorProd μ hm hn pair = botMinorProd μ hn hm (fun b a ↦ pair a b) := by
  rw [botMinorProd, botMinorProd]
  exact Finset.prod_congr rfl fun c _ ↦ blockMinor_transpose_eq _ _ _

private lemma vars_topProd_mem {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s)
    {v : ModeIndex p q r s} (hv : v ∈ (topMinorProd μ hm hn pair).vars) : ∃ a b, v = pair a b := by
  obtain ⟨a, b, _, _, rfl⟩ := mem_vars_topMinorProd _ _ _ _ hv; exact ⟨a, b, rfl⟩

private lemma vars_topProd_swap {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s)
    {v : ModeIndex p q r s} (hv : v ∈ (topMinorProd μ hm hn pair).vars) : ∃ b a, v = pair a b := by
  obtain ⟨a, b, _, _, rfl⟩ := mem_vars_topMinorProd _ _ _ _ hv; exact ⟨b, a, rfl⟩

private lemma vars_botProd_mem {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s)
    {v : ModeIndex p q r s} (hv : v ∈ (botMinorProd μ hm hn pair).vars) : ∃ a b, v = pair a b := by
  obtain ⟨a, b, _, _, rfl⟩ := mem_vars_botMinorProd _ _ _ _ hv; exact ⟨a, b, rfl⟩

private lemma vars_botProd_swap {p q r s m n : ℕ} (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n) (pair : Fin m → Fin n → ModeIndex p q r s)
    {v : ModeIndex p q r s} (hv : v ∈ (botMinorProd μ hm hn pair).vars) : ∃ b a, v = pair a b := by
  obtain ⟨a, b, _, _, rfl⟩ := mem_vars_botMinorProd _ _ _ _ hv; exact ⟨b, a, rfl⟩

open scoped UnitaryHoweDuality.PQPos in
/-- **Highest-weight vector theorem ($\mathfrak{gl}_p(\mathbb{C})$)**: `howeHighestWeightPoly`
is a highest-weight vector of weight `howeWeightPQPos`. -/
theorem isGlHighestWeightVector_howeHighestWeightPoly_pqPos (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    TauCeti.IsGlHighestWeightVector (howeWeightPQPos p q r s w)
      (howeHighestWeightPoly p q r s w) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨howeHighestWeightPoly_ne_zero p q r s w, fun i ↦ ?_, fun i i' hii' ↦ ?_⟩
  all_goals
    let A := topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _) w.posPos_colLen_le
      (fun i α ↦ ((.inl i, .inl α) : ModeIndex p q r s))
    let B := botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _) w.posNeg_colLen_le
      (fun i β ↦ ((.inl i, .inr β) : ModeIndex p q r s))
    let C := botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _) w.negPos_colLen_le
      (fun j α ↦ ((.inr j, .inl α) : ModeIndex p q r s))
    let D := topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _) w.negNeg_colLen_le
      (fun j β ↦ ((.inr j, .inr β) : ModeIndex p q r s))
    have hp1 := pairDiffOp_topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _)
      w.posPos_colLen_le (fun a b ↦ ((.inl a, .inl b) : ModeIndex p q r s)) (by simp)
    have hp2 := pairDiffOp_botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _)
      w.posNeg_colLen_le (fun a b ↦ ((.inl a, .inr b) : ModeIndex p q r s)) (by simp)
    rw [howeHighestWeightPoly_eq, bracket_pqPos_toFischer,
      pairDiffOp_four_of_inl_inl A B C D (fun _ ↦ vars_botProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_mem _ _ _ _) (fun _ ↦ vars_topProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩),
      pairDiffOp_four_of_inl_inr A B C D (fun _ ↦ vars_topProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_mem _ _ _ _) (fun _ ↦ vars_topProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩)]
  · rw [hp1.1 i, hp2.1 i]
    simp only [ite_true]
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, ← sub_smul, ← add_smul, MvPolynomial.FischerSpace.toFischer_smul]
    congr 2
    have hcw := congrArg (fun l : TauCeti.DominantWeight p ↦ (l.1 i : ℂ))
      (compositeWeight_posPart_negPart p w.posWeight)
    rw [howeWeightPQPos_def, ← hcw, compositeWeight_apply]
    simp only [Int.cast_sub, Int.cast_natCast]
  · rw [hp1.2 i i' hii', hp2.2 i i' hii']
    simp [Fin.ne_of_lt hii', MvPolynomial.FischerSpace.toFischer_zero]

open scoped UnitaryHoweDuality.PQNeg in
/-- **Highest-weight vector theorem ($\mathfrak{gl}_q(\mathbb{C})$)**: `howeHighestWeightPoly`
is a highest-weight vector of weight `howeWeightPQNeg`. -/
theorem isGlHighestWeightVector_howeHighestWeightPoly_pqNeg (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    TauCeti.IsGlHighestWeightVector (howeWeightPQNeg p q r s w)
      (howeHighestWeightPoly p q r s w) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨howeHighestWeightPoly_ne_zero p q r s w, fun j ↦ ?_, fun j j' hjj' ↦ ?_⟩
  all_goals
    let A := topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _) w.posPos_colLen_le
      (fun i α ↦ ((.inl i, .inl α) : ModeIndex p q r s))
    let B := botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _) w.posNeg_colLen_le
      (fun i β ↦ ((.inl i, .inr β) : ModeIndex p q r s))
    let C := botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _) w.negPos_colLen_le
      (fun j α ↦ ((.inr j, .inl α) : ModeIndex p q r s))
    let D := topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _) w.negNeg_colLen_le
      (fun j β ↦ ((.inr j, .inr β) : ModeIndex p q r s))
    have hp1 := pairDiffOp_topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _)
      w.negNeg_colLen_le (fun a b ↦ ((.inr a, .inr b) : ModeIndex p q r s)) (by simp)
    have hp2 := pairDiffOp_botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _)
      w.negPos_colLen_le (fun a b ↦ ((.inr a, .inl b) : ModeIndex p q r s)) (by simp)
    rw [howeHighestWeightPoly_eq, bracket_pqNeg_toFischer,
      pairDiffOp_four_of_inr_inr A B C D (fun _ ↦ vars_topProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_mem _ _ _ _) (fun _ ↦ vars_botProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩),
      pairDiffOp_four_of_inr_inl A B C D (fun _ ↦ vars_topProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_mem _ _ _ _) (fun _ ↦ vars_topProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩)]
  · rw [hp1.1 j, hp2.1 j]
    simp only [ite_true, smul_mul_assoc, mul_smul_comm]
    rw [← sub_smul, ← add_smul, MvPolynomial.FischerSpace.toFischer_smul]
    congr 2
    have hcw := congrArg (fun l : TauCeti.DominantWeight q ↦ (l.1 j : ℂ))
      (compositeWeight_posPart_negPart q w.negWeight)
    rw [howeWeightPQNeg_def, ← hcw, compositeWeight_apply]
    simp only [Int.cast_sub, Int.cast_natCast]
  · rw [hp1.2 j j' hjj', hp2.2 j j' hjj']
    simp [Fin.ne_of_lt hjj', MvPolynomial.FischerSpace.toFischer_zero]

open scoped UnitaryHoweDuality.RSPos in
/-- **Highest-weight vector theorem ($\mathfrak{gl}_r(\mathbb{C})$)**: `howeHighestWeightPoly`
is a highest-weight vector of weight `howeWeightRSPos`. -/
theorem isGlHighestWeightVector_howeHighestWeightPoly_rsPos (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    TauCeti.IsGlHighestWeightVector (howeWeightRSPos p q r s w)
      (howeHighestWeightPoly p q r s w) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨howeHighestWeightPoly_ne_zero p q r s w, fun α ↦ ?_, fun α α' hα ↦ ?_⟩
  all_goals
    let A := topMinorProd (posPart w.posWeight) w.posPos_colLen_le (posPart_colLen_zero_le _)
      (fun c i ↦ ((.inl i, .inl c) : ModeIndex p q r s))
    let B := botMinorProd (negPart w.posWeight) (negPart_colLen_zero_le _) w.posNeg_colLen_le
      (fun i β ↦ ((.inl i, .inr β) : ModeIndex p q r s))
    let C := botMinorProd (negPart w.negWeight) w.negPos_colLen_le (negPart_colLen_zero_le _)
      (fun c j ↦ ((.inr j, .inl c) : ModeIndex p q r s))
    let D := topMinorProd (posPart w.negWeight) (posPart_colLen_zero_le _) w.negNeg_colLen_le
      (fun j β ↦ ((.inr j, .inr β) : ModeIndex p q r s))
    have hp1 := pairDiffOp_topMinorProd (posPart w.posWeight) w.posPos_colLen_le
      (posPart_colLen_zero_le _) (fun c i ↦ ((.inl i, .inl c) : ModeIndex p q r s))
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact ⟨h.2, h.1⟩)
    have hp2 := pairDiffOp_botMinorProd (negPart w.negWeight) w.negPos_colLen_le
      (negPart_colLen_zero_le _) (fun c j ↦ ((.inr j, .inl c) : ModeIndex p q r s))
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
                          exact ⟨h.2, h.1⟩)
    rw [howeHighestWeightPoly_eq, topMinorProd_transpose_eq, botMinorProd_transpose_eq _ _ _
      (fun j α ↦ (.inr j, .inl α))]
    rw [bracket_rsPos_toFischer,
      pairDiffOp_four_of_inl_inl A B C D (fun _ ↦ vars_botProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_swap _ _ _ _) (fun _ ↦ vars_topProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩),
      pairDiffOp_four_of_inr_inl A B C D (fun _ ↦ vars_topProd_swap _ _ _ _)
        (fun _ ↦ vars_botProd_mem _ _ _ _) (fun _ ↦ vars_topProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩)]
  · rw [hp1.1 α, hp2.1 α]
    simp only [ite_true, smul_mul_assoc, mul_smul_comm]
    rw [← sub_smul, ← add_smul, MvPolynomial.FischerSpace.toFischer_smul]
    congr 2
    rw [howeWeightRSPos_def, howeWeightPQPos_def,
      ← compositeWeight_posPart_negPart r (howeLowestKTypeEquiv p q r s w).posWeight,
      compositeWeight_apply,
      howeLowestKTypeEquiv_posPart_posWeight, howeLowestKTypeEquiv_negPart_posWeight]
    simp only [Int.cast_sub, Int.cast_natCast]
  · rw [hp1.2 α α' hα, hp2.2 α α' hα]
    simp [Fin.ne_of_lt hα, MvPolynomial.FischerSpace.toFischer_zero]

open scoped UnitaryHoweDuality.RSNeg in
/-- **Highest-weight vector theorem ($\mathfrak{gl}_s(\mathbb{C})$)**: `howeHighestWeightPoly`
is a highest-weight vector of weight `howeWeightRSNeg`. -/
theorem isGlHighestWeightVector_howeHighestWeightPoly_rsNeg (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    TauCeti.IsGlHighestWeightVector (howeWeightRSNeg p q r s w)
      (howeHighestWeightPoly p q r s w) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨howeHighestWeightPoly_ne_zero p q r s w, fun β ↦ ?_, fun β β' hβ ↦ ?_⟩
  all_goals
    let A := topMinorProd (posPart w.posWeight) (posPart_colLen_zero_le _) w.posPos_colLen_le
      (fun i α ↦ ((.inl i, .inl α) : ModeIndex p q r s))
    let B := botMinorProd (negPart w.posWeight) w.posNeg_colLen_le (negPart_colLen_zero_le _)
      (fun d i ↦ ((.inl i, .inr d) : ModeIndex p q r s))
    let C := botMinorProd (negPart w.negWeight) (negPart_colLen_zero_le _) w.negPos_colLen_le
      (fun j α ↦ ((.inr j, .inl α) : ModeIndex p q r s))
    let D := topMinorProd (posPart w.negWeight) w.negNeg_colLen_le (posPart_colLen_zero_le _)
      (fun d j ↦ ((.inr j, .inr d) : ModeIndex p q r s))
    have hp1 := pairDiffOp_topMinorProd (posPart w.negWeight) w.negNeg_colLen_le
      (posPart_colLen_zero_le _) (fun d j ↦ ((.inr j, .inr d) : ModeIndex p q r s))
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact ⟨h.2, h.1⟩)
    have hp2 := pairDiffOp_botMinorProd (negPart w.posWeight) w.posNeg_colLen_le
      (negPart_colLen_zero_le _) (fun d i ↦ ((.inl i, .inr d) : ModeIndex p q r s))
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
                          exact ⟨h.2, h.1⟩)
    rw [howeHighestWeightPoly_eq, botMinorProd_transpose_eq _ _ _ (fun i β ↦ (.inl i, .inr β)),
      topMinorProd_transpose_eq _ _ _ (fun j β ↦ (.inr j, .inr β))]
    rw [bracket_rsNeg_toFischer,
      pairDiffOp_four_of_inr_inr A B C D (fun _ ↦ vars_topProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_swap _ _ _ _) (fun _ ↦ vars_botProd_mem _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩),
      pairDiffOp_four_of_inl_inr A B C D (fun _ ↦ vars_topProd_mem _ _ _ _)
        (fun _ ↦ vars_botProd_mem _ _ _ _) (fun _ ↦ vars_topProd_swap _ _ _ _)
        _ (fun _ _ ↦ ⟨_, _, rfl⟩)]
  · rw [hp1.1 β, hp2.1 β]
    simp only [ite_true, smul_mul_assoc, mul_smul_comm]
    rw [← sub_smul, ← add_smul, MvPolynomial.FischerSpace.toFischer_smul]
    congr 2
    rw [howeWeightRSNeg_def, howeWeightPQNeg_def,
      ← compositeWeight_posPart_negPart s (howeLowestKTypeEquiv p q r s w).negWeight,
      compositeWeight_apply,
      howeLowestKTypeEquiv_posPart_negWeight, howeLowestKTypeEquiv_negPart_negWeight]
    simp only [Int.cast_sub, Int.cast_natCast]
  · rw [hp1.2 β β' hβ, hp2.2 β β' hβ]
    simp [Fin.ne_of_lt hβ, MvPolynomial.FischerSpace.toFischer_zero]

open scoped UnitaryHoweDuality.PQPos in
/-- Compact $\mathfrak{gl}_p(\mathbb{C})$ quadratic Casimir eigenvalue on
`howeHighestWeightPoly`. -/
theorem howeCasimirPQPos_eigenvalue (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin p) (Fin p) ℂ) _
      (TauCeti.glCasimir ℂ (Fin p)) (howeHighestWeightPoly p q r s w) =
      howeCasimirPQPos p q r s w • howeHighestWeightPoly p q r s w := by
  rw [howeCasimirPQPos_def]
  exact TauCeti.glCasimir_smul_of_isGlHighestWeightVector (K := ℂ)
    (isGlHighestWeightVector_howeHighestWeightPoly_pqPos p q r s w)

open scoped UnitaryHoweDuality.PQNeg in
/-- Compact $\mathfrak{gl}_q(\mathbb{C})$ quadratic Casimir eigenvalue on
`howeHighestWeightPoly`. -/
theorem howeCasimirPQNeg_eigenvalue (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin q) (Fin q) ℂ) _
      (TauCeti.glCasimir ℂ (Fin q)) (howeHighestWeightPoly p q r s w) =
      howeCasimirPQNeg p q r s w • howeHighestWeightPoly p q r s w := by
  rw [howeCasimirPQNeg_def]
  exact TauCeti.glCasimir_smul_of_isGlHighestWeightVector (K := ℂ)
    (isGlHighestWeightVector_howeHighestWeightPoly_pqNeg p q r s w)

open scoped UnitaryHoweDuality.RSPos in
/-- Compact $\mathfrak{gl}_r(\mathbb{C})$ quadratic Casimir eigenvalue on
`howeHighestWeightPoly`. -/
theorem howeCasimirRSPos_eigenvalue (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin r) (Fin r) ℂ) _
      (TauCeti.glCasimir ℂ (Fin r)) (howeHighestWeightPoly p q r s w) =
      howeCasimirRSPos p q r s w • howeHighestWeightPoly p q r s w := by
  rw [howeCasimirRSPos_def, howeCasimirPQPos_def]
  simp_rw [← howeWeightRSPos_def]
  exact TauCeti.glCasimir_smul_of_isGlHighestWeightVector (K := ℂ)
    (isGlHighestWeightVector_howeHighestWeightPoly_rsPos p q r s w)

open scoped UnitaryHoweDuality.RSNeg in
/-- Compact $\mathfrak{gl}_s(\mathbb{C})$ quadratic Casimir eigenvalue on
`howeHighestWeightPoly`. -/
theorem howeCasimirRSNeg_eigenvalue (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin s) (Fin s) ℂ) _
      (TauCeti.glCasimir ℂ (Fin s)) (howeHighestWeightPoly p q r s w) =
      howeCasimirRSNeg p q r s w • howeHighestWeightPoly p q r s w := by
  rw [howeCasimirRSNeg_def, howeCasimirPQNeg_def]
  simp_rw [← howeWeightRSNeg_def]
  exact TauCeti.glCasimir_smul_of_isGlHighestWeightVector (K := ℂ)
    (isGlHighestWeightVector_howeHighestWeightPoly_rsNeg p q r s w)

end HighestWeightVector

/-! ### 2. Non-Vacuity Witnesses -/

section Witness

private lemma fin2_colLen_zero_of_rowLen {μ : YoungDiagram} (h0 : μ.rowLen 0 = 1)
    (h1 : μ.rowLen 1 = 0) : μ.colLen 0 = 1 := by
  have hm0 : ((0 : ℕ), 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hm1 : ¬((1 : ℕ), 0) ∈ μ := fun hc ↦ by
    have := YoungDiagram.mem_iff_lt_rowLen.mp hc; omega
  have hl0 := YoungDiagram.mem_iff_lt_colLen.mp hm0
  have hl1 : ¬(1 < μ.colLen 0) := fun hc ↦ hm1 (YoungDiagram.mem_iff_lt_colLen.mpr hc)
  omega

private lemma zero_colLen_of_rowLen_zero {μ : YoungDiagram} (h0 : μ.rowLen 0 = 0) :
    μ.colLen 0 = 0 := by
  by_contra hne
  have := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  omega

private lemma card_fin2_of_rowLen {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) :
    μ.card = μ.rowLen 0 + μ.rowLen 1 := by
  have hsr := sum_rowLen_eq_card μ hμ
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hsr
  exact Nat.cast_injective (R := ℂ) (by rw [Nat.cast_add]; exact hsr.symm)

private lemma card_fin0_eq_zero {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 0) : μ.card = 0 := by
  have hsr := sum_rowLen_eq_card μ hμ
  rw [Fin.sum_univ_zero] at hsr
  exact Nat.cast_injective (R := ℂ) (by rw [Nat.cast_zero]; exact hsr.symm)

private lemma card_fin1_eq_zero {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1)
    (h0 : μ.rowLen 0 = 0) : μ.card = 0 := by
  have hsr := sum_rowLen_eq_card μ hμ
  rw [Fin.sum_univ_one, Fin.val_zero, h0] at hsr
  exact Nat.cast_injective (R := ℂ) hsr.symm

/-- Concrete non-vacuity witness on $(\mathrm{U}(2, 0), \mathrm{U}(1, 1))$ for the fundamental
representation weight `![1, 0]`: the lowest $K$-type weight is admissible, `howeHighestWeightPoly`
is nonzero in `jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector _ 1`, and the dual weight matches
central and Casimir formulas. -/
theorem witness_howe_u20_u11 :
    ∃ w : AdmissibleKWeights 2 0 1 1,
      w.posWeight.1 = ![1, 0] ∧
      howeHighestWeightPoly 2 0 1 1 w ≠ 0 ∧
      howeHighestWeightPoly 2 0 1 1 w ∈
        jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector (ModeIndex 2 0 1 1) 1 ∧
      howeWeightRSPos 2 0 1 1 w = ![2] ∧
      howeWeightRSNeg 2 0 1 1 w = ![-1] := by
  let lp : TauCeti.DominantWeight 2 := ⟨![1, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hpr0 : (posPart lp).rowLen 0 = 1 := by simpa [lp] using posPart_rowLen lp 0
  have hpr1 : (posPart lp).rowLen 1 = 0 := by simpa [lp] using posPart_rowLen lp 1
  have hnr0 : (negPart lp).rowLen 0 = 0 := by simpa [lp] using negPart_rowLen lp 0
  have hnr1 : (negPart lp).rowLen 1 = 0 := by simpa [lp] using negPart_rowLen lp 1
  have hpos_col : (posPart lp).colLen 0 = 1 := fin2_colLen_zero_of_rowLen hpr0 hpr1
  have hneg_col : (negPart lp).colLen 0 = 0 := zero_colLen_of_rowLen_zero hnr0
  have hnz0 := Nat.eq_zero_of_le_zero (negPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
  have hpz0 := Nat.eq_zero_of_le_zero (posPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
  let w : AdmissibleKWeights 2 0 1 1 := ⟨lp, 0, by omega, by omega⟩
  have hcard1 : (posPart lp).card = 1 := by
    rw [card_fin2_of_rowLen (posPart_colLen_zero_le lp), hpr0, hpr1]
  have hcard2 : (negPart lp).card = 0 := by
    rw [card_fin2_of_rowLen (negPart_colLen_zero_le lp), hnr0, hnr1]
  have hcard3 := card_fin0_eq_zero (negPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
  have hcard4 := card_fin0_eq_zero (posPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
  refine ⟨w, rfl, howeHighestWeightPoly_ne_zero _ _ _ _ w,
    ⟨howeHighestWeightPoly_mem_jointHarmonicsSubmodule _ _ _ _ w, ?_⟩, ?_, ?_⟩
  · simpa [w, hcard1, hcard2, hcard3, hcard4] using
      howeHighestWeightPoly_mem_particleSector _ _ _ _ w
  · ext α; fin_cases α
    rw [howeWeightRSPos_def, howeWeightPQPos_def,
      ← compositeWeight_posPart_negPart 1 (howeLowestKTypeEquiv 2 0 1 1 w).posWeight,
      compositeWeight_apply,
      howeLowestKTypeEquiv_posPart_posWeight, howeLowestKTypeEquiv_negPart_posWeight]
    simp only [w, Fin.val_rev, Nat.sub_self]
    rw [hpr0, negPart_rowLen_eq_zero_of_le (0 : TauCeti.DominantWeight 0) (le_refl 0)]
    norm_num
  · ext β; fin_cases β
    rw [howeWeightRSNeg_def, howeWeightPQNeg_def,
      ← compositeWeight_posPart_negPart 1 (howeLowestKTypeEquiv 2 0 1 1 w).negWeight,
      compositeWeight_apply,
      howeLowestKTypeEquiv_posPart_negWeight, howeLowestKTypeEquiv_negPart_negWeight]
    simp only [w, Fin.val_rev, Nat.sub_self]
    rw [posPart_rowLen_eq_zero_of_le (0 : TauCeti.DominantWeight 0) (le_refl 0), hnr0]
    norm_num

/-- Non-vacuity witness on $(\mathrm{U}(2, 1), \mathrm{U}(2, 1))$ with both nontrivial positive and
negative partitions `![1, -1]` on $\mathrm{U}(2)$: tests all four compact blocks simultaneously,
joint-harmonicity, highest-weight eigenvalues, and the exact compact Casimir difference. -/
theorem witness_howe_u21_u21 :
    ∃ w : AdmissibleKWeights 2 1 2 1,
      w.posWeight.1 = ![1, -1] ∧
      howeHighestWeightPoly 2 1 2 1 w ≠ 0 ∧
      howeHighestWeightPoly 2 1 2 1 w ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) 2 ∧
      howeCasimirPQ 2 1 2 1 w - howeCasimirRS 2 1 2 1 w = -1 := by
  let lp : TauCeti.DominantWeight 2 :=
    ⟨![1, -1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hpr0 : (posPart lp).rowLen 0 = 1 := by simpa [lp] using posPart_rowLen lp 0
  have hpr1 : (posPart lp).rowLen 1 = 0 := by simpa [lp] using posPart_rowLen lp 1
  have hnr0 : (negPart lp).rowLen 0 = 1 := by simpa [lp] using negPart_rowLen lp 0
  have hnr1 : (negPart lp).rowLen 1 = 0 := by simpa [lp] using negPart_rowLen lp 1
  have hzp0 : (posPart (0 : TauCeti.DominantWeight 1)).rowLen 0 = 0 :=
    by simpa using posPart_rowLen (0 : TauCeti.DominantWeight 1) 0
  have hzn0 : (negPart (0 : TauCeti.DominantWeight 1)).rowLen 0 = 0 :=
    by simpa using negPart_rowLen (0 : TauCeti.DominantWeight 1) 0
  have hpos_col : (posPart lp).colLen 0 = 1 := fin2_colLen_zero_of_rowLen hpr0 hpr1
  have hneg_col : (negPart lp).colLen 0 = 1 := fin2_colLen_zero_of_rowLen hnr0 hnr1
  have hz_pos := zero_colLen_of_rowLen_zero hzp0
  have hz_neg := zero_colLen_of_rowLen_zero hzn0
  let w : AdmissibleKWeights 2 1 2 1 := ⟨lp, 0, by omega, by omega⟩
  have hcard1 : (posPart lp).card = 1 :=
    (card_fin2_of_rowLen (posPart_colLen_zero_le lp)).trans (by rw [hpr0, hpr1])
  have hcard2 : (negPart lp).card = 1 :=
    (card_fin2_of_rowLen (negPart_colLen_zero_le lp)).trans (by rw [hnr0, hnr1])
  have hcard3 := card_fin1_eq_zero (negPart_colLen_zero_le (0 : TauCeti.DominantWeight 1)) hzn0
  have hcard4 := card_fin1_eq_zero (posPart_colLen_zero_le (0 : TauCeti.DominantWeight 1)) hzp0
  refine ⟨w, rfl, howeHighestWeightPoly_ne_zero _ _ _ _ w,
    ⟨howeHighestWeightPoly_mem_jointHarmonicsSubmodule _ _ _ _ w, by
      simpa [w, hcard1, hcard2, hcard3, hcard4] using
        howeHighestWeightPoly_mem_particleSector _ _ _ _ w⟩,
    by rw [howeCasimirPQ_sub_howeCasimirRS_eq]; simp only [w, hcard2, hcard3]; norm_num⟩
end Witness
end UnitaryHoweDuality
