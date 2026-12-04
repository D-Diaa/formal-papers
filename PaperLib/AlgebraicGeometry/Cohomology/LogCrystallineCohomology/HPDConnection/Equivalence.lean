/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.LogCrystallineCohomology.HPDConnection.Defs

/-!
# Kato's Logarithmic HPD–Connection Equivalence and Obstructions

This module proves Kato's equivalence between logarithmic hyper-divided-power (HPD)
stratifications and quasi-nilpotent integrable logarithmic connections over the coordinate
logarithmic algebra `(AddMonoidAlgebra A (Fin r → ℕ), Fin r → ℕ)` unconditionally over every
commutative ring `A` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It
also establishes compatibility with horizontal `B`-linear morphisms, constructs the canonical self
connection on `B`, exhibits a non-integrable monomial-twisted logarithmic connection, and proves
positive-characteristic Artin–Schreier and characteristic-zero rational non-quasi-nilpotence
obstructions.

## Main definitions

Under `namespace PaperLib.AlgebraicGeometry.Cohomology.LogCrystallineCohomology`:

- `LogHPDStratification.toLogConnection`: extraction of the weight-one logarithmic connection
  `∇_i := D_{e_i}` from a logarithmic HPD-stratification.
- `LogConnection.toLogHPDStratification`: logarithmic Taylor HPD-stratification
  `ε_∇(y) = ∑ ν, (∇)_ν y ⊗ₜ e^[ν]`.
- `LogHPDStratification.equivQuasiNilpotentIntegrableConnection`: Kato's equivalence between
  logarithmic HPD-stratifications and quasi-nilpotent integrable logarithmic connections.
- `LogConnection.IsHorizontal`, `LogHPDStratification.IsHorizontal`: horizontal `B`-linear morphisms
  for logarithmic connections and HPD-stratifications.
- `LogConnection.self`, `LogConnection.twistConst`, `LogConnection.twistMonomial`: canonical self
  connection, constant-shifted connection, and monomial-twisted connection on
  `AddMonoidAlgebra A (Fin r → ℕ)`.

## Main results

- `LogHPDStratification.isIntegrable_toLogConnection`,
  `LogHPDStratification.coeffOp_single_eq_descPochhammerEndo`,
  `LogHPDStratification.coeffOp_eq_multiDescPochhammerEndo`,
  `LogHPDStratification.isQuasiNilpotent_toLogConnection`: integrability, Taylor falling-factorial
  operator identification, and quasi-nilpotence of `toLogConnection ε`.
- `LogHPDStratification.isHorizontal_iff_toLogConnection`: compatibility of Kato's equivalence with
  horizontal `B`-linear morphisms.
- `LogConnection.isIntegrable_self`, `LogConnection.isQuasiNilpotent_self`,
  `LogConnection.toLogHPDStratification_self_apply`, `LogConnection.self_witness_nontrivial`:
  integrability, quasi-nilpotence, Taylor formula `b ↦ 1 ⊗ₜ p₂(b)`, and nontrivial action for
  `LogConnection.self`.
- `LogConnection.descPochhammerEndo_algebraMap_mul_char`,
  `LogConnection.not_isQuasiNilpotent_twistConst_zmod_X`,
  `LogConnection.not_isQuasiNilpotent_twistConst_rat_half`,
  `LogConnection.not_isIntegrable_twistMonomial`: Artin–Schreier and half-integer
  non-quasi-nilpotence obstructions and non-integrability witness.

## References

- K. Kato, *Logarithmic structures of Fontaine–Illusie*, in *Algebraic Analysis, Geometry, and
  Number Theory* (J.-I. Igusa, ed.), Johns Hopkins Univ. Press, 1989, 191–224.
- A. Ogus, *Lectures on Logarithmic Algebraic Geometry*, Cambridge Univ. Press, 2018,
  DOI `10.1017/9781316941614`.
- P. Berthelot and A. Ogus, *Notes on Crystalline Cohomology*, Princeton Univ. Press, 1978
  (reprint 2015).
- T. Tsuji, *$p$-adic étale cohomology and crystalline cohomology in the semi-stable reduction
  case*, Invent. Math. **137** (1999), 233–411, DOI `10.1007/s002220050330`.
- A. Shiho, *Crystalline fundamental groups II: Log convergent cohomology and rigid cohomology*,
  J. Math. Sci. Univ. Tokyo **9** (2002), 1–163.
- N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175–232, DOI `10.1007/bf02684688`.

## Tags

logarithmic crystalline cohomology, HPD stratification, logarithmic connection, Kato equivalence
-/

public section

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra

namespace PaperLib.AlgebraicGeometry.Cohomology.LogCrystallineCohomology

/-! ### 1. Kato's Equivalence and Compatibility with Horizontal Morphisms -/

section KatoEquivalence

private lemma subalgebra_monoidAlg_eq_top {A : Type*} [CommRing A] {r : ℕ}
    {S : Subalgebra A (AddMonoidAlgebra A (Fin r → ℕ))}
    (hgen : ∀ j : Fin r, single (Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A) ∈ S) :
    ∀ b : AddMonoidAlgebra A (Fin r → ℕ), b ∈ S := by
  intro b
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | single m a =>
    have hpow : ∀ (j : Fin r) (k : ℕ),
        single (k • Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A) ∈ S := fun j k ↦ by
      induction k with
      | zero => rw [zero_smul]; exact S.one_mem
      | succ k ih =>
        rw [show single ((k + 1) • Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A) =
          single (k • Pi.single j 1) 1 * single (Pi.single j 1) 1 by
            rw [single_mul_single, add_smul, one_smul, mul_one]]
        exact S.mul_mem ih (hgen j)
    have hmon : ∀ s : Finset (Fin r),
        single (∑ j ∈ s, m j • Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A) ∈ S := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => rw [Finset.sum_empty]; exact S.one_mem
      | cons j s _ ih =>
        rw [Finset.sum_cons, show single (m j • Pi.single j 1 + ∑ x ∈ s, m x • Pi.single x 1)
            (1 : A) = single (m j • Pi.single j 1) 1 *
              single (∑ x ∈ s, m x • Pi.single x 1) 1 by rw [single_mul_single, mul_one]]
        exact S.mul_mem (hpow j (m j)) ih
    have hm_eq : (∑ j : Fin r, m j • Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) = m := by
      ext j; simp [Pi.single_apply]
    have hsa : single m a = algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) a * single m 1 := by
      change single m a = single 0 (algebraMap A A a) * single m 1
      rw [Algebra.algebraMap_self, RingHom.id_apply, single_mul_single, zero_add, mul_one]
    rw [hsa, ← hm_eq]
    exact S.mul_mem (S.algebraMap_mem a) (hmon Finset.univ)

private lemma dpCoeffOp_eq_zero_of_notMem_support
    {A B E : Type*} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}
    [AddCommGroup E] [Module A E] [Module B E] [IsScalarTower A B E]
    {ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)} {y : E} {μ : Fin r → ℕ}
    (hμ : μ ∉ (DividedPowerAlgebra.dpCoeffFinsupp ε y).support) :
    DividedPowerAlgebra.dpCoeffOp ε μ y = 0 := by
  rw [DividedPowerAlgebra.dpCoeffOp_apply, ← DividedPowerAlgebra.dpCoeffFinsupp_apply]
  exact Finsupp.notMem_support_iff.mp hμ

private lemma hpdRight_lTensor_coeffOp
    {A : Type*} [CommRing A] {r : ℕ} {E : Type*} [AddCommGroup E] [Module A E]
    [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
    [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]
    (ε : E →ₗ[A] E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
      DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ)) (Fin r → AddMonoidAlgebra A (Fin r → ℕ)))
    (j : Fin r) (y : E) (ν : Fin r → ℕ) :
    DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ)) r E
      (LinearMap.lTensor E (Algebra.lmul (AddMonoidAlgebra A (Fin r → ℕ)) _
        (hpdRightAlgHom A r (single (Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A)))) (ε y)) ν =
      single (Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A) •
        (DividedPowerAlgebra.dpCoeffOp ε ν y + ν j • DividedPowerAlgebra.dpCoeffOp ε
            (ν - Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) y) := by
  let B := AddMonoidAlgebra A (Fin r → ℕ)
  let xj : B := single (Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A)
  let ej : Fin r → ℕ := Pi.single j 1
  let app := Finsupp.lapply (R := A) (M := E) ν
  change app (DividedPowerAlgebra.dpTensorFinsuppEquiv B r E
    (LinearMap.lTensor E (Algebra.lmul B _ (hpdRightAlgHom A r xj)) (ε y))) = _
  -- Step 1: Expand `ε y` in the divided-power monomial basis and compute each summand.
  conv_lhs => rw [← DividedPowerAlgebra.sum_dpCoeffOp_tmul_dpMonomial ε y]
  rw [show hpdRightAlgHom A r xj = xj • (1 + DividedPowerAlgebra.dp B 1 (Pi.single j (1 : B))) from
    hpdRightAlgHom_single_piSingle_one A r j]
  have hterm : ∀ μ : Fin r → ℕ, app (DividedPowerAlgebra.dpTensorFinsuppEquiv B r E
        (LinearMap.lTensor E
          (Algebra.lmul B _ (xj • (1 + DividedPowerAlgebra.dp B 1 (Pi.single j (1 : B)))))
          (DividedPowerAlgebra.dpCoeffOp ε μ y ⊗ₜ[B] DividedPowerAlgebra.coordDpMonomial B r μ))) =
        (if μ = ν then xj • DividedPowerAlgebra.dpCoeffOp ε μ y else 0) +
          (if μ + ej = ν then (μ j + 1) • xj • DividedPowerAlgebra.dpCoeffOp ε μ y else 0) :=
    fun μ ↦ by
      rw [LinearMap.lTensor_tmul, show Algebra.lmul B _
          (xj • (1 + DividedPowerAlgebra.dp B 1 (Pi.single j (1 : B))))
          (DividedPowerAlgebra.coordDpMonomial B r μ) =
          (xj • (1 + DividedPowerAlgebra.dp B 1 (Pi.single j (1 : B)))) *
            DividedPowerAlgebra.coordDpMonomial B r μ from rfl,
        smul_mul_assoc, one_add_mul, DividedPowerAlgebra.dp_one_single_mul_dpMonomial, smul_add,
        TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.smul_tmul, map_add, map_add,
        DividedPowerAlgebra.dpTensorFinsuppEquiv_tmul_dpMonomial,
        DividedPowerAlgebra.dpTensorFinsuppEquiv_tmul_dpMonomial]
      congr 1 <;> (change (Finsupp.single _ _) ν = _; simp [Finsupp.single_apply, ej, eq_comm])
  rw [map_sum, map_sum, map_sum, Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_add_distrib]
  -- Step 2: Collapse the degree-preserving sum to `μ = ν`.
  have hs1 : (∑ μ ∈ (DividedPowerAlgebra.dpCoeffFinsupp ε y).support,
        if μ = ν then xj • DividedPowerAlgebra.dpCoeffOp ε μ y else 0) =
      xj • DividedPowerAlgebra.dpCoeffOp ε ν y := by
    by_cases hν : ν ∈ (DividedPowerAlgebra.dpCoeffFinsupp ε y).support
    · rw [Finset.sum_eq_single ν
        (fun μ _ hne ↦ ite_eq_right hne) (fun h ↦ (h hν).elim), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right fun h : μ = ν ↦ hν (h ▸ hμ),
        dpCoeffOp_eq_zero_of_notMem_support hν, smul_zero]
  -- Step 3: Collapse the shifted sum to `μ = ν - e_j` (or `0` when `ν j = 0`).
  have hs2 : (∑ μ ∈ (DividedPowerAlgebra.dpCoeffFinsupp ε y).support,
        if μ + ej = ν then (μ j + 1) • xj • DividedPowerAlgebra.dpCoeffOp ε μ y else 0) =
      xj • (ν j • DividedPowerAlgebra.dpCoeffOp ε (ν - ej) y) := by
    rcases eq_or_ne (ν j) 0 with h0 | hpos
    · rw [h0, zero_smul, smul_zero]
      refine Finset.sum_eq_zero fun μ _ ↦ ite_eq_right fun h : μ + ej = ν ↦ ?_
      have hj := congrFun h j
      simp only [Pi.add_apply, ej, Pi.single_eq_same, h0] at hj
      omega
    · have hsub : ν - ej + ej = ν := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, ej]
        rcases eq_or_ne i j with rfl | hne <;> [ (rw [Pi.single_eq_same]; omega);
          simp [Pi.single_eq_of_ne hne] ]
      have hinj : ∀ μ : Fin r → ℕ, μ + ej = ν → μ = ν - ej := fun μ h ↦ by
        rw [← h]; ext i; simp [Pi.add_apply, Pi.sub_apply, ej]
      have hjval : (ν - ej) j + 1 = ν j := by simp only [Pi.sub_apply, ej, Pi.single_eq_same]; omega
      by_cases hmem : ν - ej ∈ (DividedPowerAlgebra.dpCoeffFinsupp ε y).support
      · rw [Finset.sum_eq_single (ν - ej)
            (fun μ _ hne ↦ ite_eq_right fun h : μ + ej = ν ↦ hne (hinj μ h))
            (fun h ↦ (h hmem).elim), ite_eq_left hsub, hjval, smul_comm]
      · rw [Finset.sum_eq_zero fun μ hμ ↦
            ite_eq_right fun h : μ + ej = ν ↦ hmem (hinj μ h ▸ hμ),
          dpCoeffOp_eq_zero_of_notMem_support hmem, smul_zero, smul_zero]
  rw [hs1, hs2, smul_add]

namespace LogHPDStratification

variable {A : Type*} [CommRing A] {r : ℕ} {E : Type*} [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]

/-- Weight-one logarithmic connection `∇_i := D_{e_i}` extracted from `ε`. -/
def toLogConnection (ε : AddMonoidAlgebra.LogHPDStratification A r E) :
    AddMonoidAlgebra.LogConnection A r E where
  coordOp i := ε.coeffOp (Pi.single i 1)
  leibniz i b y := by
    let S : Subalgebra A (AddMonoidAlgebra A (Fin r → ℕ)) :=
      { carrier := { b | ∀ y : E, ε.coeffOp (Pi.single i 1) (b • y) =
          b • ε.coeffOp (Pi.single i 1) y + coordLogDeriv A r i b • y }
        mul_mem' := fun {b₁ b₂} hb₁ hb₂ y ↦ by
          rw [mul_smul, hb₁ (b₂ • y), hb₂ y, (coordLogDeriv A r i).leibniz, smul_add,
            add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, mul_comm b₂, mul_smul]
          abel
        one_mem' := fun y ↦ by
          rw [one_smul, one_smul, (coordLogDeriv A r i).map_one_eq_zero, zero_smul, add_zero]
        add_mem' := fun {b₁ b₂} hb₁ hb₂ y ↦ by
          simp only [Set.mem_ofPred_eq] at hb₁ hb₂ ⊢
          rw [add_smul, map_add, hb₁ y, hb₂ y, add_smul, map_add, add_smul]; abel
        zero_mem' := fun _ ↦ by simp
        algebraMap_mem' := fun a y ↦ by
          rw [IsScalarTower.algebraMap_smul, map_smul, IsScalarTower.algebraMap_smul,
            (coordLogDeriv A r i).map_algebraMap, zero_smul, add_zero] }
    refine subalgebra_monoidAlg_eq_top (S := S) (fun j y ↦ ?_) b y
    have hm := congrArg
      (fun t ↦ DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ))
        r E t (Pi.single i 1))
      (ε.map_smul_right (single (Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A)) y)
    rw [hpdRight_lTensor_coeffOp, ← DividedPowerAlgebra.dpCoeffOp_apply,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def] at hm
    rw [hm, coordLogDeriv_single_piSingle]
    rcases eq_or_ne j i with rfl | hne
    · rw [ite_eq_left rfl, Pi.single_eq_same, one_smul,
        show Pi.single (M := fun _ : Fin r ↦ ℕ) j 1 - Pi.single j 1 = 0 by ext; simp [Pi.sub_apply],
        ε.coeffOp_zero, one_apply_eq_self, smul_add]
    · rw [ite_eq_right hne, zero_smul, add_zero,
        Pi.single_eq_of_ne (M := fun _ : Fin r ↦ ℕ) hne, zero_smul, add_zero]

/-- The `i`-th coordinate operator of `toLogConnection ε` is `ε.coeffOp (Pi.single i 1)`. -/
@[simp, grind =] theorem toLogConnection_coordOp
    (ε : AddMonoidAlgebra.LogHPDStratification A r E) (i : Fin r) :
    (toLogConnection ε).coordOp i = ε.coeffOp (Pi.single i 1) := by rfl

/-- `toLogConnection ε` is integrable for every logarithmic HPD-stratification `ε`. -/
theorem isIntegrable_toLogConnection (ε : AddMonoidAlgebra.LogHPDStratification A r E) :
    (toLogConnection ε).IsIntegrable :=
  (AddMonoidAlgebra.LogConnection.isIntegrable_iff _).mpr fun i j ↦
    ε.commute_coeffOp (Pi.single i 1) (Pi.single j 1)

/-- Single-coordinate operators of `ε` are falling factorials of `(toLogConnection ε).coordOp`. -/
theorem coeffOp_single_eq_descPochhammerEndo
    (ε : AddMonoidAlgebra.LogHPDStratification A r E) (i : Fin r) (k : ℕ) :
    ε.coeffOp (Pi.single i k) = ((toLogConnection ε).coordOp i).descPochhammerEndo k := by
  induction k with
  | zero => rw [Pi.single_zero, ε.coeffOp_zero, Module.End.descPochhammerEndo_zero]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · rw [zero_add, Module.End.descPochhammerEndo_one]; rfl
    · -- Step 1: Expand `D_{e_i} * D_{k e_i}` via the cocycle product law.
      have hprod := ε.coeffOp_mul (Pi.single i 1) (Pi.single i k)
      let f : (Fin r → ℕ) → Module.End A E := fun lam ↦
        (∏ j : Fin r, Nat.logHPDConst ((Pi.single i 1 : Fin r → ℕ) j)
          ((Pi.single i k : Fin r → ℕ) j) (lam j)) • ε.coeffOp lam
      let S := Fintype.piFinset fun j : Fin r ↦ Finset.range
        ((Pi.single i 1 : Fin r → ℕ) j + (Pi.single i k : Fin r → ℕ) j + 1)
      -- Step 2: Only `k e_i` and `(k + 1) e_i` contribute nonzero structure constants.
      have hsupp : ∀ lam ∈ S, lam ≠ Pi.single i k → lam ≠ Pi.single i (k + 1) → f lam = 0 := by
        intro lam hlam hnek hne1; rw [Fintype.mem_piFinset] at hlam
        have hj0 : ∀ j ≠ i, lam j = 0 := fun j hji ↦ by
          simpa [Pi.single_eq_of_ne hji] using hlam j
        have hli : lam i ≠ k ∧ lam i ≠ k + 1 := ⟨fun h ↦ hnek (by
            ext j; rcases eq_or_ne j i with rfl | hji <;> [simp [h]; simp [hj0 j hji, hji]]),
          fun h ↦ hne1 (by
            ext j; rcases eq_or_ne j i with rfl | hji <;> [simp [h]; simp [hj0 j hji, hji]])⟩
        dsimp only [f]; rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
        simp only [Pi.single_eq_same, Nat.logHPDConst_one_left, hk, ↓reduceIte, hli.1, hli.2]
      have hmemk : Pi.single i k ∈ S := Fintype.mem_piFinset.mpr fun j ↦ by
        rcases eq_or_ne j i with rfl | hji <;> simp [*]
      have hmem1 : Pi.single i (k + 1) ∈ S := Fintype.mem_piFinset.mpr fun j ↦ by
        rcases eq_or_ne j i with rfl | hji <;> simp [*]
      have hne_pair : (Pi.single i k : Fin r → ℕ) ≠ Pi.single i (k + 1) := fun h ↦ by
        have := congrFun h i; simp at this
      have hsum : ∑ lam ∈ S, f lam = f (Pi.single i k) + f (Pi.single i (k + 1)) := by
        rw [← Finset.sum_pair hne_pair]
        refine (Finset.sum_subset (Finset.insert_subset_iff.mpr
          ⟨hmemk, Finset.singleton_subset_iff.mpr hmem1⟩) fun lam hlam hnot ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hsupp lam hlam hnot.1 hnot.2
      have hp1 : (∏ j : Fin r, Nat.logHPDConst ((Pi.single i 1 : Fin r → ℕ) j)
          ((Pi.single i k : Fin r → ℕ) j) ((Pi.single i k : Fin r → ℕ) j)) = k := by
        rw [Finset.prod_eq_single i] <;> [simp [Nat.logHPDConst_one_left, hk];
            (intro j _ hji; simp [Pi.single_eq_of_ne hji]); simp]
      have hp2 : (∏ j : Fin r, Nat.logHPDConst ((Pi.single i 1 : Fin r → ℕ) j)
          ((Pi.single i k : Fin r → ℕ) j) ((Pi.single i (k + 1) : Fin r → ℕ) j)) = 1 := by
        rw [Finset.prod_eq_single i] <;> [simp [Nat.logHPDConst_one_left, hk];
            (intro j _ hji; simp [Pi.single_eq_of_ne hji]); simp]
      -- Step 3: Solve `D_{e_i} * D_{k e_i} = k • D_{k e_i} + D_{(k+1) e_i}` for `D_{(k+1) e_i}`.
      change ε.coeffOp (Pi.single i 1) * ε.coeffOp (Pi.single i k) = ∑ lam ∈ S, f lam at hprod
      rw [hsum] at hprod; dsimp only [f] at hprod; rw [hp1, hp2, one_smul] at hprod
      rw [Module.End.descPochhammerEndo_succ_left_comm, ← ih, sub_mul, ← nsmul_eq_mul,
        toLogConnection_coordOp, hprod, add_sub_cancel_left]

private lemma coeffOp_add_of_disjoint (ε : AddMonoidAlgebra.LogHPDStratification A r E)
    {μ ν : Fin r → ℕ} (hdisj : ∀ i : Fin r, μ i = 0 ∨ ν i = 0) :
    ε.coeffOp (μ + ν) = ε.coeffOp μ * ε.coeffOp ν := by
  rw [ε.coeffOp_mul μ ν, Finset.sum_eq_single (μ + ν)]
  · rw [Finset.prod_eq_one fun i _ ↦ by rcases hdisj i with h0 | h0 <;> simp [Pi.add_apply, h0],
      one_smul]
  · intro lam _ hne
    have ⟨i, hi⟩ : ∃ i, lam i ≠ (μ + ν) i := by by_contra! hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
    rcases hdisj i with h0 | h0
    · simp only [Pi.add_apply, h0, zero_add] at hi; simp [h0, hi]
    · simp only [Pi.add_apply, h0, add_zero] at hi; simp [h0, hi]
  · intro h; exact (h (Fintype.mem_piFinset.mpr fun _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

/-- **Taylor operator identification**: every coordinate operator `D_ν` of `ε` equals the
multi-index falling-factorial operator `(toLogConnection ε)_ν`. -/
theorem coeffOp_eq_multiDescPochhammerEndo
    (ε : AddMonoidAlgebra.LogHPDStratification A r E) (ν : Fin r → ℕ) :
    ε.coeffOp ν = Module.End.multiDescPochhammerEndo (toLogConnection ε).coordOp ν := by
  have haux : ∀ (l : List (Fin r)), l.Nodup →
      ε.coeffOp ((l.map fun i ↦ Pi.single (M := fun _ : Fin r ↦ ℕ) i (ν i)).sum) =
        (l.map fun i ↦ ((toLogConnection ε).coordOp i).descPochhammerEndo (ν i)).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons i t ih =>
      obtain ⟨hit, hnd⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      have hdisj : ∀ j : Fin r, (Pi.single (M := fun _ : Fin r ↦ ℕ) i (ν i)) j = 0 ∨
          ((t.map fun k ↦ Pi.single (M := fun _ : Fin r ↦ ℕ) k (ν k)).sum) j = 0 := fun j ↦ by
        rcases eq_or_ne j i with hji | hji
        · subst hji; right
          have hsum0 : ∀ u : List (Fin r), j ∉ u →
              ((u.map fun k ↦ Pi.single (M := fun _ : Fin r ↦ ℕ) k (ν k)).sum) j = 0 := by
            intro u hu
            induction u with
            | nil => rfl
            | cons k u ihu =>
              rw [List.mem_cons, not_or] at hu
              simp only [List.map_cons, List.sum_cons, Pi.add_apply]
              rw [Pi.single_eq_of_ne (M := fun _ : Fin r ↦ ℕ) hu.1, ihu hu.2, add_zero]
          exact hsum0 t hit
        · left; exact Pi.single_eq_of_ne (M := fun _ : Fin r ↦ ℕ) hji (ν i)
      rw [coeffOp_add_of_disjoint ε hdisj, coeffOp_single_eq_descPochhammerEndo, ih hnd]
  have hsum : ((List.finRange r).map fun i ↦
      Pi.single (M := fun _ : Fin r ↦ ℕ) i (ν i)).sum = ν := by
    ext j; rw [← Fin.sum_univ_def]; simp [Pi.single_apply]
  rw [Module.End.multiDescPochhammerEndo_def, ← haux (List.finRange r) (List.nodup_finRange r),
    hsum]

/-- `toLogConnection ε` is quasi-nilpotent for every logarithmic HPD-stratification `ε`. -/
theorem isQuasiNilpotent_toLogConnection (ε : AddMonoidAlgebra.LogHPDStratification A r E) :
    (toLogConnection ε).IsQuasiNilpotent := by
  rw [AddMonoidAlgebra.LogConnection.isQuasiNilpotent_iff]
  intro y i
  let S := (DividedPowerAlgebra.dpCoeffFinsupp ε.toLinearMap y).support
  refine ⟨(S.sup fun ν ↦ ν i) + 1, ?_⟩
  rw [← coeffOp_single_eq_descPochhammerEndo, AddMonoidAlgebra.LogHPDStratification.coeffOp_def,
    DividedPowerAlgebra.dpCoeffOp_apply, ← DividedPowerAlgebra.dpCoeffFinsupp_apply]
  refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
  have hle : (Pi.single (M := fun _ : Fin r ↦ ℕ) i ((S.sup fun ν ↦ ν i) + 1)) i ≤
      S.sup fun ν ↦ ν i := Finset.le_sup (f := fun ν : Fin r → ℕ ↦ ν i) hmem
  rw [Pi.single_eq_same] at hle
  omega

end LogHPDStratification

namespace LogConnection

variable {A : Type*} [CommRing A] {r : ℕ} {E : Type*} [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]

private def taylorFinsupp (conn : AddMonoidAlgebra.LogConnection A r E)
    (hInt : conn.IsIntegrable) (hQN : conn.IsQuasiNilpotent) (y : E) : (Fin r → ℕ) →₀ E :=
  Finsupp.onFinset
    (Fintype.piFinset fun i : Fin r ↦
      Finset.range (Classical.choose ((AddMonoidAlgebra.LogConnection.isQuasiNilpotent_iff conn).mp
        hQN y i)))
    (fun ν ↦ Module.End.multiDescPochhammerEndo conn.coordOp ν y)
    (fun ν hne ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr <| by
      by_contra! hle
      exact hne (Module.End.multiDescPochhammerEndo_apply_eq_zero_of_coord
        ((AddMonoidAlgebra.LogConnection.isIntegrable_iff conn).mp hInt)
        (Module.End.descPochhammerEndo_apply_eq_zero_of_le
          (Classical.choose_spec
            ((AddMonoidAlgebra.LogConnection.isQuasiNilpotent_iff conn).mp hQN y i)) hle)))

private def taylorLinearMap (conn : AddMonoidAlgebra.LogConnection A r E)
    (hInt : conn.IsIntegrable) (hQN : conn.IsQuasiNilpotent) :
    E →ₗ[A] E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
      DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ))
        (Fin r → AddMonoidAlgebra A (Fin r → ℕ)) :=
  let tf : E →ₗ[A] ((Fin r → ℕ) →₀ E) :=
    { toFun := taylorFinsupp conn hInt hQN
      map_add' := fun x y ↦ by ext ν; simp [taylorFinsupp]
      map_smul' := fun a x ↦ by ext ν; simp [taylorFinsupp, map_smul] }
  ((DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ))
    r E).symm.toLinearMap.restrictScalars A).comp tf

private lemma dpCoeffOp_taylorLinearMap (conn : AddMonoidAlgebra.LogConnection A r E)
    (hInt : conn.IsIntegrable) (hQN : conn.IsQuasiNilpotent) (ν : Fin r → ℕ) :
    DividedPowerAlgebra.dpCoeffOp (taylorLinearMap conn hInt hQN) ν =
      Module.End.multiDescPochhammerEndo conn.coordOp ν := by
  ext y
  rw [DividedPowerAlgebra.dpCoeffOp_apply, taylorLinearMap, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

omit [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E] in
private lemma list_prod_update_add_one_descPochhammerEndo
    (ops : Fin r → Module.End A E) (j : Fin r) (ν : Fin r → ℕ) (y : E)
    (l : List (Fin r)) (hl : l.Nodup) :
    ((l.map fun i ↦ (Function.update ops j (ops j + 1) i).descPochhammerEndo (ν i)).prod) y =
      ((l.map fun i ↦ (ops i).descPochhammerEndo (ν i)).prod) y +
        (if j ∈ l then ν j • ((l.map fun i ↦ (ops i).descPochhammerEndo
          ((ν - Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) i)).prod) y else 0) := by
  let ops' := Function.update ops j (ops j + 1)
  let ej : Fin r → ℕ := Pi.single j 1
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨hit, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.prod_cons, List.mem_cons]
    rcases eq_or_ne j i with rfl | hne
    · have hnot : ∀ k ∈ t, ops' k = ops k ∧ (ν - ej) k = ν k := fun k hkt ↦ by
        have hkj : k ≠ j := fun h ↦ hit (h ▸ hkt)
        exact ⟨Function.update_of_ne hkj _ _, by simp [ej, Pi.sub_apply, Pi.single_eq_of_ne hkj]⟩
      have ht1 : (t.map fun k ↦ (ops' k).descPochhammerEndo (ν k)) =
          t.map fun k ↦ (ops k).descPochhammerEndo (ν k) :=
        List.map_congr_left fun k hk ↦ by rw [(hnot k hk).1]
      have ht2 : (t.map fun k ↦ (ops k).descPochhammerEndo ((ν - ej) k)) =
          t.map fun k ↦ (ops k).descPochhammerEndo (ν k) :=
        List.map_congr_left fun k hk ↦ by rw [(hnot k hk).2]
      rw [ite_eq_left (Or.inl rfl), ht1, ht2]
      let z := ((t.map fun k ↦ (ops k).descPochhammerEndo (ν k)).prod) y
      change (ops' j).descPochhammerEndo (ν j) z = (ops j).descPochhammerEndo (ν j) z +
        ν j • (ops j).descPochhammerEndo ((ν - ej) j) z
      rw [show ops' j = ops j + 1 from Function.update_self _ _ _]
      cases hνj : ν j with
      | zero => simp
      | succ k =>
        rw [show (ν - ej) j = k by simp only [ej, Pi.sub_apply, Pi.single_eq_same, hνj]; omega,
          Module.End.descPochhammerEndo_add_one_succ, LinearMap.add_apply, LinearMap.smul_apply]
    · rw [Function.update_of_ne (Ne.symm hne), mul_apply_eq_comp, ih hnd, map_add,
        ← mul_apply_eq_comp]
      congr 1
      by_cases hjt : j ∈ t
      · rw [ite_eq_left (Or.inr hjt), ite_eq_left hjt, map_nsmul,
          show (ν - ej) i = ν i by simp [ej, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hne)],
          mul_apply_eq_comp]
      · simp [hne, hjt]

/-- **Logarithmic Taylor HPD-stratification** `ε_∇(y) = ∑ ν, (∇)_ν y ⊗ₜ e^[ν]` associated to an
integrable, quasi-nilpotent logarithmic connection `conn`. -/
def toLogHPDStratification (conn : AddMonoidAlgebra.LogConnection A r E)
    (hInt : conn.IsIntegrable) (hQN : conn.IsQuasiNilpotent) :
    AddMonoidAlgebra.LogHPDStratification A r E where
  toLinearMap := taylorLinearMap conn hInt hQN
  counit := (DividedPowerAlgebra.counit_iff_dpCoeffOp_zero _).mpr <| by
    rw [dpCoeffOp_taylorLinearMap, Module.End.multiDescPochhammerEndo_zero]
  cocycle := (DividedPowerAlgebra.cocycle_iff_dpCoeffOp_comp _).mpr fun μ ν ↦ by
    simp_rw [dpCoeffOp_taylorLinearMap]
    exact Module.End.multiDescPochhammerEndo_mul
      ((AddMonoidAlgebra.LogConnection.isIntegrable_iff conn).mp hInt) μ ν
  map_smul_right b y := by
    let B := AddMonoidAlgebra A (Fin r → ℕ)
    let ε := taylorLinearMap conn hInt hQN
    -- Step 1: Collect elements `b ∈ B` satisfying `p₂`-semilinearity into an `A`-subalgebra.
    let S : Subalgebra A B :=
      { carrier := { b | ∀ y : E,
          ε (b • y) = LinearMap.lTensor E (Algebra.lmul B _ (hpdRightAlgHom A r b)) (ε y) }
        mul_mem' := fun {b₁ b₂} hb₁ hb₂ y ↦ by
          rw [mul_smul, hb₁ (b₂ • y), hb₂ y, map_mul, map_mul, Module.End.mul_eq_comp,
            LinearMap.lTensor_comp, LinearMap.comp_apply]
        one_mem' := fun y ↦ by
          rw [one_smul, map_one, map_one]; change ε y = LinearMap.lTensor E LinearMap.id (ε y)
          rw [LinearMap.lTensor_id, LinearMap.id_apply]
        add_mem' := fun {b₁ b₂} hb₁ hb₂ y ↦ by
          simp only [Set.mem_ofPred_eq] at hb₁ hb₂ ⊢
          rw [add_smul, map_add, hb₁ y, hb₂ y, map_add, map_add, LinearMap.lTensor_add,
            LinearMap.add_apply]
        zero_mem' := fun _ ↦ by simp
        algebraMap_mem' := fun a y ↦ by
          rw [IsScalarTower.algebraMap_smul, map_smul, AlgHom.commutes,
            Algebra.algebraMap_eq_smul_one,
            ← IsScalarTower.algebraMap_smul B a (1 : DividedPowerAlgebra B (Fin r → B)),
            map_smul, map_one, LinearMap.lTensor_smul, LinearMap.smul_apply,
            IsScalarTower.algebraMap_smul]
          change a • ε y = a • (LinearMap.lTensor E LinearMap.id (ε y))
          rw [LinearMap.lTensor_id, LinearMap.id_apply] }
    refine subalgebra_monoidAlg_eq_top (S := S) (fun j y ↦ ?_) b y
    -- Step 2: Verify `p₂`-semilinearity on each generator `x_j` via intertwining `∇_i ∘ L_j`.
    let xj : B := single (Pi.single (M := fun _ : Fin r ↦ ℕ) j 1) (1 : A)
    let Lj : Module.End A E :=
      { toFun := fun z ↦ xj • z, map_add' := smul_add xj
        map_smul' := fun a z ↦ by
          rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul B a,
            ← IsScalarTower.algebraMap_smul B a, smul_comm] }
    let ops' : Fin r → Module.End A E := Function.update conn.coordOp j (conn.coordOp j + 1)
    have hintw : ∀ i : Fin r, (conn.coordOp i).comp Lj = Lj.comp (ops' i) := fun i ↦ by
      ext z; simp only [LinearMap.comp_apply, Lj, LinearMap.coe_mk, AddHom.coe_mk,
        conn.leibniz, xj, coordLogDeriv_single_piSingle, ops']
      rcases eq_or_ne j i with rfl | hne
      · rw [ite_eq_left rfl, Function.update_self, LinearMap.add_apply, one_apply_eq_self,
          smul_add]
      · rw [ite_eq_right hne, zero_smul, add_zero, Function.update_of_ne (Ne.symm hne)]
    apply (DividedPowerAlgebra.dpTensorFinsuppEquiv B r E).injective
    ext ν
    rw [hpdRight_lTensor_coeffOp, ← DividedPowerAlgebra.dpCoeffOp_apply]
    change DividedPowerAlgebra.dpCoeffOp (taylorLinearMap conn hInt hQN) ν (xj • y) =
      xj • (DividedPowerAlgebra.dpCoeffOp (taylorLinearMap conn hInt hQN) ν y +
        ν j • DividedPowerAlgebra.dpCoeffOp (taylorLinearMap conn hInt hQN) (ν - Pi.single j 1) y)
    simp_rw [dpCoeffOp_taylorLinearMap]
    have hcomp := DFunLike.congr_fun
      (Module.End.multiDescPochhammerEndo_comp_eq (fun i ↦ (hintw i).symm) ν) y
    simp only [LinearMap.comp_apply, Lj, LinearMap.coe_mk, AddHom.coe_mk] at hcomp
    rw [← hcomp]
    congr 1
    -- Step 3: Apply the coordinate-shift identity for multi-index falling factorials.
    have hf := list_prod_update_add_one_descPochhammerEndo conn.coordOp j ν y
      (List.finRange r) (List.nodup_finRange r)
    rwa [ite_eq_left (List.mem_finRange j), ← Module.End.multiDescPochhammerEndo_def,
      ← Module.End.multiDescPochhammerEndo_def, ← Module.End.multiDescPochhammerEndo_def] at hf

/-- The `ν`-th coordinate operator of `toLogHPDStratification conn hInt hQN` is the multi-index
falling-factorial operator `(conn.coordOp)_ν`. -/
@[simp, grind =] theorem toLogHPDStratification_coeffOp
    (conn : AddMonoidAlgebra.LogConnection A r E) (hInt : conn.IsIntegrable)
    (hQN : conn.IsQuasiNilpotent) (ν : Fin r → ℕ) :
    (toLogHPDStratification conn hInt hQN).coeffOp ν =
      Module.End.multiDescPochhammerEndo conn.coordOp ν := by
  rw [AddMonoidAlgebra.LogHPDStratification.coeffOp_def]
  exact dpCoeffOp_taylorLinearMap conn hInt hQN ν

end LogConnection

namespace LogHPDStratification

variable (A : Type*) [CommRing A] (r : ℕ) (E : Type*) [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]

/-- **Kato's logarithmic HPD–connection equivalence**: logarithmic HPD-stratifications on `E` over
`(A[ℕ^r], ℕ^r)` correspond bijectively to quasi-nilpotent integrable logarithmic connections. -/
def equivQuasiNilpotentIntegrableConnection :
    AddMonoidAlgebra.LogHPDStratification A r E ≃
      { conn : AddMonoidAlgebra.LogConnection A r E //
          conn.IsIntegrable ∧ conn.IsQuasiNilpotent } where
  toFun ε :=
    ⟨toLogConnection ε, isIntegrable_toLogConnection ε, isQuasiNilpotent_toLogConnection ε⟩
  invFun conn := LogConnection.toLogHPDStratification conn.1 conn.2.1 conn.2.2
  left_inv ε := by
    ext : 1
    refine DividedPowerAlgebra.ext_dpCoeffOp fun ν ↦ ?_
    rw [← AddMonoidAlgebra.LogHPDStratification.coeffOp_def,
      LogConnection.toLogHPDStratification_coeffOp,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def,
      coeffOp_eq_multiDescPochhammerEndo]
  right_inv conn := by
    apply Subtype.ext
    ext i y
    change ((LogConnection.toLogHPDStratification conn.1 conn.2.1 conn.2.2).coeffOp
      (Pi.single i 1)) y = _
    rw [LogConnection.toLogHPDStratification_coeffOp, Module.End.multiDescPochhammerEndo_single,
      Module.End.descPochhammerEndo_one]

/-- Forward evaluation of `equivQuasiNilpotentIntegrableConnection` yields `toLogConnection ε`. -/
@[simp, grind =] theorem equivQuasiNilpotentIntegrableConnection_apply
    (ε : AddMonoidAlgebra.LogHPDStratification A r E) :
    (equivQuasiNilpotentIntegrableConnection A r E ε).1 = toLogConnection ε := by rfl

/-- Inverse evaluation of `equivQuasiNilpotentIntegrableConnection` yields
`LogConnection.toLogHPDStratification`. -/
@[simp, grind =] theorem equivQuasiNilpotentIntegrableConnection_symm_apply
    (conn : { conn : AddMonoidAlgebra.LogConnection A r E //
      conn.IsIntegrable ∧ conn.IsQuasiNilpotent }) :
    (equivQuasiNilpotentIntegrableConnection A r E).symm conn =
      LogConnection.toLogHPDStratification conn.1 conn.2.1 conn.2.2 := by rfl

end LogHPDStratification

section HorizontalMorphisms

variable {A : Type*} [CommRing A] {r : ℕ} {E E' : Type*}
  [AddCommGroup E] [Module A E] [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [AddCommGroup E'] [Module A E'] [Module (AddMonoidAlgebra A (Fin r → ℕ)) E']
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E']

/-- A `B`-linear map `f : E →ₗ[B] E'` is horizontal for `conn` and `conn'` if `f` intertwines every
coordinate operator `conn.coordOp i` with `conn'.coordOp i`. -/
def LogConnection.IsHorizontal (conn : AddMonoidAlgebra.LogConnection A r E)
    (conn' : AddMonoidAlgebra.LogConnection A r E')
    (f : E →ₗ[AddMonoidAlgebra A (Fin r → ℕ)] E') : Prop :=
  ∀ i : Fin r, (f.restrictScalars A).comp (conn.coordOp i) =
    (conn'.coordOp i).comp (f.restrictScalars A)

/-- Unfolding equivalence for `LogConnection.IsHorizontal`. -/
@[grind =] theorem LogConnection.isHorizontal_iff (conn : AddMonoidAlgebra.LogConnection A r E)
    (conn' : AddMonoidAlgebra.LogConnection A r E')
    (f : E →ₗ[AddMonoidAlgebra A (Fin r → ℕ)] E') :
    LogConnection.IsHorizontal conn conn' f ↔
      ∀ i : Fin r, (f.restrictScalars A).comp (conn.coordOp i) =
        (conn'.coordOp i).comp (f.restrictScalars A) := by rfl

/-- A `B`-linear map `f : E →ₗ[B] E'` is HPD-horizontal for `ε` and `ε'` if `(f ⊗ id) ∘ ε = ε' ∘
f`. -/
def LogHPDStratification.IsHorizontal (ε : AddMonoidAlgebra.LogHPDStratification A r E)
    (ε' : AddMonoidAlgebra.LogHPDStratification A r E')
    (f : E →ₗ[AddMonoidAlgebra A (Fin r → ℕ)] E') : Prop :=
  ∀ y : E, LinearMap.rTensor (DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ))
      (Fin r → AddMonoidAlgebra A (Fin r → ℕ))) f (ε.toLinearMap y) = ε'.toLinearMap (f y)

/-- Unfolding equivalence for `LogHPDStratification.IsHorizontal`. -/
@[grind =] theorem LogHPDStratification.isHorizontal_iff
    (ε : AddMonoidAlgebra.LogHPDStratification A r E)
    (ε' : AddMonoidAlgebra.LogHPDStratification A r E')
    (f : E →ₗ[AddMonoidAlgebra A (Fin r → ℕ)] E') :
    LogHPDStratification.IsHorizontal ε ε' f ↔ ∀ y : E, LinearMap.rTensor
        (DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ))
          (Fin r → AddMonoidAlgebra A (Fin r → ℕ))) f (ε.toLinearMap y) =
        ε'.toLinearMap (f y) := by rfl

omit [Module A E] [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [Module A E'] [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E'] in
private lemma dpTensorFinsuppEquiv_rTensor_apply
    (f : E →ₗ[AddMonoidAlgebra A (Fin r → ℕ)] E')
    (t : E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
      DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ)) (Fin r → AddMonoidAlgebra A (Fin r → ℕ)))
    (ν : Fin r → ℕ) :
    DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ)) r E'
      (LinearMap.rTensor _ f t) ν =
      f (DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ)) r E t ν) := by
  refine TensorProduct.inductionOn t (fun y g ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
  rw [LinearMap.rTensor_tmul, DividedPowerAlgebra.dpTensorFinsuppEquiv_def,
    DividedPowerAlgebra.dpTensorFinsuppEquiv_def,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]

/-- **Compatibility of Kato's equivalence with horizontal morphisms**: a `B`-linear map `f : E
→ₗ[B] E'` is HPD-horizontal for `ε` and `ε'` iff it is horizontal for `toLogConnection ε` and
`toLogConnection ε'`. -/
theorem LogHPDStratification.isHorizontal_iff_toLogConnection
    (ε : AddMonoidAlgebra.LogHPDStratification A r E)
    (ε' : AddMonoidAlgebra.LogHPDStratification A r E')
    (f : E →ₗ[AddMonoidAlgebra A (Fin r → ℕ)] E') :
    LogHPDStratification.IsHorizontal ε ε' f ↔
      LogConnection.IsHorizontal
        (LogHPDStratification.toLogConnection ε)
        (LogHPDStratification.toLogConnection ε') f := by
  constructor
  · intro h i
    ext y
    have hy := congrArg (fun t ↦ DividedPowerAlgebra.dpTensorFinsuppEquiv
      (AddMonoidAlgebra A (Fin r → ℕ)) r E' t (Pi.single i 1)) (h y)
    rwa [dpTensorFinsuppEquiv_rTensor_apply, ← DividedPowerAlgebra.dpCoeffOp_apply,
      ← DividedPowerAlgebra.dpCoeffOp_apply,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def] at hy
  · intro h y
    apply (DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ)) r E').injective
    ext ν
    rw [dpTensorFinsuppEquiv_rTensor_apply, ← DividedPowerAlgebra.dpCoeffOp_apply,
      ← DividedPowerAlgebra.dpCoeffOp_apply,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def]
    change (f.restrictScalars A) (ε.coeffOp ν y) = ε'.coeffOp ν ((f.restrictScalars A) y)
    rw [LogHPDStratification.coeffOp_eq_multiDescPochhammerEndo,
      LogHPDStratification.coeffOp_eq_multiDescPochhammerEndo]
    exact DFunLike.congr_fun (Module.End.multiDescPochhammerEndo_comp_eq h ν) y

end HorizontalMorphisms

end KatoEquivalence

/-! ### 2. Canonical Self Witness and Non-Quasi-Nilpotent Obstructions -/

namespace LogConnection

section SelfConnection

variable (A : Type*) [CommRing A] (r : ℕ)

/-- Canonical logarithmic connection `∇_self = (θ_1, ..., θ_r)` on `AddMonoidAlgebra A (Fin r →
ℕ)`. -/
def self : AddMonoidAlgebra.LogConnection A r (AddMonoidAlgebra A (Fin r → ℕ)) where
  coordOp i := (coordLogDeriv A r i).toLinearMap
  leibniz i b y := by
    change coordLogDeriv A r i (b * y) = b * coordLogDeriv A r i y + coordLogDeriv A r i b * y
    rw [(coordLogDeriv A r i).leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]

/-- The `i`-th coordinate operator of `LogConnection.self A r` is
`(coordLogDeriv A r i).toLinearMap`. -/
@[simp, grind =] theorem self_coordOp (i : Fin r) :
    (self A r).coordOp i = (coordLogDeriv A r i).toLinearMap := by rfl

/-- `LogConnection.self A r` is integrable over every commutative ring `A`. -/
theorem isIntegrable_self : (self A r).IsIntegrable :=
  (AddMonoidAlgebra.LogConnection.isIntegrable_iff _).mpr (commute_coordLogDeriv A r)

private lemma descPochhammerEndo_coordLogDeriv_single (i : Fin r) (n : ℕ) (m : Fin r → ℕ) (a : A) :
    Module.End.descPochhammerEndo (coordLogDeriv A r i).toLinearMap n (single m a) =
      (Polynomial.aeval (m i : ℤ) (descPochhammer ℤ n)) • single m a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Module.End.descPochhammerEndo_succ_left_comm, mul_apply_eq_comp, ih, map_zsmul,
      LinearMap.sub_apply, Derivation.coeFn_coe, coordLogDeriv_single,
      show ((n : Module.End A (AddMonoidAlgebra A (Fin r → ℕ))) (single m a)) =
        n • single m a by rw [← nsmul_one, LinearMap.smul_apply, one_apply_eq_self],
      ← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg,
      ← sub_zsmul (m := (m i : ℤ)) (n := (n : ℤ)), descPochhammer_succ_right, map_mul, map_sub,
      Polynomial.aeval_X, map_natCast, mul_comm (Polynomial.aeval _ _), mul_zsmul, smul_comm]

/-- `LogConnection.self A r` is quasi-nilpotent over every commutative ring `A`. -/
theorem isQuasiNilpotent_self : (self A r).IsQuasiNilpotent := by
  rw [AddMonoidAlgebra.LogConnection.isQuasiNilpotent_iff]
  intro b i
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨N₁, hN₁⟩ := hx
    obtain ⟨N₂, hN₂⟩ := hy
    exact ⟨max N₁ N₂, by rw [map_add,
      Module.End.descPochhammerEndo_apply_eq_zero_of_le hN₁ (le_max_left _ _),
      Module.End.descPochhammerEndo_apply_eq_zero_of_le hN₂ (le_max_right _ _), add_zero]⟩
  | single m a =>
    refine ⟨m i + 1, ?_⟩
    rw [self_coordOp, descPochhammerEndo_coordLogDeriv_single]
    have hprod : ∀ k : ℕ, descPochhammer ℤ k =
        ∏ j ∈ Finset.range k, (Polynomial.X - (j : Polynomial ℤ)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ]
    rw [hprod, map_prod,
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self (m i))) (by simp), zero_smul]

/-- Under Kato's equivalence, `LogConnection.self A r` corresponds to `b ↦ 1 ⊗ₜ p₂(b)`. -/
@[simp, grind =] theorem toLogHPDStratification_self_apply (b : AddMonoidAlgebra A (Fin r → ℕ)) :
    (toLogHPDStratification (self A r) (isIntegrable_self A r)
        (isQuasiNilpotent_self A r)).toLinearMap b =
      (1 : AddMonoidAlgebra A (Fin r → ℕ)) ⊗ₜ hpdRightAlgHom A r b := by
  let ε := toLogHPDStratification (self A r) (isIntegrable_self A r) (isQuasiNilpotent_self A r)
  have h1 : ε.toLinearMap 1 = (1 : AddMonoidAlgebra A (Fin r → ℕ)) ⊗ₜ 1 := by
    apply (DividedPowerAlgebra.dpTensorFinsuppEquiv (AddMonoidAlgebra A (Fin r → ℕ)) r _).injective
    refine Finsupp.ext fun ν ↦ ?_
    rw [show (1 : DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ)) _) =
        DividedPowerAlgebra.coordDpMonomial _ r 0 by rw [DividedPowerAlgebra.coordDpMonomial_zero],
      DividedPowerAlgebra.dpTensorFinsuppEquiv_tmul_dpMonomial]
    rw [← DividedPowerAlgebra.dpCoeffOp_apply,
      ← AddMonoidAlgebra.LogHPDStratification.coeffOp_def, toLogHPDStratification_coeffOp]
    rcases eq_or_ne ν 0 with rfl | hne
    · simp
    · have ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by by_contra! h; exact hne (funext h)
      rw [Finsupp.single_eq_of_ne hne]
      refine Module.End.multiDescPochhammerEndo_apply_eq_zero_of_coord
        ((AddMonoidAlgebra.LogConnection.isIntegrable_iff _).mp (isIntegrable_self A r))
        (i₀ := i) (Module.End.descPochhammerEndo_apply_eq_zero_of_le ?_
          (Nat.one_le_iff_ne_zero.mpr hi))
      rw [Module.End.descPochhammerEndo_one, self_coordOp, Derivation.coeFn_coe,
        (coordLogDeriv A r i).map_one_eq_zero]
  calc
    ε.toLinearMap b = ε.toLinearMap (b • 1) := by rw [smul_eq_mul, mul_one]
    _ = LinearMap.lTensor _ (Algebra.lmul _ _ (hpdRightAlgHom A r b)) (ε.toLinearMap 1) :=
        ε.map_smul_right b 1
    _ = (1 : AddMonoidAlgebra A (Fin r → ℕ)) ⊗ₜ hpdRightAlgHom A r b := by
        rw [h1, LinearMap.lTensor_tmul]
        change (1 : AddMonoidAlgebra A (Fin r → ℕ)) ⊗ₜ (hpdRightAlgHom A r b * 1) = _
        rw [mul_one]

/-- **Nontrivial witness for `LogConnection.self`**: when `[Nontrivial A]` and `1 ≤ r`, at the
first coordinate generator `x₀ = single (Pi.single ⟨0, hr⟩ 1) 1` one has `(θ₀)_1(x₀) = x₀ ≠ 0`
and `(θ₀)_2(x₀) = 0`. -/
theorem self_witness_nontrivial [Nontrivial A] {hr : 1 ≤ r} :
    ((self A r).coordOp ⟨0, hr⟩).descPochhammerEndo 1
        (single (Pi.single (M := fun _ : Fin r ↦ ℕ) ⟨0, hr⟩ 1) (1 : A)) =
      single (Pi.single (M := fun _ : Fin r ↦ ℕ) ⟨0, hr⟩ 1) (1 : A) ∧
    single (Pi.single (M := fun _ : Fin r ↦ ℕ) ⟨0, hr⟩ 1) (1 : A) ≠ 0 ∧
    ((self A r).coordOp ⟨0, hr⟩).descPochhammerEndo 2
        (single (Pi.single (M := fun _ : Fin r ↦ ℕ) ⟨0, hr⟩ 1) (1 : A)) = 0 := by
  refine ⟨?_, single_ne_zero.mpr one_ne_zero, ?_⟩
  · rw [Module.End.descPochhammerEndo_one, self_coordOp, Derivation.coeFn_coe,
      coordLogDeriv_single_piSingle, ite_eq_left rfl]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Module.End.descPochhammerEndo_succ_left_comm,
      Module.End.descPochhammerEndo_one, mul_apply_eq_comp, self_coordOp,
      LinearMap.sub_apply, Derivation.coeFn_coe, coordLogDeriv_single_piSingle,
      ite_eq_left rfl, coordLogDeriv_single_piSingle, ite_eq_left rfl, Nat.cast_one,
      one_apply_eq_self, sub_self]

end SelfConnection

section TwistObstructions

variable (A : Type*) [CommRing A] (r : ℕ)

/-- Constant-shifted logarithmic connection twisting `θ_{i₀}` by `c • id_B` and leaving `θ_j`
unchanged for `j ≠ i₀`. -/
def twistConst (i₀ : Fin r) (c : A) :
    AddMonoidAlgebra.LogConnection A r (AddMonoidAlgebra A (Fin r → ℕ)) where
  coordOp i := (coordLogDeriv A r i).toLinearMap +
    if i = i₀ then algebraMap A (Module.End A (AddMonoidAlgebra A (Fin r → ℕ))) c else 0
  leibniz i b y := by
    simp only [LinearMap.add_apply]
    have hl := (self A r).leibniz i b y
    rw [self_coordOp] at hl
    rcases eq_or_ne i i₀ with rfl | hne
    · simp only [↓reduceIte, Module.algebraMap_end_apply]
      rw [smul_add, hl, smul_comm b c y]
      abel
    · rw [ite_eq_right hne, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, add_zero]
      exact hl

/-- At the twisted coordinate `i₀`, `(twistConst A r i₀ c).coordOp i₀` shifts `θ_{i₀}` by
`c • id_B`. -/
@[simp, grind =] theorem twistConst_coordOp_same (i₀ : Fin r) (c : A) :
    (twistConst A r i₀ c).coordOp i₀ = (coordLogDeriv A r i₀).toLinearMap +
        algebraMap A (Module.End A (AddMonoidAlgebra A (Fin r → ℕ))) c := by
  simp [twistConst]

/-- Away from the twisted coordinate `i₀`, `(twistConst A r i₀ c).coordOp i` agrees with `θ_i`. -/
@[simp, grind =] theorem twistConst_coordOp_of_ne {i i₀ : Fin r} (hne : i ≠ i₀) (c : A) :
    (twistConst A r i₀ c).coordOp i = (coordLogDeriv A r i).toLinearMap := by
  simp [twistConst, hne]

/-- `twistConst A r i₀ c` is integrable for every `i₀ : Fin r` and `c : A`. -/
theorem isIntegrable_twistConst (i₀ : Fin r) (c : A) : (twistConst A r i₀ c).IsIntegrable := by
  rw [AddMonoidAlgebra.LogConnection.isIntegrable_iff]
  let B := AddMonoidAlgebra A (Fin r → ℕ)
  intro i j
  have hsc : ∀ (k u : Fin r), Commute (if u = i₀ then algebraMap A (Module.End A B) c else 0)
      (coordLogDeriv A r k).toLinearMap := fun k u ↦ by
    rcases eq_or_ne u i₀ with rfl | hu <;>
      [ (simp only [↓reduceIte]; exact Algebra.commutes c _); simp [hu] ]
  have hss : Commute (if i = i₀ then algebraMap A (Module.End A B) c else 0)
      (if j = i₀ then algebraMap A (Module.End A B) c else 0) := by
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj, Commute.refl]
  exact ((commute_coordLogDeriv A r i j).add_right (hsc i j).symm).add_left
    ((hsc j i).add_right hss)

private lemma algebraMap_monoidAlg_injective (R : Type*) [CommRing R] (r : ℕ) :
    Function.Injective (algebraMap R (AddMonoidAlgebra R (Fin r → ℕ))) := fun f g hfg ↦ by
  simpa [coe_algebraMap] using congrArg (fun x ↦ x.coeff 0) hfg

private lemma descPochhammer_add_int (a b : ℕ) :
    descPochhammer ℤ (a + b) =
      descPochhammer ℤ a * (descPochhammer ℤ b).comp (Polynomial.X - (a : Polynomial ℤ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, descPochhammer_succ_right, ih, descPochhammer_succ_right,
      Polynomial.mul_comp, mul_assoc]
    congr 1
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.natCast_comp, sub_sub, Nat.cast_add]

private lemma descPochhammerEndo_twistConst_one (i₀ : Fin r) (c : A) (n : ℕ) :
    ((twistConst A r i₀ c).coordOp i₀).descPochhammerEndo n 1 =
      algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) (Polynomial.aeval c (descPochhammer ℤ n)) := by
  let B := AddMonoidAlgebra A (Fin r → ℕ)
  induction n with
  | zero => simp [map_one]
  | succ n ih =>
    rw [Module.End.descPochhammerEndo_succ_left_comm, mul_apply_eq_comp, ih]
    have hact : ((twistConst A r i₀ c).coordOp i₀ - (n : Module.End A B))
        (algebraMap A B (Polynomial.aeval c (descPochhammer ℤ n))) =
        algebraMap A B ((c - n) * Polynomial.aeval c (descPochhammer ℤ n)) := by
      rw [LinearMap.sub_apply, twistConst_coordOp_same, LinearMap.add_apply,
        Derivation.coeFn_coe, (coordLogDeriv A r i₀).map_algebraMap, zero_add,
        Module.algebraMap_end_apply, Algebra.smul_def, map_mul, map_sub, map_natCast, sub_mul]
      congr 1
      rw [← nsmul_one, LinearMap.smul_apply, one_apply_eq_self, nsmul_eq_mul]
    exact hact.trans <| congrArg (algebraMap A B) <| by
      rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast, mul_comm]

/-- **Characteristic-`p` Artin–Schreier iterate identity**: over an `𝔽_p`-algebra `A`, `(c •
id)_{k * p} = ((c^p - c)^k) • id` for all `c : A` and `k : ℕ`. -/
theorem descPochhammerEndo_algebraMap_mul_char {p : ℕ} [Fact p.Prime] [CharP A p]
    {E : Type*} [AddCommGroup E] [Module A E] (c : A) (k : ℕ) :
    (algebraMap A (Module.End A E) c).descPochhammerEndo (k * p) =
      algebraMap A (Module.End A E) ((c ^ p - c) ^ k) := by
  have hpoly : ∀ m : ℕ, Polynomial.aeval c (descPochhammer ℤ (m * p)) = (c ^ p - c) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, descPochhammer_add_int (m * p) p, map_mul, ih, pow_succ]
      congr 1
      let φ : Polynomial (ZMod p) →+* A := Polynomial.eval₂RingHom (ZMod.castHom dvd_rfl A) c
      have hmapZ : ∀ q : Polynomial ℤ, Polynomial.aeval c q =
          φ (Polynomial.map (Int.castRingHom (ZMod p)) q) := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
        | monomial n z =>
          simp [φ, Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.eval₂_monomial]
      rw [hmapZ, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_natCast, descPochhammer_map, Nat.cast_mul,
        CharP.cast_eq_zero (Polynomial (ZMod p)) p, mul_zero, sub_zero, Polynomial.comp_X,
        descPochhammer_zmod_prime]
      simp [φ]
  rw [Module.End.descPochhammerEndo_def,
    Polynomial.aeval_algebraMap_apply (Module.End A E) c, hpoly k]

/-- **Positive-characteristic Artin–Schreier obstruction**: over `A = Polynomial (ZMod p)` (`p`
prime) with `1 ≤ r`, twisting `θ_0` by `Polynomial.X` yields an integrable logarithmic
connection that is not quasi-nilpotent (and hence admits no logarithmic HPD-stratification). -/
theorem not_isQuasiNilpotent_twistConst_zmod_X (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    ¬ (twistConst (Polynomial (ZMod p)) r ⟨0, hr⟩ Polynomial.X).IsQuasiNilpotent := by
  intro hQN
  obtain ⟨N, hN⟩ := (AddMonoidAlgebra.LogConnection.isQuasiNilpotent_iff _).mp hQN 1 ⟨0, hr⟩
  let k := max N 1
  have hzero := Module.End.descPochhammerEndo_apply_eq_zero_of_le hN
    (le_trans (le_max_left N 1) (Nat.le_mul_of_pos_right k hp.out.pos))
  rw [descPochhammerEndo_twistConst_one] at hzero
  have h1 := DFunLike.congr_fun (descPochhammerEndo_algebraMap_mul_char (A := Polynomial (ZMod p))
    (E := Polynomial (ZMod p)) (Polynomial.X : Polynomial (ZMod p)) k) 1
  rw [Module.End.descPochhammerEndo_def,
    Polynomial.aeval_algebraMap_apply (Module.End (Polynomial (ZMod p)) (Polynomial (ZMod p)))
      (Polynomial.X : Polynomial (ZMod p)), Module.algebraMap_end_apply,
    Module.algebraMap_end_apply, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  have hp0 : ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ^ k) = 0 :=
    h1.symm.trans (algebraMap_monoidAlg_injective (Polynomial (ZMod p)) r
      (hzero.trans (map_zero _).symm))
  have hmon : ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ^ k).Monic :=
    (Polynomial.monic_X_pow_sub
      (by rw [Polynomial.degree_X]; exact Nat.cast_lt.mpr hp.out.one_lt)).pow k
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  exact hmon.ne_zero hp0

/-- **Characteristic-zero non-integer residue obstruction**: over `A = ℚ` with `1 ≤ r`, twisting
`θ_0` by `1 / 2` yields an integrable logarithmic connection that is not quasi-nilpotent. -/
theorem not_isQuasiNilpotent_twistConst_rat_half {r : ℕ} (hr : 1 ≤ r) :
    ¬ (twistConst ℚ r ⟨0, hr⟩ (1 / 2 : ℚ)).IsQuasiNilpotent := by
  intro hQN
  obtain ⟨N, hN⟩ := (AddMonoidAlgebra.LogConnection.isQuasiNilpotent_iff _).mp hQN 1 ⟨0, hr⟩
  rw [descPochhammerEndo_twistConst_one] at hN
  have heval0 : Polynomial.aeval (1 / 2 : ℚ) (descPochhammer ℤ N) = 0 :=
    algebraMap_monoidAlg_injective ℚ r (hN.trans (map_zero _).symm)
  have hne : ∀ n : ℕ, Polynomial.aeval (1 / 2 : ℚ) (descPochhammer ℤ n) ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]
      refine mul_ne_zero ih fun hsub ↦ ?_
      have h2 : (2 : ℚ) * (1 / 2 - (n : ℚ)) = 0 := by rw [hsub, mul_zero]
      have h1 : (1 : ℚ) - 2 * (n : ℚ) = 0 := by ring_nf at h2 ⊢; exact h2
      have hint : (1 : ℤ) = 2 * (n : ℤ) := by exact_mod_cast sub_eq_zero.mp h1
      omega
  exact hne N heval0

/-- Monomial-twisted logarithmic connection on `AddMonoidAlgebra A (Fin 2 → ℕ)` with
`∇_0 = θ_0 + x_1` and `∇_1 = θ_1`, having nonzero curvature `[θ_1, θ_0 + x_1] = x_1`. -/
def twistMonomial : AddMonoidAlgebra.LogConnection A 2 (AddMonoidAlgebra A (Fin 2 → ℕ)) where
  coordOp i := (coordLogDeriv A 2 i).toLinearMap +
    if i = 0 then LinearMap.mulLeft A (single (Pi.single (1 : Fin 2) (1 : ℕ)) (1 : A)) else 0
  leibniz i b y := by
    simp only [LinearMap.add_apply]
    have hl := (self A 2).leibniz i b y
    rw [self_coordOp] at hl
    rcases eq_or_ne i 0 with rfl | hne
    · simp only [↓reduceIte, LinearMap.mulLeft_apply]
      rw [smul_add, hl]
      simp only [smul_eq_mul]
      rw [mul_left_comm]
      abel
    · simp only [hne, ↓reduceIte, LinearMap.zero_apply, add_zero]
      exact hl

/-- At coordinate `0`, `(twistMonomial A).coordOp 0` is `θ_0` twisted by left multiplication by
the second coordinate monomial `x_1`. -/
@[simp, grind =] theorem twistMonomial_coordOp_zero :
    (twistMonomial A).coordOp 0 = (coordLogDeriv A 2 0).toLinearMap +
      LinearMap.mulLeft A (single (Pi.single (1 : Fin 2) (1 : ℕ)) (1 : A)) := by
  simp [twistMonomial]

/-- At coordinate `1`, `(twistMonomial A).coordOp 1` equals `θ_1`. -/
@[simp, grind =] theorem twistMonomial_coordOp_one :
    (twistMonomial A).coordOp 1 = (coordLogDeriv A 2 1).toLinearMap := by
  simp [twistMonomial]

/-- **Non-integrability witness**: over any nontrivial commutative ring `A`, `twistMonomial A`
fails `LogConnection.IsIntegrable` because `[∇_1, ∇_0](1) = x_1 ≠ 0`. -/
theorem not_isIntegrable_twistMonomial [Nontrivial A] : ¬ (twistMonomial A).IsIntegrable := by
  intro hInt
  have hcomm := DFunLike.congr_fun
    ((AddMonoidAlgebra.LogConnection.isIntegrable_iff _).mp hInt 1 0) 1
  change (twistMonomial A).coordOp 1 ((twistMonomial A).coordOp 0 1) =
    (twistMonomial A).coordOp 0 ((twistMonomial A).coordOp 1 1) at hcomm
  rw [twistMonomial_coordOp_zero, twistMonomial_coordOp_one, LinearMap.add_apply,
    Derivation.coeFn_coe, Derivation.coeFn_coe, (coordLogDeriv A 2 0).map_one_eq_zero,
    (coordLogDeriv A 2 1).map_one_eq_zero, zero_add, LinearMap.mulLeft_apply, mul_one,
    coordLogDeriv_single_piSingle, ite_eq_left rfl, map_zero] at hcomm
  exact single_ne_zero.mpr (one_ne_zero (α := A)) hcomm

end TwistObstructions

end LogConnection

end PaperLib.AlgebraicGeometry.Cohomology.LogCrystallineCohomology

end

end
