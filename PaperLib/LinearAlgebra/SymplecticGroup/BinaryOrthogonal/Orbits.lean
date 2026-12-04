module

public import PaperLib.LinearAlgebra.BilinearForm.CharTwo
public import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.Basic
public import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.SymplecticQuotient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.HouseholderGen
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Quotient Action and Vector Orbits of Binary Orthogonal Groups

This module classifies the quotient action of $\mathrm{O}(2n + 2, \mathbb{F}_2)$ on the
symplectic reduction $E_{2n+2} / \langle \mathbf{1}_{2n+2} \rangle$ and the vector orbits of
$\mathrm{O}(N, \mathbb{F}_2)$ on $\mathbb{F}_2^N$ under standard Lean axioms:

1. **Quotient action compatibility**: `Matrix.SymplecticGroup.evenParityQuotientSympEquiv`
   realizes the linear equivalence
   $E_{2n+2} / \langle \mathbf{1}_{2n+2} \rangle \simeq_{\mathbb{F}_2} \mathbb{F}_2^{2n}$, and
   `Matrix.SymplecticGroup.evenParityQuotientSympEquiv_mulVec` proves equivariance with respect to
   `Matrix.SymplecticGroup.orthogonalEvenQuotientHom`.
2. **Orbit classification**: `Matrix.SymplecticGroup.exists_mem_orthogonalGroup_mulVec_eq_iff`
   characterizes $\mathrm{O}(N, \mathbb{F}_2)$-orbits on $\mathbb{F}_2^N$ by the invariants
   $v = 0$, $v = \mathbf{1}_N$, and $\mathrm{parity}(v)$, and
   `Matrix.SymplecticGroup.natCard_orbits_orthogonalGroup_two_mul` proves that in even dimension
   $2n$ there are $1$ orbit for $n = 0$, $3$ orbits for $n = 1$, and $4$ orbits for $n \ge 2$.

## Main declarations

* `Matrix.SymplecticGroup.evenParityQuotientSympEquiv`,
  `Matrix.SymplecticGroup.evenParityQuotientSympEquiv_mk`,
  `Matrix.SymplecticGroup.evenParityQuotientSympEquiv_mulVec`: linear equivalence and equivariant
  symplectic action on $E_{2n+2} / \langle \mathbf{1}_{2n+2} \rangle$.
* `Matrix.SymplecticGroup.orthogonalGroup_smul_eq_mulVec`,
  `Matrix.SymplecticGroup.exists_mem_orthogonalGroup_mulVec_eq_iff`,
  `Matrix.SymplecticGroup.natCard_orbits_orthogonalGroup_two_mul`: orbit invariants and exact
  orbit counts for $\mathrm{O}(2n, \mathbb{F}_2)$ on $\mathbb{F}_2^{2n}$.
-/

public section

namespace Matrix.SymplecticGroup

/-- Local commutative star structure on `ZMod 2`. -/
private local instance instStarRingZModTwo : StarRing (ZMod 2) := starRingOfComm

private lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-! ### Part 1: Quotient Action Compatibility on $E_{2n+2} / \langle \mathbf{1}_{2n+2} \rangle$ -/

section QuotientActionCompatibility

private def allOnesEvenSub (n : ℕ) : evenParitySubmodule (2 * n + 2) :=
  ⟨allOnes (2 * n + 2), allOnes_mem_evenParitySubmodule_two_mul (n + 1)⟩

private def evenProjLin (n : ℕ) :
    evenParitySubmodule (2 * n + 2) →ₗ[ZMod 2] ((Fin n ⊕ Fin n) → ZMod 2) where
  toFun v := (evenSympProjMatrix n *ᵥ v.1) ∘ Matrix.finSumEquivTwoMul n
  map_add' u v := by
    ext s
    change (evenSympProjMatrix n *ᵥ (u.1 + v.1)) (Matrix.finSumEquivTwoMul n s) =
      (evenSympProjMatrix n *ᵥ u.1) (Matrix.finSumEquivTwoMul n s) +
        (evenSympProjMatrix n *ᵥ v.1) (Matrix.finSumEquivTwoMul n s)
    rw [Matrix.mulVec_add, Pi.add_apply]
  map_smul' c v := by
    ext s
    change (evenSympProjMatrix n *ᵥ (c • v.1)) (Matrix.finSumEquivTwoMul n s) =
      c • (evenSympProjMatrix n *ᵥ v.1) (Matrix.finSumEquivTwoMul n s)
    rw [Matrix.mulVec_smul, Pi.smul_apply]

private lemma ker_evenProjLin (n : ℕ) :
    LinearMap.ker (evenProjLin n) =
      Submodule.span (ZMod 2)
        {(⟨allOnes (2 * n + 2), allOnes_mem_evenParitySubmodule_two_mul (n + 1)⟩ :
          evenParitySubmodule (2 * n + 2))} := by
  apply le_antisymm
  · intro v hv
    have hPv : evenSympProjMatrix n *ᵥ v.1 = 0 := by
      ext i
      have hi := congrFun (LinearMap.mem_ker.mp hv) ((Matrix.finSumEquivTwoMul n).symm i)
      dsimp only [evenProjLin, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply] at hi
      rw [Equiv.apply_symm_apply] at hi; exact hi
    have hQP :=
      evenSympDualMatrix_mul_proj_mulVec_of_even n (mem_evenParitySubmodule_iff.mp v.2)
    rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero] at hQP
    have hv_eq :
        v = v.1 (Fin.last (2 * n + 1)) •
          (⟨allOnes (2 * n + 2), allOnes_mem_evenParitySubmodule_two_mul (n + 1)⟩ :
            evenParitySubmodule (2 * n + 2)) := by
      refine Subtype.ext (funext fun t ↦ ?_)
      have ht := congrFun hQP.symm t
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
      have hadd := congrArg (v.1 t + ·) ht
      have hlhs :
          v.1 t + (v.1 t + v.1 (Fin.last (2 * n + 1)) * allOnes (2 * n + 2) t) =
            v.1 (Fin.last (2 * n + 1)) * allOnes (2 * n + 2) t := by
        rw [← add_assoc, zmodTwo_add_self, zero_add]
      rw [hlhs, add_zero] at hadd
      change v.1 t = v.1 (Fin.last (2 * n + 1)) * allOnes (2 * n + 2) t
      exact hadd.symm
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change evenProjLin n
      ⟨allOnes (2 * n + 2), allOnes_mem_evenParitySubmodule_two_mul (n + 1)⟩ = 0
    ext s
    change (evenSympProjMatrix n *ᵥ allOnes (2 * n + 2)) (Matrix.finSumEquivTwoMul n s) = 0
    rw [evenSympProjMatrix_mulVec_allOnes, Pi.zero_apply]

private lemma surjective_evenProjLin (n : ℕ) : Function.Surjective (evenProjLin n) := by
  intro y
  let y' : Fin (2 * n) → ZMod 2 := y ∘ (Matrix.finSumEquivTwoMul n).symm
  refine ⟨⟨evenSympDualMatrix n *ᵥ y', by
    rw [mem_evenParitySubmodule_iff]; exact parity_evenSympDualMatrix_mulVec n y'⟩, ?_⟩
  ext s
  change (evenSympProjMatrix n *ᵥ (evenSympDualMatrix n *ᵥ y'))
    (Matrix.finSumEquivTwoMul n s) = y s
  rw [Matrix.mulVec_mulVec, evenSympProjMatrix_mul_dual, Matrix.one_mulVec]
  simp [y']

/-- Linear isomorphism
$(E_{2n+2} / \mathrm{span}\{\mathbf{1}_{2n+2}\}) \simeq_{\mathbb{F}_2}
(\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \to \mathbb{F}_2)$
realized by the symplectic hyperplane projection rows `sympHyperplaneRow`. -/
noncomputable def evenParityQuotientSympEquiv (n : ℕ) :
    (evenParitySubmodule (2 * n + 2) ⧸
        Submodule.span (ZMod 2)
          {(⟨allOnes (2 * n + 2), allOnes_mem_evenParitySubmodule_two_mul (n + 1)⟩ :
            evenParitySubmodule (2 * n + 2))}) ≃ₗ[ZMod 2]
      ((Fin n ⊕ Fin n) → ZMod 2) :=
  (Submodule.quotEquivOfEq
    (Submodule.span (ZMod 2)
      {(⟨allOnes (2 * n + 2), allOnes_mem_evenParitySubmodule_two_mul (n + 1)⟩ :
        evenParitySubmodule (2 * n + 2))})
    (LinearMap.ker (evenProjLin n)) (ker_evenProjLin n).symm).trans
    ((evenProjLin n).quotKerEquivOfSurjective (surjective_evenProjLin n))

/-- Evaluation of `evenParityQuotientSympEquiv` on a coset `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem evenParityQuotientSympEquiv_mk (n : ℕ) (v : evenParitySubmodule (2 * n + 2)) :
    evenParityQuotientSympEquiv n (Submodule.Quotient.mk v) =
      fun s ↦ sympHyperplaneRow n (2 * n + 2) (Matrix.finSumEquivTwoMul n s) ⬝ᵥ v.1 := by
  rw [evenParityQuotientSympEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  ext s
  simp [evenProjLin, Matrix.mulVec, dotProduct, evenSympProjMatrix_apply]

/-- Compatibility of `evenParityQuotientSympEquiv` with the left action of
`A : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)` on `evenParitySubmodule (2 * n + 2)` and
the symplectic quotient homomorphism `orthogonalEvenQuotientHom n A`. -/
theorem evenParityQuotientSympEquiv_mulVec (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2))
    (v : evenParitySubmodule (2 * n + 2)) :
    evenParityQuotientSympEquiv n
        (Submodule.Quotient.mk
          ⟨(A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v.1,
            by rw [mem_evenParitySubmodule_iff, parity_mulVec_of_mem_orthogonalGroup A.2]
               exact mem_evenParitySubmodule_iff.mp v.2⟩) =
      (orthogonalEvenQuotientHom n A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ
        evenParityQuotientSympEquiv n (Submodule.Quotient.mk v) := by
  rw [evenParityQuotientSympEquiv_mk, evenParityQuotientSympEquiv_mk,
    coe_orthogonalEvenQuotientHom]
  have hQP :=
    evenSympDualMatrix_mul_proj_mulVec_of_even n (mem_evenParitySubmodule_iff.mp v.2)
  have hA1 : (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
      allOnes (2 * n + 2) = allOnes (2 * n + 2) :=
    mulVec_allOnes_eq_of_mem_orthogonalGroup A.2
  have hLHS :
      evenSympProjMatrix n *ᵥ
          ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v.1) =
        (evenSympProjMatrix n *
            (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
            evenSympDualMatrix n) *ᵥ
          (evenSympProjMatrix n *ᵥ v.1) := by
    calc
      evenSympProjMatrix n *ᵥ
          ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v.1)
          = evenSympProjMatrix n *ᵥ
              ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
                (v.1 + v.1 (Fin.last (2 * n + 1)) • allOnes (2 * n + 2))) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, hA1, Matrix.mulVec_add,
              Matrix.mulVec_smul, evenSympProjMatrix_mulVec_allOnes, smul_zero, add_zero]
      _ = (evenSympProjMatrix n *
              (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
              evenSympDualMatrix n) *ᵥ
            (evenSympProjMatrix n *ᵥ v.1) := by
          rw [← hQP]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hR : ∀ t : Fin n ⊕ Fin n,
      sympHyperplaneRow n (2 * n + 2) (Matrix.finSumEquivTwoMul n t) ⬝ᵥ v.1 =
        (evenSympProjMatrix n *ᵥ v.1) (Matrix.finSumEquivTwoMul n t) := fun t ↦ by
    simp [Matrix.mulVec, dotProduct, evenSympProjMatrix_apply]
  ext s
  have hL : sympHyperplaneRow n (2 * n + 2) (Matrix.finSumEquivTwoMul n s) ⬝ᵥ
        ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v.1) =
      (evenSympProjMatrix n *ᵥ
        ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v.1))
        (Matrix.finSumEquivTwoMul n s) := by
    simp [Matrix.mulVec, dotProduct, evenSympProjMatrix_apply]
  rw [hL, hLHS, Matrix.mulVec, dotProduct]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, hR]
  exact (Equiv.sum_comp (Matrix.finSumEquivTwoMul n) fun i ↦
    (evenSympProjMatrix n * (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
      evenSympDualMatrix n) (Matrix.finSumEquivTwoMul n s) i *
      (evenSympProjMatrix n *ᵥ v.1) i).symm

end QuotientActionCompatibility

/-! ### Part 2: Orbits of $\mathrm{O}(N, \mathbb{F}_2)$ on $\mathbb{F}_2^N$ -/

section OrthogonalOrbits

/-- The canonical left action of `Matrix.orthogonalGroup (Fin N) (ZMod 2)` on `Fin N → ZMod 2`
is left matrix-vector multiplication `mulVec`. -/
theorem orthogonalGroup_smul_eq_mulVec {N : ℕ}
    (A : Matrix.orthogonalGroup (Fin N) (ZMod 2)) (v : Fin N → ZMod 2) :
    A • v = (A : Matrix (Fin N) (Fin N) (ZMod 2)) *ᵥ v := rfl

private lemma mulVec_orthogonalGroup_eq_iff_eq {N : ℕ}
    (A : Matrix.orthogonalGroup (Fin N) (ZMod 2)) (u v : Fin N → ZMod 2) :
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) *ᵥ u =
        (A : Matrix (Fin N) (Fin N) (ZMod 2)) *ᵥ v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := congrArg ((A : Matrix (Fin N) (Fin N) (ZMod 2))ᵀ *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' (Fin N) (ZMod 2)).mp A.2, Matrix.one_mulVec] using h1

/-- Two binary vectors `u, v : Fin N → ZMod 2` lie in the same orbit of
`Matrix.orthogonalGroup (Fin N) (ZMod 2)` if and only if `(u = 0 ↔ v = 0)`,
`(u = allOnes N ↔ v = allOnes N)`, and `parity u = parity v`. -/
theorem exists_mem_orthogonalGroup_mulVec_eq_iff {N : ℕ} (u v : Fin N → ZMod 2) :
    (∃ A : Matrix.orthogonalGroup (Fin N) (ZMod 2),
        (A : Matrix (Fin N) (Fin N) (ZMod 2)) *ᵥ u = v) ↔
      (u = 0 ↔ v = 0) ∧ (u = allOnes N ↔ v = allOnes N) ∧ parity u = parity v := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨⟨fun hu ↦ by rw [hu, Matrix.mulVec_zero], fun hv ↦ ?_⟩,
      ⟨fun hu ↦ by rw [hu, mulVec_allOnes_eq_of_mem_orthogonalGroup A.2], fun hv ↦ ?_⟩,
      (parity_mulVec_of_mem_orthogonalGroup A.2 u).symm⟩
    · rw [← Matrix.mulVec_zero (A : Matrix (Fin N) (Fin N) (ZMod 2))] at hv
      exact (mulVec_orthogonalGroup_eq_iff_eq A u 0).mp hv
    · rw [← mulVec_allOnes_eq_of_mem_orthogonalGroup A.2] at hv
      exact (mulVec_orthogonalGroup_eq_iff_eq A u (allOnes N)).mp hv
  · rintro ⟨h0, h1, hp⟩
    by_cases hu0 : u = 0
    · exact ⟨1, by rw [hu0, h0.mp hu0, Submonoid.coe_one, Matrix.one_mulVec]⟩
    · by_cases hu1 : u = allOnes N
      · exact ⟨1, by rw [hu1, h1.mp hu1, Submonoid.coe_one, Matrix.one_mulVec]⟩
      · have hv0 : v ≠ 0 := fun h ↦ hu0 (h0.mpr h)
        have hv1 : v ≠ allOnes N := fun h ↦ hu1 (h1.mpr h)
        obtain ⟨a, b, ha, hb, _, hab⟩ := exists_two_householderBin_mulVec_eq hu0 hv0 hu1 hv1 hp
        refine ⟨householderBin b hb * householderBin a ha, ?_⟩
        simpa [coe_householderBin] using hab

private def orbitTagTwo (u : Fin 2 → ZMod 2) : Fin 3 :=
  if u = 0 then 0 else if u = allOnes 2 then 1 else 2

private lemma orbitTagTwo_eq_iff (u v : Fin 2 → ZMod 2) :
    orbitTagTwo u = orbitTagTwo v ↔
      (u = 0 ↔ v = 0) ∧ (u = allOnes 2 ↔ v = allOnes 2) ∧ parity u = parity v := by
  have hfin2_par : ∀ x : Fin 2 → ZMod 2, x ≠ 0 → x ≠ allOnes 2 → parity x = 1 := by
    intro x hx0 hx1
    rcases zmodTwo_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases zmodTwo_eq_zero_or_one (x 1) with h1 | h1
    · exact (hx0 (funext fun i ↦ by fin_cases i <;> simp [h0, h1])).elim
    · rw [parity_eq_dotProduct_allOnes, dotProduct, Fin.sum_univ_two]; simp [h0, h1]
    · rw [parity_eq_dotProduct_allOnes, dotProduct, Fin.sum_univ_two]; simp [h0, h1]
    · exact (hx1 (funext fun i ↦ by fin_cases i <;> simp [h0, h1])).elim
  have hall_ne : allOnes 2 ≠ 0 := (allOnes_eq_zero_iff 2).not.mpr (by decide)
  constructor
  · intro huv
    dsimp only [orbitTagTwo] at huv
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
    · simp [hu0, hv0]
    · simp only [hu0, hv0, ↓reduceIte] at huv; split_ifs at huv <;> exact absurd huv (by decide)
    · simp only [hu0, hv0, ↓reduceIte] at huv; split_ifs at huv <;> exact absurd huv (by decide)
    · by_cases hu1 : u = allOnes 2 <;> by_cases hv1 : v = allOnes 2
      · simp [hu1, hv1]
      · simp only [hv0, hu1, hv1, hall_ne, ↓reduceIte] at huv; exact absurd huv (by decide)
      · simp only [hu0, hu1, hv1, hall_ne, ↓reduceIte] at huv; exact absurd huv (by decide)
      · exact ⟨⟨fun h ↦ (hu0 h).elim, fun h ↦ (hv0 h).elim⟩,
          ⟨fun h ↦ (hu1 h).elim, fun h ↦ (hv1 h).elim⟩,
          by rw [hfin2_par u hu0 hu1, hfin2_par v hv0 hv1]⟩
  · rintro ⟨h0, h1, -⟩
    dsimp only [orbitTagTwo]
    by_cases hu0 : u = 0
    · simp [hu0, h0.mp hu0]
    · have hv0 : v ≠ 0 := fun h ↦ hu0 (h0.mpr h)
      by_cases hu1 : u = allOnes 2
      · simp [hu1, h1.mp hu1, hall_ne]
      · have hv1 : v ≠ allOnes 2 := fun h ↦ hu1 (h1.mpr h)
        simp [hu0, hv0, hu1, hv1]

private def orbitTagEven (N : ℕ) (u : Fin N → ZMod 2) : Fin 4 :=
  if u = 0 then 0 else if u = allOnes N then 1 else if parity u = 0 then 2 else 3

private lemma orbitTagEven_eq_iff {N : ℕ} (hN : N ≠ 0) (u v : Fin N → ZMod 2) :
    orbitTagEven N u = orbitTagEven N v ↔
      (u = 0 ↔ v = 0) ∧ (u = allOnes N ↔ v = allOnes N) ∧ parity u = parity v := by
  have hall_ne : allOnes N ≠ 0 := (allOnes_eq_zero_iff N).not.mpr hN
  constructor
  · intro huv
    dsimp only [orbitTagEven] at huv
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
    · simp [hu0, hv0]
    · simp only [hu0, hv0, ↓reduceIte] at huv; split_ifs at huv <;> exact absurd huv (by decide)
    · simp only [hu0, hv0, ↓reduceIte] at huv; split_ifs at huv <;> exact absurd huv (by decide)
    · by_cases hu1 : u = allOnes N <;> by_cases hv1 : v = allOnes N
      · simp [hu1, hv1]
      · simp only [hv0, hu1, hv1, hall_ne, ↓reduceIte] at huv
        by_cases hpv : parity v = 0 <;> simp [hpv] at huv
      · simp only [hu0, hu1, hv1, hall_ne, ↓reduceIte] at huv
        by_cases hpu : parity u = 0 <;> simp [hpu] at huv
      · refine ⟨⟨fun h ↦ (hu0 h).elim, fun h ↦ (hv0 h).elim⟩,
          ⟨fun h ↦ (hu1 h).elim, fun h ↦ (hv1 h).elim⟩, ?_⟩
        simp only [hu0, hv0, hu1, hv1, ↓reduceIte] at huv
        rcases zmodTwo_eq_zero_or_one (parity u) with hpu | hpu <;>
          rcases zmodTwo_eq_zero_or_one (parity v) with hpv | hpv <;>
          simp [hpu, hpv] at huv ⊢
  · rintro ⟨h0, h1, hp⟩
    dsimp only [orbitTagEven]
    by_cases hu0 : u = 0
    · simp [hu0, h0.mp hu0]
    · have hv0 : v ≠ 0 := fun h ↦ hu0 (h0.mpr h)
      by_cases hu1 : u = allOnes N
      · simp [hu1, h1.mp hu1, hall_ne]
      · have hv1 : v ≠ allOnes N := fun h ↦ hu1 (h1.mpr h)
        simp [hu0, hv0, hu1, hv1, hp]

/-- The number of orbits of `Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2)` on
`Fin (2 * n) → ZMod 2` is `1` when `n = 0`, `3` when `n = 1`, and `4` when `n ≥ 2`. -/
theorem natCard_orbits_orthogonalGroup_two_mul (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2))
      (Fin (2 * n) → ZMod 2)) = if n = 0 then 1 else if n = 1 then 3 else 4 := by
  classical
  rcases n with _ | _ | m
  · simp only [Nat.mul_zero, ↓reduceIte]
    have : Subsingleton (Fin 0 → ZMod 2) := ⟨fun u v ↦ funext fun x ↦ Fin.elim0 x⟩
    let _ : Unique (MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin 0) (ZMod 2))
        (Fin 0 → ZMod 2)) :=
      ⟨⟨⟦0⟧⟩, fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg Quotient.mk'' (Subsingleton.elim x 0)⟩
    exact Nat.card_unique
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hinv : ∀ u v : Fin 2 → ZMod 2,
        (MulAction.orbitRel (Matrix.orthogonalGroup (Fin 2) (ZMod 2))
          (Fin 2 → ZMod 2)).r u v → orbitTagTwo u = orbitTagTwo v := by
      rintro u v ⟨A, huv⟩
      have hvu := (exists_mem_orthogonalGroup_mulVec_eq_iff v u).mp ⟨A, huv⟩
      exact (orbitTagTwo_eq_iff u v).mpr ⟨hvu.1.symm, hvu.2.1.symm, hvu.2.2.symm⟩
    let φ :
        MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin 2) (ZMod 2))
          (Fin 2 → ZMod 2) ≃ Fin 3 :=
      Equiv.ofBijective (Quotient.lift orbitTagTwo hinv)
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v huv ↦ Quotient.sound <|
            (exists_mem_orthogonalGroup_mulVec_eq_iff v u).mpr (by
              have h := (orbitTagTwo_eq_iff u v).mp huv
              exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩),
          fun k ↦ by
            fin_cases k
            · exact ⟨⟦0⟧, by simp [orbitTagTwo]⟩
            · exact ⟨⟦allOnes 2⟧, by simp [orbitTagTwo, (allOnes_eq_zero_iff 2).not.mpr]⟩
            · refine ⟨⟦Pi.single 0 1⟧, ?_⟩
              have hne0 : (Pi.single 0 1 : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
                have := congrFun h 0; simp at this
              have hne1 : (Pi.single 0 1 : Fin 2 → ZMod 2) ≠ allOnes 2 := fun h ↦ by
                have := congrFun h 1; simp at this
              simp [orbitTagTwo, hne0, hne1]⟩
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hm0 : m + 2 ≠ 0 := by omega
    have hm1 : m + 2 ≠ 1 := by omega
    simp only [hm0, hm1, ↓reduceIte]
    let N := 2 * (m + 2)
    have hN : N ≠ 0 := by omega
    have hinv : ∀ u v : Fin N → ZMod 2,
        (MulAction.orbitRel (Matrix.orthogonalGroup (Fin N) (ZMod 2))
          (Fin N → ZMod 2)).r u v → orbitTagEven N u = orbitTagEven N v := by
      rintro u v ⟨A, huv⟩
      have hvu := (exists_mem_orthogonalGroup_mulVec_eq_iff v u).mp ⟨A, huv⟩
      exact (orbitTagEven_eq_iff hN u v).mpr ⟨hvu.1.symm, hvu.2.1.symm, hvu.2.2.symm⟩
    let φ :
        MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin N) (ZMod 2))
          (Fin N → ZMod 2) ≃ Fin 4 :=
      Equiv.ofBijective (Quotient.lift (orbitTagEven N) hinv)
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v huv ↦ Quotient.sound <|
            (exists_mem_orthogonalGroup_mulVec_eq_iff v u).mpr (by
              have h := (orbitTagEven_eq_iff hN u v).mp huv
              exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩),
          fun k ↦ by
            fin_cases k
            · exact ⟨⟦0⟧, by simp [orbitTagEven]⟩
            · exact ⟨⟦allOnes N⟧, by simp [orbitTagEven, (allOnes_eq_zero_iff N).not.mpr hN]⟩
            · let i₀ : Fin N := ⟨0, by omega⟩
              let i₁ : Fin N := ⟨1, by omega⟩
              let i₂ : Fin N := ⟨2, by omega⟩
              let w : Fin N → ZMod 2 := Pi.single i₀ 1 + Pi.single i₁ 1
              have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
              have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
              have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
              have hw0 : w ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [w, h01] at this
              have hw1 : w ≠ allOnes N := fun h ↦ by
                have := congrFun h i₂; simp [w, h02.symm, h12.symm] at this
              have hwp : parity w = 0 := by
                simp only [w, parity_add, parity_single]; exact zmodTwo_add_self 1
              exact ⟨⟦w⟧, by simp [orbitTagEven, hw0, hw1, hwp]⟩
            · let i₀ : Fin N := ⟨0, by omega⟩
              let i₁ : Fin N := ⟨1, by omega⟩
              let w : Fin N → ZMod 2 := Pi.single i₀ 1
              have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
              have hw0 : w ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [w] at this
              have hw1 : w ≠ allOnes N := fun h ↦ by
                have := congrFun h i₁; simp [w, h01.symm] at this
              have hwp : parity w ≠ 0 := by rw [parity_single]; decide
              exact ⟨⟦w⟧, by simp [orbitTagEven, hw0, hw1, hwp]⟩⟩
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_fin]

end OrthogonalOrbits

end Matrix.SymplecticGroup
