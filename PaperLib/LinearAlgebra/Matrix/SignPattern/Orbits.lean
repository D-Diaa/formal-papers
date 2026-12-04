module

public import PaperLib.LinearAlgebra.Matrix.SignPattern.Cycles
public import PaperLib.LinearAlgebra.Submodule.WeightedCycle.WeightedPerm

import PaperLib.LinearAlgebra.Submodule.WeightedCycle.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Orbit Decomposition, Spectral Root Counts, and Two-Cycle Covers of Composite Cycles

This module decomposes a `PaperLib.Matrix.SignPattern.CompositeCycle` into its simple-cycle
orbits under `Equiv.Perm.SameCycle`, defines the orbit-wise and total spectral root-count
invariants (`posRealCount`, `negRealCount`, `realCount`, `nonrealCount`), establishes additivity
under disjoint unions and invariance under principal submatrix embeddings, and characterizes
`2`-cycle covers and odd-cycle parity.

## Main declarations

- `PaperLib.Matrix.SignPattern.CompositeCycle.orbitFinset`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.orbitLen`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.orbitEntryProdSign`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.orbitCycleSign`: orbit finset, length,
  entry-product sign, and signed cycle sign on simple-cycle orbits.
- `PaperLib.Matrix.SignPattern.CompositeCycle.orbitPosRealCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.orbitNegRealCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.orbitRealCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.orbitNonrealCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.posRealCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.negRealCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.realCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.nonrealCount`: orbit-wise and total nonzero real /
  nonreal root counts `R₊(Γ)`, `R₋(Γ)`, and `C(Γ)` of an unperturbed cycle matrix `B_Γ(0)`.
- `PaperLib.Matrix.SignPattern.CompositeCycle.IsTwoCycleCover`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.negTwoCycleCount`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.posTwoCycleCount`: `2`-cycle covers and
  negative/positive `2`-cycle counts.
- `PaperLib.Matrix.SignPattern.CompositeCycle.realCount_of_isTwoCycleCover`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.nonrealCount_of_isTwoCycleCover`,
  `PaperLib.Matrix.SignPattern.CompositeCycle.even_card_oddCycles_of_even_length`: exact root
  counts of `2`-cycle covers and odd-cycle parity for even-length composite cycles.

## References

- Carolyn A. Eschenbach and Charles R. Johnson, *Sign patterns that require real, nonreal or
  pure imaginary eigenvalues*, Linear and Multilinear Algebra (1991),
  `doi:10.1080/03081089108818079`.
- Frank J. Hall and Zhongshan Li, *Sign Pattern Matrices*, in *Handbook of Linear Algebra*,
  Chapman & Hall/CRC, 2006, `doi:10.1201/9781420010572.ch33`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

namespace SignPattern

namespace CompositeCycle

section Orbits

variable {ι : Type*} {P : SignPattern ι}

/-- The finite set of all simple-cycle orbits of `Γ.perm`. -/
noncomputable def orbitFinset (Γ : CompositeCycle P) :
    Finset (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :=
  @Finset.univ _ (Fintype.ofFinite _)

theorem orbitFinset_def (Γ : CompositeCycle P) :
    Γ.orbitFinset =
      @Finset.univ _ (Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm))) := by
  rfl

@[simp]
theorem mem_orbitFinset (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : q ∈ Γ.orbitFinset :=
  @Finset.mem_univ _ (Fintype.ofFinite _) q

/-- For any `[Fintype]` instance on the cycle quotient, `Γ.orbitFinset` equals `Finset.univ`. -/
theorem orbitFinset_eq_univ (Γ : CompositeCycle P)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm))] :
    Γ.orbitFinset = Finset.univ := by
  ext q; simp

/-- Length of the simple cycle orbit `q` of `Γ.perm`. -/
noncomputable def orbitLen (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : ℕ :=
  Function.minimalPeriod Γ.perm q.out

theorem orbitLen_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitLen q = Function.minimalPeriod Γ.perm q.out := by rfl

/-- On an equivalence class `⟦v⟧`, `orbitLen` equals the minimal period of `v`. -/
theorem orbitLen_mk (Γ : CompositeCycle P) (v : Γ.support) :
    Γ.orbitLen ⟦v⟧ = Function.minimalPeriod Γ.perm v := by
  rw [orbitLen_def]
  exact Equiv.Perm.SameCycle.minimalPeriod_eq (Γ.perm.sameCycle_out_iff.mpr rfl)

/-- Every orbit of `Γ.perm` has strictly positive length. -/
theorem orbitLen_pos (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : 0 < Γ.orbitLen q :=
  Function.minimalPeriod_pos_of_mem_periodicPts (Γ.perm.injective.mem_periodicPts q.out)

/-- The sum of orbit lengths of `Γ` equals `Γ.length`. -/
theorem sum_orbitLen (Γ : CompositeCycle P) :
    ∑ q ∈ Γ.orbitFinset, Γ.orbitLen q = Γ.length := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  let e := Γ.perm.sigmaCycleEquiv Quotient.out Γ.perm.existsUnique_sameCycle_out
  have hcard :
      Fintype.card
        (Σ q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm),
          Fin (Function.minimalPeriod Γ.perm q.out - 1 + 1)) =
      Γ.length := by
    rw [Fintype.card_congr e, Fintype.card_coe, Γ.length_def]
  rw [Fintype.card_sigma] at hcard
  simpa [orbitFinset_eq_univ, orbitLen_def, Γ.perm.minimalPeriod_sub_one_add_one] using hcard

/-- Each orbit length of `Γ` is at most `Γ.length`. -/
theorem orbitLen_le_length (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : Γ.orbitLen q ≤ Γ.length := by
  rw [← Γ.sum_orbitLen]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Γ.mem_orbitFinset q)

/-- Product of `SignType` entries of `P` along the orbit `q` of `Γ.perm`. -/
noncomputable def orbitEntryProdSign (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : SignType :=
  PaperLib.Equiv.Perm.quotientMonodromy Γ.perm (fun v : Γ.support ↦ P v.1 (Γ.perm v).1) q

theorem orbitEntryProdSign_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitEntryProdSign q =
      PaperLib.Equiv.Perm.quotientMonodromy Γ.perm (fun v : Γ.support ↦ P v.1 (Γ.perm v).1) q := by
  rfl

/-- Orbit entry-product sign expressed as a product over `Finset.range (Γ.orbitLen q)`. -/
theorem orbitEntryProdSign_eq_prod_range (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitEntryProdSign q =
      ∏ k ∈ Finset.range (Γ.orbitLen q),
        P ((Γ.perm ^ k) q.out).1 (Γ.perm ((Γ.perm ^ k) q.out)).1 := by
  rw [orbitEntryProdSign_def, ← PaperLib.Equiv.Perm.monodromy_out, Equiv.Perm.monodromy_def,
    Equiv.Perm.cycleCoeff_def, orbitLen_def]

/-- Every orbit entry-product sign of a composite cycle is nonzero. -/
theorem orbitEntryProdSign_ne_zero (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : Γ.orbitEntryProdSign q ≠ 0 := by
  rw [orbitEntryProdSign_eq_prod_range, Finset.prod_ne_zero_iff]
  intro k _
  exact Γ.nonzero ((Γ.perm ^ k) q.out)

/-- Every orbit entry-product sign equals `1` or `-1`. -/
theorem orbitEntryProdSign_eq_one_or_neg_one (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitEntryProdSign q = 1 ∨ Γ.orbitEntryProdSign q = -1 := by
  rcases SignType.trichotomy (Γ.orbitEntryProdSign q) with h | h | h
  · exact Or.inr h
  · exact (Γ.orbitEntryProdSign_ne_zero q h).elim
  · exact Or.inl h

/-- The product of `orbitEntryProdSign` over all orbits equals `Γ.entryProdSign`. -/
theorem prod_orbitEntryProdSign (Γ : CompositeCycle P) :
    ∏ q ∈ Γ.orbitFinset, Γ.orbitEntryProdSign q = Γ.entryProdSign := by
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  simp_rw [orbitEntryProdSign_eq_prod_range, orbitLen_def]
  rw [orbitFinset_eq_univ]
  exact Equiv.Perm.prod_quotient_sameCycle_prod_range Γ.perm
    (fun v : Γ.support ↦ P v.1 (Γ.perm v).1)

/-- Signed cycle sign `(-1)^(k - 1) * π` of the simple cycle orbit `q` of `Γ`. -/
noncomputable def orbitCycleSign (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : SignType :=
  (-1 : SignType) ^ (Γ.orbitLen q - 1) * Γ.orbitEntryProdSign q

theorem orbitCycleSign_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitCycleSign q =
      (-1 : SignType) ^ (Γ.orbitLen q - 1) * Γ.orbitEntryProdSign q := by rfl

/-- Every orbit cycle sign of a composite cycle is nonzero. -/
theorem orbitCycleSign_ne_zero (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : Γ.orbitCycleSign q ≠ 0 :=
  orbitCycleSign_def Γ q ▸ mul_ne_zero (pow_ne_zero _ (by decide)) (Γ.orbitEntryProdSign_ne_zero q)

/-- Every orbit cycle sign equals `1` or `-1`. -/
theorem orbitCycleSign_eq_one_or_neg_one (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitCycleSign q = 1 ∨ Γ.orbitCycleSign q = -1 := by
  rcases SignType.trichotomy (Γ.orbitCycleSign q) with h | h | h
  · exact Or.inr h
  · exact (Γ.orbitCycleSign_ne_zero q h).elim
  · exact Or.inl h

private lemma signType_cast_perm_sign {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) =
      ∏ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
        (-1 : ℝ) ^ (Function.minimalPeriod σ q.out - 1) := by
  classical
  let e := σ.sigmaCycleEquiv Quotient.out σ.existsUnique_sameCycle_out
  let a : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
      Fin (Function.minimalPeriod σ q.out - 1 + 1) → ℝ := fun _ _ ↦ 1
  let b := Pi.basisFun ℝ α
  let f : (α → ℝ) →ₗ[ℝ] (α → ℝ) := _root_.Matrix.toLin' (σ⁻¹.permMatrix ℝ)
  have hf : ∀ q i, f (b (e ⟨q, i⟩)) = a q i • b (e ⟨q, finRotate _ i⟩) := by
    intro q i
    rw [one_smul, Equiv.Perm.sigmaCycleEquiv_finRotate]
    ext x
    simp only [f, b, Pi.basisFun_apply, _root_.Matrix.toLin'_apply,
      _root_.Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.Perm.inv_def, Pi.single_apply]
    by_cases h1 : σ (e ⟨q, i⟩) = x
    · subst h1
      rw [Equiv.symm_apply_apply]
      change (if e ⟨q, i⟩ = e ⟨q, i⟩ then (1 : ℝ) else 0) =
        if σ (e ⟨q, i⟩) = σ (e ⟨q, i⟩) then (1 : ℝ) else 0
      simp only [↓reduceIte]
    · rw [ite_eq_right (fun h ↦ h1 (by rw [← h, σ.apply_symm_apply])),
        ite_eq_right (fun h ↦ h1 h.symm)]
  have hdet1 := PaperLib.Module.Basis.det_of_weightedCycleFamily b e a f hf
  have hdet2 : f.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    rw [LinearMap.det_toLin', _root_.Matrix.det_permutation, Equiv.Perm.sign_inv]
  rw [← hdet2, hdet1]
  exact Finset.prod_congr rfl fun q _ ↦ by simp [a]

/-- The product of `orbitCycleSign` over all orbits of `Γ` equals `Γ.cycleSign`. -/
theorem prod_orbitCycleSign [DecidableEq ι] (Γ : CompositeCycle P) :
    ∏ q ∈ Γ.orbitFinset, Γ.orbitCycleSign q = Γ.cycleSign := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  have hreal : ((∏ q ∈ Γ.orbitFinset, Γ.orbitCycleSign q : SignType) : ℝ) =
      (Γ.cycleSign : ℝ) := by
    rw [← SignType.castHom_apply (α := ℝ), map_prod (SignType.castHom (α := ℝ))]
    simp_rw [SignType.castHom_apply, orbitCycleSign_def, orbitLen_def, SignType.coe_mul,
      SignType.coe_pow, SignType.coe_neg_one, Finset.prod_mul_distrib, orbitFinset_eq_univ]
    have hprod_ent :
        ∏ q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm), (Γ.orbitEntryProdSign q : ℝ) =
          (Γ.entryProdSign : ℝ) := by
      rw [← Γ.prod_orbitEntryProdSign, ← SignType.castHom_apply (α := ℝ),
        map_prod (SignType.castHom (α := ℝ)), orbitFinset_eq_univ]
      rfl
    rw [← signType_cast_perm_sign Γ.perm, hprod_ent, ← coe_cycleSign_real]
  rcases SignType.trichotomy (∏ q ∈ Γ.orbitFinset, Γ.orbitCycleSign q) with h1 | h1 | h1 <;>
    rcases SignType.trichotomy Γ.cycleSign with h2 | h2 | h2 <;>
    simp only [h1, h2, SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one] at hreal <;>
    first | exact h1.trans h2.symm | norm_num at hreal

/-- Number of positive real roots `1` or `0` contributed by orbit `q`. -/
noncomputable def orbitPosRealCount (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : ℕ :=
  if Γ.orbitEntryProdSign q = 1 then 1 else 0

theorem orbitPosRealCount_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitPosRealCount q = if Γ.orbitEntryProdSign q = 1 then 1 else 0 := by rfl

/-- Number of negative real roots `1` or `0` contributed by orbit `q`. -/
noncomputable def orbitNegRealCount (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : ℕ :=
  if Γ.orbitCycleSign q = -1 then 1 else 0

theorem orbitNegRealCount_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitNegRealCount q = if Γ.orbitCycleSign q = -1 then 1 else 0 := by rfl

/-- Total number of real roots contributed by orbit `q`. -/
noncomputable def orbitRealCount (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : ℕ :=
  Γ.orbitPosRealCount q + Γ.orbitNegRealCount q

theorem orbitRealCount_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitRealCount q = Γ.orbitPosRealCount q + Γ.orbitNegRealCount q := by rfl

/-- Number of nonreal complex roots contributed by orbit `q`. -/
noncomputable def orbitNonrealCount (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : ℕ :=
  Γ.orbitLen q - Γ.orbitRealCount q

theorem orbitNonrealCount_def (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitNonrealCount q = Γ.orbitLen q - Γ.orbitRealCount q := by rfl

/-- The real root count of an orbit never exceeds the orbit length. -/
theorem orbitRealCount_le_orbitLen (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitRealCount q ≤ Γ.orbitLen q := by
  have hk := Γ.orbitLen_pos q
  rw [orbitRealCount_def, orbitPosRealCount_def, orbitNegRealCount_def]
  rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
  · have hk' : Γ.orbitLen q = 1 := hk1.symm
    have hcs : Γ.orbitCycleSign q = Γ.orbitEntryProdSign q := by
      rw [orbitCycleSign_def, hk', Nat.sub_self, pow_zero, one_mul]
    rcases Γ.orbitEntryProdSign_eq_one_or_neg_one q with h | h <;> simp [hcs, h, hk']
  · split_ifs <;> omega

/-- Orbit real and nonreal root counts sum to the orbit length. -/
theorem orbitRealCount_add_orbitNonrealCount (Γ : CompositeCycle P)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitRealCount q + Γ.orbitNonrealCount q = Γ.orbitLen q := by
  rw [orbitNonrealCount_def]
  exact Nat.add_sub_of_le (Γ.orbitRealCount_le_orbitLen q)

/-- Every odd-length orbit contributes exactly `1` real root. -/
theorem orbitRealCount_of_odd {Γ : CompositeCycle P}
    {q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)} (hodd : Odd (Γ.orbitLen q)) :
    Γ.orbitRealCount q = 1 := by
  obtain ⟨m, hm⟩ := hodd
  have heven : Even (Γ.orbitLen q - 1) := ⟨m, by omega⟩
  have hcs : Γ.orbitCycleSign q = Γ.orbitEntryProdSign q := by
    rw [orbitCycleSign_def, heven.neg_one_pow, one_mul]
  rw [orbitRealCount_def, orbitPosRealCount_def, orbitNegRealCount_def, hcs]
  rcases Γ.orbitEntryProdSign_eq_one_or_neg_one q with h | h <;> simp [h]

/-- An even-length negative orbit contributes `1` positive real root and `1` negative real root. -/
theorem orbitPosRealCount_of_even_neg {Γ : CompositeCycle P}
    {q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)}
    (heven : Even (Γ.orbitLen q)) (hneg : Γ.orbitCycleSign q = -1) :
    Γ.orbitPosRealCount q = 1 ∧ Γ.orbitNegRealCount q = 1 := by
  have hk := Γ.orbitLen_pos q
  obtain ⟨m, hm⟩ := heven
  have hodd : Odd (Γ.orbitLen q - 1) := ⟨m - 1, by omega⟩
  have hent : Γ.orbitEntryProdSign q = 1 := by
    have hcs := Γ.orbitCycleSign_def q
    rw [hodd.neg_one_pow, hneg] at hcs
    rcases Γ.orbitEntryProdSign_eq_one_or_neg_one q with h | h <;> simp [h] at hcs ⊢
  rw [orbitPosRealCount_def, orbitNegRealCount_def, hent, hneg]
  simp

/-- An even-length positive orbit contributes `0` real roots. -/
theorem orbitRealCount_of_even_pos {Γ : CompositeCycle P}
    {q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)}
    (heven : Even (Γ.orbitLen q)) (hpos : Γ.orbitCycleSign q = 1) :
    Γ.orbitPosRealCount q = 0 ∧ Γ.orbitNegRealCount q = 0 ∧ Γ.orbitRealCount q = 0 := by
  have hk := Γ.orbitLen_pos q
  obtain ⟨m, hm⟩ := heven
  have hodd : Odd (Γ.orbitLen q - 1) := ⟨m - 1, by omega⟩
  have hent : Γ.orbitEntryProdSign q = -1 := by
    have hcs := Γ.orbitCycleSign_def q
    rw [hodd.neg_one_pow, hpos] at hcs
    rcases Γ.orbitEntryProdSign_eq_one_or_neg_one q with h | h <;> simp [h] at hcs ⊢
  rw [orbitRealCount_def, orbitPosRealCount_def, orbitNegRealCount_def, hent, hpos]
  simp

/-- Total positive real root count `R₊(Γ)` of `B_Γ(0)` over all cycles of `Γ`. -/
noncomputable def posRealCount (Γ : CompositeCycle P) : ℕ :=
  ∑ q ∈ Γ.orbitFinset, Γ.orbitPosRealCount q

theorem posRealCount_def (Γ : CompositeCycle P) :
    Γ.posRealCount = ∑ q ∈ Γ.orbitFinset, Γ.orbitPosRealCount q := by rfl

/-- Total negative real root count `R₋(Γ)` of `B_Γ(0)` over all cycles of `Γ`. -/
noncomputable def negRealCount (Γ : CompositeCycle P) : ℕ :=
  ∑ q ∈ Γ.orbitFinset, Γ.orbitNegRealCount q

theorem negRealCount_def (Γ : CompositeCycle P) :
    Γ.negRealCount = ∑ q ∈ Γ.orbitFinset, Γ.orbitNegRealCount q := by rfl

/-- Total nonzero real root count `R₊(Γ) + R₋(Γ)` of `B_Γ(0)`. -/
noncomputable def realCount (Γ : CompositeCycle P) : ℕ :=
  Γ.posRealCount + Γ.negRealCount

theorem realCount_def (Γ : CompositeCycle P) :
    Γ.realCount = Γ.posRealCount + Γ.negRealCount := by rfl

/-- Total real root count equals the sum of orbit-wise real root counts. -/
theorem realCount_eq_sum (Γ : CompositeCycle P) :
    Γ.realCount = ∑ q ∈ Γ.orbitFinset, Γ.orbitRealCount q := by
  rw [realCount_def, posRealCount_def, negRealCount_def, ← Finset.sum_add_distrib]
  rfl

/-- Total nonreal complex root count `C(Γ)` of `B_Γ(0)`. -/
noncomputable def nonrealCount (Γ : CompositeCycle P) : ℕ :=
  Γ.length - Γ.realCount

theorem nonrealCount_def (Γ : CompositeCycle P) :
    Γ.nonrealCount = Γ.length - Γ.realCount := by rfl

/-- Total nonzero real root count is at most `Γ.length`. -/
theorem realCount_le_length (Γ : CompositeCycle P) : Γ.realCount ≤ Γ.length := by
  rw [realCount_eq_sum, ← sum_orbitLen]
  exact Finset.sum_le_sum fun q _ ↦ Γ.orbitRealCount_le_orbitLen q

/-- Total nonzero real and nonreal root counts sum to `Γ.length`. -/
theorem realCount_add_nonrealCount (Γ : CompositeCycle P) :
    Γ.realCount + Γ.nonrealCount = Γ.length := by
  rw [nonrealCount_def]
  exact Nat.add_sub_of_le Γ.realCount_le_length

/-- Total nonreal root count equals the sum of orbit-wise nonreal root counts. -/
theorem nonrealCount_eq_sum (Γ : CompositeCycle P) :
    Γ.nonrealCount = ∑ q ∈ Γ.orbitFinset, Γ.orbitNonrealCount q := by
  have hsum : Γ.realCount + ∑ q ∈ Γ.orbitFinset, Γ.orbitNonrealCount q = Γ.length := by
    rw [realCount_eq_sum, ← Finset.sum_add_distrib, ← sum_orbitLen]
    exact Finset.sum_congr rfl fun q _ ↦ Γ.orbitRealCount_add_orbitNonrealCount q
  have h := Γ.realCount_add_nonrealCount
  omega

@[simp, grind =]
theorem empty_posRealCount (P : SignPattern ι) : (empty P).posRealCount = 0 := by
  have hempty : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (empty P).perm)) :=
    ⟨Quotient.ind fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
  rw [posRealCount_def, Finset.sum_eq_zero]
  intro q; exact (hempty.false q).elim

@[simp, grind =]
theorem empty_negRealCount (P : SignPattern ι) : (empty P).negRealCount = 0 := by
  have hempty : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (empty P).perm)) :=
    ⟨Quotient.ind fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
  rw [negRealCount_def, Finset.sum_eq_zero]
  intro q; exact (hempty.false q).elim

@[simp, grind =]
theorem empty_realCount (P : SignPattern ι) : (empty P).realCount = 0 := by
  rw [realCount_def, empty_posRealCount, empty_negRealCount]

@[simp, grind =]
theorem empty_nonrealCount (P : SignPattern ι) : (empty P).nonrealCount = 0 := by
  rw [nonrealCount_def, empty_length, empty_realCount]

section SimpleOrbit

private lemma subsingleton_quotient_of_isSimple {Γ : CompositeCycle P} (h : Γ.IsSimple) :
    Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun u v ↦
    Quotient.sound (((isSimple_iff Γ).mp h).2 u v)⟩

/-- Sum over `Γ.orbitFinset` collapses to evaluation at any orbit when `Γ.IsSimple`. -/
theorem sum_orbitFinset_of_isSimple {M : Type*} [AddCommMonoid M] {Γ : CompositeCycle P}
    (h : Γ.IsSimple) (f : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → M)
    (q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    ∑ q ∈ Γ.orbitFinset, f q = f q₀ := by
  have _ : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :=
    subsingleton_quotient_of_isSimple h
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  rw [orbitFinset_eq_univ, Fintype.sum_subsingleton _ q₀]

/-- Product over `Γ.orbitFinset` collapses to evaluation at any orbit when `Γ.IsSimple`. -/
theorem prod_orbitFinset_of_isSimple {M : Type*} [CommMonoid M] {Γ : CompositeCycle P}
    (h : Γ.IsSimple) (f : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → M)
    (q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    ∏ q ∈ Γ.orbitFinset, f q = f q₀ := by
  have _ : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :=
    subsingleton_quotient_of_isSimple h
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  rw [orbitFinset_eq_univ, Fintype.prod_subsingleton _ q₀]

/-- For a simple cycle, the unique orbit has length `Γ.length`. -/
theorem orbitLen_of_isSimple {Γ : CompositeCycle P} (h : Γ.IsSimple)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : Γ.orbitLen q = Γ.length := by
  rw [← sum_orbitFinset_of_isSimple h Γ.orbitLen q, Γ.sum_orbitLen]

/-- For a simple cycle, the unique orbit entry-product sign equals `Γ.entryProdSign`. -/
theorem orbitEntryProdSign_of_isSimple {Γ : CompositeCycle P} (h : Γ.IsSimple)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    Γ.orbitEntryProdSign q = Γ.entryProdSign := by
  rw [← prod_orbitFinset_of_isSimple h Γ.orbitEntryProdSign q, Γ.prod_orbitEntryProdSign]

/-- For a simple cycle, the unique orbit cycle sign equals `Γ.cycleSign`. -/
theorem orbitCycleSign_of_isSimple [DecidableEq ι] {Γ : CompositeCycle P} (h : Γ.IsSimple)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) : Γ.orbitCycleSign q = Γ.cycleSign := by
  rw [orbitCycleSign_def, orbitLen_of_isSimple h q, orbitEntryProdSign_of_isSimple h q,
    ← cycleSign_of_isSimple h]

/-- Positive real root count of a simple cycle. -/
theorem posRealCount_of_isSimple {Γ : CompositeCycle P} (h : Γ.IsSimple) :
    Γ.posRealCount = if Γ.entryProdSign = 1 then 1 else 0 := by
  obtain ⟨v₀, hv₀⟩ := h.1
  let q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) := ⟦⟨v₀, hv₀⟩⟧
  rw [posRealCount_def, sum_orbitFinset_of_isSimple h Γ.orbitPosRealCount q₀, orbitPosRealCount_def,
    orbitEntryProdSign_of_isSimple h q₀]

/-- Negative real root count of a simple cycle. -/
theorem negRealCount_of_isSimple [DecidableEq ι] {Γ : CompositeCycle P} (h : Γ.IsSimple) :
    Γ.negRealCount = if Γ.cycleSign = -1 then 1 else 0 := by
  obtain ⟨v₀, hv₀⟩ := h.1
  let q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) := ⟦⟨v₀, hv₀⟩⟧
  rw [negRealCount_def, sum_orbitFinset_of_isSimple h Γ.orbitNegRealCount q₀, orbitNegRealCount_def,
    orbitCycleSign_of_isSimple h q₀]

/-- A simple cycle of odd length contributes `1` real root. -/
theorem realCount_of_isSimple_odd {Γ : CompositeCycle P} (h : Γ.IsSimple) (hodd : Odd Γ.length) :
    Γ.realCount = 1 := by
  obtain ⟨v₀, hv₀⟩ := h.1
  let q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) := ⟦⟨v₀, hv₀⟩⟧
  rw [realCount_eq_sum, sum_orbitFinset_of_isSimple h Γ.orbitRealCount q₀]
  exact Γ.orbitRealCount_of_odd (Γ.orbitLen_of_isSimple h q₀ ▸ hodd)

/-- A negative simple cycle of even length contributes `1` positive and `1` negative real root. -/
theorem realCount_of_isSimple_even_neg [DecidableEq ι] {Γ : CompositeCycle P} (h : Γ.IsSimple)
    (heven : Even Γ.length) (hneg : Γ.cycleSign = -1) :
    Γ.posRealCount = 1 ∧ Γ.negRealCount = 1 ∧ Γ.realCount = 2 := by
  obtain ⟨v₀, hv₀⟩ := h.1
  let q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) := ⟦⟨v₀, hv₀⟩⟧
  have hlen : Even (Γ.orbitLen q₀) := (Γ.orbitLen_of_isSimple h q₀).symm ▸ heven
  have hcs : Γ.orbitCycleSign q₀ = -1 := (Γ.orbitCycleSign_of_isSimple h q₀).trans hneg
  obtain ⟨hp, hn⟩ := Γ.orbitPosRealCount_of_even_neg hlen hcs
  have hp' : Γ.posRealCount = 1 := by
    rw [posRealCount_def, sum_orbitFinset_of_isSimple h Γ.orbitPosRealCount q₀, hp]
  have hn' : Γ.negRealCount = 1 := by
    rw [negRealCount_def, sum_orbitFinset_of_isSimple h Γ.orbitNegRealCount q₀, hn]
  exact ⟨hp', hn', by rw [realCount_def, hp', hn']⟩

/-- A positive simple cycle of even length contributes `0` real roots and `Γ.length` nonreal roots.
-/
theorem realCount_of_isSimple_even_pos [DecidableEq ι] {Γ : CompositeCycle P} (h : Γ.IsSimple)
    (heven : Even Γ.length) (hpos : Γ.cycleSign = 1) :
    Γ.posRealCount = 0 ∧ Γ.negRealCount = 0 ∧ Γ.realCount = 0 ∧ Γ.nonrealCount = Γ.length := by
  obtain ⟨v₀, hv₀⟩ := h.1
  let q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) := ⟦⟨v₀, hv₀⟩⟧
  have hlen : Even (Γ.orbitLen q₀) := (Γ.orbitLen_of_isSimple h q₀).symm ▸ heven
  have hcs : Γ.orbitCycleSign q₀ = 1 := (Γ.orbitCycleSign_of_isSimple h q₀).trans hpos
  obtain ⟨hp, hn, _⟩ := Γ.orbitRealCount_of_even_pos hlen hcs
  have hp' : Γ.posRealCount = 0 := by
    rw [posRealCount_def, sum_orbitFinset_of_isSimple h Γ.orbitPosRealCount q₀, hp]
  have hn' : Γ.negRealCount = 0 := by
    rw [negRealCount_def, sum_orbitFinset_of_isSimple h Γ.orbitNegRealCount q₀, hn]
  have hr' : Γ.realCount = 0 := by rw [realCount_def, hp', hn']
  exact ⟨hp', hn', hr', by rw [nonrealCount_def, hr', Nat.sub_zero]⟩

/-- Every simple cycle contributes at most `2` nonzero real roots. -/
theorem realCount_le_two_of_isSimple {Γ : CompositeCycle P} : Γ.IsSimple → Γ.realCount ≤ 2 := by
  classical
  intro h
  rw [realCount_def, posRealCount_of_isSimple h, negRealCount_of_isSimple h]
  split_ifs <;> omega

end SimpleOrbit

section DisjUnionAndSubmatrix

private lemma pow_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (m : ℕ) (x : α) :
    ((e.permCongr σ) ^ m) (e x) = e ((σ ^ m) x) := by
  change (e.permCongrHom σ ^ m) (e x) = _
  rw [← map_pow (Equiv.permCongrHom e) σ m]
  change (e.permCongr (σ ^ m)) (e x) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

private lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α)
    (x y : α) : (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y :=
  Equiv.Perm.sameCycle_permCongr σ e

private lemma minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod (e.permCongr σ) (e x) = Function.minimalPeriod σ x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  rw [pow_permCongr, e.injective.eq_iff]

private def disjUnionSupportEquiv [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    ↥Γ₁.support ⊕ ↥Γ₂.support ≃ ↥(Γ₁.disjUnion Γ₂ hdisj).support where
  toFun
    | .inl x => ⟨x.1, by rw [disjUnion_support]; exact Finset.mem_disjUnion.mpr (Or.inl x.2)⟩
    | .inr y => ⟨y.1, by rw [disjUnion_support]; exact Finset.mem_disjUnion.mpr (Or.inr y.2)⟩
  invFun z :=
    if hz : z.1 ∈ Γ₁.support then .inl ⟨z.1, hz⟩
    else .inr
      ⟨z.1, (Finset.mem_disjUnion.mp (by rw [← disjUnion_support]; exact z.2)).resolve_left hz⟩
  left_inv
    | .inl x => by simp [x.2]
    | .inr y => by simp [Finset.disjoint_right.mp hdisj y.2]
  right_inv z := Subtype.ext (by
    dsimp
    split_ifs <;> rfl)

private lemma disjUnion_perm_conj [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).perm =
      (disjUnionSupportEquiv Γ₁ Γ₂ hdisj).permCongr (Equiv.Perm.sumCongr Γ₁.perm Γ₂.perm) := by
  ext ⟨v, hv⟩
  rw [Equiv.permCongr_apply]
  have hv' : v ∈ Γ₁.support.disjUnion Γ₂.support hdisj := by
    rw [← disjUnion_support]; exact hv
  rcases Finset.mem_disjUnion.mp hv' with hv1 | hv2
  · have hsym : (disjUnionSupportEquiv Γ₁ Γ₂ hdisj).symm ⟨v, hv⟩ = .inl ⟨v, hv1⟩ := by
      change dite _ _ _ = _
      split_ifs with h
      · rfl
      · exact (h hv1).elim
    rw [disjUnion_perm_val_left Γ₁ Γ₂ hdisj hv hv1, hsym, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    rfl
  · have hsym : (disjUnionSupportEquiv Γ₁ Γ₂ hdisj).symm ⟨v, hv⟩ = .inr ⟨v, hv2⟩ := by
      change dite _ _ _ = _
      rw [dite_eq_right (fun h ↦ (Finset.disjoint_right.mp hdisj hv2 h).elim)]
    rw [disjUnion_perm_val_right Γ₁ Γ₂ hdisj hv hv2, hsym, Equiv.Perm.sumCongr_apply, Sum.map_inr]
    rfl

private def disjUnionQuotientEquiv [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    Quotient (Equiv.Perm.SameCycle.setoid Γ₁.perm) ⊕
        Quotient (Equiv.Perm.SameCycle.setoid Γ₂.perm) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (Γ₁.disjUnion Γ₂ hdisj).perm) :=
  (Equiv.Perm.sameCycleQuotientSumCongrEquiv Γ₁.perm Γ₂.perm).symm.trans <|
    Equiv.sameCycleQuotientCongr (disjUnionSupportEquiv Γ₁ Γ₂ hdisj)
      (disjUnion_perm_conj Γ₁ Γ₂ hdisj)

private lemma disjUnionQuotientEquiv_inl_mk [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) (v : ↥Γ₁.support) :
    disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inl ⟦v⟧) =
      ⟦disjUnionSupportEquiv Γ₁ Γ₂ hdisj (.inl v)⟧ := by
  rw [disjUnionQuotientEquiv, Equiv.trans_apply,
    Equiv.Perm.sameCycleQuotientSumCongrEquiv_symm_inl_mk, Equiv.sameCycleQuotientCongr_mk]

private lemma disjUnionQuotientEquiv_inr_mk [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) (v : ↥Γ₂.support) :
    disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inr ⟦v⟧) =
      ⟦disjUnionSupportEquiv Γ₁ Γ₂ hdisj (.inr v)⟧ := by
  rw [disjUnionQuotientEquiv, Equiv.trans_apply,
    Equiv.Perm.sameCycleQuotientSumCongrEquiv_symm_inr_mk, Equiv.sameCycleQuotientCongr_mk]

private lemma orbitLen_disjUnion_inl [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ₁.perm)) :
    (Γ₁.disjUnion Γ₂ hdisj).orbitLen (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inl q)) =
      Γ₁.orbitLen q := by
  induction q using Quotient.ind with
  | _ v =>
    let e := disjUnionSupportEquiv Γ₁ Γ₂ hdisj
    have hconj := disjUnion_perm_conj Γ₁ Γ₂ hdisj
    rw [disjUnionQuotientEquiv_inl_mk, orbitLen_mk, orbitLen_mk,
      show Function.minimalPeriod (Γ₁.disjUnion Γ₂ hdisj).perm (e (.inl v)) =
        Function.minimalPeriod (e.permCongr (Equiv.Perm.sumCongr Γ₁.perm Γ₂.perm)) (e (.inl v)) by
          rw [hconj],
      minimalPeriod_permCongr, Equiv.Perm.minimalPeriod_sumCongr_inl]

private lemma orbitLen_disjUnion_inr [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ₂.perm)) :
    (Γ₁.disjUnion Γ₂ hdisj).orbitLen (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inr q)) =
      Γ₂.orbitLen q := by
  induction q using Quotient.ind with
  | _ v =>
    let e := disjUnionSupportEquiv Γ₁ Γ₂ hdisj
    have hconj := disjUnion_perm_conj Γ₁ Γ₂ hdisj
    rw [disjUnionQuotientEquiv_inr_mk, orbitLen_mk, orbitLen_mk,
      show Function.minimalPeriod (Γ₁.disjUnion Γ₂ hdisj).perm (e (.inr v)) =
        Function.minimalPeriod (e.permCongr (Equiv.Perm.sumCongr Γ₁.perm Γ₂.perm)) (e (.inr v)) by
          rw [hconj],
      minimalPeriod_permCongr, Equiv.Perm.minimalPeriod_sumCongr_inr]

private lemma orbitEntryProdSign_disjUnion_inl [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ₁.perm)) :
    (Γ₁.disjUnion Γ₂ hdisj).orbitEntryProdSign (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inl q)) =
      Γ₁.orbitEntryProdSign q := by
  induction q using Quotient.ind with
  | _ v =>
    let e := disjUnionSupportEquiv Γ₁ Γ₂ hdisj
    have hconj := disjUnion_perm_conj Γ₁ Γ₂ hdisj
    have hmk : disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inl ⟦v⟧) = ⟦e (.inl v)⟧ :=
      disjUnionQuotientEquiv_inl_mk Γ₁ Γ₂ hdisj v
    rw [orbitEntryProdSign_def, hmk, PaperLib.Equiv.Perm.quotientMonodromy_mk,
      Equiv.Perm.monodromy_def, Equiv.Perm.cycleCoeff_def, ← orbitLen_mk _ (e (.inl v)), ← hmk,
      orbitLen_disjUnion_inl, orbitLen_mk, orbitEntryProdSign_def,
      PaperLib.Equiv.Perm.quotientMonodromy_mk, Equiv.Perm.monodromy_def,
      Equiv.Perm.cycleCoeff_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpow : ∀ m, ((Γ₁.disjUnion Γ₂ hdisj).perm ^ m) (e (.inl v)) = e (.inl ((Γ₁.perm ^ m) v)) :=
      fun m ↦ by
        rw [hconj, pow_permCongr, Equiv.Perm.sumCongr_pow, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    have hstep : ∀ x, (Γ₁.disjUnion Γ₂ hdisj).perm (e (.inl x)) = e (.inl (Γ₁.perm x)) :=
      fun x ↦ by rw [hconj, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
    have he_val : ∀ x : ↥Γ₁.support, (e (.inl x)).1 = x.1 := fun x ↦ rfl
    rw [hpow k, hstep, he_val, he_val]

private lemma orbitEntryProdSign_disjUnion_inr [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ₂.perm)) :
    (Γ₁.disjUnion Γ₂ hdisj).orbitEntryProdSign (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inr q)) =
      Γ₂.orbitEntryProdSign q := by
  induction q using Quotient.ind with
  | _ v =>
    let e := disjUnionSupportEquiv Γ₁ Γ₂ hdisj
    have hconj := disjUnion_perm_conj Γ₁ Γ₂ hdisj
    have hmk : disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inr ⟦v⟧) = ⟦e (.inr v)⟧ :=
      disjUnionQuotientEquiv_inr_mk Γ₁ Γ₂ hdisj v
    rw [orbitEntryProdSign_def, hmk, PaperLib.Equiv.Perm.quotientMonodromy_mk,
      Equiv.Perm.monodromy_def, Equiv.Perm.cycleCoeff_def, ← orbitLen_mk _ (e (.inr v)), ← hmk,
      orbitLen_disjUnion_inr, orbitLen_mk, orbitEntryProdSign_def,
      PaperLib.Equiv.Perm.quotientMonodromy_mk, Equiv.Perm.monodromy_def,
      Equiv.Perm.cycleCoeff_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpow : ∀ m, ((Γ₁.disjUnion Γ₂ hdisj).perm ^ m) (e (.inr v)) = e (.inr ((Γ₂.perm ^ m) v)) :=
      fun m ↦ by
        rw [hconj, pow_permCongr, Equiv.Perm.sumCongr_pow, Equiv.Perm.sumCongr_apply, Sum.map_inr]
    have hstep : ∀ x, (Γ₁.disjUnion Γ₂ hdisj).perm (e (.inr x)) = e (.inr (Γ₂.perm x)) :=
      fun x ↦ by rw [hconj, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
    have he_val : ∀ y : ↥Γ₂.support, (e (.inr y)).1 = y.1 := fun y ↦ rfl
    rw [hpow k, hstep, he_val, he_val]

private lemma sum_orbitFinset_disjUnion {M : Type*} [AddCommMonoid M] [DecidableEq ι]
    (Γ₁ Γ₂ : CompositeCycle P) (hdisj : Disjoint Γ₁.support Γ₂.support)
    (f : Quotient (Equiv.Perm.SameCycle.setoid (Γ₁.disjUnion Γ₂ hdisj).perm) → M) :
    ∑ q ∈ (Γ₁.disjUnion Γ₂ hdisj).orbitFinset, f q =
      (∑ q ∈ Γ₁.orbitFinset, f (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inl q))) +
        ∑ q ∈ Γ₂.orbitFinset, f (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj (.inr q)) := by
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ₁.perm)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ₂.perm)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (Γ₁.disjUnion Γ₂ hdisj).perm)) :=
    Fintype.ofFinite _
  rw [orbitFinset_eq_univ, orbitFinset_eq_univ, orbitFinset_eq_univ,
    ← (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj).sum_comp, Fintype.sum_sum_type]

/-- Sum of `Γ₁.disjUnion Γ₂ hdisj` positive real root counts equals the sum of the parts. -/
@[simp, grind =]
theorem posRealCount_disjUnion [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).posRealCount = Γ₁.posRealCount + Γ₂.posRealCount := by
  rw [posRealCount_def, sum_orbitFinset_disjUnion, posRealCount_def, posRealCount_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ ?_) (Finset.sum_congr rfl fun q _ ↦ ?_)
  · rw [orbitPosRealCount_def, orbitPosRealCount_def, orbitEntryProdSign_disjUnion_inl]
  · rw [orbitPosRealCount_def, orbitPosRealCount_def, orbitEntryProdSign_disjUnion_inr]

/-- Sum of `Γ₁.disjUnion Γ₂ hdisj` negative real root counts equals the sum of the parts. -/
@[simp, grind =]
theorem negRealCount_disjUnion [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).negRealCount = Γ₁.negRealCount + Γ₂.negRealCount := by
  rw [negRealCount_def, sum_orbitFinset_disjUnion, negRealCount_def, negRealCount_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ ?_) (Finset.sum_congr rfl fun q _ ↦ ?_)
  · rw [orbitNegRealCount_def, orbitNegRealCount_def, orbitCycleSign_def, orbitCycleSign_def,
      orbitLen_disjUnion_inl, orbitEntryProdSign_disjUnion_inl]
  · rw [orbitNegRealCount_def, orbitNegRealCount_def, orbitCycleSign_def, orbitCycleSign_def,
      orbitLen_disjUnion_inr, orbitEntryProdSign_disjUnion_inr]

@[simp, grind =]
theorem realCount_disjUnion [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).realCount = Γ₁.realCount + Γ₂.realCount := by
  rw [realCount_def, posRealCount_disjUnion, negRealCount_disjUnion, realCount_def, realCount_def]
  omega

@[simp, grind =]
theorem nonrealCount_disjUnion [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).nonrealCount = Γ₁.nonrealCount + Γ₂.nonrealCount := by
  have h1 := Γ₁.realCount_add_nonrealCount
  have h2 := Γ₂.realCount_add_nonrealCount
  have h3 := (Γ₁.disjUnion Γ₂ hdisj).realCount_add_nonrealCount
  rw [disjUnion_length, realCount_disjUnion] at h3
  omega

private noncomputable def ofSubmatrixSupportEquiv {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) :
    ↥Γ.support ≃ ↥(ofSubmatrix e Γ).support where
  toFun u := ⟨e u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v :=
    ⟨((Γ.support.equivMap e).symm ⟨v.1, v.2⟩).1, ((Γ.support.equivMap e).symm ⟨v.1, v.2⟩).2⟩
  left_inv u := Subtype.ext (by
    have h : (Γ.support.equivMap e).symm ⟨e u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ = u :=
      (Γ.support.equivMap e).symm_apply_eq.mpr rfl
    exact congrArg Subtype.val h)
  right_inv v := Subtype.ext (by
    exact congrArg Subtype.val ((Γ.support.equivMap e).apply_symm_apply ⟨v.1, v.2⟩))

private lemma ofSubmatrix_perm_eq {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).perm = (ofSubmatrixSupportEquiv e Γ).permCongr Γ.perm := by
  ext ⟨v, hv⟩
  change (((Γ.support.equivMap e).permCongr Γ.perm) ⟨v, hv⟩).1 =
    ((ofSubmatrixSupportEquiv e Γ).permCongr Γ.perm ⟨v, hv⟩).1
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply]
  rfl

private noncomputable def ofSubmatrixQuotientEquiv {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) :
    Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (ofSubmatrix e Γ).perm) :=
  Equiv.sameCycleQuotientCongr (ofSubmatrixSupportEquiv e Γ) (ofSubmatrix_perm_eq e Γ)

private lemma orbitLen_ofSubmatrix {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e))
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    (ofSubmatrix e Γ).orbitLen (ofSubmatrixQuotientEquiv e Γ q) = Γ.orbitLen q := by
  classical
  induction q using Quotient.ind with
  | _ v =>
    let φ := ofSubmatrixSupportEquiv e Γ
    have hmk : ofSubmatrixQuotientEquiv e Γ ⟦v⟧ = ⟦φ v⟧ :=
      Equiv.sameCycleQuotientCongr_mk (ofSubmatrixSupportEquiv e Γ) (ofSubmatrix_perm_eq e Γ) v
    rw [hmk, orbitLen_mk, orbitLen_mk, ofSubmatrix_perm_eq e Γ]
    exact minimalPeriod_permCongr φ Γ.perm v

private lemma orbitEntryProdSign_ofSubmatrix {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e))
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    (ofSubmatrix e Γ).orbitEntryProdSign (ofSubmatrixQuotientEquiv e Γ q) =
      Γ.orbitEntryProdSign q := by
  classical
  induction q using Quotient.ind with
  | _ v =>
    let φ := ofSubmatrixSupportEquiv e Γ
    have hconj := ofSubmatrix_perm_eq e Γ
    have hmk : ofSubmatrixQuotientEquiv e Γ ⟦v⟧ = ⟦φ v⟧ :=
      Equiv.sameCycleQuotientCongr_mk (ofSubmatrixSupportEquiv e Γ) hconj v
    rw [orbitEntryProdSign_def, hmk, PaperLib.Equiv.Perm.quotientMonodromy_mk,
      Equiv.Perm.monodromy_def, Equiv.Perm.cycleCoeff_def, ← orbitLen_mk _ (φ v), ← hmk,
      orbitLen_ofSubmatrix, orbitLen_mk, orbitEntryProdSign_def,
      PaperLib.Equiv.Perm.quotientMonodromy_mk, Equiv.Perm.monodromy_def,
      Equiv.Perm.cycleCoeff_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpow : ∀ m, ((ofSubmatrix e Γ).perm ^ m) (φ v) = φ ((Γ.perm ^ m) v) := fun m ↦ by
      rw [hconj, pow_permCongr]
    have hstep : ∀ x, (ofSubmatrix e Γ).perm (φ x) = φ (Γ.perm x) := fun x ↦ by
      rw [hconj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [hpow k, hstep]
    rfl

private lemma sum_orbitFinset_ofSubmatrix {M κ : Type*} [AddCommMonoid M] (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e))
    (f : Quotient (Equiv.Perm.SameCycle.setoid (ofSubmatrix e Γ).perm) → M) :
    ∑ q ∈ (ofSubmatrix e Γ).orbitFinset, f q =
      ∑ q ∈ Γ.orbitFinset, f (ofSubmatrixQuotientEquiv e Γ q) := by
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (ofSubmatrix e Γ).perm)) :=
    Fintype.ofFinite _
  rw [orbitFinset_eq_univ, orbitFinset_eq_univ, ← (ofSubmatrixQuotientEquiv e Γ).sum_comp]

@[simp, grind =]
theorem posRealCount_ofSubmatrix {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).posRealCount = Γ.posRealCount := by
  rw [posRealCount_def, sum_orbitFinset_ofSubmatrix, posRealCount_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [orbitPosRealCount_def, orbitPosRealCount_def, orbitEntryProdSign_ofSubmatrix]

@[simp, grind =]
theorem negRealCount_ofSubmatrix {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).negRealCount = Γ.negRealCount := by
  rw [negRealCount_def, sum_orbitFinset_ofSubmatrix, negRealCount_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [orbitNegRealCount_def, orbitNegRealCount_def, orbitCycleSign_def, orbitCycleSign_def,
    orbitLen_ofSubmatrix, orbitEntryProdSign_ofSubmatrix]

@[simp, grind =]
theorem realCount_ofSubmatrix {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).realCount = Γ.realCount := by
  rw [realCount_def, posRealCount_ofSubmatrix, negRealCount_ofSubmatrix, realCount_def]

@[simp, grind =]
theorem nonrealCount_ofSubmatrix {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).nonrealCount = Γ.nonrealCount := by
  rw [nonrealCount_def, ofSubmatrix_length, realCount_ofSubmatrix, nonrealCount_def]

end DisjUnionAndSubmatrix

section TwoCycleCover

/-- Predicate stating that every orbit of `Γ` is a `2`-cycle. -/
def IsTwoCycleCover (Γ : CompositeCycle P) : Prop :=
  ∀ q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm), Γ.orbitLen q = 2

theorem isTwoCycleCover_def (Γ : CompositeCycle P) :
    Γ.IsTwoCycleCover ↔
      ∀ q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm), Γ.orbitLen q = 2 := by rfl

/-- Number of negative `2`-cycle orbits in `Γ`. -/
noncomputable def negTwoCycleCount (Γ : CompositeCycle P) : ℕ :=
  (Γ.orbitFinset.filter fun q ↦ Γ.orbitLen q = 2 ∧ Γ.orbitCycleSign q = -1).card

theorem negTwoCycleCount_def (Γ : CompositeCycle P) :
    Γ.negTwoCycleCount =
      (Γ.orbitFinset.filter fun q ↦ Γ.orbitLen q = 2 ∧ Γ.orbitCycleSign q = -1).card := by rfl

/-- Number of positive `2`-cycle orbits in `Γ`. -/
noncomputable def posTwoCycleCount (Γ : CompositeCycle P) : ℕ :=
  (Γ.orbitFinset.filter fun q ↦ Γ.orbitLen q = 2 ∧ Γ.orbitCycleSign q = 1).card

theorem posTwoCycleCount_def (Γ : CompositeCycle P) :
    Γ.posTwoCycleCount =
      (Γ.orbitFinset.filter fun q ↦ Γ.orbitLen q = 2 ∧ Γ.orbitCycleSign q = 1).card := by rfl

/-- The empty composite cycle vacuously covers only `2`-cycles. -/
theorem isTwoCycleCover_empty (P : SignPattern ι) : (empty P).IsTwoCycleCover :=
  Quotient.ind fun v ↦ (Finset.notMem_empty v.1 v.2).elim

/-- A single `2`-cycle is a `2`-cycle cover. -/
theorem isTwoCycleCover_twoCycle [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0)
    (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).IsTwoCycleCover := fun q ↦ by
  rw [orbitLen_of_isSimple (twoCycle_isSimple huv hpuv hpvu), twoCycle_length huv hpuv hpvu]

/-- Disjoint union of two `2`-cycle covers is a `2`-cycle cover. -/
theorem isTwoCycleCover_disjUnion [DecidableEq ι] {Γ₁ Γ₂ : CompositeCycle P}
    (hdisj : Disjoint Γ₁.support Γ₂.support) (h₁ : Γ₁.IsTwoCycleCover)
    (h₂ : Γ₂.IsTwoCycleCover) : (Γ₁.disjUnion Γ₂ hdisj).IsTwoCycleCover := fun q ↦ by
  obtain ⟨q' | q', rfl⟩ := (disjUnionQuotientEquiv Γ₁ Γ₂ hdisj).surjective q
  · rw [orbitLen_disjUnion_inl]; exact h₁ q'
  · rw [orbitLen_disjUnion_inr]; exact h₂ q'

/-- Principal-submatrix lift of a `2`-cycle cover is a `2`-cycle cover. -/
theorem isTwoCycleCover_ofSubmatrix {κ : Type*} (e : κ ↪ ι)
    {Γ : CompositeCycle (P.submatrix e e)} (h : Γ.IsTwoCycleCover) :
    (ofSubmatrix e Γ).IsTwoCycleCover := fun q ↦ by
  obtain ⟨q', rfl⟩ := (ofSubmatrixQuotientEquiv e Γ).surjective q
  rw [orbitLen_ofSubmatrix]; exact h q'

/-- A single negative `2`-cycle has `negTwoCycleCount = 1`. -/
theorem negTwoCycleCount_of_isNeg2Cycle [DecidableEq ι] {Γ : CompositeCycle P}
    (h : Γ.IsNeg2Cycle) : Γ.negTwoCycleCount = 1 := by
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  have _ : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :=
    subsingleton_quotient_of_isSimple h.1
  obtain ⟨v₀, hv₀⟩ := h.1.1
  let q₀ : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) := ⟦⟨v₀, hv₀⟩⟧
  let _ : Unique (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := uniqueOfSubsingleton q₀
  have hlen : Γ.orbitLen q₀ = 2 := (Γ.orbitLen_of_isSimple h.1 q₀).trans h.2.1
  have hcs : Γ.orbitCycleSign q₀ = -1 := (Γ.orbitCycleSign_of_isSimple h.1 q₀).trans h.2.2
  rw [negTwoCycleCount, orbitFinset_eq_univ,
    Finset.filter_true_of_mem fun q _ ↦ by
      rw [Subsingleton.elim q q₀]; exact ⟨hlen, hcs⟩,
    Finset.card_univ, Fintype.card_unique]

/-- For a `2`-cycle cover, `realCount` equals `2 * negTwoCycleCount`. -/
theorem realCount_of_isTwoCycleCover {Γ : CompositeCycle P} (h : Γ.IsTwoCycleCover) :
    Γ.realCount = 2 * Γ.negTwoCycleCount := by
  classical
  rw [realCount_eq_sum, negTwoCycleCount, Finset.card_eq_sum_ones, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hl : Γ.orbitLen q = 2 := h q
  rcases Γ.orbitCycleSign_eq_one_or_neg_one q with hcs | hcs
  · obtain ⟨_, _, hr⟩ := Γ.orbitRealCount_of_even_pos (hl ▸ by decide) hcs
    simp [hl, hcs, hr]
  · obtain ⟨hp, hn⟩ := Γ.orbitPosRealCount_of_even_neg (hl ▸ by decide) hcs
    simp [hl, hcs, orbitRealCount_def, hp, hn]

/-- For a `2`-cycle cover, `nonrealCount` equals `2 * posTwoCycleCount`. -/
theorem nonrealCount_of_isTwoCycleCover {Γ : CompositeCycle P} (h : Γ.IsTwoCycleCover) :
    Γ.nonrealCount = 2 * Γ.posTwoCycleCount := by
  classical
  rw [nonrealCount_eq_sum, posTwoCycleCount, Finset.card_eq_sum_ones, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hl : Γ.orbitLen q = 2 := h q
  rcases Γ.orbitCycleSign_eq_one_or_neg_one q with hcs | hcs
  · obtain ⟨_, _, hr⟩ := Γ.orbitRealCount_of_even_pos (hl ▸ by decide) hcs
    simp [hl, hcs, orbitNonrealCount_def, hr]
  · obtain ⟨hp, hn⟩ := Γ.orbitPosRealCount_of_even_neg (hl ▸ by decide) hcs
    simp [hl, hcs, orbitNonrealCount_def, orbitRealCount_def, hp, hn]

/-- A cover consisting solely of negative `2`-cycles has `realCount = Γ.length`. -/
theorem realCount_of_isTwoCycleCover_neg {Γ : CompositeCycle P}
    (h : ∀ q, Γ.orbitLen q = 2 ∧ Γ.orbitCycleSign q = -1) : Γ.realCount = Γ.length := by
  have h1 := realCount_of_isTwoCycleCover fun q ↦ (h q).1
  have h2 := nonrealCount_of_isTwoCycleCover fun q ↦ (h q).1
  have h0 : Γ.posTwoCycleCount = 0 := by
    rw [posTwoCycleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have := (h q).2
    rw [hq.2] at this
    exact absurd this (by decide)
  rw [h0, mul_zero] at h2
  have hsum := Γ.realCount_add_nonrealCount
  omega

/-- A cover consisting solely of positive `2`-cycles has `nonrealCount = Γ.length`. -/
theorem nonrealCount_of_isTwoCycleCover_pos {Γ : CompositeCycle P}
    (h : ∀ q, Γ.orbitLen q = 2 ∧ Γ.orbitCycleSign q = 1) : Γ.nonrealCount = Γ.length := by
  have h1 := realCount_of_isTwoCycleCover fun q ↦ (h q).1
  have h0 : Γ.negTwoCycleCount = 0 := by
    rw [negTwoCycleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have := (h q).2
    rw [hq.2] at this
    exact absurd this (by decide)
  rw [h0, mul_zero] at h1
  have hsum := Γ.realCount_add_nonrealCount
  omega

/-- Negative `2`-cycle count is additive under disjoint union of `2`-cycle covers. -/
theorem negTwoCycleCount_disjUnion [DecidableEq ι] {Γ₁ Γ₂ : CompositeCycle P}
    (hdisj : Disjoint Γ₁.support Γ₂.support) (h₁ : Γ₁.IsTwoCycleCover)
    (h₂ : Γ₂.IsTwoCycleCover) :
    (Γ₁.disjUnion Γ₂ hdisj).negTwoCycleCount = Γ₁.negTwoCycleCount + Γ₂.negTwoCycleCount := by
  have h1 := realCount_of_isTwoCycleCover h₁
  have h2 := realCount_of_isTwoCycleCover h₂
  have h3 := realCount_of_isTwoCycleCover (isTwoCycleCover_disjUnion hdisj h₁ h₂)
  rw [realCount_disjUnion] at h3
  omega

/-- Positive `2`-cycle count is additive under disjoint union of `2`-cycle covers. -/
theorem posTwoCycleCount_disjUnion [DecidableEq ι] {Γ₁ Γ₂ : CompositeCycle P}
    (hdisj : Disjoint Γ₁.support Γ₂.support) (h₁ : Γ₁.IsTwoCycleCover)
    (h₂ : Γ₂.IsTwoCycleCover) :
    (Γ₁.disjUnion Γ₂ hdisj).posTwoCycleCount = Γ₁.posTwoCycleCount + Γ₂.posTwoCycleCount := by
  have h1 := nonrealCount_of_isTwoCycleCover h₁
  have h2 := nonrealCount_of_isTwoCycleCover h₂
  have h3 := nonrealCount_of_isTwoCycleCover (isTwoCycleCover_disjUnion hdisj h₁ h₂)
  rw [nonrealCount_disjUnion] at h3
  omega

private lemma sum_mod_two_eq_card_mod_two_of_odd {α : Type*} (s : Finset α)
    (f : α → ℕ) (hodd : ∀ x ∈ s, Odd (f x)) : (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have haodd := hodd a (Finset.mem_insert_self a s)
    have ih' := ih fun x hx ↦ hodd x (Finset.mem_insert_of_mem hx)
    obtain ⟨k, hk⟩ := haodd
    omega

/-- A composite cycle of even length has an even number of odd-length orbits. -/
theorem even_card_oddCycles_of_even_length {Γ : CompositeCycle P} (heven : Even Γ.length) :
    Even (Γ.orbitFinset.filter fun q ↦ Odd (Γ.orbitLen q)).card := by
  classical
  have hsum := Γ.sum_orbitLen
  rw [← Finset.sum_filter_add_sum_filter_not Γ.orbitFinset (fun q ↦ Odd (Γ.orbitLen q))] at hsum
  have heven2 : Even (∑ q ∈ Γ.orbitFinset.filter (fun q ↦ ¬ Odd (Γ.orbitLen q)),
      Γ.orbitLen q) :=
    Finset.even_sum _ fun q hq ↦ Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hq).2
  have heven1 : Even (∑ q ∈ Γ.orbitFinset.filter (fun q ↦ Odd (Γ.orbitLen q)),
      Γ.orbitLen q) :=
    (Nat.even_add.mp (hsum ▸ heven)).mpr heven2
  have hmod := sum_mod_two_eq_card_mod_two_of_odd
    (Γ.orbitFinset.filter fun q ↦ Odd (Γ.orbitLen q)) Γ.orbitLen
    fun q hq ↦ (Finset.mem_filter.mp hq).2
  rw [Nat.even_iff] at heven1 ⊢
  omega

end TwoCycleCover

end Orbits

end CompositeCycle

end SignPattern

end PaperLib.Matrix
