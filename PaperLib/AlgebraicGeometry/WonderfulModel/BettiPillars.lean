module

public import PaperLib.AlgebraicGeometry.WonderfulModel.DescentRecurrence
public import PaperLib.AlgebraicGeometry.WonderfulModel.IteratedBlowup
public import PaperLib.AlgebraicGeometry.WonderfulModel.MonomialBasis
public import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.FieldEquiv

import PaperLib.AlgebraicGeometry.WonderfulModel.StepBetti
import PaperLib.AlgebraicGeometry.WonderfulModel.TowerComparison
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

/-!
# Betti-Number Pillars, Corollaries, Base Cases, and Sharpness for Wonderful Models

This module proves the De Concini--Procesi and Gaiffi cohomology and Betti-number theorem for affine
coordinate wonderful models `wonderfulCoordModel ℂ n k` ($Y_{n, k}$) and projective permutohedral
iterated blowups `permutohedralBlowup ℂ n k` ($\mathcal{X}_{n, k}$) over arbitrary division rings
`F : Type`, deduces Lin's Betti-number formula for `permutohedralBlowup ℂ n k` via homotopy
invariance and the combinatorial two-variable recurrence from
`PaperLib.AlgebraicGeometry.WonderfulModel.DescentRecurrence`, and proves the $k = 0$ base cases
together with sharpness counterexamples unconditionally under standard Lean axioms:

1. **De Concini--Procesi / Gaiffi theorem
   (`deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber`)**:
   For $k < n$, `(wonderfulCoordModel ℂ n k).Analytification ℂ` is homotopy equivalent to
   `(permutohedralBlowup ℂ n k).Analytification ℂ`, has degreewise finite-dimensional singular
   homology over any division ring $F : \mathrm{Type}$, vanishes in odd degrees, and has
   $2i$-th Betti number equal to the count of Gaiffi monomials in `GaiffiMonomial n k` of
   degree `i`.
2. **Lin's Betti-number theorem (`lin2024_permutohedralBlowup_bettiNumber`)**:
   Combining the homotopy equivalence `(wonderfulCoordModel ℂ n k).Analytification ℂ ≃ₕ
   (permutohedralBlowup ℂ n k).Analytification ℂ` with
   `ContinuousMap.HomotopyEquiv.isFieldHomologyEquiv` and the combinatorial identity
   `partialPermDescentCard_eq_card_gaiffiMonomial` establishes that for $k < n$ and any division
   ring $F : \mathrm{Type}$, `(permutohedralBlowup ℂ n k).Analytification ℂ` has degreewise
   finite-dimensional singular homology over $F$, vanishing odd Betti numbers, and even Betti
   numbers equal to `partialPermDescentCard n k i` ($D(n, k, i)$).
3. **Rightmost-hook Betti corollaries**:
   Composing `permutohedralBlowup_bettiNumber_even_eq_gaiffiMonomial` with
   `GaiffiMonomial.card_deg_eq` and `GaiffiMonomial.card_deg_eq_nontrivial` expresses the even
   Betti numbers of `(permutohedralBlowup ℂ n k).Analytification ℂ` in terms of
   `PaperLib.Equiv.Perm.lec` and `PaperLib.Equiv.Perm.rightmostHook` /
   `PaperLib.Equiv.Perm.rightmostHook?`.
4. **Base cases ($k = 0$) and sharpness counterexamples**:
   - `permutohedralBlowup_zero_bettiNumber` and `wonderfulCoordModel_zero_bettiNumber` prove the
     $k = 0$ ($0 < n$) finite-dimensionality, odd vanishing, and even Betti formulas over any
     division ring `F`.
   - `permutohedralBlowup_bettiNumber_sharpness_n_zero`,
     `permutohedralBlowup_bettiNumber_sharpness_k_eq_n`, and
     `wonderfulCoordModel_codimension_bound_sharpness_fin2` verify the necessity of $0 < n$,
     $k < n$, and the codimension-$> 1$ exponent bounds.

## Main declarations

* `AlgebraicGeometry.deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber`: De Concini--Procesi
  (1995) and Gaiffi (1997) homotopy-equivalence and Gaiffi monomial-basis theorem for
  `wonderfulCoordModel ℂ n k`.
* `AlgebraicGeometry.lin2024_permutohedralBlowup_bettiNumber`: Lin (2024) Betti-number theorem for
  `permutohedralBlowup ℂ n k`.
* `AlgebraicGeometry.permutohedralBlowup_finite_singularHomology`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_odd`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_even`,
  `AlgebraicGeometry.wonderfulCoordModel_homotopyEquiv_permutohedralBlowup`,
  `AlgebraicGeometry.wonderfulCoordModel_finite_singularHomology`,
  `AlgebraicGeometry.wonderfulCoordModel_bettiNumber_odd`,
  `AlgebraicGeometry.wonderfulCoordModel_bettiNumber_even`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_even_eq_gaiffiMonomial`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_even_eq_lec_rightmostHook`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_even_eq_lec_nontrivialHook`: ergonomic
  accessors and rightmost-hook Betti formulas.
* `AlgebraicGeometry.permutohedralBlowup_zero_bettiNumber`,
  `AlgebraicGeometry.wonderfulCoordModel_zero_bettiNumber`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_sharpness_n_zero`,
  `AlgebraicGeometry.permutohedralBlowup_bettiNumber_sharpness_k_eq_n`,
  `AlgebraicGeometry.wonderfulCoordModel_codimension_bound_sharpness_fin2`: base cases and
  sharpness counterexamples.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology

namespace AlgebraicGeometry

private lemma finite_singularHomology_complexProjectiveSpace (F : Type) [DivisionRing F]
    (m j : ℕ) :
    Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of (TauCeti.ComplexProjectiveSpace m))) := by
  rcases Nat.even_or_odd j with hj_even | hj_odd
  · obtain ⟨i, rfl⟩ := hj_even.exists_two_nsmul
    rw [two_nsmul]
    by_cases him : i ≤ m
    · have heq : i + i = 2 * i := by omega
      rw [heq]
      have iso := TauCeti.ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of F F) him
      exact (Module.Finite.equiv_iff iso.toLinearEquiv).mpr (Module.Finite.self F)
    · have hzero := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt
        (ModuleCat.of F F) (n := m) (k := i + i) (by omega)
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} F) (i + i)).obj
          (ModuleCat.of F F)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace m))) :=
        ModuleCat.subsingleton_of_isZero hzero
      exact Module.Finite.of_finite
  · have hzero := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd
      (ModuleCat.of F F) (n := m) (k := j) hj_odd
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} F) j).obj
        (ModuleCat.of F F)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace m))) :=
      ModuleCat.subsingleton_of_isZero hzero
    exact Module.Finite.of_finite

private lemma permutohedralBlowup_zero_bettiNumber_aux {n : ℕ} (hn : 0 < n)
    (F : Type) [DivisionRing F] :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of ((permutohedralBlowup ℂ n 0).Analytification ℂ)))) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((permutohedralBlowup ℂ n 0).Analytification ℂ) (2 * i + 1) = 0) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((permutohedralBlowup ℂ n 0).Analytification ℂ) (2 * i) =
        partialPermDescentCard n 0 i) := by
  let h : (permutohedralBlowup ℂ n 0).Analytification ℂ ≃ₜ
      TauCeti.ComplexProjectiveSpace (n - 1) :=
    complexProjectiveSpaceAnalytificationHomeomorph (n - 1)
  let heqv : ContinuousMap.IsFieldHomologyEquiv F h.toHomotopyEquiv.toFun :=
    h.toHomotopyEquiv.isFieldHomologyEquiv F
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (heqv.finite_singularHomology_iff j).mpr
      (finite_singularHomology_complexProjectiveSpace F (n - 1) j)
  · intro i
    rw [heqv.bettiNumber_eq (2 * i + 1), TauCeti.bettiNumber_complexProjectiveSpace]
    simp
  · intro i
    rw [heqv.bettiNumber_eq (2 * i), TauCeti.bettiNumber_complexProjectiveSpace,
      partialPermDescentCard_zero]
    have heven : Even (2 * i) := even_two_mul i
    have hiff : 2 * i ≤ 2 * (n - 1) ↔ i < n := by omega
    simp [heven, hiff]

private theorem permutohedralBlowup_bettiNumber_aux :
    ∀ (n : ℕ) {k : ℕ}, k < n → ∀ (F : Type) [DivisionRing F],
      (∀ j : ℕ, Module.Finite F
        (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
          (TopCat.of ((permutohedralBlowup ℂ n k).Analytification ℂ)))) ∧
      (∀ i : ℕ,
        TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i + 1) = 0) ∧
      (∀ i : ℕ,
        TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i) =
          partialPermDescentCard n k i) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    intro k hk F _
    induction k with
    | zero => exact permutohedralBlowup_zero_bettiNumber_aux (Nat.zero_lt_of_lt hk) F
    | succ k ih_k =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hkm : k < m := Nat.succ_lt_succ_iff.mp hk
      obtain ⟨hX_fin, hX_odd, hX_even⟩ := ih_k (Nat.lt_of_succ_lt hk)
      obtain ⟨hZ_fin, hZ_odd, hZ_even⟩ := ih_n (k + 1) hk (Nat.lt_succ_self k) F
      obtain ⟨h_fin, h_odd, h_even⟩ :=
        permutohedralStage_step_bettiNumber hkm F hX_fin hX_odd hZ_fin hZ_odd
      refine ⟨h_fin, h_odd, fun i ↦ ?_⟩
      have h1 : TauCeti.bettiNumber F
            ((permutohedralBlowup ℂ (m + 1) (k + 1)).Analytification ℂ) (2 * i) =
          TauCeti.bettiNumber F (((permutohedralStage ℂ m k).scheme).Analytification ℂ) (2 * i) +
            (m + 1).choose (k + 1) *
              ∑ α ∈ Finset.Ico 1 (min (m - k) (i + 1)),
                TauCeti.bettiNumber F (((permutohedralStage ℂ k k).scheme).Analytification ℂ)
                  (2 * (i - α)) := h_even i
      have h2 : TauCeti.bettiNumber F
            (((permutohedralStage ℂ m k).scheme).Analytification ℂ) (2 * i) =
          partialPermDescentCard (m + 1) k i := hX_even i
      have h3 (α : ℕ) : TauCeti.bettiNumber F
            (((permutohedralStage ℂ k k).scheme).Analytification ℂ) (2 * (i - α)) =
          partialPermDescentCard (k + 1) k (i - α) := hZ_even (i - α)
      have hmin : m + 1 - k - 1 = m - k := by omega
      rw [h1, h2, partialPermDescentCard_succ hk i, hmin]
      congr 2
      exact Finset.sum_congr rfl fun α _ ↦ h3 α

section BettiPillars

/-- **Homotopy equivalence and Gaiffi monomial-basis Betti numbers for wonderful coordinate models**
(De Concini--Procesi 1995, Selecta Math. N.S. 1(3), 459--494; Gaiffi 1997, Selecta Math. N.S.
3(3), 315--333; `\label{thm:wond-dcp-gaiffi-betti-pillar}`): for `k < n`, the complex
analytification `(wonderfulCoordModel ℂ n k).Analytification ℂ` is homotopy equivalent to
`(permutohedralBlowup ℂ n k).Analytification ℂ`, and for every division ring `F : Type` its
singular homology is degreewise finite-dimensional, vanishes in odd degrees, and has `2i`-th Betti
number equal to the number of Gaiffi monomials in `GaiffiMonomial n k` of degree `i`. -/
theorem deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber {n k : ℕ} (hk : k < n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ((wonderfulCoordModel ℂ n k).Analytification ℂ)
      ((permutohedralBlowup ℂ n k).Analytification ℂ)) ∧
    ∀ (F : Type) [DivisionRing F],
      (∀ j : ℕ, Module.Finite F
        (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
          (TopCat.of ((wonderfulCoordModel ℂ n k).Analytification ℂ)))) ∧
      (∀ i : ℕ,
        TauCeti.bettiNumber F ((wonderfulCoordModel ℂ n k).Analytification ℂ) (2 * i + 1) = 0) ∧
      (∀ i : ℕ,
        TauCeti.bettiNumber F ((wonderfulCoordModel ℂ n k).Analytification ℂ) (2 * i) =
          (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card) := by
  obtain ⟨e⟩ := wonderfulCoordModel_homotopyEquiv_of_pos (Nat.zero_lt_of_lt hk) k
  refine ⟨⟨e⟩, fun F _ ↦ ?_⟩
  let heqv : ContinuousMap.IsFieldHomologyEquiv F e.toFun := e.isFieldHomologyEquiv F
  obtain ⟨hX_fin, hX_odd, hX_even⟩ := permutohedralBlowup_bettiNumber_aux n hk F
  refine ⟨fun j ↦ (heqv.finite_singularHomology_iff j).mpr (hX_fin j), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [heqv.bettiNumber_eq (2 * i + 1)]
    exact hX_odd i
  · rw [heqv.bettiNumber_eq (2 * i), hX_even i, partialPermDescentCard_eq_card_gaiffiMonomial hk i]

end BettiPillars

section PillarCorollaries

/-- **Betti-number formula for permutohedral iterated blowups** (Lin 2024, Electron. J. Combin.
31(3), Paper No. 3.17; `\label{thm:wond-lin-betti-pillar}`): for `k < n` and any division ring
`F : Type`, the complex analytification `(permutohedralBlowup ℂ n k).Analytification ℂ` has
degreewise finite-dimensional singular homology over `F`, vanishing odd Betti numbers, and `2i`-th
Betti number equal to `partialPermDescentCard n k i`. Deduced from
`deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber` and the combinatorial recurrence identity
`partialPermDescentCard_eq_card_gaiffiMonomial`. -/
theorem lin2024_permutohedralBlowup_bettiNumber {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of ((permutohedralBlowup ℂ n k).Analytification ℂ)))) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i + 1) = 0) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i) =
        partialPermDescentCard n k i) := by
  obtain ⟨⟨e⟩, hY⟩ := deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber hk
  let heqv : ContinuousMap.IsFieldHomologyEquiv F e.toFun := e.isFieldHomologyEquiv F
  obtain ⟨hfin, hodd, heven⟩ := hY F
  refine ⟨fun j ↦ (heqv.finite_singularHomology_iff j).mp (hfin j), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← heqv.bettiNumber_eq (2 * i + 1)]
    exact hodd i
  · rw [← heqv.bettiNumber_eq (2 * i), heven i,
      ← partialPermDescentCard_eq_card_gaiffiMonomial hk i]

/-- Degreewise finite-dimensionality of singular homology for
`(permutohedralBlowup ℂ n k).Analytification ℂ` over any division ring `F` when `k < n`. -/
theorem permutohedralBlowup_finite_singularHomology {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (j : ℕ) :
    Module.Finite F (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
      (TopCat.of ((permutohedralBlowup ℂ n k).Analytification ℂ))) :=
  (lin2024_permutohedralBlowup_bettiNumber hk F).1 j

/-- Odd Betti numbers of `(permutohedralBlowup ℂ n k).Analytification ℂ` vanish over any division
ring `F` when `k < n`. -/
theorem permutohedralBlowup_bettiNumber_odd {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (i : ℕ) :
    TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i + 1) = 0 :=
  (lin2024_permutohedralBlowup_bettiNumber hk F).2.1 i

/-- For `k < n`, the `2i`-th Betti number of `(permutohedralBlowup ℂ n k).Analytification ℂ` over
any division ring `F` equals `partialPermDescentCard n k i`. -/
theorem permutohedralBlowup_bettiNumber_even {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (i : ℕ) :
    TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i) =
      partialPermDescentCard n k i :=
  (lin2024_permutohedralBlowup_bettiNumber hk F).2.2 i

/-- For `k < n`, `(wonderfulCoordModel ℂ n k).Analytification ℂ` is homotopy equivalent to
`(permutohedralBlowup ℂ n k).Analytification ℂ`. -/
theorem wonderfulCoordModel_homotopyEquiv_permutohedralBlowup {n k : ℕ} (hk : k < n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ((wonderfulCoordModel ℂ n k).Analytification ℂ)
      ((permutohedralBlowup ℂ n k).Analytification ℂ)) :=
  (deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber hk).1

/-- Degreewise finite-dimensionality of singular homology for
`(wonderfulCoordModel ℂ n k).Analytification ℂ` over any division ring `F` when `k < n`. -/
theorem wonderfulCoordModel_finite_singularHomology {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (j : ℕ) :
    Module.Finite F (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
      (TopCat.of ((wonderfulCoordModel ℂ n k).Analytification ℂ))) :=
  ((deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber hk).2 F).1 j

/-- Odd Betti numbers of `(wonderfulCoordModel ℂ n k).Analytification ℂ` vanish over any division
ring `F` when `k < n`. -/
theorem wonderfulCoordModel_bettiNumber_odd {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (i : ℕ) :
    TauCeti.bettiNumber F ((wonderfulCoordModel ℂ n k).Analytification ℂ) (2 * i + 1) = 0 :=
  ((deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber hk).2 F).2.1 i

/-- For `k < n`, the `2i`-th Betti number of `(wonderfulCoordModel ℂ n k).Analytification ℂ` over
any division ring `F` equals the count of Gaiffi monomials in `GaiffiMonomial n k` of
degree `i`. -/
theorem wonderfulCoordModel_bettiNumber_even {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (i : ℕ) :
    TauCeti.bettiNumber F ((wonderfulCoordModel ℂ n k).Analytification ℂ) (2 * i) =
      (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card :=
  ((deConciniProcesi_gaiffi_wonderfulCoordModel_bettiNumber hk).2 F).2.2 i

/-- For `k < n`, the `2i`-th Betti number of `(permutohedralBlowup ℂ n k).Analytification ℂ` over
any division ring `F` equals the count of Gaiffi monomials in `GaiffiMonomial n k` of
degree `i`. -/
theorem permutohedralBlowup_bettiNumber_even_eq_gaiffiMonomial {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (i : ℕ) :
    TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i) =
      (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card := by
  obtain ⟨e⟩ := wonderfulCoordModel_homotopyEquiv_permutohedralBlowup hk
  rw [← e.bettiNumber_eq F (2 * i)]
  exact wonderfulCoordModel_bettiNumber_even hk F i

/-- For `k < n`, the `2i`-th Betti number of `(permutohedralBlowup ℂ n k).Analytification ℂ` over
any division ring `F` equals the number of permutations `σ : Equiv.Perm (Fin n)` with
`PaperLib.Equiv.Perm.lec σ = i` and `n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length`. -/
theorem permutohedralBlowup_bettiNumber_even_eq_lec_rightmostHook {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] (i : ℕ) :
    TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        PaperLib.Equiv.Perm.lec σ = i ∧
          n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length).card := by
  rw [permutohedralBlowup_bettiNumber_even_eq_gaiffiMonomial hk F i,
    GaiffiMonomial.card_deg_eq n k i]

/-- For `k < n` and `0 < i`, the `2i`-th Betti number of
`(permutohedralBlowup ℂ n k).Analytification ℂ` over any division ring `F` equals the number of
permutations `σ : Equiv.Perm (Fin n)` with `PaperLib.Equiv.Perm.lec σ = i` and nontrivial rightmost
hook `PaperLib.Equiv.Perm.rightmostHook? σ = some hk_w` of length at least `n - k`. -/
theorem permutohedralBlowup_bettiNumber_even_eq_lec_nontrivialHook {n k : ℕ} (hk : k < n)
    (F : Type) [DivisionRing F] {i : ℕ} (hi : 0 < i) :
    TauCeti.bettiNumber F ((permutohedralBlowup ℂ n k).Analytification ℂ) (2 * i) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        PaperLib.Equiv.Perm.lec σ = i ∧
          ∃ hk_w, PaperLib.Equiv.Perm.rightmostHook? σ = some hk_w ∧
            n - k ≤ hk_w.length).card := by
  rw [permutohedralBlowup_bettiNumber_even_eq_gaiffiMonomial hk F i,
    GaiffiMonomial.card_deg_eq_nontrivial n k hi]

end PillarCorollaries

section PureBaseCasesAndSharpness

/-- Unconditional $k = 0$ base case for `permutohedralBlowup ℂ n 0` (`0 < n`, proved in Lean with
standard axioms): for any division ring `F : Type`, singular homology of
`(permutohedralBlowup ℂ n 0).Analytification ℂ` is degreewise finite-dimensional, vanishes in odd
degrees, and satisfies `b_{2i} = if i < n then 1 else 0 = partialPermDescentCard n 0 i`. -/
theorem permutohedralBlowup_zero_bettiNumber {n : ℕ} (hn : 0 < n)
    (F : Type) [DivisionRing F] :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of ((permutohedralBlowup ℂ n 0).Analytification ℂ)))) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((permutohedralBlowup ℂ n 0).Analytification ℂ) (2 * i + 1) = 0) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((permutohedralBlowup ℂ n 0).Analytification ℂ) (2 * i) =
        partialPermDescentCard n 0 i) :=
  permutohedralBlowup_zero_bettiNumber_aux hn F

/-- Unconditional $k = 0$ base case for `wonderfulCoordModel ℂ n 0` (`0 < n`, proved in Lean with
standard axioms): for any division ring `F : Type`, singular homology of
`(wonderfulCoordModel ℂ n 0).Analytification ℂ` is degreewise finite-dimensional, vanishes in odd
degrees, and satisfies `b_{2i} = if i < n then 1 else 0`, matching the Gaiffi monomial count in
`GaiffiMonomial n 0`. -/
theorem wonderfulCoordModel_zero_bettiNumber {n : ℕ} (hn : 0 < n)
    (F : Type) [DivisionRing F] :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of ((wonderfulCoordModel ℂ n 0).Analytification ℂ)))) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((wonderfulCoordModel ℂ n 0).Analytification ℂ) (2 * i + 1) = 0) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F ((wonderfulCoordModel ℂ n 0).Analytification ℂ) (2 * i) =
        (Finset.univ.filter fun m : GaiffiMonomial n 0 ↦ m.deg = i).card) := by
  obtain ⟨e⟩ := wonderfulCoordModel_zero_homotopyEquiv_permutohedralBlowup hn
  let heqv : ContinuousMap.IsFieldHomologyEquiv F e.toFun := e.isFieldHomologyEquiv F
  have hbase := permutohedralBlowup_zero_bettiNumber hn F
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (heqv.finite_singularHomology_iff j).mpr (hbase.1 j)
  · intro i
    rw [heqv.bettiNumber_eq (2 * i + 1)]
    exact hbase.2.1 i
  · intro i
    rw [heqv.bettiNumber_eq (2 * i), hbase.2.2 i, partialPermDescentCard_zero,
      GaiffiMonomial.card_zero_deg_eq hn i]

/-- Sharpness of `0 < n` (`\label{prop:wond-base-cases-and-sharpness}`(ii)): at `n = 0, k = 0`,
`(permutohedralBlowup ℂ 0 0).Analytification ℂ` is homeomorphic to `ℂP⁰` and has `b₀ = 1`,
whereas `partialPermDescentCard 0 0 0 = 0` (and there is `1` empty Gaiffi monomial of degree `0`).
-/
theorem permutohedralBlowup_bettiNumber_sharpness_n_zero :
    TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 0 0).Analytification ℂ) 0 = 1 ∧
      partialPermDescentCard 0 0 0 = 0 ∧
      (Finset.univ.filter fun m : GaiffiMonomial 0 0 ↦ m.deg = 0).card = 1 := by
  let h : (permutohedralBlowup ℂ 0 0).Analytification ℂ ≃ₜ TauCeti.ComplexProjectiveSpace 0 :=
    complexProjectiveSpaceAnalytificationHomeomorph 0
  have hb0 : TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 0 0).Analytification ℂ) 0 = 1 := by
    rw [h.toHomotopyEquiv.bettiNumber_eq ℚ 0, TauCeti.bettiNumber_complexProjectiveSpace]
    decide
  have hD : partialPermDescentCard 0 0 0 = 0 := by
    rw [partialPermDescentCard_zero]
    decide
  have hG : (Finset.univ.filter fun m : GaiffiMonomial 0 0 ↦ m.deg = 0).card = 1 := by
    have hfilt : (Finset.univ.filter fun m : GaiffiMonomial 0 0 ↦ m.deg = 0) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        cases hf : m.factors with
        | nil => exact GaiffiMonomial.ext_factors hf
        | cons hd rest =>
          rcases hd with ⟨I₀, _⟩
          have hval := m.valid
          rw [hf, GaiffiMonomial.validFactors_cons] at hval
          have hle : I₀.card ≤ 0 := by
            simpa only [Fintype.card_fin] using Finset.card_le_univ I₀
          omega
      · rintro rfl
        exact GaiffiMonomial.deg_one 0 0
    rw [hfilt, Finset.card_singleton]
  exact ⟨hb0, hD, hG⟩

/-- Sharpness of `k < n` (`\label{prop:wond-base-cases-and-sharpness}`(iii)): at `n = 1, k = 1`,
`permutohedralBlowup ℂ 1 1` blows up the unit center `⊤` on `ℙ⁰_ℂ` and is therefore isomorphic to
`projectiveSpace ℂ 0`, giving `b₀ = 1`, whereas `partialPermDescentCard 1 1 0 = 0`. -/
theorem permutohedralBlowup_bettiNumber_sharpness_k_eq_n :
    TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 1 1).Analytification ℂ) 0 = 1 ∧
      partialPermDescentCard 1 1 0 = 0 := by
  have hiso_step : IsIso ((permutohedralCenter ℂ 0 0 (permutohedralStage ℂ 0 0)).blowupToBase) := by
    rw [permutohedralCenter_of_not_lt ℂ (Nat.not_lt.mpr le_rfl),
      Scheme.IdealSheafData.isIso_blowupToBase_iff]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  have hiso_proj : IsIso (permutohedralBlowupToProj ℂ 1 1) := by
    rw [permutohedralBlowupToProj_def]
    change IsIso (permutohedralStage ℂ 0 1).toProj
    rw [permutohedralStage_succ_toProj]
    have hiso_base : IsIso (permutohedralStage ℂ 0 0).toProj := by
      rw [permutohedralStage_zero]
      infer_instance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_step hiso_base
  let eScheme : permutohedralBlowup ℂ 1 1 ≅ projectiveSpace ℂ 0 :=
    asIso (permutohedralBlowupToProj ℂ 1 1)
  have heOver : (eScheme.hom).IsOver (Spec (.of ℂ)) :=
    instIsOverPermutohedralBlowupToProj ℂ 1 1
  let h : (permutohedralBlowup ℂ 1 1).Analytification ℂ ≃ₜ TauCeti.ComplexProjectiveSpace 0 :=
    (Scheme.Iso.analytificationHomeomorph eScheme).trans
      (complexProjectiveSpaceAnalytificationHomeomorph 0)
  have hb0 : TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 1 1).Analytification ℂ) 0 = 1 := by
    rw [h.toHomotopyEquiv.bettiNumber_eq ℚ 0, TauCeti.bettiNumber_complexProjectiveSpace]
    decide
  have hD : partialPermDescentCard 1 1 0 = 0 := by
    rw [partialPermDescentCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _
    have hcard := Fintype.card_le_of_embedding f
    simp only [Fintype.card_fin] at hcard
    omega
  exact ⟨hb0, hD⟩

/-- Sharpness of the codimension-$> 1$ and strict exponent bounds
(`\label{prop:wond-base-cases-and-sharpness}`(iv)): for `n = 2, k = 1`, `GaiffiMonomial 2 1` has
cardinality `1` in degree `1` (`[({0, 1}, 1)]`), matching `b₂(X_{2, 0}; ℚ) = 1` (while `b₄ = 0`
and `GaiffiMonomial 2 0` has `0` monomials of degree `2`), whereas `coordArrangement 2 1` contains
two cardinality-`1` coordinate subsets whose inclusion at codimension `1` would produce spurious
monomials. -/
theorem wonderfulCoordModel_codimension_bound_sharpness_fin2 :
    (Finset.univ.filter fun m : GaiffiMonomial 2 1 ↦ m.deg = 1).card = 1 ∧
      TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 2 0).Analytification ℂ) 2 = 1 ∧
      TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 2 0).Analytification ℂ) 4 = 0 ∧
      (Finset.univ.filter fun m : GaiffiMonomial 2 0 ↦ m.deg = 2).card = 0 ∧
      (Finset.univ.filter fun I : Finset (Fin 2) ↦ I ∈ coordArrangement 2 1 ∧ I.card = 1).card =
        2 := by
  have h21 : (Finset.univ.filter fun m : GaiffiMonomial 2 1 ↦ m.deg = 1).card = 1 := by
    rw [GaiffiMonomial.card_deg_eq 2 1 1]
    have hswp : PaperLib.Equiv.Perm.lec (Equiv.swap (0 : Fin 2) 1) = 1 := by
      have hhk : PaperLib.List.IsHook ([1, 0] : List (Fin 2)) :=
        (PaperLib.List.isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩
      rw [PaperLib.Equiv.Perm.lec_def,
        show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [1, 0] by decide,
        PaperLib.List.lec_isHook hhk]
      simp only [List.wordInvCount_cons, List.wordInvCount_nil, List.countP_cons, List.countP_nil]
      decide
    have hne : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := fun σ ↦ by
      have hsub : ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair (by
          intro h
          have h0 := congrArg (fun τ : Equiv.Perm (Fin 2) ↦ τ 0) h
          simp at h0)]
        rw [Fintype.card_perm, Fintype.card_fin]
        decide
      have hmem : σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) :=
        hsub ▸ Finset.mem_univ σ
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hfilt :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 2) ↦
          PaperLib.Equiv.Perm.lec σ = 1 ∧
            2 - 1 ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length) = {Equiv.swap 0 1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hlec, _⟩
        rcases hne σ with rfl | rfl
        · rw [PaperLib.Equiv.Perm.lec_one] at hlec
          omega
        · rfl
      · rintro rfl
        refine ⟨hswp, ?_⟩
        rw [PaperLib.Equiv.Perm.rightmostHook_def,
          show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [1, 0] by decide]
        have hhk : PaperLib.List.IsHook ([1, 0] : List (Fin 2)) :=
          (PaperLib.List.isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩
        rw [← List.nil_append [1, 0], PaperLib.List.rightmostHookFactor_append_isHook [] hhk]
        decide
    rw [hfilt, Finset.card_singleton]
  have hbase := permutohedralBlowup_zero_bettiNumber (n := 2) (by omega) ℚ
  have hb2 : TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 2 0).Analytification ℂ) 2 = 1 := by
    simpa [partialPermDescentCard_zero] using hbase.2.2 1
  have hb4 : TauCeti.bettiNumber ℚ ((permutohedralBlowup ℂ 2 0).Analytification ℂ) 4 = 0 := by
    simpa [partialPermDescentCard_zero] using hbase.2.2 2
  have hg0 : (Finset.univ.filter fun m : GaiffiMonomial 2 0 ↦ m.deg = 2).card = 0 := by
    rw [GaiffiMonomial.card_zero_deg_eq (by omega) 2]
    decide
  have hcodim1 :
      (Finset.univ.filter fun I : Finset (Fin 2) ↦ I ∈ coordArrangement 2 1 ∧ I.card = 1).card =
        2 := by
    decide
  exact ⟨h21, hb2, hb4, hg0, hcodim1⟩

end PureBaseCasesAndSharpness

end AlgebraicGeometry
