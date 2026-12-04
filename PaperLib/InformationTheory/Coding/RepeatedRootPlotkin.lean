module

public import PaperLib.InformationTheory.Coding.GeneralizedCovering.PlotkinSum
public import PaperLib.InformationTheory.Coding.HermitianCyclic
public import PaperLib.InformationTheory.Coding.HermitianDual
public import TauCeti.InformationTheory.Coding.Duality

import TauCeti.FieldTheory.Finite.Four

/-!
# Repeated-Root Cyclic Codes via the Plotkin Construction

This module develops the Plotkin $(u \mid u + v)$ characterization of even-length repeated-root
cyclic codes in characteristic $2$ and its Euclidean and Hermitian self-duality applications,
proved unconditionally under standard Lean axioms:

1. **Finite-index Plotkin sum bridge (`PaperLib.Coding.concatFinEquiv`,
   `PaperLib.Coding.plotkinSumFin`)**:
   transports `PaperLib.Submodule.plotkinSum` from `ι ⊕ ι` to `Fin (2 * n)` via block
   concatenation, providing membership, permutation equivalence, dimension, and minimum Hamming
   distance laws.
2. **Plotkin self-duality in characteristic $2$**: proves that
   `PaperLib.Submodule.plotkinSum C C⊥` and `PaperLib.Submodule.plotkinSum C C^{\perp_H}` (as well
   as `plotkinSumFin`) are Euclidean and Hermitian self-dual whenever the constituent code `C` is
   dual-containing (`C⊥ ≤ C` or `C^{\perp_H} ≤ C`), alongside exact minimum-distance formulas when
   `C ≠ ⊤`.
3. **Van Lint / Chen–Ding Plotkin-to-cyclic equivalence**: for odd `n` over any field `F` of
   characteristic $2$ and divisors `g₁, g₂ ∣ X ^ n - 1` with `f := EuclideanDomain.gcd g₁ g₂`,
   shows via the parity-splitting coordinate permutation and evaluation/derivative root counting
   in `(X ^ n - 1 : F[X]).SplittingField` that
   `PaperLib.Submodule.plotkinSum (cyclicCodeOfGenPoly n g₁)`
   `(cyclicCodeOfGenPoly n (g₁ * g₂ / f))`
   (and `plotkinSumFin`) is permutation equivalent to
   `cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / f)`, which is cyclic of length `2 * n`.
4. **Euclidean and Hermitian self-dual repeated-root cyclic codes**: specializes `g₁ ∣ g₂` to
   reciprocal duals `g₂ = ((X ^ n - 1) / g₁).reverse` and Hermitian duals
   `g₂ = CodingTheory.hermitianDualGenPoly σ n g₁`, yielding cyclic Euclidean and Hermitian
   self-dual codes of length `2 * n`, dimension `n`, and exact minimum distance.
5. **Concrete witnesses**: exhibits a `[6, 2, 4]_2` Plotkin-cyclic code, a `[14, 7]_2` Euclidean
   self-dual repeated-root cyclic code, and a `[10, 5]_4` Hermitian self-dual repeated-root
   cyclic code over `GaloisField 2 2`.

## Main definitions

* `PaperLib.Coding.concatFinEquiv`, `PaperLib.Coding.plotkinSumFin`.

## Main results

* `PaperLib.Coding.plotkinSumFin_def`, `PaperLib.Coding.mem_plotkinSumFin_iff`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSumFin`,
  `PaperLib.Coding.finrank_plotkinSumFin`, `PaperLib.Coding.hammingMinDist_plotkinSumFin`,
  `PaperLib.Coding.hammingMinDist_plotkinSumFin_bot`.
* `PaperLib.Coding.isSelfOrthogonal_plotkinSum_euclideanDual`,
  `PaperLib.Coding.isSelfDual_plotkinSum_euclideanDual`,
  `PaperLib.Coding.isSelfDual_plotkinSumFin_euclideanDual`,
  `PaperLib.Coding.hammingMinDist_plotkinSum_euclideanDual`,
  `PaperLib.Coding.hammingMinDist_plotkinSumFin_euclideanDual`.
* `PaperLib.Coding.hermitianDual_reindex`,
  `PaperLib.Coding.isHermitianSelfOrthogonal_iff_of_isPermutationEquivalent`,
  `PaperLib.Coding.isHermitianSelfDual_iff_of_isPermutationEquivalent`,
  `PaperLib.Coding.isHermitianSelfOrthogonal_plotkinSum_hermitianDual`,
  `PaperLib.Coding.isHermitianSelfDual_plotkinSum_hermitianDual`,
  `PaperLib.Coding.isHermitianSelfDual_plotkinSumFin_hermitianDual`,
  `PaperLib.Coding.hammingMinDist_plotkinSum_hermitianDual`,
  `PaperLib.Coding.hammingMinDist_plotkinSumFin_hermitianDual`.
* `PaperLib.Coding.dvd_X_pow_two_mul_sub_one`,
  `PaperLib.Coding.isCyclicCode_cyclicCodeOfGenPoly_two_mul`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly`,
  `PaperLib.Coding.cyclicCodeOfGenPoly_eq_of_associated`,
  `PaperLib.Coding.mul_dvd_X_pow_two_mul_sub_one_of_dvd`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly_of_dvd`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly_of_dvd`.
* `PaperLib.Coding.cyclicCodeOfGenPoly_ne_top_of_natDegree_pos`,
  `PaperLib.Coding.hermitianDual_cyclicCodeOfGenPoly`,
  `PaperLib.Coding.isCyclicCode_cyclicCodeOfGenPoly_mul_euclideanDual`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSumFin_euclideanDual`,
  `PaperLib.Coding.isSelfDual_cyclicCodeOfGenPoly_mul_euclideanDual`,
  `PaperLib.Coding.finrank_cyclicCodeOfGenPoly_mul_euclideanDual`,
  `PaperLib.Coding.hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual`,
  `PaperLib.Coding.hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual_of_natDegree_pos`,
  `PaperLib.Coding.isCyclicCode_cyclicCodeOfGenPoly_mul_hermitianDual`,
  `PaperLib.Coding.isPermutationEquivalent_plotkinSumFin_hermitianDual`,
  `PaperLib.Coding.isHermitianSelfDual_cyclicCodeOfGenPoly_mul_hermitianDual`,
  `PaperLib.Coding.finrank_cyclicCodeOfGenPoly_mul_hermitianDual`,
  `PaperLib.Coding.hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual`,
  `PaperLib.Coding.hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual_of_natDegree_pos`.

## References

* M. Plotkin, *Binary codes with specified minimum distance*, IRE Trans. Inform. Theory **6**
  (1960), 445–450, doi:10.1109/TIT.1960.1057584.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3,
  doi:10.1016/S0924-6509(08)X7030-8.
* J. H. van Lint, *Repeated-root cyclic codes*, IEEE Trans. Inform. Theory (1991),
  doi:10.1109/18.75250.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
-/

public section

open CodingTheory Finset Polynomial TauCeti

namespace PaperLib.Coding

open PaperLib.Submodule PaperLib.CodingTheory
open scoped BigOperators

/-! ### 1. Finite-index Plotkin sum bridge -/

section PlotkinSumFin

/-- Block concatenation equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `.inl i ↦ i` and
`.inr i ↦ n + i`. -/
def concatFinEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨n + i.val, by omega⟩
  invFun k :=
    if hk : k.val < n then .inl ⟨k.val, hk⟩
    else .inr ⟨k.val - n, by omega⟩
  left_inv z := by
    cases z with
    | inl i => simp [i.isLt]
    | inr i =>
      have hnot : ¬ n + i.val < n := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : k.val < n
    · simp [hk]
    · simp [hk, Nat.add_sub_cancel' (le_of_not_gt hk)]

/-- Left injection evaluation of `concatFinEquiv n`. -/
@[simp, grind =]
theorem concatFinEquiv_apply_inl (n : ℕ) (i : Fin n) :
    concatFinEquiv n (.inl i) = ⟨i.val, by omega⟩ :=
  (rfl)

/-- Right injection evaluation of `concatFinEquiv n`. -/
@[simp, grind =]
theorem concatFinEquiv_apply_inr (n : ℕ) (i : Fin n) :
    concatFinEquiv n (.inr i) = ⟨n + i.val, by omega⟩ :=
  (rfl)

/-- Inverse evaluation of `concatFinEquiv n` on indices strictly less than `n`. -/
theorem concatFinEquiv_symm_apply_lt {n : ℕ} {k : Fin (2 * n)} (hk : (k : ℕ) < n) :
    (concatFinEquiv n).symm k = .inl ⟨k.val, hk⟩ :=
  (concatFinEquiv n).symm_apply_eq.mpr (concatFinEquiv_apply_inl n ⟨k.val, hk⟩).symm

/-- Inverse evaluation of `concatFinEquiv n` on indices at least `n`. -/
theorem concatFinEquiv_symm_apply_ge {n : ℕ} {k : Fin (2 * n)} (hk : n ≤ (k : ℕ)) :
    (concatFinEquiv n).symm k = .inr ⟨k.val - n, by omega⟩ :=
  (concatFinEquiv n).symm_apply_eq.mpr
    (by
      rw [concatFinEquiv_apply_inr]
      exact Fin.ext (Nat.add_sub_cancel' hk).symm)

/-- The **finite-index Plotkin sum** $(u \mid u + v) \le F^{2n}$ of two length-`n` linear codes
`C, D : LinearCode F (Fin n)`, obtained by reindexing `PaperLib.Submodule.plotkinSum C D` along
`concatFinEquiv n`. -/
noncomputable def plotkinSumFin {F : Type*} [Field F] {n : ℕ} (C D : LinearCode F (Fin n)) :
    LinearCode F (Fin (2 * n)) :=
  TauCeti.reindex (plotkinSum C D) (concatFinEquiv n).symm

/-- Definitional characterization of `PaperLib.Coding.plotkinSumFin` via `TauCeti.reindex`. -/
theorem plotkinSumFin_def {F : Type*} [Field F] {n : ℕ} (C D : LinearCode F (Fin n)) :
    plotkinSumFin C D = TauCeti.reindex (plotkinSum C D) (concatFinEquiv n).symm :=
  (rfl)

/-- Membership in `plotkinSumFin C D` in terms of left and right length-`n` blocks. -/
@[simp, grind =]
theorem mem_plotkinSumFin_iff {F : Type*} [Field F] {n : ℕ} {C D : LinearCode F (Fin n)}
    {w : Fin (2 * n) → F} :
    w ∈ plotkinSumFin C D ↔
      (fun i : Fin n ↦ w ⟨i.val, by omega⟩) ∈ C ∧
        (fun i : Fin n ↦ w ⟨n + i.val, by omega⟩ - w ⟨i.val, by omega⟩) ∈ D := by
  rw [plotkinSumFin_def, mem_reindex]
  constructor
  · rintro ⟨x, hx, hxw⟩
    rw [mem_plotkinSum_iff] at hx
    have hinl : (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = fun i ↦ x (.inl i) := by
      ext i
      rw [← hxw ⟨i.val, by omega⟩, concatFinEquiv_symm_apply_lt i.isLt]
    have hinr : (fun i : Fin n ↦ w ⟨n + i.val, by omega⟩ - w ⟨i.val, by omega⟩) =
        fun i ↦ x (.inr i) - x (.inl i) := by
      ext i
      rw [← hxw ⟨n + i.val, by omega⟩, ← hxw ⟨i.val, by omega⟩,
        concatFinEquiv_symm_apply_ge (show n ≤ (⟨n + i.val, by omega⟩ : Fin (2 * n)).val from
          Nat.le_add_right n i.val),
        concatFinEquiv_symm_apply_lt i.isLt]
      simp
    rw [hinl, hinr]
    exact hx
  · rintro ⟨hu, hv⟩
    refine ⟨Sum.elim (fun i : Fin n ↦ w ⟨i.val, by omega⟩)
        (fun i : Fin n ↦ w ⟨n + i.val, by omega⟩), ?_, fun k ↦ ?_⟩
    · rw [mem_plotkinSum_iff]
      simpa using ⟨hu, hv⟩
    · by_cases hk : (k : ℕ) < n
      · rw [concatFinEquiv_symm_apply_lt hk]
        rfl
      · rw [concatFinEquiv_symm_apply_ge (le_of_not_gt hk)]
        simp only [Sum.elim_inr]
        exact congrArg w (Fin.ext (Nat.add_sub_cancel' (le_of_not_gt hk)))

/-- `plotkinSumFin C D` is permutation equivalent to `PaperLib.Submodule.plotkinSum C D`. -/
theorem isPermutationEquivalent_plotkinSumFin {F : Type*} [Field F] {n : ℕ}
    (C D : LinearCode F (Fin n)) :
    IsPermutationEquivalent (plotkinSumFin C D) (plotkinSum C D) :=
  isPermutationEquivalent_reindex (plotkinSum C D) (concatFinEquiv n).symm

/-- Dimension of `plotkinSumFin C D`. -/
@[simp]
theorem finrank_plotkinSumFin {F : Type*} [Field F] {n : ℕ} (C D : LinearCode F (Fin n)) :
    Module.finrank F (plotkinSumFin C D) = Module.finrank F C + Module.finrank F D := by
  rw [plotkinSumFin_def, finrank_reindex, finrank_plotkinSum]

/-- Minimum Hamming distance of `plotkinSumFin C D` for nonzero `C` and `D`. -/
theorem hammingMinDist_plotkinSumFin {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C D : LinearCode F (Fin n)} (hC : C ≠ ⊥) (hD : D ≠ ⊥) :
    (plotkinSumFin C D : Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (C : Set (Fin n → F)).hammingMinDist) (D : Set (Fin n → F)).hammingMinDist := by
  rw [plotkinSumFin_def, hammingMinDist_reindex, hammingMinDist_plotkinSum hC hD]

/-- Minimum Hamming distance of `plotkinSumFin C ⊥` is `2 * d(C)`. -/
@[simp]
theorem hammingMinDist_plotkinSumFin_bot {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    (plotkinSumFin C (⊥ : LinearCode F (Fin n)) : Set (Fin (2 * n) → F)).hammingMinDist =
      2 * (C : Set (Fin n → F)).hammingMinDist := by
  rw [plotkinSumFin_def, hammingMinDist_reindex, hammingMinDist_plotkinSum_bot]

end PlotkinSumFin

/-! ### 2. Plotkin self-duality in characteristic 2 -/

section PlotkinSelfDual

/-- Over a commutative ring of characteristic $2$, if `Submodule.euclideanDual C ≤ C`, then
`PaperLib.Submodule.plotkinSum C (Submodule.euclideanDual C)` is Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_plotkinSum_euclideanDual {F ι : Type*} [CommRing F] [CharP F 2]
    [Fintype ι] {C : LinearCode F ι} (hC : Submodule.euclideanDual C ≤ C) :
    (plotkinSum C (Submodule.euclideanDual C)).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff]
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := mem_plotkinSum_iff_exists.mp hw₁
  obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := mem_plotkinSum_iff_exists.mp hw₂
  rw [sumElim_dotProduct_sumElim, dotProduct_add, add_dotProduct, add_dotProduct]
  have h12 : u₁ ⬝ᵥ v₂ = 0 := (Submodule.mem_euclideanDual.mp hv₂) u₁ hu₁
  have h21 : v₁ ⬝ᵥ u₂ = 0 := (Submodule.mem_euclideanDual'.mp hv₁) u₂ hu₂
  have h22 : v₁ ⬝ᵥ v₂ = 0 := (Submodule.mem_euclideanDual.mp hv₂) v₁ (hC hv₁)
  rw [h12, h21, h22, add_zero, add_zero, add_zero, CharTwo.add_self_eq_zero]

/-- Over a field of characteristic $2$, if `Submodule.euclideanDual C ≤ C`, then
`PaperLib.Submodule.plotkinSum C (Submodule.euclideanDual C)` is Euclidean self-dual. -/
theorem isSelfDual_plotkinSum_euclideanDual {F ι : Type*} [Field F] [CharP F 2] [Fintype ι]
    {C : LinearCode F ι} (hC : Submodule.euclideanDual C ≤ C) :
    (plotkinSum C (Submodule.euclideanDual C)).IsSelfDual := by
  rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq]
  refine ⟨isSelfOrthogonal_plotkinSum_euclideanDual hC, ?_⟩
  rw [finrank_plotkinSum, Submodule.finrank_add_finrank_euclideanDual,
    Fintype.card_sum, two_mul]

/-- Over a field of characteristic $2$, if `Submodule.euclideanDual C ≤ C`, then
`plotkinSumFin C (Submodule.euclideanDual C)` is Euclidean self-dual. -/
theorem isSelfDual_plotkinSumFin_euclideanDual {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    {C : LinearCode F (Fin n)} (hC : Submodule.euclideanDual C ≤ C) :
    (plotkinSumFin C (Submodule.euclideanDual C)).IsSelfDual :=
  (isPermutationEquivalent_plotkinSumFin C (Submodule.euclideanDual C)).isSelfDual_iff.mpr
    (isSelfDual_plotkinSum_euclideanDual hC)

/-- Minimum Hamming distance of `PaperLib.Submodule.plotkinSum C (Submodule.euclideanDual C)` when
`Submodule.euclideanDual C ≤ C` and `C ≠ ⊤`. -/
theorem hammingMinDist_plotkinSum_euclideanDual {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hC : Submodule.euclideanDual C ≤ C) (hCtop : C ≠ ⊤) :
    (plotkinSum C (Submodule.euclideanDual C) : Set (ι ⊕ ι → F)).hammingMinDist =
      min (2 * (C : Set (ι → F)).hammingMinDist)
        (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist := by
  have hD_ne : Submodule.euclideanDual C ≠ ⊥ := fun h ↦
    hCtop (by rw [← Submodule.euclideanDual_euclideanDual C, h, Submodule.euclideanDual_bot_eq_top])
  have hC_ne : C ≠ ⊥ := fun h ↦ hD_ne (le_antisymm (h ▸ hC) bot_le)
  exact hammingMinDist_plotkinSum hC_ne hD_ne

/-- Minimum Hamming distance of `plotkinSumFin C (Submodule.euclideanDual C)` when
`Submodule.euclideanDual C ≤ C` and `C ≠ ⊤`. -/
theorem hammingMinDist_plotkinSumFin_euclideanDual {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {C : LinearCode F (Fin n)} (hC : Submodule.euclideanDual C ≤ C) (hCtop : C ≠ ⊤) :
    (plotkinSumFin C (Submodule.euclideanDual C) : Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (C : Set (Fin n → F)).hammingMinDist)
        (Submodule.euclideanDual C : Set (Fin n → F)).hammingMinDist := by
  rw [plotkinSumFin_def, hammingMinDist_reindex, hammingMinDist_plotkinSum_euclideanDual hC hCtop]

/-- Hermitian duality commutes with coordinate reindexing along `e : κ ≃ ι`. -/
theorem hermitianDual_reindex {F ι κ : Type*} [Field F] [Finite F] [Fintype ι] [Fintype κ]
    {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) (C : LinearCode F ι) (e : κ ≃ ι) :
    Submodule.hermitianDual q₁ hq (TauCeti.reindex C e) =
      TauCeti.reindex (Submodule.hermitianDual q₁ hq C) e := by
  ext y
  rw [Submodule.mem_hermitianDual, mem_reindex]
  constructor
  · intro hy
    refine ⟨fun i ↦ y (e.symm i), (Submodule.mem_hermitianDual hq).mpr fun x hx ↦ ?_,
      fun j ↦ by simp⟩
    have hsum := hy (fun j ↦ x (e j)) (mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩)
    rw [hermitianInner_def] at hsum ⊢
    rw [← e.sum_comp (fun i ↦ y (e.symm i) ^ q₁ * x i)]
    simpa [Equiv.symm_apply_apply] using hsum
  · rintro ⟨z, hz, hzy⟩ w hw
    obtain ⟨x, hx, hxw⟩ := mem_reindex.mp hw
    rw [hermitianInner_def]
    have hsum := (Submodule.mem_hermitianDual hq).mp hz x hx
    rw [hermitianInner_def] at hsum
    rw [← hsum, ← e.sum_comp (fun i ↦ z i ^ q₁ * x i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hzy j, hxw j]

/-- Permutation equivalence preserves Hermitian self-orthogonality. -/
theorem isHermitianSelfOrthogonal_iff_of_isPermutationEquivalent {F ι κ : Type*} [Field F]
    [Finite F] [Fintype ι] [Fintype κ] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2)
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsPermutationEquivalent C D) :
    Submodule.IsHermitianSelfOrthogonal q₁ hq C ↔ Submodule.IsHermitianSelfOrthogonal q₁ hq D := by
  obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp h
  have hD : D = TauCeti.reindex C e.symm := by rw [reindex_def, he]
  rw [hD, Submodule.isHermitianSelfOrthogonal_def, Submodule.isHermitianSelfOrthogonal_def,
    hermitianDual_reindex hq C e.symm, reindex_def, reindex_def]
  exact (Submodule.map_le_map_iff_of_injective
    (LinearEquiv.funCongrLeft F F e.symm).injective _ _).symm

/-- Permutation equivalence preserves Hermitian self-duality. -/
theorem isHermitianSelfDual_iff_of_isPermutationEquivalent {F ι κ : Type*} [Field F] [Finite F]
    [Fintype ι] [Fintype κ] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsPermutationEquivalent C D) :
    Submodule.IsHermitianSelfDual q₁ hq C ↔ Submodule.IsHermitianSelfDual q₁ hq D := by
  obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp h
  have hD : D = TauCeti.reindex C e.symm := by rw [reindex_def, he]
  rw [hD, Submodule.isHermitianSelfDual_def, Submodule.isHermitianSelfDual_def,
    hermitianDual_reindex hq C e.symm, reindex_def, reindex_def]
  exact (Submodule.map_injective_of_injective
    (LinearEquiv.funCongrLeft F F e.symm).injective).eq_iff.symm

/-- Over a finite field of order `q₁ ^ 2` and characteristic $2$, if
`Submodule.hermitianDual q₁ hq C ≤ C`, then
`PaperLib.Submodule.plotkinSum C (Submodule.hermitianDual q₁ hq C)` is Hermitian
self-orthogonal. -/
theorem isHermitianSelfOrthogonal_plotkinSum_hermitianDual {F ι : Type*} [Field F] [Finite F]
    [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) [Fintype ι] {C : LinearCode F ι}
    (hC : Submodule.hermitianDual q₁ hq C ≤ C) :
    Submodule.IsHermitianSelfOrthogonal q₁ hq
      (plotkinSum C (Submodule.hermitianDual q₁ hq C)) := by
  rw [Submodule.isHermitianSelfOrthogonal_iff hq]
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := mem_plotkinSum_iff_exists.mp hw₁
  obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := mem_plotkinSum_iff_exists.mp hw₂
  have hpow_add : ∀ x y : F, (x + y) ^ q₁ = x ^ q₁ + y ^ q₁ := fun x y ↦ by
    simpa only [FiniteField.qFrobeniusEquiv_apply hq] using
      map_add (FiniteField.qFrobeniusEquiv F q₁ hq) x y
  rw [hermitianInner_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  have hsum_exp :
      (∑ i : ι, (u₁ i + v₁ i) ^ q₁ * (u₂ i + v₂ i)) =
        hermitianInner q₁ u₁ u₂ + hermitianInner q₁ u₁ v₂ +
          hermitianInner q₁ v₁ u₂ + hermitianInner q₁ v₁ v₂ := by
    simp only [hermitianInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpow_add (u₁ i) (v₁ i)]
    ring
  have h12 : hermitianInner q₁ u₁ v₂ = 0 :=
    (Submodule.mem_hermitianDual' hq).mp hv₂ u₁ hu₁
  have h21 : hermitianInner q₁ v₁ u₂ = 0 :=
    (Submodule.mem_hermitianDual hq).mp hv₁ u₂ hu₂
  have h22 : hermitianInner q₁ v₁ v₂ = 0 :=
    (Submodule.mem_hermitianDual hq).mp hv₁ v₂ (hC hv₂)
  rw [hsum_exp, h12, h21, h22, add_zero, add_zero, add_zero, ← hermitianInner_def,
    CharTwo.add_self_eq_zero]

/-- Over a finite field of order `q₁ ^ 2` and characteristic $2$, if
`Submodule.hermitianDual q₁ hq C ≤ C`, then
`PaperLib.Submodule.plotkinSum C (Submodule.hermitianDual q₁ hq C)` is Hermitian self-dual. -/
theorem isHermitianSelfDual_plotkinSum_hermitianDual {F ι : Type*} [Field F] [Finite F]
    [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) [Fintype ι] {C : LinearCode F ι}
    (hC : Submodule.hermitianDual q₁ hq C ≤ C) :
    Submodule.IsHermitianSelfDual q₁ hq
      (plotkinSum C (Submodule.hermitianDual q₁ hq C)) := by
  rw [Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq hq]
  refine ⟨isHermitianSelfOrthogonal_plotkinSum_hermitianDual hq hC, ?_⟩
  rw [finrank_plotkinSum, Submodule.finrank_add_finrank_hermitianDual hq,
    Fintype.card_sum, two_mul]

/-- Over a finite field of order `q₁ ^ 2` and characteristic $2$, if
`Submodule.hermitianDual q₁ hq C ≤ C`, then
`plotkinSumFin C (Submodule.hermitianDual q₁ hq C)` is Hermitian self-dual. -/
theorem isHermitianSelfDual_plotkinSumFin_hermitianDual {F : Type*} [Field F] [Finite F]
    [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : Submodule.hermitianDual q₁ hq C ≤ C) :
    Submodule.IsHermitianSelfDual q₁ hq (plotkinSumFin C (Submodule.hermitianDual q₁ hq C)) :=
  (isHermitianSelfDual_iff_of_isPermutationEquivalent hq
    (isPermutationEquivalent_plotkinSumFin C (Submodule.hermitianDual q₁ hq C))).mpr
    (isHermitianSelfDual_plotkinSum_hermitianDual hq hC)

/-- Minimum Hamming distance of `PaperLib.Submodule.plotkinSum C (Submodule.hermitianDual q₁ hq C)`
when `Submodule.hermitianDual q₁ hq C ≤ C` and `C ≠ ⊤`. -/
theorem hammingMinDist_plotkinSum_hermitianDual {F ι : Type*} [Field F] [Finite F] [DecidableEq F]
    {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) [Fintype ι] {C : LinearCode F ι}
    (hC : Submodule.hermitianDual q₁ hq C ≤ C) (hCtop : C ≠ ⊤) :
    (plotkinSum C (Submodule.hermitianDual q₁ hq C) : Set (ι ⊕ ι → F)).hammingMinDist =
      min (2 * (C : Set (ι → F)).hammingMinDist)
        (Submodule.hermitianDual q₁ hq C : Set (ι → F)).hammingMinDist := by
  have hD_ne : Submodule.hermitianDual q₁ hq C ≠ ⊥ := fun h ↦
    hCtop (by rw [← Submodule.hermitianDual_hermitianDual hq C, h, Submodule.hermitianDual_bot])
  have hC_ne : C ≠ ⊥ := fun h ↦ hD_ne (le_antisymm (h ▸ hC) bot_le)
  exact hammingMinDist_plotkinSum hC_ne hD_ne

/-- Minimum Hamming distance of `plotkinSumFin C (Submodule.hermitianDual q₁ hq C)` when
`Submodule.hermitianDual q₁ hq C ≤ C` and `C ≠ ⊤`. -/
theorem hammingMinDist_plotkinSumFin_hermitianDual {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : Submodule.hermitianDual q₁ hq C ≤ C) (hCtop : C ≠ ⊤) :
    (plotkinSumFin C (Submodule.hermitianDual q₁ hq C) : Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (C : Set (Fin n → F)).hammingMinDist)
        (Submodule.hermitianDual q₁ hq C : Set (Fin n → F)).hammingMinDist := by
  rw [plotkinSumFin_def, hammingMinDist_reindex,
    hammingMinDist_plotkinSum_hermitianDual hq hC hCtop]

end PlotkinSelfDual

/-! ### 3. Van Lint / Chen–Ding Plotkin-to-cyclic equivalence -/

section PlotkinToCyclic

private lemma nat_cast_ne_zero_of_odd {F : Type*} [Ring F] [Nontrivial F] [CharP F 2]
    {n : ℕ} (hn : Odd n) : (n : F) ≠ 0 := by
  rcases hn with ⟨k, rfl⟩
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  exact one_ne_zero

private lemma nat_cast_even_eq_zero {F : Type*} [Ring F] [CharP F 2] {k : ℕ} (hk : Even k) :
    (k : F) = 0 := by
  rcases hk with ⟨m, rfl⟩
  push_cast
  exact CharTwo.add_self_eq_zero (m : F)

private lemma nat_cast_odd_eq_one {F : Type*} [Ring F] [CharP F 2] {k : ℕ} (hk : Odd k) :
    (k : F) = 1 := by
  rcases hk with ⟨m, rfl⟩
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

private lemma even_add_odd {a b : ℕ} (ha : Even a) (hb : Odd b) : ¬ Even (a + b) := by
  intro hab
  rw [Nat.even_add] at hab
  exact Nat.not_even_iff_odd.mpr hb (hab.mp ha)

private lemma odd_add_odd {a b : ℕ} (ha : ¬ Even a) (hb : Odd b) : Even (a + b) := by
  rw [Nat.even_add]
  exact ⟨fun h ↦ absurd h ha, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hb)⟩

private lemma even_sub_odd {a b : ℕ} (ha : Even a) (hb : Odd b) (hba : b ≤ a) :
    ¬ Even (a - b) := by
  intro hsub
  have hev : Even ((a - b) + b) := by
    rw [Nat.sub_add_cancel hba]
    exact ha
  exact even_add_odd hsub hb hev

private lemma odd_sub_odd {a b : ℕ} (ha : ¬ Even a) (hb : Odd b) (hba : b ≤ a) :
    Even (a - b) := by
  by_contra hnot
  have hev : Even ((a - b) + b) := odd_add_odd hnot hb
  rw [Nat.sub_add_cancel hba] at hev
  exact ha hev

private def paritySplitEquiv {n : ℕ} (hn : Odd n) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun j :=
    if Even j.val then .inl ⟨j.val % n, Nat.mod_lt _ hn.pos⟩
    else .inr ⟨j.val % n, Nat.mod_lt _ hn.pos⟩
  invFun
    | .inl r => if Even r.val then ⟨r.val, by omega⟩ else ⟨r.val + n, by omega⟩
    | .inr r => if Even r.val then ⟨r.val + n, by omega⟩ else ⟨r.val, by omega⟩
  left_inv j := by
    dsimp only
    by_cases hj : Even j.val <;> by_cases hjn : j.val < n
    · have hmod : j.val % n = j.val := Nat.mod_eq_of_lt hjn
      have hev : Even (j.val % n) := by rw [hmod]; exact hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      exact Fin.ext hmod
    · have hnj : n ≤ j.val := le_of_not_gt hjn
      have hmod : j.val % n = j.val - n := by
        rw [Nat.mod_eq_sub_mod hnj, Nat.mod_eq_of_lt (by omega)]
      have hnot : ¬ Even (j.val % n) := by rw [hmod]; exact even_sub_odd hj hn hnj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact Fin.ext (by dsimp; omega)
    · have hmod : j.val % n = j.val := Nat.mod_eq_of_lt hjn
      have hnot : ¬ Even (j.val % n) := by rw [hmod]; exact hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact Fin.ext hmod
    · have hnj : n ≤ j.val := le_of_not_gt hjn
      have hmod : j.val % n = j.val - n := by
        rw [Nat.mod_eq_sub_mod hnj, Nat.mod_eq_of_lt (by omega)]
      have hev : Even (j.val % n) := by rw [hmod]; exact odd_sub_odd hj hn hnj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      exact Fin.ext (by dsimp; omega)
  right_inv z := by
    cases z with
    | inl r =>
      dsimp only
      by_cases hr : Even r.val
      · simp [hr, Nat.mod_eq_of_lt r.isLt]
      · have hev : Even (r.val + n) := odd_add_odd hr hn
        have hmod : (r.val + n) % n = r.val := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        simp [hr, hev, hmod]
    | inr r =>
      dsimp only
      by_cases hr : Even r.val
      · have hnot : ¬ Even (r.val + n) := even_add_odd hr hn
        have hmod : (r.val + n) % n = r.val := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        simp [hr, hnot, hmod]
      · simp [hr, Nat.mod_eq_of_lt r.isLt]

private lemma paritySplitEquiv_inl {n : ℕ} (hn : Odd n) (r : Fin n) (hr : Even r.val) :
    paritySplitEquiv hn ⟨r.val, by omega⟩ = .inl r :=
  ((paritySplitEquiv hn).symm_apply_eq.mp (by simp [paritySplitEquiv, hr])).symm

private lemma paritySplitEquiv_inr {n : ℕ} (hn : Odd n) (r : Fin n) (hr : ¬ Even r.val) :
    paritySplitEquiv hn ⟨r.val, by omega⟩ = .inr r :=
  ((paritySplitEquiv hn).symm_apply_eq.mp (by simp [paritySplitEquiv, hr])).symm

private lemma paritySplitEquiv_add_inl {n : ℕ} (hn : Odd n) (r : Fin n) (hr : ¬ Even r.val) :
    paritySplitEquiv hn ⟨r.val + n, by omega⟩ = .inl r :=
  ((paritySplitEquiv hn).symm_apply_eq.mp (by simp [paritySplitEquiv, hr])).symm

private lemma paritySplitEquiv_add_inr {n : ℕ} (hn : Odd n) (r : Fin n) (hr : Even r.val) :
    paritySplitEquiv hn ⟨r.val + n, by omega⟩ = .inr r :=
  ((paritySplitEquiv hn).symm_apply_eq.mp (by simp [paritySplitEquiv, hr])).symm

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ j : Fin (2 * n), f j =
      ∑ r : Fin n, (f ⟨r.val, by omega⟩ + f ⟨n + r.val, by omega⟩) := by
  rw [← (concatFinEquiv n).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [concatFinEquiv_apply_inl, concatFinEquiv_apply_inr]

private lemma map_codewordToPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {m : ℕ} (c : Fin m → R) :
    (codewordToPoly c).map φ = codewordToPoly (φ ∘ c) := by
  ext k
  rw [Polynomial.coeff_map]
  by_cases hk : k < m
  · have hidx : (⟨k, hk⟩ : Fin m).val = k := rfl
    rw [← hidx, coeff_codewordToPoly, coeff_codewordToPoly, Function.comp_apply]
  · rw [coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk),
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk), map_zero]

private lemma aeval_codewordToPoly {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {m : ℕ} (c : Fin m → F) (β : K) :
    aeval β (codewordToPoly c) = ∑ j : Fin m, algebraMap F K (c j) * β ^ j.val := by
  rw [aeval_def, ← Polynomial.eval_map, map_codewordToPoly, eval_codewordToPoly]
  rfl

private lemma beta_mul_aeval_derivative_codewordToPoly {F K : Type*} [CommRing F] [CharP F 2]
    [CommRing K] [Algebra F K] {m : ℕ} (c : Fin m → F) (β : K) :
    β * aeval β (Polynomial.derivative (codewordToPoly c)) =
      ∑ j : Fin m, if Even j.val then 0 else algebraMap F K (c j) * β ^ j.val := by
  have hpoly : codewordToPoly c = ∑ j : Fin m, Polynomial.monomial j.val (c j) := by
    rw [DFunLike.congr_fun (codewordToPoly_def m) c]
    rfl
  rw [hpoly, map_sum]
  simp_rw [Polynomial.derivative_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Even j.val
  · simp [hj, nat_cast_even_eq_zero hj]
  · have hodd : Odd j.val := Nat.not_even_iff_odd.mp hj
    have hj_pos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h0 ↦ hj (h0 ▸ Even.zero))
    simp only [hj, ↓reduceIte, nat_cast_odd_eq_one hodd, mul_one]
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hj_pos]

private lemma aeval_paritySplit_eq {F K : Type*} [Field F] [CharP F 2] [Field K] [Algebra F K]
    {n : ℕ} (hn : Odd n) (w : Fin n ⊕ Fin n → F) {β : K} (hβ : β ^ n = 1) :
    aeval β (codewordToPoly (fun j ↦ w (paritySplitEquiv hn j))) =
      aeval β (codewordToPoly (fun r ↦ w (.inr r) - w (.inl r))) := by
  rw [aeval_codewordToPoly, aeval_codewordToPoly, sum_fin_two_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow : β ^ (n + r.val) = β ^ r.val := by rw [pow_add, hβ, one_mul]
  have hr_eq : (⟨n + r.val, by omega⟩ : Fin (2 * n)) = ⟨r.val + n, by omega⟩ :=
    Fin.ext (Nat.add_comm n r.val)
  rw [hpow, hr_eq]
  by_cases hr : Even r.val
  · rw [paritySplitEquiv_inl hn r hr, paritySplitEquiv_add_inr hn r hr, ← add_mul, ← map_add,
      CharTwo.sub_eq_add, add_comm (w (.inr r))]
  · rw [paritySplitEquiv_inr hn r hr, paritySplitEquiv_add_inl hn r hr, ← add_mul, ← map_add,
      CharTwo.sub_eq_add]

private lemma beta_mul_aeval_derivative_paritySplit_eq {F K : Type*} [Field F] [CharP F 2]
    [Field K] [Algebra F K] {n : ℕ} (hn : Odd n) (w : Fin n ⊕ Fin n → F) {β : K}
    (hβ : β ^ n = 1) :
    β * aeval β (Polynomial.derivative (codewordToPoly (fun j ↦ w (paritySplitEquiv hn j)))) =
      aeval β (codewordToPoly (fun r ↦ w (.inl r))) +
        aeval β (codewordToPoly (fun r ↦ w (.inr r) - w (.inl r))) := by
  have hsum_uv :
      (codewordToPoly (fun r ↦ w (.inl r))) +
          (codewordToPoly (fun r ↦ w (.inr r) - w (.inl r))) =
        codewordToPoly (fun r ↦ w (.inr r)) := by
    rw [← map_add]
    congr 1
    ext r
    simp
  rw [← map_add (aeval β), hsum_uv, beta_mul_aeval_derivative_codewordToPoly, aeval_codewordToPoly,
    sum_fin_two_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow : β ^ (n + r.val) = β ^ r.val := by rw [pow_add, hβ, one_mul]
  have hr_eq : (⟨n + r.val, by omega⟩ : Fin (2 * n)) = ⟨r.val + n, by omega⟩ :=
    Fin.ext (Nat.add_comm n r.val)
  by_cases hr : Even r.val
  · have hnot : ¬ Even (n + r.val) := by
      rw [Nat.add_comm]
      exact even_add_odd hr hn
    simp only [hr, hnot, ↓reduceIte, zero_add, hpow, hr_eq]
    rw [paritySplitEquiv_add_inr hn r hr]
  · have hev : Even (n + r.val) := by
      rw [Nat.add_comm]
      exact odd_add_odd hr hn
    simp only [hr, hev, ↓reduceIte, add_zero]
    rw [paritySplitEquiv_inr hn r hr]

private lemma X_sub_C_sq_dvd_iff {K : Type*} [CommRing K] (β : K) (q : K[X]) :
    (X - C β) ^ 2 ∣ q ↔ q.IsRoot β ∧ (Polynomial.derivative q).IsRoot β := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨by simp [Polynomial.IsRoot], ?_⟩
    rw [sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    simp [Polynomial.IsRoot]
  · rintro ⟨hq, hdq⟩
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq
    have hder : Polynomial.derivative q = r + (X - C β) * Polynomial.derivative r := by
      rw [hr, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    have hr0 : r.IsRoot β := by
      have h := hdq
      rw [Polynomial.IsRoot.def, hder, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
        zero_mul, add_zero] at h
      exact h
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
    exact ⟨s, by rw [hr, hs, sq]; ring⟩

private lemma prod_roots_associated_of_splits_separable {K : Type*} [Field K] [DecidableEq K]
    {d : K[X]} (hd0 : d ≠ 0) (hd_sep : d.Separable) (hd_splits : d.Splits) :
    Associated d (∏ β ∈ d.roots.toFinset, (X - C β)) := by
  have hnodup : d.roots.Nodup := Polynomial.nodup_roots hd_sep
  have hprod : d = C d.leadingCoeff * ∏ β ∈ d.roots.toFinset, (X - C β) := by
    conv_lhs => rw [hd_splits.eq_prod_roots]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  conv_lhs => rw [hprod]
  exact associated_unit_mul_left _ _
    (Polynomial.isUnit_C.mpr (leadingCoeff_ne_zero.mpr hd0).isUnit)

private lemma dvd_iff_forall_aeval_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    {d p : F[X]} (hd0 : d ≠ 0) (hd_sep : (d.map (algebraMap F K)).Separable)
    (hd_splits : (d.map (algebraMap F K)).Splits) :
    d ∣ p ↔ ∀ β : K, aeval β d = 0 → aeval β p = 0 := by
  classical
  let ι := algebraMap F K
  have hmap0 : d.map ι ≠ 0 := Polynomial.map_ne_zero hd0
  have hassoc := prod_roots_associated_of_splits_separable hmap0 hd_sep hd_splits
  rw [← Polynomial.map_dvd_map' ι, hassoc.dvd_iff_dvd_left]
  constructor
  · intro hd β hβ
    have hev : (d.map ι).IsRoot β := by
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
    have hmem : β ∈ (d.map ι).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap0).mpr hev)
    have hdvd := (Finset.dvd_prod_of_mem (fun a ↦ X - C a) hmem).trans hd
    rw [aeval_def, ← Polynomial.eval_map]
    exact Polynomial.dvd_iff_isRoot.mp hdvd
  · intro hall
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
      fun β hβ ↦ ?_
    have hroot : (d.map ι).IsRoot β :=
      (Polynomial.mem_roots hmap0).mp (Multiset.mem_toFinset.mp hβ)
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def] at hroot
    refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
    exact hall β hroot

private lemma sq_dvd_iff_forall_aeval_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    {d p : F[X]} (hd0 : d ≠ 0) (hd_sep : (d.map (algebraMap F K)).Separable)
    (hd_splits : (d.map (algebraMap F K)).Splits) :
    d ^ 2 ∣ p ↔
      ∀ β : K, aeval β d = 0 → aeval β p = 0 ∧ aeval β (Polynomial.derivative p) = 0 := by
  classical
  let ι := algebraMap F K
  have hmap0 : d.map ι ≠ 0 := Polynomial.map_ne_zero hd0
  have hassoc1 := prod_roots_associated_of_splits_separable hmap0 hd_sep hd_splits
  have hassoc := hassoc1.mul_mul hassoc1
  rw [← sq, ← sq] at hassoc
  rw [← Polynomial.map_dvd_map' ι, Polynomial.map_pow, hassoc.dvd_iff_dvd_left, ← Finset.prod_pow]
  constructor
  · intro hd β hβ
    have hev : (d.map ι).IsRoot β := by
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
    have hmem : β ∈ (d.map ι).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap0).mpr hev)
    have hdvd := (Finset.dvd_prod_of_mem (fun a ↦ (X - C a) ^ 2) hmem).trans hd
    have hroots := (X_sub_C_sq_dvd_iff β (p.map ι)).mp hdvd
    rw [aeval_def, aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    exact hroots
  · intro hall
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow) fun β hβ ↦ ?_
    have hroot : (d.map ι).IsRoot β :=
      (Polynomial.mem_roots hmap0).mp (Multiset.mem_toFinset.mp hβ)
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def] at hroot
    refine (X_sub_C_sq_dvd_iff β (p.map ι)).mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.derivative_map,
      Polynomial.eval_map, Polynomial.eval_map, ← aeval_def, ← aeval_def]
    exact hall β hroot

private lemma isRelPrime_left_div_gcd {F : Type*} [Field F] [DecidableEq F] [CharP F 2] {n : ℕ}
    (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    IsRelPrime g₁ (g₂ / EuclideanDomain.gcd g₁ g₂) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hg₁0 : g₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg₁
  set f := EuclideanDomain.gcd g₁ g₂
  have hf0 : f ≠ 0 := fun hf0 ↦
    hg₁0 (zero_dvd_iff.mp (by rw [← hf0]; exact EuclideanDomain.gcd_dvd_left g₁ g₂))
  have hmul : f * (g₂ / f) = g₂ :=
    EuclideanDomain.mul_div_cancel' hf0 (EuclideanDomain.gcd_dvd_right g₁ g₂)
  have hsep : (X ^ n - 1 : F[X]).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr (nat_cast_ne_zero_of_odd hn_odd)
  intro d hd1 hd2
  have hd_g2 : d ∣ g₂ := hmul ▸ dvd_mul_of_dvd_right hd2 f
  have hd_f : d ∣ f := EuclideanDomain.dvd_gcd hd1 hd_g2
  have hd_sq : d * d ∣ X ^ n - 1 := (hmul ▸ mul_dvd_mul hd_f hd2).trans hg₂
  exact hsep.squarefree d hd_sq

private lemma X_pow_sub_one_sq_eq {F : Type*} [CommRing F] [CharP F 2] (n : ℕ) :
    (X ^ n - 1 : F[X]) ^ 2 = X ^ (2 * n) - 1 := by
  have h2 : (2 : F[X]) = 0 := by rw [← map_ofNat C 2, CharTwo.two_eq_zero, map_zero]
  calc
    (X ^ n - 1 : F[X]) ^ 2 = (X ^ n) ^ 2 - 2 * X ^ n + 1 := by ring
    _ = X ^ (2 * n) + 1 := by rw [h2, zero_mul, sub_zero, ← pow_mul, mul_comm n 2]
    _ = X ^ (2 * n) - 1 := by ext k; simp [CharTwo.sub_eq_add]

/-- For odd `n` over a field of characteristic $2$ and `g₁, g₂ ∣ X ^ n - 1` with
`f := EuclideanDomain.gcd g₁ g₂`, the polynomial `g₁ ^ 2 * g₂ / f` divides `X ^ (2 * n) - 1`. -/
theorem dvd_X_pow_two_mul_sub_one {F : Type*} [Field F] [DecidableEq F] [CharP F 2] {n : ℕ}
    (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂ ∣ X ^ (2 * n) - 1 := by
  set f := EuclideanDomain.gcd g₁ g₂
  rw [EuclideanDomain.mul_div_assoc (g₁ ^ 2) (EuclideanDomain.gcd_dvd_right g₁ g₂),
    ← X_pow_sub_one_sq_eq]
  have hcop : IsRelPrime (g₁ ^ 2) (g₂ / f) :=
    (isRelPrime_left_div_gcd hn_odd hg₁ hg₂).pow_left
  have h1 : g₁ ^ 2 ∣ (X ^ n - 1 : F[X]) ^ 2 := pow_dvd_pow_of_dvd hg₁ 2
  have h2 : g₂ / f ∣ (X ^ n - 1 : F[X]) ^ 2 := by
    let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
    have hf0 : f ≠ 0 := fun hf0 ↦
      ne_zero_of_dvd_X_pow_sub_one hg₁
        (zero_dvd_iff.mp (by rw [← hf0]; exact EuclideanDomain.gcd_dvd_left g₁ g₂))
    have hdiv_g2 : g₂ / f ∣ g₂ :=
      ⟨f, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hf0
        (EuclideanDomain.gcd_dvd_right g₁ g₂)).symm⟩
    exact hdiv_g2.trans (hg₂.trans ⟨X ^ n - 1, sq _⟩)
  exact hcop.mul_dvd h1 h2

/-- Under the hypotheses of `PaperLib.Coding.dvd_X_pow_two_mul_sub_one`,
`cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂)` is cyclic. -/
theorem isCyclicCode_cyclicCodeOfGenPoly_two_mul {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    {n : ℕ} (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    IsCyclicCode (cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂)) := by
  let _ : NeZero (2 * n) := ⟨Nat.mul_ne_zero two_ne_zero hn_odd.pos.ne'⟩
  exact isCyclicCode_cyclicCodeOfGenPoly (dvd_X_pow_two_mul_sub_one hn_odd hg₁ hg₂)

/-- **Van Lint / Chen–Ding Plotkin-to-cyclic equivalence**: for odd `n` over a field `F` of
characteristic $2$ and `g₁, g₂ ∣ X ^ n - 1` with `f := EuclideanDomain.gcd g₁ g₂`, the Plotkin sum
`PaperLib.Submodule.plotkinSum (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n (g₁ * g₂ / f))`
is permutation equivalent to `cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / f)`. -/
theorem isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly {F : Type*} [Field F] [DecidableEq F]
    [CharP F 2] {n : ℕ} (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hg₂ : g₂ ∣ X ^ n - 1) :
    IsPermutationEquivalent
      (plotkinSum (cyclicCodeOfGenPoly n g₁)
        (cyclicCodeOfGenPoly n (g₁ * g₂ / EuclideanDomain.gcd g₁ g₂)))
      (cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂)) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  set f := EuclideanDomain.gcd g₁ g₂
  set K := (X ^ n - 1 : F[X]).SplittingField
  let ι := algebraMap F K
  have hf0 : f ≠ 0 := fun hf0 ↦
    ne_zero_of_dvd_X_pow_sub_one hg₁
      (zero_dvd_iff.mp (by rw [← hf0]; exact EuclideanDomain.gcd_dvd_left g₁ g₂))
  have hq_dvd_g2 : g₂ / f ∣ g₂ :=
    ⟨f, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hf0
      (EuclideanDomain.gcd_dvd_right g₁ g₂)).symm⟩
  have hq_dvd : g₂ / f ∣ X ^ n - 1 := hq_dvd_g2.trans hg₂
  have hg₁0 : g₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg₁
  have hq0 : g₂ / f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hq_dvd
  have hsep_Xn : (X ^ n - 1 : F[X]).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr (nat_cast_ne_zero_of_odd hn_odd)
  have hsplit_Xn : ((X ^ n - 1 : F[X]).map ι).Splits :=
    Polynomial.SplittingField.splits (X ^ n - 1 : F[X])
  have hg₁_sep : (g₁.map ι).Separable := (hsep_Xn.of_dvd hg₁).map
  have hq_sep : ((g₂ / f).map ι).Separable := (hsep_Xn.of_dvd hq_dvd).map
  have hg₁_splits : (g₁.map ι).Splits :=
    hsplit_Xn.of_dvd (Polynomial.map_ne_zero (ne_zero_of_dvd_X_pow_sub_one dvd_rfl))
      (Polynomial.map_dvd ι hg₁)
  have hq_splits : ((g₂ / f).map ι).Splits :=
    hsplit_Xn.of_dvd (Polynomial.map_ne_zero (ne_zero_of_dvd_X_pow_sub_one dvd_rfl))
      (Polynomial.map_dvd ι hq_dvd)
  have hcop : IsRelPrime g₁ (g₂ / f) := isRelPrime_left_div_gcd hn_odd hg₁ hg₂
  have hcop_sq : IsRelPrime (g₁ ^ 2) (g₂ / f) := hcop.pow_left
  refine isPermutationEquivalent_iff.mpr ⟨(paritySplitEquiv hn_odd).symm, ?_⟩
  ext c
  rw [Submodule.mem_map_equiv, Equiv.symm_symm, LinearEquiv.funCongrLeft_symm,
    LinearEquiv.funCongrLeft_apply]
  set w : Fin n ⊕ Fin n → F := fun z ↦ c ((paritySplitEquiv hn_odd).symm z)
  have hc_eq : c = fun j ↦ w (paritySplitEquiv hn_odd j) := by
    ext j
    simp [w]
  conv_rhs => rw [hc_eq]
  change w ∈ _ ↔ _
  rw [mem_plotkinSum_iff, mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly,
    mem_cyclicCodeOfGenPoly,
    EuclideanDomain.mul_div_assoc g₁ (EuclideanDomain.gcd_dvd_right g₁ g₂),
    EuclideanDomain.mul_div_assoc (g₁ ^ 2) (EuclideanDomain.gcd_dvd_right g₁ g₂)]
  set u : Fin n → F := fun r ↦ w (.inl r)
  set v : Fin n → F := fun r ↦ w (.inr r) - w (.inl r)
  have hpow_one_of_dvd : ∀ {d : F[X]} (_ : d ∣ X ^ n - 1) {β : K}, aeval β d = 0 → β ^ n = 1 := by
    intro d hd β hβ
    have hXn0 := aeval_eq_zero_of_dvd_aeval_eq_zero hd hβ
    simpa [sub_eq_zero] using hXn0
  have hg₁_uv : (g₁ ∣ codewordToPoly u ∧ g₁ ∣ codewordToPoly v) ↔
      g₁ ^ 2 ∣ codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)) := by
    rw [dvd_iff_forall_aeval_eq_zero hg₁0 hg₁_sep hg₁_splits,
      dvd_iff_forall_aeval_eq_zero hg₁0 hg₁_sep hg₁_splits,
      sq_dvd_iff_forall_aeval_eq_zero hg₁0 hg₁_sep hg₁_splits]
    refine ⟨fun ⟨hu, hv⟩ β hβ ↦ ?_, fun h ↦ ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩⟩
    · have hβn := hpow_one_of_dvd hg₁ hβ
      have hβ0 : β ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hn_odd.pos.ne'] at hβn
        exact zero_ne_one hβn
      have hc0 : aeval β (codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j))) = 0 := by
        rw [aeval_paritySplit_eq hn_odd w hβn]
        exact hv β hβ
      have hd0 : aeval β (Polynomial.derivative
          (codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)))) = 0 := by
        have hmul0 : β * aeval β (Polynomial.derivative
            (codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)))) = 0 := by
          rw [beta_mul_aeval_derivative_paritySplit_eq hn_odd w hβn, hu β hβ, hv β hβ, add_zero]
        exact (mul_eq_zero.mp hmul0).resolve_left hβ0
      exact ⟨hc0, hd0⟩
    · have hβn := hpow_one_of_dvd hg₁ hβ
      have hcd := h β hβ
      have hv0 : aeval β (codewordToPoly v) = 0 := by
        rw [← aeval_paritySplit_eq hn_odd w hβn]
        exact hcd.1
      have hsum0 := beta_mul_aeval_derivative_paritySplit_eq hn_odd w hβn
      rw [hcd.2, mul_zero, hv0, add_zero] at hsum0
      exact hsum0.symm
    · have hβn := hpow_one_of_dvd hg₁ hβ
      rw [← aeval_paritySplit_eq hn_odd w hβn]
      exact (h β hβ).1
  have hq_v : (g₂ / f) ∣ codewordToPoly v ↔
      (g₂ / f) ∣ codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)) := by
    rw [dvd_iff_forall_aeval_eq_zero hq0 hq_sep hq_splits,
      dvd_iff_forall_aeval_eq_zero hq0 hq_sep hq_splits]
    refine ⟨fun h β hβ ↦ ?_, fun h β hβ ↦ ?_⟩
    · rw [aeval_paritySplit_eq hn_odd w (hpow_one_of_dvd hq_dvd hβ)]
      exact h β hβ
    · rw [← aeval_paritySplit_eq hn_odd w (hpow_one_of_dvd hq_dvd hβ)]
      exact h β hβ
  have hmul_v : g₁ * (g₂ / f) ∣ codewordToPoly v ↔
      g₁ ∣ codewordToPoly v ∧ (g₂ / f) ∣ codewordToPoly v :=
    ⟨fun hd ↦ ⟨(dvd_mul_right g₁ _).trans hd, (dvd_mul_left _ g₁).trans hd⟩,
      fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2⟩
  have hmul_c : g₁ ^ 2 * (g₂ / f) ∣ codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)) ↔
      g₁ ^ 2 ∣ codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)) ∧
        (g₂ / f) ∣ codewordToPoly (fun j ↦ w (paritySplitEquiv hn_odd j)) :=
    ⟨fun hd ↦ ⟨(dvd_mul_right (g₁ ^ 2) _).trans hd, (dvd_mul_left _ (g₁ ^ 2)).trans hd⟩,
      fun ⟨h1, h2⟩ ↦ hcop_sq.mul_dvd h1 h2⟩
  rw [hmul_v, hmul_c, ← hg₁_uv, hq_v]
  tauto

/-- Finite-index version of
`PaperLib.Coding.isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly` for `plotkinSumFin`. -/
theorem isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly {F : Type*} [Field F]
    [DecidableEq F] [CharP F 2] {n : ℕ} (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hg₂ : g₂ ∣ X ^ n - 1) :
    IsPermutationEquivalent
      (plotkinSumFin (cyclicCodeOfGenPoly n g₁)
        (cyclicCodeOfGenPoly n (g₁ * g₂ / EuclideanDomain.gcd g₁ g₂)))
      (cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂)) :=
  (isPermutationEquivalent_plotkinSumFin _ _).trans
    (isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly hn_odd hg₁ hg₂)

/-- Associated generator polynomials yield the exact same `cyclicCodeOfGenPoly`. -/
theorem cyclicCodeOfGenPoly_eq_of_associated {R : Type*} [CommSemiring R] {n : ℕ} {g₁ g₂ : R[X]}
    (h : Associated g₁ g₂) :
    cyclicCodeOfGenPoly n g₁ = cyclicCodeOfGenPoly n g₂ := by
  ext v
  simp only [mem_cyclicCodeOfGenPoly]
  exact h.dvd_iff_dvd_left

private lemma associated_mul_div_gcd_of_dvd {F : Type*} [Field F] [DecidableEq F] {g₁ g₂ : F[X]}
    (hg₁0 : g₁ ≠ 0) (hg : g₁ ∣ g₂) :
    Associated (g₁ * g₂ / EuclideanDomain.gcd g₁ g₂) g₂ := by
  set f := EuclideanDomain.gcd g₁ g₂
  have hassoc : Associated f g₁ :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left g₁ g₂) (EuclideanDomain.dvd_gcd dvd_rfl hg)
  obtain ⟨u, hu⟩ := hassoc
  have hf0 : f ≠ 0 := fun h0 ↦ hg₁0 (by rw [← hu, h0, zero_mul])
  have heq : g₁ * g₂ / f = (u : F[X]) * g₂ := by
    rw [← hu, show f * (u : F[X]) * g₂ = (u : F[X]) * g₂ * f by ring,
      EuclideanDomain.mul_div_assoc _ dvd_rfl, EuclideanDomain.div_self hf0, mul_one]
  rw [heq]
  exact ⟨u⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩

private lemma associated_sq_mul_div_gcd_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {g₁ g₂ : F[X]} (hg₁0 : g₁ ≠ 0) (hg : g₁ ∣ g₂) :
    Associated (g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂) (g₁ * g₂) := by
  set f := EuclideanDomain.gcd g₁ g₂
  have hassoc : Associated f g₁ :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left g₁ g₂) (EuclideanDomain.dvd_gcd dvd_rfl hg)
  obtain ⟨u, hu⟩ := hassoc
  have hf0 : f ≠ 0 := fun h0 ↦ hg₁0 (by rw [← hu, h0, zero_mul])
  have heq : g₁ ^ 2 * g₂ / f = (u : F[X]) * (g₁ * g₂) := by
    rw [sq, mul_assoc g₁ g₁ g₂]
    conv_lhs => arg 1; arg 2; arg 1; rw [← hu]
    rw [show g₁ * (f * (u : F[X]) * g₂) = ((u : F[X]) * (g₁ * g₂)) * f by ring,
      EuclideanDomain.mul_div_assoc _ dvd_rfl, EuclideanDomain.div_self hf0, mul_one]
  rw [heq]
  exact ⟨u⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩

/-- When `g₁ ∣ g₂`, `g₁ * g₂` divides `X ^ (2 * n) - 1`. -/
theorem mul_dvd_X_pow_two_mul_sub_one_of_dvd {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1)
    (hg : g₁ ∣ g₂) :
    g₁ * g₂ ∣ X ^ (2 * n) - 1 := by
  classical
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hg₁0 : g₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg₁
  have hassoc := associated_sq_mul_div_gcd_of_dvd hg₁0 hg
  exact hassoc.dvd_iff_dvd_left.mp (dvd_X_pow_two_mul_sub_one hn_odd hg₁ hg₂)

/-- **Plotkin-to-cyclic specialization (`g₁ ∣ g₂`)**: for odd `n` over a field `F` of
characteristic $2$, if `g₁ ∣ g₂` and `g₁, g₂ ∣ X ^ n - 1`, then
`PaperLib.Submodule.plotkinSum (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂)` is
permutation equivalent to `cyclicCodeOfGenPoly (2 * n) (g₁ * g₂)`. -/
theorem isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly_of_dvd {F : Type*} [Field F]
    [CharP F 2] {n : ℕ} (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hg₂ : g₂ ∣ X ^ n - 1) (hg : g₁ ∣ g₂) :
    IsPermutationEquivalent
      (plotkinSum (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂))
      (cyclicCodeOfGenPoly (2 * n) (g₁ * g₂)) := by
  classical
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hg₁0 : g₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg₁
  have h1 : cyclicCodeOfGenPoly n (g₁ * g₂ / EuclideanDomain.gcd g₁ g₂) =
      cyclicCodeOfGenPoly n g₂ :=
    cyclicCodeOfGenPoly_eq_of_associated (associated_mul_div_gcd_of_dvd hg₁0 hg)
  have h2 : cyclicCodeOfGenPoly (2 * n) (g₁ ^ 2 * g₂ / EuclideanDomain.gcd g₁ g₂) =
      cyclicCodeOfGenPoly (2 * n) (g₁ * g₂) :=
    cyclicCodeOfGenPoly_eq_of_associated (associated_sq_mul_div_gcd_of_dvd hg₁0 hg)
  simpa only [h1, h2] using isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly hn_odd hg₁ hg₂

/-- Finite-index Plotkin-to-cyclic specialization (`g₁ ∣ g₂`) for `plotkinSumFin`. -/
theorem isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly_of_dvd {F : Type*} [Field F]
    [CharP F 2] {n : ℕ} (hn_odd : Odd n) {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hg₂ : g₂ ∣ X ^ n - 1) (hg : g₁ ∣ g₂) :
    IsPermutationEquivalent
      (plotkinSumFin (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂))
      (cyclicCodeOfGenPoly (2 * n) (g₁ * g₂)) :=
  (isPermutationEquivalent_plotkinSumFin _ _).trans
    (isPermutationEquivalent_plotkinSum_cyclicCodeOfGenPoly_of_dvd hn_odd hg₁ hg₂ hg)

end PlotkinToCyclic

/-! ### 4. Euclidean and Hermitian self-dual repeated-root cyclic codes -/

section SelfDualRepeatedRootCyclic

/-- A cyclic code of length `n ≠ 0` generated by `g ∣ X ^ n - 1` of positive degree is proper
(`≠ ⊤`). -/
theorem cyclicCodeOfGenPoly_ne_top_of_natDegree_pos {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) (hdeg : 0 < g.natDegree) :
    cyclicCodeOfGenPoly n g ≠ ⊤ := by
  intro htop
  have hfin : Module.finrank F (cyclicCodeOfGenPoly n g) = n := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  rw [finrank_cyclicCodeOfGenPoly hg] at hfin
  have hle : g.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hg
  omega

/-- Over a finite field of order `q₁ ^ 2`, for any ring endomorphism `σ` realizing `x ↦ x ^ q₁`,
the Hermitian dual of `cyclicCodeOfGenPoly n g` equals
`cyclicCodeOfGenPoly n (CodingTheory.hermitianDualGenPoly σ n g)`. -/
theorem hermitianDual_cyclicCodeOfGenPoly {F : Type*} [Field F] [Finite F] {q₁ : ℕ}
    (hq : Nat.card F = q₁ ^ 2) {σ : F →+* F} (hσ : ∀ x : F, σ x = x ^ q₁) {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (hermitianDualGenPoly σ n g) := by
  have hσ_inv : Function.Involutive σ := fun x ↦ by
    have hx := FiniteField.qFrobeniusEquiv_involutive hq x
    rw [FiniteField.qFrobeniusEquiv_apply hq, FiniteField.qFrobeniusEquiv_apply hq] at hx
    rw [hσ, hσ, hx]
  have heq : σ.involutiveRingEquiv hσ_inv = FiniteField.qFrobeniusEquiv F q₁ hq := by
    ext x
    rw [RingHom.involutiveRingEquiv_apply, hσ, FiniteField.qFrobeniusEquiv_apply hq]
  rw [Submodule.hermitianDual_def, ← heq]
  exact galoisDual_cyclicCodeOfGenPoly_eq hσ_inv hg

private lemma reverse_div_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) : ((X ^ n - 1) / g).reverse ∣ X ^ n - 1 := by
  classical
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  exact reverse_dvd_X_pow_sub_one (by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hg0 hg)

/-- For odd `n` over a field of characteristic $2$, if `g₁ ∣ ((X ^ n - 1) / g₁).reverse`, then
`cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)` is cyclic. -/
theorem isCyclicCode_cyclicCodeOfGenPoly_mul_euclideanDual {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ ((X ^ n - 1) / g₁).reverse) :
    IsCyclicCode (cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  let _ : NeZero (2 * n) := ⟨Nat.mul_ne_zero two_ne_zero hn_odd.pos.ne'⟩
  exact isCyclicCode_cyclicCodeOfGenPoly
    (mul_dvd_X_pow_two_mul_sub_one_of_dvd hn_odd hg₁ (reverse_div_dvd_X_pow_sub_one hg₁) hdvd)

/-- For odd `n` over a field of characteristic $2$, if `g₁ ∣ ((X ^ n - 1) / g₁).reverse`, then
`cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)` is permutation equivalent to the
Plotkin sum of `cyclicCodeOfGenPoly n g₁` and its Euclidean dual. -/
theorem isPermutationEquivalent_plotkinSumFin_euclideanDual {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ ((X ^ n - 1) / g₁).reverse) :
    IsPermutationEquivalent
      (plotkinSumFin (cyclicCodeOfGenPoly n g₁)
        (Submodule.euclideanDual (cyclicCodeOfGenPoly n g₁)))
      (cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg₁]
  exact isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly_of_dvd hn_odd hg₁
    (reverse_div_dvd_X_pow_sub_one hg₁) hdvd

/-- **Euclidean self-dual repeated-root cyclic codes**: for odd `n` over a field of characteristic
$2$, if `g₁ ∣ ((X ^ n - 1) / g₁).reverse`, then
`cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)` is Euclidean self-dual. -/
theorem isSelfDual_cyclicCodeOfGenPoly_mul_euclideanDual {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ ((X ^ n - 1) / g₁).reverse) :
    (cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)).IsSelfDual := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hle : Submodule.euclideanDual (cyclicCodeOfGenPoly n g₁) ≤ cyclicCodeOfGenPoly n g₁ := by
    rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg₁]
    exact cyclicCodeOfGenPoly_antitone hdvd
  exact (isPermutationEquivalent_plotkinSumFin_euclideanDual hn_odd hg₁ hdvd).isSelfDual_iff.mp
    (isSelfDual_plotkinSumFin_euclideanDual hle)

/-- Dimension of the Euclidean self-dual repeated-root cyclic code of length `2 * n` is `n`. -/
theorem finrank_cyclicCodeOfGenPoly_mul_euclideanDual {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ ((X ^ n - 1) / g₁).reverse) :
    Module.finrank F (cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse)) = n := by
  have hsd := isSelfDual_cyclicCodeOfGenPoly_mul_euclideanDual hn_odd hg₁ hdvd
  have h2 := hsd.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at h2
  omega

/-- Minimum Hamming distance of the Euclidean self-dual repeated-root cyclic code of length `2 * n`
when `cyclicCodeOfGenPoly n g₁ ≠ ⊤`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual {F : Type*} [Field F] [DecidableEq F]
    [CharP F 2] {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ ((X ^ n - 1) / g₁).reverse) (hCtop : cyclicCodeOfGenPoly n g₁ ≠ ⊤) :
    (cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse) :
        Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (cyclicCodeOfGenPoly n g₁ : Set (Fin n → F)).hammingMinDist)
        (cyclicCodeOfGenPoly n ((X ^ n - 1) / g₁).reverse : Set (Fin n → F)).hammingMinDist := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hle : Submodule.euclideanDual (cyclicCodeOfGenPoly n g₁) ≤ cyclicCodeOfGenPoly n g₁ := by
    rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg₁]
    exact cyclicCodeOfGenPoly_antitone hdvd
  rw [← (isPermutationEquivalent_plotkinSumFin_euclideanDual hn_odd hg₁ hdvd).hammingMinDist_eq,
    hammingMinDist_plotkinSumFin_euclideanDual hle hCtop,
    euclideanDual_cyclicCodeOfGenPoly_of_dvd hg₁]

/-- Positive-degree variant of
`PaperLib.Coding.hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual_of_natDegree_pos {F : Type*} [Field F]
    [DecidableEq F] [CharP F 2] {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ ((X ^ n - 1) / g₁).reverse) (hdeg : 0 < g₁.natDegree) :
    (cyclicCodeOfGenPoly (2 * n) (g₁ * ((X ^ n - 1) / g₁).reverse) :
        Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (cyclicCodeOfGenPoly n g₁ : Set (Fin n → F)).hammingMinDist)
        (cyclicCodeOfGenPoly n ((X ^ n - 1) / g₁).reverse : Set (Fin n → F)).hammingMinDist :=
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual hn_odd hg₁ hdvd
    (cyclicCodeOfGenPoly_ne_top_of_natDegree_pos hg₁ hdeg)

/-- For odd `n` over a finite field of order `q₁ ^ 2` and characteristic $2$, if
`g₁ ∣ CodingTheory.hermitianDualGenPoly σ n g₁`, then
`cyclicCodeOfGenPoly (2 * n) (g₁ * CodingTheory.hermitianDualGenPoly σ n g₁)` is cyclic. -/
theorem isCyclicCode_cyclicCodeOfGenPoly_mul_hermitianDual {F : Type*} [Field F] [CharP F 2]
    (σ : F →+* F) {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ hermitianDualGenPoly σ n g₁) :
    IsCyclicCode (cyclicCodeOfGenPoly (2 * n) (g₁ * hermitianDualGenPoly σ n g₁)) := by
  let _ : NeZero (2 * n) := ⟨Nat.mul_ne_zero two_ne_zero hn_odd.pos.ne'⟩
  exact isCyclicCode_cyclicCodeOfGenPoly (mul_dvd_X_pow_two_mul_sub_one_of_dvd hn_odd hg₁
    (hermitianDualGenPoly_dvd_X_pow_sub_one σ hg₁) hdvd)

/-- For odd `n` over a finite field of order `q₁ ^ 2` and characteristic $2$, if `σ` realizes
`x ↦ x ^ q₁` and `g₁ ∣ CodingTheory.hermitianDualGenPoly σ n g₁`, then
`cyclicCodeOfGenPoly (2 * n) (g₁ * CodingTheory.hermitianDualGenPoly σ n g₁)` is permutation
equivalent to the Plotkin sum of `cyclicCodeOfGenPoly n g₁` and its Hermitian dual. -/
theorem isPermutationEquivalent_plotkinSumFin_hermitianDual {F : Type*} [Field F] [Finite F]
    [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {σ : F →+* F} (hσ : ∀ x : F, σ x = x ^ q₁)
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ hermitianDualGenPoly σ n g₁) :
    IsPermutationEquivalent
      (plotkinSumFin (cyclicCodeOfGenPoly n g₁)
        (Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g₁)))
      (cyclicCodeOfGenPoly (2 * n) (g₁ * hermitianDualGenPoly σ n g₁)) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  rw [hermitianDual_cyclicCodeOfGenPoly hq hσ hg₁]
  exact isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly_of_dvd hn_odd hg₁
    (hermitianDualGenPoly_dvd_X_pow_sub_one σ hg₁) hdvd

/-- **Hermitian self-dual repeated-root cyclic codes**: for odd `n` over a finite field of order
`q₁ ^ 2` and characteristic $2$, if `σ` realizes `x ↦ x ^ q₁` and
`g₁ ∣ CodingTheory.hermitianDualGenPoly σ n g₁`, then
`cyclicCodeOfGenPoly (2 * n) (g₁ * CodingTheory.hermitianDualGenPoly σ n g₁)` is Hermitian
self-dual. -/
theorem isHermitianSelfDual_cyclicCodeOfGenPoly_mul_hermitianDual {F : Type*} [Field F] [Finite F]
    [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {σ : F →+* F} (hσ : ∀ x : F, σ x = x ^ q₁)
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ hermitianDualGenPoly σ n g₁) :
    Submodule.IsHermitianSelfDual q₁ hq
      (cyclicCodeOfGenPoly (2 * n) (g₁ * hermitianDualGenPoly σ n g₁)) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hle : Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g₁) ≤
      cyclicCodeOfGenPoly n g₁ := by
    rw [hermitianDual_cyclicCodeOfGenPoly hq hσ hg₁]
    exact cyclicCodeOfGenPoly_antitone hdvd
  exact (isHermitianSelfDual_iff_of_isPermutationEquivalent hq
    (isPermutationEquivalent_plotkinSumFin_hermitianDual hq hσ hn_odd hg₁ hdvd)).mp
    (isHermitianSelfDual_plotkinSumFin_hermitianDual hq hle)

/-- Dimension of the Hermitian self-dual repeated-root cyclic code of length `2 * n` is `n`. -/
theorem finrank_cyclicCodeOfGenPoly_mul_hermitianDual {F : Type*} [Field F] [Finite F]
    [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {σ : F →+* F} (hσ : ∀ x : F, σ x = x ^ q₁)
    {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ hermitianDualGenPoly σ n g₁) :
    Module.finrank F
      (cyclicCodeOfGenPoly (2 * n) (g₁ * hermitianDualGenPoly σ n g₁)) = n := by
  have hsd := isHermitianSelfDual_cyclicCodeOfGenPoly_mul_hermitianDual hq hσ hn_odd hg₁ hdvd
  have h2 := hsd.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at h2
  omega

/-- Minimum Hamming distance of the Hermitian self-dual repeated-root cyclic code of length `2 * n`
when `cyclicCodeOfGenPoly n g₁ ≠ ⊤`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {σ : F →+* F}
    (hσ : ∀ x : F, σ x = x ^ q₁) {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ hermitianDualGenPoly σ n g₁)
    (hCtop : cyclicCodeOfGenPoly n g₁ ≠ ⊤) :
    (cyclicCodeOfGenPoly (2 * n) (g₁ * hermitianDualGenPoly σ n g₁) :
        Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (cyclicCodeOfGenPoly n g₁ : Set (Fin n → F)).hammingMinDist)
        (cyclicCodeOfGenPoly n (hermitianDualGenPoly σ n g₁) :
          Set (Fin n → F)).hammingMinDist := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hle : Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g₁) ≤
      cyclicCodeOfGenPoly n g₁ := by
    rw [hermitianDual_cyclicCodeOfGenPoly hq hσ hg₁]
    exact cyclicCodeOfGenPoly_antitone hdvd
  have heq := isPermutationEquivalent_plotkinSumFin_hermitianDual hq hσ hn_odd hg₁ hdvd
  rw [← heq.hammingMinDist_eq, hammingMinDist_plotkinSumFin_hermitianDual hq hle hCtop,
    hermitianDual_cyclicCodeOfGenPoly hq hσ hg₁]

/-- Positive-degree variant of
`PaperLib.Coding.hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual_of_natDegree_pos {F : Type*} [Field F]
    [Finite F] [DecidableEq F] [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {σ : F →+* F}
    (hσ : ∀ x : F, σ x = x ^ q₁) {n : ℕ} (hn_odd : Odd n) {g₁ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hdvd : g₁ ∣ hermitianDualGenPoly σ n g₁) (hdeg : 0 < g₁.natDegree) :
    (cyclicCodeOfGenPoly (2 * n) (g₁ * hermitianDualGenPoly σ n g₁) :
        Set (Fin (2 * n) → F)).hammingMinDist =
      min (2 * (cyclicCodeOfGenPoly n g₁ : Set (Fin n → F)).hammingMinDist)
        (cyclicCodeOfGenPoly n (hermitianDualGenPoly σ n g₁) :
          Set (Fin n → F)).hammingMinDist :=
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual hq hσ hn_odd hg₁ hdvd
    (cyclicCodeOfGenPoly_ne_top_of_natDegree_pos hg₁ hdeg)

end SelfDualRepeatedRootCyclic

/-! ### 5. Concrete non-degenerate witnesses -/

section ConcreteWitnesses

private lemma div_associated_of_isUnit {F : Type*} [Field F] (a : F[X])
    {f : F[X]} (hf : IsUnit f) : Associated (a / f) a := by
  classical
  obtain ⟨u, rfl⟩ := hf
  refine ⟨u, ?_⟩
  rw [mul_comm, EuclideanDomain.mul_div_cancel' u.ne_zero (Units.isUnit u).dvd]

/-- Plotkin-to-cyclic witness over `ZMod 2` at `n = 3`: for `g₁ = X - 1` and
`g₂ = X ^ 2 + X + 1`, `g₁ ^ 2 * g₂ = (X - 1) * (X ^ 3 - 1)` generates a cyclic `[6, 2, 4]_2`
repeated-root code permutation equivalent to `plotkinSumFin (cyclicCodeOfGenPoly 3 g₁) ⊥`. -/
private theorem plotkin_repeatedRoot_witness_zmod_two_three :
    let g₁ : (ZMod 2)[X] := X - 1
    let g₂ : (ZMod 2)[X] := X ^ 2 + X + 1
    let C : LinearCode (ZMod 2) (Fin 6) := cyclicCodeOfGenPoly 6 (g₁ ^ 2 * g₂)
    IsCyclicCode C ∧
      IsPermutationEquivalent
        (plotkinSumFin (cyclicCodeOfGenPoly 3 g₁) (⊥ : LinearCode (ZMod 2) (Fin 3))) C ∧
      Module.finrank (ZMod 2) C = 2 ∧
      (C : Set (Fin 6 → ZMod 2)).hammingMinDist = 4 := by
  let g₁ : (ZMod 2)[X] := X - 1
  let g₂ : (ZMod 2)[X] := X ^ 2 + X + 1
  let C : LinearCode (ZMod 2) (Fin 6) := cyclicCodeOfGenPoly 6 (g₁ ^ 2 * g₂)
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = 1 + 1 := by ring
      _ = Polynomial.C (1 + 1 : ZMod 2) := by rw [map_add, map_one]
      _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
  have hprod : g₁ * g₂ = X ^ 3 - 1 := by
    simp only [g₁, g₂]
    ring
  have hg₁ : g₁ ∣ X ^ 3 - 1 := ⟨g₂, hprod.symm⟩
  have hg₂ : g₂ ∣ X ^ 3 - 1 := ⟨g₁, by rw [mul_comm]; exact hprod.symm⟩
  have hn : Odd 3 := by decide
  set f := EuclideanDomain.gcd g₁ g₂
  have hf_dvd_one : f ∣ 1 := by
    have hbez : g₁ * X + g₂ = 1 := by
      calc (X - 1 : (ZMod 2)[X]) * X + (X ^ 2 + X + 1) = 2 * X ^ 2 + 1 := by ring
        _ = 1 := by rw [h2, zero_mul, zero_add]
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left g₁ g₂) X)
      (EuclideanDomain.gcd_dvd_right g₁ g₂)
  have hf_unit : IsUnit f := isUnit_of_dvd_one hf_dvd_one
  have hassoc1 : Associated (g₁ * g₂ / f) (g₁ * g₂) := div_associated_of_isUnit (g₁ * g₂) hf_unit
  have hassoc2 : Associated (g₁ ^ 2 * g₂ / f) (g₁ ^ 2 * g₂) :=
    div_associated_of_isUnit (g₁ ^ 2 * g₂) hf_unit
  have hcode_bot : cyclicCodeOfGenPoly 3 (g₁ * g₂ / f) = (⊥ : LinearCode (ZMod 2) (Fin 3)) := by
    rw [cyclicCodeOfGenPoly_eq_of_associated hassoc1, hprod, cyclicCodeOfGenPoly_X_pow_sub_one]
  have hcode_C : cyclicCodeOfGenPoly 6 (g₁ ^ 2 * g₂ / f) = C :=
    cyclicCodeOfGenPoly_eq_of_associated hassoc2
  have hequiv : IsPermutationEquivalent
      (plotkinSumFin (cyclicCodeOfGenPoly 3 g₁) (⊥ : LinearCode (ZMod 2) (Fin 3))) C := by
    have hbase : IsPermutationEquivalent
        (plotkinSumFin (cyclicCodeOfGenPoly 3 g₁) (cyclicCodeOfGenPoly 3 (g₁ * g₂ / f)))
        (cyclicCodeOfGenPoly 6 (g₁ ^ 2 * g₂ / f)) :=
      isPermutationEquivalent_plotkinSumFin_cyclicCodeOfGenPoly hn hg₁ hg₂
    rwa [hcode_bot, hcode_C] at hbase
  have hdvd6 : g₁ ^ 2 * g₂ ∣ X ^ 6 - 1 :=
    hassoc2.dvd_iff_dvd_left.mp (dvd_X_pow_two_mul_sub_one hn hg₁ hg₂)
  have hdeg : (g₁ ^ 2 * g₂).natDegree = 4 := by
    have heq : g₁ ^ 2 * g₂ = X ^ 4 + X ^ 3 + X + 1 := by
      calc (X - 1 : (ZMod 2)[X]) ^ 2 * (X ^ 2 + X + 1)
          = X ^ 4 + X ^ 3 + X + 1 - 2 * (X ^ 3 + X) := by ring
        _ = X ^ 4 + X ^ 3 + X + 1 := by rw [h2, zero_mul, sub_zero]
    rw [heq, add_assoc, add_assoc]
    refine (natDegree_add_eq_left_of_degree_lt ?_).trans (natDegree_X_pow 4)
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt (max_lt ((degree_X_pow_le 3).trans_lt (by decide))
      ((degree_add_le _ _).trans_lt (max_lt (degree_X_le.trans_lt (by decide))
        (degree_one_le.trans_lt (by decide)))))
  have hmin_spc : (cyclicCodeOfGenPoly (R := ZMod 2) 3 g₁ :
      Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
    rw [show cyclicCodeOfGenPoly (R := ZMod 2) 3 g₁ = singleParityCheckCode (ZMod 2) (Fin 3) from
      cyclicCodeOfGenPoly_X_sub_one 3]
    have hmem : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ singleParityCheckCode (ZMod 2) (Fin 3) := by
      rw [mem_singleParityCheckCode]; decide
    have hne0 : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
    have hwt : hammingNorm (![1, 1, 0] : Fin 3 → ZMod 2) = 2 := by decide
    have hle : (singleParityCheckCode (ZMod 2) (Fin 3) :
        Set (Fin 3 → ZMod 2)).hammingMinDist ≤ 2 :=
      le_trans (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hmem hne0) (by rw [hwt])
    have hne_bot : (singleParityCheckCode (ZMod 2) (Fin 3)).toAddSubgroup ≠ ⊥ := fun h ↦ by
      have : (![1, 1, 0] : Fin 3 → ZMod 2) ∈
          (singleParityCheckCode (ZMod 2) (Fin 3)).toAddSubgroup := hmem
      simp [h] at this
    have hge : 2 ≤ (singleParityCheckCode (ZMod 2) (Fin 3) :
        Set (Fin 3 → ZMod 2)).hammingMinDist := by
      change 2 ≤ ((singleParityCheckCode (ZMod 2) (Fin 3)).toAddSubgroup :
        Set (Fin 3 → ZMod 2)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
      intro v hv hv0
      change v ∈ singleParityCheckCode (ZMod 2) (Fin 3) at hv
      rw [mem_singleParityCheckCode] at hv
      have hcard : ∀ a b c : ZMod 2, a + b + c = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
          2 ≤ (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
            (if c ≠ 0 then 1 else 0) := by
        decide
      have hv_sum : v 0 + v 1 + v 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hv
      have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv0
        ext i
        fin_cases i <;> tauto
      rw [hammingNorm, Finset.card_filter, Fin.sum_univ_three]
      exact hcard (v 0) (v 1) (v 2) hv_sum hv_nz
    omega
  have hfin : Module.finrank (ZMod 2) C = 2 := by
    rw [finrank_cyclicCodeOfGenPoly hdvd6, hdeg]
  have hdist : (C : Set (Fin 6 → ZMod 2)).hammingMinDist = 4 := by
    rw [← hequiv.hammingMinDist_eq, hammingMinDist_plotkinSumFin_bot, hmin_spc]
  exact ⟨isCyclicCode_cyclicCodeOfGenPoly hdvd6, hequiv, hfin, hdist⟩

/-- Euclidean self-dual repeated-root cyclic witness over `ZMod 2` at `n = 7`:
`g₁ = X ^ 3 + X + 1` satisfies `g₁ ∣ ((X ^ 7 - 1) / g₁).reverse = (X + 1) * g₁`, producing a
cyclic Euclidean self-dual `[14, 7]_2` code. -/
private theorem euclidean_selfDual_repeatedRoot_witness_zmod_two_seven :
    let g₁ : (ZMod 2)[X] := X ^ 3 + X + 1
    let g₂ : (ZMod 2)[X] := (X + 1) * g₁
    let C : LinearCode (ZMod 2) (Fin 14) := cyclicCodeOfGenPoly 14 (g₁ * g₂)
    ((X ^ 7 - 1 : (ZMod 2)[X]) / g₁).reverse = g₂ ∧
      IsCyclicCode C ∧
      C.IsSelfDual ∧
      Module.finrank (ZMod 2) C = 7 ∧
      IsPermutationEquivalent (plotkinSumFin (cyclicCodeOfGenPoly 7 g₁) (cyclicCodeOfGenPoly 7 g₂))
        C ∧
      (C : Set (Fin 14 → ZMod 2)).hammingMinDist =
        min (2 * (cyclicCodeOfGenPoly 7 g₁ : Set (Fin 7 → ZMod 2)).hammingMinDist)
          (cyclicCodeOfGenPoly 7 g₂ : Set (Fin 7 → ZMod 2)).hammingMinDist := by
  let g₁ : (ZMod 2)[X] := X ^ 3 + X + 1
  let k₁ : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  let g₂ : (ZMod 2)[X] := (X + 1) * g₁
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = 1 + 1 := by ring
      _ = Polynomial.C (1 + 1 : ZMod 2) := by rw [map_add, map_one]
      _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
  have hfac : ((X + 1) * k₁) * g₁ = X ^ 7 - 1 := by
    calc (((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2 + 1)) * (X ^ 3 + X + 1))
        = (X ^ 7 - 1) + 2 * (X ^ 6 + X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1) := by ring
      _ = X ^ 7 - 1 := by rw [h2, zero_mul, add_zero]
  have hg₁_deg_tail : (X + 1 : (ZMod 2)[X]).degree < (X ^ 3 : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt (max_lt (degree_X_le.trans_lt (by decide))
      (degree_one_le.trans_lt (by decide)))
  have hg₁_mon : g₁.Monic := by
    rw [show g₁ = X ^ 3 + (X + 1) by ring]
    exact (monic_X_pow 3).add_of_left hg₁_deg_tail
  have hg₁_deg : g₁.natDegree = 3 := by
    rw [show g₁ = X ^ 3 + (X + 1) by ring]
    exact (natDegree_add_eq_left_of_degree_lt hg₁_deg_tail).trans (natDegree_X_pow 3)
  have hdiv : (X ^ 7 - 1 : (ZMod 2)[X]) / g₁ = (X + 1) * k₁ := by
    rw [← hfac, EuclideanDomain.mul_div_assoc _ dvd_rfl,
      EuclideanDomain.div_self hg₁_mon.ne_zero, mul_one]
  have hk₁_deg : k₁.natDegree = 3 := by
    rw [show k₁ = X ^ 3 + (X ^ 2 + 1) by ring]
    refine (natDegree_add_eq_left_of_degree_lt ?_).trans (natDegree_X_pow 3)
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt (max_lt ((degree_X_pow_le 2).trans_lt (by decide))
      (degree_one_le.trans_lt (by decide)))
  have hk₁_rev : k₁.reverse = g₁ := by
    ext m
    rw [coeff_reverse, hk₁_deg]
    rcases lt_or_ge 3 m with hm | hm
    · rw [revAt_eq_self_of_lt hm]
      simp only [g₁, k₁, Polynomial.coeff_add, coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      split_ifs <;> first | rfl | omega
    · interval_cases m <;>
        simp [g₁, k₁, revAt_le, coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hX1_rev : (X + 1 : (ZMod 2)[X]).reverse = X + 1 := by
    have heq : (X + 1 : (ZMod 2)[X]) = X ^ 1 - 1 := by
      ext m; simp [CharTwo.sub_eq_add]
    rw [heq, reverse_X_pow_sub_one]
    ext m
    simp [CharTwo.neg_eq]
  have hrev : ((X ^ 7 - 1 : (ZMod 2)[X]) / g₁).reverse = g₂ := by
    rw [hdiv, reverse_mul_of_domain, hX1_rev, hk₁_rev]
  have hg₁ : g₁ ∣ X ^ 7 - 1 := ⟨(X + 1) * k₁, by linear_combination hfac.symm⟩
  have hdvd : g₁ ∣ ((X ^ 7 - 1 : (ZMod 2)[X]) / g₁).reverse := by
    rw [hrev]
    exact dvd_mul_left g₁ (X + 1)
  have hn : Odd 7 := by decide
  have hcyc := isCyclicCode_cyclicCodeOfGenPoly_mul_euclideanDual hn hg₁ hdvd
  have hsd := isSelfDual_cyclicCodeOfGenPoly_mul_euclideanDual hn hg₁ hdvd
  have hfin := finrank_cyclicCodeOfGenPoly_mul_euclideanDual hn hg₁ hdvd
  have hpe := isPermutationEquivalent_plotkinSumFin_euclideanDual hn hg₁ hdvd
  have hdist := hammingMinDist_cyclicCodeOfGenPoly_mul_euclideanDual_of_natDegree_pos hn hg₁ hdvd
    (by rw [hg₁_deg]; decide)
  rw [hrev] at hcyc hsd hfin hdist
  rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg₁, hrev] at hpe
  exact ⟨hrev, hcyc, hsd, hfin, hpe, hdist⟩

/-- Hermitian self-dual repeated-root cyclic witness over `GaloisField 2 2` at `n = 5`:
for `ω` with `ω ^ 2 + ω + 1 = 0`, `g₁ = X ^ 2 + C ω * X + 1` divides
`g₂ = hermitianDualGenPoly σ 5 g₁ = (X - 1) * g₁`, producing a cyclic Hermitian self-dual
`[10, 5]_4` code. -/
private theorem hermitian_selfDual_repeatedRoot_witness_galoisField_two_two_five :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 ∧
      ∃ hq : Nat.card (GaloisField 2 2) = 2 ^ 2,
        let g₁ : (GaloisField 2 2)[X] := X ^ 2 + C ω * X + 1
        let g₂ : (GaloisField 2 2)[X] := (X - 1) * g₁
        let C : LinearCode (GaloisField 2 2) (Fin 10) := cyclicCodeOfGenPoly 10 (g₁ * g₂)
        IsCyclicCode C ∧
          Submodule.IsHermitianSelfDual 2 hq C ∧
          Module.finrank (GaloisField 2 2) C = 5 ∧
          IsPermutationEquivalent
            (plotkinSumFin (cyclicCodeOfGenPoly 5 g₁) (cyclicCodeOfGenPoly 5 g₂)) C ∧
          (C : Set (Fin 10 → GaloisField 2 2)).hammingMinDist =
            min (2 * (cyclicCodeOfGenPoly 5 g₁ :
                Set (Fin 5 → GaloisField 2 2)).hammingMinDist)
              (cyclicCodeOfGenPoly 5 g₂ : Set (Fin 5 → GaloisField 2 2)).hammingMinDist := by
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [GaloisField.card 2 2 (by decide)]
  have hσ : ∀ x : GaloisField 2 2, σ x = x ^ 2 := fun x ↦ by
    change iterateFrobenius (GaloisField 2 2) 2 1 x = x ^ 2
    rw [iterateFrobenius_def, pow_one]
  obtain ⟨ω, hω, hg₁, _, hdual, _, _, _⟩ :=
    hermitian_cyclic_witness_five_galoisField_two_two
  let g₁ : (GaloisField 2 2)[X] := X ^ 2 + C ω * X + 1
  let g₂ : (GaloisField 2 2)[X] := (X - 1) * g₁
  have hdvd : g₁ ∣ hermitianDualGenPoly σ 5 g₁ := by
    rw [hdual]
    exact dvd_mul_left g₁ (X - 1)
  have hn : Odd 5 := by decide
  have hg₁_deg : g₁.natDegree = 2 := by
    have hdeg_tail : (C ω * X + 1 : (GaloisField 2 2)[X]).degree < ((2 : ℕ) : WithBot ℕ) :=
      (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le ω).trans_lt (by decide))
        (degree_one_le.trans_lt (by decide)))
    rw [show g₁ = X ^ 2 + (C ω * X + 1) by ring]
    exact (natDegree_add_eq_left_of_degree_lt (by simpa only [degree_X_pow] using hdeg_tail)).trans
      (natDegree_X_pow 2)
  have hcyc := isCyclicCode_cyclicCodeOfGenPoly_mul_hermitianDual σ hn hg₁ hdvd
  have hsd := isHermitianSelfDual_cyclicCodeOfGenPoly_mul_hermitianDual hq hσ hn hg₁ hdvd
  have hfin := finrank_cyclicCodeOfGenPoly_mul_hermitianDual hq hσ hn hg₁ hdvd
  have hpe := isPermutationEquivalent_plotkinSumFin_hermitianDual hq hσ hn hg₁ hdvd
  have hdist := hammingMinDist_cyclicCodeOfGenPoly_mul_hermitianDual_of_natDegree_pos hq hσ hn hg₁
    hdvd (by rw [hg₁_deg]; decide)
  rw [hdual] at hcyc hsd hfin hdist
  rw [hermitianDual_cyclicCodeOfGenPoly hq hσ hg₁, hdual] at hpe
  exact ⟨ω, hω, hq, hcyc, hsd, hfin, hpe, hdist⟩

end ConcreteWitnesses

end PaperLib.Coding
