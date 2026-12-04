module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.OperatorIdeal.EntanglementEntropy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Schmidt Rank and Finite-Rank Schmidt Decomposition on Completed Hilbert Tensor Products

This module extends `HilbertTensor.schmidtRank` (defined in
`PaperLib.Analysis.OperatorIdeal.EntanglementEntropy`) with fixed-length and finiteness
characterizations, finite-rank Schmidt decompositions, functoriality under bounded product
operators and local isometries, finite-dimensional upper bounds, and multiplicativity across
tensor products on completed complex Hilbert tensor products `HilbertTensor ℂ H₁ H₂` of arbitrary
complex inner product spaces `H₁` and `H₂`, without assuming finite-dimensionality or separability.

## Main declarations

* `HilbertTensor.schmidtRank_le_coe_iff`, `HilbertTensor.schmidtRank_lt_top_iff`: fixed-length
  pure-tensor expansion and finiteness characterizations of `HilbertTensor.schmidtRank`.
* `HilbertTensor.schmidtRank_tmul_of_ne_zero`, `HilbertTensor.schmidtRank_eq_one_iff`,
  `HilbertTensor.schmidtRank_smul_of_ne_zero`, `HilbertTensor.schmidtRank_neg`: rank-one and
  scalar-invariance properties complementing the basic rank calculus imported from
  `PaperLib.Analysis.OperatorIdeal.EntanglementEntropy`.
* `HilbertTensor.IsSchmidtDecomposition`, `HilbertTensor.isSchmidtDecomposition_def`,
  `HilbertTensor.isSchmidtDecomposition_iff`, `HilbertTensor.IsSchmidtDecomposition.norm_sq_eq`,
  `HilbertTensor.IsSchmidtDecomposition.schmidtRank_eq`: finite-rank Schmidt decompositions with
  strictly positive real Schmidt coefficients, Parseval norm identity, and exact rank equality.
* `HilbertTensor.exists_isSchmidtDecomposition_of_schmidtRank_eq`: existence of a Schmidt
  decomposition of length `k` whenever `schmidtRank Ψ = k`, constructed via Hermitian spectral
  diagonalization on finite-dimensional factor spans.
* `HilbertTensor.schmidtRank_mapL_le`, `HilbertTensor.schmidtRank_mapL_of_isometry`,
  `HilbertTensor.schmidtRank_congrIsometry`, `HilbertTensor.schmidtRank_commIsometry`:
  monotonicity under bounded product operators and invariance under local isometries, isometric
  equivalences, and tensor braiding.
* `HilbertTensor.schmidtRank_le_finrank_left`, `HilbertTensor.schmidtRank_le_finrank_right`:
  dimension upper bounds when one factor is finite-dimensional and the other is complete.
* `HilbertTensor.swapMiddleIsometry`, `HilbertTensor.swapMiddleIsometry_def`,
  `HilbertTensor.swapMiddleIsometry_tmul`, `HilbertTensor.swapMiddleIsometry_symm`,
  `HilbertTensor.swapMiddleIsometry_swapMiddleIsometry`,
  `HilbertTensor.schmidtRank_swapMiddleIsometry_tmul`: the canonical middle-two tensor swap
  isometry `(x₁ ⊗ x₂) ⊗ (y₁ ⊗ y₂) ↦ (x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)` and multiplicativity of Schmidt rank
  across tensor products on complete Hilbert spaces.
-/

public section

open scoped ComplexOrder Matrix

namespace HilbertTensor

/-! ### Private helper lemmas for sums and pure-tensor orthonormality -/

private lemma tmul_sum_left {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (s : Finset ι) (f : ι → H₁) (y : H₂) :
    tmul ℂ (∑ i ∈ s, f i) y = ∑ i ∈ s, tmul ℂ (f i) y := by
  simpa only [tmulLeft_apply] using map_sum (tmulLeft ℂ y) f s

private lemma tmul_sum_right {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (x : H₁) (s : Finset ι) (g : ι → H₂) :
    tmul ℂ x (∑ i ∈ s, g i) = ∑ i ∈ s, tmul ℂ x (g i) := by
  simpa only [tmulRight_apply] using map_sum (tmulRight ℂ x) g s

private lemma orthonormal_tmul_diag {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {e₁ : ι → H₁} {e₂ : ι → H₂} (h₁ : Orthonormal ℂ e₁) (h₂ : Orthonormal ℂ e₂) :
    Orthonormal ℂ (fun i ↦ tmul ℂ (e₁ i) (e₂ i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_tmul, orthonormal_iff_ite.mp h₁ i j, orthonormal_iff_ite.mp h₂ i j]
  split_ifs <;> simp

private lemma orthonormal_tmul_prod {H₁ H₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {e₁ : ι₁ → H₁} {e₂ : ι₂ → H₂} (h₁ : Orthonormal ℂ e₁) (h₂ : Orthonormal ℂ e₂) :
    Orthonormal ℂ (fun p : ι₁ × ι₂ ↦ tmul ℂ (e₁ p.1) (e₂ p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_tmul, orthonormal_iff_ite.mp h₁ p.1 q.1, orthonormal_iff_ite.mp h₂ p.2 q.2]
  by_cases hp : p = q
  · subst hp; simp
  · rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    simp only [Prod.mk.injEq, not_and_or] at hp
    rcases hp with h | h <;> simp [h]

private lemma pad_sum_tmul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {m k : ℕ} (hmk : m ≤ k) (u : Fin m → H₁) (v : Fin m → H₂) :
    ∃ (u' : Fin k → H₁) (v' : Fin k → H₂),
      ∑ i : Fin m, tmul ℂ (u i) (v i) = ∑ j : Fin k, tmul ℂ (u' j) (v' j) := by
  refine ⟨fun j ↦ if h : j.1 < m then u ⟨j.1, h⟩ else 0,
    fun j ↦ if h : j.1 < m then v ⟨j.1, h⟩ else 0, ?_⟩
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hmk)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.castLEEmb, i.isLt]
  · intro j _ hj
    have hge : ¬ j.1 < m := by
      intro hlt
      apply hj
      rw [Finset.mem_map]
      exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hge]

/-! ### Definition and basic properties of Schmidt rank -/

section SchmidtRank

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- `schmidtRank Ψ ≤ k` holds if and only if `Ψ` is a sum of `k` pure tensors. -/
theorem schmidtRank_le_coe_iff {Ψ : HilbertTensor ℂ H₁ H₂} {k : ℕ} :
    schmidtRank Ψ ≤ k ↔
      ∃ (u : Fin k → H₁) (v : Fin k → H₂), Ψ = ∑ i : Fin k, tmul ℂ (u i) (v i) := by
  constructor
  · intro hle
    obtain ⟨m, u, v, hmk, hΨ⟩ := schmidtRank_le_iff.mp hle
    obtain ⟨u', v', hsum⟩ := pad_sum_tmul hmk u v
    exact ⟨u', v', hΨ.trans hsum⟩
  · rintro ⟨u, v, hΨ⟩
    exact schmidtRank_le_iff.mpr ⟨k, u, v, le_rfl, hΨ⟩

/-- A vector has finite Schmidt rank if and only if it is a finite sum of pure tensors. -/
theorem schmidtRank_lt_top_iff {Ψ : HilbertTensor ℂ H₁ H₂} :
    schmidtRank Ψ < ⊤ ↔
      ∃ (k : ℕ) (u : Fin k → H₁) (v : Fin k → H₂), Ψ = ∑ i : Fin k, tmul ℂ (u i) (v i) := by
  constructor
  · intro hlt
    lift schmidtRank Ψ to ℕ using hlt.ne with k hk
    obtain ⟨u, v, hΨ⟩ := schmidtRank_le_coe_iff.mp hk.symm.le
    exact ⟨k, u, v, hΨ⟩
  · rintro ⟨k, u, v, hΨ⟩
    exact lt_of_le_of_lt (schmidtRank_le_coe_iff.mpr ⟨u, v, hΨ⟩) (ENat.natCast_lt_top k)

/-- A pure tensor of two nonzero vectors has Schmidt rank `1`. -/
theorem schmidtRank_tmul_of_ne_zero {x : H₁} {y : H₂} (hx : x ≠ 0) (hy : y ≠ 0) :
    schmidtRank (tmul ℂ x y) = 1 := by
  refine le_antisymm (schmidtRank_tmul_le_one x y) ?_
  by_contra hlt
  push Not at hlt
  have hzero : schmidtRank (tmul ℂ x y) = 0 := Order.lt_one_iff.mp hlt
  have htmul : tmul ℂ x y = 0 := schmidtRank_eq_zero_iff.mp hzero
  have hnorm : ‖tmul ℂ x y‖ = 0 := by simp [htmul]
  rw [norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm
  exact hnorm.elim hx hy

/-- A vector has Schmidt rank `1` if and only if it is a pure tensor of two nonzero vectors. -/
theorem schmidtRank_eq_one_iff {Ψ : HilbertTensor ℂ H₁ H₂} :
    schmidtRank Ψ = 1 ↔ ∃ (x : H₁) (y : H₂), x ≠ 0 ∧ y ≠ 0 ∧ Ψ = tmul ℂ x y := by
  constructor
  · intro h
    obtain ⟨u, v, hΨ⟩ := schmidtRank_le_coe_iff.mp (h.le : schmidtRank Ψ ≤ (1 : ℕ))
    simp only [Fin.sum_univ_one] at hΨ
    have hne : Ψ ≠ 0 := by
      intro h0
      rw [h0, schmidtRank_zero] at h
      exact zero_ne_one h
    have hx : u 0 ≠ 0 := by
      intro hu
      apply hne
      rw [hΨ, hu, zero_tmul]
    have hy : v 0 ≠ 0 := by
      intro hv
      apply hne
      rw [hΨ, hv, tmul_zero]
    exact ⟨u 0, v 0, hx, hy, hΨ⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact schmidtRank_tmul_of_ne_zero hx hy

/-- Nonzero scalar multiplication preserves Schmidt rank. -/
theorem schmidtRank_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (c • Ψ) = schmidtRank Ψ := by
  refine le_antisymm (schmidtRank_smul_le c Ψ) ?_
  calc schmidtRank Ψ = schmidtRank (c⁻¹ • (c • Ψ)) := by rw [inv_smul_smul₀ hc]
    _ ≤ schmidtRank (c • Ψ) := schmidtRank_smul_le c⁻¹ (c • Ψ)

/-- Negation preserves Schmidt rank. -/
@[simp, grind =]
theorem schmidtRank_neg (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (-Ψ) = schmidtRank Ψ := by
  simpa using schmidtRank_smul_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) Ψ

end SchmidtRank

/-! ### Finite-rank Schmidt decomposition and rank characterization -/

section SchmidtDecomposition

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- A finite-rank Schmidt decomposition of `Ψ : HilbertTensor ℂ H₁ H₂` consists of strictly
positive real Schmidt coefficients `lam : Fin k → ℝ` and orthonormal families `e₁ : Fin k → H₁`
and `e₂ : Fin k → H₂` such that `Ψ = ∑ i : Fin k, (lam i : ℂ) • tmul ℂ (e₁ i) (e₂ i)`. -/
def IsSchmidtDecomposition (Ψ : HilbertTensor ℂ H₁ H₂) {k : ℕ}
    (lam : Fin k → ℝ) (e₁ : Fin k → H₁) (e₂ : Fin k → H₂) : Prop :=
  (∀ i, 0 < lam i) ∧ Orthonormal ℂ e₁ ∧ Orthonormal ℂ e₂ ∧
    Ψ = ∑ i : Fin k, (lam i : ℂ) • tmul ℂ (e₁ i) (e₂ i)

/-- Definitional equality for `IsSchmidtDecomposition`. -/
theorem isSchmidtDecomposition_def (Ψ : HilbertTensor ℂ H₁ H₂) {k : ℕ}
    (lam : Fin k → ℝ) (e₁ : Fin k → H₁) (e₂ : Fin k → H₂) :
    IsSchmidtDecomposition Ψ lam e₁ e₂ =
      ((∀ i, 0 < lam i) ∧ Orthonormal ℂ e₁ ∧ Orthonormal ℂ e₂ ∧
        Ψ = ∑ i : Fin k, (lam i : ℂ) • tmul ℂ (e₁ i) (e₂ i)) := by rfl

/-- Characterization equivalence for `IsSchmidtDecomposition`. -/
theorem isSchmidtDecomposition_iff {Ψ : HilbertTensor ℂ H₁ H₂} {k : ℕ}
    {lam : Fin k → ℝ} {e₁ : Fin k → H₁} {e₂ : Fin k → H₂} :
    IsSchmidtDecomposition Ψ lam e₁ e₂ ↔
      (∀ i, 0 < lam i) ∧ Orthonormal ℂ e₁ ∧ Orthonormal ℂ e₂ ∧
        Ψ = ∑ i : Fin k, (lam i : ℂ) • tmul ℂ (e₁ i) (e₂ i) := by rfl

/-- Parseval identity: the squared norm of a vector equals the sum of squares of its Schmidt
coefficients. -/
theorem IsSchmidtDecomposition.norm_sq_eq {Ψ : HilbertTensor ℂ H₁ H₂} {k : ℕ}
    {lam : Fin k → ℝ} {e₁ : Fin k → H₁} {e₂ : Fin k → H₂}
    (h : IsSchmidtDecomposition Ψ lam e₁ e₂) :
    ‖Ψ‖ ^ 2 = ∑ i : Fin k, lam i ^ 2 := by
  rcases h with ⟨_, he₁, he₂, hΨ⟩
  have horth : Orthonormal ℂ (fun i ↦ tmul ℂ (e₁ i) (e₂ i)) := orthonormal_tmul_diag he₁ he₂
  have hinner : inner ℂ Ψ Ψ = ∑ i : Fin k, ((lam i ^ 2 : ℝ) : ℂ) := by
    rw [hΨ, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    simp only [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.conj_ofReal]
    push_cast
    ring
  have hre : RCLike.re (inner ℂ Ψ Ψ) = ‖Ψ‖ ^ 2 := inner_self_eq_norm_sq Ψ
  rw [← hre, hinner, RCLike.re_to_complex, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- A vector admitting a Schmidt decomposition of length `k` has Schmidt rank equal to `k`. -/
theorem IsSchmidtDecomposition.schmidtRank_eq {Ψ : HilbertTensor ℂ H₁ H₂} {k : ℕ}
    {lam : Fin k → ℝ} {e₁ : Fin k → H₁} {e₂ : Fin k → H₂}
    (h : IsSchmidtDecomposition Ψ lam e₁ e₂) :
    schmidtRank Ψ = k := by
  rcases h with ⟨hpos, he₁, he₂, hΨ⟩
  refine le_antisymm ?_ ?_
  · refine schmidtRank_le_coe_iff.mpr ⟨fun i ↦ (lam i : ℂ) • e₁ i, e₂, ?_⟩
    rw [hΨ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_tmul']
  · rw [schmidtRank_def]
    refine le_sInf ?_
    rintro n ⟨m, u, v, rfl, huv⟩
    rw [Nat.cast_le]
    let B : Matrix (Fin k) (Fin m) ℂ := Matrix.of fun r j ↦ inner ℂ (e₁ r) (u j)
    let C : Matrix (Fin m) (Fin k) ℂ :=
      Matrix.of fun j s ↦ inner ℂ (e₂ s) (v j) * ((lam s : ℂ)⁻¹)
    have hBC : B * C = (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.of_apply, B, C, Matrix.one_apply]
      have hinner :
          inner ℂ (tmul ℂ (e₁ r) (e₂ s)) Ψ = if r = s then (lam r : ℂ) else 0 := by
        rw [hΨ, inner_sum]
        have hterm : ∀ i : Fin k,
            inner ℂ (tmul ℂ (e₁ r) (e₂ s)) ((lam i : ℂ) • tmul ℂ (e₁ i) (e₂ i)) =
              if i = r ∧ i = s then (lam i : ℂ) else 0 := by
          intro i
          rw [inner_smul_right, inner_tmul, orthonormal_iff_ite.mp he₁ r i,
            orthonormal_iff_ite.mp he₂ s i]
          by_cases hri : r = i <;> by_cases hsi : s = i <;> simp [hri, hsi, eq_comm]
        simp_rw [hterm]
        by_cases hrs : r = s
        · subst hrs
          simp
        · have : ∀ i : Fin k, ¬ (i = r ∧ i = s) := fun i ⟨h1, h2⟩ ↦ hrs (h1.symm.trans h2)
          simp [hrs, this]
      have hinner2 :
          inner ℂ (tmul ℂ (e₁ r) (e₂ s)) Ψ =
            ∑ j : Fin m, inner ℂ (e₁ r) (u j) * inner ℂ (e₂ s) (v j) := by
        rw [huv, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_tmul]
      have hsum : ∑ j : Fin m, inner ℂ (e₁ r) (u j) * inner ℂ (e₂ s) (v j) =
          if r = s then (lam r : ℂ) else 0 := hinner2.symm.trans hinner
      calc ∑ j : Fin m, inner ℂ (e₁ r) (u j) * (inner ℂ (e₂ s) (v j) * (lam s : ℂ)⁻¹)
          = (∑ j : Fin m, inner ℂ (e₁ r) (u j) * inner ℂ (e₂ s) (v j)) * (lam s : ℂ)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (if r = s then (lam r : ℂ) else 0) * (lam s : ℂ)⁻¹ := by rw [hsum]
        _ = if r = s then 1 else 0 := by
            by_cases hrs : r = s
            · subst hrs
              have hne : (lam r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos r).ne'
              simp [mul_inv_cancel₀ hne]
            · simp [hrs]
    have hsurj : Function.Surjective B.mulVecLin := by
      intro x
      refine ⟨C.mulVecLin x, ?_⟩
      change B.mulVec (C.mulVec x) = x
      rw [Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]
    have hfin := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa only [Module.finrank_fin_fun] using hfin

private lemma isSchmidtDecomposition_reindex {Ψ : HilbertTensor ℂ H₁ H₂} {m k : ℕ}
    {lam : Fin m → ℝ} {e₁ : Fin m → H₁} {e₂ : Fin m → H₂}
    (h : IsSchmidtDecomposition Ψ lam e₁ e₂) (σ : Fin k ≃ Fin m) :
    IsSchmidtDecomposition Ψ (lam ∘ σ) (e₁ ∘ σ) (e₂ ∘ σ) := by
  rcases h with ⟨hpos, he₁, he₂, hΨ⟩
  refine ⟨fun i ↦ hpos (σ i), he₁.comp σ σ.injective, he₂.comp σ σ.injective, ?_⟩
  rw [hΨ]
  exact (Equiv.sum_comp σ fun i ↦ (lam i : ℂ) • tmul ℂ (e₁ i) (e₂ i)).symm

/-- Every vector of finite Schmidt rank `k` admits a Schmidt decomposition of length `k`. -/
theorem exists_isSchmidtDecomposition_of_schmidtRank_eq {Ψ : HilbertTensor ℂ H₁ H₂} {k : ℕ}
    (h : schmidtRank Ψ = k) :
    ∃ (lam : Fin k → ℝ) (e₁ : Fin k → H₁) (e₂ : Fin k → H₂),
      IsSchmidtDecomposition Ψ lam e₁ e₂ := by
  classical
  obtain ⟨u, v, hΨ⟩ := schmidtRank_le_coe_iff.mp h.le
  let U₁ : Submodule ℂ H₁ := Submodule.span ℂ (Set.range u)
  let U₂ : Submodule ℂ H₂ := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ U₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have : FiniteDimensional ℂ U₂ := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let n₁ : ℕ := Module.finrank ℂ U₁
  let n₂ : ℕ := Module.finrank ℂ U₂
  let b₁ : OrthonormalBasis (Fin n₁) ℂ U₁ := stdOrthonormalBasis ℂ U₁
  let b₂ : OrthonormalBasis (Fin n₂) ℂ U₂ := stdOrthonormalBasis ℂ U₂
  have hb₁_orth : Orthonormal ℂ (fun p : Fin n₁ ↦ (b₁ p : H₁)) := by
    rw [orthonormal_iff_ite]
    intro p q
    exact orthonormal_iff_ite.mp b₁.orthonormal p q
  have hb₂_orth : Orthonormal ℂ (fun q : Fin n₂ ↦ (b₂ q : H₂)) := by
    rw [orthonormal_iff_ite]
    intro p q
    exact orthonormal_iff_ite.mp b₂.orthonormal p q
  have hu_exp : ∀ i : Fin k, u i = ∑ p : Fin n₁, inner ℂ (b₁ p : H₁) (u i) • (b₁ p : H₁) := by
    intro i
    have hmem : u i ∈ U₁ := Submodule.subset_span ⟨i, rfl⟩
    have hrepr := b₁.sum_repr' ⟨u i, hmem⟩
    have hcoe := congrArg (fun x : U₁ ↦ (x : H₁)) hrepr
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hcoe.symm
  have hv_exp : ∀ i : Fin k, v i = ∑ q : Fin n₂, inner ℂ (b₂ q : H₂) (v i) • (b₂ q : H₂) := by
    intro i
    have hmem : v i ∈ U₂ := Submodule.subset_span ⟨i, rfl⟩
    have hrepr := b₂.sum_repr' ⟨v i, hmem⟩
    have hcoe := congrArg (fun x : U₂ ↦ (x : H₂)) hrepr
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hcoe.symm
  let M : Matrix (Fin n₁) (Fin n₂) ℂ :=
    Matrix.of fun p q ↦ ∑ i : Fin k, inner ℂ (b₁ p : H₁) (u i) * inner ℂ (b₂ q : H₂) (v i)
  have hΨM : Ψ = ∑ p : Fin n₁, ∑ q : Fin n₂, M p q • tmul ℂ (b₁ p : H₁) (b₂ q : H₂) := by
    rw [hΨ]
    have hstep : ∀ i : Fin k, tmul ℂ (u i) (v i) =
        ∑ p : Fin n₁, ∑ q : Fin n₂,
          (inner ℂ (b₁ p : H₁) (u i) * inner ℂ (b₂ q : H₂) (v i)) •
            tmul ℂ (b₁ p : H₁) (b₂ q : H₂) := by
      intro i
      conv_lhs => rw [hu_exp i, hv_exp i]
      rw [tmul_sum_left]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [tmul_sum_right]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_tmul', tmul_smul, smul_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_smul]
    rfl
  let A : Matrix (Fin n₁) (Fin n₁) ℂ := M * Mᴴ
  have hA : A.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  let w : OrthonormalBasis (Fin n₁) ℂ (EuclideanSpace ℂ (Fin n₁)) := hA.eigenvectorBasis
  let e₁' : Fin n₁ → H₁ := fun r ↦ ∑ p : Fin n₁, (w r).ofLp p • (b₁ p : H₁)
  let z : Fin n₁ → H₂ :=
    fun r ↦ ∑ q : Fin n₂, (∑ p : Fin n₁, star ((w r).ofLp p) * M p q) • (b₂ q : H₂)
  have he₁'_orth : Orthonormal ℂ e₁' := by
    rw [orthonormal_iff_ite]
    intro r s
    simp only [e₁', sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp hb₁_orth, mul_ite, mul_one, mul_zero]
    have hw := orthonormal_iff_ite.mp w.orthonormal r s
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hw
  have hz_inner : ∀ r s : Fin n₁, inner ℂ (z r) (z s) =
      if s = r then (hA.eigenvalues r : ℂ) else 0 := by
    intro r s
    have h1 : inner ℂ (z r) (z s) =
        ∑ q : Fin n₂, star (∑ p : Fin n₁, star ((w r).ofLp p) * M p q) *
          (∑ p' : Fin n₁, star ((w s).ofLp p') * M p' q) := by
      simp only [z, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hb₂_orth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [starRingEnd_apply, mul_comm]
    have h2 : ∑ q : Fin n₂, star (∑ p : Fin n₁, star ((w r).ofLp p) * M p q) *
          (∑ p' : Fin n₁, star ((w s).ofLp p') * M p' q) =
        ∑ p' : Fin n₁, star ((w s).ofLp p') * ((A *ᵥ (w r).ofLp) p') := by
      have hterm : ∀ q : Fin n₂,
          star (∑ p : Fin n₁, star ((w r).ofLp p) * M p q) *
            (∑ p' : Fin n₁, star ((w s).ofLp p') * M p' q) =
          ∑ p : Fin n₁, ∑ p' : Fin n₁,
            star ((w s).ofLp p') * (M p' q * star (M p q) * (w r).ofLp p) := by
        intro q
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [star_mul, star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ by ring
      simp_rw [hterm]
      calc ∑ q : Fin n₂, ∑ p : Fin n₁, ∑ p' : Fin n₁,
              star ((w s).ofLp p') * (M p' q * star (M p q) * (w r).ofLp p)
          = ∑ p : Fin n₁, ∑ q : Fin n₂, ∑ p' : Fin n₁,
              star ((w s).ofLp p') * (M p' q * star (M p q) * (w r).ofLp p) :=
            Finset.sum_comm
        _ = ∑ p : Fin n₁, ∑ p' : Fin n₁, ∑ q : Fin n₂,
              star ((w s).ofLp p') * (M p' q * star (M p q) * (w r).ofLp p) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p' : Fin n₁, ∑ p : Fin n₁, ∑ q : Fin n₂,
              star ((w s).ofLp p') * (M p' q * star (M p q) * (w r).ofLp p) :=
            Finset.sum_comm
        _ = ∑ p' : Fin n₁, star ((w s).ofLp p') * ((A *ᵥ (w r).ofLp) p') := by
            refine Finset.sum_congr rfl fun p' _ ↦ ?_
            simp only [A, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2]
    have heig : A *ᵥ (w r).ofLp = (hA.eigenvalues r : ℂ) • (w r).ofLp := by
      simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis r
    rw [heig]
    have h3 : ∑ p' : Fin n₁, star ((w s).ofLp p') * (((hA.eigenvalues r : ℂ) • (w r).ofLp) p') =
        (hA.eigenvalues r : ℂ) * inner ℂ (w s) (w r) := by
      simp only [Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        Finset.mul_sum, starRingEnd_apply]
      refine Finset.sum_congr rfl fun p' _ ↦ by ring
    rw [h3, orthonormal_iff_ite.mp w.orthonormal s r]
    split_ifs <;> simp
  have hunitary : ∀ p p' : Fin n₁,
      ∑ r : Fin n₁, (w r).ofLp p * star ((w r).ofLp p') = if p = p' then 1 else 0 := by
    intro p p'
    let ep : EuclideanSpace ℂ (Fin n₁) := EuclideanSpace.single p (1 : ℂ)
    let ep' : EuclideanSpace ℂ (Fin n₁) := EuclideanSpace.single p' (1 : ℂ)
    have hrepr : inner ℂ ep ep' = ∑ r : Fin n₁, inner ℂ ep (w r) * inner ℂ (w r) ep' := by
      conv_lhs => rw [← w.sum_repr' ep']
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    have hlhs : inner ℂ ep ep' = if p = p' then 1 else 0 :=
      orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n₁)) p p'
    have hrhs : ∀ r : Fin n₁,
        inner ℂ ep (w r) * inner ℂ (w r) ep' = (w r).ofLp p * star ((w r).ofLp p') := by
      intro r
      have h1 : inner ℂ ep (w r) = (w r).ofLp p := by
        simpa [ep] using EuclideanSpace.inner_single_left p (1 : ℂ) (w r)
      have h2 : inner ℂ (w r) ep' = star ((w r).ofLp p') := by
        dsimp only [ep']
        rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply]
      rw [h1, h2]
    rw [← hlhs, hrepr]
    refine Finset.sum_congr rfl fun r _ ↦ (hrhs r).symm
  have hΨz : Ψ = ∑ r : Fin n₁, tmul ℂ (e₁' r) (z r) := by
    symm
    have hexp : ∀ r : Fin n₁, tmul ℂ (e₁' r) (z r) =
        ∑ p : Fin n₁, ∑ q : Fin n₂, ∑ p' : Fin n₁,
          ((w r).ofLp p * star ((w r).ofLp p') * M p' q) • tmul ℂ (b₁ p : H₁) (b₂ q : H₂) := by
      intro r
      simp only [e₁', z]
      rw [tmul_sum_left]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [tmul_sum_right]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_tmul', tmul_smul, smul_smul, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      ring_nf
    simp_rw [hexp]
    rw [Finset.sum_comm, hΨM]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    have hpull : ∀ p' : Fin n₁,
        ∑ r : Fin n₁,
            ((w r).ofLp p * star ((w r).ofLp p') * M p' q) • tmul ℂ (b₁ p : H₁) (b₂ q : H₂) =
          ((if p = p' then (1 : ℂ) else 0) * M p' q) • tmul ℂ (b₁ p : H₁) (b₂ q : H₂) := by
      intro p'
      rw [← Finset.sum_smul, ← Finset.sum_mul, hunitary p p']
    simp_rw [hpull]
    simp
  let S : Finset (Fin n₁) := Finset.univ.filter fun r ↦ z r ≠ 0
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let lamS : Fin S.card → ℝ := fun i ↦ ‖z (eS i).1‖
  let e₁S : Fin S.card → H₁ := fun i ↦ e₁' (eS i).1
  let e₂S : Fin S.card → H₂ := fun i ↦ ((‖z (eS i).1‖⁻¹ : ℝ) : ℂ) • z (eS i).1
  have hS_decomp : IsSchmidtDecomposition Ψ lamS e₁S e₂S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact norm_pos_iff.mpr (Finset.mem_filter.mp (eS i).2).2
    · exact he₁'_orth.comp (fun i ↦ (eS i).1)
        (Subtype.coe_injective.comp eS.injective)
    · rw [orthonormal_iff_ite]
      intro i j
      simp only [e₂S, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hz_inner]
      by_cases hij : i = j
      · subst hij
        have hne : z (eS i).1 ≠ 0 := (Finset.mem_filter.mp (eS i).2).2
        have hnorm_pos : 0 < ‖z (eS i).1‖ := norm_pos_iff.mpr hne
        have heig_eq : (hA.eigenvalues (eS i).1 : ℂ) = ((‖z (eS i).1‖ ^ 2 : ℝ) : ℂ) := by
          have hz_self := hz_inner (eS i).1 (eS i).1
          simp only [↓reduceIte] at hz_self
          rw [← hz_self, inner_self_eq_norm_sq_to_K]
          norm_cast
        simp only [↓reduceIte, heig_eq]
        have hneC : (‖z (eS i).1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        push_cast
        field_simp [hneC]
      · have hne_idx : (eS j).1 ≠ (eS i).1 := fun heq ↦
          hij (eS.injective (Subtype.ext heq)).symm
        simp [hij, hne_idx]
    · rw [hΨz]
      have hfilter : ∑ r : Fin n₁, tmul ℂ (e₁' r) (z r) =
          ∑ r ∈ S, tmul ℂ (e₁' r) (z r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro r _ hr
        have hz0 : z r = 0 := by
          by_contra hne
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
        simp [hz0]
      rw [hfilter, ← Finset.sum_coe_sort S (fun r ↦ tmul ℂ (e₁' r) (z r)),
        ← Equiv.sum_comp eS (fun r : S ↦ tmul ℂ (e₁' r.1) (z r.1))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : z (eS i).1 ≠ 0 := (Finset.mem_filter.mp (eS i).2).2
      have hnorm_ne : (‖z (eS i).1‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
      simp only [lamS, e₁S, e₂S, tmul_smul, smul_smul]
      have hmul : (‖z (eS i).1‖ : ℂ) * ((‖z (eS i).1‖⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast
        exact mul_inv_cancel₀ hnorm_ne
      rw [hmul, one_smul]
  have hcard : S.card = k := by
    have hrank : (S.card : ℕ∞) = (k : ℕ∞) := hS_decomp.schmidtRank_eq.symm.trans h
    exact Nat.cast_injective hrank
  exact ⟨lamS ∘ finCongr hcard.symm, e₁S ∘ finCongr hcard.symm, e₂S ∘ finCongr hcard.symm,
    isSchmidtDecomposition_reindex hS_decomp (finCongr hcard.symm)⟩

end SchmidtDecomposition

/-! ### Functoriality, local isometries, and finite-dimensional bounds -/

section FunctorialityAndBounds

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

/-- Applying a bounded product operator `mapL S T` cannot increase Schmidt rank. -/
theorem schmidtRank_mapL_le (S : H₁ →L[ℂ] K₁) (T : H₂ →L[ℂ] K₂)
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (mapL S T Ψ) ≤ schmidtRank Ψ := by
  rw [schmidtRank_def Ψ]
  refine le_sInf ?_
  rintro n ⟨k, u, v, rfl, hΨ⟩
  refine schmidtRank_le_coe_iff.mpr ⟨fun i ↦ S (u i), fun i ↦ T (v i), ?_⟩
  rw [hΨ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mapL_tmul]

/-- Local isometries `V₁, V₂` (satisfying `V₁.adjoint.comp V₁ = 1` and `V₂.adjoint.comp V₂ = 1`)
preserve Schmidt rank under `mapL V₁ V₂`. -/
theorem schmidtRank_mapL_of_isometry [CompleteSpace H₁] [CompleteSpace H₂]
    [CompleteSpace K₁] [CompleteSpace K₂]
    {V₁ : H₁ →L[ℂ] K₁} {V₂ : H₂ →L[ℂ] K₂}
    (hV₁ : V₁.adjoint.comp V₁ = 1) (hV₂ : V₂.adjoint.comp V₂ = 1)
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (mapL V₁ V₂ Ψ) = schmidtRank Ψ := by
  refine le_antisymm (schmidtRank_mapL_le V₁ V₂ Ψ) ?_
  calc schmidtRank Ψ
      = schmidtRank (mapL (V₁.adjoint.comp V₁) (V₂.adjoint.comp V₂) Ψ) := by
        rw [hV₁, hV₂, mapL_one_one]; rfl
    _ = schmidtRank (mapL V₁.adjoint V₂.adjoint (mapL V₁ V₂ Ψ)) := by
        rw [mapL_comp]; rfl
    _ ≤ schmidtRank (mapL V₁ V₂ Ψ) := schmidtRank_mapL_le V₁.adjoint V₂.adjoint _

private lemma schmidtRank_congrIsometry_le (U : H₁ ≃ₗᵢ[ℂ] K₁) (V : H₂ ≃ₗᵢ[ℂ] K₂)
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (congrIsometry U V Ψ) ≤ schmidtRank Ψ := by
  have hEq : congrIsometry U V Ψ = mapL (U : H₁ →L[ℂ] K₁) (V : H₂ →L[ℂ] K₂) Ψ :=
    DFunLike.congr_fun (toContinuousLinearMap_congrIsometry U V) Ψ
  rw [hEq]
  exact schmidtRank_mapL_le _ _ Ψ

/-- Isometric equivalences on the tensor factors preserve Schmidt rank. -/
@[simp, grind =]
theorem schmidtRank_congrIsometry (U : H₁ ≃ₗᵢ[ℂ] K₁) (V : H₂ ≃ₗᵢ[ℂ] K₂)
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (congrIsometry U V Ψ) = schmidtRank Ψ := by
  refine le_antisymm (schmidtRank_congrIsometry_le U V Ψ) ?_
  calc schmidtRank Ψ
      = schmidtRank (congrIsometry U.symm V.symm (congrIsometry U V Ψ)) := by
        rw [← congrIsometry_symm, LinearIsometryEquiv.symm_apply_apply]
    _ ≤ schmidtRank (congrIsometry U V Ψ) := schmidtRank_congrIsometry_le U.symm V.symm _

private lemma schmidtRank_commIsometry_le (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (commIsometry ℂ H₁ H₂ Ψ) ≤ schmidtRank Ψ := by
  rw [schmidtRank_def Ψ]
  refine le_sInf ?_
  rintro n ⟨k, u, v, rfl, hΨ⟩
  refine schmidtRank_le_coe_iff.mpr ⟨v, u, ?_⟩
  rw [hΨ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [commIsometry_tmul]

/-- Swapping the two tensor factors via `commIsometry` preserves Schmidt rank. -/
@[simp, grind =]
theorem schmidtRank_commIsometry (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (commIsometry ℂ H₁ H₂ Ψ) = schmidtRank Ψ := by
  refine le_antisymm (schmidtRank_commIsometry_le Ψ) ?_
  calc schmidtRank Ψ
      = schmidtRank (commIsometry ℂ H₂ H₁ (commIsometry ℂ H₁ H₂ Ψ)) := by
        rw [commIsometry_commIsometry]
    _ ≤ schmidtRank (commIsometry ℂ H₁ H₂ Ψ) := schmidtRank_commIsometry_le _

/-- If `H₁` is finite-dimensional and `H₂` is complete, every vector in `HilbertTensor ℂ H₁ H₂`
has Schmidt rank at most `Module.finrank ℂ H₁`. -/
theorem schmidtRank_le_finrank_left [FiniteDimensional ℂ H₁] [CompleteSpace H₂]
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank Ψ ≤ Module.finrank ℂ H₁ := by
  let n : ℕ := Module.finrank ℂ H₁
  let b : OrthonormalBasis (Fin n) ℂ H₁ := stdOrthonormalBasis ℂ H₁
  let proj : Fin n → HilbertTensor ℂ H₁ H₂ →L[ℂ] H₂ := fun i ↦
    (lidIsometry ℂ H₂ : HilbertTensor ℂ ℂ H₂ →L[ℂ] H₂) ∘L mapL (innerSL ℂ (b i)) (.id ℂ H₂)
  let R : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
    ∑ i : Fin n, (tmulRight ℂ (b i)).comp (proj i)
  have hR : R = .id ℂ (HilbertTensor ℂ H₁ H₂) := by
    refine hom_ext fun x y ↦ ?_
    have hproj : ∀ i : Fin n, proj i (tmul ℂ x y) = inner ℂ (b i) x • y := fun i ↦ by
      change lidIsometry ℂ H₂ (mapL (innerSL ℂ (b i)) (.id ℂ H₂) (tmul ℂ x y)) = _
      rw [mapL_tmul, innerSL_apply_apply, ContinuousLinearMap.id_apply, lidIsometry_tmul]
    simp only [R, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      tmulRight_apply, hproj, ContinuousLinearMap.id_apply]
    calc ∑ i : Fin n, tmul ℂ (b i) (inner ℂ (b i) x • y)
        = ∑ i : Fin n, tmul ℂ (inner ℂ (b i) x • b i) y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_tmul]
      _ = tmul ℂ (∑ i : Fin n, inner ℂ (b i) x • b i) y := (tmul_sum_left _ _ _).symm
      _ = tmul ℂ x y := by rw [b.sum_repr' x]
  refine schmidtRank_le_coe_iff.mpr ⟨fun i ↦ b i, fun i ↦ proj i Ψ, ?_⟩
  have hΨ : R Ψ = Ψ := by rw [hR]; rfl
  simpa [R, FunLike.coe_sum, Finset.sum_apply] using hΨ.symm

/-- If `H₁` is complete and `H₂` is finite-dimensional, every vector in `HilbertTensor ℂ H₁ H₂`
has Schmidt rank at most `Module.finrank ℂ H₂`. -/
theorem schmidtRank_le_finrank_right [CompleteSpace H₁] [FiniteDimensional ℂ H₂]
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank Ψ ≤ Module.finrank ℂ H₂ := by
  rw [← schmidtRank_commIsometry Ψ]
  exact schmidtRank_le_finrank_left (commIsometry ℂ H₁ H₂ Ψ)

end FunctorialityAndBounds

/-! ### Canonical middle-two tensor swap isometry and multiplicativity of Schmidt rank -/

section TensorSwap

variable {𝕜 H₁ H₂ K₁ K₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace 𝕜 K₂]

/-- Helper isometry swapping the first two factors of a right-associated triple:
`x₂ ⊗ (y₁ ⊗ y₂) ↦ y₁ ⊗ (x₂ ⊗ y₂)`. -/
private noncomputable def swapLeftTriple :
    HilbertTensor 𝕜 H₂ (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
      HilbertTensor 𝕜 K₁ (HilbertTensor 𝕜 H₂ K₂) :=
  ((assocIsometry 𝕜 H₂ K₁ K₂).symm.trans
    (congrIsometry (commIsometry 𝕜 H₂ K₁) (.refl 𝕜 K₂))).trans
      (assocIsometry 𝕜 K₁ H₂ K₂)

private lemma swapLeftTriple_tmul (x₂ : H₂) (y₁ : K₁) (y₂ : K₂) :
    (swapLeftTriple : HilbertTensor 𝕜 H₂ (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
      HilbertTensor 𝕜 K₁ (HilbertTensor 𝕜 H₂ K₂)) (tmul 𝕜 x₂ (tmul 𝕜 y₁ y₂)) =
      tmul 𝕜 y₁ (tmul 𝕜 x₂ y₂) := by
  simp [swapLeftTriple]

/-- Canonical unitary rearrangement exchanging the middle two tensor factors:
`(x₁ ⊗ x₂) ⊗ (y₁ ⊗ y₂) ↦ (x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)`. -/
noncomputable def swapMiddleIsometry :
    HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
      HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ K₁) (HilbertTensor 𝕜 H₂ K₂) :=
  ((assocIsometry 𝕜 H₁ H₂ (HilbertTensor 𝕜 K₁ K₂)).trans
    (congrIsometry (.refl 𝕜 H₁) swapLeftTriple)).trans
      (assocIsometry 𝕜 H₁ K₁ (HilbertTensor 𝕜 H₂ K₂)).symm

/-- Definitional unfolding of `swapMiddleIsometry` in terms of `assocIsometry`, `congrIsometry`,
and `commIsometry`. -/
theorem swapMiddleIsometry_def :
    (swapMiddleIsometry :
      HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
        HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ K₁) (HilbertTensor 𝕜 H₂ K₂)) =
      ((assocIsometry 𝕜 H₁ H₂ (HilbertTensor 𝕜 K₁ K₂)).trans
        (congrIsometry (.refl 𝕜 H₁)
          (((assocIsometry 𝕜 H₂ K₁ K₂).symm.trans
            (congrIsometry (commIsometry 𝕜 H₂ K₁) (.refl 𝕜 K₂))).trans
              (assocIsometry 𝕜 K₁ H₂ K₂)))).trans
        (assocIsometry 𝕜 H₁ K₁ (HilbertTensor 𝕜 H₂ K₂)).symm := by rfl

/-- Action of `swapMiddleIsometry` on pure tensors:
`(x₁ ⊗ x₂) ⊗ (y₁ ⊗ y₂) ↦ (x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)`. -/
@[simp, grind =]
theorem swapMiddleIsometry_tmul (x₁ : H₁) (x₂ : H₂) (y₁ : K₁) (y₂ : K₂) :
    swapMiddleIsometry (tmul 𝕜 (tmul 𝕜 x₁ x₂) (tmul 𝕜 y₁ y₂)) =
      tmul 𝕜 (tmul 𝕜 x₁ y₁) (tmul 𝕜 x₂ y₂) := by
  have h1 : assocIsometry 𝕜 H₁ H₂ (HilbertTensor 𝕜 K₁ K₂)
      (tmul 𝕜 (tmul 𝕜 x₁ x₂) (tmul 𝕜 y₁ y₂)) = tmul 𝕜 x₁ (tmul 𝕜 x₂ (tmul 𝕜 y₁ y₂)) :=
    assocIsometry_tmul x₁ x₂ (tmul 𝕜 y₁ y₂)
  have h2 : congrIsometry (.refl 𝕜 H₁) (swapLeftTriple (𝕜 := 𝕜) (H₂ := H₂) (K₁ := K₁) (K₂ := K₂))
      (tmul 𝕜 x₁ (tmul 𝕜 x₂ (tmul 𝕜 y₁ y₂))) = tmul 𝕜 x₁ (tmul 𝕜 y₁ (tmul 𝕜 x₂ y₂)) := by
    simp [congrIsometry_tmul, swapLeftTriple_tmul]
  have h3 : (assocIsometry 𝕜 H₁ K₁ (HilbertTensor 𝕜 H₂ K₂)).symm
      (tmul 𝕜 x₁ (tmul 𝕜 y₁ (tmul 𝕜 x₂ y₂))) = tmul 𝕜 (tmul 𝕜 x₁ y₁) (tmul 𝕜 x₂ y₂) :=
    assocIsometry_symm_tmul x₁ y₁ (tmul 𝕜 x₂ y₂)
  dsimp only [swapMiddleIsometry, LinearIsometryEquiv.trans_apply]
  rw [h1, h2, h3]

private lemma isometryEquiv_ext_pair {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    {e₁ e₂ : HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜] M}
    (h : ∀ (x₁ : H₁) (x₂ : H₂) (y₁ : K₁) (y₂ : K₂),
      e₁ (tmul 𝕜 (tmul 𝕜 x₁ x₂) (tmul 𝕜 y₁ y₂)) =
        e₂ (tmul 𝕜 (tmul 𝕜 x₁ x₂) (tmul 𝕜 y₁ y₂))) :
    e₁ = e₂ := by
  have hc :
      e₁.toLinearIsometry.toContinuousLinearMap = e₂.toLinearIsometry.toContinuousLinearMap := by
    refine hom_ext fun u v ↦ ?_
    have hv : (e₁.toLinearIsometry.toContinuousLinearMap.comp (tmulRight 𝕜 u)) =
        (e₂.toLinearIsometry.toContinuousLinearMap.comp (tmulRight 𝕜 u)) := by
      refine hom_ext fun y₁ y₂ ↦ ?_
      have hu : (e₁.toLinearIsometry.toContinuousLinearMap.comp (tmulLeft 𝕜 (tmul 𝕜 y₁ y₂))) =
          (e₂.toLinearIsometry.toContinuousLinearMap.comp (tmulLeft 𝕜 (tmul 𝕜 y₁ y₂))) := by
        refine hom_ext fun x₁ x₂ ↦ ?_
        simpa using h x₁ x₂ y₁ y₂
      simpa using DFunLike.congr_fun hu u
    simpa using DFunLike.congr_fun hv v
  ext w
  exact DFunLike.congr_fun hc w

/-- `swapMiddleIsometry` is its own inverse. -/
@[simp, grind =]
theorem swapMiddleIsometry_symm :
    (swapMiddleIsometry :
      HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
        HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ K₁) (HilbertTensor 𝕜 H₂ K₂)).symm =
      swapMiddleIsometry := by
  refine isometryEquiv_ext_pair fun x₁ y₁ x₂ y₂ ↦ ?_
  apply (swapMiddleIsometry :
    HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
      HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ K₁) (HilbertTensor 𝕜 H₂ K₂)).injective
  simp

/-- Pointwise involutivity of `swapMiddleIsometry`. -/
@[simp, grind =]
theorem swapMiddleIsometry_swapMiddleIsometry
    (w : HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂)) :
    swapMiddleIsometry (swapMiddleIsometry w) = w := by
  simpa [swapMiddleIsometry_symm] using
    (swapMiddleIsometry :
      HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂) ≃ₗᵢ[𝕜]
        HilbertTensor 𝕜 (HilbertTensor 𝕜 H₁ K₁) (HilbertTensor 𝕜 H₂ K₂)).symm_apply_apply w

private lemma swapMiddleIsometry_comm_tmul
    (Ψ₁ : HilbertTensor 𝕜 H₁ H₂) (Ψ₂ : HilbertTensor 𝕜 K₁ K₂) :
    congrIsometry (commIsometry 𝕜 K₁ H₁) (commIsometry 𝕜 K₂ H₂)
      (swapMiddleIsometry (tmul 𝕜 Ψ₂ Ψ₁)) =
      swapMiddleIsometry (tmul 𝕜 Ψ₁ Ψ₂) := by
  have hEq :
      ((commIsometry 𝕜 (HilbertTensor 𝕜 H₁ H₂) (HilbertTensor 𝕜 K₁ K₂)).trans
        swapMiddleIsometry).trans
          (congrIsometry (commIsometry 𝕜 K₁ H₁) (commIsometry 𝕜 K₂ H₂)) =
        swapMiddleIsometry := by
    refine isometryEquiv_ext_pair fun x₁ x₂ y₁ y₂ ↦ ?_
    simp
  simpa using DFunLike.congr_fun hEq (tmul 𝕜 Ψ₁ Ψ₂)

end TensorSwap

section Multiplicativity

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

omit [CompleteSpace K₁] [CompleteSpace K₂] in
private lemma schmidtRank_le_swapMiddleIsometry_tmul_left
    {Ψ₁ : HilbertTensor ℂ H₁ H₂} {Ψ₂ : HilbertTensor ℂ K₁ K₂} (hΨ₂ : Ψ₂ ≠ 0) :
    schmidtRank Ψ₁ ≤ schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) := by
  have hex : ∃ (y₁ : K₁) (y₂ : K₂), inner ℂ (tmul ℂ y₁ y₂) Ψ₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΨ₂
    refine ext_inner_tmul_left fun y₁ y₂ ↦ ?_
    simpa using hall y₁ y₂
  obtain ⟨y₁, y₂, hc⟩ := hex
  let P₁ : HilbertTensor ℂ H₁ K₁ →L[ℂ] H₁ :=
    (ridIsometry ℂ H₁ : HilbertTensor ℂ H₁ ℂ →L[ℂ] H₁) ∘L mapL (.id ℂ H₁) (innerSL ℂ y₁)
  let P₂ : HilbertTensor ℂ H₂ K₂ →L[ℂ] H₂ :=
    (ridIsometry ℂ H₂ : HilbertTensor ℂ H₂ ℂ →L[ℂ] H₂) ∘L mapL (.id ℂ H₂) (innerSL ℂ y₂)
  have hP₁ : ∀ (x₁ : H₁) (z₁ : K₁), P₁ (tmul ℂ x₁ z₁) = inner ℂ y₁ z₁ • x₁ := fun x₁ z₁ ↦ by
    change ridIsometry ℂ H₁ (mapL (.id ℂ H₁) (innerSL ℂ y₁) (tmul ℂ x₁ z₁)) = _
    rw [mapL_tmul, ContinuousLinearMap.id_apply, innerSL_apply_apply, ridIsometry_tmul]
  have hP₂ : ∀ (x₂ : H₂) (z₂ : K₂), P₂ (tmul ℂ x₂ z₂) = inner ℂ y₂ z₂ • x₂ := fun x₂ z₂ ↦ by
    change ridIsometry ℂ H₂ (mapL (.id ℂ H₂) (innerSL ℂ y₂) (tmul ℂ x₂ z₂)) = _
    rw [mapL_tmul, ContinuousLinearMap.id_apply, innerSL_apply_apply, ridIsometry_tmul]
  let swapL :
      HilbertTensor ℂ (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ K₁ K₂) →L[ℂ]
        HilbertTensor ℂ (HilbertTensor ℂ H₁ K₁) (HilbertTensor ℂ H₂ K₂) :=
    (swapMiddleIsometry :
      HilbertTensor ℂ (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ K₁ K₂) ≃ₗᵢ[ℂ]
        HilbertTensor ℂ (HilbertTensor ℂ H₁ K₁) (HilbertTensor ℂ H₂ K₂))
  have hcontract : mapL P₁ P₂ (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) =
      inner ℂ (tmul ℂ y₁ y₂) Ψ₂ • Ψ₁ := by
    let F : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
      (mapL P₁ P₂).comp (swapL.comp (tmulLeft ℂ Ψ₂))
    let G : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
      inner ℂ (tmul ℂ y₁ y₂) Ψ₂ • .id ℂ (HilbertTensor ℂ H₁ H₂)
    have hFG : F = G := by
      refine hom_ext fun x₁ x₂ ↦ ?_
      let F₂ : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
        (mapL P₁ P₂).comp (swapL.comp (tmulRight ℂ (tmul ℂ x₁ x₂)))
      let G₂ : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
        (innerSL ℂ (tmul ℂ y₁ y₂)).smulRight (tmul ℂ x₁ x₂)
      have hFG₂ : F₂ = G₂ := by
        refine hom_ext fun z₁ z₂ ↦ ?_
        have hswap : swapL (tmul ℂ (tmul ℂ x₁ x₂) (tmul ℂ z₁ z₂)) =
            tmul ℂ (tmul ℂ x₁ z₁) (tmul ℂ x₂ z₂) := swapMiddleIsometry_tmul x₁ x₂ z₁ z₂
        simp only [F₂, G₂, ContinuousLinearMap.comp_apply, tmulRight_apply, hswap,
          mapL_tmul, hP₁, hP₂, smul_tmul', tmul_smul, smul_smul,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_tmul]
        rw [mul_comm]
      simpa only [F, G, F₂, G₂, ContinuousLinearMap.comp_apply, tmulLeft_apply, tmulRight_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] using DFunLike.congr_fun hFG₂ Ψ₂
    have hval := DFunLike.congr_fun hFG Ψ₁
    simp only [F, G, ContinuousLinearMap.comp_apply, tmulLeft_apply,
      smul_apply, ContinuousLinearMap.id_apply] at hval
    exact hval
  calc schmidtRank Ψ₁
      = schmidtRank (inner ℂ (tmul ℂ y₁ y₂) Ψ₂ • Ψ₁) :=
        (schmidtRank_smul_of_ne_zero hc Ψ₁).symm
    _ = schmidtRank (mapL P₁ P₂ (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂))) := by rw [hcontract]
    _ ≤ schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) := schmidtRank_mapL_le P₁ P₂ _

/-- Multiplicativity of Schmidt rank across tensor products on complete Hilbert spaces:
`schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) = schmidtRank Ψ₁ * schmidtRank Ψ₂`. -/
theorem schmidtRank_swapMiddleIsometry_tmul
    (Ψ₁ : HilbertTensor ℂ H₁ H₂) (Ψ₂ : HilbertTensor ℂ K₁ K₂) :
    schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) = schmidtRank Ψ₁ * schmidtRank Ψ₂ := by
  by_cases hΨ₁ : Ψ₁ = 0
  · subst hΨ₁; simp
  by_cases hΨ₂ : Ψ₂ = 0
  · subst hΨ₂; simp
  by_cases h1 : schmidtRank Ψ₁ = ⊤
  · have h2ne : schmidtRank Ψ₂ ≠ 0 := by
      simpa [schmidtRank_eq_zero_iff] using hΨ₂
    have htop : schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) = ⊤ :=
      top_le_iff.mp (h1 ▸ schmidtRank_le_swapMiddleIsometry_tmul_left hΨ₂)
    rw [htop, h1, ENat.top_mul h2ne]
  by_cases h2 : schmidtRank Ψ₂ = ⊤
  · have h1ne : schmidtRank Ψ₁ ≠ 0 := by
      simpa [schmidtRank_eq_zero_iff] using hΨ₁
    have hcomm : schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) =
        schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₂ Ψ₁)) := by
      rw [← swapMiddleIsometry_comm_tmul, schmidtRank_congrIsometry]
    have htop : schmidtRank (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) = ⊤ := by
      rw [hcomm]
      exact top_le_iff.mp (h2 ▸ schmidtRank_le_swapMiddleIsometry_tmul_left hΨ₁)
    rw [htop, h2, ENat.mul_top h1ne]
  lift schmidtRank Ψ₁ to ℕ using h1 with k₁ hk₁
  lift schmidtRank Ψ₂ to ℕ using h2 with k₂ hk₂
  obtain ⟨lam₁, e₁, f₁, hD₁⟩ := exists_isSchmidtDecomposition_of_schmidtRank_eq hk₁.symm
  obtain ⟨lam₂, e₂, f₂, hD₂⟩ := exists_isSchmidtDecomposition_of_schmidtRank_eq hk₂.symm
  rcases hD₁ with ⟨hpos₁, he₁, hf₁, hsum₁⟩
  rcases hD₂ with ⟨hpos₂, he₂, hf₂, hsum₂⟩
  let σ : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  let lam : Fin (k₁ * k₂) → ℝ := fun r ↦ lam₁ (σ r).1 * lam₂ (σ r).2
  let E₁ : Fin (k₁ * k₂) → HilbertTensor ℂ H₁ K₁ := fun r ↦ tmul ℂ (e₁ (σ r).1) (e₂ (σ r).2)
  let E₂ : Fin (k₁ * k₂) → HilbertTensor ℂ H₂ K₂ := fun r ↦ tmul ℂ (f₁ (σ r).1) (f₂ (σ r).2)
  have hD : IsSchmidtDecomposition (swapMiddleIsometry (tmul ℂ Ψ₁ Ψ₂)) lam E₁ E₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      exact mul_pos (hpos₁ _) (hpos₂ _)
    · exact (orthonormal_tmul_prod he₁ he₂).comp σ σ.injective
    · exact (orthonormal_tmul_prod hf₁ hf₂).comp σ σ.injective
    · rw [hsum₁, hsum₂, tmul_sum_left, map_sum]
      calc ∑ i : Fin k₁, swapMiddleIsometry
              (tmul ℂ ((lam₁ i : ℂ) • tmul ℂ (e₁ i) (f₁ i))
                (∑ j : Fin k₂, (lam₂ j : ℂ) • tmul ℂ (e₂ j) (f₂ j)))
          = ∑ i : Fin k₁, ∑ j : Fin k₂,
              ((lam₁ i * lam₂ j : ℝ) : ℂ) •
                tmul ℂ (tmul ℂ (e₁ i) (e₂ j)) (tmul ℂ (f₁ i) (f₂ j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [tmul_sum_right, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [smul_tmul', tmul_smul, map_smul, swapMiddleIsometry_tmul, smul_smul,
              Complex.ofReal_mul]
            rw [mul_comm]
        _ = ∑ p : Fin k₁ × Fin k₂,
              ((lam₁ p.1 * lam₂ p.2 : ℝ) : ℂ) •
                tmul ℂ (tmul ℂ (e₁ p.1) (e₂ p.2)) (tmul ℂ (f₁ p.1) (f₂ p.2)) :=
            (Fintype.sum_prod_type (fun p : Fin k₁ × Fin k₂ ↦
              ((lam₁ p.1 * lam₂ p.2 : ℝ) : ℂ) •
                tmul ℂ (tmul ℂ (e₁ p.1) (e₂ p.2)) (tmul ℂ (f₁ p.1) (f₂ p.2)))).symm
        _ = ∑ r : Fin (k₁ * k₂), (lam r : ℂ) • tmul ℂ (E₁ r) (E₂ r) :=
            (Equiv.sum_comp σ _).symm
  rw [hD.schmidtRank_eq, Nat.cast_mul]

end Multiplicativity

end HilbertTensor
