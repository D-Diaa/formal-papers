module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.TotalPositivity.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Finite Bipartite Dimer Models, Kasteleyn Correlation Kernel, and Spectral Bounds

Finite bipartite dimer models governed by a complex Kasteleyn matrix with uniform global phase,
Jacobi's complementary minor identity, Kenyon's determinantal edge-correlation formula, the
principal-minor identity for the restricted dimer correlation kernel, the modified characteristic
polynomial generating function, spectral bounds, trace reality, and a `Fin 2` non-vacuity witness.
All results are proved under standard Lean axioms.
-/

public section

open Finset Matrix Polynomial
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Finite bipartite dimer model and Kasteleyn phase condition -/

section DimerModel

/-- Matching weight $\prod_{b \in \iota} \nu(b, \sigma(b))$ of a perfect matching `σ`. -/
def dimerMatchingWeight {ι : Type*} [Fintype ι] (ν : ι → ι → ℝ) (σ : Equiv.Perm ι) : ℝ :=
  ∏ b : ι, ν b (σ b)

/-- Definitional unfolding of `dimerMatchingWeight`. -/
theorem dimerMatchingWeight_def {ι : Type*} [Fintype ι] (ν : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    dimerMatchingWeight ν σ = ∏ b : ι, ν b (σ b) := by rfl

/-- Nonnegative edge weights produce nonnegative matching weights. -/
theorem dimerMatchingWeight_nonneg {ι : Type*} [Fintype ι] {ν : ι → ι → ℝ}
    (hν : ∀ b w, 0 ≤ ν b w) (σ : Equiv.Perm ι) : 0 ≤ dimerMatchingWeight ν σ :=
  Finset.prod_nonneg fun b _ ↦ hν b (σ b)

/-- Restriction of a Kasteleyn matrix `K` to an edge collection `coll`, zeroing outside `coll`. -/
def restrictedKasteleyn {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℂ)
    (coll : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun b w ↦ if (b, w) ∈ coll then K b w else 0

/-- Definitional unfolding of `restrictedKasteleyn`. -/
theorem restrictedKasteleyn_def {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℂ)
    (coll : Finset (ι × ι)) :
    restrictedKasteleyn K coll = Matrix.of fun b w ↦ if (b, w) ∈ coll then K b w else 0 := by rfl

/-- Entrywise evaluation of `restrictedKasteleyn`. -/
@[simp] theorem restrictedKasteleyn_apply {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℂ)
    (coll : Finset (ι × ι)) (b w : ι) :
    restrictedKasteleyn K coll b w = if (b, w) ∈ coll then K b w else 0 := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partition function $Z(\nu) = \sum_{\sigma \in S(\iota)} \prod_b \nu(b, \sigma(b))$. -/
def dimerPartitionFunction (ν : ι → ι → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm ι, dimerMatchingWeight ν σ

/-- Definitional unfolding of `dimerPartitionFunction`. -/
theorem dimerPartitionFunction_def (ν : ι → ι → ℝ) :
    dimerPartitionFunction ν = ∑ σ : Equiv.Perm ι, dimerMatchingWeight ν σ := by rfl

/-- Probability weight of a single perfect matching `σ` under edge weights `ν`. -/
noncomputable def dimerMatchingProb (ν : ι → ι → ℝ) (σ : Equiv.Perm ι) : ℝ :=
  dimerMatchingWeight ν σ / dimerPartitionFunction ν

/-- Definitional unfolding of `dimerMatchingProb`. -/
theorem dimerMatchingProb_def (ν : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    dimerMatchingProb ν σ = dimerMatchingWeight ν σ / dimerPartitionFunction ν := by rfl

/-- Probability of an event `P` on perfect matchings under edge weights `ν`. -/
noncomputable def dimerEventProb (ν : ι → ι → ℝ) (P : Equiv.Perm ι → Prop) [DecidablePred P] : ℝ :=
  (∑ σ ∈ Finset.univ.filter P, dimerMatchingWeight ν σ) / dimerPartitionFunction ν

/-- Definitional unfolding of `dimerEventProb`. -/
theorem dimerEventProb_def (ν : ι → ι → ℝ) (P : Equiv.Perm ι → Prop) [DecidablePred P] :
    dimerEventProb ν P =
      (∑ σ ∈ Finset.univ.filter P, dimerMatchingWeight ν σ) / dimerPartitionFunction ν := by rfl

/-- Nonnegative edge weights produce a nonnegative partition function. -/
theorem dimerPartitionFunction_nonneg {ν : ι → ι → ℝ} (hν : ∀ b w, 0 ≤ ν b w) :
    0 ≤ dimerPartitionFunction ν := Finset.sum_nonneg fun σ _ ↦ dimerMatchingWeight_nonneg hν σ

/-- Every matching probability is nonnegative when weights are nonnegative. -/
theorem dimerMatchingProb_nonneg {ν : ι → ι → ℝ} (hν : ∀ b w, 0 ≤ ν b w) (σ : Equiv.Perm ι) :
    0 ≤ dimerMatchingProb ν σ :=
  div_nonneg (dimerMatchingWeight_nonneg hν σ) (dimerPartitionFunction_nonneg hν)

/-- Every event probability is nonnegative when weights are nonnegative. -/
theorem dimerEventProb_nonneg {ν : ι → ι → ℝ} (hν : ∀ b w, 0 ≤ ν b w)
    (P : Equiv.Perm ι → Prop) [DecidablePred P] : 0 ≤ dimerEventProb ν P :=
  div_nonneg (Finset.sum_nonneg fun σ _ ↦ dimerMatchingWeight_nonneg hν σ)
    (dimerPartitionFunction_nonneg hν)

/-- Every event probability is at most `1` when weights are nonnegative and `Z(ν) > 0`. -/
theorem dimerEventProb_le_one {ν : ι → ι → ℝ} (hν : ∀ b w, 0 ≤ ν b w)
    (hZ : 0 < dimerPartitionFunction ν) (P : Equiv.Perm ι → Prop) [DecidablePred P] :
    dimerEventProb ν P ≤ 1 := by
  rw [dimerEventProb_def, div_le_one hZ, dimerPartitionFunction_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun σ ↦ dimerMatchingWeight_nonneg hν σ

/-- Matching probabilities sum to `1` whenever the partition function is nonzero. -/
theorem sum_dimerMatchingProb_eq_one {ν : ι → ι → ℝ} (hZ : dimerPartitionFunction ν ≠ 0) :
    ∑ σ : Equiv.Perm ι, dimerMatchingProb ν σ = 1 := by
  simp_rw [dimerMatchingProb_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← dimerPartitionFunction_def, mul_inv_cancel₀ hZ]

/-- Kasteleyn phase condition: for every permutation `σ`, the signed product of entries of `K`
equals `exp (I * Φ₀)` times the dimer matching weight of `σ`. -/
def HasKasteleynPhase (ν : ι → ι → ℝ) (K : Matrix ι ι ℂ) (Φ₀ : ℝ) : Prop :=
  ∀ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ b : ι, K b (σ b) =
    Complex.exp (Complex.I * Φ₀) * (dimerMatchingWeight ν σ : ℂ)

/-- Definitional unfolding of `HasKasteleynPhase`. -/
theorem hasKasteleynPhase_def (ν : ι → ι → ℝ) (K : Matrix ι ι ℂ) (Φ₀ : ℝ) :
    HasKasteleynPhase ν K Φ₀ = (∀ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ b : ι, K b (σ b) =
      Complex.exp (Complex.I * Φ₀) * (dimerMatchingWeight ν σ : ℂ)) := by rfl

/-- Equivalence form of `HasKasteleynPhase`. -/
@[simp] theorem hasKasteleynPhase_iff {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ} :
    HasKasteleynPhase ν K Φ₀ ↔ ∀ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ b : ι, K b (σ b) =
      Complex.exp (Complex.I * Φ₀) * (dimerMatchingWeight ν σ : ℂ) := by rfl

/-- **Kasteleyn determinant formula**: `K.det = exp (I * Φ₀) * dimerPartitionFunction ν`. -/
theorem HasKasteleynPhase.det_eq {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) :
    K.det = Complex.exp (Complex.I * Φ₀) * (dimerPartitionFunction ν : ℂ) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ b : ι, K (σ b) b =
      Complex.exp (Complex.I * Φ₀) * (dimerMatchingWeight ν σ⁻¹ : ℂ) := fun σ ↦ by
    rw [Units.smul_def, zsmul_eq_mul, ← Equiv.Perm.sign_inv σ,
      Fintype.prod_equiv σ (fun b ↦ K (σ b) b) (fun b ↦ K b (σ⁻¹ b))
        fun b ↦ by rw [show σ⁻¹ (σ b) = b from σ.symm_apply_apply b]]
    exact hK σ⁻¹
  simp_rw [hterm]; rw [← Finset.mul_sum, dimerPartitionFunction_def, Complex.ofReal_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun _ ↦ rfl)

/-- Under `HasKasteleynPhase` and positive partition function, `K.det ≠ 0`. -/
theorem HasKasteleynPhase.det_ne_zero {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν) : K.det ≠ 0 := by
  rw [hK.det_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hZ.ne')

/-- Under `HasKasteleynPhase` and positive partition function, `IsUnit K.det`. -/
theorem HasKasteleynPhase.isUnit_det {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν) : IsUnit K.det :=
  isUnit_iff_ne_zero.mpr (hK.det_ne_zero hZ)

/-- **Modified-weight Kasteleyn formula**: scaling entries on `coll` by `t : ℂ` multiplies each
matching's weight by `t` raised to the number of matched edges belonging to `coll`. -/
theorem HasKasteleynPhase.det_add_sub_one_smul_restrictedKasteleyn
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (coll : Finset (ι × ι)) (t : ℂ) :
    (K + (t - 1) • restrictedKasteleyn K coll).det =
      Complex.exp (Complex.I * Φ₀) * ∑ σ : Equiv.Perm ι,
        t ^ (Finset.univ.filter fun b : ι ↦ (b, σ b) ∈ coll).card *
          (dimerMatchingWeight ν σ : ℂ) := by
  let M : Matrix ι ι ℂ := K + (t - 1) • restrictedKasteleyn K coll
  have hM : ∀ b w : ι, M b w = (if (b, w) ∈ coll then t else 1) * K b w := fun b w ↦ by
    by_cases h : (b, w) ∈ coll <;> simp [M, h]; ring
  rw [show K + (t - 1) • restrictedKasteleyn K coll = M from rfl, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ b : ι, M (σ b) b =
      Complex.exp (Complex.I * Φ₀) *
        (t ^ (Finset.univ.filter fun b : ι ↦ (b, σ⁻¹ b) ∈ coll).card *
          (dimerMatchingWeight ν σ⁻¹ : ℂ)) := fun σ ↦ by
    rw [Units.smul_def, zsmul_eq_mul, ← Equiv.Perm.sign_inv σ,
      Fintype.prod_equiv σ (fun b ↦ M (σ b) b) (fun b ↦ M b (σ⁻¹ b))
        fun b ↦ by rw [show σ⁻¹ (σ b) = b from σ.symm_apply_apply b]]
    simp_rw [hM, Finset.prod_mul_distrib]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← mul_assoc,
      mul_comm ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℂ), mul_assoc, hK σ⁻¹]; ring
  simp_rw [hterm]; rw [← Finset.mul_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun _ ↦ rfl)

end DimerModel

/-! ### 2. Jacobi complementary minor identity and Kenyon edge-correlation formula -/

section JacobiKenyon

/-- **Jacobi's complementary minor identity**: for an invertible matrix `K` over a field `𝕜` and
block decompositions `eB eW : Fin k ⊕ κ ≃ ι`, the minor of `K⁻¹` on `(eW ∘ inl, eB ∘ inl)` equals
the signed complementary minor of `K` on `(eB ∘ inr, eW ∘ inr)` divided by `K.det`. -/
theorem jacobi_complementary_minor {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Field 𝕜] {k : ℕ}
    (K : Matrix ι ι 𝕜) (hK : IsUnit K.det) (eB eW : Fin k ⊕ κ ≃ ι) :
    ((K⁻¹).submatrix (eW ∘ Sum.inl) (eB ∘ Sum.inl)).det =
      (Equiv.Perm.sign (eB.symm.trans eW) : 𝕜) *
        (K.submatrix (eB ∘ Sum.inr) (eW ∘ Sum.inr)).det / K.det := by
  let M : Matrix (Fin k ⊕ κ) (Fin k ⊕ κ) 𝕜 := K.submatrix eB eW
  let G : Matrix (Fin k ⊕ κ) (Fin k ⊕ κ) 𝕜 := K⁻¹.submatrix eW eB
  have hMG : M * G = 1 := by
    ext u v; simp only [M, G, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eW _ (fun y ↦ K (eB u) y * K⁻¹ y (eB v)) fun _ ↦ rfl,
      ← Matrix.mul_apply, Matrix.mul_nonsing_inv K hK, Matrix.one_apply, Matrix.one_apply]
    simp [eB.injective.eq_iff]
  let K₁₁ := K.submatrix (eB ∘ Sum.inl) (eW ∘ Sum.inl)
  let K₁₂ := K.submatrix (eB ∘ Sum.inl) (eW ∘ Sum.inr)
  let K₂₁ := K.submatrix (eB ∘ Sum.inr) (eW ∘ Sum.inl)
  let K₂₂ := K.submatrix (eB ∘ Sum.inr) (eW ∘ Sum.inr)
  let G₁₁ := K⁻¹.submatrix (eW ∘ Sum.inl) (eB ∘ Sum.inl)
  let G₂₁ := K⁻¹.submatrix (eW ∘ Sum.inr) (eB ∘ Sum.inl)
  have hblk₁₁ : K₁₁ * G₁₁ + K₁₂ * G₂₁ = 1 := by
    ext i j
    simpa [M, G, K₁₁, K₁₂, G₁₁, G₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      using congrArg (fun A : Matrix (Fin k ⊕ κ) (Fin k ⊕ κ) 𝕜 ↦ A (.inl i) (.inl j)) hMG
  have hblk₂₁ : K₂₁ * G₁₁ + K₂₂ * G₂₁ = 0 := by
    ext x j
    simpa [M, G, K₂₁, K₂₂, G₁₁, G₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      using congrArg (fun A : Matrix (Fin k ⊕ κ) (Fin k ⊕ κ) 𝕜 ↦ A (.inr x) (.inl j)) hMG
  have hdet_prod : M.det * G₁₁.det = K₂₂.det := by
    have hprod : M * Matrix.fromBlocks G₁₁ 0 G₂₁ 1 = Matrix.fromBlocks 1 K₁₂ 0 K₂₂ := by
      rw [show M = Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ by ext (i | x) (j | y) <;> rfl,
        Matrix.fromBlocks_multiply, hblk₁₁, hblk₂₁]; simp
    simpa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
      using congrArg Matrix.det hprod
  let σ : Equiv.Perm ι := eB.symm.trans eW
  have hM_det : M.det = (Equiv.Perm.sign σ : 𝕜) * K.det := by
    rw [show M = (K.submatrix id σ).submatrix eB eB by ext u v; simp [M, σ],
      Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  have hsq : (Equiv.Perm.sign σ : 𝕜) * (Equiv.Perm.sign σ : 𝕜) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hM_det] at hdet_prod; rw [eq_div_iff hK.ne_zero]
  rw [show G₁₁.det * K.det = (Equiv.Perm.sign σ : 𝕜) * ((Equiv.Perm.sign σ : 𝕜) * K.det * G₁₁.det)
    by rw [← mul_assoc, ← mul_assoc, hsq]; ring, hdet_prod]

private noncomputable def equivSumCompl {ι : Type*} {k : ℕ} {f : Fin k → ι}
    (hf : Function.Injective f) : Fin k ⊕ {x : ι // x ∉ Set.range f} ≃ ι :=
  let _ := Classical.decPred (· ∈ Set.range f)
  (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))

private noncomputable def restrictPermInr {α β : Type*} (αp : Equiv.Perm (α ⊕ β))
    (hfix : ∀ i : α, αp (Sum.inl i) = Sum.inl i) : Equiv.Perm β := by
  have hinr : ∀ x : β, ∃ y : β, αp (Sum.inr x) = Sum.inr y := fun x ↦ by
    cases h : αp (Sum.inr x) with
    | inl i => exact (Sum.inr_ne_inl (αp.injective (h.trans (hfix i).symm))).elim
    | inr y => exact ⟨y, rfl⟩
  have hsinr : ∀ x : β, ∃ y : β, αp.symm (Sum.inr x) = Sum.inr y := fun x ↦ by
    cases h : αp.symm (Sum.inr x) with
    | inl i => exact (Sum.inr_ne_inl (by rw [← hfix i, ← h, αp.apply_symm_apply])).elim
    | inr y => exact ⟨y, rfl⟩
  exact ⟨fun x ↦ (hinr x).choose, fun x ↦ (hsinr x).choose,
    fun x ↦ Sum.inr.inj (by rw [← (hsinr _).choose_spec, ← (hinr x).choose_spec,
      αp.symm_apply_apply]),
    fun x ↦ Sum.inr.inj (by rw [← (hinr _).choose_spec, ← (hsinr x).choose_spec,
      αp.apply_symm_apply])⟩

private theorem restrictPermInr_apply {α β : Type*} (αp : Equiv.Perm (α ⊕ β))
    (hfix : ∀ i : α, αp (Sum.inl i) = Sum.inl i) (x : β) :
    Sum.inr (restrictPermInr αp hfix x) = αp (Sum.inr x) := by
  dsimp [restrictPermInr]
  exact (Classical.choose_spec (p := fun y : β ↦ αp (Sum.inr x) = Sum.inr y) _).symm

/-- **Kenyon's edge-correlation formula**: under `HasKasteleynPhase` with `Z(ν) > 0`, the
probability that a random perfect matching contains the disjoint edges `(b i, w i)` (`i : Fin k`)
equals `∏ i, K (b i) (w i)` times the `(w, b)`-minor of `K⁻¹`. -/
theorem HasKasteleynPhase.kenyon_edge_correlation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    {k : ℕ} {b w : Fin k → ι} (hb : Function.Injective b) (hw : Function.Injective w) :
    (∏ i : Fin k, K (b i) (w i)) * ((K⁻¹).submatrix w b).det =
      (dimerEventProb ν (fun σ ↦ ∀ i : Fin k, σ (b i) = w i) : ℂ) := by
  classical
  let B' := {x : ι // x ∉ Set.range b}
  let eB : Fin k ⊕ B' ≃ ι := equivSumCompl hb
  let eW₀ : Fin k ⊕ {y : ι // y ∉ Set.range w} ≃ ι := equivSumCompl hw
  have hcard : Fintype.card B' = Fintype.card {y : ι // y ∉ Set.range w} := by
    have h1 := Fintype.card_congr eB; have h2 := Fintype.card_congr eW₀
    simp only [Fintype.card_sum] at h1 h2; omega
  let eW : Fin k ⊕ B' ≃ ι :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Fintype.equivOfCardEq hcard)).trans eW₀
  have hjac := jacobi_complementary_minor K (hK.isUnit_det hZ) eB eW
  rw [show eB ∘ Sum.inl = b from rfl, show eW ∘ Sum.inl = w from rfl] at hjac
  rw [hjac, hK.det_eq]
  let σ₀ : Equiv.Perm ι := eB.symm.trans eW
  let extPerm : Equiv.Perm B' → Equiv.Perm ι := fun ρ ↦
    eB.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin k)) ρ).trans eW)
  have hext_sign : ∀ ρ : Equiv.Perm B',
      Equiv.Perm.sign (extPerm ρ) = Equiv.Perm.sign σ₀ * Equiv.Perm.sign ρ := fun ρ ↦ by
    have hmul_eq : extPerm ρ =
        σ₀ * Equiv.permCongr eB (Equiv.sumCongr (Equiv.refl (Fin k)) ρ) := by
      ext x; simp [extPerm, σ₀, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
    rw [hmul_eq, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      show (Equiv.refl (Fin k) : Equiv.Perm (Fin k)) = 1 from rfl, map_one, one_mul]
  have hext_b : ∀ (ρ : Equiv.Perm B') (i : Fin k), extPerm ρ (b i) = w i := fun ρ i ↦ by
    change eW (Equiv.sumCongr (Equiv.refl (Fin k)) ρ (eB.symm (b i))) = w i
    rw [show eB.symm (b i) = Sum.inl i from eB.symm_apply_eq.mpr rfl]; rfl
  have hext_inr : ∀ (ρ : Equiv.Perm B') (x : B'),
      extPerm ρ (eB (Sum.inr x)) = eW (Sum.inr (ρ x)) := fun _ _ ↦ by simp [extPerm]
  have hnum : (∏ i : Fin k, K (b i) (w i)) *
      ((Equiv.Perm.sign σ₀ : ℂ) * (K.submatrix (eB ∘ Sum.inr) (eW ∘ Sum.inr)).det) =
      Complex.exp (Complex.I * Φ₀) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ∀ i : Fin k, σ (b i) = w i),
          (dimerMatchingWeight ν σ : ℂ) := by
    rw [Matrix.det_apply, Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ ρ : Equiv.Perm B',
        (∏ i : Fin k, K (b i) (w i)) * ((Equiv.Perm.sign σ₀ : ℂ) *
          (Equiv.Perm.sign ρ • ∏ x : B', K (eB (Sum.inr (ρ x))) (eW (Sum.inr x)))) =
          Complex.exp (Complex.I * Φ₀) * (dimerMatchingWeight ν (extPerm ρ⁻¹) : ℂ) := fun ρ ↦ by
      rw [Units.smul_def, zsmul_eq_mul, ← Equiv.Perm.sign_inv ρ,
        Fintype.prod_equiv ρ (fun x ↦ K (eB (Sum.inr (ρ x))) (eW (Sum.inr x)))
          (fun x ↦ K (eB (Sum.inr x)) (eW (Sum.inr (ρ⁻¹ x))))
          fun x ↦ by rw [show ρ⁻¹ (ρ x) = x from ρ.symm_apply_apply x]]
      have hfull : (∏ i : Fin k, K (b i) (w i)) *
            ∏ x : B', K (eB (Sum.inr x)) (eW (Sum.inr (ρ⁻¹ x))) =
          ∏ u : ι, K u (extPerm ρ⁻¹ u) := by
        symm
        rw [← Fintype.prod_equiv eB (fun z ↦ K (eB z) (extPerm ρ⁻¹ (eB z))) _ fun _ ↦ rfl,
          Fintype.prod_sum_type]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ ↦ by change K (b i) (extPerm ρ⁻¹ (b i)) = _; rw [hext_b])
          (Finset.prod_congr rfl fun x _ ↦ by rw [hext_inr])
      have hsign : (Equiv.Perm.sign σ₀ : ℂ) * ((Equiv.Perm.sign ρ⁻¹ : ℤ) : ℂ) =
          (Equiv.Perm.sign (extPerm ρ⁻¹) : ℂ) := by rw [hext_sign ρ⁻¹, Units.val_mul, Int.cast_mul]
      rw [← hK (extPerm ρ⁻¹), ← hsign, ← hfull]; ring
    simp_rw [Matrix.submatrix_apply, Function.comp_apply, hterm]
    rw [← Finset.mul_sum]
    refine congrArg _ (Finset.sum_bij (fun ρ _ ↦ extPerm ρ⁻¹) (fun ρ _ ↦ by simp [hext_b])
      (fun ρ₁ _ ρ₂ _ heq ↦ inv_injective <| Equiv.ext fun x ↦ Sum.inr.inj <| eW.injective <| by
        simpa [hext_inr] using congrArg (fun f : Equiv.Perm ι ↦ f (eB (Sum.inr x))) heq)
      (fun σ hσ ↦ ?_) fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let α : Equiv.Perm (Fin k ⊕ B') := eB.trans (σ.trans eW.symm)
    have hα_inl : ∀ i : Fin k, α (Sum.inl i) = Sum.inl i := fun i ↦ by
      change eW.symm (σ (b i)) = Sum.inl i; rw [hσ i]; exact eW.symm_apply_eq.mpr rfl
    refine ⟨(restrictPermInr α hα_inl)⁻¹, Finset.mem_univ _, ?_⟩
    rw [inv_inv]; ext u; obtain ⟨i | x, rfl⟩ := eB.surjective u
    · change extPerm _ (b i) = σ (b i); rw [hext_b, hσ i]
    · rw [hext_inr, restrictPermInr_apply]; simp [α]
  rw [mul_div_assoc', hnum, dimerEventProb_def, Complex.ofReal_div, Complex.ofReal_sum,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

end JacobiKenyon

/-! ### 3. Correlation kernel and principal minor identity -/

section CorrelationKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dimer correlation kernel `K_coll * K⁻¹` associated to `K` and an edge collection `coll`. -/
noncomputable def dimerCorrelationKernel (K : Matrix ι ι ℂ)
    (coll : Finset (ι × ι)) : Matrix ι ι ℂ := restrictedKasteleyn K coll * K⁻¹

/-- Definitional unfolding of `dimerCorrelationKernel`. -/
theorem dimerCorrelationKernel_def (K : Matrix ι ι ℂ) (coll : Finset (ι × ι)) :
    dimerCorrelationKernel K coll = restrictedKasteleyn K coll * K⁻¹ := by rfl

/-- Entrywise evaluation of `dimerCorrelationKernel`. -/
@[simp] theorem dimerCorrelationKernel_apply (K : Matrix ι ι ℂ)
    (coll : Finset (ι × ι)) (b b' : ι) :
    dimerCorrelationKernel K coll b b' = (restrictedKasteleyn K coll * K⁻¹) b b' := by rfl

/-- **Principal minor identity for the dimer correlation kernel**: under `HasKasteleynPhase` with
`Z(ν) > 0`, the principal minor of `dimerCorrelationKernel K coll` on an injective tuple
`b : Fin k → ι` equals the probability that every `b i` is matched along an edge in `coll`. -/
theorem HasKasteleynPhase.det_submatrix_dimerCorrelationKernel
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) {k : ℕ} {b : Fin k → ι} (hb : Function.Injective b) :
    ((dimerCorrelationKernel K coll).submatrix b b).det =
      (dimerEventProb ν (fun σ ↦ ∀ i : Fin k, (b i, σ (b i)) ∈ coll) : ℂ) := by
  classical
  let p := Fintype.card ι; let e : ι ≃ Fin p := Fintype.equivFin ι
  let A' : Matrix ι (Fin p) ℂ := (restrictedKasteleyn K coll).submatrix id e.symm
  let B' : Matrix (Fin p) ι ℂ := K⁻¹.submatrix e.symm id
  have hmul : dimerCorrelationKernel K coll = A' * B' := by
    ext x y; simpa [dimerCorrelationKernel_apply, A', B', Matrix.mul_apply] using
      (Fintype.sum_equiv e.symm (fun r ↦ restrictedKasteleyn K coll x (e.symm r) * K⁻¹ (e.symm r) y)
        (fun w ↦ restrictedKasteleyn K coll x w * K⁻¹ w y) fun _ ↦ rfl).symm
  rw [hmul, Matrix.det_submatrix_mul_eq_sum_powersetCard]
  let ws : {s : Finset (Fin p) // s.card = k} → Fin k → ι := fun s ↦ e.symm ∘ s.1.orderEmbOfFin s.2
  have hws_inj : ∀ s, Function.Injective (ws s) := fun s ↦
    e.symm.injective.comp (s.1.orderEmbOfFin s.2).injective
  have hstep1 : ∀ s : {s : Finset (Fin p) // s.card = k},
      (A'.submatrix b (s.1.orderEmbOfFin s.2)).det * (B'.submatrix (s.1.orderEmbOfFin s.2) b).det =
        ∑ π : Equiv.Perm (Fin k),
          if ∀ i : Fin k, (b i, ws s (π i)) ∈ coll then
            (dimerEventProb ν (fun σ ↦ ∀ i : Fin k, σ (b i) = ws s (π i)) : ℂ) else 0 := fun s ↦ by
    change ((restrictedKasteleyn K coll).submatrix b (ws s)).det * (K⁻¹.submatrix (ws s) b).det = _
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun π ↦ ?_
    let πi : Equiv.Perm (Fin k) := π⁻¹
    change (Equiv.Perm.sign π • ∏ i : Fin k, restrictedKasteleyn K coll (b (π i)) (ws s i)) *
        (K⁻¹.submatrix (ws s) b).det =
      if ∀ i : Fin k, (b i, ws s (πi i)) ∈ coll then
        (dimerEventProb ν (fun σ ↦ ∀ i : Fin k, σ (b i) = ws s (πi i)) : ℂ) else 0
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod_reidx : ∏ i : Fin k, restrictedKasteleyn K coll (b (π i)) (ws s i) =
        ∏ i : Fin k, restrictedKasteleyn K coll (b i) (ws s (πi i)) :=
      Fintype.prod_equiv π (fun i ↦ restrictedKasteleyn K coll (b (π i)) (ws s i))
        (fun i ↦ restrictedKasteleyn K coll (b i) (ws s (πi i))) fun i ↦ by simp [πi]
    have hperm_det : ((Equiv.Perm.sign π : ℤ) : ℂ) * (K⁻¹.submatrix (ws s) b).det =
        (K⁻¹.submatrix (ws s ∘ πi) b).det := by
      rw [← Equiv.Perm.sign_inv π]; exact (Matrix.det_permute πi (K⁻¹.submatrix (ws s) b)).symm
    rw [show (((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ i : Fin k, restrictedKasteleyn K coll (b (π i)) (ws s i)) *
          (K⁻¹.submatrix (ws s) b).det =
        (∏ i : Fin k, restrictedKasteleyn K coll (b i) (ws s (πi i))) *
          (K⁻¹.submatrix (ws s ∘ πi) b).det by rw [hprod_reidx, ← hperm_det]; ring]
    by_cases hc : ∀ i : Fin k, (b i, ws s (πi i)) ∈ coll
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim,
        show (∏ i : Fin k, restrictedKasteleyn K coll (b i) (ws s (πi i))) =
          ∏ i : Fin k, K (b i) (ws s (πi i)) from Finset.prod_congr rfl fun i _ ↦ by simp [hc i]]
      exact hK.kenyon_edge_correlation hZ hb ((hws_inj s).comp πi.injective)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
      push Not at hc; obtain ⟨i₀, hi₀⟩ := hc
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
  simp_rw [hstep1]
  let sOf : Equiv.Perm ι → {s : Finset (Fin p) // s.card = k} := fun σ ↦
    ⟨Finset.univ.image fun i : Fin k ↦ e (σ (b i)), by
      have hinj : Function.Injective (fun i : Fin k ↦ e (σ (b i))) :=
        e.injective.comp (σ.injective.comp hb)
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]⟩
  let gOf : ∀ s : {s : Finset (Fin p) // s.card = k}, Fin k ≃ s.1 := fun s ↦
    Equiv.ofBijective (fun i ↦ ⟨s.1.orderEmbOfFin s.2 i, Finset.orderEmbOfFin_mem s.1 s.2 i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ (s.1.orderEmbOfFin s.2).injective (congrArg Subtype.val h), by simp [s.2]⟩)
  let Φ : Equiv.Perm ι → {s : Finset (Fin p) // s.card = k} × Equiv.Perm (Fin k) := fun σ ↦
    let f : Fin k → (sOf σ).1 := fun i ↦
      ⟨e (σ (b i)), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h ↦ hb (σ.injective (e.injective (congrArg Subtype.val h))), by simp [(sOf σ).2]⟩
    (sOf σ, (Equiv.ofBijective f hf).trans (gOf (sOf σ)).symm)
  have hΦ_apply : ∀ (σ : Equiv.Perm ι) (i : Fin k), ws (Φ σ).1 ((Φ σ).2 i) = σ (b i) := fun σ i ↦ by
    have hval := congrArg Subtype.val ((gOf (sOf σ)).apply_symm_apply
      ⟨e (σ (b i)), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    change ((sOf σ).1.orderEmbOfFin (sOf σ).2) ((Φ σ).2 i) = e (σ (b i)) at hval
    change e.symm (((sOf σ).1.orderEmbOfFin (sOf σ).2) ((Φ σ).2 i)) = σ (b i)
    rw [hval, e.symm_apply_apply]
  have hΦ_iff : ∀ (σ : Equiv.Perm ι) (s : {s : Finset (Fin p) // s.card = k})
      (π : Equiv.Perm (Fin k)), Φ σ = (s, π) ↔ ∀ i : Fin k, σ (b i) = ws s (π i) := fun σ s π ↦
    ⟨fun h i ↦ by rw [← hΦ_apply σ i, congrArg Prod.fst h, congrArg Prod.snd h], fun h ↦ by
      have hs_eq : (Φ σ).1 = s := Subtype.ext <| Finset.ext fun r ↦ by
        simp only [Φ, sOf, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, h i]; simp [ws], fun hr ↦ ?_⟩
        obtain ⟨j, rfl⟩ : r ∈ Set.range (s.1.orderEmbOfFin s.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hr
        exact ⟨π.symm j, by rw [h (π.symm j)]; simp [ws]⟩
      refine Prod.ext hs_eq (Equiv.ext fun i ↦ hws_inj s ?_)
      rw [show ws s ((Φ σ).2 i) = σ (b i) by rw [← hs_eq]; exact hΦ_apply σ i, h i]⟩
  let S : Finset (Equiv.Perm ι) := Finset.univ.filter fun σ ↦ ∀ i : Fin k, (b i, σ (b i)) ∈ coll
  rw [← Fintype.sum_prod_type']
  have hinner : ∀ q : {s : Finset (Fin p) // s.card = k} × Equiv.Perm (Fin k),
      (if ∀ i : Fin k, (b i, ws q.1 (q.2 i)) ∈ coll then
        (dimerEventProb ν (fun σ ↦ ∀ i : Fin k, σ (b i) = ws q.1 (q.2 i)) : ℂ) else 0) =
        (∑ σ ∈ S.filter (fun σ ↦ Φ σ = q), (dimerMatchingWeight ν σ : ℂ)) *
          (dimerPartitionFunction ν : ℂ)⁻¹ := by
    rintro ⟨s, π⟩
    by_cases hc : ∀ i : Fin k, (b i, ws s (π i)) ∈ coll
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, dimerEventProb_def, Complex.ofReal_div,
        Complex.ofReal_sum, div_eq_mul_inv]
      refine congrArg (· * _) (Finset.sum_congr (Finset.ext fun σ ↦ ?_) fun _ _ ↦ rfl)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hΦ_iff]
      exact ⟨fun h ↦ ⟨fun i ↦ by rw [h i]; exact hc i, h⟩, fun h ↦ h.2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
      have hempty : S.filter (fun σ ↦ Φ σ = (s, π)) = ∅ := Finset.filter_eq_empty_iff.mpr
        fun σ hσ heq ↦ hc fun i ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          rw [← (hΦ_iff σ s π).mp heq i]; exact hσ i
      rw [hempty, Finset.sum_empty, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_mul, Finset.sum_fiberwise_of_maps_to (g := Φ) (fun _ _ ↦ Finset.mem_univ _),
    dimerEventProb_def, Complex.ofReal_div, Complex.ofReal_sum, div_eq_mul_inv]

/-- Every principal minor of `dimerCorrelationKernel K coll` has zero imaginary part. -/
theorem HasKasteleynPhase.det_submatrix_dimerCorrelationKernel_im_eq_zero
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) {k : ℕ} {b : Fin k → ι} (hb : Function.Injective b) :
    (((dimerCorrelationKernel K coll).submatrix b b).det).im = 0 := by
  rw [hK.det_submatrix_dimerCorrelationKernel hZ coll hb, Complex.ofReal_im]

/-- Every principal minor of `dimerCorrelationKernel K coll` has real part in `[0, 1]` when
dimer weights are nonnegative and `Z(ν) > 0`. -/
theorem HasKasteleynPhase.det_submatrix_dimerCorrelationKernel_re_mem_Icc
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hν : ∀ b w, 0 ≤ ν b w)
    (hZ : 0 < dimerPartitionFunction ν) (coll : Finset (ι × ι))
    {k : ℕ} {b : Fin k → ι} (hb : Function.Injective b) :
    (((dimerCorrelationKernel K coll).submatrix b b).det).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hK.det_submatrix_dimerCorrelationKernel hZ coll hb, Complex.ofReal_re]
  exact ⟨dimerEventProb_nonneg hν _, dimerEventProb_le_one hν hZ _⟩

end CorrelationKernel

/-! ### 4. Modified characteristic polynomial and spectral bounds -/

section SpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability that a random perfect matching contains exactly `k` edges from `coll`. -/
noncomputable def dimerCountProb (ν : ι → ι → ℝ) (coll : Finset (ι × ι)) (k : ℕ) : ℝ :=
  dimerEventProb ν (fun σ ↦ (Finset.univ.filter fun b : ι ↦ (b, σ b) ∈ coll).card = k)

/-- Definitional unfolding of `dimerCountProb`. -/
theorem dimerCountProb_def (ν : ι → ι → ℝ) (coll : Finset (ι × ι)) (k : ℕ) :
    dimerCountProb ν coll k =
      dimerEventProb ν (fun σ ↦ (Finset.univ.filter fun b : ι ↦ (b, σ b) ∈ coll).card = k) := by
  rfl

/-- Each count probability `dimerCountProb ν coll k` is nonnegative for nonnegative weights. -/
theorem dimerCountProb_nonneg {ν : ι → ι → ℝ} (hν : ∀ b w, 0 ≤ ν b w)
    (coll : Finset (ι × ι)) (k : ℕ) : 0 ≤ dimerCountProb ν coll k := dimerEventProb_nonneg hν _

/-- The count probabilities `dimerCountProb ν coll k` for `0 ≤ k ≤ Fintype.card ι` sum to `1`. -/
theorem sum_dimerCountProb_eq_one {ν : ι → ι → ℝ} (hZ : dimerPartitionFunction ν ≠ 0)
    (coll : Finset (ι × ι)) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1), dimerCountProb ν coll k = 1 := by
  simp_rw [dimerCountProb_def, dimerEventProb_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_fiberwise_of_maps_to (t := Finset.range (Fintype.card ι + 1))
    (g := fun σ : Equiv.Perm ι ↦ (Finset.univ.filter fun b : ι ↦ (b, σ b) ∈ coll).card)
    (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))),
    ← dimerPartitionFunction_def, mul_inv_cancel₀ hZ]

/-- Modified characteristic polynomial `det (1 + (t - 1) • dimerCorrelationKernel K coll)`. -/
noncomputable def modifiedCharpoly (K : Matrix ι ι ℂ) (coll : Finset (ι × ι)) (t : ℂ) : ℂ :=
  (1 + (t - 1) • dimerCorrelationKernel K coll).det

/-- Definitional unfolding of `modifiedCharpoly`. -/
theorem modifiedCharpoly_def (K : Matrix ι ι ℂ) (coll : Finset (ι × ι)) (t : ℂ) :
    modifiedCharpoly K coll t = (1 + (t - 1) • dimerCorrelationKernel K coll).det := by rfl

/-- Quotient representation of `modifiedCharpoly` when `K.det ≠ 0`. -/
theorem modifiedCharpoly_eq_det_div {K : Matrix ι ι ℂ} (hK : K.det ≠ 0)
    (coll : Finset (ι × ι)) (t : ℂ) :
    modifiedCharpoly K coll t = (K + (t - 1) • restrictedKasteleyn K coll).det / K.det := by
  have hmul : 1 + (t - 1) • dimerCorrelationKernel K coll =
      (K + (t - 1) • restrictedKasteleyn K coll) * K⁻¹ := by
    rw [dimerCorrelationKernel_def, add_mul, Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK),
      smul_mul_assoc]
  rw [modifiedCharpoly_def, hmul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    div_eq_mul_inv]

/-- **Generating function identity for `modifiedCharpoly`**: under `HasKasteleynPhase` with
`Z(ν) > 0`, `modifiedCharpoly K coll t = ∑ k = 0..|ι|, t ^ k * dimerCountProb ν coll k`. -/
theorem HasKasteleynPhase.modifiedCharpoly_eq_sum
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) (t : ℂ) :
    modifiedCharpoly K coll t =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), t ^ k * (dimerCountProb ν coll k : ℂ) := by
  rw [modifiedCharpoly_eq_det_div (hK.det_ne_zero hZ),
    hK.det_add_sub_one_smul_restrictedKasteleyn coll t, hK.det_eq,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Fintype.card ι + 1))
      (g := fun σ : Equiv.Perm ι ↦ (Finset.univ.filter fun b : ι ↦ (b, σ b) ∈ coll).card)
      (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))),
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dimerCountProb_def, dimerEventProb_def, Complex.ofReal_div, Complex.ofReal_sum,
    div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  refine congrArg (· * _) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; rw [hσ]

private theorem eval_charpolyRev_eq_det (A : Matrix ι ι ℂ) (u : ℂ) :
    A.charpolyRev.eval u = (1 - u • A).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; rcases eq_or_ne i j with rfl | hij
  · simpa [RingHom.mapMatrix_apply, Matrix.one_apply_eq] using mul_comm (A i i) u
  · simpa [RingHom.mapMatrix_apply, Matrix.one_apply_ne hij] using mul_comm (A i j) u

private theorem charpolyRev_map_conj_eq_self {A : Matrix ι ι ℂ} {P : Polynomial ℝ}
    (hdet : ∀ t : ℂ, (1 + (t - 1) • A).det = (P.map (algebraMap ℝ ℂ)).eval t) :
    (A.map (starRingEnd ℂ)).charpolyRev = A.charpolyRev := by
  let q : Polynomial ℂ := 1 - Polynomial.X
  have hcomp : A.charpolyRev.comp q = P.map (algebraMap ℝ ℂ) := Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_comp, show q.eval t = 1 - t by simp [q], eval_charpolyRev_eq_det,
      show (1 : Matrix ι ι ℂ) - (1 - t) • A = 1 + (t - 1) • A by ext i j; simp; ring, hdet t]
  have hrev : A.charpolyRev = (P.comp (1 - Polynomial.X)).map (algebraMap ℝ ℂ) := calc
    A.charpolyRev = A.charpolyRev.comp (q.comp q) := by simp [q, Polynomial.sub_comp]
    _ = (P.map (algebraMap ℝ ℂ)).comp q := by rw [← Polynomial.comp_assoc, hcomp]
    _ = (P.comp (1 - Polynomial.X)).map (algebraMap ℝ ℂ) := by simp [q, Polynomial.map_comp]
  rw [Matrix.charpolyRev_map, hrev, Polynomial.map_map]; congr 1; ext x; simp

private theorem charpoly_map_starRingEnd_eq_self {A : Matrix ι ι ℂ} {P : Polynomial ℝ}
    (hdet : ∀ t : ℂ, (1 + (t - 1) • A).det = (P.map (algebraMap ℝ ℂ)).eval t) :
    A.charpoly.map (starRingEnd ℂ) = A.charpoly := by
  have h := (Matrix.charpolyRev_eq_charpolyRev_iff (rfl : Fintype.card ι = Fintype.card ι)).mp
    (charpolyRev_map_conj_eq_self hdet)
  rwa [Matrix.charpoly_map] at h

/-- **Real eigenvalues lie in `[0, 1]`**: if `det (1 + (t - 1) • A) = P(t)` for a real polynomial
`P` with nonnegative coefficients and `P(1) > 0`, every real eigenvalue of `A` lies in `[0, 1]`. -/
theorem real_eigenvalue_mem_Icc_zero_one {A : Matrix ι ι ℂ} {P : Polynomial ℝ}
    (hP_nonneg : ∀ k : ℕ, 0 ≤ P.coeff k) (hP_pos : 0 < P.eval 1)
    (hdet : ∀ t : ℂ, (1 + (t - 1) • A).det = (P.map (algebraMap ℝ ℂ)).eval t)
    {μ : ℝ} (hμ : ((μ : ℂ) • (1 : Matrix ι ι ℂ) - A).det = 0) :
    0 ≤ μ ∧ μ ≤ 1 := by
  by_cases h0 : μ = 0
  · subst h0; exact ⟨le_rfl, zero_le_one⟩
  · let t : ℝ := 1 - 1 / μ
    have hmat : (1 : Matrix ι ι ℂ) + ((t : ℂ) - 1) • A =
        (1 / (μ : ℂ)) • ((μ : ℂ) • (1 : Matrix ι ι ℂ) - A) := by
      have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, t, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
      split_ifs <;> (field_simp; ring)
    have hPt_zero : P.eval t = 0 := by
      have h1 : (1 + ((t : ℂ) - 1) • A).det = 0 := by rw [hmat, Matrix.det_smul, hμ, mul_zero]
      rw [hdet (t : ℂ), ← Complex.coe_algebraMap, Polynomial.eval_map,
        Polynomial.eval₂_at_apply, Complex.coe_algebraMap] at h1
      exact Complex.ofReal_eq_zero.mp h1
    have ht_le : t ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hex : ∃ k ∈ P.support, 0 < P.coeff k := by
        by_contra hnone; push Not at hnone
        have : P.eval 1 ≤ 0 := by
          rw [Polynomial.eval_eq_sum]; exact Finset.sum_nonpos fun k hk ↦ by simpa using hnone k hk
        linarith
      obtain ⟨k₀, hk₀, hck₀⟩ := hex
      have hpos : 0 < P.eval t := by
        rw [Polynomial.eval_eq_sum]
        exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hP_nonneg k) (pow_nonneg hgt.le k))
          ⟨k₀, hk₀, mul_pos hck₀ (pow_pos hgt k₀)⟩
      exact hpos.ne' hPt_zero
    have hinv_ge : 1 ≤ 1 / μ := by linarith
    have hμ_pos : 0 < μ := by
      by_contra hle; push Not at hle
      have : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (lt_of_le_of_ne hle h0)
      linarith
    exact ⟨hμ_pos.le, by have := (le_div_iff₀ hμ_pos).mp hinv_ge; linarith⟩

/-- **Conjugate symmetry of eigenvalues**: if `det (1 + (t - 1) • A) = P(t)` for a real polynomial
`P`, complex eigenvalues of `A` come in complex-conjugate pairs. -/
theorem complex_eigenvalue_conj {A : Matrix ι ι ℂ} {P : Polynomial ℝ}
    (hdet : ∀ t : ℂ, (1 + (t - 1) • A).det = (P.map (algebraMap ℝ ℂ)).eval t) (z : ℂ) :
    (z • (1 : Matrix ι ι ℂ) - A).det = 0 ↔
      ((starRingEnd ℂ z) • (1 : Matrix ι ι ℂ) - A).det = 0 := by
  have hchar : ∀ w : ℂ, (w • (1 : Matrix ι ι ℂ) - A).det = A.charpoly.eval w := fun w ↦ by
    rw [Matrix.eval_charpoly]; congr 1; ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [Matrix.scalar_apply, *]
  rw [hchar z, hchar (starRingEnd ℂ z),
    show A.charpoly.eval (starRingEnd ℂ z) = starRingEnd ℂ (A.charpoly.eval z) by
      rw [← Polynomial.eval_map_apply, charpoly_map_starRingEnd_eq_self hdet], map_eq_zero]

/-- **Real characteristic polynomial**: if `det (1 + (t - 1) • A) = P(t)` for a real polynomial
`P`, every coefficient of `A.charpoly` is real. -/
theorem charpoly_coeff_im_eq_zero {A : Matrix ι ι ℂ} {P : Polynomial ℝ}
    (hdet : ∀ t : ℂ, (1 + (t - 1) • A).det = (P.map (algebraMap ℝ ℂ)).eval t) (k : ℕ) :
    (A.charpoly.coeff k).im = 0 := by
  have h := congrArg (fun q : Polynomial ℂ ↦ q.coeff k) (charpoly_map_starRingEnd_eq_self hdet)
  rw [Polynomial.coeff_map] at h; exact Complex.conj_eq_iff_im.mp h

/-- **Real power traces**: if `det (1 + (t - 1) • A) = P(t)` for a real polynomial `P`,
`trace (A ^ n)` is real for every `n : ℕ`. -/
theorem trace_pow_im_eq_zero {A : Matrix ι ι ℂ} {P : Polynomial ℝ}
    (hdet : ∀ t : ℂ, (1 + (t - 1) • A).det = (P.map (algebraMap ℝ ℂ)).eval t) (n : ℕ) :
    ((A ^ n).trace).im = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  · have htr := Matrix.trace_pow_eq_of_charpolyRev_eq (charpolyRev_map_conj_eq_self hdet) hn
    have hpow_map : (A.map (starRingEnd ℂ)) ^ n = (A ^ n).map (starRingEnd ℂ) :=
      ((starRingEnd ℂ).mapMatrix.map_pow A n).symm
    rw [hpow_map, show ((A ^ n).map (starRingEnd ℂ)).trace = starRingEnd ℂ (A ^ n).trace by
      simp [Matrix.trace, Matrix.diag]] at htr
    exact Complex.conj_eq_iff_im.mp htr

private noncomputable def dimerCountPoly (ν : ι → ι → ℝ) (coll : Finset (ι × ι)) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Fintype.card ι + 1), Polynomial.C (dimerCountProb ν coll k) * Polynomial.X ^ k

private theorem dimerCountPoly_det_eq {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) (t : ℂ) :
    (1 + (t - 1) • dimerCorrelationKernel K coll).det =
      ((dimerCountPoly ν coll).map (algebraMap ℝ ℂ)).eval t := by
  rw [← modifiedCharpoly_def, hK.modifiedCharpoly_eq_sum hZ coll t, dimerCountPoly,
    Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Complex.coe_algebraMap]; ring

/-- Every real eigenvalue of `dimerCorrelationKernel K coll` lies in `[0, 1]`. -/
theorem HasKasteleynPhase.dimerCorrelationKernel_real_eigenvalue_mem_Icc
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hν : ∀ b w, 0 ≤ ν b w)
    (hZ : 0 < dimerPartitionFunction ν) (coll : Finset (ι × ι))
    {μ : ℝ} (hμ : ((μ : ℂ) • (1 : Matrix ι ι ℂ) - dimerCorrelationKernel K coll).det = 0) :
    0 ≤ μ ∧ μ ≤ 1 := by
  refine real_eigenvalue_mem_Icc_zero_one (fun k ↦ ?_) ?_ (dimerCountPoly_det_eq hK hZ coll) hμ
  · change 0 ≤ (Polynomial.lcoeff ℝ k) (dimerCountPoly ν coll)
    rw [dimerCountPoly, map_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    change 0 ≤ (Polynomial.C (dimerCountProb ν coll j) * Polynomial.X ^ j).coeff k
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> [exact dimerCountProb_nonneg hν coll j; exact le_rfl]
  · have h1 : (dimerCountPoly ν coll).eval 1 = 1 := by
      change (Polynomial.evalRingHom 1) (dimerCountPoly ν coll) = 1
      rw [dimerCountPoly, map_sum]
      simpa using sum_dimerCountProb_eq_one hZ.ne' coll
    rw [h1]; exact zero_lt_one

/-- Complex eigenvalues of `dimerCorrelationKernel K coll` come in complex-conjugate pairs. -/
theorem HasKasteleynPhase.dimerCorrelationKernel_eigenvalue_conj
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) (z : ℂ) :
    (z • (1 : Matrix ι ι ℂ) - dimerCorrelationKernel K coll).det = 0 ↔
      ((starRingEnd ℂ z) • (1 : Matrix ι ι ℂ) - dimerCorrelationKernel K coll).det = 0 :=
  complex_eigenvalue_conj (dimerCountPoly_det_eq hK hZ coll) z

/-- Every coefficient of `(dimerCorrelationKernel K coll).charpoly` is real. -/
theorem HasKasteleynPhase.dimerCorrelationKernel_charpoly_coeff_im_eq_zero
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) (k : ℕ) :
    ((dimerCorrelationKernel K coll).charpoly.coeff k).im = 0 :=
  charpoly_coeff_im_eq_zero (dimerCountPoly_det_eq hK hZ coll) k

/-- Every power trace `((dimerCorrelationKernel K coll) ^ n).trace` is real. -/
theorem HasKasteleynPhase.dimerCorrelationKernel_trace_pow_im_eq_zero
    {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (coll : Finset (ι × ι)) (n : ℕ) :
    (((dimerCorrelationKernel K coll) ^ n).trace).im = 0 :=
  trace_pow_im_eq_zero (dimerCountPoly_det_eq hK hZ coll) n

end SpectralBounds

/-! ### 5. Concrete non-vacuity example on `Fin 2` -/

section ExampleFinTwo

/-- Kasteleyn matrix `!![1, 1; -1, 1]` for the unit-weight `2 × 2` bipartite square graph. -/
def kasteleynFinTwo : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; -1, 1]

/-- Definitional unfolding of `kasteleynFinTwo`. -/
theorem kasteleynFinTwo_def : kasteleynFinTwo = !![(1 : ℂ), 1; -1, 1] := by rfl

/-- Entrywise evaluation of `kasteleynFinTwo`. -/
@[simp] theorem kasteleynFinTwo_apply (i j : Fin 2) :
    kasteleynFinTwo i j = !![(1 : ℂ), 1; -1, 1] i j := by rfl

/-- The `2 × 2` Kasteleyn matrix `kasteleynFinTwo` satisfies `HasKasteleynPhase` with unit edge
weights and phase `Φ₀ = 0`. -/
theorem hasKasteleynPhase_kasteleynFinTwo :
    HasKasteleynPhase (fun _ _ : Fin 2 ↦ (1 : ℝ)) kasteleynFinTwo 0 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by decide
  intro σ; rcases hperm σ with rfl | rfl
  · simp [dimerMatchingWeight_def, Fin.prod_univ_two, kasteleynFinTwo_apply]
  · simp [dimerMatchingWeight_def, Fin.prod_univ_two, kasteleynFinTwo_apply,
      Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

/-- The partition function of the unit-weight `2 × 2` bipartite square graph equals `2`. -/
theorem dimerPartitionFunction_unit_finTwo :
    dimerPartitionFunction (fun _ _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
  rw [dimerPartitionFunction_def]; simp [dimerMatchingWeight_def, Fintype.card_perm]

/-- For `coll = {(0, 0)}` on the unit-weight `2 × 2` bipartite square, `modifiedCharpoly` equals
`(1 + t) / 2`. -/
theorem modifiedCharpoly_kasteleynFinTwo_singleton (t : ℂ) :
    modifiedCharpoly kasteleynFinTwo {((0 : Fin 2), (0 : Fin 2))} t = (1 + t) / 2 := by
  have hdet : kasteleynFinTwo.det = 2 := by rw [kasteleynFinTwo_def, Matrix.det_fin_two]; norm_num
  rw [modifiedCharpoly_eq_det_div (by rw [hdet]; norm_num), hdet]
  have hmat : kasteleynFinTwo + (t - 1) • restrictedKasteleyn kasteleynFinTwo {((0 : Fin 2), 0)} =
      !![t, 1; -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kasteleynFinTwo_apply]
  rw [hmat, Matrix.det_fin_two]; simp; ring

/-- The constant term `modifiedCharpoly ... 0` is `1 / 2 ≠ 0`, confirming that the expansion
of `modifiedCharpoly` starts at degree `k = 0` rather than `k = 1`. -/
theorem modifiedCharpoly_kasteleynFinTwo_singleton_zero_ne_zero :
    modifiedCharpoly kasteleynFinTwo {((0 : Fin 2), (0 : Fin 2))} 0 ≠ 0 := by
  rw [modifiedCharpoly_kasteleynFinTwo_singleton]; norm_num

end ExampleFinTwo

end ProbabilityTheory
