module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Neural Network Representation Results: Concatenation, Weighted Block Sums, and Residual Sums

This module develops three reusable representation theorems for feedforward artificial neural
networks (`NeuralNetwork.ANN`):

1. **Identity-mediated concatenation** (`ANN.concPsi`, `ANN.concRelu`): splicing a depth-`2`
   identity network `Ψ` of width `≤ 2 * d` realizes `R_a(Φ₁) ∘ R_a(Φ₂)` with parameter count
   `≤ 2 * (P(Φ₁) + P(Φ₂))`.
2. **Weighted block-sum representation** (`ANN.blockProjMatrix`, `ANN.weightedBlockTerm`,
   `ANN.weightedBlockSum`, `ANN.weightedBlockSumCanonical`): realizes
   `(x₀, ..., x_{n-1}) ↦ ∑ k, h k • R_a(Φ k)(x k)` with dims `[n*d, n*l₁, ..., n*l_{L-1}, m]`
   and parameter bound `P(Ψ) ≤ n^2 * P(Φ₀)`.
3. **Residual composition-sum representation** (`ANN.addIdChain`, `ANN.compSumChain`,
   `ANN.compSum`, `ANN.compSumRelu`): realizes `x ↦ R_a(Φ₂)(x) + R_a(Φ₁)(R_a(Φ₂)(x))` using a
   depth-`2` identity `I` of dims `[d, i, d]` (`2 ≤ i ≤ 2 * d`), with penultimate width
   `≤ D_{L₁-1}(Φ₁) + i` and `P(Ψ) ≤ P(Φ₂) + ((1 / 2) * P(I) + P(Φ₁))^2`.
-/

@[expose] public section

namespace NeuralNetwork
namespace ANN

/-! ### Identity-Mediated Concatenation -/

section IdentityMediatedConcatenation

variable (Φ₁ Ψ Φ₂ : ANN)

/-- Identity-mediated concatenation `Φ₁ ⊙_Ψ Φ₂ := (Φ₁ • Ψ) • Φ₂`. -/
def concPsi (h₁ : Φ₁.inDim = Ψ.outDim) (h₂ : Ψ.inDim = Φ₂.outDim) : ANN :=
  comp₃ Φ₁ Ψ Φ₂ h₁ h₂

lemma concPsi_def (h₁ : Φ₁.inDim = Ψ.outDim) (h₂ : Ψ.inDim = Φ₂.outDim) :
    concPsi Φ₁ Ψ Φ₂ h₁ h₂ = comp₃ Φ₁ Ψ Φ₂ h₁ h₂ := rfl

@[simp, grind =] lemma inDim_concPsi (h₁ : Φ₁.inDim = Ψ.outDim)
    (h₂ : Ψ.inDim = Φ₂.outDim) : (concPsi Φ₁ Ψ Φ₂ h₁ h₂).inDim = Φ₂.inDim := rfl

@[simp, grind =] lemma outDim_concPsi (h₁ : Φ₁.inDim = Ψ.outDim)
    (h₂ : Ψ.inDim = Φ₂.outDim) : (concPsi Φ₁ Ψ Φ₂ h₁ h₂).outDim = Φ₁.outDim := rfl

@[simp, grind =] lemma length_concPsi (h₁ : Φ₁.inDim = Ψ.outDim)
    (h₂ : Ψ.inDim = Φ₂.outDim) :
    (concPsi Φ₁ Ψ Φ₂ h₁ h₂).length = Φ₁.length + Ψ.length + Φ₂.length - 2 :=
  length_comp₃ Φ₁ Ψ Φ₂ h₁ h₂

/-- When `Ψ` realizes the identity on `ℝ^d`, `concPsi Φ₁ Ψ Φ₂` realizes `R_a(Φ₁) ∘ R_a(Φ₂)`. -/
theorem realize_concPsi (a : ℝ → ℝ) {d : ℕ} (h₁ : Φ₁.inDim = d) (hΨin : Ψ.inDim = d)
    (hΨout : Ψ.outDim = d) (h₂ : Φ₂.outDim = d)
    (hId : ∀ y : Fin d → ℝ, Ψ.realizeAt a hΨin hΨout y = y) (x : Fin Φ₂.inDim → ℝ) :
    (concPsi Φ₁ Ψ Φ₂ (h₁.trans hΨout.symm) (hΨin.trans h₂.symm)).realize a x =
      Φ₁.realize a (castVec h₁ (castVec h₂.symm (Φ₂.realize a x))) := by
  refine (realize_comp₃ Φ₁ Ψ Φ₂ (h₁.trans hΨout.symm) (hΨin.trans h₂.symm) a x).trans ?_
  congr 1
  have hid := hId (castVec h₂.symm (Φ₂.realize a x))
  rw [realizeAt_def] at hid
  rw [show castVec (h₁.trans hΨout.symm)
        (Ψ.realize a (castVec (hΨin.trans h₂.symm) (Φ₂.realize a x))) =
      castVec h₁ (castVec hΨout.symm
        (Ψ.realize a (castVec hΨin (castVec h₂.symm (Φ₂.realize a x))))) by
    simp [castVec_castVec], hid]

/-- Parameter count bound for `concPsi` mediated by a depth-2 network `Ψ` with
`Ψ.dimAt 1 ≤ 2 * d`: `P(Φ₁ ⊙_Ψ Φ₂) ≤ 2 * (P(Φ₁) + P(Φ₂))`. -/
theorem paramCount_concPsi_le {d : ℕ} (h₁ : Φ₁.inDim = d) (hΨin : Ψ.inDim = d)
    (hΨout : Ψ.outDim = d) (h₂ : Φ₂.outDim = d)
    (hΨlen : Ψ.length = 2) (hΨdim : Ψ.dimAt 1 ≤ 2 * d) :
    (concPsi Φ₁ Ψ Φ₂ (h₁.trans hΨout.symm) (hΨin.trans h₂.symm)).paramCount ≤
      2 * (Φ₁.paramCount + Φ₂.paramCount) := by
  have hL₁ := Φ₁.one_le_length; have hL₂ := Φ₂.one_le_length
  set C := concPsi Φ₁ Ψ Φ₂ (h₁.trans hΨout.symm) (hΨin.trans h₂.symm) with hCdef
  have hClen : C.length = Φ₁.length + Φ₂.length := by
    rw [hCdef, length_concPsi, hΨlen]; omega
  have hCdim : ∀ k, C.dimAt k =
      if k < Φ₂.length then Φ₂.dimAt k
      else if k = Φ₂.length then Ψ.dimAt 1
      else Φ₁.dimAt (k - Φ₂.length) := fun k ↦ by
    have h1 := dimAt_comp (Φ₁.comp Ψ (h₁.trans hΨout.symm)) Φ₂ (hΨin.trans h₂.symm) k
    change ((Φ₁.comp Ψ (h₁.trans hΨout.symm)).comp Φ₂ (hΨin.trans h₂.symm)).dimAt k = _
    rw [h1]
    by_cases hk : k < Φ₂.length
    · simp [hk]
    · simp only [hk, ↓reduceIte]; rw [dimAt_comp, hΨlen]
      by_cases hkeq : k = Φ₂.length
      · subst hkeq; simp [show Φ₂.length + 1 - Φ₂.length = 1 by omega]
      · simp [hkeq, show ¬ (k + 1 - Φ₂.length < 2) by omega,
          show k + 1 - Φ₂.length + 1 - 2 = k - Φ₂.length by omega]
  rw [paramCount_eq_sum_dimAt, hClen, add_comm, Finset.sum_range_add]
  have hsum₂ : ∑ k ∈ Finset.range Φ₂.length, C.dimAt (k + 1) * (C.dimAt k + 1) ≤
      2 * Φ₂.paramCount := by
    rw [paramCount_eq_sum_dimAt, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [hCdim k, hCdim (k + 1)]; simp only [hk, ↓reduceIte]
    by_cases hlast : k + 1 < Φ₂.length
    · simp only [hlast, ↓reduceIte]; omega
    · simp only [show k + 1 = Φ₂.length by omega, lt_self_iff_false, ↓reduceIte, dimAt_length, h₂]
      calc Ψ.dimAt 1 * (Φ₂.dimAt k + 1)
          ≤ (2 * d) * (Φ₂.dimAt k + 1) := Nat.mul_le_mul_right _ hΨdim
        _ = 2 * (d * (Φ₂.dimAt k + 1)) := by ring
  have hsum₁ : ∑ k ∈ Finset.range Φ₁.length,
      C.dimAt (Φ₂.length + k + 1) * (C.dimAt (Φ₂.length + k) + 1) ≤ 2 * Φ₁.paramCount := by
    rw [paramCount_eq_sum_dimAt, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : C.dimAt (Φ₂.length + k + 1) = Φ₁.dimAt (k + 1) := by
      rw [hCdim (Φ₂.length + k + 1)]
      simp [show ¬ (Φ₂.length + k + 1 < Φ₂.length) by omega,
        show Φ₂.length + k + 1 ≠ Φ₂.length by omega,
        show Φ₂.length + k + 1 - Φ₂.length = k + 1 by omega]
    rw [h1, hCdim (Φ₂.length + k)]
    by_cases hk0 : k = 0
    · subst hk0; simp only [add_zero, lt_self_iff_false, ↓reduceIte]; rw [dimAt_zero, h₁]
      calc Φ₁.dimAt 1 * (Ψ.dimAt 1 + 1)
          ≤ Φ₁.dimAt 1 * (2 * (d + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (Φ₁.dimAt 1 * (d + 1)) := by ring
    · simp only [show ¬ (Φ₂.length + k < Φ₂.length) by omega, ↓reduceIte,
        show Φ₂.length + k ≠ Φ₂.length by omega, show Φ₂.length + k - Φ₂.length = k by omega]
      omega
  omega

/-- ReLU-identity-mediated concatenation `Φ₁ ⊙_{I_d} Φ₂`. -/
def concRelu {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d) (h₂ : Φ₂.outDim = d) : ANN :=
  concPsi Φ₁ (idRelu d) Φ₂ (h₁.trans (outDim_idRelu d).symm) ((inDim_idRelu d).trans h₂.symm)

@[simp, grind =] lemma inDim_concRelu {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d)
    (h₂ : Φ₂.outDim = d) : (concRelu Φ₁ Φ₂ h₁ h₂).inDim = Φ₂.inDim := rfl

@[simp, grind =] lemma outDim_concRelu {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d)
    (h₂ : Φ₂.outDim = d) : (concRelu Φ₁ Φ₂ h₁ h₂).outDim = Φ₁.outDim := rfl

@[simp, grind =] lemma length_concRelu {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d)
    (h₂ : Φ₂.outDim = d) : (concRelu Φ₁ Φ₂ h₁ h₂).length = Φ₁.length + Φ₂.length := by
  have h := length_concPsi Φ₁ (idRelu d) Φ₂
    (h₁.trans (outDim_idRelu d).symm) ((inDim_idRelu d).trans h₂.symm)
  rw [length_idRelu] at h; have := Φ₁.one_le_length; have := Φ₂.one_le_length
  change (concPsi Φ₁ (idRelu d) Φ₂ _ _).length = _; omega

/-- Realization of `concRelu Φ₁ Φ₂` under `relu`: equals `R_relu(Φ₁) ∘ R_relu(Φ₂)`. -/
@[simp, grind =] theorem realize_concRelu {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d)
    (h₂ : Φ₂.outDim = d) (x : Fin Φ₂.inDim → ℝ) :
    (concRelu Φ₁ Φ₂ h₁ h₂).realize relu x =
      Φ₁.realize relu (castVec h₁ (castVec h₂.symm (Φ₂.realize relu x))) :=
  realize_concPsi Φ₁ (idRelu d) Φ₂ relu h₁ (inDim_idRelu d) (outDim_idRelu d) h₂
    (realize_idRelu d) x

/-- Dimension-transported realization of `concRelu Φ₁ Φ₂` under `relu`. -/
@[simp, grind =] theorem realizeAt_concRelu {m d n : ℕ} (Φ₁ Φ₂ : ANN)
    (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = n)
    (hin₂ : Φ₂.inDim = m) (hout₂ : Φ₂.outDim = d) (x : Fin m → ℝ) :
    (concRelu Φ₁ Φ₂ hin₁ hout₂).realizeAt relu hin₂ hout₁ x =
      Φ₁.realizeAt relu hin₁ hout₁ (Φ₂.realizeAt relu hin₂ hout₂ x) :=
  congrArg (castVec hout₁.symm) (realize_concRelu Φ₁ Φ₂ hin₁ hout₂ (castVec hin₂ x))

/-- Parameter bound for `concRelu`: `P(Φ₁ ⊙_{I_d} Φ₂) ≤ 2 * (P(Φ₁) + P(Φ₂))`. -/
theorem paramCount_concRelu_le {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d)
    (h₂ : Φ₂.outDim = d) :
    (concRelu Φ₁ Φ₂ h₁ h₂).paramCount ≤ 2 * (Φ₁.paramCount + Φ₂.paramCount) :=
  paramCount_concPsi_le Φ₁ (idRelu d) Φ₂ h₁ (inDim_idRelu d) (outDim_idRelu d) h₂
    (length_idRelu d) (le_of_eq (dimAt_idRelu_one d))
end IdentityMediatedConcatenation

/-! ### Weighted Block-Sum Representation -/

section WeightedBlockSum

/-- Canonical block-projection matrix `A_k ∈ ℝ^{d × (n d)}` extracting the `k`-th block `x_k`
from a concatenated vector `x = (x₀, ..., x_{n-1}) ∈ ℝ^{n d}`. -/
def blockProjMatrix (n d : ℕ) (k : Fin n) : Matrix (Fin d) (Fin (n * d)) ℝ :=
  Matrix.of fun i idx ↦ if finProdFinEquiv.symm idx = (k, i) then 1 else 0

/-- Multiplying `x : Fin (n * d) → ℝ` by `blockProjMatrix n d k` yields `blockVec x k`. -/
@[simp, grind =] theorem mulVec_blockProjMatrix {n d : ℕ} (k : Fin n) (x : Fin (n * d) → ℝ) :
    (blockProjMatrix n d k).mulVec x = blockVec x k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, blockProjMatrix, Matrix.of_apply, blockVec_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Prod.ext_iff, ite_and]

lemma mulVec_blockProjMatrix_concatVec {n d : ℕ} (k : Fin n) (x : Fin n → Fin d → ℝ) :
    (blockProjMatrix n d k).mulVec (concatVec x) = x k := by simp

/-- Single weighted block summand `h_k ⊛ (Φ_k • matrixANN A_k)`. -/
def weightedBlockTerm {n d : ℕ} (hk : ℝ) (Φk : ANN)
    (Ak : Matrix (Fin d) (Fin (n * d)) ℝ) (hink : Φk.inDim = d) : ANN :=
  scalarMul hk (Φk.comp (matrixANN Ak) hink)

@[simp, grind =] lemma inDim_weightedBlockTerm {n d : ℕ} (hk : ℝ) (Φk : ANN)
    (Ak : Matrix (Fin d) (Fin (n * d)) ℝ) (hink : Φk.inDim = d) :
    (weightedBlockTerm hk Φk Ak hink).inDim = n * d := rfl

@[simp, grind =] lemma outDim_weightedBlockTerm {n d : ℕ} (hk : ℝ) (Φk : ANN)
    (Ak : Matrix (Fin d) (Fin (n * d)) ℝ) (hink : Φk.inDim = d) :
    (weightedBlockTerm hk Φk Ak hink).outDim = Φk.outDim := rfl

@[simp, grind =] lemma length_weightedBlockTerm {n d : ℕ} (hk : ℝ) (Φk : ANN)
    (Ak : Matrix (Fin d) (Fin (n * d)) ℝ) (hink : Φk.inDim = d) :
    (weightedBlockTerm hk Φk Ak hink).length = Φk.length := by
  have h1 := length_scalarMul hk (Φk.comp (matrixANN Ak) (hink.trans (outDim_matrixANN Ak).symm))
  have h2 := length_comp Φk (matrixANN Ak) (hink.trans (outDim_matrixANN Ak).symm)
  have h3 := length_matrixANN Ak; have h4 := Φk.one_le_length
  change (scalarMul hk (Φk.comp (matrixANN Ak) (hink.trans (outDim_matrixANN Ak).symm))).length = _
  omega

lemma dims_weightedBlockTerm {n d : ℕ} (hk : ℝ) (Φk : ANN)
    (Ak : Matrix (Fin d) (Fin (n * d)) ℝ) (hink : Φk.inDim = d) :
    (weightedBlockTerm hk Φk Ak hink).dims = (n * d) :: Φk.dims.tail :=
  (dims_scalarMul hk _).trans (dims_comp_matrixANN Φk Ak hink)

lemma dimAt_weightedBlockTerm_of_pos {n d : ℕ} (hk : ℝ) (Φk : ANN)
    (Ak : Matrix (Fin d) (Fin (n * d)) ℝ) (hink : Φk.inDim = d) {j : ℕ} (hj : 1 ≤ j) :
    (weightedBlockTerm hk Φk Ak hink).dimAt j = Φk.dimAt j := by
  have h1 := dimAt_scalarMul hk (Φk.comp (matrixANN Ak) (hink.trans (outDim_matrixANN Ak).symm)) j
  have h2 := dimAt_comp Φk (matrixANN Ak) (hink.trans (outDim_matrixANN Ak).symm) j
  rw [length_matrixANN] at h2
  simp only [show ¬ (j < 1) by omega, ↓reduceIte, show j + 1 - 1 = j by omega] at h2
  exact h1.trans h2

section BlockSumFamily

variable {n : ℕ} (L m d : ℕ) (h : Fin n → ℝ) (Φ : Fin n → ANN)
  (A : Fin n → Matrix (Fin d) (Fin (n * d)) ℝ)
  (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)

/-- Weighted block-sum ANN `⨁_{k=0}^{n-1} (h_k ⊛ (Φ_k • matrixANN (A k)))` from `ℝ^{n d}`
to `ℝ^m`. -/
def weightedBlockSum : ANN :=
  sumSameLength L m (n * d) (fun k ↦ weightedBlockTerm (h k) (Φ k) (A k) (hin k))
    (fun k ↦ by rw [length_weightedBlockTerm, hL k])
    (fun k ↦ inDim_weightedBlockTerm (h k) (Φ k) (A k) (hin k))
    (fun k ↦ by rw [outDim_weightedBlockTerm, hout k])

@[simp, grind =] lemma inDim_weightedBlockSum :
    (weightedBlockSum L m d h Φ A hL hin hout).inDim = n * d := rfl

@[simp, grind =] lemma outDim_weightedBlockSum :
    (weightedBlockSum L m d h Φ A hL hin hout).outDim = m := rfl

@[simp, grind =] lemma length_weightedBlockSum (hpos : 1 ≤ L) :
    (weightedBlockSum L m d h Φ A hL hin hout).length = L :=
  length_sumSameLength L m (n * d) _ _ _ _ hpos

/-- Interior level-`j` width (`1 ≤ j < L`) of `ANN.weightedBlockSum`:
`∑ k : Fin n, (Φ k).dimAt j`. -/
theorem dimAt_weightedBlockSum_of_lt {j : ℕ} (hj0 : 1 ≤ j) (hjL : j < L) :
    (weightedBlockSum L m d h Φ A hL hin hout).dimAt j = ∑ k : Fin n, (Φ k).dimAt j :=
  (dimAt_sumSameLength_of_lt L m (n * d) _ _ _ _ hj0 hjL).trans
    (Finset.sum_congr rfl fun k _ ↦ dimAt_weightedBlockTerm_of_pos (h k) (Φ k) (A k) (hin k) hj0)

/-- Full dimension tuple of `ANN.weightedBlockSum` when all `Φ k` share the dims of `Φ₀`:
`[n * d, n * D_1(Φ₀), ..., n * D_{L-1}(Φ₀), m]`. -/
theorem dims_weightedBlockSum (hpos : 1 ≤ L) (Φ₀ : ANN)
    (hDims : ∀ k, (Φ k).dims = Φ₀.dims) :
    (weightedBlockSum L m d h Φ A hL hin hout).dims =
      List.ofFn (fun j : Fin (L + 1) ↦
        if j.val = 0 then n * d else if j.val = L then m else n * Φ₀.dimAt j.val) := by
  rw [dims_eq_ofFn_dimAt]
  have hlen := length_weightedBlockSum L m d h Φ A hL hin hout hpos
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn]
  split_ifs with h0 hL'
  · subst h0; simp
  · rw [← hlen] at hL'; simp [hL']
  · simp only [List.length_ofFn] at hi₂
    rw [dimAt_weightedBlockSum_of_lt L m d h Φ A hL hin hout (by omega) (by omega)]
    simp [fun k ↦ dimAt_eq_of_dims_eq (hDims k) i]

/-- Parameter count bound for `ANN.weightedBlockSum`: when `1 ≤ n` and every `Φ k` shares
the levelwise widths of `Φ₀`, `P(Ψ) ≤ n^2 * P(Φ₀)`. -/
theorem paramCount_weightedBlockSum_le (hn : 1 ≤ n) (Φ₀ : ANN)
    (hL₀ : Φ₀.length = L) (hin₀ : Φ₀.inDim = d) (hout₀ : Φ₀.outDim = m)
    (hdim : ∀ k j, (Φ k).dimAt j = Φ₀.dimAt j) :
    (weightedBlockSum L m d h Φ A hL hin hout).paramCount ≤ n ^ 2 * Φ₀.paramCount := by
  have hpos : 1 ≤ L := hL₀ ▸ Φ₀.one_le_length
  set Ψ := weightedBlockSum L m d h Φ A hL hin hout with hΨdef
  have hΨlen : Ψ.length = L := length_weightedBlockSum L m d h Φ A hL hin hout hpos
  have hΨdim_le : ∀ j ≤ L, Ψ.dimAt j ≤ n * Φ₀.dimAt j := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0; rw [dimAt_zero, hΨdef, inDim_weightedBlockSum, dimAt_zero, hin₀]
    · by_cases hjL : j = L
      · subst hjL
        rw [← hΨlen, dimAt_length, hΨdef, outDim_weightedBlockSum, hΨlen, ← hL₀,
          dimAt_length, hout₀]
        exact Nat.le_mul_of_pos_left m (by omega)
      · rw [hΨdef, dimAt_weightedBlockSum_of_lt L m d h Φ A hL hin hout (by omega) (by omega)]
        simp [hdim]
  rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, hΨlen, hL₀, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 := hΨdim_le (k + 1) (by omega); have h2 := hΨdim_le k (by omega)
  have h3 : Ψ.dimAt k + 1 ≤ n * (Φ₀.dimAt k + 1) := by
    calc Ψ.dimAt k + 1 ≤ n * Φ₀.dimAt k + n := Nat.add_le_add h2 hn
      _ = n * (Φ₀.dimAt k + 1) := by ring
  calc Ψ.dimAt (k + 1) * (Ψ.dimAt k + 1)
      ≤ (n * Φ₀.dimAt (k + 1)) * (n * (Φ₀.dimAt k + 1)) := Nat.mul_le_mul h1 h3
    _ = n ^ 2 * (Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1)) := by ring

/-- Realization of `ANN.weightedBlockSum` when `A k *ᵥ x = blockVec x k`: evaluates
`∑ k : Fin n, h k • R_a(Φ k)(blockVec x k)`. -/
theorem realize_weightedBlockSum (a : ℝ → ℝ) (x : Fin (n * d) → ℝ)
    (hA : ∀ k, (A k).mulVec x = blockVec x k) :
    (weightedBlockSum L m d h Φ A hL hin hout).realize a x =
      ∑ k : Fin n, h k • (Φ k).realizeAt a (hin k) (hout k) (blockVec x k) := by
  have h1 := realize_sumSameLength L m (n * d)
    (fun k ↦ weightedBlockTerm (h k) (Φ k) (A k) (hin k))
    (fun k ↦ by rw [length_weightedBlockTerm, hL k])
    (fun k ↦ inDim_weightedBlockTerm (h k) (Φ k) (A k) (hin k))
    (fun k ↦ by rw [outDim_weightedBlockTerm, hout k]) a x
  refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hs := realizeAt_scalarMul (h k)
    ((Φ k).comp (matrixANN (A k)) ((hin k).trans (outDim_matrixANN (A k)).symm))
    a rfl (hout k) x
  refine hs.trans (congrArg (h k • ·) (congrArg (castVec (hout k).symm) ?_))
  exact (realize_comp_matrixANN (Φ k) (A k) (hin k) a x).trans
    (congrArg (fun v ↦ (Φ k).realize a (castVec (hin k) v)) (hA k))

end BlockSumFamily

section CanonicalBlockSum

variable {n : ℕ} (L m d : ℕ) (h : Fin n → ℝ) (Φ : Fin n → ANN)
  (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)

/-- Canonical weighted block-sum network using `blockProjMatrix n d`. -/
def weightedBlockSumCanonical : ANN :=
  weightedBlockSum L m d h Φ (blockProjMatrix n d) hL hin hout

@[simp, grind =] lemma inDim_weightedBlockSumCanonical :
    (weightedBlockSumCanonical L m d h Φ hL hin hout).inDim = n * d := rfl

@[simp, grind =] lemma outDim_weightedBlockSumCanonical :
    (weightedBlockSumCanonical L m d h Φ hL hin hout).outDim = m := rfl

@[simp, grind =] lemma length_weightedBlockSumCanonical (hpos : 1 ≤ L) :
    (weightedBlockSumCanonical L m d h Φ hL hin hout).length = L :=
  length_weightedBlockSum L m d h Φ (blockProjMatrix n d) hL hin hout hpos

/-- Parameter count bound for `ANN.weightedBlockSumCanonical`: `P(Ψ) ≤ n^2 * P(Φ₀)`. -/
theorem paramCount_weightedBlockSumCanonical_le (hn : 1 ≤ n) (Φ₀ : ANN)
    (hL₀ : Φ₀.length = L) (hin₀ : Φ₀.inDim = d) (hout₀ : Φ₀.outDim = m)
    (hdim : ∀ k j, (Φ k).dimAt j = Φ₀.dimAt j) :
    (weightedBlockSumCanonical L m d h Φ hL hin hout).paramCount ≤ n ^ 2 * Φ₀.paramCount :=
  paramCount_weightedBlockSum_le L m d h Φ (blockProjMatrix n d) hL hin hout hn Φ₀
    hL₀ hin₀ hout₀ hdim

/-- Realization of `ANN.weightedBlockSumCanonical` on any vector `x : Fin (n * d) → ℝ`. -/
@[simp, grind =] theorem realize_weightedBlockSumCanonical (a : ℝ → ℝ) (x : Fin (n * d) → ℝ) :
    (weightedBlockSumCanonical L m d h Φ hL hin hout).realize a x =
      ∑ k : Fin n, h k • (Φ k).realizeAt a (hin k) (hout k) (blockVec x k) :=
  realize_weightedBlockSum L m d h Φ (blockProjMatrix n d) hL hin hout a x
    (fun k ↦ mulVec_blockProjMatrix k x)

lemma realize_weightedBlockSumCanonical_concatVec (a : ℝ → ℝ) (x : Fin n → Fin d → ℝ) :
    (weightedBlockSumCanonical L m d h Φ hL hin hout).realize a (concatVec x) =
      ∑ k : Fin n, h k • (Φ k).realizeAt a (hin k) (hout k) (x k) := by simp

end CanonicalBlockSum

end WeightedBlockSum

/-! ### Residual Composition-Sum Representation -/

section CompositionSum

/-- Extract the first affine layer of a chain (the single layer if depth `1`). -/
def firstLayer {m n : ℕ} : (c : ANNChain m n) → AffineLayer m (c.dimAt 1)
  | ANNChain.single L => L
  | ANNChain.cons head _ => head

/-- Extract the second affine layer of a depth-`2` chain `c : ANNChain m n`. -/
def secondLayer {m n : ℕ} : (c : ANNChain m n) → AffineLayer (c.dimAt 1) n
  | ANNChain.single _ => ⟨0, 0⟩
  | ANNChain.cons _ (ANNChain.single L) => L
  | ANNChain.cons _ (ANNChain.cons _ _) => ⟨0, 0⟩

private lemma realize_depthTwo {m n : ℕ} (c : ANNChain m n) (hlen : c.length = 2)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    c.realize a x = (secondLayer c).eval (multidimAct a ((firstLayer c).eval x)) := by
  cases c with
  | single _ => simp at hlen
  | cons _ tail =>
    cases tail with
    | single _ => rfl
    | cons _ tail' => have := tail'.one_le_length; simp only [ANNChain.length_cons] at hlen; omega

/-- Vertical stack `x ↦ Fin.append (L₁.eval x) (L₂.eval x)` of two affine layers. -/
def vstackLayer {m k₁ k₂ : ℕ} (L₁ : AffineLayer m k₁) (L₂ : AffineLayer m k₂) :
    AffineLayer m (k₁ + k₂) where
  weight := Matrix.of fun i j ↦
    Fin.addCases (fun i₁ ↦ L₁.weight i₁ j) (fun i₂ ↦ L₂.weight i₂ j) i
  bias := Fin.append L₁.bias L₂.bias

private lemma eval_vstackLayer {m k₁ k₂ : ℕ} (L₁ : AffineLayer m k₁)
    (L₂ : AffineLayer m k₂) (x : Fin m → ℝ) :
    (vstackLayer L₁ L₂).eval x = Fin.append (L₁.eval x) (L₂.eval x) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [vstackLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct]

/-- Horizontal sum `(u, v) ↦ L₁.eval u + L₂.eval v` of two affine layers. -/
def hsumLayer {k₁ k₂ n : ℕ} (L₁ : AffineLayer k₁ n) (L₂ : AffineLayer k₂ n) :
    AffineLayer (k₁ + k₂) n where
  weight := Matrix.of fun i j ↦
    Fin.addCases (fun j₁ ↦ L₁.weight i j₁) (fun j₂ ↦ L₂.weight i j₂) j
  bias := L₁.bias + L₂.bias

private lemma eval_hsumLayer {k₁ k₂ n : ℕ} (L₁ : AffineLayer k₁ n)
    (L₂ : AffineLayer k₂ n) (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ) :
    (hsumLayer L₁ L₂).eval (Fin.append u v) = L₁.eval u + L₂.eval v := by
  ext i
  simp only [hsumLayer, AffineLayer.eval_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
    Fin.append_right]
  ring

/-- Propagate an identity channel of width `i` in parallel with `c₁ : ANNChain k d` using
depth-2 identity layers `I₁, I₂`, adding the identity branch into the final readout layer. -/
def addIdChain {d i : ℕ} (I₁ : AffineLayer d i) (I₂ : AffineLayer i d) :
    {k : ℕ} → ANNChain k d → ANNChain (k + i) d
  | _, ANNChain.single L₁ => ANNChain.single (hsumLayer L₁ I₂)
  | _, ANNChain.cons head₁ tail₁ =>
    ANNChain.cons (head₁.parallel₂ (I₁.comp I₂)) (addIdChain I₁ I₂ tail₁)

private lemma length_addIdChain {d i : ℕ} (I₁ : AffineLayer d i) (I₂ : AffineLayer i d) :
    ∀ {k : ℕ} (c₁ : ANNChain k d), (addIdChain I₁ I₂ c₁).length = c₁.length
  | _, ANNChain.single _ => rfl
  | _, ANNChain.cons _ tail₁ => congrArg Nat.succ (length_addIdChain I₁ I₂ tail₁)

private lemma dims_addIdChain {d i : ℕ} (I₁ : AffineLayer d i) (I₂ : AffineLayer i d) :
    ∀ {k : ℕ} (c₁ : ANNChain k d),
      (addIdChain I₁ I₂ c₁).dims = c₁.dims.dropLast.map (· + i) ++ [d]
  | _, ANNChain.single _ => rfl
  | _, ANNChain.cons _ tail₁ => by
    simp [addIdChain, List.dropLast_cons_of_ne_nil tail₁.dims_ne_nil,
      dims_addIdChain I₁ I₂ tail₁]

private lemma realize_addIdChain {d i : ℕ} (I₁ : AffineLayer d i) (I₂ : AffineLayer i d)
    (a : ℝ → ℝ) (hId : ∀ y : Fin d → ℝ, I₂.eval (multidimAct a (I₁.eval y)) = y) :
    ∀ {k : ℕ} (c₁ : ANNChain k d) (u : Fin k → ℝ) (y : Fin d → ℝ),
      (addIdChain I₁ I₂ c₁).realize a (Fin.append u (multidimAct a (I₁.eval y))) =
        c₁.realize a u + y
  | _, ANNChain.single _, _, y => by
    simp only [addIdChain, ANNChain.realize_single, eval_hsumLayer, hId y]
  | _, ANNChain.cons head₁ tail₁, u, y => by
    simp only [addIdChain, ANNChain.realize_cons, AffineLayer.eval_parallel₂,
      AffineLayer.eval_comp, hId y, multidimAct_append]
    exact realize_addIdChain I₁ I₂ a hId tail₁ (multidimAct a (head₁.eval u)) y

/-- Residual chain `x ↦ R_a(c₂)(x) + R_a(c₁)(R_a(c₂)(x))` from `c₁, c₂ : ANNChain d d` and
depth-2 identity layers `I₁, I₂`. -/
def compSumChain {d i : ℕ} (I₁ : AffineLayer d i) (I₂ : AffineLayer i d)
    (c₁ c₂ : ANNChain d d) : ANNChain d d :=
  match c₁ with
  | ANNChain.single L₁ =>
    (ANNChain.single ⟨L₁.weight + (1 : Matrix (Fin d) (Fin d) ℝ), L₁.bias⟩).comp c₂
  | ANNChain.cons head₁ tail₁ =>
    (ANNChain.cons (vstackLayer head₁ I₁) (addIdChain I₁ I₂ tail₁)).comp c₂

/-- Residual composition-sum network realizing `x ↦ R_a(Φ₂)(x) + R_a(Φ₁)(R_a(Φ₂)(x))`
for `Φ₁, Φ₂, I : ANN` on `ℝ^d → ℝ^d` (where `I` is a depth-2 identity network). -/
def compSum {d : ℕ} (Φ₁ Φ₂ I : ANN)
    (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = d)
    (hin₂ : Φ₂.inDim = d) (hout₂ : Φ₂.outDim = d)
    (hIin : I.inDim = d) (hIout : I.outDim = d) : ANN :=
  let Ic := I.chain.cast hIin hIout
  ANN.mk d d (compSumChain (firstLayer Ic) (secondLayer Ic)
    (Φ₁.chain.cast hin₁ hout₁) (Φ₂.chain.cast hin₂ hout₂))

section CompSumProperties

variable {d : ℕ} (Φ₁ Φ₂ I : ANN)
  (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = d)
  (hin₂ : Φ₂.inDim = d) (hout₂ : Φ₂.outDim = d)
  (hIin : I.inDim = d) (hIout : I.outDim = d)

@[simp, grind =] lemma inDim_compSum :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).inDim = d := rfl

@[simp, grind =] lemma outDim_compSum :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).outDim = d := rfl

/-- Depth of `ANN.compSum Φ₁ Φ₂ I` equals `Φ₁.length + Φ₂.length - 1`. -/
@[simp, grind =] theorem length_compSum :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).length =
      Φ₁.length + Φ₂.length - 1 := by
  have h1 := Φ₁.one_le_length; have h2 := Φ₂.one_le_length
  change (compSumChain _ _ (Φ₁.chain.cast hin₁ hout₁) (Φ₂.chain.cast hin₂ hout₂)).length = _
  have hc1 : (Φ₁.chain.cast hin₁ hout₁).length = Φ₁.length := ANNChain.length_cast _ _ _
  have hc2 : (Φ₂.chain.cast hin₂ hout₂).length = Φ₂.length := ANNChain.length_cast _ _ _
  rw [← hc1, ← hc2]
  cases Φ₁.chain.cast hin₁ hout₁ with
  | single _ => simp [compSumChain, ANNChain.length_comp]
  | cons _ _ =>
    simp only [compSumChain, ANNChain.length_comp, ANNChain.length_cons, length_addIdChain]

/-- Exact dimension tuple of `ANN.compSum`. -/
theorem dims_compSum :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).dims =
      if Φ₁.length = 1 then Φ₂.dims
      else Φ₂.dims.dropLast ++ (Φ₁.hiddenDim.map (· + I.dimAt 1) ++ [d]) := by
  change (compSumChain (firstLayer (I.chain.cast hIin hIout))
    (secondLayer (I.chain.cast hIin hIout))
    (Φ₁.chain.cast hin₁ hout₁) (Φ₂.chain.cast hin₂ hout₂)).dims = _
  have hId1 : (I.chain.cast hIin hIout).dimAt 1 = I.dimAt 1 := ANNChain.dimAt_cast _ _ _ 1
  have h1d : (Φ₁.chain.cast hin₁ hout₁).dims = Φ₁.dims := ANNChain.dims_cast _ _ _
  have h2d : (Φ₂.chain.cast hin₂ hout₂).dims = Φ₂.dims := ANNChain.dims_cast _ _ _
  have h1l : (Φ₁.chain.cast hin₁ hout₁).length = Φ₁.length := ANNChain.length_cast _ _ _
  have h2last : (Φ₂.chain.cast hin₂ hout₂).dims.getLast
      (Φ₂.chain.cast hin₂ hout₂).dims_ne_nil = d := ANNChain.getLast_dims _
  rw [← h1l]
  cases hc : Φ₁.chain.cast hin₁ hout₁ with
  | single _ =>
    simp only [compSumChain, ANNChain.dims_comp, ANNChain.dims_single, List.tail_cons,
      ANNChain.length_single, ↓reduceIte]
    rw [← h2d]
    have hdl := List.dropLast_append_getLast (Φ₂.chain.cast hin₂ hout₂).dims_ne_nil
    rwa [h2last] at hdl
  | cons _ tail₁ =>
    have hne : tail₁.length + 1 ≠ 1 := by have := tail₁.one_le_length; omega
    simp only [compSumChain, ANNChain.dims_comp, ANNChain.dims_cons, List.tail_cons,
      dims_addIdChain, ANNChain.length_cons, hne, ↓reduceIte, h2d, hId1]
    have hhid : Φ₁.hiddenDim = tail₁.dims.dropLast := by
      have : Φ₁.dims = d :: tail₁.dims := by rw [← h1d, hc]; rfl
      simp [hiddenDim_def, this]
    rw [hhid]

/-- Positive-dimension preservation for `ANN.compSum`. -/
theorem hasPosDims_compSum (hpos₁ : Φ₁.HasPosDims) (hpos₂ : Φ₂.HasPosDims) :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).HasPosDims := by
  rw [hasPosDims_def, dims_compSum]
  split_ifs with h1
  · exact hpos₂
  · intro l hl; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hl
    rcases hl with hl₂ | ⟨x, hx, rfl⟩ | rfl
    · exact hpos₂ l (List.dropLast_subset _ hl₂)
    · rw [hiddenDim_def] at hx
      exact Nat.add_pos_left (hpos₁ x (List.mem_of_mem_tail (List.dropLast_subset _ hx))) _
    · exact hin₁ ▸ inDim_pos_of_hasPosDims hpos₁

/-- Realization of `ANN.compSum Φ₁ Φ₂ I`: when `I` has depth `2` and realizes the identity on
`ℝ^d`, `(compSum Φ₁ Φ₂ I).realize a x = R_a(Φ₂)(x) + R_a(Φ₁)(R_a(Φ₂)(x))`. -/
theorem realize_compSum (a : ℝ → ℝ) (hIlen : I.length = 2)
    (hId : ∀ y : Fin d → ℝ, I.realizeAt a hIin hIout y = y) (x : Fin d → ℝ) :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).realize a x =
      Φ₂.realizeAt a hin₂ hout₂ x +
        Φ₁.realizeAt a hin₁ hout₁ (Φ₂.realizeAt a hin₂ hout₂ x) := by
  let Ic := I.chain.cast hIin hIout
  have hIclen : Ic.length = 2 := by rw [ANNChain.length_cast]; exact hIlen
  have hIeval : ∀ y : Fin d → ℝ,
      (secondLayer Ic).eval (multidimAct a ((firstLayer Ic).eval y)) = y := fun y ↦ by
    rw [← realize_depthTwo Ic hIclen a y, ANNChain.realize_cast]; exact hId y
  change (compSumChain (firstLayer Ic) (secondLayer Ic)
    (Φ₁.chain.cast hin₁ hout₁) (Φ₂.chain.cast hin₂ hout₂)).realize a x = _
  have h2r : (Φ₂.chain.cast hin₂ hout₂).realize a x = Φ₂.realizeAt a hin₂ hout₂ x :=
    ANNChain.realize_cast _ _ _ _ _
  have h1r : ∀ y, (Φ₁.chain.cast hin₁ hout₁).realize a y = Φ₁.realizeAt a hin₁ hout₁ y :=
    fun _ ↦ ANNChain.realize_cast _ _ _ _ _
  rw [← h2r, ← h1r]
  cases Φ₁.chain.cast hin₁ hout₁ with
  | single _ =>
    simp only [compSumChain, ANNChain.realize_comp, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.add_mulVec, Matrix.one_mulVec]; abel
  | cons _ tail₁ =>
    simp only [compSumChain, ANNChain.realize_comp, ANNChain.realize_cons, eval_vstackLayer,
      multidimAct_append]
    rw [realize_addIdChain (firstLayer Ic) (secondLayer Ic) a hIeval tail₁, add_comm]

/-- Dimension-transported realization of `ANN.compSum`. -/
theorem realizeAt_compSum (a : ℝ → ℝ) (hIlen : I.length = 2)
    (hId : ∀ y : Fin d → ℝ, I.realizeAt a hIin hIout y = y)
    (hinΨ : (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).inDim = d)
    (houtΨ : (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).outDim = d) (x : Fin d → ℝ) :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).realizeAt a hinΨ houtΨ x =
      Φ₂.realizeAt a hin₂ hout₂ x +
        Φ₁.realizeAt a hin₁ hout₁ (Φ₂.realizeAt a hin₂ hout₂ x) :=
  realize_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout a hIlen hId x

private lemma getD_zero_eq_getElem {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.getD k 0 = l[k] := by simp [List.getD, List.getElem?_eq_getElem hk]

/-- Penultimate-layer width bound for `ANN.compSum`:
`D_{L(Ψ) - 1}(Ψ) ≤ D_{L(Φ₁) - 1}(Φ₁) + i`. -/
theorem dimAt_length_sub_one_compSum_le {i : ℕ} (hI1 : I.dimAt 1 = i)
    (hLast : Φ₂.dimAt (Φ₂.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + i) :
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).dimAt
      ((compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).length - 1) ≤
      Φ₁.dimAt (Φ₁.length - 1) + i := by
  set Ψ := compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout with hΨdef
  have hdims := dims_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout
  have hlen : Ψ.length = Φ₁.length + Φ₂.length - 1 :=
    length_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout
  have h1 := Φ₁.one_le_length; have h2 := Φ₂.one_le_length
  by_cases hL1 : Φ₁.length = 1
  · have hΨd : Ψ.dims = Φ₂.dims := by simpa [hΨdef, hL1] using hdims
    rw [show Ψ.length - 1 = Φ₂.length - 1 by omega, dimAt_eq_of_dims_eq hΨd]; exact hLast
  · have hΨd : Ψ.dims = Φ₂.dims.dropLast ++ (Φ₁.hiddenDim.map (· + i) ++ [d]) := by
      simpa [hΨdef, hL1, hI1] using hdims
    have hlen_drop : Φ₂.dims.dropLast.length = Φ₂.length := by
      rw [List.length_dropLast, length_dims]; omega
    have hlen_hid : Φ₁.hiddenDim.length = Φ₁.length - 1 := by
      rw [length_hiddenDim, hiddenLength_def]
    have hidx : Ψ.length - 1 = Φ₂.length + (Φ₁.length - 2) := by omega
    refine le_of_eq ?_
    rw [dimAt_def, hΨd, hidx, getD_zero_eq_getElem (by simp [hlen_drop, hlen_hid]; omega),
      List.getElem_append_right (by omega)]
    simp only [hlen_drop, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp [hlen_hid]; omega), List.getElem_map]
    congr 1; rw [dimAt_def, getD_zero_eq_getElem (by rw [length_dims]; omega)]
    simp only [hiddenDim_def, List.getElem_dropLast, List.getElem_tail]; congr 1; omega

end CompSumProperties

/-- Pure natural-number algebraic inequality behind the `compSum` parameter bound. -/
private lemma paramCount_compSum_nat_ineq {d i L₁ P I_p a₁ a₂ : ℕ}
    (hd : 1 ≤ d) (hi_lo : 2 ≤ i) (hi_hi : i ≤ 2 * d)
    (hL1 : 2 ≤ L₁) (hI : I_p = 2 * d * i + d + i)
    (hP_two : a₁ * (d + 1) + d * (a₂ + 1) ≤ P) (h2len : 2 * L₁ ≤ P) :
    4 * ((a₁ + i) * (a₂ + i + 1) + (P + i * P + (L₁ - 1) * (i * (i + 1)))) ≤
      (I_p + 2 * P) ^ 2 := by
  have ha_sum : a₁ + a₂ + 1 ≤ P := by
    have := Nat.le_mul_of_pos_right a₁ (show 0 < d + 1 by omega)
    have := Nat.le_mul_of_pos_left (a₂ + 1) hd; omega
  have h4a : 4 * (a₁ * (a₂ + 1)) ≤ P ^ 2 := by
    have hsq : 4 * (a₁ * (a₂ + 1)) ≤ (a₁ + (a₂ + 1)) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a₁ : ℤ) - (a₂ + 1 : ℤ))]
    exact le_trans hsq (Nat.pow_le_pow_left (by omega) 2)
  have hI_sq : i ^ 2 ≤ 2 * d * i := by rw [sq]; exact Nat.mul_le_mul_right i hi_hi
  have hI_ge : i ^ 2 + i + 1 ≤ I_p := by omega
  have h4L : 4 * ((L₁ - 1) * (i * (i + 1))) + 4 * (i ^ 2 + i) ≤ 2 * P * (i ^ 2 + i) := by
    have hmul := Nat.mul_le_mul_right (i ^ 2 + i) (show 2 * (L₁ - 1) ≤ P - 2 by omega)
    have h1 : 4 * ((L₁ - 1) * (i * (i + 1))) ≤ 2 * (P - 2) * (i ^ 2 + i) := by
      have := Nat.mul_le_mul_left 2 hmul
      linarith [show 4 * ((L₁ - 1) * (i * (i + 1))) = 2 * (2 * (L₁ - 1) * (i ^ 2 + i)) by ring,
        show 2 * ((P - 2) * (i ^ 2 + i)) = 2 * (P - 2) * (i ^ 2 + i) by ring]
    have h2 : 2 * (P - 2) * (i ^ 2 + i) + 4 * (i ^ 2 + i) = 2 * P * (i ^ 2 + i) := by
      zify [show 2 ≤ P by omega]; ring
    omega
  have h2PI : 2 * P * (i ^ 2 + i) ≤ 2 * P * I_p := Nat.mul_le_mul_left _ (by omega)
  have h4i : 4 * i * (a₁ + a₂ + 1) ≤ 4 * i * P := Nat.mul_le_mul_left _ ha_sum
  have htail : 8 * i * P + 4 * P ≤ I_p ^ 2 + 2 * I_p * P + 3 * P ^ 2 := by
    have hlin : 8 * i + 4 ≤ 2 * I_p + 3 * P := by
      by_cases hi2 : i = 2
      · subst hi2; omega
      · have hi3 : 3 * i ≤ i ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right i (by omega)
        omega
    have hmul := Nat.mul_le_mul_right P hlin
    have h1 : 8 * i * P + 4 * P = (8 * i + 4) * P := by ring
    have h2 : (2 * I_p + 3 * P) * P = 2 * I_p * P + 3 * P ^ 2 := by ring
    omega
  have h4_le : 4 * ((a₁ + i) * (a₂ + i + 1) + (P + i * P + (L₁ - 1) * (i * (i + 1)))) ≤
      4 * (a₁ * (a₂ + 1)) + (4 * i * (a₁ + a₂ + 1) + 4 * i * P + 4 * P) +
        (4 * ((L₁ - 1) * (i * (i + 1))) + 4 * (i ^ 2 + i)) := by
    have heq : 4 * ((a₁ + i) * (a₂ + i + 1) + (P + i * P + (L₁ - 1) * (i * (i + 1)))) + 4 * i =
        4 * (a₁ * (a₂ + 1)) + (4 * i * (a₁ + a₂ + 1) + 4 * i * P + 4 * P) +
          (4 * ((L₁ - 1) * (i * (i + 1))) + 4 * (i ^ 2 + i)) := by ring
    omega
  have hstep1 : 4 * i * (a₁ + a₂ + 1) + 4 * i * P + 4 * P ≤ 8 * i * P + 4 * P := by
    have : 4 * i * P + 4 * i * P = 8 * i * P := by ring
    omega
  calc 4 * ((a₁ + i) * (a₂ + i + 1) + (P + i * P + (L₁ - 1) * (i * (i + 1))))
      ≤ 4 * (a₁ * (a₂ + 1)) + (4 * i * (a₁ + a₂ + 1) + 4 * i * P + 4 * P) +
          (4 * ((L₁ - 1) * (i * (i + 1))) + 4 * (i ^ 2 + i)) := h4_le
    _ ≤ P ^ 2 + (I_p ^ 2 + 2 * I_p * P + 3 * P ^ 2) + 2 * P * I_p :=
        Nat.add_le_add (Nat.add_le_add h4a (le_trans hstep1 htail)) (le_trans h4L h2PI)
    _ = (I_p + 2 * P) ^ 2 := by ring

private lemma paramCount_lower_bounds {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = d) (hPos : Φ.HasPosDims) (hL : 2 ≤ Φ.length) :
    Φ.dimAt 1 * (d + 1) + d * (Φ.dimAt (Φ.length - 1) + 1) ≤ Φ.paramCount ∧
    2 * Φ.length ≤ Φ.paramCount ∧
    ∑ j ∈ Finset.range (Φ.length - 1),
      (Φ.dimAt (j + 2) * (Φ.dimAt (j + 1) + 1)) ≤ Φ.paramCount ∧
    ∑ j ∈ Finset.range (Φ.length - 1),
      (Φ.dimAt (j + 2) + Φ.dimAt (j + 1)) ≤ Φ.paramCount := by
  have hdim_pos : ∀ j ≤ Φ.length, 1 ≤ Φ.dimAt j := fun j hj ↦ (Φ.hasPosDims_iff.mp hPos) j hj
  have hP_two : Φ.dimAt 1 * (d + 1) + d * (Φ.dimAt (Φ.length - 1) + 1) ≤ Φ.paramCount := by
    rw [paramCount_eq_sum_dimAt]
    have hsub : ({0, Φ.length - 1} : Finset ℕ) ⊆ Finset.range Φ.length := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum := Finset.sum_le_sum_of_subset hsub (f := fun r ↦ Φ.dimAt (r + 1) * (Φ.dimAt r + 1))
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ Φ.length - 1), dimAt_zero, hin,
      show Φ.length - 1 + 1 = Φ.length by omega, dimAt_length, hout] at hsum
    exact hsum
  have h2len : 2 * Φ.length ≤ Φ.paramCount := by
    rw [paramCount_eq_sum_dimAt,
      ← show ∑ _k ∈ Finset.range Φ.length, 2 = 2 * Φ.length by simp [Nat.mul_comm]]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have h1 := hdim_pos (k + 1) (by omega); have h2 := hdim_pos k (by omega)
    exact le_trans (by omega : 2 ≤ 1 * (1 + 1)) (Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1))
  have hmid : ∑ j ∈ Finset.range (Φ.length - 1),
      (Φ.dimAt (j + 2) * (Φ.dimAt (j + 1) + 1)) ≤ Φ.paramCount := by
    rw [paramCount_eq_sum_dimAt, show Φ.length = (Φ.length - 1) + 1 by omega,
      Finset.sum_range_succ']
    exact Nat.le_add_right _ _
  have hl : ∑ j ∈ Finset.range (Φ.length - 1),
      (Φ.dimAt (j + 2) + Φ.dimAt (j + 1)) ≤ Φ.paramCount := by
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hmid
    rw [Finset.mem_range] at hj
    have hmul := Nat.le_mul_of_pos_left (Φ.dimAt (j + 1)) (hdim_pos (j + 2) (by omega))
    rw [Nat.mul_add, Nat.mul_one]; omega
  exact ⟨hP_two, h2len, hmid, hl⟩

section CompSumBounds

variable {d i : ℕ} (Φ₁ Φ₂ I : ANN)
  (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = d)
  (hin₂ : Φ₂.inDim = d) (hout₂ : Φ₂.outDim = d)
  (hIin : I.inDim = d) (hIout : I.outDim = d)

private lemma paramCount_compSum_aux (hIlen : I.length = 2) (hI1 : I.dimAt 1 = i)
    (hi_lo : 2 ≤ i) (hi_hi : i ≤ 2 * d) (hPos₁ : Φ₁.HasPosDims) (hL1 : 2 ≤ Φ₁.length)
    (hLast : Φ₂.dimAt (Φ₂.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + i) :
    ((compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).paramCount : ℝ) ≤
      (Φ₂.paramCount : ℝ) +
        ((1 / 2 : ℝ) * (I.paramCount : ℝ) + (Φ₁.paramCount : ℝ)) ^ 2 := by
  set Ψ := compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout with hΨdef
  have h2 := Φ₂.one_le_length; have hL1_ne : Φ₁.length ≠ 1 := by omega
  have hΨlen : Ψ.length = Φ₁.length + Φ₂.length - 1 :=
    length_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout
  have hΨd : Ψ.dims = Φ₂.dims.dropLast ++ (Φ₁.hiddenDim.map (· + i) ++ [d]) := by
    simpa [hΨdef, hL1_ne, hI1] using dims_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout
  have hlen_drop : Φ₂.dims.dropLast.length = Φ₂.length := by
    rw [List.length_dropLast, length_dims]; omega
  have hlen_hid : Φ₁.hiddenDim.length = Φ₁.length - 1 := by rw [length_hiddenDim, hiddenLength_def]
  have hΨdim_lt : ∀ k < Φ₂.length, Ψ.dimAt k = Φ₂.dimAt k := fun k hk ↦ by
    rw [dimAt_def, hΨd, getD_zero_eq_getElem (by simp [hlen_drop, hlen_hid]; omega),
      List.getElem_append_left (by omega), dimAt_def,
      getD_zero_eq_getElem (by rw [length_dims]; omega)]
    simp [List.getElem_dropLast]
  have hΨdim_mid : ∀ j, 1 ≤ j → j < Φ₁.length →
      Ψ.dimAt (Φ₂.length - 1 + j) = Φ₁.dimAt j + i := fun j hj1 hjL ↦ by
    rw [dimAt_def, hΨd, getD_zero_eq_getElem (by simp [hlen_drop, hlen_hid]; omega),
      List.getElem_append_right (by omega)]
    simp only [show Φ₂.length - 1 + j - Φ₂.dims.dropLast.length = j - 1 by omega]
    rw [List.getElem_append_left (by simp [hlen_hid]; omega), List.getElem_map]
    congr 1; rw [dimAt_def, getD_zero_eq_getElem (by rw [length_dims]; omega)]
    simp only [hiddenDim_def, List.getElem_dropLast, List.getElem_tail]; congr 1; omega
  have hΨdim_end : Ψ.dimAt (Φ₂.length - 1 + Φ₁.length) = d := by
    rw [show Φ₂.length - 1 + Φ₁.length = Ψ.length by omega, dimAt_length, hΨdef, outDim_compSum]
  let S := ∑ j ∈ Finset.range Φ₁.length,
    Ψ.dimAt (Φ₂.length - 1 + j + 1) * (Ψ.dimAt (Φ₂.length - 1 + j) + 1)
  have hΨ_le_nat : Ψ.paramCount ≤ Φ₂.paramCount + S := by
    have hsplit : Ψ.paramCount =
        (∑ k ∈ Finset.range (Φ₂.length - 1), Φ₂.dimAt (k + 1) * (Φ₂.dimAt k + 1)) + S := by
      rw [paramCount_eq_sum_dimAt, show Ψ.length = (Φ₂.length - 1) + Φ₁.length by omega,
        Finset.sum_range_add]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [hΨdim_lt (k + 1) (by omega), hΨdim_lt k (by omega)]
    have hΦ₂_split : Φ₂.paramCount =
        (∑ k ∈ Finset.range (Φ₂.length - 1), Φ₂.dimAt (k + 1) * (Φ₂.dimAt k + 1)) +
        d * (Φ₂.dimAt (Φ₂.length - 1) + 1) := by
      rw [paramCount_eq_sum_dimAt, show Φ₂.length = (Φ₂.length - 1) + 1 by omega,
        Finset.sum_range_succ, show Φ₂.length - 1 + 1 = Φ₂.length by omega, dimAt_length, hout₂]
    omega
  suffices hnat : 4 * S ≤ (I.paramCount + 2 * Φ₁.paramCount) ^ 2 by
    have hcast : (4 : ℝ) * (S : ℝ) ≤
        ((I.paramCount : ℝ) + 2 * (Φ₁.paramCount : ℝ)) ^ 2 := by exact_mod_cast hnat
    have hΨ_le_real : (Ψ.paramCount : ℝ) ≤ (Φ₂.paramCount : ℝ) + (S : ℝ) := by
      exact_mod_cast hΨ_le_nat
    nlinarith
  have hI_param : I.paramCount = 2 * d * i + d + i := by
    rw [paramCount_eq_sum_dimAt, hIlen, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show I.dimAt 2 = d by rw [← hIlen, dimAt_length, hIout], dimAt_zero, hIin, hI1]; ring
  have hd_pos : 1 ≤ d := by have := inDim_pos_of_hasPosDims hPos₁; omega
  obtain ⟨hP_two, h2len_le, hsum_mid_le, hsum_l_le⟩ :=
    paramCount_lower_bounds Φ₁ hin₁ hout₁ hPos₁ hL1
  have hterm_j0 : Ψ.dimAt (Φ₂.length - 1 + 0 + 1) * (Ψ.dimAt (Φ₂.length - 1 + 0) + 1) ≤
      (Φ₁.dimAt 1 + i) * (Φ₁.dimAt (Φ₁.length - 1) + i + 1) := by
    rw [add_zero, hΨdim_mid 1 le_rfl (by omega), hΨdim_lt (Φ₂.length - 1) (by omega)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hLast 1)
  have hterm_rest : ∀ j ∈ Finset.range (Φ₁.length - 1),
      Ψ.dimAt (Φ₂.length - 1 + (j + 1) + 1) * (Ψ.dimAt (Φ₂.length - 1 + (j + 1)) + 1) ≤
        (Φ₁.dimAt (j + 2) + i) * (Φ₁.dimAt (j + 1) + i + 1) := fun j hj ↦ by
    rw [Finset.mem_range] at hj; rw [hΨdim_mid (j + 1) (by omega) (by omega)]
    by_cases hlast : j + 2 < Φ₁.length
    · rw [show Φ₂.length - 1 + (j + 1) + 1 = Φ₂.length - 1 + (j + 2) by omega,
        hΨdim_mid (j + 2) (by omega) hlast]
    · rw [show Φ₂.length - 1 + (j + 1) + 1 = Φ₂.length - 1 + Φ₁.length by omega,
        hΨdim_end, show j + 2 = Φ₁.length by omega, dimAt_length, hout₁]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right d i)
  have hsuf_split : S =
      Ψ.dimAt (Φ₂.length - 1 + 0 + 1) * (Ψ.dimAt (Φ₂.length - 1 + 0) + 1) +
      ∑ j ∈ Finset.range (Φ₁.length - 1),
        Ψ.dimAt (Φ₂.length - 1 + (j + 1) + 1) *
          (Ψ.dimAt (Φ₂.length - 1 + (j + 1)) + 1) := by
    dsimp only [S]
    conv_lhs => rw [show Φ₁.length = (Φ₁.length - 1) + 1 by omega]
    rw [Finset.sum_range_succ', add_comm]
  have hrest_le : ∑ j ∈ Finset.range (Φ₁.length - 1),
      Ψ.dimAt (Φ₂.length - 1 + (j + 1) + 1) * (Ψ.dimAt (Φ₂.length - 1 + (j + 1)) + 1) ≤
      Φ₁.paramCount + i * Φ₁.paramCount + (Φ₁.length - 1) * (i * (i + 1)) := by
    calc ∑ j ∈ Finset.range (Φ₁.length - 1),
          Ψ.dimAt (Φ₂.length - 1 + (j + 1) + 1) * (Ψ.dimAt (Φ₂.length - 1 + (j + 1)) + 1)
        ≤ ∑ j ∈ Finset.range (Φ₁.length - 1),
            (Φ₁.dimAt (j + 2) + i) * (Φ₁.dimAt (j + 1) + i + 1) :=
          Finset.sum_le_sum hterm_rest
      _ = ∑ j ∈ Finset.range (Φ₁.length - 1),
            (Φ₁.dimAt (j + 2) * (Φ₁.dimAt (j + 1) + 1) +
              i * (Φ₁.dimAt (j + 2) + Φ₁.dimAt (j + 1)) + i * (i + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ j ∈ Finset.range (Φ₁.length - 1),
            Φ₁.dimAt (j + 2) * (Φ₁.dimAt (j + 1) + 1)) +
          i * (∑ j ∈ Finset.range (Φ₁.length - 1),
            (Φ₁.dimAt (j + 2) + Φ₁.dimAt (j + 1))) +
          (Φ₁.length - 1) * (i * (i + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ Φ₁.paramCount + i * Φ₁.paramCount + (Φ₁.length - 1) * (i * (i + 1)) :=
          Nat.add_le_add_right
            (Nat.add_le_add hsum_mid_le (Nat.mul_le_mul_left i hsum_l_le)) _
  rw [hsuf_split]
  exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add hterm_j0 hrest_le))
    (paramCount_compSum_nat_ineq hd_pos hi_lo hi_hi hL1 hI_param hP_two h2len_le)

/-- Parameter count bound for `ANN.compSum`:
`P(Ψ) ≤ P(Φ₂) + ((1 / 2) * P(I) + P(Φ₁))^2`. -/
theorem paramCount_compSum_le (hIlen : I.length = 2) (hI1 : I.dimAt 1 = i)
    (hi_lo : 2 ≤ i) (hi_hi : i ≤ 2 * d) (hPos₁ : Φ₁.HasPosDims)
    (hLast : Φ₂.dimAt (Φ₂.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + i) :
    ((compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).paramCount : ℝ) ≤
      (Φ₂.paramCount : ℝ) +
        ((1 / 2 : ℝ) * (I.paramCount : ℝ) + (Φ₁.paramCount : ℝ)) ^ 2 := by
  by_cases hL1 : Φ₁.length = 1
  · have hdims : (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).dims = Φ₂.dims := by
      simpa [hL1] using dims_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout
    rw [paramCount_eq_of_dims_eq hdims]
    linarith [sq_nonneg ((1 / 2 : ℝ) * (I.paramCount : ℝ) + (Φ₁.paramCount : ℝ))]
  · have hL1_ge : 2 ≤ Φ₁.length := by have := Φ₁.one_le_length; omega
    exact paramCount_compSum_aux Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout hIlen hI1
      hi_lo hi_hi hPos₁ hL1_ge hLast

/-- Existential residual composition-sum representation theorem: given `Φ₁, Φ₂` on `ℝ^d → ℝ^d`
and a depth-`2` identity network `I` (`2 ≤ i ≤ 2 * d`), produces `Ψ : ANN` realizing
`x ↦ R_a(Φ₂)(x) + R_a(Φ₁)(R_a(Φ₂)(x))` with sharp penultimate-layer width and parameter
bounds. -/
theorem exists_compSum (a : ℝ → ℝ) (ha : Continuous a) (hIlen : I.length = 2)
    (hI1 : I.dimAt 1 = i) (hi_lo : 2 ≤ i) (hi_hi : i ≤ 2 * d) (hPos₁ : Φ₁.HasPosDims)
    (hLast : Φ₂.dimAt (Φ₂.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + i)
    (hId : ∀ y : Fin d → ℝ, I.realizeAt a hIin hIout y = y) :
    ∃ Ψ : ANN, Ψ.inDim = d ∧ Ψ.outDim = d ∧ Ψ.length = Φ₁.length + Φ₂.length - 1 ∧
      Continuous (Ψ.realize a) ∧
      (∀ (hinΨ : Ψ.inDim = d) (houtΨ : Ψ.outDim = d) (x : Fin d → ℝ),
        Ψ.realizeAt a hinΨ houtΨ x =
          Φ₂.realizeAt a hin₂ hout₂ x +
            Φ₁.realizeAt a hin₁ hout₁ (Φ₂.realizeAt a hin₂ hout₂ x)) ∧
      Ψ.dimAt (Ψ.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + i ∧
      (Ψ.paramCount : ℝ) ≤ (Φ₂.paramCount : ℝ) +
        ((1 / 2 : ℝ) * (I.paramCount : ℝ) + (Φ₁.paramCount : ℝ)) ^ 2 :=
  ⟨compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout, rfl, rfl,
    length_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout,
    (compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout).continuous_realize ha,
    fun hinΨ houtΨ x ↦
      realizeAt_compSum Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout a hIlen hId hinΨ houtΨ x,
    dimAt_length_sub_one_compSum_le Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout hI1 hLast,
    paramCount_compSum_le Φ₁ Φ₂ I hin₁ hout₁ hin₂ hout₂ hIin hIout hIlen hI1 hi_lo hi_hi
      hPos₁ hLast⟩

end CompSumBounds

section CompSumRelu

variable {d : ℕ} (Φ₁ Φ₂ : ANN)
  (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = d)
  (hin₂ : Φ₂.inDim = d) (hout₂ : Φ₂.outDim = d)

/-- Specialization of `ANN.compSum` to the `d`-dimensional ReLU identity `ANN.idRelu d`. -/
def compSumRelu : ANN :=
  compSum Φ₁ Φ₂ (idRelu d) hin₁ hout₁ hin₂ hout₂ (inDim_idRelu d) (outDim_idRelu d)

@[simp, grind =] lemma inDim_compSumRelu :
    (compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).inDim = d := rfl

@[simp, grind =] lemma outDim_compSumRelu :
    (compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).outDim = d := rfl

@[simp, grind =] lemma length_compSumRelu :
    (compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).length = Φ₁.length + Φ₂.length - 1 :=
  length_compSum Φ₁ Φ₂ (idRelu d) hin₁ hout₁ hin₂ hout₂
    (inDim_idRelu d) (outDim_idRelu d)

/-- Realization of `ANN.compSumRelu` under `relu`:
`x ↦ R_relu(Φ₂)(x) + R_relu(Φ₁)(R_relu(Φ₂)(x))`. -/
@[simp, grind =] theorem realize_compSumRelu (x : Fin d → ℝ) :
    (compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).realize relu x =
      Φ₂.realizeAt relu hin₂ hout₂ x +
        Φ₁.realizeAt relu hin₁ hout₁ (Φ₂.realizeAt relu hin₂ hout₂ x) :=
  realize_compSum Φ₁ Φ₂ (idRelu d) hin₁ hout₁ hin₂ hout₂
    (inDim_idRelu d) (outDim_idRelu d) relu (length_idRelu d) (realize_idRelu d) x

/-- Penultimate-layer width bound for `ANN.compSumRelu`. -/
theorem dimAt_length_sub_one_compSumRelu_le
    (hLast : Φ₂.dimAt (Φ₂.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + 2 * d) :
    (compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).dimAt
      ((compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).length - 1) ≤
      Φ₁.dimAt (Φ₁.length - 1) + 2 * d :=
  dimAt_length_sub_one_compSum_le Φ₁ Φ₂ (idRelu d) hin₁ hout₁ hin₂ hout₂
    (inDim_idRelu d) (outDim_idRelu d) (dimAt_idRelu_one d) hLast

/-- Parameter count bound for `ANN.compSumRelu` when `1 ≤ d`:
`P(Ψ) ≤ P(Φ₂) + ((1 / 2) * P(I_d) + P(Φ₁))^2`. -/
theorem paramCount_compSumRelu_le (hd : 1 ≤ d) (hPos₁ : Φ₁.HasPosDims)
    (hLast : Φ₂.dimAt (Φ₂.length - 1) ≤ Φ₁.dimAt (Φ₁.length - 1) + 2 * d) :
    ((compSumRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂).paramCount : ℝ) ≤
      (Φ₂.paramCount : ℝ) +
        ((1 / 2 : ℝ) * ((idRelu d).paramCount : ℝ) + (Φ₁.paramCount : ℝ)) ^ 2 :=
  paramCount_compSum_le Φ₁ Φ₂ (idRelu d) hin₁ hout₁ hin₂ hout₂
    (inDim_idRelu d) (outDim_idRelu d) (length_idRelu d) (dimAt_idRelu_one d)
    (by omega) le_rfl hPos₁ hLast

end CompSumRelu

/-- Non-vacuity witness for `ANN.compSumRelu` on `ℝ²` (`d = 2`) with depth-2 networks:
`compSumRelu (idRelu 2) (idRelu 2)` has depth `3`, strictly positive dimensions `[2, 4, 8, 2]`,
and realizes `x ↦ 2 • x` under `relu`. -/
theorem exists_nontrivial_compSumRelu :
    ∃ Ψ : ANN, Ψ.inDim = 2 ∧ Ψ.outDim = 2 ∧ Ψ.length = 3 ∧ Ψ.HasPosDims ∧
      (∀ (hin : Ψ.inDim = 2) (hout : Ψ.outDim = 2) (x : Fin 2 → ℝ),
        Ψ.realizeAt relu hin hout x = (2 : ℝ) • x) :=
  ⟨compSumRelu (idRelu 2) (idRelu 2) (inDim_idRelu 2) (outDim_idRelu 2)
      (inDim_idRelu 2) (outDim_idRelu 2),
    rfl, rfl, by simp,
    hasPosDims_compSum _ _ _ _ _ _ _ _ _ (hasPosDims_idRelu (by decide))
      (hasPosDims_idRelu (by decide)),
    fun _ _ x ↦ by
      have hr := realize_compSumRelu (idRelu 2) (idRelu 2) (inDim_idRelu 2) (outDim_idRelu 2)
        (inDim_idRelu 2) (outDim_idRelu 2) x
      simp only [realize_idRelu] at hr; exact hr.trans (two_smul ℝ x).symm⟩

end CompositionSum
end ANN
end NeuralNetwork
