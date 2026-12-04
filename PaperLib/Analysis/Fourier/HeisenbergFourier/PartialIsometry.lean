module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.BargmannRep

/-!
# Bargmann–Fock Partial Isometries and Hilbert–Schmidt Basis

This module defines the coordinatewise positive and negative parts $m^+, m^- \in \mathbb{N}^n$
of $m \in \mathbb{Z}^n$, the canonical unitary congruence
`PaperLib.CRHeisenberg.bargmannNegEquiv` between $\mathcal{H}_{|-\lambda|}$ and
$\mathcal{H}_{|\lambda|}$,
and the rank-one partial isometries $W_\alpha^m(\lambda) \in \mathcal{B}(\mathcal{H}_{|\lambda|})$
forming an orthonormal Hilbert–Schmidt system on $\mathcal{H}_{|\lambda|}$.

## Main declarations

- `PaperLib.CRHeisenberg.intPosPart`, `PaperLib.CRHeisenberg.intNegPart`:
  coordinatewise positive and negative parts $m^+, m^- \in \mathbb{N}^n$ of $m \in \mathbb{Z}^n$.
- `PaperLib.CRHeisenberg.bargmannNegEquiv`, `PaperLib.CRHeisenberg.bargmannNegEquiv_basis`:
  canonical unitary equivalence $\mathcal{H}_{|-\lambda|} \xrightarrow{\sim}
  \mathcal{H}_{|\lambda|}$ mapping $F_{\beta, |-\lambda|}$ to $F_{\beta, |\lambda|}$.
- `PaperLib.CRHeisenberg.bargmannPartialIsometry`,
  `PaperLib.CRHeisenberg.bargmannPartialIsometry_apply_basis`,
  `PaperLib.CRHeisenberg.bargmannPartialIsometry_neg`,
  `PaperLib.CRHeisenberg.isHilbertSchmidt_bargmannPartialIsometry`,
  `PaperLib.CRHeisenberg.hilbertSchmidtInner_bargmannPartialIsometry`,
  `PaperLib.CRHeisenberg.hasSum_hilbertSchmidtNorm_sq_bargmannPartialIsometry`:
  partial isometries $W_\alpha^m(\lambda)$, the reflection-adjoint law
  $W_\alpha^m(-\lambda) \leftrightarrow W_\alpha^m(\lambda)^*$, Hilbert–Schmidt norm $1$,
  orthonormality, and Parseval completeness in the Hilbert–Schmidt ideal.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace PaperLib.CRHeisenberg

/-! ### 1. Integer Positive/Negative Parts and Reflection Congruence -/

section NegEquiv

/-- Coordinatewise positive part $m^+ \in \mathbb{N}^n$ of $m \in \mathbb{Z}^n$. -/
def intPosPart {n : ℕ} (m : Fin n → ℤ) : Fin n → ℕ :=
  fun j ↦ (max (m j) 0).toNat

/-- Coordinatewise negative part $m^- \in \mathbb{N}^n$ of $m \in \mathbb{Z}^n$. -/
def intNegPart {n : ℕ} (m : Fin n → ℤ) : Fin n → ℕ :=
  fun j ↦ (max (-m j) 0).toNat

/-- Definitional unfolding of `PaperLib.CRHeisenberg.intPosPart`. -/
theorem intPosPart_def {n : ℕ} (m : Fin n → ℤ) (j : Fin n) :
    intPosPart m j = (max (m j) 0).toNat := by rfl

/-- Definitional unfolding of `PaperLib.CRHeisenberg.intNegPart`. -/
theorem intNegPart_def {n : ℕ} (m : Fin n → ℤ) (j : Fin n) :
    intNegPart m j = (max (-m j) 0).toNat := by rfl

@[simp, grind =]
theorem intPosPart_zero {n : ℕ} : intPosPart (0 : Fin n → ℤ) = 0 := by
  ext j; simp [intPosPart_def]

@[simp, grind =]
theorem intNegPart_zero {n : ℕ} : intNegPart (0 : Fin n → ℤ) = 0 := by
  ext j; simp [intNegPart_def]

@[simp, grind =]
theorem intPosPart_neg {n : ℕ} (m : Fin n → ℤ) : intPosPart (-m) = intNegPart m := by
  ext j; simp [intPosPart_def, intNegPart_def]

@[simp, grind =]
theorem intNegPart_neg {n : ℕ} (m : Fin n → ℤ) : intNegPart (-m) = intPosPart m := by
  ext j; simp [intPosPart_def, intNegPart_def]

private lemma neg_memLp_of_memLp {lam : ℝ} {n : ℕ} (F : bargmannSpace (-lam) n) :
    MemLp (fun ζ : Fin n → ℂ ↦ F ζ) 2 (gaussianPiMeasure (2 * |lam|) n) := by
  simpa only [← abs_neg lam] using F.memLp

private lemma invNeg_memLp_of_memLp {lam : ℝ} {n : ℕ} (G : bargmannSpace lam n) :
    MemLp (fun ζ : Fin n → ℂ ↦ G ζ) 2 (gaussianPiMeasure (2 * |-lam|) n) := by
  simpa only [abs_neg lam] using G.memLp

/-- Canonical unitary congruence $\mathcal{H}_{|-\lambda|} \xrightarrow{\sim}
\mathcal{H}_{|\lambda|}$ reconciling the non-definitional equality `|-lam| = |lam|`. -/
def bargmannNegEquiv (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) :
    bargmannSpace (-lam) n ≃ₗᵢ[ℂ] bargmannSpace lam n :=
  have : Fact (0 < 2 * |lam|) := ⟨mul_pos zero_lt_two (abs_pos.mpr hlam)⟩
  have : Fact (0 < 2 * |-lam|) := ⟨mul_pos zero_lt_two (abs_pos.mpr (neg_ne_zero.mpr hlam))⟩
  { toFun := fun F ↦ MultiBargmannFockSpace.ofEntire F.differentiable (neg_memLp_of_memLp F)
    invFun := fun G ↦ MultiBargmannFockSpace.ofEntire G.differentiable (invNeg_memLp_of_memLp G)
    map_add' := fun _ _ ↦ by ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    map_smul' := fun _ _ ↦ by ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    left_inv := fun _ ↦ by ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    right_inv := fun _ ↦ by ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    norm_map' := fun F ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral]
      change (∫ ζ : Fin n → ℂ,
          ‖(MultiBargmannFockSpace.ofEntire F.differentiable (neg_memLp_of_memLp F)) ζ‖ ^ 2
          ∂gaussianPiMeasure (2 * |lam|) n) = _
      have habs : 2 * |-lam| = 2 * |lam| := by rw [abs_neg]
      simp_rw [MultiBargmannFockSpace.ofEntire_apply, habs] }

@[simp, grind =]
theorem bargmannNegEquiv_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (F : bargmannSpace (-lam) n) (ζ : Fin n → ℂ) :
    bargmannNegEquiv lam hlam n F ζ = F ζ := by
  have : Fact (0 < 2 * |lam|) := ⟨mul_pos zero_lt_two (abs_pos.mpr hlam)⟩
  unfold bargmannNegEquiv
  change (MultiBargmannFockSpace.ofEntire F.differentiable (neg_memLp_of_memLp F)) ζ = _
  rw [MultiBargmannFockSpace.ofEntire_apply]

@[simp, grind =]
theorem bargmannNegEquiv_symm_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (G : bargmannSpace lam n) (ζ : Fin n → ℂ) :
    (bargmannNegEquiv lam hlam n).symm G ζ = G ζ := by
  have : Fact (0 < 2 * |-lam|) := ⟨mul_pos zero_lt_two (abs_pos.mpr (neg_ne_zero.mpr hlam))⟩
  unfold bargmannNegEquiv
  change (MultiBargmannFockSpace.ofEntire G.differentiable (invNeg_memLp_of_memLp G)) ζ = _
  rw [MultiBargmannFockSpace.ofEntire_apply]

@[simp]
theorem bargmannNegEquiv_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (β : Fin n → ℕ) :
    bargmannNegEquiv lam hlam n (bargmannBasis (-lam) (neg_ne_zero.mpr hlam) n β) =
      bargmannBasis lam hlam n β := by
  ext ζ
  rw [bargmannNegEquiv_apply, bargmannBasis_apply (neg_ne_zero.mpr hlam),
    bargmannBasis_apply hlam, abs_neg]

end NegEquiv

/-! ### 2. Partial Isometries $W_\alpha^m(\lambda)$ and Hilbert–Schmidt Basis -/

section PartialIsometries

private lemma intPosNeg_bij {n : ℕ} :
    Function.Bijective (fun p : (Fin n → ℤ) × (Fin n → ℕ) ↦
      (p.2 + intPosPart p.1, p.2 + intNegPart p.1)) := by
  let inv : (Fin n → ℕ) × (Fin n → ℕ) → (Fin n → ℤ) × (Fin n → ℕ) :=
    fun q ↦ (fun j ↦ (q.1 j : ℤ) - (q.2 j : ℤ), fun j ↦ min (q.1 j) (q.2 j))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro ⟨m, α⟩
    ext j
    · dsimp [inv, intPosPart, intNegPart]; omega
    · dsimp [inv, intPosPart, intNegPart]; omega
  · intro ⟨β, γ⟩
    ext j <;> (dsimp [inv, intPosPart, intNegPart]; omega)

/-- The partial isometry $W_\alpha^m(\lambda) \in \mathcal{B}(\mathcal{H}_{|\lambda|})$
for $\lambda > 0$, $W_\alpha^m(\lambda) F_{\beta, \lambda} =
(-1)^{|m^+|} \delta_{\alpha + m^+, \beta} F_{\alpha + m^-, \lambda}$, and for $\lambda < 0$,
$W_\alpha^m(\lambda) = (W_\alpha^m(-\lambda))^*$.
-/
def bargmannPartialIsometry (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : Fin n → ℤ)
    (α : Fin n → ℕ) : bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  if 0 < lam then
    ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
      (innerSL ℂ (bargmannBasis lam hlam n (α + intPosPart m))).smulRight
        (bargmannBasis lam hlam n (α + intNegPart m))
  else
    ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
      (innerSL ℂ (bargmannBasis lam hlam n (α + intNegPart m))).smulRight
        (bargmannBasis lam hlam n (α + intPosPart m))

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannPartialIsometry`. -/
theorem bargmannPartialIsometry_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : Fin n → ℤ)
    (α : Fin n → ℕ) :
    bargmannPartialIsometry lam hlam m α =
      if 0 < lam then
        ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
          (innerSL ℂ (bargmannBasis lam hlam n (α + intPosPart m))).smulRight
            (bargmannBasis lam hlam n (α + intNegPart m))
      else
        ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
          (innerSL ℂ (bargmannBasis lam hlam n (α + intNegPart m))).smulRight
            (bargmannBasis lam hlam n (α + intPosPart m)) := by rfl

private def sourceIdx (lam : ℝ) {n : ℕ} (m : Fin n → ℤ) (α : Fin n → ℕ) : Fin n → ℕ :=
  if 0 < lam then α + intPosPart m else α + intNegPart m

private def targetIdx (lam : ℝ) {n : ℕ} (m : Fin n → ℤ) (α : Fin n → ℕ) : Fin n → ℕ :=
  if 0 < lam then α + intNegPart m else α + intPosPart m

private lemma sourceTarget_bij (lam : ℝ) {n : ℕ} :
    Function.Bijective (fun p : (Fin n → ℤ) × (Fin n → ℕ) ↦
      (sourceIdx lam p.1 p.2, targetIdx lam p.1 p.2)) := by
  by_cases hpos : 0 < lam
  · simpa [sourceIdx, targetIdx, hpos] using intPosNeg_bij (n := n)
  · have hswap : (fun p : (Fin n → ℤ) × (Fin n → ℕ) ↦
        (sourceIdx lam p.1 p.2, targetIdx lam p.1 p.2)) =
        Prod.swap ∘ (fun p : (Fin n → ℤ) × (Fin n → ℕ) ↦
          (p.2 + intPosPart p.1, p.2 + intNegPart p.1)) := by
      ext p <;> simp [sourceIdx, targetIdx, hpos]
    rw [hswap]
    exact Prod.swap_bijective.comp intPosNeg_bij

/-- Action of `bargmannPartialIsometry` on the monomial basis $F_{\beta, |\lambda|}$. -/
theorem bargmannPartialIsometry_apply_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (m : Fin n → ℤ) (α β : Fin n → ℕ) :
    bargmannPartialIsometry lam hlam m α (bargmannBasis lam hlam n β) =
      if 0 < lam then
        if α + intPosPart m = β then
          ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
            bargmannBasis lam hlam n (α + intNegPart m)
        else 0
      else
        if α + intNegPart m = β then
          ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
            bargmannBasis lam hlam n (α + intPosPart m)
        else 0 := by
  let b := bargmannBasis lam hlam n
  rw [bargmannPartialIsometry_def]
  by_cases hpos : 0 < lam
  · simp only [hpos, ↓reduceIte, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    by_cases heq : α + intPosPart m = β
    · subst heq
      simp only [↓reduceIte]
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      simp
    · simp only [heq, ↓reduceIte]
      rw [b.orthonormal.2 heq, zero_smul, smul_zero]
  · simp only [hpos, ↓reduceIte, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    by_cases heq : α + intNegPart m = β
    · subst heq
      simp only [↓reduceIte]
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      simp
    · simp only [heq, ↓reduceIte]
      rw [b.orthonormal.2 heq, zero_smul, smul_zero]

private lemma bargmannPartialIsometry_apply_basis_compact {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (m : Fin n → ℤ) (α β : Fin n → ℕ) :
    bargmannPartialIsometry lam hlam m α (bargmannBasis lam hlam n β) =
      if sourceIdx lam m α = β then
        ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) •
          bargmannBasis lam hlam n (targetIdx lam m α)
      else 0 := by
  rw [bargmannPartialIsometry_apply_basis hlam]
  by_cases hpos : 0 < lam <;> simp [sourceIdx, targetIdx, hpos]

/-- Reflection-adjoint law for `bargmannPartialIsometry`: under `bargmannNegEquiv`,
$W_\alpha^m(-\lambda)$ conjugates to $W_\alpha^m(\lambda)^*$. -/
theorem bargmannPartialIsometry_neg {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (m : Fin n → ℤ)
    (α : Fin n → ℕ) :
    (bargmannNegEquiv lam hlam n).toLinearIsometry.toContinuousLinearMap ∘L
        bargmannPartialIsometry (-lam) (neg_ne_zero.mpr hlam) m α ∘L
        (bargmannNegEquiv lam hlam n).symm.toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.adjoint (bargmannPartialIsometry lam hlam m α) := by
  let b := bargmannBasis lam hlam n
  let b' := bargmannBasis (-lam) (neg_ne_zero.mpr hlam) n
  let U := (bargmannNegEquiv lam hlam n).toLinearIsometry.toContinuousLinearMap
  let Uinv := (bargmannNegEquiv lam hlam n).symm.toLinearIsometry.toContinuousLinearMap
  have hUinv_basis : ∀ β : Fin n → ℕ, Uinv (b β) = b' β := fun β ↦ by
    change (bargmannNegEquiv lam hlam n).symm (b β) = b' β
    rw [← bargmannNegEquiv_basis hlam β, (bargmannNegEquiv lam hlam n).symm_apply_apply]
  have hU_basis : ∀ β : Fin n → ℕ, U (b' β) = b β := fun β ↦
    bargmannNegEquiv_basis hlam β
  have hsign : (0 < -lam) ↔ ¬ (0 < lam) :=
    ⟨fun h hp ↦ by linarith, fun h ↦ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hlam)⟩
  have hbasis_inner : ∀ γ β : Fin n → ℕ,
      ⟪b γ, (U ∘L bargmannPartialIsometry (-lam) (neg_ne_zero.mpr hlam) m α ∘L Uinv) (b β)⟫_ℂ =
        ⟪b γ, ContinuousLinearMap.adjoint (bargmannPartialIsometry lam hlam m α) (b β)⟫_ℂ := by
    intro γ β
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hUinv_basis β,
      bargmannPartialIsometry_apply_basis_compact (neg_ne_zero.mpr hlam),
      ContinuousLinearMap.adjoint_inner_right, bargmannPartialIsometry_apply_basis_compact hlam]
    have hsrc : sourceIdx (-lam) m α = targetIdx lam m α := by
      by_cases hpos : 0 < lam
      · have hneg : ¬ (0 < -lam) := hsign.not.mpr (not_not.mpr hpos)
        simp [sourceIdx, targetIdx, hpos, hneg]
      · have hneg : 0 < -lam := hsign.mpr hpos
        simp [sourceIdx, targetIdx, hpos, hneg]
    have htgt : targetIdx (-lam) m α = sourceIdx lam m α := by
      by_cases hpos : 0 < lam
      · have hneg : ¬ (0 < -lam) := hsign.not.mpr (not_not.mpr hpos)
        simp [sourceIdx, targetIdx, hpos, hneg]
      · have hneg : 0 < -lam := hsign.mpr hpos
        simp [sourceIdx, targetIdx, hpos, hneg]
    rw [hsrc, htgt]
    split_ifs with h1 h2
    · rw [map_smul, hU_basis, inner_smul_right, inner_smul_left]
      have hconj : conj ((-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)) =
          (-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j) := by simp
      rw [hconj, ← h1, ← h2]
      change _ * ⟪b (sourceIdx lam m α), b (sourceIdx lam m α)⟫_ℂ =
        _ * ⟪b (targetIdx lam m α), b (targetIdx lam m α)⟫_ℂ
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b.orthonormal.1,
        b.orthonormal.1]
    · rw [map_smul, hU_basis, inner_smul_right]
      change _ * ⟪b γ, b (sourceIdx lam m α)⟫_ℂ = _
      rw [b.orthonormal.2 (fun heq ↦ h2 heq.symm), mul_zero, inner_zero_left]
    · rw [map_zero, inner_zero_right, inner_smul_left]
      change 0 = _ * ⟪b (targetIdx lam m α), b β⟫_ℂ
      rw [b.orthonormal.2 h1, mul_zero]
    · simp
  have hbasis_eq : ∀ β : Fin n → ℕ,
      (U ∘L bargmannPartialIsometry (-lam) (neg_ne_zero.mpr hlam) m α ∘L Uinv) (b β) =
        ContinuousLinearMap.adjoint (bargmannPartialIsometry lam hlam m α) (b β) := fun β ↦ by
    apply b.repr.injective
    ext γ
    simp only [b.repr_apply_apply]
    exact hbasis_inner γ β
  apply ContinuousLinearMap.ext
  intro x
  have hL : HasSum (fun β ↦ b.repr x β •
      (U ∘L bargmannPartialIsometry (-lam) (neg_ne_zero.mpr hlam) m α ∘L Uinv) (b β))
      ((U ∘L bargmannPartialIsometry (-lam) (neg_ne_zero.mpr hlam) m α ∘L Uinv) x) := by
    have := (b.hasSum_repr x).mapL
      (U ∘L bargmannPartialIsometry (-lam) (neg_ne_zero.mpr hlam) m α ∘L Uinv)
    simpa [LinearMap.map_smul] using this
  have hR : HasSum (fun β ↦ b.repr x β •
      ContinuousLinearMap.adjoint (bargmannPartialIsometry lam hlam m α) (b β))
      (ContinuousLinearMap.adjoint (bargmannPartialIsometry lam hlam m α) x) := by
    have := (b.hasSum_repr x).mapL
      (ContinuousLinearMap.adjoint (bargmannPartialIsometry lam hlam m α))
    simpa [LinearMap.map_smul] using this
  simp_rw [hbasis_eq] at hL
  exact hL.unique hR

/-- Every partial isometry `bargmannPartialIsometry lam hlam m α` is Hilbert–Schmidt with
$\|W_\alpha^m(\lambda)\|_{\mathrm{HS}} = 1$. -/
theorem isHilbertSchmidt_bargmannPartialIsometry {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (m : Fin n → ℤ) (α : Fin n → ℕ) :
    (bargmannPartialIsometry lam hlam m α).IsHilbertSchmidt := by
  let b := bargmannBasis lam hlam n
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have heq : (∑' β : Fin n → ℕ, ‖bargmannPartialIsometry lam hlam m α (b β)‖ₑ ^ 2) = 1 := by
    rw [tsum_eq_single (sourceIdx lam m α)]
    · rw [bargmannPartialIsometry_apply_basis_compact hlam]
      simp only [↓reduceIte, eNorm_smul]
      have hunit : ‖(-1 : ℂ) ^ (∑ j : Fin n, intPosPart m j)‖ₑ = 1 := by
        simp [← ofReal_norm]
      rw [hunit, one_mul, ← ofReal_norm]
      change ENNReal.ofReal ‖b (targetIdx lam m α)‖ ^ 2 = 1
      rw [b.orthonormal.1]
      simp
    · intro β hβ
      rw [bargmannPartialIsometry_apply_basis_compact hlam]
      simp [hβ.symm]
  rw [heq]
  exact ENNReal.one_ne_top

/-- Hilbert–Schmidt orthonormality of $\{W_\alpha^m(\lambda)\}_{(m, \alpha) \in \mathbb{Z}^n \times
\mathbb{N}^n}$ (`\label{prop:hf-partial-isometry-basis}`). -/
theorem hilbertSchmidtInner_bargmannPartialIsometry {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (p q : (Fin n → ℤ) × (Fin n → ℕ)) :
    (bargmannPartialIsometry lam hlam p.1 p.2).hilbertSchmidtInner
        (bargmannPartialIsometry lam hlam q.1 q.2) =
      if p = q then 1 else 0 := by
  classical
  let b := bargmannBasis lam hlam n
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
    (isHilbertSchmidt_bargmannPartialIsometry hlam p.1 p.2)
    (isHilbertSchmidt_bargmannPartialIsometry hlam q.1 q.2) b]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    rw [tsum_eq_single (sourceIdx lam p.1 p.2)]
    · rw [bargmannPartialIsometry_apply_basis_compact hlam]
      simp only [↓reduceIte, inner_smul_left, inner_smul_right]
      change _ * (_ * ⟪b (targetIdx lam p.1 p.2), b (targetIdx lam p.1 p.2)⟫_ℂ) = 1
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      simp only [map_pow, map_neg, map_one, one_pow, mul_one]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro β hβ
      rw [bargmannPartialIsometry_apply_basis_compact hlam]
      simp [hβ.symm]
  · simp only [hpq, ↓reduceIte]
    have hzero : ∀ β : Fin n → ℕ,
        ⟪bargmannPartialIsometry lam hlam p.1 p.2 (b β),
          bargmannPartialIsometry lam hlam q.1 q.2 (b β)⟫_ℂ = 0 := fun β ↦ by
      dsimp only [b]
      simp only [bargmannPartialIsometry_apply_basis_compact hlam]
      by_cases h1 : sourceIdx lam p.1 p.2 = β
      · by_cases h2 : sourceIdx lam q.1 q.2 = β
        · have hne_target : targetIdx lam p.1 p.2 ≠ targetIdx lam q.1 q.2 := by
            intro ht
            apply hpq
            exact (sourceTarget_bij lam).injective (Prod.ext (h1.trans h2.symm) ht)
          simp only [h1, h2, ↓reduceIte, inner_smul_left, inner_smul_right]
          change _ * (_ * ⟪b (targetIdx lam p.1 p.2), b (targetIdx lam q.1 q.2)⟫_ℂ) = 0
          rw [b.orthonormal.2 hne_target, mul_zero, mul_zero]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hzero]
    simp

/-- Parseval completeness of the partial isometry basis $\{W_\alpha^m(\lambda)\}$ in the
Hilbert–Schmidt norm (`\label{prop:hf-partial-isometry-basis}`): for every Hilbert–Schmidt operator
$T$ on $\mathcal{H}_{|\lambda|}$,
$\sum_{(m, \alpha) \in \mathbb{Z}^n \times \mathbb{N}^n}
|\langle W_\alpha^m(\lambda), T \rangle_{\mathrm{HS}}|^2 = \|T\|_{\mathrm{HS}}^2$. -/
theorem hasSum_hilbertSchmidtNorm_sq_bargmannPartialIsometry {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {T : bargmannSpace lam n →L[ℂ] bargmannSpace lam n} (hT : T.IsHilbertSchmidt) :
    HasSum (fun p : (Fin n → ℤ) × (Fin n → ℕ) ↦
      ‖(bargmannPartialIsometry lam hlam p.1 p.2).hilbertSchmidtInner T‖ ^ 2)
      (T.hilbertSchmidtNorm ^ 2) := by
  let b := bargmannBasis lam hlam n
  have hinner_eq : ∀ p : (Fin n → ℤ) × (Fin n → ℕ),
      ‖(bargmannPartialIsometry lam hlam p.1 p.2).hilbertSchmidtInner T‖ ^ 2 =
        ‖⟪b (targetIdx lam p.1 p.2), T (b (sourceIdx lam p.1 p.2))⟫_ℂ‖ ^ 2 := fun p ↦ by
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
      (isHilbertSchmidt_bargmannPartialIsometry hlam p.1 p.2) hT b,
      tsum_eq_single (sourceIdx lam p.1 p.2)]
    · rw [bargmannPartialIsometry_apply_basis_compact hlam]
      simp only [↓reduceIte, inner_smul_left, norm_mul, Complex.norm_conj, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      rfl
    · intro β hβ
      rw [bargmannPartialIsometry_apply_basis_compact hlam]
      simp [hβ.symm]
  simp_rw [hinner_eq]
  let e : ((Fin n → ℤ) × (Fin n → ℕ)) ≃ ((Fin n → ℕ) × (Fin n → ℕ)) :=
    Equiv.ofBijective _ (sourceTarget_bij lam)
  refine (Equiv.hasSum_iff e (f := fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
    ‖⟪b q.2, T (b q.1)⟫_ℂ‖ ^ 2)).mpr ?_
  have hcol : ∀ β : Fin n → ℕ, HasSum (fun γ : Fin n → ℕ ↦ ‖⟪b γ, T (b β)⟫_ℂ‖ ^ 2)
      (‖T (b β)‖ ^ 2) := fun β ↦ by
    have h1 := (b.hasSum_inner_mul_inner (T (b β)) (T (b β))).map Complex.reCLM
      Complex.reCLM.continuous
    convert h1 using 1
    · ext γ
      change ‖⟪b γ, T (b β)⟫_ℂ‖ ^ 2 = (⟪T (b β), b γ⟫_ℂ * ⟪b γ, T (b β)⟫_ℂ).re
      rw [← inner_conj_symm (T (b β)) (b γ), Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    · change ‖T (b β)‖ ^ 2 = (⟪T (b β), T (b β)⟫_ℂ).re
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
  have hrow : HasSum (fun β : Fin n → ℕ ↦ ‖T (b β)‖ ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
    rw [← hT.tsum_norm_sq_apply b]
    exact (hT.summable_norm_sq_apply b).hasSum
  have hsumm : Summable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ ‖⟪b q.2, T (b q.1)⟫_ℂ‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun β ↦ (hcol β).summable, ?_⟩
    simpa only [fun β ↦ (hcol β).tsum_eq] using hrow.summable
  exact ((Equiv.sigmaEquivProd (Fin n → ℕ) (Fin n → ℕ)).hasSum_iff).mp
    (HasSum.sigma_of_hasSum hrow (fun β ↦ hcol β)
      ((Equiv.sigmaEquivProd (Fin n → ℕ) (Fin n → ℕ)).summable_iff.mpr hsumm))

end PartialIsometries

end PaperLib.CRHeisenberg
