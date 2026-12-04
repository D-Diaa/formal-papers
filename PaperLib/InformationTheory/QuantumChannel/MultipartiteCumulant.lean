module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.RenyiZero
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# Multipartite Subset Marginals, Two-Site Lifts, Connected Cumulants, and Empirical Marginals

Finite-dimensional multipartite partial traces over arbitrary index subsets, two-site operator
lifts, two-body and three-body marginals, connected two-body and three-body quantum cumulants,
empirical and leave-one-out single-site marginals, and concrete two-qubit witnesses.
Re-exports `Matrix.piSplitSubset` and `Matrix.subMarginal` from
`PaperLib.InformationTheory.QuantumEntropy.RenyiZero`.

## Main declarations

* `Matrix.piSplitPair`, `Matrix.twoSiteLift`, `Matrix.pairMarginal`: two-site operator lift and
  two-body marginal `Γ^{(i,j)}` with trace duality and single-site partial-trace consistency.
* `Matrix.piSplitTriple`, `Matrix.tripleMarginal`: three-body marginal `Γ^{(i,j,k)}` with
  linearity, positivity, density-matrix closure, and product-state factorization.
* `Matrix.connectedPairCumulant`, `Matrix.slot13Embed`, `Matrix.connectedTripleCumulant`:
  connected two-body and three-body cumulants with tracelessness, vanishing single-site partial
  traces, and vanishing on product states `Matrix.piKronecker`.
* `Matrix.empiricalMarginal`, `Matrix.leaveOneOutMarginal`: empirical and leave-one-out
  single-site averages on `Fin N → β` with trace preservation and density-matrix closure.
* `Matrix.exists_connectedPairCumulant_witnesses`: concrete `Fin 2 → Fin 2` witnesses over `ℂ`
  for `|00⟩⟨00|` (`Δ^{(0,1)} = 0`) and the Bell state `(|00⟩ + |11⟩) / √2` (`Δ^{(0,1)} ≠ 0`).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Matrix

/-! ### 2. Two-site lift and two-body / three-body marginals -/

section TwoAndThreeBody

private lemma trace_mul_submatrix_equiv {m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] (e : n ≃ m) (X Y : Matrix m m R) :
    (X.submatrix e e * Y.submatrix e e).trace = (X * Y).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, submatrix_apply]
  rw [Equiv.sum_comp e fun a ↦ ∑ k, X a (e k) * Y (e k) a]
  exact Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp e fun b ↦ X a b * Y b a

private lemma partialTraceRight_sub {m n R : Type*} [Fintype n] [AddCommGroup R]
    (Y Z : Matrix (m × n) (m × n) R) :
    partialTraceRight (Y - Z) = partialTraceRight Y - partialTraceRight Z := by
  ext i j; simp [Finset.sum_sub_distrib]

private lemma partialTraceLeft_sub {m n R : Type*} [Fintype m] [AddCommGroup R]
    (Y Z : Matrix (m × n) (m × n) R) :
    partialTraceLeft (Y - Z) = partialTraceLeft Y - partialTraceLeft Z := by
  ext i j; simp [Finset.sum_sub_distrib]

section PairSplit
variable {ι : Type*} [DecidableEq ι]

/-- Equivalence isolating ordered distinct sites `(i, j)` of `ι → β` on the right. -/
@[expose] def piSplitPair (i j : ι) (hij : i ≠ j) (β : Type*) :
    (ι → β) ≃ ({k : ι // k ≠ i ∧ k ≠ j} → β) × (β × β) where
  toFun σ := (fun k ↦ σ k.1, (σ i, σ j))
  invFun p k := if hki : k = i then p.2.1 else if hkj : k = j then p.2.2 else p.1 ⟨k, hki, hkj⟩
  left_inv σ := funext fun k ↦ by
    dsimp only; split_ifs with hki hkj
    · subst hki; rfl
    · subst hkj; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨τ, a, b⟩
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ ?_)
    · simp [k.2.1, k.2.2]
    · simp
    · simp [hij.symm]

/-- Definitional expansion of `Matrix.piSplitPair`. -/
theorem piSplitPair_def (i j : ι) (hij : i ≠ j) (β : Type*) :
    piSplitPair i j hij β =
      { toFun := fun σ ↦ (fun k ↦ σ k.1, (σ i, σ j)),
        invFun := fun p k ↦
          if hki : k = i then p.2.1 else if hkj : k = j then p.2.2 else p.1 ⟨k, hki, hkj⟩,
        left_inv := fun σ ↦ funext fun k ↦ by
          dsimp only; split_ifs with hki hkj
          · subst hki; rfl
          · subst hkj; rfl
          · rfl,
        right_inv := fun ⟨τ, a, b⟩ ↦ Prod.ext
          (funext fun k ↦ by simp [k.2.1, k.2.2]) (Prod.ext (by simp) (by simp [hij.symm])) } :=
  rfl

@[simp, grind =] theorem piSplitPair_apply_fst (i j : ι) (hij : i ≠ j) {β : Type*}
    (σ : ι → β) : (piSplitPair i j hij β σ).1 = fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ σ k.1 := rfl

@[simp, grind =] theorem piSplitPair_apply_snd (i j : ι) (hij : i ≠ j) {β : Type*}
    (σ : ι → β) : (piSplitPair i j hij β σ).2 = (σ i, σ j) := rfl

@[simp, grind =] theorem piSplitPair_symm_apply_left (i j : ι) (hij : i ≠ j) {β : Type*}
    (p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × (β × β)) :
    (piSplitPair i j hij β).symm p i = p.2.1 := by simp [piSplitPair]

@[simp, grind =] theorem piSplitPair_symm_apply_right (i j : ι) (hij : i ≠ j) {β : Type*}
    (p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × (β × β)) :
    (piSplitPair i j hij β).symm p j = p.2.2 := by simp [piSplitPair, hij.symm]

@[simp, grind =] theorem piSplitPair_symm_apply_ne {i j k : ι} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) {β : Type*} (p : ({l : ι // l ≠ i ∧ l ≠ j} → β) × (β × β)) :
    (piSplitPair i j hij β).symm p k = p.1 ⟨k, hki, hkj⟩ := by simp [piSplitPair, hki, hkj]

variable [Fintype ι]

/-- Lift a two-site matrix `A : Matrix (β × β) (β × β) R` to `Matrix (ι → β) (ι → β) R` acting
as `A` on ordered slots `(i, j)` and as the identity on all `k ∉ {i, j}`. -/
@[expose] def twoSiteLift {R β : Type*} [MulZeroOneClass R] [DecidableEq β]
    (i j : ι) (hij : i ≠ j) (A : Matrix (β × β) (β × β) R) : Matrix (ι → β) (ι → β) R :=
  ((1 : Matrix ({k : ι // k ≠ i ∧ k ≠ j} → β) ({k : ι // k ≠ i ∧ k ≠ j} → β) R) ⊗ₖ
    A).submatrix (piSplitPair i j hij β) (piSplitPair i j hij β)

/-- Definitional expansion of `Matrix.twoSiteLift`. -/
theorem twoSiteLift_def {R β : Type*} [MulZeroOneClass R] [DecidableEq β]
    (i j : ι) (hij : i ≠ j) (A : Matrix (β × β) (β × β) R) :
    twoSiteLift i j hij A =
      ((1 : Matrix ({k : ι // k ≠ i ∧ k ≠ j} → β) ({k : ι // k ≠ i ∧ k ≠ j} → β) R) ⊗ₖ
        A).submatrix (piSplitPair i j hij β) (piSplitPair i j hij β) := by rfl

@[simp, grind =] theorem twoSiteLift_apply {R β : Type*} [MulZeroOneClass R] [DecidableEq β]
    (i j : ι) (hij : i ≠ j) (A : Matrix (β × β) (β × β) R) (σ τ : ι → β) :
    twoSiteLift i j hij A σ τ =
      if ∀ k, k ≠ i → k ≠ j → σ k = τ k then A (σ i, σ j) (τ i, τ j) else 0 := by
  have hfun : ((fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ σ k.1) =
      (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ τ k.1)) ↔ ∀ k, k ≠ i → k ≠ j → σ k = τ k := by
    simp [funext_iff]
  simp [twoSiteLift_def, Matrix.one_apply, hfun]

@[simp] theorem twoSiteLift_zero {R β : Type*} [MulZeroOneClass R] [DecidableEq β]
    (i j : ι) (hij : i ≠ j) :
    twoSiteLift i j hij (0 : Matrix (β × β) (β × β) R) = 0 := by ext; simp

@[simp] theorem twoSiteLift_add {R β : Type*} [NonAssocSemiring R] [DecidableEq β]
    (i j : ι) (hij : i ≠ j) (A B : Matrix (β × β) (β × β) R) :
    twoSiteLift i j hij (A + B) = twoSiteLift i j hij A + twoSiteLift i j hij B := by
  ext σ τ; simp only [twoSiteLift_apply, Matrix.add_apply]; split_ifs <;> simp

@[simp] theorem twoSiteLift_smul {S R β : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    [DecidableEq β] (i j : ι) (hij : i ≠ j) (c : S) (A : Matrix (β × β) (β × β) R) :
    twoSiteLift i j hij (c • A) = c • twoSiteLift i j hij A := by
  ext σ τ; simp only [twoSiteLift_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp] theorem twoSiteLift_conjTranspose {R β : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq β] (i j : ι) (hij : i ≠ j) (A : Matrix (β × β) (β × β) R) :
    twoSiteLift i j hij Aᴴ = (twoSiteLift i j hij A)ᴴ := by
  ext σ τ; simp only [twoSiteLift_apply, conjTranspose_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k hki hkj ↦ (h1 k hki hkj).symm) h2
  · exact absurd (fun k hki hkj ↦ (h2 k hki hkj).symm) h1
  · simp

theorem IsHermitian.twoSiteLift {R β : Type*} [NonAssocSemiring R] [StarRing R] [DecidableEq β]
    {i j : ι} (hij : i ≠ j) {A : Matrix (β × β) (β × β) R} (hA : A.IsHermitian) :
    (twoSiteLift i j hij A).IsHermitian := by
  rw [IsHermitian, ← twoSiteLift_conjTranspose, hA.eq]

/-- Two-body reduced matrix `Γ^{(i,j)}` obtained by tracing out all sites outside `{i, j}` and
placing site `i` in the first tensor slot and site `j` in the second tensor slot. -/
@[expose] def pairMarginal {R β : Type*} [AddCommMonoid R] [Fintype β] (i j : ι) (hij : i ≠ j)
    (Γ : Matrix (ι → β) (ι → β) R) : Matrix (β × β) (β × β) R :=
  partialTraceLeft (Γ.submatrix (piSplitPair i j hij β).symm (piSplitPair i j hij β).symm)

/-- Definitional expansion of `Matrix.pairMarginal`. -/
theorem pairMarginal_def {R β : Type*} [AddCommMonoid R] [Fintype β] (i j : ι) (hij : i ≠ j)
    (Γ : Matrix (ι → β) (ι → β) R) :
    pairMarginal i j hij Γ =
      partialTraceLeft (Γ.submatrix (piSplitPair i j hij β).symm (piSplitPair i j hij β).symm) :=
  rfl

@[simp, grind =] theorem pairMarginal_apply {R β : Type*} [AddCommMonoid R] [Fintype β]
    (i j : ι) (hij : i ≠ j) (Γ : Matrix (ι → β) (ι → β) R) (a b : β × β) :
    pairMarginal i j hij Γ a b = ∑ τ : {k : ι // k ≠ i ∧ k ≠ j} → β,
      Γ ((piSplitPair i j hij β).symm (τ, a)) ((piSplitPair i j hij β).symm (τ, b)) := by
  simp [pairMarginal_def]

@[simp] theorem pairMarginal_zero {R β : Type*} [AddCommMonoid R] [Fintype β] (i j : ι)
    (hij : i ≠ j) : pairMarginal i j hij (0 : Matrix (ι → β) (ι → β) R) = 0 := by
  simp [pairMarginal_def]

@[simp] theorem pairMarginal_add {R β : Type*} [AddCommMonoid R] [Fintype β] (i j : ι)
    (hij : i ≠ j) (Γ₁ Γ₂ : Matrix (ι → β) (ι → β) R) :
    pairMarginal i j hij (Γ₁ + Γ₂) = pairMarginal i j hij Γ₁ + pairMarginal i j hij Γ₂ := by
  ext a b; simp [Finset.sum_add_distrib]

@[simp] theorem pairMarginal_sub {R β : Type*} [AddCommGroup R] [Fintype β] (i j : ι)
    (hij : i ≠ j) (Γ₁ Γ₂ : Matrix (ι → β) (ι → β) R) :
    pairMarginal i j hij (Γ₁ - Γ₂) = pairMarginal i j hij Γ₁ - pairMarginal i j hij Γ₂ := by
  ext a b; simp [Finset.sum_sub_distrib]

@[simp] theorem pairMarginal_smul {S R β : Type*} [AddCommMonoid R] [DistribSMul S R] [Fintype β]
    (i j : ι) (hij : i ≠ j) (c : S) (Γ : Matrix (ι → β) (ι → β) R) :
    pairMarginal i j hij (c • Γ) = c • pairMarginal i j hij Γ := by
  ext a b; simp [Finset.smul_sum]

@[simp] theorem pairMarginal_conjTranspose {R β : Type*} [AddCommMonoid R] [StarAddMonoid R]
    [Fintype β] (i j : ι) (hij : i ≠ j) (Γ : Matrix (ι → β) (ι → β) R) :
    pairMarginal i j hij Γᴴ = (pairMarginal i j hij Γ)ᴴ := by ext a b; simp [star_sum]

@[simp] theorem trace_pairMarginal {R β : Type*} [AddCommMonoid R] [Fintype β] (i j : ι)
    (hij : i ≠ j) (Γ : Matrix (ι → β) (ι → β) R) : (pairMarginal i j hij Γ).trace = Γ.trace := by
  rw [pairMarginal_def, trace_partialTraceLeft]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (piSplitPair i j hij β).symm fun σ ↦ Γ σ σ

theorem IsHermitian.pairMarginal {R β : Type*} [AddCommMonoid R] [StarAddMonoid R] [Fintype β]
    {i j : ι} (hij : i ≠ j) {Γ : Matrix (ι → β) (ι → β) R} (hΓ : Γ.IsHermitian) :
    (pairMarginal i j hij Γ).IsHermitian := by rw [IsHermitian, ← pairMarginal_conjTranspose, hΓ.eq]

theorem PosSemidef.pairMarginal {R β : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] [Fintype β] {i j : ι} (hij : i ≠ j) {Γ : Matrix (ι → β) (ι → β) R}
    (hΓ : Γ.PosSemidef) : (pairMarginal i j hij Γ).PosSemidef := by
  rw [pairMarginal_def]; exact (hΓ.submatrix (piSplitPair i j hij β).symm).partialTraceLeft

theorem IsDensityMatrix.pairMarginal {𝕜 β : Type*} [RCLike 𝕜] [Fintype β] {i j : ι}
    (hij : i ≠ j) {Γ : Matrix (ι → β) (ι → β) 𝕜} (hΓ : Γ.IsDensityMatrix) :
    (pairMarginal i j hij Γ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hΓ.posSemidef.pairMarginal hij, (trace_pairMarginal i j hij Γ).trans hΓ.trace⟩

private def pairToSingleRight (i j : ι) (hij : i ≠ j) (β : Type*) :
    ({k : ι // k ≠ i ∧ k ≠ j} → β) × β ≃ ({k : ι // k ≠ i} → β) where
  toFun p k := if hkj : k.1 = j then p.2 else p.1 ⟨k.1, k.2, hkj⟩
  invFun σ := (fun k ↦ σ ⟨k.1, k.2.1⟩, σ ⟨j, hij.symm⟩)
  left_inv p := by
    rcases p with ⟨τ, b⟩
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · simp [k.2.2]
    · simp
  right_inv σ := funext fun k ↦ by
    dsimp only; split_ifs with hkj
    · exact congrArg σ (Subtype.ext hkj.symm)
    · rfl

omit [Fintype ι] in
private lemma piSplitRight_pairToSingleRight {i j : ι} (hij : i ≠ j) (β : Type*)
    (p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × β) (a : β) :
    (piSplitRight i (fun _ ↦ β)).symm (pairToSingleRight i j hij β p, a) =
      (piSplitPair i j hij β).symm (p.1, (a, p.2)) := by
  ext k; by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [piSplitRight_symm_apply_ne hki, pairToSingleRight]
    · rw [piSplitRight_symm_apply_ne hki, piSplitPair_symm_apply_ne hij hki hkj]
      simp [pairToSingleRight, hkj]

/-- Tracing out the second subsystem of `pairMarginal i j hij Γ` recovers `marginal i Γ`. -/
@[simp] theorem partialTraceRight_pairMarginal {R β : Type*} [AddCommMonoid R] [Fintype β]
    (i j : ι) (hij : i ≠ j) (Γ : Matrix (ι → β) (ι → β) R) :
    partialTraceRight (pairMarginal i j hij Γ) = marginal i Γ := by
  ext a₁ a₂; simp only [partialTraceRight_apply, pairMarginal_apply, marginal_apply]
  rw [Finset.sum_comm]
  have hprod : (∑ y : {k : ι // k ≠ i ∧ k ≠ j} → β, ∑ x : β,
      Γ ((piSplitPair i j hij β).symm (y, (a₁, x)))
        ((piSplitPair i j hij β).symm (y, (a₂, x)))) =
      ∑ p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × β,
        Γ ((piSplitPair i j hij β).symm (p.1, (a₁, p.2)))
          ((piSplitPair i j hij β).symm (p.1, (a₂, p.2))) :=
    (Fintype.sum_prod_type
      (fun p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × β ↦
        Γ ((piSplitPair i j hij β).symm (p.1, (a₁, p.2)))
          ((piSplitPair i j hij β).symm (p.1, (a₂, p.2))))).symm
  rw [hprod]
  refine Fintype.sum_equiv (pairToSingleRight i j hij β) _ _ fun p ↦ ?_
  simp_rw [piSplitRight_pairToSingleRight]

private def pairToSingleLeft (i j : ι) (hij : i ≠ j) (β : Type*) :
    ({k : ι // k ≠ i ∧ k ≠ j} → β) × β ≃ ({k : ι // k ≠ j} → β) where
  toFun p k := if hki : k.1 = i then p.2 else p.1 ⟨k.1, hki, k.2⟩
  invFun σ := (fun k ↦ σ ⟨k.1, k.2.2⟩, σ ⟨i, hij⟩)
  left_inv p := by
    rcases p with ⟨τ, a⟩
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · simp [k.2.1]
    · simp
  right_inv σ := funext fun k ↦ by
    dsimp only; split_ifs with hki
    · exact congrArg σ (Subtype.ext hki.symm)
    · rfl

omit [Fintype ι] in
private lemma piSplitRight_pairToSingleLeft {i j : ι} (hij : i ≠ j) (β : Type*)
    (p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × β) (b : β) :
    (piSplitRight j (fun _ ↦ β)).symm (pairToSingleLeft i j hij β p, b) =
      (piSplitPair i j hij β).symm (p.1, (p.2, b)) := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hki : k = i
    · subst hki; simp [piSplitRight_symm_apply_ne hkj, pairToSingleLeft]
    · rw [piSplitRight_symm_apply_ne hkj, piSplitPair_symm_apply_ne hij hki hkj]
      simp [pairToSingleLeft, hki]

/-- Tracing out the first subsystem of `pairMarginal i j hij Γ` recovers `marginal j Γ`. -/
@[simp] theorem partialTraceLeft_pairMarginal {R β : Type*} [AddCommMonoid R] [Fintype β]
    (i j : ι) (hij : i ≠ j) (Γ : Matrix (ι → β) (ι → β) R) :
    partialTraceLeft (pairMarginal i j hij Γ) = marginal j Γ := by
  ext b₁ b₂; simp only [partialTraceLeft_apply, pairMarginal_apply, marginal_apply]
  rw [Finset.sum_comm]
  have hprod : (∑ y : {k : ι // k ≠ i ∧ k ≠ j} → β, ∑ x : β,
      Γ ((piSplitPair i j hij β).symm (y, (x, b₁)))
        ((piSplitPair i j hij β).symm (y, (x, b₂)))) =
      ∑ p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × β,
        Γ ((piSplitPair i j hij β).symm (p.1, (p.2, b₁)))
          ((piSplitPair i j hij β).symm (p.1, (p.2, b₂))) :=
    (Fintype.sum_prod_type
      (fun p : ({k : ι // k ≠ i ∧ k ≠ j} → β) × β ↦
        Γ ((piSplitPair i j hij β).symm (p.1, (p.2, b₁)))
          ((piSplitPair i j hij β).symm (p.1, (p.2, b₂))))).symm
  rw [hprod]
  refine Fintype.sum_equiv (pairToSingleLeft i j hij β) _ _ fun p ↦ ?_
  simp_rw [piSplitRight_pairToSingleLeft]

theorem pairMarginal_piKronecker {R β : Type*} [CommSemiring R] [Fintype β]
    (i j : ι) (hij : i ≠ j) (M : ι → Matrix β β R) :
    pairMarginal i j hij (piKronecker M) =
      (∏ k : {k : ι // k ≠ i ∧ k ≠ j}, (M k.1).trace) • (M i ⊗ₖ M j) := by
  have hsub : (piKronecker M).submatrix (piSplitPair i j hij β).symm (piSplitPair i j hij β).symm =
      piKronecker (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ M k.1) ⊗ₖ (M i ⊗ₖ M j) := by
    ext ⟨τ₁, a₁, a₂⟩ ⟨τ₂, b₁, b₂⟩
    simp only [submatrix_apply, piKronecker_apply, kronecker_apply]
    let f : ι → R := fun k ↦ M k ((piSplitPair i j hij β).symm (τ₁, (a₁, a₂)) k)
      ((piSplitPair i j hij β).symm (τ₂, (b₁, b₂)) k)
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hprod : ∏ k : ι, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) f hmem]
    have hsubprod : (∏ k ∈ (Finset.univ.erase i).erase j, f k) =
        ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, M k.1 (τ₁ k) (τ₂ k) := by
      rw [Finset.prod_subtype ((Finset.univ.erase i).erase j)
        (p := fun k ↦ k ≠ i ∧ k ≠ j) (fun _ ↦ by simp [and_comm])]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [f, piSplitPair_symm_apply_ne hij k.2.1 k.2.2]
    change ∏ k : ι, f k = _
    rw [hprod, hsubprod]
    simp only [f, piSplitPair_symm_apply_left, piSplitPair_symm_apply_right]; ring
  rw [pairMarginal_def, hsub, partialTraceLeft_kronecker, trace_piKronecker]

theorem pairMarginal_piKronecker_of_trace_one {R β : Type*} [CommSemiring R] [Fintype β]
    {i j : ι} (hij : i ≠ j) (M : ι → Matrix β β R)
    (htr : ∀ k, k ≠ i → k ≠ j → (M k).trace = 1) :
    pairMarginal i j hij (piKronecker M) = M i ⊗ₖ M j := by
  rw [pairMarginal_piKronecker, Finset.prod_eq_one (fun k _ ↦ htr k.1 k.2.1 k.2.2), one_smul]

/-- **Trace duality** between two-site lifts and two-body marginals:
`Tr (twoSiteLift i j hij A * Γ) = Tr (A * pairMarginal i j hij Γ)`. -/
theorem trace_twoSiteLift_mul_pairMarginal {R β : Type*} [Semiring R] [Fintype β] [DecidableEq β]
    (i j : ι) (hij : i ≠ j) (A : Matrix (β × β) (β × β) R) (Γ : Matrix (ι → β) (ι → β) R) :
    (twoSiteLift i j hij A * Γ).trace = (A * pairMarginal i j hij Γ).trace := by
  let e := (piSplitPair i j hij β).symm
  have hA : (twoSiteLift i j hij A).submatrix e e =
      (1 : Matrix ({k : ι // k ≠ i ∧ k ≠ j} → β) ({k : ι // k ≠ i ∧ k ≠ j} → β) R) ⊗ₖ A := by
    ext p q; simp [twoSiteLift_def, e]
  rw [← trace_mul_submatrix_equiv e (twoSiteLift i j hij A) Γ, hA, ← trace_partialTraceLeft,
    partialTraceLeft_one_kronecker_mul, pairMarginal_def]

end PairSplit

section TripleSplit
variable {ι : Type*} [DecidableEq ι]

/-- Equivalence isolating ordered distinct sites `(i, j, k)` of `ι → β` on the right. -/
@[expose] def piSplitTriple (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Type*) :
    (ι → β) ≃ ({l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} → β) × (β × β × β) where
  toFun σ := (fun l ↦ σ l.1, (σ i, σ j, σ k))
  invFun p l := if hli : l = i then p.2.1 else if hlj : l = j then p.2.2.1
    else if hlk : l = k then p.2.2.2 else p.1 ⟨l, hli, hlj, hlk⟩
  left_inv σ := funext fun l ↦ by
    dsimp only; split_ifs with hli hlj hlk
    · subst hli; rfl
    · subst hlj; rfl
    · subst hlk; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨τ, a, b, c⟩
    refine Prod.ext (funext fun l ↦ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [l.2.1, l.2.2.1, l.2.2.2]
    · simp
    · simp [hij.symm]
    · simp [hik.symm, hjk.symm]

/-- Definitional expansion of `Matrix.piSplitTriple`. -/
theorem piSplitTriple_def (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Type*) :
    piSplitTriple i j k hij hik hjk β =
      { toFun := fun σ ↦ (fun l ↦ σ l.1, (σ i, σ j, σ k)),
        invFun := fun p l ↦ if hli : l = i then p.2.1 else if hlj : l = j then p.2.2.1
          else if hlk : l = k then p.2.2.2 else p.1 ⟨l, hli, hlj, hlk⟩,
        left_inv := fun σ ↦ funext fun l ↦ by
          dsimp only; split_ifs with hli hlj hlk
          · subst hli; rfl
          · subst hlj; rfl
          · subst hlk; rfl
          · rfl,
        right_inv := fun ⟨τ, a, b, c⟩ ↦ Prod.ext
          (funext fun l ↦ by simp [l.2.1, l.2.2.1, l.2.2.2])
          (Prod.ext (by simp)
            (Prod.ext (by simp [hij.symm]) (by simp [hik.symm, hjk.symm]))) } :=
  rfl

@[simp, grind =] theorem piSplitTriple_apply_fst (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {β : Type*} (σ : ι → β) :
    (piSplitTriple i j k hij hik hjk β σ).1 = fun l : {l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} ↦ σ l.1 :=
  rfl

@[simp, grind =] theorem piSplitTriple_apply_snd (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {β : Type*} (σ : ι → β) :
    (piSplitTriple i j k hij hik hjk β σ).2 = (σ i, σ j, σ k) := rfl

@[simp, grind =] theorem piSplitTriple_symm_apply_first (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {β : Type*} (p : ({l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} → β) × (β × β × β)) :
    (piSplitTriple i j k hij hik hjk β).symm p i = p.2.1 := by simp [piSplitTriple]

@[simp, grind =] theorem piSplitTriple_symm_apply_second (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {β : Type*} (p : ({l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} → β) × (β × β × β)) :
    (piSplitTriple i j k hij hik hjk β).symm p j = p.2.2.1 := by simp [piSplitTriple, hij.symm]

@[simp, grind =] theorem piSplitTriple_symm_apply_third (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {β : Type*} (p : ({l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} → β) × (β × β × β)) :
    (piSplitTriple i j k hij hik hjk β).symm p k = p.2.2.2 := by
  simp [piSplitTriple, hik.symm, hjk.symm]

@[simp, grind =] theorem piSplitTriple_symm_apply_ne {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) {β : Type*}
    (p : ({m : ι // m ≠ i ∧ m ≠ j ∧ m ≠ k} → β) × (β × β × β)) :
    (piSplitTriple i j k hij hik hjk β).symm p l = p.1 ⟨l, hli, hlj, hlk⟩ := by
  simp [piSplitTriple, hli, hlj, hlk]

variable [Fintype ι]

/-- Three-body reduced matrix `Γ^{(i,j,k)}` obtained by tracing out all sites outside `{i, j, k}`
and placing sites `i`, `j`, `k` in the first, second, and third slots of `β × β × β`. -/
@[expose] def tripleMarginal {R β : Type*} [AddCommMonoid R] [Fintype β] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R) :
    Matrix (β × β × β) (β × β × β) R :=
  partialTraceLeft
    (Γ.submatrix (piSplitTriple i j k hij hik hjk β).symm
      (piSplitTriple i j k hij hik hjk β).symm)

/-- Definitional expansion of `Matrix.tripleMarginal`. -/
theorem tripleMarginal_def {R β : Type*} [AddCommMonoid R] [Fintype β] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R) :
    tripleMarginal i j k hij hik hjk Γ = partialTraceLeft
      (Γ.submatrix (piSplitTriple i j k hij hik hjk β).symm
        (piSplitTriple i j k hij hik hjk β).symm) := rfl

@[simp, grind =] theorem tripleMarginal_apply {R β : Type*} [AddCommMonoid R] [Fintype β]
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R)
    (a b : β × β × β) :
    tripleMarginal i j k hij hik hjk Γ a b = ∑ τ : {l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} → β,
      Γ ((piSplitTriple i j k hij hik hjk β).symm (τ, a))
        ((piSplitTriple i j k hij hik hjk β).symm (τ, b)) := by simp [tripleMarginal_def]

@[simp] theorem tripleMarginal_zero {R β : Type*} [AddCommMonoid R] [Fintype β] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tripleMarginal i j k hij hik hjk (0 : Matrix (ι → β) (ι → β) R) = 0 := by
  simp [tripleMarginal_def]

@[simp] theorem tripleMarginal_add {R β : Type*} [AddCommMonoid R] [Fintype β] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Γ₁ Γ₂ : Matrix (ι → β) (ι → β) R) :
    tripleMarginal i j k hij hik hjk (Γ₁ + Γ₂) =
      tripleMarginal i j k hij hik hjk Γ₁ + tripleMarginal i j k hij hik hjk Γ₂ := by
  ext a b; simp [Finset.sum_add_distrib]

@[simp] theorem tripleMarginal_sub {R β : Type*} [AddCommGroup R] [Fintype β] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Γ₁ Γ₂ : Matrix (ι → β) (ι → β) R) :
    tripleMarginal i j k hij hik hjk (Γ₁ - Γ₂) =
      tripleMarginal i j k hij hik hjk Γ₁ - tripleMarginal i j k hij hik hjk Γ₂ := by
  ext a b; simp [Finset.sum_sub_distrib]

@[simp] theorem tripleMarginal_smul {S R β : Type*} [AddCommMonoid R] [DistribSMul S R]
    [Fintype β] (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : S)
    (Γ : Matrix (ι → β) (ι → β) R) :
    tripleMarginal i j k hij hik hjk (c • Γ) = c • tripleMarginal i j k hij hik hjk Γ := by
  ext a b; simp [Finset.smul_sum]

@[simp] theorem tripleMarginal_conjTranspose {R β : Type*} [AddCommMonoid R] [StarAddMonoid R]
    [Fintype β] (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Γ : Matrix (ι → β) (ι → β) R) :
    tripleMarginal i j k hij hik hjk Γᴴ = (tripleMarginal i j k hij hik hjk Γ)ᴴ := by
  ext a b; simp [star_sum]

@[simp] theorem trace_tripleMarginal {R β : Type*} [AddCommMonoid R] [Fintype β] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R) :
    (tripleMarginal i j k hij hik hjk Γ).trace = Γ.trace := by
  rw [tripleMarginal_def, trace_partialTraceLeft]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (piSplitTriple i j k hij hik hjk β).symm fun σ ↦ Γ σ σ

theorem IsHermitian.tripleMarginal {R β : Type*} [AddCommMonoid R] [StarAddMonoid R]
    [Fintype β] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {Γ : Matrix (ι → β) (ι → β) R} (hΓ : Γ.IsHermitian) :
    (tripleMarginal i j k hij hik hjk Γ).IsHermitian := by
  rw [IsHermitian, ← tripleMarginal_conjTranspose, hΓ.eq]

theorem PosSemidef.tripleMarginal {R β : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] [Fintype β] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {Γ : Matrix (ι → β) (ι → β) R} (hΓ : Γ.PosSemidef) :
    (tripleMarginal i j k hij hik hjk Γ).PosSemidef := by
  rw [tripleMarginal_def]
  exact (hΓ.submatrix (piSplitTriple i j k hij hik hjk β).symm).partialTraceLeft

theorem IsDensityMatrix.tripleMarginal {𝕜 β : Type*} [RCLike 𝕜] [Fintype β] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {Γ : Matrix (ι → β) (ι → β) 𝕜}
    (hΓ : Γ.IsDensityMatrix) : (tripleMarginal i j k hij hik hjk Γ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hΓ.posSemidef.tripleMarginal hij hik hjk,
    (trace_tripleMarginal i j k hij hik hjk Γ).trans hΓ.trace⟩

theorem tripleMarginal_piKronecker {R β : Type*} [CommSemiring R] [Fintype β]
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (M : ι → Matrix β β R) :
    tripleMarginal i j k hij hik hjk (piKronecker M) =
      (∏ l : {l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k}, (M l.1).trace) • (M i ⊗ₖ (M j ⊗ₖ M k)) := by
  have hsub : (piKronecker M).submatrix (piSplitTriple i j k hij hik hjk β).symm
        (piSplitTriple i j k hij hik hjk β).symm =
      piKronecker (fun l : {l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k} ↦ M l.1) ⊗ₖ
        (M i ⊗ₖ (M j ⊗ₖ M k)) := by
    ext ⟨τ₁, a₁, a₂, a₃⟩ ⟨τ₂, b₁, b₂, b₃⟩
    simp only [submatrix_apply, piKronecker_apply, kronecker_apply]
    let f : ι → R := fun l ↦ M l ((piSplitTriple i j k hij hik hjk β).symm (τ₁, (a₁, a₂, a₃)) l)
      ((piSplitTriple i j k hij hik hjk β).symm (τ₂, (b₁, b₂, b₃)) l)
    have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hmem_k : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
    have hprod : ∏ l : ι, f l =
        f i * (f j * (f k * ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, f l)) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) f hmem_j,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) f hmem_k]
    have hsubprod : (∏ l ∈ ((Finset.univ.erase i).erase j).erase k, f l) =
        ∏ l : {l : ι // l ≠ i ∧ l ≠ j ∧ l ≠ k}, M l.1 (τ₁ l) (τ₂ l) := by
      rw [Finset.prod_subtype (((Finset.univ.erase i).erase j).erase k)
        (p := fun l ↦ l ≠ i ∧ l ≠ j ∧ l ≠ k) (fun _ ↦ by simp [and_assoc, and_comm])]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      simp [f, piSplitTriple_symm_apply_ne hij hik hjk l.2.1 l.2.2.1 l.2.2.2]
    change ∏ l : ι, f l = _
    rw [hprod, hsubprod]
    simp only [f, piSplitTriple_symm_apply_first, piSplitTriple_symm_apply_second,
      piSplitTriple_symm_apply_third]; ring
  rw [tripleMarginal_def, hsub, partialTraceLeft_kronecker, trace_piKronecker]

theorem tripleMarginal_piKronecker_of_trace_one {R β : Type*} [CommSemiring R] [Fintype β]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (M : ι → Matrix β β R)
    (htr : ∀ l, l ≠ i → l ≠ j → l ≠ k → (M l).trace = 1) :
    tripleMarginal i j k hij hik hjk (piKronecker M) = M i ⊗ₖ (M j ⊗ₖ M k) := by
  rw [tripleMarginal_piKronecker,
    Finset.prod_eq_one (fun l _ ↦ htr l.1 l.2.1 l.2.2.1 l.2.2.2), one_smul]

end TripleSplit

end TwoAndThreeBody

/-! ### 3. Connected two-body & three-body cumulants and empirical marginals -/

section Slot13Embed
variable {R β : Type*}

/-- Embedding a two-site matrix `Δ` on slots `(1, 3)` and a single-site matrix `σ` on slot `2`
into `Matrix (β × β × β) (β × β × β) R`. -/
@[expose] def slot13Embed [MulZeroOneClass R] (Δ : Matrix (β × β) (β × β) R) (σ : Matrix β β R) :
    Matrix (β × β × β) (β × β × β) R :=
  of fun a b ↦ Δ (a.1, a.2.2) (b.1, b.2.2) * σ a.2.1 b.2.1

/-- Definitional expansion of `Matrix.slot13Embed`. -/
theorem slot13Embed_def [MulZeroOneClass R] (Δ : Matrix (β × β) (β × β) R) (σ : Matrix β β R) :
    slot13Embed Δ σ = of fun a b ↦ Δ (a.1, a.2.2) (b.1, b.2.2) * σ a.2.1 b.2.1 := by rfl

@[simp, grind =] theorem slot13Embed_apply [MulZeroOneClass R] (Δ : Matrix (β × β) (β × β) R)
    (σ : Matrix β β R) (a b : β × β × β) :
    slot13Embed Δ σ a b = Δ (a.1, a.2.2) (b.1, b.2.2) * σ a.2.1 b.2.1 := by rfl

@[simp] theorem slot13Embed_zero_left [MulZeroOneClass R] (σ : Matrix β β R) :
    slot13Embed (0 : Matrix (β × β) (β × β) R) σ = 0 := by
  ext a b; simp only [slot13Embed_apply, Matrix.zero_apply, zero_mul]

theorem trace_slot13Embed [Fintype β] [CommSemiring R] (Δ : Matrix (β × β) (β × β) R)
    (σ : Matrix β β R) : (slot13Embed Δ σ).trace = Δ.trace * σ.trace := by
  simp only [trace, diag_apply, slot13Embed_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

end Slot13Embed

section ConnectedCumulants
variable {ι R β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- Connected two-body cumulant `Δ^{(i,j)} = Γ^{(i,j)} - Γ^{(i)} ⊗ Γ^{(j)}` on distinct sites
`i ≠ j`. -/
@[expose] def connectedPairCumulant [Ring R] (i j : ι) (hij : i ≠ j)
    (Γ : Matrix (ι → β) (ι → β) R) : Matrix (β × β) (β × β) R :=
  pairMarginal i j hij Γ - marginal i Γ ⊗ₖ marginal j Γ

/-- Definitional expansion of `Matrix.connectedPairCumulant`. -/
theorem connectedPairCumulant_def [Ring R] (i j : ι) (hij : i ≠ j)
    (Γ : Matrix (ι → β) (ι → β) R) :
    connectedPairCumulant i j hij Γ = pairMarginal i j hij Γ - marginal i Γ ⊗ₖ marginal j Γ := rfl

@[simp] theorem connectedPairCumulant_apply [Ring R] (i j : ι) (hij : i ≠ j)
    (Γ : Matrix (ι → β) (ι → β) R) (a b : β × β) :
    connectedPairCumulant i j hij Γ a b =
      pairMarginal i j hij Γ a b - marginal i Γ a.1 b.1 * marginal j Γ a.2 b.2 := by
  simp [connectedPairCumulant_def]

theorem trace_connectedPairCumulant [CommRing R] (i j : ι) (hij : i ≠ j)
    {Γ : Matrix (ι → β) (ι → β) R} (hΓ : Γ.trace = 1) :
    (connectedPairCumulant i j hij Γ).trace = 0 := by
  rw [connectedPairCumulant_def, trace_sub, trace_kronecker, trace_pairMarginal, trace_marginal,
    trace_marginal, hΓ, mul_one, sub_self]

theorem partialTraceRight_connectedPairCumulant [CommRing R] (i j : ι) (hij : i ≠ j)
    {Γ : Matrix (ι → β) (ι → β) R} (hj : (marginal j Γ).trace = 1) :
    partialTraceRight (connectedPairCumulant i j hij Γ) = 0 := by
  rw [connectedPairCumulant_def, partialTraceRight_sub, partialTraceRight_pairMarginal,
    partialTraceRight_kronecker, hj, one_smul, sub_self]

theorem partialTraceLeft_connectedPairCumulant [CommRing R] (i j : ι) (hij : i ≠ j)
    {Γ : Matrix (ι → β) (ι → β) R} (hi : (marginal i Γ).trace = 1) :
    partialTraceLeft (connectedPairCumulant i j hij Γ) = 0 := by
  rw [connectedPairCumulant_def, partialTraceLeft_sub, partialTraceLeft_pairMarginal,
    partialTraceLeft_kronecker, hi, one_smul, sub_self]

theorem connectedPairCumulant_piKronecker_of_trace_one [CommRing R] (i j : ι) (hij : i ≠ j)
    (M : ι → Matrix β β R) (htr : ∀ k, (M k).trace = 1) :
    connectedPairCumulant i j hij (piKronecker M) = 0 := by
  rw [connectedPairCumulant_def,
    pairMarginal_piKronecker_of_trace_one hij M (fun k _ _ ↦ htr k),
    marginal_piKronecker_of_trace_one M (fun k _ ↦ htr k),
    marginal_piKronecker_of_trace_one M (fun k _ ↦ htr k), sub_self]

theorem traceNorm_connectedPairCumulant_piKronecker_of_trace_one {𝕜 : Type*} [RCLike 𝕜]
    (i j : ι) (hij : i ≠ j) (M : ι → Matrix β β 𝕜) (htr : ∀ k, (M k).trace = 1) :
    (connectedPairCumulant i j hij (piKronecker M)).traceNorm = 0 := by
  rw [connectedPairCumulant_piKronecker_of_trace_one i j hij M htr, traceNorm_zero]

/-- Connected three-body cumulant `Δ^{(i,j,k)}` on distinct sites `i, j, k`:
`Γ^{(i,j,k)} - Γ^{(i)} ⊗ Γ^{(j)} ⊗ Γ^{(k)} - Δ^{(i,j)} ⊗ Γ^{(k)} - Δ^{(i,k)}_{13} ⊗ Γ^{(j)}_2`
`- Γ^{(i)} ⊗ Δ^{(j,k)}`. -/
@[expose] def connectedTripleCumulant [CommRing R] (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R) : Matrix (β × β × β) (β × β × β) R :=
  tripleMarginal i j k hij hik hjk Γ -
    marginal i Γ ⊗ₖ (marginal j Γ ⊗ₖ marginal k Γ) -
    (connectedPairCumulant i j hij Γ ⊗ₖ marginal k Γ).submatrix
      (Equiv.prodAssoc β β β).symm (Equiv.prodAssoc β β β).symm -
    slot13Embed (connectedPairCumulant i k hik Γ) (marginal j Γ) -
    marginal i Γ ⊗ₖ connectedPairCumulant j k hjk Γ

/-- Definitional expansion of `Matrix.connectedTripleCumulant`. -/
theorem connectedTripleCumulant_def [CommRing R] (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R) :
    connectedTripleCumulant i j k hij hik hjk Γ =
      tripleMarginal i j k hij hik hjk Γ -
        marginal i Γ ⊗ₖ (marginal j Γ ⊗ₖ marginal k Γ) -
        (connectedPairCumulant i j hij Γ ⊗ₖ marginal k Γ).submatrix
          (Equiv.prodAssoc β β β).symm (Equiv.prodAssoc β β β).symm -
        slot13Embed (connectedPairCumulant i k hik Γ) (marginal j Γ) -
        marginal i Γ ⊗ₖ connectedPairCumulant j k hjk Γ := by rfl

@[simp] theorem connectedTripleCumulant_apply [CommRing R] (i j k : ι) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (Γ : Matrix (ι → β) (ι → β) R) (a b : β × β × β) :
    connectedTripleCumulant i j k hij hik hjk Γ a b =
      tripleMarginal i j k hij hik hjk Γ a b -
        marginal i Γ a.1 b.1 * (marginal j Γ a.2.1 b.2.1 * marginal k Γ a.2.2 b.2.2) -
        connectedPairCumulant i j hij Γ (a.1, a.2.1) (b.1, b.2.1) * marginal k Γ a.2.2 b.2.2 -
        connectedPairCumulant i k hik Γ (a.1, a.2.2) (b.1, b.2.2) * marginal j Γ a.2.1 b.2.1 -
        marginal i Γ a.1 b.1 * connectedPairCumulant j k hjk Γ a.2 b.2 := by
  simp [connectedTripleCumulant_def]

private lemma trace_prodAssoc_symm {R : Type*} [AddCommMonoid R]
    (M : Matrix ((β × β) × β) ((β × β) × β) R) :
    (M.submatrix (Equiv.prodAssoc β β β).symm (Equiv.prodAssoc β β β).symm).trace = M.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (Equiv.prodAssoc β β β).symm fun p ↦ M p p

theorem trace_connectedTripleCumulant [CommRing R] (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {Γ : Matrix (ι → β) (ι → β) R} (hΓ : Γ.trace = 1) :
    (connectedTripleCumulant i j k hij hik hjk Γ).trace = 0 := by
  rw [connectedTripleCumulant_def, trace_sub, trace_sub, trace_sub, trace_sub,
    trace_tripleMarginal, trace_kronecker, trace_kronecker, trace_marginal, trace_marginal,
    trace_marginal, trace_prodAssoc_symm, trace_kronecker,
    trace_connectedPairCumulant i j hij hΓ, zero_mul,
    trace_slot13Embed, trace_connectedPairCumulant i k hik hΓ, zero_mul,
    trace_kronecker, trace_connectedPairCumulant j k hjk hΓ, mul_zero,
    hΓ, mul_one, mul_one, sub_self, sub_zero, sub_zero, sub_zero]

theorem connectedTripleCumulant_piKronecker_of_trace_one [CommRing R] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (M : ι → Matrix β β R)
    (htr : ∀ l, (M l).trace = 1) :
    connectedTripleCumulant i j k hij hik hjk (piKronecker M) = 0 := by
  rw [connectedTripleCumulant_def,
    tripleMarginal_piKronecker_of_trace_one hij hik hjk M (fun l _ _ _ ↦ htr l),
    marginal_piKronecker_of_trace_one M (fun l _ ↦ htr l),
    marginal_piKronecker_of_trace_one M (fun l _ ↦ htr l),
    marginal_piKronecker_of_trace_one M (fun l _ ↦ htr l),
    connectedPairCumulant_piKronecker_of_trace_one i j hij M htr,
    connectedPairCumulant_piKronecker_of_trace_one i k hik M htr,
    connectedPairCumulant_piKronecker_of_trace_one j k hjk M htr,
    zero_kronecker, slot13Embed_zero_left, kronecker_zero]
  ext a b
  simp

end ConnectedCumulants

/-! ### 4. Empirical and leave-one-out single-site marginals -/

section EmpiricalMarginals
variable {N : ℕ} {β : Type*} [Fintype β]

/-- Empirical single-site marginal `N⁻¹ ∑ j, marginal j Γ` of an `N`-partite matrix `Γ`. -/
@[expose] def empiricalMarginal (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) : Matrix β β ℂ :=
  ((N : ℂ)⁻¹) • ∑ j : Fin N, marginal j Γ

/-- Definitional expansion of `Matrix.empiricalMarginal`. -/
theorem empiricalMarginal_def (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) :
    empiricalMarginal Γ = ((N : ℂ)⁻¹) • ∑ j : Fin N, marginal j Γ := by rfl

@[simp] theorem empiricalMarginal_apply (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) (a b : β) :
    empiricalMarginal Γ a b = ((N : ℂ)⁻¹) * ∑ j : Fin N, marginal j Γ a b := by
  simp [empiricalMarginal_def, Matrix.sum_apply]

/-- Leave-one-out single-site marginal `(N - 1)⁻¹ ∑ k ≠ j, marginal k Γ` omitting site `j`. -/
@[expose] def leaveOneOutMarginal (j : Fin N) (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) :
    Matrix β β ℂ :=
  (((N - 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.univ.erase j, marginal k Γ

/-- Definitional expansion of `Matrix.leaveOneOutMarginal`. -/
theorem leaveOneOutMarginal_def (j : Fin N) (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) :
    leaveOneOutMarginal j Γ =
      (((N - 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.univ.erase j, marginal k Γ := by rfl

@[simp] theorem leaveOneOutMarginal_apply (j : Fin N) (Γ : Matrix (Fin N → β) (Fin N → β) ℂ)
    (a b : β) :
    leaveOneOutMarginal j Γ a b =
      (((N - 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.univ.erase j, marginal k Γ a b := by
  simp [leaveOneOutMarginal_def, Matrix.sum_apply]

theorem trace_empiricalMarginal (hN : 1 ≤ N) (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) :
    (empiricalMarginal Γ).trace = Γ.trace := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalMarginal_def, trace_smul, trace_sum]
  simp only [trace_marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

theorem isDensityMatrix_empiricalMarginal (hN : 1 ≤ N)
    {Γ : Matrix (Fin N → β) (Fin N → β) ℂ} (hΓ : Γ.IsDensityMatrix) :
    (empiricalMarginal Γ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨?_, (trace_empiricalMarginal hN Γ).trans hΓ.trace⟩
  have hsmul : ((N : ℂ)⁻¹) • (∑ j : Fin N, marginal j Γ) =
      ((N : ℝ)⁻¹ : ℝ) • (∑ j : Fin N, marginal j Γ) := by
    ext a b; simp [Complex.real_smul]
  rw [empiricalMarginal_def, hsmul]
  exact (posSemidef_sum _ fun j _ ↦ hΓ.posSemidef.marginal).smul (by positivity)

theorem trace_leaveOneOutMarginal (hN : 2 ≤ N) (j : Fin N)
    (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) : (leaveOneOutMarginal j Γ).trace = Γ.trace := by
  have hN0 : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [leaveOneOutMarginal_def, trace_smul, trace_sum]
  simp only [trace_marginal, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN0, one_mul]

theorem isDensityMatrix_leaveOneOutMarginal (hN : 2 ≤ N) (j : Fin N)
    {Γ : Matrix (Fin N → β) (Fin N → β) ℂ} (hΓ : Γ.IsDensityMatrix) :
    (leaveOneOutMarginal j Γ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨?_, (trace_leaveOneOutMarginal hN j Γ).trans hΓ.trace⟩
  have hsmul : (((N - 1 : ℕ) : ℂ)⁻¹) • (∑ k ∈ Finset.univ.erase j, marginal k Γ) =
      (((N - 1 : ℕ) : ℝ)⁻¹ : ℝ) • (∑ k ∈ Finset.univ.erase j, marginal k Γ) := by
    ext a b; simp [Complex.real_smul]
  rw [leaveOneOutMarginal_def, hsmul]
  exact (posSemidef_sum _ fun k _ ↦ hΓ.posSemidef.marginal).smul (by positivity)

end EmpiricalMarginals

/-! ### 5. Two-qubit product and Bell-state cumulant witnesses -/

section CumulantWitnesses

private lemma inv_ofReal_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Concrete two-qubit (`N = 2, β = Fin 2`) witness theorem over `ℂ` exhibiting:
1. the computational-basis product state `|00⟩⟨00|`, which is a density matrix with vanishing
   connected pair cumulant `connectedPairCumulant 0 1 _ Γ₀ = 0`, and
2. the maximally entangled Bell state `(|00⟩ + |11⟩) / √2`, which is a density matrix with
   nonvanishing, traceless connected pair cumulant `connectedPairCumulant 0 1 _ Γ₁ ≠ 0`. -/
theorem exists_connectedPairCumulant_witnesses :
    (∃ Γ₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      Γ₀.IsDensityMatrix ∧ connectedPairCumulant 0 1 (by decide) Γ₀ = 0) ∧
    (∃ Γ₁ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      Γ₁.IsDensityMatrix ∧ connectedPairCumulant 0 1 (by decide) Γ₁ ≠ 0 ∧
        (connectedPairCumulant 0 1 (by decide) Γ₁).trace = 0) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let ket0 : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun a ↦ if a = 0 then 1 else 0
  have hket0_psd : ket0.PosSemidef := PosSemidef.diagonal fun a ↦ by fin_cases a <;> norm_num
  have hket0_tr : ket0.trace = 1 := by simp [ket0, trace_diagonal]
  let Γ₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := piKronecker fun _ : Fin 2 ↦ ket0
  have hΓ₀_dm : Γ₀.IsDensityMatrix := isDensityMatrix_iff.mpr
    ⟨PosSemidef.piKronecker fun _ ↦ hket0_psd, by simp [Γ₀, trace_piKronecker, hket0_tr]⟩
  have hΓ₀_cum : connectedPairCumulant 0 1 h01 Γ₀ = 0 :=
    connectedPairCumulant_piKronecker_of_trace_one 0 1 h01 _ fun _ ↦ hket0_tr
  let ψ : (Fin 2 → Fin 2) → ℂ := fun σ ↦
    if σ 0 = σ 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
  have hψ_norm : ∑ σ : Fin 2 → Fin 2, ‖ψ σ‖ ^ 2 = 1 := by
    have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 2⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num)]
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, ψ]
    norm_num [hnorm]
  let Γ₁ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := pureVecDensity ψ
  have hΓ₁_dm : Γ₁.IsDensityMatrix := isDensityMatrix_pureVecDensity hψ_norm
  have hpair : pairMarginal 0 1 h01 Γ₁ (0, 0) (1, 1) = 2⁻¹ := by
    have hempty : IsEmpty {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} :=
      ⟨fun ⟨k, hk0, hk1⟩ ↦ by fin_cases k <;> contradiction⟩
    rw [pairMarginal_apply, Fintype.sum_unique]
    simp [Γ₁, pureVecDensity_apply, ψ, inv_ofReal_sqrt_two_mul_self]
  have hmarg0 : marginal 0 Γ₁ 0 1 = 0 := by
    rw [marginal_apply]
    let e : Fin 2 ≃ ({k : Fin 2 // k ≠ 0} → Fin 2) :=
      { toFun := fun c _ ↦ c, invFun := fun τ ↦ τ ⟨1, by decide⟩,
        left_inv := fun _ ↦ rfl,
        right_inv := fun τ ↦ funext fun ⟨k, hk⟩ ↦ by fin_cases k <;> [contradiction; rfl] }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp [e, Γ₁, pureVecDensity_apply, ψ]
  have hcum_ne : connectedPairCumulant 0 1 h01 Γ₁ ≠ 0 := by
    intro hzero
    have hentry := congr_fun₂ hzero (0, 0) (1, 1)
    simp only [connectedPairCumulant_apply, hpair, hmarg0, zero_mul, sub_zero,
      Matrix.zero_apply] at hentry
    norm_num at hentry
  exact ⟨⟨Γ₀, hΓ₀_dm, hΓ₀_cum⟩,
    ⟨Γ₁, hΓ₁_dm, hcum_ne, trace_connectedPairCumulant 0 1 h01 hΓ₁_dm.trace⟩⟩

end CumulantWitnesses

end Matrix

end

end
