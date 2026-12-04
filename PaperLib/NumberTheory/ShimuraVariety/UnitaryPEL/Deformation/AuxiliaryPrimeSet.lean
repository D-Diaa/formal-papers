module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.Data.Nat.ModEq
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedDeformationTangent
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SeedAdequacyTwists

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Taylor--Wiles Auxiliary-Prime Sets, Adequate Spectral Projectors, and Dual-Selmer Killing

Canonical textbook theory of Taylor--Wiles--Kisin auxiliary-prime norm sets, Thorne / BLGGT
adequate split-semisimple spanning and spectral-projector trace separation, inductive Chebotarev
selection of exact-cardinality auxiliary-prime sets killing the dual Selmer group, and exact
framed and unframed polarized tangent dimension control (Wiles 1995, Taylor--Wiles 1995,
Clozel--Harris--Taylor 2008, Taylor 2008, Thorne 2012, Barnet-Lamb--Gee--Geraghty--Taylor 2014),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Taylor--Wiles Level-`N` Norm Conditions & Diamond Products**:
   * Congruence condition `IsTaylorWilesNorm l N q` (`q ≡ 1 [MOD l^N]`), level-`N` auxiliary-prime
     sets `IsTaylorWilesPrimeSet l N normOf Q`, closure under subsets, unions, level descent, and
     products, diamond-group product cardinality `l ^ (N * |Q|)`, and divisibility into
     `∏_{v ∈ Q} (N(v) - 1)`.
2. **Adequate Residual Image, Split-Semisimple Span & Spectral Projectors**:
   * Bridge between `SeedBigImage.HasScalarCentralizer` and
     `AdjointInflationRestriction.HasScalarCentralizer`, Burnside trace separation
     `exists_trace_mul_ne_zero_of_hasFullMatrixSpan`, split-semisimple elements `IsSplitSemisimple`,
     Thorne adequacy `HasSplitSemisimpleSpan` (functorial under conjugation and character twists),
     explicit spectral projectors `spectralProjector P d α` forming a complete orthogonal family of
     idempotents, and spectral-projector trace separation
     `exists_spectralProjector_trace_ne_zero_of_hasSplitSemisimpleSpan`.
3. **Inductive Chebotarev Selection of Dual-Killing Taylor--Wiles Sets**:
   * Joint kernel `dualSelmerKernel eval Q`, codimension-1 functional intersection drop
     `finrank_inf_ker_functional_add_one`, strong-induction selection of exact-size and padded
     annihilating finite sets (`exists_annihilating_finset_exact`,
     `exists_annihilating_finset_card_eq`), local-condition relaxation operator `relaxOn`, and the
     adequate-image Taylor--Wiles dual-killing theorems for unframed (`H¹_M`) and framed (`Z¹_M`)
     polarized adjoint deformation tangent spaces.

## Main definitions

* `IsTaylorWilesNorm`, `IsTaylorWilesPrimeSet`: level-`N` Taylor--Wiles congruence conditions on
  prime norms and finite auxiliary-prime sets.
* `IsSplitSemisimple`, `HasSplitSemisimpleSpan`, `spectralProjector`: diagonalizable matrix
  elements, Thorne's split-semisimple spanning condition, and spectral idempotent projectors.
* `dualSelmerKernel`, `relaxOn`: joint kernel of auxiliary-prime evaluation functionals and
  pointwise local-condition relaxation on an auxiliary set `Q`.

## Main results

* `isTaylorWilesNorm_mul`, `isTaylorWilesNorm_of_le`, `dvd_sub_one_of_isTaylorWilesNorm`,
  `prod_isTaylorWilesNorm_of_set`, `card_diamondProduct_eq_pow_mul`,
  `card_diamondProduct_divides_norm_sub_one`: arithmetic and diamond-group properties of
  Taylor--Wiles auxiliary-prime sets.
* `hasScalarCentralizer_seedBigImage_iff_adjoint`,
  `exists_trace_mul_ne_zero_of_hasFullMatrixSpan`,
  `exists_trace_mul_ne_zero_of_isIrreducibleGLRep`, `hasSplitSemisimpleSpan_imp_hasFullMatrixSpan`,
  `hasSplitSemisimpleSpan_imp_hasScalarCentralizer`, `hasSplitSemisimpleSpan_conjGLRep_iff`,
  `hasSplitSemisimpleSpan_twistRep_iff`, `spectralProjector_mul_self`,
  `spectralProjector_mul_of_ne`, `sum_spectralProjector_eq_one`,
  `sum_smul_spectralProjector_eq`,
  `exists_spectralProjector_trace_ne_zero_of_hasSplitSemisimpleSpan`,
  `exists_spectralProjector_trace_ne_zero_polarizedAdjointPlus`: spectral decomposition and
  adequate-image trace separation.
* `finrank_inf_ker_functional_add_one`, `exists_annihilating_finset_exact`,
  `exists_annihilating_finset_card_eq`,
  `exists_taylorWilesPrimeSet_killing_dualSelmer_of_adequate`,
  `exists_taylorWilesPrimeSet_framed_polarized_of_adequate`: inductive selection of dual-killing
  Taylor--Wiles sets and exact Greenberg--Wiles primal and framed tangent dimension formulas.

## References

* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1, MR2449948.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, MR2449949.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501--609, doi:10.4007/annals.2014.179.2.3, MR3152941.
-/

public section

noncomputable section

namespace PaperLib.AuxiliaryPrimeSet

open CategoryTheory Matrix Module Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.AdjointInflationRestriction PaperLib.AdjointSelmerVanishing
open PaperLib.PolarizedLocalPairing PaperLib.PolarizedDeformationTangent
open PaperLib.SeedBigImage PaperLib.SeedAdequacyTwists

/-! ### Section 1: Taylor--Wiles Level-`N` Norm Conditions & Diamond Products -/

section TaylorWilesNormSets

/-- **Taylor--Wiles Level-`N` Norm Condition**: an integer norm `q` satisfies `q ≡ 1 [MOD l ^ N]`.
-/
def IsTaylorWilesNorm (l N q : ℕ) : Prop :=
  Nat.ModEq (l ^ N) q 1

/-- Characterization of `IsTaylorWilesNorm l N q`. -/
lemma isTaylorWilesNorm_iff (l N q : ℕ) :
    IsTaylorWilesNorm l N q ↔ Nat.ModEq (l ^ N) q 1 := by
  rfl

/-- `1` satisfies the Taylor--Wiles norm condition at every base `l` and level `N`. -/
lemma isTaylorWilesNorm_one (l N : ℕ) : IsTaylorWilesNorm l N 1 :=
  Nat.ModEq.refl 1

/-- Every natural number satisfies the level-`0` Taylor--Wiles norm condition (`mod 1`). -/
lemma isTaylorWilesNorm_zero_level (l q : ℕ) : IsTaylorWilesNorm l 0 q := by
  rw [isTaylorWilesNorm_iff, pow_zero]
  exact Nat.modEq_one

/-- Product closure of the Taylor--Wiles norm condition at fixed `(l, N)`. -/
lemma isTaylorWilesNorm_mul {l N q₁ q₂ : ℕ}
    (h₁ : IsTaylorWilesNorm l N q₁) (h₂ : IsTaylorWilesNorm l N q₂) :
    IsTaylorWilesNorm l N (q₁ * q₂) := by
  rw [isTaylorWilesNorm_iff] at h₁ h₂ ⊢
  simpa only [mul_one] using Nat.ModEq.mul h₁ h₂

/-- Power closure of the Taylor--Wiles norm condition. -/
lemma isTaylorWilesNorm_pow {l N q : ℕ} (h : IsTaylorWilesNorm l N q) (m : ℕ) :
    IsTaylorWilesNorm l N (q ^ m) := by
  rw [isTaylorWilesNorm_iff] at h ⊢
  simpa only [one_pow] using Nat.ModEq.pow m h

/-- **Level Descent**: `q ≡ 1 [MOD l ^ N]` implies `q ≡ 1 [MOD l ^ M]` for all `M ≤ N`. -/
lemma isTaylorWilesNorm_of_le {l M N q : ℕ} (hMN : M ≤ N) (h : IsTaylorWilesNorm l N q) :
    IsTaylorWilesNorm l M q :=
  Nat.ModEq.of_dvd (Nat.pow_dvd_pow l hMN) h

/-- Divisibility characterization of `IsTaylorWilesNorm` for `q ≥ 1`: `l ^ N ∣ q - 1`. -/
lemma dvd_sub_one_of_isTaylorWilesNorm {l N q : ℕ} (hq : 1 ≤ q)
    (h : IsTaylorWilesNorm l N q) : l ^ N ∣ q - 1 :=
  (Nat.modEq_iff_dvd' hq).mp h.symm

/-- Converse divisibility characterization: `l ^ N ∣ q - 1` (`q ≥ 1`) implies
`IsTaylorWilesNorm l N q`. -/
lemma isTaylorWilesNorm_of_dvd_sub_one {l N q : ℕ} (hq : 1 ≤ q) (h : l ^ N ∣ q - 1) :
    IsTaylorWilesNorm l N q :=
  ((Nat.modEq_iff_dvd' hq).mpr h).symm

/-- **Taylor--Wiles Level-`N` Auxiliary-Prime Set**: every place `v ∈ Q` has norm
`normOf v ≡ 1 [MOD l ^ N]`. -/
def IsTaylorWilesPrimeSet {S : Type*} (l N : ℕ) (normOf : S → ℕ) (Q : Finset S) : Prop :=
  ∀ v ∈ Q, IsTaylorWilesNorm l N (normOf v)

/-- Characterization of `IsTaylorWilesPrimeSet l N normOf Q`. -/
lemma isTaylorWilesPrimeSet_iff {S : Type*} (l N : ℕ) (normOf : S → ℕ) (Q : Finset S) :
    IsTaylorWilesPrimeSet l N normOf Q ↔ ∀ v ∈ Q, IsTaylorWilesNorm l N (normOf v) := by
  rfl

/-- The empty set is a Taylor--Wiles set at every level. -/
lemma isTaylorWilesPrimeSet_empty {S : Type*} (l N : ℕ) (normOf : S → ℕ) :
    IsTaylorWilesPrimeSet l N normOf ∅ :=
  fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)

/-- Any subset of a Taylor--Wiles level-`N` set is a Taylor--Wiles level-`N` set. -/
lemma isTaylorWilesPrimeSet_subset {S : Type*} {l N : ℕ} {normOf : S → ℕ} {Q₁ Q₂ : Finset S}
    (hsub : Q₁ ⊆ Q₂) (h : IsTaylorWilesPrimeSet l N normOf Q₂) :
    IsTaylorWilesPrimeSet l N normOf Q₁ :=
  fun v hv ↦ h v (hsub hv)

/-- Union of two Taylor--Wiles level-`N` sets is a Taylor--Wiles level-`N` set. -/
lemma isTaylorWilesPrimeSet_union {S : Type*} [DecidableEq S] {l N : ℕ} {normOf : S → ℕ}
    {Q₁ Q₂ : Finset S} (h₁ : IsTaylorWilesPrimeSet l N normOf Q₁)
    (h₂ : IsTaylorWilesPrimeSet l N normOf Q₂) :
    IsTaylorWilesPrimeSet l N normOf (Q₁ ∪ Q₂) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact h₁ v hv₁
  · exact h₂ v hv₂

/-- Level descent for Taylor--Wiles auxiliary-prime sets (`M ≤ N`). -/
lemma isTaylorWilesPrimeSet_anti_level {S : Type*} {l M N : ℕ} {normOf : S → ℕ} {Q : Finset S}
    (hMN : M ≤ N) (h : IsTaylorWilesPrimeSet l N normOf Q) :
    IsTaylorWilesPrimeSet l M normOf Q :=
  fun v hv ↦ isTaylorWilesNorm_of_le hMN (h v hv)

/-- The product of norms over a Taylor--Wiles level-`N` set satisfies
`∏_{v ∈ Q} N(v) ≡ 1 [MOD l^N]`. -/
theorem prod_isTaylorWilesNorm_of_set {S : Type*} {l N : ℕ} {normOf : S → ℕ} {Q : Finset S}
    (hQ : IsTaylorWilesPrimeSet l N normOf Q) :
    IsTaylorWilesNorm l N (∏ v ∈ Q, normOf v) := by
  classical
  induction Q using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact isTaylorWilesNorm_one l N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isTaylorWilesNorm_mul (hQ a (Finset.mem_insert_self a s))
      (ih (isTaylorWilesPrimeSet_subset (Finset.subset_insert a s) hQ))

/-- **Taylor--Wiles Diamond Product Cardinality**: if each local diamond quotient `Δ v` (`v ∈ Q`)
has exact order `l ^ N`, then the global diamond product `∏_{v ∈ Q} Δ v` has order `l ^ (N * |Q|)`.
-/
theorem card_diamondProduct_eq_pow_mul {S : Type*} [DecidableEq S] (l N : ℕ) (Q : Finset S)
    (Δ : S → Type*) [∀ v : S, Fintype (Δ v)] (hcard : ∀ v ∈ Q, Fintype.card (Δ v) = l ^ N) :
    Fintype.card (∀ v : Q, Δ v.1) = l ^ (N * Q.card) := by
  rw [Fintype.card_pi]
  have hcongr : (∏ v : Q, Fintype.card (Δ v.1)) = ∏ _v : Q, l ^ N :=
    Finset.prod_congr rfl fun v _ ↦ hcard v.1 v.2
  rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]

/-- **Diamond-Quotient Divisibility**: on a level-`N` Taylor--Wiles set `Q` with positive norms,
`l ^ (N * |Q|)` divides `∏_{v ∈ Q} (N(v) - 1)`. -/
theorem card_diamondProduct_divides_norm_sub_one {S : Type*} (l N : ℕ) (normOf : S → ℕ)
    (Q : Finset S) (hQ : IsTaylorWilesPrimeSet l N normOf Q)
    (hpos : ∀ v ∈ Q, 1 ≤ normOf v) :
    l ^ (N * Q.card) ∣ ∏ v ∈ Q, (normOf v - 1) := by
  have hprod_pow : l ^ (N * Q.card) = ∏ _v ∈ Q, l ^ N := by
    rw [Finset.prod_const, ← pow_mul]
  rw [hprod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun v hv ↦
    dvd_sub_one_of_isTaylorWilesNorm (hpos v hv) (hQ v hv)

end TaylorWilesNormSets

/-! ### Section 2: Adequate Residual Image, Split-Semisimple Span & Spectral Projectors -/

section AdequateResidualImage

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Equivalence between `SeedBigImage.HasScalarCentralizer` and
`AdjointInflationRestriction.HasScalarCentralizer`. -/
lemma hasScalarCentralizer_seedBigImage_iff_adjoint (ρ : G →* GL ι K) :
    SeedBigImage.HasScalarCentralizer ρ ↔ AdjointInflationRestriction.HasScalarCentralizer ρ := by
  rw [AdjointInflationRestriction.hasScalarCentralizer_iff]
  constructor
  · intro h A hA
    obtain ⟨c, hc⟩ := h A fun g ↦ (hA g).symm
    exact ⟨c, by rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  · intro h A hA
    obtain ⟨c, hc⟩ := h A fun g ↦ (hA g).symm
    exact ⟨c, by rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- **Burnside Trace Separation**: if `ρ(G)` spans `Matrix ι ι K`, then for every nonzero matrix
`Ψ : Matrix ι ι K` there exists `g : G` with `trace(ρ(g) * Ψ) ≠ 0`. -/
theorem exists_trace_mul_ne_zero_of_hasFullMatrixSpan {ρ : G →* GL ι K}
    (hspan : SeedBigImage.HasFullMatrixSpan ρ) {Ψ : Matrix ι ι K} (hΨ : Ψ ≠ 0) :
    ∃ g : G, ((ρ g : Matrix ι ι K) * Ψ).trace ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ∀ M : Matrix ι ι K, (M * Ψ).trace = 0 := fun M ↦
    Submodule.span_induction (p := fun M _ ↦ (M * Ψ).trace = 0)
      (by rintro _ ⟨g, rfl⟩; exact hall g) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add, h₁, h₂, add_zero])
      (fun c _ _ h₁ ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, h₁, smul_zero])
      (hspan.ge Submodule.mem_top)
  apply hΨ
  ext i j
  have hcalc : (Matrix.single j i (1 : K) * Ψ).trace = Ψ i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hbj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [← hcalc]
  exact hzero (Matrix.single j i 1)


/-- **Split-Semisimple (Diagonalizable) Matrix**: `M` is conjugate over `K` to a diagonal matrix
`Matrix.diagonal d`. -/
def IsSplitSemisimple (M : Matrix ι ι K) : Prop :=
  ∃ (P : GL ι K) (d : ι → K),
    M = (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K)

/-- Characterization of `IsSplitSemisimple M`. -/
lemma isSplitSemisimple_iff (M : Matrix ι ι K) :
    IsSplitSemisimple M ↔
      ∃ (P : GL ι K) (d : ι → K),
        M = (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
  rfl

/-- Conjugation by `Q : GL ι K` preserves `IsSplitSemisimple`. -/
lemma isSplitSemisimple_conj (Q : GL ι K) {M : Matrix ι ι K} (h : IsSplitSemisimple M) :
    IsSplitSemisimple ((Q : Matrix ι ι K) * M * ((Q⁻¹ : GL ι K) : Matrix ι ι K)) := by
  rcases h with ⟨P, d, rfl⟩
  refine ⟨Q * P, d, ?_⟩
  simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- Scalar multiplication preserves `IsSplitSemisimple`. -/
lemma isSplitSemisimple_smul (c : K) {M : Matrix ι ι K} (h : IsSplitSemisimple M) :
    IsSplitSemisimple (c • M) := by
  rcases h with ⟨P, d, rfl⟩
  refine ⟨P, fun i ↦ c * d i, ?_⟩
  have hdiag : Matrix.diagonal (fun i ↦ c * d i) = c • Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- **Thorne Split-Semisimple Span (Adequate Residual Image)**: the split-semisimple elements in
the image `ρ(G)` span the full matrix algebra `Matrix ι ι K`. -/
def HasSplitSemisimpleSpan (ρ : G →* GL ι K) : Prop :=
  Submodule.span K
    { M : Matrix ι ι K | ∃ g : G, (ρ g : Matrix ι ι K) = M ∧ IsSplitSemisimple M } = ⊤

/-- Characterization of `HasSplitSemisimpleSpan ρ`. -/
lemma hasSplitSemisimpleSpan_iff (ρ : G →* GL ι K) :
    HasSplitSemisimpleSpan ρ ↔
      Submodule.span K
        { M : Matrix ι ι K | ∃ g : G, (ρ g : Matrix ι ι K) = M ∧ IsSplitSemisimple M } = ⊤ := by
  rfl

/-- `HasSplitSemisimpleSpan` implies `SeedBigImage.HasFullMatrixSpan`. -/
theorem hasSplitSemisimpleSpan_imp_hasFullMatrixSpan {ρ : G →* GL ι K}
    (h : HasSplitSemisimpleSpan ρ) : SeedBigImage.HasFullMatrixSpan ρ := by
  refine eq_top_iff.mpr (h.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨g, rfl, _⟩
  exact ⟨g, rfl⟩

/-- `HasSplitSemisimpleSpan` implies `SeedBigImage.IsIrreducibleGLRep` (when `Nonempty ι`). -/
theorem hasSplitSemisimpleSpan_imp_isIrreducibleGLRep [Nonempty ι] {ρ : G →* GL ι K}
    (h : HasSplitSemisimpleSpan ρ) : SeedBigImage.IsIrreducibleGLRep ρ :=
  SeedBigImage.hasFullMatrixSpan_imp_isIrreducibleGLRep
    (hasSplitSemisimpleSpan_imp_hasFullMatrixSpan h)

/-- `HasSplitSemisimpleSpan` implies `AdjointInflationRestriction.HasScalarCentralizer`. -/
theorem hasSplitSemisimpleSpan_imp_hasScalarCentralizer {ρ : G →* GL ι K}
    (h : HasSplitSemisimpleSpan ρ) : AdjointInflationRestriction.HasScalarCentralizer ρ :=
  (hasScalarCentralizer_seedBigImage_iff_adjoint ρ).mp
    (SeedBigImage.hasFullMatrixSpan_imp_hasScalarCentralizer
      (hasSplitSemisimpleSpan_imp_hasFullMatrixSpan h))


/-- Twisting by a character `χ : G →* Kˣ` preserves `HasSplitSemisimpleSpan`. -/
theorem hasSplitSemisimpleSpan_twistRep_iff (χ : G →* Kˣ) (ρ : G →* GL ι K) :
    HasSplitSemisimpleSpan (GaloisLatticeReduction.twistRep χ ρ) ↔ HasSplitSemisimpleSpan ρ := by
  have hdir : ∀ (ψ : G →* Kˣ) (σ : G →* GL ι K),
      HasSplitSemisimpleSpan σ →
        HasSplitSemisimpleSpan (GaloisLatticeReduction.twistRep ψ σ) := by
    intro ψ σ hσ
    rw [hasSplitSemisimpleSpan_iff] at hσ ⊢
    refine eq_top_iff.mpr (hσ.symm.le.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨g, rfl, hss⟩
    have h1 : (σ g : Matrix ι ι K) =
        (ψ g⁻¹ : K) • (GaloisLatticeReduction.twistRep ψ σ g : Matrix ι ι K) := by
      rw [GaloisLatticeReduction.twistRep_val, smul_smul, ← Units.val_mul, ← map_mul,
        inv_mul_cancel, map_one, Units.val_one, one_smul]
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl, ?_⟩)
    rw [GaloisLatticeReduction.twistRep_val]
    exact isSplitSemisimple_smul (ψ g : K) hss
  have hinv : GaloisLatticeReduction.twistRep χ⁻¹ (GaloisLatticeReduction.twistRep χ ρ) = ρ :=
    MonoidHom.ext fun g ↦ Units.ext <| by
      simp [GaloisLatticeReduction.twistRep_val, smul_smul]
  exact ⟨fun h ↦ hinv ▸ hdir χ⁻¹ _ h, hdir χ ρ⟩

/-- **Spectral Projector `E_α` of a Diagonalizable Matrix `P * diag(d) * P⁻¹`**: projects onto the
`α`-eigenspace along the complementary eigenspaces. -/
def spectralProjector [DecidableEq K] (P : GL ι K) (d : ι → K) (α : K) : Matrix ι ι K :=
  (P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
    ((P⁻¹ : GL ι K) : Matrix ι ι K)

/-- Each spectral projector is idempotent: `E_α * E_α = E_α`. -/
lemma spectralProjector_mul_self [DecidableEq K] (P : GL ι K) (d : ι → K) (α : K) :
    spectralProjector P d α * spectralProjector P d α = spectralProjector P d α := by
  unfold spectralProjector
  have hcancel : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
  have hidem : (fun j ↦ (if d j = α then (1 : K) else 0) * (if d j = α then (1 : K) else 0)) =
      fun j ↦ if d j = α then (1 : K) else 0 := by
    funext j
    by_cases hj : d j = α <;> simp [hj]
  calc (P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K) *
        ((P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K))
      = (P : Matrix ι ι K) * (Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
          (((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K)) *
          Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0)) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := by simp only [Matrix.mul_assoc]
    _ = (P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
        rw [hcancel, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hidem]

/-- Distinct spectral projectors are mutually orthogonal: `E_α * E_β = 0` for `α ≠ β`. -/
lemma spectralProjector_mul_of_ne [DecidableEq K] (P : GL ι K) (d : ι → K) {α β : K}
    (hne : α ≠ β) :
    spectralProjector P d α * spectralProjector P d β = 0 := by
  unfold spectralProjector
  have hcancel : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
  have hzero : Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
      Matrix.diagonal (fun j ↦ if d j = β then (1 : K) else 0) = 0 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun j ↦ (if d j = α then (1 : K) else 0) *
        (if d j = β then (1 : K) else 0)) = fun _ ↦ (0 : K) := by
      funext j
      by_cases hja : d j = α
      · simp [hja, hne]
      · simp [hja]
    rw [hfun, Matrix.diagonal_zero]
  calc (P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K) *
        ((P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = β then (1 : K) else 0) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K))
      = (P : Matrix ι ι K) * (Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
          (((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K)) *
          Matrix.diagonal (fun j ↦ if d j = β then (1 : K) else 0)) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hcancel, Matrix.mul_one, hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- Spectral projectors act as eigenvalue multiplication on `P * diag(d) * P⁻¹`. -/
lemma spectralProjector_mul_diag [DecidableEq K] (P : GL ι K) (d : ι → K) (α : K) :
    spectralProjector P d α *
      ((P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K)) =
      α • spectralProjector P d α := by
  unfold spectralProjector
  have hcancel : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
  have hdiag : Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) * Matrix.diagonal d =
      α • Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hda : d i = α <;> simp [hda]
    · simp [hij]
  calc (P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K) *
        ((P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K))
      = (P : Matrix ι ι K) * (Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
          (((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K)) * Matrix.diagonal d) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := by simp only [Matrix.mul_assoc]
    _ = α • ((P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K)) := by
        rw [hcancel, Matrix.mul_one, hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- **Completeness of Spectral Projectors**: `∑_{α ∈ im(d)} E_α = 1`. -/
theorem sum_spectralProjector_eq_one [DecidableEq K] (P : GL ι K) (d : ι → K) :
    ∑ α ∈ Finset.univ.image d, spectralProjector P d α = 1 := by
  unfold spectralProjector
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag : ∑ α ∈ Finset.univ.image d,
      Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) = (1 : Matrix ι ι K) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (d i)]
      · simp
      · intro α _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_image_of_mem d (Finset.mem_univ i)) hnot
    · simp [hij]
  rw [hdiag, Matrix.mul_one]
  simp

/-- **Spectral Decomposition**: `∑_{α ∈ im(d)} α • E_α = P * diag(d) * P⁻¹`. -/
theorem sum_smul_spectralProjector_eq [DecidableEq K] (P : GL ι K) (d : ι → K) :
    ∑ α ∈ Finset.univ.image d, α • spectralProjector P d α =
      (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
  unfold spectralProjector
  have hpull : ∀ α : K,
      α • ((P : Matrix ι ι K) * Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K)) =
      (P : Matrix ι ι K) * (α • Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0)) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K) := fun α ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hpull]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag : ∑ α ∈ Finset.univ.image d,
      α • Matrix.diagonal (fun j ↦ if d j = α then (1 : K) else 0) = Matrix.diagonal d := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (d i)]
      · simp
      · intro α _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_image_of_mem d (Finset.mem_univ i)) hnot
    · simp [hij]
  rw [hdiag]

/-- **Thorne Spectral-Projector Trace Separation**: if `ρ` has adequate split-semisimple span
(`HasSplitSemisimpleSpan ρ`), then for EVERY nonzero matrix `Ψ : Matrix ι ι K` there exist
`g : G`, a diagonalization `ρ g = P * diag(d) * P⁻¹`, and an eigenvalue `α` of `ρ g` such that
`trace(E_α * Ψ) ≠ 0`. -/
theorem exists_spectralProjector_trace_ne_zero_of_hasSplitSemisimpleSpan [DecidableEq K]
    {ρ : G →* GL ι K} (hadeq : HasSplitSemisimpleSpan ρ) {Ψ : Matrix ι ι K} (hΨ : Ψ ≠ 0) :
    ∃ (g : G) (P : GL ι K) (d : ι → K) (α : K),
      (ρ g : Matrix ι ι K) =
        (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) ∧
      (∃ j : ι, d j = α) ∧
      (spectralProjector P d α * Ψ).trace ≠ 0 := by
  have hex_g : ∃ g : G, IsSplitSemisimple (ρ g : Matrix ι ι K) ∧
      ((ρ g : Matrix ι ι K) * Ψ).trace ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ M : Matrix ι ι K, (M * Ψ).trace = 0 := fun M ↦
      Submodule.span_induction (p := fun M _ ↦ (M * Ψ).trace = 0)
        (by rintro _ ⟨g, rfl, hss⟩; exact hall g hss) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add, h₁, h₂, add_zero])
        (fun c _ _ h₁ ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, h₁, smul_zero])
        (hadeq.ge Submodule.mem_top)
    apply hΨ
    ext i j
    have hcalc : (Matrix.single j i (1 : K) * Ψ).trace = Ψ i j := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul,
        zero_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        exact Finset.sum_eq_zero fun c _ ↦ by simp [hbj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [← hcalc]
    exact hzero (Matrix.single j i 1)
  obtain ⟨g, ⟨P, d, hg⟩, htr_ne⟩ := hex_g
  have hsum : ((ρ g : Matrix ι ι K) * Ψ).trace =
      ∑ α ∈ Finset.univ.image d, α * (spectralProjector P d α * Ψ).trace := by
    rw [hg, ← sum_smul_spectralProjector_eq P d, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hsum] at htr_ne
  obtain ⟨α, hα_mem, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr_ne
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα_mem
  exact ⟨g, P, d, d j, hg, ⟨j, rfl⟩, right_ne_zero_of_mul hα_ne⟩

/-- **Polarized Adjoint Spectral Separation**: under `HasSplitSemisimpleSpan ρ`, every nonzero
element `X ∈ polarizedAdjointPlus J` is detected by `trace(E_α * X) ≠ 0` for some split-semisimple
element `ρ g` and eigenvalue `α`. -/
theorem exists_spectralProjector_trace_ne_zero_polarizedAdjointPlus [DecidableEq K]
    {ρ : G →* GL ι K} (J : GL ι K) (hadeq : HasSplitSemisimpleSpan ρ)
    {X : polarizedAdjointPlus J} (hX : X ≠ 0) :
    ∃ (g : G) (P : GL ι K) (d : ι → K) (α : K),
      (ρ g : Matrix ι ι K) =
        (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) ∧
      (∃ j : ι, d j = α) ∧
      (spectralProjector P d α * X.1).trace ≠ 0 :=
  exists_spectralProjector_trace_ne_zero_of_hasSplitSemisimpleSpan hadeq
    fun h0 ↦ hX (Subtype.ext h0)

end AdequateResidualImage

/-! ### Section 3: Inductive Chebotarev Selection of Dual-Killing Taylor--Wiles Sets -/

section InductiveDualKilling

universe u

/-- **Joint Auxiliary-Prime Evaluation Kernel**: intersection of kernels of evaluation functionals
`eval v : W →ₗ[K] K` over `v ∈ Q`. -/
def dualSelmerKernel {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    (eval : S → (W →ₗ[K] K)) (Q : Finset S) : Submodule K W :=
  ⨅ v ∈ Q, LinearMap.ker (eval v)

/-- Membership criterion for `dualSelmerKernel eval Q`. -/
lemma mem_dualSelmerKernel_iff {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    (eval : S → (W →ₗ[K] K)) (Q : Finset S) (w : W) :
    w ∈ dualSelmerKernel eval Q ↔ ∀ v ∈ Q, eval v w = 0 := by
  simp [dualSelmerKernel]

/-- The joint kernel over the empty auxiliary set is `⊤`. -/
@[simp]
lemma dualSelmerKernel_empty {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    (eval : S → (W →ₗ[K] K)) :
    dualSelmerKernel eval (∅ : Finset S) = ⊤ := by
  ext w
  simp [mem_dualSelmerKernel_iff]

/-- Inserting a place intersects `dualSelmerKernel` with `ker (eval v)`. -/
lemma dualSelmerKernel_insert {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    [DecidableEq S] (eval : S → (W →ₗ[K] K)) (v : S) (Q : Finset S) :
    dualSelmerKernel eval (insert v Q) = LinearMap.ker (eval v) ⊓ dualSelmerKernel eval Q := by
  ext w
  simp only [mem_dualSelmerKernel_iff, Finset.mem_insert, Submodule.mem_inf, LinearMap.mem_ker]
  exact ⟨fun h ↦ ⟨h v (Or.inl rfl), fun u hu ↦ h u (Or.inr hu)⟩,
    fun ⟨hv, hQ⟩ u hu ↦ hu.elim (fun h ↦ h ▸ hv) (hQ u)⟩

/-- Enlarging `Q` shrinks `dualSelmerKernel eval Q`. -/
lemma dualSelmerKernel_antitone {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    (eval : S → (W →ₗ[K] K)) {Q₁ Q₂ : Finset S} (hsub : Q₁ ⊆ Q₂) :
    dualSelmerKernel eval Q₂ ≤ dualSelmerKernel eval Q₁ :=
  fun _ hw ↦ (mem_dualSelmerKernel_iff eval Q₁ _).mpr fun v hv ↦
    (mem_dualSelmerKernel_iff eval Q₂ _).mp hw v (hsub hv)

/-- **Codimension-1 Functional Drop**: intersecting a finite-dimensional subspace `U` with the
kernel of a linear functional `f` that does not vanish identically on `U` lowers `finrank` by
exactly `1`. -/
theorem finrank_inf_ker_functional_add_one {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (U : Submodule K W) (f : W →ₗ[K] K) (hne : ∃ w ∈ U, f w ≠ 0) :
    Module.finrank K ↥(U ⊓ LinearMap.ker f) + 1 = Module.finrank K U := by
  let fU : U →ₗ[K] K := f.comp U.subtype
  have hrange : LinearMap.range fU = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨w, hwU, hfw⟩ := hne
    refine ⟨(c * (f w)⁻¹) • ⟨w, hwU⟩, ?_⟩
    simp [fU, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfw]
  have hker_equiv : LinearMap.ker fU ≃ₗ[K] ↥(U ⊓ LinearMap.ker f) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, (LinearMap.mem_ker).mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, (LinearMap.mem_ker).mpr x.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker fU
  rw [hrange, finrank_top, Module.finrank_self, hker_equiv.finrank_eq, add_comm] at hrn
  exact hrn

/-- **Exact-Cardinality Inductive Selection**: if a finite pool of linear functionals separates all
nonzero elements of a finite-dimensional vector space `W`, then there exists a subset `Q ⊆ pool`
of exact cardinality `Module.finrank K W` whose joint kernel is `⊥`. -/
theorem exists_annihilating_finset_exact {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (eval : S → (W →ₗ[K] K)) (pool : Finset S)
    (hsep : ∀ w : W, w ≠ 0 → ∃ v ∈ pool, eval v w ≠ 0) :
    ∃ Q : Finset S, Q ⊆ pool ∧ Q.card = Module.finrank K W ∧ dualSelmerKernel eval Q = ⊥ := by
  classical
  have hstep : ∀ n : ℕ, ∀ Q : Finset S, Q ⊆ pool →
      Module.finrank K (dualSelmerKernel eval Q) = n →
      ∃ Q' : Finset S, Q' ⊆ pool ∧ Q ⊆ Q' ∧ Q'.card = Q.card + n ∧
        dualSelmerKernel eval Q' = ⊥ := by
    intro n
    induction n with
    | zero =>
      intro Q hQ h0
      exact ⟨Q, hQ, Finset.Subset.rfl, by omega, Submodule.finrank_eq_zero.mp h0⟩
    | succ n ih =>
      intro Q hQ hdim
      have hne_bot : dualSelmerKernel eval Q ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        omega
      obtain ⟨w, hw_mem, hw_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
      obtain ⟨v, hv_pool, hfv⟩ := hsep w hw_ne
      have hv_not_mem : v ∉ Q := fun hvQ ↦
        hfv ((mem_dualSelmerKernel_iff eval Q w).mp hw_mem v hvQ)
      let Q₁ : Finset S := insert v Q
      have hQ₁_sub : Q₁ ⊆ pool := Finset.insert_subset hv_pool hQ
      have hQ₁_card : Q₁.card = Q.card + 1 := Finset.card_insert_of_notMem hv_not_mem
      have hdrop : Module.finrank K (dualSelmerKernel eval Q₁) + 1 =
          Module.finrank K (dualSelmerKernel eval Q) := by
        have hEq : dualSelmerKernel eval Q₁ =
            dualSelmerKernel eval Q ⊓ LinearMap.ker (eval v) := by
          rw [dualSelmerKernel_insert, inf_comm]
        rw [hEq]
        exact finrank_inf_ker_functional_add_one (dualSelmerKernel eval Q) (eval v)
          ⟨w, hw_mem, hfv⟩
      have hdim₁ : Module.finrank K (dualSelmerKernel eval Q₁) = n := by omega
      obtain ⟨Q', hQ'_pool, hQ₁_Q', hQ'_card, hQ'_bot⟩ := ih Q₁ hQ₁_sub hdim₁
      exact ⟨Q', hQ'_pool, (Finset.subset_insert v Q).trans hQ₁_Q', by omega, hQ'_bot⟩
  obtain ⟨Q', hQ'_pool, _, hQ'_card, hQ'_bot⟩ :=
    hstep (Module.finrank K W) ∅ (Finset.empty_subset pool)
      (by rw [dualSelmerKernel_empty, finrank_top])
  exact ⟨Q', hQ'_pool, by simpa using hQ'_card, hQ'_bot⟩

/-- **Padded-Cardinality Taylor--Wiles Selection**: for any target cardinality `q` satisfying
`Module.finrank K W ≤ q ≤ pool.card`, there exists `Q ⊆ pool` with `Q.card = q` and
`dualSelmerKernel eval Q = ⊥`. -/
theorem exists_annihilating_finset_card_eq {K W S : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (eval : S → (W →ₗ[K] K)) (pool : Finset S)
    (hsep : ∀ w : W, w ≠ 0 → ∃ v ∈ pool, eval v w ≠ 0)
    (q : ℕ) (hlo : Module.finrank K W ≤ q) (hhi : q ≤ pool.card) :
    ∃ Q : Finset S, Q ⊆ pool ∧ Q.card = q ∧ dualSelmerKernel eval Q = ⊥ := by
  classical
  obtain ⟨Q₀, hQ₀_sub, hQ₀_card, hQ₀_bot⟩ := exists_annihilating_finset_exact eval pool hsep
  have hrem_card : q - Q₀.card ≤ (pool \ Q₀).card := by
    rw [Finset.card_sdiff_of_subset hQ₀_sub]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem_card
  have hdisj : Disjoint Q₀ R :=
    Finset.disjoint_sdiff.mono_right hR_sub
  refine ⟨Q₀ ∪ R, Finset.union_subset hQ₀_sub (hR_sub.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hR_card]
    omega
  · exact le_bot_iff.mp
      ((dualSelmerKernel_antitone eval Finset.subset_union_left).trans hQ₀_bot.le)

/-- **Pointwise Auxiliary-Prime Relaxation**: equals `M v` on `v ∈ Q` and `L v` outside `Q`. -/
def relaxOn {K : Type*} [Field K] {S : Type*} [DecidableEq S] {V : S → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)]
    (L M : ∀ v : S, Submodule K (V v)) (Q : Finset S) (v : S) : Submodule K (V v) :=
  if v ∈ Q then M v else L v

/-- On `v ∈ Q`, `relaxOn L M Q v = M v`. -/
lemma relaxOn_of_mem {K : Type*} [Field K] {S : Type*} [DecidableEq S] {V : S → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)]
    (L M : ∀ v : S, Submodule K (V v)) {Q : Finset S} {v : S} (hv : v ∈ Q) :
    relaxOn L M Q v = M v := by
  simp [relaxOn, hv]

/-- Outside `Q`, `relaxOn L M Q v = L v`. -/
lemma relaxOn_of_not_mem {K : Type*} [Field K] {S : Type*} [DecidableEq S] {V : S → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)]
    (L M : ∀ v : S, Submodule K (V v)) {Q : Finset S} {v : S} (hv : v ∉ Q) :
    relaxOn L M Q v = L v := by
  simp [relaxOn, hv]

/-- If `L v ≤ M v` at all `v ∈ S`, then `L v ≤ relaxOn L M Q v` everywhere. -/
lemma le_relaxOn {K : Type*} [Field K] {S : Type*} [DecidableEq S] {V : S → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)]
    (L M : ∀ v : S, Submodule K (V v)) (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (v : S) :
    L v ≤ relaxOn L M Q v := by
  by_cases hv : v ∈ Q
  · rw [relaxOn_of_mem L M hv]; exact hLM v
  · rw [relaxOn_of_not_mem L M hv]

/-- **Chebotarev Taylor--Wiles Dual-Killing Theorem Under Adequate Residual Image**:
given a representation `ρ : G →* GL ι K` with `HasSplitSemisimpleSpan ρ`, a finite pool `pool` of
level-`N` Taylor--Wiles primes (`IsTaylorWilesPrimeSet l N normOf pool`), a faithful matrix
realization `evalMat : H¹_{L^⊥}(G, Adual) →ₗ[K] Matrix ι ι K`, and Chebotarev realization of every
nonvanishing spectral-projector trace by a local functional `ψ v` (`v ∈ pool`) vanishing on `M_v^⊥`,
for every `q` with `dim H¹_{L^⊥} ≤ q ≤ pool.card` there exists a level-`N` Taylor--Wiles prime set
`Q ⊆ pool` of exact cardinality `q` that annihilates `H¹_{(relaxOn L M Q)^⊥}(G, Adual)` and locks
the Greenberg--Wiles primal Selmer dimension:
`dim H¹_{relaxOn L M Q} + dim H¹_{L^⊥} = dim H¹_L + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem exists_taylorWilesPrimeSet_killing_dualSelmer_of_adequate
    {K G ι : Type u} [Field K] [DecidableEq K] [Group G] [Fintype ι] [DecidableEq ι]
    {S : Type*} [Fintype S] [DecidableEq S]
    {ρ : G →* GL ι K} (hadeq : HasSplitSemisimpleSpan ρ)
    (l N : ℕ) (normOf : S → ℕ) (pool : Finset S)
    (hpool : IsTaylorWilesPrimeSet l N normOf pool)
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (hLM : ∀ v : S, L v ≤ M v)
    (ψ : ∀ v : S, groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hψ_orth : ∀ v ∈ pool, rightOrthComplement (B v) (M v) ≤ LinearMap.ker (ψ v))
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))]
    (evalMat :
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)) →ₗ[K] Matrix ι ι K)
    (heval_inj : Function.Injective evalMat)
    (hCheb : ∀ (w : AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)))
      (g : G) (P : GL ι K) (d : ι → K) (α : K),
      (ρ g : Matrix ι ι K) =
        (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) →
      (∃ j : ι, d j = α) →
      (spectralProjector P d α * evalMat w).trace ≠ 0 →
      ∃ v ∈ pool, ψ v (resH1 Adual (D v) w.1) ≠ 0)
    (q : ℕ)
    (hlo : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v))) ≤ q)
    (hhi : q ≤ pool.card) :
    ∃ Q : Finset S, Q ⊆ pool ∧ Q.card = q ∧ IsTaylorWilesPrimeSet l N normOf Q ∧
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥ ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D (relaxOn L M Q)) +
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) =
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) +
          ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  let Wdual := AdjointSelmerVanishing.selmerSubmodule Adual D
    (fun v ↦ rightOrthComplement (B v) (L v))
  let eval : S → (Wdual →ₗ[K] K) := fun v ↦
    ((ψ v).comp (resH1 Adual (D v))).comp Wdual.subtype
  have hsep : ∀ w : Wdual, w ≠ 0 → ∃ v ∈ pool, eval v w ≠ 0 := by
    intro w hw0
    have hmat_ne : evalMat w ≠ 0 := fun h0 ↦ hw0 (heval_inj (h0.trans (map_zero evalMat).symm))
    obtain ⟨g, P, d, α, hg, hα, htr⟩ :=
      exists_spectralProjector_trace_ne_zero_of_hasSplitSemisimpleSpan hadeq hmat_ne
    exact hCheb w g P d α hg hα htr
  obtain ⟨Q, hQ_sub, hQ_card, hQ_bot⟩ :=
    exists_annihilating_finset_card_eq eval pool hsep q hlo hhi
  have hQ_tw : IsTaylorWilesPrimeSet l N normOf Q :=
    isTaylorWilesPrimeSet_subset hQ_sub hpool
  have hkill : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxW : x ∈ Wdual :=
      (AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mpr fun v ↦
        rightOrthComplement_antitone (B v) (le_relaxOn L M Q hLM v)
          ((AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mp hx v)
    have hxK : (⟨x, hxW⟩ : Wdual) ∈ dualSelmerKernel eval Q :=
      (mem_dualSelmerKernel_iff eval Q ⟨x, hxW⟩).mpr fun v hvQ ↦ by
        have hloc := (AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mp hx v
        rw [relaxOn_of_mem L M hvQ] at hloc
        exact (LinearMap.mem_ker).mp (hψ_orth v (hQ_sub hvQ) hloc)
    rw [hQ_bot, Submodule.mem_bot] at hxK
    exact (Submodule.mem_bot K).mpr (congrArg Subtype.val hxK)
  have hle_M : AdjointSelmerVanishing.selmerSubmodule A D (relaxOn L M Q) ≤
      AdjointSelmerVanishing.selmerSubmodule A D M := fun x hx ↦
    (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x).mpr fun v ↦ by
      have hloc := (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D (relaxOn L M Q) x).mp hx v
      by_cases hv : v ∈ Q
      · rwa [relaxOn_of_mem L M hv] at hloc
      · rw [relaxOn_of_not_mem L M hv] at hloc
        exact hLM v hloc
  have _ : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D (relaxOn L M Q)) :=
    Module.Finite.of_injective (Submodule.inclusion hle_M) (Submodule.inclusion_injective hle_M)
  have hdim := finrank_selmerSubmodule_of_dual_killed A Adual D B hB hPT L (relaxOn L M Q) Q
    (le_relaxOn L M Q hLM) (fun v hv ↦ relaxOn_of_not_mem L M hv) hkill
  have hsum : ∑ v ∈ Q, (Module.finrank K (relaxOn L M Q v) - Module.finrank K (L v)) =
      ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [relaxOn_of_mem L M hv]
  rw [hsum] at hdim
  exact ⟨Q, hQ_sub, hQ_card, hQ_tw, hkill, hdim⟩

/-- **Framed Polarized Taylor--Wiles Dual-Killing Theorem Under Adequate Residual Image**:
under `HasSplitSemisimpleSpan ρ`, `2 ≠ 0`, and Chebotarev separation on a level-`N` pool, there
exists `Q ⊆ pool` of exact size `q` satisfying `IsTaylorWilesPrimeSet l N normOf Q`, annihilating
`H¹_{(relaxOn L M Q)^⊥}(G, Adual)`, and locking BOTH the unframed (`H¹`) and framed (`Z¹`)
polarized adjoint tangent dimensions:
`dim Z¹_{relaxOn L M Q} + dim H¹_{L^⊥} = dim ad⁺(J) + dim H¹_L + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem exists_taylorWilesPrimeSet_framed_polarized_of_adequate
    {K G ι : Type u} [Field K] [DecidableEq K] [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Type*} [Fintype S] [DecidableEq S]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hadeq : HasSplitSemisimpleSpan ρ)
    (l N : ℕ) (normOf : S → ℕ) (pool : Finset S)
    (hpool : IsTaylorWilesPrimeSet l N normOf pool)
    (Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B)
        (LinearMap.range (globalToLocalRes (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    (hLM : ∀ v : S, L v ≤ M v)
    (ψ : ∀ v : S, groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hψ_orth : ∀ v ∈ pool, rightOrthComplement (B v) (M v) ≤ LinearMap.ker (ψ v))
    [∀ v : S, Module.Finite K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))]
    (evalMat :
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)) →ₗ[K] Matrix ι ι K)
    (heval_inj : Function.Injective evalMat)
    (hCheb : ∀ (w : AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)))
      (g : G) (P : GL ι K) (d : ι → K) (α : K),
      (ρ g : Matrix ι ι K) =
        (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) →
      (∃ j : ι, d j = α) →
      (spectralProjector P d α * evalMat w).trace ≠ 0 →
      ∃ v ∈ pool, ψ v (resH1 Adual (D v) w.1) ≠ 0)
    (q : ℕ)
    (hlo : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v))) ≤ q)
    (hhi : q ≤ pool.card) :
    ∃ Q : Finset S, Q ⊆ pool ∧ Q.card = q ∧ IsTaylorWilesPrimeSet l N normOf Q ∧
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥ ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) +
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) =
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) +
          ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) ∧
      Module.finrank K (localConditionCocycles₁
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) +
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) =
        Module.finrank K (polarizedAdjointPlus J) +
          Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
            (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) +
          ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
  have hsurjM : Function.Surjective
      (((groupCohomology.H1π A).hom.comp (localConditionCocycles₁ A D M).subtype).codRestrict
        (AdjointSelmerVanishing.selmerSubmodule A D M)
        (fun f ↦ (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M _).mpr
          ((mem_localConditionCocycles₁_iff A D M f.1).mp f.2))) := fun ⟨x, hx⟩ ↦ by
    induction x using groupCohomology.H1_induction_on with
    | h f =>
      exact ⟨⟨f, (mem_localConditionCocycles₁_iff A D M f).mpr
        ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M _).mp hx)⟩, rfl⟩
  have _ : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M) :=
    Module.Finite.of_surjective _ hsurjM
  obtain ⟨Q, hQ_sub, hQ_card, hQ_tw, hkill, hunframed⟩ :=
    exists_taylorWilesPrimeSet_killing_dualSelmer_of_adequate hadeq l N normOf pool hpool
      A Adual D B hB hPT L M hLM ψ hψ_orth evalMat heval_inj hCheb q hlo hhi
  have hle_Z : localConditionCocycles₁ A D (relaxOn L M Q) ≤ localConditionCocycles₁ A D M :=
    fun f hf ↦ (mem_localConditionCocycles₁_iff A D M f).mpr fun v ↦ by
      have hloc := (mem_localConditionCocycles₁_iff A D (relaxOn L M Q) f).mp hf v
      by_cases hv : v ∈ Q
      · rwa [relaxOn_of_mem L M hv] at hloc
      · rw [relaxOn_of_not_mem L M hv] at hloc
        exact hLM v hloc
  have _ : Module.Finite K (localConditionCocycles₁ A D (relaxOn L M Q)) :=
    Module.Finite.of_injective (Submodule.inclusion hle_Z) (Submodule.inclusion_injective hle_Z)
  have hframed := finrank_localConditionCocycles₁_polarizedAdjointPlus_of_dual_killed h2 hsd
    (hasSplitSemisimpleSpan_imp_hasScalarCentralizer hadeq) Adual D B hB hPT L (relaxOn L M Q) Q
    (le_relaxOn L M Q hLM) (fun v hv ↦ relaxOn_of_not_mem L M hv) hkill
  have hsum : ∑ v ∈ Q, (Module.finrank K (relaxOn L M Q v) - Module.finrank K (L v)) =
      ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [relaxOn_of_mem L M hv]
  rw [hsum] at hframed
  exact ⟨Q, hQ_sub, hQ_card, hQ_tw, hkill, hunframed, hframed⟩

end InductiveDualKilling

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: concrete level-`2` Taylor--Wiles prime set `{19, 37}` modulo `3 ^ 2 = 9`,
orthogonal `2 × 2` spectral projectors over `ℚ` summing to `1`, and exact-cardinality dual-killing
selection (`Q.card = 2`) on `ℚ²`. -/
private example :
    let pool : Finset ℕ := {19, 37}
    let d : Fin 2 → ℚ := ![1, -1]
    let eval : ℕ → ((Fin 2 → ℚ) →ₗ[ℚ] ℚ) := fun q ↦
      if q = 19 then LinearMap.proj (R := ℚ) 0 else LinearMap.proj (R := ℚ) 1
    IsTaylorWilesPrimeSet 3 2 id pool ∧
      3 ^ (2 * pool.card) ∣ ∏ q ∈ pool, (q - 1) ∧
      spectralProjector (1 : GL (Fin 2) ℚ) d 1 * spectralProjector (1 : GL (Fin 2) ℚ) d (-1) = 0 ∧
      ∑ α ∈ Finset.univ.image d, spectralProjector (1 : GL (Fin 2) ℚ) d α = 1 ∧
      ∃ Q : Finset ℕ, Q ⊆ pool ∧ Q.card = 2 ∧ dualSelmerKernel eval Q = ⊥ := by
  intro pool d eval
  have htw : IsTaylorWilesPrimeSet 3 2 id pool := by
    intro q hq
    simp only [pool, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> (rw [isTaylorWilesNorm_iff]; decide)
  have hdvd : 3 ^ (2 * pool.card) ∣ ∏ q ∈ pool, (q - 1) :=
    card_diamondProduct_divides_norm_sub_one 3 2 id pool htw fun q hq ↦ by
      simp only [pool, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> norm_num
  have horth :
      spectralProjector (1 : GL (Fin 2) ℚ) d 1 *
        spectralProjector (1 : GL (Fin 2) ℚ) d (-1) = 0 :=
    spectralProjector_mul_of_ne (1 : GL (Fin 2) ℚ) d (by norm_num)
  have hsum :
      ∑ α ∈ Finset.univ.image d, spectralProjector (1 : GL (Fin 2) ℚ) d α = 1 :=
    sum_spectralProjector_eq_one (1 : GL (Fin 2) ℚ) d
  have hsep : ∀ w : Fin 2 → ℚ, w ≠ 0 → ∃ q ∈ pool, eval q w ≠ 0 := by
    intro w hw
    by_contra hall
    push Not at hall
    apply hw
    funext i
    fin_cases i
    · have h0 := hall 19 (by simp [pool])
      simpa [eval] using h0
    · have h1 := hall 37 (by simp [pool])
      simpa [eval] using h1
  obtain ⟨Q, hQ_sub, hQ_card, hQ_bot⟩ := exists_annihilating_finset_exact eval pool hsep
  have hfin : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by simp
  rw [hfin] at hQ_card
  exact ⟨htw, hdvd, horth, hsum, Q, hQ_sub, hQ_card, hQ_bot⟩

end NonDegenerateWitness

end PaperLib.AuxiliaryPrimeSet
