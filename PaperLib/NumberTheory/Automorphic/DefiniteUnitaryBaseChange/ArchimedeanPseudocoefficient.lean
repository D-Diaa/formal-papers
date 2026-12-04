/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanBorelWeight
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DiscreteSeriesTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedLocalCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryHeckeAlgebra

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Pseudocoefficients, Twisted Lefschetz Functions, and Endoscopic Transfer

Canonical algebraic-spectral theory of archimedean pseudocoefficients, twisted Lefschetz
functions, and compact definite unitary matrix-coefficient transfer for regular $C$-algebraic
weights under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Compact $\mathrm{U}(n)$ matrix-coefficient pseudocoefficients, infinitesimal-character
   selection, central-character extraction, packet projections, and Schur uniqueness.
2. Twisted Lefschetz / Clozel–Delorme pseudocoefficients on $\mathrm{GL}_n(\mathbb{C}) \rtimes
   \langle\theta\rangle$, cohomological $L$-packets $\Pi_{\mathrm{coh}}(a, \tau)$, vanishing on
   non-conjugate-self-dual / non-cohomological spectra, and Kottwitz-sign duality.
3. Elliptic endoscopic transfer ($\mathrm{U}(n_1) \times \mathrm{U}(n_2) \hookrightarrow
   \mathrm{U}(n)$) with Adams–Johnson parity signs, exact spectral-geometric matching, singular
   and weight-separated vanishing, and global product factorization across $V_\infty(E^+)$.
4. Definite automorphic weight-$a$ isolation, strict positivity / non-vanishing on positive-
   definite finite test functions, and unramified finite Hecke compatibility at $v \notin S_0$.
5. Low-rank realizations ($n = 1, 2, 3$) and five unconditional sharpness counterexamples.

## References
* L. Clozel and P. Delorme, Invent. Math. **77** (1984), 427–453; Ann. Sci. ÉNS **23** (1990),
  193–228.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Ch. `[L.IV.A]`, pp. 429–470, in
  *On the Stabilization of the Trace Formula*, Vol. 1, International Press (2011).
* D. Shelstad, Math. Ann. **259** (1982), 385–430; D. A. Vogan and G. J. Zuckerman, Compos. Math.
  **53** (1984), 51–90; J. Arthur and L. Clozel, Ann. of Math. Stud. **120** (1989), Ch. 1 §6.
-/

public noncomputable section

open Complex MeasureTheory NumberField
open scoped BigOperators ComplexConjugate Matrix TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma continuous_finset_sum_apc {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma units_int_eq_one_or_neg_one_apc (u : ℤˣ) : u = 1 ∨ u = -1 := by
  rcases Int.isUnit_iff.mp u.isUnit with h | h
  · exact Or.inl (Units.ext (by simp [h]))
  · exact Or.inr (Units.ext (by simp [h]))
private lemma units_int_sq_apc (u : ℤˣ) : u * u = 1 := by
  rcases units_int_eq_one_or_neg_one_apc u with rfl | rfl <;> exact Units.ext (by norm_num)
private lemma kottwitzRescale_eq_mul_apc {R : Type*} [CommRing R] (e : ℤˣ) (c : R) :
    kottwitzRescale e c = ((e : ℤ) : R) * c := by
  rcases units_int_eq_one_or_neg_one_apc e with rfl | rfl <;> simp
private lemma star_char_mul_star_denom_apc {n : ℕ} (d : TauCeti.DominantWeight n) (φ : Fin n → ℝ) :
    star (compactWeylCharacter d φ) * star (compactWeylNumerator (compactWeylShift n) φ) =
      star (compactWeylNumerator (fun k ↦ d.1 k + compactWeylShift n k) φ) := by
  rw [← star_mul', compactWeylCharacter_mul_denom]
private lemma compactWeylNumerator_eq_sum_fourier_apc {n : ℕ} (μ : Fin n → ℤ) (φ : Fin n → ℝ) :
    compactWeylNumerator μ φ =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * torusFourierChar (μ ∘ σ) φ := by
  rw [compactWeylNumerator_eq_det, Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Matrix.of_apply, torusFourierChar_eq_prod]; rfl
private lemma torusFourierChar_sub_mul_split_apc {n : ℕ} (α β μ₁ μ₂ : Fin n → ℤ)
    (θ₁ θ₂ : Fin n → ℝ) :
    (star (torusFourierChar α (θ₁ - θ₂)) * torusFourierChar β (θ₁ - θ₂)) *
        (torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) =
      torusFourierChar ((β - α) + μ₁) θ₁ * torusFourierChar (μ₂ - (β - α)) θ₂ := by
  rw [star_torusFourierChar, ← torusFourierChar_add, torusFourierChar_eq_prod,
    torusFourierChar_eq_prod, torusFourierChar_eq_prod, torusFourierChar_eq_prod,
    torusFourierChar_eq_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; push_cast; ring
private lemma star_weylNum_mul_weylNum_expand_apc {n : ℕ} (μ₁ μ₂ : Fin n → ℤ) (φ : Fin n → ℝ) :
    star (compactWeylNumerator μ₁ φ) * compactWeylNumerator μ₂ φ =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℂ) *
          torusFourierChar (μ₂ ∘ p.2 - μ₁ ∘ p.1) φ := by
  rw [compactWeylNumerator_eq_sum_fourier_apc μ₁, compactWeylNumerator_eq_sum_fourier_apc μ₂,
    star_sum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [star_mul', star_intCast, star_torusFourierChar, Units.val_mul, Int.cast_mul,
    show ((Equiv.Perm.sign σ : ℤ) : ℂ) * torusFourierChar (-(μ₁ ∘ σ)) φ *
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * torusFourierChar (μ₂ ∘ τ) φ) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
      (torusFourierChar (μ₂ ∘ τ) φ * torusFourierChar (-(μ₁ ∘ σ)) φ) by ring,
    ← torusFourierChar_add, sub_eq_add_neg]
private lemma strictAnti_sub_shift_antitone_apc {n : ℕ} {μ : Fin n → ℤ} (hμ : StrictAnti μ) :
    Antitone (fun k : Fin n ↦ μ k - compactWeylShift n k) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hind : ∀ d : ℕ, ∀ (a b : Fin n), b.1 = a.1 + d → μ b + (d : ℤ) ≤ μ a := by
      intro d; induction d with
      | zero => intro a b h; rw [Fin.ext h]; simp
      | succ d ih =>
        intro a b h; let c : Fin n := ⟨a.1 + d, by omega⟩
        have := ih a c rfl; have := hμ (show c < b by simp [Fin.lt_def, c]; omega); omega
    have := hind (j.1 - i.1) i j (by have : i.1 < j.1 := hlt; omega)
    have : ((j.1 - i.1 : ℕ) : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) := by have : i.1 ≤ j.1 := hlt.le; omega
    have hi := compactWeylShift_rev n (Fin.rev i); rw [Fin.rev_rev, Fin.val_rev] at hi
    have hj := compactWeylShift_rev n (Fin.rev j); rw [Fin.rev_rev, Fin.val_rev] at hj
    have := i.2; have := j.2; dsimp only; omega
private lemma kottwitzSignDefinite_mul_ratio_apc (n₁ n₂ : ℕ) :
    kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂ * endoscopicDefiniteSignRatio n₁ n₂ =
      kottwitzSignDefinite (n₁ + n₂) := by
  rw [kottwitzSignDefinite_eq, kottwitzSignDefinite_eq, kottwitzSignDefinite_eq,
    endoscopicDefiniteSignRatio_eq_neg_one_pow]
  have hq : ∀ m : ℕ, quasiSplitUnitaryHalfDim m = m ^ 2 / 4 := fun m ↦ by
    have h := quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four m 0
    rw [add_zero, unitarySymSpaceHalfDim_zero_right, Nat.sub_zero, Nat.dist_zero_right] at h
    exact h
  have hle := quasiSplitUnitaryHalfDim_add_ge n₁ n₂
  rw [hq n₁, hq n₂, hq (n₁ + n₂)] at hle ⊢; rw [← pow_add, ← pow_add]; congr 1; omega
private lemma exists_separated_endoscopic_pair_apc {n₁ n₂ : ℕ}
    (hpos : 0 < n₁ + n₂) (d : TauCeti.DominantWeight (n₁ + n₂)) :
    ∃ (d₁' : TauCeti.DominantWeight n₁) (d₂' : TauCeti.DominantWeight n₂),
      ∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
        ¬ (d₁' = endoscopicWeightLeft d u hu ∧ d₂' = endoscopicWeightRight d u hu) := by
  let M : ℤ := d.1 ⟨0, hpos⟩ + (n₁ + n₂ : ℤ) + 1
  by_cases hn1 : 0 < n₁
  · refine ⟨⟨fun _ ↦ M, antitone_const⟩, 0, fun u hu ⟨hL, _⟩ ↦ ?_⟩
    have h0 := congrFun (endoscopicWeight_shifted_append d u hu) (Fin.castAdd n₂ ⟨0, hn1⟩)
    simp only [Fin.append_left, Function.comp_apply] at h0; rw [← hL] at h0
    have := d.antitone (show (⟨0, hpos⟩ : Fin (n₁ + n₂)) ≤ u (Fin.castAdd n₂ ⟨0, hn1⟩) from
      Nat.zero_le _)
    have hρ1 := compactWeylShift_rev n₁ (Fin.rev ⟨0, hn1⟩)
    have hρ2 := compactWeylShift_rev (n₁ + n₂) (Fin.rev (u (Fin.castAdd n₂ ⟨0, hn1⟩)))
    rw [Fin.rev_rev, Fin.val_rev] at hρ1 hρ2
    have := (u (Fin.castAdd n₂ ⟨0, hn1⟩)).2; simp only [M] at h0; omega
  · have hn2 : 0 < n₂ := by omega
    refine ⟨0, ⟨fun _ ↦ M, antitone_const⟩, fun u hu ⟨_, hR⟩ ↦ ?_⟩
    have h0 := congrFun (endoscopicWeight_shifted_append d u hu) (Fin.natAdd n₁ ⟨0, hn2⟩)
    simp only [Fin.append_right, Function.comp_apply] at h0; rw [← hR] at h0
    have := d.antitone (show (⟨0, hpos⟩ : Fin (n₁ + n₂)) ≤ u (Fin.natAdd n₁ ⟨0, hn2⟩) from
      Nat.zero_le _)
    have hρ1 := compactWeylShift_rev n₂ (Fin.rev ⟨0, hn2⟩)
    have hρ2 := compactWeylShift_rev (n₁ + n₂) (Fin.rev (u (Fin.natAdd n₁ ⟨0, hn2⟩)))
    rw [Fin.rev_rev, Fin.val_rev] at hρ1 hρ2
    have := (u (Fin.natAdd n₁ ⟨0, hn2⟩)).2; simp only [M] at h0; omega

/-! ### 1. Cohomological Weight Packets, Infinitesimal-Character Selection & Compact Pseudocoeffs -/

section CompactUnitaryPseudocoefficients

/-- Dominant $\mathrm{U}(n)$-weight extracted from a regular $C$-algebraic weight `a` at $\tau$. -/
@[expose] def dominantWeightOfCAlgebraic {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) : TauCeti.DominantWeight n :=
  ⟨a τ, ((isRegularCAlgebraicWeight_iff a).mp ha).1 τ⟩
@[simp] theorem dominantWeightOfCAlgebraic_apply {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) : (dominantWeightOfCAlgebraic a ha τ).1 k = a τ k := rfl
/-- Complex conjugation on $\tau$ acts as contragredient duality on `dominantWeightOfCAlgebraic`. -/
theorem dominantWeightOfCAlgebraic_conj {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    dominantWeightOfCAlgebraic a ha ((starRingEnd ℂ).comp τ) =
      (dominantWeightOfCAlgebraic a ha τ).dual := by
  have hsym := ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ
  apply Subtype.ext; funext k
  rw [dominantWeightOfCAlgebraic_apply, TauCeti.DominantWeight.dual_apply,
    dominantWeightOfCAlgebraic_apply]
  have hk := hsym (Fin.rev k); rw [Fin.rev_rev] at hk; linarith
/-- Exact bridge from `dominantWeightOfCAlgebraic` to `hcInfChar` and
`harishChandraDoubledParam`. -/
theorem two_mul_hcInfChar_dominantWeightOfCAlgebraic {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) :
    2 * hcInfChar (dominantWeightOfCAlgebraic a ha τ) k =
      (harishChandraDoubledParam a τ k : ℚ) :=
  two_mul_hcInfChar_eq_harishChandraDoubledParam a τ
    (((isRegularCAlgebraicWeight_iff a).mp ha).1 τ) k
/-- Conjugate embeddings yield equal Weyl dimensions and complex-conjugate Weyl characters. -/
theorem weylDimRat_and_char_dominantWeightOfCAlgebraic_conj {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (θ : Fin n → ℝ) :
    weylDimRat (dominantWeightOfCAlgebraic a ha ((starRingEnd ℂ).comp τ)) =
        weylDimRat (dominantWeightOfCAlgebraic a ha τ) ∧
      compactWeylCharacter (dominantWeightOfCAlgebraic a ha ((starRingEnd ℂ).comp τ)) θ =
        star (compactWeylCharacter (dominantWeightOfCAlgebraic a ha τ) θ) := by
  rw [dominantWeightOfCAlgebraic_conj]
  exact ⟨weylDimRat_dual _, compactWeylCharacter_dual _ θ⟩
/-- **Infinitesimal-Character and Character Selection** for dominant weights of $\mathrm{U}(n)$. -/
theorem dominantWeight_eq_iff_hcInfChar_and_char {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n) :
    (d₁ = d₂ ↔ hcInfChar d₁ = hcInfChar d₂) ∧
      (d₁ = d₂ ↔ compactWeylCharacter d₁ = compactWeylCharacter d₂) := by
  refine ⟨⟨fun h ↦ h ▸ rfl, fun h ↦ injective_hcInfChar n h⟩, ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩⟩
  have h1 := weylInner_compactWeylCharacter d₁ d₁
  have h2 := weylInner_compactWeylCharacter d₁ d₂
  rw [← h, h1, ite_eq_left rfl] at h2
  by_contra hne; rw [ite_eq_right hne] at h2; exact one_ne_zero h2
/-- **Regular $C$-Algebraic Weight Selection** via doubled Harish-Chandra parameters and Weyl
characters. -/
theorem cAlgebraicWeight_eq_iff_harishChandraDoubledParam_and_char {E : Type*} [Field E] {n : ℕ}
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} (ha₁ : IsRegularCAlgebraicWeight a₁)
    (ha₂ : IsRegularCAlgebraicWeight a₂) (τ : E →+* ℂ) :
    (a₁ τ = a₂ τ ↔ harishChandraDoubledParam a₁ τ = harishChandraDoubledParam a₂ τ) ∧
      (a₁ τ = a₂ τ ↔
        compactWeylCharacter (dominantWeightOfCAlgebraic a₁ ha₁ τ) =
          compactWeylCharacter (dominantWeightOfCAlgebraic a₂ ha₂ τ)) := by
  have hdom : a₁ τ = a₂ τ ↔
      dominantWeightOfCAlgebraic a₁ ha₁ τ = dominantWeightOfCAlgebraic a₂ ha₂ τ :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  refine ⟨⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ hdom.mpr <| injective_hcInfChar n <| funext fun k ↦
    ?_⟩, hdom.trans (dominantWeight_eq_iff_hcInfChar_and_char _ _).2⟩
  · have hq : (harishChandraDoubledParam a₁ τ k : ℚ) = (harishChandraDoubledParam a₂ τ k : ℚ) := by
      rw [← two_mul_hcInfChar_dominantWeightOfCAlgebraic a₁ ha₁ τ k,
        ← two_mul_hcInfChar_dominantWeightOfCAlgebraic a₂ ha₂ τ k, hdom.mp h]
    exact_mod_cast hq
  · have h2 : 2 * hcInfChar (dominantWeightOfCAlgebraic a₁ ha₁ τ) k =
        2 * hcInfChar (dominantWeightOfCAlgebraic a₂ ha₂ τ) k := by
      rw [two_mul_hcInfChar_dominantWeightOfCAlgebraic,
        two_mul_hcInfChar_dominantWeightOfCAlgebraic, h]
    linarith
/-- Central-character exponent $\omega_d = \sum_{k=0}^{n-1} d_k \in \mathbb{Z}$ on
$Z(\mathrm{U}(n)) \cong S^1$. -/
@[expose] def centralCharExp {n : ℕ} (d : TauCeti.DominantWeight n) : ℤ := ∑ k : Fin n, d.1 k
theorem centralCharExp_dual {n : ℕ} (d : TauCeti.DominantWeight n) :
    centralCharExp d.dual = -centralCharExp d := by
  unfold centralCharExp; simp_rw [TauCeti.DominantWeight.dual_apply, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp (Fin.revPerm (n := n)) d.1)
theorem centralCharExp_shift {n : ℕ} (d : TauCeti.DominantWeight n) (c : ℤ) :
    centralCharExp (d.shift c) = centralCharExp d + (n : ℤ) * c := by
  unfold centralCharExp; simp only [TauCeti.DominantWeight.shift_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem centralCharExp_dominantWeightOfCAlgebraic_conj {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    centralCharExp (dominantWeightOfCAlgebraic a ha ((starRingEnd ℂ).comp τ)) =
      -centralCharExp (dominantWeightOfCAlgebraic a ha τ) := by
  rw [dominantWeightOfCAlgebraic_conj, centralCharExp_dual]
/-- **Central Angle-Shift Law for Weyl Numerators**. -/
theorem compactWeylNumerator_add_const_angle {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) (t : ℝ) :
    compactWeylNumerator μ (fun k ↦ θ k + t) =
      Complex.exp (Complex.I * ((∑ k : Fin n, μ k : ℤ) : ℂ) * (t : ℂ)) *
        compactWeylNumerator μ θ := by
  rw [compactWeylNumerator_eq_det, compactWeylNumerator_eq_det, Matrix.det_apply',
    Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply]; rw [mul_left_comm]; congr 1
  rw [show (∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * ((θ k + t : ℝ) : ℂ))) =
      (∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * (t : ℂ))) *
        (∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ))) from by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring]
  congr 1; rw [← Complex.exp_sum]; congr 1
  rw [show (∑ k : Fin n, Complex.I * (μ (σ k) : ℂ) * (t : ℂ)) =
      Complex.I * ((∑ k : Fin n, μ (σ k) : ℤ) : ℂ) * (t : ℂ) from by
    rw [Int.cast_sum, Finset.mul_sum, Finset.sum_mul], Equiv.sum_comp σ μ]
/-- **Central Character Law for Compact $\mathrm{U}(n)$ Weyl Characters**. -/
theorem compactWeylCharacter_add_const_angle {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) (t : ℝ) :
    compactWeylCharacter d (fun k ↦ θ k + t) =
      Complex.exp (Complex.I * (centralCharExp d : ℂ) * (t : ℂ)) * compactWeylCharacter d θ := by
  have hL : Continuous (fun φ : Fin n → ℝ ↦ compactWeylCharacter d (fun k ↦ φ k + t)) :=
    (continuous_compactWeylCharacter d).comp
      (continuous_pi fun k ↦ (continuous_apply k).add continuous_const)
  have hR : Continuous (fun φ : Fin n → ℝ ↦
      Complex.exp (Complex.I * (centralCharExp d : ℂ) * (t : ℂ)) * compactWeylCharacter d φ) :=
    continuous_const.mul (continuous_compactWeylCharacter d)
  refine ((dense_weylRegularAngles n).closure_eq ▸
    (isClosed_eq hL hR).closure_subset_iff.mpr fun φ hφ ↦ ?_) (Set.mem_univ θ)
  have hden : compactWeylNumerator (compactWeylShift n) (fun k ↦ φ k + t) ≠ 0 := by
    rw [compactWeylNumerator_add_const_angle]; exact mul_ne_zero (Complex.exp_ne_zero _) hφ
  refine mul_right_cancel₀ hden ?_
  rw [compactWeylCharacter_mul_denom, compactWeylNumerator_add_const_angle,
    compactWeylNumerator_add_const_angle, ← compactWeylCharacter_mul_denom d φ,
    show ((∑ k : Fin n, (d.1 k + compactWeylShift n k) : ℤ) : ℂ) =
      (centralCharExp d : ℂ) + ((∑ k : Fin n, compactWeylShift n k : ℤ) : ℂ) from by
      rw [Finset.sum_add_distrib, Int.cast_add]; rfl,
    show Complex.I * ((centralCharExp d : ℂ) +
      ((∑ k : Fin n, compactWeylShift n k : ℤ) : ℂ)) * (t : ℂ) =
      Complex.I * (centralCharExp d : ℂ) * (t : ℂ) +
      Complex.I * ((∑ k : Fin n, compactWeylShift n k : ℤ) : ℂ) * (t : ℂ) by ring,
    Complex.exp_add]; ring
theorem compactWeylCharacter_const_angle {n : ℕ} (d : TauCeti.DominantWeight n) (t : ℝ) :
    compactWeylCharacter d (fun _ ↦ t) =
      Complex.exp (Complex.I * (centralCharExp d : ℂ) * (t : ℂ)) * (weylDimRat d : ℂ) := by
  simpa [compactWeylCharacter_zero_eq_weylDimRat] using compactWeylCharacter_add_const_angle d 0 t
/-- Diagonal matrix coefficient $\langle \rho_d(e^{i\theta}) e_t, e_t \rangle$ on
`WeylWeightSpace d`. -/
@[expose] def compactMatrixCoeffDiag {n : ℕ} (d : TauCeti.DominantWeight n)
    (t : TauCeti.BoundedSSYT n d.detShiftShape) (θ : Fin n → ℝ) : ℂ := by
  classical exact weylTorusRep d (fun k ↦ Circle.exp (θ k)) (Pi.single t (1 : ℂ)) t
/-- Averaged diagonal matrix coefficient $\frac{1}{d(\mu)} \chi_\mu(\theta)$ on $T^n$. -/
@[expose] def compactMatrixCoeffAvg {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) : ℂ :=
  ((weylDimRat d : ℂ))⁻¹ * compactWeylCharacter d θ
/-- **$d(\mu)$-Normalized Matrix-Coefficient Pseudocoefficient** on compact $\mathrm{U}(n)$:
$f_\mu^{\mathrm{U}(n)}(\theta) = d(\mu) \cdot \overline{\frac{1}{d(\mu)} \chi_\mu(\theta)}$. -/
@[expose] def compactMatrixPseudocoeff {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) : ℂ := (weylDimRat d : ℂ) * star (compactMatrixCoeffAvg d θ)
/-- Summing diagonal matrix coefficients over the tableau basis recovers `compactWeylCharacter d`.
-/
theorem sum_compactMatrixCoeffDiag_eq_char {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) :
    (∑ t : TauCeti.BoundedSSYT n d.detShiftShape, compactMatrixCoeffDiag d t θ) =
      compactWeylCharacter d θ := by
  classical
  rw [← trace_weylTorusRep_exp_eq_compactWeylCharacter d θ,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape)),
    Matrix.trace]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change _ = (weylTorusRep d (fun k ↦ Circle.exp (θ k))) (Pi.single t (1 : ℂ)) t
  unfold compactMatrixCoeffDiag; rfl
theorem compactMatrixCoeffAvg_zero {n : ℕ} (d : TauCeti.DominantWeight n) :
    compactMatrixCoeffAvg d 0 = 1 := by
  unfold compactMatrixCoeffAvg; rw [compactWeylCharacter_zero_eq_weylDimRat]
  exact inv_mul_cancel₀ (by exact_mod_cast (weylDimRat_pos d).ne')
theorem compactMatrixPseudocoeff_eq_star_char {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) : compactMatrixPseudocoeff d θ = star (compactWeylCharacter d θ) := by
  unfold compactMatrixPseudocoeff compactMatrixCoeffAvg
  rw [star_mul', star_inv₀, show (weylDimRat d : ℂ) = ((weylDimRat d : ℝ) : ℂ) by norm_cast,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (weylDimRat_pos d).ne'), one_mul]
theorem compactMatrixPseudocoeff_eq_char_dual {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) : compactMatrixPseudocoeff d θ = compactWeylCharacter d.dual θ :=
  (compactMatrixPseudocoeff_eq_star_char d θ).trans (compactWeylCharacter_dual d θ).symm
theorem compactMatrixPseudocoeff_zero {n : ℕ} (d : TauCeti.DominantWeight n) :
    compactMatrixPseudocoeff d 0 = (weylDimRat d : ℂ) := by
  rw [compactMatrixPseudocoeff_eq_char_dual, compactWeylCharacter_zero_eq_weylDimRat,
    weylDimRat_dual]
@[fun_prop] theorem continuous_compactMatrixPseudocoeff {n : ℕ} (d : TauCeti.DominantWeight n) :
    Continuous (compactMatrixPseudocoeff d) :=
  (show compactMatrixPseudocoeff d = compactWeylCharacter d.dual from
    funext (compactMatrixPseudocoeff_eq_char_dual d)) ▸ continuous_compactWeylCharacter d.dual
theorem compactMatrixPseudocoeff_add_const_angle {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) (t : ℝ) :
    compactMatrixPseudocoeff d (fun k ↦ θ k + t) =
      Complex.exp (Complex.I * (-(centralCharExp d : ℂ)) * (t : ℂ)) *
        compactMatrixPseudocoeff d θ := by
  rw [compactMatrixPseudocoeff_eq_char_dual, compactMatrixPseudocoeff_eq_char_dual,
    compactWeylCharacter_add_const_angle, centralCharExp_dual, Int.cast_neg]
/-- Compact $\mathrm{U}(n)$ spectral trace functional $\mathrm{tr}\,\rho_d(f)$. -/
@[expose] def compactSpectralTrace {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (d : TauCeti.DominantWeight n) : ℂ := weylInner (fun θ ↦ star (f θ)) (compactWeylCharacter d)
theorem compactSpectralTrace_const_mul {n : ℕ} (c : ℂ) (f : (Fin n → ℝ) → ℂ)
    (d : TauCeti.DominantWeight n) :
    compactSpectralTrace (fun θ ↦ c * f θ) d = c * compactSpectralTrace f d := by
  unfold compactSpectralTrace
  rw [show (fun θ ↦ star (c * f θ)) = fun θ ↦ star c * star (f θ) from
      funext fun θ ↦ by rw [star_mul', mul_comm], weylInner_const_mul_left, star_star]
theorem compactSpectralTrace_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℂ} (hf : ∀ i ∈ s, Continuous (f i))
    (d : TauCeti.DominantWeight n) :
    compactSpectralTrace (fun θ ↦ ∑ i ∈ s, f i θ) d = ∑ i ∈ s, compactSpectralTrace (f i) d := by
  unfold compactSpectralTrace; simp_rw [star_sum]
  exact weylInner_finset_sum_left s (fun i hi ↦ continuous_star.comp (hf i hi))
    (continuous_compactWeylCharacter d)
/-- **Compact $\mathrm{U}(n)$ Matrix-Coefficient Pseudocoefficient Selection**:
$\mathrm{tr}\,\rho_{\mu'}(f_\mu^{\mathrm{U}(n)}) = \delta_{\mu, \mu'}$. -/
theorem compactSpectralTrace_compactMatrixPseudocoeff {n : ℕ} (d₀ d : TauCeti.DominantWeight n) :
    compactSpectralTrace (compactMatrixPseudocoeff d₀) d = if d₀ = d then 1 else 0 := by
  unfold compactSpectralTrace; simp_rw [compactMatrixPseudocoeff_eq_star_char, star_star]
  exact weylInner_compactWeylCharacter d₀ d
theorem compactSpectralTrace_compactMatrixPseudocoeff_shift_angle {n : ℕ}
    (d₀ d : TauCeti.DominantWeight n) (t : ℝ) :
    compactSpectralTrace (fun θ ↦ compactMatrixPseudocoeff d₀ (fun k ↦ θ k + t)) d =
      if d₀ = d then
        Complex.exp (Complex.I * (-(centralCharExp d₀ : ℂ)) * (t : ℂ))
      else 0 := by
  simp_rw [compactMatrixPseudocoeff_add_const_angle]
  rw [compactSpectralTrace_const_mul, compactSpectralTrace_compactMatrixPseudocoeff]
  by_cases h : d₀ = d <;> simp [h]
/-- **Central-Character Extraction** on $Z(\mathrm{U}(n)) \cong \mathbb{R} / 2\pi\mathbb{Z}$. -/
theorem centralChar_extraction_compactMatrixPseudocoeff {n : ℕ}
    (d₀ d : TauCeti.DominantWeight n) (m : ℤ) :
    ((2 * Real.pi : ℂ))⁻¹ * (∫ t in Set.Icc (0 : ℝ) (2 * Real.pi),
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
          compactSpectralTrace (fun θ ↦ compactMatrixPseudocoeff d₀ (fun k ↦ θ k + t)) d) =
      if d₀ = d ∧ m = centralCharExp d₀ then 1 else 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
  simp_rw [compactSpectralTrace_compactMatrixPseudocoeff_shift_angle]
  by_cases hd : d₀ = d
  · subst hd; simp only [↓reduceIte, true_and]
    simp_rw [show ∀ t : ℝ, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (-(centralCharExp d₀ : ℂ)) * (t : ℂ)) =
        Complex.exp (Complex.I * ((m - centralCharExp d₀ : ℤ) : ℂ) * (t : ℂ)) from fun t ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring, integral_Icc_exp_int_mul_I]
    by_cases hm : m = centralCharExp d₀
    · subst hm; rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ hpi]
    · rw [ite_eq_right (sub_ne_zero.mpr hm), ite_eq_right hm, mul_zero]
  · simp [hd]
/-- Finite linear combination $\sum_{\mu \in S} c_\mu f_\mu^{\mathrm{U}(n)}$. -/
@[expose] def compactPacketPseudocoeff {n : ℕ} (S : Finset (TauCeti.DominantWeight n))
    (c : TauCeti.DominantWeight n → ℂ) (θ : Fin n → ℝ) : ℂ :=
  ∑ d ∈ S, c d * compactMatrixPseudocoeff d θ
@[fun_prop] theorem continuous_compactPacketPseudocoeff {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ) :
    Continuous (compactPacketPseudocoeff S c) :=
  continuous_finset_sum_apc S fun d _ ↦ continuous_const.mul (continuous_compactMatrixPseudocoeff d)
/-- **Finite Packet Trace Projection**: $\mathrm{tr}\,\rho_{\mu'}(\sum c_\mu f_\mu) =
\mathbf{1}_{\mu' \in S} c_{\mu'}$. -/
theorem compactSpectralTrace_compactPacketPseudocoeff {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ)
    (d' : TauCeti.DominantWeight n) :
    compactSpectralTrace (compactPacketPseudocoeff S c) d' = if d' ∈ S then c d' else 0 := by
  unfold compactPacketPseudocoeff
  rw [compactSpectralTrace_finset_sum S (f := fun d θ ↦ c d * compactMatrixPseudocoeff d θ)
    (fun d _ ↦ continuous_const.mul (continuous_compactMatrixPseudocoeff d))]
  simp_rw [compactSpectralTrace_const_mul, compactSpectralTrace_compactMatrixPseudocoeff]
  by_cases hmem : d' ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single d'
      (fun _ _ hne ↦ by rw [ite_eq_right hne, mul_zero]) (fun h ↦ absurd hmem h)]; simp
  · rw [ite_eq_right hmem]
    exact Finset.sum_eq_zero fun d hd ↦ by
      rw [ite_eq_right (fun heq : d = d' ↦ hmem (heq ▸ hd)), mul_zero]
/-- **Schur-Orthogonality Uniqueness** of finite packet pseudocoefficients. -/
theorem compactPacketPseudocoeff_unique_of_spectralTrace {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c₁ c₂ : TauCeti.DominantWeight n → ℂ)
    (htr : ∀ d ∈ S, compactSpectralTrace (compactPacketPseudocoeff S c₁) d =
      compactSpectralTrace (compactPacketPseudocoeff S c₂) d) :
    (∀ d ∈ S, c₁ d = c₂ d) ∧ compactPacketPseudocoeff S c₁ = compactPacketPseudocoeff S c₂ := by
  have hc : ∀ d ∈ S, c₁ d = c₂ d := fun d hd ↦ by
    have h := htr d hd
    rwa [compactSpectralTrace_compactPacketPseudocoeff,
      compactSpectralTrace_compactPacketPseudocoeff, ite_eq_left hd, ite_eq_left hd] at h
  exact ⟨hc, funext fun θ ↦ Finset.sum_congr rfl fun d hd ↦ by rw [hc d hd]⟩
theorem compactPacketPseudocoeff_eq_single_of_kronecker {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ)
    {d₀ : TauCeti.DominantWeight n} (hd₀ : d₀ ∈ S)
    (hδ : ∀ d ∈ S, compactSpectralTrace (compactPacketPseudocoeff S c) d =
      if d₀ = d then 1 else 0) :
    compactPacketPseudocoeff S c = compactMatrixPseudocoeff d₀ := by
  have hc : ∀ d ∈ S, c d = if d₀ = d then 1 else 0 := fun d hd ↦ by
    have h := hδ d hd; rwa [compactSpectralTrace_compactPacketPseudocoeff, ite_eq_left hd] at h
  funext θ; unfold compactPacketPseudocoeff
  rw [Finset.sum_eq_single d₀ (fun d hd hne ↦ by rw [hc d hd, ite_eq_right hne.symm, zero_mul])
    (fun h ↦ absurd hd₀ h), hc d₀ hd₀, ite_eq_left rfl, one_mul]
/-- **Plancherel $L^2$-Norm of Compact Packet Pseudocoefficients**. -/
theorem weylInner_compactPacketPseudocoeff_self {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ) :
    weylInner (compactPacketPseudocoeff S c) (compactPacketPseudocoeff S c) =
      ∑ d ∈ S, ((‖c d‖ ^ 2 : ℝ) : ℂ) := by
  let S' : Finset (TauCeti.DominantWeight n) := S.image TauCeti.DominantWeight.dual
  have hinj : Set.InjOn TauCeti.DominantWeight.dual (↑S : Set (TauCeti.DominantWeight n)) :=
    fun _ _ _ _ hxy ↦ by simpa using congrArg TauCeti.DominantWeight.dual hxy
  rw [show compactPacketPseudocoeff S c = fun θ ↦ ∑ d ∈ S', c d.dual * compactWeylCharacter d θ
      from funext fun θ ↦ by
        unfold compactPacketPseudocoeff; dsimp only [S']; rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun d _ ↦ by
          rw [TauCeti.DominantWeight.dual_dual, compactMatrixPseudocoeff_eq_char_dual],
    weylInner_characterSum_self]; dsimp only [S']; rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [TauCeti.DominantWeight.dual_dual]
theorem weylInner_compactMatrixPseudocoeff_self {n : ℕ} (d : TauCeti.DominantWeight n) :
    weylInner (compactMatrixPseudocoeff d) (compactMatrixPseudocoeff d) = 1 := by
  have h := weylInner_compactPacketPseudocoeff_self ({d} : Finset (TauCeti.DominantWeight n))
    (fun _ ↦ 1)
  rw [show compactPacketPseudocoeff ({d} : Finset (TauCeti.DominantWeight n)) (fun _ ↦ 1) =
    compactMatrixPseudocoeff d from funext fun _ ↦ by simp [compactPacketPseudocoeff]] at h
  simpa using h

end CompactUnitaryPseudocoefficients
/-! ### 2. Twisted Lefschetz / Clozel–Delorme Pseudocoefficients on $\mathrm{GL}_n(\mathbb{C})$ -/
section TwistedLefschetzPseudocoefficients

/-- **Cohomological $L$-Packet $\Pi_{\mathrm{coh}}(a, \tau)$** of a regular $C$-algebraic weight
$a$ at $\tau : E \to+* \mathbb{C}$. -/
@[expose] def cohomologicalWeightPacket {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) : Set (TauCeti.DominantWeight n × TauCeti.DominantWeight n) :=
  {p | hcInfChar p.1 = hcInfChar (dominantWeightOfCAlgebraic a ha τ) ∧
    hcInfChar p.2.dual = hcInfChar (dominantWeightOfCAlgebraic a ha ((starRingEnd ℂ).comp τ))}
/-- **Uniqueness & Conjugate-Self-Duality of $\Pi_{\mathrm{coh}}(a, \tau)$**. -/
theorem cohomologicalWeightPacket_eq_singleton {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    cohomologicalWeightPacket a ha τ =
      {(dominantWeightOfCAlgebraic a ha τ, dominantWeightOfCAlgebraic a ha τ)} := by
  ext ⟨d₁, d₂⟩
  simp only [cohomologicalWeightPacket, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [dominantWeightOfCAlgebraic_conj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨injective_hcInfChar n h1,
      by simpa using congrArg TauCeti.DominantWeight.dual (injective_hcInfChar n h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ rfl, h2 ▸ rfl⟩⟩
theorem mem_cohomologicalWeightPacket_selfDual_and_intertwiner {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ)
    {p : TauCeti.DominantWeight n × TauCeti.DominantWeight n}
    (hp : p ∈ cohomologicalWeightPacket a ha τ) :
    p.1 = p.2 ∧ p.1 = dominantWeightOfCAlgebraic a ha τ ∧
      IsLinearEquivTwistedIntertwiner (baseChangeTorusRep p.1) (circleTorusSwapContraAut n)
        (baseChangeSwapIntertwiner p.1) := by
  rw [cohomologicalWeightPacket_eq_singleton, Set.mem_singleton_iff] at hp; rcases p with ⟨d₁, d₂⟩
  have h1 : d₁ = dominantWeightOfCAlgebraic a ha τ := congrArg Prod.fst hp
  have h2 : d₂ = dominantWeightOfCAlgebraic a ha τ := congrArg Prod.snd hp
  exact ⟨h1.trans h2.symm, h1, isLinearEquivTwistedIntertwiner_baseChangeSwapIntertwiner d₁⟩
/-- Euler–Poincaré sign $\varepsilon_{\mathrm{EP}}(p, q) = (-1)^{p q}$ on $\mathrm{U}(p, q)$. -/
@[expose] def eulerPoincareSign (p q : ℕ) : ℤˣ := (-1 : ℤˣ) ^ (unitarySymSpaceHalfDim p q)
/-- Twisted Lefschetz sign $\varepsilon_{\mathrm{EP}}(n) = (-1)^{\lfloor n^2/4 \rfloor} =
e(\mathrm{U}(n))$ on $\mathrm{GL}_n(\mathbb{C}) \rtimes \langle\theta\rangle$. -/
@[expose] def twistedLefschetzSign (n : ℕ) : ℤˣ := (-1 : ℤˣ) ^ (quasiSplitUnitaryHalfDim n)
@[simp] theorem eulerPoincareSign_definite (n : ℕ) : eulerPoincareSign n 0 = 1 := by
  unfold eulerPoincareSign; rw [unitarySymSpaceHalfDim_zero_right, pow_zero]
theorem twistedLefschetzSign_eq_kottwitzSignDefinite (n : ℕ) :
    twistedLefschetzSign n = kottwitzSignDefinite n := by
  unfold twistedLefschetzSign; rw [kottwitzSignDefinite_eq]; congr 1
  have h := quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four n 0
  rw [add_zero, unitarySymSpaceHalfDim_zero_right, Nat.sub_zero, Nat.dist_zero_right] at h; exact h
theorem eulerPoincareSign_mul_kottwitzSignArch (p q : ℕ) :
    eulerPoincareSign p q * kottwitzSignArch p q = twistedLefschetzSign (p + q) := by
  rw [twistedLefschetzSign_eq_kottwitzSignDefinite]
  have hdef : eulerPoincareSign p q = (-1 : ℤˣ) ^ (p * q) := by
    unfold eulerPoincareSign; congr 1
    have := quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four p q
    have := unitarySymSpaceHalfDim_le_quasiSplit p q
    have h0 := quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four (p + q) 0
    rw [add_zero, unitarySymSpaceHalfDim_zero_right, Nat.sub_zero, Nat.dist_zero_right] at h0
    have := add_sq_eq_four_mul_add_dist_sq p q; omega
  rw [hdef, ← kottwitzSignArch_mul_kottwitzSignDefinite p q, mul_comm (kottwitzSignArch p q),
    mul_assoc, units_int_sq_apc, mul_one]
/-- **Twisted Lefschetz / Clozel–Delorme Pseudocoefficient** $f_d^{\mathrm{GL}}(\theta_1, \theta_2)
= \overline{\Theta_d^{\mathrm{BC}}(\theta_1, \theta_2)}$ on $T^n \times T^n$. -/
@[expose] def twistedLefschetzPseudocoeff {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ₁ θ₂ : Fin n → ℝ) : ℂ := star (twistedBaseChangeChar d θ₁ θ₂)
/-- Regular $C$-algebraic twisted Lefschetz pseudocoefficient $f_{a, \tau}^{\mathrm{GL}}$. -/
@[expose] def twistedGLLefschetzPseudocoeff {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  twistedLefschetzPseudocoeff (dominantWeightOfCAlgebraic a ha τ) θ₁ θ₂
/-- Kottwitz-normalized twisted Lefschetz pseudocoefficient $e(\mathrm{U}(n)) f_d^{\mathrm{GL}}$. -/
@[expose] def kottwitzTwistedLefschetzPseudocoeff {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  kottwitzRescale (kottwitzSignDefinite n) (twistedLefschetzPseudocoeff d θ₁ θ₂)
theorem twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm {n : ℕ}
    (d : TauCeti.DominantWeight n) (θ₁ θ₂ : Fin n → ℝ) :
    twistedLefschetzPseudocoeff d θ₁ θ₂ = compactMatrixPseudocoeff d (θ₁ - θ₂) := by
  unfold twistedLefschetzPseudocoeff
  rw [twistedBaseChangeChar_eq_compactWeylCharacter, compactMatrixPseudocoeff_eq_star_char]; rfl
@[fun_prop] theorem continuous_twistedLefschetzPseudocoeff {n : ℕ} (d : TauCeti.DominantWeight n) :
    Continuous (Function.uncurry (twistedLefschetzPseudocoeff d)) := by
  rw [show Function.uncurry (twistedLefschetzPseudocoeff d) =
      fun p ↦ compactMatrixPseudocoeff d (p.1 - p.2) from
    funext fun ⟨θ₁, θ₂⟩ ↦ twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm d θ₁ θ₂]
  exact (continuous_compactMatrixPseudocoeff d).comp (continuous_fst.sub continuous_snd)
/-- **Twisted Archimedean Trace Functional** $\mathrm{tr}(\pi(f_\infty) \circ I_\theta)$. -/
@[expose] def twistedArchTrace {n : ℕ} (f Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) : ℂ :=
  twistedWeylInner (fun θ₁ θ₂ ↦ star (f θ₁ θ₂)) Θ
theorem twistedArchTrace_const_mul_right {n : ℕ} (c : ℂ) (f Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) :
    twistedArchTrace f (fun θ₁ θ₂ ↦ c * Θ θ₁ θ₂) = c * twistedArchTrace f Θ :=
  twistedWeylInner_const_mul_right c _ Θ
theorem twistedArchTrace_const_mul_left {n : ℕ} (c : ℂ) (f Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) :
    twistedArchTrace (fun θ₁ θ₂ ↦ c * f θ₁ θ₂) Θ = c * twistedArchTrace f Θ := by
  unfold twistedArchTrace
  rw [show (fun θ₁ θ₂ ↦ star (c * f θ₁ θ₂)) = fun θ₁ θ₂ ↦ star c * star (f θ₁ θ₂) from
      funext fun _ ↦ funext fun _ ↦ by rw [star_mul', mul_comm],
    ← star_star (twistedWeylInner _ _), ← twistedWeylInner_conj_symm,
    twistedWeylInner_const_mul_right, star_mul', star_star, twistedWeylInner_conj_symm, star_star]
theorem twistedArchTrace_finset_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → ℂ} {Θ : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℂ}
    (hf : Continuous (Function.uncurry f))
    (hΘ : ∀ i ∈ s, Continuous (Function.uncurry (Θ i))) :
    twistedArchTrace f (fun θ₁ θ₂ ↦ ∑ i ∈ s, Θ i θ₁ θ₂) = ∑ i ∈ s, twistedArchTrace f (Θ i) :=
  twistedWeylInner_finset_sum_right s (continuous_star.comp hf) hΘ
/-- **Clozel–Delorme / Labesse Twisted Lefschetz Selection**:
$\mathrm{tr}(\pi_d^{\mathrm{BC}}(f_{d_0}^{\mathrm{GL}}) \circ I_\theta) = \delta_{d_0, d}$. -/
theorem twistedArchTrace_lefschetz_baseChange {n : ℕ} (d₀ d : TauCeti.DominantWeight n) :
    twistedArchTrace (twistedLefschetzPseudocoeff d₀) (twistedBaseChangeChar d) =
      if d₀ = d then 1 else 0 := by
  unfold twistedArchTrace
  rw [show (fun θ₁ θ₂ ↦ star (twistedLefschetzPseudocoeff d₀ θ₁ θ₂)) = twistedBaseChangeChar d₀
      from funext fun θ₁ ↦ funext fun θ₂ ↦ star_star (twistedBaseChangeChar d₀ θ₁ θ₂),
    twistedWeylInner_twistedBaseChangeChar]
/-- **Involutive $\pm 1$ Selection Theorem** for $\theta$-intertwiners $I = \pm I_{\mathrm{can}}$.
-/
theorem twistedArchTrace_lefschetz_involutive_pm_one {n : ℕ} {d₀ d : TauCeti.DominantWeight n}
    {I : (WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d)) ≃ₗ[ℂ]
      (WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d))}
    (hpm : I.toLinearMap = (baseChangeSwapIntertwiner d).toLinearMap ∨
      I.toLinearMap = -(baseChangeSwapIntertwiner d).toLinearMap) :
    let Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun θ₁ θ₂ ↦
      twistedTraceChar (baseChangeTorusRep d) I.toLinearMap
        (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))
    (d ≠ d₀ → twistedArchTrace (twistedLefschetzPseudocoeff d₀) Θ = 0) ∧
      (d = d₀ → twistedArchTrace (twistedLefschetzPseudocoeff d₀) Θ = 1 ∨
        twistedArchTrace (twistedLefschetzPseudocoeff d₀) Θ = -1) := by
  intro Θ; rcases hpm with hpos | hneg
  · have hΘ : Θ = twistedBaseChangeChar d := funext fun _ ↦ funext fun _ ↦ by
      dsimp only [Θ]; rw [hpos]; rfl
    rw [hΘ, twistedArchTrace_lefschetz_baseChange]
    exact ⟨fun hne ↦ ite_eq_right hne.symm, fun heq ↦ Or.inl (ite_eq_left heq.symm)⟩
  · have hΘ : Θ = fun θ₁ θ₂ ↦ (-1 : ℂ) * twistedBaseChangeChar d θ₁ θ₂ :=
      funext fun θ₁ ↦ funext fun θ₂ ↦ by
        dsimp only [Θ]; rw [hneg, twistedTraceChar_neg_intertwiner]
        change -twistedBaseChangeChar d θ₁ θ₂ = _; ring
    rw [hΘ, twistedArchTrace_const_mul_right, twistedArchTrace_lefschetz_baseChange]
    exact ⟨fun hne ↦ by rw [ite_eq_right hne.symm, mul_zero],
      fun heq ↦ Or.inr (by rw [ite_eq_left heq.symm, mul_one])⟩
/-- **Vanishing on Non-Conjugate-Self-Dual Induced Representations**. -/
theorem twistedArchTrace_nonSelfDual_induced_eq_zero {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) (d₁ d₂ : TauCeti.DominantWeight n) :
    let ρ₁₂ := outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂))
    let ρ₂₁ := outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))
    twistedArchTrace f (fun θ₁ θ₂ ↦
      twistedTraceChar (directSumRep ρ₁₂ ρ₂₁) (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap
        (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))) = 0 := by
  intro ρ₁₂ ρ₂₁
  have hzero := (nonSelfTwistedBlockSwap_intertwines_and_trace_zero d₁ d₂).2.2
  rw [show (fun (θ₁ θ₂ : Fin n → ℝ) ↦ twistedTraceChar (directSumRep ρ₁₂ ρ₂₁)
      (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap
      (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))) =
      fun _ _ ↦ (0 : ℂ) * (0 : ℂ) from funext fun _ ↦ funext fun _ ↦ by rw [hzero, zero_mul],
    twistedArchTrace_const_mul_right, zero_mul]
/-- **Vanishing on Non-Conjugate-Self-Dual Torus Modes** ($\mu_1 + \mu_2 \neq 0$). -/
theorem twistedArchTrace_lefschetz_nonNormFourier_eq_zero {n : ℕ}
    (d₀ : TauCeti.DominantWeight n) {μ₁ μ₂ : Fin n → ℤ} (hnsd : μ₁ + μ₂ ≠ 0) :
    twistedArchTrace (twistedLefschetzPseudocoeff d₀)
      (fun θ₁ θ₂ ↦ torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) = 0 := by
  let ν₀ : Fin n → ℤ := fun k ↦ d₀.1 k + compactWeylShift n k
  let α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Fin n → ℤ :=
    fun p ↦ (compactWeylShift n ∘ p.2) - (ν₀ ∘ p.1)
  let c : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℂ :=
    fun p ↦ ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℂ)
  have hpt : ∀ θ₁ θ₂ : Fin n → ℝ,
      star (star (twistedLefschetzPseudocoeff d₀ θ₁ θ₂)) *
          (torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) *
          (weylIntegrationWeight n (θ₁ - θ₂) : ℂ) =
        ∑ p, c p * (torusFourierChar (α p + μ₁) θ₁ * torusFourierChar (μ₂ - α p) θ₂) :=
    fun θ₁ θ₂ ↦ by
      rw [star_star, twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm,
        compactMatrixPseudocoeff_eq_star_char, ofReal_weylIntegrationWeight,
        show star (compactWeylCharacter d₀ (θ₁ - θ₂)) *
            (torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) *
            (star (compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) *
              compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) =
          (star (compactWeylNumerator ν₀ (θ₁ - θ₂)) *
            compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) *
            (torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) from by
          rw [← star_char_mul_star_denom_apc d₀]; ring,
        compactWeylNumerator_eq_sum_fourier_apc ν₀,
        compactWeylNumerator_eq_sum_fourier_apc (compactWeylShift n), star_sum,
        Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_; dsimp only [c, α]
      rw [star_mul', star_intCast, Units.val_mul, Int.cast_mul,
        ← torusFourierChar_sub_mul_split_apc]; ring
  change ((Nat.factorial n : ℝ) : ℂ)⁻¹ * torusIntegral (fun θ₁ ↦ torusIntegral (fun θ₂ ↦
      star (star (twistedLefschetzPseudocoeff d₀ θ₁ θ₂)) *
        (torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) *
        (weylIntegrationWeight n (θ₁ - θ₂) : ℂ))) = 0
  simp_rw [hpt]
  have hinner : ∀ θ₁ : Fin n → ℝ, torusIntegral (fun θ₂ ↦ ∑ p, c p *
      (torusFourierChar (α p + μ₁) θ₁ * torusFourierChar (μ₂ - α p) θ₂)) =
      ∑ p, c p * (torusFourierChar (α p + μ₁) θ₁ * torusIntegral (torusFourierChar (μ₂ - α p))) :=
    fun θ₁ ↦ by
      rw [torusIntegral_finset_sum Finset.univ
        (f := fun p θ₂ ↦ c p * (torusFourierChar (α p + μ₁) θ₁ * torusFourierChar (μ₂ - α p) θ₂))
        (fun p _ ↦ (continuous_const.mul (continuous_const.mul
          (continuous_torusFourierChar _))).integrableOn_Icc)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [torusIntegral_const_mul, torusIntegral_const_mul]
  simp_rw [hinner]
  rw [torusIntegral_finset_sum Finset.univ
    (f := fun p θ₁ ↦ c p * (torusFourierChar (α p + μ₁) θ₁ *
      torusIntegral (torusFourierChar (μ₂ - α p))))
    (fun p _ ↦ (continuous_const.mul
      ((continuous_torusFourierChar _).mul continuous_const)).integrableOn_Icc)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
  rw [torusIntegral_const_mul, show torusIntegral (fun θ₁ ↦ torusFourierChar (α p + μ₁) θ₁ *
      torusIntegral (torusFourierChar (μ₂ - α p))) =
      torusIntegral (torusFourierChar (μ₂ - α p)) * torusIntegral (torusFourierChar (α p + μ₁))
      from by simp_rw [mul_comm (torusFourierChar (α p + μ₁) _)]; exact torusIntegral_const_mul _ _,
    torusIntegral_torusFourierChar, torusIntegral_torusFourierChar]
  by_cases h1 : α p + μ₁ = 0
  · have h2 : μ₂ - α p ≠ 0 := fun h2 ↦ hnsd <| funext fun k ↦ by
      have hk1 := congrFun h1 k; have hk2 := congrFun h2 k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk1 hk2 ⊢; linarith
    simp [h1, h2]
  · simp [h1]
/-- **Vanishing on Non-Cohomological / Singular Infinitesimal Characters**. -/
theorem twistedArchTrace_lefschetz_nonCohomological_eq_zero {n : ℕ}
    (d₀ : TauCeti.DominantWeight n) {ν : Fin n → ℤ} {Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ}
    (hΘ : ∀ θ₁ θ₂ : Fin n → ℝ,
      Θ θ₁ θ₂ * compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) =
        compactWeylNumerator ν (θ₁ - θ₂))
    (horbit : ∀ σ : Equiv.Perm (Fin n), ν ∘ σ ≠ fun k ↦ d₀.1 k + compactWeylShift n k) :
    twistedArchTrace (twistedLefschetzPseudocoeff d₀) Θ = 0 := by
  let μ₀ : Fin n → ℤ := fun k ↦ d₀.1 k + compactWeylShift n k
  let F : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → (Fin n → ℝ) → ℂ := fun p φ ↦
    ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℂ) *
      torusFourierChar (ν ∘ p.2 - μ₀ ∘ p.1) φ
  have hpt : ∀ θ₁ θ₂ : Fin n → ℝ,
      star (star (twistedLefschetzPseudocoeff d₀ θ₁ θ₂)) * Θ θ₁ θ₂ *
          (weylIntegrationWeight n (θ₁ - θ₂) : ℂ) =
        star (compactWeylNumerator μ₀ (θ₁ - θ₂)) * compactWeylNumerator ν (θ₁ - θ₂) :=
    fun θ₁ θ₂ ↦ by
      rw [star_star, twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm,
        compactMatrixPseudocoeff_eq_star_char, ofReal_weylIntegrationWeight,
        ← hΘ θ₁ θ₂, ← star_char_mul_star_denom_apc d₀]; ring
  have hshift : ∀ θ₂ : Fin n → ℝ,
      torusIntegral (fun θ₁ ↦ star (compactWeylNumerator μ₀ (θ₁ - θ₂)) *
          compactWeylNumerator ν (θ₁ - θ₂)) =
        torusIntegral (fun φ ↦ star (compactWeylNumerator μ₀ φ) * compactWeylNumerator ν φ) :=
    fun θ₂ ↦ by
      simp_rw [star_weylNum_mul_weylNum_expand_apc]
      rw [torusIntegral_finset_sum Finset.univ (f := fun p θ₁ ↦ F p (θ₁ - θ₂)) (fun p _ ↦
          (continuous_const.mul ((continuous_torusFourierChar _).comp
            (continuous_id.sub continuous_const))).integrableOn_Icc),
        torusIntegral_finset_sum Finset.univ (f := F) (fun p _ ↦
          (continuous_const.mul (continuous_torusFourierChar _)).integrableOn_Icc)]
      exact Finset.sum_congr rfl fun p _ ↦ by
        dsimp only [F]
        rw [torusIntegral_const_mul, torusIntegral_const_mul,
          torusIntegral_torusFourierChar_sub_right]
  have hvan : torusIntegral (fun φ ↦ star (compactWeylNumerator μ₀ φ) *
      compactWeylNumerator ν φ) = 0 := by
    rw [torusIntegral_star_mul_compactWeylNumerator_eq_sum]
    refine Finset.sum_eq_zero fun σ₁ _ ↦ Finset.sum_eq_zero fun σ₂ _ ↦ ite_eq_right fun heq ↦ ?_
    exact horbit (σ₂ * σ₁⁻¹) (funext fun k ↦ by
      simpa [Function.comp_apply] using (congrFun heq (σ₁⁻¹ k)).symm)
  have hcont : Continuous (Function.uncurry fun θ₁ θ₂ : Fin n → ℝ ↦
      star (compactWeylNumerator μ₀ (θ₁ - θ₂)) * compactWeylNumerator ν (θ₁ - θ₂)) :=
    ((continuous_star.comp (continuous_compactWeylNumerator μ₀)).mul
      (continuous_compactWeylNumerator ν)).comp (continuous_fst.sub continuous_snd)
  change ((Nat.factorial n : ℝ) : ℂ)⁻¹ * torusIntegral (fun θ₁ ↦ torusIntegral (fun θ₂ ↦
      star (star (twistedLefschetzPseudocoeff d₀ θ₁ θ₂)) * Θ θ₁ θ₂ *
        (weylIntegrationWeight n (θ₁ - θ₂) : ℂ))) = 0
  simp_rw [hpt]; rw [torusIntegral_fubini hcont]; simp_rw [hshift, hvan]
  rw [torusIntegral_const, mul_zero]
theorem twistedArchTrace_lefschetz_singular_eq_zero {n : ℕ}
    (d₀ : TauCeti.DominantWeight n) {ν : Fin n → ℤ} (hsing : ¬ Function.Injective ν)
    {Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ}
    (hΘ : ∀ θ₁ θ₂ : Fin n → ℝ,
      Θ θ₁ θ₂ * compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) =
        compactWeylNumerator ν (θ₁ - θ₂)) :
    twistedArchTrace (twistedLefschetzPseudocoeff d₀) Θ = 0 :=
  twistedArchTrace_lefschetz_nonCohomological_eq_zero d₀ hΘ fun σ hσ ↦
    hsing fun i j hij ↦ σ.symm.injective <|
      (hσ ▸ (strictAnti_add_compactWeylShift d₀.2).injective)
        (show (ν ∘ σ) (σ⁻¹ i) = (ν ∘ σ) (σ⁻¹ j) by simpa using hij)
/-- **Twisted Character Duality Against Compact $f_\mu^{\mathrm{U}(n)}$ via Kottwitz Sign**. -/
theorem kottwitzTwistedLefschetz_duality {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q)) :
    twistedArchTrace (kottwitzTwistedLefschetzPseudocoeff d₀) (twistedBaseChangeChar d) =
        kottwitzRescale (kottwitzSignDefinite (p + q))
          (compactSpectralTrace (compactMatrixPseudocoeff d₀) d) ∧
      twistedArchTrace (kottwitzTwistedLefschetzPseudocoeff d₀) (twistedBaseChangeChar d) =
        kottwitzRescale (kottwitzSignArch p q) (stablePseudocoeffTrace d₀ d) := by
  have hlhs : twistedArchTrace (kottwitzTwistedLefschetzPseudocoeff d₀)
      (twistedBaseChangeChar d) =
      kottwitzRescale (kottwitzSignDefinite (p + q))
        (compactSpectralTrace (compactMatrixPseudocoeff d₀) d) := by
    rw [show kottwitzTwistedLefschetzPseudocoeff d₀ = fun θ₁ θ₂ ↦
        ((kottwitzSignDefinite (p + q) : ℤ) : ℂ) * twistedLefschetzPseudocoeff d₀ θ₁ θ₂ from
        funext fun _ ↦ funext fun _ ↦ kottwitzRescale_eq_mul_apc _ _,
      twistedArchTrace_const_mul_left, twistedArchTrace_lefschetz_baseChange,
      compactSpectralTrace_compactMatrixPseudocoeff, kottwitzRescale_eq_mul_apc]
  refine ⟨hlhs, hlhs.trans ?_⟩
  rw [compactSpectralTrace_compactMatrixPseudocoeff,
    ← (show definitePseudocoeffTrace d₀ d = if d₀ = d then 1 else 0 from by
      rw [definitePseudocoeffTrace_eq_ite]; by_cases h : d₀ = d <;> simp [h, Ne.symm])]
  exact (kottwitzRescale_stablePseudocoeffTrace_eq_definite d₀ d).symm
/-- **Master Regular $C$-Algebraic Twisted Lefschetz Selection**: $f_{a, \tau}^{\mathrm{GL}}$
selects the unique member of $\Pi_{\mathrm{coh}}(a, \tau)$ with trace $+1$, vanishes outside it,
and matches compact $\mathrm{U}(n)$ spectral selection identically. -/
theorem twistedGLLefschetz_selection_cAlgebraic {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (d : TauCeti.DominantWeight n) :
    ((d, d) ∈ cohomologicalWeightPacket a ha τ →
        twistedArchTrace (twistedGLLefschetzPseudocoeff a ha τ) (twistedBaseChangeChar d) = 1) ∧
      ((d, d) ∉ cohomologicalWeightPacket a ha τ →
        twistedArchTrace (twistedGLLefschetzPseudocoeff a ha τ) (twistedBaseChangeChar d) = 0) ∧
      twistedArchTrace (twistedGLLefschetzPseudocoeff a ha τ) (twistedBaseChangeChar d) =
        compactSpectralTrace (compactMatrixPseudocoeff (dominantWeightOfCAlgebraic a ha τ)) d := by
  unfold twistedGLLefschetzPseudocoeff
  rw [twistedArchTrace_lefschetz_baseChange, compactSpectralTrace_compactMatrixPseudocoeff,
    cohomologicalWeightPacket_eq_singleton]
  refine ⟨fun h ↦ ite_eq_left (congrArg Prod.fst (Set.mem_singleton_iff.mp h)).symm,
    fun h ↦ ite_eq_right fun heq ↦ h (by rw [heq]; exact Set.mem_singleton _), rfl⟩

end TwistedLefschetzPseudocoefficients
/-! ### 3. Elliptic Endoscopic Transfer of Archimedean Pseudocoefficients -/
section EllipticEndoscopicPseudocoefficientTransfer

/-- **Elliptic Endoscopic Compact Pseudocoefficient Transfer** $\mathrm{U}(n_1 + n_2) \to
\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ with Adams–Johnson signs $\mathrm{sgn}(w)$ and definite
Kottwitz sign ratio $e(\mathrm{U}(n_1 + n_2)) / (e(\mathrm{U}(n_1)) e(\mathrm{U}(n_2)))$. -/
@[expose] def endoscopicPseudocoeffTransfer {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (φ₁ : Fin n₁ → ℝ) (φ₂ : Fin n₂ → ℝ) : ℂ :=
  kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
    (∑ w ∈ (shufflePermFinset n₁ n₂).attach, ((Equiv.Perm.sign w.1 : ℤ) : ℂ) *
      (compactMatrixPseudocoeff (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2))
          φ₁ *
        compactMatrixPseudocoeff (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2))
          φ₂))
/-- **Elliptic Endoscopic Twisted Lefschetz Pseudocoefficient Transfer** on
$(T^{n_1})^2 \times (T^{n_2})^2$. -/
@[expose] def twistedEndoscopicPseudocoeffTransfer {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) : ℂ :=
  kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
    (∑ w ∈ (shufflePermFinset n₁ n₂).attach, ((Equiv.Perm.sign w.1 : ℤ) : ℂ) *
      (twistedLefschetzPseudocoeff
          (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2)) α₁ α₂ *
        twistedLefschetzPseudocoeff
          (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)) β₁ β₂))
/-- Multi-block Adams–Johnson twisted pseudocoefficient transfer across $r$ blocks
$m : \mathrm{Fin}\,r \to \mathbb{N}$. -/
@[expose] def adamsJohnsonPseudocoeffTransfer {r : ℕ} (m : Fin r → ℕ)
    (d : TauCeti.DominantWeight (∑ a, m a)) (θ₁ θ₂ : (a : Fin r) → Fin (m a) → ℝ) : ℂ :=
  ∑ w ∈ (blockShuffleFinset m).attach, (adamsJohnsonSign (m := m) w.1 : ℂ) *
    ∏ a : Fin r, twistedLefschetzPseudocoeff
      (adamsJohnsonShiftedBlockWeight d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a)
      (θ₁ a) (θ₂ a)
/-- Endoscopic compact trace pairing $\mathrm{tr}_H(f,\, \rho_{d_1} \boxtimes \rho_{d_2})$. -/
@[expose] def endoscopicCompactTrace {n₁ n₂ : ℕ} (f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ)
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) : ℂ :=
  star (weylProductInner
    (fun φ₁ φ₂ ↦ compactWeylCharacter d₁ φ₁ * compactWeylCharacter d₂ φ₂)
    (fun φ₁ φ₂ ↦ star (f φ₁ φ₂)))
/-- Endoscopic twisted trace pairing $\mathrm{tr}_H^{\mathrm{tw}}(f,\, \Theta_{d_1}^{\mathrm{BC}}
\boxtimes \Theta_{d_2}^{\mathrm{BC}})$. -/
@[expose] def endoscopicTwistedTrace {n₁ n₂ : ℕ}
    (f : (Fin n₁ → ℝ) → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → (Fin n₂ → ℝ) → ℂ)
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) : ℂ :=
  ((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℂ)⁻¹ *
    torusIntegral (fun α₁ ↦ torusIntegral (fun α₂ ↦ torusIntegral (fun β₁ ↦
      torusIntegral (fun β₂ ↦
        f α₁ α₂ β₁ β₂ *
          (twistedBaseChangeChar d₁ α₁ α₂ * twistedBaseChangeChar d₂ β₁ β₂) *
          ((weylIntegrationWeight n₁ (α₁ - α₂) : ℂ) *
            (weylIntegrationWeight n₂ (β₁ - β₂) : ℂ))))))
/-- Conjugate-character and cross-Vandermonde identities for `endoscopicPseudocoeffTransfer`. -/
theorem endoscopicPseudocoeffTransfer_eq_star_and_cross {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (φ₁ : Fin n₁ → ℝ) (φ₂ : Fin n₂ → ℝ) :
    endoscopicPseudocoeffTransfer d φ₁ φ₂ =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
          (star (endoscopicCharacterTransfer d φ₁ φ₂)) ∧
      endoscopicPseudocoeffTransfer d φ₁ φ₂ =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
          (star (endoscopicCrossVandermonde φ₁ φ₂) *
            compactMatrixPseudocoeff d (Fin.append φ₁ φ₂)) := by
  have h1 : endoscopicPseudocoeffTransfer d φ₁ φ₂ =
      kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
        (star (endoscopicCharacterTransfer d φ₁ φ₂)) := by
    unfold endoscopicPseudocoeffTransfer; congr 1
    rw [endoscopicCharacterTransfer_eq_sum_shuffle, star_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [compactMatrixPseudocoeff_eq_star_char, compactMatrixPseudocoeff_eq_star_char,
      star_mul', star_mul', star_intCast]
  refine ⟨h1, h1.trans ?_⟩
  rw [endoscopicCharacterTransfer_eq_crossVandermonde_mul, star_mul',
    compactMatrixPseudocoeff_eq_star_char, mul_comm]
/-- Norm descent and twisted-character conjugation for `twistedEndoscopicPseudocoeffTransfer`. -/
theorem twistedEndoscopicPseudocoeffTransfer_eq_norm_and_star {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) :
    twistedEndoscopicPseudocoeffTransfer d α₁ α₂ β₁ β₂ =
        endoscopicPseudocoeffTransfer d (α₁ - α₂) (β₁ - β₂) ∧
      twistedEndoscopicPseudocoeffTransfer d α₁ α₂ β₁ β₂ =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
          (star (twistedEndoscopicTransfer d α₁ α₂ β₁ β₂)) := by
  have hnorm : twistedEndoscopicPseudocoeffTransfer d α₁ α₂ β₁ β₂ =
      endoscopicPseudocoeffTransfer d (α₁ - α₂) (β₁ - β₂) := by
    unfold twistedEndoscopicPseudocoeffTransfer endoscopicPseudocoeffTransfer
    simp_rw [twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm]
  refine ⟨hnorm, hnorm.trans ?_⟩
  rw [(endoscopicPseudocoeffTransfer_eq_star_and_cross d (α₁ - α₂) (β₁ - β₂)).1,
    twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer]
private lemma endoscopicCompactTrace_transfer_eq_apc {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (u₁ : TauCeti.DominantWeight n₁) (u₂ : TauCeti.DominantWeight n₂) :
    endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) u₁ u₂ =
      kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
        (star (weylProductInner
          (fun φ₁ φ₂ ↦ compactWeylCharacter u₁ φ₁ * compactWeylCharacter u₂ φ₂)
          (endoscopicCharacterTransfer d))) := by
  unfold endoscopicCompactTrace
  rw [show (fun φ₁ φ₂ ↦ star (endoscopicPseudocoeffTransfer d φ₁ φ₂)) =
      fun φ₁ φ₂ ↦ ((endoscopicDefiniteSignRatio n₁ n₂ : ℤ) : ℂ) *
        endoscopicCharacterTransfer d φ₁ φ₂ from funext fun _ ↦ funext fun _ ↦ by
    rw [(endoscopicPseudocoeffTransfer_eq_star_and_cross d _ _).1, kottwitzRescale_eq_mul_apc,
      star_mul', star_intCast, star_star, mul_comm],
    weylProductInner_const_mul_right, star_mul', star_intCast, kottwitzRescale_eq_mul_apc]
private lemma endoscopicTwistedTrace_transfer_eq_apc {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (u₁ : TauCeti.DominantWeight n₁) (u₂ : TauCeti.DominantWeight n₂) :
    endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) u₁ u₂ =
      kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
        (star (twistedProductWeylInner
          (fun α₁ α₂ β₁ β₂ ↦ twistedBaseChangeChar u₁ α₁ α₂ * twistedBaseChangeChar u₂ β₁ β₂)
          (twistedEndoscopicTransfer d))) := by
  unfold endoscopicTwistedTrace
  let K : (Fin n₁ → ℝ) → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → (Fin n₂ → ℝ) → ℂ := fun α₁ α₂ β₁ β₂ ↦
    star (twistedBaseChangeChar u₁ α₁ α₂ * twistedBaseChangeChar u₂ β₁ β₂) *
      twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ *
      ((weylIntegrationWeight n₁ (α₁ - α₂) : ℂ) * (weylIntegrationWeight n₂ (β₁ - β₂) : ℂ))
  have hfun : ∀ α₁ α₂ β₁ β₂,
      twistedEndoscopicPseudocoeffTransfer d α₁ α₂ β₁ β₂ *
        (twistedBaseChangeChar u₁ α₁ α₂ * twistedBaseChangeChar u₂ β₁ β₂) *
        ((weylIntegrationWeight n₁ (α₁ - α₂) : ℂ) * (weylIntegrationWeight n₂ (β₁ - β₂) : ℂ)) =
      ((endoscopicDefiniteSignRatio n₁ n₂ : ℤ) : ℂ) * star (K α₁ α₂ β₁ β₂) := fun α₁ α₂ β₁ β₂ ↦ by
    dsimp only [K]; rw [(twistedEndoscopicPseudocoeffTransfer_eq_norm_and_star d α₁ α₂ β₁ β₂).2,
      kottwitzRescale_eq_mul_apc, star_mul', star_mul', star_star, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]; ring
  simp_rw [hfun, torusIntegral_const_mul]
  rw [show (torusIntegral fun α₁ ↦ torusIntegral fun α₂ ↦ torusIntegral fun β₁ ↦
        torusIntegral fun β₂ ↦ star (K α₁ α₂ β₁ β₂)) =
      star (torusIntegral fun α₁ ↦ torusIntegral fun α₂ ↦ torusIntegral fun β₁ ↦
        torusIntegral fun β₂ ↦ K α₁ α₂ β₁ β₂) from by simp_rw [← torusIntegral_star],
    kottwitzRescale_eq_mul_apc, mul_left_comm]; congr 1
  change (((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℂ))⁻¹ * star _ =
    star ((((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℂ))⁻¹ * _)
  rw [star_mul', star_inv₀, show ((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℂ) =
    (((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℝ) : ℂ) by norm_cast,
    Complex.star_def, Complex.conj_ofReal]; rfl
/-- **Adams–Johnson / Labesse Endoscopic Pseudocoefficient Trace Evaluation**. -/
theorem endoscopicPseudocoeffTransfer_spectral_eval {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w)
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂)
    (hnot : ∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
      ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu)) :
    endoscopicCompactTrace (endoscopicPseudocoeffTransfer d)
        (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂) ((Equiv.Perm.sign w : ℤ) : ℂ) ∧
      endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂ = 0 ∧
      endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d)
        (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂) ((Equiv.Perm.sign w : ℤ) : ℂ) ∧
      endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂ = 0 := by
  have hproj := endoscopicTransfer_innerProduct_projections d d w hw d₁ d₂ hnot
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [endoscopicCompactTrace_transfer_eq_apc,
      weylProductInner_endoscopicCharacterTransfer_of_shuffle d w hw, star_intCast]
  · rw [endoscopicCompactTrace_transfer_eq_apc,
      weylProductInner_endoscopicCharacterTransfer_eq_zero_of_not_mem d d₁ d₂ hnot,
      star_zero, kottwitzRescale_eq_mul_apc, mul_zero]
  · rw [endoscopicTwistedTrace_transfer_eq_apc, hproj.2.2.1, star_intCast]
  · rw [endoscopicTwistedTrace_transfer_eq_apc, hproj.2.2.2.1,
      star_zero, kottwitzRescale_eq_mul_apc, mul_zero]
/-- **Exact Spectral-Geometric Matching of Archimedean Endoscopic Pseudocoefficient Transfer**
(Shelstad 1982; Labesse 2011, Ch. `[L.IV.A]` §3–4). -/
theorem endoscopicPseudocoeffTransfer_spectral_geometric_match {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) :
    kottwitzRescale (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂)
        (endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂) =
      kottwitzRescale (kottwitzSignDefinite (n₁ + n₂))
        (weylInner (compactWeylCharacter d) (endoscopicCharacterLift d₁ d₂)) ∧
      endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂ =
        endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂ := by
  by_cases hmem : ∃ (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w),
      d₁ = endoscopicWeightLeft d w hw ∧ d₂ = endoscopicWeightRight d w hw
  · rcases hmem with ⟨w, hw, rfl, rfl⟩
    have htrC : endoscopicCompactTrace (endoscopicPseudocoeffTransfer d)
        (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂) ((Equiv.Perm.sign w : ℤ) : ℂ) := by
      rw [endoscopicCompactTrace_transfer_eq_apc,
        weylProductInner_endoscopicCharacterTransfer_of_shuffle d w hw, star_intCast]
    have htrT : endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d)
        (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
        kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂) ((Equiv.Perm.sign w : ℤ) : ℂ) := by
      rcases Nat.eq_zero_or_pos (n₁ + n₂) with h0 | hpos
      · have hn1 : n₁ = 0 := by omega
        have hn2 : n₂ = 0 := by omega
        subst hn1; subst hn2; have hw1 : w = 1 := Equiv.ext fun k ↦ Fin.elim0 k; subst hw1
        rw [endoscopicTwistedTrace_transfer_eq_apc, map_one, Units.val_one, Int.cast_one]; congr 1
        have hz0 : ∀ x : Fin 0 → ℝ, x = 0 := fun x ↦ funext fun k ↦ Fin.elim0 k
        have hch0 : ∀ (u : TauCeti.DominantWeight 0) (x : Fin 0 → ℝ),
            compactWeylCharacter u x = 1 := fun u x ↦ by
          rw [hz0 x, compactWeylCharacter_zero_eq_weylDimRat,
            weylDimRat_eq_one_of_forall_eq (c := 0) (fun k ↦ Fin.elim0 k), Rat.cast_one]
        have hconst : ∀ α₁ α₂ β₁ β₂ : Fin 0 → ℝ, twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ = 1 :=
          fun α₁ α₂ β₁ β₂ ↦ by
            rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer,
              endoscopicCharacterTransfer_eq_crossVandermonde_mul, hz0 (α₁ - α₂), hz0 (β₁ - β₂),
              show endoscopicCrossVandermonde (0 : Fin 0 → ℝ) (0 : Fin 0 → ℝ) = 1 from rfl,
              one_mul, hch0]
        have hbc : ∀ (u : TauCeti.DominantWeight 0) (x y : Fin 0 → ℝ),
            twistedBaseChangeChar u x y = 1 := fun u x y ↦ by
          rw [twistedBaseChangeChar_eq_compactWeylCharacter, hch0]
        have hw0 : ∀ x : Fin 0 → ℝ, weylIntegrationWeight 0 x = 1 := fun x ↦ by
          rw [weylIntegrationWeight_eq_prod_four_sin_sq]; simp
        change star ((((Nat.factorial 0 : ℝ) * (Nat.factorial 0 : ℝ) : ℂ))⁻¹ * torusIntegral fun _ ↦
          torusIntegral fun _ ↦ torusIntegral fun _ ↦ torusIntegral fun _ ↦
            star (twistedBaseChangeChar _ _ _ * twistedBaseChangeChar _ _ _) *
              twistedEndoscopicTransfer d _ _ _ _ *
              ((weylIntegrationWeight 0 _ : ℂ) * (weylIntegrationWeight 0 _ : ℂ))) = 1
        simp_rw [hbc, hconst, hw0, mul_one, star_one, Complex.ofReal_one, torusIntegral_const]; simp
      · obtain ⟨d₁', d₂', hsep⟩ := exists_separated_endoscopic_pair_apc hpos d
        exact (endoscopicPseudocoeffTransfer_spectral_eval d w hw d₁' d₂' hsep).2.2.1
    refine ⟨?_, htrT.trans htrC.symm⟩
    rw [htrC, kottwitzRescale_mul, kottwitzSignDefinite_mul_ratio_apc,
      show endoscopicCharacterLift (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
        fun θ ↦ ((Equiv.Perm.sign w : ℤ) : ℂ) * compactWeylCharacter d θ from funext fun θ ↦ by
        rw [endoscopicCharacterLift_of_endoscopicWeight d w hw θ, Units.smul_def, zsmul_eq_mul],
      weylInner_const_mul_right, weylInner_compactWeylCharacter, ite_eq_left rfl, mul_one]
  · push Not at hmem
    have hnot : ∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
        ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu) :=
      fun u hu ⟨h1, h2⟩ ↦ hmem u hu h1 h2
    have hsp := endoscopicPseudocoeffTransfer_spectral_eval d 1 (isShufflePerm_one n₁ n₂)
      d₁ d₂ hnot
    refine ⟨?_, hsp.2.2.2.trans hsp.2.1.symm⟩
    rw [hsp.2.1, kottwitzRescale_eq_mul_apc, kottwitzRescale_eq_mul_apc, mul_zero]
    symm; refine mul_eq_zero_of_right _ ?_
    by_cases hcoll : ∃ (i : Fin n₁) (j : Fin n₂),
        d₁.1 i + compactWeylShift n₁ i = d₂.1 j + compactWeylShift n₂ j
    · rw [show endoscopicCharacterLift d₁ d₂ = fun _ ↦ (0 : ℂ) * compactWeylCharacter d 0 from
        funext fun θ ↦ by rw [endoscopicCharacterLift_eq_zero_of_collision hcoll θ, zero_mul],
        weylInner_const_mul_right, zero_mul]
    · push Not at hcoll
      let μ := Fin.append (fun i : Fin n₁ ↦ d₁.1 i + compactWeylShift n₁ i)
        (fun j : Fin n₂ ↦ d₂.1 j + compactWeylShift n₂ j)
      obtain ⟨u, ⟨hu, hsa⟩, _⟩ := existsUnique_shuffle_sort_strictAnti
        (strictAnti_add_compactWeylShift d₁.antitone)
        (strictAnti_add_compactWeylShift d₂.antitone) hcoll
      let d' : TauCeti.DominantWeight (n₁ + n₂) :=
        ⟨fun k ↦ μ (u⁻¹ k) - compactWeylShift (n₁ + n₂) k, strictAnti_sub_shift_antitone_apc hsa⟩
      have huinv : ∀ k, u⁻¹ (u k) = k := fun k ↦ Equiv.symm_apply_apply u k
      have hd₁ : d₁ = endoscopicWeightLeft d' u hu := Subtype.ext <| funext fun i ↦ by
        have h0 := congrFun (endoscopicWeight_shifted_append d' u hu) (Fin.castAdd n₂ i)
        rw [Fin.append_left, Function.comp_apply] at h0
        change (endoscopicWeightLeft d' u hu).1 i + compactWeylShift n₁ i =
          (μ (u⁻¹ (u (Fin.castAdd n₂ i))) - compactWeylShift (n₁ + n₂) (u (Fin.castAdd n₂ i))) +
            compactWeylShift (n₁ + n₂) (u (Fin.castAdd n₂ i)) at h0
        rw [sub_add_cancel, huinv] at h0; dsimp only [μ] at h0
        rw [Fin.append_left] at h0; omega
      have hd₂ : d₂ = endoscopicWeightRight d' u hu := Subtype.ext <| funext fun j ↦ by
        have h0 := congrFun (endoscopicWeight_shifted_append d' u hu) (Fin.natAdd n₁ j)
        rw [Fin.append_right, Function.comp_apply] at h0
        change (endoscopicWeightRight d' u hu).1 j + compactWeylShift n₂ j =
          (μ (u⁻¹ (u (Fin.natAdd n₁ j))) - compactWeylShift (n₁ + n₂) (u (Fin.natAdd n₁ j))) +
            compactWeylShift (n₁ + n₂) (u (Fin.natAdd n₁ j)) at h0
        rw [sub_add_cancel, huinv] at h0; dsimp only [μ] at h0
        rw [Fin.append_right] at h0; omega
      have hne : d ≠ d' := fun heq ↦ hmem u hu (heq ▸ hd₁) (heq ▸ hd₂)
      rw [show endoscopicCharacterLift d₁ d₂ =
          fun θ ↦ ((Equiv.Perm.sign u : ℤ) : ℂ) * compactWeylCharacter d' θ from funext fun θ ↦ by
          rw [hd₁, hd₂, endoscopicCharacterLift_of_endoscopicWeight d' u hu θ, Units.smul_def,
            zsmul_eq_mul],
        weylInner_const_mul_right, weylInner_compactWeylCharacter, ite_eq_right hne, mul_zero]
/-- **Vanishing of Proper Endoscopic Archimedean Transfers for Singular / Separated Packets**. -/
theorem endoscopicTransfer_vanishing_singular_and_separated {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) :
    ((∃ (i : Fin n₁) (j : Fin n₂),
        d₁.1 i + compactWeylShift n₁ i = d₂.1 j + compactWeylShift n₂ j) →
      endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂ = 0 ∧
        endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂ = 0) ∧
    ((∃ i : Fin n₁, ∀ k : Fin (n₁ + n₂),
        d₁.1 i + compactWeylShift n₁ i ≠ d.1 k + compactWeylShift (n₁ + n₂) k) →
      endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂ = 0 ∧
        endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂ = 0) := by
  have hvan : (∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
      ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu)) →
      endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂ = 0 ∧
        endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂ = 0 := fun hnot ↦
    let h := endoscopicPseudocoeffTransfer_spectral_eval d 1 (isShufflePerm_one n₁ n₂) d₁ d₂ hnot
    ⟨h.2.1, h.2.2.2⟩
  refine ⟨fun ⟨i, j, hij⟩ ↦ hvan fun u hu ⟨hL, hR⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ hvan fun u hu ⟨hL, _⟩ ↦ ?_⟩
  · have h1 := congrFun (endoscopicWeight_shifted_append d u hu) (Fin.castAdd n₂ i)
    have h2 := congrFun (endoscopicWeight_shifted_append d u hu) (Fin.natAdd n₁ j)
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply] at h1 h2
    rw [← hL] at h1; rw [← hR] at h2
    exact (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
      (u.injective ((strictAnti_add_compactWeylShift d.antitone).injective
        (h1.symm.trans (hij.trans h2))))
  · have h1 := congrFun (endoscopicWeight_shifted_append d u hu) (Fin.castAdd n₂ i)
    simp only [Fin.append_left, Function.comp_apply] at h1; rw [← hL] at h1
    exact hi (u (Fin.castAdd n₂ i)) h1
/-- Multi-block Adams–Johnson pseudocoefficient conjugation and odd cross-dimension vanishing. -/
theorem adamsJohnsonPseudocoeffTransfer_star_and_odd_cancel {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a)) (θ₁ θ₂ : (a : Fin r) → Fin (m a) → ℝ) :
    adamsJohnsonPseudocoeffTransfer m d θ₁ θ₂ = star (adamsJohnsonTwistedTransfer m d θ₁ θ₂) ∧
      (Odd (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b) → d.dual = d →
        adamsJohnsonPseudocoeffTransfer m d θ₁ θ₁ = 0) := by
  have hstar : ∀ φ₁ φ₂ : (a : Fin r) → Fin (m a) → ℝ,
      adamsJohnsonPseudocoeffTransfer m d φ₁ φ₂ = star (adamsJohnsonTwistedTransfer m d φ₁ φ₂) :=
    fun φ₁ φ₂ ↦ by
      unfold adamsJohnsonPseudocoeffTransfer
      change _ = star (∑ w ∈ (blockShuffleFinset m).attach, (adamsJohnsonSign (m := m) w.1 : ℂ) *
        ∏ a : Fin r, twistedBaseChangeChar _ (φ₁ a) (φ₂ a))
      rw [star_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [star_mul', star_intCast, star_prod]; rfl
  exact ⟨hstar θ₁ θ₂, fun hodd hd ↦ by
    rw [hstar θ₁ θ₁, (adamsJohnsonTwistedTransfer_eulerPoincare_cancel_of_odd_cross hodd hd θ₁).2.2,
      star_zero]⟩
/-- Global archimedean compact pseudocoefficient product over places $v \in V$. -/
@[expose] def globalArchCompactPseudocoeff {V : Type*} [Fintype V] {n : ℕ}
    (d : V → TauCeti.DominantWeight n) (θ : V → Fin n → ℝ) : ℂ :=
  ∏ v : V, compactMatrixPseudocoeff (d v) (θ v)
/-- Global archimedean twisted Lefschetz pseudocoefficient product over places $v \in V$. -/
@[expose] def globalArchTwistedPseudocoeff {V : Type*} [Fintype V] {n : ℕ}
    (d : V → TauCeti.DominantWeight n) (θ₁ θ₂ : V → Fin n → ℝ) : ℂ :=
  ∏ v : V, twistedLefschetzPseudocoeff (d v) (θ₁ v) (θ₂ v)
/-- **Global Archimedean Product Factorization Across $V_\infty(E^+)$**. -/
theorem globalArch_trace_and_endoscopic_factorization {V : Type*} [Fintype V]
    {n n₁ n₂ : ℕ} (d₀ d : V → TauCeti.DominantWeight n)
    (e₀ : V → TauCeti.DominantWeight (n₁ + n₂))
    (e₁ : V → TauCeti.DominantWeight n₁) (e₂ : V → TauCeti.DominantWeight n₂) [Decidable (d₀ = d)] :
    (∏ v : V, compactSpectralTrace (compactMatrixPseudocoeff (d₀ v)) (d v)) =
        (if d₀ = d then 1 else 0) ∧
      (∏ v : V, twistedArchTrace (twistedLefschetzPseudocoeff (d₀ v))
        (twistedBaseChangeChar (d v))) = (if d₀ = d then 1 else 0) ∧
      kottwitzRescale (∏ _v : V, kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂)
          (∏ v : V, endoscopicCompactTrace (endoscopicPseudocoeffTransfer (e₀ v)) (e₁ v) (e₂ v)) =
        kottwitzRescale (∏ _v : V, kottwitzSignDefinite (n₁ + n₂))
          (∏ v : V, weylInner (compactWeylCharacter (e₀ v))
            (endoscopicCharacterLift (e₁ v) (e₂ v))) := by
  have hprod : (∏ v : V, if d₀ v = d v then (1 : ℂ) else 0) = if d₀ = d then 1 else 0 := by
    by_cases h : d₀ = d
    · subst h; simp
    · rw [ite_eq_right h]
      obtain ⟨v, hv⟩ : ∃ v : V, d₀ v ≠ d v := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  refine ⟨by simp_rw [compactSpectralTrace_compactMatrixPseudocoeff]; exact hprod,
    by simp_rw [twistedArchTrace_lefschetz_baseChange]; exact hprod, ?_⟩
  rw [← prod_kottwitzRescale, ← prod_kottwitzRescale]
  exact Finset.prod_congr rfl fun v _ ↦
    (endoscopicPseudocoeffTransfer_spectral_geometric_match (e₀ v) (e₁ v) (e₂ v)).1
/-- **CM Field Archimedean Sign Product Factorization** over $V_\infty(E^+)$. -/
theorem cmField_archPseudocoeff_kottwitzSign_prod
    (E : Type*) [Field E] [NumberField E] (n n₁ n₂ : ℕ) :
    (∏ _v : InfinitePlace (maximalRealSubfield E), kottwitzSignDefinite n) =
        (-1 : ℤˣ) ^ (Fintype.card (InfinitePlace (maximalRealSubfield E)) * (n ^ 2 / 4)) ∧
      (∏ _v : InfinitePlace (maximalRealSubfield E), endoscopicDefiniteSignRatio n₁ n₂) =
        (-1 : ℤˣ) ^ (Fintype.card (InfinitePlace (maximalRealSubfield E)) *
          (quasiSplitUnitaryHalfDim (n₁ + n₂) -
            quasiSplitUnitaryHalfDim n₁ - quasiSplitUnitaryHalfDim n₂)) := by
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, kottwitzSignDefinite_eq,
    endoscopicDefiniteSignRatio_eq_neg_one_pow, ← pow_mul, ← pow_mul, mul_comm (n ^ 2 / 4),
    mul_comm (_ - _ - _)]; exact ⟨rfl, rfl⟩
end EllipticEndoscopicPseudocoefficientTransfer
/-! ### 4. Non-Vanishing on Definite Unitary Automorphic Spectra & Arch-to-Finite Pairing -/
section DefiniteAutomorphicNonVanishingAndHeckePairing
/-- Global definite unitary automorphic trace with $f_{d_0}^{\mathrm{U}(n)}$ inserted at $V$. -/
@[expose] def globalDefiniteArchTrace {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n)
    (h_fin : ι → ℂ) (d₀ : V → TauCeti.DominantWeight n) : ℂ :=
  ∑ i ∈ S, (m i : ℂ) *
    (∏ v : V, compactSpectralTrace (compactMatrixPseudocoeff (d₀ v)) (d i v)) * h_fin i
/-- Global twisted $\mathrm{GL}_n(\mathbb{A}_E)$ trace with $f_{d_0}^{\mathrm{GL}}$ at $V$. -/
@[expose] def globalTwistedArchTrace {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n)
    (h_fin : ι → ℂ) (d₀ : V → TauCeti.DominantWeight n) : ℂ :=
  ∑ i ∈ S, (m i : ℂ) * (∏ v : V, twistedArchTrace (twistedLefschetzPseudocoeff (d₀ v))
    (twistedBaseChangeChar (d i v))) * h_fin i
/-- Positive-definite convolution-square trace ($h_{\mathrm{fin}}(i) = \|c_i\|^2$) at $V$. -/
@[expose] def globalDefiniteConvSqTrace {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n)
    (c : ι → ℂ) (d₀ : V → TauCeti.DominantWeight n) : ℂ :=
  globalDefiniteArchTrace S m d (fun i ↦ ((‖c i‖ ^ 2 : ℝ) : ℂ)) d₀
/-- **Exact Weight-$d_0$ Isotypic Isolation & Twisted Equality**. -/
theorem globalDefiniteArchTrace_eq_filter_and_twisted {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n) (h_fin : ι → ℂ)
    (d₀ : V → TauCeti.DominantWeight n) [DecidablePred (fun i : ι ↦ d i = d₀)] :
    globalDefiniteArchTrace S m d h_fin d₀ =
        ∑ i ∈ S.filter (fun i ↦ d i = d₀), (m i : ℂ) * h_fin i ∧
      globalTwistedArchTrace S m d h_fin d₀ = globalDefiniteArchTrace S m d h_fin d₀ := by
  have hterm : ∀ i : ι, (∏ v : V, compactSpectralTrace (compactMatrixPseudocoeff (d₀ v)) (d i v)) =
      if d i = d₀ then 1 else 0 := fun i ↦ by
    classical
    rw [(globalArch_trace_and_endoscopic_factorization (n₁ := 0) (n₂ := 0) d₀ (d i)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)).1]; by_cases hi : d i = d₀ <;> simp [hi, Ne.symm]
  refine ⟨by unfold globalDefiniteArchTrace; simp_rw [hterm]; rw [Finset.sum_filter]
             exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : d i = d₀ <;> simp [hi],
    Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (congrArg _ <| Finset.prod_congr rfl fun v _ ↦
      by rw [twistedArchTrace_lefschetz_baseChange, compactSpectralTrace_compactMatrixPseudocoeff])
      rfl⟩
/-- **Strict Positivity and Non-Vanishing on Definite Weight-$d_0$ Spectra (Unit Finite Test)**. -/
theorem globalDefiniteArchTrace_one_pos_iff {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n)
    (d₀ : V → TauCeti.DominantWeight n) :
    (globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀).im = 0 ∧
      0 ≤ (globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀).re ∧
      (0 < (globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀).re ↔ ∃ i ∈ S, d i = d₀ ∧ 0 < m i) ∧
      (globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀ ≠ 0 ↔ ∃ i ∈ S, d i = d₀ ∧ 0 < m i) := by
  classical
  rw [show globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀ =
      ((∑ i ∈ S.filter (fun i ↦ d i = d₀), m i : ℕ) : ℂ) from by
        rw [(globalDefiniteArchTrace_eq_filter_and_twisted S m d (fun _ ↦ 1) d₀).1]
        simp [Nat.cast_sum], Complex.natCast_im, Complex.natCast_re]
  have hpos_iff : 0 < ∑ i ∈ S.filter (fun i ↦ d i = d₀), m i ↔ ∃ i ∈ S, d i = d₀ ∧ 0 < m i := by
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]; simp only [Finset.mem_filter,
      and_assoc]
  exact ⟨rfl, Nat.cast_nonneg _, Nat.cast_pos.trans hpos_iff,
    ⟨fun hne ↦ hpos_iff.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne)),
     fun hex ↦ by exact_mod_cast (hpos_iff.mpr hex).ne'⟩⟩
/-- **Strict Positivity on Positive-Definite Finite Convolution-Square Test Functions**. -/
theorem globalDefiniteConvSqTrace_nonneg_and_pos {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n)
    (c : ι → ℂ) (d₀ : V → TauCeti.DominantWeight n) :
    (globalDefiniteConvSqTrace S m d c d₀).im = 0 ∧
      0 ≤ (globalDefiniteConvSqTrace S m d c d₀).re ∧
      (∀ i₀ ∈ S, d i₀ = d₀ → 0 < m i₀ → c i₀ ≠ 0 →
        0 < (globalDefiniteConvSqTrace S m d c d₀).re ∧
          globalDefiniteConvSqTrace S m d c d₀ ≠ 0) := by
  classical
  have hreal : globalDefiniteConvSqTrace S m d c d₀ =
      ((∑ i ∈ S.filter (fun i ↦ d i = d₀), (m i : ℝ) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    unfold globalDefiniteConvSqTrace
    rw [(globalDefiniteArchTrace_eq_filter_and_twisted S m d
      (fun i ↦ ((‖c i‖ ^ 2 : ℝ) : ℂ)) d₀).1, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, Finset.sum_nonneg fun i _ ↦ by positivity, fun i₀ hi₀ hd₀ hm₀ hc₀ ↦ ?_⟩
  have hpos : 0 < ∑ i ∈ S.filter (fun i ↦ d i = d₀), (m i : ℝ) * ‖c i‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hm₀) (sq_pos_of_pos (norm_pos_iff.mpr hc₀)))
      (Finset.single_le_sum (f := fun i ↦ (m i : ℝ) * ‖c i‖ ^ 2) (fun i _ ↦ by positivity)
        (Finset.mem_filter.mpr ⟨hi₀, hd₀⟩))
  exact ⟨hpos, by exact_mod_cast hpos.ne'⟩
/-- Strict positivity of the global archimedean pseudocoefficient at $\theta = 0$. -/
theorem globalArchCompactPseudocoeff_zero_pos {V : Type*} [Fintype V] {n : ℕ}
    (d₀ : V → TauCeti.DominantWeight n) :
    globalArchCompactPseudocoeff d₀ 0 = ((∏ v : V, weylDimRat (d₀ v) : ℚ) : ℂ) ∧
      0 < (globalArchCompactPseudocoeff d₀ 0).re := by
  have heq : globalArchCompactPseudocoeff d₀ 0 = ((∏ v : V, weylDimRat (d₀ v) : ℚ) : ℂ) := by
    unfold globalArchCompactPseudocoeff; simp_rw [Pi.zero_apply, compactMatrixPseudocoeff_zero]
    rw [Rat.cast_prod]
  refine ⟨heq, ?_⟩
  rw [heq, show ((∏ v : V, weylDimRat (d₀ v) : ℚ) : ℂ) =
      (((∏ v : V, weylDimRat (d₀ v) : ℚ) : ℝ) : ℂ) by norm_cast, Complex.ofReal_re]
  exact_mod_cast Finset.prod_pos fun v _ ↦ weylDimRat_pos (d₀ v)
/-- **Arch-to-Finite Unramified Split Hecke Compatibility ($v \notin S_0$)**. -/
theorem globalArch_unramifiedSplitHecke_compat {V W ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (S_fin : Finset W) (m : ι → ℕ) (d : ι → V → TauCeti.DominantWeight n)
    (α : ι → W → Fin n → ℂˣ) (f₁ f₂ : W → GLSatakeAlg n) (d₀ : V → TauCeti.DominantWeight n) :
    globalTwistedArchTrace S m d
        (fun i ↦ ∏ w ∈ S_fin, glSatakePairEvalHom (α i w, fun k ↦ (α i w k)⁻¹)
          (f₁ w ⊗ₜ[ℂ] f₂ w)) d₀ =
      globalDefiniteArchTrace S m d
        (fun i ↦ ∏ w ∈ S_fin, glSatakeEvalHom (α i w)
          (splitBaseChangeHom n (f₁ w ⊗ₜ[ℂ] f₂ w))) d₀ ∧
      (∀ (α₀ : W → Fin n → ℂˣ), (∀ i ∈ S, d i = d₀ → ∀ w ∈ S_fin, α i w = α₀ w) →
        globalDefiniteArchTrace S m d
            (fun i ↦ ∏ w ∈ S_fin, glSatakeEvalHom (α i w)
              (splitBaseChangeHom n (f₁ w ⊗ₜ[ℂ] f₂ w))) d₀ =
          (∏ w ∈ S_fin, glSatakeEvalHom (α₀ w) (splitBaseChangeHom n (f₁ w ⊗ₜ[ℂ] f₂ w))) *
            globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀) := by
  classical
  have hpt : ∀ i, (∏ w ∈ S_fin, glSatakePairEvalHom (α i w, fun k ↦ (α i w k)⁻¹) (f₁ w ⊗ₜ[ℂ] f₂ w))
      = ∏ w ∈ S_fin, glSatakeEvalHom (α i w) (splitBaseChangeHom n (f₁ w ⊗ₜ[ℂ] f₂ w)) := fun i ↦
    Finset.prod_congr rfl fun w _ ↦
      (AlgHom.congr_fun (glSatakeEvalHom_comp_splitBaseChangeHom (α i w)) (f₁ w ⊗ₜ[ℂ] f₂ w)).symm
  refine ⟨by rw [(globalDefiniteArchTrace_eq_filter_and_twisted _ _ _ _ _).2]; simp_rw [hpt],
    fun α₀ hα₀ ↦ ?_⟩
  rw [(globalDefiniteArchTrace_eq_filter_and_twisted S m d _ d₀).1,
    (globalDefiniteArchTrace_eq_filter_and_twisted S m d (fun _ ↦ 1) d₀).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hiS, hid⟩ := Finset.mem_filter.mp hi
  rw [mul_one, mul_comm ((m i : ℂ))]; congr 1
  exact Finset.prod_congr rfl fun w hw ↦ by rw [hα₀ i hiS hid w hw]
/-- **Arch-to-Finite Unramified Inert Hecke Compatibility ($v \notin S_0$)**. -/
theorem globalArch_unramifiedInertHecke_compat {V W ι : Type*} [Fintype V] {n : ℕ}
    {η : ℂˣ} (hη : η ^ 2 = 1) (S : Finset ι) (S_fin : Finset W) (m : ι → ℕ)
    (d : ι → V → TauCeti.DominantWeight n) (z : ι → W → Fin (n / 2) → ℂˣ)
    (f : W → GLSatakeAlg n) (d₀ : V → TauCeti.DominantWeight n) :
    globalTwistedArchTrace S m d
        (fun i ↦ ∏ w ∈ S_fin, glSatakeEvalHom (inertTwistedSatakeTuple η (z i w)) (f w)) d₀ =
      globalDefiniteArchTrace S m d
        (fun i ↦ ∏ w ∈ S_fin, unitarySatakeEvalHom (z i w) (inertBaseChangeHom n η (f w))) d₀ ∧
      globalDefiniteArchTrace S m d
        (fun i ↦ ∏ w ∈ S_fin, unitarySatakeEvalHom (z i w)
          (inertBaseChangeHom n η (glSatakeContragredient n (f w)))) d₀ =
      globalDefiniteArchTrace S m d
        (fun i ↦ ∏ w ∈ S_fin, unitarySatakeEvalHom (z i w) (inertBaseChangeHom n η (f w))) d₀ := by
  classical
  exact ⟨by rw [(globalDefiniteArchTrace_eq_filter_and_twisted _ _ _ _ _).2]
            simp_rw [unitarySatakeEvalHom_inertBaseChangeHom],
    by simp_rw [inertBaseChangeHom_contragredient hη]⟩

end DefiniteAutomorphicNonVanishingAndHeckePairing
/-! ### 5. Concrete Low-Rank Realizations ($n = 1, 2, 3$) and Sharpness Counterexamples -/
section LowRankRealizationsAndSharpness
/-- **Low-Rank Realization ($n = 1$)**: algebraic Hecke character of weight $k \in \mathbb{Z}$. -/
theorem lowRank_n1_pseudocoeff_realization (k : ℤ) (θ : Fin 1 → ℝ) :
    let d : TauCeti.DominantWeight 1 := ⟨fun _ ↦ k, antitone_const⟩
    weylDimRat d = 1 ∧ kottwitzSignDefinite 1 = 1 ∧ twistedLefschetzSign 1 = 1 ∧
      compactMatrixPseudocoeff d θ = Complex.exp (Complex.I * (-k : ℂ) * (θ 0 : ℂ)) ∧
      compactMatrixPseudocoeff d 0 = 1 ∧
      twistedArchTrace (kottwitzTwistedLefschetzPseudocoeff d) (twistedBaseChangeChar d) = 1 := by
  intro d
  have hchar : compactMatrixPseudocoeff d θ = Complex.exp (Complex.I * (-k : ℂ) * (θ 0 : ℂ)) := by
    have h := compactWeylCharacter_const_angle d.dual (θ 0)
    rw [show (fun _ : Fin 1 ↦ θ 0) = θ from funext fun i ↦ by fin_cases i; rfl, weylDimRat_dual,
      weylDimRat_fin_one, Rat.cast_one, mul_one, centralCharExp_dual] at h
    rw [compactMatrixPseudocoeff_eq_char_dual, h]; congr 1; unfold centralCharExp; simp [d]
  have hk1 : kottwitzSignDefinite 1 = 1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have htr := (kottwitzTwistedLefschetz_duality (p := 1) (q := 0) d d).1
  rw [compactSpectralTrace_compactMatrixPseudocoeff, ite_eq_left rfl, hk1,
    kottwitzRescale_one] at htr
  exact ⟨weylDimRat_fin_one d, hk1, (twistedLefschetzSign_eq_kottwitzSignDefinite 1).trans hk1,
    hchar, by rw [compactMatrixPseudocoeff_zero, weylDimRat_fin_one, Rat.cast_one], htr⟩
/-- **Low-Rank Realization ($n = 2$, $\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow
\mathrm{U}(2)$)**: weight $(k_1, k_2)$ with $k_2 \le k_1$. -/
theorem lowRank_n2_pseudocoeff_realization {k₁ k₂ : ℤ} (hk : k₂ ≤ k₁) :
    let d : TauCeti.DominantWeight (1 + 1) :=
      ⟨![k₁, k₂], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hk] at hij ⊢⟩
    weylDimRat d = (k₁ - k₂ + 1 : ℚ) ∧ kottwitzSignDefinite 2 = -1 ∧
      endoscopicDefiniteSignRatio 1 1 = -1 ∧ (shufflePermFinset 1 1).card = 2 ∧
      compactMatrixPseudocoeff d 0 = ((k₁ - k₂ + 1 : ℚ) : ℂ) ∧
      twistedArchTrace (kottwitzTwistedLefschetzPseudocoeff d) (twistedBaseChangeChar d) = -1 ∧
      endoscopicCompactTrace (endoscopicPseudocoeffTransfer d)
        (endoscopicWeightLeft d 1 (isShufflePerm_one 1 1))
        (endoscopicWeightRight d 1 (isShufflePerm_one 1 1)) = -1 := by
  intro d
  have hdim : weylDimRat d = (k₁ - k₂ + 1 : ℚ) := by simpa [d] using weylDimRat_fin_two d
  have hk2 : kottwitzSignDefinite 2 = -1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have hk1 : kottwitzSignDefinite 1 = 1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have htr := (kottwitzTwistedLefschetz_duality (p := 1) (q := 1) d d).1
  rw [compactSpectralTrace_compactMatrixPseudocoeff, ite_eq_left rfl, hk2,
    kottwitzRescale_neg_one] at htr
  have hendo := (endoscopicPseudocoeffTransfer_spectral_geometric_match d
    (endoscopicWeightLeft d 1 (isShufflePerm_one 1 1))
    (endoscopicWeightRight d 1 (isShufflePerm_one 1 1))).1
  rw [hk1, one_mul, kottwitzRescale_one, show kottwitzSignDefinite (1 + 1) = -1 from hk2,
    kottwitzRescale_neg_one, show endoscopicCharacterLift _ _ = compactWeylCharacter d from
      funext fun θ ↦ by rw [endoscopicCharacterLift_of_endoscopicWeight d 1 _ θ, map_one, one_smul],
    weylInner_compactWeylCharacter, ite_eq_left rfl] at hendo
  exact ⟨hdim, hk2, endoscopicDefiniteSignRatio_low_rank_values.1, shufflePermFinset_one_one.2.1,
    by rw [compactMatrixPseudocoeff_zero, hdim], htr, hendo⟩
/-- **Low-Rank Realization ($n = 3$, Rogawski $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow
\mathrm{U}(3)$)**. -/
theorem lowRank_n3_rogawski_realization (d : TauCeti.DominantWeight (2 + 1)) :
    kottwitzSignDefinite 3 = 1 ∧ kottwitzSignDefinite 2 = -1 ∧
      endoscopicDefiniteSignRatio 2 1 = -1 ∧ (shufflePermFinset 2 1).card = 3 ∧
      weylDimRat d =
        ((d.1 0 : ℚ) - (d.1 1 : ℚ) + 1) * ((d.1 1 : ℚ) - (d.1 2 : ℚ) + 1) *
          ((d.1 0 : ℚ) - (d.1 2 : ℚ) + 2) / 2 ∧
      endoscopicCompactTrace (endoscopicPseudocoeffTransfer d)
        (endoscopicWeightLeft d 1 (isShufflePerm_one 2 1))
        (endoscopicWeightRight d 1 (isShufflePerm_one 2 1)) = -1 := by
  have hk3 : kottwitzSignDefinite 3 = 1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have hk2 : kottwitzSignDefinite 2 = -1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have hk1 : kottwitzSignDefinite 1 = 1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have hr21 : endoscopicDefiniteSignRatio 2 1 = -1 :=
    (endoscopicDefiniteSignRatio_comm 2 1).trans endoscopicDefiniteSignRatio_low_rank_values.2.1
  have hendo := (endoscopicPseudocoeffTransfer_spectral_geometric_match d
    (endoscopicWeightLeft d 1 (isShufflePerm_one 2 1))
    (endoscopicWeightRight d 1 (isShufflePerm_one 2 1))).1
  rw [hk2, hk1, mul_one, kottwitzRescale_neg_one, show kottwitzSignDefinite (2 + 1) = 1 from hk3,
    kottwitzRescale_one, show endoscopicCharacterLift _ _ = compactWeylCharacter d from
      funext fun θ ↦ by rw [endoscopicCharacterLift_of_endoscopicWeight d 1 _ θ, map_one, one_smul],
    weylInner_compactWeylCharacter, ite_eq_left rfl] at hendo
  exact ⟨hk3, hk2, hr21, shufflePermFinset_two_one.2.1, weylDimRat_fin_three d,
    neg_eq_iff_eq_neg.mp hendo⟩
/-- **Sharpness Counterexample 1 (Non-Regular Weight Collision)**. -/
theorem sharpness_nonregular_weight_collision :
    ∃ (d₁ d₂ : TauCeti.DominantWeight 1),
      d₁.1 0 + compactWeylShift 1 0 = d₂.1 0 + compactWeylShift 1 0 ∧
      (∀ θ : Fin (1 + 1) → ℝ, endoscopicCharacterLift d₁ d₂ θ = 0) ∧
      (∀ d : TauCeti.DominantWeight (1 + 1),
        endoscopicCompactTrace (endoscopicPseudocoeffTransfer d) d₁ d₂ = 0 ∧
          endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂ = 0) :=
  ⟨0, 0, rfl, fun θ ↦ endoscopicCharacterLift_eq_zero_of_collision ⟨0, 0, rfl⟩ θ,
    fun d ↦ (endoscopicTransfer_vanishing_singular_and_separated d 0 0).1 ⟨0, 0, rfl⟩⟩
/-- **Sharpness Counterexample 2 (Wrong Kottwitz Sign for $\mathrm{U}(2)$)**. -/
theorem sharpness_wrong_kottwitz_sign_u2 :
    kottwitzSignDefinite 2 ≠ 1 ∧
      compactSpectralTrace (compactMatrixPseudocoeff (0 : TauCeti.DominantWeight (1 + 1))) 0 ≠
        stablePseudocoeffTrace (0 : TauCeti.DominantWeight (1 + 1)) 0 ∧
      endoscopicDefiniteSignRatio 1 1 ≠ 1 := by
  have hk2 : kottwitzSignDefinite 2 = -1 := by rw [kottwitzSignDefinite_eq]; norm_num
  have hr11 : endoscopicDefiniteSignRatio 1 1 = -1 := endoscopicDefiniteSignRatio_low_rank_values.1
  refine ⟨by rw [hk2]; intro h; exact absurd (congrArg Units.val h) (by norm_num), ?_,
    by rw [hr11]; intro h; exact absurd (congrArg Units.val h) (by norm_num)⟩
  rw [compactSpectralTrace_compactMatrixPseudocoeff, stablePseudocoeffTrace_eq_ite,
    ite_eq_left rfl, ite_eq_left rfl]; norm_num
/-- **Sharpness Counterexample 3 (Non-Conjugate-Self-Dual Representation Annihilated)**. -/
theorem sharpness_non_conjSelfDual_annihilated :
    ∃ d₁ d₂ : TauCeti.DominantWeight 1, d₁ ≠ d₂ ∧
      let ρ₁₂ := outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂))
      let ρ₂₁ := outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))
      (¬ ∃ I : (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)) ≃ₗ[ℂ]
          (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)),
        IsLinearEquivTwistedIntertwiner ρ₁₂ (circleTorusSwapContraAut 1) I) ∧
      twistedArchTrace (twistedLefschetzPseudocoeff d₁) (fun θ₁ θ₂ ↦
        twistedTraceChar (directSumRep ρ₁₂ ρ₂₁) (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap
          (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))) = 0 ∧
      twistedArchTrace (twistedLefschetzPseudocoeff d₁) (twistedBaseChangeChar d₁) = 1 := by
  let d₁ : TauCeti.DominantWeight 1 := ⟨fun _ ↦ 1, antitone_const⟩
  let d₂ : TauCeti.DominantWeight 1 := ⟨fun _ ↦ 0, antitone_const⟩
  have hne : d₁ ≠ d₂ := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; norm_num [d₁, d₂] at h0
  exact ⟨d₁, d₂, hne, not_exists_linearEquivTwistedIntertwiner_of_ne hne,
    twistedArchTrace_nonSelfDual_induced_eq_zero _ d₁ d₂,
    by rw [twistedArchTrace_lefschetz_baseChange, ite_eq_left rfl]⟩
/-- **Sharpness Counterexample 4 (Dropping Adams–Johnson Shuffle Sign)**. -/
theorem sharpness_drop_adamsJohnson_shuffle_sign :
    let d : TauCeti.DominantWeight (1 + 1) := 0
    let unsignedSum : ℂ := ∑ w ∈ (shufflePermFinset 1 1).attach,
      compactMatrixPseudocoeff
        (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2)) 0 *
      compactMatrixPseudocoeff
        (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)) 0
    endoscopicPseudocoeffTransfer d 0 0 = 0 ∧ unsignedSum = 2 ∧
      unsignedSum ≠ endoscopicPseudocoeffTransfer d 0 0 := by
  intro d unsignedSum
  have h0 : endoscopicPseudocoeffTransfer d 0 0 = 0 := by
    rw [(endoscopicPseudocoeffTransfer_eq_star_and_cross d 0 0).2]
    have hcv : endoscopicCrossVandermonde (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
      have h := endoscopicCharacterTransfer_eq_crossVandermonde_mul d 0 0
      rw [(endoscopicCharacterTransfer_one_one d 0 0).1,
        show Fin.append (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 from funext fun k ↦ by
          fin_cases k <;> rfl, compactWeylCharacter_zero_eq_weylDimRat, weylDimRat_zero,
        Rat.cast_one, mul_one] at h; simpa [d] using h.symm
    rw [hcv, star_zero, zero_mul, kottwitzRescale_eq_mul_apc, mul_zero]
  have h2 : unsignedSum = 2 := by
    dsimp only [unsignedSum]; simp_rw [compactMatrixPseudocoeff_zero, weylDimRat_fin_one,
      Rat.cast_one, mul_one, Finset.sum_const, Finset.card_attach, shufflePermFinset_one_one.2.1]
    norm_num
  exact ⟨h0, h2, by rw [h0, h2]; norm_num⟩
/-- **Sharpness Counterexample 5 (Signed Finite Hecke Cancellation vs Positive Non-Vanishing)**. -/
theorem sharpness_signed_finite_hecke_cancellation :
    let d₀ : Fin 1 → TauCeti.DominantWeight 1 := fun _ ↦ 0
    let S : Finset (Fin 2) := Finset.univ
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let d : Fin 2 → Fin 1 → TauCeti.DominantWeight 1 := fun _ ↦ d₀
    let h_signed : Fin 2 → ℂ := ![1, -1]
    (∃ i ∈ S, d i = d₀ ∧ 0 < m i) ∧
      globalDefiniteArchTrace S m d h_signed d₀ = 0 ∧
      globalDefiniteArchTrace S m d (fun _ ↦ 1) d₀ = 2 := by
  classical
  intro d₀ S m d h_signed
  refine ⟨⟨0, Finset.mem_univ 0, rfl, Nat.one_pos⟩, ?_, ?_⟩
  · rw [(globalDefiniteArchTrace_eq_filter_and_twisted S m d h_signed d₀).1,
      Finset.filter_true_of_mem (fun _ _ ↦ rfl), Fin.sum_univ_two]; simp [m, h_signed]
  · rw [(globalDefiniteArchTrace_eq_filter_and_twisted S m d (fun _ ↦ 1) d₀).1,
      Finset.filter_true_of_mem (fun _ _ ↦ rfl), Fin.sum_univ_two]; norm_num [m]

end LowRankRealizationsAndSharpness
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
