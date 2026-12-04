/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SphericalSatake.CartanTranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schubert Representatives and Bijection for Minuscule Spherical Hecke Cosets

Building on `PaperLib.NumberTheory.Automorphic.SphericalSatake.CartanTranspose`, this module
establishes for arbitrary rank $n \in \mathbb{N}$ at every finite place $v$ of a number field $F$,
under standard Lean axioms:

1. **Permutation matrices, indicator coweights, and Schubert root pairs**: `permGL`, `permGL_def`,
   `coe_permGL_apply`, `permGL_mem_localHyperspecialSubgroup`, `indicatorCoweight`,
   `indicatorCoweight_apply`, `weylTwoRhoExponent`, `weylTwoRhoExponent_eq_sum_lt`,
   `schubertRootPairs`, `mem_schubertRootPairs`, and `two_mul_card_schubertRootPairs`.
2. **Grassmannian and Hermite row-echelon Schubert bijection for spherical Hecke cosets**:
   `schubertCosetRep`, `schubertCoset_injective`, `schubertCosetEquiv`,
   `schubertCosetEquiv_apply`, `finite_sphericalDoubleCosetQuotient`, and
   `natCard_sphericalDoubleCosetQuotient_self`.

## Main declarations

- `PaperLib.NumberTheory.Automorphic.SphericalSatake.permGL`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.permGL_mem_localHyperspecialSubgroup`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.indicatorCoweight`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.weylTwoRhoExponent`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.schubertRootPairs`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.two_mul_card_schubertRootPairs`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.schubertCosetEquiv`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.finite_sphericalDoubleCosetQuotient`
-/

public noncomputable section

open PaperLib.AutomorphicForm IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open ValuativeRel
open scoped BigOperators MatrixGroups NNReal NumberField WithZero

namespace PaperLib.NumberTheory.Automorphic.SphericalSatake

/-! ### 1. Permutation Matrices, Indicator Coweights, and Schubert Root Pairs -/

section PermAndSchubertRoots

/-- Permutation matrix in `GL (Fin n) R` attached to `σ : Equiv.Perm (Fin n)`, acting on rows via
`(permGL σ * M) i j = M (σ i) j` and on columns via `(M * (permGL σ)⁻¹) i j = M i (σ j)`. -/
@[expose]
def permGL {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  inv := Matrix.of fun i j ↦ if j = σ.symm i then 1 else 0
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]
    · exact fun k _ hk ↦ by simp [hk]
    · exact fun h ↦ False.elim (h (Finset.mem_univ (σ i)))
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [Matrix.one_apply, eq_comm]
    · exact fun k _ hk ↦ by simp [hk]
    · exact fun h ↦ False.elim (h (Finset.mem_univ (σ.symm i)))

/-- Underlying matrix of `permGL σ`. -/
theorem permGL_def {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permGL σ : GL (Fin n) R).val = Matrix.of (fun i j ↦ if j = σ i then 1 else 0) :=
  rfl

/-- Matrix entry evaluation of `permGL σ`. -/
@[simp, grind =]
theorem coe_permGL_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    (permGL σ : GL (Fin n) R).val i j = if j = σ i then 1 else 0 :=
  rfl

private lemma coe_permGL_inv_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    ((permGL σ : GL (Fin n) R)⁻¹).val i j = if j = σ.symm i then 1 else 0 :=
  rfl

private lemma permGL_mul_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((permGL σ : GL (Fin n) R).val * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [coe_permGL_apply]
  · exact fun k _ hk ↦ by simp [coe_permGL_apply, hk]
  · exact fun h ↦ False.elim (h (Finset.mem_univ (σ i)))

private lemma mul_permGL_inv_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * ((permGL σ : GL (Fin n) R)⁻¹).val) i j = M i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [coe_permGL_inv_apply]
  · intro k _ hk
    have hne : j ≠ σ.symm k := fun h ↦ hk (by rw [h, Equiv.apply_symm_apply])
    simp [coe_permGL_inv_apply, hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ (σ j)))

/-- Permutation matrices belong to `localHyperspecialSubgroup F n v`. -/
theorem permGL_mem_localHyperspecialSubgroup {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (σ : Equiv.Perm (Fin n)) :
    permGL σ ∈ localHyperspecialSubgroup F n v := by
  have hent : ∀ (τ : Equiv.Perm (Fin n)) (i j : Fin n),
      (if j = τ i then (1 : v.adicCompletion F) else 0) ∈ v.adicCompletionIntegers F :=
    fun τ i j ↦ by
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  exact mem_localHyperspecialSubgroup_iff_entries.mpr ⟨hent σ, hent σ.symm⟩

/-- Indicator coweight `1_I : Fin n → ℤ` taking value `1` on `I` and `0` outside `I`. -/
@[expose]
def indicatorCoweight {n : ℕ} (I : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ I then 1 else 0

/-- Evaluation of `indicatorCoweight I` at an index `i`. -/
@[simp]
theorem indicatorCoweight_apply {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    indicatorCoweight I i = if i ∈ I then 1 else 0 :=
  rfl

/-- The Weyl $2\rho$-pairing $\langle 2\rho, \lambda \rangle = \sum_{i = 0}^{n - 1}
(n - 1 - 2i)\lambda_i$ governing the Borel half-modulus $\delta_B^{1/2}(\varpi^\lambda)$. -/
@[expose]
def weylTwoRhoExponent {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- Positive-root sum formula for the Weyl $2\rho$-exponent:
$\langle 2\rho, \lambda \rangle = \sum_{i < j} (\lambda_i - \lambda_j)$. -/
theorem weylTwoRhoExponent_eq_sum_lt {n : ℕ} (lam : Fin n → ℤ) :
    weylTwoRhoExponent lam =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (lam p.1 - lam p.2) := by
  have hIoi (i : Fin n) : (Finset.univ.filter fun j : Fin n ↦ i < j) = Finset.Ioi i :=
    Finset.ext fun _ ↦ by simp
  have hIio (i : Fin n) : (Finset.univ.filter fun k : Fin n ↦ k < i) = Finset.Iio i :=
    Finset.ext fun _ ↦ by simp
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), lam p.1) =
      ∑ i : Fin n, (((Finset.Ioi i).card : ℕ) : ℤ) * lam i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite, hIoi i]
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), lam p.2) =
      ∑ i : Fin n, (((Finset.Iio i).card : ℕ) : ℤ) * lam i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite, hIio i]
  rw [h1, h2, ← Finset.sum_sub_distrib, weylTwoRhoExponent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.card_Ioi, Fin.card_Iio,
    show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) from by
      have := i.isLt
      omega]
  ring

/-- Positive root pairs `(i, j)` (`i < j`) inverted by the minuscule coweight `1_I`, namely
`i ∈ I` and `j ∉ I`. -/
@[expose]
def schubertRootPairs {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I

/-- Membership characterization for `schubertRootPairs I`. -/
@[simp, grind =]
theorem mem_schubertRootPairs {n : ℕ} {I : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ schubertRootPairs I ↔ p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I := by
  simp [schubertRootPairs]

/-- **Minuscule Schubert Cell Dimension Formula**: for every subset $I \subseteq \mathrm{Fin}\,n$ of
cardinality $r$, $2 |\Phi^+(I)| = r(n - r) + \langle 2\rho, \mathbf{1}_I \rangle$. -/
theorem two_mul_card_schubertRootPairs {n r : ℕ} {I : Finset (Fin n)} (hI : I.card = r) :
    2 * ((schubertRootPairs I).card : ℤ) =
      (r : ℤ) * ((n - r : ℕ) : ℤ) + weylTwoRhoExponent (indicatorCoweight I) := by
  let anti : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ∉ I ∧ p.2 ∈ I
  have hprod_card : (I ×ˢ (Finset.univ \ I)).card = r * (n - r) := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin, hI]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := I ×ˢ (Finset.univ \ I)) (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hf_pos : (I ×ˢ (Finset.univ \ I)).filter (fun p : Fin n × Fin n ↦ p.1 < p.2) =
      schubertRootPairs I := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_schubertRootPairs]
    tauto
  have hf_neg : ((I ×ˢ (Finset.univ \ I)).filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)).card =
      anti.card := by
    have hmap : ((I ×ˢ (Finset.univ \ I)).filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)).map
        (Equiv.prodComm (Fin n) (Fin n)).toEmbedding = anti := by
      ext ⟨a, b⟩
      simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.coe_prodComm, Prod.swap_prod_mk,
        Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, anti]
      exact ⟨fun ⟨⟨hb, ha⟩, hnlt⟩ ↦ ⟨lt_of_le_of_ne (not_lt.mp hnlt)
        (fun h ↦ ha (h.symm ▸ hb)), ha, hb⟩, fun ⟨hab, ha, hb⟩ ↦ ⟨⟨hb, ha⟩, lt_asymm hab⟩⟩
    rw [← hmap, Finset.card_map]
  rw [hf_pos, hf_neg, hprod_card] at hpart
  have hrho : weylTwoRhoExponent (indicatorCoweight I) =
      ((schubertRootPairs I).card : ℤ) - (anti.card : ℤ) := by
    rw [weylTwoRhoExponent_eq_sum_lt]
    have hsplit : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        indicatorCoweight I p.1 - indicatorCoweight I p.2 =
          (if p ∈ schubertRootPairs I then (1 : ℤ) else 0) -
            (if p ∈ anti then (1 : ℤ) else 0) := fun p hp ↦ by
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [indicatorCoweight_apply, indicatorCoweight_apply]
      by_cases h1 : p.1 ∈ I
      · by_cases h2 : p.2 ∈ I
        · simp [schubertRootPairs, anti, hlt, h1, h2]
        · simp [schubertRootPairs, anti, hlt, h1, h2]
      · by_cases h2 : p.2 ∈ I
        · simp [schubertRootPairs, anti, hlt, h1, h2]
        · simp [schubertRootPairs, anti, hlt, h1, h2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
    have hf1 : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).filter
        (· ∈ schubertRootPairs I) = schubertRootPairs I :=
      Finset.ext fun p ↦ by simp [schubertRootPairs]
    have hf2 : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).filter
        (· ∈ anti) = anti :=
      Finset.ext fun p ↦ by simp [anti]
    rw [hf1, hf2]
    simp
  have hcast : ((schubertRootPairs I).card : ℤ) + (anti.card : ℤ) =
      (r : ℤ) * ((n - r : ℕ) : ℤ) := by exact_mod_cast hpart
  linarith [hcast, hrho]

end PermAndSchubertRoots

/-! ### 2. Grassmannian and Hermite Schubert Representatives for Spherical Hecke Cosets -/

section SchubertBijection

variable {F : Type*} [Field F] [NumberField F]

private local instance instFiniteQuotientAsIdeal (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  finite_quotient_asIdeal v

private local instance instFintypeQuotientAsIdeal (v : HeightOneSpectrum (𝓞 F)) :
    Fintype (𝓞 F ⧸ v.asIdeal) :=
  Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)

private lemma norm_uniformizer_eq_inv_absNorm {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) :
    ‖(ϖ : v.adicCompletion F)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  have hv1 : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  rw [NumberField.FinitePlace.norm_def, hv1]
  have hnn : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (WithZero.exp (-1 : ℤ)) = (Ideal.absNorm v.asIdeal : ℝ≥0) ^ (-1 : ℤ) :=
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero
  rw [hnn, _root_.zpow_neg_one]
  exact NNReal.coe_inv (Ideal.absNorm v.asIdeal : ℝ≥0)

private lemma norm_det_of_mem_localHyperspecialSubgroup {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {k : GL (Fin n) (v.adicCompletion F)} (hk : k ∈ localHyperspecialSubgroup F n v) :
    ‖k.val.det‖ = 1 := by
  obtain ⟨_, u, hu⟩ := mem_localHyperspecial_iff_entries_and_det.mp hk
  have hu_le : ‖(u.1 : v.adicCompletion F)‖ ≤ 1 := by
    rw [NumberField.FinitePlace.norm_def]
    have hv : Valued.v (u.1 : v.adicCompletion F) ≤ 1 := u.1.2
    exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hv
  have huinv_le : ‖((u⁻¹).1 : v.adicCompletion F)‖ ≤ 1 := by
    rw [NumberField.FinitePlace.norm_def]
    have hv : Valued.v ((u⁻¹).1 : v.adicCompletion F) ≤ 1 := (u⁻¹).1.2
    exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hv
  have hprod : ‖(u.1 : v.adicCompletion F)‖ * ‖((u⁻¹).1 : v.adicCompletion F)‖ = 1 := by
    rw [← norm_mul, show (u.1 : v.adicCompletion F) * ((u⁻¹).1 : v.adicCompletion F) = 1 from
      congrArg Subtype.val (Units.mul_inv u), norm_one]
  rw [← hu]
  nlinarith [norm_nonneg (u.1 : v.adicCompletion F)]

private lemma fundamentalCoweightDiag_eq_localCoweightDiag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) :
    fundamentalCoweightDiag (n := n) ϖ r =
      localCoweightDiag ϖ (indicatorCoweight (Finset.univ.filter fun i : Fin n ↦ i.1 < r)) := by
  apply Units.ext
  rw [coe_fundamentalCoweightDiag, coe_localCoweightDiag]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, indicatorCoweight_apply]
    by_cases hir : i.1 < r
    · have hmem : i ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir⟩
      simp [hir, hmem]
    · have hnmem : i ∉ Finset.univ.filter (fun x : Fin n ↦ x.1 < r) := by simp [hir]
      simp [hir, hnmem]
  · simp [Matrix.diagonal_apply_ne _ hij]

private def residueLift (v : HeightOneSpectrum (𝓞 F)) (q : 𝓞 F ⧸ v.asIdeal) :
    v.adicCompletionIntegers F :=
  @ite _ (q = 0) (Classical.dec _) 0
    (Classical.choose (Ideal.Quotient.mk_surjective
      (I := IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
      (v.residueFieldEquivAdicCompletionIntegers (K := F) q)))

private lemma mk_residueLift (v : HeightOneSpectrum (𝓞 F)) (q : 𝓞 F ⧸ v.asIdeal) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) (residueLift v q) =
      v.residueFieldEquivAdicCompletionIntegers (K := F) q := by
  classical
  dsimp only [residueLift]
  split_ifs with hq
  · subst hq
    simp
  · exact Classical.choose_spec (Ideal.Quotient.mk_surjective _)

private lemma div_sub_residueLift_mem_integers {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (x : v.adicCompletionIntegers F) :
    let q : 𝓞 F ⧸ v.asIdeal :=
      (v.residueFieldEquivAdicCompletionIntegers (K := F)).symm
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) x)
    (ϖ : v.adicCompletion F)⁻¹ *
      ((x : v.adicCompletion F) - (residueLift v q : v.adicCompletion F)) ∈
      v.adicCompletionIntegers F := by
  intro q
  have hmem_max : x - residueLift v q ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_residueLift, RingEquiv.apply_symm_apply,
      sub_self]
  exact (mem_maximalIdeal_adicCompletionIntegers_iff hϖ (x - residueLift v q)).mp hmem_max

private def schubertNilpotentMat {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
  Matrix.of fun i j ↦
    if hp : (i, j) ∈ schubertRootPairs I then
      (residueLift v (c ⟨(i, j), hp⟩) : v.adicCompletion F)
    else 0

private lemma schubertNilpotentMat_mul_eq_zero {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (I : Finset (Fin n)) (c₁ c₂ : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    schubertNilpotentMat v I c₁ * schubertNilpotentMat v I c₂ = 0 :=
  Matrix.ext fun i k ↦ by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [schubertNilpotentMat, Matrix.of_apply]
    split_ifs with h1 h2
    · exact False.elim ((mem_schubertRootPairs.mp h1).2.2 (mem_schubertRootPairs.mp h2).2.1)
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

private lemma schubertNilpotentMat_mul_diag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    schubertNilpotentMat v I c *
        Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ indicatorCoweight I i) =
      schubertNilpotentMat v I c :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_diagonal]
    dsimp only [schubertNilpotentMat, Matrix.of_apply]
    split_ifs with hp
    · simp [indicatorCoweight_apply, (mem_schubertRootPairs.mp hp).2.2]
    · simp

private lemma diag_inv_mul_schubertNilpotentMat {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ (-indicatorCoweight I i)) *
        schubertNilpotentMat v I c =
      ((ϖ : v.adicCompletion F)⁻¹) • schubertNilpotentMat v I c :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    dsimp only [schubertNilpotentMat, Matrix.of_apply]
    split_ifs with hp
    · simp [indicatorCoweight_apply, (mem_schubertRootPairs.mp hp).2.1]
    · simp

private def schubertUnipotentGL {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    GL (Fin n) (v.adicCompletion F) where
  val := 1 + schubertNilpotentMat v I c
  inv := 1 - schubertNilpotentMat v I c
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, schubertNilpotentMat_mul_eq_zero, sub_zero,
      sub_add_cancel]
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, schubertNilpotentMat_mul_eq_zero, add_zero,
      add_sub_cancel_right]

private lemma schubertUnipotentGL_mem_upperUnipotent {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (I : Finset (Fin n)) (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    schubertUnipotentGL v I c ∈ upperUnipotent n (v.adicCompletion F) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · change (1 + schubertNilpotentMat v I c) i i = 1
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    dsimp only [schubertNilpotentMat, Matrix.of_apply]
    split_ifs with hp
    · exact False.elim (lt_irrefl i (mem_schubertRootPairs.mp hp).1)
    · exact add_zero 1
  · change (1 + schubertNilpotentMat v I c) i j = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij)]
    dsimp only [schubertNilpotentMat, Matrix.of_apply]
    split_ifs with hp
    · exact False.elim (lt_asymm hij (mem_schubertRootPairs.mp hp).1)
    · exact add_zero 0

private lemma schubertUnipotentGL_mem_localHyperspecialSubgroup {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    schubertUnipotentGL v I c ∈ localHyperspecialSubgroup F n v := by
  refine (upperUnipotent_mem_localHyperspecial_iff
    ⟨schubertUnipotentGL v I c, schubertUnipotentGL_mem_upperUnipotent v I c⟩).mpr fun i j ↦ ?_
  change (1 + schubertNilpotentMat v I c) i j ∈ v.adicCompletionIntegers F
  rw [Matrix.add_apply]
  refine add_mem ?_ ?_
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · dsimp only [schubertNilpotentMat, Matrix.of_apply]
    split_ifs with hp
    · exact (residueLift v (c ⟨(i, j), hp⟩)).2
    · exact zero_mem _

private lemma card_filter_lt_eq {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card = r := by
  have hmap : (Finset.univ.filter fun i : Fin n ↦ i.1 < r) =
      (Finset.range r).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hr⟩,
          fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    exact ⟨fun hi ↦ ⟨⟨i.1, Finset.mem_range.mpr hi⟩, rfl⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ Finset.mem_range.mp x.2⟩
  rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]

private def permOfCardEq {n r : ℕ} (hr : r ≤ n) (I : Finset (Fin n)) (hI : I.card = r) :
    Equiv.Perm (Fin n) :=
  let initSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < r
  let hcard_init : initSet.card = r := card_filter_lt_eq hr
  let e₁ : I ≃ initSet := Finset.equivOfCardEq (hI.trans hcard_init.symm)
  let e₂ : (Finset.univ \ I : Finset (Fin n)) ≃ (Finset.univ \ initSet : Finset (Fin n)) :=
    Finset.equivOfCardEq (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),
        Finset.card_sdiff_of_subset (Finset.subset_univ initSet), hI, hcard_init])
  { toFun := fun i ↦
      if hi : i ∈ I then (e₁ ⟨i, hi⟩).1
      else (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
    invFun := fun j ↦
      if hj : j ∈ initSet then (e₁.symm ⟨j, hj⟩).1
      else (e₂.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
    left_inv := fun i ↦ by
      by_cases hi : i ∈ I
      · simp [hi, (e₁ ⟨i, hi⟩).2]
      · have hmem : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        simp [hi, (Finset.mem_sdiff.mp (e₂ ⟨i, hmem⟩).2).2]
    right_inv := fun j ↦ by
      by_cases hj : j ∈ initSet
      · simp [hj, (e₁.symm ⟨j, hj⟩).2]
      · have hmem : j ∈ Finset.univ \ initSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        simp [hj, (Finset.mem_sdiff.mp (e₂.symm ⟨j, hmem⟩).2).2] }

private lemma permOfCardEq_lt_iff {n r : ℕ} (hr : r ≤ n) (I : Finset (Fin n)) (hI : I.card = r)
    (i : Fin n) :
    (permOfCardEq hr I hI i).1 < r ↔ i ∈ I := by
  let initSet : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < r
  have hcard_init : initSet.card = r := card_filter_lt_eq hr
  have hcard_compl : (Finset.univ \ I : Finset (Fin n)).card =
      (Finset.univ \ initSet : Finset (Fin n)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_sdiff_of_subset (Finset.subset_univ initSet), hI, hcard_init]
  change (if hi : i ∈ I then (Finset.equivOfCardEq (hI.trans hcard_init.symm) ⟨i, hi⟩).1
    else (Finset.equivOfCardEq hcard_compl
      ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1).1 < r ↔ i ∈ I
  split_ifs with hi
  · exact ⟨fun _ ↦ hi, fun _ ↦
      (Finset.mem_filter.mp (Finset.equivOfCardEq (hI.trans hcard_init.symm) ⟨i, hi⟩).2).2⟩
  · refine ⟨fun hlt ↦ False.elim ?_, fun h ↦ False.elim (hi h)⟩
    have hmem := (Finset.equivOfCardEq hcard_compl
      ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)

private lemma permGL_conj_fundamentalCoweightDiag {n r : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (hr : r ≤ n) (I : Finset (Fin n)) (hI : I.card = r) :
    permGL (permOfCardEq hr I hI) * fundamentalCoweightDiag (n := n) ϖ r *
        (permGL (permOfCardEq hr I hI))⁻¹ =
      localCoweightDiag ϖ (indicatorCoweight I) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [Units.val_mul, Units.val_mul, mul_permGL_inv_apply, permGL_mul_apply,
    coe_fundamentalCoweightDiag, coe_localCoweightDiag]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, indicatorCoweight_apply]
    by_cases hi : i ∈ I
    · simp [hi, (permOfCardEq_lt_iff hr I hI i).mpr hi]
    · simp [hi, show ¬ (permOfCardEq hr I hI i).1 < r from
        fun h ↦ hi ((permOfCardEq_lt_iff hr I hI i).mp h)]
  · have hσ : permOfCardEq hr I hI i ≠ permOfCardEq hr I hI j :=
      fun h ↦ hij ((permOfCardEq hr I hI).injective h)
    rw [Matrix.diagonal_apply_ne _ hσ, Matrix.diagonal_apply_ne _ hij]

/-- Canonical Grassmannian and Hermite row-echelon Schubert representative in
`localHyperspecialSubgroup F n v` for the spherical double-coset quotient
`localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r`. -/
def schubertCosetRep {n r : ℕ} (v : HeightOneSpectrum (𝓞 F)) (hr : r ≤ n)
    (I : {I : Finset (Fin n) // I.card = r})
    (c : schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal)) :
    localHyperspecialSubgroup F n v :=
  ⟨schubertUnipotentGL v I.1 c * permGL (permOfCardEq hr I.1 I.2),
    Subgroup.mul_mem _ (schubertUnipotentGL_mem_localHyperspecialSubgroup v I.1 c)
      (permGL_mem_localHyperspecialSubgroup v _)⟩

private lemma schubertCosetRep_mul_fundamentalCoweightDiag {n r : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (hr : r ≤ n)
    (I : {I : Finset (Fin n) // I.card = r})
    (c : schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal)) :
    (schubertCosetRep v hr I c).1 * fundamentalCoweightDiag (n := n) ϖ r =
      schubertUnipotentGL v I.1 c * localCoweightDiag ϖ (indicatorCoweight I.1) *
        permGL (permOfCardEq hr I.1 I.2) := by
  have hrep : (schubertCosetRep v hr I c).1 =
      schubertUnipotentGL v I.1 c * permGL (permOfCardEq hr I.1 I.2) := rfl
  rw [hrep]
  have hconj := permGL_conj_fundamentalCoweightDiag ϖ hr I.1 I.2
  calc
    schubertUnipotentGL v I.1 c * permGL (permOfCardEq hr I.1 I.2) *
        fundamentalCoweightDiag (n := n) ϖ r
        = schubertUnipotentGL v I.1 c *
            (permGL (permOfCardEq hr I.1 I.2) * fundamentalCoweightDiag (n := n) ϖ r *
              (permGL (permOfCardEq hr I.1 I.2))⁻¹) *
            permGL (permOfCardEq hr I.1 I.2) := by group
    _ = schubertUnipotentGL v I.1 c * localCoweightDiag ϖ (indicatorCoweight I.1) *
          permGL (permOfCardEq hr I.1 I.2) := by rw [hconj]

private def schubertUpperGL {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    GL (Fin n) (v.adicCompletion F) :=
  schubertUnipotentGL v I c * localCoweightDiag ϖ (indicatorCoweight I)

private lemma schubertUpperGL_val {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    (schubertUpperGL ϖ I c).val =
      Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ indicatorCoweight I i) +
        schubertNilpotentMat v I c := by
  dsimp only [schubertUpperGL]
  rw [Units.val_mul, coe_localCoweightDiag]
  change (1 + schubertNilpotentMat v I c) *
    Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ indicatorCoweight I i) = _
  rw [add_mul, one_mul, schubertNilpotentMat_mul_diag]

private lemma schubertUpperGL_inv_val {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (I : Finset (Fin n))
    (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal)) :
    ((schubertUpperGL ϖ I c)⁻¹).val =
      Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ (-indicatorCoweight I i)) -
        ((ϖ : v.adicCompletion F)⁻¹) • schubertNilpotentMat v I c := by
  have hinv : (schubertUpperGL ϖ I c)⁻¹ =
      localCoweightDiag ϖ (-indicatorCoweight I) * (schubertUnipotentGL v I c)⁻¹ := by
    dsimp only [schubertUpperGL]
    rw [_root_.mul_inv_rev, localCoweightDiag_inv]
  rw [hinv, Units.val_mul, coe_localCoweightDiag]
  change Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ (-indicatorCoweight I i)) *
    (1 - schubertNilpotentMat v I c) = _
  rw [mul_sub, mul_one, diag_inv_mul_schubertNilpotentMat]

/-- Injectivity of `schubertCosetRep` modulo `sphericalDoubleCosetStab F n v ϖ r`. -/
theorem schubertCoset_injective {n r : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (hr : r ≤ n) :
    Function.Injective
      (fun x : Σ I : {I : Finset (Fin n) // I.card = r},
          (schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal)) ↦
        (Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ r))
          (schubertCosetRep v hr x.1 x.2) :
          localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r)) := by
  rintro ⟨I₁, c₁⟩ ⟨I₂, c₂⟩ heq
  have hrel := (mem_sphericalDoubleCosetStab_iff ϖ r _).mp
    (QuotientGroup.leftRel_apply.mp (Quotient.exact heq))
  let P₁ := permGL (R := v.adicCompletion F) (permOfCardEq hr I₁.1 I₁.2)
  let P₂ := permGL (R := v.adicCompletion F) (permOfCardEq hr I₂.1 I₂.2)
  have hconj_mem : P₁ * ((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ *
      ((schubertCosetRep v hr I₁ c₁)⁻¹ * schubertCosetRep v hr I₂ c₂).1 *
      fundamentalCoweightDiag (n := n) ϖ r) * P₂⁻¹ ∈ localHyperspecialSubgroup F n v :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (permGL_mem_localHyperspecialSubgroup v _) hrel)
      (Subgroup.inv_mem _ (permGL_mem_localHyperspecialSubgroup v _))
  have hconj_eq : P₁ * ((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ *
      ((schubertCosetRep v hr I₁ c₁)⁻¹ * schubertCosetRep v hr I₂ c₂).1 *
      fundamentalCoweightDiag (n := n) ϖ r) * P₂⁻¹ =
      (schubertUpperGL ϖ I₁.1 c₁)⁻¹ * schubertUpperGL ϖ I₂.1 c₂ := by
    have hf1 := schubertCosetRep_mul_fundamentalCoweightDiag ϖ hr I₁ c₁
    have hf2 := schubertCosetRep_mul_fundamentalCoweightDiag ϖ hr I₂ c₂
    dsimp only [schubertUpperGL]
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      P₁ * ((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ *
          (((schubertCosetRep v hr I₁ c₁).1)⁻¹ * (schubertCosetRep v hr I₂ c₂).1) *
          fundamentalCoweightDiag (n := n) ϖ r) * P₂⁻¹
          = P₁ * ((schubertCosetRep v hr I₁ c₁).1 * fundamentalCoweightDiag (n := n) ϖ r)⁻¹ *
              ((schubertCosetRep v hr I₂ c₂).1 * fundamentalCoweightDiag (n := n) ϖ r) * P₂⁻¹ := by
              group
      _ = P₁ * (schubertUnipotentGL v I₁.1 c₁ * localCoweightDiag ϖ (indicatorCoweight I₁.1) *
            P₁)⁻¹ * (schubertUnipotentGL v I₂.1 c₂ *
            localCoweightDiag ϖ (indicatorCoweight I₂.1) * P₂) * P₂⁻¹ := by rw [hf1, hf2]
      _ = (schubertUnipotentGL v I₁.1 c₁ * localCoweightDiag ϖ (indicatorCoweight I₁.1))⁻¹ *
            (schubertUnipotentGL v I₂.1 c₂ * localCoweightDiag ϖ (indicatorCoweight I₂.1)) := by
            group
  rw [hconj_eq, mem_localHyperspecialSubgroup_iff_entries] at hconj_mem
  have hI_eq : I₁ = I₂ := by
    apply Subtype.ext
    ext i
    have hdiag_le (Ja Jb : Finset (Fin n)) (ca : schubertRootPairs Ja → (𝓞 F ⧸ v.asIdeal))
        (cb : schubertRootPairs Jb → (𝓞 F ⧸ v.asIdeal))
        (hent : ((schubertUpperGL ϖ Ja ca)⁻¹ * schubertUpperGL ϖ Jb cb).val i i ∈
          v.adicCompletionIntegers F) : indicatorCoweight Ja i ≤ indicatorCoweight Jb i := by
      rw [Units.val_mul, schubertUpperGL_inv_val, schubertUpperGL_val, Matrix.mul_apply,
        Finset.sum_eq_single i] at hent
      · have hnot_a : (i, i) ∉ schubertRootPairs Ja := by simp [schubertRootPairs]
        have hnot_b : (i, i) ∉ schubertRootPairs Jb := by simp [schubertRootPairs]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          schubertNilpotentMat, Matrix.of_apply, hnot_a, hnot_b, ↓reduceDIte, smul_zero, sub_zero,
          add_zero, ← zpow_add₀ ϖ.ne_zero] at hent
        have hge := (uniformizer_zpow_mem_integers_iff hϖ _).mp hent
        omega
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hnot_a : (i, k) ∉ schubertRootPairs Ja :=
            fun h ↦ lt_asymm hlt (mem_schubertRootPairs.mp h).1
          simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ (ne_of_gt hlt),
            Matrix.smul_apply, schubertNilpotentMat, Matrix.of_apply, hnot_a, ↓reduceDIte,
            smul_zero, sub_zero, zero_mul]
        · have hnot_b : (k, i) ∉ schubertRootPairs Jb :=
            fun h ↦ lt_asymm hgt (mem_schubertRootPairs.mp h).1
          simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (ne_of_gt hgt),
            schubertNilpotentMat, Matrix.of_apply, hnot_b, ↓reduceDIte, add_zero, mul_zero]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
    have hinv_prod : (((schubertUpperGL ϖ I₁.1 c₁)⁻¹ * schubertUpperGL ϖ I₂.1 c₂)⁻¹) =
        (schubertUpperGL ϖ I₂.1 c₂)⁻¹ * schubertUpperGL ϖ I₁.1 c₁ := by group
    have heq_ind : indicatorCoweight I₁.1 i = indicatorCoweight I₂.1 i :=
      le_antisymm (hdiag_le I₁.1 I₂.1 c₁ c₂ (hconj_mem.1 i i))
        (hdiag_le I₂.1 I₁.1 c₂ c₁ (hinv_prod ▸ hconj_mem.2 i i))
    simp only [indicatorCoweight_apply] at heq_ind
    by_cases hi1 : i ∈ I₁.1
    · simpa [hi1] using heq_ind.symm
    · simpa [hi1] using heq_ind
  subst hI_eq
  congr 1
  funext ⟨⟨i, j⟩, hp⟩
  have hij_ne : i ≠ j := ne_of_lt (mem_schubertRootPairs.mp hp).1
  have hent := hconj_mem.1 i j
  have hprod_eq : ((schubertUpperGL ϖ I₁.1 c₁)⁻¹ * schubertUpperGL ϖ I₁.1 c₂).val =
      1 + ((ϖ : v.adicCompletion F)⁻¹) •
        (schubertNilpotentMat v I₁.1 c₂ - schubertNilpotentMat v I₁.1 c₁) := by
    rw [Units.val_mul, schubertUpperGL_inv_val, schubertUpperGL_val, sub_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, diag_inv_mul_schubertNilpotentMat,
      schubertNilpotentMat_mul_diag, schubertNilpotentMat_mul_eq_zero, smul_zero, add_zero,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun m : Fin n ↦
        (ϖ : v.adicCompletion F) ^ (-indicatorCoweight I₁.1 m) *
          (ϖ : v.adicCompletion F) ^ indicatorCoweight I₁.1 m) = fun _ ↦ 1 :=
      funext fun m ↦ by rw [← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero]
    rw [h1, Matrix.diagonal_one, smul_sub]
    abel
  rw [hprod_eq, Matrix.add_apply, Matrix.one_apply_ne hij_ne, zero_add, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul] at hent
  dsimp only [schubertNilpotentMat, Matrix.of_apply] at hent
  simp only [hp, ↓reduceDIte] at hent
  let diff_int : v.adicCompletionIntegers F :=
    residueLift v (c₂ ⟨(i, j), hp⟩) - residueLift v (c₁ ⟨(i, j), hp⟩)
  have hmax := (mem_maximalIdeal_adicCompletionIntegers_iff hϖ diff_int).mpr hent
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_residueLift, mk_residueLift, sub_eq_zero]
    at hmax
  exact (v.residueFieldEquivAdicCompletionIntegers (K := F)).injective hmax.symm

private lemma mul_hyperspecial_entries {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} {A K_op : GL (Fin n) (v.adicCompletion F)}
    (hK : K_op ∈ localHyperspecialSubgroup F n v)
    (hA1 : ∀ i j, A.val i j ∈ v.adicCompletionIntegers F)
    (hA2 : ∀ i j, (ϖ : v.adicCompletion F) * (A⁻¹).val i j ∈ v.adicCompletionIntegers F) :
    (∀ i j, (A * K_op).val i j ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, (ϖ : v.adicCompletion F) * ((A * K_op)⁻¹).val i j ∈ v.adicCompletionIntegers F) := by
  obtain ⟨hK1, hK2⟩ := mem_localHyperspecialSubgroup_iff_entries.mp hK
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun m _ ↦ mul_mem (hA1 i m) (hK1 m j)
  · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun m _ ↦ ?_
    have hrew : (ϖ : v.adicCompletion F) * ((K_op⁻¹).val i m * (A⁻¹).val m j) =
        (K_op⁻¹).val i m * ((ϖ : v.adicCompletion F) * (A⁻¹).val m j) := by ring
    exact hrew ▸ mul_mem (hK2 i m) (hA2 m j)

private lemma exists_schubertUpper_mul_hyperspecial {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (M : GL (Fin n) (v.adicCompletion F))
    (hM1 : ∀ i j, M.val i j ∈ v.adicCompletionIntegers F)
    (hM2 : ∀ i j, (ϖ : v.adicCompletion F) * (M⁻¹).val i j ∈ v.adicCompletionIntegers F) :
    ∃ (I : Finset (Fin n)) (c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal))
        (k : localHyperspecialSubgroup F n v),
      M = schubertUpperGL ϖ I c * k.1 := by
  obtain ⟨u, lam, k₀, hM_iw⟩ := exists_local_iwasawa_decomposition hϖ M
  let B₀ : GL (Fin n) (v.adicCompletion F) := u.1 * localCoweightDiag ϖ lam
  have hB₀_eq : B₀ = M * (k₀.1)⁻¹ := by
    rw [hM_iw]
    dsimp only [B₀]
    group
  obtain ⟨hB₀1, hB₀2⟩ := hB₀_eq ▸
    mul_hyperspecial_entries (Subgroup.inv_mem _ k₀.2) hM1 hM2 (ϖ := ϖ)
  have hB₀_diag : ∀ i, B₀.val i i = (ϖ : v.adicCompletion F) ^ lam i := fun i ↦ by
    dsimp only [B₀]
    rw [Units.val_mul, coe_localCoweightDiag, Matrix.mul_diagonal, u.2.1 i, one_mul]
  have hB₀_sub : ∀ i j, j < i → B₀.val i j = 0 := fun i j hij ↦ by
    dsimp only [B₀]
    rw [Units.val_mul, coe_localCoweightDiag, Matrix.mul_diagonal, u.2.2 i j hij, zero_mul]
  have hB₀inv_diag : ∀ i, (B₀⁻¹).val i i = (ϖ : v.adicCompletion F) ^ (-lam i) := fun i ↦ by
    have hBinv : B₀⁻¹ = localCoweightDiag ϖ (-lam) * (u⁻¹).1 := by
      dsimp only [B₀]
      rw [_root_.mul_inv_rev, localCoweightDiag_inv, Subgroup.coe_inv]
    rw [hBinv, Units.val_mul, coe_localCoweightDiag, Matrix.diagonal_mul, (u⁻¹).2.1 i, mul_one,
      Pi.neg_apply]
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ lam i = 1
  have hlam_eq : lam = indicatorCoweight I := by
    funext i
    have hge0 := (uniformizer_zpow_mem_integers_iff hϖ (lam i)).mp (hB₀_diag i ▸ hB₀1 i i)
    have hle1 : 0 ≤ 1 - lam i := by
      have hrew : (ϖ : v.adicCompletion F) ^ (1 - lam i) =
          (ϖ : v.adicCompletion F) * (B₀⁻¹).val i i := by
        rw [hB₀inv_diag i]
        nth_rw 2 [← zpow_one (ϖ : v.adicCompletion F)]
        rw [← zpow_add₀ ϖ.ne_zero]
        rfl
      exact (uniformizer_zpow_mem_integers_iff hϖ (1 - lam i)).mp (hrew ▸ hB₀2 i i)
    rw [indicatorCoweight_apply]
    rcases (by omega : lam i = 0 ∨ lam i = 1) with h0 | h1
    · have hnI : i ∉ I := by simp [I, h0]
      simp [h0, hnI]
    · have hmI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
      simp [h1, hmI]
  let P_mat : Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
    Matrix.of fun k j ↦ if k ∈ I then (if k = j then 1 else 0) else B₀.val k j
  have hP_diag : ∀ k, P_mat k k = 1 := fun k ↦ by
    by_cases hkI : k ∈ I
    · simp [P_mat, hkI]
    · simp [P_mat, hkI, hB₀_diag k, hlam_eq, indicatorCoweight_apply]
  have hP_sub : ∀ k j, j < k → P_mat k j = 0 := fun k j hjk ↦ by
    dsimp only [P_mat, Matrix.of_apply]
    split_ifs with hkI hkj
    · exact False.elim (ne_of_gt hjk hkj)
    · rfl
    · exact hB₀_sub k j hjk
  let P_unip : upperUnipotent n (v.adicCompletion F) :=
    ⟨mkUpperUnipotent P_mat hP_diag hP_sub, mkUpperUnipotent_mem P_mat hP_diag hP_sub⟩
  have hP_mem : P_unip.1 ∈ localHyperspecialSubgroup F n v := by
    refine (upperUnipotent_mem_localHyperspecial_iff P_unip).mpr fun k j ↦ ?_
    change P_mat k j ∈ v.adicCompletionIntegers F
    dsimp only [P_mat, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
    · exact hB₀1 k j
  let B : GL (Fin n) (v.adicCompletion F) := B₀ * (P_unip.1)⁻¹
  obtain ⟨hB1, hB2⟩ := mul_hyperspecial_entries (Subgroup.inv_mem _ hP_mem) hB₀1 hB₀2 (ϖ := ϖ)
  have hB_row_notI : ∀ {k : Fin n} (_ : k ∉ I) (j : Fin n),
      B.val k j = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) k j := by
    intro k hkI j
    have hBP : B * P_unip.1 = B₀ := by
      dsimp only [B]
      group
    have hmulP : ∀ m : Fin n, (B.val * P_mat) k m = P_mat k m := fun m ↦ by
      rw [show B.val * P_mat = B₀.val from congrArg Units.val hBP]
      simp [P_mat, hkI]
    have hinvP : P_mat * ((P_unip.1)⁻¹).val = 1 := Units.mul_inv P_unip.1
    rw [← Matrix.mul_one B.val, ← hinvP, ← Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun m _ ↦ by rw [hmulP m], ← Matrix.mul_apply, hinvP]
  let c : schubertRootPairs I → (𝓞 F ⧸ v.asIdeal) := fun p ↦
    (v.residueFieldEquivAdicCompletionIntegers (K := F)).symm
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
        ⟨B.val p.1.1 p.1.2, hB1 p.1.1 p.1.2⟩)
  have hXB : schubertNilpotentMat v I c * B.val = schubertNilpotentMat v I c :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · dsimp only [schubertNilpotentMat, Matrix.of_apply]
        split_ifs with hp
        · rw [hB_row_notI (mem_schubertRootPairs.mp hp).2.2 j, Matrix.one_apply_eq, mul_one]
        · exact zero_mul _
      · intro m _ hmj
        dsimp only [schubertNilpotentMat, Matrix.of_apply]
        split_ifs with hp
        · rw [hB_row_notI (mem_schubertRootPairs.mp hp).2.2 j, Matrix.one_apply_ne hmj, mul_zero]
        · exact zero_mul _
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  let V : GL (Fin n) (v.adicCompletion F) := (schubertUpperGL ϖ I c)⁻¹ * B
  have hV_unip : V ∈ upperUnipotent n (v.adicCompletion F) := by
    have hu_P : localCoweightDiag ϖ (indicatorCoweight I) * (P_unip.1)⁻¹ *
        localCoweightDiag ϖ (-indicatorCoweight I) ∈ upperUnipotent n (v.adicCompletion F) := by
      have h := localCoweightDiag_conj_mem_upperUnipotent ϖ (-indicatorCoweight I) P_unip⁻¹
      simpa [Subgroup.coe_inv] using h
    have hw_mem : (schubertUnipotentGL v I c)⁻¹ * (u.1 *
        (localCoweightDiag ϖ (indicatorCoweight I) * (P_unip.1)⁻¹ *
          localCoweightDiag ϖ (-indicatorCoweight I))) ∈
        upperUnipotent n (v.adicCompletion F) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (schubertUnipotentGL_mem_upperUnipotent v I c))
        (Subgroup.mul_mem _ u.2 hu_P)
    have hV_conj : V = localCoweightDiag ϖ (-indicatorCoweight I) *
        (⟨_, hw_mem⟩ : upperUnipotent n (v.adicCompletion F)).1 *
        localCoweightDiag ϖ (indicatorCoweight I) := by
      change (schubertUnipotentGL v I c * localCoweightDiag ϖ (indicatorCoweight I))⁻¹ *
          (u.1 * localCoweightDiag ϖ lam * (P_unip.1)⁻¹) =
        localCoweightDiag ϖ (-indicatorCoweight I) *
          ((schubertUnipotentGL v I c)⁻¹ * (u.1 *
            (localCoweightDiag ϖ (indicatorCoweight I) * (P_unip.1)⁻¹ *
              localCoweightDiag ϖ (-indicatorCoweight I)))) *
          localCoweightDiag ϖ (indicatorCoweight I)
      rw [hlam_eq, ← localCoweightDiag_inv]
      group
    rw [hV_conj]
    exact localCoweightDiag_conj_mem_upperUnipotent ϖ (indicatorCoweight I) ⟨_, hw_mem⟩
  have hVinv_unip : V⁻¹ ∈ upperUnipotent n (v.adicCompletion F) := Subgroup.inv_mem _ hV_unip
  have hV_val : V.val =
      Matrix.diagonal (fun x ↦ (ϖ : v.adicCompletion F) ^ (-indicatorCoweight I x)) * B.val -
        ((ϖ : v.adicCompletion F)⁻¹) • schubertNilpotentMat v I c := by
    dsimp only [V]
    rw [Units.val_mul, schubertUpperGL_inv_val, sub_mul, smul_mul_assoc, hXB]
  have hV_ent : ∀ (d : ℕ) (i j : Fin n),
      j.1 - i.1 = d → V.val i j ∈ v.adicCompletionIntegers F := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hd
      rcases lt_trichotomy j i with hlt | rfl | hij
      · rw [hV_unip.2 i j hlt]
        exact zero_mem _
      · rw [hV_unip.1 j]
        exact one_mem _
      · by_cases hi : i ∈ I
        · by_cases hj : j ∈ I
          · have hVinv_col : ∀ k : Fin n, (V⁻¹).val k j ∈ v.adicCompletionIntegers F := fun k ↦ by
              have hVinv_eq : V⁻¹ = B⁻¹ * schubertUpperGL ϖ I c := by
                dsimp only [V]
                group
              rw [hVinv_eq, Units.val_mul, schubertUpperGL_val, Matrix.mul_apply,
                Finset.sum_eq_single j]
              · have hnot : (j, j) ∉ schubertRootPairs I := by simp [schubertRootPairs]
                simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, indicatorCoweight_apply, hj,
                  ↓reduceIte, zpow_one, schubertNilpotentMat, Matrix.of_apply, hnot, ↓reduceDIte,
                  add_zero]
                rw [mul_comm]
                exact hB2 k j
              · intro m _ hmj
                rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hmj, zero_add]
                dsimp only [schubertNilpotentMat, Matrix.of_apply]
                split_ifs with hp_mj
                · exact False.elim ((mem_schubertRootPairs.mp hp_mj).2.2 hj)
                · exact mul_zero _
              · exact fun hj' ↦ False.elim (hj' (Finset.mem_univ j))
            have hmul0 : (V.val * (V⁻¹).val) i j = 0 := by
              rw [Units.mul_inv]
              exact Matrix.one_apply_ne (ne_of_lt hij)
            rw [Matrix.mul_apply] at hmul0
            let S_iv : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k ≤ j)
            have hsub_iv : (∑ k : Fin n, V.val i k * (V⁻¹).val k j) =
                ∑ k ∈ S_iv, V.val i k * (V⁻¹).val k j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
              simp only [S_iv, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hk
              rcases hk with hni | hnj
              · rw [hV_unip.2 i k (not_le.mp hni), zero_mul]
              · rw [hVinv_unip.2 k j (not_le.mp hnj), mul_zero]
            have hj_mem : j ∈ S_iv := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.le, le_rfl⟩
            rw [hsub_iv, ← Finset.add_sum_erase _ _ hj_mem, hVinv_unip.1 j, mul_one] at hmul0
            have hVij_eq : V.val i j = -∑ k ∈ S_iv.erase j, V.val i k * (V⁻¹).val k j := by
              linear_combination hmul0
            rw [hVij_eq]
            refine neg_mem (sum_mem fun k hk ↦ ?_)
            have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk).1
            have hS := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
            have hkj : k < j := lt_of_le_of_ne hS.2 hkj_ne
            have hlt_d : k.1 - i.1 < d := by
              have : i.1 ≤ k.1 := hS.1
              have : k.1 < j.1 := hkj
              omega
            exact mul_mem (ih (k.1 - i.1) hlt_d i k rfl) (hVinv_col k)
          · have hp : (i, j) ∈ schubertRootPairs I := mem_schubertRootPairs.mpr ⟨hij, hi, hj⟩
            rw [hV_val, Matrix.sub_apply, Matrix.diagonal_mul, indicatorCoweight_apply,
              Matrix.smul_apply, smul_eq_mul]
            dsimp only [schubertNilpotentMat, Matrix.of_apply]
            have hrew : (ϖ : v.adicCompletion F) ^ (-(if i ∈ I then (1 : ℤ) else 0)) * B.val i j -
                (ϖ : v.adicCompletion F)⁻¹ *
                  (if hp' : (i, j) ∈ schubertRootPairs I then
                    (residueLift v (c ⟨(i, j), hp'⟩) : v.adicCompletion F) else 0) =
                (ϖ : v.adicCompletion F)⁻¹ *
                  (B.val i j - (residueLift v (c ⟨(i, j), hp⟩) : v.adicCompletion F)) := by
              simp only [hi, ↓reduceIte, _root_.zpow_neg_one, hp, ↓reduceDIte]
              ring
            rw [hrew]
            exact div_sub_residueLift_mem_integers hϖ ⟨B.val i j, hB1 i j⟩
        · rw [hV_val, Matrix.sub_apply, Matrix.diagonal_mul, hB_row_notI hi j,
            Matrix.one_apply_ne (ne_of_lt hij), mul_zero, Matrix.smul_apply]
          dsimp only [schubertNilpotentMat, Matrix.of_apply]
          split_ifs with hp
          · exact False.elim (hi (mem_schubertRootPairs.mp hp).2.1)
          · simp [zero_mem]
  have hV_mem : V ∈ localHyperspecialSubgroup F n v :=
    (upperUnipotent_mem_localHyperspecial_iff ⟨V, hV_unip⟩).mpr fun i j ↦
      hV_ent (j.1 - i.1) i j rfl
  refine ⟨I, c, ⟨V * P_unip.1 * k₀.1, Subgroup.mul_mem _ (Subgroup.mul_mem _ hV_mem hP_mem) k₀.2⟩,
    ?_⟩
  dsimp only [V, B]
  rw [hB₀_eq]
  group

/-- **All-Rank Schubert–Iwasawa Bijection for Minuscule Spherical Hecke Cosets**: for $r \le n$ and
every uniformizer $\varpi$ of $F_v$, `schubertCosetRep` induces a bijection from
$\Sigma_{I \in \binom{\mathrm{Fin}\,n}{r}} (\Phi^+(I) \to \mathcal{O}_F / \mathfrak{p}_v)$ onto
`localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r`. -/
def schubertCosetEquiv {n r : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (hr : r ≤ n) :
    (Σ I : {I : Finset (Fin n) // I.card = r}, (schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal))) ≃
      (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) :=
  Equiv.ofBijective
    (fun x ↦ Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ r))
      (schubertCosetRep v hr x.1 x.2))
    ⟨schubertCoset_injective hϖ hr, fun q ↦ by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      let M : GL (Fin n) (v.adicCompletion F) := u.1 * fundamentalCoweightDiag (n := n) ϖ r
      have hM1 : ∀ i j, M.val i j ∈ v.adicCompletionIntegers F := fun i j ↦ by
        dsimp only [M]
        rw [Units.val_mul, coe_fundamentalCoweightDiag, Matrix.mul_diagonal]
        refine mul_mem ((mem_localHyperspecialSubgroup_iff_entries.mp u.2).1 i j) ?_
        split_ifs
        · simpa using (uniformizer_zpow_mem_integers_iff hϖ 1).mpr (by omega)
        · exact one_mem _
      have hM2 : ∀ i j, (ϖ : v.adicCompletion F) * (M⁻¹).val i j ∈
          v.adicCompletionIntegers F := fun i j ↦ by
        have hMinv : M⁻¹ = (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (u.1)⁻¹ := by
          dsimp only [M]
          group
        rw [hMinv, fundamentalCoweightDiag_eq_localCoweightDiag, localCoweightDiag_inv,
          Units.val_mul, coe_localCoweightDiag, Matrix.diagonal_mul, ← mul_assoc]
        refine mul_mem ?_ ((mem_localHyperspecialSubgroup_iff_entries.mp u.2).2 i j)
        simp only [Pi.neg_apply, indicatorCoweight_apply]
        split_ifs
        · simp [one_mem]
        · simpa using (uniformizer_zpow_mem_integers_iff hϖ 1).mpr (by omega)
      obtain ⟨I, c, k, hM_eq⟩ := exists_schubertUpper_mul_hyperspecial hϖ M hM1 hM2
      have hcard_I : I.card = r := by
        have hdet := congrArg (fun x : GL (Fin n) (v.adicCompletion F) ↦ ‖x.val.det‖) hM_eq
        dsimp only [M, schubertUpperGL] at hdet
        rw [Units.val_mul, Matrix.det_mul, norm_mul,
          norm_det_of_mem_localHyperspecialSubgroup u.2, one_mul,
          fundamentalCoweightDiag_eq_localCoweightDiag, det_localCoweightDiag, norm_zpow,
          Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
          det_of_mem_upperUnipotent (schubertUnipotentGL_mem_upperUnipotent v I c), one_mul,
          norm_mul, norm_det_of_mem_localHyperspecialSubgroup k.2, mul_one,
          det_localCoweightDiag, norm_zpow, norm_uniformizer_eq_inv_absNorm hϖ,
          _root_.inv_zpow, _root_.inv_zpow, ← _root_.zpow_neg, ← _root_.zpow_neg] at hdet
        have hsum_ind (S : Finset (Fin n)) :
            (∑ i : Fin n, indicatorCoweight S i) = (S.card : ℤ) := by
          simp [indicatorCoweight_apply]
        rw [hsum_ind, card_filter_lt_eq hr, hsum_ind] at hdet
        have h1lt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
        have hinj := zpow_right_injective₀ (zero_lt_one.trans h1lt) h1lt.ne' hdet
        omega
      refine ⟨⟨⟨I, hcard_I⟩, c⟩, Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)⟩
      rw [mem_sphericalDoubleCosetStab_iff]
      let P := permGL (R := v.adicCompletion F) (permOfCardEq hr I hcard_I)
      have hrel_eq : (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ *
          ((schubertCosetRep v hr ⟨I, hcard_I⟩ c)⁻¹ * u).1 *
          fundamentalCoweightDiag (n := n) ϖ r = P⁻¹ * k.1 := by
        have hf := schubertCosetRep_mul_fundamentalCoweightDiag ϖ hr ⟨I, hcard_I⟩ c
        dsimp only [schubertUpperGL] at hM_eq
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        calc
          (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ *
              (((schubertCosetRep v hr ⟨I, hcard_I⟩ c).1)⁻¹ * u.1) *
              fundamentalCoweightDiag (n := n) ϖ r
              = ((schubertCosetRep v hr ⟨I, hcard_I⟩ c).1 *
                  fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * M := by
                  dsimp only [M]
                  group
          _ = (schubertUnipotentGL v I c * localCoweightDiag ϖ (indicatorCoweight I) * P)⁻¹ *
                (schubertUnipotentGL v I c * localCoweightDiag ϖ (indicatorCoweight I) * k.1) := by
                rw [hf, hM_eq]
          _ = P⁻¹ * k.1 := by group
      rw [hrel_eq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (permGL_mem_localHyperspecialSubgroup v _)) k.2⟩

/-- Evaluation formula for `schubertCosetEquiv`. -/
@[simp]
theorem schubertCosetEquiv_apply {n r : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (hr : r ≤ n)
    (x : Σ I : {I : Finset (Fin n) // I.card = r}, (schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal))) :
    schubertCosetEquiv v hϖ hr x =
      Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ r))
        (schubertCosetRep v hr x.1 x.2) := by
  rfl

private lemma subsingleton_sphericalDoubleCosetQuotient_of_le {n r : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (hr : n ≤ r) :
    Subsingleton (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) :=
  ⟨fun q₁ q₂ ↦ by
    obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    rw [mem_sphericalDoubleCosetStab_iff]
    have hdiag_const : fundamentalCoweightDiag (n := n) ϖ r = diagonalGL (fun _ : Fin n ↦ ϖ) :=
      Units.ext (Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          simp [coe_fundamentalCoweightDiag, coe_diagonalGL, lt_of_lt_of_le i.isLt hr]
        · simp [coe_fundamentalCoweightDiag, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij])
    have hcomm (g : GL (Fin n) (v.adicCompletion F)) :
        g * diagonalGL (fun _ : Fin n ↦ ϖ) = diagonalGL (fun _ : Fin n ↦ ϖ) * g :=
      Units.ext (Matrix.ext fun i j ↦ by
        simp [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
    rw [hdiag_const, mul_assoc, hcomm, inv_mul_cancel_left]
    exact (u₁⁻¹ * u₂).2⟩

/-- **Unconditional Finiteness of All Spherical Hecke Double-Coset Quotients**: for every number
field $F$, rank $n$, finite place $v$, uniformizer $\varpi$, and coweight index $r \in \mathbb{N}$,
`localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r` is finite. -/
theorem finite_sphericalDoubleCosetQuotient {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ) :
    Finite (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) := by
  by_cases hr : r ≤ n
  · exact Finite.of_equiv _ (schubertCosetEquiv v hϖ hr)
  · exact @Finite.of_subsingleton _
      (subsingleton_sphericalDoubleCosetQuotient_of_le v ϖ (not_le.mp hr).le)

/-- Central determinant coweight `r = n` in arbitrary rank `n`: the spherical Hecke double-coset
quotient has cardinality `1`. -/
theorem natCard_sphericalDoubleCosetQuotient_self {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (ϖ : (v.adicCompletion F)ˣ) :
    Nat.card (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ n) = 1 :=
  @Nat.card_unique _ inferInstance
    (subsingleton_sphericalDoubleCosetQuotient_of_le (n := n) (r := n) v ϖ le_rfl)

end SchubertBijection

end PaperLib.NumberTheory.Automorphic.SphericalSatake
