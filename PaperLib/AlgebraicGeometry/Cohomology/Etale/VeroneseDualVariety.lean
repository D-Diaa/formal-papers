/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.LinearSystem.BertiniTheorem
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.Veronese
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Embedding

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Conormal
import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
import PaperLib.RingTheory.Jacobian.PolyImageDim
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Veronese Re-Embedding, Two-Jet Surjectivity, and Dual-Variety Geometry

Veronese re-embedding and dual-variety geometry in the setting of Deligne–Katz (*SGA 7 II*,
Exposé XVII) and Deligne (*La conjecture de Weil. I*, §4): minimal Lefschetz Veronese degrees
avoiding characteristic-`2` inseparability, closed Veronese immersions and asymptotic
graded-algebra Veronese immersions, characteristic-universal `2`-jet surjectivity for `k ≥ 2`,
explicit ordinary double point (ODP) quadratic forms in arbitrary characteristic, conormal
incidence, dual varieties, conormal fiber finrank, and non-divisibility of partial derivatives by
an irreducible homogeneous form.

## Main declarations
* `veroneseMinDegree`, `IsLefschetzVeroneseDegree`, `not_ringChar_dvd_veroneseMinDegree`,
  `allPderivZeroSubmodule_veroneseMinDegree_eq_bot`: minimal Lefschetz Veronese degrees.
* `isClosedImmersion_comp_veroneseEmbedding`,
  `exists_asymptotic_veroneseGrading_closedImmersion`: closed Veronese immersions.
* `twoJetLinearMap`, `surjective_twoJetLinearMap_of_two_le`: characteristic-universal `2`-jet
  surjectivity for `k ≥ 2`.
* `IsOrdinaryQuadraticForm`, `stdOrdinaryQuadric`, `exists_veronese_ordinaryQuadratic_at`:
  ordinary double point quadratic forms realized by Veronese `2`-jets in arbitrary characteristic.
* `tangentHyperplaneIncidence`, `dualVariety`, `dualConePoly`,
  `fiber_tangentHyperplaneIncidence_finrank`: conormal incidence, dual variety, and fiber finrank.
* `dualHypersurfaceSmoothLocus`, `not_dvd_pderiv_of_irreducible`: smooth locus of a dual
  hypersurface and non-divisibility of nonzero partial derivatives by an irreducible form.

## References
* P. Deligne and N. M. Katz (eds.), *Groupes de monodromie en géométrie algébrique. II* (SGA 7 II),
  LNM 340, Springer-Verlag, 1973, Exp. XVII (N. M. Katz, *Pinceaux de Lefschetz: théorème
  d'existence*, pp. 212–253), ISBN 3-540-06433-8, MR0354657, Zbl 0258.00005 / 0284.14006.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307, MR0340258,
  Zbl 0287.14001.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped BigOperators LinearAlgebra.Projectivization Matrix

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Veronese Re-Embedding, Two-Jets, ODPs, and Conormal Geometry -/

/-- Minimal Lefschetz Veronese degree avoiding char-`2` inseparability: `3` if `p = 2`, else `2`. -/
@[expose] def veroneseMinDegree (p : ℕ) : ℕ := if p = 2 then 3 else 2

/-- Simplification of `veroneseMinDegree` at `p = 2`. -/
@[simp] theorem veroneseMinDegree_two : veroneseMinDegree 2 = 3 := rfl

/-- Simplification of `veroneseMinDegree` when `p ≠ 2`. -/
@[simp] theorem veroneseMinDegree_of_ne_two {p : ℕ} (hp : p ≠ 2) : veroneseMinDegree p = 2 := by
  simp [veroneseMinDegree, hp]

/-- Admissible Lefschetz Veronese orders `k` in char `p`: `k ≥ 2`, and `k ≥ 3` when `p = 2`. -/
@[expose] def IsLefschetzVeroneseDegree (p k : ℕ) : Prop := 2 ≤ k ∧ (p = 2 → 3 ≤ k)

/-- `veroneseMinDegree p` satisfies `2 ≤ veroneseMinDegree p` for all `p`. -/
theorem two_le_veroneseMinDegree (p : ℕ) : 2 ≤ veroneseMinDegree p := by
  by_cases hp : p = 2 <;> simp [veroneseMinDegree, hp]

/-- `veroneseMinDegree p` satisfies `IsLefschetzVeroneseDegree p (veroneseMinDegree p)`. -/
theorem isLefschetzVeroneseDegree_veroneseMinDegree (p : ℕ) :
    IsLefschetzVeroneseDegree p (veroneseMinDegree p) :=
  ⟨two_le_veroneseMinDegree p, fun hp ↦ by simp [hp]⟩

/-- For every field `K`, `ringChar K` does not divide `veroneseMinDegree (ringChar K)`. -/
theorem not_ringChar_dvd_veroneseMinDegree (K : Type*) [Field K] :
    ¬ ringChar K ∣ veroneseMinDegree (ringChar K) := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · by_cases h2 : ringChar K = 2
    · rw [h2, veroneseMinDegree_two]; omega
    · rw [veroneseMinDegree_of_ne_two h2]; have := hp.two_le
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · rw [h0, veroneseMinDegree_of_ne_two (by omega)]; exact zero_dvd_iff.not.mpr (by omega)

/-- Over every field `K`, `allPderivZeroSubmodule` at `veroneseMinDegree` is `⊥`. -/
theorem allPderivZeroSubmodule_veroneseMinDegree_eq_bot (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial.allPderivZeroSubmodule K n (veroneseMinDegree (ringChar K)) = ⊥ :=
  MvPolynomial.allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd
    (not_ringChar_dvd_veroneseMinDegree K)

section SchemeBundleVeronese

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Composing a closed immersion `i_Y : Y ⟶ ℙⁿ_R` with `veroneseEmbedding R n k` yields a closed
immersion into `ℙ^{M(n+1, k) - 1}_R` whose hyperplane sections pull back to `i_Y ⁻¹' V₊(F)`. -/
theorem isClosedImmersion_comp_veroneseEmbedding {R : Type*} [CommRing R] {Y : Scheme}
    {n k : ℕ} [NeZero k] (i_Y : Y ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R))
    [IsClosedImmersion i_Y] :
    let ν := AlgebraicGeometry.veroneseEmbedding R n k
    IsClosedImmersion (i_Y ≫ ν) ∧
      ∀ F : homogeneousSubmodule (Fin (n + 1)) R k,
        (i_Y ≫ ν) ⁻¹' ProjectiveSpectrum.zeroLocus
            (homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) k)) R)
            {TauCeti.veroneseLinearForm k F.1} =
          i_Y ⁻¹' ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin (n + 1)) R) {F.1} := by
  refine ⟨inferInstance, fun F ↦ Set.ext fun y ↦ ?_⟩
  exact Set.ext_iff.mp
    (AlgebraicGeometry.veroneseEmbedding_preimage_zeroLocus_veroneseLinearForm R n k
      ((mem_homogeneousSubmodule _ _).mp F.2)) (i_Y y)


/-- Graded-algebra Veronese closed immersion for `ℕ`-graded `R`-algebras finitely generated over
`𝒜 0`. -/
theorem exists_asymptotic_veroneseGrading_closedImmersion.{u} {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [Algebra.FiniteType (𝒜 0) A] :
    ∃ e > 0, ∀ (k : ℕ), e ∣ k → ∀ [NeZero k],
      Algebra.adjoin (GradedAlgebra.veroneseGrading 𝒜 k 0)
        (GradedAlgebra.veroneseGrading 𝒜 k 1 : Set (GradedAlgebra.veroneseSubalgebra 𝒜 k)) = ⊤ ∧
      ∃ ι : Proj (GradedAlgebra.veroneseGrading 𝒜 k) ⟶
          Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R
            (GradedAlgebra.veroneseGrading 𝒜 k 1)), IsClosedImmersion ι :=
  GradedAlgebra.exists_veroneseGrading_adjoin_one_and_isClosedImmersion 𝒜

end SchemeBundleVeronese

/-- Index type for Taylor `2`-jets in `n` affine variables: constant, linear, and upper-triangular
quadratic terms `(i, j)` with `i.1 ≤ j.1`. -/
abbrev TwoJetIdx (n : ℕ) : Type := Unit ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1.1 ≤ p.2.1}

/-- Affine chart dehomogenization of `F` in `Fin (n + 1)` variables centered at `[1 : a]`. -/
@[expose] def affineChartTaylor (K : Type*) [CommRing K] {n : ℕ} (a : Fin n → K)
    (F : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  aeval (Fin.cons 1 fun i ↦ C (a i) + X i) F

/-- Unfolding formula for `affineChartTaylor`. -/
theorem affineChartTaylor_apply (K : Type*) [CommRing K] {n : ℕ} (a : Fin n → K)
    (F : MvPolynomial (Fin (n + 1)) K) :
    affineChartTaylor K a F = aeval (Fin.cons 1 fun i ↦ C (a i) + X i) F := rfl

/-- Linear extraction of the `(0, 1, 2)`-jet vector from `f ∈ K[u₀, …, u_{n-1}]`. -/
@[expose]
def extractTwoJet (K : Type*) [CommRing K] {n : ℕ} (f : MvPolynomial (Fin n) K) :
    TwoJetIdx n → K
  | Sum.inl () => f.coeff 0
  | Sum.inr (Sum.inl i) => f.coeff (Finsupp.single i 1)
  | Sum.inr (Sum.inr ⟨(i, j), _⟩) => f.coeff (Finsupp.single i 1 + Finsupp.single j 1)

/-- Constant-term component of `extractTwoJet`. -/
theorem extractTwoJet_const (K : Type*) [CommRing K] {n : ℕ} (f : MvPolynomial (Fin n) K) :
    extractTwoJet K f (Sum.inl ()) = f.coeff 0 := by simp [extractTwoJet]

/-- Linear-term component of `extractTwoJet`. -/
theorem extractTwoJet_lin (K : Type*) [CommRing K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (i : Fin n) : extractTwoJet K f (Sum.inr (Sum.inl i)) = f.coeff (Finsupp.single i 1) := by
  simp [extractTwoJet]

/-- Quadratic-term component of `extractTwoJet`. -/
theorem extractTwoJet_quad (K : Type*) [CommRing K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (p : {q : Fin n × Fin n // q.1.1 ≤ q.2.1}) :
    extractTwoJet K f (Sum.inr (Sum.inr p)) =
      f.coeff (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) := by
  simp [extractTwoJet]

/-- The `K`-linear two-jet evaluation map from degree-`k` forms on `ℙⁿ_K` at `[1 : a]`. -/
@[expose]
def twoJetLinearMap (K : Type*) [CommRing K] (n k : ℕ) (a : Fin n → K) :
    homogeneousSubmodule (Fin (n + 1)) K k →ₗ[K] (TwoJetIdx n → K) where
  toFun F := extractTwoJet K (affineChartTaylor K a F.1)
  map_add' F G := by
    ext (_ | i | ⟨⟨i, j⟩, _⟩) <;> simp [affineChartTaylor, extractTwoJet]
  map_smul' c F := by
    have hsm : ((c • F : homogeneousSubmodule (Fin (n + 1)) K k) :
        MvPolynomial (Fin (n + 1)) K) = C c * F.1 := by rw [SetLike.val_smul, smul_eq_C_mul]
    ext (_ | i | ⟨⟨i, j⟩, _⟩) <;>
      simp [affineChartTaylor, extractTwoJet, hsm, map_mul, MvPolynomial.algebraMap_eq]

/-- Evaluation formula for `twoJetLinearMap`. -/
theorem twoJetLinearMap_apply (K : Type*) [CommRing K] (n k : ℕ) (a : Fin n → K)
    (F : homogeneousSubmodule (Fin (n + 1)) K k) :
    twoJetLinearMap K n k a F = extractTwoJet K (affineChartTaylor K a F.1) := by
  simp [twoJetLinearMap]

private lemma degree_single_add_single {n : ℕ} (i j : Fin n) :
    (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ).degree = 2 := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

private lemma extractTwoJet_basis (K : Type*) [CommRing K] {n : ℕ} :
    extractTwoJet K (1 : MvPolynomial (Fin n) K) = Pi.single (Sum.inl ()) 1 ∧
      (∀ i : Fin n, extractTwoJet K (X i : MvPolynomial (Fin n) K) =
        Pi.single (Sum.inr (Sum.inl i)) 1) ∧
      (∀ {p : Fin n × Fin n} (hp : p.1.1 ≤ p.2.1),
        extractTwoJet K (X p.1 * X p.2 : MvPolynomial (Fin n) K) =
          Pi.single (Sum.inr (Sum.inr ⟨p, hp⟩)) 1) := by
  have hdeg2 {i j : Fin n} : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 := fun h ↦
    by have := congrArg Finsupp.degree h; rw [map_zero, degree_single_add_single] at this; omega
  have hdeg12 {i p q : Fin n} : Finsupp.single i 1 ≠ Finsupp.single p 1 + Finsupp.single q 1 :=
    fun h ↦ by
      have := congrArg Finsupp.degree h
      rw [Finsupp.degree_single, degree_single_add_single] at this; omega
  refine ⟨?_, fun i ↦ ?_, fun {p} hp ↦ ?_⟩
  · ext (_ | i | ⟨⟨i, j⟩, _⟩) <;> simp [extractTwoJet, coeff_one,
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero), hdeg2]
  · ext (_ | k | ⟨⟨p, q⟩, _⟩)
    · simp [extractTwoJet, coeff_X, Finsupp.single_ne_zero.mpr one_ne_zero]
    · by_cases h : i = k
      · subst h; simp [extractTwoJet]
      · have hsk : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ Finsupp.single k 1 :=
          fun hk ↦ h (Finsupp.single_left_injective one_ne_zero hk)
        simp [extractTwoJet, coeff_X, hsk, Ne.symm h]
    · simp [extractTwoJet, coeff_X, hdeg12]
  · have hmon : (X p.1 * X p.2 : MvPolynomial (Fin n) K) =
        monomial (Finsupp.single p.1 1 + Finsupp.single p.2 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    ext (_ | k | ⟨⟨i, j⟩, hij⟩)
    · simp [hmon, extractTwoJet, coeff_monomial, hdeg2.symm]
    · simp [hmon, extractTwoJet, coeff_monomial, hdeg12.symm]
    · rw [hmon, extractTwoJet, coeff_monomial, Pi.single_apply]
      have heq : (Finsupp.single p.1 1 + Finsupp.single p.2 1 =
          Finsupp.single i 1 + Finsupp.single j 1) ↔
          (⟨(i, j), hij⟩ : {q : Fin n × Fin n // q.1.1 ≤ q.2.1}) = ⟨p, hp⟩ := by
        refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val h); rfl⟩
        have ha := congrArg (· i) h; have hb := congrArg (· j) h; have hp1 := congrArg (· p.1) h
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at ha hb hp1
        by_cases h1 : i = p.1
        · subst h1; refine Prod.ext rfl (by_contra fun hne ↦ by
            simp only [↓reduceIte, Ne.symm hne] at hb; omega)
        · have h2 : i = p.2 := by_contra fun hne ↦ by simp [Ne.symm h1, Ne.symm hne] at ha; omega
          have h3 : j = p.1 := by_contra fun hne ↦ by simp [h1, hne] at hp1
          exact (h1 (h2.trans (Fin.ext (le_antisymm (h2 ▸ h3 ▸ hij) hp)))).elim
      by_cases h1 : Finsupp.single p.1 1 + Finsupp.single p.2 1 =
          Finsupp.single i 1 + Finsupp.single j 1
      · simp [h1, heq.mp h1]
      · simp [h1, show (⟨(i, j), hij⟩ : {q : Fin n × Fin n // q.1.1 ≤ q.2.1}) ≠ ⟨p, hp⟩ from
          fun h2 ↦ h1 (heq.mpr h2)]

/-- **Characteristic-universal two-jet surjectivity**: for every commutative ring `K`, `n : ℕ`,
`k ≥ 2`, and chart point `a : Fin n → K`, the degree-`k` Veronese linear system separates all
`2`-jets at `[1 : a₀ : … : a_{n-1}]` in `ℙⁿ_K`. -/
theorem surjective_twoJetLinearMap_of_two_le (K : Type*) [CommRing K] (n : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (a : Fin n → K) : Function.Surjective (twoJetLinearMap K n k a) := by
  classical
  let L0 : MvPolynomial (Fin (n + 1)) K := X 0
  let Li (i : Fin n) : MvPolynomial (Fin (n + 1)) K := X i.succ - C (a i) * X 0
  have hL0 : L0.IsHomogeneous 1 := isHomogeneous_X K 0
  have hLi (i : Fin n) : (Li i).IsHomogeneous 1 := (isHomogeneous_X K i.succ).sub
    (by simpa using (isHomogeneous_C _ (a i)).mul (isHomogeneous_X K 0))
  let B0 : homogeneousSubmodule (Fin (n + 1)) K k :=
    ⟨L0 ^ k, (mem_homogeneousSubmodule _ _).mpr (by simpa using hL0.pow k)⟩
  let B1 (i : Fin n) : homogeneousSubmodule (Fin (n + 1)) K k :=
    ⟨L0 ^ (k - 1) * Li i, (mem_homogeneousSubmodule _ _).mpr <| by
      simpa [mul_one, show k - 1 + 1 = k by omega] using (hL0.pow (k - 1)).mul (hLi i)⟩
  let B2 (p : {q : Fin n × Fin n // q.1.1 ≤ q.2.1}) : homogeneousSubmodule (Fin (n + 1)) K k :=
    ⟨L0 ^ (k - 2) * (Li p.1.1 * Li p.1.2), (mem_homogeneousSubmodule _ _).mpr <| by
      simpa [mul_one, show k - 2 + (1 + 1) = k by omega] using
        (hL0.pow (k - 2)).mul ((hLi p.1.1).mul (hLi p.1.2))⟩
  have hL0v : aeval (Fin.cons 1 fun j ↦ C (a j) + X j) L0 = 1 := by simp [L0]
  have hLiv (j : Fin n) : aeval (Fin.cons 1 fun r ↦ C (a r) + X r) (Li j) = X j := by simp [Li]
  obtain ⟨hb0, hb1, hb2⟩ := extractTwoJet_basis K (n := n)
  have hB0 : twoJetLinearMap K n k a B0 = Pi.single (Sum.inl ()) 1 := by
    change extractTwoJet K (affineChartTaylor K a (L0 ^ k)) = _
    rw [affineChartTaylor, map_pow, hL0v, one_pow, hb0]
  have hB1 (i : Fin n) : twoJetLinearMap K n k a (B1 i) = Pi.single (Sum.inr (Sum.inl i)) 1 := by
    change extractTwoJet K (affineChartTaylor K a (L0 ^ (k - 1) * Li i)) = _
    rw [affineChartTaylor, map_mul, map_pow, hL0v, one_pow, one_mul, hLiv, hb1]
  have hB2 (p : {q : Fin n × Fin n // q.1.1 ≤ q.2.1}) :
      twoJetLinearMap K n k a (B2 p) = Pi.single (Sum.inr (Sum.inr p)) 1 := by
    change extractTwoJet K (affineChartTaylor K a (L0 ^ (k - 2) * (Li p.1.1 * Li p.1.2))) = _
    rw [affineChartTaylor, map_mul, map_pow, hL0v, one_pow, one_mul, map_mul, hLiv, hLiv, hb2 p.2]
  intro v
  refine ⟨v (Sum.inl ()) • B0 + (∑ i, v (Sum.inr (Sum.inl i)) • B1 i) +
      (∑ p, v (Sum.inr (Sum.inr p)) • B2 p), ?_⟩
  ext idx; simp only [map_add, map_sum, map_smul, hB0, hB1, hB2, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]; rcases idx with ⟨⟩ | i | p <;> simp

private lemma eval_isHomogeneous_one {K : Type*} [CommRing K] {d : ℕ}
    {p : MvPolynomial (Fin d) K} (hp : p.IsHomogeneous 1) (v : Fin d → K) :
    eval v p = ∑ j : Fin d, eval (Pi.single j (1 : K)) p * v j := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2, add_mul, Finset.sum_add_distrib]
  | monomial s a hs =>
    have hdeg : ∑ j : Fin d, s j = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hs
    obtain ⟨k, hk⟩ : ∃ k : Fin d, s k = 1 := by
      by_contra! hall
      have h0 : ∀ j : Fin d, s j = 0 := fun j ↦ by
        have hle : s j ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans_eq hdeg
        have := hall j; omega
      simp [h0] at hdeg
    have hs_eq : s = Finsupp.single k 1 := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp [hk]
      · have hle : s k + s j ≤ ∑ m : Fin d, s m :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k) (Finset.mem_univ j)
            (Ne.symm hjk)
        rw [Finsupp.single_eq_of_ne' (Ne.symm hjk)]; omega
    subst hs_eq
    rw [show monomial (Finsupp.single k 1) a = C a * X k by rw [X, C_mul_monomial, mul_one],
      map_mul, eval_C, eval_X, Finset.sum_eq_single k (fun j _ hjk ↦ by
        rw [map_mul, eval_C, eval_X, Pi.single_eq_of_ne (Ne.symm hjk), mul_zero, zero_mul])
        (fun hk' ↦ (hk' (Finset.mem_univ k)).elim),
      map_mul, eval_C, eval_X, Pi.single_eq_same, mul_one]

private lemma isHomogeneous_pderiv_of_two {K : Type*} [CommRing K] {d : ℕ}
    {q : MvPolynomial (Fin d) K} (hq : q.IsHomogeneous 2) (i : Fin d) :
    (pderiv i q).IsHomogeneous 1 := fun m hm ↦ by
  rw [coeff_pderiv] at hm
  have hw := hq (fun h0 ↦ hm (by rw [h0, zero_mul]))
  change (Finsupp.weight fun _ ↦ (1 : ℕ)) (m + Finsupp.single i 1) = 2 at hw
  change (Finsupp.weight fun _ ↦ (1 : ℕ)) m = 1
  rw [← Finsupp.degree_eq_weight_one] at hw ⊢
  rw [map_add, Finsupp.degree_single] at hw; omega

private lemma mem_ker_gradMatrix_iff {K : Type*} [Field K] {d : ℕ}
    {q : MvPolynomial (Fin d) K} (hq : q.IsHomogeneous 2) (v : Fin d → K) :
    v ∈ LinearMap.ker
        (Matrix.mulVecLin (Matrix.of fun i j : Fin d ↦ eval (Pi.single j 1) (pderiv i q))) ↔
      ∀ i : Fin d, eval v (pderiv i q) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, Pi.zero_apply]
  rw [eval_isHomogeneous_one (isHomogeneous_pderiv_of_two hq i) v]

/-- **Ordinary Double Point (ODP) Quadratic Form**: a degree-`2` homogeneous polynomial `q` defines
a nondegenerate quadratic singularity (in arbitrary characteristic, *SGA 7 II*, Exp. XV §1.2 and
Exp. XVII §1) when its gradient radical `ker (∇q)` has `K`-dimension at most `1` and no nonzero
vector `v ∈ ker (∇q)` satisfies `eval v q = 0`. -/
@[expose] def IsOrdinaryQuadraticForm (K : Type*) [Field K] {d : ℕ}
    (q : MvPolynomial (Fin d) K) : Prop :=
  q.IsHomogeneous 2 ∧
    Module.finrank K (LinearMap.ker
      (Matrix.mulVecLin (Matrix.of fun i j : Fin d ↦ eval (Pi.single j 1) (pderiv i q)))) ≤ 1 ∧
    ∀ v : Fin d → K, v ≠ 0 → (∀ i, eval v (pderiv i q) = 0) → eval v q ≠ 0

/-- Off char `2`, `IsOrdinaryQuadraticForm K q` iff `0` is the unique common zero of `∇q`. -/
theorem isOrdinaryQuadraticForm_iff_grad_eq_zero_imp {K : Type*} [Field K] {d : ℕ}
    (h2 : (2 : K) ≠ 0) {q : MvPolynomial (Fin d) K} (hq : q.IsHomogeneous 2) :
    IsOrdinaryQuadraticForm K q ↔ ∀ v : Fin d → K, (∀ i, eval v (pderiv i q) = 0) → v = 0 := by
  refine ⟨fun ⟨_, _, hord⟩ v hv ↦ by_contra fun hv0 ↦ ?_, fun hgrad ↦ ⟨hq, ?_,
    fun v hv0 hgr ↦ (hv0 (hgrad v hgr)).elim⟩⟩
  · have heul := congrArg (eval v) hq.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, Nat.cast_ofNat, map_ofNat] at heul
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [hv i, mul_zero]] at heul
    exact hord v hv0 hv (mul_left_cancel₀ h2 (heul.symm.trans (mul_zero 2).symm))
  · have hbot : LinearMap.ker
        (Matrix.mulVecLin (Matrix.of fun i j : Fin d ↦ eval (Pi.single j 1) (pderiv i q))) =
        ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun v hv ↦ hgrad v ((mem_ker_gradMatrix_iff hq v).mp hv)
    rw [hbot, finrank_bot]; exact Nat.zero_le 1

/-- Explicit canonical ordinary quadratic form over any field `K` and dimension `d`. -/
@[expose]
def stdOrdinaryQuadric (K : Type*) [Field K] (d : ℕ) : MvPolynomial (Fin d) K :=
  if ringChar K = 2 then
    (∑ j : Fin (d / 2), X ⟨2 * j.1, by omega⟩ * X ⟨2 * j.1 + 1, by omega⟩) +
      (if hodd : Odd d then (X ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h0 ↦
        Nat.not_odd_zero (h0 ▸ hodd)) zero_lt_one⟩ : MvPolynomial (Fin d) K) ^ 2 else 0)
  else ∑ i : Fin d, (X i : MvPolynomial (Fin d) K) ^ 2

private lemma two_eq_zero_iff_ringChar_eq_two {K : Type*} [Field K] :
    (2 : K) = 0 ↔ ringChar K = 2 := by
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ by
    simpa [h2] using (CharP.cast_eq_zero_iff K (ringChar K) (ringChar K)).mpr dvd_rfl⟩
  have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by simpa using h2)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
  · rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by omega)

/-- For every field `K` (including char `2`) and `k ≥ 2`, `stdOrdinaryQuadric K n` is an
`IsOrdinaryQuadraticForm` realized as the `2`-jet of a degree-`k` Veronese form at `[1 : a]`. -/
theorem exists_veronese_ordinaryQuadratic_at {K : Type*} [Field K] (n k : ℕ) (hk : 2 ≤ k)
    (a : Fin n → K) :
    IsOrdinaryQuadraticForm K (stdOrdinaryQuadric K n) ∧
      ∃ F : homogeneousSubmodule (Fin (n + 1)) K k,
        extractTwoJet K (affineChartTaylor K a F.1) = extractTwoJet K (stdOrdinaryQuadric K n) := by
  classical
  have hhom : (stdOrdinaryQuadric K n).IsHomogeneous 2 := by
    unfold stdOrdinaryQuadric; split_ifs
    · exact (IsHomogeneous.sum _ _ _ fun _ _ ↦ by
        simpa using (isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
        (by simpa using (isHomogeneous_X K _).pow 2)
    · rw [add_zero]; exact IsHomogeneous.sum _ _ _ fun _ _ ↦ by
        simpa using (isHomogeneous_X K _).mul (isHomogeneous_X K _)
    · exact IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_X K i).pow 2
  refine ⟨?_,
    surjective_twoJetLinearMap_of_two_le K n hk a (extractTwoJet K (stdOrdinaryQuadric K n))⟩
  by_cases hrc : ringChar K = 2
  · have h2 : (2 : K) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr hrc
    let last (hodd : Odd n) : Fin n :=
      ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)) zero_lt_one⟩
    have hp0 (c : Fin n) : pderiv c (if hodd : Odd n then (X (last hodd) : MvPolynomial (Fin n) K)
        ^ 2 else 0) = 0 := by
      have h2M : ((2 : ℕ) : MvPolynomial (Fin n) K) = 0 := by
        rw [← C_eq_natCast, Nat.cast_ofNat, h2, map_zero]
      split_ifs <;> [rw [pderiv_pow, h2M]; exact map_zero _]; simp
    have h2j1 (j : Fin (n / 2)) : 2 * j.1 + 1 < n := by
      have h1 : 2 * (j.1 + 1) ≤ n := (Nat.mul_le_mul_left 2 j.2).trans (Nat.mul_div_le n 2)
      rw [Nat.mul_succ] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
    have h2j0 (j : Fin (n / 2)) : 2 * j.1 < n := Nat.lt_trans (Nat.lt_succ_self _) (h2j1 j)
    have hgrad_even (v : Fin n → K) (hgrad : ∀ i, eval v (pderiv i (stdOrdinaryQuadric K n)) = 0)
        (j : Fin (n / 2)) : v ⟨2 * j.1 + 1, h2j1 j⟩ = 0 ∧ v ⟨2 * j.1, h2j0 j⟩ = 0 := by
      have he0 : (⟨2 * j.1, h2j0 j⟩ : Fin n) ≠ ⟨2 * j.1 + 1, h2j1 j⟩ := by simp [Fin.ext_iff]
      have hL := hgrad ⟨2 * j.1, h2j0 j⟩; have hR := hgrad ⟨2 * j.1 + 1, h2j1 j⟩
      unfold stdOrdinaryQuadric at hL hR
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrc h), map_add, hp0, add_zero, map_sum] at hL hR
      constructor
      · rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [pderiv_mul, pderiv_X, pderiv_X,
            Pi.single_eq_of_ne (fun h ↦ hj' (Fin.ext (by simp [Fin.ext_iff] at h; omega))),
            Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]; simp)
          (fun h ↦ (h (Finset.mem_univ j)).elim), pderiv_mul, pderiv_X, pderiv_X,
          Pi.single_eq_same, Pi.single_eq_of_ne he0.symm] at hL; simpa using hL
      · rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [pderiv_mul, pderiv_X, pderiv_X,
            Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega),
            Pi.single_eq_of_ne (fun h ↦ hj' (Fin.ext (by simp [Fin.ext_iff] at h; omega)))]; simp)
          (fun h ↦ (h (Finset.mem_univ j)).elim), pderiv_mul, pderiv_X, pderiv_X,
          Pi.single_eq_of_ne he0, Pi.single_eq_same] at hR; simpa using hR
    have hvan (v : Fin n → K) (hgrad : ∀ i, eval v (pderiv i (stdOrdinaryQuadric K n)) = 0)
        (m : Fin n) (hm : ¬ Odd n ∨ m.1 ≠ n - 1) : v m = 0 := by
      rcases Nat.even_or_odd m.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hrlt : r < n / 2 := by
          rcases hm with hnot | _; · obtain ⟨q, rfl⟩ := Nat.not_odd_iff_even.mp hnot; omega
          · omega
        exact (show m = ⟨2 * r, h2j0 ⟨r, hrlt⟩⟩ from Fin.ext (by dsimp; omega)) ▸
          (hgrad_even v hgrad ⟨r, hrlt⟩).2
      · have hrlt : r < n / 2 := by omega
        exact (show m = ⟨2 * r + 1, h2j1 ⟨r, hrlt⟩⟩ from Fin.ext (by dsimp; omega)) ▸
          (hgrad_even v hgrad ⟨r, hrlt⟩).1
    refine ⟨hhom, ?_, fun v hv0 hgrad ↦ ?_⟩
    · by_cases hodd : Odd n
      · have hle : LinearMap.ker (Matrix.mulVecLin (Matrix.of fun i j : Fin n ↦
            eval (Pi.single j 1) (pderiv i (stdOrdinaryQuadric K n)))) ≤
            Submodule.span K {Pi.single (last hodd) (1 : K)} := fun v hv ↦ by
          have hgv := (mem_ker_gradMatrix_iff hhom v).mp hv
          rw [Submodule.mem_span_singleton]
          refine ⟨v (last hodd), funext fun m ↦ ?_⟩
          by_cases hm : m.1 = n - 1
          · have hmeq : m = last hodd := Fin.ext hm; subst hmeq; simp
          · have hne : m ≠ last hodd := fun h ↦ hm (congrArg Fin.val h)
            simp [Pi.single_eq_of_ne hne, hvan v hgv m (Or.inr hm)]
        have hne1 : (Pi.single (last hodd) (1 : K) : Fin n → K) ≠ 0 :=
          fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun h0 (last hodd))
        exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton hne1])
      · have hbot : LinearMap.ker (Matrix.mulVecLin (Matrix.of fun i j : Fin n ↦
            eval (Pi.single j 1) (pderiv i (stdOrdinaryQuadric K n)))) = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun v hv ↦
            funext fun m ↦ hvan v ((mem_ker_gradMatrix_iff hhom v).mp hv) m (Or.inl hodd)
        rw [hbot, finrank_bot]; exact Nat.zero_le 1
    · by_cases hodd : Odd n
      · have hvn : v (last hodd) ≠ 0 := fun h0 ↦ hv0 <| funext fun m ↦ by
          by_cases hm : m.1 = n - 1
          · exact (show m = last hodd from Fin.ext hm) ▸ h0
          · exact hvan v hgrad m (Or.inr hm)
        have hzs : (∑ j : Fin (n / 2), v ⟨2 * j.1, by omega⟩ * v ⟨2 * j.1 + 1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [(hgrad_even v hgrad j).2, zero_mul]
        unfold stdOrdinaryQuadric
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrc h)]
        simp only [hodd, ↓reduceDIte, map_add, map_sum, map_mul, map_pow, eval_X, hzs, zero_add]
        exact pow_ne_zero 2 hvn
      · exact (hv0 (funext fun m ↦ hvan v hgrad m (Or.inl hodd))).elim
  · have h2 : (2 : K) ≠ 0 := fun h ↦ hrc (two_eq_zero_iff_ringChar_eq_two.mp h)
    rw [isOrdinaryQuadraticForm_iff_grad_eq_zero_imp h2 hhom]
    intro v hgrad; ext i; have hi := hgrad i
    rw [stdOrdinaryQuadric, ite_eq_right_iff.mpr (fun h ↦ absurd h hrc), map_sum,
      Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne hji]; simp)
        (fun h ↦ (h (Finset.mem_univ i)).elim), pderiv_pow, pderiv_X_self, mul_one] at hi
    simp only [Nat.reduceSub, pow_one, map_mul, Nat.cast_ofNat, map_ofNat, eval_X] at hi
    exact mul_left_cancel₀ h2 (hi.trans (mul_zero 2).symm)

/-- Conormal tangent-hyperplane incidence locus `I_Y ⊆ Y × (ℙ^M)^∨`. -/
@[expose]
def tangentHyperplaneIncidence (K : Type*) [Field K] {M : ℕ} (Y : Set (ℙ K (Fin (M + 1) → K))) :
    Set (ℙ K (Fin (M + 1) → K) × ℙ K (Fin (M + 1) → K)) :=
  {p | p.1 ∈ Y ∧ ∀ v ∈ Projectivization.affineTangentSpace Y p.1, v ⬝ᵥ p.2.rep = 0}

/-- Membership characterization for `tangentHyperplaneIncidence`. -/
theorem mem_tangentHyperplaneIncidence_iff {K : Type*} [Field K] {M : ℕ}
    {Y : Set (ℙ K (Fin (M + 1) → K))} {p : ℙ K (Fin (M + 1) → K) × ℙ K (Fin (M + 1) → K)} :
    p ∈ tangentHyperplaneIncidence K Y ↔
      p.1 ∈ Y ∧ ∀ v ∈ Projectivization.affineTangentSpace Y p.1, v ⬝ᵥ p.2.rep = 0 := Iff.rfl

/-- Dual variety `Y^∨ ⊂ (ℙ^M)^∨`: Zariski closure of tangent hyperplanes along `Y^{sm}`. -/
@[expose]
def dualVariety (K : Type*) [Field K] {M : ℕ} (Y : Set (ℙ K (Fin (M + 1) → K))) :
    Set (ℙ K (Fin (M + 1) → K)) :=
  Projectivization.projZariskiClosure
    (Prod.snd '' {p ∈ tangentHyperplaneIncidence K Y | Projectivization.IsSmoothPoint Y p.1})

/-- Definition unfolding of `dualVariety` as a projective Zariski closure. -/
theorem dualVariety_eq_projZariskiClosure (K : Type*) [Field K] {M : ℕ}
    (Y : Set (ℙ K (Fin (M + 1) → K))) :
    dualVariety K Y = Projectivization.projZariskiClosure
      (Prod.snd '' {p ∈ tangentHyperplaneIncidence K Y |
        Projectivization.IsSmoothPoint Y p.1}) := by
  rw [dualVariety]

/-- Polynomial parametrization of the dual cone of a local polynomial conormal frame `n`. -/
@[expose] noncomputable def dualConePoly {K : Type*} [CommRing K] {M d : ℕ}
    (n : Fin (M - d) → Fin (M + 1) → MvPolynomial (Fin d) K) :
    Fin (M + 1) → MvPolynomial (Fin d ⊕ Fin (M - d)) K :=
  fun i ↦ ∑ a : Fin (M - d), X (Sum.inr a) * rename Sum.inl (n a i)

/-- Coordinate formula for `dualConePoly`. -/
theorem dualConePoly_apply {K : Type*} [CommRing K] {M d : ℕ}
    (n : Fin (M - d) → Fin (M + 1) → MvPolynomial (Fin d) K) (i : Fin (M + 1)) :
    dualConePoly n i = ∑ a : Fin (M - d), X (Sum.inr a) * rename Sum.inl (n a i) := rfl

/-- Over any field `K` and smooth point `x ∈ Y` with `affineConeDim K Y = d + 1` (`d < M`), the
conormal fiber `{H | (x, H) ∈ I_Y}` is `ℙ((T_x Y)ᗮ)` of vector finrank `M - d ≥ 1`. -/
theorem fiber_tangentHyperplaneIncidence_finrank {K : Type*} [Field K] {M d : ℕ}
    (hd : d < M) {Y : Set (ℙ K (Fin (M + 1) → K))} {x : ℙ K (Fin (M + 1) → K)}
    (hx : Projectivization.IsSmoothPoint Y x)
    (hdim : Projectivization.affineConeDim K Y = d + 1) :
    let ann : Submodule K (Fin (M + 1) → K) :=
      { carrier := {h | ∀ v ∈ Projectivization.affineTangentSpace Y x, v ⬝ᵥ h = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun {a b} ha hb v hv ↦ by rw [dotProduct_add, ha v hv, hb v hv, add_zero]
        smul_mem' := fun c {a} ha v hv ↦ by rw [dotProduct_smul, ha v hv, smul_zero] }
    Module.finrank K ann = M - d ∧ 1 ≤ Module.finrank K ann ∧
      {H : ℙ K (Fin (M + 1) → K) | (x, H) ∈ tangentHyperplaneIncidence K Y} =
        (ann.projectivization : Set (ℙ K (Fin (M + 1) → K))) := by
  intro ann
  let φ : (Fin (M + 1) → K) →ₗ[K] (Projectivization.affineTangentSpace Y x →ₗ[K] K) :=
    ⟨⟨fun h ↦ ⟨⟨fun v ↦ v.1 ⬝ᵥ h, fun u v ↦ add_dotProduct u.1 v.1 h⟩,
        fun c v ↦ by simp [smul_dotProduct]⟩, fun a b ↦ by ext v; exact dotProduct_add v.1 a b⟩,
      fun c a ↦ by ext v; simp [dotProduct_smul]⟩
  have hker : LinearMap.ker φ = ann := by ext h; simp [φ, ann, LinearMap.ext_iff]
  have hsurj : Function.Surjective φ := fun f ↦ by
    classical
    obtain ⟨W, hcomp⟩ := (Projectivization.affineTangentSpace Y x).exists_isCompl
    let pr := Submodule.projectionOnto (Projectivization.affineTangentSpace Y x) W hcomp
    refine ⟨fun i ↦ f (pr (Pi.single i 1)), ?_⟩; ext ⟨v, hv⟩
    have hv_eq : v = ∑ i : Fin (M + 1), v i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc (v ⬝ᵥ fun i ↦ f (pr (Pi.single i 1)))
        = f (pr (∑ i, v i • Pi.single i (1 : K))) := by simp [dotProduct, map_sum, map_smul]
      _ = f ⟨v, hv⟩ := by rw [← hv_eq, Submodule.projectionOnto_apply_left hcomp ⟨v, hv⟩]
  have hx' := (Projectivization.isSmoothPoint_def Y x).mp hx
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fin_fun,
    Subspace.dual_finrank_eq, hx'.2, hdim] at hrk
  refine ⟨by omega, by omega, Set.ext fun H ↦ ?_⟩
  change (x ∈ Y ∧ ∀ v ∈ Projectivization.affineTangentSpace Y x, v ⬝ᵥ H.rep = 0) ↔ _
  rw [SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le, H.submodule_eq,
    Submodule.span_singleton_le_iff_mem]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx'.1, h⟩⟩

private lemma pderiv_dualConePoly_inl {K : Type*} [CommRing K] {M d : ℕ}
    (n : Fin (M - d) → Fin (M + 1) → MvPolynomial (Fin d) K) (i : Fin (M + 1)) (j : Fin d) :
    pderiv (Sum.inl j) (dualConePoly n i) =
      ∑ a, X (Sum.inr a) * rename Sum.inl (pderiv j (n a i)) := by
  classical
  simp only [dualConePoly, map_sum, pderiv_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show pderiv (Sum.inl j : Fin d ⊕ Fin (M - d))
      (X (Sum.inr a) : MvPolynomial (Fin d ⊕ Fin (M - d)) K) = 0 by simp [pderiv_X],
    zero_mul, zero_add, pderiv_rename Sum.inl_injective]

private lemma pderiv_dualConePoly_inr {K : Type*} [CommRing K] {M d : ℕ}
    (n : Fin (M - d) → Fin (M + 1) → MvPolynomial (Fin d) K) (i : Fin (M + 1)) (b : Fin (M - d)) :
    pderiv (Sum.inr b) (dualConePoly n i) = rename Sum.inl (n b i) := by
  classical
  have hrn (a : Fin (M - d)) : pderiv (Sum.inr b : Fin d ⊕ Fin (M - d))
      (rename Sum.inl (n a i)) = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ by
    obtain ⟨_, _, hc⟩ := mem_vars_rename Sum.inl (n a i) h; exact Sum.inl_ne_inr hc
  simp only [dualConePoly, map_sum, pderiv_mul, hrn, mul_zero, add_zero]
  rw [Finset.sum_eq_single b (fun a _ hab ↦ by simp [pderiv_X, hab])
    (fun hb ↦ (hb (Finset.mem_univ b)).elim)]; simp

private noncomputable def polyHomogLift {K : Type*} [CommRing K] (σ : Type*) :
    MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
  eval₂Hom (Polynomial.C.comp C) fun i ↦ Polynomial.C (X i) * Polynomial.X

private lemma polyHomogLift_homogeneous {K : Type*} [CommRing K] {σ : Type*} {m : ℕ}
    {h : MvPolynomial σ K} (hh : h.IsHomogeneous m) :
    polyHomogLift σ h = Polynomial.C h * Polynomial.X ^ m := by
  induction hh using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add, add_mul]
  | monomial s a hs =>
    have hm : s.sum (fun _ e ↦ e) = m := by simpa [Finsupp.weight_apply, Finsupp.sum] using hs
    rw [polyHomogLift, eval₂Hom_monomial, RingHom.comp_apply, monomial_eq]
    calc Polynomial.C (C a) * ∏ i ∈ s.support, (Polynomial.C (X i) * Polynomial.X) ^ s i
        = Polynomial.C (C a) * (∏ i ∈ s.support, Polynomial.C (X i ^ s i)) *
            (∏ i ∈ s.support, Polynomial.X ^ s i) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow]; ring
      _ = Polynomial.C (C a * ∏ i ∈ s.support, X i ^ s i) * Polynomial.X ^ m := by
          rw [← map_prod Polynomial.C, ← map_mul, Finset.prod_pow_eq_pow_sum, ← hm]; rfl

private lemma polyHomogLift_coeff {K : Type*} [CommRing K] {σ : Type*} (p : MvPolynomial σ K)
    (m : ℕ) : (polyHomogLift σ p).coeff m = homogeneousComponent m p := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  have hterm (k : ℕ) : Polynomial.lcoeff (MvPolynomial σ K) m
      (polyHomogLift σ (homogeneousComponent k p)) =
      if m = k then homogeneousComponent m p else 0 := by
    rw [Polynomial.lcoeff_apply, polyHomogLift_homogeneous (homogeneousComponent_isHomogeneous k p),
      Polynomial.coeff_C_mul_X_pow]
    by_cases hk : m = k; · subst hk; simp
    · simp [hk]
  simp_rw [hterm, Finset.sum_ite_eq]; split_ifs with hm
  · rfl
  · exact (homogeneousComponent_eq_zero m p (by simpa using hm)).symm

private lemma homogeneousComponent_totalDegree_ne_zero {K : Type*} [CommRing K]
    {σ : Type*} [Finite σ] {r : MvPolynomial σ K} (hr : r ≠ 0) :
    homogeneousComponent r.totalDegree r ≠ 0 := fun h0 ↦ by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨s, hs_mem, hs_deg⟩ := r.support.exists_mem_eq_sup (support_nonempty.mpr hr)
    (fun s ↦ s.sum fun _ e ↦ e)
  have hdeg : r.totalDegree = s.degree := by
    rw [totalDegree, hs_deg, Finsupp.degree_eq_sum]; exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s) h0
  rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ absurd hdeg.symm h)] at hc
  exact mem_support_iff.mp hs_mem (by simpa using hc)

private lemma polyHomogLift_ne_zero {K : Type*} [CommRing K] {σ : Type*} [Finite σ]
    {r : MvPolynomial σ K} (hr : r ≠ 0) : polyHomogLift σ r ≠ 0 := fun h ↦
  homogeneousComponent_totalDegree_ne_zero hr <| by
    have := congrArg (fun P : Polynomial _ ↦ P.coeff r.totalDegree) h
    rwa [polyHomogLift_coeff, Polynomial.coeff_zero] at this

private lemma polyHomogLift_natDegree {K : Type*} [CommRing K] {σ : Type*}
    [Finite σ] {r : MvPolynomial σ K} (hr : r ≠ 0) :
    (polyHomogLift σ r).natDegree = r.totalDegree :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [polyHomogLift_coeff]; exact homogeneousComponent_eq_zero k r hk)
    (Polynomial.le_natDegree_of_ne_zero <| by
      rw [polyHomogLift_coeff]; exact homogeneousComponent_totalDegree_ne_zero hr)

private lemma eq_C_of_isHomogeneous_zero {K : Type*} [CommRing K] {σ : Type*} [Finite σ]
    {r : MvPolynomial σ K} (hr : r.IsHomogeneous 0) : r = C (r.coeff 0) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  ext s; by_cases hs : s = 0; · subst hs; simp
  · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs)]; by_contra hc
    have hw := hr hc; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hw
    exact hs (Finsupp.ext fun i ↦ by simpa using Finset.sum_eq_zero_iff.mp hw i (Finset.mem_univ i))


/-! ### Section 2: Smooth Locus of an Irreducible Dual Hypersurface -/

/-- Smooth locus `Y^{∨, sm}` of a dual hypersurface cut out by `Δ`. -/
@[expose]
def dualHypersurfaceSmoothLocus {K : Type*} [Field K] {M : ℕ}
    (Δ : MvPolynomial (Fin (M + 1)) K) : Set (ℙ K (Fin (M + 1) → K)) :=
  {H | eval H.rep Δ = 0 ∧ ∃ i : Fin (M + 1), eval H.rep (pderiv i Δ) ≠ 0}

/-- Membership characterization for `dualHypersurfaceSmoothLocus`. -/
theorem mem_dualHypersurfaceSmoothLocus_iff {K : Type*} [Field K] {M : ℕ}
    {Δ : MvPolynomial (Fin (M + 1)) K} {H : ℙ K (Fin (M + 1) → K)} :
    H ∈ dualHypersurfaceSmoothLocus Δ ↔
      eval H.rep Δ = 0 ∧ ∃ i : Fin (M + 1), eval H.rep (pderiv i Δ) ≠ 0 := Iff.rfl

/-- For an irreducible homogeneous form `Δ`, no nonzero partial derivative `∂_i Δ` is divisible by
`Δ` (so the singular locus `V₊(Δ, ∇Δ)` is a proper closed subset of `V₊(Δ)`). -/
theorem not_dvd_pderiv_of_irreducible {K : Type*} [Field K] {M δ : ℕ}
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ_irr : Irreducible Δ) (hΔ_hom : Δ.IsHomogeneous δ)
    {i : Fin (M + 1)} (hi : pderiv i Δ ≠ 0) : ¬ (Δ ∣ pderiv i Δ) := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun h ↦ hi (by rw [hq, h, mul_zero])
  have hδ0 : 0 < δ := by
    by_contra! h0; rw [show δ = 0 by omega] at hΔ_hom
    exact hi (by rw [eq_C_of_isHomogeneous_zero hΔ_hom, pderiv_C])
  have hpdeg : (pderiv i Δ).totalDegree ≤ δ - 1 := Finset.sup_le fun m hm ↦ by
    have hne : (pderiv i Δ).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hw := hΔ_hom (fun h0 ↦ hne (by rw [h0, zero_mul]))
    change (Finsupp.weight fun _ ↦ (1 : ℕ)) (m + Finsupp.single i 1) = δ at hw
    rw [← Finsupp.degree_eq_weight_one, map_add, Finsupp.degree_single] at hw
    change m.sum (fun _ e ↦ e) ≤ δ - 1; rw [show m.sum (fun _ e ↦ e) = m.degree from rfl]; omega
  have hnat := congrArg Polynomial.natDegree (by rw [← map_mul, ← hq] :
    polyHomogLift (Fin (M + 1)) (K := K) (pderiv i Δ) =
      polyHomogLift (Fin (M + 1)) (K := K) Δ * polyHomogLift (Fin (M + 1)) (K := K) q)
  rw [Polynomial.natDegree_mul (polyHomogLift_ne_zero hΔ_irr.ne_zero) (polyHomogLift_ne_zero hq0),
    polyHomogLift_natDegree hi, polyHomogLift_homogeneous hΔ_hom,
    Polynomial.natDegree_C_mul_X_pow _ _ hΔ_irr.ne_zero, polyHomogLift_natDegree hq0] at hnat
  omega

end PaperLib.AlgebraicGeometry.Cohomology.Etale
