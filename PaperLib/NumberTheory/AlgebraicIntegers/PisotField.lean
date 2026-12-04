module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Galois Conjugates of Polynomial Evaluations and Pisot Numbers in Real Number Fields

This module develops two foundational results in the algebraic theory of Pisot numbers and real
algebraic number fields:

1. **Galois conjugates of polynomial evaluations**: For any algebraic element `δ` over a field `F`
   and any polynomial `G : F[X]`, `(minpoly F (aeval δ G)).natDegree ≤ (minpoly F δ).natDegree`,
   the conjugate root set `(minpoly F (aeval δ G)).rootSet Ω` in an algebraically closed extension
   `Ω` equals the image `(fun z ↦ aeval z G) '' (minpoly F δ).rootSet Ω`, and in characteristic
   zero equality of degrees holds if and only if `z ↦ aeval z G` is injective on
   `(minpoly F δ).rootSet Ω`.
2. **Salem's full-degree Pisot theorem and multiplicative closure** (R. Salem, *Algebraic Numbers
   and Fourier Analysis*, Heath, 1963, Ch. I, Theorem 2): Every real-embedded number field
   `(K, ι : K →+* ℝ)` contains a Pisot number `ι α` of full algebraic degree `Module.finrank ℚ K`;
   full-degree Pisot numbers in `(K, ι)` are closed under multiplication (preserving full degree);
   every positive integer power `θ ^ k` (`1 ≤ k`) of a Pisot number `θ` is a Pisot number of the
   same degree as `θ`; and the equal-degree hypothesis in multiplicative closure is sharp, witnessed
   by `2` and `Real.goldenRatio` in `ℚ⟮Real.goldenRatio⟯`.

## Main declarations

* `NumberField.minpoly_dvd_comp_aeval`, `NumberField.natDegree_minpoly_aeval_le`,
  `NumberField.rootSet_minpoly_aeval`, `NumberField.injOn_aeval_rootSet_minpoly_iff_natDegree_eq`,
  `NumberField.injOn_aeval_rootSet_minpoly_of_natDegree_eq`: degree inequality, complex/algebraic-
  closure root-set image formula, and injectivity criterion for polynomial evaluations `aeval δ G`.
* `NumberField.isPisot_and_natDegree_eq_finrank_iff`: complex-embedding characterization of
  full-degree Pisot elements in a real-embedded number field `(K, ι)`.
* `NumberField.exists_isPisot_of_ringHom_real`, `NumberField.exists_isPisot_mem_intermediateField`:
  Salem's existence theorem for full-degree Pisot numbers in real number fields.
* `NumberField.isPisot_mul_of_natDegree_eq`, `NumberField.isPisot_mul_of_mem_intermediateField`,
  `NumberField.isPisot_pow_of_pos`: multiplicative closure of full-degree Pisot numbers and
  degree-preserving positive-power stability.
* `NumberField.minpoly_int_goldenRatio`, `NumberField.natDegree_minpoly_rat_goldenRatio`,
  `NumberField.not_isPisot_two_mul_goldenRatio`,
  `NumberField.pisot_mul_degree_sharpness_goldenRatio`: concrete sharpness witness showing that the
  product `2 * Real.goldenRatio` of unequal-degree Pisot numbers in `ℚ⟮Real.goldenRatio⟯` is not a
  Pisot number.
-/

public section

open Polynomial IntermediateField
open scoped NNReal ENNReal NumberField

namespace NumberField

section PolynomialEvaluationConjugates

/-- For any `δ` in an `F`-algebra `E` and any `G : F[X]`, `minpoly F δ` divides
`(minpoly F (aeval δ G)).comp G`. -/
theorem minpoly_dvd_comp_aeval {F E : Type*} [Field F] [Field E] [Algebra F E] {δ : E}
    (G : F[X]) : minpoly F δ ∣ (minpoly F (Polynomial.aeval δ G)).comp G := by
  refine minpoly.dvd F δ ?_
  rw [aeval_comp]
  exact minpoly.aeval F (aeval δ G)

private lemma aeval_mem_adjoin_simple {F E : Type*} [Field F] [Field E] [Algebra F E] (δ : E)
    (G : F[X]) : aeval δ G ∈ F⟮δ⟯ := by
  let δ₀ : F⟮δ⟯ := AdjoinSimple.gen F δ
  have heq : ((aeval δ₀ G : F⟮δ⟯) : E) = aeval δ G := by
    simp [δ₀]
  exact heq ▸ (aeval δ₀ G).2

private lemma isIntegral_aeval_of_isAlgebraic {F E : Type*} [Field F] [Field E] [Algebra F E]
    {δ : E} (hδ : IsAlgebraic F δ) (G : F[X]) : IsIntegral F (aeval δ G) := by
  have hmem : aeval δ G ∈ F⟮δ⟯ := aeval_mem_adjoin_simple δ G
  have : FiniteDimensional F F⟮δ⟯ := adjoin.finiteDimensional hδ.isIntegral
  exact (Algebra.IsIntegral.isIntegral (R := F) (⟨aeval δ G, hmem⟩ : F⟮δ⟯)).map F⟮δ⟯.val

/-- Evaluating a polynomial `G : F[X]` at an algebraic element `δ` cannot increase the minimal
polynomial degree over `F`. -/
theorem natDegree_minpoly_aeval_le {F E : Type*} [Field F] [Field E] [Algebra F E] {δ : E}
    (hδ : IsAlgebraic F δ) (G : F[X]) :
    (minpoly F (aeval δ G)).natDegree ≤ (minpoly F δ).natDegree := by
  have hle : F⟮aeval δ G⟯ ≤ F⟮δ⟯ :=
    adjoin_simple_le_iff.mpr (aeval_mem_adjoin_simple δ G)
  have : FiniteDimensional F F⟮δ⟯ := adjoin.finiteDimensional hδ.isIntegral
  have hβ : IsIntegral F (aeval δ G) := isIntegral_aeval_of_isAlgebraic hδ G
  rw [← adjoin.finrank hβ, ← adjoin.finrank hδ.isIntegral]
  exact Submodule.finrank_mono (show F⟮aeval δ G⟯.toSubalgebra.toSubmodule ≤
    F⟮δ⟯.toSubalgebra.toSubmodule from hle)

/-- In any algebraically closed `F`-algebra `Ω`, the conjugate root set of `aeval δ G` over `F` is
the image under `z ↦ aeval z G` of the conjugate root set of `δ`. -/
theorem rootSet_minpoly_aeval {F E : Type*} (Ω : Type*) [Field F] [Field E] [Algebra F E]
    [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] {δ : E} (hδ : IsAlgebraic F δ) (G : F[X]) :
    (minpoly F (aeval δ G)).rootSet Ω = (fun z : Ω ↦ aeval z G) '' (minpoly F δ).rootSet Ω := by
  have hδ_int : IsIntegral F δ := hδ.isIntegral
  have hβ_int : IsIntegral F (aeval δ G) := isIntegral_aeval_of_isAlgebraic hδ G
  ext w
  constructor
  · intro hw
    let β : E := aeval δ G
    have hle : F⟮β⟯ ≤ F⟮δ⟯ := adjoin_simple_le_iff.mpr (aeval_mem_adjoin_simple δ G)
    have : FiniteDimensional F F⟮δ⟯ := adjoin.finiteDimensional hδ_int
    let pb := adjoin.powerBasis hβ_int
    have hmin_pb : minpoly F pb.gen = minpoly F β := by
      simpa [pb, β] using (minpoly.algebraMap_eq F⟮β⟯.val.injective pb.gen).symm
    have hw_eval : aeval w (minpoly F pb.gen) = 0 := by
      rw [hmin_pb]
      exact aeval_eq_zero_of_mem_rootSet hw
    let σ₁ : F⟮β⟯ →ₐ[F] Ω := pb.lift w hw_eval
    have hσ₁_gen : σ₁ pb.gen = w := pb.lift_gen w hw_eval
    let inc : F⟮β⟯ →ₐ[F] F⟮δ⟯ := inclusion hle
    let instAlg1 : Algebra F⟮β⟯ F⟮δ⟯ := inc.toRingHom.toAlgebra
    let instAlg2 : Algebra F⟮β⟯ Ω := σ₁.toRingHom.toAlgebra
    have instTower : IsScalarTower F F⟮β⟯ F⟮δ⟯ :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (inc.commutes r).symm
    have instFD : FiniteDimensional F⟮β⟯ F⟮δ⟯ := Module.Finite.right F F⟮β⟯ F⟮δ⟯
    have instAlg : Algebra.IsAlgebraic F⟮β⟯ F⟮δ⟯ := Algebra.IsAlgebraic.of_finite F⟮β⟯ F⟮δ⟯
    let σ₂ : F⟮δ⟯ →ₐ[F⟮β⟯] Ω := IsAlgClosed.lift
    let σ : F⟮δ⟯ →ₐ[F] Ω :=
      { σ₂.toRingHom with
        commutes' := fun r ↦ by
          change σ₂ (algebraMap F F⟮δ⟯ r) = algebraMap F Ω r
          rw [← inc.commutes r]
          exact (σ₂.commutes (algebraMap F F⟮β⟯ r)).trans (σ₁.commutes r) }
    let δ₀ : F⟮δ⟯ := AdjoinSimple.gen F δ
    refine ⟨σ δ₀, ?_, ?_⟩
    · rw [mem_rootSet_of_ne (minpoly.ne_zero hδ_int)]
      have h0 : aeval δ₀ (minpoly F δ) = 0 := by
        apply Subtype.ext
        change F⟮δ⟯.val (aeval δ₀ (minpoly F δ)) = 0
        rw [← aeval_algHom_apply F⟮δ⟯.val δ₀ (minpoly F δ)]
        exact minpoly.aeval F δ
      rw [aeval_algHom_apply σ δ₀ (minpoly F δ), h0, map_zero]
    · have hinc : inc pb.gen = aeval δ₀ G := by
        apply Subtype.ext
        simp [inc, pb, β, δ₀]
      calc aeval (σ δ₀) G = σ (aeval δ₀ G) := aeval_algHom_apply σ δ₀ G
        _ = σ₂ (inc pb.gen) := by rw [← hinc]; rfl
        _ = σ₁ pb.gen := σ₂.commutes pb.gen
        _ = w := hσ₁_gen
  · rintro ⟨z, hz, rfl⟩
    rw [mem_rootSet_of_ne (minpoly.ne_zero hβ_int)]
    have hdvd := minpoly_dvd_comp_aeval (δ := δ) G
    have hcomp : aeval z ((minpoly F (aeval δ G)).comp G) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (aeval_eq_zero_of_mem_rootSet hz)
    rwa [aeval_comp] at hcomp

/-- Over a field `F` of characteristic zero, `z ↦ aeval z G` is injective on
`(minpoly F δ).rootSet Ω` if and only if `minpoly F (aeval δ G)` and `minpoly F δ` have equal
degree. -/
theorem injOn_aeval_rootSet_minpoly_iff_natDegree_eq {F E : Type*} (Ω : Type*) [Field F]
    [CharZero F] [Field E] [Algebra F E] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] {δ : E}
    (hδ : IsAlgebraic F δ) (G : F[X]) :
    Set.InjOn (fun z : Ω ↦ aeval z G) ((minpoly F δ).rootSet Ω) ↔
      (minpoly F (aeval δ G)).natDegree = (minpoly F δ).natDegree := by
  classical
  have hδ_int : IsIntegral F δ := hδ.isIntegral
  have hβ_int : IsIntegral F (aeval δ G) := isIntegral_aeval_of_isAlgebraic hδ G
  have hcard_δ : Fintype.card ((minpoly F δ).rootSet Ω) = (minpoly F δ).natDegree :=
    card_rootSet_eq_natDegree (minpoly.irreducible hδ_int).separable (IsAlgClosed.splits _)
  have hcard_β : Fintype.card ((minpoly F (aeval δ G)).rootSet Ω) =
      (minpoly F (aeval δ G)).natDegree :=
    card_rootSet_eq_natDegree (minpoly.irreducible hβ_int).separable (IsAlgClosed.splits _)
  have himg := rootSet_minpoly_aeval Ω hδ G
  let S : Finset Ω := ((minpoly F δ).rootSet Ω).toFinset
  let T : Finset Ω := ((minpoly F (aeval δ G)).rootSet Ω).toFinset
  have hST : T = S.image (fun z : Ω ↦ aeval z G) := by
    ext w
    simp [S, T, himg]
  have hS_card : S.card = (minpoly F δ).natDegree := by
    simpa [S, Set.toFinset_card] using hcard_δ
  have hT_card : T.card = (minpoly F (aeval δ G)).natDegree := by
    simpa [T, Set.toFinset_card] using hcard_β
  have hS_coe : (S : Set Ω) = (minpoly F δ).rootSet Ω := Set.coe_toFinset _
  rw [← hS_coe, ← hS_card, ← hT_card, hST]
  exact Finset.card_image_iff.symm

/-- Over a field `F` of characteristic zero, if `minpoly F (aeval δ G)` has the same degree as
`minpoly F δ`, then `z ↦ aeval z G` is injective on `(minpoly F δ).rootSet Ω`. -/
theorem injOn_aeval_rootSet_minpoly_of_natDegree_eq {F E : Type*} (Ω : Type*) [Field F]
    [CharZero F] [Field E] [Algebra F E] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] {δ : E}
    (hδ : IsAlgebraic F δ) {G : F[X]}
    (hdeg : (minpoly F (aeval δ G)).natDegree = (minpoly F δ).natDegree) :
    Set.InjOn (fun z : Ω ↦ aeval z G) ((minpoly F δ).rootSet Ω) :=
  (injOn_aeval_rootSet_minpoly_iff_natDegree_eq Ω hδ G).mpr hdeg

end PolynomialEvaluationConjugates

section SalemPisotField

private lemma minpoly_rat_ringHom_real {K : Type*} [Field K] [CharZero K] (ι : K →+* ℝ) (α : K) :
    minpoly ℚ (ι α) = minpoly ℚ α :=
  minpoly.algHom_eq ι.toRatAlgHom ι.injective α

private lemma isIntegral_int_iff_ringHom_real {K : Type*} [Field K] (ι : K →+* ℝ) (α : K) :
    IsIntegral ℤ (ι α) ↔ IsIntegral ℤ α := by
  constructor
  · rintro ⟨p, hp_mon, hp_eval⟩
    refine ⟨p, hp_mon, ι.injective ?_⟩
    rw [map_zero, ← hp_eval, hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  · exact fun h ↦ h.map ι.toIntAlgHom

private lemma mem_rootSet_minpoly_rat_iff_exists_ringHom {K : Type*} [Field K] [NumberField K]
    (α : K) (z : ℂ) :
    z ∈ (minpoly ℚ α).rootSet ℂ ↔ ∃ φ : K →+* ℂ, φ α = z := by
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  constructor
  · intro hz
    let pb := adjoin.powerBasis hα_int
    have hmin_pb : minpoly ℚ pb.gen = minpoly ℚ α := by
      simpa [pb] using (minpoly.algebraMap_eq ℚ⟮α⟯.val.injective pb.gen).symm
    have hz_eval : aeval z (minpoly ℚ pb.gen) = 0 := by
      rw [hmin_pb]
      exact aeval_eq_zero_of_mem_rootSet hz
    let σ₁ : ℚ⟮α⟯ →ₐ[ℚ] ℂ := pb.lift z hz_eval
    let instAlg1 : Algebra ℚ⟮α⟯ K := ℚ⟮α⟯.val.toRingHom.toAlgebra
    let instAlg2 : Algebra ℚ⟮α⟯ ℂ := σ₁.toRingHom.toAlgebra
    have instTower : IsScalarTower ℚ ℚ⟮α⟯ K :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (ℚ⟮α⟯.val.commutes r).symm
    have instFD : FiniteDimensional ℚ⟮α⟯ K := Module.Finite.right ℚ ℚ⟮α⟯ K
    have instAlg : Algebra.IsAlgebraic ℚ⟮α⟯ K := Algebra.IsAlgebraic.of_finite ℚ⟮α⟯ K
    let σ₂ : K →ₐ[ℚ⟮α⟯] ℂ := IsAlgClosed.lift
    refine ⟨σ₂.toRingHom, ?_⟩
    calc σ₂ (ℚ⟮α⟯.val pb.gen) = σ₁ pb.gen := σ₂.commutes pb.gen
      _ = z := pb.lift_gen z hz_eval
  · rintro ⟨φ, rfl⟩
    rw [mem_rootSet_of_ne (minpoly.ne_zero hα_int)]
    have h := aeval_algHom_apply φ.toRatAlgHom α (minpoly ℚ α)
    rw [minpoly.aeval ℚ α, map_zero] at h
    exact h

/-- In a number field `K` equipped with a real embedding `ι : K →+* ℝ`, `ι α` is a Pisot number of
full algebraic degree `Module.finrank ℚ K` if and only if `α` is an algebraic integer with
`1 < ι α` and `‖φ α‖ < 1` at every complex embedding `φ ≠ Complex.ofRealHom.comp ι`. -/
theorem isPisot_and_natDegree_eq_finrank_iff {K : Type*} [Field K] [NumberField K] (ι : K →+* ℝ)
    {α : K} :
    TauCeti.IsPisot (ι α) ∧ (minpoly ℚ (ι α)).natDegree = Module.finrank ℚ K ↔
      IsIntegral ℤ α ∧ 1 < ι α ∧ ∀ φ : K →+* ℂ, φ ≠ Complex.ofRealHom.comp ι → ‖φ α‖ < 1 := by
  let φ₀ : K →+* ℂ := Complex.ofRealHom.comp ι
  have hα_rat : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  constructor
  · rintro ⟨hP, hdeg⟩
    rw [TauCeti.isPisot_iff_rootSet_minpoly_rat] at hP
    rcases hP with ⟨h1, hint, hconj⟩
    refine ⟨(isIntegral_int_iff_ringHom_real ι α).mp hint, h1, fun φ hne ↦ ?_⟩
    rw [minpoly_rat_ringHom_real] at hdeg hconj
    have htop : ℚ⟮α⟯ = ⊤ := by
      apply IntermediateField.toSubalgebra_injective
      apply Subalgebra.toSubmodule_injective
      exact Submodule.eq_top_of_finrank_eq ((adjoin.finrank hα_rat).trans hdeg)
    have hval_ne : φ α ≠ (ι α : ℂ) := by
      intro heq
      apply hne
      let pb := adjoin.powerBasis hα_rat
      have hcomp : φ.toRatAlgHom.comp ℚ⟮α⟯.val = φ₀.toRatAlgHom.comp ℚ⟮α⟯.val := by
        refine pb.algHom_ext ?_
        simpa [pb, φ₀] using heq
      ext x
      have hx : x ∈ ℚ⟮α⟯ := htop ▸ mem_top
      exact AlgHom.congr_fun hcomp ⟨x, hx⟩
    exact hconj (φ α) ((mem_rootSet_minpoly_rat_iff_exists_ringHom α (φ α)).mpr ⟨φ, rfl⟩) hval_ne
  · rintro ⟨hint, h1, hφ⟩
    have hprim : ℚ⟮α⟯ = ⊤ := by
      rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun x ↦ IsAlgClosed.splits _) α
        φ₀.toRatAlgHom]
      intro ψ hψ
      by_contra hne
      have hne_rh : ψ.toRingHom ≠ φ₀ := fun h ↦
        hne (AlgHom.ext fun x ↦ (RingHom.congr_fun h x).symm)
      have hlt : ‖ψ.toRingHom α‖ < 1 := hφ ψ.toRingHom hne_rh
      have hgt : 1 < ‖φ₀ α‖ := by
        simpa [φ₀, abs_of_pos (zero_lt_one.trans h1)] using h1
      change ‖ψ α‖ < 1 at hlt
      rw [← hψ] at hlt
      exact (hlt.trans hgt).false
    have hdeg : (minpoly ℚ (ι α)).natDegree = Module.finrank ℚ K := by
      rw [minpoly_rat_ringHom_real, ← adjoin.finrank hα_rat, hprim]
      exact finrank_top'
    refine ⟨TauCeti.isPisot_iff_rootSet_minpoly_rat.mpr ⟨h1,
      (isIntegral_int_iff_ringHom_real ι α).mpr hint, ?_⟩, hdeg⟩
    rw [minpoly_rat_ringHom_real]
    intro z hz hne
    obtain ⟨φ, rfl⟩ := (mem_rootSet_minpoly_rat_iff_exists_ringHom α z).mp hz
    exact hφ φ fun h ↦ hne (by simp [h])

/-- **Salem's full-degree Pisot existence theorem**: For every number field `K` equipped with a
real embedding `ι : K →+* ℝ`, there exists `α : K` such that `ι α` is a Pisot number of algebraic
degree `Module.finrank ℚ K`. -/
theorem exists_isPisot_of_ringHom_real {K : Type*} [Field K] [NumberField K] (ι : K →+* ℝ) :
    ∃ α : K, TauCeti.IsPisot (ι α) ∧ (minpoly ℚ (ι α)).natDegree = Module.finrank ℚ K := by
  classical
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h1 : Module.finrank ℚ K = 1
  · refine ⟨2, ?_, ?_⟩
    · rw [map_ofNat]
      exact TauCeti.isPisot_ofNat 2
    · rw [map_ofNat, h1, show (2 : ℝ) = algebraMap ℚ ℝ 2 by norm_num,
        minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℚ ℝ).injective]
      exact natDegree_X_sub_C 2
  · have h2 : 2 ≤ Module.finrank ℚ K := by omega
    let φ₀ : K →+* ℂ := Complex.ofRealHom.comp ι
    let w₀ : InfinitePlace K := InfinitePlace.mk φ₀
    have hw₀_real : InfinitePlace.IsReal w₀ :=
      ⟨φ₀, ComplexEmbedding.isReal_iff.mpr (by ext x; simp [φ₀]), rfl⟩
    have hfac_ne : mixedEmbedding.convexBodyLTFactor K ≠ 0 :=
      mixedEmbedding.convexBodyLTFactor_ne_zero K
    have hmb_lt : mixedEmbedding.minkowskiBound K ↑1 < ⊤ :=
      mixedEmbedding.minkowskiBound_lt_top K ↑1
    let B : ℝ≥0 := (mixedEmbedding.minkowskiBound K ↑1).toNNReal /
      mixedEmbedding.convexBodyLTFactor K + 1
    have hB : mixedEmbedding.minkowskiBound K ↑1 <
        (mixedEmbedding.convexBodyLTFactor K : ℝ≥0∞) * (B : ℝ≥0∞) := by
      have hnn : (mixedEmbedding.minkowskiBound K ↑1).toNNReal <
          mixedEmbedding.convexBodyLTFactor K * B := by
        dsimp [B]
        rw [mul_add, mul_div_cancel₀ _ hfac_ne, mul_one]
        exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hfac_ne)
      calc mixedEmbedding.minkowskiBound K ↑1 =
            ((mixedEmbedding.minkowskiBound K ↑1).toNNReal : ℝ≥0∞) :=
              (ENNReal.coe_toNNReal hmb_lt.ne).symm
        _ < ((mixedEmbedding.convexBodyLTFactor K * B : ℝ≥0) : ℝ≥0∞) :=
              ENNReal.coe_lt_coe.mpr hnn
        _ = (mixedEmbedding.convexBodyLTFactor K : ℝ≥0∞) * (B : ℝ≥0∞) :=
              ENNReal.coe_mul _ _
    have hvol : mixedEmbedding.minkowskiBound K ↑1 <
        MeasureTheory.volume
          (mixedEmbedding.convexBodyLT K (fun w ↦ if w = w₀ then B else 1)) := by
      rw [mixedEmbedding.convexBodyLT_volume,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
      simp_rw [ite_pow, one_pow]
      rw [Finset.prod_ite_eq']
      simp_rw [Finset.notMem_erase, ite_false, InfinitePlace.mult, hw₀_real, ite_true, one_mul,
        pow_one]
      exact hB
    obtain ⟨a, ha_ne, ha_lt⟩ := mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt K hvol
    have ha_other : ∀ w : InfinitePlace K, w ≠ w₀ → w (a : K) < 1 := by
      intro w hw
      simpa [hw] using ha_lt w
    have hex_other : ∃ w₁ : InfinitePlace K, w₁ ≠ w₀ := by
      by_contra! hall
      have hsum := InfinitePlace.sum_mult_eq (K := K)
      rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ (hw (hall w)).elim) (by simp),
        hw₀_real.mult_eq_one] at hsum
      omega
    obtain ⟨w₁, hw₁⟩ := hex_other
    have hprod_erase_lt : ∏ w ∈ Finset.univ.erase w₀, w (a : K) ^ InfinitePlace.mult w < 1 := by
      rw [← Finset.prod_const_one]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun w _ ↦ ?_) (fun w hw ↦ ?_)
        ⟨w₁, Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ w₁⟩⟩
      · exact pow_pos (InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha_ne)) _
      · exact pow_lt_one₀ (apply_nonneg _ _) (ha_other w (Finset.ne_of_mem_erase hw))
          InfinitePlace.mult_ne_zero
    have hnorm_ge : (1 : ℝ) ≤ |Algebra.norm ℚ (a : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha_ne)
    have hw₀_gt : 1 < w₀ (a : K) := by
      have hprod := InfinitePlace.prod_eq_abs_norm (a : K)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), hw₀_real.mult_eq_one,
        pow_one] at hprod
      have hpos_w₀ : 0 < w₀ (a : K) :=
        InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha_ne)
      nlinarith
    have hw₀_eq : w₀ (a : K) = |ι a| := by
      simp [w₀, φ₀]
    let b : 𝓞 K := if 0 ≤ ι a then a else -a
    refine ⟨(b : K), (isPisot_and_natDegree_eq_finrank_iff ι).mpr ⟨b.2, ?_, ?_⟩⟩
    · have hb_val : ι (b : K) = |ι a| := by
        dsimp [b]
        split_ifs with hsign
        · exact (abs_of_nonneg hsign).symm
        · push_cast
          rw [map_neg, abs_of_neg (lt_of_not_ge hsign)]
      rwa [hb_val, ← hw₀_eq]
    · intro φ hφ
      have hmk_ne : InfinitePlace.mk φ ≠ w₀ := by
        intro hmk
        rw [InfinitePlace.mk_eq_iff] at hmk
        rcases hmk with rfl | hstar
        · exact hφ rfl
        · apply hφ
          ext x
          have hx := congr_arg star (RingHom.congr_fun hstar x)
          simpa [φ₀] using hx
      have hnorm_eq : ‖φ (b : K)‖ = (InfinitePlace.mk φ) (a : K) := by
        rw [← InfinitePlace.apply]
        dsimp [b]
        split_ifs <;> simp
      rw [hnorm_eq]
      exact ha_other (InfinitePlace.mk φ) hmk_ne

/-- Specialization of Salem's full-degree Pisot existence theorem to any finite-dimensional
intermediate field `K : IntermediateField ℚ ℝ`. -/
theorem exists_isPisot_mem_intermediateField (K : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K] :
    ∃ α ∈ K, TauCeti.IsPisot α ∧ (minpoly ℚ α).natDegree = Module.finrank ℚ K := by
  have : NumberField K := {}
  obtain ⟨α, hP, hdeg⟩ := exists_isPisot_of_ringHom_real K.val.toRingHom
  exact ⟨α, α.2, hP, hdeg⟩

/-- **Salem's multiplicative closure theorem**: In a number field `K` with real embedding
`ι : K →+* ℝ`, the product of two full-degree Pisot numbers is again a full-degree Pisot number. -/
theorem isPisot_mul_of_natDegree_eq {K : Type*} [Field K] [NumberField K] (ι : K →+* ℝ)
    {α β : K} (hα : TauCeti.IsPisot (ι α)) (hβ : TauCeti.IsPisot (ι β))
    (hdα : (minpoly ℚ (ι α)).natDegree = Module.finrank ℚ K)
    (hdβ : (minpoly ℚ (ι β)).natDegree = Module.finrank ℚ K) :
    TauCeti.IsPisot (ι (α * β)) ∧ (minpoly ℚ (ι (α * β))).natDegree = Module.finrank ℚ K := by
  obtain ⟨hint_α, h1_α, hφ_α⟩ := (isPisot_and_natDegree_eq_finrank_iff ι).mp ⟨hα, hdα⟩
  obtain ⟨hint_β, h1_β, hφ_β⟩ := (isPisot_and_natDegree_eq_finrank_iff ι).mp ⟨hβ, hdβ⟩
  refine (isPisot_and_natDegree_eq_finrank_iff ι).mpr ⟨hint_α.mul hint_β, ?_, ?_⟩
  · rw [map_mul]
    nlinarith
  · intro φ hne
    rw [map_mul, norm_mul]
    nlinarith [norm_nonneg (φ α), norm_nonneg (φ β), hφ_α φ hne, hφ_β φ hne]

/-- Multiplicative closure of full-degree Pisot numbers inside a finite-dimensional intermediate
field `K : IntermediateField ℚ ℝ`. -/
theorem isPisot_mul_of_mem_intermediateField {K : IntermediateField ℚ ℝ}
    [FiniteDimensional ℚ K] {α β : ℝ} (hαK : α ∈ K) (hβK : β ∈ K) (hα : TauCeti.IsPisot α)
    (hβ : TauCeti.IsPisot β) (hdα : (minpoly ℚ α).natDegree = Module.finrank ℚ K)
    (hdβ : (minpoly ℚ β).natDegree = Module.finrank ℚ K) :
    TauCeti.IsPisot (α * β) ∧ (minpoly ℚ (α * β)).natDegree = Module.finrank ℚ K := by
  have : NumberField K := {}
  exact isPisot_mul_of_natDegree_eq K.val.toRingHom (α := ⟨α, hαK⟩) (β := ⟨β, hβK⟩) hα hβ hdα hdβ

/-- Every positive integer power `θ ^ k` (`1 ≤ k`) of a Pisot number `θ` is a Pisot number of the
same algebraic degree over `ℚ` as `θ`. -/
theorem isPisot_pow_of_pos {θ : ℝ} (hθ : TauCeti.IsPisot θ) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.IsPisot (θ ^ k) ∧ (minpoly ℚ (θ ^ k)).natDegree = (minpoly ℚ θ).natDegree := by
  have hθ_rat : IsIntegral ℚ θ := hθ.isIntegral.tower_top
  let K : IntermediateField ℚ ℝ := ℚ⟮θ⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hθ_rat
  have hfin : (minpoly ℚ θ).natDegree = Module.finrank ℚ K := (adjoin.finrank hθ_rat).symm
  rw [hfin]
  refine Nat.le_induction ?_ (fun n _ ih ↦ ?_) k hk
  · simpa using ⟨hθ, hfin⟩
  · rw [pow_succ]
    exact isPisot_mul_of_mem_intermediateField (K := K) (pow_mem (mem_adjoin_simple_self ℚ θ) n)
      (mem_adjoin_simple_self ℚ θ) ih.1 hθ ih.2 hfin

end SalemPisotField

section GoldenRatioSharpness

/-- The minimal polynomial of `Real.goldenRatio` over `ℤ` is `X ^ 2 - X - 1`. -/
theorem minpoly_int_goldenRatio : minpoly ℤ Real.goldenRatio = X ^ 2 - X - 1 := by
  have hP : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have haeval : aeval Real.goldenRatio (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    simp [Real.goldenRatio_sq]
  have hint : IsIntegral ℤ Real.goldenRatio := ⟨_, hP, haeval⟩
  have hnot_int : Real.goldenRatio ∉ (algebraMap ℤ ℝ).range := by
    rintro ⟨n, hn⟩
    exact Real.goldenRatio_irrational.ne_int n hn.symm
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP
    (minpoly.isIntegrallyClosed_dvd hint haeval) ?_).symm
  rw [hdeg]
  exact (minpoly.two_le_natDegree_iff hint).mpr hnot_int

/-- The rational minimal polynomial of `Real.goldenRatio` has degree `2`. -/
theorem natDegree_minpoly_rat_goldenRatio : (minpoly ℚ Real.goldenRatio).natDegree = 2 := by
  rw [TauCeti.isPisot_goldenRatio.isIntegral.natDegree_minpoly_rat_eq, minpoly_int_goldenRatio]
  compute_degree!

/-- Although `2` and `Real.goldenRatio` are both Pisot numbers in `ℚ⟮Real.goldenRatio⟯`, their
product `2 * Real.goldenRatio` is not a Pisot number because its conjugate `1 - √5` has modulus
`√5 - 1 > 1`. -/
theorem not_isPisot_two_mul_goldenRatio : ¬ TauCeti.IsPisot (2 * Real.goldenRatio) := by
  intro hP
  rw [TauCeti.isPisot_iff_rootSet_minpoly_rat] at hP
  rcases hP with ⟨_, _, hconj⟩
  have hψ_mem : (Real.goldenConj : ℂ) ∈ (minpoly ℚ Real.goldenRatio).rootSet ℂ := by
    rw [TauCeti.isPisot_goldenRatio.isIntegral.rootSet_minpoly_rat_eq, minpoly_int_goldenRatio,
      rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, TauCeti.aroots_X_sq_sub_X_sub_one]
    simp
  have heval_eq : 2 * Real.goldenRatio = aeval Real.goldenRatio (C 2 * X : ℚ[X]) := by simp
  have h2ψ_mem : ((2 * Real.goldenConj : ℝ) : ℂ) ∈
      (minpoly ℚ (2 * Real.goldenRatio)).rootSet ℂ := by
    rw [heval_eq, rootSet_minpoly_aeval ℂ
      TauCeti.isPisot_goldenRatio.isIntegral.tower_top.isAlgebraic]
    exact ⟨(Real.goldenConj : ℂ), hψ_mem, by simp⟩
  have hne : ((2 * Real.goldenConj : ℝ) : ℂ) ≠ ((2 * Real.goldenRatio : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [Real.goldenConj_neg, Real.goldenRatio_pos] :
      2 * Real.goldenConj ≠ 2 * Real.goldenRatio)
  have hlt := hconj _ h2ψ_mem hne
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2ψ_lt : 2 * Real.goldenConj < -1 := by
    change 2 * ((1 - Real.sqrt 5) / 2) < -1
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hlt
  linarith

/-- Sharpness of the equal-degree hypothesis in `NumberField.isPisot_mul_of_mem_intermediateField`:
`2` (degree `1`) and `Real.goldenRatio` (degree `2`) both belong to `ℚ⟮Real.goldenRatio⟯` and are
Pisot numbers, yet `2 * Real.goldenRatio` is not a Pisot number. -/
theorem pisot_mul_degree_sharpness_goldenRatio :
    (2 : ℝ) ∈ ℚ⟮Real.goldenRatio⟯ ∧
      Real.goldenRatio ∈ ℚ⟮Real.goldenRatio⟯ ∧
      TauCeti.IsPisot 2 ∧
      TauCeti.IsPisot Real.goldenRatio ∧
      (minpoly ℚ (2 : ℝ)).natDegree = 1 ∧
      (minpoly ℚ Real.goldenRatio).natDegree = 2 ∧
      ¬ TauCeti.IsPisot (2 * Real.goldenRatio) := by
  refine ⟨ofNat_mem _ 2, mem_adjoin_simple_self ℚ Real.goldenRatio, TauCeti.isPisot_ofNat 2,
    TauCeti.isPisot_goldenRatio, ?_, natDegree_minpoly_rat_goldenRatio,
    not_isPisot_two_mul_goldenRatio⟩
  rw [show (2 : ℝ) = algebraMap ℚ ℝ 2 by norm_num,
    minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℚ ℝ).injective]
  exact natDegree_X_sub_C 2

end GoldenRatioSharpness

end NumberField
