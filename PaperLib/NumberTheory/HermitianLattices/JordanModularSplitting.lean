module

public import PaperLib.NumberTheory.HermitianLattices.HyperbolicPlanes
public import PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
public import PaperLib.NumberTheory.HermitianLattices.JordanComponentInvariants
public import PaperLib.NumberTheory.HermitianLattices.LocalBlockExtraction
public import PaperLib.NumberTheory.HermitianLattices.LocalNormClasses
public import PaperLib.NumberTheory.HermitianLattices.ScaleNormIdeals
public import PaperLib.NumberTheory.HermitianLattices.UnimodularGram

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Jordan Modular Splitting and Tamely Ramified Local Hermitian Classification

This headline module completes the local classification of Hermitian lattices over tamely ramified
discrete valuation rings and establishes concrete arithmetic realizations and hypothesis-sharpness
models across local, finite, power-series, ramified quadratic, and Archimedean star rings,
following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441--465, §§6--8) and G. Shimura
(*Arithmetic of Quadratic Forms*, Springer, 2010, §14).

## Main declarations

* `HermitianLattices.JordanModularSplitting.hyperbolicPlaneSum`,
  `HermitianLattices.JordanModularSplitting.isModularBasis_hyperbolicPlaneSum`,
  `HermitianLattices.JordanModularSplitting.isNormalLattice_tamelyRamified_even_modular`,
  `HermitianLattices.JordanModularSplitting.exists_tamelyRamified_even_normalForm`,
  `HermitianLattices.JordanModularSplitting.hermitianIsometric_tamelyRamified_even_iff`.
* `HermitianLattices.JordanModularSplitting.tamelyRamified_odd_normIdeal_and_even_rank`,
  `HermitianLattices.JordanModularSplitting.not_tamelyRamified_odd_modular_card_one`,
  `HermitianLattices.JordanModularSplitting.exists_tamelyRamified_odd_hyperbolicPlaneSum`,
  `HermitianLattices.JordanModularSplitting.hermitianIsometric_tamelyRamified_odd_iff`.
* `HermitianLattices.JordanModularSplitting.tamelyRamified_jordan_dichotomy`,
  `HermitianLattices.JordanModularSplitting.exists_tamelyRamified_jordan_classification`.
* `HermitianLattices.JordanModularSplitting.not_hermitianIsometric_diagHermitian_of_subnormal`,
  `HermitianLattices.JordanModularSplitting.exists_gaussianInertThree_diagonalization`,
  `HermitianLattices.JordanModularSplitting.exists_gaussianZModThree_unimodular_ones`,
  `HermitianLattices.JordanModularSplitting.powerSeriesNegDvr_rat_odd_hyperbolic_and_nondiag`,
  `HermitianLattices.JordanModularSplitting.zsqrtdNegThree_hyperbolic_subnormal_and_nondiag`,
  `HermitianLattices.JordanModularSplitting.complex_unramified_unimodular_sharpness`.
-/

@[expose] public section

open scoped Matrix Pointwise HermitianLattices.HyperbolicPlanes

namespace HermitianLattices.JordanModularSplitting

open scoped PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open UnimodularGram ScaleNormIdeals LocalNormClasses LocalBlockExtraction
  JordanComponentInvariants

/-! ### 1. Tamely Ramified Local Hermitian Classification -/

section TamelyRamifiedClassification

variable {R M M₁ M₂ ι ι₁ ι₂ : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [StarRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- Orthogonal direct sum of `m` copies of `hermitianHyperbolicForm c` on `Fin m → S × S`
(`\label{def:jms-hyperbolic-plane-sum}`). -/
def hyperbolicPlaneSum {S : Type*} [CommRing S] [StarRing S] (m : ℕ) (c : S) :
    (Fin m → S × S) →ₗ⋆[S] (Fin m → S × S) →ₗ[S] S :=
  piOrthSumSesq (fun _ : Fin m ↦ HyperbolicPlanes.hermitianHyperbolicForm c)

/-- Definitional formula for `hyperbolicPlaneSum` (`\label{def:jms-hyperbolic-plane-sum}`). -/
theorem hyperbolicPlaneSum_def {S : Type*} [CommRing S] [StarRing S] (m : ℕ) (c : S) :
    hyperbolicPlaneSum m c =
      piOrthSumSesq (fun _ : Fin m ↦ HyperbolicPlanes.hermitianHyperbolicForm c) := rfl

/-- Pointwise evaluation of `hyperbolicPlaneSum` (`\label{def:jms-hyperbolic-plane-sum}`). -/
@[simp]
theorem hyperbolicPlaneSum_apply {S : Type*} [CommRing S] [StarRing S]
    (m : ℕ) (c : S) (x y : Fin m → S × S) :
    hyperbolicPlaneSum m c x y =
      ∑ j : Fin m, HyperbolicPlanes.hermitianHyperbolicForm c (x j) (y j) := by
  rw [hyperbolicPlaneSum_def, piOrthSumSesq_apply]

/-- At zero scale `c = 0`, `hyperbolicPlaneSum m 0 = 0` (`\label{def:jms-hyperbolic-plane-sum}`). -/
@[simp]
theorem hyperbolicPlaneSum_zero_scale {S : Type*} [CommRing S] [StarRing S] (m : ℕ) :
    hyperbolicPlaneSum m (0 : S) = 0 :=
  LinearMap.ext₂ fun x y ↦ by
    rw [hyperbolicPlaneSum_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [HyperbolicPlanes.hermitianHyperbolicForm_apply]
      simp

/-- Whenever `c ≠ 0` and `Associated c (star c)`, `hyperbolicPlaneSum m c` is `c`-modular on the
product hyperbolic basis (`\label{def:jms-hyperbolic-plane-sum}`). -/
theorem isModularBasis_hyperbolicPlaneSum {S : Type*} [CommRing S] [StarRing S]
    (m : ℕ) {c : S} (hc0 : c ≠ 0) (hass : Associated c (star c)) :
    IsModularBasis (Pi.basis fun _ : Fin m ↦ HyperbolicPlanes.stdProdBasis S) c
      (hyperbolicPlaneSum m c) := by
  rw [hyperbolicPlaneSum_def]
  exact isModularBasis_piOrthSumSesq (fun _ ↦ HyperbolicPlanes.stdProdBasis S) hc0
    fun _ ↦ isModularBasis_hermitianHyperbolicForm hc0 hass

private lemma isSelfAdjoint_even_pow_of_skew {S : Type*} [CommRing S] [StarRing S]
    {ϖ : S} (hstarϖ : star ϖ = -ϖ) (k : ℕ) : IsSelfAdjoint (ϖ ^ (2 * k)) := by
  rw [isSelfAdjoint_iff, star_pow, hstarϖ, neg_eq_neg_one_mul, mul_pow,
    (even_two_mul k).neg_one_pow, one_mul]

private lemma sub_star_mem_span_of_tamelyRamified (hR : IsTamelyRamifiedDvr R)
    {ϖ : R} (hϖ : Irreducible ϖ) (x : R) : x - star x ∈ Ideal.span {ϖ} := by
  rw [isTamelyRamifiedDvr_def] at hR
  obtain ⟨_, _, _, _, hdiff⟩ := hR
  rw [← hϖ.maximalIdeal_eq]
  exact hdiff x

/-- Every even-scale `ϖ ^ (2 * k)`-modular lattice over a tamely ramified DVR is normal
(`\label{thm:jms-tame-even-modular}`). -/
theorem isNormalLattice_tamelyRamified_even_modular [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hstarϖ : star ϖ = -ϖ) {k : ℕ}
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ (2 * k)) B) : IsNormalLattice B ⊤ :=
  (exists_unramified_modular_scaledDiagHermitian hR.hasUnitStarTrace b hmod
    (isSelfAdjoint_even_pow_of_skew hstarϖ k)).1

/-- Every even-scale `ϖ ^ (2 * k)`-modular lattice over a tamely ramified DVR diagonalizes as
`scaledDiagHermitian (ϖ ^ (2 * k)) u` (`\label{thm:jms-tame-even-modular}`). -/
theorem exists_tamelyRamified_even_scaledDiagHermitian [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hstarϖ : star ϖ = -ϖ) {k : ℕ}
    (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ (2 * k)) B) :
    ∃ u : Fin (Fintype.card ι) → selfAdjointUnits R,
      HermitianIsometric B (scaledDiagHermitian (ϖ ^ (2 * k)) (fun i ↦ ((u i).1 : R))) :=
  (exists_unramified_modular_scaledDiagHermitian hR.hasUnitStarTrace b hmod
    (isSelfAdjoint_even_pow_of_skew hstarϖ k)).2

/-- Under `HasBinaryUnitNormRep R`, every positive-rank `ϖ ^ (2 * k)`-modular lattice over a
tamely ramified DVR admits the normal form `⟨ϖ^{2k}, ..., ϖ^{2k}, d * ϖ^{2k}⟩`
(`\label{thm:jms-tame-even-modular}`). -/
theorem exists_tamelyRamified_even_normalForm (hR : IsTamelyRamifiedDvr R)
    (hrep : HasBinaryUnitNormRep R) {ϖ : R} (hstarϖ : star ϖ = -ϖ)
    {m k : ℕ} (b : Module.Basis (Fin (m + 1)) R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ (2 * k)) B) :
    ∃ d : selfAdjointUnits R, HermitianIsometric B
      (scaledDiagHermitian (ϖ ^ (2 * k)) (Fin.snoc (fun _ : Fin m ↦ (1 : R)) (d.1 : R))) := by
  obtain ⟨B₀, hunim₀, rfl⟩ := hmod.exists_eq_smul_unimodular
    (isSelfAdjoint_even_pow_of_skew hstarϖ k)
  have hc0 : ϖ ^ (2 * k) ≠ 0 := (isModularBasis_def b (ϖ ^ (2 * k)) _ ▸ hmod).2.1
  obtain ⟨u₀, hiso₀⟩ := exists_unramified_unimodular_diagonalization hR.hasUnitStarTrace b hunim₀
  let u : Fin (m + 1) → selfAdjointUnits R :=
    u₀ ∘ finCongr (Fintype.card_fin (m + 1)).symm
  have hiso₁ : HermitianIsometric B₀ (diagHermitian (fun i ↦ ((u i).1 : R))) := by
    have hr := reindex_scaledDiag_card 1 u₀
    rw [scaledDiagHermitian_one, scaledDiagHermitian_one] at hr
    exact hiso₀.trans hr
  have hrep' : ∀ x y : R, IsUnit x → IsUnit y → IsSelfAdjoint x → IsSelfAdjoint y →
      ∃ p q : R, StarAlgebra.starNorm p + (x * y) * StarAlgebra.starNorm q = x :=
    fun x y hx hy hsx hsy ↦
      hrep ⟨hx.unit, mem_selfAdjointUnits_iff.mpr (by rwa [IsUnit.unit_spec hx])⟩
        ⟨hy.unit, mem_selfAdjointUnits_iff.mpr (by rwa [IsUnit.unit_spec hy])⟩
  have hnorm₀ := diagHermitian_isometric_ones_snoc_prod hrep'
    (fun i ↦ ((u i).1 : R)) (fun i ↦ (u i).1.isUnit) (fun i ↦ (u i).2)
  let d : selfAdjointUnits R := ∏ i : Fin (m + 1), u i
  have hd_eq : ∏ i : Fin (m + 1), ((u i).1 : R) = (d.1 : R) := by simp [d]
  rw [hd_eq] at hnorm₀
  have hsmul : (ϖ ^ (2 * k)) • diagHermitian (Fin.snoc (fun _ : Fin m ↦ (1 : R)) (d.1 : R)) =
      scaledDiagHermitian (ϖ ^ (2 * k)) (Fin.snoc (fun _ : Fin m ↦ (1 : R)) (d.1 : R)) :=
    LinearMap.ext₂ fun _ _ ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, diagHermitian_apply, scaledDiagHermitian_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨d, hsmul ▸ (hermitianIsometric_smul_iff hc0).mpr (hiso₁.trans hnorm₀)⟩

/-- **Tamely ramified even-scale modular classification** (Jacobowitz 1962, §8): under
`HasBinaryUnitNormRep R`, two `ϖ ^ (2 * k)`-modular lattices are isometric iff they have equal rank
and `SameDetModStarNorm` Gram determinants (`\label{thm:jms-tame-even-modular}`). -/
theorem hermitianIsometric_tamelyRamified_even_iff [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (hR : IsTamelyRamifiedDvr R)
    (hrep : HasBinaryUnitNormRep R) {ϖ : R} (hstarϖ : star ϖ = -ϖ) {k : ℕ}
    {b₁ : Module.Basis ι₁ R M₁} {b₂ : Module.Basis ι₂ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hmod₁ : IsModularBasis b₁ (ϖ ^ (2 * k)) B₁) (hmod₂ : IsModularBasis b₂ (ϖ ^ (2 * k)) B₂) :
    HermitianIsometric B₁ B₂ ↔ Fintype.card ι₁ = Fintype.card ι₂ ∧
      SameDetModStarNorm R (gramMatrix b₁ B₁).det (gramMatrix b₂ B₂).det := by
  refine ⟨fun hiso ↦ ⟨@card_eq_of_linearEquiv R _ inferInstance ι₁ ι₂ _ _
      (b₁.equivFun.symm.trans (hiso.choose.trans b₂.equivFun)),
    hiso.sameDetModStarNorm_det b₁ b₂⟩, fun ⟨hcard, hsame⟩ ↦ ?_⟩
  have hsa := isSelfAdjoint_even_pow_of_skew hstarϖ k
  have hc0 : ϖ ^ (2 * k) ≠ 0 := (isModularBasis_def b₁ (ϖ ^ (2 * k)) B₁ ▸ hmod₁).2.1
  obtain ⟨B₁₀, hunim₁, rfl⟩ := hmod₁.exists_eq_smul_unimodular hsa
  obtain ⟨B₂₀, hunim₂, rfl⟩ := hmod₂.exists_eq_smul_unimodular hsa
  have hdet₁ : (gramMatrix b₁ ((ϖ ^ (2 * k)) • B₁₀)).det =
      (ϖ ^ (2 * k)) ^ Fintype.card ι₁ * (gramMatrix b₁ B₁₀).det := by
    rw [show gramMatrix b₁ ((ϖ ^ (2 * k)) • B₁₀) = (ϖ ^ (2 * k)) • gramMatrix b₁ B₁₀ from
      Matrix.ext fun _ _ ↦ by simp [gramMatrix_apply], Matrix.det_smul]
  have hdet₂ : (gramMatrix b₂ ((ϖ ^ (2 * k)) • B₂₀)).det =
      (ϖ ^ (2 * k)) ^ Fintype.card ι₂ * (gramMatrix b₂ B₂₀).det := by
    rw [show gramMatrix b₂ ((ϖ ^ (2 * k)) • B₂₀) = (ϖ ^ (2 * k)) • gramMatrix b₂ B₂₀ from
      Matrix.ext fun _ _ ↦ by simp [gramMatrix_apply], Matrix.det_smul]
  rw [hdet₁, hdet₂, ← hcard, sameDetModStarNorm_def] at hsame
  obtain ⟨w, hw⟩ := hsame
  have hsame₀ : SameDetModStarNorm R (gramMatrix b₁ B₁₀).det (gramMatrix b₂ B₂₀).det := by
    rw [sameDetModStarNorm_def]
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero (Fintype.card ι₁) hc0) (by linear_combination hw)⟩
  exact (hermitianIsometric_smul_iff hc0).mpr
    ((hermitianIsometric_unimodular_iff_sameDetModStarNorm hR.hasUnitStarTrace hrep
      hunim₁ hunim₂).mpr ⟨hcard, hsame₀⟩)

/-- Every diagonal value `B x x` of an odd-scale `ϖ ^ (2 * k + 1)`-modular lattice over a tamely
ramified DVR belongs to `Ideal.span {ϖ ^ (2 * k + 2)}` (`\label{thm:jms-tame-odd-modular}`). -/
theorem tamelyRamified_odd_diag_mem_even_pow [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hϖ : Irreducible ϖ)
    (hstarϖ : star ϖ = -ϖ) {k : ℕ} {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ (2 * k + 1)) B) (x : M) :
    B x x ∈ Ideal.span {ϖ ^ (2 * k + 2)} := by
  by_cases hx0 : B x x = 0
  · exact hx0 ▸ (Ideal.span {ϖ ^ (2 * k + 2)}).zero_mem
  · have hne : Nonempty ι := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      let _ : Subsingleton M := b.equivFun.toEquiv.subsingleton
      exact hx0 (by rw [Subsingleton.elim x 0, map_zero])
    have hB : B.IsSymm := (isModularBasis_def b _ B ▸ hmod).1
    have h2 : IsUnit (2 : R) := (isTamelyRamifiedDvr_def R ▸ hR).1
    obtain ⟨r, u, -, hBxx⟩ := exists_selfAdjoint_unit_mul_even_pow_of_isSelfAdjoint
      h2 hϖ hstarϖ (sub_star_mem_span_of_tamelyRamified hR hϖ) hx0 (hB.eq x x)
    have hmem_sc : B x x ∈ IsLocalRing.maximalIdeal R ^ (2 * k + 1) := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, ← hmod.scaleIdeal_top]
      exact apply_mem_scaleIdeal B trivial trivial
    have hv := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hmem_sc
    rw [hBxx, IsDiscreteValuationRing.addVal_def' u hϖ (2 * r)] at hv
    have hr : 2 * k + 2 ≤ 2 * r := by
      have hle : 2 * k + 1 ≤ 2 * r := Nat.cast_le.mp hv
      omega
    rw [hBxx, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ hr) (u : R)

/-- Every odd-scale `ϖ ^ (2 * k + 1)`-modular lattice over a tamely ramified DVR has **even rank**,
and when nonempty has `normIdeal B ⊤ = Ideal.span {ϖ ^ (2 * k + 2)}` and is strictly **subnormal**
(`\label{thm:jms-tame-odd-modular}`). -/
theorem tamelyRamified_odd_normIdeal_and_even_rank [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hϖ : Irreducible ϖ)
    (hstarϖ : star ϖ = -ϖ) {k : ℕ} {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ (2 * k + 1)) B) :
    Even (Fintype.card ι) ∧ (Nonempty ι →
      normIdeal B ⊤ = Ideal.span {ϖ ^ (2 * k + 2)} ∧ IsSubnormalLattice B ⊤) := by
  have hB : B.IsSymm := (isModularBasis_def b _ B ▸ hmod).1
  have h2 : IsUnit (2 : R) := (isTamelyRamifiedDvr_def R ▸ hR).1
  have hdiff := sub_star_mem_span_of_tamelyRamified hR hϖ
  obtain ⟨u, hdet⟩ := hmod.det_gramMatrix
  rw [← pow_mul] at hdet
  have hdet0 : (gramMatrix b B).det ≠ 0 :=
    hdet ▸ mul_ne_zero u.ne_zero (pow_ne_zero _ hϖ.ne_zero)
  obtain ⟨r, v, -, hdet_ev⟩ := exists_selfAdjoint_unit_mul_even_pow_of_isSelfAdjoint
    h2 hϖ hstarϖ hdiff hdet0 (isSelfAdjoint_det_gramMatrix b hB)
  have hval_eq : (2 * k + 1) * Fintype.card ι = 2 * r := by
    have hv := congrArg (IsDiscreteValuationRing.addVal R) (hdet.symm.trans hdet_ev)
    rw [IsDiscreteValuationRing.addVal_def' u hϖ, IsDiscreteValuationRing.addVal_def' v hϖ] at hv
    exact Nat.cast_injective hv
  let p := k * Fintype.card ι
  have hp_lin : 2 * p + Fintype.card ι = 2 * r := by
    dsimp [p]
    linear_combination hval_eq
  refine ⟨⟨r - p, by omega⟩, fun _ ↦ ?_⟩
  have hsc := hmod.scaleIdeal_top
  have hnorm_le : normIdeal B ⊤ ≤ Ideal.span {ϖ ^ (2 * k + 2)} :=
    normIdeal_le_iff.mpr fun x _ ↦ tamelyRamified_odd_diag_mem_even_pow hR hϖ hstarϖ hmod x
  have hle_norm : Ideal.span {ϖ ^ (2 * k + 2)} ≤ normIdeal B ⊤ := by
    rw [← scaledTraceIdeal_odd_pow_of_tamelyRamified h2 hstarϖ hdiff k, ← hsc,
      scaledTraceIdeal_def, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    simpa using starTrace_mul_mem_normIdeal hB hs 1
  have hnorm_eq := le_antisymm hnorm_le hle_norm
  refine ⟨hnorm_eq, ?_⟩
  rw [isSubnormalLattice_iff, hnorm_eq, hsc,
    ← scaledTraceIdeal_odd_pow_of_tamelyRamified h2 hstarϖ hdiff k]
  exact scaledTraceIdeal_odd_pow_lt_of_tamelyRamified h2 hϖ hstarϖ hdiff k

/-- No rank-`1` odd-scale `ϖ ^ (2 * k + 1)`-modular lattice exists over a tamely ramified DVR
(`\label{thm:jms-tame-odd-modular}`). -/
theorem not_tamelyRamified_odd_modular_card_one [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hϖ : Irreducible ϖ) (hstarϖ : star ϖ = -ϖ)
    {k : ℕ} (hcard : Fintype.card ι = 1) (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    ¬ IsModularBasis b (ϖ ^ (2 * k + 1)) B := fun hmod ↦ by
  obtain ⟨m, hm⟩ := (tamelyRamified_odd_normIdeal_and_even_rank hR hϖ hstarϖ hmod).1
  omega

private lemma isUnit_add_of_mem_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S] {m u : S}
    (hm : m ∈ IsLocalRing.maximalIdeal S) (hu : IsUnit u) : IsUnit (m + u) := by
  by_contra hnu
  have hu_mem : u ∈ IsLocalRing.maximalIdeal S := by
    convert (IsLocalRing.maximalIdeal S).sub_mem
      ((IsLocalRing.mem_maximalIdeal (m + u)).mpr hnu) hm using 1
    ring
  exact ((IsLocalRing.mem_maximalIdeal u).mp hu_mem) hu

private lemma isSelfAdjoint_of_mul_left {S : Type*} [CommRing S] [IsDomain S] [StarRing S]
    {p x : S} (hp0 : p ≠ 0) (hp : IsSelfAdjoint p)
    (hpx : IsSelfAdjoint (p * x)) : IsSelfAdjoint x :=
  isSelfAdjoint_iff.mpr <| mul_left_cancel₀ hp0 <| by
    have h := hpx.star_eq
    rw [star_mul, hp.star_eq, mul_comm] at h
    exact h

private lemma binaryHermitianForm_odd_isometric_hyperbolic
    [HenselianRing R (IsLocalRing.maximalIdeal R)] (hR : IsTamelyRamifiedDvr R)
    {ϖ : R} (hϖ : Irreducible ϖ) (hstarϖ : star ϖ = -ϖ) {k : ℕ} {a d : R}
    (ha_sa : IsSelfAdjoint a) (hd_sa : IsSelfAdjoint d)
    (ha_mem : a ∈ Ideal.span {ϖ ^ (2 * k + 2)}) (hd_mem : d ∈ Ideal.span {ϖ ^ (2 * k + 2)}) :
    HermitianIsometric (HyperbolicPlanes.binaryHermitianForm a (ϖ ^ (2 * k + 1)) d)
      (HyperbolicPlanes.hermitianHyperbolicForm (ϖ ^ (2 * k + 1))) := by
  have h2 : IsUnit (2 : R) := (isTamelyRamifiedDvr_def R ▸ hR).1
  let i2 : R := ↑h2.unit⁻¹
  have hi2 : (2 : R) * i2 = 1 := h2.unit.mul_inv
  have hi2_sa : IsSelfAdjoint i2 := mem_selfAdjointUnits_iff.mp <| Subgroup.inv_mem _ <| by
    rw [mem_selfAdjointUnits_iff, IsUnit.unit_spec h2, isSelfAdjoint_iff]
    exact star_ofNat 2
  obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp ha_mem
  obtain ⟨d', rfl⟩ := Ideal.mem_span_singleton.mp hd_mem
  have hsa_ev : IsSelfAdjoint (ϖ ^ (2 * k + 2)) :=
    (show 2 * (k + 1) = 2 * k + 2 by omega) ▸ isSelfAdjoint_even_pow_of_skew hstarϖ (k + 1)
  have hpow_ne : ϖ ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have ha'_sa := isSelfAdjoint_of_mul_left hpow_ne hsa_ev ha_sa
  have hd'_sa := isSelfAdjoint_of_mul_left hpow_ne hsa_ev hd_sa
  have hϖ2_sa : IsSelfAdjoint (ϖ ^ 2) := isSelfAdjoint_even_pow_of_skew hstarϖ 1
  let lam : R := -(ϖ ^ 2 * d') * i2 ^ 2 * a'
  have hlam_mem : lam ∈ IsLocalRing.maximalIdeal R := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact ⟨-(ϖ * d') * i2 ^ 2 * a', by ring⟩
  have hlam_sa : IsSelfAdjoint lam := by
    dsimp [lam]
    rw [isSelfAdjoint_iff, star_mul, star_mul, star_neg, star_mul, star_pow,
      hϖ2_sa.star_eq, hd'_sa.star_eq, hi2_sa.star_eq, ha'_sa.star_eq]
    ring
  let f : Polynomial R := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C lam
  have hf_monic : f.Monic := by
    have hdeg1 : (Polynomial.X : Polynomial R).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      decide
    refine Polynomial.Monic.add_of_left
      (Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) hdeg1) ?_
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
    decide
  have hf_eval : f.eval 1 ∈ IsLocalRing.maximalIdeal R := by simpa [f] using hlam_mem
  have hf_deriv :
      IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (f.derivative.eval 1)) := by
    have hd1 : f.derivative.eval 1 = 1 := by
      simp only [f, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
        Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_zero]
      ring
    rw [hd1, map_one]
    exact isUnit_one
  obtain ⟨z, hz_root, hz_mod⟩ := HenselianRing.is_henselian f hf_monic 1 hf_eval hf_deriv
  have hz_eq : z ^ 2 - z + lam = 0 := by simpa [f, Polynomial.IsRoot.def] using hz_root
  have hzu : IsUnit z := (show z = (z - 1) + 1 by ring) ▸
    isUnit_add_of_mem_maximalIdeal hz_mod isUnit_one
  have hz_sa : IsSelfAdjoint z := by
    have hstar_eq : (star z) ^ 2 - star z + lam = 0 := by
      have hs := congrArg star hz_eq
      rwa [star_add, star_sub, star_pow, hlam_sa.star_eq, star_zero] at hs
    have hfac : (z - star z) * (z + star z - 1) = 0 := by linear_combination hz_eq - hstar_eq
    have hsum_u : IsUnit (z + star z - 1) := by
      have hrew : z + star z - 1 = ((z - 1) + star (z - 1)) + 1 := by
        rw [star_sub, star_one]
        ring
      exact hrew ▸ isUnit_add_of_mem_maximalIdeal
        ((IsLocalRing.maximalIdeal R).add_mem hz_mod
          (star_mem_maximalIdeal_iff.mpr hz_mod)) isUnit_one
    exact isSelfAdjoint_iff.mpr
      (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_u.ne_zero)).symm
  let zu : Rˣ := hzu.unit
  have hzu_val : (zu : R) = z := IsUnit.unit_spec hzu
  have hzu_inv : z * (↑zu⁻¹ : R) = 1 := hzu_val ▸ zu.mul_inv
  have hinv_sa : IsSelfAdjoint (↑zu⁻¹ : R) := mem_selfAdjointUnits_iff.mp
    (Subgroup.inv_mem _ (mem_selfAdjointUnits_iff.mpr (hzu_val.symm ▸ hz_sa)))
  let t : R := -i2 * a' * (↑zu⁻¹ : R)
  have ht_sa : IsSelfAdjoint t := by
    dsimp [t]
    rw [isSelfAdjoint_iff, star_mul, star_mul, star_neg, hi2_sa.star_eq, ha'_sa.star_eq,
      hinv_sa.star_eq]
    ring
  have ht_quad : a' + 2 * t - ϖ ^ 2 * d' * t ^ 2 = 0 := by
    dsimp [t]
    dsimp [lam] at hz_eq
    linear_combination a' * (↑zu⁻¹ : R) ^ 2 * hz_eq -
      a' * (1 + z * (↑zu⁻¹ : R)) * hzu_inv + a' * (↑zu⁻¹ : R) * hzu_inv - a' * (↑zu⁻¹ : R) * hi2
  let c₀ : R := ϖ ^ (2 * k + 1)
  have hc₀_star : star c₀ = -c₀ := by
    dsimp [c₀]
    rw [star_pow, hstarϖ, neg_eq_neg_one_mul, mul_pow, (odd_two_mul_add_one k).neg_one_pow,
      neg_one_mul]
  let sh : (R × R) ≃ₗ[R] (R × R) :=
    { toFun := fun p ↦ (p.1, p.1 * (t * ϖ) + p.2)
      invFun := fun p ↦ (p.1, p.2 - p.1 * (t * ϖ))
      left_inv := fun _ ↦ Prod.ext rfl (by ring), right_inv := fun _ ↦ Prod.ext rfl (by ring)
      map_add' := fun p q ↦ Prod.ext rfl <| by
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [mul_add, mul_assoc]) }
  let P := HyperbolicPlanes.binaryHermitianForm (ϖ ^ (2 * k + 2) * a') c₀ (ϖ ^ (2 * k + 2) * d')
  let b' : Module.Basis (Fin 2) R (R × R) := (HyperbolicPlanes.stdProdBasis R).map sh
  have hb'0 : b' 0 = (1, t * ϖ) := by simp [b', sh]
  have hb'1 : b' 1 = (0, 1) := by simp [b', sh]
  have hP00 : P (b' 0) (b' 0) = 0 := by
    rw [hb'0, HyperbolicPlanes.binaryHermitianForm_apply]
    simp only [star_one, star_mul, ht_sa.star_eq, hstarϖ, hc₀_star]
    have hpow1 : c₀ * ϖ = ϖ ^ (2 * k + 2) := (pow_succ ϖ (2 * k + 1)).symm
    linear_combination ϖ ^ (2 * k + 2) * ht_quad + (2 * t) * hpow1
  have hu₁ : IsUnit (1 - ϖ ^ 2 * t * d') := by
    rw [sub_eq_add_neg, add_comm]
    exact isUnit_add_of_mem_maximalIdeal (by
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
      exact ⟨-(ϖ * t * d'), by ring⟩) isUnit_one
  let u₁ : Rˣ := hu₁.unit
  have hu₁_val : (u₁ : R) = 1 - ϖ ^ 2 * t * d' := IsUnit.unit_spec hu₁
  have hP01 : P (b' 0) (b' 1) = (u₁ : R) * c₀ := by
    rw [hb'0, hb'1, HyperbolicPlanes.binaryHermitianForm_apply, hu₁_val]
    simp only [star_one, star_mul, ht_sa.star_eq, hstarϖ, hc₀_star, pow_succ ϖ (2 * k + 1)]
    ring
  let β : R := i2 * ϖ * d' * (↑u₁⁻¹ : R)
  have hP11 : P (b' 1) (b' 1) = StarAlgebra.starTrace (β * ((u₁ : R) * c₀)) := by
    have hprod : β * ((u₁ : R) * c₀) = i2 * d' * ϖ ^ (2 * k + 2) := by
      dsimp [β]
      have hpow2 : c₀ * ϖ = ϖ ^ (2 * k + 2) := (pow_succ ϖ (2 * k + 1)).symm
      linear_combination (i2 * ϖ * d' * c₀) * u₁.inv_mul - (i2 * d') * hpow2
    have hsa_prod : IsSelfAdjoint (i2 * d' * ϖ ^ (2 * k + 2)) := by
      rw [isSelfAdjoint_iff, star_mul, star_mul, hi2_sa.star_eq, hd'_sa.star_eq, hsa_ev.star_eq]
      ring
    rw [hb'1, HyperbolicPlanes.binaryHermitianForm_apply, hprod, StarAlgebra.starTrace_apply,
      hsa_prod.star_eq]
    simp only [star_zero, star_one]
    linear_combination -(ϖ ^ (2 * k + 2) * d') * hi2
  obtain ⟨e₁, -, -, he₁⟩ := HyperbolicPlanes.exists_hyperbolic_equiv_of_isotropic
    (HyperbolicPlanes.isSymm_binaryHermitianForm ha_sa hd_sa c₀) b' hP00 hP01 hP11
  obtain ⟨e₂, he₂⟩ := HyperbolicPlanes.exists_hermitianHyperbolicForm_unit_mul_equiv u₁ c₀
  have hIso₁ : HermitianIsometric P (HyperbolicPlanes.hermitianHyperbolicForm ((u₁ : R) * c₀)) :=
    ⟨e₁, he₁⟩
  exact hIso₁.trans ⟨e₂, he₂⟩

/-- **Tamely ramified Henselian odd-scale hyperbolic decomposition** (Jacobowitz 1962, §8): over a
Henselian tamely ramified DVR `(R, ϖ)`, every `ϖ ^ (2 * k + 1)`-modular lattice has even rank
`|ι| = 2 * m` and is isometric to `hyperbolicPlaneSum m (ϖ ^ (2 * k + 1))`
(`\label{thm:jms-tame-odd-modular}`). -/
theorem exists_tamelyRamified_odd_hyperbolicPlaneSum
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hϖ : Irreducible ϖ)
    (hstarϖ : star ϖ = -ϖ) {k : ℕ} (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ (2 * k + 1)) B) :
    ∃ m : ℕ, Fintype.card ι = 2 * m ∧
      HermitianIsometric B (hyperbolicPlaneSum m (ϖ ^ (2 * k + 1))) := by
  have hass : Associated (ϖ ^ (2 * k + 1)) (star (ϖ ^ (2 * k + 1))) := by
    rw [← IsDiscreteValuationRing.addVal_eq_iff_associated, addVal_star]
  have hno : ∀ x : M, ¬ ∃ u : Rˣ, B x x = ϖ ^ (2 * k + 1) * (u : R) := by
    rintro x ⟨u, hu⟩
    have hmem := tamelyRamified_odd_diag_mem_even_pow hR hϖ hstarϖ hmod x
    rw [hu, Ideal.mem_span_singleton, pow_succ ϖ (2 * k + 1)] at hmem
    obtain ⟨q, hq⟩ := hmem
    rw [mul_assoc] at hq
    exact hϖ.not_isUnit (isUnit_of_dvd_unit
      ⟨q, mul_left_cancel₀ (pow_ne_zero (2 * k + 1) hϖ.ne_zero) hq⟩ u.isUnit)
  obtain ⟨m, a, d, hcard, hsa, hiso⟩ := exists_modular_plane_splitting b hmod hass hno
  obtain ⟨e, he⟩ := hiso.symm
  have hplanes (j : Fin m) : HermitianIsometric
      (HyperbolicPlanes.binaryHermitianForm (a j) (ϖ ^ (2 * k + 1)) (d j))
      (HyperbolicPlanes.hermitianHyperbolicForm (ϖ ^ (2 * k + 1))) := by
    have ha_eq : a j = B (e (Pi.single j (1, 0))) (e (Pi.single j (1, 0))) := by
      have h1 := he (Pi.single j (1, 0)) (Pi.single j (1, 0))
      rw [piOrthSumSesq_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at h1
      simpa using h1.symm
    have hd_eq : d j = B (e (Pi.single j (0, 1))) (e (Pi.single j (0, 1))) := by
      have h1 := he (Pi.single j (0, 1)) (Pi.single j (0, 1))
      rw [piOrthSumSesq_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at h1
      simpa using h1.symm
    exact binaryHermitianForm_odd_isometric_hyperbolic hR hϖ hstarϖ (hsa j).1 (hsa j).2
      (ha_eq ▸ tamelyRamified_odd_diag_mem_even_pow hR hϖ hstarϖ hmod _)
      (hd_eq ▸ tamelyRamified_odd_diag_mem_even_pow hR hϖ hstarϖ hmod _)
  exact ⟨m, hcard, hyperbolicPlaneSum_def m (ϖ ^ (2 * k + 1)) ▸
    hiso.trans (hermitianIsometric_piOrthSumSesq hplanes)⟩

/-- Over a Henselian tamely ramified DVR, two `ϖ ^ (2 * k + 1)`-modular lattices are isometric iff
they have the same rank (`\label{thm:jms-tame-odd-modular}`). -/
theorem hermitianIsometric_tamelyRamified_odd_iff
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (hR : IsTamelyRamifiedDvr R)
    {ϖ : R} (hϖ : Irreducible ϖ) (hstarϖ : star ϖ = -ϖ) {k : ℕ}
    {b₁ : Module.Basis ι₁ R M₁} {b₂ : Module.Basis ι₂ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hmod₁ : IsModularBasis b₁ (ϖ ^ (2 * k + 1)) B₁)
    (hmod₂ : IsModularBasis b₂ (ϖ ^ (2 * k + 1)) B₂) :
    HermitianIsometric B₁ B₂ ↔ Fintype.card ι₁ = Fintype.card ι₂ := by
  refine ⟨fun hiso ↦ @card_eq_of_linearEquiv R _ inferInstance ι₁ ι₂ _ _
    (b₁.equivFun.symm.trans (hiso.choose.trans b₂.equivFun)), fun hcard ↦ ?_⟩
  obtain ⟨m₁, hm₁, hiso₁⟩ := exists_tamelyRamified_odd_hyperbolicPlaneSum hR hϖ hstarϖ b₁ hmod₁
  obtain ⟨m₂, hm₂, hiso₂⟩ := exists_tamelyRamified_odd_hyperbolicPlaneSum hR hϖ hstarϖ b₂ hmod₂
  have hm : m₁ = m₂ := by omega
  subst hm
  exact hiso₁.trans hiso₂.symm

/-- **Tamely ramified Henselian Jordan block dichotomy** (Jacobowitz 1962, §8): in any Jordan
modular block decomposition over a Henselian tamely ramified DVR `(R, ϖ)`, every even-exponent
summand is normal and diagonalizes as `scaledDiagHermitian (ϖ ^ (2 * k)) u`, while every
odd-exponent summand is subnormal of even rank `2 * m` and isometric to
`hyperbolicPlaneSum m (ϖ ^ (2 * k + 1))` (`\label{thm:jms-tame-jordan-classification}`). -/
theorem tamelyRamified_jordan_dichotomy
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hϖ : Irreducible ϖ)
    (hstarϖ : star ϖ = -ϖ) {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (J : ModularBlockDecomposition ϖ b B) (j : Fin J.numBlocks) :
    (∃ (k : ℕ) (u : Fin (J.blockRank j) → selfAdjointUnits R),
        J.scaleExp j = 2 * k ∧ IsNormalLattice (J.blockForm j) ⊤ ∧
          HermitianIsometric (J.blockForm j)
            (scaledDiagHermitian (ϖ ^ (2 * k)) (fun i ↦ ((u i).1 : R)))) ∨
      (∃ k m : ℕ, J.scaleExp j = 2 * k + 1 ∧ J.blockRank j = 2 * m ∧
        IsSubnormalLattice (J.blockForm j) ⊤ ∧
          HermitianIsometric (J.blockForm j) (hyperbolicPlaneSum m (ϖ ^ (2 * k + 1)))) := by
  rcases Nat.even_or_odd' (J.scaleExp j) with ⟨k, hk | hk⟩
  · left
    have hmod : IsModularBasis (Pi.basisFun R (Fin (J.blockRank j)))
        (ϖ ^ (2 * k)) (J.blockForm j) := hk ▸ J.isModular_blockForm j
    obtain ⟨u₀, hiso₀⟩ := exists_tamelyRamified_even_scaledDiagHermitian hR hstarϖ _ hmod
    exact ⟨k, _, hk, isNormalLattice_tamelyRamified_even_modular hR hstarϖ hmod,
      hiso₀.trans (reindex_scaledDiag_card _ u₀)⟩
  · right
    have hmod : IsModularBasis (Pi.basisFun R (Fin (J.blockRank j)))
        (ϖ ^ (2 * k + 1)) (J.blockForm j) := hk ▸ J.isModular_blockForm j
    have hne : Nonempty (Fin (J.blockRank j)) := Fin.pos_iff_nonempty.mp (J.blockRank_pos j)
    have hsub := ((tamelyRamified_odd_normIdeal_and_even_rank hR hϖ hstarϖ hmod).2 hne).2
    obtain ⟨m, hm, hiso⟩ := exists_tamelyRamified_odd_hyperbolicPlaneSum hR hϖ hstarϖ _ hmod
    rw [Fintype.card_fin] at hm
    exact ⟨k, m, hk, hm, hsub, hiso⟩

/-- **Complete Henselian tamely ramified Jordan classification** (Jacobowitz 1962, §§4--8;
Shimura 2010, §14): over any Henselian tamely ramified DVR `(R, ϖ)` with `Irreducible ϖ` and
`star ϖ = -ϖ`, every nondegenerate finite-rank Hermitian lattice `(M, b, B)` admits a Jordan
modular block decomposition `J : ModularBlockDecomposition ϖ b B` whose invariant tuple
`(numBlocks, scaleExp, blockRank)` is isometric-unique and whose modular blocks canonically split
into `scaledDiagHermitian (ϖ ^ (2 * k)) u` at even scales and
`hyperbolicPlaneSum m (ϖ ^ (2 * k + 1))` at odd scales
(`\label{thm:jms-tame-jordan-classification}`). -/
theorem exists_tamelyRamified_jordan_classification
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Fintype ι] [DecidableEq ι]
    (hR : IsTamelyRamifiedDvr R) {ϖ : R} (hϖ : Irreducible ϖ)
    (hstarϖ : star ϖ = -ϖ) (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hB : B.IsSymm) (hnd : (⊤ : Submodule R M).IsNondegenerate B) :
    ∃ J : ModularBlockDecomposition ϖ b B,
      (∀ j : Fin J.numBlocks,
        (∃ (k : ℕ) (u : Fin (J.blockRank j) → selfAdjointUnits R),
            J.scaleExp j = 2 * k ∧ IsNormalLattice (J.blockForm j) ⊤ ∧
              HermitianIsometric (J.blockForm j)
                (scaledDiagHermitian (ϖ ^ (2 * k)) (fun i ↦ ((u i).1 : R)))) ∨
          (∃ k m : ℕ, J.scaleExp j = 2 * k + 1 ∧ J.blockRank j = 2 * m ∧
            IsSubnormalLattice (J.blockForm j) ⊤ ∧
              HermitianIsometric (J.blockForm j) (hyperbolicPlaneSum m (ϖ ^ (2 * k + 1))))) ∧
      ∀ J' : ModularBlockDecomposition ϖ b B,
        ∃ hnum : J.numBlocks = J'.numBlocks, ∀ j : Fin J.numBlocks,
          J.scaleExp j = J'.scaleExp (finCongr hnum j) ∧
            J.blockRank j = J'.blockRank (finCongr hnum j) := by
  obtain ⟨J⟩ := exists_modularBlockDecomposition hϖ b hB hnd
  refine ⟨J, fun j ↦ tamelyRamified_jordan_dichotomy hR hϖ hstarϖ J j, fun J' ↦ ?_⟩
  exact (ModularBlockDecomposition.unique_invariants hϖ (HermitianIsometric.refl B) J J').2.2.2.2

end TamelyRamifiedClassification

/-! ### 2. Concrete Arithmetic Realizations and Hypothesis-Sharpness Models -/

section ArithmeticRealizationsAndSharpness

/-- Every diagonal sesquilinear form `diagHermitian d` on `Fin n → R` is normal on `⊤`
(`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem isNormalLattice_diagHermitian_top {R : Type*} [CommRing R] [StarRing R]
    {n : ℕ} (d : Fin n → R) : IsNormalLattice (diagHermitian d) ⊤ := by
  rw [isNormalLattice_iff_scaleIdeal_le_normIdeal,
    scaleIdeal_eq_span_of_eq_span_range _ (Pi.basisFun R (Fin n)).span_eq.symm, Ideal.span_le]
  rintro _ ⟨i, j, rfl⟩
  by_cases hij : i = j
  · subst hij
    exact self_mem_normIdeal _ trivial
  · have h0 : diagHermitian d (Pi.basisFun R (Fin n) i) (Pi.basisFun R (Fin n) j) = 0 := by
      rw [← gramMatrix_apply, gramMatrix_diagHermitian, Matrix.diagonal_apply_ne _ hij]
    exact h0 ▸ (normIdeal _ ⊤).zero_mem

/-- **Subnormal non-diagonalizability theorem**: no subnormal Hermitian lattice is isometric to any
diagonal form `diagHermitian d` (`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem not_hermitianIsometric_diagHermitian_of_subnormal {R M : Type*} [CommRing R] [StarRing R]
    [AddCommGroup M] [Module R M] {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hsub : IsSubnormalLattice B ⊤) {n : ℕ} (d : Fin n → R) :
    ¬ HermitianIsometric B (diagHermitian d) := by
  rintro ⟨e, he⟩
  have hsub' := hsub.map_linearEquiv e he
  rw [Submodule.map_top, LinearEquiv.range] at hsub'
  exact hsub'.not_isNormalLattice (isNormalLattice_diagHermitian_top d)

private lemma irreducible_algebraMap_starAtPrime_of_span {A : Type*} [CommRing A] [StarRing A]
    (P : Ideal A) [P.IsPrime] (hP : P = P.comap (starRingEnd A))
    [IsDomain (StarAtPrime P hP)] {π : A} (hspan : P = Ideal.span {π})
    (hle : P.primeCompl ≤ nonZeroDivisors A) (hπ0 : π ≠ 0) :
    Irreducible (algebraMap A (StarAtPrime P hP) π) := by
  let Rₚ := StarAtPrime P hP
  have hinj := IsLocalization.injective Rₚ hle
  have hmax : IsLocalRing.maximalIdeal Rₚ = Ideal.span {algebraMap A Rₚ π} :=
    ((IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ).symm.trans
      (congrArg (Ideal.map (algebraMap A Rₚ)) hspan)).trans
      (by rw [Ideal.map_span, Set.image_singleton])
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    ((map_ne_zero_iff _ hinj).mpr hπ0) hmax

/-- **Concrete unramified DVR realization `ℤ[i]_{(3)}`**: every nondegenerate Hermitian lattice over
`ℤ[i]_{(3)}` is normal and diagonalizes with powers of `3`, and `H(1)` diagonalizes over
`selfAdjointUnits` (`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem exists_gaussianInertThree_diagonalization {M ι : Type*} [AddCommGroup M]
    [Module (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star) M] [Fintype ι]
    (b : Module.Basis ι (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star) M)
    {B : M →ₗ⋆[StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star]
      M →ₗ[StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star]
      StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star}
    (hB : B.IsSymm) (hnd : (⊤ : Submodule _ M).IsNondegenerate B) :
    let R₃ := StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star
    IsNormalLattice B ⊤ ∧
      (∃ uH : Fin 2 → selfAdjointUnits R₃,
        HermitianIsometric (HyperbolicPlanes.hermitianHyperbolicForm (1 : R₃))
          (diagHermitian (fun i ↦ ((uH i).1 : R₃)))) ∧
      ∃ (u : Fin (Fintype.card ι) → selfAdjointUnits R₃) (e : Fin (Fintype.card ι) → ℕ),
        Monotone e ∧ HermitianIsometric B
          (diagHermitian (fun i ↦ ((u i).1 : R₃) * (algebraMap GaussianInt R₃ 3) ^ e i)) := by
  intro R₃
  have hϖ₃ : Irreducible (algebraMap GaussianInt R₃ 3) :=
    irreducible_algebraMap_starAtPrime_of_span gaussianInertThreeIdeal
      gaussianInertThreeIdeal_comap_star gaussianInertThreeIdeal_def
      gaussianInertThreeIdeal.primeCompl_le_nonZeroDivisors (by decide)
  have hsa₃ : IsSelfAdjoint (algebraMap GaussianInt R₃ 3) := by
    rw [isSelfAdjoint_iff, star_algebraMap_starAtPrime]
    exact congrArg _ (by decide)
  have hunimH : IsUnimodularBasis (HyperbolicPlanes.stdProdBasis R₃)
      (HyperbolicPlanes.hermitianHyperbolicForm (1 : R₃)) :=
    isModularBasis_one_iff.mp (isModularBasis_hermitianHyperbolicForm one_ne_zero ⟨1, by simp⟩)
  obtain ⟨uH₀, hIsoH₀⟩ := exists_unramified_unimodular_diagonalization
    hasUnitStarTrace_gaussianInertThree (HyperbolicPlanes.stdProdBasis R₃) hunimH
  have hrH := reindex_scaledDiag_card 1 uH₀
  rw [scaledDiagHermitian_one, scaledDiagHermitian_one] at hrH
  obtain ⟨hnorm, u, e, hmono, hIso⟩ := exists_unramified_dvr_diagonalization
    hasUnitStarTrace_gaussianInertThree hϖ₃ hsa₃ b hB hnd
  exact ⟨hnorm, ⟨_, hIsoH₀.trans hrH⟩, u, e, hmono, hIso⟩

/-- **Concrete finite unramified realization `𝔽_9 / 𝔽_3`**: every rank-`n` unimodular Hermitian
lattice over `QuadraticAlgebra (ZMod 3) (-1) 0` is isometric to `⟨1, ..., 1⟩`
(`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem exists_gaussianZModThree_unimodular_ones {N ι : Type*}
    [AddCommGroup N] [Module (QuadraticAlgebra (ZMod 3) (-1) 0) N] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (QuadraticAlgebra (ZMod 3) (-1) 0) N)
    {B : N →ₗ⋆[QuadraticAlgebra (ZMod 3) (-1) 0] N →ₗ[QuadraticAlgebra (ZMod 3) (-1) 0]
      QuadraticAlgebra (ZMod 3) (-1) 0} (hunim : IsUnimodularBasis b B) :
    HermitianIsometric B
      (diagHermitian (fun _ : Fin (Fintype.card ι) ↦ (1 : QuadraticAlgebra (ZMod 3) (-1) 0))) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Finite (IsLocalRing.ResidueField (ZMod 3)) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  refine exists_henselian_quadraticAlgebra_unimodular_ones (fun rbar ↦ ?_) b hunim
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective rbar
  rw [← map_pow, ← map_mul, ← map_add]
  intro heq
  have hr : r ^ 2 = (-1 : ZMod 3) + 0 * r := (IsLocalRing.residue (ZMod 3)).injective heq
  clear heq
  revert r hr
  decide

/-- **Complete tamely ramified realization `PowerSeriesNegDvr ℚ`**: every odd-scale
`X ^ (2 * k + 1)`-modular lattice has even rank, splits into `m` hyperbolic planes
`hyperbolicPlaneSum m (X ^ (2 * k + 1))`, and when nonempty is strictly subnormal and not isometric
to any diagonal form (`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem powerSeriesNegDvr_rat_odd_hyperbolic_and_nondiag {M ι : Type*}
    [AddCommGroup M] [Module (PowerSeriesNegDvr ℚ) M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (PowerSeriesNegDvr ℚ) M) {k : ℕ}
    {B : M →ₗ⋆[PowerSeriesNegDvr ℚ] M →ₗ[PowerSeriesNegDvr ℚ] PowerSeriesNegDvr ℚ}
    (hmod : IsModularBasis b
      ((PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1) : PowerSeriesNegDvr ℚ) B) :
    (∃ m : ℕ, Fintype.card ι = 2 * m ∧ HermitianIsometric B
      (hyperbolicPlaneSum m
        ((PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1) : PowerSeriesNegDvr ℚ))) ∧
      (Nonempty ι → IsSubnormalLattice B ⊤ ∧ ∀ (n : ℕ) (d : Fin n → PowerSeriesNegDvr ℚ),
        ¬ HermitianIsometric B (diagHermitian d)) := by
  let Rₚ := PowerSeriesNegDvr ℚ
  let Xₚ : Rₚ := (PowerSeries.X : PowerSeries ℚ)
  have hX : Irreducible Xₚ := PowerSeries.irreducible_X
  have hadic0 : IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) (PowerSeries ℚ) :=
    inferInstance
  have hadic : IsAdicComplete (IsLocalRing.maximalIdeal Rₚ) Rₚ := hX.maximalIdeal_eq.symm ▸ hadic0
  let _ : HenselianRing Rₚ (IsLocalRing.maximalIdeal Rₚ) :=
    @IsAdicComplete.henselianRing Rₚ _ (IsLocalRing.maximalIdeal Rₚ) hadic
  have hstarX : star Xₚ = -Xₚ := by
    change (PowerSeries.mk fun n ↦ (-1 : ℚ) ^ n * PowerSeries.coeff n PowerSeries.X) =
      -(PowerSeries.X : PowerSeries ℚ)
    ext n
    rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X]
    split_ifs with hn
    · subst hn
      ring
    · ring
  have hR := isTamelyRamifiedDvr_powerSeriesNegDvr_rat
  refine ⟨exists_tamelyRamified_odd_hyperbolicPlaneSum hR hX hstarX b hmod, fun hne ↦ ?_⟩
  have hsub := ((tamelyRamified_odd_normIdeal_and_even_rank hR hX hstarX hmod).2 hne).2
  exact ⟨hsub, fun n d ↦ not_hermitianIsometric_diagHermitian_of_subnormal hsub d⟩

/-- **Sharpness of unramifiedness for diagonalization (`ℤ[√-3]_{(√-3)}`)**: over the tamely
ramified DVR `ℤ[√-3]_{(√-3)}` with uniformizer `ϖ = √-3`, `H(ϖ)` is `ϖ`-modular, has
`normIdeal = (ϖ ^ 2) < (ϖ) = scaleIdeal` (strictly subnormal), and is **not** isometric to any
diagonal form `diagHermitian d` (`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem zsqrtdNegThree_hyperbolic_subnormal_and_nondiag :
    let Rₜ := StarAtPrime (zsqrtdRamifiedIdeal 3) (zsqrtdRamifiedIdeal_comap_star 3)
    let ϖ : Rₜ := algebraMap (Zsqrtd (-((3 : ℕ) : ℤ))) Rₜ Zsqrtd.sqrtd
    IsModularBasis (HyperbolicPlanes.stdProdBasis Rₜ) ϖ
        (HyperbolicPlanes.hermitianHyperbolicForm ϖ) ∧
      scaleIdeal (HyperbolicPlanes.hermitianHyperbolicForm ϖ) ⊤ = Ideal.span {ϖ} ∧
      normIdeal (HyperbolicPlanes.hermitianHyperbolicForm ϖ) ⊤ = Ideal.span {ϖ ^ 2} ∧
      IsSubnormalLattice (HyperbolicPlanes.hermitianHyperbolicForm ϖ) ⊤ ∧
      ∀ (n : ℕ) (d : Fin n → Rₜ),
        ¬ HermitianIsometric (HyperbolicPlanes.hermitianHyperbolicForm ϖ) (diagHermitian d) := by
  intro Rₜ ϖ
  let A₃ := Zsqrtd (-((3 : ℕ) : ℤ))
  have hd3 : (-((3 : ℕ) : ℤ)) < 0 := by decide
  let _ : NoZeroDivisors A₃ := ⟨fun {a b} h ↦ by
    have hn : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, (Zsqrtd.norm_eq_zero_iff hd3 _).mpr h]
    exact (mul_eq_zero.mp hn).imp (Zsqrtd.norm_eq_zero_iff hd3 a).mp
      (Zsqrtd.norm_eq_zero_iff hd3 b).mp⟩
  let _ : IsDomain A₃ := NoZeroDivisors.to_isDomain A₃
  have hϖ : Irreducible ϖ :=
    irreducible_algebraMap_starAtPrime_of_span (zsqrtdRamifiedIdeal 3)
      (zsqrtdRamifiedIdeal_comap_star 3) (zsqrtdRamifiedIdeal_def 3)
      (zsqrtdRamifiedIdeal 3).primeCompl_le_nonZeroDivisors (by decide)
  have hstarϖ : star ϖ = -ϖ := by
    rw [star_algebraMap_starAtPrime, ← map_neg]
    exact congrArg _ (by decide)
  have hass : Associated ϖ (star ϖ) :=
    ⟨-1, by rw [hstarϖ, Units.val_neg, Units.val_one, mul_neg_one]⟩
  have hmod : IsModularBasis (HyperbolicPlanes.stdProdBasis Rₜ) (ϖ ^ (2 * 0 + 1))
      (HyperbolicPlanes.hermitianHyperbolicForm ϖ) := by
    simpa using isModularBasis_hermitianHyperbolicForm hϖ.ne_zero hass
  obtain ⟨hnorm_eq, hsub⟩ := (tamelyRamified_odd_normIdeal_and_even_rank
    isTamelyRamifiedDvr_zsqrtdNegThree hϖ hstarϖ hmod).2 ⟨0⟩
  have hmod₁ : IsModularBasis (HyperbolicPlanes.stdProdBasis Rₜ) ϖ
      (HyperbolicPlanes.hermitianHyperbolicForm ϖ) := by simpa using hmod
  exact ⟨hmod₁, hmod₁.scaleIdeal_top, by simpa using hnorm_eq, hsub,
    fun n d ↦ not_hermitianIsometric_diagHermitian_of_subnormal hsub d⟩

/-- **Sharpness of `IsSurjectiveUnitStarNorm` for unimodular uniqueness (`ℂ`)**: `ℂ` satisfies
`HasUnitStarTrace ℂ`, yet `¬ IsSurjectiveUnitStarNorm ℂ`, and the rank-`2` unimodular forms
`⟨1, 1⟩` and `⟨1, -1⟩` on `Fin 2 → ℂ` are **not** isometric
(`\label{thm:jms-arithmetic-realizations-sharpness}`). -/
theorem complex_unramified_unimodular_sharpness :
    HasUnitStarTrace ℂ ∧ ¬ IsSurjectiveUnitStarNorm ℂ ∧
      IsUnimodularBasis (Pi.basisFun ℂ (Fin 2)) (diagHermitian ![(1 : ℂ), 1]) ∧
      IsUnimodularBasis (Pi.basisFun ℂ (Fin 2)) (diagHermitian ![(1 : ℂ), -1]) ∧
      ¬ HermitianIsometric (diagHermitian ![(1 : ℂ), 1]) (diagHermitian ![(1 : ℂ), -1]) := by
  have htr : HasUnitStarTrace ℂ := hasUnitStarTrace_of_isUnit_two (IsUnit.mk0 (2 : ℂ) two_ne_zero)
  have hunim₁ : IsUnimodularBasis (Pi.basisFun ℂ (Fin 2)) (diagHermitian ![(1 : ℂ), 1]) := by
    rw [isUnimodularBasis_iff, gramMatrix_diagHermitian, Matrix.det_diagonal]
    refine ⟨isSymm_diagHermitian fun i ↦ ?_, by simp⟩
    fin_cases i
    · exact IsSelfAdjoint.one ℂ
    · exact IsSelfAdjoint.one ℂ
  have hunim₂ : IsUnimodularBasis (Pi.basisFun ℂ (Fin 2)) (diagHermitian ![(1 : ℂ), -1]) := by
    rw [isUnimodularBasis_iff, gramMatrix_diagHermitian, Matrix.det_diagonal]
    refine ⟨isSymm_diagHermitian fun i ↦ ?_, by simp [Fin.prod_univ_two]⟩
    fin_cases i
    · exact IsSelfAdjoint.one ℂ
    · exact (IsSelfAdjoint.one ℂ).neg
  refine ⟨htr, not_isSurjectiveUnitStarNorm_complex, hunim₁, hunim₂, fun hiso ↦ ?_⟩
  have hsame := hiso.sameDetModStarNorm_det (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2))
  rw [gramMatrix_diagHermitian, gramMatrix_diagHermitian, Matrix.det_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_two, Fin.prod_univ_two, sameDetModStarNorm_def] at hsame
  obtain ⟨w, hw⟩ := hsame
  have hmem : (⟨-1, neg_one_mem_selfAdjointUnits⟩ : selfAdjointUnits ℂ) ∈
      unitStarNormSubgroup ℂ := by
    rw [mem_unitStarNormSubgroup_iff]
    refine ⟨w, Subtype.ext (Units.ext ?_)⟩
    rw [coe_unitStarNormHom_apply]
    simpa using hw.symm
  rw [mem_unitStarNormSubgroup_complex_iff] at hmem
  norm_num at hmem

end ArithmeticRealizationsAndSharpness

end HermitianLattices.JordanModularSplitting
