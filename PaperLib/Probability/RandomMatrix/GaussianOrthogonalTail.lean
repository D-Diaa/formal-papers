module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.InhomogeneousGaussianConcentration
public import PaperLib.Probability.StatisticalMechanics.SherringtonKirkpatrick
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Entrywise and Sharp Spectral-Norm Tail Bounds for Normalized GOE Matrices

Non-asymptotic entrywise maximum and operator-norm tail bounds (with sharp edge constant `2`)
for normalized real Gaussian Orthogonal Ensemble (GOE) matrices
`J = skCouplingMatrix G = (1 / √d) • G` where `IsGOEMatrix G P` or under `goeMatrixMeasure d`:
1. Symmetrized Gaussian representation (`goeScaleMatrix`) and `inhomogeneousMaxEntry = √(2 / d)`.
2. Maximum Rayleigh quotient `symmMaxRayleigh` and `𝔼[symmMaxRayleigh J] ≤ 2` via Gaussian
   comparison and sphere covering nets.
3. Sharp spectral-norm and `ℓ₂` operator-norm tail bounds `≤ 2 * exp (-d * s² / 8)`.
4. Entrywise maximum tail bound `≤ 2 * d² * exp (-d * t² / 4)`.
5. Combined high-probability bounds and concrete `d = 1` and `d = 2` witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Sym2 Topology

namespace ProbabilityTheory

/-! ### 1. Symmetrized Gaussian Representation of Normalized GOE Matrices -/

section GOERepresentation

/-- Entrywise scale matrix for `J = d⁻¹/² G`: `√(2 / d)` on the diagonal and `√(1 / d)` off. -/
def goeScaleMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i = j then Real.sqrt (2 / (d : ℝ)) else Real.sqrt (1 / (d : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.goeScaleMatrix`. -/
theorem goeScaleMatrix_def (d : ℕ) : goeScaleMatrix d =
    Matrix.of fun i j ↦ if i = j then Real.sqrt (2 / (d : ℝ)) else Real.sqrt (1 / (d : ℝ)) := by
  rw [goeScaleMatrix]

/-- Entrywise evaluation of `ProbabilityTheory.goeScaleMatrix`. -/
@[simp, grind =]
theorem goeScaleMatrix_apply (d : ℕ) (i j : Fin d) : goeScaleMatrix d i j =
    if i = j then Real.sqrt (2 / (d : ℝ)) else Real.sqrt (1 / (d : ℝ)) := by
  rw [goeScaleMatrix_def]; rfl

/-- `ProbabilityTheory.goeScaleMatrix d` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_goeScaleMatrix (d : ℕ) : (goeScaleMatrix d).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, goeScaleMatrix_apply, eq_comm]

/-- `ProbabilityTheory.goeScaleMatrix d` is symmetric (`Matrix.IsHermitian` over `ℝ`). -/
theorem isHermitian_goeScaleMatrix (d : ℕ) : (goeScaleMatrix d).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp only [star_trivial, goeScaleMatrix_apply, eq_comm]

/-- Maximum entrywise scale of `ProbabilityTheory.goeScaleMatrix d` is `√(2 / d)` for `1 ≤ d`. -/
theorem inhomogeneousMaxEntry_goeScaleMatrix {d : ℕ} (hd : 1 ≤ d) :
    inhomogeneousMaxEntry (goeScaleMatrix d) = Real.sqrt (2 / (d : ℝ)) := by
  refine le_antisymm (inhomogeneousMaxEntry_le (Real.sqrt_nonneg _) fun i j ↦ ?_) ?_
  · rw [goeScaleMatrix_apply]; split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by gcongr; norm_num)
  · have hle := abs_apply_le_inhomogeneousMaxEntry (goeScaleMatrix d) ⟨0, hd⟩ ⟨0, hd⟩
    simpa only [goeScaleMatrix_apply, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)] using hle

private lemma upperPairToSym2_injective (d : ℕ) :
    Function.Injective (fun u : {p : Fin d × Fin d // p.1 ≤ p.2} ↦ s(u.1.1, u.1.2)) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d'⟩, hcd⟩ h; rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · obtain rfl : a = b := le_antisymm hab hcd; rfl

private lemma goeScaleMatrix_sq_eq {d : ℕ} (hd : 1 ≤ d) (i j : Fin d) :
    NNReal.mk (goeScaleMatrix d i j ^ 2) (sq_nonneg _) =
      NNReal.mk ((1 / Real.sqrt (d : ℝ)) ^ 2) (sq_nonneg _) * goeEntryVariance i j := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply NNReal.coe_injective
  simp only [NNReal.coe_mk, NNReal.coe_mul, goeScaleMatrix_apply, goeEntryVariance_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, NNReal.coe_ofNat, div_pow, one_pow,
      Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 2 / (d : ℝ))]; ring
  · simp only [hij, ↓reduceIte, NNReal.coe_one, mul_one, div_pow, one_pow,
      Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 1 / (d : ℝ))]

/-- **Law identification for normalized GOE matrices.** For `1 ≤ d` and `IsGOEMatrix G P`,
`skCouplingMatrix (G ω)` has law
`(symmGaussianMeasure (Fin d)).map (symmGaussianMatrix (goeScaleMatrix d))`. -/
theorem IsGOEMatrix.hasLaw_skCouplingMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P) :
    HasLaw (fun ω ↦ skCouplingMatrix (G ω))
      ((symmGaussianMeasure (Fin d)).map (symmGaussianMatrix (goeScaleMatrix d))) P := by
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let U := {p : Fin d × Fin d // p.1 ≤ p.2}
  let ν : U → Measure ℝ := fun u ↦
    gaussianReal 0 (NNReal.mk (goeScaleMatrix d u.1.1 u.1.2 ^ 2) (sq_nonneg _))
  have hind_G : iIndepFun (fun (u : U) ω ↦ (1 / Real.sqrt (d : ℝ)) * G ω u.1.1 u.1.2) P :=
    hG.iIndepFun_upper.comp (fun _ x ↦ (1 / Real.sqrt (d : ℝ)) * x) fun _ ↦ by fun_prop
  have hlaw_G : ∀ u : U,
      HasLaw (fun ω ↦ (1 / Real.sqrt (d : ℝ)) * G ω u.1.1 u.1.2) (ν u) P := fun u ↦ by
    have hmul := gaussianReal_const_mul (hG.hasLaw_apply u.1.1 u.1.2) (1 / Real.sqrt (d : ℝ))
    rwa [mul_zero, ← goeScaleMatrix_sq_eq hd] at hmul
  have hG_law :
      HasLaw (fun ω ↦ skCouplingMatrix (G ω)) ((Measure.pi ν).map goeMatrixFromUpper) P := by
    refine ((hasLaw_map measurable_goeMatrixFromUpper.aemeasurable).comp
      (hind_G.hasLaw_pi hlaw_G)).congr (hG.ae_isHermitian.mono fun ω hω ↦ ?_)
    have hself := goeMatrixFromUpper_eq_self (isHermitian_skCouplingMatrix hω)
    simpa [skCouplingMatrix_apply] using hself.symm
  let emb : U ↪ Sym2 (Fin d) := ⟨fun u ↦ s(u.1.1, u.1.2), upperPairToSym2_injective d⟩
  have hind_S : iIndepFun
      (fun (u : U) (g : Sym2 (Fin d) → ℝ) ↦ goeScaleMatrix d u.1.1 u.1.2 * g (emb u))
      (symmGaussianMeasure (Fin d)) := by
    rw [symmGaussianMeasure_def]
    exact ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
      emb.injective).comp (fun u x ↦ goeScaleMatrix d u.1.1 u.1.2 * x) fun _ ↦ by fun_prop
  have hlaw_S : ∀ u : U,
      HasLaw (fun g : Sym2 (Fin d) → ℝ ↦ goeScaleMatrix d u.1.1 u.1.2 * g (emb u))
        (ν u) (symmGaussianMeasure (Fin d)) := fun u ↦ by
    dsimp only [ν, emb, Function.Embedding.coeFn_mk]
    have h := hasLaw_symmGaussianMatrix_apply (goeScaleMatrix d) u.1.1 u.1.2
    simp only [symmGaussianMatrix_apply] at h
    convert h
    rfl
  have hS_eq : symmGaussianMatrix (goeScaleMatrix d) =
      fun g ↦ goeMatrixFromUpper (fun u : U ↦ goeScaleMatrix d u.1.1 u.1.2 * g (emb u)) := by
    funext g
    have hherm : (symmGaussianMatrix (goeScaleMatrix d) g).IsHermitian :=
      Matrix.IsHermitian.ext fun i j ↦ by
        simpa only [star_trivial] using
          (isSymm_symmGaussianMatrix (isSymm_goeScaleMatrix d) g).apply i j
    simpa [emb, symmGaussianMatrix_apply] using (goeMatrixFromUpper_eq_self hherm).symm
  have hS_law : HasLaw (symmGaussianMatrix (goeScaleMatrix d))
      ((Measure.pi ν).map goeMatrixFromUpper) (symmGaussianMeasure (Fin d)) :=
    hS_eq ▸ (hasLaw_map measurable_goeMatrixFromUpper.aemeasurable).comp (hind_S.hasLaw_pi hlaw_S)
  rwa [← hS_law.map_eq] at hG_law

/-- Canonical-measure specialization of `ProbabilityTheory.IsGOEMatrix.hasLaw_skCouplingMatrix`
under `ProbabilityTheory.goeMatrixMeasure d` for `1 ≤ d`. -/
theorem hasLaw_skCouplingMatrix_goeMatrixMeasure {d : ℕ} (hd : 1 ≤ d) :
    HasLaw (fun G : Matrix (Fin d) (Fin d) ℝ ↦ skCouplingMatrix G)
      ((symmGaussianMeasure (Fin d)).map (symmGaussianMatrix (goeScaleMatrix d)))
      (goeMatrixMeasure d) :=
  IsGOEMatrix.hasLaw_skCouplingMatrix hd (isGOEMatrix_id_goeMatrixMeasure d)

end GOERepresentation

/-! ### 2. Maximum Rayleigh Quotient and Sharp Edge Expectation via Gaussian Comparison -/

section MaxRayleighAndGaussianComparison

/-- Maximum Rayleigh quotient `sup_{‖x‖₂ = 1} ⟨x, A x⟩` of a real `d × d` matrix `A`. -/
def symmMaxRayleigh {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {x ⬝ᵥ (A *ᵥ x) | (x : Fin d → ℝ) (_ : ∑ i, x i ^ 2 = 1)}

/-- Definitional unfolding of `ProbabilityTheory.symmMaxRayleigh`. -/
theorem symmMaxRayleigh_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    symmMaxRayleigh A = sSup {x ⬝ᵥ (A *ᵥ x) | (x : Fin d → ℝ) (_ : ∑ i, x i ^ 2 = 1)} := by
  rw [symmMaxRayleigh]

private lemma norm_toEuclideanSpace_sq {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp

private lemma dotProduct_mulVec_eq_inner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) =
      inner ℝ u (A.toEuclideanLin v) := by
  rw [PiLp.inner_apply]; simp only [dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma abs_dotProduct_mulVec_self_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : |x ⬝ᵥ (A *ᵥ x)| ≤ Matrix.spectralNorm A * ∑ i, x i ^ 2 := by
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  rw [dotProduct_mulVec_eq_inner A y y, ← norm_toEuclideanSpace_sq x]
  calc |inner ℝ y (A.toEuclideanLin y)|
      ≤ ‖y‖ * ‖A.toEuclideanLin y‖ := abs_real_inner_le_norm y (A.toEuclideanLin y)
    _ ≤ ‖y‖ * (Matrix.spectralNorm A * ‖y‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm A y) (norm_nonneg y)
    _ = Matrix.spectralNorm A * ‖y‖ ^ 2 := by ring

private lemma sum_sq_pi_single_one {d : ℕ} (hd : 1 ≤ d) :
    ∑ i : Fin d, (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) i ^ 2 = (1 : ℝ) := by
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp only [Pi.single_eq_same, one_pow]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bddAbove_rayleighSet {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove {x ⬝ᵥ (A *ᵥ x) | (x : Fin d → ℝ) (_ : ∑ i, x i ^ 2 = 1)} := by
  refine ⟨Matrix.spectralNorm A, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have habs := abs_dotProduct_mulVec_self_le A x; rw [hx, mul_one] at habs
  exact (le_abs_self _).trans habs

/-- Every unit vector `x` (`∑ i, x i ^ 2 = 1`) satisfies
`x ⬝ᵥ (A *ᵥ x) ≤ symmMaxRayleigh A`. -/
theorem dotProduct_mulVec_le_symmMaxRayleigh {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {x : Fin d → ℝ} (hx : ∑ i, x i ^ 2 = 1) : x ⬝ᵥ (A *ᵥ x) ≤ symmMaxRayleigh A :=
  le_csSup (bddAbove_rayleighSet A) ⟨x, hx, rfl⟩

/-- Characterization of `symmMaxRayleigh A ≤ c` for `1 ≤ d`. -/
theorem symmMaxRayleigh_le_iff {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} :
    symmMaxRayleigh A ≤ c ↔ ∀ x : Fin d → ℝ, ∑ i, x i ^ 2 = 1 → x ⬝ᵥ (A *ᵥ x) ≤ c := by
  have hne : ({x ⬝ᵥ (A *ᵥ x) | (x : Fin d → ℝ) (_ : ∑ i, x i ^ 2 = 1)}).Nonempty :=
    ⟨_, Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ), sum_sq_pi_single_one hd, rfl⟩
  rw [symmMaxRayleigh_def, csSup_le_iff (bddAbove_rayleighSet A) hne]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- `symmMaxRayleigh A` never exceeds `Matrix.spectralNorm A`. -/
theorem symmMaxRayleigh_le_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    symmMaxRayleigh A ≤ Matrix.spectralNorm A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [symmMaxRayleigh_def, Matrix.spectralNorm_nonneg]
  · refine (symmMaxRayleigh_le_iff hd A).mpr fun x hx ↦ ?_
    have habs := abs_dotProduct_mulVec_self_le A x; rw [hx, mul_one] at habs
    exact (le_abs_self _).trans habs

/-- `|symmMaxRayleigh A| ≤ Matrix.spectralNorm A` for every `A : Matrix (Fin d) (Fin d) ℝ`. -/
theorem abs_symmMaxRayleigh_le_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    |symmMaxRayleigh A| ≤ Matrix.spectralNorm A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [symmMaxRayleigh_def, Matrix.spectralNorm_nonneg]
  · refine abs_le.mpr ⟨?_, symmMaxRayleigh_le_spectralNorm A⟩
    let x : Fin d → ℝ := Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have hx : ∑ i, x i ^ 2 = 1 := sum_sq_pi_single_one hd
    have habs := abs_dotProduct_mulVec_self_le A x; rw [hx, mul_one] at habs
    linarith [(abs_le.mp habs).1, dotProduct_mulVec_le_symmMaxRayleigh A hx]

private lemma symmMaxRayleigh_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    symmMaxRayleigh (A + B) ≤ symmMaxRayleigh A + symmMaxRayleigh B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [symmMaxRayleigh_def]
  · refine (symmMaxRayleigh_le_iff hd (A + B)).mpr fun x hx ↦ ?_
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_le_add (dotProduct_mulVec_le_symmMaxRayleigh A hx)
      (dotProduct_mulVec_le_symmMaxRayleigh B hx)

/-- `ProbabilityTheory.symmMaxRayleigh` is `1`-Lipschitz in `Matrix.spectralNorm`. -/
theorem abs_symmMaxRayleigh_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |symmMaxRayleigh A - symmMaxRayleigh B| ≤ Matrix.spectralNorm (A - B) := by
  have ha := symmMaxRayleigh_add_le B (A - B); rw [add_sub_cancel] at ha
  have hb := symmMaxRayleigh_add_le A (B - A); rw [add_sub_cancel] at hb
  exact abs_sub_le_iff.mpr
    ⟨by linarith [symmMaxRayleigh_le_spectralNorm (A - B)],
     by linarith [symmMaxRayleigh_le_spectralNorm (B - A), Matrix.spectralNorm_sub_rev B A]⟩

private lemma continuous_spectralNorm (d : ℕ) :
    Continuous (Matrix.spectralNorm (m := Fin d) (n := Fin d)) := by
  let φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

/-- Continuity of `ProbabilityTheory.symmMaxRayleigh` on `Matrix (Fin d) (Fin d) ℝ`. -/
@[fun_prop]
theorem continuous_symmMaxRayleigh (d : ℕ) : Continuous (symmMaxRayleigh (d := d)) := by
  refine Metric.continuous_iff.mpr fun A ε hε ↦ ?_
  have hmem : {B : Matrix (Fin d) (Fin d) ℝ | Matrix.spectralNorm (B - A) < ε} ∈ 𝓝 A :=
    ((continuous_spectralNorm d).comp
      (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simpa using hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  exact ⟨δ, hδ, fun B hB ↦ (abs_symmMaxRayleigh_sub_le B A).trans_lt (hball hB)⟩

/-- For any symmetric (`IsHermitian`) matrix `A : Matrix (Fin d) (Fin d) ℝ`,
`Matrix.spectralNorm A = max (symmMaxRayleigh A) (symmMaxRayleigh (-A))`. -/
theorem spectralNorm_eq_max_symmMaxRayleigh {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : Matrix.spectralNorm A =
      max (symmMaxRayleigh A) (symmMaxRayleigh (-A)) := by
  refine le_antisymm ?_ (max_le (symmMaxRayleigh_le_spectralNorm A)
    (by simpa only [Matrix.spectralNorm_neg] using symmMaxRayleigh_le_spectralNorm (-A)))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : Matrix.spectralNorm A = 0 := by
      rw [Matrix.spectralNorm_def, show LinearMap.toContinuousLinearMap A.toEuclideanLin = 0 by
        ext v i; exact Fin.elim0 i, norm_zero]
    rw [h0, show symmMaxRayleigh A = 0 by simp [symmMaxRayleigh_def]]; exact le_max_left _ _
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [Matrix.spectralNorm_eq_l2OpNorm, hA.l2_opNorm_eq_norm_eigenvalues]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin d ↦ |hA.eigenvalues i|)
    have hnorm_ev : ‖hA.eigenvalues‖ = |hA.eigenvalues i₀| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i₀)
      rw [Real.norm_eq_abs, ← hi₀]
      exact Finset.le_sup' (fun j : Fin d ↦ |hA.eigenvalues j|) (Finset.mem_univ i)
    let v : EuclideanSpace ℝ (Fin d) := hA.eigenvectorBasis i₀
    have hv_sq : ∑ i : Fin d, v.ofLp i ^ 2 = 1 := by
      rw [← norm_toEuclideanSpace_sq, hA.eigenvectorBasis.norm_eq_one i₀, one_pow]
    have hmul : A *ᵥ v.ofLp = hA.eigenvalues i₀ • v.ofLp := by
      simpa [v] using hA.mulVec_eigenvectorBasis i₀
    have hquad : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = hA.eigenvalues i₀ := by
      rw [hmul, dotProduct_smul, smul_eq_mul,
        show v.ofLp ⬝ᵥ v.ofLp = ∑ i : Fin d, v.ofLp i ^ 2 by simp [dotProduct, sq], hv_sq, mul_one]
    have hquad_neg : v.ofLp ⬝ᵥ ((-A) *ᵥ v.ofLp) = -hA.eigenvalues i₀ := by
      rw [Matrix.neg_mulVec, dotProduct_neg, hquad]
    rw [hnorm_ev]; rcases le_total 0 (hA.eigenvalues i₀) with hge | hle
    · rw [abs_of_nonneg hge, ← hquad]
      exact le_max_of_le_left (dotProduct_mulVec_le_symmMaxRayleigh A hv_sq)
    · rw [abs_of_nonpos hle, ← hquad_neg]
      exact le_max_of_le_right (dotProduct_mulVec_le_symmMaxRayleigh (-A) hv_sq)

/-- For any symmetric (`IsHermitian`) matrix `A : Matrix (Fin d) (Fin d) ℝ`,
`‖A‖ = max (symmMaxRayleigh A) (symmMaxRayleigh (-A))`. -/
theorem l2OpNorm_eq_max_symmMaxRayleigh {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : ‖A‖ = max (symmMaxRayleigh A) (symmMaxRayleigh (-A)) := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm]; exact spectralNorm_eq_max_symmMaxRayleigh hA

/-- Integrability of `g ↦ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g)` under
`symmGaussianMeasure (Fin d)`. -/
theorem integrable_symmMaxRayleigh_symmGaussianMatrix (d : ℕ) :
    Integrable (fun g ↦ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g))
      (symmGaussianMeasure (Fin d)) := by
  refine (integrable_opNorm_symmGaussianMatrix (goeScaleMatrix d)).mono'
    ((continuous_symmMaxRayleigh d).comp
      (continuous_symmGaussianMatrix (goeScaleMatrix d))).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, ← Matrix.spectralNorm_eq_l2OpNorm]
  exact abs_symmMaxRayleigh_le_spectralNorm _

private lemma sum_prod_sym2 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Sym2 ι → ℝ) :
    ∑ i : ι, ∑ j : ι, G s(i, j) = ∑ e : Sym2 ι, (if e.IsDiag then (1 : ℝ) else 2) * G e := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := fun p : ι × ι ↦ s(p.1, p.2)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      have hfilt : (Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, a)) = {(a, a)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_singleton, Prod.mk.injEq]; tauto
      rw [hfilt]; simp
    · have hfilt : (Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      have hne : ((a, b) : ι × ι) ≠ (b, a) := fun h ↦ hab (congrArg Prod.fst h)
      have hnotdiag : ¬ (s(a, b) : Sym2 ι).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hab
      rw [hfilt, Finset.sum_pair hne]; simp only [Sym2.eq_swap, hnotdiag, ↓reduceIte]; ring

private def rayleighSym2Coeff (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : Sym2 (Fin d) → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then Real.sqrt (2 / (d : ℝ)) * u i ^ 2
    else 2 * Real.sqrt (1 / (d : ℝ)) * u i * u j, fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]; ring⟩

private lemma dotProduct_mulVec_symmGaussianMatrix_eq_sum (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : Sym2 (Fin d) → ℝ) :
    u.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ u.ofLp) =
      ∑ e : Sym2 (Fin d), rayleighSym2Coeff d u e * g e := by
  let G : Sym2 (Fin d) → ℝ := Sym2.lift ⟨fun i j ↦ u i * (goeScaleMatrix d i j * g s(i, j)) * u j,
    fun i j ↦ by dsimp only; rw [Sym2.eq_swap, (isSymm_goeScaleMatrix d).apply j i]; ring⟩
  have h1 : u.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ u.ofLp) =
      ∑ i : Fin d, ∑ j : Fin d, G s(i, j) := by
    simp only [G, Sym2.lift_mk, dotProduct, Matrix.mulVec, symmGaussianMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_prod_sym2 G]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij; simp [G, rayleighSym2Coeff, goeScaleMatrix_apply]; ring
    · have hnotdiag : ¬ (s(i, j) : Sym2 (Fin d)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
      simp only [G, rayleighSym2Coeff, Sym2.lift_mk, goeScaleMatrix_apply, hij, hnotdiag,
        ↓reduceIte]
      ring

private lemma sum_rayleighSym2Coeff_sub_sq_le {d : ℕ} (hd : 1 ≤ d)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ e : Sym2 (Fin d), (rayleighSym2Coeff d u e - rayleighSym2Coeff d v e) ^ 2 ≤
      ∑ i : Fin d, ((2 / Real.sqrt (d : ℝ)) * u i - (2 / Real.sqrt (d : ℝ)) * v i) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let G : Sym2 (Fin d) → ℝ := Sym2.lift ⟨fun i j ↦
    (2 / (d : ℝ)) * (u i * u j - v i * v j) ^ 2, fun i j ↦ by ring⟩
  have hsym2 : ∑ e : Sym2 (Fin d), (rayleighSym2Coeff d u e - rayleighSym2Coeff d v e) ^ 2 =
      ∑ e : Sym2 (Fin d), (if e.IsDiag then (1 : ℝ) else 2) * G e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij
        have hdiag : (s(i, i) : Sym2 (Fin d)).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
        have hsq2 : Real.sqrt (2 / (d : ℝ)) ^ 2 = 2 / (d : ℝ) := Real.sq_sqrt (by positivity)
        simp only [rayleighSym2Coeff, Sym2.lift_mk, ↓reduceIte, hdiag, G]
        calc (Real.sqrt (2 / (d : ℝ)) * u i ^ 2 - Real.sqrt (2 / (d : ℝ)) * v i ^ 2) ^ 2
            = Real.sqrt (2 / (d : ℝ)) ^ 2 * (u i * u i - v i * v i) ^ 2 := by ring
          _ = 1 * ((2 / (d : ℝ)) * (u i * u i - v i * v i) ^ 2) := by rw [hsq2, one_mul]
      · have hnotdiag : ¬ (s(i, j) : Sym2 (Fin d)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
        have hsq1 : Real.sqrt (1 / (d : ℝ)) ^ 2 = 1 / (d : ℝ) := Real.sq_sqrt (by positivity)
        simp only [rayleighSym2Coeff, Sym2.lift_mk, hij, ↓reduceIte, hnotdiag, G]
        calc (2 * Real.sqrt (1 / (d : ℝ)) * u i * u j -
              2 * Real.sqrt (1 / (d : ℝ)) * v i * v j) ^ 2
            = 4 * Real.sqrt (1 / (d : ℝ)) ^ 2 * (u i * u j - v i * v j) ^ 2 := by ring
          _ = 2 * ((2 / (d : ℝ)) * (u i * u j - v i * v j) ^ 2) := by rw [hsq1]; ring
  have hu_sq : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by rw [← norm_toEuclideanSpace_sq]; simp [hu]
  have hv_sq : ∑ i : Fin d, v.ofLp i ^ 2 = 1 := by rw [← norm_toEuclideanSpace_sq]; simp [hv]
  have huv_in : ∑ i : Fin d, u i * v i = inner ℝ u v := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hLHS : ∑ i : Fin d, ∑ j : Fin d, (2 / (d : ℝ)) * (u i * u j - v i * v j) ^ 2 =
      (2 / (d : ℝ)) * (2 - 2 * inner ℝ u v ^ 2) := by
    simp_rw [← Finset.mul_sum]; congr 1
    have hexp (i j : Fin d) : (u i * u j - v i * v j) ^ 2 =
        u i ^ 2 * u j ^ 2 + v i ^ 2 * v j ^ 2 - 2 * ((u i * v i) * (u j * v j)) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hu_sq, hv_sq, huv_in]; ring
  have huv_norm : ‖u - v‖ ^ 2 = 2 - 2 * inner ℝ u v := by rw [norm_sub_sq_real, hu, hv]; ring
  have hRHS : ∑ i : Fin d, ((2 / Real.sqrt (d : ℝ)) * u i - (2 / Real.sqrt (d : ℝ)) * v i) ^ 2 =
      (4 / (d : ℝ)) * ‖u - v‖ ^ 2 := by
    have hsqd : (2 / Real.sqrt (d : ℝ)) ^ 2 = 4 / (d : ℝ) := by
      rw [div_pow, Real.sq_sqrt hd_pos.le]; norm_num
    have hsub_sq : ∑ i : Fin d, (u i - v i) ^ 2 = ‖u - v‖ ^ 2 := by
      simpa using (norm_toEuclideanSpace_sq (u.ofLp - v.ofLp)).symm
    calc ∑ i : Fin d, ((2 / Real.sqrt (d : ℝ)) * u i - (2 / Real.sqrt (d : ℝ)) * v i) ^ 2
        = (2 / Real.sqrt (d : ℝ)) ^ 2 * ∑ i : Fin d, (u i - v i) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (4 / (d : ℝ)) * ‖u - v‖ ^ 2 := by rw [hsqd, hsub_sq]
  rw [hsym2, (sum_prod_sym2 G).symm]
  change ∑ i : Fin d, ∑ j : Fin d, (2 / (d : ℝ)) * (u i * u j - v i * v j) ^ 2 ≤ _
  rw [hLHS, hRHS, show inner ℝ u v = 1 - ‖u - v‖ ^ 2 / 2 by linarith]
  have hpoly : (2 / (d : ℝ)) * (2 - 2 * (1 - ‖u - v‖ ^ 2 / 2) ^ 2) =
      (4 / (d : ℝ)) * ‖u - v‖ ^ 2 - (1 / (d : ℝ)) * (‖u - v‖ ^ 2) ^ 2 := by ring
  rw [hpoly]
  linarith [show (0 : ℝ) ≤ (1 / (d : ℝ)) * (‖u - v‖ ^ 2) ^ 2 by positivity]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by ext i; simp

private lemma integrable_norm_toEuclideanSpace_pi_gaussianReal (d : ℕ) :
    Integrable (fun h : Fin d → ℝ ↦ ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin d))‖)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hcont1 : Continuous (fun h : Fin d → ℝ ↦
      ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (WithLp.toLp 2 h)‖) := by
    change Continuous fun h : Fin d → ℝ ↦
      ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 h)‖
    fun_prop
  have hcont :
      Continuous (fun h : Fin d → ℝ ↦ ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin d))‖) := by
    simpa only [toEuclideanLin_one_apply] using hcont1
  refine ((memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_).integrable
    one_le_two
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i)).integrable_sq).congr
    (ae_of_all _ fun h ↦ by simp [EuclideanSpace.norm_sq_eq])

private lemma integral_finset_sup_rayleigh_le {d : ℕ} (hd : 1 ≤ d)
    (N : Finset (EuclideanSpace ℝ (Fin d))) (hN_ne : N.Nonempty) (hN_unit : ∀ u ∈ N, ‖u‖ = 1) :
    ∫ g, (N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ u.ofLp))
      ∂symmGaussianMeasure (Fin d) ≤ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let I := ↥N
  have hI_ne : Nonempty I := hN_ne.coe_sort
  let A : I → Sym2 (Fin d) → ℝ := fun u ↦ rayleighSym2Coeff d u.1
  let B : I → Fin d → ℝ := fun u i ↦ (2 / Real.sqrt (d : ℝ)) * u.1 i
  have hSF := integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B
    fun u v ↦ sum_rayleighSym2Coeff_sub_sq_le hd (hN_unit u.1 u.2) (hN_unit v.1 v.2)
  have hA_eq (u : I) (g : Sym2 (Fin d) → ℝ) : ∑ e : Sym2 (Fin d), A u e * g e =
      u.1.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ u.1.ofLp) :=
    (dotProduct_mulVec_symmGaussianMatrix_eq_sum d u.1 g).symm
  have hLHS_eq :
      (∫ g, (N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ u.ofLp))
        ∂symmGaussianMeasure (Fin d)) =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun u : I ↦ ∑ e : Sym2 (Fin d), A u e * g e)
        ∂(Measure.pi fun _ : Sym2 (Fin d) ↦ gaussianReal 0 1) := by
    rw [symmGaussianMeasure_def]; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); simp_rw [hA_eq]
    exact le_antisymm
      (Finset.sup'_le hN_ne _ fun u hu ↦ Finset.le_sup'
        (f := fun v : I ↦ v.1.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ v.1.ofLp))
        (Finset.mem_univ (⟨u, hu⟩ : I)))
      (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ Finset.le_sup'
        (f := fun v : EuclideanSpace ℝ (Fin d) ↦
          v.ofLp ⬝ᵥ (symmGaussianMatrix (goeScaleMatrix d) g *ᵥ v.ofLp)) u.2)
  set μd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hB_eq (u : I) (h : Fin d → ℝ) :
      ∑ i : Fin d, B u i * h i = (2 / Real.sqrt (d : ℝ)) * inner ℝ u.1 (WithLp.toLp 2 h) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [B, mul_comm, mul_left_comm]
  have hpt : ∀ h : Fin d → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun u : I ↦ ∑ i : Fin d, B u i * h i) ≤
        (2 / Real.sqrt (d : ℝ)) * ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin d))‖ := fun h ↦
    Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ by
      rw [hB_eq u h]
      exact mul_le_mul_of_nonneg_left
        ((real_inner_le_norm u.1 (WithLp.toLp 2 h)).trans_eq (by rw [hN_unit u.1 u.2, one_mul]))
        (by positivity)
  have hint_norm := integrable_norm_toEuclideanSpace_pi_gaussianReal d
  have hint_supB : Integrable
      (fun h : Fin d → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun u : I ↦
        ∑ i : Fin d, B u i * h i) μd := by
    have hcont : Continuous (fun h : Fin d → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun u : I ↦ ∑ i : Fin d, B u i * h i) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ ↦ by fun_prop
    obtain ⟨u₀⟩ := hI_ne
    refine (hint_norm.const_mul (2 / Real.sqrt (d : ℝ))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; refine ⟨?_, hpt h⟩
    have hlow : -((2 / Real.sqrt (d : ℝ)) * ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin d))‖) ≤
        ∑ i : Fin d, B u₀ i * h i := by
      rw [hB_eq u₀ h, ← mul_neg]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have habs := abs_real_inner_le_norm u₀.1 (WithLp.toLp 2 h)
      rw [hN_unit u₀.1 u₀.2, one_mul] at habs; exact (abs_le.mp habs).1
    exact hlow.trans (Finset.le_sup' (f := fun u : I ↦ ∑ i : Fin d, B u i * h i)
      (Finset.mem_univ u₀))
  have htrace : (((1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1).trace) = (d : ℝ) := by simp [Matrix.trace]
  have hRHS_le : (∫ h, (Finset.univ.sup' Finset.univ_nonempty fun u : I ↦
      ∑ i : Fin d, B u i * h i) ∂μd) ≤ 2 := by
    calc (∫ h, (Finset.univ.sup' Finset.univ_nonempty fun u : I ↦
          ∑ i : Fin d, B u i * h i) ∂μd)
        ≤ ∫ h, (2 / Real.sqrt (d : ℝ)) *
            ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin d))‖ ∂μd :=
          integral_mono hint_supB (hint_norm.const_mul _) hpt
      _ = (2 / Real.sqrt (d : ℝ)) * ∫ h,
            ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin d))‖ ∂μd := integral_const_mul _ _
      _ ≤ (2 / Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) := by
          gcongr
          simpa only [toEuclideanLin_one_apply, htrace] using
            integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace
              (1 : Matrix (Fin d) (Fin d) ℝ)
      _ = 2 := div_mul_cancel₀ 2 (Real.sqrt_ne_zero'.mpr hd_pos)
  exact hLHS_eq ▸ hSF.trans hRHS_le

private lemma symmMaxRayleigh_le_sup_net_add {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) {η : ℝ≥0} (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN_ne : N.Nonempty) (hN_sub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hN_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N) :
    symmMaxRayleigh M ≤ (N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) + 2 * (η : ℝ) * ‖M‖ := by
  refine (symmMaxRayleigh_le_iff hd M).mpr fun x hx ↦ ?_
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hy_norm : ‖y‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg y), norm_toEuclideanSpace_sq, hx, Real.sqrt_one]
  obtain ⟨u, huN, hyu⟩ :=
    Metric.IsCover.exists_norm_sub_le hN_cov (mem_sphere_zero_iff_norm.mpr hy_norm)
  have hu_mem : u ∈ N := Finset.mem_coe.mp huN
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub huN)
  have hMy : ‖M.toEuclideanLin y‖ ≤ ‖M‖ := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    simpa [hy_norm] using Matrix.norm_toEuclideanLin_le_spectralNorm M y
  have hMsub : ‖M.toEuclideanLin (y - u)‖ ≤ ‖M‖ * (η : ℝ) := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm M (y - u)).trans
      (mul_le_mul_of_nonneg_left hyu (Matrix.spectralNorm_nonneg M))
  have hdiff : x ⬝ᵥ (M *ᵥ x) - u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ 2 * (η : ℝ) * ‖M‖ := by
    change y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) - u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ 2 * (η : ℝ) * ‖M‖
    rw [dotProduct_mulVec_eq_inner M y y, dotProduct_mulVec_eq_inner M u u,
      show inner ℝ y (M.toEuclideanLin y) - inner ℝ u (M.toEuclideanLin u) =
        inner ℝ (y - u) (M.toEuclideanLin y) + inner ℝ u (M.toEuclideanLin (y - u)) by
        simp only [inner_sub_left, inner_sub_right, map_sub]; ring]
    have h1 : inner ℝ (y - u) (M.toEuclideanLin y) ≤ (η : ℝ) * ‖M‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul hyu hMy (norm_nonneg _) (by positivity))
    have h2 : inner ℝ u (M.toEuclideanLin (y - u)) ≤ (η : ℝ) * ‖M‖ :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul hu_norm.le hMsub (norm_nonneg _) zero_le_one).trans_eq (by ring))
    linarith
  linarith [Finset.le_sup' (f := fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) hu_mem]

/-- **Sharp expected spectral edge bound for normalized GOE matrices.** For every `1 ≤ d`,
`𝔼[symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d))] ≤ 2`. -/
theorem integral_symmMaxRayleigh_symmGaussianMatrix_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ g, symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g)
      ∂symmGaussianMeasure (Fin d) ≤ 2 := by
  let μ := symmGaussianMeasure (Fin d)
  let B := goeScaleMatrix d
  have hint_ray := integrable_symmMaxRayleigh_symmGaussianMatrix d
  have hint_norm := integrable_opNorm_symmGaussianMatrix B
  set C₀ : ℝ := ∫ g, ‖symmGaussianMatrix B g‖ ∂μ
  have hC₀_nonneg : 0 ≤ C₀ := integral_nonneg fun _ ↦ norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0 := ⟨ε / (2 * C₀ + 1), by positivity⟩
  have hη_ne : η ≠ 0 := by
    intro h; have hval : ε / (2 * C₀ + 1) = 0 := congrArg NNReal.toReal h
    have hpos : 0 < ε / (2 * C₀ + 1) := by positivity
    exact hpos.ne' hval
  obtain ⟨N, hN_sub, hN_cov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη_ne
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  obtain ⟨u₀, hu₀, _⟩ :=
    Metric.IsCover.exists_norm_sub_le hN_cov (by simp [e₀] : e₀ ∈ Metric.sphere 0 1)
  have hN_ne : N.Nonempty := ⟨u₀, Finset.mem_coe.mp hu₀⟩
  have hN_unit : ∀ u ∈ N, ‖u‖ = 1 := fun u hu ↦ mem_sphere_zero_iff_norm.mp (hN_sub hu)
  have hint_sup : Integrable (fun g : Sym2 (Fin d) → ℝ ↦
      N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix B g *ᵥ u.ofLp)) μ := by
    have hcont : Continuous (fun g : Sym2 (Fin d) → ℝ ↦
        N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix B g *ᵥ u.ofLp)) := by
      refine Continuous.finset_sup'_apply hN_ne fun u _ ↦ ?_
      have hfn : (fun g : Sym2 (Fin d) → ℝ ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix B g *ᵥ u.ofLp)) =
          fun g ↦ ∑ e : Sym2 (Fin d), rayleighSym2Coeff d u e * g e :=
        funext (dotProduct_mulVec_symmGaussianMatrix_eq_sum d u)
      rw [hfn]; fun_prop
    refine hint_norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨u₁, hu₁, hsup_eq⟩ := Finset.exists_mem_eq_sup' hN_ne
      (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix B g *ᵥ u.ofLp))
    have hunit1 : ∑ i : Fin d, u₁.ofLp i ^ 2 = 1 := by
      rw [← norm_toEuclideanSpace_sq, hN_unit u₁ hu₁, one_pow]
    have habs1 := abs_dotProduct_mulVec_self_le (symmGaussianMatrix B g) u₁.ofLp
    rw [hunit1, mul_one, Matrix.spectralNorm_eq_l2OpNorm] at habs1
    rw [hsup_eq]; exact abs_le.mp habs1
  have hint_bound : ∫ g, symmMaxRayleigh (symmGaussianMatrix B g) ∂μ ≤ 2 + 2 * (η : ℝ) * C₀ := by
    calc ∫ g, symmMaxRayleigh (symmGaussianMatrix B g) ∂μ
        ≤ ∫ g, ((N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix B g *ᵥ u.ofLp)) +
            2 * (η : ℝ) * ‖symmGaussianMatrix B g‖) ∂μ :=
          integral_mono hint_ray (hint_sup.add (hint_norm.const_mul _))
            fun g ↦ symmMaxRayleigh_le_sup_net_add hd (symmGaussianMatrix B g) N hN_ne hN_sub hN_cov
      _ = (∫ g, (N.sup' hN_ne fun u ↦ u.ofLp ⬝ᵥ (symmGaussianMatrix B g *ᵥ u.ofLp)) ∂μ) +
            2 * (η : ℝ) * C₀ := by
          rw [integral_add hint_sup (hint_norm.const_mul _)]; simp_rw [mul_assoc,
            integral_const_mul, C₀]
      _ ≤ 2 + 2 * (η : ℝ) * C₀ :=
          add_le_add_left (integral_finset_sup_rayleigh_le hd N hN_ne hN_unit) (2 * (η : ℝ) * C₀)
  have h2η : 2 * (η : ℝ) * C₀ ≤ ε := by
    have hpos : 0 < 2 * C₀ + 1 := by linarith
    calc 2 * (ε / (2 * C₀ + 1)) * C₀ = ε * ((2 * C₀) / (2 * C₀ + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith

end MaxRayleighAndGaussianComparison

/-! ### 3. Gaussian Lipschitz Concentration and Sharp Operator-Norm Tail Bounds -/

section OperatorNormTail

/-- For `1 ≤ d`, `g ↦ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g)` is
`(2 / √d)`-Lipschitz with respect to the Euclidean `ℓ₂` norm on `Sym2 (Fin d) → ℝ`. -/
theorem lipschitzWith_symmMaxRayleigh_symmGaussianMatrix {d : ℕ} (hd : 1 ≤ d) :
    LipschitzWith ⟨2 / Real.sqrt (d : ℝ), by positivity⟩
      (fun g : EuclideanSpace ℝ (Sym2 (Fin d)) ↦
        symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g.ofLp)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_eq : Real.sqrt 2 * inhomogeneousMaxEntry (goeScaleMatrix d) = 2 / Real.sqrt (d : ℝ) := by
    rw [inhomogeneousMaxEntry_goeScaleMatrix hd, ← Real.sqrt_mul zero_le_two,
      show 2 * (2 / (d : ℝ)) = 2 ^ 2 / (d : ℝ) by ring,
      Real.sqrt_div (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_; rw [Real.dist_eq, dist_eq_norm]
  calc |symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g₁.ofLp) -
          symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g₂.ofLp)|
      ≤ Matrix.spectralNorm (symmGaussianMatrix (goeScaleMatrix d) g₁.ofLp -
          symmGaussianMatrix (goeScaleMatrix d) g₂.ofLp) := abs_symmMaxRayleigh_sub_le _ _
    _ = ‖symmGaussianMatrix (goeScaleMatrix d) (g₁.ofLp - g₂.ofLp)‖ := by
        rw [← symmGaussianMatrix_sub, Matrix.spectralNorm_eq_l2OpNorm]
    _ ≤ Real.sqrt 2 * inhomogeneousMaxEntry (goeScaleMatrix d) *
          ‖(WithLp.toLp 2 (g₁.ofLp - g₂.ofLp) : EuclideanSpace ℝ (Sym2 (Fin d)))‖ :=
        opNorm_symmGaussianMatrix_le (goeScaleMatrix d) (g₁.ofLp - g₂.ofLp)
    _ = (2 / Real.sqrt (d : ℝ)) * ‖g₁ - g₂‖ := by rw [hK_eq]; rfl

/-- **Sharp upper edge tail for `symmMaxRayleigh`.** For `1 ≤ d` and `0 ≤ s`,
`(symmGaussianMeasure (Fin d)).real {g | 2 + s ≤
  symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g)} ≤ exp (-d * s² / 8)`. -/
theorem measureReal_symmMaxRayleigh_symmGaussianMatrix_ge_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure (Fin d)).real
        {g | 2 + s ≤ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g)} ≤
      Real.exp (-(d : ℝ) * s ^ 2 / 8) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let K : ℝ≥0 := ⟨2 / Real.sqrt (d : ℝ), by positivity⟩
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := fun g : Sym2 (Fin d) → ℝ ↦ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g))
    (lipschitzWith_symmMaxRayleigh_symmGaussianMatrix hd) hs
  rw [← symmGaussianMeasure_def] at htail
  have hint_le := integral_symmMaxRayleigh_symmGaussianMatrix_le hd
  have hsub : {g | 2 + s ≤ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g)} ⊆
      {g | s ≤ symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g) -
        ∫ g', symmMaxRayleigh (symmGaussianMatrix (goeScaleMatrix d) g')
          ∂symmGaussianMeasure (Fin d)} := fun g hg ↦ by
    simp only [mem_ofPred_eq] at hg ⊢; linarith
  have hexp_eq : -s ^ 2 / (2 * (K : ℝ) ^ 2) = -(d : ℝ) * s ^ 2 / 8 := by
    have hK : (K : ℝ) = 2 / Real.sqrt (d : ℝ) := rfl
    rw [hK, div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']; ring
  exact (measureReal_mono hsub).trans (htail.trans_eq (congrArg Real.exp hexp_eq))

private lemma measurePreserving_neg_symmGaussianMeasure (d : ℕ) :
    MeasurePreserving (Neg.neg : (Sym2 (Fin d) → ℝ) → (Sym2 (Fin d) → ℝ))
      (symmGaussianMeasure (Fin d)) (symmGaussianMeasure (Fin d)) := by
  have hneg1 : MeasurePreserving (Neg.neg : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg, ?_⟩
    have h := gaussianReal_neg (HasLaw.id (μ :=
      gaussianReal 0 1)); rw [neg_zero] at h; exact h.map_eq
  rw [symmGaussianMeasure_def]
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Sym2 (Fin d) ↦ gaussianReal 0 1) (fun _ : Sym2 (Fin d) ↦ gaussianReal 0 1)
    (fun _ ↦ hneg1)

/-- **Sharp spectral-norm tail under `symmGaussianMeasure (Fin d)`.** For `1 ≤ d` and `0 ≤ s`,
`(symmGaussianMeasure (Fin d)).real {g | 2 + s ≤
  Matrix.spectralNorm (symmGaussianMatrix (goeScaleMatrix d) g)} ≤ 2 * exp (-d * s² / 8)`. -/
theorem measureReal_spectralNorm_symmGaussianMatrix_ge_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure (Fin d)).real
        {g | 2 + s ≤ Matrix.spectralNorm (symmGaussianMatrix (goeScaleMatrix d) g)} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) := by
  let μ := symmGaussianMeasure (Fin d)
  let B := goeScaleMatrix d
  let S₁ : Set (Sym2 (Fin d) → ℝ) := {g | 2 + s ≤ symmMaxRayleigh (symmGaussianMatrix B g)}
  let S₂ : Set (Sym2 (Fin d) → ℝ) := {g | 2 + s ≤ symmMaxRayleigh (-symmGaussianMatrix B g)}
  have hsub : {g | 2 + s ≤ Matrix.spectralNorm (symmGaussianMatrix B g)} ⊆ S₁ ∪ S₂ := by
    intro g hg; simp only [mem_ofPred_eq, mem_union, S₁, S₂] at hg ⊢
    have hherm : (symmGaussianMatrix B g).IsHermitian :=
      Matrix.IsHermitian.ext fun i j ↦ by
        simpa only [star_trivial] using
          (isSymm_symmGaussianMatrix (isSymm_goeScaleMatrix d) g).apply i j
    rw [spectralNorm_eq_max_symmMaxRayleigh hherm] at hg; exact le_max_iff.mp hg
  have hmp := measurePreserving_neg_symmGaussianMeasure d
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_Ici.preimage ((continuous_symmMaxRayleigh d).comp
      (continuous_symmGaussianMatrix B)).measurable
  have hpre : (Neg.neg : (Sym2 (Fin d) → ℝ) → (Sym2 (Fin d) → ℝ)) ⁻¹' S₁ = S₂ := by
    ext g; simp [S₁, S₂, symmGaussianMatrix_neg]
  have hS₂_eq : μ.real S₂ = μ.real S₁ := by
    rw [← hpre, measureReal_def, hmp.measure_preimage hS₁_meas.nullMeasurableSet, ← measureReal_def]
  have htail1 := measureReal_symmMaxRayleigh_symmGaussianMatrix_ge_le hd hs
  calc μ.real {g | 2 + s ≤ Matrix.spectralNorm (symmGaussianMatrix B g)}
      ≤ μ.real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ μ.real S₁ + μ.real S₂ := measureReal_union_le S₁ S₂
    _ = 2 * μ.real S₁ := by rw [hS₂_eq]; ring
    _ ≤ 2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) := by gcongr

/-- **Sharp non-asymptotic spectral-norm tail bound for normalized GOE matrices (`≤`).** -/
theorem measureReal_goe_spectralNorm_ge_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 2 + s ≤ Matrix.spectralNorm (skCouplingMatrix (G ω))} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) := by
  have hm : MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | 2 + s ≤ Matrix.spectralNorm M} :=
    measurableSet_Ici.preimage (continuous_spectralNorm d).measurable
  have hlawJ := IsGOEMatrix.hasLaw_skCouplingMatrix hd hG
  have hlawS : HasLaw (symmGaussianMatrix (goeScaleMatrix d))
      ((symmGaussianMeasure (Fin d)).map (symmGaussianMatrix (goeScaleMatrix d)))
      (symmGaussianMeasure (Fin d)) :=
    hasLaw_map (measurable_symmGaussianMatrix (goeScaleMatrix d)).aemeasurable
  rw [hlawJ.measureReal_eq (p := fun M : Matrix (Fin d) (Fin d) ℝ ↦
        2 + s ≤ Matrix.spectralNorm M) hm,
    ← hlawS.measureReal_eq (p := fun M : Matrix (Fin d) (Fin d) ℝ ↦
        2 + s ≤ Matrix.spectralNorm M) hm]
  exact measureReal_spectralNorm_symmGaussianMatrix_ge_le hd hs

/-- **Sharp non-asymptotic spectral-norm tail bound for normalized GOE matrices (`<`).** -/
theorem measureReal_goe_spectralNorm_gt_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 2 + s < Matrix.spectralNorm (skCouplingMatrix (G ω))} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hsub : {ω | 2 + s < Matrix.spectralNorm (skCouplingMatrix (G ω))} ⊆
      {ω | 2 + s ≤ Matrix.spectralNorm (skCouplingMatrix (G ω))} :=
    fun _ (hω : 2 + s < Matrix.spectralNorm _) ↦ le_of_lt hω
  exact (measureReal_mono hsub).trans (measureReal_goe_spectralNorm_ge_le hd hG hs)

/-- **Sharp non-asymptotic `ℓ₂` operator-norm tail bound for normalized GOE matrices (`≤`).** -/
theorem measureReal_goe_l2OpNorm_ge_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 2 + s ≤ ‖skCouplingMatrix (G ω)‖} ≤ 2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) := by
  simpa only [← Matrix.spectralNorm_eq_l2OpNorm] using measureReal_goe_spectralNorm_ge_le hd hG hs

/-- **Sharp non-asymptotic `ℓ₂` operator-norm tail bound for normalized GOE matrices (`<`).** -/
theorem measureReal_goe_l2OpNorm_gt_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 2 + s < ‖skCouplingMatrix (G ω)‖} ≤ 2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) := by
  simpa only [← Matrix.spectralNorm_eq_l2OpNorm] using measureReal_goe_spectralNorm_gt_le hd hG hs

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.measureReal_goe_spectralNorm_ge_le`. -/
theorem measureReal_goeMatrixMeasure_spectralNorm_ge_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (goeMatrixMeasure d).real {G | 2 + s ≤ Matrix.spectralNorm (skCouplingMatrix G)} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) :=
  measureReal_goe_spectralNorm_ge_le hd (isGOEMatrix_id_goeMatrixMeasure d) hs

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.measureReal_goe_spectralNorm_gt_le`. -/
theorem measureReal_goeMatrixMeasure_spectralNorm_gt_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (goeMatrixMeasure d).real {G | 2 + s < Matrix.spectralNorm (skCouplingMatrix G)} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) :=
  measureReal_goe_spectralNorm_gt_le hd (isGOEMatrix_id_goeMatrixMeasure d) hs

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.measureReal_goe_l2OpNorm_ge_le`. -/
theorem measureReal_goeMatrixMeasure_l2OpNorm_ge_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (goeMatrixMeasure d).real {G | 2 + s ≤ ‖skCouplingMatrix G‖} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) :=
  measureReal_goe_l2OpNorm_ge_le hd (isGOEMatrix_id_goeMatrixMeasure d) hs

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.measureReal_goe_l2OpNorm_gt_le`. -/
theorem measureReal_goeMatrixMeasure_l2OpNorm_gt_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (goeMatrixMeasure d).real {G | 2 + s < ‖skCouplingMatrix G‖} ≤
      2 * Real.exp (-(d : ℝ) * s ^ 2 / 8) :=
  measureReal_goe_l2OpNorm_gt_le hd (isGOEMatrix_id_goeMatrixMeasure d) hs

end OperatorNormTail

/-! ### 4. Entrywise Maximum Tail Bound -/

section EntrywiseTail

private lemma hasSubgaussianMGF_of_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    HasSubgaussianMGF X v P := by
  refine (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp ?_; rw [hX.map_eq]
  exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

/-- **Single-entry sub-Gaussian tail bound for normalized GOE matrices.** -/
theorem measureReal_goe_abs_apply_ge_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (i j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |skCouplingMatrix (G ω) i j|} ≤ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let X : Ω → ℝ := fun ω ↦ skCouplingMatrix (G ω) i j
  let v : ℝ≥0 := NNReal.mk ((1 / Real.sqrt (d : ℝ)) ^ 2) (sq_nonneg _) * goeEntryVariance i j
  have hX_law : HasLaw X (gaussianReal 0 v) P := by
    have hmul := gaussianReal_const_mul (hG.hasLaw_apply i j) (1 / Real.sqrt (d : ℝ))
    rw [mul_zero] at hmul
    rw [show X = fun ω ↦ (1 / Real.sqrt (d : ℝ)) * G ω i j from
      funext fun ω ↦ skCouplingMatrix_apply (G ω) i j]
    exact hmul
  have hsub : HasSubgaussianMGF X v P := hasSubgaussianMGF_of_gaussianReal_zero hX_law
  have hv_pos : (0 : ℝ) < v := by
    have h1 : (0 : ℝ) < (1 / Real.sqrt (d : ℝ)) ^ 2 := by positivity
    have h2 : (1 : ℝ) ≤ goeEntryVariance i j := by by_cases hij : i = j <;> simp [hij]
    exact mul_pos h1 (lt_of_lt_of_le zero_lt_one h2)
  have hv_le : (v : ℝ) ≤ 2 / (d : ℝ) := by
    have hvar_le : (goeEntryVariance i j : ℝ) ≤ 2 := by by_cases hij : i = j <;> simp [hij]
    have hsq : (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
    calc (v : ℝ) = (1 / Real.sqrt (d : ℝ)) ^ 2 * (goeEntryVariance i j : ℝ) := rfl
      _ ≤ (1 / (d : ℝ)) * 2 := by rw [hsq]; exact mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = 2 / (d : ℝ) := by ring
  have hexp_le : -t ^ 2 / (2 * (v : ℝ)) ≤ -(d : ℝ) * t ^ 2 / 4 := by
    have hden : 2 * (v : ℝ) ≤ 4 / (d : ℝ) := by
      calc 2 * (v : ℝ) ≤ 2 * (2 / (d : ℝ)) := by gcongr
        _ = 4 / (d : ℝ) := by ring
    have hdiv : t ^ 2 / (4 / (d : ℝ)) ≤ t ^ 2 / (2 * (v : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden
    rw [show -t ^ 2 / (2 * (v : ℝ)) = -(t ^ 2 / (2 * (v : ℝ))) by ring,
      show -(d : ℝ) * t ^ 2 / 4 = -(t ^ 2 / (4 / (d : ℝ))) by field_simp [hd_pos.ne']]
    exact neg_le_neg hdiv
  have hset : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := fun ω hω ↦ by
    rw [mem_ofPred_eq, le_abs'] at hω
    exact hω.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  calc P.real {ω | t ≤ |X ω|}
      ≤ P.real {ω | t ≤ X ω} + P.real {ω | t ≤ (-X) ω} :=
        (measureReal_mono hset).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hsub.measure_ge_le ht) (hsub.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by ring
    _ ≤ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) := by gcongr

/-- **Entrywise maximum tail bound for normalized GOE matrices (`≤`).** -/
theorem measureReal_goe_exists_abs_apply_ge_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ i j : Fin d, t ≤ |skCouplingMatrix (G ω) i j|} ≤
      2 * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) := by
  have hunion : {ω | ∃ i j : Fin d, t ≤ |skCouplingMatrix (G ω) i j|} =
      ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
        {ω | t ≤ |skCouplingMatrix (G ω) p.1 p.2|} := by ext ω; simp
  rw [hunion]
  calc P.real (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
        {ω | t ≤ |skCouplingMatrix (G ω) p.1 p.2|})
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
          P.real {ω | t ≤ |skCouplingMatrix (G ω) p.1 p.2|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin d)),
          2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) :=
        Finset.sum_le_sum fun p _ ↦ measureReal_goe_abs_apply_ge_le hd hG p.1 p.2 ht
    _ = 2 * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) := by simp [sq]; ring

/-- **Entrywise maximum tail bound for normalized GOE matrices (`<`).** -/
theorem measureReal_goe_exists_abs_apply_gt_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ i j : Fin d, t < |skCouplingMatrix (G ω) i j|} ≤
      2 * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  exact (measureReal_mono (by rintro ω ⟨i, j, hij⟩; exact ⟨i, j, le_of_lt hij⟩)).trans
    (measureReal_goe_exists_abs_apply_ge_le hd hG ht)

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.measureReal_goe_exists_abs_apply_ge_le`. -/
theorem measureReal_goeMatrixMeasure_exists_abs_apply_ge_le {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) :
    (goeMatrixMeasure d).real {G | ∃ i j : Fin d, t ≤ |skCouplingMatrix G i j|} ≤
      2 * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) :=
  measureReal_goe_exists_abs_apply_ge_le hd (isGOEMatrix_id_goeMatrixMeasure d) ht

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.measureReal_goe_exists_abs_apply_gt_le`. -/
theorem measureReal_goeMatrixMeasure_exists_abs_apply_gt_le {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) :
    (goeMatrixMeasure d).real {G | ∃ i j : Fin d, t < |skCouplingMatrix G i j|} ≤
      2 * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) * t ^ 2 / 4) :=
  measureReal_goe_exists_abs_apply_gt_le hd (isGOEMatrix_id_goeMatrixMeasure d) ht

end EntrywiseTail

/-! ### 5. Combined High-Probability Bound and Low-Dimensional Witnesses -/

section HighProbabilityAndWitnesses

private lemma measurableSet_exists_abs_apply_gt (d : ℕ) (t : ℝ) :
    MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | ∃ i j : Fin d, t < |skCouplingMatrix M i j|} := by
  have heq : {M : Matrix (Fin d) (Fin d) ℝ | ∃ i j : Fin d, t < |skCouplingMatrix M i j|} =
      ⋃ i : Fin d, ⋃ j : Fin d, {M : Matrix (Fin d) (Fin d) ℝ | t < |skCouplingMatrix M i j|} := by
    ext M; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    measurableSet_Ioi.preimage (continuous_abs.comp (((continuous_apply j).comp
      (continuous_apply i)).comp continuous_skCouplingMatrix)).measurable

private lemma measurableSet_spectralNorm_skCouplingMatrix_gt (d : ℕ) (t : ℝ) :
    MeasurableSet
      {M : Matrix (Fin d) (Fin d) ℝ | t < Matrix.spectralNorm (skCouplingMatrix M)} :=
  measurableSet_Ioi.preimage
    ((continuous_spectralNorm d).comp continuous_skCouplingMatrix).measurable

private lemma tail_entrywise_log_bound {d : ℕ} (hd : 1 ≤ d) {δ t₁ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht₁ : t₁ = 8 * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) :
    2 * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) * t₁ ^ 2 / 4) ≤ δ / 2 := by
  subst ht₁
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd_one
  have hlog : 0 < Real.log ((d : ℝ) / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hsq : (8 * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ^ 2 =
      64 * (Real.log ((d : ℝ) / δ) / (d : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hpow : -(d : ℝ) * (8 * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ^ 2 / 4 =
      ((16 : ℕ) : ℝ) * (-Real.log ((d : ℝ) / δ)) := by
    rw [hsq]; field_simp [hd_pos.ne']; ring
  rw [hpow, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hd14 : (1 : ℝ) ≤ (d : ℝ) ^ 14 := one_le_pow₀ hd_one
  have hδ14 : δ ^ 14 ≤ (1 / 2 : ℝ) ^ 14 := pow_le_pow_left₀ hδ0.le hδ1.le 14
  have hdiv : δ ^ 14 / (d : ℝ) ^ 14 ≤ (1 / 2 : ℝ) ^ 14 := by
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_right (pow_nonneg hδ0.le 14) (inv_le_one_of_one_le₀ hd14)).trans hδ14
  have hnum : (2 : ℝ) * (1 / 2 : ℝ) ^ 14 ≤ 1 / 2 := by norm_num
  calc 2 * (d : ℝ) ^ 2 * (δ / (d : ℝ)) ^ 16
      = 2 * (δ ^ 14 / (d : ℝ) ^ 14) * δ * δ := by field_simp [hd_pos.ne']
    _ ≤ 2 * (1 / 2 : ℝ) ^ 14 * 1 * δ := by gcongr; linarith
    _ ≤ (1 / 2) * 1 * δ := by gcongr
    _ = δ / 2 := by ring

private lemma tail_opNorm_log_bound {d : ℕ} (hd : 1 ≤ d) {δ t₂ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht₂ : t₂ = 8 * Real.sqrt (Real.log (1 / δ) / (d : ℝ))) :
    2 * Real.exp (-(d : ℝ) * t₂ ^ 2 / 8) ≤ δ / 2 := by
  subst ht₂
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hsq : (8 * Real.sqrt (Real.log (1 / δ) / (d : ℝ))) ^ 2 =
      64 * (Real.log (1 / δ) / (d : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hpow : -(d : ℝ) * (8 * Real.sqrt (Real.log (1 / δ) / (d : ℝ))) ^ 2 / 8 =
      ((8 : ℕ) : ℝ) * (-Real.log (1 / δ)) := by
    rw [hsq]; field_simp [hd_pos.ne']; ring
  rw [hpow, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hδ7 : δ ^ 7 ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_left₀ hδ0.le hδ1.le 7
  have hnum : (2 : ℝ) * (1 / 2 : ℝ) ^ 7 ≤ 1 / 2 := by norm_num
  calc 2 * δ ^ 8 = (2 * δ ^ 7) * δ := by ring
    _ ≤ (2 * (1 / 2 : ℝ) ^ 7) * δ := by gcongr
    _ ≤ (1 / 2) * δ := by gcongr
    _ = δ / 2 := by ring

private lemma probReal_compl_union_ge_of_tails {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    (f : Ω → ι → ι → ℝ) (g : Ω → ℝ) (t₁ t₂ δ : ℝ)
    (hf : NullMeasurableSet {ω | ∃ i j, t₁ < |f ω i j|} P)
    (hg : NullMeasurableSet {ω | 2 + t₂ < g ω} P)
    (h1 : P.real {ω | ∃ i j, t₁ < |f ω i j|} ≤ δ / 2)
    (h2 : P.real {ω | 2 + t₂ < g ω} ≤ δ / 2) :
    1 - δ ≤ P.real {ω | (∀ i j, |f ω i j| ≤ t₁) ∧ g ω ≤ 2 + t₂} := by
  have hcompl : ({ω | ∃ i j, t₁ < |f ω i j|} ∪ {ω | 2 + t₂ < g ω})ᶜ =
      {ω | (∀ i j, |f ω i j| ≤ t₁) ∧ g ω ≤ 2 + t₂} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt]
  have hunion : P.real ({ω | ∃ i j, t₁ < |f ω i j|} ∪ {ω | 2 + t₂ < g ω}) ≤ δ :=
    (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves δ))
  rw [← hcompl, probReal_compl_eq_one_sub₀ (μ := P) (hf.union hg)]
  exact sub_le_sub_left hunion 1

/-- **Explicit-constant combined entrywise and sharp operator-norm high-probability bound for
normalized GOE matrices.** -/
theorem goe_entrywise_and_spectralNorm_high_prob {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - δ ≤ P.real {ω |
      (∀ i j : Fin d, |skCouplingMatrix (G ω) i j| ≤
        8 * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ∧
      Matrix.spectralNorm (skCouplingMatrix (G ω)) ≤
        2 + 8 * Real.sqrt (Real.log (1 / δ) / (d : ℝ))} := by
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let t₁ : ℝ := 8 * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))
  let t₂ : ℝ := 8 * Real.sqrt (Real.log (1 / δ) / (d : ℝ))
  exact probReal_compl_union_ge_of_tails
    (fun ω i j ↦ skCouplingMatrix (G ω) i j)
    (fun ω ↦ Matrix.spectralNorm (skCouplingMatrix (G ω))) t₁ t₂ δ
    (hG.aemeasurable.nullMeasurableSet_preimage (measurableSet_exists_abs_apply_gt d t₁))
    (hG.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_spectralNorm_skCouplingMatrix_gt d (2 + t₂)))
    ((measureReal_goe_exists_abs_apply_gt_le hd hG (by positivity : 0 ≤ t₁)).trans
      (tail_entrywise_log_bound hd hδ0 hδ1 rfl))
    ((measureReal_goe_spectralNorm_gt_le hd hG (by positivity : 0 ≤ t₂)).trans
      (tail_opNorm_log_bound hd hδ0 hδ1 rfl))

/-- **Combined entrywise maximum and sharp spectral-norm high-probability bound for normalized GOE
matrices.** -/
theorem exists_const_goe_entrywise_and_opNorm_high_prob :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω},
        IsGOEMatrix G P → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
          1 - δ ≤ P.real {ω |
            (∀ i j : Fin d, |skCouplingMatrix (G ω) i j| ≤
              C * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ∧
            Matrix.spectralNorm (skCouplingMatrix (G ω)) ≤
              2 + C * Real.sqrt (Real.log (1 / δ) / (d : ℝ))} :=
  ⟨8, by norm_num, fun _ hd _ _ _ _ hG _ hδ0 hδ1 ↦
    goe_entrywise_and_spectralNorm_high_prob hd hG hδ0 hδ1⟩

/-- Combined entrywise maximum and sharp `ℓ₂` operator-norm high-probability bound for normalized
GOE matrices (`‖skCouplingMatrix (G ω)‖`). -/
theorem exists_const_goe_entrywise_and_l2OpNorm_high_prob :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω},
        IsGOEMatrix G P → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
          1 - δ ≤ P.real {ω |
            (∀ i j : Fin d, |skCouplingMatrix (G ω) i j| ≤
              C * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ∧
            ‖skCouplingMatrix (G ω)‖ ≤
              2 + C * Real.sqrt (Real.log (1 / δ) / (d : ℝ))} := by
  simp only [← Matrix.spectralNorm_eq_l2OpNorm]
  exact exists_const_goe_entrywise_and_opNorm_high_prob

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.exists_const_goe_entrywise_and_opNorm_high_prob`. -/
theorem exists_const_goeMatrixMeasure_entrywise_and_opNorm_high_prob :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      1 - δ ≤ (goeMatrixMeasure d).real {G |
        (∀ i j : Fin d, |skCouplingMatrix G i j| ≤
          C * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ∧
        Matrix.spectralNorm (skCouplingMatrix G) ≤
          2 + C * Real.sqrt (Real.log (1 / δ) / (d : ℝ))} :=
  ⟨8, by norm_num, fun d hd _ hδ0 hδ1 ↦
    goe_entrywise_and_spectralNorm_high_prob hd (isGOEMatrix_id_goeMatrixMeasure d) hδ0 hδ1⟩

/-- Canonical-measure specialization (`goeMatrixMeasure d`) of
`ProbabilityTheory.exists_const_goe_entrywise_and_l2OpNorm_high_prob`. -/
theorem exists_const_goeMatrixMeasure_entrywise_and_l2OpNorm_high_prob :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      1 - δ ≤ (goeMatrixMeasure d).real {G |
        (∀ i j : Fin d, |skCouplingMatrix G i j| ≤
          C * Real.sqrt (Real.log ((d : ℝ) / δ) / (d : ℝ))) ∧
        ‖skCouplingMatrix G‖ ≤
          2 + C * Real.sqrt (Real.log (1 / δ) / (d : ℝ))} := by
  simp only [← Matrix.spectralNorm_eq_l2OpNorm]
  exact exists_const_goeMatrixMeasure_entrywise_and_opNorm_high_prob

/-- **One-dimensional (`d = 1`) non-vacuity witness** for `goeMatrixMeasure 1`,
`goeScaleMatrix 1`, `symmMaxRayleigh`, `Matrix.spectralNorm`, and the sharp edge tail bound. -/
theorem exists_fin_one_goe_tail_witness :
    IsGOEMatrix id (goeMatrixMeasure 1) ∧
      inhomogeneousMaxEntry (goeScaleMatrix 1) = Real.sqrt 2 ∧
      (∫ G : Matrix (Fin 1) (Fin 1) ℝ,
        symmMaxRayleigh (skCouplingMatrix G) ∂goeMatrixMeasure 1) = 0 ∧
      (∫ G : Matrix (Fin 1) (Fin 1) ℝ,
        Matrix.spectralNorm (skCouplingMatrix G) ∂goeMatrixMeasure 1) =
        2 / Real.sqrt Real.pi ∧
      0 < (goeMatrixMeasure 1).real {G | 2 < Matrix.spectralNorm (skCouplingMatrix G)} ∧
      (goeMatrixMeasure 1).real {G | 2 + 1 < Matrix.spectralNorm (skCouplingMatrix G)} ≤
        2 * Real.exp (-(1 / 8 : ℝ)) := by
  have hgoe := isGOEMatrix_id_goeMatrixMeasure 1
  have hscale : inhomogeneousMaxEntry (goeScaleMatrix 1) = Real.sqrt 2 := by
    simpa using inhomogeneousMaxEntry_goeScaleMatrix (d := 1) le_rfl
  have hray (G : Matrix (Fin 1) (Fin 1) ℝ) : symmMaxRayleigh (skCouplingMatrix G) = G 0 0 := by
    refine le_antisymm ((symmMaxRayleigh_le_iff le_rfl (skCouplingMatrix G)).mpr fun x hx ↦ ?_) ?_
    · have hx0 : x 0 ^ 2 = 1 := by simpa using hx
      have hdot : x ⬝ᵥ (skCouplingMatrix G *ᵥ x) = G 0 0 * x 0 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, skCouplingMatrix_apply]; ring
      rw [hdot, hx0, mul_one]
    · have hunit : ∑ i : Fin 1, (1 : Fin 1 → ℝ) i ^ 2 = 1 := by simp
      simpa [dotProduct, Matrix.mulVec, skCouplingMatrix_apply] using
        dotProduct_mulVec_le_symmMaxRayleigh (skCouplingMatrix G) hunit
  have hint_ray :
      (∫ G : Matrix (Fin 1) (Fin 1) ℝ,
        symmMaxRayleigh (skCouplingMatrix G) ∂goeMatrixMeasure 1) = 0 := by
    simp_rw [hray]; simpa using hgoe.integral_apply 0 0
  have hspec (G : Matrix (Fin 1) (Fin 1) ℝ) :
      Matrix.spectralNorm (skCouplingMatrix G) = |G 0 0| := by
    have hdiag : skCouplingMatrix G = Matrix.diagonal (fun _ : Fin 1 ↦ G 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp [skCouplingMatrix_apply]
    rw [Matrix.spectralNorm_eq_l2OpNorm, hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ ↦ by simp) ?_
    have hle := norm_le_pi_norm (fun _ : Fin 1 ↦ G 0 0) 0; rwa [Real.norm_eq_abs] at hle
  have hlaw00 : HasLaw (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
      (gaussianReal 0 2) (goeMatrixMeasure 1) := by simpa using hgoe.hasLaw_diag 0
  have hint_spec :
      (∫ G : Matrix (Fin 1) (Fin 1) ℝ,
        Matrix.spectralNorm (skCouplingMatrix G) ∂goeMatrixMeasure 1) = 2 / Real.sqrt Real.pi := by
    simp_rw [hspec]
    rw [← integral_map hlaw00.aemeasurable continuous_abs.aestronglyMeasurable,
      hlaw00.map_eq, integral_abs_gaussianReal 2]
    norm_num [Real.sqrt_div]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hpos_tail :
      0 < (goeMatrixMeasure 1).real {G | 2 < Matrix.spectralNorm (skCouplingMatrix G)} := by
    have hint_on : IntegrableOn (gaussianPDFReal 0 2) (Set.Icc (3 : ℝ) 4) :=
      (integrable_gaussianPDFReal 0 2).integrableOn
    have hpos_int : 0 < ∫ x in Set.Icc (3 : ℝ) 4, gaussianPDFReal 0 2 x := by
      have hmin : ∀ x ∈ Set.Icc (3 : ℝ) 4, gaussianPDFReal 0 2 4 ≤ gaussianPDFReal 0 2 x :=
        fun x hx ↦ by
          simp only [gaussianPDFReal_def, NNReal.coe_ofNat, sub_zero]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
            (by positivity)
      have hconst : ∫ _x in Set.Icc (3 : ℝ) 4, gaussianPDFReal 0 2 4 = gaussianPDFReal 0 2 4 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (3 : ℝ) ≤ 4),
          show (4 : ℝ) - 3 = 1 by ring, one_smul]
      calc (0 : ℝ) < gaussianPDFReal 0 2 4 := gaussianPDFReal_pos 0 2 4 (by norm_num)
        _ = ∫ _x in Set.Icc (3 : ℝ) 4, gaussianPDFReal 0 2 4 := hconst.symm
        _ ≤ ∫ x in Set.Icc (3 : ℝ) 4, gaussianPDFReal 0 2 x :=
              setIntegral_mono_on (integrableOn_const (by simp)) hint_on measurableSet_Icc hmin
    have hgauss_pos : 0 < (gaussianReal 0 2).real (Set.Icc (3 : ℝ) 4) := by
      rw [measureReal_def, gaussianReal_of_var_ne_zero 0 (by norm_num),
        withDensity_apply _ measurableSet_Icc]
      simp_rw [gaussianPDF_def]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 2 x), ENNReal.toReal_ofReal hpos_int.le]
      exact hpos_int
    have hmap_eq : (goeMatrixMeasure 1).real {G | 2 < Matrix.spectralNorm (skCouplingMatrix G)} =
        (gaussianReal 0 2).real {x : ℝ | 2 < |x|} := by
      simp_rw [hspec]
      exact hlaw00.measureReal_eq (p := fun x : ℝ ↦ 2 < |x|)
        (measurableSet_Ioi.preimage continuous_abs.measurable)
    rw [hmap_eq]
    exact lt_of_lt_of_le hgauss_pos (measureReal_mono fun x hx ↦ by
      rw [mem_ofPred_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
  have htail1 :
      (goeMatrixMeasure 1).real {G | 2 + 1 < Matrix.spectralNorm (skCouplingMatrix G)} ≤
        2 * Real.exp (-(1 / 8 : ℝ)) := by
    refine (measureReal_goeMatrixMeasure_spectralNorm_gt_le (d := 1) le_rfl (s := 1)
      zero_le_one).trans_eq ?_
    norm_num
  exact ⟨hgoe, hscale, hint_ray, hint_spec, hpos_tail, htail1⟩

/-- **Two-dimensional (`d = 2`) non-vacuity witness** for `goeMatrixMeasure 2`,
`goeScaleMatrix 2`, `symmMaxRayleigh`, `Matrix.spectralNorm`, and the combined high-probability
bound. -/
theorem exists_fin_two_goe_tail_witness :
    IsGOEMatrix id (goeMatrixMeasure 2) ∧
      inhomogeneousMaxEntry (goeScaleMatrix 2) = 1 ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        A.IsHermitian ∧ symmMaxRayleigh A = Real.sqrt 2 ∧
          Matrix.spectralNorm A = Real.sqrt 2) ∧
      (goeMatrixMeasure 2).real {G | ∃ i j : Fin 2, 1 < |skCouplingMatrix G i j|} ≤
        8 * Real.exp (-(1 / 2 : ℝ)) ∧
      (goeMatrixMeasure 2).real {G |
        (∀ i j : Fin 2, |skCouplingMatrix G i j| ≤ 8 * Real.sqrt (Real.log 8 / 2)) ∧
        Matrix.spectralNorm (skCouplingMatrix G) ≤ 2 + 8 * Real.sqrt (Real.log 4 / 2)} ≥ 3 / 4 := by
  have hgoe := isGOEMatrix_id_goeMatrixMeasure 2
  have hscale : inhomogeneousMaxEntry (goeScaleMatrix 2) = 1 := by
    simpa using inhomogeneousMaxEntry_goeScaleMatrix (d := 2) (by decide)
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  have hA_herm : A.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_spec : Matrix.spectralNorm A = Real.sqrt 2 := by
    have hAA : Aᵀ * A = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply] <;> norm_num
    have hsq : Matrix.spectralNorm A ^ 2 = 2 := by
      rw [← Matrix.spectralNorm_transpose_mul_self A, hAA, Matrix.spectralNorm_smul,
        Matrix.spectralNorm_eq_l2OpNorm]
      have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
        refine le_antisymm Matrix.l2_opNorm_one_le ?_
        have hle := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        rwa [Matrix.one_apply_eq, norm_one] at hle
      rw [h1]; norm_num
    rw [← Real.sqrt_sq (Matrix.spectralNorm_nonneg A), hsq]
  have hA_ray : symmMaxRayleigh A = Real.sqrt 2 := by
    refine le_antisymm ((symmMaxRayleigh_le_spectralNorm A).trans_eq hA_spec) ?_
    let r : ℝ := Real.sqrt (4 + 2 * Real.sqrt 2)
    have hr_pos : 0 < r := by positivity
    let x : Fin 2 → ℝ := ![(1 + Real.sqrt 2) / r, 1 / r]
    have hr_sq : r ^ 2 = 4 + 2 * Real.sqrt 2 := Real.sq_sqrt (by positivity)
    have hx_unit : ∑ i : Fin 2, x i ^ 2 = 1 := by
      have hnum : (1 + Real.sqrt 2) ^ 2 + 1 ^ 2 = 4 + 2 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt zero_le_two]
      calc ∑ i : Fin 2, x i ^ 2 = ((1 + Real.sqrt 2) ^ 2 + 1 ^ 2) / r ^ 2 := by
            simp [x, Fin.sum_univ_two]; ring
        _ = 1 := by rw [hnum, hr_sq, div_self (by positivity)]
    have hquad : x ⬝ᵥ (A *ᵥ x) = Real.sqrt 2 := by
      have hnum : (1 + Real.sqrt 2) ^ 2 + 2 * (1 + Real.sqrt 2) - 1 =
          Real.sqrt 2 * (4 + 2 * Real.sqrt 2) := by
        nlinarith [Real.sq_sqrt zero_le_two]
      have hdot : x ⬝ᵥ (A *ᵥ x) =
          ((1 + Real.sqrt 2) ^ 2 + 2 * (1 + Real.sqrt 2) - 1) / r ^ 2 := by
        simp [x, A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hdot, hnum, hr_sq, mul_div_cancel_right₀ _ (by positivity)]
    exact hquad ▸ dotProduct_mulVec_le_symmMaxRayleigh A hx_unit
  have hentry :
      (goeMatrixMeasure 2).real {G | ∃ i j : Fin 2, 1 < |skCouplingMatrix G i j|} ≤
        8 * Real.exp (-(1 / 2 : ℝ)) := by
    refine (measureReal_goeMatrixMeasure_exists_abs_apply_gt_le (d := 2) (by decide)
      (t := 1) zero_le_one).trans_eq ?_
    norm_num
  have hhp := goe_entrywise_and_spectralNorm_high_prob (d := 2) (by decide) hgoe
    (δ := 1 / 4) (by norm_num) (by norm_num)
  have hnum1 : ((2 : ℕ) : ℝ) / (1 / 4 : ℝ) = 8 := by norm_num
  have hnum2 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
  have hnum3 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hnum1, hnum2, hnum3] at hhp
  exact ⟨hgoe, hscale, ⟨A, hA_herm, hA_ray, hA_spec⟩, hentry, hhp⟩

end HighProbabilityAndWitnesses

end ProbabilityTheory

end
