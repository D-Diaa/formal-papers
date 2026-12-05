module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.BallTransitivityAnisotropy
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.CyclotomicDivisionStructure
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.CyclotomicPlaceFive
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.NeatGoodReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Kottwitz–Harris–Taylor Unitary PEL Shimura Data, Reflex Dichotomy, and Good Reduction

Hodge cocharacters, Galois signature stabilizers and the reflex-field dichotomy, split-prime general
unitary group decompositions, good-reduction neat level subgroups, Morita Barsotti–Tate reduction,
and concrete cyclotomic division-algebra (`n = 3, d = 2`) and quartic (`n = 2, d = 1` vs
`n = 3, d = 1`) witnesses, proved under standard Lean axioms.

## Main declarations

* `UnitaryPELShimura.pelHodgeCochar`, `UnitaryPELShimura.signatureAutStabilizer`,
  `UnitaryPELShimura.fullSignature`, `UnitaryPELShimura.IsKhtPelStructure.reflexField_dichotomy`.
* `UnitaryPELShimura.AlgSwapProd`, `UnitaryPELShimura.pelSplitGeneralGroup`,
  `UnitaryPELShimura.pelSplitGeneralGroupEquiv`,
  `UnitaryPELShimura.pelSplitGeneralWithDistinguishedMatrixEquiv`.
* `UnitaryPELShimura.IsSplitPrimeGoodReduction`, `UnitaryPELShimura.IsBarsottiTateSignature`,
  `UnitaryPELShimura.moritaRowFactor_barsottiTate_reduction`.
* `UnitaryPELShimura.splitPrimeGoodReductionWitness`,
  `UnitaryPELShimura.cyclotomicEightKhtDatumWitness`,
  `UnitaryPELShimura.cyclotomicFourReflexAndStabilizerWitness`.
-/

public section

open Complex NumberField NumberField.IsCMField PaperLib.SeveralComplexVariables
open scoped Matrix TensorProduct
namespace UnitaryPELShimura
universe u v w

/-! ### 1. Exact Hodge Cocharacter `μ_h` and Galois Stabilizer Theorem for `E(G, X)` -/
private noncomputable def pelHodgeEnd {V : Type w} [AddCommGroup V] [Module ℚ V]
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (c : ℂ) : Module.End ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :=
  ((c + 1) / 2 : ℂ) • LinearMap.id + (((1 - c) * Complex.I) / 2 : ℂ) • pelComplexJ J

private lemma pelComplexJ_comp_pelComplexJ {V : Type w} [AddCommGroup V] [Module ℚ V]
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} (hJsq : J ∘ₗ J = -LinearMap.id) :
    pelComplexJ J ∘ₗ pelComplexJ J = -LinearMap.id := by
  rw [pelComplexJ_def, ← LinearMap.baseChange_comp, hJsq]; exact LinearMap.ext fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma pelHodgeEnd_comp {V : Type w} [AddCommGroup V] [Module ℚ V]
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} (hJsq : J ∘ₗ J = -LinearMap.id) (c₁ c₂ : ℂ) :
    pelHodgeEnd J c₁ ∘ₗ pelHodgeEnd J c₂ = pelHodgeEnd J (c₁ * c₂) := LinearMap.ext fun w ↦ by
  have hJJ : pelComplexJ J (pelComplexJ J w) = -w :=
    LinearMap.congr_fun (pelComplexJ_comp_pelComplexJ hJsq) w
  change pelHodgeEnd J c₁ (pelHodgeEnd J c₂ w) = pelHodgeEnd J (c₁ * c₂) w
  dsimp only [pelHodgeEnd, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [map_add, map_smul, map_smul, hJJ,
    ← show ((c₁ + 1) / 2) * ((c₂ + 1) / 2) - (((1 - c₁) * Complex.I) / 2) *
      (((1 - c₂) * Complex.I) / 2) = (c₁ * c₂ + 1) / 2 by
        linear_combination -((1 - c₁) * (1 - c₂) / 4) * Complex.I_sq,
    ← show ((c₁ + 1) / 2) * (((1 - c₂) * Complex.I) / 2) +
      (((1 - c₁) * Complex.I) / 2) * ((c₂ + 1) / 2) = ((1 - c₁ * c₂) * Complex.I) / 2 by ring]
  module

section PelHodgeAPI
variable (F : Type u) (B : Type v) {V : Type w} [Field F] [NumberField F] [IsCMField F]
  [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B]
  [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B] [AddCommGroup V]
  [Module B V] [Module ℚ V] [IsScalarTower ℚ B V] (ψ : LinearMap.BilinForm ℚ V)
  (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) [hJ : IsPelComplexStruct F B ψ J]

/-- Hodge cocharacter `μ_h : ℂˣ →* GL_ℂ(ℂ ⊗_ℝ V_ℝ)` acting by `z` on `V^{1,0}` and trivially on
`V^{0,1}`. -/
noncomputable def pelHodgeCochar :
    ℂˣ →* ((ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) ≃ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) where
  toFun z :=
    let h1 : pelHodgeEnd J 1 = LinearMap.id := LinearMap.ext fun _ ↦ by simp [pelHodgeEnd]
    { toLinearMap := pelHodgeEnd J (z : ℂ), invFun := pelHodgeEnd J ((z⁻¹ : ℂˣ) : ℂ),
      left_inv := fun w ↦ by
        simpa [h1] using LinearMap.congr_fun (pelHodgeEnd_comp hJ.sq ((z⁻¹ : ℂˣ) : ℂ) (z : ℂ)) w,
      right_inv := fun w ↦ by
        simpa [h1] using LinearMap.congr_fun (pelHodgeEnd_comp hJ.sq (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ)) w }
  map_one' := LinearEquiv.ext fun _ ↦ by simp [pelHodgeEnd]
  map_mul' z₁ z₂ := LinearEquiv.ext fun w ↦
    (LinearMap.congr_fun (pelHodgeEnd_comp hJ.sq (z₁ : ℂ) (z₂ : ℂ)) w).symm

/-- Definitional expansion of `pelHodgeCochar`. -/
theorem pelHodgeCochar_def (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    pelHodgeCochar F B ψ J z w = (((z : ℂ) + 1) / 2 : ℂ) • w +
      (((1 - (z : ℂ)) * Complex.I) / 2 : ℂ) • pelComplexJ J w := by rw [pelHodgeCochar]; rfl

/-- Evaluation formula for `pelHodgeCochar`. -/
theorem pelHodgeCochar_apply (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    pelHodgeCochar F B ψ J z w = (((z : ℂ) + 1) / 2 : ℂ) • w +
      (((1 - (z : ℂ)) * Complex.I) / 2 : ℂ) • pelComplexJ J w := by rw [pelHodgeCochar]; rfl

/-- On the `(1, 0)` eigenspace, `pelHodgeCochar` acts by scalar multiplication by `z`. -/
@[simp, grind =] theorem pelHodgeCochar_apply_of_mem_eigenspace_I (z : ℂˣ)
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)} (hw : w ∈ Module.End.eigenspace (pelComplexJ J) Complex.I) :
    pelHodgeCochar F B ψ J z w = (z : ℂ) • w := by
  rw [pelHodgeCochar_apply, Module.End.mem_eigenspace_iff.mp hw, smul_smul, ← add_smul,
    show (((z : ℂ) + 1) / 2) + (((1 - (z : ℂ)) * Complex.I) / 2) * Complex.I = (z : ℂ) from by
      linear_combination ((1 - (z : ℂ)) / 2) * Complex.I_sq]

/-- On the `(0, 1)` eigenspace, `pelHodgeCochar` acts trivially. -/
@[simp, grind =] theorem pelHodgeCochar_apply_of_mem_eigenspace_neg_I (z : ℂˣ)
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)} (hw : w ∈ Module.End.eigenspace (pelComplexJ J) (-Complex.I)) :
    pelHodgeCochar F B ψ J z w = w := by
  rw [pelHodgeCochar_apply, Module.End.mem_eigenspace_iff.mp hw, smul_smul, ← add_smul,
    show (((z : ℂ) + 1) / 2) + (((1 - (z : ℂ)) * Complex.I) / 2) * (-Complex.I) = 1 from by
      linear_combination -((1 - (z : ℂ)) / 2) * Complex.I_sq, one_smul]

/-- Commutation of `pelHodgeCochar` with left multiplication by `b ∈ B`. -/
theorem pelHodgeCochar_comm_pelLeftMulComplex (z : ℂˣ) (b : B) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    pelHodgeCochar F B ψ J z (pelLeftMulComplex B V b w) =
      pelLeftMulComplex B V b (pelHodgeCochar F B ψ J z w) := by
  have hcommJ : pelComplexJ J (pelLeftMulComplex B V b w) =
      pelLeftMulComplex B V b (pelComplexJ J w) := by
    induction w using TensorProduct.inductionOn with
    | tmul c x => rw [pelLeftMulComplex_tmul, pelComplexJ_tmul, pelComplexJ_tmul,
        pelLeftMulComplex_tmul]; exact congrArg (c ⊗ₜ[ℝ] ·) (LinearMap.congr_fun (hJ.comm b) x)
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  simp only [pelHodgeCochar_apply, map_add, map_smul, hcommJ]

/-- Similitude identity for `pelHodgeCochar` with multiplier `z`. -/
theorem pelHodgeCochar_similitude (z : ℂˣ) (x y : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    ((ψ.baseChange ℝ).baseChange ℂ) (pelHodgeCochar F B ψ J z x) (pelHodgeCochar F B ψ J z y) =
      (z : ℂ) * ((ψ.baseChange ℝ).baseChange ℂ) x y := by
  let ψC := (ψ.baseChange ℝ).baseChange ℂ
  have hiso (u v : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) : ψC (pelComplexJ J u) (pelComplexJ J v) = ψC u v := by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => induction v using TensorProduct.inductionOn with
      | tmul _ _ => simp only [ψC, pelComplexJ_tmul, LinearMap.BilinForm.baseChange_tmul]
                    rw [hJ.isometry]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  have hskew (u v) : ψC (pelComplexJ J u) v = -ψC u (pelComplexJ J v) := by
    have hJJ : pelComplexJ J (pelComplexJ J v) = -v :=
      LinearMap.congr_fun (pelComplexJ_comp_pelComplexJ hJ.sq) v
    have h := hiso u (pelComplexJ J v); rw [hJJ, map_neg] at h; exact neg_eq_iff_eq_neg.mp h
  change ψC _ _ = (z : ℂ) * ψC x y; simp only [pelHodgeCochar_apply]
  conv_rhs => rw [← show (((z : ℂ) + 1) / 2) ^ 2 + (((1 - (z : ℂ)) * Complex.I) / 2) ^ 2 =
    (z : ℂ) by linear_combination ((1 - (z : ℂ)) ^ 2 / 4) * Complex.I_sq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hiso,
    hskew]; ring

/-- Factorization `μ_h(z) * conj(μ_h(z)) = h_ℂ(z)` matching Deligne's homomorphism. -/
theorem pelHodgeCochar_mul_conj_eq_deligneRep (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    pelHodgeCochar F B ψ J z ((pelComplexConjugation V).toEquiv
        (pelHodgeCochar F B ψ J z ((pelComplexConjugation V).toEquiv w))) =
      pelComplexDeligneRep F B ψ J z w := by
  let ω := (pelComplexConjugation V).toEquiv
  have hω_J (u) : ω (pelComplexJ J u) = pelComplexJ J (ω u) := by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => simp only [ω, pelComplexJ_tmul, pelComplexConjugation_toEquiv_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, ω.map_add, h₁, h₂]
  have hω_invol (u) : ω (ω u) = u := by induction u using TensorProduct.inductionOn with
    | tmul _ _ => simp [ω] | add _ _ h₁ h₂ => simp only [ω.map_add, h₁, h₂]
  have hconj_end : ω (pelHodgeCochar F B ψ J z (ω w)) =
      ((starRingEnd ℂ (z : ℂ) + 1) / 2 : ℂ) • w +
        (((1 - starRingEnd ℂ (z : ℂ)) * (-Complex.I)) / 2 : ℂ) • pelComplexJ J w := by
    rw [pelHodgeCochar_apply, ω.map_add, ω.map_smulₛₗ, ω.map_smulₛₗ, hω_J, hω_invol]
    simp only [map_div₀, map_add, map_sub, map_mul, map_one, map_ofNat, Complex.conj_I]
  have hre : (((z : ℂ) + 1) / 2) * ((starRingEnd ℂ (z : ℂ) + 1) / 2) - (((1 - (z : ℂ)) *
      Complex.I) / 2) * (((1 - starRingEnd ℂ (z : ℂ)) * (-Complex.I)) / 2) =
      ((z : ℂ).re : ℂ) := by apply Complex.ext <;> simp <;> ring
  have him : (((z : ℂ) + 1) / 2) * (((1 - starRingEnd ℂ (z : ℂ)) * (-Complex.I)) / 2) +
      (((1 - (z : ℂ)) * Complex.I) / 2) * ((starRingEnd ℂ (z : ℂ) + 1) / 2) =
      ((z : ℂ).im : ℂ) := by apply Complex.ext <;> simp <;> ring
  have hJJ : pelComplexJ J (pelComplexJ J w) = -w :=
    LinearMap.congr_fun (pelComplexJ_comp_pelComplexJ hJ.sq) w
  have hcomb : pelHodgeCochar F B ψ J z (ω (pelHodgeCochar F B ψ J z (ω w))) =
      ((z : ℂ).re : ℂ) • w + ((z : ℂ).im : ℂ) • pelComplexJ J w := by
    rw [hconj_end, pelHodgeCochar_apply, map_add, map_smul, map_smul, hJJ, ← hre, ← him]; module
  have hdel (u : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) : ((z : ℂ).re : ℂ) • u +
      ((z : ℂ).im : ℂ) • pelComplexJ J u = pelComplexDeligneRep F B ψ J z u := by
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      have hr (r : ℝ) (y : ℝ ⊗[ℚ] V) : (r : ℂ) • (c ⊗ₜ[ℝ] y) = c ⊗ₜ[ℝ] (r • y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, ← Complex.real_smul, TensorProduct.smul_tmul]
      rw [pelComplexDeligneRep_tmul, pelComplexJ_tmul, TensorProduct.tmul_add, hr, hr]
    | add _ _ h₁ h₂ => rw [smul_add, map_add, smul_add, map_add, ← h₁, ← h₂]; abel
  exact hcomb.trans (hdel w)
end PelHodgeAPI

section StabilizerAndReflex
variable {F : Type u} [Field F]

/-- Subgroup of `Aut(ℂ/ℚ)` stabilizing a full signature `p_full : (F →+* ℂ) → ℕ`. -/
@[expose] def signatureAutStabilizer (p_full : (F →+* ℂ) → ℕ) : Subgroup (ℂ ≃ₐ[ℚ] ℂ) where
  carrier := {σ | ∀ τ : F →+* ℂ, p_full (σ.toRingHom.comp τ) = p_full τ}
  one_mem' _ := rfl; mul_mem' h₁ h₂ τ := (h₁ _).trans (h₂ τ)
  inv_mem' {σ} h τ := ((show σ.toRingHom.comp (σ⁻¹.toRingHom.comp τ) = τ from
    RingHom.ext fun _ ↦ by simp) ▸ h (σ⁻¹.toRingHom.comp τ)).symm

/-- Set characterization of `signatureAutStabilizer`. -/
theorem signatureAutStabilizer_def (p_full : (F →+* ℂ) → ℕ) :
    (signatureAutStabilizer p_full : Set (ℂ ≃ₐ[ℚ] ℂ)) =
      {σ | ∀ τ : F →+* ℂ, p_full (σ.toRingHom.comp τ) = p_full τ} := rfl

/-- Membership characterization for `signatureAutStabilizer`. -/
@[simp, grind =] theorem mem_signatureAutStabilizer_iff (p_full : (F →+* ℂ) → ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ ∈ signatureAutStabilizer p_full ↔
      ∀ τ : F →+* ℂ, p_full (σ.toRingHom.comp τ) = p_full τ := Iff.rfl

section KHTStabilizer
variable [NumberField F] [IsCMField F]

/-- Full signature on all complex embeddings `F →+* ℂ` extending `(p, q)` on a CM type `Φ`. -/
@[expose] noncomputable def fullSignature (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ)
    (τ : F →+* ℂ) : ℕ := by
  classical exact if τ ∈ Φ then p τ else q (NumberField.IsCMField.conjEmbedding F τ)

/-- Definitional unfolding of `fullSignature`. -/
theorem fullSignature_def (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ) :
    fullSignature Φ p q = fun τ ↦ by
      classical exact if τ ∈ Φ then p τ else q (conjEmbedding F τ) := rfl

/-- Evaluation of `fullSignature` on embeddings in `Φ`. -/
@[simp, grind =] theorem fullSignature_apply_of_mem {Φ : Finset (F →+* ℂ)} {p q : (F →+* ℂ) → ℕ}
    {τ : F →+* ℂ} (hτ : τ ∈ Φ) : fullSignature Φ p q τ = p τ := by
      classical simp [fullSignature, hτ]

/-- Evaluation of `fullSignature` on embeddings outside `Φ`. -/
@[simp, grind =] theorem fullSignature_apply_of_not_mem {Φ : Finset (F →+* ℂ)}
    {p q : (F →+* ℂ) → ℕ} {τ : F →+* ℂ} (hτ : τ ∉ Φ) :
    fullSignature Φ p q τ = q (conjEmbedding F τ) := by classical simp [fullSignature, hτ]

private lemma conjEmbedding_not_mem_of_mem {Φ : Finset (F →+* ℂ)} (hΦ : IsCMType F Φ)
    {φ : F →+* ℂ} (hφ : φ ∈ Φ) : conjEmbedding F φ ∉ Φ := by
  classical exact fun hmem ↦ Finset.disjoint_left.mp hΦ.1 hmem (Finset.mem_image_of_mem _ hφ)

private lemma conjEmbedding_mem_of_not_mem {Φ : Finset (F →+* ℂ)} (hΦ : IsCMType F Φ)
    {τ : F →+* ℂ} (hτ : τ ∉ Φ) : conjEmbedding F τ ∈ Φ := by
  classical
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp
    (hΦ.2.symm ▸ Finset.mem_univ τ)).resolve_left hτ)
  rwa [conjEmbedding_conjEmbedding]

private lemma fullSignature_kht_val {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q) (τ : F →+* ℂ) :
    (τ = τ₁ → fullSignature Φ p q τ = 1) ∧
    (τ = conjEmbedding F τ₁ → fullSignature Φ p q τ = n - 1) ∧
    (τ ∈ Φ → τ ≠ τ₁ → fullSignature Φ p q τ = 0) ∧
    (τ ∉ Φ → τ ≠ conjEmbedding F τ₁ → fullSignature Φ p q τ = n) :=
  ⟨fun h ↦ h ▸ by rw [fullSignature_apply_of_mem hkht.1, hkht.2.2.1],
   fun h ↦ h ▸ by rw [fullSignature_apply_of_not_mem (conjEmbedding_not_mem_of_mem hΦ hkht.1),
     conjEmbedding_conjEmbedding, hkht.2.2.2.1],
   fun hτ hne ↦ by rw [fullSignature_apply_of_mem hτ, (hkht.2.2.2.2 τ hτ hne).1],
   fun hτ hne ↦ by rw [fullSignature_apply_of_not_mem hτ, (hkht.2.2.2.2 _
     (conjEmbedding_mem_of_not_mem hΦ hτ) fun h ↦ hne <| by
       simpa [conjEmbedding_conjEmbedding] using congrArg (conjEmbedding F) h).2]⟩

private lemma comp_mem_of_fix_tau1 (D : CMFieldQuadDecomposition F) {Φ : Finset (F →+* ℂ)}
    {τ₁ : F →+* ℂ} (hΦ : IsCMType F Φ) (hconst : ∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z)
    {σ : ℂ ≃ₐ[ℚ] ℂ} (hσ : ∀ x : F, σ (τ₁ x) = τ₁ x) {φ : F →+* ℂ} (hφ : φ ∈ Φ) :
    σ.toRingHom.comp φ ∈ Φ := by
  by_contra hnot
  obtain ⟨u, hu_mem, hu0, hu_conj⟩ := exists_purelyImaginary_of_cmFieldQuadDecomposition D
  have h1 := hconst _ (conjEmbedding_mem_of_not_mem hΦ hnot) u hu_mem
  have h2 : (conjEmbedding F (σ.toRingHom.comp φ)) u = -τ₁ u := by
    change σ (φ (complexConj F u)) = -τ₁ u
    rw [hu_conj, map_neg, map_neg, hconst φ hφ u hu_mem, hσ]
  exact (map_ne_zero τ₁).mpr hu0 (CharZero.eq_neg_self_iff.mp (h1.symm.trans h2))

private lemma mem_stabilizer_of_comp_mem_of_fix {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q)
    {σ : ℂ ≃ₐ[ℚ] ℂ} (hfix : σ.toRingHom.comp τ₁ = τ₁) (hΦσ : ∀ φ ∈ Φ, σ.toRingHom.comp φ ∈ Φ) :
    σ ∈ signatureAutStabilizer (fullSignature Φ p q) := fun τ ↦ by
  have hinj : Function.Injective (fun ψ : F →+* ℂ ↦ σ.toRingHom.comp ψ) := fun _ _ h ↦
    RingHom.ext fun x ↦ σ.injective (RingHom.congr_fun h x)
  have hcomm (ψ : F →+* ℂ) :
      σ.toRingHom.comp (conjEmbedding F ψ) = conjEmbedding F (σ.toRingHom.comp ψ) :=
    RingHom.ext fun _ ↦ rfl
  by_cases hτ : τ ∈ Φ
  · by_cases h1 : τ = τ₁; · subst h1; rw [hfix]
    · rw [(fullSignature_kht_val hΦ hkht _).2.2.1 (hΦσ τ hτ)
        (fun h ↦ h1 (hinj (h.trans hfix.symm))), (fullSignature_kht_val hΦ hkht τ).2.2.1 hτ h1]
  · have hnot : σ.toRingHom.comp τ ∉ Φ := fun hc ↦ (conjEmbedding_not_mem_of_mem hΦ
      (hΦσ _ (conjEmbedding_mem_of_not_mem hΦ hτ))) (by rwa [hcomm, conjEmbedding_conjEmbedding])
    by_cases h1 : τ = conjEmbedding F τ₁; · subst h1; rw [hcomm, hfix]
    · rw [(fullSignature_kht_val hΦ hkht _).2.2.2 hnot fun heq ↦ h1 <| hinj (by
        change σ.toRingHom.comp τ = σ.toRingHom.comp (conjEmbedding F τ₁)
        rwa [← hfix, ← hcomm] at heq), (fullSignature_kht_val hΦ hkht τ).2.2.2 hτ h1]

private lemma fix_tau1_of_mem_stabilizer_three_le {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q) (hn : 3 ≤ n)
    {σ : ℂ ≃ₐ[ℚ] ℂ} (hstab : σ ∈ signatureAutStabilizer (fullSignature Φ p q)) (x : F) :
    σ (τ₁ x) = τ₁ x := by
  have hval := (hstab τ₁).trans ((fullSignature_kht_val hΦ hkht τ₁).1 rfl)
  by_contra hne; have hcases := fullSignature_kht_val hΦ hkht (σ.toRingHom.comp τ₁)
  by_cases hmem : σ.toRingHom.comp τ₁ ∈ Φ
  · have := hcases.2.2.1 hmem fun heq ↦ hne (RingHom.congr_fun heq x); omega
  · by_cases hc : σ.toRingHom.comp τ₁ = conjEmbedding F τ₁ <;>
      [have := hcases.2.1 hc; have := hcases.2.2.2 hmem hc] <;> omega

/-- Galois stabilizer characterization for KHT signature with `n ≥ 3` on a lifted CM type. -/
theorem mem_signatureAutStabilizer_kht_of_three_le (D : CMFieldQuadDecomposition F)
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ} {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ)
    (hkht : IsKhtSignature Φ τ₁ n p q) (hconst : ∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z)
    (hn : 3 ≤ n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ ∈ signatureAutStabilizer (fullSignature Φ p q) ↔ ∀ x : F, σ (τ₁ x) = τ₁ x :=
  ⟨fix_tau1_of_mem_stabilizer_three_le hΦ hkht hn, fun hσ ↦
    mem_stabilizer_of_comp_mem_of_fix hΦ hkht (RingHom.ext hσ)
      fun _ hφ ↦ comp_mem_of_fix_tau1 D hΦ hconst hσ hφ⟩

/-- Galois stabilizer characterization for KHT signature with `n ≥ 3` and `d = Φ.card = 1`. -/
theorem mem_signatureAutStabilizer_kht_of_three_le_of_card_one {Φ : Finset (F →+* ℂ)}
    {τ₁ : F →+* ℂ} {n : ℕ} {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ)
    (hkht : IsKhtSignature Φ τ₁ n p q) (hd : Φ.card = 1) (hn : 3 ≤ n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ ∈ signatureAutStabilizer (fullSignature Φ p q) ↔ ∀ x : F, σ (τ₁ x) = τ₁ x := by
  obtain ⟨φ₀, hΦeq⟩ := Finset.card_eq_one.mp hd
  have hτ₁_eq : τ₁ = φ₀ := by simpa [hΦeq] using hkht.1
  refine ⟨fix_tau1_of_mem_stabilizer_three_le hΦ hkht hn, fun hσ ↦
    mem_stabilizer_of_comp_mem_of_fix hΦ hkht (RingHom.ext hσ) fun φ hφ ↦ by
      rw [show φ = τ₁ by simpa [hΦeq, hτ₁_eq] using hφ,
        show σ.toRingHom.comp τ₁ = τ₁ from RingHom.ext hσ]; exact hkht.1⟩

/-- Galois stabilizer characterization for KHT signature with `n = 2` and `d ≥ 2`. -/
theorem mem_signatureAutStabilizer_kht_of_n_eq_two_two_le (D : CMFieldQuadDecomposition F)
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ)
    (hkht : IsKhtSignature Φ τ₁ 2 p q) (hd : 2 ≤ Φ.card)
    (hconst : ∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ ∈ signatureAutStabilizer (fullSignature Φ p q) ↔ ∀ x : F, σ (τ₁ x) = τ₁ x := by
  classical
  refine ⟨fun hstab x ↦ ?_, fun hσ ↦ mem_stabilizer_of_comp_mem_of_fix hΦ hkht (RingHom.ext hσ)
    fun _ hφ ↦ comp_mem_of_fix_tau1 D hΦ hconst hσ hφ⟩
  have hval := (hstab τ₁).trans ((fullSignature_kht_val hΦ hkht τ₁).1 rfl)
  have hcases₁ := fullSignature_kht_val hΦ hkht (σ.toRingHom.comp τ₁)
  have hcomp_or : σ.toRingHom.comp τ₁ = τ₁ ∨ σ.toRingHom.comp τ₁ = conjEmbedding F τ₁ := by
    by_contra hn; push Not at hn; by_cases hmem : σ.toRingHom.comp τ₁ ∈ Φ <;>
      [have := hcases₁.2.2.1 hmem hn.1; have := hcases₁.2.2.2 hmem hn.2] <;> omega
  rcases hcomp_or with heq | heq; · exact RingHom.congr_fun heq x
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Φ.card)
    obtain ⟨φ, hφ, hφ_ne⟩ : ∃ φ ∈ Φ, φ ≠ τ₁ :=
      if ha1 : a = τ₁ then ⟨b, hb, fun h ↦ hab (ha1.trans h.symm)⟩ else ⟨a, ha, ha1⟩
    have h0 := (hstab φ).trans ((fullSignature_kht_val hΦ hkht φ).2.2.1 hφ hφ_ne)
    have hσφ_mem : σ.toRingHom.comp φ ∈ Φ := by
      by_contra hnot; have hcases₂ := fullSignature_kht_val hΦ hkht (σ.toRingHom.comp φ)
      by_cases hc : σ.toRingHom.comp φ = conjEmbedding F τ₁ <;>
        [have := hcases₂.2.1 hc; have := hcases₂.2.2.2 hnot hc] <;> omega
    obtain ⟨u, hu_mem, hu0, hu_conj⟩ := exists_purelyImaginary_of_cmFieldQuadDecomposition D
    have hu1 : (σ.toRingHom.comp φ) u = τ₁ u := hconst _ hσφ_mem u hu_mem
    have hu2 : (σ.toRingHom.comp φ) u = -τ₁ u := by
      change σ (φ u) = -τ₁ u; rw [hconst φ hφ u hu_mem]
      rw [show σ (τ₁ u) = τ₁ (complexConj F u) from RingHom.congr_fun heq u, hu_conj, map_neg]
    exact False.elim ((map_ne_zero τ₁).mpr hu0 (CharZero.eq_neg_self_iff.mp (hu1.symm.trans hu2)))

private lemma fullSignature_kht_of_n_eq_two_d_eq_one {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ 2 p q)
    (hd : Φ.card = 1) (τ : F →+* ℂ) : fullSignature Φ p q τ = 1 := by
  obtain ⟨φ₀, hΦeq⟩ := Finset.card_eq_one.mp hd
  have hτ₁_eq : τ₁ = φ₀ := by simpa [hΦeq] using hkht.1
  by_cases hτ : τ ∈ Φ
  · exact (fullSignature_kht_val hΦ hkht τ).1 (by simpa [hΦeq, hτ₁_eq] using hτ)
  · have hmem : conjEmbedding F τ = τ₁ := by
      simpa [hΦeq, hτ₁_eq] using conjEmbedding_mem_of_not_mem hΦ hτ
    exact (fullSignature_kht_val hΦ hkht τ).2.1
      (by simpa [conjEmbedding_conjEmbedding] using congrArg (conjEmbedding F) hmem)

/-- When `n = 2` and `d = 1`, `signatureAutStabilizer (fullSignature Φ p q) = ⊤`. -/
theorem signatureAutStabilizer_kht_of_n_eq_two_d_eq_one {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ 2 p q)
    (hd : Φ.card = 1) : signatureAutStabilizer (fullSignature Φ p q) = ⊤ := by
  rw [eq_top_iff]; intro _ _ τ; simp only [fullSignature_kht_of_n_eq_two_d_eq_one hΦ hkht hd]
end KHTStabilizer
end StabilizerAndReflex

namespace IsKhtPelStructure
variable {F : Type u} {B : Type v} {V : Type w}
  [Field F] [NumberField F] [IsCMField F]
  [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B]
  [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B]
  [AddCommGroup V] [Module B V] [Module ℚ V] [IsScalarTower ℚ B V]

/-- **Reflex-field dichotomy**: `E(G, X) ≤ τ₁(F)`, `= τ₁(F)` if `n * d ≠ 2`, and `= ⊥` if `n = 2`
and `d = 1`. -/
theorem reflexField_dichotomy {D : CMFieldQuadDecomposition F} {ψ : LinearMap.BilinForm ℚ V}
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ}
    {p q : (F →+* ℂ) → ℕ} {rankB : ℕ}
    (h : IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB) :
    pelReflexField Φ p q ≤ τ₁.fieldRange ∧
    (TauCeti.Algebra.deg F B * Φ.card ≠ 2 → pelReflexField Φ p q = τ₁.fieldRange) ∧
    (TauCeti.Algebra.deg F B = 2 ∧ Φ.card = 1 → pelReflexField Φ p q = ⊥) :=
  ⟨pelReflexField_le_fieldRange_of_kht_quad D h.hΦ h.khtSig h.hΦ_lifted,
    fun hnd ↦ pelReflexField_eq_fieldRange_of_kht_quad D h.hΦ h.khtSig hnd h.hΦ_lifted,
    fun ⟨hn, hd⟩ ↦ pelReflexField_eq_bot_of_n_eq_two_d_eq_one h.hΦ (hn ▸ h.khtSig) hd⟩
end IsKhtPelStructure

/-! ### 2. Split-Prime Decomposition, Good Reduction, and Morita BT Reduction -/
/-- Product `A × Aᵐᵒᵖ` equipped with the coordinate-swapping involution `(x, op y) ↦ (y, op x)`. -/
@[ext] structure AlgSwapProd (A : Type*) where
  /-- First factor in `A`. -/
  fst : A
  /-- Second opposite factor in `Aᵐᵒᵖ`. -/
  snd : Aᵐᵒᵖ

namespace AlgSwapProd
variable {A : Type*}

/-- Zero element `(0, 0)` in `AlgSwapProd A`. -/
instance instZero [Zero A] : Zero (AlgSwapProd A) := ⟨⟨0, 0⟩⟩

/-- Multiplicative unit `(1, 1)` in `AlgSwapProd A`. -/
instance instOne [One A] : One (AlgSwapProd A) := ⟨⟨1, 1⟩⟩

/-- Componentwise addition on `AlgSwapProd A`. -/
instance instAdd [Add A] : Add (AlgSwapProd A) := ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩

/-- Componentwise multiplication on `AlgSwapProd A`. -/
instance instMul [Mul A] : Mul (AlgSwapProd A) := ⟨fun x y ↦ ⟨x.1 * y.1, x.2 * y.2⟩⟩

/-- Componentwise negation on `AlgSwapProd A`. -/
instance instNeg [Neg A] : Neg (AlgSwapProd A) := ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩

/-- Componentwise subtraction on `AlgSwapProd A`. -/
instance instSub [Sub A] : Sub (AlgSwapProd A) := ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩

/-- Componentwise scalar action on `AlgSwapProd A`. -/
instance instSMul {K : Type*} [SMul K A] : SMul K (AlgSwapProd A) :=
  ⟨fun c x ↦ ⟨c • x.1, c • x.2⟩⟩

/-- Coordinate-swapping involution `(x, op y) ↦ (y, op x)` on `AlgSwapProd A`. -/
instance instStar : Star (AlgSwapProd A) := ⟨fun x ↦ ⟨x.2.unop, MulOpposite.op x.1⟩⟩

/-- First coordinate of `0 : AlgSwapProd A`. -/
@[simp, grind =] theorem fst_zero [Zero A] : (0 : AlgSwapProd A).fst = 0 := rfl

/-- Second coordinate of `0 : AlgSwapProd A`. -/
@[simp, grind =] theorem snd_zero [Zero A] : (0 : AlgSwapProd A).snd = 0 := rfl

/-- First coordinate of `1 : AlgSwapProd A`. -/
@[simp, grind =] theorem fst_one [One A] : (1 : AlgSwapProd A).fst = 1 := rfl

/-- Second coordinate of `1 : AlgSwapProd A`. -/
@[simp, grind =] theorem snd_one [One A] : (1 : AlgSwapProd A).snd = 1 := rfl

/-- First coordinate of addition in `AlgSwapProd A`. -/
@[simp, grind =] theorem fst_add [Add A] (x y : AlgSwapProd A) : (x + y).fst = x.fst + y.fst := rfl

/-- Second coordinate of addition in `AlgSwapProd A`. -/
@[simp, grind =] theorem snd_add [Add A] (x y : AlgSwapProd A) : (x + y).snd = x.snd + y.snd := rfl

/-- First coordinate of multiplication in `AlgSwapProd A`. -/
@[simp, grind =] theorem fst_mul [Mul A] (x y : AlgSwapProd A) : (x * y).fst = x.fst * y.fst := rfl

/-- Second coordinate of multiplication in `AlgSwapProd A`. -/
@[simp, grind =] theorem snd_mul [Mul A] (x y : AlgSwapProd A) : (x * y).snd = x.snd * y.snd := rfl

/-- First coordinate of negation in `AlgSwapProd A`. -/
@[simp, grind =] theorem fst_neg [Neg A] (x : AlgSwapProd A) : (-x).fst = -x.fst := rfl

/-- Second coordinate of negation in `AlgSwapProd A`. -/
@[simp, grind =] theorem snd_neg [Neg A] (x : AlgSwapProd A) : (-x).snd = -x.snd := rfl

/-- First coordinate of subtraction in `AlgSwapProd A`. -/
@[simp, grind =] theorem fst_sub [Sub A] (x y : AlgSwapProd A) : (x - y).fst = x.fst - y.fst := rfl

/-- Second coordinate of subtraction in `AlgSwapProd A`. -/
@[simp, grind =] theorem snd_sub [Sub A] (x y : AlgSwapProd A) : (x - y).snd = x.snd - y.snd := rfl

/-- First coordinate of scalar multiplication in `AlgSwapProd A`. -/
@[simp, grind =] theorem fst_smul {K : Type*} [SMul K A] (c : K) (x : AlgSwapProd A) :
    (c • x).fst = c • x.fst := rfl

/-- Second coordinate of scalar multiplication in `AlgSwapProd A`. -/
@[simp, grind =] theorem snd_smul {K : Type*} [SMul K A] (c : K) (x : AlgSwapProd A) :
    (c • x).snd = c • x.snd := rfl

/-- First coordinate of `star` in `AlgSwapProd A`. -/
@[simp, grind =] theorem fst_star (x : AlgSwapProd A) : (star x).fst = x.snd.unop := rfl

/-- Second coordinate of `star` in `AlgSwapProd A`. -/
@[simp, grind =] theorem snd_star (x : AlgSwapProd A) :
    (star x).snd = MulOpposite.op x.fst := rfl

/-- Componentwise ring structure on `AlgSwapProd A`. -/
instance instRing [Ring A] : Ring (AlgSwapProd A) :=
  { nsmul := (· • ·), nsmul_zero := fun _ ↦ by ext <;> simp,
    nsmul_succ := fun _ _ ↦ by ext <;> simp [add_smul, one_smul],
    zsmul := (· • ·), zsmul_zero' := fun _ ↦ by ext <;> simp,
    zsmul_succ' := fun _ _ ↦ by ext <;> simp [Nat.cast_add, add_smul, one_smul],
    zsmul_neg' := fun _ _ ↦ by
      ext <;> simp [Int.negSucc_eq, neg_smul, Nat.cast_add, add_smul, one_smul],
    npow := npowRec,
    natCast := fun n ↦ ⟨n, n⟩, intCast := fun n ↦ ⟨n, n⟩,
    add_assoc := fun _ _ _ ↦ by ext <;> apply add_assoc, zero_add := fun _ ↦ by ext <;> simp,
    add_zero := fun _ ↦ by ext <;> simp, add_comm := fun _ _ ↦ by ext <;> apply add_comm,
    neg_add_cancel := fun _ ↦ by ext <;> exact neg_add_cancel _,
    sub_eq_add_neg := fun _ _ ↦ by ext <;> exact sub_eq_add_neg _ _,
    mul_assoc := fun _ _ _ ↦ by ext <;> apply mul_assoc, one_mul := fun _ ↦ by ext <;> simp,
    mul_one := fun _ ↦ by ext <;> simp, zero_mul := fun _ ↦ by ext <;> simp,
    mul_zero := fun _ ↦ by ext <;> simp, left_distrib := fun _ _ _ ↦ by ext <;> apply left_distrib,
    right_distrib := fun _ _ _ ↦ by ext <;> exact right_distrib _ _ _,
    natCast_zero := by ext <;> simp, natCast_succ := fun _ ↦ by ext <;> simp,
    intCast_ofNat := fun _ ↦ by ext <;> exact Int.cast_natCast _,
    intCast_negSucc := fun _ ↦ by ext <;> exact Int.cast_negSucc _ }

/-- Star-ring structure on `AlgSwapProd A` for the coordinate-swapping involution. -/
instance instStarRing [Ring A] : StarRing (AlgSwapProd A) where
  star_involutive _ := rfl; star_add _ _ := rfl
  star_mul x y := by ext <;> simp [← MulOpposite.unop_mul, ← MulOpposite.op_mul]

/-- Diagonal `K`-algebra structure on `AlgSwapProd A`. -/
instance instAlgebra {K : Type*} [CommRing K] [Ring A] [Algebra K A] :
    Algebra K (AlgSwapProd A) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K A c, MulOpposite.op (algebraMap K A c)⟩,
      map_one' := by ext <;> simp, map_zero' := by ext <;> simp,
      map_add' := fun _ _ ↦ by ext <;> simp [map_add],
      map_mul' := fun x y ↦ AlgSwapProd.ext (map_mul _ x y) (by
        change MulOpposite.op _ = MulOpposite.op (algebraMap K A x) * MulOpposite.op _
        rw [← MulOpposite.op_mul, mul_comm x y, map_mul]) }
  commutes' r x := AlgSwapProd.ext (Algebra.commutes r x.fst)
    (congrArg MulOpposite.op (Algebra.commutes r x.snd.unop).symm)
  smul_def' r x := AlgSwapProd.ext (Algebra.smul_def r x.fst) (by
    change r • x.snd = MulOpposite.op (algebraMap K A r) * x.snd
    rw [← MulOpposite.op_unop x.snd, ← MulOpposite.op_smul, ← MulOpposite.op_mul,
      Algebra.smul_def, Algebra.commutes])

/-- First coordinate of `algebraMap K (AlgSwapProd A) c`. -/
@[simp, grind =] theorem fst_algebraMap {K : Type*} [CommRing K] [Ring A] [Algebra K A] (c : K) :
    (algebraMap K (AlgSwapProd A) c).fst = algebraMap K A c := rfl

/-- Second coordinate of `algebraMap K (AlgSwapProd A) c`. -/
@[simp, grind =] theorem snd_algebraMap {K : Type*} [CommRing K] [Ring A] [Algebra K A] (c : K) :
    (algebraMap K (AlgSwapProd A) c).snd = MulOpposite.op (algebraMap K A c) := rfl
end AlgSwapProd

private lemma algSwapProd_algebraMap_inj {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    [FaithfulSMul K A] : Function.Injective (algebraMap K (AlgSwapProd A)) := fun _ _ h ↦
  FaithfulSMul.algebraMap_injective K A (by simpa using congrArg AlgSwapProd.fst h)

private lemma algSwapProd_unit_mul_cancel {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (a b : A) (hab : a * b = 1) (c₁ c₂ : Kˣ) (hc : c₁ * c₂ = 1) :
    (a * algebraMap K A (c₁ : K)) * (b * algebraMap K A (c₂ : K)) = 1 := by
  rw [mul_assoc a, ← mul_assoc (algebraMap K A (c₁ : K)), Algebra.commutes (c₁ : K), mul_assoc,
    ← mul_assoc a, hab, one_mul, ← map_mul, ← Units.val_mul, hc, Units.val_one, map_one]

private lemma algSwapProd_inv_eq_one {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (a b : A) (hab : a * b = 1) (c₁ c₂ : Kˣ) (hc : c₁ * c₂ = 1) :
    (⟨a, MulOpposite.op (b * algebraMap K A (c₂ : K))⟩ : AlgSwapProd A) *
      ⟨b, MulOpposite.op (a * algebraMap K A (c₁ : K))⟩ = 1 :=
  AlgSwapProd.ext hab (by
    change MulOpposite.op _ * MulOpposite.op _ = MulOpposite.op 1
    rw [← MulOpposite.op_mul, algSwapProd_unit_mul_cancel _ _ hab _ _ hc])

private lemma algSwapProd_pair_mul_star {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (u : Aˣ) (c : Kˣ) :
    let x : AlgSwapProd A := ⟨(u : A), MulOpposite.op (((u⁻¹ : Aˣ) : A) * algebraMap K A (c : K))⟩
    x * star x = algebraMap K (AlgSwapProd A) (c : K) := by
  ext <;> simp [← MulOpposite.op_mul, ← mul_assoc]

section SplitPrimeGeneral
variable {ι : Type*} (K : Type*) [CommRing K] (A : ι → Type*)
  [∀ j, Ring (A j)] [∀ j, Algebra K (A j)]

/-- Split-prime general unitary similitude group `G(∏_j (A_j × A_j^{op}))`. -/
@[expose] def pelSplitGeneralGroup : Subgroup (∀ j, (AlgSwapProd (A j))ˣ) where
  carrier := {g | ∃ c : Kˣ, ∀ j : ι,
    (g j : AlgSwapProd (A j)) * star (g j : AlgSwapProd (A j)) =
      algebraMap K (AlgSwapProd (A j)) (c : K)}
  one_mem' := ⟨1, fun _ ↦ by simp⟩
  mul_mem' {g₁ g₂} := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ * c₂, fun j ↦ by
    rw [show ((g₁ * g₂) j : AlgSwapProd (A j)) * star ((g₁ * g₂) j : AlgSwapProd (A j)) =
      (g₁ j : AlgSwapProd (A j)) * ((g₂ j : AlgSwapProd (A j)) * star (g₂ j : AlgSwapProd (A j))) *
        star (g₁ j : AlgSwapProd (A j)) by simp only [Pi.mul_apply, Units.val_mul, star_mul,
          mul_assoc], hc₂ j, ← Algebra.commutes, mul_assoc, hc₁ j, ← map_mul, mul_comm (c₂ : K),
      ← Units.val_mul]⟩
  inv_mem' {g} := fun ⟨c, hc⟩ ↦ ⟨c⁻¹, fun j ↦ by
    let x : AlgSwapProd (A j) := g j
    let y : AlgSwapProd (A j) := ((g j)⁻¹ : (AlgSwapProd (A j))ˣ)
    have hmul : (y * star y) * algebraMap K (AlgSwapProd (A j)) (c : K) = 1 := by
      rw [mul_assoc, ← Algebra.commutes, ← hc j, ← mul_assoc y,
        show y * (x * star x) * star y = (y * x) * star (y * x) by simp only [star_mul, mul_assoc],
        show y * x = 1 from Units.inv_mul (g j), star_one, mul_one]
    change y * star y = _
    rw [← mul_one (y * star y), ← map_one (algebraMap K (AlgSwapProd (A j))), ← Units.val_one,
      ← mul_inv_cancel c, Units.val_mul, map_mul, ← mul_assoc, hmul, one_mul]⟩

/-- Set description of `pelSplitGeneralGroup`. -/
theorem pelSplitGeneralGroup_def : (pelSplitGeneralGroup K A : Set (∀ j, (AlgSwapProd (A j))ˣ)) =
    {g | ∃ c : Kˣ, ∀ j : ι, (g j : AlgSwapProd (A j)) * star (g j : AlgSwapProd (A j)) =
      algebraMap K (AlgSwapProd (A j)) (c : K)} := rfl

/-- Membership characterization for `pelSplitGeneralGroup`. -/
@[simp, grind =] theorem mem_pelSplitGeneralGroup_iff (g : ∀ j, (AlgSwapProd (A j))ˣ) :
    g ∈ pelSplitGeneralGroup K A ↔ ∃ c : Kˣ, ∀ j : ι,
      (g j : AlgSwapProd (A j)) * star (g j : AlgSwapProd (A j)) =
        algebraMap K (AlgSwapProd (A j)) (c : K) := Iff.rfl

section SplitPrimeNonempty
variable [Nonempty ι] [∀ j, FaithfulSMul K (A j)]

/-- Similitude multiplier character `pelSplitGeneralGroup K A →* Kˣ`. -/
noncomputable def pelSplitGeneralMultiplier : pelSplitGeneralGroup K A →* Kˣ where
  toFun g := Classical.choose ((mem_pelSplitGeneralGroup_iff K A g.1).mp g.2)
  map_one' := by
    inhabit ι; apply Units.ext; apply algSwapProd_algebraMap_inj (K := K) (A := A default)
    simpa using (Classical.choose_spec ((mem_pelSplitGeneralGroup_iff K A _).mp
      (1 : pelSplitGeneralGroup K A).2) default).symm
  map_mul' g₁ g₂ := by
    inhabit ι; apply Units.ext; apply algSwapProd_algebraMap_inj (K := K) (A := A default)
    have h1 := Classical.choose_spec ((mem_pelSplitGeneralGroup_iff K A g₁.1).mp g₁.2) default
    have h2 := Classical.choose_spec ((mem_pelSplitGeneralGroup_iff K A g₂.1).mp g₂.2) default
    refine (Classical.choose_spec ((mem_pelSplitGeneralGroup_iff K A _).mp
      (g₁ * g₂).2) default).symm.trans ?_
    change ((g₁.1 default : AlgSwapProd (A default)) * (g₂.1 default : AlgSwapProd (A default))) *
      star ((g₁.1 default : AlgSwapProd (A default)) * (g₂.1 default : AlgSwapProd (A default))) =
      algebraMap K _ _
    rw [star_mul, ← mul_assoc, mul_assoc (g₁.1 default : AlgSwapProd (A default)), h2,
      ← Algebra.commutes, mul_assoc, h1, ← map_mul, mul_comm, ← Units.val_mul]

/-- Similitude relation satisfied by `pelSplitGeneralMultiplier`. -/
theorem pelSplitGeneralMultiplier_spec (g : pelSplitGeneralGroup K A) (j : ι) :
    (g.1 j : AlgSwapProd (A j)) * star (g.1 j : AlgSwapProd (A j)) =
      algebraMap K (AlgSwapProd (A j)) (pelSplitGeneralMultiplier K A g : K) :=
  Classical.choose_spec ((mem_pelSplitGeneralGroup_iff K A g.1).mp g.2) j

/-- Split-prime isomorphism `pelSplitGeneralGroup K A ≃* Kˣ × ∏_j (A j)ˣ`. -/
noncomputable def pelSplitGeneralGroupEquiv :
    pelSplitGeneralGroup K A ≃* Kˣ × (∀ j : ι, (A j)ˣ) where
  toFun g := (pelSplitGeneralMultiplier K A g, fun j ↦
    ⟨(g.1 j : AlgSwapProd (A j)).fst, (((g.1 j)⁻¹ : (AlgSwapProd (A j))ˣ) : AlgSwapProd (A j)).fst,
      by rw [← AlgSwapProd.fst_mul, Units.mul_inv, AlgSwapProd.fst_one],
      by rw [← AlgSwapProd.fst_mul, Units.inv_mul, AlgSwapProd.fst_one]⟩)
  invFun p :=
    ⟨fun j ↦ ⟨⟨(p.2 j : A j), MulOpposite.op (((p.2 j)⁻¹ : (A j)ˣ) * algebraMap K (A j) p.1)⟩,
      ⟨((p.2 j)⁻¹ : (A j)ˣ), MulOpposite.op ((p.2 j : A j) * algebraMap K (A j) (p.1⁻¹ : Kˣ))⟩,
      algSwapProd_inv_eq_one _ _ (Units.mul_inv (p.2 j)) _ _ (inv_mul_cancel p.1),
      algSwapProd_inv_eq_one _ _ (Units.inv_mul (p.2 j)) _ _ (mul_inv_cancel p.1)⟩,
      ⟨p.1, fun j ↦ algSwapProd_pair_mul_star (p.2 j) p.1⟩⟩
  left_inv g := by
    apply Subtype.ext; ext j; · rfl
    · have hspec := congrArg AlgSwapProd.fst (pelSplitGeneralMultiplier_spec K A g j)
      simp only [AlgSwapProd.fst_mul, AlgSwapProd.fst_star, AlgSwapProd.fst_algebraMap] at hspec
      have hinv := congrArg
        ((((g.1 j)⁻¹ : (AlgSwapProd (A j))ˣ) : AlgSwapProd (A j)).fst * ·) hspec
      rw [← mul_assoc, ← AlgSwapProd.fst_mul, Units.inv_mul, AlgSwapProd.fst_one, one_mul] at hinv
      exact congrArg MulOpposite.op hinv.symm
  right_inv p := Prod.ext (by
    inhabit ι; apply Units.ext; apply algSwapProd_algebraMap_inj (K := K) (A := A default)
    exact (pelSplitGeneralMultiplier_spec K A _ default).symm.trans
      (algSwapProd_pair_mul_star (p.2 default) p.1)) rfl
  map_mul' g₁ g₂ := Prod.ext (map_mul (pelSplitGeneralMultiplier K A) g₁ g₂) rfl

/-- Multiplier coordinate of `pelSplitGeneralGroupEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralGroupEquiv_apply_fst (g : pelSplitGeneralGroup K A) :
    (pelSplitGeneralGroupEquiv K A g).1 = pelSplitGeneralMultiplier K A g := by
  rw [pelSplitGeneralGroupEquiv]; rfl

/-- Factor coordinate of `pelSplitGeneralGroupEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralGroupEquiv_apply_snd (g : pelSplitGeneralGroup K A)
    (j : ι) : ((pelSplitGeneralGroupEquiv K A g).2 j : A j) = (g.1 j : AlgSwapProd (A j)).fst := by
  rw [pelSplitGeneralGroupEquiv]; rfl

/-- Componentwise evaluation of the inverse of `pelSplitGeneralGroupEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralGroupEquiv_symm_apply
    (p : Kˣ × (∀ j : ι, (A j)ˣ)) (j : ι) :
    (((pelSplitGeneralGroupEquiv K A).symm p).1 j : AlgSwapProd (A j)) =
      ⟨(p.2 j : A j), MulOpposite.op (((p.2 j)⁻¹ : (A j)ˣ) * algebraMap K (A j) p.1)⟩ := by
  rw [pelSplitGeneralGroupEquiv]; rfl

/-- When `A w₁ ≃ₐ[K] M_n(F_{w₁})` at a distinguished split place `w₁`, `pelSplitGeneralGroup`
splits as `Kˣ × GL_n(F_{w₁}) × ∏_{j ≠ w₁} (A_j)ˣ`. -/
noncomputable def pelSplitGeneralWithDistinguishedMatrixEquiv [DecidableEq ι] (w₁ : ι) (n : ℕ)
    (F_w₁ : Type*) [CommRing F_w₁] [Algebra K F_w₁] (e₁ : A w₁ ≃ₐ[K] Matrix (Fin n) (Fin n) F_w₁) :
    pelSplitGeneralGroup K A ≃*
      Kˣ × GL (Fin n) F_w₁ × (∀ j : {j : ι // j ≠ w₁}, (A j.1)ˣ) :=
  (pelSplitGeneralGroupEquiv K A).trans (MulEquiv.prodCongr (MulEquiv.refl Kˣ)
    (({ toEquiv := Equiv.piSplitAt w₁ (fun j ↦ (A j)ˣ), map_mul' := fun _ _ ↦ rfl } :
        (∀ j : ι, (A j)ˣ) ≃* (A w₁)ˣ × (∀ j : {j : ι // j ≠ w₁}, (A j.1)ˣ)).trans
      (MulEquiv.prodCongr (Units.mapEquiv e₁.toMulEquiv) (MulEquiv.refl _))))

/-- Multiplier coordinate of `pelSplitGeneralWithDistinguishedMatrixEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralWithDistinguishedMatrixEquiv_apply_fst [DecidableEq ι]
    (w₁ : ι) (n : ℕ) (F_w₁ : Type*) [CommRing F_w₁] [Algebra K F_w₁]
    (e₁ : A w₁ ≃ₐ[K] Matrix (Fin n) (Fin n) F_w₁) (g : pelSplitGeneralGroup K A) :
    (pelSplitGeneralWithDistinguishedMatrixEquiv K A w₁ n F_w₁ e₁ g).1 =
      pelSplitGeneralMultiplier K A g := by rw [pelSplitGeneralWithDistinguishedMatrixEquiv]; rfl

/-- Matrix component extraction of `pelSplitGeneralWithDistinguishedMatrixEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralWithDistinguishedMatrixEquiv_apply_snd_fst [DecidableEq ι]
    (w₁ : ι) (n : ℕ) (F_w₁ : Type*) [CommRing F_w₁] [Algebra K F_w₁]
    (e₁ : A w₁ ≃ₐ[K] Matrix (Fin n) (Fin n) F_w₁) (g : pelSplitGeneralGroup K A) :
    ((pelSplitGeneralWithDistinguishedMatrixEquiv K A w₁ n F_w₁ e₁ g).2.1 :
        Matrix (Fin n) (Fin n) F_w₁) =
      e₁ (g.1 w₁ : AlgSwapProd (A w₁)).fst := by
  rw [pelSplitGeneralWithDistinguishedMatrixEquiv]; rfl

/-- Remaining factor extraction of `pelSplitGeneralWithDistinguishedMatrixEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralWithDistinguishedMatrixEquiv_apply_snd_snd [DecidableEq ι]
    (w₁ : ι) (n : ℕ) (F_w₁ : Type*) [CommRing F_w₁] [Algebra K F_w₁]
    (e₁ : A w₁ ≃ₐ[K] Matrix (Fin n) (Fin n) F_w₁) (g : pelSplitGeneralGroup K A)
    (j : {j : ι // j ≠ w₁}) :
    ((pelSplitGeneralWithDistinguishedMatrixEquiv K A w₁ n F_w₁ e₁ g).2.2 j : A j.1) =
      (g.1 j.1 : AlgSwapProd (A j.1)).fst := by
  rw [pelSplitGeneralWithDistinguishedMatrixEquiv]; rfl

/-- Componentwise evaluation of the inverse of `pelSplitGeneralWithDistinguishedMatrixEquiv`. -/
@[simp, grind =] theorem pelSplitGeneralWithDistinguishedMatrixEquiv_symm_apply [DecidableEq ι]
    (w₁ : ι) (n : ℕ) (F_w₁ : Type*) [CommRing F_w₁] [Algebra K F_w₁]
    (e₁ : A w₁ ≃ₐ[K] Matrix (Fin n) (Fin n) F_w₁)
    (p : Kˣ × GL (Fin n) F_w₁ × (∀ j : {j : ι // j ≠ w₁}, (A j.1)ˣ)) (j : ι) :
    (((pelSplitGeneralWithDistinguishedMatrixEquiv K A w₁ n F_w₁ e₁).symm p).1 j :
        AlgSwapProd (A j)) =
      if h : j = w₁ then
        h ▸ (⟨e₁.symm (p.2.1 : Matrix (Fin n) (Fin n) F_w₁),
          MulOpposite.op (e₁.symm ((p.2.1⁻¹ : GL (Fin n) F_w₁) :
            Matrix (Fin n) (Fin n) F_w₁) * algebraMap K (A w₁) p.1)⟩ : AlgSwapProd (A w₁))
      else
        ⟨(p.2.2 ⟨j, h⟩ : A j),
          MulOpposite.op (((p.2.2 ⟨j, h⟩)⁻¹ : (A j)ˣ) * algebraMap K (A j) p.1)⟩ := by
  rw [pelSplitGeneralWithDistinguishedMatrixEquiv]
  change (((pelSplitGeneralGroupEquiv K A).symm
    (p.1, (Equiv.piSplitAt w₁ (fun i ↦ (A i)ˣ)).symm
      ((Units.mapEquiv e₁.toMulEquiv).symm p.2.1, p.2.2))).1 j : AlgSwapProd (A j)) = _
  rw [pelSplitGeneralGroupEquiv_symm_apply]
  dsimp only
  rw [Equiv.piSplitAt_symm_apply]
  split_ifs with h
  · subst h; rfl
  · rfl
end SplitPrimeNonempty
end SplitPrimeGeneral

/-- Good-reduction neat-level predicate for a `(O_B, ψ)`-self-dual integral lattice `L` and
an arithmetic group `ι : Γ →* Gf` with neat open compact level `K ≤ f⁻¹(Γ(N))` (`N ≥ 3`). -/
@[expose] def IsSplitPrimeGoodReduction {B : Type v} {V : Type w} {I Γ Gf : Type*}
    [Ring B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [Fintype I] [DecidableEq I] [Group Γ] [Group Gf]
    (O_B : Subring B) (ψ : LinearMap.BilinForm ℚ V) (L : Submodule ℤ V)
    (ι : Γ →* Gf) (f : Gf →* Matrix.GeneralLinearGroup I ℤ)
    (K : Subgroup Gf) (N : ℕ) : Prop :=
  IsSelfDualOrderLattice O_B ψ L ∧
    Function.Injective (f.comp ι) ∧
    3 ≤ N ∧
    K ≤ Subgroup.comap f (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N)

/-- Definitional unfolding of `IsSplitPrimeGoodReduction`. -/
theorem isSplitPrimeGoodReduction_def {B : Type v} {V : Type w} {I Γ Gf : Type*}
    [Ring B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [Fintype I] [DecidableEq I] [Group Γ] [Group Gf]
    (O_B : Subring B) (ψ : LinearMap.BilinForm ℚ V) (L : Submodule ℤ V)
    (ι : Γ →* Gf) (f : Gf →* Matrix.GeneralLinearGroup I ℤ)
    (K : Subgroup Gf) (N : ℕ) :
    IsSplitPrimeGoodReduction O_B ψ L ι f K N =
      (IsSelfDualOrderLattice O_B ψ L ∧
        Function.Injective (f.comp ι) ∧
        3 ≤ N ∧
        K ≤ Subgroup.comap f (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N)) := rfl

/-- Equivalence unfolding `IsSplitPrimeGoodReduction`. -/
@[simp, grind =] theorem isSplitPrimeGoodReduction_iff {B : Type v} {V : Type w} {I Γ Gf : Type*}
    [Ring B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [Fintype I] [DecidableEq I] [Group Γ] [Group Gf]
    {O_B : Subring B} {ψ : LinearMap.BilinForm ℚ V} {L : Submodule ℤ V}
    {ι : Γ →* Gf} {f : Gf →* Matrix.GeneralLinearGroup I ℤ}
    {K : Subgroup Gf} {N : ℕ} :
    IsSplitPrimeGoodReduction O_B ψ L ι f K N ↔
      IsSelfDualOrderLattice O_B ψ L ∧
        Function.Injective (f.comp ι) ∧
        3 ≤ N ∧
        K ≤ Subgroup.comap f (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N) :=
  Iff.rfl

/-- Congruence subgroups at good-reduction level `N ≥ 3` are torsion-free. -/
theorem isMulTorsionFree_goodReduction_level {B : Type v} {V : Type w} {I Γ Gf : Type*}
    [Ring B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [Fintype I] [DecidableEq I] [Group Γ] [Group Gf]
    {O_B : Subring B} {ψ : LinearMap.BilinForm ℚ V} {L : Submodule ℤ V}
    {ι : Γ →* Gf} {f : Gf →* Matrix.GeneralLinearGroup I ℤ}
    {K : Subgroup Gf} {N : ℕ}
    (hgood : IsSplitPrimeGoodReduction O_B ψ L ι f K N) (g : Gf) :
    IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup ι K g) :=
  isMulTorsionFree_adelicCongruence_via hgood.2.1 g hgood.2.2.1 hgood.2.2.2

/-- Congruence subgroups at good-reduction level `N ≥ 3` have trivial stabilizers. -/
theorem stabilizer_eq_bot_goodReduction_level {B : Type v} {V : Type w} {I Γ Gf Y : Type*}
    [Ring B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [Fintype I] [DecidableEq I] [Group Γ] [Group Gf]
    [MulAction Γ Y] [∀ z : Y, Finite (MulAction.stabilizer Γ z)]
    {O_B : Subring B} {ψ : LinearMap.BilinForm ℚ V} {L : Submodule ℤ V}
    {ι : Γ →* Gf} {f : Gf →* Matrix.GeneralLinearGroup I ℤ}
    {K : Subgroup Gf} {N : ℕ}
    (hgood : IsSplitPrimeGoodReduction O_B ψ L ι f K N) (g : Gf) (z : Y) :
    MulAction.stabilizer (TauCeti.adelicCongruenceSubgroup ι K g) z = ⊥ :=
  stabilizer_eq_bot_adelicCongruence_via hgood.2.1 g hgood.2.2.1 hgood.2.2.2 z

/-- Unitary Dieudonné signature `(dim, h - dim)` for a Barsotti–Tate `p`-divisible group. -/
@[expose] def IsBarsottiTateSignature {k : Type*} [Field k] {σ : k ≃+* k} {M : Type*}
    [AddCommGroup M] [Module k M] (dim h : ℕ) (M₁ M₂ : Submodule k M)
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) : Prop :=
  dim ≤ h ∧ PaperLib.DieudonneModule.IsUnitaryModPDieudonne dim (h - dim) M₁ M₂ F V

/-- Definitional unfolding of `IsBarsottiTateSignature`. -/
theorem isBarsottiTateSignature_def {k : Type*} [Field k] {σ : k ≃+* k} {M : Type*}
    [AddCommGroup M] [Module k M] (dim h : ℕ) (M₁ M₂ : Submodule k M)
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) :
    IsBarsottiTateSignature dim h M₁ M₂ F V =
      (dim ≤ h ∧ PaperLib.DieudonneModule.IsUnitaryModPDieudonne dim (h - dim) M₁ M₂ F V) := rfl

/-- Equivalence unfolding `IsBarsottiTateSignature`. -/
@[simp, grind =] theorem isBarsottiTateSignature_iff {k : Type*} [Field k] {σ : k ≃+* k}
    {M : Type*} [AddCommGroup M] [Module k M] {dim h : ℕ} {M₁ M₂ : Submodule k M}
    {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M} :
    IsBarsottiTateSignature dim h M₁ M₂ F V ↔
      dim ≤ h ∧ PaperLib.DieudonneModule.IsUnitaryModPDieudonne dim (h - dim) M₁ M₂ F V := Iff.rfl

/-- Morita row-factorization of `p`-divisible towers and split-prime Barsotti–Tate reduction. -/
theorem moritaRowFactor_barsottiTate_reduction {n : ℕ} [NeZero n] (hn : 1 ≤ n) {R : Type*} [Ring R]
    {M_div : Type*} [AddCommGroup M_div] [Module (Matrix (Fin n) (Fin n) R) M_div] [Module R M_div]
    [IsScalarTower R (Matrix (Fin n) (Fin n) R) M_div] {p : ℕ} {u : ℕ → M_div}
    (hu : AddCommGroup.IsPDivisibleTower p u) {k : Type*} [Field k] {σ : k ≃+* k}
    {M M₁ M₂ : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M₁] [Module k M₁]
    [FiniteDimensional k M₁] [AddCommGroup M₂] [Module k M₂] [FiniteDimensional k M₂]
    {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M}
    {F₁ : M₁ →ₛₗ[σ.toRingHom] M₁} {V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁}
    {F₂ : M₂ →ₛₗ[σ.toRingHom] M₂} {V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂}
    {A₁ A₂ : Submodule k M₁} {B₁ B₂ : Submodule k M₂} (e : M ≃ₗ[k] M₁ × M₂)
    (he : PaperLib.DieudonneModule.IsIntertwiningMap F V
      (PaperLib.DieudonneModule.semilinearProdMap F₁ F₂)
      (PaperLib.DieudonneModule.semilinearProdMap V₁ V₂) e.toLinearMap)
    (h₁ : IsBarsottiTateSignature 1 n A₁ A₂ F₁ V₁) (h₂ : IsBarsottiTateSignature 0 n B₁ B₂ F₂ V₂) :
    (∀ i : Fin n,
      AddCommGroup.IsPDivisibleTower p fun j ↦ moritaRowFactorEquiv R M_div (u j) i) ∧
    AddCommGroup.IsPDivisibleTower p (fun j ↦ (⟨Matrix.single (0 : Fin n) (0 : Fin n) (1 : R) •
      u j, (MatrixModCat.mem_toModuleCatObj (0 : Fin n)).mpr ⟨u j, rfl⟩⟩ :
        MatrixModCat.toModuleCatObj R M_div (0 : Fin n))) ∧
    IsBarsottiTateSignature 1 (2 * n) (Submodule.map e.symm.toLinearMap (A₁.prod B₁))
      (Submodule.map e.symm.toLinearMap (A₂.prod B₂)) F V := by
  refine ⟨fun i ↦ moritaPDivisibleTowerCoord hu i, moritaPDivisibleTowerFactor hu, by omega,
    splitPrimeDieudonneDecomp e hn he h₁.2 (Nat.sub_zero n ▸ h₂.2)⟩

/-! ### 3. Non-Degenerate Good-Reduction Witness and Witness 1 (`CyclotomicEightDivAlg`) -/
/-- Non-degenerate joint-hypothesis witness for `IsSplitPrimeGoodReduction` using the self-dual
order lattice on `SwapProd ℚ`, the non-abelian finite group `Equiv.Perm (Fin 3)` acting on
`ComplexUnitBall 3`, and the nontrivial neat congruence subgroup of level `N = 3` in `GL_3(ℤ)`. -/
theorem splitPrimeGoodReductionWitness :
    ∃ (instM : Module (UnitarySimilitude.SwapProd ℚ) (ℚ × ℚ)),
      let _ := instM
      ∃ (O_B : Subring (UnitarySimilitude.SwapProd ℚ))
        (ψ : LinearMap.BilinForm ℚ (ℚ × ℚ)) (L : Submodule ℤ (ℚ × ℚ))
        (act : MulAction (Equiv.Perm (Fin 3)) (ComplexUnitBall 3))
        (ι : Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup (Fin 3) ℤ),
        let _ := act
        (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
        (∃ k ∈ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 3) 3, k ≠ 1) ∧
        IsSplitPrimeGoodReduction O_B ψ L ι
          (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 3) ℤ))
          (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 3) 3) 3 ∧
        IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup ι
          (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 3) 3) 1) ∧
        (∀ z : ComplexUnitBall 3, MulAction.stabilizer (TauCeti.adelicCongruenceSubgroup ι
          (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 3) 3) 1) z = ⊥) := by
  obtain ⟨instM, O_B, ψ, L, _, _, hself, _⟩ := exists_isSelfDualOrderLattice_witness
  let act : MulAction (Equiv.Perm (Fin 3)) (ComplexUnitBall 3) :=
    { smul := fun σ z ↦ ⟨WithLp.toLp 2 (fun i ↦ z.1 (σ⁻¹ i)), by
        have hlt := ComplexUnitBall.norm_lt_one z
        have hnorm : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ z.1 (σ⁻¹ i))‖ = ‖z.1‖ := by
          rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
          congr 1; exact Equiv.sum_comp σ⁻¹ (fun i ↦ ‖z.1 i‖ ^ 2)
        rw [hnorm]; exact hlt⟩
      one_smul := fun z ↦ ComplexUnitBall.ext (by ext i; rfl)
      mul_smul := fun σ₁ σ₂ z ↦ ComplexUnitBall.ext (by ext i; rfl) }
  let permMat : Equiv.Perm (Fin 3) → Matrix (Fin 3) (Fin 3) ℤ :=
    fun σ ↦ Matrix.of fun i j ↦ if σ j = i then 1 else 0
  have permMat_one : permMat 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have permMat_mul (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
      permMat σ₁ * permMat σ₂ = permMat (σ₁ * σ₂) := by
    ext i j; simp only [permMat, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ₂ j)]
    · simp [Equiv.Perm.mul_apply, eq_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  let ι : Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup (Fin 3) ℤ :=
    { toFun := fun σ ↦
        ⟨permMat σ, permMat σ⁻¹,
          by rw [permMat_mul, mul_inv_cancel, permMat_one],
          by rw [permMat_mul, inv_mul_cancel, permMat_one]⟩
      map_one' := Units.ext permMat_one
      map_mul' := fun σ₁ σ₂ ↦ Units.ext (permMat_mul σ₁ σ₂).symm }
  have hinj : Function.Injective ((MonoidHom.id (Matrix.GeneralLinearGroup (Fin 3) ℤ)).comp ι) := by
    intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro i
    have hent := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) ℤ ↦
      (g : Matrix (Fin 3) (Fin 3) ℤ) (σ₁ i) i) h
    change permMat σ₁ (σ₁ i) i = permMat σ₂ (σ₁ i) i at hent
    simp only [permMat, Matrix.of_apply, ↓reduceIte] at hent
    split_ifs at hent with heq
    · exact heq.symm
    · exact absurd hent (by decide)
  let K := Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 3) 3
  let kMat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 3, 0], ![0, 1, 0], ![0, 0, 1]]
  let kInv : Matrix (Fin 3) (Fin 3) ℤ := ![![1, -3, 0], ![0, 1, 0], ![0, 0, 1]]
  let kGL : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
    ⟨kMat, kInv, by ext i j; fin_cases i <;> fin_cases j <;> decide,
      by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hk_mem : kGL ∈ K := by
    change kGL ∈ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 3) 3
    rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hk_ne : kGL ≠ 1 := fun h ↦ by
    have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) ℤ ↦
      (g : Matrix (Fin 3) (Fin 3) ℤ) 0 1) h
    revert this; decide
  have hnonab : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hgood : IsSplitPrimeGoodReduction O_B ψ L ι
      (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 3) ℤ)) K 3 :=
    ⟨hself, hinj, by norm_num, by intro x hx; exact hx⟩
  exact ⟨instM, O_B, ψ, L, act, ι, hnonab, ⟨kGL, hk_mem, hk_ne⟩, hgood,
    isMulTorsionFree_goodReduction_level hgood 1,
    fun z ↦ stabilizer_eq_bot_goodReduction_level hgood 1 z⟩

/-- **Witness 1**: Complete KHT unitary PEL Shimura datum instantiated on the concrete degree-3
cyclic division algebra `B = CyclotomicEightDivAlg` over `F = CyclotomicField 8 ℚ`, uniting
`IsKhtPelStructure`, Deligne axioms `(SV1)`–`(SV3)`, division-algebra anisotropy, the `2`-ball
quotient `U(1, 2) / K_∞ ≃ ComplexUnitBall 2` (`n - 1 = 2`) with non-central `i J_{1,2}` and compact
unitary factors at `τ₂ ≠ τ₁`, reflex field `E = τ₁(F)` and Galois stabilizer, split-prime `p = 5`
general unitary matrix splitting via `CyclotomicEightPlace5`, and `(1, 3)` / `(1, 6)` Barsotti–Tate
Dieudonné reduction over `ZMod 5`. -/
theorem cyclotomicEightKhtDatumWitness :
    let F := CyclotomicField 8 ℚ
    let B := CyclotomicEightDivAlg
    let p : (F →+* ℂ) → ℕ :=
      fun τ ↦ Module.finrank ℂ (pelTauPlusSpace F B B cyclotomicEightComplexJ τ) / 3
    let q : (F →+* ℂ) → ℕ :=
      fun τ ↦ Module.finrank ℂ (pelTauMinusSpace F B B cyclotomicEightComplexJ τ) / 3
    let _ : IsCMField F := isCMField_cyclotomicEight
    let _ : DecidableEq (F →+* ℂ) := Classical.decEq (F →+* ℂ)
    let Φ : Finset (F →+* ℂ) := cyclotomicEightCMType
    ∃ (D : CMFieldQuadDecomposition F)
      (hKht : IsKhtPelStructure F B B D cyclotomicEightPelForm
        cyclotomicEightComplexJ Φ cyclotomicEightEmb₁ p q 1),
      TauCeti.Algebra.deg F B = 3 ∧
      TauCeti.Algebra.deg F B - 1 = 2 ∧
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (TauCeti.Algebra.deg F B - 1))) = 2 ∧
      Nonempty ((UnitarySimilitude.U (hermitianSigMatrix 1 2) ⧸
        MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 2))
          (baseUnitBallPt 2)) ≃ ComplexUnitBall 2) ∧
      CompactSpace
        (UnitarySimilitude.U (khtArchSigMatrix cyclotomicEightEmb₁ 2 cyclotomicEightEmb₂)) ∧
      (∀ z : ComplexUnitBall 2,
        CompactSpace (MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 2)) z)) ∧
      (∃ z : ComplexUnitBall 2,
        ((ballTransvection 2 z).1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℂ) *
          (Complex.I • hermitianSigMatrix 1 2) ≠
        (Complex.I • hermitianSigMatrix 1 2) *
          ((ballTransvection 2 z).1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℂ)) ∧
      (∀ u : pelSimilitudeGroup B cyclotomicEightPelForm ℚ,
        IsNilpotent ((pelEquiv B cyclotomicEightPelForm ℚ u).toLinearMap - LinearMap.id) →
          u = 1) ∧
      (∀ W : Submodule B B, W = ⊥ ∨ W = ⊤) ∧
      (∀ W : Submodule B B, (∀ x ∈ W, ∀ y ∈ W, cyclotomicEightPelForm x y = 0) → W = ⊥) ∧
      pelReflexField Φ p q = cyclotomicEightEmb₁.fieldRange ∧
      ⊥ < pelReflexField Φ p q ∧
      (∀ σ : ℂ ≃ₐ[ℚ] ℂ,
        σ ∈ signatureAutStabilizer (fullSignature Φ p q) ↔
          ∀ x : F, σ (cyclotomicEightEmb₁ x) = cyclotomicEightEmb₁ x) ∧
      (let : Algebra F CyclotomicEightPlace5 := cyclotomicEightToPlace5.toAlgebra
       let A : Fin 2 → Type := fun _ ↦ (CyclotomicEightPlace5 ⊗[F] B)
       ∃ instFaith : (∀ j : Fin 2, FaithfulSMul CyclotomicEightPlace5 (A j)),
         let _ := instFaith
         Nonempty (pelSplitGeneralGroup CyclotomicEightPlace5 A ≃*
           CyclotomicEightPlace5ˣ × GL (Fin 3) CyclotomicEightPlace5 ×
             (∀ j : {j : Fin 2 // j ≠ 0}, (A j.1)ˣ))) ∧
      (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
       let σ := RingEquiv.refl (ZMod 5)
       let M₁ := (Fin (1 + 1) → ZMod 5) × (Fin (2 + 2) → ZMod 5)
       let M₂ := Fin (3 + 3) → ZMod 5
       ∃ (A₁ A₂ : Submodule (ZMod 5) M₁) (B₁ B₂ : Submodule (ZMod 5) M₂)
         (F₁ : M₁ →ₛₗ[σ.toRingHom] M₁) (V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁)
         (F₂ : M₂ →ₛₗ[σ.toRingHom] M₂) (V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂),
         IsBarsottiTateSignature 1 3 A₁ A₂ F₁ V₁ ∧
         IsBarsottiTateSignature 0 3 B₁ B₂ F₂ V₂ ∧
         IsBarsottiTateSignature 1 6 (A₁.prod B₁) (A₂.prod B₂)
           (PaperLib.DieudonneModule.semilinearProdMap F₁ F₂)
           (PaperLib.DieudonneModule.semilinearProdMap V₁ V₂)) := by
  let F := CyclotomicField 8 ℚ
  let B := CyclotomicEightDivAlg
  let : IsCMField F := isCMField_cyclotomicEight
  let _ : DecidableEq (F →+* ℂ) := Classical.decEq (F →+* ℂ)
  let p : (F →+* ℂ) → ℕ :=
    fun τ ↦ Module.finrank ℂ (pelTauPlusSpace F B B cyclotomicEightComplexJ τ) / 3
  let q : (F →+* ℂ) → ℕ :=
    fun τ ↦ Module.finrank ℂ (pelTauMinusSpace F B B cyclotomicEightComplexJ τ) / 3
  let Φ : Finset (F →+* ℂ) := cyclotomicEightCMType
  have hsig := cyclotomicEight_kht_pel_signature
  let D : CMFieldQuadDecomposition F := cyclotomicEightQuadDecomp
  have hp_eq (τ : F →+* ℂ) :
      pelTauPlusSpace F B B cyclotomicEightComplexJ τ = cyclotomicEightTauPlusSpace τ := rfl
  have hq_eq (τ : F →+* ℂ) :
      pelTauMinusSpace F B B cyclotomicEightComplexJ τ = cyclotomicEightTauMinusSpace τ := rfl
  have hp_fun : p = (fun τ ↦ Module.finrank ℂ (cyclotomicEightTauPlusSpace τ) / 3) :=
    funext fun τ ↦ by rw [show p τ = Module.finrank ℂ
      (pelTauPlusSpace F B B cyclotomicEightComplexJ τ) / 3 from rfl, hp_eq τ]
  have hq_fun : q = (fun τ ↦ Module.finrank ℂ (cyclotomicEightTauMinusSpace τ) / 3) :=
    funext fun τ ↦ by rw [show q τ = Module.finrank ℂ
      (pelTauMinusSpace F B B cyclotomicEightComplexJ τ) / 3 from rfl, hq_eq τ]
  have hkhtSig : IsKhtSignature Φ cyclotomicEightEmb₁ (TauCeti.Algebra.deg F B) p q := by
    rw [deg_cyclotomicEightDivAlg, hp_fun, hq_fun]
    exact hsig.2.1
  have hfin_plus : ∀ τ ∈ Φ,
      Module.finrank ℂ (pelTauPlusSpace F B B cyclotomicEightComplexJ τ) =
        1 * TauCeti.Algebra.deg F B * p τ := by
    intro τ hτ
    rw [deg_cyclotomicEightDivAlg, one_mul, hp_eq]
    rcases mem_cyclotomicEightCMType_iff.mp hτ with rfl | rfl
    · rw [show p cyclotomicEightEmb₁ =
        Module.finrank ℂ (cyclotomicEightTauPlusSpace cyclotomicEightEmb₁) / 3 from rfl,
        finrank_cyclotomicEightTauPlusSpace_emb1]
    · rw [show p cyclotomicEightEmb₂ =
          Module.finrank ℂ (cyclotomicEightTauPlusSpace cyclotomicEightEmb₂) / 3 from rfl,
          finrank_cyclotomicEightTauPlusSpace_emb2]
  have hfin_minus : ∀ τ ∈ Φ,
      Module.finrank ℂ (pelTauMinusSpace F B B cyclotomicEightComplexJ τ) =
        1 * TauCeti.Algebra.deg F B * q τ := by
    intro τ hτ
    rw [deg_cyclotomicEightDivAlg, one_mul, hq_eq]
    rcases mem_cyclotomicEightCMType_iff.mp hτ with rfl | rfl
    · rw [show q cyclotomicEightEmb₁ =
        Module.finrank ℂ (cyclotomicEightTauMinusSpace cyclotomicEightEmb₁) / 3 from rfl,
        finrank_cyclotomicEightTauMinusSpace_emb1]
    · rw [show q cyclotomicEightEmb₂ =
          Module.finrank ℂ (cyclotomicEightTauMinusSpace cyclotomicEightEmb₂) / 3 from rfl,
          finrank_cyclotomicEightTauMinusSpace_emb2]
  let hKht : IsKhtPelStructure F B B D cyclotomicEightPelForm
      cyclotomicEightComplexJ Φ cyclotomicEightEmb₁ p q 1 :=
    { pelStruct := instIsPelComplexStructCyclotomicEight
      hΦ := hsig.1, hΦ_lifted := cyclotomicEightCMType_lifted, khtSig := hkhtSig,
      rankB_pos := le_rfl, finrank_plus := hfin_plus, finrank_minus := hfin_minus }
  obtain ⟨haniso1, haniso2, haniso3⟩ := hKht.division_anisotropy
    (fun _ hb ↦ hb.isUnit) (Module.finrank_self B)
  have href_eq : pelReflexField Φ p q = cyclotomicEightEmb₁.fieldRange := by
    rw [hp_fun, hq_fun]; exact hsig.2.2
  have href_gt : ⊥ < pelReflexField Φ p q := by
    rw [href_eq, lt_iff_le_and_ne]
    refine ⟨bot_le, fun heq ↦ ?_⟩
    have hbot_le : (⊥ : Subfield ℂ) ≤ Complex.ofRealHom.fieldRange := bot_le
    have hmem : Complex.I ∈ Complex.ofRealHom.fieldRange :=
      hbot_le (heq ▸ ⟨cyclotomicEightI, cyclotomicEightEmb₁_i⟩)
    obtain ⟨r, hr⟩ := hmem
    have him := congrArg Complex.im hr
    norm_num at him
  have hsplit5 :
      let : Algebra F CyclotomicEightPlace5 := cyclotomicEightToPlace5.toAlgebra
      let A : Fin 2 → Type := fun _ ↦ (CyclotomicEightPlace5 ⊗[F] B)
      ∃ instFaith : (∀ j : Fin 2, FaithfulSMul CyclotomicEightPlace5 (A j)),
        let _ := instFaith
        Nonempty (pelSplitGeneralGroup CyclotomicEightPlace5 A ≃*
          CyclotomicEightPlace5ˣ × GL (Fin 3) CyclotomicEightPlace5 ×
            (∀ j : {j : Fin 2 // j ≠ 0}, (A j.1)ˣ)) := by
    let : Algebra F CyclotomicEightPlace5 := cyclotomicEightToPlace5.toAlgebra
    obtain ⟨e₅⟩ := nonempty_algEquiv_matrix_cyclotomicEightPlace5
    have hfaith : FaithfulSMul CyclotomicEightPlace5 (CyclotomicEightPlace5 ⊗[F] B) :=
      FaithfulSMul.mk fun {a b} hab ↦ by
        have h1 := congrArg (fun x ↦ e₅ x 0 0) (hab 1)
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
          e₅.commutes a, e₅.commutes b] at h1
        simpa [Matrix.algebraMap_matrix_apply] using h1
    let A : Fin 2 → Type := fun _ ↦ (CyclotomicEightPlace5 ⊗[F] B)
    have hfaith_all : ∀ j : Fin 2, FaithfulSMul CyclotomicEightPlace5 (A j) := fun _ ↦ hfaith
    exact ⟨hfaith_all, ⟨pelSplitGeneralWithDistinguishedMatrixEquiv
      CyclotomicEightPlace5 A 0 3 CyclotomicEightPlace5 e₅⟩⟩
  have hbt5 :
      let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
      let σ := RingEquiv.refl (ZMod 5)
      let M₁ := (Fin (1 + 1) → ZMod 5) × (Fin (2 + 2) → ZMod 5)
      let M₂ := Fin (3 + 3) → ZMod 5
      ∃ (A₁ A₂ : Submodule (ZMod 5) M₁) (B₁ B₂ : Submodule (ZMod 5) M₂)
        (F₁ : M₁ →ₛₗ[σ.toRingHom] M₁) (V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁)
        (F₂ : M₂ →ₛₗ[σ.toRingHom] M₂) (V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂),
        IsBarsottiTateSignature 1 3 A₁ A₂ F₁ V₁ ∧
        IsBarsottiTateSignature 0 3 B₁ B₂ F₂ V₂ ∧
        IsBarsottiTateSignature 1 6 (A₁.prod B₁) (A₂.prod B₂)
          (PaperLib.DieudonneModule.semilinearProdMap F₁ F₂)
          (PaperLib.DieudonneModule.semilinearProdMap V₁ V₂) := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨A₁, A₂, B₁, B₂, F₁, V₁, F₂, V₂, h1, h2, h12⟩ :=
      exists_splitPrimeDieudonne_oort_witness (ZMod 5) (RingEquiv.refl (ZMod 5)) (n := 3)
        (by norm_num)
    exact ⟨A₁, A₂, B₁, B₂, F₁, V₁, F₂, V₂,
      ⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h12⟩⟩
  exact ⟨D, hKht, deg_cyclotomicEightDivAlg, by rw [deg_cyclotomicEightDivAlg],
    by rw [deg_cyclotomicEightDivAlg]; exact finrank_tangent_complexUnitBall 3,
    ⟨unitaryBallOrbitEquiv 2⟩,
    compactSpace_U_khtArchSigMatrix_of_ne cyclotomicEightEmb₁ 2 cyclotomicEightEmb₁_ne_emb₂.symm,
    compactSpace_stabilizer_U_one 2,
    not_central_hermitianSigMatrix_one (m := 2) (by omega),
    haniso1, haniso2, haniso3, href_eq, href_gt,
    mem_signatureAutStabilizer_kht_of_three_le D hKht.hΦ hKht.khtSig hKht.hΦ_lifted
      (by rw [deg_cyclotomicEightDivAlg]),
    hsplit5, hbt5⟩

/-! ### 4. Witness 2: `n = 2, d = 1` vs `n = 3, d = 1` over `CyclotomicField 4 ℚ` -/
private abbrev F4 : Type := CyclotomicField 4 ℚ

private noncomputable def cyc4Zeta : F4 :=
  let : IsCyclotomicExtension {4} ℚ F4 := CyclotomicField.isCyclotomicExtension 4 ℚ
  IsCyclotomicExtension.zeta 4 ℚ F4

private lemma cyc4_zeta_sq : cyc4Zeta ^ 2 = -1 := by
  have : IsCyclotomicExtension {4} ℚ F4 := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hi4 : IsPrimitiveRoot cyc4Zeta 4 := IsCyclotomicExtension.zeta_spec 4 ℚ F4
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination hi4.pow_eq_one :
    (cyc4Zeta ^ 2 - 1) * (cyc4Zeta ^ 2 + 1) = 0)).resolve_left
    (sub_ne_zero.mpr (hi4.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))))

private lemma cyc4_finrank : Module.finrank ℚ F4 = 2 := by
  have : IsCyclotomicExtension {4} ℚ F4 := CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank F4 (Polynomial.cyclotomic.irreducible_rat (n := 4)
    (by norm_num))]; decide

private noncomputable def cyc4Basis : Module.Basis (Fin 2) ℚ F4 := by
  refine basisOfLinearIndependentOfCardEqFinrank (b := ![1, cyc4Zeta])
    (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_) (by simp [cyc4_finrank])
  have hg' : (g 0 : F4) + (g 1 : F4) * cyc4Zeta = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  have hg1 : g 1 = 0 := by
    by_contra h
    have hsq : -(g 1 ^ 2) = g 0 ^ 2 := Rat.cast_injective (α := F4) (by
      push_cast; linear_combination -((g 1 : F4) ^ 2) * cyc4_zeta_sq +
        ((g 1 : F4) * cyc4Zeta - (g 0 : F4)) * hg')
    nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), mul_self_pos.mpr h]
  intro k; fin_cases k <;> [exact_mod_cast (by simpa [hg1] using hg' : (g 0 : F4) = 0); exact hg1]

private lemma cyc4Basis_zero : cyc4Basis 0 = 1 := by simp [cyc4Basis]

private lemma cyc4Basis_one : cyc4Basis 1 = cyc4Zeta := by simp [cyc4Basis]

private lemma cyc4_conj_zeta (instCM : IsCMField F4) : complexConj F4 cyc4Zeta = -cyc4Zeta := by
  have hsqc : (complexConj F4 cyc4Zeta - cyc4Zeta) * (complexConj F4 cyc4Zeta + cyc4Zeta) = 0 := by
    linear_combination (by rw [← map_pow, cyc4_zeta_sq, map_neg, map_one] :
      complexConj F4 cyc4Zeta ^ 2 = cyc4Zeta ^ 2)
  refine (mul_eq_zero.mp hsqc).elim (fun h ↦ False.elim ?_) eq_neg_of_add_eq_zero_left
  apply complexConj_ne_one F4; ext x; rw [AlgEquiv.one_apply]
  have hx : x = (cyc4Basis.repr x 0 : F4) + (cyc4Basis.repr x 1 : F4) * cyc4Zeta := by
    simpa [Fin.sum_univ_two, cyc4Basis_zero, cyc4Basis_one, Rat.smul_def] using
      (cyc4Basis.sum_repr x).symm
  conv_lhs => rw [hx]; rw [map_add, map_mul, map_ratCast, map_ratCast, sub_eq_zero.mp h, ← hx]

private lemma cyc4_trace_one : Algebra.trace ℚ F4 1 = 2 := by
  simpa [cyc4_finrank] using Algebra.trace_algebraMap (R := ℚ) (S := F4) 1

@[instance_reducible] private noncomputable def cyc4StarRing (instCM : IsCMField F4) :
    StarRing F4 :=
  { star := complexConj F4, star_involutive := complexConj_apply_apply F4,
    star_mul := fun _ _ ↦ by rw [map_mul, mul_comm], star_add := map_add (complexConj F4) }

private lemma cyc4_trace_zeta (instCM : IsCMField F4) : Algebra.trace ℚ F4 cyc4Zeta = 0 := by
  let _ : StarRing F4 := cyc4StarRing instCM; have : IsSecondKindInvolution F4 F4 := ⟨fun _ ↦ rfl⟩
  have heq := algTrace_star_eq_of_isSecondKind F4 F4 cyc4Zeta
  change Algebra.trace ℚ F4 (complexConj F4 cyc4Zeta) = Algebra.trace ℚ F4 cyc4Zeta at heq
  rw [cyc4_conj_zeta instCM, map_neg] at heq; exact CharZero.eq_neg_self_iff.mp heq.symm

private lemma cyc4_split (instCM : IsCMField F4) (x : F4) :
    ∃ a b : ℚ, x = (a : F4) + (b : F4) * cyc4Zeta ∧
      x * complexConj F4 x = algebraMap ℚ F4 (a ^ 2 + b ^ 2) ∧
      Algebra.trace ℚ F4 x = 2 * a ∧ Algebra.trace ℚ F4 (cyc4Zeta * x) = -(2 * b) := by
  let a := cyc4Basis.repr x 0; let b := cyc4Basis.repr x 1
  have htr_rat (q : ℚ) : Algebra.trace ℚ F4 (q : F4) = 2 * q := by
    rw [← mul_one (q : F4), ← Rat.smul_def, map_smul, cyc4_trace_one]; ring
  have hx : x = (a : F4) + (b : F4) * cyc4Zeta := by
    simpa [Fin.sum_univ_two, cyc4Basis_zero, cyc4Basis_one, Rat.smul_def] using
      (cyc4Basis.sum_repr x).symm
  have hzx : cyc4Zeta * x = (a : F4) * cyc4Zeta + ((-b : ℚ) : F4) := by
    rw [hx]; push_cast; linear_combination (b : F4) * cyc4_zeta_sq
  refine ⟨a, b, hx, (by
    rw [hx, map_add, map_mul, map_ratCast, map_ratCast, cyc4_conj_zeta instCM, eq_ratCast]
    push_cast; linear_combination -(b : F4) ^ 2 * cyc4_zeta_sq),
    (by rw [hx, map_add, htr_rat, ← Rat.smul_def, map_smul, cyc4_trace_zeta instCM]; simp),
    (by rw [hzx, map_add, ← Rat.smul_def, map_smul, cyc4_trace_zeta instCM, smul_zero, zero_add]
        rw [htr_rat]; ring)⟩

private noncomputable def cyc4Psi0 (instCM : IsCMField F4) (x y : Fin 2 → F4) : F4 :=
  cyc4Zeta * (x 0 * complexConj F4 (y 0) - x 1 * complexConj F4 (y 1))

private noncomputable def cyc4Psi (instCM : IsCMField F4) : LinearMap.BilinForm ℚ (Fin 2 → F4) :=
  LinearMap.mk₂ ℚ (fun x y ↦ Algebra.trace ℚ F4 (cyc4Psi0 instCM x y))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; simp only [cyc4Psi0, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; simp only [cyc4Psi0, Pi.smul_apply]
      erw [Rat.smul_def, Rat.smul_def, Rat.smul_def]; ring)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; simp only [cyc4Psi0, Pi.add_apply, map_add]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; simp only [cyc4Psi0, Pi.smul_apply]
      erw [Rat.smul_def, Rat.smul_def, Rat.smul_def]; simp only [map_mul, map_ratCast]; ring)

private noncomputable def cyc4Eps (k : Fin 2) : F4 := if k = 0 then cyc4Zeta else -cyc4Zeta

private lemma cyc4Eps_sq (k : Fin 2) : cyc4Eps k ^ 2 = -1 := by
  fin_cases k <;> simp [cyc4Eps, cyc4_zeta_sq]

private lemma cyc4_conj_eps (instCM : IsCMField F4) (k : Fin 2) :
    complexConj F4 (cyc4Eps k) = -cyc4Eps k := by fin_cases k <;> simp [cyc4Eps, cyc4_conj_zeta]

private noncomputable def cyc4J0 : (Fin 2 → F4) →ₗ[ℚ] (Fin 2 → F4) :=
  { toFun := fun x k ↦ cyc4Eps k * x k, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _,
    map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Rat.smul_def]; ring }

private lemma cyc4_isPelSymplecticForm (instCM : IsCMField F4) :
    let _ : StarRing F4 := cyc4StarRing instCM; IsPelSymplecticForm F4 (cyc4Psi instCM) := by
  have hz0 (z : F4) (h0 : Algebra.trace ℚ F4 (cyc4Zeta * z) = 0)
      (h1 : Algebra.trace ℚ F4 z = 0) : z = 0 := by
    obtain ⟨a, b, h, _, _, _⟩ := cyc4_split instCM z
    simp [h, show a = 0 by linarith, show b = 0 by linarith]
  have halt : (cyc4Psi instCM).IsAlt := fun x ↦ by
    obtain ⟨_, _, _, h0, _, _⟩ := cyc4_split instCM (x 0)
    obtain ⟨_, _, _, h1, _, _⟩ := cyc4_split instCM (x 1)
    rw [cyc4Psi, LinearMap.mk₂_apply, cyc4Psi0, h0, h1, ← map_sub, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, map_smul, cyc4_trace_zeta instCM, smul_zero]
  have hnondegL (x : Fin 2 → F4) (hx : ∀ y, cyc4Psi instCM x y = 0) : x = 0 := by
    ext k; fin_cases k
    · refine hz0 _ (by simpa [cyc4Psi, cyc4Psi0] using hx (Pi.single 0 1)) ?_
      simpa [cyc4Psi, cyc4Psi0, cyc4_conj_zeta instCM, map_neg, neg_eq_zero,
        show cyc4Zeta * (x 0 * cyc4Zeta) = -x 0 by linear_combination x 0 * cyc4_zeta_sq] using
          hx (Pi.single 0 cyc4Zeta)
    · refine hz0 _ (by simpa [cyc4Psi, cyc4Psi0] using hx (Pi.single 1 (-1))) ?_
      simpa [cyc4Psi, cyc4Psi0, cyc4_conj_zeta instCM, map_neg, neg_eq_zero,
        show cyc4Zeta * (x 1 * cyc4Zeta) = -x 1 by linear_combination x 1 * cyc4_zeta_sq] using
          hx (Pi.single 1 cyc4Zeta)
  let _ : StarRing F4 := cyc4StarRing instCM
  exact { isAlt := halt, nondegenerate := ⟨hnondegL, fun y hy ↦ hnondegL y fun x ↦ (by
      rw [← LinearMap.IsAlt.neg halt x y, hy x, neg_zero])⟩, star_adj := fun b x y ↦ (by
      rw [cyc4Psi, LinearMap.mk₂_apply, LinearMap.mk₂_apply, show star b =
        complexConj F4 b from rfl]
      congr 1; simp only [cyc4Psi0, Pi.smul_apply, smul_eq_mul, map_mul, complexConj_apply_apply]
      ring) }

private lemma cyc4_J_sq : cyc4J0.baseChange ℝ ∘ₗ cyc4J0.baseChange ℝ = -LinearMap.id := by
  rw [← LinearMap.baseChange_comp, show cyc4J0 ∘ₗ cyc4J0 = -LinearMap.id from
    LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [cyc4J0, ← mul_assoc, ← sq, cyc4Eps_sq]]
  exact LinearMap.ext fun t ↦ by induction t using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma cyc4_J_comm (b : F4) :
    Commute (cyc4J0.baseChange ℝ) ((leftMulRatEnd (V := Fin 2 → F4) b).baseChange ℝ) := by
  change cyc4J0.baseChange ℝ ∘ₗ _ = _ ∘ₗ cyc4J0.baseChange ℝ
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, show cyc4J0 ∘ₗ
    leftMulRatEnd (V := Fin 2 → F4) b = leftMulRatEnd (V := Fin 2 → F4) b ∘ₗ cyc4J0 from
      LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [cyc4J0, leftMulRatEnd_apply]; ring]

private lemma cyc4_J_iso (instCM : IsCMField F4) (u v : ℝ ⊗[ℚ] (Fin 2 → F4)) :
    ((cyc4Psi instCM).baseChange ℝ) (cyc4J0.baseChange ℝ u) (cyc4J0.baseChange ℝ v) =
      ((cyc4Psi instCM).baseChange ℝ) u v := by
  have h0 (x y : Fin 2 → F4) : cyc4Psi instCM (cyc4J0 x) (cyc4J0 y) = cyc4Psi instCM x y := by
    rw [cyc4Psi, LinearMap.mk₂_apply, LinearMap.mk₂_apply]; congr 1
    simp only [cyc4Psi0, cyc4J0, LinearMap.coe_mk, AddHom.coe_mk, map_mul, cyc4_conj_eps instCM]
    linear_combination (cyc4Zeta * (x 1 * complexConj F4 (y 1))) * cyc4Eps_sq 1 -
      (cyc4Zeta * (x 0 * complexConj F4 (y 0))) * cyc4Eps_sq 0
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => induction v using TensorProduct.inductionOn with
    | tmul _ _ => simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h0]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private lemma cyc4_J_pos (instCM : IsCMField F4) (u : ℝ ⊗[ℚ] (Fin 2 → F4)) (hu : u ≠ 0) :
    0 < ((cyc4Psi instCM).baseChange ℝ) u (cyc4J0.baseChange ℝ u) := by
  have hpsi0 (x y : Fin 2 → F4) : cyc4Psi0 instCM x (cyc4J0 y) =
      x 0 * complexConj F4 (y 0) + x 1 * complexConj F4 (y 1) := by
    simp only [cyc4Psi0, cyc4J0, LinearMap.coe_mk, AddHom.coe_mk, map_mul, cyc4_conj_eps instCM]
    dsimp [cyc4Eps]
    linear_combination -(x 0 * complexConj F4 (y 0) + x 1 * complexConj F4 (y 1)) * cyc4_zeta_sq
  have htr (k₁ k₂ : Fin 2) : Algebra.trace ℚ F4 (cyc4Basis k₁ * complexConj F4 (cyc4Basis k₂)) =
      if k₁ = k₂ then 2 else 0 := by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [cyc4Basis_zero, cyc4Basis_one, cyc4_conj_zeta instCM,
      cyc4_trace_zeta instCM, cyc4_trace_one, show cyc4Zeta * -cyc4Zeta = 1 by
        linear_combination -cyc4_zeta_sq]
  let b₄ := Pi.basis (fun _ : Fin 2 ↦ cyc4Basis); let bR := b₄.baseChange ℝ
  have horth (p q : (j : Fin 2) × Fin 2) :
      cyc4Psi instCM (b₄ p) (cyc4J0 (b₄ q)) = if p = q then (2 : ℚ) else 0 := by
    rcases p with ⟨j₁, k₁⟩; rcases q with ⟨j₂, k₂⟩
    rw [Pi.basis_apply, Pi.basis_apply, cyc4Psi, LinearMap.mk₂_apply, hpsi0]
    by_cases hj : j₁ = j₂; · subst hj; fin_cases j₁ <;> simp [htr k₁ k₂]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) hj]
      fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd (by decide) hj | simp
  have hdiag : ((cyc4Psi instCM).baseChange ℝ) u (cyc4J0.baseChange ℝ u) =
      ∑ p : (j : Fin 2) × Fin 2, 2 * (bR.repr u p) ^ 2 := by
    conv_lhs => rw [← bR.sum_repr u]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
      bR, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      LinearMap.BilinForm.baseChange_tmul, one_mul, horth]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p
      (fun _ _ hqp ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp]; simp)
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp [sq]; ring
  rw [hdiag]; obtain ⟨p₀, hp₀⟩ :=
    Function.ne_iff.mp (fun h ↦ hu <| bR.repr.injective (DFunLike.coe_injective h))
  exact lt_of_lt_of_le (mul_pos two_pos (sq_pos_of_ne_zero (hp₀ : bR.repr u p₀ ≠ 0)))
    (Finset.single_le_sum (f := fun p ↦ 2 * (bR.repr u p) ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ p₀))

private lemma cyc4_pelData (instCM : IsCMField F4) :
    ∃ (_ : StarRing F4) (ψ : LinearMap.BilinForm ℚ (Fin 2 → F4))
      (J : (ℝ ⊗[ℚ] (Fin 2 → F4)) →ₗ[ℝ] (ℝ ⊗[ℚ] (Fin 2 → F4))),
      IsPelSymplecticForm F4 ψ ∧ IsPelComplexStruct F4 F4 ψ J :=
  let _ : StarRing F4 := cyc4StarRing instCM
  ⟨cyc4StarRing instCM, cyc4Psi instCM, cyc4J0.baseChange ℝ, cyc4_isPelSymplecticForm instCM,
    { nontrivial := inferInstance, finite_rat := inferInstance, secondKind := ⟨fun _ ↦ rfl⟩,
      positiveInv := ⟨fun x hx ↦ (by
        obtain ⟨a, b, hxab, hmul, _, _⟩ := cyc4_split instCM x
        have hne : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp fun ⟨ha, hb⟩ ↦ hx (by simp [hxab, ha, hb])
        change 0 < Algebra.trace ℚ F4 (x * complexConj F4 x)
        rw [hmul, Algebra.algebraMap_eq_smul_one, map_smul, cyc4_trace_one, smul_eq_mul]
        rcases hne with h | h <;> nlinarith [sq_nonneg a, sq_nonneg b, mul_self_pos.mpr h])⟩,
      symp := cyc4_isPelSymplecticForm instCM, sq := cyc4_J_sq, comm := cyc4_J_comm,
      isometry := cyc4_J_iso instCM, pos := cyc4_J_pos instCM }⟩

/-- **Witness 2**: Over `F = CyclotomicField 4 ℚ`, explicit PEL symplectic form `ψ` and PEL complex
structure `J` on `Fin 2 → F` together with the KHT stabilizer / reflex-field dichotomy at
`n = 2, d = 1` vs `n = 3, d = 1`. -/
theorem cyclotomicFourReflexAndStabilizerWitness :
    let F := CyclotomicField 4 ℚ
    ∃ (_ : IsCMField F) (_ : StarRing F),
      (∃ (ψ : LinearMap.BilinForm ℚ (Fin 2 → F))
          (J : (ℝ ⊗[ℚ] (Fin 2 → F)) →ₗ[ℝ] (ℝ ⊗[ℚ] (Fin 2 → F))),
        IsPelSymplecticForm F ψ ∧ IsPelComplexStruct F F ψ J) ∧
      ∃ Φ τ₁ p₂ q₂ p₃ q₃, IsCMType F Φ ∧ Φ.card = 1 ∧ IsKhtSignature Φ τ₁ 2 p₂ q₂ ∧
        (∀ τ : F →+* ℂ, fullSignature Φ p₂ q₂ τ = 1) ∧
        signatureAutStabilizer (fullSignature Φ p₂ q₂) = ⊤ ∧ pelReflexField Φ p₂ q₂ = ⊥ ∧
        pelReflexField Φ p₂ q₂ < τ₁.fieldRange ∧ IsKhtSignature Φ τ₁ 3 p₃ q₃ ∧
        fullSignature Φ p₃ q₃ τ₁ = 1 ∧ fullSignature Φ p₃ q₃ (conjEmbedding F τ₁) = 2 ∧
        (∀ σ : ℂ ≃ₐ[ℚ] ℂ,
          σ ∈ signatureAutStabilizer (fullSignature Φ p₃ q₃) ↔ ∀ x : F, σ (τ₁ x) = τ₁ x) ∧
        pelReflexField Φ p₃ q₃ = τ₁.fieldRange ∧ ⊥ < pelReflexField Φ p₃ q₃ := by
  obtain ⟨instCM, Φ, τ₁, p₂, q₂, p₃, q₃, hΦ, hcard1, hkht₂, href₂_bot, href₂_lt, hkht₃,
    href₃_eq, href₃_gt⟩ := cyclotomicFour_kht_witness
  obtain ⟨instStar, ψ, J, hsymp, hstruct⟩ := cyc4_pelData instCM
  exact ⟨instCM, instStar, ⟨ψ, J, hsymp, hstruct⟩, Φ, τ₁, p₂, q₂, p₃, q₃, hΦ, hcard1, hkht₂,
    fullSignature_kht_of_n_eq_two_d_eq_one hΦ hkht₂ hcard1,
    signatureAutStabilizer_kht_of_n_eq_two_d_eq_one hΦ hkht₂ hcard1, href₂_bot, href₂_lt, hkht₃,
    (fullSignature_kht_val hΦ hkht₃ τ₁).1 rfl,
    (fullSignature_kht_val hΦ hkht₃ (conjEmbedding (CyclotomicField 4 ℚ) τ₁)).2.1 rfl,
    mem_signatureAutStabilizer_kht_of_three_le_of_card_one hΦ hkht₃ hcard1 (by norm_num),
    href₃_eq, href₃_gt⟩

end UnitaryPELShimura
