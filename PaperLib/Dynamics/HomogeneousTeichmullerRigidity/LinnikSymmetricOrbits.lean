module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LinnikEquidistribution

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Conditional Linnik Corollaries, Symmetric Orbit Witnesses, and Hypothesis Sharpness

Under standard Lean axioms, conditional ratio and negative-level equidistribution theorems
together with
unconditional `[Nontrivial]` non-vacuity witnesses, small-rank evaluations, and hypothesis-sharpness
counterexamples complementing
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LinnikEquidistribution`.

## Main declarations

- **Conditional corollaries**: `Dynamics.oh_det_levelSet_ratio_equidistribution`,
  `Dynamics.oh_det_neg_levelSet_equidistribution`,
  `Dynamics.oh_pfaffian_neg_levelSet_equidistribution`.
- **Positive & negative `IsNiceCompact` witnesses**: `Dynamics.isNiceCompact_singleton_one`,
  `Dynamics.not_isNiceCompact_closedBall`, `Dynamics.not_isNiceCompact_levelSet_fin_two`.
- **Base cases & small-rank predicate witnesses**: `Dynamics.detLevelCount_one_singleton_one`,
  `Dynamics.isDetHardyLittlewoodSystem_one`, `Dynamics.isPfaffianHardyLittlewoodSystem_one`,
  `Dynamics.hasPosDefLevelEquidistribution_one`, `Dynamics.hasSymIndefiniteEquidistribution_one`.
- **Orbit inhabitation & sharpness**: `Dynamics.infinite_int_det_one_fin_two`,
  `Dynamics.symSignature_diagonal`, `Dynamics.symOrbit_eq_empty_of_odd_neg_index`,
  `Dynamics.symNegOrbit_eq_empty_of_even_neg_index`, `Dynamics.symOrbit_three_one_two_nonempty`,
  `Dynamics.symNegOrbit_two_one_one_nonempty`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Pointwise

namespace Dynamics

/-! ### 1. Conditional Ratio and Negative-Level Equidistribution Theorems -/

section Corollaries

private lemma coneInterval_image_linearEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ₗ[ℝ] E) (a b : ℝ) (Ω : Set E) :
    e '' coneInterval a b Ω = coneInterval a b (e '' Ω) := by
  ext v; simp only [mem_image, mem_coneInterval]
  exact ⟨fun ⟨_, ⟨t, ht, ω, hω, rfl⟩, hv⟩ ↦ ⟨t, ht, e ω, ⟨ω, hω, rfl⟩, hv ▸ map_smul e t ω⟩,
    fun ⟨t, ht, _, ⟨ω, hω, rfl⟩, hv⟩ ↦ ⟨t • ω, ⟨t, ht, ω, hω, rfl⟩, hv ▸ map_smul e t ω⟩⟩

private lemma neg_involution_transport {L E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (cast : L → E) (P : L → ℤ) (F : E → ℝ) (eL : L ≃ L) (e : E ≃ₗ[ℝ] E)
    (he : ∀ x, e (e x) = x) (heL : ∀ a, eL (eL a) = a) (hcomm : ∀ a, cast (eL a) = e (cast a))
    (hnegP : ∀ a, P (eL a) = -P a) (hFe : ∀ x, F (e x) = -F x)
    {d : ℕ} {Ω : Set E} (hΩ : IsNiceCompact (fun x ↦ -F x) Ω) :
    IsNiceCompact F (e '' Ω) ∧
    batemanHornMeasure d (e '' Ω) = batemanHornMeasure d Ω ∧
    ∀ (m : ℤ) (r : ℝ),
      Set.ncard {a : L | P a = -m ∧ cast a ∈ coneInterval 0 r Ω} =
        Set.ncard {a : L | P a = m ∧ cast a ∈ coneInterval 0 r (e '' Ω)} := by
  obtain ⟨hΩc, hΩsub, hΩfront⟩ := (isNiceCompact_iff _ _).mp hΩ
  have hvol : ∀ s : Set E, volume (e '' s) = volume s := fun s ↦ by
    have hdet2 : e.toLinearMap.det ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, show e.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext he, LinearMap.det_id]
    have habs : |e.toLinearMap.det| = 1 := by rcases sq_eq_one_iff.mp hdet2 with h | h <;> simp [h]
    rw [volume_image_linearEquiv, habs, ENNReal.ofReal_one, one_mul]
  have Ce : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hto : ∀ x : levelSet (fun x ↦ -F x) 1, e x.1 ∈ levelSet F 1 := fun x ↦ by
    have h1 : -F x.1 = 1 := x.2; change F (e x.1) = 1; rw [hFe]; linarith
  have hinv : ∀ y : levelSet F 1, e y.1 ∈ levelSet (fun x ↦ -F x) 1 := fun y ↦ by
    have h1 : F y.1 = 1 := y.2; change -F (e y.1) = 1; rw [hFe, neg_neg]; exact h1
  let hlevel : levelSet (fun x ↦ -F x) 1 ≃ₜ levelSet F 1 :=
    { toFun := fun x ↦ ⟨e x.1, hto x⟩, invFun := fun y ↦ ⟨e y.1, hinv y⟩,
      left_inv := fun x ↦ Subtype.ext (he x.1), right_inv := fun y ↦ Subtype.ext (he y.1),
      continuous_toFun := (Ce.comp continuous_subtype_val).subtype_mk hto,
      continuous_invFun := (Ce.comp continuous_subtype_val).subtype_mk hinv }
  refine ⟨(isNiceCompact_iff _ _).mpr ⟨hΩc.image Ce, fun _ ⟨ω, hω, h⟩ ↦ h ▸ hto ⟨ω, hΩsub hω⟩, ?_⟩,
    by rw [batemanHornMeasure_def, batemanHornMeasure_def, ← coneInterval_image_linearEquiv e,
      hvol],
    fun m r ↦ ?_⟩
  · have hpre : (Subtype.val ⁻¹' (e '' Ω) : Set (levelSet F 1)) =
        hlevel '' (Subtype.val ⁻¹' Ω : Set (levelSet (fun x ↦ -F x) 1)) := by
      ext y; simp only [mem_preimage, mem_image]
      exact ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨⟨ω, hΩsub hω⟩, hω, Subtype.ext hy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, congrArg Subtype.val hxy⟩⟩
    have hfront : Subtype.val '' frontier ((Subtype.val ⁻¹' (e '' Ω)) : Set (levelSet F 1)) =
        e '' (Subtype.val '' frontier ((Subtype.val ⁻¹' Ω) : Set (levelSet (fun x ↦ -F x) 1))) := by
      rw [hpre, ← hlevel.image_frontier]; ext v; simp only [mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hv⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, hv⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hv⟩ ↦ ⟨hlevel x, ⟨x, hx, rfl⟩, hv⟩⟩
    rw [hfront, ← coneInterval_image_linearEquiv e, hvol, hΩfront]
  · have himg : {a : L | P a = m ∧ cast a ∈ coneInterval 0 r (e '' Ω)} =
        eL '' {a : L | P a = -m ∧ cast a ∈ coneInterval 0 r Ω} := by
      ext b; simp only [Set.mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨hbP, hbmem⟩ ↦ ⟨eL b, ⟨by rw [hnegP, hbP], ?_⟩, heL b⟩,
        fun ⟨a, ⟨haP, hamem⟩, hab⟩ ↦ hab ▸ ⟨by rw [hnegP, haP, neg_neg], by
          rw [hcomm, ← coneInterval_image_linearEquiv e]; exact ⟨cast a, hamem, rfl⟩⟩⟩
      rw [hcomm]; rw [← coneInterval_image_linearEquiv e] at hbmem
      rcases hbmem with ⟨w, hw, hwe⟩; rwa [← hwe, he]
    rw [himg, Set.ncard_image_of_injective _ eL.injective]

private def signDiag (n : ℕ) (R : Type*) [CommRing R] [NeZero n] : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (Function.update (fun _ : Fin n ↦ (1 : R)) 0 (-1))

private lemma signDiag_mul_self (n : ℕ) (R : Type*) [CommRing R] [NeZero n] :
    signDiag n R * signDiag n R = 1 := by
  unfold signDiag; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]

private lemma det_signDiag (n : ℕ) (R : Type*) [CommRing R] [NeZero n] :
    (signDiag n R).det = -1 := by
  unfold signDiag
  rw [Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin n)
    (fun _ _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp

private lemma map_signDiag (n : ℕ) [NeZero n] :
    (signDiag n ℤ).map (Int.castRingHom ℝ) = signDiag n ℝ := by
  ext i j; simp only [signDiag, Matrix.map_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i = 0 <;> simp [hi]
  · simp [hij]

/-- **Ratio equidistribution for the determinant on `Mat_n`.** Assuming
`IsDetHardyLittlewoodSystem n`, for nice compact `Ω₁, Ω₂ ⊆ SL_n(ℝ)` with positive Bateman–Horn
measure (and `detSingularSeries n m ≠ 0` eventually),
`detLevelCount n m Ω₁ / detLevelCount n m Ω₂ → μ_∞(Ω₁) / μ_∞(Ω₂)`. -/
theorem oh_det_levelSet_ratio_equidistribution
    {n : ℕ} (hHL : IsDetHardyLittlewoodSystem n) {Ω₁ Ω₂ : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hΩ₁ : IsNiceCompact (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.det) Ω₁)
    (hΩ₂ : IsNiceCompact (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.det) Ω₂)
    (hμ₁ : 0 < batemanHornMeasure n Ω₁) (hμ₂ : 0 < batemanHornMeasure n Ω₂)
    (hS : ∀ᶠ m : ℕ in atTop, detSingularSeries n m ≠ 0) :
    Tendsto (fun m : ℕ ↦ (detLevelCount n m Ω₁ : ℝ) / (detLevelCount n m Ω₂ : ℝ))
      atTop (nhds (batemanHornMeasure n Ω₁ / batemanHornMeasure n Ω₂)) := by
  have hdiv := (hHL hΩ₁ hμ₁).div (hHL hΩ₂ hμ₂)
  have hconst : (fun m : ℕ ↦
      (batemanHornMeasure n Ω₁ * (m : ℝ) ^ (n - 1 : ℕ) * detSingularSeries n m) /
        (batemanHornMeasure n Ω₂ * (m : ℝ) ^ (n - 1 : ℕ) * detSingularSeries n m)) =ᶠ[atTop]
      fun _ ↦ batemanHornMeasure n Ω₁ / batemanHornMeasure n Ω₂ := by
    filter_upwards [eventually_gt_atTop 0, hS] with m hm hSm
    have hm' : ((m : ℝ) ^ (n - 1 : ℕ)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
    field_simp [hμ₂.ne', hm', hSm]
  exact (Asymptotics.isEquivalent_const_iff_tendsto (div_ne_zero hμ₁.ne' hμ₂.ne')).mp
    (hdiv.trans hconst.isEquivalent)

private def negFirstRowMat (n : ℕ) (R : Type*) [CommRing R] [NeZero n] :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun A := signDiag n R * A
  map_add' A B := Matrix.mul_add _ A B
  map_smul' c A := Matrix.mul_smul _ c A
  invFun A := signDiag n R * A
  left_inv A := by simp only [← Matrix.mul_assoc, signDiag_mul_self, Matrix.one_mul]
  right_inv A := by simp only [← Matrix.mul_assoc, signDiag_mul_self, Matrix.one_mul]

/-- **Linnik equidistribution for negative determinants on `Mat_n`.** For `n ≥ 1`, assuming
`IsDetHardyLittlewoodSystem n`, for nice compact `Ω ⊆ {X ∈ Mat_n(ℝ) : det X = -1}` with
`0 < batemanHornMeasure n Ω`, `detNegLevelCount n m Ω ~ μ_∞(Ω) · m^(n - 1) · 𝔖_m` as `m → ∞`. -/
theorem oh_det_neg_levelSet_equidistribution
    {n : ℕ} (hn : 1 ≤ n) (hHL : IsDetHardyLittlewoodSystem n)
    {Ω : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hΩ : IsNiceCompact (fun X : Matrix (Fin n) (Fin n) ℝ ↦ -X.det) Ω)
    (hμ : 0 < batemanHornMeasure n Ω) :
    (fun m : ℕ ↦ (detNegLevelCount n m Ω : ℝ)) ~[atTop]
      (fun m : ℕ ↦ batemanHornMeasure n Ω * (m : ℝ) ^ (n - 1 : ℕ) * detSingularSeries n m) := by
  have : NeZero n := ⟨by omega⟩
  have hdet : ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      (negFirstRowMat n R A).det = -A.det := fun R _ A ↦ by
    change (signDiag n R * A).det = -A.det; rw [Matrix.det_mul, det_signDiag, neg_one_mul]
  obtain ⟨hΩ', hμ', hcount⟩ := neg_involution_transport (d := n)
    (Matrix.map · (Int.castRingHom ℝ)) Matrix.det Matrix.det
    (negFirstRowMat n ℤ).toEquiv (negFirstRowMat n ℝ) (negFirstRowMat n ℝ).left_inv
    (negFirstRowMat n ℤ).left_inv
    (fun A ↦ by
      change (signDiag n ℤ * A).map (Int.castRingHom ℝ) = signDiag n ℝ * A.map (Int.castRingHom ℝ)
      rw [Matrix.map_mul, map_signDiag])
    (hdet ℤ) (hdet ℝ) hΩ
  simpa only [detNegLevelCount_def, detLevelCount_def, hcount, hμ'] using
    hHL hΩ' (hμ'.symm ▸ hμ)

private lemma signDiag_transpose (n : ℕ) (R : Type*) [CommRing R] [NeZero n] :
    (signDiag n R)ᵀ = signDiag n R := Matrix.diagonal_transpose _

private def negFirstRowSkew (n : ℕ) (R : Type*) [CommRing R] [NeZero (2 * n)] :
    SkewSubmodule n R ≃ₗ[R] SkewSubmodule n R where
  toFun A := ⟨(signDiag (2 * n) R)ᵀ * A.1 * signDiag (2 * n) R,
    Matrix.transpose_transpose_mul_mul_of_isAlt A.2.1 _,
    Matrix.diag_transpose_mul_mul_of_isAlt A.2.1 A.2.2 _⟩
  map_add' A B := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c A := Subtype.ext (by simp)
  invFun A := ⟨(signDiag (2 * n) R)ᵀ * A.1 * signDiag (2 * n) R,
    Matrix.transpose_transpose_mul_mul_of_isAlt A.2.1 _,
    Matrix.diag_transpose_mul_mul_of_isAlt A.2.1 A.2.2 _⟩
  left_inv A := Subtype.ext (by
    dsimp only; rw [signDiag_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      signDiag_mul_self, Matrix.one_mul, Matrix.mul_assoc, signDiag_mul_self, Matrix.mul_one])
  right_inv A := Subtype.ext (by
    dsimp only; rw [signDiag_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      signDiag_mul_self, Matrix.one_mul, Matrix.mul_assoc, signDiag_mul_self, Matrix.mul_one])

/-- **Linnik equidistribution for negative Pfaffians on `Skew_{2n}`.** For `n ≥ 1`, assuming
`IsPfaffianHardyLittlewoodSystem n`, for nice compact `Ω ⊆ {X ∈ Skew_{2n}(ℝ) : Pf(X) = -1}`
with `0 < batemanHornMeasure n Ω`,
`pfaffianNegLevelCount n m Ω ~ μ_∞(Ω) · m^(2n - 2) · 𝔖_m` as `m → ∞`. -/
theorem oh_pfaffian_neg_levelSet_equidistribution
    {n : ℕ} (hn : 1 ≤ n) (hHL : IsPfaffianHardyLittlewoodSystem n)
    {Ω : Set (SkewSubmodule n ℝ)}
    (hΩ : IsNiceCompact (fun X : SkewSubmodule n ℝ ↦ -X.1.pfaffian) Ω)
    (hμ : 0 < batemanHornMeasure n Ω) :
    (fun m : ℕ ↦ (pfaffianNegLevelCount n m Ω : ℝ)) ~[atTop]
      (fun m : ℕ ↦
        batemanHornMeasure n Ω * (m : ℝ) ^ (2 * n - 2 : ℕ) * pfaffianSingularSeries n m) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hpf : ∀ (R : Type) [CommRing R] (A : SkewSubmodule n R),
      (negFirstRowSkew n R A).1.pfaffian = -A.1.pfaffian := fun R _ A ↦ by
    change ((signDiag (2 * n) R)ᵀ * A.1 * signDiag (2 * n) R).pfaffian = -A.1.pfaffian
    rw [Matrix.pfaffian_transpose_mul_mul A.2.1 A.2.2, det_signDiag, neg_one_mul]
  obtain ⟨hΩ', hμ', hcount⟩ := neg_involution_transport (d := n)
    skewIntCast (fun A : SkewSubmodule n ℤ ↦ A.1.pfaffian)
    (fun X : SkewSubmodule n ℝ ↦ X.1.pfaffian)
    (negFirstRowSkew n ℤ).toEquiv (negFirstRowSkew n ℝ) (negFirstRowSkew n ℝ).left_inv
    (negFirstRowSkew n ℤ).left_inv
    (fun A ↦ Subtype.ext <| by
      change (((signDiag (2 * n) ℤ)ᵀ * A.1 * signDiag (2 * n) ℤ).map (Int.castRingHom ℝ)) =
        (signDiag (2 * n) ℝ)ᵀ * A.1.map (Int.castRingHom ℝ) * signDiag (2 * n) ℝ
      rw [signDiag_transpose, signDiag_transpose, Matrix.map_mul, Matrix.map_mul, map_signDiag])
    (hpf ℤ) (hpf ℝ) hΩ
  simpa only [pfaffianNegLevelCount_def, pfaffianLevelCount_def, hcount, hμ'] using
    hHL hΩ' (hμ'.symm ▸ hμ)

end Corollaries

/-! ### 2. Base Cases (under standard Lean axioms), Non-Vacuity Witnesses, and Hypothesis Sharpness
-/

section BaseCasesAndSharpness

private lemma batemanHornMeasure_one_of_coordEquiv
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [MeasureSpace E] [BorelSpace E] [Fintype ι] (hcard : Fintype.card ι = 1) (i₀ : ι)
    (e : E ≃ₗ[ℝ] (ι → ℝ)) (hvol : (volume : Measure E) = Measure.map e.symm volume)
    (x₀ : E) (hx₀ : e x₀ = fun _ ↦ 1) :
    batemanHornMeasure 1 {x₀} = 1 := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard
  have huniq : ∀ i : ι, i = i₀ := fun i ↦ (hx i).trans (hx i₀).symm
  rw [batemanHornMeasure_def, e.finrank_eq, Module.finrank_pi, hcard]
  have himg : e.symm ⁻¹' coneInterval 0 1 ({x₀} : Set E) =
      Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    ext b; simp only [mem_preimage, mem_coneInterval, mem_singleton_iff, Set.mem_pi, mem_univ,
      true_implies, mem_Icc]
    constructor
    · rintro ⟨t, ht, _, rfl, hv⟩ i
      have hbi := congrFun (congrArg e hv) i₀
      rw [e.apply_symm_apply, map_smul, hx₀, Pi.smul_apply, smul_eq_mul, mul_one] at hbi
      rw [huniq i, hbi]; exact ht
    · intro hb
      refine ⟨b i₀, hb i₀, x₀, rfl, e.injective ?_⟩
      ext i; rw [huniq i, e.apply_symm_apply, map_smul, hx₀]; simp
  have hcomp : IsCompact (coneInterval 0 1 ({x₀} : Set E)) := by
    have heq : coneInterval 0 1 ({x₀} : Set E) = (fun t : ℝ ↦ t • x₀) '' Set.Icc 0 1 := by
      ext v; simp only [mem_coneInterval, mem_singleton_iff, mem_image]
      exact ⟨fun ⟨t, ht, _, rfl, hv⟩ ↦ ⟨t, ht, hv.symm⟩,
        fun ⟨t, ht, hv⟩ ↦ ⟨t, ht, x₀, rfl, hv.symm⟩⟩
    rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hes : Measurable (e.symm : (ι → ℝ) → E) :=
    (LinearMap.continuous_of_finiteDimensional (e.symm.toLinearMap)).measurable
  have hmeas : (volume : Measure E) (coneInterval 0 1 ({x₀} : Set E)) = 1 := by
    conv_lhs => rw [hvol]
    rw [Measure.map_apply hes hcomp.isClosed.measurableSet, himg]
    change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.pi_pi, Finset.prod_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
      (fun h ↦ absurd (Finset.mem_univ i₀) h), Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [hmeas]; norm_num

private lemma singleton_of_subset_singleton_of_batemanHorn_pos
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
    {d : ℕ} {x₀ : E} {Ω : Set E} (hsub : Ω ⊆ {x₀}) (hpos : 0 < batemanHornMeasure d Ω) :
    Ω = {x₀} := by
  rcases Set.subset_singleton_iff_eq.mp hsub with rfl | h
  · have h0 : coneInterval 0 1 (∅ : Set E) = ∅ := by ext; simp
    rw [batemanHornMeasure_def, h0, measure_empty, ENNReal.toReal_zero, mul_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact h

/-- **Positive `[Nontrivial]` witness for `IsNiceCompact`.** The singleton `{1}` in `Mat_1(ℝ)`
is nice compact for `det`. -/
theorem isNiceCompact_singleton_one :
    IsNiceCompact (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X.det)
      {(1 : Matrix (Fin 1) (Fin 1) ℝ)} := by
  rw [isNiceCompact_iff]
  refine ⟨isCompact_singleton, fun X hX ↦ ?_, ?_⟩
  · rw [mem_singleton_iff.mp hX, mem_levelSet, Matrix.det_one]
  · have hpre : (Subtype.val ⁻¹' {(1 : Matrix (Fin 1) (Fin 1) ℝ)} :
        Set (levelSet (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X.det) 1)) = Set.univ := by
      ext ⟨X, hX⟩; simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      ext i j; fin_cases i; fin_cases j
      change X 0 0 = 1; simpa [Matrix.det_fin_one] using hX
    rw [hpre, frontier_univ, image_empty]
    have hcone : coneInterval 0 1 (∅ : Set (Matrix (Fin 1) (Fin 1) ℝ)) = ∅ := by ext; simp
    rw [hcone, measure_empty]

/-- **Negative `[Nontrivial]` witness for `IsNiceCompact`.** The closed unit cube
`{X | ∀ i j, |X i j| ≤ 1}` in `Mat_1(ℝ)` is not nice compact for `det` since it contains `0`,
where `det 0 = 0 ≠ 1`. -/
theorem not_isNiceCompact_closedBall :
    ¬ IsNiceCompact (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X.det)
      {X : Matrix (Fin 1) (Fin 1) ℝ | ∀ i j, |X i j| ≤ 1} := by
  intro h
  have hsub := ((isNiceCompact_iff _ _).mp h).2.1
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈
      levelSet (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X.det) 1 :=
    hsub (fun _ _ ↦ by simp)
  simp at h0

/-- **Negative `[Nontrivial]` witness for `IsNiceCompact` inside `SL_2(ℝ)`.** The full level set
`{det = 1}` in `Mat_2(ℝ)` is unbounded (containing arbitrarily large unipotent shears) and hence
not nice compact. -/
theorem not_isNiceCompact_levelSet_fin_two :
    ¬ IsNiceCompact (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X.det)
      (levelSet (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X.det) 1) := by
  intro h
  have hbdd : BddAbove ((fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) ''
      (levelSet (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X.det) 1)) :=
    (((isNiceCompact_iff _ _).mp h).1.image
      ((continuous_apply 1).comp (continuous_apply 0))).bddAbove
  obtain ⟨R, hR⟩ := hbdd
  let k : ℤ := ⌈R⌉ + 1
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then (k : ℝ) else 0
  have hA : A ∈ levelSet (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X.det) 1 := by
    simp [A, Matrix.det_fin_two]
  have hle : (k : ℝ) ≤ R := hR ⟨A, hA, by simp [A]⟩
  have hk : R < (k : ℝ) := by
    have : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    simp only [k, Int.cast_add, Int.cast_one]
    linarith
  linarith

/-- **standard Lean axioms `n = 1` base case for `detLevelCount`.** For every `m : ℕ`, there is
a unique
`1 × 1` integer matrix of determinant `m` in `[0, m] · {1}`, namely `m • 1`. -/
theorem detLevelCount_one_singleton_one (m : ℕ) :
    detLevelCount 1 m {(1 : Matrix (Fin 1) (Fin 1) ℝ)} = 1 := by
  rw [detLevelCount_def]
  have hset : {A : Matrix (Fin 1) (Fin 1) ℤ |
      A.det = (m : ℤ) ∧
        A.map (Int.castRingHom ℝ) ∈
          coneInterval 0 ((m : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹) {(1 : Matrix (Fin 1) (Fin 1) ℝ)}} =
      {Matrix.of fun _ _ ↦ (m : ℤ)} := by
    ext A
    simp only [Set.mem_ofPred_eq, mem_coneInterval, mem_singleton_iff, mem_Icc, Matrix.det_fin_one,
      Nat.cast_one, inv_one, Real.rpow_one]
    constructor
    · rintro ⟨hdet, _⟩; ext i j; fin_cases i; fin_cases j; exact hdet
    · rintro rfl; refine ⟨rfl, (m : ℝ), ⟨Nat.cast_nonneg m, le_rfl⟩, 1, rfl, ?_⟩
      ext i j; fin_cases i; fin_cases j; simp
  rw [hset, Set.ncard_singleton]

private lemma detSingularSeries_one (m : ℕ) : detSingularSeries 1 m = 1 := by
  rw [detSingularSeries_def]
  have hloc (q : Nat.Primes) : detLocalDensity 1 q m = 1 := by
    rw [detLocalDensity_def]
    have hcard (k : ℕ) :
        Nat.card {X : Matrix (Fin 1) (Fin 1) (ZMod (q.1 ^ k)) // X.det = (m : ZMod (q.1 ^ k))} =
          1 := by
      refine Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ Subtype.ext ?_⟩,
         ⟨⟨Matrix.of fun _ _ ↦ (m : ZMod (q.1 ^ k)), by simp⟩⟩⟩
      ext i j; fin_cases i; fin_cases j
      have hX0 : X 0 0 = (m : ZMod (q.1 ^ k)) := by simpa [Matrix.det_fin_one] using hX
      have hY0 : Y 0 0 = (m : ZMod (q.1 ^ k)) := by simpa [Matrix.det_fin_one] using hY
      exact hX0.trans hY0.symm
    have hfun : (fun k : ℕ ↦ (Nat.card
        {X : Matrix (Fin 1) (Fin 1) (ZMod (q.1 ^ k)) // X.det = (m : ZMod (q.1 ^ k))} : ℝ) /
        ((q.1 : ℝ) ^ (k * (1 ^ 2 - 1)))) = fun _ ↦ 1 := by
      funext k; rw [hcard k]; simp
    rw [hfun]; exact tendsto_const_nhds.limUnder_eq
  simp [hloc]

/-- **standard Lean axioms `n = 1` positive witness for `IsDetHardyLittlewoodSystem`.** On
`Mat_1(ℝ)`,
`{det = 1} = {1}`, `detLevelCount 1 m {1} = 1`, `μ_∞({1}) = 1`, and `𝔖_m = 1` for all `m`. -/
theorem isDetHardyLittlewoodSystem_one : IsDetHardyLittlewoodSystem 1 := by
  rw [isDetHardyLittlewoodSystem_iff]
  intro Ω hΩ hμ
  have hsub : Ω ⊆ {(1 : Matrix (Fin 1) (Fin 1) ℝ)} := fun X hX ↦ by
    have h1 : X.det = 1 := ((isNiceCompact_iff _ _).mp hΩ).2.1 hX
    rw [mem_singleton_iff]; ext i j; fin_cases i; fin_cases j
    change X 0 0 = 1; simpa [Matrix.det_fin_one] using h1
  obtain rfl := singleton_of_subset_singleton_of_batemanHorn_pos hsub hμ
  have hcard : Fintype.card (Fin 1 × Fin 1) = 1 := by simp
  have hmeas : batemanHornMeasure 1 {(1 : Matrix (Fin 1) (Fin 1) ℝ)} = 1 :=
    batemanHornMeasure_one_of_coordEquiv hcard (0, 0) (matCoordEquiv 1 ℝ) (matVolume_def 1) 1
      (by ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [matCoordEquiv_apply])
  simp only [detLevelCount_one_singleton_one, Nat.cast_one, hmeas, Nat.sub_self, pow_zero,
    detSingularSeries_one, mul_one]
  exact Asymptotics.IsEquivalent.refl

/-- **standard Lean axioms `n = 1` positive witness for `IsPfaffianHardyLittlewoodSystem`.** On
`Skew_2(ℝ)`, `Pf(X) = X_{01}`, so `{Pf = 1}` is a singleton of cone measure `1`, with
`pfaffianLevelCount 1 m = 1` and `pfaffianSingularSeries 1 m = 1`. -/
theorem isPfaffianHardyLittlewoodSystem_one : IsPfaffianHardyLittlewoodSystem 1 := by
  rw [isPfaffianHardyLittlewoodSystem_iff]
  intro Ω hΩ hμ
  let J₁ : SkewSubmodule 1 ℝ := (skewCoordEquiv 1 ℝ).symm (fun _ ↦ 1)
  have hJ₁_apply : J₁.1 0 1 = 1 := by
    change Matrix.ofStrictUpper (fun _ ↦ (1 : ℝ)) 0 1 = 1
    exact Matrix.ofStrictUpper_apply_of_lt _ (p := ⟨(0, 1), by decide⟩)
  have hpf_eq : ∀ {R : Type} [CommRing R] (A : SkewSubmodule 1 R), A.1.pfaffian = A.1 0 1 :=
    fun A ↦ Matrix.pfaffian_fin_two A.1
  let p₀ : {p : Fin (2 * 1) × Fin (2 * 1) // p.1 < p.2} := ⟨(0, 1), by decide⟩
  have huniq : ∀ p : {p : Fin (2 * 1) × Fin (2 * 1) // p.1 < p.2}, p = p₀ := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hcard : Fintype.card {p : Fin (2 * 1) × Fin (2 * 1) // p.1 < p.2} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨p₀, huniq⟩
  have hsub : Ω ⊆ {J₁} := fun X hX ↦ by
    have h1 : X.1.pfaffian = 1 := ((isNiceCompact_iff _ _).mp hΩ).2.1 hX
    rw [hpf_eq X] at h1
    rw [mem_singleton_iff]
    apply (skewCoordEquiv 1 ℝ).injective; ext p
    rw [huniq p]
    change X.1 0 1 = J₁.1 0 1
    rw [h1, hJ₁_apply]
  obtain rfl := singleton_of_subset_singleton_of_batemanHorn_pos hsub hμ
  have hmeas : batemanHornMeasure 1 {J₁} = 1 :=
    batemanHornMeasure_one_of_coordEquiv hcard p₀ (skewCoordEquiv 1 ℝ) (skewVolume_def 1) J₁
      (by simp [J₁])
  have hcount (m : ℕ) : pfaffianLevelCount 1 m {J₁} = 1 := by
    rw [pfaffianLevelCount_def]
    let Jm : SkewSubmodule 1 ℤ := (skewCoordEquiv 1 ℤ).symm (fun _ ↦ (m : ℤ))
    have hJm_apply : Jm.1 0 1 = (m : ℤ) := by
      change Matrix.ofStrictUpper (fun _ ↦ (m : ℤ)) 0 1 = (m : ℤ)
      exact Matrix.ofStrictUpper_apply_of_lt _ (p := ⟨(0, 1), by decide⟩)
    have hset : {A : SkewSubmodule 1 ℤ |
        A.1.pfaffian = (m : ℤ) ∧
          skewIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹) {J₁}} = {Jm} := by
      ext A; simp only [Set.mem_ofPred_eq, mem_coneInterval, mem_singleton_iff, mem_Icc,
        Nat.cast_one, inv_one, Real.rpow_one]
      constructor
      · rintro ⟨hpf, _⟩
        rw [hpf_eq A] at hpf
        apply (skewCoordEquiv 1 ℤ).injective; ext p
        rw [huniq p]
        change A.1 0 1 = Jm.1 0 1
        rw [hpf, hJm_apply]
      · rintro rfl; refine ⟨by rw [hpf_eq Jm, hJm_apply], (m : ℝ), ⟨Nat.cast_nonneg m, le_rfl⟩,
          J₁, rfl, ?_⟩
        apply (skewCoordEquiv 1 ℝ).injective; ext p
        rw [huniq p]
        change ((skewIntCast Jm).1 0 1 : ℝ) = (m : ℝ) * J₁.1 0 1
        rw [coe_skewIntCast, Matrix.map_apply, eq_intCast, hJm_apply, hJ₁_apply, mul_one]
        simp
    rw [hset, Set.ncard_singleton]
  have hser (m : ℕ) : pfaffianSingularSeries 1 m = 1 := by
    rw [pfaffianSingularSeries_def]
    have hloc (q : Nat.Primes) : pfaffianLocalDensity 1 q m = 1 := by
      rw [pfaffianLocalDensity_def]
      have hcardk (k : ℕ) :
          Nat.card {X : SkewSubmodule 1 (ZMod (q.1 ^ k)) //
            X.1.pfaffian = (m : ZMod (q.1 ^ k))} = 1 := by
        let Jq : SkewSubmodule 1 (ZMod (q.1 ^ k)) :=
          (skewCoordEquiv 1 (ZMod (q.1 ^ k))).symm (fun _ ↦ (m : ZMod (q.1 ^ k)))
        have hJq_apply : Jq.1 0 1 = (m : ZMod (q.1 ^ k)) := by
          change Matrix.ofStrictUpper (fun _ ↦ (m : ZMod (q.1 ^ k))) 0 1 = (m : ZMod (q.1 ^ k))
          exact Matrix.ofStrictUpper_apply_of_lt _ (p := ⟨(0, 1), by decide⟩)
        refine Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ Subtype.ext ?_⟩,
            ⟨⟨Jq, by rw [hpf_eq Jq]; exact hJq_apply⟩⟩⟩
        apply (skewCoordEquiv 1 (ZMod (q.1 ^ k))).injective; ext p
        rw [huniq p]
        rw [hpf_eq X] at hX; rw [hpf_eq Y] at hY
        change X.1 0 1 = Y.1 0 1
        exact hX.trans hY.symm
      have hfun : (fun k : ℕ ↦ (Nat.card
          {X : SkewSubmodule 1 (ZMod (q.1 ^ k)) // X.1.pfaffian = (m : ZMod (q.1 ^ k))} : ℝ) /
          ((q.1 : ℝ) ^ (k * (2 * 1 ^ 2 - 1 - 1)))) = fun _ ↦ 1 := by
        funext k; rw [hcardk k]; simp
      rw [hfun]; exact tendsto_const_nhds.limUnder_eq
    simp [hloc]
  simp only [hcount, Nat.cast_one, hmeas, show 2 * 1 - 2 = 0 by decide, pow_zero, hser, mul_one]
  exact Asymptotics.IsEquivalent.refl

private noncomputable def rankOneLattice (m : ℕ) :
    TauCeti.IntegralLattice (Fin 1 → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 1))
    (Matrix.of fun _ _ ↦ (m : ℤ)) (Matrix.IsSymm.ext fun _ _ ↦ rfl)

private lemma posDefDetProperClassCount_one_of_pos {m : ℕ} (hm : 0 < m) :
    posDefDetProperClassCount 1 m = 1 := by
  rw [posDefDetProperClassCount_def]
  have hr (L : TauCeti.IntegralLattice (Fin 1 → ℚ)) : Module.finrank ℤ L = 1 := by
    rw [L.finrank_carrier, Module.finrank_pi, Fintype.card_fin]
  have hdet_r : (rankOneLattice m).determinant = (m : ℤ) := by
    change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 1))
      (Matrix.of fun _ _ ↦ (m : ℤ)) _).determinant = (m : ℤ)
    rw [TauCeti.IntegralLattice.determinant_ofGramMatrix, Matrix.det_unique]; rfl
  have hpos_r : (rankOneLattice m).IsPosDef := by
    change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 1))
      (Matrix.of fun _ _ ↦ (m : ℤ)) _).IsPosDef
    rw [TauCeti.IntegralLattice.isPosDef_ofGramMatrix_iff, Matrix.posDef_fin_one_iff]
    simp [hm]
  have hset : {c : TauCeti.IntegralLattice.ProperIsometryQuotient (Fin 1 → ℚ) |
      c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)} =
      {(rankOneLattice m).properIsometryClass} := by
    ext c; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨-, hdet⟩
      obtain ⟨e⟩ := TauCeti.IntegralLattice.nonempty_isometry_of_finrank_le_one
        ((hr c.out).trans (hr (rankOneLattice m)).symm) (hr c.out).le (by rw [hdet, hdet_r])
      have hmem : c.out.properIsometryClass ∈ (rankOneLattice m).genusProperClasses :=
        TauCeti.IntegralLattice.properIsometryClass_mem_genusProperClasses_iff.mpr
          e.sameGenus.symm
      rw [TauCeti.IntegralLattice.genusProperClasses_eq_singleton_of_finrank_le_one
        (hr (rankOneLattice m)).le, mem_singleton_iff,
        TauCeti.IntegralLattice.properIsometryClass_out] at hmem
      exact hmem
    · rintro rfl
      obtain ⟨e, -⟩ := TauCeti.IntegralLattice.properIsometryClass_eq_properIsometryClass_iff.mp
        (TauCeti.IntegralLattice.properIsometryClass_out (rankOneLattice m).properIsometryClass)
      exact ⟨e.isPosDef_iff.mpr hpos_r, by rw [e.determinant_eq, hdet_r]⟩
  rw [hset, Set.ncard_singleton]

/-- **standard Lean axioms `n = 1` positive witness for `HasPosDefLevelEquidistribution`.** On
`Sym_1(ℝ)`,
`𝒪_{1,0} = {(1)}`, `symLevelCount 1 m {(1)} = 1`, `posDefDetProperClassCount 1 m = 1` for
`m ≥ 1`, and the limit constant `π^(1/2) · Γ(1/2)⁻¹ · 1` equals `1`. -/
theorem hasPosDefLevelEquidistribution_one : HasPosDefLevelEquidistribution 1 := by
  rw [hasPosDefLevelEquidistribution_iff]
  intro Ω hΩ hΩsub hμ
  let I₁ : SymSubmodule 1 ℝ := ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.isSymm_one⟩
  have hsub : Ω ⊆ {I₁} := fun X hX ↦ by
    have h1 := (mem_symOrbit_iff.mp (hΩsub hX)).1
    rw [mem_singleton_iff]; apply Subtype.ext
    ext i j; fin_cases i; fin_cases j
    change X.1 0 0 = 1; simpa [Matrix.det_fin_one] using h1
  obtain rfl := singleton_of_subset_singleton_of_batemanHorn_pos hsub hμ
  let p₀ : {p : Fin 1 × Fin 1 // p.1 ≤ p.2} := ⟨(0, 0), le_rfl⟩
  have huniq : ∀ p : {p : Fin 1 × Fin 1 // p.1 ≤ p.2}, p = p₀ := by
    rintro ⟨⟨i, j⟩, _⟩
    exact Subtype.ext <| Prod.ext (Fin.fin_one_eq_zero i) (Fin.fin_one_eq_zero j)
  have hcard : Fintype.card {p : Fin 1 × Fin 1 // p.1 ≤ p.2} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨p₀, huniq⟩
  have hmeas : batemanHornMeasure 1 {I₁} = 1 :=
    batemanHornMeasure_one_of_coordEquiv hcard p₀ (symCoordEquiv 1 ℝ) (symVolume_def 1) I₁
      (by ext p; rw [huniq p]; change I₁.1 0 0 = 1; rfl)
  have hcount (m : ℕ) : symLevelCount 1 m {I₁} = 1 := by
    rw [symLevelCount_def]
    let Im : SymSubmodule 1 ℤ := ⟨Matrix.of fun _ _ ↦ (m : ℤ), funext fun _ ↦ rfl⟩
    have hset : {A : SymSubmodule 1 ℤ |
        A.1.det = (m : ℤ) ∧ symIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹) {I₁}} =
        {Im} := by
      ext A; simp only [Set.mem_ofPred_eq, mem_coneInterval, mem_singleton_iff, mem_Icc,
        Matrix.det_fin_one, Nat.cast_one, inv_one, Real.rpow_one]
      constructor
      · rintro ⟨hdet, _⟩; apply Subtype.ext; ext i j; fin_cases i; fin_cases j; exact hdet
      · rintro rfl; refine ⟨rfl, (m : ℝ), ⟨Nat.cast_nonneg m, le_rfl⟩, I₁, rfl, ?_⟩
        apply Subtype.ext; ext i j; fin_cases i; fin_cases j; simp [Im, I₁]
    rw [hset, Set.ncard_singleton]
  have hrhs :
      ((if Odd 1 then (1 : ℝ) else (1 / 2 : ℝ)) *
        Real.pi ^ (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) / 4) *
        (∏ j ∈ Finset.Icc (2 : ℕ) 1, (riemannZeta (j : ℂ)).re⁻¹) *
        (∏ k ∈ Finset.Icc (1 : ℕ) 1, (Real.Gamma ((k : ℝ) / 2))⁻¹) *
        batemanHornMeasure 1 {I₁}) = 1 := by
    have hodd : Odd 1 := by decide
    have hicc : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    have hite : (if Odd 1 then (1 : ℝ) else (1 / 2 : ℝ)) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hodd h
    rw [hite, hicc, Finset.prod_empty, Finset.Icc_self,
      Finset.prod_singleton, hmeas, Nat.cast_one, Real.Gamma_one_half_eq,
      show (1 : ℝ) * (1 + 1) / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  rw [hrhs]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [hcount m, posDefDetProperClassCount_one_of_pos hm]; norm_num

/-- **standard Lean axioms `n = 1` positive witness for `HasSymIndefiniteEquidistribution`.**
Since `n = 1`
admits no decomposition `p + q = 1` with `0 < p` and `0 < q`, both positive- and
negative-determinant indefinite clauses hold at rank `1`. -/
theorem hasSymIndefiniteEquidistribution_one : HasSymIndefiniteEquidistribution 1 := by
  rw [hasSymIndefiniteEquidistribution_iff]
  exact ⟨fun hpq hp hq _ ↦ by omega, fun hpq hp hq _ ↦ by omega⟩

/-- **Under standard Lean axioms, compactness-sharpness witness.** In `Mat_2(ℤ)`, `{det = 1}` is
infinite (witnessed
by upper-triangular unipotent shear matrices `I + k E_{0,1}`), demonstrating that compactness of
`Ω` in `IsDetHardyLittlewoodSystem` is essential. -/
theorem infinite_int_det_one_fin_two :
    {A : Matrix (Fin 2) (Fin 2) ℤ | A.det = 1}.Infinite := by
  let shear : ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun k ↦
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then k else 0
  refine Set.infinite_of_injective_forall_mem (f := shear) ?_ ?_
  · intro k₁ k₂ h
    have h01 := congrFun (congrFun (congrArg Matrix.of.symm h) 0) 1
    simpa [shear] using h01
  · intro k; simp [shear, Matrix.det_fin_two]

/-- **Diagonal inertia signature formula.** The inertia signature of a real diagonal matrix
`Matrix.diagonal d` equals `(card {i | 0 < d i}, card {i | d i < 0})`. -/
theorem symSignature_diagonal {n : ℕ} (d : Fin n → ℝ) :
    symSignature (Matrix.diagonal d) (Matrix.isSymm_diagonal d) =
      ((Finset.univ.filter fun i ↦ 0 < d i).card,
        (Finset.univ.filter fun i ↦ d i < 0).card) := by
  rw [symSignature_def]
  set hA := isHermitian_of_isSymm_real (Matrix.isSymm_diagonal d)
  have hroots : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map d Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    have h2 : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have h3 : (RCLike.ofReal ∘ hA.eigenvalues) = hA.eigenvalues := rfl
    rw [h3] at h1
    exact h1.symm.trans h2
  have hcount (P : ℝ → Prop) [DecidablePred P] :
      (Finset.univ.filter fun i ↦ P (hA.eigenvalues i)).card =
        (Finset.univ.filter fun i ↦ P (d i)).card := by
    have hfil := congrArg (Multiset.filter P) hroots
    simp only [Multiset.filter_map] at hfil
    have hcard := congrArg Multiset.card hfil
    simp only [Multiset.card_map] at hcard
    exact hcard
  exact Prod.ext (hcount (0 < ·)) (hcount (· < 0))

private lemma sym_det_pos_or_neg_of_signature {n p q : ℕ} {A : SymSubmodule n ℝ}
    (hpq : p + q = n) (hsig : symSignature A.1 (mem_symSubmodule_iff.mp A.2) = (p, q)) :
    (Even q → 0 < A.1.det) ∧ (Odd q → A.1.det < 0) := by
  rw [symSignature_def, Prod.mk.injEq] at hsig
  set hA : A.1.IsSymm := mem_symSubmodule_iff.mp A.2
  set ev := (isHermitian_of_isSymm_real hA).eigenvalues
  let P := Finset.univ.filter fun i : Fin n ↦ 0 < ev i
  let Q := Finset.univ.filter fun i : Fin n ↦ ev i < 0
  have hdisj : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have huniv : P ∪ Q = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hdisj, hsig.1, hsig.2, hpq, Fintype.card_fin]
  have hP_pos : 0 < ∏ i ∈ P, ev i := Finset.prod_pos fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hneg_pos : 0 < ∏ i ∈ Q, (-ev i) :=
    Finset.prod_pos fun _ hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2
  rw [Finset.prod_neg, hsig.2] at hneg_pos
  have hdet_eq : A.1.det = (∏ i ∈ P, ev i) * (∏ i ∈ Q, ev i) := by
    rw [(isHermitian_of_isSymm_real hA).det_eq_prod_eigenvalues, ← huniv,
      Finset.prod_union hdisj]; rfl
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rw [hq.neg_one_pow, one_mul] at hneg_pos
    rw [hdet_eq]; exact mul_pos hP_pos hneg_pos
  · rw [hq.neg_one_pow, neg_one_mul] at hneg_pos
    rw [hdet_eq]; exact mul_neg_of_pos_of_neg hP_pos (by linarith)

/-- **Under standard Lean axioms, parity-sharpness witness for positive-determinant indefinite
symmetric orbits.**
Whenever `p + q = n` and `q` is odd, `symOrbit n p q = ∅`, demonstrating that `Even q` in the
positive-determinant clause of `HasSymIndefiniteEquidistribution` is sharp. -/
theorem symOrbit_eq_empty_of_odd_neg_index {n p q : ℕ} (hpq : p + q = n) (hq : Odd q) :
    symOrbit n p q = ∅ := by
  ext A; simp only [mem_symOrbit_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hdet, hsig⟩
  have hneg := (sym_det_pos_or_neg_of_signature hpq hsig).2 hq
  linarith

/-- **Under standard Lean axioms, parity-sharpness witness for negative-determinant indefinite
symmetric orbits.**
Whenever `p + q = n` and `q` is even, `symNegOrbit n p q = ∅`, demonstrating that `Odd q` in the
negative-determinant clause of `HasSymIndefiniteEquidistribution` is sharp. -/
theorem symNegOrbit_eq_empty_of_even_neg_index {n p q : ℕ} (hpq : p + q = n) (hq : Even q) :
    symNegOrbit n p q = ∅ := by
  ext A; simp only [mem_symNegOrbit_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hdet, hsig⟩
  have hpos := (sym_det_pos_or_neg_of_signature hpq hsig).1 hq
  linarith

/-- **Under standard Lean axioms, non-vacuity witness for `symOrbit`.** The `3 × 3` diagonal
matrix `diag(1, -1, -1)`
lies in `symOrbit 3 1 2`, witnessing nonemptiness when `q` is even. -/
theorem symOrbit_three_one_two_nonempty : (symOrbit 3 1 2).Nonempty := by
  refine ⟨⟨Matrix.diagonal ![1, -1, -1], Matrix.isSymm_diagonal _⟩, ?_⟩
  rw [mem_symOrbit_iff, symSignature_diagonal]
  refine ⟨?_, ?_⟩
  · simp [Matrix.det_diagonal, Fin.prod_univ_three]
  · rw [Prod.mk.injEq]; simp only [Finset.card_filter, Fin.sum_univ_three]; norm_num

/-- **Under standard Lean axioms, non-vacuity witness for `symNegOrbit`.** The `2 × 2` diagonal
matrix `diag(1, -1)`
lies in `symNegOrbit 2 1 1`, witnessing nonemptiness when `q` is odd. -/
theorem symNegOrbit_two_one_one_nonempty : (symNegOrbit 2 1 1).Nonempty := by
  refine ⟨⟨Matrix.diagonal ![1, -1], Matrix.isSymm_diagonal _⟩, ?_⟩
  rw [mem_symNegOrbit_iff, symSignature_diagonal]
  refine ⟨?_, ?_⟩
  · simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · rw [Prod.mk.injEq]; simp only [Finset.card_filter, Fin.sum_univ_two]; norm_num

end BaseCasesAndSharpness

end Dynamics
