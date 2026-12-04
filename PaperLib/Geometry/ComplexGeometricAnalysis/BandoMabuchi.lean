/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.Complex.ChenDonaldsonSun
public import PaperLib.Geometry.Complex.FanoKStability.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.AubinEnergy
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ContinuityMethod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables

/-!
# Bando–Mabuchi Uniqueness of Fano Kähler–Einstein Metrics

Canonical pillar module for the Bando–Mabuchi uniqueness theorem (1987; Berman–Berndtsson 2017)
for positive-curvature Kähler–Einstein metrics on compact Fano manifolds, together with (Lean with
standard axioms)
trivial-weight / strict K-stability / algebraic Futaki-vanishing foundations, standard
`@[megatheorem_corollary]` consequences (including combination with Chen–Donaldson–Sun, strict
uniqueness and isometry rigidity when $\mathrm{Aut}_0(M) = \{1\}$), and (under standard Lean axioms)
base-case
witnesses and hypothesis-sharpness counterexamples (`OnePoint ℂ`, `GaussianComplexTorus`).

## Main declarations

* Under standard Lean axioms, test-configuration and K-stability foundations:
  `TauCeti.IsTrivialWeight`, `TauCeti.weightInitialPart_of_isTrivialWeight`,
  `TauCeti.weightInitialIdeal_of_isTrivialWeight`, `TauCeti.isProductTestConfig_of_isTrivialWeight`,
  `TauCeti.IsStrictlyKStableFano`, `TauCeti.IsStrictlyKStableFano.isKSemistableFano`,
  `TauCeti.IsStrictlyKStableFano.isKPolystableFano`,
  `TauCeti.donaldsonFutaki_eq_zero_of_isKSemistableFano_of_invertible`.
* Canonical `megatheorem`:
  `TauCeti.bandoMabuchi_exists_mem_identityComponent_mpullback_eq` (Bando–Mabuchi 1987).
* `@[megatheorem_corollary]` consequences:
  `TauCeti.bandoMabuchi_exists_mem_identityComponent_mpullback_eq_of_pos`,
  `TauCeti.chenDonaldsonSun_bandoMabuchi_iff`,
  `TauCeti.bandoMabuchi_eq_of_identityComponent_eq_bot`,
  `TauCeti.bandoMabuchi_mpullback_eq_of_identityComponent_eq_bot`,
  `TauCeti.exists_kahlerEinstein_of_isStrictlyKStableFano`,
  `TauCeti.existsUnique_kahlerEinstein_of_isStrictlyKStableFano_of_identityComponent_eq_bot`,
  `TauCeti.donaldsonFutaki_eq_zero_of_isKahlerEinstein_pos_of_invertible`.
* Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples:
  `TauCeti.onePoint_bandoMabuchi_refl_witness`, `TauCeti.onePointDilationMatrix`,
  `TauCeti.onePointDilationBiholomorph`,
  `TauCeti.onePointDilationBiholomorph_mem_identityComponent`,
  `TauCeti.onePoint_bandoMabuchi_dilation_witness`,
  `TauCeti.onePoint_fano_ke_not_strictly_unique`,
  `TauCeti.gaussianComplexTorus_ricciFlat_distinct_volumes`.
-/

public section
noncomputable section

open Bundle ComplexConjugate Filter Set
open PaperLib.Geometry.Complex
open PaperLib.Diffeomorph (identityComponent autToIsomHom autToIsomHom_injective
  mem_identityComponent_iff)
open PaperLib.AlgebraicGeometry (HasEquivariantWeightAsymptotics donaldsonFutakiInvariant
  donaldsonFutakiInvariant_neg)
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold
open scoped TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

/-! ### Part 1: Under standard Lean axioms, trivial-weight, strict K-stability, and Futaki
foundations -/

section StandardAxiomsFoundations

/-- A $\mathbb{C}^*$-weight vector `w : Fin (N + 1) → ℤ` on homogeneous coordinates of
$\mathbb{CP}^N$ is **trivial** when all coordinates carry the same integer weight (inducing the
trivial action on $\mathbb{CP}^N$). -/
def IsTrivialWeight {N : ℕ} (w : Fin (N + 1) → ℤ) : Prop :=
  ∃ c : ℤ, ∀ j : Fin (N + 1), w j = c

/-- Definitional unfolding of `TauCeti.IsTrivialWeight`. -/
theorem isTrivialWeight_def {N : ℕ} (w : Fin (N + 1) → ℤ) :
    IsTrivialWeight w = (∃ c : ℤ, ∀ j : Fin (N + 1), w j = c) := (rfl)

/-- Characterization of `TauCeti.IsTrivialWeight`. -/
@[simp, grind =] theorem isTrivialWeight_iff {N : ℕ} (w : Fin (N + 1) → ℤ) :
    IsTrivialWeight w ↔ ∃ c : ℤ, ∀ j : Fin (N + 1), w j = c := Iff.rfl

/-- The zero weight vector is trivial. -/
theorem isTrivialWeight_zero (N : ℕ) : IsTrivialWeight (0 : Fin (N + 1) → ℤ) :=
  ⟨0, fun _ ↦ rfl⟩

/-- Every constant weight vector is trivial. -/
theorem isTrivialWeight_const {N : ℕ} (c : ℤ) :
    IsTrivialWeight (fun _ : Fin (N + 1) ↦ c) :=
  ⟨c, fun _ ↦ rfl⟩

/-- For any trivial weight `w` and homogeneous polynomial `p`, the weighted initial part
`weightInitialPart w p` coincides with `p`. -/
theorem weightInitialPart_of_isTrivialWeight {N d : ℕ} {w : Fin (N + 1) → ℤ}
    (hw : IsTrivialWeight w) {p : MvPolynomial (Fin (N + 1)) ℂ} (hd : p.IsHomogeneous d) :
    weightInitialPart w p = p := by
  by_cases hp : p = 0
  · subst hp; exact weightInitialPart_zero_right w
  · obtain ⟨c, hc⟩ := hw
    have hws {s : Fin (N + 1) →₀ ℕ} (hs : s ∈ p.support) : Finsupp.weight w s = c * (d : ℤ) := by
      have hdeg : s.sum (fun _ n ↦ n) = d := by
        simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using
          hd (MvPolynomial.mem_support_iff.mp hs)
      rw [show Finsupp.weight w s = ∑ j ∈ s.support, (s j : ℤ) * w j by
        simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum]]
      simp_rw [hc]
      rw [← Finset.sum_mul, mul_comm _ c]
      congr 1
      simpa [Finsupp.sum] using congrArg (Nat.cast (R := ℤ)) hdeg
    have hdeg_eq : MvPolynomial.weightedTotalDegree' w p = (c * (d : ℤ) : ℤ) := by
      obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hp
      refine le_antisymm (Finset.sup_le fun s hs ↦ by rw [hws hs]) ?_
      simpa [MvPolynomial.weightedTotalDegree', hws hs₀] using
        Finset.le_sup (f := fun t ↦ (Finsupp.weight w t : WithBot ℤ)) hs₀
    rw [weightInitialPart_def, hdeg_eq]
    ext s
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hs : s ∈ p.support
    · simp [hws hs]
    · simp [MvPolynomial.notMem_support_iff.mp hs]

/-- For any trivial weight `w`, the weighted initial ideal of `vanishingHomogeneousIdeal ι` equals
`vanishingHomogeneousIdeal ι`. -/
theorem weightInitialIdeal_of_isTrivialWeight {M : Type*} {N : ℕ}
    (ι : M → ComplexProjectiveSpace N) {w : Fin (N + 1) → ℤ} (hw : IsTrivialWeight w) :
    weightInitialIdeal w (vanishingHomogeneousIdeal ι) = vanishingHomogeneousIdeal ι := by
  refine le_antisymm ?_ ?_
  · rw [weightInitialIdeal_def, Ideal.span_le]
    rintro q ⟨p, hp, ⟨d, hd⟩, rfl⟩
    rwa [weightInitialPart_of_isTrivialWeight hw hd]
  · rw [vanishingHomogeneousIdeal_def, Ideal.span_le]
    rintro p ⟨⟨d, hd⟩, hv⟩
    rw [weightInitialIdeal_def]
    exact Ideal.subset_span
      ⟨p, Ideal.subset_span ⟨⟨d, hd⟩, hv⟩, ⟨d, hd⟩,
        (weightInitialPart_of_isTrivialWeight hw hd).symm⟩

/-- Every test configuration with trivial weight `w` is a product test configuration. -/
theorem isProductTestConfig_of_isTrivialWeight {M : Type*} {N : ℕ}
    (ι : M → ComplexProjectiveSpace N) {w : Fin (N + 1) → ℤ} (hw : IsTrivialWeight w) :
    IsProductTestConfig ι w := by
  rw [isProductTestConfig_iff]
  refine ⟨Ideal.quotientEquivAlgOfEq ℂ (weightInitialIdeal_of_isTrivialWeight ι hw), fun m ↦ ?_⟩
  ext x; simp only [quotientGradedPiece_def, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, h⟩⟩

section StrictlyKStableFano

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- `M` is **strictly K-stable (anticanonical)** when it is K-semistable and every normal
pluri-anticanonical test configuration with `donaldsonFutakiInvariant = 0` has trivial weight. -/
def IsStrictlyKStableFano : Prop :=
  IsKSemistableFano E M ∧
  ∀ (r N : ℕ) (ι : M → ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ) (a₀ a₁ b₀ b₁ ν₁ : ℝ),
    IsNormalAnticanonicalTestConfig E M r N ι w →
    HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι w) b₀ b₁ ν₁ →
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 → IsTrivialWeight w

/-- Definitional unfolding of `TauCeti.IsStrictlyKStableFano`. -/
theorem isStrictlyKStableFano_def :
    IsStrictlyKStableFano E M = (IsKSemistableFano E M ∧
      ∀ (r N : ℕ) (ι : M → ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ) (a₀ a₁ b₀ b₁ ν₁ : ℝ),
        IsNormalAnticanonicalTestConfig E M r N ι w →
        HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
          (testConfigWeightMap ι w) b₀ b₁ ν₁ →
        donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 → IsTrivialWeight w) := (rfl)

/-- Characterization of `TauCeti.IsStrictlyKStableFano`. -/
@[simp, grind =] theorem isStrictlyKStableFano_iff :
    IsStrictlyKStableFano E M ↔ IsKSemistableFano E M ∧
      ∀ (r N : ℕ) (ι : M → ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ) (a₀ a₁ b₀ b₁ ν₁ : ℝ),
        IsNormalAnticanonicalTestConfig E M r N ι w →
        HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
          (testConfigWeightMap ι w) b₀ b₁ ν₁ →
        donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 → IsTrivialWeight w := Iff.rfl

/-- **Algebraic Futaki vanishing on K-semistable Fano manifolds**: if both `(ι, w)` and its
inverted weight configuration `(ι, -w)` are normal pluri-anticanonical test configurations with
opposite weight asymptotics `(b₀, b₁)` and `(-b₀, -b₁)`, then `DF(a₀, a₁, b₀, b₁) = 0`. -/
theorem donaldsonFutaki_eq_zero_of_isKSemistableFano_of_invertible
    (hKSS : IsKSemistableFano E M)
    {r N : ℕ} {ι : M → ComplexProjectiveSpace N} {w : Fin (N + 1) → ℤ} {a₀ a₁ b₀ b₁ ν₁ ν₁' : ℝ}
    (hTC : IsNormalAnticanonicalTestConfig E M r N ι w)
    (hTC_neg : IsNormalAnticanonicalTestConfig E M r N ι (-w))
    (hAsymp : HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι w) b₀ b₁ ν₁)
    (hAsymp_neg : HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι (-w)) (-b₀) (-b₁) ν₁') :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 := by
  have hpos := (isKSemistableFano_iff E M).mp hKSS r N ι w a₀ a₁ b₀ b₁ ν₁ hTC hAsymp
  have hneg := (isKSemistableFano_iff E M).mp hKSS r N ι (-w) a₀ a₁ (-b₀) (-b₁) ν₁'
    hTC_neg hAsymp_neg
  rw [donaldsonFutakiInvariant_neg] at hneg
  linarith

end StrictlyKStableFano

/-- Every strictly K-stable Fano manifold is K-semistable. -/
theorem IsStrictlyKStableFano.isKSemistableFano {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    (h : IsStrictlyKStableFano E M) : IsKSemistableFano E M := h.1

/-- Every strictly K-stable Fano manifold is K-polystable. -/
theorem IsStrictlyKStableFano.isKPolystableFano {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    (h : IsStrictlyKStableFano E M) : IsKPolystableFano E M :=
  (isKPolystableFano_iff E M).mpr ⟨h.1, fun r N ι w a₀ a₁ b₀ b₁ ν₁ hTC hAsymp hdf ↦
    isProductTestConfig_of_isTrivialWeight ι (h.2 r N ι w a₀ a₁ b₀ b₁ ν₁ hTC hAsymp hdf)⟩

end StandardAxiomsFoundations

/-! ### Part 2: Bando–Mabuchi `megatheorem` and `@[megatheorem_corollary]` results -/

section BandoMabuchiMegatheorem

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- **Bando–Mabuchi Uniqueness Theorem** (S. Bando & T. Mabuchi 1987, *Adv. Stud. Pure Math.* 10,
11–40; R. Berman & B. Berndtsson 2017): on a compact connected Hausdorff Fano manifold `M`, any two
Kähler–Einstein forms `σ₁, σ₂` with Einstein constant `1` differ by pullback along a biholomorphism
in the identity component `Aut₀(M)`. -/
theorem bandoMabuchi_exists_mem_identityComponent_mpullback_eq
    [CompactSpace M] (hFano : IsFanoManifold E M)
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (hKE₂ : IsKahlerEinstein hσ₂ 1) :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      Φ ∈ identityComponent E M ∧
        SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁ = σ₂ := by
  have : ConnectedSpace M := (PaperLib.Geometry.Complex.isFanoManifold_iff E M).mp hFano |>.2.1
  exact BandoMabuchi.bandoMabuchi_exists_mem_identityComponent_mpullback_eq_main
    hσ₁ hσ₂ hKE₁ hKE₂

/-- **Bando–Mabuchi uniqueness for arbitrary positive Einstein constant `lam > 0`**: on a compact
connected Hausdorff complex manifold, any two Kähler–Einstein forms with the same positive Einstein
constant `lam > 0` differ by an element of `Aut₀(M)`. -/
theorem bandoMabuchi_exists_mem_identityComponent_mpullback_eq_of_pos
    [CompactSpace M] [ConnectedSpace M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {lam : ℝ} (hlam : 0 < lam)
    (hKE₁ : IsKahlerEinstein hσ₁ lam) (hKE₂ : IsKahlerEinstein hσ₂ lam) :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      Φ ∈ identityComponent E M ∧
        SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁ = σ₂ := by
  have hFano : IsFanoManifold E M := isFanoManifold_of_isKahlerEinstein_pos hσ₁ hlam hKE₁
  have hKE₁' : IsKahlerEinstein (hσ₁.smul_of_pos hlam) 1 := by
    have h := (isKahlerEinstein_smul_of_pos hσ₁ hlam lam).mpr hKE₁
    rwa [inv_mul_cancel₀ hlam.ne'] at h
  have hKE₂' : IsKahlerEinstein (hσ₂.smul_of_pos hlam) 1 := by
    have h := (isKahlerEinstein_smul_of_pos hσ₂ hlam lam).mpr hKE₂
    rwa [inv_mul_cancel₀ hlam.ne'] at h
  obtain ⟨Φ, hΦ_mem, hΦ_eq⟩ := bandoMabuchi_exists_mem_identityComponent_mpullback_eq E M hFano
    (hσ₁.smul_of_pos hlam) (hσ₂.smul_of_pos hlam) hKE₁' hKE₂'
  refine ⟨Φ, hΦ_mem, ?_⟩
  rw [SmoothForm.mpullback_smul] at hΦ_eq
  calc SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁
      = lam⁻¹ • (lam • SmoothForm.mpullback Φ
          (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁) := (inv_smul_smul₀ hlam.ne' _).symm
    _ = lam⁻¹ • (lam • σ₂) := congrArg (lam⁻¹ • ·) hΦ_eq
    _ = σ₂ := inv_smul_smul₀ hlam.ne' σ₂

/-- **Combined Chen–Donaldson–Sun and Bando–Mabuchi theorem**: a compact Fano manifold is
K-polystable if and only if it admits a positive-curvature Kähler–Einstein metric, and any two
Kähler–Einstein metrics with the same positive Einstein constant `lam > 0` differ by an element of
`Aut₀(M)`. -/
@[megatheorem_corollary]
theorem chenDonaldsonSun_bandoMabuchi_iff [CompactSpace M] (hFano : IsFanoManifold E M) :
    ((∃ (lam : ℝ), 0 < lam ∧
        ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E), IsKahlerEinstein hσ lam) ↔
      IsKPolystableFano E M) ∧
    ∀ {lam : ℝ}, 0 < lam →
      ∀ {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E),
        IsKahlerEinstein hσ₁ lam → IsKahlerEinstein hσ₂ lam →
        ∃ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
          Φ ∈ identityComponent E M ∧
            SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁ = σ₂ := by
  have : ConnectedSpace M := (PaperLib.Geometry.Complex.isFanoManifold_iff E M).mp hFano |>.2.1
  exact ⟨PaperLib.Geometry.Complex.chenDonaldsonSun_exists_pos_kahlerEinstein_iff_isKPolystableFano
      E M hFano,
    fun {_} hlam {_ _} hσ₁ hσ₂ hKE₁ hKE₂ ↦
      bandoMabuchi_exists_mem_identityComponent_mpullback_eq_of_pos E M hσ₁ hσ₂ hlam hKE₁ hKE₂⟩

/-- **Strict uniqueness when `Aut₀(M) = ⊥`**: on a compact connected Hausdorff complex manifold with
trivial identity component of `Aut(M)`, any two Kähler–Einstein forms with the same positive
Einstein constant `lam > 0` are equal. -/
theorem bandoMabuchi_eq_of_identityComponent_eq_bot [CompactSpace M] [ConnectedSpace M]
    (hbot : identityComponent E M = ⊥)
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {lam : ℝ} (hlam : 0 < lam)
    (hKE₁ : IsKahlerEinstein hσ₁ lam) (hKE₂ : IsKahlerEinstein hσ₂ lam) :
    σ₁ = σ₂ := by
  obtain ⟨Φ, hΦ_mem, hΦ_eq⟩ :=
    bandoMabuchi_exists_mem_identityComponent_mpullback_eq_of_pos E M hσ₁ hσ₂ hlam hKE₁ hKE₂
  rw [hbot, Subgroup.mem_bot] at hΦ_mem
  subst hΦ_mem
  have h1 : SmoothForm.mpullback (1 : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
      ((1 : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁ =
      σ₁ := Subtype.ext <| by
    rw [SmoothForm.coe_mpullback, Diffeomorph.coe_one, TauCeti.mpullback_id]
  exact h1.symm.trans hΦ_eq

/-- **Biholomorphic isometry rigidity when `Aut₀(M) = ⊥`**: on a compact connected Hausdorff complex
manifold with `Aut₀(M) = ⊥` and a positive Kähler–Einstein form `σ`, every biholomorphism `Φ`
preserves `σ` and its Riemannian metric `g_σ`, and `autToIsomHom` embeds `Aut(M)`
injectively into `Isom(M, g_σ)`. -/
theorem bandoMabuchi_mpullback_eq_of_identityComponent_eq_bot [CompactSpace M] [ConnectedSpace M]
    (hbot : identityComponent E M = ⊥)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {lam : ℝ} (hlam : 0 < lam)
    (hKE : IsKahlerEinstein hσ lam) :
    (∀ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ = σ) ∧
    (∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      hσ.toContMDiffRiemannianMetric.inner (Φ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) =
        hσ.toContMDiffRiemannianMetric.inner x u v) ∧
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      ∃ hg : ∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
          inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) =
            inner ℝ u v,
        Function.Injective (autToIsomHom hg)) := by
  have hpull (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
      SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ = σ :=
    bandoMabuchi_eq_of_identityComponent_eq_bot E M hbot
      (hσ.mpullback_diffeomorph Φ) hσ hlam (IsKahlerEinstein.mpullback hKE Φ) hKE
  have hinner (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
      hσ.toContMDiffRiemannianMetric.inner (Φ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) =
        hσ.toContMDiffRiemannianMetric.inner x u v := by
    have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (Φ.contMDiff.mdifferentiable (by simp))
    rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner,
      ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v,
      ← SmoothForm.eval₂_mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ,
      hpull Φ]
  refine ⟨hpull, hinner, ?_⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  exact ⟨hinner, autToIsomHom_injective hinner⟩

/-- Every strictly K-stable Fano manifold admits a Kähler–Einstein metric with constant `1`. -/
@[megatheorem_corollary]
theorem exists_kahlerEinstein_of_isStrictlyKStableFano (hFano : IsFanoManifold E M)
    (hSK : IsStrictlyKStableFano E M) :
    ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E), IsKahlerEinstein hσ 1 :=
  (PaperLib.Geometry.Complex.chenDonaldsonSun_exists_kahlerEinstein_iff_isKPolystableFano
    E M hFano).mpr hSK.isKPolystableFano

/-- Every strictly K-stable Fano manifold with `Aut₀(M) = ⊥` admits a unique Kähler–Einstein metric
with Einstein constant `1`. -/
@[megatheorem_corollary]
theorem existsUnique_kahlerEinstein_of_isStrictlyKStableFano_of_identityComponent_eq_bot
    [CompactSpace M] (hFano : IsFanoManifold E M) (hSK : IsStrictlyKStableFano E M)
    (hbot : identityComponent E M = ⊥) :
    ∃! σ : SmoothTwoForm 𝓘(ℝ, E) M, ∃ hσ : σ.IsKahler E, IsKahlerEinstein hσ 1 := by
  have : ConnectedSpace M := (PaperLib.Geometry.Complex.isFanoManifold_iff E M).mp hFano |>.2.1
  obtain ⟨σ, hσ, hKE⟩ := exists_kahlerEinstein_of_isStrictlyKStableFano E M hFano hSK
  exact ⟨σ, ⟨hσ, hKE⟩, fun τ ⟨hτ, hKEτ⟩ ↦
    bandoMabuchi_eq_of_identityComponent_eq_bot E M hbot hτ hσ zero_lt_one hKEτ hKE⟩

/-- **Algebraic Futaki vanishing from a positive Kähler–Einstein metric**: on a compact connected
Hausdorff manifold admitting a positive-curvature Kähler–Einstein metric, every invertible normal
pluri-anticanonical test configuration `(ι, ±w)` has vanishing Donaldson–Futaki invariant. -/
@[megatheorem_corollary]
theorem donaldsonFutaki_eq_zero_of_isKahlerEinstein_pos_of_invertible
    [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {lam : ℝ} (hlam : 0 < lam)
    (hKE : IsKahlerEinstein hσ lam)
    {r N : ℕ} {ι : M → ComplexProjectiveSpace N} {w : Fin (N + 1) → ℤ} {a₀ a₁ b₀ b₁ ν₁ ν₁' : ℝ}
    (hTC : IsNormalAnticanonicalTestConfig E M r N ι w)
    (hTC_neg : IsNormalAnticanonicalTestConfig E M r N ι (-w))
    (hAsymp : HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι w) b₀ b₁ ν₁)
    (hAsymp_neg : HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι (-w)) (-b₀) (-b₁) ν₁') :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 :=
  donaldsonFutaki_eq_zero_of_isKSemistableFano_of_invertible E M
    (PaperLib.Geometry.Complex.isKSemistableFano_of_isKahlerEinstein_pos E M hσ hlam hKE)
    hTC hTC_neg hAsymp hAsymp_neg

end BandoMabuchiMegatheorem

/-! ### Part 3: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

/-- **Base case 1 (Trivial `Aut₀` witness on $\mathbb{CP}^1$)**: on `OnePoint ℂ`, the canonical
Fano Kähler–Einstein form `4π • ω_FS` (`λ = 1`) is fixed by
`Diffeomorph.refl ∈ Aut₀(_root_.OnePoint ℂ)`. -/
theorem onePoint_bandoMabuchi_refl_witness :
    IsFanoManifold ℂ (_root_.OnePoint ℂ) ∧
    IsKahlerEinstein (_root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos
      (by positivity : (0 : ℝ) < 4 * Real.pi)) 1 ∧
    Diffeomorph.refl 𝓘(ℂ, ℂ) (_root_.OnePoint ℂ) ∞ ∈ identityComponent ℂ (_root_.OnePoint ℂ) ∧
    SmoothForm.mpullback (Diffeomorph.refl 𝓘(ℂ, ℂ) (_root_.OnePoint ℂ) ∞)
      ((Diffeomorph.refl 𝓘(ℂ,
        ℂ) (_root_.OnePoint ℂ) ∞).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
      ((4 * Real.pi) • _root_.OnePoint.fubiniStudyForm) =
      (4 * Real.pi) • _root_.OnePoint.fubiniStudyForm := by
  refine ⟨PaperLib.Geometry.Complex.isFanoManifold_onePoint,
    PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano, ?_, ?_⟩
  · rw [← Diffeomorph.one_def]; exact Subgroup.one_mem _
  · exact Subtype.ext <| by
      rw [SmoothForm.coe_mpullback, Diffeomorph.coe_refl, TauCeti.mpullback_id]

/-- Diagonal Möbius matrix `diag(c, 1) ∈ GL(2, ℂ)` inducing the holomorphic dilation `z ↦ c * z`
on `_root_.OnePoint ℂ`. -/
def onePointDilationMatrix (c : ℂ) (hc : c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => c | 1, 1 => 1 | _, _ => 0)
    (by simpa [Matrix.det_fin_two])

/-- Definitional unfolding of `TauCeti.onePointDilationMatrix`. -/
theorem onePointDilationMatrix_def (c : ℂ) (hc : c ≠ 0) :
    onePointDilationMatrix c hc =
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => c | 1, 1 => 1 | _, _ => 0)
        (by simpa [Matrix.det_fin_two]) :=
  (rfl)

/-- Holomorphic dilation `z ↦ c * z`, `∞ ↦ ∞` on the Riemann sphere `OnePoint ℂ` for `c ≠ 0`. -/
def onePointDilationBiholomorph (c : ℂ) (hc : c ≠ 0) :
    _root_.OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ _root_.OnePoint ℂ :=
  Diffeomorph.constSmul 𝓘(ℂ, ℂ) ∞ (onePointDilationMatrix c hc)

/-- Definitional unfolding of `TauCeti.onePointDilationBiholomorph`. -/
theorem onePointDilationBiholomorph_def (c : ℂ) (hc : c ≠ 0) :
    onePointDilationBiholomorph c hc =
      Diffeomorph.constSmul 𝓘(ℂ, ℂ) ∞ (onePointDilationMatrix c hc) := (rfl)

/-- On finite points `z : ℂ`, `onePointDilationBiholomorph c hc` acts as `z ↦ c * z`. -/
@[simp, grind =] theorem onePointDilationBiholomorph_coe (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    onePointDilationBiholomorph c hc (z : _root_.OnePoint ℂ) =
      ((c * z : ℂ) : _root_.OnePoint ℂ) := by
  rw [onePointDilationBiholomorph_def, Diffeomorph.constSmul_apply,
    _root_.OnePoint.smul_some_eq_ite]
  simp [onePointDilationMatrix_def, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- `onePointDilationBiholomorph c hc` fixes `∞`. -/
@[simp, grind =] theorem onePointDilationBiholomorph_infty (c : ℂ) (hc : c ≠ 0) :
    onePointDilationBiholomorph c hc (_root_.OnePoint.infty : _root_.OnePoint ℂ) =
      _root_.OnePoint.infty := by
  rw [onePointDilationBiholomorph_def, Diffeomorph.constSmul_apply,
    _root_.OnePoint.smul_infty_eq_ite]
  simp [onePointDilationMatrix_def, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- Dilation by `1` is the identity biholomorphism. -/
@[simp] theorem onePointDilationBiholomorph_one :
    onePointDilationBiholomorph 1 one_ne_zero = 1 :=
  Diffeomorph.ext fun x ↦ by induction x using _root_.OnePoint.rec <;> simp

/-- Every holomorphic dilation `z ↦ c * z` (`c ≠ 0`) lies in the connected identity component
`Aut₀(_root_.OnePoint ℂ)`,
  joined to the identity along the holomorphic family `t ↦ (z ↦ exp(t) * z)`. -/
theorem onePointDilationBiholomorph_mem_identityComponent (c : ℂ) (hc : c ≠ 0) :
    onePointDilationBiholomorph c hc ∈ identityComponent ℂ (_root_.OnePoint ℂ) := by
  let f : ℂ → (_root_.OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ _root_.OnePoint ℂ) :=
    fun t ↦ onePointDilationBiholomorph (Complex.exp t) (Complex.exp_ne_zero t)
  have hf_joint : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
      fun p : ℂ × _root_.OnePoint ℂ ↦ f p.1 p.2 := by
    intro ⟨t₀, x₀⟩
    induction x₀ using _root_.OnePoint.rec with
    | coe z₀ =>
      have hev : (fun p : ℂ × _root_.OnePoint ℂ ↦ f p.1 p.2) =ᶠ[𝓝 (t₀, (z₀ : _root_.OnePoint ℂ))]
          fun p ↦ ((Complex.exp p.1 * _root_.OnePoint.affineChart (𝕜 :=
            ℂ) p.2 : ℂ) : _root_.OnePoint ℂ) := by
        filter_upwards [(isOpen_univ.prod (_root_.OnePoint.affineChart (𝕜 :=
          ℂ)).open_source).mem_nhds
          ⟨trivial, by simp⟩] with p hp
        have hp2 : p.2 = (_root_.OnePoint.affineChart (𝕜 := ℂ) p.2 : _root_.OnePoint ℂ) := by
          simpa only [_root_.OnePoint.affineChart_symm_apply] using
            ((_root_.OnePoint.affineChart (𝕜 := ℂ)).left_inv hp.2).symm
        conv_lhs => rw [hp2]
        exact onePointDilationBiholomorph_coe (Complex.exp p.1) (Complex.exp_ne_zero p.1) _
      have hexp : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
          (fun p : ℂ × _root_.OnePoint ℂ ↦ Complex.exp p.1) (t₀, (z₀ : _root_.OnePoint ℂ)) :=
        ((Complex.contDiff_exp.of_le le_top).contMDiff.comp contMDiff_fst).contMDiffAt
      have hch : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
          (fun p : ℂ × _root_.OnePoint ℂ ↦ _root_.OnePoint.affineChart (𝕜 :=
            ℂ) p.2) (t₀, (z₀ : _root_.OnePoint ℂ)) :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (Or.inl rfl)) (by simp)).comp
            (t₀, (z₀ : _root_.OnePoint ℂ)) contMDiffAt_snd
      exact ((_root_.OnePoint.contMDiff_coe.of_le le_top).contMDiffAt.comp
        (t₀, (z₀ : _root_.OnePoint ℂ)) (hexp.mul hch)).congr_of_eventuallyEq hev
    | infty =>
      have hev : (fun p : ℂ × _root_.OnePoint ℂ ↦ f p.1 p.2) =ᶠ[𝓝 (t₀,
        (_root_.OnePoint.infty : _root_.OnePoint ℂ))]
          fun p ↦ (_root_.OnePoint.invChart (𝕜 := ℂ)).symm
            (Complex.exp (-p.1) * _root_.OnePoint.invChart (𝕜 := ℂ) p.2) := by
        filter_upwards [(isOpen_univ.prod (_root_.OnePoint.invChart (𝕜 := ℂ)).open_source).mem_nhds
          ⟨trivial, by simp⟩] with p hp
        cases hpx : p.2 with
        | infty =>
          simp [f]
        | coe z =>
          have hz : z ≠ 0 := by
            intro h0
            have hmem := hp.2
            simp [_root_.OnePoint.invChart_source, hpx, h0] at hmem
          have hmul_ne : Complex.exp (-p.1) * z⁻¹ ≠ 0 :=
            mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hz)
          dsimp only [f]
          rw [onePointDilationBiholomorph_coe, _root_.OnePoint.invChart_coe,
            _root_.OnePoint.invChart_symm_of_ne_zero hmul_ne, mul_inv, inv_inv, Complex.exp_neg,
              inv_inv]
      have hexp : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
          (fun p : ℂ × _root_.OnePoint ℂ ↦ Complex.exp (-p.1)) (t₀,
            (_root_.OnePoint.infty : _root_.OnePoint ℂ)) :=
        (((Complex.contDiff_exp.comp contDiff_neg).of_le le_top).contMDiff.comp
          contMDiff_fst).contMDiffAt
      have hch : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
          (fun p : ℂ × _root_.OnePoint ℂ ↦ _root_.OnePoint.invChart (𝕜 := ℂ) p.2)
          (t₀, (_root_.OnePoint.infty : _root_.OnePoint ℂ)) :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (Or.inr rfl)) (by simp)).comp
            (t₀, (_root_.OnePoint.infty : _root_.OnePoint ℂ)) contMDiffAt_snd
      exact ((_root_.OnePoint.contMDiff_invChart_symm.of_le le_top).contMDiffAt.comp
        (t₀, (_root_.OnePoint.infty : _root_.OnePoint ℂ)) (hexp.mul hch)).congr_of_eventuallyEq hev
  have hf_cont : Continuous f := hf_joint.continuous_diffeomorphWeakWhitney
  have hf0 : f 0 = 1 := by
    apply Diffeomorph.ext; intro x
    induction x using _root_.OnePoint.rec <;> simp [f]
  have hfc : f (Complex.log c) = onePointDilationBiholomorph c hc := by
    apply Diffeomorph.ext; intro x
    induction x using _root_.OnePoint.rec <;> simp [f, Complex.exp_log hc]
  rw [← hfc, mem_identityComponent_iff, ← hf0]
  exact hf_cont.mapsTo_connectedComponent 0
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- **Base case 2 (Nontrivial `Aut₀` Bando–Mabuchi witness on $\mathbb{CP}^1$)**: pulling back
`4π • ω_FS` by the dilation `Φ₂ : z ↦ 2 * z` (`Φ₂ ∈ Aut₀(_root_.OnePoint ℂ)`) produces a distinct
Kähler–Einstein form `σ₂ = Φ₂^* (4π • ω_FS)` with the same Einstein constant `λ = 1`. -/
theorem onePoint_bandoMabuchi_dilation_witness :
    let Φ₂ := onePointDilationBiholomorph 2 two_ne_zero
    let σ₁ : SmoothTwoForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ) :=
      (4 * Real.pi) • _root_.OnePoint.fubiniStudyForm
    let σ₂ : SmoothTwoForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ) :=
      SmoothForm.mpullback Φ₂ (Φ₂.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁
    Φ₂ ∈ identityComponent ℂ (_root_.OnePoint ℂ) ∧
    (∃ hσ₂ : σ₂.IsKahler ℂ, IsKahlerEinstein hσ₂ 1) ∧
    σ₂ ≠ σ₁ := by
  let Φ₂ := onePointDilationBiholomorph 2 two_ne_zero
  let σ₁ : SmoothTwoForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ) :=
    (4 * Real.pi) • _root_.OnePoint.fubiniStudyForm
  let σ₂ : SmoothTwoForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ) :=
    SmoothForm.mpullback Φ₂ (Φ₂.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁
  have hσ₁ : σ₁.IsKahler ℂ :=
    _root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)
  refine ⟨onePointDilationBiholomorph_mem_identityComponent 2 two_ne_zero,
    ⟨hσ₁.mpullback_diffeomorph Φ₂,
      PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano.mpullback Φ₂⟩, ?_⟩
  intro heq
  let x₀ : _root_.OnePoint ℂ := (0 : ℂ)
  let v₁ : TangentSpace 𝓘(ℝ, ℂ) x₀ := (1 : ℂ)
  let vI : TangentSpace 𝓘(ℝ, ℂ) x₀ := Complex.I
  have heval : SmoothBundleForm.eval₂ σ₂ x₀ v₁ vI = SmoothBundleForm.eval₂ σ₁ x₀ v₁ vI :=
    congrArg (fun η : SmoothTwoForm 𝓘(ℝ,
      ℂ) (_root_.OnePoint ℂ) ↦ SmoothBundleForm.eval₂ η x₀ v₁ vI) heq
  have hmf (v : ℂ) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₂ x₀ v : ℂ) = 2 * v := by
    have hcoe : (Φ₂ : _root_.OnePoint ℂ → _root_.OnePoint ℂ) =
        fun x ↦ onePointDilationMatrix 2 two_ne_zero • x := by
      dsimp only [Φ₂]; rw [onePointDilationBiholomorph_def, Diffeomorph.coe_constSmul]
    rw [hcoe, _root_.OnePoint.mfderiv_smul_coe_apply (onePointDilationMatrix 2 two_ne_zero)
      (by simp [onePointDilationMatrix_def, Matrix.GeneralLinearGroup.mkOfDetNeZero])]
    simp [onePointDilationMatrix_def, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
    rfl
  have hΦ0 : Φ₂ x₀ = x₀ := by simp [Φ₂, x₀]
  have hLHS : SmoothBundleForm.eval₂ σ₂ x₀ v₁ vI = 16 := by
    dsimp only [σ₂]
    rw [SmoothForm.eval₂_mpullback]
    dsimp only [σ₁]
    rw [SmoothForm.eval₂_smul, smul_eq_mul,
      _root_.OnePoint.eval₂_fubiniStudyForm (Φ₂ x₀)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₂ x₀ (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₂ x₀ Complex.I),
      hmf 1, hmf Complex.I, hΦ0]
    simp only [x₀, _root_.OnePoint.chartAt_coe, _root_.OnePoint.affineChart_coe,
      _root_.OnePoint.fubiniStudyDensity_zero]
    change 4 * Real.pi *
      (Real.pi⁻¹ * ((starRingEnd ℂ) ((2 : ℂ) * 1) * ((2 : ℂ) * Complex.I)).im) = 16
    have him : ((starRingEnd ℂ) ((2 : ℂ) * 1) * ((2 : ℂ) * Complex.I)).im = 4 := by
      simp [Complex.mul_im]; norm_num
    rw [him]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hRHS : SmoothBundleForm.eval₂ σ₁ x₀ v₁ vI = 4 := by
    dsimp only [σ₁]
    rw [SmoothForm.eval₂_smul, smul_eq_mul]
    change (4 * Real.pi) * SmoothBundleForm.eval₂ _root_.OnePoint.fubiniStudyForm
      ((0 : ℂ) : _root_.OnePoint ℂ) (1 : ℂ) Complex.I = 4
    rw [_root_.OnePoint.eval₂_fubiniStudyForm_coe, _root_.OnePoint.fubiniStudyDensity_zero]
    simp only [map_one, one_mul, Complex.I_im]
    field_simp [Real.pi_ne_zero]
  linarith

/-- **Sharpness 1 (`Aut₀(M) = ⊥` is sharp for strict uniqueness)**: `OnePoint ℂ` is a Fano manifold
with `Aut₀(_root_.OnePoint ℂ) ≠ ⊥` admitting two distinct Kähler–Einstein forms with constant `λ =
  1`. -/
theorem onePoint_fano_ke_not_strictly_unique :
    IsFanoManifold ℂ (_root_.OnePoint ℂ) ∧
    identityComponent ℂ (_root_.OnePoint ℂ) ≠ ⊥ ∧
    ∃ (σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ,
      ℂ) (_root_.OnePoint ℂ)) (hσ₁ : σ₁.IsKahler ℂ) (hσ₂ : σ₂.IsKahler ℂ),
      IsKahlerEinstein hσ₁ 1 ∧ IsKahlerEinstein hσ₂ 1 ∧ σ₁ ≠ σ₂ := by
  obtain ⟨hmem, ⟨hσ₂, hKE₂⟩, hne⟩ := onePoint_bandoMabuchi_dilation_witness
  have hbot_ne : identityComponent ℂ (_root_.OnePoint ℂ) ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hmem
    have hpull : SmoothForm.mpullback (onePointDilationBiholomorph 2 two_ne_zero)
        ((onePointDilationBiholomorph 2 two_ne_zero).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        ((4 * Real.pi) • _root_.OnePoint.fubiniStudyForm) =
          (4 * Real.pi) • _root_.OnePoint.fubiniStudyForm :=
      Subtype.ext <| by
        rw [SmoothForm.coe_mpullback, hmem, Diffeomorph.coe_one, TauCeti.mpullback_id]
    exact hne hpull
  exact ⟨PaperLib.Geometry.Complex.isFanoManifold_onePoint, hbot_ne,
    (4 * Real.pi) • _root_.OnePoint.fubiniStudyForm, _,
    _root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
    hσ₂, PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano, hKE₂, hne.symm⟩

private lemma isOrientationPreservingAt_reindex {E H M E' H' N ι ι' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation I' N ι}
    {f : M → N} {x : M} (h : Manifold.Orientation.IsOrientationPreservingAt o o' f x) :
    Manifold.Orientation.IsOrientationPreservingAt (o.reindex e) (o'.reindex e) f x := by
  obtain ⟨D, hD, hmap⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff o o' f x).mp h
  refine (Manifold.Orientation.isOrientationPreservingAt_iff _ _ f x).mpr ⟨D, hD, ?_⟩
  rw [Manifold.Orientation.orientationAt_reindex, Manifold.Orientation.orientationAt_reindex,
    ← hmap]
  induction o.orientationAt x using Module.Ray.ind with | h g hg =>
  rw [Orientation.reindex_apply, Orientation.map_apply, Orientation.map_apply,
    Orientation.reindex_apply]
  congr 1

/-- **Sharpness 2 (Fano / positive-curvature hypothesis is sharp)**: `GaussianComplexTorus` is not
Fano (`c₁ = 0`), and `ω_flat` and `2 • ω_flat` are both Ricci-flat Kähler–Einstein forms (`λ = 0`)
with distinct total Monge–Ampère volumes (`V_{2ω} = 2 V_ω ≠ V_ω`), hence not related by any
biholomorphism `Φ ∈ Aut(GaussianComplexTorus)`. -/
theorem gaussianComplexTorus_ricciFlat_distinct_volumes :
    ¬ IsFanoManifold ℂ GaussianComplexTorus ∧
    IsKahlerEinstein isKahler_gaussianTorusKahlerForm 0 ∧
    IsKahlerEinstein (isKahler_gaussianTorusKahlerForm.smul_of_pos two_pos) 0 ∧
    ((2 : ℝ) • gaussianTorusKahlerForm).mongeAmpereTotalVolume (Module.finrank_self ℂ) =
      2 * gaussianTorusKahlerForm.mongeAmpereTotalVolume (Module.finrank_self ℂ) ∧
    ((2 : ℝ) • gaussianTorusKahlerForm).mongeAmpereTotalVolume (Module.finrank_self ℂ) ≠
      gaussianTorusKahlerForm.mongeAmpereTotalVolume (Module.finrank_self ℂ) ∧
    ∀ Φ : GaussianComplexTorus ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ GaussianComplexTorus,
      SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        gaussianTorusKahlerForm ≠ (2 : ℝ) • gaussianTorusKahlerForm := by
  have hKE2 : IsKahlerEinstein (isKahler_gaussianTorusKahlerForm.smul_of_pos two_pos) 0 :=
    (isRicciFlat_iff_isKahlerEinstein_zero _).mp
      ((isRicciFlat_smul_of_pos isKahler_gaussianTorusKahlerForm two_pos).mpr
        isRicciFlat_gaussianTorusKahlerForm)
  let o := (complexManifoldOrientation ℂ GaussianComplexTorus).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ)))
  have hV_pos : 0 < integralTopForm o gaussianTorusKahlerForm.1 := by
    have hvol := isKahler_gaussianTorusKahlerForm.mongeAmpereVolume_pos
      (Module.finrank_self ℂ) le_rfl
    rwa [SmoothForm.wedgePow_one_twoForm] at hvol
  have hvol1 : gaussianTorusKahlerForm.mongeAmpereTotalVolume (Module.finrank_self ℂ) =
      integralTopForm o gaussianTorusKahlerForm.1 := by
    rw [SmoothTwoForm.mongeAmpereTotalVolume_def, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul, SmoothForm.wedgePow_one_twoForm]
  have hvol2 : ((2 : ℝ) • gaussianTorusKahlerForm).mongeAmpereTotalVolume (Module.finrank_self ℂ) =
      2 * integralTopForm o gaussianTorusKahlerForm.1 := by
    rw [SmoothTwoForm.mongeAmpereTotalVolume_def, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul, SmoothForm.wedgePow_one_twoForm, SmoothForm.smul_toRoughForm, integralTopForm_smul]
  refine ⟨PaperLib.Geometry.Complex.not_isFanoManifold_gaussianComplexTorus,
    isKahlerEinstein_gaussianTorusKahlerForm_zero,
    hKE2, by rw [hvol1, hvol2], by rw [hvol1, hvol2]; linarith, fun Φ hΦ ↦ ?_⟩
  have ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o Φ x := fun x ↦
    isOrientationPreservingAt_reindex (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ)))
      (Φ.isOrientationPreservingAt_complexManifoldOrientation ∞ x)
  have hint : integralTopForm o
      (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ gaussianTorusKahlerForm.1) =
      integralTopForm o gaussianTorusKahlerForm.1 :=
    Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt ho
      (fun y _ ↦ Φ.surjective y)
  have hcoe : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ gaussianTorusKahlerForm.1 =
      (2 : ℝ) • gaussianTorusKahlerForm.1 := by
    have := congrArg Subtype.val hΦ
    rwa [SmoothForm.coe_mpullback, SmoothForm.smul_toRoughForm] at this
  rw [hcoe, integralTopForm_smul] at hint
  linarith

end StandardAxiomsWitnesses

end TauCeti

end
