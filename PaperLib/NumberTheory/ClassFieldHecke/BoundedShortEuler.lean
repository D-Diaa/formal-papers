module

/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinExtremeValues
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.NumberTheory.ClassFieldHecke.ArtinShortEuler
import PaperLib.NumberTheory.NumberField.FixedDegreeHermite
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Bounded-Discriminant Short Euler Products for Artin $L$-Functions

This file defines the full complex `Complex.exp` bounded-discriminant short Euler approximation
property `HasBoundedDiscrShortEuler G` for faithful irreducible Artin $L$-functions over
$\mathbb{Q}$, proves invariance under group isomorphisms and the single-extension analytic bridge to
Frobenius-average short Euler sums, and establishes unconditionally under standard Lean axioms
that every finite
commutative group (including $S_n / A_n$ for $n \ge 2$ and `Multiplicative (ZMod 2)`) satisfies
`HasBoundedDiscrShortEuler`.

## Main declarations

* `TauCeti.LFunctions.HasBoundedDiscrShortEuler`,
  `TauCeti.LFunctions.hasBoundedDiscrShortEuler_def`: full complex `Complex.exp`
  bounded-discriminant short Euler product predicate on `faithfulIrreducibleCharacters G`.
* `TauCeti.LFunctions.hasBoundedDiscrShortEuler_of_mulEquiv`,
  `TauCeti.LFunctions.hasBoundedDiscrShortEuler_iff_of_mulEquiv`: invariance under `H ≃* G`.
* `TauCeti.LFunctions.shortEuler_of_boundedDiscr_faithful`: full complex `Complex.exp` bridge from
  local-log short Euler approximation at `(log |d_K|)^1` to `artinFrobAvg` short Euler approximation
  at `(log q(χ))^δ`.
* `TauCeti.LFunctions.hasBoundedDiscrShortEuler_of_commGroup`: unconditional theorem in Lean with
  standard axioms that
  every finite commutative group satisfies `HasBoundedDiscrShortEuler`.
* `TauCeti.LFunctions.hasBoundedDiscrShortEuler_quotient_alternatingGroup`: specialization to
  `Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)` for `2 ≤ n`.
* `TauCeti.LFunctions.hasBoundedDiscrShortEuler_multiplicative_zmod_two`,
  `TauCeti.LFunctions.exists_mem_faithfulIrreducibleCharacters_multiplicative_zmod_two`: concrete
  active `[Nontrivial]` witnesses on `Multiplicative (ZMod 2)`.
-/

public noncomputable section

open Complex Ideal IsDedekindDomain NumberField PaperLib TauCeti
open scoped NumberField

namespace TauCeti.LFunctions

/-! ### 1. Definition, isomorphism invariance, and faithful Frobenius bridge -/

/-- **Full complex bounded-discriminant short Euler approximation property** for faithful
irreducible Artin $L$-functions over `ℚ`: for every `A > 0` and `ε > 0`, there exists `C > 0` such
that for every `Q ≥ 1`, outside a finite exceptional set `Exc` of intermediate fields of
`AlgebraicClosure ℚ` of cardinality `≤ C * Q^ε`, every finite Galois extension
`K ⊆ AlgebraicClosure ℚ` with `e : Gal(K / ℚ) ≃* G`, `|d_K| ≤ Q`, and `K ∉ Exc` satisfies
`L(1, χ ∘ e) = exp (∑_{p ≤ (log |d_K|)^A} artinLocalLog ℚ K (χ ∘ e) (p) 1 + z)` with `‖z‖ ≤ C`
for every faithful irreducible character `χ` of `G`. -/
def HasBoundedDiscrShortEuler (G : Type*) [Group G] : Prop :=
  ∀ {A ε : ℝ}, 0 < A → 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ Q : ℝ, 1 ≤ Q →
        ∃ Exc : Finset (IntermediateField ℚ (AlgebraicClosure ℚ)),
          (Exc.card : ℝ) ≤ C * Q ^ ε ∧
          ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ))
            (hfin : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K)
            (e : (K ≃ₐ[ℚ] K) ≃* G),
            let _ : FiniteDimensional ℚ K := hfin
            let _ : NumberField K := NumberField.of_module_finite ℚ K
            let _ : IsGalois ℚ K := hgal
            ((NumberField.discr K).natAbs : ℝ) ≤ Q →
            K ∉ Exc →
            ∀ (χ : G → ℂ), χ ∈ faithfulIrreducibleCharacters G →
              let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
              ∃ z : ℂ, ‖z‖ ≤ C ∧
                artinLFunction ℚ K χK 1 = Complex.exp
                  ((∑ p ∈ (Finset.Icc 1
                      ⌊(Real.log ((NumberField.discr K).natAbs : ℝ)) ^ A⌋₊).filter Nat.Prime,
                    if hp : p.Prime then
                      artinLocalLog ℚ K χK (ratPrimeIdeal p hp) 1
                    else 0) + z)

/-- Definitional unfolding of `HasBoundedDiscrShortEuler`. -/
theorem hasBoundedDiscrShortEuler_def (G : Type*) [Group G] :
    HasBoundedDiscrShortEuler G ↔
      ∀ {A ε : ℝ}, 0 < A → 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ Q : ℝ, 1 ≤ Q →
            ∃ Exc : Finset (IntermediateField ℚ (AlgebraicClosure ℚ)),
              (Exc.card : ℝ) ≤ C * Q ^ ε ∧
              ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ))
                (hfin : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K)
                (e : (K ≃ₐ[ℚ] K) ≃* G),
                let _ : FiniteDimensional ℚ K := hfin
                let _ : NumberField K := NumberField.of_module_finite ℚ K
                let _ : IsGalois ℚ K := hgal
                ((NumberField.discr K).natAbs : ℝ) ≤ Q →
                K ∉ Exc →
                ∀ (χ : G → ℂ), χ ∈ faithfulIrreducibleCharacters G →
                  let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
                  ∃ z : ℂ, ‖z‖ ≤ C ∧
                    artinLFunction ℚ K χK 1 = Complex.exp
                      ((∑ p ∈ (Finset.Icc 1
                          ⌊(Real.log ((NumberField.discr K).natAbs : ℝ)) ^ A⌋₊).filter Nat.Prime,
                        if hp : p.Prime then
                          artinLocalLog ℚ K χK (ratPrimeIdeal p hp) 1
                        else 0) + z) := Iff.rfl

/-- Transporting `HasBoundedDiscrShortEuler` along a multiplicative equivalence `eGH : H ≃* G`. -/
theorem hasBoundedDiscrShortEuler_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (eGH : H ≃* G) (hBD : HasBoundedDiscrShortEuler G) : HasBoundedDiscrShortEuler H := by
  rw [hasBoundedDiscrShortEuler_def] at hBD ⊢
  intro A ε hA hε
  obtain ⟨C, hC, hQ⟩ := hBD hA hε
  refine ⟨C, hC, fun Q hQ1 ↦ ?_⟩
  obtain ⟨Exc, hcard, hspec⟩ := hQ Q hQ1
  refine ⟨Exc, hcard, fun K hfin hgal e hDK hnot χ hχ ↦ ?_⟩
  let _ : FiniteDimensional ℚ K := hfin
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : IsGalois ℚ K := hgal
  let χ' : G → ℂ := fun g ↦ χ (eGH.symm g)
  have hχ'_faith : χ' ∈ faithfulIrreducibleCharacters G := by
    obtain ⟨hχ_irr, hχ_f⟩ := mem_faithfulIrreducibleCharacters_iff.mp hχ
    refine mem_faithfulIrreducibleCharacters_iff.mpr
      ⟨comp_mem_irreducibleCharacters eGH.symm hχ_irr, fun g hg ↦ ?_⟩
    exact eGH.symm.injective ((hχ_f (eGH.symm g) (by simpa [χ'] using hg)).trans
      (map_one eGH.symm).symm)
  have hcomp : (fun σ : K ≃ₐ[ℚ] K ↦ χ' ((e.trans eGH) σ)) = fun σ ↦ χ (e σ) := by
    ext σ; simp [χ']
  simpa only [hcomp] using hspec K hfin hgal (e.trans eGH) hDK hnot χ' hχ'_faith

/-- Equivalence of `HasBoundedDiscrShortEuler` across a group isomorphism `eGH : H ≃* G`. -/
theorem hasBoundedDiscrShortEuler_iff_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (eGH : H ≃* G) : HasBoundedDiscrShortEuler H ↔ HasBoundedDiscrShortEuler G :=
  ⟨hasBoundedDiscrShortEuler_of_mulEquiv eGH.symm, hasBoundedDiscrShortEuler_of_mulEquiv eGH⟩

/-- **Core complex analytic bridge for a faithful irreducible character `χ` on `K`**: combines a
full complex local-log short Euler representation at cutoff `(log |d_K|)^1` with
`|G|⁻¹ log |d_K| ≤ log q(χ) ≤ log |d_K|` and
`norm_sum_artinLocalLog_sub_sum_artinFrobAvg_two_cutoffs_le` to
deduce the full complex `artinFrobAvg` short Euler representation at cutoff `(log q(χ))^δ`. -/
theorem shortEuler_of_boundedDiscr_faithful {G : Type*} [Group G] [Finite G]
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] [IsGalois ℚ K]
    (e : (K ≃ₐ[ℚ] K) ≃* G) {χ : G → ℂ} (hχ : χ ∈ faithfulIrreducibleCharacters G)
    {C_BD δ : ℝ} (hδ : 0 < δ)
    (hD_ge : Real.exp (2 * (Nat.card G : ℝ)) ≤ ((NumberField.discr K).natAbs : ℝ))
    (hX_ge : 2 ≤ (Real.log (artinConductor ℚ K (fun σ ↦ χ (e σ)))) ^ δ)
    (hBD : ∃ z : ℂ, ‖z‖ ≤ C_BD ∧
      artinLFunction ℚ K (fun σ ↦ χ (e σ)) 1 = Complex.exp
        ((∑ p ∈ (Finset.Icc 1 ⌊(Real.log ((NumberField.discr K).natAbs : ℝ)) ^ (1 : ℝ)⌋₊).filter
          Nat.Prime,
          if hp : p.Prime then artinLocalLog ℚ K (fun σ ↦ χ (e σ)) (ratPrimeIdeal p hp) 1
          else 0) + z)) :
    let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
    let qK : ℝ := artinConductor ℚ K χK
    Real.exp 2 ≤ qK ∧
    ∃ z' : ℂ, ‖z'‖ ≤ C_BD + 4 * (χ 1).re +
        (χ 1).re * (|Real.log δ| + 2 * (0 - Real.log (Nat.card G : ℝ)⁻¹) + 60) ∧
      artinLFunction ℚ K χK 1 = Complex.exp
        ((∑ p ∈ (Finset.Icc 1 ⌊(Real.log qK) ^ δ⌋₊).filter Nat.Prime,
          if hp : p.Prime then artinFrobAvg ℚ K χK (ratPrimeIdeal p hp) / (p : ℂ)
          else 0) + z') := by
  obtain ⟨hχ_irr, hχ_faith⟩ := mem_faithfulIrreducibleCharacters_iff.mp hχ
  set χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
  set qK : ℝ := artinConductor ℚ K χK
  set DK : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hcard_eq : Nat.card (K ≃ₐ[ℚ] K) = Nat.card G := Nat.card_congr e.toEquiv
  have hχK_irr : χK ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K) :=
    comp_mem_irreducibleCharacters e hχ_irr
  have hχK_faith : ∀ σ : K ≃ₐ[ℚ] K, χK σ = χK 1 → σ = 1 := fun σ hσ ↦
    e.injective (by rw [map_one]; exact hχ_faith (e σ) (by simpa [χK] using hσ))
  have hlog_lo : (Nat.card G : ℝ)⁻¹ * Real.log DK ≤ Real.log qK := by
    rw [← hcard_eq]
    exact card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_faithful_irreducible
      hχK_irr hχK_faith
  have hlog_hi : Real.log qK ≤ 1 * Real.log DK := by
    rw [one_mul]; exact log_artinConductor_le_log_natAbs_discr hχK_irr
  have hG_ge1 : (1 : ℝ) ≤ Nat.card G := Nat.one_le_cast.mpr Nat.card_pos
  have hG_pos : (0 : ℝ) < Nat.card G := by linarith
  have hlogD_ge : 2 * (Nat.card G : ℝ) ≤ Real.log DK := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD_ge
  have hD_exp2 : Real.exp 2 ≤ DK :=
    (Real.exp_le_exp.mpr (by nlinarith : (2 : ℝ) ≤ 2 * (Nat.card G : ℝ))).trans hD_ge
  have hlogq_ge2 : 2 ≤ Real.log qK := by
    calc (2 : ℝ) = (Nat.card G : ℝ)⁻¹ * (2 * (Nat.card G : ℝ)) := by field_simp [hG_pos.ne']
      _ ≤ (Nat.card G : ℝ)⁻¹ * Real.log DK := mul_le_mul_of_nonneg_left hlogD_ge (by positivity)
      _ ≤ Real.log qK := hlog_lo
  have hq_exp2 : Real.exp 2 ≤ qK := by
    have hq_pos : 0 < qK := artinConductor_pos χK
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr hlogq_ge2
  refine ⟨hq_exp2, ?_⟩
  obtain ⟨z, hz, hexp⟩ := hBD
  rw [Real.rpow_one] at hexp
  have hnorm_bound : ∀ σ : K ≃ₐ[ℚ] K, ‖χK σ‖ ≤ (χ 1).re := fun σ ↦
    norm_irreducibleCharacter_le hχ_irr (e σ)
  have hlogD_ge2 : 2 ≤ Real.log DK := by nlinarith
  have hcmp := norm_sum_artinLocalLog_sub_sum_artinFrobAvg_two_cutoffs_le
    hnorm_bound hlogD_ge2 hX_ge
  have hll := abs_log_log_log_sub_rpow_le (a₁ := (Nat.card G : ℝ)⁻¹) (a₂ := 1)
    (inv_pos.mpr hG_pos) (inv_le_one_of_one_le₀ hG_ge1) le_rfl hδ hD_exp2 hq_exp2 hlog_lo hlog_hi
  rw [Real.log_one] at hll
  have hχ1_nn : 0 ≤ (χ 1).re := (norm_nonneg _).trans (hnorm_bound 1)
  set S_loc : ℂ := ∑ p ∈ (Finset.Icc 1 ⌊Real.log DK⌋₊).filter Nat.Prime,
    if hp : p.Prime then artinLocalLog ℚ K χK (ratPrimeIdeal p hp) 1 else 0
  set S_frob : ℂ := ∑ p ∈ (Finset.Icc 1 ⌊(Real.log qK) ^ δ⌋₊).filter Nat.Prime,
    if hp : p.Prime then artinFrobAvg ℚ K χK (ratPrimeIdeal p hp) / (p : ℂ) else 0
  refine ⟨(S_loc - S_frob) + z, ?_, ?_⟩
  · have htri : ‖(S_loc - S_frob) + z‖ ≤ ‖S_loc - S_frob‖ + ‖z‖ := norm_add_le _ _
    have hmul_ll := mul_le_mul_of_nonneg_left hll hχ1_nn
    linarith
  · rw [hexp]; congr 1; ring

/-! ### 2. Unconditional theorem under standard Lean axioms for finite commutative groups -/

section AbelianShortEuler

private theorem faithfulIrreducible_commGroup_linear {G : Type*} [CommGroup G]
    {χ : G → ℂ} (hχ : χ ∈ faithfulIrreducibleCharacters G) :
    ∃ ψ : G →* ℂˣ, Function.Injective ψ ∧ χ = fun g ↦ (ψ g : ℂ) := by
  obtain ⟨hχ_irr, hχ_faith⟩ := mem_faithfulIrreducibleCharacters_iff.mp hχ
  obtain ⟨d, ρ, hρ_irr, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ_irr
  let W : FDRep ℂ G := FDRep.of ρ
  have _ : Representation.IsIrreducible W.ρ := hρ_irr
  have _ : CategoryTheory.Simple W := FDRep.simple_of_isIrreducible W
  have hcomm : ∀ g h : G, Commute (W.ρ g) (W.ρ h) := fun g h ↦ by
    change ρ g * ρ h = ρ h * ρ g; rw [← map_mul, mul_comm g h, map_mul]
  obtain ⟨ψ, hψ_char⟩ := FDRep.exists_character_eq_of_commute W hcomm
  have hchar_eq : ρ.character = fun g ↦ (ψ g : ℂ) := hψ_char
  refine ⟨ψ, ?_, hchar_eq⟩
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg; apply hχ_faith g; rw [hchar_eq]
  change (ψ g : ℂ) = (ψ 1 : ℂ); rw [MonoidHom.mem_ker.mp hg, map_one]

private theorem abelian_field_eq_of_primitiveArtinCharacter_eq
    {K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [NumberField K₁] [IsAbelianGalois ℚ K₁] [NumberField K₂] [IsAbelianGalois ℚ K₂]
    {ψ₁ : (K₁ ≃ₐ[ℚ] K₁) →* ℂˣ} {ψ₂ : (K₂ ≃ₐ[ℚ] K₂) →* ℂˣ}
    (hinj₁ : Function.Injective ψ₁) (hinj₂ : Function.Injective ψ₂)
    (heq : ClassFieldTheory.primitiveArtinCharacter ℚ K₁ ψ₁ =
      ClassFieldTheory.primitiveArtinCharacter ℚ K₂ ψ₂) : K₁ = K₂ := by
  have hhecke : ClassFieldTheory.artinHeckeCharacter ℚ K₁ ψ₁ =
      ClassFieldTheory.artinHeckeCharacter ℚ K₂ ψ₂ := by
    rw [← ClassFieldTheory.ofRayClassCharacter_character_primitiveArtinCharacter ℚ K₁ ψ₁,
      ← ClassFieldTheory.ofRayClassCharacter_character_primitiveArtinCharacter ℚ K₂ ψ₂, heq]
  have hnorm_eq : ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
      [NumberField K] [IsAbelianGalois ℚ K] {ψ : (K ≃ₐ[ℚ] K) →* ℂˣ},
      Function.Injective ψ →
      (GlobalNumberFields.ideleClassNormMap ℚ K :
        NumberField.IdeleClassGroup (𝓞 K) K →* NumberField.IdeleClassGroup (𝓞 ℚ) ℚ).range =
        (ClassFieldTheory.artinHeckeCharacter ℚ K ψ :
          NumberField.IdeleClassGroup (𝓞 ℚ) ℚ →* ℂˣ).ker := fun {K} _ _ {ψ} hinj ↦ by
    have htop : IntermediateField.fixedField ψ.ker = (⊤ : IntermediateField ℚ K) := by
      rw [(MonoidHom.ker_eq_bot_iff ψ).mpr hinj, IntermediateField.fixedField_bot]
    rw [← GlobalNumberFields.range_ideleClassNormMap_eq_of_algEquiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv),
      ClassFieldTheory.range_ideleClassNormMap_fixedField_ker]
  have hrange : (GlobalNumberFields.ideleClassNormMap ℚ K₁ :
        NumberField.IdeleClassGroup (𝓞 K₁) K₁ →* NumberField.IdeleClassGroup (𝓞 ℚ) ℚ).range =
      (GlobalNumberFields.ideleClassNormMap ℚ K₂ :
        NumberField.IdeleClassGroup (𝓞 K₂) K₂ →* NumberField.IdeleClassGroup (𝓞 ℚ) ℚ).range := by
    rw [hnorm_eq hinj₁, hnorm_eq hinj₂, hhecke]
  obtain ⟨f₁₂⟩ :=
    (ClassFieldTheory.range_ideleClassNormMap_le_iff_nonempty_algHom K₂ K₁).mp hrange.ge
  obtain ⟨f₂₁⟩ :=
    (ClassFieldTheory.range_ideleClassNormMap_le_iff_nonempty_algHom K₁ K₂).mp hrange.le
  refine le_antisymm ?_ ?_
  · rw [← AlgHom.fieldRange_of_normal (E := K₁) (K₂.val.comp f₁₂)]
    rintro _ ⟨x, rfl⟩; exact (f₁₂ x).2
  · rw [← AlgHom.fieldRange_of_normal (E := K₂) (K₁.val.comp f₂₁)]
    rintro _ ⟨x, rfl⟩; exact (f₂₁ x).2

private theorem primitiveRayClassToDirichlet_apply_eq_artinFrobAvg
    {K : Type} [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (ψ : (K ≃ₐ[ℚ] K) →* ℂˣ) (p : ℕ) (hp : p.Prime) :
    (primitiveRayClassToDirichlet (ClassFieldTheory.primitiveArtinCharacter ℚ K ψ)).2 p =
      artinFrobAvg ℚ K (fun σ ↦ (ψ σ : ℂ)) (ratPrimeIdeal p hp) := by
  set P := ClassFieldTheory.primitiveArtinCharacter ℚ K ψ
  let Q := (HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) (ratPrimeIdeal p hp)).choose
  have hQ_under : Q.under (𝓞 ℚ) = ratPrimeIdeal p hp :=
    (HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) (ratPrimeIdeal p hp)).choose_spec
  have _ : Q.asIdeal.LiesOver (ratPrimeIdeal p hp).asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal hQ_under).symm⟩
  obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt ℚ Q.asIdeal Q.ne_bot
  have hclass : (fun σ : K ≃ₐ[ℚ] K ↦ (ψ σ : ℂ)) ∈ TauCeti.ClassFunction ℂ (K ≃ₐ[ℚ] K) :=
    TauCeti.ClassFunction.mem_iff.mpr fun x y ↦ by
      rw [map_mul, map_mul, map_inv, mul_comm (ψ y) (ψ x), mul_assoc, mul_inv_cancel, mul_one]
  have hfavg : artinFrobAvg ℚ K (fun σ ↦ (ψ σ : ℂ)) (ratPrimeIdeal p hp) =
      P.character.toMultiplicativeIdealWeight (ratPrimeIdeal p hp).asIdeal := by
    let _ : Fintype (Q.asIdeal.inertia (K ≃ₐ[ℚ] K)) := Fintype.ofFinite _
    rw [artinFrobAvg_def, artinFrobAvgPow_eq_of_isArithFrobAt ℚ K hclass Q hφ 1, pow_one,
      show ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ (φ * j.1) : ℂ) =
        (ψ φ : ℂ) * ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ j.1 : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Units.val_mul]]
    by_cases hI : Q.asIdeal.inertia (K ≃ₐ[ℚ] K) ≤ ψ.ker
    · rw [ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_inertia_le ψ Q hI hφ]
      have htriv : ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ j.1 : ℂ) =
          (Nat.card (Q.asIdeal.inertia (K ≃ₐ[ℚ] K)) : ℂ) := by
        simp [fun j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K) ↦ show (ψ j.1 : ℂ) = 1 by
          rw [MonoidHom.mem_ker.mp (hI j.2), Units.val_one], ← Nat.card_eq_fintype_card]
      rw [htriv, mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_one]
    · rw [ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_not_inertia_le ψ Q hI]
      obtain ⟨τ, hτI, hτker⟩ := Set.not_subset.mp hI
      have hτ1 : (ψ τ : ℂ) ≠ 1 := fun h ↦ hτker (MonoidHom.mem_ker.mpr (Units.ext h))
      have hshift : (ψ τ : ℂ) * ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ j.1 : ℂ) =
          ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ j.1 : ℂ) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτI⟩ : Q.asIdeal.inertia (K ≃ₐ[ℚ] K))) _ _
          fun j ↦ by simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, Units.val_mul]
      have hsum0 : ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ j.1 : ℂ) = 0 :=
        (mul_eq_zero.mp (by linear_combination hshift :
          ((ψ τ : ℂ) - 1) * ∑ j : Q.asIdeal.inertia (K ≃ₐ[ℚ] K), (ψ j.1 : ℂ) = 0)).resolve_left
          (sub_ne_zero.mpr hτ1)
      rw [hsum0, mul_zero, mul_zero]
  rw [hfavg]
  let q := Ideal.absNorm P.conductor.finitePart
  let hq : q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.conductor.finitePart_ne_bot
  let η : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.ratModulus q hq) :=
    P.character.induced (GlobalNumberFields.dvd_ratModulus_absNorm P.conductor)
  have hsupp_eq : P.conductor.support = (GlobalNumberFields.ratModulus q hq).support := by
    ext v; simp only [GlobalNumberFields.Modulus.mem_support_iff,
      GlobalNumberFields.ratModulus_finitePart]
    rw [Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
  have hw_eq : P.character.toMultiplicativeIdealWeight (ratPrimeIdeal p hp).asIdeal =
      η.toMultiplicativeIdealWeight (ratPrimeIdeal p hp).asIdeal := by
    have hval := congrArg (fun u : UnitaryIdealWeight ℚ ↦ u.1 (ratPrimeIdeal p hp).asIdeal)
      (GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_induced
        (GlobalNumberFields.dvd_ratModulus_absNorm P.conductor) P.character)
    simp only [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
      UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply] at hval
    by_cases hv : ratPrimeIdeal p hp ∈ (GlobalNumberFields.ratModulus q hq).support
    · have hnotP : ¬ Ideal.IsPrimeTo (ratPrimeIdeal p hp).asIdeal P.conductor.support := by
        rw [Ideal.isPrimeTo_asIdeal_iff]; exact not_not.mpr (hsupp_eq.symm ▸ hv)
      have hnotQ : ¬ Ideal.IsPrimeTo (ratPrimeIdeal p hp).asIdeal
          (GlobalNumberFields.ratModulus q hq).support := by
        rw [Ideal.isPrimeTo_asIdeal_iff]; exact not_not.mpr hv
      rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
          P.character hnotP,
        GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
          η hnotQ]
    · have hgood : Ideal.IsPrimeTo (ratPrimeIdeal p hp).asIdeal
          ((GlobalNumberFields.ratModulus q hq).support : Set (HeightOneSpectrum (𝓞 ℚ))) :=
        Ideal.isPrimeTo_asIdeal_iff.mpr (Finset.mem_coe.not.mpr hv)
      rw [ite_eq_left hgood] at hval; exact hval.symm
  rw [hw_eq]
  change GlobalNumberFields.ratDirichletEquiv q hq η p =
    η.toMultiplicativeIdealWeight (ratPrimeIdeal p hp).asIdeal
  by_cases hv : ratPrimeIdeal p hp ∈ (GlobalNumberFields.ratModulus q hq).support
  · have hnotQ : ¬ Ideal.IsPrimeTo (ratPrimeIdeal p hp).asIdeal
        (GlobalNumberFields.ratModulus q hq).support := by
      rw [Ideal.isPrimeTo_asIdeal_iff]; exact not_not.mpr hv
    rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
      η hnotQ]
    have hpq : p ∣ q := by
      have hm := GlobalNumberFields.mem_ratModulus_support_iff.mp hv
      rwa [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
        absNorm_ratPrimeIdeal p hp] at hm
    exact MulChar.map_nonunit _ (by
      rw [ZMod.isUnit_iff_coprime]; intro hcop
      exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpq)))
  · have hgood : Ideal.IsPrimeTo (ratPrimeIdeal p hp).asIdeal
        (GlobalNumberFields.ratModulus q hq).support :=
      Ideal.isPrimeTo_asIdeal_iff.mpr (Finset.mem_coe.not.mpr hv)
    rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo η hgood]
    let Ip : GlobalNumberFields.integralIdealsPrimeTo (GlobalNumberFields.ratModulus q hq) :=
      ⟨(ratPrimeIdeal p hp).asIdeal,
        NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hgood)⟩
    have heq_dir := GlobalNumberFields.ratDirichletEquiv_absNorm η Ip
    change GlobalNumberFields.ratDirichletEquiv q hq η (p : ZMod q) = (η.onIdeals Ip : ℂ)
    rwa [show Ideal.absNorm (Ip : Ideal (𝓞 ℚ)) = p from absNorm_ratPrimeIdeal p hp] at heq_dir

private theorem abelian_shortEuler_of_notMem_exc {G : Type*} [CommGroup G] [Finite G]
    {A C_ab : ℝ} (hA : 0 < A)
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] [IsAbelianGalois ℚ K]
    (e : (K ≃ₐ[ℚ] K) ≃* G)
    (hD_gt : Real.exp ((Nat.card G : ℝ) * max 2 ((2 : ℝ) ^ (1 / A))) <
      ((NumberField.discr K).natAbs : ℝ))
    {χ : G → ℂ} (hχ : χ ∈ faithfulIrreducibleCharacters G)
    {ψ : G →* ℂˣ} (hχ_eq : χ = fun g ↦ (ψ g : ℂ))
    {z : ℂ} (hz : ‖z‖ ≤ C_ab)
    (hexp : heckeLFunctionC
        (ClassFieldTheory.primitiveArtinCharacter ℚ K (ψ.comp e.toMonoidHom)).character 1 =
      Complex.exp
        ((∑ p ∈ Nat.primesLE
            ⌊(Real.log (artinConductor ℚ K (fun σ ↦ ((ψ.comp e.toMonoidHom) σ : ℂ)))) ^ A⌋₊,
            (primitiveRayClassToDirichlet
              (ClassFieldTheory.primitiveArtinCharacter ℚ K
                (ψ.comp e.toMonoidHom))).2 p / (p : ℂ)) + z)) :
    let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
    ∃ z' : ℂ, ‖z'‖ ≤ C_ab + 4 + (2 * (0 - Real.log (Nat.card G : ℝ)⁻¹) + 60) ∧
      artinLFunction ℚ K χK 1 = Complex.exp
        ((∑ p ∈ (Finset.Icc 1 ⌊(Real.log ((NumberField.discr K).natAbs : ℝ)) ^ A⌋₊).filter
            Nat.Prime,
          if hp : p.Prime then artinLocalLog ℚ K χK (ratPrimeIdeal p hp) 1 else 0) + z') := by
  let ψK : (K ≃ₐ[ℚ] K) →* ℂˣ := ψ.comp e.toMonoidHom
  let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
  have hχK_eq : χK = fun σ ↦ (ψK σ : ℂ) := by ext σ; simp [χK, ψK, hχ_eq]
  have hL_eq : artinLFunction ℚ K χK 1 =
      heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter ℚ K ψK).character 1 := by
    rw [hχK_eq, artinLFunction_linear ℚ K ψK 1, abelianHeckeL_def]
  set DK : ℝ := ((NumberField.discr K).natAbs : ℝ)
  set qK : ℝ := artinConductor ℚ K χK
  set M_th : ℝ := max 2 ((2 : ℝ) ^ (1 / A))
  have hM_ge2 : (2 : ℝ) ≤ M_th := le_max_left _ _
  have hM_ge2A : (2 : ℝ) ^ (1 / A) ≤ M_th := le_max_right _ _
  have hG_ge1 : (1 : ℝ) ≤ Nat.card G := Nat.one_le_cast.mpr Nat.card_pos
  have hG_pos : (0 : ℝ) < Nat.card G := by linarith
  have hlogD_ge : (Nat.card G : ℝ) * M_th ≤ Real.log DK := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD_gt.le
  obtain ⟨hχ_irr, hχ_faith⟩ := mem_faithfulIrreducibleCharacters_iff.mp hχ
  have hχK_irr : χK ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K) :=
    comp_mem_irreducibleCharacters e hχ_irr
  have hχK_faith : ∀ σ : K ≃ₐ[ℚ] K, χK σ = χK 1 → σ = 1 := fun σ hσ ↦
    e.injective (by rw [map_one]; exact hχ_faith (e σ) (by simpa [χK] using hσ))
  have hlog_lo : (Nat.card G : ℝ)⁻¹ * Real.log DK ≤ Real.log qK := by
    rw [← Nat.card_congr e.toEquiv]
    exact card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_faithful_irreducible
      hχK_irr hχK_faith
  have hlog_hi : Real.log qK ≤ 1 * Real.log DK := by
    rw [one_mul]; exact log_artinConductor_le_log_natAbs_discr hχK_irr
  have hlogq_geM : M_th ≤ Real.log qK := by
    calc M_th = (Nat.card G : ℝ)⁻¹ * ((Nat.card G : ℝ) * M_th) := by field_simp [hG_pos.ne']
      _ ≤ (Nat.card G : ℝ)⁻¹ * Real.log DK := mul_le_mul_of_nonneg_left hlogD_ge (by positivity)
      _ ≤ Real.log qK := hlog_lo
  have hlogD_geM : M_th ≤ Real.log DK :=
    (le_mul_of_one_le_left (by linarith) hG_ge1).trans hlogD_ge
  have hD_exp2 : Real.exp 2 ≤ DK := by
    have hD_pos : 0 < DK := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
    rw [← Real.exp_log hD_pos]; exact Real.exp_le_exp.mpr (hM_ge2.trans hlogD_geM)
  have hq_exp2 : Real.exp 2 ≤ qK := by
    have hq_pos : 0 < qK := artinConductor_pos χK
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr (hM_ge2.trans hlogq_geM)
  set X₁ : ℝ := (Real.log DK) ^ A
  set X₂ : ℝ := (Real.log qK) ^ A
  have h2_eq : (2 : ℝ) = ((2 : ℝ) ^ (1 / A)) ^ A := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hA.ne', Real.rpow_one]
  have hX₁_ge2 : 2 ≤ X₁ := by
    rw [h2_eq]; exact Real.rpow_le_rpow (by positivity) (hM_ge2A.trans hlogD_geM) hA.le
  have hX₂_ge2 : 2 ≤ X₂ := by
    rw [h2_eq]; exact Real.rpow_le_rpow (by positivity) (hM_ge2A.trans hlogq_geM) hA.le
  have hsum_dir :
      (∑ p ∈ Nat.primesLE ⌊X₂⌋₊,
        (primitiveRayClassToDirichlet
          (ClassFieldTheory.primitiveArtinCharacter ℚ K ψK)).2 p / (p : ℂ)) =
      ∑ p ∈ (Finset.Icc 1 ⌊X₂⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinFrobAvg ℚ K χK (ratPrimeIdeal p hp) / (p : ℂ) else 0 := by
    have hset : Nat.primesLE ⌊X₂⌋₊ = (Finset.Icc 1 ⌊X₂⌋₊).filter Nat.Prime := by
      ext p; simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩⟩
    rw [hset]; refine Finset.sum_congr rfl fun p hpS ↦ ?_
    have hp : p.Prime := (Finset.mem_filter.mp hpS).2
    rw [dite_eq_left hp, primitiveRayClassToDirichlet_apply_eq_artinFrobAvg ψK p hp, ← hχK_eq]
  have hnorm1 : ∀ σ : K ≃ₐ[ℚ] K, ‖χK σ‖ ≤ 1 := fun σ ↦
    (norm_irreducibleCharacter_le hχK_irr σ).trans_eq (by simp [hχK_eq])
  have hcmp := norm_sum_artinLocalLog_sub_sum_artinFrobAvg_two_cutoffs_le hnorm1 hX₁_ge2 hX₂_ge2
  have hll_diff : |Real.log (Real.log X₁) - Real.log (Real.log X₂)| ≤
      2 * (0 - Real.log (Nat.card G : ℝ)⁻¹) := by
    have hlogD_pos : 0 < Real.log DK := lt_of_lt_of_le two_pos (hM_ge2.trans hlogD_geM)
    have hlogq_pos : 0 < Real.log qK := lt_of_lt_of_le two_pos (hM_ge2.trans hlogq_geM)
    have hllD_pos : 0 < Real.log (Real.log DK) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (hM_ge2.trans hlogD_geM))
    have hllq_pos : 0 < Real.log (Real.log qK) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (hM_ge2.trans hlogq_geM))
    rw [Real.log_rpow hlogD_pos, Real.log_rpow hlogq_pos,
      Real.log_mul hA.ne' hllD_pos.ne', Real.log_mul hA.ne' hllq_pos.ne', add_sub_add_left_eq_sub]
    simpa only [Real.rpow_one, Real.log_one, abs_zero, zero_add] using
      abs_log_log_log_sub_rpow_le (a₁ := (Nat.card G : ℝ)⁻¹) (a₂ := 1) (δ := 1)
        (inv_pos.mpr hG_pos) (inv_le_one_of_one_le₀ hG_ge1) le_rfl one_pos hD_exp2 hq_exp2
        hlog_lo hlog_hi
  set S_loc : ℂ := ∑ p ∈ (Finset.Icc 1 ⌊X₁⌋₊).filter Nat.Prime,
    if hp : p.Prime then artinLocalLog ℚ K χK (ratPrimeIdeal p hp) 1 else 0
  set S_frob : ℂ := ∑ p ∈ (Finset.Icc 1 ⌊X₂⌋₊).filter Nat.Prime,
    if hp : p.Prime then artinFrobAvg ℚ K χK (ratPrimeIdeal p hp) / (p : ℂ) else 0
  refine ⟨(S_frob - S_loc) + z, ?_, ?_⟩
  · have htri : ‖(S_frob - S_loc) + z‖ ≤ ‖S_frob - S_loc‖ + ‖z‖ := norm_add_le _ _
    rw [norm_sub_rev] at htri; linarith
  · rw [hL_eq, hexp, ← hχK_eq, hsum_dir]; congr 1; ring

/-- **Unconditional theorem under standard Lean axioms**: every finite commutative group `G`
satisfies
`HasBoundedDiscrShortEuler G`. -/
theorem hasBoundedDiscrShortEuler_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    HasBoundedDiscrShortEuler G := by
  classical
  rw [hasBoundedDiscrShortEuler_def]
  intro A ε hA hε
  by_cases hsub : Subsingleton G
  · refine ⟨1, zero_lt_one, fun Q hQ ↦ ⟨{⊥}, ?_, fun K hfin hgal e _ hnot _ _ ↦ ?_⟩⟩
    · simp only [Finset.card_singleton, Nat.cast_one, one_mul]; exact Real.one_le_rpow hQ hε.le
    · let _ : FiniteDimensional ℚ K := hfin; let _ : IsGalois ℚ K := hgal
      have hcard1 : Nat.card (K ≃ₐ[ℚ] K) = 1 :=
        (Nat.card_congr e.toEquiv).trans (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩)
      exact absurd (Finset.mem_singleton.mpr (IntermediateField.finrank_eq_one_iff.mp
        ((IsGalois.card_aut_eq_finrank ℚ K).symm.trans hcard1))) hnot
  · have _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨C_ab, hCab_pos, hAb⟩ := exists_shortEuler_abelianArtin_rat hε hA
    set D_th : ℝ := Real.exp ((Nat.card G : ℝ) * max 2 ((2 : ℝ) ^ (1 / A)))
    let S_small : Set {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K} :=
      {K | Module.finrank ℚ K.1 ≤ Nat.card G ∧
        have : _root_.NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
        ((NumberField.discr K.1).natAbs : ℝ) ≤ D_th}
    have hS_fin : S_small.Finite :=
      PaperLib.NumberField.finite_setOf_finrank_le_natAbs_discr_le
        (AlgebraicClosure ℚ) (Nat.card G) D_th
    let Exc_small : Finset (IntermediateField ℚ (AlgebraicClosure ℚ)) :=
      hS_fin.toFinset.image Subtype.val
    let C_err : ℝ := C_ab + 4 + (2 * (0 - Real.log (Nat.card G : ℝ)⁻¹) + 60)
    have hlogG_np : Real.log (Nat.card G : ℝ)⁻¹ ≤ 0 :=
      Real.log_nonpos (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Nat.card_pos))
    have hCerr_pos : 0 < C_err := by simp only [C_err]; linarith
    set C_tot : ℝ := max C_err (C_ab * (2 : ℝ) ^ ε + (Exc_small.card : ℝ))
    refine ⟨C_tot, lt_of_lt_of_le hCerr_pos (le_max_left _ _), fun Q hQ ↦ ?_⟩
    set Q_nat : ℕ := max 2 ⌈Q⌉₊
    obtain ⟨Exc_dir, hExc_dir_card, hExc_dir_spec⟩ := hAb Q_nat (le_max_left _ _)
    let HasField (d : Σ q : ℕ, DirichletCharacter ℂ q) : Prop :=
      ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ))
        (hfin : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K) (_ : IsAbelianGalois ℚ K)
        (ψK : (K ≃ₐ[ℚ] K) →* ℂˣ),
        let _ : FiniteDimensional ℚ K := hfin
        let _ : NumberField K := NumberField.of_module_finite ℚ K
        Function.Injective ψK ∧
        primitiveRayClassToDirichlet (ClassFieldTheory.primitiveArtinCharacter ℚ K ψK) = d
    let pickField (d : Σ q : ℕ, DirichletCharacter ℂ q) :
        IntermediateField ℚ (AlgebraicClosure ℚ) := if h : HasField d then h.choose else ⊥
    let Exc_dir_fields := (Exc_dir.filter HasField).image pickField
    let Exc := Exc_dir_fields ∪ Exc_small
    refine ⟨Exc, ?_, fun K hfin hgal e hDK_le hK_notExc χ hχ ↦ ?_⟩
    · have hQnat_le : (Q_nat : ℝ) ≤ 2 * Q := by
        simp only [Q_nat, Nat.cast_max, Nat.cast_ofNat]
        exact max_le (by linarith) (by linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)).le])
      have hcard_le : (Exc.card : ℝ) ≤ (Exc_dir.card : ℝ) + (Exc_small.card : ℝ) := by
        exact_mod_cast (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)
      have hdir_le : (Exc_dir.card : ℝ) ≤ C_ab * (2 : ℝ) ^ ε * Q ^ ε :=
        calc (Exc_dir.card : ℝ) ≤ C_ab * (Q_nat : ℝ) ^ ε := hExc_dir_card
          _ ≤ C_ab * (2 * Q) ^ ε :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQnat_le hε.le)
                hCab_pos.le
          _ = C_ab * (2 : ℝ) ^ ε * Q ^ ε := by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
      have hsmall_le : (Exc_small.card : ℝ) ≤ (Exc_small.card : ℝ) * Q ^ ε :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hQ hε.le)
      calc (Exc.card : ℝ) ≤ (Exc_dir.card : ℝ) + (Exc_small.card : ℝ) := hcard_le
        _ ≤ (C_ab * (2 : ℝ) ^ ε + (Exc_small.card : ℝ)) * Q ^ ε := by linarith
        _ ≤ C_tot * Q ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · let _ : FiniteDimensional ℚ K := hfin
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : IsGalois ℚ K := hgal
      let _ : IsMulCommutative (K ≃ₐ[ℚ] K) :=
        ⟨⟨fun σ τ ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
      have hK_ab : IsAbelianGalois ℚ K := {}
      have hD_gt : D_th < ((NumberField.discr K).natAbs : ℝ) := by
        by_contra hle; push Not at hle
        refine hK_notExc (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨K, hfin⟩, hS_fin.mem_toFinset.mpr ⟨?_, ?_⟩, rfl⟩))
        · rw [← IsGalois.card_aut_eq_finrank ℚ K, Nat.card_congr e.toEquiv]
        · convert hle using 1
      obtain ⟨ψ, hψ_inj, hχ_eq⟩ := faithfulIrreducible_commGroup_linear hχ
      let ψK : (K ≃ₐ[ℚ] K) →* ℂˣ := ψ.comp e.toMonoidHom
      have hψK_inj : Function.Injective ψK := hψ_inj.comp e.injective
      have hψK_ne1 : ψK ≠ 1 := fun h1 ↦ by
        obtain ⟨g, hg⟩ := exists_ne (1 : G)
        exact hg (hψ_inj ((show ψ g = 1 by
          simpa [ψK] using DFunLike.congr_fun h1 (e.symm g)).trans (map_one ψ).symm))
      have hcond_le : artinConductor ℚ K (fun σ ↦ (ψK σ : ℂ)) ≤ (Q_nat : ℝ) := by
        have hχK_irr : (fun σ ↦ (ψK σ : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K) := by
          simpa [hχ_eq, ψK] using
            comp_mem_irreducibleCharacters e (mem_faithfulIrreducibleCharacters_iff.mp hχ).1
        have hleD :
            artinConductor ℚ K (fun σ ↦ (ψK σ : ℂ)) ≤ ((NumberField.discr K).natAbs : ℝ) := by
          have hpos1 : 0 < artinConductor ℚ K (fun σ ↦ (ψK σ : ℂ)) := artinConductor_pos _
          have hpos2 : 0 < ((NumberField.discr K).natAbs : ℝ) :=
            Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
          rw [← Real.exp_log hpos1, ← Real.exp_log hpos2, Real.exp_le_exp]
          exact log_artinConductor_le_log_natAbs_discr hχK_irr
        exact hleD.trans (hDK_le.trans ((Nat.le_ceil Q).trans
          (Nat.cast_le.mpr (le_max_right 2 ⌈Q⌉₊))))
      have hd_notExc :
          primitiveRayClassToDirichlet (ClassFieldTheory.primitiveArtinCharacter ℚ K ψK) ∉
            Exc_dir := fun hd_mem ↦ by
        set d := primitiveRayClassToDirichlet (ClassFieldTheory.primitiveArtinCharacter ℚ K ψK)
        have hhas : HasField d := ⟨K, hfin, hgal, hK_ab, ψK, hψK_inj, rfl⟩
        refine hK_notExc (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_mem, hhas⟩, ?_⟩))
        simp only [pickField, dite_eq_left hhas]
        obtain ⟨hfin', hgal', hK_ab', ψK', hψK'_inj, hd'⟩ := hhas.choose_spec
        let K' := hhas.choose
        let _ : FiniteDimensional ℚ K' := hfin'
        let _ : NumberField K' := NumberField.of_module_finite ℚ K'
        let _ : IsGalois ℚ K' := hgal'; let _ : IsAbelianGalois ℚ K' := hK_ab'
        have hprim_eq : ClassFieldTheory.primitiveArtinCharacter ℚ K' ψK' =
            ClassFieldTheory.primitiveArtinCharacter ℚ K ψK := by
          set P₁ := ClassFieldTheory.primitiveArtinCharacter ℚ K' ψK'
          set P₂ := ClassFieldTheory.primitiveArtinCharacter ℚ K ψK
          have hnz₁ : NeZero (primitiveRayClassToDirichlet P₁).1 :=
            ⟨Ideal.absNorm_eq_zero_iff.not.mpr P₁.conductor.finitePart_ne_bot⟩
          have hnz₂ : NeZero (primitiveRayClassToDirichlet P₂).1 :=
            ⟨Ideal.absNorm_eq_zero_iff.not.mpr P₂.conductor.finitePart_ne_bot⟩
          have hfn : ∀ (x y : Σ q : ℕ, DirichletCharacter ℂ q) (hxy : x = y)
              (hx : NeZero x.1) (hy : NeZero y.1),
              @DirichletCharacter.toPrimitiveRayClassRat _ hx x.2 =
                @DirichletCharacter.toPrimitiveRayClassRat _ hy y.2 := by
            intro x _ rfl hx hy; rw [Subsingleton.elim hx hy]
          rw [← toPrimitiveRayClassRat_primitiveRayClassToDirichlet P₁,
            ← toPrimitiveRayClassRat_primitiveRayClassToDirichlet P₂]
          exact hfn _ _ hd' hnz₁ hnz₂
        exact abelian_field_eq_of_primitiveArtinCharacter_eq hψK'_inj hψK_inj hprim_eq
      obtain ⟨z, hz, hexp⟩ := hExc_dir_spec ψK hψK_ne1 hcond_le hd_notExc
      obtain ⟨z', hz', hexp'⟩ := abelian_shortEuler_of_notMem_exc hA e hD_gt hχ hχ_eq hz hexp
      exact ⟨z', hz'.trans (le_max_left _ _), hexp'⟩

/-- **Unconditional (under standard Lean axioms) corollary**: for every `2 ≤ n`, the order-`2`
quotient
`Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)` satisfies `HasBoundedDiscrShortEuler`. -/
theorem hasBoundedDiscrShortEuler_quotient_alternatingGroup {n : ℕ} (hn : 2 ≤ n) :
    HasBoundedDiscrShortEuler (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) := by
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let e : (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) ≃* ℤˣ :=
    (QuotientGroup.quotientMulEquivOfEq (alternatingGroup_eq_sign_ker (α := Fin n))).trans
      (QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign
        (Equiv.Perm.sign_surjective (Fin n)))
  rw [hasBoundedDiscrShortEuler_iff_of_mulEquiv e]
  exact hasBoundedDiscrShortEuler_of_commGroup ℤˣ

end AbelianShortEuler

/-! ### 3. Active `[Nontrivial]` witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness: `Multiplicative (ZMod 2)` satisfies
`HasBoundedDiscrShortEuler`. -/
theorem hasBoundedDiscrShortEuler_multiplicative_zmod_two :
    HasBoundedDiscrShortEuler (Multiplicative (ZMod 2)) :=
  hasBoundedDiscrShortEuler_of_commGroup (Multiplicative (ZMod 2))

/-- Active non-vacuity witness on `Multiplicative (ZMod 2)`: there exists a faithful irreducible
character sending the generator `Multiplicative.ofAdd 1` to `-1`. -/
theorem exists_mem_faithfulIrreducibleCharacters_multiplicative_zmod_two :
    ∃ χ ∈ faithfulIrreducibleCharacters (Multiplicative (ZMod 2)),
      χ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hmem (z : ZMod 2) : z = 0 ∨ z = 1 := by fin_cases z <;> [left; right] <;> rfl
  let ψ : Multiplicative (ZMod 2) →* ℂˣ :=
    { toFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        ext
        rcases hmem (Multiplicative.toAdd a) with ha | ha <;>
        rcases hmem (Multiplicative.toAdd b) with hb | hb <;>
        simp only [toAdd_mul, ha, hb, zero_add, add_zero, h11, h10, ↓reduceIte,
          Units.val_one, Units.val_neg, mul_one, one_mul, neg_mul_neg] }
  let ρ : Representation ℂ (Multiplicative (ZMod 2)) (Fin 1 → ℂ) :=
    { toFun := fun x ↦ (ψ x : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ))
      map_one' := by ext v i; simp
      map_mul' := fun a b ↦ by ext v i; simp [map_mul]; ring }
  have hρ_irr : ρ.IsIrreducible := Representation.isIrreducible_of_finrank_eq_one ρ (by simp)
  have hχ_eq (x : Multiplicative (ZMod 2)) : ρ.character x = (ψ x : ℂ) := by
    change LinearMap.trace ℂ (Fin 1 → ℂ) ((ψ x : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ))) = (ψ x : ℂ)
    rw [map_smul, LinearMap.trace_one, Module.finrank_fin_fun, Nat.cast_one, smul_eq_mul, mul_one]
  refine ⟨ρ.character, mem_faithfulIrreducibleCharacters_iff.mpr
    ⟨TauCeti.mem_irreducibleCharacters_iff.mpr ⟨1, ρ, hρ_irr, rfl⟩, fun x hx ↦ ?_⟩, ?_⟩
  · rw [hχ_eq x, hχ_eq 1, map_one, Units.val_one] at hx
    rcases hmem (Multiplicative.toAdd x) with h0 | h1
    · exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
    · exfalso
      have hψ1 : ψ x = -1 := ite_eq_right (h1 ▸ h10)
      rw [hψ1] at hx; norm_num at hx
  · rw [hχ_eq]
    have hψ1 : ψ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := ite_eq_right (t := 1) h10
    simp [hψ1]

end Witnesses

end TauCeti.LFunctions
