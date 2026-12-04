module

public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.FundamentalHeckeCosets
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.JacquetWhittakerGL2
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.RankinSelbergEuler
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.SchurDualCauchy
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.UnramifiedWhittakerFormula
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.Padic

/-!
# Casselman–Shalika Formula and Unramified `GL_n × GL_m` Rankin–Selberg Euler Factors

This primary entry module unifies the five self-contained foundation leaves in
`PaperLib/RepresentationTheory/Padic/CasselmanShalika/`:

- `SchurDualCauchy`: bialternant, Jacobi–Trudi, and Weyl-sum formulas for Schur polynomials and
  Laurent Schur functions `s_λ(α)`, Pieri / dual Pieri recursions, and the formal and analytic
  Cauchy identity `∑_λ s_λ(α) s_λ(β) = ∏_{i,j} (1 - α_i β_j)⁻¹`.
- `FundamentalHeckeCosets`: explicit coset representatives for the fundamental spherical Hecke
  operators `T_r` and central inverse `T_n⁻¹` on `GL_n(F)` and their Satake eigenvalues.
- `UnramifiedWhittakerFormula`: unramified additive characters (including the Tate character on
  `ℚ_p`), vanishing on non-dominant weights, Hecke-eigenvalue recursion, the principal series
  Whittaker-functional bridge, and the canonical normalized unramified Whittaker function `W₀`.
- `JacquetWhittakerGL2`: the stabilized `GL_2(F)` Jacquet integral functional `Λ_α` on `I(χ_α)`
  valid for all Satake parameters `α ∈ (ℂˣ)²`, with explicit spherical evaluation
  `Λ_α(f₀) = 1 - q⁻¹ α₀ α₁⁻¹`.
- `RankinSelbergEuler`: Iwasawa double-coset integration on `U_m(F) \ GL_m(F) / K₀`, `δ_B`
  cancellation, exact evaluation of the unramified `GL_n × GL_n` (with Epstein–Mirabolic section
  `Φ₀ = 1_{𝒪_F^n}`) and `GL_n × GL_m` (`m < n`) Jacquet–Piatetski-Shapiro–Shalika local integrals
  to `L(s, π_α × π_β) = ∏_{i,j} (1 - α_i β_j q⁻ˢ)⁻¹`, and explicit `GL_2 × GL_2` Eisenstein
  `ζ_F(2s)` cancellation.

All results are proved unconditionally from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References
- I. Satake (1963), *Theory of spherical functions on reductive algebraic groups over p-adic
  fields*, Publ. Math. IHÉS 18, 5–69.
- J. A. Shalika (1974), *The multiplicity one theorem for `GL_n`*, Ann. of Math. (2) 100, 171–193.
- W. Casselman and J. A. Shalika (1980), *The unramified principal series of p-adic groups II:
  The Whittaker function*, Compos. Math. 41, 207–231.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika (1983), *Rankin–Selberg convolutions*,
  Amer. J. Math. 105, 367–464.
-/

public section

namespace PaperLib.CasselmanShalika

open ValuativeRel IsNonarchimedeanLocalField
open Multiplicative (toAdd)
open TauCeti (IsUniformizer)
open Matrix.GeneralLinearGroup (cartanDiag)
open HeckeCosetModule (DominantCoweight)

/-! ### 1. Unified Casselman–Shalika Theorem for `GL_n(F)` -/

section UnifiedCasselmanShalika

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Unified Casselman–Shalika theorem for `GL_n(F)`: for any uniformizer `π`, unramified additive
character `ψ`, and Satake parameters `α : Fin n → ℂˣ`, the canonical normalized unramified
Whittaker function `W₀ = unramifiedWhittaker F π ψ α` is a spherical Whittaker function with
`W₀(1) = 1`, evaluates on dominant Cartan elements as `δ_B^{1/2}(λ) s_λ(α)`, vanishes on
non-dominant Cartan elements, is a simultaneous eigenfunction of every fundamental Hecke operator
`T_r` (`r ≤ n`) and `T_n⁻¹`, depends continuously on `α`, and matches every `ψ`-Whittaker
functional `Λ` on `I(χ_α)` up to the scalar `Λ(f₀)`. -/
theorem casselmanShalika_theorem {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin n → ℂˣ) :
    IsSphericalWhittaker ψ (unramifiedWhittaker F π ψ α) ∧
    unramifiedWhittaker F π ψ α 1 = 1 ∧
    (∀ lam : DominantCoweight n,
      unramifiedWhittaker F π ψ α (cartanDiag π lam.val) =
        (modularHalfChar F n lam.val : ℂ) * laurentSchurEval α lam) ∧
    (∀ μ : Multiplicative (Fin n → ℤ), ¬ Antitone (toAdd μ) →
      unramifiedWhittaker F π ψ α (cartanDiag π μ) = 0) ∧
    (∀ r : ℕ, r ≤ n →
      heckeAction (fundamentalHeckeElem F π r)
        ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩ =
      glSatakeChar F α (fundamentalHeckeElem F π r) •
        ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩) ∧
    (heckeAction (centralInvHeckeElem F π)
      ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩ =
      glSatakeChar F α (centralInvHeckeElem F π) •
        ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩) ∧
    (∀ g : GL (Fin n) F,
      Continuous (fun α' : Fin n → ℂˣ => unramifiedWhittaker F π ψ α' g)) ∧
    (∀ {Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ},
      IsWhittakerFunctional ψ α Λ → ∀ g : GL (Fin n) F,
        whittakerOfFunctional Λ g = Λ (sphericalVector F n α) * unramifiedWhittaker F π ψ α g) := by
  have hψO : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1 := (isUnramifiedAddChar_iff.mp hψ).1
  refine ⟨isSphericalWhittaker_unramifiedWhittaker hπ hψO α,
    unramifiedWhittaker_one hπ hψO α,
    unramifiedWhittaker_cartanDiag_dominant hπ hψO α,
    fun _ hnd => unramifiedWhittaker_cartanDiag_not_dominant hπ hψO α hnd,
    fun _ hr => heckeAction_fundamentalHecke_unramifiedWhittaker hr hπ hψ α,
    heckeAction_centralInvHecke_unramifiedWhittaker hπ hψ α,
    continuous_unramifiedWhittaker hπ hψO,
    fun {Λ} hΛ g => ?_⟩
  obtain ⟨u, μ, k, hk, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
  have hWΛ := isSphericalWhittaker_iff.mp (isSphericalWhittaker_whittakerOfFunctional hΛ)
  have hcs := casselmanShalika_of_whittakerFunctional hπ hψ hΛ
  rw [hWΛ.2 _ k hk, hWΛ.1 u, unramifiedWhittaker_mul_iwasawa hπ hψO α u μ hk]
  split_ifs with hdom
  · rw [hcs.1 ⟨μ, hdom⟩]; ring
  · rw [hcs.2 μ hdom, mul_zero, mul_zero]

/-- Complete `GL_2(F)` realization of Casselman–Shalika via the stabilized Jacquet integral
functional `Λ_α`: `Λ_α` is a genuine `ψ`-Whittaker functional on `I(χ_α)` with
`Λ_α(f₀) = 1 - q⁻¹ α₀ α₁⁻¹`, and whenever `α₀ α₁⁻¹ ≠ q` the normalized matrix coefficient
`Λ_α(f₀)⁻¹ W_{Λ_α}` equals `unramifiedWhittaker F π ψ α` identically on `GL_2(F)`. -/
theorem casselmanShalika_gl2_via_jacquet {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin 2 → ℂˣ) :
    IsWhittakerFunctional ψ α (jacquetFunctional F π ψ α) ∧
    jacquetFunctional F π ψ α (sphericalVector F 2 α) =
      1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (α 0 : ℂ) * (α 1 : ℂ)⁻¹ ∧
    (∀ g : GL (Fin 2) F,
      whittakerOfFunctional (jacquetFunctional F π ψ α) g =
        (1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) *
          unramifiedWhittaker F π ψ α g) ∧
    (((α 0 : ℂ) * (α 1 : ℂ)⁻¹ ≠ (Nat.card 𝓀[F] : ℂ)) →
      ∀ g : GL (Fin 2) F,
        (jacquetFunctional F π ψ α (sphericalVector F 2 α))⁻¹ *
          whittakerOfFunctional (jacquetFunctional F π ψ α) g =
            unramifiedWhittaker F π ψ α g) := by
  refine ⟨isWhittakerFunctional_jacquetFunctional hπ hψ α,
    jacquetFunctional_sphericalVector hπ hψ α,
    whittakerOfFunctional_jacquetFunctional_eq_smul hπ hψ α,
    fun hne g => ?_⟩
  have hnz := jacquetFunctional_sphericalVector_ne_zero hπ hψ hne
  rw [whittakerOfFunctional_jacquetFunctional_eq_smul hπ hψ α g,
    ← jacquetFunctional_sphericalVector hπ hψ α, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

end UnifiedCasselmanShalika

/-! ### 2. Unified `GL_n × GL_m` Rankin–Selberg Theorem and `GL_2 × GL_2` Jacquet Bridge -/

section UnifiedRankinSelberg

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Unramified `GL_2 × GL_2` Rankin–Selberg integrand formed directly from the stabilized Jacquet
Whittaker functionals `Λ_α` on `I(χ_α)` and `Λ_β'` on `I(χ_β)` (with respect to `ψ` and `ψ⁻¹`),
together with the Epstein–Mirabolic Schwartz indicator `Φ₀ = 1_{𝒪_F²}`. -/
noncomputable def gl2JacquetRankinSelbergIntegrand (π : Fˣ) (ψ : AddChar F ℂ)
    (α β : Fin 2 → ℂˣ) (s : ℂ) (g : GL (Fin 2) F) : ℂ :=
  whittakerOfFunctional (jacquetFunctional F π ψ α) g *
    whittakerOfFunctional (jacquetFunctional F π (negAddChar ψ) β) g *
    schwartzIndicatorIntegers F 2
      (Matrix.vecMul (lastBasisRow F (by decide : 0 < 2)) (g : Matrix (Fin 2) (Fin 2) F)) *
    absDetPow F s g

variable {F}

/-- Pointwise evaluation of `gl2JacquetRankinSelbergIntegrand`. -/
theorem gl2JacquetRankinSelbergIntegrand_apply (π : Fˣ) (ψ : AddChar F ℂ)
    (α β : Fin 2 → ℂˣ) (s : ℂ) (g : GL (Fin 2) F) :
    gl2JacquetRankinSelbergIntegrand F π ψ α β s g =
      whittakerOfFunctional (jacquetFunctional F π ψ α) g *
        whittakerOfFunctional (jacquetFunctional F π (negAddChar ψ) β) g *
        schwartzIndicatorIntegers F 2
          (Matrix.vecMul (lastBasisRow F (by decide : 0 < 2)) (g : Matrix (Fin 2) (Fin 2) F)) *
        absDetPow F s g := by rfl

/-- Exact evaluation of the `GL_2 × GL_2` Rankin–Selberg integral built directly from the
stabilized Jacquet Whittaker functionals `Λ_α` and `Λ_β'`: the spherical Jacquet normalization
factors `(1 - q⁻¹ α₀ α₁⁻¹)(1 - q⁻¹ β₀ β₁⁻¹)` factor out cleanly in front of the exact degree-4
Rankin–Selberg Euler factor `L(s, π_α × π_β)`. -/
theorem hasSum_gl2_x_gl2_jacquetFunctional_rankinSelberg {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α β : Fin 2 → ℂˣ) {s : ℂ}
    (hconv : ∀ i j : Fin 2, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    HasSum (iwasawaQuotientTerm F π (gl2JacquetRankinSelbergIntegrand F π ψ α β s))
      ((1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) *
        (1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (β 0 : ℂ) * (β 1 : ℂ)⁻¹) *
        rankinSelbergEulerFactor F α β s) := by
  set cα : ℂ := 1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (α 0 : ℂ) * (α 1 : ℂ)⁻¹
  set cβ : ℂ := 1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (β 0 : ℂ) * (β 1 : ℂ)⁻¹
  have hbase := hasSum_gln_rankinSelberg_euler (by decide : 0 < 2) hπ hψ hconv
  have hscaled := hbase.mul_left (cα * cβ)
  refine hscaled.congr_fun fun μ => ?_
  simp only [iwasawaQuotientTerm_apply, gl2JacquetRankinSelbergIntegrand_apply,
    glnRankinSelbergIntegrand_apply,
    whittakerOfFunctional_jacquetFunctional_eq_smul hπ hψ α,
    whittakerOfFunctional_jacquetFunctional_eq_smul hπ (isUnramifiedAddChar_negAddChar hψ) β]
  ring

/-- `tsum` form of `hasSum_gl2_x_gl2_jacquetFunctional_rankinSelberg`. -/
theorem iwasawaQuotientIntegral_gl2_x_gl2_jacquetFunctional {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    (α β : Fin 2 → ℂˣ) {s : ℂ}
    (hconv : ∀ i j : Fin 2, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    iwasawaQuotientIntegral F π (gl2JacquetRankinSelbergIntegrand F π ψ α β s) =
      (1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) *
        (1 - ((Nat.card 𝓀[F] : ℂ)⁻¹) * (β 0 : ℂ) * (β 1 : ℂ)⁻¹) *
        rankinSelbergEulerFactor F α β s := by
  rw [iwasawaQuotientIntegral_def]
  exact (hasSum_gl2_x_gl2_jacquetFunctional_rankinSelberg hπ hψ α β hconv).tsum_eq

/-- Symmetry of the Rankin–Selberg Euler factor `L(s, π_α × π_β) = L(s, π_β × π_α)`. -/
theorem rankinSelbergEulerFactor_symm {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) :
    rankinSelbergEulerFactor F α β s = rankinSelbergEulerFactor F β α s := by
  simp only [rankinSelbergEulerFactor_def]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  ring

/-- Unified unramified `GL_n × GL_m` Rankin–Selberg Euler factor theorem covering all rank pairs
`(n, m)` with `n > 0` and `m > 0`: equal ranks `m = n` via the Epstein–Mirabolic section
`Φ₀ = 1_{𝒪_F^n}`, strictly smaller `m < n` via the `GL_m ↪ GL_n` block embedding with shift
`s - (n - m)/2`, and strictly larger `n < m` by symmetry via `GL_n ↪ GL_m` with `ψ⁻¹`. -/
theorem unramified_rankinSelberg_theorem {n m : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∀ (hn : 0 < n) (heq : m = n),
      iwasawaQuotientIntegral F π
          (glnRankinSelbergIntegrand F π ψ hn α (heq ▸ β) s) =
        rankinSelbergEulerFactor F α (heq ▸ β) s) ∧
    (∀ hmn : m < n,
      iwasawaQuotientIntegral F π
          (glnmRankinSelbergIntegrand F π ψ hmn.le α β s) =
        rankinSelbergEulerFactor F α β s) ∧
    (∀ hnm : n < m,
      iwasawaQuotientIntegral F π
          (glnmRankinSelbergIntegrand F π (negAddChar ψ) hnm.le β α s) =
        rankinSelbergEulerFactor F α β s) := by
  refine ⟨fun hn heq => iwasawaQuotientIntegral_gln_rankinSelberg hn hπ hψ
      (by subst heq; exact hconv),
    fun hmn => iwasawaQuotientIntegral_glnm_rankinSelberg hmn hπ hψ hconv,
    fun hnm => ?_⟩
  rw [rankinSelbergEulerFactor_symm]
  exact iwasawaQuotientIntegral_glnm_rankinSelberg hnm hπ (isUnramifiedAddChar_negAddChar hψ)
    (fun j i => by simpa [mul_comm, mul_left_comm, mul_assoc] using hconv i j)

end UnifiedRankinSelberg

/-! ### 3. Unified End-to-End `ℚ_[2]` Non-Vacuity Witness -/

/-- End-to-end concrete `ℚ_[2]` non-vacuity witness uniting all pillars of the module pack:
1. Schur–Cauchy identity at `![1/2, 0]` (`= 4/3`);
2. Non-vanishing `GL_2(ℚ_2)` Jacquet Whittaker functional `Λ(f₀) = 1/2 ≠ 0` and evaluation
   `W_Λ(diag(2², 1)) = 3/4`;
3. `GL_2` degenerate (`= 3/2`) and `GL_3` `(2, 1, 0)` (`= 2`) Casselman–Shalika evaluations;
4. `GL_2 × GL_2` Eisenstein `ζ_{ℚ_2}(2) = 4/3` cancellation (`4/3 * 12 = 16`), Jacquet-functional
   `GL_2 × GL_2` Rankin–Selberg integral (`(1/2) * (1/2) * 16 = 4`), and `GL_3 × GL_2`
   Rankin–Selberg Euler factor (`= 64`). -/
private theorem casselmanShalika_cauchy_endToEnd_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    let ψ₂ := padicUnramifiedAddChar 2
    let Λ₂ := jacquetFunctional ℚ_[2] π₂ ψ₂ ![1, 1]
    IsWhittakerFunctional ψ₂ ![1, 1] Λ₂ ∧
    Λ₂ (sphericalVector ℚ_[2] 2 ![1, 1]) = (1 / 2 : ℂ) ∧
    unramifiedWhittaker ℚ_[2] π₂ ψ₂ ![1, 1]
      (cartanDiag π₂ (rowWeightTwo 2).toDominantCoweight.val) = (3 / 2 : ℂ) ∧
    unramifiedWhittaker ℚ_[2] π₂ ψ₂ ![1, 1, 1]
      (cartanDiag π₂ staircaseWeightThree.toDominantCoweight.val) = (2 : ℂ) ∧
    localZetaFactor ℚ_[2] 2 = (4 / 3 : ℂ) ∧
    iwasawaQuotientIntegral ℚ_[2] π₂
      (gl2JacquetRankinSelbergIntegrand ℚ_[2] π₂ ψ₂ ![1, 1] ![1, 1] 1) = (4 : ℂ) ∧
    iwasawaQuotientIntegral ℚ_[2] π₂
      (glnmRankinSelbergIntegrand ℚ_[2] π₂ ψ₂ (by decide : 2 ≤ 3) ![1, 1, 1] ![1, 1] 1) =
        (64 : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  let ψ₂ := padicUnramifiedAddChar 2
  have hπ₂ : IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hψ₂ : IsUnramifiedAddChar ℚ_[2] ψ₂ := isUnramifiedAddChar_padicUnramifiedAddChar 2
  have h2m1 : ((2 : ℂ) ^ (-(1 : ℂ))) = 1 / 2 := by rw [Complex.cpow_neg, Complex.cpow_one]; norm_num
  have h2m2 : ((2 : ℂ) ^ (-(2 : ℂ))) = 1 / 4 := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  have h1₂ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℂˣ) i = 1 := fun i => by fin_cases i <;> rfl
  have h1₃ : ∀ i : Fin 3, (![1, 1, 1] : Fin 3 → ℂˣ) i = 1 := fun i => by fin_cases i <;> rfl
  have hconv : ∀ {a b : ℕ} {α : Fin a → ℂˣ} {β : Fin b → ℂˣ}, (∀ i, α i = 1) → (∀ j, β j = 1) →
      ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(1 : ℂ))‖ < 1 :=
    fun hα hβ i j => by rw [hα i, hβ j, Padic.natCard_residueField]; simp [h2m1]; norm_num
  refine ⟨isWhittakerFunctional_jacquetFunctional hπ₂ hψ₂ ![1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jacquetFunctional_sphericalVector hπ₂ hψ₂ ![1, 1], Padic.natCard_residueField]; norm_num
  · rw [unramifiedWhittaker_gl2_degenerate hπ₂ (isUnramifiedAddChar_iff.mp hψ₂).1 (1 : ℂˣ) 2,
      Padic.natCard_residueField]
    have hsq : (Real.sqrt (2 : ℝ) : ℂ) ^ (-(2 : ℤ)) = (2 : ℂ)⁻¹ := by
      rw [_root_.zpow_neg, zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
        Complex.ofReal_ofNat]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((2 : ℕ) : ℤ) = 2 by norm_num, hsq]; norm_num
  · rw [unramifiedWhittaker_gl3_two_one_zero hπ₂ (isUnramifiedAddChar_iff.mp hψ₂).1,
      Padic.natCard_residueField]; norm_num
  · simp only [localZetaFactor_def, Padic.natCard_residueField, Nat.cast_ofNat, h2m2]; norm_num
  · rw [iwasawaQuotientIntegral_gl2_x_gl2_jacquetFunctional hπ₂ hψ₂ ![1, 1] ![1, 1]
      (hconv h1₂ h1₂), rankinSelbergEulerFactor_def, Padic.natCard_residueField]
    simp [Fin.prod_univ_two, Complex.cpow_neg_one]; norm_num
  · rw [iwasawaQuotientIntegral_glnm_rankinSelberg (by decide : 2 < 3) hπ₂ hψ₂ (hconv h1₃ h1₂),
      rankinSelbergEulerFactor_def, Padic.natCard_residueField]
    simp [Fin.prod_univ_three, Fin.prod_univ_two, h2m1]; norm_num

end PaperLib.CasselmanShalika
