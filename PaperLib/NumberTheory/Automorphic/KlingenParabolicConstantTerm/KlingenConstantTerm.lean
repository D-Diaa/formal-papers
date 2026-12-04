module

public import PaperLib.NumberTheory.Automorphic.KlingenParabolicConstantTerm.DoublingConstantTerm
public import PaperLib.NumberTheory.Automorphic.KlingenParabolicConstantTerm.KlingenEisensteinInduction
public import PaperLib.NumberTheory.Automorphic.KlingenParabolicConstantTerm.KlingenParabolicBruhat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Klingen Parabolic Constant-Term Theory and Concrete `U(2, 2)` / `U(1, 1)` Witnesses

Primary unifying entry module for the constant-term theory of Klingen Eisenstein series on the
split unitary group `U(n, n)` (`n ≥ 1`), combining higher-parabolic constant-term vanishing,
rank-1 Klingen constant terms with Langlands–Shahidi shifted L-ratios, Garrett–Shimura–Hsieh
doubling pullback and `p`-adic divisibility, and concrete structural verifications for `U(2, 2)`
and `U(1, 1)`. All results are proved strictly from standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `u22LeviEquiv`: explicit Levi isomorphism `GL_1(ℂ) × U(1, 1) ≃* M_1` for `Q_1 ≤ U(2, 2)`.
* `hermitianMatOneComplexSubmodule`, `hermitianMatOneComplexEquivReal`,
  `u22HeisenbergCenterEquivSubmodule`, `hermitianMatOneComplexAddEquiv`: real 1-dimensional
  Hermitian center of the Heisenberg radical `U_1 ≤ U(2, 2)`.

## Main results

* `klingen_all_higher_constantTerms_vanish`: for `1 < r' ≤ n`, every admissible Bruhat cell in
  `Q_{r'} \ U(n, n) / Q_1` has strictly positive induced unipotent corank, forcing
  `E_{Q_1, Q_{r'}} = 0` by cuspidality.
* `klingen_constantTerm_rankOne_shiftedLRatio_finite`,
  `klingen_constantTerm_rankOne_shiftedLRatio_global`, `klingen_constantTerm_rankOne_levi_global`:
  for `2 ≤ n`, the middle Bruhat cell `(0, 0)` vanishes identically by cuspidality on
  `U(n - 1, n - 1)`, and the constant term along `Q_1` evaluates to the inducing section plus the
  shifted L-ratio times the normalized intertwining operator with explicit Levi equivariance.
* `klingen_doubling_pullback_master`: unifies Siegel-parabolic intersection,
  modular-character compatibility, zeta-section equivariance, and doubling pullback unfolding.
* `u22_heisenberg_real_dim_eq_five`, `u22_unipotentRadical_nonabelian`, `u22_three_doubleCosets`,
  `u22_complex_middle_unipotent_embed_injective`, `u22_localKlingenLRatio_eq`,
  `u22_localKlingenLRatio_quad_char`: concrete `U(2, 2)` Heisenberg, 3-cell Bruhat, and shifted
  L-ratio verifications.
* `u11_unipotentRadical_abelian_and_real_dim_one`, `u11_two_doubleCosets`,
  `u11_constantTerm_smooth_degeneration_local`, `u11_constantTerm_smooth_degeneration_global`:
  degenerate Borel `U(1, 1)` structure and smooth local/global degeneration.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43,
  DOI:10.1007/bf01110283.
* S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen*, Math. Z. 183
  (1983), 21–46, DOI:10.1007/bf01187213.
* H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge University Press (1990),
  DOI:10.1017/cbo9780511619878.
* C. Moeglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995), DOI:10.1017/cbo9780511470905.
* E. Urban, *Selmer groups and the Eisenstein-Klingen ideal*, Duke Math. J. 106 (2001), 485–525,
  DOI:10.1215/s0012-7094-01-10633-9.
* F. Shahidi, *Eisenstein Series and Automorphic L-Functions*, AMS Colloquium Publications 58
  (2010), DOI:10.1090/coll/058.
* M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. 27 (2014), 753–862, DOI:10.1090/s0894-0347-2014-00786-4.
-/

public section

open Matrix MeasureTheory
open scoped BigOperators commutatorElement

namespace PaperLib.NumberTheory.Automorphic.UnitaryKlingen

/-! ### 1. Unified Master Theorems -/

section MasterTheorems
universe v

/-- **Master Theorem 1 (Higher-parabolic constant-term vanishing)**: for the rank-1 Klingen
parabolic `Q_1 ≤ U(n, n)` and every standard maximal parabolic `Q_{r'}` with `1 < r' ≤ n`,
every admissible double coset `(k, t)` in `Q_{r'} \ U(n, n) / Q_1` has strictly positive induced
unipotent corank `0 < r' - k - t`, and the constant term `E_{Q_1, Q_{r'}}` vanishes identically
by cuspidality of the inducing section on `U(n - 1, n - 1)`. -/
theorem klingen_all_higher_constantTerms_vanish {K : Type*} [CommRing K]
    {σ : K →+* K} {hσ : Function.Involutive σ} {n r' : ℕ} (hr' : 1 < r') (hr'n : r' ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU' : MeasurableSpace (unipotentRadical σ hr'n)}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ (by omega : 1 ≤ n) μU χ absNorm f)
    (μD : @Measure (unipotentRadical σ hr'n) mU')
    (cellReps : ∀ p : ℕ × ℕ, IsAdmissibleDoubleCoset n r' 1 p.1 p.2 →
      Finset (splitUnitaryGroup σ n)) (s : ℂ) (g : splitUnitaryGroup σ n)
    (hint : ∀ (p : ℕ × ℕ) (hp : IsAdmissibleDoubleCoset n r' 1 p.1 p.2) γ, γ ∈ cellReps p hp →
      Integrable (fun u' : unipotentRadical σ hr'n ↦
        f s ((bruhatRep σ hr'n (by omega : 1 ≤ n) hp)⁻¹ * γ * (u'.1.1 * g))) μD)
    (hunfold : ∀ (p : ℕ × ℕ) (hp : IsAdmissibleDoubleCoset n r' 1 p.1 p.2),
      ∃ (X : Type v) (mX : MeasurableSpace X) (μ_cell : @Measure (unipotentRadical σ hr'n) mU')
        (ν : @Measure X mX) (sec : X → unipotentRadical σ hr'n),
        (∑ γ ∈ cellReps p hp,
          ∫ u', f s ((bruhatRep σ hr'n (by omega : 1 ≤ n) hp)⁻¹ * γ * (u'.1.1 * g)) ∂μD =
          ∫ u', f s ((bruhatRep σ hr'n (by omega : 1 ≤ n) hp)⁻¹ * u'.1.1 * g) ∂μ_cell) ∧
        (∫ u', f s ((bruhatRep σ hr'n (by omega : 1 ≤ n) hp)⁻¹ * u'.1.1 * g) ∂μ_cell =
          ∫ x, (∫ u₀, f s ((bruhatRep σ hr'n (by omega : 1 ≤ n) hp)⁻¹ *
              ((bruhatUnipotentEmbed σ hσ hr'n (by omega : 1 ≤ n) hp u₀).1.1 *
                (sec x).1.1) * g)
            ∂(μU (inducedParabolicRank r' p.1 p.2) (inducedParabolicRank_le hp))) ∂ν)) :
    (∀ k t, IsAdmissibleDoubleCoset n r' 1 k t → 0 < inducedParabolicRank r' k t) ∧
      klingenConstantTerm μD
        (klingenEisensteinBruhat σ hr'n (by omega : 1 ≤ n) cellReps (f s)) g = 0 :=
  ⟨fun _ _ hadm ↦ inducedParabolicRank_pos_of_lt hadm hr',
    klingenConstantTerm_eq_zero_of_lt hr' hf μD cellReps s g hint hunfold⟩

/-- **Master Theorem 2a (Finite-place rank-1 Klingen constant term with shifted L-ratio)**:
for `2 ≤ n` and disjoint finite place sets `S` (ramified) and `T` (unramified), the middle Bruhat
cell `(0, 0)` vanishes identically by cuspidality on `U(n - 1, n - 1)`, and the constant term along
`Q_1` at `m(a, h) · g₀` evaluates to `f_s(m(a, h) · g₀)` plus the explicit Levi-equivariant factor
`χ(a^♯) |N(det a)|^{-s + (2n - 1)/2}` times the finite shifted L-ratio `partialKlingenLRatio T`
and the normalized intertwining factor `∏ v ∈ S, Mnorm v`. -/
theorem klingen_constantTerm_rankOne_shiftedLRatio_finite {K Place : Type*} [CommRing K]
    [DecidableEq Place] {σ : K →+* K} {hσ : Function.Involutive σ} {n : ℕ} (hn : 2 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ (Nat.le_of_succ_le hn))}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (hσNorm : ∀ x, absNorm (σ x) = absNorm x)
    {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ (Nat.le_of_succ_le hn) μU χ absNorm f)
    (μD μU1 μMid : @Measure (unipotentRadical σ (Nat.le_of_succ_le hn)) mU1)
    [IsProbabilityMeasure μD]
    {X : Type*} {mX : MeasurableSpace X} (ν : @Measure X mX)
    (sec : X → unipotentRadical σ (Nat.le_of_succ_le hn))
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n)) (s : ℂ) (a : GL (Fin 1) K)
    (h : splitUnitaryGroup σ (n - 1)) (g₀ : splitUnitaryGroup σ n)
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (Nat.le_of_succ_le hn) ↦
      f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)))) μD)
    (hintMid : ∀ γ ∈ Γmid, Integrable (fun u' : unipotentRadical σ (Nat.le_of_succ_le hn) ↦
      f s (klingenWeylMid σ hn * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀))) ∂μD =
      ∫ u', f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * u'.1.1 *
        ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)) ∂μU1)
    (hunfoldMid : ∑ γ ∈ Γmid, ∫ u', f s (klingenWeylMid σ hn * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀))) ∂μD =
      ∫ u', f s (klingenWeylMid σ hn * u'.1.1 *
        ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)) ∂μMid)
    (hdisintMid : ∫ u', f s (klingenWeylMid σ hn * u'.1.1 *
        ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)) ∂μMid =
      ∫ x, (∫ u₀, f s (klingenWeylMid σ hn *
          ((klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 * (sec x).1.1) *
          ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀))
        ∂(μU 1 (Nat.le_sub_one_of_lt hn))) ∂ν)
    (hjac : ∀ F : unipotentRadical σ (Nat.le_of_succ_le hn) → ℂ,
      ∫ u', F (unipotentConj (Nat.le_of_succ_le hn)
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)) u') ∂μU1 =
        (klingenModChar (Nat.le_of_succ_le hn) absNorm
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)) : ℂ) * ∫ u', F u' ∂μU1)
    {S T : Finset Place} (hST : Disjoint S T) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χp χ₀ ω : Place → ℂ) {M Mnorm : Place → ℂ}
    (hS : ∀ v ∈ S, M v = Mnorm v)
    (hT : ∀ v ∈ T, M v = localKlingenLRatio n (q v) (satake v) (χp v) (χ₀ v) (ω v) s * Mnorm v)
    (hT1 : ∀ v ∈ T, Mnorm v = 1)
    (hM_eq : klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn))
        (fun x ↦ f s ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (1, h)).1 * x)) g₀ =
      ∏ v ∈ S ∪ T, M v) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    let g := (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀
    klingenIntertwiningOp μMid (klingenWeylMid σ hn) (f s) g = 0 ∧
      klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn)) (f s) g =
        (χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
          (partialKlingenLRatio T n q satake χp χ₀ ω s * ∏ v ∈ S, Mnorm v) ∧
      klingenConstantTerm μD (klingenEisensteinRankOne σ hn Γ₁ Γmid (f s)) g =
        f s g +
          partialKlingenLRatio T n q satake χp χ₀ ω s *
            ((χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
              ∏ v ∈ S, Mnorm v) := by
  intro aSharp g
  have hmid : klingenIntertwiningOp μMid (klingenWeylMid σ hn) (f s) g = 0 := by
    rw [klingenIntertwiningOp_def]
    exact klingenWeylMid_cell_integral_eq_zero_of_cuspidal hn hf μMid ν sec s g hdisintMid
  have hct := klingenConstantTerm_rankOne_eq_add_intertwining hn hf μD μU1 μMid ν sec Γ₁ Γmid s g
    hint₁ hintMid hunfold₁ hunfoldMid hdisintMid
  have hlevi := klingenIntertwiningOp_w1_leviEmbed (Nat.le_of_succ_le hn) hmul h1 hpos hσNorm hf
    μU1 s a h g₀ hjac
  have hfac := partialIntertwining_eq_klingenLRatio_mul_normalized hST n q satake χp χ₀ ω s hS hT
    hT1
  have hM : klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn)) (f s) g =
      (χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
        (partialKlingenLRatio T n q satake χp χ₀ ω s * ∏ v ∈ S, Mnorm v) := by
    simpa only [g, aSharp, klingenWeight_def, hM_eq, hfac] using hlevi
  refine ⟨hmid, hM, ?_⟩
  rw [hct, hM]
  ring

/-- **Master Theorem 2b (Global rank-1 Klingen constant term with shifted L-ratio)**:
for `2 ≤ n` and a finite ramified place set `S : Finset Place`, when the local intertwining factors
outside `S` are unramified and the four Euler products `L^S(s, π × χ)`, `L^S(2s, χ₀ ω^{2n - 2})`,
`L^S(s + 1, π × χ)`, `L^S(2s + 1, χ₀ ω^{2n - 2})` converge (with nonvanishing denominator),
the middle cell `(0, 0)` vanishes identically, the global product converges to
`globalKlingenLRatio S ... s * ∏ v ∈ S, Mnorm v`, and the constant term along `Q_1` evaluates to
`f_s(m(a, h) · g₀)` plus `globalKlingenLRatio S ... s` times
`χ(a^♯) |N(det a)|^{-s + (2n-1)/2} ∏_{v∈S} M_v^*`. -/
theorem klingen_constantTerm_rankOne_shiftedLRatio_global {K Place : Type*} [CommRing K]
    {σ : K →+* K} {hσ : Function.Involutive σ} {n : ℕ} (hn : 2 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ (Nat.le_of_succ_le hn))}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (hσNorm : ∀ x, absNorm (σ x) = absNorm x)
    {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ (Nat.le_of_succ_le hn) μU χ absNorm f)
    (μD μU1 μMid : @Measure (unipotentRadical σ (Nat.le_of_succ_le hn)) mU1)
    [IsProbabilityMeasure μD]
    {X : Type*} {mX : MeasurableSpace X} (ν : @Measure X mX)
    (sec : X → unipotentRadical σ (Nat.le_of_succ_le hn))
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n)) (s : ℂ) (a : GL (Fin 1) K)
    (h : splitUnitaryGroup σ (n - 1)) (g₀ : splitUnitaryGroup σ n)
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (Nat.le_of_succ_le hn) ↦
      f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)))) μD)
    (hintMid : ∀ γ ∈ Γmid, Integrable (fun u' : unipotentRadical σ (Nat.le_of_succ_le hn) ↦
      f s (klingenWeylMid σ hn * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀))) ∂μD =
      ∫ u', f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * u'.1.1 *
        ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)) ∂μU1)
    (hunfoldMid : ∑ γ ∈ Γmid, ∫ u', f s (klingenWeylMid σ hn * γ *
        (u'.1.1 * ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀))) ∂μD =
      ∫ u', f s (klingenWeylMid σ hn * u'.1.1 *
        ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)) ∂μMid)
    (hdisintMid : ∫ u', f s (klingenWeylMid σ hn * u'.1.1 *
        ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀)) ∂μMid =
      ∫ x, (∫ u₀, f s (klingenWeylMid σ hn *
          ((klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 * (sec x).1.1) *
          ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀))
        ∂(μU 1 (Nat.le_sub_one_of_lt hn))) ∂ν)
    (hjac : ∀ F : unipotentRadical σ (Nat.le_of_succ_le hn) → ℂ,
      ∫ u', F (unipotentConj (Nat.le_of_succ_le hn)
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)) u') ∂μU1 =
        (klingenModChar (Nat.le_of_succ_le hn) absNorm
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)) : ℂ) * ∫ u', F u' ∂μU1)
    (S : Finset Place) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χp χ₀ ω : Place → ℂ) {M Mnorm : Place → ℂ}
    (hS : ∀ v ∈ S, M v = Mnorm v)
    (hcompl : ∀ v ∉ S, M v = localKlingenLRatio n (q v) (satake v) (χp v) (χ₀ v) (ω v) s * Mnorm v)
    (hcompl1 : ∀ v ∉ S, Mnorm v = 1) {a₁ a₂ b₁ b₂ : ℂ}
    (ha₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χp v.1) s) a₁)
    (ha₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s)) a₂)
    (hb₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χp v.1) (s + 1)) b₁)
    (hb₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s + 1)) b₂)
    (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0)
    (hM_eq : klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn))
        (fun x ↦ f s ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (1, h)).1 * x)) g₀ =
      ∏' v : Place, M v) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    let g := (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 * g₀
    HasProd M (globalKlingenLRatio S n q satake χp χ₀ ω s * ∏ v ∈ S, Mnorm v) ∧
      klingenIntertwiningOp μMid (klingenWeylMid σ hn) (f s) g = 0 ∧
      klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn)) (f s) g =
        (χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
          (globalKlingenLRatio S n q satake χp χ₀ ω s * ∏ v ∈ S, Mnorm v) ∧
      klingenConstantTerm μD (klingenEisensteinRankOne σ hn Γ₁ Γmid (f s)) g =
        f s g +
          globalKlingenLRatio S n q satake χp χ₀ ω s *
            ((χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
              ∏ v ∈ S, Mnorm v) := by
  intro aSharp g
  have hmid : klingenIntertwiningOp μMid (klingenWeylMid σ hn) (f s) g = 0 := by
    rw [klingenIntertwiningOp_def]
    exact klingenWeylMid_cell_integral_eq_zero_of_cuspidal hn hf μMid ν sec s g hdisintMid
  have hct := klingenConstantTerm_rankOne_eq_add_intertwining hn hf μD μU1 μMid ν sec Γ₁ Γmid s g
    hint₁ hintMid hunfold₁ hunfoldMid hdisintMid
  have hlevi := klingenIntertwiningOp_w1_leviEmbed (Nat.le_of_succ_le hn) hmul h1 hpos hσNorm hf
    μU1 s a h g₀ hjac
  rcases globalIntertwining_eq_klingenLRatio_mul_normalized S n q satake χp χ₀ ω s hS hcompl
      hcompl1 ha₁ ha₂ hb₁ hb₂ hb₁0 hb₂0 with ⟨hprod, htprod⟩
  have hM : klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn)) (f s) g =
      (χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
        (globalKlingenLRatio S n q satake χp χ₀ ω s * ∏ v ∈ S, Mnorm v) := by
    simpa only [g, aSharp, klingenWeight_def, hM_eq, htprod] using hlevi
  refine ⟨hprod, hmid, hM, ?_⟩
  rw [hct, hM]
  ring

/-- Levi-point specialization (`g₀ = 1`) of `klingen_constantTerm_rankOne_shiftedLRatio_global`:
evaluates `E_{Q_1, Q_1}((a, h), s)` directly at the Levi element `leviEmbed (a, h)`. -/
theorem klingen_constantTerm_rankOne_levi_global {K Place : Type*} [CommRing K]
    {σ : K →+* K} {hσ : Function.Involutive σ} {n : ℕ} (hn : 2 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ (Nat.le_of_succ_le hn))}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (hσNorm : ∀ x, absNorm (σ x) = absNorm x)
    {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ (Nat.le_of_succ_le hn) μU χ absNorm f)
    (μD μU1 μMid : @Measure (unipotentRadical σ (Nat.le_of_succ_le hn)) mU1)
    [IsProbabilityMeasure μD]
    {X : Type*} {mX : MeasurableSpace X} (ν : @Measure X mX)
    (sec : X → unipotentRadical σ (Nat.le_of_succ_le hn))
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n)) (s : ℂ) (a : GL (Fin 1) K)
    (h : splitUnitaryGroup σ (n - 1))
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (Nat.le_of_succ_le hn) ↦
      f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * γ *
        (u'.1.1 * (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1))) μD)
    (hintMid : ∀ γ ∈ Γmid, Integrable (fun u' : unipotentRadical σ (Nat.le_of_succ_le hn) ↦
      f s (klingenWeylMid σ hn * γ *
        (u'.1.1 * (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * γ *
        (u'.1.1 * (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1)) ∂μD =
      ∫ u', f s (klingenWeylOne σ (Nat.le_of_succ_le hn) * u'.1.1 *
        (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1) ∂μU1)
    (hunfoldMid : ∑ γ ∈ Γmid, ∫ u', f s (klingenWeylMid σ hn * γ *
        (u'.1.1 * (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1)) ∂μD =
      ∫ u', f s (klingenWeylMid σ hn * u'.1.1 *
        (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1) ∂μMid)
    (hdisintMid : ∫ u', f s (klingenWeylMid σ hn * u'.1.1 *
        (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1) ∂μMid =
      ∫ x, (∫ u₀, f s (klingenWeylMid σ hn *
          ((klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 * (sec x).1.1) *
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1)
        ∂(μU 1 (Nat.le_sub_one_of_lt hn))) ∂ν)
    (hjac : ∀ F : unipotentRadical σ (Nat.le_of_succ_le hn) → ℂ,
      ∫ u', F (unipotentConj (Nat.le_of_succ_le hn)
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)) u') ∂μU1 =
        (klingenModChar (Nat.le_of_succ_le hn) absNorm
          (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)) : ℂ) * ∫ u', F u' ∂μU1)
    (S : Finset Place) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χp χ₀ ω : Place → ℂ) {M Mnorm : Place → ℂ}
    (hS : ∀ v ∈ S, M v = Mnorm v)
    (hcompl : ∀ v ∉ S, M v = localKlingenLRatio n (q v) (satake v) (χp v) (χ₀ v) (ω v) s * Mnorm v)
    (hcompl1 : ∀ v ∉ S, Mnorm v = 1) {a₁ a₂ b₁ b₂ : ℂ}
    (ha₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χp v.1) s) a₁)
    (ha₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s)) a₂)
    (hb₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χp v.1) (s + 1)) b₁)
    (hb₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s + 1)) b₂)
    (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0)
    (hM_eq : klingenIntertwiningOp μU1 (klingenWeylOne σ (Nat.le_of_succ_le hn))
        (fun x ↦ f s ((leviEmbed σ hσ (Nat.le_of_succ_le hn) (1, h)).1 * x)) 1 =
      ∏' v : Place, M v) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    klingenConstantTerm μD (klingenEisensteinRankOne σ hn Γ₁ Γmid (f s))
        (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 =
      f s (leviEmbed σ hσ (Nat.le_of_succ_le hn) (a, h)).1 +
        globalKlingenLRatio S n q satake χp χ₀ ω s *
          ((χ aSharp : ℂ) * (absNorm (a.det : K) : ℂ) ^ (-s + ((2 * n - 1 : ℕ) : ℂ) / 2) *
            ∏ v ∈ S, Mnorm v) := by
  have hmain := (klingen_constantTerm_rankOne_shiftedLRatio_global hn hmul h1 hpos hσNorm hf μD
    μU1 μMid ν sec Γ₁ Γmid s a h 1
    (by simpa only [mul_one] using hint₁) (by simpa only [mul_one] using hintMid)
    (by simpa only [mul_one] using hunfold₁) (by simpa only [mul_one] using hunfoldMid)
    (by simpa only [mul_one] using hdisintMid) hjac S q satake χp χ₀ ω hS hcompl hcompl1
    ha₁ ha₂ hb₁ hb₂ hb₁0 hb₂0 hM_eq).2.2.2
  simpa only [mul_one] using hmain

/-- **Master Theorem 3 (Garrett–Shimura–Hsieh doubling pullback)**: combines
(i) exact Siegel-parabolic intersection `ι(g, h) ∈ P_Siegel ↔ g ∈ Q_r ∧ leviProj(g).2 = h`,
(ii) exact modular-character equality `δ_{P_Siegel}(ι(q, leviProj(q).2)) = δ_{Q_r}(q)`,
(iii) left `Q_r`-equivariance of the doubling zeta section, and
(iv) doubling pullback unfolding into the Klingen Eisenstein series. -/
theorem klingen_doubling_pullback_master {K ι : Type*} [CommRing K] [Countable ι]
    {σ : K →+* K} (hσ : Function.Involutive σ) {n r : ℕ} (hr : r ≤ n)
    (h2 : IsUnit (2 : K))
    [MeasurableSpace (splitUnitaryGroup σ (n - r))] [MeasurableMul (splitUnitaryGroup σ (n - r))]
    (μm : Measure (splitUnitaryGroup σ (n - r))) [μm.IsMulLeftInvariant]
    {absNorm : K → ℝ} (h1 : absNorm 1 = 1) (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y)
    (hnonneg : ∀ x, 0 ≤ absNorm x) (hσ_norm : ∀ x, absNorm (σ x) = absNorm x)
    (χ_S : Kˣ →* ℂ) (w : ℂ) {E_siegel E_neg Φ : splitUnitaryGroup σ (n + (n - r)) → ℂ}
    (hΦ : ∀ (p : klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl)
        (x : splitUnitaryGroup σ (n + (n - r))),
      Φ (p.1 * x) = χ_S (leviProj σ le_rfl p).1.det *
        (klingenModChar le_rfl absNorm p : ℂ) ^ w * Φ x)
    {φ : splitUnitaryGroup σ (n - r) → ℂ} {rep : ι → splitUnitaryGroup σ n}
    (q : klingenParabolic σ n r hr) (g : splitUnitaryGroup σ n)
    (hφ : ∀ h', χ_S (leviProj σ hr q).2.1.det *
      starRingEnd ℂ (φ ((leviProj σ hr q).2 * h')) = starRingEnd ℂ (φ h'))
    (hdecomp : ∀ h, E_siegel (doublingEmbedding σ hr h2 (g, h)) =
      (∑' γ : ι, Φ (doublingEmbedding σ hr h2 (rep γ * g, h))) +
        E_neg (doublingEmbedding σ hr h2 (g, h)))
    (hint : ∀ γ : ι, Integrable (fun h ↦
      Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm)
    (hsum : Summable fun γ : ι ↦
      ∫ h, ‖Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)‖ ∂μm)
    (hint_main : Integrable (fun h ↦
      ∑' γ : ι, Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm)
    (hint_neg : Integrable (fun h ↦
      E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) μm)
    (hcusp : ∫ h, E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm = 0) :
    (∀ (x : splitUnitaryGroup σ n) (h : splitUnitaryGroup σ (n - r)),
      doublingEmbedding σ hr h2 (x, h) ∈
        klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl ↔
        ∃ hx : x ∈ klingenParabolic σ n r hr, (leviProj σ hr ⟨x, hx⟩).2 = h) ∧
      klingenModChar le_rfl absNorm
        ⟨doublingEmbedding σ hr h2 (q.1, (leviProj σ hr q).2),
          (doublingEmbedding_mem_siegelParabolic_iff hσ hr h2 q.1 _).mpr ⟨q.2, rfl⟩⟩ =
        klingenModChar hr absNorm q ∧
      doublingZetaSection hr h2 μm Φ φ (q.1 * g) =
        χ_S (leviProj σ hr q).1.det * (klingenModChar hr absNorm q : ℂ) ^ w *
          doublingZetaSection hr h2 μm Φ φ g ∧
      doublingPullback hr h2 μm E_siegel φ g =
        ∑' γ : ι, doublingZetaSection hr h2 μm Φ φ (rep γ * g) :=
  ⟨fun x h ↦ doublingEmbedding_mem_siegelParabolic_iff hσ hr h2 x h,
    siegelModChar_doublingEmbedding_eq_klingenModChar hσ hr h2 h1 hmul hnonneg hσ_norm q,
    doublingZetaSection_left_klingenParabolic_of_equivariant hσ hr h2 μm h1 hmul hnonneg
      hσ_norm χ_S w hΦ hφ g,
    doublingPullback_eq_klingenEisenstein hr h2 μm hdecomp hint hsum hint_main hint_neg hcusp⟩

end MasterTheorems

/-! ### 2. Instantiated Sanity Witness 1: Rank-1 Klingen Parabolic `Q_1` of `U(2, 2)` -/

section WitnessU22

/-- Explicit Levi isomorphism `GL_1(ℂ) × U(1, 1) ≃* M_1` for the rank-1 Klingen parabolic
`Q_1 ≤ U(2, 2)`. -/
noncomputable def u22LeviEquiv :
    GL (Fin 1) ℂ × splitUnitaryGroup (starRingEnd ℂ) 1 ≃*
      leviSubgroup (starRingEnd ℂ) star_involutive (by omega : 1 ≤ 2) :=
  leviEquiv (starRingEnd ℂ) star_involutive (by omega : 1 ≤ 2)

/-- The `ℝ`-submodule of `1 × 1` complex Hermitian matrices `{z | z^* = z}`, representing the
Lie algebra of the 1-real-dimensional center of the Heisenberg radical `U_1`. -/
def hermitianMatOneComplexSubmodule : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℂ) where
  carrier := {z | starMat (starRingEnd ℂ) z = z}
  add_mem' {x y} hx hy := by
    change starMat (starRingEnd ℂ) (x + y) = x + y
    rw [starMat_add, hx, hy]
  zero_mem' := starMat_zero (starRingEnd ℂ)
  smul_mem' c {x} hx := by
    change starMat (starRingEnd ℂ) (c • x) = c • x
    have hsmul : (c : ℝ) • x = (c : ℂ) • x := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul, starMat_smul, Complex.conj_ofReal, hx]

@[simp] theorem mem_hermitianMatOneComplexSubmodule_iff (z : Matrix (Fin 1) (Fin 1) ℂ) :
    z ∈ hermitianMatOneComplexSubmodule ↔ starMat (starRingEnd ℂ) z = z := Iff.rfl

/-- Explicit `ℝ`-linear equivalence between `1 × 1` complex Hermitian matrices and `ℝ`. -/
def hermitianMatOneComplexEquivReal : hermitianMatOneComplexSubmodule ≃ₗ[ℝ] ℝ where
  toFun z := (z.1 0 0).re
  map_add' x y := by simp
  map_smul' c x := by simp [Complex.real_smul]
  invFun r :=
    ⟨Matrix.of fun _ _ ↦ (r : ℂ), by
      rw [mem_hermitianMatOneComplexSubmodule_iff]
      ext i j
      fin_cases i; fin_cases j
      simp⟩
  left_inv z := by
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j
    have hz : starRingEnd ℂ (z.1 0 0) = z.1 0 0 := by
      have h := congrFun (congrFun ((mem_hermitianMatOneComplexSubmodule_iff z.1).mp z.2) 0) 0
      simpa [starMat_apply] using h
    have him : (z.1 0 0).im = 0 := by
      have h := congrArg Complex.im hz
      simp only [Complex.conj_im] at h
      linarith
    exact Complex.ext rfl (by simp [him])
  right_inv r := by simp

@[simp] theorem hermitianMatOneComplexEquivReal_apply (z : hermitianMatOneComplexSubmodule) :
    hermitianMatOneComplexEquivReal z = (z.1 0 0).re := by rfl

/-- The Hermitian center submodule of `U_1` has exact real dimension `1`. -/
theorem finrank_real_hermitianMatOneComplex :
    Module.finrank ℝ hermitianMatOneComplexSubmodule = 1 := by
  rw [hermitianMatOneComplexEquivReal.finrank_eq, Module.finrank_self]

private theorem u22_herm_cocycle (z : hermitianMatOneComplexSubmodule) :
    z.1 - starMat (starRingEnd ℂ) z.1 =
      (0 : Matrix (Fin 1) (Fin (2 * (2 - 1))) ℂ) * splitSkewForm ℂ (2 - 1) *
        starMat (starRingEnd ℂ) 0 := by
  have hh : starMat (starRingEnd ℂ) z.1 = z.1 := z.2
  rw [hh, sub_self, Matrix.zero_mul, Matrix.zero_mul]

private def u22ExtractZ
    (u : heisenbergCenter (starRingEnd ℂ) star_involutive (Nat.le_succ 1)) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ u.1.1.1.1.val (block3Equiv (Nat.le_succ 1) (.inl 0))
    (block3Equiv (Nat.le_succ 1) (.inr (.inr 0)))

private theorem u22ExtractZ_heisenbergElem (z : Matrix (Fin 1) (Fin 1) ℂ)
    (hz : z - starMat (starRingEnd ℂ) z =
      (0 : Matrix (Fin 1) (Fin (2 * (2 - 1))) ℂ) * splitSkewForm ℂ (2 - 1) *
        starMat (starRingEnd ℂ) 0) :
    u22ExtractZ ⟨heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0 z hz,
      (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).mpr
        ⟨z, hz, rfl⟩⟩ = z := by
  ext i j
  fin_cases i; fin_cases j
  change (heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0 z hz).1.1.1.val
      (block3Equiv (Nat.le_succ 1) (.inl 0)) (block3Equiv (Nat.le_succ 1) (.inr (.inr 0))) = z 0 0
  rw [heisenbergElem_val, heisenbergMat_def, block3Mat_apply_inl_inr]
  simp [Matrix.mul_apply, antiDiagMat_apply]

/-- Group isomorphism between `Multiplicative hermitianMatOneComplexSubmodule` and the exact
Heisenberg center `Z_1 = heisenbergCenter ≤ U_1 ≤ U(2, 2)`. -/
noncomputable def u22HeisenbergCenterEquivSubmodule :
    Multiplicative hermitianMatOneComplexSubmodule ≃*
      heisenbergCenter (starRingEnd ℂ) star_involutive (Nat.le_succ 1) where
  toFun z :=
    let zm := Multiplicative.toAdd z
    ⟨heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0 zm.1 (u22_herm_cocycle zm),
      (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).mpr
        ⟨zm.1, u22_herm_cocycle zm, rfl⟩⟩
  invFun u :=
    have hmem : u22ExtractZ u ∈ hermitianMatOneComplexSubmodule := by
      rw [mem_hermitianMatOneComplexSubmodule_iff]
      rcases (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).mp u.2
        with ⟨z, hz, hu⟩
      have hu' : u = ⟨heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0 z hz,
          (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).mpr
            ⟨z, hz, rfl⟩⟩ := Subtype.ext hu
      rw [hu', u22ExtractZ_heisenbergElem]
      simp only [Matrix.zero_mul, sub_eq_zero] at hz
      exact hz.symm
    Multiplicative.ofAdd ⟨u22ExtractZ u, hmem⟩
  left_inv z := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simpa only [toAdd_ofAdd] using u22ExtractZ_heisenbergElem (Multiplicative.toAdd z).1
      (u22_herm_cocycle (Multiplicative.toAdd z))
  right_inv u := by
    apply Subtype.ext
    rcases (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).mp u.2
      with ⟨z, hz, hu⟩
    have hu' : u = ⟨heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0 z hz,
        (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).mpr
          ⟨z, hz, rfl⟩⟩ := Subtype.ext hu
    have hex : u22ExtractZ u = z := by rw [hu', u22ExtractZ_heisenbergElem]
    rw [hu]
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    simp only [toAdd_ofAdd, heisenbergElem_val, hex]
  map_mul' z₁ z₂ := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    change (heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0
      (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂).1
      (u22_herm_cocycle (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂))).1.1.1.val =
      ((heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0
        (Multiplicative.toAdd z₁).1 (u22_herm_cocycle (Multiplicative.toAdd z₁))) *
      (heisenbergElem (starRingEnd ℂ) star_involutive (Nat.le_succ 1) 0
        (Multiplicative.toAdd z₂).1 (u22_herm_cocycle (Multiplicative.toAdd z₂)))).1.1.1.val
    rw [heisenbergElem_mul, heisenbergElem_val, heisenbergElem_val]
    simp

/-- Additive equivalence between `hermitianMatOneComplexSubmodule` and
`HermitianMat (starRingEnd ℂ) 1`, witnessing that the `ℝ`-submodule coincides with the `1 × 1`
Hermitian center carrier of `Defs`. -/
noncomputable def hermitianMatOneComplexAddEquiv :
    hermitianMatOneComplexSubmodule ≃+ HermitianMat (starRingEnd ℂ) 1 :=
  let e : Multiplicative hermitianMatOneComplexSubmodule ≃*
      Multiplicative (HermitianMat (starRingEnd ℂ) 1) :=
    u22HeisenbergCenterEquivSubmodule.trans
      (heisenbergCenterEquivHermitian (starRingEnd ℂ) star_involutive (Nat.le_succ 1)).symm
  { toFun := fun x ↦ Multiplicative.toAdd (e (Multiplicative.ofAdd x))
    invFun := fun y ↦ Multiplicative.toAdd (e.symm (Multiplicative.ofAdd y))
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    map_add' := fun x y ↦ by
      change Multiplicative.toAdd (e (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) = _
      rw [map_mul]
      rfl }

/-- The abelianization `U_1 / Z_1 ≅ M_{1 × 2}(ℂ)` of `U_1 ≤ U(2, 2)` has real dimension `4`. -/
theorem finrank_real_klingenAbelianization_u22 :
    Module.finrank ℝ (Matrix (Fin 1) (Fin (2 * (2 - 1))) ℂ) = 4 := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex]
  simp

/-- The Heisenberg unipotent radical `U_1` of `Q_1 ≤ U(2, 2)` has exact total real dimension
`1 + 4 = 5` (1-dimensional center `Z_1 ≅ ℝ` plus 4-dimensional abelianization `M_{1×2}(ℂ)`). -/
theorem u22_heisenberg_real_dim_eq_five :
    Module.finrank ℝ hermitianMatOneComplexSubmodule +
      Module.finrank ℝ (Matrix (Fin 1) (Fin (2 * (2 - 1))) ℂ) = 5 := by
  rw [finrank_real_hermitianMatOneComplex, finrank_real_klingenAbelianization_u22]

/-- The unipotent radical `U_1` of `Q_1 ≤ U(2, 2)` is genuinely non-abelian 2-step nilpotent:
explicit elements `u₁, u₂ ∈ U_1` have nontrivial commutator `⁅u₁, u₂⁆ ≠ 1` lying in the center
`Z_1 = heisenbergCenter`. -/
theorem u22_unipotentRadical_nonabelian :
    ∃ u₁ u₂ : unipotentRadical (starRingEnd ℂ) (by omega : 1 ≤ 2),
      ⁅u₁, u₂⁆ ≠ 1 ∧ ⁅u₁, u₂⁆ ∈ heisenbergCenter (starRingEnd ℂ) star_involutive (by omega) := by
  let σ := starRingEnd ℂ
  let b₁ : Matrix (Fin 1) (Fin (2 * (2 - 1))) ℂ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
  let b₂ : Matrix (Fin 1) (Fin (2 * (2 - 1))) ℂ := Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0
  have hb₁ : (0 : Matrix (Fin 1) (Fin 1) ℂ) - starMat σ 0 =
      b₁ * splitSkewForm ℂ (2 - 1) * starMat σ b₁ := by
    ext i j
    fin_cases i; fin_cases j
    simp [b₁, Matrix.mul_apply, splitSkewForm_apply, starMat_apply, Fin.sum_univ_two]
  have hb₂ : (0 : Matrix (Fin 1) (Fin 1) ℂ) - starMat σ 0 =
      b₂ * splitSkewForm ℂ (2 - 1) * starMat σ b₂ := by
    ext i j
    fin_cases i; fin_cases j
    simp [b₂, Matrix.mul_apply, splitSkewForm_apply, starMat_apply, Fin.sum_univ_two]
  let u₁ : unipotentRadical σ (Nat.le_succ 1) :=
    heisenbergElem σ star_involutive (Nat.le_succ 1) b₁ 0 hb₁
  let u₂ : unipotentRadical σ (Nat.le_succ 1) :=
    heisenbergElem σ star_involutive (Nat.le_succ 1) b₂ 0 hb₂
  have hcomm_mem : ⁅u₁, u₂⁆ ∈ heisenbergCenter σ star_involutive (Nat.le_succ 1) := by
    rw [heisenbergElem_commutator]
    exact (mem_heisenbergCenter_iff σ star_involutive (Nat.le_succ 1)).mpr ⟨_, _, rfl⟩
  have hcomm_ne : ⁅u₁, u₂⁆ ≠ 1 := by
    intro h1
    have hv := congrArg (fun u : unipotentRadical σ (Nat.le_succ 1) ↦
      u.1.1.1.val (block3Equiv (Nat.le_succ 1) (.inl 0))
        (block3Equiv (Nat.le_succ 1) (.inr (.inr 0)))) h1
    dsimp only [u₁, u₂] at hv
    rw [heisenbergElem_commutator, heisenbergElem_val, heisenbergMat_def,
      block3Mat_apply_inl_inr] at hv
    have hrhs : (1 : unipotentRadical σ (Nat.le_succ 1)).1.1.1.val
        (block3Equiv (Nat.le_succ 1) (.inl 0))
        (block3Equiv (Nat.le_succ 1) (.inr (.inr 0))) = 0 := by
      change (1 : Matrix (Fin 4) (Fin 4) ℂ) _ _ = 0
      simp
    rw [hrhs] at hv
    have hcalc : ((b₁ * splitSkewForm ℂ (2 - 1) * starMat σ b₂ -
        b₂ * splitSkewForm ℂ (2 - 1) * starMat σ b₁) * antiDiagMat ℂ 1) 0 0 = 2 := by
      simp [b₁, b₂, Matrix.mul_apply, splitSkewForm_apply, starMat_apply, antiDiagMat_apply,
        Fin.sum_univ_two, Fin.rev_zero]
      norm_num
    rw [hcalc] at hv
    norm_num at hv
  exact ⟨u₁, u₂, hcomm_ne, hcomm_mem⟩

private theorem bruhatRep_one_zero_eq_one {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ}
    (hn : 1 ≤ n) (hadm : IsAdmissibleDoubleCoset n 1 1 1 0) : bruhatRep σ hn hn hadm = 1 := by
  have hπ : bruhatPerm hn hn hadm = 1 := by
    ext j
    by_cases hj : j.1 < n
    · rw [bruhatPerm_apply_lt_n hn hn hadm j hj]
      simp only [Equiv.Perm.one_apply]
      split_ifs <;> omega
    · have hrev : j.rev.1 < n := by rw [Fin.val_rev]; omega
      have h1 : bruhatPerm hn hn hadm j.rev = j.rev := Fin.ext (by
        rw [bruhatPerm_apply_lt_n hn hn hadm j.rev hrev]
        split_ifs <;> omega)
      rw [bruhatPerm_rev] at h1
      exact congrArg Fin.val (Fin.rev_injective h1)
  apply Subtype.ext; apply Units.ext; ext i j
  rw [bruhatRep_def, signedPermUnitary_val_apply, hπ, Equiv.Perm.one_apply]
  change _ = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) i j
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; by_cases hj : i.1 < n <;> simp [hj]
  · simp [hij]

/-- Complete 3-cell double-coset verification for `Q_1 \ U(2, 2) / Q_1` over `ℂ`: every element of
`U(2, 2)` lies in `Q_1 · 1 · Q_1`, `Q_1 · w_mid · Q_1`, or `Q_1 · w_1 · Q_1`, these three
representatives have pairwise distinct invariants `(1, 0)`, `(0, 0)`, `(0, 1)`, and the three
double cosets are pairwise disjoint. -/
theorem u22_three_doubleCosets :
    let σ := starRingEnd ℂ
    let Q₁ := klingenParabolic σ 2 1 (by omega)
    let w_mid := klingenWeylMid σ (le_refl 2)
    let w₁ := klingenWeylOne σ (by omega : 1 ≤ 2)
    (∀ g : splitUnitaryGroup σ 2,
      (∃ q' q : Q₁, g = q'.1 * 1 * q.1) ∨
      (∃ q' q : Q₁, g = q'.1 * w_mid * q.1) ∨
      (∃ q' q : Q₁, g = q'.1 * w₁ * q.1)) ∧
    doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
      (1 : splitUnitaryGroup σ 2) = (1, 0) ∧
    doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) w_mid = (0, 0) ∧
    doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) w₁ = (0, 1) ∧
    (∀ q'₁ q₁ q'₂ q₂ : Q₁, q'₁.1 * 1 * q₁.1 ≠ q'₂.1 * w_mid * q₂.1) ∧
    (∀ q'₁ q₁ q'₂ q₂ : Q₁, q'₁.1 * 1 * q₁.1 ≠ q'₂.1 * w₁ * q₂.1) ∧
    (∀ q'₁ q₁ q'₂ q₂ : Q₁, q'₁.1 * w_mid * q₁.1 ≠ q'₂.1 * w₁ * q₂.1) := by
  let σ := starRingEnd ℂ
  have hinv1 : doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
      (1 : splitUnitaryGroup σ 2) = (1, 0) := by
    have hadm : IsAdmissibleDoubleCoset 2 1 1 1 0 :=
      isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩
    rw [← bruhatRep_one_zero_eq_one σ (by omega : 1 ≤ 2) hadm]
    exact doubleCosetInvariant_bruhatRep (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hadm
  have hinvW1 : doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
      (klingenWeylOne σ (by omega : 1 ≤ 2)) = (0, 1) := by
    rw [klingenWeylOne_def]
    exact doubleCosetInvariant_bruhatRep _ _ _
  have hinvMid : doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
      (klingenWeylMid σ (le_refl 2)) = (0, 0) := by
    rw [klingenWeylMid_def]
    exact doubleCosetInvariant_bruhatRep _ _ _
  refine ⟨fun g ↦ ?_, hinv1, hinvMid, hinvW1, ?_, ?_, ?_⟩
  · rcases klingen_doubleCoset_two_le star_involutive (by norm_num : (2 : ℂ) ≠ 0) (le_refl 2) g
      with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  · intro q'₁ q₁ q'₂ q₂ heq
    have h := congrArg (doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)) heq
    rw [doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left,
      doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left, hinv1, hinvMid] at h
    exact absurd h (by decide)
  · intro q'₁ q₁ q'₂ q₂ heq
    have h := congrArg (doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)) heq
    rw [doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left,
      doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left, hinv1, hinvW1] at h
    exact absurd h (by decide)
  · intro q'₁ q₁ q'₂ q₂ heq
    have h := congrArg (doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)) heq
    rw [doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left,
      doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left, hinvMid, hinvW1] at h
    exact absurd h (by decide)

private theorem finite_subgroup_coset_sum.{u, v} {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [Fintype H] (φ : H →* G) (hφ : Function.Injective φ) (F : G → ℂ) :
    ∃ (X : Type u) (_ : Fintype X) (sec : X → G),
      ∑ u : G, F u = ∑ x : X, ∑ h : H, F (φ h * sec x) := by
  classical
  let K : Subgroup G := φ.range
  let rEq : Setoid G :=
    ⟨fun a b ↦ a * b⁻¹ ∈ K,
      ⟨fun a ↦ by simp,
        fun {a b} hab ↦ by
          have := K.inv_mem hab
          simpa [mul_assoc] using this,
        fun {a b c} hab hbc ↦ by
          have := K.mul_mem hab hbc
          simpa [mul_assoc] using this⟩⟩
  let X : Type u := Quotient rEq
  have : Fintype X := Quotient.fintype rEq
  let sec : X → G := fun x ↦ Quotient.out x
  have hmem_fn : ∀ g : G, g * (sec (Quotient.mk rEq g))⁻¹ ∈ K := fun g ↦
    rEq.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk rEq g)))
  let e : X × H ≃ G :=
    { toFun := fun p ↦ φ p.2 * sec p.1
      invFun := fun g ↦ (Quotient.mk rEq g, Classical.choose (hmem_fn g))
      left_inv := fun ⟨x, h⟩ ↦ by
        have hrel : rEq.r (φ h * sec x) (sec x) := by
          change (φ h * sec x) * (sec x)⁻¹ ∈ K
          simp [K]
        have hq : Quotient.mk rEq (φ h * sec x) = x :=
          (Quotient.sound hrel).trans (Quotient.out_eq x)
        refine Prod.ext hq ?_
        have hspec : φ (Classical.choose (hmem_fn (φ h * sec x))) =
            (φ h * sec x) * (sec (Quotient.mk rEq (φ h * sec x)))⁻¹ :=
          Classical.choose_spec (hmem_fn (φ h * sec x))
        exact hφ (by rw [hspec, hq, mul_inv_cancel_right])
      right_inv := fun g ↦ by
        have hspec : φ (Classical.choose (hmem_fn g)) =
            g * (sec (Quotient.mk rEq g))⁻¹ :=
          Classical.choose_spec (hmem_fn g)
        dsimp only
        rw [hspec, inv_mul_cancel_right] }
  refine ⟨X, inferInstance, sec, ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

private theorem ringHom_id_involutive (R : Type*) [NonAssocSemiring R] :
    Function.Involutive (RingHom.id R) := fun _ ↦ rfl

private def zmod3UnipotentElem (z : ZMod 3) :
    unipotentRadical (RingHom.id (ZMod 3)) (le_refl 1) :=
  heisenbergElem (RingHom.id (ZMod 3)) (ringHom_id_involutive (ZMod 3)) (le_refl 1) 0
    (Matrix.of fun _ _ ↦ z) (by ext i j; fin_cases i; fin_cases j; simp)

private theorem zmod3UnipotentElem_mul (z₁ z₂ : ZMod 3) :
    zmod3UnipotentElem z₁ * zmod3UnipotentElem z₂ = zmod3UnipotentElem (z₁ + z₂) := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  dsimp only [zmod3UnipotentElem]
  rw [heisenbergElem_mul, heisenbergElem_val, heisenbergElem_val]
  simp only [add_zero, Matrix.zero_mul]; rfl

private theorem zmod3UnipotentElem_bij : Function.Bijective zmod3UnipotentElem := by
  refine ⟨fun z₁ z₂ h ↦ ?_, fun u ↦ ?_⟩
  · have hv := congrArg (fun u : unipotentRadical (RingHom.id (ZMod 3)) (le_refl 1) ↦
      u.1.1.1.val (block3Equiv (le_refl 1) (.inl 0)) (block3Equiv (le_refl 1) (.inr (.inr 0)))) h
    dsimp only [zmod3UnipotentElem] at hv
    rw [heisenbergElem_val, heisenbergElem_val, heisenbergMat_def, heisenbergMat_def,
      block3Mat_apply_inl_inr, block3Mat_apply_inl_inr] at hv
    simpa [Matrix.mul_apply, antiDiagMat_apply, Fin.rev_zero] using hv
  · rcases (exists_unique_heisenbergElem (RingHom.id (ZMod 3)) (ringHom_id_involutive (ZMod 3))
      (le_refl 1) u).exists with ⟨⟨b, z⟩, hz, rfl⟩
    refine ⟨z 0 0, ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    dsimp only [zmod3UnipotentElem]; rw [heisenbergElem_val, heisenbergElem_val]
    congr 1; · ext i j; fin_cases j
    · ext i j; fin_cases i; fin_cases j; rfl

private theorem zmod3UnipotentElem_zero : zmod3UnipotentElem 0 = 1 := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  dsimp only [zmod3UnipotentElem]; rw [heisenbergElem_val]
  rw [show (Matrix.of fun _ _ ↦ (0 : ZMod 3) : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 0 by ext i j; rfl]
  exact heisenbergMat_zero (RingHom.id (ZMod 3)) (le_refl 1)

private def zmod3CuspChar : ZMod 3 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => 0

private theorem zmod3CuspChar_sum (z₀ : ZMod 3) : ∑ z : ZMod 3, zmod3CuspChar (z + z₀) = 0 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases z₀
  · change (1 : ℂ) + (-1 + 0) = 0; norm_num
  · change (-1 : ℂ) + (0 + 1) = 0; norm_num
  · change (0 : ℂ) + (1 + -1) = 0; norm_num

private theorem zmod3_cuspidal_and_klingenSection_local :
    let σ := RingHom.id (ZMod 3)
    let _ : ∀ (d : ℕ) (hd : d ≤ 1), MeasurableSpace (unipotentRadical σ hd) := fun _ _ ↦ ⊤
    (∃ φ : splitUnitaryGroup σ 1 → ℂ,
      IsCuspidalUnitary (fun _ _ ↦ Measure.count) φ ∧ φ 1 = 1) ∧
    (∃ f : ℂ → splitUnitaryGroup σ 2 → ℂ,
      IsKlingenInducedSection (σ := σ) (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2)
        (fun _ _ ↦ Measure.count) 1 (fun _ ↦ 1) f ∧ f 0 1 = 1) := by
  classical
  let σ := RingHom.id (ZMod 3)
  let _ : ∀ (d : ℕ) (hd : d ≤ 1), MeasurableSpace (unipotentRadical σ hd) := fun _ _ ↦ ⊤
  let e : ZMod 3 ≃ unipotentRadical σ (le_refl 1) :=
    Equiv.ofBijective zmod3UnipotentElem zmod3UnipotentElem_bij
  let φ : splitUnitaryGroup σ 1 → ℂ := fun g ↦
    if h : ∃ z : ZMod 3, (zmod3UnipotentElem z).1.1 = g then zmod3CuspChar (Classical.choose h)
    else 0
  have hφ_elem : ∀ z : ZMod 3, φ (zmod3UnipotentElem z).1.1 = zmod3CuspChar z := fun z ↦ by
    have hex : ∃ z' : ZMod 3, (zmod3UnipotentElem z').1.1 = (zmod3UnipotentElem z).1.1 := ⟨z, rfl⟩
    dsimp only [φ]; split_ifs
    rw [zmod3UnipotentElem_bij.1 (Subtype.ext (Subtype.ext (Classical.choose_spec hex)))]
  have hφ1 : φ 1 = 1 := by
    have h1 : (1 : splitUnitaryGroup σ 1) = (zmod3UnipotentElem 0).1.1 := by
      rw [zmod3UnipotentElem_zero]; rfl
    rw [h1, hφ_elem 0]; rfl
  have hφ_cusp : IsCuspidalUnitary (fun _ _ ↦ Measure.count) φ := by
    rw [isCuspidalUnitary_iff]
    intro d hd1 hdm h
    have hd_eq : d = 1 := by omega
    subst hd_eq
    have : Fintype (unipotentRadical σ (le_refl 1)) := Fintype.ofEquiv (ZMod 3) e
    have : MeasurableSingletonClass (unipotentRadical σ (le_refl 1)) := ⟨fun _ ↦ trivial⟩
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    by_cases hh : ∃ z₀ : ZMod 3, (zmod3UnipotentElem z₀).1.1 = h
    · rcases hh with ⟨z₀, rfl⟩; rw [← Equiv.sum_comp e]
      have hterm : ∀ z : ZMod 3,
          φ ((e z).1.1 * (zmod3UnipotentElem z₀).1.1) = zmod3CuspChar (z + z₀) := fun z ↦ by
        change φ ((zmod3UnipotentElem z * zmod3UnipotentElem z₀).1.1) = _
        rw [zmod3UnipotentElem_mul, hφ_elem]
      simp_rw [hterm]; exact zmod3CuspChar_sum z₀
    · refine Finset.sum_eq_zero fun u₀ _ ↦ ?_
      have hnot : ¬ ∃ z : ZMod 3, (zmod3UnipotentElem z).1.1 = u₀.1.1 * h := by
        rintro ⟨z, hz⟩; rcases zmod3UnipotentElem_bij.2 u₀ with ⟨z₁, rfl⟩; apply hh
        refine ⟨z - z₁, ?_⟩
        have hmul := congrArg (fun x ↦ ((zmod3UnipotentElem (-z₁)).1.1) * x) hz
        rw [← mul_assoc] at hmul
        change (zmod3UnipotentElem (-z₁) * zmod3UnipotentElem z).1.1 =
          (zmod3UnipotentElem (-z₁) * zmod3UnipotentElem z₁).1.1 * h at hmul
        rw [zmod3UnipotentElem_mul, zmod3UnipotentElem_mul, neg_add_cancel,
          zmod3UnipotentElem_zero, show (-z₁ + z : ZMod 3) = z - z₁ by ring] at hmul
        simpa using hmul
      dsimp only [φ]; rw [dite_eq_right_iff.mpr fun h' ↦ absurd h' hnot]
  let f : ℂ → splitUnitaryGroup σ 2 → ℂ := fun _ g ↦
    if hg : g ∈ klingenParabolic σ 2 1 (by omega) then
      φ (leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩).2
    else 0
  have hf1 : f 0 1 = 1 := by
    have h1 : (1 : splitUnitaryGroup σ 2) ∈ klingenParabolic σ 2 1 (by omega) :=
      (klingenParabolic σ 2 1 (by omega)).one_mem
    dsimp only [f]; split_ifs
    change φ (leviProj σ (by omega : 1 ≤ 2) 1).2 = 1; rw [map_one]; exact hφ1
  have hf_sec : IsKlingenInducedSection (σ := σ) (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2)
      (fun _ _ ↦ Measure.count) 1 (fun _ ↦ 1) f := by
    refine ⟨?_, ?_, ?_⟩
    · intro s u g
      by_cases hg : g ∈ klingenParabolic σ 2 1 (by omega)
      · have hug : u.1.1 * g ∈ klingenParabolic σ 2 1 (by omega) :=
          (klingenParabolic σ 2 1 (by omega)).mul_mem u.1.2 hg
        dsimp only [f]; split_ifs
        have hu : leviProj σ (by omega : 1 ≤ 2) u.1 = 1 :=
          MonoidHom.mem_ker.mp ((unipotentRadical_def σ (by omega : 1 ≤ 2)) ▸ u.2)
        have hproj : leviProj σ (by omega : 1 ≤ 2) ⟨u.1.1 * g, hug⟩ =
            leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩ := by
          change leviProj σ _ (u.1 * ⟨g, hg⟩) = _
          rw [map_mul, hu, one_mul]
        rw [hproj]
      · have hug : u.1.1 * g ∉ klingenParabolic σ 2 1 (by omega) := fun h ↦ hg <| by
          have := (klingenParabolic σ 2 1 (by omega)).mul_mem
            ((klingenParabolic σ 2 1 (by omega)).inv_mem u.1.2) h; simpa [mul_assoc] using this
        dsimp only [f]; split_ifs; rfl
    · intro s a g
      have hkw : klingenWeight 2 1 (fun _ : ZMod 3 ↦ (1 : ℝ)) s a = 1 := by
        rw [klingenWeight_def]; simp
      have h1a : ((1 : GL (Fin 1) (ZMod 3) →* ℂˣ) a : ℂ) = 1 := rfl
      rw [h1a, hkw, one_mul, one_mul]
      by_cases hg : g ∈ klingenParabolic σ 2 1 (by omega)
      · have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).1 * g ∈
            klingenParabolic σ 2 1 (by omega) :=
          (klingenParabolic σ 2 1 (by omega)).mul_mem
            (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).2 hg
        dsimp only [f]; split_ifs
        have hproj : (leviProj σ (by omega : 1 ≤ 2) ⟨_, hmg⟩).2 =
            (leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩).2 := by
          change (leviProj σ _
            (leviEmbed σ (ringHom_id_involutive (ZMod 3)) _ (a, 1) * ⟨g, hg⟩)).2 = _
          rw [map_mul, leviProj_comp_leviEmbed]; simp
        rw [hproj]
      · have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).1 * g ∉
            klingenParabolic σ 2 1 (by omega) := fun h ↦ hg <| by
          have := (klingenParabolic σ 2 1 (by omega)).mul_mem
            ((klingenParabolic σ 2 1 (by omega)).inv_mem
              (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).2) h
          simpa [mul_assoc] using this
        dsimp only [f]; split_ifs; rfl
    · intro s g
      by_cases hg : g ∈ klingenParabolic σ 2 1 (by omega)
      · have hfun : (fun h : splitUnitaryGroup σ (2 - 1) ↦
            f s ((leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 * g)) =
            fun h ↦ φ (h * (leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩).2) := by
          ext h
          have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 *
              g ∈ klingenParabolic σ 2 1 (by omega) :=
            (klingenParabolic σ 2 1 (by omega)).mul_mem
              (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).2 hg
          dsimp only [f]; split_ifs
          change φ (leviProj σ _
            (leviEmbed σ (ringHom_id_involutive (ZMod 3)) _ (1, h) * ⟨g, hg⟩)).2 = _
          rw [map_mul, leviProj_comp_leviEmbed]; rfl
        rw [hfun]; exact isCuspidalUnitary_right_translate (fun _ _ ↦ Measure.count) hφ_cusp _
      · have hfun : (fun h : splitUnitaryGroup σ (2 - 1) ↦
            f s ((leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 * g)) =
            0 := by
          ext h
          have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 *
              g ∉ klingenParabolic σ 2 1 (by omega) := fun hh ↦ hg <| by
            have := (klingenParabolic σ 2 1 (by omega)).mul_mem
              ((klingenParabolic σ 2 1 (by omega)).inv_mem
                (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).2) hh
            simpa [mul_assoc] using this
          dsimp only [f, Pi.zero_apply]; split_ifs; rfl
        rw [hfun]; exact isCuspidalUnitary_zero (fun _ _ ↦ Measure.count)
  exact ⟨⟨φ, hφ_cusp, hφ1⟩, ⟨f, hf_sec, hf1⟩⟩

/-- Concrete elimination of the middle Bruhat coset `w_mid` on `U(2, 2)` over `ZMod 3` for a
genuine nonzero cuspidal function `φ` on `U(1, 1)` (`φ 1 = 1`) and its induced nonzero Klingen
section `f` (`f 0 1 = 1`): with respect to the exact Haar counting measure on `U_1 ≤ U(2, 2)`
the middle intertwining operator vanishes identically for all `(s, g)`, and with respect to the
normalized Haar probability measure `μD` on `U_1`, the constant term reduces identically to
`E_{Q_1, Q_1} = f_s + M_{w_1} f_s`. -/
private theorem u22_middle_coset_killed_witness :
    let σ := RingHom.id (ZMod 3)
    let _ : ∀ (d : ℕ) (hd : d ≤ 1), MeasurableSpace (unipotentRadical σ hd) := fun _ _ ↦ ⊤
    let _ : MeasurableSpace (unipotentRadical σ (Nat.le_succ 1)) := ⊤
    ∃ (φ : splitUnitaryGroup σ 1 → ℂ) (f : ℂ → splitUnitaryGroup σ 2 → ℂ)
      (μD : Measure (unipotentRadical σ (Nat.le_succ 1))),
      IsCuspidalUnitary (fun _ _ ↦ Measure.count) φ ∧ φ 1 = 1 ∧
      IsKlingenInducedSection (σ := σ) (ringHom_id_involutive (ZMod 3)) (Nat.le_succ 1)
        (fun _ _ ↦ Measure.count) 1 (fun _ ↦ 1) f ∧ f 0 1 = 1 ∧
      IsProbabilityMeasure μD ∧
      (∀ (s : ℂ) (g : splitUnitaryGroup σ 2),
        klingenIntertwiningOp (Measure.count : Measure (unipotentRadical σ (Nat.le_succ 1)))
          (klingenWeylMid σ (le_refl 2)) (f s) g = 0 ∧
        klingenConstantTerm μD (klingenEisensteinRankOne σ (le_refl 2) {1} {1} (f s)) g =
          f s g + klingenIntertwiningOp μD (klingenWeylOne σ (Nat.le_succ 1)) (f s) g) := by
  classical
  let σ := RingHom.id (ZMod 3)
  let _ : ∀ (d : ℕ) (hd : d ≤ 1), MeasurableSpace (unipotentRadical σ hd) := fun _ _ ↦ ⊤
  let _ : MeasurableSpace (unipotentRadical σ (Nat.le_succ 1)) := ⊤
  have : MeasurableSingletonClass (unipotentRadical σ (Nat.le_succ 1)) := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass (unipotentRadical σ (show 1 ≤ 2 - 1 by omega)) :=
    ⟨fun _ ↦ trivial⟩
  rcases zmod3_cuspidal_and_klingenSection_local with ⟨⟨φ, hφ_cusp, hφ1⟩, ⟨f, hf_sec, hf1⟩⟩
  let U2 := unipotentRadical σ (Nat.le_succ 1)
  let U1 := unipotentRadical σ (show 1 ≤ 2 - 1 by omega)
  have : Fintype U2 := Fintype.ofFinite U2
  have : Fintype U1 := Fintype.ofFinite U1
  have hcard_pos : 0 < Fintype.card U2 := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card U2 : ENNReal) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hcard_top : (Fintype.card U2 : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  let μD : Measure U2 := ((Fintype.card U2 : ENNReal)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure μD := by
    refine ⟨?_⟩
    simp only [μD, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel hcard_ne hcard_top
  refine ⟨φ, f, μD, hφ_cusp, hφ1, hf_sec, hf1, hprob, fun s g ↦ ?_⟩
  let embed : U1 →* U2 :=
    klingenWeylMidUnipotentEmbed σ (ringHom_id_involutive (ZMod 3)) (le_refl 2)
  have hembed_inj : Function.Injective embed :=
    klingenWeylMidUnipotentEmbed_injective σ (ringHom_id_involutive (ZMod 3)) (le_refl 2)
  let F : U2 → ℂ := fun u' ↦ f s (klingenWeylMid σ (le_refl 2) * u'.1.1 * g)
  rcases finite_subgroup_coset_sum embed hembed_inj F with ⟨X, hFX, sec, hsum⟩
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hcount_disint : ∫ u', F u' ∂(Measure.count : Measure U2) =
      ∫ x, (∫ u₀, F (embed u₀ * sec x) ∂(Measure.count : Measure U1))
        ∂(Measure.count : Measure X) := by
    rw [integral_fintype (Integrable.of_finite), integral_fintype (Integrable.of_finite)]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [hsum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_fintype (Integrable.of_finite)]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hmid_zero : klingenIntertwiningOp (Measure.count : Measure U2)
      (klingenWeylMid σ (le_refl 2)) (f s) g = 0 := by
    rw [klingenIntertwiningOp_def]
    exact klingenWeylMid_cell_integral_eq_zero_of_cuspidal (le_refl 2) hf_sec Measure.count
      Measure.count sec s g hcount_disint
  have hμD_disint : ∫ u', F u' ∂μD =
      ∫ x, (∫ u₀, F (embed u₀ * sec x) ∂(Measure.count : Measure U1))
        ∂(((Fintype.card U2 : ENNReal)⁻¹) • (Measure.count : Measure X)) := by
    rw [integral_smul_measure, integral_smul_measure, hcount_disint]
  have hct : klingenConstantTerm μD (klingenEisensteinRankOne σ (le_refl 2) {1} {1} (f s)) g =
      f s g + klingenIntertwiningOp μD (klingenWeylOne σ (Nat.le_succ 1)) (f s) g := by
    refine klingenConstantTerm_rankOne_eq_add_intertwining (le_refl 2) hf_sec μD μD μD
      (((Fintype.card U2 : ENNReal)⁻¹) • (Measure.count : Measure X)) sec {1} {1} s g
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite) ?_ ?_ hμD_disint
    · simp [mul_assoc]
    · simp [mul_assoc]
  exact ⟨hmid_zero, hct⟩

/-- Over `ℂ`, `klingenWeylMidUnipotentEmbed` embeds the full Borel unipotent radical
`U_1^{(1)} ≤ U(1, 1)` injectively into `U_1 ≤ U(2, 2)`, with an explicit nontrivial element. -/
theorem u22_complex_middle_unipotent_embed_injective :
    let σ := starRingEnd ℂ
    Function.Injective (klingenWeylMidUnipotentEmbed σ star_involutive (le_refl 2)) ∧
      ∃ u₀ : unipotentRadical σ (show 1 ≤ 2 - 1 by omega),
        u₀ ≠ 1 ∧ klingenWeylMidUnipotentEmbed σ star_involutive (le_refl 2) u₀ ≠ 1 := by
  let σ := starRingEnd ℂ
  refine ⟨klingenWeylMidUnipotentEmbed_injective σ star_involutive (le_refl 2), ?_⟩
  let u₀ : unipotentRadical σ (show 1 ≤ 2 - 1 by omega) :=
    heisenbergElem σ star_involutive (show 1 ≤ 2 - 1 by omega) 0 (Matrix.of fun _ _ ↦ (1 : ℂ))
      (by ext i j; fin_cases i; fin_cases j; simp)
  have hne : u₀ ≠ 1 := by
    intro h
    have hv := congrArg (fun u : unipotentRadical σ (show 1 ≤ 2 - 1 by omega) ↦
      u.1.1.1.val (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inl 0))
        (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inr (.inr 0)))) h
    dsimp only [u₀] at hv
    rw [heisenbergElem_val, heisenbergMat_def, block3Mat_apply_inl_inr] at hv
    have h1 : (1 : unipotentRadical σ (show 1 ≤ 2 - 1 by omega)).1.1.1.val
        (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inl 0))
        (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inr (.inr 0))) = 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) _ _ = 0; simp
    rw [h1] at hv
    simp [Matrix.mul_apply, antiDiagMat_apply, Fin.rev_zero] at hv
  refine ⟨u₀, hne, fun h ↦ hne ?_⟩
  exact klingenWeylMidUnipotentEmbed_injective σ star_involutive (le_refl 2)
    (h.trans (map_one _).symm)

/-- Explicit `U(2, 2)` local Klingen shifted L-ratio expansion (`n = 2`, degree-2 standard factor
times central factor). -/
theorem u22_localKlingenLRatio_eq (q : ℝ) (satake : Fin (2 * (2 - 1)) → ℂ) (χv χ₀v ωv s : ℂ) :
    localKlingenLRatio 2 q satake χv χ₀v ωv s =
      ((localEulerFactor q (satake 0 * χv) s * localEulerFactor q (satake 1 * χv) s) *
        localEulerFactor q (χ₀v * ωv ^ 2) (2 * s)) /
      ((localEulerFactor q (satake 0 * χv) (s + 1) * localEulerFactor q (satake 1 * χv) (s + 1)) *
        localEulerFactor q (χ₀v * ωv ^ 2) (2 * s + 1)) := by
  rw [localKlingenLRatio_def, localStandardLFactor_def, localStandardLFactor_def,
    localCentralLFactor_def, localCentralLFactor_def, Fin.prod_univ_two, Fin.prod_univ_two]

/-- When `ω_v` is quadratic (`ω_v^2 = 1`), the `U(2, 2)` local Klingen shifted L-ratio simplifies
the central twist `χ₀v * ωv ^ 2` to `χ₀v`. -/
theorem u22_localKlingenLRatio_quad_char (q : ℝ) (satake : Fin (2 * (2 - 1)) → ℂ)
    (χv χ₀v : ℂ) {ωv : ℂ} (hω : ωv ^ 2 = 1) (s : ℂ) :
    localKlingenLRatio 2 q satake χv χ₀v ωv s =
      ((localEulerFactor q (satake 0 * χv) s * localEulerFactor q (satake 1 * χv) s) *
        localEulerFactor q χ₀v (2 * s)) /
      ((localEulerFactor q (satake 0 * χv) (s + 1) * localEulerFactor q (satake 1 * χv) (s + 1)) *
        localEulerFactor q χ₀v (2 * s + 1)) := by
  rw [u22_localKlingenLRatio_eq, hω, mul_one]

/-- Concrete numerical evaluation of the `U(2, 2)` local Klingen shifted L-ratio at `q = 3`,
`s = 1`, `satake = ![1, -1]`, `χv = 1`, `χ₀v = 1`, `ωv = -1`: exact rational value `65 / 54 ≠ 0`. -/
private theorem u22_localKlingenLRatio_numerical_witness :
    localKlingenLRatio 2 3 ![1, -1] 1 1 (-1) 1 = 65 / 54 ∧
      localKlingenLRatio 2 3 ![1, -1] 1 1 (-1) 1 ≠ 0 := by
  have hval : localKlingenLRatio 2 3 ![1, -1] 1 1 (-1) 1 = 65 / 54 := by
    rw [u22_localKlingenLRatio_quad_char 3 ![1, -1] 1 1 (by norm_num) 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, localEulerFactor_def]
    have h1 : ((3 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (3 : ℂ)⁻¹ := by simp [Complex.cpow_neg_one]
    have h2 : ((3 : ℝ) : ℂ) ^ (-((1 : ℂ) + 1)) = ((3 : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show -((1 : ℂ) + 1) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast]
      norm_num
    have h2' : ((3 : ℝ) : ℂ) ^ (-(2 * (1 : ℂ))) = ((3 : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show -(2 * (1 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast]
      norm_num
    have h3 : ((3 : ℝ) : ℂ) ^ (-(2 * (1 : ℂ) + 1)) = ((3 : ℂ) ^ (3 : ℕ))⁻¹ := by
      rw [show -(2 * (1 : ℂ) + 1) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast]
      norm_num
    rw [h1, h2, h2', h3]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end WitnessU22

/-! ### 3. Instantiated Sanity Witness 2: Degenerate Case `r = 1, n = 1` (`U(1, 1)` Borel) -/

section WitnessU11

/-- For any commutative ring `K` and ring endomorphism `σ`, the rank-0 unitary group `U(0, 0)` is
a `Subsingleton` (the trivial group). -/
theorem splitUnitaryGroup_zero_subsingleton {K : Type*} [CommRing K] (σ : K →+* K) :
    Subsingleton (splitUnitaryGroup σ 0) :=
  ⟨fun _ _ ↦ Subtype.ext (Units.ext (Matrix.ext fun i _ ↦ Fin.elim0 i))⟩

/-- Over `ℂ`, the Levi unitary factor `U(0, 0)` of the Borel `Q_1 ≤ U(1, 1)` is trivial. -/
theorem u11_unitaryZero_subsingleton : Subsingleton (splitUnitaryGroup (starRingEnd ℂ) 0) :=
  splitUnitaryGroup_zero_subsingleton (starRingEnd ℂ)

/-- For `n = 1, r = 1` (the Borel subgroup `Q_1 ≤ U(1, 1)` over `ℂ`), the unipotent radical `U_1`
is abelian and has exact total real dimension `1 + 0 = 1`. -/
theorem u11_unipotentRadical_abelian_and_real_dim_one :
    (∀ u₁ u₂ : unipotentRadical (starRingEnd ℂ) (le_refl 1), u₁ * u₂ = u₂ * u₁) ∧
      Module.finrank ℝ hermitianMatOneComplexSubmodule +
        Module.finrank ℝ (Matrix (Fin 1) (Fin (2 * (1 - 1))) ℂ) = 1 := by
  refine ⟨fun u₁ u₂ ↦ ?_, ?_⟩
  · rcases (exists_unique_heisenbergElem (starRingEnd ℂ) star_involutive (le_refl 1) u₁).exists
      with ⟨⟨b₁, z₁⟩, hz₁, rfl⟩
    rcases (exists_unique_heisenbergElem (starRingEnd ℂ) star_involutive (le_refl 1) u₂).exists
      with ⟨⟨b₂, z₂⟩, hz₂, rfl⟩
    have hb₁ : b₁ = 0 := Matrix.ext fun _ j ↦ Fin.elim0 j
    have hb₂ : b₂ = 0 := Matrix.ext fun _ j ↦ Fin.elim0 j
    subst hb₁; subst hb₂
    have hu₁ : heisenbergElem (starRingEnd ℂ) star_involutive (le_refl 1) 0 z₁ hz₁ ∈
        heisenbergCenter (starRingEnd ℂ) star_involutive (le_refl 1) :=
      (mem_heisenbergCenter_iff (starRingEnd ℂ) star_involutive (le_refl 1)).mpr ⟨z₁, hz₁, rfl⟩
    exact (Subgroup.mem_center_iff.mp
      (heisenbergCenter_le_center (starRingEnd ℂ) star_involutive (le_refl 1) hu₁) _).symm
  · have h0 : Module.finrank ℝ (Matrix (Fin 1) (Fin (2 * (1 - 1))) ℂ) = 0 := by
      rw [Module.finrank_matrix]
      simp
    rw [finrank_real_hermitianMatOneComplex, h0]

private theorem u11_weylOne_not_mem_parabolic :
    klingenWeylOne (starRingEnd ℂ) (n := 1) le_rfl ∉
      klingenParabolic (starRingEnd ℂ) 1 1 le_rfl := by
  intro hmem
  have hv0 : (Pi.single (0 : Fin 2) (1 : ℂ)) ∈ stdIsotropicSubspace ℂ 1 1 le_rfl := by
    rw [mem_stdIsotropicSubspace_iff]
    intro j hj
    have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
    exact Pi.single_eq_of_ne hj0 1
  have hmap := (mem_klingenParabolic_iff le_rfl).mp hmem _ hv0
  have hmul : (klingenWeylOne (starRingEnd ℂ) (n := 1) le_rfl).1.val *ᵥ
      Pi.single (0 : Fin 2) (1 : ℂ) = Pi.single (1 : Fin 2) (1 : ℂ) := by
    rw [klingenWeylOne_def, bruhatRep_def, signedPermUnitary_mulVec_single]
    have hperm : bruhatPerm (n := 1) (r' := 1) (r := 1) (k := 0) (t := 1) le_rfl le_rfl
        (by rw [isAdmissibleDoubleCoset_iff]; omega) (0 : Fin 2) = (1 : Fin 2) := by
      apply Fin.ext
      have h := bruhatPerm_apply_lt_n (n := 1) (r' := 1) (r := 1) (k := 0) (t := 1) le_rfl le_rfl
        (by rw [isAdmissibleDoubleCoset_iff]; omega) (0 : Fin 2) (by decide)
      simpa using h
    rw [hperm]
    simp
  rw [hmul, mem_stdIsotropicSubspace_iff] at hmap
  have h1 := hmap (1 : Fin 2) (by decide)
  simp at h1

/-- Complete 2-cell double-coset verification for `Q_1 \ U(1, 1) / Q_1` over `ℂ`: every element of
`U(1, 1)` lies in `Q_1 · 1 · Q_1` or `Q_1 · w_1 · Q_1` (no middle cell), these two representatives
have invariants `(1, 0)` and `(0, 1)`, and the two double cosets are disjoint. -/
theorem u11_two_doubleCosets :
    let σ := starRingEnd ℂ
    let Q₁ := klingenParabolic σ 1 1 le_rfl
    let w₁ := klingenWeylOne σ (n := 1) le_rfl
    (∀ g : splitUnitaryGroup σ 1,
      (∃ q' q : Q₁, g = q'.1 * 1 * q.1) ∨
      (∃ q' q : Q₁, g = q'.1 * w₁ * q.1)) ∧
    doubleCosetInvariant σ le_rfl le_rfl (1 : splitUnitaryGroup σ 1) = (1, 0) ∧
    doubleCosetInvariant σ le_rfl le_rfl w₁ = (0, 1) ∧
    (∀ q'₁ q₁ q'₂ q₂ : Q₁, q'₁.1 * 1 * q₁.1 ≠ q'₂.1 * w₁ * q₂.1) := by
  let σ := starRingEnd ℂ
  have hinvW1 : doubleCosetInvariant σ le_rfl le_rfl
      (klingenWeylOne σ (n := 1) le_rfl) = (0, 1) := by
    rw [klingenWeylOne_def]
    exact doubleCosetInvariant_bruhatRep _ _ _
  have hinv1 : doubleCosetInvariant σ le_rfl le_rfl (1 : splitUnitaryGroup σ 1) = (1, 0) := by
    rcases bruhat_doubleCoset_exhaustive (σ := σ) star_involutive (by norm_num : (2 : ℂ) ≠ 0)
      le_rfl le_rfl (1 : splitUnitaryGroup σ 1) with ⟨k, t, hadm, q', q, h1eq⟩
    have hadm' := (isAdmissibleDoubleCoset_iff.mp hadm)
    have hinv_eq : doubleCosetInvariant σ le_rfl le_rfl (1 : splitUnitaryGroup σ 1) = (k, t) := by
      rw [h1eq, doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left,
        doubleCosetInvariant_bruhatRep]
    rcases (show (k = 1 ∧ t = 0) ∨ (k = 0 ∧ t = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hinv_eq
    · exfalso
      have hw : klingenWeylOne σ (n := 1) le_rfl = (q'⁻¹ * q⁻¹).1 := by
        have hrep : bruhatRep σ le_rfl le_rfl hadm = klingenWeylOne σ (n := 1) le_rfl := by
          rw [klingenWeylOne_def]
        rw [hrep] at h1eq
        have hmul := congrArg (fun x ↦ q'.1⁻¹ * x * q.1⁻¹) h1eq
        simpa [mul_assoc] using hmul.symm
      exact u11_weylOne_not_mem_parabolic (hw ▸ (q'⁻¹ * q⁻¹).2)
  refine ⟨fun g ↦ klingen_doubleCoset_one star_involutive (by norm_num : (2 : ℂ) ≠ 0) g,
    hinv1, hinvW1, ?_⟩
  intro q'₁ q₁ q'₂ q₂ heq
  have h := congrArg (doubleCosetInvariant σ le_rfl le_rfl) heq
  rw [doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left,
    doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left, hinv1, hinvW1] at h
  exact absurd h (by decide)

/-- Smooth local degeneration at `n = 1, r = 1` (`U(1, 1)` Borel):
when the intertwining operator factors at an unramified place as
`M_{w_1} f(g) = Λ_v(s) * M_rest`,
(i) `localKlingenLRatio 1` simplifies identically to `L_v(2s, χ₀) / L_v(2s + 1, χ₀)`,
(ii) the 2-cell constant term evaluates to `f(g) + (L_v(2s, χ₀) / L_v(2s + 1, χ₀)) * M_rest`
with no cuspidality hypothesis on `U(0, 0)`, and
(iii) equals `f(g)` plus the single rank-1 Gindikin–Karpelevich `tsum` times `M_rest`. -/
theorem u11_constantTerm_smooth_degeneration_local {K : Type*} [CommRing K] {σ : K →+* K}
    {mU1 : MeasurableSpace (unipotentRadical σ (le_refl 1))}
    (μD μU1 : @Measure (unipotentRadical σ (le_refl 1)) mU1) [IsProbabilityMeasure μD]
    (Γ₁ : Finset (splitUnitaryGroup σ 1))
    (f : splitUnitaryGroup σ 1 → ℂ) (g : splitUnitaryGroup σ 1)
    (hinv : ∀ u' : unipotentRadical σ (le_refl 1), f (u'.1.1 * g) = f g)
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (le_refl 1) ↦
      f (klingenWeylOne σ le_rfl * γ * (u'.1.1 * g))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f (klingenWeylOne σ le_rfl * γ * (u'.1.1 * g)) ∂μD =
      ∫ u', f (klingenWeylOne σ le_rfl * u'.1.1 * g) ∂μU1)
    {q : ℝ} (hq : 1 < q) (satake : Fin (2 * (1 - 1)) → ℂ) (χv χ₀v ωv s M_rest : ℂ)
    (hcent : ‖χ₀v * (q : ℂ) ^ (-(2 * s))‖ < 1)
    (hM_eq : klingenIntertwiningOp μU1 (klingenWeylOne σ le_rfl) f g =
      localKlingenLRatio 1 q satake χv χ₀v ωv s * M_rest) :
    localKlingenLRatio 1 q satake χv χ₀v ωv s =
        localEulerFactor q χ₀v (2 * s) / localEulerFactor q χ₀v (2 * s + 1) ∧
      klingenConstantTerm μD (klingenEisensteinRankOneN1 σ Γ₁ f) g =
        f g + (localEulerFactor q χ₀v (2 * s) / localEulerFactor q χ₀v (2 * s + 1)) * M_rest ∧
      klingenConstantTerm μD (klingenEisensteinRankOneN1 σ Γ₁ f) g =
        f g + (1 + ∑' k : ℕ, ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) *
          (χ₀v * (q : ℂ) ^ (-(2 * s + 1))) ^ (k + 1)) * M_rest := by
  have hct := klingenConstantTerm_rankOne_n1 μD μU1 Γ₁ f g hinv hint₁ hunfold₁
  have hloc := localKlingenLRatio_eq_central_when_n_eq_one q satake χv χ₀v ωv s
  have hgk := gindikinKarpelevich_root_tsum hq hcent
  refine ⟨hloc, ?_, ?_⟩
  · rw [hct, hM_eq, hloc]
  · rw [hct, hM_eq, hloc, ← hgk]

/-- Smooth global degeneration at `n = 1, r = 1` (`U(1, 1)` Borel):
(i) `globalKlingenLRatio S 1` reduces identically to `L^S(2s, χ₀) / L^S(2s + 1, χ₀)`, and
(ii) the 2-cell constant term evaluates directly to
`f(g) + (L^S(2s, χ₀) / L^S(2s + 1, χ₀)) * ∏_{v ∈ S} M_v^*`
with no cuspidality hypothesis on `U(0, 0)`. -/
theorem u11_constantTerm_smooth_degeneration_global {K Place : Type*} [CommRing K] {σ : K →+* K}
    {mU1 : MeasurableSpace (unipotentRadical σ (le_refl 1))}
    (μD μU1 : @Measure (unipotentRadical σ (le_refl 1)) mU1) [IsProbabilityMeasure μD]
    (Γ₁ : Finset (splitUnitaryGroup σ 1))
    (f : splitUnitaryGroup σ 1 → ℂ) (g : splitUnitaryGroup σ 1)
    (hinv : ∀ u' : unipotentRadical σ (le_refl 1), f (u'.1.1 * g) = f g)
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (le_refl 1) ↦
      f (klingenWeylOne σ le_rfl * γ * (u'.1.1 * g))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f (klingenWeylOne σ le_rfl * γ * (u'.1.1 * g)) ∂μD =
      ∫ u', f (klingenWeylOne σ le_rfl * u'.1.1 * g) ∂μU1)
    (S : Finset Place) (q : Place → ℝ) (satake : Place → Fin (2 * (1 - 1)) → ℂ)
    (χp χ₀ ω : Place → ℂ) (s : ℂ) {M Mnorm : Place → ℂ}
    (hS : ∀ v ∈ S, M v = Mnorm v)
    (hcompl : ∀ v ∉ S, M v = localKlingenLRatio 1 (q v) (satake v) (χp v) (χ₀ v) (ω v) s * Mnorm v)
    (hcompl1 : ∀ v ∉ S, Mnorm v = 1) {a₂ b₂ : ℂ}
    (ha₂ : HasProd (fun v : {v : Place // v ∉ S} ↦ localEulerFactor (q v.1) (χ₀ v.1) (2 * s)) a₂)
    (hb₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localEulerFactor (q v.1) (χ₀ v.1) (2 * s + 1)) b₂)
    (hb₂0 : b₂ ≠ 0)
    (hM_eq : klingenIntertwiningOp μU1 (klingenWeylOne σ le_rfl) f g =
      ∏' v : Place, M v) :
    globalKlingenLRatio S 1 q satake χp χ₀ ω s =
        (∏' v : {v : Place // v ∉ S}, localEulerFactor (q v.1) (χ₀ v.1) (2 * s)) /
          (∏' v : {v : Place // v ∉ S}, localEulerFactor (q v.1) (χ₀ v.1) (2 * s + 1)) ∧
      klingenConstantTerm μD (klingenEisensteinRankOneN1 σ Γ₁ f) g =
        f g + ((∏' v : {v : Place // v ∉ S}, localEulerFactor (q v.1) (χ₀ v.1) (2 * s)) /
          (∏' v : {v : Place // v ∉ S}, localEulerFactor (q v.1) (χ₀ v.1) (2 * s + 1))) *
            ∏ v ∈ S, Mnorm v := by
  have hglob := globalKlingenLRatio_n_eq_one S q satake χp χ₀ ω s
  have hct := klingenConstantTerm_rankOne_n1 μD μU1 Γ₁ f g hinv hint₁ hunfold₁
  have ha₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor 1 (q v.1) (satake v.1) (χp v.1) s) 1 := by
    simp only [localStandardLFactor_one]
    exact hasProd_one
  have hb₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor 1 (q v.1) (satake v.1) (χp v.1) (s + 1)) 1 := by
    simp only [localStandardLFactor_one]
    exact hasProd_one
  have ha₂' : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor 1 (q v.1) (χ₀ v.1) (ω v.1) (2 * s)) a₂ := by
    simpa only [localCentralLFactor_one] using ha₂
  have hb₂' : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor 1 (q v.1) (χ₀ v.1) (ω v.1) (2 * s + 1)) b₂ := by
    simpa only [localCentralLFactor_one] using hb₂
  have hprod := (globalIntertwining_eq_klingenLRatio_mul_normalized S 1 q satake χp χ₀ ω s hS
    hcompl hcompl1 ha₁ ha₂' hb₁ hb₂' one_ne_zero hb₂0).2
  refine ⟨hglob, ?_⟩
  rw [hct, hM_eq, hprod, hglob]

/-- Concrete numerical check of the `n = 1` degeneration at `q = 2`, `χ₀v = 1`, `s = 1`:
`localKlingenLRatio 1 2 satake χv 1 ωv 1 = (1 - 2⁻¹ ^ 3) / (1 - 2⁻¹ ^ 2) = 7 / 6`. -/
private theorem u11_localKlingenLRatio_numerical_witness
    (satake : Fin (2 * (1 - 1)) → ℂ) (χv ωv : ℂ) :
    localKlingenLRatio 1 2 satake χv 1 ωv 1 =
        (1 - (2 : ℂ)⁻¹ ^ 3) / (1 - (2 : ℂ)⁻¹ ^ 2) ∧
      localKlingenLRatio 1 2 satake χv 1 ωv 1 = 7 / 6 := by
  have h1 : localKlingenLRatio 1 2 satake χv 1 ωv 1 =
      (1 - (2 : ℂ)⁻¹ ^ 3) / (1 - (2 : ℂ)⁻¹ ^ 2) := by
    rw [localKlingenLRatio_eq_central_when_n_eq_one, localEulerFactor_ratio]
    have hp2 : ((2 : ℝ) : ℂ) ^ (-(2 * (1 : ℂ))) = (2 : ℂ)⁻¹ ^ 2 := by
      rw [show -(2 * (1 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast, inv_pow]
      norm_num
    have hp3 : ((2 : ℝ) : ℂ) ^ (-(2 * (1 : ℂ) + 1)) = (2 : ℂ)⁻¹ ^ 3 := by
      rw [show -(2 * (1 : ℂ) + 1) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast, inv_pow]
      norm_num
    rw [one_mul, one_mul, hp2, hp3]
  exact ⟨h1, by rw [h1]; norm_num⟩

end WitnessU11

end PaperLib.NumberTheory.Automorphic.UnitaryKlingen

end
