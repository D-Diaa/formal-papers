module

public import PaperLib.AlgebraicGeometry.Modules.DModules.BernsteinSato.Roots
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal
public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.Frobenius.TestIdealDiscreteness

import PaperLib.AlgebraicGeometry.Cohomology.ClosedPointReduction
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiberIdealSpreading
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiberRegularitySpreading
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.GeneralProductReduction
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.GenericReductionSeparation
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogResolutionFormula
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-!
# Comparison of Multiplier Ideals, Bernstein–Sato Roots, and Test Ideals Under Reduction Mod `p`

This module formalizes the characteristic-zero / positive-characteristic comparison infrastructure
linking valuative multiplier ideals, jumping numbers, log canonical thresholds, Bernstein–Sato
polynomial roots, and generalized test ideals across closed-point fibers of integral models over
finitely generated `ℤ`-subalgebras:

1. **Unconditional boundary, spreading, and Weak Ordinarity conjecture declarations**
   (proved under standard Lean axioms):
   - `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.jumpingNumbers_bot_eq_empty`
     (unconditional emptiness of jumping numbers for the zero ideal sheaf `⊥`).
   - Under `PaperLib.AlgebraicGeometry.Scheme.ModelOver`:
     `WeakOrdinarityDenseTestConjecture` (open arithmetic conjecture predicting Zariski-dense
     closed-point agreement between test ideals and reduced multiplier ideals),
     `testIdeal_eq_genericReduction_multiplierIdeal_of_nonpos`,
     `testIdeal_top_eq_genericReduction_multiplierIdeal_top`,
     `exists_cofinite_primes_testIdeal_zero_eq` (unconditional closed-fiber comparison theorems at
     nonpositive exponents and at the unit ideal sheaf), and `hara_yoshida_fiber_regular`,
     `hara_yoshida_fiber_annihilator_bot` (unconditional closed-fiber $F$-finite regularity and
     chartwise zero-annihilator spreading).
2. **Published foundational pillars (`megatheorem`) and corollaries (`@[megatheorem_corollary]`)**:
   - **Lazarsfeld (2004, Chapter 9) & Ein–Lazarsfeld–Smith–Varolin (2004, §1)**: the finite
     log-resolution formula (`lazarsfeld_multiplierIdeal_logResolution_formula` in
     `PaperLib.AlgebraicGeometry.ResolutionOfSingularities`, deduced from Hironaka's strong log
     resolution via `LogResolutionFormula`), from which we deduce rationality and local finiteness
     of `jumpingNumbers` and positivity and attainment of `logCanonicalThreshold`
     (`lazarsfeld_jumpingNumbers_rat`, `lazarsfeld_jumpingNumbers_locallyFinite`,
     `lazarsfeld_logCanonicalThreshold_spec`), together with general-product reduction on affine
     smooth varieties (`lazarsfeld_multiplierIdeal_general_product`).
   - **Kollár (1997, Theorem 10.6)**: `-lct(f)` is the largest root of `b_f(s)`
     (`kollar_neg_lct_largest_bernsteinSato_root`), from which we deduce the exact log canonical
     thresholds `5 / 6`, `9 / 20`, and `9 / 20` of `x^2 + y^3`, `x^5 + y^4`, and
     `x^5 + x^3 y^2 + y^4` (`logCanonicalThreshold_cusp`, `logCanonicalThreshold_five_four`,
     `logCanonicalThreshold_deformed_four_five`).
   - **Hara–Yoshida (2003, Theorem 6.8) & Mustață–Zhang (2013, Theorem B & §3)**: the unified
     effective two-sided comparison theorem
     (`effective_testIdeal_multiplierIdeal_comparison` in
     `PaperLib.AlgebraicGeometry.ResolutionOfSingularities`), giving
     `𝒥(X, I^{α + C / p_t})_t ≤ τ(I_t^α) ≤ 𝒥(X, I^α)_t` uniformly across closed fibers `X_t` and
     `α ≥ 0`. Combined with `lazarsfeld_multiplierIdeal_logResolution_formula` and
     `hara_yoshida_genericReduction_ne_large_char`, this yields universal containment
     (`hara_yoshida_fiber_testIdeal_le`, `hara_yoshida_testIdeal_le_multiplierIdeal`),
     large-characteristic equality (`hara_yoshida_fiber_testIdeal_eq_large_char`,
     `hara_yoshida_testIdeal_eq_multiplierIdeal_large_char`), generic closed-fiber nontriviality at
     `lct` (`hara_yoshida_fiber_nontrivial_at_lct`), `fpt(I_t) ≤ lct(I)`,
     `lim_{p_t → ∞} fpt(I_t) = lct(I)`, conditional Zariski-dense equality `fpt(I_t) = lct(I)`
     under `WeakOrdinarityDenseTestConjecture`, and both the existence
     (`mustata_zhang_exists_fJumpingNumber_in_Ioc`) and uniform `O(1 / p_t)` lower bound
     (`mustata_zhang_fJumpingNumber_lower_bound`, `mustata_zhang_fJumpingNumber_interval_bound`)
     for $F$-jumping numbers in `(λ', λ]`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Scheme.ModelOver.WeakOrdinarityDenseTestConjecture`

## Main results

- In `PaperLib.AlgebraicGeometry.ResolutionOfSingularities`:
  `jumpingNumbers_bot_eq_empty`, `lazarsfeld_multiplierIdeal_logResolution_formula`,
  `effective_testIdeal_multiplierIdeal_comparison`
- In `PaperLib.AlgebraicGeometry.Scheme`:
  `lazarsfeld_jumpingNumbers_rat`, `lazarsfeld_jumpingNumbers_locallyFinite`,
  `lazarsfeld_logCanonicalThreshold_spec`, `lazarsfeld_multiplierIdeal_general_product`,
  `kollar_neg_lct_largest_bernsteinSato_root`, `logCanonicalThreshold_cusp`,
  `logCanonicalThreshold_five_four`, `logCanonicalThreshold_deformed_four_five`
- In `PaperLib.AlgebraicGeometry.Scheme.ModelOver`:
  `testIdeal_eq_genericReduction_multiplierIdeal_of_nonpos`,
  `testIdeal_top_eq_genericReduction_multiplierIdeal_top`,
  `exists_cofinite_primes_testIdeal_zero_eq`, `hara_yoshida_fiber_regular`,
  `hara_yoshida_fiber_annihilator_bot`, `hara_yoshida_fiber_nontrivial_at_lct`,
  `hara_yoshida_testIdeal_le_multiplierIdeal`,
  `hara_yoshida_testIdeal_eq_multiplierIdeal_large_char`,
  `exists_basicOpen_fPureThreshold_le_logCanonicalThreshold`,
  `exists_basicOpen_fPureThreshold_tendsto_logCanonicalThreshold`,
  `dense_fPureThreshold_eq_logCanonicalThreshold_of_conjecture`,
  `mustata_zhang_exists_fJumpingNumber_in_Ioc`, `mustata_zhang_fJumpingNumber_interval_bound`

## References

- L. Ein, R. Lazarsfeld, K. E. Smith, and D. Varolin, *Jumping coefficients of multiplier ideals*,
  Duke Math. J. **123** (2004), no. 3, 469–506, DOI `10.1215/S0012-7094-04-12333-4`, §1.
- N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
  Math. Soc. **355** (2003), no. 8, 3143–3174, DOI `10.1090/S0002-9947-03-03285-9`.
- J. Kollár, *Singularities of pairs*, Algebraic Geometry—Santa Cruz 1995, Proc. Sympos. Pure
  Math., vol. 62, Part 1, Amer. Math. Soc., Providence, RI, 1997, pp. 221–287,
  DOI `10.1090/pspum/062.1/1492525`.
- R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
  DOI `10.1007/978-3-642-18810-7`, Proposition 9.2.32, Lemma 9.3.21, Proposition 9.3.24,
  Definition 9.3.60, Proposition 9.2.28.
- M. Mustață and W. Zhang, *Estimates for F-jumping numbers and bounds for
  Hartshorne–Speiser–Lyubeznik numbers*, Nagoya Math. J. **210** (2013), 133–160,
  DOI `10.1215/00277630-2077035`.
- M. Mustață and V. Srinivas, *Ordinary varieties and the comparison between multiplier ideals and
  test ideals*, J. Amer. Math. Soc. **24** (2011), no. 1, 173–207,
  DOI `10.1090/S0894-0347-2010-00678-9`.
- B. Bhatt, K. Schwede, and S. Takagi, *The weak ordinarity conjecture and $F$-singularities*,
  Adv. Stud. Pure Math. **74** (2017), 41–78, DOI `10.2969/aspm/07410011`.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

/-! ### 0. Zero-Ideal Jumping Numbers and Lazarsfeld's Log-Resolution Formula -/

private lemma multiplierIdeal_bot_half_eq (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {c : ℝ} (hc : 0 < c) :
    X.multiplierIdeal K ⊥ (c / 2) = X.multiplierIdeal K ⊥ c := by
  refine le_antisymm ?_ (X.multiplierIdeal_anti K ⊥ (by linarith))
  simpa using X.multiplierIdeal_pow_le K (J := ⊥) (I := ⊥) (d := 2) (by omega) bot_le c

/-- For the zero ideal sheaf `⊥`, `X.jumpingNumbers K ⊥ = ∅` under standard Lean axioms, since
scaling the divisorial order `r ↦ 2 * r` shows `𝒥(X, ⊥^{c / 2}) = 𝒥(X, ⊥^c)` for all `c > 0`. -/
theorem jumpingNumbers_bot_eq_empty (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    X.jumpingNumbers K ⊥ = ∅ := by
  ext c
  simp only [Scheme.mem_jumpingNumbers_iff, Scheme.isJumpingNumber_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hc_pos hjump
  exact hjump (c / 2) (by linarith) (by linarith) (multiplierIdeal_bot_half_eq K X hc_pos)

/-- **Lazarsfeld's log-resolution formula for multiplier ideals**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
DOI `10.1007/978-3-642-18810-7`, Proposition 9.2.32 & Lemma 9.3.21;
L. Ein, R. Lazarsfeld, K. E. Smith, and D. Varolin, *Jumping coefficients of multiplier ideals*,
Duke Math. J. **123** (2004), no. 3, 469–506, DOI `10.1215/S0012-7094-04-12333-4`, §1):
on a smooth algebraic variety `X` over a field `K` of characteristic zero, for every nonzero
quasi-coherent ideal sheaf `I ≠ ⊥`, a single log resolution `f : Y ⟶ X` of `(X, I)` with
`I · 𝒪_Y = 𝒪_Y(-∑ r_i E_i)` and relative canonical divisor `K_{Y/X} = ∑ (A_i - 1) E_i` computes
the valuative multiplier ideal `X.multiplierIdeal K I c` for all `c ≥ 0` via the finite
intersection `⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ (⌊c * r_i + 1 - A_i⌋).toNat).map f`
with positive integers `r_i, A_i ≥ 1` (and `m > 0` whenever `I ≠ ⊤`).

Deduced from Hironaka's strong log resolution via `multiplierIdeal_logResolution_formula`. -/
@[megatheorem_corollary]
theorem lazarsfeld_multiplierIdeal_logResolution_formula (K : Type u) [Field K]
    [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [X.IsSmoothVarietyOver K] {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (m : ℕ) (y : Fin m → CodimensionOnePoint Y)
      (r A : Fin m → ℕ),
      (I ≠ ⊤ → 0 < m) ∧
      (∀ i, 1 ≤ r i ∧ 1 ≤ A i) ∧
      ∀ c : ℝ, 0 ≤ c →
        X.multiplierIdeal K I c =
          ⨅ i : Fin m,
            (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f :=
  multiplierIdeal_logResolution_formula K X hI_bot

/-- Unconditional base-case witness for `lazarsfeld_multiplierIdeal_logResolution_formula` on
`Spec (.of ℚ[X])` at `I = ⊤` (with `m = 0`), together with exact agreement at the origin divisor
`P₀` and `c = 1` (`m = 1, r = 1, A = 1`). -/
private theorem lazarsfeld_logResolution_formula_base_witness :
    let X₀ : Scheme.{0} := Spec (.of ℚ[X])
    (∃ (Y : Scheme.{0}) (f : Y ⟶ X₀) (m : ℕ) (y : Fin m → CodimensionOnePoint Y)
        (r A : Fin m → ℕ),
        ((⊤ : X₀.IdealSheafData) ≠ ⊤ → 0 < m) ∧
        (∀ i, 1 ≤ r i ∧ 1 ≤ A i) ∧
        ∀ c : ℝ, 0 ≤ c →
          X₀.multiplierIdeal ℚ ⊤ c =
            ⨅ i : Fin m,
              (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f) ∧
    (X₀.multiplierIdeal ℚ (X₀.primeDivisorIdeal specRatPolyOrigin) 1 =
      ⨅ _ : Fin 1,
        (X₀.primeDivisorIdeal specRatPolyOrigin ^
          (⌊(1 : ℝ) * ((1 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ)⌋).toNat).map (𝟙 X₀)) := by
  dsimp only
  let X₀ : Scheme.{0} := Spec (.of ℚ[X])
  constructor
  · refine ⟨X₀, 𝟙 X₀, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun h ↦ absurd rfl h,
      fun i ↦ Fin.elim0 i, fun c _ ↦ ?_⟩
    rw [X₀.multiplierIdeal_top ℚ c, iInf_of_empty]
  · have hexp : (⌊(1 : ℝ) * ((1 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ)⌋).toNat = 1 := by norm_num
    have hmap_id : (X₀.primeDivisorIdeal specRatPolyOrigin).map (𝟙 X₀) =
        X₀.primeDivisorIdeal specRatPolyOrigin := by
      have h1 := Scheme.IdealSheafData.comap_map_of_isOpenImmersion
        (X₀.primeDivisorIdeal specRatPolyOrigin) (𝟙 X₀)
      rwa [Scheme.IdealSheafData.comap_id] at h1
    rw [Scheme.multiplierIdeal_specRatPolyOrigin_one, ciInf_const, hexp, pow_one, hmap_id]

/-- Hypothesis-sharpness counterexample for `lazarsfeld_multiplierIdeal_logResolution_formula`:
dropping `hI_bot : I ≠ ⊥` makes the conclusion literally false on `Spec (.of ℚ[X])` at `I = ⊥`,
since `⊥ ≠ ⊤` would force `0 < m` and a strict jump between `c₀ / 2` and `c₀ = min (A i / r i)`,
contradicting `multiplierIdeal_bot_half_eq`. -/
private theorem lazarsfeld_logResolution_formula_bot_sharpness :
    let X₀ : Scheme.{0} := Spec (.of ℚ[X])
    ¬ ∃ (Y : Scheme.{0}) (f : Y ⟶ X₀) (m : ℕ) (y : Fin m → CodimensionOnePoint Y)
        (r A : Fin m → ℕ),
        ((⊥ : X₀.IdealSheafData) ≠ ⊤ → 0 < m) ∧
        (∀ i, 1 ≤ r i ∧ 1 ≤ A i) ∧
        ∀ c : ℝ, 0 ≤ c →
          X₀.multiplierIdeal ℚ ⊥ c =
            ⨅ i : Fin m,
              (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f := by
  dsimp only
  let X₀ : Scheme.{0} := Spec (.of ℚ[X])
  rintro ⟨Y, f, m, y, r, A, hm_pos_imp, hrA, hform⟩
  have hbot_ne_top : (⊥ : X₀.IdealSheafData) ≠ ⊤ := fun htop ↦
    X₀.primeDivisorIdeal_ne_top specRatPolyOrigin
      (top_le_iff.mp (htop ▸ (bot_le : ⊥ ≤ X₀.primeDivisorIdeal specRatPolyOrigin)))
  have hm_pos : 0 < m := hm_pos_imp hbot_ne_top
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
  obtain ⟨i₀, -, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin m ↦ (A i : ℝ) / (r i : ℝ)) hne
  let c₀ : ℝ := (A i₀ : ℝ) / (r i₀ : ℝ)
  have hAi₀ : (0 : ℝ) < (A i₀ : ℝ) := by exact_mod_cast (hrA i₀).2
  have hri₀ : (0 : ℝ) < (r i₀ : ℝ) := by exact_mod_cast (hrA i₀).1
  have hc₀_pos : 0 < c₀ := div_pos hAi₀ hri₀
  have hhalf_top : X₀.multiplierIdeal ℚ ⊥ (c₀ / 2) = ⊤ := by
    rw [hform (c₀ / 2) (by linarith), eq_top_iff]
    refine le_iInf fun i ↦ ?_
    have hri : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hrA i).1
    have hle_i : c₀ ≤ (A i : ℝ) / (r i : ℝ) := hi₀_min i (Finset.mem_univ i)
    have hlt_mul : (c₀ / 2) * (r i : ℝ) < (A i : ℝ) :=
      (lt_div_iff₀ hri).mp (by linarith)
    have hfl : ⌊(c₀ / 2) * (r i : ℝ) + 1 - (A i : ℝ)⌋ ≤ 0 := by
      have hlt1 : ⌊(c₀ / 2) * (r i : ℝ) + 1 - (A i : ℝ)⌋ < (1 : ℤ) :=
        Int.floor_lt.mpr (by push_cast; linarith)
      omega
    rw [Int.toNat_of_nonpos hfl, pow_zero, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.map_top]
  have hc₀_ne_top : X₀.multiplierIdeal ℚ ⊥ c₀ ≠ ⊤ := fun htop ↦ by
    have hle : (⊤ : X₀.IdealSheafData) ≤
        (Y.primeDivisorIdeal (y i₀) ^ (⌊c₀ * (r i₀ : ℝ) + 1 - (A i₀ : ℝ)⌋).toNat).map f := by
      rw [← htop, hform c₀ hc₀_pos.le]
      exact iInf_le _ i₀
    have hval : c₀ * (r i₀ : ℝ) + 1 - (A i₀ : ℝ) = 1 := by
      dsimp only [c₀]
      rw [div_mul_cancel₀ _ hri₀.ne']
      ring
    rw [hval, Int.floor_one, Int.toNat_one, pow_one,
      Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_top] at hle
    exact Y.primeDivisorIdeal_ne_top (y i₀) (top_le_iff.mp hle)
  exact hc₀_ne_top ((multiplierIdeal_bot_half_eq ℚ X₀ hc₀_pos).symm.trans hhalf_top)

/-- **Effective two-sided comparison between generalized test ideals and multiplier ideals**
(N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
Math. Soc. **355** (2003), no. 8, 3143–3174, DOI `10.1090/S0002-9947-03-03285-9`, Theorem 6.8;
M. Mustață and W. Zhang, *Estimates for F-jumping numbers and bounds for
Hartshorne–Speiser–Lyubeznik numbers*, Nagoya Math. J. **210** (2013), 133–160,
DOI `10.1215/00277630-2077035`, Theorem B & §3): for an integral model `(M, I_A)` of a nonzero
quasi-coherent ideal sheaf `I ≠ ⊥` on a smooth algebraic variety `X` over a field `K` of
characteristic zero (`hA : A.FG`), there exist `C : ℕ` and a nonzero `a : A` such that at every
closed point `t ∈ basicOpen a` of residue characteristic `p_t = specResidueChar t` and every
exponent `α ≥ 0`,
`𝒥(X, I^{α + C / p_t})_t ≤ τ(X_t, I_t^α) ≤ 𝒥(X, I^α)_t`.

Justification: Requires > 5,000 LOC of absent Deligne–Illusie mod-`p` Frobenius splitting,
Kawamata–Viehweg vanishing, and uniform Cartier-operator degree bounds across integral models. -/
megatheorem effective_testIdeal_multiplierIdeal_comparison (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [X.IsSmoothVarietyOver K] (M : X.ModelOver K A)
    {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) {I_A : M.model.IdealSheafData}
    (hmod : M.IsIdealModel I I_A) :
    ∃ (C : ℕ) (a : A), a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ α : ℝ, 0 ≤ α →
          M.genericReduction
              (X.multiplierIdeal K I (α + (C : ℝ) / (Scheme.specResidueChar t : ℝ))) t ≤
            (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal I_A t) α ∧
          (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal I_A t) α ≤
            M.genericReduction (X.multiplierIdeal K I α) t

private noncomputable def specRatModel :
    (Spec (.of ℚ)).ModelOver ℚ (⊥ : Subalgebra ℤ ℚ) where
  model := Spec (.of (⊥ : Subalgebra ℤ ℚ))
  proj := 𝟙 (Spec (.of (⊥ : Subalgebra ℤ ℚ)))
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  genericIso :=
    asIso (Limits.pullback.snd (𝟙 (Spec (.of (⊥ : Subalgebra ℤ ℚ))))
      (Spec.map (CommRingCat.ofHom (algebraMap (⊥ : Subalgebra ℤ ℚ) ℚ))))
  genericIso_over := by
    rw [asIso_hom]
    have hself : Spec (.of ℚ) ↘ Spec (.of ℚ) = 𝟙 (Spec (.of ℚ)) := by
      change Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = _
      have : CommRingCat.ofHom (algebraMap ℚ ℚ) = 𝟙 (CommRingCat.of ℚ) := rfl
      rw [this, Spec.map_id]
    rw [hself, Category.comp_id]

/-- Unconditional base-case witness for `effective_testIdeal_multiplierIdeal_comparison` on
`X₀ = Spec (.of ℚ)` over `A = ⊥ ⊆ ℚ` at `I = ⊤`, `I_A = ⊤`, with `C = 0` and `a = 1`. -/
private theorem effective_comparison_base_witness :
    let A : Subalgebra ℤ ℚ := ⊥
    let X₀ : Scheme.{0} := Spec (.of ℚ)
    let M : X₀.ModelOver ℚ A := specRatModel
    ∃ (C : ℕ) (a : A), a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ α : ℝ, 0 ≤ α →
          M.genericReduction
              (X₀.multiplierIdeal ℚ ⊤ (α + (C : ℝ) / (Scheme.specResidueChar t : ℝ))) t ≤
            (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal ⊤ t) α ∧
          (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal ⊤ t) α ≤
            M.genericReduction (X₀.multiplierIdeal ℚ ⊤ α) t := by
  dsimp only
  let A : Subalgebra ℤ ℚ := ⊥
  let X₀ : Scheme.{0} := Spec (.of ℚ)
  let M : X₀.ModelOver ℚ A := specRatModel
  have hA_fg : A.FG := ⟨∅, by simp [A]⟩
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA_fg
  refine ⟨0, 1, one_ne_zero, fun t ht _ α _ ↦ ?_⟩
  have hp_ne : Scheme.specResidueChar t ≠ 0 :=
    (AlgebraicGeometry.prime_ringChar_residueField_of_isClosed ht).ne_zero
  have htest_top : (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal ⊤ t) α = ⊤ := by
    have hfib_top : M.fiberIdeal ⊤ t = ⊤ := Scheme.IdealSheafData.comap_top _
    rw [hfib_top, Scheme.testIdeal_def]
    have hfun : (fun U : (M.fiber t).affineOpens ↦
        ((⊤ : (M.fiber t).IdealSheafData).ideal U).testIdeal (Scheme.specResidueChar t) α) = ⊤ := by
      funext U
      rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.testIdeal_top hp_ne]
    rw [hfun]
    exact Scheme.IdealSheafData.ofIdeals_ideal ⊤
  rw [htest_top, X₀.multiplierIdeal_top ℚ, X₀.multiplierIdeal_top ℚ, M.genericReduction_top t]
  exact ⟨le_rfl, le_rfl⟩

/-- Hypothesis-sharpness counterexample for `effective_testIdeal_multiplierIdeal_comparison`:
dropping `hmod : M.IsIdealModel I I_A` makes the sandwich literally false on `X₀ = Spec (.of ℚ)`
over `A = ⊥` with `I = ⊤` and `I_A = ⊥`, since every closed fiber `X_t` is nonempty and satisfies
`𝒥(X₀, ⊤^{1 + C / p_t})_t = ⊤` while `τ(X_t, ⊥_t^1) = ⊥`. -/
private theorem effective_comparison_hmod_sharpness :
    let A : Subalgebra ℤ ℚ := ⊥
    let X₀ : Scheme.{0} := Spec (.of ℚ)
    let M : X₀.ModelOver ℚ A := specRatModel
    ¬ ∃ (C : ℕ) (a : A), a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ α : ℝ, 0 ≤ α →
          M.genericReduction
              (X₀.multiplierIdeal ℚ ⊤ (α + (C : ℝ) / (Scheme.specResidueChar t : ℝ))) t ≤
            (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal ⊥ t) α ∧
          (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal ⊥ t) α ≤
            M.genericReduction (X₀.multiplierIdeal ℚ ⊤ α) t := by
  dsimp only
  let A : Subalgebra ℤ ℚ := ⊥
  let X₀ : Scheme.{0} := Spec (.of ℚ)
  let M : X₀.ModelOver ℚ A := specRatModel
  rintro ⟨C, a, ha_ne, hbound⟩
  have hA_fg : A.FG := ⟨∅, by simp [A]⟩
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA_fg
  obtain ⟨n, hn⟩ := Algebra.mem_bot.mp a.2
  have hn_ne : n ≠ 0 := fun h0 ↦ ha_ne (Subtype.ext (by simp [← hn, h0]))
  obtain ⟨N, hN⟩ :=
    AlgebraicGeometry.exists_closedPoint_ringChar_eq_for_cofinite_primes A hA_fg
  obtain ⟨p, hNp, hp_prime⟩ := Nat.exists_infinite_primes (max N n.natAbs + 1)
  obtain ⟨t, ht, hchar⟩ := hN p hp_prime (by omega)
  have hta : t ∈ PrimeSpectrum.basicOpen a := by
    change a ∉ t.asIdeal
    intro ha_mem
    have ha_eq : a = (n : A) := Subtype.ext hn.symm
    have hq0 : ((n : ℤ) : A ⧸ t.asIdeal) = 0 := by
      rw [← map_intCast (Ideal.Quotient.mk t.asIdeal), ← ha_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha_mem
    have hcp : CharP (A ⧸ t.asIdeal) p := hchar ▸ ringChar.charP (A ⧸ t.asIdeal)
    have hdvd : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff (A ⧸ t.asIdeal) p n).mp hq0
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hn_ne) (Int.ofNat_dvd_left.mp hdvd))
      (by omega)
  have hle := (hbound t ht hta 1 zero_le_one).1
  rw [X₀.multiplierIdeal_top ℚ, M.genericReduction_top t] at hle
  have hp_ne : Scheme.specResidueChar t ≠ 0 :=
    (AlgebraicGeometry.prime_ringChar_residueField_of_isClosed ht).ne_zero
  have hfib_bot : M.fiberIdeal ⊥ t = ⊥ := Scheme.IdealSheafData.comap_bot _
  have htest_bot :
      (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal ⊥ t) 1 = ⊥ := by
    rw [hfib_bot, Scheme.testIdeal_def]
    have hfun : (fun U : (M.fiber t).affineOpens ↦
        ((⊥ : (M.fiber t).IdealSheafData).ideal U).testIdeal (Scheme.specResidueChar t) 1) =
        (⊥ : (M.fiber t).IdealSheafData).ideal := by
      funext U
      rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
        Ideal.testIdeal_bot_of_pos hp_ne zero_lt_one]
    rw [hfun, Scheme.IdealSheafData.ofIdeals_ideal]
  rw [htest_bot] at hle
  let s : Spec (.of ((Spec (.of A)).residueField t)) ⟶ M.fiber t :=
    Limits.pullback.lift ((Spec (.of A)).fromSpecResidueField t)
      (𝟙 (Spec (.of ((Spec (.of A)).residueField t)))) (by dsimp [M, specRatModel]; simp)
  let x : M.fiber t := s.base ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U, hU_aff, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hU :=
    congrArg (fun J : (M.fiber t).IdealSheafData ↦ J.ideal ⟨U, hU_aff⟩) (le_bot_iff.mp hle)
  rw [Scheme.IdealSheafData.ideal_top, Scheme.IdealSheafData.ideal_bot,
    Pi.top_apply, Pi.bot_apply] at hU
  have h10 : (1 : Γ(M.fiber t, U)) = 0 := (Ideal.eq_top_iff_one _).mp hU.symm
  have _ : Subsingleton Γ(M.fiber t, U) := subsingleton_of_zero_eq_one h10.symm
  have _ : Nonempty (PrimeSpectrum Γ(M.fiber t, U)) := ⟨hU_aff.isoSpec.hom.base ⟨x, hxU⟩⟩
  exact not_isEmpty_of_nonempty (PrimeSpectrum Γ(M.fiber t, U)) inferInstance

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

/-! ### 1. Boundary comparison theorems and Weak Ordinarity conjecture under standard axioms -/

namespace ModelOver

/-- **Open conjecture on Zariski-dense reduction of multiplier ideals to test ideals** (equivalent
to the Weak Ordinarity Conjecture by Mustață–Srinivas, *J. Amer. Math. Soc.* **24** (2011),
173–207, and Bhatt–Schwede–Takagi, *Adv. Stud. Pure Math.* **74** (2017), 41–78): for a model
`(M, I_A)` of `(X, I)` over a finitely generated `ℤ`-subalgebra `A ⊆ K`, there exists a Zariski
dense set `T` of closed points of `Spec (.of A)` at which `τ(I_t^α) = 𝒥(X, I^α)_t` holds
simultaneously for all `α ≥ 0`. -/
@[expose]
def WeakOrdinarityDenseTestConjecture (K : Type u) [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (M : X.ModelOver K A) (I : X.IdealSheafData)
    (I_A : M.model.IdealSheafData) : Prop :=
  ∃ T : Set (Spec (.of A)), Dense T ∧ (∀ t ∈ T, IsClosed ({t} : Set (Spec (.of A)))) ∧
    ∀ t ∈ T, ∀ α : ℝ, 0 ≤ α →
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α =
        M.genericReduction (X.multiplierIdeal K I α) t

/-- Definitional unfolding of `WeakOrdinarityDenseTestConjecture`. -/
theorem weakOrdinarityDenseTestConjecture_def (K : Type u) [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (M : X.ModelOver K A) (I : X.IdealSheafData)
    (I_A : M.model.IdealSheafData) :
    WeakOrdinarityDenseTestConjecture K M I I_A =
      (∃ T : Set (Spec (.of A)), Dense T ∧ (∀ t ∈ T, IsClosed ({t} : Set (Spec (.of A)))) ∧
        ∀ t ∈ T, ∀ α : ℝ, 0 ≤ α →
          (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α =
            M.genericReduction (X.multiplierIdeal K I α) t) :=
  rfl

/-- Equivalence characterization for `WeakOrdinarityDenseTestConjecture`. -/
theorem weakOrdinarityDenseTestConjecture_iff (K : Type u) [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (M : X.ModelOver K A) (I : X.IdealSheafData)
    (I_A : M.model.IdealSheafData) :
    WeakOrdinarityDenseTestConjecture K M I I_A ↔
      ∃ T : Set (Spec (.of A)), Dense T ∧ (∀ t ∈ T, IsClosed ({t} : Set (Spec (.of A)))) ∧
        ∀ t ∈ T, ∀ α : ℝ, 0 ≤ α →
          (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α =
            M.genericReduction (X.multiplierIdeal K I α) t :=
  Iff.rfl

/-- **Unconditional nonpositive-exponent test/multiplier comparison**: for any model `M` over a
finitely generated `ℤ`-subalgebra `A ⊆ K`, closed point `t` of `Spec (.of A)`, and `α ≤ 0`,
`τ(I_t^α) = 𝒥(X, I^α)_t = ⊤` under standard Lean axioms. -/
theorem testIdeal_eq_genericReduction_multiplierIdeal_of_nonpos (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (M : X.ModelOver K A) (I : X.IdealSheafData) (I_A : M.model.IdealSheafData)
    {t : Spec (.of A)} (ht : IsClosed ({t} : Set (Spec (.of A)))) {α : ℝ} (hα : α ≤ 0) :
    (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α =
      M.genericReduction (X.multiplierIdeal K I α) t := by
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have hp_ne : specResidueChar t ≠ 0 :=
    (AlgebraicGeometry.prime_ringChar_residueField_of_isClosed ht).ne_zero
  rw [(M.fiber t).testIdeal_of_nonpos hp_ne _ hα, X.multiplierIdeal_of_nonpos K I hα,
    M.genericReduction_top]

/-- **Unconditional unit-ideal test/multiplier comparison**: at `I = ⊤` and `I_A = ⊤`,
`τ(⊤_t^α) = 𝒥(X, ⊤^α)_t = ⊤` holds for every closed point `t` of `Spec (.of A)` and every
`α : ℝ` under standard Lean axioms. -/
theorem testIdeal_top_eq_genericReduction_multiplierIdeal_top (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (M : X.ModelOver K A) {t : Spec (.of A)} (ht : IsClosed ({t} : Set (Spec (.of A)))) (α : ℝ) :
    (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal ⊤ t) α =
      M.genericReduction (X.multiplierIdeal K ⊤ α) t := by
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have hp_ne : specResidueChar t ≠ 0 :=
    (AlgebraicGeometry.prime_ringChar_residueField_of_isClosed ht).ne_zero
  have hfib_top : M.fiberIdeal ⊤ t = ⊤ := IdealSheafData.comap_top _
  rw [hfib_top, X.multiplierIdeal_top K α, M.genericReduction_top, Scheme.testIdeal_def]
  have hfun : (fun U : (M.fiber t).affineOpens ↦
      ((⊤ : (M.fiber t).IdealSheafData).ideal U).testIdeal (specResidueChar t) α) = ⊤ := by
    funext U
    rw [IdealSheafData.ideal_top, Pi.top_apply, Ideal.testIdeal_top hp_ne]
  rw [hfun]
  exact IdealSheafData.ofIdeals_ideal ⊤

/-- **Cofinite-prime closed-fiber realization at exponent `0`**: over any finitely generated
`ℤ`-subalgebra `A ⊆ K` of a characteristic-zero field, for all sufficiently large primes `p` there
exists a closed point `t` of `Spec (.of A)` of residue characteristic `p` at which
`τ(I_t^0) = 𝒥(X, I^0)_t = ⊤`. -/
theorem exists_cofinite_primes_testIdeal_zero_eq (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (M : X.ModelOver K A) (I : X.IdealSheafData) (I_A : M.model.IdealSheafData) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      ∃ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) ∧ specResidueChar t = p ∧
        (M.fiber t).testIdeal p (M.fiberIdeal I_A t) 0 =
          M.genericReduction (X.multiplierIdeal K I 0) t := by
  obtain ⟨N, hN⟩ := AlgebraicGeometry.exists_closedPoint_ringChar_eq_for_cofinite_primes A hA
  refine ⟨N, fun p hp hNp ↦ ?_⟩
  obtain ⟨t, ht, hchar_quot⟩ := hN p hp hNp
  have hchar_res : specResidueChar t = p := by
    have _ : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
    have _ : t.asIdeal.IsPrime := t.isPrime
    let _ : Field (A ⧸ t.asIdeal) := Ideal.Quotient.field t.asIdeal
    let e := (Scheme.Spec.residueFieldIso (.of A) t).commRingCatIsoToRingEquiv
    let e₂ : A ⧸ t.asIdeal ≃+* t.asIdeal.ResidueField :=
      (IsLocalization.atUnits (A ⧸ t.asIdeal) (nonZeroDivisors (A ⧸ t.asIdeal))
        (fun y hy ↦ IsUnit.mk0 (y : A ⧸ t.asIdeal)
          (mem_nonZeroDivisors_iff_ne_zero.mp hy))).toRingEquiv
    have hcp : CharP (A ⧸ t.asIdeal) p := hchar_quot ▸ ringChar.charP (A ⧸ t.asIdeal)
    have hcp_res : CharP ((Spec (.of A)).residueField t) p :=
      (RingHom.charP_iff_charP (e₂.trans e.symm).toRingHom p).mp hcp
    exact CharP.eq ((Spec (.of A)).residueField t) (ringChar.charP _) hcp_res
  refine ⟨t, ht, hchar_res, ?_⟩
  rw [← hchar_res]
  exact testIdeal_eq_genericReduction_multiplierIdeal_of_nonpos K hA M I I_A ht le_rfl

end ModelOver

/-! ### 2. Lazarsfeld's discreteness, rationality, and general-product reduction theorems -/

section Lazarsfeld

open PaperLib.AlgebraicGeometry.ResolutionOfSingularities

/-- Candidate jumping-number representation deduced from Lazarsfeld's log-resolution formula:
every jumping number `c` has the form `(A i + k) / r i` for some `i : Fin m` and `k : ℕ`. -/
private lemma mem_jumpingNumbers_exists_candidate {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {I : X.IdealSheafData} {f : Y ⟶ X} {m : ℕ}
    {y : Fin m → CodimensionOnePoint Y} {r A : Fin m → ℕ}
    (hrA : ∀ i, 1 ≤ r i ∧ 1 ≤ A i)
    (hform : ∀ c : ℝ, 0 ≤ c →
      X.multiplierIdeal K I c =
        ⨅ i : Fin m,
          (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f)
    {c : ℝ} (hc : c ∈ X.jumpingNumbers K I) :
    ∃ (i : Fin m) (k : ℕ), c = ((A i + k : ℕ) : ℝ) / (r i : ℝ) := by
  obtain ⟨hc_pos, hjump⟩ := hc
  by_contra hnot
  push Not at hnot
  have hδ : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ c' : ℝ, c - δ < c' → c' ≤ c →
        (⌊c' * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat =
          (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat := by
    intro i
    have hr_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hrA i).1
    let v : ℝ := c * (r i : ℝ) + 1 - (A i : ℝ)
    by_cases hv : v < 1
    · refine ⟨c, hc_pos, fun c' _ hc'le ↦ ?_⟩
      have hv_fl : ⌊v⌋ ≤ 0 := by
        have hlt1 : ⌊v⌋ < (1 : ℤ) := Int.floor_lt.mpr (by push_cast; exact hv)
        omega
      have hc'_le_v : c' * (r i : ℝ) + 1 - (A i : ℝ) ≤ v := by
        have hmul : c' * (r i : ℝ) ≤ c * (r i : ℝ) :=
          mul_le_mul_of_nonneg_right hc'le hr_pos.le
        dsimp only [v]
        linarith
      have hc'_fl : ⌊c' * (r i : ℝ) + 1 - (A i : ℝ)⌋ ≤ 0 :=
        (Int.floor_mono hc'_le_v).trans hv_fl
      rw [Int.toNat_of_nonpos hc'_fl, Int.toNat_of_nonpos hv_fl]
    · push Not at hv
      have hv_ge_one : (1 : ℤ) ≤ ⌊v⌋ := Int.le_floor.mpr (by push_cast; exact hv)
      have hv_ne_fl : v ≠ (⌊v⌋ : ℝ) := fun heq ↦ by
        let n : ℕ := (⌊v⌋).toNat
        have hn_cast : (n : ℤ) = ⌊v⌋ := Int.toNat_of_nonneg (by omega)
        have hn_pos : 1 ≤ n := by omega
        let k : ℕ := n - 1
        have hnk : A i + k + 1 = A i + n := by omega
        have hcr : c * (r i : ℝ) = ((A i + k : ℕ) : ℝ) := by
          have hv_eq : c * (r i : ℝ) + 1 - (A i : ℝ) = (n : ℝ) := by
            have h1 : (⌊v⌋ : ℝ) = (n : ℝ) := by exact_mod_cast hn_cast.symm
            exact heq.trans h1
          have hnk_real : ((A i + k : ℕ) : ℝ) + 1 = (A i : ℝ) + (n : ℝ) := by
            exact_mod_cast hnk
          linarith
        exact hnot i k ((eq_div_iff hr_pos.ne').mpr hcr)
      have hfl_lt : (⌊v⌋ : ℝ) < v := lt_of_le_of_ne (Int.floor_le v) hv_ne_fl.symm
      refine ⟨(v - (⌊v⌋ : ℝ)) / (r i : ℝ), div_pos (by linarith) hr_pos, fun c' hc'gt hc'le ↦ ?_⟩
      have h1 : (c - c') * (r i : ℝ) < v - (⌊v⌋ : ℝ) :=
        (lt_div_iff₀ hr_pos).mp (by linarith)
      have hfl_le' : (⌊v⌋ : ℝ) ≤ c' * (r i : ℝ) + 1 - (A i : ℝ) := by
        dsimp only [v] at h1 ⊢
        linarith
      have hle_fl : ⌊v⌋ ≤ ⌊c' * (r i : ℝ) + 1 - (A i : ℝ)⌋ := Int.le_floor.mpr hfl_le'
      have hfl_le : ⌊c' * (r i : ℝ) + 1 - (A i : ℝ)⌋ ≤ ⌊v⌋ :=
        Int.floor_mono <| by
          have hmul : c' * (r i : ℝ) ≤ c * (r i : ℝ) :=
            mul_le_mul_of_nonneg_right hc'le hr_pos.le
          dsimp only [v]
          linarith
      rw [le_antisymm hfl_le hle_fl]
  choose δ hδ_pos hδ_eq using hδ
  let S : Finset ℝ := insert c (Finset.univ.image δ)
  let d : ℝ := S.min' (Finset.insert_nonempty c _)
  have hd_pos : 0 < d := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact hc_pos
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx_img
      exact hδ_pos i
  have hd_le_c : d ≤ c := Finset.min'_le S c (Finset.mem_insert_self c _)
  let c' : ℝ := c - d / 2
  have hc'0 : 0 ≤ c' := by dsimp only [c']; linarith
  have hc'lt : c' < c := by dsimp only [c']; linarith
  refine hjump c' hc'0 hc'lt ?_
  rw [hform c' hc'0, hform c hc_pos.le]
  refine iInf_congr fun i ↦ ?_
  have hd_le_i : d ≤ δ i :=
    Finset.min'_le S (δ i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ i)))
  rw [hδ_eq i c' (by dsimp only [c']; linarith) hc'lt.le]

/-- **Rationality of multiplier-ideal jumping numbers**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin (2004), Lemma 9.3.21 & Proposition 9.3.24):
on a smooth variety `X` over a characteristic-zero field `K`, every jumping number of an ideal
sheaf `I : X.IdealSheafData` is a strictly positive rational number. -/
@[megatheorem_corollary]
theorem lazarsfeld_jumpingNumbers_rat (K : Type u) [Field K] [CharZero K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (I : X.IdealSheafData)
    {c : ℝ} (hc : c ∈ X.jumpingNumbers K I) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c := by
  by_cases hI_bot : I = ⊥
  · exfalso
    rw [hI_bot, jumpingNumbers_bot_eq_empty] at hc
    exact hc
  · obtain ⟨Y, f, m, y, r, A, -, hrA, hform⟩ :=
      lazarsfeld_multiplierIdeal_logResolution_formula K X hI_bot
    obtain ⟨i, k, rfl⟩ := mem_jumpingNumbers_exists_candidate hrA hform hc
    refine ⟨((A i + k : ℕ) : ℚ) / (r i : ℚ), ?_, by push_cast; rfl⟩
    have hnum : (0 : ℚ) < ((A i + k : ℕ) : ℚ) := by
      have : 0 < A i + k := by have := (hrA i).2; omega
      exact_mod_cast this
    have hden : (0 : ℚ) < (r i : ℚ) := by exact_mod_cast (hrA i).1
    exact div_pos hnum hden

/-- **Bounded-interval finiteness (discreteness) of multiplier-ideal jumping numbers**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Springer-Verlag, Berlin (2004),
Lemma 9.3.21 & Proposition 9.3.24): on a smooth variety `X` over a characteristic-zero field `K`,
`X.jumpingNumbers K I` has finite intersection with every bounded interval `(-∞, B]`. -/
@[megatheorem_corollary]
theorem lazarsfeld_jumpingNumbers_locallyFinite (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (I : X.IdealSheafData)
    (B : ℝ) :
    (X.jumpingNumbers K I ∩ Set.Iic B).Finite := by
  by_cases hI_bot : I = ⊥
  · rw [hI_bot, jumpingNumbers_bot_eq_empty, Set.empty_inter]
    exact Set.finite_empty
  · obtain ⟨Y, f, m, y, r, A, -, hrA, hform⟩ :=
      lazarsfeld_multiplierIdeal_logResolution_formula K X hI_bot
    let R : ℕ := Finset.univ.sup r
    let M : ℕ := (⌊max B 0 * (R : ℝ)⌋).toNat
    let g : Fin m × Fin (M + 1) → ℝ := fun p ↦ ((A p.1 + p.2.1 : ℕ) : ℝ) / (r p.1 : ℝ)
    refine (Set.finite_range g).subset fun c ⟨hc_mem, hc_le⟩ ↦ ?_
    obtain ⟨i, k, rfl⟩ := mem_jumpingNumbers_exists_candidate hrA hform hc_mem
    have hri_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hrA i).1
    have hri_le_R : r i ≤ R := Finset.le_sup (f := r) (Finset.mem_univ i)
    have hk_le_M : k ≤ M := by
      have hAk_le : ((A i + k : ℕ) : ℝ) ≤ B * (r i : ℝ) := (div_le_iff₀ hri_pos).mp hc_le
      have hk_le_real : (k : ℝ) ≤ max B 0 * (R : ℝ) := by
        have h1 : (k : ℝ) ≤ ((A i + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k (A i)
        have h2 : B * (r i : ℝ) ≤ max B 0 * (r i : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left B 0) hri_pos.le
        have h3 : max B 0 * (r i : ℝ) ≤ max B 0 * (R : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hri_le_R) (le_max_right B 0)
        linarith
      have hk_int : (k : ℤ) ≤ ⌊max B 0 * (R : ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast hk_le_real)
      have hto := Int.toNat_le_toNat hk_int
      simpa using hto
    exact ⟨⟨i, ⟨k, Nat.lt_succ_of_le hk_le_M⟩⟩, rfl⟩

/-- **Positivity, attainment, and sub-threshold triviality of the log canonical threshold**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Springer-Verlag, Berlin (2004),
Lemma 9.3.21 & Definition 9.3.60): on a smooth variety `X` over a characteristic-zero field `K`,
for any nonzero proper ideal sheaf `I : X.IdealSheafData` (`I ≠ ⊥`, `I ≠ ⊤`), the log canonical
threshold `c = X.logCanonicalThreshold K I` satisfies `0 < c`, `c ∈ X.jumpingNumbers K I`,
`X.multiplierIdeal K I c ≠ ⊤`, and `X.multiplierIdeal K I c' = ⊤` for all `0 ≤ c' < c`. -/
@[megatheorem_corollary]
theorem lazarsfeld_logCanonicalThreshold_spec (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] {I : X.IdealSheafData}
    (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤) :
    0 < X.logCanonicalThreshold K I ∧
      X.logCanonicalThreshold K I ∈ X.jumpingNumbers K I ∧
      X.multiplierIdeal K I (X.logCanonicalThreshold K I) ≠ ⊤ ∧
      ∀ c' : ℝ, 0 ≤ c' → c' < X.logCanonicalThreshold K I → X.multiplierIdeal K I c' = ⊤ := by
  obtain ⟨Y, f, m, y, r, A, hm_pos_imp, hrA, hform⟩ :=
    lazarsfeld_multiplierIdeal_logResolution_formula K X hI_bot
  have hm_pos : 0 < m := hm_pos_imp hI_top
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
  obtain ⟨i₀, -, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin m ↦ (A i : ℝ) / (r i : ℝ)) hne
  let c₀ : ℝ := (A i₀ : ℝ) / (r i₀ : ℝ)
  have hAi₀ : (0 : ℝ) < (A i₀ : ℝ) := by exact_mod_cast (hrA i₀).2
  have hri₀ : (0 : ℝ) < (r i₀ : ℝ) := by exact_mod_cast (hrA i₀).1
  have hc₀_pos : 0 < c₀ := div_pos hAi₀ hri₀
  have hsub : ∀ c' : ℝ, 0 ≤ c' → c' < c₀ → X.multiplierIdeal K I c' = ⊤ := fun c' hc'0 hc'lt ↦ by
    rw [hform c' hc'0, eq_top_iff]
    refine le_iInf fun i ↦ ?_
    have hri : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hrA i).1
    have hle_i : c₀ ≤ (A i : ℝ) / (r i : ℝ) := hi₀_min i (Finset.mem_univ i)
    have hlt_mul : c' * (r i : ℝ) < (A i : ℝ) := (lt_div_iff₀ hri).mp (hc'lt.trans_le hle_i)
    have hfl : ⌊c' * (r i : ℝ) + 1 - (A i : ℝ)⌋ ≤ 0 := by
      have hlt1 : ⌊c' * (r i : ℝ) + 1 - (A i : ℝ)⌋ < (1 : ℤ) :=
        Int.floor_lt.mpr (by push_cast; linarith)
      omega
    rw [Int.toNat_of_nonpos hfl, pow_zero, IdealSheafData.one_eq_top, IdealSheafData.map_top]
  have hc₀_ne_top : X.multiplierIdeal K I c₀ ≠ ⊤ := fun htop ↦ by
    have hle : (⊤ : X.IdealSheafData) ≤
        (Y.primeDivisorIdeal (y i₀) ^ (⌊c₀ * (r i₀ : ℝ) + 1 - (A i₀ : ℝ)⌋).toNat).map f := by
      rw [← htop, hform c₀ hc₀_pos.le]
      exact iInf_le _ i₀
    have hval : c₀ * (r i₀ : ℝ) + 1 - (A i₀ : ℝ) = 1 := by
      dsimp only [c₀]
      rw [div_mul_cancel₀ _ hri₀.ne']
      ring
    rw [hval, Int.floor_one, Int.toNat_one, pow_one,
      IdealSheafData.le_map_iff_comap_le, IdealSheafData.comap_top] at hle
    exact Y.primeDivisorIdeal_ne_top (y i₀) (top_le_iff.mp hle)
  have hc₀_mem : c₀ ∈ X.jumpingNumbers K I :=
    ⟨hc₀_pos, fun c' hc'0 hc'lt heq ↦ hc₀_ne_top (heq.symm.trans (hsub c' hc'0 hc'lt))⟩
  have hc₀_lb : ∀ c ∈ X.jumpingNumbers K I, c₀ ≤ c := fun c hc ↦ by
    by_contra hlt
    have hc_lt : c < c₀ := not_le.mp hlt
    exact hc.2 0 le_rfl hc.1 ((X.multiplierIdeal_zero K I).trans (hsub c hc.1.le hc_lt).symm)
  have hlct_eq : X.logCanonicalThreshold K I = c₀ :=
    le_antisymm (csInf_le ⟨c₀, hc₀_lb⟩ hc₀_mem) (le_csInf ⟨c₀, hc₀_mem⟩ hc₀_lb)
  rw [hlct_eq]
  exact ⟨hc₀_pos, hc₀_mem, hc₀_ne_top, hsub⟩

end Lazarsfeld

/-- **General-product principal reduction for multiplier ideals on affine smooth varieties**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Springer-Verlag, Berlin (2004),
Proposition 9.2.28): on an affine smooth variety `X` over a characteristic-zero field `K`, for any
nonzero proper ideal `J : Ideal Γ(X, ⊤)`, any `lam > 0`, and any integer `d : ℕ` with `lam < d`,
there exists a nonzero non-unit `h ∈ J ^ d` such that
`𝒥(X, (J · 𝒪_X)^α) = 𝒥(X, ((h) · 𝒪_X)^{α / d})` for all `0 ≤ α ≤ lam`. -/
@[megatheorem_corollary]
theorem lazarsfeld_multiplierIdeal_general_product (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [IsAffine X] [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [X.IsSmoothVarietyOver K]
    {J : Ideal Γ(X, ⊤)} (hJ_bot : J ≠ ⊥) (hJ_top : J ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) {d : ℕ}
    (hd : lam < (d : ℝ)) :
    ∃ h : Γ(X, ⊤), h ≠ 0 ∧ ¬ IsUnit h ∧ h ∈ J ^ d ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ lam →
        X.multiplierIdeal K (IdealSheafData.ofIdealTop J) α =
          X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {h})) (α / (d : ℝ)) :=
  PaperLib.AlgebraicGeometry.ResolutionOfSingularities.multiplierIdeal_general_product
    K X hJ_bot hJ_top hlam hd

/-! ### 3. Kollár's theorem (`-lct(f)` is the largest root of `b_f`) and explicit LCTs -/

/-- **Kollár's theorem identifying `-lct(f)` with the largest root of the Bernstein–Sato
polynomial** (J. Kollár, *Singularities of pairs*, Proc. Sympos. Pure Math., vol. 62, Part 1,
Amer. Math. Soc., Providence, RI (1997), pp. 221–287, Theorem 10.6; R. Lazarsfeld, *Positivity in
Algebraic Geometry. II*, Springer-Verlag, Berlin (2004), Example 9.2.15): on a smooth variety `X`
over a characteristic-zero field `K`, for any nonzero non-unit `f : Γ(X, ⊤)`, the log canonical
threshold of `(f)` is a positive rational number `q` such that `-q` is a root of
`X.bernsteinSatoPolynomial K f` and `q ≤ β` whenever `-β` (`β : ℚ`) is a root of
`X.bernsteinSatoPolynomial K f`.

Justification: Requires > 5,000 LOC of absent `D`-module and mixed-Hodge-module machinery
(Kashiwara `V`-filtrations, Lichtin–Kollár embedded resolution bounds, and Skoda–Briançon). -/
megatheorem kollar_neg_lct_largest_bernsteinSato_root (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] {f : Γ(X, ⊤)}
    (hf0 : f ≠ 0) (hnu : ¬ IsUnit f) :
    ∃ q : ℚ, 0 < q ∧
      (q : ℝ) = X.logCanonicalThreshold K (IdealSheafData.ofIdealTop (Ideal.span {f})) ∧
      (X.bernsteinSatoPolynomial K f).eval (-(q : K)) = 0 ∧
      ∀ β : ℚ, (X.bernsteinSatoPolynomial K f).eval (-(β : K)) = 0 → q ≤ β

private lemma mvPoly_section_ne_zero_and_not_isUnit (K : Type u) [Field K]
    {P : MvPolynomial (Fin 2) K} (hev1 : MvPolynomial.eval ![1, 0] P ≠ 0)
    (hev0 : MvPolynomial.eval 0 P = 0) :
    let f : Γ(Spec (.of (MvPolynomial (Fin 2) K)), ⊤) :=
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).inv P
    f ≠ 0 ∧ ¬ IsUnit f := by
  intro f
  have hP0 : P ≠ 0 := fun h ↦ hev1 (by simp [h])
  have hPnu : ¬ IsUnit P := fun hu ↦
    not_isUnit_zero (hev0 ▸ hu.map (MvPolynomial.eval (0 : Fin 2 → K)))
  let eqv := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).symm.commRingCatIsoToRingEquiv
  refine ⟨fun hf0 ↦ hP0 (eqv.injective (hf0.trans (map_zero eqv).symm)),
    fun hfu ↦ hPnu ?_⟩
  have hinv := hfu.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).hom.hom
  change IsUnit (((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).inv ≫
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).hom) P) at hinv
  rwa [Iso.inv_hom_id] at hinv

/-- **Exact log canonical threshold `5 / 6` of the cusp `x^2 + y^3` on `𝔸²_K`**, deduced from
`kollar_neg_lct_largest_bernsteinSato_root` and Yano's formula `bernsteinSatoPolynomial_cusp`. -/
@[megatheorem_corollary]
theorem logCanonicalThreshold_cusp (K : Type u) [Field K] [CharZero K] :
    let P : MvPolynomial (Fin 2) K := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3
    let f := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).inv P
    (Spec (.of (MvPolynomial (Fin 2) K))).logCanonicalThreshold K
      (IdealSheafData.ofIdealTop (Ideal.span {f})) = 5 / 6 := by
  intro P f
  have ⟨hf0, hnu⟩ := mvPoly_section_ne_zero_and_not_isUnit K (P := P)
    (by simp [P]) (by simp [P])
  obtain ⟨q, -, hq_lct, hq_root, hq_min⟩ :=
    kollar_neg_lct_largest_bernsteinSato_root K (Spec (.of (MvPolynomial (Fin 2) K))) hf0 hnu
  have hbs : (Spec (.of (MvPolynomial (Fin 2) K))).bernsteinSatoPolynomial K f =
      (Polynomial.X + Polynomial.C (5 / 6 : K)) * (Polynomial.X + 1) *
        (Polynomial.X + Polynomial.C (7 / 6 : K)) :=
    (bernsteinSatoPolynomial_spec K (MvPolynomial (Fin 2) K) P).trans
      (PaperLib.DifferentialOperator.bernsteinSatoPolynomial_cusp K)
  have hle : q ≤ 5 / 6 := by
    apply hq_min (5 / 6)
    rw [hbs]
    push_cast
    simp
  have hge : 5 / 6 ≤ q := by
    rw [hbs, Polynomial.eval_mul, Polynomial.eval_mul] at hq_root
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one] at hq_root
    rcases mul_eq_zero.mp hq_root with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hEq : (q : K) = ((5 / 6 : ℚ) : K) := by push_cast; linear_combination -h1
        exact (Rat.cast_injective hEq).ge
      · have hEq : (q : K) = ((1 : ℚ) : K) := by push_cast; linear_combination -h2
        have hq1 : q = 1 := Rat.cast_injective hEq
        linarith
    · have hEq : (q : K) = ((7 / 6 : ℚ) : K) := by push_cast; linear_combination -h3
      have hq7 : q = 7 / 6 := Rat.cast_injective hEq
      linarith
  have hq_eq : q = 5 / 6 := le_antisymm hle hge
  rw [← hq_lct, hq_eq]
  norm_num

/-- **Exact log canonical threshold `9 / 20` of `x^5 + y^4` on `𝔸²_K`**, deduced from
`kollar_neg_lct_largest_bernsteinSato_root` and Yano's Brieskorn formula. -/
@[megatheorem_corollary]
theorem logCanonicalThreshold_five_four (K : Type u) [Field K] [CharZero K] :
    let P : MvPolynomial (Fin 2) K := MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 4
    let f := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).inv P
    (Spec (.of (MvPolynomial (Fin 2) K))).logCanonicalThreshold K
      (IdealSheafData.ofIdealTop (Ideal.span {f})) = 9 / 20 := by
  intro P f
  have ⟨hf0, hnu⟩ := mvPoly_section_ne_zero_and_not_isUnit K (P := P)
    (by simp [P]) (by simp [P])
  obtain ⟨q, -, hq_lct, hq_root, hq_min⟩ :=
    kollar_neg_lct_largest_bernsteinSato_root K (Spec (.of (MvPolynomial (Fin 2) K))) hf0 hnu
  have hbs := (bernsteinSatoPolynomial_spec K (MvPolynomial (Fin 2) K) P).trans
    (PaperLib.DifferentialOperator.yano_bernsteinSatoPolynomial_brieskorn_two K (by omega : 1 ≤ 5)
      (by omega : 1 ≤ 4) (by decide : Nat.Coprime 5 4))
  have hle : q ≤ 9 / 20 := by
    apply hq_min (9 / 20)
    rw [hbs, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (i := ((1 : ℕ), (1 : ℕ))) (by decide) ?_)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    norm_num
  have hge : 9 / 20 ≤ q := by
    rw [hbs, Polynomial.eval_mul, Polynomial.eval_prod] at hq_root
    rcases mul_eq_zero.mp hq_root with h1 | hprod
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h1
      have hEq : (q : K) = ((1 : ℚ) : K) := by push_cast; linear_combination -h1
      have hq1 : q = 1 := Rat.cast_injective hEq
      linarith
    · obtain ⟨p, hp_mem, hp0⟩ := Finset.prod_eq_zero_iff.mp hprod
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hp0
      have hEq : (q : K) = (((p.1 : ℚ) / 5 + (p.2 : ℚ) / 4 : ℚ) : K) := by
        push_cast
        linear_combination -hp0
      have hqp : q = (p.1 : ℚ) / 5 + (p.2 : ℚ) / 4 := Rat.cast_injective hEq
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
      have h1 : (1 : ℚ) ≤ (p.1 : ℚ) := by exact_mod_cast (Finset.mem_Ico.mp hp1).1
      have h2 : (1 : ℚ) ≤ (p.2 : ℚ) := by exact_mod_cast (Finset.mem_Ico.mp hp2).1
      linarith
  have hq_eq : q = 9 / 20 := le_antisymm hle hge
  rw [← hq_lct, hq_eq]
  norm_num

/-- **Exact log canonical threshold `9 / 20` of `x^5 + x^3 y^2 + y^4` on `𝔸²_K`**, deduced from
`kollar_neg_lct_largest_bernsteinSato_root` and Yano's deformed formula. -/
@[megatheorem_corollary]
theorem logCanonicalThreshold_deformed_four_five (K : Type u) [Field K] [CharZero K] :
    let P : MvPolynomial (Fin 2) K :=
      MvPolynomial.X 0 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 4
    let f := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).inv P
    (Spec (.of (MvPolynomial (Fin 2) K))).logCanonicalThreshold K
      (IdealSheafData.ofIdealTop (Ideal.span {f})) = 9 / 20 := by
  intro P f
  have ⟨hf0, hnu⟩ := mvPoly_section_ne_zero_and_not_isUnit K (P := P)
    (by simp [P]) (by simp [P])
  obtain ⟨q, -, hq_lct, hq_root, hq_min⟩ :=
    kollar_neg_lct_largest_bernsteinSato_root K (Spec (.of (MvPolynomial (Fin 2) K))) hf0 hnu
  have hbs := (bernsteinSatoPolynomial_spec K (MvPolynomial (Fin 2) K) P).trans
    (PaperLib.DifferentialOperator.yano_bernsteinSatoPolynomial_deformed_four_five K)
  have hle : q ≤ 9 / 20 := by
    apply hq_min (9 / 20)
    rw [hbs, PaperLib.DifferentialOperator.yanoDeformedExponents_def]
    simp only [List.map, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    exact mul_eq_zero_of_left (by push_cast; ring) _
  have hge : 9 / 20 ≤ q := by
    rw [hbs, Polynomial.eval_list_prod, List.prod_eq_zero_iff] at hq_root
    obtain ⟨_, hmem, h0⟩ := List.mem_map.mp hq_root
    obtain ⟨β, hβ_mem, rfl⟩ := List.mem_map.mp hmem
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
    have hEq : (q : K) = (β : K) := by linear_combination -h0
    have hqβ : q = β := Rat.cast_injective hEq
    rw [hqβ]
    rw [PaperLib.DifferentialOperator.yanoDeformedExponents_def] at hβ_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ_mem
    rcases hβ_mem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hq_eq : q = 9 / 20 := le_antisymm hle hge
  rw [← hq_lct, hq_eq]
  norm_num

/-! ### 4. Hara–Yoshida comparison theorems and Mustață–Zhang interval bound -/

namespace ModelOver

/-- **Hara–Yoshida generic $F$-finite regularity of closed fibers**
(N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
Math. Soc. **355** (2003), no. 8, 3143–3174, §6.1 & Theorem 6.8): for an integral model `M` of a
smooth variety `X` over a field `K` (`hA : A.FG`), after localizing `A` at a nonzero element
`a : A`, every closed fiber `X_t` (`t ∈ basicOpen a`) is $F$-finite and regular of prime
characteristic `specResidueChar t`. -/
theorem hara_yoshida_fiber_regular (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        (M.fiber t).IsFFiniteRegularOfChar (specResidueChar t) :=
  PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_isFFiniteRegular_fiber
    K hA M

/-- **Hara–Yoshida generic faithfulness of reduced nonzero ideal sheaves on closed fibers**
(N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
Math. Soc. **355** (2003), no. 8, 3143–3174, §6.1 & Theorem 6.8): for a model `(M, I_A)` of a
nonzero ideal sheaf `I` on an integral scheme `X` over `K` (`hA : A.FG`), after localizing `A` at
a nonzero `a : A`, every closed fiber `X_t` (`t ∈ basicOpen a`) has chartwise zero-annihilator
fiber ideal `I_t`. -/
theorem hara_yoshida_fiber_annihilator_bot (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ U : (M.fiber t).affineOpens,
          (((M.fiberIdeal I_A t).ideal U : Submodule Γ(M.fiber t, U.1) Γ(M.fiber t, U.1)
            ).annihilator = ⊥) :=
  PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_fiberIdeal_annihilator_bot
    K hA M hI_bot hmod

/-- **Hara–Yoshida generic properness of reduced proper ideals and LCT multiplier ideals**
(N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
Math. Soc. **355** (2003), no. 8, 3143–3174, Theorem 6.8): for a model `(M, I_A)` of a nonzero
proper ideal sheaf `I` (`I ≠ ⊥`, `I ≠ ⊤`) on a smooth variety `X` over `K` (`hA : A.FG`), after
localizing `A` at a nonzero `a : A`, on every closed fiber `X_t` (`t ∈ basicOpen a`) both `I_t` and
the reduced multiplier ideal `𝒥(X, I^{lct(I)})_t` remain proper (`≠ ⊤`). -/
@[megatheorem_corollary]
theorem hara_yoshida_fiber_nontrivial_at_lct (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [X.IsSmoothVarietyOver K] (M : X.ModelOver K A)
    {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤) {I_A : M.model.IdealSheafData}
    (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        (M.fiberIdeal I_A t ≠ ⊤ ∧
          M.genericReduction (X.multiplierIdeal K I (X.logCanonicalThreshold K I)) t ≠ ⊤) := by
  obtain ⟨-, -, hlct_ne_top, -⟩ := lazarsfeld_logCanonicalThreshold_spec K X hI_bot hI_top
  obtain ⟨a₁, ha₁_ne, ha₁⟩ :=
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_genericReduction_ne_top
      K hA M hI_top
  obtain ⟨a₂, ha₂_ne, ha₂⟩ :=
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_genericReduction_ne_top
      K hA M hlct_ne_top
  refine ⟨a₁ * a₂, mul_ne_zero ha₁_ne ha₂_ne, fun t ht hta ↦ ?_⟩
  rw [PrimeSpectrum.basicOpen_mul] at hta
  refine ⟨fun htop ↦ ha₁ t ht hta.1 ?_, ha₂ t ht hta.2⟩
  exact top_le_iff.mp (htop ▸ M.fiberIdeal_le_genericReduction hmod t)

/-- **Hara–Yoshida universal test-ideal containment in reduced multiplier ideals**
(N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
Math. Soc. **355** (2003), no. 8, 3143–3174, Theorem 6.8(1)): for a model `(M, I_A)` of a nonzero
ideal sheaf `I` on a smooth variety `X` over `K` (`hA : A.FG`), after localizing `A` at a nonzero
`a : A`, every closed fiber `X_t` (`t ∈ basicOpen a`) satisfies `τ(I_t^α) ≤ 𝒥(X, I^α)_t` for all
`α ≥ 0`. Deduced from `effective_testIdeal_multiplierIdeal_comparison`. -/
@[megatheorem_corollary]
theorem hara_yoshida_fiber_testIdeal_le (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [X.IsSmoothVarietyOver K] (M : X.ModelOver K A)
    {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) {I_A : M.model.IdealSheafData}
    (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ α : ℝ, 0 ≤ α →
          (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α ≤
            M.genericReduction (X.multiplierIdeal K I α) t := by
  open PaperLib.AlgebraicGeometry.ResolutionOfSingularities in
  obtain ⟨_, a, ha_ne, hbound⟩ :=
    effective_testIdeal_multiplierIdeal_comparison K hA M hI_bot hmod
  exact ⟨a, ha_ne, fun t ht hta α hα ↦ (hbound t ht hta α hα).2⟩

/-- **Combined Hara–Yoshida universal containment package on a single open locus `basicOpen a`**:
combines `hara_yoshida_fiber_regular`, `hara_yoshida_fiber_annihilator_bot`,
`hara_yoshida_fiber_nontrivial_at_lct`, and `hara_yoshida_fiber_testIdeal_le`. -/
@[megatheorem_corollary]
theorem hara_yoshida_testIdeal_le_multiplierIdeal (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        (M.fiber t).IsFFiniteRegularOfChar (specResidueChar t) ∧
        (∀ U : (M.fiber t).affineOpens,
          (((M.fiberIdeal I_A t).ideal U : Submodule Γ(M.fiber t, U.1) Γ(M.fiber t, U.1)
            ).annihilator = ⊥)) ∧
        (I ≠ ⊤ → M.fiberIdeal I_A t ≠ ⊤ ∧
          M.genericReduction (X.multiplierIdeal K I (X.logCanonicalThreshold K I)) t ≠ ⊤) ∧
        ∀ α : ℝ, 0 ≤ α →
          (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α ≤
            M.genericReduction (X.multiplierIdeal K I α) t := by
  obtain ⟨a₁, ha₁_ne, ha₁⟩ := hara_yoshida_fiber_regular K hA M
  obtain ⟨a₂, ha₂_ne, ha₂⟩ := hara_yoshida_fiber_annihilator_bot K hA M hI_bot hmod
  obtain ⟨a₄, ha₄_ne, ha₄⟩ := hara_yoshida_fiber_testIdeal_le K hA M hI_bot hmod
  by_cases hI_top : I = ⊤
  · refine ⟨a₁ * a₂ * a₄, mul_ne_zero (mul_ne_zero ha₁_ne ha₂_ne) ha₄_ne, fun t ht hta ↦ ?_⟩
    rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul] at hta
    exact ⟨ha₁ t ht hta.1.1, ha₂ t ht hta.1.2, fun hne ↦ absurd hI_top hne, ha₄ t ht hta.2⟩
  · obtain ⟨a₃, ha₃_ne, ha₃⟩ := hara_yoshida_fiber_nontrivial_at_lct K hA M hI_bot hI_top hmod
    refine ⟨a₁ * a₂ * a₃ * a₄,
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁_ne ha₂_ne) ha₃_ne) ha₄_ne, fun t ht hta ↦ ?_⟩
    rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul,
      PrimeSpectrum.basicOpen_mul] at hta
    exact ⟨ha₁ t ht hta.1.1.1, ha₂ t ht hta.1.1.2, fun _ ↦ ha₃ t ht hta.1.2, ha₄ t ht hta.2⟩

/-- Right-continuity of `X.multiplierIdeal K I` at every `α ≥ 0`, deduced from
`lazarsfeld_multiplierIdeal_logResolution_formula`. -/
@[megatheorem_corollary]
private lemma multiplierIdeal_rightContinuous (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) {α : ℝ} (hα : 0 ≤ α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      X.multiplierIdeal K I (α + δ) = X.multiplierIdeal K I α := by
  open PaperLib.AlgebraicGeometry.ResolutionOfSingularities in
  obtain ⟨Y, f, m, y, r, A, -, hrA, hform⟩ :=
    lazarsfeld_multiplierIdeal_logResolution_formula K X hI_bot
  by_cases hm : m = 0
  · refine ⟨1, zero_lt_one, fun δ hδ _ ↦ ?_⟩
    subst hm
    rw [hform (α + δ) (by linarith), hform α hα, iInf_of_empty, iInf_of_empty]
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let gap : Fin m → ℝ := fun i ↦
      (((⌊α * (r i : ℝ) + 1 - (A i : ℝ)⌋ : ℤ) : ℝ) + 1 -
        (α * (r i : ℝ) + 1 - (A i : ℝ))) / (r i : ℝ)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ gap hne
    have hgap_pos : ∀ i : Fin m, 0 < gap i := fun i ↦
      div_pos (by linarith [Int.lt_floor_add_one (α * (r i : ℝ) + 1 - (A i : ℝ))])
        (by exact_mod_cast (hrA i).1)
    refine ⟨gap i₀, hgap_pos i₀, fun δ hδ hδε ↦ ?_⟩
    rw [hform (α + δ) (by linarith), hform α hα]
    congr 1; funext i
    have hri : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hrA i).1
    have hδ_lt : δ < gap i := lt_of_lt_of_le hδε (hi₀ i (Finset.mem_univ i))
    have hmul : δ * (r i : ℝ) <
        ((⌊α * (r i : ℝ) + 1 - (A i : ℝ)⌋ : ℤ) : ℝ) + 1 - (α * (r i : ℝ) + 1 - (A i : ℝ)) :=
      (lt_div_iff₀ hri).mp hδ_lt
    have hfl_eq :
        ⌊(α + δ) * (r i : ℝ) + 1 - (A i : ℝ)⌋ = ⌊α * (r i : ℝ) + 1 - (A i : ℝ)⌋ := by
      refine le_antisymm ?_ (Int.floor_mono (by nlinarith))
      have hlt : ⌊(α + δ) * (r i : ℝ) + 1 - (A i : ℝ)⌋ <
          ⌊α * (r i : ℝ) + 1 - (A i : ℝ)⌋ + 1 :=
        Int.floor_lt.mpr (by push_cast; linarith)
      omega
    rw [hfl_eq]

/-- **Hara–Yoshida asymptotic equality of test ideals and reduced multiplier ideals in large
characteristic** (N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier
ideals*, Trans. Amer. Math. Soc. **355** (2003), no. 8, 3143–3174, Theorem 6.8(2)): for a model
`(M, I_A)` of a nonzero ideal sheaf `I` on a smooth variety `X` over `K` (`hA : A.FG`), there exists
a nonzero `a : A` such that for every `α ≥ 0`, `τ(I_t^α) = 𝒥(X, I^α)_t` holds at all closed points
`t ∈ basicOpen a` of sufficiently large residue characteristic `p_t > N`. Deduced from
`effective_testIdeal_multiplierIdeal_comparison` and
`lazarsfeld_multiplierIdeal_logResolution_formula`. -/
@[megatheorem_corollary]
theorem hara_yoshida_fiber_testIdeal_eq_large_char (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ α : ℝ, 0 ≤ α →
      ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
        t ∈ PrimeSpectrum.basicOpen a → N < specResidueChar t →
          (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α =
            M.genericReduction (X.multiplierIdeal K I α) t := by
  open PaperLib.AlgebraicGeometry.ResolutionOfSingularities in
  obtain ⟨C, a, ha_ne, hbound⟩ :=
    effective_testIdeal_multiplierIdeal_comparison K hA M hI_bot hmod
  refine ⟨a, ha_ne, fun α hα ↦ ?_⟩
  obtain ⟨ε, hε_pos, hrc⟩ := multiplierIdeal_rightContinuous K X hI_bot hα
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / ε)
  refine ⟨N, fun t ht hta hNt ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound t ht hta α hα
  have hp_pos : (0 : ℝ) < (specResidueChar t : ℝ) := by
    have : (0 : ℕ) < specResidueChar t := Nat.zero_lt_of_lt hNt
    exact_mod_cast this
  have hdiv_lt : (C : ℝ) / (specResidueChar t : ℝ) < ε := by
    have hN_lt : (C : ℝ) / ε < (specResidueChar t : ℝ) :=
      hN.trans (by exact_mod_cast hNt)
    exact (div_lt_iff₀ hp_pos).mpr (by rwa [div_lt_iff₀ hε_pos, mul_comm] at hN_lt)
  have hdiv_nonneg : 0 ≤ (C : ℝ) / (specResidueChar t : ℝ) :=
    div_nonneg (Nat.cast_nonneg C) hp_pos.le
  rw [hrc _ hdiv_nonneg hdiv_lt] at hlo
  exact le_antisymm hhi hlo

/-- **Separation of distinct multiplier ideals on closed fibers of large characteristic**
(N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans. Amer.
Math. Soc. **355** (2003), no. 8, 3143–3174, §6.1 & Theorem 6.8(2); R. Lazarsfeld, *Positivity in
Algebraic Geometry. II*, Springer-Verlag, Berlin (2004), §9.2): for a model `(M, I_A)` of a
nonzero ideal sheaf `I` on a smooth variety `X` over `K` (`hA : A.FG`), there exists a nonzero
`a : A` such that whenever `𝒥(X, I^α) ≠ 𝒥(X, I^β)` (`α, β ≥ 0`), their reductions to `X_t` remain
distinct at all closed points `t ∈ basicOpen a` of sufficiently large residue characteristic. -/
@[megatheorem_corollary]
theorem hara_yoshida_genericReduction_ne_large_char (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β →
        ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
          t ∈ PrimeSpectrum.basicOpen a → N < specResidueChar t →
            M.genericReduction (X.multiplierIdeal K I α) t ≠
              M.genericReduction (X.multiplierIdeal K I β) t :=
  ResolutionOfSingularities.exists_basicOpen_genericReduction_ne K hA M hI_bot hmod
    fun F _ _ _ hA_F _ _ _ _ _ _ M_F _ hI_F _ hmod_F ↦
      hara_yoshida_fiber_testIdeal_eq_large_char F hA_F M_F hI_F hmod_F

/-- **Combined Hara–Yoshida large-characteristic equality and separation theorem**: combines
`hara_yoshida_fiber_testIdeal_eq_large_char` and `hara_yoshida_genericReduction_ne_large_char` on a
single open locus `basicOpen a`. -/
@[megatheorem_corollary]
theorem hara_yoshida_testIdeal_eq_multiplierIdeal_large_char (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
        t ∈ PrimeSpectrum.basicOpen a → N < specResidueChar t →
          (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α =
            M.genericReduction (X.multiplierIdeal K I α) t ∧
          (X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β →
            M.genericReduction (X.multiplierIdeal K I α) t ≠
              M.genericReduction (X.multiplierIdeal K I β) t) := by
  obtain ⟨a₁, ha₁_ne, ha₁⟩ := hara_yoshida_fiber_testIdeal_eq_large_char K hA M hI_bot hmod
  obtain ⟨a₂, ha₂_ne, ha₂⟩ := hara_yoshida_genericReduction_ne_large_char K hA M hI_bot hmod
  refine ⟨a₁ * a₂, mul_ne_zero ha₁_ne ha₂_ne, fun α β hα hβ ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := ha₁ α hα
  by_cases hEq : X.multiplierIdeal K I α = X.multiplierIdeal K I β
  · refine ⟨N₁, fun t ht hta hNt ↦ ?_⟩
    rw [PrimeSpectrum.basicOpen_mul] at hta
    exact ⟨hN₁ t ht hta.1 hNt, fun hne ↦ absurd hEq hne⟩
  · obtain ⟨N₂, hN₂⟩ := ha₂ α β hα hβ hEq
    refine ⟨max N₁ N₂, fun t ht hta hNt ↦ ?_⟩
    rw [PrimeSpectrum.basicOpen_mul] at hta
    exact ⟨hN₁ t ht hta.1 ((le_max_left N₁ N₂).trans_lt hNt),
      fun _ ↦ hN₂ t ht hta.2 ((le_max_right N₁ N₂).trans_lt hNt)⟩

/-- **Universal upper bound `fpt(I_t) ≤ lct(I)` on closed fibers**: deduced from
`hara_yoshida_testIdeal_le_multiplierIdeal` and `lazarsfeld_logCanonicalThreshold_spec`. -/
@[megatheorem_corollary]
theorem exists_basicOpen_fPureThreshold_le_logCanonicalThreshold (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    (hI_top : I ≠ ⊤) {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) ≤
          X.logCanonicalThreshold K I := by
  obtain ⟨a, ha_ne, ha⟩ := hara_yoshida_testIdeal_le_multiplierIdeal K hA M hI_bot hmod
  obtain ⟨hlct_pos, -, -, -⟩ := lazarsfeld_logCanonicalThreshold_spec K X hI_bot hI_top
  refine ⟨a, ha_ne, fun t ht hta ↦ ?_⟩
  obtain ⟨hreg, hann, hne_top_pair, hle⟩ := ha t ht hta
  obtain ⟨-, hred_ne_top⟩ := hne_top_pair hI_top
  have htest_ne_top :
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t)
        (X.logCanonicalThreshold K I) ≠ ⊤ := fun htop ↦
    hred_ne_top (top_le_iff.mp (htop ▸ hle (X.logCanonicalThreshold K I) hlct_pos.le))
  exact (M.fiber t).fPureThreshold_le_of_testIdeal_ne_top hreg hann htest_ne_top

/-- **Large-characteristic limit `lim_{char k(t) → ∞} fpt(I_t) = lct(I)`**: deduced from
Hara–Yoshida Theorem 6.8(1)–(2) and Lazarsfeld's characterization of `logCanonicalThreshold`. -/
@[megatheorem_corollary]
theorem exists_basicOpen_fPureThreshold_tendsto_logCanonicalThreshold (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    (hI_top : I ≠ ⊤) {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
        t ∈ PrimeSpectrum.basicOpen a → N < specResidueChar t →
          |(M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) -
            X.logCanonicalThreshold K I| < ε := by
  obtain ⟨a₁, ha₁_ne, ha₁⟩ := hara_yoshida_testIdeal_le_multiplierIdeal K hA M hI_bot hmod
  obtain ⟨a₂, ha₂_ne, ha₂⟩ :=
    hara_yoshida_testIdeal_eq_multiplierIdeal_large_char K hA M hI_bot hmod
  obtain ⟨hlct_pos, -, -, hsub_top⟩ := lazarsfeld_logCanonicalThreshold_spec K X hI_bot hI_top
  refine ⟨a₁ * a₂, mul_ne_zero ha₁_ne ha₂_ne, fun ε hε ↦ ?_⟩
  let c := X.logCanonicalThreshold K I
  let α := max 0 (c - ε / 2)
  have hα0 : 0 ≤ α := le_max_left _ _
  have hα_lt : α < c := max_lt hlct_pos (by linarith)
  obtain ⟨N, hN⟩ := ha₂ α α hα0 hα0
  refine ⟨N, fun t ht hta hNt ↦ ?_⟩
  rw [PrimeSpectrum.basicOpen_mul] at hta
  obtain ⟨hreg, hann, hne_pair, hle⟩ := ha₁ t ht hta.1
  obtain ⟨hIt_ne, hred_ne⟩ := hne_pair hI_top
  have htest_c_ne :
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) c ≠ ⊤ := fun htop ↦
    hred_ne (top_le_iff.mp (htop ▸ hle c hlct_pos.le))
  have hfpt_le : (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) ≤ c :=
    (M.fiber t).fPureThreshold_le_of_testIdeal_ne_top hreg hann htest_c_ne
  have htest_α_top :
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α = ⊤ := by
    rw [(hN t ht hta.2 hNt).1, hsub_top α hα0 hα_lt, M.genericReduction_top]
  have hα_le_fpt : α ≤ (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) :=
    (M.fiber t).le_fPureThreshold_of_testIdeal_eq_top hreg hIt_ne hann htest_α_top
  have hc_sub_le : c - ε / 2 ≤ α := le_max_right _ _
  rw [abs_lt]
  constructor <;> linarith

/-- **Prediction of `WeakOrdinarityDenseTestConjecture` for `fpt = lct`**: if
`WeakOrdinarityDenseTestConjecture` holds for `(M, I, I_A)` (`I ≠ ⊥`, `I ≠ ⊤`), then there exists a
Zariski-dense set `T'` of closed points of `Spec (.of A)` at which `fpt(I_t) = lct(I)`. -/
@[megatheorem_corollary]
theorem dense_fPureThreshold_eq_logCanonicalThreshold_of_conjecture (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    (hI_top : I ≠ ⊤) {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A)
    (hconj : WeakOrdinarityDenseTestConjecture K M I I_A) :
    ∃ T' : Set (Spec (.of A)), Dense T' ∧ (∀ t ∈ T', IsClosed ({t} : Set (Spec (.of A)))) ∧
      ∀ t ∈ T',
        (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) =
          X.logCanonicalThreshold K I := by
  obtain ⟨T, hT_dense, hT_closed, hT_eq⟩ := hconj
  obtain ⟨a, ha_ne, ha⟩ := hara_yoshida_testIdeal_le_multiplierIdeal K hA M hI_bot hmod
  obtain ⟨hlct_pos, -, -, hsub_top⟩ := lazarsfeld_logCanonicalThreshold_spec K X hI_bot hI_top
  let U : Set (Spec (.of A)) := (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
  have hU_open : IsOpen U := (PrimeSpectrum.basicOpen a).2
  have hU_ne : U.Nonempty := ⟨⟨⊥, Ideal.isPrime_bot⟩, fun hmem ↦ ha_ne hmem⟩
  have hTU_dense : Dense (T ∩ U) := by
    rw [dense_iff_inter_open]
    intro V hV_open hV_ne
    have hVU_ne : (V ∩ U).Nonempty := by
      simpa using PreirreducibleSpace.isPreirreducible_univ V U hV_open hU_open
        (by simpa using hV_ne) (by simpa using hU_ne)
    obtain ⟨x, hxVU, hxT⟩ := hT_dense.inter_open_nonempty (V ∩ U) (hV_open.inter hU_open) hVU_ne
    exact ⟨x, hxVU.1, hxT, hxVU.2⟩
  refine ⟨T ∩ U, hTU_dense, fun t ht ↦ hT_closed t ht.1, fun t ⟨htT, htU⟩ ↦ ?_⟩
  have ht_cl := hT_closed t htT
  obtain ⟨hreg, hann, hne_pair, -⟩ := ha t ht_cl htU
  obtain ⟨hIt_ne, hred_ne⟩ := hne_pair hI_top
  let c := X.logCanonicalThreshold K I
  have hle : (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) ≤ c := by
    apply (M.fiber t).fPureThreshold_le_of_testIdeal_ne_top hreg hann
    rw [hT_eq t htT c hlct_pos.le]
    exact hred_ne
  have hge : c ≤ (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) := by
    by_contra hlt
    have : (M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) < c :=
      not_le.mp hlt
    let α := max 0 (((M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) + c) / 2)
    have hα0 : 0 ≤ α := le_max_left _ _
    have hα_lt : α < c := max_lt hlct_pos (by linarith)
    have htest_top : (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) α = ⊤ := by
      rw [hT_eq t htT α hα0, hsub_top α hα0 hα_lt, M.genericReduction_top]
    have hα_le := (M.fiber t).le_fPureThreshold_of_testIdeal_eq_top hreg hIt_ne hann htest_top
    have hmid_le :
        ((M.fiber t).fPureThreshold (specResidueChar t) (M.fiberIdeal I_A t) + c) / 2 ≤ α :=
      le_max_right _ _
    linarith
  exact le_antisymm hle hge

/-- **Mustață–Zhang existence of $F$-jumping numbers in `(lam', lam]` on closed fibers**
(M. Mustață and W. Zhang, *Estimates for F-jumping numbers and bounds for
Hartshorne–Speiser–Lyubeznik numbers*, Nagoya Math. J. **210** (2013), 133–160, Theorem B(i)): for a
model `(M, f_A)` of a nonzero non-unit global section `f` on a smooth variety `X` over `K`
(`hA : A.FG`), a jumping number `lam` of `(f)`, and `0 ≤ lam' < lam` with `𝒥(X, (f)^α)` constant on
`[lam', lam)`, there exists a nonzero `a : A` such that at every closed point `t ∈ basicOpen a`,
`f_t` admits at least one $F$-jumping number in `(lam', lam]`. -/
@[megatheorem_corollary]
theorem mustata_zhang_exists_fJumpingNumber_in_Ioc (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {f : Γ(X, ⊤)} (hf0 : f ≠ 0)
    (_hnu : ¬ IsUnit f) {f_A : Γ(M.model, ⊤)} (hf_mod : M.IsSectionModel f f_A)
    {lam lam' : ℝ}
    (hlam : lam ∈ X.jumpingNumbers K (IdealSheafData.ofIdealTop (Ideal.span {f})))
    (hlam'0 : 0 ≤ lam') (hlt : lam' < lam)
    (hconst : ∀ α ∈ Set.Ico lam' lam,
      X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {f})) α =
        X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {f})) lam') :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∃ μ ∈ (M.fiber t).fJumpingNumbers (specResidueChar t) (M.fiberPrincipalIdeal f_A t),
          (lam' < μ ∧ μ ≤ lam) := by
  let I : X.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {f})
  let I_A : M.model.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {f_A})
  have hI_bot : I ≠ ⊥ := by
    intro hbot
    rw [IdealSheafData.ofIdealTop_eq_bot_iff, Ideal.span_singleton_eq_bot] at hbot
    exact hf0 hbot
  have hmod : M.IsIdealModel I I_A := M.isIdealModel_of_isSectionModel hf_mod
  have hjump_ne : X.multiplierIdeal K I lam' ≠ X.multiplierIdeal K I lam := by
    rw [mem_jumpingNumbers_iff, isJumpingNumber_iff] at hlam
    have hmid := hlam.2 ((lam' + lam) / 2) (by linarith) (by linarith)
    rwa [hconst ((lam' + lam) / 2) ⟨by linarith, by linarith⟩] at hmid
  have hlam0 : 0 ≤ lam := hlam'0.trans hlt.le
  obtain ⟨a₁, ha₁_ne, ha₁⟩ :=
    hara_yoshida_testIdeal_eq_multiplierIdeal_large_char K hA M hI_bot hmod
  obtain ⟨N₁, hN₁⟩ := ha₁ lam' lam hlam'0 hlam0
  obtain ⟨N₂, hN₂⟩ := ha₁ lam lam hlam0 hlam0
  obtain ⟨a₂, ha₂_ne, ha₂⟩ := hara_yoshida_fiber_regular K hA M
  obtain ⟨a₃, ha₃_ne, ha₃⟩ := hara_yoshida_fiber_annihilator_bot K hA M hI_bot hmod
  let N : ℕ := max N₁ N₂
  let d : A := (Nat.factorial N : A)
  have hd_ne : d ≠ 0 := by
    intro h0
    have hk0 : ((Nat.factorial N : ℕ) : K) = 0 := congrArg Subtype.val h0
    exact (Nat.factorial_pos N).ne' (Nat.cast_eq_zero.mp hk0)
  refine ⟨a₁ * a₂ * a₃ * d,
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁_ne ha₂_ne) ha₃_ne) hd_ne, fun t ht hta ↦ ?_⟩
  rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul] at hta
  obtain ⟨⟨⟨hta₁, hta₂⟩, hta₃⟩, htad⟩ := hta
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have hp_prime : Nat.Prime (specResidueChar t) :=
    prime_ringChar_residueField_of_isClosed ht
  have hp_not_dvd : ¬ specResidueChar t ∣ Nat.factorial N := by
    intro hdvd
    have hd_notin : d ∉ t.asIdeal := htad
    have hd_res_ne : (Nat.factorial N : (Spec (.of A)).residueField t) ≠ 0 := by
      have hsub : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
      let _ : Field (A ⧸ t.asIdeal) := Ideal.Quotient.field t.asIdeal
      let e := (Scheme.Spec.residueFieldIso (.of A) t).commRingCatIsoToRingEquiv
      let e₂ : A ⧸ t.asIdeal ≃+* t.asIdeal.ResidueField :=
        (IsLocalization.atUnits (A ⧸ t.asIdeal) (nonZeroDivisors (A ⧸ t.asIdeal))
          (fun y hy ↦ IsUnit.mk0 (y : A ⧸ t.asIdeal)
            (mem_nonZeroDivisors_iff_ne_zero.mp hy))).toRingEquiv
      have hq_ne : (Ideal.Quotient.mk t.asIdeal d : A ⧸ t.asIdeal) ≠ 0 :=
        mt Ideal.Quotient.eq_zero_iff_mem.mp hd_notin
      have hmap_ne := (e₂.trans e.symm).injective.ne hq_ne
      simpa [d] using hmap_ne
    obtain ⟨k, hk⟩ := hdvd
    have hzero : (Nat.factorial N : (Spec (.of A)).residueField t) = 0 := by
      rw [hk, Nat.cast_mul, specResidueChar_def, CharP.cast_eq_zero, zero_mul]
    exact hd_res_ne hzero
  have hN_lt : N < specResidueChar t := by
    by_contra hle
    exact hp_not_dvd (Nat.dvd_factorial hp_prime.pos (not_lt.mp hle))
  have hN₁_lt : N₁ < specResidueChar t := (le_max_left N₁ N₂).trans_lt hN_lt
  have hN₂_lt : N₂ < specResidueChar t := (le_max_right N₁ N₂).trans_lt hN_lt
  obtain ⟨heq_lam', hne_red⟩ := hN₁ t ht hta₁ hN₁_lt
  obtain ⟨heq_lam, -⟩ := hN₂ t ht hta₁ hN₂_lt
  have htest_ne :
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberPrincipalIdeal f_A t) lam' ≠
        (M.fiber t).testIdeal (specResidueChar t) (M.fiberPrincipalIdeal f_A t) lam := by
    rw [← M.fiberIdeal_ofIdealTop_span_singleton f_A t, heq_lam', heq_lam]
    exact hne_red hjump_ne
  have _ : CompactSpace (M.fiber t) := by
    have _ : QuasiCompact (M.proj.fiberToSpecResidueField t) :=
      quasiCompact_isStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t))
        M.quasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (M.proj.fiberToSpecResidueField t)
  have hreg := ha₂ t ht hta₂
  have hann := ha₃ t ht hta₃
  rw [M.fiberIdeal_ofIdealTop_span_singleton f_A t] at hann
  exact (M.fiber t).exists_mem_fJumpingNumbers_Ioc_of_testIdeal_ne hreg hann hlam'0 hlt htest_ne

/-- **Mustață–Zhang uniform `O(1 / p_t)` lower bound for $F$-jumping numbers in `(lam', lam]`**
(M. Mustață and W. Zhang, *Estimates for F-jumping numbers and bounds for
Hartshorne–Speiser–Lyubeznik numbers*, Nagoya Math. J. **210** (2013), 133–160, Theorem B(i)): for a
model `(M, f_A)` of a nonzero non-unit global section `f` on a smooth variety `X` over `K`
(`hA : A.FG`), a jumping number `lam` of `(f)`, and `0 ≤ lam' < lam` with `𝒥(X, (f)^α)` constant on
`[lam', lam)`, there exist `C : ℕ` and a nonzero `a : A` such that at every closed point
`t ∈ basicOpen a`, every $F$-jumping number `μ ∈ (lam', lam]` of `f_t` satisfies
`lam - C / p_t ≤ μ`. Deduced from `effective_testIdeal_multiplierIdeal_comparison`. -/
@[megatheorem_corollary]
theorem mustata_zhang_fJumpingNumber_lower_bound (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {f : Γ(X, ⊤)} (hf0 : f ≠ 0)
    (hnu : ¬ IsUnit f) {f_A : Γ(M.model, ⊤)} (hf_mod : M.IsSectionModel f f_A) {lam lam' : ℝ}
    (hlam : lam ∈ X.jumpingNumbers K (IdealSheafData.ofIdealTop (Ideal.span {f})))
    (hlam'0 : 0 ≤ lam') (hlt : lam' < lam)
    (hconst : ∀ α ∈ Set.Ico lam' lam,
      X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {f})) α =
        X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {f})) lam') :
    ∃ (C : ℕ) (a : A), a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ μ ∈ (M.fiber t).fJumpingNumbers (specResidueChar t) (M.fiberPrincipalIdeal f_A t),
          lam' < μ → μ ≤ lam → lam - (C : ℝ) / (specResidueChar t : ℝ) ≤ μ := by
  have _ := hnu; have _ := hlam; have _ := hlt
  let I : X.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {f})
  let I_A : M.model.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {f_A})
  have hI_bot : I ≠ ⊥ := by
    intro hbot
    rw [IdealSheafData.ofIdealTop_eq_bot_iff, Ideal.span_singleton_eq_bot] at hbot
    exact hf0 hbot
  have hmod : M.IsIdealModel I I_A := M.isIdealModel_of_isSectionModel hf_mod
  open PaperLib.AlgebraicGeometry.ResolutionOfSingularities in
  obtain ⟨C, a, ha_ne, hbound⟩ :=
    effective_testIdeal_multiplierIdeal_comparison K hA M hI_bot hmod
  refine ⟨C, a, ha_ne, fun t ht hta μ hμ hlam'_lt hμ_le ↦ ?_⟩
  have _ := hμ_le
  by_contra hlt_sub
  push Not at hlt_sub
  have hp_pos : (0 : ℝ) < (specResidueChar t : ℝ) := by
    have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
    exact_mod_cast (AlgebraicGeometry.prime_ringChar_residueField_of_isClosed ht).pos
  have hdiv_nonneg : 0 ≤ (C : ℝ) / (specResidueChar t : ℝ) :=
    div_nonneg (Nat.cast_nonneg C) hp_pos.le
  have hmem : μ + (C : ℝ) / (specResidueChar t : ℝ) ∈ Set.Ico lam' lam :=
    ⟨by linarith, by linarith⟩
  have hlo := (hbound t ht hta μ (by linarith)).1
  have hhi := (hbound t ht hta lam' hlam'0).2
  rw [hconst _ hmem] at hlo
  have hanti : (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) μ ≤
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) lam' :=
    (M.fiber t).testIdeal_anti (specResidueChar t) (M.fiberIdeal I_A t) hlam'_lt.le
  have heq : (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) lam' =
      (M.fiber t).testIdeal (specResidueChar t) (M.fiberIdeal I_A t) μ :=
    le_antisymm (hhi.trans hlo) hanti
  rw [M.fiberIdeal_ofIdealTop_span_singleton f_A t] at heq
  exact hμ.2 lam' hlam'0 hlam'_lt heq

/-- **Combined Mustață–Zhang `O(1 / p_t)` interval existence and lower bound**: combines
`mustata_zhang_exists_fJumpingNumber_in_Ioc` and `mustata_zhang_fJumpingNumber_lower_bound` on a
single open locus `basicOpen a`. -/
@[megatheorem_corollary]
theorem mustata_zhang_fJumpingNumber_interval_bound (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {f : Γ(X, ⊤)} (hf0 : f ≠ 0)
    (hnu : ¬ IsUnit f) {f_A : Γ(M.model, ⊤)} (hf_mod : M.IsSectionModel f f_A) {lam lam' : ℝ}
    (hlam : lam ∈ X.jumpingNumbers K (IdealSheafData.ofIdealTop (Ideal.span {f})))
    (hlam'0 : 0 ≤ lam') (hlt : lam' < lam)
    (hconst : ∀ α ∈ Set.Ico lam' lam,
      X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {f})) α =
        X.multiplierIdeal K (IdealSheafData.ofIdealTop (Ideal.span {f})) lam') :
    ∃ (C : ℕ) (a : A), a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        (∃ μ ∈ (M.fiber t).fJumpingNumbers (specResidueChar t) (M.fiberPrincipalIdeal f_A t),
          lam' < μ ∧ μ ≤ lam) ∧
        ∀ μ ∈ (M.fiber t).fJumpingNumbers (specResidueChar t) (M.fiberPrincipalIdeal f_A t),
          lam' < μ → μ ≤ lam → lam - (C : ℝ) / (specResidueChar t : ℝ) ≤ μ := by
  obtain ⟨a₁, ha₁_ne, ha₁⟩ :=
    mustata_zhang_exists_fJumpingNumber_in_Ioc K hA M hf0 hnu hf_mod hlam hlam'0 hlt hconst
  obtain ⟨C, a₂, ha₂_ne, ha₂⟩ :=
    mustata_zhang_fJumpingNumber_lower_bound K hA M hf0 hnu hf_mod hlam hlam'0 hlt hconst
  refine ⟨C, a₁ * a₂, mul_ne_zero ha₁_ne ha₂_ne, fun t ht hta ↦ ?_⟩
  rw [PrimeSpectrum.basicOpen_mul] at hta
  exact ⟨ha₁ t ht hta.1, ha₂ t ht hta.2⟩

end ModelOver

end PaperLib.AlgebraicGeometry.Scheme

end
