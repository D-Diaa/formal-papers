module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.LocalField.HondaUnramifiedPeriod
public import PaperLib.NumberTheory.LocalField.LubinTatePeriod
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap

import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Unramified Honda Period Pillar and Height-2 Lubin--Tate Corollaries

This module registers the single canonical peer-reviewed published arithmetic pillar governing the
Lubin--Tate periods of Honda's height-$h$ formal $\mathcal{O}_{\mathbb{Q}_{p^h}}$-module
$F_{p, h}$ in $\mathcal{O}_{\mathbb{C}_p}$ for arbitrary height $h \in \mathbb{N}^+$, derives all
height-$2$ existence, exact valuation, local class field reciprocity, and global Ardakov--Berger
Monna valuation results as `@[megatheorem_corollary]` theorems, and retains unconditional base-case
and hypothesis-sharpness theorems under standard Lean axioms:

1. **General height-$h$ unramified Honda period pillar
   (`PaperLib.LubinTate.exists_hondaUnramifiedPeriod`)**:
   combining P. Schneider and J. Teitelbaum (*p-adic Fourier theory*, Documenta Mathematica **6**
   (2001), pp. 447--481, Sections 2--3, Proposition 3.1, DOI: `10.4171/dm/110`) with J. Lubin and
   J. Tate (*Formal Complex Multiplication in Local Fields*, Annals of Mathematics **81**(2)
   (1965), pp. 380--387, Theorem 2, DOI: `10.2307/1970622`), for every prime $p$ and every height
   $h \in \mathbb{N}^+$, there exists a Lubin--Tate period $\Omega \in \mathcal{O}_{\mathbb{C}_p}$
   of $F_{p, h}$ over $F_h = \mathbb{Q}_{p^h}$ with exact valuation
   $v_p(\Omega) = u_{p, h} = (p - 1)^{-1} - (p^h - 1)^{-1}$ on which every lift $\sigma$ of
   `TauCeti.ClassFieldTheory.artinMap` at a unit $a \in \mathcal{O}_{F_h}^\times$ (under arithmetic
   Frobenius normalization) acts via multiplication by $a \cdot N_{F_h / \mathbb{Q}_p}(a)^{-1}$.
2. **Height-$2$ existence and valuation corollaries (`PaperLib.LubinTate.exists_lubinTatePeriod`,
   `PaperLib.LubinTate.complexVal_lubinTatePeriod`, `PaperLib.LubinTate.norm_lubinTatePeriod`,
   `PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod_of_lt_sq`)**:
   specializing `exists_hondaUnramifiedPeriod` at $h = 2$ via `isHondaUnramifiedPeriod_two_iff`
   and `unramifiedPeriodParam_two`.
3. **Height-$2$ local class field reciprocity on units
   (`PaperLib.LubinTate.lubinTatePeriodChar_artinMap_unit`,
   `PaperLib.LubinTate.lubinTatePeriodChar_artinMap_unit_canonicalEquiv`,
   `PaperLib.LubinTate.lubinTatePeriodChar_artinMap_unit_of_norm_eq_one`)**:
   derived from `exists_hondaUnramifiedPeriod` at $h = 2$ together with the
   $\mathcal{O}_{\mathbb{Q}_{p^2}}^\times$-torsor property of Lubin--Tate periods.
4. **Global Ardakov--Berger Monna valuation formula
   (`PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod`,
   `PaperLib.LubinTate.norm_eval_schneiderTeitelbaumPoly_lubinTatePeriod`,
   `PaperLib.LubinTate.eval_schneiderTeitelbaumPoly_lubinTatePeriod_ne_zero`)**:
   proved directly from `complexVal_lubinTatePeriod` and `eval_schneiderTeitelbaumPoly_mem_int`
   using the unconditional standard-Lean-axioms theorem
   `PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_of_mem_int_of_complexVal`.
5. **Unmarked base-case and hypothesis-sharpness theorems under standard Lean axioms**: degree-$0$
   Monna valuation identity $v_p(P_0(\Omega)) = w_p(0)$ for arbitrary
   $\Omega \in \mathcal{O}_{\mathbb{C}_p}$, trivial-unit reciprocity identity at $a = 1$,
   refutation $\neg\,\mathrm{IsLubinTatePeriod}\,p\,1$, and explicit failure of both the period
   valuation formula and the $n = 1$ Monna weight formula at $p \in \mathcal{O}_{\mathbb{C}_p}$
   (complementing the height-$1$ base case `heightOne_valuation_and_reciprocity_one` in
   `PaperLib.NumberTheory.LocalField.HondaUnramifiedPeriod`).

## Main results

* `PaperLib.LubinTate.exists_hondaUnramifiedPeriod`
* `PaperLib.LubinTate.exists_lubinTatePeriod`, `PaperLib.LubinTate.complexVal_lubinTatePeriod`,
  `PaperLib.LubinTate.norm_lubinTatePeriod`,
  `PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod_of_lt_sq`
* `PaperLib.LubinTate.lubinTatePeriodChar_artinMap_unit`,
  `PaperLib.LubinTate.lubinTatePeriodChar_artinMap_unit_canonicalEquiv`,
  `PaperLib.LubinTate.lubinTatePeriodChar_artinMap_unit_of_norm_eq_one`
* `PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod`,
  `PaperLib.LubinTate.norm_eval_schneiderTeitelbaumPoly_lubinTatePeriod`,
  `PaperLib.LubinTate.eval_schneiderTeitelbaumPoly_lubinTatePeriod_ne_zero`
* `PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_zero`,
  `PaperLib.LubinTate.lubinTatePeriodChar_artinMap_one`,
  `PaperLib.LubinTate.not_isLubinTatePeriod_one`,
  `PaperLib.LubinTate.natCast_prime_ne_quadPeriodParam_and_monnaWeight`

## References

* P. Schneider and J. Teitelbaum, *`p`-adic Fourier theory*, Documenta Mathematica **6** (2001),
  447--481, Sections 2--3, Proposition 3.1, DOI: `10.4171/dm/110`.
* J. Lubin and J. Tate, *Formal Complex Multiplication in Local Fields*, Annals of Mathematics
  **81**(2) (1965), 380--387, Theorem 2, DOI: `10.2307/1970622`.
* T. Honda, *On the theory of commutative formal groups*, Journal of the Mathematical Society of
  Japan **22**(2) (1970), 213--246, DOI: `10.2969/jmsj/02220213`.
* K. Ardakov and L. Berger, Münster Journal of Mathematics **17**(1) (2024), 1--83,
  Subsection 2.6.
* K. Ardakov and L. Berger, *`p`-adic Fourier theory for $\mathbb{Q}_{p^2}$ and the Monna map*,
  Confluentes Mathematici **18** (2026), 71--79, Theorem A.
-/

public section

open scoped ValuativeRel
open LubinTate

namespace PaperLib.LubinTate

/-! ### 1. General height-`h` unramified Honda period pillar -/

section GeneralUnramifiedPillar

/-- **Existence, exact valuation, and local reciprocity of Lubin--Tate periods for arbitrary-height
unramified Honda formal modules** (P. Schneider and J. Teitelbaum, *p-adic Fourier theory*,
Documenta Mathematica **6** (2001), pp. 447--481, Sections 2--3, Proposition 3.1,
DOI: `10.4171/dm/110`; J. Lubin and J. Tate, *Formal Complex Multiplication in Local Fields*,
Annals of Mathematics **81**(2) (1965), pp. 380--387, Theorem 2, DOI: `10.2307/1970622`):
for every prime `p` and every height `h : ℕ+`, there exists a Lubin--Tate period `Ω : 𝓞_ℂ_[p]` of
Honda's height-`h` formal `𝒪[unramifiedExt p h]`-module `F_{p, h}` such that:
1. `Padic.complexVal p (Ω : ℂ_[p]) = ((unramifiedPeriodParam p h : ℝ) : WithTop ℝ)`, where
   `unramifiedPeriodParam p h = (p - 1)⁻¹ - (p ^ h - 1)⁻¹`, and
2. for every `unramifiedExt p h`-algebra isomorphism
   `e : AlgebraicClosure (unramifiedExt p h) ≃ₐ[unramifiedExt p h] PadicAlgCl p`,
   every unit `a : 𝒪[unramifiedExt p h]ˣ`, and every lift
   `σ : Field.absoluteGaloisGroup (unramifiedExt p h)` of
   `TauCeti.ClassFieldTheory.artinMap (unramifiedExt p h) a` (under arithmetic Frobenius
   normalization), `padicComplexUnramGalEquiv p h (e.symm.trans (σ.trans e))` acts on
   `(Ω : ℂ_[p])` via multiplication by `a * (N_{F_h / ℚ_p}(a))⁻¹`. -/
megatheorem exists_hondaUnramifiedPeriod (p : ℕ) [Fact p.Prime] (h : ℕ+) :
    ∃ Ω : 𝓞_ℂ_[p],
      IsHondaUnramifiedPeriod p h Ω ∧
      Padic.complexVal p (Ω : ℂ_[p]) = ((unramifiedPeriodParam p h : ℝ) : WithTop ℝ) ∧
      ∀ (e : AlgebraicClosure (unramifiedExt p h) ≃ₐ[unramifiedExt p h] PadicAlgCl p)
        (a : 𝒪[unramifiedExt p h]ˣ)
        (σ : Field.absoluteGaloisGroup (unramifiedExt p h)),
        (σ : Field.absoluteGaloisGroupAbelianization (unramifiedExt p h)) =
          TauCeti.ClassFieldTheory.artinMap (unramifiedExt p h)
            (Units.map 𝒪[unramifiedExt p h].subtype.toMonoidHom a) →
        padicComplexUnramGalEquiv p h (e.symm.trans (σ.trans e)) (Ω : ℂ_[p]) =
          unramifiedExtToPadicComplex p h
            ((a : unramifiedExt p h) *
              (algebraMap ℚ_[p] (unramifiedExt p h)
                (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedExt p h]) : unramifiedExt p h)))⁻¹) *
            (Ω : ℂ_[p])

end GeneralUnramifiedPillar

/-! ### 2. Height-`2` existence of Lubin--Tate periods and valuation corollaries -/

section ExistencePillar

variable (p : ℕ) [Fact p.Prime]

/-- **Existence and exact valuation of Lubin--Tate periods** (P. Schneider and J. Teitelbaum,
*p-adic Fourier theory*, Documenta Mathematica **6** (2001), pp. 447--481, Sections 1--2,
DOI: `10.4171/dm/110`): for every prime `p`, there exists a Lubin--Tate period `Ω : 𝓞_ℂ_[p]` of
`hondaQuadFormalGroup p` whose complex `p`-adic valuation equals
`Padic.quadPeriodParam p = p / (p ^ 2 - 1)`. Derived by specializing
`exists_hondaUnramifiedPeriod` to height `h = 2`. -/
@[megatheorem_corollary]
theorem exists_lubinTatePeriod :
    ∃ Ω : 𝓞_ℂ_[p],
      IsLubinTatePeriod p Ω ∧
      Padic.complexVal p (Ω : ℂ_[p]) = ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ) := by
  obtain ⟨Ω, hΩ, hval, -⟩ := exists_hondaUnramifiedPeriod p 2
  refine ⟨Ω, (isHondaUnramifiedPeriod_two_iff p Ω).1 hΩ, ?_⟩
  rw [hval, unramifiedPeriodParam_two]

private lemma complexVal_unit_padicComplexInt (v : 𝓞_ℂ_[p]ˣ) :
    Padic.complexVal p ((v : 𝓞_ℂ_[p]) : ℂ_[p]) = 0 := by
  have h1 : (0 : WithTop ℝ) ≤ Padic.complexVal p ((v : 𝓞_ℂ_[p]) : ℂ_[p]) :=
    Padic.zero_le_complexVal_of_mem_int p (v : 𝓞_ℂ_[p]).2
  have h2 : (0 : WithTop ℝ) ≤ Padic.complexVal p (((v⁻¹ : 𝓞_ℂ_[p]ˣ) : 𝓞_ℂ_[p]) : ℂ_[p]) :=
    Padic.zero_le_complexVal_of_mem_int p ((v⁻¹ : 𝓞_ℂ_[p]ˣ) : 𝓞_ℂ_[p]).2
  have hmul : ((v : 𝓞_ℂ_[p]) : ℂ_[p]) * (((v⁻¹ : 𝓞_ℂ_[p]ˣ) : 𝓞_ℂ_[p]) : ℂ_[p]) = 1 := by
    exact_mod_cast v.mul_inv
  have hadd :
      Padic.complexVal p ((v : 𝓞_ℂ_[p]) : ℂ_[p]) +
        Padic.complexVal p (((v⁻¹ : 𝓞_ℂ_[p]ˣ) : 𝓞_ℂ_[p]) : ℂ_[p]) = 0 := by
    rw [← Padic.complexVal_mul, hmul, Padic.complexVal_one]
  obtain ⟨rv, hrv⟩ : ∃ rv : ℝ, Padic.complexVal p ((v : 𝓞_ℂ_[p]) : ℂ_[p]) = rv :=
    ⟨_, Padic.complexVal_of_ne_zero p (left_ne_zero_of_mul_eq_one hmul)⟩
  obtain ⟨rw', hrw⟩ :
      ∃ rw' : ℝ, Padic.complexVal p (((v⁻¹ : 𝓞_ℂ_[p]ˣ) : 𝓞_ℂ_[p]) : ℂ_[p]) = rw' :=
    ⟨_, Padic.complexVal_of_ne_zero p (right_ne_zero_of_mul_eq_one hmul)⟩
  rw [hrv, ← WithTop.coe_zero] at h1 ⊢
  rw [hrw, ← WithTop.coe_zero] at h2
  rw [hrv, hrw, ← WithTop.coe_add, ← WithTop.coe_zero] at hadd
  have h1' : 0 ≤ rv := WithTop.coe_le_coe.mp h1
  have h2' : 0 ≤ rw' := WithTop.coe_le_coe.mp h2
  have hadd' : rv + rw' = 0 := WithTop.coe_eq_coe.mp hadd
  exact congrArg ((↑) : ℝ → WithTop ℝ) (by linarith)

/-- Every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` of `hondaQuadFormalGroup p` has complex `p`-adic
valuation `Padic.quadPeriodParam p = p / (p ^ 2 - 1)`. -/
@[megatheorem_corollary]
theorem complexVal_lubinTatePeriod {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω) :
    Padic.complexVal p (Ω : ℂ_[p]) = ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ) := by
  obtain ⟨Ω₀, hΩ₀, hval₀⟩ := exists_lubinTatePeriod p
  obtain ⟨u, hu, -⟩ := hΩ₀.existsUnique_unit_mul p hΩ
  let v : 𝓞_ℂ_[p]ˣ := Units.map (unramifiedQuadExtIntToPadicComplexInt p).toMonoidHom u
  have hu_coe : (Ω : ℂ_[p]) = ((v : 𝓞_ℂ_[p]) : ℂ_[p]) * (Ω₀ : ℂ_[p]) :=
    congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p]) hu
  rw [hu_coe, Padic.complexVal_mul, complexVal_unit_padicComplexInt p v, zero_add, hval₀]

/-- Every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` of `hondaQuadFormalGroup p` has spectral norm
`‖(Ω : ℂ_[p])‖ = (p : ℝ) ^ (-(Padic.quadPeriodParam p : ℝ))`. -/
@[megatheorem_corollary]
theorem norm_lubinTatePeriod {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω) :
    ‖(Ω : ℂ_[p])‖ = (p : ℝ) ^ (-(Padic.quadPeriodParam p : ℝ)) :=
  (Padic.complexVal_eq_coe_iff p (Ω : ℂ_[p]) (Padic.quadPeriodParam p : ℝ)).mp
    (complexVal_lubinTatePeriod p hΩ)

/-- For every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and every degree `n < p ^ 2`, the complex `p`-adic
valuation of `P_n(Ω)` equals the Monna weight `Padic.monnaWeight p n`. -/
@[megatheorem_corollary]
theorem complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod_of_lt_sq {Ω : 𝓞_ℂ_[p]}
    (hΩ : IsLubinTatePeriod p Ω) {n : ℕ} (hn : n < p ^ 2) :
    Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) =
      ((Padic.monnaWeight p n : ℝ) : WithTop ℝ) :=
  complexVal_eval_schneiderTeitelbaumPoly_of_lt_sq p (complexVal_lubinTatePeriod p hΩ) hn

end ExistencePillar

/-! ### 3. Local class field reciprocity for the Lubin--Tate period character -/

section ReciprocityPillar

variable (p : ℕ) [Fact p.Prime]

/-- **Local reciprocity formula for the Lubin--Tate period character** (J. Lubin and J. Tate,
*Formal Complex Multiplication in Local Fields*, Annals of Mathematics **81**(2) (1965),
pp. 380--387, Theorem 2, DOI: `10.2307/1970622`; P. Schneider and J. Teitelbaum, *p-adic Fourier
theory*, Documenta Mathematica **6** (2001), pp. 447--481, DOI: `10.4171/dm/110`; K. Ardakov and
L. Berger, Münster Journal of Mathematics **17**(1) (2024), pp. 1--83, Subsection 2.6): for any
Lubin--Tate period `Ω : 𝓞_ℂ_[p]`, any `unramifiedQuadExt p`-algebra isomorphism
`e : AlgebraicClosure (unramifiedQuadExt p) ≃ₐ[unramifiedQuadExt p] PadicAlgCl p`, any unit
`a : 𝒪[unramifiedQuadExt p]ˣ`, and any lift `σ : Field.absoluteGaloisGroup (unramifiedQuadExt p)`
of `TauCeti.ClassFieldTheory.artinMap (unramifiedQuadExt p) a` (under arithmetic Frobenius
normalization), `lubinTatePeriodChar p Ω hΩ` sends `e.symm.trans (σ.trans e)` to
`a * (N_{F / ℚ_p}(a))⁻¹`. Derived from `exists_hondaUnramifiedPeriod` at height `h = 2`. -/
@[megatheorem_corollary]
theorem lubinTatePeriodChar_artinMap_unit
    {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (e : AlgebraicClosure (unramifiedQuadExt p) ≃ₐ[unramifiedQuadExt p] PadicAlgCl p)
    (a : 𝒪[unramifiedQuadExt p]ˣ)
    (σ : Field.absoluteGaloisGroup (unramifiedQuadExt p))
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization (unramifiedQuadExt p)) =
      TauCeti.ClassFieldTheory.artinMap (unramifiedQuadExt p)
        (Units.map 𝒪[unramifiedQuadExt p].subtype.toMonoidHom a)) :
    ((lubinTatePeriodChar p Ω hΩ (e.symm.trans (σ.trans e)) :
        𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) =
      (a : unramifiedQuadExt p) *
        (algebraMap ℚ_[p] (unramifiedQuadExt p)
          (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)))⁻¹ := by
  obtain ⟨Ω₀, hΩ₀_h, -, hrec₀⟩ := exists_hondaUnramifiedPeriod p 2
  have hΩ₀ : IsLubinTatePeriod p Ω₀ := (isHondaUnramifiedPeriod_two_iff p Ω₀).1 hΩ₀_h
  obtain ⟨u, hu, -⟩ := hΩ₀.existsUnique_unit_mul p hΩ
  let τ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p := e.symm.trans (σ.trans e)
  have hact₀ : padicComplexGalEquiv p τ (Ω₀ : ℂ_[p]) =
      unramifiedQuadExtToPadicComplex p
        ((a : unramifiedQuadExt p) *
          (algebraMap ℚ_[p] (unramifiedQuadExt p)
            (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)))⁻¹) *
        (Ω₀ : ℂ_[p]) := by
    rw [← padicComplexUnramGalEquiv_two_eq p τ (Ω₀ : ℂ_[p])]
    exact hrec₀ e a σ hσ
  have hu_coe : (Ω : ℂ_[p]) =
      unramifiedQuadExtToPadicComplex p ((u : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) *
        (Ω₀ : ℂ_[p]) :=
    congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p]) hu
  have hfix : padicComplexGalEquiv p τ
      (unramifiedQuadExtToPadicComplex p ((u : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)) =
      unramifiedQuadExtToPadicComplex p ((u : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) :=
    (padicComplexGalEquiv p τ).commutes ((u : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)
  have hact : padicComplexGalEquiv p τ (Ω : ℂ_[p]) =
      unramifiedQuadExtToPadicComplex p
        ((a : unramifiedQuadExt p) *
          (algebraMap ℚ_[p] (unramifiedQuadExt p)
            (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)))⁻¹) *
        (Ω : ℂ_[p]) := by
    rw [hu_coe, map_mul, hfix, hact₀]; ring
  have hchar := padicComplexGalEquiv_lubinTatePeriod p Ω hΩ τ
  have heq : unramifiedQuadExtToPadicComplex p
      ((lubinTatePeriodChar p Ω hΩ τ : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) *
        (Ω : ℂ_[p]) =
      unramifiedQuadExtToPadicComplex p
        ((a : unramifiedQuadExt p) *
          (algebraMap ℚ_[p] (unramifiedQuadExt p)
            (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)))⁻¹) *
        (Ω : ℂ_[p]) :=
    hchar.symm.trans hact
  exact unramifiedQuadExtToPadicComplex_injective p
    (mul_right_cancel₀ (hΩ.coe_ne_zero p) heq)

/-- Specialization of `lubinTatePeriodChar_artinMap_unit` to the canonical algebraic closure
isomorphism `unramifiedQuadExtAlgClosureEquiv p`. -/
@[megatheorem_corollary]
theorem lubinTatePeriodChar_artinMap_unit_canonicalEquiv
    {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (a : 𝒪[unramifiedQuadExt p]ˣ)
    (σ : Field.absoluteGaloisGroup (unramifiedQuadExt p))
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization (unramifiedQuadExt p)) =
      TauCeti.ClassFieldTheory.artinMap (unramifiedQuadExt p)
        (Units.map 𝒪[unramifiedQuadExt p].subtype.toMonoidHom a)) :
    ((lubinTatePeriodChar p Ω hΩ
        ((unramifiedQuadExtAlgClosureEquiv p).symm.trans
          (σ.trans (unramifiedQuadExtAlgClosureEquiv p))) :
        𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) =
      (a : unramifiedQuadExt p) *
        (algebraMap ℚ_[p] (unramifiedQuadExt p)
          (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)))⁻¹ :=
  lubinTatePeriodChar_artinMap_unit p hΩ (unramifiedQuadExtAlgClosureEquiv p) a σ hσ

/-- On norm-one units `a : 𝒪[unramifiedQuadExt p]ˣ` satisfying `N_{F / ℚ_p}(a) = 1`, any lift `σ` of
the local Artin symbol of `a` acts on a Lubin--Tate period `Ω` via multiplication by `a`. -/
@[megatheorem_corollary]
theorem lubinTatePeriodChar_artinMap_unit_of_norm_eq_one
    {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (e : AlgebraicClosure (unramifiedQuadExt p) ≃ₐ[unramifiedQuadExt p] PadicAlgCl p)
    (a : 𝒪[unramifiedQuadExt p]ˣ)
    (ha : Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) = 1)
    (σ : Field.absoluteGaloisGroup (unramifiedQuadExt p))
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization (unramifiedQuadExt p)) =
      TauCeti.ClassFieldTheory.artinMap (unramifiedQuadExt p)
        (Units.map 𝒪[unramifiedQuadExt p].subtype.toMonoidHom a)) :
    ((lubinTatePeriodChar p Ω hΩ (e.symm.trans (σ.trans e)) :
        𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) =
      (a : unramifiedQuadExt p) := by
  rw [lubinTatePeriodChar_artinMap_unit p hΩ e a σ hσ, ha, map_one, inv_one, mul_one]

end ReciprocityPillar

/-! ### 4. Monna valuation formula for Schneider--Teitelbaum polynomials at periods -/

section MonnaValuationPillar

variable (p : ℕ) [Fact p.Prime]

/-- **Monna valuation formula for Schneider--Teitelbaum polynomials at Lubin--Tate periods**
(K. Ardakov and L. Berger, *p-adic Fourier theory for `ℚ_{p^2}` and the Monna map*,
Confluentes Mathematici **18** (2026), pp. 71--79, Theorem A): for every prime `p`,
every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` of `hondaQuadFormalGroup p`, and every `n : ℕ`, the
complex `p`-adic valuation of `P_n(Ω)` equals `Padic.monnaWeight p n`. Proved directly from
`complexVal_lubinTatePeriod` and `eval_schneiderTeitelbaumPoly_mem_int` via
`complexVal_eval_schneiderTeitelbaumPoly_of_mem_int_of_complexVal`. -/
@[megatheorem_corollary]
theorem complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod {Ω : 𝓞_ℂ_[p]}
    (hΩ : IsLubinTatePeriod p Ω) (n : ℕ) :
    Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) =
      ((Padic.monnaWeight p n : ℝ) : WithTop ℝ) :=
  complexVal_eval_schneiderTeitelbaumPoly_of_mem_int_of_complexVal p
    (eval_schneiderTeitelbaumPoly_mem_int p hΩ) (complexVal_lubinTatePeriod p hΩ) n

/-- Every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and every `n : ℕ` satisfy
`‖P_n(Ω)‖ = p^{-w_p(n)}`. -/
@[megatheorem_corollary]
theorem norm_eval_schneiderTeitelbaumPoly_lubinTatePeriod {Ω : 𝓞_ℂ_[p]}
    (hΩ : IsLubinTatePeriod p Ω) (n : ℕ) :
    ‖(schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])‖ =
      (p : ℝ) ^ (-(Padic.monnaWeight p n : ℝ)) :=
  (Padic.complexVal_eq_coe_iff p _ (Padic.monnaWeight p n : ℝ)).mp
    (complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod p hΩ n)

/-- For every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and every `n : ℕ`, `P_n(Ω) ≠ 0`. -/
@[megatheorem_corollary]
theorem eval_schneiderTeitelbaumPoly_lubinTatePeriod_ne_zero {Ω : 𝓞_ℂ_[p]}
    (hΩ : IsLubinTatePeriod p Ω) (n : ℕ) :
    (schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p]) ≠ 0 := by
  rw [← Padic.complexVal_ne_top_iff p,
    complexVal_eval_schneiderTeitelbaumPoly_lubinTatePeriod p hΩ n]
  exact WithTop.coe_ne_top

end MonnaValuationPillar

/-! ### 5. Unconditional base-case and hypothesis-sharpness theorems under standard Lean axioms -/

section StandardAxiomWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- Base case `n = 0` under standard Lean axioms: for every `Ω : 𝓞_ℂ_[p]`,
`v_p(P_0(Ω)) = w_p(0)`. -/
theorem complexVal_eval_schneiderTeitelbaumPoly_zero (Ω : 𝓞_ℂ_[p]) :
    Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] 0).eval (Ω : ℂ_[p])) =
      ((Padic.monnaWeight p 0 : ℝ) : WithTop ℝ) := by
  rw [schneiderTeitelbaumPoly_zero, Polynomial.eval_one, Padic.complexVal_one,
    Padic.monnaWeight_zero, Rat.cast_zero, WithTop.coe_zero]

/-- Base case `a = 1`, `σ = 1` for local reciprocity under standard Lean axioms: for every
Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and `F`-algebra isomorphism `e`, `σ = 1` lifts `artinMap 1` and
`lubinTatePeriodChar` satisfies the reciprocity formula at `a = 1`. -/
theorem lubinTatePeriodChar_artinMap_one {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (e : AlgebraicClosure (unramifiedQuadExt p) ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    ((1 : Field.absoluteGaloisGroup (unramifiedQuadExt p)) :
        Field.absoluteGaloisGroupAbelianization (unramifiedQuadExt p)) =
      TauCeti.ClassFieldTheory.artinMap (unramifiedQuadExt p)
        (Units.map 𝒪[unramifiedQuadExt p].subtype.toMonoidHom 1) ∧
    ((lubinTatePeriodChar p Ω hΩ
        (e.symm.trans ((1 : Field.absoluteGaloisGroup (unramifiedQuadExt p)).trans e)) :
        𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) =
      ((1 : 𝒪[unramifiedQuadExt p]ˣ) : unramifiedQuadExt p) *
        (algebraMap ℚ_[p] (unramifiedQuadExt p)
          (Algebra.norm ℚ_[p]
            (((1 : 𝒪[unramifiedQuadExt p]ˣ) : 𝒪[unramifiedQuadExt p]) :
              unramifiedQuadExt p)))⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [map_one, map_one, QuotientGroup.mk_one]
  · have hid :
        e.symm.trans ((1 : Field.absoluteGaloisGroup (unramifiedQuadExt p)).trans e) = 1 := by
      ext x
      exact e.apply_symm_apply x
    rw [hid, map_one, Units.val_one, OneMemClass.coe_one, map_one, map_one, inv_one, mul_one]

/-- Sharpness witness under standard Lean axioms: `1 : 𝓞_ℂ_[p]` is not a Lubin--Tate period of
`hondaQuadFormalGroup p`. -/
theorem not_isLubinTatePeriod_one : ¬ IsLubinTatePeriod p (1 : 𝓞_ℂ_[p]) := by
  intro h1
  have hle := le_complexVal_of_isLubinTatePeriod p h1
  rw [OneMemClass.coe_one, Padic.complexVal_one, ← WithTop.coe_zero] at hle
  have hpos : (0 : ℝ) < (Padic.quadPeriodParam p : ℝ) := by
    exact_mod_cast Padic.quadPeriodParam_pos p
  exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hpos

/-- Hypothesis-sharpness witness under standard Lean axioms: the nonzero integral element
`(p : 𝓞_ℂ_[p])` violates both the period valuation formula `v_p(Ω) = p / (p ^ 2 - 1)` and the
`n = 1` Monna weight valuation formula `v_p(P_1(Ω)) = w_p(1)`. -/
theorem natCast_prime_ne_quadPeriodParam_and_monnaWeight :
    (p : 𝓞_ℂ_[p]) ≠ 0 ∧
    Padic.complexVal p (((p : 𝓞_ℂ_[p]) : ℂ_[p])) ≠
      ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ) ∧
    Padic.complexVal p
        ((schneiderTeitelbaumPoly p ℂ_[p] 1).eval ((p : 𝓞_ℂ_[p]) : ℂ_[p])) ≠
      ((Padic.monnaWeight p 1 : ℝ) : WithTop ℝ) := by
  have hcoe : ((p : 𝓞_ℂ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := map_natCast 𝓞_ℂ_[p].subtype p
  have hlt : (Padic.quadPeriodParam p : ℝ) < 1 := by
    exact_mod_cast Padic.quadPeriodParam_lt_one p
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      (hcoe.symm.trans (congrArg Subtype.val h0))
  · rw [hcoe, Padic.complexVal_natCast_self, ← WithTop.coe_one]
    exact ne_of_gt (WithTop.coe_lt_coe.mpr hlt)
  · rw [schneiderTeitelbaumPoly_one, Polynomial.eval_X, hcoe, Padic.complexVal_natCast_self,
      Padic.monnaWeight_one, ← WithTop.coe_one]
    exact ne_of_gt (WithTop.coe_lt_coe.mpr hlt)

end StandardAxiomWitnesses

end PaperLib.LubinTate
