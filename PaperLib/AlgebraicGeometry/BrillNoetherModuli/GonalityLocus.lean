module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.AlgebraicGeometry.Curves.Clifford
public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism

import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
import TauCeti.FieldTheory.FunctionField.Consequences.Conic

/-!
# Curve Gonality, Function-Field Gonality, Castelnuovo–Severi Bounds, and Hurwitz Strata

This module develops function-field gonality, curve gonality on `RegularProperCurveCat k`, their
complete-linear-series and Brill–Noether characterizations, low-genus dichotomies and canonical
upper bounds, Castelnuovo–Severi product-map lower bounds and prime-index uniqueness, and Hurwitz
cover-space and expected $d$-gonal moduli codimension numerics.

## Main declarations

* `TauCeti.functionFieldGonality`, `TauCeti.AlgebraicGeometry.RegularProperCurveCat.gonality`
* `AlgebraicGeometry.hurwitzSpaceDim`, `AlgebraicGeometry.expectedGonalityStratumDim`,
  `AlgebraicGeometry.expectedGonalityCodim`
* `TauCeti.functionFieldGonality_eq_sInf_divisor`, `gonality_eq_sInf_inBrillNoetherLocus`,
  `TauCeti.poles_eq_of_mem_riemannRochSpace_of_degree_eq_functionFieldGonality`,
  `TauCeti.dim_eq_two_of_degree_eq_functionFieldGonality`,
  `inStrictBrillNoetherLocus_of_inBrillNoetherLocus_gonality`
* `TauCeti.functionFieldGonality_eq_one_iff_genus_eq_zero`,
  `TauCeti.functionFieldGonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one`,
  `TauCeti.PointlessConic`, `TauCeti.exists_pointlessConic_rat`,
  `TauCeti.functionFieldGonality_le_genus_add_one_of_degree_eq_one`,
  `TauCeti.functionFieldGonality_eq_two_of_genus_eq_two`,
  `TauCeti.functionFieldGonality_le_two_mul_genus_sub_two`
* `TauCeti.genus_le_finrank_mul_genus_add_of_genus_eq_zero`,
  `TauCeti.genus_le_finrank_adjoin_sub_one_mul_of_adjoin_eq_top`,
  `TauCeti.sup_ne_top_of_sq_lt_genus`, `TauCeti.eq_of_genus_eq_zero_of_finrank_eq_prime`
-/

@[expose] public section

open CategoryTheory Polynomial _root_.AlgebraicGeometry
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves
universe u

/-! ### Hurwitz cover-space dimension and expected $d$-gonal moduli codimension -/
section HurwitzNumerics
namespace AlgebraicGeometry
/-- The **Hurwitz cover space dimension** $H(g, d) := 2g + 2d - 2 \in \mathbb{Z}$ of simply
branched degree-$d$ covers of $\mathbb{P}^1$ by curves of genus $g$. -/
def hurwitzSpaceDim (g d : ℤ) : ℤ := 2 * g + 2 * d - 2

/-- Definitional unfolding of `hurwitzSpaceDim`. -/
theorem hurwitzSpaceDim_def (g d : ℤ) : hurwitzSpaceDim g d = 2 * g + 2 * d - 2 := rfl

/-- At genus $g = 0$, the Hurwitz cover space dimension simplifies to $2d - 2$. -/
@[simp, grind =] theorem hurwitzSpaceDim_zero_left (d : ℤ) : hurwitzSpaceDim 0 d = 2 * d - 2 := by
  rw [hurwitzSpaceDim_def]; ring

/-- At degree $d = 1$, the Hurwitz cover space dimension simplifies to $2g$. -/
@[simp, grind =] theorem hurwitzSpaceDim_one_right (g : ℤ) : hurwitzSpaceDim g 1 = 2 * g := by
  rw [hurwitzSpaceDim_def]; ring

/-- The **expected $d$-gonal moduli stratum dimension** $M^1_{g, d} := 2g + 2d - 5 \in \mathbb{Z}$
of the image of the Hurwitz cover space modulo $\mathrm{PGL}_2$. -/
def expectedGonalityStratumDim (g d : ℤ) : ℤ := 2 * g + 2 * d - 5

/-- Definitional unfolding of `expectedGonalityStratumDim`. -/
theorem expectedGonalityStratumDim_def (g d : ℤ) :
    expectedGonalityStratumDim g d = 2 * g + 2 * d - 5 := rfl

/-- For hyperelliptic covers ($d = 2$), the expected moduli stratum dimension is $2g - 1$. -/
@[simp, grind =] theorem expectedGonalityStratumDim_two_right (g : ℤ) :
    expectedGonalityStratumDim g 2 = 2 * g - 1 := by rw [expectedGonalityStratumDim_def]; ring

/-- The **expected $d$-gonal moduli codimension**
$c_{\mathrm{gon}}(g, d) := \max(0, g - 2d + 2) \in \mathbb{Z}$ inside $\mathcal{M}_g$
($\dim \mathcal{M}_g = 3g - 3$ for $g \ge 2$). -/
def expectedGonalityCodim (g d : ℤ) : ℤ := max 0 (g - 2 * d + 2)

/-- Definitional unfolding of `expectedGonalityCodim`. -/
theorem expectedGonalityCodim_def (g d : ℤ) :
    expectedGonalityCodim g d = max 0 (g - 2 * d + 2) := rfl

/-- The expected $d$-gonal moduli codimension is always nonnegative. -/
@[simp] theorem expectedGonalityCodim_nonneg (g d : ℤ) : 0 ≤ expectedGonalityCodim g d :=
  le_max_left 0 (g - 2 * d + 2)

/-- For $g \ge 2$, the hyperelliptic locus ($d = 2$) has expected moduli codimension $g - 2$. -/
@[simp, grind =] theorem expectedGonalityCodim_two_right {g : ℤ} (hg : 2 ≤ g) :
    expectedGonalityCodim g 2 = g - 2 := by
  rw [expectedGonalityCodim_def, max_eq_right (by omega)]; ring

/-- Quotienting the Hurwitz cover space by $\mathrm{PGL}_2$ ($\dim \mathrm{PGL}_2 = 3$) gives
$M^1_{g, d} = H(g, d) - \dim(\mathrm{PGL}_2)$. -/
theorem expectedGonalityStratumDim_eq_hurwitzSpaceDim_sub_pglDim (g d : ℤ) :
    expectedGonalityStratumDim g d = hurwitzSpaceDim g d - pglDim 1 := by
  rw [expectedGonalityStratumDim_def, hurwitzSpaceDim_def, pglDim_def]; ring

/-- Decomposition of $M^1_{g, d}$ via the expected map space dimension:
$M^1_{g, d} = (M(g, 1, d) - \dim(\mathrm{PGL}_2)) + (3g - 3)$. -/
theorem expectedGonalityStratumDim_eq_expectedMapDim_sub_pglDim_add (g d : ℤ) :
    expectedGonalityStratumDim g d = (expectedMapDim g 1 d - pglDim 1) + (3 * g - 3) := by
  rw [expectedGonalityStratumDim_def, expectedMapDim_def, pglDim_def]; ring

/-- Decomposition of $M^1_{g, d}$ via the Brill–Noether number:
$M^1_{g, d} = (3g - 3) + \rho(g, 1, d)$. -/
theorem expectedGonalityStratumDim_eq_add_brillNoetherNumber (g d : ℤ) :
    expectedGonalityStratumDim g d = (3 * g - 3) + brillNoetherNumber g 1 d := by
  rw [expectedGonalityStratumDim_def, brillNoetherNumber_one]; ring

/-- Subtracting $M^1_{g, d}$ from $\dim \mathcal{M}_g = 3g - 3$ recovers $-\rho(g, 1, d)$:
$(3g - 3) - M^1_{g, d} = -\rho(g, 1, d)$. -/
theorem three_mul_genus_sub_three_sub_expectedGonalityStratumDim (g d : ℤ) :
    (3 * g - 3) - expectedGonalityStratumDim g d = -brillNoetherNumber g 1 d := by
  rw [expectedGonalityStratumDim_eq_add_brillNoetherNumber]; ring

/-- The expected $d$-gonal codimension equals $\max(0, -\rho(g, 1, d))$. -/
theorem expectedGonalityCodim_eq_max_neg_brillNoetherNumber (g d : ℤ) :
    expectedGonalityCodim g d = max 0 (-brillNoetherNumber g 1 d) := by
  rw [expectedGonalityCodim_def, brillNoetherNumber_one]; congr 1; ring

/-- In the special pencil regime $2d \le g + 2$ ($\rho(g, 1, d) \le 0$),
$c_{\mathrm{gon}}(g, d) = g - 2d + 2 = -\rho(g, 1, d) = (3g - 3) - M^1_{g, d}$. -/
theorem expectedGonalityCodim_of_two_mul_le {g d : ℤ} (h : 2 * d ≤ g + 2) :
    expectedGonalityCodim g d = g - 2 * d + 2 ∧
      expectedGonalityCodim g d = -brillNoetherNumber g 1 d ∧
      expectedGonalityCodim g d = (3 * g - 3) - expectedGonalityStratumDim g d := by
  have hc : expectedGonalityCodim g d = g - 2 * d + 2 := by
    rw [expectedGonalityCodim_def, max_eq_right (by omega)]
  refine ⟨hc, ?_, ?_⟩
  · rw [hc, brillNoetherNumber_one]; ring
  · rw [hc, expectedGonalityStratumDim_def]; ring

/-- In the Brill–Noether-nonnegative regime $g + 2 \le 2d$ ($\rho(g, 1, d) \ge 0$),
$c_{\mathrm{gon}}(g, d) = 0$. -/
theorem expectedGonalityCodim_eq_zero_of_le_two_mul {g d : ℤ} (h : g + 2 ≤ 2 * d) :
    expectedGonalityCodim g d = 0 := by
  rw [expectedGonalityCodim_def, max_eq_left (by omega)]
end AlgebraicGeometry
end HurwitzNumerics

/-! ### Function-field gonality, divisor characterization, and minimal pencils -/
section FunctionFieldGonality
namespace TauCeti
open TauCeti.AlgebraicGeometry
/-- The **function-field gonality** $\gamma_k(F) \in \mathbb{N}$ of an algebraic function field
$F / k$ of one variable: the minimum pole-divisor degree $\deg((z)_\infty) = [F : k(z)]$ over all
elements $z \in F$ transcendental over $k$, defined via `sInf` on the nonempty set of natural
pole-divisor degrees (guarding against `0`-clamping on empty sets). -/
noncomputable def functionFieldGonality {k F : Type*} {instk : Field k} {instF : Field F}
    {instAlg : Algebra k F} (hF : @IsFunctionField k F instk instF instAlg) : ℕ :=
  sInf {d : ℕ | ∃ z : Fˣ, Transcendental k (z : F) ∧ Divisor.degree (Divisor.poles hF z) = (d : ℤ)}

section ArbitraryField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- Definitional unfolding of `functionFieldGonality`. -/
theorem functionFieldGonality_def (hF : IsFunctionField k F) :
    functionFieldGonality hF = sInf {d : ℕ | ∃ z : Fˣ, Transcendental k (z : F) ∧
      Divisor.degree (Divisor.poles hF z) = (d : ℤ)} := rfl

/-- The set of pole-divisor degrees of transcendental elements in a one-variable function field
$F / k$ is nonempty. -/
theorem nonempty_transcendental_degree_poles (hF : IsFunctionField k F) :
    {d : ℕ | ∃ z : Fˣ, Transcendental k (z : F) ∧
      Divisor.degree (Divisor.poles hF z) = (d : ℤ)}.Nonempty := by
  obtain ⟨z, hz⟩ := hF.exists_transcendental
  refine ⟨Module.finrank k⟮z⟯ F, Units.mk0 z hz.ne_zero, hz, ?_⟩
  rw [Divisor.degree_poles hF (Units.mk0 z hz.ne_zero) hz, Units.val_mk0]

/-- Attainment of `functionFieldGonality`: there exists a unit $z \in F^\times$ transcendental over
$k$ with $\deg((z)_\infty) = \gamma_k(F)$ and $[F : k(z)] = \gamma_k(F)$. -/
theorem exists_transcendental_degree_poles_eq_functionFieldGonality (hF : IsFunctionField k F) :
    ∃ z : Fˣ, Transcendental k (z : F) ∧
      Divisor.degree (Divisor.poles hF z) = (functionFieldGonality hF : ℤ) ∧
      Module.finrank k⟮(z : F)⟯ F = functionFieldGonality hF := by
  obtain ⟨z, hz, hdeg⟩ := Nat.sInf_mem (nonempty_transcendental_degree_poles hF)
  rw [← functionFieldGonality_def] at hdeg
  have hrank : Module.finrank k⟮(z : F)⟯ F = functionFieldGonality hF := by
    have hp := Divisor.degree_poles hF z hz; omega
  exact ⟨z, hz, hdeg, hrank⟩

/-- Lower-bound property of `functionFieldGonality` for pole divisors: for any unit $z \in F^\times$
transcendental over $k$, $\gamma_k(F) \le \deg((z)_\infty)$. -/
theorem functionFieldGonality_le_degree_poles (hF : IsFunctionField k F) {z : Fˣ}
    (hz : Transcendental k (z : F)) :
    (functionFieldGonality hF : ℤ) ≤ Divisor.degree (Divisor.poles hF z) := by
  have hle : functionFieldGonality hF ≤ Module.finrank k⟮(z : F)⟯ F :=
    Nat.sInf_le ⟨z, hz, Divisor.degree_poles hF z hz⟩
  rw [Divisor.degree_poles hF z hz]
  exact_mod_cast hle

/-- Lower-bound property of `functionFieldGonality` for rational subfields: for any $z \in F$
transcendental over $k$ (where $F / k(z)$ is finite-dimensional via `hF.finiteDimensional_adjoin`),
$\gamma_k(F) \le [F : k(z)]$. -/
theorem functionFieldGonality_le_of_transcendental (hF : IsFunctionField k F) {z : F}
    (hz : Transcendental k z) :
    functionFieldGonality hF ≤ Module.finrank k⟮z⟯ F := by
  have h := functionFieldGonality_le_degree_poles hF (z := Units.mk0 z hz.ne_zero) hz
  rw [Divisor.degree_poles hF (Units.mk0 z hz.ne_zero) hz, Units.val_mk0] at h
  exact_mod_cast h

/-- Positivity of function-field gonality: $\gamma_k(F) \ge 1$. -/
theorem one_le_functionFieldGonality (hF : IsFunctionField k F) :
    1 ≤ functionFieldGonality hF := by
  obtain ⟨z, hz, _, hrank⟩ := exists_transcendental_degree_poles_eq_functionFieldGonality hF
  have : FiniteDimensional k⟮(z : F)⟯ F := hF.finiteDimensional_adjoin hz
  have hpos : 0 < Module.finrank k⟮(z : F)⟯ F := Module.finrank_pos
  omega

private theorem functionFieldGonality_le_of_algEquiv {F' : Type*} [Field F'] [Algebra k F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (e : F ≃ₐ[k] F') :
    functionFieldGonality hF' ≤ functionFieldGonality hF := by
  obtain ⟨z, hz, _, hrank⟩ := exists_transcendental_degree_poles_eq_functionFieldGonality hF
  let w : F' := e z
  have hw : Transcendental k w := fun halg ↦
    hz ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp halg)
  have hmap : IntermediateField.map e.toAlgHom k⟮(z : F)⟯ = k⟮w⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let eSub : k⟮(z : F)⟯ ≃ₐ[k] k⟮w⟯ :=
    (IntermediateField.intermediateFieldMap e k⟮(z : F)⟯).trans (IntermediateField.equivOfEq hmap)
  have hfin : Module.finrank k⟮(z : F)⟯ F = Module.finrank k⟮w⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv eSub.toRingEquiv e.toRingEquiv (by ext x; rfl)
  exact (functionFieldGonality_le_of_transcendental hF' hw).trans (hfin.symm.trans hrank).le

/-- Congruence of `functionFieldGonality` across $k$-algebra equivalences $F \simeq_k F'$. -/
theorem functionFieldGonality_congr {F' : Type*} [Field F'] [Algebra k F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (e : F ≃ₐ[k] F') :
    functionFieldGonality hF = functionFieldGonality hF' :=
  le_antisymm (functionFieldGonality_le_of_algEquiv hF' hF e.symm)
    (functionFieldGonality_le_of_algEquiv hF hF' e)

variable (k) in
/-- The rational function field $k(t)$ has gonality $1$. -/
@[simp, grind =] theorem functionFieldGonality_ratFunc :
    functionFieldGonality (IsFunctionField.ratFunc k) = 1 := by
  apply le_antisymm
  · have h := functionFieldGonality_le_degree_poles (IsFunctionField.ratFunc k)
      (z := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) RatFunc.transcendental_X
    rw [Divisor.poles_X, Divisor.degree_ofPoint, Place.degree_infty] at h; omega
  · exact one_le_functionFieldGonality (IsFunctionField.ratFunc k)

/-- **Rationality criterion for gonality $1$**: $\gamma_k(F) = 1$ if and only if $F$ is
$k$-isomorphic to the rational function field $k(t)$. -/
theorem functionFieldGonality_eq_one_iff (hF : IsFunctionField k F) :
    functionFieldGonality hF = 1 ↔ Nonempty (F ≃ₐ[k] RatFunc k) := by
  constructor
  · intro h1
    obtain ⟨z, hz, _, hrank⟩ := exists_transcendental_degree_poles_eq_functionFieldGonality hF
    have htop : k⟮(z : F)⟯ = (⊤ : IntermediateField k F) :=
      IntermediateField.finrank_eq_one_iff_eq_top.mp (hrank.trans h1)
    exact ⟨((RatFunc.algEquivOfTranscendental (z : F) hz).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)).symm⟩
  · rintro ⟨e⟩
    rw [functionFieldGonality_congr hF (IsFunctionField.ratFunc k) e,
      functionFieldGonality_ratFunc]
end ArbitraryField

section ExactConstantField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- Over an exact constant field $k$, every divisor $D$ with $\ell(D) \ge 2$ has positive degree
$\deg(D) \ge 1$. -/
theorem Divisor.one_le_degree_of_two_le_dim (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : 2 ≤ Divisor.dim D) :
    1 ≤ Divisor.degree D := by
  by_contra hlt
  have hle : Divisor.degree D ≤ 0 := by omega
  rcases lt_or_eq_of_le hle with hneg | hzero
  · have h0 := Divisor.dim_eq_zero_of_degree_neg hF hneg; omega
  · rcases Divisor.dim_eq_zero_or_one_of_degree_eq_zero hF hex hzero with h0 | h1 <;> omega

/-- Over an exact constant field $k$, every divisor $D$ with $\ell(D) \ge 2$ satisfies
$\gamma_k(F) \le \deg(D)$. -/
theorem functionFieldGonality_le_degree_of_two_le_dim (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : 2 ≤ Divisor.dim D) :
    (functionFieldGonality hF : ℤ) ≤ Divisor.degree D := by
  have hne : riemannRochSpace D ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega)
  obtain ⟨D', hD'0, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp hne
  have hdim' : 2 ≤ Divisor.dim D' := by rwa [← Divisor.dim_eq_of_linearlyEquivalent hF hlin]
  obtain ⟨z, hzD', hz⟩ := Divisor.exists_mem_riemannRochSpace_transcendental hF hex hdim'
  have hp : Divisor.poles hF (Units.mk0 z hz.ne_zero) ≤ D' :=
    (poles_le_iff_mem_riemannRochSpace hF hD'0 (Units.mk0 z hz.ne_zero)).mpr hzD'
  calc (functionFieldGonality hF : ℤ)
      ≤ Divisor.degree (Divisor.poles hF (Units.mk0 z hz.ne_zero)) :=
        functionFieldGonality_le_degree_poles hF hz
    _ ≤ Divisor.degree D' := Divisor.degree_le_of_le hp
    _ = Divisor.degree D := (Divisor.degree_eq_of_linearlyEquivalent hF hlin).symm

/-- **Divisor characterization of function-field gonality**: over an exact constant field $k$,
$\gamma_k(F)$ equals the minimum degree $d \in \mathbb{N}$ among all divisors $D \in
\mathrm{Div}_k(F)$ satisfying $\deg(D) = d$ and $\ell(D) \ge 2$, and the set of such degrees is
nonempty. -/
theorem functionFieldGonality_eq_sInf_divisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    {d : ℕ | ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) ∧ 2 ≤ Divisor.dim D}.Nonempty ∧
      functionFieldGonality hF =
        sInf {d : ℕ | ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) ∧ 2 ≤ Divisor.dim D} := by
  obtain ⟨z, hz, hdeg, _⟩ := exists_transcendental_degree_poles_eq_functionFieldGonality hF
  have hdim : 2 ≤ Divisor.dim (Divisor.poles hF z) := by
    simpa only [one_smul] using le_dim_zsmul_poles hF z hz (n := 2) (m := 1) (by omega)
  have hmem : functionFieldGonality hF ∈
      {d : ℕ | ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) ∧ 2 ≤ Divisor.dim D} :=
    ⟨Divisor.poles hF z, hdeg, hdim⟩
  refine ⟨⟨functionFieldGonality hF, hmem⟩, le_antisymm ?_ (Nat.sInf_le hmem)⟩
  refine le_csInf ⟨functionFieldGonality hF, hmem⟩ ?_
  rintro d ⟨D, hDdeg, hDdim⟩
  have hle := functionFieldGonality_le_degree_of_two_le_dim hF hex hDdim
  omega

/-- **Base-point-freeness of minimal effective pencils**: over an exact constant field $k$, if
$D \ge 0$ is an effective divisor of minimal pencil degree $\deg(D) = \gamma_k(F)$ and
$z \in L(D) \setminus k$ is any nonconstant section, then $z \ne 0$ and $(z)_\infty = D$. -/
theorem poles_eq_of_mem_riemannRochSpace_of_degree_eq_functionFieldGonality
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD0 : 0 ≤ D)
    (hdeg : Divisor.degree D = functionFieldGonality hF) {z : F} (hzD : z ∈ riemannRochSpace D)
    (hz_nonconst : z ∉ Set.range (algebraMap k F)) :
    ∃ hz0 : z ≠ 0, Divisor.poles hF (Units.mk0 z hz0) = D := by
  have hz_tr : Transcendental k z := fun halg ↦
    hz_nonconst ((hF.isAlgebraic_iff_mem_range_algebraMap hF hex).mp halg)
  refine ⟨hz_tr.ne_zero, ?_⟩
  have hle : Divisor.poles hF (Units.mk0 z hz_tr.ne_zero) ≤ D :=
    (poles_le_iff_mem_riemannRochSpace hF hD0 (Units.mk0 z hz_tr.ne_zero)).mpr hzD
  have hge := functionFieldGonality_le_degree_poles hF (z := Units.mk0 z hz_tr.ne_zero) hz_tr
  have hle_deg := Divisor.degree_le_of_le hle
  exact Divisor.eq_of_le_of_degree_eq hF hle (by omega)

/-- **Exact section dimension $2$ of minimal pencils in the presence of a rational place**: over an
exact constant field $k$, if $F$ admits a $k$-rational place ($\deg(P) = 1$), then every divisor
$D$ of degree $\gamma_k(F)$ with $\ell(D) \ge 2$ satisfies $\ell(D) = 2$ (covering both
$\gamma_k(F) = 1$ via $\ell(D - P) \le 1$ at degree $0$ and $\gamma_k(F) \ge 2$ by minimality of
$\gamma_k(F)$). -/
theorem dim_eq_two_of_degree_eq_functionFieldGonality (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hP : ∃ P : Place k F, P.degree = 1) {D : Divisor k F}
    (hdeg : Divisor.degree D = functionFieldGonality hF) (hdim : 2 ≤ Divisor.dim D) :
    Divisor.dim D = 2 := by
  obtain ⟨P, hPdeg⟩ := hP
  have hsub_dim : Divisor.dim (D - WeilDivisor.ofPoint P) ≤ 1 := by
    by_contra hgt
    have hle := functionFieldGonality_le_degree_of_two_le_dim hF hex
      (D := D - WeilDivisor.ofPoint P) (by omega)
    rw [Divisor.degree_sub, Divisor.degree_ofPoint, hdeg, hPdeg] at hle
    omega
  have hstep := finrank_riemannRochSpace_add_ofPoint_le hF (D - WeilDivisor.ofPoint P) P
    (finiteDimensional_riemannRochSpace hF _)
  rw [sub_add_cancel, ← Divisor.dim_def, ← Divisor.dim_def, hPdeg] at hstep
  omega

/-- **Stichtenoth's genus-zero characterization of gonality $1$**: $\gamma_k(F) = 1$ if and only if
$g(F) = 0$ and $F$ possesses a $k$-rational place ($\deg(P) = 1$). -/
theorem functionFieldGonality_eq_one_iff_genus_eq_zero (hF : IsFunctionField k F) :
    functionFieldGonality hF = 1 ↔ genus k F = 0 ∧ ∃ P : Place k F, P.degree = 1 := by
  rw [functionFieldGonality_eq_one_iff hF]
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ⟨(Place.infty k).map e.symm, by rw [Place.degree_map, Place.degree_infty]⟩⟩
    rw [← genus_ratFunc k]
    exact genus_eq_of_ringEquiv (RingEquiv.refl k) e.symm.toRingEquiv fun c ↦ e.symm.commutes c
  · rintro ⟨hg, P, hP⟩
    exact nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hF hg
      ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint, hP]; rfl⟩

/-- **Pointless genus-zero function fields have gonality $2$**: if $g(F) = 0$ over an exact
constant field $k$ and $F$ has no $k$-rational place, then $\gamma_k(F) = 2$ (witnessed by an
anticanonical effective divisor $B$ of degree $2$ with $\ell(B) \ge 3$). -/
theorem functionFieldGonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (hno : ∀ P : Place k F, P.degree ≠ 1) :
    functionFieldGonality hF = 2 := by
  have hne1 : functionFieldGonality hF ≠ 1 := fun h1 ↦ by
    obtain ⟨_, P, hP⟩ := (functionFieldGonality_eq_one_iff_genus_eq_zero hF).mp h1
    exact hno P hP
  have hge1 := one_le_functionFieldGonality hF
  obtain ⟨B, _, hBdeg, hBdim⟩ := exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero hF hex hg
  have hle2 : (functionFieldGonality hF : ℤ) ≤ 2 :=
    hBdeg ▸ functionFieldGonality_le_degree_of_two_le_dim hF hex (by omega)
  omega

/-- **Positive-genus lower bound**: whenever $g(F) \ge 1$, $\gamma_k(F) \ge 2$. -/
theorem two_le_functionFieldGonality_of_one_le_genus (hF : IsFunctionField k F)
    (hg : 1 ≤ genus k F) :
    2 ≤ functionFieldGonality hF := by
  have hge1 := one_le_functionFieldGonality hF
  have hne1 : functionFieldGonality hF ≠ 1 := fun h1 ↦ by
    obtain ⟨hg0, -⟩ := (functionFieldGonality_eq_one_iff_genus_eq_zero hF).mp h1
    omega
  omega

/-- At any $k$-rational place $P$ ($\deg(P) = 1$), Riemann's inequality gives
$\ell((g + 1)P) \ge 2$. -/
theorem two_le_dim_genus_add_one_smul_ofPoint (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) :
    2 ≤ Divisor.dim (((genus k F + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
  have hR := Divisor.degree_add_one_sub_genus_le_dim hF
    (((genus k F + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P)
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one] at hR
  omega

/-- **Rational-place gonality upper bound**: if $F / k$ has exact constants and admits a
$k$-rational place $P$ ($\deg(P) = 1$), then $\gamma_k(F) \le g(F) + 1$. -/
theorem functionFieldGonality_le_genus_add_one_of_degree_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1) :
    functionFieldGonality hF ≤ genus k F + 1 := by
  have hle := functionFieldGonality_le_degree_of_two_le_dim hF hex
    (two_le_dim_genus_add_one_smul_ofPoint hF hP)
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one] at hle
  exact_mod_cast hle

/-- Every genus-$1$ function field over an exact constant field with a $k$-rational place has
gonality $2$. -/
theorem functionFieldGonality_eq_two_of_genus_eq_one_of_degree_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {P : Place k F} (hP : P.degree = 1) :
    functionFieldGonality hF = 2 := by
  have hlow := two_le_functionFieldGonality_of_one_le_genus hF (by omega)
  have hupp := functionFieldGonality_le_genus_add_one_of_degree_eq_one hF hex hP
  omega

/-- **Unconditional hyperellipticity in genus $2$**: over every exact constant field $k$ (with no
rational-place or perfect-field assumption), every function field of genus $2$ has
$\gamma_k(F) = 2$. -/
theorem functionFieldGonality_eq_two_of_genus_eq_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 2) :
    functionFieldGonality hF = 2 := by
  have hlow := two_le_functionFieldGonality_of_one_le_genus hF (by omega)
  obtain ⟨z, hz, hrank⟩ := exists_transcendental_finrank_adjoin_eq_two_of_genus_eq_two hF hex hg
  have hupp := (functionFieldGonality_le_of_transcendental hF hz).trans hrank.le
  omega

/-- **Unconditional canonical gonality upper bound**: over any exact constant field $k$, whenever
$g(F) \ge 2$ (in particular $g(F) \ge 3$), $\gamma_k(F) \le 2 g(F) - 2$. -/
theorem functionFieldGonality_le_two_mul_genus_sub_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) :
    functionFieldGonality hF ≤ 2 * genus k F - 2 := by
  obtain ⟨K, hK⟩ := exists_isRiemannRochDivisor hF hex
  have hle := functionFieldGonality_le_degree_of_two_le_dim hF hex (D := K)
    (by rw [hK.dim_eq hF hex]; exact hg)
  rw [hK.degree_eq hF hex] at hle
  omega
end ExactConstantField

/-! ### Concrete pointless conic witness over $\mathbb{Q}$ -/
section PointlessConicWitness
/-- The defining quadratic polynomial $Y^2 - (-(X^2 + 1)) \in k(X)[Y]$ of the conic
$x^2 + y^2 + 1 = 0$. -/
noncomputable def pointlessConicPoly (k : Type u) [Field k] : (RatFunc k)[X] :=
  X ^ 2 - C (-(RatFunc.X ^ 2 + 1))

/-- Definitional unfolding of `pointlessConicPoly`. -/
theorem pointlessConicPoly_def (k : Type u) [Field k] :
    pointlessConicPoly k = X ^ 2 - C (-(RatFunc.X ^ 2 + 1)) := rfl

/-- Over any field $k$ in which $a^2 + b^2 + 1 = 0$ has no solution, `pointlessConicPoly k` is
irreducible over $k(X)$. -/
theorem irreducible_pointlessConicPoly {k : Type u} [Field k]
    (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) : Irreducible (pointlessConicPoly k) := by
  rw [pointlessConicPoly_def]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hrel : (RatFunc.X : RatFunc k) ^ 2 + b ^ 2 + 1 = 0 := by linear_combination hb
  exact Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk hrel (Place.infty k)
    (Place.degree_infty k)

/-- The function field $k(x)[y] / (y^2 + x^2 + 1)$ of the conic $x^2 + y^2 + 1 = 0$ over $k$. -/
noncomputable abbrev PointlessConic (k : Type u) [Field k] : Type u :=
  AdjoinRoot (pointlessConicPoly k)

private theorem pointlessConic_rel {k : Type u} [Field k] :
    (algebraMap (RatFunc k) (PointlessConic k) RatFunc.X) ^ 2 +
      (AdjoinRoot.root (pointlessConicPoly k)) ^ 2 + 1 = 0 := by
  have hroot := root_X_pow_sub_C_pow 2 (-(RatFunc.X ^ 2 + 1 : RatFunc k))
  rw [← pointlessConicPoly_def] at hroot
  have hroot' : (AdjoinRoot.root (pointlessConicPoly k)) ^ 2 =
      algebraMap (RatFunc k) (PointlessConic k) (-(RatFunc.X ^ 2 + 1)) := by
    simpa only [AdjoinRoot.algebraMap_eq] using hroot
  rw [map_neg, map_add, map_pow, map_one] at hroot'
  linear_combination hroot'

/-- When `pointlessConicPoly k` is irreducible, `PointlessConic k` is a one-variable algebraic
function field over $k$. -/
theorem isFunctionField_pointlessConic {k : Type u} [Field k]
    [Fact (Irreducible (pointlessConicPoly k))] :
    IsFunctionField k (PointlessConic k) :=
  isFunctionField_of_sq_add_sq_add_one_eq_zero
    (IntermediateField.adjoin_root_eq_top (pointlessConicPoly k)) pointlessConic_rel

/-- Over any field $k$ in which $a^2 + b^2 + 1 \ne 0$ for all $a, b \in k$, `PointlessConic k` has
exact constant field $k$, genus $0$, no $k$-rational place, gonality $2$, and an effective divisor
$B$ of degree $2$ with $\ell(B) \ge 3$. -/
theorem functionFieldGonality_pointlessConic {k : Type u} [Field k]
    [Fact (Irreducible (pointlessConicPoly k))] (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (hF : IsFunctionField k F),
      IsIntegrallyClosedIn k F ∧ genus k F = 0 ∧ (∀ P : Place k F, P.degree ≠ 1) ∧
      functionFieldGonality hF = 2 ∧ (∃ x y : F, x ^ 2 + y ^ 2 + 1 = 0) ∧
      ∃ B : Divisor k F, 0 ≤ B ∧ Divisor.degree B = 2 ∧ 3 ≤ Divisor.dim B := by
  have h2 : (2 : k) ≠ 0 := fun h ↦ hk 1 0 (by linear_combination h)
  have hex : IsIntegrallyClosedIn k (PointlessConic k) :=
    isIntegrallyClosedIn_of_sq_add_sq_add_one_eq_zero h2
      (IntermediateField.adjoin_root_eq_top (pointlessConicPoly k)) pointlessConic_rel
  have hg : genus k (PointlessConic k) = 0 :=
    genus_eq_zero_of_sq_add_sq_add_one_eq_zero h2
      (IntermediateField.adjoin_root_eq_top (pointlessConicPoly k)) pointlessConic_rel
  have hno : ∀ P : Place k (PointlessConic k), P.degree ≠ 1 :=
    Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk pointlessConic_rel
  exact ⟨PointlessConic k, inferInstance, inferInstance, isFunctionField_pointlessConic,
    hex, hg, hno, functionFieldGonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one
      isFunctionField_pointlessConic hex hg hno,
    ⟨algebraMap (RatFunc k) (PointlessConic k) RatFunc.X,
      AdjoinRoot.root (pointlessConicPoly k), pointlessConic_rel⟩,
    exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero isFunctionField_pointlessConic hex hg⟩

/-- Over $\mathbb{Q}$, $Y^2 + X^2 + 1$ is irreducible over $\mathbb{Q}(X)$. -/
instance fact_irreducible_pointlessConicPoly_rat : Fact (Irreducible (pointlessConicPoly ℚ)) :=
  ⟨irreducible_pointlessConicPoly fun _ _ ↦ by positivity⟩

/-- **Concrete pointless conic gonality and non-strict minimal pencil witness over $\mathbb{Q}$**:
the conic $x^2 + y^2 + 1 = 0$ over $\mathbb{Q}$ (`PointlessConic ℚ`) yields a one-variable function
field $F / \mathbb{Q}$ with exact constants $\mathbb{Q}$, genus $0$, no $\mathbb{Q}$-rational
place, gonality $2$, no $\mathbb{Q}$-algebra isomorphism to $\mathbb{Q}(t)$, and an effective
divisor $B$ of minimal degree $\deg(B) = 2$ with $\ell(B) \ge 3$ (showing that the rational-place
hypothesis in `dim_eq_two_of_degree_eq_functionFieldGonality` cannot be dropped). -/
theorem exists_pointlessConic_rat :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ F) (hF : IsFunctionField ℚ F),
      IsIntegrallyClosedIn ℚ F ∧ genus ℚ F = 0 ∧ (∀ P : Place ℚ F, P.degree ≠ 1) ∧
      functionFieldGonality hF = 2 ∧ IsEmpty (F ≃ₐ[ℚ] RatFunc ℚ) ∧
      (∃ x y : F, x ^ 2 + y ^ 2 + 1 = 0) ∧
      ∃ B : Divisor ℚ F, 0 ≤ B ∧ Divisor.degree B = 2 ∧ 3 ≤ Divisor.dim B := by
  obtain ⟨F, _, instAlg, hF, hex, hg, hno, hgon, hxy, hB⟩ :=
    functionFieldGonality_pointlessConic (k := ℚ) fun _ _ ↦ by positivity
  refine ⟨F, inferInstance, instAlg, hF, hex, hg, hno, hgon, ⟨fun e ↦ ?_⟩, hxy, hB⟩
  let e' : @AlgEquiv ℚ F (RatFunc ℚ) Field.toSemifield.toCommSemiring
      Field.toSemifield.toSemiring Field.toSemifield.toSemiring instAlg
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) :=
    @AlgEquiv.ofRingEquiv ℚ F (RatFunc ℚ) Field.toSemifield.toCommSemiring
      Field.toSemifield.toSemiring Field.toSemifield.toSemiring instAlg
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) e.toRingEquiv fun c ↦
      (e.commutes c).trans (congrArg
        (fun inst : Algebra ℚ (RatFunc ℚ) ↦ @algebraMap ℚ (RatFunc ℚ) _ _ inst c)
        (Subsingleton.elim _ _))
  have h1 : functionFieldGonality hF = 1 := (functionFieldGonality_eq_one_iff hF).mpr ⟨e'⟩
  omega
end PointlessConicWitness

/-! ### Castelnuovo–Severi gonality bounds and prime-degree rational subfield uniqueness -/
section CastelnuovoSeveri
section Compositum
variable {k F₁ F₂ F : Type*} [Field k] [Field F₁] [Field F₂] [Field F] [Algebra k F₁] [Algebra k F₂]
  [Algebra k F] [Algebra F₁ F] [Algebra F₂ F] [IsScalarTower k F₁ F] [IsScalarTower k F₂ F]
  [FiniteDimensional F₁ F] [FiniteDimensional F₂ F]
/-- **Castelnuovo–Severi inequality for a genus-zero subfield**: if $F / k$ has exact constants
and a separating element $x$, $g(F_1) = 0$, and $F = F_1 F_2$, then
$g(F) \le [F : F_2] g(F_2) + ([F : F_1] - 1)([F : F_2] - 1)$. -/
theorem genus_le_finrank_mul_genus_add_of_genus_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (hg₁ : genus k F₁ = 0)
    (htop : IntermediateField.adjoin F₁ (Set.range (algebraMap F₂ F)) = ⊤) :
    genus k F ≤ Module.finrank F₂ F * genus k F₂ +
      (Module.finrank F₁ F - 1) * (Module.finrank F₂ F - 1) := by
  have h := genus_le_finrank_mul_genus_add_finrank_mul_genus_add hF hex hx htop
  rwa [hg₁, mul_zero, zero_add] at h

/-- **Castelnuovo–Severi inequality over a perfect constant field** when $g(F_1) = 0$ and
$F = F_1 F_2$: $g(F) \le [F : F_2] g(F_2) + ([F : F_1] - 1)([F : F_2] - 1)$. -/
theorem genus_le_finrank_mul_genus_add_of_genus_eq_zero_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg₁ : genus k F₁ = 0)
    (htop : IntermediateField.adjoin F₁ (Set.range (algebraMap F₂ F)) = ⊤) :
    genus k F ≤ Module.finrank F₂ F * genus k F₂ +
      (Module.finrank F₁ F - 1) * (Module.finrank F₂ F - 1) := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  exact genus_le_finrank_mul_genus_add_of_genus_eq_zero hF hex hx hg₁ htop
end Compositum

section RationalSubfields
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
private theorem adjoin_range_eq_top_of_sup_eq_top {E₁ E₂ : IntermediateField k F}
    (hsup : E₁ ⊔ E₂ = ⊤) :
    IntermediateField.adjoin E₁ (Set.range (algebraMap E₂ F)) = ⊤ := by
  let L : IntermediateField E₁ F := IntermediateField.adjoin E₁ (Set.range (algebraMap E₂ F))
  have hL : L.restrictScalars k = ⊤ := by
    rw [eq_top_iff, ← hsup, sup_le_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [IntermediateField.mem_restrictScalars]; exact L.algebraMap_mem ⟨x, hx⟩
    · rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin E₁ _ ⟨⟨x, hx⟩, rfl⟩
  rw [eq_top_iff]; intro x _
  have hx : x ∈ L.restrictScalars k := by rw [hL]; trivial
  rwa [IntermediateField.mem_restrictScalars] at hx

private theorem eq_of_prime_finrank_of_sup_ne_top {p : ℕ} (hp : p.Prime)
    {E₁ E₂ : IntermediateField k F} (hd₁ : Module.finrank E₁ F = p)
    (hd₂ : Module.finrank E₂ F = p) (hne : E₁ ⊔ E₂ ≠ ⊤) : E₁ = E₂ := by
  have : FiniteDimensional E₁ F := Module.finite_of_finrank_pos (hd₁ ▸ hp.pos)
  have : FiniteDimensional E₂ F := Module.finite_of_finrank_pos (hd₂ ▸ hp.pos)
  have hdvd : Module.finrank (↥(E₁ ⊔ E₂)) F ∣ p :=
    hd₁ ▸ IntermediateField.finrank_dvd_of_le_left le_sup_left
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact absurd (IntermediateField.finrank_eq_one_iff_eq_top.mp h1) hne
  · exact (IntermediateField.eq_of_le_of_finrank_eq' le_sup_left (hd₁.trans hp'.symm)).trans
      (IntermediateField.eq_of_le_of_finrank_eq' le_sup_right (hd₂.trans hp'.symm)).symm

/-- **Castelnuovo–Severi bound for a rational subfield $k(z)$**: if $F / k$ has exact constants
and a separating element $x$, $z \in F$ is transcendental over $k$, and $F = k(z) F_2$ with
$[F : F_2] < \infty$, then $g(F) \le [F : F_2] g(F_2) + ([F : k(z)] - 1)([F : F_2] - 1)$. -/
theorem genus_le_finrank_adjoin_mul_genus_add {F₂ : Type*} [Field F₂] [Algebra k F₂]
    [Algebra F₂ F] [IsScalarTower k F₂ F] [FiniteDimensional F₂ F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] {z : F} (hz : Transcendental k z)
    (htop : IntermediateField.adjoin k⟮z⟯ (Set.range (algebraMap F₂ F)) = ⊤) :
    genus k F ≤ Module.finrank F₂ F * genus k F₂ +
      (Module.finrank k⟮z⟯ F - 1) * (Module.finrank F₂ F - 1) := by
  have : FiniteDimensional k⟮z⟯ F := hF.finiteDimensional_adjoin hz
  exact genus_le_finrank_mul_genus_add_of_genus_eq_zero hF hex hx
    genus_adjoin_simple_eq_zero htop

/-- **Product-map genus bound for two rational subfields**: if $F / k$ has exact constants and
$z_1, z_2 \in F$ are transcendental over $k$ with $F = k(z_1)(z_2)$, then
$g(F) \le ([F : k(z_1)] - 1)([F : k(z_2)] - 1)$ (unconditionally without a separating element, via
Riemann's inequality on $F = k(z_1, z_2)$). -/
theorem genus_le_finrank_adjoin_sub_one_mul_of_adjoin_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {z₁ z₂ : F} (hz₁ : Transcendental k z₁)
    (hz₂ : Transcendental k z₂)
    (htop : IntermediateField.adjoin k⟮z₁⟯ (Set.range (algebraMap k⟮z₂⟯ F)) = ⊤) :
    genus k F ≤ (Module.finrank k⟮z₁⟯ F - 1) * (Module.finrank k⟮z₂⟯ F - 1) := by
  have hz₂_mem : Set.range (algebraMap k⟮z₂⟯ F) ⊆ (k⟮z₁⟯⟮z₂⟯ : Set F) := by
    rintro _ ⟨u, rfl⟩
    have hu : (u : F) ∈ (k⟮z₁⟯⟮z₂⟯).restrictScalars k := by
      rw [IntermediateField.adjoin_simple_adjoin_simple]
      exact IntermediateField.adjoin.mono k {z₂} {z₁, z₂}
        (fun _ hx ↦ Set.mem_insert_of_mem z₁ hx) u.2
    exact hu
  have htop' : k⟮z₁⟯⟮z₂⟯ = ⊤ := top_unique (htop ▸ IntermediateField.adjoin_le_iff.mpr hz₂_mem)
  have h12 : k⟮z₁, z₂⟯ = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, htop',
      IntermediateField.restrictScalars_top]
  exact genus_le_finrank_sub_one_mul_finrank_sub_one hF hex hz₁ hz₂ h12

/-- **Non-generation by two low-degree genus-zero subfields**: if $F / k$ has exact constants and
a separating element $x$, and $(d - 1)^2 < g(F)$, then any two intermediate fields
$E_1, E_2 : \mathrm{IntermediateField}\; k\; F$ of genus $0$ over which $F$ is finite of degrees
$[F : E_1] \le d$ and $[F : E_2] \le d$ satisfy $E_1 \sqcup E_2 \ne \top$. -/
theorem sup_ne_top_of_sq_lt_genus (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] {d : ℕ}
    (hg : (d - 1) ^ 2 < genus k F) {E₁ E₂ : IntermediateField k F}
    [FiniteDimensional E₁ F] [FiniteDimensional E₂ F]
    (hg₁ : genus k E₁ = 0) (hg₂ : genus k E₂ = 0)
    (hd₁ : Module.finrank E₁ F ≤ d) (hd₂ : Module.finrank E₂ F ≤ d) :
    E₁ ⊔ E₂ ≠ ⊤ := fun hsup ↦ by
  have hle := genus_le_finrank_mul_genus_add_of_genus_eq_zero hF hex hx hg₁
    (adjoin_range_eq_top_of_sup_eq_top hsup)
  rw [hg₂, mul_zero, zero_add] at hle
  have hmul : (Module.finrank E₁ F - 1) * (Module.finrank E₂ F - 1) ≤ (d - 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (Nat.sub_le_sub_right hd₁ 1) (Nat.sub_le_sub_right hd₂ 1)
  omega

/-- **Non-generation by two low-degree genus-zero subfields over a perfect field**: if
$(d - 1)^2 < g(F)$ over a perfect exact constant field $k$, then any two genus-$0$ intermediate
fields $E_1, E_2$ with $[F : E_1] \le d$ and $[F : E_2] \le d$ satisfy $E_1 \sqcup E_2 \ne \top$.
-/
theorem sup_ne_top_of_sq_lt_genus_of_perfectField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {d : ℕ} (hg : (d - 1) ^ 2 < genus k F)
    {E₁ E₂ : IntermediateField k F} [FiniteDimensional E₁ F] [FiniteDimensional E₂ F]
    (hg₁ : genus k E₁ = 0) (hg₂ : genus k E₂ = 0)
    (hd₁ : Module.finrank E₁ F ≤ d) (hd₂ : Module.finrank E₂ F ≤ d) :
    E₁ ⊔ E₂ ≠ ⊤ := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  exact sup_ne_top_of_sq_lt_genus hF hex hx hg hg₁ hg₂ hd₁ hd₂

/-- **Castelnuovo–Severi uniqueness of prime-degree genus-$0$ subfields**: over a perfect exact
constant field $k$, if $p$ is prime and $(p - 1)^2 < g(F)$, then $F$ admits at most one
intermediate field $E : \mathrm{IntermediateField}\; k\; F$ of genus $0$ with $[F : E] = p$. -/
theorem eq_of_genus_eq_zero_of_finrank_eq_prime [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {p : ℕ} (hp : p.Prime) (hg : (p - 1) ^ 2 < genus k F)
    {E₁ E₂ : IntermediateField k F} (hg₁ : genus k E₁ = 0) (hg₂ : genus k E₂ = 0)
    (hd₁ : Module.finrank E₁ F = p) (hd₂ : Module.finrank E₂ F = p) :
    E₁ = E₂ := by
  have : FiniteDimensional E₁ F := Module.finite_of_finrank_pos (hd₁ ▸ hp.pos)
  have : FiniteDimensional E₂ F := Module.finite_of_finrank_pos (hd₂ ▸ hp.pos)
  exact eq_of_prime_finrank_of_sup_ne_top hp hd₁ hd₂
    (sup_ne_top_of_sq_lt_genus_of_perfectField hF hex hg hg₁ hg₂ hd₁.le hd₂.le)

/-- **Uniqueness of prime-degree rational subfields $k(z)$** (with no perfect-field hypothesis, via
Riemann's inequality on $k(z_1, z_2)$): over any exact constant field $k$, if $p$ is prime and
$(p - 1)^2 < g(F)$, then any two transcendental elements $z_1, z_2 \in F$ with
$[F : k(z_1)] = [F : k(z_2)] = p$ generate the same rational subfield $k(z_1) = k(z_2)$. -/
theorem adjoin_eq_adjoin_of_finrank_eq_prime (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {p : ℕ} (hp : p.Prime) (hg : (p - 1) ^ 2 < genus k F)
    {z₁ z₂ : F} (hz₁ : Transcendental k z₁) (hz₂ : Transcendental k z₂)
    (hd₁ : Module.finrank k⟮z₁⟯ F = p) (hd₂ : Module.finrank k⟮z₂⟯ F = p) :
    k⟮z₁⟯ = k⟮z₂⟯ :=
  eq_of_prime_finrank_of_sup_ne_top hp hd₁ hd₂ fun hsup ↦ by
    have hle := genus_le_finrank_adjoin_sub_one_mul_of_adjoin_eq_top hF hex hz₁ hz₂
      (adjoin_range_eq_top_of_sup_eq_top hsup)
    rw [hd₁, hd₂, ← sq] at hle; omega
end RationalSubfields
end CastelnuovoSeveri
end TauCeti
end FunctionFieldGonality

/-! ### Curve gonality on `RegularProperCurveCat k`, Brill–Noether $W^1_d(X)$, and witnesses -/
section CurveGonality
namespace TauCeti.AlgebraicGeometry
namespace RegularProperCurveCat
section ArbitraryField
variable {k : Type u} [Field k]
variable (k) in
private theorem ratFunc_adjoin_X_eq_top :
    k⟮(RatFunc.X : RatFunc k)⟯ = (⊤ : IntermediateField k (RatFunc k)) := by
  have hdeg := Divisor.degree_poles (IsFunctionField.ratFunc k)
    (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) RatFunc.transcendental_X
  rw [Divisor.poles_X, Divisor.degree_ofPoint, Place.degree_infty, Units.val_mk0] at hdeg
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast hdeg.symm)

variable (k) in
private noncomputable def projectiveLineCurveFunctionFieldEquiv :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField ≃ₐ[k]
      RatFunc k :=
  projectiveLine.functionFieldEquiv k

/-- Every transcendental element $z \in k(X)$ induces a dominant $k$-morphism
$f : X \longrightarrow \mathbb{P}^1_k$ of degree $\deg(f) = [k(X) : k(z)]$. -/
theorem exists_hom_projectiveLineCurve_of_transcendental (X : RegularProperCurveCat k)
    {z : X.toScheme.functionField} (hz : Transcendental k z) :
    ∃ f : X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k,
      PaperLib.AlgebraicGeometry.Curves.Hom.degree f =
        Module.finrank k⟮z⟯ X.toScheme.functionField := by
  let eP := projectiveLineCurveFunctionFieldEquiv k
  let φ : (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField →ₐ[k]
      X.toScheme.functionField :=
    (k⟮z⟯.val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom).comp eP.toAlgHom
  refine ⟨homOfAlgHom φ, ?_⟩
  rw [PaperLib.AlgebraicGeometry.Curves.Hom.degree_def, functionFieldAlgHom_homOfAlgHom]
  have hrange : φ.fieldRange = k⟮z⟯ := by
    ext y; constructor
    · rintro ⟨w, rfl⟩; exact ((RatFunc.algEquivOfTranscendental z hz) (eP w)).2
    · intro hy
      refine ⟨eP.symm ((RatFunc.algEquivOfTranscendental z hz).symm ⟨y, hy⟩), ?_⟩
      change (k⟮z⟯.val ((RatFunc.algEquivOfTranscendental z hz)
        (eP (eP.symm ((RatFunc.algEquivOfTranscendental z hz).symm ⟨y, hy⟩))))) = y
      rw [eP.apply_symm_apply, (RatFunc.algEquivOfTranscendental z hz).apply_symm_apply]; rfl
  rw [hrange]

/-- Every dominant $k$-morphism $f : X \longrightarrow \mathbb{P}^1_k$ pulls back the coordinate of
$\mathbb{P}^1_k$ to a transcendental element $z \in k(X)$ with $\deg(f) = [k(X) : k(z)]$. -/
theorem exists_transcendental_of_hom_projectiveLineCurve {X : RegularProperCurveCat k}
    (f : X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) :
    ∃ z : X.toScheme.functionField, Transcendental k z ∧
      PaperLib.AlgebraicGeometry.Curves.Hom.degree f =
        Module.finrank k⟮z⟯ X.toScheme.functionField := by
  let eP := projectiveLineCurveFunctionFieldEquiv k
  let φ := f.hom.functionFieldAlgHom k
  let x₀ := eP.symm RatFunc.X
  let z := φ x₀
  have hx₀ : Transcendental k x₀ := fun h ↦ RatFunc.transcendental_X <| by
    have h' : IsAlgebraic k (eP x₀) := h.algHom eP.toAlgHom
    rwa [show eP x₀ = RatFunc.X from eP.apply_symm_apply RatFunc.X] at h'
  refine ⟨z, fun h ↦ hx₀ ((isAlgebraic_algHom_iff φ φ.injective).mp h), ?_⟩
  rw [PaperLib.AlgebraicGeometry.Curves.Hom.degree_def]
  have hrange : φ.fieldRange = k⟮z⟯ := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      have hw : eP w ∈ k⟮(RatFunc.X : RatFunc k)⟯ :=
        ratFunc_adjoin_X_eq_top k ▸ IntermediateField.mem_top
      let ψ : RatFunc k →ₐ[k] X.toScheme.functionField := φ.comp eP.symm.toAlgHom
      have hmap : IntermediateField.map ψ k⟮(RatFunc.X : RatFunc k)⟯ = k⟮z⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
      rw [← hmap]
      exact ⟨eP w, hw, by change φ (eP.symm (eP w)) = φ w; rw [eP.symm_apply_apply]⟩
    · exact IntermediateField.adjoin_simple_le_iff.mpr ⟨x₀, rfl⟩
  rw [hrange]

/-- Every regular proper curve $X$ over $k$ admits a dominant $k$-morphism to $\mathbb{P}^1_k$. -/
instance nonempty_hom_projectiveLineCurve (X : RegularProperCurveCat k) :
    Nonempty (X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) := by
  obtain ⟨z, hz⟩ :=
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField X).exists_transcendental
  obtain ⟨f, _⟩ := X.exists_hom_projectiveLineCurve_of_transcendental hz
  exact ⟨f⟩

/-- The **curve gonality** $\gamma_k(X) \in \mathbb{N}$ of a regular proper curve $X$ over $k$: the
minimum function-field degree $\deg(f) \ge 1$ among all dominant $k$-morphisms
$f : X \longrightarrow \mathbb{P}^1_k$, defined via `sInf` on the nonempty range of `Hom.degree`. -/
noncomputable def gonality (X : RegularProperCurveCat k) : ℕ :=
  sInf (Set.range fun f : (X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) ↦
    PaperLib.AlgebraicGeometry.Curves.Hom.degree f)

/-- Definitional unfolding of `gonality`. -/
theorem gonality_def (X : RegularProperCurveCat k) :
    X.gonality =
      sInf (Set.range fun f : (X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) ↦
        PaperLib.AlgebraicGeometry.Curves.Hom.degree f) := rfl

/-- Attainment of `gonality`: there exists a dominant $k$-morphism
$f : X \longrightarrow \mathbb{P}^1_k$ with $\deg(f) = \gamma_k(X)$. -/
theorem exists_hom_projectiveLineCurve_degree_eq_gonality (X : RegularProperCurveCat k) :
    ∃ f : X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k,
      PaperLib.AlgebraicGeometry.Curves.Hom.degree f = X.gonality :=
  Nat.sInf_mem (Set.range_nonempty fun f :
    (X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) ↦
    PaperLib.AlgebraicGeometry.Curves.Hom.degree f)

/-- Lower-bound property of `gonality`: for every dominant $k$-morphism
$f : X \longrightarrow \mathbb{P}^1_k$, $\gamma_k(X) \le \deg(f)$. -/
theorem gonality_le_degree {X : RegularProperCurveCat k}
    (f : X ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) :
    X.gonality ≤ PaperLib.AlgebraicGeometry.Curves.Hom.degree f :=
  Nat.sInf_le ⟨f, rfl⟩

/-- Positivity of curve gonality: $\gamma_k(X) \ge 1$. -/
theorem one_le_gonality (X : RegularProperCurveCat k) : 1 ≤ X.gonality := by
  obtain ⟨f, hf⟩ := X.exists_hom_projectiveLineCurve_degree_eq_gonality
  exact hf ▸ PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos f

/-- **Curve–field gonality agreement**: for every regular proper curve $X$ over $k$,
$\gamma_k(X) = \gamma_k(k(X))$. -/
theorem gonality_eq_functionFieldGonality (X : RegularProperCurveCat k) :
    X.gonality =
      TauCeti.functionFieldGonality (PaperLib.AlgebraicGeometry.Curves.isFunctionField X) := by
  apply le_antisymm
  · obtain ⟨z, hz, _, hrank⟩ :=
      TauCeti.exists_transcendental_degree_poles_eq_functionFieldGonality
        (PaperLib.AlgebraicGeometry.Curves.isFunctionField X)
    obtain ⟨f, hf⟩ := X.exists_hom_projectiveLineCurve_of_transcendental hz
    exact (gonality_le_degree f).trans (hf.trans hrank).le
  · obtain ⟨f, hf⟩ := X.exists_hom_projectiveLineCurve_degree_eq_gonality
    obtain ⟨z, hz, hdeg⟩ := exists_transcendental_of_hom_projectiveLineCurve f
    exact (TauCeti.functionFieldGonality_le_of_transcendental
      (PaperLib.AlgebraicGeometry.Curves.isFunctionField X) hz).trans
      (hdeg.symm.trans hf).le

/-- Congruence of curve gonality across isomorphisms in `RegularProperCurveCat k`. -/
theorem gonality_congr {X Y : RegularProperCurveCat k} (e : X ≅ Y) :
    X.gonality = Y.gonality := by
  have aux : ∀ {A B : RegularProperCurveCat k} (i : A ≅ B), A.gonality ≤ B.gonality := by
    intro A B i
    obtain ⟨f, hf⟩ := B.exists_hom_projectiveLineCurve_degree_eq_gonality
    calc A.gonality ≤ PaperLib.AlgebraicGeometry.Curves.Hom.degree (i.hom ≫ f) :=
          gonality_le_degree (i.hom ≫ f)
      _ = PaperLib.AlgebraicGeometry.Curves.Hom.degree i.hom *
            PaperLib.AlgebraicGeometry.Curves.Hom.degree f :=
          PaperLib.AlgebraicGeometry.Curves.Hom.degree_comp i.hom f
      _ = B.gonality := by rw [PaperLib.AlgebraicGeometry.Curves.Hom.degree_iso i, one_mul, hf]
  exact le_antisymm (aux e) (aux e.symm)

variable (k) in
/-- Over any field $k$, the projective line $\mathbb{P}^1_k$ has gonality $1$. -/
@[simp, grind =] theorem gonality_projectiveLineCurve :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).gonality = 1 :=
  le_antisymm
    ((gonality_le_degree (𝟙 (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k))).trans_eq
      (PaperLib.AlgebraicGeometry.Curves.Hom.degree_id
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k)))
    (one_le_gonality (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k))

/-- **Curve gonality-$1$ criterion**: $\gamma_k(X) = 1$ if and only if $X$ is isomorphic to
$\mathbb{P}^1_k$ in `RegularProperCurveCat k`. -/
theorem gonality_eq_one_iff_nonempty_iso_projectiveLineCurve (X : RegularProperCurveCat k) :
    X.gonality = 1 ↔
      Nonempty (X ≅ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k) := by
  constructor
  · intro h1
    obtain ⟨f, hf⟩ := X.exists_hom_projectiveLineCurve_degree_eq_gonality
    have : IsIso f := (PaperLib.AlgebraicGeometry.Curves.Hom.isIso_iff_degree_eq_one f).mpr
      (hf.trans h1)
    exact ⟨asIso f⟩
  · rintro ⟨e⟩; rw [gonality_congr e, gonality_projectiveLineCurve]
end ArbitraryField

section ExactConstantField
variable {k : Type u} [Field k]
/-- **Invertible-sheaf Brill–Noether characterization of curve gonality**: on a regular proper
curve $X$ over $k$ with $k$ integrally closed in $k(X)$, the set of degrees $d \in \mathbb{N}$ for
which $W^1_d(X)$ is nonempty (`∃ L : InvertibleSheaf X.toScheme, L.InBrillNoetherLocus k 1 d`) is
nonempty and its infimum equals $\gamma_k(X)$. -/
theorem gonality_eq_sInf_inBrillNoetherLocus (X : RegularProperCurveCat k)
    (hk : IsIntegrallyClosedIn k X.toScheme.functionField) :
    {d : ℕ | ∃ L : InvertibleSheaf X.toScheme, L.InBrillNoetherLocus k 1 (d : ℤ)}.Nonempty ∧
      X.gonality =
        sInf {d : ℕ | ∃ L : InvertibleSheaf X.toScheme, L.InBrillNoetherLocus k 1 (d : ℤ)} := by
  have hdiv := TauCeti.functionFieldGonality_eq_sInf_divisor
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField X) hk
  have hset : {d : ℕ | ∃ L : InvertibleSheaf X.toScheme, L.InBrillNoetherLocus k 1 (d : ℤ)} =
      {d : ℕ | ∃ D : Divisor k X.toScheme.functionField,
        Divisor.degree D = (d : ℤ) ∧ 2 ≤ Divisor.dim D} := by
    ext d; constructor
    · rintro ⟨L, hL⟩
      rw [InvertibleSheaf.inBrillNoetherLocus_iff] at hL
      obtain ⟨D, ⟨eD⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) L
      refine ⟨PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor X D, ?_, ?_⟩
      · rw [PaperLib.AlgebraicGeometry.Curves.degree_equivFunctionFieldDivisor X,
          ← InvertibleSheaf.eulerDegree_eq_relativeDegree k
            (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) eD, hL.1]
      · rw [PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor_def X,
          ← SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim
            (PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence X)
            (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X),
          ← Scheme.Modules.finrank_cohomology_congr k eD 0]
        exact hL.2
    · rintro ⟨D, hDdeg, hDdim⟩
      let E : SchemeWeilDivisor X.toScheme :=
        (PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor X).symm D
      let L : InvertibleSheaf X.toScheme :=
        SchemeWeilDivisor.toInvertibleSheaf
          (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) E
      have hobj : L.obj ≅ SchemeWeilDivisor.sheaf E :=
        eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj
          (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) E)
      refine ⟨L, (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨?_, ?_⟩⟩
      · rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k
            (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) hobj,
          PaperLib.AlgebraicGeometry.Curves.relativeDegree_equivFunctionFieldDivisor_symm X,
          hDdeg]
      · rw [Scheme.Modules.finrank_cohomology_congr k hobj 0,
          SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim
            (PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence X)
            (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X),
          ← PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor_def X,
          AddEquiv.apply_symm_apply]
        exact hDdim
  rw [X.gonality_eq_functionFieldGonality, hset]
  exact hdiv

/-- **Strict Brill–Noether membership of minimal pencils on curves with a rational place**: if $X$
is a regular proper curve over $k$ with exact constant field and a $k$-rational place, then every
invertible sheaf $L \in W^1_{\gamma_k(X)}(X)$ lies in the strict locus
$W^{1,\circ}_{\gamma_k(X)}(X)$. -/
theorem inStrictBrillNoetherLocus_of_inBrillNoetherLocus_gonality (X : RegularProperCurveCat k)
    (hk : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hP : ∃ P : Place k X.toScheme.functionField, P.degree = 1)
    {L : InvertibleSheaf X.toScheme} (hL : L.InBrillNoetherLocus k 1 (X.gonality : ℤ)) :
    L.InStrictBrillNoetherLocus k 1 (X.gonality : ℤ) := by
  rw [InvertibleSheaf.inBrillNoetherLocus_iff] at hL
  rw [InvertibleSheaf.inStrictBrillNoetherLocus_iff]
  obtain ⟨D, ⟨eD⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf
    (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) L
  have hdeg : Divisor.degree (PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor X D) =
      X.gonality := by
    rw [PaperLib.AlgebraicGeometry.Curves.degree_equivFunctionFieldDivisor X,
      ← InvertibleSheaf.eulerDegree_eq_relativeDegree k
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X) eD, hL.1]
  have hdim_eq : Module.finrank k (Scheme.Modules.Cohomology L.obj 0) =
      Divisor.dim (PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor X D) := by
    rw [Scheme.Modules.finrank_cohomology_congr k eD 0,
      SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim
        (PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence X)
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one X),
      ← PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor_def X]
  rw [X.gonality_eq_functionFieldGonality] at hdeg
  exact ⟨hL.1, hdim_eq.trans (TauCeti.dim_eq_two_of_degree_eq_functionFieldGonality
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField X) hk hP hdeg (hdim_eq ▸ hL.2))⟩
end ExactConstantField

/-! ### Concrete gonality witnesses on hyperelliptic septic and Klein quartic curves -/
/-- The smooth Klein quartic over $\mathbb{Q}$ ($g = 3$) has curve gonality satisfying
$2 \le \gamma_{\mathbb{Q}}(C_{\mathrm{Klein}}) \le 4$. -/
theorem gonality_bounds_kleinQuarticCurveRat :
    2 ≤ PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat.gonality ∧
      PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat.gonality ≤ 4 := by
  have hk := PaperLib.AlgebraicGeometry.Curves.isIntegrallyClosedIn_kleinQuarticCurveRat
  have hg : TauCeti.genus ℚ
      PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat.toScheme.functionField = 3 := by
    rw [← PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField
      PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat hk,
      PaperLib.AlgebraicGeometry.Curves.genus_kleinQuarticCurveRat]
  rw [PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat.gonality_eq_functionFieldGonality]
  refine ⟨TauCeti.two_le_functionFieldGonality_of_one_le_genus
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField
      PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat) (by omega), ?_⟩
  have hupp := TauCeti.functionFieldGonality_le_two_mul_genus_sub_two
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField
      PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat) hk (by omega)
  omega
end RegularProperCurveCat
/-- Away from characteristics $2$ and $7$, the genus-$3$ hyperelliptic function field
$y^2 = x^7 - 1$ (`HyperellipticSeptic k`) has exact gonality $2$. -/
theorem functionFieldGonality_hyperellipticSeptic {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    TauCeti.functionFieldGonality (isFunctionField_hyperellipticSeptic k) = 2 := by
  have : (hyperellipticSepticCurve k).IsCurveOver k :=
    twoChartModel.isCurveOver (hF := isFunctionField_hyperellipticSeptic k)
      (hx := hyperellipticSepticCoordX_ne_zero k) (transcendental_hyperellipticSepticCoordX k)
  let Crv : RegularProperCurveCat k := RegularProperCurveCat.of (hyperellipticSepticCurve k)
  have hodd : Odd (X ^ 7 - C 1 : k[X]).natDegree := by rw [natDegree_X_pow_sub_C]; decide
  have hkC : IsIntegrallyClosedIn k Crv.toScheme.functionField :=
    twoChartModel.isIntegrallyClosedIn_functionField (transcendental_hyperellipticSepticCoordX k)
      (isIntegrallyClosedIn_of_sq_eq_of_odd hodd
        (IntermediateField.adjoin_root_eq_top (septicCurvePoly k))
        (by
          have hroot := root_X_pow_sub_C_pow 2 (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1))
          rw [← septicCurvePoly_def] at hroot
          simpa only [AdjoinRoot.algebraMap_eq] using hroot))
  obtain ⟨_, hdeg, hh0, hh1, _, _⟩ := isCliffordContributing_hyperellipticSepticPencilSheaf k
    h2 h7
  have hgC : TauCeti.genus k Crv.toScheme.functionField = 3 := by
    have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hkC
      (hyperellipticSepticPencilSheaf k)
    rw [hdeg, hh0, hh1,
      PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField Crv hkC] at hrr
    omega
  have hlow : 2 ≤ Crv.gonality := by
    rw [Crv.gonality_eq_functionFieldGonality]
    exact TauCeti.two_le_functionFieldGonality_of_one_le_genus
      (PaperLib.AlgebraicGeometry.Curves.isFunctionField Crv) (by omega)
  have hmem : 2 ∈ {d : ℕ | ∃ L : InvertibleSheaf Crv.toScheme,
      L.InBrillNoetherLocus k 1 (d : ℤ)} :=
    ⟨hyperellipticSepticPencilSheaf k,
      (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨hdeg, by rw [← InvertibleSheaf.h0_def, hh0]⟩⟩
  have hCgon : Crv.gonality = 2 := le_antisymm
    (by rw [(Crv.gonality_eq_sInf_inBrillNoetherLocus hkC).2]; exact Nat.sInf_le hmem) hlow
  have hcongr := TauCeti.functionFieldGonality_congr
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField Crv)
    (isFunctionField_hyperellipticSeptic k)
    (twoChartModel.functionFieldEquiv (transcendental_hyperellipticSepticCoordX k))
  rw [← hcongr, ← Crv.gonality_eq_functionFieldGonality, hCgon]

/-- Over $\mathbb{Q}$, the genus-$3$ hyperelliptic function field $y^2 = x^7 - 1$ has gonality $2$.
-/
theorem functionFieldGonality_hyperellipticSeptic_rat :
    TauCeti.functionFieldGonality (isFunctionField_hyperellipticSeptic ℚ) = 2 :=
  functionFieldGonality_hyperellipticSeptic (k := ℚ) (by norm_num) (by norm_num)
end TauCeti.AlgebraicGeometry
end CurveGonality
