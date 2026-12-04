module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.GonalityLocus
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.PicardSlope
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BrillNoetherExistence
import PaperLib.AlgebraicGeometry.ModuliCurveK3.GiesekerPetriDescent

/-!
# Brill--Noether--Petri Existence & Generality and Hurwitz Admissible-Cover Excision

standard Lean axioms Hurwitz Brill--Noether residual numerics, Chow excision and pointed-cone
bigness lifting
theorems, genus-$0$ `RatFunc` and genus-$3$ `HyperellipticSeptic` base cases and sharpness
witnesses, and the (under standard Lean axioms) Brill--Noether existence and Gieseker--Petri
generality theorem
with its proved corollaries:

1. **standard Lean axioms Hurwitz Brill--Noether Residual Numerics & Low-Genus Witnesses**:
   - Exact evaluations at odd genus $g = 2k - 1$ ($k \ge 3$) for the three Hurwitz residual
     secant-failure families:
     - `brillNoetherNumber_hurwitz_gonality_sub_one`: $\rho(2k - 1, 1, k - 1) = -3$,
     - `brillNoetherNumber_hurwitz_secant_k_add_one`: $\rho(2k - 1, 2, k + 1) = -(k + 1) \le -4$,
     - `brillNoetherNumber_hurwitz_secant_k_add_two`: $\rho(2k - 1, 3, k + 2) = -(2k + 1) \le -7$.
   - Downward rank monotonicity of Brill--Noether nonnegativity
     (`brillNoetherNumber_nonneg_of_le_rank`), expected gonality codimension evaluations
     (`expectedGonalityCodim_hurwitz_odd_genus`, `expectedGonalityCodim_genus_four_base_cases`,
     `exists_expected_brillNoether_codim_model`), and low-genus / nonspecial-bound sharpness
     witnesses (`brillNoether_codim_hypotheses_sharp_low_genus`,
     `brillNoether_codim_nonspecial_bound_sharp`).
2. **standard Lean axioms Chow Excision, Pointed-Cone Lifting, and Sharpness Counterexamples**:
   - Pointed-cone non-vanishing of big classes (`isBigOn_ne_zero_of_pointed`), pullback bigness
     of $\sigma^*(7\lambda - \delta_0)$ and $7\sigma^*(\lambda) - [\overline{D}_0]$
     (`hurwitz_pullSigma_seven_lambda_sub_deltaZero_isBigOn`), and nonzero excision lifting
     (`hurwitz_excision_lift_isBigOn_ne_zero`).
   - Explicit `ℚ⁴ → ℚ³` Chow excision and tautological twist-elimination models (at $k = 4$,
     $k = 12$, and every $k \ge 4$) realizing the GRR and KKZ/vdGK equations and
     `exists_compactType_perturbation_isBigOn`, together with sharpness counterexamples when
     $c < 0$, $c = 0$, and $\ker(\mathrm{res}) \not\subseteq \mathrm{Span}_{\mathbb{Q}}(D)$.
3. **standard Lean axioms Brill--Noether & Gieseker--Petri Function-Field Base Cases and
   Sharpness**:
   - Genus-$0$ base cases on `RatFunc k`: `brillNoether_existence_ratFunc` ($\rho(0, r, d) \ge 0$
     implies existence of a $g^r_d$) and `giesekerPetri_ratFunc` (injectivity of
     `TauCeti.Divisor.petriMap D K` for every canonical divisor `K` and divisor `D`).
   - Sharpness witnesses: `not_brillNoether_existence_ratFunc_of_neg` (no $g^r_d$ on `RatFunc k`
     when $\rho(0, r, d) < 0$) and `not_injective_petriMap_hyperellipticSeptic` (failure of
     Petri-map injectivity on the genus-$3$ hyperelliptic function field `HyperellipticSeptic k`
     away from characteristics $2$ and $7$).
4. **standard Lean axioms Brill--Noether Existence & Gieseker--Petri Generality
   (`brillNoether_petri_existence_and_generality`)**:
   Kempf (1971), Kleiman--Laksov (1972), Griffiths--Harris (1980), Gieseker (1982), and
   Eisenbud--Harris (1983): over an algebraically closed field `k`, every one-variable function
   field `F / k` admits a $g^r_d$ whenever $\rho(g, r, d) \ge 0$, and for every genus `g : ℕ`
   there exists a genus-$g$ function field `F / k` whose Petri map `petriMap D K` is injective
   for every Riemann--Roch canonical divisor `K` and divisor `D`. The proved consequence
   `giesekerPetri_brillNoether_and_hurwitz_gonality`
   derives Brill--Noether generality, general gonality $\lfloor (g + 3) / 2 \rfloor$, and odd-genus
   Hurwitz residual series exclusion ($g = 2m - 1$, $m \ge 3$: exact gonality $m + 1$ with no
   $g^1_m$, $g^1_{m-1}$, $g^2_{m+1}$, or $g^3_{m+2}$).

## Main declarations

* `AlgebraicGeometry.brillNoetherNumber_hurwitz_gonality_sub_one`,
  `AlgebraicGeometry.brillNoetherNumber_hurwitz_secant_k_add_one`,
  `AlgebraicGeometry.brillNoetherNumber_hurwitz_secant_k_add_two`,
  `AlgebraicGeometry.brillNoetherNumber_nonneg_of_le_rank`,
  `AlgebraicGeometry.expectedGonalityCodim_hurwitz_odd_genus`,
  `AlgebraicGeometry.expectedGonalityCodim_genus_four_base_cases`,
  `AlgebraicGeometry.exists_expected_brillNoether_codim_model`,
  `AlgebraicGeometry.brillNoether_codim_hypotheses_sharp_low_genus`,
  `AlgebraicGeometry.brillNoether_codim_nonspecial_bound_sharp`
* `AlgebraicGeometry.isBigOn_ne_zero_of_pointed`,
  `AlgebraicGeometry.hurwitz_pullSigma_seven_lambda_sub_deltaZero_isBigOn`,
  `AlgebraicGeometry.hurwitz_excision_lift_isBigOn_ne_zero`,
  `AlgebraicGeometry.hurwitz_excision_model_four_and_twelve`,
  `AlgebraicGeometry.hurwitz_weightedChern_canonical_decomp_four_and_twelve`,
  `AlgebraicGeometry.hurwitz_excision_lifting_fails_of_neg_scale`,
  `AlgebraicGeometry.hurwitz_excision_lifting_fails_of_zero_scale`,
  `AlgebraicGeometry.hurwitz_excision_lifting_fails_of_ker_not_subset_span`
* `AlgebraicGeometry.brillNoether_existence_ratFunc`,
  `AlgebraicGeometry.giesekerPetri_ratFunc`,
  `AlgebraicGeometry.not_brillNoether_existence_ratFunc_of_neg`,
  `AlgebraicGeometry.not_injective_petriMap_hyperellipticSeptic`
* `AlgebraicGeometry.brillNoether_petri_existence_and_generality`,
  `AlgebraicGeometry.giesekerPetri_brillNoether_and_hurwitz_gonality`
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-! ### 1. standard Lean axioms Hurwitz Brill--Noether Residual Numerics & Low-Genus Witnesses
-/

section HurwitzBrillNoetherNumerics

/-- For odd genus $g = 2k - 1$ ($k \ge 3$), the $(k - 1)$-gonal pencil parameters $(r, d) =
(1, k - 1)$ have Brill--Noether number $\rho(2k - 1, 1, k - 1) = -3$. -/
theorem brillNoetherNumber_hurwitz_gonality_sub_one {k : ℕ} (hk : 3 ≤ k) :
    brillNoetherNumber ((2 * k - 1 : ℕ) : ℤ) 1 ((k - 1 : ℕ) : ℤ) = -3 := by
  rw [brillNoetherNumber_one]
  omega

/-- For odd genus $g = 2k - 1$ ($k \ge 3$), the base-point secant parameters $(r, d) =
(2, k + 1)$ have Brill--Noether number $\rho(2k - 1, 2, k + 1) = -(k + 1) \le -4$. -/
theorem brillNoetherNumber_hurwitz_secant_k_add_one {k : ℕ} (hk : 3 ≤ k) :
    brillNoetherNumber ((2 * k - 1 : ℕ) : ℤ) 2 ((k + 1 : ℕ) : ℤ) = -((k : ℤ) + 1) ∧
      brillNoetherNumber ((2 * k - 1 : ℕ) : ℤ) 2 ((k + 1 : ℕ) : ℤ) ≤ -4 := by
  rw [brillNoetherNumber_def]
  constructor <;> omega

/-- For odd genus $g = 2k - 1$ ($k \ge 3$), the $2$-secant failure parameters $(r, d) =
(3, k + 2)$ have Brill--Noether number $\rho(2k - 1, 3, k + 2) = -(2k + 1) \le -7$. -/
theorem brillNoetherNumber_hurwitz_secant_k_add_two {k : ℕ} (hk : 3 ≤ k) :
    brillNoetherNumber ((2 * k - 1 : ℕ) : ℤ) 3 ((k + 2 : ℕ) : ℤ) = -(2 * (k : ℤ) + 1) ∧
      brillNoetherNumber ((2 * k - 1 : ℕ) : ℤ) 3 ((k + 2 : ℕ) : ℤ) ≤ -7 := by
  rw [brillNoetherNumber_def]
  constructor <;> omega

/-- Downward rank monotonicity of Brill--Noether nonnegativity: for $g \ge 0$ and $0 \le r \le r'$,
if $\rho(g, r', d) \ge 0$, then $\rho(g, r, d) \ge 0$. -/
theorem brillNoetherNumber_nonneg_of_le_rank {g r r' d : ℤ} (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hrr' : r ≤ r') (hρ : 0 ≤ brillNoetherNumber g r' d) :
    0 ≤ brillNoetherNumber g r d := by
  rw [brillNoetherNumber_def] at hρ ⊢
  by_cases h : g - d + r ≤ 0 <;> nlinarith

/-- Exact expected gonality codimensions for the odd-genus Hurwitz families ($k \ge 3$):
$c_{\mathrm{gon}}(2k - 1, k) = 1$ (Hurwitz divisor) and
$c_{\mathrm{gon}}(2k - 1, k - 1) = 3$ (strictly lower-gonality locus). -/
theorem expectedGonalityCodim_hurwitz_odd_genus {k : ℕ} (hk : 3 ≤ k) :
    expectedGonalityCodim ((2 * k - 1 : ℕ) : ℤ) (k : ℤ) = 1 ∧
      expectedGonalityCodim ((2 * k - 1 : ℕ) : ℤ) ((k - 1 : ℕ) : ℤ) = 3 := by
  rw [expectedGonalityCodim_def, expectedGonalityCodim_def]
  constructor <;> omega

/-- **Base case (under standard Lean axioms) (genus-$4$ and genus-$5$ Brill--Noether pencil
codimensions)**:
at $g = 4, r = 1, d = 3$ (general trigonal curve), $\rho(4, 1, 3) = 0$ and
`expectedGonalityCodim 4 3 = 0`; at $g = 4, r = 1, d = 2$ (hyperelliptic locus),
$\rho(4, 1, 2) = -2$ and `expectedGonalityCodim 4 2 = 2`; and at $g = 5, r = 1, d = 3$
(minimal odd-genus Hurwitz divisor), $\rho(5, 1, 3) = -1$ and `expectedGonalityCodim 5 3 = 1`. -/
theorem expectedGonalityCodim_genus_four_base_cases :
    (brillNoetherNumber 4 1 3 = 0 ∧ expectedGonalityCodim 4 3 = 0) ∧
    (brillNoetherNumber 4 1 2 = -2 ∧ expectedGonalityCodim 4 2 = 2) ∧
    (brillNoetherNumber 5 1 3 = -1 ∧ expectedGonalityCodim 5 3 = 1) := by
  simp only [brillNoetherNumber_one, expectedGonalityCodim_def]
  omega

/-- **Base case (under standard Lean axioms) (expected-codimension realization of the
Eisenbud--Harris--Edidin
bounds)**: there exists `codimBN : ℕ → ℕ → ℕ → WithTop ℕ` (witnessed by
`(g, r, d) ↦ (-brillNoetherNumber g r d).toNat`) matching `(expectedGonalityCodim g d).toNat` at
$r = 1$ for $g \ge 4$ and $2 \le d \le g - 1$, and satisfying all expected Brill--Noether moduli
codimension bounds for $g \ge 4$, $r \ge 1$, $d \le g + r - 2$ in the regimes $\rho \ge 0$,
$\rho = -1$, $\rho = -2$, and $\rho \le -3$. -/
theorem exists_expected_brillNoether_codim_model :
    ∃ codimBN : ℕ → ℕ → ℕ → WithTop ℕ,
      (∀ g d : ℕ, 4 ≤ g → 2 ≤ d → d ≤ g - 1 →
        codimBN g 1 d = ((expectedGonalityCodim (g : ℤ) (d : ℤ)).toNat : WithTop ℕ)) ∧
      (∀ g r d : ℕ, 4 ≤ g → 1 ≤ r → d ≤ g + r - 2 →
        (0 ≤ brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ) → codimBN g r d = 0) ∧
        (brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ) = -1 → codimBN g r d = 1) ∧
        (brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ) = -2 → (2 : WithTop ℕ) ≤ codimBN g r d) ∧
        (brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ) ≤ -3 → (3 : WithTop ℕ) ≤ codimBN g r d)) := by
  refine ⟨fun g r d ↦ (((-brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ)).toNat : ℕ) : WithTop ℕ),
    ?_, ?_⟩
  · intro g d _ _ _
    dsimp only
    rw [expectedGonalityCodim_eq_max_neg_brillNoetherNumber, Nat.cast_one]
    congr 1
    omega
  · intro g r d _ _ _
    dsimp only
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · have hnat : (-brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ)).toNat = 0 := by omega
      rw [hnat]; rfl
    · have hnat : (-brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ)).toNat = 1 := by omega
      rw [hnat]; rfl
    · have hle : (2 : ℕ) ≤ (-brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ)).toNat := by omega
      exact WithTop.coe_le_coe.mpr hle
    · have hle : (3 : ℕ) ≤ (-brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ)).toNat := by omega
      exact WithTop.coe_le_coe.mpr hle

/-- **Sharpness (under standard Lean axioms) counterexample (low genera $g = 2$ and $g = 3$)**:
1. At $g = 2, r = 1, d = 2$: $\rho(2, 1, 2) = 0$ and `expectedGonalityCodim 2 2 = 0` (indeed every
   genus-$2$ function field has gonality $2$ by
   `TauCeti.functionFieldGonality_eq_two_of_genus_eq_two`),
   while the special-series hypothesis $d \le g + r - 2$ fails ($2 \not\le 2 + 1 - 2 = 1$).
2. At $g = 3, r = 1, d = 2$: $\rho(3, 1, 2) = -1$ and `expectedGonalityCodim 3 2 = 1` (the
   hyperelliptic divisor in $\mathcal{M}_3$), and no pencil with $2 \le d \le g + 1 - 2$ has
   $\rho(3, 1, d) \le -3$ (showing $g \ge 4$ is sharp for codimension-$3$ special loci). -/
theorem brillNoether_codim_hypotheses_sharp_low_genus :
    (brillNoetherNumber 2 1 2 = 0 ∧ expectedGonalityCodim 2 2 = 0 ∧ ¬ (2 ≤ 2 + 1 - 2)) ∧
    (brillNoetherNumber 3 1 2 = -1 ∧ expectedGonalityCodim 3 2 = 1 ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ 3 + 1 - 2 → ¬ brillNoetherNumber 3 1 (d : ℤ) ≤ -3) := by
  refine ⟨⟨?_, ?_, by decide⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [brillNoetherNumber_one]; norm_num
  · rw [expectedGonalityCodim_def]; norm_num
  · rw [brillNoetherNumber_one]; norm_num
  · rw [expectedGonalityCodim_def]; norm_num
  · intro d hd1 hd2
    rw [brillNoetherNumber_one]
    omega

/-- **Sharpness (under standard Lean axioms) counterexample (dropping the special-series bound $d
  \le
g + r - 2$)**:
for every $g \ge 4$:
1. At $(r, d) = (g, 2g - 1)$, $d = g + r - 1$ violates $d \le g + r - 2$, yet
   $\rho(g, g, 2g - 1) = -1$ even though Riemann--Roch forces $h^0(L) = g$ (never $g + 1$) for
   every degree-$(2g - 1)$ line bundle, so $\mathcal{M}^g_{g, 2g - 1} = \emptyset$ (codimension
   $\top \ne 1$).
2. At $(r, d) = (1, g)$, $d = g + 1 - 1$ violates $d \le g + r - 2$, while $\rho(g, 1, g) = g - 2
   \ge 2$. -/
theorem brillNoether_codim_nonspecial_bound_sharp {g : ℕ} (hg : 4 ≤ g) :
    (¬ (2 * g - 1 ≤ g + g - 2) ∧
      brillNoetherNumber (g : ℤ) (g : ℤ) ((2 * g - 1 : ℕ) : ℤ) = -1) ∧
    (¬ (g ≤ g + 1 - 2) ∧ 2 ≤ brillNoetherNumber (g : ℤ) 1 (g : ℤ)) := by
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rw [brillNoetherNumber_def]
    have hcast : ((2 * g - 1 : ℕ) : ℤ) = 2 * (g : ℤ) - 1 := by omega
    rw [hcast]; ring
  · rw [brillNoetherNumber_one]; omega

end HurwitzBrillNoetherNumerics

/-! ### 2. standard Lean axioms Chow Excision, Pointed-Cone Lifting, and Sharpness
Counterexamples -/

section StandardAxiomsExcisionWitnesses

/-- In any pointed effective cone `eff` containing `amp` with `0 ∉ amp`, every big class
`D` (`amp.IsBigOn eff D`) is nonzero. -/
theorem isBigOn_ne_zero_of_pointed {E : Type*} [AddCommGroup E] [Module ℚ E]
    {amp eff : ConvexCone ℚ E} (h0namp : (0 : E) ∉ amp) (hle : amp ≤ eff)
    (hpt : ∀ x ∈ eff, -x ∈ eff → x = 0) {D : E} (hD : amp.IsBigOn eff D) :
    D ≠ 0 := by
  intro hD0
  rcases hD with ⟨H, hH, F, hF, hEq⟩
  have hnegH : -H ∈ eff := by
    have hF_eq : F = -H := eq_neg_of_add_eq_zero_right (hD0.symm.trans hEq).symm
    exact hF_eq ▸ hF
  exact h0namp (hpt H (hle hH) hnegH ▸ hH)

/-- **standard Lean axioms Hurwitz pullback $\mathbb{Q}$-bigness**: given any `ℚ`-linear
stabilization pullback
`pullSigma : CurveModuliPicQ g →ₗ[ℚ] A_full` preserving `ConvexCone.IsBigOn` together with
$\kappa_1 \in \mathrm{amp}_M$, boundary classes $\delta_i \in \mathrm{eff}_M$, and a
positive-boundary effective divisor on $\overline{\mathcal{M}}_g$ of slope $< 7$, the pullback
$\sigma^*(7\lambda - \delta_0)$ is big on `(ampH, effH)`, and for any effective boundary splitting
$\sigma^*(\delta_0) = [\overline{D}_0] + E_{\delta_0}$ ($E_{\delta_0} \in \mathrm{eff}_H$), the
class $7\sigma^*(\lambda) - [\overline{D}_0]$ is likewise big. -/
theorem hurwitz_pullSigma_seven_lambda_sub_deltaZero_isBigOn {g : ℕ}
    {A_full : Type*} [AddCommGroup A_full] [Module ℚ A_full]
    {ampM effM : ConvexCone ℚ (CurveModuliPicQ g)}
    {ampH effH : ConvexCone ℚ A_full}
    {pullSigma : CurveModuliPicQ g →ₗ[ℚ] A_full}
    (hκ : mumfordKappaOne g ∈ ampM)
    (hδM : ∀ i : Fin (g / 2 + 1), boundaryClass g i ∈ effM)
    (hD : ∃ D ∈ effM, D.HasPositiveBoundary ∧ D.curveDivisorSlope < 7)
    (hbigPull : ∀ D : CurveModuliPicQ g,
      ampM.IsBigOn effM D → ampH.IsBigOn effH (pullSigma D)) :
    ampH.IsBigOn effH (pullSigma ((7 : ℚ) • hodgeClass g - boundaryClass g 0)) ∧
      ∀ fullD0 E_d0 : A_full,
        pullSigma (boundaryClass g 0) = fullD0 + E_d0 → E_d0 ∈ effH →
        ampH.IsBigOn effH ((7 : ℚ) • pullSigma (hodgeClass g) - fullD0) := by
  have hbigM : ampM.IsBigOn effM ((7 : ℚ) • hodgeClass g - boundaryClass g 0) :=
    seven_lambda_sub_deltaZero_isBigOn hκ hδM hD
  have hbigH := hbigPull _ hbigM
  refine ⟨hbigH, fun fullD0 E_d0 hsplit hEd0 ↦ ?_⟩
  have heq : (7 : ℚ) • pullSigma (hodgeClass g) - fullD0 =
      pullSigma ((7 : ℚ) • hodgeClass g - boundaryClass g 0) + E_d0 := by
    rw [map_sub, map_smul, hsplit]
    module
  rw [heq]
  exact hbigH.add_right hEd0

/-- **Under standard Lean axioms, pointed-cone Chow excision lifting**: combining
`exists_compactType_perturbation_isBigOn` with pointedness of `eff` (`0 ∈ eff`, `0 ∉ amp`,
`amp ≤ eff`), if `LinearMap.ker res` is spanned by a finite family `D : ι → A` in `eff`,
`D_big` is big on `(amp, eff)`, `E_eff ∈ eff`, and `res (c • X) = res (D_big + E_eff)` with
`0 < c`, then `X` lifts by a non-negative rational combination `E = ∑ α, w α • D α ∈ eff` to a
nonzero big class `X + E ≠ 0`. -/
theorem hurwitz_excision_lift_isBigOn_ne_zero {ι A B : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {res : A →ₗ[ℚ] B} {amp eff : ConvexCone ℚ A} {D : ι → A}
    (h0 : (0 : A) ∈ eff) (h0namp : (0 : A) ∉ amp) (hle : amp ≤ eff)
    (hpt : ∀ x ∈ eff, -x ∈ eff → x = 0)
    (hker : LinearMap.ker res = Submodule.span ℚ (Set.range D))
    (hD : ∀ α, D α ∈ eff) {X D_big E_eff : A} {c : ℚ} (hc : 0 < c)
    (hbig : amp.IsBigOn eff D_big) (heff : E_eff ∈ eff)
    (hres : res (c • X) = res (D_big + E_eff)) :
    ∃ E ∈ eff,
      (∃ w : ι → ℚ, (∀ α, 0 ≤ w α) ∧ E = ∑ α, w α • D α) ∧
      amp.IsBigOn eff (X + E) ∧ X + E ≠ 0 := by
  obtain ⟨E, hE, hw, hXE⟩ :=
    exists_compactType_perturbation_isBigOn h0 hker hD hc hbig heff hres
  exact ⟨E, hE, hw, hXE, isBigOn_ne_zero_of_pointed h0namp hle hpt hXE⟩

/-- Concrete ample cone on `Fin 4 → ℚ` (coordinates `(lam, d0, a, e₃)`): strictly positive `lam`
exceeding `11 * (-d0)` with `-d0 > 0` and vanishing `(a, e₃)`. -/
private def ratFourAmpleCone : ConvexCone ℚ (Fin 4 → ℚ) where
  carrier := {x | 0 < -x 1 ∧ 11 * (-x 1) < x 0 ∧ x 2 = 0 ∧ x 3 = 0}
  smul_mem' c hc x hx := by
    rcases hx with ⟨h1, h11, h2, h3⟩
    refine ⟨?_, ?_, by simp [h2], by simp [h3]⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; nlinarith
    · simp only [Pi.smul_apply, smul_eq_mul]; nlinarith
  add_mem' x hx y hy := by
    rcases hx with ⟨hx1, hx11, hx2, hx3⟩
    rcases hy with ⟨hy1, hy11, hy2, hy3⟩
    refine ⟨?_, ?_, by simp [hx2, hy2], by simp [hx3, hy3]⟩
    · simp only [Pi.add_apply]; linarith
    · simp only [Pi.add_apply]; linarith

/-- Concrete pointed effective cone on `Fin 4 → ℚ` (lexicographic in coordinates `0, 1, 2, 3`). -/
private def ratFourEffCone : ConvexCone ℚ (Fin 4 → ℚ) where
  carrier := {x |
    0 < x 0 ∨ (x 0 = 0 ∧ (0 < x 1 ∨ (x 1 = 0 ∧ (0 < x 2 ∨ (x 2 = 0 ∧ 0 ≤ x 3)))))}
  smul_mem' c hc x hx := by
    rcases hx with h0 | ⟨h0, h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩⟩
    · exact .inl (by simpa using mul_pos hc h0)
    · exact .inr ⟨by simp [h0], .inl (by simpa using mul_pos hc h1)⟩
    · exact .inr ⟨by simp [h0], .inr ⟨by simp [h1], .inl (by simpa using mul_pos hc h2)⟩⟩
    · exact .inr ⟨by simp [h0], .inr ⟨by simp [h1], .inr ⟨by simp [h2],
        by simpa using mul_nonneg hc.le h3⟩⟩⟩
  add_mem' x hx y hy := by
    change 0 < (x + y) 0 ∨ ((x + y) 0 = 0 ∧ (0 < (x + y) 1 ∨
      ((x + y) 1 = 0 ∧ (0 < (x + y) 2 ∨ ((x + y) 2 = 0 ∧ 0 ≤ (x + y) 3)))))
    simp only [Pi.add_apply]
    rcases hx with hx0 | ⟨hx0, hx1 | ⟨hx1, hx2 | ⟨hx2, hx3⟩⟩⟩ <;>
      rcases hy with hy0 | ⟨hy0, hy1 | ⟨hy1, hy2 | ⟨hy2, hy3⟩⟩⟩
    · exact .inl (add_pos hx0 hy0)
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, .inl (add_pos hx1 hy1)⟩
    · exact .inr ⟨by linarith, .inl (by linarith)⟩
    · exact .inr ⟨by linarith, .inl (by linarith)⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, .inl (by linarith)⟩
    · exact .inr ⟨by linarith, .inr ⟨by linarith, .inl (add_pos hx2 hy2)⟩⟩
    · exact .inr ⟨by linarith, .inr ⟨by linarith, .inl (by linarith)⟩⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, .inl (by linarith)⟩
    · exact .inr ⟨by linarith, .inr ⟨by linarith, .inl (by linarith)⟩⟩
    · exact .inr ⟨by linarith, .inr ⟨by linarith, .inr ⟨by linarith, add_nonneg hx3 hy3⟩⟩⟩

/-- Concrete coordinate restriction `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂)` from `ℚ⁴` to `ℚ³`
modeling Chow excision with boundary divisor `e₃` spanning `ker res`. -/
private def ratFourRestrict : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ratFourRestrict_surjective : Function.Surjective ratFourRestrict := by
  intro y
  refine ⟨fun i ↦ if h : i.val < 3 then y ⟨i.val, h⟩ else 0, ?_⟩
  ext i
  simp [ratFourRestrict, Fin.val_castSucc, i.isLt]

private lemma ker_ratFourRestrict_eq_span :
    LinearMap.ker ratFourRestrict =
      Submodule.span ℚ (Set.range fun (_ : Fin 1) ↦ (Pi.single 3 (1 : ℚ) : Fin 4 → ℚ)) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro hx
    refine ⟨fun _ ↦ x 3, ?_⟩
    ext i
    fin_cases i
    · have h0 := congrFun hx 0; simp [ratFourRestrict] at h0; simpa using h0.symm
    · have h1 := congrFun hx 1; simp [ratFourRestrict] at h1; simpa using h1.symm
    · have h2 := congrFun hx 2; simp [ratFourRestrict] at h2; simpa using h2.symm
    · simp
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [ratFourRestrict]

private lemma ratFour_zero_mem_eff : (0 : Fin 4 → ℚ) ∈ ratFourEffCone :=
  .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩⟩

private lemma ratFour_bdry_mem_eff : (Pi.single 3 (1 : ℚ) : Fin 4 → ℚ) ∈ ratFourEffCone :=
  .inr ⟨by simp, .inr ⟨by simp, .inr ⟨by simp, by simp⟩⟩⟩

private lemma ratFour_kappa_mem_amp :
    ((12 : ℚ) • (Pi.single 0 (1 : ℚ) : Fin 4 → ℚ) - Pi.single 1 1) ∈ ratFourAmpleCone :=
  ⟨by simp, by simp; norm_num, by simp, by simp⟩

private lemma ratFourEffCone_zero_nonneg {F : Fin 4 → ℚ} (hF : F ∈ ratFourEffCone) : 0 ≤ F 0 := by
  rcases hF with hpos | ⟨hzero, _⟩
  · exact hpos.le
  · exact hzero.ge

/-- **Base case (under standard Lean axioms) (explicit `ℚ⁴ → ℚ³` Chow excision & twist-elimination
model)**:
1. for every $k \ge 4$ (in particular $k = 4$ and $k = 12$), the GRR and KKZ/vdGK equations and
   `hurwitz_weightedChern_canonical_decomp` hold on `Fin 3 → ℚ`;
2. there exist a surjective restriction `res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)`, cones `(amp, eff)`,
   an effective boundary generator `D : Fin 1 → (Fin 4 → ℚ)` spanning `LinearMap.ker res`, and
   `X, D_big, E_eff : Fin 4 → ℚ` with `res (2 • X) = res (D_big + E_eff)` such that `X + E` is big
   for a non-negative rational combination `E = ∑ α, w α • D α ∈ eff`. -/
theorem hurwitz_excision_model_four_and_twelve :
    (∀ k : ℕ, 4 ≤ k →
      let lam : Fin 3 → ℚ := Pi.single 0 1
      let d0 : Fin 3 → ℚ := Pi.single 1 1
      let a : Fin 3 → ℚ := Pi.single 2 1
      let b : Fin 3 → ℚ := (2 : ℚ) • a
      let cE : Fin 3 → ℚ := lam - (1 / 2 : ℚ) • b + (((k : ℚ) - 2) / (2 * (k : ℚ))) • a
      let cF : Fin 3 → ℚ := (13 : ℚ) • lam + (2 : ℚ) • a - (3 : ℚ) • b - d0
      let K : Fin 3 → ℚ := (12 : ℚ) • lam - (2 : ℚ) • d0 + hurwitzGamma k a b
      ∀ u v : ℚ,
        u • cF - v • cE =
          (v / 2 - 3 * u) • K + (7 * u - v) • ((7 : ℚ) • lam - d0) +
            (v / 2 - ((4 * (k : ℚ) - 6) / (k : ℚ)) * u) • a) ∧
    (∃ (res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
        (amp eff : ConvexCone ℚ (Fin 4 → ℚ))
        (D : Fin 1 → (Fin 4 → ℚ)) (X D_big E_eff : Fin 4 → ℚ),
      Function.Surjective res ∧
      LinearMap.ker res = Submodule.span ℚ (Set.range D) ∧
      (0 : Fin 4 → ℚ) ∈ eff ∧ (∀ α, D α ∈ eff) ∧
      amp.IsBigOn eff D_big ∧ E_eff ∈ eff ∧
      res ((2 : ℚ) • X) = res (D_big + E_eff) ∧
      (∃ E ∈ eff, (∃ w : Fin 1 → ℚ, (∀ α, 0 ≤ w α) ∧ E = ∑ α, w α • D α) ∧
        amp.IsBigOn eff (X + E))) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · dsimp only
    intro u v
    exact hurwitz_weightedChern_canonical_decomp (by omega : k ≠ 0) rfl rfl rfl u v
  · let D : Fin 1 → (Fin 4 → ℚ) := fun _ ↦ Pi.single 3 1
    let D_big : Fin 4 → ℚ := (12 : ℚ) • Pi.single 0 1 - Pi.single 1 1
    let E_eff : Fin 4 → ℚ := Pi.single 2 1
    let X : Fin 4 → ℚ := (1 / 2 : ℚ) • (D_big + E_eff) - Pi.single 3 1
    have hDbig : ratFourAmpleCone.IsBigOn ratFourEffCone D_big :=
      ConvexCone.IsBigOn.of_mem_amp ratFour_zero_mem_eff ratFour_kappa_mem_amp
    have hEeff : E_eff ∈ ratFourEffCone :=
      .inr ⟨by simp [E_eff], .inr ⟨by simp [E_eff], .inl (by simp [E_eff])⟩⟩
    have hres : ratFourRestrict ((2 : ℚ) • X) = ratFourRestrict (D_big + E_eff) := by
      ext i
      fin_cases i <;> simp [X, ratFourRestrict] <;> ring
    exact ⟨ratFourRestrict, ratFourAmpleCone, ratFourEffCone, D, X, D_big, E_eff,
      ratFourRestrict_surjective, ker_ratFourRestrict_eq_span, ratFour_zero_mem_eff,
      fun _ ↦ ratFour_bdry_mem_eff, hDbig, hEeff, hres,
      exists_compactType_perturbation_isBigOn ratFour_zero_mem_eff ker_ratFourRestrict_eq_span
        (fun _ ↦ ratFour_bdry_mem_eff) (by norm_num : (0 : ℚ) < 2) hDbig hEeff hres⟩

/-- **Base case (under standard Lean axioms) (explicit twist-elimination evaluations at $k = 4$ and
$k = 12$)**:
verifies the canonical decomposition coefficients of `hurwitz_weightedChern_canonical_decomp` at
$k = 4$ (minimum admissible cover degree, $(u, v) = (1, 5)$) and $k = 12$ (Farkas $7\lambda -
\delta_0$ bigness threshold, $(u, v) = (1, 7)$). -/
theorem hurwitz_weightedChern_canonical_decomp_four_and_twelve :
    let lam : Fin 3 → ℚ := Pi.single 0 1
    let d0 : Fin 3 → ℚ := Pi.single 1 1
    let a : Fin 3 → ℚ := Pi.single 2 1
    let b : Fin 3 → ℚ := (2 : ℚ) • a
    (let cE4 := lam - (1 / 2 : ℚ) • b + (((4 : ℚ) - 2) / (2 * 4)) • a
     let cF4 := (13 : ℚ) • lam + (2 : ℚ) • a - (3 : ℚ) • b - d0
     let K4 := (12 : ℚ) • lam - (2 : ℚ) • d0 + hurwitzGamma 4 a b
     (1 : ℚ) • cF4 - (5 : ℚ) • cE4 =
       (-1 / 2 : ℚ) • K4 + (2 : ℚ) • ((7 : ℚ) • lam - d0) + (0 : ℚ) • a) ∧
    (let cE12 := lam - (1 / 2 : ℚ) • b + (((12 : ℚ) - 2) / (2 * 12)) • a
     let cF12 := (13 : ℚ) • lam + (2 : ℚ) • a - (3 : ℚ) • b - d0
     let K12 := (12 : ℚ) • lam - (2 : ℚ) • d0 + hurwitzGamma 12 a b
     (1 : ℚ) • cF12 - (7 : ℚ) • cE12 =
       (1 / 2 : ℚ) • K12 + (0 : ℚ) • ((7 : ℚ) • lam - d0) + (0 : ℚ) • a) := by
  dsimp only
  constructor
  · have h := hurwitz_weightedChern_canonical_decomp (k := 4) (by decide)
      (lam := (Pi.single 0 1 : Fin 3 → ℚ)) (a := Pi.single 2 1) (b := (2 : ℚ) • Pi.single 2 1)
      (d0 := Pi.single 1 1) rfl rfl rfl 1 5
    simp only [Nat.cast_ofNat] at h
    rw [h]; ext i; fin_cases i <;> simp [hurwitzGamma_def] <;> norm_num
  · have h := hurwitz_weightedChern_canonical_decomp (k := 12) (by decide)
      (lam := (Pi.single 0 1 : Fin 3 → ℚ)) (a := Pi.single 2 1) (b := (2 : ℚ) • Pi.single 2 1)
      (d0 := Pi.single 1 1) rfl rfl rfl 1 7
    simp only [Nat.cast_ofNat] at h
    rw [h]; ext i; fin_cases i <;> simp [hurwitzGamma_def] <;> norm_num

/-- **Sharpness (under standard Lean axioms) counterexample (dropping $c > 0$ via negative scaling
  $c
< 0$)**:
on `ℚ⁴ → ℚ³` with `ker res = Span_ℚ {e₃}`, for every $c < 0$ there exist cones `(amp, eff)` and
`X, D_big, E_eff ∈ ℚ⁴` satisfying all remaining excision-lifting hypotheses with
`res (c • X) = res (D_big + E_eff)`, yet `X + w • e₃` is never big for any `w ≥ 0`. -/
theorem hurwitz_excision_lifting_fails_of_neg_scale {c : ℚ} (hc : c < 0) :
    ∃ (res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (amp eff : ConvexCone ℚ (Fin 4 → ℚ))
      (D : Fin 1 → (Fin 4 → ℚ)) (X D_big E_eff : Fin 4 → ℚ),
      Function.Surjective res ∧
      LinearMap.ker res = Submodule.span ℚ (Set.range D) ∧
      (0 : Fin 4 → ℚ) ∈ eff ∧ (∀ α, D α ∈ eff) ∧
      amp.IsBigOn eff D_big ∧ E_eff ∈ eff ∧
      res (c • X) = res (D_big + E_eff) ∧
      ¬ ∃ w : Fin 1 → ℚ, (∀ α, 0 ≤ w α) ∧ amp.IsBigOn eff (X + ∑ α, w α • D α) := by
  let D : Fin 1 → (Fin 4 → ℚ) := fun _ ↦ Pi.single 3 1
  let D_big : Fin 4 → ℚ := (12 : ℚ) • Pi.single 0 1 - Pi.single 1 1
  have hDbig : ratFourAmpleCone.IsBigOn ratFourEffCone D_big :=
    ConvexCone.IsBigOn.of_mem_amp ratFour_zero_mem_eff ratFour_kappa_mem_amp
  refine ⟨ratFourRestrict, ratFourAmpleCone, ratFourEffCone, D, c⁻¹ • D_big, D_big, 0,
    ratFourRestrict_surjective, ker_ratFourRestrict_eq_span, ratFour_zero_mem_eff,
    fun _ ↦ ratFour_bdry_mem_eff, hDbig, ratFour_zero_mem_eff, ?_, ?_⟩
  · rw [add_zero, smul_smul, mul_inv_cancel₀ hc.ne, one_smul]
  · rintro ⟨w, _, H, hH, F, hF, hEq⟩
    have h0 := congrFun hEq 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one, Pi.single_apply,
      D, D_big, Pi.sub_apply, Fin.isValue] at h0
    norm_num at h0
    have hH0 : 0 < H 0 := by linarith [hH.1, hH.2.1]
    have hF0 : 0 ≤ F 0 := ratFourEffCone_zero_nonneg hF
    have hc_inv : c⁻¹ < 0 := inv_lt_zero.mpr hc
    nlinarith

/-- **Sharpness (under standard Lean axioms) counterexample (dropping $c > 0$ at $c = 0$)**:
when $c = 0$, taking the restriction `res : ℚ⁴ → ℚ³` to be `0` on `e₃` and choosing
`amp = {x | 0 ≤ x 0 ∧ 0 < x 3}`, `eff = {x | 0 ≤ x 0 ∧ 0 ≤ x 3}` with `D = ![e₃]` spanning
`ker res`, we have `res (0 • X) = res (e₃ + 0)` for `X = -e₀`, yet `X + w • e₃` is never big for
any `w ≥ 0` because `(X + w • e₃) 0 = -1 < 0` contradicts `eff` positivity. -/
theorem hurwitz_excision_lifting_fails_of_zero_scale :
    ∃ (res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (amp eff : ConvexCone ℚ (Fin 4 → ℚ))
      (D : Fin 1 → (Fin 4 → ℚ)) (X D_big E_eff : Fin 4 → ℚ),
      Function.Surjective res ∧
      LinearMap.ker res = Submodule.span ℚ (Set.range D) ∧
      (0 : Fin 4 → ℚ) ∈ eff ∧ (∀ α, D α ∈ eff) ∧
      amp.IsBigOn eff D_big ∧ E_eff ∈ eff ∧
      res ((0 : ℚ) • X) = res (D_big + E_eff) ∧
      ¬ ∃ w : Fin 1 → ℚ, (∀ α, 0 ≤ w α) ∧ amp.IsBigOn eff (X + ∑ α, w α • D α) := by
  let amp : ConvexCone ℚ (Fin 4 → ℚ) :=
    { carrier := {x | 0 ≤ x 0 ∧ 0 < x 3}
      smul_mem' _ hc _ hx := ⟨by simpa using mul_nonneg hc.le hx.1,
        by simpa using mul_pos hc hx.2⟩
      add_mem' _ hx _ hy := ⟨by simpa using add_nonneg hx.1 hy.1,
        by simpa using add_pos hx.2 hy.2⟩ }
  let eff : ConvexCone ℚ (Fin 4 → ℚ) :=
    { carrier := {x | 0 ≤ x 0 ∧ 0 ≤ x 3}
      smul_mem' _ hc _ hx := ⟨by simpa using mul_nonneg hc.le hx.1,
        by simpa using mul_nonneg hc.le hx.2⟩
      add_mem' _ hx _ hy := ⟨by simpa using add_nonneg hx.1 hy.1,
        by simpa using add_nonneg hx.2 hy.2⟩ }
  let D : Fin 1 → (Fin 4 → ℚ) := fun _ ↦ Pi.single 3 1
  let X : Fin 4 → ℚ := -(Pi.single 0 1)
  let D_big : Fin 4 → ℚ := Pi.single 3 1
  have h0 : (0 : Fin 4 → ℚ) ∈ eff := ⟨le_rfl, le_rfl⟩
  have hD : ∀ α : Fin 1, D α ∈ eff := fun _ ↦ ⟨by simp [D], by simp [D]⟩
  have hbig : amp.IsBigOn eff D_big :=
    ConvexCone.IsBigOn.of_mem_amp h0 ⟨by simp [D_big], by simp [D_big]⟩
  have hres : ratFourRestrict ((0 : ℚ) • X) = ratFourRestrict (D_big + 0) := by
    ext i; fin_cases i <;> simp [ratFourRestrict, D_big]
  refine ⟨ratFourRestrict, amp, eff, D, X, D_big, 0, ratFourRestrict_surjective,
    ker_ratFourRestrict_eq_span, h0, hD, hbig, h0, hres, ?_⟩
  rintro ⟨w, _, H, hH, F, hF, hEq⟩
  have h0_eq := congrFun hEq 0
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
    Pi.single_apply, X, D, Fin.isValue] at h0_eq
  norm_num at h0_eq
  linarith [hH.1, hF.1]

/-- **Sharpness (under standard Lean axioms) counterexample (dropping $\ker(\mathrm{res}) \subseteq
\mathrm{Span}(D)$)**:
with `res : ℚ⁴ → ℚ³` dropping coordinate `0` (so `e₀ ∈ ker res`), `D = ![e₃]` fails to span
`ker res`, and `X = -e₀ - e₁` satisfies `res (1 • X) = res (D_big + 0)` with `D_big` big, yet
`X + w • e₃` is never big for any `w ≥ 0`. -/
theorem hurwitz_excision_lifting_fails_of_ker_not_subset_span :
    ∃ (res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (amp eff : ConvexCone ℚ (Fin 4 → ℚ))
      (D : Fin 1 → (Fin 4 → ℚ)) (X D_big E_eff : Fin 4 → ℚ),
      Function.Surjective res ∧
      LinearMap.ker res ≠ Submodule.span ℚ (Set.range D) ∧
      (0 : Fin 4 → ℚ) ∈ eff ∧ (∀ α, D α ∈ eff) ∧
      amp.IsBigOn eff D_big ∧ E_eff ∈ eff ∧
      res ((1 : ℚ) • X) = res (D_big + E_eff) ∧
      ¬ ∃ w : Fin 1 → ℚ, (∀ α, 0 ≤ w α) ∧ amp.IsBigOn eff (X + ∑ α, w α • D α) := by
  let res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun x i ↦ x i.succ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective res := fun y ↦
    ⟨Fin.cons 0 y, by ext i; simp [res]⟩
  let D : Fin 1 → (Fin 4 → ℚ) := fun _ ↦ Pi.single 3 1
  have hne : LinearMap.ker res ≠ Submodule.span ℚ (Set.range D) := by
    intro heq
    have hmem : (Pi.single 0 (1 : ℚ) : Fin 4 → ℚ) ∈ LinearMap.ker res := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [res]
    rw [heq, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp [D] at h0
  let D_big : Fin 4 → ℚ := (12 : ℚ) • Pi.single 0 1 - Pi.single 1 1
  let X : Fin 4 → ℚ := -(Pi.single 0 1) - Pi.single 1 1
  have hDbig : ratFourAmpleCone.IsBigOn ratFourEffCone D_big :=
    ConvexCone.IsBigOn.of_mem_amp ratFour_zero_mem_eff ratFour_kappa_mem_amp
  have hres : res ((1 : ℚ) • X) = res (D_big + 0) := by
    ext i; fin_cases i <;> simp [res, X, D_big]
  refine ⟨res, ratFourAmpleCone, ratFourEffCone, D, X, D_big, 0, hsurj, hne, ratFour_zero_mem_eff,
    fun _ ↦ ratFour_bdry_mem_eff, hDbig, ratFour_zero_mem_eff, hres, ?_⟩
  rintro ⟨w, _, H, hH, F, hF, hEq⟩
  have h0 := congrFun hEq 0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_one, Pi.single_apply, X, D, Fin.isValue] at h0
  norm_num at h0
  have hH0 : 0 < H 0 := by linarith [hH.1, hH.2.1]
  have hF0 : 0 ≤ F 0 := ratFourEffCone_zero_nonneg hF
  linarith

end StandardAxiomsExcisionWitnesses

/-! ### 3. standard Lean axioms Brill--Noether & Gieseker--Petri Base Cases and Sharpness
Witnesses -/

section BrillNoetherPetriBaseCases

open scoped TensorProduct

private lemma eq_zero_of_subsingleton_left {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (hM : ∀ x : M, x = 0) (z : M ⊗[k] N) : z = 0 := by
  refine TensorProduct.inductionOn z (fun m n ↦ ?_) (fun x y hx hy ↦ by rw [hx, hy, add_zero])
  rw [hM m, TensorProduct.zero_tmul]

private lemma eq_zero_of_subsingleton_right {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (hN : ∀ y : N, y = 0) (z : M ⊗[k] N) : z = 0 := by
  refine TensorProduct.inductionOn z (fun m n ↦ ?_) (fun x y hx hy ↦ by rw [hx, hy, add_zero])
  rw [hN n, TensorProduct.tmul_zero]

/-- **Base case (under standard Lean axioms) (genus-$0$ Brill--Noether existence on `RatFunc k`)**:
over any field
`k`, whenever $\rho(0, r, d) \ge 0$ (equivalently $r \le d$), there exists a divisor `D` on
`RatFunc k` (witnessed by $d \cdot P_\infty$) of degree $d$ with $\dim_k L(D) \ge r + 1$. -/
theorem brillNoether_existence_ratFunc (k : Type*) [Field k] {r d : ℕ}
    (hρ : 0 ≤ brillNoetherNumber 0 (r : ℤ) (d : ℤ)) :
    ∃ D : TauCeti.Divisor k (RatFunc k),
      TauCeti.Divisor.degree D = (d : ℤ) ∧
      r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D) := by
  rw [brillNoetherNumber_zero_genus] at hρ
  have hrd : r ≤ d := by nlinarith
  refine ⟨(d : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (TauCeti.Place.infty k), ?_, ?_⟩
  · rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, TauCeti.Place.degree_infty,
      Nat.cast_one, mul_one]
  · rw [← TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_natCast_zsmul_ofPoint_infty]
    omega

/-- **Base case (under standard Lean axioms) (genus-$0$ Gieseker--Petri theorem on `RatFunc k`)**:
over any field `k`,
for every genus-$0$ Riemann--Roch canonical divisor `K` on $k(x)$ (such as $-2 P_\infty$) and every
divisor `D`, the Petri multiplication map
$\mu_0(D, K) : L(D) \otimes_k L(K - D) \to L(K)$ is injective. -/
theorem giesekerPetri_ratFunc (k : Type*) [Field k]
    (K : TauCeti.Divisor k (RatFunc k)) (hK : K.IsRiemannRochDivisor 0)
    (D : TauCeti.Divisor k (RatFunc k)) :
    Function.Injective (TauCeti.Divisor.petriMap D K) := by
  have hKdeg : TauCeti.Divisor.degree K = -2 := by
    have h := hK.degree_eq (TauCeti.IsFunctionField.ratFunc k) inferInstance
    simpa using h
  have hsum : TauCeti.Divisor.degree D + TauCeti.Divisor.degree (K - D) = -2 := by
    rw [TauCeti.Divisor.degree_sub, hKdeg]
    ring
  have hzero :
      ∀ z : TauCeti.riemannRochSpace D ⊗[k] TauCeti.riemannRochSpace (K - D), z = 0 := by
    rcases lt_or_ge (TauCeti.Divisor.degree D) 0 with hD | hD
    · have hbot := TauCeti.riemannRochSpace_eq_bot_of_degree_neg
        (TauCeti.IsFunctionField.ratFunc k) hD
      exact eq_zero_of_subsingleton_left fun x ↦ Subtype.ext (by simpa [hbot] using x.2)
    · have hKD : TauCeti.Divisor.degree (K - D) < 0 := by omega
      have hbot := TauCeti.riemannRochSpace_eq_bot_of_degree_neg
        (TauCeti.IsFunctionField.ratFunc k) hKD
      exact eq_zero_of_subsingleton_right fun y ↦ Subtype.ext (by simpa [hbot] using y.2)
  intro x y _
  exact (hzero x).trans (hzero y).symm

/-- **Sharpness (under standard Lean axioms) witness (negativity of $\rho(0, r, d)$ on `RatFunc
k`)**: over any field
`k`, whenever $\rho(0, r, d) < 0$ (equivalently $d < r$), no divisor `D` of degree `d` on $k(x)$
satisfies $\dim_k L(D) \ge r + 1$. -/
theorem not_brillNoether_existence_ratFunc_of_neg (k : Type*) [Field k] {r d : ℕ}
    (hρ : brillNoetherNumber 0 (r : ℤ) (d : ℤ) < 0) :
    ¬ ∃ D : TauCeti.Divisor k (RatFunc k),
        TauCeti.Divisor.degree D = (d : ℤ) ∧
        r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D) := by
  rw [brillNoetherNumber_zero_genus] at hρ
  have hdr : d < r := by nlinarith
  rintro ⟨D, hdeg, hdim⟩
  have hrat : Module.finrank k (TauCeti.riemannRochSpace D) = d + 1 := by
    rw [← TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_ratFunc, hdeg]
    omega
  omega

/-- **Sharpness (under standard Lean axioms) witness (failure of Gieseker--Petri on the genus-$3$
hyperelliptic curve
`HyperellipticSeptic k`)**: over any field `k` with `2 ≠ 0` and `7 ≠ 0`, the hyperelliptic
function field $F = k(x)[y] / (y^2 - (x^7 - 1))$ has genus $3$, admits a canonical divisor, and
carries a degree-$2$ pencil divisor `D` with $\dim_k L(D) \ge 2$ whose Petri map
`TauCeti.Divisor.petriMap D K` is not injective for any genus-$3$ Riemann--Roch canonical divisor
`K`. -/
theorem not_injective_petriMap_hyperellipticSeptic (k : Type u) [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    TauCeti.genus k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k) = 3 ∧
      (∃ K : TauCeti.Divisor k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k),
        K.IsRiemannRochDivisor 3) ∧
      ∃ D : TauCeti.Divisor k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k),
        TauCeti.Divisor.degree D = 2 ∧
        2 ≤ Module.finrank k (TauCeti.riemannRochSpace D) ∧
        ∀ K : TauCeti.Divisor k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k),
          K.IsRiemannRochDivisor 3 →
          ¬ Function.Injective (TauCeti.Divisor.petriMap D K) := by
  have hodd : Odd (Polynomial.X ^ 7 - Polynomial.C 1 : Polynomial k).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]
    decide
  have hsqf : Squarefree (Polynomial.X ^ 7 - Polynomial.C 1 : Polynomial k) := by
    simpa only [map_one] using (Polynomial.X_pow_sub_one_separable_iff.mpr h7).squarefree
  have hroot :
      (AdjoinRoot.root (TauCeti.AlgebraicGeometry.septicCurvePoly k)) ^ 2 =
        algebraMap (RatFunc k) (TauCeti.AlgebraicGeometry.HyperellipticSeptic k)
          (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 7 - Polynomial.C 1)) := by
    have h := root_X_pow_sub_C_pow 2
      (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 7 - Polynomial.C 1))
    rw [← TauCeti.AlgebraicGeometry.septicCurvePoly_def] at h
    simpa only [AdjoinRoot.algebraMap_eq] using h
  have htop := IntermediateField.adjoin_root_eq_top (TauCeti.AlgebraicGeometry.septicCurvePoly k)
  have hex : IsIntegrallyClosedIn k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k) :=
    TauCeti.isIntegrallyClosedIn_of_sq_eq_of_odd hodd htop hroot
  have hg : TauCeti.genus k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k) = 3 := by
    have h := TauCeti.genus_eq_of_sq_eq h2 hsqf hodd.pos htop hroot
    simpa only [Polynomial.natDegree_X_pow_sub_C] using h
  have hF := TauCeti.AlgebraicGeometry.isFunctionField_hyperellipticSeptic k
  have hcan :
      ∃ K : TauCeti.Divisor k (TauCeti.AlgebraicGeometry.HyperellipticSeptic k),
        K.IsRiemannRochDivisor 3 := by
    rw [← hg]
    exact TauCeti.exists_isRiemannRochDivisor hF hex
  obtain ⟨hne, hinf⟩ := TauCeti.functionFieldGonality_eq_sInf_divisor hF hex
  have hmem := Nat.sInf_mem hne
  rw [← hinf, TauCeti.AlgebraicGeometry.functionFieldGonality_hyperellipticSeptic h2 h7] at hmem
  obtain ⟨D, hDdeg, hDdim⟩ := hmem
  refine ⟨hg, hcan, D, hDdeg, ?_, fun K hK hinj ↦ ?_⟩
  · simpa only [TauCeti.Divisor.dim_def] using hDdim
  · set r : ℕ := TauCeti.Divisor.dim D - 1
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have hρ := TauCeti.Divisor.brillNoetherNumber_nonneg_of_injective_petriMap hF hex hK
      (r := r) (by omega) hinj
    rw [hg, hDdeg, brillNoetherNumber_def] at hρ
    norm_num at hρ
    nlinarith

end BrillNoetherPetriBaseCases

/-! ### 4. Canonical Pillar: Brill--Noether Existence and Gieseker--Petri Generality -/

section BrillNoetherPetriPillar

/-- **Brill--Noether Existence and Gieseker--Petri Generality Theorem** (Kempf 1971;
Kleiman--Laksov 1972; Griffiths--Harris 1980; Gieseker 1982, Invent. Math. 66, 251--275;
Eisenbud--Harris 1983, Invent. Math. 74, 269--280): over every algebraically closed field `k`:
1. *(Brill--Noether existence)* Every one-variable algebraic function field `F / k` admits a
   divisor `D` of degree `d` with $\dim_k L(D) \ge r + 1$ whenever
   $\rho(g(F), r, d) \ge 0$.
2. *(Gieseker--Petri generality)* For every genus `g : ℕ`, there exists a one-variable algebraic
   function field `F / k` of genus `g` such that for every Riemann--Roch canonical divisor `K`
   and every divisor `D`, the Petri multiplication map
   `TauCeti.Divisor.petriMap D K : L(D) ⊗_k L(K - D) → L(K)` is injective. -/
theorem brillNoether_petri_existence_and_generality
    (k : Type u) [Field k] [IsAlgClosed k] :
    (∀ (F : Type u) [Field F] [Algebra k F],
      TauCeti.IsFunctionField k F →
      ∀ r d : ℕ, 0 ≤ brillNoetherNumber (TauCeti.genus k F : ℤ) (r : ℤ) (d : ℤ) →
        ∃ D : TauCeti.Divisor k F,
          TauCeti.Divisor.degree D = (d : ℤ) ∧
          r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D)) ∧
    (∀ g : ℕ,
      ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
        TauCeti.IsFunctionField k F ∧
        TauCeti.genus k F = g ∧
        ∀ (K : TauCeti.Divisor k F), K.IsRiemannRochDivisor g →
          ∀ (D : TauCeti.Divisor k F),
            Function.Injective (TauCeti.Divisor.petriMap D K)) :=
  ⟨fun F _ _ hF r d hρ ↦ brillNoether_existence k F hF r d hρ,
   fun g ↦ giesekerPetri_generality k g⟩

/-- **Brill--Noether generality, general gonality, and odd-genus Hurwitz residual series
exclusion on a Gieseker--Petri curve** (Griffiths--Harris 1980; Gieseker 1982): over an
algebraically closed field `k`, for every genus `g : ℕ` there exists a genus-$g$ function field
`F / k` such that:
1. every divisor `D` with $\dim_k L(D) \ge r + 1$ satisfies $\rho(g, r, \deg(D)) \ge 0$;
2. a $g^r_d$ exists on `F` if and only if $\rho(g, r, d) \ge 0$;
3. its exact function-field gonality is `TauCeti.functionFieldGonality hF = (g + 3) / 2`;
4. whenever `g = 2 * m - 1` with `3 ≤ m`, its exact gonality is `m + 1` and it admits no $g^1_m$,
   no $g^1_{m - 1}$, no $g^2_{m + 1}$, and no $g^3_{m + 2}$. -/
theorem giesekerPetri_brillNoether_and_hurwitz_gonality (k : Type u) [Field k] [IsAlgClosed k]
    (g : ℕ) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (hF : TauCeti.IsFunctionField k F),
      TauCeti.genus k F = g ∧
      (∀ (D : TauCeti.Divisor k F) (r : ℕ),
        r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D) →
        0 ≤ brillNoetherNumber (g : ℤ) (r : ℤ) (TauCeti.Divisor.degree D)) ∧
      (∀ r d : ℕ,
        (∃ D : TauCeti.Divisor k F,
          TauCeti.Divisor.degree D = (d : ℤ) ∧
          r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D)) ↔
        0 ≤ brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ)) ∧
      TauCeti.functionFieldGonality hF = (g + 3) / 2 ∧
      (∀ {m : ℕ}, 3 ≤ m → g = 2 * m - 1 →
        TauCeti.functionFieldGonality hF = m + 1 ∧
        (¬ ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = (m : ℤ) ∧
          2 ≤ Module.finrank k (TauCeti.riemannRochSpace D)) ∧
        (¬ ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = ((m - 1 : ℕ) : ℤ) ∧
          2 ≤ Module.finrank k (TauCeti.riemannRochSpace D)) ∧
        (¬ ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = ((m + 1 : ℕ) : ℤ) ∧
          3 ≤ Module.finrank k (TauCeti.riemannRochSpace D)) ∧
        (¬ ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = ((m + 2 : ℕ) : ℤ) ∧
          4 ≤ Module.finrank k (TauCeti.riemannRochSpace D))) := by
  have hBNP := brillNoether_petri_existence_and_generality k
  obtain ⟨F, _, _, hF, hg, hpetri⟩ := hBNP.2 g
  have hex : IsIntegrallyClosedIn k F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨K, hK⟩ := TauCeti.exists_isRiemannRochDivisor hF hex
  rw [hg] at hK
  have hnonneg : ∀ (D : TauCeti.Divisor k F) (r : ℕ),
      r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D) →
      0 ≤ brillNoetherNumber (g : ℤ) (r : ℤ) (TauCeti.Divisor.degree D) := by
    intro D r hr
    have hdim : r + 1 ≤ TauCeti.Divisor.dim D := by
      simpa only [TauCeti.Divisor.dim_def] using hr
    set r' : ℕ := TauCeti.Divisor.dim D - 1
    have hρ' := TauCeti.Divisor.brillNoetherNumber_nonneg_of_injective_petriMap hF hex hK
      (r := r') (by omega) (hpetri K hK D)
    rw [hg] at hρ'
    exact brillNoetherNumber_nonneg_of_le_rank (Nat.cast_nonneg g) (Nat.cast_nonneg r)
      (by exact_mod_cast (by omega : r ≤ r')) hρ'
  have hiff : ∀ r d : ℕ,
      (∃ D : TauCeti.Divisor k F,
        TauCeti.Divisor.degree D = (d : ℤ) ∧
        r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D)) ↔
      0 ≤ brillNoetherNumber (g : ℤ) (r : ℤ) (d : ℤ) := fun r d ↦
    ⟨fun ⟨D, hdeg, hr⟩ ↦ by simpa only [hdeg] using hnonneg D r hr,
     fun hρ ↦ hBNP.1 F hF r d (hg.symm ▸ hρ)⟩
  obtain ⟨hne, hinf⟩ := TauCeti.functionFieldGonality_eq_sInf_divisor hF hex
  have hmem : (g + 3) / 2 ∈
      {d : ℕ | ∃ D : TauCeti.Divisor k F,
        TauCeti.Divisor.degree D = (d : ℤ) ∧ 2 ≤ TauCeti.Divisor.dim D} := by
    have hρ : 0 ≤ brillNoetherNumber (g : ℤ) (1 : ℕ) (((g + 3) / 2 : ℕ) : ℤ) := by
      rw [Nat.cast_one, brillNoetherNumber_one]
      omega
    obtain ⟨D, hdeg, hfin⟩ := (hiff 1 ((g + 3) / 2)).mpr hρ
    exact ⟨D, hdeg, by simpa only [TauCeti.Divisor.dim_def] using hfin⟩
  have hle : TauCeti.functionFieldGonality hF ≤ (g + 3) / 2 := by
    rw [hinf]
    exact Nat.sInf_le hmem
  have hge : (g + 3) / 2 ≤ TauCeti.functionFieldGonality hF := by
    rw [hinf]
    refine le_csInf hne ?_
    rintro d ⟨D, hdeg, hdim⟩
    have hρ : 0 ≤ brillNoetherNumber (g : ℤ) (1 : ℕ) (d : ℤ) :=
      (hiff 1 d).mp ⟨D, hdeg, by simpa only [TauCeti.Divisor.dim_def] using hdim⟩
    rw [Nat.cast_one, brillNoetherNumber_one] at hρ
    omega
  have hgon_eq : TauCeti.functionFieldGonality hF = (g + 3) / 2 := le_antisymm hle hge
  refine ⟨F, inferInstance, inferInstance, hF, hg, hnonneg, hiff, hgon_eq, ?_⟩
  rintro m hm rfl
  refine ⟨by rw [hgon_eq]; omega, ?_, ?_, ?_, ?_⟩
  · intro h
    have hρ := (hiff 1 m).mp h
    rw [Nat.cast_one, brillNoetherNumber_one] at hρ
    omega
  · intro h
    have hρ := (hiff 1 (m - 1)).mp h
    rw [Nat.cast_one, brillNoetherNumber_hurwitz_gonality_sub_one hm] at hρ
    omega
  · intro h
    have hρ := (hiff 2 (m + 1)).mp h
    have hle2 := (brillNoetherNumber_hurwitz_secant_k_add_one hm).2
    simp only [Nat.cast_ofNat] at hρ
    omega
  · intro h
    have hρ := (hiff 3 (m + 2)).mp h
    have hle3 := (brillNoetherNumber_hurwitz_secant_k_add_two hm).2
    simp only [Nat.cast_ofNat] at hρ
    omega

end BrillNoetherPetriPillar

end AlgebraicGeometry
