module

public import PaperLib.Probability.Copula.Archimedean.Families

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Diagonal Sections, Fredricks–Nelsen Copulas, Co-Copulas, Blomqvist's Beta, and Tail Dependence

This module develops the univariate diagonal and extremal tail theory of bivariate copulas on
`unitInterval × unitInterval` (`[0, 1]²`):

1. **Copula diagonals and Fredricks–Nelsen reconstruction**: diagonal sections `C.diagSection`,
   the four-axiom copula diagonal predicate `IsCopulaDiagonal`, the symmetric Fredricks–Nelsen
   copula `Copula.fredricksNelsen δ hδ`, and the exact characterization
   `(∃ C : Copula, C.diagSection = δ) ↔ IsCopulaDiagonal δ`.
2. **Dual of a copula, co-copula, and Blomqvist's medial correlation**: `C.dual`, `C.coCopula`,
   their survival duality `C.coCopula = C.survival.dual` and non-copula witnesses, and Blomqvist's
   medial correlation coefficient `C.blomqvistBeta` with its concordance monotonicity, transpose
   and survival invariance, mixture linearity, and canonical evaluations.
3. **Lower and upper tail-dependence quotients and coefficients**: `C.lowerTailQuotient`,
   `C.upperTailQuotient`, `C.HasLowerTailDep`, and `C.HasUpperTailDep`, together with `[0, 1]`
   bounds, uniqueness, survival duality, concordance monotonicity, mixture linearity, canonical
   evaluations on `frechetLower`, `indep`, `frechetUpper`, `fgm`, `clayton`, and
   `(clayton θ hθ).survival`.

## Main declarations

* `ProbabilityTheory.Copula.diagSection`, `ProbabilityTheory.IsCopulaDiagonal`,
  `ProbabilityTheory.Copula.fredricksNelsen`,
  `ProbabilityTheory.exists_copula_diagSection_eq_iff`: diagonal sections, copula diagonals,
  Fredricks–Nelsen diagonal copula, and exact characterization of copula diagonals.
* `ProbabilityTheory.Copula.dual`, `ProbabilityTheory.Copula.coCopula`,
  `ProbabilityTheory.Copula.coCopula_eq_dual_survival`,
  `ProbabilityTheory.Copula.blomqvistBeta`: dual of a copula, co-copula, survival bridge, and
  Blomqvist's medial correlation coefficient.
* `ProbabilityTheory.Copula.lowerTailQuotient`, `ProbabilityTheory.Copula.upperTailQuotient`,
  `ProbabilityTheory.Copula.HasLowerTailDep`, `ProbabilityTheory.Copula.HasUpperTailDep`,
  `ProbabilityTheory.Copula.hasUpperTailDep_iff_survival`,
  `ProbabilityTheory.Copula.exists_hasLowerTailDep_and_not`,
  `ProbabilityTheory.Copula.exists_hasUpperTailDep_and_not`: lower and upper tail-dependence
  quotients, tail-dependence predicates, survival duality, and separation witnesses.
* `ProbabilityTheory.Copula.hasLowerTailDep_clayton`,
  `ProbabilityTheory.Copula.hasUpperTailDep_clayton`,
  `ProbabilityTheory.Copula.hasLowerTailDep_survival_clayton`,
  `ProbabilityTheory.Copula.hasUpperTailDep_survival_clayton`,
  `ProbabilityTheory.claytonTailDep_mem_Ioo`: asymmetric extremal tail dependence of Clayton and
  survival Clayton copulas (`λ_L = 2 ^ (-1 / θ) ∈ (0, 1)`, `λ_U = 0`).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Diagonal Sections, Copula Diagonals, and Fredricks–Nelsen Reconstruction -/

section DiagonalSection

namespace Copula

/-- The **diagonal section** `δ_C(u) = C(u, u)` of a bivariate copula `C`. -/
def diagSection (C : Copula) (u : unitInterval) : ℝ := C u u

/-- Pointwise evaluation of `Copula.diagSection`. -/
@[simp, grind =]
theorem diagSection_apply (C : Copula) (u : unitInterval) : C.diagSection u = C u u := (rfl)

/-- The diagonal section of a bivariate copula bundled into `unitInterval`. -/
def diagSectionUnit (C : Copula) (u : unitInterval) : unitInterval :=
  ⟨C u u, C.nonneg u u, C.le_one u u⟩

/-- Definitional unfolding of `Copula.diagSectionUnit`. -/
theorem diagSectionUnit_def (C : Copula) (u : unitInterval) :
    C.diagSectionUnit u = ⟨C u u, C.nonneg u u, C.le_one u u⟩ := (rfl)

/-- Coercion of `Copula.diagSectionUnit` to `ℝ`. -/
@[simp, grind =]
theorem coe_diagSectionUnit (C : Copula) (u : unitInterval) :
    (C.diagSectionUnit u : ℝ) = C u u := (rfl)

/-- Boundary value `C.diagSection 0 = 0` for any bivariate copula `C`. -/
theorem diagSection_zero (C : Copula) : C.diagSection 0 = 0 := C.zero_left 0

/-- Boundary value `C.diagSection 1 = 1` for any bivariate copula `C`. -/
theorem diagSection_one (C : Copula) : C.diagSection 1 = 1 := C.one_one

/-- Fréchet–Hoeffding lower bound along the diagonal: `max(2u - 1, 0) ≤ C.diagSection u`. -/
theorem max_two_mul_sub_one_le_diagSection (C : Copula) (u : unitInterval) :
    max (2 * (u : ℝ) - 1) 0 ≤ C.diagSection u := by
  have h := C.frechetLower_le u u
  have h2 : (u : ℝ) + u - 1 = 2 * (u : ℝ) - 1 := by ring
  rwa [h2] at h

/-- Fréchet–Hoeffding upper bound along the diagonal: `C.diagSection u ≤ u`. -/
theorem diagSection_le (C : Copula) (u : unitInterval) : C.diagSection u ≤ u := C.le_left u u

/-- Monotonicity of the diagonal section `C.diagSection`. -/
theorem monotone_diagSection (C : Copula) : Monotone C.diagSection :=
  fun _ _ hu ↦ C.mono hu hu

/-- `2`-Lipschitz increment bound for `C.diagSection` when `u₁ ≤ u₂`. -/
theorem diagSection_sub_le (C : Copula) {u₁ u₂ : unitInterval} (hu : u₁ ≤ u₂) :
    C.diagSection u₂ - C.diagSection u₁ ≤ 2 * ((u₂ : ℝ) - u₁) := by
  have hu' : 0 ≤ (u₂ : ℝ) - u₁ := sub_nonneg.mpr hu
  have h := (le_abs_self _).trans (C.abs_sub_le u₁ u₂ u₁ u₂)
  rw [abs_of_nonneg hu'] at h
  dsimp only [diagSection]
  linarith

/-- Coordinate-transpose invariance of the diagonal section. -/
@[simp] theorem diagSection_swap (C : Copula) : C.swap.diagSection = C.diagSection := by
  ext u; simp

/-- Survival identity for diagonal sections:
`C.survival.diagSection u = 2 * u - 1 + C.diagSection (1 - u)`. -/
theorem diagSection_survival (C : Copula) (u : unitInterval) :
    C.survival.diagSection u = 2 * (u : ℝ) - 1 + C.diagSection (unitInterval.symm u) := by
  simp only [diagSection_apply, survival_apply]; ring

/-- The diagonal section of the independence copula is `u ↦ u ^ 2`. -/
theorem diagSection_indep (u : unitInterval) :
    Copula.indep.diagSection u = (u : ℝ) ^ 2 := by simp [sq]

/-- The diagonal section of `Copula.frechetUpper` is the identity `u ↦ u`. -/
theorem diagSection_frechetUpper (u : unitInterval) :
    Copula.frechetUpper.diagSection u = u := by simp

/-- The diagonal section of `Copula.frechetLower` is `u ↦ max (2 * u - 1) 0`. -/
theorem diagSection_frechetLower (u : unitInterval) :
    Copula.frechetLower.diagSection u = max (2 * (u : ℝ) - 1) 0 := by
  simp only [diagSection_apply, frechetLower_apply]
  congr 1; ring

end Copula

/-- Predicate asserting that `δ : unitInterval → ℝ` is a **copula diagonal**:
`δ 0 = 0`, `δ 1 = 1`, `δ u ≤ u` for all `u`, `δ` is monotone, and `δ u₂ - δ u₁ ≤ 2 (u₂ - u₁)`
whenever `u₁ ≤ u₂`. -/
def IsCopulaDiagonal (δ : unitInterval → ℝ) : Prop :=
  δ 0 = 0 ∧ δ 1 = 1 ∧ (∀ u, δ u ≤ u) ∧ Monotone δ ∧
    ∀ ⦃u₁ u₂ : unitInterval⦄, u₁ ≤ u₂ → δ u₂ - δ u₁ ≤ 2 * ((u₂ : ℝ) - u₁)

/-- Defining characterization of `IsCopulaDiagonal`. -/
@[simp, grind =]
theorem isCopulaDiagonal_iff {δ : unitInterval → ℝ} :
    IsCopulaDiagonal δ ↔ δ 0 = 0 ∧ δ 1 = 1 ∧ (∀ u, δ u ≤ u) ∧ Monotone δ ∧
      ∀ ⦃u₁ u₂ : unitInterval⦄, u₁ ≤ u₂ → δ u₂ - δ u₁ ≤ 2 * ((u₂ : ℝ) - u₁) :=
  Iff.rfl

/-- Every copula diagonal is nonnegative on `unitInterval`. -/
theorem IsCopulaDiagonal.nonneg {δ : unitInterval → ℝ} (hδ : IsCopulaDiagonal δ)
    (u : unitInterval) : 0 ≤ δ u := by
  rw [← hδ.1]
  exact hδ.2.2.2.1 (unitInterval.nonneg' (t := u))

/-- Every copula diagonal satisfies the lower Fréchet bound `max(2u - 1, 0) ≤ δ u`. -/
theorem IsCopulaDiagonal.max_two_mul_sub_one_le {δ : unitInterval → ℝ} (hδ : IsCopulaDiagonal δ)
    (u : unitInterval) : max (2 * (u : ℝ) - 1) 0 ≤ δ u := by
  refine max_le ?_ (hδ.nonneg u)
  have h := hδ.2.2.2.2 (unitInterval.le_one' (t := u))
  rw [hδ.2.1, Icc.coe_one] at h
  linarith

/-- Every copula diagonal is `2`-Lipschitz on `unitInterval`. -/
theorem IsCopulaDiagonal.abs_sub_le {δ : unitInterval → ℝ} (hδ : IsCopulaDiagonal δ)
    (u₁ u₂ : unitInterval) : |δ u₂ - δ u₁| ≤ 2 * |(u₂ : ℝ) - u₁| := by
  rcases le_total u₁ u₂ with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (hδ.2.2.2.1 hu)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu))]
    exact hδ.2.2.2.2 hu
  · rw [abs_sub_comm (δ u₂), abs_sub_comm (u₂ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (hδ.2.2.2.1 hu)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu))]
    exact hδ.2.2.2.2 hu

/-- For every bivariate copula `C`, its diagonal section `C.diagSection` is a copula diagonal. -/
theorem Copula.isCopulaDiagonal_diagSection (C : Copula) : IsCopulaDiagonal C.diagSection :=
  ⟨C.diagSection_zero, C.diagSection_one, C.diagSection_le, C.monotone_diagSection,
    fun _ _ hu ↦ C.diagSection_sub_le hu⟩

/-- Non-vacuity witness: `u ↦ u²` is a copula diagonal strictly below the identity at `1 / 2`. -/
theorem exists_isCopulaDiagonal :
    ∃ δ : unitInterval → ℝ, IsCopulaDiagonal δ ∧ ∃ u : unitInterval, δ u < u := by
  refine ⟨Copula.indep.diagSection, Copula.indep.isCopulaDiagonal_diagSection,
    ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  simp; norm_num

/-- Non-tautology witness: there exists a `[0, 1]`-valued function on `unitInterval` fixing `0`
and `1` that is not a copula diagonal. -/
theorem exists_not_isCopulaDiagonal :
    ∃ δ : unitInterval → ℝ,
      δ 0 = 0 ∧ δ 1 = 1 ∧ (∀ u, δ u ∈ Set.Icc 0 1) ∧ ¬ IsCopulaDiagonal δ := by
  refine ⟨fun u ↦ Real.sqrt u, by simp, by simp,
    fun u ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (unitInterval.le_one u)⟩, fun hδ ↦ ?_⟩
  have h := hδ.2.2.1 ⟨1 / 4, by norm_num, by norm_num⟩
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at h
  rw [hsq] at h
  norm_num at h

/-- Axiom-independence witness: `u ↦ u ^ 3` satisfies `δ 0 = 0`, `δ 1 = 1`, `δ u ≤ u`, and
`Monotone δ`, yet violates the `2`-Lipschitz condition and hence is not a copula diagonal. -/
theorem exists_monotone_le_id_not_isCopulaDiagonal :
    ∃ δ : unitInterval → ℝ, δ 0 = 0 ∧ δ 1 = 1 ∧ (∀ u, δ u ≤ u) ∧ Monotone δ ∧
      ¬ IsCopulaDiagonal δ := by
  refine ⟨fun u ↦ (u : ℝ) ^ 3, by simp, by simp, fun u ↦ ?_, fun u₁ u₂ hu ↦ ?_, fun hδ ↦ ?_⟩
  · nlinarith [unitInterval.nonneg u, unitInterval.le_one u, sq_nonneg (u : ℝ)]
  · exact pow_le_pow_left₀ (unitInterval.nonneg u₁) hu 3
  · have h := hδ.2.2.2.2 (show (⟨3 / 4, by norm_num, by norm_num⟩ : unitInterval) ≤ 1 from
      unitInterval.le_one')
    simp only [Icc.coe_one] at h
    norm_num at h

private lemma fredricksNelsen_rect_nonneg {δ : unitInterval → ℝ} (hδ : IsCopulaDiagonal δ)
    {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    let K (u v : unitInterval) : ℝ := min (min (u : ℝ) v) ((δ u + δ v) / 2)
    0 ≤ K u₂ v₂ - K u₂ v₁ - K u₁ v₂ + K u₁ v₁ := by
  intro K
  have hK_symm (u v : unitInterval) : K u v = K v u := by
    simp only [K, min_comm (u : ℝ) v, add_comm (δ u) (δ v)]
  have hK_diag (u : unitInterval) : K u u = δ u := by
    simp only [K, min_self]
    have hle := hδ.2.2.1 u
    rw [min_eq_right (by linarith)]; ring
  have h_above {s₁ s₂ r₁ r₂ : unitInterval} (hs : s₁ ≤ s₂) (hsr : s₂ ≤ r₁) (hr : r₁ ≤ r₂) :
      0 ≤ K s₂ r₂ - K s₂ r₁ - K s₁ r₂ + K s₁ r₁ := by
    let a (t : unitInterval) : ℝ := δ t / 2
    let b (t : unitInterval) : ℝ := (t : ℝ) - δ t / 2
    have ha_mono {t₁ t₂ : unitInterval} (ht : t₁ ≤ t₂) : a t₁ ≤ a t₂ := by
      dsimp only [a]; linarith [hδ.2.2.2.1 ht]
    have hb_mono {t₁ t₂ : unitInterval} (ht : t₁ ≤ t₂) : b t₁ ≤ b t₂ := by
      dsimp only [b]; linarith [hδ.2.2.2.2 ht]
    have hK_eq {u v : unitInterval} (huv : u ≤ v) : K u v = a u + min (b u) (a v) := by
      have huv' : (u : ℝ) ≤ v := huv
      simp only [K, min_eq_left huv']
      rcases le_total (b u) (a v) with hba | hba
      · rw [min_eq_left hba, min_eq_left (by dsimp [a, b] at hba; linarith)]; dsimp [a, b]; ring
      · rw [min_eq_right hba, min_eq_right (by dsimp [a, b] at hba; linarith)]; dsimp [a]; ring
    rw [hK_eq (hsr.trans hr), hK_eq hsr, hK_eq (hs.trans (hsr.trans hr)), hK_eq (hs.trans hsr)]
    have hlin : (a s₂ + min (b s₂) (a r₂)) - (a s₂ + min (b s₂) (a r₁)) -
          (a s₁ + min (b s₁) (a r₂)) + (a s₁ + min (b s₁) (a r₁)) =
        min (b s₂) (a r₂) - min (b s₂) (a r₁) - min (b s₁) (a r₂) + min (b s₁) (a r₁) := by ring
    rw [hlin]
    have hbs := hb_mono hs; have har := ha_mono hr
    rcases le_total (b s₁) (a r₁) with h11 | h11 <;>
      rcases le_total (b s₁) (a r₂) with h12 | h12 <;>
      rcases le_total (b s₂) (a r₁) with h21 | h21 <;>
      rcases le_total (b s₂) (a r₂) with h22 | h22 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have h_below {s₁ s₂ r₁ r₂ : unitInterval} (hr : r₁ ≤ r₂) (hrs : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
      0 ≤ K s₂ r₂ - K s₂ r₁ - K s₁ r₂ + K s₁ r₁ := by
    rw [hK_symm s₂ r₂, hK_symm s₂ r₁, hK_symm s₁ r₂, hK_symm s₁ r₁]
    linarith [h_above hr hrs hs]
  have h_sq {s t : unitInterval} (hst : s ≤ t) : 0 ≤ K t t - K t s - K s t + K s s := by
    have hst' : (s : ℝ) ≤ t := hst
    rw [hK_diag t, hK_diag s, hK_symm t s]
    have hKs : K s t = min (s : ℝ) ((δ s + δ t) / 2) := by simp [K, min_eq_left hst']
    rw [hKs]
    rcases le_total (s : ℝ) ((δ s + δ t) / 2) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have h_split_u {a m b c d : unitInterval}
      (h1 : 0 ≤ K m d - K m c - K a d + K a c)
      (h2 : 0 ≤ K b d - K b c - K m d + K m c) :
      0 ≤ K b d - K b c - K a d + K a c := by linarith
  have h_split_v {a b c m d : unitInterval}
      (h1 : 0 ≤ K b m - K b c - K a m + K a c)
      (h2 : 0 ≤ K b d - K b m - K a d + K a m) :
      0 ≤ K b d - K b c - K a d + K a c := by linarith
  have h_strip {a b : unitInterval} (hab : a ≤ b) :
      (b ≤ v₁ ∨ (v₁ ≤ a ∧ b ≤ v₂) ∨ v₂ ≤ a) →
      0 ≤ K b v₂ - K b v₁ - K a v₂ + K a v₁ := by
    rintro (hb1 | ⟨ha1, hb2⟩ | ha2)
    · exact h_above hab hb1 hv
    · exact h_split_v (h_below ha1 le_rfl hab)
        (h_split_v (h_sq hab) (h_above hab le_rfl hb2))
    · exact h_below hv ha2 hab
  rcases le_total u₂ v₁ with hu2v1 | hv1u2
  · exact h_strip hu (Or.inl hu2v1)
  · rcases le_total v₂ u₁ with hv2u1 | hu1v2
    · exact h_strip hu (Or.inr (Or.inr hv2u1))
    · rcases le_total u₁ v₁ with hu1v1 | hv1u1
      · rcases le_total v₂ u₂ with hv2u2 | hu2v2
        · exact h_split_u (h_strip hu1v1 (Or.inl le_rfl))
            (h_split_u (h_strip hv (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)))
              (h_strip hv2u2 (Or.inr (Or.inr le_rfl))))
        · exact h_split_u (h_strip hu1v1 (Or.inl le_rfl))
            (h_strip hv1u2 (Or.inr (Or.inl ⟨le_rfl, hu2v2⟩)))
      · rcases le_total v₂ u₂ with hv2u2 | hu2v2
        · exact h_split_u (h_strip hu1v2 (Or.inr (Or.inl ⟨hv1u1, le_rfl⟩)))
            (h_strip hv2u2 (Or.inr (Or.inr le_rfl)))
        · exact h_strip hu (Or.inr (Or.inl ⟨hv1u1, hu2v2⟩))

namespace Copula

/-- The **Fredricks–Nelsen diagonal copula** `K_δ(u, v) = min(min(u, v), (δ(u) + δ(v)) / 2)`
reconstructing a symmetric bivariate copula from any copula diagonal `δ`. -/
def fredricksNelsen (δ : unitInterval → ℝ) (hδ : IsCopulaDiagonal δ) : Copula where
  toFun u v := min (min (u : ℝ) v) ((δ u + δ v) / 2)
  zero_right' u := by
    simp only [Icc.coe_zero, min_eq_right (unitInterval.nonneg u), hδ.1, add_zero]
    exact min_eq_left (div_nonneg (hδ.nonneg u) (by norm_num))
  zero_left' v := by
    simp only [Icc.coe_zero, min_eq_left (unitInterval.nonneg v), hδ.1, zero_add]
    exact min_eq_left (div_nonneg (hδ.nonneg v) (by norm_num))
  one_right' u := by
    simp only [Icc.coe_one, min_eq_left (unitInterval.le_one u), hδ.2.1]
    have hlow := (le_max_left _ _).trans (hδ.max_two_mul_sub_one_le u)
    exact min_eq_left (by linarith)
  one_left' v := by
    simp only [Icc.coe_one, min_eq_right (unitInterval.le_one v), hδ.2.1]
    have hlow := (le_max_left _ _).trans (hδ.max_two_mul_sub_one_le v)
    exact min_eq_left (by linarith)
  rectVol_nonneg' _ _ _ _ hu hv := fredricksNelsen_rect_nonneg hδ hu hv

/-- Pointwise evaluation of `Copula.fredricksNelsen`. -/
@[simp, grind =]
theorem fredricksNelsen_apply (δ : unitInterval → ℝ) (hδ : IsCopulaDiagonal δ)
    (u v : unitInterval) :
    fredricksNelsen δ hδ u v = min (min (u : ℝ) v) ((δ u + δ v) / 2) := by
  rw [← toFun_eq_coe]; rfl

/-- Every Fredricks–Nelsen copula is symmetric under coordinate transposition. -/
@[simp]
theorem swap_fredricksNelsen (δ : unitInterval → ℝ) (hδ : IsCopulaDiagonal δ) :
    (fredricksNelsen δ hδ).swap = fredricksNelsen δ hδ := by
  ext u v; simp [min_comm (v : ℝ) u, add_comm (δ v) (δ u)]

/-- The diagonal section of `Copula.fredricksNelsen δ hδ` recovers `δ` identically. -/
@[simp]
theorem diagSection_fredricksNelsen (δ : unitInterval → ℝ) (hδ : IsCopulaDiagonal δ) :
    (fredricksNelsen δ hδ).diagSection = δ := by
  ext u
  simp only [diagSection_apply, fredricksNelsen_apply, min_self]
  have hle := hδ.2.2.1 u
  rw [min_eq_right (by linarith)]; ring

end Copula

/-- **Fredricks–Nelsen characterization of copula diagonals**: a function `δ : unitInterval → ℝ`
is the diagonal section of some bivariate copula if and only if `IsCopulaDiagonal δ`. -/
theorem exists_copula_diagSection_eq_iff {δ : unitInterval → ℝ} :
    (∃ C : Copula, C.diagSection = δ) ↔ IsCopulaDiagonal δ :=
  ⟨fun ⟨C, hC⟩ ↦ hC ▸ C.isCopulaDiagonal_diagSection,
    fun hδ ↦ ⟨Copula.fredricksNelsen δ hδ, Copula.diagSection_fredricksNelsen δ hδ⟩⟩

end DiagonalSection

/-! ### 2. Dual of a Copula, Co-Copula, and Blomqvist's Medial Correlation Coefficient -/

section DualAndBlomqvist

namespace Copula

/-- The **dual of a copula** `C̃(u, v) = u + v - C(u, v)`. -/
def dual (C : Copula) (u v : unitInterval) : ℝ := (u : ℝ) + v - C u v

/-- Pointwise evaluation of `Copula.dual`. -/
@[simp, grind =]
theorem dual_apply (C : Copula) (u v : unitInterval) : C.dual u v = (u : ℝ) + v - C u v := (rfl)

/-- The **co-copula** `C*(u, v) = 1 - C(1 - u, 1 - v)` of a bivariate copula `C`. -/
def coCopula (C : Copula) (u v : unitInterval) : ℝ :=
  1 - C (unitInterval.symm u) (unitInterval.symm v)

/-- Pointwise evaluation of `Copula.coCopula`. -/
@[simp, grind =]
theorem coCopula_apply (C : Copula) (u v : unitInterval) :
    C.coCopula u v = 1 - C (unitInterval.symm u) (unitInterval.symm v) := (rfl)

/-- Pointwise comparison `C(u, v) ≤ C.dual u v`. -/
theorem le_dual (C : Copula) (u v : unitInterval) : C u v ≤ C.dual u v := by
  rw [dual_apply]; linarith [C.le_left u v, C.le_right u v]

/-- Every dual of a copula is bounded above by `1`. -/
theorem dual_le_one (C : Copula) (u v : unitInterval) : C.dual u v ≤ 1 := by
  rw [dual_apply]
  have h := (le_max_left _ _).trans (C.frechetLower_le u v)
  linarith

/-- Every dual of a copula maps `unitInterval × unitInterval` into `Set.Icc 0 1`. -/
theorem dual_mem_Icc (C : Copula) (u v : unitInterval) : C.dual u v ∈ Set.Icc 0 1 :=
  ⟨(C.nonneg u v).trans (C.le_dual u v), C.dual_le_one u v⟩

/-- Every co-copula maps `unitInterval × unitInterval` into `Set.Icc 0 1`. -/
theorem coCopula_mem_Icc (C : Copula) (u v : unitInterval) : C.coCopula u v ∈ Set.Icc 0 1 := by
  rw [coCopula_apply]
  have h0 := C.nonneg (unitInterval.symm u) (unitInterval.symm v)
  have h1 := C.le_one (unitInterval.symm u) (unitInterval.symm v)
  exact ⟨by linarith, by linarith⟩

/-- **Co-copula / survival-dual identity**: `C*(u, v) = (Ĉ)̃(u, v) = u + v - Ĉ(u, v)`. -/
theorem coCopula_eq_dual_survival (C : Copula) (u v : unitInterval) :
    C.coCopula u v = C.survival.dual u v := by
  simp only [coCopula_apply, dual_apply, survival_apply]; ring

/-- Boundary evaluation `C.dual 1 0 = 1`. -/
theorem dual_one_zero (C : Copula) : C.dual 1 0 = 1 := by simp

/-- Boundary evaluation `C.coCopula 1 0 = 1`. -/
theorem coCopula_one_zero (C : Copula) : C.coCopula 1 0 = 1 := by simp

/-- For every copula `C`, `C.dual` is **not** a bivariate copula (`C.dual 1 0 = 1 ≠ 0`). -/
theorem not_isCopula_dual (C : Copula) : ¬ IsCopula C.dual := fun h ↦ by
  have h0 := (isCopula_iff.mp h).1 1
  rw [dual_one_zero] at h0
  exact one_ne_zero h0

/-- For every bivariate copula `C`, `C.coCopula` is **not** a bivariate copula
(`C.coCopula 1 0 = 1 ≠ 0`). -/
theorem not_isCopula_coCopula (C : Copula) : ¬ IsCopula C.coCopula := fun h ↦ by
  have h0 := (isCopula_iff.mp h).1 1
  rw [coCopula_one_zero] at h0
  exact one_ne_zero h0

/-- **Blomqvist's medial correlation coefficient** (Blomqvist's beta)
`β(C) = 4 C(1 / 2, 1 / 2) - 1`. -/
def blomqvistBeta (C : Copula) : ℝ :=
  4 * C ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ - 1

/-- Definitional unfolding of `Copula.blomqvistBeta`. -/
theorem blomqvistBeta_def (C : Copula) :
    C.blomqvistBeta =
      4 * C ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ - 1 := (rfl)

/-- Expression of Blomqvist's beta via `C.diagSection`. -/
theorem blomqvistBeta_eq_diagSection (C : Copula) :
    C.blomqvistBeta = 4 * C.diagSection ⟨1 / 2, by norm_num, by norm_num⟩ - 1 := (rfl)

/-- Blomqvist's beta lies in `[-1, 1]` for every bivariate copula `C`. -/
theorem blomqvistBeta_mem_Icc (C : Copula) : C.blomqvistBeta ∈ Set.Icc (-1) 1 := by
  rw [blomqvistBeta_def]
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 ≤ C m m := C.nonneg m m
  have h1 : C m m ≤ 1 / 2 := C.le_left m m
  exact ⟨by linarith, by linarith⟩

/-- Concordance monotonicity of Blomqvist's beta. -/
theorem blomqvistBeta_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) :
    C₁.blomqvistBeta ≤ C₂.blomqvistBeta := by
  rw [blomqvistBeta_def, blomqvistBeta_def]
  linarith [h ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩]

/-- Coordinate-transpose invariance of Blomqvist's beta. -/
@[simp] theorem blomqvistBeta_swap (C : Copula) : C.swap.blomqvistBeta = C.blomqvistBeta := by
  rw [blomqvistBeta_def, blomqvistBeta_def, swap_apply]

/-- Survival-copula invariance of Blomqvist's beta. -/
@[simp] theorem blomqvistBeta_survival (C : Copula) :
    C.survival.blomqvistBeta = C.blomqvistBeta := by
  rw [blomqvistBeta_def, blomqvistBeta_def, survival_apply]
  have hsymm : unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext; simp [unitInterval.coe_symm_eq]; norm_num
  rw [hsymm]; ring

/-- Affine linearity of Blomqvist's beta under convex mixtures of copulas. -/
@[simp] theorem blomqvistBeta_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (Copula.mix t C₁ C₂).blomqvistBeta =
      (1 - (t : ℝ)) * C₁.blomqvistBeta + (t : ℝ) * C₂.blomqvistBeta := by
  rw [blomqvistBeta_def, blomqvistBeta_def, blomqvistBeta_def, mix_apply]; ring

/-- Blomqvist's beta of `Copula.frechetLower` equals `-1`. -/
@[simp] theorem blomqvistBeta_frechetLower : Copula.frechetLower.blomqvistBeta = -1 := by
  rw [blomqvistBeta_def, frechetLower_apply]; norm_num

/-- Blomqvist's beta of `Copula.indep` equals `0`. -/
@[simp] theorem blomqvistBeta_indep : Copula.indep.blomqvistBeta = 0 := by
  rw [blomqvistBeta_def, indep_apply]; norm_num

/-- Blomqvist's beta of `Copula.frechetUpper` equals `1`. -/
@[simp] theorem blomqvistBeta_frechetUpper : Copula.frechetUpper.blomqvistBeta = 1 := by
  rw [blomqvistBeta_def, frechetUpper_apply]; norm_num

/-- Blomqvist's beta of the Farlie–Gumbel–Morgenstern copula `Copula.fgm θ hθ` equals `θ / 4`. -/
@[simp] theorem blomqvistBeta_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).blomqvistBeta = θ / 4 := by
  rw [blomqvistBeta_def, fgm_apply]; norm_num; ring

end Copula

end DualAndBlomqvist

/-! ### 3. Lower and Upper Tail-Dependence Quotients and Coefficients -/

section TailDependence

namespace Copula

/-- The **lower tail quotient** `q_L(C, u) = C.cdf u u / u` for `u : ℝ`, agreeing with
`C(u, u) / u` for `u ∈ (0, 1)`. -/
def lowerTailQuotient (C : Copula) (u : ℝ) : ℝ := C.cdf u u / u

/-- Definitional unfolding of `Copula.lowerTailQuotient`. -/
theorem lowerTailQuotient_def (C : Copula) (u : ℝ) : C.lowerTailQuotient u = C.cdf u u / u := (rfl)

/-- Evaluation of `Copula.lowerTailQuotient` at a coerced `u : unitInterval`. -/
@[simp, grind =]
theorem lowerTailQuotient_coe (C : Copula) (u : unitInterval) :
    C.lowerTailQuotient u = C u u / (u : ℝ) := by
  rw [lowerTailQuotient_def, cdf_coe]

/-- On `Set.Icc 0 1`, `C.lowerTailQuotient u = C ⟨u, hu⟩ ⟨u, hu⟩ / u`. -/
theorem lowerTailQuotient_of_mem_Icc (C : Copula) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    C.lowerTailQuotient u = C ⟨u, hu⟩ ⟨u, hu⟩ / u := by
  rw [lowerTailQuotient_def, cdf_of_mem_Icc C hu hu]

/-- On `Set.Ioo 0 1`, `C.lowerTailQuotient u = C ⟨u, _⟩ ⟨u, _⟩ / u`. -/
theorem lowerTailQuotient_of_mem_Ioo (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    C.lowerTailQuotient u = C ⟨u, ⟨hu.1.le, hu.2.le⟩⟩ ⟨u, ⟨hu.1.le, hu.2.le⟩⟩ / u :=
  C.lowerTailQuotient_of_mem_Icc ⟨hu.1.le, hu.2.le⟩

/-- The **upper tail quotient** `q_U(C, u) = (1 - 2u + C.cdf u u) / (1 - u)` for `u : ℝ`, agreeing
with `(1 - 2u + C(u, u)) / (1 - u)` for `u ∈ (0, 1)`. -/
def upperTailQuotient (C : Copula) (u : ℝ) : ℝ := (1 - 2 * u + C.cdf u u) / (1 - u)

/-- Definitional unfolding of `Copula.upperTailQuotient`. -/
theorem upperTailQuotient_def (C : Copula) (u : ℝ) :
    C.upperTailQuotient u = (1 - 2 * u + C.cdf u u) / (1 - u) := (rfl)

/-- Evaluation of `Copula.upperTailQuotient` at a coerced `u : unitInterval`. -/
@[simp, grind =]
theorem upperTailQuotient_coe (C : Copula) (u : unitInterval) :
    C.upperTailQuotient u = (1 - 2 * (u : ℝ) + C u u) / (1 - (u : ℝ)) := by
  rw [upperTailQuotient_def, cdf_coe]

/-- On `Set.Icc 0 1`, `C.upperTailQuotient u = (1 - 2 * u + C ⟨u, hu⟩ ⟨u, hu⟩) / (1 - u)`. -/
theorem upperTailQuotient_of_mem_Icc (C : Copula) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    C.upperTailQuotient u = (1 - 2 * u + C ⟨u, hu⟩ ⟨u, hu⟩) / (1 - u) := by
  rw [upperTailQuotient_def, cdf_of_mem_Icc C hu hu]

/-- On `Set.Ioo 0 1`, `C.upperTailQuotient u = (1 - 2 * u + C ⟨u, _⟩ ⟨u, _⟩) / (1 - u)`. -/
theorem upperTailQuotient_of_mem_Ioo (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    C.upperTailQuotient u =
      (1 - 2 * u + C ⟨u, ⟨hu.1.le, hu.2.le⟩⟩ ⟨u, ⟨hu.1.le, hu.2.le⟩⟩) / (1 - u) :=
  C.upperTailQuotient_of_mem_Icc ⟨hu.1.le, hu.2.le⟩

/-- Survival duality for tail quotients on `[0, 1]`:
`C.upperTailQuotient u = C.survival.lowerTailQuotient (1 - u)`. -/
theorem upperTailQuotient_eq_survival (C : Copula) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    C.upperTailQuotient u = C.survival.lowerTailQuotient (1 - u) := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [C.upperTailQuotient_of_mem_Icc hu, C.survival.lowerTailQuotient_of_mem_Icc hu',
    survival_apply]
  have hsymm : unitInterval.symm ⟨1 - u, hu'⟩ = ⟨u, hu⟩ := by
    ext; simp [unitInterval.coe_symm_eq]
  rw [hsymm]
  congr 1; ring

/-- For every `u ∈ (0, 1)`, `C.lowerTailQuotient u ∈ [0, 1]`. -/
theorem lowerTailQuotient_mem_Icc (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    C.lowerTailQuotient u ∈ Set.Icc 0 1 := by
  let u' : unitInterval := ⟨u, ⟨hu.1.le, hu.2.le⟩⟩
  rw [C.lowerTailQuotient_of_mem_Ioo hu]
  exact ⟨div_nonneg (C.nonneg u' u') hu.1.le, (div_le_one hu.1).mpr (C.le_left u' u')⟩

/-- For every `u ∈ (0, 1)`, `C.upperTailQuotient u ∈ [0, 1]`. -/
theorem upperTailQuotient_mem_Icc (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    C.upperTailQuotient u ∈ Set.Icc 0 1 := by
  rw [C.upperTailQuotient_eq_survival ⟨hu.1.le, hu.2.le⟩]
  exact C.survival.lowerTailQuotient_mem_Icc ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Coordinate-transpose invariance of `Copula.lowerTailQuotient`. -/
@[simp] theorem lowerTailQuotient_swap (C : Copula) (u : ℝ) :
    C.swap.lowerTailQuotient u = C.lowerTailQuotient u := by
  simp [lowerTailQuotient_def, cdf_def]

/-- Coordinate-transpose invariance of `Copula.upperTailQuotient`. -/
@[simp] theorem upperTailQuotient_swap (C : Copula) (u : ℝ) :
    C.swap.upperTailQuotient u = C.upperTailQuotient u := by
  simp [upperTailQuotient_def, cdf_def]

/-- Predicate asserting that `C` has **lower tail-dependence coefficient** `c`:
`C.lowerTailQuotient u → c` as `u → 0` within `Set.Ioo 0 1`. -/
def HasLowerTailDep (C : Copula) (c : ℝ) : Prop :=
  Tendsto C.lowerTailQuotient (𝓝[Set.Ioo 0 1] 0) (𝓝 c)

/-- Defining characterization of `Copula.HasLowerTailDep`. -/
@[simp, grind =]
theorem hasLowerTailDep_iff {C : Copula} {c : ℝ} :
    C.HasLowerTailDep c ↔ Tendsto C.lowerTailQuotient (𝓝[Set.Ioo 0 1] 0) (𝓝 c) := Iff.rfl

/-- Characterization of `HasLowerTailDep` using the right-sided filter `𝓝[>] 0`. -/
theorem hasLowerTailDep_iff_nhdsGT {C : Copula} {c : ℝ} :
    C.HasLowerTailDep c ↔ Tendsto C.lowerTailQuotient (𝓝[>] 0) (𝓝 c) := by
  rw [hasLowerTailDep_iff, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]

/-- Predicate asserting that `C` has **upper tail-dependence coefficient** `c`:
`C.upperTailQuotient u → c` as `u → 1` within `Set.Ioo 0 1`. -/
def HasUpperTailDep (C : Copula) (c : ℝ) : Prop :=
  Tendsto C.upperTailQuotient (𝓝[Set.Ioo 0 1] 1) (𝓝 c)

/-- Defining characterization of `Copula.HasUpperTailDep`. -/
@[simp, grind =]
theorem hasUpperTailDep_iff {C : Copula} {c : ℝ} :
    C.HasUpperTailDep c ↔ Tendsto C.upperTailQuotient (𝓝[Set.Ioo 0 1] 1) (𝓝 c) := Iff.rfl

/-- Characterization of `HasUpperTailDep` using the left-sided filter `𝓝[<] 1`. -/
theorem hasUpperTailDep_iff_nhdsLT {C : Copula} {c : ℝ} :
    C.HasUpperTailDep c ↔ Tendsto C.upperTailQuotient (𝓝[<] 1) (𝓝 c) := by
  rw [hasUpperTailDep_iff, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]

/-- Uniqueness of the lower tail-dependence coefficient when it exists. -/
theorem HasLowerTailDep.unique {C : Copula} {c₁ c₂ : ℝ}
    (h₁ : C.HasLowerTailDep c₁) (h₂ : C.HasLowerTailDep c₂) : c₁ = c₂ := by
  rw [hasLowerTailDep_iff_nhdsGT] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

/-- Uniqueness of the upper tail-dependence coefficient when it exists. -/
theorem HasUpperTailDep.unique {C : Copula} {c₁ c₂ : ℝ}
    (h₁ : C.HasUpperTailDep c₁) (h₂ : C.HasUpperTailDep c₂) : c₁ = c₂ := by
  rw [hasUpperTailDep_iff_nhdsLT] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

/-- **Survival duality for tail-dependence coefficients**: `C` has upper tail-dependence
coefficient `λ` if and only if `C.survival` has lower tail-dependence coefficient `λ`. -/
theorem hasUpperTailDep_iff_survival {C : Copula} {c : ℝ} :
    C.HasUpperTailDep c ↔ C.survival.HasLowerTailDep c := by
  rw [hasUpperTailDep_iff, hasLowerTailDep_iff]
  have hmaps : Set.MapsTo (fun u : ℝ ↦ 1 - u) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
    fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  have htend (a : ℝ) :
      Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[Set.Ioo 0 1] a) (𝓝[Set.Ioo 0 1] (1 - a)) :=
    ((continuous_const.sub continuous_id).tendsto a).inf (tendsto_principal_principal.mpr hmaps)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (h.comp (by simpa using htend 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [Function.comp_apply, C.upperTailQuotient_eq_survival hv', sub_sub_cancel]
  · refine (h.comp (by simpa using htend 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (C.upperTailQuotient_eq_survival ⟨hu.1.le, hu.2.le⟩).symm

/-- Every lower tail-dependence coefficient lies in `[0, 1]`. -/
theorem HasLowerTailDep.mem_Icc {C : Copula} {c : ℝ} (h : C.HasLowerTailDep c) :
    c ∈ Set.Icc 0 1 := by
  have hne : Filter.NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; infer_instance
  refine isClosed_Icc.mem_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using C.lowerTailQuotient_mem_Icc hu

/-- Every upper tail-dependence coefficient lies in `[0, 1]`. -/
theorem HasUpperTailDep.mem_Icc {C : Copula} {c : ℝ} (h : C.HasUpperTailDep c) :
    c ∈ Set.Icc 0 1 :=
  (hasUpperTailDep_iff_survival.mp h).mem_Icc

/-- Transpose invariance of `HasLowerTailDep`. -/
theorem hasLowerTailDep_swap_iff {C : Copula} {c : ℝ} :
    C.swap.HasLowerTailDep c ↔ C.HasLowerTailDep c := by
  have heq : C.swap.lowerTailQuotient = C.lowerTailQuotient := funext C.lowerTailQuotient_swap
  rw [hasLowerTailDep_iff, hasLowerTailDep_iff, heq]

/-- Transpose invariance of `HasUpperTailDep`. -/
theorem hasUpperTailDep_swap_iff {C : Copula} {c : ℝ} :
    C.swap.HasUpperTailDep c ↔ C.HasUpperTailDep c := by
  have heq : C.swap.upperTailQuotient = C.upperTailQuotient := funext C.upperTailQuotient_swap
  rw [hasUpperTailDep_iff, hasUpperTailDep_iff, heq]

/-- Concordance monotonicity of lower tail-dependence coefficients. -/
theorem HasLowerTailDep.le_of_le {C₁ C₂ : Copula} {c₁ c₂ : ℝ} (hC : C₁ ≤ C₂)
    (h₁ : C₁.HasLowerTailDep c₁) (h₂ : C₂.HasLowerTailDep c₂) : c₁ ≤ c₂ := by
  have hne : Filter.NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; infer_instance
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [C₁.lowerTailQuotient_of_mem_Ioo hu, C₂.lowerTailQuotient_of_mem_Ioo hu]
  exact div_le_div_of_nonneg_right (hC _ _) hu.1.le

/-- Concordance monotonicity of upper tail-dependence coefficients. -/
theorem HasUpperTailDep.le_of_le {C₁ C₂ : Copula} {c₁ c₂ : ℝ} (hC : C₁ ≤ C₂)
    (h₁ : C₁.HasUpperTailDep c₁) (h₂ : C₂.HasUpperTailDep c₂) : c₁ ≤ c₂ := by
  have hsurv : C₁.survival ≤ C₂.survival := by
    simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone hC
  exact (hasUpperTailDep_iff_survival.mp h₁).le_of_le hsurv (hasUpperTailDep_iff_survival.mp h₂)

/-- Convex mixture linearity of lower tail-dependence coefficients. -/
theorem HasLowerTailDep.mix {C₁ C₂ : Copula} {c₁ c₂ : ℝ} (t : unitInterval)
    (h₁ : C₁.HasLowerTailDep c₁) (h₂ : C₂.HasLowerTailDep c₂) :
    (Copula.mix t C₁ C₂).HasLowerTailDep ((1 - (t : ℝ)) * c₁ + (t : ℝ) * c₂) := by
  rw [hasLowerTailDep_iff] at h₁ h₂ ⊢
  refine ((h₁.const_mul (1 - (t : ℝ))).add (h₂.const_mul (t : ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [C₁.lowerTailQuotient_of_mem_Ioo hu, C₂.lowerTailQuotient_of_mem_Ioo hu,
    (Copula.mix t C₁ C₂).lowerTailQuotient_of_mem_Ioo hu, mix_apply]
  ring

/-- Convex mixture linearity of upper tail-dependence coefficients. -/
theorem HasUpperTailDep.mix {C₁ C₂ : Copula} {c₁ c₂ : ℝ} (t : unitInterval)
    (h₁ : C₁.HasUpperTailDep c₁) (h₂ : C₂.HasUpperTailDep c₂) :
    (Copula.mix t C₁ C₂).HasUpperTailDep ((1 - (t : ℝ)) * c₁ + (t : ℝ) * c₂) := by
  rw [hasUpperTailDep_iff_survival] at h₁ h₂ ⊢
  have hsurv : (Copula.mix t C₁ C₂).survival = Copula.mix t C₁.survival C₂.survival := by
    ext u v; simp only [survival_apply, mix_apply]; ring
  rw [hsurv]
  exact h₁.mix t h₂

/-- `Copula.frechetLower` has lower tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_frechetLower : Copula.frechetLower.HasLowerTailDep 0 := by
  rw [hasLowerTailDep_iff]
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[Set.Ioo (0 : ℝ) 1] 0 :=
    mem_nhdsWithin.mpr ⟨Set.Iio (1 / 2), isOpen_Iio, by norm_num,
      fun u ⟨hu_lt, hu0, _⟩ ↦ ⟨hu0, hu_lt⟩⟩
  filter_upwards [hmem] with u ⟨hu0, hu_half⟩
  have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, by linarith⟩
  rw [Copula.frechetLower.lowerTailQuotient_of_mem_Ioo hu_Ioo, frechetLower_apply]
  simp only [max_eq_right (by linarith : u + u - 1 ≤ 0), zero_div]

/-- `Copula.frechetLower` has upper tail-dependence coefficient `0`. -/
theorem hasUpperTailDep_frechetLower : Copula.frechetLower.HasUpperTailDep 0 := by
  rw [hasUpperTailDep_iff_survival, survival_frechetLower]
  exact hasLowerTailDep_frechetLower

/-- `Copula.indep` has lower tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_indep : Copula.indep.HasLowerTailDep 0 := by
  rw [hasLowerTailDep_iff]
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[Set.Ioo 0 1] 0) (𝓝 0) :=
    continuousAt_id.continuousWithinAt.tendsto
  refine hid.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Copula.indep.lowerTailQuotient_of_mem_Ioo hu, indep_apply, mul_div_cancel_right₀ _ hu.1.ne']

/-- `Copula.indep` has upper tail-dependence coefficient `0`. -/
theorem hasUpperTailDep_indep : Copula.indep.HasUpperTailDep 0 := by
  rw [hasUpperTailDep_iff_survival, survival_indep]
  exact hasLowerTailDep_indep

/-- `Copula.frechetUpper` has lower tail-dependence coefficient `1`. -/
theorem hasLowerTailDep_frechetUpper : Copula.frechetUpper.HasLowerTailDep 1 := by
  rw [hasLowerTailDep_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Copula.frechetUpper.lowerTailQuotient_of_mem_Ioo hu, frechetUpper_apply, min_self,
    div_self hu.1.ne']

/-- `Copula.frechetUpper` has upper tail-dependence coefficient `1`. -/
theorem hasUpperTailDep_frechetUpper : Copula.frechetUpper.HasUpperTailDep 1 := by
  rw [hasUpperTailDep_iff_survival, survival_frechetUpper]
  exact hasLowerTailDep_frechetUpper

/-- Every Farlie–Gumbel–Morgenstern copula `Copula.fgm θ hθ` (`θ ∈ [-1, 1]`) has lower
tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).HasLowerTailDep 0 := by
  rw [hasLowerTailDep_iff]
  have hc : ContinuousAt (fun u : ℝ ↦ u + θ * u * (1 - u) ^ 2) 0 := by fun_prop
  have hlim : Tendsto (fun u : ℝ ↦ u + θ * u * (1 - u) ^ 2) (𝓝[Set.Ioo 0 1] 0) (𝓝 0) := by
    simpa using hc.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Copula.fgm θ hθ).lowerTailQuotient_of_mem_Ioo hu, fgm_apply]
  have hne : u ≠ 0 := hu.1.ne'
  field_simp [hne]

/-- Every Farlie–Gumbel–Morgenstern copula `Copula.fgm θ hθ` (`θ ∈ [-1, 1]`) is invariant under
survival duality and hence has upper tail-dependence coefficient `0`. -/
theorem hasUpperTailDep_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).HasUpperTailDep 0 := by
  have hsurv : (Copula.fgm θ hθ).survival = Copula.fgm θ hθ := by
    ext u v; simp only [survival_apply, fgm_apply, unitInterval.coe_symm_eq]; ring
  rw [hasUpperTailDep_iff_survival, hsurv]
  exact hasLowerTailDep_fgm θ hθ

/-- Non-vacuity and separation witness for `HasLowerTailDep`: `Copula.frechetUpper` has lower
tail-dependence coefficient `1`, whereas `Copula.indep` does not have lower tail-dependence
coefficient `1`. -/
theorem exists_hasLowerTailDep_and_not :
    (∃ C : Copula, C.HasLowerTailDep 1) ∧ (∃ C : Copula, ¬ C.HasLowerTailDep 1) :=
  ⟨⟨Copula.frechetUpper, hasLowerTailDep_frechetUpper⟩,
    ⟨Copula.indep, fun h ↦ zero_ne_one (hasLowerTailDep_indep.unique h)⟩⟩

/-- Non-vacuity and separation witness for `HasUpperTailDep`: `Copula.frechetUpper` has upper
tail-dependence coefficient `1`, whereas `Copula.indep` does not have upper tail-dependence
coefficient `1`. -/
theorem exists_hasUpperTailDep_and_not :
    (∃ C : Copula, C.HasUpperTailDep 1) ∧ (∃ C : Copula, ¬ C.HasUpperTailDep 1) :=
  ⟨⟨Copula.frechetUpper, hasUpperTailDep_frechetUpper⟩,
    ⟨Copula.indep, fun h ↦ zero_ne_one (hasUpperTailDep_indep.unique h)⟩⟩

end Copula

/-- **Clayton power-law lower tail limit**: for every `θ > 0`,
`(2 * u ^ (-θ) - 1) ^ (-1 / θ) / u → 2 ^ (-1 / θ)` as `u → 0` within `Set.Ioo 0 1`. -/
theorem tendsto_clayton_lower_quotient {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun u : ℝ ↦ (2 * u ^ (-θ) - 1) ^ (-1 / θ) / u)
      (𝓝[Set.Ioo 0 1] 0) (𝓝 ((2 : ℝ) ^ (-1 / θ))) := by
  have hsub : ContinuousAt (fun u : ℝ ↦ 2 - u ^ θ) 0 :=
    continuousAt_const.sub (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le))
  have hval0 : (2 : ℝ) - (0 : ℝ) ^ θ = 2 := by rw [Real.zero_rpow hθ.ne', sub_zero]
  have hcont_u : ContinuousAt (fun u : ℝ ↦ (2 - u ^ θ) ^ (-1 / θ)) 0 :=
    hsub.rpow_const (Or.inl (by rw [hval0]; norm_num))
  have hlim_aux : Tendsto (fun u : ℝ ↦ (2 - u ^ θ) ^ (-1 / θ))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 ((2 : ℝ) ^ (-1 / θ))) := by
    have hval : (2 - (0 : ℝ) ^ θ) ^ (-1 / θ) = (2 : ℝ) ^ (-1 / θ) := by rw [hval0]
    rw [← hval]
    exact hcont_u.continuousWithinAt.tendsto
  refine hlim_aux.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu0, hu1⟩
  have hu_pow_lt_one : u ^ θ < 1 := Real.rpow_lt_one hu0.le hu1 hθ
  have h2sub_pos : 0 < 2 - u ^ θ := by linarith
  have hprod : 2 * u ^ (-θ) - 1 = u ^ (-θ) * (2 - u ^ θ) := by
    have hmul : u ^ (-θ) * u ^ θ = 1 := by
      rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
    calc 2 * u ^ (-θ) - 1 = 2 * u ^ (-θ) - u ^ (-θ) * u ^ θ := by rw [hmul]
      _ = u ^ (-θ) * (2 - u ^ θ) := by ring
  have hu_eq : (u ^ (-θ)) ^ (-1 / θ) = u := by
    rw [← Real.rpow_mul hu0.le]
    have hexp : -θ * (-1 / θ) = 1 := by field_simp [hθ.ne']
    rw [hexp, Real.rpow_one]
  rw [hprod, Real.mul_rpow (Real.rpow_nonneg hu0.le _) h2sub_pos.le, hu_eq,
    mul_div_cancel_left₀ _ hu0.ne']

/-- **Clayton power-law upper tail limit**: for every `θ > 0`,
`(1 - 2 * u + (2 * u ^ (-θ) - 1) ^ (-1 / θ)) / (1 - u) → 0` as `u → 1` within `Set.Ioo 0 1`. -/
theorem tendsto_clayton_upper_quotient {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun u : ℝ ↦ (1 - 2 * u + (2 * u ^ (-θ) - 1) ^ (-1 / θ)) / (1 - u))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 0) := by
  let g : ℝ → ℝ := fun u ↦ (2 * u ^ (-θ) - 1) ^ (-1 / θ)
  have hg1 : g 1 = 1 := by simp only [g, Real.one_rpow, mul_one]; norm_num
  have hd_inner : HasDerivAt (fun u : ℝ ↦ 2 * u ^ (-θ) - 1) (-2 * θ) 1 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (-θ)) (-θ * (1 : ℝ) ^ (-θ - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using (h1.const_mul 2).sub_const 1
  have hdg : HasDerivAt g 2 1 := by
    have hc := hd_inner.rpow_const (p := -1 / θ) (Or.inl (by norm_num))
    have hval : -2 * θ * (-1 / θ) * (2 * (1 : ℝ) ^ (-θ) - 1) ^ (-1 / θ - 1) = 2 := by
      have hbase : (2 * (1 : ℝ) ^ (-θ) - 1) ^ (-1 / θ - 1) = 1 := by norm_num
      rw [hbase, mul_one]; field_simp [hθ.ne']
    rwa [hval] at hc
  have hsub_nhds : 𝓝[Set.Ioo (0 : ℝ) 1] 1 ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono 1 fun _ hu ↦ hu.2.ne
  have hslope : Tendsto (fun u : ℝ ↦ (g u - 1) / (u - 1)) (𝓝[Set.Ioo 0 1] 1) (𝓝 2) := by
    refine (hdg.tendsto_slope.mono_left hsub_nhds).congr' (Eventually.of_forall fun u ↦ ?_)
    rw [slope_def_field, hg1]
  have hlim : Tendsto (fun u : ℝ ↦ 2 - (g u - 1) / (u - 1)) (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - 2)) :=
    tendsto_const_nhds.sub hslope
  rw [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨_, hu1⟩
  have hne1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hne2 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
  dsimp only [g]
  field_simp [hne1, hne2]; ring

/-- For every `θ > 0`, the Clayton lower tail-dependence coefficient `(2 : ℝ) ^ (-1 / θ)` lies
strictly inside `(0, 1)`. -/
theorem claytonTailDep_mem_Ioo {θ : ℝ} (hθ : 0 < θ) :
    (2 : ℝ) ^ (-1 / θ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hneg : -1 / θ < 0 := by rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hθ)
  refine ⟨Real.rpow_pos_of_pos two_pos _, ?_⟩
  simpa using Real.rpow_lt_rpow_of_neg one_pos one_lt_two hneg

namespace Copula

/-- **Clayton lower tail dependence**: for every `θ > 0`, `Copula.clayton θ hθ` has lower
tail-dependence coefficient `(2 : ℝ) ^ (-1 / θ) ∈ (0, 1)`. -/
theorem hasLowerTailDep_clayton {θ : ℝ} (hθ : 0 < θ) :
    (Copula.clayton θ hθ).HasLowerTailDep ((2 : ℝ) ^ (-1 / θ)) := by
  rw [hasLowerTailDep_iff]
  refine (tendsto_clayton_lower_quotient hθ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Copula.clayton θ hθ).lowerTailQuotient_of_mem_Ioo hu,
    Copula.clayton_apply_of_pos hθ hu.1 hu.1]
  change (2 * u ^ (-θ) - 1) ^ (-1 / θ) / u = (u ^ (-θ) + u ^ (-θ) - 1) ^ (-1 / θ) / u
  congr 2; ring

/-- **Clayton upper tail independence**: for every `θ > 0`, `Copula.clayton θ hθ` has upper
tail-dependence coefficient `0`. -/
theorem hasUpperTailDep_clayton {θ : ℝ} (hθ : 0 < θ) :
    (Copula.clayton θ hθ).HasUpperTailDep 0 := by
  rw [hasUpperTailDep_iff]
  refine (tendsto_clayton_upper_quotient hθ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Copula.clayton θ hθ).upperTailQuotient_of_mem_Ioo hu,
    Copula.clayton_apply_of_pos hθ hu.1 hu.1]
  change (1 - 2 * u + (2 * u ^ (-θ) - 1) ^ (-1 / θ)) / (1 - u) =
    (1 - 2 * u + (u ^ (-θ) + u ^ (-θ) - 1) ^ (-1 / θ)) / (1 - u)
  congr 3; ring

/-- **Survival Clayton lower tail independence**: for `θ > 0`, `(Copula.clayton θ hθ).survival`
has lower tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_survival_clayton {θ : ℝ} (hθ : 0 < θ) :
    (Copula.clayton θ hθ).survival.HasLowerTailDep 0 :=
  hasUpperTailDep_iff_survival.mp (hasUpperTailDep_clayton hθ)

/-- **Survival Clayton upper tail dependence**: for every `θ > 0`, `(Copula.clayton θ hθ).survival`
has upper tail-dependence coefficient `(2 : ℝ) ^ (-1 / θ) ∈ (0, 1)`. -/
theorem hasUpperTailDep_survival_clayton {θ : ℝ} (hθ : 0 < θ) :
    (Copula.clayton θ hθ).survival.HasUpperTailDep ((2 : ℝ) ^ (-1 / θ)) := by
  rw [hasUpperTailDep_iff_survival, survival_survival]
  exact hasLowerTailDep_clayton hθ

end Copula

end TailDependence

end ProbabilityTheory
