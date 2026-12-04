module

public import PaperLib.Analysis.PDE.TempleSystem.RiemannInvariants
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# Temple-Class Conservation Systems, Planar Hugoniot Determinants, and Liu Shock Admissibility

This module develops the shock-curve and entropy-admissibility theory of Temple-class hyperbolic
systems of conservation laws $\partial_t u + \partial_x f(u) = 0$, where rarefaction integral
curves and Rankine–Hugoniot shock curves coincide as straight lines in conservative variables:

1. **Planar Hugoniot determinant and bilinear corner factorization**:
   the $2 \times 2$ wedge determinant `hugoniotDet2` characterizing Rankine–Hugoniot shock
   compatibility on $\mathbb{R}^2$, its left-null-vector criterion `hugoniotDet2_eq_zero_of_orthog`,
   unique componentwise jump-speed formula `eq_div_of_satisfiesRankineHugoniot`, exact equivalence
   `hugoniotDet2_eq_zero_iff_exists_rankineHugoniot`, and the bilinear corner factorization
   `hugoniotDet2_of_intermediate_shocks` obstructing single-shock jumps across distinct-speed
   transverse intermediate shocks (`not_exists_rankineHugoniot_of_intermediate_shocks`).
2. **Temple-class coordinate charts**:
   the $n$-component coordinate-chart predicate `IsTempleCoordinateChart` requiring straight-line
   affine image geometry and Rankine–Hugoniot jump compatibility along every coordinate curve in
   Riemann-invariant space, together with subset restriction, decoupled scalar systems, and the
   coupled nonlinear $2 \times 2$ Leroux system (`lerouxFlux`, `lerouxChart`,
   `isTempleCoordinateChart_leroux`).
3. **Liu's shock entropy criterion and scalar-projected concavity/convexity calculus**:
   the one-parameter Hugoniot curve admissibility condition `IsLiuEntropyAdmissible` and complete
   monotonicity, Liu order-equivalence, diagonal characteristic-speed limit, and strict derivative
   comparison theorems for shock speeds expressed as scalar-projected secant slopes under strict
   concavity or strict convexity.

## Main declarations

- **Planar Hugoniot determinant and Rankine–Hugoniot speed calculus**:
  `hugoniotDet2`, `hugoniotDet2_def`, `hugoniotDet2_apply`, `hugoniotDet2_self`,
  `hugoniotDet2_symm`, `hugoniotDet2_eq_zero_of_orthog`,
  `hugoniotDet2_eq_zero_of_dotProduct_eq_zero`, `eq_div_of_satisfiesRankineHugoniot`,
  `eq_of_satisfiesRankineHugoniot`, `hugoniotDet2_eq_zero_of_satisfiesRankineHugoniot`,
  `hugoniotDet2_eq_zero_iff_exists_rankineHugoniot`,
  `hugoniotDet2_eq_zero_iff_existsUnique_rankineHugoniot`,
  `hugoniotDet2_of_intermediate_shocks`, `not_exists_rankineHugoniot_of_intermediate_shocks`.
- **Temple-class coordinate charts**:
  `IsTempleCoordinateChart`, `isTempleCoordinateChart_def`, `isTempleCoordinateChart_iff`,
  `IsTempleCoordinateChart.exists_affine_combination`,
  `IsTempleCoordinateChart.exists_rankineHugoniot`, `IsTempleCoordinateChart.mono`,
  `IsTempleCoordinateChart.hugoniotDet2_eq_zero`, `isTempleCoordinateChart_id_of_decoupled`,
  `injOn_lerouxChart_negPosCone`, `isTempleCoordinateChart_leroux`,
  `isTempleCoordinateChart_leroux_negPosCone`.
- **Liu shock entropy admissibility and scalar-projected secant calculus**:
  `IsLiuEntropyAdmissible`, `isLiuEntropyAdmissible_def`, `isLiuEntropyAdmissible_iff`,
  `isLiuEntropyAdmissible_self`, `eq_secantSlope_of_satisfiesRankineHugoniot_curve`,
  `tendsto_shockSpeed_nhdsWithin_of_hasDerivAt`, `strictConcaveOn_image_of_continuousOn`,
  `strictConvexOn_image_of_continuousOn`, `shockSpeed_lt_of_lt_of_strictConcaveOn`,
  `strictAntiOn_shockSpeed_of_strictConcaveOn`,
  `strictAntiOn_shockSpeed_of_strictConcaveOn_of_diag`,
  `isLiuEntropyAdmissible_iff_lt_of_strictConcaveOn`,
  `isLiuEntropyAdmissible_iff_map_lt_of_strictConcaveOn`,
  `shockSpeed_lt_deriv_of_strictConcaveOn`, `deriv_lt_shockSpeed_of_strictConcaveOn`,
  `tendsto_and_shockSpeed_cmp_deriv_of_strictConcaveOn`,
  `shockSpeed_lt_of_lt_of_strictConvexOn`, `strictMonoOn_shockSpeed_of_strictConvexOn`,
  `strictMonoOn_shockSpeed_of_strictConvexOn_of_diag`,
  `isLiuEntropyAdmissible_iff_gt_of_strictConvexOn`,
  `isLiuEntropyAdmissible_iff_map_gt_of_strictConvexOn`,
  `deriv_lt_shockSpeed_of_strictConvexOn`, `shockSpeed_lt_deriv_of_strictConvexOn`,
  `tendsto_and_shockSpeed_cmp_deriv_of_strictConvexOn`.
- **Concrete witnesses on `Fin 2 → ℝ`**:
  `exists_hugoniotDet2_eq_zero_of_ne`, `exists_hugoniotDet2_ne_zero`,
  `not_isTempleCoordinateChart_leroux_id`, `exists_isTempleCoordinateChart`,
  `exists_not_isTempleCoordinateChart`, `exists_isLiuEntropyAdmissible`,
  `exists_not_isLiuEntropyAdmissible`.
-/

public section

open Set Filter Topology

namespace ConservationLaw

/-! ### Section 1: Planar Hugoniot Determinant and Bilinear Corner Factorization -/

section PlanarHugoniot

/-- Planar Hugoniot jump determinant
$\det \begin{pmatrix} u^+_0 - u^-_0 & f(u^+)_0 - f(u^-)_0 \\
u^+_1 - u^-_1 & f(u^+)_1 - f(u^-)_1 \end{pmatrix}$
measuring the wedge product of the state jump $u^+ - u^-$ and flux jump $f(u^+) - f(u^-)$ for a
two-component conservation system $\partial_t u + \partial_x f(u) = 0$ on $\mathbb{R}^2$. -/
def hugoniotDet2 (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMinus uPlus : Fin 2 → ℝ) : ℝ :=
  (uPlus 0 - uMinus 0) * (f uPlus 1 - f uMinus 1) -
    (uPlus 1 - uMinus 1) * (f uPlus 0 - f uMinus 0)

lemma hugoniotDet2_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMinus uPlus : Fin 2 → ℝ) :
    hugoniotDet2 f uMinus uPlus =
      (uPlus 0 - uMinus 0) * (f uPlus 1 - f uMinus 1) -
        (uPlus 1 - uMinus 1) * (f uPlus 0 - f uMinus 0) := by rfl

lemma hugoniotDet2_apply (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMinus uPlus : Fin 2 → ℝ) :
    hugoniotDet2 f uMinus uPlus =
      (uPlus 0 - uMinus 0) * (f uPlus 1 - f uMinus 1) -
        (uPlus 1 - uMinus 1) * (f uPlus 0 - f uMinus 0) := by rfl

/-- The planar Hugoniot determinant vanishes on the diagonal $u^- = u^+$. -/
lemma hugoniotDet2_self (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    hugoniotDet2 f u u = 0 := by
  rw [hugoniotDet2_def]; ring

/-- Symmetry of `hugoniotDet2` under exchanging left and right states $u^-$ and $u^+$. -/
theorem hugoniotDet2_symm (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMinus uPlus : Fin 2 → ℝ) :
    hugoniotDet2 f uPlus uMinus = hugoniotDet2 f uMinus uPlus := by
  rw [hugoniotDet2_def, hugoniotDet2_def]; ring

/-- Left-null-vector criterion for the planar Hugoniot determinant: if a nonzero covector
$l \in \mathbb{R}^2$ annihilates both the state jump $u^+ - u^-$ and the flux jump
$f(u^+) - f(u^-)$, then `hugoniotDet2 f uMinus uPlus = 0`. -/
theorem hugoniotDet2_eq_zero_of_orthog {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {uMinus uPlus l : Fin 2 → ℝ} (hl : l ≠ 0)
    (hu : l 0 * (uPlus 0 - uMinus 0) + l 1 * (uPlus 1 - uMinus 1) = 0)
    (hf : l 0 * (f uPlus 0 - f uMinus 0) + l 1 * (f uPlus 1 - f uMinus 1) = 0) :
    hugoniotDet2 f uMinus uPlus = 0 := by
  have hl_or : l 0 ≠ 0 ∨ l 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hl_or with hl0 | hl1
  · have hmul : l 0 * hugoniotDet2 f uMinus uPlus = 0 := by
      rw [hugoniotDet2_def]
      linear_combination (f uPlus 1 - f uMinus 1) * hu - (uPlus 1 - uMinus 1) * hf
    exact (mul_eq_zero.mp hmul).resolve_left hl0
  · have hmul : l 1 * hugoniotDet2 f uMinus uPlus = 0 := by
      rw [hugoniotDet2_def]
      linear_combination (uPlus 0 - uMinus 0) * hf - (f uPlus 0 - f uMinus 0) * hu
    exact (mul_eq_zero.mp hmul).resolve_left hl1

/-- Dot-product formulation of `hugoniotDet2_eq_zero_of_orthog`: if $l \neq 0$ satisfies
$l \cdot (u^+ - u^-) = 0$ and $l \cdot (f(u^+) - f(u^-)) = 0$, then
`hugoniotDet2 f uMinus uPlus = 0`. -/
theorem hugoniotDet2_eq_zero_of_dotProduct_eq_zero {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {uMinus uPlus l : Fin 2 → ℝ} (hl : l ≠ 0)
    (hu : l ⬝ᵥ (uPlus - uMinus) = 0) (hf : l ⬝ᵥ (f uPlus - f uMinus) = 0) :
    hugoniotDet2 f uMinus uPlus = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply] at hu hf
  exact hugoniotDet2_eq_zero_of_orthog hl hu hf

/-- Componentwise Rankine–Hugoniot speed formula: whenever the $i$-th state component jumps
($u^+_i \neq u^-_i$), any Rankine–Hugoniot speed $\sigma$ is uniquely given by the secant ratio
$(f(u^+)_i - f(u^-)_i) / (u^+_i - u^-_i)$. -/
theorem eq_div_of_satisfiesRankineHugoniot {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    {σ : ℝ} {uMinus uPlus : ι → ℝ} {i : ι} (hi : uPlus i ≠ uMinus i)
    (hrh : MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus) :
    σ = (f uPlus i - f uMinus i) / (uPlus i - uMinus i) := by
  have hi_eq := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi_eq
  exact (eq_div_iff (sub_ne_zero.mpr hi)).mpr hi_eq.symm

/-- Uniqueness of the Rankine–Hugoniot shock speed $\sigma$ across any non-trivial jump
$u^- \neq u^+$. -/
theorem eq_of_satisfiesRankineHugoniot {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    {σ₁ σ₂ : ℝ} {uMinus uPlus : ι → ℝ} (hne : uMinus ≠ uPlus)
    (hrh₁ : MeasureTheory.SatisfiesRankineHugoniot f σ₁ uMinus uPlus)
    (hrh₂ : MeasureTheory.SatisfiesRankineHugoniot f σ₂ uMinus uPlus) :
    σ₁ = σ₂ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.symm
  rw [eq_div_of_satisfiesRankineHugoniot hi hrh₁, eq_div_of_satisfiesRankineHugoniot hi hrh₂]

/-- Any pair $(u^-, u^+)$ satisfying the Rankine–Hugoniot jump balance has vanishing planar
Hugoniot determinant. -/
theorem hugoniotDet2_eq_zero_of_satisfiesRankineHugoniot {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {σ : ℝ} {uMinus uPlus : Fin 2 → ℝ}
    (hrh : MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus) :
    hugoniotDet2 f uMinus uPlus = 0 := by
  have h0 := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh) 0
  have h1 := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh) 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [hugoniotDet2_def, h0, h1]
  ring

/-- Characterization of planar Rankine–Hugoniot compatibility for distinct states $u^- \neq u^+$:
`hugoniotDet2 f uMinus uPlus = 0` if and only if there exists a shock speed $\sigma \in \mathbb{R}$
such that `MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus`. -/
theorem hugoniotDet2_eq_zero_iff_exists_rankineHugoniot {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {uMinus uPlus : Fin 2 → ℝ} (hne : uMinus ≠ uPlus) :
    hugoniotDet2 f uMinus uPlus = 0 ↔
      ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus := by
  refine ⟨fun hdet ↦ ?_, fun ⟨σ, hrh⟩ ↦ hugoniotDet2_eq_zero_of_satisfiesRankineHugoniot hrh⟩
  rw [hugoniotDet2_def] at hdet
  have hor : uPlus 0 ≠ uMinus 0 ∨ uPlus 1 ≠ uMinus 1 := by
    by_contra h
    push Not at h
    exact hne (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hor with h0 | h1
  · have hsub0 : uPlus 0 - uMinus 0 ≠ 0 := sub_ne_zero.mpr h0
    refine ⟨(f uPlus 0 - f uMinus 0) / (uPlus 0 - uMinus 0), ?_⟩
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    refine funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ _ hsub0).symm
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hsub0]
      linear_combination hdet
  · have hsub1 : uPlus 1 - uMinus 1 ≠ 0 := sub_ne_zero.mpr h1
    refine ⟨(f uPlus 1 - f uMinus 1) / (uPlus 1 - uMinus 1), ?_⟩
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    refine funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hsub1]
      linear_combination -hdet
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ _ hsub1).symm

/-- Strengthened unique-speed equivalence: for distinct states $u^- \neq u^+$ in $\mathbb{R}^2$,
`hugoniotDet2 f uMinus uPlus = 0` if and only if there exists a unique Rankine–Hugoniot speed
$\sigma \in \mathbb{R}$. -/
theorem hugoniotDet2_eq_zero_iff_existsUnique_rankineHugoniot {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {uMinus uPlus : Fin 2 → ℝ} (hne : uMinus ≠ uPlus) :
    hugoniotDet2 f uMinus uPlus = 0 ↔
      ∃! σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus := by
  rw [hugoniotDet2_eq_zero_iff_exists_rankineHugoniot hne]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ, fun τ hτ ↦ eq_of_satisfiesRankineHugoniot hne hτ hσ⟩,
    fun ⟨σ, hσ, _⟩ ↦ ⟨σ, hσ⟩⟩

/-- **Bilinear corner factorization of the planar Hugoniot determinant**: if $u^-$ connects to an
intermediate state $u^{\mathrm{mid}}$ by a Rankine–Hugoniot shock of speed $\sigma_0$, and
$u^{\mathrm{mid}}$ connects to $u^+$ by a Rankine–Hugoniot shock of speed $\sigma_1$, then
`hugoniotDet2 f uMinus uPlus` factors as $(\sigma_1 - \sigma_0)$ times the oriented area
$(u^{\mathrm{mid}} - u^-) \wedge (u^+ - u^{\mathrm{mid}})$. -/
theorem hugoniotDet2_of_intermediate_shocks {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {σ₀ σ₁ : ℝ} {uMinus uMid uPlus : Fin 2 → ℝ}
    (hrh₀ : MeasureTheory.SatisfiesRankineHugoniot f σ₀ uMinus uMid)
    (hrh₁ : MeasureTheory.SatisfiesRankineHugoniot f σ₁ uMid uPlus) :
    hugoniotDet2 f uMinus uPlus =
      (σ₁ - σ₀) *
        ((uMid 0 - uMinus 0) * (uPlus 1 - uMid 1) -
          (uMid 1 - uMinus 1) * (uPlus 0 - uMid 0)) := by
  have h₀0 := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh₀) 0
  have h₀1 := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh₀) 1
  have h₁0 := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh₁) 0
  have h₁1 := congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh₁) 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₀0 h₀1 h₁0 h₁1
  rw [hugoniotDet2_def]
  linear_combination (uPlus 0 - uMinus 0) * (h₀1 + h₁1) - (uPlus 1 - uMinus 1) * (h₀0 + h₁0)

/-- Non-existence of a single Rankine–Hugoniot shock across a transverse two-shock corner with
distinct speeds $\sigma_0 \neq \sigma_1$. -/
theorem not_exists_rankineHugoniot_of_intermediate_shocks {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {σ₀ σ₁ : ℝ} {uMinus uMid uPlus : Fin 2 → ℝ}
    (hrh₀ : MeasureTheory.SatisfiesRankineHugoniot f σ₀ uMinus uMid)
    (hrh₁ : MeasureTheory.SatisfiesRankineHugoniot f σ₁ uMid uPlus)
    (hne : uMinus ≠ uPlus) (hσ : σ₀ ≠ σ₁)
    (harea : (uMid 0 - uMinus 0) * (uPlus 1 - uMid 1) -
      (uMid 1 - uMinus 1) * (uPlus 0 - uMid 0) ≠ 0) :
    hugoniotDet2 f uMinus uPlus ≠ 0 ∧
      ¬ ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus := by
  have hdet : hugoniotDet2 f uMinus uPlus ≠ 0 := by
    rw [hugoniotDet2_of_intermediate_shocks hrh₀ hrh₁]
    exact mul_ne_zero (sub_ne_zero.mpr hσ.symm) harea
  exact ⟨hdet, mt (hugoniotDet2_eq_zero_iff_exists_rankineHugoniot hne).mpr hdet⟩

end PlanarHugoniot

/-! ### Section 2: Temple-Class Coordinate Charts and the Coupled Leroux System -/

section TempleCoordinateChart

/-- A parameterization $\Phi : \mathbb{R}^n \to \mathbb{R}^n$ on a Riemann-invariant domain
$U_w \subseteq \mathbb{R}^n$ is a Temple-class coordinate chart for the conservation flux
$f : \mathbb{R}^n \to \mathbb{R}^n$ if along every $k$-th coordinate line in $U_w$ (where all
coordinates $j \neq k$ coincide):
1. every segment point $(1 - \theta) w_1 + \theta w_2 \in U_w$ is mapped onto the affine line
   passing through $\Phi(w_1)$ and $\Phi(w_2)$; and
2. $(\Phi(w_1), \Phi(w_2))$ satisfies the Rankine–Hugoniot jump condition for $f$.

Note that this predicate isolates the coordinate-wise straight-line and Rankine–Hugoniot
compatibility conditions; injectivity or non-degeneracy of $\Phi$ on $U_w$ (such as
`Set.InjOn Φ Uw`) is stated separately when needed (see `injOn_lerouxChart_negPosCone`). -/
def IsTempleCoordinateChart {n : ℕ} (f Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (Uw : Set (Fin n → ℝ)) : Prop :=
  ∀ (k : Fin n), ∀ w₁ ∈ Uw, ∀ w₂ ∈ Uw, (∀ j : Fin n, j ≠ k → w₁ j = w₂ j) →
    (∀ θ : ℝ, (1 - θ) • w₁ + θ • w₂ ∈ Uw →
      ∃ t : ℝ, Φ ((1 - θ) • w₁ + θ • w₂) = (1 - t) • Φ w₁ + t • Φ w₂) ∧
    (∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ (Φ w₁) (Φ w₂))

lemma isTempleCoordinateChart_def {n : ℕ} (f Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (Uw : Set (Fin n → ℝ)) :
    IsTempleCoordinateChart f Φ Uw =
      ∀ (k : Fin n), ∀ w₁ ∈ Uw, ∀ w₂ ∈ Uw, (∀ j : Fin n, j ≠ k → w₁ j = w₂ j) →
        (∀ θ : ℝ, (1 - θ) • w₁ + θ • w₂ ∈ Uw →
          ∃ t : ℝ, Φ ((1 - θ) • w₁ + θ • w₂) = (1 - t) • Φ w₁ + t • Φ w₂) ∧
        (∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ (Φ w₁) (Φ w₂)) := by rfl

lemma isTempleCoordinateChart_iff {n : ℕ} {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uw : Set (Fin n → ℝ)} :
    IsTempleCoordinateChart f Φ Uw ↔
      ∀ (k : Fin n), ∀ w₁ ∈ Uw, ∀ w₂ ∈ Uw, (∀ j : Fin n, j ≠ k → w₁ j = w₂ j) →
        (∀ θ : ℝ, (1 - θ) • w₁ + θ • w₂ ∈ Uw →
          ∃ t : ℝ, Φ ((1 - θ) • w₁ + θ • w₂) = (1 - t) • Φ w₁ + t • Φ w₂) ∧
        (∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ (Φ w₁) (Φ w₂)) := by rfl

/-- Straight-line image property extracted from `IsTempleCoordinateChart`. -/
theorem IsTempleCoordinateChart.exists_affine_combination {n : ℕ}
    {f Φ : (Fin n → ℝ) → (Fin n → ℝ)} {Uw : Set (Fin n → ℝ)}
    (h : IsTempleCoordinateChart f Φ Uw) {k : Fin n} {w₁ w₂ : Fin n → ℝ}
    (hw₁ : w₁ ∈ Uw) (hw₂ : w₂ ∈ Uw) (hcoord : ∀ j : Fin n, j ≠ k → w₁ j = w₂ j)
    {θ : ℝ} (hθ : (1 - θ) • w₁ + θ • w₂ ∈ Uw) :
    ∃ t : ℝ, Φ ((1 - θ) • w₁ + θ • w₂) = (1 - t) • Φ w₁ + t • Φ w₂ :=
  (h k w₁ hw₁ w₂ hw₂ hcoord).1 θ hθ

/-- Rankine–Hugoniot jump compatibility along the $k$-th coordinate line extracted from
`IsTempleCoordinateChart`. -/
theorem IsTempleCoordinateChart.exists_rankineHugoniot {n : ℕ}
    {f Φ : (Fin n → ℝ) → (Fin n → ℝ)} {Uw : Set (Fin n → ℝ)}
    (h : IsTempleCoordinateChart f Φ Uw) {k : Fin n} {w₁ w₂ : Fin n → ℝ}
    (hw₁ : w₁ ∈ Uw) (hw₂ : w₂ ∈ Uw) (hcoord : ∀ j : Fin n, j ≠ k → w₁ j = w₂ j) :
    ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ (Φ w₁) (Φ w₂) :=
  (h k w₁ hw₁ w₂ hw₂ hcoord).2

/-- Restriction of a Temple-class coordinate chart to any subdomain $U'_w \subseteq U_w$. -/
theorem IsTempleCoordinateChart.mono {n : ℕ} {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uw Uw' : Set (Fin n → ℝ)} (h : IsTempleCoordinateChart f Φ Uw) (hsub : Uw' ⊆ Uw) :
    IsTempleCoordinateChart f Φ Uw' :=
  fun _ _ hw₁ _ hw₂ hcoord ↦
    ⟨fun _ hθ ↦ h.exists_affine_combination (hsub hw₁) (hsub hw₂) hcoord (hsub hθ),
      h.exists_rankineHugoniot (hsub hw₁) (hsub hw₂) hcoord⟩

/-- In dimension $n = 2$, any two points on a coordinate line of a Temple-class coordinate chart
have vanishing planar Hugoniot determinant `hugoniotDet2`. -/
theorem IsTempleCoordinateChart.hugoniotDet2_eq_zero {f Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Uw : Set (Fin 2 → ℝ)} (h : IsTempleCoordinateChart f Φ Uw) {k : Fin 2}
    {w₁ w₂ : Fin 2 → ℝ} (hw₁ : w₁ ∈ Uw) (hw₂ : w₂ ∈ Uw)
    (hcoord : ∀ j : Fin 2, j ≠ k → w₁ j = w₂ j) :
    hugoniotDet2 f (Φ w₁) (Φ w₂) = 0 :=
  let ⟨_, hrh⟩ := h.exists_rankineHugoniot hw₁ hw₂ hcoord
  hugoniotDet2_eq_zero_of_satisfiesRankineHugoniot hrh

/-- Any decoupled $n$-component scalar conservation system $f(u)_i = g_i(u_i)$ forms a
Temple-class system in identity coordinates $\Phi = \mathrm{id}$ on every domain
$U_w \subseteq \mathbb{R}^n$. -/
theorem isTempleCoordinateChart_id_of_decoupled {n : ℕ} (g : Fin n → ℝ → ℝ)
    (Uw : Set (Fin n → ℝ)) :
    IsTempleCoordinateChart (fun u i ↦ g i (u i)) id Uw := by
  intro k w₁ _ w₂ _ hcoord
  refine ⟨fun θ _ ↦ ⟨θ, rfl⟩, ?_⟩
  by_cases hwk : w₂ k = w₁ k
  · refine ⟨0, ?_⟩
    have hw_eq : w₁ = w₂ := funext fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; exact hwk.symm
      · exact hcoord j hjk
    subst hw_eq
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    simp
  · refine ⟨(g k (w₂ k) - g k (w₁ k)) / (w₂ k - w₁ k), ?_⟩
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    ext j
    simp only [id_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hwk)).symm
    · rw [hcoord j hjk, sub_self, sub_self, mul_zero]

/-- Injectivity of `lerouxChart` on the strictly hyperbolic cone
$\{w \in \mathbb{R}^2 : w_0 < 0 \wedge 0 < w_1\}$ where $\rho = -w_0 w_1 > 0$. -/
theorem injOn_lerouxChart_negPosCone :
    Set.InjOn lerouxChart {w : Fin 2 → ℝ | w 0 < 0 ∧ 0 < w 1} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h0 : -w₁ 0 * w₁ 1 = -w₂ 0 * w₂ 1 := by simpa using congrFun heq 0
  have h1 : w₁ 0 + w₁ 1 = w₂ 0 + w₂ 1 := by simpa using congrFun heq 1
  have hsq : (w₁ 1 - w₁ 0) ^ 2 = (w₂ 1 - w₂ 0) ^ 2 := by
    linear_combination (w₁ 0 + w₁ 1 + (w₂ 0 + w₂ 1)) * h1 + 4 * h0
  have hdiff : w₁ 1 - w₁ 0 = w₂ 1 - w₂ 0 := by
    nlinarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  exact funext <| Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩

/-- **The coupled $2 \times 2$ Leroux system is Temple class**: `lerouxChart` satisfies
`IsTempleCoordinateChart` for `lerouxFlux` globally on $\mathbb{R}^2$, with exact Rankine–Hugoniot
shock speeds $\sigma_0 = w_{1,0} + w_{2,0} + w_{1,1}$ along $0$-coordinate lines and
$\sigma_1 = w_{1,0} + w_{1,1} + w_{2,1}$ along $1$-coordinate lines. -/
theorem isTempleCoordinateChart_leroux :
    IsTempleCoordinateChart lerouxFlux lerouxChart Set.univ := by
  intro k w₁ _ w₂ _ hcoord
  fin_cases k
  · have hw1 : w₁ 1 = w₂ 1 := hcoord 1 one_ne_zero
    refine ⟨fun θ _ ↦ ⟨θ, ?_⟩, ⟨w₁ 0 + w₂ 0 + w₁ 1, ?_⟩⟩
    · ext i
      fin_cases i <;> simp [hw1] <;> ring
    · rw [MeasureTheory.satisfiesRankineHugoniot_iff]
      ext i
      fin_cases i <;> simp [hw1] <;> ring
  · have hw0 : w₁ 0 = w₂ 0 := hcoord 0 zero_ne_one
    refine ⟨fun θ _ ↦ ⟨θ, ?_⟩, ⟨w₁ 0 + w₁ 1 + w₂ 1, ?_⟩⟩
    · ext i
      fin_cases i <;> simp [hw0] <;> ring
    · rw [MeasureTheory.satisfiesRankineHugoniot_iff]
      ext i
      fin_cases i <;> simp [hw0] <;> ring

/-- Restriction of `isTempleCoordinateChart_leroux` to the strictly hyperbolic cone
$\{w \in \mathbb{R}^2 : w_0 < 0 \wedge 0 < w_1\}$ on which `lerouxChart` is injective. -/
theorem isTempleCoordinateChart_leroux_negPosCone :
    IsTempleCoordinateChart lerouxFlux lerouxChart {w : Fin 2 → ℝ | w 0 < 0 ∧ 0 < w 1} :=
  isTempleCoordinateChart_leroux.mono (Set.subset_univ _)

end TempleCoordinateChart

/-! ### Section 3: Liu's Shock Entropy Criterion and Scalar-Projected Concavity/Convexity -/

section LiuCurveEntropy

/-- Liu's shock entropy admissibility criterion along a parameterized Hugoniot curve with shock
speed $\sigma(s_-, s_+)$: for every intermediate parameter $s$ in the unordered closed interval
`Set.uIcc sMinus sPlus` with $s \neq s_-$, $\sigma(s_-, s_+) \le \sigma(s_-, s)$. -/
def IsLiuEntropyAdmissible (σ : ℝ → ℝ → ℝ) (sMinus sPlus : ℝ) : Prop :=
  ∀ s ∈ Set.uIcc sMinus sPlus, s ≠ sMinus → σ sMinus sPlus ≤ σ sMinus s

lemma isLiuEntropyAdmissible_def (σ : ℝ → ℝ → ℝ) (sMinus sPlus : ℝ) :
    IsLiuEntropyAdmissible σ sMinus sPlus =
      ∀ s ∈ Set.uIcc sMinus sPlus, s ≠ sMinus → σ sMinus sPlus ≤ σ sMinus s := by rfl

lemma isLiuEntropyAdmissible_iff {σ : ℝ → ℝ → ℝ} {sMinus sPlus : ℝ} :
    IsLiuEntropyAdmissible σ sMinus sPlus ↔
      ∀ s ∈ Set.uIcc sMinus sPlus, s ≠ sMinus → σ sMinus sPlus ≤ σ sMinus s := by rfl

/-- Trivial diagonal admissibility `IsLiuEntropyAdmissible σ s s`. -/
lemma isLiuEntropyAdmissible_self (σ : ℝ → ℝ → ℝ) (s : ℝ) :
    IsLiuEntropyAdmissible σ s s :=
  fun _ hx hne ↦ absurd (by simpa using hx) hne

/-- Bridge from Rankine–Hugoniot compatibility along a parameterized curve $\gamma$ to
`PaperLib.Analysis.PDE.HyperbolicGTV.secantSlope` whenever the $i$-th conservative component is
$r(s)$ and the $i$-th flux component is $g(r(s))$. -/
theorem eq_secantSlope_of_satisfiesRankineHugoniot_curve {ι : Type*}
    {f : (ι → ℝ) → (ι → ℝ)} {γ : ℝ → ι → ℝ} {I : Set ℝ} {r g : ℝ → ℝ} {σ : ℝ → ℝ → ℝ}
    {i : ι} (hr : StrictMonoOn r I)
    (hγ : ∀ s ∈ I, γ s i = r s) (hflux : ∀ s ∈ I, f (γ s) i = g (r s))
    (hrh : ∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ →
      MeasureTheory.SatisfiesRankineHugoniot f (σ s₁ s₂) (γ s₁) (γ s₂))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) (hne : s₁ ≠ s₂) :
    σ s₁ s₂ = PaperLib.Analysis.PDE.HyperbolicGTV.secantSlope g (r s₂) (r s₁) := by
  have hr_ne : γ s₂ i ≠ γ s₁ i := by
    rw [hγ s₁ hs₁, hγ s₂ hs₂]
    exact hr.injOn.ne hs₂ hs₁ hne.symm
  rw [eq_div_of_satisfiesRankineHugoniot hr_ne (hrh s₁ hs₁ s₂ hs₂ hne),
    hγ s₁ hs₁, hγ s₂ hs₂, hflux s₁ hs₁, hflux s₂ hs₂,
    PaperLib.Analysis.PDE.HyperbolicGTV.secantSlope_apply]

/-- Transfer of `StrictConcaveOn` to the image $r(I)$ of a convex set $I \subseteq \mathbb{R}$
under a continuous map $r$ mapping $I$ into $J$. -/
theorem strictConcaveOn_image_of_continuousOn {I J : Set ℝ} {r g : ℝ → ℝ}
    (hI : Convex ℝ I) (hr_cont : ContinuousOn r I) (hmaps : Set.MapsTo r I J)
    (hg : StrictConcaveOn ℝ J g) :
    StrictConcaveOn ℝ (r '' I) g :=
  hg.subset hmaps.image_subset (hI.isPreconnected.image r hr_cont).convex

/-- Transfer of `StrictConvexOn` to the image $r(I)$ of a convex set $I \subseteq \mathbb{R}$
under a continuous map $r$ mapping $I$ into $J$. -/
theorem strictConvexOn_image_of_continuousOn {I J : Set ℝ} {r g : ℝ → ℝ}
    (hI : Convex ℝ I) (hr_cont : ContinuousOn r I) (hmaps : Set.MapsTo r I J)
    (hg : StrictConvexOn ℝ J g) :
    StrictConvexOn ℝ (r '' I) g :=
  hg.subset hmaps.image_subset (hI.isPreconnected.image r hr_cont).convex

/-- **Diagonal characteristic-speed limit**: if $\sigma(s_1, s_2) =
(g(r(s_2)) - g(r(s_1))) / (r(s_2) - r(s_1))$ on $I$, $r$ is strictly increasing on $I$ and
continuous within $I$ at $s_0 \in I$, and $g$ has derivative $g'$ at $r(s_0)$, then
$\sigma(s_0, s) \to g'$ as $s \to s_0$ within $I \setminus \{s_0\}$. -/
theorem tendsto_shockSpeed_nhdsWithin_of_hasDerivAt {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ g' : ℝ}
    (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hcont : ContinuousWithinAt r I s₀) (hg' : HasDerivAt g g' (r s₀)) :
    Filter.Tendsto (σ s₀) (nhdsWithin s₀ (I \ {s₀})) (nhds g') := by
  have hr_tend : Filter.Tendsto r (nhdsWithin s₀ (I \ {s₀}))
      (nhdsWithin (r s₀) ({r s₀}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r
      (hcont.mono sdiff_subset)
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s hs ↦
        Set.mem_compl_singleton_iff.mpr (hr.injOn.ne hs.1 hs₀ hs.2))
  have hslope : Filter.Tendsto (fun s ↦ slope g (r s₀) (r s))
      (nhdsWithin s₀ (I \ {s₀})) (nhds g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg').comp hr_tend
  refine hslope.congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s hs ↦ ?_)
  rw [slope_def_field, ← hσ s₀ hs₀ s hs.1 (Ne.symm hs.2)]

/-! #### Strictly Concave Scalar-Projected Flux -/

/-- **Strict decrease of shock speed in the right state** under strict concavity of the projected
scalar flux $g$ on $r(I)$ and strict monotonicity of $r$ on $I$. -/
theorem shockSpeed_lt_of_lt_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ s₁ s₂ : ℝ}
    (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I)
    (hs₁₀ : s₁ ≠ s₀) (hs₂₀ : s₂ ≠ s₀) (hlt : s₁ < s₂) :
    σ s₀ s₂ < σ s₀ s₁ := by
  rw [hσ s₀ hs₀ s₂ hs₂ hs₂₀.symm, hσ s₀ hs₀ s₁ hs₁ hs₁₀.symm]
  exact hg.secant_strict_mono (mem_image_of_mem r hs₀) (mem_image_of_mem r hs₁)
    (mem_image_of_mem r hs₂) (hr.injOn.ne hs₁ hs₀ hs₁₀) (hr.injOn.ne hs₂ hs₀ hs₂₀)
    (hr hs₁ hs₂ hlt)

/-- Bundled `StrictAntiOn` formulation of `shockSpeed_lt_of_lt_of_strictConcaveOn` on the punctured
domain $I \setminus \{s_0\}$. -/
theorem strictAntiOn_shockSpeed_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ : ℝ}
    (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) :
    StrictAntiOn (σ s₀) (I \ {s₀}) :=
  fun _ hs₁ _ hs₂ hlt ↦
    shockSpeed_lt_of_lt_of_strictConcaveOn hg hr hσ hs₀ hs₁.1 hs₂.1 hs₁.2 hs₂.2 hlt

/-- **Exact Liu admissibility equivalence for a strictly concave projected flux**: on a convex
parameter domain $I \subseteq \mathbb{R}$ with $s_- \neq s_+$, `IsLiuEntropyAdmissible` holds if
and only if $s_- < s_+$. -/
theorem isLiuEntropyAdmissible_iff_lt_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {sMinus sPlus : ℝ}
    (hI : Convex ℝ I) (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hsMinus : sMinus ∈ I) (hsPlus : sPlus ∈ I) (hne : sMinus ≠ sPlus) :
    IsLiuEntropyAdmissible σ sMinus sPlus ↔ sMinus < sPlus := by
  constructor
  · intro hLiu
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · let sMid : ℝ := (sMinus + sPlus) / 2
      have hmid_gt : sPlus < sMid := by dsimp [sMid]; linarith
      have hmid_lt : sMid < sMinus := by dsimp [sMid]; linarith
      have hmid_uIcc : sMid ∈ Set.uIcc sMinus sPlus := by
        rw [Set.uIcc_of_ge hgt.le]
        exact ⟨hmid_gt.le, hmid_lt.le⟩
      have hmid_I : sMid ∈ I := hI.ordConnected.out hsPlus hsMinus ⟨hmid_gt.le, hmid_lt.le⟩
      have hle := hLiu sMid hmid_uIcc hmid_lt.ne
      have hstrict := shockSpeed_lt_of_lt_of_strictConcaveOn hg hr hσ
        hsMinus hsPlus hmid_I hgt.ne hmid_lt.ne hmid_gt
      linarith
  · intro hlt s hs hs_ne
    rw [Set.uIcc_of_le hlt.le] at hs
    have hs_I : s ∈ I := hI.ordConnected.out hsMinus hsPlus hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact le_rfl
    · exact (shockSpeed_lt_of_lt_of_strictConcaveOn hg hr hσ
        hsMinus hs_I hsPlus hs_ne hlt.ne' hs_lt).le

/-- Conservative-coordinate reformulation of `isLiuEntropyAdmissible_iff_lt_of_strictConcaveOn`:
for $s_- \neq s_+$, `IsLiuEntropyAdmissible` holds if and only if $r(s_-) < r(s_+)$. -/
theorem isLiuEntropyAdmissible_iff_map_lt_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {sMinus sPlus : ℝ}
    (hI : Convex ℝ I) (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hsMinus : sMinus ∈ I) (hsPlus : sPlus ∈ I) (hne : sMinus ≠ sPlus) :
    IsLiuEntropyAdmissible σ sMinus sPlus ↔ r sMinus < r sPlus :=
  (isLiuEntropyAdmissible_iff_lt_of_strictConcaveOn hI hg hr hσ hsMinus hsPlus hne).trans
    (hr.lt_iff_lt hsMinus hsPlus).symm

/-- Under strict concavity of $g$ on $r(I)$, any right state $s_+ > s_0$ in $I$ has shock speed
strictly below the characteristic derivative $g'(r(s_0))$. -/
theorem shockSpeed_lt_deriv_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ sPlus g' : ℝ}
    (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hsPlus : sPlus ∈ I) (hg' : HasDerivAt g g' (r s₀))
    (hlt : s₀ < sPlus) :
    σ s₀ sPlus < g' := by
  have hslope := hg.slope_lt_of_hasDerivAt (mem_image_of_mem r hs₀) (mem_image_of_mem r hsPlus)
    (hr hs₀ hsPlus hlt) hg'
  rwa [slope_def_field, ← hσ s₀ hs₀ sPlus hsPlus hlt.ne] at hslope

/-- Under strict concavity of $g$ on $r(I)$, any state $s_+ < s_0$ in $I$ has shock speed strictly
above the characteristic derivative $g'(r(s_0))$. -/
theorem deriv_lt_shockSpeed_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ sPlus g' : ℝ}
    (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hsPlus : sPlus ∈ I) (hg' : HasDerivAt g g' (r s₀))
    (hlt : sPlus < s₀) :
    g' < σ s₀ sPlus := by
  have hslope := hg.lt_slope_of_hasDerivAt (mem_image_of_mem r hsPlus) (mem_image_of_mem r hs₀)
    (hr hsPlus hs₀ hlt) hg'
  rwa [slope_comm, slope_def_field, ← hσ s₀ hs₀ sPlus hsPlus hlt.ne'] at hslope

/-- Bundled diagonal characteristic-speed limit and strict two-sided derivative comparison under
`StrictConcaveOn ℝ (r '' I) g`. -/
theorem tendsto_and_shockSpeed_cmp_deriv_of_strictConcaveOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ g' : ℝ}
    (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hcont : ContinuousWithinAt r I s₀) (hg' : HasDerivAt g g' (r s₀)) :
    Filter.Tendsto (σ s₀) (nhdsWithin s₀ (I \ {s₀})) (nhds g') ∧
      (∀ sPlus ∈ I, s₀ < sPlus → σ s₀ sPlus < g') ∧
      (∀ sPlus ∈ I, sPlus < s₀ → g' < σ s₀ sPlus) :=
  ⟨tendsto_shockSpeed_nhdsWithin_of_hasDerivAt hr hσ hs₀ hcont hg',
    fun _ hsPlus hlt ↦ shockSpeed_lt_deriv_of_strictConcaveOn hg hr hσ hs₀ hsPlus hg' hlt,
    fun _ hsPlus hlt ↦ deriv_lt_shockSpeed_of_strictConcaveOn hg hr hσ hs₀ hsPlus hg' hlt⟩

/-- Full-domain `StrictAntiOn` extension of `strictAntiOn_shockSpeed_of_strictConcaveOn` to all
of $I$ when the diagonal value equals the characteristic derivative $\sigma(s_0, s_0) = g'$. -/
theorem strictAntiOn_shockSpeed_of_strictConcaveOn_of_diag {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ g' : ℝ}
    (hg : StrictConcaveOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hg' : HasDerivAt g g' (r s₀)) (hdiag : σ s₀ s₀ = g') :
    StrictAntiOn (σ s₀) I := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_cases h₁ : s₁ = s₀
  · rw [h₁, hdiag]
    exact shockSpeed_lt_deriv_of_strictConcaveOn hg hr hσ hs₀ hs₂ hg' (h₁ ▸ hlt)
  · by_cases h₂ : s₂ = s₀
    · rw [h₂, hdiag]
      exact deriv_lt_shockSpeed_of_strictConcaveOn hg hr hσ hs₀ hs₁ hg' (h₂ ▸ hlt)
    · exact shockSpeed_lt_of_lt_of_strictConcaveOn hg hr hσ hs₀ hs₁ hs₂ h₁ h₂ hlt

/-! #### Strictly Convex Scalar-Projected Flux (Deduced via `-g`) -/

private lemma neg_shockSpeed_eq {I : Set ℝ} {r g : ℝ → ℝ} {σ : ℝ → ℝ → ℝ}
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a)) :
    ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      (-σ a b) = ((-g) (r b) - (-g) (r a)) / (r b - r a) := by
  intro a ha b hb hne
  rw [hσ a ha b hb hne, Pi.neg_apply, Pi.neg_apply]
  ring

/-- **Strict increase of shock speed in the right state** under strict convexity of the projected
scalar flux $g$ on $r(I)$ and strict monotonicity of $r$ on $I$, deduced from
`shockSpeed_lt_of_lt_of_strictConcaveOn` applied to $-g$. -/
theorem shockSpeed_lt_of_lt_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ s₁ s₂ : ℝ}
    (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I)
    (hs₁₀ : s₁ ≠ s₀) (hs₂₀ : s₂ ≠ s₀) (hlt : s₁ < s₂) :
    σ s₀ s₁ < σ s₀ s₂ :=
  neg_lt_neg_iff.mp <| shockSpeed_lt_of_lt_of_strictConcaveOn hg.neg hr
    (σ := fun a b ↦ -σ a b) (neg_shockSpeed_eq hσ) hs₀ hs₁ hs₂ hs₁₀ hs₂₀ hlt

/-- Bundled `StrictMonoOn` formulation of `shockSpeed_lt_of_lt_of_strictConvexOn` on the punctured
domain $I \setminus \{s_0\}$. -/
theorem strictMonoOn_shockSpeed_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ : ℝ}
    (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) :
    StrictMonoOn (σ s₀) (I \ {s₀}) :=
  fun _ hs₁ _ hs₂ hlt ↦
    shockSpeed_lt_of_lt_of_strictConvexOn hg hr hσ hs₀ hs₁.1 hs₂.1 hs₁.2 hs₂.2 hlt

/-- **Exact Liu admissibility equivalence for a strictly convex projected flux**: on a convex
parameter domain $I \subseteq \mathbb{R}$ with $s_- \neq s_+$, `IsLiuEntropyAdmissible` holds if
and only if $s_+ < s_-$, deduced directly from `isLiuEntropyAdmissible_iff_lt_of_strictConcaveOn`
applied to $-g$ under parameter reflection. -/
theorem isLiuEntropyAdmissible_iff_gt_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {sMinus sPlus : ℝ}
    (hI : Convex ℝ I) (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hsMinus : sMinus ∈ I) (hsPlus : sPlus ∈ I) (hne : sMinus ≠ sPlus) :
    IsLiuEntropyAdmissible σ sMinus sPlus ↔ sPlus < sMinus := by
  let I' : Set ℝ := Neg.neg ⁻¹' I
  let r' : ℝ → ℝ := fun t ↦ -r (-t)
  let g' : ℝ → ℝ := fun y ↦ -g (-y)
  let σ' : ℝ → ℝ → ℝ := fun a b ↦ σ (-a) (-b)
  have hI' : Convex ℝ I' := hI.is_linear_preimage IsLinearMap.isLinearMap_neg
  have hr' : StrictMonoOn r' I' :=
    fun a ha b hb hab ↦ neg_lt_neg (hr hb ha (neg_lt_neg hab))
  have hg_neg : StrictConcaveOn ℝ (r '' I) (-g) := hg.neg
  have hg' : StrictConcaveOn ℝ (r' '' I') g' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u v hu hv huv
      obtain ⟨c, hcI, hrc⟩ := hg_neg.1 ⟨-a, ha, rfl⟩ ⟨-b, hb, rfl⟩ hu hv huv
      refine ⟨-c, by simpa [I'] using hcI, ?_⟩
      simp only [r', neg_neg, hrc, smul_eq_mul]
      ring
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne_xy u v hu hv huv
      have hne_ab : r (-a) ≠ r (-b) := fun heq ↦ hne_xy (by simp [r', heq])
      have hconc := hg_neg.2 ⟨-a, ha, rfl⟩ ⟨-b, hb, rfl⟩ hne_ab hu hv huv
      dsimp only [g', Pi.neg_apply, smul_eq_mul] at hconc ⊢
      rw [show -(u * r' a + v * r' b) = u * r (-a) + v * r (-b) by dsimp [r']; ring]
      simp only [r', neg_neg]
      exact hconc
  have hσ' : ∀ a ∈ I', ∀ b ∈ I', a ≠ b → σ' a b = (g' (r' b) - g' (r' a)) / (r' b - r' a) := by
    intro a ha b hb hab
    have hneg_ne : -a ≠ -b := neg_injective.ne hab
    dsimp only [σ', g', r']
    rw [neg_neg, neg_neg, hσ (-a) ha (-b) hb hneg_ne,
      show -g (r (-b)) - -g (r (-a)) = -(g (r (-b)) - g (r (-a))) by ring,
      show -r (-b) - -r (-a) = -(r (-b) - r (-a)) by ring, neg_div_neg_eq]
  have hiff_liu : IsLiuEntropyAdmissible σ sMinus sPlus ↔
      IsLiuEntropyAdmissible σ' (-sMinus) (-sPlus) := by
    rw [isLiuEntropyAdmissible_iff, isLiuEntropyAdmissible_iff]
    constructor
    · intro h t ht ht_ne
      have ht_mem : -t ∈ Set.uIcc sMinus sPlus := by
        rw [Set.mem_uIcc] at ht ⊢
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      simpa [σ'] using h (-t) ht_mem (fun heq ↦ ht_ne (by linarith))
    · intro h s hs hs_ne
      have hs_mem : -s ∈ Set.uIcc (-sMinus) (-sPlus) := by
        rw [Set.mem_uIcc] at hs ⊢
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      simpa [σ'] using h (-s) hs_mem (neg_injective.ne hs_ne)
  rw [hiff_liu, isLiuEntropyAdmissible_iff_lt_of_strictConcaveOn hI' hg' hr' hσ'
    (by simpa [I'] using hsMinus) (by simpa [I'] using hsPlus) (neg_injective.ne hne),
    neg_lt_neg_iff]

/-- Conservative-coordinate reformulation of `isLiuEntropyAdmissible_iff_gt_of_strictConvexOn`:
for $s_- \neq s_+$, `IsLiuEntropyAdmissible` holds if and only if $r(s_+) < r(s_-)$. -/
theorem isLiuEntropyAdmissible_iff_map_gt_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {sMinus sPlus : ℝ}
    (hI : Convex ℝ I) (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hsMinus : sMinus ∈ I) (hsPlus : sPlus ∈ I) (hne : sMinus ≠ sPlus) :
    IsLiuEntropyAdmissible σ sMinus sPlus ↔ r sPlus < r sMinus :=
  (isLiuEntropyAdmissible_iff_gt_of_strictConvexOn hI hg hr hσ hsMinus hsPlus hne).trans
    (hr.lt_iff_lt hsPlus hsMinus).symm

/-- Under strict convexity of $g$ on $r(I)$, any right state $s_+ > s_0$ in $I$ has shock speed
strictly above the characteristic derivative $g'(r(s_0))$, deduced via $-g$. -/
theorem deriv_lt_shockSpeed_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ sPlus g' : ℝ}
    (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hsPlus : sPlus ∈ I) (hg' : HasDerivAt g g' (r s₀))
    (hlt : s₀ < sPlus) :
    g' < σ s₀ sPlus :=
  neg_lt_neg_iff.mp <| shockSpeed_lt_deriv_of_strictConcaveOn hg.neg hr
    (σ := fun a b ↦ -σ a b) (neg_shockSpeed_eq hσ) hs₀ hsPlus hg'.neg hlt

/-- Under strict convexity of $g$ on $r(I)$, any state $s_+ < s_0$ in $I$ has shock speed strictly
below the characteristic derivative $g'(r(s_0))$, deduced via $-g$. -/
theorem shockSpeed_lt_deriv_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ sPlus g' : ℝ}
    (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hsPlus : sPlus ∈ I) (hg' : HasDerivAt g g' (r s₀))
    (hlt : sPlus < s₀) :
    σ s₀ sPlus < g' :=
  neg_lt_neg_iff.mp <| deriv_lt_shockSpeed_of_strictConcaveOn hg.neg hr
    (σ := fun a b ↦ -σ a b) (neg_shockSpeed_eq hσ) hs₀ hsPlus hg'.neg hlt

/-- Bundled diagonal characteristic-speed limit and strict two-sided derivative comparison under
`StrictConvexOn ℝ (r '' I) g`, deduced via `-g`. -/
theorem tendsto_and_shockSpeed_cmp_deriv_of_strictConvexOn {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ g' : ℝ}
    (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hcont : ContinuousWithinAt r I s₀) (hg' : HasDerivAt g g' (r s₀)) :
    Filter.Tendsto (σ s₀) (nhdsWithin s₀ (I \ {s₀})) (nhds g') ∧
      (∀ sPlus ∈ I, s₀ < sPlus → g' < σ s₀ sPlus) ∧
      (∀ sPlus ∈ I, sPlus < s₀ → σ s₀ sPlus < g') :=
  ⟨tendsto_shockSpeed_nhdsWithin_of_hasDerivAt hr hσ hs₀ hcont hg',
    fun _ hsPlus hlt ↦ deriv_lt_shockSpeed_of_strictConvexOn hg hr hσ hs₀ hsPlus hg' hlt,
    fun _ hsPlus hlt ↦ shockSpeed_lt_deriv_of_strictConvexOn hg hr hσ hs₀ hsPlus hg' hlt⟩

/-- Full-domain `StrictMonoOn` extension of `strictMonoOn_shockSpeed_of_strictConvexOn` to all
of $I$ when the diagonal value equals the characteristic derivative $\sigma(s_0, s_0) = g'$,
deduced via `-g`. -/
theorem strictMonoOn_shockSpeed_of_strictConvexOn_of_diag {I : Set ℝ} {r g : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {s₀ g' : ℝ}
    (hg : StrictConvexOn ℝ (r '' I) g) (hr : StrictMonoOn r I)
    (hσ : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → σ a b = (g (r b) - g (r a)) / (r b - r a))
    (hs₀ : s₀ ∈ I) (hg' : HasDerivAt g g' (r s₀)) (hdiag : σ s₀ s₀ = g') :
    StrictMonoOn (σ s₀) I :=
  fun _ hs₁ _ hs₂ hlt ↦ neg_lt_neg_iff.mp <|
    strictAntiOn_shockSpeed_of_strictConcaveOn_of_diag hg.neg hr
      (σ := fun a b ↦ -σ a b) (neg_shockSpeed_eq hσ) hs₀ hg'.neg (congrArg Neg.neg hdiag)
      hs₁ hs₂ hlt

end LiuCurveEntropy

/-! ### Section 4: Concrete Positive and Negative Witnesses on `Fin 2 → ℝ` -/

section ConcreteWitnesses

/-- Positive distinct-state witness for vanishing `hugoniotDet2` on `Fin 2 → ℝ` via a $0$-shock of
the coupled Leroux system. -/
theorem exists_hugoniotDet2_eq_zero_of_ne :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMinus uPlus : Fin 2 → ℝ),
      uMinus ≠ uPlus ∧ hugoniotDet2 f uMinus uPlus = 0 := by
  refine ⟨lerouxFlux, lerouxChart ![-1, 1], lerouxChart ![-2, 1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · exact isTempleCoordinateChart_leroux.hugoniotDet2_eq_zero (k := 0) (Set.mem_univ _)
      (Set.mem_univ _) (Fin.forall_fin_two.mpr ⟨fun hj ↦ absurd rfl hj, fun _ ↦ rfl⟩)

/-- Non-vanishing witness for `hugoniotDet2` (and refutation of single-shock Rankine–Hugoniot
compatibility) on `Fin 2 → ℝ` across a transverse two-shock corner of the coupled Leroux system. -/
theorem exists_hugoniotDet2_ne_zero :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMinus uPlus : Fin 2 → ℝ),
      uMinus ≠ uPlus ∧ hugoniotDet2 f uMinus uPlus ≠ 0 ∧
        ¬ ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot f σ uMinus uPlus := by
  let uMinus : Fin 2 → ℝ := lerouxChart ![1, -1]
  let uMid : Fin 2 → ℝ := lerouxChart ![2, -1]
  let uPlus : Fin 2 → ℝ := lerouxChart ![2, -2]
  have hrh₀ : MeasureTheory.SatisfiesRankineHugoniot lerouxFlux 2 uMinus uMid := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    refine funext <| Fin.forall_fin_two.mpr
      ⟨by norm_num [uMinus, uMid, lerouxFlux_apply_zero, lerouxChart_apply_zero,
          lerouxChart_apply_one],
       by norm_num [uMinus, uMid, lerouxFlux_apply_one, lerouxChart_apply_zero,
          lerouxChart_apply_one]⟩
  have hrh₁ : MeasureTheory.SatisfiesRankineHugoniot lerouxFlux (-1) uMid uPlus := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    refine funext <| Fin.forall_fin_two.mpr
      ⟨by norm_num [uMid, uPlus, lerouxFlux_apply_zero, lerouxChart_apply_zero,
          lerouxChart_apply_one],
       by norm_num [uMid, uPlus, lerouxFlux_apply_one, lerouxChart_apply_zero,
          lerouxChart_apply_one]⟩
  have hne : uMinus ≠ uPlus := fun h ↦ by
    have h0 := congrFun h 0
    simp [uMinus, uPlus] at h0
    norm_num at h0
  have harea : (uMid 0 - uMinus 0) * (uPlus 1 - uMid 1) -
      (uMid 1 - uMinus 1) * (uPlus 0 - uMid 0) ≠ 0 := by
    simp [uMinus, uMid, uPlus]; norm_num
  obtain ⟨hdet, hnot_rh⟩ := not_exists_rankineHugoniot_of_intermediate_shocks hrh₀ hrh₁ hne
    (by norm_num) harea
  exact ⟨lerouxFlux, uMinus, uPlus, hne, hdet, hnot_rh⟩

/-- In conservative coordinates $\Phi = \mathrm{id}$, the coupled Leroux system fails to be a
Temple coordinate chart on $\mathbb{R}^2$ because its conservative coordinate lines are not
Hugoniot loci. -/
theorem not_isTempleCoordinateChart_leroux_id :
    ¬ IsTempleCoordinateChart lerouxFlux id Set.univ := by
  intro h
  have hdet := h.hugoniotDet2_eq_zero (k := 1) (w₁ := ![1, 0]) (w₂ := ![1, 1])
    (Set.mem_univ _) (Set.mem_univ _)
    (Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun hj ↦ absurd rfl hj⟩)
  simp [hugoniotDet2_apply] at hdet

/-- Positive non-degenerate witness for `IsTempleCoordinateChart` on `Fin 2 → ℝ` with an injective
nonlinear chart on a nonempty open domain. -/
theorem exists_isTempleCoordinateChart :
    ∃ (f Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Uw : Set (Fin 2 → ℝ)),
      IsOpen Uw ∧ Uw.Nonempty ∧ Set.InjOn Φ Uw ∧ IsTempleCoordinateChart f Φ Uw := by
  refine ⟨lerouxFlux, lerouxChart, {w : Fin 2 → ℝ | w 0 < 0 ∧ 0 < w 1}, ?_, ?_,
    injOn_lerouxChart_negPosCone, isTempleCoordinateChart_leroux_negPosCone⟩
  · exact (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  · exact ⟨![-1, 1], by simp⟩

/-- Negative witness for `IsTempleCoordinateChart` on `Fin 2 → ℝ`. -/
theorem exists_not_isTempleCoordinateChart :
    ∃ (f Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Uw : Set (Fin 2 → ℝ)),
      ¬ IsTempleCoordinateChart f Φ Uw :=
  ⟨lerouxFlux, id, Set.univ, not_isTempleCoordinateChart_leroux_id⟩

/-- Positive distinct-state witness for `IsLiuEntropyAdmissible` along the $1$-shock curve of the
coupled Leroux system ($w_0 = 2$, $\sigma_1(s_-, s_+) = 2 - s_- - s_+$). -/
theorem exists_isLiuEntropyAdmissible :
    ∃ (σ : ℝ → ℝ → ℝ) (sMinus sPlus : ℝ),
      sMinus ≠ sPlus ∧ IsLiuEntropyAdmissible σ sMinus sPlus := by
  refine ⟨fun sMinus sPlus ↦ 2 - sMinus - sPlus, 1, 2, by norm_num, ?_⟩
  intro s hs _
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
  linarith [hs.2]

/-- Negative distinct-state witness for `IsLiuEntropyAdmissible` along an expansive jump of the
$1$-shock curve of the coupled Leroux system. -/
theorem exists_not_isLiuEntropyAdmissible :
    ∃ (σ : ℝ → ℝ → ℝ) (sMinus sPlus : ℝ),
      sMinus ≠ sPlus ∧ ¬ IsLiuEntropyAdmissible σ sMinus sPlus := by
  refine ⟨fun sMinus sPlus ↦ 2 - sMinus - sPlus, 2, 1, by norm_num, fun h ↦ ?_⟩
  have hmid : (3 / 2 : ℝ) ∈ Set.uIcc (2 : ℝ) 1 := by
    rw [Set.uIcc_of_ge (by norm_num : (1 : ℝ) ≤ 2)]
    exact ⟨by norm_num, by norm_num⟩
  have hle := h (3 / 2) hmid (by norm_num)
  linarith

end ConcreteWitnesses

end ConservationLaw
