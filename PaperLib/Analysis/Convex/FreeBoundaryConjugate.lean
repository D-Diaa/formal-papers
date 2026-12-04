module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Real

/-!
# Free-Boundary Potential and Area Integrand Fenchel Conjugates

This module computes exact Legendre–Fenchel conjugates and biconjugates for two model integrands
arising in nonparametric minimal-surface free-boundary problems:

1. The lower semicontinuous, nonconvex step-ramp potential
   `g(t) = -t` for `t ≤ 0`, `g(t) = 0` for `0 < t < 1`, and `g(t) = -1` for `t ≥ 1`, whose Fenchel
   conjugate is `g^*(s) = s + 1` on `[-1, 0]` (and `⊤` elsewhere) and whose biconjugate is
   `g^{**}(t) = -min(t, 1)`, with strict convexification gap `{t | g^{**}(t) < g(t)} = (0, 1)`.
2. The nonparametric area integrand `Φ(z) = √(1 + ‖z‖²)` on an arbitrary real inner product space,
   together with its linear-growth bounds, convexity, exact Fenchel conjugate
   `Φ^*(p) = -√(1 - ‖p‖²)` for `‖p‖ ≤ 1` (and `⊤` for `‖p‖ > 1`), and the partial Fenchel
   conjugate of the coupled free-boundary integrand `Φ(z) + λ g(t)`.

All proofs use standard Lean axioms only.
-/

open scoped RealInnerProductSpace

namespace Convex

public section

noncomputable section

/-! ### Step-ramp free-boundary potential -/

/-- The nonconvex, lower semicontinuous step-ramp potential taking `-t` on `(-∞, 0]`, `0` on
`(0, 1)`, and `-1` on `[1, ∞)`. -/
def freeBoundaryPotential (t : ℝ) : ℝ :=
  if t ≤ 0 then -t else if t < 1 then 0 else -1

/-- Unapplied definitional equation for `freeBoundaryPotential`. -/
theorem freeBoundaryPotential_def :
    freeBoundaryPotential = fun t : ℝ =>
      if t ≤ 0 then -t else if t < 1 then 0 else -1 := by
  rfl

/-- Pointwise unfolding lemma for `freeBoundaryPotential`. -/
theorem freeBoundaryPotential_apply (t : ℝ) :
    freeBoundaryPotential t = if t ≤ 0 then -t else if t < 1 then 0 else -1 := by
  rfl

/-- Evaluation of `freeBoundaryPotential` on `(-∞, 0]`. -/
theorem freeBoundaryPotential_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    freeBoundaryPotential t = -t := by
  rw [freeBoundaryPotential_apply]
  exact ite_eq_left_iff.mpr fun h => absurd ht h

/-- Evaluation of `freeBoundaryPotential` on `[0, 1)`. -/
theorem freeBoundaryPotential_of_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    freeBoundaryPotential t = 0 := by
  rw [freeBoundaryPotential_apply]
  rcases ht with ⟨h0, h1⟩
  split_ifs with hle
  · linarith
  · rfl

/-- Evaluation of `freeBoundaryPotential` on `[1, ∞)`. -/
theorem freeBoundaryPotential_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    freeBoundaryPotential t = -1 := by
  rw [freeBoundaryPotential_apply]
  split_ifs <;> linarith

/-- Value of `freeBoundaryPotential` at `0`. -/
@[simp]
theorem freeBoundaryPotential_zero : freeBoundaryPotential 0 = 0 := by
  simpa using freeBoundaryPotential_of_nonpos (le_refl (0 : ℝ))

/-- Value of `freeBoundaryPotential` at `1`. -/
@[simp]
theorem freeBoundaryPotential_one : freeBoundaryPotential 1 = -1 :=
  freeBoundaryPotential_of_one_le le_rfl

/-- Global lower bound `-1 ≤ freeBoundaryPotential t`. -/
theorem neg_one_le_freeBoundaryPotential (t : ℝ) :
    -1 ≤ freeBoundaryPotential t := by
  rw [freeBoundaryPotential_apply]
  split_ifs <;> linarith

/-- The step-ramp potential is antitone on `ℝ`. -/
theorem antitone_freeBoundaryPotential : Antitone freeBoundaryPotential := by
  intro a b hab
  rw [freeBoundaryPotential_apply, freeBoundaryPotential_apply]
  split_ifs <;> linarith

/-- The step-ramp potential is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_freeBoundaryPotential :
    LowerSemicontinuous freeBoundaryPotential := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases h1 : y < -1
  · have hpre : freeBoundaryPotential ⁻¹' Set.Iic y = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le h1 (neg_one_le_freeBoundaryPotential t)
    rw [hpre]
    exact isClosed_empty
  · by_cases h2 : y < 0
    · have hpre : freeBoundaryPotential ⁻¹' Set.Iic y = Set.Ici (1 : ℝ) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
        rw [freeBoundaryPotential_apply]
        split_ifs <;> constructor <;> intro h <;> linarith
      rw [hpre]
      exact isClosed_Ici
    · have hpre : freeBoundaryPotential ⁻¹' Set.Iic y = Set.Ici (-y) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
        rw [freeBoundaryPotential_apply]
        split_ifs <;> constructor <;> intro h <;> linarith
      rw [hpre]
      exact isClosed_Ici

/-- On `[0, ∞)`, `freeBoundaryPotential` is nonpositive. -/
theorem freeBoundaryPotential_nonpos_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    freeBoundaryPotential t ≤ 0 := by
  rw [freeBoundaryPotential_apply]
  split_ifs <;> linarith

/-- On `[0, ∞)`, `freeBoundaryPotential` coincides with `-1_{[1, ∞)}`. -/
theorem freeBoundaryPotential_eq_neg_indicator_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    freeBoundaryPotential t = -(Set.Ici (1 : ℝ)).indicator 1 t := by
  by_cases h1 : 1 ≤ t
  · rw [freeBoundaryPotential_of_one_le h1, Set.indicator_of_mem h1, Pi.one_apply]
  · have hlt : t < 1 := lt_of_not_ge h1
    rw [freeBoundaryPotential_of_Ico ⟨ht, hlt⟩, Set.indicator_of_notMem h1, neg_zero]

/-! ### Exact Fenchel conjugate and biconjugate of `freeBoundaryPotential` -/

/-- `EReal`-valued lift of `freeBoundaryPotential`. -/
def freeBoundaryPotentialEReal (t : ℝ) : EReal :=
  (freeBoundaryPotential t : EReal)

/-- Unapplied definitional equation for `freeBoundaryPotentialEReal`. -/
theorem freeBoundaryPotentialEReal_def :
    freeBoundaryPotentialEReal = fun t : ℝ => (freeBoundaryPotential t : EReal) := by
  rfl

/-- Application lemma for `freeBoundaryPotentialEReal`. -/
@[simp]
theorem freeBoundaryPotentialEReal_apply (t : ℝ) :
    freeBoundaryPotentialEReal t = (freeBoundaryPotential t : EReal) := by
  rfl

/-- One-dimensional Fenchel conjugate of `freeBoundaryPotential`. -/
def freeBoundaryPotentialConjugate (s : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) freeBoundaryPotentialEReal s

/-- Unapplied definitional equation for `freeBoundaryPotentialConjugate`. -/
theorem freeBoundaryPotentialConjugate_def :
    freeBoundaryPotentialConjugate =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) freeBoundaryPotentialEReal := by
  rfl

private theorem ereal_eq_top_of_forall_coe_le {a : EReal}
    (h : ∀ M : ℝ, (M : EReal) ≤ a) : a = ⊤ := by
  cases a using EReal.rec with
  | bot =>
    have h0 := h 0
    exact absurd h0 (by simp)
  | coe r =>
    have h1 := h (r + 1)
    rw [EReal.coe_le_coe_iff] at h1
    linarith
  | top => rfl

/-- Exact closed-form formula for the Fenchel conjugate of `freeBoundaryPotential`. -/
theorem freeBoundaryPotentialConjugate_eq (s : ℝ) :
    freeBoundaryPotentialConjugate s =
      if -1 ≤ s ∧ s ≤ 0 then ((s + 1 : ℝ) : EReal) else ⊤ := by
  rw [freeBoundaryPotentialConjugate_def]
  split_ifs with hs
  · rcases hs with ⟨hlo, hhi⟩
    apply le_antisymm
    · apply TauCeti.fenchelConjugate_le
      intro t
      rw [LinearMap.mul_apply', freeBoundaryPotentialEReal_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, freeBoundaryPotential_apply]
      split_ifs <;> nlinarith
    · have h1 :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          freeBoundaryPotentialEReal 1 s
      rw [LinearMap.mul_apply', freeBoundaryPotentialEReal_apply,
        freeBoundaryPotential_one, ← EReal.coe_sub] at h1
      simpa [sub_neg_eq_add] using h1
  · apply ereal_eq_top_of_forall_coe_le
    intro M
    by_cases hlo : s < -1
    · set t : ℝ := min 0 ((M + 1) / (s + 1))
      have ht0 : t ≤ 0 := min_le_left _ _
      have ht_le : t ≤ (M + 1) / (s + 1) := min_le_right _ _
      have hs1 : s + 1 < 0 := by linarith
      have hmul : M + 1 ≤ t * (s + 1) := by
        have h := mul_le_mul_of_nonpos_right ht_le hs1.le
        rwa [div_mul_cancel₀ _ hs1.ne] at h
      have hsub :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          freeBoundaryPotentialEReal t s
      rw [LinearMap.mul_apply', freeBoundaryPotentialEReal_apply,
        freeBoundaryPotential_of_nonpos ht0, ← EReal.coe_sub] at hsub
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hsub
    · have hhi : 0 < s := by
        push Not at hs hlo
        exact hs hlo
      set t : ℝ := max 1 ((M - 1) / s)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_ge : (M - 1) / s ≤ t := le_max_right _ _
      have hmul : M - 1 ≤ t * s := by
        have h := mul_le_mul_of_nonneg_right ht_ge hhi.le
        rwa [div_mul_cancel₀ _ hhi.ne'] at h
      have hsub :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          freeBoundaryPotentialEReal t s
      rw [LinearMap.mul_apply', freeBoundaryPotentialEReal_apply,
        freeBoundaryPotential_of_one_le ht1, ← EReal.coe_sub] at hsub
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hsub

/-- Scaled Fenchel conjugate identity for `lam > 0`. -/
theorem scaled_freeBoundaryPotentialConjugate_eq {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    (lam : EReal) * freeBoundaryPotentialConjugate (s / lam) =
      if -lam ≤ s ∧ s ≤ 0 then ((s + lam : ℝ) : EReal) else ⊤ := by
  rw [freeBoundaryPotentialConjugate_eq]
  have hiff : (-1 ≤ s / lam ∧ s / lam ≤ 0) ↔ (-lam ≤ s ∧ s ≤ 0) := by
    constructor <;> intro ⟨h1, h2⟩
    · exact ⟨by rwa [le_div_iff₀ hlam, neg_one_mul] at h1,
        by rwa [div_le_iff₀ hlam, zero_mul] at h2⟩
    · exact ⟨by rwa [le_div_iff₀ hlam, neg_one_mul],
        by rwa [div_le_iff₀ hlam, zero_mul]⟩
  split_ifs with h1 h2 h2
  · rw [← EReal.coe_mul]
    congr 1
    field_simp [hlam.ne']
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact EReal.coe_mul_top_of_pos hlam

/-- Fenchel conjugate of the scaled potential `lam * freeBoundaryPotential` for `lam > 0`. -/
theorem fenchelConjugate_smul_freeBoundaryPotential {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun t : ℝ => ((lam * freeBoundaryPotential t : ℝ) : EReal)) s =
        (lam : EReal) * freeBoundaryPotentialConjugate (s / lam) := by
  rw [scaled_freeBoundaryPotentialConjugate_eq hlam]
  split_ifs with hs
  · rcases hs with ⟨hlo, hhi⟩
    apply le_antisymm
    · apply TauCeti.fenchelConjugate_le
      intro t
      rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff,
        freeBoundaryPotential_apply]
      split_ifs <;> nlinarith
    · have h1 :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          (fun t : ℝ => ((lam * freeBoundaryPotential t : ℝ) : EReal)) 1 s
      rw [LinearMap.mul_apply', freeBoundaryPotential_one, ← EReal.coe_sub] at h1
      simpa [sub_neg_eq_add] using h1
  · apply ereal_eq_top_of_forall_coe_le
    intro M
    by_cases hlo : s < -lam
    · set t : ℝ := min 0 ((M + 1) / (s + lam))
      have ht0 : t ≤ 0 := min_le_left _ _
      have ht_le : t ≤ (M + 1) / (s + lam) := min_le_right _ _
      have hsl : s + lam < 0 := by linarith
      have hmul : M + 1 ≤ t * (s + lam) := by
        have h := mul_le_mul_of_nonpos_right ht_le hsl.le
        rwa [div_mul_cancel₀ _ hsl.ne] at h
      have hsub :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          (fun u : ℝ => ((lam * freeBoundaryPotential u : ℝ) : EReal)) t s
      rw [LinearMap.mul_apply', freeBoundaryPotential_of_nonpos ht0, ← EReal.coe_sub] at hsub
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hsub
    · have hhi : 0 < s := by
        push Not at hs hlo
        exact hs hlo
      set t : ℝ := max 1 ((M - lam) / s)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_ge : (M - lam) / s ≤ t := le_max_right _ _
      have hmul : M - lam ≤ t * s := by
        have h := mul_le_mul_of_nonneg_right ht_ge hhi.le
        rwa [div_mul_cancel₀ _ hhi.ne'] at h
      have hsub :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          (fun u : ℝ => ((lam * freeBoundaryPotential u : ℝ) : EReal)) t s
      rw [LinearMap.mul_apply', freeBoundaryPotential_of_one_le ht1, ← EReal.coe_sub] at hsub
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hsub

/-- Fenchel biconjugate (closed convex hull) of `freeBoundaryPotential`. -/
def freeBoundaryPotentialBiconjugate (t : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) freeBoundaryPotentialConjugate t

/-- Unapplied definitional equation for `freeBoundaryPotentialBiconjugate`. -/
theorem freeBoundaryPotentialBiconjugate_def :
    freeBoundaryPotentialBiconjugate =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) freeBoundaryPotentialConjugate := by
  rfl

/-- Exact closed-form formula for the Fenchel biconjugate of `freeBoundaryPotential`. -/
theorem freeBoundaryPotentialBiconjugate_eq (t : ℝ) :
    freeBoundaryPotentialBiconjugate t = ((-min t 1 : ℝ) : EReal) := by
  rw [freeBoundaryPotentialBiconjugate_def]
  apply le_antisymm
  · apply TauCeti.fenchelConjugate_le
    intro s
    rw [LinearMap.mul_apply', freeBoundaryPotentialConjugate_eq]
    split_ifs with hs
    · rcases hs with ⟨hlo, hhi⟩
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases le_total t 1 with ht | ht
      · rw [min_eq_left ht]
        nlinarith
      · rw [min_eq_right ht]
        nlinarith
    · rw [EReal.sub_top]
      exact bot_le
  · rcases le_total t 1 with ht | ht
    · rw [min_eq_left ht]
      have h :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          freeBoundaryPotentialConjugate (-1) t
      rw [LinearMap.mul_apply', freeBoundaryPotentialConjugate_eq] at h
      have hmem : -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 0 := by norm_num
      rw [ite_eq_left_iff.mpr (fun hc => absurd hmem hc), ← EReal.coe_sub] at h
      simpa using h
    · rw [min_eq_right ht]
      have h :=
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          freeBoundaryPotentialConjugate 0 t
      rw [LinearMap.mul_apply', freeBoundaryPotentialConjugate_eq] at h
      have hmem : -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 := by norm_num
      rw [ite_eq_left_iff.mpr (fun hc => absurd hmem hc), ← EReal.coe_sub] at h
      simpa using h

/-- The Fenchel biconjugate everywhere minorizes `freeBoundaryPotential`. -/
theorem freeBoundaryPotentialBiconjugate_le (t : ℝ) :
    freeBoundaryPotentialBiconjugate t ≤ freeBoundaryPotentialEReal t := by
  rw [freeBoundaryPotentialBiconjugate_eq, freeBoundaryPotentialEReal_apply,
    EReal.coe_le_coe_iff, freeBoundaryPotential_apply]
  split_ifs with ht0 ht1
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_left (le_of_lt ht1)]
    linarith
  · rw [min_eq_right (not_lt.mp ht1)]

/-- The strict convexification gap `{t | g^{**}(t) < g(t)}` equals `(0, 1)`. -/
theorem setOf_freeBoundaryPotentialBiconjugate_lt :
    {t : ℝ | freeBoundaryPotentialBiconjugate t < freeBoundaryPotentialEReal t} =
      Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [freeBoundaryPotentialBiconjugate_eq, freeBoundaryPotentialEReal_apply,
    EReal.coe_lt_coe_iff, freeBoundaryPotential_apply]
  split_ifs with ht0 ht1
  · rw [min_eq_left (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [min_eq_left (le_of_lt ht1)]
    have hpos : 0 < t := lt_of_not_ge ht0
    constructor <;> intro _ <;> [exact ⟨hpos, ht1⟩; linarith]
  · rw [min_eq_right (not_lt.mp ht1)]
    constructor <;> intro h
    · linarith
    · linarith [h.2]

/-- Outside `(0, 1)`, `freeBoundaryPotential` coincides with its Fenchel biconjugate. -/
theorem freeBoundaryPotentialBiconjugate_eq_of_not_mem_Ioo {t : ℝ}
    (ht : t ∉ Set.Ioo (0 : ℝ) 1) :
    freeBoundaryPotentialBiconjugate t = freeBoundaryPotentialEReal t := by
  have hle := freeBoundaryPotentialBiconjugate_le t
  have hnotlt : ¬ freeBoundaryPotentialBiconjugate t < freeBoundaryPotentialEReal t := by
    intro hlt
    have hmem : t ∈ {u : ℝ | freeBoundaryPotentialBiconjugate u < freeBoundaryPotentialEReal u} :=
      hlt
    rw [setOf_freeBoundaryPotentialBiconjugate_lt] at hmem
    exact ht hmem
  exact le_antisymm hle (le_of_not_gt hnotlt)

/-! ### Nonparametric area integrand and its Fenchel conjugate -/

section AreaIntegrandNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Nonparametric area integrand `Φ(z) = √(1 + ‖z‖²)` on a real normed space. -/
def areaIntegrand (z : E) : ℝ :=
  Real.sqrt (1 + ‖z‖ ^ 2)

/-- Unapplied definitional equation for `areaIntegrand`. -/
theorem areaIntegrand_def :
    (areaIntegrand (E := E)) = fun z : E => Real.sqrt (1 + ‖z‖ ^ 2) := by
  rfl

/-- Pointwise unfolding lemma for `areaIntegrand`. -/
theorem areaIntegrand_apply (z : E) :
    areaIntegrand z = Real.sqrt (1 + ‖z‖ ^ 2) := by
  rfl

/-- Value of `areaIntegrand` at `0`. -/
@[simp]
theorem areaIntegrand_zero : areaIntegrand (0 : E) = 1 := by
  rw [areaIntegrand_apply]
  simp

/-- Positivity of `areaIntegrand`. -/
theorem areaIntegrand_pos (z : E) : 0 < areaIntegrand z := by
  rw [areaIntegrand_apply]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Nonnegativity of `areaIntegrand`. -/
theorem areaIntegrand_nonneg (z : E) : 0 ≤ areaIntegrand z :=
  (areaIntegrand_pos z).le

/-- Linear lower bound `‖z‖ ≤ √(1 + ‖z‖²)`. -/
theorem norm_le_areaIntegrand (z : E) : ‖z‖ ≤ areaIntegrand z := by
  rw [areaIntegrand_apply]
  calc
    ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Linear upper bound `√(1 + ‖z‖²) ≤ 1 + ‖z‖`. -/
theorem areaIntegrand_le_one_add_norm (z : E) : areaIntegrand z ≤ 1 + ‖z‖ := by
  rw [areaIntegrand_apply]
  calc
    Real.sqrt (1 + ‖z‖ ^ 2) ≤ Real.sqrt ((1 + ‖z‖) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    _ = 1 + ‖z‖ := Real.sqrt_sq (by positivity)

/-- Global convexity of `areaIntegrand` on any real normed space. -/
theorem convexOn_areaIntegrand [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (areaIntegrand (E := E)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [areaIntegrand_apply, areaIntegrand_apply, areaIntegrand_apply]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = |a| * ‖x‖ + |b| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖x‖ + b * ‖y‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : 1 + ‖a • x + b • y‖ ^ 2 ≤ 1 + (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    have hnn : 0 ≤ ‖a • x + b • y‖ := norm_nonneg _
    nlinarith
  have hcs :
      1 + ‖x‖ * ‖y‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : (1 + ‖x‖ * ‖y‖) ^ 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    calc
      1 + ‖x‖ * ‖y‖ = Real.sqrt ((1 + ‖x‖ * ‖y‖) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := Real.sqrt_le_sqrt hsq
  have h2 :
      1 + (a * ‖x‖ + b * ‖y‖) ^ 2 ≤
        (a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by
    have hsx : Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hsy : Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hmul : 2 * a * b + 2 * a * b * (‖x‖ * ‖y‖) ≤
        2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * a * b)
      have hring : 2 * a * b * (1 + ‖x‖ * ‖y‖) = 2 * a * b + 2 * a * b * (‖x‖ * ‖y‖) := by ring
      linarith
    have hid :
        (a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 -
            (1 + (a * ‖x‖ + b * ‖y‖) ^ 2) =
          a ^ 2 + b ^ 2 +
            2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) -
            2 * a * b * (‖x‖ * ‖y‖) - 1 := by
      calc
        (a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 -
            (1 + (a * ‖x‖ + b * ‖y‖) ^ 2) =
          a ^ 2 * Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 + b ^ 2 * Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 +
            2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) -
            (1 + (a * ‖x‖ + b * ‖y‖) ^ 2) := by ring
        _ = a ^ 2 + b ^ 2 +
            2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) -
            2 * a * b * (‖x‖ * ‖y‖) - 1 := by
          rw [hsx, hsy]
          ring
    have hab2 : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by nlinarith [hab]
    linarith
  calc
    Real.sqrt (1 + ‖a • x + b • y‖ ^ 2)
        ≤ Real.sqrt ((a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans h1 h2)
    _ = a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2) :=
          Real.sqrt_sq (by positivity)

/-- Joint free-boundary area integrand `Φ(z) + λ g(t)`. -/
def freeBoundaryIntegrand (lam : ℝ) (t : ℝ) (z : E) : ℝ :=
  areaIntegrand z + lam * freeBoundaryPotential t

/-- Unapplied definitional equation for `freeBoundaryIntegrand`. -/
theorem freeBoundaryIntegrand_def (lam t : ℝ) :
    (freeBoundaryIntegrand (E := E) lam t) =
      fun z : E => areaIntegrand z + lam * freeBoundaryPotential t := by
  rfl

/-- Pointwise unfolding lemma for `freeBoundaryIntegrand`. -/
theorem freeBoundaryIntegrand_apply (lam t : ℝ) (z : E) :
    freeBoundaryIntegrand lam t z = areaIntegrand z + lam * freeBoundaryPotential t := by
  rfl

end AreaIntegrandNormed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fenchel conjugate of `areaIntegrand` with respect to the canonical inner product pairing. -/
def areaIntegrandConjugate (p : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (fun z : E => (areaIntegrand z : EReal)) p

/-- Unapplied definitional equation for `areaIntegrandConjugate`. -/
theorem areaIntegrandConjugate_def :
    (areaIntegrandConjugate (E := E)) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z : E => (areaIntegrand z : EReal)) := by
  rfl

private theorem inner_sub_areaIntegrand_le {p : E} (hp : ‖p‖ ≤ 1) (z : E) :
    ⟪z, p⟫ - areaIntegrand z ≤ -Real.sqrt (1 - ‖p‖ ^ 2) := by
  have hcs : ⟪z, p⟫ ≤ ‖z‖ * ‖p‖ := real_inner_le_norm z p
  have hp2 : 0 ≤ 1 - ‖p‖ ^ 2 := by
    have : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    linarith
  have hmain : ‖z‖ * ‖p‖ + Real.sqrt (1 - ‖p‖ ^ 2) ≤ areaIntegrand z := by
    rw [areaIntegrand_apply]
    have hsq : (‖z‖ * ‖p‖ + Real.sqrt (1 - ‖p‖ ^ 2)) ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
      have hsr : Real.sqrt (1 - ‖p‖ ^ 2) ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt hp2
      have hnonneg : 0 ≤ (‖z‖ * Real.sqrt (1 - ‖p‖ ^ 2) - ‖p‖) ^ 2 := sq_nonneg _
      nlinarith
    calc
      ‖z‖ * ‖p‖ + Real.sqrt (1 - ‖p‖ ^ 2)
          = Real.sqrt ((‖z‖ * ‖p‖ + Real.sqrt (1 - ‖p‖ ^ 2)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsq
  linarith

private theorem areaIntegrandConjugate_eq_of_norm_lt_one {p : E} (hp : ‖p‖ < 1) :
    areaIntegrandConjugate p = ((-Real.sqrt (1 - ‖p‖ ^ 2) : ℝ) : EReal) := by
  rw [areaIntegrandConjugate_def]
  apply le_antisymm
  · apply TauCeti.fenchelConjugate_le
    intro z
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact inner_sub_areaIntegrand_le hp.le z
  · have hpos : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    set s : ℝ := Real.sqrt (1 - ‖p‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt hpos.le
    set z : E := s⁻¹ • p
    have hsub :=
      TauCeti.sub_le_fenchelConjugate (B := innerₗ E)
        (fun w : E => (areaIntegrand w : EReal)) z p
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
    have hval : ⟪z, p⟫ - areaIntegrand z = -s := by
      have hinner : ⟪z, p⟫ = s⁻¹ * ‖p‖ ^ 2 := by
        simp only [z, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hnormz : ‖z‖ ^ 2 = s⁻¹ ^ 2 * ‖p‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow]
      have hrad : 1 + ‖z‖ ^ 2 = (s⁻¹) ^ 2 := by
        rw [hnormz]
        field_simp [hs_pos.ne']
        linarith
      have harea : areaIntegrand z = s⁻¹ := by
        rw [areaIntegrand_apply, hrad, Real.sqrt_sq (inv_pos.mpr hs_pos).le]
      rw [hinner, harea]
      field_simp [hs_pos.ne']
      linarith
    rwa [hval] at hsub

private theorem areaIntegrandConjugate_eq_of_norm_eq_one {p : E} (hp : ‖p‖ = 1) :
    areaIntegrandConjugate p = ((0 : ℝ) : EReal) := by
  rw [areaIntegrandConjugate_def]
  apply le_antisymm
  · apply TauCeti.fenchelConjugate_le
    intro z
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h := inner_sub_areaIntegrand_le hp.le z
    simpa [hp] using h
  · apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    cases a using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      rw [EReal.coe_lt_coe_iff] at ha
      have hr : 0 < -r := by linarith
      set t : ℝ := max 0 ((1 - r ^ 2) / (2 * (-r))) + 1
      have ht_pos : 0 < t := by
        have : 0 ≤ max 0 ((1 - r ^ 2) / (2 * (-r))) := le_max_left _ _
        linarith
      have ht_gt : (1 - r ^ 2) / (2 * (-r)) < t := by
        have : (1 - r ^ 2) / (2 * (-r)) ≤ max 0 ((1 - r ^ 2) / (2 * (-r))) := le_max_right _ _
        linarith
      have hmul : 1 - r ^ 2 < 2 * (-r) * t := by
        have h := mul_lt_mul_of_pos_left ht_gt (by positivity : 0 < 2 * (-r))
        rwa [mul_div_cancel₀ _ (by positivity)] at h
      have hsub :=
        TauCeti.sub_le_fenchelConjugate (B := innerₗ E)
          (fun w : E => (areaIntegrand w : EReal)) (t • p) p
      rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
      have hinner : ⟪t • p, p⟫ = t := by
        simp [inner_smul_left, hp]
      have harea : areaIntegrand (t • p) = Real.sqrt (1 + t ^ 2) := by
        rw [areaIntegrand_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hp, mul_one]
      have hle : r ≤ t - Real.sqrt (1 + t ^ 2) := by
        have hsq : 1 + t ^ 2 ≤ (t - r) ^ 2 := by nlinarith
        have hsqrt : Real.sqrt (1 + t ^ 2) ≤ t - r := by
          calc
            Real.sqrt (1 + t ^ 2) ≤ Real.sqrt ((t - r) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = t - r := Real.sqrt_sq (by linarith)
        linarith
      rw [hinner, harea] at hsub
      exact le_trans (EReal.coe_le_coe_iff.mpr hle) hsub

/-- Exact closed-form Fenchel conjugate of the nonparametric area integrand on any real inner
product space. -/
theorem areaIntegrandConjugate_eq (p : E) :
    areaIntegrandConjugate p =
      if ‖p‖ ≤ 1 then ((-Real.sqrt (1 - ‖p‖ ^ 2) : ℝ) : EReal) else ⊤ := by
  split_ifs with hp
  · rcases lt_or_eq_of_le hp with hlt | heq
    · exact areaIntegrandConjugate_eq_of_norm_lt_one hlt
    · simpa [heq] using areaIntegrandConjugate_eq_of_norm_eq_one heq
  · have hgt : 1 < ‖p‖ := lt_of_not_ge hp
    rw [areaIntegrandConjugate_def]
    apply ereal_eq_top_of_forall_coe_le
    intro M
    have hcoeff : 0 < ‖p‖ * (‖p‖ - 1) := by nlinarith
    set t : ℝ := max 0 ((M + 1) / (‖p‖ * (‖p‖ - 1)))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht_ge : (M + 1) / (‖p‖ * (‖p‖ - 1)) ≤ t := le_max_right _ _
    have hmul : M + 1 ≤ t * (‖p‖ * (‖p‖ - 1)) := by
      have h := mul_le_mul_of_nonneg_right ht_ge hcoeff.le
      rwa [div_mul_cancel₀ _ hcoeff.ne'] at h
    have hsub :=
      TauCeti.sub_le_fenchelConjugate (B := innerₗ E)
        (fun w : E => (areaIntegrand w : EReal)) (t • p) p
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
    have hinner : ⟪t • p, p⟫ = t * ‖p‖ ^ 2 := by
      simp [inner_smul_left]
    have harea : areaIntegrand (t • p) ≤ 1 + t * ‖p‖ := by
      have h := areaIntegrand_le_one_add_norm (t • p)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h
    have hM : M ≤ ⟪t • p, p⟫ - areaIntegrand (t • p) := by
      rw [hinner]
      nlinarith
    exact le_trans (EReal.coe_le_coe_iff.mpr hM) hsub

/-- Partial Fenchel conjugate of `freeBoundaryIntegrand lam t` in the gradient variable `z`. -/
theorem fenchelConjugate_freeBoundaryIntegrand (lam t : ℝ) (p : E) :
    TauCeti.fenchelConjugate (innerₗ E)
      (fun z : E => (freeBoundaryIntegrand lam t z : EReal)) p =
        if ‖p‖ ≤ 1 then
          ((-Real.sqrt (1 - ‖p‖ ^ 2) - lam * freeBoundaryPotential t : ℝ) : EReal)
        else ⊤ := by
  have hfun :
      (fun z : E => (freeBoundaryIntegrand lam t z : EReal)) =
        fun z : E => (areaIntegrand z : EReal) + ((lam * freeBoundaryPotential t : ℝ) : EReal) := by
    ext z
    rw [freeBoundaryIntegrand_apply, EReal.coe_add]
  rw [hfun, TauCeti.fenchelConjugate_add_const, ← areaIntegrandConjugate_def,
    areaIntegrandConjugate_eq]
  split_ifs
  · rw [← EReal.coe_sub]
  · exact EReal.top_sub_coe _

/-- On `[0, 1)`, the partial Fenchel conjugate of `freeBoundaryIntegrand` simplifies to that of
`areaIntegrand` alone. -/
theorem fenchelConjugate_freeBoundaryIntegrand_of_Ico (lam : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (p : E) :
    TauCeti.fenchelConjugate (innerₗ E)
      (fun z : E => (freeBoundaryIntegrand lam t z : EReal)) p =
        if ‖p‖ ≤ 1 then ((-Real.sqrt (1 - ‖p‖ ^ 2) : ℝ) : EReal) else ⊤ := by
  rw [fenchelConjugate_freeBoundaryIntegrand, freeBoundaryPotential_of_Ico ht]
  simp

end InnerProduct

/-! ### Concrete evaluation witnesses -/

/-- Positive witness: `t = 1 / 2` lies in the strict convexification gap `(0, 1)`. -/
theorem witness_freeBoundaryPotentialBiconjugate_lt_half :
    freeBoundaryPotentialBiconjugate (1 / 2 : ℝ) <
      freeBoundaryPotentialEReal (1 / 2 : ℝ) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  rw [← setOf_freeBoundaryPotentialBiconjugate_lt] at hmem
  exact hmem

/-- Negative witness at the left endpoint `t = 0`: no convexification gap. -/
theorem witness_freeBoundaryPotentialBiconjugate_eq_zero :
    freeBoundaryPotentialBiconjugate 0 = freeBoundaryPotentialEReal 0 :=
  freeBoundaryPotentialBiconjugate_eq_of_not_mem_Ioo (by norm_num)

/-- Negative witness at the right endpoint `t = 1`: no convexification gap. -/
theorem witness_freeBoundaryPotentialBiconjugate_eq_one :
    freeBoundaryPotentialBiconjugate 1 = freeBoundaryPotentialEReal 1 :=
  freeBoundaryPotentialBiconjugate_eq_of_not_mem_Ioo (by norm_num)

/-- Concrete witness inside the unit ball: `areaIntegrandConjugate (0 : ℝ) = -1`. -/
theorem witness_areaIntegrandConjugate_zero :
    areaIntegrandConjugate (0 : ℝ) = ((-1 : ℝ) : EReal) := by
  rw [areaIntegrandConjugate_eq]
  norm_num

/-- Concrete witness outside the unit ball: `areaIntegrandConjugate (2 : ℝ) = ⊤`. -/
theorem witness_areaIntegrandConjugate_two :
    areaIntegrandConjugate (2 : ℝ) = ⊤ := by
  rw [areaIntegrandConjugate_eq]
  norm_num

end

end

end Convex
