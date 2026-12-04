module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Conservative Clip-and-Scale Slope Limiting

Formalizes the conservative clip-and-scale slope limiter on finite nodal stencils, proving
unconditional zero-sum preservation for limited nodal fluctuations, weighted cell-average
conservation, and local bound preservation when clipping bounds are centered at the cell average.

## Main declarations

- `NumericalAnalysis.DiscontinuousGalerkin.clipInterval`: pointwise clipping
  $\tilde{H}_j = \max(H_j^{\min}, \min(H_j, H_j^{\max}))$.
- `NumericalAnalysis.DiscontinuousGalerkin.clipAndScaleFlux`: conservative rescaling of clipped
  fluctuations enforcing $\sum_{j \in s} H_j^* = 0$.
- `NumericalAnalysis.DiscontinuousGalerkin.clipAndScaleNode`: reconstructed limited nodal value
  $u_j^* = \bar{u} + H_j^* / m_j$.
- `NumericalAnalysis.DiscontinuousGalerkin.sum_clipAndScaleFlux_eq_zero`: exact zero-sum property
  $\sum_{j \in s} H_j^* = 0$.
- `NumericalAnalysis.DiscontinuousGalerkin.weighted_avg_clipAndScaleNode`: conservation of the
  mass-weighted cell average $\frac{1}{m} \sum_{j \in s} m_j u_j^* = \bar{u}$.
- `NumericalAnalysis.DiscontinuousGalerkin.clipAndScaleFlux_mem_Icc`: preservation of admissible
  fluctuation bounds $[H_j^{\min}, H_j^{\max}]$ containing $0$.
- `NumericalAnalysis.DiscontinuousGalerkin.clipAndScaleNode_mem_Icc`: local bound preservation
  $u_j^{\min} \le u_j^* \le u_j^{\max}$.
-/

public section

noncomputable section

namespace NumericalAnalysis.DiscontinuousGalerkin

section ClipAndScale

variable {ι : Type*}

/-- Pointwise interval clipping $\tilde{H} = \max(H^{\min}, \min(H, H^{\max}))$. -/
@[expose] def clipInterval (hMin hMax h : ℝ) : ℝ :=
  max hMin (min h hMax)

@[simp]
theorem clipInterval_def (hMin hMax h : ℝ) :
    clipInterval hMin hMax h = max hMin (min h hMax) :=
  rfl

theorem clipInterval_ge_left (hMin hMax h : ℝ) :
    hMin ≤ clipInterval hMin hMax h := by
  rw [clipInterval_def]
  exact le_max_left hMin _

theorem clipInterval_le_right {hMin hMax : ℝ} (hBounds : hMin ≤ hMax) (h : ℝ) :
    clipInterval hMin hMax h ≤ hMax := by
  rw [clipInterval_def]
  exact max_le hBounds (min_le_right h hMax)

/-- Conservative clip-and-scale flux rescaling on a finite stencil `s`: given clipped
fluctuations `hTilde`, scales positive entries by `-P⁻ / P⁺` when `P⁺ + P⁻ > 0` and negative
entries by `-P⁺ / P⁻` when `P⁺ + P⁻ < 0`. -/
@[expose] def clipAndScaleFlux (s : Finset ι) (hTilde : ι → ℝ) (j : ι) : ℝ :=
  let pPos := ∑ i ∈ s, max 0 (hTilde i)
  let pNeg := ∑ i ∈ s, min 0 (hTilde i)
  if 0 < hTilde j ∧ 0 < pPos + pNeg then
    -(pNeg / pPos) * hTilde j
  else if hTilde j < 0 ∧ pPos + pNeg < 0 then
    -(pPos / pNeg) * hTilde j
  else
    hTilde j

@[simp]
theorem clipAndScaleFlux_def (s : Finset ι) (hTilde : ι → ℝ) (j : ι) :
    clipAndScaleFlux s hTilde j =
      let pPos := ∑ i ∈ s, max 0 (hTilde i)
      let pNeg := ∑ i ∈ s, min 0 (hTilde i)
      if 0 < hTilde j ∧ 0 < pPos + pNeg then
        -(pNeg / pPos) * hTilde j
      else if hTilde j < 0 ∧ pPos + pNeg < 0 then
        -(pPos / pNeg) * hTilde j
      else
        hTilde j :=
  rfl

/-- Reconstructed limited nodal value $u_j^* = \bar{u} + H_j^* / m_j$. -/
@[expose] def clipAndScaleNode (uBar m_j hStar_j : ℝ) : ℝ :=
  uBar + hStar_j / m_j

@[simp]
theorem clipAndScaleNode_def (uBar m_j hStar_j : ℝ) :
    clipAndScaleNode uBar m_j hStar_j = uBar + hStar_j / m_j :=
  rfl

private lemma pos_add_neg_eq_sum (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, max 0 (g i)) + (∑ i ∈ s, min 0 (g i)) = ∑ i ∈ s, g i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (g i) with hi | hi
  · simp [max_eq_right hi, min_eq_left hi]
  · simp [max_eq_left hi, min_eq_right hi]

/-- Unconditional zero-sum property $\sum_{j \in s} H_j^* = 0$ for any clipped fluctuations
`hTilde`. -/
theorem sum_clipAndScaleFlux_eq_zero (s : Finset ι) (hTilde : ι → ℝ) :
    ∑ j ∈ s, clipAndScaleFlux s hTilde j = 0 := by
  set pPos := ∑ i ∈ s, max 0 (hTilde i)
  set pNeg := ∑ i ∈ s, min 0 (hTilde i)
  have hpPos0 : 0 ≤ pPos := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hpNeg0 : pNeg ≤ 0 := Finset.sum_nonpos fun _ _ ↦ min_le_left 0 _
  rcases lt_trichotomy (pPos + pNeg) 0 with hlt | heq | hgt
  · have hpNeg_ne : pNeg ≠ 0 := by linarith
    have hterm : ∀ j ∈ s, clipAndScaleFlux s hTilde j =
        max 0 (hTilde j) + -(pPos / pNeg) * min 0 (hTilde j) := by
      intro j _
      rw [clipAndScaleFlux_def]
      dsimp only
      split_ifs with h1 h2
      · linarith [h1.2]
      · rw [max_eq_left (le_of_lt h2.1), min_eq_right (le_of_lt h2.1), zero_add]
      · have hj : 0 ≤ hTilde j := by
          by_contra hltj
          push Not at hltj
          exact h2 ⟨hltj, hlt⟩
        rw [max_eq_right hj, min_eq_left hj, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    change pPos + -(pPos / pNeg) * pNeg = 0
    rw [neg_mul, div_mul_cancel₀ _ hpNeg_ne, add_neg_cancel]
  · have hterm : ∀ j ∈ s, clipAndScaleFlux s hTilde j = hTilde j := by
      intro j _
      rw [clipAndScaleFlux_def]
      dsimp only
      split_ifs with h1 h2
      · linarith [h1.2]
      · linarith [h2.2]
      · rfl
    rw [Finset.sum_congr rfl hterm, ← pos_add_neg_eq_sum s hTilde]
    exact heq
  · have hpPos_ne : pPos ≠ 0 := by linarith
    have hterm : ∀ j ∈ s, clipAndScaleFlux s hTilde j =
        -(pNeg / pPos) * max 0 (hTilde j) + min 0 (hTilde j) := by
      intro j _
      rw [clipAndScaleFlux_def]
      dsimp only
      split_ifs with h1 h2
      · rw [max_eq_right (le_of_lt h1.1), min_eq_left (le_of_lt h1.1), add_zero]
      · linarith [h2.2]
      · have hj : hTilde j ≤ 0 := by
          by_contra hgtj
          push Not at hgtj
          exact h1 ⟨hgtj, hgt⟩
        rw [max_eq_left hj, min_eq_right hj, mul_zero, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    change -(pNeg / pPos) * pPos + pNeg = 0
    rw [neg_mul, div_mul_cancel₀ _ hpPos_ne, neg_add_cancel]

/-- Exact conservation of the weighted cell average
$\frac{1}{m} \sum_{j \in s} m_j u_j^* = \bar{u}$ when $\sum_{j \in s} m_j = m$ and $m_j \neq 0$. -/
theorem weighted_avg_clipAndScaleNode (s : Finset ι) (uBar m : ℝ) (mass hTilde : ι → ℝ)
    (hm_sum : ∑ j ∈ s, mass j = m) (hm : m ≠ 0) (hm_ne : ∀ j ∈ s, mass j ≠ 0) :
    m⁻¹ * ∑ j ∈ s, mass j * clipAndScaleNode uBar (mass j) (clipAndScaleFlux s hTilde j) =
      uBar := by
  have hterm : ∀ j ∈ s,
      mass j * clipAndScaleNode uBar (mass j) (clipAndScaleFlux s hTilde j) =
        mass j * uBar + clipAndScaleFlux s hTilde j := by
    intro j hj
    rw [clipAndScaleNode_def, mul_add, mul_div_cancel₀ _ (hm_ne j hj)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hm_sum,
    sum_clipAndScaleFlux_eq_zero, add_zero, inv_mul_cancel_left₀ hm]

/-- Admissible fluctuation bounds $[H_j^{\min}, H_j^{\max}]$ containing $0$ are preserved by
`clipAndScaleFlux`. -/
theorem clipAndScaleFlux_mem_Icc {s : Finset ι} {hMin hMax hTilde : ι → ℝ}
    (hZeroMin : ∀ j ∈ s, hMin j ≤ 0) (hZeroMax : ∀ j ∈ s, 0 ≤ hMax j)
    (hClipMin : ∀ j ∈ s, hMin j ≤ hTilde j) (hClipMax : ∀ j ∈ s, hTilde j ≤ hMax j)
    {j : ι} (hj : j ∈ s) :
    hMin j ≤ clipAndScaleFlux s hTilde j ∧ clipAndScaleFlux s hTilde j ≤ hMax j := by
  set pPos := ∑ i ∈ s, max 0 (hTilde i)
  set pNeg := ∑ i ∈ s, min 0 (hTilde i)
  have hpPos0 : 0 ≤ pPos := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hpNeg0 : pNeg ≤ 0 := Finset.sum_nonpos fun _ _ ↦ min_le_left 0 _
  rw [clipAndScaleFlux_def]
  dsimp only
  split_ifs with h1 h2
  · have hpPos_pos : 0 < pPos := by linarith [h1.2]
    have hratio_nonneg : 0 ≤ -(pNeg / pPos) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hpNeg0 (le_of_lt hpPos_pos))
    have hratio_le : -(pNeg / pPos) ≤ 1 := by
      rw [← neg_div]
      exact (div_le_iff₀ hpPos_pos).mpr (by linarith [h1.2])
    have hscaled_nonneg : 0 ≤ -(pNeg / pPos) * hTilde j :=
      mul_nonneg hratio_nonneg (le_of_lt h1.1)
    have hscaled_le : -(pNeg / pPos) * hTilde j ≤ hTilde j := by
      calc
        -(pNeg / pPos) * hTilde j ≤ 1 * hTilde j :=
          mul_le_mul_of_nonneg_right hratio_le (le_of_lt h1.1)
        _ = hTilde j := one_mul _
    exact ⟨le_trans (hZeroMin j hj) hscaled_nonneg, le_trans hscaled_le (hClipMax j hj)⟩
  · have hpNeg_neg : pNeg < 0 := by linarith [h2.2]
    have hratio_nonneg : 0 ≤ -(pPos / pNeg) :=
      neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hpPos0 (le_of_lt hpNeg_neg))
    have hratio_le : -(pPos / pNeg) ≤ 1 := by
      rw [← neg_div]
      exact (div_le_iff_of_neg hpNeg_neg).mpr (by linarith [h2.2])
    have hscaled_nonpos : -(pPos / pNeg) * hTilde j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hratio_nonneg (le_of_lt h2.1)
    have hscaled_ge : hTilde j ≤ -(pPos / pNeg) * hTilde j := by
      calc
        hTilde j = 1 * hTilde j := (one_mul _).symm
        _ ≤ -(pPos / pNeg) * hTilde j :=
          mul_le_mul_of_nonpos_right hratio_le (le_of_lt h2.1)
    exact ⟨le_trans (hClipMin j hj) hscaled_ge, le_trans hscaled_nonpos (hZeroMax j hj)⟩
  · exact ⟨hClipMin j hj, hClipMax j hj⟩

/-- Local bound preservation $u_j^{\min} \le u_j^* \le u_j^{\max}$ for reconstructed nodal
states when clipping bounds are centered at the cell average:
$H_j^{\min} = m_j(u_j^{\min} - \bar{u})$ and $H_j^{\max} = m_j(u_j^{\max} - \bar{u})$. -/
theorem clipAndScaleNode_mem_Icc {s : Finset ι} {uBar : ℝ} {mass uMin uMax hRaw : ι → ℝ}
    (hm_pos : ∀ j ∈ s, 0 < mass j)
    (hu_bounds : ∀ j ∈ s, uMin j ≤ uBar ∧ uBar ≤ uMax j)
    {j : ι} (hj : j ∈ s) :
    let hTilde := fun i ↦
      clipInterval (mass i * (uMin i - uBar)) (mass i * (uMax i - uBar)) (hRaw i)
    uMin j ≤ clipAndScaleNode uBar (mass j) (clipAndScaleFlux s hTilde j) ∧
      clipAndScaleNode uBar (mass j) (clipAndScaleFlux s hTilde j) ≤ uMax j := by
  intro hTilde
  have hZeroMin : ∀ i ∈ s, mass i * (uMin i - uBar) ≤ 0 := fun i hi ↦
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hm_pos i hi)) (sub_nonpos.mpr (hu_bounds i hi).1)
  have hZeroMax : ∀ i ∈ s, 0 ≤ mass i * (uMax i - uBar) := fun i hi ↦
    mul_nonneg (le_of_lt (hm_pos i hi)) (sub_nonneg.mpr (hu_bounds i hi).2)
  have hOrder : ∀ i ∈ s, mass i * (uMin i - uBar) ≤ mass i * (uMax i - uBar) := fun i hi ↦
    le_trans (hZeroMin i hi) (hZeroMax i hi)
  have hBounds := clipAndScaleFlux_mem_Icc hZeroMin hZeroMax
    (fun i hi ↦ clipInterval_ge_left (mass i * (uMin i - uBar))
      (mass i * (uMax i - uBar)) (hRaw i))
    (fun i hi ↦ clipInterval_le_right (hOrder i hi) (hRaw i)) hj
  rw [clipAndScaleNode_def]
  have hm_j : 0 < mass j := hm_pos j hj
  constructor
  · have hdiv : uMin j - uBar ≤ clipAndScaleFlux s hTilde j / mass j :=
      (le_div_iff₀ hm_j).mpr (by linarith [hBounds.1])
    linarith
  · have hdiv : clipAndScaleFlux s hTilde j / mass j ≤ uMax j - uBar :=
      (div_le_iff₀ hm_j).mpr (by linarith [hBounds.2])
    linarith

end ClipAndScale

end NumericalAnalysis.DiscontinuousGalerkin
