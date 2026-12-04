module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Zalesak Flux-Corrected Transport Limiting

Formalizes the multidimensional Zalesak flux-corrected transport (FCT) limiting algorithm on finite
index sets, establishing bound preservation, global positivity preservation, and discrete
conservation when nodal correction factors are shared across incident elements.

## Main declarations

- `NumericalAnalysis.DiscontinuousGalerkin.zalesakPosSum`: sum of positive antidiffusive fluxes
  $P^+ = \sum_{p \in s} \max(0, f_p)$.
- `NumericalAnalysis.DiscontinuousGalerkin.zalesakNegSum`: sum of negative antidiffusive fluxes
  $P^- = \sum_{p \in s} \min(0, f_p)$.
- `NumericalAnalysis.DiscontinuousGalerkin.zalesakBoundRatioPos`: upper Zalesak bound ratio
  $R^+ = \min(1, Q^+ / P^+)$ (with $R^+ = 1$ when $P^+ \le 0$).
- `NumericalAnalysis.DiscontinuousGalerkin.zalesakBoundRatioNeg`: lower Zalesak bound ratio
  $R^- = \min(1, Q^- / P^-)$ (with $R^- = 1$ when $P^- \ge 0$).
- `NumericalAnalysis.DiscontinuousGalerkin.zalesakFactor`: nodal/face Zalesak correction factor
  $\alpha_p \in [0, 1]$.
- `NumericalAnalysis.DiscontinuousGalerkin.fctUpdate`: flux-corrected scalar update
  $u^{n+1} = u^L + \gamma^{-1} \sum_{p \in s} \alpha_p f_p$.
- `NumericalAnalysis.DiscontinuousGalerkin.fctUpdate_le_upper`: upper local bound preservation.
- `NumericalAnalysis.DiscontinuousGalerkin.lower_le_fctUpdate`: lower local bound preservation.
- `NumericalAnalysis.DiscontinuousGalerkin.fctUpdate_nonneg`: non-negativity preservation for
  non-negative low-order states.
- `NumericalAnalysis.DiscontinuousGalerkin.fctUpdate_pos`: strict positivity preservation for
  strictly positive low-order states.
- `NumericalAnalysis.DiscontinuousGalerkin.sum_fctUpdate_eq_of_nodal_zero`: global discrete
  conservation across elements sharing node-based correction factors.
-/

public section

noncomputable section

namespace NumericalAnalysis.DiscontinuousGalerkin

section ZalesakLimiter

variable {ι : Type*}

/-- Sum of positive antidiffusive fluxes $P^+ = \sum_{p \in s} \max(0, f_p)$. -/
@[expose] def zalesakPosSum (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ p ∈ s, max 0 (f p)

@[simp]
theorem zalesakPosSum_def (s : Finset ι) (f : ι → ℝ) :
    zalesakPosSum s f = ∑ p ∈ s, max 0 (f p) :=
  rfl

/-- Sum of negative antidiffusive fluxes $P^- = \sum_{p \in s} \min(0, f_p)$. -/
@[expose] def zalesakNegSum (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ p ∈ s, min 0 (f p)

@[simp]
theorem zalesakNegSum_def (s : Finset ι) (f : ι → ℝ) :
    zalesakNegSum s f = ∑ p ∈ s, min 0 (f p) :=
  rfl

theorem zalesakPosSum_nonneg (s : Finset ι) (f : ι → ℝ) :
    0 ≤ zalesakPosSum s f :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

theorem zalesakNegSum_nonpos (s : Finset ι) (f : ι → ℝ) :
    zalesakNegSum s f ≤ 0 :=
  Finset.sum_nonpos fun _ _ ↦ min_le_left 0 _

theorem zalesakPosSum_add_zalesakNegSum (s : Finset ι) (f : ι → ℝ) :
    zalesakPosSum s f + zalesakNegSum s f = ∑ p ∈ s, f p := by
  simp only [zalesakPosSum_def, zalesakNegSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases le_total 0 (f p) with hp | hp
  · simp [max_eq_right hp, min_eq_left hp]
  · simp [max_eq_left hp, min_eq_right hp]

/-- Upper Zalesak bound ratio $R^+ = \min(1, Q^+ / P^+)$, set to $1$ when $P^+ \le 0$. -/
@[expose] def zalesakBoundRatioPos (s : Finset ι) (f : ι → ℝ) (qPos : ℝ) : ℝ :=
  if zalesakPosSum s f ≤ 0 then 1 else min 1 (qPos / zalesakPosSum s f)

@[simp]
theorem zalesakBoundRatioPos_def (s : Finset ι) (f : ι → ℝ) (qPos : ℝ) :
    zalesakBoundRatioPos s f qPos =
      if zalesakPosSum s f ≤ 0 then 1 else min 1 (qPos / zalesakPosSum s f) :=
  rfl

/-- Lower Zalesak bound ratio $R^- = \min(1, Q^- / P^-)$, set to $1$ when $P^- \ge 0$. -/
@[expose] def zalesakBoundRatioNeg (s : Finset ι) (f : ι → ℝ) (qNeg : ℝ) : ℝ :=
  if 0 ≤ zalesakNegSum s f then 1 else min 1 (qNeg / zalesakNegSum s f)

@[simp]
theorem zalesakBoundRatioNeg_def (s : Finset ι) (f : ι → ℝ) (qNeg : ℝ) :
    zalesakBoundRatioNeg s f qNeg =
      if 0 ≤ zalesakNegSum s f then 1 else min 1 (qNeg / zalesakNegSum s f) :=
  rfl

/-- Elemental Zalesak correction factor $\alpha_p$: selects $R^+$ if $f_p \ge 0$ and $R^-$ if
$f_p < 0$. -/
@[expose] def zalesakFactor (s : Finset ι) (f : ι → ℝ) (qPos qNeg : ℝ) (p : ι) : ℝ :=
  if 0 ≤ f p then zalesakBoundRatioPos s f qPos else zalesakBoundRatioNeg s f qNeg

@[simp]
theorem zalesakFactor_def (s : Finset ι) (f : ι → ℝ) (qPos qNeg : ℝ) (p : ι) :
    zalesakFactor s f qPos qNeg p =
      if 0 ≤ f p then zalesakBoundRatioPos s f qPos else zalesakBoundRatioNeg s f qNeg :=
  rfl

theorem zalesakBoundRatioPos_nonneg {s : Finset ι} {f : ι → ℝ} {qPos : ℝ} (hq : 0 ≤ qPos) :
    0 ≤ zalesakBoundRatioPos s f qPos := by
  rw [zalesakBoundRatioPos_def]
  split_ifs with hp
  · exact zero_le_one
  · push Not at hp
    exact le_min zero_le_one (div_nonneg hq (le_of_lt hp))

theorem zalesakBoundRatioPos_le_one (s : Finset ι) (f : ι → ℝ) (qPos : ℝ) :
    zalesakBoundRatioPos s f qPos ≤ 1 := by
  rw [zalesakBoundRatioPos_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

theorem zalesakBoundRatioNeg_nonneg {s : Finset ι} {f : ι → ℝ} {qNeg : ℝ} (hq : qNeg ≤ 0) :
    0 ≤ zalesakBoundRatioNeg s f qNeg := by
  rw [zalesakBoundRatioNeg_def]
  split_ifs with hp
  · exact zero_le_one
  · push Not at hp
    exact le_min zero_le_one (div_nonneg_of_nonpos hq (le_of_lt hp))

theorem zalesakBoundRatioNeg_le_one (s : Finset ι) (f : ι → ℝ) (qNeg : ℝ) :
    zalesakBoundRatioNeg s f qNeg ≤ 1 := by
  rw [zalesakBoundRatioNeg_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

theorem zalesakFactor_nonneg {s : Finset ι} {f : ι → ℝ} {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : qNeg ≤ 0) (p : ι) :
    0 ≤ zalesakFactor s f qPos qNeg p := by
  rw [zalesakFactor_def]
  split_ifs
  · exact zalesakBoundRatioPos_nonneg hqPos
  · exact zalesakBoundRatioNeg_nonneg hqNeg

theorem zalesakFactor_le_one (s : Finset ι) (f : ι → ℝ) (qPos qNeg : ℝ) (p : ι) :
    zalesakFactor s f qPos qNeg p ≤ 1 := by
  rw [zalesakFactor_def]
  split_ifs
  · exact zalesakBoundRatioPos_le_one s f qPos
  · exact zalesakBoundRatioNeg_le_one s f qNeg

/-- Flux-corrected scalar update $u^{n+1} = u^L + \gamma^{-1} \sum_{p \in s} \alpha_p f_p$. -/
@[expose] def fctUpdate (uLow γ : ℝ) (s : Finset ι) (α f : ι → ℝ) : ℝ :=
  uLow + γ⁻¹ * ∑ p ∈ s, α p * f p

@[simp]
theorem fctUpdate_def (uLow γ : ℝ) (s : Finset ι) (α f : ι → ℝ) :
    fctUpdate uLow γ s α f = uLow + γ⁻¹ * ∑ p ∈ s, α p * f p :=
  rfl

/-- Upper local bound preservation for any correction factors `α p` bounded between `0` and
the Zalesak factor associated with `qPos = γ * (uMax - uLow)`. -/
theorem fctUpdate_le_upper {uLow uMax γ : ℝ} {s : Finset ι} {f α : ι → ℝ}
    (hγ : 0 < γ) (hu : uLow ≤ uMax) (hα0 : ∀ p ∈ s, 0 ≤ α p)
    (hα : ∀ p ∈ s, 0 ≤ f p → α p ≤ zalesakBoundRatioPos s f (γ * (uMax - uLow))) :
    fctUpdate uLow γ s α f ≤ uMax := by
  have hq : 0 ≤ γ * (uMax - uLow) := mul_nonneg (le_of_lt hγ) (sub_nonneg.mpr hu)
  have hsum_le : ∑ p ∈ s, α p * f p ≤
      zalesakBoundRatioPos s f (γ * (uMax - uLow)) * zalesakPosSum s f := by
    rw [zalesakPosSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases le_total 0 (f p) with hfp | hfp
    · rw [max_eq_right hfp]
      exact mul_le_mul_of_nonneg_right (hα p hp hfp) hfp
    · rw [max_eq_left hfp, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hα0 p hp) hfp
  have hrp : zalesakBoundRatioPos s f (γ * (uMax - uLow)) * zalesakPosSum s f ≤
      γ * (uMax - uLow) := by
    rw [zalesakBoundRatioPos_def]
    split_ifs with hp
    · have hp0 : zalesakPosSum s f = 0 := le_antisymm hp (zalesakPosSum_nonneg s f)
      rw [hp0, mul_zero]
      exact hq
    · push Not at hp
      calc
        min 1 (γ * (uMax - uLow) / zalesakPosSum s f) * zalesakPosSum s f
            ≤ (γ * (uMax - uLow) / zalesakPosSum s f) * zalesakPosSum s f :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hp)
        _ = γ * (uMax - uLow) := div_mul_cancel₀ _ (ne_of_gt hp)
  have hle : ∑ p ∈ s, α p * f p ≤ γ * (uMax - uLow) := le_trans hsum_le hrp
  rw [fctUpdate_def]
  have hmul : γ⁻¹ * ∑ p ∈ s, α p * f p ≤ uMax - uLow := by
    calc
      γ⁻¹ * ∑ p ∈ s, α p * f p ≤ γ⁻¹ * (γ * (uMax - uLow)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hγ))
      _ = uMax - uLow := inv_mul_cancel_left₀ (ne_of_gt hγ) _
  linarith

/-- Lower local bound preservation for any correction factors `α p` bounded between `0` and
the Zalesak factor associated with `qNeg = γ * (uMin - uLow)`. -/
theorem lower_le_fctUpdate {uMin uLow γ : ℝ} {s : Finset ι} {f α : ι → ℝ}
    (hγ : 0 < γ) (hu : uMin ≤ uLow) (hα0 : ∀ p ∈ s, 0 ≤ α p)
    (hα : ∀ p ∈ s, f p < 0 → α p ≤ zalesakBoundRatioNeg s f (γ * (uMin - uLow))) :
    uMin ≤ fctUpdate uLow γ s α f := by
  have hq : γ * (uMin - uLow) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ) (sub_nonpos.mpr hu)
  have hge_sum : zalesakBoundRatioNeg s f (γ * (uMin - uLow)) * zalesakNegSum s f ≤
      ∑ p ∈ s, α p * f p := by
    rw [zalesakNegSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases lt_or_ge (f p) 0 with hfp | hfp
    · rw [min_eq_right (le_of_lt hfp)]
      exact mul_le_mul_of_nonpos_right (hα p hp hfp) (le_of_lt hfp)
    · rw [min_eq_left hfp, mul_zero]
      exact mul_nonneg (hα0 p hp) hfp
  have hrn : γ * (uMin - uLow) ≤
      zalesakBoundRatioNeg s f (γ * (uMin - uLow)) * zalesakNegSum s f := by
    rw [zalesakBoundRatioNeg_def]
    split_ifs with hp
    · have hp0 : zalesakNegSum s f = 0 := le_antisymm (zalesakNegSum_nonpos s f) hp
      rw [hp0, mul_zero]
      exact hq
    · push Not at hp
      calc
        γ * (uMin - uLow)
            = (γ * (uMin - uLow) / zalesakNegSum s f) * zalesakNegSum s f :=
              (div_mul_cancel₀ _ (ne_of_lt hp)).symm
        _ ≤ min 1 (γ * (uMin - uLow) / zalesakNegSum s f) * zalesakNegSum s f :=
              mul_le_mul_of_nonpos_right (min_le_right _ _) (le_of_lt hp)
  have hge : γ * (uMin - uLow) ≤ ∑ p ∈ s, α p * f p := le_trans hrn hge_sum
  rw [fctUpdate_def]
  have hmul : uMin - uLow ≤ γ⁻¹ * ∑ p ∈ s, α p * f p := by
    calc
      uMin - uLow = γ⁻¹ * (γ * (uMin - uLow)) :=
        (inv_mul_cancel_left₀ (ne_of_gt hγ) _).symm
      _ ≤ γ⁻¹ * ∑ p ∈ s, α p * f p :=
        mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (le_of_lt hγ))
  linarith

/-- Non-negativity preservation when `uMin = 0` and `0 ≤ uLow`. -/
theorem fctUpdate_nonneg {uLow γ : ℝ} {s : Finset ι} {f α : ι → ℝ}
    (hγ : 0 < γ) (hu : 0 ≤ uLow) (hα0 : ∀ p ∈ s, 0 ≤ α p)
    (hα : ∀ p ∈ s, f p < 0 → α p ≤ zalesakBoundRatioNeg s f (γ * (0 - uLow))) :
    0 ≤ fctUpdate uLow γ s α f :=
  lower_le_fctUpdate hγ hu hα0 hα

/-- Strict positivity preservation when `0 < uMin` and `uMin ≤ uLow`. -/
theorem fctUpdate_pos {uMin uLow γ : ℝ} {s : Finset ι} {f α : ι → ℝ}
    (hγ : 0 < γ) (huMin : 0 < uMin) (hu : uMin ≤ uLow) (hα0 : ∀ p ∈ s, 0 ≤ α p)
    (hα : ∀ p ∈ s, f p < 0 → α p ≤ zalesakBoundRatioNeg s f (γ * (uMin - uLow))) :
    0 < fctUpdate uLow γ s α f :=
  lt_of_lt_of_le huMin (lower_le_fctUpdate hγ hu hα0 hα)

end ZalesakLimiter

section Conservation

variable {κ ι : Type*} [DecidableEq ι]

/-- Global discrete conservation for node-based FCT updates: if every node $p$ uses a single
cell-independent correction factor $\alpha_p$ and the antidiffusive nodal fluxes satisfy
$\sum_{c \in \mathcal{E} : p \in \mathcal{P}(c)} f_{cp} = 0$, then total mass-weighted state is
conserved. -/
theorem sum_fctUpdate_eq_of_nodal_zero
    (cells : Finset κ) (nodes : κ → Finset ι) (allNodes : Finset ι)
    (hsub : ∀ c ∈ cells, ∀ p ∈ nodes c, p ∈ allNodes)
    (m uLow : κ → ℝ) (dt : ℝ) (hm : ∀ c ∈ cells, m c ≠ 0)
    (α : ι → ℝ) (f : κ → ι → ℝ)
    (hcons : ∀ p ∈ allNodes, ∑ c ∈ cells with p ∈ nodes c, f c p = 0) :
    ∑ c ∈ cells, m c * fctUpdate (uLow c) (m c / dt) (nodes c) α (f c) =
      ∑ c ∈ cells, m c * uLow c := by
  have hterm : ∀ c ∈ cells,
      m c * fctUpdate (uLow c) (m c / dt) (nodes c) α (f c) =
        m c * uLow c + dt * ∑ p ∈ nodes c, α p * f c p := by
    intro c hc
    rw [fctUpdate_def, mul_add]
    congr 1
    have hinv : (m c / dt)⁻¹ = dt / m c := inv_div (m c) dt
    rw [hinv, ← mul_assoc, mul_div_cancel₀ _ (hm c hc)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  suffices hzero : ∑ c ∈ cells, dt * ∑ p ∈ nodes c, α p * f c p = 0 by
    rw [hzero, add_zero]
  rw [← Finset.mul_sum]
  suffices hswap : ∑ c ∈ cells, ∑ p ∈ nodes c, α p * f c p = 0 by
    rw [hswap, mul_zero]
  have hrewrite :
      ∑ c ∈ cells, ∑ p ∈ nodes c, α p * f c p =
        ∑ p ∈ allNodes, α p * ∑ c ∈ cells with p ∈ nodes c, f c p := by
    simp_rw [Finset.mul_sum, Finset.sum_sigma']
    refine Finset.sum_bij
      (t := allNodes.sigma fun p ↦ cells.filter fun c ↦ p ∈ nodes c)
      (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx ⊢
      exact ⟨hsub x.1 hx.1 x.2 hx.2, Finset.mem_filter.mpr ⟨hx.1, hx.2⟩⟩
    · intro x _ y _ h
      cases x
      cases y
      cases h
      rfl
    · intro y hy
      rw [Finset.mem_sigma, Finset.mem_filter] at hy
      exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨hy.2.1, hy.2.2⟩, rfl⟩
    · intro _ _
      rfl
  rw [hrewrite]
  exact Finset.sum_eq_zero fun p hp ↦ by rw [hcons p hp, mul_zero]

end Conservation

end NumericalAnalysis.DiscontinuousGalerkin
