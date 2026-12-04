module

public import PaperLib.Analysis.InnerFunctionRegularity.DyadicBoxGrid

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fine Polar Carleson Grid, Cells, Edges, and Open-Arc Disjointness

Defines the outer annulus inner radius `annulusRadLo` and grid step sizes (`fineInnerRadStep`,
`fineInnerAngStep`, `fineOuterRadStep`, `fineOuterAngStep`), the adaptive polar cell
decomposition `GarnettFineCell`, the edge decomposition `GarnettFineEdge` into
`DiskCarlesonSubarc` segments, and the proof that open edge arcs are pairwise disjoint inside
`Metric.ball (0 : ℂ) 1`.

## Main declarations

- **Grid parameters**: `PaperLib.Analysis.InnerFunctionRegularity.annulusRadLo`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineInnerRadStep`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineInnerAngStep`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineOuterRadStep`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineOuterAngStep`
- **Fine polar cells**: `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineCell`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineCell.cellSet`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineCell.cellCenter`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineCell.exists_cell_mem_of_mem_ball`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineCell.cellSet_locallyFinite_ball`
- **Fine polar edges**: `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineEdge`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineEdge.leftCell`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineEdge.rightCell`,
  `PaperLib.Analysis.InnerFunctionRegularity.GarnettFineEdge.toSubarc`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineEdge_inUnitDisc`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineEdge_openArc_pairwise_disjoint`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineEdge_arc_subset_leftCell`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineEdge_arc_subset_rightCell`
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Function MeasureTheory Metric Real Set Filter Topology

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_two_pi (r : ℝ) : pcirc r (2 * Real.pi) = pcirc r 0 := by
  simp only [pcirc, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I from rfl,
    Complex.exp_two_pi_mul_I]

private lemma ray_inj_of_Ico {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ₁ : θ₁ ∈ Ico 0 (2 * Real.pi)) (hθ₂ : θ₂ ∈ Ico 0 (2 * Real.pi))
    (h : pcirc r₁ θ₁ = pcirc r₂ θ₂) : r₁ = r₂ ∧ θ₁ = θ₂ := by
  have hr : r₁ = r₂ := by
    have := congrArg norm h
    rwa [norm_pcirc hr₁.le, norm_pcirc hr₂.le] at this
  refine ⟨hr, ?_⟩
  subst hr
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.ne') h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk' : (((θ₁ - θ₂ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast; linear_combination hk
  have him : θ₁ - θ₂ - (k : ℝ) * (2 * Real.pi) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero)
  have hk0 : k = 0 := by
    have hlt1 : -1 < (k : ℝ) := by nlinarith [Real.two_pi_pos, hθ₁.1, hθ₂.2]
    have hlt2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos, hθ₁.2, hθ₂.1]
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
    omega
  simp [hk0] at him; linarith

private lemma arg_norm_mul_exp_Ico (z : ℂ) :
    ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), z = pcirc ‖z‖ θ := by
  refine ⟨if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi, ?_, ?_⟩
  · split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
  · split_ifs
    · exact (Complex.norm_mul_exp_arg_mul_I z).symm
    · rw [pcirc, Complex.ofReal_add, add_mul, Complex.exp_add]
      have hper : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      rw [hper, mul_one]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

private lemma exists_fin_Ico_of_mem_Ico {a b x : ℝ} {N : ℕ} (hN : 0 < N)
    (ha : a ≤ x) (hx : x < b) :
    ∃ k : Fin N,
      x ∈ Ico (a + (k.1 : ℝ) * ((b - a) / (N : ℝ)))
        (a + ((k.1 : ℝ) + 1) * ((b - a) / (N : ℝ))) := by
  have hba : 0 < b - a := sub_pos.mpr (ha.trans_lt hx)
  set Δ : ℝ := (b - a) / (N : ℝ)
  have hΔ : 0 < Δ := div_pos hba (Nat.cast_pos.mpr hN)
  set q : ℝ := (x - a) / Δ
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr ha) hΔ.le
  have hqN : q < (N : ℝ) := by
    dsimp [q, Δ]; rw [div_lt_iff₀ hΔ]
    calc x - a < b - a := by linarith
      _ = (N : ℝ) * ((b - a) / (N : ℝ)) := by field_simp [Nat.cast_ne_zero.mpr hN.ne']
  refine ⟨⟨Nat.floor q, by exact_mod_cast (Nat.floor_le hq0).trans_lt hqN⟩, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le hq0) hΔ.le
    rw [div_mul_cancel₀ _ hΔ.ne'] at hmul; linarith
  · have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) hΔ
    rw [div_mul_cancel₀ _ hΔ.ne'] at hmul; linarith

private lemma exists_fin_Icc_of_mem_Icc {a b x : ℝ} {N : ℕ} (hN : 0 < N)
    (ha : a ≤ x) (hx : x ≤ b) :
    ∃ k : Fin N,
      x ∈ Icc (a + (k.1 : ℝ) * ((b - a) / (N : ℝ)))
        (a + ((k.1 : ℝ) + 1) * ((b - a) / (N : ℝ))) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hmul := mul_le_mul_of_nonneg_right h1
        (div_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg N))
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')] at hmul; linarith
    · have h1 : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      rw [h1, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; linarith
  · obtain ⟨k, hk1, hk2⟩ := exists_fin_Ico_of_mem_Ico hN ha hlt
    exact ⟨k, hk1, hk2.le⟩

/-! ### 1. Outer Annulus Radius and Fine Grid Step Sizes -/

section GridParameters

/-- Inner radius $1 - \pi/16$ of the depth-$0$ dyadic Carleson annulus. -/
@[expose] noncomputable def annulusRadLo : ℝ := 1 - 2 * Real.pi / 32

lemma annulusRadLo_def : annulusRadLo = 1 - 2 * Real.pi / 32 := rfl

/-- Lower bound `3 / 4 < annulusRadLo`. -/
lemma three_quarters_lt_annulusRadLo : 3 / 4 < annulusRadLo := by
  rw [annulusRadLo_def]; linarith [Real.pi_lt_four]

/-- Positivity of `annulusRadLo`. -/
lemma annulusRadLo_pos : 0 < annulusRadLo := by linarith [three_quarters_lt_annulusRadLo]

/-- Strict upper bound `annulusRadLo < 1`. -/
lemma annulusRadLo_lt_one : annulusRadLo < 1 := by
  rw [annulusRadLo_def]; linarith [Real.pi_pos]

/-- For a depth-$0$ dyadic box, `b.radLo` equals `annulusRadLo`. -/
lemma garnettDyadicBox_radLo_eq_annulusRadLo {b : GarnettDyadicBox} (hb : b.depth = 0) :
    b.radLo = annulusRadLo := by
  rw [GarnettDyadicBox.radLo_def, GarnettDyadicBox.width_def, hb, pow_zero, mul_one,
    annulusRadLo_def]

/-- For every dyadic box `b`, `annulusRadLo ≤ b.radLo`. -/
lemma garnettDyadicBox_annulusRadLo_le_radLo (b : GarnettDyadicBox) :
    annulusRadLo ≤ b.radLo := by
  rw [annulusRadLo_def, GarnettDyadicBox.radLo_def, GarnettDyadicBox.width_def]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ b.depth := one_le_pow₀ one_le_two
  have hdiv : 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) ≤ 2 * Real.pi / 32 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

/-- For every dyadic box `b` of positive depth, `annulusRadLo < b.radLo`. -/
lemma garnettDyadicBox_annulusRadLo_lt_radLo {b : GarnettDyadicBox} (hb : 0 < b.depth) :
    annulusRadLo < b.radLo := by
  rw [annulusRadLo_def, GarnettDyadicBox.radLo_def, GarnettDyadicBox.width_def]
  have hp : (1 : ℝ) < (2 : ℝ) ^ b.depth := one_lt_pow₀ one_lt_two hb.ne'
  have hdiv : 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) < 2 * Real.pi / 32 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  linarith

end GridParameters

/-! ### 2. Fine Polar Cells and Local Finiteness -/

/-- Radial step size in the inner annulus $[r_{\mathrm{core}}, 1 - \pi/16]$. -/
@[expose] noncomputable def fineInnerRadStep (r_core : ℝ) (M_rad : ℕ) : ℝ :=
  (annulusRadLo - r_core) / (M_rad : ℝ)

/-- Angular step size $2\pi / (64 N_{\mathrm{sub}})$ in the inner annulus. -/
@[expose] noncomputable def fineInnerAngStep (N_sub : ℕ) : ℝ :=
  2 * Real.pi / (64 * (N_sub : ℝ))

/-- Radial step size $h_b / (2 N_{\mathrm{rad}})$ inside the top half of dyadic box `b`. -/
@[expose] noncomputable def fineOuterRadStep (b : GarnettDyadicBox) (N_rad : ℕ) : ℝ :=
  b.width / (2 * (N_rad : ℝ))

/-- Angular step size $h_b / (2 N_{\mathrm{sub}})$ inside the top half of dyadic box `b`. -/
@[expose] noncomputable def fineOuterAngStep (b : GarnettDyadicBox) (N_sub : ℕ) : ℝ :=
  b.width / (2 * (N_sub : ℝ))

lemma fineInnerRadStep_def (r_core : ℝ) (M_rad : ℕ) :
    fineInnerRadStep r_core M_rad = (annulusRadLo - r_core) / (M_rad : ℝ) := rfl

lemma fineInnerAngStep_def (N_sub : ℕ) :
    fineInnerAngStep N_sub = 2 * Real.pi / (64 * (N_sub : ℝ)) := rfl

lemma fineOuterRadStep_def (b : GarnettDyadicBox) (N_rad : ℕ) :
    fineOuterRadStep b N_rad = b.width / (2 * (N_rad : ℝ)) := rfl

lemma fineOuterAngStep_def (b : GarnettDyadicBox) (N_sub : ℕ) :
    fineOuterAngStep b N_sub = b.width / (2 * (N_sub : ℝ)) := rfl

/-- Nonnegativity of `fineInnerRadStep r_core M_rad` when `r_core < annulusRadLo`. -/
lemma fineInnerRadStep_nonneg {r_core : ℝ} (hr1 : r_core < annulusRadLo) (M_rad : ℕ) :
    0 ≤ fineInnerRadStep r_core M_rad :=
  div_nonneg (sub_nonneg.mpr hr1.le) (Nat.cast_nonneg _)

/-- Positivity of `fineInnerRadStep r_core M_rad` when `r_core < annulusRadLo` and `0 < M_rad`. -/
lemma fineInnerRadStep_pos {r_core : ℝ} (hr1 : r_core < annulusRadLo)
    {M_rad : ℕ} (hM : 0 < M_rad) : 0 < fineInnerRadStep r_core M_rad :=
  div_pos (sub_pos.mpr hr1) (Nat.cast_pos.mpr hM)

/-- Nonnegativity of `fineInnerAngStep N_sub`. -/
lemma fineInnerAngStep_nonneg (N_sub : ℕ) : 0 ≤ fineInnerAngStep N_sub := by
  rw [fineInnerAngStep_def]; positivity

/-- Positivity of `fineInnerAngStep N_sub` for `0 < N_sub`. -/
lemma fineInnerAngStep_pos {N_sub : ℕ} (hS : 0 < N_sub) : 0 < fineInnerAngStep N_sub := by
  rw [fineInnerAngStep_def]; positivity

/-- Nonnegativity of `fineOuterRadStep b N_rad`. -/
lemma fineOuterRadStep_nonneg (b : GarnettDyadicBox) (N_rad : ℕ) :
    0 ≤ fineOuterRadStep b N_rad := by
  rw [fineOuterRadStep_def]; exact div_nonneg b.width_pos.le (by positivity)

/-- Positivity of `fineOuterRadStep b N_rad` for `0 < N_rad`. -/
lemma fineOuterRadStep_pos (b : GarnettDyadicBox) {N_rad : ℕ} (hN : 0 < N_rad) :
    0 < fineOuterRadStep b N_rad := by
  rw [fineOuterRadStep_def]; exact div_pos b.width_pos (by positivity)

/-- Nonnegativity of `fineOuterAngStep b N_sub`. -/
lemma fineOuterAngStep_nonneg (b : GarnettDyadicBox) (N_sub : ℕ) :
    0 ≤ fineOuterAngStep b N_sub := by
  rw [fineOuterAngStep_def]; exact div_nonneg b.width_pos.le (by positivity)

/-- Positivity of `fineOuterAngStep b N_sub` for `0 < N_sub`. -/
lemma fineOuterAngStep_pos (b : GarnettDyadicBox) {N_sub : ℕ} (hS : 0 < N_sub) :
    0 < fineOuterAngStep b N_sub := by
  rw [fineOuterAngStep_def]; exact div_pos b.width_pos (by positivity)

/-- Upper radial bound `r_core + k * fineInnerRadStep r_core M_rad ≤ annulusRadLo`. -/
lemma fineInner_rad_hi_le {r_core : ℝ} (hr1 : r_core < annulusRadLo) {M_rad k : ℕ}
    (hk : k ≤ M_rad) (hM : 0 < M_rad) :
    r_core + (k : ℝ) * fineInnerRadStep r_core M_rad ≤ annulusRadLo := by
  have hkR : (k : ℝ) ≤ (M_rad : ℝ) := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_right hkR (fineInnerRadStep_nonneg hr1 M_rad)
  rw [fineInnerRadStep_def] at hmul ⊢
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')] at hmul
  linarith

/-- Upper radial bound `b.radLo + i * fineOuterRadStep b N_rad ≤ b.radHi`. -/
lemma fineOuter_rad_hi_le (b : GarnettDyadicBox) {N_rad i : ℕ}
    (hi : i ≤ N_rad) (hN : 0 < N_rad) :
    b.radLo + (i : ℝ) * fineOuterRadStep b N_rad ≤ b.radHi := by
  have hiR : (i : ℝ) ≤ (N_rad : ℝ) := by exact_mod_cast hi
  have hmul := mul_le_mul_of_nonneg_right hiR (fineOuterRadStep_nonneg b N_rad)
  rw [fineOuterRadStep_def] at hmul ⊢
  rw [GarnettDyadicBox.radHi_def, GarnettDyadicBox.radLo_def]
  have heq : (N_rad : ℝ) * (b.width / (2 * (N_rad : ℝ))) = b.width / 2 := by
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  linarith

/-- Cells of the fine polar partition of the unit disc: the central disc `core`, inner annulus
polar cells `inner k j`, and outer dyadic sub-cells `outer b i j`. -/
inductive GarnettFineCell (M_rad N_rad N_sub : ℕ) where
  /-- Central closed disc of radius $r_{\mathrm{core}}$. -/
  | core : GarnettFineCell M_rad N_rad N_sub
  /-- Inner annulus polar cell at radial index `k` and angular index `j`. -/
  | inner (k : Fin M_rad) (j : Fin (64 * N_sub)) : GarnettFineCell M_rad N_rad N_sub
  /-- Sub-cell inside `b.topHalf` at radial index `i` and angular index `j`. -/
  | outer (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
      GarnettFineCell M_rad N_rad N_sub
  deriving DecidableEq

namespace GarnettFineCell

instance {M_rad N_rad N_sub : ℕ} : Countable (GarnettFineCell M_rad N_rad N_sub) := by
  let f : GarnettFineCell M_rad N_rad N_sub → ℕ × Option GarnettDyadicBox × ℕ × ℕ
    | core => (0, none, 0, 0)
    | inner k j => (1, none, k.1, j.1)
    | outer b i j => (2, some b, i.1, j.1)
  refine Function.Injective.countable (f := f) fun a b hab ↦ ?_
  cases a <;> cases b <;>
    simp only [f, Prod.mk.injEq, Option.some.injEq, true_and] at hab
  all_goals try exact absurd hab.1 (by decide)
  · rfl
  · exact congrArg₂ inner (Fin.ext hab.1) (Fin.ext hab.2)
  · rcases hab with ⟨rfl, h1, h2⟩
    exact congrArg₂ (outer _) (Fin.ext h1) (Fin.ext h2)

/-- Closed subset of $\mathbb{C}$ corresponding to a `GarnettFineCell`. -/
@[expose] noncomputable def cellSet {M_rad N_rad N_sub : ℕ} (r_core : ℝ) :
    GarnettFineCell M_rad N_rad N_sub → Set ℂ
  | core => Metric.closedBall (0 : ℂ) r_core
  | inner k j =>
      garnettPolarBox
        (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
        (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)
  | outer b i j =>
      garnettPolarBox
        (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub)

/-- Representative center point of a `GarnettFineCell`. -/
@[expose] noncomputable def cellCenter {M_rad N_rad N_sub : ℕ} (r_core : ℝ) :
    GarnettFineCell M_rad N_rad N_sub → ℂ
  | core => 0
  | inner k j =>
      ((r_core + ((k.1 : ℝ) + 1 / 2) * fineInnerRadStep r_core M_rad : ℝ) : ℂ) *
        Complex.exp ((((j.1 : ℝ) + 1 / 2) * fineInnerAngStep N_sub : ℝ) * Complex.I)
  | outer b i j =>
      ((b.radLo + ((i.1 : ℝ) + 1 / 2) * fineOuterRadStep b N_rad : ℝ) : ℂ) *
        Complex.exp
          (((b.angleLeft + ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b N_sub : ℝ) : ℂ) * Complex.I)

@[simp] lemma cellSet_core {M_rad N_rad N_sub : ℕ} (r_core : ℝ) :
    (core : GarnettFineCell M_rad N_rad N_sub).cellSet r_core = Metric.closedBall (0 : ℂ) r_core :=
  rfl

@[simp] lemma cellCenter_core {M_rad N_rad N_sub : ℕ} (r_core : ℝ) :
    (core : GarnettFineCell M_rad N_rad N_sub).cellCenter r_core = 0 := rfl

/-- Compactness of `c.cellSet r_core` for every fine cell `c`. -/
lemma isCompact_cellSet {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (c : GarnettFineCell M_rad N_rad N_sub) : IsCompact (c.cellSet r_core) := by
  cases c with
  | core => exact isCompact_closedBall 0 r_core
  | inner => exact isCompact_garnettPolarBox _ _ _ _
  | outer => exact isCompact_garnettPolarBox _ _ _ _

/-- Closedness of `c.cellSet r_core` for every fine cell `c`. -/
lemma isClosed_cellSet {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (c : GarnettFineCell M_rad N_rad N_sub) : IsClosed (c.cellSet r_core) :=
  (isCompact_cellSet r_core c).isClosed

/-- Every outer fine cell lies inside `b.topHalf`. -/
lemma outer_cellSet_subset_topHalf {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (outer b i j : GarnettFineCell M_rad N_rad N_sub).cellSet r_core ⊆ b.topHalf := by
  rw [GarnettDyadicBox.topHalf_eq_garnettPolarBox, cellSet]
  rintro _ hz
  rcases mem_garnettPolarBox_iff.mp hz with ⟨r, hr, θ, hθ, rfl⟩
  have hN : 0 < N_rad := Nat.zero_lt_of_lt i.isLt
  have hS : 0 < N_sub := by have := j.isLt; omega
  have hrStep := fineOuterRadStep_nonneg b N_rad
  have hθStep := fineOuterAngStep_nonneg b N_sub
  have hr_hi : b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad ≤ b.radHi := by
    have := fineOuter_rad_hi_le b i.isLt hN; push_cast at this; exact this
  have hθ_hi : b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub ≤ b.angleRight := by
    have hj1 : (j.1 : ℝ) + 1 ≤ (2 * N_sub : ℝ) := by exact_mod_cast j.isLt
    have hmul := mul_le_mul_of_nonneg_right hj1 hθStep
    rw [fineOuterAngStep_def, GarnettDyadicBox.angleRight_eq_angleLeft_add_width]
    rw [fineOuterAngStep_def] at hmul
    have heq : (2 * (N_sub : ℝ)) * (b.width / (2 * (N_sub : ℝ))) = b.width := by
      field_simp [Nat.cast_ne_zero.mpr hS.ne']
    linarith
  exact mem_garnettPolarBox_iff.mpr
    ⟨r, ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i.1, hr.1], hr.2.trans hr_hi⟩,
      θ, ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.1, hθ.1], hθ.2.trans hθ_hi⟩, rfl⟩

/-- Every fine cell is contained in the open unit disc `Metric.ball 0 1`. -/
lemma cellSet_subset_ball {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo) (c : GarnettFineCell M_rad N_rad N_sub) :
    c.cellSet r_core ⊆ ball (0 : ℂ) 1 := by
  cases c with
  | core => exact closedBall_subset_ball (hr1.trans annulusRadLo_lt_one)
  | inner k j =>
      have hrStep := fineInnerRadStep_nonneg hr1 M_rad
      have hhi : r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad ≤ annulusRadLo := by
        have := fineInner_rad_hi_le hr1 k.isLt (Nat.zero_lt_of_lt k.isLt)
        push_cast at this; exact this
      exact garnettPolarBox_subset_ball (by nlinarith [Nat.cast_nonneg (α := ℝ) k.1])
        (hhi.trans_lt annulusRadLo_lt_one)
  | outer b i j =>
      exact (outer_cellSet_subset_topHalf r_core b i j).trans
        (b.topHalf_subset_square.trans b.square_subset_ball)

/-- Each fine cell contains its representative center point. -/
lemma cellCenter_mem_cellSet {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo) (c : GarnettFineCell M_rad N_rad N_sub) :
    c.cellCenter r_core ∈ c.cellSet r_core := by
  cases c with
  | core => simpa using hr0
  | inner k j =>
      have hrStep := fineInnerRadStep_nonneg hr1 M_rad
      have hθStep := fineInnerAngStep_nonneg N_sub
      exact mem_garnettPolarBox_iff.mpr
        ⟨_, ⟨by nlinarith, by nlinarith⟩, _, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  | outer b i j =>
      have hrStep := fineOuterRadStep_nonneg b N_rad
      have hθStep := fineOuterAngStep_nonneg b N_sub
      exact mem_garnettPolarBox_iff.mpr
        ⟨_, ⟨by nlinarith, by nlinarith⟩, _, ⟨by nlinarith, by nlinarith⟩, rfl⟩

/-- The fine cells cover the entire open unit disc `Metric.ball 0 1`. -/
lemma exists_cell_mem_of_mem_ball {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hM : 0 < M_rad) (hN : 0 < N_rad) (hS : 0 < N_sub)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core := by
  by_cases hcore : ‖z‖ ≤ r_core
  · exact ⟨.core, by simpa [mem_closedBall_zero_iff] using hcore⟩
  push Not at hcore
  by_cases hann : ‖z‖ < annulusRadLo
  · obtain ⟨θ, hθ, hzeq⟩ := arg_norm_mul_exp_Ico z
    obtain ⟨k, hk⟩ := exists_fin_Ico_of_mem_Ico hM hcore.le hann
    obtain ⟨j, hj⟩ := exists_fin_Ico_of_mem_Ico (by omega : 0 < 64 * N_sub) hθ.1 hθ.2
    have hθ_step : 2 * Real.pi / ((64 * N_sub : ℕ) : ℝ) = fineInnerAngStep N_sub := by
      rw [fineInnerAngStep_def]; push_cast; ring
    rw [sub_zero, zero_add, hθ_step] at hj
    exact ⟨.inner k j, mem_garnettPolarBox_iff.mpr
      ⟨‖z‖, ⟨hk.1, hk.2.le⟩, θ, ⟨by linarith [hj.1], by linarith [hj.2]⟩, hzeq.symm⟩⟩
  · push Not at hann
    obtain ⟨b, hbz⟩ := GarnettDyadicBox.exists_garnettDyadicBox_topHalf_of_mem_annulus hz
      (by rwa [← annulusRadLo_def])
    rw [GarnettDyadicBox.topHalf_eq_garnettPolarBox] at hbz
    rcases mem_garnettPolarBox_iff.mp hbz with ⟨r, hr, θ, hθ, hzeq⟩
    obtain ⟨i, hi⟩ := exists_fin_Icc_of_mem_Icc hN hr.1 hr.2
    obtain ⟨j, hj⟩ := exists_fin_Icc_of_mem_Icc (by omega : 0 < 2 * N_sub) hθ.1 hθ.2
    have hr_step : (b.radHi - b.radLo) / (N_rad : ℝ) = fineOuterRadStep b N_rad := by
      rw [GarnettDyadicBox.radHi_def, GarnettDyadicBox.radLo_def, fineOuterRadStep_def]; ring
    have hθ_step : (b.angleRight - b.angleLeft) / ((2 * N_sub : ℕ) : ℝ) =
        fineOuterAngStep b N_sub := by
      rw [GarnettDyadicBox.angleRight_eq_angleLeft_add_width, fineOuterAngStep_def]
      push_cast; ring
    rw [hr_step] at hi; rw [hθ_step] at hj
    exact ⟨.outer b i j, mem_garnettPolarBox_iff.mpr ⟨r, hi, θ, hj, hzeq⟩⟩

/-- Local finiteness: only finitely many fine cells meet `Metric.ball 0 R` for any `R < 1`. -/
lemma cellSet_locallyFinite_ball {M_rad N_rad N_sub : ℕ} (r_core : ℝ) {R : ℝ} (hR : R < 1) :
    {c : GarnettFineCell M_rad N_rad N_sub |
      (c.cellSet r_core ∩ ball (0 : ℂ) R).Nonempty}.Finite := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * Real.pi / (32 * (1 - R)))
  have hD_le : 2 * Real.pi / (32 * (2 : ℝ) ^ D) ≤ 1 - R := by
    have hpow : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le
    have h1 : 2 * Real.pi < (D : ℝ) * (32 * (1 - R)) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * (1 - R))).mp hD
    rw [div_le_iff₀ (by positivity)]
    exact (calc 2 * Real.pi < (D : ℝ) * (32 * (1 - R)) := h1
      _ ≤ (2 : ℝ) ^ D * (32 * (1 - R)) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (1 - R) * (32 * (2 : ℝ) ^ D) := by ring).le
  let B : Finset GarnettDyadicBox := (Finset.range D).biUnion GarnettDyadicBox.layer
  let U : Set (GarnettFineCell M_rad N_rad N_sub) :=
    {core} ∪ Set.range (fun p : Fin M_rad × Fin (64 * N_sub) ↦ inner p.1 p.2) ∪
      ⋃ b ∈ B, Set.range (fun p : Fin N_rad × Fin (2 * N_sub) ↦ outer b p.1 p.2)
  have hU_fin : U.Finite :=
    ((Set.finite_singleton _).union (Set.finite_range _)).union
      (B.finite_toSet.biUnion fun _ _ ↦ Set.finite_range _)
  refine hU_fin.subset fun c hc ↦ ?_
  cases c with
  | core => exact Or.inl (Or.inl rfl)
  | inner k j => exact Or.inl (Or.inr ⟨(k, j), rfl⟩)
  | outer b i j =>
      refine Or.inr (mem_iUnion₂.mpr ⟨b, ?_, ⟨(i, j), rfl⟩⟩)
      obtain ⟨z, hzc, hzR⟩ := hc
      have hzr : b.radLo ≤ ‖z‖ :=
        (mem_garnettCarlesonSquare_iff.mp (outer_cellSet_subset_topHalf r_core b i j hzc).1).2.1
      have hw : 1 - R < b.width := by
        rw [GarnettDyadicBox.radLo_def] at hzr
        linarith [mem_ball_zero_iff.mp hzR]
      have hd : b.depth < D := by
        by_contra! hge
        have hle : b.width ≤ 2 * Real.pi / (32 * (2 : ℝ) ^ D) := by
          rw [GarnettDyadicBox.width_def]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hge) (by norm_num))
        linarith
      exact Finset.mem_biUnion.mpr ⟨b.depth, Finset.mem_range.mpr hd,
        GarnettDyadicBox.mem_layer_iff.mpr rfl⟩

end GarnettFineCell

/-! ### 3. Fine Polar Edges and Pairwise Open-Arc Disjointness -/

/-- Edges between adjacent cells of `GarnettFineCell M_rad N_rad N_sub`. -/
inductive GarnettFineEdge (M_rad N_rad N_sub : ℕ) where
  /-- Circular arc between `core` and `inner 0 j`. -/
  | coreCirc (j : Fin (64 * N_sub)) : GarnettFineEdge M_rad N_rad N_sub
  /-- Circular arc between `inner k j` and `inner (k + 1) j`. -/
  | innerCirc (k : Fin (M_rad - 1)) (j : Fin (64 * N_sub)) : GarnettFineEdge M_rad N_rad N_sub
  /-- Circular arc at radius `annulusRadLo` between `inner (M_rad - 1) j` and depth-$0$ `outer`. -/
  | annCirc (j : Fin (64 * N_sub)) : GarnettFineEdge M_rad N_rad N_sub
  /-- Radial segment between angular neighbors in the inner annulus at angle `j * Δθ₀`. -/
  | innerRad (k : Fin M_rad) (j : Fin (64 * N_sub)) : GarnettFineEdge M_rad N_rad N_sub
  /-- Circular arc inside `b.topHalf` between `outer b i j` and `outer b (i + 1) j`. -/
  | outerCirc (b : GarnettDyadicBox) (i : Fin (N_rad - 1)) (j : Fin (2 * N_sub)) :
      GarnettFineEdge M_rad N_rad N_sub
  /-- Circular transition arc at `b.radLo` (`0 < b.depth`) between `b.parent` and `b`. -/
  | outerTransCirc (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * N_sub)) :
      GarnettFineEdge M_rad N_rad N_sub
  /-- Radial segment inside `b.topHalf` at angle `b.angleLeft + j * Δθ_b`. -/
  | outerRad (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
      GarnettFineEdge M_rad N_rad N_sub
  deriving DecidableEq

namespace GarnettFineEdge

instance {M_rad N_rad N_sub : ℕ} : Countable (GarnettFineEdge M_rad N_rad N_sub) := by
  let f : GarnettFineEdge M_rad N_rad N_sub → ℕ × Option GarnettDyadicBox × ℕ × ℕ
    | coreCirc j => (0, none, 0, j.1)
    | innerCirc k j => (1, none, k.1, j.1)
    | annCirc j => (2, none, 0, j.1)
    | innerRad k j => (3, none, k.1, j.1)
    | outerCirc b i j => (4, some b, i.1, j.1)
    | outerTransCirc b _ j => (5, some b, 0, j.1)
    | outerRad b i j => (6, some b, i.1, j.1)
  refine Function.Injective.countable (f := f) fun a b hab ↦ ?_
  cases a <;> cases b <;>
    simp only [f, Prod.mk.injEq, Option.some.injEq, true_and] at hab
  all_goals try exact absurd hab.1 (by decide)
  · exact congrArg coreCirc (Fin.ext hab)
  · exact congrArg₂ innerCirc (Fin.ext hab.1) (Fin.ext hab.2)
  · exact congrArg annCirc (Fin.ext hab)
  · exact congrArg₂ innerRad (Fin.ext hab.1) (Fin.ext hab.2)
  · rcases hab with ⟨rfl, h1, h2⟩
    exact congrArg₂ (outerCirc _) (Fin.ext h1) (Fin.ext h2)
  · rcases hab with ⟨rfl, h2⟩
    exact congrArg (outerTransCirc _ _) (Fin.ext h2)
  · rcases hab with ⟨rfl, h1, h2⟩
    exact congrArg₂ (outerRad _) (Fin.ext h1) (Fin.ext h2)

/-- Cell on the inner / clockwise side of a `GarnettFineEdge`. -/
@[expose] def leftCell {M_rad N_rad N_sub : ℕ} (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad)
    (hS : 1 ≤ N_sub) : GarnettFineEdge M_rad N_rad N_sub → GarnettFineCell M_rad N_rad N_sub
  | coreCirc _ => .core
  | innerCirc k j => .inner ⟨k.1, by omega⟩ j
  | annCirc j => .inner ⟨M_rad - 1, by omega⟩ j
  | innerRad k j =>
      .inner k ⟨if j.1 = 0 then 64 * N_sub - 1 else j.1 - 1, by
        have hj := j.isLt; split_ifs <;> omega⟩
  | outerCirc b i j => .outer b ⟨i.1, by omega⟩ j
  | outerTransCirc b hb j =>
      .outer (b.parent hb) ⟨N_rad - 1, by omega⟩
        ⟨(b.idx % 2) * N_sub + j.1 / 2, by
          have hj := j.isLt
          have hm : b.idx % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt b.idx two_pos)
          have hdiv : j.1 / 2 < N_sub := Nat.div_lt_of_lt_mul (by omega)
          nlinarith⟩
  | outerRad b i j =>
      if hj : j.1 = 0 then
        .outer
          ⟨b.depth, if b.idx = 0 then 32 * 2 ^ b.depth - 1 else b.idx - 1, by
            have := b.idx_lt
            have hpow : 0 < 32 * 2 ^ b.depth := by positivity
            split_ifs <;> omega⟩
          i ⟨2 * N_sub - 1, by omega⟩
      else
        .outer b i ⟨j.1 - 1, by have := j.isLt; omega⟩

/-- Cell on the outer / counterclockwise side of a `GarnettFineEdge`. -/
@[expose] def rightCell {M_rad N_rad N_sub : ℕ} (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad)
    (hS : 1 ≤ N_sub) : GarnettFineEdge M_rad N_rad N_sub → GarnettFineCell M_rad N_rad N_sub
  | coreCirc j => .inner ⟨0, by omega⟩ j
  | innerCirc k j => .inner ⟨k.1 + 1, by have := k.isLt; omega⟩ j
  | annCirc j =>
      .outer ⟨0, j.1 / (2 * N_sub), by
          have hj := j.isLt
          have hS' : 0 < 2 * N_sub := by omega
          simpa using (Nat.div_lt_iff_lt_mul hS').mpr (by nlinarith)⟩
        ⟨0, by omega⟩ ⟨j.1 % (2 * N_sub), Nat.mod_lt _ (by omega)⟩
  | innerRad k j => .inner k j
  | outerCirc b i j => .outer b ⟨i.1 + 1, by have := i.isLt; omega⟩ j
  | outerTransCirc b _ j => .outer b ⟨0, by omega⟩ j
  | outerRad b i j => .outer b i j

/-- Concrete `DiskCarlesonSubarc` geometry associated to a `GarnettFineEdge`. -/
@[expose] noncomputable def toSubarc {M_rad N_rad N_sub : ℕ} (r_core : ℝ) :
    GarnettFineEdge M_rad N_rad N_sub → DiskCarlesonSubarc
  | coreCirc j =>
      .circular r_core ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)
  | innerCirc k j =>
      .circular (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub) (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)
  | annCirc j =>
      .circular annulusRadLo ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)
  | innerRad k j =>
      .radial (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
        (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
  | outerCirc b i j =>
      .circular (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub)
  | outerTransCirc b _ j =>
      .circular b.radLo
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub)
  | outerRad b i j =>
      .radial (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)

end GarnettFineEdge

private lemma innerAngStep_le_pi {N_sub : ℕ} (hS : 1 ≤ N_sub) :
    fineInnerAngStep N_sub ≤ Real.pi := by
  rw [fineInnerAngStep_def]
  have h1 : (2 : ℝ) ≤ 64 * (N_sub : ℝ) := by
    have : (1 : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hS
    linarith
  calc 2 * Real.pi / (64 * (N_sub : ℝ)) ≤ 2 * Real.pi / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1
    _ = Real.pi := by ring

private lemma outerAngStep_le_pi (b : GarnettDyadicBox) {N_sub : ℕ} (hS : 1 ≤ N_sub) :
    fineOuterAngStep b N_sub ≤ Real.pi := by
  rw [fineOuterAngStep_def]
  have h1 : (1 : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hS
  calc b.width / (2 * (N_sub : ℝ)) ≤ b.width / 2 :=
        div_le_div_of_nonneg_left b.width_pos.le (by norm_num) (by linarith)
    _ ≤ (1 / 4) / 2 := div_le_div_of_nonneg_right b.width_lt_quarter.le (by norm_num)
    _ ≤ Real.pi := by linarith [Real.pi_gt_three]

/-- Every edge subarc lies well inside the open unit disc `DiskCarlesonSubarc.InUnitDisc`. -/
lemma fineEdge_inUnitDisc {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo) (e : GarnettFineEdge M_rad N_rad N_sub) :
    (e.toSubarc r_core).InUnitDisc := by
  cases e with
  | coreCirc j =>
      have hS : 1 ≤ N_sub := by have := j.isLt; omega
      have hθ : 0 < fineInnerAngStep N_sub := by rw [fineInnerAngStep_def]; positivity
      exact ⟨hr0, hr1.trans annulusRadLo_lt_one, by linarith, by linarith [innerAngStep_le_pi hS]⟩
  | innerCirc k j =>
      have hM : 0 < M_rad := by have := k.isLt; omega
      have hS : 1 ≤ N_sub := by have := j.isLt; omega
      have hrStep := fineInnerRadStep_pos hr1 hM
      have hk1 : k.1 + 1 ≤ M_rad := by have := k.isLt; omega
      have hr_hi : r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad ≤ annulusRadLo := by
        have := fineInner_rad_hi_le hr1 hk1 hM; push_cast at this; exact this
      have hθ : 0 < fineInnerAngStep N_sub := by rw [fineInnerAngStep_def]; positivity
      exact ⟨by nlinarith, hr_hi.trans_lt annulusRadLo_lt_one, by linarith,
        by linarith [innerAngStep_le_pi hS]⟩
  | annCirc j =>
      have hS : 1 ≤ N_sub := by have := j.isLt; omega
      have hθ : 0 < fineInnerAngStep N_sub := by rw [fineInnerAngStep_def]; positivity
      exact ⟨annulusRadLo_pos, annulusRadLo_lt_one, by linarith,
        by linarith [innerAngStep_le_pi hS]⟩
  | innerRad k j =>
      have hM : 0 < M_rad := Nat.zero_lt_of_lt k.isLt
      have hrStep := fineInnerRadStep_pos hr1 hM
      have hr_hi : r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad ≤ annulusRadLo := by
        have := fineInner_rad_hi_le hr1 k.isLt hM; push_cast at this; exact this
      exact ⟨by nlinarith, by linarith, hr_hi.trans_lt annulusRadLo_lt_one⟩
  | outerCirc b i j =>
      have hN : 0 < N_rad := by have := i.isLt; omega
      have hS : 1 ≤ N_sub := by have := j.isLt; omega
      have hi1 : i.1 + 1 ≤ N_rad := by have := i.isLt; omega
      have hr_hi : b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad ≤ b.radHi := by
        have := fineOuter_rad_hi_le b hi1 hN; push_cast at this; exact this
      have hθ : 0 < fineOuterAngStep b N_sub := by
        rw [fineOuterAngStep_def]; exact div_pos b.width_pos (by positivity)
      exact ⟨by nlinarith [b.radLo_pos, fineOuterRadStep_nonneg b N_rad],
        hr_hi.trans_lt b.radHi_lt_one, by linarith, by linarith [outerAngStep_le_pi b hS]⟩
  | outerTransCirc b _ j =>
      have hS : 1 ≤ N_sub := by have := j.isLt; omega
      have hθ : 0 < fineOuterAngStep b N_sub := by
        rw [fineOuterAngStep_def]; exact div_pos b.width_pos (by positivity)
      exact ⟨b.radLo_pos, b.radLo_lt_radHi.trans b.radHi_lt_one, by linarith,
        by linarith [outerAngStep_le_pi b hS]⟩
  | outerRad b i j =>
      have hN : 0 < N_rad := Nat.zero_lt_of_lt i.isLt
      have hrStep : 0 < fineOuterRadStep b N_rad := by
        rw [fineOuterRadStep_def]; exact div_pos b.width_pos (by positivity)
      have hr_hi : b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad ≤ b.radHi := by
        have := fineOuter_rad_hi_le b i.isLt hN; push_cast at this; exact this
      exact ⟨by nlinarith [b.radLo_pos], by linarith, hr_hi.trans_lt b.radHi_lt_one⟩

private lemma parent_width_eq (b : GarnettDyadicBox) (hb : 0 < b.depth) :
    (b.parent hb).width = 2 * b.width := by
  have h := GarnettDyadicBox.width_eq_pow_mul (b.parent hb) b (Nat.sub_le _ _)
  have hd : b.depth - (b.parent hb).depth = 1 := by
    change b.depth - (b.depth - 1) = 1; omega
  rwa [hd, pow_one] at h

private lemma parent_radHi_eq (b : GarnettDyadicBox) (hb : 0 < b.depth) :
    (b.parent hb).radHi = b.radLo := by
  rw [GarnettDyadicBox.radHi_def, GarnettDyadicBox.radLo_def, parent_width_eq b hb]; ring

private lemma parent_angleLeft_eq (b : GarnettDyadicBox) (hb : 0 < b.depth) :
    b.angleLeft = (b.parent hb).angleLeft + ((b.idx % 2 : ℕ) : ℝ) * b.width := by
  rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.angleLeft_def, parent_width_eq b hb]
  have hidx : (b.idx : ℝ) = 2 * ((b.parent hb).idx : ℝ) + ((b.idx % 2 : ℕ) : ℝ) := by
    change (b.idx : ℝ) = 2 * ((b.idx / 2 : ℕ) : ℝ) + ((b.idx % 2 : ℕ) : ℝ)
    exact_mod_cast (Nat.div_add_mod b.idx 2).symm
  rw [hidx]; ring

/-- Every edge arc lies in the closed cell set of its `leftCell`. -/
lemma fineEdge_arc_subset_leftCell {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo)
    (e : GarnettFineEdge M_rad N_rad N_sub) :
    (e.toSubarc r_core).arc ⊆ (e.leftCell hM hN hS).cellSet r_core := by
  cases e with
  | coreCirc j =>
      rintro _ ⟨θ, _, rfl⟩
      rw [GarnettFineEdge.leftCell, GarnettFineCell.cellSet_core, mem_closedBall_zero_iff,
        norm_pcirc hr0]
  | innerCirc k j =>
      rintro _ ⟨θ, hθ, rfl⟩
      exact mem_garnettPolarBox_iff.mpr
        ⟨_, ⟨by linarith [fineInnerRadStep_nonneg hr1 M_rad], le_rfl⟩, θ, hθ, rfl⟩
  | annCirc j =>
      rintro _ ⟨θ, hθ, rfl⟩
      have hM0 : 0 < M_rad := by omega
      have h1 : (((M_rad - 1 : ℕ) : ℝ) + 1) = (M_rad : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hM0
      have heq : r_core + (((M_rad - 1 : ℕ) : ℝ) + 1) * fineInnerRadStep r_core M_rad =
          annulusRadLo := by
        rw [h1, fineInnerRadStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM0.ne')]; ring
      exact mem_garnettPolarBox_iff.mpr
        ⟨annulusRadLo, ⟨by linarith [fineInnerRadStep_nonneg hr1 M_rad], heq.ge⟩, θ, hθ, rfl⟩
  | innerRad k j =>
      rintro _ ⟨r, hr, rfl⟩
      dsimp only [GarnettFineEdge.leftCell, GarnettFineCell.cellSet]
      rw [mem_garnettPolarBox_iff]
      have hθstep := fineInnerAngStep_nonneg N_sub
      by_cases hj0 : j.1 = 0
      · have heq2π : ((64 * N_sub - 1 : ℕ) : ℝ) + 1 = (64 * N_sub : ℕ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 64 * N_sub)
        have h2π : (((64 * N_sub - 1 : ℕ) : ℝ) + 1) * fineInnerAngStep N_sub = 2 * Real.pi := by
          rw [heq2π, fineInnerAngStep_def]; push_cast
          field_simp [show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]
        refine ⟨r, hr, 2 * Real.pi, ⟨by rw [← h2π]; simp [hj0]; linarith,
          by rw [← h2π]; simp [hj0]⟩, ?_⟩
        simp only [hj0, Nat.cast_zero, zero_mul]
        exact pcirc_two_pi r
      · have hj1 : ((j.1 - 1 : ℕ) : ℝ) + 1 = (j.1 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        refine ⟨r, hr, (j.1 : ℝ) * fineInnerAngStep N_sub, ⟨?_, ?_⟩, rfl⟩
        · simp only [hj0, ↓reduceIte]; rw [← hj1]; nlinarith
        · simp only [hj0, ↓reduceIte, hj1]; exact le_rfl
  | outerCirc b i j =>
      rintro _ ⟨θ, hθ, rfl⟩
      exact mem_garnettPolarBox_iff.mpr
        ⟨_, ⟨by linarith [fineOuterRadStep_nonneg b N_rad], le_rfl⟩, θ, hθ, rfl⟩
  | outerTransCirc b hb j =>
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only [GarnettFineEdge.leftCell, GarnettFineCell.cellSet]
      rw [mem_garnettPolarBox_iff]
      have hrN : (((N_rad - 1 : ℕ) : ℝ) + 1) = (N_rad : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N_rad)
      have hr_top : (b.parent hb).radLo + (((N_rad - 1 : ℕ) : ℝ) + 1) *
          fineOuterRadStep (b.parent hb) N_rad = b.radLo := by
        rw [hrN, fineOuterRadStep_def, ← parent_radHi_eq b hb,
          GarnettDyadicBox.radHi_def, GarnettDyadicBox.radLo_def]
        field_simp [show (N_rad : ℝ) ≠ 0 by exact_mod_cast (by omega : N_rad ≠ 0)]; ring
      have hθ_step : fineOuterAngStep (b.parent hb) N_sub = 2 * fineOuterAngStep b N_sub := by
        rw [fineOuterAngStep_def, fineOuterAngStep_def, parent_width_eq b hb]; ring
      have hbw : b.width = 2 * (N_sub : ℝ) * fineOuterAngStep b N_sub := by
        rw [fineOuterAngStep_def]
        field_simp [show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]
      have hθb := fineOuterAngStep_nonneg b N_sub
      have hdivL : (2 * ((j.1 / 2 : ℕ) : ℝ)) ≤ (j.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_le j.1 2
      have hdivR : (j.1 : ℝ) + 1 ≤ 2 * ((j.1 / 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : j.1 + 1 ≤ 2 * (j.1 / 2) + 2)
      have hθL : (b.parent hb).angleLeft +
          (((b.idx % 2) * N_sub + j.1 / 2 : ℕ) : ℝ) * fineOuterAngStep (b.parent hb) N_sub ≤
          b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub := by
        rw [parent_angleLeft_eq b hb, hθ_step]; push_cast; rw [hbw]; nlinarith
      have hθR : b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub ≤
          (b.parent hb).angleLeft +
          ((((b.idx % 2) * N_sub + j.1 / 2 : ℕ) : ℝ) + 1) *
          fineOuterAngStep (b.parent hb) N_sub := by
        rw [parent_angleLeft_eq b hb, hθ_step]; push_cast; rw [hbw]; nlinarith
      exact ⟨b.radLo, ⟨by linarith [fineOuterRadStep_nonneg (b.parent hb) N_rad], hr_top.ge⟩,
        θ, ⟨hθL.trans hθ.1, hθ.2.trans hθR⟩, rfl⟩
  | outerRad b i j =>
      rintro _ ⟨r, hr, rfl⟩
      dsimp only [GarnettFineEdge.leftCell]
      have hθstep := fineOuterAngStep_nonneg b N_sub
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte, GarnettFineCell.cellSet]; rw [mem_garnettPolarBox_iff]
        have hpow : 0 < 32 * 2 ^ b.depth := by positivity
        let bprev : GarnettDyadicBox :=
          ⟨b.depth, if b.idx = 0 then 32 * 2 ^ b.depth - 1 else b.idx - 1, by
            have := b.idx_lt; split_ifs <;> omega⟩
        have hb_w : bprev.width = b.width := rfl
        have hb_r : bprev.radLo = b.radLo := by simp [GarnettDyadicBox.radLo_def, hb_w]
        have hb_rs : fineOuterRadStep bprev N_rad = fineOuterRadStep b N_rad := by
          simp [fineOuterRadStep_def, hb_w]
        have hb_as : fineOuterAngStep bprev N_sub = fineOuterAngStep b N_sub := by
          simp [fineOuterAngStep_def, hb_w]
        have h2S : (((2 * N_sub - 1 : ℕ) : ℝ) + 1) * fineOuterAngStep b N_sub = b.width := by
          have heq : (((2 * N_sub - 1 : ℕ) : ℝ) + 1) = ((2 * N_sub : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2 * N_sub)
          rw [heq, fineOuterAngStep_def]; push_cast
          field_simp [show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]
        by_cases hb0 : b.idx = 0
        · have hbprev_R : bprev.angleLeft + (((2 * N_sub - 1 : ℕ) : ℝ) + 1) *
              fineOuterAngStep b N_sub = 2 * Real.pi := by
            rw [h2S, GarnettDyadicBox.angleLeft_def, hb_w]
            simp only [bprev, hb0, ↓reduceIte]
            have hidx : (((32 * 2 ^ b.depth - 1 : ℕ) : ℝ) + 1) = (32 * (2 : ℝ) ^ b.depth) := by
              exact_mod_cast Nat.sub_add_cancel hpow
            calc ((32 * 2 ^ b.depth - 1 : ℕ) : ℝ) * b.width + b.width
                = (((32 * 2 ^ b.depth - 1 : ℕ) : ℝ) + 1) * b.width := by ring
              _ = (32 * (2 : ℝ) ^ b.depth) * b.width := by rw [hidx]
              _ = 2 * Real.pi := by rw [GarnettDyadicBox.width_def]; field_simp [pow_ne_zero]
          have hbl0 : b.angleLeft = 0 := by rw [GarnettDyadicBox.angleLeft_def, hb0]; simp
          change ∃ r' ∈ Icc (bprev.radLo + (i.1 : ℝ) * fineOuterRadStep bprev N_rad)
                (bprev.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep bprev N_rad),
              ∃ θ' ∈ Icc (bprev.angleLeft + ((2 * N_sub - 1 : ℕ) : ℝ) *
                  fineOuterAngStep bprev N_sub)
                (bprev.angleLeft + (((2 * N_sub - 1 : ℕ) : ℝ) + 1) *
                  fineOuterAngStep bprev N_sub), pcirc r' θ' = _
          refine ⟨r, ?_, 2 * Real.pi, ?_, ?_⟩
          · rw [hb_r, hb_rs]; exact hr
          · rw [hb_as, ← hbprev_R]; exact ⟨by linarith, le_rfl⟩
          · rw [hbl0]; simp only [Nat.cast_zero, zero_mul, add_zero]
            exact pcirc_two_pi r
        · have hbprev_R : bprev.angleLeft + (((2 * N_sub - 1 : ℕ) : ℝ) + 1) *
              fineOuterAngStep b N_sub = b.angleLeft := by
            rw [h2S, GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.angleLeft_def, hb_w]
            simp only [bprev, hb0, ↓reduceIte]
            have hidx : (((b.idx - 1 : ℕ) : ℝ) + 1) = (b.idx : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
            calc ((b.idx - 1 : ℕ) : ℝ) * b.width + b.width
                = (((b.idx - 1 : ℕ) : ℝ) + 1) * b.width := by ring
              _ = (b.idx : ℝ) * b.width := by rw [hidx]
          change ∃ r' ∈ Icc (bprev.radLo + (i.1 : ℝ) * fineOuterRadStep bprev N_rad)
                (bprev.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep bprev N_rad),
              ∃ θ' ∈ Icc (bprev.angleLeft + ((2 * N_sub - 1 : ℕ) : ℝ) *
                  fineOuterAngStep bprev N_sub)
                (bprev.angleLeft + (((2 * N_sub - 1 : ℕ) : ℝ) + 1) *
                  fineOuterAngStep bprev N_sub), pcirc r' θ' = _
          refine ⟨r, ?_, b.angleLeft, ?_, ?_⟩
          · rw [hb_r, hb_rs]; exact hr
          · rw [hb_as, ← hbprev_R]; exact ⟨by linarith, le_rfl⟩
          · simp
      · simp only [hj0, ↓reduceDIte, GarnettFineCell.cellSet]; rw [mem_garnettPolarBox_iff]
        have hj1 : ((j.1 - 1 : ℕ) : ℝ) + 1 = (j.1 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        refine ⟨r, hr, b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub,
          ⟨?_, by rw [hj1]⟩, rfl⟩
        rw [← hj1]; nlinarith

/-- Every edge arc lies in the closed cell set of its `rightCell`. -/
lemma fineEdge_arc_subset_rightCell {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (_hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo)
    (e : GarnettFineEdge M_rad N_rad N_sub) :
    (e.toSubarc r_core).arc ⊆ (e.rightCell hM hN hS).cellSet r_core := by
  cases e with
  | coreCirc j =>
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only [GarnettFineEdge.rightCell, GarnettFineCell.cellSet]
      exact mem_garnettPolarBox_iff.mpr
        ⟨r_core, ⟨by simp, by simp [fineInnerRadStep_nonneg hr1 M_rad]⟩, θ, hθ, rfl⟩
  | innerCirc k j =>
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only [GarnettFineEdge.rightCell, GarnettFineCell.cellSet]
      exact mem_garnettPolarBox_iff.mpr
        ⟨r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad,
          ⟨by simp, by
            simp only [Nat.cast_add, Nat.cast_one]
            linarith [fineInnerRadStep_nonneg hr1 M_rad]⟩,
          θ, hθ, rfl⟩
  | annCirc j =>
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only [GarnettFineEdge.rightCell, GarnettFineCell.cellSet]
      rw [mem_garnettPolarBox_iff]
      let m := j.1 / (2 * N_sub)
      let j' := j.1 % (2 * N_sub)
      let bm : GarnettDyadicBox := ⟨0, m, by
        have hj := j.isLt; have hS' : 0 < 2 * N_sub := by omega
        simpa [m] using (Nat.div_lt_iff_lt_mul hS').mpr (by nlinarith)⟩
      have hbm_rad : bm.radLo = annulusRadLo := garnettDyadicBox_radLo_eq_annulusRadLo rfl
      have hbm_ang : fineOuterAngStep bm N_sub = fineInnerAngStep N_sub := by
        rw [fineOuterAngStep_def, fineInnerAngStep_def, GarnettDyadicBox.width_def]
        simp only [bm, pow_zero, mul_one]; ring
      have hbm_left : bm.angleLeft + (j' : ℝ) * fineOuterAngStep bm N_sub =
          (j.1 : ℝ) * fineInnerAngStep N_sub := by
        rw [hbm_ang, GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def]
        simp only [bm, pow_zero, mul_one, fineInnerAngStep_def]
        have hdm : (m : ℝ) * (2 * (N_sub : ℝ)) + (j' : ℝ) = (j.1 : ℝ) := by
          exact_mod_cast Nat.div_add_mod' j.1 (2 * N_sub)
        calc (m : ℝ) * (2 * Real.pi / 32) + (j' : ℝ) * (2 * Real.pi / (64 * (N_sub : ℝ)))
            = ((m : ℝ) * (2 * (N_sub : ℝ)) + (j' : ℝ)) *
                (2 * Real.pi / (64 * (N_sub : ℝ))) := by
              field_simp [show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]; ring
          _ = (j.1 : ℝ) * (2 * Real.pi / (64 * (N_sub : ℝ))) := by rw [hdm]
      change ∃ r ∈ Icc (bm.radLo + (0 : ℕ) * fineOuterRadStep bm N_rad)
            (bm.radLo + ((0 : ℕ) + 1 : ℝ) * fineOuterRadStep bm N_rad),
          ∃ θ' ∈ Icc (bm.angleLeft + (j' : ℝ) * fineOuterAngStep bm N_sub)
            (bm.angleLeft + ((j' : ℝ) + 1) * fineOuterAngStep bm N_sub), pcirc r θ' = pcirc _ _
      refine ⟨annulusRadLo, ⟨by simp [hbm_rad],
        by simp [hbm_rad, fineOuterRadStep_nonneg bm N_rad]⟩, θ, ⟨?_, ?_⟩, rfl⟩
      · rw [hbm_left]; exact hθ.1
      · rw [add_mul, one_mul, ← add_assoc, hbm_left, hbm_ang]; linarith [hθ.2]
  | innerRad k j =>
      rintro _ ⟨r, hr, rfl⟩
      exact mem_garnettPolarBox_iff.mpr
        ⟨r, hr, _, ⟨le_rfl, by linarith [fineInnerAngStep_nonneg N_sub]⟩, rfl⟩
  | outerCirc b i j =>
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only [GarnettFineEdge.rightCell, GarnettFineCell.cellSet]
      exact mem_garnettPolarBox_iff.mpr
        ⟨b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad,
          ⟨by simp, by
            simp only [Nat.cast_add, Nat.cast_one]
            linarith [fineOuterRadStep_nonneg b N_rad]⟩,
          θ, hθ, rfl⟩
  | outerTransCirc b _ j =>
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only [GarnettFineEdge.rightCell, GarnettFineCell.cellSet]
      exact mem_garnettPolarBox_iff.mpr
        ⟨b.radLo, ⟨by simp, by simp [fineOuterRadStep_nonneg b N_rad]⟩, θ, hθ, rfl⟩
  | outerRad b i j =>
      rintro _ ⟨r, hr, rfl⟩
      exact mem_garnettPolarBox_iff.mpr
        ⟨r, hr, _, ⟨le_rfl, by linarith [fineOuterAngStep_nonneg b N_sub]⟩, rfl⟩

/-! #### Pairwise Disjointness of Open Arcs -/

private noncomputable def dyadRad (d : ℕ) : ℝ := 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ d)

private lemma dyadRad_zero : dyadRad 0 = annulusRadLo := by
  rw [dyadRad, pow_zero, mul_one, annulusRadLo_def]

private lemma dyadRad_strictMono : StrictMono dyadRad := by
  refine strictMono_nat_of_lt_succ fun d ↦ ?_
  rw [dyadRad, dyadRad]
  have hlt : 2 * Real.pi / (32 * (2 : ℝ) ^ (d + 1)) < 2 * Real.pi / (32 * (2 : ℝ) ^ d) := by
    rw [pow_succ]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (by nlinarith [pow_pos (zero_lt_two (α := ℝ)) d])
  linarith

private lemma radLo_eq_dyadRad (b : GarnettDyadicBox) : b.radLo = dyadRad b.depth := by
  rw [GarnettDyadicBox.radLo_def, GarnettDyadicBox.width_def, dyadRad]

private inductive FineRadSlot
  | core
  | innerRad (k : ℕ)
  | innerCirc (k : ℕ)
  | ann
  | outerTrans (d : ℕ)
  | outerRad (d i : ℕ)
  | outerCirc (d i : ℕ)
  deriving DecidableEq

private def FineRadSlot.layer : FineRadSlot → ℕ
  | .core => 0
  | .innerRad _ | .innerCirc _ => 1
  | .ann => 2
  | .outerTrans d => 2 * d + 2
  | .outerRad d _ | .outerCirc d _ => 2 * d + 3

private def inLayerRad (r_core : ℝ) : ℕ → ℝ → Prop
  | 0, r => r = r_core
  | 1, r => r_core < r ∧ r < annulusRadLo
  | n + 2, r =>
      if n % 2 = 0 then r = dyadRad (n / 2)
      else dyadRad (n / 2) < r ∧ r < dyadRad (n / 2 + 1)

private lemma inLayerRad_lt_of_lt {r_core : ℝ} (hr1 : r_core < annulusRadLo)
    {l₁ l₂ : ℕ} (hl : l₁ < l₂) {r₁ r₂ : ℝ} (h1 : inLayerRad r_core l₁ r₁)
    (h2 : inLayerRad r_core l₂ r₂) : r₁ < r₂ := by
  have dyad_le : ∀ {d₁ d₂}, d₁ ≤ d₂ → dyadRad d₁ ≤ dyadRad d₂ :=
    fun h ↦ dyadRad_strictMono.monotone h
  have hr1_dyad : r_core < dyadRad 0 := by rwa [dyadRad_zero]
  have lower_ge_dyad : ∀ (n : ℕ) (r : ℝ), inLayerRad r_core (n + 2) r →
      dyadRad (n / 2) ≤ r := fun n r hn ↦ by
    dsimp only [inLayerRad] at hn
    split_ifs at hn
    · exact hn.ge
    · exact hn.1.le
  have upper_le_dyad : ∀ (n : ℕ) (r : ℝ), inLayerRad r_core (n + 2) r →
      r ≤ dyadRad (n / 2 + n % 2) := fun n r hn ↦ by
    dsimp only [inLayerRad] at hn
    split_ifs at hn with hmod
    · simp [hmod, hn]
    · have hmod1 : n % 2 = 1 := by omega
      rw [hmod1]; exact hn.2.le
  rcases l₁ with _ | _ | n₁
  · rcases l₂ with _ | _ | n₂
    · omega
    · rw [h1]; exact h2.1
    · rw [h1]; exact hr1_dyad.trans_le ((dyad_le (Nat.zero_le _)).trans (lower_ge_dyad n₂ r₂ h2))
  · rcases l₂ with _ | _ | n₂
    · omega
    · omega
    · exact h1.2.trans_le (by
        rw [← dyadRad_zero]; exact (dyad_le (Nat.zero_le _)).trans (lower_ge_dyad n₂ r₂ h2))
  · rcases l₂ with _ | _ | n₂
    · omega
    · omega
    · have hn : n₁ < n₂ := by omega
      have hlo := lower_ge_dyad n₂ r₂ h2
      have hhi := upper_le_dyad n₁ r₁ h1
      by_cases hm1 : n₁ % 2 = 0
      · have hle : n₁ / 2 ≤ n₂ / 2 := by omega
        by_cases hm2 : n₂ % 2 = 0
        · have hlt : n₁ / 2 < n₂ / 2 := by omega
          dsimp only [inLayerRad] at h1 h2
          rw [ite_eq_left hm1] at h1; rw [ite_eq_left hm2] at h2
          rw [h1, h2]; exact dyadRad_strictMono hlt
        · dsimp only [inLayerRad] at h1 h2
          rw [ite_eq_left hm1] at h1; rw [ite_eq_right hm2] at h2
          exact (h1 ▸ dyad_le hle).trans_lt h2.1
      · have hmod1 : n₁ % 2 = 1 := by omega
        have hle : n₁ / 2 + 1 ≤ n₂ / 2 := by omega
        dsimp only [inLayerRad] at h1
        rw [ite_eq_right hm1] at h1
        exact h1.2.trans_le ((dyad_le hle).trans hlo)

private def edgeRadSlot {M_rad N_rad N_sub : ℕ} :
    GarnettFineEdge M_rad N_rad N_sub → FineRadSlot
  | .coreCirc _ => .core
  | .innerRad k _ => .innerRad k.1
  | .innerCirc k _ => .innerCirc k.1
  | .annCirc _ => .ann
  | .outerTransCirc b _ _ => .outerTrans b.depth
  | .outerRad b i _ => .outerRad b.depth i.1
  | .outerCirc b i _ => .outerCirc b.depth i.1

private def inSlotRad {M_rad N_rad : ℕ} (r_core r : ℝ) : FineRadSlot → Prop
  | .core => r = r_core
  | .innerRad k => k < M_rad ∧ r ∈ Ioo (r_core + (k : ℝ) * fineInnerRadStep r_core M_rad)
      (r_core + ((k : ℝ) + 1) * fineInnerRadStep r_core M_rad)
  | .innerCirc k => k + 1 < M_rad ∧ r = r_core + ((k : ℝ) + 1) * fineInnerRadStep r_core M_rad
  | .ann => r = annulusRadLo
  | .outerTrans d => 0 < d ∧ r = dyadRad d
  | .outerRad d i => i < N_rad ∧
      let Δ := (2 * Real.pi / (32 * (2 : ℝ) ^ d)) / (2 * (N_rad : ℝ))
      r ∈ Ioo (dyadRad d + (i : ℝ) * Δ) (dyadRad d + ((i : ℝ) + 1) * Δ)
  | .outerCirc d i => i + 1 < N_rad ∧
      let Δ := (2 * Real.pi / (32 * (2 : ℝ) ^ d)) / (2 * (N_rad : ℝ))
      r = dyadRad d + ((i : ℝ) + 1) * Δ

private lemma norm_mem_inSlotRad {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo)
    {e : GarnettFineEdge M_rad N_rad N_sub} {z : ℂ} (hz : z ∈ (e.toSubarc r_core).openArc) :
    inSlotRad (M_rad := M_rad) (N_rad := N_rad) r_core ‖z‖ (edgeRadSlot e) := by
  cases e with
  | coreCirc j => rcases hz with ⟨θ, _, rfl⟩; exact norm_pcirc hr0.le θ
  | innerRad k j =>
      rcases hz with ⟨r, hr, rfl⟩
      have := fineInnerRadStep_nonneg hr1 M_rad
      exact ⟨k.isLt, by rw [norm_pcirc (by nlinarith [hr.1])]; exact hr⟩
  | innerCirc k j =>
      rcases hz with ⟨θ, _, rfl⟩
      have := fineInnerRadStep_nonneg hr1 M_rad
      exact ⟨by have := k.isLt; omega, norm_pcirc (by nlinarith) θ⟩
  | annCirc j => rcases hz with ⟨θ, _, rfl⟩; exact norm_pcirc annulusRadLo_pos.le θ
  | outerTransCirc b hb j =>
      rcases hz with ⟨θ, _, rfl⟩
      exact ⟨hb, by rw [norm_pcirc b.radLo_pos.le, radLo_eq_dyadRad]⟩
  | outerRad b i j =>
      rcases hz with ⟨r, hr, rfl⟩
      have := fineOuterRadStep_nonneg b N_rad
      refine ⟨i.isLt, ?_⟩
      rw [norm_pcirc (by nlinarith [b.radLo_pos, hr.1])]
      simpa [radLo_eq_dyadRad, fineOuterRadStep_def, GarnettDyadicBox.width_def] using hr
  | outerCirc b i j =>
      rcases hz with ⟨θ, _, rfl⟩
      have := fineOuterRadStep_nonneg b N_rad
      refine ⟨by have := i.isLt; omega, ?_⟩
      rw [norm_pcirc (by nlinarith [b.radLo_pos]), radLo_eq_dyadRad,
        fineOuterRadStep_def, GarnettDyadicBox.width_def]

private lemma inSlotRad_inLayerRad {M_rad N_rad : ℕ} {r_core r : ℝ} (hr1 : r_core < annulusRadLo)
    {s : FineRadSlot} (hs : inSlotRad (M_rad := M_rad) (N_rad := N_rad) r_core r s) :
    inLayerRad r_core s.layer r := by
  cases s with
  | core => exact hs
  | innerRad k =>
      have hM : 0 < M_rad := Nat.zero_lt_of_lt hs.1
      have hstep := fineInnerRadStep_pos hr1 hM
      have hhi := fineInner_rad_hi_le hr1 hs.1 hM
      exact ⟨by nlinarith [hs.2.1], by push_cast at hhi; linarith [hs.2.2]⟩
  | innerCirc k =>
      have hM : 0 < M_rad := Nat.zero_lt_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hs.1)
      have hstep := fineInnerRadStep_pos hr1 hM
      have hhi : r_core + ((k : ℝ) + 1) * fineInnerRadStep r_core M_rad < annulusRadLo := by
        have hk : (k : ℝ) + 1 < (M_rad : ℝ) := by exact_mod_cast hs.1
        have hmul := mul_lt_mul_of_pos_right hk hstep
        rw [fineInnerRadStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')] at hmul
        rw [fineInnerRadStep_def]; linarith
      exact ⟨by rw [hs.2]; nlinarith, by linarith [hs.2]⟩
  | ann =>
      change r = dyadRad 0
      rwa [dyadRad_zero]
  | outerTrans d =>
      dsimp only [FineRadSlot.layer, inLayerRad]
      simp [Nat.mul_mod_right, hs.2]
  | outerRad d i =>
      have hN : 0 < N_rad := Nat.zero_lt_of_lt hs.1
      set Δ := (2 * Real.pi / (32 * (2 : ℝ) ^ d)) / (2 * (N_rad : ℝ))
      have hΔ : 0 < Δ := by positivity
      have hi : (i : ℝ) + 1 ≤ (N_rad : ℝ) := by exact_mod_cast hs.1
      have hmul := mul_le_mul_of_nonneg_right hi hΔ.le
      have heq : (N_rad : ℝ) * Δ = (2 * Real.pi / (32 * (2 : ℝ) ^ d)) / 2 := by
        dsimp [Δ]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
      have hpow : 2 * Real.pi / (32 * (2 ^ d * 2)) = (2 * Real.pi / (32 * 2 ^ d)) / 2 := by ring
      have hhi : dyadRad d + ((i : ℝ) + 1) * Δ ≤ dyadRad (d + 1) := by
        rw [dyadRad, dyadRad, pow_succ, hpow]; linarith
      dsimp only [FineRadSlot.layer, inLayerRad]
      have hdiv : (2 * d + 1) / 2 = d := by omega
      rw [ite_eq_right (by omega : (2 * d + 1) % 2 ≠ 0), hdiv]
      exact ⟨by nlinarith [hs.2.1], lt_of_lt_of_le hs.2.2 hhi⟩
  | outerCirc d i =>
      have hN : 0 < N_rad := Nat.zero_lt_of_lt (Nat.lt_trans (Nat.lt_succ_self i) hs.1)
      set Δ := (2 * Real.pi / (32 * (2 : ℝ) ^ d)) / (2 * (N_rad : ℝ))
      have hΔ : 0 < Δ := by positivity
      have hi : (i : ℝ) + 1 < (N_rad : ℝ) := by exact_mod_cast hs.1
      have hmul := mul_lt_mul_of_pos_right hi hΔ
      have heq : (N_rad : ℝ) * Δ = (2 * Real.pi / (32 * (2 : ℝ) ^ d)) / 2 := by
        dsimp [Δ]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
      have hpow : 2 * Real.pi / (32 * (2 ^ d * 2)) = (2 * Real.pi / (32 * 2 ^ d)) / 2 := by ring
      have hhi : dyadRad d + ((i : ℝ) + 1) * Δ < dyadRad (d + 1) := by
        rw [dyadRad, dyadRad, pow_succ, hpow]; linarith
      dsimp only [FineRadSlot.layer, inLayerRad]
      have hdiv : (2 * d + 1) / 2 = d := by omega
      rw [ite_eq_right (by omega : (2 * d + 1) % 2 ≠ 0), hdiv]
      exact ⟨by rw [hs.2]; nlinarith, by linarith [hs.2]⟩

private lemma eq_of_inSlotRad {M_rad N_rad : ℕ} {r_core r : ℝ} (hr1 : r_core < annulusRadLo)
    {s₁ s₂ : FineRadSlot}
    (h1 : inSlotRad (M_rad := M_rad) (N_rad := N_rad) r_core r s₁)
    (h2 : inSlotRad (M_rad := M_rad) (N_rad := N_rad) r_core r s₂) : s₁ = s₂ := by
  have hl : s₁.layer = s₂.layer := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl r (inLayerRad_lt_of_lt hr1 hlt
        (inSlotRad_inLayerRad hr1 h1) (inSlotRad_inLayerRad hr1 h2))
    · exact lt_irrefl r (inLayerRad_lt_of_lt hr1 hgt
        (inSlotRad_inLayerRad hr1 h2) (inSlotRad_inLayerRad hr1 h1))
  have hIoo_Ioo : ∀ {a Δ : ℝ}, 0 < Δ → ∀ {i₁ i₂ : ℕ},
      r ∈ Ioo (a + (i₁ : ℝ) * Δ) (a + ((i₁ : ℝ) + 1) * Δ) →
      r ∈ Ioo (a + (i₂ : ℝ) * Δ) (a + ((i₂ : ℝ) + 1) * Δ) → i₁ = i₂ :=
    fun {a Δ} hΔ {i₁ i₂} h₁ h₂ ↦ by
      rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · have : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
        exfalso; nlinarith [h₁.2, h₂.1]
      · exact heq
      · have : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hgt
        exfalso; nlinarith [h₁.1, h₂.2]
  have hIoo_eq : ∀ {a Δ : ℝ}, 0 < Δ → ∀ {i₁ i₂ : ℕ},
      r ∈ Ioo (a + (i₁ : ℝ) * Δ) (a + ((i₁ : ℝ) + 1) * Δ) →
      r = a + ((i₂ : ℝ) + 1) * Δ → False := fun {a Δ} hΔ {i₁ i₂} h₁ h₂ ↦ by
    rw [h₂] at h₁
    have ht1 : i₁ < i₂ + 1 := by exact_mod_cast (by nlinarith [h₁.1] : (i₁ : ℝ) < (i₂ : ℝ) + 1)
    have ht2 : i₂ + 1 < i₁ + 1 := by
      exact_mod_cast (by nlinarith [h₁.2] : (i₂ : ℝ) + 1 < (i₁ : ℝ) + 1)
    omega
  have heq_eq : ∀ {a Δ : ℝ}, 0 < Δ → ∀ {i₁ i₂ : ℕ},
      r = a + ((i₁ : ℝ) + 1) * Δ → r = a + ((i₂ : ℝ) + 1) * Δ → i₁ = i₂ :=
    fun {a Δ} hΔ {i₁ i₂} h₁ h₂ ↦ by
      have hm := mul_right_cancel₀ hΔ.ne'
        (show ((i₁ : ℝ) + 1) * Δ = ((i₂ : ℝ) + 1) * Δ by linarith)
      exact_mod_cast (by linarith : (i₁ : ℝ) = (i₂ : ℝ))
  cases s₁ <;> cases s₂ <;> simp only [FineRadSlot.layer] at hl
  all_goals try omega
  · rfl
  · exact congrArg FineRadSlot.innerRad
      (hIoo_Ioo (fineInnerRadStep_pos hr1 (Nat.zero_lt_of_lt h1.1)) h1.2 h2.2)
  · exact False.elim (hIoo_eq (fineInnerRadStep_pos hr1 (Nat.zero_lt_of_lt h1.1)) h1.2 h2.2)
  · exact False.elim (hIoo_eq (fineInnerRadStep_pos hr1 (Nat.zero_lt_of_lt h2.1)) h2.2 h1.2)
  · exact congrArg FineRadSlot.innerCirc
      (heq_eq (fineInnerRadStep_pos hr1 (Nat.zero_lt_of_lt (by have := h1.1; omega))) h1.2 h2.2)
  · rfl
  · exfalso; obtain ⟨hd2, _⟩ := h2; omega
  · exfalso; obtain ⟨hd1, _⟩ := h1; omega
  · rename_i d₁ d₂; have hd : d₁ = d₂ := by omega
    subst hd; rfl
  · rename_i d₁ _ d₂ _; obtain rfl : d₁ = d₂ := by omega
    have hN := Nat.zero_lt_of_lt h1.1
    exact congrArg (FineRadSlot.outerRad d₁) (hIoo_Ioo (by positivity) h1.2 h2.2)
  · rename_i d₁ _ d₂ _; obtain rfl : d₁ = d₂ := by omega
    have hN := Nat.zero_lt_of_lt h1.1
    exact False.elim (hIoo_eq (by positivity) h1.2 h2.2)
  · rename_i d₁ _ d₂ _; obtain rfl : d₁ = d₂ := by omega
    have hN := Nat.zero_lt_of_lt h2.1
    exact False.elim (hIoo_eq (by positivity) h2.2 h1.2)
  · rename_i d₁ _ d₂ _; obtain rfl : d₁ = d₂ := by omega
    have hN : 0 < N_rad := Nat.zero_lt_of_lt (by have := h1.1; omega)
    exact congrArg (FineRadSlot.outerCirc d₁) (heq_eq (by positivity) h1.2 h2.2)

private def edgeAngCount {M_rad N_rad N_sub : ℕ} : GarnettFineEdge M_rad N_rad N_sub → ℕ
  | .coreCirc _ | .innerCirc _ _ | .annCirc _ | .innerRad _ _ => 64 * N_sub
  | .outerCirc b _ _ | .outerTransCirc b _ _ | .outerRad b _ _ => 32 * 2 ^ b.depth * (2 * N_sub)

private def edgeAngIdx {M_rad N_rad N_sub : ℕ} : GarnettFineEdge M_rad N_rad N_sub → ℕ
  | .coreCirc j | .innerCirc _ j | .annCirc j | .innerRad _ j => j.1
  | .outerCirc b _ j | .outerTransCirc b _ j | .outerRad b _ j => b.idx * (2 * N_sub) + j.1

private def edgeIsCirc {M_rad N_rad N_sub : ℕ} : GarnettFineEdge M_rad N_rad N_sub → Bool
  | .innerRad _ _ | .outerRad _ _ _ => false
  | _ => true

private lemma ang_Ico_of_Ioo {m K : ℕ} {θ : ℝ} (hm : m < K)
    (hθ : θ ∈ Ioo ((m : ℝ) * (2 * Real.pi / K)) (((m : ℝ) + 1) * (2 * Real.pi / K))) :
    θ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have hK : 0 < K := Nat.zero_lt_of_lt hm
  have hm1 : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hm
  have hΔ : 0 < 2 * Real.pi / (K : ℝ) := by positivity
  refine ⟨le_trans (by positivity) hθ.1.le, lt_of_lt_of_le hθ.2 ?_⟩
  calc ((m : ℝ) + 1) * (2 * Real.pi / (K : ℝ)) ≤ (K : ℝ) * (2 * Real.pi / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hm1 hΔ.le
    _ = 2 * Real.pi := by field_simp [Nat.cast_ne_zero.mpr hK.ne']

private lemma ang_Ico_of_pt {m K : ℕ} (hm : m < K) :
    (m : ℝ) * (2 * Real.pi / K) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have hK : 0 < K := Nat.zero_lt_of_lt hm
  have hmR : (m : ℝ) < (K : ℝ) := by exact_mod_cast hm
  have hΔ : 0 < 2 * Real.pi / (K : ℝ) := by positivity
  refine ⟨by positivity, ?_⟩
  calc (m : ℝ) * (2 * Real.pi / (K : ℝ)) < (K : ℝ) * (2 * Real.pi / (K : ℝ)) :=
        mul_lt_mul_of_pos_right hmR hΔ
    _ = 2 * Real.pi := by field_simp [Nat.cast_ne_zero.mpr hK.ne']

private lemma edge_openArc_ang_mem {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo)
    (e : GarnettFineEdge M_rad N_rad N_sub) {z : ℂ} (hz : z ∈ (e.toSubarc r_core).openArc) :
    0 < ‖z‖ ∧
      ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), z = pcirc ‖z‖ θ ∧
        (if edgeIsCirc e then
          θ ∈ Ioo ((edgeAngIdx e : ℝ) * (2 * Real.pi / edgeAngCount e))
            (((edgeAngIdx e : ℝ) + 1) * (2 * Real.pi / edgeAngCount e))
        else θ = (edgeAngIdx e : ℝ) * (2 * Real.pi / edgeAngCount e)) := by
  have inner_ang : fineInnerAngStep N_sub = 2 * Real.pi / ((64 * N_sub : ℕ) : ℝ) := by
    rw [fineInnerAngStep_def]; push_cast; rfl
  have outer_ang : ∀ (b : GarnettDyadicBox) (j : Fin (2 * N_sub)),
      fineOuterAngStep b N_sub = 2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ) ∧
      b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub =
        ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) *
          (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ)) := fun b j ↦ by
    have h1 : fineOuterAngStep b N_sub =
        2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ) := by
      rw [fineOuterAngStep_def, GarnettDyadicBox.width_def]; push_cast; ring
    have hS : 0 < N_sub := by have := j.isLt; omega
    have h2 : b.angleLeft = ((b.idx * (2 * N_sub) : ℕ) : ℝ) *
        (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ)) := by
      rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def]; push_cast
      field_simp [pow_ne_zero, show (N_sub : ℝ) ≠ 0 by exact_mod_cast hS.ne']
    refine ⟨h1, ?_⟩; rw [h1, h2]; push_cast; ring
  cases e with
  | coreCirc j =>
      rcases hz with ⟨θ, hθ, rfl⟩; rw [inner_ang] at hθ
      exact ⟨by rwa [norm_pcirc hr0.le], θ, ang_Ico_of_Ioo j.isLt hθ,
        by rw [norm_pcirc hr0.le], hθ⟩
  | innerCirc k j =>
      rcases hz with ⟨θ, hθ, rfl⟩; rw [inner_ang] at hθ
      have := fineInnerRadStep_nonneg hr1 M_rad
      have hrp : 0 < r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad := by nlinarith
      exact ⟨by rwa [norm_pcirc hrp.le], θ, ang_Ico_of_Ioo j.isLt hθ,
        by rw [norm_pcirc hrp.le], hθ⟩
  | annCirc j =>
      rcases hz with ⟨θ, hθ, rfl⟩; rw [inner_ang] at hθ
      exact ⟨by rw [norm_pcirc annulusRadLo_pos.le]; exact annulusRadLo_pos,
        θ, ang_Ico_of_Ioo j.isLt hθ, by rw [norm_pcirc annulusRadLo_pos.le], hθ⟩
  | innerRad k j =>
      rcases hz with ⟨r, hr, rfl⟩
      have := fineInnerRadStep_nonneg hr1 M_rad
      have hrp : 0 < r := by nlinarith [hr.1]
      refine ⟨by rwa [norm_pcirc hrp.le], _, ang_Ico_of_pt j.isLt,
        by rw [norm_pcirc hrp.le, inner_ang], ?_⟩
      simp only [edgeIsCirc, Bool.false_eq_true, ↓reduceIte, edgeAngIdx, edgeAngCount]
  | outerCirc b i j =>
      rcases hz with ⟨θ, hθ, rfl⟩; obtain ⟨h1, h2⟩ := outer_ang b j
      have := fineOuterRadStep_nonneg b N_rad
      have hrp : 0 < b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad := by
        nlinarith [b.radLo_pos]
      have hm : b.idx * (2 * N_sub) + j.1 < 32 * 2 ^ b.depth * (2 * N_sub) := by
        have := b.idx_lt; have := j.isLt; nlinarith
      have hθ' : θ ∈ Ioo (((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) *
            (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ)))
          ((((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) + 1) *
            (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ))) := by
        have hstep : ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) * fineOuterAngStep b N_sub =
            b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub := by
          calc ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) * fineOuterAngStep b N_sub
              = ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) *
                  (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ)) := by rw [h1]
            _ = b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub := h2.symm
        rw [← h1, add_mul, one_mul, hstep]
        exact ⟨hθ.1, by linarith [hθ.2]⟩
      exact ⟨by rwa [norm_pcirc hrp.le], θ, ang_Ico_of_Ioo hm hθ', by rw [norm_pcirc hrp.le], hθ'⟩
  | outerTransCirc b hb j =>
      rcases hz with ⟨θ, hθ, rfl⟩; obtain ⟨h1, h2⟩ := outer_ang b j
      have hm : b.idx * (2 * N_sub) + j.1 < 32 * 2 ^ b.depth * (2 * N_sub) := by
        have := b.idx_lt; have := j.isLt; nlinarith
      have hθ' : θ ∈ Ioo (((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) *
            (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ)))
          ((((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) + 1) *
            (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ))) := by
        have hstep : ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) * fineOuterAngStep b N_sub =
            b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub := by
          calc ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) * fineOuterAngStep b N_sub
              = ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) *
                  (2 * Real.pi / ((32 * 2 ^ b.depth * (2 * N_sub) : ℕ) : ℝ)) := by rw [h1]
            _ = b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub := h2.symm
        rw [← h1, add_mul, one_mul, hstep]
        exact ⟨hθ.1, by linarith [hθ.2]⟩
      exact ⟨by rw [norm_pcirc b.radLo_pos.le]; exact b.radLo_pos,
        θ, ang_Ico_of_Ioo hm hθ', by rw [norm_pcirc b.radLo_pos.le], hθ'⟩
  | outerRad b i j =>
      rcases hz with ⟨r, hr, rfl⟩; obtain ⟨_, h2⟩ := outer_ang b j
      have := fineOuterRadStep_nonneg b N_rad
      have hrp : 0 < r := by nlinarith [b.radLo_pos, hr.1]
      have hm : b.idx * (2 * N_sub) + j.1 < 32 * 2 ^ b.depth * (2 * N_sub) := by
        have := b.idx_lt; have := j.isLt; nlinarith
      refine ⟨by rwa [norm_pcirc hrp.le], _, ang_Ico_of_pt hm,
        by rw [norm_pcirc hrp.le, h2], ?_⟩
      simp only [edgeIsCirc, Bool.false_eq_true, ↓reduceIte, edgeAngIdx, edgeAngCount]

private lemma eq_of_same_slot_and_angIdx {M_rad N_rad N_sub : ℕ}
    {e₁ e₂ : GarnettFineEdge M_rad N_rad N_sub}
    (hs : edgeRadSlot e₁ = edgeRadSlot e₂) (ha : edgeAngIdx e₁ = edgeAngIdx e₂) : e₁ = e₂ := by
  have unpack : ∀ (b₁ b₂ : GarnettDyadicBox) (j₁ j₂ : Fin (2 * N_sub)),
      b₁.depth = b₂.depth → b₁.idx * (2 * N_sub) + j₁.1 = b₂.idx * (2 * N_sub) + j₂.1 →
      b₁ = b₂ ∧ j₁ = j₂ := fun b₁ b₂ j₁ j₂ hd hm ↦ by
    have hS : 0 < 2 * N_sub := Nat.zero_lt_of_lt j₁.isLt
    have ha' := Nat.mul_add_div hS b₁.idx j₁.1
    have hb' := Nat.mul_add_div hS b₂.idx j₂.1
    rw [mul_comm (2 * N_sub)] at ha' hb'
    rw [Nat.div_eq_of_lt j₁.isLt, add_zero] at ha'
    rw [Nat.div_eq_of_lt j₂.isLt, add_zero] at hb'
    have hbidx : b₁.idx = b₂.idx := by rw [hm] at ha'; omega
    exact ⟨GarnettDyadicBox.ext hd hbidx, Fin.ext (by rw [hbidx] at hm; omega)⟩
  cases e₁ <;> cases e₂ <;> simp only [edgeRadSlot, edgeAngIdx, reduceCtorEq,
    FineRadSlot.innerCirc.injEq, FineRadSlot.innerRad.injEq, FineRadSlot.outerCirc.injEq,
    FineRadSlot.outerTrans.injEq, FineRadSlot.outerRad.injEq] at hs ha
  · exact congrArg _ (Fin.ext ha)
  · exact congrArg₂ _ (Fin.ext hs) (Fin.ext ha)
  · exact congrArg _ (Fin.ext ha)
  · exact congrArg₂ _ (Fin.ext hs) (Fin.ext ha)
  · obtain ⟨rfl, rfl⟩ := unpack _ _ _ _ hs.1 ha
    exact congrArg₂ (GarnettFineEdge.outerCirc _) (Fin.ext hs.2) rfl
  · obtain ⟨rfl, rfl⟩ := unpack _ _ _ _ hs ha; rfl
  · obtain ⟨rfl, rfl⟩ := unpack _ _ _ _ hs.1 ha
    exact congrArg₂ (GarnettFineEdge.outerRad _) (Fin.ext hs.2) rfl

private lemma edgeAngCount_eq_of_slot_eq {M_rad N_rad N_sub : ℕ}
    {e₁ e₂ : GarnettFineEdge M_rad N_rad N_sub} (hs : edgeRadSlot e₁ = edgeRadSlot e₂) :
    edgeAngCount e₁ = edgeAngCount e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [edgeRadSlot, edgeAngCount, reduceCtorEq,
    FineRadSlot.outerCirc.injEq, FineRadSlot.outerTrans.injEq, FineRadSlot.outerRad.injEq] at hs ⊢
  · rw [hs.1]
  · rw [hs]
  · rw [hs.1]

private lemma edgeIsCirc_eq_of_slot_eq {M_rad N_rad N_sub : ℕ}
    {e₁ e₂ : GarnettFineEdge M_rad N_rad N_sub} (hs : edgeRadSlot e₁ = edgeRadSlot e₂) :
    edgeIsCirc e₁ = edgeIsCirc e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [edgeRadSlot, edgeIsCirc, reduceCtorEq] at hs ⊢

/-- Distinct fine polar edges have pairwise disjoint open subarcs. -/
theorem fineEdge_openArc_pairwise_disjoint {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo) :
    Pairwise (Disjoint on fun e : GarnettFineEdge M_rad N_rad N_sub ↦
      (e.toSubarc r_core).openArc) := by
  intro e₁ e₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  have hs : edgeRadSlot e₁ = edgeRadSlot e₂ :=
    eq_of_inSlotRad hr1 (norm_mem_inSlotRad hr0 hr1 hz₁) (norm_mem_inSlotRad hr0 hr1 hz₂)
  obtain ⟨hzpos, θ₁, hθ₁, hz₁', hang₁⟩ := edge_openArc_ang_mem hr0 hr1 e₁ hz₁
  obtain ⟨_, θ₂, hθ₂, hz₂', hang₂⟩ := edge_openArc_ang_mem hr0 hr1 e₂ hz₂
  have hθ_eq : θ₁ = θ₂ := (ray_inj_of_Ico hzpos hzpos hθ₁ hθ₂ (hz₁'.symm.trans hz₂')).2
  subst hθ_eq
  have hK_eq : edgeAngCount e₁ = edgeAngCount e₂ := edgeAngCount_eq_of_slot_eq hs
  have hC_eq : edgeIsCirc e₁ = edgeIsCirc e₂ := edgeIsCirc_eq_of_slot_eq hs
  have hm_ne : edgeAngIdx e₁ ≠ edgeAngIdx e₂ := fun ha ↦ hne (eq_of_same_slot_and_angIdx hs ha)
  have hK_pos : 0 < edgeAngCount e₁ := by
    cases e₁ <;> simp only [edgeAngCount]
    · rename_i j; exact Nat.zero_lt_of_lt j.isLt
    · rename_i j; exact Nat.zero_lt_of_lt j.isLt
    · rename_i j; exact Nat.zero_lt_of_lt j.isLt
    · rename_i j; exact Nat.zero_lt_of_lt j.isLt
    all_goals
      rename_i _ _ j
      exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _))
        (Nat.zero_lt_of_lt j.isLt)
  have hΔ : 0 < 2 * Real.pi / (edgeAngCount e₁ : ℝ) := by positivity
  rw [← hK_eq, ← hC_eq] at hang₂
  cases hc : edgeIsCirc e₁
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hang₁ hang₂
    have hm_eq : (edgeAngIdx e₁ : ℝ) = (edgeAngIdx e₂ : ℝ) :=
      mul_right_cancel₀ hΔ.ne' (hang₁.symm.trans hang₂)
    exact hm_ne (by exact_mod_cast hm_eq)
  · simp only [hc, ↓reduceIte] at hang₁ hang₂
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have hle : (edgeAngIdx e₁ : ℝ) + 1 ≤ (edgeAngIdx e₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [hang₁.2, hang₂.1]
    · have hle : (edgeAngIdx e₂ : ℝ) + 1 ≤ (edgeAngIdx e₁ : ℝ) := by exact_mod_cast hgt
      nlinarith [hang₁.1, hang₂.2]

end PaperLib.Analysis.InnerFunctionRegularity
