module

public import PaperLib.Analysis.InnerFunctionRegularity.GarnettCarlesonContour
public import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.PolarBoxCauchy

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Depth-`D` Fine Polar Grid Telescoping and Cauchy Formula

Proves the finite depth-`D` boundary telescoping identity on the adaptive fine polar grid for
arbitrary grid resolution parameters `(M_rad N_rad N_sub : ℕ)` (`2 ≤ M_rad`, `2 ≤ N_rad`,
`1 ≤ N_sub`) and core radius `r₀ > 0`, and derives the resulting Cauchy integral formulas over
white cells up to depth `D` for holomorphic functions and `(f w)⁻¹` on the Garnett–Cohn fine
polar grid.

## Main definitions

- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.fineOuterRadius`: outer radius of
  depth-`D` dyadic boxes (`1 - π / (32 * 2^D)`).
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.fineCellBoundaryIntegral`: positively
  oriented boundary integral around a fine polar cell.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.fineCellInterior`: strict open interior
  of a fine polar cell.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.FineInteriorPoint`: points lying strictly
  inside a unique fine polar cell and outside all other cells.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.fineFinsetEdgesUpTo`: finite set of
  fine polar edges up to depth `D`.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.fineEdgeSign`: orientation sign (`±1`)
  on fine polar edges.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.fineOuterCircleSum`: white-cell
  boundary sum along the outer circle of radius `fineOuterRadius D`.

## Main results

- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.sum_whiteCells_telescoping`: depth-`D`
  boundary telescoping identity over white cells for arbitrary grid parameters and cell colorings.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.cauchy_whiteCells_eq`: general
  Cauchy-telescoping formula for any function `Ψ` holomorphic on white cells.
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.garnettFine_cauchy_whiteCells_eq`:
  depth-`D` Cauchy-telescoping identity for `(f ξ)⁻¹` on the level-`ε` Garnett–Cohn fine polar
  grid (`ε ∈ (0, 1)`, `ε ≤ ‖f z‖`).
- `PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.garnettFine_inner_cauchy_whiteCells_eq`:
  inner-function specialization for `Θ⁻¹`.

## References

- W. S. Cohn, *Radial imbedding theorems for invariant subspaces*, Complex Variables Theory Appl.
  17 (1991), 33–42.
- J. B. Garnett, *Bounded Analytic Functions*, Revised 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007, Chapter VIII.
-/

public section

namespace PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open PaperLib.Analysis.InnerFunctionRegularity
open scoped Interval

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma exp_two_pi_I : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I from rfl,
    Complex.exp_two_pi_mul_I]

private lemma subarcIntegral_radial_two_pi (r₁ r₂ : ℝ) (g : ℂ → ℂ) :
    subarcIntegral (.radial r₁ r₂ (2 * Real.pi)) g =
      subarcIntegral (.radial r₁ r₂ 0) g := by
  rw [subarcIntegral_radial, subarcIntegral_radial]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [exp_two_pi_I]

/-- Outer radius `1 - π / (32 * 2^D)` of the depth-`D` dyadic boxes. -/
noncomputable def fineOuterRadius (D : ℕ) : ℝ :=
  1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (D + 1))

lemma fineOuterRadius_def (D : ℕ) :
    fineOuterRadius D = 1 - Real.pi / (32 * (2 : ℝ) ^ D) := by
  rw [fineOuterRadius, pow_succ]; ring

lemma fineOuterRadius_eq_radHi {b : Complex.GarnettDyadicBox} {D : ℕ} (hb : b.depth = D) :
    b.radHi = fineOuterRadius D := by
  rw [Complex.GarnettDyadicBox.radHi_def, Complex.GarnettDyadicBox.width_def, hb,
    fineOuterRadius, pow_succ]
  ring

lemma fineOuterRadius_lt_one (D : ℕ) : fineOuterRadius D < 1 := by
  unfold fineOuterRadius
  have : 0 < 2 * Real.pi / (32 * (2 : ℝ) ^ (D + 1)) := by positivity
  linarith

lemma fineOuterRadius_gt_three_quarters (D : ℕ) : 3 / 4 < fineOuterRadius D := by
  unfold fineOuterRadius
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := one_le_pow₀ one_le_two
  have h2 : 2 * Real.pi / (32 * (2 : ℝ) ^ (D + 1)) ≤ 2 * Real.pi / 32 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith [Real.pi_lt_four]

lemma tendsto_fineOuterRadius_nhdsWithin :
    Tendsto fineOuterRadius atTop (nhdsWithin 1 (Iio 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fineOuterRadius_lt_one⟩
  have hpow : Tendsto (fun D : ℕ ↦ (2 : ℝ) ^ (D + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun D : ℕ ↦ 32 * (2 : ℝ) ^ (D + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hpow
  have hdiv : Tendsto (fun D : ℕ ↦ 2 * Real.pi / (32 * (2 : ℝ) ^ (D + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  rw [sub_zero] at hsub
  exact hsub

private abbrev mkBox (d : ℕ) (k : Fin (32 * 2 ^ d)) : Complex.GarnettDyadicBox :=
  ⟨d, k.1, k.isLt⟩

private lemma mkBox_toSubarc_outerTransCirc {M_rad N_rad N_sub : ℕ} (r₀ : ℝ) (d : ℕ)
    (k : Fin (32 * 2 ^ (d + 1))) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerTransCirc (M_rad := M_rad) (N_rad := N_rad)
      (mkBox (d + 1) k) (Nat.succ_pos d) j).toSubarc r₀ =
    .circular (mkBox (d + 1) k).radLo
      ((mkBox (d + 1) k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox (d + 1) k) N_sub)
      ((mkBox (d + 1) k).angleLeft +
        ((j.1 : ℝ) + 1) * fineOuterAngStep (mkBox (d + 1) k) N_sub) :=
  fineEdge_toSubarc_outerTransCirc r₀ (mkBox (d + 1) k) (Nat.succ_pos d) j

private lemma mkBox_rightCell_outerTransCirc {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (d : ℕ) (k : Fin (32 * 2 ^ (d + 1))) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerTransCirc (M_rad := M_rad) (N_rad := N_rad)
      (mkBox (d + 1) k) (Nat.succ_pos d) j).rightCell hM hN hS =
    .outer (mkBox (d + 1) k) ⟨0, by omega⟩ j :=
  fineEdge_rightCell_outerTransCirc hM hN hS (mkBox (d + 1) k) (Nat.succ_pos d) j

/-- Positively oriented boundary integral of `g` around a fine polar cell `c` with core radius
`r₀`. -/
@[expose] noncomputable def fineCellBoundaryIntegral {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (c : GarnettFineCell M_rad N_rad N_sub) (g : ℂ → ℂ) : ℂ :=
  match c with
  | .core =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  | .inner k j =>
      polarBoxBoundaryIntegral
        (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
        (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) g
  | .outer b i j =>
      polarBoxBoundaryIntegral
        (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) g

lemma fineCellBoundaryIntegral_core {M_rad N_rad N_sub : ℕ} (r₀ : ℝ) (g : ℂ → ℂ) :
    fineCellBoundaryIntegral r₀ (GarnettFineCell.core (M_rad := M_rad)
      (N_rad := N_rad) (N_sub := N_sub)) g =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
  rfl

lemma fineCellBoundaryIntegral_inner {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) (g : ℂ → ℂ) :
    fineCellBoundaryIntegral r₀ (GarnettFineCell.inner (N_rad := N_rad) k j) g =
      polarBoxBoundaryIntegral
        (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
        (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) g :=
  rfl

lemma fineCellBoundaryIntegral_outer {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (b : Complex.GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) (g : ℂ → ℂ) :
    fineCellBoundaryIntegral r₀ (GarnettFineCell.outer (M_rad := M_rad) b i j) g =
      polarBoxBoundaryIntegral
        (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) g :=
  rfl

/-- Strict open interior of a fine polar cell with core radius `r₀`. -/
@[expose] noncomputable def fineCellInterior {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (c : GarnettFineCell M_rad N_rad N_sub) : Set ℂ :=
  match c with
  | .core => ball (0 : ℂ) r₀
  | .inner k j =>
      openPolarBox
        (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
        (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)
  | .outer b i j =>
      openPolarBox
        (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub)

@[simp] lemma fineCellInterior_core {M_rad N_rad N_sub : ℕ} (r₀ : ℝ) :
    fineCellInterior r₀ (GarnettFineCell.core (M_rad := M_rad) (N_rad := N_rad)
      (N_sub := N_sub)) = ball (0 : ℂ) r₀ :=
  rfl

lemma fineCellInterior_inner {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    fineCellInterior r₀ (GarnettFineCell.inner (N_rad := N_rad) k j) = openPolarBox
      (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
      (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
      ((j.1 : ℝ) * fineInnerAngStep N_sub)
      (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) :=
  rfl

lemma fineCellInterior_outer {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (b : Complex.GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    fineCellInterior r₀ (GarnettFineCell.outer (M_rad := M_rad) b i j) = openPolarBox
      (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
      (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
      (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
      (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) :=
  rfl

lemma fineCellInterior_subset_cellSet {M_rad N_rad N_sub : ℕ} (r₀ : ℝ)
    (c : GarnettFineCell M_rad N_rad N_sub) :
    fineCellInterior r₀ c ⊆ c.cellSet r₀ := by
  cases c with
  | core =>
      rw [fineCellInterior_core, GarnettFineCell.cellSet_core]
      exact ball_subset_closedBall
  | inner k j =>
      rintro _ ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      rw [fineCell_cellSet_inner, Complex.mem_garnettPolarBox_iff]
      exact ⟨r, ⟨hr1.le, hr2.le⟩, θ, ⟨hθ1.le, hθ2.le⟩, rfl⟩
  | outer b i j =>
      rintro _ ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      rw [fineCell_cellSet_outer, Complex.mem_garnettPolarBox_iff]
      exact ⟨r, ⟨hr1.le, hr2.le⟩, θ, ⟨hθ1.le, hθ2.le⟩, rfl⟩

/-- A point lying strictly in the interior of a unique fine polar cell and outside all other
cells of the grid with parameters `(M_rad, N_rad, N_sub)` and core radius `r₀`. -/
@[expose] def FineInteriorPoint (M_rad N_rad N_sub : ℕ) (r₀ : ℝ) (z : ℂ) : Prop :=
  ∃ c₀ : GarnettFineCell M_rad N_rad N_sub,
    z ∈ fineCellInterior r₀ c₀ ∧ ∀ c, c ≠ c₀ → z ∉ c.cellSet r₀

/-- Orientation sign (`±1`) on fine polar edges in the telescoping identity. -/
def fineEdgeSign {M_rad N_rad N_sub : ℕ} :
    GarnettFineEdge M_rad N_rad N_sub → ℂ
  | .coreCirc _ | .innerCirc _ _ | .annCirc _ | .outerCirc _ _ _ | .outerTransCirc _ _ _ => 1
  | .innerRad _ _ | .outerRad _ _ _ => -1

@[simp] lemma norm_fineEdgeSign {M_rad N_rad N_sub : ℕ}
    (e : GarnettFineEdge M_rad N_rad N_sub) :
    ‖fineEdgeSign e‖ = 1 := by
  cases e <;> simp [fineEdgeSign]

private noncomputable abbrev edgeInt {M_rad N_rad N_sub : ℕ} (r₀ : ℝ) (g : ℂ → ℂ)
    (e : GarnettFineEdge M_rad N_rad N_sub) : ℂ :=
  subarcIntegral (e.toSubarc r₀) g

private lemma integral_sum_fin_steps {n : ℕ} {a h : ℝ} (f : ℝ → ℂ)
    (hint : ∀ k : Fin n,
      IntervalIntegrable f volume (a + (k.1 : ℝ) * h) (a + ((k.1 : ℝ) + 1) * h)) :
    ∑ k : Fin n, ∫ t in (a + (k.1 : ℝ) * h)..(a + ((k.1 : ℝ) + 1) * h), f t =
      ∫ t in a..(a + (n : ℝ) * h), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 := ih fun k ↦ hint k.castSucc
      simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
      rw [h1]
      have hlast := hint ⟨n, Nat.lt_succ_self n⟩
      simp only at hlast
      have hleft : ∀ m ≤ n, IntervalIntegrable f volume a (a + (m : ℝ) * h) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
            intro hm
            have hstep := hint ⟨m, by omega⟩
            have hcast : a + ((m + 1 : ℕ) : ℝ) * h = a + ((m : ℝ) + 1) * h := by
              push_cast; ring
            rw [hcast]
            exact (ihm (by omega)).trans hstep
      have hcast : a + ((n + 1 : ℕ) : ℝ) * h = a + ((n : ℝ) + 1) * h := by push_cast; ring
      rw [hcast]
      exact intervalIntegral.integral_add_adjacent_intervals (hleft n le_rfl) hlast

private lemma sum_fin_split_zero {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℂ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [Fin.sum_univ_succ]; rfl

private lemma sum_fin_split_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℂ) :
    ∑ i : Fin n, f i = (∑ i : Fin (n - 1), f ⟨i.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [Fin.sum_univ_castSucc]; rfl

/-- Finite set of all fine polar edges of depth at most `D`. -/
noncomputable def fineFinsetEdgesUpTo (M_rad N_rad N_sub D : ℕ) :
    Finset (GarnettFineEdge M_rad N_rad N_sub) :=
  ((Finset.univ : Finset (Fin (64 * N_sub))).image .coreCirc) ∪
  ((Finset.univ : Finset (Fin (M_rad - 1) × Fin (64 * N_sub))).image
    fun p ↦ .innerCirc p.1 p.2) ∪
  ((Finset.univ : Finset (Fin (64 * N_sub))).image .annCirc) ∪
  ((Finset.univ : Finset (Fin M_rad × Fin (64 * N_sub))).image fun p ↦ .innerRad p.1 p.2) ∪
  ((Finset.range (D + 1)).biUnion fun d ↦
    (Finset.univ : Finset (Fin (32 * 2 ^ d) × Fin (N_rad - 1) × Fin (2 * N_sub))).image
      fun p ↦ .outerCirc (mkBox d p.1) p.2.1 p.2.2) ∪
  ((Finset.range D).biUnion fun d ↦
    (Finset.univ : Finset (Fin (32 * 2 ^ (d + 1)) × Fin (2 * N_sub))).image
      fun p ↦ .outerTransCirc (mkBox (d + 1) p.1) (Nat.succ_pos d) p.2) ∪
  ((Finset.range (D + 1)).biUnion fun d ↦
    (Finset.univ : Finset (Fin (32 * 2 ^ d) × Fin N_rad × Fin (2 * N_sub))).image
      fun p ↦ .outerRad (mkBox d p.1) p.2.1 p.2.2)

private lemma sum_fineFinsetEdgesUpTo (M_rad N_rad N_sub D : ℕ)
    (F : GarnettFineEdge M_rad N_rad N_sub → ℂ) :
    ∑ e ∈ fineFinsetEdgesUpTo M_rad N_rad N_sub D, F e =
      (∑ j : Fin (64 * N_sub), F (.coreCirc j)) +
      (∑ k : Fin (M_rad - 1), ∑ j : Fin (64 * N_sub), F (.innerCirc k j)) +
      (∑ j : Fin (64 * N_sub), F (.annCirc j)) +
      (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub), F (.innerRad k j)) +
      (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin (N_rad - 1),
        ∑ j : Fin (2 * N_sub), F (.outerCirc (mkBox d k) i j)) +
      (∑ d ∈ Finset.range D, ∑ k : Fin (32 * 2 ^ (d + 1)), ∑ j : Fin (2 * N_sub),
        F (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j)) +
      (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub), F (.outerRad (mkBox d k) i j)) := by
  unfold fineFinsetEdgesUpTo
  have hdisj : ∀ {A B : Finset (GarnettFineEdge M_rad N_rad N_sub)},
      Disjoint A B → ∑ e ∈ A ∪ B, F e = ∑ e ∈ A, F e + ∑ e ∈ B, F e :=
    fun h ↦ Finset.sum_union h
  rw [hdisj, hdisj, hdisj, hdisj, hdisj, hdisj]
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h with h1 h2; exact Prod.ext h1 h2,
        Fintype.sum_prod_type]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h with h1 h2; exact Prod.ext h1 h2,
        Fintype.sum_prod_type]
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ by
            injection h with hb hi hj
            exact Prod.ext (Fin.ext (congrArg Complex.GarnettDyadicBox.idx hb)) (Prod.ext hi hj),
          Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
      · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro _ h1 h2; simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; injection h with hb _ _
        exact hne (congrArg Complex.GarnettDyadicBox.depth hb).symm
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ by
            injection h with hb hj
            exact Prod.ext (Fin.ext (congrArg Complex.GarnettDyadicBox.idx hb)) hj,
          Fintype.sum_prod_type]
      · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro _ h1 h2; simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; injection h with hb _
        have := congrArg Complex.GarnettDyadicBox.depth hb; dsimp [mkBox] at this; omega
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ by
            injection h with hb hi hj
            exact Prod.ext (Fin.ext (congrArg Complex.GarnettDyadicBox.idx hb)) (Prod.ext hi hj),
          Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
      · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro _ h1 h2; simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; injection h with hb _ _
        exact hne (congrArg Complex.GarnettDyadicBox.depth hb).symm
  all_goals
    rw [Finset.disjoint_left]; intro e h1 h2
    cases e <;> simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, reduceCtorEq, exists_false, and_false, or_false, false_or] at h1 h2

/-- White-cell outer circle boundary sum at depth `D` (`|w| = fineOuterRadius D`). -/
noncomputable def fineOuterCircleSum {M_rad N_rad N_sub : ℕ} (D : ℕ)
    (col : GarnettFineCell M_rad N_rad N_sub → Bool) (g : ℂ → ℂ) : ℂ :=
  if hN : 0 < N_rad then
    ∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * N_sub),
      (if col (.outer ⟨D, k.1, k.isLt⟩ ⟨N_rad - 1, Nat.sub_lt hN zero_lt_one⟩ j) = false
        then (1 : ℂ) else 0) *
        subarcIntegral (.circular (fineOuterRadius D)
          ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
            (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) N_sub)
          ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
            ((j.1 : ℝ) + 1) *
              fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) N_sub)) g
  else 0

lemma fineOuterCircleSum_eq {M_rad N_rad N_sub : ℕ} (hN : 0 < N_rad) (D : ℕ)
    (col : GarnettFineCell M_rad N_rad N_sub → Bool) (g : ℂ → ℂ) :
    fineOuterCircleSum D col g =
      ∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * N_sub),
        (if col (.outer ⟨D, k.1, k.isLt⟩ ⟨N_rad - 1, Nat.sub_lt hN zero_lt_one⟩ j) = false
          then (1 : ℂ) else 0) *
          subarcIntegral (.circular (fineOuterRadius D)
            ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
              (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) N_sub)
            ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
              ((j.1 : ℝ) + 1) *
                fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) N_sub)) g := by
  simp only [fineOuterCircleSum, dite_eq_left hN]

/-- **Depth-`D` fine polar grid boundary telescoping identity**: for arbitrary grid parameters
`(M_rad, N_rad, N_sub)` with `2 ≤ M_rad`, `2 ≤ N_rad`, `1 ≤ N_sub`, core radius `r₀ > 0`, and
any cell coloring `col`, the white-cell sum of cell boundary integrals up to depth `D` equals
the sum over color-transition edges up to depth `D` plus `fineOuterCircleSum D col g`. -/
theorem sum_whiteCells_telescoping {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (D : ℕ)
    (col : GarnettFineCell M_rad N_rad N_sub → Bool) {g : ℂ → ℂ}
    (hg_core : col .core = false →
      ContinuousOn g ((GarnettFineCell.core (M_rad := M_rad) (N_rad := N_rad)
        (N_sub := N_sub)).cellSet r₀ \
        fineCellInterior (M_rad := M_rad) (N_rad := N_rad) (N_sub := N_sub) r₀ .core))
    (hg_outer : ∀ (d : ℕ) (_ : d < D) (k : Fin (32 * 2 ^ d)) (j : Fin (2 * N_sub)),
      col (.outer ⟨d, k.1, k.isLt⟩ ⟨N_rad - 1, Nat.sub_lt (by omega) zero_lt_one⟩ j) = false →
      ContinuousOn g ((GarnettFineCell.outer (M_rad := M_rad) (N_rad := N_rad)
          (N_sub := N_sub) ⟨d, k.1, k.isLt⟩ ⟨N_rad - 1, Nat.sub_lt (by omega) zero_lt_one⟩
          j).cellSet r₀ \
        fineCellInterior (M_rad := M_rad) r₀ (.outer ⟨d, k.1, k.isLt⟩
          ⟨N_rad - 1, Nat.sub_lt (by omega) zero_lt_one⟩ j))) :
    let w : GarnettFineCell M_rad N_rad N_sub → ℂ := fun c ↦ if col c = false then 1 else 0
    w .core * fineCellBoundaryIntegral (M_rad := M_rad) (N_rad := N_rad) (N_sub := N_sub)
        r₀ .core g +
      (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub),
        w (.inner k j) * fineCellBoundaryIntegral (N_rad := N_rad) r₀ (.inner k j) g) +
      (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub),
        w (.outer ⟨d, k.1, k.isLt⟩ i j) *
          fineCellBoundaryIntegral (M_rad := M_rad) r₀ (.outer ⟨d, k.1, k.isLt⟩ i j) g) =
      (∑ e ∈ (fineFinsetEdgesUpTo M_rad N_rad N_sub D).filter (fun e ↦
          col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)),
        (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) *
          fineEdgeSign e * subarcIntegral (e.toSubarc r₀) g) +
      fineOuterCircleSum D col g := by
  intro w
  let sign : GarnettFineEdge M_rad N_rad N_sub → ℂ := fineEdgeSign
  let eint : GarnettFineEdge M_rad N_rad N_sub → ℂ := edgeInt r₀ g
  have hM0 : 0 < M_rad := by omega
  have hN0 : 0 < N_rad := by omega
  have hS0 : 0 < N_sub := by omega
  rw [fineOuterCircleSum_eq hN0]
  -- Drop filter on RHS since `col left = col right → w left - w right = 0`.
  have hrhs_drop : (∑ e ∈ (fineFinsetEdgesUpTo M_rad N_rad N_sub D).filter (fun e ↦
      col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)),
      (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) *
        fineEdgeSign e * subarcIntegral (e.toSubarc r₀) g) =
      ∑ e ∈ fineFinsetEdgesUpTo M_rad N_rad N_sub D,
        (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) *
          fineEdgeSign e * subarcIntegral (e.toSubarc r₀) g := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
    simp only [Finset.mem_filter, he, true_and, not_not] at hnot
    dsimp only [w]; rw [hnot, sub_self, zero_mul, zero_mul]
  rw [hrhs_drop, sum_fineFinsetEdgesUpTo]
  -- 1. Core integral = sum of `coreCirc` subarcs (when `w .core ≠ 0`).
  have hcore_eq : w .core * fineCellBoundaryIntegral (M_rad := M_rad) (N_rad := N_rad)
        (N_sub := N_sub) r₀ .core g =
      ∑ j : Fin (64 * N_sub),
        w .core * subarcIntegral
          ((GarnettFineEdge.coreCirc j :
            GarnettFineEdge M_rad N_rad N_sub).toSubarc r₀) g := by
    by_cases hc : col .core = false
    · rw [← Finset.mul_sum]
      congr 1
      simp only [fineCellBoundaryIntegral, fineEdge_toSubarc_coreCirc, subarcIntegral_circular]
      have hmap : ∀ θ : ℝ, pcirc r₀ θ ∈
          (GarnettFineCell.core (M_rad := M_rad) (N_rad := N_rad)
            (N_sub := N_sub)).cellSet r₀ \
            fineCellInterior (M_rad := M_rad) (N_rad := N_rad) (N_sub := N_sub) r₀ .core :=
        fun θ ↦ by
          rw [Set.mem_sdiff, GarnettFineCell.cellSet_core, fineCellInterior,
            mem_closedBall_zero_iff, mem_ball_zero_iff, norm_pcirc hr₀.le]
          exact ⟨le_rfl, not_lt.mpr le_rfl⟩
      have hcont : Continuous (fun θ : ℝ ↦ g (pcirc r₀ θ) * (Complex.I * pcirc r₀ θ)) :=
        ((hg_core hc).comp_continuous (by fun_prop) hmap).mul (by fun_prop)
      have hsum := integral_sum_fin_steps (n := 64 * N_sub) (a := 0)
        (h := fineInnerAngStep N_sub)
        (fun θ ↦ g (pcirc r₀ θ) * (Complex.I * pcirc r₀ θ))
        fun _ ↦ hcont.intervalIntegrable _ _
      simp only [zero_add] at hsum
      rw [hsum]
      have h2pi : ((64 * N_sub : ℕ) : ℝ) * fineInnerAngStep N_sub = 2 * Real.pi := by
        rw [fineInnerAngStep_def]; push_cast
        field_simp [Nat.cast_ne_zero.mpr hS0.ne']
      rw [h2pi]
    · simp [w, hc]
  -- 2. Inner radial telescoping: reindex `j ↦ (j + 1) mod (64 * N_sub)`.
  have hinnerRad : ∀ k : Fin M_rad,
      (∑ j : Fin (64 * N_sub), w (.inner k j) *
        (subarcIntegral (.radial (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)) g -
          subarcIntegral (.radial (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g)) =
      ∑ j : Fin (64 * N_sub),
        (w ((GarnettFineEdge.innerRad k j :
            GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) -
          w ((GarnettFineEdge.innerRad k j :
            GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS)) *
          sign (.innerRad k j) * eint (.innerRad k j) := by
    intro k
    let eShift : Fin (64 * N_sub) ≃ Fin (64 * N_sub) :=
      { toFun := fun j ↦ ⟨if j.1 = 0 then 64 * N_sub - 1 else j.1 - 1, by
          have := j.isLt; split_ifs <;> omega⟩
        invFun := fun j ↦ ⟨if j.1 + 1 < 64 * N_sub then j.1 + 1 else 0, by
          have := j.isLt; split_ifs <;> omega⟩
        left_inv := fun j ↦ Fin.ext <| by
          have := j.isLt
          by_cases hj : j.1 = 0
          · simp [hj, show ¬ (64 * N_sub - 1 + 1 < 64 * N_sub) by omega]
          · simp [hj, show j.1 - 1 + 1 < 64 * N_sub by omega]; omega
        right_inv := fun j ↦ Fin.ext <| by
          have := j.isLt; by_cases hj : j.1 + 1 < 64 * N_sub <;> simp [hj]; omega }
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hshift : (∑ j : Fin (64 * N_sub), w (.inner k j) *
        subarcIntegral (.radial (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
          (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
          (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g) =
        ∑ j : Fin (64 * N_sub), w (.inner k (eShift j)) *
          subarcIntegral (.radial (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)) g := by
      rw [← Equiv.sum_comp eShift]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      dsimp only [eShift, Equiv.coe_fn_mk]
      split_ifs with hj0
      · have h2pi : (((64 * N_sub - 1 : ℕ) : ℝ) + 1) * fineInnerAngStep N_sub =
            2 * Real.pi := by
          have h1 : 1 ≤ 64 * N_sub := by omega
          rw [Nat.cast_sub h1, fineInnerAngStep_def]; push_cast
          field_simp [Nat.cast_ne_zero.mpr hS0.ne']; ring
        rw [hj0, Nat.cast_zero, zero_mul, h2pi, subarcIntegral_radial_two_pi]
      · have h1 : 1 ≤ j.1 := by omega
        rw [Nat.cast_sub h1]; push_cast; ring_nf
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fineEdge_leftCell_innerRad, fineEdge_rightCell_innerRad,
      sign, fineEdgeSign, eint, edgeInt, fineEdge_toSubarc_innerRad, eShift, Equiv.coe_fn_mk]
    ring
  -- 3. Inner circular splitting (`k = 0`, interior `innerCirc`, `k = M - 1` → `annCirc`).
  have hinnerCirc :
      (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub), w (.inner k j) *
        (subarcIntegral (.circular (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g -
          subarcIntegral (.circular (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g)) =
      (∑ j : Fin (64 * N_sub),
        w (.inner ⟨M_rad - 1, by omega⟩ j) * eint (.annCirc j)) +
      (∑ k : Fin (M_rad - 1), ∑ j : Fin (64 * N_sub),
        (w (.inner ⟨k.1, by omega⟩ j) - w (.inner ⟨k.1 + 1, by omega⟩ j)) *
          eint (.innerCirc k j)) -
      (∑ j : Fin (64 * N_sub),
        w (.inner ⟨0, by omega⟩ j) * eint (.coreCirc j)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sum_fin_split_last (by omega : 1 ≤ M_rad)
      (fun k : Fin M_rad ↦ ∑ j : Fin (64 * N_sub), w (.inner k j) *
        subarcIntegral (.circular (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
          ((j.1 : ℝ) * fineInnerAngStep N_sub)
          (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g),
      sum_fin_split_zero (by omega : 1 ≤ M_rad)
      (fun k : Fin M_rad ↦ ∑ j : Fin (64 * N_sub), w (.inner k j) *
        subarcIntegral (.circular (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
          ((j.1 : ℝ) * fineInnerAngStep N_sub)
          (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g)]
    have hann : ∑ j : Fin (64 * N_sub), w (.inner ⟨M_rad - 1, by omega⟩ j) *
        subarcIntegral (.circular (r₀ + (((M_rad - 1 : ℕ) : ℝ) + 1) *
            fineInnerRadStep r₀ M_rad)
          ((j.1 : ℝ) * fineInnerAngStep N_sub)
          (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g =
        ∑ j : Fin (64 * N_sub),
          w (.inner ⟨M_rad - 1, by omega⟩ j) * eint (.annCirc j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrad : r₀ + (((M_rad - 1 : ℕ) : ℝ) + 1) * fineInnerRadStep r₀ M_rad =
          annulusRadLo := by
        rw [Nat.cast_sub (by omega : 1 ≤ M_rad), fineInnerRadStep_def]; push_cast
        field_simp [Nat.cast_ne_zero.mpr hM0.ne']; ring
      simp only [eint, edgeInt, fineEdge_toSubarc_annCirc, hrad]
    have hcore0 : ∑ j : Fin (64 * N_sub), w (.inner ⟨0, by omega⟩ j) *
        subarcIntegral (.circular (r₀ + ((0 : ℕ) : ℝ) * fineInnerRadStep r₀ M_rad)
          ((j.1 : ℝ) * fineInnerAngStep N_sub)
          (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g =
        ∑ j : Fin (64 * N_sub),
          w (.inner ⟨0, by omega⟩ j) * eint (.coreCirc j) := by
      simp [eint, edgeInt, fineEdge_toSubarc_coreCirc]
    have hmid : (∑ k : Fin (M_rad - 1), ∑ j : Fin (64 * N_sub), w (.inner ⟨k.1, by omega⟩ j) *
          subarcIntegral (.circular (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g) -
        (∑ k : Fin (M_rad - 1), ∑ j : Fin (64 * N_sub), w (.inner ⟨k.1 + 1, by omega⟩ j) *
          subarcIntegral (.circular
            (r₀ + ((k.1 + 1 : ℕ) : ℝ) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g) =
        ∑ k : Fin (M_rad - 1), ∑ j : Fin (64 * N_sub),
          (w (.inner ⟨k.1, by omega⟩ j) - w (.inner ⟨k.1 + 1, by omega⟩ j)) *
            eint (.innerCirc k j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [eint, edgeInt, fineEdge_toSubarc_innerCirc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hann, hcore0]
    linear_combination hmid
  -- 4. Outer radial telescoping at each depth `d`.
  have houterRad : ∀ (d : ℕ) (i : Fin N_rad),
      (∑ k : Fin (32 * 2 ^ d), ∑ j : Fin (2 * N_sub),
        w (.outer (mkBox d k) i j) *
          (subarcIntegral (.radial
              ((mkBox d k).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d k) N_rad)
              ((mkBox d k).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d k) N_rad)
              ((mkBox d k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox d k) N_sub)) g -
            subarcIntegral (.radial
              ((mkBox d k).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d k) N_rad)
              ((mkBox d k).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d k) N_rad)
              ((mkBox d k).angleLeft + ((j.1 : ℝ) + 1) *
                fineOuterAngStep (mkBox d k) N_sub)) g)) =
      ∑ k : Fin (32 * 2 ^ d), ∑ j : Fin (2 * N_sub),
        (w ((GarnettFineEdge.outerRad (mkBox d k) i j :
              GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) -
          w ((GarnettFineEdge.outerRad (mkBox d k) i j :
              GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS)) *
          sign (.outerRad (mkBox d k) i j) *
          eint (.outerRad (mkBox d k) i j) := by
    intro d i
    let ePrev : (Fin (32 * 2 ^ d) × Fin (2 * N_sub)) ≃
        (Fin (32 * 2 ^ d) × Fin (2 * N_sub)) :=
      { toFun := fun p ↦
          if p.2.1 = 0 then
            (⟨if p.1.1 = 0 then 32 * 2 ^ d - 1 else p.1.1 - 1, by
                have := p.1.isLt; have : 0 < 32 * 2 ^ d := by positivity
                split_ifs <;> omega⟩,
              ⟨2 * N_sub - 1, by omega⟩)
          else (p.1, ⟨p.2.1 - 1, by have := p.2.isLt; omega⟩)
        invFun := fun p ↦
          if hjp : p.2.1 + 1 < 2 * N_sub then (p.1, ⟨p.2.1 + 1, hjp⟩)
          else
            (⟨if p.1.1 + 1 < 32 * 2 ^ d then p.1.1 + 1 else 0, by
                have := p.1.isLt; have : 0 < 32 * 2 ^ d := by positivity
                split_ifs <;> omega⟩,
              ⟨0, by omega⟩)
        left_inv := fun ⟨k, j⟩ ↦ by
          have hk := k.isLt; have hj := j.isLt; have hpos : 0 < 32 * 2 ^ d := by positivity
          by_cases hj0 : j.1 = 0
          · have h2S : ¬ (2 * N_sub - 1 + 1 < 2 * N_sub) := by omega
            by_cases hk0 : k.1 = 0
            · simpa [hj0, hk0, h2S, show ¬ (32 * 2 ^ d - 1 + 1 < 32 * 2 ^ d) by omega] using
                (Prod.ext (Fin.ext hk0.symm) (Fin.ext hj0.symm) :
                  (⟨0, hpos⟩, ⟨0, by omega⟩) = (k, j))
            · simpa [hj0, hk0, h2S, show k.1 - 1 + 1 < 32 * 2 ^ d by omega] using
                (Prod.ext (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)))
                  (Fin.ext hj0.symm) : (⟨k.1 - 1 + 1, by omega⟩, ⟨0, by omega⟩) = (k, j))
          · simpa [hj0, show j.1 - 1 + 1 < 2 * N_sub by omega] using
              (Prod.ext rfl (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))) :
                (k, ⟨j.1 - 1 + 1, by omega⟩) = (k, j))
        right_inv := fun ⟨k, j⟩ ↦ by
          have hk := k.isLt; have hj := j.isLt; have hpos : 0 < 32 * 2 ^ d := by positivity
          by_cases hjp : j.1 + 1 < 2 * N_sub
          · simp [hjp]
          · by_cases hkp : k.1 + 1 < 32 * 2 ^ d
            · simpa [hjp, hkp] using
                (congrArg (k, ·) (Fin.ext (by dsimp; omega)) :
                  (k, ⟨2 * N_sub - 1, by omega⟩) = (k, j))
            · simpa [hjp, hkp] using
                (congrArg₂ Prod.mk (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) :
                  (⟨32 * 2 ^ d - 1, by omega⟩, ⟨2 * N_sub - 1, by omega⟩) = (k, j)) }
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Fintype.sum_prod_type']
    have hshift : (∑ p : Fin (32 * 2 ^ d) × Fin (2 * N_sub),
        w (.outer (mkBox d p.1) i p.2) *
          subarcIntegral (.radial
            ((mkBox d p.1).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d p.1) N_rad)
            ((mkBox d p.1).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d p.1) N_rad)
            ((mkBox d p.1).angleLeft +
              ((p.2.1 : ℝ) + 1) * fineOuterAngStep (mkBox d p.1) N_sub)) g) =
        ∑ p : Fin (32 * 2 ^ d) × Fin (2 * N_sub),
          w (.outer (mkBox d (ePrev p).1) i (ePrev p).2) *
            subarcIntegral (.radial
              ((mkBox d p.1).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d p.1) N_rad)
              ((mkBox d p.1).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d p.1) N_rad)
              ((mkBox d p.1).angleLeft +
                (p.2.1 : ℝ) * fineOuterAngStep (mkBox d p.1) N_sub)) g := by
      rw [← Equiv.sum_comp ePrev]
      refine Finset.sum_congr rfl fun ⟨k, j⟩ _ ↦ ?_
      congr 1
      dsimp only [ePrev, Equiv.coe_fn_mk]
      have hsame : ∀ k₁ k₂ : Fin (32 * 2 ^ d),
          (mkBox d k₁).radLo = (mkBox d k₂).radLo ∧
          fineOuterRadStep (mkBox d k₁) N_rad = fineOuterRadStep (mkBox d k₂) N_rad ∧
          (mkBox d k₁).width = (mkBox d k₂).width ∧
          fineOuterAngStep (mkBox d k₁) N_sub = fineOuterAngStep (mkBox d k₂) N_sub :=
        fun k₁ k₂ ↦ by
          have hw : (mkBox d k₁).width = (mkBox d k₂).width := by
            simp [Complex.GarnettDyadicBox.width_def, mkBox]
          exact ⟨by simp [Complex.GarnettDyadicBox.radLo_def, hw],
            by simp [fineOuterRadStep_def, hw], hw,
            by simp [fineOuterAngStep_def, hw]⟩
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte]
          have hS2 : 1 ≤ 2 * N_sub := by omega
          have hpos : 0 < 32 * 2 ^ d := by positivity
          have htop : (mkBox d ⟨32 * 2 ^ d - 1, by omega⟩).angleLeft +
              (((2 * N_sub - 1 : ℕ) : ℝ) + 1) *
                fineOuterAngStep (mkBox d ⟨32 * 2 ^ d - 1, by omega⟩) N_sub = 2 * Real.pi := by
            rw [Nat.cast_sub hS2, Complex.GarnettDyadicBox.angleLeft_def,
              fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def]
            dsimp [mkBox]; rw [Nat.cast_sub hpos]; push_cast
            field_simp [Nat.cast_ne_zero.mpr hS0.ne', pow_ne_zero d (two_ne_zero)]; ring
          have hbot : (mkBox d k).angleLeft +
              ((0 : ℕ) : ℝ) * fineOuterAngStep (mkBox d k) N_sub = 0 := by
            rw [Complex.GarnettDyadicBox.angleLeft_def]
            change (k.1 : ℝ) * _ + _ = 0
            rw [hk0]; simp
          rw [(hsame _ k).1, (hsame _ k).2.1, htop, hbot, subarcIntegral_radial_two_pi]
        · simp only [hk0, ↓reduceIte]
          have hS2 : 1 ≤ 2 * N_sub := by omega
          have hk1 : 1 ≤ k.1 := by omega
          have hang : (mkBox d ⟨k.1 - 1, by have := k.isLt; omega⟩).angleLeft +
              (((2 * N_sub - 1 : ℕ) : ℝ) + 1) *
                fineOuterAngStep (mkBox d ⟨k.1 - 1, by have := k.isLt; omega⟩) N_sub =
              (mkBox d k).angleLeft + ((0 : ℕ) : ℝ) * fineOuterAngStep (mkBox d k) N_sub := by
            rw [Nat.cast_sub hS2, Complex.GarnettDyadicBox.angleLeft_def,
              Complex.GarnettDyadicBox.angleLeft_def, fineOuterAngStep_def,
              (hsame _ k).2.2.1]
            have hidx : ((mkBox d ⟨k.1 - 1, by have := k.isLt; omega⟩).idx : ℝ) =
                (k.1 : ℝ) - 1 := by
              change ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1
              rw [Nat.cast_sub hk1]; push_cast; rfl
            rw [hidx]; dsimp [mkBox]; push_cast
            field_simp [Nat.cast_ne_zero.mpr hS0.ne']; ring
          rw [(hsame _ k).1, (hsame _ k).2.1, hang]
      · simp only [hj0, ↓reduceIte]
        have hj1 : 1 ≤ j.1 := by omega
        rw [Nat.cast_sub hj1]; push_cast; ring_nf
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨k, j⟩ _ ↦ ?_
    simp only [fineEdge_leftCell_outerRad, fineEdge_rightCell_outerRad,
      sign, fineEdgeSign, eint, edgeInt, fineEdge_toSubarc_outerRad, ePrev, Equiv.coe_fn_mk, mkBox]
    by_cases hj0 : j.1 = 0
    · by_cases hk0 : k.1 = 0
      · simp only [hj0, hk0, ↓reduceIte]; ring
      · simp only [hj0, hk0, ↓reduceIte]; ring
    · simp only [hj0, ↓reduceIte]; ring
  -- 5. Depth-0 inner circular arcs match `annCirc` right cells.
  have hann_outer :
      (∑ k : Fin (32 * 2 ^ 0), ∑ j : Fin (2 * N_sub),
        w (.outer (mkBox 0 k) ⟨0, by omega⟩ j) *
          subarcIntegral (.circular
            ((mkBox 0 k).radLo + ((0 : ℕ) : ℝ) * fineOuterRadStep (mkBox 0 k) N_rad)
            ((mkBox 0 k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox 0 k) N_sub)
            ((mkBox 0 k).angleLeft + ((j.1 : ℝ) + 1) *
              fineOuterAngStep (mkBox 0 k) N_sub)) g) =
      ∑ j : Fin (64 * N_sub),
        w ((GarnettFineEdge.annCirc j :
            GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS) *
          eint (.annCirc j) := by
    let eAnn : Fin (64 * N_sub) ≃ Fin (32 * 2 ^ 0) × Fin (2 * N_sub) :=
      { toFun := fun j ↦ (⟨j.1 / (2 * N_sub), by
            have hj := j.isLt; have hS2 : 0 < 2 * N_sub := by omega
            simpa using (Nat.div_lt_iff_lt_mul hS2).mpr (by nlinarith)⟩,
          ⟨j.1 % (2 * N_sub), Nat.mod_lt _ (by omega)⟩)
        invFun := fun p ↦ ⟨p.1.1 * (2 * N_sub) + p.2.1, by
            have h1 : p.1.1 < 32 := by have := p.1.isLt; norm_num at this; exact this
            have h2 := p.2.isLt; nlinarith⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; linarith [Nat.div_add_mod j.1 (2 * N_sub)])
        right_inv := fun ⟨k, j⟩ ↦ by
          ext <;> dsimp
          · have hS2 : 0 < 2 * N_sub := by omega
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS2, Nat.div_eq_of_lt j.isLt, zero_add]
          · exact Nat.mul_add_mod_of_lt j.isLt }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eAnn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrad : (mkBox 0 (eAnn j).1).radLo +
        ((0 : ℕ) : ℝ) * fineOuterRadStep (mkBox 0 (eAnn j).1) N_rad =
        annulusRadLo := by
      rw [Nat.cast_zero, zero_mul, add_zero, Complex.GarnettDyadicBox.radLo_def,
        Complex.GarnettDyadicBox.width_def, annulusRadLo_def]
      simp
    have hang_l : (mkBox 0 (eAnn j).1).angleLeft +
        ((eAnn j).2.1 : ℝ) * fineOuterAngStep (mkBox 0 (eAnn j).1) N_sub =
        (j.1 : ℝ) * fineInnerAngStep N_sub := by
      rw [Complex.GarnettDyadicBox.angleLeft_def, fineOuterAngStep_def,
        Complex.GarnettDyadicBox.width_def, fineInnerAngStep_def]
      dsimp [mkBox, eAnn]
      have hdm : ((j.1 / (2 * N_sub) : ℕ) : ℝ) * (2 * (N_sub : ℝ)) +
          ((j.1 % (2 * N_sub) : ℕ) : ℝ) = (j.1 : ℝ) := by
        exact_mod_cast (by linarith [Nat.div_add_mod j.1 (2 * N_sub)] :
          j.1 / (2 * N_sub) * (2 * N_sub) + j.1 % (2 * N_sub) = j.1)
      field_simp [Nat.cast_ne_zero.mpr hS0.ne']
      linarith
    have hang_r : (mkBox 0 (eAnn j).1).angleLeft +
        (((eAnn j).2.1 : ℝ) + 1) * fineOuterAngStep (mkBox 0 (eAnn j).1) N_sub =
        ((j.1 : ℝ) + 1) * fineInnerAngStep N_sub := by
      have hstep : fineOuterAngStep (mkBox 0 (eAnn j).1) N_sub =
          fineInnerAngStep N_sub := by
        rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def,
          fineInnerAngStep_def]; dsimp [mkBox]; ring
      linarith
    rw [hrad, hang_l, hang_r]
    rfl
  -- 6. Depth `d < D` outer circular arcs (`i = N_rad - 1`) split into `outerTransCirc` at `d + 1`.
  have htrans_split : ∀ d ∈ Finset.range D,
      (∑ k : Fin (32 * 2 ^ d), ∑ j : Fin (2 * N_sub),
        w (.outer (mkBox d k) ⟨N_rad - 1, by omega⟩ j) *
          subarcIntegral (.circular ((mkBox d k).radLo + (((N_rad - 1 : ℕ) : ℝ) + 1) *
              fineOuterRadStep (mkBox d k) N_rad)
            ((mkBox d k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox d k) N_sub)
            ((mkBox d k).angleLeft + ((j.1 : ℝ) + 1) *
              fineOuterAngStep (mkBox d k) N_sub)) g) =
      ∑ k : Fin (32 * 2 ^ (d + 1)), ∑ j : Fin (2 * N_sub),
        w ((GarnettFineEdge.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j :
              GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) *
          eint (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j) := by
    intro d hd
    have hd_lt : d < D := Finset.mem_range.mp hd
    -- Map `(k, j)` at depth `d + 1` to parent `(k/2, (k%2)*N_sub + j/2)` and half `j%2`.
    let eChild : (Fin (32 * 2 ^ d) × Fin (2 * N_sub)) × Fin 2 ≃
        Fin (32 * 2 ^ (d + 1)) × Fin (2 * N_sub) :=
      { toFun := fun ⟨⟨k, j⟩, b⟩ ↦
          (⟨2 * k.1 + if j.1 < N_sub then 0 else 1, by
              have := k.isLt; rw [pow_succ]; split_ifs <;> omega⟩,
           ⟨(if j.1 < N_sub then 2 * j.1 else 2 * (j.1 - N_sub)) + b.1, by
              have := j.isLt; have := b.isLt; split_ifs <;> omega⟩)
        invFun := fun ⟨k', j'⟩ ↦
          ((⟨k'.1 / 2, by
              have hlt : k'.1 < 32 * (2 ^ d * 2) := by simpa [pow_succ] using k'.isLt
              omega⟩,
            ⟨(k'.1 % 2) * N_sub + j'.1 / 2, by
              have := j'.isLt
              have hm : k'.1 % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
              have hdiv : j'.1 / 2 < N_sub := by omega
              nlinarith⟩),
           ⟨j'.1 % 2, Nat.mod_lt _ two_pos⟩)
        left_inv := fun ⟨⟨k, j⟩, b⟩ ↦ by
          have hk := k.isLt; have hj := j.isLt; have hb := b.isLt
          apply Prod.ext
          · apply Prod.ext <;> apply Fin.ext <;> dsimp only
            · split_ifs <;> omega
            · by_cases hjS : j.1 < N_sub
              · simp only [hjS, ↓reduceIte, add_zero, Nat.mul_mod_right, zero_mul, zero_add]
                omega
              · simp only [hjS, ↓reduceIte, Nat.mul_add_mod]; omega
          · apply Fin.ext; dsimp only; split_ifs <;> omega
        right_inv := fun ⟨k', j'⟩ ↦ by
          have hk := k'.isLt; have hj := j'.isLt
          have hm : k'.1 % 2 = 0 ∨ k'.1 % 2 = 1 := by omega
          apply Prod.ext <;> apply Fin.ext <;> dsimp only <;>
            rcases hm with hm | hm <;>
            simp only [hm, zero_mul, one_mul] <;> split_ifs <;> omega }
    rw [← Fintype.sum_prod_type' (f := fun k j ↦
        w (.outer (mkBox d k) ⟨N_rad - 1, by omega⟩ j) *
          subarcIntegral (.circular ((mkBox d k).radLo + (((N_rad - 1 : ℕ) : ℝ) + 1) *
              fineOuterRadStep (mkBox d k) N_rad)
            ((mkBox d k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox d k) N_sub)
            ((mkBox d k).angleLeft + ((j.1 : ℝ) + 1) *
              fineOuterAngStep (mkBox d k) N_sub)) g),
      ← Fintype.sum_prod_type' (f := fun k j ↦
        w ((GarnettFineEdge.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j :
              GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) *
          eint (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j)),
      ← Equiv.sum_comp eChild]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨k, j⟩
    rw [Fin.sum_univ_two]
    have hleft_any : ∀ t : Fin 2,
        (GarnettFineEdge.outerTransCirc (mkBox (d + 1) (eChild ((k, j), t)).1)
          (Nat.succ_pos d) (eChild ((k, j), t)).2).leftCell hM hN hS =
        .outer (mkBox d k) ⟨N_rad - 1, by omega⟩ j := fun t ↦ by
      rw [fineEdge_leftCell_outerTransCirc hM hN hS (mkBox (d + 1) _) (Nat.succ_pos d)]
      dsimp only [eChild, Equiv.coe_fn_mk, mkBox]
      have := j.isLt; have := t.isLt
      refine congrArg₂
        (fun b' j' ↦ GarnettFineCell.outer b' ⟨N_rad - 1, by omega⟩ j')
        (Complex.GarnettDyadicBox.ext
          (by simp [Complex.GarnettDyadicBox.parent_depth])
          (by simp only [Complex.GarnettDyadicBox.parent_idx]; split_ifs <;> omega))
        (Fin.ext (by
          dsimp only
          by_cases hjS : j.1 < N_sub
          · simp only [hjS, ↓reduceIte, add_zero, Nat.mul_mod_right, zero_mul, zero_add]; omega
          · simp only [hjS, ↓reduceIte, Nat.mul_add_mod]; omega))
    rw [hleft_any 0, hleft_any 1]
    by_cases hcol : col (.outer (mkBox d k) ⟨N_rad - 1, by omega⟩ j) = false
    · rw [← mul_add]
      congr 1
      set b := mkBox d k
      have hrad_hi : b.radLo + (((N_rad - 1 : ℕ) : ℝ) + 1) * fineOuterRadStep b N_rad =
          b.radHi := by
        rw [Nat.cast_sub (by omega : 1 ≤ N_rad), fineOuterRadStep_def,
          Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.radHi_def]; push_cast
        field_simp [Nat.cast_ne_zero.mpr hN0.ne']; ring
      have hc_rad : ∀ t : Fin 2,
          (mkBox (d + 1) (eChild ((k, j), t)).1).radLo = b.radHi := fun _ ↦ by
        rw [Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.radHi_def,
          Complex.GarnettDyadicBox.width_def, Complex.GarnettDyadicBox.width_def]
        dsimp [mkBox, b]; rw [pow_succ]; ring
      have hc_step : ∀ t : Fin 2,
          fineOuterAngStep (mkBox (d + 1) (eChild ((k, j), t)).1) N_sub =
            fineOuterAngStep b N_sub / 2 := fun _ ↦ by
        rw [fineOuterAngStep_def,
          fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def,
          Complex.GarnettDyadicBox.width_def]
        dsimp [mkBox, b]; rw [pow_succ]; ring
      let θL := b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub
      let θM := θL + fineOuterAngStep b N_sub / 2
      let θR := b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub
      have hθ0 : (mkBox (d + 1) (eChild ((k, j), 0)).1).angleLeft +
          ((eChild ((k, j), 0)).2.1 : ℝ) *
            fineOuterAngStep (mkBox (d + 1) (eChild ((k, j), 0)).1) N_sub = θL := by
        rw [hc_step 0, Complex.GarnettDyadicBox.angleLeft_def,
          Complex.GarnettDyadicBox.width_def]
        dsimp only [θL, b, mkBox, eChild, Equiv.coe_fn_mk]
        rw [Complex.GarnettDyadicBox.angleLeft_def, fineOuterAngStep_def,
          Complex.GarnettDyadicBox.width_def]
        dsimp only [mkBox]
        split_ifs with hjS
        · simp only [add_zero, Fin.val_zero, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
          ring
        · have hge : N_sub ≤ j.1 := by omega
          simp only [Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one, Nat.cast_sub hge, pow_succ]
          field_simp [Nat.cast_ne_zero.mpr hS0.ne', pow_ne_zero d (two_ne_zero)]; ring
      have hθ1 : (mkBox (d + 1) (eChild ((k, j), 1)).1).angleLeft +
          ((eChild ((k, j), 1)).2.1 : ℝ) *
            fineOuterAngStep (mkBox (d + 1) (eChild ((k, j), 1)).1) N_sub = θM := by
        have h1 : (eChild ((k, j), 1)).1 = (eChild ((k, j), 0)).1 := rfl
        have h2 : ((eChild ((k, j), 1)).2.1 : ℝ) = ((eChild ((k, j), 0)).2.1 : ℝ) + 1 := by
          dsimp [eChild]; push_cast; ring
        rw [h1, h2, add_mul, one_mul, ← add_assoc, hθ0, hc_step 0]
      have hcont : ContinuousOn (fun θ : ℝ ↦ g (pcirc b.radHi θ) *
          (Complex.I * pcirc b.radHi θ)) (Icc θL θR) := by
        refine ((hg_outer d hd_lt k j hcol).comp (by fun_prop) fun θ hθ ↦ ?_).mul (by fun_prop)
        refine ⟨?_, ?_⟩
        · rw [fineCell_cellSet_outer]
          rw [Complex.mem_garnettPolarBox_iff]
          refine ⟨b.radHi, ⟨?_, hrad_hi.symm.le⟩, θ, hθ, rfl⟩
          rw [← hrad_hi]
          have := fineOuterRadStep_nonneg b N_rad
          linarith
        · rintro ⟨⟨r', θ'⟩, ⟨⟨hr1', hr2'⟩, _⟩, heq⟩
          have hr'_nn : 0 ≤ r' := by
            have := fineOuterRadStep_nonneg b N_rad
            linarith [b.radLo_pos, mul_nonneg (Nat.cast_nonneg (N_rad - 1)) this]
          have hnorm := congrArg norm heq
          rw [norm_pcirc hr'_nn, norm_pcirc (b.radLo_pos.trans b.radLo_lt_radHi).le] at hnorm
          linarith [hrad_hi]
      have hstep_nn : 0 ≤ fineOuterAngStep b N_sub := by
        rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def]
        positivity
      have hI1 : IntervalIntegrable (fun θ : ℝ ↦ g (pcirc b.radHi θ) *
          (Complex.I * pcirc b.radHi θ)) volume θL θM :=
        (hcont.mono fun θ hθ ↦ by
          rw [uIcc_of_le (by dsimp [θL, θM]; linarith)] at hθ
          exact ⟨hθ.1, hθ.2.trans (by dsimp [θL, θM, θR]; linarith)⟩).intervalIntegrable
      have hI2 : IntervalIntegrable (fun θ : ℝ ↦ g (pcirc b.radHi θ) *
          (Complex.I * pcirc b.radHi θ)) volume θM θR :=
        (hcont.mono fun θ hθ ↦ by
          rw [uIcc_of_le (by dsimp [θM, θR, θL]; linarith)] at hθ
          have hLM : θL ≤ θM := by dsimp [θL, θM]; linarith
          exact ⟨hLM.trans hθ.1, hθ.2⟩).intervalIntegrable
      simp only [eint, edgeInt, mkBox_toSubarc_outerTransCirc, subarcIntegral_circular, hrad_hi,
        hc_rad 0, hc_rad 1]
      have ha1 : (mkBox (d + 1) (eChild ((k, j), 0)).1).angleLeft +
          (((eChild ((k, j), 0)).2.1 : ℝ) + 1) *
            fineOuterAngStep (mkBox (d + 1) (eChild ((k, j), 0)).1) N_sub = θM := by
        rw [add_mul, one_mul, ← add_assoc, hθ0, hc_step 0]
      have ha2 : (mkBox (d + 1) (eChild ((k, j), 1)).1).angleLeft +
          (((eChild ((k, j), 1)).2.1 : ℝ) + 1) *
            fineOuterAngStep (mkBox (d + 1) (eChild ((k, j), 1)).1) N_sub = θR := by
        rw [add_mul, one_mul, ← add_assoc, hθ1, hc_step 1]; dsimp [θM, θL, θR]; ring
      rw [hθ0, ha1, hθ1, ha2]
      exact (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
    · simp [w, hcol]
  -- 7. Assemble all pieces algebraically!
  -- Split `fineCellBoundaryIntegral` for inner and outer cells into radial + circular parts.
  have hinner_split : (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub),
      w (.inner k j) * fineCellBoundaryIntegral (N_rad := N_rad) r₀ (.inner k j) g) =
      (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub),
        (w ((GarnettFineEdge.innerRad k j :
              GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) -
          w ((GarnettFineEdge.innerRad k j :
              GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS)) *
          sign (.innerRad k j) * eint (.innerRad k j)) +
      (∑ j : Fin (64 * N_sub),
        w (.inner ⟨M_rad - 1, by omega⟩ j) * eint (.annCirc j)) +
      (∑ k : Fin (M_rad - 1), ∑ j : Fin (64 * N_sub),
        (w (.inner ⟨k.1, by omega⟩ j) - w (.inner ⟨k.1 + 1, by omega⟩ j)) *
          eint (.innerCirc k j)) -
      (∑ j : Fin (64 * N_sub),
        w (.inner ⟨0, by omega⟩ j) * eint (.coreCirc j)) := by
    have hpt : ∀ k j, w (.inner k j) *
        fineCellBoundaryIntegral (N_rad := N_rad) r₀ (.inner k j) g =
        w (.inner k j) * (subarcIntegral (.radial
            (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)) g -
          subarcIntegral (.radial (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g) +
        w (.inner k j) * (subarcIntegral (.circular
            (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g -
          subarcIntegral (.circular (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad)
            ((j.1 : ℝ) * fineInnerAngStep N_sub)
            (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub)) g) := fun k j ↦ by
      simp only [fineCellBoundaryIntegral, polarBoxBoundaryIntegral_eq]; ring
    simp_rw [hpt, Finset.sum_add_distrib, hinnerRad]
    rw [hinnerCirc]; ring
  let oRadDiff (d : ℕ) (k : Fin (32 * 2 ^ d)) (i : Fin N_rad) (j : Fin (2 * N_sub)) : ℂ :=
    subarcIntegral (.radial
      ((mkBox d k).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d k) N_rad)
      ((mkBox d k).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d k) N_rad)
      ((mkBox d k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox d k) N_sub)) g -
    subarcIntegral (.radial
      ((mkBox d k).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d k) N_rad)
      ((mkBox d k).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d k) N_rad)
      ((mkBox d k).angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep (mkBox d k) N_sub)) g
  let oCircLo (d : ℕ) (k : Fin (32 * 2 ^ d)) (i : Fin N_rad) (j : Fin (2 * N_sub)) : ℂ :=
    subarcIntegral (.circular
      ((mkBox d k).radLo + (i.1 : ℝ) * fineOuterRadStep (mkBox d k) N_rad)
      ((mkBox d k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox d k) N_sub)
      ((mkBox d k).angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep (mkBox d k) N_sub)) g
  let oCircHi (d : ℕ) (k : Fin (32 * 2 ^ d)) (i : Fin N_rad) (j : Fin (2 * N_sub)) : ℂ :=
    subarcIntegral (.circular
      ((mkBox d k).radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep (mkBox d k) N_rad)
      ((mkBox d k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox d k) N_sub)
      ((mkBox d k).angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep (mkBox d k) N_sub)) g
  let eTerm (e : GarnettFineEdge M_rad N_rad N_sub) : ℂ :=
    (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) * sign e * eint e
  have houter_split : (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
      ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) *
        fineCellBoundaryIntegral (M_rad := M_rad) r₀ (.outer (mkBox d k) i j) g) =
      (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub), eTerm (.outerRad (mkBox d k) i j)) +
      (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin (N_rad - 1),
        ∑ j : Fin (2 * N_sub),
          (w (.outer (mkBox d k) ⟨i.1, by omega⟩ j) -
            w (.outer (mkBox d k) ⟨i.1 + 1, by omega⟩ j)) *
            eint (.outerCirc (mkBox d k) i j)) +
      (∑ d ∈ Finset.range D, ∑ k : Fin (32 * 2 ^ (d + 1)), ∑ j : Fin (2 * N_sub),
        (w ((GarnettFineEdge.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j :
                GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) -
          w (.outer (mkBox (d + 1) k) ⟨0, by omega⟩ j)) *
          eint (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j)) -
      (∑ j : Fin (64 * N_sub),
        w ((GarnettFineEdge.annCirc j :
            GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS) *
          eint (.annCirc j)) +
      (∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * N_sub),
        w (.outer (mkBox D k) ⟨N_rad - 1, by omega⟩ j) *
          subarcIntegral (.circular (fineOuterRadius D)
            ((mkBox D k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox D k) N_sub)
            ((mkBox D k).angleLeft +
              ((j.1 : ℝ) + 1) * fineOuterAngStep (mkBox D k) N_sub)) g) := by
    have hsep : (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub),
          w (.outer (mkBox d k) i j) *
            fineCellBoundaryIntegral (M_rad := M_rad) r₀ (.outer (mkBox d k) i j) g) =
        (∑ d ∈ Finset.range (D + 1), ∑ i : Fin N_rad, ∑ k : Fin (32 * 2 ^ d),
          ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) * oRadDiff d k i j) +
        (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
          ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) * oCircHi d k i j) -
        (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
          ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) * oCircLo d k i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ (α := Fin N_rad)), ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [fineCellBoundaryIntegral, polarBoxBoundaryIntegral_eq, oRadDiff, oCircHi, oCircLo]
      ring
    rw [hsep]
    have hrad_tot : (∑ d ∈ Finset.range (D + 1), ∑ i : Fin N_rad, ∑ k : Fin (32 * 2 ^ d),
        ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) * oRadDiff d k i j) =
        ∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
          ∑ j : Fin (2 * N_sub), eTerm (.outerRad (mkBox d k) i j) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_congr rfl fun i _ ↦ houterRad d i, Finset.sum_comm]
    have hhi_split : (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) * oCircHi d k i j) =
        (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin (N_rad - 1),
          ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) ⟨i.1, by omega⟩ j) *
            eint (.outerCirc (mkBox d k) i j)) +
        (∑ d ∈ Finset.range D, ∑ k : Fin (32 * 2 ^ (d + 1)), ∑ j : Fin (2 * N_sub),
          w ((GarnettFineEdge.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j :
                GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS) *
            eint (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j)) +
        (∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * N_sub),
          w (.outer (mkBox D k) ⟨N_rad - 1, by omega⟩ j) *
            subarcIntegral (.circular (fineOuterRadius D)
              ((mkBox D k).angleLeft + (j.1 : ℝ) * fineOuterAngStep (mkBox D k) N_sub)
              ((mkBox D k).angleLeft +
                ((j.1 : ℝ) + 1) * fineOuterAngStep (mkBox D k) N_sub)) g) := by
      have h1 : ∀ d ∈ Finset.range (D + 1),
          (∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad, ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox d k) i j) * oCircHi d k i j) =
          (∑ k : Fin (32 * 2 ^ d), ∑ i : Fin (N_rad - 1), ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox d k) ⟨i.1, by omega⟩ j) *
              eint (.outerCirc (mkBox d k) i j)) +
          (∑ k : Fin (32 * 2 ^ d), ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox d k) ⟨N_rad - 1, by omega⟩ j) *
              oCircHi d k ⟨N_rad - 1, by omega⟩ j) := by
        intro d _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ sum_fin_split_last (by omega : 1 ≤ N_rad) _
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_assoc]
      congr 1
      rw [Finset.sum_range_succ, Finset.sum_congr rfl htrans_split]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hrad : (mkBox D k).radLo +
          (((N_rad - 1 : ℕ) : ℝ) + 1) * fineOuterRadStep (mkBox D k) N_rad =
          fineOuterRadius D := by
        rw [← fineOuterRadius_eq_radHi (b := mkBox D k) (D := D) rfl,
          Nat.cast_sub (by omega : 1 ≤ N_rad), fineOuterRadStep_def,
          Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.radHi_def]; push_cast
        field_simp [Nat.cast_ne_zero.mpr hN0.ne']; ring
      dsimp only [oCircHi]; rw [hrad]
    have hlo_split : (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) i j) * oCircLo d k i j) =
        (∑ j : Fin (64 * N_sub),
          w ((GarnettFineEdge.annCirc j :
              GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS) *
            eint (.annCirc j)) +
        (∑ d ∈ Finset.range D, ∑ k : Fin (32 * 2 ^ (d + 1)), ∑ j : Fin (2 * N_sub),
          w (.outer (mkBox (d + 1) k) ⟨0, by omega⟩ j) *
            eint (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j)) +
        (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin (N_rad - 1),
          ∑ j : Fin (2 * N_sub), w (.outer (mkBox d k) ⟨i.1 + 1, by omega⟩ j) *
            eint (.outerCirc (mkBox d k) i j)) := by
      have h1 : ∀ d ∈ Finset.range (D + 1),
          (∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad, ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox d k) i j) * oCircLo d k i j) =
          (∑ k : Fin (32 * 2 ^ d), ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox d k) ⟨0, by omega⟩ j) * oCircLo d k ⟨0, by omega⟩ j) +
          (∑ k : Fin (32 * 2 ^ d), ∑ i : Fin (N_rad - 1), ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox d k) ⟨i.1 + 1, by omega⟩ j) *
              eint (.outerCirc (mkBox d k) i j)) := by
        intro d _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_fin_split_zero (by omega : 1 ≤ N_rad)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [oCircLo, eint, edgeInt, fineEdge_toSubarc_outerCirc, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ', hann_outer]
      have htrans_lo : (∑ d ∈ Finset.range D, ∑ k : Fin (32 * 2 ^ (d + 1)),
          ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox (d + 1) k) ⟨0, by omega⟩ j) *
              oCircLo (d + 1) k ⟨0, by omega⟩ j) =
          ∑ d ∈ Finset.range D, ∑ k : Fin (32 * 2 ^ (d + 1)), ∑ j : Fin (2 * N_sub),
            w (.outer (mkBox (d + 1) k) ⟨0, by omega⟩ j) *
              eint (.outerTransCirc (mkBox (d + 1) k) (Nat.succ_pos d) j) := by
        simp [oCircLo, eint, edgeInt, mkBox_toSubarc_outerTransCirc]
      rw [htrans_lo]
      ring
    rw [hrad_tot, hhi_split, hlo_split]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hcore_eq, hinner_split, houter_split]
  have h1 : (∑ j : Fin (64 * N_sub), w .core * eint (.coreCirc j)) -
      (∑ j : Fin (64 * N_sub), w (.inner ⟨0, by omega⟩ j) * eint (.coreCirc j)) =
      ∑ j : Fin (64 * N_sub), eTerm (.coreCirc j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eTerm, fineEdge_leftCell_coreCirc, fineEdge_rightCell_coreCirc, sign, fineEdgeSign]
    ring
  have h2 : (∑ j : Fin (64 * N_sub), w (.inner ⟨M_rad - 1, by omega⟩ j) * eint (.annCirc j)) -
      (∑ j : Fin (64 * N_sub), w ((GarnettFineEdge.annCirc j :
          GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS) * eint (.annCirc j)) =
      ∑ j : Fin (64 * N_sub), eTerm (.annCirc j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eTerm, fineEdge_leftCell_annCirc, sign, fineEdgeSign]; ring
  dsimp only [eTerm, sign, eint, edgeInt] at h1 h2 ⊢
  simp only [fineEdge_leftCell_innerCirc, fineEdge_rightCell_innerCirc,
    fineEdge_leftCell_outerCirc, fineEdge_rightCell_outerCirc,
    mkBox_rightCell_outerTransCirc, fineEdgeSign, mul_one] at h1 h2 ⊢
  linear_combination h1 + h2

/-- **Depth-`D` Cauchy telescoping formula on the fine polar grid**: for any grid parameters
`(M_rad, N_rad, N_sub)` (`2 ≤ M_rad`, `2 ≤ N_rad`, `1 ≤ N_sub`), core radius
`r₀ ∈ (0, annulusRadLo)`, cell coloring `col`, function `Ψ` holomorphic on each white
cell, interior grid point `z` belonging solely to white cells, and `‖z‖ < fineOuterRadius D`,
`(2πi / m!) * iteratedDeriv m Ψ z` equals the color-transition boundary edge sum up to depth `D`
plus `fineOuterCircleSum D col g`. -/
theorem cauchy_whiteCells_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < annulusRadLo)
    (col : GarnettFineCell M_rad N_rad N_sub → Bool)
    {Ψ : ℂ → ℂ} (hΨ : ∀ c, col c = false → DifferentiableOn ℂ Ψ (c.cellSet r₀))
    {z : ℂ} (hz_int : FineInteriorPoint M_rad N_rad N_sub r₀ z)
    (hz_white : ∀ c, z ∈ c.cellSet r₀ → col c = false)
    (m D : ℕ) (hD_rad : ‖z‖ < fineOuterRadius D) :
    let w : GarnettFineCell M_rad N_rad N_sub → ℂ := fun c ↦ if col c = false then 1 else 0
    let g : ℂ → ℂ := fun ξ ↦ Ψ ξ / (ξ - z) ^ (m + 1)
    (2 * Real.pi * Complex.I / (m.factorial : ℂ)) * iteratedDeriv m Ψ z =
      (∑ e ∈ (fineFinsetEdgesUpTo M_rad N_rad N_sub D).filter (fun e ↦
          col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)),
        (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) *
          fineEdgeSign e * subarcIntegral (e.toSubarc r₀) g) +
      fineOuterCircleSum D col g := by
  intro w g
  have hM0 : 0 < M_rad := by omega
  have hN0 : 0 < N_rad := by omega
  have hS0 : 0 < N_sub := by omega
  rcases hz_int with ⟨c₀, hz_in, hz_not⟩
  have hc₀_white : col c₀ = false :=
    hz_white c₀ (fineCellInterior_subset_cellSet r₀ c₀ hz_in)
  have hwhite_g_diff : ∀ c : GarnettFineCell M_rad N_rad N_sub,
      col c = false → c ≠ c₀ → DifferentiableOn ℂ g (c.cellSet r₀) := fun c hc hne ξ hξ ↦
    (hΨ c hc ξ hξ).div ((differentiableWithinAt_id.sub (differentiableWithinAt_const z)).pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hz_not c hne (heq ▸ hξ)))
  have hg_bdy_cont : ∀ c : GarnettFineCell M_rad N_rad N_sub, col c = false →
      ContinuousOn g (c.cellSet r₀ \ fineCellInterior r₀ c) := by
    intro c hc
    have hne : ∀ ξ ∈ c.cellSet r₀ \ fineCellInterior r₀ c, ξ ≠ z := by
      intro ξ ⟨hξ_mem, hξ_not⟩ heq
      subst heq
      by_cases hcc : c = c₀
      · subst hcc; exact hξ_not hz_in
      · exact hz_not c hcc hξ_mem
    exact ((hΨ c hc).continuousOn.mono sdiff_subset).div
      ((continuousOn_id.sub continuousOn_const).pow (m + 1))
      fun ξ hξ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hne ξ hξ))
  have hinner_params : ∀ (k : Fin M_rad) (j : Fin (64 * N_sub)),
      0 < r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad ∧
      r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M_rad <
        r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M_rad ∧
      (j.1 : ℝ) * fineInnerAngStep N_sub <
        ((j.1 : ℝ) + 1) * fineInnerAngStep N_sub ∧
      ((j.1 : ℝ) + 1) * fineInnerAngStep N_sub -
        (j.1 : ℝ) * fineInnerAngStep N_sub < 2 * Real.pi := fun k j ↦ by
    have hdr : 0 < fineInnerRadStep r₀ M_rad := by
      rw [fineInnerRadStep_def]; exact div_pos (sub_pos.mpr hr₀_lt) (Nat.cast_pos.mpr hM0)
    have hdθ : 0 < fineInnerAngStep N_sub := by
      rw [fineInnerAngStep_def]; positivity
    have hspan : fineInnerAngStep N_sub < 2 * Real.pi := by
      rw [fineInnerAngStep_def, div_lt_iff₀ (by positivity)]
      have hS1 : (1 : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hS
      nlinarith [Real.pi_pos]
    exact ⟨by nlinarith [hr₀_pos, Nat.cast_nonneg (α := ℝ) k.1], by linarith,
      by linarith, by linarith⟩
  have houter_params : ∀ (b : Complex.GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)),
      0 < b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad ∧
      b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad <
        b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad ∧
      b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub <
        b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub ∧
      (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) -
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub) < 2 * Real.pi := fun b i j ↦ by
    have hdr : 0 < fineOuterRadStep b N_rad := by
      rw [fineOuterRadStep_def, Complex.GarnettDyadicBox.width_def]
      positivity
    have hdθ : 0 < fineOuterAngStep b N_sub := by
      rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def]
      positivity
    have hspan : fineOuterAngStep b N_sub < 2 * Real.pi := by
      rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def,
        div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      have hS1 : (1 : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hS
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ b.depth := one_le_pow₀ (by norm_num)
      have hmul : (2 : ℝ) ≤ (2 * (N_sub : ℝ)) * (32 * (2 : ℝ) ^ b.depth) := by nlinarith
      nlinarith [Real.pi_pos]
    exact ⟨by nlinarith [b.radLo_pos, Nat.cast_nonneg (α := ℝ) i.1], by linarith,
      by linarith, by linarith⟩
  have hzero : ∀ c : GarnettFineCell M_rad N_rad N_sub, c ≠ c₀ →
      w c * fineCellBoundaryIntegral r₀ c g = 0 := by
    intro c hne
    by_cases hc : col c = false
    · suffices h0 : fineCellBoundaryIntegral r₀ c g = 0 by rw [h0, mul_zero]
      cases c with
      | core =>
          have hdg := hwhite_g_diff .core hc hne
          rw [GarnettFineCell.cellSet_core] at hdg
          have hci : ∮ ξ in C(0, r₀), g ξ = 0 :=
            Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr₀_pos.le
              countable_empty hdg.continuousOn fun ξ hξ ↦
                (hdg.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hξ.1)
          have heq : fineCellBoundaryIntegral (M_rad := M_rad) (N_rad := N_rad)
              (N_sub := N_sub) r₀ .core g = ∮ ξ in C(0, r₀), g ξ := by
            simp only [fineCellBoundaryIntegral_core, circleIntegral, deriv_circleMap,
              smul_eq_mul, circleMap, zero_add]; congr 1; ext θ; ring
          rw [heq, hci]
      | inner k j =>
          obtain ⟨h1, h2, h3, _⟩ := hinner_params k j
          exact polarBoxBoundaryIntegral_eq_zero h1 h2.le h3.le m (hΨ _ hc) (hz_not _ hne)
      | outer b i j =>
          obtain ⟨h1, h2, h3, _⟩ := houter_params b i j
          exact polarBoxBoundaryIntegral_eq_zero h1 h2.le h3.le m (hΨ _ hc) (hz_not _ hne)
    · simp [w, hc]
  have hval_c₀ : w c₀ * fineCellBoundaryIntegral r₀ c₀ g =
      (2 * Real.pi * Complex.I / (m.factorial : ℂ)) * iteratedDeriv m Ψ z := by
    rw [show w c₀ = 1 by simp [w, hc₀_white], one_mul]
    have hdψ := hΨ c₀ hc₀_white
    cases c₀ with
    | core =>
        rw [GarnettFineCell.cellSet_core] at hdψ
        have hci := hdψ.circleIntegral_one_div_sub_pow_smul m hz_in
        simp only [smul_eq_mul, one_div] at hci
        have heq : fineCellBoundaryIntegral (M_rad := M_rad) (N_rad := N_rad)
            (N_sub := N_sub) r₀ .core g = ∮ ξ in C(0, r₀), ((ξ - z) ^ (m + 1))⁻¹ * Ψ ξ := by
          simp only [fineCellBoundaryIntegral_core, circleIntegral, deriv_circleMap,
            smul_eq_mul, g, div_eq_mul_inv, circleMap, zero_add]; congr 1; ext θ; ring
        rw [heq, hci]
    | inner k j =>
        obtain ⟨h1, h2, h3, h4⟩ := hinner_params k j
        exact polarBoxBoundaryIntegral_cauchy_iteratedDeriv h1 h2 h3 h4 hdψ m hz_in
    | outer b i j =>
        obtain ⟨h1, h2, h3, h4⟩ := houter_params b i j
        exact polarBoxBoundaryIntegral_cauchy_iteratedDeriv h1 h2 h3 h4 hdψ m hz_in
  have htel := sum_whiteCells_telescoping hM hN hS hr₀_pos D col (g := g)
    (fun hc ↦ hg_bdy_cont .core hc)
    (fun d _ k j hc ↦ hg_bdy_cont
      (.outer ⟨d, k.1, k.isLt⟩ ⟨N_rad - 1, Nat.sub_lt hN0 zero_lt_one⟩ j) hc)
  have hlhs : w .core * fineCellBoundaryIntegral (M_rad := M_rad) (N_rad := N_rad)
        (N_sub := N_sub) r₀ .core g +
      (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub),
        w (.inner k j) * fineCellBoundaryIntegral (N_rad := N_rad) r₀ (.inner k j) g) +
      (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
        ∑ j : Fin (2 * N_sub), w (.outer ⟨d, k.1, k.isLt⟩ i j) *
          fineCellBoundaryIntegral (M_rad := M_rad) r₀ (.outer ⟨d, k.1, k.isLt⟩ i j) g) =
      w c₀ * fineCellBoundaryIntegral r₀ c₀ g := by
    have hin0 : (∀ k j, c₀ ≠ .inner k j) → (∑ k : Fin M_rad, ∑ j : Fin (64 * N_sub),
        w (.inner k j) * fineCellBoundaryIntegral (N_rad := N_rad) r₀ (.inner k j) g) = 0 :=
      fun h ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
        hzero (.inner k j) (h k j).symm
    have hout0 : (∀ d k i j, c₀ ≠ .outer (mkBox d k) i j) →
        (∑ d ∈ Finset.range (D + 1), ∑ k : Fin (32 * 2 ^ d), ∑ i : Fin N_rad,
          ∑ j : Fin (2 * N_sub), w (.outer ⟨d, k.1, k.isLt⟩ i j) *
            fineCellBoundaryIntegral (M_rad := M_rad) r₀ (.outer ⟨d, k.1, k.isLt⟩ i j) g) =
          0 := fun h ↦
      Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ hzero (.outer (mkBox d k) i j) (h d k i j).symm
    cases c₀ with
    | core => simp [hin0 (fun _ _ ↦ by simp), hout0 (fun _ _ _ _ ↦ by simp)]
    | inner k₀ j₀ =>
        rw [hzero .core (by simp), zero_add, hout0 (fun _ _ _ _ ↦ by simp), add_zero,
          Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single j₀]
          · intro j _ hj; exact hzero (.inner k₀ j) (by simp [hj])
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ hzero (.inner k j) (by simp [hk])
        · intro h; exact absurd (Finset.mem_univ k₀) h
    | outer b₀ i₀ j₀ =>
        rw [hzero .core (by simp), hin0 (fun _ _ ↦ by simp), zero_add, zero_add]
        have hdepth : b₀.depth ≤ D := by
          by_contra hlt; push Not at hlt
          rcases hz_in with ⟨⟨r, θ⟩, ⟨⟨hr1, _⟩, _⟩, heq⟩
          have hr_nn : 0 ≤ r := by
            linarith [b₀.radLo_pos,
              mul_nonneg (Nat.cast_nonneg (α := ℝ) i₀.1) (fineOuterRadStep_nonneg b₀ N_rad)]
          have hnorm : ‖z‖ = r := by rw [← heq, norm_pcirc hr_nn]
          have hrad_ge : fineOuterRadius D ≤ b₀.radLo := by
            rw [fineOuterRadius, Complex.GarnettDyadicBox.radLo_def,
              Complex.GarnettDyadicBox.width_def]
            have hpow : (2 : ℝ) ^ (D + 1) ≤ (2 : ℝ) ^ b₀.depth :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv : 2 * Real.pi / (32 * (2 : ℝ) ^ b₀.depth) ≤
                2 * Real.pi / (32 * (2 : ℝ) ^ (D + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            linarith
          have hstep_nn := fineOuterRadStep_nonneg b₀ N_rad
          exact not_lt.mpr (by rw [hnorm]; nlinarith [Nat.cast_nonneg (α := ℝ) i₀.1]) hD_rad
        rw [Finset.sum_eq_single b₀.depth]
        · rw [Finset.sum_eq_single ⟨b₀.idx, b₀.idx_lt⟩]
          · have hmk : (⟨b₀.depth, b₀.idx, b₀.idx_lt⟩ : Complex.GarnettDyadicBox) = b₀ := rfl
            rw [hmk, Finset.sum_eq_single i₀]
            · rw [Finset.sum_eq_single j₀]
              · intro j _ hj; exact hzero (.outer b₀ i₀ j) (by simp [hj])
              · intro h; exact absurd (Finset.mem_univ j₀) h
            · intro i _ hi
              exact Finset.sum_eq_zero fun j _ ↦ hzero (.outer b₀ i j) (by simp [hi])
            · intro h; exact absurd (Finset.mem_univ i₀) h
          · intro k _ hk
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
              hzero (.outer (mkBox b₀.depth k) i j) fun heq ↦ by
                injection heq with hb _ _
                exact hk (Fin.ext (congrArg Complex.GarnettDyadicBox.idx hb))
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
            Finset.sum_eq_zero fun j _ ↦ hzero (.outer (mkBox d k) i j) fun heq ↦ by
              injection heq with hb _ _
              exact hd (congrArg Complex.GarnettDyadicBox.depth hb)
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [← hval_c₀, ← hlhs]
  exact htel

/-- **Depth-`D` Garnett–Cohn Cauchy telescoping identity for `f⁻¹`**: for any `ε ∈ (0, 1)`, any
bounded holomorphic function `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` (`‖f‖ ≤ 1`), any interior
grid point `z` of the level-`ε` fine polar grid with `ε ≤ ‖f z‖`, and any depth `D` with
`‖z‖ < fineOuterRadius D`, `(2πi / m!) * iteratedDeriv m (f⁻¹) z` equals the boundary edge sum
up to depth `D` plus `fineOuterCircleSum D`. -/
theorem garnettFine_cauchy_whiteCells_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {z : ℂ} (hz_mod : ε ≤ ‖f z‖)
    (hz_int : FineInteriorPoint (fineInnerNRad ε) (fineNSub ε)
      (fineNSub ε) (fineCoreRadius ε) z)
    (m D : ℕ) (hD_rad : ‖z‖ < fineOuterRadius D) :
    let M := fineInnerNRad ε
    let N := fineNSub ε
    let S := fineNSub ε
    let r₀ := fineCoreRadius ε
    let col := garnettFineColor f ε
    let hM : 2 ≤ M := by have := fineInnerNRad_ge hε₀ hε₁; dsimp [M]; omega
    let hN : 2 ≤ N := by
      have := fineNSub_ge hε₀ hε₁; dsimp [N]; omega
    let hS : 1 ≤ S := fineNSub_pos ε
    let w : GarnettFineCell M N S → ℂ := fun c ↦ if col c = false then 1 else 0
    let g : ℂ → ℂ := fun ξ ↦ (f ξ)⁻¹ / (ξ - z) ^ (m + 1)
    (2 * Real.pi * Complex.I / (m.factorial : ℂ)) *
        iteratedDeriv m (fun ξ ↦ (f ξ)⁻¹) z =
      (∑ e ∈ (fineFinsetEdgesUpTo M N S D).filter (fun e ↦
          col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)),
        (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) *
          fineEdgeSign e * subarcIntegral (e.toSubarc r₀) g) +
      fineOuterCircleSum D col g := by
  intro M N S r₀ col hM hN hS
  have hr₀_pos : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₀_lt : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  have hΨ : ∀ c : GarnettFineCell M N S, col c = false →
      DifferentiableOn ℂ (fun ξ ↦ (f ξ)⁻¹) (c.cellSet r₀) := by
    intro c hc ξ hξ
    have hξ_ball : ξ ∈ ball (0 : ℂ) 1 :=
      GarnettFineCell.cellSet_subset_ball hr₀_pos.le hr₀_lt c hξ
    have hf_ne : f ξ ≠ 0 := by
      have hgt := garnettFineColor_false_norm_gt hf hb hε₀ hε₁ hc hξ
      intro h0; rw [h0, norm_zero] at hgt; linarith
    exact ((hf.differentiableAt
      (isOpen_ball.mem_nhds hξ_ball)).inv hf_ne).differentiableWithinAt
  have hz_white : ∀ c : GarnettFineCell M N S, z ∈ c.cellSet r₀ → col c = false := by
    intro c hc
    by_contra hne
    have ht : col c = true := Bool.eq_true_of_not_eq_false hne
    have hlt := garnettFineColor_true_norm_lt hf hb hε₀ hε₁ ht hc
    linarith
  exact cauchy_whiteCells_eq hM hN hS hr₀_pos hr₀_lt col hΨ hz_int hz_white m D hD_rad

/-- **Depth-`D` Garnett–Cohn Cauchy telescoping identity for an inner function `Θ`**:
specialization of `garnettFine_cauchy_whiteCells_eq` to `Complex.IsDiskInnerFunction Θ`. -/
theorem garnettFine_inner_cauchy_whiteCells_eq {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {z : ℂ} (hz_mod : ε ≤ ‖Θ z‖)
    (hz_int : FineInteriorPoint (fineInnerNRad ε) (fineNSub ε)
      (fineNSub ε) (fineCoreRadius ε) z)
    (m D : ℕ) (hD_rad : ‖z‖ < fineOuterRadius D) :
    let M := fineInnerNRad ε
    let N := fineNSub ε
    let S := fineNSub ε
    let r₀ := fineCoreRadius ε
    let col := garnettFineColor Θ ε
    let hM : 2 ≤ M := by have := fineInnerNRad_ge hε₀ hε₁; dsimp [M]; omega
    let hN : 2 ≤ N := by
      have := fineNSub_ge hε₀ hε₁; dsimp [N]; omega
    let hS : 1 ≤ S := fineNSub_pos ε
    let w : GarnettFineCell M N S → ℂ := fun c ↦ if col c = false then 1 else 0
    let g : ℂ → ℂ := fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1)
    (2 * Real.pi * Complex.I / (m.factorial : ℂ)) *
        iteratedDeriv m (fun ξ ↦ (Θ ξ)⁻¹) z =
      (∑ e ∈ (fineFinsetEdgesUpTo M N S D).filter (fun e ↦
          col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)),
        (w (e.leftCell hM hN hS) - w (e.rightCell hM hN hS)) *
          fineEdgeSign e * subarcIntegral (e.toSubarc r₀) g) +
      fineOuterCircleSum D col g :=
  garnettFine_cauchy_whiteCells_eq hΘ.differentiableOn (fun _ hu ↦ hΘ.norm_le_one hu)
    hε₀ hε₁ hz_mod hz_int m D hD_rad

end PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity
